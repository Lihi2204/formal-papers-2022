module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ildebrando Magnani, "Monte Carlo with Soft
   Constraints: the Surface Augmented Sampler", arXiv:2206.05644 (v4),
   https://arxiv.org/abs/2206.05644. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05644.Defs
public import TauCeti.MeasureTheory.Function.Coarea.Integral

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2206_05644.BenchmarkModels

/-!
# Co-Area Disintegration and Soft Constraints Limit

Formalization of the co-area disintegration and Gaussian Laplace soft-constraints limit from
Section 1 (Equations (1.4)–(1.5)) and Appendix A (Equations (A.1)–(A.2)) for Ildebrando Magnani's
*Surface Augmented Sampler* (`arXiv:2206.05644v4`): identification of the adjoint derivative norm
determinant `(fderiv ℝ q x).adjoint.normDet` with $\sqrt{\det(\nabla q(x)^T \nabla q(x))}$,
co-area disintegration of ambient soft-density integrals into level-set Hausdorff integrals,
$m$-dimensional Gaussian approximate identity and Laplace ratio limits, and convergence of
normalized soft expectations $\int_{\mathbb{R}^{d_a}} \varphi(x) \pi_\varepsilon(dx)$ to the
surface expectation $\int_S \varphi(x) \pi_s(dx)$ as $\varepsilon \downarrow 0$.

## Main declarations

* `Papers.arxiv_2206_05644.normDet_adjoint_fderiv_eq_sqrt_det_gram`,
  `lintegral_mul_softDensity_eq_coarea`, `integral_mul_softDensity_eq_coarea`: co-area
  disintegration of ambient soft-density integrals (Equations (A.1)–(A.2)).
* `Papers.arxiv_2206_05644.integral_standardGaussian_pi`,
  `tendsto_gaussian_approxIdentity`, `tendsto_laplace_Z_asymp`, `tendsto_laplace_ratio`,
  `tendsto_softConstraints_limit`: Gaussian approximate identity, Laplace limits, and convergence of
  soft-constraint expectations to $\pi_s(dx) \propto \det(\nabla q(x)^T \nabla q(x))^{-1/2}
  \sigma(dx)$ (Equations (1.4)–(1.5)).

## Source correspondence

* `arXiv:2206.05644v4`, Section 1 (Equations (1.4)–(1.5)) and Appendix A (Equations (A.1)–(A.2)).
-/

public section

open MeasureTheory Set Filter
open scoped Matrix InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2206_05644

private lemma measurable_jacobianTranspose_entry {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m))
    (j : Fin d_a) (i : Fin m) :
    Measurable (fun x ↦ jacobianTranspose q x j i) := by
  simp_rw [jacobianTranspose_apply]
  have h1 : Measurable (fun x : EuclideanSpace ℝ (Fin d_a) ↦
      fderiv ℝ q x (EuclideanSpace.single j 1)) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace.single j 1)).continuous.measurable.comp (measurable_fderiv ℝ q)
  have h2 : Continuous (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i) :=
    (continuous_apply i).comp
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearEquiv.continuous
  exact h2.measurable.comp h1

private lemma measurable_regimeTwoDensity {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m)) (k₂ : ℝ) :
    Measurable (regimeTwoDensity q k₂) := by
  rw [regimeTwoDensity_def]
  have hentry : ∀ i j : Fin m,
      Measurable (fun x ↦ ((jacobianTranspose q x)ᵀ * jacobianTranspose q x) i j) := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    exact (measurable_jacobianTranspose_entry q k i).mul
      (measurable_jacobianTranspose_entry q k j)
  have hdet : Measurable (fun x ↦
      Matrix.det ((jacobianTranspose q x)ᵀ * jacobianTranspose q x)) := by
    simp_rw [Matrix.det_apply]
    refine Finset.measurable_sum _ fun σ _ ↦ ?_
    refine (Finset.measurable_prod _ fun i _ ↦ ?_).const_smul (Equiv.Perm.sign σ)
    exact hentry (σ i) i
  exact measurable_const.mul (hdet.pow_const _)

/-- Identification of the co-area Jacobian `(fderiv ℝ q x).adjoint.normDet` with
$\sqrt{\det(\nabla q(x)^T \nabla q(x))}$ (Appendix A). -/
theorem normDet_adjoint_fderiv_eq_sqrt_det_gram {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d_a)) :
    (fderiv ℝ q x).adjoint.normDet =
      Real.sqrt (Matrix.det ((jacobianTranspose q x)ᵀ * jacobianTranspose q x)) := by
  let A : EuclideanSpace ℝ (Fin d_a) →L[ℝ] EuclideanSpace ℝ (Fin m) := fderiv ℝ q x
  let b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    EuclideanSpace.basisFun (Fin m) ℝ
  have hsq : (A.adjoint.normDet : ℝ) ^ 2 =
      (Matrix.gram ℝ fun i ↦ A.adjoint (b i)).det :=
    (A.adjoint : EuclideanSpace ℝ (Fin m) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d_a)).normDet_sq_eq_det_gram b
  have hadj_coord : ∀ (k : Fin d_a) (i : Fin m),
      (A.adjoint (b i)).ofLp k = jacobianTranspose q x k i := by
    intro k i
    have hk : (A.adjoint (b i)).ofLp k =
        inner ℝ (EuclideanSpace.single k (1 : ℝ)) (A.adjoint (b i)) := by
      rw [PiLp.inner_apply]
      rw [Finset.sum_eq_single k]
      · simp [EuclideanSpace.single]
      · intro j _ hjk
        simp [EuclideanSpace.single, hjk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [hk, ContinuousLinearMap.adjoint_inner_right]
    have hi : inner ℝ (A (EuclideanSpace.single k 1)) (b i) =
        (A (EuclideanSpace.single k 1)).ofLp i := by
      rw [PiLp.inner_apply]
      rw [Finset.sum_eq_single i]
      · simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      · intro j _ hji
        simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hi, jacobianTranspose_apply]
  have hgram : Matrix.gram ℝ (fun i ↦ A.adjoint (b i)) =
      (jacobianTranspose q x)ᵀ * jacobianTranspose q x := by
    ext i j
    rw [Matrix.gram_apply, PiLp.inner_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, Matrix.transpose_apply, hadj_coord]
    ring
  rw [← Real.sqrt_sq A.adjoint.normDet_nonneg, hsq, hgram]

private lemma surjective_fderiv_of_gram_posDef {d_a m : ℕ}
    {q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin d_a)}
    (hq_rank : ((jacobianTranspose q x)ᵀ * jacobianTranspose q x).PosDef) :
    Function.Surjective (fderiv ℝ q x) := by
  intro y
  let G : Matrix (Fin d_a) (Fin m) ℝ := jacobianTranspose q x
  let M : Matrix (Fin m) (Fin m) ℝ := Gᵀ * G
  have hM_unit : IsUnit M.det := hq_rank.det_pos.ne'.isUnit
  refine ⟨WithLp.toLp 2 (G *ᵥ (M⁻¹ *ᵥ y.ofLp)), ?_⟩
  ext i
  have happly := congr_fun (fderiv_apply_eq_jacobianTranspose_transpose_mulVec q x
    (WithLp.toLp 2 (G *ᵥ (M⁻¹ *ᵥ y.ofLp)))) i
  rw [happly]
  change (Gᵀ *ᵥ (G *ᵥ (M⁻¹ *ᵥ y.ofLp))) i = y.ofLp i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  change ((M * M⁻¹) *ᵥ y.ofLp) i = y.ofLp i
  rw [Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]

private lemma normDet_mul_regimeTwoDensity_one {d_a m : ℕ}
    {q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin d_a)}
    (hq_rank : ((jacobianTranspose q x)ᵀ * jacobianTranspose q x).PosDef) :
    ENNReal.ofReal (fderiv ℝ q x).adjoint.normDet *
      ENNReal.ofReal (regimeTwoDensity q 1 x) = 1 := by
  have hdet_pos : 0 < Matrix.det ((jacobianTranspose q x)ᵀ * jacobianTranspose q x) :=
    hq_rank.det_pos
  have h1 : 0 ≤ (fderiv ℝ q x).adjoint.normDet := LinearMap.normDet_nonneg _
  have h2 : 0 ≤ regimeTwoDensity q 1 x := by
    rw [regimeTwoDensity_apply, one_mul]
    exact Real.rpow_nonneg hdet_pos.le _
  rw [← ENNReal.ofReal_mul h1, normDet_adjoint_fderiv_eq_sqrt_det_gram,
    regimeTwoDensity_apply, one_mul, Real.sqrt_eq_rpow, ← Real.rpow_add hdet_pos,
    add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]

/-- **Co-area disintegration for extended-nonnegative soft-constraint integrals**
(Equations (A.1) and (A.2), first equalities): for any constraint map $q$ differentiable
everywhere with full column rank ($\nabla q(x)^T \nabla q(x) \succ 0$) and any nonnegative
measurable weight $\psi$,
$$\int_{\mathbb{R}^{d_a}} \psi(x) \exp\!\left(-\frac{U(x)}{2\varepsilon^2}\right) dx =
  \int_{\mathbb{R}^m} \exp\!\left(-\frac{|a|^2}{2\varepsilon^2}\right)
  \left(\int_{\{q = a\}} \psi(x) \det(\nabla q(x)^T \nabla q(x))^{-1/2}\,
    \mathcal{H}^{d_a - m}(dx)\right) da.$$ -/
theorem lintegral_mul_softDensity_eq_coarea {d_a m : ℕ}
    {q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m)}
    (hq_diff : ∀ x, DifferentiableAt ℝ q x)
    (hq_rank : ∀ x, ((jacobianTranspose q x)ᵀ * jacobianTranspose q x).PosDef)
    {ψ : EuclideanSpace ℝ (Fin d_a) → ℝ} (hψ_meas : Measurable ψ)
    (hψ_nonneg : ∀ x, 0 ≤ ψ x) (ε : ℝ) :
    (∫⁻ x, ENNReal.ofReal (ψ x * softDensity q ε x)) =
      ∫⁻ a : Fin m → ℝ,
        ENNReal.ofReal (Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2))) *
          ∫⁻ x in {x | q x = WithLp.toLp 2 a},
            ENNReal.ofReal (ψ x * regimeTwoDensity q 1 x) ∂μHE[d_a - m] := by
  have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun x ↦ (hq_diff x).continuousAt
  have hsd_meas : Measurable (softDensity q ε) := by
    rw [softDensity_def, softPotential_def]
    exact Real.measurable_exp.comp
      (((hq_cont.norm.pow 2).measurable.neg).div_const _)
  have hr2_meas : Measurable (regimeTwoDensity q 1) := measurable_regimeTwoDensity q 1
  let g : EuclideanSpace ℝ (Fin d_a) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (ψ x * softDensity q ε x * regimeTwoDensity q 1 x)
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp ((hψ_meas.mul hsd_meas).mul hr2_meas)
  have hcoarea :=
    MeasureTheory.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
      (s := Set.univ) nullMeasurableSet_univ (fun x _ ↦ hq_diff x)
      (fun x _ ↦ surjective_fderiv_of_gram_posDef (hq_rank x)) hg_meas
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, setLIntegral_univ] at hcoarea
  have hlhs : (∫⁻ x, ENNReal.ofReal (ψ x * softDensity q ε x)) =
      ∫⁻ x, ENNReal.ofReal (fderiv ℝ q x).adjoint.normDet * g x := by
    refine lintegral_congr fun x ↦ ?_
    have h1 : 0 ≤ ψ x * softDensity q ε x :=
      mul_nonneg (hψ_nonneg x) (by rw [softDensity_apply]; exact Real.exp_nonneg _)
    have h2 : 0 ≤ regimeTwoDensity q 1 x := by
      rw [regimeTwoDensity_apply, one_mul]
      exact Real.rpow_nonneg (hq_rank x).det_pos.le _
    dsimp only [g]
    rw [ENNReal.ofReal_mul h1, mul_left_comm, normDet_mul_regimeTwoDensity_one (hq_rank x), mul_one]
  have hfib : ∀ y : EuclideanSpace ℝ (Fin m),
      (∫⁻ x in Set.univ ∩ q ⁻¹' {y}, g x ∂μHE[d_a - m]) =
        ENNReal.ofReal (Real.exp (-(∑ i : Fin m, (y.ofLp i) ^ 2) / (2 * ε ^ 2))) *
          ∫⁻ x in {x | q x = y}, ENNReal.ofReal (ψ x * regimeTwoDensity q 1 x)
            ∂μHE[d_a - m] := by
    intro y
    have hset : Set.univ ∩ q ⁻¹' {y} = {x | q x = y} := by
      ext x
      simp
    rw [hset, ← lintegral_const_mul']
    · refine setLIntegral_congr_fun (hq_cont.measurable (measurableSet_singleton y)) fun x hx ↦ ?_
      have hqx : q x = y := hx
      have hsd_y : softDensity q ε x =
          Real.exp (-(∑ i : Fin m, (y.ofLp i) ^ 2) / (2 * ε ^ 2)) := by
        rw [softDensity_apply, softPotential_apply, hqx, EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      have h2 : 0 ≤ regimeTwoDensity q 1 x := by
        rw [regimeTwoDensity_apply, one_mul]
        exact Real.rpow_nonneg (hq_rank x).det_pos.le _
      dsimp only [g]
      rw [mul_right_comm (ψ x), hsd_y, mul_comm (ψ x * _),
        ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_mul (hψ_nonneg x)]
    · exact ENNReal.ofReal_ne_top
  rw [hlhs, hcoarea]
  simp_rw [hfib]
  have h_mp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
  let F : (Fin m → ℝ) → ℝ≥0∞ := fun a ↦
    ENNReal.ofReal (Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2))) *
      ∫⁻ x in {x | q x = WithLp.toLp 2 a}, ENNReal.ofReal (ψ x * regimeTwoDensity q 1 x)
        ∂μHE[d_a - m]
  have hF_eq : (fun y : EuclideanSpace ℝ (Fin m) ↦
      ENNReal.ofReal (Real.exp (-(∑ i : Fin m, (y.ofLp i) ^ 2) / (2 * ε ^ 2))) *
        ∫⁻ x in {x | q x = y}, ENNReal.ofReal (ψ x * regimeTwoDensity q 1 x) ∂μHE[d_a - m]) =
      fun y ↦ F ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm y) := by
    ext y
    rfl
  rw [hF_eq]
  exact h_mp.lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm) F

private lemma softDensity_nonneg {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d_a)) :
    0 ≤ softDensity q ε x := by
  rw [softDensity_apply]
  exact Real.exp_nonneg _

private lemma aemeasurable_fiber_integral_profile {d_a m : ℕ}
    {q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m)}
    (hq_diff : ∀ x, DifferentiableAt ℝ q x)
    {η : EuclideanSpace ℝ (Fin d_a) → ℝ} (hη_meas : Measurable η) (ε : ℝ) :
    AEMeasurable (fun a : Fin m → ℝ ↦
      Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
        (∫⁻ x in {x | q x = WithLp.toLp 2 a},
          ENNReal.ofReal (η x * regimeTwoDensity q 1 x) ∂μHE[d_a - m]).toReal) volume := by
  have h_ae := aemeasurable_setLIntegral_fiber_of_hasFDerivWithinAt
    (s := Set.univ) (μ := volume) nullMeasurableSet_univ
    (fun x _ ↦ (hq_diff x).hasFDerivAt.hasFDerivWithinAt)
    (ENNReal.measurable_ofReal.comp (hη_meas.mul (measurable_regimeTwoDensity q 1)))
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h_ae
  have h_mp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
  have h_ae' : AEMeasurable (fun a : Fin m → ℝ ↦
      ∫⁻ x in {x | q x = WithLp.toLp 2 a},
        ENNReal.ofReal (η x * regimeTwoDensity q 1 x) ∂μHE[d_a - m]) volume := by
    have h_comp := h_ae.comp_quasiMeasurePreserving
      (h_mp.symm (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm).quasiMeasurePreserving
    refine h_comp.congr (ae_of_all _ fun a ↦ ?_)
    simp
    rfl
  exact ((by fun_prop : Continuous fun a : Fin m → ℝ ↦
    Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2))).aemeasurable).mul
      h_ae'.ennreal_toReal

/-- **Bochner co-area disintegration for signed measurable test functions**
(Equations (A.1) and (A.2)). -/
theorem integral_mul_softDensity_eq_coarea {d_a m : ℕ}
    {q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m)}
    (hq_diff : ∀ x, DifferentiableAt ℝ q x)
    (hq_rank : ∀ x, ((jacobianTranspose q x)ᵀ * jacobianTranspose q x).PosDef)
    {ψ : EuclideanSpace ℝ (Fin d_a) → ℝ} (hψ_meas : Measurable ψ)
    (h_int : ∀ ε > 0, Integrable (fun x ↦ ψ x * softDensity q ε x))
    (h_fib_int : ∀ a : Fin m → ℝ,
      IntegrableOn (fun x ↦ ψ x * regimeTwoDensity q 1 x)
        {x | q x = WithLp.toLp 2 a} μHE[d_a - m])
    (h_prof_int : ∀ ε > 0, Integrable fun a : Fin m → ℝ ↦
      Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
        ∫ x in {x | q x = WithLp.toLp 2 a}, ψ x * regimeTwoDensity q 1 x
          ∂μHE[d_a - m])
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x, ψ x * softDensity q ε x =
      ∫ a : Fin m → ℝ,
        Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
          ∫ x in {x | q x = WithLp.toLp 2 a}, ψ x * regimeTwoDensity q 1 x
            ∂μHE[d_a - m] := by
  have h_pos_part : ∀ (η : EuclideanSpace ℝ (Fin d_a) → ℝ),
      Measurable η → (∀ x, 0 ≤ η x) →
      Integrable (fun x ↦ η x * softDensity q ε x) →
      (∀ a : Fin m → ℝ, IntegrableOn (fun x ↦ η x * regimeTwoDensity q 1 x)
        {x | q x = WithLp.toLp 2 a} μHE[d_a - m]) →
      Integrable (fun a : Fin m → ℝ ↦
        Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
          ∫ x in {x | q x = WithLp.toLp 2 a}, η x * regimeTwoDensity q 1 x
            ∂μHE[d_a - m]) →
      ∫ x, η x * softDensity q ε x =
        ∫ a : Fin m → ℝ,
          Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
            ∫ x in {x | q x = WithLp.toLp 2 a}, η x * regimeTwoDensity q 1 x
              ∂μHE[d_a - m] := by
    intro η hη_meas hη_nn hη_int hη_fib hη_prof
    have h1 : ∫ x, η x * softDensity q ε x =
        (∫⁻ x, ENNReal.ofReal (η x * softDensity q ε x)).toReal :=
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x ↦ mul_nonneg (hη_nn x) (softDensity_nonneg q ε x))
        hη_int.aestronglyMeasurable
    have h2 : (∫ a : Fin m → ℝ,
        Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
          ∫ x in {x | q x = WithLp.toLp 2 a}, η x * regimeTwoDensity q 1 x
            ∂μHE[d_a - m]) =
        (∫⁻ a : Fin m → ℝ,
          ENNReal.ofReal (Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2))) *
            ∫⁻ x in {x | q x = WithLp.toLp 2 a}, ENNReal.ofReal (η x * regimeTwoDensity q 1 x)
              ∂μHE[d_a - m]).toReal := by
      have h_nn_prof : ∀ a : Fin m → ℝ,
          0 ≤ Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
            ∫ x in {x | q x = WithLp.toLp 2 a}, η x * regimeTwoDensity q 1 x
              ∂μHE[d_a - m] := fun a ↦ by
        refine mul_nonneg (Real.exp_nonneg _) (setIntegral_nonneg_of_ae (ae_of_all _ fun x ↦ ?_))
        have hr2 : 0 ≤ regimeTwoDensity q 1 x := by
          rw [regimeTwoDensity_apply, one_mul]
          exact Real.rpow_nonneg (hq_rank x).det_pos.le _
        exact mul_nonneg (hη_nn x) hr2
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h_nn_prof)
        hη_prof.aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun a ↦ ?_
      have h_fib_eq : ∫ x in {x | q x = WithLp.toLp 2 a}, η x * regimeTwoDensity q 1 x
          ∂μHE[d_a - m] =
          (∫⁻ x in {x | q x = WithLp.toLp 2 a},
            ENNReal.ofReal (η x * regimeTwoDensity q 1 x) ∂μHE[d_a - m]).toReal := by
        refine integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ ?_)
          (hη_fib a).aestronglyMeasurable
        have hr2 : 0 ≤ regimeTwoDensity q 1 x := by
          rw [regimeTwoDensity_apply, one_mul]
          exact Real.rpow_nonneg (hq_rank x).det_pos.le _
        exact mul_nonneg (hη_nn x) hr2
      have h_fib_lt : (∫⁻ x in {x | q x = WithLp.toLp 2 a},
          ENNReal.ofReal (η x * regimeTwoDensity q 1 x) ∂μHE[d_a - m]) < ⊤ :=
        (lintegral_mono fun x ↦ Real.ofReal_le_eNorm _).trans_lt (hη_fib a).2
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _), h_fib_eq,
        ENNReal.ofReal_toReal h_fib_lt.ne]
    rw [h1, h2, lintegral_mul_softDensity_eq_coarea hq_diff hq_rank hη_meas hη_nn ε]
  let ψp : EuclideanSpace ℝ (Fin d_a) → ℝ := fun x ↦ max (ψ x) 0
  let ψm : EuclideanSpace ℝ (Fin d_a) → ℝ := fun x ↦ max (-ψ x) 0
  have hψp_meas : Measurable ψp := hψ_meas.max measurable_const
  have hψm_meas : Measurable ψm := hψ_meas.neg.max measurable_const
  have hψp_nn : ∀ x, 0 ≤ ψp x := fun x ↦ le_max_right _ _
  have hψm_nn : ∀ x, 0 ≤ ψm x := fun x ↦ le_max_right _ _
  have hψ_split : ∀ x, ψ x = ψp x - ψm x := fun x ↦ by
    dsimp only [ψp, ψm]
    rcases le_total 0 (ψ x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
  have hsd_meas : Measurable (softDensity q ε) := by
    have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun x ↦ (hq_diff x).continuousAt
    rw [softDensity_def, softPotential_def]
    exact Real.measurable_exp.comp (((hq_cont.norm.pow 2).measurable.neg).div_const _)
  have hψp_int : Integrable (fun x ↦ ψp x * softDensity q ε x) := by
    refine (h_int ε hε).norm.mono' (hψp_meas.mul hsd_meas).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hsd := softDensity_nonneg q ε x
    rw [Real.norm_of_nonneg (mul_nonneg (hψp_nn x) hsd), Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hsd]
    refine mul_le_mul_of_nonneg_right ?_ hsd
    dsimp only [ψp]
    rcases le_total 0 (ψ x) with hx | hx
    · rw [max_eq_left hx, abs_of_nonneg hx]
    · rw [max_eq_right hx]
      exact abs_nonneg _
  have hψm_int : Integrable (fun x ↦ ψm x * softDensity q ε x) := by
    refine (h_int ε hε).norm.mono' (hψm_meas.mul hsd_meas).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hsd := softDensity_nonneg q ε x
    rw [Real.norm_of_nonneg (mul_nonneg (hψm_nn x) hsd), Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hsd]
    refine mul_le_mul_of_nonneg_right ?_ hsd
    dsimp only [ψm]
    rcases le_total 0 (ψ x) with hx | hx
    · rw [max_eq_right (neg_nonpos.mpr hx)]
      exact abs_nonneg _
    · rw [max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx]
  have hψp_fib : ∀ a : Fin m → ℝ,
      IntegrableOn (fun x ↦ ψp x * regimeTwoDensity q 1 x)
        {x | q x = WithLp.toLp 2 a} μHE[d_a - m] := fun a ↦ by
    refine (h_fib_int a).norm.mono'
      ((hψp_meas.mul (measurable_regimeTwoDensity q 1)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    have hr2 : 0 ≤ regimeTwoDensity q 1 x := by
      rw [regimeTwoDensity_apply, one_mul]
      exact Real.rpow_nonneg (hq_rank x).det_pos.le _
    rw [Real.norm_of_nonneg (mul_nonneg (hψp_nn x) hr2), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hr2]
    refine mul_le_mul_of_nonneg_right ?_ hr2
    dsimp only [ψp]
    rcases le_total 0 (ψ x) with hx | hx
    · rw [max_eq_left hx, abs_of_nonneg hx]
    · rw [max_eq_right hx]
      exact abs_nonneg _
  have hψm_fib : ∀ a : Fin m → ℝ,
      IntegrableOn (fun x ↦ ψm x * regimeTwoDensity q 1 x)
        {x | q x = WithLp.toLp 2 a} μHE[d_a - m] := fun a ↦ by
    refine (h_fib_int a).norm.mono'
      ((hψm_meas.mul (measurable_regimeTwoDensity q 1)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    have hr2 : 0 ≤ regimeTwoDensity q 1 x := by
      rw [regimeTwoDensity_apply, one_mul]
      exact Real.rpow_nonneg (hq_rank x).det_pos.le _
    rw [Real.norm_of_nonneg (mul_nonneg (hψm_nn x) hr2), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hr2]
    refine mul_le_mul_of_nonneg_right ?_ hr2
    dsimp only [ψm]
    rcases le_total 0 (ψ x) with hx | hx
    · rw [max_eq_right (neg_nonpos.mpr hx)]
      exact abs_nonneg _
    · rw [max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx]
  have h_fib_sub : ∀ a : Fin m → ℝ,
      (∫ x in {x | q x = WithLp.toLp 2 a}, ψ x * regimeTwoDensity q 1 x ∂μHE[d_a - m]) =
        (∫ x in {x | q x = WithLp.toLp 2 a}, ψp x * regimeTwoDensity q 1 x ∂μHE[d_a - m]) -
          ∫ x in {x | q x = WithLp.toLp 2 a}, ψm x * regimeTwoDensity q 1 x ∂μHE[d_a - m] := by
    intro a
    have hfun : (fun x ↦ ψ x * regimeTwoDensity q 1 x) =
        fun x ↦ ψp x * regimeTwoDensity q 1 x - ψm x * regimeTwoDensity q 1 x := by
      ext x
      rw [hψ_split x, sub_mul]
    rw [hfun, integral_sub (hψp_fib a) (hψm_fib a)]
  have hψp_prof : Integrable fun a : Fin m → ℝ ↦
      Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
        ∫ x in {x | q x = WithLp.toLp 2 a}, ψp x * regimeTwoDensity q 1 x
          ∂μHE[d_a - m] := by
    refine ⟨?_, ?_⟩
    · have h_eq_ae : (fun a : Fin m → ℝ ↦
          Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
            ∫ x in {x | q x = WithLp.toLp 2 a}, ψp x * regimeTwoDensity q 1 x
              ∂μHE[d_a - m]) =ᵐ[volume]
          fun a : Fin m → ℝ ↦
            Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
              (∫⁻ x in {x | q x = WithLp.toLp 2 a},
                ENNReal.ofReal (ψp x * regimeTwoDensity q 1 x) ∂μHE[d_a - m]).toReal := by
        refine ae_of_all _ fun a ↦ ?_
        dsimp only
        congr 1
        refine integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ ?_)
          (hψp_fib a).aestronglyMeasurable
        have hr2 : 0 ≤ regimeTwoDensity q 1 x := by
          rw [regimeTwoDensity_apply, one_mul]
          exact Real.rpow_nonneg (hq_rank x).det_pos.le _
        exact mul_nonneg (hψp_nn x) hr2
      exact ((aemeasurable_fiber_integral_profile hq_diff hψp_meas ε).congr
        h_eq_ae.symm).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_eNorm]
      have h_enorm_le : (∫⁻ a : Fin m → ℝ,
          ‖Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
            ∫ x in {x | q x = WithLp.toLp 2 a}, ψp x * regimeTwoDensity q 1 x
              ∂μHE[d_a - m]‖ₑ) ≤
          ∫⁻ a : Fin m → ℝ,
            ENNReal.ofReal (Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2))) *
              ∫⁻ x in {x | q x = WithLp.toLp 2 a}, ENNReal.ofReal (ψp x * regimeTwoDensity q 1 x)
                ∂μHE[d_a - m] := by
        refine lintegral_mono fun a ↦ ?_
        have h_nn : 0 ≤ Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
            ∫ x in {x | q x = WithLp.toLp 2 a}, ψp x * regimeTwoDensity q 1 x
              ∂μHE[d_a - m] := by
          refine mul_nonneg (Real.exp_nonneg _) (setIntegral_nonneg_of_ae (ae_of_all _ fun x ↦ ?_))
          have hr2 : 0 ≤ regimeTwoDensity q 1 x := by
            rw [regimeTwoDensity_apply, one_mul]
            exact Real.rpow_nonneg (hq_rank x).det_pos.le _
          exact mul_nonneg (hψp_nn x) hr2
        have h_fib_eq : ∫ x in {x | q x = WithLp.toLp 2 a}, ψp x * regimeTwoDensity q 1 x
            ∂μHE[d_a - m] =
            (∫⁻ x in {x | q x = WithLp.toLp 2 a},
              ENNReal.ofReal (ψp x * regimeTwoDensity q 1 x) ∂μHE[d_a - m]).toReal := by
          refine integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ ?_)
            (hψp_fib a).aestronglyMeasurable
          have hr2 : 0 ≤ regimeTwoDensity q 1 x := by
            rw [regimeTwoDensity_apply, one_mul]
            exact Real.rpow_nonneg (hq_rank x).det_pos.le _
          exact mul_nonneg (hψp_nn x) hr2
        have h_fib_lt : (∫⁻ x in {x | q x = WithLp.toLp 2 a},
            ENNReal.ofReal (ψp x * regimeTwoDensity q 1 x) ∂μHE[d_a - m]) < ⊤ :=
          (lintegral_mono fun x ↦ Real.ofReal_le_eNorm _).trans_lt (hψp_fib a).2
        rw [Real.eNorm_eq_ofReal h_nn, ENNReal.ofReal_mul (Real.exp_nonneg _), h_fib_eq,
          ENNReal.ofReal_toReal h_fib_lt.ne]
      refine h_enorm_le.trans_lt ?_
      rw [← lintegral_mul_softDensity_eq_coarea hq_diff hq_rank hψp_meas hψp_nn ε]
      have h_fin := hψp_int.2
      rw [hasFiniteIntegral_iff_eNorm] at h_fin
      refine (lintegral_mono fun x ↦ ?_).trans_lt h_fin
      rw [Real.eNorm_eq_ofReal (mul_nonneg (hψp_nn x) (softDensity_nonneg q ε x))]
  have hψm_prof : Integrable fun a : Fin m → ℝ ↦
      Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
        ∫ x in {x | q x = WithLp.toLp 2 a}, ψm x * regimeTwoDensity q 1 x
          ∂μHE[d_a - m] := by
    have h_eq : (fun a : Fin m → ℝ ↦
        Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
          ∫ x in {x | q x = WithLp.toLp 2 a}, ψm x * regimeTwoDensity q 1 x
            ∂μHE[d_a - m]) =
        fun a : Fin m → ℝ ↦
          (Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
            ∫ x in {x | q x = WithLp.toLp 2 a}, ψp x * regimeTwoDensity q 1 x
              ∂μHE[d_a - m]) -
          (Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
            ∫ x in {x | q x = WithLp.toLp 2 a}, ψ x * regimeTwoDensity q 1 x
              ∂μHE[d_a - m]) := by
      ext a
      rw [h_fib_sub a, mul_sub]
      ring
    rw [h_eq]
    exact hψp_prof.sub (h_prof_int ε hε)
  have h_lhs_split : (∫ x, ψ x * softDensity q ε x) =
      (∫ x, ψp x * softDensity q ε x) - ∫ x, ψm x * softDensity q ε x := by
    have hfun : (fun x ↦ ψ x * softDensity q ε x) =
        fun x ↦ ψp x * softDensity q ε x - ψm x * softDensity q ε x := by
      ext x
      rw [hψ_split x, sub_mul]
    rw [hfun, integral_sub hψp_int hψm_int]
  have h_rhs_split : (∫ a : Fin m → ℝ,
      Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
        ∫ x in {x | q x = WithLp.toLp 2 a}, ψ x * regimeTwoDensity q 1 x
          ∂μHE[d_a - m]) =
      (∫ a : Fin m → ℝ,
        Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
          ∫ x in {x | q x = WithLp.toLp 2 a}, ψp x * regimeTwoDensity q 1 x
            ∂μHE[d_a - m]) -
      ∫ a : Fin m → ℝ,
        Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
          ∫ x in {x | q x = WithLp.toLp 2 a}, ψm x * regimeTwoDensity q 1 x
            ∂μHE[d_a - m] := by
    have hfun : (fun a : Fin m → ℝ ↦
        Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
          ∫ x in {x | q x = WithLp.toLp 2 a}, ψ x * regimeTwoDensity q 1 x
            ∂μHE[d_a - m]) =
        fun a : Fin m → ℝ ↦
          (Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
            ∫ x in {x | q x = WithLp.toLp 2 a}, ψp x * regimeTwoDensity q 1 x
              ∂μHE[d_a - m]) -
          (Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) *
            ∫ x in {x | q x = WithLp.toLp 2 a}, ψm x * regimeTwoDensity q 1 x
              ∂μHE[d_a - m]) := by
      ext a
      rw [h_fib_sub a, mul_sub]
    rw [hfun, integral_sub hψp_prof hψm_prof]
  rw [h_lhs_split, h_rhs_split,
    h_pos_part ψp hψp_meas hψp_nn hψp_int hψp_fib hψp_prof,
    h_pos_part ψm hψm_meas hψm_nn hψm_int hψm_fib hψm_prof]

private lemma exp_neg_sum_sq_div_eq_prod (m : ℕ) (ε : ℝ) (a : Fin m → ℝ) :
    Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) =
      ∏ i : Fin m, Real.exp (-(2 * ε ^ 2)⁻¹ * (a i) ^ 2) := by
  have hsum : -(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2) =
      ∑ i : Fin m, (-(2 * ε ^ 2)⁻¹ * (a i) ^ 2) := by
    rw [neg_div, div_eq_inv_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, Real.exp_sum]

/-- Exact normalization integral
$\int_{\mathbb{R}^m} \exp(-|a|^2 / (2\varepsilon^2))\,da = (2\pi)^{m/2} \varepsilon^m$
for $\varepsilon > 0$ (Equation (A.1)). -/
theorem integral_standardGaussian_pi (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ a : Fin m → ℝ, Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) =
      (2 * Real.pi) ^ ((m : ℝ) / 2) * ε ^ m := by
  simp_rw [exp_neg_sum_sq_div_eq_prod]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_pow
    (fun t : ℝ ↦ Real.exp (-(2 * ε ^ 2)⁻¹ * t ^ 2))]
  simp only [Fintype.card_fin]
  rw [integral_gaussian ((2 * ε ^ 2)⁻¹)]
  have hdiv : Real.pi / (2 * ε ^ 2)⁻¹ = (2 * Real.pi) * ε ^ 2 := by
    rw [div_inv_eq_mul]
    ring
  rw [hdiv, Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le, Real.sqrt_eq_rpow, mul_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- Gaussian approximate identity on $\mathbb{R}^m$: for any continuous bounded function
$\psi : \mathbb{R}^m \to \mathbb{R}$,
$((2\pi)^{m/2} \varepsilon^m)^{-1} \int_{\mathbb{R}^m} \exp(-|a|^2/(2\varepsilon^2)) \psi(a)\,da
\to \psi(0)$ as $\varepsilon \downarrow 0$ (Equations (A.2) and (1.4)). -/
theorem tendsto_gaussian_approxIdentity {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    (hψ_cont : Continuous ψ) (hψ_bdd : ∃ C, ∀ a, |ψ a| ≤ C) :
    Tendsto
      (fun ε ↦ ((2 * Real.pi) ^ ((m : ℝ) / 2) * ε ^ m)⁻¹ *
        ∫ a : Fin m → ℝ, Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) * ψ a)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ψ 0)) := by
  rcases hψ_bdd with ⟨C, hC⟩
  have hC_nonneg : 0 ≤ C := le_trans (abs_nonneg (ψ 0)) (hC 0)
  let K : (Fin m → ℝ) → ℝ := fun u ↦ Real.exp (-(∑ i : Fin m, (u i) ^ 2) / (2 * 1 ^ 2))
  have hK_int : Integrable K := by
    have heq : K = fun u : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (-(1 / 2 : ℝ) * (u i) ^ 2) := by
      ext u
      simp only [K, exp_neg_sum_sq_div_eq_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      norm_num
    rw [heq]
    exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (by norm_num)
  have hK_val : ∫ u : Fin m → ℝ, K u = (2 * Real.pi) ^ ((m : ℝ) / 2) := by
    simpa [K] using integral_standardGaussian_pi m zero_lt_one
  have hscale : ∀ ε ∈ Set.Ioi (0 : ℝ),
      ((2 * Real.pi) ^ ((m : ℝ) / 2) * ε ^ m)⁻¹ *
        (∫ a : Fin m → ℝ, Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) * ψ a) =
      ((2 * Real.pi) ^ ((m : ℝ) / 2))⁻¹ * ∫ u : Fin m → ℝ, K u * ψ (ε • u) := by
    intro ε (hε : 0 < ε)
    have hmap : Measure.map (ε • ·) (volume : Measure (Fin m → ℝ)) =
        ENNReal.ofReal (ε ^ m)⁻¹ • volume := by
      rw [Measure.map_addHaar_smul volume hε.ne', Module.finrank_pi, Fintype.card_fin,
        abs_of_pos (inv_pos.mpr (pow_pos hε m))]
    have hint_map :
        ∫ u : Fin m → ℝ,
          Real.exp (-(∑ i : Fin m, ((ε • u) i) ^ 2) / (2 * ε ^ 2)) * ψ (ε • u) =
        (ε ^ m)⁻¹ *
          ∫ a : Fin m → ℝ, Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) * ψ a := by
      have haemeas_smul : AEMeasurable (ε • · : (Fin m → ℝ) → (Fin m → ℝ)) volume :=
        (continuous_const_smul ε).aemeasurable
      have hcont_f : Continuous
          (fun a : Fin m → ℝ ↦ Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) * ψ a) := by
        fun_prop
      rw [← integral_map haemeas_smul hcont_f.aestronglyMeasurable, hmap, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hε.le m)), smul_eq_mul]
    have hquad : ∀ u : Fin m → ℝ,
        Real.exp (-(∑ i : Fin m, ((ε • u) i) ^ 2) / (2 * ε ^ 2)) = K u := by
      intro u
      simp only [K, Pi.smul_apply, smul_eq_mul]
      congr 1
      have hsum_sq : ∑ i : Fin m, (ε * u i) ^ 2 = ε ^ 2 * ∑ i : Fin m, (u i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hsum_sq]
      have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
      field_simp [hε2]
    simp_rw [hquad] at hint_map
    have hεm : ε ^ m ≠ 0 := pow_ne_zero m hε.ne'
    have hpi : (2 * Real.pi) ^ ((m : ℝ) / 2) ≠ 0 := by positivity
    rw [hint_map]
    field_simp [hεm, hpi]
  have hlim_int :
      Tendsto (fun ε : ℝ ↦ ∫ u : Fin m → ℝ, K u * ψ (ε • u))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ u : Fin m → ℝ, K u * ψ 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ C * K u)
      (Eventually.of_forall fun ε ↦
        (by fun_prop : Continuous fun u ↦ K u * ψ (ε • u)).aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun u ↦ ?_)
      (hK_int.const_mul C)
      (Eventually.of_forall fun u ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hC (ε • u)) (Real.exp_pos _).le
    · have h0 : Tendsto (fun ε : ℝ ↦ ε • u) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) • u)) :=
        tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.smul_const u)
      rw [zero_smul] at h0
      exact tendsto_const_nhds.mul (hψ_cont.continuousAt.tendsto.comp h0)
  have hlim_full :
      Tendsto (fun ε : ℝ ↦ ((2 * Real.pi) ^ ((m : ℝ) / 2))⁻¹ * ∫ u : Fin m → ℝ, K u * ψ (ε • u))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (ψ 0)) := by
    have hconst_int : ∫ u : Fin m → ℝ, K u * ψ 0 = (2 * Real.pi) ^ ((m : ℝ) / 2) * ψ 0 := by
      rw [integral_mul_const, hK_val]
    have hpi : (2 * Real.pi) ^ ((m : ℝ) / 2) ≠ 0 := by positivity
    simpa [hconst_int, inv_mul_cancel_left₀ hpi] using hlim_int.const_mul
      ((2 * Real.pi) ^ ((m : ℝ) / 2))⁻¹
  exact hlim_full.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun ε hε ↦ (hscale ε hε).symm)

/-- Asymptotic equivalence of the co-area normalizing constant $Z_\varepsilon$ (Equation (A.1)):
when $h : \mathbb{R}^m \to \mathbb{R}$ is continuous, bounded, and satisfies $h(0) \neq 0$,
$\big(\int_{\mathbb{R}^m} \exp(-|a|^2 / (2\varepsilon^2)) h(a)\,da\big) /
(h(0) (2\pi)^{m/2} \varepsilon^m) \to 1$ as $\varepsilon \downarrow 0$. -/
theorem tendsto_laplace_Z_asymp {m : ℕ} {h : (Fin m → ℝ) → ℝ}
    (hh_cont : Continuous h) (hh_bdd : ∃ C, ∀ a, |h a| ≤ C) (hh0 : h 0 ≠ 0) :
    Tendsto
      (fun ε ↦
        (∫ a : Fin m → ℝ, Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) * h a) /
          (h 0 * (2 * Real.pi) ^ ((m : ℝ) / 2) * ε ^ m))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hlim := (tendsto_gaussian_approxIdentity hh_cont hh_bdd).div_const (h 0)
  rw [div_self hh0] at hlim
  refine hlim.congr (fun ε ↦ ?_)
  ring

/-- Laplace ratio limit for co-area integrals as $\varepsilon \downarrow 0$: for continuous
bounded functions $g, h : \mathbb{R}^m \to \mathbb{R}$ with $h(0) \neq 0$,
$\big(\int_{\mathbb{R}^m} \exp(-|a|^2/(2\varepsilon^2)) g(a)\,da\big) /
\big(\int_{\mathbb{R}^m} \exp(-|a|^2/(2\varepsilon^2)) h(a)\,da\big) \to g(0)/h(0)$
(Equations (A.1)–(A.2) and (1.4)–(1.5)). -/
theorem tendsto_laplace_ratio {m : ℕ} {g h : (Fin m → ℝ) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ C, ∀ a, |g a| ≤ C)
    (hh_cont : Continuous h) (hh_bdd : ∃ C, ∀ a, |h a| ≤ C)
    (hh0 : h 0 ≠ 0) :
    Tendsto
      (fun ε ↦
        (∫ a : Fin m → ℝ, Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) * g a) /
          (∫ a : Fin m → ℝ, Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) * h a))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0 / h 0)) := by
  have hg_lim := tendsto_gaussian_approxIdentity hg_cont hg_bdd
  have hh_lim := tendsto_gaussian_approxIdentity hh_cont hh_bdd
  have hdiv := hg_lim.div hh_lim hh0
  refine hdiv.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
  have hc : ((2 * Real.pi) ^ ((m : ℝ) / 2) * ε ^ m)⁻¹ ≠ 0 := by positivity
  exact mul_div_mul_left _ _ hc

private lemma integrable_exp_neg_sum_sq_mul_bounded {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    (hψ_cont : Continuous ψ) (hψ_bdd : ∃ C, ∀ a, |ψ a| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    Integrable fun a : Fin m → ℝ ↦
      Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) * ψ a := by
  rcases hψ_bdd with ⟨C, hC⟩
  let K : (Fin m → ℝ) → ℝ := fun a ↦
    ∏ i : Fin m, Real.exp (-(2 * ε ^ 2)⁻¹ * (a i) ^ 2)
  have hK_int : Integrable K :=
    Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (by positivity)
  refine (hK_int.const_mul C).mono'
    ((by fun_prop : Continuous fun a : Fin m → ℝ ↦
      Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) * ψ a).aestronglyMeasurable)
    (ae_of_all _ fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm, exp_neg_sum_sq_div_eq_prod]
  exact mul_le_mul_of_nonneg_right (hC a) (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)

/-- **Target distribution in the soft-constraints limit (Equations (1.4)–(1.5) and (A.1)–(A.2))**:
as $\varepsilon \downarrow 0$, the normalized soft-constraint expectation
$\int_{\mathbb{R}^{d_a}} \varphi(x) \pi_\varepsilon(dx)$ converges to the hard-surface expectation
$\int_S \varphi(x) \pi_s(dx)$ where
$\pi_s(dx) \propto \det(\nabla q(x)^T \nabla q(x))^{-1/2} \sigma(dx)$. -/
theorem tendsto_softConstraints_limit {d_a m : ℕ}
    {q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m)}
    (hq_diff : ∀ x, DifferentiableAt ℝ q x)
    (hq_rank : ∀ x, ((jacobianTranspose q x)ᵀ * jacobianTranspose q x).PosDef)
    {φ : EuclideanSpace ℝ (Fin d_a) → ℝ} (hφ_meas : Measurable φ)
    (hZ_int : ∀ ε > 0, Integrable (fun x ↦ softDensity q ε x))
    (hφ_int : ∀ ε > 0, Integrable (fun x ↦ φ x * softDensity q ε x))
    (hh_fib_int : ∀ a : Fin m → ℝ,
      IntegrableOn (regimeTwoDensity q 1) {x | q x = WithLp.toLp 2 a} μHE[d_a - m])
    (hg_fib_int : ∀ a : Fin m → ℝ,
      IntegrableOn (fun x ↦ φ x * regimeTwoDensity q 1 x)
        {x | q x = WithLp.toLp 2 a} μHE[d_a - m])
    (hh_cont : Continuous fun a : Fin m → ℝ ↦
      ∫ x in {x | q x = WithLp.toLp 2 a}, regimeTwoDensity q 1 x ∂μHE[d_a - m])
    (hh_bdd : ∃ C, ∀ a : Fin m → ℝ,
      |∫ x in {x | q x = WithLp.toLp 2 a}, regimeTwoDensity q 1 x ∂μHE[d_a - m]| ≤ C)
    (hg_cont : Continuous fun a : Fin m → ℝ ↦
      ∫ x in {x | q x = WithLp.toLp 2 a}, φ x * regimeTwoDensity q 1 x ∂μHE[d_a - m])
    (hg_bdd : ∃ C, ∀ a : Fin m → ℝ,
      |∫ x in {x | q x = WithLp.toLp 2 a}, φ x * regimeTwoDensity q 1 x ∂μHE[d_a - m]| ≤ C)
    (hh0 : (∫ x in constraintSurface q, regimeTwoDensity q 1 x ∂μHE[d_a - m]) ≠ 0) :
    Tendsto
      (fun ε ↦ (∫ x, φ x * softDensity q ε x) / (∫ x, softDensity q ε x))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((∫ x in constraintSurface q,
          φ x * regimeTwoDensity q 1 x ∂μHE[d_a - m]) /
        (∫ x in constraintSurface q,
          regimeTwoDensity q 1 x ∂μHE[d_a - m]))) := by
  let g : (Fin m → ℝ) → ℝ := fun a ↦
    ∫ x in {x | q x = WithLp.toLp 2 a}, φ x * regimeTwoDensity q 1 x ∂μHE[d_a - m]
  let h : (Fin m → ℝ) → ℝ := fun a ↦
    ∫ x in {x | q x = WithLp.toLp 2 a}, regimeTwoDensity q 1 x ∂μHE[d_a - m]
  have hfib0 : {x | q x = WithLp.toLp 2 (0 : Fin m → ℝ)} = constraintSurface q := by
    ext x
    simp [constraintSurface_def]
  have hg0 : g 0 = ∫ x in constraintSurface q, φ x * regimeTwoDensity q 1 x ∂μHE[d_a - m] := by
    dsimp only [g]
    rw [hfib0]
  have hh0' : h 0 = ∫ x in constraintSurface q, regimeTwoDensity q 1 x ∂μHE[d_a - m] := by
    dsimp only [h]
    rw [hfib0]
  have hh0_ne : h 0 ≠ 0 := by rwa [hh0']
  have hlim : Tendsto
      (fun ε ↦
        (∫ a : Fin m → ℝ, Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) * g a) /
          (∫ a : Fin m → ℝ, Real.exp (-(∑ i : Fin m, (a i) ^ 2) / (2 * ε ^ 2)) * h a))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0 / h 0)) :=
    tendsto_laplace_ratio hg_cont hg_bdd hh_cont hh_bdd hh0_ne
  rw [hg0, hh0'] at hlim
  refine hlim.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
  have hnum := integral_mul_softDensity_eq_coarea hq_diff hq_rank hφ_meas hφ_int hg_fib_int
    (fun δ hδ ↦ integrable_exp_neg_sum_sq_mul_bounded hg_cont hg_bdd hδ) hε
  have hden := integral_mul_softDensity_eq_coarea hq_diff hq_rank
    (ψ := fun _ ↦ (1 : ℝ)) measurable_const
    (fun δ hδ ↦ by simpa only [one_mul] using hZ_int δ hδ)
    (fun a ↦ by simpa only [one_mul] using hh_fib_int a)
    (fun δ hδ ↦ by
      simpa only [one_mul] using integrable_exp_neg_sum_sq_mul_bounded hh_cont hh_bdd hδ) hε
  simp only [one_mul] at hden
  rw [hnum, hden]

end Papers.arxiv_2206_05644
