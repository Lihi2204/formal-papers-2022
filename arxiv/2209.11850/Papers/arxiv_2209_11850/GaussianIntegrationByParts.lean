module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira Herbst, "Griffiths inequalities for
   non-interacting rotors", arXiv:2209.11850 (v1), https://arxiv.org/abs/2209.11850. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11850.GaussianGriffiths
public import Papers.arxiv_2209_11850.GaussianOrnsteinUhlenbeck
public import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.Exponential.Derivative
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Kronecker Exponential Factorization, Mehler Covariance Positivity, and Gaussian IBP

This module establishes the Kronecker product structure of the Ornstein–Uhlenbeck drift and
Mehler covariance matrices, entrywise non-negativity of the Mehler noise covariance for
ferromagnetic couplings, and multivariate Gaussian integration by parts on
`EuclideanSpace ℝ ι` and `GaussianSpinConfig n N`.

## Main declarations

- `ouDriftMatrix_eq_kronecker`, `ouCovDiff_eq_kronecker`: Kronecker product factorizations of
  $e^{-t\widetilde{F}}$ and $C_t = \Sigma - e^{-t\widetilde{F}} \Sigma e^{-t\widetilde{F}}$.
- `inv_sub_exp_mul_inv_mul_exp_eq_integral`, `ouCovDiff_nonneg`: integral representation
  $F^{-1} - e^{-tF} F^{-1} e^{-tF} = \int_0^{2t} e^{-sF}\, ds$ and entrywise non-negativity
  of $C_t$ for ferromagnetic $F$ and $t \ge 0$.
- `stdGaussian_eq_map_pi`, `integral_coord_mul_eq_integral_fderiv_stdGaussian`,
  `integral_matrix_mul_stdGaussian`: characteristic-function identification of `stdGaussian`
  with the product of 1D standard Gaussians and multivariate Gaussian integration by parts.

## Source correspondence

- `main.tex` (`arXiv:2209.11850v1`, Section 3, line 520):
  - Kronecker Mehler covariance positivity and Gaussian Wick/IBP machinery:
    `ouDriftMatrix_eq_kronecker`, `ouCovDiff_eq_kronecker`,
    `inv_sub_exp_mul_inv_mul_exp_eq_integral`, `ouCovDiff_nonneg`,
    `integral_coord_mul_eq_integral_fderiv_stdGaussian`, `integral_matrix_mul_stdGaussian`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology NormedSpace
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Kronecker MatrixOrder Matrix

namespace Papers.arxiv_2209_11850

section KroneckerAndGaussianIBP

open scoped Matrix.Norms.L2Operator

private lemma kronecker_one_pow {n N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    ∀ k : ℕ, (M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) ^ k =
      (M ^ k) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  | 0 => by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [pow_zero, Matrix.one_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  | k + 1 => by
    rw [pow_succ, pow_succ, kronecker_one_pow M k, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Kronecker product factorization `ouDriftMatrix n N F t = exp((-t) • F) ⊗ₖ 1`. -/
theorem ouDriftMatrix_eq_kronecker (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    ouDriftMatrix n N F t = NormedSpace.exp ((-t) • F) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
  let : NormedAlgebra ℝ (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :=
    Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :=
    .restrictScalars ℚ ℝ _
  let K : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
    { toFun := fun M ↦ M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
      map_add' := fun A B ↦ by
        ext ⟨i, a⟩ ⟨j, b⟩
        simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
        split_ifs <;> ring
      map_smul' := fun c A ↦ by
        ext ⟨i, a⟩ ⟨j, b⟩
        simp only [RingHom.id_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, smul_eq_mul]
        split_ifs <;> ring }
  have hK_cont : Continuous K := by
    refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
    change Continuous fun M : Matrix (Fin N) (Fin N) ℝ ↦
      M p.1 q.1 * (1 : Matrix (Fin n) (Fin n) ℝ) p.2 q.2
    fun_prop
  have hsmul : (-t) • gaussianCouplingKronecker n N F = K ((-t) • F) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [K, LinearMap.coe_mk, AddHom.coe_mk, gaussianCouplingKronecker_def,
      Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hser1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((-t) • gaussianCouplingKronecker n N F)
  have hser2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((-t) • F)).map
    K.toAddMonoidHom hK_cont
  change NormedSpace.exp ((-t) • gaussianCouplingKronecker n N F) =
    K.toAddMonoidHom (NormedSpace.exp ((-t) • F))
  rw [← hser1.tsum_eq, ← hser2.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  change ((k.factorial : ℝ)⁻¹ • ((-t) • gaussianCouplingKronecker n N F) ^ k) =
    K ((k.factorial : ℝ)⁻¹ • ((-t) • F) ^ k)
  have hms := K.map_smul (k.factorial : ℝ)⁻¹ (((-t) • F) ^ k)
  rw [hsmul, hms]
  congr 1
  exact kronecker_one_pow ((-t) • F) k

/-- Kronecker product factorization of the Mehler noise covariance
`ouCovDiff n N F t = (F⁻¹ - exp((-t) • F) * F⁻¹ * exp((-t) • F)) ⊗ₖ 1`. -/
theorem ouCovDiff_eq_kronecker (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    ouCovDiff n N F t =
      (F⁻¹ - NormedSpace.exp ((-t) • F) * F⁻¹ * NormedSpace.exp ((-t) • F)) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [ouCovDiff_def, gaussianSpinCov_eq_kronecker, ouDriftMatrix_eq_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> ring

private lemma integrableOn_exp_neg_smul_Ioi {N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : F.PosDef) :
    IntegrableOn (fun s : ℝ ↦ NormedSpace.exp ((-s) • F)) (Ioi 0) := by
  let : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
  obtain ⟨C, μ, _, hμ, hbound⟩ := exists_norm_exp_neg_smul_le hF
  have hint_exp : IntegrableOn (fun s : ℝ ↦ C * Real.exp (-μ * s)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0).const_mul C
  exact hint_exp.mono'
    (by fun_prop : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • F)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ hbound s hs.le)

/-- Integral representation
$F^{-1} - e^{-tF} F^{-1} e^{-tF} = \int_0^{2t} e^{-sF}\, ds$ for $t \ge 0$. -/
theorem inv_sub_exp_mul_inv_mul_exp_eq_integral {N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : F.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    F⁻¹ - NormedSpace.exp ((-t) • F) * F⁻¹ * NormedSpace.exp ((-t) • F) =
      ∫ s in Ioc 0 (2 * t), NormedSpace.exp ((-s) • F) := by
  let : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
  have hint0 : IntegrableOn (fun s : ℝ ↦ NormedSpace.exp ((-s) • F)) (Ioi 0) :=
    integrableOn_exp_neg_smul_Ioi hF
  let L : Matrix (Fin N) (Fin N) ℝ →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ) (NormedSpace.exp ((-t) • F))).comp
      ((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ)).flip (NormedSpace.exp ((-t) • F)))
  have hL_apply : ∀ M : Matrix (Fin N) (Fin N) ℝ,
      L M = NormedSpace.exp ((-t) • F) * M * NormedSpace.exp ((-t) • F) := fun M ↦ by
    simp [L, Matrix.mul_assoc]
  have hconj : NormedSpace.exp ((-t) • F) * F⁻¹ * NormedSpace.exp ((-t) • F) =
      ∫ s in Ioi (2 * t), NormedSpace.exp ((-s) • F) := by
    rw [← hL_apply, ← integral_exp_neg_smul_Ioi_eq_inv hF, ← L.integral_comp_comm hint0]
    have hshift : (∫ s in Ioi (0 : ℝ), L (NormedSpace.exp ((-s) • F))) =
        ∫ s in Ioi (0 : ℝ), NormedSpace.exp ((-(s + 2 * t)) • F) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [hL_apply]
      have hcomm1 : Commute ((-t) • F) ((-s) • F) :=
        ((Commute.refl F).smul_left (-t)).smul_right (-s)
      have hcomm2 : Commute ((-t - s) • F) ((-t) • F) :=
        ((Commute.refl F).smul_left (-t - s)).smul_right (-t)
      calc NormedSpace.exp ((-t) • F) * NormedSpace.exp ((-s) • F) * NormedSpace.exp ((-t) • F)
          = NormedSpace.exp ((-t) • F + (-s) • F) * NormedSpace.exp ((-t) • F) := by
              rw [← NormedSpace.exp_add_of_commute hcomm1]
        _ = NormedSpace.exp ((-t - s) • F) * NormedSpace.exp ((-t) • F) := by
              rw [← add_smul, sub_eq_add_neg]
        _ = NormedSpace.exp ((-t - s) • F + (-t) • F) :=
              (NormedSpace.exp_add_of_commute hcomm2).symm
        _ = NormedSpace.exp ((-(s + 2 * t)) • F) := by
              rw [← add_smul]
              congr 2
              ring
    rw [hshift]
    have hmap : Measure.map (fun s : ℝ ↦ s + 2 * t) (volume.restrict (Ioi (0 : ℝ))) =
        volume.restrict (Ioi (2 * t)) := by
      ext s hs
      rw [Measure.map_apply (measurable_add_const (2 * t)) hs,
        Measure.restrict_apply ((measurable_add_const (2 * t)) hs),
        Measure.restrict_apply hs]
      have hpre : (fun x : ℝ ↦ x + 2 * t) ⁻¹' s ∩ Ioi 0 =
          (fun x : ℝ ↦ x + 2 * t) ⁻¹' (s ∩ Ioi (2 * t)) := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Ioi]
        exact and_congr_right fun _ ↦ ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩
      rw [hpre]
      exact (measurePreserving_add_right (volume : Measure ℝ) (2 * t)).measure_preimage
        (hs.inter measurableSet_Ioi).nullMeasurableSet
    rw [← hmap, integral_map (measurable_add_const (2 * t)).aemeasurable
      (by fun_prop : Continuous fun u : ℝ ↦ NormedSpace.exp ((-u) • F)).aestronglyMeasurable]
  have hunion : Ioc (0 : ℝ) (2 * t) ∪ Ioi (2 * t) = Ioi 0 :=
    Ioc_union_Ioi_eq_Ioi (by linarith)
  have hint_union : IntegrableOn (fun s : ℝ ↦ NormedSpace.exp ((-s) • F))
      (Ioc (0 : ℝ) (2 * t) ∪ Ioi (2 * t)) := by
    rwa [hunion]
  have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint_union.mono_set subset_union_left) (hint_union.mono_set subset_union_right)
  rw [hunion, integral_exp_neg_smul_Ioi_eq_inv hF] at hsplit
  rw [hconj, hsplit, add_sub_cancel_right]

/-- Entrywise non-negativity of the Mehler noise covariance `ouCovDiff n N F t` for ferromagnetic
couplings $F$ and $t \ge 0$ (Herbst, Section 3, line 520). -/
theorem ouCovDiff_nonneg {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) {t : ℝ} (ht : 0 ≤ t) (p q : Fin N × Fin n) :
    0 ≤ ouCovDiff n N F t p q := by
  let : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℝ) := Matrix.l2OpNormedAlgebraReal
  rw [ouCovDiff_eq_kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs with hpq
  · rw [mul_one, inv_sub_exp_mul_inv_mul_exp_eq_integral hF.1 ht]
    let e : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
      (Matrix.entryLinearMap ℝ ℝ p.1 q.1).toContinuousLinearMap
    have hint : IntegrableOn (fun s : ℝ ↦ NormedSpace.exp ((-s) • F)) (Ioc 0 (2 * t)) :=
      (integrableOn_exp_neg_smul_Ioi hF.1).mono_set Ioc_subset_Ioi_self
    change 0 ≤ e (∫ s in Ioc (0 : ℝ) (2 * t), NormedSpace.exp ((-s) • F))
    rw [← e.integral_comp_comm hint]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
    exact exp_neg_smul_nonneg_of_isFerromagneticCoupling hF hs.1.le p.1 q.1
  · simp

/-- Identification of `stdGaussian (EuclideanSpace ℝ ι)` with the pushforward of the product of
1D standard Gaussians along `WithLp.toLp 2`. -/
theorem stdGaussian_eq_map_pi {ι : Type*} [Fintype ι] :
    stdGaussian (EuclideanSpace ℝ ι) =
      (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)).map (WithLp.toLp 2) := by
  apply Measure.ext_of_charFun
  ext ξ
  have hmeas : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable
  rw [charFun_stdGaussian, charFun_apply,
    integral_map hmeas.aemeasurable (by fun_prop)]
  have hprod : ∀ x : ι → ℝ,
      Complex.exp ((⟪WithLp.toLp 2 x, ξ⟫ : ℝ) * Complex.I) =
        ∏ i : ι, Complex.exp ((x i * ξ.ofLp i : ℝ) * Complex.I) := fun x ↦ by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_sum, Finset.sum_mul,
      Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 2
    rw [mul_comm]
  simp_rw [hprod]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun (i : ι) (t : ℝ) ↦ Complex.exp ((t * ξ.ofLp i : ℝ) * Complex.I))]
  have hfactor : ∀ i : ι,
      (∫ t : ℝ, Complex.exp ((t * ξ.ofLp i : ℝ) * Complex.I) ∂gaussianReal 0 1) =
        Complex.exp (-(ξ.ofLp i : ℂ) ^ 2 / 2) := fun i ↦ by
    have hcf : charFun (gaussianReal 0 1) (ξ.ofLp i) =
        Complex.exp (-(ξ.ofLp i : ℂ) ^ 2 / 2) := by
      rw [charFun_gaussianReal]
      simp [neg_div]
    rw [charFun_apply] at hcf
    simp only [RCLike.inner_apply, conj_trivial] at hcf
    convert hcf using 3 with t
    congr 2
    rw [mul_comm]
  simp_rw [hfactor, ← Complex.exp_sum]
  congr 1
  have hnorm : (‖ξ‖ : ℂ) ^ 2 = ∑ i : ι, (ξ.ofLp i : ℂ) ^ 2 := by
    have hr : ‖ξ‖ ^ 2 = ∑ i : ι, (ξ.ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    exact_mod_cast hr
  rw [hnorm, ← Finset.sum_neg_distrib, Finset.sum_div]

private lemma integral_coord_mul_stdGaussian_fin {d : ℕ} (i : Fin (d + 1))
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (hg : ContDiff ℝ 1 g)
    (hxg : Integrable (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ y.ofLp i * g y)
      (stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))))
    (hdg : Integrable (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
      fderiv ℝ g y (EuclideanSpace.single i 1))
      (stdGaussian (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∫ y : EuclideanSpace ℝ (Fin (d + 1)), y.ofLp i * g y
      ∂stdGaussian (EuclideanSpace ℝ (Fin (d + 1))) =
      ∫ y : EuclideanSpace ℝ (Fin (d + 1)), fderiv ℝ g y (EuclideanSpace.single i 1)
        ∂stdGaussian (EuclideanSpace ℝ (Fin (d + 1))) := by
  have hmeas : Measurable (WithLp.toLp 2 : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin (d + 1))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) ↦ ℝ)).measurable
  rw [stdGaussian_eq_map_pi] at hxg hdg ⊢
  rw [integral_map hmeas.aemeasurable hxg.aestronglyMeasurable,
    integral_map hmeas.aemeasurable hdg.aestronglyMeasurable]
  have hxg_pi : Integrable (fun x : Fin (d + 1) → ℝ ↦ x i * g (WithLp.toLp 2 x))
      (Measure.pi fun _ : Fin (d + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) :=
    (integrable_map_measure hxg.aestronglyMeasurable hmeas.aemeasurable).mp hxg
  have hdg_pi : Integrable (fun x : Fin (d + 1) → ℝ ↦
      fderiv ℝ g (WithLp.toLp 2 x) (EuclideanSpace.single i 1))
      (Measure.pi fun _ : Fin (d + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) :=
    (integrable_map_measure hdg.aestronglyMeasurable hmeas.aemeasurable).mp hdg
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) i
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : Fin (d + 1) ↦ (gaussianReal 0 1 : Measure ℝ))
      ((gaussianReal 0 1 : Measure ℝ).prod
        (Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))) :=
    MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (d + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) i
  have hxg_comp : Integrable
      ((fun p : ℝ × (Fin d → ℝ) ↦ p.1 * g (WithLp.toLp 2 (e.symm p))) ∘ e)
      (Measure.pi fun _ : Fin (d + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) :=
    hxg_pi.congr (ae_of_all _ fun x ↦ by simp [e])
  have hdg_comp : Integrable
      ((fun p : ℝ × (Fin d → ℝ) ↦
        fderiv ℝ g (WithLp.toLp 2 (e.symm p)) (EuclideanSpace.single i 1)) ∘ e)
      (Measure.pi fun _ : Fin (d + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) :=
    hdg_pi.congr (ae_of_all _ fun x ↦ by simp [e])
  have hsplit_lhs :
      (∫ x : Fin (d + 1) → ℝ, x i * g (WithLp.toLp 2 x)
        ∂Measure.pi fun _ : Fin (d + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) =
      ∫ z : Fin d → ℝ, ∫ t : ℝ,
        t * g (WithLp.toLp 2 (Fin.insertNth i t z))
        ∂gaussianReal 0 1
        ∂Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ) := by
    have h1 := hmp.integral_comp' (fun p : ℝ × (Fin d → ℝ) ↦
      p.1 * g (WithLp.toLp 2 (e.symm p)))
    have h2 : (fun x : Fin (d + 1) → ℝ ↦ (e x).1 * g (WithLp.toLp 2 (e.symm (e x)))) =
        fun x : Fin (d + 1) → ℝ ↦ x i * g (WithLp.toLp 2 x) := by
      ext x
      simp [e]
    rw [h2] at h1
    rw [h1, integral_prod_symm]
    · rfl
    · exact (hmp.integrable_comp_emb e.measurableEmbedding).mp hxg_comp
  have hsplit_rhs :
      (∫ x : Fin (d + 1) → ℝ, fderiv ℝ g (WithLp.toLp 2 x) (EuclideanSpace.single i 1)
        ∂Measure.pi fun _ : Fin (d + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) =
      ∫ z : Fin d → ℝ, ∫ t : ℝ,
        fderiv ℝ g (WithLp.toLp 2 (Fin.insertNth i t z)) (EuclideanSpace.single i 1)
        ∂gaussianReal 0 1
        ∂Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ) := by
    have h1 := hmp.integral_comp' (fun p : ℝ × (Fin d → ℝ) ↦
      fderiv ℝ g (WithLp.toLp 2 (e.symm p)) (EuclideanSpace.single i 1))
    have h2 : (fun x : Fin (d + 1) → ℝ ↦
        fderiv ℝ g (WithLp.toLp 2 (e.symm (e x))) (EuclideanSpace.single i 1)) =
        fun x : Fin (d + 1) → ℝ ↦ fderiv ℝ g (WithLp.toLp 2 x) (EuclideanSpace.single i 1) := by
      ext x; simp [e]
    rw [h2] at h1
    rw [h1, integral_prod_symm]
    · rfl
    · exact (hmp.integrable_comp_emb e.measurableEmbedding).mp hdg_comp
  have hmp_swap : MeasurePreserving (e.trans MeasurableEquiv.prodComm)
      (Measure.pi fun _ : Fin (d + 1) ↦ (gaussianReal 0 1 : Measure ℝ))
      ((Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)).prod
        (gaussianReal 0 1 : Measure ℝ)) :=
    hmp.trans Measure.measurePreserving_swap
  have hxg_swap : Integrable
      ((fun p : (Fin d → ℝ) × ℝ ↦ p.2 * g (WithLp.toLp 2 (Fin.insertNth i p.2 p.1))) ∘
        (e.trans MeasurableEquiv.prodComm))
      (Measure.pi fun _ : Fin (d + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) :=
    hxg_pi.congr (ae_of_all _ fun x ↦ by simp [e, MeasurableEquiv.prodComm])
  have hdg_swap : Integrable
      ((fun p : (Fin d → ℝ) × ℝ ↦
        fderiv ℝ g (WithLp.toLp 2 (Fin.insertNth i p.2 p.1)) (EuclideanSpace.single i 1)) ∘
        (e.trans MeasurableEquiv.prodComm))
      (Measure.pi fun _ : Fin (d + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) :=
    hdg_pi.congr (ae_of_all _ fun x ↦ by simp [e, MeasurableEquiv.prodComm])
  have hae_lhs : ∀ᵐ z ∂(Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)),
      Integrable (fun t : ℝ ↦ t * g (WithLp.toLp 2 (Fin.insertNth i t z)))
        (gaussianReal 0 1) :=
    ((hmp_swap.integrable_comp_emb
      (e.trans MeasurableEquiv.prodComm).measurableEmbedding).mp hxg_swap).prod_right_ae
  have hae_rhs : ∀ᵐ z ∂(Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)),
      Integrable (fun t : ℝ ↦
        fderiv ℝ g (WithLp.toLp 2 (Fin.insertNth i t z)) (EuclideanSpace.single i 1))
        (gaussianReal 0 1) :=
    ((hmp_swap.integrable_comp_emb
      (e.trans MeasurableEquiv.prodComm).measurableEmbedding).mp hdg_swap).prod_right_ae
  rw [hsplit_lhs, hsplit_rhs]
  refine integral_congr_ae ?_
  filter_upwards [hae_lhs, hae_rhs] with z hzl hzr
  let φ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) := fun t ↦ WithLp.toLp 2 (Fin.insertNth i t z)
  have hφ_aff : φ = fun t : ℝ ↦
      WithLp.toLp 2 (Fin.insertNth i 0 z) + t • EuclideanSpace.single i 1 := by
    ext t j
    simp only [φ, WithLp.ofLp_add, WithLp.ofLp_smul, PiLp.ofLp_single]
    refine Fin.succAboveCases i ?_ ?_ j
    · simp
    · intro k
      simp [Fin.succAbove_ne]
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (EuclideanSpace.single i 1) t := fun t ↦ by
    rw [hφ_aff]
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i 1)).const_add
      (WithLp.toLp 2 (Fin.insertNth i 0 z))
  have hderiv_eq : ∀ t : ℝ,
      deriv (fun s : ℝ ↦ g (φ s)) t =
        fderiv ℝ g (φ t) (EuclideanSpace.single i 1) := fun t ↦
    ((hg.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (hφ_deriv t)).deriv
  have h1d := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun t : ℝ ↦ g (φ t))
    (fun t ↦ (hg.differentiable one_ne_zero).differentiableAt.comp t (hφ_deriv t).differentiableAt)
    hzl (hzr.congr (ae_of_all _ fun t ↦ (hderiv_eq t).symm))
  simpa only [hderiv_eq] using h1d

/-- Coordinatewise Gaussian integration by parts on `EuclideanSpace ℝ ι`:
$\mathbb{E}[y_i g(y)] = \mathbb{E}[\partial_i g(y)]$ under `stdGaussian`. -/
theorem integral_coord_mul_eq_integral_fderiv_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (g : EuclideanSpace ℝ ι → ℝ) (hg : ContDiff ℝ 1 g)
    (hxg : Integrable (fun y : EuclideanSpace ℝ ι ↦ y.ofLp i * g y)
      (stdGaussian (EuclideanSpace ℝ ι)))
    (hdg : Integrable (fun y : EuclideanSpace ℝ ι ↦
      fderiv ℝ g y (EuclideanSpace.single i 1))
      (stdGaussian (EuclideanSpace ℝ ι))) :
    ∫ y : EuclideanSpace ℝ ι, y.ofLp i * g y ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ y : EuclideanSpace ℝ ι, fderiv ℝ g y (EuclideanSpace.single i 1)
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  let d : ℕ := Fintype.card ι - 1
  have hd : Fintype.card ι = d + 1 := (Nat.succ_pred_eq_of_pos hpos).symm
  let e : ι ≃ Fin (d + 1) := (Fintype.equivFin ι).trans (finCongr hd)
  let U : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun y ↦ WithLp.toLp 2 (fun j : ι ↦ y.ofLp (e j))
      invFun := fun x ↦ WithLp.toLp 2 (fun k : Fin (d + 1) ↦ x.ofLp (e.symm k))
      left_inv := fun y ↦ by ext k; simp
      right_inv := fun x ↦ by ext j; simp
      map_add' := fun _ _ ↦ by ext j; rfl
      map_smul' := fun _ _ ↦ by ext j; rfl
      norm_map' := fun y ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        exact Equiv.sum_comp e (fun k ↦ (y.ofLp k) ^ 2) }
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))).map U =
      stdGaussian (EuclideanSpace ℝ ι) := by
    apply Measure.ext_of_charFun
    ext ξ
    rw [charFun_stdGaussian, charFun_apply,
      integral_map U.continuous.measurable.aemeasurable (by fun_prop)]
    have hinner : ∀ y : EuclideanSpace ℝ (Fin (d + 1)),
        Complex.exp ((⟪U y, ξ⟫ : ℝ) * Complex.I) =
          Complex.exp ((⟪y, U.symm ξ⟫ : ℝ) * Complex.I) := fun y ↦ by
      rw [← U.inner_map_map y (U.symm ξ), U.apply_symm_apply]
    simp_rw [hinner]
    change charFun (stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))) (U.symm ξ) = _
    rw [charFun_stdGaussian, U.symm.norm_map]
  have hxg_map : Integrable (fun y : EuclideanSpace ℝ ι ↦ y.ofLp i * g y)
      ((stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))).map U) := by
    rwa [hmap]
  have hxg_u : Integrable (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
      y.ofLp (e i) * (g ∘ U) y) (stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have h1 := (integrable_map_measure hxg_map.aestronglyMeasurable
      U.continuous.measurable.aemeasurable).mp hxg_map
    refine h1.congr (ae_of_all _ fun y ↦ ?_)
    simp [U]
  have hsingle : U (EuclideanSpace.single (e i) 1) = EuclideanSpace.single i 1 := by
    ext j
    simp only [U, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, PiLp.ofLp_single, Pi.single_apply, e.apply_eq_iff_eq]
  have hderiv_u : ∀ y : EuclideanSpace ℝ (Fin (d + 1)),
      fderiv ℝ (g ∘ U) y (EuclideanSpace.single (e i) 1) =
        fderiv ℝ g (U y) (EuclideanSpace.single i 1) := fun y ↦ by
    have h1 := ((hg.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp y
      U.toContinuousLinearMap.hasFDerivAt).fderiv
    change fderiv ℝ (g ∘ U.toContinuousLinearMap) y (EuclideanSpace.single (e i) 1) = _
    rw [h1, ContinuousLinearMap.comp_apply]
    change fderiv ℝ g (U y) (U (EuclideanSpace.single (e i) 1)) = _
    rw [hsingle]
  have hdg_map : Integrable (fun y : EuclideanSpace ℝ ι ↦
      fderiv ℝ g y (EuclideanSpace.single i 1))
      ((stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))).map U) := by
    rwa [hmap]
  have hdg_u : Integrable (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
      fderiv ℝ (g ∘ U) y (EuclideanSpace.single (e i) 1))
      (stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have h1 := (integrable_map_measure hdg_map.aestronglyMeasurable
      U.continuous.measurable.aemeasurable).mp hdg_map
    refine h1.congr (ae_of_all _ fun y ↦ ?_)
    exact (hderiv_u y).symm
  conv_lhs => rw [← hmap]
  conv_rhs => rw [← hmap]
  rw [integral_map U.continuous.measurable.aemeasurable hxg_map.aestronglyMeasurable,
    integral_map U.continuous.measurable.aemeasurable hdg_map.aestronglyMeasurable]
  have h1d := integral_coord_mul_stdGaussian_fin (e i) (g ∘ U)
    (hg.comp U.toContinuousLinearEquiv.toContinuousLinearMap.contDiff) hxg_u hdg_u
  have hlhs : (∫ y : EuclideanSpace ℝ (Fin (d + 1)), (U y).ofLp i * g (U y)
      ∂stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))) =
      ∫ y : EuclideanSpace ℝ (Fin (d + 1)), y.ofLp (e i) * (g ∘ U) y
        ∂stdGaussian (EuclideanSpace ℝ (Fin (d + 1))) := rfl
  have hrhs : (∫ y : EuclideanSpace ℝ (Fin (d + 1)),
      fderiv ℝ g (U y) (EuclideanSpace.single i 1)
      ∂stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))) =
      ∫ y : EuclideanSpace ℝ (Fin (d + 1)),
        fderiv ℝ (g ∘ U) y (EuclideanSpace.single (e i) 1)
        ∂stdGaussian (EuclideanSpace ℝ (Fin (d + 1))) :=
    integral_congr_ae (ae_of_all _ fun y ↦ (hderiv_u y).symm)
  rw [hlhs, hrhs, h1d]

/-- Integrability of a finite sum of integrable functions. -/
theorem integrable_sum_of_forall_gtg {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset κ) {g : κ → α → ℝ} (hg : ∀ k ∈ s, Integrable (g k) μ) :
    Integrable (fun x ↦ ∑ k ∈ s, g k x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ k ∈ insert a s, g k x) = fun x ↦ g a x + ∑ k ∈ s, g k x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))

/-- Bochner integral commutes with finite sums of integrable functions. -/
theorem integral_sum_of_forall_gtg {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset κ) {g : κ → α → ℝ} (hg : ∀ k ∈ s, Integrable (g k) μ) :
    ∫ x, (∑ k ∈ s, g k x) ∂μ = ∑ k ∈ s, ∫ x, g k x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ k ∈ insert a s, g k x) = fun x ↦ g a x + ∑ k ∈ s, g k x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum, integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_sum_of_forall_gtg s fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)),
      ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk), Finset.sum_insert ha]

/-- Correlated Gaussian integration by parts for a Kronecker-factored covariance
$B B^T = M \otimes I_n$:
$\mathbb{E}[(By)_{j,a} P(By)] = \sum_{k} M_{j,k} \mathbb{E}[\partial_{(k,a)} P(By)]$. -/
theorem integral_matrix_mul_stdGaussian {n N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (hB : B * Bᵀ = M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
    (j : Fin N) (a : Fin n) (P : GaussianSpinConfig n N → ℝ) (hP : ContDiff ℝ 1 P)
    (hxP : ∀ p, Integrable (fun y : GaussianSpinConfig n N ↦
      y.ofLp p * P (Matrix.toEuclideanCLM (𝕜 := ℝ) B y))
      (stdGaussian (GaussianSpinConfig n N)))
    (hdP : ∀ q, Integrable (fun y : GaussianSpinConfig n N ↦
      fderiv ℝ P (Matrix.toEuclideanCLM (𝕜 := ℝ) B y) (EuclideanSpace.single q 1))
      (stdGaussian (GaussianSpinConfig n N))) :
    ∫ y : GaussianSpinConfig n N,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) B y).ofLp (j, a) *
        P (Matrix.toEuclideanCLM (𝕜 := ℝ) B y)
      ∂stdGaussian (GaussianSpinConfig n N) =
    ∑ k : Fin N, M j k *
      ∫ y : GaussianSpinConfig n N,
        fderiv ℝ P (Matrix.toEuclideanCLM (𝕜 := ℝ) B y)
          (EuclideanSpace.single (k, a) 1)
        ∂stdGaussian (GaussianSpinConfig n N) := by
  let BCLM := Matrix.toEuclideanCLM (𝕜 := ℝ) B
  have hBy : ∀ y : GaussianSpinConfig n N,
      (BCLM y).ofLp (j, a) * P (BCLM y) =
        ∑ p : Fin N × Fin n, B (j, a) p * (y.ofLp p * P (BCLM y)) := fun y ↦ by
    have hcoord : (BCLM y).ofLp (j, a) = ∑ p : Fin N × Fin n, B (j, a) p * y.ofLp p := by
      rw [Matrix.toEuclideanCLM_apply]; rfl
    rw [hcoord, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hBy_int : (∫ y : GaussianSpinConfig n N,
      (BCLM y).ofLp (j, a) * P (BCLM y) ∂stdGaussian (GaussianSpinConfig n N)) =
      ∫ y : GaussianSpinConfig n N,
        ∑ p : Fin N × Fin n, B (j, a) p * (y.ofLp p * P (BCLM y))
        ∂stdGaussian (GaussianSpinConfig n N) :=
    integral_congr_ae (ae_of_all _ hBy)
  rw [hBy_int, integral_sum_of_forall_gtg Finset.univ fun p _ ↦ (hxP p).const_mul (B (j, a) p)]
  have hsingleB : ∀ p : Fin N × Fin n,
      BCLM (EuclideanSpace.single p 1) =
        ∑ q : Fin N × Fin n, B q p • EuclideanSpace.single q 1 := fun p ↦ by
    ext q
    have hcoord : (BCLM (EuclideanSpace.single p 1)).ofLp q =
        ∑ r : Fin N × Fin n, B q r * (EuclideanSpace.single p 1).ofLp r := by
      rw [Matrix.toEuclideanCLM_apply]; rfl
    rw [hcoord, Finset.sum_eq_single p]
    · simp only [PiLp.ofLp_single, Pi.single_eq_same, mul_one, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul]
      rw [Finset.sum_eq_single q]
      · simp
      · intro r _ hrq; simp [Ne.symm hrq]
      · intro hq; exact (hq (Finset.mem_univ q)).elim
    · intro r _ hrp
      simp [Ne.symm hrp]
    · intro hp; exact (hp (Finset.mem_univ p)).elim
  have hderivP : ∀ (p : Fin N × Fin n) (y : GaussianSpinConfig n N),
      fderiv ℝ (fun z : GaussianSpinConfig n N ↦ P (BCLM z)) y (EuclideanSpace.single p 1) =
        ∑ q : Fin N × Fin n, B q p * fderiv ℝ P (BCLM y) (EuclideanSpace.single q 1) := fun p y ↦ by
    have h1 := ((hP.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp y
      BCLM.hasFDerivAt).fderiv
    change fderiv ℝ (P ∘ BCLM) y (EuclideanSpace.single p 1) = _
    rw [h1, ContinuousLinearMap.comp_apply, hsingleB p, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hterm : ∀ p : Fin N × Fin n,
      ∫ y : GaussianSpinConfig n N, y.ofLp p * P (BCLM y) ∂stdGaussian (GaussianSpinConfig n N) =
        ∑ q : Fin N × Fin n, B q p *
          ∫ y : GaussianSpinConfig n N, fderiv ℝ P (BCLM y) (EuclideanSpace.single q 1)
            ∂stdGaussian (GaussianSpinConfig n N) := fun p ↦ by
    have hdg_p : Integrable (fun y : GaussianSpinConfig n N ↦
        fderiv ℝ (fun z : GaussianSpinConfig n N ↦ P (BCLM z)) y (EuclideanSpace.single p 1))
        (stdGaussian (GaussianSpinConfig n N)) := by
      simp_rw [hderivP p]
      exact integrable_sum_of_forall_gtg Finset.univ fun q _ ↦ (hdP q).const_mul (B q p)
    rw [integral_coord_mul_eq_integral_fderiv_stdGaussian p (fun z ↦ P (BCLM z))
      (hP.comp BCLM.contDiff) (hxP p) hdg_p]
    simp_rw [hderivP p]
    rw [integral_sum_of_forall_gtg Finset.univ fun q _ ↦ (hdP q).const_mul (B q p)]
    refine Finset.sum_congr rfl fun q _ ↦ integral_const_mul _ _
  have hsum_eq : (∑ p : Fin N × Fin n, ∫ y : GaussianSpinConfig n N,
      B (j, a) p * (y.ofLp p * P (BCLM y)) ∂stdGaussian (GaussianSpinConfig n N)) =
      ∑ p : Fin N × Fin n, ∑ q : Fin N × Fin n,
        B (j, a) p * (B q p *
          ∫ y : GaussianSpinConfig n N, fderiv ℝ P (BCLM y) (EuclideanSpace.single q 1)
            ∂stdGaussian (GaussianSpinConfig n N)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_const_mul, hterm p, Finset.mul_sum]
  rw [hsum_eq, Finset.sum_comm]
  have hq_sum : ∀ q : Fin N × Fin n,
      (∑ p : Fin N × Fin n, B (j, a) p * (B q p *
        ∫ y : GaussianSpinConfig n N, fderiv ℝ P (BCLM y) (EuclideanSpace.single q 1)
          ∂stdGaussian (GaussianSpinConfig n N))) =
      (if a = q.2 then M j q.1 else 0) *
        ∫ y : GaussianSpinConfig n N, fderiv ℝ P (BCLM y) (EuclideanSpace.single q 1)
          ∂stdGaussian (GaussianSpinConfig n N) := fun q ↦ by
    have hfac : (∑ p : Fin N × Fin n, B (j, a) p * (B q p *
        ∫ y : GaussianSpinConfig n N, fderiv ℝ P (BCLM y) (EuclideanSpace.single q 1)
          ∂stdGaussian (GaussianSpinConfig n N))) =
        ((B * Bᵀ) (j, a) q) *
          ∫ y : GaussianSpinConfig n N, fderiv ℝ P (BCLM y) (EuclideanSpace.single q 1)
            ∂stdGaussian (GaussianSpinConfig n N) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hfac, hB]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp
  simp_rw [hq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte, mul_eq_mul_left_iff]
    left
    rfl
  · intro c _ hca
    simp [Ne.symm hca]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

end KroneckerAndGaussianIBP

end Papers.arxiv_2209_11850
end
