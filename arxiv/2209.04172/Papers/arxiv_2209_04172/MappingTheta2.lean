module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cuevas, Javier Álvarez-Vizoso,
   Carlos Beltrán, Ignacio Santamaría, Vít Tuček, and Gunnar Peters, "Constellations on the Sphere
   with Efficient Encoding-Decoding for Noncoherent Communications", arXiv:2209.04172 (v1),
   https://arxiv.org/abs/2209.04172. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Papers.arxiv_2209_04172.Defs
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2209_04172.MappingTheta1
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.Beta.Quantile
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Grass-Lattice Component Mapping $\vartheta_2$ (Gaussian-to-Ball Diffeomorphism)

This module formalizes the second component map $\vartheta_2 : \mathbb{C}^{T-1} \to
\mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$ of the Grass-Lattice constellation under standard Lean axioms:

1. **Smooth radial scaling $f_{T-1}$ and squared-norm inversion**: positivity and $C^\infty$
   regularity of $H_d(v)$ and $f_d(t)$, identification with the regularized incomplete gamma
   function $P(d, v)$, the ordinary differential equation $f_d(t)^{2d-1}(f_d(t) + t f_d'(t)) =
   e^{-t^2}/\Gamma(d+1)$ and asymptotic limit $\lim_{t \to \infty} t f_d(t) = 1$, strict
   monotonicity of $g_d(u) = u H_d(u)^{1/d}$, and $C^\infty$ inverse $g_d^{-1}$ on $[0, 1)$.
2. **Diffeomorphism, Jacobian, and measure transport**: global bijectivity and $C^\infty$
   regularity of $\vartheta_2$ and $\vartheta_2^{-1}$, exact Jacobian determinant
   $|\det D\vartheta_2(\mathbf{z})| = e^{-\|\mathbf{z}\|_2^2} / \Gamma(T)$, measure transport
   from $\mathcal{CN}(\mathbf{0}, \mathbf{I}_{T-1})$ to `unitBallMeasure (T - 1)`, the Gaussian
   expectation integral identity, and the $\chi^2_{2(T-1)}$, $\mathrm{Beta}(T-1, 1)$, and lower
   incomplete gamma radial identities.

## Main declarations

* `radialKernel_pos`, `radialKernel_eq_regularizedGamma`, `fRadial_eq_paper_formula`,
  `fRadial_ode`, `fRadial_ode_unique`, `fRadial_ode_unique_of_continuousAt`,
  `contDiff_radialKernel`, `contDiff_fRadial`, `contDiff_radialSqForward`,
  `strictMonoOn_radialSqForward`, `radialSqInverse_radialSqForward`,
  `radialSqForward_radialSqInverse`, `contDiffOn_radialSqInverse`.
* `euclidNormSq_vartheta2`, `vartheta2_mem_complexUnitBall`, `vartheta2Inv_vartheta2`,
  `vartheta2_vartheta2Inv`, `vartheta2_injective`, `contDiff_vartheta2`, `contDiffOn_vartheta2Inv`,
  `det_fderiv_vartheta2`, `absDet_fderiv_vartheta2`, `map_vartheta2_properComplexGaussianMeasure`,
  `integral_vartheta2_mul_exp_neg_normSq`, `hasLaw_vartheta2_properComplexGaussian`,
  `lemma_pointsunitball`.
* `map_two_mul_norm_sq_properComplexGaussian`, `hasLaw_two_mul_norm_sq_properComplexGaussian`,
  `cdf_chiSquared_two_mul_nat`, `vartheta2_eq_chiSquared_cdf_smul`, `map_norm_sq_unitBallMeasure`,
  `integral_rpow_mul_exp_neg_eq_lowerIncompleteGamma`,
  `integral_pow_mul_exp_neg_eq_lowerIncompleteGamma`.

## Source correspondence

* Section 3.3 (Mapping $\vartheta_2$ and Remark 1): `fRadial_eq_paper_formula`,
  `map_vartheta2_properComplexGaussianMeasure`, `hasLaw_vartheta2_properComplexGaussian`,
  `lemma_pointsunitball`, `hasLaw_two_mul_norm_sq_properComplexGaussian`,
  `cdf_chiSquared_two_mul_nat`, `vartheta2_eq_chiSquared_cdf_smul`, `map_norm_sq_unitBallMeasure`,
  `integral_rpow_mul_exp_neg_eq_lowerIncompleteGamma`.
* Appendix A: `fRadial_ode`, `fRadial_ode_unique`, `fRadial_ode_unique_of_continuousAt`,
  `absDet_fderiv_vartheta2`, `integral_vartheta2_mul_exp_neg_normSq`,
  `map_vartheta2_properComplexGaussianMeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Module Filter Real
open scoped Topology ENNReal NNReal ComplexOrder

namespace Papers.arxiv_2209_04172

private def coordProj (d : ℕ) (k : Fin d) : (Fin d → ℂ) →L[ℝ] ℂ :=
  ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ => ℂ) k

/-! ### 1. Smooth Radial Scaling $f_{T-1}$ and Squared-Norm Inversion -/

/-- For `1 ≤ d`, `radialKernel d v` is strictly positive for every real `v`. -/
theorem radialKernel_pos {d : ℕ} (hd : 1 ≤ d) (v : ℝ) : 0 < radialKernel d v := by
  have hfac : ((d - 1).factorial : ℝ) = Real.Gamma d := by
    have hcast : (d : ℝ) = ((d - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hd, Nat.cast_one, sub_add_cancel]
    rw [hcast, Real.Gamma_nat_eq_factorial]
  rw [radialKernel_def, hfac]
  refine mul_pos (inv_pos.2 (Real.Gamma_pos_of_pos (Nat.cast_pos.2 hd))) ?_
  exact intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
    (by fun_prop : ContinuousOn (fun σ : ℝ => σ ^ (d - 1) * Real.exp (-σ * v)) (Icc 0 1))
    (fun σ hσ => mul_nonneg (pow_nonneg hσ.1.le _) (Real.exp_pos _).le)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by positivity⟩

/-- For `1 ≤ d` and `0 < v`, $v^d H_d(v)$ equals the regularized lower incomplete gamma
function $P(d, v) = 1 - e^{-v} \sum_{k=0}^{d-1} \frac{v^k}{k!}$. -/
theorem radialKernel_eq_regularizedGamma {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 0 < v) :
    v ^ d * radialKernel d v = TauCeti.regularizedGamma d v ∧
      v ^ d * radialKernel d v =
        1 - Real.exp (-v) * ∑ k ∈ Finset.range d, v ^ k / (k.factorial : ℝ) := by
  have hsub : ∫ σ in (0 : ℝ)..1, σ ^ (d - 1) * Real.exp (-σ * v) =
      v⁻¹ * ∫ u in (0 : ℝ)..v, (u / v) ^ (d - 1) * Real.exp (-u) := by
    have h := intervalIntegral.integral_comp_mul_right
      (fun u : ℝ => (u / v) ^ (d - 1) * Real.exp (-u)) hv.ne' (a := (0 : ℝ)) (b := 1)
    simp only [zero_mul, one_mul, smul_eq_mul] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    rw [mul_div_cancel_right₀ _ hv.ne', neg_mul]
  have hpow : ∫ u in (0 : ℝ)..v, (u / v) ^ (d - 1) * Real.exp (-u) =
      (v ^ (d - 1))⁻¹ * ∫ u in (0 : ℝ)..v, u ^ (d - 1) * Real.exp (-u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [div_pow]; ring
  have hfac : v ^ d * (v⁻¹ * (v ^ (d - 1))⁻¹) = 1 := by
    have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
    have hne1 : v ≠ 0 := hv.ne'
    have hne2 : v ^ (d - 1) ≠ 0 := pow_ne_zero _ hne1
    calc v ^ d * (v⁻¹ * (v ^ (d - 1))⁻¹)
        = v ^ ((d - 1) + 1) * (v⁻¹ * (v ^ (d - 1))⁻¹) := by rw [← hd1]
      _ = (v ^ (d - 1) * v) * (v⁻¹ * (v ^ (d - 1))⁻¹) := by rw [pow_succ]
      _ = 1 := by field_simp
  have hgamma : ((d - 1).factorial : ℝ) = Real.Gamma d := by
    have hd1 : (d : ℝ) = ((d - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hd, Nat.cast_one, sub_add_cancel]
    rw [hd1, Real.Gamma_nat_eq_factorial]
  have hint : ∫ u in (0 : ℝ)..v, u ^ (d - 1) * Real.exp (-u) =
      TauCeti.lowerIncompleteGamma d v := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hv.le]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [← Real.rpow_natCast u (d - 1), Nat.cast_sub hd, Nat.cast_one]
  have h1 : v ^ d * radialKernel d v = TauCeti.regularizedGamma d v := by
    rw [radialKernel_def]
    calc v ^ d * (((d - 1).factorial : ℝ)⁻¹ * ∫ σ in (0 : ℝ)..1, σ ^ (d - 1) * Real.exp (-σ * v))
        = (v ^ d * (v⁻¹ * (v ^ (d - 1))⁻¹)) *
            (((d - 1).factorial : ℝ)⁻¹ * ∫ u in (0 : ℝ)..v, u ^ (d - 1) * Real.exp (-u)) := by
          rw [hsub, hpow]; ring
      _ = TauCeti.regularizedGamma d v := by
          rw [hfac, one_mul, hgamma, hint, TauCeti.regularizedGamma_eq_div, div_eq_inv_mul]
  refine ⟨h1, h1.trans (TauCeti.regularizedGamma_natCast (by omega) hv.le)⟩

/-- For `1 ≤ d` and `0 < t`, `fRadial d t` agrees with the paper's integral and finite-sum
formulas. -/
theorem fRadial_eq_paper_formula {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) :
    fRadial d t =
      (1 / t) * ((2 * (d : ℝ) / Real.Gamma (d + 1)) *
        ∫ s in (0 : ℝ)..t, s ^ (2 * d - 1) * Real.exp (-s ^ 2)) ^ (1 / (2 * (d : ℝ))) ∧
    fRadial d t =
      (1 / t) * (1 - Real.exp (-t ^ 2) *
        ∑ k ∈ Finset.range d, t ^ (2 * k) / (k.factorial : ℝ)) ^ (1 / (2 * (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hker := radialKernel_eq_regularizedGamma hd ht2
  have hker_eq : radialKernel d (t ^ 2) =
      (t ^ (2 * d))⁻¹ * TauCeti.regularizedGamma d (t ^ 2) := by
    have hpow : (t ^ 2) ^ d = t ^ (2 * d) := by rw [← pow_mul]
    rw [← hker.1, hpow, inv_mul_cancel_left₀ (pow_ne_zero _ ht.ne')]
  have hrpow_t : ((t ^ (2 * d))⁻¹) ^ (1 / (2 * (d : ℝ))) = 1 / t := by
    have hexp : (2 * d : ℕ) = (2 * (d : ℝ)) := by push_cast; rfl
    rw [← Real.rpow_natCast t (2 * d), hexp, ← Real.inv_rpow ht.le,
      ← Real.rpow_mul (inv_nonneg.2 ht.le), mul_one_div_cancel (by positivity),
      Real.rpow_one, one_div]
  have hf_reg : fRadial d t =
      (1 / t) * (TauCeti.regularizedGamma d (t ^ 2)) ^ (1 / (2 * (d : ℝ))) := by
    rw [fRadial_def, hker_eq, Real.mul_rpow (inv_nonneg.2 (pow_nonneg ht.le _))
      (TauCeti.regularizedGamma_nonneg d (t ^ 2)), hrpow_t]
  have h2 : fRadial d t =
      (1 / t) * (1 - Real.exp (-t ^ 2) *
        ∑ k ∈ Finset.range d, t ^ (2 * k) / (k.factorial : ℝ)) ^ (1 / (2 * (d : ℝ))) := by
    have hsum : (∑ k ∈ Finset.range d, (t ^ 2) ^ k / (k.factorial : ℝ)) =
        ∑ k ∈ Finset.range d, t ^ (2 * k) / (k.factorial : ℝ) :=
      Finset.sum_congr rfl fun k _ => by rw [← pow_mul]
    rw [hf_reg, ← hker.1, hker.2, hsum]
  have hsub : TauCeti.lowerIncompleteGamma d (t ^ 2) =
      2 * ∫ s in (0 : ℝ)..t, s ^ (2 * d - 1) * Real.exp (-s ^ 2) := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral ht2.le]
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hd)
    have hg_cont : Continuous (fun u : ℝ => u ^ ((d : ℝ) - 1) * Real.exp (-u)) :=
      (continuous_id.rpow_const fun _ => Or.inr hd1).mul (Real.continuous_exp.comp continuous_neg)
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := t)
      (f := fun s : ℝ => s ^ 2) (f' := fun s : ℝ => 2 * s)
      (g := fun u : ℝ => u ^ ((d : ℝ) - 1) * Real.exp (-u))
      (fun s _ => by simpa using (hasDerivAt_pow 2 s))
      (by fun_prop) hg_cont.continuousOn
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hcomp_apply :
        ((fun u : ℝ => u ^ ((d : ℝ) - 1) * Real.exp (-u)) ∘ fun s : ℝ => s ^ 2) s =
          (s ^ 2) ^ ((d : ℝ) - 1) * Real.exp (-s ^ 2) := rfl
    rw [hcomp_apply]
    have hexp : ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hd, Nat.cast_one]
    have hexp2 : 1 + 2 * (d - 1) = 2 * d - 1 := by omega
    rw [hexp, Real.rpow_natCast, ← pow_mul]
    calc s ^ (2 * (d - 1)) * Real.exp (-s ^ 2) * (2 * s)
        = 2 * ((s ^ 1 * s ^ (2 * (d - 1))) * Real.exp (-s ^ 2)) := by ring
      _ = 2 * (s ^ (2 * d - 1) * Real.exp (-s ^ 2)) := by rw [← pow_add, hexp2]
  have h1 : fRadial d t =
      (1 / t) * ((2 * (d : ℝ) / Real.Gamma (d + 1)) *
        ∫ s in (0 : ℝ)..t, s ^ (2 * d - 1) * Real.exp (-s ^ 2)) ^ (1 / (2 * (d : ℝ))) := by
    rw [hf_reg, TauCeti.regularizedGamma_eq_div, hsub, Real.Gamma_add_one hd_pos.ne']
    congr 2; field_simp
  exact ⟨h1, h2⟩

/-- `radialKernel d` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_radialKernel (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (radialKernel d) := by
  let α := Icc (0 : ℝ) 1
  have hcomp : CompactSpace α := isCompact_iff_compactSpace.mp isCompact_Icc
  let μ : Measure α := Measure.comap Subtype.val volume
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ hs => measurableSet_Icc.subtype_image hs) _ MeasurableSet.univ,
      Set.image_univ, Subtype.range_coe_subtype]
    change volume (Icc (0 : ℝ) 1) < ⊤
    simp
  let F : ℝ × ℝ → ℝ := fun p => p.2 ^ (d - 1) * Real.exp (-p.2 * p.1)
  have hs := TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μ) (g := fun _ : α => (1 : ℝ))
    (integrable_const 1) continuous_subtype_val isOpen_univ
    (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) F).contDiffOn (U := Set.univ) (fun _ _ _ => trivial)
  have hint_eq : ∀ v : ℝ, (∫ y : α, (1 : ℝ) • F (v, y.1) ∂μ) =
      ∫ σ in (0 : ℝ)..1, σ ^ (d - 1) * Real.exp (-σ * v) := fun v => by
    have h1 : (fun y : α => (1 : ℝ) • F (v, y.1)) = fun y : α => F (v, y.1) :=
      funext fun _ => one_smul ℝ _
    have hmap : Measure.map (Subtype.val : α → ℝ) μ = volume.restrict (Icc 0 1) :=
      map_comap_subtype_coe measurableSet_Icc _
    have hint_coe : (∫ y : α, F (v, y.1) ∂μ) = ∫ σ in Icc (0 : ℝ) 1, F (v, σ) := by
      rw [← hmap, (MeasurableEmbedding.subtype_coe measurableSet_Icc).integral_map]
    rw [h1, hint_coe, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [contDiffOn_univ] at hs
  have hker_eq : radialKernel d = fun v => ((d - 1).factorial : ℝ)⁻¹ *
      ∫ y : α, (1 : ℝ) • F (v, y.1) ∂μ := funext fun v => by rw [radialKernel_def, hint_eq]
  rw [hker_eq]
  exact contDiff_const.mul hs

private theorem contDiff_radialPow {d : ℕ} (hd : 1 ≤ d) (p : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => (radialKernel d u) ^ p) := by
  rw [← contDiffOn_univ]
  intro u _
  exact ((Real.contDiffAt_rpow_const_of_ne (radialKernel_pos hd u).ne').comp u
    ((contDiff_radialKernel d).contDiffAt)).contDiffWithinAt

/-- For `1 ≤ d`, `fRadial d` is smooth ($C^\infty$) on all of $\mathbb{R}$. -/
theorem contDiff_fRadial {d : ℕ} (hd : 1 ≤ d) : ContDiff ℝ (⊤ : ℕ∞) (fRadial d) := by
  rw [funext (fRadial_def d)]
  exact (contDiff_radialPow hd (1 / (2 * (d : ℝ)))).comp (contDiff_id.pow 2)

private theorem hasDerivAt_radialKernel {d : ℕ} (hd : 1 ≤ d) (v : ℝ) :
    HasDerivAt (radialKernel d)
      (-(((d - 1).factorial : ℝ)⁻¹ * ∫ σ in (0 : ℝ)..1, σ ^ d * Real.exp (-σ * v))) v := by
  let G : ℝ × ℝ → ℝ := fun p => p.2 ^ (d - 1) * Real.exp (-p.2 * p.1)
  have hG : ContDiffOn ℝ 1 G Set.univ :=
    ((by fun_prop : ContDiff ℝ (⊤ : ℕ∞) G).of_le (by simp)).contDiffOn
  have h := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG
    (x₀ := v) (a := (0 : ℝ)) (b := 1) (subset_univ _)).2
  have hfderiv : ∀ σ : ℝ, fderiv ℝ G (v, σ) (1, 0) = -(σ ^ d * Real.exp (-σ * v)) := fun σ => by
    have hslice : HasDerivAt (fun x : ℝ => G (x, σ)) (-(σ ^ d * Real.exp (-σ * v))) v := by
      have h1 := ((hasDerivAt_id v).const_mul (-σ)).exp.const_mul (σ ^ (d - 1))
      have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
      convert h1 using 1
      · funext x; simp [G]
      · simp only [id_eq]
        conv_lhs => rw [hd1, pow_succ]
        ring
    have hGd : DifferentiableAt ℝ G (v, σ) := (by fun_prop : Differentiable ℝ G) (v, σ)
    have hline : HasDerivAt (fun x : ℝ => (x, σ)) (1, 0) v :=
      (hasDerivAt_id v).prodMk (hasDerivAt_const v σ)
    have hcomp : HasDerivAt (fun x : ℝ => G (x, σ)) (fderiv ℝ G (v, σ) (1, 0)) v := by
      change HasDerivAt (G ∘ fun x : ℝ => (x, σ)) (fderiv ℝ G (v, σ) (1, 0)) v
      exact hGd.hasFDerivAt.comp_hasDerivAt v hline
    exact hcomp.unique hslice
  simp_rw [hfderiv, intervalIntegral.integral_neg] at h
  have hker : radialKernel d = fun x => ((d - 1).factorial : ℝ)⁻¹ *
      ∫ σ in (0 : ℝ)..1, G (x, σ) := rfl
  rw [hker, ← mul_neg]
  exact h.const_mul ((d - 1).factorial : ℝ)⁻¹

private theorem radialKernel_ode_identity {d : ℕ} (hd : 1 ≤ d) (v : ℝ) :
    (d : ℝ) * radialKernel d v + v * deriv (radialKernel d) v = Real.exp (-v) / Real.Gamma d := by
  have hftc : ∫ σ in (0 : ℝ)..1,
      ((d : ℝ) * σ ^ (d - 1) * Real.exp (-σ * v) - v * (σ ^ d * Real.exp (-σ * v))) =
      Real.exp (-v) := by
    have hderiv : ∀ σ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => s ^ d * Real.exp (-s * v))
          ((d : ℝ) * σ ^ (d - 1) * Real.exp (-σ * v) - v * (σ ^ d * Real.exp (-σ * v))) σ :=
      fun σ _ => by
        have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s * v)) (Real.exp (-σ * v) * (-v)) σ := by
          simpa [neg_mul] using ((hasDerivAt_id σ).neg.mul_const v).exp
        have h1 := (hasDerivAt_pow d σ).mul h2
        convert h1 using 1
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    simp [zero_pow (by omega : d ≠ 0)]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)] at hftc
  have h1 : (∫ σ in (0 : ℝ)..1, (d : ℝ) * σ ^ (d - 1) * Real.exp (-σ * v)) =
      (d : ℝ) * ∫ σ in (0 : ℝ)..1, σ ^ (d - 1) * Real.exp (-σ * v) := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  have h2 : (∫ σ in (0 : ℝ)..1, v * (σ ^ d * Real.exp (-σ * v))) =
      v * ∫ σ in (0 : ℝ)..1, σ ^ d * Real.exp (-σ * v) :=
    intervalIntegral.integral_const_mul _ _
  rw [h1, h2] at hftc
  have hgamma : ((d - 1).factorial : ℝ) = Real.Gamma d := by
    have hcast : (d : ℝ) = ((d - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hd, Nat.cast_one, sub_add_cancel]
    rw [hcast, Real.Gamma_nat_eq_factorial]
  rw [radialKernel_def, (hasDerivAt_radialKernel hd v).deriv, ← hgamma]
  calc (d : ℝ) * (((d - 1).factorial : ℝ)⁻¹ * ∫ σ in (0 : ℝ)..1, σ ^ (d - 1) * Real.exp (-σ * v)) +
        v * (-(((d - 1).factorial : ℝ)⁻¹ * ∫ σ in (0 : ℝ)..1, σ ^ d * Real.exp (-σ * v)))
      = ((d - 1).factorial : ℝ)⁻¹ *
          ((d : ℝ) * (∫ σ in (0 : ℝ)..1, σ ^ (d - 1) * Real.exp (-σ * v)) -
            v * ∫ σ in (0 : ℝ)..1, σ ^ d * Real.exp (-σ * v)) := by ring
    _ = Real.exp (-v) / ((d - 1).factorial : ℝ) := by rw [hftc, div_eq_inv_mul]

private theorem hasDerivAt_radialPow {d : ℕ} (hd : 1 ≤ d) (p u : ℝ) :
    HasDerivAt (fun x : ℝ => (radialKernel d x) ^ p)
      (p * (radialKernel d u) ^ (p - 1) * deriv (radialKernel d) u) u := by
  have h1 := (Real.hasDerivAt_rpow_const (p := p)
    (Or.inl (radialKernel_pos hd u).ne')).comp u (hasDerivAt_radialKernel hd u)
  have hderiv : deriv (radialKernel d) u =
      -(((d - 1).factorial : ℝ)⁻¹ * ∫ σ in (0 : ℝ)..1, σ ^ d * Real.exp (-σ * u)) :=
    (hasDerivAt_radialKernel hd u).deriv
  rwa [← hderiv] at h1

private theorem radialPow_ode_identity {d : ℕ} (hd : 1 ≤ d) (u : ℝ) :
    ((radialKernel d u) ^ (1 / (2 * (d : ℝ)))) ^ (2 * d - 1) *
        ((radialKernel d u) ^ (1 / (2 * (d : ℝ))) +
          2 * u * deriv (fun x : ℝ => (radialKernel d x) ^ (1 / (2 * (d : ℝ)))) u) =
      Real.exp (-u) / Real.Gamma (d + 1) := by
  set H := radialKernel d u
  have hH : 0 < H := radialKernel_pos hd u
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hderiv : deriv (fun x : ℝ => (radialKernel d x) ^ (1 / (2 * (d : ℝ)))) u =
      (1 / (2 * (d : ℝ))) * H ^ (1 / (2 * (d : ℝ)) - 1) * deriv (radialKernel d) u :=
    (hasDerivAt_radialPow hd (1 / (2 * (d : ℝ))) u).deriv
  have hpow1 : (H ^ (1 / (2 * (d : ℝ)))) ^ (2 * d - 1) =
      H ^ (((2 * d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH.le, mul_comm, mul_one_div]
  have hcast : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hadd1 : (((2 * d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) + (1 / (2 * (d : ℝ))) = 1 := by
    rw [hcast]; field_simp; ring
  have hadd2 : (((2 * d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) + (1 / (2 * (d : ℝ)) - 1) = 0 := by
    rw [hcast]; field_simp; ring
  rw [hderiv, hpow1]
  calc H ^ (((2 * d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) *
        (H ^ (1 / (2 * (d : ℝ))) +
          2 * u * ((1 / (2 * (d : ℝ))) * H ^ (1 / (2 * (d : ℝ)) - 1) * deriv (radialKernel d) u))
      = (H ^ (((2 * d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) * H ^ (1 / (2 * (d : ℝ)))) +
          (2 * u * (1 / (2 * (d : ℝ)))) *
            (H ^ (((2 * d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) * H ^ (1 / (2 * (d : ℝ)) - 1)) *
            deriv (radialKernel d) u := by ring
    _ = H ^ (1 : ℝ) + (u / d) * H ^ (0 : ℝ) * deriv (radialKernel d) u := by
          rw [← Real.rpow_add hH, hadd1, ← Real.rpow_add hH, hadd2]
          congr 2; field_simp
    _ = ((d : ℝ) * H + u * deriv (radialKernel d) u) / d := by
          simp only [Real.rpow_one, Real.rpow_zero, mul_one]; field_simp
    _ = Real.exp (-u) / Real.Gamma (d + 1) := by
          rw [radialKernel_ode_identity hd u, Real.Gamma_add_one hd_pos.ne']; ring

/-- **Appendix A ODE & Limit**: for `1 ≤ d`, `fRadial d` satisfies
$f_d(t)^{2d-1} (f_d(t) + t f_d'(t)) = \frac{e^{-t^2}}{\Gamma(d+1)}$ for all $t \in \mathbb{R}$,
and $\lim_{t \to \infty} t f_d(t) = 1$. -/
theorem fRadial_ode {d : ℕ} (hd : 1 ≤ d) :
    (∀ t : ℝ, fRadial d t ^ (2 * d - 1) * (fRadial d t + t * deriv (fRadial d) t) =
      Real.exp (-t ^ 2) / Real.Gamma (d + 1)) ∧
    Tendsto (fun t : ℝ => t * fRadial d t) atTop (𝓝 1) := by
  refine ⟨fun t => ?_, ?_⟩
  · let φ : ℝ → ℝ := fun u => (radialKernel d u) ^ (1 / (2 * (d : ℝ)))
    have hpow2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hφ0 : HasDerivAt φ (deriv φ (t ^ 2)) (t ^ 2) :=
      (hasDerivAt_radialPow hd (1 / (2 * (d : ℝ))) (t ^ 2)).differentiableAt.hasDerivAt
    have hφ_deriv : HasDerivAt (φ ∘ fun x : ℝ => x ^ 2) (deriv φ (t ^ 2) * (2 * t)) t :=
      HasDerivAt.comp (h := fun x : ℝ => x ^ 2) t hφ0 hpow2
    have hf_eq : fRadial d = φ ∘ fun x : ℝ => x ^ 2 := funext (fRadial_def d)
    rw [hf_eq, hφ_deriv.deriv]
    have hode := radialPow_ode_identity hd (t ^ 2)
    dsimp [φ]
    rw [← hode]
    ring
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
    have hcont : ContinuousAt (fun x : ℝ => x ^ (1 / (2 * (d : ℝ)))) 1 :=
      Real.continuousAt_rpow_const 1 (1 / (2 * (d : ℝ))) (Or.inl one_ne_zero)
    have hlim1 : Tendsto (fun t : ℝ => (TauCeti.regularizedGamma d (t ^ 2)) ^ (1 / (2 * (d : ℝ))))
        atTop (𝓝 1) := by
      have hcomp := hcont.tendsto.comp
        ((TauCeti.tendsto_regularizedGamma_atTop hd_pos).comp
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
      simpa [Function.comp_def] using hcomp
    refine hlim1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsum : (∑ k ∈ Finset.range d, (t ^ 2) ^ k / (k.factorial : ℝ)) =
        ∑ k ∈ Finset.range d, t ^ (2 * k) / (k.factorial : ℝ) :=
      Finset.sum_congr rfl fun k _ => by rw [← pow_mul]
    have hreg_eq : TauCeti.regularizedGamma d (t ^ 2) =
        1 - Real.exp (-t ^ 2) * ∑ k ∈ Finset.range d, t ^ (2 * k) / (k.factorial : ℝ) := by
      rw [← (radialKernel_eq_regularizedGamma hd (sq_pos_of_pos ht)).1,
        (radialKernel_eq_regularizedGamma hd (sq_pos_of_pos ht)).2, hsum]
    rw [(fRadial_eq_paper_formula hd ht).2, hreg_eq]
    field_simp

/-- **Appendix A ODE Uniqueness**: for `1 ≤ d`, `fRadial d` is the unique nonnegative solution on
$(0, \infty)$ of the differential equation
$f(t)^{2d-1}(f(t) + t f'(t)) = \frac{e^{-t^2}}{\Gamma(d+1)}$ satisfying
$\lim_{t \to \infty} t f(t) = 1$. -/
theorem fRadial_ode_unique {d : ℕ} (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hdiff : ∀ t > 0, DifferentiableAt ℝ f t)
    (hnonneg : ∀ t > 0, 0 ≤ f t)
    (hode : ∀ t > 0, f t ^ (2 * d - 1) * (f t + t * deriv f t) =
      Real.exp (-t ^ 2) / Real.Gamma (d + 1))
    (hlim : Tendsto (fun t : ℝ => t * f t) atTop (𝓝 1)) :
    ∀ t > 0, f t = fRadial d t := by
  let g : ℝ → ℝ := fun t => (t * f t) ^ (2 * d)
  let g₀ : ℝ → ℝ := fun t => (t * fRadial d t) ^ (2 * d)
  have hderiv_diff :
      ∀ t ∈ Ioi (0 : ℝ), fderivWithin ℝ (fun x => g x - g₀ x) (Ioi (0 : ℝ)) t = 0 := by
    intro t ht
    have ht0 : 0 < t := ht
    have hf_d : HasDerivAt f (deriv f t) t := (hdiff t ht0).hasDerivAt
    have hf0_d : HasDerivAt (fRadial d) (deriv (fRadial d) t) t :=
      ((contDiff_fRadial hd).differentiable (by simp) t).hasDerivAt
    have hprod_f : HasDerivAt (fun x : ℝ => x * f x) (1 * f t + t * deriv f t) t :=
      (hasDerivAt_id t).mul hf_d
    have hprod_f0 : HasDerivAt (fun x : ℝ => x * fRadial d x)
        (1 * fRadial d t + t * deriv (fRadial d) t) t :=
      (hasDerivAt_id t).mul hf0_d
    have hg_d : HasDerivAt g
        ((2 * d : ℕ) * (t * f t) ^ (2 * d - 1) * (1 * f t + t * deriv f t)) t :=
      (hasDerivAt_pow (2 * d) (t * f t)).comp t hprod_f
    have hg0_d : HasDerivAt g₀
        ((2 * d : ℕ) * (t * fRadial d t) ^ (2 * d - 1) *
          (1 * fRadial d t + t * deriv (fRadial d) t)) t :=
      (hasDerivAt_pow (2 * d) (t * fRadial d t)).comp t hprod_f0
    have hval_f : (2 * d : ℕ) * (t * f t) ^ (2 * d - 1) * (1 * f t + t * deriv f t) =
        (2 * d : ℕ) * t ^ (2 * d - 1) * (Real.exp (-t ^ 2) / Real.Gamma (d + 1)) := by
      rw [mul_pow, ← hode t ht0]
      ring
    have hval_f0 : (2 * d : ℕ) * (t * fRadial d t) ^ (2 * d - 1) *
          (1 * fRadial d t + t * deriv (fRadial d) t) =
        (2 * d : ℕ) * t ^ (2 * d - 1) * (Real.exp (-t ^ 2) / Real.Gamma (d + 1)) := by
      rw [mul_pow, ← (fRadial_ode hd).1 t]
      ring
    have hsub : HasDerivAt (fun x => g x - g₀ x) 0 t := by
      have hsub' := hg_d.sub hg0_d
      rw [hval_f, hval_f0, sub_self] at hsub'
      exact hsub'
    simpa using (hsub.hasFDerivAt.hasFDerivWithinAt).fderivWithin (isOpen_Ioi.uniqueDiffWithinAt ht)
  have hconst : ∀ ⦃x⦄, x ∈ Ioi (0 : ℝ) → ∀ ⦃y⦄, y ∈ Ioi (0 : ℝ) →
      (g x - g₀ x) = (g y - g₀ y) :=
    fun x hx y hy => (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun t ht => by
        have ht0 : 0 < t := ht
        exact (((hasDerivAt_id t).mul (hdiff t ht0).hasDerivAt).pow (2 * d)).sub
          (((hasDerivAt_id t).mul
            (((contDiff_fRadial hd).differentiable (by simp) t).hasDerivAt)).pow (2 * d))
          |>.differentiableAt.differentiableWithinAt)
      hderiv_diff hx hy
  have hlim_diff : Tendsto (fun t : ℝ => g t - g₀ t) atTop (𝓝 0) := by
    have hg_lim : Tendsto g atTop (𝓝 ((1 : ℝ) ^ (2 * d))) := hlim.pow (2 * d)
    have hg0_lim : Tendsto g₀ atTop (𝓝 ((1 : ℝ) ^ (2 * d))) := (fRadial_ode hd).2.pow (2 * d)
    simpa using hg_lim.sub hg0_lim
  intro t ht
  have hconst_ev : ∀ᶠ y in atTop, g t - g₀ t = g y - g₀ y := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact hconst ht hy
  have hdiff_zero : g t - g₀ t = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hconst_ev) hlim_diff
  have hpow_eq : (t * f t) ^ (2 * d) = (t * fRadial d t) ^ (2 * d) := sub_eq_zero.mp hdiff_zero
  have hf0_nonneg : 0 ≤ fRadial d t := by
    rw [fRadial_def]
    exact Real.rpow_nonneg (radialKernel_pos hd (t ^ 2)).le _
  have hprod_eq : t * f t = t * fRadial d t := by
    exact (pow_left_inj₀ (mul_nonneg ht.le (hnonneg t ht)) (mul_nonneg ht.le hf0_nonneg)
      (by omega : 2 * d ≠ 0)).mp hpow_eq
  exact mul_left_cancel₀ ht.ne' hprod_eq

/-- **Appendix A ODE Uniqueness (up to $t = 0$)**: if in addition `f` is continuous at `0`,
then `f t = fRadial d t` for all `t ≥ 0`. -/
theorem fRadial_ode_unique_of_continuousAt {d : ℕ} (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hcont0 : ContinuousAt f 0)
    (hdiff : ∀ t > 0, DifferentiableAt ℝ f t)
    (hnonneg : ∀ t > 0, 0 ≤ f t)
    (hode : ∀ t > 0, f t ^ (2 * d - 1) * (f t + t * deriv f t) =
      Real.exp (-t ^ 2) / Real.Gamma (d + 1))
    (hlim : Tendsto (fun t : ℝ => t * f t) atTop (𝓝 1)) :
    ∀ t ≥ 0, f t = fRadial d t := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hlim_f : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := hcont0.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_f0 : Tendsto (fRadial d) (𝓝[>] (0 : ℝ)) (𝓝 (fRadial d 0)) :=
      (contDiff_fRadial hd).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : f =ᶠ[𝓝[>] (0 : ℝ)] fRadial d := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact fRadial_ode_unique hd hdiff hnonneg hode hlim x hx
    exact tendsto_nhds_unique (hlim_f.congr' hev) hlim_f0
  · exact fRadial_ode_unique hd hdiff hnonneg hode hlim t ht_pos

/-- For `1 ≤ d`, `radialSqForward d` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_radialSqForward {d : ℕ} (hd : 1 ≤ d) :
    ContDiff ℝ (⊤ : ℕ∞) (radialSqForward d) := by
  rw [funext (radialSqForward_def d)]
  exact contDiff_id.mul (contDiff_radialPow hd (1 / (d : ℝ)))

private theorem radialSqForward_eq_rpow_regularizedGamma {d : ℕ} (hd : 1 ≤ d) {u : ℝ}
    (hu : 0 ≤ u) :
    radialSqForward d u = (TauCeti.regularizedGamma d u) ^ (1 / (d : ℝ)) := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [radialSqForward_def, zero_mul,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right d le_rfl,
      Real.zero_rpow (by positivity)]
  · rw [radialSqForward_def, ← (radialKernel_eq_regularizedGamma hd hu).1,
      Real.mul_rpow (pow_nonneg hu.le d) (radialKernel_pos hd u).le]
    congr 1
    rw [← Real.rpow_natCast u d, ← Real.rpow_mul hu.le, mul_one_div_cancel (by positivity),
      Real.rpow_one]

/-- For `1 ≤ d`, `radialSqForward d` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_radialSqForward {d : ℕ} (hd : 1 ≤ d) :
    StrictMonoOn (radialSqForward d) (Ici (0 : ℝ)) := by
  intro u hu v hv huv
  rw [radialSqForward_eq_rpow_regularizedGamma hd hu,
    radialSqForward_eq_rpow_regularizedGamma hd hv]
  exact Real.rpow_lt_rpow (TauCeti.regularizedGamma_nonneg d u)
    (TauCeti.strictMonoOn_regularizedGamma (Nat.cast_pos.2 hd) hu hv huv) (by positivity)

/-- For `1 ≤ d`, `radialSqInverse d` is a left inverse to `radialSqForward d` on $[0, \infty)$. -/
theorem radialSqInverse_radialSqForward {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 ≤ u) :
    radialSqInverse d (radialSqForward d u) = u := by
  rw [radialSqInverse_def]
  refine le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ ⟨hu, le_rfl⟩)
    (le_csInf ⟨u, hu, le_rfl⟩ fun x hx => ?_)
  by_contra hlt
  exact (not_le_of_gt ((strictMonoOn_radialSqForward hd) hx.1 hu (not_le.1 hlt))) hx.2

/-- For `1 ≤ d`, `radialSqInverse d` is a right inverse to `radialSqForward d` on $[0, 1)$. -/
theorem radialSqForward_radialSqInverse {d : ℕ} (hd : 1 ≤ d) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    radialSqForward d (radialSqInverse d y) = y := by
  rcases hy.1.eq_or_lt with rfl | hy0
  · have h0 : radialSqForward d 0 = 0 := by simp [radialSqForward_def]
    rw [← h0, radialSqInverse_radialSqForward hd le_rfl]
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
    have hyd : y ^ d ∈ Ioo (0 : ℝ) 1 := ⟨pow_pos hy0 d, pow_lt_one₀ hy.1 hy.2 (by omega)⟩
    have h0 : TauCeti.regularizedGamma d 0 = 0 :=
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right d le_rfl
    obtain ⟨M, hM⟩ := (eventually_ge_atTop (0 : ℝ) |>.and
      ((TauCeti.tendsto_regularizedGamma_atTop hd_pos).eventually (lt_mem_nhds hyd.2))).exists
    obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc hM.1
      (TauCeti.continuous_regularizedGamma d).continuousOn ⟨by rw [h0]; exact hyd.1.le, hM.2.le⟩
    have hfwd : radialSqForward d u = y := by
      rw [radialSqForward_eq_rpow_regularizedGamma hd hu.1, hu_eq, ← Real.rpow_natCast y d,
        ← Real.rpow_mul hy.1, mul_one_div_cancel hd_pos.ne', Real.rpow_one]
    rw [← hfwd, radialSqInverse_radialSqForward hd hu.1]

private theorem radialSqInverse_nonneg (d : ℕ) (y : ℝ) :
    0 ≤ radialSqInverse d y := by
  rw [radialSqInverse_def]
  exact Real.sInf_nonneg fun _ hx => hx.1

private theorem deriv_radialSqForward_pos {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 ≤ u) :
    0 < deriv (radialSqForward d) u := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  rcases hu.eq_or_lt with rfl | hu
  · have hderiv : HasDerivAt (radialSqForward d) ((radialKernel d 0) ^ (1 / (d : ℝ))) 0 := by
      convert (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_radialPow hd (1 / (d : ℝ)) 0) using 1
      · funext x; exact radialSqForward_def d x
      · simp
    rw [hderiv.deriv]
    exact Real.rpow_pos_of_pos (radialKernel_pos hd 0) _
  · have hrpow_deriv : HasDerivAt (fun x : ℝ => (TauCeti.regularizedGamma d x) ^ (1 / (d : ℝ)))
        ((1 / (d : ℝ)) * (TauCeti.regularizedGamma d u) ^ (1 / (d : ℝ) - 1) *
          (u ^ ((d : ℝ) - 1) * Real.exp (-u) / Real.Gamma d)) u :=
      (Real.hasDerivAt_rpow_const
        (Or.inl (TauCeti.regularizedGamma_pos hd_pos hu).ne')).comp u
        (TauCeti.hasDerivAt_regularizedGamma hd_pos hu)
    have heq : radialSqForward d =ᶠ[𝓝 u]
        fun x : ℝ => (TauCeti.regularizedGamma d x) ^ (1 / (d : ℝ)) :=
      (eventually_gt_nhds hu).mono fun x hx => radialSqForward_eq_rpow_regularizedGamma hd hx.le
    rw [(hrpow_deriv.congr_of_eventuallyEq heq).deriv]
    have hreg_pos := TauCeti.regularizedGamma_pos hd_pos hu
    have hΓ := Real.Gamma_pos_of_pos hd_pos
    positivity

private theorem contDiffOn_leftInv_of_contDiffOn {s s₀ t : Set ℝ} (hs : IsOpen s)
    (hs₀ : s₀ ⊆ s) {f g : ℝ → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s)
    (hgf : ∀ x ∈ s₀, g (f x) = x) (hfg : ∀ y ∈ t, f (g y) = y)
    (hmaps : MapsTo g t s₀) (hback : ∀ x ∈ s, f x ∈ t → x ∈ s₀)
    (hderiv : ∀ x ∈ s, deriv f x ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) g t := by
  intro y₀ hy₀
  set x₀ := g y₀
  have hx₀s₀ : x₀ ∈ s₀ := hmaps hy₀
  have hx₀s : x₀ ∈ s := hs₀ hx₀s₀
  have hfx₀ : f x₀ = y₀ := hfg y₀ hy₀
  have hd₀ : deriv f x₀ ≠ 0 := hderiv x₀ hx₀s
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv f x₀) hd₀)
  have hd_at : HasDerivAt f (deriv f x₀) x₀ :=
    ((hf.differentiableOn (by simp) x₀ hx₀s).differentiableAt (hs.mem_nhds hx₀s)).hasDerivAt
  have hf_at : HasFDerivAt f (e : ℝ →L[ℝ] ℝ) x₀ := by
    convert hd_at.hasFDerivAt using 1
    exact ContinuousLinearMap.ext fun u => by simp [e, smul_eq_mul]
  obtain ⟨Θ, hΘ, hx₀Θ, hΘs, hΘc⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hf hs hx₀s (by simp) hf_at.fderiv.symm
  have hy₀Θ : y₀ ∈ Θ.target := by rw [← hfx₀, ← hΘ]; exact Θ.map_source hx₀Θ
  refine (hΘc.contDiffAt (Θ.open_target.mem_nhds hy₀Θ)).contDiffWithinAt.congr_of_eventuallyEq
    ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (Θ.open_target.mem_nhds hy₀Θ),
      self_mem_nhdsWithin] with y hyΘ hyt
    have hfys : f (Θ.symm y) = y := by rw [← hΘ]; exact Θ.right_inv hyΘ
    have hmem : Θ.symm y ∈ s₀ := hback _ (hΘs (Θ.map_target hyΘ)) (hfys.symm ▸ hyt)
    exact (congrArg g hfys.symm).trans (hgf _ hmem)
  · exact (Θ.left_inv hx₀Θ).symm.trans (congrArg Θ.symm (by rw [hΘ, hfx₀]))

/-- For `1 ≤ d`, `radialSqInverse d` is smooth ($C^\infty$) on $[0, 1)$. -/
theorem contDiffOn_radialSqInverse {d : ℕ} (hd : 1 ≤ d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (radialSqInverse d) (Ico (0 : ℝ) 1) := by
  refine contDiffOn_leftInv_of_contDiffOn isOpen_univ (subset_univ _)
    (contDiff_radialSqForward hd).contDiffOn
    (fun _ hx => radialSqInverse_radialSqForward hd hx)
    (fun _ hy => radialSqForward_radialSqInverse hd hy)
    (fun y _ => mem_Ici.2 (radialSqInverse_nonneg d y))
    (fun x _ hx => ?_) (fun x _ => ?_)
  · by_contra hlt
    have hneg : radialSqForward d x < 0 := by
      rw [radialSqForward_def]
      exact mul_neg_of_neg_of_pos (not_le.1 hlt) (Real.rpow_pos_of_pos (radialKernel_pos hd x) _)
    linarith [hx.1]
  · by_cases hx : 0 ≤ x
    · exact (deriv_radialSqForward_pos hd hx).ne'
    · have hmul : radialSqForward d = id * fun y : ℝ => (radialKernel d y) ^ (1 / (d : ℝ)) :=
        funext (radialSqForward_def d)
      have hderiv_id : deriv (id : ℝ → ℝ) x = 1 := deriv_id x
      have hderiv : deriv (radialSqForward d) x =
          (radialKernel d x) ^ (1 / (d : ℝ)) +
            x * deriv (fun y => (radialKernel d y) ^ (1 / (d : ℝ))) x := by
        rw [hmul, deriv_mul differentiableAt_id
          (hasDerivAt_radialPow hd (1 / (d : ℝ)) x).differentiableAt, hderiv_id]
        simp only [id_eq, one_mul, mul_comm x]
      have hH := radialKernel_pos hd x
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
      have hpow : (radialKernel d x) ^ (1 / (d : ℝ) - 1) =
          (radialKernel d x) ^ (1 / (d : ℝ)) * (radialKernel d x)⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hH, Real.rpow_neg_one]
      rw [hderiv, (hasDerivAt_radialPow hd (1 / (d : ℝ)) x).deriv, hpow]
      have hcomb : (radialKernel d x) ^ (1 / (d : ℝ)) +
          x * ((1 / (d : ℝ)) * ((radialKernel d x) ^ (1 / (d : ℝ)) * (radialKernel d x)⁻¹) *
            deriv (radialKernel d) x) =
          (radialKernel d x) ^ (1 / (d : ℝ)) * (radialKernel d x)⁻¹ / d *
            ((d : ℝ) * radialKernel d x + x * deriv (radialKernel d) x) := by
        have hHne : radialKernel d x ≠ 0 := hH.ne'
        field_simp
      rw [hcomb, radialKernel_ode_identity hd x]
      positivity

/-! ### 2. Mapping $\vartheta_2$, Jacobian, Lemma 2 (`lem:pointsunitball`) & Remark 1 -/

private theorem euclidNormSq_smul {d : ℕ} (c : ℝ) (z : Fin d → ℂ) :
    euclidNormSq d (c • z) = c ^ 2 * euclidNormSq d z := by
  simp only [euclidNormSq_def, Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]

/-- Squared Euclidean norm identity `euclidNormSq (T - 1) (vartheta2 T z) =
radialSqForward (T - 1) (euclidNormSq (T - 1) z)`. -/
theorem euclidNormSq_vartheta2 {T : ℕ} (hT : 2 ≤ T) (z : Fin (T - 1) → ℂ) :
    euclidNormSq (T - 1) (vartheta2 T z) = radialSqForward (T - 1) (euclidNormSq (T - 1) z) := by
  have hd : 1 ≤ T - 1 := by omega
  rw [vartheta2_def, euclidNormSq_smul, radialSqForward_def, mul_comm (euclidNormSq _ z)]
  congr 1
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (radialKernel_pos hd _).le]
  congr 1; push_cast; field_simp

/-- For `2 ≤ T`, `vartheta2 T` maps every vector in $\mathbb{C}^{T-1}$ into the open unit ball
$\mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$. -/
theorem vartheta2_mem_complexUnitBall {T : ℕ} (hT : 2 ≤ T) (z : Fin (T - 1) → ℂ) :
    vartheta2 T z ∈ complexUnitBall (T - 1) := by
  have hd : 1 ≤ T - 1 := by omega
  rw [mem_complexUnitBall_iff_normSq, euclidNormSq_vartheta2 hT z,
    radialSqForward_eq_rpow_regularizedGamma hd (euclidNormSq_nonneg z)]
  exact Real.rpow_lt_one (TauCeti.regularizedGamma_nonneg _ _)
    (TauCeti.regularizedGamma_lt_one _ _) (by positivity)

/-- For `2 ≤ T`, `vartheta2Inv T` is a global left inverse to `vartheta2 T` on $\mathbb{C}^{T-1}$.
-/
@[simp]
theorem vartheta2Inv_vartheta2 {T : ℕ} (hT : 2 ≤ T) (z : Fin (T - 1) → ℂ) :
    vartheta2Inv T (vartheta2 T z) = z := by
  have hd : 1 ≤ T - 1 := by omega
  rw [vartheta2Inv_def, euclidNormSq_vartheta2 hT z,
    radialSqInverse_radialSqForward hd (euclidNormSq_nonneg z), vartheta2_def, smul_smul,
    ← Real.rpow_add (radialKernel_pos hd _), neg_add_cancel, Real.rpow_zero, one_smul]

/-- For `2 ≤ T`, `vartheta2Inv T` is a right inverse to `vartheta2 T` on
$\mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$. -/
theorem vartheta2_vartheta2Inv {T : ℕ} (hT : 2 ≤ T) {w : Fin (T - 1) → ℂ}
    (hw : w ∈ complexUnitBall (T - 1)) :
    vartheta2 T (vartheta2Inv T w) = w := by
  have hd : 1 ≤ T - 1 := by omega
  have hy : euclidNormSq (T - 1) w ∈ Ico (0 : ℝ) 1 :=
    ⟨euclidNormSq_nonneg w, (mem_complexUnitBall_iff_normSq w).1 hw⟩
  set u := radialSqInverse (T - 1) (euclidNormSq (T - 1) w)
  have hfwd : radialSqForward (T - 1) u = euclidNormSq (T - 1) w :=
    radialSqForward_radialSqInverse hd hy
  have hH : 0 < radialKernel (T - 1) u := radialKernel_pos hd u
  have hnorm : euclidNormSq (T - 1) (vartheta2Inv T w) = u := by
    rw [vartheta2Inv_def, euclidNormSq_smul]
    have hsq : ((radialKernel (T - 1) u) ^ (-(1 / (2 * ((T - 1 : ℕ) : ℝ))))) ^ 2 =
        ((radialKernel (T - 1) u) ^ (1 / ((T - 1 : ℕ) : ℝ)))⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hH.le, ← Real.rpow_neg hH.le]
      congr 1; push_cast; field_simp
    rw [hsq, ← hfwd, radialSqForward_def]
    have hne : (radialKernel (T - 1) u) ^ (1 / ((T - 1 : ℕ) : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hH _).ne'
    field_simp
  rw [vartheta2_def, hnorm, vartheta2Inv_def, smul_smul, ← Real.rpow_add hH, add_neg_cancel,
    Real.rpow_zero, one_smul]

/-- For `2 ≤ T`, `vartheta2 T` is injective on $\mathbb{C}^{T-1}$. -/
theorem vartheta2_injective {T : ℕ} (hT : 2 ≤ T) :
    Function.Injective (vartheta2 T) := by
  intro z₁ z₂ h
  have h' := congrArg (vartheta2Inv T) h
  simpa only [vartheta2Inv_vartheta2 hT] using h'

private theorem contDiff_euclidNormSq (d : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (euclidNormSq d) := by
  rw [funext (euclidNormSq_def d)]
  refine ContDiff.sum fun k _ => ?_
  have hre : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin d → ℂ => Complex.reCLM (z k)) :=
    (Complex.reCLM.contDiff (n := (⊤ : ℕ∞))).comp ((coordProj d k).contDiff (n := (⊤ : ℕ∞)))
  have him : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin d → ℂ => Complex.imCLM (z k)) :=
    (Complex.imCLM.contDiff (n := (⊤ : ℕ∞))).comp ((coordProj d k).contDiff (n := (⊤ : ℕ∞)))
  have hsq : (fun z : Fin d → ℂ => ‖z k‖ ^ 2) =
      fun z => (Complex.reCLM (z k)) ^ 2 + (Complex.imCLM (z k)) ^ 2 := funext fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]; rfl
  rw [hsq]
  exact (hre.pow 2).add (him.pow 2)

/-- For `2 ≤ T`, `vartheta2 T` is smooth ($C^\infty$) on $\mathbb{C}^{T-1}$. -/
theorem contDiff_vartheta2 {T : ℕ} (hT : 2 ≤ T) : ContDiff ℝ (⊤ : ℕ∞) (vartheta2 T) := by
  have hd : 1 ≤ T - 1 := by omega
  exact ((contDiff_radialPow hd _).comp (contDiff_euclidNormSq (T - 1))).smul contDiff_id

/-- For `2 ≤ T`, `vartheta2Inv T` is smooth ($C^\infty$) on the open unit ball
$\mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$. -/
theorem contDiffOn_vartheta2Inv {T : ℕ} (hT : 2 ≤ T) :
    ContDiffOn ℝ (⊤ : ℕ∞) (vartheta2Inv T) (complexUnitBall (T - 1)) := by
  have hd : 1 ≤ T - 1 := by omega
  have hmaps : MapsTo (euclidNormSq (T - 1)) (complexUnitBall (T - 1)) (Ico (0 : ℝ) 1) :=
    fun w hw => ⟨euclidNormSq_nonneg w, (mem_complexUnitBall_iff_normSq w).1 hw⟩
  have hinv_u :=
    (contDiffOn_radialSqInverse hd).comp (contDiff_euclidNormSq (T - 1)).contDiffOn hmaps
  exact ((contDiff_radialPow hd _).comp_contDiffOn hinv_u).smul contDiffOn_id

private theorem det_id_add_smulRight {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] (v : V) (ℓ : V →ₗ[ℝ] ℝ) :
    (LinearMap.id + ℓ.smulRight v).det = 1 + ℓ v := by
  by_cases hv : v = 0
  · subst hv; simp
  let e : V →ₗ[ℝ] V := LinearMap.id + ℓ.smulRight v
  let W : Submodule ℝ V := Submodule.span ℝ {v}
  have he : ∀ w ∈ W, e w ∈ W := by
    intro w hw
    rcases Submodule.mem_span_singleton.1 hw with ⟨c, rfl⟩
    rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply, map_smul, smul_eq_mul]
    exact W.add_mem (W.smul_mem c (Submodule.subset_span (Set.mem_singleton v)))
      (W.smul_mem (c * ℓ v) (Submodule.subset_span (Set.mem_singleton v)))
  have hres : e.restrict he = (1 + ℓ v) • LinearMap.id := by
    ext ⟨w, hw⟩
    rcases Submodule.mem_span_singleton.1 hw with ⟨c, rfl⟩
    simp only [LinearMap.restrict_apply, e, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, map_smul, LinearMap.smul_apply, Submodule.coe_smul]
    module
  have hmapQ : W.mapQ W e he = LinearMap.id := by
    refine LinearMap.ext fun q => Submodule.Quotient.induction_on W q fun h => ?_
    rw [LinearMap.id_apply, Submodule.mapQ_apply, Submodule.Quotient.eq]
    simp only [e, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      add_sub_cancel_left]
    exact Submodule.smul_mem W _ (Submodule.subset_span (Set.mem_singleton v))
  rw [LinearMap.det_eq_det_mul_det W e he, hres, LinearMap.det_smul, finrank_span_singleton hv,
    pow_one, LinearMap.det_id, mul_one, hmapQ, LinearMap.det_id, mul_one]

private def complexPiRealInner (d : ℕ) (z : Fin d → ℂ) : (Fin d → ℂ) →L[ℝ] ℝ :=
  ∑ k : Fin d, ((z k).re • Complex.reCLM + (z k).im • Complex.imCLM).comp (coordProj d k)

private theorem complexPiRealInner_self (d : ℕ) (z : Fin d → ℂ) :
    complexPiRealInner d z z = euclidNormSq d z := by
  simp only [complexPiRealInner, FunLike.coe_sum, ContinuousLinearMap.coe_comp,
    Function.comp_apply, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    coordProj, Finset.sum_apply, smul_eq_mul, euclidNormSq_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp [coordProj]
  rw [Complex.sq_norm, Complex.normSq_apply]

private theorem hasFDerivAt_euclidNormSq (d : ℕ) (z : Fin d → ℂ) :
    HasFDerivAt (euclidNormSq d) (2 • complexPiRealInner d z) z := by
  rw [funext (euclidNormSq_def d)]
  have hsum : HasFDerivAt (fun x : Fin d → ℂ => ∑ k : Fin d, ‖x k‖ ^ 2)
      (∑ k : Fin d, (2 • ((z k).re • Complex.reCLM + (z k).im • Complex.imCLM)).comp
        (coordProj d k)) z := by
    refine HasFDerivAt.fun_sum fun k _ => ?_
    have hre_fd : HasFDerivAt (fun x : Fin d → ℂ => Complex.reCLM (x k))
        (Complex.reCLM.comp (coordProj d k)) z :=
      (Complex.reCLM.comp (coordProj d k)).hasFDerivAt
    have him_fd : HasFDerivAt (fun x : Fin d → ℂ => Complex.imCLM (x k))
        (Complex.imCLM.comp (coordProj d k)) z :=
      (Complex.imCLM.comp (coordProj d k)).hasFDerivAt
    have h1 : HasFDerivAt (fun x : Fin d → ℂ => (Complex.reCLM (x k)) ^ 2)
        ((2 * (z k).re) • (Complex.reCLM.comp (coordProj d k))) z := by
      simpa [mul_comm] using hre_fd.pow 2
    have h2 : HasFDerivAt (fun x : Fin d → ℂ => (Complex.imCLM (x k)) ^ 2)
        ((2 * (z k).im) • (Complex.imCLM.comp (coordProj d k))) z := by
      simpa [mul_comm] using him_fd.pow 2
    have heq : (fun x : Fin d → ℂ => ‖x k‖ ^ 2) =
        fun x => (Complex.reCLM (x k)) ^ 2 + (Complex.imCLM (x k)) ^ 2 := funext fun x => by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]; rfl
    rw [heq]
    convert h1.add h2 using 1
    ext h; simp [smul_eq_mul]; ring
  convert hsum using 1
  simp only [complexPiRealInner, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ext h; simp [smul_eq_mul]

private theorem finrank_real_complex_pi (d : ℕ) :
    Module.finrank ℝ (Fin d → ℂ) = 2 * d := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Complex.finrank_real_complex, smul_eq_mul, mul_comm]

private theorem finrank_real_complexEuclidean (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
  let e : EuclideanSpace ℂ (Fin d) ≃ₗ[ℝ] (Fin d → ℂ) :=
    (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).restrictScalars ℝ
  rw [e.finrank_eq, finrank_real_complex_pi]

/-- The Jacobian determinant of $\vartheta_2$ at $\mathbf{z} \in \mathbb{C}^{T-1}$ equals
$e^{-\|\mathbf{z}\|_2^2} / \Gamma(T)$. -/
theorem det_fderiv_vartheta2 {T : ℕ} (hT : 2 ≤ T) (z : Fin (T - 1) → ℂ) :
    (fderiv ℝ (vartheta2 T) z).det = Real.exp (-euclidNormSq (T - 1) z) / Real.Gamma T := by
  have hd : 1 ≤ T - 1 := by omega
  let u := euclidNormSq (T - 1) z
  let φ : ℝ → ℝ := fun x => (radialKernel (T - 1) x) ^ (1 / (2 * ((T - 1 : ℕ) : ℝ)))
  have hφ0 := hasDerivAt_radialPow hd (1 / (2 * ((T - 1 : ℕ) : ℝ))) u
  have hφ : HasDerivAt φ (deriv φ u) u := hφ0.deriv ▸ hφ0
  have hscal : HasFDerivAt (φ ∘ euclidNormSq (T - 1))
      (deriv φ u • (2 • complexPiRealInner (T - 1) z)) z :=
    hφ.comp_hasFDerivAt z (hasFDerivAt_euclidNormSq (T - 1) z)
  have hϑ_eq : vartheta2 T = (φ ∘ euclidNormSq (T - 1)) • id := rfl
  have hϑ : HasFDerivAt (vartheta2 T)
      (φ u • ContinuousLinearMap.id ℝ (Fin (T - 1) → ℂ) +
        (deriv φ u • (2 • complexPiRealInner (T - 1) z)).smulRight z) z := by
    rw [hϑ_eq]; exact hscal.smul (hasFDerivAt_id z)
  have hα : 0 < φ u := Real.rpow_pos_of_pos (radialKernel_pos hd u) _
  let ℓ : (Fin (T - 1) → ℂ) →ₗ[ℝ] ℝ :=
    ((2 * deriv φ u / φ u) • (complexPiRealInner (T - 1) z : (Fin (T - 1) → ℂ) →ₗ[ℝ] ℝ))
  have hlin : (fderiv ℝ (vartheta2 T) z : (Fin (T - 1) → ℂ) →ₗ[ℝ] (Fin (T - 1) → ℂ)) =
      φ u • (LinearMap.id + ℓ.smulRight z) := by
    refine LinearMap.ext fun h => funext fun k => ?_
    rw [ContinuousLinearMap.coe_coe, hϑ.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, ℓ, smul_eq_mul, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    have hαne : (φ u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    push_cast
    field_simp
    ring
  have hdet : (fderiv ℝ (vartheta2 T) z).det =
      φ u ^ (2 * (T - 1)) * (1 + 2 * u * deriv φ u / φ u) := by
    change ((fderiv ℝ (vartheta2 T) z : (Fin (T - 1) → ℂ) →ₗ[ℝ] (Fin (T - 1) → ℂ))).det = _
    rw [hlin, LinearMap.det_smul, finrank_real_complex_pi (T - 1), det_id_add_smulRight z ℓ]
    simp only [ℓ, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, complexPiRealInner_self,
      smul_eq_mul]
    ring
  have hT_eq : (T : ℝ) = ((T - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one, sub_add_cancel]
  have hpow2d : 2 * (T - 1) = (2 * (T - 1) - 1) + 1 :=
    (Nat.sub_add_cancel (by omega : 1 ≤ 2 * (T - 1))).symm
  have halg : φ u ^ (2 * (T - 1)) * (1 + 2 * u * deriv φ u / φ u) =
      φ u ^ (2 * (T - 1) - 1) * (φ u + 2 * u * deriv φ u) := by
    conv_lhs => rw [hpow2d, pow_succ]
    have hne : φ u ≠ 0 := hα.ne'
    field_simp
  rw [hdet, hT_eq, halg]
  exact radialPow_ode_identity hd u

/-- The absolute Jacobian determinant $|\det D\vartheta_2(\mathbf{z})|$ at
$\mathbf{z} \in \mathbb{C}^{T-1}$ equals $e^{-\|\mathbf{z}\|_2^2} / \Gamma(T)$. -/
theorem absDet_fderiv_vartheta2 {T : ℕ} (hT : 2 ≤ T) (z : Fin (T - 1) → ℂ) :
    |(fderiv ℝ (vartheta2 T) z).det| = Real.exp (-euclidNormSq (T - 1) z) / Real.Gamma T := by
  rw [det_fderiv_vartheta2 hT z, abs_of_pos]
  exact div_pos (Real.exp_pos _) (Real.Gamma_pos_of_pos (by positivity))

private theorem unitBallMeasure_eq_smul_restrict {d : ℕ} :
    unitBallMeasure d =
      ENNReal.ofReal (Real.Gamma (d + 1) / Real.pi ^ d) • volume.restrict (complexUnitBall d) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℂ)).symm
  have hmp : MeasurePreserving e volume volume :=
    PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin d => ℂ)
  have hvol_real : volume.real (ball (0 : EuclideanSpace ℂ (Fin d)) 1) =
      Real.pi ^ d / Real.Gamma (d + 1) := by
    rw [TauCeti.volume_real_unitBall, finrank_real_complexEuclidean d]
    have hdiv : ((2 * d : ℕ) : ℝ) / 2 = (d : ℝ) := by push_cast; ring
    rw [hdiv, Real.rpow_natCast]
  have hΓ_pos : 0 < Real.Gamma ((d : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hπ_pos : 0 < Real.pi ^ d := pow_pos Real.pi_pos d
  have hvol_inv : (volume (ball (0 : EuclideanSpace ℂ (Fin d)) 1))⁻¹ =
      ENNReal.ofReal (Real.Gamma ((d : ℝ) + 1) / Real.pi ^ d) := by
    rw [← ofReal_measureReal measure_ball_lt_top.ne, hvol_real,
      ENNReal.ofReal_div_of_pos hΓ_pos,
      ENNReal.inv_div (Or.inr ENNReal.ofReal_ne_top) (Or.inl (ENNReal.ofReal_pos.2 hΓ_pos).ne'),
      ← ENNReal.ofReal_div_of_pos hπ_pos]
  have hcoe : (WithLp.linearEquiv 2 ℂ (Fin d → ℂ) :
      EuclideanSpace ℂ (Fin d) → (Fin d → ℂ)) = e := rfl
  have hmeas_ball : MeasurableSet (complexUnitBall d) :=
    (isOpen_lt (continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)))
      continuous_const).measurableSet
  have hpre : e ⁻¹' complexUnitBall d = ball (0 : EuclideanSpace ℂ (Fin d)) 1 := by
    ext x
    rw [mem_preimage, mem_complexUnitBall_iff]
    change ‖(MeasurableEquiv.toLp 2 (Fin d → ℂ)) (e x)‖ < 1 ↔
      x ∈ ball (0 : EuclideanSpace ℂ (Fin d)) 1
    rw [MeasurableEquiv.apply_symm_apply, mem_ball_zero_iff]
  have hmap : (volume.restrict (ball (0 : EuclideanSpace ℂ (Fin d)) 1)).map e =
      volume.restrict (complexUnitBall d) := by
    have h1 := (hmp.restrict_preimage hmeas_ball).map_eq
    rwa [hpre] at h1
  have hae : AEMeasurable e (volume.restrict (ball (0 : EuclideanSpace ℂ (Fin d)) 1)) :=
    e.measurable.aemeasurable.restrict
  rw [unitBallMeasure_def, hcoe,
    TauCeti.Probability.uniformBallMeasure_of_ne_zero one_ne_zero, ProbabilityTheory.cond,
    hvol_inv, Measure.map_smul (ENNReal.ofReal (Real.Gamma ((d : ℝ) + 1) / Real.pi ^ d)) hae,
    hmap]

/-- **Lemma 2 (`lem:pointsunitball`)**: for `2 ≤ T`, pushing the standard proper complex Gaussian
measure $\mathcal{CN}(\mathbf{0}, \mathbf{I}_{T-1})$ forward along $\vartheta_2$ gives the uniform
probability measure on $\mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$. -/
theorem map_vartheta2_properComplexGaussianMeasure {T : ℕ} (hT : 2 ≤ T) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (T - 1) → ℂ) 1).map
        (vartheta2 T) =
      unitBallMeasure (T - 1) := by
  have hd : 1 ≤ T - 1 := by omega
  have hpos : (1 : Matrix (Fin (T - 1)) (Fin (T - 1)) ℂ).PosDef := Matrix.PosDef.one
  rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hpos]
  have hT_eq : (T : ℝ) = ((T - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one, sub_add_cancel]
  have hpdf : TauCeti.Probability.properComplexGaussianPDF (0 : Fin (T - 1) → ℂ) 1 =
      fun z => ENNReal.ofReal (Real.Gamma ((T - 1 : ℕ) + 1) / Real.pi ^ (T - 1)) *
        ENNReal.ofReal |(fderiv ℝ (vartheta2 T) z).det| := by
    funext z
    rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
    dsimp only
    rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 z hpos,
      absDet_fderiv_vartheta2 hT z,
      ← ENNReal.ofReal_mul (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
        (pow_nonneg Real.pi_pos.le _))]
    congr 1
    simp only [Fintype.card_fin, sub_zero, inv_one, Matrix.one_mulVec, Matrix.det_one,
      Complex.one_re, mul_one, Pi.star_apply, Complex.star_def, dotProduct]
    have hnorm : (∑ k : Fin (T - 1), ((starRingEnd ℂ) (z k) * z k).re) =
        euclidNormSq (T - 1) z :=
      Finset.sum_congr rfl fun k _ => by
        rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
        ring
    rw [Complex.re_sum, hnorm, ← hT_eq]
    have hΓ : Real.Gamma T ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hπ : Real.pi ^ (T - 1) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
    field_simp
  have hsmul : TauCeti.Probability.properComplexGaussianPDF (0 : Fin (T - 1) → ℂ) 1 =
      ENNReal.ofReal (Real.Gamma ((T - 1 : ℕ) + 1) / Real.pi ^ (T - 1)) •
        fun z => ENNReal.ofReal |(fderiv ℝ (vartheta2 T) z).det| := hpdf
  have hmeas_det : Measurable fun z : Fin (T - 1) → ℂ =>
      ENNReal.ofReal |(fderiv ℝ (vartheta2 T) z).det| := by
    simp_rw [absDet_fderiv_vartheta2 hT]
    exact ENNReal.continuous_ofReal.measurable.comp
      (((Real.continuous_exp.comp (contDiff_euclidNormSq (T - 1)).continuous.neg).div_const
        (Real.Gamma T)).measurable)
  have hae : AEMeasurable (vartheta2 T)
      (volume.withDensity fun z => ENNReal.ofReal |(fderiv ℝ (vartheta2 T) z).det|) :=
    (contDiff_vartheta2 hT).continuous.aemeasurable
  rw [hsmul, withDensity_smul _ hmeas_det,
    Measure.map_smul (ENNReal.ofReal (Real.Gamma ((T - 1 : ℕ) + 1) / Real.pi ^ (T - 1))) hae]
  have hf' : ∀ z ∈ (Set.univ : Set (Fin (T - 1) → ℂ)),
      HasFDerivWithinAt (vartheta2 T) (fderiv ℝ (vartheta2 T) z) Set.univ z := fun z _ =>
    ((contDiff_vartheta2 hT).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (vartheta2 T) Set.univ := fun z₁ _ z₂ _ h =>
    vartheta2_injective hT h
  have himg : vartheta2 T '' Set.univ = complexUnitBall (T - 1) := by
    ext w
    exact ⟨fun ⟨z, _, hz⟩ => hz ▸ vartheta2_mem_complexUnitBall hT z,
      fun hw => ⟨vartheta2Inv T w, mem_univ _, vartheta2_vartheta2Inv hT hw⟩⟩
  have hmap := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar
    (volume : Measure (Fin (T - 1) → ℂ)) MeasurableSet.univ.nullMeasurableSet hf' hinj
  simp only [Measure.restrict_univ, himg] at hmap
  rw [hmap, unitBallMeasure_eq_smul_restrict]

/-- **Lemma 2 (`lem:pointsunitball`, `HasLaw` form)**: if $\mathbf{Z} \sim
\mathcal{CN}(\mathbf{0}, \mathbf{I}_{T-1})$ (`2 ≤ T`), then $\vartheta_2(\mathbf{Z})$ is
uniformly distributed on $\mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$. -/
theorem hasLaw_vartheta2_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ} (hT : 2 ≤ T) {Z : Ω → Fin (T - 1) → ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (T - 1) → ℂ) 1) P) :
    HasLaw (fun ω => vartheta2 T (Z ω)) (unitBallMeasure (T - 1)) P :=
  (HasLaw.mk (contDiff_vartheta2 hT).continuous.measurable.aemeasurable
    (map_vartheta2_properComplexGaussianMeasure hT)).fun_comp hZ

private theorem pi_properComplexGaussian_one_eq (d : ℕ) :
    (Measure.pi fun _ : Fin d =>
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map
          (MeasurableEquiv.funUnique (Fin 1) ℂ)) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin d → ℂ) 1 := by
  have hpos1 : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosDef := Matrix.PosDef.one
  have hposd : (1 : Matrix (Fin d) (Fin d) ℂ).PosDef := Matrix.PosDef.one
  let e₁ : (Fin 1 → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique (Fin 1) ℂ
  have he₁ : MeasurePreserving e₁ (volume : Measure (Fin 1 → ℂ)) (volume : Measure ℂ) :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℂ
  let g₁ : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))
  have hg₁_meas : Measurable g₁ :=
    ENNReal.continuous_ofReal.measurable.comp
      ((Real.continuous_exp.comp (continuous_norm.pow 2).neg).const_mul Real.pi⁻¹).measurable
  have h1_eq : (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map e₁ =
      volume.withDensity g₁ := by
    rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hpos1,
      e₁.map_withDensity, he₁.map_eq]
    refine withDensity_congr_ae (ae_of_all _ fun z => ?_)
    rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
    dsimp only
    rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 (e₁.symm z) hpos1]
    simp only [Fintype.card_fin, pow_one, sub_zero, inv_one, Matrix.one_mulVec, Matrix.det_one,
      Complex.one_re, mul_one, Fin.sum_univ_one, Pi.star_apply, Complex.star_def, dotProduct]
    have hnorm : ((starRingEnd ℂ) (e₁.symm z 0) * e₁.symm z 0).re = ‖z‖ ^ 2 := by
      have hz0 : e₁.symm z 0 = z := rfl
      rw [hz0, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
        Complex.normSq_apply]
      ring
    rw [hnorm, div_eq_inv_mul]
  have : IsProbabilityMeasure (volume.withDensity g₁) := by
    rw [← h1_eq]
    infer_instance
  have hfam : (fun _ : Fin d =>
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map e₁) =
      fun _ : Fin d => volume.withDensity g₁ := funext fun _ => h1_eq
  rw [hfam, TauCeti.pi_withDensity (fun _ : Fin d => (volume : Measure ℂ)) (fun _ => hg₁_meas),
    ← MeasureTheory.volume_pi,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hposd]
  refine withDensity_congr_ae (ae_of_all _ fun z => ?_)
  have hnonneg : ∀ k : Fin d, 0 ≤ Real.pi⁻¹ * Real.exp (-‖z k‖ ^ 2) := fun _ => by positivity
  simp_rw [g₁]
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => hnonneg k,
    TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
  dsimp only
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 z hposd]
  congr 1
  simp only [Fintype.card_fin, sub_zero, inv_one, Matrix.one_mulVec, Matrix.det_one,
    Complex.one_re, mul_one, Pi.star_apply, Complex.star_def, dotProduct]
  have hnorm : (∑ k : Fin d, ((starRingEnd ℂ) (z k) * z k).re) = ∑ k : Fin d, ‖z k‖ ^ 2 :=
    Finset.sum_congr rfl fun k _ => by
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
      ring
  have hsum_neg : (∑ k : Fin d, -‖z k‖ ^ 2) = -∑ k : Fin d, ‖z k‖ ^ 2 :=
    Finset.sum_neg_distrib fun k => ‖z k‖ ^ 2
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
    ← Real.exp_sum, hsum_neg, Complex.re_sum, hnorm, div_eq_inv_mul]

/-- **Lemma 2 (`lem:pointsunitball`, i.i.d. component form)**: if `2 ≤ T` and
$\mathbf{z} = (z_1, \ldots, z_{T-1})^{\mathrm{T}}$ has independent $\mathcal{CN}(0, 1)$
components, then $\mathbf{w} = \vartheta_2(\mathbf{z}) = \mathbf{z} f_{T-1}(\|\mathbf{z}\|_2)$ is
uniformly distributed in the open unit ball $\mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$. -/
theorem lemma_pointsunitball {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ} (hT : 2 ≤ T) {Z : Ω → Fin (T - 1) → ℂ}
    (hindep : iIndepFun (fun k ω => Z ω k) P)
    (hZ : ∀ k : Fin (T - 1), HasLaw (fun ω (_ : Fin 1) => Z ω k)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) P) :
    HasLaw (fun ω => vartheta2 T (Z ω)) (unitBallMeasure (T - 1)) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let e₁ : (Fin 1 → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique (Fin 1) ℂ
  have hcomp : ∀ k : Fin (T - 1), HasLaw (fun ω => Z ω k)
      ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map e₁) P :=
    fun k => (HasLaw.mk e₁.measurable.aemeasurable rfl).fun_comp (hZ k)
  have hpi : HasLaw Z
      (Measure.pi fun _ : Fin (T - 1) =>
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map e₁) P :=
    hindep.hasLaw_pi hcomp
  rw [pi_properComplexGaussian_one_eq] at hpi
  exact hasLaw_vartheta2_properComplexGaussian hT hpi

/-- **Appendix A Expectation Formula**: for `2 ≤ T` and any integrable function
$g : \mathbb{C}^{T-1} \to E$,
$\frac{1}{\pi^{T-1}} \int_{\mathbb{C}^{T-1}} g(\vartheta_2(\mathbf{z})) e^{-\|\mathbf{z}\|_2^2}
\,d\mathbf{z} = \frac{\Gamma(T)}{\pi^{T-1}} \int_{\mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)}
g(\mathbf{w})\,d\mathbf{w}$. -/
theorem integral_vartheta2_mul_exp_neg_normSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℕ} (hT : 2 ≤ T) {g : (Fin (T - 1) → ℂ) → E}
    (hg : Integrable g (unitBallMeasure (T - 1))) :
    (Real.pi ^ (T - 1))⁻¹ •
        (∫ z : Fin (T - 1) → ℂ, Real.exp (-euclidNormSq (T - 1) z) • g (vartheta2 T z)) =
      (Real.Gamma T / Real.pi ^ (T - 1)) •
        (∫ w in complexUnitBall (T - 1), g w) := by
  have hT_eq : (T : ℝ) = ((T - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one, sub_add_cancel]
  have hL : (∫ w, g w ∂((TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin (T - 1) → ℂ) 1).map (vartheta2 T))) =
      (Real.pi ^ (T - 1))⁻¹ •
        (∫ z : Fin (T - 1) → ℂ, Real.exp (-euclidNormSq (T - 1) z) • g (vartheta2 T z)) := by
    have hmap_int := integral_map (contDiff_vartheta2 hT).continuous.aemeasurable
      (by rw [map_vartheta2_properComplexGaussianMeasure hT]; exact hg.aestronglyMeasurable)
    rw [hmap_int]
    have hpos : (1 : Matrix (Fin (T - 1)) (Fin (T - 1)) ℂ).PosDef := Matrix.PosDef.one
    rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hpos]
    have hmeas_pdf : Measurable
        (TauCeti.Probability.properComplexGaussianPDF (0 : Fin (T - 1) → ℂ) 1) :=
      TauCeti.Probability.measurable_properComplexGaussianPDF _ _
    have hlt : ∀ᵐ z ∂(volume : Measure (Fin (T - 1) → ℂ)),
        TauCeti.Probability.properComplexGaussianPDF (0 : Fin (T - 1) → ℂ) 1 z < ⊤ :=
      ae_of_all _ fun z => by
        rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
        exact ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_pdf hlt, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
    dsimp only
    rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 z hpos]
    simp only [Fintype.card_fin, sub_zero, inv_one, Matrix.one_mulVec, Matrix.det_one,
      Complex.one_re, mul_one, Pi.star_apply, Complex.star_def, dotProduct]
    rw [ENNReal.toReal_ofReal (by positivity)]
    have hnorm : (∑ k : Fin (T - 1), ((starRingEnd ℂ) (z k) * z k).re) =
        euclidNormSq (T - 1) z :=
      Finset.sum_congr rfl fun k _ => by
        rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
        ring
    rw [Complex.re_sum, hnorm, smul_smul, div_eq_inv_mul]
  have hR : (∫ w, g w ∂(unitBallMeasure (T - 1))) =
      (Real.Gamma T / Real.pi ^ (T - 1)) • (∫ w in complexUnitBall (T - 1), g w) := by
    rw [unitBallMeasure_eq_smul_restrict, integral_smul_measure]
    have hnonneg : 0 ≤ Real.Gamma ((T - 1 : ℕ) + 1) / Real.pi ^ (T - 1) := by positivity
    rw [ENNReal.toReal_ofReal hnonneg, hT_eq]
  rw [← hL, map_vartheta2_properComplexGaussianMeasure hT, hR]

/-- **Remark 1 (Chi-squared squared norm)**: if $\mathbf{z} \sim \mathcal{CN}(\mathbf{0},
\mathbf{I}_d)$, then $2 \|\mathbf{z}\|_2^2 \sim \chi^2_{2d}$. -/
theorem map_two_mul_norm_sq_properComplexGaussian (d : ℕ) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin d → ℂ) 1).map
        (fun z => 2 * euclidNormSq d z) =
      TauCeti.Probability.chiSquaredMeasure (2 * d) := by
  let φ : (Fin d ⊕ Fin d → ℝ) → (Fin d → ℂ) :=
    fun y k => ⟨y (Sum.inl k) / √2, y (Sum.inr k) / √2⟩
  have hφ_meas : Measurable φ := by
    refine Measurable.of_eval fun k => ?_
    have h1 : Measurable fun y : Fin d ⊕ Fin d → ℝ => y (Sum.inl k) / √2 :=
      (measurable_pi_apply (Sum.inl k) :
        Measurable fun y : Fin d ⊕ Fin d → ℝ => y (Sum.inl k)).div_const √2
    have h2 : Measurable fun y : Fin d ⊕ Fin d → ℝ => y (Sum.inr k) / √2 :=
      (measurable_pi_apply (Sum.inr k) :
        Measurable fun y : Fin d ⊕ Fin d → ℝ => y (Sum.inr k)).div_const √2
    have heq : (fun y : Fin d ⊕ Fin d → ℝ => φ y k) =
        (Complex.ofReal ∘ fun y : Fin d ⊕ Fin d → ℝ => y (Sum.inl k) / √2) +
          fun y => (Complex.ofReal ∘ fun y : Fin d ⊕ Fin d → ℝ => y (Sum.inr k) / √2) y *
            Complex.I := by
      funext y; exact Complex.ext_iff.2 ⟨by simp [φ], by simp [φ]⟩
    rw [heq]
    exact (Complex.continuous_ofReal.measurable.comp h1).add
      ((Complex.continuous_ofReal.measurable.comp h2).mul_const Complex.I)
  have hscale : (gaussianReal (0 : ℝ) 1).map (fun x : ℝ => x / √2) = gaussianReal 0 (1 / 2) := by
    have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√2)⁻¹
    simp only [mul_zero, mul_one] at h
    convert h using 1
    · congr 1; funext x; rw [div_eq_inv_mul]
    · congr 1; ext; norm_num
  have hmap_φ : (Measure.pi fun _ : Fin d ⊕ Fin d => gaussianReal (0 : ℝ) 1).map φ =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin d → ℂ) 1 := by
    let g : (Fin d ⊕ Fin d → ℝ) → (Fin d ⊕ Fin d → ℝ) := fun y i => y i / √2
    have hg_meas : Measurable g := Measurable.of_eval fun i =>
      (measurable_pi_apply i : Measurable fun y : Fin d ⊕ Fin d → ℝ => y i).div_const √2
    have hmp_g : MeasurePreserving g
        (Measure.pi fun _ : Fin d ⊕ Fin d => gaussianReal (0 : ℝ) 1)
        (Measure.pi fun _ : Fin d ⊕ Fin d => gaussianReal 0 (1 / 2)) :=
      measurePreserving_pi _ _ fun _ => ⟨measurable_id.div_const √2, hscale⟩
    let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => ℝ)
    have he_mp : MeasurePreserving e
        (Measure.pi fun _ : Fin d ⊕ Fin d => gaussianReal (0 : ℝ) (1 / 2))
        ((Measure.pi fun _ : Fin d => gaussianReal 0 (1 / 2)).prod
          (Measure.pi fun _ : Fin d => gaussianReal 0 (1 / 2))) :=
      measurePreserving_sumPiEquivProdPi fun _ => gaussianReal 0 (1 / 2)
    have hcomp : φ = (splitComplexEquiv d) ∘ e ∘ g := by funext y; ext k; rfl
    rw [hcomp, ← Measure.map_map (splitComplexEquiv d).continuous.measurable
      (e.measurable.comp hg_meas), ← Measure.map_map e.measurable hg_meas, hmp_g.map_eq,
      he_mp.map_eq, map_splitComplexEquiv_pi_gaussianReal]
  have hcomp_norm : (fun z : Fin d → ℂ => 2 * euclidNormSq d z) ∘ φ =
      fun y : Fin d ⊕ Fin d → ℝ => ∑ i : Fin d ⊕ Fin d, y i ^ 2 := by
    funext y
    simp only [Function.comp_apply, euclidNormSq_def, φ, Fintype.sum_sum_type]
    have hterm : ∀ k : Fin d,
        ‖(⟨y (Sum.inl k) / √2, y (Sum.inr k) / √2⟩ : ℂ)‖ ^ 2 =
          (y (Sum.inl k) ^ 2 + y (Sum.inr k) ^ 2) / 2 := fun k => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      change (y (Sum.inl k) / √2) * (y (Sum.inl k) / √2) +
          (y (Sum.inr k) / √2) * (y (Sum.inr k) / √2) = _
      rw [← sq, ← sq, div_pow, div_pow, hsq]
      ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
    ring
  rw [← hmap_φ, Measure.map_map ((contDiff_euclidNormSq d).continuous.measurable.const_mul 2)
    hφ_meas, hcomp_norm]
  have hchi := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin d ⊕ Fin d) 1
  simp only [NNReal.coe_one, one_mul, Measure.map_id', Fintype.card_sum, Fintype.card_fin] at hchi
  rw [hchi, Nat.cast_add, two_mul]

/-- **Remark 1 (Chi-squared squared norm, `HasLaw` form)**: if $\mathbf{Z} \sim
\mathcal{CN}(\mathbf{0}, \mathbf{I}_d)$, then $2 \|\mathbf{Z}\|_2^2 \sim \chi^2_{2d}$. -/
theorem hasLaw_two_mul_norm_sq_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {Z : Ω → Fin d → ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin d → ℂ) 1) P) :
    HasLaw (fun ω => 2 * euclidNormSq d (Z ω))
      (TauCeti.Probability.chiSquaredMeasure (2 * d)) P := by
  have hmeas : Measurable (fun z : Fin d → ℂ => 2 * euclidNormSq d z) :=
    (contDiff_euclidNormSq d).continuous.measurable.const_mul 2
  exact (HasLaw.mk hmeas.aemeasurable (map_two_mul_norm_sq_properComplexGaussian d)).fun_comp hZ

/-- **Remark 1 (Closed-form $\chi^2_{2d}$ CDF)**: for `0 ≤ y`,
$F_{\chi^2_{2d}}(y) = 1 - e^{-y/2} \sum_{k=0}^{d-1} \frac{y^k}{2^k k!}$. -/
theorem cdf_chiSquared_two_mul_nat (d : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    cdf (TauCeti.Probability.chiSquaredMeasure (2 * d)) y =
      1 - Real.exp (-y / 2) * ∑ k ∈ Finset.range d, y ^ k / (2 ^ k * (k.factorial : ℝ)) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [hy]
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  rw [TauCeti.Probability.cdf_chiSquaredMeasure_eq hd_pos y]
  have hdiv : (2 * (d : ℝ)) / 2 = (d : ℝ) := by ring
  rw [hdiv, TauCeti.regularizedGamma_natCast hd (by positivity)]
  congr 1
  rw [show -(y / 2) = -y / 2 by ring]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_pow]; ring

/-- **Remark 1 (Direction-and-chi-squared representation of $\vartheta_2$)**:
for `2 ≤ T` and all $\mathbf{z} \in \mathbb{C}^{T-1}$,
$\vartheta_2(\mathbf{z}) = \frac{\mathbf{z}}{\|\mathbf{z}\|_2}
\left(F_{\chi^2_{2(T-1)}}(2\|\mathbf{z}\|_2^2)\right)^{1/(2(T-1))}$. -/
theorem vartheta2_eq_chiSquared_cdf_smul {T : ℕ} (hT : 2 ≤ T) (z : Fin (T - 1) → ℂ) :
    vartheta2 T z =
      ((cdf (TauCeti.Probability.chiSquaredMeasure (2 * (T - 1)))
        (2 * euclidNormSq (T - 1) z)) ^ (1 / (2 * ((T - 1 : ℕ) : ℝ))) /
        ‖euclidVec (T - 1) z‖) • z := by
  by_cases hz : z = 0
  · subst hz; simp [vartheta2_zero]
  have hd : 1 ≤ T - 1 := by omega
  have hvec_ne : euclidVec (T - 1) z ≠ 0 := by
    intro h; apply hz; ext k
    exact congrArg (fun x : EuclideanSpace ℂ (Fin (T - 1)) => x k) h
  have ht_pos : 0 < ‖euclidVec (T - 1) z‖ := norm_pos_iff.2 hvec_ne
  rw [vartheta2_eq_fRadial_smul T z]
  congr 1
  have hT1 : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
  have hpos_df : (0 : ℝ) < 2 * ((T : ℝ) - 1) := by
    rw [← hT1]; exact mul_pos two_pos (Nat.cast_pos.2 hd)
  have hcast : ((2 * (T - 1) : ℕ) : ℝ) = 2 * ((T - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
  have hcdf : cdf (TauCeti.Probability.chiSquaredMeasure (2 * (T - 1)))
      (2 * euclidNormSq (T - 1) z) =
      TauCeti.regularizedGamma ((T - 1 : ℕ) : ℝ) (‖euclidVec (T - 1) z‖ ^ 2) := by
    have h1 := TauCeti.Probability.cdf_chiSquaredMeasure_eq hpos_df (2 * euclidNormSq (T - 1) z)
    rw [mul_div_cancel_left₀ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero] at h1
    conv_rhs at h1 => rw [← hT1, ← norm_sq_euclidVec z]
    exact h1
  have hker := (radialKernel_eq_regularizedGamma hd (sq_pos_of_pos ht_pos)).1
  have hpow_t : (‖euclidVec (T - 1) z‖ ^ 2) ^ (T - 1) =
      ‖euclidVec (T - 1) z‖ ^ (2 * (T - 1)) := by rw [← pow_mul]
  rw [hcdf, ← hker, hpow_t,
    Real.mul_rpow (pow_nonneg ht_pos.le _) (radialKernel_pos hd _).le]
  have hrpow_t : (‖euclidVec (T - 1) z‖ ^ (2 * (T - 1))) ^
      (1 / (2 * ((T - 1 : ℕ) : ℝ))) = ‖euclidVec (T - 1) z‖ := by
    rw [← Real.rpow_natCast _ (2 * (T - 1)), hcast, ← Real.rpow_mul ht_pos.le,
      mul_one_div_cancel (by positivity), Real.rpow_one]
  rw [hrpow_t, mul_div_cancel_left₀ _ ht_pos.ne', fRadial_def, norm_sq_euclidVec]

/-- **Remark 1 (Beta distribution of squared norm)**: for `2 ≤ T`, the squared norm
$\|\mathbf{w}\|_2^2$ under `unitBallMeasure (T - 1)` has law $\mathrm{Beta}(T - 1, 1)$. -/
theorem map_norm_sq_unitBallMeasure {T : ℕ} (hT : 2 ≤ T) :
    (unitBallMeasure (T - 1)).map (euclidNormSq (T - 1)) =
      ProbabilityTheory.betaMeasure ((T - 1 : ℕ) : ℝ) 1 := by
  have hd : 1 ≤ T - 1 := by omega
  have : Nonempty (Fin (T - 1)) := Fin.pos_iff_nonempty.mp hd
  have hball := TauCeti.Probability.map_sq_norm_sub_div_uniformBallMeasure
    (E := EuclideanSpace ℂ (Fin (T - 1))) 0 one_pos
  have hdiv : ((Module.finrank ℝ (EuclideanSpace ℂ (Fin (T - 1))) : ℝ) / 2) =
      ((T - 1 : ℕ) : ℝ) := by
    rw [finrank_real_complexEuclidean (T - 1), Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hdiv] at hball
  have hcoe : (WithLp.linearEquiv 2 ℂ (Fin (T - 1) → ℂ) :
      EuclideanSpace ℂ (Fin (T - 1)) → (Fin (T - 1) → ℂ)) = WithLp.ofLp := rfl
  rw [unitBallMeasure_def, hcoe, Measure.map_map
    (contDiff_euclidNormSq (T - 1)).continuous.measurable
    (PiLp.continuous_ofLp 2 (fun _ : Fin (T - 1) => ℂ)).measurable]
  convert hball using 2
  funext x
  simp only [Function.comp_apply, sub_zero, div_one]
  exact (norm_sq_euclidVec (WithLp.ofLp x)).symm

/-- **Remark 1 (Lower incomplete gamma representation)**: for `2 ≤ T` and `t : ℝ`,
$\int_0^{t^2} s^{T-2} e^{-s}\,ds = \gamma(T - 1, t^2)$. -/
theorem integral_rpow_mul_exp_neg_eq_lowerIncompleteGamma {T : ℕ} (hT : 2 ≤ T) (t : ℝ) :
    (∫ s in (0 : ℝ)..(t ^ 2), s ^ ((T : ℝ) - 2) * Real.exp (-s)) =
      TauCeti.lowerIncompleteGamma ((T - 1 : ℕ) : ℝ) (t ^ 2) := by
  rw [TauCeti.lowerIncompleteGamma_eq_integral (sq_nonneg t)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  congr 2
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  ring

/-- **Remark 1 (Lower incomplete gamma representation, natural-exponent form)**:
for `2 ≤ T` and `t : ℝ`, $\int_0^{t^2} s^{T-2} e^{-s}\,ds = \gamma(T - 1, t^2)$. -/
theorem integral_pow_mul_exp_neg_eq_lowerIncompleteGamma {T : ℕ} (hT : 2 ≤ T) (t : ℝ) :
    (∫ s in (0 : ℝ)..(t ^ 2), s ^ (T - 2) * Real.exp (-s)) =
      TauCeti.lowerIncompleteGamma ((T - 1 : ℕ) : ℝ) (t ^ 2) := by
  rw [← integral_rpow_mul_exp_neg_eq_lowerIncompleteGamma hT t]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [← Real.rpow_natCast s (T - 2), Nat.cast_sub hT, Nat.cast_ofNat]

end Papers.arxiv_2209_04172
