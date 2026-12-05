module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Senbao Jiang, Xiaofan Li, "A Modified Trapezoidal Rule for a Class of Weakly Singular Integrals
in n Dimensions", arXiv:2208.09753 (v1), https://arxiv.org/abs/2208.09753. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2208_09753.BenchmarkFunctions
public import Papers.arxiv_2208_09753.QuadratureRule

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Exact Benchmark and Moment Integrals in Three Dimensions

This module proves the four closed-form analytical integral evaluations in three dimensions used
in the numerical verification and Richardson weight computation for the modified trapezoidal rule:

* Exact reference values `J₁ = (148281598410752 / 943446919389975) π` and
  `J₂ = (85458944 / 4504759875) π` of `∫ φ(x) s₁(x) dx` and `∫ φ(x) s₂(x) dx` for the compactly
  supported `C^8` benchmark function `benchmarkPhi` and weakly singular kernels `kernelS1` and
  `kernelS2` (both over `ℝ³` and over `ℝ³ \ {0}`).
* Closed-form Gamma-function formulas for the stretched-Gaussian moment integrals
  `∫ g(x) s₁(x) x^{2ξ} dx` and `∫ g(x) s₂(x) x^{2ξ - e₁} dx` with
  `g(x) = benchmarkSchwartzG 3 x = exp(-‖x‖^8)`, both on `ℝ³` and on `ℝ³ \ {0}`.

The proofs avoid trigonometric spherical-coordinate Jacobians by deriving the exact even-monomial
integrals on `S²` directly from Fubini factorization of the three-dimensional Gaussian against
`TauCeti.integral_eq_integral_Ioi_integral_toSphere`.

## Main declarations

* `integral_benchmarkPhi_mul_kernelS1`,
  `setIntegral_compl_zero_benchmarkPhi_mul_kernelS1`.
* `integral_benchmarkPhi_mul_kernelS2`,
  `setIntegral_compl_zero_benchmarkPhi_mul_kernelS2`.
* `integral_benchmarkSchwartzG_mul_kernelS1_monomial`,
  `setIntegral_compl_zero_benchmarkSchwartzG_mul_kernelS1_monomial`,
  `integral_benchmarkSchwartzG_mul_kernelS1_shiftedMonomial`,
  `setIntegral_compl_zero_benchmarkSchwartzG_mul_kernelS1_shiftedMonomial`.
* `integral_benchmarkSchwartzG_mul_kernelS2_shiftedMonomial`,
  `setIntegral_compl_zero_benchmarkSchwartzG_mul_kernelS2_shiftedMonomial`,
  `integral_benchmarkSchwartzG_mul_kernelS2_nonnegGrid`,
  `setIntegral_compl_zero_benchmarkSchwartzG_mul_kernelS2_nonnegGrid`.

## Source correspondence

Corresponds to Section 5 (`\label{section:Num Res}`) of Senbao Jiang and Xiaofan Li, *A Modified
Trapezoidal Rule for a Class of Weakly Singular Integrals in $n$ Dimensions*
(`arXiv:2208.09753v1`):
* Equation `\label{eq:J_1}` (line 897): `integral_benchmarkPhi_mul_kernelS1`,
  `setIntegral_compl_zero_benchmarkPhi_mul_kernelS1`.
* Equation `\label{eq:J_2}` (line 898): `integral_benchmarkPhi_mul_kernelS2`,
  `setIntegral_compl_zero_benchmarkPhi_mul_kernelS2`.
* Unnumbered displayed moment integral for `s₁` in Section 5.1 (line 907):
  `integral_benchmarkSchwartzG_mul_kernelS1_monomial`,
  `setIntegral_compl_zero_benchmarkSchwartzG_mul_kernelS1_monomial`,
  `integral_benchmarkSchwartzG_mul_kernelS1_shiftedMonomial`,
  `setIntegral_compl_zero_benchmarkSchwartzG_mul_kernelS1_shiftedMonomial`.
* Unnumbered displayed moment integral for `s₂` in Section 5.1 (line 909):
  `integral_benchmarkSchwartzG_mul_kernelS2_shiftedMonomial`,
  `setIntegral_compl_zero_benchmarkSchwartzG_mul_kernelS2_shiftedMonomial`,
  `integral_benchmarkSchwartzG_mul_kernelS2_nonnegGrid`,
  `setIntegral_compl_zero_benchmarkSchwartzG_mul_kernelS2_nonnegGrid`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09753

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff Real SchwartzMap

section PolarAndSphereFactorization

private lemma setIntegral_compl_zero_3d (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    (∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), f x) = ∫ x, f x := by
  have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    compl_mem_ae_iff.2 (MeasureTheory.measure_singleton 0)
  rw [Measure.restrict_eq_self_of_ae_mem hae]

private lemma ae_ne_zero_3d : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume, x ≠ 0 := by
  filter_upwards [compl_mem_ae_iff.2
    (MeasureTheory.measure_singleton (0 : EuclideanSpace ℝ (Fin 3)))] with x hx
  exact Set.mem_compl_singleton_iff.1 hx

private lemma integral_even_pow_mul_exp_neg_sq (m : ℕ) :
    ∫ t : ℝ, t ^ (2 * m) * Real.exp (-t ^ 2) = Real.Gamma (1 / 2 + (m : ℝ)) := by
  have hfun : (fun t : ℝ ↦ t ^ (2 * m) * Real.exp (-t ^ 2)) =
      fun t : ℝ ↦ |t| ^ ((2 * m : ℕ) : ℝ) * Real.exp (-|t| ^ (2 : ℝ)) := by
    ext t
    have habs : |t| ^ (2 * m) = t ^ (2 * m) := by rw [pow_mul, sq_abs, ← pow_mul]
    rw [Real.rpow_natCast, Real.rpow_two, sq_abs, habs]
  rw [hfun, integral_comp_abs (f := fun u : ℝ ↦ u ^ ((2 * m : ℕ) : ℝ) * Real.exp (-u ^ (2 : ℝ))),
    integral_rpow_mul_exp_neg_rpow (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * m)])]
  have hexp : (((2 * m : ℕ) : ℝ) + 1) / 2 = 1 / 2 + (m : ℝ) := by push_cast; ring
  rw [hexp]; ring

private lemma integral_monomial_even_mul_exp_neg_norm_sq (m : Fin 3 → ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin 3),
        monomial (fun i ↦ 2 * m i) x * Real.exp (-‖x‖ ^ 2)) =
      Real.Gamma (1 / 2 + (m 0 : ℝ)) * Real.Gamma (1 / 2 + (m 1 : ℝ)) *
        Real.Gamma (1 / 2 + (m 2 : ℝ)) := by
  have hfactor (x : EuclideanSpace ℝ (Fin 3)) :
      monomial (fun i ↦ 2 * m i) x * Real.exp (-‖x‖ ^ 2) =
        ∏ i : Fin 3, (x.ofLp i ^ (2 * m i) * Real.exp (-x.ofLp i ^ 2)) := by
    rw [monomial_def, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum,
      ← Finset.prod_mul_distrib]
  simp_rw [hfactor]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hcomp :
      (∫ x : EuclideanSpace ℝ (Fin 3),
          ∏ i : Fin 3, (x.ofLp i ^ (2 * m i) * Real.exp (-x.ofLp i ^ 2))) =
        ∫ y : Fin 3 → ℝ, ∏ i : Fin 3, (y i ^ (2 * m i) * Real.exp (-y i ^ 2)) := by
    simpa using hmp.integral_comp'
      (fun y : Fin 3 → ℝ ↦ ∏ i : Fin 3, (y i ^ (2 * m i) * Real.exp (-y i ^ 2)))
  rw [hcomp, MeasureTheory.integral_fin_nat_prod_volume_eq_prod
    (fun i (t : ℝ) ↦ t ^ (2 * m i) * Real.exp (-t ^ 2)), Fin.prod_univ_three]
  simp only [integral_even_pow_mul_exp_neg_sq, mul_assoc]

private lemma integrable_monomial_even_mul_exp_neg_norm_sq (m : Fin 3 → ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      monomial (fun i ↦ 2 * m i) x * Real.exp (-‖x‖ ^ 2)) volume := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_monomial_even_mul_exp_neg_norm_sq]
  have h0 : 0 < Real.Gamma (1 / 2 + (m 0 : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  have h1 : 0 < Real.Gamma (1 / 2 + (m 1 : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma (1 / 2 + (m 2 : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private lemma integral_monomial_mul_radial_eq (α : Fin 3 → ℕ) (φ : ℝ → ℝ)
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ monomial α x * φ ‖x‖) volume) :
    (∫ x : EuclideanSpace ℝ (Fin 3), monomial α x * φ ‖x‖) =
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          monomial α (u : EuclideanSpace ℝ (Fin 3)) ∂volume.toSphere) *
        ∫ r in Ioi (0 : ℝ), r ^ ((∑ i : Fin 3, α i) + 2) * φ r := by
  let E := EuclideanSpace ℝ (Fin 3)
  have hpolar := TauCeti.integral_eq_integral_Ioi_integral_toSphere
    (fun x : E ↦ monomial α x * φ ‖x‖) hf
  have hfin : Module.finrank ℝ E - 1 = 2 := by simp [E]
  rw [hpolar, hfin]
  let S : ℝ := ∫ u : sphere (0 : E) 1, monomial α (u : E) ∂volume.toSphere
  have hcongr : EqOn
      (fun r : ℝ ↦ r ^ 2 • ∫ u : sphere (0 : E) 1,
        monomial α (r • (u : E)) * φ ‖r • (u : E)‖ ∂volume.toSphere)
      (fun r : ℝ ↦ (r ^ ((∑ i : Fin 3, α i) + 2) * φ r) * S) (Ioi 0) := by
    intro r hr
    dsimp only
    have hr0 : 0 ≤ r := hr.le
    have hinner :
        (∫ u : sphere (0 : E) 1,
            monomial α (r • (u : E)) * φ ‖r • (u : E)‖ ∂volume.toSphere) =
          (r ^ (∑ i : Fin 3, α i) * φ r) * S := by
      have hu_eq (u : sphere (0 : E) 1) :
          monomial α (r • (u : E)) * φ ‖r • (u : E)‖ =
            (r ^ (∑ i : Fin 3, α i) * φ r) * monomial α (u : E) := by
        rw [monomial_smul, norm_smul, Real.norm_of_nonneg hr0, norm_eq_of_mem_sphere u, mul_one]
        ring
      simp_rw [hu_eq]
      exact integral_const_mul (r ^ (∑ i : Fin 3, α i) * φ r) _
    rw [smul_eq_mul, hinner, pow_add]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const, mul_comm]

private lemma integral_toSphere_even_monomial (m : Fin 3 → ℕ) :
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        monomial (fun i ↦ 2 * m i) (u : EuclideanSpace ℝ (Fin 3)) ∂volume.toSphere) =
      2 * Real.Gamma (1 / 2 + (m 0 : ℝ)) * Real.Gamma (1 / 2 + (m 1 : ℝ)) *
        Real.Gamma (1 / 2 + (m 2 : ℝ)) /
      Real.Gamma (3 / 2 + (m 0 : ℝ) + (m 1 : ℝ) + (m 2 : ℝ)) := by
  have hfac := integral_monomial_mul_radial_eq (fun i ↦ 2 * m i) (fun r ↦ Real.exp (-r ^ 2))
    (integrable_monomial_even_mul_exp_neg_norm_sq m)
  rw [integral_monomial_even_mul_exp_neg_norm_sq m] at hfac
  let K : ℕ := (∑ i : Fin 3, 2 * m i) + 2
  have hrad : (∫ r in Ioi (0 : ℝ), r ^ K * Real.exp (-r ^ 2)) =
      (1 / 2) * Real.Gamma (3 / 2 + (m 0 : ℝ) + (m 1 : ℝ) + (m 2 : ℝ)) := by
    have hcongr : EqOn (fun r : ℝ ↦ r ^ K * Real.exp (-r ^ 2))
        (fun r : ℝ ↦ r ^ (K : ℝ) * Real.exp (-r ^ (2 : ℝ))) (Ioi 0) := by
      intro r _; dsimp only; rw [Real.rpow_natCast, Real.rpow_two]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_rpow_mul_exp_neg_rpow (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) K])]
    congr 2
    simp only [K, Fin.sum_univ_three]; push_cast; ring
  rw [hrad] at hfac
  have hgpos : 0 < Real.Gamma (3 / 2 + (m 0 : ℝ) + (m 1 : ℝ) + (m 2 : ℝ)) :=
    Real.Gamma_pos_of_pos (by positivity)
  rw [eq_div_iff hgpos.ne']
  linarith

end PolarAndSphereFactorization

section MomentIntegrals

private lemma integral_Ioi_pow_mul_rpow_exp_neg_pow8 (K : ℕ) (α : ℝ)
    (hq : -1 < (K : ℝ) + α) :
    (∫ r in Ioi (0 : ℝ), r ^ K * (r ^ α * Real.exp (-r ^ 8))) =
      (1 / 8) * Real.Gamma (((K : ℝ) + α + 1) / 8) := by
  have hcongr : EqOn (fun r : ℝ ↦ r ^ K * (r ^ α * Real.exp (-r ^ 8)))
      (fun r : ℝ ↦ r ^ ((K : ℝ) + α) * Real.exp (-r ^ (8 : ℝ))) (Ioi 0) := by
    intro r hr
    dsimp only
    rw [← mul_assoc, ← Real.rpow_natCast r K, ← Real.rpow_add hr, ← Real.rpow_natCast r 8]
    norm_num
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_rpow_mul_exp_neg_rpow (by norm_num) hq]

/-- Exact three-dimensional moment integral of `g(x) = exp(-‖x‖^8)` against `kernelS1` and an
even monomial `x ^ (2 • ξ)`. -/
theorem integral_benchmarkSchwartzG_mul_kernelS1_monomial (ξ : Fin 3 → ℕ) :
    ∫ x, benchmarkSchwartzG 3 x * kernelS1 x * monomial (2 • ξ) x =
      2 * Real.Gamma (3 / 2 + (ξ 0 : ℝ)) * Real.Gamma (1 / 2 + (ξ 1 : ℝ)) *
        Real.Gamma (1 / 2 + (ξ 2 : ℝ)) *
        Real.Gamma ((3 / 2 + 2 * (ξ 0 : ℝ) + 2 * (ξ 1 : ℝ) + 2 * (ξ 2 : ℝ)) / 8) /
      (8 * Real.Gamma (5 / 2 + (ξ 0 : ℝ) + (ξ 1 : ℝ) + (ξ 2 : ℝ))) := by
  let m : Fin 3 → ℕ := ![ξ 0 + 1, ξ 1, ξ 2]
  let φ₁ : ℝ → ℝ := fun r ↦ r ^ (-7 / 2 : ℝ) * Real.exp (-r ^ 8)
  have hint0 := integrable_mul_kernel_monomial_schwartz (benchmarkSchwartzG 3) kernelS1 (2 • ξ)
  have hae :
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
          benchmarkSchwartzG 3 x * kernelS1 x * monomial (2 • ξ) x) =ᵐ[volume]
        fun x ↦ monomial (fun i ↦ 2 * m i) x * φ₁ ‖x‖ := by
    filter_upwards [ae_ne_zero_3d] with x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
    simp only [benchmarkSchwartzG_apply, kernelS1_apply, monomial_def, Fin.prod_univ_three,
      Pi.smul_apply, smul_eq_mul, m, φ₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [div_eq_mul_inv, ← Real.rpow_neg hnx.le, show -(7 / 2 : ℝ) = (-7 / 2 : ℝ) by norm_num,
      show 2 * (ξ 0 + 1) = 2 * ξ 0 + 2 by ring, pow_add]
    ring
  rw [integral_congr_ae hae,
    integral_monomial_mul_radial_eq (fun i ↦ 2 * m i) φ₁ (hint0.congr hae),
    integral_toSphere_even_monomial m]
  have hsum : (((∑ i : Fin 3, 2 * m i) + 2 : ℕ) : ℝ) + (-7 / 2 : ℝ) =
      1 / 2 + 2 * (ξ 0 : ℝ) + 2 * (ξ 1 : ℝ) + 2 * (ξ 2 : ℝ) := by
    simp only [m, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    push_cast; ring
  have hrad := integral_Ioi_pow_mul_rpow_exp_neg_pow8 ((∑ i : Fin 3, 2 * m i) + 2) (-7 / 2)
    (by rw [hsum]; linarith [show 0 ≤ 2 * (ξ 0 : ℝ) + 2 * (ξ 1 : ℝ) + 2 * (ξ 2 : ℝ) by positivity])
  change _ * (∫ r in Ioi (0 : ℝ), r ^ ((∑ i : Fin 3, 2 * m i) + 2) *
    (r ^ (-7 / 2 : ℝ) * Real.exp (-r ^ 8))) = _
  rw [hrad, hsum]
  simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Nat.cast_add, Nat.cast_one]
  have h1 : (1 / 2 : ℝ) + ((ξ 0 : ℝ) + 1) = 3 / 2 + (ξ 0 : ℝ) := by ring
  have h2 : (3 / 2 : ℝ) + ((ξ 0 : ℝ) + 1) + (ξ 1 : ℝ) + (ξ 2 : ℝ) =
      5 / 2 + (ξ 0 : ℝ) + (ξ 1 : ℝ) + (ξ 2 : ℝ) := by ring
  have h3 : (1 / 2 + 2 * (ξ 0 : ℝ) + 2 * (ξ 1 : ℝ) + 2 * (ξ 2 : ℝ) + 1) / 8 =
      (3 / 2 + 2 * (ξ 0 : ℝ) + 2 * (ξ 1 : ℝ) + 2 * (ξ 2 : ℝ)) / 8 := by ring
  rw [h1, h2, h3]; ring

/-- Punctured-space (`ℝ³ \ {0}`) form of the exact moment integral for `benchmarkSchwartzG 3` and
`kernelS1` against `x ^ (2 • ξ)`. -/
theorem setIntegral_compl_zero_benchmarkSchwartzG_mul_kernelS1_monomial (ξ : Fin 3 → ℕ) :
    (∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))),
        benchmarkSchwartzG 3 x * kernelS1 x * monomial (2 • ξ) x) =
      2 * Real.Gamma (3 / 2 + (ξ 0 : ℝ)) * Real.Gamma (1 / 2 + (ξ 1 : ℝ)) *
        Real.Gamma (1 / 2 + (ξ 2 : ℝ)) *
        Real.Gamma ((3 / 2 + 2 * (ξ 0 : ℝ) + 2 * (ξ 1 : ℝ) + 2 * (ξ 2 : ℝ)) / 8) /
      (8 * Real.Gamma (5 / 2 + (ξ 0 : ℝ) + (ξ 1 : ℝ) + (ξ 2 : ℝ))) := by
  rw [setIntegral_compl_zero_3d, integral_benchmarkSchwartzG_mul_kernelS1_monomial]

/-- Shifted-exponent (`shiftedExponent 0 ξ`) form of the exact moment integral for
`benchmarkSchwartzG 3` and `kernelS1`. -/
theorem integral_benchmarkSchwartzG_mul_kernelS1_shiftedMonomial (ξ : Fin 3 → ℕ) :
    ∫ x, benchmarkSchwartzG 3 x * kernelS1 x * monomial (shiftedExponent 0 ξ) x =
      2 * Real.Gamma (3 / 2 + (ξ 0 : ℝ)) * Real.Gamma (1 / 2 + (ξ 1 : ℝ)) *
        Real.Gamma (1 / 2 + (ξ 2 : ℝ)) *
        Real.Gamma ((3 / 2 + 2 * (ξ 0 : ℝ) + 2 * (ξ 1 : ℝ) + 2 * (ξ 2 : ℝ)) / 8) /
      (8 * Real.Gamma (5 / 2 + (ξ 0 : ℝ) + (ξ 1 : ℝ) + (ξ 2 : ℝ))) := by
  have hshift : shiftedExponent 0 ξ = 2 • ξ := by ext i; simp [shiftedExponent_apply]
  rw [hshift, integral_benchmarkSchwartzG_mul_kernelS1_monomial]

/-- Punctured-space (`ℝ³ \ {0}`) shifted-exponent form of the exact moment integral for
`benchmarkSchwartzG 3` and `kernelS1`. -/
theorem setIntegral_compl_zero_benchmarkSchwartzG_mul_kernelS1_shiftedMonomial (ξ : Fin 3 → ℕ) :
    (∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))),
        benchmarkSchwartzG 3 x * kernelS1 x * monomial (shiftedExponent 0 ξ) x) =
      2 * Real.Gamma (3 / 2 + (ξ 0 : ℝ)) * Real.Gamma (1 / 2 + (ξ 1 : ℝ)) *
        Real.Gamma (1 / 2 + (ξ 2 : ℝ)) *
        Real.Gamma ((3 / 2 + 2 * (ξ 0 : ℝ) + 2 * (ξ 1 : ℝ) + 2 * (ξ 2 : ℝ)) / 8) /
      (8 * Real.Gamma (5 / 2 + (ξ 0 : ℝ) + (ξ 1 : ℝ) + (ξ 2 : ℝ))) := by
  rw [setIntegral_compl_zero_3d, integral_benchmarkSchwartzG_mul_kernelS1_shiftedMonomial]

/-- Exact three-dimensional moment integral of `g(x) = exp(-‖x‖^8)` against `kernelS2` and the
shifted monomial `x ^ (2ξ - e₁)` (`shiftedExponent 1 ξ`) for `1 ≤ ξ 0`. -/
theorem integral_benchmarkSchwartzG_mul_kernelS2_shiftedMonomial (ξ : Fin 3 → ℕ)
    (hξ0 : 1 ≤ ξ 0) :
    ∫ x, benchmarkSchwartzG 3 x * kernelS2 x * monomial (shiftedExponent 1 ξ) x =
      2 * Real.Gamma (1 / 2 + (ξ 0 : ℝ)) * Real.Gamma (1 / 2 + (ξ 1 : ℝ)) *
        Real.Gamma (1 / 2 + (ξ 2 : ℝ)) *
        Real.Gamma ((1 + 2 * (ξ 0 : ℝ) + 2 * (ξ 1 : ℝ) + 2 * (ξ 2 : ℝ)) / 8) /
      (8 * Real.Gamma (3 / 2 + (ξ 0 : ℝ) + (ξ 1 : ℝ) + (ξ 2 : ℝ))) := by
  let φ₂ : ℝ → ℝ := fun r ↦ r ^ (-2 : ℝ) * Real.exp (-r ^ 8)
  have hint0 :=
    integrable_mul_kernel_monomial_schwartz (benchmarkSchwartzG 3) kernelS2 (shiftedExponent 1 ξ)
  have hae :
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
          benchmarkSchwartzG 3 x * kernelS2 x * monomial (shiftedExponent 1 ξ) x) =ᵐ[volume]
        fun x ↦ monomial (fun i ↦ 2 * ξ i) x * φ₂ ‖x‖ := by
    filter_upwards [ae_ne_zero_3d] with x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hpow0 : x 0 * x 0 ^ (2 * ξ 0 - 1) = x 0 ^ (2 * ξ 0) := by
      rw [← pow_succ', show 2 * ξ 0 - 1 + 1 = 2 * ξ 0 by omega]
    simp only [benchmarkSchwartzG_apply, kernelS2_apply, monomial_def, Fin.prod_univ_three,
      shiftedExponent_apply, Fin.val_zero, Fin.val_one, Fin.val_two, zero_lt_one, ↓reduceIte,
      lt_irrefl, show ¬(2 < 1) by decide, φ₂]
    rw [div_eq_mul_inv, ← Real.rpow_neg hnx.le]
    calc Real.exp (-‖x‖ ^ 8) * (x 0 * ‖x‖ ^ (-2 : ℝ)) *
          (x 0 ^ (2 * ξ 0 - 1) * x 1 ^ (2 * ξ 1) * x 2 ^ (2 * ξ 2))
        = ((x 0 * x 0 ^ (2 * ξ 0 - 1)) * x 1 ^ (2 * ξ 1) * x 2 ^ (2 * ξ 2)) *
            (‖x‖ ^ (-2 : ℝ) * Real.exp (-‖x‖ ^ 8)) := by ring
      _ = x 0 ^ (2 * ξ 0) * x 1 ^ (2 * ξ 1) * x 2 ^ (2 * ξ 2) *
            (‖x‖ ^ (-2 : ℝ) * Real.exp (-‖x‖ ^ 8)) := by rw [hpow0]
  rw [integral_congr_ae hae,
    integral_monomial_mul_radial_eq (fun i ↦ 2 * ξ i) φ₂ (hint0.congr hae),
    integral_toSphere_even_monomial ξ]
  have hsum : (((∑ i : Fin 3, 2 * ξ i) + 2 : ℕ) : ℝ) + (-2 : ℝ) =
      2 * (ξ 0 : ℝ) + 2 * (ξ 1 : ℝ) + 2 * (ξ 2 : ℝ) := by
    simp only [Fin.sum_univ_three]; push_cast; ring
  have hrad := integral_Ioi_pow_mul_rpow_exp_neg_pow8 ((∑ i : Fin 3, 2 * ξ i) + 2) (-2)
    (by rw [hsum]; linarith [show 0 ≤ 2 * (ξ 0 : ℝ) + 2 * (ξ 1 : ℝ) + 2 * (ξ 2 : ℝ) by positivity])
  change _ * (∫ r in Ioi (0 : ℝ), r ^ ((∑ i : Fin 3, 2 * ξ i) + 2) *
    (r ^ (-2 : ℝ) * Real.exp (-r ^ 8))) = _
  rw [hrad, hsum]
  have h1 : (2 * (ξ 0 : ℝ) + 2 * (ξ 1 : ℝ) + 2 * (ξ 2 : ℝ) + 1) / 8 =
      (1 + 2 * (ξ 0 : ℝ) + 2 * (ξ 1 : ℝ) + 2 * (ξ 2 : ℝ)) / 8 := by ring
  rw [h1]; ring

/-- Punctured-space (`ℝ³ \ {0}`) form of the exact moment integral for `benchmarkSchwartzG 3` and
`kernelS2` against `x ^ (2ξ - e₁)` (`1 ≤ ξ 0`). -/
theorem setIntegral_compl_zero_benchmarkSchwartzG_mul_kernelS2_shiftedMonomial (ξ : Fin 3 → ℕ)
    (hξ0 : 1 ≤ ξ 0) :
    (∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))),
        benchmarkSchwartzG 3 x * kernelS2 x * monomial (shiftedExponent 1 ξ) x) =
      2 * Real.Gamma (1 / 2 + (ξ 0 : ℝ)) * Real.Gamma (1 / 2 + (ξ 1 : ℝ)) *
        Real.Gamma (1 / 2 + (ξ 2 : ℝ)) *
        Real.Gamma ((1 + 2 * (ξ 0 : ℝ) + 2 * (ξ 1 : ℝ) + 2 * (ξ 2 : ℝ)) / 8) /
      (8 * Real.Gamma (3 / 2 + (ξ 0 : ℝ) + (ξ 1 : ℝ) + (ξ 2 : ℝ))) := by
  rw [setIntegral_compl_zero_3d, integral_benchmarkSchwartzG_mul_kernelS2_shiftedMonomial ξ hξ0]

/-- Grid specialization of the exact `kernelS2` moment integral for every `ξ : nonnegGrid 3 1 p`,
where `1 ≤ ξ.1 0` holds automatically by grid membership. -/
theorem integral_benchmarkSchwartzG_mul_kernelS2_nonnegGrid {p : ℕ}
    (ξ : nonnegGrid 3 1 p) :
    ∫ x, benchmarkSchwartzG 3 x * kernelS2 x * monomial (shiftedExponent 1 ξ.1) x =
      2 * Real.Gamma (1 / 2 + (ξ.1 0 : ℝ)) * Real.Gamma (1 / 2 + (ξ.1 1 : ℝ)) *
        Real.Gamma (1 / 2 + (ξ.1 2 : ℝ)) *
        Real.Gamma ((1 + 2 * (ξ.1 0 : ℝ) + 2 * (ξ.1 1 : ℝ) + 2 * (ξ.1 2 : ℝ)) / 8) /
      (8 * Real.Gamma (3 / 2 + (ξ.1 0 : ℝ) + (ξ.1 1 : ℝ) + (ξ.1 2 : ℝ))) :=
  integral_benchmarkSchwartzG_mul_kernelS2_shiftedMonomial ξ.1
    ((mem_nonnegGrid.mp ξ.2).2 0 (by decide))

/-- Punctured-space (`ℝ³ \ {0}`) grid specialization of the exact `kernelS2` moment integral for
every `ξ : nonnegGrid 3 1 p`. -/
theorem setIntegral_compl_zero_benchmarkSchwartzG_mul_kernelS2_nonnegGrid {p : ℕ}
    (ξ : nonnegGrid 3 1 p) :
    (∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))),
        benchmarkSchwartzG 3 x * kernelS2 x * monomial (shiftedExponent 1 ξ.1) x) =
      2 * Real.Gamma (1 / 2 + (ξ.1 0 : ℝ)) * Real.Gamma (1 / 2 + (ξ.1 1 : ℝ)) *
        Real.Gamma (1 / 2 + (ξ.1 2 : ℝ)) *
        Real.Gamma ((1 + 2 * (ξ.1 0 : ℝ) + 2 * (ξ.1 1 : ℝ) + 2 * (ξ.1 2 : ℝ)) / 8) /
      (8 * Real.Gamma (3 / 2 + (ξ.1 0 : ℝ) + (ξ.1 1 : ℝ) + (ξ.1 2 : ℝ))) := by
  rw [setIntegral_compl_zero_3d, integral_benchmarkSchwartzG_mul_kernelS2_nonnegGrid]

end MomentIntegrals

section BenchmarkPhiIntegrals

private def gammaHalfCoeff : ℕ → ℝ
  | 0 => 1
  | m + 1 => (1 / 2 + (m : ℝ)) * gammaHalfCoeff m

private lemma gammaHalfCoeff_pos : ∀ m : ℕ, 0 < gammaHalfCoeff m
  | 0 => by simp [gammaHalfCoeff]
  | m + 1 => mul_pos (by positivity) (gammaHalfCoeff_pos m)

private lemma gamma_half_add_nat_eq (m : ℕ) :
    Real.Gamma (1 / 2 + (m : ℝ)) = gammaHalfCoeff m * √Real.pi := by
  induction m with
  | zero => rw [Nat.cast_zero, add_zero, Real.Gamma_one_half_eq]; simp [gammaHalfCoeff]
  | succ m ih =>
    have hne : (1 / 2 + (m : ℝ)) ≠ 0 := by positivity
    have hstep : (1 / 2 : ℝ) + ((m + 1 : ℕ) : ℝ) = (1 / 2 + (m : ℝ)) + 1 := by push_cast; ring
    rw [hstep, Real.Gamma_add_one hne, ih]; simp only [gammaHalfCoeff]; ring

private lemma integral_toSphere_even_monomial_eq_pi (a b c : ℕ) :
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        monomial (fun i ↦ 2 * (![a, b, c] i)) (u : EuclideanSpace ℝ (Fin 3))
          ∂volume.toSphere) =
      (2 * gammaHalfCoeff a * gammaHalfCoeff b * gammaHalfCoeff c /
        gammaHalfCoeff (a + b + c + 1)) * Real.pi := by
  rw [integral_toSphere_even_monomial ![a, b, c]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  have hsum : (3 / 2 : ℝ) + (a : ℝ) + (b : ℝ) + (c : ℝ) =
      1 / 2 + ((a + b + c + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hsum, gamma_half_add_nat_eq a, gamma_half_add_nat_eq b, gamma_half_add_nat_eq c,
    gamma_half_add_nat_eq (a + b + c + 1)]
  have hsqrt_ne : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hden_ne : gammaHalfCoeff (a + b + c + 1) ≠ 0 := (gammaHalfCoeff_pos (a + b + c + 1)).ne'
  have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  calc 2 * (gammaHalfCoeff a * √Real.pi) * (gammaHalfCoeff b * √Real.pi) *
          (gammaHalfCoeff c * √Real.pi) / (gammaHalfCoeff (a + b + c + 1) * √Real.pi)
      = (2 * gammaHalfCoeff a * gammaHalfCoeff b * gammaHalfCoeff c *
          (√Real.pi * √Real.pi) * √Real.pi) /
        (gammaHalfCoeff (a + b + c + 1) * √Real.pi) := by ring
    _ = (2 * gammaHalfCoeff a * gammaHalfCoeff b * gammaHalfCoeff c /
          gammaHalfCoeff (a + b + c + 1)) * Real.pi := by
        rw [hsq]; field_simp [hsqrt_ne, hden_ne]

private def radialPoly9 (r : ℝ) : ℝ := max ((1 - r ^ 2) ^ 9) 0

private def radialPoly9IntegralVal (q : ℝ) : ℝ :=
  1 / (q + 1) - 9 / (q + 3) + 36 / (q + 5) - 84 / (q + 7) + 126 / (q + 9) -
    126 / (q + 11) + 84 / (q + 13) - 36 / (q + 15) + 9 / (q + 17) - 1 / (q + 19)

private def binom9Coeff : ℕ → ℝ
  | 0 => 1 | 1 => -9 | 2 => 36 | 3 => -84 | 4 => 126
  | 5 => -126 | 6 => 84 | 7 => -36 | 8 => 9 | _ => -1

private lemma integral_Ioi_rpow_mul_radialPoly9 {q : ℝ} (hq : 0 < q) :
    ∫ r in Ioi (0 : ℝ), r ^ q * radialPoly9 r = radialPoly9IntegralVal q := by
  have hsdiff : ∀ r ∈ Ioi (0 : ℝ) \ Ioc (0 : ℝ) 1, r ^ q * radialPoly9 r = 0 := by
    intro r hr
    have hr_gt : 1 < r := not_le.1 fun hle ↦ hr.2 ⟨hr.1, hle⟩
    have hsq : 1 < r ^ 2 := one_lt_pow₀ hr_gt (by decide)
    have hpow : (1 - r ^ 2) ^ 9 ≤ 0 := Odd.pow_nonpos (by decide) (by linarith)
    simp [radialPoly9, max_eq_right hpow]
  rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self hsdiff, ← intervalIntegral.integral_of_le zero_le_one]
  have heq_on : EqOn (fun r : ℝ ↦ r ^ q * radialPoly9 r)
      (fun r : ℝ ↦ ∑ k ∈ Finset.range 10, binom9Coeff k * r ^ (q + 2 * (k : ℝ)))
      (uIcc (0 : ℝ) 1) := by
    intro r hr
    dsimp only
    rw [uIcc_of_le zero_le_one] at hr
    rcases hr with ⟨hr0, hr1⟩
    have hsq : r ^ 2 ≤ 1 := by nlinarith
    have hmax : radialPoly9 r = (1 - r ^ 2) ^ 9 := max_eq_left (pow_nonneg (by linarith) 9)
    have hbinom : (1 - r ^ 2) ^ 9 = ∑ k ∈ Finset.range 10, binom9Coeff k * r ^ (2 * k) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, binom9Coeff]; ring
    rw [hmax, hbinom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · rw [Real.zero_rpow hq.ne', Real.zero_rpow (by positivity : q + 2 * (k : ℝ) ≠ 0)]; ring
    · rw [← Real.rpow_natCast r (2 * k), Nat.cast_mul, Nat.cast_ofNat]
      calc r ^ q * (binom9Coeff k * r ^ (2 * (k : ℝ)))
          = binom9Coeff k * (r ^ q * r ^ (2 * (k : ℝ))) := by ring
        _ = binom9Coeff k * r ^ (q + 2 * (k : ℝ)) := by rw [← Real.rpow_add hr_pos]
  rw [intervalIntegral.integral_congr heq_on,
    intervalIntegral.integral_finsetSum fun k _ ↦
      (intervalIntegral.intervalIntegrable_rpow (Or.inl (by positivity))).const_mul (binom9Coeff k)]
  have hterm : ∀ k ∈ Finset.range 10,
      (∫ r in (0 : ℝ)..1, binom9Coeff k * r ^ (q + 2 * (k : ℝ))) =
        binom9Coeff k / (q + 2 * (k : ℝ) + 1) := by
    intro k _
    have hlt : -1 < q + 2 * (k : ℝ) := by
      have hnn : 0 < q + 2 * (k : ℝ) := by positivity
      linarith
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hlt), Real.one_rpow,
      Real.zero_rpow (by positivity : q + 2 * (k : ℝ) + 1 ≠ 0), sub_zero, mul_one_div]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, binom9Coeff, radialPoly9IntegralVal]
  norm_num; ring

private lemma integral_Ioi_pow_mul_rpow_radialPoly9 (K : ℕ) (α : ℝ) (hq : 0 < (K : ℝ) + α) :
    (∫ r in Ioi (0 : ℝ), r ^ K * (r ^ α * radialPoly9 r)) =
      radialPoly9IntegralVal ((K : ℝ) + α) := by
  have hcongr : EqOn (fun r : ℝ ↦ r ^ K * (r ^ α * radialPoly9 r))
      (fun r : ℝ ↦ r ^ ((K : ℝ) + α) * radialPoly9 r) (Ioi 0) := by
    intro r hr
    dsimp only
    rw [← mul_assoc, ← Real.rpow_natCast r K, ← Real.rpow_add hr]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_Ioi_rpow_mul_radialPoly9 hq]

private lemma integrable_continuous_mul_radialPoly9_kernel
    (Q : EuclideanSpace ℝ (Fin 3) → ℝ) (hQ : Continuous Q) (s : WeaklySingularKernel 3) :
    Integrable (fun x ↦ Q x * radialPoly9 ‖x‖ * s x) volume := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ Q x * radialPoly9 ‖x‖
  have hg_cont : Continuous g :=
    hQ.mul (((continuous_const.sub (continuous_norm.pow 2)).pow 9).max continuous_const)
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    have hsq : 1 < ‖x‖ ^ 2 := one_lt_pow₀ (not_le.1 hgt) (by decide)
    have hpow : (1 - ‖x‖ ^ 2) ^ 9 ≤ 0 := Odd.pow_nonpos (by decide) (by linarith)
    exact hx (by simp [g, radialPoly9, max_eq_right hpow])
  simpa [g, monomial_zero] using
    integrable_mul_kernel_monomial_compact (N := 0) (contDiff_zero.2 hg_cont) hg_supp s 0

private lemma integral_eq_zero_of_flipCoord_neg (j : Fin 3)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ∀ x, f (flipCoord j x) = -f x) :
    ∫ x, f x = 0 := by
  have hcomp : (∫ x, f (flipCoord j x)) = ∫ x, f x := by
    simpa using MeasureTheory.integral_comp (flipCoordLIE j) f
  have hneg : (∫ x, f (flipCoord j x)) = -∫ x, f x := by simp_rw [hf]; exact integral_neg f
  linarith

private lemma integral_even_monomial_radialPoly9_kernelS1 (a b c : ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin 3),
        (x 0 ^ (2 * a) * x 1 ^ (2 * b) * x 2 ^ (2 * c)) * radialPoly9 ‖x‖ * kernelS1 x) =
      (2 * gammaHalfCoeff (a + 1) * gammaHalfCoeff b * gammaHalfCoeff c /
        gammaHalfCoeff (a + b + c + 2)) *
        radialPoly9IntegralVal (2 * (a : ℝ) + 2 * (b : ℝ) + 2 * (c : ℝ) + 1 / 2) * Real.pi := by
  let φ₁ : ℝ → ℝ := fun r ↦ r ^ (-7 / 2 : ℝ) * radialPoly9 r
  have hc (i : Fin 3) : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x i :=
    PiLp.continuous_apply 2 _ i
  have hint0 := integrable_continuous_mul_radialPoly9_kernel
    (fun x ↦ x 0 ^ (2 * a) * x 1 ^ (2 * b) * x 2 ^ (2 * c))
    ((((hc 0).pow (2 * a)).mul ((hc 1).pow (2 * b))).mul ((hc 2).pow (2 * c))) kernelS1
  have hae :
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
          (x 0 ^ (2 * a) * x 1 ^ (2 * b) * x 2 ^ (2 * c)) * radialPoly9 ‖x‖ * kernelS1 x) =ᵐ[volume]
        fun x ↦ monomial (fun i ↦ 2 * (![a + 1, b, c] i)) x * φ₁ ‖x‖ := by
    filter_upwards [ae_ne_zero_3d] with x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
    simp only [kernelS1_apply, monomial_def, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, φ₁]
    rw [div_eq_mul_inv, ← Real.rpow_neg hnx.le, show -(7 / 2 : ℝ) = (-7 / 2 : ℝ) by norm_num,
      show 2 * (a + 1) = 2 * a + 2 by ring, pow_add]
    ring
  rw [integral_congr_ae hae,
    integral_monomial_mul_radial_eq (fun i ↦ 2 * (![a + 1, b, c] i)) φ₁ (hint0.congr hae),
    integral_toSphere_even_monomial_eq_pi (a + 1) b c]
  have hsum : (((∑ i : Fin 3, 2 * (![a + 1, b, c] i)) + 2 : ℕ) : ℝ) + (-7 / 2 : ℝ) =
      2 * (a : ℝ) + 2 * (b : ℝ) + 2 * (c : ℝ) + 1 / 2 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    push_cast; ring
  have hrad := integral_Ioi_pow_mul_rpow_radialPoly9 ((∑ i : Fin 3, 2 * (![a + 1, b, c] i)) + 2)
    (-7 / 2) (by rw [hsum]; positivity)
  change _ * (∫ r in Ioi (0 : ℝ), r ^ ((∑ i : Fin 3, 2 * (![a + 1, b, c] i)) + 2) *
    (r ^ (-7 / 2 : ℝ) * radialPoly9 r)) = _
  rw [hrad, hsum, show a + 1 + b + c + 1 = a + b + c + 2 by omega]; ring

private lemma integral_odd0_monomial_radialPoly9_kernelS2 (b c : ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin 3),
        (x 0 * x 1 ^ (2 * b) * x 2 ^ (2 * c)) * radialPoly9 ‖x‖ * kernelS2 x) =
      (2 * gammaHalfCoeff 1 * gammaHalfCoeff b * gammaHalfCoeff c /
        gammaHalfCoeff (b + c + 2)) *
        radialPoly9IntegralVal (2 * (b : ℝ) + 2 * (c : ℝ) + 2) * Real.pi := by
  let φ₂ : ℝ → ℝ := fun r ↦ r ^ (-2 : ℝ) * radialPoly9 r
  have hc (i : Fin 3) : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x i :=
    PiLp.continuous_apply 2 _ i
  have hint0 := integrable_continuous_mul_radialPoly9_kernel
    (fun x ↦ x 0 * x 1 ^ (2 * b) * x 2 ^ (2 * c))
    (((hc 0).mul ((hc 1).pow (2 * b))).mul ((hc 2).pow (2 * c))) kernelS2
  have hae :
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
          (x 0 * x 1 ^ (2 * b) * x 2 ^ (2 * c)) * radialPoly9 ‖x‖ * kernelS2 x) =ᵐ[volume]
        fun x ↦ monomial (fun i ↦ 2 * (![1, b, c] i)) x * φ₂ ‖x‖ := by
    filter_upwards [ae_ne_zero_3d] with x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
    simp only [kernelS2_apply, monomial_def, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, φ₂]
    rw [div_eq_mul_inv, ← Real.rpow_neg hnx.le]; ring
  rw [integral_congr_ae hae,
    integral_monomial_mul_radial_eq (fun i ↦ 2 * (![1, b, c] i)) φ₂ (hint0.congr hae),
    integral_toSphere_even_monomial_eq_pi 1 b c]
  have hsum : (((∑ i : Fin 3, 2 * (![1, b, c] i)) + 2 : ℕ) : ℝ) + (-2 : ℝ) =
      2 * (b : ℝ) + 2 * (c : ℝ) + 2 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    push_cast; ring
  have hrad := integral_Ioi_pow_mul_rpow_radialPoly9 ((∑ i : Fin 3, 2 * (![1, b, c] i)) + 2)
    (-2) (by rw [hsum]; positivity)
  change _ * (∫ r in Ioi (0 : ℝ), r ^ ((∑ i : Fin 3, 2 * (![1, b, c] i)) + 2) *
    (r ^ (-2 : ℝ) * radialPoly9 r)) = _
  rw [hrad, hsum, show 1 + b + c + 1 = b + c + 2 by omega]; ring

private lemma integral_add4 {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f₁ f₂ f₃ f₄ : E → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    (∫ x, f₁ x + f₂ x + f₃ x + f₄ x ∂μ) =
      (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) + ∫ x, f₄ x ∂μ := by
  have h12 : Integrable (fun x ↦ f₁ x + f₂ x) μ := h₁.add h₂
  have h123 : Integrable (fun x ↦ f₁ x + f₂ x + f₃ x) μ := h12.add h₃
  rw [integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

/-- Exact evaluation of the first three-dimensional benchmark integral
`J₁ = ∫ φ(x) s₁(x) dx = (148281598410752 / 943446919389975) π`. -/
theorem integral_benchmarkPhi_mul_kernelS1 :
    ∫ x, benchmarkPhi x * kernelS1 x = (148281598410752 / 943446919389975 : ℝ) * Real.pi := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  have hc2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 := PiLp.continuous_apply 2 _ 2
  let P_even : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ (1 + x 0 ^ 2) * (1 + x 1 ^ 2) * (1 + x 2 ^ 2)
  let P_odd0 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ x 0 * (1 + x 1 + x 1 ^ 2) * (1 + x 2 + x 2 ^ 2)
  let P_odd1 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ x 1 * (1 + x 0 ^ 2) * (1 + x 2 + x 2 ^ 2)
  let P_odd2 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ x 2 * (1 + x 0 ^ 2) * (1 + x 1 ^ 2)
  have hP_even : Continuous P_even := by dsimp [P_even]; fun_prop
  have hP_odd0 : Continuous P_odd0 := by dsimp [P_odd0]; fun_prop
  have hP_odd1 : Continuous P_odd1 := by dsimp [P_odd1]; fun_prop
  have hP_odd2 : Continuous P_odd2 := by dsimp [P_odd2]; fun_prop
  have hi_e := integrable_continuous_mul_radialPoly9_kernel P_even hP_even kernelS1
  have hi_0 := integrable_continuous_mul_radialPoly9_kernel P_odd0 hP_odd0 kernelS1
  have hi_1 := integrable_continuous_mul_radialPoly9_kernel P_odd1 hP_odd1 kernelS1
  have hi_2 := integrable_continuous_mul_radialPoly9_kernel P_odd2 hP_odd2 kernelS1
  have hsplit : (fun x : EuclideanSpace ℝ (Fin 3) ↦ benchmarkPhi x * kernelS1 x) =
      fun x ↦ (P_even x * radialPoly9 ‖x‖ * kernelS1 x) +
        (P_odd0 x * radialPoly9 ‖x‖ * kernelS1 x) +
        (P_odd1 x * radialPoly9 ‖x‖ * kernelS1 x) +
        (P_odd2 x * radialPoly9 ‖x‖ * kernelS1 x) := by
    ext x; simp only [benchmarkPhi_apply, radialPoly9, P_even, P_odd0, P_odd1, P_odd2]; ring
  rw [hsplit, integral_add4 hi_e hi_0 hi_1 hi_2]
  have hz0 : (∫ x, P_odd0 x * radialPoly9 ‖x‖ * kernelS1 x) = 0 :=
    integral_eq_zero_of_flipCoord_neg 0 fun x ↦ by
      simp only [P_odd0, norm_flipCoord, kernelS1_apply, flipCoord_apply_same,
        flipCoord_apply_ne 0 x (by decide : (1 : Fin 3) ≠ 0),
        flipCoord_apply_ne 0 x (by decide : (2 : Fin 3) ≠ 0)]; ring
  have hz1 : (∫ x, P_odd1 x * radialPoly9 ‖x‖ * kernelS1 x) = 0 :=
    integral_eq_zero_of_flipCoord_neg 1 fun x ↦ by
      simp only [P_odd1, norm_flipCoord, kernelS1_apply, flipCoord_apply_same,
        flipCoord_apply_ne 1 x (by decide : (0 : Fin 3) ≠ 1),
        flipCoord_apply_ne 1 x (by decide : (2 : Fin 3) ≠ 1)]; ring
  have hz2 : (∫ x, P_odd2 x * radialPoly9 ‖x‖ * kernelS1 x) = 0 :=
    integral_eq_zero_of_flipCoord_neg 2 fun x ↦ by
      simp only [P_odd2, norm_flipCoord, kernelS1_apply, flipCoord_apply_same,
        flipCoord_apply_ne 2 x (by decide : (0 : Fin 3) ≠ 2),
        flipCoord_apply_ne 2 x (by decide : (1 : Fin 3) ≠ 2)]; ring
  rw [hz0, hz1, hz2, add_zero, add_zero, add_zero]
  let T (a b c : ℕ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ (x 0 ^ (2 * a) * x 1 ^ (2 * b) * x 2 ^ (2 * c)) * radialPoly9 ‖x‖ * kernelS1 x
  have hTi (a b c : ℕ) : Integrable (T a b c) volume :=
    integrable_continuous_mul_radialPoly9_kernel
      (fun x ↦ x 0 ^ (2 * a) * x 1 ^ (2 * b) * x 2 ^ (2 * c))
      ((((hc0.pow (2 * a)).mul (hc1.pow (2 * b))).mul (hc2.pow (2 * c)))) kernelS1
  have hA : Integrable (fun x ↦ T 0 0 0 x + T 1 0 0 x + T 0 1 0 x + T 0 0 1 x) volume := by
    have h12 : Integrable (fun x ↦ T 0 0 0 x + T 1 0 0 x) volume := (hTi 0 0 0).add (hTi 1 0 0)
    have h123 : Integrable (fun x ↦ T 0 0 0 x + T 1 0 0 x + T 0 1 0 x) volume :=
      h12.add (hTi 0 1 0)
    exact h123.add (hTi 0 0 1)
  have hB : Integrable (fun x ↦ T 1 1 0 x + T 1 0 1 x + T 0 1 1 x + T 1 1 1 x) volume := by
    have h12 : Integrable (fun x ↦ T 1 1 0 x + T 1 0 1 x) volume := (hTi 1 1 0).add (hTi 1 0 1)
    have h123 : Integrable (fun x ↦ T 1 1 0 x + T 1 0 1 x + T 0 1 1 x) volume :=
      h12.add (hTi 0 1 1)
    exact h123.add (hTi 1 1 1)
  have hexpand : (fun x ↦ P_even x * radialPoly9 ‖x‖ * kernelS1 x) =
      fun x ↦ (T 0 0 0 x + T 1 0 0 x + T 0 1 0 x + T 0 0 1 x) +
        (T 1 1 0 x + T 1 0 1 x + T 0 1 1 x + T 1 1 1 x) := by
    ext x; simp only [P_even, T]; ring
  rw [hexpand, integral_add hA hB,
    integral_add4 (hTi 0 0 0) (hTi 1 0 0) (hTi 0 1 0) (hTi 0 0 1),
    integral_add4 (hTi 1 1 0) (hTi 1 0 1) (hTi 0 1 1) (hTi 1 1 1)]
  simp only [T, integral_even_monomial_radialPoly9_kernelS1]
  dsimp only [gammaHalfCoeff, radialPoly9IntegralVal]
  norm_num; ring

/-- Punctured-space (`ℝ³ \ {0}`) form of the first three-dimensional benchmark integral `J₁`. -/
theorem setIntegral_compl_zero_benchmarkPhi_mul_kernelS1 :
    (∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), benchmarkPhi x * kernelS1 x) =
      (148281598410752 / 943446919389975 : ℝ) * Real.pi := by
  rw [setIntegral_compl_zero_mul_kernel, integral_benchmarkPhi_mul_kernelS1]

/-- Exact evaluation of the second three-dimensional benchmark integral
`J₂ = ∫ φ(x) s₂(x) dx = (85458944 / 4504759875) π`. -/
theorem integral_benchmarkPhi_mul_kernelS2 :
    ∫ x, benchmarkPhi x * kernelS2 x = (85458944 / 4504759875 : ℝ) * Real.pi := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  have hc2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 := PiLp.continuous_apply 2 _ 2
  let Q_main : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ x 0 * (1 + x 1 ^ 2) * (1 + x 2 ^ 2)
  let Q_even0 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ (1 + x 0 ^ 2) * (1 + x 1 + x 1 ^ 2) * (1 + x 2 + x 2 ^ 2)
  let Q_odd1 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ x 1 * x 0 * (1 + x 2 + x 2 ^ 2)
  let Q_odd2 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ x 2 * x 0 * (1 + x 1 ^ 2)
  have hQ_main : Continuous Q_main := by dsimp [Q_main]; fun_prop
  have hQ_even0 : Continuous Q_even0 := by dsimp [Q_even0]; fun_prop
  have hQ_odd1 : Continuous Q_odd1 := by dsimp [Q_odd1]; fun_prop
  have hQ_odd2 : Continuous Q_odd2 := by dsimp [Q_odd2]; fun_prop
  have hi_m := integrable_continuous_mul_radialPoly9_kernel Q_main hQ_main kernelS2
  have hi_0 := integrable_continuous_mul_radialPoly9_kernel Q_even0 hQ_even0 kernelS2
  have hi_1 := integrable_continuous_mul_radialPoly9_kernel Q_odd1 hQ_odd1 kernelS2
  have hi_2 := integrable_continuous_mul_radialPoly9_kernel Q_odd2 hQ_odd2 kernelS2
  have hsplit : (fun x : EuclideanSpace ℝ (Fin 3) ↦ benchmarkPhi x * kernelS2 x) =
      fun x ↦ (Q_main x * radialPoly9 ‖x‖ * kernelS2 x) +
        (Q_even0 x * radialPoly9 ‖x‖ * kernelS2 x) +
        (Q_odd1 x * radialPoly9 ‖x‖ * kernelS2 x) +
        (Q_odd2 x * radialPoly9 ‖x‖ * kernelS2 x) := by
    ext x; simp only [benchmarkPhi_apply, radialPoly9, Q_main, Q_even0, Q_odd1, Q_odd2]; ring
  rw [hsplit, integral_add4 hi_m hi_0 hi_1 hi_2]
  have hz0 : (∫ x, Q_even0 x * radialPoly9 ‖x‖ * kernelS2 x) = 0 :=
    integral_eq_zero_of_flipCoord_neg 0 fun x ↦ by
      simp only [Q_even0, norm_flipCoord, kernelS2_apply, flipCoord_apply_same,
        flipCoord_apply_ne 0 x (by decide : (1 : Fin 3) ≠ 0),
        flipCoord_apply_ne 0 x (by decide : (2 : Fin 3) ≠ 0), neg_div]; ring
  have hz1 : (∫ x, Q_odd1 x * radialPoly9 ‖x‖ * kernelS2 x) = 0 :=
    integral_eq_zero_of_flipCoord_neg 1 fun x ↦ by
      simp only [Q_odd1, norm_flipCoord, kernelS2_apply, flipCoord_apply_same,
        flipCoord_apply_ne 1 x (by decide : (0 : Fin 3) ≠ 1),
        flipCoord_apply_ne 1 x (by decide : (2 : Fin 3) ≠ 1)]; ring
  have hz2 : (∫ x, Q_odd2 x * radialPoly9 ‖x‖ * kernelS2 x) = 0 :=
    integral_eq_zero_of_flipCoord_neg 2 fun x ↦ by
      simp only [Q_odd2, norm_flipCoord, kernelS2_apply, flipCoord_apply_same,
        flipCoord_apply_ne 2 x (by decide : (0 : Fin 3) ≠ 2),
        flipCoord_apply_ne 2 x (by decide : (1 : Fin 3) ≠ 2)]; ring
  rw [hz0, hz1, hz2, add_zero, add_zero, add_zero]
  let U (b c : ℕ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ (x 0 * x 1 ^ (2 * b) * x 2 ^ (2 * c)) * radialPoly9 ‖x‖ * kernelS2 x
  have hUi (b c : ℕ) : Integrable (U b c) volume :=
    integrable_continuous_mul_radialPoly9_kernel
      (fun x ↦ x 0 * x 1 ^ (2 * b) * x 2 ^ (2 * c))
      ((hc0.mul (hc1.pow (2 * b))).mul (hc2.pow (2 * c))) kernelS2
  have hexpand : (fun x ↦ Q_main x * radialPoly9 ‖x‖ * kernelS2 x) =
      fun x ↦ U 0 0 x + U 1 0 x + U 0 1 x + U 1 1 x := by
    ext x; simp only [Q_main, U]; ring
  rw [hexpand, integral_add4 (hUi 0 0) (hUi 1 0) (hUi 0 1) (hUi 1 1)]
  simp only [U, integral_odd0_monomial_radialPoly9_kernelS2]
  dsimp only [gammaHalfCoeff, radialPoly9IntegralVal]
  norm_num; ring

/-- Punctured-space (`ℝ³ \ {0}`) form of the second three-dimensional benchmark integral `J₂`. -/
theorem setIntegral_compl_zero_benchmarkPhi_mul_kernelS2 :
    (∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), benchmarkPhi x * kernelS2 x) =
      (85458944 / 4504759875 : ℝ) * Real.pi := by
  rw [setIntegral_compl_zero_mul_kernel, integral_benchmarkPhi_mul_kernelS2]

end BenchmarkPhiIntegrals

end Papers.arxiv_2208_09753

end
