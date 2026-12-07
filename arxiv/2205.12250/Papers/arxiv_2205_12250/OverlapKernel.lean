module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilin Abrahamsen, Lin Lin, "Efficient
   anti-symmetrization of a neural network layer by taming the sign problem", arXiv:2205.12250
   (v1), https://arxiv.org/abs/2205.12250. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2205_12250.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import PaperLib.Analysis.Matrix.HadamardProduct
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Weighted `L²`, Slater Determinants, and Overlap Kernels

Formalizes the weighted $L^2$ Hilbert space structure, square-root density wavefunctions, Slater
determinant overlap identities, positive semidefiniteness and boundedness of the overlap kernel,
and low-degree polynomial annihilation under antisymmetrization in Lean with standard axioms.

## Main declarations

* Weighted $L^2$: `memLp_permAct`, `memLp_two_antisym`, `rhoInner_toLp`, `norm_sq_toLp`,
  `norm_rhoInner_le`, `rhoInner_sq_le`, `rhoNormSq_add`, `rhoNormSq_sub`,
  `rhoNormSq_add_le_two_mul`, `sqrt_rhoNormSq_add_le`, `four_mul_rhoInner_eq_polarization`,
  `rhoInner_antisym_antisym_left`, `rhoInner_antisym_eq_sum`,
  `memLp_singleNeuron_of_polyGrowth`, `memLp_singleNeuron_of_hasFourierInversion_gaussEnv`.
* Weighted wave functions: `sqrtWeight`, `gaussSqrtWeight`, `antisym_sqrtWeight_mul`,
  `integral_norm_sq_sqrtWeight_smul`, `integral_norm_sq_gaussSqrtWeight_antisym`.
* Slater determinants & overlap kernels: `antisym_prod`, `rhoInner_antisym_prod`,
  `rhoNormSq_antisym_prod_eq_one_of_orthonormal`, `expNeuron`, `rhoInner_antisym_expNeuron`,
  `posSemidef_overlapMatrix`, `norm_overlapKernel_sq_le`, `norm_overlapKernel_le_one`,
  `continuous_overlapKernel_smul`.
* Polynomial annihilation: `antisym_mvPolynomial_eq_zero`,
  `antisym_singleNeuron_polynomial_eq_zero`.

## Source correspondence

Sections 2, 5 (`lem:polynomial`, `\eqref{slater}`, `\eqref{AeAe}`, `\eqref{defB}`), and 6 of
`arXiv:2205.12250v2`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_12250

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix NNReal ENNReal Topology

/-! ### 1. Weighted `L²` Hilbert Space Helpers and Moment Bounds -/
section WeightedL2

variable {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))

private lemma inv_sqrt_factorial_mul_factorial (m : ℕ) :
    ((Real.sqrt (Nat.factorial m : ℝ))⁻¹ : ℂ) * ((Nat.factorial m : ℕ) : ℂ) =
      (Real.sqrt (Nat.factorial m : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < Nat.factorial m := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 1
  calc (Real.sqrt (Nat.factorial m : ℝ))⁻¹ * (Nat.factorial m : ℝ)
      = (Real.sqrt (Nat.factorial m : ℝ))⁻¹ *
          (Real.sqrt (Nat.factorial m : ℝ) * Real.sqrt (Nat.factorial m : ℝ)) := by
        rw [Real.mul_self_sqrt hpos.le]
    _ = Real.sqrt (Nat.factorial m : ℝ) := by
        rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_mul]

/-- Permuting particle coordinates preserves `L^2(ρ_n)` membership. -/
theorem memLp_permAct {f : Config n d → ℂ} (π : Equiv.Perm (Fin n)) [SigmaFinite ρ]
    (hf : MemLp f 2 (prodMeasure ρ)) : MemLp (permAct π f) 2 (prodMeasure ρ) :=
  hf.comp_measurePreserving (measurePreserving_permAct_prodMeasure ρ π)

/-- Antisymmetrization preserves `L^2(ρ_n)` membership. -/
theorem memLp_two_antisym {f : Config n d → ℂ} [SigmaFinite ρ]
    (hf : MemLp f 2 (prodMeasure ρ)) : MemLp (antisym f) 2 (prodMeasure ρ) := by
  rw [show antisym f = fun x ↦ ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ) *
    ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℂ) * permAct π f x from
      funext (antisym_def f)]
  exact (memLp_finsetSum Finset.univ fun π _ ↦ (memLp_permAct ρ π hf).const_mul _).const_mul _

/-- Product of conjugate and another `L^2(ρ_n)` function is integrable. -/
theorem integrable_conj_mul_of_memLp {f g : Config n d → ℂ}
    (hf : MemLp f 2 (prodMeasure ρ)) (hg : MemLp g 2 (prodMeasure ρ)) :
    Integrable (fun x ↦ starRingEnd ℂ (f x) * g x) (prodMeasure ρ) := hf.star.integrable_mul hg

/-- Squared norm of an `L^2(ρ_n)` function is integrable. -/
theorem integrable_norm_sq_of_memLp {f : Config n d → ℂ} (hf : MemLp f 2 (prodMeasure ρ)) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) (prodMeasure ρ) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

/-- Identification of the `L^2(ρ_n)` Hilbert space inner product with `rhoInner`. -/
theorem rhoInner_toLp {f g : Config n d → ℂ}
    (hf : MemLp f 2 (prodMeasure ρ)) (hg : MemLp g 2 (prodMeasure ρ)) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = rhoInner ρ f g := by
  rw [L2.inner_def, rhoInner_def]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx; simp [hfx, hgx, mul_comm]

/-- Identification of the squared `L^2(ρ_n)` norm with `rhoNormSq`. -/
theorem norm_sq_toLp {f : Config n d → ℂ} (hf : MemLp f 2 (prodMeasure ρ)) :
    ‖hf.toLp f‖ ^ 2 = rhoNormSq ρ f := by rw [MemLp.norm_toLp_sq hf, rhoNormSq_def]

/-- Cauchy–Schwarz inequality for `rhoInner` and `rhoNormSq`. -/
theorem norm_rhoInner_le {f g : Config n d → ℂ}
    (hf : MemLp f 2 (prodMeasure ρ)) (hg : MemLp g 2 (prodMeasure ρ)) :
    ‖rhoInner ρ f g‖ ≤ Real.sqrt (rhoNormSq ρ f) * Real.sqrt (rhoNormSq ρ g) := by
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)
  rwa [rhoInner_toLp ρ hf hg, ← Real.sqrt_sq (norm_nonneg (hf.toLp f)),
    ← Real.sqrt_sq (norm_nonneg (hg.toLp g)), norm_sq_toLp ρ hf, norm_sq_toLp ρ hg] at hcs

/-- Squared Cauchy–Schwarz inequality for `rhoInner`. -/
theorem rhoInner_sq_le {f g : Config n d → ℂ}
    (hf : MemLp f 2 (prodMeasure ρ)) (hg : MemLp g 2 (prodMeasure ρ)) :
    ‖rhoInner ρ f g‖ ^ 2 ≤ rhoNormSq ρ f * rhoNormSq ρ g := by
  simpa [mul_pow, Real.sq_sqrt (rhoNormSq_nonneg ρ f), Real.sq_sqrt (rhoNormSq_nonneg ρ g)] using
    pow_le_pow_left₀ (norm_nonneg _) (norm_rhoInner_le ρ hf hg) 2

/-- Expansion of `rhoNormSq` on sums in `L^2(ρ_n)`. -/
theorem rhoNormSq_add {f g : Config n d → ℂ}
    (hf : MemLp f 2 (prodMeasure ρ)) (hg : MemLp g 2 (prodMeasure ρ)) :
    rhoNormSq ρ (fun x ↦ f x + g x) = rhoNormSq ρ f + 2 * (rhoInner ρ f g).re + rhoNormSq ρ g := by
  have h := rhoInner_add_left_of_memLp ρ hf hg (hf.add hg)
  change rhoInner ρ (fun x ↦ f x + g x) (fun x ↦ f x + g x) =
    rhoInner ρ f (fun x ↦ f x + g x) + rhoInner ρ g (fun x ↦ f x + g x) at h
  rw [rhoInner_add_right_of_memLp ρ hf hf hg, rhoInner_add_right_of_memLp ρ hg hf hg] at h
  have hre := congrArg Complex.re h
  simp only [rhoInner_self_eq_ofReal_rhoNormSq, Complex.add_re, Complex.ofReal_re] at hre
  rw [show (rhoInner ρ g f).re = (rhoInner ρ f g).re by
    rw [← rhoInner_conj_symm ρ f g, Complex.conj_re]] at hre; linarith

/-- Expansion of `rhoNormSq` on differences in `L^2(ρ_n)`. -/
theorem rhoNormSq_sub {f g : Config n d → ℂ}
    (hf : MemLp f 2 (prodMeasure ρ)) (hg : MemLp g 2 (prodMeasure ρ)) :
    rhoNormSq ρ (fun x ↦ f x - g x) = rhoNormSq ρ f - 2 * (rhoInner ρ f g).re + rhoNormSq ρ g := by
  have h := rhoNormSq_add ρ hf hg.neg
  have hneg : rhoInner ρ f (-g) = -rhoInner ρ f g := by
    rw [show (-g : Config n d → ℂ) = fun x ↦ (-1 : ℂ) * g x from by ext x; simp,
      rhoInner_smul_right]; simp
  rw [show (fun x ↦ f x + (-g) x) = fun x ↦ f x - g x from by ext x; simp [sub_eq_add_neg],
    show rhoNormSq ρ (-g) = rhoNormSq ρ g from by simp [rhoNormSq_def], hneg, Complex.neg_re] at h
  linarith

/-- Quadratic triangle inequality `‖f + g‖_ρ^2 ≤ 2‖f‖_ρ^2 + 2‖g‖_ρ^2`. -/
theorem rhoNormSq_add_le_two_mul {f g : Config n d → ℂ}
    (hf : MemLp f 2 (prodMeasure ρ)) (hg : MemLp g 2 (prodMeasure ρ)) :
    rhoNormSq ρ (fun x ↦ f x + g x) ≤ 2 * rhoNormSq ρ f + 2 * rhoNormSq ρ g := by
  rw [rhoNormSq_add ρ hf hg]
  have hre := (Complex.re_le_norm (rhoInner ρ f g)).trans (norm_rhoInner_le ρ hf hg)
  have hsq := two_mul_le_add_sq (Real.sqrt (rhoNormSq ρ f)) (Real.sqrt (rhoNormSq ρ g))
  rw [Real.sq_sqrt (rhoNormSq_nonneg ρ f), Real.sq_sqrt (rhoNormSq_nonneg ρ g)] at hsq; linarith

/-- Triangle inequality for the `L^2(ρ_n)` norm `√(rhoNormSq)`. -/
theorem sqrt_rhoNormSq_add_le {f g : Config n d → ℂ}
    (hf : MemLp f 2 (prodMeasure ρ)) (hg : MemLp g 2 (prodMeasure ρ)) :
    Real.sqrt (rhoNormSq ρ (fun x ↦ f x + g x)) ≤
      Real.sqrt (rhoNormSq ρ f) + Real.sqrt (rhoNormSq ρ g) := by
  have h : ‖(hf.add hg).toLp (f + g)‖ ≤ ‖hf.toLp f‖ + ‖hg.toLp g‖ := by
    rw [MemLp.toLp_add hf hg]; exact norm_add_le _ _
  have h0 : ‖(hf.add hg).toLp (f + g)‖ = Real.sqrt (rhoNormSq ρ (fun x ↦ f x + g x)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toLp ρ (hf.add hg)]; rfl
  rwa [h0, ← Real.sqrt_sq (norm_nonneg (hf.toLp f)), ← Real.sqrt_sq (norm_nonneg (hg.toLp g)),
    norm_sq_toLp ρ hf, norm_sq_toLp ρ hg] at h

/-- Complex polarization identity for `rhoInner`. -/
theorem four_mul_rhoInner_eq_polarization {f g : Config n d → ℂ}
    (hf : MemLp f 2 (prodMeasure ρ)) (hg : MemLp g 2 (prodMeasure ρ)) :
    4 * rhoInner ρ f g = ((rhoNormSq ρ (fun x ↦ f x + g x) : ℝ) : ℂ) -
        ((rhoNormSq ρ (fun x ↦ f x - g x) : ℝ) : ℂ) -
        Complex.I * ((rhoNormSq ρ (fun x ↦ f x + Complex.I * g x) : ℝ) : ℂ) +
        Complex.I * ((rhoNormSq ρ (fun x ↦ f x - Complex.I * g x) : ℝ) : ℂ) := by
  have hIg : MemLp (fun x ↦ Complex.I * g x) 2 (prodMeasure ρ) := hg.const_mul Complex.I
  have h1 := rhoNormSq_add ρ hf hg; have h2 := rhoNormSq_sub ρ hf hg
  have h3 := rhoNormSq_add ρ hf hIg; have h4 := rhoNormSq_sub ρ hf hIg
  have hIre : (rhoInner ρ f (fun x ↦ Complex.I * g x)).re = -(rhoInner ρ f g).im := by
    rw [rhoInner_smul_right ρ Complex.I f g]; simp [Complex.mul_re]
  rw [hIre] at h3 h4; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> linarith

/-- Pulling `antisym` off the left argument against an already antisymmetric right argument. -/
theorem rhoInner_antisym_left_of_isAntisymmetric [SigmaFinite ρ]
    {f g : Config n d → ℂ} (hf : MemLp f 2 (prodMeasure ρ)) (hg : MemLp g 2 (prodMeasure ρ))
    (hanti : IsAntisymmetric g) :
    rhoInner ρ (antisym f) g = ((Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ) * rhoInner ρ f g := by
  have hint_perm : ∀ π : Equiv.Perm (Fin n),
      Integrable (fun x ↦ starRingEnd ℂ (permAct π f x) * g x) (prodMeasure ρ) :=
    fun π ↦ integrable_conj_mul_of_memLp ρ (memLp_permAct ρ π hf) hg
  have hsum : rhoInner ρ (antisym f) g = ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ) *
      ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℂ) * rhoInner ρ (permAct π f) g := by
    rw [rhoInner_def, show (fun x ↦ starRingEnd ℂ (antisym f x) * g x) = fun x ↦
        ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ) * ∑ π : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign π : ℤ) : ℂ) * (starRingEnd ℂ (permAct π f x) * g x) from
        funext fun x ↦ by
          simp only [antisym_def, map_mul, map_inv₀, Complex.conj_ofReal, map_sum, map_intCast,
            Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun π _ ↦ by ring,
      integral_const_mul, integral_finsetSum _ fun π _ ↦ (hint_perm π).const_mul _]
    exact congrArg _ (Finset.sum_congr rfl fun π _ ↦ by rw [integral_const_mul, rhoInner_def])
  have hterm : ∀ π : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign π : ℤ) : ℂ) * rhoInner ρ (permAct π f) g = rhoInner ρ f g := fun π ↦ by
    have h1 : rhoInner ρ (permAct π f) g = rhoInner ρ (permAct π f) (permAct π (permAct π⁻¹ g)) :=
      by congr 1; ext x; rw [permAct_mul, mul_inv_cancel, permAct_one]
    have hanti_pi : permAct π⁻¹ g = fun x ↦ ((Equiv.Perm.sign π : ℤ) : ℂ) * g x := by
      ext x; rw [(isAntisymmetric_def g).mp hanti π⁻¹ x, Equiv.Perm.sign_inv]
    rw [h1, rhoInner_permAct, hanti_pi, rhoInner_smul_right, ← mul_assoc]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  rw [hsum]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_sqrt_factorial_mul_factorial]

/-- Pulling `antisym` off the right argument against an already antisymmetric left argument. -/
theorem rhoInner_antisym_right_of_isAntisymmetric [SigmaFinite ρ]
    {f g : Config n d → ℂ} (hf : MemLp f 2 (prodMeasure ρ)) (hg : MemLp g 2 (prodMeasure ρ))
    (hanti : IsAntisymmetric f) :
    rhoInner ρ f (antisym g) = ((Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ) * rhoInner ρ f g := by
  have h := congrArg (starRingEnd ℂ) (rhoInner_antisym_left_of_isAntisymmetric ρ hg hf hanti)
  rwa [rhoInner_conj_symm, map_mul, Complex.conj_ofReal, rhoInner_conj_symm] at h

/-- Self-adjointness step removing `antisym` from the left argument. -/
theorem rhoInner_antisym_antisym_left [SigmaFinite ρ] {f g : Config n d → ℂ}
    (hf : MemLp f 2 (prodMeasure ρ)) (hg : MemLp g 2 (prodMeasure ρ)) :
    rhoInner ρ (antisym f) (antisym g) =
      ((Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ) * rhoInner ρ f (antisym g) :=
  rhoInner_antisym_left_of_isAntisymmetric ρ hf (memLp_two_antisym ρ hg) (isAntisymmetric_antisym g)

/-- Self-adjointness step removing `antisym` from the right argument. -/
theorem rhoInner_antisym_antisym_right [SigmaFinite ρ] {f g : Config n d → ℂ}
    (hf : MemLp f 2 (prodMeasure ρ)) (hg : MemLp g 2 (prodMeasure ρ)) :
    rhoInner ρ (antisym f) (antisym g) =
      ((Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ) * rhoInner ρ (antisym f) g :=
  rhoInner_antisym_right_of_isAntisymmetric ρ (memLp_two_antisym ρ hf) hg
    (isAntisymmetric_antisym f)

/-- Permutation-sum expansion of `⟨𝒜 f | 𝒜 g⟩_ρ`. -/
theorem rhoInner_antisym_eq_sum [SigmaFinite ρ] {f g : Config n d → ℂ}
    (hf : MemLp f 2 (prodMeasure ρ)) (hg : MemLp g 2 (prodMeasure ρ)) :
    rhoInner ρ (antisym f) (antisym g) =
      ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℂ) * rhoInner ρ f (permAct π g) := by
  rw [rhoInner_antisym_antisym_left ρ hf hg, rhoInner_def]
  have hint : ∀ π : Equiv.Perm (Fin n),
      Integrable (fun x ↦ starRingEnd ℂ (f x) * permAct π g x) (prodMeasure ρ) :=
    fun π ↦ integrable_conj_mul_of_memLp ρ hf (memLp_permAct ρ π hg)
  rw [show (fun x ↦ starRingEnd ℂ (f x) * antisym g x) = fun x ↦
        ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ) * ∑ π : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign π : ℤ) : ℂ) * (starRingEnd ℂ (f x) * permAct π g x) from
      funext fun x ↦ by
        rw [antisym_def, mul_left_comm, Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun π _ ↦ by ring),
    integral_const_mul, integral_finsetSum _ fun π _ ↦ (hint π).const_mul _]
  have hsqrt : (Real.sqrt (Nat.factorial n : ℝ) : ℂ) *
      ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ) = 1 := by
    norm_cast
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
  rw [← mul_assoc, hsqrt, one_mul]
  exact Finset.sum_congr rfl fun π _ ↦ by rw [integral_const_mul, rhoInner_def]

/-- `L^m(ρ_n)` membership of affine maps `x ↦ configInner w x + b` from `m`-th moment bounds. -/
theorem memLp_configInner_add_of_integrable_norm_pow [IsProbabilityMeasure ρ]
    (w : Config n d) (b : ℝ) (m : ℕ)
    (hm : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ m) ρ) :
    MemLp (fun x : Config n d ↦ configInner w x + b) m (prodMeasure ρ) := by
  have hcont : Continuous (fun x : Config n d ↦ configInner w x + b) :=
    (continuous_configInner_right w).add continuous_const
  by_cases hm0 : m = 0
  · subst hm0; simpa only [Nat.cast_zero] using
      memLp_zero_iff_aestronglyMeasurable.mpr hcont.aestronglyMeasurable
  · have hm_mem : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) m ρ := by
      rw [← integrable_norm_rpow_iff (by fun_prop) (by positivity) (by simp)]
      simpa only [Real.norm_eq_abs, abs_norm, ENNReal.toReal_natCast, Real.rpow_natCast] using hm
    have hcoord : ∀ i : Fin n, MemLp (fun x : Config n d ↦ ‖x i‖) m (prodMeasure ρ) := fun i ↦
      hm_mem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ ρ) i)
    refine ((memLp_const |b|).add (memLp_finsetSum Finset.univ fun i _ ↦
      (hcoord i).const_mul (‖w i‖))).mono hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hinner : |configInner w x + b| ≤ |b| + ∑ i : Fin n, ‖w i‖ * ‖x i‖ := calc
      |configInner w x + b| ≤ |configInner w x| + |b| := abs_add_le _ _
      _ ≤ (∑ i : Fin n, |⟪w i, x i⟫_ℝ|) + |b| := by
          gcongr; rw [configInner_def]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ i : Fin n, ‖w i‖ * ‖x i‖) + |b| := by
          gcongr with i _; exact abs_real_inner_le_norm (w i) (x i)
      _ = |b| + ∑ i : Fin n, ‖w i‖ * ‖x i‖ := by ring
    simpa only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ |b| + ∑ i : Fin n, ‖w i‖ * ‖x i‖)] using hinner

/-- `L^2(ρ_n)` membership of `x ↦ P(|w · x + b|)` under finite `2 * P.natDegree` moments. -/
theorem memLp_polyEval_abs_configInner [IsProbabilityMeasure ρ]
    (w : Config n d) (b : ℝ) (P : Polynomial ℝ)
    (hmom : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (2 * P.natDegree)) ρ) :
    MemLp (fun x : Config n d ↦ P.eval |configInner w x + b|) 2 (prodMeasure ρ) := by
  have hbase := memLp_configInner_add_of_integrable_norm_pow ρ w b (2 * P.natDegree) hmom
  have hcont : Continuous (fun x : Config n d ↦ configInner w x + b) :=
    (continuous_configInner_right w).add continuous_const
  rw [show (fun x : Config n d ↦ P.eval |configInner w x + b|) = fun x ↦
    ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * |configInner w x + b| ^ k from
      funext fun _ ↦ Polynomial.eval_eq_sum_range _]
  refine memLp_finsetSum _ fun k hk ↦ ?_
  have hmk : MemLp (fun x : Config n d ↦ configInner w x + b) ((2 * k : ℕ) : ℝ≥0∞)
      (prodMeasure ρ) := hbase.mono_exponent
    (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  refine (?_ : MemLp (fun x : Config n d ↦ |configInner w x + b| ^ k) 2 (prodMeasure ρ)).const_mul _
  by_cases hk0 : k = 0
  · subst hk0; simpa using (memLp_const (1 : ℝ) : MemLp _ 2 (prodMeasure ρ))
  · exact (memLp_two_iff_integrable_sq (hcont.abs.pow k).aestronglyMeasurable).mpr
      ((hmk.integrable_norm_pow (by positivity : 2 * k ≠ 0)).congr (ae_of_all _ fun x ↦ by
        simp only [Real.norm_eq_abs, Pi.pow_apply, ← pow_mul, mul_comm k 2]))

/-- `L^2(ρ_n)` membership of a polynomially bounded single neuron under moment assumptions. -/
theorem memLp_singleNeuron_of_polyGrowth [IsProbabilityMeasure ρ] {τ : ℝ → ℂ} (hτ : Measurable τ)
    (P : Polynomial ℝ) (hP : ∀ y : ℝ, ‖τ y‖ ≤ P.eval |y|)
    (hmom : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (2 * P.natDegree)) ρ)
    (w : Config n d) (b : ℝ) : MemLp (singleNeuron τ w b) 2 (prodMeasure ρ) :=
  (memLp_polyEval_abs_configInner ρ w b P hmom).mono
    (hτ.comp ((measurable_configInner_right w).add_const b)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      simpa only [singleNeuron_apply, Real.norm_eq_abs,
        abs_of_nonneg (le_trans (norm_nonneg _) (hP (configInner w x + b)))] using
        hP (configInner w x + b))

/-- Finite moments of all orders `m` under the standard Gaussian envelope `gaussEnv d`. -/
theorem integrable_norm_pow_gaussEnv (d m : ℕ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ m) (gaussEnv d) := by
  rw [gaussEnv_def]
  exact (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin d))) m
    (by simp)).integrable_norm_pow'

/-- `L^2` membership of a polynomially bounded single neuron under `gaussEnv d`. -/
theorem memLp_singleNeuron_of_polyGrowth_gaussEnv {τ : ℝ → ℂ} (hτ : Measurable τ)
    (P : Polynomial ℝ) (hP : ∀ y : ℝ, ‖τ y‖ ≤ P.eval |y|) (w : Config n d) (b : ℝ) :
    MemLp (singleNeuron τ w b) 2 (prodMeasure (gaussEnv d)) :=
  memLp_singleNeuron_of_polyGrowth (gaussEnv d) hτ P hP
    (integrable_norm_pow_gaussEnv d (2 * P.natDegree)) w b

/-- Continuity and uniform bound for frequency-restricted Fourier synthesis integrals. -/
theorem continuous_and_bound_highPassOn {τhat : ℝ → ℂ} {S : Set ℝ}
    (hint : IntegrableOn τhat S) :
    Continuous (fun y : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ∫ θ in S, τhat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))) ∧
      ∀ y : ℝ, ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
          ∫ θ in S, τhat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))‖ ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * ∫ θ in S, ‖τhat θ‖ := by
  have hn : ∀ y θ : ℝ, ‖τhat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))‖ = ‖τhat θ‖ :=
    fun y θ ↦ by
      rw [norm_mul, show Complex.I * (θ : ℂ) * (y : ℂ) = ((θ * y : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨continuous_const.mul (continuous_of_dominated
    (fun _ ↦ hint.aestronglyMeasurable.mul (by fun_prop))
    (fun y ↦ ae_of_all _ fun θ ↦ (hn y θ).le) hint.norm (ae_of_all _ fun _ ↦ by fun_prop)),
    fun y ↦ ?_⟩
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun θ ↦ hn y θ))

private lemma polyGrowth_of_hasFourierInversion {τ τhat : ℝ → ℂ} {deg : ℕ}
    (hfi : HasFourierInversionDeg τ τhat deg) :
    ∃ Q : Polynomial ℝ, ∀ y : ℝ, ‖τ y‖ ≤ Q.eval |y| := by
  rcases (hasFourierInversionDeg_def τ τhat deg).mp hfi with
    ⟨_, _, hint, p, C, g, P, M, ε₀, _, hε₀, hM, hg, hbound⟩
  let ε : ℝ := min (ε₀ / 2) 1
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) zero_lt_one
  have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
  let B₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * ∫ θ in {θ : ℝ | ε < |θ|}, ‖τhat θ‖
  let Qp : Polynomial ℝ :=
    ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C ‖p.coeff k‖ * Polynomial.X ^ k
  refine ⟨Polynomial.C (B₀ + ‖C ε‖) + Qp + Polynomial.C (M * ε) * P, fun y ↦ ?_⟩
  have hsplit : τ y = (lowPass τ τhat ε y - p.eval (y : ℂ) - C ε) +
      p.eval (y : ℂ) + C ε + highPass τhat ε y := by rw [lowPass_def]; ring
  have hp_bound : ‖p.eval (y : ℂ)‖ ≤ Qp.eval |y| := by
    rw [Polynomial.eval_eq_sum_range]; refine (norm_sum_le _ _).trans_eq ?_
    simp [Qp, Polynomial.eval_finsetSum]
  have hrem := le_trans (hbound ε hε_pos hε_lt y)
    (mul_le_mul_of_nonneg_left (hg y).2 (mul_pos hM hε_pos).le)
  calc ‖τ y‖ ≤ ‖lowPass τ τhat ε y - p.eval (y : ℂ) - C ε + p.eval (y : ℂ) + C ε‖ +
        ‖highPass τhat ε y‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖lowPass τ τhat ε y - p.eval (y : ℂ) - C ε‖ + ‖p.eval (y : ℂ)‖ + ‖C ε‖ +
        ‖highPass τhat ε y‖ := by
      gcongr; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ M * ε * P.eval |y| + Qp.eval |y| + ‖C ε‖ + B₀ := by
      gcongr; simpa only [highPass_def] using (continuous_and_bound_highPassOn (hint ε hε_pos)).2 y
    _ = (Polynomial.C (B₀ + ‖C ε‖) + Qp + Polynomial.C (M * ε) * P).eval |y| := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring

/-- `L^2(ρ_n)` membership of a single neuron when `τ` satisfies `HasFourierInversion`. -/
theorem memLp_singleNeuron_of_hasFourierInversion [IsProbabilityMeasure ρ] {τ τhat : ℝ → ℂ}
    (hfi : HasFourierInversion τ τhat)
    (hmom : ∀ k : ℕ, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ k) ρ)
    (w : Config n d) (b : ℝ) : MemLp (singleNeuron τ w b) 2 (prodMeasure ρ) := by
  rcases (hasFourierInversion_iff_exists_deg τ τhat).mp hfi with ⟨deg, hdeg⟩
  obtain ⟨Q, hQ⟩ := polyGrowth_of_hasFourierInversion hdeg
  exact memLp_singleNeuron_of_polyGrowth ρ
    ((hasFourierInversionDeg_def τ τhat deg).mp hdeg).1 Q hQ (hmom (2 * Q.natDegree)) w b

/-- `L^2` membership under `gaussEnv d` when `τ` satisfies `HasFourierInversion`. -/
theorem memLp_singleNeuron_of_hasFourierInversion_gaussEnv {τ τhat : ℝ → ℂ}
    (hfi : HasFourierInversion τ τhat) (w : Config n d) (b : ℝ) :
    MemLp (singleNeuron τ w b) 2 (prodMeasure (gaussEnv d)) :=
  memLp_singleNeuron_of_hasFourierInversion (gaussEnv d) hfi (integrable_norm_pow_gaussEnv d) w b

end WeightedL2

/-! ### 2. Weighted Wave Function Representation (`\eqref{sqrtweight}`) -/
section SqrtWeight

/-- Product square-root weight `√(p_n(x)) = ∏_i √(p(x_i).toReal)` for a density `p`. -/
noncomputable def sqrtWeight {n d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (x : Config n d) : ℝ := ∏ i : Fin n, Real.sqrt (p (x i)).toReal

/-- Product square-root weight for the standard Gaussian envelope `gaussEnv d`. -/
noncomputable def gaussSqrtWeight {n d : ℕ} (x : Config n d) : ℝ :=
  Real.sqrt ((2 * Real.pi) ^ (-(n * d : ℝ) / 2) * Real.exp (-configNormSq x / 2))

theorem sqrtWeight_def {n d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x : Config n d) :
    sqrtWeight p x = ∏ i : Fin n, Real.sqrt (p (x i)).toReal := rfl

theorem gaussSqrtWeight_def {n d : ℕ} (x : Config n d) :
    gaussSqrtWeight x =
      Real.sqrt ((2 * Real.pi) ^ (-(n * d : ℝ) / 2) * Real.exp (-configNormSq x / 2)) := rfl

/-- Permutation invariance of the product square-root weight `sqrtWeight`. -/
theorem sqrtWeight_permAct {n d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (π : Equiv.Perm (Fin n)) (x : Config n d) :
    sqrtWeight p (fun i ↦ x (π i)) = sqrtWeight p x := by
  simpa only [sqrtWeight_def] using Equiv.prod_comp π (fun i ↦ Real.sqrt (p (x i)).toReal)

/-- Antisymmetrization commutes with multiplication by the symmetric weight `sqrtWeight p`. -/
theorem antisym_sqrtWeight_mul {n d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (f : Config n d → ℂ) (x : Config n d) :
    antisym (fun y ↦ (sqrtWeight p y : ℂ) * f y) x = (sqrtWeight p x : ℂ) * antisym f x := by
  rw [antisym_def, antisym_def]; simp only [permAct_def, sqrtWeight_permAct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun π _ ↦ by ring

private lemma real_sqrt_finset_prod {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) : Real.sqrt (∏ i ∈ s, g i) = ∏ i ∈ s, Real.sqrt (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
      rw [Finset.prod_insert his, Finset.prod_insert his,
        Real.sqrt_mul (hg i (Finset.mem_insert_self i s)),
        ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))]

/-- Isometric identification `‖√p_n · g‖_{L²(dx)}^2 = ‖g‖_{ρ_n}^2`. -/
theorem integral_norm_sq_sqrtWeight_smul {n d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (hp : AEMeasurable p volume) (hp_top : ∀ᵐ y ∂volume, p y ≠ ⊤)
    [SigmaFinite (volume.withDensity p)]
    {g : Config n d → ℂ} (hg : AEStronglyMeasurable g volume) :
    ∫ x : Config n d, ‖sqrtWeight p x • g x‖ ^ 2 = rhoNormSq (volume.withDensity p) g := by
  have hpi : prodMeasure (volume.withDensity p) =
      (volume : Measure (Config n d)).withDensity (fun x ↦ ∏ i : Fin n, p (x i)) := by
    rw [prodMeasure_def, TauCeti.pi_withDensity₀ _ (fun _ ↦ hp), volume_pi]
  have hqm : ∀ i : Fin n, QuasiMeasurePreserving (fun x : Config n d ↦ x i) volume volume :=
    fun i ↦ by rw [volume_pi]; exact Measure.quasiMeasurePreserving_eval (fun _ ↦ volume) i
  let w : Config n d → ℝ := fun x ↦ ∏ i : Fin n, (p (x i)).toReal
  have hw_meas : AEMeasurable w (volume : Measure (Config n d)) :=
    Finset.aemeasurable_fun_prod _ fun i _ ↦ hp.ennreal_toReal.comp_quasiMeasurePreserving (hqm i)
  have hw_ae : ∀ᵐ x ∂(volume : Measure (Config n d)), ENNReal.ofReal (w x) = ∏ i : Fin n, p (x i) :=
    by filter_upwards [Filter.eventually_all.mpr fun i ↦ QuasiMeasurePreserving.ae (hqm i) hp_top]
        with x hx
       simp only [w, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
       exact Finset.prod_congr rfl fun i _ ↦ ENNReal.ofReal_toReal (hx i)
  have hwd := withDensity_congr_ae (hw_ae.mono fun _ h ↦ h.symm)
  have hsqrt : ∀ x : Config n d, sqrtWeight p x = Real.sqrt (w x) := fun x ↦ by
    rw [sqrtWeight_def, ← real_sqrt_finset_prod _ _ (fun _ _ ↦ ENNReal.toReal_nonneg)]
  have hmeas_smul : AEStronglyMeasurable (fun x : Config n d ↦ Real.sqrt (w x) • g x) volume :=
    hw_meas.sqrt.aestronglyMeasurable.smul hg
  have hel2 := congrArg (fun r : ℝ≥0∞ ↦ r ^ (2 : ℝ))
    (TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity (volume : Measure (Config n d)) w hw_meas hg)
  have hac := withDensity_absolutelyContinuous (volume : Measure (Config n d))
    (fun x ↦ ENNReal.ofReal (w x))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas_smul,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hg.mono_ac hac)]
    at hel2
  simp only [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hel2
  rw [rhoNormSq_def, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((hmeas_smul.congr (ae_of_all _ fun x ↦ by rw [hsqrt])).norm.pow 2),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (by rw [hpi, hwd]; exact ((hg.mono_ac hac).norm).pow 2), hpi, hwd]
  congr 1
  calc ∫⁻ x : Config n d, ENNReal.ofReal (‖sqrtWeight p x • g x‖ ^ 2)
      = ∫⁻ x : Config n d, ‖Real.sqrt (w x) • g x‖ₑ ^ (2 : ℝ) := lintegral_congr fun x ↦ by
        rw [hsqrt, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
    _ = ∫⁻ x : Config n d, ‖g x‖ₑ ^ (2 : ℝ)
        ∂((volume : Measure (Config n d)).withDensity fun x ↦ ENNReal.ofReal (w x)) := hel2
    _ = ∫⁻ x : Config n d, ENNReal.ofReal (‖g x‖ ^ 2)
        ∂((volume : Measure (Config n d)).withDensity fun x ↦ ENNReal.ofReal (w x)) :=
        lintegral_congr fun x ↦ by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]

/-- Weighted wave-function norm identity `‖√p_n · 𝒜 f‖_{L²(dx)}^2 = ‖𝒜 f‖_{ρ_n}^2`. -/
theorem integral_norm_sq_sqrtWeight_antisym {n d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hp : AEMeasurable p volume)
    (hp_top : ∀ᵐ y ∂volume, p y ≠ ⊤) [SigmaFinite (volume.withDensity p)]
    {f : Config n d → ℂ} (hf : AEStronglyMeasurable (antisym f) volume) :
    ∫ x : Config n d, ‖sqrtWeight p x • antisym f x‖ ^ 2 =
      rhoNormSq (volume.withDensity p) (antisym f) :=
  integral_norm_sq_sqrtWeight_smul p hp hp_top hf

/-- Expressing `gaussSqrtWeight` as `sqrtWeight` for the standard Gaussian density. -/
theorem gaussSqrtWeight_eq_sqrtWeight {n d : ℕ} (x : Config n d) :
    gaussSqrtWeight x = sqrtWeight (fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2))) x := by
  rw [gaussSqrtWeight_def, sqrtWeight_def]
  simp_rw [fun i : Fin n ↦ ENNReal.toReal_ofReal (by positivity :
    0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x i‖ ^ 2 / 2))]
  rw [← real_sqrt_finset_prod _ _ (fun _ _ ↦ by positivity)]; congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.exp_sum,
    show ∑ i : Fin n, -‖x i‖ ^ 2 / 2 = -configNormSq x / 2 from by
      rw [configNormSq_def, ← Finset.sum_div, ← Finset.sum_neg_distrib],
    show -(d : ℝ) / 2 * (n : ℝ) = -(n * d : ℝ) / 2 by ring]

/-- Antisymmetrization commutes with multiplication by `gaussSqrtWeight`. -/
theorem antisym_gaussSqrtWeight_mul {n d : ℕ} (f : Config n d → ℂ) (x : Config n d) :
    antisym (fun y ↦ (gaussSqrtWeight y : ℂ) * f y) x = (gaussSqrtWeight x : ℂ) * antisym f x := by
  simp_rw [gaussSqrtWeight_eq_sqrtWeight]; exact antisym_sqrtWeight_mul _ f x

/-- Gaussian weighted wave-function norm identity `‖√ρ_n · 𝒜 f‖_{L²(dx)}^2 = ‖𝒜 f‖_{𝒩}^2`. -/
theorem integral_norm_sq_gaussSqrtWeight_antisym {n d : ℕ} {f : Config n d → ℂ}
    (hf : AEStronglyMeasurable (antisym f) volume) :
    ∫ x : Config n d, ‖gaussSqrtWeight x • antisym f x‖ ^ 2 =
      rhoNormSq (gaussEnv d) (antisym f) := by
  let dens : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2))
  have hgauss : gaussEnv d = volume.withDensity dens := by
    rw [gaussEnv_def]
    simpa [Fintype.card_fin, dens] using TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin d)
  have hsf : SigmaFinite (volume.withDensity dens) := by rw [← hgauss]; infer_instance
  have hres := integral_norm_sq_sqrtWeight_antisym dens
    (by fun_prop : Measurable dens).aemeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top) hf
  rw [← hgauss] at hres
  exact (integral_congr_ae (ae_of_all _ fun x ↦ by rw [gaussSqrtWeight_eq_sqrtWeight x])).trans hres

end SqrtWeight

/-! ### 3. Slater Determinants and Orthonormal Product Norms (`\eqref{slater}`) -/
section Slater

/-- Antisymmetrizing a product of single-particle orbitals yields a Slater determinant. -/
theorem antisym_prod {n d : ℕ} (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℂ) (x : Config n d) :
    antisym (fun y ↦ ∏ i : Fin n, φ i (y i)) x =
      ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ) * (Matrix.of fun i j ↦ φ i (x j)).det := by
  rw [antisym_def]; congr 1; rw [← Matrix.det_transpose, Matrix.det_apply']
  exact Finset.sum_congr rfl fun π _ ↦ by rw [permAct_def]; simp

/-- Weighted inner product of two tensor-product functions factors across coordinates. -/
theorem rhoInner_prod {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ρ]
    (φ ψ : Fin n → EuclideanSpace ℝ (Fin d) → ℂ) :
    rhoInner ρ (fun x ↦ ∏ i : Fin n, φ i (x i)) (fun x ↦ ∏ i : Fin n, ψ i (x i)) =
      ∏ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin d), starRingEnd ℂ (φ i y) * ψ i y ∂ρ := by
  rw [rhoInner_def, prodMeasure_def,
    show (fun x : Config n d ↦ starRingEnd ℂ (∏ i : Fin n, φ i (x i)) *
        ∏ i : Fin n, ψ i (x i)) = fun x ↦ ∏ i : Fin n, (starRingEnd ℂ (φ i (x i)) * ψ i (x i))
      from funext fun x ↦ by rw [map_prod, Finset.prod_mul_distrib]]
  exact integral_fintype_prod_eq_prod (fun i y ↦ starRingEnd ℂ (φ i y) * ψ i y)

/-- Tensor products of `L^2(ρ)` orbitals lie in `L^2(ρ_n)`. -/
theorem memLp_prod_of_memLp {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ρ]
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℂ) (hφ : ∀ i, MemLp (φ i) 2 ρ) :
    MemLp (fun x : Config n d ↦ ∏ i : Fin n, φ i (x i)) 2 (prodMeasure ρ) := by
  have hae : AEStronglyMeasurable (fun x : Config n d ↦ ∏ i : Fin n, φ i (x i))
      (prodMeasure ρ) := Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
    (hφ i).aestronglyMeasurable.comp_quasiMeasurePreserving (by
      rw [prodMeasure_def]; exact Measure.quasiMeasurePreserving_eval _ i)
  rw [memLp_two_iff_integrable_sq_norm hae, prodMeasure_def]
  exact (Integrable.fintype_prod fun i : Fin n ↦
    (memLp_two_iff_integrable_sq_norm (hφ i).aestronglyMeasurable).mp (hφ i)).congr
    (ae_of_all _ fun x ↦ by simp [norm_prod, Finset.prod_pow])

/-- Löwdin overlap determinant formula for two Slater determinants. -/
theorem rhoInner_antisym_prod {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ρ]
    (φ ψ : Fin n → EuclideanSpace ℝ (Fin d) → ℂ)
    (hφ : ∀ i, MemLp (φ i) 2 ρ) (hψ : ∀ i, MemLp (ψ i) 2 ρ) :
    rhoInner ρ (antisym (fun x ↦ ∏ i : Fin n, φ i (x i)))
        (antisym (fun x ↦ ∏ i : Fin n, ψ i (x i))) =
      (Matrix.of fun i j ↦ ∫ y : EuclideanSpace ℝ (Fin d),
        starRingEnd ℂ (φ i y) * ψ j y ∂ρ).det := by
  rw [rhoInner_antisym_eq_sum ρ (memLp_prod_of_memLp ρ φ hφ) (memLp_prod_of_memLp ρ ψ hψ)]
  have hterm : ∀ π : Equiv.Perm (Fin n),
      rhoInner ρ (fun x ↦ ∏ i : Fin n, φ i (x i)) (permAct π (fun x ↦ ∏ i : Fin n, ψ i (x i))) =
      ∏ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin d), starRingEnd ℂ (φ i y) * ψ (π⁻¹ i) y ∂ρ :=
    fun π ↦ by
      rw [show permAct π (fun x : Config n d ↦ ∏ i : Fin n, ψ i (x i)) =
          fun x ↦ ∏ i : Fin n, ψ (π⁻¹ i) (x i) from funext fun x ↦ by
        rw [permAct_def, show (fun j ↦ ψ j (x (π j))) = fun j ↦ ψ (π⁻¹ (π j)) (x (π j)) from
          funext fun j ↦ by simp]
        exact Equiv.prod_comp π (fun i ↦ ψ (π⁻¹ i) (x i))]
      exact rhoInner_prod ρ φ (fun i ↦ ψ (π⁻¹ i))
  simp_rw [hterm]
  rw [← Matrix.det_transpose, Matrix.det_apply', ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  exact Finset.sum_congr rfl fun π _ ↦ by simp [Matrix.transpose_apply]

/-- Normalization of a Slater determinant built from `L^2(ρ)`-orthonormal orbitals. -/
theorem rhoNormSq_antisym_prod_eq_one_of_orthonormal {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ρ]
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℂ) (hφ : ∀ i, MemLp (φ i) 2 ρ)
    (horth : ∀ i j : Fin n,
      ∫ y : EuclideanSpace ℝ (Fin d), starRingEnd ℂ (φ i y) * φ j y ∂ρ =
        if i = j then 1 else 0) :
    rhoNormSq ρ (antisym (fun x ↦ ∏ i : Fin n, φ i (x i))) = 1 := by
  have h := rhoInner_antisym_prod ρ φ φ hφ hφ
  have hmat : (Matrix.of fun i j ↦
      ∫ y : EuclideanSpace ℝ (Fin d), starRingEnd ℂ (φ i y) * φ j y ∂ρ) = 1 := by
    ext i j; simp [Matrix.of_apply, Matrix.one_apply, horth i j]
  rw [rhoInner_self_eq_ofReal_rhoNormSq, hmat, Matrix.det_one] at h; exact Complex.ofReal_inj.mp h

/-- Complex exponential neuron `x ↦ exp (i (w · x + b))`. -/
def expNeuron {n d : ℕ} (w : Config n d) (b : ℝ) (x : Config n d) : ℂ :=
  Complex.exp (Complex.I * ((configInner w x + b : ℝ) : ℂ))

theorem expNeuron_def {n d : ℕ} (w : Config n d) (b : ℝ) (x : Config n d) :
    expNeuron w b x = Complex.exp (Complex.I * ((configInner w x + b : ℝ) : ℂ)) := rfl

/-- Factorization of `expNeuron` into phase factor and single-particle exponentials. -/
theorem expNeuron_eq_mul_prod {n d : ℕ} (w : Config n d) (b : ℝ) (x : Config n d) :
    expNeuron w b x = Complex.exp (Complex.I * (b : ℂ)) *
      ∏ i : Fin n, Complex.exp (Complex.I * (⟪w i, x i⟫_ℝ : ℂ)) := by
  rw [expNeuron_def, configInner_def, Complex.ofReal_add, Complex.ofReal_sum, mul_add,
    Complex.exp_add, Finset.mul_sum, Complex.exp_sum, mul_comm]

/-- Pointwise unit modulus of `expNeuron`. -/
theorem norm_expNeuron {n d : ℕ} (w : Config n d) (b : ℝ) (x : Config n d) :
    ‖expNeuron w b x‖ = 1 := by
  rw [expNeuron_def, show Complex.I * ((configInner w x + b : ℝ) : ℂ) =
    ((configInner w x + b : ℝ) : ℂ) * Complex.I by ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Bias extraction from an antisymmetrized complex exponential neuron. -/
theorem antisym_expNeuron_eq_mul {n d : ℕ} (w : Config n d) (b : ℝ) (x : Config n d) :
    antisym (expNeuron w b) x = Complex.exp (Complex.I * (b : ℂ)) * antisym (expNeuron w 0) x := by
  rw [show expNeuron w b = fun y ↦ Complex.exp (Complex.I * (b : ℂ)) * expNeuron w 0 y from
    funext fun y ↦ by rw [expNeuron_eq_mul_prod, expNeuron_eq_mul_prod]; simp, antisym_const_mul]

/-- Slater determinant representation of `antisym (expNeuron w 0)`. -/
theorem antisym_expNeuron_zero {n d : ℕ} (w : Config n d) (x : Config n d) :
    antisym (expNeuron w 0) x = ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ) *
      (Matrix.of fun i j ↦ Complex.exp (Complex.I * (⟪w i, x j⟫_ℝ : ℂ))).det := by
  rw [show expNeuron w 0 = fun y ↦ ∏ i : Fin n, Complex.exp (Complex.I * (⟪w i, y i⟫_ℝ : ℂ)) from
    funext fun y ↦ by rw [expNeuron_eq_mul_prod]; simp]
  exact antisym_prod (fun i y ↦ Complex.exp (Complex.I * (⟪w i, y⟫_ℝ : ℂ))) x

/-- Every `expNeuron` belongs to `L^2(ρ_n)` for any probability measure `ρ`. -/
theorem memLp_expNeuron {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (w : Config n d) (b : ℝ) :
    MemLp (expNeuron w b) 2 (prodMeasure ρ) := by
  refine MemLp.of_bound ?_ 1 (ae_of_all _ fun x ↦ (norm_expNeuron w b x).le)
  exact (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp ((continuous_configInner_right w).add
      continuous_const)))).aestronglyMeasurable

/-- Crude uniform pointwise bound `‖𝒜(expNeuron w b)(x)‖ ≤ √(n!)`. -/
theorem norm_antisym_expNeuron_le {n d : ℕ} (w : Config n d) (b : ℝ) (x : Config n d) :
    ‖antisym (expNeuron w b) x‖ ≤ Real.sqrt (Nat.factorial n : ℝ) := by
  rw [antisym_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hpos : (0 : ℝ) < Nat.factorial n := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsum : ‖∑ π : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign π : ℤ) : ℂ) * permAct π (expNeuron w b) x‖ ≤
      (Nat.factorial n : ℝ) := (norm_sum_le _ _).trans (by
    calc ∑ π : Equiv.Perm (Fin n), ‖((Equiv.Perm.sign π : ℤ) : ℂ) * permAct π (expNeuron w b) x‖
        = ∑ _π : Equiv.Perm (Fin n), (1 : ℝ) := Finset.sum_congr rfl fun π _ ↦ by
            rw [norm_mul, Complex.norm_intCast, permAct_def, norm_expNeuron, mul_one]
            rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
      _ ≤ (Nat.factorial n : ℝ) := by simp [Fintype.card_perm, Fintype.card_fin])
  calc (Real.sqrt (Nat.factorial n : ℝ))⁻¹ * ‖∑ π : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign π : ℤ) : ℂ) * permAct π (expNeuron w b) x‖
      ≤ (Real.sqrt (Nat.factorial n : ℝ))⁻¹ * (Nat.factorial n : ℝ) := by gcongr
    _ = Real.sqrt (Nat.factorial n : ℝ) := by
      conv_lhs => rhs; rw [← Real.mul_self_sqrt hpos.le]
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_mul]

end Slater

/-! ### 4. Overlap Matrix and Kernel of Exponential Neurons (`\eqref{AeAe}`, `\eqref{defB}`) -/
section OverlapExp

/-- Overlap identity `⟨𝒜(e^{i(v·x+b₁)}) | 𝒜(e^{i(w·x+b₂)})⟩_ρ = e^{i(b₂-b₁)} D_ρ(v, w)`. -/
theorem rhoInner_antisym_expNeuron {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (v w : Config n d) (b₁ b₂ : ℝ) :
    rhoInner ρ (antisym (expNeuron v b₁)) (antisym (expNeuron w b₂)) =
      Complex.exp (Complex.I * ((b₂ - b₁ : ℝ) : ℂ)) * overlapKernel ρ v w := by
  have hshift : rhoInner ρ (antisym (expNeuron v b₁)) (antisym (expNeuron w b₂)) =
      Complex.exp (Complex.I * ((b₂ - b₁ : ℝ) : ℂ)) *
        rhoInner ρ (antisym (expNeuron v 0)) (antisym (expNeuron w 0)) := by
    rw [show antisym (expNeuron v b₁) = fun x ↦ Complex.exp (Complex.I * (b₁ : ℂ)) *
        antisym (expNeuron v 0) x from funext (antisym_expNeuron_eq_mul v b₁),
      show antisym (expNeuron w b₂) = fun x ↦ Complex.exp (Complex.I * (b₂ : ℂ)) *
        antisym (expNeuron w 0) x from funext (antisym_expNeuron_eq_mul w b₂),
      rhoInner_smul_left, rhoInner_smul_right, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← mul_assoc]
    congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hshift]; congr 1
  have hmem : ∀ u : Config n d, ∀ i : Fin n,
      MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (Complex.I * (⟪u i, y⟫_ℝ : ℂ))) 2 ρ :=
    fun u i ↦ MemLp.of_bound (by fun_prop) 1 (ae_of_all _ fun y ↦ by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  have hprod_eq : ∀ u : Config n d,
      expNeuron u 0 = fun x ↦ ∏ i : Fin n, Complex.exp (Complex.I * (⟪u i, x i⟫_ℝ : ℂ)) :=
    fun u ↦ funext fun x ↦ by rw [expNeuron_eq_mul_prod]; simp
  rw [hprod_eq v, hprod_eq w, rhoInner_antisym_prod ρ _ _ (hmem v) (hmem w), overlapKernel_def]
  congr 1; ext i j; rw [Matrix.of_apply, overlapMatrix_apply, singleFourier_def]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  congr 1; rw [inner_sub_left, Complex.ofReal_sub]; ring

/-- Zero-bias specialization `⟨𝒜(e^{iv·x}) | 𝒜(e^{iw·x})⟩_ρ = D_ρ(v, w)`. -/
theorem rhoInner_antisym_expNeuron_zero {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (v w : Config n d) :
    rhoInner ρ (antisym (expNeuron v 0)) (antisym (expNeuron w 0)) = overlapKernel ρ v w := by
  simpa using rhoInner_antisym_expNeuron ρ v w 0 0

/-- Squared norm `‖𝒜(expNeuron w b)‖_ρ^2 = Re(D_ρ(w, w))`. -/
theorem rhoNormSq_antisym_expNeuron {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (w : Config n d) (b : ℝ) :
    rhoNormSq ρ (antisym (expNeuron w b)) = (overlapKernel ρ w w).re := by
  have h := congrArg Complex.re (rhoInner_antisym_expNeuron ρ w w b b)
  rw [rhoInner_self_eq_ofReal_rhoNormSq, Complex.ofReal_re] at h; simpa using h

/-- Line overlap identity
`⟨𝒜(e^{i(θw·x+b₁)}) | 𝒜(e^{i(θ'w·x+b₂)})⟩_ρ = e^{i(b₂-b₁)} D_ρ^{(w)}(θ, θ')`. -/
theorem rhoInner_antisym_expNeuron_line {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (w : Config n d) (θ θ' b₁ b₂ : ℝ) :
    rhoInner ρ (antisym (expNeuron (θ • w) b₁)) (antisym (expNeuron (θ' • w) b₂)) =
      Complex.exp (Complex.I * ((b₂ - b₁ : ℝ) : ℂ)) * overlapLine ρ w θ θ' := by
  rw [overlapLine_def]; exact rhoInner_antisym_expNeuron ρ (θ • w) (θ' • w) b₁ b₂

end OverlapExp

/-! ### 5. Positive Semidefiniteness and Boundedness of the Overlap Kernel -/
section OverlapPSD

/-- Positive semidefiniteness of the diagonal overlap matrix `B^{(w, w)}`. -/
theorem posSemidef_overlapMatrix {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (w : Config n d) : (overlapMatrix ρ w w).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨overlapMatrix_conjTranspose ρ w w, fun x ↦ ?_⟩
  let g : Fin n → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun i y ↦ x i * Complex.exp (Complex.I * (⟪w i, y⟫_ℝ : ℂ))
  have hg_int : ∀ i j : Fin n, Integrable (fun y ↦ starRingEnd ℂ (g i y) * g j y) ρ := fun i j ↦
    Integrable.of_bound (by fun_prop) (‖x i‖ * ‖x j‖) (ae_of_all _ fun y ↦ by
      simp only [g, map_mul, Complex.norm_mul, Complex.norm_conj]
      rw [show Complex.I * (⟪w i, y⟫_ℝ : ℂ) = (⟪w i, y⟫_ℝ : ℂ) * Complex.I by ring,
        show Complex.I * (⟪w j, y⟫_ℝ : ℂ) = (⟪w j, y⟫_ℝ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; simp)
  have hpair : ∀ i j : Fin n, star (x i) * overlapMatrix ρ w w i j * x j =
      ∫ y : EuclideanSpace ℝ (Fin d), starRingEnd ℂ (g i y) * g j y ∂ρ := fun i j ↦ by
    rw [overlapMatrix_apply, singleFourier_def, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [g, map_mul, Complex.star_def, ← Complex.exp_conj, Complex.conj_I,
      Complex.conj_ofReal, inner_sub_left, Complex.ofReal_sub]
    rw [show Complex.exp (-Complex.I * ((⟪w i, y⟫_ℝ : ℂ) - (⟪w j, y⟫_ℝ : ℂ))) =
      Complex.exp (-Complex.I * (⟪w i, y⟫_ℝ : ℂ)) * Complex.exp (Complex.I * (⟪w j, y⟫_ℝ : ℂ))
      from by rw [← Complex.exp_add]; congr 1; ring]; ring
  have hsum : star x ⬝ᵥ (overlapMatrix ρ w w *ᵥ x) =
      ∫ y : EuclideanSpace ℝ (Fin d), ((‖∑ i : Fin n, g i y‖ ^ 2 : ℝ) : ℂ) ∂ρ := by
    calc star x ⬝ᵥ (overlapMatrix ρ w w *ᵥ x)
        = ∑ i : Fin n, ∑ j : Fin n, star (x i) * overlapMatrix ρ w w i j * x j := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
      _ = ∑ i : Fin n, ∫ y, ∑ j : Fin n, starRingEnd ℂ (g i y) * g j y ∂ρ :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp_rw [hpair i]; exact (integral_finsetSum _ fun j _ ↦ hg_int i j).symm
      _ = ∫ y, ∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (g i y) * g j y ∂ρ :=
          (integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hg_int i j).symm
      _ = ∫ y, ((‖∑ i : Fin n, g i y‖ ^ 2 : ℝ) : ℂ) ∂ρ :=
          integral_congr_ae (ae_of_all _ fun y ↦ by
            dsimp only
            calc ∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (g i y) * g j y
                = (∑ i : Fin n, starRingEnd ℂ (g i y)) * ∑ j : Fin n, g j y := by
                  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
              _ = starRingEnd ℂ (∑ i : Fin n, g i y) * ∑ j : Fin n, g j y := by rw [map_sum]
              _ = ((‖∑ i : Fin n, g i y‖ ^ 2 : ℝ) : ℂ) :=
                  (Complex.conj_mul' _).trans (by push_cast; rfl))
  rw [hsum, integral_complex_ofReal]
  exact RCLike.ofReal_nonneg.mpr (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Reality of diagonal overlap kernel values `D_ρ(w, w)`. -/
theorem overlapKernel_self_im {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (w : Config n d) : (overlapKernel ρ w w).im = 0 := by
  have h := Matrix.IsHermitian.ofReal_re_det (overlapMatrix_conjTranspose ρ w w)
  rw [overlapKernel_def, ← h]; simp

/-- Nonnegativity of diagonal overlap kernel values `0 ≤ Re(D_ρ(w, w))`. -/
theorem re_overlapKernel_self_nonneg {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (w : Config n d) : 0 ≤ (overlapKernel ρ w w).re := by
  rw [← rhoNormSq_antisym_expNeuron ρ w 0]; exact rhoNormSq_nonneg ρ _

/-- Hadamard upper bound `Re(D_ρ(w, w)) ≤ 1`. -/
theorem re_overlapKernel_self_le_one {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (w : Config n d) : (overlapKernel ρ w w).re ≤ 1 := by
  have hdet := (posSemidef_overlapMatrix ρ w).det_le_prod_diag
  have hdiag : (∏ i : Fin n, overlapMatrix ρ w w i i) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by simp [overlapMatrix_apply]
  rw [hdiag, ← overlapKernel_def] at hdet; simpa using (RCLike.le_iff_re_im.mp hdet).1

/-- Cauchy–Schwarz kernel bound `‖D_ρ(v, w)‖^2 ≤ Re(D_ρ(v, v)) · Re(D_ρ(w, w))`. -/
theorem norm_overlapKernel_sq_le {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (v w : Config n d) :
    ‖overlapKernel ρ v w‖ ^ 2 ≤ (overlapKernel ρ v v).re * (overlapKernel ρ w w).re := by
  rw [← rhoInner_antisym_expNeuron_zero ρ v w, ← rhoNormSq_antisym_expNeuron ρ v 0,
    ← rhoNormSq_antisym_expNeuron ρ w 0]
  exact rhoInner_sq_le ρ (memLp_two_antisym ρ (memLp_expNeuron ρ v 0))
    (memLp_two_antisym ρ (memLp_expNeuron ρ w 0))

/-- Uniform kernel bound `‖D_ρ(v, w)‖ ≤ 1`. -/
theorem norm_overlapKernel_le_one {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (v w : Config n d) : ‖overlapKernel ρ v w‖ ≤ 1 := by
  have hv0 := re_overlapKernel_self_nonneg ρ v
  have hv1 := re_overlapKernel_self_le_one ρ v
  have hw0 := re_overlapKernel_self_nonneg ρ w
  have hw1 := re_overlapKernel_self_le_one ρ w
  exact le_of_sq_le_sq ((norm_overlapKernel_sq_le ρ v w).trans (by nlinarith)) zero_le_one

/-- Nonnegativity of diagonal line-overlap kernel values `0 ≤ Re(D_ρ^{(w)}(θ, θ))`. -/
theorem re_overlapLine_self_nonneg {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (w : Config n d) (θ : ℝ) : 0 ≤ (overlapLine ρ w θ θ).re :=
  re_overlapKernel_self_nonneg ρ (θ • w)

/-- Hadamard upper bound `Re(D_ρ^{(w)}(θ, θ)) ≤ 1`. -/
theorem re_overlapLine_self_le_one {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (w : Config n d) (θ : ℝ) : (overlapLine ρ w θ θ).re ≤ 1 :=
  re_overlapKernel_self_le_one ρ (θ • w)

/-- Cauchy–Schwarz bound on the line overlap kernel. -/
theorem norm_overlapLine_sq_le {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (w : Config n d) (θ θ' : ℝ) :
    ‖overlapLine ρ w θ θ'‖ ^ 2 ≤ (overlapLine ρ w θ θ).re * (overlapLine ρ w θ' θ').re :=
  norm_overlapKernel_sq_le ρ (θ • w) (θ' • w)

/-- Uniform bound `‖D_ρ^{(w)}(θ, θ')‖ ≤ 1`. -/
theorem norm_overlapLine_le_one {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (w : Config n d) (θ θ' : ℝ) : ‖overlapLine ρ w θ θ'‖ ≤ 1 :=
  norm_overlapKernel_le_one ρ (θ • w) (θ' • w)

/-- Joint continuity of `(θ, θ') ↦ D_ρ(θ v, θ' w)`. -/
theorem continuous_overlapKernel_smul {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ] (v w : Config n d) :
    Continuous (fun p : ℝ × ℝ ↦ overlapKernel ρ (p.1 • v) (p.2 • w)) := by
  simp_rw [overlapKernel_def, Matrix.det_apply']
  refine continuous_finsetSum _ fun π _ ↦ continuous_const.mul
    (continuous_finsetProd _ fun i _ ↦ ?_)
  simp only [overlapMatrix_apply, singleFourier_def]
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable) (fun _ ↦ ae_of_all _ fun y ↦ ?_)
    (integrable_const 1) (ae_of_all _ fun y ↦ ?_)
  · rw [show -Complex.I * (⟪(_ • v) (π i) - (_ • w) i, y⟫_ℝ : ℂ) =
      (-⟪(_ • v) (π i) - (_ • w) i, y⟫_ℝ : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  · simp only [Pi.smul_apply]; fun_prop

end OverlapPSD

/-! ### 6. Polynomial Annihilation Under Antisymmetrization (`lem:polynomial`) -/
section PolynomialAnnihilation

private lemma antisym_monomial_eq_zero {n d : ℕ} (s : (Fin n × Fin d) →₀ ℕ) (c : ℂ)
    (hs : s.sum (fun _ e ↦ e) + 2 ≤ n) :
    antisym (fun x : Config n d ↦ MvPolynomial.eval
      (fun p : Fin n × Fin d ↦ ((x p.1).ofLp p.2 : ℂ)) (MvPolynomial.monomial s c)) = 0 := by
  let I : Finset (Fin n) := s.support.image Prod.fst
  have hI_card : I.card ≤ s.sum (fun _ e ↦ e) := calc
    I.card ≤ s.support.card := Finset.card_image_le
    _ = ∑ p ∈ s.support, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ p ∈ s.support, s p := Finset.sum_le_sum fun p hp ↦
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
  have hcomp_card : 1 < (Finset.univ \ I).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, j, hi, hj, hij⟩ := Finset.one_lt_card_iff.mp hcomp_card
  refine antisym_eq_zero_of_swap_eq hij fun x ↦ ?_
  rw [permAct_def]; simp only [MvPolynomial.eval_monomial]; congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_; dsimp only
  have hpI : p.1 ∈ I := Finset.mem_image_of_mem Prod.fst hp
  rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ (Finset.mem_sdiff.mp hi).2 (by rw [← h]; exact hpI))
    (fun h ↦ (Finset.mem_sdiff.mp hj).2 (by rw [← h]; exact hpI))]

/-- Multivariate polynomials in `(n · d)` coordinates of total degree `≤ n - 2` vanish under
antisymmetrization. -/
theorem antisym_mvPolynomial_eq_zero {n d : ℕ} (P : MvPolynomial (Fin n × Fin d) ℂ)
    (hdeg : P.totalDegree + 2 ≤ n) :
    antisym (fun x : Config n d ↦
      MvPolynomial.eval (fun p : Fin n × Fin d ↦ ((x p.1).ofLp p.2 : ℂ)) P) = 0 := by
  classical
  rw [show (fun x : Config n d ↦
      MvPolynomial.eval (fun p : Fin n × Fin d ↦ ((x p.1).ofLp p.2 : ℂ)) P) = fun x ↦
      ∑ s ∈ P.support, MvPolynomial.eval (fun p : Fin n × Fin d ↦ ((x p.1).ofLp p.2 : ℂ))
        (MvPolynomial.monomial s (P.coeff s)) from funext fun x ↦ by
    conv_lhs => rw [MvPolynomial.as_sum P, map_sum]]
  ext x; rw [antisym_sum]; refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [antisym_monomial_eq_zero s (P.coeff s)
    (le_trans (Nat.add_le_add_right (MvPolynomial.le_totalDegree hs) 2) hdeg)]; rfl

/-- Single neurons with polynomial activation of degree `≤ n - 2` vanish under
antisymmetrization. -/
theorem antisym_singleNeuron_polynomial_eq_zero {n d : ℕ} (p : Polynomial ℂ)
    (hdeg : p.natDegree + 2 ≤ n) (w : Config n d) (b : ℝ) :
    antisym (singleNeuron (fun y : ℝ ↦ p.eval (y : ℂ)) w b) = 0 := by
  let L : MvPolynomial (Fin n × Fin d) ℂ := MvPolynomial.C (b : ℂ) +
    ∑ q : Fin n × Fin d, MvPolynomial.C ((w q.1).ofLp q.2 : ℂ) * MvPolynomial.X q
  have hL_deg : L.totalDegree ≤ 1 := le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp)
    (MvPolynomial.totalDegree_finsetSum_le fun q _ ↦
      le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)))
  let P : MvPolynomial (Fin n × Fin d) ℂ :=
    ∑ k ∈ Finset.range (p.natDegree + 1), MvPolynomial.C (p.coeff k) * L ^ k
  have hP_deg : P.totalDegree ≤ p.natDegree := MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact le_trans (MvPolynomial.totalDegree_pow L k) (le_trans (Nat.mul_le_mul_left k hL_deg)
      (by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hL_eval : ∀ x : Config n d,
      MvPolynomial.eval (fun q : Fin n × Fin d ↦ ((x q.1).ofLp q.2 : ℂ)) L =
        ((configInner w x + b : ℝ) : ℂ) := fun x ↦ by
    simp only [L, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      configInner_def, Complex.ofReal_add, Complex.ofReal_sum]
    rw [add_comm (b : ℂ)]; congr 1
    rw [Fintype.sum_prod_type (fun q : Fin n × Fin d ↦
      ((w q.1).ofLp q.2 : ℂ) * ((x q.1).ofLp q.2 : ℂ))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.inner_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.ofReal_mul, mul_comm]
  rw [show singleNeuron (fun y : ℝ ↦ p.eval (y : ℂ)) w b = fun x : Config n d ↦
      MvPolynomial.eval (fun q : Fin n × Fin d ↦ ((x q.1).ofLp q.2 : ℂ)) P from funext fun x ↦ by
    rw [singleNeuron_apply, Polynomial.eval_eq_sum_range]
    simp only [P, map_sum, map_mul, map_pow, MvPolynomial.eval_C, hL_eval]]
  exact antisym_mvPolynomial_eq_zero P (le_trans (Nat.add_le_add_right hP_deg 2) hdeg)

end PolynomialAnnihilation

end Papers.arxiv_2205_12250

end
