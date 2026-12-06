module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Janin Jäger, Yuan Xu,
   "$$\ell ^1$$-summability and Fourier series of B-splines with respect to their knots",
   arXiv:2208.02167 (arXiv:2208.02167v1), https://arxiv.org/abs/2208.02167, DOI:
   https://doi.org/10.1007/s00209-024-03440-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Multivariate Fourier Analysis, $\ell^1$-Invariance, and Product Poisson Kernel on $\mathbb{T}^d$

This module develops the canonical $d$-dimensional torus
$\mathbb{T}^d = (\mathbb{R} / 2\pi\mathbb{Z})^d$ (`Torus d`) with its normalized Haar probability
measure (`torusMeasure d`), cosine evaluation
(`cosCircle`), Fourier characters (`torusChar`), Fourier coefficients (`torusFourierCoeff`,
`torusFourierCoeffReal`), and the measure-preserving topological group isomorphism to Mathlib's
unit torus `UnitAddTorus (Fin d)`. On this foundation, we formalize the $\ell^1$-norm, spheres,
balls, sphere cardinalities $N_d(n)$ (with exact closed forms for $d \in \{1, 2, 3, 4\}$ and
counterexamples to the printed coefficients in $N_3, N_4$ and $N_2(0)$), $\ell^1$-invariant
functions, $\ell^1$-shell sums $E_n$, the $\ell^1$-Dirichlet kernel $D_{n,d}$, $\ell^1$-partial
sums $S_n^{(1)} f$, $\ell^1$-summability, and the product Poisson kernel generating identity,
orthogonality, and approximate-identity limit as $r \to 1^-$.

## Main declarations

* `Torus`, `torusMeasure`, `cosCircle`, `torusChar`, `torusEquivUnitAddTorus`,
  `measurePreserving_torusEquivUnitAddTorus`, `integral_torusMeasure_eq_box`, `torusFourierCoeff`,
  `torusFourierCoeffReal`, `hasSum_torusFourier_of_summable`,
  `eq_zero_of_forall_torusFourierCoeff_eq_zero`: torus harmonic analysis.
* `l1Norm`, `l1Sphere`, `l1Ball`, `l1SphereCard`, `l1SphereCard_two_eq`, `l1SphereCard_three_eq`,
  `l1SphereCard_four_eq`, `IsL1Invariant`, `l1FourierCoeff`, `l1ShellSum`, `l1DirichletKernel`,
  `l1PartialSum`, `l1PartialSum_eq_conv`, `IsL1SummableAt`,
  `IsL1Invariant.l1PartialSum_eq_sum_l1ShellSum`, `IsL1Invariant.hasSum_l1ShellSum_of_summable`:
  $\ell^1$-Fourier geometry and $\ell^1$-summability.
* `poissonProd`, `hasSum_l1ShellSum_mul_pow`, `integral_poissonProd_mul_l1ShellSum`,
  `tendsto_integral_poissonProd_mul`: product Poisson kernel API.

## Source correspondence

* `main.tex` (Section 2, lines 269–304, 423–440, 487, 585):
  - Fourier coefficient convention (line 273 / line 856): `torusFourierCoeff`,
    `torusFourierCoeff_torusChar`, `fourier_coeff_positive_exponent_sign_counterexample`.
  - Definition 2.1 (`main.tex` lines 277–283): `IsL1Invariant`, `l1FourierCoeff`,
    `IsL1Invariant.torusFourierCoeffReal_eq`.
  - Eq. (2.1), $\ell^1$-summability, and Dirichlet convolution (`main.tex` lines 286–304):
    `l1ShellSum`, `l1DirichletKernel`, `l1PartialSum`, `l1PartialSum_eq_conv`, `IsL1SummableAt`,
    `IsL1Invariant.l1PartialSum_eq_sum_l1ShellSum`,
    `IsL1Invariant.hasSum_l1ShellSum_of_summable`.
  - $N_d(n)$ (`main.tex` lines 423–440): `l1SphereCard`, `l1ShellSum_zero_apply`,
    `l1SphereCard_two_eq`, `l1SphereCard_three_eq`, `l1SphereCard_four_eq`,
    `l1SphereCard_two_zero_ne_paper`, `l1SphereCard_three_one_ne_paper`,
    `l1SphereCard_four_one_ne_paper`.
  - Eq. (2.11) and Poisson orthogonality (`main.tex` lines 487, 585):
    `hasSum_l1ShellSum_mul_pow`, `integral_poissonProd_mul_l1ShellSum`.

## Formalization notes

* Line 273 writes $e^{\mathrm{i} \alpha \cdot y}$ instead of $e^{-\mathrm{i} \alpha \cdot y}$ in
  the Fourier coefficient formula (whereas line 856 writes $e^{-\mathrm{i} \alpha \cdot \theta}$);
  with $+i$, $f(x) = \sum_\alpha \hat{f}_\alpha e^{i \alpha \cdot x}$ fails on $e^{i x_1}$
  (`fourier_coeff_positive_exponent_sign_counterexample`).
* Line 423 writes $\alpha \in \mathbb{N}_0^d$ in the set-builder for $N_d(n)$ while defining it as
  the cardinality of $\{\alpha \in \mathbb{Z}^d : |\alpha| = n\} = E_n(0)$, and line 439 prints
  $N_2(n) = 4n$, $N_3(n) = 2n^2 + 1$, and $N_4(n) = \frac{4}{9} n (n^2 + 2)$. For $n \ge 1$, the
  exact $\ell^1$-sphere cardinalities in $\mathbb{Z}^d$ are $N_2(n) = 4n$, $N_3(n) = 4n^2 + 2$,
  and $N_4(n) = \frac{8}{3} n (n^2 + 2)$, while $N_d(0) = 1$ for all $d$
  (`l1SphereCard_two_zero_ne_paper`, `l1SphereCard_three_one_ne_paper`,
  `l1SphereCard_four_one_ne_paper`).
-/

public section

open ComplexConjugate Filter Finset MeasureTheory Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2208_02167

private local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Torus carrier, normalized Haar measure, cosine, and Fourier characters -/

/-- The $d$-dimensional $2\pi$-periodic torus $\mathbb{T}^d = (\mathbb{R} / 2\pi\mathbb{Z})^d$. -/
abbrev Torus (d : ℕ) : Type := Fin d → AddCircle (2 * Real.pi)

/-- The normalized Haar probability measure on $\mathbb{T}^d$, given as the product of normalized
Haar measures on each `AddCircle (2 * Real.pi)` factor. -/
@[expose] noncomputable def torusMeasure (d : ℕ) : Measure (Torus d) :=
  Measure.pi fun _ : Fin d ↦ @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩

/-- Definitional unfolding of `torusMeasure`. -/
theorem torusMeasure_def (d : ℕ) :
    torusMeasure d =
      Measure.pi fun _ : Fin d ↦ @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩ := rfl

/-- `torusMeasure d` is a probability measure on `Torus d`. -/
instance instIsProbabilityMeasureTorusMeasure (d : ℕ) : IsProbabilityMeasure (torusMeasure d) := by
  unfold torusMeasure; infer_instance

/-- `torusMeasure d` is an additive Haar measure on `Torus d`. -/
instance instIsAddHaarMeasureTorusMeasure (d : ℕ) : (torusMeasure d).IsAddHaarMeasure := by
  unfold torusMeasure; infer_instance

/-- Cosine descended to the $2\pi$-periodic circle `AddCircle (2 * Real.pi)`. -/
@[expose] noncomputable def cosCircle : AddCircle (2 * Real.pi) → ℝ := Real.cos_periodic.lift

/-- Definitional unfolding of `cosCircle`. -/
theorem cosCircle_def : cosCircle = Real.cos_periodic.lift := rfl

@[simp, grind =]
theorem cosCircle_coe (t : ℝ) : cosCircle (t : AddCircle (2 * Real.pi)) = Real.cos t :=
  Real.cos_periodic.lift_coe t

/-- `cosCircle` is continuous on `AddCircle (2 * Real.pi)`. -/
@[continuity, fun_prop]
theorem continuous_cosCircle : Continuous cosCircle := Real.continuous_cos.quotient_lift _

@[simp, grind =]
theorem cosCircle_zero : cosCircle 0 = 1 := by
  rw [← QuotientAddGroup.mk_zero, cosCircle_coe, Real.cos_zero]

@[simp, grind =]
theorem cosCircle_neg (x : AddCircle (2 * Real.pi)) : cosCircle (-x) = cosCircle x := by
  induction x using QuotientAddGroup.induction_on with
  | H t => rw [← QuotientAddGroup.mk_neg, cosCircle_coe, cosCircle_coe, Real.cos_neg]

/-- Every value of `cosCircle` lies in `[-1, 1]`. -/
theorem cosCircle_mem_Icc (x : AddCircle (2 * Real.pi)) : cosCircle x ∈ Set.Icc (-1) 1 := by
  induction x using QuotientAddGroup.induction_on with
  | H t => rw [cosCircle_coe]; exact ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩

/-- Every value of `cosCircle` has absolute value at most `1`. -/
theorem abs_cosCircle_le_one (x : AddCircle (2 * Real.pi)) : |cosCircle x| ≤ 1 :=
  abs_le.mpr (cosCircle_mem_Icc x)

/-- `cosCircle x = 1` if and only if `x = 0` in `AddCircle (2 * Real.pi)`. -/
theorem cosCircle_eq_one_iff (x : AddCircle (2 * Real.pi)) : cosCircle x = 1 ↔ x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    rw [cosCircle_coe, Real.cos_eq_one_iff, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [zsmul_eq_mul]; linarith⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by rw [zsmul_eq_mul] at hk; linarith⟩⟩

/-- The Fourier character $\theta \mapsto e^{i \alpha \cdot \theta}$ on `Torus d`, bundled as a
continuous map. -/
@[expose] noncomputable def torusChar {d : ℕ} (α : Fin d → ℤ) : C(Torus d, ℂ) where
  toFun θ := ∏ i : Fin d, fourier (T := 2 * Real.pi) (α i) (θ i)
  continuous_toFun := by fun_prop

/-- Definitional unfolding of `torusChar`. -/
theorem torusChar_def {d : ℕ} (α : Fin d → ℤ) :
    (torusChar α : Torus d → ℂ) =
      fun θ ↦ ∏ i : Fin d, fourier (T := 2 * Real.pi) (α i) (θ i) := rfl

@[simp, grind =]
theorem torusChar_apply {d : ℕ} (α : Fin d → ℤ) (θ : Torus d) :
    torusChar α θ = ∏ i : Fin d, fourier (T := 2 * Real.pi) (α i) (θ i) := rfl

/-- Evaluation of `torusChar α` on a real representative `x : Fin d → ℝ`. -/
theorem torusChar_coe {d : ℕ} (α : Fin d → ℤ) (x : Fin d → ℝ) :
    torusChar α (fun i ↦ (x i : AddCircle (2 * Real.pi))) =
      Complex.exp (Complex.I * ∑ i : Fin d, (α i : ℂ) * (x i : ℂ)) := by
  rw [torusChar_apply, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [fourier_coe_apply]
  congr 1
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [hpi]

/-- The `0` multi-index character is identically `1`. -/
@[grind =]
theorem torusChar_zero {d : ℕ} (θ : Torus d) : torusChar (0 : Fin d → ℤ) θ = 1 := by
  simp [torusChar_apply]

/-- Every character evaluates to `1` at `0 : Torus d`. -/
@[grind =]
theorem torusChar_apply_zero {d : ℕ} (α : Fin d → ℤ) : torusChar α (0 : Torus d) = 1 := by
  simp [torusChar_apply]

/-- Negating the multi-index conjugates `torusChar`. -/
theorem torusChar_neg {d : ℕ} (α : Fin d → ℤ) (θ : Torus d) :
    torusChar (-α) θ = conj (torusChar α θ) := by
  simp only [torusChar_apply, Pi.neg_apply, fourier_neg, map_prod]

/-- Negating the torus point conjugates `torusChar`. -/
theorem torusChar_apply_neg {d : ℕ} (α : Fin d → ℤ) (θ : Torus d) :
    torusChar α (-θ) = conj (torusChar α θ) := by
  rw [← torusChar_neg, torusChar_apply, torusChar_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.neg_apply, Pi.neg_apply]
  generalize θ i = x
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    rw [← QuotientAddGroup.mk_neg, fourier_coe_apply, fourier_coe_apply]
    congr 1; push_cast; ring

/-- Multiplicativity of `torusChar` in the multi-index. -/
theorem torusChar_add {d : ℕ} (α β : Fin d → ℤ) (θ : Torus d) :
    torusChar (α + β) θ = torusChar α θ * torusChar β θ := by
  simp only [torusChar_apply, Pi.add_apply, fourier_add, Finset.prod_mul_distrib]

/-- Multiplicativity of `torusChar` in the torus argument. -/
theorem torusChar_apply_add {d : ℕ} (α : Fin d → ℤ) (θ φ : Torus d) :
    torusChar α (θ + φ) = torusChar α θ * torusChar α φ := by
  simp only [torusChar_apply, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  generalize θ i = x; generalize φ i = y
  induction x using QuotientAddGroup.induction_on with
  | H s =>
    induction y using QuotientAddGroup.induction_on with
    | H t =>
      rw [← QuotientAddGroup.mk_add, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
        ← Complex.exp_add]
      congr 1; push_cast; ring

/-- Subtraction law `torusChar α (θ - φ) = torusChar α θ * conj (torusChar α φ)`. -/
theorem torusChar_apply_sub {d : ℕ} (α : Fin d → ℤ) (θ φ : Torus d) :
    torusChar α (θ - φ) = torusChar α θ * conj (torusChar α φ) := by
  rw [sub_eq_add_neg, torusChar_apply_add, torusChar_apply_neg]

/-- Every value of `torusChar` has unit complex norm. -/
@[grind =]
theorem norm_torusChar_apply {d : ℕ} (α : Fin d → ℤ) (θ : Torus d) :
    ‖torusChar α θ‖ = 1 := by simp [torusChar_apply, fourier_apply]

/-- Every value of `torusChar` is nonzero. -/
theorem torusChar_apply_ne_zero {d : ℕ} (α : Fin d → ℤ) (θ : Torus d) :
    torusChar α θ ≠ 0 := fun h ↦ by have := norm_torusChar_apply α θ; simp [h] at this

/-- Natural scalar multiples of the multi-index correspond to powers of `torusChar`. -/
theorem torusChar_nsmul {d : ℕ} (k : ℕ) (α : Fin d → ℤ) (θ : Torus d) :
    torusChar (k • α) θ = (torusChar α θ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [add_smul, one_smul, torusChar_add, ih, pow_succ]

/-! ### 2. Isomorphism with `UnitAddTorus` and Fourier coefficients -/

/-- The canonical scaling topological group isomorphism from `Torus d = (ℝ / 2πℤ)^d` to
`UnitAddTorus (Fin d) = (ℝ / ℤ)^d`. -/
@[expose] noncomputable def torusEquivUnitAddTorus (d : ℕ) : Torus d ≃ₜ+ UnitAddTorus (Fin d) where
  toAddEquiv := AddEquiv.piCongrRight fun _ ↦
    AddCircle.equivAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero
  continuous_toFun := continuous_pi fun i ↦
    ((AddCircle.homeomorphAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne'
      one_ne_zero).continuous).comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦
    ((AddCircle.homeomorphAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne'
      one_ne_zero).symm.continuous).comp (continuous_apply i)

@[simp, grind =]
theorem torusEquivUnitAddTorus_apply (d : ℕ) (θ : Torus d) (i : Fin d) :
    torusEquivUnitAddTorus d θ i =
      AddCircle.equivAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero (θ i) := rfl

@[simp, grind =]
theorem torusEquivUnitAddTorus_symm_apply (d : ℕ) (u : UnitAddTorus (Fin d)) (i : Fin d) :
    (torusEquivUnitAddTorus d).symm u i =
      (AddCircle.equivAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero).symm (u i) := rfl

/-- Pulling back `UnitAddTorus.mFourier α` along `torusEquivUnitAddTorus d` recovers
`torusChar α`. -/
theorem mFourier_torusEquivUnitAddTorus {d : ℕ} (α : Fin d → ℤ) (θ : Torus d) :
    UnitAddTorus.mFourier α (torusEquivUnitAddTorus d θ) = torusChar α θ := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusChar_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [torusEquivUnitAddTorus_apply]
  generalize θ i = x
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    rw [AddCircle.equivAddCircle_apply_mk, fourier_coe_apply, fourier_coe_apply]
    congr 1; push_cast; ring

/-- The scaling isomorphism `torusEquivUnitAddTorus d` preserves `torusMeasure d` to `volume` on
`UnitAddTorus (Fin d)`. -/
theorem measurePreserving_torusEquivUnitAddTorus (d : ℕ) :
    MeasurePreserving (torusEquivUnitAddTorus d) (torusMeasure d) volume :=
  AddMonoidHom.measurePreserving (f := (torusEquivUnitAddTorus d).toAddMonoidHom)
    (torusEquivUnitAddTorus d).continuous (torusEquivUnitAddTorus d).surjective (by simp)

/-- Integration against `torusMeasure d` equals $(2\pi)^{-d}$ times the Lebesgue integral over any
coordinate box $(a, a + 2\pi]^d$. -/
theorem integral_torusMeasure_eq_box {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus d → E) (a : ℝ) :
    ∫ θ, f θ ∂torusMeasure d =
      ((2 * Real.pi) ^ (-(d : ℤ))) •
        ∫ x in Set.univ.pi (fun _ : Fin d ↦ Set.Ioc a (a + 2 * Real.pi)),
          f (fun i ↦ (x i : AddCircle (2 * Real.pi))) := by
  let g : UnitAddTorus (Fin d) → E := f ∘ (torusEquivUnitAddTorus d).symm
  let e : Torus d ≃ᵐ UnitAddTorus (Fin d) :=
    (torusEquivUnitAddTorus d).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e (torusMeasure d) volume :=
    measurePreserving_torusEquivUnitAddTorus d
  have h1 : ∫ θ, f θ ∂torusMeasure d = ∫ u : UnitAddTorus (Fin d), g u := by
    rw [← hmp.integral_comp' g]
    exact integral_congr_ae (.of_forall fun θ ↦ by
      change f θ = f ((torusEquivUnitAddTorus d).symm (torusEquivUnitAddTorus d θ))
      rw [ContinuousAddEquiv.symm_apply_apply])
  have hpre : ∫ u : UnitAddTorus (Fin d), g u =
      ∫ x in {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Ioc (a / (2 * Real.pi))
        (a / (2 * Real.pi) + 1)}, g (fun i ↦ (x i : UnitAddCircle)) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact UnitAddTorus.integral_preimage g (fun _ : Fin d ↦ a / (2 * Real.pi))
  rw [h1, hpre]
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  have h2pi_ne : 2 * Real.pi ≠ 0 := h2pi_pos.ne'
  have hsmul : ∫ x : Fin d → ℝ,
        (Set.univ.pi fun _ : Fin d ↦
          Set.Ioc (a / (2 * Real.pi)) (a / (2 * Real.pi) + 1)).indicator
          (fun x ↦ g (fun i ↦ (x i : UnitAddCircle))) x =
      |(2 * Real.pi) ^ d|⁻¹ •
        ∫ y : Fin d → ℝ,
          (Set.univ.pi fun _ : Fin d ↦
            Set.Ioc (a / (2 * Real.pi)) (a / (2 * Real.pi) + 1)).indicator
            (fun x ↦ g (fun i ↦ (x i : UnitAddCircle))) ((2 * Real.pi)⁻¹ • y) := by
    have hs := Measure.integral_comp_smul (μ := (volume : Measure (Fin d → ℝ)))
      ((Set.univ.pi fun _ : Fin d ↦
        Set.Ioc (a / (2 * Real.pi)) (a / (2 * Real.pi) + 1)).indicator
        (fun x : Fin d → ℝ ↦ g (fun i ↦ (x i : UnitAddCircle)))) (2 * Real.pi)⁻¹
    rw [Module.finrank_fin_fun, inv_pow, inv_inv] at hs
    have habs_ne : |(2 * Real.pi) ^ d| ≠ 0 := (abs_pos.mpr (pow_pos h2pi_pos d).ne').ne'
    simpa [inv_smul_smul₀ habs_ne] using congrArg (|(2 * Real.pi) ^ d|⁻¹ • ·) hs.symm
  have hset_eq : {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Ioc (a / (2 * Real.pi))
      (a / (2 * Real.pi) + 1)} =
      Set.univ.pi fun _ : Fin d ↦ Set.Ioc (a / (2 * Real.pi)) (a / (2 * Real.pi) + 1) := by
    ext x; simp
  rw [hset_eq, ← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc), hsmul,
    abs_of_pos (pow_pos h2pi_pos d), zpow_neg, zpow_natCast,
    ← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)]
  congr 1
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hmem : ((2 * Real.pi)⁻¹ • y ∈ Set.univ.pi fun _ : Fin d ↦
      Set.Ioc (a / (2 * Real.pi)) (a / (2 * Real.pi) + 1)) ↔
      y ∈ Set.univ.pi fun _ : Fin d ↦ Set.Ioc a (a + 2 * Real.pi) := by
    simp only [Set.mem_univ_pi, Set.mem_Ioc, Pi.smul_apply, smul_eq_mul]
    refine forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
    · have := mul_lt_mul_of_pos_right h1 h2pi_pos
      rwa [div_mul_cancel₀ _ h2pi_ne, mul_comm (2 * Real.pi)⁻¹, mul_assoc,
        inv_mul_cancel₀ h2pi_ne, mul_one] at this
    · have := mul_le_mul_of_nonneg_right h2 h2pi_pos.le
      rwa [add_mul, div_mul_cancel₀ _ h2pi_ne, one_mul, mul_comm (2 * Real.pi)⁻¹, mul_assoc,
        inv_mul_cancel₀ h2pi_ne, mul_one] at this
    · rw [div_eq_inv_mul, mul_lt_mul_iff_right₀ (inv_pos.mpr h2pi_pos)]; exact h1
    · have hrew : a / (2 * Real.pi) + 1 = (2 * Real.pi)⁻¹ * (a + 2 * Real.pi) := by
        field_simp [h2pi_ne]
      rw [hrew, mul_le_mul_iff_right₀ (inv_pos.mpr h2pi_pos)]; exact h2
  by_cases hy : y ∈ Set.univ.pi fun _ : Fin d ↦ Set.Ioc a (a + 2 * Real.pi)
  · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy]
    dsimp only [g, Function.comp_apply]
    congr 1; funext i
    rw [torusEquivUnitAddTorus_symm_apply]
    have hsymm := AddCircle.equivAddCircle_symm_apply_mk (2 * Real.pi) 1 h2pi_ne one_ne_zero
      ((2 * Real.pi)⁻¹ * y i)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hsymm]; congr 1; field_simp [h2pi_ne]
  · rw [Set.indicator_of_notMem (mt hmem.mp hy), Set.indicator_of_notMem hy]

/-- The $\alpha$-th Fourier coefficient of `f : Torus d → E` with respect to `torusMeasure d`. -/
@[expose]
noncomputable def torusFourierCoeff {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : Torus d → E) (α : Fin d → ℤ) : E :=
  ∫ θ, torusChar (-α) θ • f θ ∂torusMeasure d

/-- Definitional unfolding of `torusFourierCoeff`. -/
theorem torusFourierCoeff_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : Torus d → E) (α : Fin d → ℤ) :
    torusFourierCoeff f α = ∫ θ, torusChar (-α) θ • f θ ∂torusMeasure d := rfl

/-- `torusFourierCoeff` agrees with Mathlib's `UnitAddTorus.mFourierCoeff` under
`torusEquivUnitAddTorus d`. -/
theorem torusFourierCoeff_eq_mFourierCoeff {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : Torus d → E) (α : Fin d → ℤ) :
    torusFourierCoeff f α =
      UnitAddTorus.mFourierCoeff (f ∘ (torusEquivUnitAddTorus d).symm) α := by
  rw [torusFourierCoeff_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  let e : Torus d ≃ᵐ UnitAddTorus (Fin d) :=
    (torusEquivUnitAddTorus d).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e (torusMeasure d) volume :=
    measurePreserving_torusEquivUnitAddTorus d
  rw [← hmp.integral_comp' (g := fun u : UnitAddTorus (Fin d) ↦
    UnitAddTorus.mFourier (-α) u • (f ∘ (torusEquivUnitAddTorus d).symm) u)]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  change torusChar (-α) θ • f θ =
    UnitAddTorus.mFourier (-α) (torusEquivUnitAddTorus d θ) •
      f ((torusEquivUnitAddTorus d).symm (torusEquivUnitAddTorus d θ))
  rw [mFourier_torusEquivUnitAddTorus, ContinuousAddEquiv.symm_apply_apply]

/-- Orthogonality of Fourier characters on `Torus d`. -/
theorem torusFourierCoeff_torusChar {d : ℕ} (α β : Fin d → ℤ) :
    torusFourierCoeff (fun θ ↦ torusChar β θ) α = if α = β then 1 else 0 := by
  rw [torusFourierCoeff_def]
  have hrew : (fun θ ↦ torusChar (-α) θ • torusChar β θ) = fun θ ↦ torusChar (β - α) θ := by
    funext θ; rw [smul_eq_mul, ← torusChar_add, sub_eq_add_neg, add_comm]
  rw [hrew]
  split_ifs with h
  · subst h; simp [sub_self]
  · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, β i - α i ≠ 0 := by
      by_contra hall; push Not at hall
      exact h (funext fun i ↦ (sub_eq_zero.mp (hall i)).symm)
    rw [torusChar_def, torusMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have horth := (orthonormal_iff_ite.mp
      (orthonormal_fourier (T := 2 * Real.pi))) (0 : ℤ) (β i₀ - α i₀)
    have hne0 : (0 : ℤ) ≠ β i₀ - α i₀ := Ne.symm hi₀
    simp only [hne0, ↓reduceIte, ContinuousMap.inner_toLp, fourier_zero, map_one] at horth
    simpa [Pi.sub_apply] using horth

/-- Counterexample witnessing that integrating against $+i\alpha\cdot y$ rather than
$-i\alpha\cdot y$ fails to recover the `(1)`-st Fourier coefficient of $f(\theta) = e^{i \theta_0}$
on $\mathbb{T}^1$. -/
theorem fourier_coeff_positive_exponent_sign_counterexample :
    ∫ y : Torus 1, torusChar (d := 1) (fun _ ↦ (1 : ℤ)) y *
      torusChar (d := 1) (fun _ ↦ (1 : ℤ)) y ∂torusMeasure 1 ≠ 1 := by
  have h : ∫ y : Torus 1, torusChar (d := 1) (fun _ ↦ (1 : ℤ)) y *
      torusChar (d := 1) (fun _ ↦ (1 : ℤ)) y ∂torusMeasure 1 =
      torusFourierCoeff (d := 1) (fun y : Torus 1 ↦ torusChar (d := 1) (fun _ ↦ (1 : ℤ)) y)
        (fun _ ↦ (-1 : ℤ)) := by
    rw [torusFourierCoeff_def]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hneg : -(fun _ : Fin 1 ↦ (-1 : ℤ)) = fun _ ↦ (1 : ℤ) := by ext; simp
    dsimp only
    rw [hneg, smul_eq_mul]
  rw [h, torusFourierCoeff_torusChar]
  have hne : (fun _ : Fin 1 ↦ (-1 : ℤ)) ≠ fun _ ↦ (1 : ℤ) := fun heq ↦ by
    have := congrFun heq 0; norm_num at this
  simp [hne]

/-- Pointwise convergence of the Fourier series of a continuous function `f : Torus d → ℂ` with
summable Fourier coefficients. -/
theorem hasSum_torusFourier_of_summable {d : ℕ} {f : Torus d → ℂ} (hf : Continuous f)
    (hsum : Summable (torusFourierCoeff f)) (θ : Torus d) :
    HasSum (fun α : Fin d → ℤ ↦ torusFourierCoeff f α * torusChar α θ) (f θ) := by
  let g : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨f ∘ (torusEquivUnitAddTorus d).symm, hf.comp (torusEquivUnitAddTorus d).symm.continuous⟩
  have hg_coeff : UnitAddTorus.mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) =
      torusFourierCoeff f := funext fun α ↦ (torusFourierCoeff_eq_mFourierCoeff f α).symm
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (hg_coeff.symm ▸ hsum) (torusEquivUnitAddTorus d θ)
  have hfn : (fun α : Fin d → ℤ ↦ UnitAddTorus.mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) α •
      UnitAddTorus.mFourier α (torusEquivUnitAddTorus d θ)) =
      fun α ↦ torusFourierCoeff f α * torusChar α θ := by
    funext α; rw [hg_coeff, mFourier_torusEquivUnitAddTorus, smul_eq_mul]
  have hval : g (torusEquivUnitAddTorus d θ) = f θ := by simp [g]
  rwa [hfn, hval] at h

/-- Uniqueness of Fourier coefficients for continuous functions on `Torus d`. -/
theorem eq_zero_of_forall_torusFourierCoeff_eq_zero {d : ℕ} {f : Torus d → ℂ} (hf : Continuous f)
    (hzero : ∀ α : Fin d → ℤ, torusFourierCoeff f α = 0) : f = 0 := by
  funext θ
  have hsum : Summable (torusFourierCoeff f) := by
    rw [show torusFourierCoeff f = 0 from funext hzero]; exact summable_zero
  exact (hasSum_torusFourier_of_summable hf hsum θ).unique (by simp [hzero])

/-- The $\alpha$-th Fourier coefficient of a real-valued function `f : Torus d → ℝ`, computed as
the complex Fourier coefficient of `θ ↦ (f θ : ℂ)`. -/
@[expose] noncomputable def torusFourierCoeffReal {d : ℕ} (f : Torus d → ℝ) (α : Fin d → ℤ) : ℂ :=
  torusFourierCoeff (fun θ ↦ (f θ : ℂ)) α

/-- Definitional unfolding of `torusFourierCoeffReal`. -/
theorem torusFourierCoeffReal_def {d : ℕ} (f : Torus d → ℝ) (α : Fin d → ℤ) :
    torusFourierCoeffReal f α = ∫ θ, torusChar (-α) θ * (f θ : ℂ) ∂torusMeasure d := rfl

/-- Hermitian symmetry of Fourier coefficients of a real-valued function on `Torus d`. -/
theorem torusFourierCoeffReal_neg {d : ℕ} (f : Torus d → ℝ) (α : Fin d → ℤ) :
    torusFourierCoeffReal f (-α) = conj (torusFourierCoeffReal f α) := by
  rw [torusFourierCoeffReal_def, torusFourierCoeffReal_def]
  have hconj := Complex.conjCLE.integral_comp_comm
    (μ := torusMeasure d) (fun θ : Torus d ↦ torusChar (-α) θ * (f θ : ℂ))
  change _ = Complex.conjCLE (∫ θ, torusChar (-α) θ * (f θ : ℂ) ∂torusMeasure d)
  rw [← hconj]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  change torusChar (- -α) θ * (f θ : ℂ) = conj (torusChar (-α) θ * (f θ : ℂ))
  rw [map_mul, Complex.conj_ofReal, ← torusChar_neg]

/-! ### 3. $\ell^1$-norm, spheres, balls, cardinalities $N_d(n)$, and $\ell^1$-invariance -/

/-- The $\ell^1$-norm $|\alpha|_1 = \sum_{i=1}^d |\alpha_i|$ of a multi-index
$\alpha \in \mathbb{Z}^d$. -/
@[expose] def l1Norm {d : ℕ} (α : Fin d → ℤ) : ℕ := ∑ i : Fin d, (α i).natAbs

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def {d : ℕ} (α : Fin d → ℤ) : l1Norm α = ∑ i : Fin d, (α i).natAbs := rfl

@[simp, grind =]
theorem l1Norm_zero {d : ℕ} : l1Norm (0 : Fin d → ℤ) = 0 := by simp [l1Norm_def]

@[simp, grind =]
theorem l1Norm_neg {d : ℕ} (α : Fin d → ℤ) : l1Norm (-α) = l1Norm α := by simp [l1Norm_def]

/-- `l1Norm α = 0` iff `α = 0`. -/
theorem l1Norm_eq_zero_iff {d : ℕ} {α : Fin d → ℤ} : l1Norm α = 0 ↔ α = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff]
  exact ⟨fun h ↦ funext fun i ↦ Int.natAbs_eq_zero.mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ by simp [h]⟩

/-- Each coordinate's `natAbs` is bounded by `l1Norm α`. -/
theorem natAbs_le_l1Norm {d : ℕ} (α : Fin d → ℤ) (i : Fin d) : (α i).natAbs ≤ l1Norm α :=
  Finset.single_le_sum (f := fun j ↦ (α j).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The $\ell^1$-ball $\{\alpha \in \mathbb{Z}^d : |\alpha|_1 \le n\}$ as a `Finset`. -/
@[expose] def l1Ball (d n : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun α ↦ l1Norm α ≤ n

/-- The $\ell^1$-sphere $\{\alpha \in \mathbb{Z}^d : |\alpha|_1 = n\}$ as a `Finset`. -/
@[expose] def l1Sphere (d n : ℕ) : Finset (Fin d → ℤ) := (l1Ball d n).filter fun α ↦ l1Norm α = n

@[simp, grind =]
theorem mem_l1Ball_iff {d n : ℕ} {α : Fin d → ℤ} : α ∈ l1Ball d n ↔ l1Norm α ≤ n := by
  simp only [l1Ball, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h i
  have hi : (α i).natAbs ≤ n := (natAbs_le_l1Norm α i).trans h
  exact abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hi)

@[simp, grind =]
theorem mem_l1Sphere_iff {d n : ℕ} {α : Fin d → ℤ} : α ∈ l1Sphere d n ↔ l1Norm α = n := by
  simp only [l1Sphere, Finset.mem_filter, mem_l1Ball_iff, and_iff_right_iff_imp]
  exact le_of_eq

@[simp, grind =]
theorem l1Sphere_zero (d : ℕ) : l1Sphere d 0 = {0} := by ext α; simp [l1Norm_eq_zero_iff]

/-- Decomposition of the $\ell^1$-ball into disjoint $\ell^1$-spheres. -/
theorem l1Ball_eq_biUnion_l1Sphere (d n : ℕ) :
    l1Ball d n = (Finset.range (n + 1)).biUnion (l1Sphere d) := by
  ext α
  simp only [mem_l1Ball_iff, Finset.mem_biUnion, Finset.mem_range, mem_l1Sphere_iff]
  exact ⟨fun h ↦ ⟨l1Norm α, Nat.lt_succ_of_le h, rfl⟩,
    fun ⟨k, hk, heq⟩ ↦ heq ▸ Nat.lt_succ_iff.mp hk⟩

private lemma l1Sphere_disjoint {d : ℕ} {i j : ℕ} (hij : i ≠ j) :
    Disjoint (l1Sphere d i) (l1Sphere d j) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    hij ((mem_l1Sphere_iff.mp h1).symm.trans (mem_l1Sphere_iff.mp h2))

/-- The cardinality $N_d(n) = \#\{\alpha \in \mathbb{Z}^d : |\alpha|_1 = n\}$ of the
$\ell^1$-sphere. -/
@[expose] def l1SphereCard (d n : ℕ) : ℕ := (l1Sphere d n).card

/-- Definitional unfolding of `l1SphereCard`. -/
theorem l1SphereCard_def (d n : ℕ) : l1SphereCard d n = (l1Sphere d n).card := rfl

@[simp, grind =]
theorem l1SphereCard_zero (d : ℕ) : l1SphereCard d 0 = 1 := by simp [l1SphereCard_def]

/-- Norm of the axis vector `(n, 0, ..., 0)` equals `n` for `1 ≤ d`. -/
theorem l1Norm_single_zero {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    l1Norm (fun i : Fin d ↦ if i.val = 0 then (n : ℤ) else 0) = n := by
  let i₀ : Fin d := ⟨0, hd⟩
  rw [l1Norm_def]
  have h : ∑ i : Fin d, (if i.val = 0 then (n : ℤ) else 0).natAbs =
      ∑ i : Fin d, if i = i₀ then n else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = i₀
    · subst hi; simp [i₀]
    · have hval : i.val ≠ 0 := fun hv ↦ hi (Fin.ext hv)
      simp [hi, hval]
  rw [h, Finset.sum_ite_eq']; simp

/-- For $d \ge 1$, every $\ell^1$-sphere in $\mathbb{Z}^d$ is nonempty. -/
theorem l1SphereCard_pos {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : 0 < l1SphereCard d n := by
  rw [l1SphereCard_def, Finset.card_pos]
  exact ⟨fun i ↦ if i.val = 0 then (n : ℤ) else 0,
    mem_l1Sphere_iff.mpr (l1Norm_single_zero hd n)⟩

private lemma l1SphereCard_succ_step (d n : ℕ) :
    l1SphereCard (d + 1) (n + 1) =
      l1SphereCard (d + 1) n + l1SphereCard d (n + 1) + l1SphereCard d n := by
  have hsucc (m : ℕ) : l1SphereCard (d + 1) m =
      ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), l1SphereCard d (m - k.natAbs) := by
    simp only [l1SphereCard_def]
    have hmaps : ∀ α ∈ l1Sphere (d + 1) m, α (Fin.last d) ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      intro α hα
      have hi : (α (Fin.last d)).natAbs ≤ m :=
        mem_l1Sphere_iff.mp hα ▸ natAbs_le_l1Norm α (Fin.last d)
      exact Finset.mem_Icc.mpr (abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hi))
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k.natAbs ≤ m := by
      have habs : |k| ≤ (m : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
      rw [← Int.natCast_natAbs] at habs; exact_mod_cast habs
    refine Finset.card_bij (fun α _ ↦ Fin.init α) ?_ ?_ ?_
    · intro α hα
      simp only [Finset.mem_filter, mem_l1Sphere_iff] at hα
      rw [mem_l1Sphere_iff, l1Norm_def]
      have hsp : l1Norm α = (∑ i : Fin d, (Fin.init α i).natAbs) + (α (Fin.last d)).natAbs := by
        rw [l1Norm_def, Fin.sum_univ_castSucc]; rfl
      have : (∑ i : Fin d, (Fin.init α i).natAbs) + k.natAbs = m := by
        simpa [hα.2] using hsp.symm.trans hα.1
      omega
    · intro α₁ hα₁ α₂ hα₂ hinit
      simp only [Finset.mem_filter] at hα₁ hα₂
      exact funext fun i ↦ Fin.lastCases (hα₁.2.trans hα₂.2.symm) (fun j ↦ congrFun hinit j) i
    · intro β hβ
      refine ⟨Fin.snoc β k, ?_, Fin.init_snoc _ _⟩
      simp only [Finset.mem_filter, mem_l1Sphere_iff, Fin.snoc_last, and_true]
      rw [l1Norm_def, Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
      change l1Norm β + k.natAbs = m
      have := mem_l1Sphere_iff.mp hβ; omega
  have hIcc (m : ℕ) (g : ℕ → ℕ) :
      ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g k.natAbs =
        g 0 + 2 * ∑ j ∈ Finset.Icc 1 m, g j := by
    induction m with
    | zero => simp
    | succ r ih =>
      have hs : Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ) =
          insert (-((r + 1 : ℕ) : ℤ))
            (insert ((r + 1 : ℕ) : ℤ) (Finset.Icc (-(r : ℤ)) r)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h1 : -((r + 1 : ℕ) : ℤ) ∉
          insert ((r + 1 : ℕ) : ℤ) (Finset.Icc (-(r : ℤ)) r) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have h2 : ((r + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(r : ℤ)) r := by
        simp only [Finset.mem_Icc]; omega
      have h3 : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert h1, Finset.sum_insert h2, ih, Int.natAbs_neg, Int.natAbs_natCast,
        h3, Finset.sum_insert (by simp)]
      ring
  have hrange (m : ℕ) : l1SphereCard (d + 1) m =
      l1SphereCard d m + 2 * ∑ r ∈ Finset.range m, l1SphereCard d r := by
    rw [hsucc, hIcc m (fun r ↦ l1SphereCard d (m - r))]
    simp only [Nat.sub_zero]
    congr 2
    refine Finset.sum_bij (fun j _ ↦ m - j)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun r hr ↦ ⟨m - r,
        Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hr; omega, by omega⟩,
        by rw [Finset.mem_range] at hr; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hrange (n + 1), hrange n, Finset.sum_range_succ]; ring

/-- For $n \ge 1$, the 1D $\ell^1$-sphere cardinality is $N_1(n) = 2$. -/
theorem l1SphereCard_one_eq {n : ℕ} (hn : 1 ≤ n) : l1SphereCard 1 n = 2 := by
  have h0 (m : ℕ) (hm : 1 ≤ m) : l1SphereCard 0 m = 0 := by
    rw [l1SphereCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro α hα; rw [mem_l1Sphere_iff, l1Norm_def, Finset.univ_eq_empty, Finset.sum_empty] at hα
    omega
  induction n with
  | zero => omega
  | succ m ih =>
    rw [l1SphereCard_succ_step, h0 (m + 1) (by omega)]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [ih (by omega), h0 m (by omega)]

/-- For $n \ge 1$, the 2D $\ell^1$-sphere cardinality is $N_2(n) = 4n$. -/
theorem l1SphereCard_two_eq {n : ℕ} (hn : 1 ≤ n) : l1SphereCard 2 n = 4 * n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [l1SphereCard_succ_step, l1SphereCard_one_eq (by omega)]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [ih (by omega), l1SphereCard_one_eq (by omega)]; ring

/-- For $n \ge 1$, the 3D $\ell^1$-sphere cardinality is $N_3(n) = 4n^2 + 2$. -/
theorem l1SphereCard_three_eq {n : ℕ} (hn : 1 ≤ n) : l1SphereCard 3 n = 4 * n ^ 2 + 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [l1SphereCard_succ_step, l1SphereCard_two_eq (by omega)]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [ih (by omega), l1SphereCard_two_eq (by omega)]; ring

/-- For $n \ge 1$, the 4D $\ell^1$-sphere cardinality is
$N_4(n) = \frac{8}{3} n (n^2 + 2)$. -/
theorem l1SphereCard_four_eq {n : ℕ} (hn : 1 ≤ n) :
    (l1SphereCard 4 n : ℝ) = (8 / 3 : ℝ) * n * (n ^ 2 + 2) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [l1SphereCard_succ_step]
    push_cast
    rw [l1SphereCard_three_eq (by omega)]
    by_cases hm : m = 0
    · subst hm; simp; norm_num
    · rw [ih (by omega), l1SphereCard_three_eq (by omega)]; push_cast; ring

/-- At $n = 0$, the $\ell^1$-sphere cardinality $N_2(0) = 1$ does not equal $4 \cdot 0 = 0$. -/
theorem l1SphereCard_two_zero_ne_paper : l1SphereCard 2 0 ≠ 4 * 0 := by simp

/-- At $n = 1$, the $\ell^1$-sphere cardinality $N_3(1) = 6$ differs from $2 \cdot 1^2 + 1 = 3$. -/
theorem l1SphereCard_three_one_ne_paper : l1SphereCard 3 1 ≠ 2 * 1 ^ 2 + 1 := by
  rw [l1SphereCard_three_eq le_rfl]; norm_num

/-- At $n = 1$, the $\ell^1$-sphere cardinality $N_4(1) = 8$ does not equal
$\frac{4}{9} \cdot 1 \cdot (1^2 + 2) = \frac{4}{3}$. -/
theorem l1SphereCard_four_one_ne_paper :
    (l1SphereCard 4 1 : ℝ) ≠ (4 / 9 : ℝ) * 1 * (1 ^ 2 + 2) := by
  rw [l1SphereCard_four_eq le_rfl]; norm_num

/-- Restricting $\alpha$ to the nonnegative orthant $\mathbb{N}_0^d$ strictly undercounts
`l1SphereCard`: for $d = 2, n = 1$, $\#\{\alpha \in \mathbb{N}_0^2 : |\alpha| = 1\} = 2 \ne 4 =
N_2(1)$. -/
theorem nonneg_orthant_sphere_card_ne_l1SphereCard :
    ((l1Sphere 2 1).filter (fun α : Fin 2 → ℤ ↦ ∀ i, 0 ≤ α i)).card ≠ l1SphereCard 2 1 := by
  rw [l1SphereCard_two_eq le_rfl]
  have hsub : (l1Sphere 2 1).filter (fun α : Fin 2 → ℤ ↦ ∀ i, 0 ≤ α i) = {![1, 0], ![0, 1]} := by
    ext α
    simp only [Finset.mem_filter, mem_l1Sphere_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hnorm, hnn⟩
      rw [l1Norm_def, Fin.sum_univ_two] at hnorm
      have h0 := hnn 0; have h1 := hnn 1
      have ha0 : α 0 = (α 0).natAbs := (Int.natAbs_of_nonneg h0).symm
      have ha1 : α 1 = (α 1).natAbs := (Int.natAbs_of_nonneg h1).symm
      rcases (show ((α 0).natAbs = 1 ∧ (α 1).natAbs = 0) ∨
          ((α 0).natAbs = 0 ∧ (α 1).natAbs = 1) by omega) with ⟨c0, c1⟩ | ⟨c0, c1⟩
      · left; ext i; fin_cases i
        · change α 0 = 1; rw [ha0, c0]; rfl
        · change α 1 = 0; rw [ha1, c1]; rfl
      · right; ext i; fin_cases i
        · change α 0 = 0; rw [ha0, c0]; rfl
        · change α 1 = 1; rw [ha1, c1]; rfl
    · rintro (rfl | rfl) <;>
        exact ⟨by simp [l1Norm_def, Fin.sum_univ_two], fun i ↦ by fin_cases i <;> simp⟩
  rw [hsub, Finset.card_pair (fun h ↦ by have := congrFun h 0; norm_num at this)]
  norm_num

/-- A real-valued function $f : \mathbb{T}^d \to \mathbb{R}$ is **$\ell^1$-invariant** if its
Fourier coefficients depend only on the $\ell^1$-norm $|\alpha|_1$. -/
@[expose] def IsL1Invariant {d : ℕ} (f : Torus d → ℝ) : Prop :=
  ∀ α β : Fin d → ℤ, l1Norm α = l1Norm β →
    torusFourierCoeffReal f α = torusFourierCoeffReal f β

/-- Definitional characterization of `IsL1Invariant`. -/
@[grind =]
theorem isL1Invariant_iff {d : ℕ} (f : Torus d → ℝ) :
    IsL1Invariant f ↔ ∀ α β : Fin d → ℤ, l1Norm α = l1Norm β →
      torusFourierCoeffReal f α = torusFourierCoeffReal f β := Iff.rfl

/-- The radial $\ell^1$-Fourier coefficient $\hat{f}_n$ of $f : \mathbb{T}^d \to \mathbb{R}$,
evaluated at the canonical representative $(n, 0, \dots, 0)$ for $d \ge 1$. -/
@[expose] noncomputable def l1FourierCoeff {d : ℕ} (f : Torus d → ℝ) (n : ℕ) : ℂ :=
  if _ : d = 0 then if n = 0 then torusFourierCoeffReal f 0 else 0
  else torusFourierCoeffReal f (fun i ↦ if i.val = 0 then (n : ℤ) else 0)

/-- Definitional unfolding of `l1FourierCoeff`. -/
theorem l1FourierCoeff_def {d : ℕ} (f : Torus d → ℝ) (n : ℕ) :
    l1FourierCoeff f n =
      if _ : d = 0 then if n = 0 then torusFourierCoeffReal f 0 else 0
      else torusFourierCoeffReal f (fun i ↦ if i.val = 0 then (n : ℤ) else 0) := rfl

/-- For an $\ell^1$-invariant function on $\mathbb{T}^d$ with $d \ge 1$, every Fourier coefficient
$\hat{f}_\alpha$ equals `l1FourierCoeff f (l1Norm α)`. -/
theorem IsL1Invariant.torusFourierCoeffReal_eq {d : ℕ} (hd : 1 ≤ d) {f : Torus d → ℝ}
    (hf : IsL1Invariant f) (α : Fin d → ℤ) :
    torusFourierCoeffReal f α = l1FourierCoeff f (l1Norm α) := by
  have hd0 : d ≠ 0 := by omega
  simp only [l1FourierCoeff_def, hd0, ↓reduceDIte]
  exact hf α _ (l1Norm_single_zero hd (l1Norm α)).symm

/-- Every Fourier coefficient of a real-valued $\ell^1$-invariant function has zero imaginary
part. -/
theorem IsL1Invariant.torusFourierCoeffReal_im_eq_zero {d : ℕ} {f : Torus d → ℝ}
    (hf : IsL1Invariant f) (α : Fin d → ℤ) : (torusFourierCoeffReal f α).im = 0 :=
  Complex.conj_eq_iff_im.mp (by rw [← torusFourierCoeffReal_neg]; exact hf (-α) α (l1Norm_neg α))

/-- Every radial Fourier coefficient `l1FourierCoeff f n` of an $\ell^1$-invariant function has
zero imaginary part. -/
theorem IsL1Invariant.l1FourierCoeff_im_eq_zero {d : ℕ} {f : Torus d → ℝ}
    (hf : IsL1Invariant f) (n : ℕ) : (l1FourierCoeff f n).im = 0 := by
  rw [l1FourierCoeff_def]
  split_ifs
  · exact hf.torusFourierCoeffReal_im_eq_zero 0
  · simp
  · exact hf.torusFourierCoeffReal_im_eq_zero _

/-- The $\ell^1$-shell trigonometric polynomial $E_n(\theta) = \sum_{|\alpha|_1 = n}
e^{i \alpha \cdot \theta}$, which is real-valued by negation symmetry. -/
@[expose] noncomputable def l1ShellSum (d n : ℕ) (θ : Torus d) : ℝ :=
  (∑ α ∈ l1Sphere d n, torusChar α θ).re

/-- Definitional unfolding of `l1ShellSum`. -/
theorem l1ShellSum_def (d n : ℕ) (θ : Torus d) :
    l1ShellSum d n θ = (∑ α ∈ l1Sphere d n, torusChar α θ).re := rfl

/-- The complex exponential sum over the $\ell^1$-sphere is real and equals `l1ShellSum d n θ`. -/
theorem sum_l1Sphere_torusChar_eq_ofReal (d n : ℕ) (θ : Torus d) :
    ∑ α ∈ l1Sphere d n, torusChar α θ = (l1ShellSum d n θ : ℂ) := by
  have hconj : conj (∑ α ∈ l1Sphere d n, torusChar α θ) = ∑ α ∈ l1Sphere d n, torusChar α θ := by
    rw [map_sum]
    refine Finset.sum_bij (fun α _ ↦ -α)
      (fun α hα ↦ mem_l1Sphere_iff.mpr (by rw [l1Norm_neg]; exact mem_l1Sphere_iff.mp hα))
      (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun β hβ ↦
        ⟨-β, mem_l1Sphere_iff.mpr (by rw [l1Norm_neg]; exact mem_l1Sphere_iff.mp hβ), neg_neg β⟩)
      (fun α _ ↦ (torusChar_neg α θ).symm)
  rw [l1ShellSum_def]
  exact (Complex.conj_eq_iff_re.mp hconj).symm

/-- `l1ShellSum d n` is continuous on `Torus d`. -/
@[continuity, fun_prop]
theorem continuous_l1ShellSum (d n : ℕ) : Continuous (l1ShellSum d n) := by
  unfold l1ShellSum; fun_prop

/-- Evaluating $E_n$ at $0$ gives the sphere cardinality $N_d(n)$. -/
@[simp, grind =]
theorem l1ShellSum_zero_apply (d n : ℕ) : l1ShellSum d n 0 = (l1SphereCard d n : ℝ) := by
  rw [l1ShellSum_def, l1SphereCard_def]; simp

@[simp, grind =]
theorem l1ShellSum_zero_index (d : ℕ) (θ : Torus d) : l1ShellSum d 0 θ = 1 := by
  rw [l1ShellSum_def, l1Sphere_zero]; simp

/-- Pointwise bound $|E_n(\theta)| \le N_d(n)$. -/
theorem abs_l1ShellSum_le (d n : ℕ) (θ : Torus d) :
    |l1ShellSum d n θ| ≤ (l1SphereCard d n : ℝ) := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← sum_l1Sphere_torusChar_eq_ofReal, l1SphereCard_def]
  exact (norm_sum_le _ _).trans (by simp)

/-- The $\ell^1$-Dirichlet kernel $D_{n,d}(\theta) = \sum_{|\alpha|_1 \le n}
e^{i \alpha \cdot \theta} = \sum_{k=0}^n E_k(\theta)$. -/
@[expose] noncomputable def l1DirichletKernel (d n : ℕ) (θ : Torus d) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), l1ShellSum d k θ

/-- Definitional unfolding of `l1DirichletKernel`. -/
theorem l1DirichletKernel_def (d n : ℕ) (θ : Torus d) :
    l1DirichletKernel d n θ = ∑ k ∈ Finset.range (n + 1), l1ShellSum d k θ := rfl

/-- The complex exponential sum over the $\ell^1$-ball equals `l1DirichletKernel d n θ`. -/
theorem sum_l1Ball_torusChar_eq_ofReal (d n : ℕ) (θ : Torus d) :
    ∑ α ∈ l1Ball d n, torusChar α θ = (l1DirichletKernel d n θ : ℂ) := by
  rw [l1Ball_eq_biUnion_l1Sphere,
    Finset.sum_biUnion (fun _ _ _ _ hij ↦ l1Sphere_disjoint hij),
    l1DirichletKernel_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun k _ ↦ sum_l1Sphere_torusChar_eq_ofReal d k θ

/-- For $n \ge 1$, $E_n(\theta) = D_{n,d}(\theta) - D_{n-1,d}(\theta)$. -/
theorem l1ShellSum_eq_dirichlet_sub (d : ℕ) {n : ℕ} (hn : 1 ≤ n) (θ : Torus d) :
    l1ShellSum d n θ = l1DirichletKernel d n θ - l1DirichletKernel d (n - 1) θ := by
  cases n with
  | zero => omega
  | succ m =>
    rw [l1DirichletKernel_def, l1DirichletKernel_def, Nat.add_sub_cancel,
      Finset.sum_range_succ]; ring

/-- The $\ell^1$-Fourier partial sum $S_n^{(1)} f(\theta) = \sum_{|\alpha|_1 \le n}
\hat{f}_\alpha e^{i \alpha \cdot \theta}$. -/
@[expose] noncomputable def l1PartialSum (d n : ℕ) (f : Torus d → ℝ) (θ : Torus d) : ℂ :=
  ∑ α ∈ l1Ball d n, torusFourierCoeffReal f α * torusChar α θ

/-- Definitional unfolding of `l1PartialSum`. -/
theorem l1PartialSum_def (d n : ℕ) (f : Torus d → ℝ) (θ : Torus d) :
    l1PartialSum d n f θ = ∑ α ∈ l1Ball d n, torusFourierCoeffReal f α * torusChar α θ := rfl

/-- Convolution representation $S_n^{(1)} f(\theta) = \int_{\mathbb{T}^d} f(\varphi)
D_{n,d}(\theta - \varphi)\,d\mu(\varphi)$ for integrable $f$. -/
theorem l1PartialSum_eq_conv {d : ℕ} (n : ℕ) {f : Torus d → ℝ}
    (hf : Integrable f (torusMeasure d)) (θ : Torus d) :
    l1PartialSum d n f θ =
      ∫ φ, (f φ : ℂ) * (l1DirichletKernel d n (θ - φ) : ℂ) ∂torusMeasure d := by
  have hint (α : Fin d → ℤ) :
      Integrable (fun φ : Torus d ↦ (f φ : ℂ) * torusChar α (θ - φ)) (torusMeasure d) := by
    have hmul : Integrable (fun φ : Torus d ↦ torusChar α (θ - φ) * (f φ : ℂ)) (torusMeasure d) :=
      hf.ofReal.bdd_mul
        ((torusChar α).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (c := 1) (.of_forall fun _ ↦ by simp)
    simpa [mul_comm] using hmul
  rw [l1PartialSum_def]
  have hterm (α : Fin d → ℤ) :
      torusFourierCoeffReal f α * torusChar α θ =
        ∫ φ, (f φ : ℂ) * torusChar α (θ - φ) ∂torusMeasure d := by
    rw [torusFourierCoeffReal_def, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun φ ↦ ?_)
    dsimp only
    rw [torusChar_apply_sub, torusChar_neg]; ring
  simp_rw [hterm]
  rw [← integral_finsetSum _ fun α _ ↦ hint α]
  refine integral_congr_ae (.of_forall fun φ ↦ ?_)
  dsimp only
  rw [← Finset.mul_sum, sum_l1Ball_torusChar_eq_ofReal]

/-- For an $\ell^1$-invariant function $f$ on $\mathbb{T}^d$ ($d \ge 1$), the $\ell^1$-partial sum
equals $\sum_{k=0}^n \mathrm{Re}(\hat{f}_k) E_k(\theta)$. -/
theorem IsL1Invariant.l1PartialSum_eq_sum_l1ShellSum {d : ℕ} (hd : 1 ≤ d) {f : Torus d → ℝ}
    (hinv : IsL1Invariant f) (n : ℕ) (θ : Torus d) :
    l1PartialSum d n f θ =
      ((∑ k ∈ Finset.range (n + 1), (l1FourierCoeff f k).re * l1ShellSum d k θ : ℝ) : ℂ) := by
  rw [l1PartialSum_def, l1Ball_eq_biUnion_l1Sphere,
    Finset.sum_biUnion (fun _ _ _ _ hij ↦ l1Sphere_disjoint hij), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm (α : Fin d → ℤ) (hα : α ∈ l1Sphere d k) :
      torusFourierCoeffReal f α * torusChar α θ =
        (((l1FourierCoeff f k).re : ℂ) * torusChar α θ) := by
    rw [hinv.torusFourierCoeffReal_eq hd α, mem_l1Sphere_iff.mp hα]
    congr 1
    exact Complex.ext rfl (by simpa using hinv.l1FourierCoeff_im_eq_zero k)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_l1Sphere_torusChar_eq_ofReal,
    Complex.ofReal_mul]

/-- Pointwise $\ell^1$-summability of $f : \mathbb{T}^d \to \mathbb{R}$ at
$\theta \in \mathbb{T}^d$: the $\ell^1$-ball partial sums $S_n^{(1)} f(\theta)$ converge to
$f(\theta)$ as $n \to \infty$. -/
@[expose] def IsL1SummableAt {d : ℕ} (f : Torus d → ℝ) (θ : Torus d) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ l1PartialSum d n f θ) Filter.atTop (𝓝 (f θ : ℂ))

/-- Definitional characterization of `IsL1SummableAt`. -/
@[simp, grind =]
theorem isL1SummableAt_iff {d : ℕ} (f : Torus d → ℝ) (θ : Torus d) :
    IsL1SummableAt f θ ↔
      Filter.Tendsto (fun n : ℕ ↦ l1PartialSum d n f θ) Filter.atTop (𝓝 (f θ : ℂ)) := Iff.rfl

/-- If $f \in C(\mathbb{T}^d)$ ($d \ge 1$) is $\ell^1$-invariant and has summable Fourier
coefficients, then $f(\theta) = \sum_{n=0}^\infty \mathrm{Re}(\hat{f}_n) E_n(\theta)$ and $f$ is
$\ell^1$-summable at every $\theta \in \mathbb{T}^d$. -/
theorem IsL1Invariant.hasSum_l1ShellSum_of_summable {d : ℕ} (hd : 1 ≤ d) {f : Torus d → ℝ}
    (hf : Continuous f) (hinv : IsL1Invariant f) (hsum : Summable (torusFourierCoeffReal f))
    (θ : Torus d) :
    HasSum (fun n : ℕ ↦ (l1FourierCoeff f n).re * l1ShellSum d n θ) (f θ) ∧
      IsL1SummableAt f θ := by
  have hfC : Continuous fun x : Torus d ↦ (f x : ℂ) := Complex.continuous_ofReal.comp hf
  have htot := hasSum_torusFourier_of_summable hfC hsum θ
  have hcof : Tendsto (fun N : ℕ ↦ l1Ball d N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun s ↦
      ⟨s.sup l1Norm, fun N hN α hα ↦
        mem_l1Ball_iff.mpr ((Finset.le_sup (f := l1Norm) hα).trans hN)⟩
  have htend_ball : IsL1SummableAt f θ := by
    rw [isL1SummableAt_iff]
    exact htot.comp hcof
  have hsum_norm_tot : Summable (fun α : Fin d → ℤ ↦ ‖torusFourierCoeffReal f α‖) := hsum.norm
  have hsum_norm : Summable (fun n : ℕ ↦ ‖(l1FourierCoeff f n).re * l1ShellSum d n θ‖) := by
    refine summable_of_sum_le (c := ∑' α : Fin d → ℤ, ‖torusFourierCoeffReal f α‖)
      (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    calc ∑ n ∈ s, ‖(l1FourierCoeff f n).re * l1ShellSum d n θ‖
        ≤ ∑ n ∈ s, ‖l1FourierCoeff f n‖ * (l1SphereCard d n : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul (Complex.abs_re_le_norm _) (abs_l1ShellSum_le d n θ)
              (abs_nonneg _) (norm_nonneg _)
      _ = ∑ α ∈ s.biUnion (l1Sphere d), ‖torusFourierCoeffReal f α‖ := by
          rw [Finset.sum_biUnion (fun _ _ _ _ hij ↦ l1Sphere_disjoint hij)]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.sum_congr rfl (fun α hα ↦ by
              rw [hinv.torusFourierCoeffReal_eq hd α, mem_l1Sphere_iff.mp hα]),
            Finset.sum_const, nsmul_eq_mul, mul_comm, l1SphereCard_def]
      _ ≤ ∑' α : Fin d → ℤ, ‖torusFourierCoeffReal f α‖ :=
          hsum_norm_tot.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)
  refine ⟨(hasSum_iff_tendsto_nat_of_summable_norm hsum_norm).mpr ?_, htend_ball⟩
  have hre : Tendsto (fun N : ℕ ↦ (l1PartialSum d N f θ).re) atTop (𝓝 (f θ)) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp htend_ball
    rwa [Complex.ofReal_re] at h1
  have hrew (N : ℕ) : (l1PartialSum d N f θ).re =
      ∑ k ∈ Finset.range (N + 1), (l1FourierCoeff f k).re * l1ShellSum d k θ := by
    rw [hinv.l1PartialSum_eq_sum_l1ShellSum hd N θ, Complex.ofReal_re]
  simp_rw [hrew] at hre
  exact (tendsto_add_atTop_iff_nat 1).mp hre

/-- Fourier coefficients of the $\ell^1$-shell sum $E_n$: $\widehat{(E_n)}_\alpha = 1$ if
$|\alpha|_1 = n$ and $0$ otherwise. -/
theorem torusFourierCoeffReal_l1ShellSum (d n : ℕ) (α : Fin d → ℤ) :
    torusFourierCoeffReal (l1ShellSum d n) α = if l1Norm α = n then 1 else 0 := by
  rw [torusFourierCoeffReal_def]
  have hrew : (fun θ : Torus d ↦ torusChar (-α) θ * (l1ShellSum d n θ : ℂ)) =
      fun θ ↦ ∑ β ∈ l1Sphere d n, torusChar (-α) θ * torusChar β θ := by
    funext θ; rw [← sum_l1Sphere_torusChar_eq_ofReal, Finset.mul_sum]
  rw [hrew, integral_finsetSum]
  · have heach (β : Fin d → ℤ) :
        ∫ θ, torusChar (-α) θ * torusChar β θ ∂torusMeasure d = if α = β then 1 else 0 :=
      torusFourierCoeff_torusChar α β
    simp_rw [heach]
    by_cases h : l1Norm α = n
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβα; simp [Ne.symm hβα]
      · intro hnot; exact absurd (mem_l1Sphere_iff.mpr h) hnot
    · simp only [h, ↓reduceIte]
      exact Finset.sum_eq_zero fun β hβ ↦ by
        simp [show α ≠ β from fun heq ↦ h (heq ▸ mem_l1Sphere_iff.mp hβ)]
  · intro β _
    exact ((torusChar (-α)).continuous.mul
      (torusChar β).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Every $\ell^1$-shell sum $E_n$ is $\ell^1$-invariant. -/
theorem isL1Invariant_l1ShellSum (d n : ℕ) : IsL1Invariant (l1ShellSum d n) := fun α β h ↦ by
  rw [torusFourierCoeffReal_l1ShellSum, torusFourierCoeffReal_l1ShellSum, h]

/-! ### 4. Product Poisson kernel, eq. (2.10), orthogonality, and approximate identity -/

/-- The $d$-dimensional product Poisson kernel
$P_r(\theta) = \frac{(1 - r^2)^d}{\prod_{i=1}^d (1 - 2r\cos\theta_i + r^2)}$. -/
@[expose] noncomputable def poissonProd (d : ℕ) (r : ℝ) (θ : Torus d) : ℝ :=
  (1 - r ^ 2) ^ d / ∏ i : Fin d, (1 - 2 * r * cosCircle (θ i) + r ^ 2)

/-- Definitional unfolding of `poissonProd`. -/
theorem poissonProd_def (d : ℕ) (r : ℝ) (θ : Torus d) :
    poissonProd d r θ =
      (1 - r ^ 2) ^ d / ∏ i : Fin d, (1 - 2 * r * cosCircle (θ i) + r ^ 2) := rfl

/-- Strict positivity of each Poisson denominator factor for `0 ≤ r < 1`. -/
theorem one_sub_two_mul_cosCircle_add_sq_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (x : AddCircle (2 * Real.pi)) : 0 < 1 - 2 * r * cosCircle x + r ^ 2 := by
  have := (cosCircle_mem_Icc x).2
  nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]

/-- Nonnegativity of `poissonProd d r θ` for `0 ≤ r < 1`. -/
theorem poissonProd_nonneg (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : Torus d) :
    0 ≤ poissonProd d r θ :=
  div_nonneg (pow_nonneg (by nlinarith) d)
    (Finset.prod_pos fun i _ ↦ one_sub_two_mul_cosCircle_add_sq_pos hr0 hr1 (θ i)).le

/-- Continuity of `poissonProd d r` on `Torus d` for `0 ≤ r < 1`. -/
theorem continuous_poissonProd (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (poissonProd d r) := by
  unfold poissonProd
  exact continuous_const.div (by fun_prop) fun θ ↦ (Finset.prod_pos fun i _ ↦
    one_sub_two_mul_cosCircle_add_sq_pos hr0 hr1 (θ i)).ne'

/-- Sum of conjugate unit characters `e^{ix} + e^{-ix} = 2 cos x`. -/
theorem fourier_one_add_neg_one (x : AddCircle (2 * Real.pi)) :
    fourier (T := 2 * Real.pi) 1 x + fourier (T := 2 * Real.pi) (-1) x =
      (2 * cosCircle x : ℂ) := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    rw [fourier_coe_apply, fourier_coe_apply, cosCircle_coe, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * (t : ℂ) / (2 * (Real.pi : ℂ)) =
        (t : ℂ) * Complex.I := by push_cast; field_simp [hpi]
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * (-1 : ℤ) * (t : ℂ) / (2 * (Real.pi : ℂ)) =
        ((-t : ℝ) : ℂ) * Complex.I := by push_cast; field_simp [hpi]
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
    ring

private lemma hasSum_poisson_oneDim {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (x : AddCircle (2 * Real.pi)) :
    HasSum (fun k : ℤ ↦ ((r : ℂ) ^ k.natAbs) * fourier (T := 2 * Real.pi) k x)
      (((1 - r ^ 2) / (1 - 2 * r * cosCircle x + r ^ 2) : ℝ) : ℂ) := by
  let z : ℂ := (r : ℂ) * fourier (T := 2 * Real.pi) 1 x
  let w : ℂ := (r : ℂ) * fourier (T := 2 * Real.pi) (-1) x
  have hz_norm : ‖z‖ < 1 := by simp [z, abs_of_nonneg hr0, fourier_apply, hr1]
  have hw_norm : ‖w‖ < 1 := by simp [w, abs_of_nonneg hr0, fourier_apply, hr1]
  have hz_pow (n : ℕ) : z ^ n = (r : ℂ) ^ n * fourier (T := 2 * Real.pi) (n : ℤ) x := by
    simp only [z, mul_pow]; congr 1
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, fourier_add]
  have hw_pow (n : ℕ) : w ^ (n + 1) =
      (r : ℂ) ^ (n + 1) * fourier (T := 2 * Real.pi) (-((n + 1 : ℕ) : ℤ)) x := by
    simp only [w, mul_pow]; congr 1
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, show -((k + 1 + 1 : ℕ) : ℤ) = -((k + 1 : ℕ) : ℤ) + (-1 : ℤ) by omega,
        fourier_add]
  let g : ℤ → ℂ := fun k ↦ ((r : ℂ) ^ k.natAbs) * fourier (T := 2 * Real.pi) k x
  have hg_pos : HasSum (fun n : ℕ ↦ g (n : ℤ)) ((1 - z)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hz_norm).congr_fun fun n ↦ by
      dsimp only [g]; rw [Int.natAbs_natCast, hz_pow]
  have hg_neg : HasSum (fun n : ℕ ↦ g (Int.negSucc n)) (w * (1 - w)⁻¹) :=
    ((hasSum_geometric_of_norm_lt_one hw_norm).mul_left w).congr_fun fun n ↦ by
      dsimp only [g]
      have hns : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
      rw [hns, Int.natAbs_neg, Int.natAbs_natCast, ← pow_succ', hw_pow]
  have hcomp : HasSum g ((1 - z)⁻¹ + w * (1 - w)⁻¹) := by
    let e : ℕ ⊕ ℕ ≃ ℤ :=
      { toFun := Sum.elim (fun n : ℕ ↦ (n : ℤ)) Int.negSucc
        invFun := fun k ↦ match k with
          | Int.ofNat n => Sum.inl n
          | Int.negSucc n => Sum.inr n
        left_inv := by rintro (n | n) <;> rfl
        right_inv := fun k ↦ by cases k <;> rfl }
    rw [← e.hasSum_iff]
    exact hg_pos.sum hg_neg
  have hzw : z * w = (r : ℂ) ^ 2 := by
    have hf : fourier (T := 2 * Real.pi) 1 x * fourier (T := 2 * Real.pi) (-1) x = 1 := by
      rw [← fourier_add, add_neg_cancel, fourier_zero]
    calc z * w = (r : ℂ) ^ 2 *
          (fourier (T := 2 * Real.pi) 1 x * fourier (T := 2 * Real.pi) (-1) x) := by
          dsimp only [z, w]; ring
      _ = (r : ℂ) ^ 2 := by rw [hf, mul_one]
  have hzaddw : z + w = 2 * (r : ℂ) * (cosCircle x : ℂ) := by
    simp only [z, w, ← mul_add, fourier_one_add_neg_one]; ring
  have h1z : 1 - z ≠ 0 := fun h ↦ by
    have : z = 1 := (sub_eq_zero.mp h).symm; rw [this, norm_one] at hz_norm; linarith
  have h1w : 1 - w ≠ 0 := fun h ↦ by
    have : w = 1 := (sub_eq_zero.mp h).symm; rw [this, norm_one] at hw_norm; linarith
  have hval : (1 - z)⁻¹ + w * (1 - w)⁻¹ =
      (((1 - r ^ 2) / (1 - 2 * r * cosCircle x + r ^ 2) : ℝ) : ℂ) := by
    have h1 : (1 - z)⁻¹ + w * (1 - w)⁻¹ = (1 - z * w) / ((1 - z) * (1 - w)) := by
      field_simp [h1z, h1w]; ring
    have hden : (1 - z) * (1 - w) = ((1 - 2 * r * cosCircle x + r ^ 2 : ℝ) : ℂ) := by
      rw [show (1 - z) * (1 - w) = 1 - (z + w) + z * w by ring, hzaddw, hzw]; push_cast; ring
    rw [h1, hzw, hden, Complex.ofReal_div]; push_cast; rfl
  rwa [hval] at hcomp

private lemma summable_norm_poisson_oneDim {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℤ ↦ r ^ k.natAbs) := by
  have h := (Complex.hasSum_re (hasSum_poisson_oneDim hr0 hr1 0)).summable
  exact h.congr fun k ↦ by
    rw [fourier_eval_zero, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Multi-index Poisson kernel series on `Torus d` (`HasSum` and `Summable` of norms). -/
theorem hasSum_poisson_pi (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : Torus d) :
    HasSum (fun α : Fin d → ℤ ↦ ((r : ℂ) ^ l1Norm α) * torusChar α θ)
      ((poissonProd d r θ : ℝ) : ℂ) ∧ Summable (fun α : Fin d → ℤ ↦ r ^ l1Norm α) := by
  induction d with
  | zero =>
    refine ⟨?_, (hasSum_fintype _).summable⟩
    have h0 : (fun α : Fin 0 → ℤ ↦ ((r : ℂ) ^ l1Norm α) * torusChar α θ) = fun _ ↦ 1 :=
      funext fun α ↦ by rw [Subsingleton.elim α 0, l1Norm_zero, pow_zero, one_mul, torusChar_zero]
    rw [h0, poissonProd_def]; simp
  | succ d ih =>
    let θ' : Torus d := Fin.init θ
    obtain ⟨hih, hsum_ih⟩ := ih θ'
    have h1 := hasSum_poisson_oneDim hr0 hr1 (θ (Fin.last d))
    let e : (Fin d → ℤ) × ℤ ≃ (Fin (d + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun α ↦ (Fin.init α, α (Fin.last d))
        left_inv := fun ⟨β, k⟩ ↦ by simp [Fin.init_snoc]
        right_inv := fun α ↦ Fin.snoc_init_self α }
    have hsum_prod_r : Summable (fun p : (Fin d → ℤ) × ℤ ↦ r ^ l1Norm p.1 * r ^ p.2.natAbs) :=
      hsum_ih.mul_of_nonneg (summable_norm_poisson_oneDim hr0 hr1)
        (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ pow_nonneg hr0 _)
    have hsum_prodC : Summable (fun p : (Fin d → ℤ) × ℤ ↦
        (((r : ℂ) ^ l1Norm p.1) * torusChar p.1 θ') *
          (((r : ℂ) ^ p.2.natAbs) * fourier (T := 2 * Real.pi) p.2 (θ (Fin.last d)))) :=
      Summable.of_norm (by simpa [abs_of_nonneg hr0, fourier_apply] using hsum_prod_r)
    have hprod := hih.mul h1 hsum_prodC
    have hprod_val : ((poissonProd d r θ' : ℝ) : ℂ) *
        (((1 - r ^ 2) / (1 - 2 * r * cosCircle (θ (Fin.last d)) + r ^ 2) : ℝ) : ℂ) =
        ((poissonProd (d + 1) r θ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      rw [poissonProd_def, poissonProd_def, Fin.prod_univ_castSucc, pow_succ (1 - r ^ 2) d]
      simp only [θ', Fin.init_def]
      rw [div_mul_div_comm]
    have hnorm_e (p : (Fin d → ℤ) × ℤ) : l1Norm (e p) = l1Norm p.1 + p.2.natAbs := by
      rw [l1Norm_def, l1Norm_def, Fin.sum_univ_castSucc]; simp [e]
    refine ⟨?_, (e.summable_iff).mp (hsum_prod_r.congr fun p ↦ by
      dsimp only [Function.comp_apply]; rw [hnorm_e, pow_add])⟩
    rw [← e.hasSum_iff, ← hprod_val]
    refine hprod.congr_fun fun p ↦ ?_
    dsimp only [Function.comp_apply]
    have hchar : torusChar (e p) θ =
        torusChar p.1 θ' * fourier (T := 2 * Real.pi) p.2 (θ (Fin.last d)) := by
      rw [torusChar_apply, torusChar_apply, Fin.prod_univ_castSucc]; simp [e, θ', Fin.init_def]
    rw [hnorm_e, hchar, pow_add]; ring

/-- Generating function identity for the $\ell^1$-shell sums $E_n$: for $0 \le r < 1$,
$\sum_{n=0}^\infty E_n(\theta) r^n = \frac{(1 - r^2)^d}{\prod_{i=1}^d (1 - 2r\cos\theta_i + r^2)}$.
-/
theorem hasSum_l1ShellSum_mul_pow (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : Torus d) :
    HasSum (fun n : ℕ ↦ l1ShellSum d n θ * r ^ n) (poissonProd d r θ) := by
  obtain ⟨hpi, hsum_r⟩ := hasSum_poisson_pi d hr0 hr1 θ
  have hsum_norm : Summable (fun n : ℕ ↦ ‖l1ShellSum d n θ * r ^ n‖) := by
    refine summable_of_sum_le (c := ∑' α : Fin d → ℤ, r ^ l1Norm α) (fun _ ↦ norm_nonneg _)
      fun s ↦ ?_
    calc ∑ n ∈ s, ‖l1ShellSum d n θ * r ^ n‖
        ≤ ∑ n ∈ s, (l1SphereCard d n : ℝ) * r ^ n := Finset.sum_le_sum fun n _ ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 n)]
          exact mul_le_mul_of_nonneg_right (abs_l1ShellSum_le d n θ) (pow_nonneg hr0 n)
      _ = ∑ α ∈ s.biUnion (l1Sphere d), r ^ l1Norm α := by
          rw [Finset.sum_biUnion (fun _ _ _ _ hij ↦ l1Sphere_disjoint hij)]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.sum_congr rfl (fun α hα ↦ by rw [mem_l1Sphere_iff.mp hα]),
            Finset.sum_const, nsmul_eq_mul, l1SphereCard_def]
      _ ≤ ∑' α : Fin d → ℤ, r ^ l1Norm α := hsum_r.sum_le_tsum _ (fun _ _ ↦ pow_nonneg hr0 _)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_norm]
  have hcof : Tendsto (fun N : ℕ ↦ l1Ball d N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun s ↦
      ⟨s.sup l1Norm, fun N hN α hα ↦ mem_l1Ball_iff.mpr ((Finset.le_sup (f := l1Norm) hα).trans hN)⟩
  have hre : Tendsto (fun N : ℕ ↦ (∑ α ∈ l1Ball d N, ((r : ℂ) ^ l1Norm α) * torusChar α θ).re)
      atTop (𝓝 (poissonProd d r θ)) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp (hpi.comp hcof)
    rwa [Complex.ofReal_re] at h1
  have hrew (N : ℕ) : (∑ α ∈ l1Ball d N, ((r : ℂ) ^ l1Norm α) * torusChar α θ).re =
      ∑ n ∈ Finset.range (N + 1), l1ShellSum d n θ * r ^ n := by
    rw [l1Ball_eq_biUnion_l1Sphere,
      Finset.sum_biUnion (fun _ _ _ _ hij ↦ l1Sphere_disjoint hij), Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h1 : ∑ α ∈ l1Sphere d n, ((r : ℂ) ^ l1Norm α) * torusChar α θ =
        ((l1ShellSum d n θ * r ^ n : ℝ) : ℂ) := by
      rw [Finset.sum_congr rfl (fun α hα ↦ by rw [mem_l1Sphere_iff.mp hα]), ← Finset.mul_sum,
        sum_l1Sphere_torusChar_eq_ofReal]; push_cast; ring
    rw [h1, Complex.ofReal_re]
  simp_rw [hrew] at hre
  exact (tendsto_add_atTop_iff_nat 1).mp hre

/-- Integral orthogonality of the product Poisson kernel against the normalized $\ell^1$-shell sum
$E_n / N_d(n)$: $\int_{\mathbb{T}^d} P_r(\theta) \frac{E_n(\theta)}{N_d(n)}\,d\mu(\theta) = r^n$.
-/
theorem integral_poissonProd_mul_l1ShellSum {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (n : ℕ) :
    ∫ θ, poissonProd d r θ * (l1ShellSum d n θ / (l1SphereCard d n : ℝ)) ∂torusMeasure d =
      r ^ n := by
  have hcard_pos : (0 : ℝ) < (l1SphereCard d n : ℝ) := by exact_mod_cast l1SphereCard_pos hd n
  have hsum_card : Summable (fun m : ℕ ↦ (l1SphereCard d m : ℝ) * r ^ m) := by
    simpa [l1ShellSum_zero_apply] using (hasSum_l1ShellSum_mul_pow d hr0 hr1 0).summable
  have hint_m (m : ℕ) : Integrable (fun θ : Torus d ↦ (l1ShellSum d m θ * r ^ m) * l1ShellSum d n θ)
      (torusMeasure d) :=
    (((continuous_l1ShellSum d m).mul continuous_const).mul
      (continuous_l1ShellSum d n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnorm_sum : Summable (fun m : ℕ ↦
      ∫ θ, ‖(l1ShellSum d m θ * r ^ m) * l1ShellSum d n θ‖ ∂torusMeasure d) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (hsum_card.mul_right (l1SphereCard d n : ℝ))
    calc ∫ θ, ‖(l1ShellSum d m θ * r ^ m) * l1ShellSum d n θ‖ ∂torusMeasure d
        ≤ ∫ _θ, ((l1SphereCard d m : ℝ) * r ^ m) * (l1SphereCard d n : ℝ) ∂torusMeasure d :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
            (.of_forall fun θ ↦ by
              dsimp only
              rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (pow_nonneg hr0 m)]
              exact mul_le_mul (mul_le_mul_of_nonneg_right (abs_l1ShellSum_le d m θ)
                (pow_nonneg hr0 m)) (abs_l1ShellSum_le d n θ) (abs_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 m)))
      _ = ((l1SphereCard d m : ℝ) * r ^ m) * (l1SphereCard d n : ℝ) := by simp
  have horth (m : ℕ) : ∫ θ, l1ShellSum d m θ * l1ShellSum d n θ ∂torusMeasure d =
      if m = n then (l1SphereCard d n : ℝ) else 0 := by
    have hC : ((∫ θ, l1ShellSum d m θ * l1ShellSum d n θ ∂torusMeasure d : ℝ) : ℂ) =
        if m = n then (l1SphereCard d n : ℂ) else 0 := by
      rw [← integral_complex_ofReal]
      have hrew : (fun θ : Torus d ↦ ((l1ShellSum d m θ * l1ShellSum d n θ : ℝ) : ℂ)) =
          fun θ ↦ ∑ α ∈ l1Sphere d n, torusChar (-α) θ * (l1ShellSum d m θ : ℂ) := by
        funext θ
        rw [Complex.ofReal_mul, mul_comm, ← Finset.sum_mul]; congr 1
        have hneg : ∑ α ∈ l1Sphere d n, torusChar (-α) θ = ∑ α ∈ l1Sphere d n, torusChar α θ :=
          Finset.sum_bij (fun α _ ↦ -α)
            (fun α hα ↦ mem_l1Sphere_iff.mpr (by rw [l1Norm_neg]; exact mem_l1Sphere_iff.mp hα))
            (fun _ _ _ _ h ↦ neg_inj.mp h)
            (fun β hβ ↦
              ⟨-β, mem_l1Sphere_iff.mpr (by rw [l1Norm_neg]; exact mem_l1Sphere_iff.mp hβ),
                neg_neg β⟩)
            (fun _ _ ↦ rfl)
        rw [hneg, sum_l1Sphere_torusChar_eq_ofReal]
      rw [hrew, integral_finsetSum (l1Sphere d n) (f := fun α (θ : Torus d) ↦
          torusChar (-α) θ * (l1ShellSum d m θ : ℂ))
        fun α _ ↦ ((torusChar (-α)).continuous.mul
          (Complex.continuous_ofReal.comp
            (continuous_l1ShellSum d m))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      have hterm (α : Fin d → ℤ) (hα : α ∈ l1Sphere d n) :
          ∫ θ, torusChar (-α) θ * (l1ShellSum d m θ : ℂ) ∂torusMeasure d =
            if m = n then 1 else 0 := by
        change torusFourierCoeffReal (l1ShellSum d m) α = _
        rw [torusFourierCoeffReal_l1ShellSum, mem_l1Sphere_iff.mp hα]
        by_cases hmn : m = n
        · simp [hmn]
        · simp [hmn, Ne.symm hmn]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, l1SphereCard_def]
      split_ifs <;> simp
    have hre := congrArg Complex.re hC
    simpa [apply_ite Complex.re] using hre
  have hstep : ∫ θ, poissonProd d r θ * l1ShellSum d n θ ∂torusMeasure d =
      r ^ n * (l1SphereCard d n : ℝ) := by
    have heq : (fun θ : Torus d ↦ poissonProd d r θ * l1ShellSum d n θ) =
        fun θ ↦ ∑' m : ℕ, (l1ShellSum d m θ * r ^ m) * l1ShellSum d n θ :=
      funext fun θ ↦ ((hasSum_l1ShellSum_mul_pow d hr0 hr1 θ).mul_right _).tsum_eq.symm
    rw [heq, ← MeasureTheory.integral_tsum_of_summable_integral_norm hint_m hnorm_sum]
    have hterm (m : ℕ) : ∫ θ, (l1ShellSum d m θ * r ^ m) * l1ShellSum d n θ ∂torusMeasure d =
        if m = n then r ^ n * (l1SphereCard d n : ℝ) else 0 := by
      have : (fun θ : Torus d ↦ (l1ShellSum d m θ * r ^ m) * l1ShellSum d n θ) =
          fun θ ↦ r ^ m * (l1ShellSum d m θ * l1ShellSum d n θ) := funext fun _ ↦ by ring
      rw [this, integral_const_mul, horth m]; split_ifs with h <;> simp [h]
    simp_rw [hterm, tsum_ite_eq]
  rw [show (fun θ ↦ poissonProd d r θ * (l1ShellSum d n θ / (l1SphereCard d n : ℝ))) =
    fun θ ↦ (l1SphereCard d n : ℝ)⁻¹ * (poissonProd d r θ * l1ShellSum d n θ) from
      funext fun _ ↦ by ring,
    integral_const_mul, hstep]
  field_simp [hcard_pos.ne']

private lemma integral_poisson_oneDim {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ x, (1 - r ^ 2) / (1 - 2 * r * cosCircle x + r ^ 2)
      ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) = 1 := by
  have h1 := integral_poissonProd_mul_l1ShellSum (d := 1) le_rfl hr0 hr1 0
  have hrew : (fun θ : Torus 1 ↦ poissonProd 1 r θ *
        (l1ShellSum 1 0 θ / (l1SphereCard 1 0 : ℝ))) =
      fun θ ↦ ∏ i : Fin 1, (1 - r ^ 2) / (1 - 2 * r * cosCircle (θ i) + r ^ 2) := by
    funext θ; rw [poissonProd_def, l1SphereCard_zero, l1ShellSum_zero_index]; simp
  rw [hrew, pow_zero, torusMeasure_def,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun (_ : Fin 1) x ↦ (1 - r ^ 2) / (1 - 2 * r * cosCircle x + r ^ 2))] at h1
  simpa using h1

/-- Approximate-identity limit of the product Poisson kernel on `Torus d`: for any continuous
`f : Torus d → ℝ`, `∫ θ, poissonProd d r θ * f θ ∂torusMeasure d → f 0` as `r → 1⁻`. -/
theorem tendsto_integral_poissonProd_mul {d : ℕ} {f : Torus d → ℝ} (hf : Continuous f) :
    Tendsto (fun r : ℝ ↦ ∫ θ, poissonProd d r θ * f θ ∂torusMeasure d) (𝓝[<] 1) (𝓝 (f 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hnhds : {θ : Torus d | |f θ - f 0| < ε / 2} ∈ 𝓝 (0 : Torus d) :=
    (isOpen_lt (continuous_abs.comp (hf.sub continuous_const)) continuous_const).mem_nhds
      (by simp [half_pos hε])
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨I, U, hU_mem, hU_sub⟩ := hnhds
  have hcoord (i : Fin d) : ∃ δ : ℝ, 0 < δ ∧ ∀ t, 1 - cosCircle t < δ → t ∈ U i := by
    obtain ⟨W, hWU, hWopen, h0W⟩ := mem_nhds_iff.mp (hU_mem i)
    by_cases hWc : Wᶜ.Nonempty
    · obtain ⟨t₀, ht₀, hmin⟩ := hWopen.isClosed_compl.isCompact.exists_isMinOn hWc
        (continuous_const.sub continuous_cosCircle).continuousOn
      have hpos : 0 < 1 - cosCircle t₀ := by
        have hne : cosCircle t₀ ≠ 1 := fun h ↦ ht₀ ((cosCircle_eq_one_iff t₀).mp h ▸ h0W)
        linarith [lt_of_le_of_ne (cosCircle_mem_Icc t₀).2 hne]
      exact ⟨1 - cosCircle t₀, hpos, fun t ht ↦ hWU (by_contra fun htW ↦
        absurd (hmin htW) (not_le_of_gt ht))⟩
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hWc
      exact ⟨1, one_pos, fun _ _ ↦ hWU (by simp [hWc])⟩
  choose δi hδi_pos hδi_imp using hcoord
  obtain ⟨δ, hδ_pos, hδ_imp⟩ :
      ∃ δ : ℝ, 0 < δ ∧ ∀ i : Fin d, ∀ t, 1 - cosCircle t < δ → t ∈ U i := by
    by_cases hd0 : d = 0
    · exact ⟨1, one_pos, fun i ↦ Fin.elim0 (hd0 ▸ i)⟩
    · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, Finset.mem_univ _⟩
      exact ⟨Finset.univ.inf' hne δi, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδi_pos i,
        fun i t ht ↦ hδi_imp i t (lt_of_lt_of_le ht (Finset.inf'_le δi (Finset.mem_univ i)))⟩
  obtain ⟨M, hM_pos, hM_le⟩ : ∃ M : ℝ, 0 < M ∧ ∀ θ : Torus d, |f θ - f 0| ≤ M := by
    obtain ⟨θ₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (f := fun θ : Torus d ↦ |f θ - f 0|)
      (continuous_abs.comp (hf.sub continuous_const)).continuousOn
    refine ⟨|f θ₀ - f 0| + 1, by positivity, fun θ ↦ ?_⟩
    have hθ : |f θ - f 0| ≤ |f θ₀ - f 0| := hmax (Set.mem_univ θ)
    linarith
  let η : ℝ := min (1 / 2) (ε * δ / (4 * M * (d + 1)))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (by positivity : 0 < η)] with r hr_ball hr_lt1
  have hr1 : r < 1 := hr_lt1
  have hr_dist : |r - 1| < η := by simpa [Real.dist_eq] using hr_ball
  have hr_half : (1 / 2 : ℝ) ≤ r := by
    linarith [(abs_lt.mp hr_dist).1, min_le_left (1 / 2 : ℝ) (ε * δ / (4 * M * (d + 1)))]
  have hr0 : 0 ≤ r := by linarith
  have h1r : 1 - r < ε * δ / (4 * M * (d + 1)) := by
    linarith [(abs_lt.mp hr_dist).1, min_le_right (1 / 2 : ℝ) (ε * δ / (4 * M * (d + 1)))]
  have h1r2_nn : 0 ≤ 1 - r ^ 2 := by nlinarith
  have h1r2_le : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
  have hP_prod (θ : Torus d) : poissonProd d r θ =
      ∏ i : Fin d, (1 - r ^ 2) / (1 - 2 * r * cosCircle (θ i) + r ^ 2) := by
    rw [poissonProd_def, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hint_P : ∫ θ, poissonProd d r θ ∂torusMeasure d = 1 := by
    simp_rw [hP_prod]
    rw [torusMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod
      (fun (_ : Fin d) x ↦ (1 - r ^ 2) / (1 - 2 * r * cosCircle x + r ^ 2))]
    simp [integral_poisson_oneDim hr0 hr1]
  have hcont_P : Continuous (poissonProd d r) := continuous_poissonProd d hr0 hr1
  have hsub : (∫ θ, poissonProd d r θ * f θ ∂torusMeasure d) - f 0 =
      ∫ θ, poissonProd d r θ * (f θ - f 0) ∂torusMeasure d := by
    conv_lhs => rw [show f 0 = ∫ θ, poissonProd d r θ * f 0 ∂torusMeasure d by
      rw [integral_mul_const, hint_P, one_mul]]
    have hi1 : Integrable (fun θ : Torus d ↦ poissonProd d r θ * f θ) (torusMeasure d) :=
      (hcont_P.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun θ : Torus d ↦ poissonProd d r θ * f 0) (torusMeasure d) :=
      (hcont_P.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
  let ind : AddCircle (2 * Real.pi) → ℝ := fun t ↦ if δ ≤ 1 - cosCircle t then 1 else 0
  have hind_meas : Measurable ind :=
    Measurable.ite (measurableSet_le measurable_const
      (continuous_const.sub continuous_cosCircle).measurable) measurable_const measurable_const
  have hP_le (θ : Torus d) : poissonProd d r θ ≤ ((1 + r) / (1 - r)) ^ d := by
    have hconst : ((1 + r) / (1 - r)) ^ d = ∏ _i : Fin d, ((1 + r) / (1 - r)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hP_prod, hconst]
    have hfactor (i : Fin d) :
        (1 - r ^ 2) / (1 - 2 * r * cosCircle (θ i) + r ^ 2) ≤ (1 + r) / (1 - r) := by
      have hden : (1 - r) ^ 2 ≤ 1 - 2 * r * cosCircle (θ i) + r ^ 2 := by
        nlinarith [(cosCircle_mem_Icc (θ i)).2]
      rw [div_le_div_iff₀ (one_sub_two_mul_cosCircle_add_sq_pos hr0 hr1 (θ i))
        (sub_pos.mpr hr1)]
      nlinarith
    have hstep (s : Finset (Fin d)) :
        ∏ i ∈ s, (1 - r ^ 2) / (1 - 2 * r * cosCircle (θ i) + r ^ 2) ≤
          ∏ _i ∈ s, ((1 + r) / (1 - r)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.prod_insert has, Finset.prod_insert has]
        exact mul_le_mul (hfactor a) ih
          (Finset.prod_nonneg fun i _ ↦ div_nonneg h1r2_nn
            (one_sub_two_mul_cosCircle_add_sq_pos hr0 hr1 (θ i)).le)
          (div_nonneg (by linarith) (sub_nonneg.mpr hr1.le))
    exact hstep Finset.univ
  have hint_ind (i : Fin d) : Integrable (fun θ : Torus d ↦ ind (θ i) * poissonProd d r θ)
      (torusMeasure d) :=
    Integrable.of_bound ((hind_meas.comp (measurable_pi_apply i)).aestronglyMeasurable.mul
      hcont_P.aestronglyMeasurable) (((1 + r) / (1 - r)) ^ d) (.of_forall fun θ ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (poissonProd_nonneg d hr0 hr1 θ)]
        have hi : |ind (θ i)| ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
        exact (mul_le_mul hi (hP_le θ) (poissonProd_nonneg d hr0 hr1 θ) zero_le_one).trans
          (one_mul _).le)
  have h1d_tail (i : Fin d) :
      ∫ θ, ind (θ i) * poissonProd d r θ ∂torusMeasure d ≤ (1 - r ^ 2) / δ := by
    have hfac : (fun θ : Torus d ↦ ind (θ i) * poissonProd d r θ) =
        fun θ ↦ ∏ j : Fin d, (if j = i then ind (θ j) else 1) *
          ((1 - r ^ 2) / (1 - 2 * r * cosCircle (θ j) + r ^ 2)) := funext fun θ ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ← hP_prod]; simp
    rw [hfac, torusMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod
      (fun (j : Fin d) x ↦ (if j = i then ind x else 1) *
        ((1 - r ^ 2) / (1 - 2 * r * cosCircle x + r ^ 2))),
      Finset.prod_eq_single i]
    · simp only [↓reduceIte]
      calc ∫ t, ind t * ((1 - r ^ 2) / (1 - 2 * r * cosCircle t + r ^ 2))
            ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)
          ≤ ∫ _t, (1 - r ^ 2) / δ
            ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) :=
            integral_mono_of_nonneg (.of_forall fun t ↦ mul_nonneg
              (by dsimp only [ind]; split_ifs <;> linarith)
              (div_nonneg h1r2_nn (one_sub_two_mul_cosCircle_add_sq_pos hr0 hr1 t).le))
              (integrable_const _) (.of_forall fun t ↦ by
                dsimp only [ind]; split_ifs with ht
                · rw [one_mul]
                  refine div_le_div_of_nonneg_left h1r2_nn hδ_pos ?_
                  nlinarith [sq_nonneg (1 - r)]
                · rw [zero_mul]; exact div_nonneg h1r2_nn hδ_pos.le)
        _ = (1 - r ^ 2) / δ := by simp
    · intro j _ hji; simp [hji, integral_poisson_oneDim hr0 hr1]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hpw (θ : Torus d) : |poissonProd d r θ * (f θ - f 0)| ≤
      poissonProd d r θ * (ε / 2) + M * ∑ i : Fin d, ind (θ i) * poissonProd d r θ := by
    have hPnn := poissonProd_nonneg d hr0 hr1 θ
    rw [abs_mul, abs_of_nonneg hPnn]
    by_cases hnear : ∀ i : Fin d, 1 - cosCircle (θ i) < δ
    · have hf_near : |f θ - f 0| < ε / 2 := hU_sub (fun i _ ↦ hδ_imp i (θ i) (hnear i))
      have hnn : 0 ≤ M * ∑ i : Fin d, ind (θ i) * poissonProd d r θ :=
        mul_nonneg hM_pos.le (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (by dsimp only [ind]; split_ifs <;> linarith) hPnn)
      nlinarith
    · push Not at hnear; obtain ⟨i₀, hi₀⟩ := hnear
      have hge : poissonProd d r θ ≤ ∑ i : Fin d, ind (θ i) * poissonProd d r θ := by
        have hle := Finset.single_le_sum (f := fun i ↦ ind (θ i) * poissonProd d r θ)
          (fun _ _ ↦ mul_nonneg (by dsimp only [ind]; split_ifs <;> linarith) hPnn)
          (Finset.mem_univ i₀)
        simpa [ind, hi₀] using hle
      nlinarith [hM_le θ, mul_nonneg hPnn (half_pos hε).le]
  have hi_eps : Integrable (fun θ : Torus d ↦ poissonProd d r θ * (ε / 2)) (torusMeasure d) :=
    (hcont_P.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_sum : Integrable (fun θ : Torus d ↦ M * ∑ i : Fin d, ind (θ i) * poissonProd d r θ)
      (torusMeasure d) :=
    (integrable_finsetSum _ fun i _ ↦ hint_ind i).const_mul M
  rw [Real.dist_eq, hsub]
  calc |∫ θ, poissonProd d r θ * (f θ - f 0) ∂torusMeasure d|
      ≤ ∫ θ, |poissonProd d r θ * (f θ - f 0)| ∂torusMeasure d := abs_integral_le_integral_abs
    _ ≤ ∫ θ, (poissonProd d r θ * (ε / 2) + M * ∑ i : Fin d, ind (θ i) * poissonProd d r θ)
          ∂torusMeasure d :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (hi_eps.add hi_sum)
          (.of_forall hpw)
    _ = ε / 2 + M * ∑ i : Fin d, ∫ θ, ind (θ i) * poissonProd d r θ ∂torusMeasure d := by
        rw [integral_add hi_eps hi_sum, integral_mul_const, hint_P, one_mul, integral_const_mul,
          integral_finsetSum _ fun i _ ↦ hint_ind i]
    _ ≤ ε / 2 + M * (d : ℝ) * ((1 - r ^ 2) / δ) := by
        have hsum_le : ∑ i : Fin d, ∫ θ, ind (θ i) * poissonProd d r θ ∂torusMeasure d ≤
            (d : ℝ) * ((1 - r ^ 2) / δ) := by
          calc ∑ i : Fin d, ∫ θ, ind (θ i) * poissonProd d r θ ∂torusMeasure d
              ≤ ∑ _i : Fin d, (1 - r ^ 2) / δ := Finset.sum_le_sum fun i _ ↦ h1d_tail i
            _ = (d : ℝ) * ((1 - r ^ 2) / δ) := by simp
        nlinarith
    _ < ε := by
        have h1 : M * (d : ℝ) * ((1 - r ^ 2) / δ) ≤ M * ((d : ℝ) + 1) * (2 * (1 - r) / δ) := by
          have hdiv : (1 - r ^ 2) / δ ≤ 2 * (1 - r) / δ :=
            div_le_div_of_nonneg_right h1r2_le hδ_pos.le
          exact mul_le_mul (by linarith) hdiv (div_nonneg h1r2_nn hδ_pos.le) (by positivity)
        have h2 : M * ((d : ℝ) + 1) * (2 * (1 - r) / δ) < ε / 2 := by
          have hmul := mul_lt_mul_of_pos_left h1r
            (show 0 < 2 * M * ((d : ℝ) + 1) / δ by positivity)
          have hsim : 2 * M * ((d : ℝ) + 1) / δ * (ε * δ / (4 * M * ((d : ℝ) + 1))) = ε / 2 := by
            have hne3 : (d : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hδ_pos.ne', hM_pos.ne', hne3]; ring
          linarith [show M * ((d : ℝ) + 1) * (2 * (1 - r) / δ) =
            2 * M * ((d : ℝ) + 1) / δ * (1 - r) by ring]
        linarith

end Papers.arxiv_2208_02167
