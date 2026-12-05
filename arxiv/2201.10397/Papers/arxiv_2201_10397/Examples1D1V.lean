module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10397.ContinuousBalance
public import Papers.arxiv_2201_10397.ContinuousProjection
public import Papers.arxiv_2201_10397.ContinuousWeightedL2

import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality

/-!
# Section 5 1D1V Vlasov--Poisson Initial Conditions and Decomposition Witness

Formalizes the Section 5 1D1V initial conditions (weak Landau damping, strong Landau damping, and
bump-on-tail), their weighted $L^2_w(\mathbb{R})$ membership and initial moments, and the
nontrivial $H_3(v)\exp(-v^2 / 2)$ decomposition witness from Guo--Qiu (arXiv:2201.10397,
Sections 3.2 and 5).

## Main declarations

* 1D1V initial conditions: `weakLandauInit1D` (`\label{ex:weak1d}`, `\label{eq:landau1d}`),
  `strongLandauInit1D` (`\label{ex:strong1d}`), `bumpOnTailInit1D` (`\label{ex:bumpontail}`,
  `\label{eq:bump1d}`), and continuous low-rank representation `contLowRank1D` (`\label{eq: fn1}`).
* Weighted $L^2_w(\mathbb{R})$ membership and moments: `isFiniteMeasure_gaussianWeightedMeasure`,
  `memLp_weakLandauInit1D_div_gaussianWeight`, `weakLandauInit1D_moments`,
  `strongLandauInit1D_moments`, `memLp_strongLandauInit1D_div_gaussianWeight`,
  `memLp_bumpOnTailInit1D_div_gaussianWeight`, `bumpOnTailInit1D_eq_contLowRank1D`,
  `bumpOnTailInit1D_moments`, `bumpOnTailInit1D_current_ne_zero`.
* Nontrivial conservative/nonconservative decomposition witness:
  `contConservPart_nonconservPart_nontrivial_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open MeasureTheory Polynomial
open scoped RealInnerProductSpace ENNReal NNReal Topology BigOperators Matrix

section InitialConditionsAndWitnesses

/-- Weak Landau damping 1D1V initial condition (`\label{eq:landau1d}`, `\label{ex:weak1d}`). -/
noncomputable def weakLandauInit1D (α k x v : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * (1 + α * Real.cos (k * x)) * Real.exp (-(v ^ 2 / 2))

theorem weakLandauInit1D_def (α k x v : ℝ) : weakLandauInit1D α k x v =
    (Real.sqrt (2 * Real.pi))⁻¹ * (1 + α * Real.cos (k * x)) * Real.exp (-(v ^ 2 / 2)) := rfl

/-- Strong Landau damping 1D1V initial condition (`\label{ex:strong1d}`):
$\alpha = 0.5$, $k = 0.5$ in `weakLandauInit1D`. -/
noncomputable def strongLandauInit1D (x v : ℝ) : ℝ := weakLandauInit1D (1 / 2) (1 / 2) x v

theorem strongLandauInit1D_def (x v : ℝ) :
    strongLandauInit1D x v = weakLandauInit1D (1 / 2) (1 / 2) x v := rfl

/-- Bump-on-tail 1D1V initial condition (`\label{eq:bump1d}`, `\label{ex:bumpontail}`). -/
noncomputable def bumpOnTailInit1D (x v : ℝ) : ℝ :=
  (1 + (1 / 25 : ℝ) * Real.cos ((3 / 10 : ℝ) * x)) *
    ((9 / (10 * Real.sqrt (2 * Real.pi))) * Real.exp (-(v ^ 2 / 2)) +
      (2 / (10 * Real.sqrt (2 * Real.pi))) *
        Real.exp (-((v - (9 / 2 : ℝ)) ^ 2 / (2 * (1 / 2 : ℝ)))))

theorem bumpOnTailInit1D_def (x v : ℝ) : bumpOnTailInit1D x v =
    (1 + (1 / 25 : ℝ) * Real.cos ((3 / 10 : ℝ) * x)) *
      ((9 / (10 * Real.sqrt (2 * Real.pi))) * Real.exp (-(v ^ 2 / 2)) +
        (2 / (10 * Real.sqrt (2 * Real.pi))) *
          Real.exp (-((v - (9 / 2 : ℝ)) ^ 2 / (2 * (1 / 2 : ℝ))))) := rfl

/-- Finite measure instance for Gaussian weighted measure `gaussianWeightedMeasure a` (`0 < a`). -/
theorem isFiniteMeasure_gaussianWeightedMeasure {a : ℝ} (ha : 0 < a) :
    IsFiniteMeasure (gaussianWeightedMeasure a) := by
  refine ⟨?_⟩
  rw [gaussianWeightedMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := integrable_poly_mul_gaussianWeight ha 1
  simp only [eval_one, one_mul] at hint
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun v ↦ (gaussianWeight_pos a v).le)]
  exact ENNReal.ofReal_lt_top

/-- The rescaled weak Landau damping initial condition lies in $L^2_w(\mathbb{R})$ for
$w(v) = \exp(-v^2 / 2)$ (`a = 1 / 2`). -/
theorem memLp_weakLandauInit1D_div_gaussianWeight (α k x : ℝ) :
    MemLp (fun v ↦ weakLandauInit1D α k x v / gaussianWeight (1 / 2) v) 2
      (gaussianWeightedMeasure (1 / 2)) := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (1 + α * Real.cos (k * x))
  have hcon : (fun v ↦ weakLandauInit1D α k x v / gaussianWeight (1 / 2) v) = fun _ ↦ c := by
    ext v; rw [weakLandauInit1D_def, ← stdGaussianWeight_apply, stdGaussianWeight_def,
      mul_div_assoc, div_self (gaussianWeight_ne_zero (1 / 2) v), mul_one]
  rw [hcon]
  have : IsFiniteMeasure (gaussianWeightedMeasure (1 / 2)) :=
    isFiniteMeasure_gaussianWeightedMeasure (by norm_num)
  exact memLp_const c

/-- Exact initial moments of `weakLandauInit1D`:
$\rho(x) = 1 + \alpha \cos(k x)$, $J(x) = 0$, $\kappa(x) = (1 + \alpha \cos(k x)) / 2$. -/
theorem weakLandauInit1D_moments (α k x : ℝ) :
    contMassDensity1D (weakLandauInit1D α k) x = 1 + α * Real.cos (k * x) ∧
      contCurrentDensity1D (weakLandauInit1D α k) x = 0 ∧
      contKineticEnergy1D (weakLandauInit1D α k) x = (1 + α * Real.cos (k * x)) / 2 := by
  let A : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (1 + α * Real.cos (k * x))
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hf_eq : weakLandauInit1D α k x = fun v ↦ A * stdGaussianWeight v := by
    ext v; rw [weakLandauInit1D_def, stdGaussianWeight_apply]
  obtain ⟨h00, _, h1sq, _, h01, _, _⟩ := contWeightedMoments_std
  simp only [contWeightedNormSq_def, contWeightedInner_def, one_mul, id_eq] at h00 h1sq h01
  refine ⟨?_, ?_, ?_⟩
  · rw [contMassDensity1D_def, hf_eq, integral_const_mul, h00]; dsimp [A]; field_simp
  · rw [contCurrentDensity1D_def, show (fun v ↦ v * weakLandauInit1D α k x v) =
      fun v ↦ A * (v * stdGaussianWeight v) by ext v; rw [hf_eq]; ring,
      integral_const_mul, h01, mul_zero]
  · rw [contKineticEnergy1D_def, show (fun v ↦ v ^ 2 * weakLandauInit1D α k x v) =
      fun v ↦ A * (v ^ 2 * stdGaussianWeight v) by ext v; rw [hf_eq]; ring,
      integral_const_mul, h1sq]; dsimp [A]; field_simp

private lemma memLp_shifted_gaussian_div_gaussianWeight {a c m : ℝ} (hc : a < 2 * c) :
    MemLp (fun v ↦ Real.exp (-(c * (v - m) ^ 2)) / gaussianWeight a v) 2
      (gaussianWeightedMeasure a) := by
  have hm : AEStronglyMeasurable (fun v ↦ Real.exp (-(c * (v - m) ^ 2)) / gaussianWeight a v)
      (gaussianWeightedMeasure a) :=
    ((by fun_prop : Measurable (fun v ↦ Real.exp (-(c * (v - m) ^ 2)))).div
      (measurable_gaussianWeight a)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm, gaussianWeightedMeasure_def, integrable_withDensity_iff
    (measurable_gaussianWeight a).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  let d : ℝ := 2 * c - a
  have hd_pos : 0 < d := sub_pos.mpr hc
  let μ : ℝ := 2 * c * m / d
  let K : ℝ := Real.exp (2 * c * m ^ 2 * (2 * c / d - 1))
  have hgauss : Integrable (fun v ↦ K * Real.exp (-(d * (v - μ) ^ 2))) := by
    simpa only [neg_mul] using ((integrable_exp_neg_mul_sq hd_pos).comp_sub_right μ).const_mul K
  refine hgauss.congr (ae_of_all _ fun v ↦ ?_)
  dsimp only
  dsimp only [K, μ]
  rw [ENNReal.toReal_ofReal (gaussianWeight_pos a v).le, gaussianWeight_def, div_pow]
  simp_rw [← Real.exp_nat_mul, ← Real.exp_sub, ← Real.exp_add]
  congr 1; have hd_ne : d ≠ 0 := hd_pos.ne'; dsimp only [d]; field_simp; ring

/-- The rescaled bump-on-tail initial condition lies in $L^2_w(\mathbb{R})$ for
$w(v) = \exp(-v^2 / 3)$ (`a = 1 / 3`) (`\label{ex:bumpontail}`). -/
theorem memLp_bumpOnTailInit1D_div_gaussianWeight (x : ℝ) :
    MemLp (fun v ↦ bumpOnTailInit1D x v / gaussianWeight (1 / 3) v) 2
      (gaussianWeightedMeasure (1 / 3)) := by
  have h1 := memLp_shifted_gaussian_div_gaussianWeight (a := 1 / 3) (c := 1 / 2) (m := 0)
    (by norm_num)
  have h2 := memLp_shifted_gaussian_div_gaussianWeight (a := 1 / 3) (c := 1) (m := 9 / 2)
    (by norm_num)
  let c₀ : ℝ := 1 + (1 / 25 : ℝ) * Real.cos ((3 / 10 : ℝ) * x)
  let np : ℝ := 9 / (10 * Real.sqrt (2 * Real.pi))
  let nb : ℝ := 2 / (10 * Real.sqrt (2 * Real.pi))
  have hfun : (fun v ↦ bumpOnTailInit1D x v / gaussianWeight (1 / 3) v) =
      c₀ • (np • (fun v ↦ Real.exp (-(1 / 2 * (v - 0) ^ 2)) / gaussianWeight (1 / 3) v) +
        nb • (fun v ↦ Real.exp (-(1 * (v - 9 / 2) ^ 2)) / gaussianWeight (1 / 3) v)) := by
    ext v
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, bumpOnTailInit1D_def, c₀, np, nb]
    have h2half : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [h2half, div_one, sub_zero, one_mul,
      show (1 / 2 : ℝ) * v ^ 2 = v ^ 2 / 2 by ring]; ring
  rw [hfun]
  exact ((h1.const_mul np).add (h2.const_mul nb)).const_mul c₀

/-- **Nontrivial decomposition witness**: $f(x, v) = H_3(v)\exp(-v^2 / 2) = (v^3 - 3v) w_{1/2}(v)$
has $\tilde{f} \in L^2_{w_{1/2}}(\mathbb{R})$, zero conservative part $f_1 = 0$, and nonzero
nonconservative remainder $f_2(0, 1) = -2\exp(-1/2) \ne 0$. -/
theorem contConservPart_nonconservPart_nontrivial_witness :
    let f : ℝ → ℝ → ℝ := fun _ v ↦ (v ^ 3 - 3 * v) * stdGaussianWeight v
    MemLp (contWeightedRescale (gaussianWeight (1 / 2)) (f 0)) 2
        (gaussianWeightedMeasure (1 / 2)) ∧
      (∀ v, contConservPart (1 / 2) f 0 v = 0) ∧
      contNonconservPart (1 / 2) f 0 1 ≠ 0 := by
  intro f
  have hmem : MemLp (contWeightedRescale (gaussianWeight (1 / 2)) (f 0)) 2
      (gaussianWeightedMeasure (1 / 2)) := by
    have heq : contWeightedRescale (gaussianWeight (1 / 2)) (f 0) =
        fun v ↦ ((X ^ 3 - C 3 * X : ℝ[X])).eval v := by
      ext v
      rw [contWeightedRescale_def]
      dsimp only [f]
      rw [stdGaussianWeight_def, mul_div_cancel_right₀ _ (gaussianWeight_ne_zero (1 / 2) v)]
      simp
    rw [heq]; exact memLp_poly_gaussianWeightedMeasure (a := 1 / 2) (by norm_num) _
  have h2 : hermite 2 = X ^ 2 - 1 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, hermite_succ, hermite_one, derivative_X]; ring
  have h3 : hermite 3 = X ^ 3 - 3 * X := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, hermite_succ, h2, derivative_sub, derivative_X_pow,
      derivative_one]
    simp only [Nat.cast_ofNat, eq_intCast, sub_zero]; ring
  have h3_eval : ∀ v : ℝ, aeval v (hermite 3) = v ^ 3 - 3 * v := fun v ↦ by
    rw [h3]; simp [map_ofNat]
  have hres : contWeightedRescale (gaussianWeight (1 / 2)) (f 0) =
      fun v ↦ aeval v (hermite 3) := by
    ext v
    rw [contWeightedRescale_def]
    dsimp only [f]
    rw [stdGaussianWeight_def, mul_div_cancel_right₀ _ (gaussianWeight_ne_zero (1 / 2) v),
      h3_eval]
  have hexp : ∀ v : ℝ, gaussianWeight (1 / 2) v = Real.exp (-(v ^ 2 / 2)) := fun v ↦ by
    rw [gaussianWeight_def]; ring_nf
  have h30 : contWeightedInner (gaussianWeight (1 / 2)) (fun v ↦ aeval v (hermite 3))
      (fun _ ↦ 1) = 0 := by
    have h := TauCeti.integral_hermite_mul_hermite_mul_gaussian 3 0
    simp_rw [fun x ↦ (hermite_eval_012 x).1] at h
    rw [contWeightedInner_def]
    simp_rw [hexp]
    simpa only [mul_one, Nat.reduceEqDiff, ↓reduceIte] using h
  have h31 : contWeightedInner (gaussianWeight (1 / 2)) (fun v ↦ aeval v (hermite 3)) id = 0 := by
    have h := TauCeti.integral_hermite_mul_hermite_mul_gaussian 3 1
    simp_rw [fun x ↦ (hermite_eval_012 x).2.1] at h
    rw [contWeightedInner_def]
    simp_rw [hexp, id_eq]
    exact h
  have h32 : contWeightedInner (gaussianWeight (1 / 2)) (fun v ↦ aeval v (hermite 3))
      (fun v ↦ v ^ 2 - contOrthRatio (gaussianWeight (1 / 2))) = 0 := by
    have h := TauCeti.integral_hermite_mul_hermite_mul_gaussian 3 2
    simp_rw [fun x ↦ (hermite_eval_012 x).2.2] at h
    rw [contWeightedInner_def, contOrthRatio_gaussianWeight (by norm_num)]
    simp_rw [hexp, show (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 by norm_num]
    exact h
  have hf1 : ∀ v, contConservPart (1 / 2) f 0 v = 0 := fun v ↦ by
    rw [contConservPart_def, contProjP3_def, contProjP2_def, contProjP1_def, hres, h30, h31, h32]
    simp
  refine ⟨hmem, hf1, ?_⟩
  rw [contNonconservPart_def, hf1 1, sub_zero]
  simp only [f, stdGaussianWeight_apply]
  norm_num [Real.exp_ne_zero]

end InitialConditionsAndWitnesses

section ContinuousLowRankAndInit

/-- Continuous 1D1V low-rank decomposition `∑ l, C l * (U1 l x * U2 l v)` (`\label{eq: fn1}`). -/
def contLowRank1D {ιr : Type*} [Fintype ιr] (C : ιr → ℝ) (U1 U2 : ιr → ℝ → ℝ) (x v : ℝ) : ℝ :=
  ∑ l : ιr, C l * (U1 l x * U2 l v)
theorem contLowRank1D_def {ιr : Type*} [Fintype ιr] (C : ιr → ℝ) (U1 U2 : ιr → ℝ → ℝ) :
    contLowRank1D C U1 U2 = fun x v ↦ ∑ l : ιr, C l * (U1 l x * U2 l v) := rfl
@[simp, grind =] theorem contLowRank1D_apply {ιr : Type*} [Fintype ιr] (C : ιr → ℝ)
    (U1 U2 : ιr → ℝ → ℝ) (x v : ℝ) :
    contLowRank1D C U1 U2 x v = ∑ l : ιr, C l * (U1 l x * U2 l v) := rfl

private lemma integral_mul_contLowRank1D {ιr : Type*} [Fintype ιr] (g : ℝ → ℝ)
    (C : ιr → ℝ) (U1 U2 : ιr → ℝ → ℝ) (x : ℝ)
    (hU2 : ∀ l : ιr, Integrable (fun v ↦ g v * U2 l v)) :
    (∫ v, g v * contLowRank1D C U1 U2 x v) = ∑ l : ιr, C l * U1 l x * ∫ v, g v * U2 l v := by
  have hfun : (fun v ↦ g v * contLowRank1D C U1 U2 x v) =
      fun v ↦ ∑ l : ιr, (C l * U1 l x) * (g v * U2 l v) := by
    ext v; simp only [contLowRank1D_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hfun, integral_finsetSum _ fun l _ ↦ (hU2 l).const_mul (C l * U1 l x)]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul]

/-- Exact mass density formula for a continuous 1D1V low-rank decomposition. -/
theorem contMassDensity1D_contLowRank1D {ιr : Type*} [Fintype ιr] (C : ιr → ℝ)
    (U1 U2 : ιr → ℝ → ℝ) (x : ℝ) (hU2 : ∀ l : ιr, Integrable (U2 l)) :
    contMassDensity1D (contLowRank1D C U1 U2) x = ∑ l : ιr, C l * U1 l x * ∫ v, U2 l v := by
  simpa only [contMassDensity1D_def, one_mul] using integral_mul_contLowRank1D (fun _ ↦ (1 : ℝ))
    C U1 U2 x (fun l ↦ by simpa only [one_mul] using hU2 l)

/-- Exact current density formula for a continuous 1D1V low-rank decomposition. -/
theorem contCurrentDensity1D_contLowRank1D {ιr : Type*} [Fintype ιr] (C : ιr → ℝ)
    (U1 U2 : ιr → ℝ → ℝ) (x : ℝ) (hU2 : ∀ l : ιr, Integrable (fun v ↦ v * U2 l v)) :
    contCurrentDensity1D (contLowRank1D C U1 U2) x = ∑ l : ιr, C l * U1 l x * ∫ v, v * U2 l v :=
  integral_mul_contLowRank1D id C U1 U2 x hU2

/-- Exact kinetic energy density formula for a continuous 1D1V low-rank decomposition. -/
theorem contKineticEnergy1D_contLowRank1D {ιr : Type*} [Fintype ιr] (C : ιr → ℝ)
    (U1 U2 : ιr → ℝ → ℝ) (x : ℝ) (hU2 : ∀ l : ιr, Integrable (fun v ↦ v ^ 2 * U2 l v)) :
    contKineticEnergy1D (contLowRank1D C U1 U2) x =
      (1 / 2 : ℝ) * ∑ l : ιr, C l * U1 l x * ∫ v, v ^ 2 * U2 l v := by
  rw [contKineticEnergy1D_def, integral_mul_contLowRank1D (fun v ↦ v ^ 2) C U1 U2 x hU2]

/-- Exact stress formula for a continuous 1D1V low-rank decomposition. -/
theorem contStress1D_contLowRank1D {ιr : Type*} [Fintype ιr] (C : ιr → ℝ)
    (U1 U2 : ιr → ℝ → ℝ) (x : ℝ) (hU2 : ∀ l : ιr, Integrable (fun v ↦ v ^ 2 * U2 l v)) :
    contStress1D (contLowRank1D C U1 U2) x = ∑ l : ιr, C l * U1 l x * ∫ v, v ^ 2 * U2 l v :=
  integral_mul_contLowRank1D (fun v ↦ v ^ 2) C U1 U2 x hU2

/-- Exact heat flux formula for a continuous 1D1V low-rank decomposition. -/
theorem contHeatFlux1D_contLowRank1D {ιr : Type*} [Fintype ιr] (C : ιr → ℝ)
    (U1 U2 : ιr → ℝ → ℝ) (x : ℝ) (hU2 : ∀ l : ιr, Integrable (fun v ↦ v * v ^ 2 * U2 l v)) :
    contHeatFlux1D (contLowRank1D C U1 U2) x =
      (1 / 2 : ℝ) * ∑ l : ιr, C l * U1 l x * ∫ v, v * v ^ 2 * U2 l v := by
  rw [contHeatFlux1D_def, integral_mul_contLowRank1D (fun v ↦ v * v ^ 2) C U1 U2 x hU2]

/-- Exact initial moments of `strongLandauInit1D` (`\label{ex:strong1d}`). -/
theorem strongLandauInit1D_moments (x : ℝ) :
    contMassDensity1D strongLandauInit1D x = 1 + (1 / 2 : ℝ) * Real.cos ((1 / 2 : ℝ) * x) ∧
      contCurrentDensity1D strongLandauInit1D x = 0 ∧
      contKineticEnergy1D strongLandauInit1D x =
        (1 + (1 / 2 : ℝ) * Real.cos ((1 / 2 : ℝ) * x)) / 2 :=
  weakLandauInit1D_moments (1 / 2) (1 / 2) x

/-- Weighted $L^2_w(\mathbb{R})$ membership of the rescaled strong Landau initial condition. -/
theorem memLp_strongLandauInit1D_div_gaussianWeight (x : ℝ) :
    MemLp (fun v ↦ strongLandauInit1D x v / gaussianWeight (1 / 2) v) 2
      (gaussianWeightedMeasure (1 / 2)) :=
  memLp_weakLandauInit1D_div_gaussianWeight (1 / 2) (1 / 2) x

/-- Exact rank-2 separable factorization of `bumpOnTailInit1D` (`\label{eq:bump1d}`). -/
theorem bumpOnTailInit1D_eq_contLowRank1D :
    bumpOnTailInit1D =
      contLowRank1D
        (![9 / (10 * Real.sqrt (2 * Real.pi)), 2 / (10 * Real.sqrt (2 * Real.pi))] : Fin 2 → ℝ)
        (fun _ y ↦ 1 + (1 / 25 : ℝ) * Real.cos ((3 / 10 : ℝ) * y))
        (![stdGaussianWeight, fun u ↦ gaussianWeight 1 (u - 9 / 2)] : Fin 2 → ℝ → ℝ) := by
  ext x v; rw [bumpOnTailInit1D_def, contLowRank1D_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, stdGaussianWeight_apply, gaussianWeight_def,
    one_mul]
  rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, div_one]; ring

private lemma bumpOnTail_mode1_integrals :
    let g : ℝ → ℝ := fun v ↦ gaussianWeight 1 (v - 9 / 2)
    Integrable g ∧ Integrable (fun v ↦ v * g v) ∧ Integrable (fun v ↦ v ^ 2 * g v) ∧
      (∫ v, g v) = Real.sqrt Real.pi ∧ (∫ v, v * g v) = (9 / 2 : ℝ) * Real.sqrt Real.pi ∧
      (∫ v, v ^ 2 * g v) = (83 / 4 : ℝ) * Real.sqrt Real.pi := by
  intro g
  have hi0 : Integrable (fun u ↦ gaussianWeight 1 u) :=
    (integrable_poly_mul_gaussianWeight (a := 1) one_pos 1).congr (ae_of_all _ fun v ↦ by simp)
  have hi1 : Integrable (fun u ↦ u * gaussianWeight 1 u) :=
    (integrable_poly_mul_gaussianWeight (a := 1) one_pos X).congr (ae_of_all _ fun v ↦ by simp)
  have hi2 : Integrable (fun u ↦ u ^ 2 * gaussianWeight 1 u) :=
    (integrable_poly_mul_gaussianWeight (a := 1) one_pos (X ^ 2)).congr
      (ae_of_all _ fun v ↦ by simp)
  have h0s : Integrable g := hi0.comp_sub_right (9 / 2)
  have h1s : Integrable (fun v ↦ (v - 9 / 2) * gaussianWeight 1 (v - 9 / 2)) :=
    hi1.comp_sub_right (9 / 2)
  have h2s : Integrable (fun v ↦ (v - 9 / 2) ^ 2 * gaussianWeight 1 (v - 9 / 2)) :=
    hi2.comp_sub_right (9 / 2)
  have h12 : Integrable (fun v ↦ (v - 9 / 2) ^ 2 * gaussianWeight 1 (v - 9 / 2) +
      9 * ((v - 9 / 2) * gaussianWeight 1 (v - 9 / 2))) := h2s.add (h1s.const_mul 9)
  have hv1 : (fun v ↦ v * g v) = fun v ↦ (v - 9 / 2) * gaussianWeight 1 (v - 9 / 2) +
      (9 / 2 : ℝ) * gaussianWeight 1 (v - 9 / 2) := by ext v; dsimp only [g]; ring
  have hv2 : (fun v ↦ v ^ 2 * g v) = fun v ↦ ((v - 9 / 2) ^ 2 * gaussianWeight 1 (v - 9 / 2) +
      9 * ((v - 9 / 2) * gaussianWeight 1 (v - 9 / 2))) +
      (81 / 4 : ℝ) * gaussianWeight 1 (v - 9 / 2) := by ext v; dsimp only [g]; ring
  obtain ⟨m0, m1, _, _, m01, _, _⟩ := contWeightedMoments_gaussianWeight (a := 1) one_pos
  simp only [contWeightedNormSq_def, contWeightedInner_def, one_mul, id_eq, div_one,
    mul_one] at m0 m1 m01
  have hm2 : (∫ u, u ^ 2 * gaussianWeight 1 u) = Real.sqrt Real.pi / 2 := by
    simpa only [sq] using m1
  refine ⟨h0s, hv1 ▸ h1s.add (h0s.const_mul _), hv2 ▸ h12.add (h0s.const_mul _), ?_, ?_, ?_⟩
  · dsimp only [g]; rw [integral_sub_right_eq_self (fun u ↦ gaussianWeight 1 u) (9 / 2), m0]
  · rw [hv1, integral_add h1s (h0s.const_mul _), integral_const_mul,
      integral_sub_right_eq_self (fun u ↦ u * gaussianWeight 1 u) (9 / 2),
      integral_sub_right_eq_self (fun u ↦ gaussianWeight 1 u) (9 / 2), m01, m0, zero_add]
  · rw [hv2, integral_add h12 (h0s.const_mul _), integral_add h2s (h1s.const_mul 9),
      integral_const_mul, integral_const_mul,
      integral_sub_right_eq_self (fun u ↦ u ^ 2 * gaussianWeight 1 u) (9 / 2),
      integral_sub_right_eq_self (fun u ↦ u * gaussianWeight 1 u) (9 / 2),
      integral_sub_right_eq_self (fun u ↦ gaussianWeight 1 u) (9 / 2), hm2, m01, m0]; ring

/-- Exact closed-form macroscopic moments `(ρ, J, κ)` of `bumpOnTailInit1D`
(`\label{ex:bumpontail}`, `\label{eq:bump1d}`). -/
theorem bumpOnTailInit1D_moments (x : ℝ) :
    contMassDensity1D bumpOnTailInit1D x =
      (1 + (1 / 25 : ℝ) * Real.cos ((3 / 10 : ℝ) * x)) * ((9 + Real.sqrt 2) / 10) ∧
    contCurrentDensity1D bumpOnTailInit1D x =
      (1 + (1 / 25 : ℝ) * Real.cos ((3 / 10 : ℝ) * x)) * (9 * Real.sqrt 2 / 20) ∧
    contKineticEnergy1D bumpOnTailInit1D x =
      (1 + (1 / 25 : ℝ) * Real.cos ((3 / 10 : ℝ) * x)) * ((36 + 83 * Real.sqrt 2) / 80) := by
  obtain ⟨g0_int, g1_int, g2_int, hg0, hg1, hg2⟩ := bumpOnTail_mode1_integrals
  have h0s : Integrable stdGaussianWeight := (integrable_poly_mul_gaussianWeight (a := 1 / 2)
    (by norm_num) 1).congr (ae_of_all _ fun v ↦ by simp [stdGaussianWeight_def])
  have h1s : Integrable (fun v ↦ v * stdGaussianWeight v) := (integrable_poly_mul_gaussianWeight
    (a := 1 / 2) (by norm_num) X).congr (ae_of_all _ fun v ↦ by simp [stdGaussianWeight_def])
  have h2s : Integrable (fun v ↦ v ^ 2 * stdGaussianWeight v) := (integrable_poly_mul_gaussianWeight
    (a := 1 / 2) (by norm_num) (X ^ 2)).congr (ae_of_all _ fun v ↦ by simp [stdGaussianWeight_def])
  obtain ⟨s0, _, s1sq, _, s01, _, _⟩ := contWeightedMoments_std
  simp only [contWeightedNormSq_def, contWeightedInner_def, one_mul, id_eq] at s0 s1sq s01
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [bumpOnTailInit1D_eq_contLowRank1D]
  refine ⟨?_, ?_, ?_⟩
  · rw [contMassDensity1D_contLowRank1D _ _ _ x
        (fun l ↦ by fin_cases l <;> [exact h0s; exact g0_int]), Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, s0, hg0, h2pi]
    field_simp [hpi, h2ne]; ring_nf; rw [h2sq]; ring
  · rw [contCurrentDensity1D_contLowRank1D _ _ _ x
        (fun l ↦ by fin_cases l <;> [exact h1s; exact g1_int]), Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, s01, hg1, h2pi]
    field_simp [hpi, h2ne]; ring_nf; rw [h2sq]; ring
  · rw [contKineticEnergy1D_contLowRank1D _ _ _ x
        (fun l ↦ by fin_cases l <;> [exact h2s; exact g2_int]), Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, s1sq, hg2, h2pi]
    field_simp [hpi, h2ne]; ring_nf; rw [h2sq]; ring

/-- Asymmetry of the bump-on-tail initial condition: `J(0) ≠ 0` (`\label{ex:bumpontail}`). -/
theorem bumpOnTailInit1D_current_ne_zero : contCurrentDensity1D bumpOnTailInit1D 0 ≠ 0 := by
  rw [(bumpOnTailInit1D_moments 0).2.1]; simp only [mul_zero, Real.cos_zero, mul_one]; positivity

end ContinuousLowRankAndInit

end Papers.arxiv_2201_10397
