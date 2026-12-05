module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Mathiaud, Luc Mieussens, Marcel
   Pfeiffer, "An ES-BGK model for diatomic gases with correct relaxation rates for internal
   energies", arXiv:2202.10906 (v1), https://arxiv.org/abs/2202.10906, DOI:
   https://doi.org/10.1016/j.euromechflu.2022.07.003. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2202_10906.Thermodynamics
public import Papers.arxiv_2202_10906.Distributions

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Boltzmann Entropy and Minimum Entropy Principle for Diatomic Gases

Formalizes the Boltzmann entropy functional, moment realization set `RealizesMoments`, Gaussian
entropy evaluation, and the minimum entropy principle from Section 4.4 (`sec: entropy`) of
Mathiaud, Mieussens, and Pfeiffer (`arXiv:2202.10906v1`).

## Main declarations

- `boltzmannEntropy`, `entropyProduction`, `RealizesMoments`, `entropyConst`, `minEntropyValue`.
- `boltzmannEntropy_esbgkGaussianParam_eq`, `boltzmannEntropy_ge_minEntropyValue`.

## Source correspondence

- `ms.tex` (`arXiv:2202.10906v1`):
  , , ,
  (lines 776–880).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2202_10906

/-! ### 1. Boltzmann Entropy, Moment Realization Set, and Minimum Entropy -/

/-- Boltzmann kinetic entropy functional for a diatomic gas with rotational degrees of freedom
`δ`. -/
def boltzmannEntropy (δ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : ℝ :=
  kineticIntegral (fun v ε i ↦ f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1)) - f v ε i)

theorem boltzmannEntropy_def (δ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    boltzmannEntropy δ f =
      kineticIntegral (fun v ε i ↦ f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1)) - f v ε i) :=
  by rfl

@[simp, grind =]
theorem boltzmannEntropy_apply (δ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    boltzmannEntropy δ f =
      kineticIntegral (fun v ε i ↦ f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1)) - f v ε i) :=
  by rfl

/-- Entropy production functional of the diatomic ES-BGK collision operator. -/
def entropyProduction (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : ℝ :=
  kineticIntegral (fun v ε i ↦
    esbgkCollisionOp δ R T₀ Pr τ Zrot Zvib τc f v ε i *
      Real.log (f v ε i / ε ^ (δ / 2 - 1)))

theorem entropyProduction_def (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    entropyProduction δ R T₀ Pr τ Zrot Zvib τc f =
      kineticIntegral (fun v ε i ↦
        esbgkCollisionOp δ R T₀ Pr τ Zrot Zvib τc f v ε i *
          Real.log (f v ε i / ε ^ (δ / 2 - 1))) :=
  by rfl

@[simp, grind =]
theorem entropyProduction_apply (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    entropyProduction δ R T₀ Pr τ Zrot Zvib τc f =
      kineticIntegral (fun v ε i ↦
        esbgkCollisionOp δ R T₀ Pr τ Zrot Zvib τc f v ε i *
          Real.log (f v ε i / ε ^ (δ / 2 - 1))) :=
  by rfl

/-- Set of nonnegative kinetic distributions realizing the macroscopic moments
`(ρ, ρ • u, ρ • Θ, ρ * eRot δ R Trot, ρ * eVib R T₀ Tvib)` with finite moment and entropy
integrals. -/
structure RealizesMoments (δ R T₀ ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (Θ : Matrix (Fin 3) (Fin 3) ℝ) (Trot Tvib : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : Prop where
  /-- Nonnegativity of the distribution function. -/
  nonneg : ∀ (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ), 0 ≤ φ v ε i
  /-- Mass integrability. -/
  int_mass : HasKineticIntegrals φ
  /-- Momentum integrability. -/
  int_mom : ∀ a : Fin 3, HasKineticIntegrals (fun v ε i ↦ v a * φ v ε i)
  /-- Centered second velocity moment integrability. -/
  int_cov : ∀ a b : Fin 3,
    HasKineticIntegrals (fun v ε i ↦ (v a - u a) * (v b - u b) * φ v ε i)
  /-- Rotational energy integrability. -/
  int_rot : HasKineticIntegrals (fun v ε i ↦ ε * φ v ε i)
  /-- Vibrational energy integrability. -/
  int_vib : HasKineticIntegrals (fun v ε i ↦ (i : ℝ) * R * T₀ * φ v ε i)
  /-- Boltzmann entropy integrand integrability. -/
  int_entropy : HasKineticIntegrals
    (fun v ε i ↦ φ v ε i * Real.log (φ v ε i / ε ^ (δ / 2 - 1)) - φ v ε i)
  /-- Absolute logarithmic entropy integrability. -/
  int_abs_entropy : HasKineticIntegrals
    (fun v ε i ↦ |Real.log (φ v ε i / ε ^ (δ / 2 - 1))| * φ v ε i)
  /-- Mass density moment constraint. -/
  mass_eq : kineticIntegral φ = ρ
  /-- Momentum density moment constraint. -/
  mom_eq : ∀ a : Fin 3, kineticIntegral (fun v ε i ↦ v a * φ v ε i) = ρ * u a
  /-- Covariance tensor moment constraint. -/
  cov_eq : ∀ a b : Fin 3,
    kineticIntegral (fun v ε i ↦ (v a - u a) * (v b - u b) * φ v ε i) = ρ * Θ a b
  /-- Rotational energy moment constraint. -/
  rot_eq : kineticIntegral (fun v ε i ↦ ε * φ v ε i) = ρ * eRot δ R Trot
  /-- Vibrational energy moment constraint. -/
  vib_eq : kineticIntegral (fun v ε i ↦ (i : ℝ) * R * T₀ * φ v ε i) = ρ * eVib R T₀ Tvib

/-- Dimensionless normalization constant `C(δ, R)` appearing in the minimum entropy formula. -/
def entropyConst (δ _R : ℝ) : ℝ :=
  -(3 / 2) * Real.log (4 * Real.pi / 3) - Real.log (Real.Gamma (δ / 2)) +
    (δ / 2) * Real.log (δ / 2) - (5 + δ) / 2

theorem entropyConst_def (δ R : ℝ) :
    entropyConst δ R =
      -(3 / 2) * Real.log (4 * Real.pi / 3) - Real.log (Real.Gamma (δ / 2)) +
        (δ / 2) * Real.log (δ / 2) - (5 + δ) / 2 :=
  by rfl

@[simp, grind =]
theorem entropyConst_apply (δ R : ℝ) :
    entropyConst δ R =
      -(3 / 2) * Real.log (4 * Real.pi / 3) - Real.log (Real.Gamma (δ / 2)) +
        (δ / 2) * Real.log (δ / 2) - (5 + δ) / 2 :=
  by rfl

/-- Minimum Boltzmann entropy value `S(ρ, u, Θ, T_{rot}, T_{vib})` over all distributions
realizing `(ρ, u, Θ, T_{rot}, T_{vib})`. -/
def minEntropyValue (δ R T₀ ρ : ℝ) (Θ : Matrix (Fin 3) (Fin 3) ℝ) (Trot Tvib : ℝ) : ℝ :=
  ρ * Real.log ρ + entropyConst δ R * ρ -
    (ρ / R) * totalEntropyConstDensity δ R T₀
      ((3 / 2) * (Θ.det) ^ ((1 : ℝ) / 3)) (eRot δ R Trot) (eVib R T₀ Tvib)

theorem minEntropyValue_def (δ R T₀ ρ : ℝ) (Θ : Matrix (Fin 3) (Fin 3) ℝ) (Trot Tvib : ℝ) :
    minEntropyValue δ R T₀ ρ Θ Trot Tvib =
      ρ * Real.log ρ + entropyConst δ R * ρ -
        (ρ / R) * totalEntropyConstDensity δ R T₀
          ((3 / 2) * (Θ.det) ^ ((1 : ℝ) / 3)) (eRot δ R Trot) (eVib R T₀ Tvib) :=
  by rfl

@[simp, grind =]
theorem minEntropyValue_apply (δ R T₀ ρ : ℝ) (Θ : Matrix (Fin 3) (Fin 3) ℝ) (Trot Tvib : ℝ) :
    minEntropyValue δ R T₀ ρ Θ Trot Tvib =
      ρ * Real.log ρ + entropyConst δ R * ρ -
        (ρ / R) * totalEntropyConstDensity δ R T₀
          ((3 / 2) * (Θ.det) ^ ((1 : ℝ) / 3)) (eRot δ R Trot) (eVib R T₀ Tvib) :=
  by rfl

private lemma kineticIntegral_prod (A : EuclideanSpace ℝ (Fin 3) → ℝ) (B : ℝ → ℝ) (C : ℕ → ℝ) :
    kineticIntegral (fun v ε i ↦ A v * B ε * C i) =
      (∫ v, A v) * (∫ ε in Ioi (0 : ℝ), B ε) * ∑' i : ℕ, C i := by
  rw [kineticIntegral_apply]
  have h1 : ∀ (i : ℕ) (v : EuclideanSpace ℝ (Fin 3)),
      ∫ ε in Ioi (0 : ℝ), A v * B ε * C i = (A v * C i) * ∫ ε in Ioi (0 : ℝ), B ε := by
    intro i v
    have hfun : (fun ε ↦ A v * B ε * C i) = fun ε ↦ (A v * C i) * B ε := by ext ε; ring
    rw [hfun, integral_const_mul]
  simp_rw [h1]
  have h2 : ∀ i : ℕ,
      ∫ v : EuclideanSpace ℝ (Fin 3), (A v * C i) * ∫ ε in Ioi (0 : ℝ), B ε =
        ((∫ v, A v) * ∫ ε in Ioi (0 : ℝ), B ε) * C i := by
    intro i
    have hfun : (fun v : EuclideanSpace ℝ (Fin 3) ↦ (A v * C i) * ∫ ε in Ioi (0 : ℝ), B ε) =
        fun v ↦ (C i * ∫ ε in Ioi (0 : ℝ), B ε) * A v := by ext v; ring
    rw [hfun, integral_const_mul]
    ring
  simp_rw [h2]
  exact tsum_mul_left

private lemma hasKineticIntegrals_prod {A : EuclideanSpace ℝ (Fin 3) → ℝ} (hA : Integrable A)
    {B : ℝ → ℝ} (hB : IntegrableOn B (Ioi 0)) {C : ℕ → ℝ} (hC : Summable C) :
    HasKineticIntegrals (fun v ε i ↦ A v * B ε * C i) where
  rot_integrable i v := by
    have hfun : (fun ε ↦ A v * B ε * C i) = fun ε ↦ (A v * C i) * B ε := by ext ε; ring
    rw [hfun]
    exact hB.const_mul (A v * C i)
  vel_integrable i := by
    have hfun : (fun v ↦ ∫ ε in Ioi (0 : ℝ), A v * B ε * C i) =
        fun v ↦ ((∫ ε in Ioi (0 : ℝ), B ε) * C i) * A v := by
      ext v
      have hinner : (fun ε ↦ A v * B ε * C i) = fun ε ↦ (A v * C i) * B ε := by ext ε; ring
      rw [hinner, integral_const_mul]
      ring
    rw [hfun]
    exact hA.const_mul _
  vib_summable := by
    have hfun : (fun i : ℕ ↦ ∫ v, ∫ ε in Ioi (0 : ℝ), A v * B ε * C i) =
        fun i ↦ ((∫ v, A v) * ∫ ε in Ioi (0 : ℝ), B ε) * C i := by
      ext i
      have hinner : (fun v ↦ ∫ ε in Ioi (0 : ℝ), A v * B ε * C i) =
          fun v ↦ ((∫ ε in Ioi (0 : ℝ), B ε) * C i) * A v := by
        ext v
        have h2 : (fun ε ↦ A v * B ε * C i) = fun ε ↦ (A v * C i) * B ε := by ext ε; ring
        rw [h2, integral_const_mul]
        ring
      rw [hinner, integral_const_mul]
      ring
    rw [hfun]
    exact hC.mul_left _

private lemma integrableOn_esbgkGaussianRot {δ R T : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT : 0 < T) :
    IntegrableOn (esbgkGaussianRot δ R T) (Ioi 0) := by
  by_contra hnot
  have h0 : ∫ ε in Ioi (0 : ℝ), esbgkGaussianRot δ R T ε = 0 := integral_undef hnot
  rw [integral_esbgkGaussianRot hδ hR hT] at h0
  exact one_ne_zero h0

private lemma integrableOn_energy_esbgkGaussianRot {δ R T : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hT : 0 < T) :
    IntegrableOn (fun ε ↦ ε * esbgkGaussianRot δ R T ε) (Ioi 0) := by
  by_contra hnot
  have h0 : ∫ ε in Ioi (0 : ℝ), ε * esbgkGaussianRot δ R T ε = 0 := integral_undef hnot
  rw [integral_energy_esbgkGaussianRot hδ hR hT] at h0
  exact (eRot_pos hδ hR hT).ne' h0

private lemma summable_esbgkGaussianVib {T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : 0 < T) :
    Summable (esbgkGaussianVib T₀ T) := by
  set q := Real.exp (-T₀ / T)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT₀) hT)
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hterm : esbgkGaussianVib T₀ T = fun i : ℕ ↦ (1 - q) * q ^ i := by
    ext i
    rw [esbgkGaussianVib_apply, ← Real.exp_nat_mul]
    congr 2; ring
  rw [hterm]
  exact (summable_geometric_of_norm_lt_one hnorm).mul_left (1 - q)

private lemma summable_coe_esbgkGaussianVib {T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : 0 < T) :
    Summable (fun i : ℕ ↦ (i : ℝ) * esbgkGaussianVib T₀ T i) := by
  set q := Real.exp (-T₀ / T)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT₀) hT)
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hterm : (fun i : ℕ ↦ (i : ℝ) * esbgkGaussianVib T₀ T i) =
      fun i : ℕ ↦ (1 - q) * ((i : ℝ) * q ^ i) := by
    ext i
    rw [esbgkGaussianVib_apply, ← Real.exp_nat_mul]
    have hexp : Real.exp (-(i : ℝ) * (T₀ / T)) = Real.exp ((i : ℝ) * (-T₀ / T)) := by
      congr 1; ring
    rw [hexp]; ring
  rw [hterm]
  exact (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left (1 - q)

private lemma integrable_outer_esbgkGaussianTr (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {Pi : Matrix (Fin 3) (Fin 3) ℝ} (hPi : Pi.PosDef) (a b : Fin 3) :
    Integrable (fun v ↦ (v a - u a) * (v b - u b) * esbgkGaussianTr ρ u Pi v) := by
  have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hPi u
  have hid : MemLp id 2 (multivariateGaussian u Pi) := IsGaussian.memLp_two_id
  have ha : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ x a - u a) 2 (multivariateGaussian u Pi) :=
    (hid.eval_piLp a).sub (memLp_const (u a))
  have hb : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ x b - u b) 2 (multivariateGaussian u Pi) :=
    (hid.eval_piLp b).sub (memLp_const (u b))
  have hab : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x a - u a) * (x b - u b))
      (multivariateGaussian u Pi) := ha.integrable_mul hb
  rw [hm, integrable_withDensity_iff (TauCeti.Probability.measurable_multivariateGaussianPDF u Pi)
    (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top u Pi))] at hab
  simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF] at hab
  have hpt : (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (v a - u a) * (v b - u b) * esbgkGaussianTr ρ u Pi v) =
      fun v ↦ ρ * ((v a - u a) * (v b - u b) *
        TauCeti.Probability.multivariateGaussianPDFReal u Pi v) := by
    ext v; rw [esbgkGaussianTr_apply]; ring
  rw [hpt]
  exact hab.const_mul ρ

private lemma inner_toEuclideanLin_eq_sum (M : Matrix (Fin 3) (Fin 3) ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    ⟪w, M.toEuclideanLin w⟫ = ∑ a : Fin 3, ∑ b : Fin 3, M a b * (w a * w b) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change (M.toEuclideanLin w).ofLp a * w.ofLp a = ∑ b : Fin 3, M a b * (w.ofLp a * w.ofLp b)
  have hmul : (M.toEuclideanLin w).ofLp a = ∑ b : Fin 3, M a b * w.ofLp b := rfl
  rw [hmul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma trace_inv_mul_eq_three {Θ : Matrix (Fin 3) (Fin 3) ℝ} (hΘ : Θ.PosDef) :
    (∑ a : Fin 3, ∑ b : Fin 3, Θ⁻¹ a b * Θ a b) = 3 := by
  have hinv : Θ⁻¹ * Θ = 1 := Matrix.nonsing_inv_mul Θ hΘ.det_pos.ne'.isUnit
  have htr : (Θ⁻¹ * Θ).trace = 3 := by rw [hinv, Matrix.trace_one, Fintype.card_fin]; norm_num
  rw [← htr, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hsym : Θ a b = Θ b a := hΘ.1.apply b a
  rw [hsym]

private lemma integral_quad_inv_esbgkGaussianTr (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {Pi : Matrix (Fin 3) (Fin 3) ℝ} (hPi : Pi.PosDef) :
    ∫ v, ⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ * esbgkGaussianTr ρ u Pi v = 3 * ρ := by
  have hpt : (fun v : EuclideanSpace ℝ (Fin 3) ↦
      ⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ * esbgkGaussianTr ρ u Pi v) =
      fun v ↦ ∑ a : Fin 3, ∑ b : Fin 3,
        Pi⁻¹ a b * ((v a - u a) * (v b - u b) * esbgkGaussianTr ρ u Pi v) := by
    ext v
    rw [inner_toEuclideanLin_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change Pi⁻¹ a b * ((v.ofLp a - u.ofLp a) * (v.ofLp b - u.ofLp b)) *
        esbgkGaussianTr ρ u Pi v =
      Pi⁻¹ a b * ((v.ofLp a - u.ofLp a) * (v.ofLp b - u.ofLp b) * esbgkGaussianTr ρ u Pi v)
    ring
  rw [hpt, integral_finsetSum Finset.univ fun a _ ↦ ?_]
  swap
  · exact integrable_finsetSum Finset.univ fun b _ ↦
      (integrable_outer_esbgkGaussianTr ρ u hPi a b).const_mul (Pi⁻¹ a b)
  simp_rw [integral_finsetSum Finset.univ fun b _ ↦
    (integrable_outer_esbgkGaussianTr ρ u hPi _ b).const_mul (Pi⁻¹ _ b),
    integral_const_mul, integral_outer_esbgkGaussianTr ρ u hPi]
  have hsum : (∑ a : Fin 3, ∑ b : Fin 3, Pi⁻¹ a b * (ρ * Pi a b)) =
      ρ * ∑ a : Fin 3, ∑ b : Fin 3, Pi⁻¹ a b * Pi a b := by
    simp only [Fin.sum_univ_three]; ring
  rw [hsum, trace_inv_mul_eq_three hPi]
  ring

private lemma log_esbgkGaussianParam_div_rpow {δ R T₀ ρ : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hT₀ : 0 < T₀) (hρ : 0 < ρ) (u : EuclideanSpace ℝ (Fin 3))
    {Pi : Matrix (Fin 3) (Fin 3) ℝ} (hPi : Pi.PosDef) {TrotRel TvibRel : ℝ}
    (hTrot : 0 < TrotRel) (hTvib : 0 < TvibRel) (v : EuclideanSpace ℝ (Fin 3))
    {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    Real.log (esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i / ε ^ (δ / 2 - 1)) =
      (Real.log ρ - (3 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log Pi.det -
        Real.log (Real.Gamma (δ / 2)) - (δ / 2) * Real.log (R * TrotRel) +
        Real.log (1 - Real.exp (-T₀ / TvibRel))) -
      (1 / 2) * ⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ -
      ε / (R * TrotRel) - (i : ℝ) * (T₀ / TvibRel) := by
  have hdet_pos : 0 < Pi.det := hPi.det_pos
  have hgam_pos : 0 < Real.Gamma (δ / 2) := Real.Gamma_pos_of_pos (half_pos hδ)
  have hrt_pos : 0 < R * TrotRel := mul_pos hR hTrot
  have h1q_pos : 0 < 1 - Real.exp (-T₀ / TvibRel) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT₀) hTvib))
  have hdet2pi : 0 < ((2 * Real.pi) • Pi).det := by
    rw [Matrix.det_smul, Fintype.card_fin]; positivity
  have htr_pos : 0 < esbgkGaussianTr ρ u Pi v := by
    rw [esbgkGaussianTr_eq_formula ρ u hPi v]; positivity
  have hrot_pos : 0 < esbgkGaussianRot δ R TrotRel ε := by
    rw [esbgkGaussianRot_of_pos hε]; positivity
  have hvib_pos : 0 < esbgkGaussianVib T₀ TvibRel i := by
    rw [esbgkGaussianVib_apply]; positivity
  have hquot_eq :
      esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i / ε ^ (δ / 2 - 1) =
        esbgkGaussianTr ρ u Pi v * (esbgkGaussianRot δ R TrotRel ε / ε ^ (δ / 2 - 1)) *
          esbgkGaussianVib T₀ TvibRel i := by
    rw [esbgkGaussianParam_apply]; ring
  rw [hquot_eq,
    Real.log_mul (mul_pos htr_pos (div_pos hrot_pos (Real.rpow_pos_of_pos hε _))).ne'
      hvib_pos.ne',
    Real.log_mul htr_pos.ne' (div_pos hrot_pos (Real.rpow_pos_of_pos hε _)).ne']
  have hlog_tr : Real.log (esbgkGaussianTr ρ u Pi v) =
      Real.log ρ - (3 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log Pi.det -
        (1 / 2) * ⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ := by
    rw [esbgkGaussianTr_eq_formula ρ u hPi v,
      Real.log_mul (div_pos hρ (Real.sqrt_pos.mpr hdet2pi)).ne' (Real.exp_pos _).ne',
      Real.log_div hρ.ne' (Real.sqrt_pos.mpr hdet2pi).ne',
      Real.log_exp, Matrix.det_smul, Fintype.card_fin,
      Real.log_sqrt (by positivity), Real.log_mul (by positivity) hdet_pos.ne',
      Real.log_pow, Nat.cast_ofNat]; ring
  have hlog_rot : Real.log (esbgkGaussianRot δ R TrotRel ε / ε ^ (δ / 2 - 1)) =
      -Real.log (Real.Gamma (δ / 2)) - (δ / 2) * Real.log (R * TrotRel) - ε / (R * TrotRel) := by
    rw [esbgkGaussianRot_of_pos hε]
    have hquot : (1 / Real.Gamma (δ / 2)) / (R * TrotRel) ^ (δ / 2) * ε ^ ((δ - 2) / 2) *
          Real.exp (-ε / (R * TrotRel)) / ε ^ (δ / 2 - 1) =
        ((Real.Gamma (δ / 2))⁻¹ * ((R * TrotRel) ^ (δ / 2))⁻¹) *
          Real.exp (-ε / (R * TrotRel)) := by
      have hexp1 : (δ - 2) / 2 = δ / 2 - 1 := by ring
      rw [hexp1]; field_simp [hgam_pos.ne', (Real.rpow_pos_of_pos hrt_pos _).ne',
        (Real.rpow_pos_of_pos hε _).ne']
    rw [hquot, Real.log_mul (mul_pos (inv_pos.mpr hgam_pos)
      (inv_pos.mpr (Real.rpow_pos_of_pos hrt_pos _))).ne' (Real.exp_pos _).ne',
      Real.log_mul (inv_pos.mpr hgam_pos).ne' (inv_pos.mpr (Real.rpow_pos_of_pos hrt_pos _)).ne',
      Real.log_inv, Real.log_inv, Real.log_rpow hrt_pos, Real.log_exp]; ring
  have hlog_vib : Real.log (esbgkGaussianVib T₀ TvibRel i) =
      Real.log (1 - Real.exp (-T₀ / TvibRel)) - (i : ℝ) * (T₀ / TvibRel) := by
    rw [esbgkGaussianVib_apply, Real.log_mul h1q_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  rw [hlog_tr, hlog_rot, hlog_vib]; ring

private lemma hasKineticIntegrals_esbgkGaussianParam_moments {δ R T₀ ρ : ℝ} (hδ : 0 < δ)
    (hR : 0 < R) (hT₀ : 0 < T₀) (u : EuclideanSpace ℝ (Fin 3))
    {Pi : Matrix (Fin 3) (Fin 3) ℝ} (hPi : Pi.PosDef) {TrotRel TvibRel : ℝ}
    (hTrot : 0 < TrotRel) (hTvib : 0 < TvibRel) :
    HasKineticIntegrals (esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel) ∧
    HasKineticIntegrals (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
      ⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ *
        esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i) ∧
    HasKineticIntegrals (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
      ε * esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i) ∧
    HasKineticIntegrals (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
      (i : ℝ) * esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i) := by
  have htr0 := integrable_esbgkGaussianTr ρ u hPi
  have hrot0 := integrableOn_esbgkGaussianRot hδ hR hTrot
  have hvib0 := summable_esbgkGaussianVib hT₀ hTvib
  have hint_quad : Integrable (fun v ↦ ⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ *
      esbgkGaussianTr ρ u Pi v) := by
    have hpt : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        ⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ * esbgkGaussianTr ρ u Pi v) =
        fun v ↦ ∑ a : Fin 3, ∑ b : Fin 3,
          Pi⁻¹ a b * ((v a - u a) * (v b - u b) * esbgkGaussianTr ρ u Pi v) := by
      ext v; rw [inner_toEuclideanLin_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; simp only [PiLp.sub_apply]; ring
    rw [hpt]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦
        (integrable_outer_esbgkGaussianTr ρ u hPi a b).const_mul (Pi⁻¹ a b)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfun : esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel = fun v ε i ↦
        esbgkGaussianTr ρ u Pi v * esbgkGaussianRot δ R TrotRel ε *
          esbgkGaussianVib T₀ TvibRel i := by ext v ε i; rw [esbgkGaussianParam_apply]
    rw [hfun]; exact hasKineticIntegrals_prod htr0 hrot0 hvib0
  · have hfun : (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
        ⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ *
          esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i) =
        fun v ε i ↦ (⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ * esbgkGaussianTr ρ u Pi v) *
          esbgkGaussianRot δ R TrotRel ε * esbgkGaussianVib T₀ TvibRel i := by
      ext v ε i; rw [esbgkGaussianParam_apply]; ring
    rw [hfun]; exact hasKineticIntegrals_prod hint_quad hrot0 hvib0
  · have hfun : (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
        ε * esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i) =
        fun v ε i ↦ esbgkGaussianTr ρ u Pi v * (ε * esbgkGaussianRot δ R TrotRel ε) *
          esbgkGaussianVib T₀ TvibRel i := by ext v ε i; rw [esbgkGaussianParam_apply]; ring
    rw [hfun]
    exact hasKineticIntegrals_prod htr0 (integrableOn_energy_esbgkGaussianRot hδ hR hTrot) hvib0
  · have hfun : (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
        (i : ℝ) * esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i) =
        fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
          esbgkGaussianTr ρ u Pi v * esbgkGaussianRot δ R TrotRel ε *
            ((i : ℝ) * esbgkGaussianVib T₀ TvibRel i) := by
      ext v ε i; rw [esbgkGaussianParam_apply]; ring
    rw [hfun]; exact hasKineticIntegrals_prod htr0 hrot0 (summable_coe_esbgkGaussianVib hT₀ hTvib)

private lemma moments_esbgkGaussianParam {δ R T₀ ρ : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hT₀ : 0 < T₀) (u : EuclideanSpace ℝ (Fin 3))
    {Pi : Matrix (Fin 3) (Fin 3) ℝ} (hPi : Pi.PosDef) {TrotRel TvibRel : ℝ}
    (hTrot : 0 < TrotRel) (hTvib : 0 < TvibRel) :
    kineticIntegral (esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel) = ρ ∧
    kineticIntegral (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
      ⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ *
        esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i) = 3 * ρ ∧
    kineticIntegral (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
      ε * esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i) = ρ * eRot δ R TrotRel ∧
    kineticIntegral (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
      (i : ℝ) * esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i) =
      ρ * (eVib R T₀ TvibRel / (R * T₀)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfun : esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel = fun v ε i ↦
        esbgkGaussianTr ρ u Pi v * esbgkGaussianRot δ R TrotRel ε *
          esbgkGaussianVib T₀ TvibRel i := by ext v ε i; rw [esbgkGaussianParam_apply]
    rw [hfun, kineticIntegral_prod, integral_esbgkGaussianTr ρ u hPi,
      integral_esbgkGaussianRot hδ hR hTrot, tsum_esbgkGaussianVib hT₀ hTvib]; ring
  · have hfun : (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
        ⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ *
          esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i) =
        fun v ε i ↦ (⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ * esbgkGaussianTr ρ u Pi v) *
          esbgkGaussianRot δ R TrotRel ε * esbgkGaussianVib T₀ TvibRel i := by
      ext v ε i; rw [esbgkGaussianParam_apply]; ring
    rw [hfun, kineticIntegral_prod, integral_quad_inv_esbgkGaussianTr ρ u hPi,
      integral_esbgkGaussianRot hδ hR hTrot, tsum_esbgkGaussianVib hT₀ hTvib]; ring
  · have hfun : (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
        ε * esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i) =
        fun v ε i ↦ esbgkGaussianTr ρ u Pi v * (ε * esbgkGaussianRot δ R TrotRel ε) *
          esbgkGaussianVib T₀ TvibRel i := by ext v ε i; rw [esbgkGaussianParam_apply]; ring
    rw [hfun, kineticIntegral_prod, integral_esbgkGaussianTr ρ u hPi,
      integral_energy_esbgkGaussianRot hδ hR hTrot, tsum_esbgkGaussianVib hT₀ hTvib]; ring
  · have hfun : (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
        (i : ℝ) * esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i) =
        fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
          (R * T₀)⁻¹ * (esbgkGaussianTr ρ u Pi v * esbgkGaussianRot δ R TrotRel ε *
            ((i : ℝ) * R * T₀ * esbgkGaussianVib T₀ TvibRel i)) := by
      ext v ε i; rw [esbgkGaussianParam_apply]; field_simp [hR.ne', hT₀.ne']
    rw [hfun, kineticIntegral_const_mul, kineticIntegral_prod, integral_esbgkGaussianTr ρ u hPi,
      integral_esbgkGaussianRot hδ hR hTrot, tsum_energy_esbgkGaussianVib hT₀ hTvib]
    field_simp [hR.ne', hT₀.ne']

/-- Explicit evaluation of the Boltzmann entropy of the ES-BGK target Gaussian equals
`minEntropyValue`. -/
theorem boltzmannEntropy_esbgkGaussianParam_eq {δ R T₀ ρ : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hT₀ : 0 < T₀) (hρ : 0 < ρ) (u : EuclideanSpace ℝ (Fin 3))
    {Pi : Matrix (Fin 3) (Fin 3) ℝ} (hPi : Pi.PosDef) {TrotRel TvibRel : ℝ}
    (hTrot : 0 < TrotRel) (hTvib : 0 < TvibRel) :
    boltzmannEntropy δ (esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel) =
      minEntropyValue δ R T₀ ρ Pi TrotRel TvibRel := by
  let G := esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel
  let c₀ : ℝ :=
    Real.log ρ - (3 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log Pi.det -
      Real.log (Real.Gamma (δ / 2)) - (δ / 2) * Real.log (R * TrotRel) +
      Real.log (1 - Real.exp (-T₀ / TvibRel)) - 1
  obtain ⟨hG_mass, hG_quad, hG_rot, hG_vib⟩ :=
    hasKineticIntegrals_esbgkGaussianParam_moments hδ hR hT₀ u hPi hTrot hTvib
  obtain ⟨hval_mass, hval_quad, hval_rot, hval_vib⟩ :=
    moments_esbgkGaussianParam hδ hR hT₀ u hPi hTrot hTvib
  have hdecomp : (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
      G v ε i * Real.log (G v ε i / ε ^ (δ / 2 - 1)) - G v ε i) =
      fun v ε i ↦ (c₀ * G v ε i - (1 / 2) * (⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ * G v ε i)) -
        ((R * TrotRel)⁻¹ * (ε * G v ε i) + (T₀ / TvibRel) * ((i : ℝ) * G v ε i)) := by
    ext v ε i
    by_cases hε : 0 < ε
    · rw [log_esbgkGaussianParam_div_rpow hδ hR hT₀ hρ u hPi hTrot hTvib v hε i]
      dsimp only [c₀]; ring
    · have hrot0 : esbgkGaussianRot δ R TrotRel ε = 0 := by
        rw [esbgkGaussianRot_def, ite_eq_right_iff]; exact fun h ↦ (hε h).elim
      simp [G, esbgkGaussianParam_apply, hrot0]
  rw [boltzmannEntropy_apply]
  change kineticIntegral (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
    G v ε i * Real.log (G v ε i / ε ^ (δ / 2 - 1)) - G v ε i) = _
  rw [hdecomp,
    kineticIntegral_sub ((hG_mass.const_mul c₀).sub (hG_quad.const_mul (1 / 2)))
      ((hG_rot.const_mul (R * TrotRel)⁻¹).add (hG_vib.const_mul (T₀ / TvibRel))),
    kineticIntegral_sub (hG_mass.const_mul c₀) (hG_quad.const_mul (1 / 2)),
    kineticIntegral_add (hG_rot.const_mul (R * TrotRel)⁻¹) (hG_vib.const_mul (T₀ / TvibRel)),
    kineticIntegral_const_mul, kineticIntegral_const_mul, kineticIntegral_const_mul,
    kineticIntegral_const_mul, hval_mass, hval_quad, hval_rot, hval_vib,
    minEntropyValue_apply, totalEntropyConstDensity_apply, sTr_apply, sRot_apply, sVib_apply,
    entropyConst_apply]
  have hdet_pos : 0 < Pi.det := hPi.det_pos
  have hrt_pos : 0 < R * TrotRel := mul_pos hR hTrot
  have hexp_pos : 0 < Real.exp (T₀ / TvibRel) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hT₀ hTvib))
  have hs_tr : Real.log ((3 / 2) * Pi.det ^ ((1 : ℝ) / 3)) =
      Real.log (3 / 2) + (1 / 3) * Real.log Pi.det := by
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hdet_pos _).ne', Real.log_rpow hdet_pos]
  have hs_rot : Real.log (eRot δ R TrotRel) = Real.log (δ / 2) + Real.log (R * TrotRel) := by
    rw [eRot_apply, mul_assoc, Real.log_mul (half_pos hδ).ne' hrt_pos.ne']
  have hs_vib :
      Real.log (1 + eVib R T₀ TvibRel / (R * T₀)) +
        (eVib R T₀ TvibRel / (R * T₀)) * Real.log (1 + R * T₀ / eVib R T₀ TvibRel) =
      -Real.log (1 - Real.exp (-T₀ / TvibRel)) +
        (eVib R T₀ TvibRel / (R * T₀)) * (T₀ / TvibRel) := by
    have h1 : 1 + R * T₀ / eVib R T₀ TvibRel = Real.exp (T₀ / TvibRel) := by
      rw [eVib_apply]; field_simp [hR.ne', hT₀.ne', hexp_pos.ne']; ring
    have hexp_inv : Real.exp (T₀ / TvibRel) * Real.exp (-(T₀ / TvibRel)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : (1 + eVib R T₀ TvibRel / (R * T₀)) * (1 - Real.exp (-T₀ / TvibRel)) = 1 := by
      rw [eVib_apply, neg_div]
      have hnum : 1 + (R * T₀ / (Real.exp (T₀ / TvibRel) - 1)) / (R * T₀) =
          Real.exp (T₀ / TvibRel) / (Real.exp (T₀ / TvibRel) - 1) := by
        field_simp [hR.ne', hT₀.ne', hexp_pos.ne']; ring
      rw [hnum, div_mul_eq_mul_div, mul_sub, mul_one, hexp_inv]; field_simp [hexp_pos.ne']
    have h1q_pos : 0 < 1 - Real.exp (-T₀ / TvibRel) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT₀) hTvib))
    have hpos_lhs : 0 < 1 + eVib R T₀ TvibRel / (R * T₀) := by
      have : 0 < eVib R T₀ TvibRel := eVib_pos hR hT₀ hTvib; positivity
    have hlog2 : Real.log (1 + eVib R T₀ TvibRel / (R * T₀)) =
        -Real.log (1 - Real.exp (-T₀ / TvibRel)) := by
      have := congr_arg Real.log h2
      rw [Real.log_mul hpos_lhs.ne' h1q_pos.ne', Real.log_one] at this; linarith
    rw [h1, Real.log_exp, hlog2]
  have hlog_4pi3 : Real.log (4 * Real.pi / 3) = Real.log (2 * Real.pi) - Real.log (3 / 2) := by
    rw [← Real.log_div (by positivity) (by norm_num)]; congr 1; ring
  have herot_div : (R * TrotRel)⁻¹ * (ρ * eRot δ R TrotRel) = (δ / 2) * ρ := by
    rw [eRot_apply]; field_simp [hR.ne', hTrot.ne']
  rw [hs_tr, hs_rot, hs_vib, hlog_4pi3, herot_div]; dsimp only [c₀]
  field_simp [hR.ne', hT₀.ne']; ring

private lemma kineticIntegral_nonpos {φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hnonpos : ∀ v ε i, 0 < ε → φ v ε i ≤ 0) :
    kineticIntegral φ ≤ 0 := by
  rw [kineticIntegral_apply]
  exact tsum_nonpos fun i ↦ integral_nonpos fun v ↦
    setIntegral_nonpos measurableSet_Ioi fun ε hε ↦ hnonpos v ε i hε

private lemma hasKineticIntegrals_congr_Ioi {φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hφ : HasKineticIntegrals φ)
    (heq : ∀ (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ), 0 < ε → φ v ε i = ψ v ε i) :
    HasKineticIntegrals ψ where
  rot_integrable i v :=
    (hφ.rot_integrable i v).congr_fun (fun ε hε ↦ heq v ε i hε) measurableSet_Ioi
  vel_integrable i := by
    have hfun : (fun v ↦ ∫ ε in Ioi (0 : ℝ), ψ v ε i) =
        fun v ↦ ∫ ε in Ioi (0 : ℝ), φ v ε i := by
      ext v; exact setIntegral_congr_fun measurableSet_Ioi fun ε hε ↦ (heq v ε i hε).symm
    rw [hfun]; exact hφ.vel_integrable i
  vib_summable := by
    have hfun : (fun i : ℕ ↦ ∫ v, ∫ ε in Ioi (0 : ℝ), ψ v ε i) =
        fun i : ℕ ↦ ∫ v, ∫ ε in Ioi (0 : ℝ), φ v ε i := by
      ext i; congr 1; ext v
      exact setIntegral_congr_fun measurableSet_Ioi fun ε hε ↦ (heq v ε i hε).symm
    rw [hfun]; exact hφ.vib_summable

private lemma quadInvExpansion_eq {u : EuclideanSpace ℝ (Fin 3)}
    {Θ : Matrix (Fin 3) (Fin 3) ℝ} {φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ} :
    (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
      ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * φ v ε i) =
    fun v ε i ↦
      (Θ⁻¹ 0 0 * ((v 0 - u 0) * (v 0 - u 0) * φ v ε i) +
        Θ⁻¹ 0 1 * ((v 0 - u 0) * (v 1 - u 1) * φ v ε i) +
        Θ⁻¹ 0 2 * ((v 0 - u 0) * (v 2 - u 2) * φ v ε i)) +
      (Θ⁻¹ 1 0 * ((v 1 - u 1) * (v 0 - u 0) * φ v ε i) +
        Θ⁻¹ 1 1 * ((v 1 - u 1) * (v 1 - u 1) * φ v ε i) +
        Θ⁻¹ 1 2 * ((v 1 - u 1) * (v 2 - u 2) * φ v ε i)) +
      (Θ⁻¹ 2 0 * ((v 2 - u 2) * (v 0 - u 0) * φ v ε i) +
        Θ⁻¹ 2 1 * ((v 2 - u 2) * (v 1 - u 1) * φ v ε i) +
        Θ⁻¹ 2 2 * ((v 2 - u 2) * (v 2 - u 2) * φ v ε i)) := by
  ext v ε i; rw [inner_toEuclideanLin_eq_sum, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, PiLp.sub_apply]; ring

private lemma hasKineticIntegrals_quad_inv_of_realizes {δ R T₀ ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} {Θ : Matrix (Fin 3) (Fin 3) ℝ} {Trot Tvib : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hφ : RealizesMoments δ R T₀ ρ u Θ Trot Tvib φ) :
    HasKineticIntegrals
      (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
        ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * φ v ε i) := by
  rw [quadInvExpansion_eq]
  exact
    ((((hφ.int_cov 0 0).const_mul (Θ⁻¹ 0 0)).add ((hφ.int_cov 0 1).const_mul (Θ⁻¹ 0 1))).add
      ((hφ.int_cov 0 2).const_mul (Θ⁻¹ 0 2))).add
    ((((hφ.int_cov 1 0).const_mul (Θ⁻¹ 1 0)).add ((hφ.int_cov 1 1).const_mul (Θ⁻¹ 1 1))).add
      ((hφ.int_cov 1 2).const_mul (Θ⁻¹ 1 2))) |>.add
    ((((hφ.int_cov 2 0).const_mul (Θ⁻¹ 2 0)).add ((hφ.int_cov 2 1).const_mul (Θ⁻¹ 2 1))).add
      ((hφ.int_cov 2 2).const_mul (Θ⁻¹ 2 2)))

private lemma kineticIntegral_quad_inv_of_realizes {δ R T₀ ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} {Θ : Matrix (Fin 3) (Fin 3) ℝ} {Trot Tvib : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hΘ : Θ.PosDef) (hφ : RealizesMoments δ R T₀ ρ u Θ Trot Tvib φ) :
    kineticIntegral
      (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
        ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * φ v ε i) = 3 * ρ := by
  have hi0 := (((hφ.int_cov 0 0).const_mul (Θ⁻¹ 0 0)).add
    ((hφ.int_cov 0 1).const_mul (Θ⁻¹ 0 1))).add ((hφ.int_cov 0 2).const_mul (Θ⁻¹ 0 2))
  have hi1 := (((hφ.int_cov 1 0).const_mul (Θ⁻¹ 1 0)).add
    ((hφ.int_cov 1 1).const_mul (Θ⁻¹ 1 1))).add ((hφ.int_cov 1 2).const_mul (Θ⁻¹ 1 2))
  have hi2 := (((hφ.int_cov 2 0).const_mul (Θ⁻¹ 2 0)).add
    ((hφ.int_cov 2 1).const_mul (Θ⁻¹ 2 1))).add ((hφ.int_cov 2 2).const_mul (Θ⁻¹ 2 2))
  rw [quadInvExpansion_eq, kineticIntegral_add (hi0.add hi1) hi2, kineticIntegral_add hi0 hi1,
    kineticIntegral_add (((hφ.int_cov 0 0).const_mul (Θ⁻¹ 0 0)).add
      ((hφ.int_cov 0 1).const_mul (Θ⁻¹ 0 1))) ((hφ.int_cov 0 2).const_mul (Θ⁻¹ 0 2)),
    kineticIntegral_add ((hφ.int_cov 0 0).const_mul (Θ⁻¹ 0 0))
      ((hφ.int_cov 0 1).const_mul (Θ⁻¹ 0 1)),
    kineticIntegral_add (((hφ.int_cov 1 0).const_mul (Θ⁻¹ 1 0)).add
      ((hφ.int_cov 1 1).const_mul (Θ⁻¹ 1 1))) ((hφ.int_cov 1 2).const_mul (Θ⁻¹ 1 2)),
    kineticIntegral_add ((hφ.int_cov 1 0).const_mul (Θ⁻¹ 1 0))
      ((hφ.int_cov 1 1).const_mul (Θ⁻¹ 1 1)),
    kineticIntegral_add (((hφ.int_cov 2 0).const_mul (Θ⁻¹ 2 0)).add
      ((hφ.int_cov 2 1).const_mul (Θ⁻¹ 2 1))) ((hφ.int_cov 2 2).const_mul (Θ⁻¹ 2 2)),
    kineticIntegral_add ((hφ.int_cov 2 0).const_mul (Θ⁻¹ 2 0))
      ((hφ.int_cov 2 1).const_mul (Θ⁻¹ 2 1))]
  simp only [kineticIntegral_const_mul, hφ.cov_eq]
  have htr3 := trace_inv_mul_eq_three hΘ
  simp only [Fin.sum_univ_three] at htr3
  linear_combination ρ * htr3

/-- Minimum entropy principle: for any distribution `φ` realizing `(ρ, u, Θ, T_{rot}, T_{vib})`
and strictly positive on `ε > 0`, `minEntropyValue δ R T₀ ρ Θ Trot Tvib ≤ boltzmannEntropy δ φ`. -/
theorem boltzmannEntropy_ge_minEntropyValue {δ R T₀ ρ : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hT₀ : 0 < T₀) (hρ : 0 < ρ) (u : EuclideanSpace ℝ (Fin 3))
    {Θ : Matrix (Fin 3) (Fin 3) ℝ} (hΘ : Θ.PosDef) {Trot Tvib : ℝ}
    (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ} (hφ_pos : ∀ v ε i, 0 < ε → 0 < φ v ε i)
    (hφ : RealizesMoments δ R T₀ ρ u Θ Trot Tvib φ) :
    minEntropyValue δ R T₀ ρ Θ Trot Tvib ≤ boltzmannEntropy δ φ := by
  rw [← boltzmannEntropy_esbgkGaussianParam_eq hδ hR hT₀ hρ u hΘ hTrot hTvib]
  let G := esbgkGaussianParam δ R T₀ ρ u Θ Trot Tvib
  let c₁ : ℝ :=
    Real.log ρ - (3 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log Θ.det -
      Real.log (Real.Gamma (δ / 2)) - (δ / 2) * Real.log (R * Trot) +
      Real.log (1 - Real.exp (-T₀ / Tvib))
  obtain ⟨hG_mass, hG_quad, hG_rot, hG_vib⟩ :=
    hasKineticIntegrals_esbgkGaussianParam_moments (ρ := ρ) hδ hR hT₀ u hΘ hTrot hTvib
  obtain ⟨hval_mass, hval_quad, hval_rot, hval_vib⟩ :=
    moments_esbgkGaussianParam (ρ := ρ) hδ hR hT₀ u hΘ hTrot hTvib
  have hφ_quad := hasKineticIntegrals_quad_inv_of_realizes hφ
  have hφ_vib' : HasKineticIntegrals
      (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦ (i : ℝ) * φ v ε i) := by
    have hfun : (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦ (i : ℝ) * φ v ε i) =
        fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
          (R * T₀)⁻¹ * ((i : ℝ) * R * T₀ * φ v ε i) := by
      ext v ε i; field_simp [hR.ne', hT₀.ne']
    rw [hfun]
    exact hφ.int_vib.const_mul _
  let L : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ := fun v ε i ↦
    (c₁ * (G v ε i - φ v ε i) -
      (1 / 2) * (⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * G v ε i -
        ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * φ v ε i)) -
    ((R * Trot)⁻¹ * (ε * G v ε i - ε * φ v ε i) +
      (T₀ / Tvib) * ((i : ℝ) * G v ε i - (i : ℝ) * φ v ε i))
  have hL_int : HasKineticIntegrals L :=
    (((hG_mass.sub hφ.int_mass).const_mul c₁).sub
      ((hG_quad.sub hφ_quad).const_mul (1 / 2))).sub
      (((hG_rot.sub hφ.int_rot).const_mul (R * Trot)⁻¹).add
        ((hG_vib.sub hφ_vib').const_mul (T₀ / Tvib)))
  have hL_zero : kineticIntegral L = 0 := by
    dsimp only [L]
    rw [kineticIntegral_sub
        (((hG_mass.sub hφ.int_mass).const_mul c₁).sub
          ((hG_quad.sub hφ_quad).const_mul (1 / 2)))
        (((hG_rot.sub hφ.int_rot).const_mul (R * Trot)⁻¹).add
          ((hG_vib.sub hφ_vib').const_mul (T₀ / Tvib))),
      kineticIntegral_sub ((hG_mass.sub hφ.int_mass).const_mul c₁)
        ((hG_quad.sub hφ_quad).const_mul (1 / 2)),
      kineticIntegral_add ((hG_rot.sub hφ.int_rot).const_mul (R * Trot)⁻¹)
        ((hG_vib.sub hφ_vib').const_mul (T₀ / Tvib)),
      kineticIntegral_const_mul, kineticIntegral_const_mul, kineticIntegral_const_mul,
      kineticIntegral_const_mul,
      kineticIntegral_sub hG_mass hφ.int_mass,
      kineticIntegral_sub hG_quad hφ_quad,
      kineticIntegral_sub hG_rot hφ.int_rot,
      kineticIntegral_sub hG_vib hφ_vib']
    have hφ_quad_val := kineticIntegral_quad_inv_of_realizes hΘ hφ
    have hφ_vib_val : kineticIntegral
        (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦ (i : ℝ) * φ v ε i) =
        ρ * (eVib R T₀ Tvib / (R * T₀)) := by
      have hfun : (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦ (i : ℝ) * φ v ε i) =
          fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
            (R * T₀)⁻¹ * ((i : ℝ) * R * T₀ * φ v ε i) := by
        ext v ε i; field_simp [hR.ne', hT₀.ne']
      rw [hfun, kineticIntegral_const_mul, hφ.vib_eq]
      field_simp [hR.ne', hT₀.ne']
    rw [hval_mass, hφ.mass_eq, hval_quad, hφ_quad_val, hval_rot, hφ.rot_eq, hval_vib,
      hφ_vib_val]
    ring
  have hG_ent : HasKineticIntegrals
      (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
        G v ε i * Real.log (G v ε i / ε ^ (δ / 2 - 1)) - G v ε i) := by
    refine hasKineticIntegrals_congr_Ioi
      (((hG_mass.const_mul (c₁ - 1)).sub (hG_quad.const_mul (1 / 2))).sub
        ((hG_rot.const_mul (R * Trot)⁻¹).add (hG_vib.const_mul (T₀ / Tvib)))) ?_
    intro v ε i hε
    have hlog := log_esbgkGaussianParam_div_rpow hδ hR hT₀ hρ u hΘ hTrot hTvib v hε i
    dsimp only [G, c₁]
    rw [hlog]
    ring
  let D : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ := fun v ε i ↦
    (G v ε i * Real.log (G v ε i / ε ^ (δ / 2 - 1)) - G v ε i) -
      (φ v ε i * Real.log (φ v ε i / ε ^ (δ / 2 - 1)) - φ v ε i) - L v ε i
  have hD_int : HasKineticIntegrals D := (hG_ent.sub hφ.int_entropy).sub hL_int
  have hD_nonpos : ∀ (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ), 0 < ε → D v ε i ≤ 0 := by
    intro v ε i hε
    have hG_pos : 0 < G v ε i := by
      dsimp only [G]
      rw [esbgkGaussianParam_apply, esbgkGaussianTr_eq_formula ρ u hΘ v,
        esbgkGaussianRot_of_pos hε, esbgkGaussianVib_apply]
      have hdet2pi : 0 < ((2 * Real.pi) • Θ).det := by
        rw [Matrix.det_smul, Fintype.card_fin]; have := hΘ.det_pos; positivity
      have hgam : 0 < Real.Gamma (δ / 2) := Real.Gamma_pos_of_pos (half_pos hδ)
      have hrt : 0 < R * Trot := mul_pos hR hTrot
      have hq1 : Real.exp (-T₀ / Tvib) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT₀) hTvib)
      positivity
    have hφ_p : 0 < φ v ε i := hφ_pos v ε i hε
    have hlogG : Real.log (G v ε i / ε ^ (δ / 2 - 1)) =
        c₁ - (1 / 2) * ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ -
          ε / (R * Trot) - (i : ℝ) * (T₀ / Tvib) :=
      log_esbgkGaussianParam_div_rpow hδ hR hT₀ hρ u hΘ hTrot hTvib v hε i
    have hL_eq : L v ε i = (G v ε i - φ v ε i) * Real.log (G v ε i / ε ^ (δ / 2 - 1)) := by
      dsimp only [L]
      rw [hlogG]
      ring
    have hD_eq : D v ε i = φ v ε i - G v ε i - φ v ε i * Real.log (φ v ε i / G v ε i) := by
      dsimp only [D]
      rw [hL_eq, Real.log_div hG_pos.ne' (Real.rpow_pos_of_pos hε _).ne',
        Real.log_div hφ_p.ne' (Real.rpow_pos_of_pos hε _).ne',
        Real.log_div hφ_p.ne' hG_pos.ne']
      ring
    rw [hD_eq]
    have hx : 0 < φ v ε i / G v ε i := div_pos hφ_p hG_pos
    have hlog_ineq : 1 - (φ v ε i / G v ε i)⁻¹ ≤ Real.log (φ v ε i / G v ε i) :=
      Real.one_sub_inv_le_log_of_pos hx
    have hmul := mul_le_mul_of_nonneg_left hlog_ineq hφ_p.le
    have hlhs : φ v ε i * (1 - (φ v ε i / G v ε i)⁻¹) = φ v ε i - G v ε i := by
      field_simp [hG_pos.ne', hφ_p.ne']
    linarith
  have hdiff : boltzmannEntropy δ G - boltzmannEntropy δ φ =
      kineticIntegral L + kineticIntegral D := by
    rw [boltzmannEntropy_apply, boltzmannEntropy_apply,
      ← kineticIntegral_sub hG_ent hφ.int_entropy, ← kineticIntegral_add hL_int hD_int]
    congr 1; ext v ε i; dsimp only [D]; ring
  have hle0 : boltzmannEntropy δ G - boltzmannEntropy δ φ ≤ 0 := by
    rw [hdiff, hL_zero, zero_add]
    exact kineticIntegral_nonpos hD_nonpos
  linarith

end Papers.arxiv_2202_10906
