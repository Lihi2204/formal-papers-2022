module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Pijnenburg, Giulia Cusin, Cyril
   Pitrou, Jean-Philippe Uzan, "Rutherford scattering of quantum and classical fields",
   arXiv:2211.14113 (v1), https://arxiv.org/abs/2211.14113. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2211_14113.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ImaginaryAsymptotics
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.LegendrePowerExpansion
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2211_14113.BornAndCrossSection
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Large-Distance Asymptotic Expansion and Multipole Coulomb Theory

Formalization of Section 3.2 (large-$\rho s$ asymptotic expansion, non-commutativity of the
$\rho \to +\infty$ and $\theta \to 0$ limits, and scattering amplitude factorizations) and
Section 4.1 (Rayleigh–Bauer plane-wave expansion, 3D spherical Legendre eigenfunctions,
multipole Coulomb wave equations, regular radial Coulomb solutions, Coulomb phase shifts,
large-$\rho$ partial-wave asymptotics, and the $\gamma = 0$ spherical Bessel limit) of
Pijnenburg, Cusin, Pitrou, and Uzan, *Rutherford scattering of quantum and classical fields*
(`arXiv:2211.14113v1`), proved under standard Lean axioms.

## Main declarations
- `isBigO_exactWavefunctionSpherical_sub_approx_comap`,
  `isBigO_exactWavefunctionSpherical_sub_approx`, `isBigO_exactWavefunction_sub_distorted_ray`
- `tendsto_exactWavefunctionSpherical_nhds_zero`,
  `tendsto_norm_distortedScatteredTerm_nhdsNE_zero`,
  `tendsto_norm_approxWavefunction_noBackreaction_nhdsNE_zero`,
  `tendsto_norm_approxWavefunction_nhdsNE_zero`,
  `frequently_lt_norm_approxWavefunction_nhdsNE_zero`,
  `not_tendsto_approxWavefunction_nhdsNE_zero`,
  `frequently_norm_approxWavefunction_eq_one_of_abs_eq_one`
- `rutherfordAmplitude_eq_bornAmplitude_mul`, `norm_rutherfordAmplitudePhased`,
  `norm_sq_rutherfordAmplitudePhased`, `distortedScatteredTerm_eq_phased_mul_coulombRadial`,
  `distortedScatteredWave3D_eq_phased_mul_coulombRadial`
- `hasSum_planeWave_legendre_sphericalBesselJ`,
  `tendstoUniformly_planeWave_legendre_sphericalBesselJ`,
  `hasSum_incidentPlaneWave3D_legendre_sphericalBesselJ`
- `laplacian_legendre_cos_polar`, `schrodingerEq_coulomb_multipole_iff`,
  `coulombPartialWaveODE_div_iff`, `regularCoulombRadial_zero`, `regularCoulombRadial_ode`,
  `coulombPartialWave_ode`, `schrodingerEq_coulomb_partialWave_mul_legendre`
- `coulombPhaseShift`, `Gamma_eq_norm_mul_exp_coulombPhaseShift`,
  `exp_two_mul_I_coulombPhaseShift`, `exists_real_coulombPhaseShift`,
  `coulombAsymptoticConst`, `coulombAsymptoticConst_coulombNormConst`,
  `isBigO_regularCoulombRadial_div_sub_asymptotic`, `isBigO_coulombPartialWave_sub_asymptotic`,
  `coulombPartialWave_zero_gamma`, `isBigO_sphericalBesselJ_mode_sub_asymptotic`

## Source correspondence
- `DraftRutherford.tex` (`arXiv:2211.14113v1`):
  Section 3.2 (lines 300–357) and Section 4.1 (, lines 503–589).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2211_14113

open Asymptotics Filter InnerProductSpace MeasureTheory Polynomial Real Set
open scoped ContDiff Laplacian Nat Real Topology

/-! ### 1. Large-`ρ s` Asymptotic Expansion and Forward-Limit Non-Commutativity -/

private noncomputable def kummerRutherfordProfile (γ u : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((γ * Real.log u : ℝ) : ℂ)) *
      (1 - Complex.I * ((γ ^ 2 / u : ℝ) : ℂ)) -
    ((γ / u : ℝ) : ℂ) * coulombPhaseFactor 0 γ *
      Complex.exp (Complex.I * ((u - γ * Real.log u : ℝ) : ℂ))

private lemma exactWavefunctionSpherical_sub_approx_eq (γ ρ θ : ℝ) :
    exactWavefunctionSpherical γ ρ θ - approxWavefunction γ ρ θ =
      Complex.exp (Complex.I * ((ρ * Real.cos θ : ℝ) : ℂ)) *
        (exactNormConst γ *
            Complex.kummerM (-Complex.I * (γ : ℂ)) 1
              (Complex.I * ((ρ * angularVar θ : ℝ) : ℂ)) -
          kummerRutherfordProfile γ (ρ * angularVar θ)) := by
  rw [exactWavefunctionSpherical_def, approxWavefunction_def,
    distortedPlaneWaveBackreaction_def, distortedPlaneWave_def, kummerRutherfordProfile,
    show 1 - angularVar θ = Real.cos θ by rw [angularVar_def]; ring]
  set L : ℝ := Real.log (ρ * angularVar θ)
  have hexp1 : Complex.exp (Complex.I * ((ρ * Real.cos θ : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((γ * L : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((ρ * Real.cos θ + γ * L : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  have hexp2 : Complex.exp (Complex.I * ((ρ * Real.cos θ : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((ρ * angularVar θ - γ * L : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((ρ - γ * L : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
      show ρ * Real.cos θ + (ρ * angularVar θ - γ * L) = ρ - γ * L by rw [angularVar_def]; ring]
  rw [← hexp1, ← hexp2]; ring

private lemma isBigO_kummerRutherfordProfile_remainder (γ : ℝ) :
    (fun u : ℝ ↦ exactNormConst γ *
        Complex.kummerM (-Complex.I * (γ : ℂ)) 1 (Complex.I * (u : ℂ)) -
      kummerRutherfordProfile γ u) =O[atTop] fun u : ℝ ↦ u ^ (-2 : ℤ) := by
  by_cases hγ : γ = 0
  · subst hγ
    refine (Asymptotics.isBigO_zero (fun u : ℝ ↦ u ^ (-2 : ℤ)) atTop).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u _ using by simp [kummerRutherfordProfile]
  · have hb : ∀ n : ℕ, (1 : ℂ) + (n : ℂ) ≠ 0 := fun n h ↦ by
      have hre := congr_arg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
    let a : ℂ := -Complex.I * (γ : ℂ)
    have hk := (Complex.isBigO_kummerM_mul_I_sub_asymptoticSum a hb 2).const_mul_left
      (exactNormConst γ)
    rw [show max (a.re - (1 : ℂ).re) (-a.re) - ((2 : ℕ) : ℝ) = -2 by simp [a]] at hk
    have hk_zpow : (fun u : ℝ ↦ exactNormConst γ *
        (Complex.kummerM a 1 (Complex.I * (u : ℂ)) -
          (Complex.kummerAsymptoticSumPos a 1 2 (Complex.I * (u : ℂ)) +
            Complex.kummerAsymptoticSumNegUpper a 1 2 (Complex.I * (u : ℂ)))))
        =O[atTop] fun u : ℝ ↦ u ^ (-2 : ℤ) :=
      hk.congr' EventuallyEq.rfl (by
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u _
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast])
    let c₀ : ℂ := exactNormConst γ * (Complex.Gamma a)⁻¹ *
      Complex.exp (π * (γ : ℂ) / 2) * (1 + Complex.I * (γ : ℂ)) ^ 2
    let tail : ℝ → ℂ := fun u ↦ exactNormConst γ *
      ((Complex.Gamma a)⁻¹ * Complex.exp (Complex.I * (u : ℂ)) *
        (Complex.I * (u : ℂ)) ^ (a - 1) *
        ((1 + Complex.I * (γ : ℂ)) ^ 2 / (Complex.I * (u : ℂ))))
    have htail : tail =O[atTop] fun u : ℝ ↦ u ^ (-2 : ℤ) := by
      rw [Asymptotics.isBigO_iff]; refine ⟨‖c₀‖, ?_⟩
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u)
      have huC : Complex.I * (u : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne')
      dsimp only [tail, a]
      rw [sub_eq_add_neg (-Complex.I * (γ : ℂ)) 1, Complex.cpow_add _ _ huC,
        Complex.cpow_neg_one, Complex.I_mul_ofReal_cpow_neg_I_mul hu,
        div_eq_mul_inv ((1 + Complex.I * (γ : ℂ)) ^ 2)]
      set E₁ : ℂ := Complex.exp (Complex.I * (u : ℂ))
      set E₂ : ℂ := Complex.exp (-Complex.I * (γ : ℂ) * (Real.log u : ℂ))
      set w : ℂ := (Complex.I * (u : ℂ))⁻¹
      have hE₁ : ‖E₁‖ = 1 := by simp [E₁]
      have hE₂ : ‖E₂‖ = 1 := by
        rw [show E₂ = Complex.exp (((-(γ * Real.log u) : ℝ) : ℂ) * Complex.I) by
          dsimp only [E₂]; congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have hw : ‖w * w‖ = ‖u ^ (-2 : ℤ)‖ := by
        dsimp only [w]
        rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hu.le, Real.norm_of_nonneg (zpow_nonneg hu.le (-2)),
          zpow_neg, zpow_two, ← mul_inv]
      rw [show exactNormConst γ * ((Complex.Gamma (-Complex.I * (γ : ℂ)))⁻¹ * E₁ *
          (Complex.exp (π * (γ : ℂ) / 2) * E₂ * w) * ((1 + Complex.I * (γ : ℂ)) ^ 2 * w)) =
          c₀ * E₁ * E₂ * (w * w) by dsimp only [c₀, a]; ring,
        norm_mul, norm_mul, norm_mul, hE₁, hE₂, mul_one, mul_one, hw]
    refine (hk_zpow.add htail).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u)
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have huC : Complex.I * (u : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hu0
    have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
    have ha_ne : a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hγ0
    have hG_pos : Complex.Gamma (1 + Complex.I * (γ : ℂ)) ≠ 0 := by
      simpa using Gamma_nat_add_one_add_I_mul_ne_zero 0 γ
    have hG_neg : Complex.Gamma (1 - Complex.I * (γ : ℂ)) ≠ 0 := by
      simpa using Gamma_nat_add_one_sub_I_mul_ne_zero 0 γ
    have hG_step : (Complex.Gamma a)⁻¹ = a / Complex.Gamma (1 - Complex.I * (γ : ℂ)) := by
      have h1 : Complex.Gamma (1 - Complex.I * (γ : ℂ)) = a * Complex.Gamma a := by
        rw [show (1 : ℂ) - Complex.I * (γ : ℂ) = a + 1 by dsimp only [a]; ring]
        exact Complex.Gamma_add_one a ha_ne
      have hG0 : Complex.Gamma a ≠ 0 := fun h0 ↦ hG_neg (by rw [h1, h0, mul_zero])
      rw [h1]; field_simp [ha_ne, hG0]
    dsimp only [tail]
    rw [Complex.kummerAsymptoticSumPos_two, Complex.kummerAsymptoticSumNegUpper_two,
      Complex.Gamma_one, one_mul, one_mul,
      show (1 : ℂ) - a = 1 + Complex.I * (γ : ℂ) by dsimp only [a]; ring, ← sq]
    have hlead_pos : exactNormConst γ *
        ((Complex.Gamma a)⁻¹ * Complex.exp (Complex.I * (u : ℂ)) *
          (Complex.I * (u : ℂ)) ^ (a - 1)) =
        -((γ / u : ℝ) : ℂ) * coulombPhaseFactor 0 γ *
          Complex.exp (Complex.I * ((u - γ * Real.log u : ℝ) : ℂ)) := by
      rw [exactNormConst_def, coulombPhaseFactor_def, hG_step, sub_eq_add_neg a 1,
        Complex.cpow_add _ _ huC, Complex.cpow_neg_one]
      dsimp only [a]; simp only [Nat.cast_zero, zero_add]
      rw [Complex.I_mul_ofReal_cpow_neg_I_mul hu]
      set G_ratio : ℂ :=
        Complex.Gamma (1 + Complex.I * (γ : ℂ)) / Complex.Gamma (1 - Complex.I * (γ : ℂ))
      have hexp_cancel : Complex.exp (-(π * (γ : ℂ) / 2)) * Complex.exp (π * (γ : ℂ) / 2) = 1 := by
        rw [← Complex.exp_add]; simp
      have hexp_phase : Complex.exp (Complex.I * (u : ℂ)) *
          Complex.exp (-Complex.I * (γ : ℂ) * (Real.log u : ℂ)) =
          Complex.exp (Complex.I * ((u - γ * Real.log u : ℝ) : ℂ)) := by
        set L : ℝ := Real.log u
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hdiv_I : (-Complex.I * (γ : ℂ)) * (Complex.I * (u : ℂ))⁻¹ = -((γ / u : ℝ) : ℂ) := by
        push_cast; field_simp [Complex.I_ne_zero, hu0]
      rw [show Complex.exp (-(π * (γ : ℂ) / 2)) * Complex.Gamma (1 + Complex.I * (γ : ℂ)) *
          (-Complex.I * (γ : ℂ) / Complex.Gamma (1 - Complex.I * (γ : ℂ)) *
            Complex.exp (Complex.I * (u : ℂ)) *
            (Complex.exp (π * (γ : ℂ) / 2) *
              Complex.exp (-Complex.I * (γ : ℂ) * (Real.log u : ℂ)) *
              (Complex.I * (u : ℂ))⁻¹)) =
          (Complex.exp (-(π * (γ : ℂ) / 2)) * Complex.exp (π * (γ : ℂ) / 2)) *
            ((-Complex.I * (γ : ℂ)) * (Complex.I * (u : ℂ))⁻¹) * G_ratio *
            (Complex.exp (Complex.I * (u : ℂ)) *
              Complex.exp (-Complex.I * (γ : ℂ) * (Real.log u : ℂ))) by
          dsimp only [G_ratio]; ring,
        hexp_cancel, one_mul, hdiv_I, hexp_phase]
    have hlead_neg : exactNormConst γ *
        ((Complex.Gamma (1 + Complex.I * (γ : ℂ)))⁻¹ * Complex.exp (Complex.I * π * a) *
          (Complex.I * (u : ℂ)) ^ (-a) * (1 - a * (a - 1 + 1) / (Complex.I * (u : ℂ)))) =
        Complex.exp (Complex.I * ((γ * Real.log u : ℝ) : ℂ)) *
          (1 - Complex.I * ((γ ^ 2 / u : ℝ) : ℂ)) := by
      rw [exactNormConst_def, show -a = -Complex.I * (-(γ : ℂ)) by dsimp only [a]; ring,
        Complex.I_mul_ofReal_cpow_neg_I_mul hu (-(γ : ℂ))]
      have hexp_pi : Complex.exp (-(π * (γ : ℂ) / 2)) * Complex.exp (Complex.I * π * a) *
          Complex.exp (π * -(γ : ℂ) / 2) = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_add, show -(π * (γ : ℂ) / 2) +
          Complex.I * π * a + π * -(γ : ℂ) / 2 = 0 by
          dsimp only [a]; ring_nf; rw [Complex.I_sq]; ring, Complex.exp_zero]
      have hbrack : 1 - a * (a - 1 + 1) / (Complex.I * (u : ℂ)) =
          1 - Complex.I * ((γ ^ 2 / u : ℝ) : ℂ) := by
        have hnum : a * (a - 1 + 1) = -((γ : ℂ) ^ 2) := by
          dsimp only [a]; ring_nf; rw [Complex.I_sq]; ring
        rw [hnum]; push_cast; field_simp [Complex.I_ne_zero, hu0]; ring_nf; rw [Complex.I_sq]; ring
      set L : ℝ := Real.log u
      have hexp_L : Complex.exp (-Complex.I * -(γ : ℂ) * (L : ℂ)) =
          Complex.exp (Complex.I * ((γ * L : ℝ) : ℂ)) := by congr 1; push_cast; ring
      rw [hbrack, hexp_L, show Complex.exp (-(π * (γ : ℂ) / 2)) *
          Complex.Gamma (1 + Complex.I * (γ : ℂ)) *
          ((Complex.Gamma (1 + Complex.I * (γ : ℂ)))⁻¹ * Complex.exp (Complex.I * π * a) *
            (Complex.exp (π * -(γ : ℂ) / 2) * Complex.exp (Complex.I * ((γ * L : ℝ) : ℂ))) *
            (1 - Complex.I * ((γ ^ 2 / u : ℝ) : ℂ))) =
          (Complex.Gamma (1 + Complex.I * (γ : ℂ)) *
            (Complex.Gamma (1 + Complex.I * (γ : ℂ)))⁻¹) *
            (Complex.exp (-(π * (γ : ℂ) / 2)) * Complex.exp (Complex.I * π * a) *
              Complex.exp (π * -(γ : ℂ) / 2)) *
            (Complex.exp (Complex.I * ((γ * L : ℝ) : ℂ)) *
              (1 - Complex.I * ((γ ^ 2 / u : ℝ) : ℂ))) by ring,
        mul_inv_cancel₀ hG_pos, hexp_pi, one_mul, one_mul]
    rw [kummerRutherfordProfile]; dsimp only [a] at hlead_pos hlead_neg ⊢
    linear_combination -hlead_pos - hlead_neg

/-- Uniform $O((\rho s)^{-2})$ asymptotic expansion of the exact Rutherford wavefunction around its
leading distorted-wave approximation as the dimensionless combination $\rho s(\theta) \to +\infty$.
-/
theorem isBigO_exactWavefunctionSpherical_sub_approx_comap (γ : ℝ) :
    (fun p : ℝ × ℝ ↦ exactWavefunctionSpherical γ p.1 p.2 - approxWavefunction γ p.1 p.2)
      =O[Filter.comap (fun p : ℝ × ℝ ↦ p.1 * angularVar p.2) atTop]
      fun p : ℝ × ℝ ↦ (p.1 * angularVar p.2) ^ (-2 : ℤ) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ p.1 * angularVar p.2
  rw [← Asymptotics.isBigO_norm_left]
  refine ((isBigO_kummerRutherfordProfile_remainder γ).comp_tendsto
    (tendsto_comap (f := g))).norm_left.congr' ?_ EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun p ↦ by
    dsimp only [Function.comp_apply, g]
    rw [exactWavefunctionSpherical_sub_approx_eq, norm_mul,
      show Complex.I * ((p.1 * Real.cos p.2 : ℝ) : ℂ) =
        ((p.1 * Real.cos p.2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Fixed-angle large-$\rho$ asymptotic expansion of the exact Rutherford wavefunction for any
non-forward angle satisfying $\cos\theta \neq 1$. -/
theorem isBigO_exactWavefunctionSpherical_sub_approx (γ : ℝ) {θ : ℝ} (hθ : Real.cos θ ≠ 1) :
    (fun ρ : ℝ ↦ exactWavefunctionSpherical γ ρ θ - approxWavefunction γ ρ θ)
      =O[atTop] fun ρ : ℝ ↦ (ρ * angularVar θ) ^ (-2 : ℤ) := by
  have htend : Tendsto (fun ρ : ℝ ↦ (ρ, θ)) atTop
      (Filter.comap (fun p : ℝ × ℝ ↦ p.1 * angularVar p.2) atTop) :=
    tendsto_comap_iff.mpr
      (Filter.Tendsto.atTop_mul_const (angularVar_pos_of_cos_ne_one hθ) tendsto_id)
  exact (isBigO_exactWavefunctionSpherical_sub_approx_comap γ).comp_tendsto htend

/-- Three-dimensional ray asymptotic expansion of the exact Rutherford wavefunction along any unit
direction $\mathbf{u} \neq \mathbf{e}_z$ for $k > 0$ as $r \to +\infty$. -/
theorem isBigO_exactWavefunction_sub_distorted_ray {k : ℝ} (hk : 0 < k) (γ : ℝ) {u : Vec3}
    (hu_norm : ‖u‖ = 1) (hu_ne : u ≠ unitZ) :
    (fun r : ℝ ↦ exactWavefunction (k • unitZ) γ (r • u) -
        (distortedPlaneWaveBackreaction3D k γ (r • u) +
          distortedScatteredWave3D k γ (r • u)))
      =O[atTop] fun r : ℝ ↦ r ^ (-2 : ℤ) := by
  have hu2_lt : u 2 < 1 := by
    have hsq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u
      rw [hu_norm, one_pow, Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs, sq_abs, add_assoc] using h.symm
    refine lt_of_le_of_ne (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]) fun hu2 ↦ hu_ne ?_
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    ext i; fin_cases i <;> simp [h0, h1, hu2, unitZ_apply]
  let c : ℝ := k * (1 - u 2)
  have hc : 0 < c := mul_pos hk (sub_pos.mpr hu2_lt)
  have hcomp := (isBigO_kummerRutherfordProfile_remainder γ).comp_tendsto
    (Filter.Tendsto.atTop_mul_const hc tendsto_id)
  have hscale : (fun r : ℝ ↦ (r * c) ^ (-2 : ℤ)) =O[atTop] fun r : ℝ ↦ r ^ (-2 : ℤ) := by
    rw [show (fun r : ℝ ↦ (r * c) ^ (-2 : ℤ)) = fun r : ℝ ↦ c ^ (-2 : ℤ) * r ^ (-2 : ℤ) from
      funext fun r ↦ by rw [mul_zpow, mul_comm]]
    exact (Asymptotics.isBigO_refl (fun r : ℝ ↦ r ^ (-2 : ℤ)) atTop).const_mul_left _
  rw [← Asymptotics.isBigO_norm_left]
  refine (hcomp.trans hscale).norm_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r (hr : 0 < r)
  dsimp only [Function.comp_apply, id_eq, c]
  rw [exactWavefunction_def, distortedPlaneWaveBackreaction3D_def, distortedPlaneWave3D_def,
    distortedScatteredWave3D_def, kummerRutherfordProfile]
  have hkn : ‖k • unitZ‖ = k := by rw [norm_smul, norm_unitZ, mul_one, Real.norm_of_nonneg hk.le]
  have hrn : ‖r • u‖ = r := by rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hr.le]
  have hinner : inner ℝ (k • unitZ) (r • u) = k * (r * u 2) := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_unitZ_left]
  rw [hkn, hrn, hinner, show (r • u) 2 = r * u 2 by simp,
    show k * r - k * (r * u 2) = r * (k * (1 - u 2)) by ring,
    show k * (r - r * u 2) = r * (k * (1 - u 2)) by ring]
  set u_r : ℝ := r * (k * (1 - u 2))
  set L : ℝ := Real.log u_r
  set E : ℂ := Complex.exp (Complex.I * ((k * (r * u 2) : ℝ) : ℂ))
  have hexp1 : E * Complex.exp (Complex.I * ((γ * L : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((k * (r * u 2) + γ * L : ℝ) : ℂ)) := by
    dsimp only [E]; rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  have hexp2 : E * Complex.exp (Complex.I * ((u_r - γ * L : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((k * r - γ * L : ℝ) : ℂ)) := by
    dsimp only [E]; rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
      show k * (r * u 2) + (u_r - γ * L) = k * r - γ * L by dsimp only [u_r]; ring]
  rw [← hexp1, ← hexp2]
  have hE_norm : ‖E‖ = 1 := by
    dsimp only [E]
    rw [show Complex.I * ((k * (r * u 2) : ℝ) : ℂ) =
      ((k * (r * u 2) : ℝ) : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  symm
  rw [show E * exactNormConst γ *
        Complex.kummerM (-Complex.I * (γ : ℂ)) 1 (Complex.I * (u_r : ℂ)) -
      (E * Complex.exp (Complex.I * ((γ * L : ℝ) : ℂ)) *
          (1 - Complex.I * ((γ ^ 2 / u_r : ℝ) : ℂ)) +
        -((γ / u_r : ℝ) : ℂ) * coulombPhaseFactor 0 γ *
          (E * Complex.exp (Complex.I * ((u_r - γ * L : ℝ) : ℂ)))) =
      E * (exactNormConst γ *
        Complex.kummerM (-Complex.I * (γ : ℂ)) 1 (Complex.I * (u_r : ℂ)) -
        (Complex.exp (Complex.I * ((γ * L : ℝ) : ℂ)) *
          (1 - Complex.I * ((γ ^ 2 / u_r : ℝ) : ℂ)) -
        ((γ / u_r : ℝ) : ℂ) * coulombPhaseFactor 0 γ *
          Complex.exp (Complex.I * ((u_r - γ * L : ℝ) : ℂ)))) by ring,
    norm_mul, hE_norm, one_mul]

/-- Continuity and finite forward limit of the exact Rutherford wavefunction as $\theta \to 0$ at
fixed $\rho$, converging to $e^{i\rho} e^{-\pi\gamma/2} \Gamma(1 + i\gamma)$. -/
theorem tendsto_exactWavefunctionSpherical_nhds_zero (γ ρ : ℝ) :
    Tendsto (fun θ : ℝ ↦ exactWavefunctionSpherical γ ρ θ)
      (𝓝 0) (𝓝 (Complex.exp (Complex.I * (ρ : ℂ)) * exactNormConst γ)) := by
  have hb : ∀ n : ℕ, (1 : ℂ) + (n : ℂ) ≠ 0 := fun n h ↦ by
    have hre := congr_arg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hk_cont : Continuous (Complex.kummerM (-Complex.I * (γ : ℂ)) 1) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (Complex.analyticOnNhd_kummerM (-Complex.I * (γ : ℂ)) hb z (mem_univ z)).continuousAt
  have hcont : Continuous fun θ : ℝ ↦ exactWavefunctionSpherical γ ρ θ := by
    rw [show (fun θ : ℝ ↦ exactWavefunctionSpherical γ ρ θ) = fun θ ↦
      Complex.exp (Complex.I * ((ρ * Real.cos θ : ℝ) : ℂ)) * exactNormConst γ *
        Complex.kummerM (-Complex.I * (γ : ℂ)) 1
          (Complex.I * ((ρ * (1 - Real.cos θ) : ℝ) : ℂ)) from funext fun θ ↦ by
      rw [exactWavefunctionSpherical_def, angularVar_def]; ring_nf]
    fun_prop
  simpa [exactWavefunctionSpherical_def] using hcont.tendsto 0

private lemma angularVar_pos_on_Ioo {θ : ℝ} (hθ_Ioo : θ ∈ Set.Ioo (-π) π) (hθ_ne : θ ≠ 0) :
    0 < angularVar θ := by
  rw [angularVar_eq_two_mul_sin_sq]
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne hθ_ne with hlt | hgt
    · have h := Real.sin_pos_of_pos_of_lt_pi (x := -(θ / 2)) (by linarith)
        (by linarith [hθ_Ioo.1, Real.pi_pos])
      rw [Real.sin_neg] at h; linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [hθ_Ioo.2, Real.pi_pos])).ne'
  exact mul_pos zero_lt_two (sq_pos_of_ne_zero hsin_ne)

private lemma eventually_angularVar_pos_nhdsNE_zero : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), 0 < angularVar θ := by
  filter_upwards [sdiff_mem_nhdsWithin_compl
    (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos) {0}] with θ ⟨hIoo, hne⟩
  exact angularVar_pos_on_Ioo hIoo (mem_singleton_iff.not.mp hne)

private lemma tendsto_inv_mul_angularVar_nhdsNE_zero {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun θ : ℝ ↦ (ρ * angularVar θ)⁻¹) (𝓝[≠] 0) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have hc : Continuous fun θ : ℝ ↦ ρ * (1 - Real.cos θ) := by fun_prop
    rw [show (fun θ : ℝ ↦ ρ * angularVar θ) = fun θ ↦ ρ * (1 - Real.cos θ) from
      funext fun θ ↦ by rw [angularVar_def]]
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_angularVar_pos_nhdsNE_zero] with θ hs using mul_pos hρ hs

private lemma norm_distortedPlaneWave (γ ρ θ : ℝ) : ‖distortedPlaneWave γ ρ θ‖ = 1 := by
  rw [distortedPlaneWave_def,
    show Complex.I * ((ρ * Real.cos θ + γ * Real.log (ρ * angularVar θ) : ℝ) : ℂ) =
      ((ρ * Real.cos θ + γ * Real.log (ρ * angularVar θ) : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_distortedScatteredTerm {γ ρ θ : ℝ} (hu : 0 < ρ * angularVar θ) :
    ‖((γ / (ρ * angularVar θ) : ℝ) : ℂ) * coulombPhaseFactor 0 γ *
      Complex.exp (Complex.I * ((ρ - γ * Real.log (ρ * angularVar θ) : ℝ) : ℂ))‖ =
      |γ| / (ρ * angularVar θ) := by
  rw [norm_mul, norm_mul, norm_coulombPhaseFactor, mul_one,
    show Complex.I * ((ρ - γ * Real.log (ρ * angularVar θ) : ℝ) : ℂ) =
      ((ρ - γ * Real.log (ρ * angularVar θ) : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos hu]

/-- Forward divergence of the outgoing distorted spherical scattered wave amplitude as
$\theta \to 0$ at fixed $\rho > 0$ for $\gamma \neq 0$. -/
theorem tendsto_norm_distortedScatteredTerm_nhdsNE_zero {γ ρ : ℝ} (hρ : 0 < ρ) (hγ : γ ≠ 0) :
    Tendsto (fun θ : ℝ ↦
        ‖((γ / (ρ * angularVar θ) : ℝ) : ℂ) * coulombPhaseFactor 0 γ *
          Complex.exp (Complex.I * ((ρ - γ * Real.log (ρ * angularVar θ) : ℝ) : ℂ))‖)
      (𝓝[≠] 0) atTop := by
  refine (Filter.Tendsto.const_mul_atTop (abs_pos.mpr hγ)
    (tendsto_inv_mul_angularVar_nhdsNE_zero hρ)).congr' ?_
  filter_upwards [eventually_angularVar_pos_nhdsNE_zero] with θ hs
  rw [norm_distortedScatteredTerm (mul_pos hρ hs), div_eq_mul_inv]

/-- Forward divergence of the leading Rutherford wavefunction approximation without the
$\gamma^2 / (\rho s)$ backreaction correction as $\theta \to 0$ at fixed $\rho > 0$ for
$\gamma \neq 0$. -/
theorem tendsto_norm_approxWavefunction_noBackreaction_nhdsNE_zero {γ ρ : ℝ}
    (hρ : 0 < ρ) (hγ : γ ≠ 0) :
    Tendsto (fun θ : ℝ ↦
        ‖distortedPlaneWave γ ρ θ -
          ((γ / (ρ * angularVar θ) : ℝ) : ℂ) * coulombPhaseFactor 0 γ *
            Complex.exp (Complex.I * ((ρ - γ * Real.log (ρ * angularVar θ) : ℝ) : ℂ))‖)
      (𝓝[≠] 0) atTop := by
  refine tendsto_atTop_mono (fun θ ↦ ?_) (Filter.Tendsto.atTop_add
    (tendsto_norm_distortedScatteredTerm_nhdsNE_zero hρ hγ) (tendsto_const_nhds (x := (-1 : ℝ))))
  have htri := norm_sub_norm_le
    (((γ / (ρ * angularVar θ) : ℝ) : ℂ) * coulombPhaseFactor 0 γ *
      Complex.exp (Complex.I * ((ρ - γ * Real.log (ρ * angularVar θ) : ℝ) : ℂ)))
    (distortedPlaneWave γ ρ θ)
  rw [norm_sub_rev, norm_distortedPlaneWave] at htri; linarith

/-- Forward divergence of `‖approxWavefunction γ ρ θ‖` as $\theta \to 0$ at fixed $\rho > 0$
whenever $\gamma \neq 0$ and $|\gamma| \neq 1$. -/
theorem tendsto_norm_approxWavefunction_nhdsNE_zero {γ ρ : ℝ} (hρ : 0 < ρ) (hγ : γ ≠ 0)
    (hγ1 : |γ| ≠ 1) :
    Tendsto (fun θ : ℝ ↦ ‖approxWavefunction γ ρ θ‖) (𝓝[≠] 0) atTop := by
  rcases lt_or_gt_of_ne hγ1 with hlt | hgt
  · have hc : 0 < |γ| - γ ^ 2 := by nlinarith [abs_pos.mpr hγ, sq_abs γ]
    refine tendsto_atTop_mono' (𝓝[≠] 0) ?_ (Filter.Tendsto.atTop_add
      (Filter.Tendsto.const_mul_atTop hc (tendsto_inv_mul_angularVar_nhdsNE_zero hρ))
      (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards [eventually_angularVar_pos_nhdsNE_zero] with θ hs
    have hu : 0 < ρ * angularVar θ := mul_pos hρ hs
    rw [approxWavefunction_def, distortedPlaneWaveBackreaction_def]
    have hback_le : ‖distortedPlaneWave γ ρ θ *
        (1 - Complex.I * ((γ ^ 2 / (ρ * angularVar θ) : ℝ) : ℂ))‖ ≤
        1 + γ ^ 2 / (ρ * angularVar θ) := by
      rw [norm_mul, norm_distortedPlaneWave, one_mul]
      refine (norm_sub_le (1 : ℂ) _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (sq_nonneg γ) hu.le)]
    have htri := norm_sub_norm_le
      (((γ / (ρ * angularVar θ) : ℝ) : ℂ) * coulombPhaseFactor 0 γ *
        Complex.exp (Complex.I * ((ρ - γ * Real.log (ρ * angularVar θ) : ℝ) : ℂ)))
      (distortedPlaneWave γ ρ θ * (1 - Complex.I * ((γ ^ 2 / (ρ * angularVar θ) : ℝ) : ℂ)))
    rw [norm_sub_rev, norm_distortedScatteredTerm hu] at htri
    linarith [show |γ| / (ρ * angularVar θ) - (1 + γ ^ 2 / (ρ * angularVar θ)) =
      (|γ| - γ ^ 2) * (ρ * angularVar θ)⁻¹ + -1 by ring]
  · have hc : 0 < γ ^ 2 - |γ| := by nlinarith [sq_abs γ]
    refine tendsto_atTop_mono' (𝓝[≠] 0) ?_
      (Filter.Tendsto.const_mul_atTop hc (tendsto_inv_mul_angularVar_nhdsNE_zero hρ))
    filter_upwards [eventually_angularVar_pos_nhdsNE_zero] with θ hs
    have hu : 0 < ρ * angularVar θ := mul_pos hρ hs
    rw [approxWavefunction_def, distortedPlaneWaveBackreaction_def]
    let q : ℝ := γ ^ 2 / (ρ * angularVar θ)
    have hback_ge : q ≤ ‖distortedPlaneWave γ ρ θ * (1 - Complex.I * (q : ℂ))‖ := by
      rw [norm_mul, norm_distortedPlaneWave, one_mul]
      have him := Complex.abs_im_le_norm (1 - Complex.I * (q : ℂ))
      rwa [show (1 - Complex.I * (q : ℂ)).im = -q by simp, abs_neg,
        abs_of_nonneg (div_nonneg (sq_nonneg γ) hu.le)] at him
    have htri := norm_sub_norm_le
      (distortedPlaneWave γ ρ θ * (1 - Complex.I * (q : ℂ)))
      (((γ / (ρ * angularVar θ) : ℝ) : ℂ) * coulombPhaseFactor 0 γ *
        Complex.exp (Complex.I * ((ρ - γ * Real.log (ρ * angularVar θ) : ℝ) : ℂ)))
    rw [norm_distortedScatteredTerm hu] at htri
    linarith [show q - |γ| / (ρ * angularVar θ) = (γ ^ 2 - |γ|) * (ρ * angularVar θ)⁻¹ by
      dsimp only [q]; ring]

private lemma frequently_exp_phase_nhdsNE_zero {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : γ ≠ 0) (φ₀ α : ℝ) :
    ∃ᶠ θ in 𝓝[≠] (0 : ℝ), 0 < ρ * angularVar θ ∧
      Complex.exp (Complex.I *
        ((φ₀ + ρ * angularVar θ - 2 * γ * Real.log (ρ * angularVar θ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (α : ℂ)) := by
  intro hev_not
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_not
  obtain ⟨ε, hε, hnot⟩ := hev_not
  let δ : ℝ := min ε (π / 2)
  have hδ0 : 0 < δ := lt_min hε (half_pos Real.pi_pos)
  have hδpi : δ < π := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  let Φ : ℝ → ℝ := fun θ ↦ φ₀ + ρ * angularVar θ - 2 * γ * Real.log (ρ * angularVar θ)
  let b : ℝ := δ / 2
  have hb0 : 0 < b := half_pos hδ0
  have hbδ : b < δ := half_lt_self hδ0
  have hu_cont : Continuous fun θ : ℝ ↦ ρ * angularVar θ := by
    rw [show (fun θ : ℝ ↦ ρ * angularVar θ) = fun θ ↦ ρ * (1 - Real.cos θ) from
      funext fun θ ↦ by rw [angularVar_def]]; fun_prop
  have hu_pos_on {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) : 0 < ρ * angularVar θ :=
    mul_pos hρ (angularVar_pos_on_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩ hθ.1.ne')
  have hΦ_cont : ContinuousOn Φ (Set.Ioo 0 π) :=
    (continuousOn_const.add hu_cont.continuousOn).sub
      (continuousOn_const.mul (hu_cont.continuousOn.log fun θ hθ ↦ (hu_pos_on hθ).ne'))
  have hlog_atBot : Tendsto (fun θ : ℝ ↦ Real.log (ρ * angularVar θ)) (𝓝[>] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (hu_cont.tendsto 0).mono_left nhdsWithin_le_nhds,
       by filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ using hu_pos_on hθ⟩)
  have hΦ_unb : Tendsto (fun θ : ℝ ↦ |Φ θ - Φ b|) (𝓝[>] 0) atTop := by
    have hlin : Tendsto (fun θ : ℝ ↦ φ₀ + ρ * angularVar θ - Φ b) (𝓝[>] 0)
        (𝓝 (φ₀ + ρ * angularVar 0 - Φ b)) :=
      (((continuous_const.add hu_cont).sub continuous_const).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hmul : Tendsto (fun θ : ℝ ↦ |(-2 * γ) * Real.log (ρ * angularVar θ)|) (𝓝[>] 0) atTop :=
      (Filter.Tendsto.const_mul_atTop (abs_pos.mpr (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hγ))
        (tendsto_abs_atBot_atTop.comp hlog_atBot)).congr fun θ ↦ by
        dsimp only [Function.comp_apply]; rw [← abs_mul]
    refine tendsto_atTop_mono (fun θ ↦ ?_)
      (Filter.Tendsto.atTop_add hmul (Filter.Tendsto.neg hlin.norm))
    have htri := abs_sub_abs_le_abs_sub ((-2 * γ) * Real.log (ρ * angularVar θ))
      (-(φ₀ + ρ * angularVar θ - Φ b))
    rwa [abs_neg, show (-2 * γ) * Real.log (ρ * angularVar θ) - -(φ₀ + ρ * angularVar θ - Φ b) =
      Φ θ - Φ b by dsimp only [Φ]; ring] at htri
  obtain ⟨a, ha_gap, ha_Ioo⟩ :=
    ((hΦ_unb.eventually (Filter.eventually_gt_atTop (4 * π))).and (Ioo_mem_nhdsGT hb0)).exists
  have huIcc_sub : Set.uIcc a b ⊆ Set.Ioo 0 π := by
    rw [Set.uIcc_of_le ha_Ioo.2.le]
    exact fun x hx ↦ ⟨lt_of_lt_of_le ha_Ioo.1 hx.1, lt_of_le_of_lt hx.2 (hbδ.trans hδpi)⟩
  let L := min (Φ a) (Φ b)
  let U := max (Φ a) (Φ b)
  have hLU : 4 * π < U - L := by
    dsimp only [L, U]
    rcases le_total (Φ a) (Φ b) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)] at *; linarith
    · rw [min_eq_right hle, max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)] at *; linarith
  let k : ℤ := ⌈(L - α) / (2 * π)⌉
  have hk_ge : L - α ≤ (k : ℝ) * (2 * π) :=
    (div_le_iff₀ (mul_pos zero_lt_two Real.pi_pos)).mp (Int.le_ceil _)
  have hk_lt : (k : ℝ) * (2 * π) < L - α + 2 * π := by
    have h2 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((L - α) / (2 * π)))
      (mul_pos zero_lt_two Real.pi_pos)
    rwa [add_mul, div_mul_cancel₀ _ (mul_pos zero_lt_two Real.pi_pos).ne', one_mul] at h2
  obtain ⟨θ, hθ_mem, hΦθ⟩ := intermediate_value_uIcc (hΦ_cont.mono huIcc_sub)
    (by rw [Set.uIcc]; exact ⟨by linarith, by linarith⟩ : α + (k : ℝ) * (2 * π) ∈ _)
  have hθ_Ioo_pi : θ ∈ Set.Ioo 0 π := huIcc_sub hθ_mem
  rw [Set.uIcc_of_le ha_Ioo.2.le] at hθ_mem
  have hθ_dist : dist θ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ_Ioo_pi.1]
    exact (lt_of_le_of_lt hθ_mem.2 hbδ).trans_le (min_le_left _ _)
  refine hnot hθ_dist (mem_singleton_iff.not.mp (by simp [hθ_Ioo_pi.1.ne'])) ⟨hu_pos_on hθ_Ioo_pi,
    ?_⟩
  dsimp only [Φ] at hΦθ; rw [hΦθ]; push_cast
  rw [show Complex.I * ((α : ℂ) + (k : ℂ) * (2 * (π : ℂ))) =
    Complex.I * (α : ℂ) + (k : ℂ) * (2 * (π : ℂ) * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma approxWavefunction_eq_of_abs_eq_one {γ ρ θ : ℝ} (hγ1 : |γ| = 1)
    (hu : ρ * angularVar θ ≠ 0) :
    approxWavefunction γ ρ θ =
      distortedPlaneWave γ ρ θ *
        (1 - (Complex.I + (γ : ℂ) * Complex.exp (Complex.I *
          ((Complex.arg (coulombPhaseFactor 0 γ) + ρ * angularVar θ -
            2 * γ * Real.log (ρ * angularVar θ) : ℝ) : ℂ))) /
          ((ρ * angularVar θ : ℝ) : ℂ)) := by
  set φ₀ : ℝ := Complex.arg (coulombPhaseFactor 0 γ)
  have hcoul : coulombPhaseFactor 0 γ = Complex.exp (Complex.I * (φ₀ : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I (coulombPhaseFactor 0 γ)
    rw [norm_coulombPhaseFactor, Complex.ofReal_one, one_mul, mul_comm] at h; exact h.symm
  have hγ2 : γ ^ 2 = 1 := by rw [← sq_abs, hγ1, one_pow]
  have huC : ((ρ * angularVar θ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  rw [approxWavefunction_def, distortedPlaneWaveBackreaction_def, hγ2, hcoul,
    distortedPlaneWave_def]
  set L : ℝ := Real.log (ρ * angularVar θ)
  set P : ℝ := φ₀ + ρ * angularVar θ - 2 * γ * L
  have hexp_prod : Complex.exp (Complex.I * ((ρ * Real.cos θ + γ * L : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (P : ℂ)) =
      Complex.exp (Complex.I * (φ₀ : ℂ)) *
        Complex.exp (Complex.I * ((ρ - γ * L : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← mul_add, ← mul_add, ← Complex.ofReal_add,
      ← Complex.ofReal_add, show ρ * Real.cos θ + γ * L + P = φ₀ + (ρ - γ * L) by
        dsimp only [P]; rw [angularVar_def]; ring]
  rw [Complex.ofReal_div (1 : ℝ), Complex.ofReal_div γ, Complex.ofReal_one]
  field_simp [huC]; linear_combination (γ : ℂ) * hexp_prod

/-- Unboundedness of `‖approxWavefunction γ ρ θ‖` in every punctured neighborhood of $\theta = 0$
for all $\rho > 0$ and $\gamma \neq 0$ (including $|\gamma| = 1$). -/
theorem frequently_lt_norm_approxWavefunction_nhdsNE_zero {γ ρ : ℝ} (hρ : 0 < ρ) (hγ : γ ≠ 0)
    (M : ℝ) :
    ∃ᶠ θ in 𝓝[≠] 0, M < ‖approxWavefunction γ ρ θ‖ := by
  by_cases hγ1 : |γ| ≠ 1
  · exact ((tendsto_norm_approxWavefunction_nhdsNE_zero hρ hγ hγ1).eventually
      (Filter.eventually_gt_atTop M)).frequently
  · push Not at hγ1
    let α : ℝ := if 0 < γ then π / 2 else -(π / 2)
    have hphase_val : (γ : ℂ) * Complex.exp (Complex.I * (α : ℂ)) = Complex.I := by
      rcases eq_or_eq_neg_of_abs_eq hγ1 with rfl | rfl
      · simp only [α, zero_lt_one, ↓reduceIte, Complex.ofReal_one, one_mul, Complex.ofReal_div,
          Complex.ofReal_ofNat, mul_comm Complex.I, Complex.exp_pi_div_two_mul_I]
      · simp only [α, show ¬ (0 : ℝ) < -1 by norm_num, ↓reduceIte, Complex.ofReal_neg,
          Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat]
        rw [show Complex.I * -(π / 2 : ℂ) = -(π / 2 * Complex.I) by ring, Complex.exp_neg,
          Complex.exp_pi_div_two_mul_I, Complex.inv_I]; ring
    have huv_lim : Tendsto (fun θ : ℝ ↦ 2 * (ρ * angularVar θ)⁻¹ - 1) (𝓝[≠] 0) atTop :=
      Filter.Tendsto.atTop_add
        (Filter.Tendsto.const_mul_atTop zero_lt_two (tendsto_inv_mul_angularVar_nhdsNE_zero hρ))
        (tendsto_const_nhds (x := (-1 : ℝ)))
    refine ((frequently_exp_phase_nhdsNE_zero hρ hγ
      (Complex.arg (coulombPhaseFactor 0 γ)) α).and_eventually
      (huv_lim.eventually (Filter.eventually_gt_atTop M))).mono fun θ ⟨⟨hu, hexp_θ⟩, hgt_M⟩ ↦ ?_
    refine lt_of_lt_of_le hgt_M ?_
    rw [approxWavefunction_eq_of_abs_eq_one hγ1 hu.ne', hexp_θ, hphase_val, norm_mul,
      norm_distortedPlaneWave, one_mul, show Complex.I + Complex.I = 2 * Complex.I by ring]
    have htri := norm_sub_norm_le ((2 * Complex.I) / ((ρ * angularVar θ : ℝ) : ℂ)) (1 : ℂ)
    rwa [norm_sub_rev, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hu.le, norm_one, div_eq_mul_inv] at htri

/-- Non-existence of a finite forward limit of `approxWavefunction γ ρ θ` as $\theta \to 0$ for any
$\rho > 0$ and $\gamma \neq 0$, establishing the non-commutativity of $\rho \to +\infty$ and
$\theta \to 0$. -/
theorem not_tendsto_approxWavefunction_nhdsNE_zero {γ ρ : ℝ} (hρ : 0 < ρ) (hγ : γ ≠ 0) :
    ¬ ∃ L : ℂ, Tendsto (fun θ : ℝ ↦ approxWavefunction γ ρ θ) (𝓝[≠] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hev : ∀ᶠ θ in 𝓝[≠] 0, ‖approxWavefunction γ ρ θ‖ ≤ ‖L‖ + 1 := by
    filter_upwards [hL.norm (Iio_mem_nhds (lt_add_one ‖L‖))] with θ hθ using le_of_lt hθ
  exact (frequently_lt_norm_approxWavefunction_nhdsNE_zero hρ hγ (‖L‖ + 1))
    (hev.mono fun _ h ↦ not_lt_of_ge h)

/-- At critical coupling $|\gamma| = 1$ and any $\rho > 0$, destructive interference between the
$\gamma^2 / (\rho s)$ incoming backreaction and the $\gamma / (\rho s)$ scattered wave causes
`‖approxWavefunction γ ρ θ‖ = 1` infinitely often as $\theta \to 0$, showing $|\gamma| \neq 1$ is
sharp in `tendsto_norm_approxWavefunction_nhdsNE_zero`. -/
theorem frequently_norm_approxWavefunction_eq_one_of_abs_eq_one {γ ρ : ℝ} (hρ : 0 < ρ)
    (hγ1 : |γ| = 1) :
    ∃ᶠ θ in 𝓝[≠] 0, ‖approxWavefunction γ ρ θ‖ = 1 := by
  have hγ : γ ≠ 0 := fun h0 ↦ by simp [h0] at hγ1
  let α : ℝ := if 0 < γ then -(π / 2) else π / 2
  have hphase_val : (γ : ℂ) * Complex.exp (Complex.I * (α : ℂ)) = -Complex.I := by
    rcases eq_or_eq_neg_of_abs_eq hγ1 with rfl | rfl
    · simp only [α, zero_lt_one, ↓reduceIte, Complex.ofReal_one, one_mul, Complex.ofReal_neg,
        Complex.ofReal_div, Complex.ofReal_ofNat]
      rw [show Complex.I * -(π / 2 : ℂ) = -(π / 2 * Complex.I) by ring, Complex.exp_neg,
        Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    · simp only [α, show ¬ (0 : ℝ) < -1 by norm_num, ↓reduceIte, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat, mul_comm Complex.I,
        Complex.exp_pi_div_two_mul_I]; ring
  refine (frequently_exp_phase_nhdsNE_zero hρ hγ
    (Complex.arg (coulombPhaseFactor 0 γ)) α).mono fun θ ⟨hu, hexp_θ⟩ ↦ ?_
  rw [approxWavefunction_eq_of_abs_eq_one hγ1 hu.ne', hexp_θ, hphase_val, add_neg_cancel,
    zero_div, sub_zero, mul_one, norm_distortedPlaneWave]

/-- Factorization of the real-space Rutherford scattering amplitude into the first-order Born
amplitude times the $\ell = 0$ Coulomb phase factor $\Gamma(1 + i\gamma) / \Gamma(1 - i\gamma)$. -/
theorem rutherfordAmplitude_eq_bornAmplitude_mul (k γ θ : ℝ) :
    rutherfordAmplitude k γ θ = (bornAmplitude k γ θ : ℂ) * coulombPhaseFactor 0 γ := by
  rw [rutherfordAmplitude_def, bornAmplitude_def, Complex.ofReal_neg]

/-- Equality of moduli between the phase-separated scattering amplitude $f(\theta)$ and the
real-space Rutherford amplitude $f_{\mathrm{R}}(\theta)$. -/
@[simp] theorem norm_rutherfordAmplitudePhased (k γ θ : ℝ) :
    ‖rutherfordAmplitudePhased k γ θ‖ = ‖rutherfordAmplitude k γ θ‖ := by
  rw [rutherfordAmplitudePhased_def, norm_mul]
  set L : ℝ := Real.log (angularVar θ / 2)
  rw [show -Complex.I * ((γ * L : ℝ) : ℂ) = ((-(γ * L) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The squared modulus of the phase-separated Rutherford amplitude $f(\theta)$ equals the
differential Rutherford cross-section. -/
theorem norm_sq_rutherfordAmplitudePhased (k γ θ : ℝ) :
    ‖rutherfordAmplitudePhased k γ θ‖ ^ 2 = rutherfordCrossSection k γ θ := by
  rw [norm_rutherfordAmplitudePhased, norm_sq_rutherfordAmplitude]

/-- Exact separation of radial and angular parts in the outgoing Coulomb scattered wave:
the distorted spherical term factors into $f(\theta) e^{i \rho_c(kr)} / r$ with
$\rho_c(\rho) = \rho - \gamma \ln(2\rho)$. -/
theorem distortedScatteredTerm_eq_phased_mul_coulombRadial {k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (γ : ℝ) {θ : ℝ} (hθ : Real.cos θ ≠ 1) :
    -(((γ / ((k * r) * angularVar θ) : ℝ) : ℂ)) * coulombPhaseFactor 0 γ *
        Complex.exp (Complex.I * (((k * r) - γ * Real.log ((k * r) * angularVar θ) : ℝ) : ℂ)) =
      rutherfordAmplitudePhased k γ θ *
        Complex.exp (Complex.I * (coulombRadialCoord γ (k * r) : ℂ)) / (r : ℂ) := by
  have hs : 0 < angularVar θ := angularVar_pos_of_cos_ne_one hθ
  have hlog : Real.log ((k * r) * angularVar θ) =
      Real.log (2 * (k * r)) + Real.log (angularVar θ / 2) := by
    rw [show (k * r) * angularVar θ = (2 * (k * r)) * (angularVar θ / 2) by ring,
      Real.log_mul (by positivity) (by positivity)]
  rw [rutherfordAmplitudePhased_def, rutherfordAmplitude_def, coulombRadialCoord_def, hlog]
  set L₁ : ℝ := Real.log (2 * (k * r))
  set L₂ : ℝ := Real.log (angularVar θ / 2)
  have hexp : Complex.exp (-Complex.I * ((γ * L₂ : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((k * r - γ * L₁ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((k * r - γ * (L₁ + L₂) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpre : -(((γ / ((k * r) * angularVar θ) : ℝ) : ℂ)) =
      -(((γ / (2 * k * Real.sin (θ / 2) ^ 2) : ℝ) : ℂ)) / (r : ℂ) := by
    rw [angularVar_eq_two_mul_sin_sq]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    set S : ℝ := Real.sin (θ / 2)
    push_cast; field_simp [hrC]
  rw [hpre, ← hexp]; ring

/-- Three-dimensional version of the radial-angular separation of `distortedScatteredWave3D` at any
nonzero point $x \in \mathbb{R}^3$ with polar angle $\theta$ satisfying $x_3 = \|x\|\cos\theta$ and
$\cos\theta \neq 1$. -/
theorem distortedScatteredWave3D_eq_phased_mul_coulombRadial {k : ℝ} (hk : 0 < k) (γ : ℝ)
    {x : Vec3} (hx : x ≠ 0) {θ : ℝ} (hx2 : x 2 = ‖x‖ * Real.cos θ) (hθ : Real.cos θ ≠ 1) :
    distortedScatteredWave3D k γ x =
      rutherfordAmplitudePhased k γ θ *
        Complex.exp (Complex.I * (coulombRadialCoord γ (k * ‖x‖) : ℂ)) / (‖x‖ : ℂ) := by
  rw [distortedScatteredWave3D_def,
    show k * (‖x‖ - x 2) = (k * ‖x‖) * angularVar θ by rw [hx2, angularVar_def]; ring]
  exact distortedScatteredTerm_eq_phased_mul_coulombRadial hk (norm_pos_iff.mpr hx) γ hθ

/-! ### 2. Plane-Wave Legendre Expansion and Multipole Coulomb ODEs -/

/-- Pointwise absolute convergence of the Rayleigh–Bauer Legendre expansion of a monochromatic
plane wave $e^{i k r \cos\theta}$. -/
theorem hasSum_planeWave_legendre_sphericalBesselJ (k r θ : ℝ) :
    HasSum (fun ℓ : ℕ ↦ Complex.I ^ ℓ * (2 * (ℓ : ℂ) + 1) *
        Complex.sphericalBesselJ ℓ ((k * r : ℝ) : ℂ) *
        (((Polynomial.legendre ℓ).eval (Real.cos θ) : ℝ) : ℂ))
      (Complex.exp (Complex.I * ((k * r * Real.cos θ : ℝ) : ℂ))) := by
  have h := Polynomial.hasSum_legendre_sphericalBesselJ_exp (k * r)
    ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  set c : ℝ := Real.cos θ
  rwa [show Complex.I * ((k * r : ℝ) : ℂ) * (c : ℂ) =
    Complex.I * ((k * r * c : ℝ) : ℂ) by push_cast; ring] at h

/-- Uniform convergence in $\theta \in \mathbb{R}$ of the Rayleigh–Bauer Legendre expansion of
$e^{i k r \cos\theta}$. -/
theorem tendstoUniformly_planeWave_legendre_sphericalBesselJ (k r : ℝ) :
    TendstoUniformly
      (fun (N : ℕ) (θ : ℝ) ↦ ∑ ℓ ∈ Finset.range N, Complex.I ^ ℓ * (2 * (ℓ : ℂ) + 1) *
        Complex.sphericalBesselJ ℓ ((k * r : ℝ) : ℂ) *
        (((Polynomial.legendre ℓ).eval (Real.cos θ) : ℝ) : ℂ))
      (fun θ : ℝ ↦ Complex.exp (Complex.I * ((k * r * Real.cos θ : ℝ) : ℂ))) atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (Polynomial.tendstoUniformlyOn_legendre_sphericalBesselJ_exp (k * r)) ε hε] with N hN θ
  have h := hN (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  set c : ℝ := Real.cos θ
  rwa [show Complex.I * ((k * r : ℝ) : ℂ) * (c : ℂ) =
    Complex.I * ((k * r * c : ℝ) : ℂ) by push_cast; ring] at h

/-- Pointwise Rayleigh–Bauer Legendre expansion of `incidentPlaneWave3D k x` for any
$x \in \mathbb{R}^3$ satisfying $x_3 = \|x\|\cos\theta$. -/
theorem hasSum_incidentPlaneWave3D_legendre_sphericalBesselJ (k θ : ℝ) {x : Vec3}
    (hx2 : x 2 = ‖x‖ * Real.cos θ) :
    HasSum (fun ℓ : ℕ ↦ Complex.I ^ ℓ * (2 * (ℓ : ℂ) + 1) *
        Complex.sphericalBesselJ ℓ ((k * ‖x‖ : ℝ) : ℂ) *
        (((Polynomial.legendre ℓ).eval (Real.cos θ) : ℝ) : ℂ))
      (incidentPlaneWave3D k x) := by
  rw [incidentPlaneWave3D_def, hx2, ← mul_assoc]
  exact hasSum_planeWave_legendre_sphericalBesselJ k ‖x‖ θ

private noncomputable def polarCos (y : Vec3) : ℝ := y 2 / ‖y‖

private lemma contDiff_poly_eval (p : ℝ[X]) : ContDiff ℝ ∞ fun t : ℝ ↦ p.eval t := by
  rw [funext fun t ↦ p.eval_eq_sum_range t]; fun_prop

private lemma contDiffAt_polarCos {x : Vec3} (hx : x ≠ 0) : ContDiffAt ℝ 2 polarCos x := by
  rw [show polarCos = fun y : Vec3 ↦ innerSL ℝ unitZ y / ‖y‖ from funext fun y ↦ by simp [polarCos]]
  exact (innerSL ℝ unitZ).contDiff.contDiffAt.div
    (ContDiffAt.norm ℝ contDiffAt_id hx) (norm_ne_zero_iff.mpr hx)

private lemma gradient_polarCos {x : Vec3} (hx : x ≠ 0) :
    gradient polarCos x = ‖x‖⁻¹ • unitZ - (x 2 / ‖x‖ ^ 3) • x := by
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hf1 : HasFDerivAt (fun y : Vec3 ↦ inner ℝ unitZ y) (innerSL ℝ unitZ) x :=
    (innerSL ℝ unitZ).hasFDerivAt
  have hprod := hf1.mul (TauCeti.hasFDerivAt_norm_rpow_of_ne (-1 : ℝ) hx)
  have hpolar_eq : polarCos =
      ((fun y : Vec3 ↦ inner ℝ unitZ y) * (fun y : Vec3 ↦ ‖y‖ ^ (-1 : ℝ))) :=
    funext fun y ↦ by simp [polarCos, Real.rpow_neg_one, div_eq_mul_inv]
  rw [hpolar_eq]
  apply HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (hprod.congr_fderiv ?_))
  ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply, toDual_apply_apply,
    inner_sub_left, real_inner_smul_left, inner_unitZ_left, smul_eq_mul]
  rw [Real.rpow_neg_one, show (-1 : ℝ) - 2 = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (norm_nonneg x), Real.rpow_natCast]
  field_simp [hx0]; ring

/-- Eigenfunction equation $\Delta(P_\ell(x_3 / \|x\|)) = -\frac{\ell(\ell+1)}{\|x\|^2}
P_\ell(x_3 / \|x\|)$ for axisymmetric Legendre spherical harmonics on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem laplacian_legendre_cos_polar (ℓ : ℕ) {x : Vec3} (hx : x ≠ 0) :
    Δ (fun y : Vec3 ↦ (((Polynomial.legendre ℓ).eval (y 2 / ‖y‖) : ℝ) : ℂ)) x =
      -(((ℓ : ℝ) * ((ℓ : ℝ) + 1) / ‖x‖ ^ 2 : ℝ) : ℂ) *
        (((Polynomial.legendre ℓ).eval (x 2 / ‖x‖) : ℝ) : ℂ) := by
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let P : ℝ → ℝ := fun t ↦ (Polynomial.legendre ℓ).eval t
  have hP_cd : ContDiff ℝ ∞ P := contDiff_poly_eval (Polynomial.legendre ℓ)
  have hreal_cd : ContDiffAt ℝ 2 (P ∘ polarCos) x :=
    (hP_cd.contDiffAt.of_le (by norm_num)).comp x (contDiffAt_polarCos hx)
  have hCLM : (fun y : Vec3 ↦ (((Polynomial.legendre ℓ).eval (y 2 / ‖y‖) : ℝ) : ℂ)) =
      Complex.ofRealCLM ∘ (P ∘ polarCos) := by rfl
  rw [hCLM, ContDiffAt.laplacian_CLM_comp_left hreal_cd, Function.comp_apply,
    Complex.ofRealCLM_apply, ContDiffAt.laplacian_comp (hP_cd.contDiffAt.of_le (by norm_num))
      (contDiffAt_polarCos hx)]
  have hdP1 : deriv P = fun t ↦ (Polynomial.derivative (Polynomial.legendre ℓ)).eval t :=
    funext fun _ ↦ (Polynomial.legendre ℓ).deriv
  have hdP2 : deriv (deriv P) (polarCos x) =
      (Polynomial.derivative^[2] (Polynomial.legendre ℓ)).eval (polarCos x) := by
    rw [hdP1, (Polynomial.derivative (Polynomial.legendre ℓ)).deriv,
      Function.iterate_succ_apply', Function.iterate_one]
  have hgrad_sq : ‖gradient polarCos x‖ ^ 2 = (1 - polarCos x ^ 2) / ‖x‖ ^ 2 := by
    rw [gradient_polarCos hx, norm_sub_sq_real, norm_smul, norm_smul, norm_unitZ, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, inner_unitZ_left]
    dsimp only [polarCos]; field_simp [hx0]; ring
  have hΔ_cos : Δ polarCos x = -2 * polarCos x / ‖x‖ ^ 2 := by
    nth_rw 1 [show polarCos = fun y : Vec3 ↦ inner ℝ unitZ y * ‖y‖ ^ (-1 : ℝ) from
      funext fun y ↦ by simp [polarCos, Real.rpow_neg_one, div_eq_mul_inv]]
    rw [TauCeti.laplacian_inner_mul_norm_rpow_of_ne unitZ (-1 : ℝ) hx, finrank_euclideanSpace_fin,
      inner_unitZ_left, show (-1 : ℝ) - 2 = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (norm_nonneg x), Real.rpow_natCast]
    dsimp only [polarCos]; norm_num; field_simp [hx0]
  have hode := Polynomial.iterate_derivative_legendre_eval_ode ℓ 0 (polarCos x)
  simp only [Nat.cast_zero, zero_add, add_zero, sub_zero, mul_one, Function.iterate_one,
    Function.iterate_zero, id_eq] at hode
  rw [hdP2, congr_fun hdP1 (polarCos x), hgrad_sq, hΔ_cos]
  dsimp only [P]
  change ((((Polynomial.derivative^[2] (Polynomial.legendre ℓ)).eval (polarCos x) *
        ((1 - polarCos x ^ 2) / ‖x‖ ^ 2) +
      (Polynomial.derivative (Polynomial.legendre ℓ)).eval (polarCos x) *
        (-2 * polarCos x / ‖x‖ ^ 2) : ℝ) : ℂ)) =
    -(((ℓ : ℝ) * ((ℓ : ℝ) + 1) / ‖x‖ ^ 2 : ℝ) : ℂ) *
      (((Polynomial.legendre ℓ).eval (polarCos x) : ℝ) : ℂ)
  set t : ℝ := polarCos x
  exact_mod_cast (by field_simp [hx0]; linear_combination hode :
    (Polynomial.derivative^[2] (Polynomial.legendre ℓ)).eval t * ((1 - t ^ 2) / ‖x‖ ^ 2) +
      (Polynomial.derivative (Polynomial.legendre ℓ)).eval t * (-2 * t / ‖x‖ ^ 2) =
    -((ℓ : ℝ) * ((ℓ : ℝ) + 1) / ‖x‖ ^ 2) * (Polynomial.legendre ℓ).eval t)

private lemma legendre_cos_polar_radially_homogeneous (ℓ : ℕ) {t : ℝ} (ht : 0 < t) (y : Vec3) :
    (((Polynomial.legendre ℓ).eval ((t • y) 2 / ‖t • y‖) : ℝ) : ℂ) =
      (((Polynomial.legendre ℓ).eval (y 2 / ‖y‖) : ℝ) : ℂ) := by
  rw [PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le,
    mul_div_mul_left _ _ ht.ne']

private lemma schrodingerEq_coulomb_multipole_factor {ψ_ℓ : ℝ → ℂ} (ℓ : ℕ) {k γ : ℝ} {x : Vec3}
    (hk : k ≠ 0) (hx : x ≠ 0) (hψ : ContDiffAt ℝ 2 ψ_ℓ (k * ‖x‖)) :
    Δ (fun y : Vec3 ↦ ψ_ℓ (k * ‖y‖) *
          (((Polynomial.legendre ℓ).eval (y 2 / ‖y‖) : ℝ) : ℂ)) x +
        ((k ^ 2 - 2 * γ * k / ‖x‖ : ℝ) : ℂ) *
          (ψ_ℓ (k * ‖x‖) * (((Polynomial.legendre ℓ).eval (x 2 / ‖x‖) : ℝ) : ℂ)) = 0 ↔
      (deriv (deriv ψ_ℓ) (k * ‖x‖) + ((2 / (k * ‖x‖) : ℝ) : ℂ) * deriv ψ_ℓ (k * ‖x‖) +
          ((1 - 2 * γ / (k * ‖x‖) - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / (k * ‖x‖) ^ 2 : ℝ) : ℂ) *
            ψ_ℓ (k * ‖x‖)) *
        (((Polynomial.legendre ℓ).eval (x 2 / ‖x‖) : ℝ) : ℂ) = 0 := by
  have hY_cd : ContDiffAt ℝ 2
      (fun y : Vec3 ↦ (((Polynomial.legendre ℓ).eval (y 2 / ‖y‖) : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (((contDiff_poly_eval (Polynomial.legendre ℓ)).contDiffAt.of_le (by norm_num)).comp x
        (contDiffAt_polarCos hx))
  rw [schrodingerEq_coulomb_rescaled_iff hk hx hψ hY_cd
    (fun t ht y ↦ legendre_cos_polar_radially_homogeneous ℓ ht y)]
  have hru_ne : radialUnit x ≠ 0 := fun h0 ↦ by
    have h1 := norm_radialUnit hx; rw [h0, norm_zero] at h1; norm_num at h1
  have hΔru := laplacian_legendre_cos_polar ℓ hru_ne
  rw [norm_radialUnit hx, one_pow, div_one, div_one, radialUnit_apply, inv_mul_eq_div] at hΔru
  rw [hΔru]; push_cast; exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Equivalence between the 3D Coulomb Schrödinger equation for the separated multipole mode
$y \mapsto \psi_\ell(k\|y\|) P_\ell(y_3 / \|y\|)$ and the dimensionless radial partial-wave ODE at
points where $P_\ell(x_3 / \|x\|) \neq 0$. -/
theorem schrodingerEq_coulomb_multipole_iff {ψ_ℓ : ℝ → ℂ} (ℓ : ℕ) {k γ : ℝ} {x : Vec3}
    (hk : k ≠ 0) (hx : x ≠ 0) (hψ : ContDiffAt ℝ 2 ψ_ℓ (k * ‖x‖))
    (hP : (Polynomial.legendre ℓ).eval (x 2 / ‖x‖) ≠ 0) :
    Δ (fun y : Vec3 ↦ ψ_ℓ (k * ‖y‖) *
          (((Polynomial.legendre ℓ).eval (y 2 / ‖y‖) : ℝ) : ℂ)) x +
        ((k ^ 2 - 2 * γ * k / ‖x‖ : ℝ) : ℂ) *
          (ψ_ℓ (k * ‖x‖) * (((Polynomial.legendre ℓ).eval (x 2 / ‖x‖) : ℝ) : ℂ)) = 0 ↔
      deriv (deriv ψ_ℓ) (k * ‖x‖) + ((2 / (k * ‖x‖) : ℝ) : ℂ) * deriv ψ_ℓ (k * ‖x‖) +
        ((1 - 2 * γ / (k * ‖x‖) - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / (k * ‖x‖) ^ 2 : ℝ) : ℂ) *
          ψ_ℓ (k * ‖x‖) = 0 := by
  rw [schrodingerEq_coulomb_multipole_factor ℓ hk hx hψ, mul_eq_zero,
    or_iff_left (Complex.ofReal_ne_zero.mpr hP)]

/-- Equivalence between the spherical radial partial-wave ODE for $\psi(\rho) = \Psi(\rho) / \rho$
and the reduced Coulomb wave equation for $\Psi(\rho)$ at $\rho \neq 0$. -/
theorem coulombPartialWaveODE_div_iff {Ψ : ℝ → ℂ} (ℓ : ℕ) (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (hΨ : ContDiffAt ℝ 2 Ψ ρ) :
    deriv (deriv (fun r : ℝ ↦ Ψ r / (r : ℂ))) ρ +
        ((2 / ρ : ℝ) : ℂ) * deriv (fun r : ℝ ↦ Ψ r / (r : ℂ)) ρ +
        ((1 - 2 * γ / ρ - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2 : ℝ) : ℂ) * (Ψ ρ / (ρ : ℂ)) = 0 ↔
      deriv (deriv Ψ) ρ +
        ((1 - 2 * γ / ρ - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2 : ℝ) : ℂ) * Ψ ρ = 0 := by
  let ψ : ℝ → ℂ := fun r ↦ Ψ r / (r : ℂ)
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hψ_cd : ContDiffAt ℝ 2 ψ ρ := by
    rw [show ψ = fun r : ℝ ↦ r⁻¹ • Ψ r from funext fun r ↦ by
      simp [ψ, Complex.real_smul, div_eq_mul_inv, mul_comm]]
    exact (contDiffAt_id.inv hρ).smul hΨ
  have hdψ : DifferentiableAt ℝ ψ ρ := hψ_cd.differentiableAt (by norm_num)
  have hd2ψ : DifferentiableAt ℝ (deriv ψ) ρ :=
    ((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.contDiffAt.comp ρ
      (hψ_cd.fderiv_right (by norm_num))).differentiableAt one_ne_zero
  have hΨ_ev : Ψ =ᶠ[𝓝 ρ] fun r : ℝ ↦ (r : ℂ) * ψ r := by
    filter_upwards [eventually_ne_nhds hρ] with r hr
    dsimp only [ψ]; exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr)).symm
  have hd1_ev : ∀ᶠ r in 𝓝 ρ,
      deriv (fun s : ℝ ↦ (s : ℂ) * ψ s) r = ψ r + (r : ℂ) * deriv ψ r := by
    filter_upwards [hψ_cd.eventually (by simp)] with r hr
    have hd1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * ψ s) (ψ r + (r : ℂ) * deriv ψ r) r := by
      change HasDerivAt ((fun s : ℝ ↦ (s : ℂ)) * ψ) _ r
      exact (((hasDerivAt_id r).ofReal_comp).mul
        (hr.differentiableAt (by norm_num)).hasDerivAt).congr_deriv (by simp)
    exact hd1.deriv
  have hd2_eq : deriv (deriv Ψ) ρ = (ρ : ℂ) * deriv (deriv ψ) ρ + 2 * deriv ψ ρ := by
    rw [hΨ_ev.deriv.deriv_eq, Filter.EventuallyEq.deriv_eq hd1_ev]
    have hd2 : HasDerivAt (fun s : ℝ ↦ ψ s + (s : ℂ) * deriv ψ s)
        ((ρ : ℂ) * deriv (deriv ψ) ρ + 2 * deriv ψ ρ) ρ := by
      change HasDerivAt (ψ + (fun s : ℝ ↦ (s : ℂ)) * deriv ψ) _ ρ
      exact (hdψ.hasDerivAt.add
        (((hasDerivAt_id ρ).ofReal_comp).mul hd2ψ.hasDerivAt)).congr_deriv (by simp; ring)
    exact hd2.deriv
  change deriv (deriv ψ) ρ + ((2 / ρ : ℝ) : ℂ) * deriv ψ ρ +
      ((1 - 2 * γ / ρ - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2 : ℝ) : ℂ) * ψ ρ = 0 ↔ _
  rw [hd2_eq, ← mul_right_inj' hρC, mul_zero]
  suffices (ρ : ℂ) * (deriv (deriv ψ) ρ + ((2 / ρ : ℝ) : ℂ) * deriv ψ ρ +
      ((1 - 2 * γ / ρ - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2 : ℝ) : ℂ) * ψ ρ) =
      (ρ : ℂ) * deriv (deriv ψ) ρ + 2 * deriv ψ ρ +
        ((1 - 2 * γ / ρ - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2 : ℝ) : ℂ) * Ψ ρ by rw [this]
  dsimp only [ψ]; push_cast; field_simp [hρC]

/-- Regularity at the origin: the regular radial Coulomb wave function vanishes at $\rho = 0$. -/
@[simp] theorem regularCoulombRadial_zero (C : ℂ) (ℓ : ℕ) (γ : ℝ) :
    regularCoulombRadial C ℓ γ 0 = 0 := by
  rw [regularCoulombRadial_def, Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero ℓ)]; simp

private lemma b_two_ell_add_two_ne_zero (ℓ n : ℕ) :
    (2 * (ℓ : ℂ) + 2) + (n : ℂ) ≠ 0 := fun h ↦ by
  have hre := congr_arg Complex.re h; simp at hre
  linarith [Nat.cast_nonneg (α := ℝ) ℓ, Nat.cast_nonneg (α := ℝ) n]

/-- Smoothness of `regularCoulombRadial C ℓ γ` on $\mathbb{R}$. -/
theorem contDiff_regularCoulombRadial (C : ℂ) (ℓ : ℕ) (γ : ℝ) :
    ContDiff ℝ ∞ (regularCoulombRadial C ℓ γ) := by
  have hM : ContDiff ℝ ∞
      (Complex.kummerM ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) (2 * (ℓ : ℂ) + 2)) :=
    ((Complex.analyticOnNhd_kummerM _ (b_two_ell_add_two_ne_zero ℓ)).contDiff).restrict_scalars ℝ
  rw [show regularCoulombRadial C ℓ γ = fun x : ℝ ↦
      C * (Complex.ofRealCLM x) ^ (ℓ + 1) * Complex.exp (-Complex.I * Complex.ofRealCLM x) *
        Complex.kummerM ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) (2 * (ℓ : ℂ) + 2)
          (2 * Complex.I * Complex.ofRealCLM x) from funext (regularCoulombRadial_def C ℓ γ)]
  fun_prop

/-- Smoothness of `coulombPartialWave ℓ γ` on $\mathbb{R}$. -/
theorem contDiff_coulombPartialWave (ℓ : ℕ) (γ : ℝ) :
    ContDiff ℝ ∞ (coulombPartialWave ℓ γ) := by
  have hM : ContDiff ℝ ∞
      (Complex.kummerM ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) (2 * (ℓ : ℂ) + 2)) :=
    ((Complex.analyticOnNhd_kummerM _ (b_two_ell_add_two_ne_zero ℓ)).contDiff).restrict_scalars ℝ
  rw [show coulombPartialWave ℓ γ = fun x : ℝ ↦
      coulombNormConst ℓ γ * (Complex.ofRealCLM x) ^ ℓ *
        Complex.exp (-Complex.I * Complex.ofRealCLM x) *
        Complex.kummerM ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) (2 * (ℓ : ℂ) + 2)
          (2 * Complex.I * Complex.ofRealCLM x) from funext (coulombPartialWave_def ℓ γ)]
  fun_prop

private lemma hasDerivAt_ofReal_pow :
    ∀ (n : ℕ) (t : ℝ), HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ n) ((n : ℂ) * (t : ℂ) ^ (n - 1)) t
  | 0, t => by simpa using hasDerivAt_const t (1 : ℂ)
  | m + 1, t => by
      have hm : HasDerivAt ((fun s : ℝ ↦ (s : ℂ) ^ m) * (fun s : ℝ ↦ (s : ℂ)))
          ((((m + 1 : ℕ) : ℂ)) * (t : ℂ) ^ m) t := by
        refine ((hasDerivAt_ofReal_pow m t).mul ((hasDerivAt_id t).ofReal_comp)).congr_deriv ?_
        rcases m with _ | k
        · simp
        · simp [pow_succ]; ring
      rw [Nat.add_sub_cancel, funext fun s : ℝ ↦ pow_succ (s : ℂ) m]
      exact hm

/-- Exact solution of the reduced Coulomb wave equation by `regularCoulombRadial C ℓ γ` on
$\rho \neq 0$ for any constant $C \in \mathbb{C}$, multipole index $\ell \in \mathbb{N}$, and
coupling $\gamma \in \mathbb{R}$. -/
theorem regularCoulombRadial_ode (C : ℂ) (ℓ : ℕ) (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    deriv (deriv (regularCoulombRadial C ℓ γ)) ρ +
      ((1 - 2 * γ / ρ - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2 : ℝ) : ℂ) *
        regularCoulombRadial C ℓ γ ρ = 0 := by
  let a : ℂ := (ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)
  let b : ℂ := 2 * (ℓ : ℂ) + 2
  have hb : ∀ n : ℕ, b + (n : ℂ) ≠ 0 := b_two_ell_add_two_ne_zero ℓ
  have hb1 : ∀ n : ℕ, (b + 1) + (n : ℂ) ≠ 0 := fun n ↦ by
    simpa [b, add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hb (n + 1)
  let M : ℂ → ℂ := Complex.kummerM a b
  have hM_diff (z : ℂ) : HasDerivAt M (deriv M z) z :=
    (Complex.analyticOnNhd_kummerM a hb z (mem_univ z)).differentiableAt.hasDerivAt
  have hdM_diff (z : ℂ) : HasDerivAt (deriv M) (deriv (deriv M) z) z := by
    have hdiff : DifferentiableAt ℂ (deriv M) z := by
      rw [funext (Complex.deriv_kummerM a hb)]
      exact ((Complex.analyticOnNhd_kummerM (a + 1) hb1 z (mem_univ z)).differentiableAt).const_mul
        (a / b)
    exact hdiff.hasDerivAt
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (t : ℂ)) * M (2 * Complex.I * (t : ℂ))
  have hz (t : ℝ) : HasDerivAt (fun s : ℝ ↦ 2 * Complex.I * (s : ℂ)) (2 * Complex.I) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (2 * Complex.I)
  have hexp (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)))
      (-Complex.I * Complex.exp (-Complex.I * (t : ℂ))) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).ofReal_comp).const_mul (-Complex.I)).cexp
  have hMt (t : ℝ) : HasDerivAt (fun s : ℝ ↦ M (2 * Complex.I * (s : ℂ)))
      ((2 * Complex.I) * deriv M (2 * Complex.I * (t : ℂ))) t :=
    (HasDerivAt.scomp (g₁ := M) t (hM_diff (2 * Complex.I * (t : ℂ))) (hz t)).congr_deriv (by simp)
  have hdg (t : ℝ) : HasDerivAt g (Complex.exp (-Complex.I * (t : ℂ)) *
      (-Complex.I * M (2 * Complex.I * (t : ℂ)) +
        2 * Complex.I * deriv M (2 * Complex.I * (t : ℂ)))) t :=
    ((hexp t).mul (hMt t)).congr_deriv (by ring)
  have hd2g : HasDerivAt (deriv g) (Complex.exp (-Complex.I * (ρ : ℂ)) *
      (-M (2 * Complex.I * (ρ : ℂ)) + 4 * deriv M (2 * Complex.I * (ρ : ℂ)) -
        4 * deriv (deriv M) (2 * Complex.I * (ρ : ℂ)))) ρ := by
    rw [funext fun t ↦ (hdg t).deriv]
    have hdMt : HasDerivAt (fun s : ℝ ↦ deriv M (2 * Complex.I * (s : ℂ)))
        ((2 * Complex.I) * deriv (deriv M) (2 * Complex.I * (ρ : ℂ))) ρ :=
      (HasDerivAt.scomp (g₁ := deriv M) ρ (hdM_diff (2 * Complex.I * (ρ : ℂ)))
        (hz ρ)).congr_deriv (by simp)
    refine ((hexp ρ).mul (((hMt ρ).const_mul (-Complex.I)).add
      (hdMt.const_mul (2 * Complex.I)))).congr_deriv ?_
    simp only [Pi.add_apply]; ring_nf; rw [Complex.I_sq]; ring
  let p : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (ℓ + 1)
  have hdp (t : ℝ) : HasDerivAt p (((ℓ : ℂ) + 1) * (t : ℂ) ^ ℓ) t := by
    simpa [p, Nat.cast_add, Nat.cast_one] using hasDerivAt_ofReal_pow (ℓ + 1) t
  have hρ2_d2p : (ρ : ℂ) ^ 2 * deriv (deriv p) ρ =
      (ℓ : ℂ) * ((ℓ : ℂ) + 1) * (ρ : ℂ) ^ (ℓ + 1) := by
    rw [funext fun t ↦ (hdp t).deriv]
    rcases ℓ with _ | m
    · simp
    · rw [(((hasDerivAt_ofReal_pow (m + 1) ρ).const_mul (((m + 1 : ℕ) : ℂ) + 1))).deriv]
      simp only [Nat.add_sub_cancel]; push_cast; ring
  have hdΨ (t : ℝ) : HasDerivAt (regularCoulombRadial C ℓ γ)
      (C * (deriv p t * g t + p t * deriv g t)) t := by
    rw [show regularCoulombRadial C ℓ γ = fun s ↦ C * (p s * g s) from funext fun s ↦ by
      rw [regularCoulombRadial_def]; dsimp only [p, g, M, a, b]; ring]
    exact (((hdp t).differentiableAt.hasDerivAt.mul (hdg t).differentiableAt.hasDerivAt).const_mul
      C)
  have hd2Ψ : deriv (deriv (regularCoulombRadial C ℓ γ)) ρ =
      C * (deriv (deriv p) ρ * g ρ + 2 * deriv p ρ * deriv g ρ + p ρ * deriv (deriv g) ρ) := by
    rw [funext fun t ↦ (hdΨ t).deriv]
    have hdp_diff : DifferentiableAt ℝ (deriv p) ρ := by
      rw [funext fun t ↦ (hdp t).deriv]
      exact (hasDerivAt_ofReal_pow ℓ ρ).differentiableAt.const_mul _
    have hd_sum := (((hdp_diff.hasDerivAt.mul (hdg ρ).differentiableAt.hasDerivAt).add
      ((hdp ρ).differentiableAt.hasDerivAt.mul hd2g.differentiableAt.hasDerivAt)).const_mul
      C).deriv
    change deriv (fun y ↦ C * ((deriv p * g + p * deriv g) y)) ρ = _
    rw [hd_sum]; ring
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  rw [← mul_right_inj' (pow_ne_zero 2 hρC), mul_zero, mul_add, hd2Ψ,
    show (ρ : ℂ) ^ 2 * (C * (deriv (deriv p) ρ * g ρ + 2 * deriv p ρ * deriv g ρ +
      p ρ * deriv (deriv g) ρ)) = C * (((ρ : ℂ) ^ 2 * deriv (deriv p) ρ) * g ρ +
      2 * (ρ : ℂ) ^ 2 * deriv p ρ * deriv g ρ + (ρ : ℂ) ^ 2 * p ρ * deriv (deriv g) ρ) by ring,
    hρ2_d2p, (hdp ρ).deriv, (hdg ρ).deriv, hd2g.deriv, regularCoulombRadial_def]
  have hode := Complex.kummerM_ode a hb (2 * Complex.I * (ρ : ℂ))
  dsimp only [p, g, M, a, b] at hode ⊢
  set E : ℂ := Complex.exp (-Complex.I * (ρ : ℂ))
  set M₀ : ℂ :=
    Complex.kummerM ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) (2 * (ℓ : ℂ) + 2) (2 * Complex.I * (ρ : ℂ))
  set M₁ : ℂ :=
    deriv (Complex.kummerM ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) (2 * (ℓ : ℂ) + 2))
      (2 * Complex.I * (ρ : ℂ))
  set M₂ : ℂ :=
    deriv (deriv (Complex.kummerM ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) (2 * (ℓ : ℂ) + 2)))
      (2 * Complex.I * (ρ : ℂ))
  push_cast
  rw [show (ρ : ℂ) ^ 2 * ((1 - 2 * (γ : ℂ) / (ρ : ℂ) - (ℓ : ℂ) * ((ℓ : ℂ) + 1) / (ρ : ℂ) ^ 2) *
        (C * (ρ : ℂ) ^ (ℓ + 1) * E * M₀)) =
      ((ρ : ℂ) ^ 2 - 2 * (γ : ℂ) * (ρ : ℂ) - (ℓ : ℂ) * ((ℓ : ℂ) + 1)) *
        (C * (ρ : ℂ) ^ (ℓ + 1) * E * M₀) by field_simp [hρC],
    pow_succ (ρ : ℂ) ℓ]
  have hcomb : -2 * Complex.I * C * (ρ : ℂ) ^ ℓ * (ρ : ℂ) ^ 2 * E *
      (2 * Complex.I * (ρ : ℂ) * M₂ + (2 * (ℓ : ℂ) + 2 - 2 * Complex.I * (ρ : ℂ)) * M₁ -
        ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) * M₀) = 0 := by
    rw [hode, mul_zero]
  linear_combination (norm := (ring_nf; rw [Complex.I_sq]; ring)) (-hcomb)

/-- Exact solution of the spherical radial partial-wave ODE by `coulombPartialWave ℓ γ` on
$\rho \neq 0$. -/
theorem coulombPartialWave_ode (ℓ : ℕ) (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    deriv (deriv (coulombPartialWave ℓ γ)) ρ +
      ((2 / ρ : ℝ) : ℂ) * deriv (coulombPartialWave ℓ γ) ρ +
      ((1 - 2 * γ / ρ - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2 : ℝ) : ℂ) *
        coulombPartialWave ℓ γ ρ = 0 := by
  have hev : coulombPartialWave ℓ γ =ᶠ[𝓝 ρ]
      fun r : ℝ ↦ regularCoulombRadial (coulombNormConst ℓ γ) ℓ γ r / (r : ℂ) := by
    filter_upwards [eventually_ne_nhds hρ] with r hr using coulombPartialWave_eq_div ℓ γ hr
  rw [hev.deriv.deriv_eq, hev.deriv_eq, coulombPartialWave_eq_div ℓ γ hρ,
    coulombPartialWaveODE_div_iff ℓ γ hρ
      ((contDiff_regularCoulombRadial _ ℓ γ).contDiffAt.of_le (by norm_num))]
  exact regularCoulombRadial_ode (coulombNormConst ℓ γ) ℓ γ hρ

/-- Exact 3D Coulomb Helmholtz solution for each separated multipole mode
$y \mapsto \psi_\ell(k\|y\|) P_\ell(y_3 / \|y\|)$ on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem schrodingerEq_coulomb_partialWave_mul_legendre (ℓ : ℕ) {k : ℝ} (hk : k ≠ 0) (γ : ℝ)
    {x : Vec3} (hx : x ≠ 0) :
    Δ (fun y : Vec3 ↦ coulombPartialWave ℓ γ (k * ‖y‖) *
          (((Polynomial.legendre ℓ).eval (y 2 / ‖y‖) : ℝ) : ℂ)) x +
        ((k ^ 2 - 2 * γ * k / ‖x‖ : ℝ) : ℂ) *
          (coulombPartialWave ℓ γ (k * ‖x‖) *
             (((Polynomial.legendre ℓ).eval (x 2 / ‖x‖) : ℝ) : ℂ)) = 0 := by
  rw [schrodingerEq_coulomb_multipole_factor ℓ hk hx
    ((contDiff_coulombPartialWave ℓ γ).contDiffAt.of_le (by norm_num)),
    coulombPartialWave_ode ℓ γ (mul_ne_zero hk (norm_ne_zero_iff.mpr hx)), zero_mul]

/-! ### 3. Coulomb Phase Shifts, Partial-Wave Asymptotics, and `γ = 0` Bessel Limit -/

/-- The real Coulomb phase shift $\delta_\ell(\gamma) = \arg \Gamma(\ell + 1 + i\gamma)$. -/
noncomputable def coulombPhaseShift (ℓ : ℕ) (γ : ℝ) : ℝ :=
  Complex.arg (Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ)))

lemma coulombPhaseShift_def (ℓ : ℕ) (γ : ℝ) :
    coulombPhaseShift ℓ γ =
      Complex.arg (Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ))) := by rfl

/-- In the absence of interaction ($\gamma = 0$), the Coulomb phase shift vanishes. -/
@[simp] theorem coulombPhaseShift_zero_gamma (ℓ : ℕ) :
    coulombPhaseShift ℓ 0 = 0 := by
  rw [coulombPhaseShift_def, Complex.ofReal_zero, mul_zero, add_zero,
    Complex.Gamma_nat_eq_factorial]
  exact Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)

/-- Polar decomposition
$\Gamma(\ell + 1 + i\gamma) = |\Gamma(\ell + 1 + i\gamma)| e^{i\delta_\ell}$. -/
theorem Gamma_eq_norm_mul_exp_coulombPhaseShift (ℓ : ℕ) (γ : ℝ) :
    Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ)) =
      (‖Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ))‖ : ℂ) *
        Complex.exp (Complex.I * (coulombPhaseShift ℓ γ : ℂ)) := by
  have h := (Complex.norm_mul_exp_arg_mul_I
    (Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ)))).symm
  rwa [mul_comm _ Complex.I, ← coulombPhaseShift_def] at h

/-- Any real phase $\delta$ satisfying $\Gamma(\ell + 1 + i\gamma) =
|\Gamma(\ell + 1 + i\gamma)| e^{i\delta}$ satisfies $e^{2i\delta} = e^{2i\delta_\ell}$. -/
theorem exp_two_mul_I_eq_coulombPhaseFactor_of_Gamma_eq (ℓ : ℕ) (γ : ℝ) {δ : ℝ}
    (hδ : Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ)) =
      (‖Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ))‖ : ℂ) *
        Complex.exp (Complex.I * (δ : ℂ))) :
    Complex.exp (2 * Complex.I * (δ : ℂ)) = coulombPhaseFactor ℓ γ := by
  have hnorm_ne : (‖Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ))‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (Gamma_nat_add_one_add_I_mul_ne_zero ℓ γ))
  have hconj := congr_arg (starRingEnd ℂ) hδ
  rw [← Complex.Gamma_conj, show starRingEnd ℂ ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ)) =
      (ℓ : ℂ) + 1 - Complex.I * (γ : ℂ) by simp [sub_eq_add_neg], map_mul,
    Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal] at hconj
  rw [coulombPhaseFactor_def, hδ, hconj, mul_div_mul_left _ _ hnorm_ne, ← Complex.exp_sub]
  congr 1; ring

/-- Identity $e^{2i\delta_\ell} = \Gamma(\ell + 1 + i\gamma) / \Gamma(\ell + 1 - i\gamma)$ for
`coulombPhaseShift`. -/
theorem exp_two_mul_I_coulombPhaseShift (ℓ : ℕ) (γ : ℝ) :
    Complex.exp (2 * Complex.I * (coulombPhaseShift ℓ γ : ℂ)) = coulombPhaseFactor ℓ γ :=
  exp_two_mul_I_eq_coulombPhaseFactor_of_Gamma_eq ℓ γ
    (Gamma_eq_norm_mul_exp_coulombPhaseShift ℓ γ)

/-- Existence of a real phase shift $\delta_\ell \in \mathbb{R}$ simultaneously satisfying
$\Gamma(\ell + 1 + i\gamma) = |\Gamma(\ell + 1 + i\gamma)| e^{i\delta_\ell}$ and
$e^{2i\delta_\ell} = \Gamma(\ell + 1 + i\gamma) / \Gamma(\ell + 1 - i\gamma)$. -/
theorem exists_real_coulombPhaseShift (ℓ : ℕ) (γ : ℝ) :
    ∃ δ : ℝ,
      Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ)) =
        (‖Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ))‖ : ℂ) *
          Complex.exp (Complex.I * (δ : ℂ)) ∧
      Complex.exp (2 * Complex.I * (δ : ℂ)) = coulombPhaseFactor ℓ γ :=
  ⟨coulombPhaseShift ℓ γ, Gamma_eq_norm_mul_exp_coulombPhaseShift ℓ γ,
    exp_two_mul_I_coulombPhaseShift ℓ γ⟩

/-- Asymptotic normalization constant
$\tilde{C}(C, \ell, \gamma) = C (2i)^{-\ell} \frac{\Gamma(2\ell + 2)}{\Gamma(\ell + 1 + i\gamma)}
e^{\pi\gamma/2}$ associated with a radial constant $C \in \mathbb{C}$. -/
noncomputable def coulombAsymptoticConst (C : ℂ) (ℓ : ℕ) (γ : ℝ) : ℂ :=
  C * (2 * Complex.I) ^ (-(ℓ : ℤ)) *
    (Complex.Gamma (2 * (ℓ : ℂ) + 2) /
      Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ))) *
    Complex.exp (π * (γ : ℂ) / 2)

lemma coulombAsymptoticConst_def (C : ℂ) (ℓ : ℕ) (γ : ℝ) :
    coulombAsymptoticConst C ℓ γ =
      C * (2 * Complex.I) ^ (-(ℓ : ℤ)) *
        (Complex.Gamma (2 * (ℓ : ℂ) + 2) /
           Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ))) *
        Complex.exp (π * (γ : ℂ) / 2) := by rfl

/-- Self-consistent scattering normalization $\tilde{C}(C(\ell, \gamma), \ell, \gamma) = 2\ell + 1$.
-/
@[simp] theorem coulombAsymptoticConst_coulombNormConst (ℓ : ℕ) (γ : ℝ) :
    coulombAsymptoticConst (coulombNormConst ℓ γ) ℓ γ = 2 * (ℓ : ℂ) + 1 := by
  rw [coulombAsymptoticConst_def, coulombNormConst_def, zpow_neg, zpow_natCast]
  have h2I : (2 * Complex.I) ^ ℓ ≠ 0 := pow_ne_zero ℓ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hG1 := Gamma_nat_add_one_add_I_mul_ne_zero ℓ γ
  have hG2 : Complex.Gamma (2 * (ℓ : ℂ) + 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]; positivity)
  have hexp : Complex.exp (-(π * (γ : ℂ) / 2)) * Complex.exp (π * (γ : ℂ) / 2) = 1 := by
    rw [← Complex.exp_add]; simp
  set G₁ : ℂ := Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ))
  set G₂ : ℂ := Complex.Gamma (2 * (ℓ : ℂ) + 2)
  set Em : ℂ := Complex.exp (-(π * (γ : ℂ) / 2))
  set Ep : ℂ := Complex.exp (π * (γ : ℂ) / 2)
  field_simp [h2I, hG1, hG2]; linear_combination (2 * (ℓ : ℂ) + 1) * hexp

/-- Large-$\rho$ $O(\rho^{-2})$ asymptotic expansion of $\Psi_\ell(\rho) / \rho$ into incoming and
phase-shifted outgoing spherical Coulomb waves for arbitrary constant $C \in \mathbb{C}$. -/
theorem isBigO_regularCoulombRadial_div_sub_asymptotic (C : ℂ) (ℓ : ℕ) (γ : ℝ) :
    (fun ρ : ℝ ↦ regularCoulombRadial C ℓ γ ρ / (ρ : ℂ) -
        (coulombAsymptoticConst C ℓ γ / (2 * Complex.I * (ρ : ℂ))) *
          ((-1 : ℂ) ^ (ℓ + 1) * Complex.exp (-Complex.I * (coulombRadialCoord γ ρ : ℂ)) +
            coulombPhaseFactor ℓ γ *
              Complex.exp (Complex.I * (coulombRadialCoord γ ρ : ℂ))))
      =O[atTop] fun ρ : ℝ ↦ ρ ^ (-2 : ℤ) := by
  let a : ℂ := (ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)
  let b : ℂ := 2 * (ℓ : ℂ) + 2
  have hb : ∀ n : ℕ, b + (n : ℂ) ≠ 0 := b_two_ell_add_two_ne_zero ℓ
  have hk := (Complex.isBigO_kummerM_mul_I_sub_asymptoticSum a hb 1).comp_tendsto
    (Filter.Tendsto.const_mul_atTop zero_lt_two tendsto_id)
  have hare : a.re = (ℓ : ℝ) + 1 := by simp [a]
  have hbre : b.re = 2 * (ℓ : ℝ) + 2 := by simp [b]
  rw [hare, hbre, show (ℓ : ℝ) + 1 - (2 * (ℓ : ℝ) + 2) = -((ℓ : ℝ) + 1) by ring, max_self,
    show -((ℓ : ℝ) + 1) - ((1 : ℕ) : ℝ) = -((ℓ : ℝ) + 2) by push_cast; ring] at hk
  have hpre : (fun ρ : ℝ ↦ C * (ρ : ℂ) ^ ℓ * Complex.exp (-Complex.I * (ρ : ℂ)))
      =O[atTop] fun ρ : ℝ ↦ ρ ^ ℓ := by
    rw [Asymptotics.isBigO_iff]; refine ⟨‖C‖, ?_⟩
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with ρ (hρ : 0 < ρ)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      show -Complex.I * (ρ : ℂ) = ((-ρ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (pow_nonneg hρ.le ℓ)]
  have hscale : (fun ρ : ℝ ↦ ρ ^ ℓ * (2 * ρ) ^ (-((ℓ : ℝ) + 2)))
      =O[atTop] fun ρ : ℝ ↦ ρ ^ (-2 : ℤ) := by
    refine ((Asymptotics.isBigO_refl (fun ρ : ℝ ↦ ρ ^ (-2 : ℤ)) atTop).const_mul_left
      ((2 : ℝ) ^ (-((ℓ : ℝ) + 2)))).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with ρ (hρ : 0 < ρ)
    rw [Real.mul_rpow zero_le_two hρ.le, ← Real.rpow_natCast ρ ℓ, mul_left_comm,
      ← Real.rpow_add hρ, show (ℓ : ℝ) + -((ℓ : ℝ) + 2) = ((-2 : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast]
  refine ((hpre.mul hk).trans hscale).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with ρ (hρ : 0 < ρ)
  dsimp only [Function.comp_apply, id_eq]
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hz0 : Complex.I * ((2 * ρ : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  have hdiv : regularCoulombRadial C ℓ γ ρ / (ρ : ℂ) =
      C * (ρ : ℂ) ^ ℓ * Complex.exp (-Complex.I * (ρ : ℂ)) *
        Complex.kummerM a b (Complex.I * ((2 * ρ : ℝ) : ℂ)) := by
    rw [regularCoulombRadial_def, pow_succ, show 2 * Complex.I * (ρ : ℂ) =
      Complex.I * ((2 * ρ : ℝ) : ℂ) by push_cast; ring]; dsimp only [a, b]; field_simp [hρ0]
  have h2I_ne : 2 * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hrho_pow : (ρ : ℂ) ^ ℓ * (Complex.I * ((2 * ρ : ℝ) : ℂ)) ^ (-((ℓ + 1 : ℕ) : ℂ)) =
      (2 * Complex.I) ^ (-(ℓ : ℤ)) / (2 * Complex.I * (ρ : ℂ)) := by
    rw [Complex.cpow_neg, Complex.cpow_natCast, zpow_neg, zpow_natCast,
      show Complex.I * ((2 * ρ : ℝ) : ℂ) = (2 * Complex.I) * (ρ : ℂ) by push_cast; ring,
      mul_pow, pow_succ (2 * Complex.I) ℓ, pow_succ (ρ : ℂ) ℓ]
    field_simp [h2I_ne, hρ0, pow_ne_zero ℓ h2I_ne, pow_ne_zero ℓ hρ0]
  have hpos_term : C * (ρ : ℂ) ^ ℓ * Complex.exp (-Complex.I * (ρ : ℂ)) *
      Complex.kummerAsymptoticSumPos a b 1 (Complex.I * ((2 * ρ : ℝ) : ℂ)) =
      (coulombAsymptoticConst C ℓ γ / (2 * Complex.I * (ρ : ℂ))) *
        (coulombPhaseFactor ℓ γ * Complex.exp (Complex.I * (coulombRadialCoord γ ρ : ℂ))) := by
    rw [Complex.kummerAsymptoticSumPos_one, show a - b = (-((ℓ + 1 : ℕ) : ℂ)) +
        (-Complex.I * (γ : ℂ)) by dsimp only [a, b]; push_cast; ring,
      Complex.cpow_add _ _ hz0,
      Complex.I_mul_ofReal_cpow_neg_I_mul (by positivity : 0 < 2 * ρ) (γ : ℂ)]
    set L₂ : ℝ := Real.log (2 * ρ)
    have hexp_c : Complex.exp (-Complex.I * (ρ : ℂ)) *
        Complex.exp (Complex.I * ((2 * ρ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (γ : ℂ) * (L₂ : ℂ)) =
        Complex.exp (Complex.I * (coulombRadialCoord γ ρ : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, coulombRadialCoord_def]
      change Complex.exp _ = Complex.exp (Complex.I * ((ρ - γ * L₂ : ℝ) : ℂ))
      congr 1; push_cast; ring
    have hG_pos := Gamma_nat_add_one_add_I_mul_ne_zero ℓ γ
    have hG_neg := Gamma_nat_add_one_sub_I_mul_ne_zero ℓ γ
    rw [coulombAsymptoticConst_def, coulombPhaseFactor_def]; dsimp only [a, b]
    set G₂ : ℂ := Complex.Gamma (2 * (ℓ : ℂ) + 2)
    set Gp : ℂ := Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ))
    set Gm : ℂ := Complex.Gamma ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ))
    rw [show C * (ρ : ℂ) ^ ℓ * Complex.exp (-Complex.I * (ρ : ℂ)) *
        (G₂ * Gm⁻¹ * Complex.exp (Complex.I * ((2 * ρ : ℝ) : ℂ)) *
          ((Complex.I * ((2 * ρ : ℝ) : ℂ)) ^ (-((ℓ + 1 : ℕ) : ℂ)) *
            (Complex.exp (π * (γ : ℂ) / 2) * Complex.exp (-Complex.I * (γ : ℂ) * (L₂ : ℂ))))) =
        C * ((ρ : ℂ) ^ ℓ * (Complex.I * ((2 * ρ : ℝ) : ℂ)) ^ (-((ℓ + 1 : ℕ) : ℂ))) *
          G₂ * Gm⁻¹ * Complex.exp (π * (γ : ℂ) / 2) *
          (Complex.exp (-Complex.I * (ρ : ℂ)) * Complex.exp (Complex.I * ((2 * ρ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (γ : ℂ) * (L₂ : ℂ))) by ring,
      hrho_pow, hexp_c]
    field_simp [hG_pos, hG_neg, h2I_ne, hρ0]
  have hneg_term : C * (ρ : ℂ) ^ ℓ * Complex.exp (-Complex.I * (ρ : ℂ)) *
      Complex.kummerAsymptoticSumNegUpper a b 1 (Complex.I * ((2 * ρ : ℝ) : ℂ)) =
      (coulombAsymptoticConst C ℓ γ / (2 * Complex.I * (ρ : ℂ))) *
        ((-1 : ℂ) ^ (ℓ + 1) * Complex.exp (-Complex.I * (coulombRadialCoord γ ρ : ℂ))) := by
    rw [Complex.kummerAsymptoticSumNegUpper_one,
      show -a = (-((ℓ + 1 : ℕ) : ℂ)) + (-Complex.I * (-(γ : ℂ))) by
        dsimp only [a]; push_cast; ring,
      show b - a = (ℓ : ℂ) + 1 + Complex.I * (γ : ℂ) by dsimp only [a, b]; ring,
      show Complex.I * π * a = ((ℓ + 1 : ℕ) : ℂ) * (π * Complex.I) + π * (γ : ℂ) by
        dsimp only [a]; push_cast; ring_nf; rw [Complex.I_sq]; ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, Complex.cpow_add _ _ hz0,
      Complex.I_mul_ofReal_cpow_neg_I_mul (by positivity : 0 < 2 * ρ) (-(γ : ℂ)),
      coulombAsymptoticConst_def, ← div_eq_mul_inv (Complex.Gamma b)]
    dsimp only [b]
    set L₂ : ℝ := Real.log (2 * ρ)
    have hexp_pi : Complex.exp (π * (γ : ℂ)) * Complex.exp (π * -(γ : ℂ) / 2) =
        Complex.exp (π * (γ : ℂ) / 2) := by rw [← Complex.exp_add]; congr 1; ring
    have hexp_c : Complex.exp (-Complex.I * (ρ : ℂ)) *
        Complex.exp (-Complex.I * -(γ : ℂ) * (L₂ : ℂ)) =
        Complex.exp (-Complex.I * (coulombRadialCoord γ ρ : ℂ)) := by
      rw [← Complex.exp_add, coulombRadialCoord_def]
      change Complex.exp _ = Complex.exp (-Complex.I * ((ρ - γ * L₂ : ℝ) : ℂ))
      congr 1; push_cast; ring
    set G_ratio : ℂ :=
      Complex.Gamma (2 * (ℓ : ℂ) + 2) / Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ))
    rw [show C * (ρ : ℂ) ^ ℓ * Complex.exp (-Complex.I * (ρ : ℂ)) *
        (G_ratio * ((-1 : ℂ) ^ (ℓ + 1) * Complex.exp (π * (γ : ℂ))) *
          ((Complex.I * ((2 * ρ : ℝ) : ℂ)) ^ (-((ℓ + 1 : ℕ) : ℂ)) *
            (Complex.exp (π * -(γ : ℂ) / 2) *
              Complex.exp (-Complex.I * -(γ : ℂ) * (L₂ : ℂ))))) =
        C * ((ρ : ℂ) ^ ℓ * (Complex.I * ((2 * ρ : ℝ) : ℂ)) ^ (-((ℓ + 1 : ℕ) : ℂ))) *
          G_ratio * ((-1 : ℂ) ^ (ℓ + 1)) *
          (Complex.exp (π * (γ : ℂ)) * Complex.exp (π * -(γ : ℂ) / 2)) *
          (Complex.exp (-Complex.I * (ρ : ℂ)) *
            Complex.exp (-Complex.I * -(γ : ℂ) * (L₂ : ℂ))) by ring,
      hrho_pow, hexp_pi, hexp_c]; ring
  rw [hdiv]; linear_combination -hpos_term - hneg_term

/-- Large-$\rho$ $O(\rho^{-2})$ asymptotic expansion of the normalized regular Coulomb partial wave
`coulombPartialWave ℓ γ ρ`. -/
theorem isBigO_coulombPartialWave_sub_asymptotic (ℓ : ℕ) (γ : ℝ) :
    (fun ρ : ℝ ↦ coulombPartialWave ℓ γ ρ -
        ((2 * (ℓ : ℂ) + 1) / (2 * Complex.I * (ρ : ℂ))) *
          ((-1 : ℂ) ^ (ℓ + 1) * Complex.exp (-Complex.I * (coulombRadialCoord γ ρ : ℂ)) +
            coulombPhaseFactor ℓ γ *
              Complex.exp (Complex.I * (coulombRadialCoord γ ρ : ℂ))))
      =O[atTop] fun ρ : ℝ ↦ ρ ^ (-2 : ℤ) := by
  refine (isBigO_regularCoulombRadial_div_sub_asymptotic (coulombNormConst ℓ γ) ℓ γ).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with ρ (hρ : 0 < ρ)
  rw [coulombPartialWave_eq_div ℓ γ hρ.ne', coulombAsymptoticConst_coulombNormConst]

private lemma iteratedDeriv_cexp_const_mul_real (c : ℂ) :
    ∀ ℓ : ℕ, iteratedDeriv ℓ (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) =
      fun x : ℝ ↦ c ^ ℓ * Complex.exp (c * (x : ℂ))
  | 0 => by ext x; simp
  | m + 1 => by
      rw [iteratedDeriv_succ, iteratedDeriv_cexp_const_mul_real c m]; ext x
      rw [(((((hasDerivAt_id' x).ofReal_comp).const_mul c).cexp).const_mul (c ^ m)).deriv,
        pow_succ]; simp; ring

/-- Exact free-particle consistency ($\gamma = 0$): `coulombPartialWave ℓ 0 ρ` reduces identically
to the Rayleigh–Bauer plane-wave radial mode $i^\ell (2\ell + 1) j_\ell(\rho)$. -/
theorem coulombPartialWave_zero_gamma (ℓ : ℕ) (ρ : ℝ) :
    coulombPartialWave ℓ 0 ρ =
      Complex.I ^ ℓ * (2 * (ℓ : ℂ) + 1) * Complex.sphericalBesselJ ℓ (ρ : ℂ) := by
  have hf_smooth : ContDiff ℝ ℓ (fun x : ℝ ↦ Complex.exp (Complex.I * (ρ : ℂ) * (x : ℂ))) :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).of_le (by exact_mod_cast le_top)
  have hrod : 2 * Complex.I ^ ℓ * Complex.sphericalBesselJ ℓ (ρ : ℂ) =
      (1 / ((2 ^ ℓ * ℓ.factorial : ℕ) : ℂ)) *
        ∫ x in (-1 : ℝ)..1,
          ((Complex.I * (ρ : ℂ)) ^ ℓ * Complex.exp (Complex.I * (ρ : ℂ) * (x : ℂ))) *
            (((1 - x ^ 2) ^ ℓ : ℝ) : ℂ) := by
    rw [← Polynomial.integral_exp_mul_legendre_eq_sphericalBesselJ,
      Polynomial.integral_mul_legendre_eq_iteratedDeriv_one_sub_sq ℓ hf_smooth,
      iteratedDeriv_cexp_const_mul_real (Complex.I * (ρ : ℂ)) ℓ]
  rw [coulombPartialWave_def, coulombNormConst_def]
  simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_zero, zero_div, neg_zero,
    Complex.exp_zero, mul_one]
  have hre1 : 0 < ((ℓ : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
  have hre2 : 0 < (2 * (ℓ : ℂ) + 2).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]; positivity
  have heuler := Complex.kummerM_eq_euler_integral_of_re_pos
    (a := (ℓ : ℂ) + 1) (b := 2 * (ℓ : ℂ) + 2) hre1
    (by rwa [show 2 * (ℓ : ℂ) + 2 - ((ℓ : ℂ) + 1) = (ℓ : ℂ) + 1 by ring])
    (2 * Complex.I * (ρ : ℂ))
  rw [show 2 * (ℓ : ℂ) + 2 - ((ℓ : ℂ) + 1) = (ℓ : ℂ) + 1 by ring,
    show (ℓ : ℂ) + 1 - 1 = (ℓ : ℂ) by ring] at heuler
  rw [heuler]
  let g : ℝ → ℂ := fun t ↦
    Complex.exp (2 * Complex.I * (ρ : ℂ) * (t : ℂ)) * (t : ℂ) ^ ℓ * (1 - (t : ℂ)) ^ ℓ
  have hg_eq : (∫ t in (0 : ℝ)..1,
      Complex.exp (2 * Complex.I * (ρ : ℂ) * (t : ℂ)) *
        (t : ℂ) ^ (ℓ : ℂ) * (1 - (t : ℂ)) ^ (ℓ : ℂ)) = ∫ t in (0 : ℝ)..1, g t :=
    intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [g]; rw [Complex.cpow_natCast, Complex.cpow_natCast]
  have hsub := intervalIntegral.integral_comp_mul_add (f := g) (a := (-1 : ℝ)) (b := 1)
    (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * -1 + 1 / 2 = 0 by norm_num,
    show (1 / 2 : ℝ) * 1 + 1 / 2 = 1 by norm_num, show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num,
    Complex.real_smul, Complex.ofReal_ofNat] at hsub
  have hint_eq : (∫ x in (-1 : ℝ)..1,
      ((Complex.I * (ρ : ℂ)) ^ ℓ * Complex.exp (Complex.I * (ρ : ℂ) * (x : ℂ))) *
        (((1 - x ^ 2) ^ ℓ : ℝ) : ℂ)) =
      (4 : ℂ) ^ ℓ * (ρ : ℂ) ^ ℓ * Complex.I ^ ℓ * Complex.exp (-Complex.I * (ρ : ℂ)) *
        (2 * ∫ t in (0 : ℝ)..1, g t) := by
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [g]
    have hexp_x : Complex.exp (-Complex.I * (ρ : ℂ)) *
        Complex.exp (2 * Complex.I * (ρ : ℂ) * (((1 / 2 : ℝ) * x + 1 / 2 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (ρ : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hpoly_x : (4 : ℂ) ^ ℓ * (((1 / 2 : ℝ) * x + 1 / 2 : ℝ) : ℂ) ^ ℓ *
        (1 - (((1 / 2 : ℝ) * x + 1 / 2 : ℝ) : ℂ)) ^ ℓ = (((1 - x ^ 2) ^ ℓ : ℝ) : ℂ) := by
      push_cast; rw [← mul_pow, ← mul_pow]; congr 1; ring
    rw [← hexp_x, ← hpoly_x, mul_pow]; ring
  rw [hg_eq, Complex.Gamma_nat_eq_factorial]
  rw [hint_eq] at hrod; push_cast at hrod
  set G₂ : ℂ := Complex.Gamma (2 * (ℓ : ℂ) + 2)
  set I_g : ℂ := ∫ t in (0 : ℝ)..1, g t
  set Em : ℂ := Complex.exp (-Complex.I * (ρ : ℂ))
  have hG1_ne : (ℓ.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  have hG2_ne : G₂ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre2
  have h2ℓ_ne : ((2 : ℂ) ^ ℓ) ≠ 0 := pow_ne_zero ℓ two_ne_zero
  rw [show (4 : ℂ) ^ ℓ = (2 : ℂ) ^ ℓ * (2 : ℂ) ^ ℓ by rw [← mul_pow]; norm_num] at hrod
  rw [mul_pow 2 Complex.I ℓ]
  field_simp [hG1_ne, hG2_ne, h2ℓ_ne] at hrod ⊢
  linear_combination (2 * (ℓ : ℂ) + 1) * hrod.symm

/-- Large-$\rho$ $O(\rho^{-2})$ asymptotic decomposition of the plane-wave spherical Bessel mode
$i^\ell (2\ell + 1) j_\ell(\rho)$ into incoming and outgoing spherical waves. -/
theorem isBigO_sphericalBesselJ_mode_sub_asymptotic (ℓ : ℕ) :
    (fun ρ : ℝ ↦ Complex.I ^ ℓ * (2 * (ℓ : ℂ) + 1) * Complex.sphericalBesselJ ℓ (ρ : ℂ) -
        ((2 * (ℓ : ℂ) + 1) / (2 * Complex.I * (ρ : ℂ))) *
          ((-1 : ℂ) ^ (ℓ + 1) * Complex.exp (-Complex.I * (ρ : ℂ)) +
            Complex.exp (Complex.I * (ρ : ℂ))))
      =O[atTop] fun ρ : ℝ ↦ ρ ^ (-2 : ℤ) := by
  refine (isBigO_coulombPartialWave_sub_asymptotic ℓ 0).congr' ?_ EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun ρ ↦ by
    dsimp only
    rw [coulombPartialWave_zero_gamma, coulombPhaseFactor_zero_gamma, one_mul,
      coulombRadialCoord_def, zero_mul, sub_zero]

end Papers.arxiv_2211_14113
