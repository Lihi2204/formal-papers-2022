module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Klyuev, Sanjay Raman,
   "Multiplication Kernels for the Analytic Langlands Program in Genus Zero", arXiv:2212.06932,
   https://arxiv.org/abs/2212.06932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06932.TemperedFourier
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Meromorphic.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
public import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Riesz Distributions `|u|^s` on `ℂ` and Their Fourier Transforms (Appendix B, Lemmas B.4–B.5)

Formalization of Appendix B of Klyuev and Raman, *Multiplication Kernels for the Analytic
Langlands Program in Genus Zero*, `arXiv:2212.06932` (planar/Wirtinger Laplacians, polar
integration and radial IBP, Lemma B.4 meromorphic continuation `rieszDistC`, simple-pole analysis
at `s = -2`, and Lemma B.5 Fourier transform on `ℂ \ 2ℤ` with counterexample to the printed
constant). All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_06932

open MeasureTheory Filter Topology SchwartzMap TemperedDistribution
open scoped Real InnerProductSpace FourierTransform ComplexConjugate ENNReal ContDiff
  LineDeriv Laplacian

/-! ### Private Polar, Power, and Decay Helpers -/

private lemma ae_ne_zero_complex : ∀ᵐ u : ℂ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
private lemma norm_ofReal_cpow_of_pos {r : ℝ} (hr : 0 < r) (s : ℂ) : ‖(r : ℂ) ^ s‖ = r ^ s.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hr s
private lemma ofReal_cpow_add_one {r : ℝ} (hr : 0 < r) (s : ℂ) :
    (r : ℂ) * (r : ℂ) ^ s = (r : ℂ) ^ (s + 1) := by
  rw [Complex.cpow_add _ _ (by exact_mod_cast hr.ne'), Complex.cpow_one, mul_comm]
private lemma ofReal_rpow_cpow {r : ℝ} (hr : 0 < r) (a : ℝ) (z : ℂ) :
    ((r ^ a : ℝ) : ℂ) ^ z = (r : ℂ) ^ ((a : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.rpow_pos_of_pos hr a).ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hr.ne'),
    ← Complex.ofReal_log (Real.rpow_pos_of_pos hr a).le, ← Complex.ofReal_log hr.le,
    Real.log_rpow hr]; congr 1; push_cast; ring
private lemma ofReal_sq_cpow_half {r : ℝ} (hr : 0 < r) (s : ℂ) :
    ((r ^ 2 : ℝ) : ℂ) ^ (s / 2) = (r : ℂ) ^ s := by
  simpa [Real.rpow_two, mul_div_cancel₀ s (two_ne_zero : (2 : ℂ) ≠ 0)] using
    ofReal_rpow_cpow hr 2 (s / 2)
private lemma measurable_ofReal_cpow (s : ℂ) : Measurable (fun r : ℝ => (r : ℂ) ^ s) := by
  rw [show (fun r : ℝ => (r : ℂ) ^ s) =
      fun r : ℝ => if r = 0 then (0 : ℂ) ^ s else Complex.exp (Complex.log (r : ℂ) * s) by
    ext r; split_ifs with h
    · simp [h]
    · exact Complex.cpow_def_of_ne_zero (by exact_mod_cast h) s]
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (Complex.continuous_exp.measurable.comp
      ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).mul_const s))
private lemma measurable_norm_cpow (s : ℂ) : Measurable (fun u : ℂ => (‖u‖ : ℂ) ^ s) :=
  (measurable_ofReal_cpow s).comp continuous_norm.measurable
private lemma continuous_complex_polarCoord_symm :
    Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
  rw [show (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
      fun p => (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) from
    funext Complex.polarCoord_symm_apply]; fun_prop
private lemma integrableOn_Ioi_of_rpow_bounds {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a : ℝ} (ha : -1 < a)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))))
    (h0 : ∃ C₀ : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖f r‖ ≤ C₀ * r ^ a)
    (h1 : ∃ (C₁ : ℝ) (b : ℝ), b < -1 ∧ ∀ r ∈ Set.Ioi (1 : ℝ), ‖f r‖ ≤ C₁ * r ^ b) :
    IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
  rcases h0 with ⟨C₀, hC₀⟩; rcases h1 with ⟨C₁, b, hb, hC₁⟩
  have hIoo : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume :=
    (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr ha).const_mul C₀).mono'
      (hf_meas.mono_set Set.Ioo_subset_Ioi_self)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hC₀ r hr)
  have hIoi : IntegrableOn f (Set.Ioi (1 : ℝ)) volume :=
    ((integrableOn_Ioi_rpow_of_lt hb zero_lt_one).const_mul C₁).mono'
      (hf_meas.mono_set (Set.Ioi_subset_Ioi zero_le_one))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using hC₁ r hr)
  refine (hIoo.union hIoi).congr_set_ae (MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null (fun r ⟨hr0, hnot⟩ => ?_) (measure_singleton 1),
     measure_mono_null (fun r ⟨hr1, hnot⟩ =>
       hr1.elim (fun h => (hnot h.1).elim) (fun h => (hnot (zero_lt_one.trans h)).elim))
       (measure_empty (μ := volume))⟩)
  simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioi] at hnot; push Not at hnot
  exact Set.mem_singleton_iff.mpr (by linarith [hnot.1 hr0, hnot.2])
private lemma integrable_of_polar_bound {g : ℂ → ℂ} (hg_meas : Measurable g)
    (hbound : ∃ φ : ℝ → ℝ, IntegrableOn φ (Set.Ioi (0 : ℝ)) volume ∧
      ∀ r ∈ Set.Ioi (0 : ℝ), ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
        r * ‖g (Complex.polarCoord.symm (r, θ))‖ ≤ φ r) :
    Integrable g volume ∧ IntegrableOn (fun p : ℝ × ℝ => p.1 • g (Complex.polarCoord.symm p))
        polarCoord.target volume := by
  rcases hbound with ⟨φ, hφ_int, hφ_le⟩
  have hdom : IntegrableOn (fun p : ℝ × ℝ => φ p.1) polarCoord.target volume := by
    change Integrable (fun p : ℝ × ℝ => φ p.1)
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; simpa [mul_one] using hφ_int.mul_prod
      (integrable_const (1 : ℝ) (μ := volume.restrict (Set.Ioo (-Real.pi) Real.pi)))
  have hp_int : IntegrableOn (fun p : ℝ × ℝ => p.1 • g (Complex.polarCoord.symm p))
      polarCoord.target volume := hdom.mono' (continuous_fst.measurable.smul
    (hg_meas.comp continuous_complex_polarCoord_symm.measurable)).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
          rw [norm_smul, Real.norm_of_nonneg hp.1.le]; exact hφ_le p.1 hp.1 p.2 hp.2)
  refine ⟨⟨hg_meas.aestronglyMeasurable, ?_⟩, hp_int⟩
  rw [HasFiniteIntegral, ← Complex.lintegral_comp_polarCoord_symm (fun u => ‖g u‖ₑ),
    setLIntegral_congr_fun polarCoord.open_target.measurableSet (fun p hp => by
      dsimp only; rw [smul_eq_mul, eNorm_smul, Real.eNorm_eq_ofReal hp.1.le] :
      Set.EqOn (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • ‖g (Complex.polarCoord.symm p)‖ₑ)
        (fun p : ℝ × ℝ => ‖p.1 • g (Complex.polarCoord.symm p)‖ₑ) polarCoord.target)]
  exact hp_int.hasFiniteIntegral
private noncomputable def polyWeight (k : ℕ) (u : ℂ) : ℂ := ((1 + ‖u‖ ^ 2 : ℝ) ^ k : ℂ)
private lemma polyWeight_hasTemperateGrowth (k : ℕ) : (polyWeight k).HasTemperateGrowth := by
  rw [show polyWeight k = fun u : ℂ => (1 + ((u.re : ℂ) ^ 2 + (u.im : ℂ) ^ 2)) ^ k by
    ext u; dsimp [polyWeight]; rw [Complex.sq_norm, Complex.normSq_apply]; push_cast; ring]
  exact ((Function.HasTemperateGrowth.const (1 : ℂ)).add
    (((Complex.ofRealCLM.comp Complex.reCLM).hasTemperateGrowth.pow 2).add
      ((Complex.ofRealCLM.comp Complex.imCLM).hasTemperateGrowth.pow 2))).pow k
private lemma polyWeight_ne_zero (k : ℕ) (u : ℂ) : polyWeight k u ≠ 0 := by
  dsimp [polyWeight]; exact_mod_cast (by positivity : (0 : ℝ) < (1 + ‖u‖ ^ 2) ^ k).ne'
private lemma norm_polyWeight (k : ℕ) (u : ℂ) : ‖polyWeight k u‖ = (1 + ‖u‖ ^ 2) ^ k := by
  dsimp [polyWeight]; rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
private lemma integrable_and_polar_norm_rpow_div_poly {s : ℂ} (hs : -2 < s.re) :
    let k : ℕ := Nat.ceil (max 0 (s.re + 3))
    Integrable (fun u : ℂ => ((‖u‖ : ℂ) ^ s) / polyWeight k u) volume ∧
      IntegrableOn (fun p : ℝ × ℝ => p.1 • (((‖Complex.polarCoord.symm p‖ : ℂ) ^ s) /
          polyWeight k (Complex.polarCoord.symm p))) polarCoord.target volume := by
  intro k; refine integrable_of_polar_bound ((measurable_norm_cpow s).div
    (polyWeight_hasTemperateGrowth k).1.continuous.measurable)
    ⟨fun r => r ^ (s.re + 1) / (1 + r ^ 2) ^ k,
      integrableOn_Ioi_of_rpow_bounds (a := s.re + 1) (by linarith)
        ((measurable_id.pow_const (s.re + 1)).div
          (by fun_prop : Continuous fun r : ℝ => (1 + r ^ 2) ^ k).measurable).aestronglyMeasurable
        ⟨1, fun r hr => by
          rw [one_mul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hr.1.le _)
            (by positivity))]
          exact div_le_self (Real.rpow_nonneg hr.1.le _) (one_le_pow₀ (by nlinarith))⟩
        ⟨1, -2, by norm_num, fun r hr => by
          have hr0 : 0 < r := zero_lt_one.trans hr
          rw [one_mul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hr0.le _)
            (by positivity))]
          exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hr0.le _)
            (Real.rpow_pos_of_pos hr0 _) ((Real.rpow_le_rpow_of_exponent_le hr.le
              ((le_max_right 0 _).trans (Nat.le_ceil _))).trans
              (by rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hr0.le (by nlinarith) k)))
            |>.trans_eq (by rw [← Real.rpow_sub hr0]; ring_nf)⟩, fun r hr θ _ => ?_⟩
  rw [norm_div, norm_polyWeight, Complex.norm_polarCoord_symm, abs_of_pos hr,
    norm_ofReal_cpow_of_pos hr, ← mul_div_assoc,
    show r * r ^ s.re = r ^ (s.re + 1) by rw [Real.rpow_add hr, Real.rpow_one, mul_comm]]

/-! ### Part 1: Planar Laplacian, Polar Integration, and Radial Integration by Parts -/

/-- The planar Laplacian `Δ = ∂₁² + ∂_I²` on complex Schwartz functions `𝓢(ℂ, ℂ)`. -/
noncomputable def planarLaplacian (f : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) :=
  ∂_{(1 : ℂ)} (∂_{(1 : ℂ)} f) + ∂_{Complex.I} (∂_{Complex.I} f)
theorem planarLaplacian_def : planarLaplacian = fun f : 𝓢(ℂ, ℂ) =>
    ∂_{(1 : ℂ)} (∂_{(1 : ℂ)} f) + ∂_{Complex.I} (∂_{Complex.I} f) := by rfl
theorem planarLaplacian_eq_laplacian (f : 𝓢(ℂ, ℂ)) : planarLaplacian f = Δ f :=
  (SchwartzMap.laplacian_eq_lineDerivOp_one_I f).symm

/-- The planar Laplacian as a continuous linear map on `𝓢(ℂ, ℂ)`. -/
noncomputable def planarLaplacianCLM : 𝓢(ℂ, ℂ) →L[ℂ] 𝓢(ℂ, ℂ) := LineDeriv.laplacianCLM ℂ ℂ 𝓢(ℂ, ℂ)
@[simp] theorem planarLaplacianCLM_apply (f : 𝓢(ℂ, ℂ)) :
    planarLaplacianCLM f = planarLaplacian f := by
  rw [planarLaplacianCLM, SchwartzMap.laplacianCLM_eq, planarLaplacian_eq_laplacian]

/-- The Wirtinger-normalized Laplacian `∂_u ∂_{\bar u} = (1 / 4) Δ` on `𝓢(ℂ, ℂ)`. -/
noncomputable def wirtingerLaplacian (f : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) := ((4 : ℂ)⁻¹) • planarLaplacian f
theorem wirtingerLaplacian_def :
    wirtingerLaplacian = fun f : 𝓢(ℂ, ℂ) => ((4 : ℂ)⁻¹) • planarLaplacian f := by rfl
@[simp] theorem wirtingerLaplacian_apply (f : 𝓢(ℂ, ℂ)) (u : ℂ) :
    wirtingerLaplacian f u = (4 : ℂ)⁻¹ * planarLaplacian f u := by rfl
theorem wirtingerLaplacian_iterate (m : ℕ) (f : 𝓢(ℂ, ℂ)) :
    wirtingerLaplacian^[m] f = (((4 : ℂ)⁻¹) ^ m) • (planarLaplacian^[m] f) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, wirtingerLaplacian,
      planarLaplacian_eq_laplacian, planarLaplacian_eq_laplacian,
      ← SchwartzMap.laplacianCLM_eq (𝕜 := ℂ), ← SchwartzMap.laplacianCLM_eq (𝕜 := ℂ),
      map_smul, smul_smul, pow_succ']

/-- Paper Fourier transform of the distributional Laplacian: `𝓕_p (Δ T) = -‖y‖² • 𝓕_p T`. -/
theorem paperFourierDist_laplacian (T : 𝓢'(ℂ, ℂ)) :
    paperFourierDist (Δ T) = TemperedDistribution.smulLeftCLM ℂ
        (fun y : ℂ => -((‖y‖ ^ 2 : ℝ) : ℂ)) (paperFourierDist T) := by
  have h1 : (fun y : ℂ => (⟪y, (1 : ℂ)⟫_ℝ : ℂ)).HasTemperateGrowth := by fun_prop
  have hI : (fun y : ℂ => (⟪y, Complex.I⟫_ℝ : ℂ)).HasTemperateGrowth := by fun_prop
  rw [TemperedDistribution.laplacian_eq_lineDerivOp_one_I, map_add,
    paperFourierDist_lineDerivOp, paperFourierDist_lineDerivOp,
    paperFourierDist_lineDerivOp, paperFourierDist_lineDerivOp,
    map_smul, map_smul, smul_smul, smul_smul,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply h1 h1,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hI hI,
    show (-Complex.I) * (-Complex.I) = (-1 : ℂ) by rw [neg_mul_neg, ← sq, Complex.I_sq],
    neg_one_smul, neg_one_smul, ← neg_apply, ← neg_apply,
    ← TemperedDistribution.smulLeftCLM_neg (h1.mul h1),
    ← TemperedDistribution.smulLeftCLM_neg (hI.mul hI), ← add_apply,
    ← TemperedDistribution.smulLeftCLM_add (h1.mul h1).neg (hI.mul hI).neg]; congr 2; ext y
  simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Complex.inner, one_mul, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, zero_mul, zero_sub]
  rw [Complex.sq_norm, Complex.normSq_apply]; push_cast; ring

/-- The radial average of a Schwartz function `f : 𝓢(ℂ, ℂ)` over the circle of radius `r`. -/
noncomputable def radialAvg (f : 𝓢(ℂ, ℂ)) (r : ℝ) : ℂ :=
  (2 * Real.pi)⁻¹ • ∫ θ in Set.Ioo (-Real.pi) Real.pi, f (Complex.polarCoord.symm (r, θ))
theorem radialAvg_def : radialAvg = fun f r => (2 * Real.pi)⁻¹ •
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, f (Complex.polarCoord.symm (r, θ)) := by rfl
theorem radialAvg_apply (f : 𝓢(ℂ, ℂ)) (r : ℝ) : radialAvg f r = (2 * Real.pi)⁻¹ •
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, f (Complex.polarCoord.symm (r, θ)) := by rfl

private lemma integrable_and_polar_norm_rpow_mul_schwartz {s : ℂ} (hs : -2 < s.re) (f : 𝓢(ℂ, ℂ)) :
    Integrable (fun u : ℂ => ((‖u‖ : ℂ) ^ s) * f u) volume ∧
      IntegrableOn (fun p : ℝ × ℝ => p.1 • (((‖Complex.polarCoord.symm p‖ : ℂ) ^ s) *
          f (Complex.polarCoord.symm p))) polarCoord.target volume := by
  let k : ℕ := Nat.ceil (max 0 (s.re + 3))
  let g : 𝓢(ℂ, ℂ) := SchwartzMap.smulLeftCLM ℂ (polyWeight k) f
  set C : ℝ := SchwartzMap.seminorm ℂ 0 0 g
  have hle : ∀ u : ℂ, ‖((‖u‖ : ℂ) ^ s) * f u‖ ≤ C * ‖((‖u‖ : ℂ) ^ s) / polyWeight k u‖ :=
    fun u => by
      rw [show ((‖u‖ : ℂ) ^ s) * f u = (((‖u‖ : ℂ) ^ s) / polyWeight k u) * g u by
        rw [SchwartzMap.smulLeftCLM_apply_apply (polyWeight_hasTemperateGrowth k), smul_eq_mul,
          ← mul_assoc, div_mul_cancel₀ _ (polyWeight_ne_zero k u)], norm_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ g u) (norm_nonneg _)
  obtain ⟨h1, h2⟩ := integrable_and_polar_norm_rpow_div_poly hs
  refine ⟨(h1.norm.const_mul C).mono' ((measurable_norm_cpow s).mul
      f.continuous.measurable).aestronglyMeasurable (Filter.Eventually.of_forall hle),
    (h2.norm.const_mul C).mono' (continuous_fst.measurable.smul (((measurable_norm_cpow s).mul
      f.continuous.measurable).comp continuous_complex_polarCoord_symm.measurable)
      ).aestronglyMeasurable ?_⟩
  filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hp.1.le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hle _) hp.1.le

/-- For `Re s > -2` and `f : 𝓢(ℂ, ℂ)`, `u ↦ |u|^s f(u)` is Lebesgue integrable on `ℂ`. -/
theorem integrable_norm_rpow_mul_schwartz {s : ℂ} (hs : -2 < s.re) (f : 𝓢(ℂ, ℂ)) :
    Integrable (fun u : ℂ => ((‖u‖ : ℂ) ^ s) * f u) volume :=
  (integrable_and_polar_norm_rpow_mul_schwartz hs f).1

/-- For `Re s > -2`, `u ↦ |u|^s` is locally integrable on `ℂ`. -/
theorem locallyIntegrable_norm_rpow {s : ℂ} (hs : -2 < s.re) :
    LocallyIntegrable (fun u : ℂ => (‖u‖ : ℂ) ^ s) volume := by
  rw [MeasureTheory.locallyIntegrable_iff]; intro K hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  let g : 𝓢(ℂ, ℂ) := SchwartzMap.gaussian (b := (1 : ℂ)) (by norm_num)
  obtain ⟨u₀, _, hmin⟩ := hK.exists_isMinOn hKne (continuous_norm.comp g.continuous).continuousOn
  have hm : 0 < ‖g u₀‖ := by
    rw [SchwartzMap.gaussian_apply]; simp [Complex.norm_exp, Real.exp_pos]
  refine ((integrable_norm_rpow_mul_schwartz hs g).norm.const_mul ‖g u₀‖⁻¹).integrableOn.mono'
    (measurable_norm_cpow s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with u hu
  have hle : ‖g u₀‖ ≤ ‖g u‖ := hmin hu; rw [norm_mul]
  exact (by field_simp [hm.ne'] :
    ‖(‖u‖ : ℂ) ^ s‖ = ‖g u₀‖⁻¹ * (‖(‖u‖ : ℂ) ^ s‖ * ‖g u₀‖)).trans_le (by gcongr)

/-- Polar-coordinate integral identity for `|u|^s f(u)` when `Re s > -2`. -/
theorem integral_norm_rpow_mul_schwartz {s : ℂ} (hs : -2 < s.re) (f : 𝓢(ℂ, ℂ)) :
    ∫ u : ℂ, ((‖u‖ : ℂ) ^ s) * f u = ∫ r in Set.Ioi (0 : ℝ), (r : ℂ) ^ (s + 1) *
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, f (Complex.polarCoord.symm (r, θ)) := by
  have hpol := (integrable_and_polar_norm_rpow_mul_schwartz hs f).2
  rw [← Complex.integral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, Measure.volume_eq_prod] at hpol ⊢
  rw [MeasureTheory.setIntegral_prod _ hpol]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  rw [show ‖Complex.polarCoord.symm (r, θ)‖ = r by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hr],
    Complex.real_smul, ← mul_assoc, ofReal_cpow_add_one hr]

private lemma integrable_of_ball_compl_cpow {h : ℂ → ℂ} {s : ℂ} (hh_meas : Measurable h)
    (hnear : IntegrableOn (fun u : ℂ => ‖u‖ ^ s.re * ‖h u‖) (Metric.ball (0 : ℂ) 1) volume)
    (hfar : IntegrableOn (fun u : ℂ => ‖u‖ ^ s.re * ‖h u‖) (Metric.ball (0 : ℂ) 1)ᶜ volume) :
    Integrable (fun u : ℂ => ((‖u‖ : ℂ) ^ s) * h u) volume :=
  (((integrable_indicator_iff measurableSet_ball).mpr hnear).add
    ((integrable_indicator_iff measurableSet_ball.compl).mpr hfar)).mono'
    ((measurable_norm_cpow s).mul hh_meas).aestronglyMeasurable (by
      filter_upwards [ae_ne_zero_complex] with u hu
      rw [norm_mul, norm_ofReal_cpow_of_pos (norm_pos_iff.mpr hu)]
      by_cases hmem : u ∈ Metric.ball (0 : ℂ) 1 <;> simp [hmem])
private lemma differentiableOn_integral_cpow_mul {h : ℂ → ℂ} {α : ℝ} (hh_meas : Measurable h)
    (hnear : ∀ β : ℝ, α < β →
      IntegrableOn (fun u : ℂ => ‖u‖ ^ β * ‖h u‖) (Metric.ball (0 : ℂ) 1) volume)
    (hfar : ∀ β : ℝ,
      IntegrableOn (fun u : ℂ => ‖u‖ ^ β * ‖h u‖) (Metric.ball (0 : ℂ) 1)ᶜ volume) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ u : ℂ, ((‖u‖ : ℂ) ^ s) * h u) {s : ℂ | α < s.re} := by
  intro s₀ hs₀; change α < s₀.re at hs₀
  set δ : ℝ := (s₀.re - α) / 4; set a : ℝ := s₀.re - δ; set b : ℝ := s₀.re + δ
  set ε : ℝ := (a - α) / 2; have hε : 0 < ε := by dsimp [ε, a, δ]; linarith
  let bound : ℂ → ℝ := fun u =>
    (Metric.ball (0 : ℂ) 1).indicator (fun u => ε⁻¹ * (‖u‖ ^ (a - ε) * ‖h u‖)) u +
    (Metric.ball (0 : ℂ) 1)ᶜ.indicator (fun u => ‖u‖ ^ (b + 1) * ‖h u‖) u
  have hbound_int : Integrable bound volume := ((integrable_indicator_iff measurableSet_ball).mpr
      ((hnear (a - ε) (by dsimp [ε, a, δ]; linarith)).const_mul ε⁻¹)).add
      ((integrable_indicator_iff measurableSet_ball.compl).mpr (hfar (b + 1)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ (show 0 < δ by dsimp [δ]; linarith))
    (Filter.Eventually.of_forall fun s =>
      ((measurable_norm_cpow s).mul hh_meas).aestronglyMeasurable)
    (integrable_of_ball_compl_cpow hh_meas (hnear s₀.re hs₀) (hfar s₀.re))
    ((((measurable_norm_cpow s₀).mul (Complex.measurable_log.comp
      (Complex.continuous_ofReal.comp continuous_norm).measurable)).mul
      hh_meas).aestronglyMeasurable) ?_ hbound_int (by
      filter_upwards [ae_ne_zero_complex] with u hu s _
      simpa using ((hasDerivAt_id s).const_cpow
        (Or.inl (by exact_mod_cast (norm_pos_iff.mpr hu).ne'))).mul_const (h u))).2
    |>.differentiableAt.differentiableWithinAt
  filter_upwards [ae_ne_zero_complex] with u hu s hs
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hdist : |s.re - s₀.re| < δ :=
    (by simpa using Complex.abs_re_le_norm (s - s₀) : |s.re - s₀.re| ≤ ‖s - s₀‖).trans_lt
      (by simpa [dist_eq_norm] using Metric.mem_ball.mp hs)
  rw [norm_mul, norm_mul, norm_ofReal_cpow_of_pos hu_pos, ← Complex.ofReal_log hu_pos.le,
    Complex.norm_real, Real.norm_eq_abs]
  by_cases hmem : u ∈ Metric.ball (0 : ℂ) 1
  · have hlt : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hmem
    simp only [bound, Set.indicator_of_mem hmem,
      Set.indicator_of_notMem (fun h : u ∈ (Metric.ball (0 : ℂ) 1)ᶜ => h hmem), add_zero]
    have hlog : |Real.log ‖u‖| ≤ ε⁻¹ * ‖u‖ ^ (-ε) := by
      rw [abs_of_nonpos (Real.log_nonpos hu_pos.le hlt.le)]
      have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos (-ε))
      rw [Real.log_rpow hu_pos] at h2
      exact (by field_simp [hε.ne'] : -Real.log ‖u‖ = ε⁻¹ * (ε * (-Real.log ‖u‖))).trans_le
        (by gcongr; linarith)
    have hpow : ‖u‖ ^ s.re ≤ ‖u‖ ^ a := Real.rpow_le_rpow_of_exponent_ge hu_pos hlt.le
      (by dsimp [a]; linarith [(abs_lt.mp hdist).1])
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hpow hlog (abs_nonneg _)
      (Real.rpow_nonneg hu_pos.le _)) (norm_nonneg _)).trans_eq
      (by rw [sub_eq_add_neg, Real.rpow_add hu_pos]; ring)
  · have hge : 1 ≤ ‖u‖ := by simpa [Metric.mem_ball, dist_zero_right] using hmem
    simp only [bound, Set.indicator_of_notMem hmem,
      Set.indicator_of_mem (show u ∈ (Metric.ball (0 : ℂ) 1)ᶜ from hmem), zero_add]
    have hpow : ‖u‖ ^ s.re ≤ ‖u‖ ^ b :=
      Real.rpow_le_rpow_of_exponent_le hge (by dsimp [b]; linarith [(abs_lt.mp hdist).2])
    have hlog : |Real.log ‖u‖| ≤ ‖u‖ := by
      rw [abs_of_nonneg (Real.log_nonneg hge)]; linarith [Real.log_le_sub_one_of_pos hu_pos]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hpow hlog (abs_nonneg _)
      (Real.rpow_nonneg hu_pos.le _)) (norm_nonneg _)).trans_eq
      (by rw [Real.rpow_add_one hu_pos.ne'])
private lemma integrableOn_ball_norm_rpow_mul_schwartz {β : ℝ} (hβ : -2 < β) (f : 𝓢(ℂ, ℂ)) :
    IntegrableOn (fun u : ℂ => ‖u‖ ^ β * ‖f u‖) (Metric.ball (0 : ℂ) 1) volume :=
  (integrable_norm_rpow_mul_schwartz (s := (β : ℂ)) (by simpa using hβ) f).norm.integrableOn.mono'
    ((continuous_norm.measurable.pow_const β).mul
      f.continuous.norm.measurable).aestronglyMeasurable
    (by filter_upwards [ae_restrict_of_ae ae_ne_zero_complex] with u hu
        rw [Real.norm_of_nonneg (by positivity), norm_mul,
          norm_ofReal_cpow_of_pos (norm_pos_iff.mpr hu), Complex.ofReal_re])
private lemma integrableOn_compl_ball_norm_rpow_mul_schwartz (β : ℝ) (f : 𝓢(ℂ, ℂ)) :
    IntegrableOn (fun u : ℂ => ‖u‖ ^ β * ‖f u‖) (Metric.ball (0 : ℂ) 1)ᶜ volume :=
  (integrable_norm_rpow_mul_schwartz (s := ((max 0 β : ℝ) : ℂ)) (by simp)
    f).norm.integrableOn.mono' ((continuous_norm.measurable.pow_const β).mul
      f.continuous.norm.measurable).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_ball.compl] with u hu
        have hge : 1 ≤ ‖u‖ := by simpa [Metric.mem_ball, dist_zero_right] using hu
        rw [Real.norm_of_nonneg (by positivity), norm_mul,
          norm_ofReal_cpow_of_pos (lt_of_lt_of_le zero_lt_one hge), Complex.ofReal_re]
        gcongr; exact le_max_right 0 β)
private lemma differentiableOn_raw_riesz (f : 𝓢(ℂ, ℂ)) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ u : ℂ, ((‖u‖ : ℂ) ^ s) * f u) {s : ℂ | -2 < s.re} :=
  differentiableOn_integral_cpow_mul f.continuous.measurable
    (fun _ hβ => integrableOn_ball_norm_rpow_mul_schwartz hβ f)
    (fun β => integrableOn_compl_ball_norm_rpow_mul_schwartz β f)
private lemma differentiableAt_shifted_riesz (g : 𝓢(ℂ, ℂ)) (c s₀ : ℂ) (hs : -2 < (s₀ + c).re) :
    DifferentiableAt ℂ (fun s : ℂ => ∫ u : ℂ, ((‖u‖ : ℂ) ^ (s + c)) * g u) s₀ :=
  DifferentiableAt.comp (f := fun s : ℂ => s + c)
    (g := fun z : ℂ => ∫ u : ℂ, ((‖u‖ : ℂ) ^ z) * g u) s₀ ((differentiableOn_raw_riesz g)
      |>.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs))
    (differentiableAt_id.add_const c)
private lemma hasDerivAt_sq_add_sq_cpow {y : ℝ} (hy : y ≠ 0) (z : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t ^ 2 + y ^ 2 : ℝ) : ℂ) ^ z))
      (2 * z * (x : ℂ) * (((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (z - 1))) x := by
  have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
  have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) ^ z)
      (z * (((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (z - 1))) (x ^ 2 + y ^ 2) := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id ((x ^ 2 + y ^ 2 : ℝ) : ℂ)).cpow_const
      (c := z) (Or.inl (by dsimp only [id]; rw [Complex.ofReal_re]; exact hpos))).comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  refine (h1.scomp x h2).congr_deriv ?_; rw [Complex.real_smul]; push_cast; ring
private lemma integral_mul_lineDeriv_one_eq_neg {φ φ' : ℂ → ℂ} {f : 𝓢(ℂ, ℂ)}
    (hderiv : ∀ᵐ y : ℝ ∂volume, ∀ x : ℝ, HasDerivAt (fun t : ℝ => φ ⟨t, y⟩) (φ' ⟨x, y⟩) x)
    (hφ : Integrable (fun u : ℂ => φ u * (∂_{(1 : ℂ)} f) u) volume)
    (hφ' : Integrable (fun u : ℂ => φ' u * f u) volume)
    (hbd : ∀ᵐ y : ℝ ∂volume, ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ x : ℝ, ‖φ ⟨x, y⟩‖ ≤ C * (1 + (x ^ 2 + y ^ 2)) ^ k) :
    ∫ u : ℂ, φ u * (∂_{(1 : ℂ)} f) u = -∫ u : ℂ, φ' u * f u := by
  have hmp : MeasurePreserving Complex.measurableEquivRealProd.symm
      (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]; exact Complex.volume_preserving_equiv_real_prod.symm
  have hemb := Complex.measurableEquivRealProd.symm.measurableEmbedding
  let df : 𝓢(ℂ, ℂ) := ∂_{(1 : ℂ)} f; let g₁ : ℝ × ℝ → ℂ := fun p => φ ⟨p.1, p.2⟩ * df ⟨p.1, p.2⟩
  let g₂ : ℝ × ℝ → ℂ := fun p => φ' ⟨p.1, p.2⟩ * f ⟨p.1, p.2⟩
  have hg₁ : Integrable g₁ (volume.prod volume) := (hmp.integrable_comp_emb hemb).mpr hφ
  have hg₂ : Integrable g₂ (volume.prod volume) := (hmp.integrable_comp_emb hemb).mpr hφ'
  change ∫ u : ℂ, φ u * df u = -∫ u : ℂ, φ' u * f u
  rw [← hmp.integral_comp hemb (fun u : ℂ => φ u * df u),
    ← hmp.integral_comp hemb (fun u : ℂ => φ' u * f u)]
  change ∫ p, g₁ p ∂(volume.prod volume) = -∫ p, g₂ p ∂(volume.prod volume)
  rw [MeasureTheory.integral_prod_symm g₁ hg₁, MeasureTheory.integral_prod_symm g₂ hg₂,
    ← integral_neg]; refine integral_congr_ae ?_
  filter_upwards [hderiv, hbd,
    ((MeasureTheory.integrable_prod_iff' hg₁.aestronglyMeasurable).mp hg₁).1,
    ((MeasureTheory.integrable_prod_iff' hg₂.aestronglyMeasurable).mp hg₂).1]
    with y hyd ⟨C, k, hC, hyb⟩ hy1 hy2
  let g : 𝓢(ℂ, ℂ) := SchwartzMap.smulLeftCLM ℂ (polyWeight k) f
  set M : ℝ := SchwartzMap.seminorm ℂ 1 0 g
  have hlim : ∀ l : Filter ℝ, Tendsto (fun x : ℝ => |x|) l atTop →
      Tendsto (fun x : ℝ => φ ⟨x, y⟩ * f ⟨x, y⟩) l (𝓝 0) := fun l hl => by
    refine squeeze_zero_norm' (a := fun x : ℝ => (C * M) * |x|⁻¹) ?_
      (by simpa using (tendsto_inv_atTop_zero.comp hl).const_mul (C * M))
    filter_upwards [hl.eventually_ge_atTop 1] with x hx
    have hxpos : 0 < |x| := lt_of_lt_of_le zero_lt_one hx
    have hgu : (1 + (x ^ 2 + y ^ 2)) ^ k * ‖f ⟨x, y⟩‖ = ‖g ⟨x, y⟩‖ := by
      rw [← show ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring,
        ← norm_polyWeight k, ← norm_mul, ← smul_eq_mul,
        ← SchwartzMap.smulLeftCLM_apply_apply (polyWeight_hasTemperateGrowth k) f]
    have hle1 : |x| * ‖g ⟨x, y⟩‖ ≤ M := (mul_le_mul_of_nonneg_right
      (by simpa using Complex.abs_re_le_norm ⟨x, y⟩) (norm_nonneg _)).trans
      (by simpa [M, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 1 0 g ⟨x, y⟩)
    rw [norm_mul]; calc ‖φ ⟨x, y⟩‖ * ‖f ⟨x, y⟩‖
      _ ≤ C * ((1 + (x ^ 2 + y ^ 2)) ^ k * ‖f ⟨x, y⟩‖) := by rw [← mul_assoc]; gcongr; exact hyb x
      _ = C * (|x| * ‖g ⟨x, y⟩‖) * |x|⁻¹ := by rw [hgu]; field_simp [hxpos.ne']
      _ ≤ (C * M) * |x|⁻¹ := by gcongr
  have hf_d : ∀ x : ℝ, HasDerivAt (fun t : ℝ => f ⟨t, y⟩) (df ⟨x, y⟩) x := fun x => by
    have hcomp := f.differentiableAt.hasFDerivAt.comp_hasDerivAt x (show HasDerivAt
      (fun t : ℝ => (⟨t, y⟩ : ℂ)) (1 : ℂ) x by
        rw [show (fun t : ℝ => (⟨t, y⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I by
          ext t; apply Complex.ext <;> simp]
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I))
    rw [← SchwartzMap.lineDerivOp_apply_eq_fderiv] at hcomp; exact hcomp
  have hibp := MeasureTheory.integral_of_hasDerivAt_of_tendsto (fun x => (hyd x).fun_mul (hf_d x))
    (hy2.add hy1) (hlim atBot (by simp [tendsto_abs_atBot_atTop]))
    (hlim atTop tendsto_abs_atTop_atTop)
  rw [integral_add hy2 hy1, sub_self] at hibp; linear_combination hibp
private lemma integrable_coord_pow_norm_cpow_mul {s : ℂ} (hs : 4 < s.re) (f : 𝓢(ℂ, ℂ))
    (c : ℂ → ℝ) (hcm : Measurable c) (hc : ∀ u, |c u| ≤ ‖u‖) (n : ℕ) (hn : n ≤ 2) :
    Integrable (fun u : ℂ => ((c u : ℂ) ^ n) * ((‖u‖ : ℂ) ^ (s - 2 * (n : ℂ))) * f u) volume := by
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  refine (integrable_norm_rpow_mul_schwartz (s := s - (n : ℂ)) (by simp; linarith) f).norm.mono'
    ((((Complex.continuous_ofReal.measurable.comp hcm).pow_const n).mul
      (measurable_norm_cpow _)).mul f.continuous.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero_complex] with u hu
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    norm_ofReal_cpow_of_pos hupos, norm_mul, norm_ofReal_cpow_of_pos hupos,
    show (s - 2 * (n : ℂ)).re = s.re - 2 * (n : ℝ) by simp,
    show (s - (n : ℂ)).re = s.re - (n : ℝ) by simp]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hc u) n) (Real.rpow_nonneg hupos.le _))
    (norm_nonneg _)).trans_eq
    (by rw [← Real.rpow_natCast ‖u‖ n, ← Real.rpow_add hupos]; congr 2; ring)
private lemma integrable_laplacian_term {s : ℂ} (hs : 4 < s.re) (f : 𝓢(ℂ, ℂ))
    (c : ℂ → ℝ) (hcm : Measurable c) (hc : ∀ u, |c u| ≤ ‖u‖) :
    Integrable (fun u : ℂ => (s * ((‖u‖ : ℂ) ^ (s - 2)) +
      s * (s - 2) * (c u : ℂ) ^ 2 * ((‖u‖ : ℂ) ^ (s - 4))) * f u) volume :=
  (((integrable_norm_rpow_mul_schwartz (s := s - 2) (by simp; linarith) f).const_mul s).add
    ((integrable_coord_pow_norm_cpow_mul hs f c hcm hc 2 le_rfl).const_mul (s * (s - 2)))).congr
    (Filter.Eventually.of_forall fun u => by
      simp only [Pi.add_apply, Nat.cast_ofNat, show (2 : ℂ) * 2 = 4 by norm_num]; ring)
private lemma norm_cpow_le_one_add_sq {y : ℝ} (hy : y ≠ 0) {w : ℂ} {k : ℕ}
    (hw0 : 0 ≤ w.re) (hwk : w.re ≤ k) (x : ℝ) :
    ‖((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ w‖ ≤ (1 + (x ^ 2 + y ^ 2)) ^ k := by
  have hrpos : 0 < x ^ 2 + y ^ 2 := by positivity
  rw [norm_ofReal_cpow_of_pos hrpos]
  exact ((Real.rpow_le_rpow hrpos.le (by linarith) hw0).trans
    (Real.rpow_le_rpow_of_exponent_le (by nlinarith) hwk)).trans_eq (Real.rpow_natCast _ _)
private lemma integral_norm_rpow_mul_lineDeriv_sq_one {s : ℂ} (hs : 4 < s.re) (f : 𝓢(ℂ, ℂ)) :
    ∫ u : ℂ, ((‖u‖ : ℂ) ^ s) * (∂_{(1 : ℂ)} (∂_{(1 : ℂ)} f)) u =
      ∫ u : ℂ, (s * ((‖u‖ : ℂ) ^ (s - 2)) +
        s * (s - 2) * (u.re : ℂ) ^ 2 * ((‖u‖ : ℂ) ^ (s - 4))) * f u := by
  have hnorm_eq : ∀ {y : ℝ}, y ≠ 0 → ∀ (x : ℝ) (z : ℂ),
      ((‖(⟨x, y⟩ : ℂ)‖ : ℂ) ^ z) = ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (z / 2) := fun {y} hy x z => by
    rw [← show ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring,
      ofReal_sq_cpow_half (norm_pos_iff.mpr fun h => hy (by simpa using congrArg Complex.im h))]
  let k : ℕ := Nat.ceil s.re; have hk : s.re ≤ k := Nat.le_ceil s.re
  have hae_y : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  have hint_m : Integrable (fun u : ℂ =>
      (s * (u.re : ℂ) * ((‖u‖ : ℂ) ^ (s - 2))) * (∂_{(1 : ℂ)} f) u) volume :=
    ((integrable_coord_pow_norm_cpow_mul hs (∂_{(1 : ℂ)} f) Complex.re
      Complex.continuous_re.measurable Complex.abs_re_le_norm 1 (by norm_num)).const_mul s).congr
      (Filter.Eventually.of_forall fun u => by simp; ring)
  rw [integral_mul_lineDeriv_one_eq_neg (f := ∂_{(1 : ℂ)} f)
      (by filter_upwards [hae_y] with y hy x
          rw [show (fun t : ℝ => ((‖(⟨t, y⟩ : ℂ)‖ : ℂ) ^ s)) = fun t : ℝ =>
                ((t ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (s / 2) from funext fun t => hnorm_eq hy t s]
          refine (hasDerivAt_sq_add_sq_cpow hy (s / 2) x).congr_deriv ?_
          rw [hnorm_eq hy x (s - 2), show (s - 2) / 2 = s / 2 - 1 by ring]; ring)
      (integrable_norm_rpow_mul_schwartz (by linarith) _) hint_m
      (by filter_upwards [hae_y] with y hy
          exact ⟨1, k, zero_le_one, fun x => by
            rw [one_mul, hnorm_eq hy x s]
            exact norm_cpow_le_one_add_sq hy (by simp; linarith) (by simp; linarith) x⟩),
    integral_mul_lineDeriv_one_eq_neg (f := f)
      (by filter_upwards [hae_y] with y hy x
          rw [show (fun t : ℝ => s * (t : ℂ) * ((‖(⟨t, y⟩ : ℂ)‖ : ℂ) ^ (s - 2))) =
              fun t : ℝ => (s * (t : ℂ)) * (((t ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (s / 2 - 1)) from
              funext fun t => by rw [hnorm_eq hy t (s - 2), show (s - 2) / 2 = s / 2 - 1 by ring]]
          refine ((by simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul s :
              HasDerivAt (fun t : ℝ => s * (t : ℂ)) s x).fun_mul
            (hasDerivAt_sq_add_sq_cpow hy (s / 2 - 1) x)).congr_deriv ?_
          rw [hnorm_eq hy x (s - 2), hnorm_eq hy x (s - 4), show (s - 2) / 2 = s / 2 - 1 by ring,
            show (s - 4) / 2 = s / 2 - 2 by ring, show s / 2 - 1 - 1 = s / 2 - 2 by ring]; ring)
      hint_m (integrable_laplacian_term hs f Complex.re Complex.continuous_re.measurable
        Complex.abs_re_le_norm)
      (by filter_upwards [hae_y] with y hy
          refine ⟨‖s‖, k + 1, norm_nonneg s, fun x => ?_⟩
          rw [hnorm_eq hy x (s - 2), norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            pow_succ' _ k, ← mul_assoc]
          have hx : |x| ≤ 1 + (x ^ 2 + y ^ 2) := by
            nlinarith [sq_abs x, sq_nonneg (|x| - 1), sq_nonneg y]
          have hc := norm_cpow_le_one_add_sq hy (w := (s - 2) / 2) (k := k)
            (by simp; linarith) (by simp; linarith) x
          gcongr), neg_neg]
private lemma lineDerivOp_one_comp_swapReIm (f : 𝓢(ℂ, ℂ)) :
    ∂_{(1 : ℂ)} (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        swapReIm.toContinuousLinearEquiv f) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ swapReIm.toContinuousLinearEquiv
        (∂_{Complex.I} f) := by
  ext u; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (f ∘ swapReIm.toContinuousLinearEquiv) u 1 = (∂_{Complex.I} f) (swapReIm u)
  rw [(f.differentiableAt.hasFDerivAt.comp u swapReIm.toContinuousLinearEquiv.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  congr 1; apply Complex.ext <;> simp

/-- Fundamental 2D radial integration-by-parts identity for the planar Laplacian:
for `Re s > 0` and `f : 𝓢(ℂ, ℂ)`, `∫ |u|^s Δ f(u) = s² ∫ |u|^{s - 2} f(u)`. -/
theorem integral_norm_rpow_mul_planarLaplacian {s : ℂ} (hs : 0 < s.re) (f : 𝓢(ℂ, ℂ)) :
    ∫ u : ℂ, ((‖u‖ : ℂ) ^ s) * planarLaplacian f u =
      s ^ 2 * ∫ u : ℂ, ((‖u‖ : ℂ) ^ (s - 2)) * f u := by
  have hgt4 : ∀ {z : ℂ}, 4 < z.re →
      ∫ u : ℂ, ((‖u‖ : ℂ) ^ z) * planarLaplacian f u =
        z ^ 2 * ∫ u : ℂ, ((‖u‖ : ℂ) ^ (z - 2)) * f u := fun {z} hz => by
    let e : ℂ ≃ᵐ ℂ := swapReIm.toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving e volume volume := swapReIm.measurePreserving
    let fII : 𝓢(ℂ, ℂ) := ∂_{Complex.I} (∂_{Complex.I} f)
    have h2' := integral_norm_rpow_mul_lineDeriv_sq_one hz
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ swapReIm.toContinuousLinearEquiv f)
    rw [lineDerivOp_one_comp_swapReIm, lineDerivOp_one_comp_swapReIm] at h2'
    have h2 : ∫ u : ℂ, ((‖u‖ : ℂ) ^ z) * fII u =
        ∫ u : ℂ, (z * ((‖u‖ : ℂ) ^ (z - 2)) +
          z * (z - 2) * (u.im : ℂ) ^ 2 * ((‖u‖ : ℂ) ^ (z - 4))) * f u := by
      rw [← hmp.integral_comp e.measurableEmbedding (fun u : ℂ => ((‖u‖ : ℂ) ^ z) * fII u),
        ← hmp.integral_comp e.measurableEmbedding (fun u : ℂ => (z * ((‖u‖ : ℂ) ^ (z - 2)) +
            z * (z - 2) * (u.im : ℂ) ^ 2 * ((‖u‖ : ℂ) ^ (z - 4))) * f u)]
      simpa only [e, fII, Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, swapReIm.norm_map, swapReIm_im] using h2'
    rw [show ∫ u : ℂ, ((‖u‖ : ℂ) ^ z) * planarLaplacian f u =
          (∫ u : ℂ, ((‖u‖ : ℂ) ^ z) * (∂_{(1 : ℂ)} (∂_{(1 : ℂ)} f)) u) +
          ∫ u : ℂ, ((‖u‖ : ℂ) ^ z) * fII u by
        rw [← integral_add (integrable_norm_rpow_mul_schwartz (by linarith) _)
          (integrable_norm_rpow_mul_schwartz (by linarith) _)]
        congr 1; ext u; simp only [planarLaplacian, fII, add_apply]; ring,
      integral_norm_rpow_mul_lineDeriv_sq_one hz f, h2, ← integral_add
        (integrable_laplacian_term hz f Complex.re Complex.continuous_re.measurable
          Complex.abs_re_le_norm)
        (integrable_laplacian_term hz f Complex.im Complex.continuous_im.measurable
          Complex.abs_im_le_norm), ← integral_const_mul]
    refine integral_congr_ae ?_; filter_upwards [ae_ne_zero_complex] with u hu
    have hsq : ((u.re : ℂ) ^ 2 + (u.im : ℂ) ^ 2) * ((‖u‖ : ℂ) ^ (z - 4)) =
        (‖u‖ : ℂ) ^ (z - 2) := by
      rw [show (u.re : ℂ) ^ 2 + (u.im : ℂ) ^ 2 = ((‖u‖ : ℂ) ^ (2 : ℂ)) by
          rw [Complex.cpow_two, ← Complex.ofReal_pow ‖u‖ 2, Complex.sq_norm, Complex.normSq_apply]
          push_cast; ring,
        ← Complex.cpow_add _ _ (by exact_mod_cast (norm_pos_iff.mpr hu).ne')]; congr 1; ring
    linear_combination z * (z - 2) * f u * hsq
  have hΩ : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (((differentiableOn_raw_riesz (planarLaplacian f)).mono fun z hz => by
      change 0 < z.re at hz; change -2 < z.re; linarith).analyticOnNhd hΩ)
    |>.eqOn_of_preconnected_of_eventuallyEq
      (DifferentiableOn.analyticOnNhd (f := fun z : ℂ => z ^ 2 *
          ∫ u : ℂ, ((‖u‖ : ℂ) ^ (z - 2)) * f u) (fun z hz => by
        change 0 < z.re at hz
        simpa [sub_eq_add_neg] using ((differentiableAt_id.pow 2).fun_mul
          (differentiableAt_shifted_riesz f (-2) z (by simp; linarith))).differentiableWithinAt)
        hΩ)
      (convex_halfSpace_re_gt 0).isPreconnected (by simp : (5 : ℂ) ∈ {z : ℂ | 0 < z.re})
      (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (4 : ℝ) < (5 : ℂ).re)) fun z hz => hgt4 hz) hs

/-- Wirtinger-Laplacian form of the radial integration-by-parts identity:
`∫ |u|^s (∂_u ∂_{\bar u} f)(u) = (s² / 4) ∫ |u|^{s - 2} f(u)` for `Re s > 0`. -/
theorem integral_norm_rpow_mul_wirtingerLaplacian {s : ℂ} (hs : 0 < s.re) (f : 𝓢(ℂ, ℂ)) :
    ∫ u : ℂ, ((‖u‖ : ℂ) ^ s) * wirtingerLaplacian f u =
      (s ^ 2 / 4) * ∫ u : ℂ, ((‖u‖ : ℂ) ^ (s - 2)) * f u := by
  rw [show (fun u : ℂ => ((‖u‖ : ℂ) ^ s) * wirtingerLaplacian f u) =
      fun u => (4 : ℂ)⁻¹ * (((‖u‖ : ℂ) ^ s) * planarLaplacian f u) by
        ext u; rw [wirtingerLaplacian_apply]; ring,
    integral_const_mul, integral_norm_rpow_mul_planarLaplacian hs f]; ring

/-! ### Part 2: Lemma B.4 (`LemAbsUSIsMeromorphicDistribution`) and Analytic Continuation -/

/-- Analytic-continuation shift factor for the standard planar Laplacian `Δ = ∂₁² + ∂_I²`:
`rieszShiftCoeff s m = (∏_{j=0}^{m-1} (s + 2(j+1))²)⁻¹`. -/
noncomputable def rieszShiftCoeff (s : ℂ) (m : ℕ) : ℂ :=
  (∏ j ∈ Finset.range m, (s + 2 * ((j : ℂ) + 1)) ^ 2)⁻¹
theorem rieszShiftCoeff_def :
    rieszShiftCoeff = fun s m => (∏ j ∈ Finset.range m, (s + 2 * ((j : ℂ) + 1)) ^ 2)⁻¹ := by rfl
@[simp] theorem rieszShiftCoeff_zero (s : ℂ) :
    rieszShiftCoeff s 0 = 1 := by simp [rieszShiftCoeff]
theorem rieszShiftCoeff_succ (s : ℂ) (m : ℕ) :
    rieszShiftCoeff s (m + 1) = ((s + 2) ^ 2)⁻¹ * rieszShiftCoeff (s + 2) m := by
  rw [rieszShiftCoeff, rieszShiftCoeff, Finset.prod_range_succ', mul_inv, mul_comm]
  simp only [Nat.cast_zero, zero_add, mul_one]
  congr 2; refine Finset.prod_congr rfl fun j _ => ?_; push_cast; ring
theorem rieszShiftCoeff_add (s : ℂ) (m k : ℕ) :
    rieszShiftCoeff s (m + k) = rieszShiftCoeff s m * rieszShiftCoeff (s + 2 * (m : ℂ)) k := by
  rw [rieszShiftCoeff, rieszShiftCoeff, rieszShiftCoeff, Finset.prod_range_add, mul_inv]
  congr 2; refine Finset.prod_congr rfl fun j _ => ?_; push_cast; ring
/-- Analytic-continuation shift factor for the Wirtinger Laplacian `∂_u ∂_{\bar u} = (1 / 4) Δ`:
`rieszWirtingerShiftCoeff s m = 4^m / ∏_{j=0}^{m-1} (s + 2(j+1))²`. -/
noncomputable def rieszWirtingerShiftCoeff (s : ℂ) (m : ℕ) : ℂ :=
  (4 : ℂ) ^ m * rieszShiftCoeff s m
theorem rieszWirtingerShiftCoeff_def :
    rieszWirtingerShiftCoeff = fun s m => (4 : ℂ) ^ m * rieszShiftCoeff s m := by rfl
theorem inv_four_pow_mul_rieszWirtingerShiftCoeff (s : ℂ) (m : ℕ) :
    ((4 : ℂ)⁻¹) ^ m * rieszWirtingerShiftCoeff s m = rieszShiftCoeff s m := by
  rw [rieszWirtingerShiftCoeff, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num),
    one_pow, one_mul]

/-- The shifted continuation coefficient `c(s, m) = 4^m / (s² (s+2)² ⋯ (s+2m-2)²)` from the
regularized continuation in Appendix B, equal to `rieszWirtingerShiftCoeff (s - 2) m`. -/
noncomputable def rieszShiftCoeffL910 (s : ℂ) (m : ℕ) : ℂ :=
  (4 : ℂ) ^ m / ∏ j ∈ Finset.range m, (s + 2 * (j : ℂ)) ^ 2
theorem rieszShiftCoeffL910_def : rieszShiftCoeffL910 =
    fun s m => (4 : ℂ) ^ m / ∏ j ∈ Finset.range m, (s + 2 * (j : ℂ)) ^ 2 := by rfl
theorem rieszWirtingerShiftCoeff_eq_shift_L910 (s : ℂ) (m : ℕ) :
    rieszWirtingerShiftCoeff s m = rieszShiftCoeffL910 (s + 2) m := by
  rw [rieszWirtingerShiftCoeff, rieszShiftCoeff, rieszShiftCoeffL910, div_eq_mul_inv]
  congr 2; refine Finset.prod_congr rfl fun j _ => ?_; ring

private noncomputable def rieszRawDist (s : ℂ) (hs : -2 < s.re) : 𝓢'(ℂ, ℂ) :=
  let k : ℕ := Nat.ceil (max 0 (s.re + 3))
  TemperedDistribution.smulLeftCLM ℂ (polyWeight k) (integrableToDist
    (fun u => ((‖u‖ : ℂ) ^ s) / polyWeight k u) (integrable_and_polar_norm_rpow_div_poly hs).1)
private lemma rieszRawDist_apply {s : ℂ} (hs : -2 < s.re) (f : 𝓢(ℂ, ℂ)) :
    rieszRawDist s hs f = ∫ u : ℂ, ((‖u‖ : ℂ) ^ s) * f u := by
  let k : ℕ := Nat.ceil (max 0 (s.re + 3))
  simp only [rieszRawDist, TemperedDistribution.smulLeftCLM_apply_apply]
  rw [(isRepresentedBy_integrableToDist _ _).apply_eq _]; congr 1; ext u
  rw [SchwartzMap.smulLeftCLM_apply_apply (polyWeight_hasTemperateGrowth k), smul_eq_mul,
    ← mul_assoc, div_mul_cancel₀ _ (polyWeight_ne_zero k u)]
private lemma laplacianCLM_dist_iterate_apply (m : ℕ) (T : 𝓢'(ℂ, ℂ)) (f : 𝓢(ℂ, ℂ)) :
    ((LineDeriv.laplacianCLM ℂ ℂ 𝓢'(ℂ, ℂ))^[m] T) f = T (planarLaplacian^[m] f) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      TemperedDistribution.laplacianCLM_apply, TemperedDistribution.laplacian_apply_apply,
      ← planarLaplacian_eq_laplacian, ih]
private lemma integral_norm_rpow_mul_planarLaplacian_iterate {s : ℂ} (hs : -2 < s.re)
    (k : ℕ) (f : 𝓢(ℂ, ℂ)) :
    ∫ u : ℂ, ((‖u‖ : ℂ) ^ (s + 2 * (k : ℂ))) * (planarLaplacian^[k] f) u =
      (∏ j ∈ Finset.range k, (s + 2 * ((j : ℂ) + 1)) ^ 2) * ∫ u : ℂ, ((‖u‖ : ℂ) ^ s) * f u := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Finset.prod_range_succ,
      show s + 2 * ((k + 1 : ℕ) : ℂ) = s + 2 * ((k : ℂ) + 1) by push_cast; ring,
      integral_norm_rpow_mul_planarLaplacian (by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; simp; linarith) (planarLaplacian^[k] f),
      show s + 2 * ((k : ℂ) + 1) - 2 = s + 2 * (k : ℂ) by ring, ih f]; ring
private noncomputable def rieszShiftCount (s : ℂ) : ℕ := Nat.ceil (max 0 ((-s.re) / 2))
private lemma rieszShiftCount_spec (s : ℂ) : -2 < (s + 2 * (rieszShiftCount s : ℂ)).re := by
  have hm : -s.re / 2 ≤ (rieszShiftCount s : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
  simp; linarith

/-- The meromorphically continued Riesz tempered distribution `|u|^s ∈ 𝓢'(ℂ, ℂ)` on `ℂ`,
defined for all `s : ℂ` via iterated Laplacian integration by parts (and equal to `0` at the
poles `s = -2(k+1)`, `k : ℕ`, by totalized division). -/
noncomputable def rieszDistC (s : ℂ) : 𝓢'(ℂ, ℂ) :=
  rieszShiftCoeff s (rieszShiftCount s) •
    ((LineDeriv.laplacianCLM ℂ ℂ 𝓢'(ℂ, ℂ))^[rieszShiftCount s]
      (rieszRawDist (s + 2 * (rieszShiftCount s : ℂ)) (rieszShiftCount_spec s)))

/-- Independence of the continuation order `m`: for ANY `m : ℕ` with `-2 < s.re + 2 * m`,
`rieszDistC s f = rieszShiftCoeff s m * ∫ u, |u|^{s + 2m} (Δ^m f)(u)`. -/
theorem rieszDistC_eq_shift_integral (s : ℂ) {m : ℕ} (hm : -2 < s.re + 2 * (m : ℝ))
    (f : 𝓢(ℂ, ℂ)) :
    rieszDistC s f = rieszShiftCoeff s m *
        ∫ u : ℂ, ((‖u‖ : ℂ) ^ (s + 2 * (m : ℂ))) * (planarLaplacian^[m] f) u := by
  rw [rieszDistC, smul_apply, smul_eq_mul, laplacianCLM_dist_iterate_apply, rieszRawDist_apply]
  have hlift : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → -2 < s.re + 2 * (m₁ : ℝ) →
      rieszShiftCoeff s m₁ *
          ∫ u : ℂ, ((‖u‖ : ℂ) ^ (s + 2 * (m₁ : ℂ))) * (planarLaplacian^[m₁] f) u =
        rieszShiftCoeff s m₂ *
          ∫ u : ℂ, ((‖u‖ : ℂ) ^ (s + 2 * (m₂ : ℂ))) * (planarLaplacian^[m₂] f) u := by
    intro m₁ m₂ hle hm₁; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [show s + 2 * ((m₁ + k : ℕ) : ℂ) = s + 2 * (m₁ : ℂ) + 2 * (k : ℂ) by push_cast; ring,
      show planarLaplacian^[m₁ + k] f = planarLaplacian^[k] (planarLaplacian^[m₁] f) by
        rw [add_comm, Function.iterate_add_apply],
      integral_norm_rpow_mul_planarLaplacian_iterate (by simpa using hm₁) k _,
      rieszShiftCoeff_add, mul_assoc, ← mul_assoc (rieszShiftCoeff (s + 2 * (m₁ : ℂ)) k),
      show rieszShiftCoeff (s + 2 * (m₁ : ℂ)) k *
            ∏ j ∈ Finset.range k, (s + 2 * (m₁ : ℂ) + 2 * ((j : ℂ) + 1)) ^ 2 = 1 by
        rw [rieszShiftCoeff, inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j _ =>
          pow_ne_zero 2 fun hz => by
            have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
            have hre := congrArg Complex.re hz; simp at hre; linarith)], one_mul]
  exact (hlift (le_max_left (rieszShiftCount s) m) (by simpa using rieszShiftCount_spec s)).trans
    (hlift (le_max_right (rieszShiftCount s) m) hm).symm
/-- In the convergent half-plane `Re s > -2`, `rieszDistC s` is given by integration against
`|u|^s`. -/
theorem rieszDistC_eq_integral {s : ℂ} (hs : -2 < s.re) (f : 𝓢(ℂ, ℂ)) :
    rieszDistC s f = ∫ u : ℂ, ((‖u‖ : ℂ) ^ s) * f u := by
  simpa using rieszDistC_eq_shift_integral s (m := 0) (by simpa using hs) f
/-- For `Re s > -2`, `rieszDistC s` is represented by `u ↦ |u|^s`. -/
theorem isRepresentedBy_rieszDistC {s : ℂ} (hs : -2 < s.re) :
    IsRepresentedBy (rieszDistC s) (fun u : ℂ => (‖u‖ : ℂ) ^ s) :=
  (isRepresentedBy_iff _ _).mpr ⟨locallyIntegrable_norm_rpow hs, fun f =>
    ⟨integrable_norm_rpow_mul_schwartz hs f, rieszDistC_eq_integral hs f⟩⟩
/-- Functional equation for `rieszDistC`: `(|u|^s, f) = (s + 2)⁻² (|u|^{s+2}, Δ f)`. -/
theorem rieszDistC_step (s : ℂ) (f : 𝓢(ℂ, ℂ)) :
    rieszDistC s f = ((s + 2) ^ 2)⁻¹ * rieszDistC (s + 2) (planarLaplacian f) := by
  let m : ℕ := rieszShiftCount (s + 2)
  have hm : -2 < (s + 2).re + 2 * (m : ℝ) := by simpa using rieszShiftCount_spec (s + 2)
  rw [rieszDistC_eq_shift_integral s (m := m + 1) (by simp at hm ⊢; linarith) f,
    rieszDistC_eq_shift_integral (s + 2) hm (planarLaplacian f), rieszShiftCoeff_succ, mul_assoc]
  congr 2; rw [show s + 2 * ((m + 1 : ℕ) : ℂ) = s + 2 + 2 * (m : ℂ) by push_cast; ring,
    Function.iterate_succ_apply]
/-- Shifted functional equation from Appendix B: `(|u|^{s - 2}, f) = s⁻² (|u|^s, Δ f)`. -/
theorem rieszDistC_sub_two (s : ℂ) (f : 𝓢(ℂ, ℂ)) :
    rieszDistC (s - 2) f = (s ^ 2)⁻¹ * rieszDistC s (planarLaplacian f) := by
  simpa using rieszDistC_step (s - 2) f
/-- Wirtinger-Laplacian continuation formula:
`(|u|^s, f) = c_W(s, m) ∫ |u|^{s + 2m} (∂_u ∂_{\bar u})^m f(u)`. -/
theorem rieszDistC_eq_wirtinger_shift_integral (s : ℂ) {m : ℕ} (hm : -2 < s.re + 2 * (m : ℝ))
    (f : 𝓢(ℂ, ℂ)) :
    rieszDistC s f = rieszWirtingerShiftCoeff s m *
        ∫ u : ℂ, ((‖u‖ : ℂ) ^ (s + 2 * (m : ℂ))) * (wirtingerLaplacian^[m] f) u := by
  rw [rieszDistC_eq_shift_integral s hm f, wirtingerLaplacian_iterate,
    show (fun u : ℂ => ((‖u‖ : ℂ) ^ (s + 2 * (m : ℂ))) *
        ((((4 : ℂ)⁻¹) ^ m) • (planarLaplacian^[m] f)) u) = fun u => (((4 : ℂ)⁻¹) ^ m) *
          (((‖u‖ : ℂ) ^ (s + 2 * (m : ℂ))) * (planarLaplacian^[m] f) u) by
      ext u; simp only [smul_apply, smul_eq_mul]; ring,
    integral_const_mul, ← mul_assoc, mul_comm (rieszWirtingerShiftCoeff s m),
    inv_four_pow_mul_rieszWirtingerShiftCoeff]
/-- Lemma B.4 (`LemAbsUSIsMeromorphicDistribution`, holomorphic locus): for every `f : 𝓢(ℂ, ℂ)`,
`s ↦ (|u|^s, f)` is holomorphic on `ℂ \ {-2(k+1) | k : ℕ}`. -/
theorem differentiableOn_rieszDistC_apply (f : 𝓢(ℂ, ℂ)) :
    DifferentiableOn ℂ (fun s : ℂ => rieszDistC s f)
      {s : ℂ | ∀ k : ℕ, s ≠ -2 * ((k : ℂ) + 1)} := by
  intro s₀ hs₀; let m : ℕ := rieszShiftCount s₀
  have hm : -2 < s₀.re + 2 * (m : ℝ) := by simpa using rieszShiftCount_spec s₀
  have h1 : DifferentiableAt ℂ (fun s : ℂ => rieszShiftCoeff s m) s₀ := by
    rw [rieszShiftCoeff_def]
    exact (by fun_prop : DifferentiableAt ℂ
        (fun s : ℂ => ∏ j ∈ Finset.range m, (s + 2 * ((j : ℂ) + 1)) ^ 2) s₀).inv
      (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero 2 fun hz =>
        hs₀ j (by linear_combination hz))
  exact ((h1.mul (differentiableAt_shifted_riesz (planarLaplacian^[m] f) (2 * (m : ℂ)) s₀
      (by simpa using hm))).congr_of_eventuallyEq (Filter.eventually_of_mem
    ((isOpen_lt continuous_const (Complex.continuous_re.add continuous_const)).mem_nhds hm)
    fun s hs => rieszDistC_eq_shift_integral s hs f)).differentiableWithinAt
/-- Corollary of Lemma B.4: `s ↦ (|u|^s, f)` is holomorphic on `ℂ \ 2ℤ`. -/
theorem differentiableOn_rieszDistC_apply_compl_evenInt (f : 𝓢(ℂ, ℂ)) :
    DifferentiableOn ℂ (fun s : ℂ => rieszDistC s f) {s : ℂ | ∀ k : ℤ, s ≠ 2 * (k : ℂ)} :=
  (differentiableOn_rieszDistC_apply f).mono fun s hs k heq =>
    hs (-(k + 1 : ℤ)) (by push_cast; linear_combination heq)
/-- Lemma B.4 (`LemAbsUSIsMeromorphicDistribution`, meromorphy on `ℂ`): for every `f : 𝓢(ℂ, ℂ)`,
`s ↦ (|u|^s, f)` is meromorphic on all of `ℂ`. -/
theorem meromorphicOn_rieszDistC_apply (f : 𝓢(ℂ, ℂ)) :
    MeromorphicOn (fun s : ℂ => rieszDistC s f) Set.univ := by
  intro s₀ _; let m : ℕ := rieszShiftCount s₀
  have hm : -2 < s₀.re + 2 * (m : ℝ) := by simpa using rieszShiftCount_spec s₀
  have hU : IsOpen {s : ℂ | -2 < s.re + 2 * (m : ℝ)} :=
    isOpen_lt continuous_const (Complex.continuous_re.add continuous_const)
  have h1 : MeromorphicAt (fun s : ℂ => rieszShiftCoeff s m) s₀ := by
    rw [rieszShiftCoeff_def]
    exact ((by fun_prop : Differentiable ℂ
      (fun s : ℂ => ∏ j ∈ Finset.range m, (s + 2 * ((j : ℂ) + 1)) ^ 2)).analyticAt
      s₀).meromorphicAt.inv
  refine (h1.mul (DifferentiableOn.analyticOnNhd
      (f := fun s : ℂ => ∫ u : ℂ, ((‖u‖ : ℂ) ^ (s + 2 * (m : ℂ))) * (planarLaplacian^[m] f) u)
      (fun s hs => (differentiableAt_shifted_riesz (planarLaplacian^[m] f) (2 * (m : ℂ)) s
        (by simpa using hs)).differentiableWithinAt) hU s₀ hm).meromorphicAt).congr ?_
  filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hm)] with s hs
  exact (rieszDistC_eq_shift_integral s hs f).symm

private lemma isPreconnected_compl_range {ι : Type*} [Countable ι] (f : ι → ℂ) :
    IsPreconnected {s : ℂ | ∀ k : ι, s ≠ f k} := by
  rw [show {s : ℂ | ∀ k : ι, s ≠ f k} = (Set.range f)ᶜ by ext s; simp [eq_comm]]
  exact ((Set.countable_range f).isConnected_compl_of_one_lt_rank (by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num)).isPreconnected
private lemma isOpen_compl_evenInt : IsOpen {s : ℂ | ∀ k : ℤ, s ≠ 2 * (k : ℂ)} := by
  rw [show {s : ℂ | ∀ k : ℤ, s ≠ 2 * (k : ℂ)} =
      (fun s : ℂ => Complex.sin ((Real.pi : ℂ) * s / 2)) ⁻¹' {(0 : ℂ)}ᶜ by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_singleton_iff, Complex.sin_eq_zero_iff, not_exists]
    exact ⟨fun h k hk => h k (mul_left_cancel₀ (a := (Real.pi : ℂ))
      (by exact_mod_cast Real.pi_ne_zero) (by linear_combination 2 * hk)),
      fun h k hk => h k (by rw [hk]; ring)⟩]
  exact isClosed_singleton.isOpen_compl.preimage
    (Complex.continuous_sin.comp ((continuous_const.mul continuous_id).div_const 2))
private lemma isOpen_compl_evenNegInt : IsOpen {s : ℂ | ∀ k : ℕ, s ≠ -2 * ((k : ℂ) + 1)} := by
  rw [show {s : ℂ | ∀ k : ℕ, s ≠ -2 * ((k : ℂ) + 1)} =
      {s : ℂ | ∀ k : ℤ, s ≠ 2 * (k : ℂ)} ∪ {s : ℂ | -1 < s.re} by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_union]
    refine ⟨fun hs => (lt_or_ge (-1) s.re).elim Or.inr fun hre => Or.inl fun k hzk => ?_, ?_⟩
    · have hk : k < 0 := by
        by_contra hk0; push Not at hk0; have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
        have := congrArg Complex.re hzk; simp at this; linarith
      refine hs (-k - 1).toNat ?_
      rw [show (((-k - 1).toNat : ℕ) : ℂ) = (-k - 1 : ℤ) by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -k - 1), hzk]; push_cast; ring
    · rintro (h | h) k hk
      · exact h (-(k + 1 : ℤ)) (by push_cast; linear_combination hk)
      · have hk' : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hre := congrArg Complex.re hk; simp at hre; linarith]
  exact isOpen_compl_evenInt.union (isOpen_lt continuous_const Complex.continuous_re)

/-- When `0 ∉ tsupport f`, `|u|^s f(u)` is integrable for every `s : ℂ` and
`rieszDistC s f = ∫ u, |u|^s f(u)` on the full holomorphic locus `ℂ \ {-2(k+1) | k : ℕ}`. -/
theorem rieszDistC_eq_integral_of_notMem_tsupport
    {s : ℂ} (hs : ∀ k : ℕ, s ≠ -2 * ((k : ℂ) + 1)) {f : 𝓢(ℂ, ℂ)}
    (hf : (0 : ℂ) ∉ tsupport (f : ℂ → ℂ)) :
    Integrable (fun u : ℂ => ((‖u‖ : ℂ) ^ s) * f u) volume ∧
      rieszDistC s f = ∫ u : ℂ, ((‖u‖ : ℂ) ^ s) * f u := by
  rcases Metric.isOpen_iff.mp (isClosed_tsupport (f : ℂ → ℂ)).isOpen_compl 0 hf
    with ⟨δ, hδ, hball⟩
  have hnear : ∀ β : ℝ,
      IntegrableOn (fun u : ℂ => ‖u‖ ^ β * ‖f u‖) (Metric.ball (0 : ℂ) 1) volume := fun β => by
    refine (integrableOn_const (C := max (δ ^ β) 1 * SchwartzMap.seminorm ℂ 0 0 f)
        measure_ball_lt_top.ne).mono' ((continuous_norm.measurable.pow_const β).mul
        f.continuous.norm.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hlt : ‖u‖ < δ
    · rw [image_eq_zero_of_notMem_tsupport (hball (by simpa [Metric.mem_ball, dist_zero_right])),
        norm_zero, mul_zero]; positivity
    · exact mul_le_mul ((le_or_gt 0 β).elim
        (fun hβ0 => (Real.rpow_le_one (norm_nonneg u)
          (by simpa [Metric.mem_ball, dist_zero_right] using hu : ‖u‖ < 1).le hβ0).trans
          (le_max_right _ _))
        (fun hβ0 => (Real.rpow_le_rpow_of_nonpos hδ (le_of_not_gt hlt) hβ0.le).trans
          (le_max_left _ _)))
        (SchwartzMap.norm_le_seminorm ℂ f u) (norm_nonneg _) (by positivity)
  refine ⟨integrable_of_ball_compl_cpow f.continuous.measurable (hnear s.re)
      (integrableOn_compl_ball_norm_rpow_mul_schwartz s.re f), ?_⟩
  have hint_diff : Differentiable ℂ (fun z : ℂ => ∫ u : ℂ, ((‖u‖ : ℂ) ^ z) * f u) := fun z =>
    (differentiableOn_integral_cpow_mul (α := z.re - 1) f.continuous.measurable
      (fun β _ => hnear β)
      (fun β => integrableOn_compl_ball_norm_rpow_mul_schwartz β f)).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
  exact ((differentiableOn_rieszDistC_apply f).analyticOnNhd
      isOpen_compl_evenNegInt).eqOn_of_preconnected_of_eventuallyEq
    (hint_diff.differentiableOn.analyticOnNhd isOpen_compl_evenNegInt)
    (isPreconnected_compl_range fun k : ℕ => -2 * ((k : ℂ) + 1))
    (fun k hk => by
      have hk' : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hre := congrArg Complex.re hk; simp at hre; linarith)
    (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (-2 : ℝ) < (0 : ℂ).re)) fun z hz => rieszDistC_eq_integral hz f) hs

/-- Partition-of-unity decomposition from Appendix B: if `f = f₁ + f₂` with `0 ∉ tsupport f₂`,
then for any `m` with `-2 < s.re + 2m`, `(|u|^s, f) = c(s, m) ∫ |u|^{s + 2m} Δ^m f₁ + ∫ |u|^s f₂`,
independent of `m` and of the partition. -/
theorem rieszDistC_partition_decomp
    {s : ℂ} (hs : ∀ k : ℕ, s ≠ -2 * ((k : ℂ) + 1)) {m : ℕ} (hm : -2 < s.re + 2 * (m : ℝ))
    {f f₁ f₂ : 𝓢(ℂ, ℂ)} (hsum : f = f₁ + f₂) (hf₂ : (0 : ℂ) ∉ tsupport (f₂ : ℂ → ℂ)) :
    rieszDistC s f = rieszShiftCoeff s m *
          (∫ u : ℂ, ((‖u‖ : ℂ) ^ (s + 2 * (m : ℂ))) * (planarLaplacian^[m] f₁) u) +
        ∫ u : ℂ, ((‖u‖ : ℂ) ^ s) * f₂ u := by
  rw [hsum, map_add, rieszDistC_eq_shift_integral s hm f₁,
    (rieszDistC_eq_integral_of_notMem_tsupport hs hf₂).2]

/-! ### Part 3: Simple Pole at `s = -2` (Refutation of Order-2 Pole Claim) -/

private lemma integral_ball_norm_cpow {s : ℂ} (hs : -2 < s.re) :
    ∫ u in Metric.ball (0 : ℂ) 1, (‖u‖ : ℂ) ^ s = (2 * (Real.pi : ℂ)) / (s + 2) := by
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  change ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, _ = _
  rw [Measure.volume_eq_prod]
  let g₁ : ℝ → ℂ := (Set.Ioo (0 : ℝ) 1).indicator (fun r => (r : ℂ) ^ (s + 1))
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p hp => by
      dsimp only [g₁]
      have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
      by_cases hlt : p.1 < 1
      · rw [Set.indicator_of_mem (by rw [Metric.mem_ball, dist_zero_right, hn]; exact hlt),
          Set.indicator_of_mem (show p.1 ∈ Set.Ioo (0 : ℝ) 1 from ⟨hp.1, hlt⟩), hn,
          Complex.real_smul, ofReal_cpow_add_one hp.1, mul_one]
      · rw [Set.indicator_of_notMem (by rw [Metric.mem_ball, dist_zero_right, hn]; exact hlt),
          Set.indicator_of_notMem (fun h : p.1 ∈ Set.Ioo (0 : ℝ) 1 => hlt h.2), smul_zero,
          zero_mul]
      : Set.EqOn _ (fun p : ℝ × ℝ => g₁ p.1 * (1 : ℂ)) _),
    MeasureTheory.setIntegral_prod_mul (f := g₁) (g := fun _ : ℝ => (1 : ℂ))]
  dsimp only [g₁]; rw [setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_self_of_subset_right Set.Ioo_subset_Ioi_self, setIntegral_const, Measure.real,
    Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), Complex.real_smul,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_cpow (Or.inl (by simp; linarith)), show s + 1 + 1 = s + 2 by ring,
    Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero,
    Complex.zero_cpow (fun hz => by have := congrArg Complex.re hz; simp at this; linarith),
    sub_zero]; push_cast; ring
private lemma differentiableOn_setIntegral_cpow_mul {S : Set ℂ} {h : ℂ → ℂ} {α : ℝ}
    (hS : MeasurableSet S) (hh : Measurable h)
    (hnear : ∀ β : ℝ, α < β →
      IntegrableOn (fun u : ℂ => ‖u‖ ^ β * ‖S.indicator h u‖) (Metric.ball (0 : ℂ) 1) volume)
    (hfar : ∀ β : ℝ,
      IntegrableOn (fun u : ℂ => ‖u‖ ^ β * ‖S.indicator h u‖) (Metric.ball (0 : ℂ) 1)ᶜ volume) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ u in S, ((‖u‖ : ℂ) ^ z) * h u) {z : ℂ | α < z.re} := by
  rw [show (fun z : ℂ => ∫ u in S, ((‖u‖ : ℂ) ^ z) * h u) =
      fun z : ℂ => ∫ u : ℂ, ((‖u‖ : ℂ) ^ z) * S.indicator h u by
    ext z; rw [← integral_indicator hS]; congr 1; ext u; by_cases hu : u ∈ S <;> simp [hu]]
  exact differentiableOn_integral_cpow_mul (hh.indicator hS) hnear hfar
private lemma differentiableOn_rieszBallSub (f : 𝓢(ℂ, ℂ)) :
    DifferentiableOn ℂ
      (fun z : ℂ => ∫ u in Metric.ball (0 : ℂ) 1, ((‖u‖ : ℂ) ^ z) * (f u - f 0))
      {z : ℂ | -3 < z.re} := by
  set L : ℝ := SchwartzMap.seminorm ℂ 0 1 f
  have hL : ∀ u : ℂ, ‖f u - f 0‖ ≤ L * ‖u‖ := fun u => by
    simpa using Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => f.differentiableAt)
      (fun x _ => by simpa [L, norm_iteratedFDeriv_one] using SchwartzMap.le_seminorm ℂ 0 1 f x)
      convex_univ (Set.mem_univ 0) (Set.mem_univ u)
  refine differentiableOn_setIntegral_cpow_mul measurableSet_ball
    (f.continuous.sub continuous_const).measurable (fun β hβ => ?_)
    (fun _ => (integrableOn_zero (μ := volume) (s := (Metric.ball (0 : ℂ) 1)ᶜ)).congr_fun
      (fun u hu => by simp [Set.indicator_of_notMem hu]) measurableSet_ball.compl)
  refine ((((locallyIntegrable_norm_rpow (s := ((β + 1 : ℝ) : ℂ))
      (by simp; linarith)).integrableOn_isCompact (isCompact_closedBall (0 : ℂ) 1)).mono_set
      Metric.ball_subset_closedBall).norm.const_mul L).mono'
    ((continuous_norm.measurable.pow_const β).mul ((f.continuous.sub
      continuous_const).measurable.indicator measurableSet_ball).norm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae ae_ne_zero_complex] with u hu hu0
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  rw [Set.indicator_of_mem hu, Real.norm_of_nonneg (by positivity),
    norm_ofReal_cpow_of_pos hu_pos, Complex.ofReal_re, Real.rpow_add hu_pos, Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left (hL u) (Real.rpow_nonneg hu_pos.le _)).trans_eq (by ring)
private lemma differentiableOn_rieszComplBall (f : 𝓢(ℂ, ℂ)) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ u in (Metric.ball (0 : ℂ) 1)ᶜ, ((‖u‖ : ℂ) ^ z) * f u)
      {z : ℂ | -3 < z.re} :=
  differentiableOn_setIntegral_cpow_mul measurableSet_ball.compl f.continuous.measurable
    (fun _ _ => (integrableOn_zero (μ := volume) (s := Metric.ball (0 : ℂ) 1)).congr_fun
      (fun u hu => by
        simp [Set.indicator_of_notMem (fun h : u ∈ (Metric.ball (0 : ℂ) 1)ᶜ => h hu)])
      measurableSet_ball)
    (fun β => (integrableOn_compl_ball_norm_rpow_mul_schwartz β f).congr_fun
      (fun u hu => by simp [Set.indicator_of_mem hu]) measurableSet_ball.compl)

/-- Explicit pole decomposition near `s = -2`: for `-3 < Re s` and `s ≠ -2`,
`(|u|^s, f) = ∫_{|u| < 1} |u|^s (f(u) - f(0)) + ∫_{|u| ≥ 1} |u|^s f(u) + 2π f(0) / (s + 2)`. -/
theorem rieszDistC_decomp_near_neg_two {s : ℂ} (hs : -3 < s.re) (hne : s ≠ -2) (f : 𝓢(ℂ, ℂ)) :
    rieszDistC s f =
      (∫ u in Metric.ball (0 : ℂ) 1, ((‖u‖ : ℂ) ^ s) * (f u - f 0)) +
      (∫ u in (Metric.ball (0 : ℂ) 1)ᶜ, ((‖u‖ : ℂ) ^ s) * f u) +
      (2 * (Real.pi : ℂ) * f 0) / (s + 2) := by
  let I₁ : ℂ → ℂ := fun z => ∫ u in Metric.ball (0 : ℂ) 1, ((‖u‖ : ℂ) ^ z) * (f u - f 0)
  let I₂ : ℂ → ℂ := fun z => ∫ u in (Metric.ball (0 : ℂ) 1)ᶜ, ((‖u‖ : ℂ) ^ z) * f u
  let Ω : Set ℂ := {z : ℂ | -3 < z.re}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  let A : ℂ → ℂ := fun z => ∫ u : ℂ, ((‖u‖ : ℂ) ^ (z + 2)) * planarLaplacian f u
  let B : ℂ → ℂ := fun z => (z + 2) ^ 2 * (I₁ z + I₂ z) + 2 * (Real.pi : ℂ) * f 0 * (z + 2)
  have hB_diff : DifferentiableOn ℂ B Ω :=
    (((differentiableOn_id.add (differentiableOn_const 2)).pow 2).mul
      ((differentiableOn_rieszBallSub f).add (differentiableOn_rieszComplBall f))).add
      ((differentiableOn_const _).mul (differentiableOn_id.add (differentiableOn_const 2)))
  have hAB : A s = B s :=
    (DifferentiableOn.analyticOnNhd (f := A) (fun z hz =>
      (differentiableAt_shifted_riesz (planarLaplacian f) 2 z
        (by change -3 < z.re at hz; simp; linarith)).differentiableWithinAt) hΩ)
    |>.eqOn_of_preconnected_of_eventuallyEq (hB_diff.analyticOnNhd hΩ)
      (convex_halfSpace_re_gt (-3)).isPreconnected (by simp [Ω] : (0 : ℂ) ∈ Ω)
      (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by simp : (-2 : ℝ) < (0 : ℂ).re)) fun z hz => by
        change -2 < z.re at hz
        have hz2 : z + 2 ≠ 0 := fun h0 => by
          have := congrArg Complex.re h0; simp at this; linarith
        have hlap := integral_norm_rpow_mul_planarLaplacian (by simp; linarith : 0 < (z + 2).re) f
        rw [add_sub_cancel_right] at hlap
        have hint := integrable_norm_rpow_mul_schwartz hz f
        have hsplit : ∫ u in Metric.ball (0 : ℂ) 1, ((‖u‖ : ℂ) ^ z) * f u =
            I₁ z + (2 * (Real.pi : ℂ) * f 0) / (z + 2) := by
          rw [show I₁ z = (∫ u in Metric.ball (0 : ℂ) 1, ((‖u‖ : ℂ) ^ z) * f u) -
              (∫ u in Metric.ball (0 : ℂ) 1, ((‖u‖ : ℂ) ^ z) * f 0) by
            dsimp only [I₁]
            rw [← integral_sub hint.integrableOn ((((locallyIntegrable_norm_rpow hz)
              |>.integrableOn_isCompact (isCompact_closedBall (0 : ℂ) 1)).mono_set
              Metric.ball_subset_closedBall).mul_const (f 0))]; congr 1; ext u; ring,
            integral_mul_const, integral_ball_norm_cpow hz]; ring
        dsimp only [A, B]; rw [hlap, ← integral_add_compl measurableSet_ball hint, hsplit]
        field_simp [hz2]; ring) hs
  have hs2 : s + 2 ≠ 0 := fun h0 => hne (by linear_combination h0)
  rw [show rieszDistC s f = ((s + 2) ^ 2)⁻¹ * A s by
      simpa [rieszShiftCoeff, A] using
        rieszDistC_eq_shift_integral s (m := 1) (by simp; linarith) f,
    hAB]; dsimp only [B, I₁, I₂]; field_simp [hs2]

/-- Residue of `(|u|^s, f)` at `s = -2`: `(s + 2) (|u|^s, f) → 2π f(0)` as `s → -2`. -/
theorem tendsto_add_two_mul_rieszDistC_neg_two (f : 𝓢(ℂ, ℂ)) :
    Tendsto (fun s : ℂ => (s + 2) * rieszDistC s f) (𝓝[≠] (-2 : ℂ))
      (𝓝 (2 * (Real.pi : ℂ) * f 0)) := by
  let I₁ : ℂ → ℂ := fun z => ∫ u in Metric.ball (0 : ℂ) 1, ((‖u‖ : ℂ) ^ z) * (f u - f 0)
  let I₂ : ℂ → ℂ := fun z => ∫ u in (Metric.ball (0 : ℂ) 1)ᶜ, ((‖u‖ : ℂ) ^ z) * f u
  have hmem : {z : ℂ | -3 < z.re} ∈ 𝓝 (-2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num)
  have hcont : ContinuousAt
      (fun s : ℂ => (s + 2) * (I₁ s + I₂ s) + 2 * (Real.pi : ℂ) * f 0) (-2 : ℂ) :=
    ((continuousAt_id.add continuousAt_const).mul
      (((differentiableOn_rieszBallSub f).differentiableAt hmem).continuousAt.add
        ((differentiableOn_rieszComplBall f).differentiableAt hmem).continuousAt)).add
      continuousAt_const
  refine (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto (fun s : ℂ => (s + 2) * (I₁ s + I₂ s) + 2 * (Real.pi : ℂ) * f 0)
      (𝓝[≠] (-2 : ℂ)) (𝓝 (2 * (Real.pi : ℂ) * f 0))).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs hne
  have hne' : s ≠ -2 := Set.mem_compl_singleton_iff.mp hne
  have hs2 : s + 2 ≠ 0 := fun h0 => hne' (by linear_combination h0)
  rw [rieszDistC_decomp_near_neg_two hs hne' f]; dsimp only [I₁, I₂]; field_simp [hs2]

/-- For every Schwartz function `f : 𝓢(ℂ, ℂ)`, `(s + 2)² (|u|^s, f) → 0` as `s → -2`,
showing the pole at `s = -2` is simple (order 1) rather than order 2. -/
theorem tendsto_add_two_sq_mul_rieszDistC_neg_two (f : 𝓢(ℂ, ℂ)) :
    Tendsto (fun s : ℂ => (s + 2) ^ 2 * rieszDistC s f) (𝓝[≠] (-2 : ℂ)) (𝓝 0) := by
  have hc : ContinuousAt (fun s : ℂ => s + 2) (-2 : ℂ) := continuousAt_id.add continuousAt_const
  simpa [sq, mul_assoc] using (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto (fun s : ℂ => s + 2) (𝓝[≠] (-2 : ℂ)) (𝓝 0)).mul
      (tendsto_add_two_mul_rieszDistC_neg_two f)

/-- Concrete witness (`f(u) = exp(-‖u‖²)`) showing that `(|u|^s, f)` has a simple pole (order 1,
nonzero residue `2π`) rather than an order-2 pole at `s = -2`. -/
theorem rieszDistC_simple_pole_at_neg_two_witness :
    ∃ f : 𝓢(ℂ, ℂ),
      Tendsto (fun s : ℂ => (s + 2) * rieszDistC s f) (𝓝[≠] (-2 : ℂ)) (𝓝 (2 * (Real.pi : ℂ))) ∧
      (2 * (Real.pi : ℂ) ≠ 0) ∧
      Tendsto (fun s : ℂ => (s + 2) ^ 2 * rieszDistC s f) (𝓝[≠] (-2 : ℂ)) (𝓝 0) := by
  let g : 𝓢(ℂ, ℂ) := SchwartzMap.gaussian (b := (1 : ℂ)) (by norm_num)
  exact ⟨g, by simpa [show g 0 = 1 by simp [g, SchwartzMap.gaussian_apply]] using
      tendsto_add_two_mul_rieszDistC_neg_two g,
    mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero),
    tendsto_add_two_sq_mul_rieszDistC_neg_two g⟩

/-! ### Part 4: Lemma B.5 (`LemFourierTransformOfus`) and Printed Constant Counterexample -/

/-- Fourier constant for `𝓕⁻ (|u|^s) = C_Mathlib(s) |u|^{-s - 2}` under Mathlib's `𝓕⁻`. -/
noncomputable def rieszFourierConstMathlib (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-s - 1) * Complex.Gamma ((s + 2) / 2) / Complex.Gamma (-s / 2)
theorem rieszFourierConstMathlib_def : rieszFourierConstMathlib = fun s =>
    (Real.pi : ℂ) ^ (-s - 1) * Complex.Gamma ((s + 2) / 2) / Complex.Gamma (-s / 2) := by rfl
/-- Fourier constant for `paperFourierDist (|u|^s) = C_paper(s) |u|^{-s - 2}` under the paper's
Fourier convention `exp(i ⟪x, y⟫_ℝ)`. -/
noncomputable def rieszFourierConstPaper (s : ℂ) : ℂ :=
  (2 : ℂ) ^ (s + 2) * (Real.pi : ℂ) * Complex.Gamma ((s + 2) / 2) / Complex.Gamma (-s / 2)
theorem rieszFourierConstPaper_def : rieszFourierConstPaper = fun s => (2 : ℂ) ^ (s + 2) *
    (Real.pi : ℂ) * Complex.Gamma ((s + 2) / 2) / Complex.Gamma (-s / 2) := by rfl
/-- Fourier constant for `complexBilinFourierDistC (|u|^s) = C_bilin(s) |u|^{-s - 2}` under
the complex-bilinear Fourier convention `exp(2(zw - conj(zw)))`. -/
noncomputable def rieszFourierConstBilin (s : ℂ) : ℂ :=
  (2 : ℂ) ^ (-s - 2) * (Real.pi : ℂ) * Complex.Gamma ((s + 2) / 2) / Complex.Gamma (-s / 2)
theorem rieszFourierConstBilin_def : rieszFourierConstBilin = fun s => (2 : ℂ) ^ (-s - 2) *
    (Real.pi : ℂ) * Complex.Gamma ((s + 2) / 2) / Complex.Gamma (-s / 2) := by rfl
/-- The printed Fourier constant `C(s) = 2^{-s} π Γ(-s/2) / Γ((2+s)/2)` from Lemma B.5,
which equals `rieszFourierConstPaper (-s - 2)`. -/
noncomputable def rieszFourierConstL833 (s : ℂ) : ℂ :=
  (2 : ℂ) ^ (-s) * (Real.pi : ℂ) * Complex.Gamma (-s / 2) / Complex.Gamma ((2 + s) / 2)
theorem rieszFourierConstL833_def : rieszFourierConstL833 = fun s => (2 : ℂ) ^ (-s) *
    (Real.pi : ℂ) * Complex.Gamma (-s / 2) / Complex.Gamma ((2 + s) / 2) := by rfl
theorem rieszFourierConstL833_eq_paper_dual (s : ℂ) :
    rieszFourierConstL833 s = rieszFourierConstPaper (-s - 2) := by
  rw [rieszFourierConstL833, rieszFourierConstPaper, show -s - 2 + 2 = -s by ring,
    show -(-s - 2) / 2 = (2 + s) / 2 by ring]

private lemma integral_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    ∫ u : ℂ, Real.exp (-a * ‖u‖ ^ 2) = Real.pi / a := by
  have h0 := SchwartzMap.fourierInv_gaussian (V := ℂ) (b := (a : ℂ)) (by simpa using ha) (0 : ℂ)
  rw [Complex.finrank_real_complex, show ((2 : ℕ) / (2 : ℂ)) = 1 by norm_num, Complex.cpow_one,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h0
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    one_smul, SchwartzMap.coe_gaussian, norm_zero, zero_pow two_ne_zero, zero_div] at h0
  rw [show (fun u : ℂ => Complex.exp (-(a : ℂ) * (‖u‖ : ℂ) ^ 2)) =
      fun u : ℂ => ((Real.exp (-a * ‖u‖ ^ 2) : ℝ) : ℂ) by
    ext u; rw [Complex.ofReal_exp]; congr 1; push_cast; ring] at h0
  have h1 : ((∫ u : ℂ, Real.exp (-a * ‖u‖ ^ 2) : ℝ) : ℂ) = (Real.pi : ℂ) / (a : ℂ) * 1 :=
    (integral_ofReal (f := fun u : ℂ => Real.exp (-a * ‖u‖ ^ 2))).symm.trans h0
  exact Complex.ofReal_injective (by simpa only [mul_one, Complex.ofReal_div] using h1)
private lemma integral_norm_exp_mul_schwartz_le {c : ℝ} (hc : 0 < c) (g : 𝓢(ℂ, ℂ)) :
    Integrable (fun u : ℂ => Real.exp (-c * ‖u‖ ^ 2) * ‖g u‖) volume ∧
      (∫ u : ℂ, Real.exp (-c * ‖u‖ ^ 2) * ‖g u‖) ≤
        min (∫ u : ℂ, ‖g u‖) (SchwartzMap.seminorm ℂ 0 0 g * (Real.pi / c)) := by
  have hexp : ∀ u : ℂ, Real.exp (-c * ‖u‖ ^ 2) ≤ 1 := fun u =>
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖u‖])
  have hint : Integrable (fun u : ℂ => Real.exp (-c * ‖u‖ ^ 2) * ‖g u‖) volume :=
    (g.integrable (μ := volume)).norm.mono'
      (by fun_prop : Continuous fun u : ℂ => Real.exp (-c * ‖u‖ ^ 2) * ‖g u‖).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (by positivity)]
        simpa using mul_le_mul_of_nonneg_right (hexp u) (norm_nonneg (g u)))
  have hgi : Integrable (fun u : ℂ => Real.exp (-c * ‖u‖ ^ 2)) volume :=
    ((SchwartzMap.gaussian (V := ℂ) (b := (c : ℂ)) (by simpa using hc)).integrable
      (μ := volume)).norm.congr (Filter.Eventually.of_forall fun u => by
        dsimp only; rw [SchwartzMap.gaussian_apply, Complex.norm_exp,
          show -(c : ℂ) * (‖u‖ : ℂ) ^ 2 = ((-c * ‖u‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re])
  exact ⟨hint, le_min (integral_mono hint (g.integrable (μ := volume)).norm fun u => by
      simpa using mul_le_mul_of_nonneg_right (hexp u) (norm_nonneg (g u)))
    ((integral_mono hint (hgi.const_mul _) fun u => by
      rw [mul_comm (SchwartzMap.seminorm ℂ 0 0 g)]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ g u)
        (Real.exp_pos _).le).trans_eq
      (by rw [integral_const_mul, integral_exp_neg_mul_norm_sq hc]))⟩
private lemma integrable_cpow_exp_schwartz_prod {α : ℂ} {c : ℝ → ℝ}
    (hc_pos : ∀ t > 0, 0 < c t) (hc_meas : Measurable c) (f : 𝓢(ℂ, ℂ)) {a b C₀ C₁ : ℝ}
    (ha : -1 < a) (hb : b < -1)
    (h0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      t ^ α.re * min (∫ u : ℂ, ‖f u‖) (SchwartzMap.seminorm ℂ 0 0 f * (Real.pi / c t)) ≤
        C₀ * t ^ a)
    (h1 : ∀ t ∈ Set.Ioi (1 : ℝ),
      t ^ α.re * min (∫ u : ℂ, ‖f u‖) (SchwartzMap.seminorm ℂ 0 0 f * (Real.pi / c t)) ≤
        C₁ * t ^ b) :
    Integrable (fun p : ℝ × ℂ =>
      (p.1 : ℂ) ^ α * Complex.exp (-((c p.1 : ℂ) * (‖p.2‖ ^ 2 : ℝ))) * f p.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  have hmeas : Measurable (fun p : ℝ × ℂ =>
      (p.1 : ℂ) ^ α * Complex.exp (-((c p.1 : ℂ) * (‖p.2‖ ^ 2 : ℝ))) * f p.2) :=
    (((measurable_ofReal_cpow α).comp measurable_fst).mul (Complex.continuous_exp.measurable.comp
      (((Complex.continuous_ofReal.measurable.comp hc_meas).comp measurable_fst).mul
        ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).measurable.comp
          measurable_snd)).neg)).mul (f.continuous.measurable.comp measurable_snd)
  have hnorm : ∀ {t : ℝ}, 0 < t → ∀ u : ℂ,
      ‖(t : ℂ) ^ α * Complex.exp (-((c t : ℂ) * (‖u‖ ^ 2 : ℝ))) * f u‖ =
        t ^ α.re * (Real.exp (-c t * ‖u‖ ^ 2) * ‖f u‖) := fun {t} ht u => by
    rw [norm_mul, norm_mul, norm_ofReal_cpow_of_pos ht, Complex.norm_exp,
      show -((c t : ℂ) * (‖u‖ ^ 2 : ℝ)) = ((-c t * ‖u‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re, mul_assoc]
  have hstep : ∀ {t : ℝ} (ht : 0 < t),
      ‖∫ u : ℂ, ‖(t : ℂ) ^ α * Complex.exp (-((c t : ℂ) * (‖u‖ ^ 2 : ℝ))) * f u‖‖ ≤
        t ^ α.re * min (∫ u : ℂ, ‖f u‖) (SchwartzMap.seminorm ℂ 0 0 f * (Real.pi / c t)) :=
    fun {t} ht => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
        show (fun u => ‖(t : ℂ) ^ α * Complex.exp (-((c t : ℂ) * (‖u‖ ^ 2 : ℝ))) * f u‖) = _
          from funext (hnorm ht), integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_norm_exp_mul_schwartz_le (hc_pos t ht) f).2
        (Real.rpow_nonneg ht.le _)
  rw [MeasureTheory.integrable_prod_iff hmeas.aestronglyMeasurable]
  exact ⟨Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioi) fun t ht =>
    ((integral_norm_exp_mul_schwartz_le (hc_pos t ht) f).1.const_mul (t ^ α.re)).mono'
      (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by rw [hnorm ht]),
    integrableOn_Ioi_of_rpow_bounds ha hmeas.norm.aestronglyMeasurable.integral_prod_right'
      ⟨C₀, fun t ht => (hstep ht.1).trans (h0 t ht)⟩
      ⟨C₁, b, hb, fun t ht => (hstep (zero_lt_one.trans ht)).trans (h1 t ht)⟩⟩
private lemma integral_mul_fourierInv_schwartz (g h : 𝓢(ℂ, ℂ)) :
    ∫ u : ℂ, g u * (𝓕⁻ h) u = ∫ w : ℂ, (𝓕⁻ g) w * h w := by
  have heq := congrArg (fun T : 𝓢'(ℂ, ℂ) => T h)
    (TemperedDistribution.fourierInv_toTemperedDistributionCLM_eq g)
  simp only [TemperedDistribution.fourierInv_apply, SchwartzMap.coe_apply, smul_eq_mul] at heq
  simpa only [mul_comm] using heq
private lemma ofReal_inv_sq_cpow {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ((1 / (r ^ 2 : ℝ) : ℝ) : ℂ) ^ z = (r : ℂ) ^ (-2 * z) := by
  simpa [Real.rpow_neg hr.le, Real.rpow_two, one_div] using ofReal_rpow_cpow hr (-2) z
private lemma integral_gamma_norm_cpow {s : ℂ} (hs : s.re < 0) {u : ℂ} (hu : u ≠ 0) :
    ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ (-s / 2 - 1) * Complex.exp (-((t : ℂ) * (‖u‖ ^ 2 : ℝ))) =
      ((‖u‖ : ℂ) ^ s) * Complex.Gamma (-s / 2) := by
  rw [show (fun t : ℝ => (t : ℂ) ^ (-s / 2 - 1) * Complex.exp (-((t : ℂ) * (‖u‖ ^ 2 : ℝ)))) =
      fun t : ℝ => (t : ℂ) ^ (-s / 2 - 1) * Complex.exp (-((‖u‖ ^ 2 : ℝ) * (t : ℂ))) by
        ext t; rw [mul_comm (t : ℂ)],
    Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := -s / 2) (r := ‖u‖ ^ 2)
      (by simp; linarith) (pow_pos (norm_pos_iff.mpr hu) 2)]
  have h1 := ofReal_inv_sq_cpow (norm_pos_iff.mpr hu) (-s / 2)
  rw [show -2 * (-s / 2) = s by ring] at h1
  rw [show (1 / ((‖u‖ ^ 2 : ℝ) : ℂ)) ^ (-s / 2) = (‖u‖ : ℂ) ^ s by
    simpa [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow] using h1]
private lemma integral_inv_gamma_norm_cpow {s : ℂ} (hs : -2 < s.re) {w : ℂ} (hw : w ≠ 0) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (-s / 2 - 2) *
          Complex.exp (-(((Real.pi ^ 2 / t : ℝ) : ℂ) * (‖w‖ ^ 2 : ℝ))) =
      (Real.pi : ℂ) ^ (-s - 2) * ((‖w‖ : ℂ) ^ (-s - 2)) * Complex.Gamma ((s + 2) / 2) := by
  rw [← MeasureTheory.integral_comp_rpow_Ioi
    (g := fun t : ℝ => (t : ℂ) ^ (-s / 2 - 2) *
      Complex.exp (-(((Real.pi ^ 2 / t : ℝ) : ℂ) * (‖w‖ ^ 2 : ℝ)))) (p := -1) (by norm_num),
    setIntegral_congr_fun measurableSet_Ioi (fun τ hτ => by
      dsimp only; rw [show (|(-1 : ℝ)| * τ ^ (-1 - 1 : ℝ)) = τ ^ (-2 : ℝ) by norm_num,
        Complex.real_smul, ← mul_assoc]; congr 1
      · rw [ofReal_rpow_cpow hτ (-1) (-s / 2 - 2), Complex.ofReal_cpow hτ.le (-2),
          ← Complex.cpow_add _ _ (by exact_mod_cast hτ.ne')]; congr 1; push_cast; ring
      · congr 1; rw [Real.rpow_neg_one, div_inv_eq_mul]; push_cast; ring
      : Set.EqOn _ (fun τ : ℝ => (τ : ℂ) ^ ((s + 2) / 2 - 1) *
          Complex.exp (-(((Real.pi ^ 2 * ‖w‖ ^ 2 : ℝ) : ℂ) * (τ : ℂ)))) (Set.Ioi (0 : ℝ))),
    Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (s + 2) / 2) (r := Real.pi ^ 2 * ‖w‖ ^ 2)
      (by simp; linarith) (mul_pos (pow_pos Real.pi_pos 2) (pow_pos (norm_pos_iff.mpr hw) 2))]
  congr 1; rw [show Real.pi ^ 2 * ‖w‖ ^ 2 = (Real.pi * ‖w‖) ^ 2 by ring]
  have h1 := ofReal_inv_sq_cpow (mul_pos Real.pi_pos (norm_pos_iff.mpr hw)) ((s + 2) / 2)
  rw [show -2 * ((s + 2) / 2) = -s - 2 by ring] at h1
  simpa [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (norm_nonneg w)] using h1

/-- Lemma B.5 (`LemFourierTransformOfus`) on the strip `-2 < Re s < 0` for Mathlib's `𝓕⁻`:
`𝓕⁻ (|u|^s) = π^{-s - 1} (Γ((s+2)/2) / Γ(-s/2)) |u|^{-s - 2}`. -/
theorem fourierInv_rieszDistC_strip {s : ℂ} (hs₁ : -2 < s.re) (hs₂ : s.re < 0) :
    𝓕⁻ (rieszDistC s) = rieszFourierConstMathlib s • rieszDistC (-s - 2) := by
  have hs_dual : -2 < (-s - 2).re := by simp; linarith
  have hGne : Complex.Gamma (-s / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hGne' : Complex.Gamma (-(s / 2)) ≠ 0 := by rwa [← neg_div]
  ext h; rw [TemperedDistribution.fourierInv_apply, smul_apply, smul_eq_mul,
    rieszDistC_eq_integral hs₁ (𝓕⁻ h), rieszDistC_eq_integral hs_dual h]
  let g : 𝓢(ℂ, ℂ) := 𝓕⁻ h
  have hF₁ := integrable_cpow_exp_schwartz_prod (α := -s / 2 - 1) (c := id) (fun _ ht => ht)
    measurable_id g (a := -s.re / 2 - 1) (b := -s.re / 2 - 2) (C₀ := ∫ u : ℂ, ‖g u‖)
    (C₁ := Real.pi * SchwartzMap.seminorm ℂ 0 0 g) (by linarith) (by linarith)
    (fun t ht => (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (Real.rpow_nonneg ht.1.le _)).trans_eq (by simp [mul_comm]))
    (fun t ht => (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (Real.rpow_nonneg (zero_lt_one.trans ht).le _)).trans_eq (by
        simp only [id_eq, show (-s / 2 - 1).re = -s.re / 2 - 1 by simp,
          show (-s.re / 2 - 2 : ℝ) = (-s.re / 2 - 1) + (-1) by ring,
          Real.rpow_add (zero_lt_one.trans ht), Real.rpow_neg_one]; ring))
  have hF₂ := integrable_cpow_exp_schwartz_prod (α := -s / 2 - 2)
    (c := fun t => Real.pi ^ 2 / t) (fun _ ht => div_pos (pow_pos Real.pi_pos 2) ht)
    (measurable_const.div measurable_id) h (a := -s.re / 2 - 1) (b := -s.re / 2 - 2)
    (C₀ := SchwartzMap.seminorm ℂ 0 0 h / Real.pi) (C₁ := ∫ w : ℂ, ‖h w‖) (by linarith)
    (by linarith)
    (fun t ht => (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (Real.rpow_nonneg ht.1.le _)).trans_eq (by
        simp only [show (-s / 2 - 2).re = -s.re / 2 - 2 by simp,
          show (-s.re / 2 - 1 : ℝ) = (-s.re / 2 - 2) + 1 by ring, Real.rpow_add_one ht.1.ne']
        field_simp [Real.pi_ne_zero]))
    (fun t ht => (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (Real.rpow_nonneg (zero_lt_one.trans ht).le _)).trans_eq (by simp [mul_comm]))
  have hstep1 : ∫ u : ℂ, ((‖u‖ : ℂ) ^ s) * g u = (Complex.Gamma (-s / 2))⁻¹ *
      ∫ u : ℂ, ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ (-s / 2 - 1) * Complex.exp (-((t : ℂ) * (‖u‖ ^ 2 : ℝ))) * g u := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_complex] with u hu
    rw [integral_mul_const, integral_gamma_norm_cpow hs₂ hu]; field_simp [hGne, hGne']
  have hstep3 : ∫ t in Set.Ioi (0 : ℝ), ∫ u : ℂ,
        (t : ℂ) ^ (-s / 2 - 1) * Complex.exp (-((t : ℂ) * (‖u‖ ^ 2 : ℝ))) * g u =
      (Real.pi : ℂ) * ∫ t in Set.Ioi (0 : ℝ), ∫ w : ℂ, (t : ℂ) ^ (-s / 2 - 2) *
          Complex.exp (-(((Real.pi ^ 2 / t : ℝ) : ℂ) * (‖w‖ ^ 2 : ℝ))) * h w := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    let G : 𝓢(ℂ, ℂ) := SchwartzMap.gaussian (V := ℂ) (b := (t : ℂ)) (by simpa using ht)
    rw [show (fun u : ℂ => (t : ℂ) ^ (-s / 2 - 1) *
          Complex.exp (-((t : ℂ) * (‖u‖ ^ 2 : ℝ))) * g u) =
        fun u => (t : ℂ) ^ (-s / 2 - 1) * (G u * (𝓕⁻ h) u) by
          ext u; simp only [G, g, SchwartzMap.gaussian_apply]; rw [mul_assoc]
          congr 3; push_cast; ring,
      integral_const_mul, integral_mul_fourierInv_schwartz G h, ← integral_const_mul,
      ← integral_const_mul]
    congr 1; ext w
    have hfg := SchwartzMap.fourierInv_gaussian (V := ℂ) (b := (t : ℂ)) (by simpa using ht) w
    rw [Complex.finrank_real_complex, show ((2 : ℕ) / (2 : ℂ)) = 1 by norm_num,
      Complex.cpow_one] at hfg
    have hpow : (t : ℂ) ^ (-s / 2 - 1) * ((Real.pi : ℂ) / (t : ℂ)) =
        (Real.pi : ℂ) * (t : ℂ) ^ (-s / 2 - 2) := by
      rw [show (t : ℂ) ^ (-s / 2 - 1) = (t : ℂ) ^ (-s / 2 - 2) * (t : ℂ) by
        rw [mul_comm, ofReal_cpow_add_one ht]; congr 1; ring]
      field_simp [(show (t : ℂ) ≠ 0 by exact_mod_cast ht.ne')]
    change (t : ℂ) ^ (-s / 2 - 1) * ((𝓕⁻ G) w * h w) = _
    rw [hfg, show -(Real.pi : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 / (t : ℂ) =
      -(((Real.pi ^ 2 / t : ℝ) : ℂ) * (‖w‖ ^ 2 : ℝ)) by push_cast; ring]
    linear_combination Complex.exp (-(((Real.pi ^ 2 / t : ℝ) : ℂ) * (‖w‖ ^ 2 : ℝ))) * h w * hpow
  have hstep5 : ∫ w : ℂ, ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (-s / 2 - 2) *
          Complex.exp (-(((Real.pi ^ 2 / t : ℝ) : ℂ) * (‖w‖ ^ 2 : ℝ))) * h w =
      ((Real.pi : ℂ) ^ (-s - 2) * Complex.Gamma ((s + 2) / 2)) *
        ∫ w : ℂ, ((‖w‖ : ℂ) ^ (-s - 2)) * h w := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_complex] with w hw
    rw [integral_mul_const, integral_inv_gamma_norm_cpow hs₁ hw]; ring
  rw [hstep1, (integral_integral_swap hF₁).symm, hstep3, integral_integral_swap hF₂, hstep5,
    ← mul_assoc, ← mul_assoc]; congr 1; rw [rieszFourierConstMathlib,
    show (Real.pi : ℂ) ^ (-s - 1) = (Real.pi : ℂ) * (Real.pi : ℂ) ^ (-s - 2) by
      rw [ofReal_cpow_add_one Real.pi_pos]; congr 1; ring]; ring
/-- Representation form of Lemma B.5 on the strip `-2 < Re s < 0` for `𝓕⁻`. -/
theorem isRepresentedBy_fourierInv_rieszDistC_strip {s : ℂ} (hs₁ : -2 < s.re) (hs₂ : s.re < 0) :
    IsRepresentedBy (𝓕⁻ (rieszDistC s))
      (fun w : ℂ => rieszFourierConstMathlib s * ((‖w‖ : ℂ) ^ (-s - 2))) := by
  have hs_dual : -2 < (-s - 2).re := by simp; linarith
  rw [isRepresentedBy_iff]
  refine ⟨(locallyIntegrable_norm_rpow hs_dual).smul (rieszFourierConstMathlib s), fun h =>
    ⟨((integrable_norm_rpow_mul_schwartz hs_dual h).const_mul _).congr
      (Filter.Eventually.of_forall fun w => by ring), ?_⟩⟩
  rw [fourierInv_rieszDistC_strip hs₁ hs₂, smul_apply, smul_eq_mul,
    rieszDistC_eq_integral hs_dual h, ← integral_const_mul]; congr 1; ext w; ring
/-- Representation form of Lemma B.5 on the strip `-2 < Re s < 0` for `paperFourierDist`. -/
theorem isRepresentedBy_paperFourierDist_rieszDistC_strip {s : ℂ} (hs₁ : -2 < s.re)
    (hs₂ : s.re < 0) :
    IsRepresentedBy (paperFourierDist (rieszDistC s))
      (fun w : ℂ => rieszFourierConstPaper s * ((‖w‖ : ℂ) ^ (-s - 2))) := by
  rw [isRepresentedBy_paperFourierDist_iff_fourierInv]
  refine (isRepresentedBy_fourierInv_rieszDistC_strip hs₁ hs₂).congr_ae ?_
  filter_upwards [ae_ne_zero_complex] with ξ _
  rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg Real.two_pi_pos.le (norm_nonneg ξ), ← mul_assoc]
  congr 1; rw [rieszFourierConstMathlib, rieszFourierConstPaper, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le,
    show (Real.pi : ℂ) ^ (-s - 1) = (Real.pi : ℂ) * (Real.pi : ℂ) ^ (-s - 2) by
      rw [ofReal_cpow_add_one Real.pi_pos]; congr 1; ring]
  have h2 : (2 : ℂ) ^ (s + 2) * (2 : ℂ) ^ (-s - 2) = 1 := by
    rw [← Complex.cpow_add _ _ two_ne_zero]; simp
  linear_combination -(Real.pi : ℂ) * (Real.pi : ℂ) ^ (-s - 2) *
    Complex.Gamma ((s + 2) / 2) / Complex.Gamma (-s / 2) * h2
/-- Representation form of Lemma B.5 on the strip `-2 < Re s < 0` for
`complexBilinFourierDistC`. -/
theorem isRepresentedBy_complexBilinFourierDistC_rieszDistC_strip {s : ℂ} (hs₁ : -2 < s.re)
    (hs₂ : s.re < 0) :
    IsRepresentedBy (complexBilinFourierDistC (rieszDistC s))
      (fun w : ℂ => rieszFourierConstBilin s * ((‖w‖ : ℂ) ^ (-s - 2))) := by
  rw [isRepresentedBy_complexBilinFourierDistC_iff_paperFourierDist]
  refine (isRepresentedBy_paperFourierDist_rieszDistC_strip hs₁ hs₂).congr_ae ?_
  filter_upwards [ae_ne_zero_complex] with y _
  have h4nn : (0 : ℝ) ≤ (4 : ℝ)⁻¹ := by norm_num
  rw [norm_smul, Real.norm_of_nonneg h4nn, swapReIm.norm_map, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg h4nn (norm_nonneg y), ← mul_assoc]
  congr 1; rw [show (((4 : ℝ)⁻¹ : ℝ) : ℂ) ^ (-s - 2) = (2 : ℂ) ^ (2 * s + 4) by
      simpa [show (1 / (2 : ℝ) ^ 2 : ℝ) = (4 : ℝ)⁻¹ by norm_num,
        show -2 * (-s - 2) = 2 * s + 4 by ring] using
        ofReal_inv_sq_cpow (by norm_num : (0 : ℝ) < 2) (-s - 2),
    rieszFourierConstPaper, rieszFourierConstBilin,
    show (2 : ℂ) ^ (s + 2) = (2 : ℂ) ^ (-s - 2) * (2 : ℂ) ^ (2 * s + 4) by
      rw [← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring]; ring

private lemma differentiableOn_gamma_ratio :
    DifferentiableOn ℂ (fun s : ℂ => Complex.Gamma ((s + 2) / 2) / Complex.Gamma (-s / 2))
      {s : ℂ | ∀ k : ℤ, s ≠ 2 * (k : ℂ)} := fun s hs => by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma ((z + 2) / 2)) s :=
    (Complex.differentiableAt_Gamma _ fun m hm =>
      hs (-(m + 1 : ℤ)) (by push_cast; linear_combination 2 * hm)).comp s
      ((differentiableAt_id.add_const (2 : ℂ)).div_const (2 : ℂ))
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (Complex.Gamma (-z / 2))⁻¹) s :=
    DifferentiableAt.comp (f := fun z : ℂ => -z / 2) (g := fun w : ℂ => (Complex.Gamma w)⁻¹) s
      (Complex.differentiable_one_div_Gamma (-s / 2))
      (differentiableAt_id.fun_neg.div_const (2 : ℂ))
  simpa [div_eq_mul_inv] using (h1.fun_mul h2).differentiableWithinAt
private lemma rieszDistC_meromorphic_ext {L : 𝓢'(ℂ, ℂ) →L[ℂ] 𝓢'(ℂ, ℂ)}
    (hL_pre : ∃ A : 𝓢(ℂ, ℂ) → 𝓢(ℂ, ℂ), ∀ (T : 𝓢'(ℂ, ℂ)) (h : 𝓢(ℂ, ℂ)), L T h = T (A h))
    {C : ℂ → ℂ} (hC_diff : DifferentiableOn ℂ C {s : ℂ | ∀ k : ℤ, s ≠ 2 * (k : ℂ)})
    (hstrip : ∀ {s : ℂ}, -2 < s.re → s.re < 0 →
      IsRepresentedBy (L (rieszDistC s)) (fun w : ℂ => C s * ((‖w‖ : ℂ) ^ (-s - 2))))
    {s : ℂ} (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) :
    L (rieszDistC s) = C s • rieszDistC (-s - 2) := by
  rcases hL_pre with ⟨A, hA⟩; ext h; rw [hA, smul_apply, smul_eq_mul]
  have hd_dual : DifferentiableOn ℂ (fun z => rieszDistC (-z - 2) h)
      {z : ℂ | ∀ k : ℤ, z ≠ 2 * (k : ℂ)} := fun z hz =>
    (DifferentiableAt.comp (f := fun z : ℂ => -z - 2) (g := fun w : ℂ => rieszDistC w h) z
      ((differentiableOn_rieszDistC_apply_compl_evenInt h).differentiableAt
        (isOpen_compl_evenInt.mem_nhds
          (fun k hk => hz (-(k + 1)) (by push_cast; linear_combination -hk))))
      (differentiableAt_id.fun_neg.sub_const (2 : ℂ))).differentiableWithinAt
  have hstrip_open : IsOpen {z : ℂ | -2 < z.re ∧ z.re < 0} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  exact ((differentiableOn_rieszDistC_apply_compl_evenInt (A h)).analyticOnNhd
      isOpen_compl_evenInt).eqOn_of_preconnected_of_eventuallyEq (z₀ := (-1 : ℂ))
    ((hC_diff.mul hd_dual).analyticOnNhd isOpen_compl_evenInt)
    (isPreconnected_compl_range fun k : ℤ => 2 * (k : ℂ))
    (fun k hk => by
      have := Int.cast_injective (α := ℝ) (show ((-1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) by
        push_cast; simpa using congrArg Complex.re hk)
      omega)
    (Filter.eventually_of_mem (hstrip_open.mem_nhds (by norm_num)) fun z hz => by
      simp only [Pi.mul_apply]; rw [← hA, (hstrip hz.1 hz.2).apply_eq h,
        rieszDistC_eq_integral (by simp; linarith [hz.2]) h, ← integral_const_mul]
      congr 1; ext w; ring) hs
private lemma differentiableOn_cpow_gamma_ratio {a : ℂ} (ha : a ≠ 0) (p q c : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => a ^ (p * z + q) * c *
      Complex.Gamma ((z + 2) / 2) / Complex.Gamma (-z / 2)) {s : ℂ | ∀ k : ℤ, s ≠ 2 * (k : ℂ)} :=
  ((Differentiable.differentiableOn (f := fun z : ℂ => a ^ (p * z + q) * c) fun z =>
      ((((differentiableAt_id.const_mul p).add_const q).hasDerivAt.const_cpow
        (Or.inl ha)).mul_const c).differentiableAt).mul differentiableOn_gamma_ratio).congr
    fun z _ => by simp [mul_div_assoc]

/-- Lemma B.5 (`LemFourierTransformOfus`, meromorphic continuation on `ℂ \ 2ℤ`) for `𝓕⁻`. -/
theorem fourierInv_rieszDistC_meromorphic {s : ℂ} (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) :
    𝓕⁻ (rieszDistC s) = rieszFourierConstMathlib s • rieszDistC (-s - 2) :=
  rieszDistC_meromorphic_ext (L := FourierTransform.fourierInvCLM ℂ 𝓢'(ℂ, ℂ))
    ⟨fun h => 𝓕⁻ h, fun T h => TemperedDistribution.fourierInv_apply T h⟩
    ((differentiableOn_cpow_gamma_ratio (a := (Real.pi : ℂ)) (by exact_mod_cast Real.pi_ne_zero)
        (-1) (-1) 1).congr fun z _ => by simp [rieszFourierConstMathlib, sub_eq_add_neg])
    (fun h1 h2 => isRepresentedBy_fourierInv_rieszDistC_strip h1 h2) hs
/-- Lemma B.5 (`LemFourierTransformOfus`, meromorphic continuation on `ℂ \ 2ℤ`) for
`paperFourierDist`. -/
theorem paperFourierDist_rieszDistC_meromorphic {s : ℂ} (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) :
    paperFourierDist (rieszDistC s) = rieszFourierConstPaper s • rieszDistC (-s - 2) :=
  rieszDistC_meromorphic_ext (L := paperFourierDist)
    ⟨fun h => paperFourierSchwartz h, fun T h => paperFourierDist_apply T h⟩
    ((differentiableOn_cpow_gamma_ratio (a := (2 : ℂ)) two_ne_zero 1 2 (Real.pi : ℂ)).congr
      fun z _ => by simp [rieszFourierConstPaper])
    (fun h1 h2 => isRepresentedBy_paperFourierDist_rieszDistC_strip h1 h2) hs
/-- Lemma B.5 (`LemFourierTransformOfus`, meromorphic continuation on `ℂ \ 2ℤ`) for
`complexBilinFourierDistC`. -/
theorem complexBilinFourierDistC_rieszDistC_meromorphic {s : ℂ} (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) :
    complexBilinFourierDistC (rieszDistC s) = rieszFourierConstBilin s • rieszDistC (-s - 2) :=
  rieszDistC_meromorphic_ext (L := complexBilinFourierDistC)
    ⟨fun h => complexBilinFourierSchwartzC h, fun T h => complexBilinFourierDistC_apply T h⟩
    ((differentiableOn_cpow_gamma_ratio (a := (2 : ℂ)) two_ne_zero (-1) (-2) (Real.pi : ℂ)).congr
      fun z _ => by simp [rieszFourierConstBilin, sub_eq_add_neg])
    (fun h1 h2 => isRepresentedBy_complexBilinFourierDistC_rieszDistC_strip h1 h2) hs

/-- Counterexample refuting the printed constant formula `C(s) = 2^{-s} π Γ(-s/2) / Γ((2+s)/2)`
in Lemma B.5 at `s = -1/2` and `h(u) = exp(-‖u‖²)`. -/
theorem lemFourierTransformOfus_L833_counterexample :
    (-2 : ℝ) < (-(1 / 2 : ℂ)).re ∧ (-(1 / 2 : ℂ)).re < 0 ∧
      rieszFourierConstL833 (-(1 / 2 : ℂ)) ≠ rieszFourierConstPaper (-(1 / 2 : ℂ)) ∧
      ∃ h : 𝓢(ℂ, ℂ),
        paperFourierDist (rieszDistC (-(1 / 2 : ℂ))) h ≠
          rieszFourierConstL833 (-(1 / 2 : ℂ)) * rieszDistC (-(3 / 2 : ℂ)) h := by
  set s : ℂ := -(1 / 2 : ℂ)
  have hs₁ : -2 < s.re := by simp [s]; norm_num
  have hs₂ : s.re < 0 := by simp [s]
  have hs_dual_eq : -s - 2 = -(3 / 2 : ℂ) := by dsimp [s]; ring
  have hG34 : 0 < Real.Gamma (3 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG14 : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hne_const : rieszFourierConstL833 s ≠ rieszFourierConstPaper s := by
    intro heq; have hre := congrArg Complex.re heq
    have h14 : -s / 2 = ((1 / 4 : ℝ) : ℂ) := by simp [s]; ring
    have h34 : (s + 2) / 2 = ((3 / 4 : ℝ) : ℂ) := by simp [s]; ring
    have hL : (rieszFourierConstL833 s).re =
        (2 : ℝ) ^ (1 / 2 : ℝ) * Real.pi * Real.Gamma (1 / 4 : ℝ) / Real.Gamma (3 / 4 : ℝ) := by
      rw [rieszFourierConstL833, add_comm 2 s, h14, h34, show -s = ((1 / 2 : ℝ) : ℂ) by simp [s],
        Complex.Gamma_ofReal, Complex.Gamma_ofReal, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; norm_cast
    have hP : (rieszFourierConstPaper s).re =
        (2 : ℝ) ^ (3 / 2 : ℝ) * Real.pi * Real.Gamma (3 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ) := by
      rw [rieszFourierConstPaper, h34, h14, show s + 2 = ((3 / 2 : ℝ) : ℂ) by simp [s]; ring,
        Complex.Gamma_ofReal, Complex.Gamma_ofReal, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; norm_cast
    rw [hL, hP, show (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * (2 : ℝ) ^ (1 / 2 : ℝ) by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one (by norm_num)]; ring] at hre
    have hcross : Real.Gamma (1 / 4 : ℝ) ^ 2 = 2 * Real.Gamma (3 / 4 : ℝ) ^ 2 := by
      field_simp [hG34.ne', hG14.ne'] at hre; linarith
    have hrefl : Real.Gamma (1 / 4 : ℝ) * Real.Gamma (3 / 4 : ℝ) = Real.pi * Real.sqrt 2 := by
      have h := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
      rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
        show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
      rw [h]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : 2 * Real.Gamma (3 / 4 : ℝ) ^ 4 = 2 * Real.pi ^ 2 := by
      have h := congrArg (· ^ 2) hrefl
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hcross] at h; linarith
    have hG34_lt : Real.Gamma (3 / 4 : ℝ) < Real.sqrt Real.pi := by
      rw [← Real.Gamma_one_half_eq]
      exact Real.Gamma_strictAntiOn_Ioc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (by norm_num)
    have h1 : Real.Gamma (3 / 4 : ℝ) ^ 2 < Real.pi :=
      (sq_lt_sq' (by linarith) hG34_lt).trans_eq (Real.sq_sqrt Real.pi_pos.le)
    nlinarith [sq_nonneg (Real.Gamma (3 / 4 : ℝ))]
  let h : 𝓢(ℂ, ℂ) := SchwartzMap.gaussian (b := (1 : ℂ)) (by norm_num)
  refine ⟨hs₁, hs₂, hne_const, h, ?_⟩
  have hs_dual : -2 < (-s - 2).re := by rw [hs_dual_eq]; norm_num
  have hpair_ne : rieszDistC (-s - 2) h ≠ 0 := by
    rw [show rieszDistC (-s - 2) h = ((Real.pi * Real.Gamma (1 / 4 : ℝ) : ℝ) : ℂ) by
      rw [rieszDistC_eq_integral hs_dual h,
        show (∫ u : ℂ, ((‖u‖ : ℂ) ^ (-s - 2)) * h u) =
            ((∫ u : ℂ, ‖u‖ ^ (-3 / 2 : ℝ) * Real.exp (-‖u‖ ^ (2 : ℝ)) : ℝ) : ℂ) by
          refine (integral_congr_ae ?_).trans integral_ofReal
          filter_upwards [ae_ne_zero_complex] with u _
          change ((‖u‖ : ℂ) ^ (-s - 2)) * h u =
            ((‖u‖ ^ (-3 / 2 : ℝ) * Real.exp (-‖u‖ ^ (2 : ℝ)) : ℝ) : ℂ)
          rw [SchwartzMap.gaussian_apply, hs_dual_eq,
            show -(3 / 2 : ℂ) = ((-3 / 2 : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_cpow (norm_nonneg u), Complex.ofReal_mul, Complex.ofReal_exp,
            Real.rpow_two]; congr 2; push_cast; ring,
        Complex.integral_rpow_mul_exp_neg_rpow (by norm_num) (by norm_num)]; congr 1; norm_num]
    exact_mod_cast (mul_pos Real.pi_pos hG14).ne'
  rw [← hs_dual_eq, show paperFourierDist (rieszDistC s) h =
      rieszFourierConstPaper s * rieszDistC (-s - 2) h by
    rw [(isRepresentedBy_paperFourierDist_rieszDistC_strip hs₁ hs₂).apply_eq h,
      rieszDistC_eq_integral hs_dual h, ← integral_const_mul]; congr 1; ext w; ring]
  exact fun heq => hne_const (mul_right_cancel₀ hpair_ne heq.symm)

end Papers.arxiv_2212_06932
