module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaswat Mohanty, Christopher B. Cooper, Hui
   Wang, Mengning Liang, Wei Cai, "Computational Approaches to Model X-ray Photon Correlation
   Spectroscopy from Molecular Dynamics", arXiv:2204.13241v2,
   https://arxiv.org/abs/2204.13241, DOI: https://doi.org/10.1088/1361-651X/ac860c. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import Papers.arxiv_2204_13241.GaussianSpeckle
public import Papers.arxiv_2204_13241.ReciprocalLattice

import Mathlib.Probability.Independence.Integration

/-!
# Three-Dimensional Brownian Tracer Diffusion and Many-Body Periodic-Box ISF

Formalization (under standard Lean axioms) of 3D diffusive relaxation rates, Brownian tracer
trajectories, the Einstein mean-squared displacement identity, single-particle and periodic-box
many-body Brownian intermediate scattering functions (both on $2\pi / L_{\mathrm{box}}$ integer
grids and on `reciprocalLattice (cubicLattice L_box)`), and a nontrivial continuous-path Wiener
space joint witness in `namespace Papers.arxiv_2204_13241` from Shaswat Mohanty, Christopher B.
Cooper, Hui Wang, Mengning Liang, and Wei Cai, *Computational Approaches to Model X-ray Photon
Correlation Spectroscopy from Molecular Dynamics*, `arXiv:2204.13241v2`
(`XPCS_paper.tex`, Section 2.3).

## Main declarations

- **Diffusive relaxation rate**: `diffusiveDecayRate_zero_right`, `diffusiveDecayRate_zero_left`,
  `diffusiveDecayRate_neg`, `diffusiveDecayRate_eq_of_norm_eq`,
  `diffusiveDecayRate_linearIsometryEquiv`, `diffusiveDecayRate_nonneg`, `diffusiveDecayRate_pos`.
- **3D Brownian tracer & single-particle moments**: `brownianParticleTrajectory`,
  `brownianParticleTrajectory_def`, `brownianParticleTrajectory_apply`,
  `brownianParticleTrajectory_sub`, `brownianParticleTrajectory_of_nonpos`,
  `integral_norm_sq_sub_brownianParticleTrajectory`, `msd_div_six_mul_eq_diffusivity`,
  `integral_exp_inner_brownianParticleTrajectory`.
- **Periodic box measure & many-body ISF**: `uniformCubeMeasure`, `uniformCubeMeasure_def`,
  `isProbabilityMeasure_uniformCubeMeasure`, `integral_exp_inner_uniformCubeMeasure`,
  `integral_exp_inner_uniformCubeMeasure_of_mem_reciprocalLattice`,
  `integral_manyBody_brownian_isf`, `integral_manyBody_brownian_normalized_isf`,
  `integral_manyBody_brownian_pure_isf`, `exists_manyBody_brownian_wiener_witness`,
  `integral_manyBody_brownian_isf_of_mem_reciprocalLattice`,
  `integral_manyBody_brownian_normalized_isf_of_mem_reciprocalLattice`,
  `integral_manyBody_brownian_pure_isf_of_mem_reciprocalLattice`.
-/

public section

namespace Papers.arxiv_2204_13241

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Diffusive Relaxation Rate API -/

section DiffusiveDecayRate

@[simp]
theorem diffusiveDecayRate_zero_right (D : ℝ) : diffusiveDecayRate D 0 = 0 := by
  simp [diffusiveDecayRate_def]

@[simp]
theorem diffusiveDecayRate_zero_left (q : EuclideanSpace ℝ (Fin 3)) :
    diffusiveDecayRate 0 q = 0 := by
  simp [diffusiveDecayRate_def]

@[simp]
theorem diffusiveDecayRate_neg (D : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    diffusiveDecayRate D (-q) = diffusiveDecayRate D q := by
  simp [diffusiveDecayRate_def]

/-- Radial isotropy of `diffusiveDecayRate`. -/
theorem diffusiveDecayRate_eq_of_norm_eq (D : ℝ)
    {q₁ q₂ : EuclideanSpace ℝ (Fin 3)} (hq : ‖q₁‖ = ‖q₂‖) :
    diffusiveDecayRate D q₁ = diffusiveDecayRate D q₂ := by
  simp [diffusiveDecayRate_def, hq]

/-- Orthogonal invariance of `diffusiveDecayRate` under linear isometric equivalences. -/
@[simp]
theorem diffusiveDecayRate_linearIsometryEquiv (D : ℝ)
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3)) :
    diffusiveDecayRate D (U q) = diffusiveDecayRate D q :=
  diffusiveDecayRate_eq_of_norm_eq D (U.norm_map q)

/-- For `0 ≤ D`, `diffusiveDecayRate D q` is everywhere nonnegative. -/
theorem diffusiveDecayRate_nonneg {D : ℝ} (hD : 0 ≤ D) (q : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ diffusiveDecayRate D q := by
  rw [diffusiveDecayRate_def]
  exact mul_nonneg hD (sq_nonneg _)

/-- For `0 < D` and `q ≠ 0`, `diffusiveDecayRate D q` is strictly positive. -/
theorem diffusiveDecayRate_pos {D : ℝ} (hD : 0 < D) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ≠ 0) :
    0 < diffusiveDecayRate D q := by
  rw [diffusiveDecayRate_def]
  exact mul_pos hD (sq_pos_of_pos (norm_pos_iff.mpr hq))

end DiffusiveDecayRate

/-! ### 2. 3D Brownian Particle Trajectories and Single-Particle Moments -/

section BrownianParticle

variable {Ω : Type*} (R₀ : Ω → EuclideanSpace ℝ (Fin 3)) (D : ℝ)
  (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t t₁ t₂ τ : ℝ≥0) (ω : Ω)

/-- Three-dimensional Brownian particle trajectory
$\bm{R}(t, \omega) = \bm{R}_0(\omega) + \sqrt{2D}\,\bm{W}_t(\omega)$. -/
noncomputable def brownianParticleTrajectory : EuclideanSpace ℝ (Fin 3) :=
  R₀ ω + Real.sqrt (2 * D) • WithLp.toLp 2 (fun μ : Fin 3 ↦ W μ t ω)

theorem brownianParticleTrajectory_def :
    brownianParticleTrajectory R₀ D W t ω =
      R₀ ω + Real.sqrt (2 * D) • WithLp.toLp 2 (fun μ : Fin 3 ↦ W μ t ω) := by
  rfl

@[simp, grind =]
theorem brownianParticleTrajectory_apply (μ : Fin 3) :
    brownianParticleTrajectory R₀ D W t ω μ = R₀ ω μ + Real.sqrt (2 * D) * W μ t ω := by
  rfl

/-- Two-time displacement of `brownianParticleTrajectory`, cancelling `R₀`. -/
theorem brownianParticleTrajectory_sub :
    brownianParticleTrajectory R₀ D W t₂ ω - brownianParticleTrajectory R₀ D W t₁ ω =
      Real.sqrt (2 * D) • WithLp.toLp 2 (fun μ : Fin 3 ↦ W μ t₂ ω - W μ t₁ ω) := by
  ext μ
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, brownianParticleTrajectory_apply]
  ring

end BrownianParticle

/-- When `D ≤ 0`, `brownianParticleTrajectory` remains frozen at `R₀`. -/
theorem brownianParticleTrajectory_of_nonpos {Ω : Type*}
    (R₀ : Ω → EuclideanSpace ℝ (Fin 3)) {D : ℝ} (hD : D ≤ 0)
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    brownianParticleTrajectory R₀ D W t ω = R₀ ω := by
  rw [brownianParticleTrajectory_def, Real.sqrt_eq_zero_of_nonpos (by linarith), zero_smul,
    add_zero]

section BrownianSingleMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (R₀ : Ω → EuclideanSpace ℝ (Fin 3)) {D : ℝ} {W : Fin 3 → ℝ≥0 → Ω → ℝ}

/-- **Three-Dimensional Einstein Mean-Squared Displacement**: for any 3D independent
pre-Brownian motion `W` (`IsIndepPreBrownian W P`), initial position `R₀`, diffusivity `0 ≤ D`,
base time `t`, and lag `τ`,
$\mathbb{E}[\lVert \bm{R}(t + \tau) - \bm{R}(t)\rVert^2] = 6 D \tau$. -/
theorem integral_norm_sq_sub_brownianParticleTrajectory (hD : 0 ≤ D)
    (hW : IsIndepPreBrownian W P) (t τ : ℝ≥0) :
    ∫ ω, ‖brownianParticleTrajectory R₀ D W (t + τ) ω -
        brownianParticleTrajectory R₀ D W t ω‖ ^ 2 ∂P = 6 * D * (τ : ℝ) := by
  have hlaw : ∀ μ : Fin 3, HasLaw (fun ω ↦ W μ (t + τ) ω - W μ t ω) (gaussianReal 0 τ) P := by
    intro μ
    have h := (hW.coord μ).hasLaw_sub_of_le (le_self_add : t ≤ t + τ)
    rwa [add_tsub_cancel_left] at h
  have hnorm : (fun ω ↦ ‖brownianParticleTrajectory R₀ D W (t + τ) ω -
        brownianParticleTrajectory R₀ D W t ω‖ ^ 2) =
      fun ω ↦ (2 * D) * ∑ μ : Fin 3, (W μ (t + τ) ω - W μ t ω) ^ 2 := by
    ext ω
    rw [brownianParticleTrajectory_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * D), EuclideanSpace.norm_sq_eq]
    congr 1
    exact Finset.sum_congr rfl fun μ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hint : ∀ μ : Fin 3, Integrable (fun ω ↦ (W μ (t + τ) ω - W μ t ω) ^ 2) P := fun μ ↦
    ((hlaw μ).memLp (memLp_id_gaussianReal' 2 (by simp))).integrable_sq
  have hcoord_int : ∀ μ : Fin 3, ∫ ω, (W μ (t + τ) ω - W μ t ω) ^ 2 ∂P = (τ : ℝ) := fun μ ↦
    ((hlaw μ).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)).trans
      (integral_sq_gaussianReal_zero τ)
  rw [hnorm, integral_const_mul, integral_finsetSum Finset.univ fun μ _ ↦ hint μ]
  simp only [hcoord_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Extracting the diffusion constant `D` from the 3D MSD at positive lag `0 < τ`:
$\mathrm{MSD}(\tau) / (6\tau) = D$. -/
theorem msd_div_six_mul_eq_diffusivity (hD : 0 ≤ D) (hW : IsIndepPreBrownian W P)
    (t : ℝ≥0) {τ : ℝ≥0} (hτ : 0 < τ) :
    (∫ ω, ‖brownianParticleTrajectory R₀ D W (t + τ) ω -
          brownianParticleTrajectory R₀ D W t ω‖ ^ 2 ∂P) / (6 * (τ : ℝ)) = D := by
  have hτ_ne : (τ : ℝ) ≠ 0 := by exact_mod_cast hτ.ne'
  rw [integral_norm_sq_sub_brownianParticleTrajectory R₀ hD hW t τ]
  field_simp [hτ_ne]

/-- **3D Brownian Displacement Characteristic Function / Self-ISF**: for
`IsIndepPreBrownian W P` and `0 ≤ D`,
$\mathbb{E}[\mathrm{e}^{-\mathrm{i}\,\bm{q}\cdot[\bm{R}(t) - \bm{R}(t + \tau)]}] =
\exp(-D\lvert\bm{q}\rvert^2 \tau)$. -/
theorem integral_exp_inner_brownianParticleTrajectory (hD : 0 ≤ D)
    (hW : IsIndepPreBrownian W P) (t τ : ℝ≥0) (q : EuclideanSpace ℝ (Fin 3)) :
    ∫ ω, Complex.exp (-Complex.I * ↑(inner ℝ q
        (brownianParticleTrajectory R₀ D W t ω -
          brownianParticleTrajectory R₀ D W (t + τ) ω))) ∂P =
      (Real.exp (-diffusiveDecayRate D q * (τ : ℝ)) : ℂ) := by
  let ΔW : Fin 3 → Ω → ℝ := fun μ ω ↦ W μ (t + τ) ω - W μ t ω
  let g : Fin 3 → ℝ → ℂ := fun μ x ↦
    Complex.exp ((Complex.I * ↑(q μ * Real.sqrt (2 * D))) * (x : ℂ))
  have hlaw : ∀ μ : Fin 3, HasLaw (ΔW μ) (gaussianReal 0 τ) P := by
    intro μ
    have h := (hW.coord μ).hasLaw_sub_of_le (le_self_add : t ≤ t + τ)
    rwa [add_tsub_cancel_left] at h
  have hprod_eq : (fun ω ↦ Complex.exp (-Complex.I * ↑(inner ℝ q
        (brownianParticleTrajectory R₀ D W t ω -
          brownianParticleTrajectory R₀ D W (t + τ) ω)))) =
      fun ω ↦ ∏ μ : Fin 3, g μ (ΔW μ ω) := by
    ext ω
    have hdiff : brownianParticleTrajectory R₀ D W t ω -
        brownianParticleTrajectory R₀ D W (t + τ) ω =
        -(brownianParticleTrajectory R₀ D W (t + τ) ω -
          brownianParticleTrajectory R₀ D W t ω) := by abel
    rw [hdiff, brownianParticleTrajectory_sub, inner_neg_right, inner_smul_right,
      PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hsum : -Complex.I * ↑(-(Real.sqrt (2 * D) * ∑ x : Fin 3, ΔW x ω * q x)) =
        ∑ μ : Fin 3, (Complex.I * ↑(q μ * Real.sqrt (2 * D))) * ↑(ΔW μ ω) := by
      push_cast
      rw [neg_mul_neg, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ ↦ by ring
    change Complex.exp (-Complex.I * ↑(-(Real.sqrt (2 * D) * ∑ x : Fin 3, ΔW x ω * q x))) = _
    rw [hsum, Complex.exp_sum]
  rw [hprod_eq, (hW.iIndepFun_sub t (t + τ)).integral_fun_prod_comp
    (fun μ ↦ (hlaw μ).aemeasurable)
    (fun μ ↦ (by fun_prop : Continuous (g μ)).aestronglyMeasurable)]
  have hcoord : ∀ μ : Fin 3, ∫ ω, g μ (W μ (t + τ) ω - W μ t ω) ∂P =
      (Real.exp (-D * (q μ) ^ 2 * (τ : ℝ)) : ℂ) := fun μ ↦ by
    change complexMGF (ΔW μ) P (Complex.I * ↑(q μ * Real.sqrt (2 * D))) = _
    rw [complexMGF_gaussianReal (hlaw μ), Complex.ofReal_exp]
    congr 1
    have hsq : (Real.sqrt (2 * D)) ^ 2 = 2 * D := Real.sq_sqrt (by positivity)
    push_cast
    calc (Complex.I * ((q μ : ℂ) * (Real.sqrt (2 * D) : ℂ))) * 0 +
          (τ : ℂ) * (Complex.I * ((q μ : ℂ) * (Real.sqrt (2 * D) : ℂ))) ^ 2 / 2
        = (τ : ℂ) * (Complex.I ^ 2) * (q μ : ℂ) ^ 2 *
            (((Real.sqrt (2 * D)) ^ 2 : ℝ) : ℂ) / 2 := by push_cast; ring
      _ = -(D : ℂ) * (q μ : ℂ) ^ 2 * ((τ : ℝ) : ℂ) := by
          rw [Complex.I_sq, hsq]; push_cast; ring
  simp_rw [hcoord]
  rw [← Complex.ofReal_prod, ← Real.exp_sum, diffusiveDecayRate_def, EuclideanSpace.norm_sq_eq]
  congr 2
  have hnorm_sum : (∑ μ : Fin 3, ‖q μ‖ ^ 2) = ∑ μ : Fin 3, (q μ) ^ 2 :=
    Finset.sum_congr rfl fun μ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sum, Fin.sum_univ_three, Fin.sum_univ_three]
  ring

end BrownianSingleMoments

/-! ### 3. Periodic Simulation Box Uniform Measure and Plane-Wave Extinction -/

/-- Uniform probability measure on the periodic cubic simulation box $(0, L_{\mathrm{box}}]^3$. -/
noncomputable def uniformCubeMeasure (L_box : ℝ) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  (Measure.pi fun _ : Fin 3 ↦
    (ENNReal.ofReal L_box)⁻¹ • MeasureTheory.volume.restrict (Set.Ioc 0 L_box)).map
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

theorem uniformCubeMeasure_def (L_box : ℝ) : uniformCubeMeasure L_box =
    (Measure.pi fun _ : Fin 3 ↦
      (ENNReal.ofReal L_box)⁻¹ • MeasureTheory.volume.restrict (Set.Ioc 0 L_box)).map
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) := by
  rfl

private lemma isProbabilityMeasure_scaledIoc {L_box : ℝ} (hL : 0 < L_box) :
    IsProbabilityMeasure
      ((ENNReal.ofReal L_box)⁻¹ • MeasureTheory.volume.restrict (Set.Ioc 0 L_box)) :=
  ⟨by
    rw [smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top]⟩

/-- For `0 < L_box`, `uniformCubeMeasure L_box` is a probability measure on `ℝ^3`. -/
theorem isProbabilityMeasure_uniformCubeMeasure {L_box : ℝ} (hL : 0 < L_box) :
    IsProbabilityMeasure (uniformCubeMeasure L_box) := by
  let _ := isProbabilityMeasure_scaledIoc hL
  rw [uniformCubeMeasure_def]
  exact ⟨by
    rw [Measure.map_apply (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- **Vanishing Plane-Wave Average on Periodic Simulation Box** (`0 < L_box`, `q ≠ 0` on
$2\pi / L_{\mathrm{box}}$ lattice). -/
theorem integral_exp_inner_uniformCubeMeasure {L_box : ℝ} (hL : 0 < L_box)
    {q : EuclideanSpace ℝ (Fin 3)} (hq_ne : q ≠ 0)
    (hq_grid : ∀ μ : Fin 3, ∃ m : ℤ, q μ = (m : ℝ) * (2 * Real.pi / L_box)) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * ↑(inner ℝ q x)) ∂(uniformCubeMeasure L_box) = 0 := by
  let ν₁ : Measure ℝ :=
    (ENNReal.ofReal L_box)⁻¹ • MeasureTheory.volume.restrict (Set.Ioc 0 L_box)
  let _ : IsProbabilityMeasure ν₁ := isProbabilityMeasure_scaledIoc hL
  have hmap : (∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * ↑(inner ℝ q x)) ∂(uniformCubeMeasure L_box)) =
      ∏ μ : Fin 3, ∫ u : ℝ, Complex.exp (-Complex.I * ↑(q μ * u)) ∂ν₁ := by
    rw [uniformCubeMeasure_def,
      integral_map (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.aemeasurable
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
          Complex.exp (-Complex.I * ↑(inner ℝ q x))).aestronglyMeasurable]
    have hprod : (fun y : Fin 3 → ℝ ↦
        Complex.exp (-Complex.I * ↑(inner ℝ q (MeasurableEquiv.toLp 2 (Fin 3 → ℝ) y)))) =
        fun y ↦ ∏ μ : Fin 3, Complex.exp (-Complex.I * ↑(q μ * y μ)) := by
      ext y
      simp only [MeasurableEquiv.toLp_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
      exact Finset.prod_congr rfl fun μ _ ↦ by congr 1; push_cast; ring
    change (∫ y : Fin 3 → ℝ,
      Complex.exp (-Complex.I * ↑(inner ℝ q (MeasurableEquiv.toLp 2 (Fin 3 → ℝ) y)))
      ∂(Measure.pi fun _ : Fin 3 ↦ ν₁)) = _
    rw [hprod,
      integral_fintype_prod_eq_prod (f := fun μ u ↦ Complex.exp (-Complex.I * ↑(q μ * u)))]
  rw [hmap]
  obtain ⟨μ₀, hqμ₀⟩ : ∃ μ : Fin 3, q μ ≠ 0 := by
    by_contra! hall
    exact hq_ne (by ext μ; exact hall μ)
  obtain ⟨m, hm⟩ := hq_grid μ₀
  refine Finset.prod_eq_zero (Finset.mem_univ μ₀) ?_
  dsimp only [ν₁]
  rw [integral_smul_measure, ← intervalIntegral.integral_of_le hL.le]
  let c : ℂ := -Complex.I * (q μ₀ : ℂ)
  have hc_ne : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hqμ₀)
  let F : ℝ → ℂ := fun u ↦ Complex.exp (c * (u : ℂ)) / c
  have hderiv : ∀ u : ℝ, HasDerivAt F (Complex.exp (-Complex.I * ↑(q μ₀ * u))) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) (c * 1) u :=
      (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
    refine (h1.cexp.div_const c).congr_deriv ?_
    rw [mul_one, mul_div_cancel_right₀ _ hc_ne]
    dsimp only [c]
    congr 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
    ((by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp (-Complex.I * ↑(q μ₀ * u))).intervalIntegrable _ _)]
  dsimp only [F]
  have hexp_L : Complex.exp (c * (L_box : ℂ)) = 1 := by
    have harg : c * (L_box : ℂ) = (-m : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp only [c]
      rw [hm]
      have hL_C : (L_box : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      push_cast
      field_simp [hL_C]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I (-m)
  rw [hexp_L, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, smul_zero]

/-- Vanishing plane-wave average on `uniformCubeMeasure L_box` (`0 < L_box`) for every nonzero
wavevector `q ≠ 0` in `reciprocalLattice (cubicLattice L_box)`. -/
theorem integral_exp_inner_uniformCubeMeasure_of_mem_reciprocalLattice {L_box : ℝ} (hL : 0 < L_box)
    {q : EuclideanSpace ℝ (Fin 3)} (hq_ne : q ≠ 0)
    (hq : q ∈ reciprocalLattice (cubicLattice L_box)) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * ↑(inner ℝ q x)) ∂(uniformCubeMeasure L_box) = 0 :=
  integral_exp_inner_uniformCubeMeasure hL hq_ne
    ((mem_reciprocalLattice_cubicLattice_iff hL).mp hq)

/-! ### 4. Many-Body Brownian Intermediate Scattering Functions and Wiener Witness -/

private lemma measurable_brownianEval (D : ℝ) (s : ℝ≥0) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 3) × (Fin 3 → ℝ≥0 → ℝ) ↦
      p.1 + Real.sqrt (2 * D) • WithLp.toLp 2 (fun μ : Fin 3 ↦ p.2 μ s)) :=
  measurable_fst.add (((WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
    (Measurable.of_eval fun μ ↦
      (measurable_pi_apply s).comp ((measurable_pi_apply μ).comp measurable_snd))).const_smul
    (Real.sqrt (2 * D)))

private lemma aemeasurable_brownianParticleTrajectory
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R₀ : Ω → EuclideanSpace ℝ (Fin 3)} (hR₀ : AEMeasurable R₀ P)
    (D : ℝ) {W : Fin 3 → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P) (s : ℝ≥0) :
    AEMeasurable (brownianParticleTrajectory R₀ D W s) P :=
  hR₀.add (((WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp_aemeasurable
    (AEMeasurable.of_eval fun μ ↦ (hW.coord μ).aemeasurable s)).const_smul (Real.sqrt (2 * D)))

private lemma integral_exp_inner_brownianParticleTrajectory_single_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L_box : ℝ} (hL : 0 < L_box) (D : ℝ) {q : EuclideanSpace ℝ (Fin 3)} (hq_ne : q ≠ 0)
    (hq_grid : ∀ μ : Fin 3, ∃ m : ℤ, q μ = (m : ℝ) * (2 * Real.pi / L_box))
    {R₀ : Ω → EuclideanSpace ℝ (Fin 3)} {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hindep_init : IndepFun R₀ (fun ω μ s ↦ W μ s ω) P)
    (hlaw_init : HasLaw R₀ (uniformCubeMeasure L_box) P)
    (hW : IsIndepPreBrownian W P) (t : ℝ≥0) :
    ∫ ω, Complex.exp (-Complex.I * ↑(inner ℝ q (brownianParticleTrajectory R₀ D W t ω))) ∂P =
      0 := by
  let X : Ω → ℂ := fun ω ↦ Complex.exp (-Complex.I * ↑(inner ℝ q (R₀ ω)))
  let Y : Ω → ℂ := fun ω ↦ Complex.exp (-Complex.I * ↑(inner ℝ q
    (Real.sqrt (2 * D) • WithLp.toLp 2 (fun μ : Fin 3 ↦ W μ t ω))))
  have hsplit : (fun ω ↦
      Complex.exp (-Complex.I * ↑(inner ℝ q (brownianParticleTrajectory R₀ D W t ω)))) =
      fun ω ↦ X ω * Y ω := by
    ext ω
    dsimp only [X, Y]
    rw [brownianParticleTrajectory_def, inner_add_right, Complex.ofReal_add, mul_add,
      Complex.exp_add]
  have hmW : Measurable (fun (w : Fin 3 → ℝ≥0 → ℝ) ↦ Complex.exp (-Complex.I * ↑(inner ℝ q
      (Real.sqrt (2 * D) • WithLp.toLp 2 (fun μ : Fin 3 ↦ w μ t))))) :=
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (-Complex.I * ↑(inner ℝ q (Real.sqrt (2 * D) • v)))).measurable.comp
      ((WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
        (Measurable.of_eval fun μ ↦ (measurable_pi_apply t).comp (measurable_pi_apply μ)))
  have hind_XY : IndepFun X Y P := hindep_init.comp
    (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (-Complex.I * ↑(inner ℝ q x))) hmW
  have hX_asm : AEStronglyMeasurable X P :=
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (-Complex.I * ↑(inner ℝ q x))).aestronglyMeasurable.comp_aemeasurable
        hlaw_init.aemeasurable
  have hY_asm : AEStronglyMeasurable Y P :=
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (-Complex.I * ↑(inner ℝ q (Real.sqrt (2 * D) • v)))).aestronglyMeasurable
      |>.comp_aemeasurable ((WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp_aemeasurable
        (AEMeasurable.of_eval fun μ ↦ (hW.coord μ).aemeasurable t))
  have hX_zero : ∫ ω, X ω ∂P = 0 :=
    (hlaw_init.integral_comp
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (-Complex.I * ↑(inner ℝ q x))).aestronglyMeasurable).trans
      (integral_exp_inner_uniformCubeMeasure hL hq_ne hq_grid)
  rw [hsplit, hind_XY.integral_fun_mul_eq_mul_integral hX_asm hY_asm, hX_zero, zero_mul]

section ManyBodyBrownian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
  {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {L_box D : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
  {R₀ : Fin N → Ω → EuclideanSpace ℝ (Fin 3)} {W : Fin N → Fin 3 → ℝ≥0 → Ω → ℝ}

/-- **Many-Body $N$-Atom Periodic-Box Diffusive ISF Theorem**: for `N` mutually independent
Brownian atoms in a periodic cubic box of edge length `0 < L_box` with diffusivity `0 ≤ D`,
initial positions `R₀ i` uniformly distributed on `(0, L_box]^3` independently of their 3D
Brownian motions `W i`, and any nonzero periodic reciprocal-box wavevector `q ≠ 0` with
`∃ j, f j q ≠ 0`, all distinct-atom cross-terms `i ≠ j` vanish and the ensemble intermediate
scattering function equals $\exp(-D\lvert\bm{q}\rvert^2 \tau)$. -/
theorem integral_manyBody_brownian_isf
    (hL : 0 < L_box) (hD : 0 ≤ D) (hq_ne : q ≠ 0)
    (hq_grid : ∀ μ : Fin 3, ∃ m : ℤ, q μ = (m : ℝ) * (2 * Real.pi / L_box))
    (hf : ∃ j : Fin N, f j q ≠ 0)
    (hindep_atoms : iIndepFun (fun i ω ↦ (R₀ i ω, fun μ s ↦ W i μ s ω)) P)
    (hindep_init : ∀ i : Fin N, IndepFun (R₀ i) (fun ω μ s ↦ W i μ s ω) P)
    (hlaw_init : ∀ i : Fin N, HasLaw (R₀ i) (uniformCubeMeasure L_box) P)
    (hW : ∀ i : Fin N, IsIndepPreBrownian (W i) P) (t τ : ℝ≥0) :
    (∫ ω, (∑ i : Fin N, ∑ j : Fin N, (f i q : ℂ) * (f j q : ℂ) *
        Complex.exp (-Complex.I * ↑(inner ℝ q
          (brownianParticleTrajectory (R₀ i) D (W i) t ω -
            brownianParticleTrajectory (R₀ j) D (W j) (t + τ) ω)))) ∂P) /
      (formFactorSqSum f q : ℂ) = (Real.exp (-diffusiveDecayRate D q * (τ : ℝ)) : ℂ) := by
  have ⟨j₀, _⟩ := hf
  have _ : IsProbabilityMeasure P := (hW j₀).isProbabilityMeasure
  let R : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3) :=
    fun i s ω ↦ brownianParticleTrajectory (R₀ i) D (W i) s ω
  have hR_meas : ∀ (i : Fin N) (s : ℝ≥0), AEMeasurable (R i s) P :=
    fun i s ↦ aemeasurable_brownianParticleTrajectory (hlaw_init i).aemeasurable D (hW i) s
  have hpair_int : ∀ i j : Fin N, Integrable (fun ω ↦ (f i q : ℂ) * (f j q : ℂ) *
      Complex.exp (-Complex.I * ↑(inner ℝ q (R i t ω - R j (t + τ) ω)))) P := fun i j ↦ by
    have hasm : AEStronglyMeasurable (fun ω ↦ (f i q : ℂ) * (f j q : ℂ) *
        Complex.exp (-Complex.I * ↑(inner ℝ q (R i t ω - R j (t + τ) ω)))) P :=
      (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ (f i q : ℂ) * (f j q : ℂ) *
        Complex.exp (-Complex.I * ↑(inner ℝ q v))).aestronglyMeasurable.comp_aemeasurable
        ((hR_meas i t).sub (hR_meas j (t + τ)))
    refine Integrable.of_bound hasm (|f i q| * |f j q|) (ae_of_all _ fun ω ↦ ?_)
    have hexp_norm :
        ‖Complex.exp (-Complex.I * ↑(inner ℝ q (R i t ω - R j (t + τ) ω)))‖ = 1 := by
      have harg : -Complex.I * ↑(inner ℝ q (R i t ω - R j (t + τ) ω)) =
          ↑(-inner ℝ q (R i t ω - R j (t + τ) ω)) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hexp_norm, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have hpair_val : ∀ i j : Fin N,
      ∫ ω, Complex.exp (-Complex.I * ↑(inner ℝ q (R i t ω - R j (t + τ) ω))) ∂P =
        if i = j then (Real.exp (-diffusiveDecayRate D q * (τ : ℝ)) : ℂ) else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      exact integral_exp_inner_brownianParticleTrajectory (R₀ i) hD (hW i) t τ q
    · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
      let U : Ω → ℂ := fun ω ↦ Complex.exp (-Complex.I * ↑(inner ℝ q (R i t ω)))
      let V : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * ↑(inner ℝ q (R j (t + τ) ω)))
      have hfac : (fun ω ↦ Complex.exp (-Complex.I * ↑(inner ℝ q (R i t ω - R j (t + τ) ω)))) =
          fun ω ↦ U ω * V ω := by
        ext ω
        dsimp only [U, V]
        rw [← Complex.exp_add, inner_sub_right, Complex.ofReal_sub]
        congr 1
        ring
      have hind_UV : IndepFun U V P := (hindep_atoms.indepFun hij).comp
        ((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦
          Complex.exp (-Complex.I * ↑(inner ℝ q v))).measurable.comp (measurable_brownianEval D t))
        ((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦
          Complex.exp (Complex.I * ↑(inner ℝ q v))).measurable.comp
          (measurable_brownianEval D (t + τ)))
      have hU_asm : AEStronglyMeasurable U P :=
        (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦
          Complex.exp (-Complex.I * ↑(inner ℝ q v))).aestronglyMeasurable.comp_aemeasurable
          (hR_meas i t)
      have hV_asm : AEStronglyMeasurable V P :=
        (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦
          Complex.exp (Complex.I * ↑(inner ℝ q v))).aestronglyMeasurable.comp_aemeasurable
          (hR_meas j (t + τ))
      rw [hfac, hind_UV.integral_fun_mul_eq_mul_integral hU_asm hV_asm,
        integral_exp_inner_brownianParticleTrajectory_single_zero hL D hq_ne hq_grid
          (hindep_init i) (hlaw_init i) (hW i) t, zero_mul]
  change (∫ ω, (∑ i : Fin N, ∑ j : Fin N, (f i q : ℂ) * (f j q : ℂ) *
      Complex.exp (-Complex.I * ↑(inner ℝ q (R i t ω - R j (t + τ) ω)))) ∂P) /
      (formFactorSqSum f q : ℂ) = _
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hpair_int i j]
  have hrow : ∀ i : Fin N, (∫ ω, (∑ j : Fin N, (f i q : ℂ) * (f j q : ℂ) *
        Complex.exp (-Complex.I * ↑(inner ℝ q (R i t ω - R j (t + τ) ω)))) ∂P) =
      (f i q : ℂ) ^ 2 * (Real.exp (-diffusiveDecayRate D q * (τ : ℝ)) : ℂ) := fun i ↦ by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hpair_int i j]
    have hterm : ∀ j : Fin N, (∫ ω, (f i q : ℂ) * (f j q : ℂ) *
          Complex.exp (-Complex.I * ↑(inner ℝ q (R i t ω - R j (t + τ) ω))) ∂P) =
        if i = j then (f i q : ℂ) ^ 2 * (Real.exp (-diffusiveDecayRate D q * (τ : ℝ)) : ℂ)
        else 0 := fun j ↦ by
      rw [integral_const_mul, hpair_val i j]
      by_cases hij : i = j
      · subst hij; simp [sq]
      · simp [hij]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ i)).elim]
  simp_rw [hrow, ← Finset.sum_mul]
  have hsum_sq : (∑ i : Fin N, (f i q : ℂ) ^ 2) = (formFactorSqSum f q : ℂ) := by
    rw [formFactorSqSum_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Complex.ofReal_pow (f i q) 2).symm
  rw [hsum_sq,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (formFactorSqSum_ne_zero_iff.mpr hf))]

/-- **Many-Body Normalized Diffusive ISF**: under the hypotheses of
`integral_manyBody_brownian_isf`, normalizing the ensemble `τ`-lag intermediate scattering function
by its `0`-lag value yields $\hat{F}(\bm{q}, \tau) = \exp(-D\lvert\bm{q}\rvert^2\tau)$. -/
theorem integral_manyBody_brownian_normalized_isf
    (hL : 0 < L_box) (hD : 0 ≤ D) (hq_ne : q ≠ 0)
    (hq_grid : ∀ μ : Fin 3, ∃ m : ℤ, q μ = (m : ℝ) * (2 * Real.pi / L_box))
    (hf : ∃ j : Fin N, f j q ≠ 0)
    (hindep_atoms : iIndepFun (fun i ω ↦ (R₀ i ω, fun μ s ↦ W i μ s ω)) P)
    (hindep_init : ∀ i : Fin N, IndepFun (R₀ i) (fun ω μ s ↦ W i μ s ω) P)
    (hlaw_init : ∀ i : Fin N, HasLaw (R₀ i) (uniformCubeMeasure L_box) P)
    (hW : ∀ i : Fin N, IsIndepPreBrownian (W i) P) (t τ : ℝ≥0) :
    ((∫ ω, (∑ i : Fin N, ∑ j : Fin N, (f i q : ℂ) * (f j q : ℂ) *
        Complex.exp (-Complex.I * ↑(inner ℝ q
          (brownianParticleTrajectory (R₀ i) D (W i) t ω -
            brownianParticleTrajectory (R₀ j) D (W j) (t + τ) ω)))) ∂P) /
      (formFactorSqSum f q : ℂ)) /
    ((∫ ω, (∑ i : Fin N, ∑ j : Fin N, (f i q : ℂ) * (f j q : ℂ) *
        Complex.exp (-Complex.I * ↑(inner ℝ q
          (brownianParticleTrajectory (R₀ i) D (W i) t ω -
            brownianParticleTrajectory (R₀ j) D (W j) (t + 0) ω)))) ∂P) /
      (formFactorSqSum f q : ℂ)) = (Real.exp (-diffusiveDecayRate D q * (τ : ℝ)) : ℂ) := by
  rw [integral_manyBody_brownian_isf hL hD hq_ne hq_grid hf hindep_atoms hindep_init hlaw_init
      hW t τ,
    integral_manyBody_brownian_isf hL hD hq_ne hq_grid hf hindep_atoms hindep_init hlaw_init
      hW t 0]
  simp

/-- Single-species $N$-atom periodic-box diffusive intermediate scattering theorem (`0 < N`). -/
theorem integral_manyBody_brownian_pure_isf (hN : 0 < N)
    (hL : 0 < L_box) (hD : 0 ≤ D) (hq_ne : q ≠ 0)
    (hq_grid : ∀ μ : Fin 3, ∃ m : ℤ, q μ = (m : ℝ) * (2 * Real.pi / L_box))
    (hindep_atoms : iIndepFun (fun i ω ↦ (R₀ i ω, fun μ s ↦ W i μ s ω)) P)
    (hindep_init : ∀ i : Fin N, IndepFun (R₀ i) (fun ω μ s ↦ W i μ s ω) P)
    (hlaw_init : ∀ i : Fin N, HasLaw (R₀ i) (uniformCubeMeasure L_box) P)
    (hW : ∀ i : Fin N, IsIndepPreBrownian (W i) P) (t τ : ℝ≥0) :
    (1 / (N : ℂ)) * (∫ ω, (∑ i : Fin N, ∑ j : Fin N,
        Complex.exp (-Complex.I * ↑(inner ℝ q
          (brownianParticleTrajectory (R₀ i) D (W i) t ω -
            brownianParticleTrajectory (R₀ j) D (W j) (t + τ) ω)))) ∂P) =
      (Real.exp (-diffusiveDecayRate D q * (τ : ℝ)) : ℂ) := by
  let f1 : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ _ ↦ 1
  have hf1 : ∃ j : Fin N, f1 j q ≠ 0 := ⟨⟨0, hN⟩, one_ne_zero⟩
  have hsq : (formFactorSqSum f1 q : ℂ) = (N : ℂ) := by simp [formFactorSqSum_def, f1]
  have hisf := integral_manyBody_brownian_isf (f := f1) hL hD hq_ne hq_grid hf1
    hindep_atoms hindep_init hlaw_init hW t τ
  rw [hsq, div_eq_inv_mul, ← one_div] at hisf
  simpa [f1] using hisf

/-- **Reciprocal-Lattice Many-Body Brownian ISF Theorem**: for any nonzero cubic reciprocal-lattice
wavevector `q ∈ reciprocalLattice (cubicLattice L_box)`, `N` independent 3D Brownian atoms
uniformly initialized in `(0, L_box]^3` have ensemble intermediate scattering function
$\exp(-D\lvert\bm{q}\rvert^2\tau)$. -/
theorem integral_manyBody_brownian_isf_of_mem_reciprocalLattice
    (hL : 0 < L_box) (hD : 0 ≤ D) (hq_ne : q ≠ 0)
    (hq : q ∈ reciprocalLattice (cubicLattice L_box)) (hf : ∃ j : Fin N, f j q ≠ 0)
    (hindep_atoms : iIndepFun (fun i ω ↦ (R₀ i ω, fun μ s ↦ W i μ s ω)) P)
    (hindep_init : ∀ i : Fin N, IndepFun (R₀ i) (fun ω μ s ↦ W i μ s ω) P)
    (hlaw_init : ∀ i : Fin N, HasLaw (R₀ i) (uniformCubeMeasure L_box) P)
    (hW : ∀ i : Fin N, IsIndepPreBrownian (W i) P) (t τ : ℝ≥0) :
    (∫ ω, (∑ i : Fin N, ∑ j : Fin N, (f i q : ℂ) * (f j q : ℂ) *
        Complex.exp (-Complex.I * ↑(inner ℝ q
          (brownianParticleTrajectory (R₀ i) D (W i) t ω -
            brownianParticleTrajectory (R₀ j) D (W j) (t + τ) ω)))) ∂P) /
      (formFactorSqSum f q : ℂ) = (Real.exp (-diffusiveDecayRate D q * (τ : ℝ)) : ℂ) :=
  integral_manyBody_brownian_isf hL hD hq_ne ((mem_reciprocalLattice_cubicLattice_iff hL).mp hq)
    hf hindep_atoms hindep_init hlaw_init hW t τ

/-- Reciprocal-lattice normalized many-body Brownian intermediate scattering formula. -/
theorem integral_manyBody_brownian_normalized_isf_of_mem_reciprocalLattice
    (hL : 0 < L_box) (hD : 0 ≤ D) (hq_ne : q ≠ 0)
    (hq : q ∈ reciprocalLattice (cubicLattice L_box)) (hf : ∃ j : Fin N, f j q ≠ 0)
    (hindep_atoms : iIndepFun (fun i ω ↦ (R₀ i ω, fun μ s ↦ W i μ s ω)) P)
    (hindep_init : ∀ i : Fin N, IndepFun (R₀ i) (fun ω μ s ↦ W i μ s ω) P)
    (hlaw_init : ∀ i : Fin N, HasLaw (R₀ i) (uniformCubeMeasure L_box) P)
    (hW : ∀ i : Fin N, IsIndepPreBrownian (W i) P) (t τ : ℝ≥0) :
    ((∫ ω, (∑ i : Fin N, ∑ j : Fin N, (f i q : ℂ) * (f j q : ℂ) *
        Complex.exp (-Complex.I * ↑(inner ℝ q
          (brownianParticleTrajectory (R₀ i) D (W i) t ω -
            brownianParticleTrajectory (R₀ j) D (W j) (t + τ) ω)))) ∂P) /
      (formFactorSqSum f q : ℂ)) /
    ((∫ ω, (∑ i : Fin N, ∑ j : Fin N, (f i q : ℂ) * (f j q : ℂ) *
        Complex.exp (-Complex.I * ↑(inner ℝ q
          (brownianParticleTrajectory (R₀ i) D (W i) t ω -
            brownianParticleTrajectory (R₀ j) D (W j) (t + 0) ω)))) ∂P) /
      (formFactorSqSum f q : ℂ)) = (Real.exp (-diffusiveDecayRate D q * (τ : ℝ)) : ℂ) :=
  integral_manyBody_brownian_normalized_isf hL hD hq_ne
    ((mem_reciprocalLattice_cubicLattice_iff hL).mp hq) hf hindep_atoms hindep_init hlaw_init
    hW t τ

/-- Single-species reciprocal-lattice many-body Brownian ISF (`0 < N`). -/
theorem integral_manyBody_brownian_pure_isf_of_mem_reciprocalLattice (hN : 0 < N)
    (hL : 0 < L_box) (hD : 0 ≤ D) (hq_ne : q ≠ 0)
    (hq : q ∈ reciprocalLattice (cubicLattice L_box))
    (hindep_atoms : iIndepFun (fun i ω ↦ (R₀ i ω, fun μ s ↦ W i μ s ω)) P)
    (hindep_init : ∀ i : Fin N, IndepFun (R₀ i) (fun ω μ s ↦ W i μ s ω) P)
    (hlaw_init : ∀ i : Fin N, HasLaw (R₀ i) (uniformCubeMeasure L_box) P)
    (hW : ∀ i : Fin N, IsIndepPreBrownian (W i) P) (t τ : ℝ≥0) :
    (1 / (N : ℂ)) * (∫ ω, (∑ i : Fin N, ∑ j : Fin N,
        Complex.exp (-Complex.I * ↑(inner ℝ q
          (brownianParticleTrajectory (R₀ i) D (W i) t ω -
            brownianParticleTrajectory (R₀ j) D (W j) (t + τ) ω)))) ∂P) =
      (Real.exp (-diffusiveDecayRate D q * (τ : ℝ)) : ℂ) :=
  integral_manyBody_brownian_pure_isf hN hL hD hq_ne
    ((mem_reciprocalLattice_cubicLattice_iff hL).mp hq) hindep_atoms hindep_init hlaw_init hW t τ

end ManyBodyBrownian

private lemma iIndepFun_comp_measurePreserving
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {P : Measure Ω} {Q : Measure Ω'} {φ : Ω → Ω'}
    (hmp : MeasurePreserving φ P Q) {g : ∀ i, Ω' → β i}
    (hg : ∀ i, Measurable (g i)) (hind : iIndepFun g Q) :
    iIndepFun (fun i ω ↦ g i (φ ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hsets
  have hpre : (⋂ i ∈ S, (fun ω ↦ g i (φ ω)) ⁻¹' sets i) =
      φ ⁻¹' (⋂ i ∈ S, g i ⁻¹' sets i) := by ext ω; simp
  have hmeas_inter : MeasurableSet (⋂ i ∈ S, g i ⁻¹' sets i) :=
    Finset.measurableSet_biInter S fun i hi ↦ hg i (hsets i hi)
  rw [hpre, hmp.measure_preimage hmeas_inter.nullMeasurableSet, hind S hsets]
  exact Finset.prod_congr rfl fun i hi ↦
    (hmp.measure_preimage (hg i (hsets i hi)).nullMeasurableSet).symm

/-- **Concrete Joint Non-Vacuity Witness on Continuous-Path Wiener Space**: for every `0 < N`,
`0 < L_box`, and `0 < D`, there exists an explicit nontrivial probability space `(Ω, P)` carrying
`N` mutually independent continuous-path 3D Brownian motions `W` (`IsIndepBrownian (W i) P`),
independent uniform periodic-box initial positions `R₀`, a positive Gaussian-sum form factor `f`,
and `q = (2π / L_box, 0, 0) ≠ 0` jointly satisfying `integral_manyBody_brownian_isf` with
`0 < diffusiveDecayRate D q`. -/
theorem exists_manyBody_brownian_wiener_witness
    {N : ℕ} (hN : 0 < N) {L_box D : ℝ} (hL : 0 < L_box) (hD : 0 < D) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (q : EuclideanSpace ℝ (Fin 3))
      (R₀ : Fin N → Ω → EuclideanSpace ℝ (Fin 3)) (W : Fin N → Fin 3 → ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ q = WithLp.toLp 2 ![2 * Real.pi / L_box, 0, 0] ∧ q ≠ 0 ∧
      (∀ μ : Fin 3, ∃ m : ℤ, q μ = (m : ℝ) * (2 * Real.pi / L_box)) ∧
      (∃ j : Fin N, f j q ≠ 0) ∧ 0 < diffusiveDecayRate D q ∧
      iIndepFun (fun i ω ↦ (R₀ i ω, fun μ s ↦ W i μ s ω)) P ∧
      (∀ i : Fin N, IndepFun (R₀ i) (fun ω μ s ↦ W i μ s ω) P) ∧
      (∀ i : Fin N, HasLaw (R₀ i) (uniformCubeMeasure L_box) P) ∧
      (∀ i : Fin N, IsIndepBrownian (W i) P) ∧
      (∀ t τ : ℝ≥0,
        (∫ ω, (∑ i : Fin N, ∑ j : Fin N, (f i q : ℂ) * (f j q : ℂ) *
          Complex.exp (-Complex.I * ↑(inner ℝ q
            (brownianParticleTrajectory (R₀ i) D (W i) t ω -
              brownianParticleTrajectory (R₀ j) D (W j) (t + τ) ω)))) ∂P) /
          (formFactorSqSum f q : ℂ) = (Real.exp (-diffusiveDecayRate D q * (τ : ℝ)) : ℂ)) := by
  let _ : IsProbabilityMeasure (uniformCubeMeasure L_box) :=
    isProbabilityMeasure_uniformCubeMeasure hL
  let AtomSpace : Type := EuclideanSpace ℝ (Fin 3) × (Fin 3 → ℕ → C(unitInterval, ℝ))
  let μAtom : Measure AtomSpace := (uniformCubeMeasure L_box).prod (piGluedWienerMeasure (Fin 3))
  let Ω : Type := Fin N → AtomSpace
  let P : Measure Ω := Measure.pi (fun _ : Fin N ↦ μAtom)
  let R₀ : Fin N → Ω → EuclideanSpace ℝ (Fin 3) := fun i ω ↦ (ω i).1
  let W : Fin N → Fin 3 → ℝ≥0 → Ω → ℝ := fun i μ s ω ↦ piGluedWienerProcess (Fin 3) μ s (ω i).2
  let f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun _ ↦ gaussianSumFormFactor (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 1) 1
  let q : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2 * Real.pi / L_box, 0, 0]
  have hnt : Nontrivial Ω := ⟨fun _ ↦ (0, 0), fun _ ↦ (WithLp.toLp 2 ![1, 0, 0], 0), fun heq ↦ by
    have h0 := congrArg (fun (x : AtomSpace) ↦ x.1 (0 : Fin 3)) (congrFun heq ⟨0, hN⟩)
    simp at h0⟩
  have hq_ne : q ≠ 0 := fun h0 ↦
    (by positivity : 0 < 2 * Real.pi / L_box).ne' (by change q 0 = 0; rw [h0]; rfl)
  have hq_grid : ∀ μ : Fin 3, ∃ m : ℤ, q μ = (m : ℝ) * (2 * Real.pi / L_box) := fun μ ↦ by
    fin_cases μ
    · exact ⟨1, by simp [q]⟩
    · exact ⟨0, by simp [q]⟩
    · exact ⟨0, by simp [q]⟩
  have hf_pos : ∃ j : Fin N, f j q ≠ 0 := ⟨⟨0, hN⟩,
    (gaussianSumFormFactor_pos (fun _ : Fin 1 ↦ (1 : ℝ)) one_pos (fun _ ↦ zero_le_one) q).ne'⟩
  have hm_wiener : Measurable (fun (w : Fin 3 → ℕ → C(unitInterval, ℝ)) (μ : Fin 3) (s : ℝ≥0) ↦
      piGluedWienerProcess (Fin 3) μ s w) :=
    Measurable.of_eval fun μ ↦ Measurable.of_eval fun s ↦
      (measurable_gluedWienerProcess s).comp (measurable_pi_apply μ)
  have hindep_atoms : iIndepFun (fun i ω ↦ (R₀ i ω, fun μ s ↦ W i μ s ω)) P :=
    (iIndepFun_pi fun _ : Fin N ↦ aemeasurable_id).comp
      (fun _ (a : AtomSpace) ↦ (a.1, fun μ s ↦ piGluedWienerProcess (Fin 3) μ s a.2))
      (fun _ ↦ measurable_fst.prodMk (hm_wiener.comp measurable_snd))
  have hindep_init : ∀ i : Fin N, IndepFun (R₀ i) (fun ω μ s ↦ W i μ s ω) P := fun i ↦ by
    have hmp_eval : MeasurePreserving (Function.eval i) P μAtom :=
      measurePreserving_eval (fun _ : Fin N ↦ μAtom) i
    have hind_prod : IndepFun (Prod.fst : AtomSpace → EuclideanSpace ℝ (Fin 3))
        (Prod.snd : AtomSpace → (Fin 3 → ℕ → C(unitInterval, ℝ))) μAtom := by
      refine (indepFun_iff_map_prod_eq_prod_map_map
        measurable_fst.aemeasurable measurable_snd.aemeasurable).mpr ?_
      change μAtom.map id = (μAtom.map Prod.fst).prod (μAtom.map Prod.snd)
      rw [Measure.map_id,
        (measurePreserving_fst (μ := uniformCubeMeasure L_box)
          (ν := piGluedWienerMeasure (Fin 3))).map_eq,
        (measurePreserving_snd (μ := uniformCubeMeasure L_box)
          (ν := piGluedWienerMeasure (Fin 3))).map_eq]
    have hind_pull : IndepFun (R₀ i) (fun ω : Ω ↦ (ω i).2) P := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind_prod ⊢
      intro s₁ s₂ hs₁ hs₂
      have hpre : R₀ i ⁻¹' s₁ ∩ (fun ω : Ω ↦ (ω i).2) ⁻¹' s₂ =
          Function.eval i ⁻¹' (Prod.fst ⁻¹' s₁ ∩ Prod.snd ⁻¹' s₂) := rfl
      rw [hpre,
        hmp_eval.measure_preimage
          ((measurable_fst hs₁).inter (measurable_snd hs₂)).nullMeasurableSet,
        hind_prod s₁ s₂ hs₁ hs₂,
        ← hmp_eval.measure_preimage (measurable_fst hs₁).nullMeasurableSet,
        ← hmp_eval.measure_preimage (measurable_snd hs₂).nullMeasurableSet]
      rfl
    exact hind_pull.comp measurable_id hm_wiener
  have hlaw_init : ∀ i : Fin N, HasLaw (R₀ i) (uniformCubeMeasure L_box) P := fun i ↦
    ((measurePreserving_fst (μ := uniformCubeMeasure L_box)
      (ν := piGluedWienerMeasure (Fin 3))).comp
      (measurePreserving_eval (fun _ : Fin N ↦ μAtom) i)).hasLaw
  have hW_bm : ∀ i : Fin N, IsIndepBrownian (W i) P := fun i ↦ by
    have hmp_snd : MeasurePreserving (fun ω : Ω ↦ (ω i).2) P (piGluedWienerMeasure (Fin 3)) :=
      (measurePreserving_snd (μ := uniformCubeMeasure L_box)
        (ν := piGluedWienerMeasure (Fin 3))).comp
        (measurePreserving_eval (fun _ : Fin N ↦ μAtom) i)
    have hbase := isIndepBrownian_piGluedWienerProcess (Fin 3)
    refine ⟨⟨inferInstance,
      fun μ ↦ ⟨fun I ↦ ((hbase.toIsIndepPreBrownian.coord μ).hasLaw I).comp hmp_snd.hasLaw⟩,
      iIndepFun_comp_measurePreserving hmp_snd
        (fun μ ↦ Measurable.of_eval fun s ↦
          (measurable_gluedWienerProcess s).comp (measurable_pi_apply μ))
        hbase.toIsIndepPreBrownian.iIndepFun⟩,
      fun μ ↦ Eventually.of_forall fun ω ↦ continuous_gluedWienerProcess ((ω i).2 μ)⟩
  exact ⟨Ω, inferInstance, hnt, P, f, q, R₀, W, inferInstance, rfl, hq_ne, hq_grid, hf_pos,
    diffusiveDecayRate_pos hD hq_ne, hindep_atoms, hindep_init, hlaw_init, hW_bm, fun t τ ↦
    integral_manyBody_brownian_isf hL hD.le hq_ne hq_grid hf_pos hindep_atoms hindep_init
      hlaw_init (fun i ↦ (hW_bm i).toIsIndepPreBrownian) t τ⟩

end Papers.arxiv_2204_13241
