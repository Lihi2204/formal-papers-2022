module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Li, Hao Cheng, Xiaoxiao Geng, "An
   inverse random source problem for the Helium production-diffusion equation driven by a
   fractional Brownian motion", arXiv:2206.02359, https://arxiv.org/abs/2206.02359. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.InnerProductSpace.WeightedOrthogonalBasis
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Radial weighted `L²` space and spherical Dirichlet eigenbasis

This module formalizes the weighted radial Hilbert space `L²((0, R₀]; r² dr)` and the radial
Dirichlet eigenbasis of the spherical Laplacian on a ball of radius `R₀ > 0` for the Helium
production-diffusion inverse random source problem.

## Main declarations

* `Papers.arxiv_2206_02359.radialMeasure`: the weighted Lebesgue measure `r² dr` on `(0, R₀]`.
* `Papers.arxiv_2206_02359.RadialL2`: the weighted Hilbert space `Lp ℝ 2 (radialMeasure R₀)`.
* `Papers.arxiv_2206_02359.inner_radialL2_eq_integral`,
  `Papers.arxiv_2206_02359.norm_radialL2_sq_eq_integral`: inner product and squared norm formulas.
* `Papers.arxiv_2206_02359.eigenvalue`, `Papers.arxiv_2206_02359.eigenfun`: Dirichlet
  eigenvalues `((n + 1) π / R₀)²` and normalized eigenfunctions
  `√(2 / R₀) sin ((n + 1) π r / R₀) / r`.
* `Papers.arxiv_2206_02359.radial_laplacian_eigenfun`: verification that `eigenfun R₀ n` solves
  `ω''(r) + (2 / r) ω'(r) = -λₙ ω(r)` on `(0, ∞)`.
* `Papers.arxiv_2206_02359.radialHilbertBasis`: orthonormal `HilbertBasis ℕ ℝ (RadialL2 R₀)`.
* `Papers.arxiv_2206_02359.radialCoeff`, `Papers.arxiv_2206_02359.tsum_radialCoeff_sq`:
  Fourier–Bessel expansion coefficients and Parseval's identity.
* `Papers.arxiv_2206_02359.ae_eq_or_neg_of_radialCoeff_mul_eq`,
  `Papers.arxiv_2206_02359.ae_abs_eq_of_radialCoeff_mul_eq`: recovery of a radial source profile
  up to sign from pairwise coefficient products `gₘ gₙ`.

## Source correspondence

* Section 2, weighted inner product and norm on `L²([0, R₀]; r²)`.
* Section 2, radial eigenvalues `λₙ` and normalized spherical eigenfunctions `ωₙ`.
* Section 1, radial spherical Laplacian eigenvalue relation `ω'' + (2 / r) ω' = -λₙ ω`.
* Section 3, Parseval identity for radial expansion coefficients.
* Section 4, uniqueness of `g` up to sign from pairwise products `gₘ gₙ`.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2206_02359

/-! ### Weighted radial measure and `L²` space -/

/-- The radial weighted Lebesgue measure `r² dr` on `(0, R₀]`. -/
public noncomputable abbrev radialMeasure (R₀ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioc 0 R₀)).withDensity (fun r ↦ ENNReal.ofReal (r ^ 2))

public instance instIsFiniteMeasureRadialMeasure (R₀ : ℝ) :
    IsFiniteMeasure (radialMeasure R₀) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hbound : ∀ᵐ r ∂volume.restrict (Set.Ioc 0 R₀),
      ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal ((max R₀ 0) ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    · exact hr.1.le
    · exact hr.2.trans (le_max_left R₀ 0)
  exact (lintegral_mono_ae hbound).trans_lt <| by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private lemma radialMeasure_ac_volume (R₀ : ℝ) :
    radialMeasure R₀ ≪ volume.restrict (Set.Ioc 0 R₀) :=
  withDensity_absolutelyContinuous _ _

private lemma volume_ac_radialMeasure (R₀ : ℝ) :
    volume.restrict (Set.Ioc 0 R₀) ≪ radialMeasure R₀ := by
  refine absolutelyContinuous_withDensity_ofReal (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact sq_pos_of_pos hr.1

/-- The weighted radial Hilbert space `L²((0, R₀]; r² dr)`. -/
public abbrev RadialL2 (R₀ : ℝ) : Type :=
  Lp ℝ 2 (radialMeasure R₀)

/-- Inner product in `RadialL2 R₀`: `⟪φ, ψ⟫_ℝ = ∫ r in Set.Ioc 0 R₀, r ^ 2 * φ r * ψ r`. -/
public theorem inner_radialL2_eq_integral (R₀ : ℝ) (φ ψ : RadialL2 R₀) :
    ⟪φ, ψ⟫_ℝ = ∫ r in Set.Ioc 0 R₀, r ^ 2 * φ r * ψ r := by
  rw [MeasureTheory.L2.inner_def]
  rw [integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sq_nonneg r), smul_eq_mul, RCLike.inner_apply, conj_trivial]
  ring

/-- Squared norm in `RadialL2 R₀`: `‖φ‖ ^ 2 = ∫ r in Set.Ioc 0 R₀, r ^ 2 * |φ r| ^ 2`. -/
public theorem norm_radialL2_sq_eq_integral (R₀ : ℝ) (φ : RadialL2 R₀) :
    ‖φ‖ ^ 2 = ∫ r in Set.Ioc 0 R₀, r ^ 2 * |φ r| ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_radialL2_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [sq_abs]
  ring

/-! ### Radial Dirichlet eigenvalues and eigenfunctions -/

/-- The `n`-th positive radial Dirichlet eigenvalue `((n + 1) π / R₀)²` on `(0, R₀)`. -/
public noncomputable def eigenvalue (R₀ : ℝ) (n : ℕ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) * Real.pi / R₀) ^ 2

/-- Every radial Dirichlet eigenvalue is strictly positive when `0 < R₀`. -/
public theorem eigenvalue_pos {R₀ : ℝ} (hR₀ : 0 < R₀) (n : ℕ) :
    0 < eigenvalue R₀ n := by
  unfold eigenvalue
  positivity

/-- The radial Dirichlet eigenvalues are strictly increasing in the mode index when `0 < R₀`. -/
public theorem strictMono_eigenvalue {R₀ : ℝ} (hR₀ : 0 < R₀) :
    StrictMono (eigenvalue R₀) := by
  intro m n hmn
  unfold eigenvalue
  gcongr

/-- The radial Dirichlet eigenvalues tend to `+∞` as `n → ∞` when `0 < R₀`. -/
public theorem tendsto_eigenvalue_atTop {R₀ : ℝ} (hR₀ : 0 < R₀) :
    Filter.Tendsto (eigenvalue R₀) Filter.atTop Filter.atTop := by
  have hlin : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * Real.pi / R₀)
      Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      simpa [Nat.cast_add] using
        Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    exact (h1.atTop_mul_const Real.pi_pos).atTop_div_const hR₀
  exact (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin

/-- The `n`-th normalized radial Dirichlet eigenfunction
`√(2 / R₀) * sin ((n + 1) π r / R₀) / r`. -/
public noncomputable def eigenfun (R₀ : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  Real.sqrt (2 / R₀) * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * r / R₀) / r

/-- Every radial eigenfunction vanishes at the outer boundary `r = R₀` when `0 < R₀`. -/
public theorem eigenfun_right {R₀ : ℝ} (hR₀ : 0 < R₀) (n : ℕ) :
    eigenfun R₀ n R₀ = 0 := by
  unfold eigenfun
  rw [mul_div_cancel_right₀ _ hR₀.ne', Real.sin_nat_mul_pi, mul_zero, zero_div]

/-- Uniform bound `|ωₙ(r)| ≤ √(2 / R₀) * ((n + 1) π / R₀)` for `0 < r`. -/
public theorem abs_eigenfun_le (R₀ : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    |eigenfun R₀ n r| ≤ Real.sqrt (2 / R₀) * (((n + 1 : ℕ) : ℝ) * Real.pi / R₀) := by
  unfold eigenfun
  set k : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / R₀
  have harg : ((n + 1 : ℕ) : ℝ) * Real.pi * r / R₀ = k * r := by
    simp only [k]
    ring
  rw [harg, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hr]
  rcases le_or_gt R₀ 0 with hR₀ | hR₀
  · have hdiv : 2 / R₀ ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hR₀
    simp [Real.sqrt_eq_zero'.mpr hdiv]
  · have hk : 0 ≤ k := by
      simp only [k]
      positivity
    have hsin : |Real.sin (k * r)| ≤ k * r := by
      calc |Real.sin (k * r)| ≤ |k * r| := Real.abs_sin_le_abs
        _ = k * r := abs_of_pos (mul_pos (by simp only [k]; positivity) hr)
    calc Real.sqrt (2 / R₀) * |Real.sin (k * r)| / r
        ≤ Real.sqrt (2 / R₀) * (k * r) / r := by gcongr
      _ = Real.sqrt (2 / R₀) * k := by field_simp [hr.ne']

private lemma hasDerivAt_eigenfun (R₀ : ℝ) (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (eigenfun R₀ n)
      (Real.sqrt (2 / R₀) *
        ((((n + 1 : ℕ) : ℝ) * Real.pi / R₀) * x *
            Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi / R₀ * x) -
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi / R₀ * x)) / x ^ 2) x := by
  set C : ℝ := Real.sqrt (2 / R₀)
  set k : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / R₀
  have heq : eigenfun R₀ n = fun y ↦ C * Real.sin (k * y) / y := by
    ext y
    simp only [eigenfun, C, k]
    congr 3
    ring
  rw [heq]
  have hmul : HasDerivAt (fun y ↦ k * y) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have hsin : HasDerivAt (fun y ↦ C * Real.sin (k * y)) (C * (Real.cos (k * x) * k)) x :=
    ((Real.hasDerivAt_sin (k * x)).comp x hmul).const_mul C
  have hdiv := hsin.div (hasDerivAt_id x) hx
  change HasDerivAt (fun y ↦ C * Real.sin (k * y) / y) _ x at hdiv
  convert hdiv using 1
  simp only [id_eq]
  field_simp [hx]

/-- Each `eigenfun R₀ n` solves the radial spherical Laplacian eigenvalue equation
`ω''(r) + (2 / r) ω'(r) = -λₙ ω(r)` on `(0, ∞)`. -/
public theorem radial_laplacian_eigenfun (R₀ : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (eigenfun R₀ n)) r + (2 / r) * deriv (eigenfun R₀ n) r =
      -eigenvalue R₀ n * eigenfun R₀ n r := by
  set C : ℝ := Real.sqrt (2 / R₀)
  set k : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / R₀
  let g₁ : ℝ → ℝ := fun x ↦ C * (k * x * Real.cos (k * x) - Real.sin (k * x)) / x ^ 2
  have hg₁_eq : ∀ {x : ℝ}, x ≠ 0 → deriv (eigenfun R₀ n) x = g₁ x := fun hx ↦
    (hasDerivAt_eigenfun R₀ n hx).deriv
  have hev : deriv (eigenfun R₀ n) =ᶠ[nhds r] g₁ := by
    filter_upwards [isOpen_ne.mem_nhds hr.ne'] with x hx
    exact hg₁_eq hx
  have hmul : HasDerivAt (fun x ↦ k * x) k r := by
    simpa using (hasDerivAt_id r).const_mul k
  have hcos_kx : HasDerivAt (fun x ↦ Real.cos (k * x)) (-Real.sin (k * r) * k) r :=
    (Real.hasDerivAt_cos (k * r)).comp r hmul
  have hcos : HasDerivAt (fun x ↦ k * x * Real.cos (k * x))
      (k * Real.cos (k * r) + k * r * (-Real.sin (k * r) * k)) r :=
    hmul.mul hcos_kx
  have hsin : HasDerivAt (fun x ↦ Real.sin (k * x)) (Real.cos (k * r) * k) r :=
    (Real.hasDerivAt_sin (k * r)).comp r hmul
  have hnum : HasDerivAt (fun x ↦ C * (k * x * Real.cos (k * x) - Real.sin (k * x)))
      (C * (k * Real.cos (k * r) + k * r * (-Real.sin (k * r) * k) -
        Real.cos (k * r) * k)) r :=
    (hcos.sub hsin).const_mul C
  have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hg₁_deriv : HasDerivAt g₁
      ((C * (k * Real.cos (k * r) + k * r * (-Real.sin (k * r) * k) -
          Real.cos (k * r) * k) * r ^ 2 -
        C * (k * r * Real.cos (k * r) - Real.sin (k * r)) * (2 * r)) / (r ^ 2) ^ 2) r :=
    hnum.div hden (pow_ne_zero 2 hr.ne')
  rw [hev.deriv_eq, hg₁_deriv.deriv, hg₁_eq hr.ne']
  have heig_val : eigenvalue R₀ n = k ^ 2 := rfl
  have heig_fun : eigenfun R₀ n r = C * Real.sin (k * r) / r := by
    simp only [eigenfun, C, k]
    congr 3
    ring
  rw [heig_val, heig_fun]
  simp only [g₁]
  field_simp [hr.ne']
  ring

/-! ### Orthonormal Hilbert basis of `RadialL2 R₀` -/

private noncomputable def bareRadialFun (R₀ : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * r / R₀) / r

private lemma bareRadialFun_div_sqrt_eq_eigenfun (R₀ : ℝ) (n : ℕ) (r : ℝ) :
    bareRadialFun R₀ n r / Real.sqrt (R₀ / 2) = eigenfun R₀ n r := by
  unfold bareRadialFun eigenfun
  rw [div_eq_mul_inv, ← Real.sqrt_inv, inv_div]
  ring

/-- Every radial eigenfunction belongs to `L²((0, R₀]; r² dr)`. -/
public theorem memLp_eigenfun (R₀ : ℝ) (n : ℕ) :
    MemLp (eigenfun R₀ n) 2 (radialMeasure R₀) := by
  have hmeas : Measurable (eigenfun R₀ n) := by
    unfold eigenfun
    exact (measurable_const.mul
      (Real.measurable_sin.comp ((measurable_const.mul measurable_id).div_const R₀))).div
      measurable_id
  refine MemLp.of_bound hmeas.aestronglyMeasurable
    (Real.sqrt (2 / R₀) * (((n + 1 : ℕ) : ℝ) * Real.pi / R₀)) ?_
  have hae : ∀ᵐ r ∂radialMeasure R₀, r ∈ Set.Ioc 0 R₀ :=
    (ae_restrict_mem measurableSet_Ioc).filter_mono (radialMeasure_ac_volume R₀).ae_le
  filter_upwards [hae] with r hr
  rw [Real.norm_eq_abs]
  exact abs_eigenfun_le R₀ n hr.1

private lemma memLp_bareRadialFun_normalized (R₀ : ℝ) (n : ℕ) :
    MemLp (fun r ↦ (algebraMap ℝ ℝ) (bareRadialFun R₀ n r / Real.sqrt (R₀ / 2))) 2
      ((volume.restrict (Set.Ioc 0 R₀)).withDensity (fun r ↦ ENNReal.ofReal (r ^ 2))) := by
  have h := memLp_eigenfun R₀ n
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, bareRadialFun_div_sqrt_eq_eigenfun] using h

private noncomputable def bareNormalizedRadial (R₀ : ℝ) (n : ℕ) : RadialL2 R₀ :=
  TauCeti.bareNormalizedLp (𝕜 := ℝ) (bareRadialFun R₀) (fun r ↦ r ^ 2)
    (fun _ ↦ R₀ / 2) (memLp_bareRadialFun_normalized R₀) n

private lemma integral_bareRadialFun_orth {R₀ : ℝ} (hR₀ : 0 < R₀) (m n : ℕ) :
    (∫ r in Set.Ioc 0 R₀, bareRadialFun R₀ m r * bareRadialFun R₀ n r * r ^ 2) =
      if m = n then R₀ / 2 else 0 := by
  have hcongr : (∫ r in Set.Ioc 0 R₀, bareRadialFun R₀ m r * bareRadialFun R₀ n r * r ^ 2) =
      ∫ r in Set.Ioc 0 R₀,
        Real.sin (((m : ℝ) + 1) * ((Real.pi / R₀) * r)) *
          Real.sin (((n : ℝ) + 1) * ((Real.pi / R₀) * r)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hr0 : r ≠ 0 := (Set.mem_Ioc.mp hr).1.ne'
    simp only [bareRadialFun, Nat.cast_add, Nat.cast_one]
    field_simp [hr0, hR₀.ne']
  rw [hcongr, ← intervalIntegral.integral_of_le hR₀.le,
    intervalIntegral.integral_comp_mul_left
      (fun θ ↦ Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ))
      (div_ne_zero Real.pi_pos.ne' hR₀.ne'),
    mul_zero, div_mul_cancel₀ _ hR₀.ne', TauCeti.integral_sin_succ_mul_sin_succ]
  split_ifs
  · rw [smul_eq_mul]
    field_simp [Real.pi_pos.ne']
  · simp

private lemma radial_basis_complete {R₀ : ℝ} (hR₀ : 0 < R₀) :
    (Submodule.span ℝ
      (Set.range (TauCeti.bareNormalizedLp (𝕜 := ℝ) (bareRadialFun R₀) (fun r ↦ r ^ 2)
        (fun _ ↦ R₀ / 2) (memLp_bareRadialFun_normalized R₀))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  have hwpos : ∀ᵐ r ∂volume.restrict (Set.Ioc 0 R₀), (0 : ℝ) < r ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact sq_pos_of_pos hr.1
  let ψ : Lp ℝ 2 (volume.restrict (Set.Ioc 0 R₀)) :=
    TauCeti.weightL2Isometry ℝ (volume.restrict (Set.Ioc 0 R₀)) (fun r ↦ r ^ 2) hwpos
      (by fun_prop) φ
  have hψ_ae : (fun r ↦ r * φ r) =ᵐ[volume.restrict (Set.Ioc 0 R₀)] ⇑ψ := by
    filter_upwards [TauCeti.coeFn_weightL2Isometry ℝ (volume.restrict (Set.Ioc 0 R₀))
        (fun r ↦ r ^ 2) hwpos (by fun_prop) φ,
      ae_restrict_mem measurableSet_Ioc] with r hr hmem
    rw [hr, smul_eq_mul, Real.sqrt_sq hmem.1.le]
  have hmem_g : MemLp (fun r ↦ r * φ r) 2 (volume.restrict (Set.Ioc 0 R₀)) :=
    (Lp.memLp ψ).ae_eq hψ_ae.symm
  let φ_rad : RadialL2 R₀ := φ
  have horth_sin : ∀ k : ℕ, 0 < k →
      ∫ r in (0 : ℝ)..R₀, (r * φ r) * Real.sin (k * Real.pi * (r - 0) / (R₀ - 0)) = 0 := by
    intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hinner0 : ⟪bareNormalizedRadial R₀ n, φ_rad⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ φ).mp hφ _ (Submodule.subset_span ⟨n, rfl⟩)
    have hint_norm : ∫ r in Set.Ioc 0 R₀,
        r ^ 2 * (bareRadialFun R₀ n r / Real.sqrt (R₀ / 2)) * φ_rad r = 0 := by
      have hinner_eq := inner_radialL2_eq_integral R₀ (bareNormalizedRadial R₀ n) φ_rad
      rw [hinner0] at hinner_eq
      suffices h : ∫ r in Set.Ioc 0 R₀,
          r ^ 2 * (bareRadialFun R₀ n r / Real.sqrt (R₀ / 2)) * φ_rad r =
          ∫ r in Set.Ioc 0 R₀, r ^ 2 * (bareNormalizedRadial R₀ n : ℝ → ℝ) r * φ_rad r from
        h.trans hinner_eq.symm
      have hae : ⇑(bareNormalizedRadial R₀ n) =ᵐ[radialMeasure R₀]
          fun r ↦ bareRadialFun R₀ n r / Real.sqrt (R₀ / 2) := by
        have h1 := TauCeti.coeFn_bareNormalizedLp (𝕜 := ℝ) (bareRadialFun R₀)
          (fun r ↦ r ^ 2) (fun _ ↦ R₀ / 2) (memLp_bareRadialFun_normalized R₀) n
        filter_upwards [h1] with r hr
        dsimp only [bareNormalizedRadial]
        rw [hr, Algebra.algebraMap_self, RingHom.id_apply]
      refine integral_congr_ae ?_
      filter_upwards [hae.filter_mono (volume_ac_radialMeasure R₀).ae_le] with r hr
      rw [hr]
    have hsqrt_pos : 0 < Real.sqrt (R₀ / 2) := Real.sqrt_pos.mpr (half_pos hR₀)
    have hint_bare : ∫ r in Set.Ioc 0 R₀, r ^ 2 * bareRadialFun R₀ n r * φ_rad r = 0 := by
      have hconst : (Real.sqrt (R₀ / 2))⁻¹ *
          ∫ r in Set.Ioc 0 R₀, r ^ 2 * bareRadialFun R₀ n r * φ_rad r =
            ∫ r in Set.Ioc 0 R₀, r ^ 2 * (bareRadialFun R₀ n r / Real.sqrt (R₀ / 2)) * φ_rad r := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
        ring
      have hmul : (Real.sqrt (R₀ / 2))⁻¹ *
          ∫ r in Set.Ioc 0 R₀, r ^ 2 * bareRadialFun R₀ n r * φ_rad r = 0 :=
        hconst.trans hint_norm
      exact (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hsqrt_pos.ne')
    have hcongr_k : ∫ r in Set.Ioc 0 R₀,
        (r * φ r) * Real.sin (↑n.succ * Real.pi * (r - 0) / (R₀ - 0)) =
          ∫ r in Set.Ioc 0 R₀, r ^ 2 * bareRadialFun R₀ n r * φ_rad r := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hr0 : r ≠ 0 := (Set.mem_Ioc.mp hr).1.ne'
      change (r * φ_rad r) * Real.sin (↑n.succ * Real.pi * (r - 0) / (R₀ - 0)) =
        r ^ 2 * bareRadialFun R₀ n r * φ_rad r
      simp only [bareRadialFun, sub_zero]
      field_simp [hr0]
    rw [intervalIntegral.integral_of_le hR₀.le, hcongr_k, hint_bare]
  have hg_zero : (fun r ↦ r * φ r) =ᵐ[volume.restrict (Set.Ioc 0 R₀)] 0 :=
    TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero (hmem_g.integrable one_le_two) horth_sin
  have hφ_vol : (φ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 R₀)] 0 := by
    filter_upwards [hg_zero, ae_restrict_mem measurableSet_Ioc] with r hr hmem
    simp only [Pi.zero_apply, mul_eq_zero] at hr
    exact hr.resolve_left hmem.1.ne'
  refine Lp.ext ?_
  filter_upwards [hφ_vol.filter_mono (radialMeasure_ac_volume R₀).ae_le,
    Lp.coeFn_zero ℝ 2 (radialMeasure R₀)] with r hr h0
  exact hr.trans h0.symm

/-- The orthonormal Hilbert basis `{ωₙ}_{n ∈ ℕ}` of `RadialL2 R₀` for `0 < R₀`. -/
public noncomputable def radialHilbertBasis {R₀ : ℝ} (hR₀ : 0 < R₀) :
    HilbertBasis ℕ ℝ (RadialL2 R₀) :=
  TauCeti.hilbertBasisOfWeightedMeasure (𝕜 := ℝ) (bareRadialFun R₀) (fun r ↦ r ^ 2)
    (fun _ ↦ R₀ / 2)
    (Filter.Eventually.of_forall fun r ↦ sq_nonneg r)
    (by fun_prop)
    (fun _ ↦ half_pos hR₀)
    (integral_bareRadialFun_orth hR₀)
    (memLp_bareRadialFun_normalized R₀)
    (radial_basis_complete hR₀)

/-- The `n`-th basis vector of `radialHilbertBasis hR₀` is represented almost everywhere by
`eigenfun R₀ n`. -/
public theorem coeFn_radialHilbertBasis {R₀ : ℝ} (hR₀ : 0 < R₀) (n : ℕ) :
    ⇑(radialHilbertBasis hR₀ n) =ᵐ[radialMeasure R₀] eigenfun R₀ n := by
  have hcoe : (radialHilbertBasis hR₀ : ℕ → RadialL2 R₀) = bareNormalizedRadial R₀ :=
    TauCeti.coe_hilbertBasisOfWeightedMeasure _ _ _ _ _ _ _ _ _
  have hn : radialHilbertBasis hR₀ n = bareNormalizedRadial R₀ n := congrFun hcoe n
  rw [hn]
  have hae := TauCeti.coeFn_bareNormalizedLp (𝕜 := ℝ) (bareRadialFun R₀) (fun r ↦ r ^ 2)
    (fun _ ↦ R₀ / 2) (memLp_bareRadialFun_normalized R₀) n
  filter_upwards [hae] with r hr
  dsimp only [bareNormalizedRadial, Algebra.algebraMap_self, RingHom.id_apply] at hr ⊢
  rw [hr, bareRadialFun_div_sqrt_eq_eigenfun]

/-- The `n`-th radial Fourier–Bessel expansion coefficient `⟪ωₙ, φ⟫` of `φ : RadialL2 R₀`. -/
public noncomputable def radialCoeff {R₀ : ℝ} (hR₀ : 0 < R₀) (φ : RadialL2 R₀) (n : ℕ) : ℝ :=
  ⟪radialHilbertBasis hR₀ n, φ⟫_ℝ

/-- Integral formula for the `n`-th radial expansion coefficient:
`radialCoeff hR₀ φ n = ∫ r in Set.Ioc 0 R₀, r ^ 2 * φ r * eigenfun R₀ n r`. -/
public theorem radialCoeff_eq_integral {R₀ : ℝ} (hR₀ : 0 < R₀) (φ : RadialL2 R₀) (n : ℕ) :
    radialCoeff hR₀ φ n = ∫ r in Set.Ioc 0 R₀, r ^ 2 * φ r * eigenfun R₀ n r := by
  rw [radialCoeff, inner_radialL2_eq_integral]
  refine integral_congr_ae ?_
  have hae := (coeFn_radialHilbertBasis hR₀ n).filter_mono (volume_ac_radialMeasure R₀).ae_le
  filter_upwards [hae] with r hr
  rw [hr]
  ring

/-- Parseval's identity in `RadialL2 R₀`: `∑' n, radialCoeff hR₀ φ n ^ 2 = ‖φ‖ ^ 2`. -/
public theorem tsum_radialCoeff_sq {R₀ : ℝ} (hR₀ : 0 < R₀) (φ : RadialL2 R₀) :
    ∑' n, radialCoeff hR₀ φ n ^ 2 = ‖φ‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hlp := lp.norm_rpow_eq_tsum hp ((radialHilbertBasis hR₀).repr φ)
  rw [(radialHilbertBasis hR₀).repr.norm_map φ] at hlp
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
    HilbertBasis.repr_apply_apply] at hlp
  simpa only [radialCoeff] using hlp.symm

/-- Uniqueness of radial expansion coefficients: two elements of `RadialL2 R₀` with identical
expansion coefficients are equal. -/
public theorem radialL2_ext_of_radialCoeff {R₀ : ℝ} (hR₀ : 0 < R₀) {φ₁ φ₂ : RadialL2 R₀}
    (h : ∀ n, radialCoeff hR₀ φ₁ n = radialCoeff hR₀ φ₂ n) :
    φ₁ = φ₂ := by
  apply (radialHilbertBasis hR₀).repr.injective
  ext n
  simpa [radialCoeff, HilbertBasis.repr_apply_apply] using h n

private lemma radialCoeff_neg {R₀ : ℝ} (hR₀ : 0 < R₀) (φ : RadialL2 R₀) (n : ℕ) :
    radialCoeff hR₀ (-φ) n = -radialCoeff hR₀ φ n := by
  simp [radialCoeff, inner_neg_right]

/-- Uniqueness up to sign from pairwise coefficient products: if `g₁, g₂ ∈ RadialL2 R₀` satisfy
`g₁,ₘ g₁,ₙ = g₂,ₘ g₂,ₙ` for all `m, n ∈ ℕ`, then `g₁ = g₂` or `g₁ = -g₂`. -/
public theorem ae_eq_or_neg_of_radialCoeff_mul_eq {R₀ : ℝ} (hR₀ : 0 < R₀) {g₁ g₂ : RadialL2 R₀}
    (h : ∀ m n, radialCoeff hR₀ g₁ m * radialCoeff hR₀ g₁ n =
      radialCoeff hR₀ g₂ m * radialCoeff hR₀ g₂ n) :
    g₁ = g₂ ∨ g₁ = -g₂ := by
  by_cases hzero : ∀ n, radialCoeff hR₀ g₁ n = 0
  · left
    refine radialL2_ext_of_radialCoeff hR₀ fun n ↦ ?_
    have hsq : radialCoeff hR₀ g₂ n * radialCoeff hR₀ g₂ n = 0 := by
      rw [← h n n, hzero n, mul_zero]
    rw [hzero n, eq_comm]
    exact mul_self_eq_zero.mp hsq
  · push Not at hzero
    obtain ⟨m₀, hm₀⟩ := hzero
    have hsq : radialCoeff hR₀ g₂ m₀ ^ 2 = radialCoeff hR₀ g₁ m₀ ^ 2 := by
      simpa only [sq] using (h m₀ m₀).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left
      refine radialL2_ext_of_radialCoeff hR₀ fun n ↦ ?_
      have hmn := h m₀ n
      rw [hpos] at hmn
      exact mul_left_cancel₀ hm₀ hmn
    · right
      refine radialL2_ext_of_radialCoeff hR₀ fun n ↦ ?_
      rw [radialCoeff_neg]
      have hmn := h m₀ n
      rw [hneg] at hmn
      have hmn' : radialCoeff hR₀ g₁ m₀ * radialCoeff hR₀ g₁ n =
          radialCoeff hR₀ g₁ m₀ * (-radialCoeff hR₀ g₂ n) := by
        linarith
      exact mul_left_cancel₀ hm₀ hmn'

/-- Almost-everywhere uniqueness of the modulus `|g|` from pairwise coefficient products: if
`g₁, g₂ ∈ RadialL2 R₀` satisfy `g₁,ₘ g₁,ₙ = g₂,ₘ g₂,ₙ` for all `m, n ∈ ℕ`, then
`|g₁ r| = |g₂ r|` almost everywhere with respect to `radialMeasure R₀`. -/
public theorem ae_abs_eq_of_radialCoeff_mul_eq {R₀ : ℝ} (hR₀ : 0 < R₀) {g₁ g₂ : RadialL2 R₀}
    (h : ∀ m n, radialCoeff hR₀ g₁ m * radialCoeff hR₀ g₁ n =
      radialCoeff hR₀ g₂ m * radialCoeff hR₀ g₂ n) :
    ∀ᵐ r ∂radialMeasure R₀, |g₁ r| = |g₂ r| := by
  rcases ae_eq_or_neg_of_radialCoeff_mul_eq hR₀ h with rfl | rfl
  · exact Filter.Eventually.of_forall fun _ ↦ rfl
  · filter_upwards [Lp.coeFn_neg g₂] with r hr
    rw [hr, Pi.neg_apply, abs_neg]

end Papers.arxiv_2206_02359
