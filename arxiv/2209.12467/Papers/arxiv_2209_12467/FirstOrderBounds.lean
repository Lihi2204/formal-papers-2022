/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Formalization of "Convergence rate of the (1+1)-evolution strategy on locally strongly
convex functions with lipschitz continuous gradient" (arXiv:2209.12467, CC BY 4.0) by
Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma, and Youhei Akimoto.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma,
   Youhei Akimoto, "Convergence rate of the (1+1)-evolution strategy on locally strongly convex
   functions with lipschitz continuous gradient", arXiv:2209.12467 (v4),
   https://arxiv.org/abs/2209.12467, DOI: https://doi.org/10.1109/TEVC.2023.3266955. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12467.Defs
public import Papers.arxiv_2209_12467.BasicProperties
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Poincare

/-!
# First-Order Expansion Bounds, Gaussian Poincaré Inequality, and Expected Log-Progress

Formalizes Section III.A–III.B and Appendix B–D of Morinaga, Fukuchi, Sakuma, and Akimoto
(`arXiv:2209.12467v4`): Gaussian projection laws, the Gaussian Poincaré inequality for `C¹`
quadratic-growth functions, Lemma 1 (`lemma:variance`, L612–627; proof L2417–2501) and derived
`𝒱_std`/`κ_inf` bounds, Corollary 1 (`cor:tr_cond`, L630–632; proof L2563–2589), Chebyshev's
inequality, and Lemma 2 (`lemma:qualitygain`, L644–661; proof L2591–2633).

## Formalization Notes
None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real InnerProductSpace NNReal

namespace Papers.arxiv_2209_12467

/-! ### Private Helper Utilities -/

private lemma pos_of_mem_esStateZero {d : ℕ} {θ : ESState d} (hθ : θ ∈ esStateZero d) : 0 < d := by
  by_contra h; obtain rfl : d = 0 := Nat.eq_zero_of_not_pos h
  exact mem_esStateZero.mp hθ (Subsingleton.elim _ _)

private lemma esStateZero_nonempty {d : ℕ} (hd : 0 < d) : (esStateZero d).Nonempty := by
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
  refine ⟨(e₀, 0), mem_esStateZero.mpr fun h ↦ ?_⟩
  have h0 : e₀ i₀ = 0 := by rw [show e₀ = 0 from h]; rfl
  simp [e₀] at h0

private lemma stdGaussian_open_pos {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < stdGaussian (EuclideanSpace ℝ (Fin d)) U := by
  obtain ⟨x, hx⟩ := hne
  have hsupp : x ∈ (stdGaussian (EuclideanSpace ℝ (Fin d))).support := by
    rw [TauCeti.Probability.support_stdGaussian]; trivial
  exact (Measure.mem_support_iff_forall x).mp hsupp U (hU.mem_nhds hx)

private lemma continuous_gradProj {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (m : EuclideanSpace ℝ (Fin d)) : Continuous (gradProj f m) := by
  rw [show gradProj f m = fun z ↦ ⟪z, gradient f m⟫_ℝ / ‖gradient f m‖ from
    funext (gradProj_def f m)]
  fun_prop

private lemma memLp_two_norm_sq_stdGaussian (d : ℕ) :
    MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) 2
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hint4 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (4 : ℝ))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa [id_eq] using (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin d))) 4
      (by simp)).integrable_norm_rpow (by norm_num) (by simp)
  rw [memLp_two_iff_integrable_sq (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
    ‖z‖ ^ 2).aestronglyMeasurable]
  refine hint4.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring

private lemma integrable_norm_sq_stdGaussian (d : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  (memLp_two_norm_sq_stdGaussian d).integrable one_le_two

private lemma integrable_mul_indicator_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : Integrable g μ) {S : Set α} (hS : MeasurableSet S) :
    Integrable (fun z ↦ g z * S.indicator 1 z) μ := by
  rw [show (fun z ↦ g z * S.indicator 1 z) = S.indicator g from
    funext fun z ↦ by by_cases hz : z ∈ S <;> simp [hz]]
  exact hg.indicator hS

/-! ### Gaussian Projection Laws, Second Moment, and Remainder Integrability -/

/-- Any inner product of a standard Gaussian vector with a unit vector is standard normal. -/
lemma hasLaw_inner_unit_stdGaussian {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    HasLaw (fun z ↦ ⟪z, u⟫_ℝ) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ u
  rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, u⟫_ℝ) = L from
    funext fun z ↦ real_inner_comm u z]
  refine ⟨L.continuous.aemeasurable, ?_⟩
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  simp [L, hu]

/-- Under Assumption 1 and `θ ∈ Θ₀`, the normalized gradient projection `z_e` is standard
normal. -/
lemma hasLaw_gradProj_stdGaussian {d : ℕ} {L U : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    HasLaw (gradProj f θ.1) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hg : 0 < ‖gradient f θ.1‖ := hf.norm_gradient_pos (mem_esStateZero.mp hθ)
  let u : EuclideanSpace ℝ (Fin d) := ‖gradient f θ.1‖⁻¹ • gradient f θ.1
  rw [show gradProj f θ.1 = fun z ↦ ⟪z, u⟫_ℝ from
    funext fun z ↦ by rw [gradProj_def, real_inner_smul_right, div_eq_inv_mul]]
  exact hasLaw_inner_unit_stdGaussian (by simp [u, norm_smul, inv_mul_cancel₀ hg.ne'])

/-- The expected squared Euclidean norm of a `d`-dimensional standard Gaussian vector equals `d`. -/
lemma integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (d : ℝ) := by
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  have hint : ∀ i : Fin d, Integrable (fun x : Fin d → ℝ ↦ (x i) ^ 2) μ := fun i ↦
    (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).integrable_comp_of_integrable
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  have hterm : ∀ i : Fin d, ∫ x : Fin d → ℝ, (x i) ^ 2 ∂μ = 1 := fun i ↦ by
    simpa [TauCeti.Probability.integral_sq_gaussianReal] using
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).hasLaw.integral_comp
        (by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).aestronglyMeasurable
  simp [hterm]

/-- Under Assumption 1, `𝒬_z(θ)` is square-integrable under the standard Gaussian law. -/
lemma memLp_two_quadRem {d : ℕ} {L U : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : SatisfiesAsm1 L U f) (θ : ESState d) :
    MemLp (quadRem f θ) 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hcont : Continuous (quadRem f θ) := by
    rw [show quadRem f θ = fun z ↦ (2 / esSigma θ ^ 2) *
      (f (θ.1 + esSigma θ • z) - f θ.1 - ⟪gradient f θ.1, esSigma θ • z⟫_ℝ) from
      funext (quadRem_def f θ)]
    have := hf.contDiff.continuous; fun_prop
  refine ((memLp_two_norm_sq_stdGaussian d).const_mul U).mono hcont.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  have hb := quadRem_bounds hf θ z
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ((mul_nonneg hf.L_pos.le (sq_nonneg _)).trans hb.1),
    abs_of_nonneg (mul_nonneg hf.U_pos.le (sq_nonneg _))]
  exact hb.2

/-- Under Assumption 1, `𝒬_z(θ)` is integrable under the standard Gaussian law. -/
lemma integrable_quadRem {d : ℕ} {L U : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : SatisfiesAsm1 L U f) (θ : ESState d) :
    Integrable (quadRem f θ) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  (memLp_two_quadRem hf θ).integrable one_le_two

/-! ### Gaussian Poincaré Inequality for Quadratic-Growth `C¹` Functions -/

section Saturation

private noncomputable def satDeriv (R t : ℝ) : ℝ := max 0 (min 1 (R + 1 - |t|))
private noncomputable def sat (R y : ℝ) : ℝ := ∫ t in (0 : ℝ)..y, satDeriv R t

private lemma continuous_satDeriv (R : ℝ) : Continuous (satDeriv R) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))

private lemma abs_satDeriv_le_one (R t : ℝ) : |satDeriv R t| ≤ 1 := by
  have h0 : 0 ≤ satDeriv R t := le_max_left _ _
  exact abs_le.mpr ⟨by linarith, max_le zero_le_one (min_le_left _ _)⟩

private lemma hasDerivAt_sat (R y : ℝ) : HasDerivAt (sat R) (satDeriv R y) y :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_satDeriv R).intervalIntegrable 0 y)
    (continuous_satDeriv R).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_satDeriv R).continuousAt

private lemma contDiff_sat (R : ℝ) : ContDiff ℝ 1 (sat R) :=
  contDiff_one_iff_deriv.mpr ⟨fun y ↦ (hasDerivAt_sat R y).differentiableAt,
    by simpa [funext fun y ↦ (hasDerivAt_sat R y).deriv] using continuous_satDeriv R⟩

private lemma sat_eq_self {R y : ℝ} (hy : |y| ≤ R) : sat R y = y := by
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) y, satDeriv R t = 1 := fun t ht ↦ by
    have htr : |t| ≤ R := by
      rcases Set.mem_uIcc.mp ht with ⟨h0, hty⟩ | ⟨hty, h0⟩
      · exact (abs_of_nonneg h0 ▸ hty).trans ((le_abs_self y).trans hy)
      · rw [abs_of_nonpos h0]; linarith [neg_le_abs y]
    simp only [satDeriv, min_eq_left (by linarith : (1 : ℝ) ≤ R + 1 - |t|),
      max_eq_right zero_le_one]
  rw [sat, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_one]

private lemma abs_sat_le_abs (R y : ℝ) : |sat R y| ≤ |y| := by
  simpa [sat, Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := y) (C := 1)
      (f := satDeriv R) fun t _ ↦ by rw [Real.norm_eq_abs]; exact abs_satDeriv_le_one R t

private lemma abs_sat_le_bound {R : ℝ} (hR : 0 ≤ R) (y : ℝ) : |sat R y| ≤ R + 1 := by
  have hneg : ∀ z, sat R (-z) = -sat R z := fun z ↦ by
    have heven : ∀ t, satDeriv R (-t) = satDeriv R t := fun t ↦ by simp [satDeriv]
    have hsub := intervalIntegral.integral_comp_neg (a := -z) (b := 0) (f := satDeriv R)
    simp_rw [heven, neg_zero, neg_neg] at hsub
    rw [sat, sat, intervalIntegral.integral_symm (-z) 0, hsub]
  wlog hy : 0 ≤ y generalizing y
  · have h := this (-y) (by linarith)
    rwa [hneg, abs_neg] at h
  by_cases hy_hi : R + 1 ≤ y
  · have hsp : sat R y = sat R (R + 1) + ∫ t in (R + 1)..y, satDeriv R t := by
      simpa [sat] using (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_satDeriv R).intervalIntegrable 0 (R + 1))
        ((continuous_satDeriv R).intervalIntegrable (R + 1) y)).symm
    have hz : ∫ t in (R + 1)..y, satDeriv R t = 0 := by
      rw [← intervalIntegral.integral_zero (a := R + 1)]
      exact intervalIntegral.integral_congr fun t ht ↦
        max_eq_left ((min_le_right _ _).trans (by
          linarith [(Set.uIcc_of_le hy_hi ▸ ht).1, le_abs_self t]))
    rw [hsp, hz, add_zero]
    exact (abs_sat_le_abs R (R + 1)).trans (by rw [abs_of_nonneg (by linarith)])
  · exact (abs_sat_le_abs R y).trans (by rw [abs_of_nonneg hy]; linarith)

end Saturation

/-- Gaussian Poincaré inequality on `EuclideanSpace ℝ (Fin d)` for `C¹` functions with at most
quadratic value growth and linear gradient growth. -/
theorem variance_le_integral_norm_gradient_sq_stdGaussian {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C₀ C₁ : ℝ}
    (hg : ContDiff ℝ 1 g)
    (hg_bound : ∀ z, |g z| ≤ C₀ * (1 + ‖z‖ ^ 2))
    (hgrad_bound : ∀ z, ‖gradient g z‖ ≤ C₁ * (1 + ‖z‖)) :
    variance g (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ∫ z, ‖gradient g z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hmap : μ.map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    map_pi_eq_stdGaussian
  have hC₀ : 0 ≤ C₀ := by simpa using (abs_nonneg (g 0)).trans (hg_bound 0)
  have hC₁ : 0 ≤ C₁ := by simpa using (norm_nonneg (gradient g 0)).trans (hgrad_bound 0)
  let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm
  have htoLp : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    e.continuous.measurable
  let Φ : ℕ → (Fin d → ℝ) → Fin d → ℝ := fun R x i ↦ sat (R : ℝ) (x i)
  let h : (Fin d → ℝ) → ℝ := fun x ↦ g (WithLp.toLp 2 x)
  let hR : ℕ → (Fin d → ℝ) → ℝ := fun R x ↦ g (WithLp.toLp 2 (Φ R x))
  have hΦ_cd (R : ℕ) : ContDiff ℝ 1 (Φ R) :=
    contDiff_pi.mpr fun i ↦ (contDiff_sat (R : ℝ)).comp (contDiff_pi.mp contDiff_id i)
  have hhR_cd (R : ℕ) : ContDiff ℝ 1 (hR R) := hg.comp (e.contDiff.comp (hΦ_cd R))
  have hnorm_Φ_le (R : ℕ) (x : Fin d → ℝ) : ‖WithLp.toLp 2 (Φ R x)‖ ≤ ‖WithLp.toLp 2 x‖ := by
    have hsq : ‖WithLp.toLp 2 (Φ R x)‖ ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
      simp_rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_sat_le_abs (R : ℝ) (x i)) 2
    nlinarith [norm_nonneg (WithLp.toLp 2 (Φ R x)), norm_nonneg (WithLp.toLp 2 x)]
  have hnorm_Φ_bdd (R : ℕ) (x : Fin d → ℝ) :
      ‖WithLp.toLp 2 (Φ R x)‖ ^ 2 ≤ (d : ℝ) * ((R : ℝ) + 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin d, (sat (R : ℝ) (x i)) ^ 2
        ≤ ∑ _i : Fin d, ((R : ℝ) + 1) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          simpa only [sq_abs] using
            pow_le_pow_left₀ (abs_nonneg _) (abs_sat_le_bound (Nat.cast_nonneg R) (x i)) 2
      _ = (d : ℝ) * ((R : ℝ) + 1) ^ 2 := by simp
  have hhR_deriv (R : ℕ) (x : Fin d → ℝ) (i : Fin d) :
      fderiv ℝ (hR R) x (Pi.single i 1) =
        satDeriv (R : ℝ) (x i) * (gradient g (WithLp.toLp 2 (Φ R x)) i) := by
    let v : Fin d → ℝ := Pi.single i (1 : ℝ)
    let γ : ℝ → Fin d → ℝ := fun t ↦ x + t • v
    have hγ0 : γ 0 = x := by simp [γ]
    have hγ : HasDerivAt γ v 0 := by
      simpa [γ, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hL : HasDerivAt (hR R ∘ γ) (fderiv ℝ (hR R) x v) 0 := by
      have hd := ((hhR_cd R).differentiable one_ne_zero x).hasFDerivAt
      rw [← hγ0] at hd; simpa [hγ0] using hd.comp_hasDerivAt 0 hγ
    have hΦγ : HasDerivAt (fun t ↦ Φ R (γ t)) (satDeriv (R : ℝ) (x i) • v) 0 := by
      rw [hasDerivAt_pi]; intro j
      by_cases hji : j = i
      · subst hji
        rw [show (fun t ↦ Φ R (γ t) j) = fun t ↦ sat (R : ℝ) (x j + t) from
          funext fun t ↦ by simp [Φ, γ, v]]
        have hid : HasDerivAt (fun t : ℝ ↦ x j + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (x j)
        simpa [v, Function.comp_def] using (hasDerivAt_sat (R : ℝ) (x j + 0)).comp (0 : ℝ) hid
      · rw [show (fun t ↦ Φ R (γ t) j) = fun _ ↦ sat (R : ℝ) (x j) from
          funext fun t ↦ by simp [Φ, γ, v, Pi.single_eq_of_ne hji]]
        simpa [v, Pi.single_eq_of_ne hji] using hasDerivAt_const (0 : ℝ) (sat (R : ℝ) (x j))
    have hg' : HasFDerivAt g (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (gradient g (WithLp.toLp 2 (Φ R x)))) (WithLp.toLp 2 (Φ R (γ 0))) := by
      rw [hγ0]
      exact hasGradientAt_iff_hasFDerivAt.mp (hg.differentiable one_ne_zero _).hasGradientAt
    refine hL.unique
      ((hg'.comp_hasDerivAt 0 (e.hasFDerivAt.comp_hasDerivAt 0 hΦγ)).congr_deriv ?_)
    rw [InnerProductSpace.toDual_apply_apply, ContinuousLinearEquiv.coe_coe, map_smul,
      real_inner_smul_right, PiLp.inner_apply]
    have hsum : ∑ j : Fin d, (e v j) * (gradient g (WithLp.toLp 2 (Φ R x)) j) =
        gradient g (WithLp.toLp 2 (Φ R x)) i := by
      rw [Finset.sum_eq_single i]
      · simp [e, v]
      · intro j _ hji; simp [e, v, hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simpa [mul_comm] using congrArg (satDeriv (R : ℝ) (x i) * ·) hsum
  have hgrad_cont : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hg.continuous_fderiv one_ne_zero)
  have hdom_mem : MemLp (fun x : Fin d → ℝ ↦ C₀ * (1 + ‖WithLp.toLp 2 x‖ ^ 2)) 2 μ := by
    have hm := memLp_two_norm_sq_stdGaussian d
    rw [← hmap, memLp_map_measure_iff (by fun_prop) htoLp.aemeasurable] at hm
    exact ((memLp_const (1 : ℝ)).add hm).const_mul C₀
  have hdom_grad : Integrable (fun x : Fin d → ℝ ↦ 2 * C₁ ^ 2 * (1 + ‖WithLp.toLp 2 x‖ ^ 2)) μ := by
    have hi := integrable_norm_sq_stdGaussian d
    rw [← hmap, integrable_map_measure (by fun_prop) htoLp.aemeasurable] at hi
    exact ((integrable_const (1 : ℝ)).add hi).const_mul (2 * C₁ ^ 2)
  have hh_mem : MemLp h 2 μ :=
    hdom_mem.mono (hg.continuous.comp e.continuous).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC₀ (by positivity))]
      exact hg_bound _)
  have hgrad_sq_le (R : ℕ) (x : Fin d → ℝ) :
      ‖gradient g (WithLp.toLp 2 (Φ R x))‖ ^ 2 ≤ 2 * C₁ ^ 2 * (1 + ‖WithLp.toLp 2 x‖ ^ 2) := by
    have h1 := (hgrad_bound _).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hnorm_Φ_le R x)) hC₁)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (1 - ‖WithLp.toLp 2 x‖), sq_nonneg C₁]
  have hhR_le (R : ℕ) (x : Fin d → ℝ) : |hR R x| ≤ C₀ * (1 + ‖WithLp.toLp 2 x‖ ^ 2) :=
    (hg_bound _).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (hnorm_Φ_le R x) 2)) hC₀)
  have hvar_R (R : ℕ) : (∫ x, hR R x ^ 2 ∂μ) - (∫ x, hR R x ∂μ) ^ 2 ≤
      ∫ x, ‖gradient g (WithLp.toLp 2 (Φ R x))‖ ^ 2 ∂μ := by
    have hA : ∀ x, |hR R x| ≤ C₀ * (1 + (d : ℝ) * ((R : ℝ) + 1) ^ 2) := fun x ↦
      (hg_bound _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hnorm_Φ_bdd R x)) hC₀)
    have hB : ∀ x i, |fderiv ℝ (hR R) x (Pi.single i 1)| ≤
        C₁ * (1 + √(d : ℝ) * ((R : ℝ) + 1)) := fun x i ↦ by
      rw [hhR_deriv, abs_mul]
      have hlin : ‖WithLp.toLp 2 (Φ R x)‖ ≤ √(d : ℝ) * ((R : ℝ) + 1) := by
        simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg d),
          Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (R : ℝ) + 1)] using
          Real.sqrt_le_sqrt (hnorm_Φ_bdd R x)
      have hc : |gradient g (WithLp.toLp 2 (Φ R x)) i| ≤ ‖gradient g (WithLp.toLp 2 (Φ R x))‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient g (WithLp.toLp 2 (Φ R x))) i
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_satDeriv_le_one _ _)).trans
        (hc.trans ((hgrad_bound _).trans
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlin) hC₁)))
    have hpoinc := TauCeti.Probability.variance_le_sum_integral_fderiv_sq_pi
      (hhR_cd R) ⟨_, hA⟩ ⟨_, hB⟩
    rw [variance_eq_sub (MemLp.of_bound (hhR_cd R).continuous.aestronglyMeasurable _
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hA x))] at hpoinc
    have hint_coord (i : Fin d) :
        Integrable (fun x ↦ (gradient g (WithLp.toLp 2 (Φ R x)) i) ^ 2) μ :=
      hdom_grad.mono' ((((PiLp.continuous_apply 2 _ i).comp
        (hgrad_cont.comp (e.continuous.comp (hΦ_cd R).continuous))).pow 2).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have hc : |gradient g (WithLp.toLp 2 (Φ R x)) i| ≤
              ‖gradient g (WithLp.toLp 2 (Φ R x))‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient g (WithLp.toLp 2 (Φ R x))) i
          exact (pow_le_pow_left₀ (abs_nonneg _) hc 2).trans (hgrad_sq_le R x))
    refine hpoinc.trans ?_
    calc ∑ i : Fin d, ∫ x, fderiv ℝ (hR R) x (Pi.single i 1) ^ 2 ∂μ
        ≤ ∑ i : Fin d, ∫ x, (gradient g (WithLp.toLp 2 (Φ R x)) i) ^ 2 ∂μ :=
          Finset.sum_le_sum fun i _ ↦ integral_mono
            (Integrable.of_bound ((((hhR_cd R).continuous_fderiv one_ne_zero).clm_apply
              continuous_const).pow 2).aestronglyMeasurable
              ((C₁ * (1 + √(d : ℝ) * ((R : ℝ) + 1))) ^ 2) (ae_of_all _ fun x ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hB x i) 2))
            (hint_coord i) fun x ↦ by
              rw [hhR_deriv, mul_pow]
              exact mul_le_of_le_one_left (sq_nonneg _)
                (sq_abs (satDeriv (R : ℝ) (x i)) ▸ pow_le_one₀ (abs_nonneg _)
                  (abs_satDeriv_le_one _ _))
      _ = ∫ x, ∑ i : Fin d, (gradient g (WithLp.toLp 2 (Φ R x)) i) ^ 2 ∂μ :=
          (integral_finsetSum _ fun i _ ↦ hint_coord i).symm
      _ = ∫ x, ‖gradient g (WithLp.toLp 2 (Φ R x))‖ ^ 2 ∂μ := by
          congr 1; ext x; exact (EuclideanSpace.real_norm_sq_eq _).symm
  have hpt_lim (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
      Tendsto (fun R : ℕ ↦ F (Φ R x)) atTop (𝓝 (F x)) := by
    obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖WithLp.toLp 2 x‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hΦx : Φ R x = x := funext fun i ↦ by
      have hxi : |x i| ≤ ‖WithLp.toLp 2 x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 x) i
      exact sat_eq_self (hxi.trans (hR₀.trans (Nat.cast_le.mpr hR)))
    simp [hΦx]
  have hlim1 : Tendsto (fun R : ℕ ↦ ∫ x, hR R x ∂μ) atTop (𝓝 (∫ x, h x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ C₀ * (1 + ‖WithLp.toLp 2 x‖ ^ 2))
      (fun R ↦ (hhR_cd R).continuous.aestronglyMeasurable) (hdom_mem.integrable one_le_two)
      (fun R ↦ ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hhR_le R x)
      (ae_of_all _ fun x ↦ hpt_lim h x)
  have hlim2 : Tendsto (fun R : ℕ ↦ ∫ x, hR R x ^ 2 ∂μ) atTop (𝓝 (∫ x, h x ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ (C₀ * (1 + ‖WithLp.toLp 2 x‖ ^ 2)) ^ 2)
      (fun R ↦ ((hhR_cd R).continuous.pow 2).aestronglyMeasurable) hdom_mem.integrable_sq
      (fun R ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hhR_le R x) 2)
      (ae_of_all _ fun x ↦ hpt_lim (fun y ↦ h y ^ 2) x)
  have hlim_rhs : Tendsto (fun R : ℕ ↦ ∫ x, ‖gradient g (WithLp.toLp 2 (Φ R x))‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖gradient g (WithLp.toLp 2 x)‖ ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ 2 * C₁ ^ 2 * (1 + ‖WithLp.toLp 2 x‖ ^ 2))
      (fun R ↦ ((hgrad_cont.comp (e.continuous.comp (hΦ_cd R).continuous)).norm.pow 2
        ).aestronglyMeasurable) hdom_grad
      (fun R ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hgrad_sq_le R x)
      (ae_of_all _ fun x ↦ hpt_lim (fun y ↦ ‖gradient g (WithLp.toLp 2 y)‖ ^ 2) x)
  have hgrad_sq_cont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖gradient g z‖ ^ 2) :=
    hgrad_cont.norm.pow 2
  rw [← hmap, variance_map hg.continuous.aemeasurable htoLp.aemeasurable,
    integral_map htoLp.aemeasurable hgrad_sq_cont.aestronglyMeasurable,
    show g ∘ WithLp.toLp 2 = h from rfl, variance_eq_sub hh_mem]
  exact le_of_tendsto_of_tendsto (hlim2.sub (hlim1.pow 2)) hlim_rhs (Eventually.of_forall hvar_R)

/-! ### Lemma 1 (`lemma:variance`) and Corollaries -/

section Lemma1

variable {d : ℕ} {L U : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Lemma 1, Part 1 (`lemma:variance`, L617): `d * L ≤ 𝔼[𝒬_z(θ)] ≤ d * U`. -/
theorem lemma_variance_mean (hf : SatisfiesAsm1 L U f) (θ : ESState d) :
    (d : ℝ) * L ≤ meanQ f θ ∧ meanQ f θ ≤ (d : ℝ) * U := by
  rw [meanQ_def]
  have hint_sq := integrable_norm_sq_stdGaussian d; have hint_q := integrable_quadRem hf θ
  refine ⟨?_, ?_⟩
  · calc (d : ℝ) * L = ∫ z, L * ‖z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
          rw [integral_const_mul, integral_norm_sq_stdGaussian, mul_comm]
      _ ≤ ∫ z, quadRem f θ z ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
          integral_mono (hint_sq.const_mul L) hint_q fun z ↦ (quadRem_bounds hf θ z).1
  · calc ∫ z, quadRem f θ z ∂stdGaussian (EuclideanSpace ℝ (Fin d))
        ≤ ∫ z, U * ‖z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
          integral_mono hint_q (hint_sq.const_mul U) fun z ↦ (quadRem_bounds hf θ z).2
      _ = (d : ℝ) * U := by rw [integral_const_mul, integral_norm_sq_stdGaussian, mul_comm]

private lemma contDiff_quadRem (hf : SatisfiesAsm1 L U f) (θ : ESState d) :
    ContDiff ℝ 1 (quadRem f θ) := by
  rw [show quadRem f θ = fun z ↦ (2 / esSigma θ ^ 2) *
    (f (θ.1 + esSigma θ • z) - f θ.1 - innerSL ℝ (gradient f θ.1) (esSigma θ • z)) from
    funext fun z ↦ by rw [quadRem_def, innerSL_apply_apply]]
  exact contDiff_const.mul (((hf.contDiff.comp (contDiff_const.add
    (contDiff_id.const_smul (esSigma θ)))).sub contDiff_const).sub
    ((innerSL ℝ (gradient f θ.1)).contDiff.comp (contDiff_id.const_smul (esSigma θ))))

private lemma gradient_quadRem (hf : SatisfiesAsm1 L U f) (θ : ESState d)
    (z : EuclideanSpace ℝ (Fin d)) :
    gradient (quadRem f θ) z =
      (2 / esSigma θ) • (gradient f (θ.1 + esSigma θ • z) - gradient f θ.1) := by
  have hσ : esSigma θ ≠ 0 := (esSigma_pos θ).ne'
  have haff : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ θ.1 + esSigma θ • w)
      (esSigma θ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) z :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul (esSigma θ)).const_add θ.1
  have hf1 := (hasGradientAt_iff_hasFDerivAt.mp (hf.hasGradientAt _)).comp z haff
  have hf2 := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
    (gradient f θ.1)).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul (esSigma θ))
  have hq : HasFDerivAt (quadRem f θ) (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      ((2 / esSigma θ) • (gradient f (θ.1 + esSigma θ • z) - gradient f θ.1))) z := by
    rw [show quadRem f θ = fun w ↦ (2 / esSigma θ ^ 2) * (f (θ.1 + esSigma θ • w) - f θ.1 -
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient f θ.1) (esSigma θ • w)) from
      funext fun w ↦ by rw [quadRem_def, InnerProductSpace.toDual_apply_apply]]
    refine (((hf1.sub (hasFDerivAt_const (f θ.1) z)).sub hf2).const_mul
      (2 / esSigma θ ^ 2)).congr_fderiv ?_
    ext v
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      zero_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
      real_inner_smul_right, real_inner_smul_left, inner_sub_left]
    field_simp [hσ]; ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hq).gradient

/-- Lemma 1, Part 2 (`lemma:variance`, L618): `Var[𝒬_z(θ)] ≤ 4 * d * U^2`. -/
theorem lemma_variance_var (hf : SatisfiesAsm1 L U f) (θ : ESState d) :
    varQ f θ ≤ 4 * (d : ℝ) * U ^ 2 := by
  have hσ : 0 < esSigma θ := esSigma_pos θ; have hU : 0 < U := hf.U_pos
  have hgrad_le (z : EuclideanSpace ℝ (Fin d)) : ‖gradient (quadRem f θ) z‖ ≤ 2 * U * ‖z‖ := by
    rw [gradient_quadRem hf θ z, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos two_pos hσ)]
    have hlip := hf.norm_gradient_sub_le (θ.1 + esSigma θ • z) θ.1
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hσ] at hlip
    calc (2 / esSigma θ) * ‖gradient f (θ.1 + esSigma θ • z) - gradient f θ.1‖
        ≤ (2 / esSigma θ) * (U * (esSigma θ * ‖z‖)) :=
          mul_le_mul_of_nonneg_left hlip (div_nonneg zero_le_two hσ.le)
      _ = 2 * U * ‖z‖ := by field_simp [hσ.ne']
  have hsq_le (z : EuclideanSpace ℝ (Fin d)) :
      ‖gradient (quadRem f θ) z‖ ^ 2 ≤ 4 * U ^ 2 * ‖z‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hgrad_le z) 2]
  have hint_lhs : Integrable (fun z ↦ ‖gradient (quadRem f θ) z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ((integrable_norm_sq_stdGaussian d).const_mul (4 * U ^ 2)).mono'
      ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        ((contDiff_quadRem hf θ).continuous_fderiv one_ne_zero)).norm.pow 2).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq_le z)
  calc varQ f θ
      ≤ ∫ z, ‖gradient (quadRem f θ) z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
        rw [varQ_def]
        refine variance_le_integral_norm_gradient_sq_stdGaussian (C₀ := U) (C₁ := 2 * U)
          (contDiff_quadRem hf θ) (fun z ↦ ?_) (fun z ↦ by nlinarith [hgrad_le z, hU])
        have hb := quadRem_bounds hf θ z
        rw [abs_of_nonneg ((mul_nonneg hf.L_pos.le (sq_nonneg _)).trans hb.1)]
        nlinarith [hb.2, hU]
    _ ≤ ∫ z, 4 * U ^ 2 * ‖z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
        integral_mono hint_lhs ((integrable_norm_sq_stdGaussian d).const_mul (4 * U ^ 2)) hsq_le
    _ = 4 * (d : ℝ) * U ^ 2 := by rw [integral_const_mul, integral_norm_sq_stdGaussian]; ring

private lemma measureReal_gradProj_le_zero (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real {z | gradProj f θ.1 z ≤ 0} = 1 / 2 := by
  rw [(hasLaw_gradProj_stdGaussian hf hθ).measureReal_eq (p := fun y : ℝ ↦ y ≤ 0) measurableSet_Iic,
    Set.Iic_def, ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]

/-- Lemma 1, Part 3 (`lemma:variance`, L619):
`|𝔼[𝒬_z(θ) · 𝟙_{z_e ≤ 0}] - 𝔼[𝒬_z(θ)] / 2| ≤ √(2 / d) * (U / L) * 𝔼[𝒬_z(θ)]`. -/
theorem lemma_variance_half (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    |meanQNeg f θ - meanQ f θ / 2| ≤ √(2 / (d : ℝ)) * (U / L) * meanQ f θ := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  let S : Set (EuclideanSpace ℝ (Fin d)) := {z | gradProj f θ.1 z ≤ 0}
  have hS : MeasurableSet S :=
    measurableSet_le (continuous_gradProj f θ.1).measurable measurable_const
  let Q : EuclideanSpace ℝ (Fin d) → ℝ := quadRem f θ
  let m : ℝ := meanQ f θ
  let I : EuclideanSpace ℝ (Fin d) → ℝ := S.indicator 1
  have hQ_mem : MemLp Q 2 μ := memLp_two_quadRem hf θ
  have hQm_mem : MemLp (fun z ↦ Q z - m) 2 μ := hQ_mem.sub (memLp_const m)
  have hI_mem : MemLp I 2 μ := MemLp.of_bound (measurable_const.indicator hS).aestronglyMeasurable
    1 (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; by_cases hz : z ∈ S <;> simp [I, hz])
  have hI_val : ∫ z, I z ∂μ = 1 / 2 := by
    rw [show I = S.indicator 1 from rfl, integral_indicator_one hS,
      measureReal_gradProj_le_zero hf hθ]
  have hI_sq : ∫ z, I z ^ 2 ∂μ = 1 / 2 := by
    rw [show (fun z ↦ I z ^ 2) = I from funext fun z ↦ by by_cases hz : z ∈ S <;> simp [I, hz],
      hI_val]
  have hQm_sq : ∫ z, (Q z - m) ^ 2 ∂μ = varQ f θ := by
    rw [varQ_def, variance_eq_integral hQ_mem.aestronglyMeasurable.aemeasurable]
    simp only [Q, m, meanQ_def]; rfl
  have hQI_int : Integrable (fun z ↦ (Q z - m) * I z) μ := hQm_mem.integrable_mul hI_mem
  have hdiff : meanQNeg f θ - m / 2 = ∫ z, (Q z - m) * I z ∂μ := by
    rw [meanQNeg_def, show (fun z ↦ Q z * S.indicator (fun _ ↦ (1 : ℝ)) z) =
        fun z ↦ m * I z + (Q z - m) * I z from funext fun z ↦ by
          change Q z * I z = m * I z + (Q z - m) * I z; ring,
      integral_add ((hI_mem.integrable one_le_two).const_mul m) hQI_int, integral_const_mul,
      hI_val]; ring
  set b : ℝ := ∫ z, (Q z - m) * I z ∂μ
  have hcs_sq : b ^ 2 ≤ varQ f θ / 2 := by
    have hnn : 0 ≤ ∫ z, ((1 / 2 : ℝ) * (Q z - m) - b * I z) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hi1 : Integrable (fun z ↦ (1 / 4 : ℝ) * (Q z - m) ^ 2) μ :=
      hQm_mem.integrable_sq.const_mul _
    have hi2 : Integrable (fun z ↦ b * ((Q z - m) * I z)) μ := hQI_int.const_mul b
    have hi12 : Integrable (fun z ↦ (1 / 4 : ℝ) * (Q z - m) ^ 2 - b * ((Q z - m) * I z)) μ :=
      hi1.sub hi2
    rw [show (fun z ↦ ((1 / 2 : ℝ) * (Q z - m) - b * I z) ^ 2) =
        fun z ↦ ((1 / 4 : ℝ) * (Q z - m) ^ 2 - b * ((Q z - m) * I z)) + b ^ 2 * I z ^ 2 from
        funext fun z ↦ by ring,
      integral_add hi12 (hI_mem.integrable_sq.const_mul _), integral_sub hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul, hQm_sq, hI_sq] at hnn
    linarith
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (pos_of_mem_esStateZero hθ)
  have hU : 0 < U := hf.U_pos; have hL : 0 < L := hf.L_pos
  rw [hdiff]
  calc |b| ≤ √(varQ f θ / 2) := by simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hcs_sq
    _ ≤ √(2 * (d : ℝ) * U ^ 2) := Real.sqrt_le_sqrt (by linarith [lemma_variance_var hf θ])
    _ = √(2 / (d : ℝ)) * (U / L) * ((d : ℝ) * L) := by
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ)), Real.sqrt_sq hU.le,
          Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
        field_simp [hL.ne', (Real.sqrt_pos.mpr hdR).ne']; rw [Real.sq_sqrt hdR.le]
    _ ≤ √(2 / (d : ℝ)) * (U / L) * meanQ f θ :=
        mul_le_mul_of_nonneg_left (lemma_variance_mean hf θ).1 (by positivity)

/-- Positivity `0 < 𝔼[𝒬_z(θ)]` for `0 < d`. -/
lemma meanQ_pos (hd : 0 < d) (hf : SatisfiesAsm1 L U f) (θ : ESState d) : 0 < meanQ f θ :=
  lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hd) hf.L_pos) (lemma_variance_mean hf θ).1

/-- Strict positivity `0 < Var[𝒬_z(θ)]` for `0 < d`. -/
lemma varQ_pos (hd : 0 < d) (hf : SatisfiesAsm1 L U f) (θ : ESState d) : 0 < varQ f θ := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  refine lt_of_le_of_ne (varQ_def f θ ▸ variance_nonneg _ _) fun h0 ↦ ?_
  have hmem := memLp_two_quadRem hf θ
  have hae : quadRem f θ =ᵐ[μ] fun _ ↦ meanQ f θ := meanQ_def f θ ▸
    (evariance_eq_zero_iff hmem.aestronglyMeasurable.aemeasurable).mp
      (by rw [← hmem.ofReal_variance_eq, ← varQ_def, ← h0, ENNReal.ofReal_zero])
  have hV_pos : 0 < μ {z | U * ‖z‖ ^ 2 < meanQ f θ} := stdGaussian_open_pos
    (isOpen_lt (continuous_const.mul (continuous_norm.pow 2)) continuous_const)
    ⟨0, by simp [meanQ_pos hd hf θ]⟩
  exact hV_pos.ne' (measure_mono_null (fun z hz ↦ ((quadRem_bounds hf θ z).2.trans_lt hz).ne)
    (ae_iff.mp hae))

/-- Strict positivity `0 < 𝒱_std(θ)` for `0 < d`. -/
lemma vStd_pos (hd : 0 < d) (hf : SatisfiesAsm1 L U f) (θ : ESState d) : 0 < vStd f θ :=
  vStd_def f θ ▸ div_pos (varQ_pos hd hf θ) (sq_pos_of_pos (meanQ_pos hd hf θ))

/-- Upper bound `𝒱_std(θ) ≤ 4 * U^2 / (d * L^2)` for `0 < d`. -/
lemma vStd_le (hd : 0 < d) (hf : SatisfiesAsm1 L U f) (θ : ESState d) :
    vStd f θ ≤ 4 * U ^ 2 / ((d : ℝ) * L ^ 2) := by
  rw [vStd_def]
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; have hL : 0 < L := hf.L_pos
  calc varQ f θ / (meanQ f θ) ^ 2
      ≤ (4 * (d : ℝ) * U ^ 2) / ((d : ℝ) * L) ^ 2 := div_le_div₀ (by positivity)
        (lemma_variance_var hf θ) (by positivity)
        (pow_le_pow_left₀ (by positivity) (lemma_variance_mean hf θ).1 2)
    _ = 4 * U ^ 2 / ((d : ℝ) * L ^ 2) := by field_simp [hdR.ne', hL.ne']

/-- Uniform upper bound `supVStd f ≤ 4 * U^2 / (d * L^2)` for `0 < d`. -/
lemma supVStd_le (hd : 0 < d) (hf : SatisfiesAsm1 L U f) :
    supVStd f ≤ 4 * U ^ 2 / ((d : ℝ) * L ^ 2) :=
  supVStd_def f ▸ csSup_le ((esStateZero_nonempty hd).image _)
    (by rintro _ ⟨θ, _, rfl⟩; exact vStd_le hd hf θ)

/-- Pointwise domination `vStd f θ ≤ supVStd f` for `θ ∈ Θ₀`. -/
lemma vStd_le_supVStd (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    vStd f θ ≤ supVStd f :=
  supVStd_def f ▸ le_csSup ⟨4 * U ^ 2 / ((d : ℝ) * L ^ 2), by
    rintro _ ⟨θ', _, rfl⟩; exact vStd_le (pos_of_mem_esStateZero hθ) hf θ'⟩ ⟨θ, hθ, rfl⟩

/-- Strict positivity `0 < supVStd f` for `0 < d`. -/
lemma supVStd_pos (hd : 0 < d) (hf : SatisfiesAsm1 L U f) : 0 < supVStd f :=
  let ⟨θ₀, hθ₀⟩ := esStateZero_nonempty hd
  (vStd_pos hd hf θ₀).trans_le (vStd_le_supVStd hf hθ₀)

/-- Strict positivity `0 < 𝔼[𝒬_z(θ) · 𝟙_{z_e ≤ 0}]` for `θ ∈ Θ₀`. -/
lemma meanQNeg_pos (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    0 < meanQNeg f θ := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hg : 0 < ‖gradient f θ.1‖ := hf.norm_gradient_pos (mem_esStateZero.mp hθ)
  let W : Set (EuclideanSpace ℝ (Fin d)) := {z | gradProj f θ.1 z < 0 ∧ 1 < ‖z‖}
  have hW_open : IsOpen W := (isOpen_lt (continuous_gradProj f θ.1) continuous_const).inter
    (isOpen_lt continuous_const continuous_norm)
  have hW_ne : W.Nonempty := ⟨(-(2 / ‖gradient f θ.1‖)) • gradient f θ.1, by
    rw [gradProj_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [show -(2 / ‖gradient f θ.1‖) * ‖gradient f θ.1‖ ^ 2 / ‖gradient f θ.1‖ = -2 by
      field_simp [hg.ne']], by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos two_pos hg),
      div_mul_cancel₀ 2 hg.ne']; norm_num⟩
  have hW_pos : 0 < μ.real W :=
    ENNReal.toReal_pos (stdGaussian_open_pos hW_open hW_ne).ne' (measure_ne_top _ _)
  have hS : MeasurableSet {z | gradProj f θ.1 z ≤ 0} :=
    measurableSet_le (continuous_gradProj f θ.1).measurable measurable_const
  rw [meanQNeg_def]
  have hle : ∫ z, W.indicator (fun _ ↦ L) z ∂μ ≤
      ∫ z, quadRem f θ z * Set.indicator {z | gradProj f θ.1 z ≤ 0} (fun _ ↦ (1 : ℝ)) z ∂μ := by
    refine integral_mono ((integrable_const L).indicator hW_open.measurableSet)
      (integrable_mul_indicator_one (integrable_quadRem hf θ) hS) fun z ↦ ?_
    by_cases hzW : z ∈ W
    · have hzS : z ∈ {z | gradProj f θ.1 z ≤ 0} := hzW.1.le
      simp only [Set.indicator_of_mem hzW, Set.indicator_of_mem hzS, mul_one]
      exact (mul_one L ▸ mul_le_mul_of_nonneg_left (by nlinarith [hzW.2] : (1 : ℝ) ≤ ‖z‖ ^ 2)
        hf.L_pos.le).trans (quadRem_bounds hf θ z).1
    · simp only [Set.indicator_of_notMem hzW]
      refine mul_nonneg ((mul_nonneg hf.L_pos.le (sq_nonneg _)).trans (quadRem_bounds hf θ z).1) ?_
      by_cases hzS : gradProj f θ.1 z ≤ 0 <;> simp [hzS]
  rw [integral_indicator_const _ hW_open.measurableSet, smul_eq_mul] at hle
  exact (mul_pos hW_pos hf.L_pos).trans_le hle

/-- Lower bound `1 ≤ 𝔼[𝒬_z(θ)] / 𝔼[𝒬_z(θ) · 𝟙_{z_e ≤ 0}]` for `θ ∈ Θ₀`. -/
lemma meanQ_div_meanQNeg_ge_one (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) : 1 ≤ meanQ f θ / meanQNeg f θ := by
  have hS : MeasurableSet {z | gradProj f θ.1 z ≤ 0} :=
    measurableSet_le (continuous_gradProj f θ.1).measurable measurable_const
  rw [one_le_div (meanQNeg_pos hf hθ), meanQNeg_def, meanQ_def]
  refine integral_mono (integrable_mul_indicator_one (integrable_quadRem hf θ) hS)
    (integrable_quadRem hf θ) fun z ↦ ?_
  have hnn : 0 ≤ quadRem f θ z :=
    (mul_nonneg hf.L_pos.le (sq_nonneg _)).trans (quadRem_bounds hf θ z).1
  by_cases hz : gradProj f θ.1 z ≤ 0 <;> simp [hz, hnn]

/-- Lower bound `1 ≤ κ_inf` for `0 < d`. -/
lemma kappaInf_ge_one (hd : 0 < d) (hf : SatisfiesAsm1 L U f) : 1 ≤ kappaInf f :=
  kappaInf_def f ▸ le_csInf ((esStateZero_nonempty hd).image _)
    (by rintro _ ⟨θ, hθ, rfl⟩; exact meanQ_div_meanQNeg_ge_one hf hθ)

/-- Pointwise bound `κ_inf ≤ 𝔼[𝒬_z(θ)] / 𝔼[𝒬_z(θ) · 𝟙_{z_e ≤ 0}]` for `θ ∈ Θ₀`. -/
lemma kappaInf_le_ratio (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    kappaInf f ≤ meanQ f θ / meanQNeg f θ :=
  kappaInf_def f ▸ csInf_le ⟨1, by rintro _ ⟨θ', hθ', rfl⟩; exact meanQ_div_meanQNeg_ge_one hf hθ'⟩
    ⟨θ, hθ, rfl⟩

/-- Two-sided quantitative bounds on `κ_inf` when `√(2 / d) * (U / L) < 1 / 2`. -/
lemma kappaInf_bounds (hd : 0 < d) (hf : SatisfiesAsm1 L U f)
    (hδ : √(2 / (d : ℝ)) * (U / L) < 1 / 2) :
    1 / (1 / 2 + √(2 / (d : ℝ)) * (U / L)) ≤ kappaInf f ∧
      kappaInf f ≤ 1 / (1 / 2 - √(2 / (d : ℝ)) * (U / L)) := by
  set δ : ℝ := √(2 / (d : ℝ)) * (U / L)
  have hδ_nn : 0 ≤ δ := by positivity [hf.L_pos, hf.U_pos]
  have hratio (θ : ESState d) (hθ : θ ∈ esStateZero d) :
      1 / (1 / 2 + δ) ≤ meanQ f θ / meanQNeg f θ ∧
        meanQ f θ / meanQNeg f θ ≤ 1 / (1 / 2 - δ) := by
    have hhalf := abs_le.mp (lemma_variance_half hf hθ); have hpos := meanQNeg_pos hf hθ
    exact ⟨by rw [div_le_div_iff₀ (by linarith) hpos, one_mul]; linarith [hhalf.2],
      by rw [div_le_div_iff₀ hpos (by linarith), one_mul]; linarith [hhalf.1]⟩
  refine ⟨kappaInf_def f ▸ le_csInf ((esStateZero_nonempty hd).image _)
    (by rintro _ ⟨θ, hθ, rfl⟩; exact (hratio θ hθ).1), ?_⟩
  obtain ⟨θ₀, hθ₀⟩ := esStateZero_nonempty hd
  exact (kappaInf_le_ratio hf hθ₀).trans (hratio θ₀ hθ₀).2

end Lemma1

/-! ### Corollary 1 (`cor:tr_cond`) -/

/-- Corollary 1 (`cor:tr_cond`, L630–632): for any `0 < L ≤ U`, there exists `D > 3` such that
every `f` on `ℝ^d` (`d ≥ D`) satisfying Assumption 1 also satisfies Assumption 2. -/
theorem cor_tr_cond {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U) :
    ∃ D : ℕ, 3 < D ∧ ∀ (d : ℕ), D ≤ d →
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesAsm1 L U f → SatisfiesAsm2 f := by
  have hU : 0 < U := hL.trans_le hLU
  have hpi : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  let c : ℝ := (1 / 4 : ℝ) * min (stdNormalCdf (1 / (2 * √(2 * Real.pi))) - 1 / 2)
    (1 - stdNormalCdf (6 / √(2 * Real.pi)))
  have hc1 : 0 < stdNormalCdf (1 / (2 * √(2 * Real.pi))) - 1 / 2 := by
    have hmono := strictMono_stdNormalCdf (by positivity : (0 : ℝ) < 1 / (2 * √(2 * Real.pi)))
    rw [stdNormalCdf_zero] at hmono; linarith
  have hc : 0 < c := mul_pos (by norm_num)
    (lt_min hc1 (by linarith [stdNormalCdf_lt_one (6 / √(2 * Real.pi))]))
  obtain ⟨D₁, hD₁⟩ := exists_nat_ge (32 * (U / L) ^ 2)
  obtain ⟨D₂, hD₂⟩ := exists_nat_gt (4 * U ^ 2 / (c * L ^ 2))
  refine ⟨max 4 (max D₁ D₂), by omega, fun d hd f hf ↦ ?_⟩
  have hd_pos : 0 < d := by omega
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hd1 : 32 * (U / L) ^ 2 ≤ (d : ℝ) :=
    hD₁.trans (Nat.cast_le.mpr ((le_max_left D₁ D₂).trans ((le_max_right 4 _).trans hd)))
  have hd2 : 4 * U ^ 2 / (c * L ^ 2) < (d : ℝ) :=
    hD₂.trans_le (Nat.cast_le.mpr ((le_max_right D₁ D₂).trans ((le_max_right 4 _).trans hd)))
  have hδ_le : √(2 / (d : ℝ)) * (U / L) ≤ 1 / 4 := by
    have hsq : (√(2 / (d : ℝ)) * (U / L)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ hdR]; linarith
    nlinarith [show (0 : ℝ) ≤ √(2 / (d : ℝ)) * (U / L) by positivity]
  have hκ_ge : 1 ≤ kappaInf f := kappaInf_ge_one hd_pos hf
  have hκ_le : kappaInf f ≤ 4 :=
    (kappaInf_bounds hd_pos hf (by linarith)).2.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  have hrhs1 : stdNormalCdf (1 / (2 * √(2 * Real.pi))) - 1 / 2 ≤
      stdNormalCdf (kappaInf f / 2 * (1 / √(2 * Real.pi))) - 1 / 2 :=
    sub_le_sub_right (strictMono_stdNormalCdf.monotone (by
      rw [show 1 / (2 * √(2 * Real.pi)) = (1 / 2 : ℝ) * (1 / √(2 * Real.pi)) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))) _
  have hrhs2 : 1 - stdNormalCdf (6 / √(2 * Real.pi)) ≤
      1 - stdNormalCdf (kappaInf f / 2 * (3 / √(2 * Real.pi))) :=
    sub_le_sub_left (strictMono_stdNormalCdf.monotone (by
      have := mul_le_mul_of_nonneg_right (by linarith : kappaInf f / 2 ≤ 2)
        (by positivity : 0 ≤ 3 / √(2 * Real.pi))
      linarith [show 2 * (3 / √(2 * Real.pi)) = 6 / √(2 * Real.pi) by ring])) _
  have hlhs_lt : supVStd f < c := (supVStd_le hd_pos hf).trans_lt <| by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < c * L ^ 2)).mp hd2]
  rw [satisfiesAsm2_iff]
  exact hlhs_lt.trans_le (mul_le_mul_of_nonneg_left
    (le_min ((min_le_left _ _).trans hrhs1) ((min_le_right _ _).trans hrhs2)) (by norm_num))

/-! ### Lemma 2 (`lemma:qualitygain`) and Chebyshev's Inequality -/

/-- Chebyshev's integral inequality for negatively correlated observables on a probability
space. -/
theorem chebyshev_sum_neg_corr {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g₁ g₂ : α → ℝ}
    (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    (hg₁₂ : Integrable (fun z ↦ g₁ z * g₂ z) μ)
    (hneg : ∀ z₁ z₂, (g₁ z₁ - g₁ z₂) * (g₂ z₁ - g₂ z₂) ≤ 0) :
    ∫ z, g₁ z * g₂ z ∂μ ≤ (∫ z, g₁ z ∂μ) * (∫ z, g₂ z ∂μ) := by
  let ν : Measure (α × α) := μ.prod μ
  have h1 : Integrable (fun p : α × α ↦ g₁ p.1 * g₂ p.1) ν :=
    (measurePreserving_fst (μ := μ) (ν := μ)).integrable_comp_of_integrable hg₁₂
  have h2 : Integrable (fun p : α × α ↦ g₁ p.2 * g₂ p.2) ν :=
    (measurePreserving_snd (μ := μ) (ν := μ)).integrable_comp_of_integrable hg₁₂
  have h3 : Integrable (fun p : α × α ↦ g₁ p.1 * g₂ p.2) ν := hg₁.mul_prod hg₂
  have h4 : Integrable (fun p : α × α ↦ g₁ p.2 * g₂ p.1) ν := by
    simpa only [mul_comm] using hg₂.mul_prod hg₁
  have hnonpos : ∫ p : α × α, (g₁ p.1 - g₁ p.2) * (g₂ p.1 - g₂ p.2) ∂ν ≤ 0 :=
    integral_nonpos fun p ↦ hneg p.1 p.2
  have hi1 : ∫ p : α × α, g₁ p.1 * g₂ p.1 ∂ν = ∫ z, g₁ z * g₂ z ∂μ :=
    (measurePreserving_fst (μ := μ) (ν := μ)).hasLaw.integral_comp hg₁₂.aestronglyMeasurable
  have hi2 : ∫ p : α × α, g₁ p.2 * g₂ p.2 ∂ν = ∫ z, g₁ z * g₂ z ∂μ :=
    (measurePreserving_snd (μ := μ) (ν := μ)).hasLaw.integral_comp hg₁₂.aestronglyMeasurable
  have hi4 : ∫ p : α × α, g₁ p.2 * g₂ p.1 ∂ν = (∫ z, g₁ z ∂μ) * (∫ z, g₂ z ∂μ) := by
    simp_rw [mul_comm (g₁ _) (g₂ _)]; rw [integral_prod_mul g₂ g₁, mul_comm]
  have h13 : Integrable (fun p : α × α ↦ g₁ p.1 * g₂ p.1 - g₁ p.1 * g₂ p.2) ν := h1.sub h3
  have h134 : Integrable (fun p : α × α ↦
      (g₁ p.1 * g₂ p.1 - g₁ p.1 * g₂ p.2) - g₁ p.2 * g₂ p.1) ν := h13.sub h4
  rw [show (fun p : α × α ↦ (g₁ p.1 - g₁ p.2) * (g₂ p.1 - g₂ p.2)) =
      fun p ↦ ((g₁ p.1 * g₂ p.1 - g₁ p.1 * g₂ p.2) - g₁ p.2 * g₂ p.1) + g₁ p.2 * g₂ p.2 from
      funext fun p ↦ by ring,
    integral_add h134 h2, integral_sub h13 h4, integral_sub h1 h3, hi1, hi2, integral_prod_mul,
    hi4] at hnonpos
  linarith

private lemma integral_id_mul_indicator_Iic_gaussianReal :
    ∫ y : ℝ, y * Set.indicator (Set.Iic (0 : ℝ)) 1 y ∂gaussianReal 0 1 =
      -(1 / √(2 * Real.pi)) := by
  have heq : (fun y : ℝ ↦ y * Set.indicator (Set.Iic (0 : ℝ)) 1 y) = fun y ↦ (y - |y|) / 2 :=
    funext fun y ↦ by
      by_cases hy : y ≤ 0
      · simp only [Set.mem_Iic.mpr hy, Set.indicator_of_mem, Pi.one_apply, mul_one,
          abs_of_nonpos hy]; ring
      · push Not at hy
        simp only [Set.mem_Iic, not_le.mpr hy, not_false_eq_true, Set.indicator_of_notMem,
          mul_zero, abs_of_pos hy]; ring
  rw [heq, integral_div, integral_sub IsGaussian.integrable_fun_id
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1),
    integral_id_gaussianReal, TauCeti.Probability.integral_abs_gaussianReal 1, zero_sub, neg_div]
  congr 1
  rw [div_eq_div_iff two_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne', one_mul,
    NNReal.coe_one, mul_one, ← Real.sqrt_mul (by positivity),
    show 2 / Real.pi * (2 * Real.pi) = 2 ^ 2 by field_simp [Real.pi_pos.ne'],
    Real.sqrt_sq (by norm_num)]

/-- Lemma 2 (`lemma:qualitygain`, L644–661): upper bound on the expected normalized relative
decrease on successful steps. -/
theorem lemma_qualitygain {d : ℕ} {L U : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    ∫ z, ((f (θ.1 + esSigma θ • z) - f θ.1) / f θ.1) *
        Set.indicator {z | f (θ.1 + esSigma θ • z) ≤ f θ.1} 1 z
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      (esSigma θ * ‖gradient f θ.1‖ / f θ.1) *
        (esSigma θ * meanQNeg f θ / (2 * ‖gradient f θ.1‖) - 1 / √(2 * Real.pi)) *
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real
          {z | f (θ.1 + esSigma θ • z) ≤ f θ.1} := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  let S : Set (EuclideanSpace ℝ (Fin d)) := {z | gradProj f θ.1 z ≤ 0}
  let A : Set (EuclideanSpace ℝ (Fin d)) := {z | f (θ.1 + esSigma θ • z) ≤ f θ.1}
  have hσ : 0 < esSigma θ := esSigma_pos θ
  have hg : 0 < ‖gradient f θ.1‖ := hf.norm_gradient_pos (mem_esStateZero.mp hθ)
  have hfm : 0 < f θ.1 := hf.pos_of_ne_zero θ.1 (mem_esStateZero.mp hθ)
  have hA_sub_S : A ⊆ S := fun z hz ↦ by
    have hz' : f (θ.1 + esSigma θ • z) ≤ f θ.1 := hz
    have hq_nn : 0 ≤ quadRem f θ z :=
      (mul_nonneg hf.L_pos.le (sq_nonneg _)).trans (quadRem_bounds hf θ z).1
    exact nonpos_of_mul_nonpos_right (by
      nlinarith [hz', sub_eq_gradProj_add_quadRem hf hθ z, hq_nn, sq_nonneg (esSigma θ)])
      (mul_pos hσ hg)
  have hS_meas : MeasurableSet S :=
    measurableSet_le (continuous_gradProj f θ.1).measurable measurable_const
  have hA_meas : MeasurableSet A := measurableSet_le (hf.contDiff.continuous.comp
    (continuous_const.add (continuous_id.const_smul (esSigma θ)))).measurable measurable_const
  let Ga : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (f (θ.1 + esSigma θ • z) - f θ.1) *
    S.indicator 1 z
  let Gb : EuclideanSpace ℝ (Fin d) → ℝ := A.indicator 1
  have hGa_le : ∀ z ∈ A, Ga z ≤ 0 := fun z hz ↦ by
    simp only [Ga, Set.indicator_of_mem (hA_sub_S hz), Pi.one_apply, mul_one]
    exact sub_nonpos.mpr hz
  have hGa_ge : ∀ z ∉ A, 0 ≤ Ga z := fun z hz ↦ by
    by_cases hzS : z ∈ S
    · simp only [Ga, Set.indicator_of_mem hzS, Pi.one_apply, mul_one]
      have hgt : f θ.1 < f (θ.1 + esSigma θ • z) := not_le.mp hz; linarith
    · simp [Ga, hzS]
  have hneg : ∀ z₁ z₂, (Ga z₁ - Ga z₂) * (Gb z₁ - Gb z₂) ≤ 0 := fun z₁ z₂ ↦ by
    by_cases h1 : z₁ ∈ A <;> by_cases h2 : z₂ ∈ A
    · simp [Gb, h1, h2]
    · simp only [Gb, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Pi.one_apply, sub_zero,
        mul_one]; linarith [hGa_le z₁ h1, hGa_ge z₂ h2]
    · simp only [Gb, Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Pi.one_apply, zero_sub]
      nlinarith [hGa_ge z₁ h1, hGa_le z₂ h2]
    · simp [Gb, h1, h2]
  have hgp_int : Integrable (gradProj f θ.1) μ := by
    have hlaw := hasLaw_gradProj_stdGaussian hf hθ
    have hi : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := IsGaussian.integrable_id
    rwa [← hlaw.map_eq, integrable_map_measure (by fun_prop) hlaw.aemeasurable] at hi
  have hdiff_int : Integrable (fun z ↦ f (θ.1 + esSigma θ • z) - f θ.1) μ := by
    rw [show (fun z ↦ f (θ.1 + esSigma θ • z) - f θ.1) =
      fun z ↦ esSigma θ * ‖gradient f θ.1‖ * gradProj f θ.1 z +
        (esSigma θ ^ 2 / 2) * quadRem f θ z from funext (sub_eq_gradProj_add_quadRem hf hθ)]
    exact (hgp_int.const_mul _).add ((integrable_quadRem hf θ).const_mul _)
  have hGa_int : Integrable Ga μ := integrable_mul_indicator_one hdiff_int hS_meas
  have hGb_int : Integrable Gb μ := (integrable_const (1 : ℝ)).indicator hA_meas
  have hGab_int : Integrable (fun z ↦ Ga z * Gb z) μ := integrable_mul_indicator_one hGa_int hA_meas
  have hlhs_eq : ∫ z, ((f (θ.1 + esSigma θ • z) - f θ.1) / f θ.1) * A.indicator 1 z ∂μ =
      (∫ z, Ga z * Gb z ∂μ) / f θ.1 := by
    rw [← integral_div]; congr 1; ext z
    by_cases hz : z ∈ A
    · simp only [Ga, Gb, Set.indicator_of_mem hz, Set.indicator_of_mem (hA_sub_S hz),
        Pi.one_apply, mul_one]
    · simp [Ga, Gb, hz]
  have hgp_neg_val : ∫ z, gradProj f θ.1 z * S.indicator 1 z ∂μ = -(1 / √(2 * Real.pi)) := by
    have hlaw := hasLaw_gradProj_stdGaussian hf hθ
    have hmeas_g : Measurable (fun y : ℝ ↦ y * Set.indicator (Set.Iic (0 : ℝ)) 1 y) :=
      measurable_id.mul (measurable_const.indicator measurableSet_Iic)
    rw [← integral_id_mul_indicator_Iic_gaussianReal, ← hlaw.map_eq,
      integral_map hlaw.aemeasurable hmeas_g.aestronglyMeasurable]
    congr 1
  have hGa_val : ∫ z, Ga z ∂μ = esSigma θ * ‖gradient f θ.1‖ *
      (esSigma θ * meanQNeg f θ / (2 * ‖gradient f θ.1‖) - 1 / √(2 * Real.pi)) := by
    rw [show Ga = fun z ↦ (esSigma θ * ‖gradient f θ.1‖) * (gradProj f θ.1 z * S.indicator 1 z)
        + (esSigma θ ^ 2 / 2) * (quadRem f θ z * S.indicator 1 z) from
      funext fun z ↦ by simp only [Ga]; rw [sub_eq_gradProj_add_quadRem hf hθ z]; ring,
      integral_add ((integrable_mul_indicator_one hgp_int hS_meas).const_mul _)
        ((integrable_mul_indicator_one (integrable_quadRem hf θ) hS_meas).const_mul _),
      integral_const_mul, integral_const_mul, hgp_neg_val,
      show ∫ z, quadRem f θ z * S.indicator 1 z ∂μ = meanQNeg f θ by rw [meanQNeg_def]; rfl]
    field_simp [hg.ne']; ring
  have hGb_val : ∫ z, Gb z ∂μ = μ.real A := by simpa [Gb] using integral_indicator_one hA_meas
  rw [hlhs_eq]
  calc (∫ z, Ga z * Gb z ∂μ) / f θ.1
      ≤ ((∫ z, Ga z ∂μ) * (∫ z, Gb z ∂μ)) / f θ.1 :=
        div_le_div_of_nonneg_right (chebyshev_sum_neg_corr hGa_int hGb_int hGab_int hneg) hfm.le
    _ = (esSigma θ * ‖gradient f θ.1‖ / f θ.1) *
          (esSigma θ * meanQNeg f θ / (2 * ‖gradient f θ.1‖) - 1 / √(2 * Real.pi)) *
          μ.real A := by rw [hGa_val, hGb_val]; ring

end Papers.arxiv_2209_12467
