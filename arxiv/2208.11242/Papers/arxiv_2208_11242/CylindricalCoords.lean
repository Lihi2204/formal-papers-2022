module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Bor, Connor Jackman, Serge Tabachnikov,
   "Bicycling geodesics are Kirchhoff rods", arXiv:2208.11242, https://arxiv.org/abs/2208.11242,
   DOI: https://doi.org/10.1088/1361-6544/acd613. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11242.AppendixElliptic
public import Papers.arxiv_2208_11242.Defs
public import Papers.arxiv_2208_11242.KirchhoffMagnetic
public import Papers.arxiv_2208_11242.Properties
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cylindrical Coordinates and Monodromy Formulas (Appendix A, Part 2)

Formalization of the second Proposition of Appendix A (`eq:rcoords`–`eq:zmon`, `main.tex:1432-1499`)
of Gil Bor, Connor Jackman, and Serge Tabachnikov, *"Bicycling geodesics are Kirchhoff rods"*
(`arXiv:2208.11242`, `DOI: 10.1088/1361-6544/acd613`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
* `magnetic_frenet_and_radial_sq`: `-b T - κ B = (x - x₁) × p₀ + δ p₀` and `eq:r`
  (`b² + κ² = r² ‖p₀‖² + b² / ‖p₀‖²`).
* `prop_cylindrical_coords_and_monodromy`: explicit cylindrical coordinate formulas `eq:rcoords`,
  `eq:zcoords`, `eq:thetacoords` and monodromy increments `eq:zmon`, `eq:thetamon` in the
  non-axis-crossing regime `a² + b² ≠ a` (`n < 1`).
* `prop_cylindrical_coords_axis_crossing`: global signed-polar representation in the axis-crossing
  boundary case `a² + b² = a` (`B = 0`, `n = 1`).
-/

namespace Papers.arxiv_2208_11242

open Filter MeasureTheory Set InnerProductGeometry TauCeti.Real
open scoped EuclideanSpace RealInnerProductSpace Topology

public section

private lemma eq_const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ t : ℝ, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t 0

private lemma eq_const_on_Ioo_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b t₀ : ℝ} {f : ℝ → E} (hf : ∀ t ∈ Ioo a b, HasDerivAt f 0 t)
    (ht₀ : t₀ ∈ Ioo a b) {t : ℝ} (ht : t ∈ Ioo a b) : f t = f t₀ :=
  (convex_Ioo a b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun s hs ↦ ((hf s hs).hasFDerivAt.hasFDerivWithinAt).differentiableWithinAt)
    (fun s hs ↦ by
      rw [((hf s hs).hasFDerivAt.hasFDerivWithinAt).fderivWithin (isOpen_Ioo.uniqueDiffWithinAt hs)]
      simp)
    ht ht₀

private lemma dense_eq_const_on {f : ℝ → ℝ} {S : Set ℝ} {c : ℝ}
    (hf : Continuous f) (hd : Dense S) (heq : EqOn f (fun _ ↦ c) S) : ∀ t : ℝ, f t = c := by
  intro t
  by_contra hne
  have hev : ∀ᶠ y in 𝓝 t, f y ≠ c := hf.continuousAt.eventually_ne hne
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  obtain ⟨y, hyB, hyS⟩ := Metric.dense_iff.mp hd t r hr
  exact hball hyB (heq hyS)

private lemma cross3_perp_inner_e3 {e₁ e₂ e₃ u w : EuclideanR3}
    (hf : IsRightHandedFrame3 e₁ e₂ e₃) (hu : ⟪u, e₃⟫ = 0) :
    ⟪u, e₁⟫ * ⟪w, e₂⟫ - ⟪u, e₂⟫ * ⟪w, e₁⟫ = ⟪cross3 u w, e₃⟫ := by
  have hu_exp : u = ⟪u, e₁⟫ • e₁ + ⟪u, e₂⟫ • e₂ := by
    have h1 := hf.eq_inner_smul_add u
    rw [real_inner_comm u e₃, hu, zero_smul, add_zero, real_inner_comm u e₁,
      real_inner_comm u e₂] at h1
    exact h1
  have hw_exp := hf.eq_inner_smul_add w
  conv_rhs => rw [hu_exp, hw_exp]
  rw [cross3_add_left, cross3_add_right, cross3_add_right, cross3_add_right, cross3_add_right,
    cross3_smul_left, cross3_smul_left, cross3_smul_left, cross3_smul_left,
    cross3_smul_left, cross3_smul_left, cross3_smul_right, cross3_smul_right,
    cross3_smul_right, cross3_smul_right, cross3_smul_right, cross3_smul_right,
    cross3_self, cross3_self, hf.cross3_t_n, hf.cross3_t_b, hf.cross3_n_t, hf.cross3_n_b]
  simp only [smul_zero, zero_add, add_zero, inner_add_left, inner_neg_left,
    real_inner_smul_left, hf.inner_t_b, hf.inner_n_b, hf.inner_b_b,
    real_inner_comm w e₁, real_inner_comm w e₂]
  ring

private lemma norm_sq_linComb_of_frame {e₁ e₂ e₃ : EuclideanR3}
    (hf : IsRightHandedFrame3 e₁ e₂ e₃) (c₁ c₂ : ℝ) :
    ‖c₁ • e₁ + c₂ • e₂‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hf.inner_t_t, hf.inner_t_n, hf.inner_n_t, hf.inner_n_n]
  ring

/-- Magnetic identity `-b • T - κ • B = (x - x₁) × p₀ + δ • p₀` (`main.tex:1125`) and the radial
relation `eq:r`: `b² + κ² = r² ‖p₀‖² + b² / ‖p₀‖²`. -/
theorem magnetic_frenet_and_radial_sq {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ}
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hf : IsSignedFrenetFrame x (deriv x) N B κ τ) (hp₀ : p 0 ≠ 0) :
    let p₀ := p 0
    let b := tripleProduct3 p₀ (v 0) (deriv x 0)
    let x₁ := (x 0 - v 0) + ‖p₀‖ ^ (-2 : ℤ) • cross3 (cross3 (deriv x 0) (v 0)) p₀
    let δ := -b / ‖p₀‖ ^ 2
    let e₃ := ‖p₀‖⁻¹ • p₀
    let x_perp : ℝ → EuclideanR3 := fun t ↦ (x t - x₁) - ⟪x t - x₁, e₃⟫ • e₃
    (∀ t : ℝ, killingMagField x₁ p₀ δ (x t) = -b • deriv x t - κ t • B t) ∧
    (∀ t : ℝ, b ^ 2 + κ t ^ 2 = ‖x_perp t‖ ^ 2 * ‖p₀‖ ^ 2 + b ^ 2 / ‖p₀‖ ^ 2) := by
  intro p₀ b x₁ δ e₃ x_perp
  have hham' := isNormalBikeHam_iff.mp h
  have hdx := isNormalBikeHam_deriv_x h
  have hp_c := isNormalBikeHam_p_const h
  have hnorm_pos : 0 < ‖p₀‖ := norm_pos_iff.mpr hp₀
  have hK_eq_mag : ∀ t : ℝ, cross3 (r t) (v t) = killingMagField x₁ p₀ δ (x t) := fun t ↦ by
    have hder : ∀ s : ℝ,
        HasDerivAt (fun u ↦ cross3 (r u) (v u) - killingMagField x₁ p₀ δ (x u)) 0 s := fun s ↦ by
      obtain ⟨_, _, hx_d, hv_d, _, hr_d⟩ := hham'.2.2.2.2 s
      have h1 : HasDerivAt (fun u ↦ cross3 (r u) (v u)) (cross3 (deriv x s) p₀) s := by
        refine (hasDerivAt_cross3 hr_d hv_d).congr_deriv ?_
        rw [cross3_sub_left, cross3_smul_left, cross3_smul_left, cross3_self, smul_zero, sub_zero,
          cross3_sub_right, cross3_add_right, cross3_self, add_zero, cross3_smul_right, hdx s,
          hp_c s, cross3_add_left, cross3_self, zero_add]
        abel
      have h2 : HasDerivAt (fun u ↦ killingMagField x₁ p₀ δ (x u)) (cross3 (deriv x s) p₀) s := by
        have hxs : HasDerivAt x (deriv x s) s := by rwa [← hdx s] at hx_d
        exact ((hasDerivAt_cross3 (hxs.sub_const x₁) (hasDerivAt_const s p₀)).add_const
          (δ • p₀)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
            simp [killingMagField_apply]) |>.congr_deriv (by simp)
      exact (h1.fun_sub h2).congr_deriv (sub_self _)
    have h0 : cross3 (r 0) (v 0) - killingMagField x₁ p₀ δ (x 0) = 0 := by
      have hδ_eq : δ = ⟪cross3 (deriv x 0) (v 0), p₀⟫ / ‖p₀‖ ^ 2 := by
        dsimp [δ, b]
        rw [tripleProduct3_def, real_inner_comm, cross3_anticomm, inner_neg_left, neg_neg]
      have hsub : x 0 - x₁ =
          v 0 - ‖p₀‖ ^ (-2 : ℤ) • cross3 (cross3 (deriv x 0) (v 0)) p₀ := by
        dsimp [x₁]; abel
      have hmag0 : killingMagField x₁ p₀ δ (x 0) = cross3 (deriv x 0 - p₀) (v 0) := by
        rw [killingMagField_apply, hδ_eq, hsub, cross3_sub_left, cross3_smul_left,
          cross3_cross3_left, real_inner_self_eq_norm_sq, smul_sub, smul_smul, smul_smul,
          zpow_neg, zpow_two, ← sq, inv_mul_cancel₀ (pow_ne_zero 2 hnorm_pos.ne'), one_smul,
          ← div_eq_inv_mul, cross3_sub_left, cross3_anticomm (v 0) p₀]
        abel
      rw [hmag0, show r 0 = deriv x 0 - p₀ by rw [hdx 0]; abel, sub_self]
    exact sub_eq_zero.mp ((eq_const_of_hasDerivAt_zero hder t).trans h0)
  have hK_frenet : ∀ t : ℝ, cross3 (r t) (v t) = -b • deriv x t - κ t • B t := fun t ↦ by
    have hft := isSignedFrenetFrame_iff.mp hf t
    have hTK : ⟪deriv x t, cross3 (r t) (v t)⟫ = -b := by
      rw [show r t = deriv x t - p₀ by rw [hdx t, hp_c t]; abel, cross3_sub_left,
        inner_sub_right, inner_self_cross3, zero_sub, ← tripleProduct3_def, tripleProduct3_cyclic]
      change -tripleProduct3 (p 0) (v t) (deriv x t) = -b
      rw [← hp_c t, isNormalBikeHam_b_const h t]
    have hTv3 := ((isNormalBikeHam_unitSpeed_iff_Tv3.mp ⟨h, hspd⟩).2.2.2.2 t).2.2.2.2.2.1.deriv
    have hcr := congrArg (cross3 (deriv x t)) (hft.2.2.1.deriv.symm.trans hTv3)
    rw [cross3_smul_right, hft.1.cross3_t_n, cross3_cross3_right, hTK,
      real_inner_self_eq_norm_sq, hspd t, one_pow, one_smul] at hcr
    dsimp only at hcr
    rw [hcr]; abel
  have hmag_eq : ∀ t : ℝ, killingMagField x₁ p₀ δ (x t) = -b • deriv x t - κ t • B t := fun t ↦
    (hK_eq_mag t).symm.trans (hK_frenet t)
  refine ⟨hmag_eq, fun t ↦ ?_⟩
  have hft := isSignedFrenetFrame_iff.mp hf t
  have hlhs : ‖killingMagField x₁ p₀ δ (x t)‖ ^ 2 = b ^ 2 + κ t ^ 2 := by
    rw [hmag_eq t, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hft.1.inner_t_t, hft.1.inner_t_b, hft.1.inner_b_t, hft.1.inner_b_b]
    ring
  have he₃_norm : ‖e₃‖ = 1 := by
    dsimp [e₃]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
  have hcr_perp : cross3 (x t - x₁) p₀ = cross3 (x_perp t) p₀ := by
    symm
    dsimp [x_perp]
    rw [cross3_sub_left, cross3_smul_left, show cross3 e₃ p₀ = 0 by
      dsimp [e₃]; rw [cross3_smul_left, cross3_self, smul_zero], smul_zero, sub_zero]
  have horth_p : ⟪x_perp t, p₀⟫ = 0 := by
    have h1 : p₀ = ‖p₀‖ • e₃ := by
      dsimp [e₃]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    rw [h1, real_inner_smul_right]
    dsimp [x_perp]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₃_norm, one_pow,
      mul_one, sub_self, mul_zero]
  have hrhs : ‖killingMagField x₁ p₀ δ (x t)‖ ^ 2 =
      ‖x_perp t‖ ^ 2 * ‖p₀‖ ^ 2 + b ^ 2 / ‖p₀‖ ^ 2 := by
    rw [killingMagField_apply, hcr_perp, norm_add_sq_real, real_inner_smul_right,
      inner_cross3_right_self, mul_zero, mul_zero, add_zero, norm_cross3_sq, horth_p,
      zero_pow two_ne_zero, sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp [δ]
    field_simp [hnorm_pos.ne']
  linarith

/-- **Appendix A Proposition (a)–(b) (`eq:rcoords`–`eq:zmon`, `main.tex:1432-1467`)**:
in cylindrical coordinates `(r, θ, z)` around the magnetic axis through `x₁` in direction
`e₃ = ‖p₀‖⁻¹ • p₀` (with `z(0) = 0`, `θ(0) = 0`, normalized so `κ(t)² = (1 + a)² - 4a sn²(ωt, k)`):
* `r(t) = (1 / ‖p₀‖) √(A - 4 a sn²(ω t, k))`,
* `z(t) = (1 / (2 ‖p₀‖)) [(‖p₀‖² + 1) t - 4 ω E(ω t, k)]` and
  `z(T) - z(0) = (1 / (ω ‖p₀‖)) [(‖p₀‖² + 1) K(k) - 4 ω² E(k)]`,
* when `a² + b² ≠ a` (`n = 4a / A < 1`, no axis crossings),
  `x_perp(t) = r(t)(cos θ(t) e₁ + sin θ(t) e₂)` with `r(t) > 0`,
  `θ(t) = (b / (2 ‖p₀‖)) [t + (B / ω) Π(ω t, n, k)]` and
  `θ(T) - θ(0) = (b / (ω ‖p₀‖)) [K(k) + B Π(n, k)]`. -/
theorem prop_cylindrical_coords_and_monodromy {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hne : a ≠ 1 ∨ b ≠ 0)
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hf : IsSignedFrenetFrame x (deriv x) N B κ τ) (hp₀ : p 0 ≠ 0)
    (hb_eq : b = tripleProduct3 (p 0) (v 0) (deriv x 0))
    (ha_eq : a ^ 2 = ‖p 0‖ ^ 2 - b ^ 2)
    (hκ_sn : ∀ t : ℝ, κ t ^ 2 = (1 + a) ^ 2 -
      4 * a * jacobiSn (monodromyModulus a b) (monodromyOmega a b * t) ^ 2) :
    let p₀ := p 0
    let k := monodromyModulus a b
    let ω := monodromyOmega a b
    let T := 2 * legendreK k / ω
    let A := monodromyParamA (‖p₀‖ ^ 2) a
    let Bm := monodromyParamB (‖p₀‖ ^ 2) a
    let n := 4 * a / A
    let x₁ := (x 0 - v 0) + ‖p₀‖ ^ (-2 : ℤ) • cross3 (cross3 (deriv x 0) (v 0)) p₀
    let e₃ := ‖p₀‖⁻¹ • p₀
    let x_perp : ℝ → EuclideanR3 := fun t ↦ (x t - x₁) - ⟪x t - x₁, e₃⟫ • e₃
    let r_cyl : ℝ → ℝ := fun t ↦ ‖x_perp t‖
    let z_cyl : ℝ → ℝ := fun t ↦ ⟪x t - x 0, e₃⟫
    let θ_cyl : ℝ → ℝ := fun t ↦ (b / (2 * ‖p₀‖)) * (t + (Bm / ω) * ellipticPiInc (ω * t) n k)
    (∀ t : ℝ, r_cyl t = (1 / ‖p₀‖) * √(A - 4 * a * jacobiSn k (ω * t) ^ 2)) ∧
    (∀ t : ℝ, z_cyl t = (1 / (2 * ‖p₀‖)) * ((‖p₀‖ ^ 2 + 1) * t - 4 * ω * ellipticEInc (ω * t) k)) ∧
    (z_cyl T - z_cyl 0 =
      (1 / (ω * ‖p₀‖)) * ((‖p₀‖ ^ 2 + 1) * legendreK k - 4 * ω ^ 2 * legendreEc k)) ∧
    (a ^ 2 + b ^ 2 ≠ a →
      n < 1 ∧ (∀ t : ℝ, 0 < r_cyl t) ∧
      (∃ e₁ e₂ : EuclideanR3, IsRightHandedFrame3 e₁ e₂ e₃ ∧ x_perp 0 = r_cyl 0 • e₁ ∧
        ∀ t : ℝ, x_perp t =
          (r_cyl t * Real.cos (θ_cyl t)) • e₁ + (r_cyl t * Real.sin (θ_cyl t)) • e₂) ∧
      θ_cyl T - θ_cyl 0 = (b / (ω * ‖p₀‖)) * (legendreK k + Bm * legendrePic k n)) := by
  intro p₀ k ω T A Bm n x₁ e₃ x_perp r_cyl z_cyl θ_cyl
  have hnorm_pos : 0 < ‖p₀‖ := norm_pos_iff.mpr hp₀
  have hP2_pos : 0 < ‖p₀‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hk : k ^ 2 < 1 := monodromyModulus_sq_lt_one ha hne
  have hω : 0 < ω := monodromyOmega_pos ha b
  have hkw : k ^ 2 * ω ^ 2 = a := monodromyModulus_sq_mul_omega_sq ha b
  have hw4 : 4 * ω ^ 2 = (a + 1) ^ 2 + b ^ 2 := four_mul_monodromyOmega_sq a b
  have hP2_eq : ‖p₀‖ ^ 2 = a ^ 2 + b ^ 2 := by linarith [ha_eq]
  have hmag := magnetic_frenet_and_radial_sq h hspd hf hp₀
  have hr_sq : ∀ t : ℝ, r_cyl t ^ 2 * ‖p₀‖ ^ 2 = A - 4 * a * jacobiSn k (ω * t) ^ 2 := fun t ↦ by
    have hrt : b ^ 2 + κ t ^ 2 = r_cyl t ^ 2 * ‖p₀‖ ^ 2 + b ^ 2 / ‖p₀‖ ^ 2 := by
      simpa only [← hb_eq] using hmag.2 t
    rw [hκ_sn t] at hrt
    have hA_eq : A = (‖p₀‖ ^ 2 + a) ^ 2 / ‖p₀‖ ^ 2 := monodromyParamA_def (‖p₀‖ ^ 2) a
    rw [hA_eq]
    have hmul : ‖p₀‖ ^ 2 * (r_cyl t ^ 2 * ‖p₀‖ ^ 2) =
        ‖p₀‖ ^ 2 * ((‖p₀‖ ^ 2 + a) ^ 2 / ‖p₀‖ ^ 2 - 4 * a * jacobiSn k (ω * t) ^ 2) := by
      have hrt' : ‖p₀‖ ^ 2 * (b ^ 2 + ((1 + a) ^ 2 - 4 * a * jacobiSn k (ω * t) ^ 2)) =
          ‖p₀‖ ^ 2 * (r_cyl t ^ 2 * ‖p₀‖ ^ 2 + b ^ 2 / ‖p₀‖ ^ 2) := congrArg (‖p₀‖ ^ 2 * ·) hrt
      rw [mul_add, mul_add, mul_div_cancel₀ _ hP2_pos.ne'] at hrt'
      rw [mul_sub, mul_div_cancel₀ _ hP2_pos.ne']
      linear_combination -hrt' - (‖p₀‖ ^ 2 - 1) * hP2_eq
    exact mul_left_cancel₀ hP2_pos.ne' hmul
  have hr_form : ∀ t : ℝ, r_cyl t = (1 / ‖p₀‖) * √(A - 4 * a * jacobiSn k (ω * t) ^ 2) := fun t ↦ by
    rw [← hr_sq t, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by dsimp [r_cyl]; exact norm_nonneg _), Real.sqrt_sq hnorm_pos.le]
    field_simp [hnorm_pos.ne']
  have h2G : ∀ t : ℝ, ⟪deriv x t, p₀⟫ = (1 + a ^ 2 - κ t ^ 2) / 2 := fun t ↦ by
    have hp_f := p_eq_frenet_combo h hspd hf (by rw [← hb_eq]; exact ha_eq) t
    have hft := isSignedFrenetFrame_iff.mp hf t
    rw [show ⟪deriv x t, p₀⟫ = ⟪p 0, deriv x t⟫ from real_inner_comm _ _, hp_f]
    simp only [inner_sub_left, real_inner_smul_left, hft.1.inner_t_t, hft.1.inner_n_t,
      hft.1.inner_b_t, mul_one, mul_zero, sub_zero]
  have hz_der : ∀ t : ℝ, HasDerivAt z_cyl
      ((a / ‖p₀‖) * (2 * jacobiSn k (ω * t) ^ 2 - 1)) t := fun t ↦ by
    have hxd := ((isNormalBikeHam_iff.mp h).1.differentiable one_ne_zero t).hasDerivAt
    refine ((hxd.sub_const (x 0)).inner ℝ (hasDerivAt_const t e₃)).congr_deriv ?_
    simp only [inner_zero_right, zero_add]
    dsimp only [e₃, k, ω]
    rw [real_inner_smul_right, h2G t, hκ_sn t]
    field_simp [hnorm_pos.ne']; ring
  have hz_rhs_der : ∀ t : ℝ, HasDerivAt
      (fun s ↦ (1 / (2 * ‖p₀‖)) * ((‖p₀‖ ^ 2 + 1) * s - 4 * ω * ellipticEInc (ω * s) k))
      ((a / ‖p₀‖) * (2 * jacobiSn k (ω * t) ^ 2 - 1)) t := fun t ↦ by
    have hE_der : HasDerivAt (fun u ↦ ellipticEInc u k) (1 - k ^ 2 * jacobiSn k (ω * t) ^ 2)
        (ω * t) := by
      have hc : Continuous (fun s ↦ jacobiSn k s ^ 2) := (continuous_jacobiSn k).pow 2
      have hI := (hc.integral_hasStrictDerivAt 0 (ω * t)).hasDerivAt
      exact ((hasDerivAt_id (ω * t)).fun_sub (hI.const_mul (k ^ 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by simp [ellipticEInc_def]) |>.congr_deriv (by simp)
    have hmul : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hEc0 := hE_der.comp t hmul
    have hEc : HasDerivAt (fun s ↦ ellipticEInc (ω * s) k)
        (ω * (1 - k ^ 2 * jacobiSn k (ω * t) ^ 2)) t := hEc0.congr_deriv (by ring)
    have hlin : HasDerivAt (fun s ↦ (‖p₀‖ ^ 2 + 1) * s) (‖p₀‖ ^ 2 + 1) t := by
      simpa using (hasDerivAt_id t).const_mul (‖p₀‖ ^ 2 + 1)
    refine ((hlin.fun_sub (hEc.const_mul (4 * ω))).const_mul (1 / (2 * ‖p₀‖))).congr_deriv ?_
    field_simp [hnorm_pos.ne']
    linear_combination -hw4 + 4 * jacobiSn k (ω * t) ^ 2 * hkw + hP2_eq
  have hz_form : ∀ t : ℝ,
      z_cyl t = (1 / (2 * ‖p₀‖)) * ((‖p₀‖ ^ 2 + 1) * t - 4 * ω * ellipticEInc (ω * t) k) :=
    fun t ↦ by
      have hc := eq_const_of_hasDerivAt_zero (fun s ↦
        ((hz_der s).fun_sub (hz_rhs_der s)).congr_deriv (sub_self _)) t
      have h0 : z_cyl 0 - (1 / (2 * ‖p₀‖)) * ((‖p₀‖ ^ 2 + 1) * 0 - 4 * ω * ellipticEInc (ω * 0) k) =
          0 := by simp [z_cyl, ellipticEInc_def]
      rw [h0] at hc
      exact sub_eq_zero.mp hc
  have hz_mon : z_cyl T - z_cyl 0 =
      (1 / (ω * ‖p₀‖)) * ((‖p₀‖ ^ 2 + 1) * legendreK k - 4 * ω ^ 2 * legendreEc k) := by
    have hE0 : ellipticEInc (ω * 0) k = 0 := by simp [ellipticEInc_def]
    rw [hz_form T, hz_form 0, hE0]
    simp only [mul_zero, sub_zero]
    have hωT : ω * T = 2 * legendreK k := by dsimp [T]; field_simp [hω.ne']
    rw [hωT, ellipticEInc_two_mul_legendreK hk]
    dsimp [T]; field_simp [hω.ne', hnorm_pos.ne']
  refine ⟨hr_form, hz_form, hz_mon, fun hne_a ↦ ?_⟩
  have hA_def : A = (‖p₀‖ ^ 2 + a) ^ 2 / ‖p₀‖ ^ 2 := monodromyParamA_def (‖p₀‖ ^ 2) a
  have hA_pos : 0 < A := by
    rw [hA_def]; exact div_pos (sq_pos_of_pos (by linarith)) hP2_pos
  have hA_sub : A - 4 * a = (‖p₀‖ ^ 2 - a) ^ 2 / ‖p₀‖ ^ 2 := by
    rw [hA_def]; field_simp [hP2_pos.ne']; ring
  have hP2_ne_a : ‖p₀‖ ^ 2 ≠ a := by rw [hP2_eq]; exact hne_a
  have hA_gt : 4 * a < A := by
    have hpos : 0 < (‖p₀‖ ^ 2 - a) ^ 2 / ‖p₀‖ ^ 2 :=
      div_pos (sq_pos_iff.mpr (sub_ne_zero.mpr hP2_ne_a)) hP2_pos
    linarith [hA_sub]
  have hn_lt : n < 1 := by dsimp [n]; exact (div_lt_one hA_pos).mpr hA_gt
  have hr_pos : ∀ t : ℝ, 0 < r_cyl t := fun t ↦ by
    have hsn1 : jacobiSn k (ω * t) ^ 2 ≤ 1 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k (ω * t), sq_nonneg (jacobiCn k (ω * t))]
    have hpos : 0 < A - 4 * a * jacobiSn k (ω * t) ^ 2 := by nlinarith
    rw [hr_form t]
    exact mul_pos (one_div_pos.mpr hnorm_pos) (Real.sqrt_pos.mpr hpos)
  have he₃_norm : ‖e₃‖ = 1 := by
    dsimp [e₃]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
  have hxp_orth : ∀ t : ℝ, ⟪x_perp t, e₃⟫ = 0 := fun t ↦ by
    dsimp [x_perp]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₃_norm, one_pow,
      mul_one, sub_self]
  let e₁ : EuclideanR3 := (r_cyl 0)⁻¹ • x_perp 0
  let e₂ : EuclideanR3 := cross3 e₃ e₁
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp [e₁, r_cyl]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (hr_pos 0).ne']
  have he₃₁ : ⟪e₃, e₁⟫ = 0 := by
    dsimp [e₁]; rw [real_inner_smul_right, real_inner_comm, hxp_orth 0, mul_zero]
  have hframe : IsRightHandedFrame3 e₁ e₂ e₃ := by
    rw [isRightHandedFrame3_iff]
    refine ⟨he₁_norm, ?_, ?_, ?_⟩
    · dsimp [e₂]; rw [norm_cross3_of_inner_eq_zero he₃₁, he₃_norm, he₁_norm, mul_one]
    · dsimp [e₂]; exact inner_cross3_self e₃ e₁
    · dsimp [e₂]
      rw [cross3_cross3_right, real_inner_self_eq_norm_sq, he₁_norm, one_pow, one_smul,
        real_inner_comm, he₃₁, zero_smul, sub_zero]
  have hxp0 : x_perp 0 = r_cyl 0 • e₁ := by
    dsimp [e₁]; rw [smul_smul, mul_inv_cancel₀ (hr_pos 0).ne', one_smul]
  let X₁ : ℝ → ℝ := fun t ↦ ⟪x_perp t, e₁⟫
  let X₂ : ℝ → ℝ := fun t ↦ ⟪x_perp t, e₂⟫
  have hxp_exp : ∀ t : ℝ, x_perp t = X₁ t • e₁ + X₂ t • e₂ := fun t ↦ by
    have h1 := hframe.eq_inner_smul_add (x_perp t)
    rw [real_inner_comm (x_perp t) e₃, hxp_orth t, zero_smul, add_zero,
      real_inner_comm (x_perp t) e₁, real_inner_comm (x_perp t) e₂] at h1
    exact h1
  have hr_sq_X : ∀ t : ℝ, r_cyl t ^ 2 = X₁ t ^ 2 + X₂ t ^ 2 := fun t ↦ by
    change ‖x_perp t‖ ^ 2 = X₁ t ^ 2 + X₂ t ^ 2
    rw [hxp_exp t]
    exact norm_sq_linComb_of_frame hframe (X₁ t) (X₂ t)
  have hX₁_d : ∀ t : ℝ, HasDerivAt X₁ ⟪deriv x t, e₁⟫ t := fun t ↦ by
    have hxd := ((isNormalBikeHam_iff.mp h).1.differentiable one_ne_zero t).hasDerivAt
    have h1 : X₁ = fun s ↦ ⟪x s - x₁, e₁⟫ := funext fun s ↦ by
      dsimp [X₁, x_perp]
      rw [inner_sub_left, real_inner_smul_left, hframe.inner_b_t, mul_zero, sub_zero]
    rw [h1]
    exact ((hxd.sub_const x₁).inner ℝ (hasDerivAt_const t e₁)).congr_deriv (by simp)
  have hX₂_d : ∀ t : ℝ, HasDerivAt X₂ ⟪deriv x t, e₂⟫ t := fun t ↦ by
    have hxd := ((isNormalBikeHam_iff.mp h).1.differentiable one_ne_zero t).hasDerivAt
    have h1 : X₂ = fun s ↦ ⟪x s - x₁, e₂⟫ := funext fun s ↦ by
      dsimp [X₂, x_perp]
      rw [inner_sub_left, real_inner_smul_left, hframe.inner_b_n, mul_zero, sub_zero]
    rw [h1]
    exact ((hxd.sub_const x₁).inner ℝ (hasDerivAt_const t e₂)).congr_deriv (by simp)
  have hdet_X : ∀ t : ℝ,
      X₁ t * ⟪deriv x t, e₂⟫ - X₂ t * ⟪deriv x t, e₁⟫ =
        (b / ‖p₀‖) * (1 - ((a / ‖p₀‖) * (2 * jacobiSn k (ω * t) ^ 2 - 1)) / ‖p₀‖) := fun t ↦ by
    have hcross_e3 : X₁ t * ⟪deriv x t, e₂⟫ - X₂ t * ⟪deriv x t, e₁⟫ =
        ⟪cross3 (x_perp t) (deriv x t), e₃⟫ :=
      cross3_perp_inner_e3 hframe (hxp_orth t)
    have hcross_p : ⟪cross3 (x_perp t) (deriv x t), e₃⟫ =
        -(‖p₀‖⁻¹ * ⟪cross3 (x t - x₁) p₀, deriv x t⟫) := by
      have hcr_eq : cross3 (x t - x₁) p₀ = cross3 (x_perp t) p₀ := by
        symm; dsimp [x_perp]
        rw [cross3_sub_left, cross3_smul_left, show cross3 e₃ p₀ = 0 by
          dsimp [e₃]; rw [cross3_smul_left, cross3_self, smul_zero], smul_zero, sub_zero]
      rw [hcr_eq, ← tripleProduct3_eq_inner_cross3_left, tripleProduct3_swap_right,
        tripleProduct3_eq_inner_cross3_left]
      dsimp [e₃]
      rw [cross3_smul_right, real_inner_smul_left]
    have hdot_mag : ⟪cross3 (x t - x₁) p₀, deriv x t⟫ =
        -b + (b / ‖p₀‖ ^ 2) * ⟪p₀, deriv x t⟫ := by
      have hm := congrArg (⟪·, deriv x t⟫) (hmag.1 t)
      rw [killingMagField_apply, inner_add_left, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hspd t, one_pow,
        mul_one, (isSignedFrenetFrame_iff.mp hf t).1.inner_b_t, mul_zero, sub_zero, ← hb_eq] at hm
      rw [neg_div] at hm
      linarith
    have hp_dx : ⟪p₀, deriv x t⟫ = a * (2 * jacobiSn k (ω * t) ^ 2 - 1) := by
      rw [real_inner_comm, h2G t, hκ_sn t]; ring
    rw [hcross_e3, hcross_p, hdot_mag, hp_dx]
    field_simp [hnorm_pos.ne']
    ring
  have hθ_der : ∀ t : ℝ, HasDerivAt θ_cyl
      ((b / (2 * ‖p₀‖)) * (1 + Bm * (1 - n * jacobiSn k (ω * t) ^ 2)⁻¹)) t := fun t ↦ by
    have hpos_d : ∀ s : ℝ, 0 < 1 - n * jacobiSn k s ^ 2 := fun s ↦ by
      have hsn1 : jacobiSn k s ^ 2 ≤ 1 := by
        linarith [jacobiSn_sq_add_jacobiCn_sq k s, sq_nonneg (jacobiCn k s)]
      have hsn0 : 0 ≤ jacobiSn k s ^ 2 := sq_nonneg _
      by_cases hn0 : 0 ≤ n <;> nlinarith
    have hc : Continuous (fun s ↦ (1 - n * jacobiSn k s ^ 2)⁻¹) :=
      (continuous_const.sub (continuous_const.mul ((continuous_jacobiSn k).pow 2))).inv₀
        (fun s ↦ (hpos_d s).ne')
    have hPi : HasDerivAt (fun u ↦ ellipticPiInc u n k) ((1 - n * jacobiSn k (ω * t) ^ 2)⁻¹)
        (ω * t) := (hc.integral_hasStrictDerivAt 0 (ω * t)).hasDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [ellipticPiInc_def])
    have hmul : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hPic0 := hPi.comp t hmul
    have hPic : HasDerivAt (fun s ↦ ellipticPiInc (ω * s) n k)
        (ω * (1 - n * jacobiSn k (ω * t) ^ 2)⁻¹) t := hPic0.congr_deriv (by ring)
    refine (((hasDerivAt_id t).fun_add (hPic.const_mul (Bm / ω))).const_mul
      (b / (2 * ‖p₀‖))).congr_deriv ?_
    field_simp [hω.ne']
  have hθ_rel : ∀ t : ℝ,
      r_cyl t ^ 2 * ((b / (2 * ‖p₀‖)) * (1 + Bm * (1 - n * jacobiSn k (ω * t) ^ 2)⁻¹)) =
        X₁ t * ⟪deriv x t, e₂⟫ - X₂ t * ⟪deriv x t, e₁⟫ := fun t ↦ by
    rw [hdet_X t]
    have hrt := hr_sq t
    have hPa_ne : ‖p₀‖ ^ 2 + a ≠ 0 := by positivity
    have h1mn : 1 - n * jacobiSn k (ω * t) ^ 2 = (r_cyl t ^ 2 * ‖p₀‖ ^ 2) / A := by
      rw [hrt]; dsimp [n]; field_simp [hA_pos.ne']
    rw [h1mn]
    have hr2_ne : r_cyl t ^ 2 ≠ 0 := pow_ne_zero 2 (hr_pos t).ne'
    have hBm_def : Bm = (‖p₀‖ ^ 2 - a) / (‖p₀‖ ^ 2 + a) := monodromyParamB_def (‖p₀‖ ^ 2) a
    rw [hBm_def, hA_def]
    rw [hA_def] at hrt
    have hrt_mul : r_cyl t ^ 2 * ‖p₀‖ ^ 4 =
        (‖p₀‖ ^ 2 + a) ^ 2 - 4 * a * ‖p₀‖ ^ 2 * jacobiSn k (ω * t) ^ 2 := by
      have h1 := congrArg (‖p₀‖ ^ 2 * ·) hrt
      rw [mul_sub, mul_div_cancel₀ _ hP2_pos.ne'] at h1
      linarith
    have h1 : r_cyl t ^ 2 * ((b / (2 * ‖p₀‖)) *
        (1 + (‖p₀‖ ^ 2 - a) / (‖p₀‖ ^ 2 + a) *
          (r_cyl t ^ 2 * ‖p₀‖ ^ 2 / ((‖p₀‖ ^ 2 + a) ^ 2 / ‖p₀‖ ^ 2))⁻¹)) =
        (b / (2 * ‖p₀‖ ^ 5)) * (r_cyl t ^ 2 * ‖p₀‖ ^ 4 + ‖p₀‖ ^ 4 - a ^ 2) := by
      field_simp [hnorm_pos.ne', (hr_pos t).ne', hr2_ne, hPa_ne]; ring
    rw [h1]
    have h2 : r_cyl t ^ 2 * ‖p₀‖ ^ 4 + ‖p₀‖ ^ 4 - a ^ 2 =
        ‖p₀‖ ^ 2 * (2 * ‖p₀‖ ^ 2 - 2 * a * (2 * jacobiSn k (ω * t) ^ 2 - 1)) := by
      linear_combination hrt_mul
    rw [h2]
    field_simp [hnorm_pos.ne']
  have hr_d : ∀ t : ℝ, HasDerivAt r_cyl
      ((X₁ t * ⟪deriv x t, e₁⟫ + X₂ t * ⟪deriv x t, e₂⟫) / r_cyl t) t := fun t ↦ by
    have hsq_d : HasDerivAt (fun s ↦ X₁ s ^ 2 + X₂ s ^ 2)
        (2 * (X₁ t * ⟪deriv x t, e₁⟫ + X₂ t * ⟪deriv x t, e₂⟫)) t :=
      (((hX₁_d t).pow 2).fun_add ((hX₂_d t).pow 2)).congr_deriv (by ring)
    have hsq_eq : r_cyl = fun s ↦ √(X₁ s ^ 2 + X₂ s ^ 2) := funext fun s ↦ by
      rw [← hr_sq_X s, Real.sqrt_sq (by dsimp [r_cyl]; exact norm_nonneg _)]
    have hpos : X₁ t ^ 2 + X₂ t ^ 2 ≠ 0 := by rw [← hr_sq_X t]; exact pow_ne_zero 2 (hr_pos t).ne'
    have hsqrt : √(X₁ t ^ 2 + X₂ t ^ 2) = r_cyl t := by
      rw [← hr_sq_X t, Real.sqrt_sq (by dsimp [r_cyl]; exact norm_nonneg _)]
    refine ((hsq_d.sqrt hpos).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ congrFun hsq_eq s)).congr_deriv ?_
    rw [hsqrt]
    field_simp [(hr_pos t).ne']
  let θ' : ℝ → ℝ := fun t ↦ (b / (2 * ‖p₀‖)) * (1 + Bm * (1 - n * jacobiSn k (ω * t) ^ 2)⁻¹)
  let u₁ : ℝ → ℝ := fun t ↦ X₁ t / r_cyl t
  let u₂ : ℝ → ℝ := fun t ↦ X₂ t / r_cyl t
  have hu₁_d : ∀ t : ℝ, HasDerivAt u₁ (-(θ' t) * u₂ t) t := fun t ↦ by
    refine ((hX₁_d t).div (hr_d t) (hr_pos t).ne').congr_deriv ?_
    have hr2 := hr_sq_X t
    have hrel : r_cyl t ^ 2 * θ' t = X₁ t * ⟪deriv x t, e₂⟫ - X₂ t * ⟪deriv x t, e₁⟫ := hθ_rel t
    dsimp only [u₂]
    generalize θ' t = θv at hrel ⊢
    field_simp [(hr_pos t).ne']
    linear_combination X₂ t * hrel + ⟪deriv x t, e₁⟫ * hr2
  have hu₂_d : ∀ t : ℝ, HasDerivAt u₂ (θ' t * u₁ t) t := fun t ↦ by
    refine ((hX₂_d t).div (hr_d t) (hr_pos t).ne').congr_deriv ?_
    have hr2 := hr_sq_X t
    have hrel : r_cyl t ^ 2 * θ' t = X₁ t * ⟪deriv x t, e₂⟫ - X₂ t * ⟪deriv x t, e₁⟫ := hθ_rel t
    dsimp only [u₁]
    generalize θ' t = θv at hrel ⊢
    field_simp [(hr_pos t).ne']
    linear_combination -X₁ t * hrel + ⟪deriv x t, e₂⟫ * hr2
  have hg₁ : ∀ t : ℝ, u₁ t * Real.cos (θ_cyl t) + u₂ t * Real.sin (θ_cyl t) = 1 := fun t ↦ by
    have hc := eq_const_of_hasDerivAt_zero (fun s ↦
      (((hu₁_d s).fun_mul (hθ_der s).cos).fun_add
        ((hu₂_d s).fun_mul (hθ_der s).sin)).congr_deriv (by ring)) t
    have h0 : u₁ 0 * Real.cos (θ_cyl 0) + u₂ 0 * Real.sin (θ_cyl 0) = 1 := by
      have hX10 : X₁ 0 = r_cyl 0 := by
        dsimp [X₁]; rw [hxp0, real_inner_smul_left, hframe.inner_t_t, mul_one]
      have hX20 : X₂ 0 = 0 := by
        dsimp [X₂]; rw [hxp0, real_inner_smul_left, hframe.inner_t_n, mul_zero]
      have hθ0 : θ_cyl 0 = 0 := by simp [θ_cyl, ellipticPiInc_def]
      simp [u₁, u₂, hX10, hX20, hθ0, div_self (hr_pos 0).ne']
    exact hc.trans h0
  have hg₂ : ∀ t : ℝ, -(u₁ t * Real.sin (θ_cyl t)) + u₂ t * Real.cos (θ_cyl t) = 0 := fun t ↦ by
    have hc := eq_const_of_hasDerivAt_zero (fun s ↦
      ((((hu₁_d s).fun_mul (hθ_der s).sin).neg).fun_add
        ((hu₂_d s).fun_mul (hθ_der s).cos)).congr_deriv (by ring)) t
    have h0 : -(u₁ 0 * Real.sin (θ_cyl 0)) + u₂ 0 * Real.cos (θ_cyl 0) = 0 := by
      have hX20 : X₂ 0 = 0 := by
        dsimp [X₂]; rw [hxp0, real_inner_smul_left, hframe.inner_t_n, mul_zero]
      have hθ0 : θ_cyl 0 = 0 := by simp [θ_cyl, ellipticPiInc_def]
      simp [u₂, hX20, hθ0]
    exact hc.trans h0
  have hθ_mon : θ_cyl T - θ_cyl 0 =
      (b / (ω * ‖p₀‖)) * (legendreK k + Bm * legendrePic k n) := by
    have hθ0 : θ_cyl 0 = 0 := by simp [θ_cyl, ellipticPiInc_def]
    rw [hθ0, sub_zero]
    dsimp [θ_cyl]
    have hωT : ω * T = 2 * legendreK k := by dsimp [T]; field_simp [hω.ne']
    rw [hωT, ellipticPiInc_two_mul_legendreK hk hn_lt]
    dsimp [T]; field_simp [hω.ne', hnorm_pos.ne']
  refine ⟨hn_lt, hr_pos, ⟨e₁, e₂, hframe, hxp0, fun t ↦ ?_⟩, hθ_mon⟩
  have hcs := Real.sin_sq_add_cos_sq (θ_cyl t)
  have hu1_eq : u₁ t = Real.cos (θ_cyl t) := by
    linear_combination Real.cos (θ_cyl t) * hg₁ t - Real.sin (θ_cyl t) * hg₂ t - u₁ t * hcs
  have hu2_eq : u₂ t = Real.sin (θ_cyl t) := by
    linear_combination Real.sin (θ_cyl t) * hg₁ t + Real.cos (θ_cyl t) * hg₂ t - u₂ t * hcs
  have hX1_eq : X₁ t = r_cyl t * Real.cos (θ_cyl t) := by
    dsimp [u₁] at hu1_eq; exact ((div_eq_iff (hr_pos t).ne').mp hu1_eq).trans (mul_comm _ _)
  have hX2_eq : X₂ t = r_cyl t * Real.sin (θ_cyl t) := by
    dsimp [u₂] at hu2_eq; exact ((div_eq_iff (hr_pos t).ne').mp hu2_eq).trans (mul_comm _ _)
  rw [hxp_exp t, hX1_eq, hX2_eq]

/-- **Axis-crossing case (`a² + b² = a`, Appendix A boundary)**: when `‖p₀‖² = a` (`0 < a < 1`,
`b ≠ 0`, `B = 0`, `n = 1`), the curve crosses the magnetic axis at `t = (2m + 1) K(k) / ω`, and
its perpendicular projection satisfies the globally smooth signed-polar formula
`x_perp(t) = 2 cn(ω t, k) (cos(b t / (2 ‖p₀‖)) e₁ + sin(b t / (2 ‖p₀‖)) e₂)`. -/
theorem prop_cylindrical_coords_axis_crossing {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hne : a ≠ 1 ∨ b ≠ 0)
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hf : IsSignedFrenetFrame x (deriv x) N B κ τ) (hp₀ : p 0 ≠ 0)
    (hb_eq : b = tripleProduct3 (p 0) (v 0) (deriv x 0))
    (ha_eq : a ^ 2 = ‖p 0‖ ^ 2 - b ^ 2) (heq_a : a ^ 2 + b ^ 2 = a)
    (hκ_sn : ∀ t : ℝ, κ t ^ 2 = (1 + a) ^ 2 -
      4 * a * jacobiSn (monodromyModulus a b) (monodromyOmega a b * t) ^ 2) :
    let p₀ := p 0
    let k := monodromyModulus a b
    let ω := monodromyOmega a b
    let x₁ := (x 0 - v 0) + ‖p₀‖ ^ (-2 : ℤ) • cross3 (cross3 (deriv x 0) (v 0)) p₀
    let e₃ := ‖p₀‖⁻¹ • p₀
    let x_perp : ℝ → EuclideanR3 := fun t ↦ (x t - x₁) - ⟪x t - x₁, e₃⟫ • e₃
    let φ : ℝ → ℝ := fun t ↦ (b / (2 * ‖p₀‖)) * t
    ∃ e₁ e₂ : EuclideanR3, IsRightHandedFrame3 e₁ e₂ e₃ ∧ x_perp 0 = (2 : ℝ) • e₁ ∧
      ∀ t : ℝ, x_perp t =
        (2 * jacobiCn k (ω * t) * Real.cos (φ t)) • e₁ +
          (2 * jacobiCn k (ω * t) * Real.sin (φ t)) • e₂ := by
  intro p₀ k ω x₁ e₃ x_perp φ
  have hnorm_pos : 0 < ‖p₀‖ := norm_pos_iff.mpr hp₀
  have hP2_pos : 0 < ‖p₀‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hP2_eq_a : ‖p₀‖ ^ 2 = a := by linarith [ha_eq, heq_a]
  have ha_pos : 0 < a := hP2_eq_a ▸ hP2_pos
  have hk : k ^ 2 < 1 := monodromyModulus_sq_lt_one ha hne
  have hω : 0 < ω := monodromyOmega_pos ha b
  have hK : 0 < legendreK k := legendreK_pos hk
  have hmag := magnetic_frenet_and_radial_sq h hspd hf hp₀
  have hr_sq : ∀ t : ℝ, ‖x_perp t‖ ^ 2 = 4 * jacobiCn k (ω * t) ^ 2 := fun t ↦ by
    have hrt : b ^ 2 + κ t ^ 2 = ‖x_perp t‖ ^ 2 * ‖p₀‖ ^ 2 + b ^ 2 / ‖p₀‖ ^ 2 := by
      simpa only [← hb_eq] using hmag.2 t
    rw [hκ_sn t, hP2_eq_a] at hrt
    have hsn_cn : jacobiSn k (ω * t) ^ 2 = 1 - jacobiCn k (ω * t) ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k (ω * t)]
    have hb2 : b ^ 2 = a - a ^ 2 := by linarith [heq_a]
    have hrt' : a * (b ^ 2 + ((1 + a) ^ 2 - 4 * a * jacobiSn k (ω * t) ^ 2)) =
        a * (‖x_perp t‖ ^ 2 * a + b ^ 2 / a) := congrArg (a * ·) hrt
    rw [mul_add, mul_add, mul_div_cancel₀ _ ha_pos.ne'] at hrt'
    have hmul : a ^ 2 * ‖x_perp t‖ ^ 2 = a ^ 2 * (4 * jacobiCn k (ω * t) ^ 2) := by
      linear_combination -hrt' + (a - 1) * hb2 - 4 * a ^ 2 * hsn_cn
    exact mul_left_cancel₀ (pow_ne_zero 2 ha_pos.ne') hmul
  have he₃_norm : ‖e₃‖ = 1 := by
    dsimp [e₃]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
  have hxp_orth : ∀ t : ℝ, ⟪x_perp t, e₃⟫ = 0 := fun t ↦ by
    dsimp [x_perp]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₃_norm, one_pow,
      mul_one, sub_self]
  have hxp0_norm : ‖x_perp 0‖ = 2 := by
    have h0 := hr_sq 0
    simp only [mul_zero, jacobiCn_zero, one_pow, mul_one] at h0
    nlinarith [norm_nonneg (x_perp 0)]
  let e₁ : EuclideanR3 := (2 : ℝ)⁻¹ • x_perp 0
  let e₂ : EuclideanR3 := cross3 e₃ e₁
  have he₁_norm : ‖e₁‖ = 1 := by dsimp [e₁]; rw [norm_smul, hxp0_norm]; norm_num
  have he₃₁ : ⟪e₃, e₁⟫ = 0 := by
    dsimp [e₁]; rw [real_inner_smul_right, real_inner_comm, hxp_orth 0, mul_zero]
  have hframe : IsRightHandedFrame3 e₁ e₂ e₃ := by
    rw [isRightHandedFrame3_iff]
    refine ⟨he₁_norm, ?_, ?_, ?_⟩
    · dsimp [e₂]; rw [norm_cross3_of_inner_eq_zero he₃₁, he₃_norm, he₁_norm, mul_one]
    · dsimp [e₂]; exact inner_cross3_self e₃ e₁
    · dsimp [e₂]
      rw [cross3_cross3_right, real_inner_self_eq_norm_sq, he₁_norm, one_pow, one_smul,
        real_inner_comm, he₃₁, zero_smul, sub_zero]
  have hxp0 : x_perp 0 = (2 : ℝ) • e₁ := by dsimp [e₁]; rw [smul_smul]; norm_num
  let X₁ : ℝ → ℝ := fun t ↦ ⟪x_perp t, e₁⟫
  let X₂ : ℝ → ℝ := fun t ↦ ⟪x_perp t, e₂⟫
  have hxp_exp : ∀ t : ℝ, x_perp t = X₁ t • e₁ + X₂ t • e₂ := fun t ↦ by
    have h1 := hframe.eq_inner_smul_add (x_perp t)
    rw [real_inner_comm (x_perp t) e₃, hxp_orth t, zero_smul, add_zero,
      real_inner_comm (x_perp t) e₁, real_inner_comm (x_perp t) e₂] at h1
    exact h1
  have hX_sq : ∀ t : ℝ, X₁ t ^ 2 + X₂ t ^ 2 = 4 * jacobiCn k (ω * t) ^ 2 := fun t ↦ by
    rw [← hr_sq t, hxp_exp t]
    exact (norm_sq_linComb_of_frame hframe (X₁ t) (X₂ t)).symm
  have hX₁_d : ∀ t : ℝ, HasDerivAt X₁ ⟪deriv x t, e₁⟫ t := fun t ↦ by
    have hxd := ((isNormalBikeHam_iff.mp h).1.differentiable one_ne_zero t).hasDerivAt
    have h1 : X₁ = fun s ↦ ⟪x s - x₁, e₁⟫ := funext fun s ↦ by
      dsimp [X₁, x_perp]
      rw [inner_sub_left, real_inner_smul_left, hframe.inner_b_t, mul_zero, sub_zero]
    rw [h1]
    exact ((hxd.sub_const x₁).inner ℝ (hasDerivAt_const t e₁)).congr_deriv (by simp)
  have hX₂_d : ∀ t : ℝ, HasDerivAt X₂ ⟪deriv x t, e₂⟫ t := fun t ↦ by
    have hxd := ((isNormalBikeHam_iff.mp h).1.differentiable one_ne_zero t).hasDerivAt
    have h1 : X₂ = fun s ↦ ⟪x s - x₁, e₂⟫ := funext fun s ↦ by
      dsimp [X₂, x_perp]
      rw [inner_sub_left, real_inner_smul_left, hframe.inner_b_n, mul_zero, sub_zero]
    rw [h1]
    exact ((hxd.sub_const x₁).inner ℝ (hasDerivAt_const t e₂)).congr_deriv (by simp)
  have h2G : ∀ t : ℝ, ⟪deriv x t, p₀⟫ = (1 + a ^ 2 - κ t ^ 2) / 2 := fun t ↦ by
    have hp_f := p_eq_frenet_combo h hspd hf (by rw [← hb_eq]; exact ha_eq) t
    have hft := isSignedFrenetFrame_iff.mp hf t
    rw [show ⟪deriv x t, p₀⟫ = ⟪p 0, deriv x t⟫ from real_inner_comm _ _, hp_f]
    simp only [inner_sub_left, real_inner_smul_left, hft.1.inner_t_t, hft.1.inner_n_t,
      hft.1.inner_b_t, mul_one, mul_zero, sub_zero]
  have hdet_X : ∀ t : ℝ,
      X₁ t * ⟪deriv x t, e₂⟫ - X₂ t * ⟪deriv x t, e₁⟫ =
        (b / (2 * ‖p₀‖)) * (4 * jacobiCn k (ω * t) ^ 2) := fun t ↦ by
    have hcross_e3 : X₁ t * ⟪deriv x t, e₂⟫ - X₂ t * ⟪deriv x t, e₁⟫ =
        ⟪cross3 (x_perp t) (deriv x t), e₃⟫ :=
      cross3_perp_inner_e3 hframe (hxp_orth t)
    have hcross_p : ⟪cross3 (x_perp t) (deriv x t), e₃⟫ =
        -(‖p₀‖⁻¹ * ⟪cross3 (x t - x₁) p₀, deriv x t⟫) := by
      have hcr_eq : cross3 (x t - x₁) p₀ = cross3 (x_perp t) p₀ := by
        symm; dsimp [x_perp]
        rw [cross3_sub_left, cross3_smul_left, show cross3 e₃ p₀ = 0 by
          dsimp [e₃]; rw [cross3_smul_left, cross3_self, smul_zero], smul_zero, sub_zero]
      rw [hcr_eq, ← tripleProduct3_eq_inner_cross3_left, tripleProduct3_swap_right,
        tripleProduct3_eq_inner_cross3_left]
      dsimp [e₃]
      rw [cross3_smul_right, real_inner_smul_left]
    have hdot_mag : ⟪cross3 (x t - x₁) p₀, deriv x t⟫ =
        -b + (b / ‖p₀‖ ^ 2) * ⟪p₀, deriv x t⟫ := by
      have hm := congrArg (⟪·, deriv x t⟫) (hmag.1 t)
      rw [killingMagField_apply, inner_add_left, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hspd t, one_pow,
        mul_one, (isSignedFrenetFrame_iff.mp hf t).1.inner_b_t, mul_zero, sub_zero, ← hb_eq] at hm
      rw [neg_div] at hm
      linarith
    have hp_dx : ⟪p₀, deriv x t⟫ = a * (2 * jacobiSn k (ω * t) ^ 2 - 1) := by
      rw [real_inner_comm, h2G t, hκ_sn t]; ring
    have hsn_cn : jacobiSn k (ω * t) ^ 2 = 1 - jacobiCn k (ω * t) ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k (ω * t)]
    rw [hcross_e3, hcross_p, hdot_mag, hp_dx, hP2_eq_a]
    field_simp [hnorm_pos.ne', ha_pos.ne']
    linear_combination -4 * b * hsn_cn
  let ρ : ℝ → ℝ := fun t ↦ 2 * jacobiCn k (ω * t)
  have hρ_d : ∀ t : ℝ, HasDerivAt ρ (-2 * ω * jacobiSn k (ω * t) * jacobiDn k (ω * t)) t :=
    fun t ↦ by
      have hmul : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      have hcn0 := (hasDerivAt_jacobiCn hk (ω * t)).comp t hmul
      exact (hcn0.const_mul 2).congr_deriv (by ring)
  let U₁ : ℝ → ℝ := fun t ↦ X₁ t * Real.cos (φ t) + X₂ t * Real.sin (φ t)
  let U₂ : ℝ → ℝ := fun t ↦ -(X₁ t * Real.sin (φ t)) + X₂ t * Real.cos (φ t)
  have hφ_d : ∀ t : ℝ, HasDerivAt φ (b / (2 * ‖p₀‖)) t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul (b / (2 * ‖p₀‖))
  have hU_sq : ∀ t : ℝ, U₁ t ^ 2 + U₂ t ^ 2 = ρ t ^ 2 := fun t ↦ by
    have hcs := Real.sin_sq_add_cos_sq (φ t)
    dsimp [U₁, U₂, ρ]
    linear_combination (X₁ t ^ 2 + X₂ t ^ 2) * hcs + hX_sq t
  have hU_d : ∀ t : ℝ,
      HasDerivAt U₁ (⟪deriv x t, e₁⟫ * Real.cos (φ t) + ⟪deriv x t, e₂⟫ * Real.sin (φ t) +
        (b / (2 * ‖p₀‖)) * U₂ t) t ∧
      HasDerivAt U₂ (-(⟪deriv x t, e₁⟫ * Real.sin (φ t)) + ⟪deriv x t, e₂⟫ * Real.cos (φ t) -
        (b / (2 * ‖p₀‖)) * U₁ t) t := fun t ↦ by
    refine ⟨(((hX₁_d t).fun_mul (hφ_d t).cos).fun_add
      ((hX₂_d t).fun_mul (hφ_d t).sin)).congr_deriv (by dsimp [U₂]; ring),
      ((((hX₁_d t).fun_mul (hφ_d t).sin).neg).fun_add
      ((hX₂_d t).fun_mul (hφ_d t).cos)).congr_deriv (by dsimp [U₁]; ring)⟩
  have hU_det : ∀ t : ℝ,
      U₁ t * (-(⟪deriv x t, e₁⟫ * Real.sin (φ t)) + ⟪deriv x t, e₂⟫ * Real.cos (φ t) -
        (b / (2 * ‖p₀‖)) * U₁ t) -
      U₂ t * (⟪deriv x t, e₁⟫ * Real.cos (φ t) + ⟪deriv x t, e₂⟫ * Real.sin (φ t) +
        (b / (2 * ‖p₀‖)) * U₂ t) = 0 := fun t ↦ by
    have hcs := Real.sin_sq_add_cos_sq (φ t)
    dsimp [U₁, U₂]
    linear_combination (X₁ t * ⟪deriv x t, e₂⟫ - X₂ t * ⟪deriv x t, e₁⟫ -
      (b / (2 * ‖p₀‖)) * (X₁ t ^ 2 + X₂ t ^ 2)) * hcs + hdet_X t -
      (b / (2 * ‖p₀‖)) * hX_sq t
  have hU_sq_d : ∀ t : ℝ,
      U₁ t * (⟪deriv x t, e₁⟫ * Real.cos (φ t) + ⟪deriv x t, e₂⟫ * Real.sin (φ t) +
        (b / (2 * ‖p₀‖)) * U₂ t) +
      U₂ t * (-(⟪deriv x t, e₁⟫ * Real.sin (φ t)) + ⟪deriv x t, e₂⟫ * Real.cos (φ t) -
        (b / (2 * ‖p₀‖)) * U₁ t) =
      ρ t * (-2 * ω * jacobiSn k (ω * t) * jacobiDn k (ω * t)) := fun t ↦ by
    have h1 := (((hU_d t).1.pow 2).fun_add ((hU_d t).2.pow 2)).unique
      (((hρ_d t).pow 2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hU_sq s))
    linarith
  have hquot_zero : ∀ t : ℝ, ρ t ≠ 0 →
      HasDerivAt (fun s ↦ U₁ s / ρ s) 0 t ∧ HasDerivAt (fun s ↦ U₂ s / ρ s) 0 t := fun t hρne ↦ by
    refine ⟨((hU_d t).1.div (hρ_d t) hρne).congr_deriv ?_,
      ((hU_d t).2.div (hρ_d t) hρne).congr_deriv ?_⟩
    · rw [div_eq_zero_iff]; left
      have hsq := hU_sq t; have hdet := hU_det t; have hsd := hU_sq_d t
      have hmul : ρ t * ((((⟪deriv x t, e₁⟫ * Real.cos (φ t) +
          ⟪deriv x t, e₂⟫ * Real.sin (φ t) + b / (2 * ‖p₀‖) * U₂ t) * ρ t -
          U₁ t * (-2 * ω * jacobiSn k (ω * t) * jacobiDn k (ω * t))))) = 0 := by
        linear_combination -(⟪deriv x t, e₁⟫ * Real.cos (φ t) +
          ⟪deriv x t, e₂⟫ * Real.sin (φ t) + b / (2 * ‖p₀‖) * U₂ t) * hsq -
          U₂ t * hdet + U₁ t * hsd
      exact (mul_eq_zero.mp hmul).resolve_left hρne
    · rw [div_eq_zero_iff]; left
      have hsq := hU_sq t; have hdet := hU_det t; have hsd := hU_sq_d t
      have hmul : ρ t * ((-(⟪deriv x t, e₁⟫ * Real.sin (φ t)) +
          ⟪deriv x t, e₂⟫ * Real.cos (φ t) - b / (2 * ‖p₀‖) * U₁ t) * ρ t -
          U₂ t * (-2 * ω * jacobiSn k (ω * t) * jacobiDn k (ω * t))) = 0 := by
        linear_combination -(-(⟪deriv x t, e₁⟫ * Real.sin (φ t)) +
          ⟪deriv x t, e₂⟫ * Real.cos (φ t) - b / (2 * ‖p₀‖) * U₁ t) * hsq +
          U₁ t * hdet + U₂ t * hsd
      exact (mul_eq_zero.mp hmul).resolve_left hρne
  let L : ℤ → ℝ := fun m ↦ (2 * (m : ℝ) - 1) * legendreK k / ω
  let R : ℤ → ℝ := fun m ↦ (2 * (m : ℝ) + 1) * legendreK k / ω
  have hρ_ne_on : ∀ (m : ℤ) (t : ℝ), t ∈ Ioo (L m) (R m) → ρ t ≠ 0 := fun m t ht h0 ↦ by
    have hcn0 : jacobiCn k (ω * t) = 0 := by dsimp [ρ] at h0; linarith
    have ham_lt : (m : ℝ) * Real.pi - Real.pi / 2 < jacobiAm k (ω * t) ∧
        jacobiAm k (ω * t) < (m : ℝ) * Real.pi + Real.pi / 2 := by
      have hlo : (2 * (m : ℝ) - 1) * legendreK k < ω * t := by
        rw [mul_comm ω t]; exact (div_lt_iff₀ hω).mp ht.1
      have hhi : ω * t < (2 * (m : ℝ) + 1) * legendreK k := by
        rw [mul_comm ω t]; exact (lt_div_iff₀ hω).mp ht.2
      have hF_lo : legendreF ((m : ℝ) * Real.pi - Real.pi / 2) k =
          (2 * (m : ℝ) - 1) * legendreK k := by
        rw [show (m : ℝ) * Real.pi - Real.pi / 2 = -(Real.pi / 2) + (m : ℤ) * Real.pi by ring,
          legendreF_add_int_mul_pi hk, legendreF_neg, ← legendreK_def]
        ring
      have hF_hi : legendreF ((m : ℝ) * Real.pi + Real.pi / 2) k =
          (2 * (m : ℝ) + 1) * legendreK k := by
        rw [show (m : ℝ) * Real.pi + Real.pi / 2 = Real.pi / 2 + (m : ℤ) * Real.pi by ring,
          legendreF_add_int_mul_pi hk, ← legendreK_def]
        ring
      constructor
      · rw [← jacobiAm_legendreF hk ((m : ℝ) * Real.pi - Real.pi / 2), hF_lo]
        exact strictMono_jacobiAm k hlo
      · rw [← jacobiAm_legendreF hk ((m : ℝ) * Real.pi + Real.pi / 2), hF_hi]
        exact strictMono_jacobiAm k hhi
    rw [jacobiCn_def, Real.cos_eq_zero_iff] at hcn0
    obtain ⟨j, hj⟩ := hcn0
    have hlt1 : (m : ℝ) - 1 < j := by nlinarith [Real.pi_pos, ham_lt.1, hj]
    have hlt2 : (j : ℝ) < m := by nlinarith [Real.pi_pos, ham_lt.2, hj]
    have h1 : m - 1 < j := by exact_mod_cast hlt1
    have h2 : j < m := by exact_mod_cast hlt2
    omega
  have hstep : ∀ (m : ℤ),
      (∀ t ∈ Ioo (L m) (R m), U₁ t = ρ t ∧ U₂ t = 0) ↔
        (∀ t ∈ Ioo (L (m + 1)) (R (m + 1)), U₁ t = ρ t ∧ U₂ t = 0) := by
    intro m
    let tm : ℝ := R m
    have htm_eq : L (m + 1) = tm := by dsimp [tm, L, R]; push_cast; ring
    have hconst_on (j : ℤ) : ∃ α β : ℝ, ∀ t ∈ Ioo (L j) (R j),
        U₁ t = α * ρ t ∧ U₂ t = β * ρ t := by
      let c := (L j + R j) / 2
      have hLR : L j < R j := by dsimp [L, R]; exact div_lt_div_of_pos_right (by linarith) hω
      have hc : c ∈ Ioo (L j) (R j) := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
      refine ⟨U₁ c / ρ c, U₂ c / ρ c, fun t ht ↦ ?_⟩
      have h1 := eq_const_on_Ioo_of_hasDerivAt_zero
        (fun s hs ↦ (hquot_zero s (hρ_ne_on j s hs)).1) hc ht
      have h2 := eq_const_on_Ioo_of_hasDerivAt_zero
        (fun s hs ↦ (hquot_zero s (hρ_ne_on j s hs)).2) hc ht
      exact ⟨(div_eq_iff (hρ_ne_on j t ht)).mp h1, (div_eq_iff (hρ_ne_on j t ht)).mp h2⟩
    obtain ⟨α₁, β₁, h₁⟩ := hconst_on m
    obtain ⟨α₂, β₂, h₂⟩ := hconst_on (m + 1)
    have hρ'_tm : -2 * ω * jacobiSn k (ω * tm) * jacobiDn k (ω * tm) ≠ 0 := by
      have harg : ω * tm = legendreK k + 2 * (m : ℤ) * legendreK k := by
        dsimp [tm, R]; field_simp [hω.ne']; ring
      have hsn_sq : jacobiSn k (ω * tm) ^ 2 = 1 := by
        rw [harg, jacobiSn_def, jacobiAm_add_two_mul_int_mul_legendreK hk, jacobiAm_legendreK hk,
          show Real.pi / 2 + (m : ℝ) * Real.pi = Real.pi / 2 + (m : ℤ) * Real.pi by rfl,
          Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one, ← zpow_natCast, ← zpow_mul,
          mul_comm, zpow_mul]
        norm_num
      have hsn_ne : jacobiSn k (ω * tm) ≠ 0 := fun h0 ↦ by rw [h0] at hsn_sq; norm_num at hsn_sq
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hω.ne') hsn_ne)
        (jacobiDn_pos hk _).ne'
    have hslope_eq : ∀ {f : ℝ → ℝ} {f' c₁ c₂ : ℝ},
        HasDerivAt f f' tm →
        (∀ t ∈ Ioo (L m) tm, f t = c₁ * ρ t) →
        (∀ t ∈ Ioo tm (R (m + 1)), f t = c₂ * ρ t) → c₁ = c₂ := by
      intro f f' c₁ c₂ hf_d hf₁ hf₂
      have hLR1 : L m < tm := by dsimp [L, tm, R]; exact div_lt_div_of_pos_right (by linarith) hω
      have hLR2 : tm < R (m + 1) := by
        dsimp [tm, R]; push_cast; exact div_lt_div_of_pos_right (by linarith) hω
      have hd1 : HasDerivWithinAt f (c₁ * (-2 * ω * jacobiSn k (ω * tm) * jacobiDn k (ω * tm)))
          (Iic tm) tm := by
        have h_ev : f =ᶠ[𝓝[Iio tm] tm] fun s ↦ c₁ * ρ s :=
          Filter.eventually_of_mem (Ioo_mem_nhdsLT hLR1) fun s hs ↦ hf₁ s hs
        have h_at : f tm = c₁ * ρ tm := by
          have hl1 : Tendsto f (𝓝[<] tm) (𝓝 (f tm)) := hf_d.continuousAt.continuousWithinAt
          have hl2 : Tendsto (fun s ↦ c₁ * ρ s) (𝓝[<] tm) (𝓝 (c₁ * ρ tm)) :=
            (hρ_d tm).continuousAt.const_mul c₁ |>.continuousWithinAt
          exact tendsto_nhds_unique (hl1.congr' h_ev) hl2
        have h_iic : f =ᶠ[𝓝[Iic tm] tm] fun s ↦ c₁ * ρ s := by
          filter_upwards [Ioc_mem_nhdsLE hLR1] with s hs
          rcases lt_or_eq_of_le hs.2 with hlt | rfl
          · exact hf₁ s ⟨hs.1, hlt⟩
          · exact h_at
        exact (((hρ_d tm).const_mul c₁).hasDerivWithinAt).congr_of_eventuallyEq h_iic h_at
      have hd2 : HasDerivWithinAt f (c₂ * (-2 * ω * jacobiSn k (ω * tm) * jacobiDn k (ω * tm)))
          (Ici tm) tm := by
        have h_ev : f =ᶠ[𝓝[Ioi tm] tm] fun s ↦ c₂ * ρ s :=
          Filter.eventually_of_mem (Ioo_mem_nhdsGT hLR2) fun s hs ↦ hf₂ s hs
        have h_at : f tm = c₂ * ρ tm := by
          have hl1 : Tendsto f (𝓝[>] tm) (𝓝 (f tm)) := hf_d.continuousAt.continuousWithinAt
          have hl2 : Tendsto (fun s ↦ c₂ * ρ s) (𝓝[>] tm) (𝓝 (c₂ * ρ tm)) :=
            (hρ_d tm).continuousAt.const_mul c₂ |>.continuousWithinAt
          exact tendsto_nhds_unique (hl1.congr' h_ev) hl2
        have h_ici : f =ᶠ[𝓝[Ici tm] tm] fun s ↦ c₂ * ρ s := by
          filter_upwards [Ico_mem_nhdsGE hLR2] with s hs
          rcases lt_or_eq_of_le hs.1 with hlt | rfl
          · exact hf₂ s ⟨hlt, hs.2⟩
          · exact h_at
        exact (((hρ_d tm).const_mul c₂).hasDerivWithinAt).congr_of_eventuallyEq h_ici h_at
      have h1 : c₁ * (-2 * ω * jacobiSn k (ω * tm) * jacobiDn k (ω * tm)) = f' :=
        (hd1.derivWithin (uniqueDiffWithinAt_Iic tm)).symm.trans
          (hf_d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic tm))
      have h2 : c₂ * (-2 * ω * jacobiSn k (ω * tm) * jacobiDn k (ω * tm)) = f' :=
        (hd2.derivWithin (uniqueDiffWithinAt_Ici tm)).symm.trans
          (hf_d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici tm))
      exact mul_right_cancel₀ hρ'_tm (h1.trans h2.symm)
    have hα_eq : α₁ = α₂ := hslope_eq (hU_d tm).1 (fun t ht ↦ (h₁ t ht).1)
      (fun t ht ↦ (h₂ t (htm_eq ▸ ht)).1)
    have hβ_eq : β₁ = β₂ := hslope_eq (hU_d tm).2 (fun t ht ↦ (h₁ t ht).2)
      (fun t ht ↦ (h₂ t (htm_eq ▸ ht)).2)
    have hLR1 : L m < R m := by dsimp [L, R]; exact div_lt_div_of_pos_right (by linarith) hω
    have hLR2 : L (m + 1) < R (m + 1) := by
      dsimp [L, R]; exact div_lt_div_of_pos_right (by linarith) hω
    constructor
    · intro hm t ht
      let c := (L m + R m) / 2
      have hc : c ∈ Ioo (L m) (R m) := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
      have hα1 : α₁ = 1 :=
        mul_right_cancel₀ (hρ_ne_on m c hc) (by linarith [(hm c hc).1, (h₁ c hc).1])
      have hβ1 : β₁ = 0 :=
        mul_right_cancel₀ (hρ_ne_on m c hc) (by linarith [(hm c hc).2, (h₁ c hc).2])
      have ht2 := h₂ t ht
      rw [← hα_eq, hα1, ← hβ_eq, hβ1] at ht2
      exact ⟨by linarith [ht2.1], by linarith [ht2.2]⟩
    · intro hm1 t ht
      let c := (L (m + 1) + R (m + 1)) / 2
      have hc : c ∈ Ioo (L (m + 1)) (R (m + 1)) :=
        ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
      have hα2 : α₂ = 1 :=
        mul_right_cancel₀ (hρ_ne_on (m + 1) c hc) (by linarith [(hm1 c hc).1, (h₂ c hc).1])
      have hβ2 : β₂ = 0 :=
        mul_right_cancel₀ (hρ_ne_on (m + 1) c hc) (by linarith [(hm1 c hc).2, (h₂ c hc).2])
      have ht1 := h₁ t ht
      rw [hα_eq, hα2, hβ_eq, hβ2] at ht1
      exact ⟨by linarith [ht1.1], by linarith [ht1.2]⟩
  have hbase : ∀ t ∈ Ioo (L 0) (R 0), U₁ t = ρ t ∧ U₂ t = 0 := by
    have h0_mem : (0 : ℝ) ∈ Ioo (L 0) (R 0) := by
      dsimp [L, R]; push_cast
      exact ⟨by
        rw [show (2 * (0 : ℝ) - 1) * legendreK k / ω = -(legendreK k / ω) by ring]
        linarith [div_pos hK hω], by positivity⟩
    have hX10 : X₁ 0 = 2 := by
      dsimp [X₁]; rw [hxp0, real_inner_smul_left, hframe.inner_t_t, mul_one]
    have hX20 : X₂ 0 = 0 := by
      dsimp [X₂]; rw [hxp0, real_inner_smul_left, hframe.inner_t_n, mul_zero]
    have hU10 : U₁ 0 = 2 := by simp [U₁, φ, hX10, hX20]
    have hU20 : U₂ 0 = 0 := by simp [U₂, φ, hX10, hX20]
    have hρ0 : ρ 0 = 2 := by simp [ρ]
    intro t ht
    have h1 := eq_const_on_Ioo_of_hasDerivAt_zero
      (fun s hs ↦ (hquot_zero s (hρ_ne_on 0 s hs)).1) h0_mem ht
    have h2 := eq_const_on_Ioo_of_hasDerivAt_zero
      (fun s hs ↦ (hquot_zero s (hρ_ne_on 0 s hs)).2) h0_mem ht
    rw [hU10, hρ0, div_self two_ne_zero] at h1
    rw [hU20, zero_div] at h2
    exact ⟨(div_eq_iff (hρ_ne_on 0 t ht)).mp h1 |>.trans (one_mul _),
      (div_eq_iff (hρ_ne_on 0 t ht)).mp h2 |>.trans (zero_mul _)⟩
  have hall_Ioo : ∀ (m : ℤ) (t : ℝ), t ∈ Ioo (L m) (R m) → U₁ t = ρ t ∧ U₂ t = 0 := by
    intro m
    induction m using Int.induction_on with
    | zero => exact hbase
    | succ n ih => exact (hstep n).mp ih
    | pred n ih =>
      have hs := hstep (-n - 1)
      rw [show (-n - 1 : ℤ) + 1 = -n by ring] at hs
      exact hs.mpr ih
  have hall_U : ∀ t : ℝ, U₁ t = ρ t ∧ U₂ t = 0 := by
    let S : Set ℝ := ⋃ m : ℤ, Ioo (L m) (R m)
    have hS_dense : Dense S := by
      rw [Metric.dense_iff]
      intro t r hr
      let m : ℤ := ⌊(ω * t / legendreK k + 1) / 2⌋
      have hfl := Int.floor_le ((ω * t / legendreK k + 1) / 2)
      have hlt := Int.lt_floor_add_one ((ω * t / legendreK k + 1) / 2)
      have ht_ge : L m ≤ t := by
        dsimp [L]; rw [div_le_iff₀ hω]
        have : (2 * (m : ℝ) - 1) * legendreK k ≤ ω * t :=
          (le_div_iff₀ hK).mp (by linarith : 2 * (m : ℝ) - 1 ≤ ω * t / legendreK k)
        linarith
      have ht_lt : t < R m := by
        dsimp [R]; rw [lt_div_iff₀ hω]
        have : ω * t < (2 * (m : ℝ) + 1) * legendreK k :=
          (div_lt_iff₀ hK).mp (by linarith : ω * t / legendreK k < 2 * (m : ℝ) + 1)
        linarith
      by_cases hgt : L m < t
      · exact ⟨t, Metric.mem_ball_self hr, mem_iUnion.mpr ⟨m, hgt, ht_lt⟩⟩
      · have heq : t = L m := le_antisymm (not_lt.mp hgt) ht_ge
        let δ := min (r / 2) ((R m - L m) / 2)
        have hLR : L m < R m := by dsimp [L, R]; exact div_lt_div_of_pos_right (by linarith) hω
        have hδ : 0 < δ := lt_min (half_pos hr) (half_pos (sub_pos.mpr hLR))
        refine ⟨t + δ, ?_, mem_iUnion.mpr ⟨m, ?_, ?_⟩⟩
        · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
          linarith [min_le_left (r / 2) ((R m - L m) / 2)]
        · linarith
        · linarith [min_le_right (r / 2) ((R m - L m) / 2)]
    have hU1_c : Continuous (fun t ↦ U₁ t - ρ t) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hU_d t).1.continuousAt).sub
        (continuous_iff_continuousAt.mpr fun t ↦ (hρ_d t).continuousAt)
    have hU2_c : Continuous U₂ :=
      continuous_iff_continuousAt.mpr fun t ↦ (hU_d t).2.continuousAt
    intro t
    refine ⟨sub_eq_zero.mp (dense_eq_const_on hU1_c hS_dense (fun s hs ↦ ?_) t),
      dense_eq_const_on hU2_c hS_dense (fun s hs ↦ ?_) t⟩
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hs
      exact sub_eq_zero.mpr (hall_Ioo m s hm).1
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hs
      exact (hall_Ioo m s hm).2
  refine ⟨e₁, e₂, hframe, hxp0, fun t ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hall_U t
  have hcs := Real.sin_sq_add_cos_sq (φ t)
  have hX1_eq : X₁ t = ρ t * Real.cos (φ t) := by
    dsimp [U₁, U₂] at h1 h2
    linear_combination Real.cos (φ t) * h1 - Real.sin (φ t) * h2 - X₁ t * hcs
  have hX2_eq : X₂ t = ρ t * Real.sin (φ t) := by
    dsimp [U₁, U₂] at h1 h2
    linear_combination Real.sin (φ t) * h1 + Real.cos (φ t) * h2 - X₂ t * hcs
  rw [hxp_exp t, hX1_eq, hX2_eq]

end

end Papers.arxiv_2208_11242
