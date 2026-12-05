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

public import Papers.arxiv_2208_11242.Defs
public import Papers.arxiv_2208_11242.KirchhoffMagnetic
public import Papers.arxiv_2208_11242.Properties
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

/-!
# Explicit Elliptic Curvature Formulas and Euler's Soliton (Appendix A, Part 1)

Formalization of the first half of Appendix A of Gil Bor, Connor Jackman, and Serge Tabachnikov,
*"Bicycling geodesics are Kirchhoff rods"* (`arXiv:2208.11242`,
`DOI: 10.1088/1361-6544/acd613`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
* Relations between `ellipticEInc`, `ellipticPiInc` and TauCeti's `legendreE`, `legendrePi`,
  `legendreEc`, `legendrePic`.
* Proposition `prop:exp` (parts (a), (b), (c)): explicit Jacobi elliptic expressions and minimal
  periods for `κ²` and `κ` (with period doubling at `a = 1`).
* Euler's soliton (`a = 1, b = 0`): `κ(t) = ±2 / cosh(t - t₀)` and limit `2 cn(u, k) → 2 sech(u)`
  as `k → 1⁻`.
* Corollary `cor:range (c)–(d)` (`cor_range_c`, `cor_range_d`): unconditional mixed-sign torsion
  for `0 < a < 1, b > 0` and unconditional mixed-sign curvature for `a = 1, b > 0`.
-/

namespace Papers.arxiv_2208_11242

open Filter MeasureTheory Set InnerProductGeometry TauCeti.Real
open scoped EuclideanSpace RealInnerProductSpace Topology

public section

private lemma eq_const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ t : ℝ, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t 0

private lemma dense_eq_const_on {f : ℝ → ℝ} {S : Set ℝ} {c : ℝ}
    (hf : Continuous f) (hd : Dense S) (heq : EqOn f (fun _ ↦ c) S) : ∀ t : ℝ, f t = c := by
  intro t
  by_contra hne
  have hev : ∀ᶠ y in 𝓝 t, f y ≠ c := hf.continuousAt.eventually_ne hne
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  obtain ⟨y, hyB, hyS⟩ := Metric.dense_iff.mp hd t r hr
  exact hball hyB (heq hyS)

private lemma sign_const_of_ne_zero {f : ℝ → ℝ} (hf : Continuous f) (hne : ∀ t : ℝ, f t ≠ 0) :
    (∀ t : ℝ, 0 < f t) ∨ (∀ t : ℝ, f t < 0) := by
  rcases lt_trichotomy (f 0) 0 with h0 | h0 | h0
  · right; intro t
    by_contra hge; rw [not_lt] at hge
    obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hf.continuousOn
      (show (0 : ℝ) ∈ uIcc (f 0) (f t) by
        rw [Set.uIcc_of_le (h0.le.trans hge)]; exact ⟨h0.le, hge⟩)
    exact hne s hs
  · exact absurd h0 (hne 0)
  · left; intro t
    by_contra hle; rw [not_lt] at hle
    obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hf.continuousOn
      (show (0 : ℝ) ∈ uIcc (f t) (f 0) by
        rw [Set.uIcc_of_le (hle.trans h0.le)]; exact ⟨hle, h0.le⟩)
    exact hne s hs

/-! ### 1. Elliptic Parameters and Incomplete/Complete Integral Identities -/

section EllipticIntegrals

/-- For `0 ≤ a`, `monodromyOmega a b` is strictly positive. -/
lemma monodromyOmega_pos {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : 0 < monodromyOmega a b := by
  rw [monodromyOmega_def]
  have hpos : 0 < (a + 1) ^ 2 + b ^ 2 := by nlinarith
  exact div_pos (Real.sqrt_pos.mpr hpos) two_pos

/-- Squared formula `4 * monodromyOmega a b ^ 2 = (a + 1) ^ 2 + b ^ 2`. -/
lemma four_mul_monodromyOmega_sq (a b : ℝ) :
    4 * monodromyOmega a b ^ 2 = (a + 1) ^ 2 + b ^ 2 := by
  rw [monodromyOmega_def, div_pow, Real.sq_sqrt (by positivity)]
  ring

/-- For `0 ≤ a`, `(monodromyModulus a b) ^ 2 = 4 * a / ((a + 1) ^ 2 + b ^ 2)`. -/
lemma monodromyModulus_sq {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    monodromyModulus a b ^ 2 = monodromyModulusSq a b := by
  rw [monodromyModulus_def, Real.sq_sqrt]
  rw [monodromyModulusSq_def]
  positivity

/-- For `0 ≤ a` and `(a, b) ≠ (1, 0)`, `monodromyModulus a b ^ 2 < 1`. -/
lemma monodromyModulus_sq_lt_one {a b : ℝ} (ha : 0 ≤ a) (hne : a ≠ 1 ∨ b ≠ 0) :
    monodromyModulus a b ^ 2 < 1 := by
  rw [monodromyModulus_sq ha b]
  exact monodromyModulusSq_lt_one ha hne

/-- Identity `(monodromyModulus a b) ^ 2 * (monodromyOmega a b) ^ 2 = a` for `0 ≤ a`. -/
lemma monodromyModulus_sq_mul_omega_sq {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    monodromyModulus a b ^ 2 * monodromyOmega a b ^ 2 = a := by
  rw [monodromyModulus_sq ha b, monodromyModulusSq_def, monodromyOmega_def, div_pow,
    Real.sq_sqrt (by positivity)]
  have hden : (a + 1) ^ 2 + b ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
  field_simp [hden]
  ring

/-- For `k² < 1`, `ellipticEInc u k = legendreE (jacobiAm k u) k`. -/
theorem ellipticEInc_eq_legendreE_jacobiAm {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    ellipticEInc u k = legendreE (jacobiAm k u) k := by
  have hc : Continuous (fun s ↦ jacobiSn k s ^ 2) := (continuous_jacobiSn k).pow 2
  have hder : ∀ s : ℝ,
      HasDerivAt (fun x ↦ ellipticEInc x k - legendreE (jacobiAm k x) k) 0 s := fun s ↦ by
    have hE1 : HasDerivAt (fun x ↦ ellipticEInc x k) (1 - k ^ 2 * jacobiSn k s ^ 2) s := by
      have hI := (hc.integral_hasStrictDerivAt 0 s).hasDerivAt
      refine ((hasDerivAt_id s).fun_sub (hI.const_mul (k ^ 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp [ellipticEInc_def]) |>.congr_deriv ?_
      simp
    have hE2 : HasDerivAt (fun x ↦ legendreE (jacobiAm k x) k)
        (1 - k ^ 2 * jacobiSn k s ^ 2) s := by
      have hcomp := (hasDerivAt_legendreE k (jacobiAm k s)).comp s (hasDerivAt_jacobiAm hk s)
      refine hcomp.congr_deriv ?_
      rw [← jacobiSn_def, show (1 - k ^ 2 * jacobiSn k s ^ 2) ^ (1 / 2 : ℝ) =
        √(1 - k ^ 2 * jacobiSn k s ^ 2) from (Real.sqrt_eq_rpow _).symm, ← jacobiDn_def,
        ← sq, jacobiDn_sq hk.le]
    exact (hE1.fun_sub hE2).congr_deriv (sub_self _)
  have hc0 := eq_const_of_hasDerivAt_zero hder u
  have h0 : ellipticEInc 0 k - legendreE (jacobiAm k 0) k = 0 := by
    simp [ellipticEInc_def, legendreE_zero]
  rw [h0] at hc0
  exact sub_eq_zero.mp hc0

/-- Complete period formula `ellipticEInc (2 * legendreK k) k = 2 * legendreEc k`. -/
theorem ellipticEInc_two_mul_legendreK {k : ℝ} (hk : k ^ 2 < 1) :
    ellipticEInc (2 * legendreK k) k = 2 * legendreEc k := by
  rw [ellipticEInc_eq_legendreE_jacobiAm hk,
    show (2 * legendreK k : ℝ) = 0 + 2 * (1 : ℤ) * legendreK k by ring,
    jacobiAm_add_two_mul_int_mul_legendreK hk, jacobiAm_zero, zero_add]
  simpa using legendreE_int_mul_pi k 1

/-- For `k² < 1` and `n < 1`, `ellipticPiInc u n k = legendrePi (jacobiAm k u) k n`. -/
theorem ellipticPiInc_eq_legendrePi_jacobiAm {k n : ℝ} (hk : k ^ 2 < 1) (hn : n < 1) (u : ℝ) :
    ellipticPiInc u n k = legendrePi (jacobiAm k u) k n := by
  have hpos : ∀ s : ℝ, 0 < 1 - n * jacobiSn k s ^ 2 := fun s ↦ by
    have hsn1 : jacobiSn k s ^ 2 ≤ 1 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k s, sq_nonneg (jacobiCn k s)]
    have hsn0 : 0 ≤ jacobiSn k s ^ 2 := sq_nonneg _
    by_cases hn0 : 0 ≤ n <;> nlinarith
  have hc : Continuous (fun s ↦ (1 - n * jacobiSn k s ^ 2)⁻¹) :=
    (continuous_const.sub (continuous_const.mul ((continuous_jacobiSn k).pow 2))).inv₀
      (fun s ↦ (hpos s).ne')
  have hder : ∀ s : ℝ,
      HasDerivAt (fun x ↦ ellipticPiInc x n k - legendrePi (jacobiAm k x) k n) 0 s := fun s ↦ by
    have hP1 : HasDerivAt (fun x ↦ ellipticPiInc x n k) ((1 - n * jacobiSn k s ^ 2)⁻¹) s :=
      (hc.integral_hasStrictDerivAt 0 s).hasDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp [ellipticPiInc_def])
    have hP2 : HasDerivAt (fun x ↦ legendrePi (jacobiAm k x) k n)
        ((1 - n * jacobiSn k s ^ 2)⁻¹) s := by
      have hcomp := (hasDerivAt_legendrePi hk hn (jacobiAm k s)).comp s (hasDerivAt_jacobiAm hk s)
      refine hcomp.congr_deriv ?_
      rw [legendreF_integrand_eq_inv_sqrt, ← jacobiSn_def, ← jacobiDn_def,
        mul_assoc, inv_mul_cancel₀ (jacobiDn_pos hk s).ne', mul_one]
    exact (hP1.fun_sub hP2).congr_deriv (sub_self _)
  have hc0 := eq_const_of_hasDerivAt_zero hder u
  have h0 : ellipticPiInc 0 n k - legendrePi (jacobiAm k 0) k n = 0 := by
    simp [ellipticPiInc_def, legendrePi_zero]
  rw [h0] at hc0
  exact sub_eq_zero.mp hc0

/-- Complete period formula `ellipticPiInc (2 * legendreK k) n k = 2 * legendrePic k n`. -/
theorem ellipticPiInc_two_mul_legendreK {k n : ℝ} (hk : k ^ 2 < 1) (hn : n < 1) :
    ellipticPiInc (2 * legendreK k) n k = 2 * legendrePic k n := by
  rw [ellipticPiInc_eq_legendrePi_jacobiAm hk hn,
    show (2 * legendreK k : ℝ) = 0 + 2 * (1 : ℤ) * legendreK k by ring,
    jacobiAm_add_two_mul_int_mul_legendreK hk, jacobiAm_zero, zero_add]
  simpa using legendrePi_int_mul_pi hk hn 1

end EllipticIntegrals

/-! ### 2. Explicit Jacobi Formulas (`prop:exp`) and Euler's Soliton -/

section ExplicitCurvature

private lemma kappa_sq_bounds_of_ode {κ τ : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hode : bikeGeodesicODE κ τ a b univ) (t : ℝ) :
    (1 - a) ^ 2 ≤ κ t ^ 2 ∧ κ t ^ 2 ≤ (1 + a) ^ 2 := by
  have hkb := bikeGeodesicODE_eq_kbounds isOpen_univ hode t (mem_univ t)
  have hsq_nn : 0 ≤ (κ t ^ 2 + b ^ 2) * ((1 + a) ^ 2 - κ t ^ 2) * (κ t ^ 2 - (1 - a) ^ 2) := by
    rw [← hkb]; exact sq_nonneg _
  by_cases h0 : κ t ^ 2 + b ^ 2 = 0
  · have hk0 : κ t = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (κ t), sq_nonneg b])
    have hb0 : b = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (κ t), sq_nonneg b])
    obtain ⟨_, _, e3⟩ := (bikeGeodesicODE_iff.mp hode).2.2 t (mem_univ t)
    rw [hk0, hb0] at e3
    have ha1 : a = 1 := by
      have hsq : (1 - a ^ 2) ^ 2 + 4 * deriv κ t ^ 2 = 0 := by linarith
      have ha2 : a ^ 2 = 1 := by
        nlinarith [sq_nonneg (1 - a ^ 2), sq_nonneg (deriv κ t)]
      nlinarith [sq_eq_one_iff.mp ha2]
    rw [hk0, ha1]; norm_num
  · have hpos : 0 < κ t ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hprod : 0 ≤ ((1 + a) ^ 2 - κ t ^ 2) * (κ t ^ 2 - (1 - a) ^ 2) := by nlinarith
    have hord : (1 - a) ^ 2 ≤ (1 + a) ^ 2 := by nlinarith
    constructor <;> by_contra hbad <;> rw [not_le] at hbad
    · have : ((1 + a) ^ 2 - κ t ^ 2) * (κ t ^ 2 - (1 - a) ^ 2) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    · have : ((1 + a) ^ 2 - κ t ^ 2) * (κ t ^ 2 - (1 - a) ^ 2) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith

private noncomputable def halfCubicDeriv (a b u : ℝ) : ℝ :=
  (-(3 : ℝ) * u ^ 2 + 2 * (2 * (1 + a ^ 2) - b ^ 2) * u +
    2 * b ^ 2 * (1 + a ^ 2) - (1 - a ^ 2) ^ 2) / 2

private lemma hasDerivAt_kappa_sq_and_deriv {κ τ : ℝ → ℝ} {a b : ℝ}
    (hode : bikeGeodesicODE κ τ a b univ) (t : ℝ) :
    HasDerivAt (fun s ↦ κ s ^ 2) (deriv (fun u ↦ κ u ^ 2) t) t ∧
      HasDerivAt (fun s ↦ deriv (fun u ↦ κ u ^ 2) s) (halfCubicDeriv a b (κ t ^ 2)) t := by
  obtain ⟨hκ, _, hpt⟩ := bikeGeodesicODE_iff.mp hode
  have hκ' : ContDiff ℝ 2 κ := contDiffOn_univ.mp hκ
  have hdk1 : ∀ s : ℝ, HasDerivAt (fun u ↦ κ u ^ 2) (2 * κ s * deriv κ s) s := fun s ↦
    ((hκ'.differentiable (by norm_num) s).hasDerivAt.pow 2).congr_deriv (by ring)
  have hdk_eq : deriv (fun u ↦ κ u ^ 2) = fun s ↦ 2 * κ s * deriv κ s :=
    funext fun s ↦ (hdk1 s).deriv
  refine ⟨by rw [hdk_eq]; exact hdk1 t, ?_⟩
  have hk_d := (hκ'.differentiable (by norm_num) t).hasDerivAt
  have hdk_cd : ContDiff ℝ 1 (deriv κ) := ContDiff.deriv' (n := 1) hκ'
  have hdk_d := (hdk_cd.differentiable one_ne_zero t).hasDerivAt
  have hprod : HasDerivAt (fun s ↦ deriv (fun u ↦ κ u ^ 2) s)
      ((2 * deriv κ t) * deriv κ t + (2 * κ t) * deriv (deriv κ) t) t :=
    ((hk_d.const_mul 2).fun_mul hdk_d).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by rw [hdk_eq])
  refine hprod.congr_deriv ?_
  obtain ⟨e1, e2, e3⟩ := hpt t (mem_univ t)
  rw [show deriv (deriv κ) t = κ t * (τ t * (τ t - b) + (1 + a ^ 2 - κ t ^ 2) / 2) from e1]
  dsimp [halfCubicDeriv]
  linear_combination 2 * e3 + b * e2

private lemma sn_sq_deriv_and_second_deriv {k ω s₀ : ℝ} (hk : k ^ 2 < 1) (t : ℝ) :
    let u := ω * (t - s₀)
    HasDerivAt (fun s ↦ jacobiSn k (ω * (s - s₀)) ^ 2)
        (2 * ω * jacobiSn k u * jacobiCn k u * jacobiDn k u) t ∧
      HasDerivAt (fun s ↦ 2 * ω * jacobiSn k (ω * (s - s₀)) *
          jacobiCn k (ω * (s - s₀)) * jacobiDn k (ω * (s - s₀)))
        (ω ^ 2 * (2 - 4 * (1 + k ^ 2) * jacobiSn k u ^ 2 +
          6 * k ^ 2 * jacobiSn k u ^ 4)) t := by
  intro u
  have hlin : HasDerivAt (fun s ↦ ω * (s - s₀)) ω t := by
    have h := ((hasDerivAt_id t).sub_const s₀).const_mul ω
    simpa using h
  have hsn : HasDerivAt (fun s ↦ jacobiSn k (ω * (s - s₀)))
      (ω * jacobiCn k u * jacobiDn k u) t :=
    ((hasDerivAt_jacobiSn hk u).comp t hlin).congr_deriv (by ring)
  have hcn : HasDerivAt (fun s ↦ jacobiCn k (ω * (s - s₀)))
      (-ω * jacobiSn k u * jacobiDn k u) t :=
    ((hasDerivAt_jacobiCn hk u).comp t hlin).congr_deriv (by ring)
  have hdn : HasDerivAt (fun s ↦ jacobiDn k (ω * (s - s₀)))
      (-k ^ 2 * ω * jacobiSn k u * jacobiCn k u) t :=
    ((hasDerivAt_jacobiDn hk u).comp t hlin).congr_deriv (by ring)
  refine ⟨(hsn.pow 2).congr_deriv (by ring), ?_⟩
  have h1 := ((hsn.const_mul (2 * ω)).fun_mul hcn).fun_mul hdn
  refine h1.congr_deriv ?_
  have hsncn : jacobiCn k (ω * (t - s₀)) ^ 2 = 1 - jacobiSn k (ω * (t - s₀)) ^ 2 := by
    linarith [jacobiSn_sq_add_jacobiCn_sq k (ω * (t - s₀))]
  have hdn2 : jacobiDn k (ω * (t - s₀)) ^ 2 = 1 - k ^ 2 * jacobiSn k (ω * (t - s₀)) ^ 2 :=
    jacobiDn_sq hk.le (ω * (t - s₀))
  dsimp only [u]
  linear_combination
    2 * ω ^ 2 * (jacobiDn k (ω * (t - s₀)) ^ 2 - k ^ 2 * jacobiSn k (ω * (t - s₀)) ^ 2) * hsncn +
    2 * ω ^ 2 * (1 - 2 * jacobiSn k (ω * (t - s₀)) ^ 2) * hdn2

private lemma ell_w_ode_and_first_int {a b s₀ : ℝ} (ha : 0 ≤ a) (hne : a ≠ 1 ∨ b ≠ 0) :
    let k := monodromyModulus a b
    let ω := monodromyOmega a b
    let w : ℝ → ℝ := fun t ↦ (1 + a) ^ 2 - 4 * a * jacobiSn k (ω * (t - s₀)) ^ 2
    let w' : ℝ → ℝ := fun t ↦
      -8 * a * ω * jacobiSn k (ω * (t - s₀)) * jacobiCn k (ω * (t - s₀)) *
        jacobiDn k (ω * (t - s₀))
    (∀ t : ℝ, HasDerivAt w (w' t) t) ∧
    (∀ t : ℝ, HasDerivAt w' (halfCubicDeriv a b (w t)) t) ∧
    (∀ t : ℝ, w' t ^ 2 = (w t + b ^ 2) * ((1 + a) ^ 2 - w t) * (w t - (1 - a) ^ 2)) := by
  intro k ω w w'
  have hk : k ^ 2 < 1 := monodromyModulus_sq_lt_one ha hne
  have hkw : k ^ 2 * ω ^ 2 = a := monodromyModulus_sq_mul_omega_sq ha b
  have hw4 : 4 * ω ^ 2 = (a + 1) ^ 2 + b ^ 2 := four_mul_monodromyOmega_sq a b
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · exact ((hasDerivAt_const t ((1 + a) ^ 2)).sub
      ((sn_sq_deriv_and_second_deriv hk (s₀ := s₀) t).1.const_mul (4 * a))).congr_deriv
      (by simp; ring)
  · have h2 : HasDerivAt w'
        ((-4 * a) * (ω ^ 2 * (2 - 4 * (1 + k ^ 2) * jacobiSn k (ω * (t - s₀)) ^ 2 +
          6 * k ^ 2 * jacobiSn k (ω * (t - s₀)) ^ 4))) t :=
      ((sn_sq_deriv_and_second_deriv hk (s₀ := s₀) t).2.const_mul (-4 * a)
        ).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp [w']; ring)
    refine h2.congr_deriv ?_
    dsimp [w, halfCubicDeriv]
    linear_combination
      (-2 * a + 4 * a * jacobiSn k (ω * (t - s₀)) ^ 2) * hw4 +
      (16 * a * jacobiSn k (ω * (t - s₀)) ^ 2 - 24 * a * jacobiSn k (ω * (t - s₀)) ^ 4) * hkw
  · have hsncn : jacobiCn k (ω * (t - s₀)) ^ 2 = 1 - jacobiSn k (ω * (t - s₀)) ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k (ω * (t - s₀))]
    have hdn2 : jacobiDn k (ω * (t - s₀)) ^ 2 = 1 - k ^ 2 * jacobiSn k (ω * (t - s₀)) ^ 2 :=
      jacobiDn_sq hk.le _
    dsimp [w, w']
    linear_combination
      64 * a ^ 2 * ω ^ 2 * jacobiSn k (ω * (t - s₀)) ^ 2 *
        jacobiDn k (ω * (t - s₀)) ^ 2 * hsncn +
      64 * a ^ 2 * ω ^ 2 * jacobiSn k (ω * (t - s₀)) ^ 2 *
        (1 - jacobiSn k (ω * (t - s₀)) ^ 2) * hdn2 +
      16 * a ^ 2 * jacobiSn k (ω * (t - s₀)) ^ 2 *
        (1 - jacobiSn k (ω * (t - s₀)) ^ 2) * hw4 -
      64 * a ^ 2 * jacobiSn k (ω * (t - s₀)) ^ 4 *
        (1 - jacobiSn k (ω * (t - s₀)) ^ 2) * hkw

private lemma gronwall_second_order_cubic_unique {u u' w w' : ℝ → ℝ} {M A B C D : ℝ}
    (hc : ∀ s : ℝ, |u s| ≤ M ∧ |w s| ≤ M)
    (hu1 : ∀ t : ℝ, HasDerivAt u (u' t) t)
    (hu2 : ∀ t : ℝ, HasDerivAt u' (A * u t ^ 3 + B * u t ^ 2 + C * u t + D) t)
    (hw1 : ∀ t : ℝ, HasDerivAt w (w' t) t)
    (hw2 : ∀ t : ℝ, HasDerivAt w' (A * w t ^ 3 + B * w t ^ 2 + C * w t + D) t)
    {t₀ : ℝ} (hi0 : u t₀ = w t₀) (hi1 : u' t₀ = w' t₀) :
    ∀ t : ℝ, u t = w t ∧ u' t = w' t := by
  let z : ℝ → ℝ × ℝ := fun t ↦ (u t - w t, u' t - w' t)
  let K : ℝ := 1 + |A| * (3 * M ^ 2) + |B| * (2 * M) + |C|
  have hM : 0 ≤ M := (abs_nonneg (u 0)).trans (hc 0).1
  intro t
  have hzd : ∀ s : ℝ,
      HasDerivAt z ((z s).2,
        (A * (u s ^ 2 + u s * w s + w s ^ 2) + B * (u s + w s) + C) * (z s).1) s := fun s ↦
    ((hu1 s).fun_sub (hw1 s)).prodMk (((hu2 s).fun_sub (hw2 s)).congr_deriv (by ring))
  have hzt := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (K := K)
    (a := min t₀ t) (b := max t₀ t) (c := t₀) (fun s _ ↦ (hzd s).hasDerivWithinAt)
    (fun s _ ↦ by
      have hm := hc s
      have h1 : |(z s).2| ≤ ‖z s‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (z s)
      have h2 : |(z s).1| ≤ ‖z s‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (z s)
      have hquad : |u s ^ 2 + u s * w s + w s ^ 2| ≤ 3 * M ^ 2 := by
        calc |u s ^ 2 + u s * w s + w s ^ 2|
            ≤ |u s ^ 2 + u s * w s| + |w s ^ 2| := abs_add_le _ _
          _ ≤ (|u s ^ 2| + |u s * w s|) + |w s ^ 2| := add_le_add (abs_add_le _ _) le_rfl
          _ = |u s| ^ 2 + |u s| * |w s| + |w s| ^ 2 := by simp [abs_mul, sq_abs]
          _ ≤ M ^ 2 + M * M + M ^ 2 := by nlinarith [hm.1, hm.2, abs_nonneg (u s), abs_nonneg (w s)]
          _ = 3 * M ^ 2 := by ring
      have hbd : |(A * (u s ^ 2 + u s * w s + w s ^ 2) + B * (u s + w s) + C) * (z s).1| ≤
          K * ‖z s‖ := by
        calc |(A * (u s ^ 2 + u s * w s + w s ^ 2) + B * (u s + w s) + C) * (z s).1|
            = |A * (u s ^ 2 + u s * w s + w s ^ 2) + B * (u s + w s) + C| * |(z s).1| :=
              abs_mul _ _
          _ ≤ (|A| * (3 * M ^ 2) + |B| * (2 * M) + |C|) * ‖z s‖ := by
              gcongr
              refine (abs_add_le _ _).trans (add_le_add
                ((abs_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl)
              · rw [abs_mul]
                exact mul_le_mul_of_nonneg_left hquad (abs_nonneg A)
              · rw [abs_mul]
                exact mul_le_mul_of_nonneg_left
                  ((abs_add_le _ _).trans (by linarith [hm.1, hm.2])) (abs_nonneg B)
          _ ≤ K * ‖z s‖ := by
              have hle : |A| * (3 * M ^ 2) + |B| * (2 * M) + |C| ≤ K := by dsimp [K]; linarith
              gcongr
      rw [Prod.norm_def, max_le_iff]
      refine ⟨by simpa [Real.norm_eq_abs] using h1.trans (le_mul_of_one_le_left
        (norm_nonneg _) (by dsimp [K]; linarith [mul_nonneg (abs_nonneg A) (by positivity :
          0 ≤ 3 * M ^ 2), mul_nonneg (abs_nonneg B) (by positivity : 0 ≤ 2 * M), abs_nonneg C])),
        by simpa [Real.norm_eq_abs] using hbd⟩)
    ⟨min_le_left _ _, le_max_left _ _⟩ (by simp [z, hi0, hi1]) t
    ⟨min_le_right _ _, le_max_right _ _⟩
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst hzt), sub_eq_zero.mp (congrArg Prod.snd hzt)⟩

/-- **Curvature squared explicit formula (`prop:exp (a)`, general `0 ≤ a`)**: for any solution
`(κ, τ)` of `bikeGeodesicODE κ τ a b univ` with `0 ≤ a` and `(a, b) ≠ (1, 0)`, there exists `t₀`
such that `κ(t)² = (1 + a)² - 4 a sn²(ω(t - t₀), k)`. -/
theorem prop_exp_sq_formula {κ τ : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hne : a ≠ 1 ∨ b ≠ 0)
    (hode : bikeGeodesicODE κ τ a b univ) :
    ∃ t₀ : ℝ, ∀ t : ℝ,
      κ t ^ 2 = (1 + a) ^ 2 -
        4 * a * jacobiSn (monodromyModulus a b) (monodromyOmega a b * (t - t₀)) ^ 2 := by
  let k := monodromyModulus a b
  let ω := monodromyOmega a b
  have hk : k ^ 2 < 1 := monodromyModulus_sq_lt_one ha hne
  have hω : 0 < ω := monodromyOmega_pos ha b
  by_cases ha0 : a = 0
  · refine ⟨0, fun t ↦ ?_⟩
    have hbd := kappa_sq_bounds_of_ode ha hode t
    rw [ha0] at hbd ⊢
    nlinarith
  · let f : ℝ → ℝ := fun s ↦ (1 + a) ^ 2 - 4 * a * jacobiSn k (ω * s) ^ 2
    have hf_cont : Continuous f :=
      continuous_const.sub (continuous_const.mul ((continuous_jacobiSn k).comp
        (continuous_const.mul continuous_id) |>.pow 2))
    have hf0 : f 0 = (1 + a) ^ 2 := by simp [f]
    have hfK : f (legendreK k / ω) = (1 - a) ^ 2 := by
      dsimp [f]
      rw [mul_div_cancel₀ _ hω.ne', jacobiSn_legendreK hk]
      ring
    have hbd0 := kappa_sq_bounds_of_ode ha hode 0
    have hmem : κ 0 ^ 2 ∈ uIcc (f (legendreK k / ω)) (f 0) := by
      rw [hf0, hfK, Set.uIcc_of_le (by nlinarith)]
      exact hbd0
    obtain ⟨s₁, _, hs₁⟩ := intermediate_value_uIcc (a := legendreK k / ω) (b := 0)
      hf_cont.continuousOn hmem
    let w_pos : ℝ → ℝ := fun t ↦ (1 + a) ^ 2 - 4 * a * jacobiSn k (ω * (t + s₁)) ^ 2
    let wp_pos : ℝ → ℝ := fun t ↦
      -8 * a * ω * jacobiSn k (ω * (t + s₁)) * jacobiCn k (ω * (t + s₁)) *
        jacobiDn k (ω * (t + s₁))
    have h_pos := ell_w_ode_and_first_int (s₀ := -s₁) ha hne
    have hw_pos_eq : (fun t ↦ (1 + a) ^ 2 - 4 * a * jacobiSn k (ω * (t - -s₁)) ^ 2) = w_pos := by
      ext t; simp [w_pos, sub_neg_eq_add]
    have hwp_pos_eq : (fun t ↦ -8 * a * ω * jacobiSn k (ω * (t - -s₁)) *
        jacobiCn k (ω * (t - -s₁)) * jacobiDn k (ω * (t - -s₁))) = wp_pos := by
      ext t; simp [wp_pos, sub_neg_eq_add]
    have hsq_p : wp_pos 0 ^ 2 = deriv (fun u ↦ κ u ^ 2) 0 ^ 2 := by
      have h1 := h_pos.2.2 0
      rw [hwp_pos_eq, hw_pos_eq] at h1
      have h0 : w_pos 0 = κ 0 ^ 2 := by simpa [w_pos, f] using hs₁
      rw [h0] at h1
      exact h1.trans (bikeGeodesicODE_eq_kbounds isOpen_univ hode 0 (mem_univ 0)).symm
    have hcommon (s₀ : ℝ) :
        ∀ t : ℝ,
          |κ t ^ 2| ≤ (1 + a) ^ 2 ∧
            |(1 + a) ^ 2 - 4 * a * jacobiSn k (ω * (t - s₀)) ^ 2| ≤ (1 + a) ^ 2 := fun t ↦ by
      have hbt := kappa_sq_bounds_of_ode ha hode t
      have hsn0 : 0 ≤ jacobiSn k (ω * (t - s₀)) ^ 2 := sq_nonneg _
      have hsn1 : jacobiSn k (ω * (t - s₀)) ^ 2 ≤ 1 := by
        linarith [jacobiSn_sq_add_jacobiCn_sq k (ω * (t - s₀)),
          sq_nonneg (jacobiCn k (ω * (t - s₀)))]
      refine ⟨abs_le.mpr ⟨by linarith [sq_nonneg (κ t)], hbt.2⟩,
        abs_le.mpr ⟨by nlinarith [sq_nonneg (1 - a)], by nlinarith⟩⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_p with hwp_eq | hwp_neg
    · refine ⟨-s₁, fun t ↦ ?_⟩
      have hu := gronwall_second_order_cubic_unique (A := 0) (B := -(3 / 2 : ℝ))
        (C := 2 * (1 + a ^ 2) - b ^ 2) (D := (2 * b ^ 2 * (1 + a ^ 2) - (1 - a ^ 2) ^ 2) / 2)
        (hcommon (-s₁))
        (fun s ↦ (hasDerivAt_kappa_sq_and_deriv hode s).1)
        (fun s ↦ (hasDerivAt_kappa_sq_and_deriv hode s).2.congr_deriv (by
          simp [halfCubicDeriv]; ring))
        (fun s ↦ h_pos.1 s)
        (fun s ↦ (h_pos.2.1 s).congr_deriv (by simp [halfCubicDeriv]; ring))
        (t₀ := 0) (by simpa [f, sub_neg_eq_add] using hs₁.symm)
        (by simpa [wp_pos, sub_neg_eq_add] using hwp_eq.symm) t
      exact hu.1
    · have h_neg := ell_w_ode_and_first_int (s₀ := s₁) ha hne
      have h0_val : κ 0 ^ 2 = (1 + a) ^ 2 - 4 * a * jacobiSn k (ω * (0 - s₁)) ^ 2 := by
        simpa [f, zero_sub, mul_neg, jacobiSn_neg, neg_sq] using hs₁.symm
      have hd0_val : deriv (fun u ↦ κ u ^ 2) 0 =
          -8 * a * ω * jacobiSn k (ω * (0 - s₁)) * jacobiCn k (ω * (0 - s₁)) *
            jacobiDn k (ω * (0 - s₁)) := by
        rw [zero_sub, mul_neg, jacobiSn_neg, jacobiCn_neg, jacobiDn_neg]
        dsimp [wp_pos] at hwp_neg
        rw [zero_add] at hwp_neg
        linarith
      refine ⟨s₁, fun t ↦ ?_⟩
      have hu := gronwall_second_order_cubic_unique (A := 0) (B := -(3 / 2 : ℝ))
        (C := 2 * (1 + a ^ 2) - b ^ 2) (D := (2 * b ^ 2 * (1 + a ^ 2) - (1 - a ^ 2) ^ 2) / 2)
        (hcommon s₁)
        (fun s ↦ (hasDerivAt_kappa_sq_and_deriv hode s).1)
        (fun s ↦ (hasDerivAt_kappa_sq_and_deriv hode s).2.congr_deriv (by
          simp [halfCubicDeriv]; ring))
        (fun s ↦ h_neg.1 s)
        (fun s ↦ (h_neg.2.1 s).congr_deriv (by simp [halfCubicDeriv]; ring))
        (t₀ := 0) h0_val hd0_val t
      exact hu.1

/-- **Proposition `prop:exp (a)` (`main.tex:1376-1383`)**: for `a > 0` and `(a, b) ≠ (1, 0)`,
`κ(t)² = (1 + a)² - 4 a sn²(ω(t - t₀), k)` has least positive period `2 K(k) / ω`. -/
theorem prop_exp_a {κ τ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hne : a ≠ 1 ∨ b ≠ 0)
    (hode : bikeGeodesicODE κ τ a b univ) :
    let k := monodromyModulus a b
    let ω := monodromyOmega a b
    (∃ t₀ : ℝ, ∀ t : ℝ, κ t ^ 2 = (1 + a) ^ 2 - 4 * a * jacobiSn k (ω * (t - t₀)) ^ 2) ∧
      IsLeast {T : ℝ | 0 < T ∧ Function.Periodic (fun t ↦ κ t ^ 2) T} (2 * legendreK k / ω) := by
  intro k ω
  obtain ⟨t₀, ht₀⟩ := prop_exp_sq_formula ha.le hne hode
  have hk : k ^ 2 < 1 := monodromyModulus_sq_lt_one ha.le hne
  have hω : 0 < ω := monodromyOmega_pos ha.le b
  have hK : 0 < legendreK k := legendreK_pos hk
  refine ⟨⟨t₀, ht₀⟩, ⟨⟨div_pos (mul_pos two_pos hK) hω, fun t ↦ ?_⟩, fun P ⟨hP, hper⟩ ↦ ?_⟩⟩
  · dsimp only
    rw [ht₀, ht₀, show ω * (t + 2 * legendreK k / ω - t₀) =
      ω * (t - t₀) + 2 * legendreK k by field_simp [hω.ne']; ring,
      jacobiSn_antiperiodic hk, neg_sq]
  · have hmin : κ (t₀ + legendreK k / ω + P) ^ 2 = κ (t₀ + legendreK k / ω) ^ 2 :=
      hper (t₀ + legendreK k / ω)
    rw [ht₀, ht₀, show ω * (t₀ + legendreK k / ω - t₀) = legendreK k by
      field_simp [hω.ne']; ring, jacobiSn_legendreK hk, one_pow] at hmin
    have hsn_sq : jacobiSn k (ω * (t₀ + legendreK k / ω + P - t₀)) ^ 2 = 1 := by nlinarith
    have harg : ω * (t₀ + legendreK k / ω + P - t₀) = legendreK k + ω * P := by
      field_simp [hω.ne']; ring
    rw [harg] at hsn_sq
    rcases sq_eq_one_iff.mp hsn_sq with h1 | hneg1
    · obtain ⟨n, hn⟩ := (jacobiSn_eq_one_iff hk).mp h1
      have hn0 : (0 : ℝ) < n := by nlinarith [mul_pos hω hP]
      have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast (Int.cast_pos.mp hn0)
      have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hle : 4 * legendreK k ≤ ω * P := by nlinarith
      exact (div_le_iff₀ hω).mpr (by linarith)
    · have h1 : jacobiSn k (legendreK k + ω * P + 2 * legendreK k) = 1 := by
        rw [jacobiSn_antiperiodic hk, hneg1, neg_neg]
      obtain ⟨n, hn⟩ := (jacobiSn_eq_one_iff hk).mp h1
      have hn0 : (0 : ℝ) < n := by nlinarith [mul_pos hω hP]
      have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast (Int.cast_pos.mp hn0)
      have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hle : 2 * legendreK k ≤ ω * P := by nlinarith
      exact (div_le_iff₀ hω).mpr (by linarith)

/-- **Proposition `prop:exp (b)` (`main.tex:1385-1387`)**: for `0 < a` and `a ≠ 1`, `κ` has
constant nonzero sign and minimal positive period `T = 2 K(k) / ω`, equal to the period of
`κ²`, and `τ` is `T`-periodic. -/
theorem prop_exp_b {κ τ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hode : bikeGeodesicODE κ τ a b univ) :
    let k := monodromyModulus a b
    let ω := monodromyOmega a b
    let T := 2 * legendreK k / ω
    ((∀ t : ℝ, 0 < κ t) ∨ (∀ t : ℝ, κ t < 0)) ∧
      IsLeast {P : ℝ | 0 < P ∧ Function.Periodic κ P} T ∧
      Function.Periodic τ T := by
  intro k ω T
  have hk_ne : ∀ t : ℝ, κ t ≠ 0 := fun t h0 ↦ by
    have hbd := (kappa_sq_bounds_of_ode ha.le hode t).1
    rw [h0, zero_pow two_ne_zero] at hbd
    have hpos : 0 < (1 - a) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ha1))
    linarith
  have hκ_c : Continuous κ := contDiffOn_univ.mp (bikeGeodesicODE_iff.mp hode).1 |>.continuous
  have hsgn := sign_const_of_ne_zero hκ_c hk_ne
  obtain ⟨_, hleast_sq⟩ := prop_exp_a ha (Or.inl ha1) hode
  have hper_eq : {P : ℝ | 0 < P ∧ Function.Periodic κ P} =
      {P : ℝ | 0 < P ∧ Function.Periodic (fun t ↦ κ t ^ 2) P} := by
    ext P
    refine and_congr_right fun _ ↦ ⟨fun hP t ↦ by dsimp only; rw [hP t], fun hP t ↦ ?_⟩
    have hsq : κ (t + P) ^ 2 = κ t ^ 2 := hP t
    rcases hsgn with hp | hn
    · nlinarith [hp t, hp (t + P)]
    · nlinarith [hn t, hn (t + P)]
  have hτ_per : Function.Periodic τ T := fun t ↦ by
    have e2_0 := ((bikeGeodesicODE_iff.mp hode).2.2 t (mem_univ t)).2.1
    have e2_T := ((bikeGeodesicODE_iff.mp hode).2.2 (t + T) (mem_univ (t + T))).2.1
    have hsq : κ (t + T) ^ 2 = κ t ^ 2 := hleast_sq.1.2 t
    rw [hsq] at e2_T
    have h0 : κ t ^ 2 * (2 * (τ (t + T) - τ t)) = 0 := by linarith
    linarith [(mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 (hk_ne t))]
  exact ⟨hsgn, hper_eq ▸ hleast_sq, hτ_per⟩

/-- **Proposition `prop:exp (c)` (`main.tex:1389-1392`)**: for `a = 1` and `b ≠ 0`, `κ` has the
form `κ(t) = 2 cn(ω(t - t₀), k)`, is `T`-antiperiodic with `T = 2 K(k) / ω`, has minimal
positive period `2 T = 4 K(k) / ω`, and `τ ≡ b / 2`. -/
theorem prop_exp_c {κ τ : ℝ → ℝ} {b : ℝ} (hb : b ≠ 0)
    (hode : bikeGeodesicODE κ τ 1 b univ) :
    let k := monodromyModulus 1 b
    let ω := monodromyOmega 1 b
    let T := 2 * legendreK k / ω
    (∃ t₀ : ℝ, ∀ t : ℝ, κ t = 2 * jacobiCn k (ω * (t - t₀))) ∧
      Function.Antiperiodic κ T ∧
      IsLeast {P : ℝ | 0 < P ∧ Function.Periodic κ P} (2 * T) ∧
      (∀ t : ℝ, τ t = b / 2) := by
  intro k ω T
  have hk : k ^ 2 < 1 := monodromyModulus_sq_lt_one zero_le_one (Or.inr hb)
  have hω : 0 < ω := monodromyOmega_pos zero_le_one b
  have hK : 0 < legendreK k := legendreK_pos hk
  have hkw : k ^ 2 * ω ^ 2 = 1 := monodromyModulus_sq_mul_omega_sq zero_le_one b
  have hw4 : 4 * ω ^ 2 = 4 + b ^ 2 := by
    have h := four_mul_monodromyOmega_sq 1 b
    linarith
  obtain ⟨t₁, ht₁⟩ := prop_exp_sq_formula zero_le_one (Or.inr hb) hode
  have hκ_dense : Dense {t : ℝ | κ t ≠ 0} := by
    rw [Metric.dense_iff]
    intro t r hr
    by_cases h0 : κ t ≠ 0
    · exact ⟨t, Metric.mem_ball_self hr, h0⟩
    · rw [not_not] at h0
      have hder_sq : deriv κ t ^ 2 = b ^ 2 := by
        have h3 := ((bikeGeodesicODE_iff.mp hode).2.2 t (mem_univ t)).2.2
        rw [h0] at h3; linarith
      have hdk_ne : deriv κ t ≠ 0 := fun hz ↦
        hb (sq_eq_zero_iff.mp (by rw [← hder_sq, hz]; norm_num))
      have hd := ((contDiffOn_univ.mp (bikeGeodesicODE_iff.mp hode).1).differentiable
        (by norm_num) t).hasDerivAt
      have hlim : Tendsto (fun s ↦ (κ s - κ t) / (s - t)) (𝓝[≠] t) (𝓝 (deriv κ t)) :=
        (hasDerivAt_iff_tendsto_slope.mp hd).congr fun s ↦ by simp [slope_def_field]
      have hev : ∀ᶠ s in 𝓝[≠] t, (κ s - κ t) / (s - t) ≠ 0 := hlim.eventually_ne hdk_ne
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      let m := min (r / 2) (δ / 2)
      have hm_pos : 0 < m := lt_min (half_pos hr) (half_pos hδ)
      let s := t + m
      have hs_ne : s ≠ t := by linarith
      have hs_ball : dist s t < r := by
        rw [Real.dist_eq, show s - t = m by dsimp [s]; ring, abs_of_pos hm_pos]
        linarith [min_le_left (r / 2) (δ / 2)]
      have hs_nz : κ s ≠ 0 := fun hks ↦ by
        have hs_d : dist s t < δ := by
          rw [Real.dist_eq, show s - t = m by dsimp [s]; ring, abs_of_pos hm_pos]
          linarith [min_le_right (r / 2) (δ / 2)]
        have h1 := hball hs_d hs_ne
        simp [hks, h0] at h1
      exact ⟨s, hs_ball, hs_nz⟩
  have hτ_const : ∀ t : ℝ, τ t = b / 2 := fun t ↦ by
    have hτ_c : Continuous τ := contDiffOn_univ.mp (bikeGeodesicODE_iff.mp hode).2.1 |>.continuous
    refine dense_eq_const_on hτ_c hκ_dense (fun s hs ↦ ?_) t
    have e2 := ((bikeGeodesicODE_iff.mp hode).2.2 s (mem_univ s)).2.1
    have h0 : κ s ^ 2 * (2 * τ s - b) = 0 := by linarith
    linarith [(mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hs)]
  have hκt1_sq : κ t₁ ^ 2 = 4 := by simpa [ht₁ t₁] using (by ring : (1 + 1 : ℝ) ^ 2 = 4)
  let ε : ℝ := if κ t₁ = 2 then 1 else -1
  have hε_sq : ε ^ 2 = 1 := by by_cases h2 : κ t₁ = 2 <;> simp [ε, h2]
  have hκt1_eq : κ t₁ = 2 * ε := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hκt1_sq]; norm_num : κ t₁ ^ 2 = (2 : ℝ) ^ 2) with
      h2 | hm2
    · simp [ε, h2]
    · simp [ε, hm2]
  have hdk1 : deriv κ t₁ = 0 := by
    have e3 := ((bikeGeodesicODE_iff.mp hode).2.2 t₁ (mem_univ t₁)).2.2
    rw [hκt1_sq, hτ_const t₁] at e3
    nlinarith [sq_nonneg (deriv κ t₁)]
  let η : ℝ → ℝ := fun t ↦ 2 * ε * jacobiCn k (ω * (t - t₁))
  let η' : ℝ → ℝ := fun t ↦ -2 * ε * ω * jacobiSn k (ω * (t - t₁)) * jacobiDn k (ω * (t - t₁))
  have hcn_ode : ∀ t : ℝ, HasDerivAt η (η' t) t ∧
      HasDerivAt η' (-(1 / 2 : ℝ) * η t ^ 3 + (1 - b ^ 2 / 4) * η t) t := fun t ↦ by
    let u := ω * (t - t₁)
    have hlin : HasDerivAt (fun s ↦ ω * (s - t₁)) ω t := by
      have h := ((hasDerivAt_id t).sub_const t₁).const_mul ω
      simpa using h
    have hsn : HasDerivAt (fun s ↦ jacobiSn k (ω * (s - t₁)))
        (ω * jacobiCn k u * jacobiDn k u) t :=
      ((hasDerivAt_jacobiSn hk u).comp t hlin).congr_deriv (by ring)
    have hcn : HasDerivAt (fun s ↦ jacobiCn k (ω * (s - t₁)))
        (-ω * jacobiSn k u * jacobiDn k u) t :=
      ((hasDerivAt_jacobiCn hk u).comp t hlin).congr_deriv (by ring)
    have hdn : HasDerivAt (fun s ↦ jacobiDn k (ω * (s - t₁)))
        (-k ^ 2 * ω * jacobiSn k u * jacobiCn k u) t :=
      ((hasDerivAt_jacobiDn hk u).comp t hlin).congr_deriv (by ring)
    refine ⟨(hcn.const_mul (2 * ε)).congr_deriv (by dsimp [η']; ring), ?_⟩
    have h2 : HasDerivAt η'
        ((-2 * ε * ω) * (ω * jacobiCn k u * jacobiDn k u) * jacobiDn k u +
          (-2 * ε * ω * jacobiSn k u) * (-k ^ 2 * ω * jacobiSn k u * jacobiCn k u)) t :=
      ((hsn.const_mul (-2 * ε * ω)).fun_mul hdn).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp [η'])
    refine h2.congr_deriv ?_
    have hsncn : jacobiSn k (ω * (t - t₁)) ^ 2 = 1 - jacobiCn k (ω * (t - t₁)) ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k (ω * (t - t₁))]
    have hdn2 : jacobiDn k (ω * (t - t₁)) ^ 2 = 1 - k ^ 2 * jacobiSn k (ω * (t - t₁)) ^ 2 :=
      jacobiDn_sq hk.le _
    dsimp only [u, η]
    linear_combination
      -2 * ε * ω ^ 2 * jacobiCn k (ω * (t - t₁)) * hdn2 +
      4 * ε * k ^ 2 * ω ^ 2 * jacobiCn k (ω * (t - t₁)) * hsncn -
      (ε * jacobiCn k (ω * (t - t₁)) / 2) * hw4 +
      4 * ε * jacobiCn k (ω * (t - t₁)) * (1 - jacobiCn k (ω * (t - t₁)) ^ 2) * hkw +
      4 * ε * jacobiCn k (ω * (t - t₁)) ^ 3 * hε_sq
  have hκ_ode : ∀ t : ℝ, HasDerivAt κ (deriv κ t) t ∧
      HasDerivAt (deriv κ) (-(1 / 2 : ℝ) * κ t ^ 3 + (1 - b ^ 2 / 4) * κ t) t := fun t ↦ by
    obtain ⟨hκ, _, hpt⟩ := bikeGeodesicODE_iff.mp hode
    have hκ' : ContDiff ℝ 2 κ := contDiffOn_univ.mp hκ
    refine ⟨(hκ'.differentiable (by norm_num) t).hasDerivAt,
      (((ContDiff.deriv' (n := 1) hκ').differentiable one_ne_zero t).hasDerivAt).congr_deriv ?_⟩
    have e1 := (hpt t (mem_univ t)).1
    rw [hτ_const t] at e1
    linear_combination e1
  have hbd_κη : ∀ t : ℝ, |κ t| ≤ 2 ∧ |η t| ≤ 2 := fun t ↦ by
    have hsq := kappa_sq_bounds_of_ode zero_le_one hode t
    have hcn_sq : jacobiCn k (ω * (t - t₁)) ^ 2 ≤ 1 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k (ω * (t - t₁)),
        sq_nonneg (jacobiSn k (ω * (t - t₁)))]
    refine ⟨abs_le.mpr (abs_le_of_sq_le_sq' (by linarith) (by norm_num)),
      abs_le.mpr (abs_le_of_sq_le_sq' (by dsimp [η]; nlinarith) (by norm_num))⟩
  have hκ_eq_η : ∀ t : ℝ, κ t = η t := fun t ↦
    (gronwall_second_order_cubic_unique (A := -(1 / 2 : ℝ)) (B := 0) (C := 1 - b ^ 2 / 4) (D := 0)
      hbd_κη (fun s ↦ (hκ_ode s).1)
      (fun s ↦ (hκ_ode s).2.congr_deriv (by ring)) (fun s ↦ (hcn_ode s).1)
      (fun s ↦ (hcn_ode s).2.congr_deriv (by ring)) (t₀ := t₁)
      (by simp [η, hκt1_eq]) (by simp [η', hdk1]) t).1
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, ∀ t : ℝ, κ t = 2 * jacobiCn k (ω * (t - t₀)) := by
    by_cases h2 : κ t₁ = 2
    · exact ⟨t₁, fun t ↦ by simpa [η, ε, h2] using hκ_eq_η t⟩
    · refine ⟨t₁ - T, fun t ↦ ?_⟩
      have h1 := hκ_eq_η t
      have hε : ε = -1 := by simp [ε, h2]
      rw [h1]
      dsimp [η]
      rw [hε]
      have harg : ω * (t - (t₁ - T)) = ω * (t - t₁) + 2 * legendreK k := by
        dsimp [T]; field_simp [hω.ne']; ring
      rw [harg, jacobiCn_antiperiodic hk]
      ring
  have hanti : Function.Antiperiodic κ T := fun t ↦ by
    rw [ht₀, ht₀, show ω * (t + T - t₀) = ω * (t - t₀) + 2 * legendreK k by
      dsimp [T]; field_simp [hω.ne']; ring, jacobiCn_antiperiodic hk]
    ring
  refine ⟨⟨t₀, ht₀⟩, hanti, ⟨⟨mul_pos two_pos (div_pos (mul_pos two_pos hK) hω),
    hanti.periodic_two_mul⟩, fun P ⟨hP, hper⟩ ↦ ?_⟩, hτ_const⟩
  have hev := hper t₀
  rw [ht₀, ht₀, sub_self, mul_zero, jacobiCn_zero, mul_one,
    show ω * (t₀ + P - t₀) = ω * P by ring] at hev
  have hcn1 : jacobiCn k (ω * P) = 1 := by linarith
  rw [jacobiCn_def, Real.cos_eq_one_iff] at hcn1
  obtain ⟨m, hm⟩ := hcn1
  have hF : ω * P = (4 * (m : ℝ)) * legendreK k := by
    have := (jacobiAm_eq_iff hk).mp hm.symm
    rw [← this, show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
      legendreF_int_mul_pi hk (2 * m)]
    push_cast; ring
  have hm_pos : (0 : ℝ) < m := by nlinarith [mul_pos hω hP]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Int.cast_pos.mp hm_pos)
  have h4 : 4 * legendreK k ≤ ω * P := by nlinarith
  dsimp [T]
  rw [show 2 * (2 * legendreK k / ω) = 4 * legendreK k / ω by ring]
  exact (div_le_iff₀ hω).mpr (by linarith)

/-- **Euler soliton (`a = 1, b = 0`, `main.tex:1425-1426`)**: every non-vanishing solution of
`bikeGeodesicODE κ τ 1 0 univ` satisfies `κ(t) = ±2 / cosh(t - t₀)` and `τ ≡ 0`, matching the
limit `2 cn(u, k) → 2 sech(u)` as `k → 1⁻`. -/
theorem euler_soliton_of_ode {κ τ : ℝ → ℝ} (hode : bikeGeodesicODE κ τ 1 0 univ)
    (hnz : ∃ t : ℝ, κ t ≠ 0) :
    (∃ t₀ : ℝ, (∀ t : ℝ, κ t = 2 / Real.cosh (t - t₀)) ∨
      (∀ t : ℝ, κ t = -(2 / Real.cosh (t - t₀)))) ∧
      (∀ t : ℝ, τ t = 0) ∧
      ∀ u : ℝ, Tendsto (fun k ↦ 2 * jacobiCn k u) (𝓝[<] 1) (𝓝 (2 / Real.cosh u)) := by
  have hk_ne : ∀ t : ℝ, κ t ≠ 0 := by
    intro t₀ hκ0
    obtain ⟨t₁, ht₁⟩ := hnz
    apply ht₁
    have hdk0 : deriv κ t₀ = 0 := by
      have e3 := ((bikeGeodesicODE_iff.mp hode).2.2 t₀ (mem_univ t₀)).2.2
      rw [hκ0] at e3
      nlinarith [sq_nonneg (deriv κ t₀)]
    have hτ_c : Continuous τ := contDiffOn_univ.mp (bikeGeodesicODE_iff.mp hode).2.1 |>.continuous
    obtain ⟨Mτ, hMτ⟩ := (isCompact_Icc (a := min t₀ t₁) (b := max t₀ t₁)).bddAbove_image
      (hτ_c.norm.continuousOn)
    let M : ℝ := max Mτ 0
    let K : ℝ := 1 + M ^ 2 + 3
    let z : ℝ → ℝ × ℝ := fun t ↦ (κ t, deriv κ t)
    have hκ_cd : ContDiff ℝ 2 κ := contDiffOn_univ.mp (bikeGeodesicODE_iff.mp hode).1
    have hzd : ∀ s : ℝ,
        HasDerivAt z ((z s).2, (τ s ^ 2 + 1 - κ s ^ 2 / 2) * κ s) s := fun s ↦
      ((hκ_cd.differentiable (by norm_num) s).hasDerivAt).prodMk <|
        (((ContDiff.deriv' (n := 1) hκ_cd).differentiable one_ne_zero s).hasDerivAt).congr_deriv
          (by
            have e1 := ((bikeGeodesicODE_iff.mp hode).2.2 s (mem_univ s)).1
            linear_combination e1)
    have hzt := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (K := K)
      (a := min t₀ t₁) (b := max t₀ t₁) (c := t₀) (fun s _ ↦ (hzd s).hasDerivWithinAt)
      (fun s hs ↦ by
        have hsτ : |τ s| ≤ M := (hMτ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
        have hκ_bd : κ s ^ 2 ≤ 4 :=
          (kappa_sq_bounds_of_ode zero_le_one hode s).2.trans (by norm_num)
        have hcoeff : |τ s ^ 2 + 1 - κ s ^ 2 / 2| ≤ M ^ 2 + 3 := by
          calc |τ s ^ 2 + 1 - κ s ^ 2 / 2|
              ≤ |τ s ^ 2 + 1| + |κ s ^ 2 / 2| := abs_sub _ _
            _ ≤ (|τ s| ^ 2 + 1) + 2 := by
                rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
                nlinarith [sq_abs (τ s)]
            _ ≤ M ^ 2 + 3 := by nlinarith [sq_nonneg (|τ s| - M), abs_nonneg (τ s)]
        have h1 : |(z s).2| ≤ ‖z s‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (z s)
        have h2 : |(z s).1| ≤ ‖z s‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (z s)
        have hM_nn : 0 ≤ M := le_max_right _ _
        have hleK : M ^ 2 + 3 ≤ K := by dsimp [K]; linarith
        rw [Prod.norm_def, max_le_iff]
        refine ⟨by simpa [Real.norm_eq_abs] using h1.trans (le_mul_of_one_le_left
          (norm_nonneg _) (by dsimp [K]; linarith [sq_nonneg M])), ?_⟩
        simpa [Real.norm_eq_abs] using ((abs_mul _ _).le.trans
          (mul_le_mul hcoeff h2 (abs_nonneg _) (by positivity))).trans
          (mul_le_mul_of_nonneg_right hleK (norm_nonneg _)))
      ⟨min_le_left _ _, le_max_left _ _⟩ (by simp [z, hκ0, hdk0]) t₁
      ⟨min_le_right _ _, le_max_right _ _⟩
    exact congrArg Prod.fst hzt
  have hτ0 : ∀ t : ℝ, τ t = 0 := fun t ↦ by
    have e2 := ((bikeGeodesicODE_iff.mp hode).2.2 t (mem_univ t)).2.1
    have h0 : κ t ^ 2 * (2 * τ t) = 0 := by linarith
    linarith [(mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 (hk_ne t))]
  have hκ0_pos : 0 < |κ 0| := abs_pos.mpr (hk_ne 0)
  have hκ0_le : |κ 0| ≤ 2 := abs_le.mpr (abs_le_of_sq_le_sq'
    ((kappa_sq_bounds_of_ode zero_le_one hode 0).2.trans (by norm_num)) (by norm_num))
  have hlim : Tendsto (fun s ↦ 2 / Real.cosh s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_cosh_atTop
  obtain ⟨R, hR_lt, _⟩ := ((hlim.eventually (Iio_mem_nhds hκ0_pos)).and
    (eventually_gt_atTop (0 : ℝ))).exists
  let g : ℝ → ℝ := fun s ↦ 2 / Real.cosh s
  have hg_cont : Continuous g :=
    continuous_const.div Real.continuous_cosh (fun s ↦ (Real.cosh_pos s).ne')
  have hg0 : g 0 = 2 := by simp [g]
  obtain ⟨s₁, _, hs₁⟩ := intermediate_value_uIcc (a := R) (b := 0) hg_cont.continuousOn
    (by rw [Set.uIcc_of_le (by linarith [hg0, hR_lt])]; exact ⟨hR_lt.le, by linarith⟩)
  let ε : ℝ := if 0 < κ 0 then 1 else -1
  have hε_sq : ε ^ 2 = 1 := by by_cases hpos : 0 < κ 0 <;> simp [ε, hpos]
  have hκ0_eq : κ 0 = 2 * ε / Real.cosh s₁ := by
    have h0' : 2 / Real.cosh s₁ = |κ 0| := hs₁
    by_cases hpos : 0 < κ 0
    · simp only [ε, hpos, ↓reduceIte, mul_one]; exact (abs_of_pos hpos ▸ h0').symm
    · have hneg : κ 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hk_ne 0)
      simp only [ε, hpos, ↓reduceIte, mul_neg_one]
      rw [neg_div, h0', abs_of_neg hneg, neg_neg]
  have hdk0_sq : deriv κ 0 ^ 2 = (2 * ε * Real.sinh s₁ / Real.cosh s₁ ^ 2) ^ 2 := by
    have e3 := ((bikeGeodesicODE_iff.mp hode).2.2 0 (mem_univ 0)).2.2
    rw [hτ0 0, hκ0_eq, div_pow, mul_pow, hε_sq, mul_one] at e3
    rw [div_pow, mul_pow, mul_pow, hε_sq, mul_one]
    have hch := Real.cosh_sq_sub_sinh_sq s₁
    have hch_ne : Real.cosh s₁ ≠ 0 := (Real.cosh_pos s₁).ne'
    field_simp [hch_ne] at e3 ⊢
    linear_combination e3 / 4 + 4 * hch
  have sech_ode (t₀ : ℝ) :
      let η : ℝ → ℝ := fun t ↦ 2 * ε / Real.cosh (t - t₀)
      let η' : ℝ → ℝ := fun t ↦ -2 * ε * Real.sinh (t - t₀) / Real.cosh (t - t₀) ^ 2
      (∀ t : ℝ, HasDerivAt η (η' t) t) ∧
      (∀ t : ℝ, HasDerivAt η' (-(1 / 2 : ℝ) * η t ^ 3 + η t) t) ∧
      (∀ t : ℝ, |η t| ≤ 2) := by
    intro η η'
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · have hsub : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
      have hc0 := (Real.hasDerivAt_cosh (t - t₀)).comp t hsub
      have hc : HasDerivAt (fun s ↦ Real.cosh (s - t₀)) (Real.sinh (t - t₀)) t :=
        hc0.congr_deriv (mul_one _)
      refine ((hc.inv (Real.cosh_pos _).ne').const_mul (2 * ε)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [η, div_eq_mul_inv]) |>.congr_deriv ?_
      ring
    · have hsub : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
      have hsh0 := (Real.hasDerivAt_sinh (t - t₀)).comp t hsub
      have hsh : HasDerivAt (fun s ↦ Real.sinh (s - t₀)) (Real.cosh (t - t₀)) t :=
        hsh0.congr_deriv (mul_one _)
      have hc0 := (Real.hasDerivAt_cosh (t - t₀)).comp t hsub
      have hc : HasDerivAt (fun s ↦ Real.cosh (s - t₀)) (Real.sinh (t - t₀)) t :=
        hc0.congr_deriv (mul_one _)
      have hch : HasDerivAt (fun s ↦ Real.cosh (s - t₀) ^ 2)
          (2 * Real.cosh (t - t₀) * Real.sinh (t - t₀)) t :=
        (hc.pow 2).congr_deriv (by ring)
      have hd : HasDerivAt η'
          ((-2 * ε * Real.cosh (t - t₀) * Real.cosh (t - t₀) ^ 2 -
            -2 * ε * Real.sinh (t - t₀) * (2 * Real.cosh (t - t₀) * Real.sinh (t - t₀))) /
            (Real.cosh (t - t₀) ^ 2) ^ 2) t :=
        ((hsh.const_mul (-2 * ε)).div hch (pow_ne_zero 2 (Real.cosh_pos _).ne'))
          |>.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp [η'])
      refine hd.congr_deriv ?_
      have hch_ne : Real.cosh (t - t₀) ≠ 0 := (Real.cosh_pos _).ne'
      have hcs := Real.cosh_sq_sub_sinh_sq (t - t₀)
      have h_num : -2 * ε * Real.cosh (t - t₀) * Real.cosh (t - t₀) ^ 2 -
            -2 * ε * Real.sinh (t - t₀) * (2 * Real.cosh (t - t₀) * Real.sinh (t - t₀)) =
            (-4 * ε ^ 3 + 2 * ε * Real.cosh (t - t₀) ^ 2) * Real.cosh (t - t₀) := by
        linear_combination -4 * ε * Real.cosh (t - t₀) * hcs + 4 * ε * Real.cosh (t - t₀) * hε_sq
      rw [h_num]
      dsimp [η]
      field_simp [hch_ne]
      ring
    · have h1 : (1 : ℝ) ≤ Real.cosh (t - t₀) := by
        nlinarith [Real.cosh_sq_sub_sinh_sq (t - t₀), sq_nonneg (Real.sinh (t - t₀)),
          Real.cosh_pos (t - t₀)]
      have hcpos : 0 < Real.cosh (t - t₀) := Real.cosh_pos _
      rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hcpos,
        show |ε| = 1 from by by_cases h : 0 < κ 0 <;> simp [ε, h], mul_one]
      exact (div_le_iff₀ hcpos).mpr (by linarith)
  have hκ_ode : ∀ t : ℝ, HasDerivAt κ (deriv κ t) t ∧
      HasDerivAt (deriv κ) (-(1 / 2 : ℝ) * κ t ^ 3 + κ t) t := fun t ↦ by
    have hκ_cd : ContDiff ℝ 2 κ := contDiffOn_univ.mp (bikeGeodesicODE_iff.mp hode).1
    refine ⟨(hκ_cd.differentiable (by norm_num) t).hasDerivAt,
      (((ContDiff.deriv' (n := 1) hκ_cd).differentiable one_ne_zero t).hasDerivAt).congr_deriv ?_⟩
    have e1 := ((bikeGeodesicODE_iff.mp hode).2.2 t (mem_univ t)).1
    rw [hτ0 t] at e1
    linear_combination e1
  have hbd_κ : ∀ t : ℝ, |κ t| ≤ 2 := fun t ↦
    abs_le.mpr (abs_le_of_sq_le_sq'
      ((kappa_sq_bounds_of_ode zero_le_one hode t).2.trans (by norm_num)) (by norm_num))
  have ht₀ : ∃ t₀ : ℝ, ∀ t : ℝ, κ t = 2 * ε / Real.cosh (t - t₀) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdk0_sq with hpos | hneg
    · refine ⟨s₁, fun t ↦ ?_⟩
      have hs := sech_ode s₁
      have hu := gronwall_second_order_cubic_unique (A := -(1 / 2 : ℝ)) (B := 0) (C := 1) (D := 0)
        (fun s ↦ ⟨hbd_κ s, hs.2.2 s⟩)
        (fun s ↦ (hκ_ode s).1) (fun s ↦ (hκ_ode s).2.congr_deriv (by ring))
        hs.1 (fun s ↦ (hs.2.1 s).congr_deriv (by ring)) (t₀ := 0)
        (by simpa [Real.cosh_neg] using hκ0_eq)
        (by rw [zero_sub, Real.sinh_neg, Real.cosh_neg, hpos]; ring) t
      exact hu.1
    · refine ⟨-s₁, fun t ↦ ?_⟩
      have hs := sech_ode (-s₁)
      have hu := gronwall_second_order_cubic_unique (A := -(1 / 2 : ℝ)) (B := 0) (C := 1) (D := 0)
        (fun s ↦ ⟨hbd_κ s, hs.2.2 s⟩)
        (fun s ↦ (hκ_ode s).1) (fun s ↦ (hκ_ode s).2.congr_deriv (by ring))
        hs.1 (fun s ↦ (hs.2.1 s).congr_deriv (by ring)) (t₀ := 0)
        (by simpa [sub_neg_eq_add] using hκ0_eq)
        (by rw [zero_sub, neg_neg, hneg]; ring) t
      exact hu.1
  obtain ⟨t₀, ht₀_eq⟩ := ht₀
  refine ⟨⟨t₀, ?_⟩, hτ0, fun u ↦ ?_⟩
  · by_cases hp : 0 < κ 0
    · left; intro t; simpa [ε, hp] using ht₀_eq t
    · right; intro t; have h := ht₀_eq t; simp only [ε, hp, ↓reduceIte] at h; rw [h]; ring
  · have ht := (tendsto_jacobiCn_nhdsLT_one u).const_mul 2
    simpa [div_eq_mul_inv] using ht

/-- **Euler soliton for non-linear curves (`main.tex:1425-1426`)**: if a non-linear signed-Frenet
curve solves `bikeGeodesicODE` at `(a, b) = (1, 0)`, then `κ(t) = ±2 / cosh(t - t₀)` and `τ ≡ 0`. -/
theorem euler_soliton_of_isNonLinear {x N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hnl : IsNonLinearCurve x)
    (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    (hode : bikeGeodesicODE κ τ 1 0 univ) :
    (∃ t₀ : ℝ, (∀ t : ℝ, κ t = 2 / Real.cosh (t - t₀)) ∨
      (∀ t : ℝ, κ t = -(2 / Real.cosh (t - t₀)))) ∧
      (∀ t : ℝ, τ t = 0) := by
  have hnz : ∃ t : ℝ, κ t ≠ 0 := by
    by_contra hall; push Not at hall
    apply (isNonLinearCurve_iff.mp hnl)
    refine ⟨x 0, deriv x 0, fun t ↦ ⟨t, ?_⟩⟩
    have hdx_c : ∀ s : ℝ, deriv x s = deriv x 0 := fun s ↦ eq_const_of_hasDerivAt_zero (fun u ↦ by
      have hfu := isSignedFrenetFrame_iff.mp hf u
      simpa [hall u, zero_smul] using hfu.2.2.1) s
    have hsub := eq_const_of_hasDerivAt_zero (fun u ↦ by
      have hx_u : HasDerivAt (fun s ↦ x s - (x 0 + s • deriv x 0)) 0 u := by
        have hu := (hx.differentiable one_ne_zero u).hasDerivAt
        rw [hdx_c u] at hu
        have hl := (hasDerivAt_const u (x 0)).fun_add ((hasDerivAt_id u).smul_const (deriv x 0))
        exact (hu.fun_sub hl).congr_deriv (by simp)
      exact hx_u) t
    simp only [zero_smul, add_zero, sub_self] at hsub
    exact sub_eq_zero.mp hsub
  have h := euler_soliton_of_ode hode hnz
  exact ⟨h.1, h.2.1⟩

/-- **Corollary `cor:range (c)` (`main.tex:862`)**: for `a > 1, b > 0`, torsion is strictly
positive everywhere; for `0 < a < 1, b > 0`, torsion attains both strictly negative and strictly
positive values (`∃ t₁ t₂, τ t₁ < 0 ∧ 0 < τ t₂`); in both regimes (`a ≠ 1`), curvature is
nowhere vanishing. -/
theorem cor_range_c {κ τ : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hode : bikeGeodesicODE κ τ a b univ) :
    (a ≠ 1 → ∀ t : ℝ, κ t ≠ 0) ∧
    (1 < a → ∀ t : ℝ, 0 < τ t) ∧
    (0 < a → a < 1 → ∃ t₁ t₂ : ℝ, τ t₁ < 0 ∧ 0 < τ t₂) := by
  have hbd := bikeGeodesicODE_bounds_repaired ha hb.le hode
  refine ⟨fun hne t h0 ↦ ?_, fun ha1 t ↦ ?_, fun ha0 ha1 ↦ ?_⟩
  · have hsq := (hbd.1 t).1; rw [h0, zero_pow two_ne_zero] at hsq
    exact hne (by nlinarith [sq_nonneg (1 - a)])
  · have hτ := ((hbd.2.2.1 ha1).1 t).1
    have hpos : 0 < a * b / (1 + a) := div_pos (mul_pos (by linarith) hb) (by linarith)
    linarith
  · obtain ⟨⟨t₀, ht₀⟩, _⟩ := prop_exp_a ha0 (Or.inl ha1.ne) hode
    let k := monodromyModulus a b
    let ω := monodromyOmega a b
    have hk : k ^ 2 < 1 := monodromyModulus_sq_lt_one ha (Or.inl ha1.ne)
    have hω : 0 < ω := monodromyOmega_pos ha b
    refine ⟨t₀ + legendreK k / ω, t₀, ?_, ?_⟩
    · have hκ1 : κ (t₀ + legendreK k / ω) ^ 2 = (1 - a) ^ 2 := by
        have h1 := ht₀ (t₀ + legendreK k / ω)
        have harg : ω * (t₀ + legendreK k / ω - t₀) = legendreK k := by
          field_simp [hω.ne']; ring
        rw [harg, jacobiSn_legendreK hk] at h1
        linarith
      have h2 := ((bikeGeodesicODE_iff.mp hode).2.2 (t₀ + legendreK k / ω) (mem_univ _)).2.1
      rw [hκ1] at h2
      nlinarith [sq_pos_of_pos (sub_pos.mpr ha1), mul_pos ha0 hb]
    · have hκ2 : κ t₀ ^ 2 = (1 + a) ^ 2 := by
        simpa [sub_self, mul_zero, jacobiSn_zero] using ht₀ t₀
      have h2 := ((bikeGeodesicODE_iff.mp hode).2.2 t₀ (mem_univ t₀)).2.1
      rw [hκ2] at h2
      nlinarith [sq_pos_of_pos (by linarith : 0 < 1 + a), mul_pos ha0 hb]

/-- **Corollary `cor:range (d)` (`main.tex:864`)**: for `a = 1` and `b > 0`, torsion is the
constant `b / 2`, curvature unconditionally changes sign (`∃ t₁ t₂, κ t₁ < 0 ∧ 0 < κ t₂`), and
there exists an inflection point `t₀` with `κ t₀ = 0` and `(κ' t₀)² = b²`. -/
theorem cor_range_d {κ τ : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hode : bikeGeodesicODE κ τ 1 b univ) :
    (∀ t : ℝ, τ t = b / 2) ∧ (∃ t₁ t₂ : ℝ, κ t₁ < 0 ∧ 0 < κ t₂) ∧
    (∃ t₀ : ℝ, κ t₀ = 0 ∧ deriv κ t₀ ^ 2 = b ^ 2) := by
  obtain ⟨⟨t₀, ht₀⟩, hanti, _, hτ⟩ := prop_exp_c hb.ne' hode
  let k := monodromyModulus 1 b
  let ω := monodromyOmega 1 b
  let T := 2 * legendreK k / ω
  have hk : k ^ 2 < 1 := monodromyModulus_sq_lt_one zero_le_one (Or.inr hb.ne')
  have hω : 0 < ω := monodromyOmega_pos zero_le_one b
  have hκ0 : κ t₀ = 2 := by simpa [sub_self, mul_zero, jacobiCn_zero] using ht₀ t₀
  have hκT : κ (t₀ + T) = -2 := by rw [hanti t₀, hκ0]
  have hcnK : jacobiCn k (legendreK k) = 0 := by
    have h1 := jacobiSn_sq_add_jacobiCn_sq k (legendreK k)
    rw [jacobiSn_legendreK hk, one_pow] at h1
    exact sq_eq_zero_iff.mp (by linarith)
  have hκ_half : κ (t₀ + legendreK k / ω) = 0 := by
    have h1 := ht₀ (t₀ + legendreK k / ω)
    have harg : ω * (t₀ + legendreK k / ω - t₀) = legendreK k := by
      field_simp [hω.ne']; ring
    rw [harg, hcnK, mul_zero] at h1
    exact h1
  have hdk_sq : deriv κ (t₀ + legendreK k / ω) ^ 2 = b ^ 2 := by
    have h3 := ((bikeGeodesicODE_iff.mp hode).2.2 (t₀ + legendreK k / ω) (mem_univ _)).2.2
    rw [hκ_half] at h3; linarith
  exact ⟨hτ, ⟨t₀ + T, t₀, by linarith, by linarith⟩, ⟨t₀ + legendreK k / ω, hκ_half, hdk_sq⟩⟩

end ExplicitCurvature

end

end Papers.arxiv_2208_11242
