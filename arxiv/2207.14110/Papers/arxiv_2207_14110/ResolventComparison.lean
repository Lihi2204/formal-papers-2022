module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge González-Camus, "Well-posedness for
   Cauchy fractional problems involving discrete convolution operators", arXiv:2207.14110v2,
   https://arxiv.org/abs/2207.14110. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14110.ResolventKernels
public import Papers.arxiv_2207_14110.MarkovSemigroups

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Markov Resolvent Positivity, Comparison Bounds, and Fractional Resolvent Equations

Section 3 comparison bounds and fractional resolvent identities of Jorge González-Camus
(`arXiv:2207.14110v2`), in Lean with standard Lean axioms: coordinatewise positivity, exact
coordinate sums, $\ell^1$ norms, order monotonicity, and scalar comparison bounds for the shifted
and unshifted discrete convolution resolvent kernels $S_\beta$ and $P_\beta$ ($0 < \beta \le 1$)
under Markovian semigroup assumptions, together with the Volterra resolvent equations establishing
that $S_\beta$ yields a fractional resolvent family and $P_1$ yields an integral resolvent family.

## Main declarations

* Shifted Markov comparison (`b - ρ • 1`): `tsum_ofConv_exp_smul_eq_one`,
  `exp_smul_sub_smul_one`, `ofConv_resolventKernel_sub_nonneg`,
  `ofConv_integralResolventKernel_sub_nonneg`, `tsum_ofConv_resolventKernel_sub`,
  `tsum_ofConv_integralResolventKernel_sub`, `norm_resolventKernel_sub`,
  `norm_integralResolventKernel_sub`, `convOp_mono_of_nonneg`, `convOp_nonneg_of_nonneg`,
  `convOp_le_mul_tsum_of_nonneg`, `resolvent_shifted_mono`, `integralResolvent_shifted_mono`,
  `resolvent_shifted_le_scalar`, `integralResolvent_shifted_le_scalar`,
  `resolvent_shifted_le_of_le`.
* Unshifted ($\rho = 0$) corollaries and `IsMarkovSemigroup` wrappers:
  `scalarResolvent_zero_left`, `scalarIntegralResolvent_zero_left`,
  `ofConv_resolventKernel_nonneg`, `ofConv_integralResolventKernel_nonneg`,
  `tsum_ofConv_resolventKernel_eq_one`, `tsum_ofConv_integralResolventKernel`, `resolvent_mono`,
  `integralResolvent_mono`, `resolvent_nonneg`, `integralResolvent_nonneg`,
  `markovSemigroup_kernel_spec`, and `_of_isMarkov` wrappers.
* Fractional resolvent equations: `resolventKernel_resolvent_eq`,
  `isResolventFamily_convOp_resolventKernel`, `integralResolventKernel_resolvent_eq`,
  `isIntegralResolventFamily_convOp_integralResolventKernel_one`.

## Source correspondence

* `main.tex`: Section 2.4 (Definitions `\ref{def:2.6}`–
  `\ref{def:2.7}`) and Section 3 (`\eqref{Resolvent}`, `\eqref{IntegralResolvent}`, and
  Proposition `\eqref{cotaresolventeB}`–`\eqref{cotaintegralresolvente}`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval Real

namespace Papers.arxiv_2207_14110

/-! ### 1. Shifted Resolvent Positivity, Mass Identities, and Scalar Comparison -/

private def coordCLM (n : ℤ) : ConvL1 →L[ℝ] ℝ :=
  (lp.evalCLM ℝ (fun _ : Multiplicative ℤ ↦ ℝ) 1 (Multiplicative.ofAdd n)).comp
    (DiscreteConvolution.MonoidLpOneAlgebra.linearIsometryEquiv ℝ
      (Multiplicative ℤ)).toContinuousLinearEquiv.toContinuousLinearMap

private def totalMassLM : ConvL1 →ₗ[ℝ] ℝ where
  toFun a := ∑' n : ℤ, a.ofConv (Multiplicative.ofAdd n)
  map_add' a b := by
    simp only [DiscreteConvolution.MonoidLpOneAlgebra.ofConv_add_apply]
    exact (summable_ofConv_int a).tsum_add (summable_ofConv_int b)
  map_smul' c a := by
    simp only [DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply, RingHom.id_apply]
    exact ((summable_ofConv_int a).hasSum.const_smul c).tsum_eq

private def totalMassCLM : ConvL1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous totalMassLM 1 fun a ↦ by
    rw [one_mul]
    exact (norm_tsum_le_tsum_norm (summable_norm_ofConv_int a)).trans_eq (tsum_norm_ofConv_int a)

/-- Total mass of a Markov semigroup kernel equals `1`. -/
theorem tsum_ofConv_exp_smul_eq_one {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑' n : ℤ, (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) = 1 := by
  obtain ⟨hnn, hnorm⟩ := hb t ht
  calc (∑' n : ℤ, (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n))
      = ∑' n : ℤ, ‖(NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)‖ :=
        tsum_congr fun n ↦ (Real.norm_of_nonneg (hnn n)).symm
    _ = ‖NormedSpace.exp (t • b)‖ := tsum_norm_ofConv_int _
    _ = 1 := hnorm

/-- Splitting `NormedSpace.exp (τ • (b - ρ • 1))` as
`Real.exp (-ρ * τ) • NormedSpace.exp (τ • b)`. -/
theorem exp_smul_sub_smul_one (b : ConvL1) (ρ τ : ℝ) :
    NormedSpace.exp (τ • (b - ρ • (1 : ConvL1))) =
      Real.exp (-ρ * τ) • NormedSpace.exp (τ • b) := by
  let +nondep : NormedAlgebra ℚ ConvL1 := .restrictScalars ℚ ℝ ConvL1
  have hsplit : τ • (b - ρ • (1 : ConvL1)) = (-ρ * τ) • (1 : ConvL1) + τ • b := by
    rw [smul_sub, smul_smul, sub_eq_neg_add, ← neg_smul, ← neg_mul]; congr 2; ring
  rw [hsplit, NormedSpace.exp_add_of_commute (Commute.all _ _), NormedSpace.exp_real_smul_one,
    smul_mul_assoc, one_mul]

private lemma integrableOn_mw_exp_sub (b : ConvL1) (ρ : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (t : ℝ) : IntegrableOn (fun τ : ℝ ↦ mainardiWrightReal β τ •
      NormedSpace.exp ((τ * t ^ β) • (b - ρ • (1 : ConvL1)))) (Set.Ioi 0) := by
  simpa only [smul_smul, mul_comm _ (t ^ β)] using
    integrableOn_mainardiWrightReal_smul_exp_Ioi hβ0 hβ1 (t ^ β • (b - ρ • (1 : ConvL1)))

private lemma integrableOn_mul_mw_exp_sub (b : ConvL1) (ρ : ℝ) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (t : ℝ) : IntegrableOn (fun τ : ℝ ↦ (β * τ * mainardiWrightReal β τ) •
      NormedSpace.exp ((τ * t ^ β) • (b - ρ • (1 : ConvL1)))) (Set.Ioi 0) := by
  simpa only [smul_smul, mul_comm _ (t ^ β)] using
    integrableOn_mul_mainardiWrightReal_smul_exp_Ioi hβ0 hβ1 (t ^ β • (b - ρ • (1 : ConvL1)))

private lemma ofConv_exp_sub_nonneg {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) (ρ : ℝ) {s : ℝ} (hs : 0 ≤ s) (n : ℤ) :
    0 ≤ (NormedSpace.exp (s • (b - ρ • 1))).ofConv (Multiplicative.ofAdd n) := by
  rw [exp_smul_sub_smul_one, DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply]
  exact mul_nonneg (Real.exp_pos _).le ((hb s hs).1 n)

private lemma tsum_ofConv_exp_sub {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) (ρ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∑' n : ℤ, (NormedSpace.exp (s • (b - ρ • 1))).ofConv (Multiplicative.ofAdd n)) =
      Real.exp (-ρ * s) := by
  rw [exp_smul_sub_smul_one]; simp_rw [DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply,
    tsum_mul_left, tsum_ofConv_exp_smul_eq_one hb hs, mul_one]

/-- Coordinatewise nonnegativity of `resolventKernel (b - ρ • 1) β t`. -/
theorem ofConv_resolventKernel_sub_nonneg {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) (ρ : ℝ) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 ≤ t) (n : ℤ) :
    0 ≤ (resolventKernel (b - ρ • 1) β t).ofConv (Multiplicative.ofAdd n) := by
  rcases hβ1.eq_or_lt with rfl | hlt
  · rw [resolventKernel_one]; exact ofConv_exp_sub_nonneg hb ρ ht n
  · change 0 ≤ coordCLM n (resolventKernel (b - ρ • 1) β t)
    rw [resolventKernel_of_ne_one (b - ρ • 1) hlt.ne, ← ContinuousLinearMap.integral_comp_comm
      (coordCLM n) (integrableOn_mw_exp_sub b ρ hβ0 hlt t)]
    refine setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦ ?_
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (mainardiWrightReal_nonneg hβ0 hlt hτ.le)
      (ofConv_exp_sub_nonneg hb ρ (mul_nonneg hτ.le (Real.rpow_nonneg ht β)) n)

/-- Coordinatewise nonnegativity of `integralResolventKernel (b - ρ • 1) β t`. -/
theorem ofConv_integralResolventKernel_sub_nonneg {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) (ρ : ℝ) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 ≤ t) (n : ℤ) :
    0 ≤ (integralResolventKernel (b - ρ • 1) β t).ofConv (Multiplicative.ofAdd n) := by
  rcases hβ1.eq_or_lt with rfl | hlt
  · rw [integralResolventKernel_one]; exact ofConv_exp_sub_nonneg hb ρ ht n
  · rcases ht.eq_or_lt with rfl | hpos
    · rw [integralResolventKernel_of_ne_one_of_nonpos (b - ρ • 1) hlt.ne le_rfl,
        DiscreteConvolution.MonoidLpOneAlgebra.ofConv_zero_apply]
    · rw [integralResolventKernel_of_ne_one_of_pos (b - ρ • 1) hlt.ne hpos,
        DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply]
      change 0 ≤ t ^ (β - 1) * coordCLM n _
      rw [← ContinuousLinearMap.integral_comp_comm (coordCLM n)
        (integrableOn_mul_mw_exp_sub b ρ hβ0 hlt t)]
      refine mul_nonneg (Real.rpow_nonneg hpos.le _)
        (setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦ ?_)
      rw [map_smul, smul_eq_mul]
      exact mul_nonneg (mul_nonneg (mul_nonneg hβ0.le hτ.le)
        (mainardiWrightReal_nonneg hβ0 hlt hτ.le))
        (ofConv_exp_sub_nonneg hb ρ (mul_nonneg hτ.le (Real.rpow_nonneg hpos.le β)) n)

/-- Exact coordinate sum of `resolventKernel (b - ρ • 1) β t`. -/
theorem tsum_ofConv_resolventKernel_sub {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) (ρ : ℝ) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 ≤ t) :
    (∑' n : ℤ, (resolventKernel (b - ρ • 1) β t).ofConv (Multiplicative.ofAdd n)) =
      scalarResolvent β ρ t := by
  rcases hβ1.eq_or_lt with rfl | hlt
  · rw [resolventKernel_one, scalarResolvent_one]; exact tsum_ofConv_exp_sub hb ρ ht
  · rw [resolventKernel_of_ne_one (b - ρ • 1) hlt.ne, scalarResolvent_def,
      ← integral_mainardiWrightReal_mul_exp_Ioi hβ0 hlt (-ρ * t ^ β)]
    change totalMassCLM _ = _
    rw [← ContinuousLinearMap.integral_comp_comm totalMassCLM
      (integrableOn_mw_exp_sub b ρ hβ0 hlt t)]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    rw [map_smul, smul_eq_mul]
    change mainardiWrightReal β τ * (∑' n : ℤ,
      (NormedSpace.exp ((τ * t ^ β) • (b - ρ • 1))).ofConv (Multiplicative.ofAdd n)) = _
    rw [tsum_ofConv_exp_sub hb ρ (mul_nonneg hτ.le (Real.rpow_nonneg ht β))]; ring_nf

/-- Exact coordinate sum of `integralResolventKernel (b - ρ • 1) β t`. -/
theorem tsum_ofConv_integralResolventKernel_sub {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) (ρ : ℝ) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 ≤ t) :
    (∑' n : ℤ, (integralResolventKernel (b - ρ • 1) β t).ofConv (Multiplicative.ofAdd n)) =
      scalarIntegralResolvent β ρ t := by
  rcases hβ1.eq_or_lt with rfl | hlt
  · rw [integralResolventKernel_one, scalarIntegralResolvent_one]
    exact tsum_ofConv_exp_sub hb ρ ht
  · rcases ht.eq_or_lt with rfl | hpos
    · rw [integralResolventKernel_of_ne_one_of_nonpos (b - ρ • 1) hlt.ne le_rfl,
        scalarIntegralResolvent_def, Real.zero_rpow (by linarith : β - 1 ≠ 0), zero_mul]
      simp [DiscreteConvolution.MonoidLpOneAlgebra.ofConv_zero_apply]
    · rw [integralResolventKernel_of_ne_one_of_pos (b - ρ • 1) hlt.ne hpos,
        scalarIntegralResolvent_def,
        ← integral_mul_mainardiWrightReal_mul_exp_Ioi hβ0 hlt (-ρ * t ^ β)]
      simp_rw [DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply, tsum_mul_left]
      change t ^ (β - 1) * totalMassCLM _ = _
      rw [← ContinuousLinearMap.integral_comp_comm totalMassCLM
        (integrableOn_mul_mw_exp_sub b ρ hβ0 hlt t)]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      rw [map_smul, smul_eq_mul]
      change (β * τ * mainardiWrightReal β τ) * (∑' n : ℤ,
        (NormedSpace.exp ((τ * t ^ β) • (b - ρ • 1))).ofConv (Multiplicative.ofAdd n)) = _
      rw [tsum_ofConv_exp_sub hb ρ (mul_nonneg hτ.le (Real.rpow_nonneg hpos.le β))]; ring_nf

/-- Exact $\ell^1$ norm of `resolventKernel (b - ρ • 1) β t`. -/
theorem norm_resolventKernel_sub {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1)
    (ρ : ℝ) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) :
    ‖resolventKernel (b - ρ • 1) β t‖ = scalarResolvent β ρ t := by
  rw [← tsum_norm_ofConv_int, ← tsum_ofConv_resolventKernel_sub hb ρ hβ0 hβ1 ht]
  exact tsum_congr fun n ↦
    Real.norm_of_nonneg (ofConv_resolventKernel_sub_nonneg hb ρ hβ0 hβ1 ht n)

/-- Exact $\ell^1$ norm of `integralResolventKernel (b - ρ • 1) β t`. -/
theorem norm_integralResolventKernel_sub {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1)
    (ρ : ℝ) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) :
    ‖integralResolventKernel (b - ρ • 1) β t‖ = scalarIntegralResolvent β ρ t := by
  rw [← tsum_norm_ofConv_int, ← tsum_ofConv_integralResolventKernel_sub hb ρ hβ0 hβ1 ht]
  exact tsum_congr fun n ↦
    Real.norm_of_nonneg (ofConv_integralResolventKernel_sub_nonneg hb ρ hβ0 hβ1 ht n)

/-- Monotonicity of `convOp ∞ a` on $\ell^\infty(\mathbb{Z})$ when `a` has nonnegative
coordinates. -/
theorem convOp_mono_of_nonneg {a : ConvL1} (ha : ∀ m : ℤ, 0 ≤ a.ofConv (Multiplicative.ofAdd m))
    {φ ψ : lpSeq ∞} (hφψ : ∀ m : ℤ, φ m ≤ ψ m) (n : ℤ) :
    (convOp ∞ a φ) n ≤ (convOp ∞ a ψ) n := by
  rw [convOp_apply_eval, convOp_apply_eval]
  exact (summable_convOp_apply ∞ a φ n).tsum_le_tsum
    (fun j ↦ mul_le_mul_of_nonneg_left (hφψ j) (ha (n - j))) (summable_convOp_apply ∞ a ψ n)

/-- Positivity preservation of `convOp ∞ a` on $\ell^\infty(\mathbb{Z})$ when `a` has nonnegative
coordinates. -/
theorem convOp_nonneg_of_nonneg {a : ConvL1} (ha : ∀ m : ℤ, 0 ≤ a.ofConv (Multiplicative.ofAdd m))
    {φ : lpSeq ∞} (hφ : ∀ m : ℤ, 0 ≤ φ m) (n : ℤ) : 0 ≤ (convOp ∞ a φ) n := by
  simpa only [map_zero, lp.coeFn_zero, Pi.zero_apply] using
    convOp_mono_of_nonneg ha (φ := (0 : lpSeq ∞)) (ψ := φ) (fun m ↦ by simpa using hφ m) n

/-- Pointwise/$\ell^\infty$ scalar comparison bound for `convOp ∞ a`. -/
theorem convOp_le_mul_tsum_of_nonneg {a : ConvL1}
    (ha : ∀ m : ℤ, 0 ≤ a.ofConv (Multiplicative.ofAdd m)) {φ : lpSeq ∞} {M : ℝ}
    (hφ : ∀ m : ℤ, φ m ≤ M) (n : ℤ) :
    (convOp ∞ a φ) n ≤ M * ∑' m : ℤ, a.ofConv (Multiplicative.ofAdd m) := by
  calc (convOp ∞ a φ) n ≤ (convOp ∞ a (M • lpConstOne)) n := convOp_mono_of_nonneg ha (fun m ↦ by
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpConstOne_apply, mul_one]; exact hφ m) n
    _ = M * ∑' m : ℤ, a.ofConv (Multiplicative.ofAdd m) := by
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, convOp_lpConstOne]

/-- Order monotonicity of `convOp ∞ (resolventKernel (b - ρ • 1) β t)`. -/
theorem resolvent_shifted_mono {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) (ρ : ℝ) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 ≤ t) {φ ψ : lpSeq ∞} (hφψ : ∀ m : ℤ, φ m ≤ ψ m) (n : ℤ) :
    (convOp ∞ (resolventKernel (b - ρ • 1) β t) φ) n ≤
      (convOp ∞ (resolventKernel (b - ρ • 1) β t) ψ) n :=
  convOp_mono_of_nonneg (ofConv_resolventKernel_sub_nonneg hb ρ hβ0 hβ1 ht) hφψ n

/-- Order monotonicity of `convOp ∞ (integralResolventKernel (b - ρ • 1) β t)`. -/
theorem integralResolvent_shifted_mono {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) (ρ : ℝ) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 ≤ t) {φ ψ : lpSeq ∞} (hφψ : ∀ m : ℤ, φ m ≤ ψ m) (n : ℤ) :
    (convOp ∞ (integralResolventKernel (b - ρ • 1) β t) φ) n ≤
      (convOp ∞ (integralResolventKernel (b - ρ • 1) β t) ψ) n :=
  convOp_mono_of_nonneg (ofConv_integralResolventKernel_sub_nonneg hb ρ hβ0 hβ1 ht) hφψ n

/-- Repaired scalar comparison bound for the shifted resolvent. -/
theorem resolvent_shifted_le_scalar {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) (ρ : ℝ) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 ≤ t) {φ : lpSeq ∞} {M : ℝ} (hφ : ∀ m : ℤ, φ m ≤ M) (n : ℤ) :
    (convOp ∞ (resolventKernel (b - ρ • 1) β t) φ) n ≤ M * scalarResolvent β ρ t := by
  rw [← tsum_ofConv_resolventKernel_sub hb ρ hβ0 hβ1 ht]
  exact convOp_le_mul_tsum_of_nonneg (ofConv_resolventKernel_sub_nonneg hb ρ hβ0 hβ1 ht) hφ n

/-- Repaired scalar comparison bound for the shifted integral resolvent. -/
theorem integralResolvent_shifted_le_scalar {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) (ρ : ℝ) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 ≤ t) {φ : lpSeq ∞} {M : ℝ} (hφ : ∀ m : ℤ, φ m ≤ M) (n : ℤ) :
    (convOp ∞ (integralResolventKernel (b - ρ • 1) β t) φ) n ≤
      M * scalarIntegralResolvent β ρ t := by
  rw [← tsum_ofConv_integralResolventKernel_sub hb ρ hβ0 hβ1 ht]
  exact convOp_le_mul_tsum_of_nonneg
    (ofConv_integralResolventKernel_sub_nonneg hb ρ hβ0 hβ1 ht) hφ n

/-- Contraction bound `(convOp ∞ (resolventKernel (b - ρ • 1) β t) φ) n ≤ M` when `0 ≤ ρ` and
`0 ≤ M`. -/
theorem resolvent_shifted_le_of_le {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) {ρ β t M : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hρ : 0 ≤ ρ)
    (ht : 0 ≤ t) (hM : 0 ≤ M) {φ : lpSeq ∞} (hφ : ∀ m : ℤ, φ m ≤ M) (n : ℤ) :
    (convOp ∞ (resolventKernel (b - ρ • 1) β t) φ) n ≤ M :=
  (resolvent_shifted_le_scalar hb ρ hβ0 hβ1 ht hφ n).trans
    (mul_le_of_le_one_right hM (scalarResolvent_le_one hβ0 hβ1 hρ ht))

/-! ### 2. Unshifted (`ρ = 0`) Positivity, Monotonicity, and Markov Wrappers -/

/-- Unshifted scalar resolvent $S_\beta^0(t) = 1$. -/
@[simp] theorem scalarResolvent_zero_left (β t : ℝ) : scalarResolvent β 0 t = 1 := by
  rw [scalarResolvent_def, neg_zero, zero_mul, Real.mittagLeffler_zero, Real.Gamma_one, inv_one]

/-- Unshifted scalar integral resolvent $P_\beta^0(t) = t^{\beta - 1} / \Gamma(\beta)$. -/
@[simp] theorem scalarIntegralResolvent_zero_left (β t : ℝ) :
    scalarIntegralResolvent β 0 t = t ^ (β - 1) / Real.Gamma β := by
  rw [scalarIntegralResolvent_def, neg_zero, zero_mul, Real.mittagLeffler_zero, div_eq_mul_inv]

/-- Coordinatewise nonnegativity of the unshifted resolvent kernel `resolventKernel b β t`. -/
theorem ofConv_resolventKernel_nonneg {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 ≤ t) (n : ℤ) : 0 ≤ (resolventKernel b β t).ofConv (Multiplicative.ofAdd n) := by
  simpa only [zero_smul, sub_zero] using ofConv_resolventKernel_sub_nonneg hb 0 hβ0 hβ1 ht n

/-- Coordinatewise nonnegativity of the unshifted integral resolvent kernel
`integralResolventKernel b β t`. -/
theorem ofConv_integralResolventKernel_nonneg {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 ≤ t) (n : ℤ) :
    0 ≤ (integralResolventKernel b β t).ofConv (Multiplicative.ofAdd n) := by
  simpa only [zero_smul, sub_zero] using
    ofConv_integralResolventKernel_sub_nonneg hb 0 hβ0 hβ1 ht n

/-- Exact coordinate sum of `resolventKernel b β t` equals `1`. -/
theorem tsum_ofConv_resolventKernel_eq_one {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) :
    (∑' n : ℤ, (resolventKernel b β t).ofConv (Multiplicative.ofAdd n)) = 1 := by
  simpa only [zero_smul, sub_zero, scalarResolvent_zero_left] using
    tsum_ofConv_resolventKernel_sub hb 0 hβ0 hβ1 ht

/-- Exact coordinate sum of `integralResolventKernel b β t` equals
`t ^ (β - 1) / Real.Gamma β`. -/
theorem tsum_ofConv_integralResolventKernel {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) :
    (∑' n : ℤ, (integralResolventKernel b β t).ofConv (Multiplicative.ofAdd n)) =
      t ^ (β - 1) / Real.Gamma β := by
  simpa only [zero_smul, sub_zero, scalarIntegralResolvent_zero_left] using
    tsum_ofConv_integralResolventKernel_sub hb 0 hβ0 hβ1 ht

/-- Exact $\ell^1$ norm of `resolventKernel b β t` equals `1`. -/
theorem norm_resolventKernel_eq_one {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) :
    ‖resolventKernel b β t‖ = 1 := by
  simpa only [zero_smul, sub_zero, scalarResolvent_zero_left] using
    norm_resolventKernel_sub hb 0 hβ0 hβ1 ht

/-- Order monotonicity of `convOp ∞ (resolventKernel b β t)`. -/
theorem resolvent_mono {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t)
    {φ ψ : lpSeq ∞} (hφψ : ∀ m : ℤ, φ m ≤ ψ m) (n : ℤ) :
    (convOp ∞ (resolventKernel b β t) φ) n ≤ (convOp ∞ (resolventKernel b β t) ψ) n :=
  convOp_mono_of_nonneg (ofConv_resolventKernel_nonneg hb hβ0 hβ1 ht) hφψ n

/-- Order monotonicity of `convOp ∞ (integralResolventKernel b β t)`. -/
theorem integralResolvent_mono {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t)
    {φ ψ : lpSeq ∞} (hφψ : ∀ m : ℤ, φ m ≤ ψ m) (n : ℤ) :
    (convOp ∞ (integralResolventKernel b β t) φ) n ≤
      (convOp ∞ (integralResolventKernel b β t) ψ) n :=
  convOp_mono_of_nonneg (ofConv_integralResolventKernel_nonneg hb hβ0 hβ1 ht) hφψ n

/-- Positivity preservation of `convOp ∞ (resolventKernel b β t)`. -/
theorem resolvent_nonneg {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t)
    {φ : lpSeq ∞} (hφ : ∀ m : ℤ, 0 ≤ φ m) (n : ℤ) :
    0 ≤ (convOp ∞ (resolventKernel b β t) φ) n :=
  convOp_nonneg_of_nonneg (ofConv_resolventKernel_nonneg hb hβ0 hβ1 ht) hφ n

/-- Positivity preservation of `convOp ∞ (integralResolventKernel b β t)`. -/
theorem integralResolvent_nonneg {b : ConvL1} (hb : ∀ t : ℝ, 0 ≤ t →
    (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
      ‖NormedSpace.exp (t • b)‖ = 1) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t)
    {φ : lpSeq ∞} (hφ : ∀ m : ℤ, 0 ≤ φ m) (n : ℤ) :
    0 ≤ (convOp ∞ (integralResolventKernel b β t) φ) n :=
  convOp_nonneg_of_nonneg (ofConv_integralResolventKernel_nonneg hb hβ0 hβ1 ht) hφ n

/-- Kernel nonnegativity and unit-norm specification extracted from
`IsMarkovSemigroup Measure.count (convLpOneSemigroup b)`. -/
theorem markovSemigroup_kernel_spec {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) : ∀ t : ℝ, 0 ≤ t →
      (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • b)).ofConv (Multiplicative.ofAdd n)) ∧
        ‖NormedSpace.exp (t • b)‖ = 1 :=
  (isMarkovSemigroup_convLpOneSemigroup_iff b).mp hb

/-- Shifted resolvent scalar bound under `IsMarkovSemigroup`. -/
theorem resolvent_shifted_le_scalar_of_isMarkov {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) (ρ : ℝ) {β t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) {φ : lpSeq ∞} {M : ℝ}
    (hφ : ∀ m : ℤ, φ m ≤ M) (n : ℤ) :
    (convOp ∞ (resolventKernel (b - ρ • 1) β t) φ) n ≤ M * scalarResolvent β ρ t :=
  resolvent_shifted_le_scalar (markovSemigroup_kernel_spec hb) ρ hβ0 hβ1 ht hφ n

/-- Shifted integral resolvent scalar bound under `IsMarkovSemigroup`. -/
theorem integralResolvent_shifted_le_scalar_of_isMarkov {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) (ρ : ℝ) {β t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) {φ : lpSeq ∞} {M : ℝ}
    (hφ : ∀ m : ℤ, φ m ≤ M) (n : ℤ) :
    (convOp ∞ (integralResolventKernel (b - ρ • 1) β t) φ) n ≤
      M * scalarIntegralResolvent β ρ t :=
  integralResolvent_shifted_le_scalar (markovSemigroup_kernel_spec hb) ρ hβ0 hβ1 ht hφ n

/-- Shifted resolvent contraction bound under `IsMarkovSemigroup`. -/
theorem resolvent_shifted_le_of_le_of_isMarkov {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β t M : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (hM : 0 ≤ M)
    {φ : lpSeq ∞} (hφ : ∀ m : ℤ, φ m ≤ M) (n : ℤ) :
    (convOp ∞ (resolventKernel (b - ρ • 1) β t) φ) n ≤ M :=
  resolvent_shifted_le_of_le (markovSemigroup_kernel_spec hb) hβ0 hβ1 hρ ht hM hφ n

/-- Unshifted resolvent monotonicity under `IsMarkovSemigroup`. -/
theorem resolvent_mono_of_isMarkov {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {β t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) {φ ψ : lpSeq ∞} (hφψ : ∀ m : ℤ, φ m ≤ ψ m)
    (n : ℤ) :
    (convOp ∞ (resolventKernel b β t) φ) n ≤ (convOp ∞ (resolventKernel b β t) ψ) n :=
  resolvent_mono (markovSemigroup_kernel_spec hb) hβ0 hβ1 ht hφψ n

/-- Unshifted integral resolvent monotonicity under `IsMarkovSemigroup`. -/
theorem integralResolvent_mono_of_isMarkov {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {β t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) {φ ψ : lpSeq ∞} (hφψ : ∀ m : ℤ, φ m ≤ ψ m)
    (n : ℤ) :
    (convOp ∞ (integralResolventKernel b β t) φ) n ≤
      (convOp ∞ (integralResolventKernel b β t) ψ) n :=
  integralResolvent_mono (markovSemigroup_kernel_spec hb) hβ0 hβ1 ht hφψ n

/-- Unshifted resolvent nonnegativity under `IsMarkovSemigroup`. -/
theorem resolvent_nonneg_of_isMarkov {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {β t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) {φ : lpSeq ∞} (hφ : ∀ m : ℤ, 0 ≤ φ m) (n : ℤ) :
    0 ≤ (convOp ∞ (resolventKernel b β t) φ) n :=
  resolvent_nonneg (markovSemigroup_kernel_spec hb) hβ0 hβ1 ht hφ n

/-- Unshifted integral resolvent nonnegativity under `IsMarkovSemigroup`. -/
theorem integralResolvent_nonneg_of_isMarkov {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {β t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) {φ : lpSeq ∞} (hφ : ∀ m : ℤ, 0 ≤ φ m) (n : ℤ) :
    0 ≤ (convOp ∞ (integralResolventKernel b β t) φ) n :=
  integralResolvent_nonneg (markovSemigroup_kernel_spec hb) hβ0 hβ1 ht hφ n

/-! ### 3. Fractional Resolvent and Integral Resolvent Equations -/

private lemma intervalIntegrable_sub_rpow_mul_rpow {p q t : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ht : 0 < t) :
    IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (p - 1) * s ^ (q - 1)) volume 0 t := by
  have hscaled := (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hq hp
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).comp_mul_right (c := t⁻¹)
  rw [zero_div, div_eq_mul_inv, one_mul, inv_inv] at hscaled
  refine (hscaled.const_mul (t ^ (p - 1) * t ^ (q - 1))).congr fun s hs ↦ ?_
  rw [uIoc_of_le ht.le] at hs
  have hdiv : s * t⁻¹ ≤ 1 := (mul_inv_le_iff₀ ht).mpr (by simpa using hs.2)
  rw [mul_comm ((s * t⁻¹) ^ (q - 1)), mul_mul_mul_comm (t ^ (p - 1)) (t ^ (q - 1)),
    ← Real.mul_rpow ht.le (sub_nonneg.mpr hdiv),
    ← Real.mul_rpow ht.le (mul_nonneg hs.1.le (inv_nonneg.mpr ht.le)),
    show t * (1 - s * t⁻¹) = t - s by field_simp [ht.ne'],
    show t * (s * t⁻¹) = s by field_simp]

private lemma integral_sub_rpow_mul_rpow {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) :
    (∫ s in (0 : ℝ)..t, (t - s) ^ (p - 1) * s ^ (q - 1)) =
      t ^ (p + q - 1) * (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) := by
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ ↦ (t - s) ^ (p - 1) * s ^ (q - 1)) (a := (0 : ℝ)) (b := 1) ht.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  have hpull : (∫ u in (0 : ℝ)..1, (t - t * u) ^ (p - 1) * (t * u) ^ (q - 1)) =
      t ^ (p - 1 + (q - 1)) * ∫ u in (0 : ℝ)..1, u ^ (q - 1) * (1 - u) ^ (p - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    rw [show t - t * u = t * (1 - u) by ring, Real.mul_rpow ht.le (sub_nonneg.mpr hu.2),
      Real.mul_rpow ht.le hu.1, Real.rpow_add ht]; ring
  rw [show ∫ s in (0 : ℝ)..t, (t - s) ^ (p - 1) * s ^ (q - 1) =
        t * ∫ u in (0 : ℝ)..1, (t - t * u) ^ (p - 1) * (t * u) ^ (q - 1) by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul],
    hpull, TauCeti.integral_rpow_mul_one_sub_rpow hq hp, ProbabilityTheory.beta, ← mul_assoc,
    show t * t ^ (p - 1 + (q - 1)) = t ^ (p + q - 1) from by
      calc t * t ^ (p - 1 + (q - 1)) = t ^ (1 : ℝ) * t ^ (p - 1 + (q - 1)) := by
            rw [Real.rpow_one]
        _ = t ^ (p + q - 1) := by rw [← Real.rpow_add ht]; congr 1; ring,
    mul_comm (Real.Gamma q) (Real.Gamma p), add_comm q p]

private lemma hasSum_beta_conv_kernel (b : ConvL1) {β δ t : ℝ} (hβ0 : 0 < β) (hδ0 : 0 < δ)
    (ht : 0 < t) (R : ℝ → ConvL1)
    (hR : ∀ s ∈ Set.Ioo 0 t, HasSum (fun k : ℕ ↦
      (s ^ (δ - 1) * (Real.Gamma (β * (k : ℝ) + δ))⁻¹ * (s ^ β) ^ k) • b ^ k) (R s)) :
    HasSum (fun k : ℕ ↦ (t ^ (δ - 1) * (Real.Gamma (β * ((k + 1 : ℕ) : ℝ) + δ))⁻¹ *
        (t ^ β) ^ (k + 1)) • b ^ (k + 1))
      (∫ s in (0 : ℝ)..t, ((t - s) ^ (β - 1) / Real.Gamma β) • (b * R s)) := by
  let F : ℕ → ℝ → ConvL1 := fun k s ↦ (((t - s) ^ (β - 1) / Real.Gamma β) *
    (s ^ (δ - 1) * (Real.Gamma (β * (k : ℝ) + δ))⁻¹ * (s ^ β) ^ k)) • b ^ (k + 1)
  let bd : ℕ → ℝ → ℝ := fun k s ↦ ((t - s) ^ (β - 1) / Real.Gamma β) *
    (s ^ (δ - 1) * (Real.Gamma (β * (k : ℝ) + δ))⁻¹ * (s ^ β) ^ k) * ‖b‖ ^ (k + 1)
  have hne_t : ∀ᵐ s ∂volume, s ≠ t := ae_iff.mpr (by simp)
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (volume.restrict (Ι 0 t)) := fun k ↦ by
    rw [uIoc_of_le ht.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hp1 : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (β - 1)) (Set.Ioo 0 t) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun _ hs ↦ Or.inl (sub_pos.mpr hs.2).ne'
    have hp2 : ContinuousOn (fun s : ℝ ↦ s ^ (δ - 1)) (Set.Ioo 0 t) :=
      continuousOn_id.rpow_const fun _ hs ↦ Or.inl hs.1.ne'
    have hp3 : ContinuousOn (fun s : ℝ ↦ (s ^ β) ^ k) (Set.Ioo 0 t) :=
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ0.le).pow k
    exact ((((hp1.div_const _).mul ((hp2.mul_const _).mul hp3)).smul
      continuousOn_const)).aestronglyMeasurable measurableSet_Ioo
  have hbd_hasSum : ∀ s : ℝ, HasSum (fun k : ℕ ↦ bd k s) (((t - s) ^ (β - 1) * s ^ (δ - 1) *
      ((Real.Gamma β)⁻¹ * ‖b‖)) * Real.mittagLeffler β δ (‖b‖ * s ^ β)) := fun s ↦ by
    refine ((Real.hasSum_mittagLeffler hβ0 δ (‖b‖ * s ^ β)).mul_left
      ((t - s) ^ (β - 1) * s ^ (δ - 1) * ((Real.Gamma β)⁻¹ * ‖b‖))).congr_fun fun k ↦ ?_
    dsimp only [bd]; rw [mul_pow, pow_succ', div_eq_inv_mul]; ring
  have hbd_int : IntervalIntegrable (fun s : ℝ ↦ ∑' k : ℕ, bd k s) volume 0 t := by
    have hcont : ContinuousOn (fun s : ℝ ↦
        (Real.Gamma β)⁻¹ * ‖b‖ * Real.mittagLeffler β δ (‖b‖ * s ^ β)) (uIcc 0 t) := by
      rw [uIcc_of_le ht.le]
      exact continuousOn_const.mul
        ((Real.contDiff_mittagLeffler hβ0 δ).continuous.comp_continuousOn
          (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ0.le)))
    refine ((intervalIntegrable_sub_rpow_mul_rpow hβ0 hδ0 ht).mul_continuousOn hcont).congr
      fun s _ ↦ ?_
    rw [← mul_assoc, ← (hbd_hasSum s).tsum_eq]
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence bd hF_meas
    (fun k ↦ by
      rw [uIoc_of_le ht.le]; filter_upwards with s hs
      have hc0 : 0 ≤ ((t - s) ^ (β - 1) / Real.Gamma β) *
          (s ^ (δ - 1) * (Real.Gamma (β * (k : ℝ) + δ))⁻¹ * (s ^ β) ^ k) :=
        mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
          (Real.Gamma_pos_of_pos hβ0).le) (mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.1.le _)
          (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by positivity)).le))
          (pow_nonneg (Real.rpow_nonneg hs.1.le β) k))
      exact norm_smul_pow_le hc0 b (k + 1))
    (Eventually.of_forall fun s _ ↦ (hbd_hasSum s).summable) hbd_int
    (by
      rw [uIoc_of_le ht.le]; filter_upwards [hne_t] with s hst hs
      have hsoo : s ∈ Set.Ioo 0 t := ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
      let L : ConvL1 →L[ℝ] ConvL1 :=
        ((t - s) ^ (β - 1) / Real.Gamma β) • ContinuousLinearMap.mul ℝ ConvL1 b
      refine ((hR s hsoo).mapL L).congr_fun fun k ↦ ?_
      dsimp only [L, F]
      rw [smul_apply, ContinuousLinearMap.mul_apply', mul_smul_comm, smul_smul, pow_succ'])
  refine hdom.congr_fun fun k ↦ ?_
  have heq : ∀ s ∈ Ι (0 : ℝ) t, F k s = ((t - s) ^ (β - 1) * s ^ (β * (k : ℝ) + δ - 1)) •
      (((Real.Gamma β)⁻¹ * (Real.Gamma (β * (k : ℝ) + δ))⁻¹) • b ^ (k + 1)) := fun s hs ↦ by
    rw [uIoc_of_le ht.le] at hs
    have hpow : s ^ (δ - 1) * (s ^ β) ^ k = s ^ (β * (k : ℝ) + δ - 1) := by
      rw [← Real.rpow_natCast (s ^ β) k, ← Real.rpow_mul hs.1.le, ← Real.rpow_add hs.1]
      congr 1; ring
    dsimp only [F]; rw [smul_smul]; congr 1
    calc ((t - s) ^ (β - 1) / Real.Gamma β) *
          (s ^ (δ - 1) * (Real.Gamma (β * (k : ℝ) + δ))⁻¹ * (s ^ β) ^ k)
        = (t - s) ^ (β - 1) * (s ^ (δ - 1) * (s ^ β) ^ k) *
            ((Real.Gamma β)⁻¹ * (Real.Gamma (β * (k : ℝ) + δ))⁻¹) := by
          rw [div_eq_mul_inv]; ring
      _ = _ := by rw [hpow]
  rw [intervalIntegral.integral_congr_ae (Eventually.of_forall heq),
    intervalIntegral.integral_smul_const,
    integral_sub_rpow_mul_rpow hβ0 (by positivity : 0 < β * (k : ℝ) + δ) ht, smul_smul]
  congr 1
  have hG1 : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ0).ne'
  have hG2 : Real.Gamma (β * (k : ℝ) + δ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpow : t ^ (β + (β * (k : ℝ) + δ) - 1) = t ^ (δ - 1) * (t ^ β) ^ (k + 1) := by
    rw [← Real.rpow_natCast (t ^ β) (k + 1), ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1; push_cast; ring
  rw [hpow, show β + (β * (k : ℝ) + δ) = β * ((k + 1 : ℕ) : ℝ) + δ by push_cast; ring]
  field_simp [hG1, hG2]

/-- Fractional Volterra resolvent equation for `resolventKernel b β t`:
$S_\beta(t) = 1 + \int_0^t \frac{(t - s)^{\beta - 1}}{\Gamma(\beta)} b * S_\beta(s)\,\mathrm{d}s$.
-/
theorem resolventKernel_resolvent_eq (b : ConvL1) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 ≤ t) :
    resolventKernel b β t = 1 + ∫ s in (0 : ℝ)..t,
      ((t - s) ^ (β - 1) / Real.Gamma β) • (b * resolventKernel b β s) := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp [resolventKernel_zero b hβ0 hβ1]
  · have hsum := hasSum_beta_conv_kernel b hβ0 zero_lt_one hpos (resolventKernel b β) fun s _ ↦ by
      simpa only [sub_self, Real.rpow_zero, one_mul] using hasSum_resolventKernel b hβ0 hβ1 s
    have hs := (hasSum_nat_add_iff' 1).2 (hasSum_resolventKernel b hβ0 hβ1 t)
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add,
      Real.Gamma_one, inv_one, pow_zero, mul_one, one_smul] at hs
    have hint : ∫ s in (0 : ℝ)..t,
        ((t - s) ^ (β - 1) / Real.Gamma β) • (b * resolventKernel b β s) =
        resolventKernel b β t - 1 :=
      (hsum.congr_fun fun k ↦ by rw [sub_self, Real.rpow_zero, one_mul]).unique hs
    rw [hint, add_sub_cancel]

/-- Fractional Volterra integral-resolvent equation for `integralResolventKernel b β t`:
$P_\beta(t) = \frac{t^{\beta - 1}}{\Gamma(\beta)} 1 +
\int_0^t \frac{(t - s)^{\beta - 1}}{\Gamma(\beta)} b * P_\beta(s)\,\mathrm{d}s$. -/
theorem integralResolventKernel_resolvent_eq (b : ConvL1) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 < t) :
    integralResolventKernel b β t = (t ^ (β - 1) / Real.Gamma β) • (1 : ConvL1) +
      ∫ s in (0 : ℝ)..t, ((t - s) ^ (β - 1) / Real.Gamma β) •
        (b * integralResolventKernel b β s) := by
  have hsum := hasSum_beta_conv_kernel b hβ0 hβ0 ht (integralResolventKernel b β) fun s hs ↦
    hasSum_integralResolventKernel b hβ0 hβ1 hs.1
  have hs := (hasSum_nat_add_iff' 1).2 (hasSum_integralResolventKernel b hβ0 hβ1 ht)
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add,
    pow_zero, mul_one] at hs
  have hint : ∫ s in (0 : ℝ)..t,
      ((t - s) ^ (β - 1) / Real.Gamma β) • (b * integralResolventKernel b β s) =
      integralResolventKernel b β t - (t ^ (β - 1) / Real.Gamma β) • (1 : ConvL1) := by
    simpa only [div_eq_mul_inv] using hsum.unique hs
  rw [hint, add_sub_cancel]

private lemma isClosed_toPMap_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) : ((A : E →ₗ[ℝ] E).toPMap ⊤).IsClosed := by
  change IsClosed (((A : E →ₗ[ℝ] E).toPMap ⊤).graph : Set (E × E))
  have hgr : (((A : E →ₗ[ℝ] E).toPMap ⊤).graph : Set (E × E)) = Function.graph A := by
    ext ⟨x, y⟩; simp [LinearPMap.mem_graph_iff, Function.graph, eq_comm]
  rw [hgr]; exact A.continuous.isClosed_graph

private lemma locallyIntegrableOn_rpow_div_gamma {β : ℝ} (hβ0 : 0 < β) :
    LocallyIntegrableOn (fun t : ℝ ↦ t ^ (β - 1) / Real.Gamma β) (Set.Ici 0) volume := by
  rw [locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]
  intro k hksub hkcomp
  rcases k.eq_empty_or_nonempty with rfl | hne
  · exact integrableOn_empty
  · obtain ⟨T, hT⟩ := hkcomp.bddAbove
    have hT0 : 0 ≤ T := by obtain ⟨x, hx⟩ := hne; exact (hksub hx).trans (hT hx)
    have hk_sub : k ⊆ Set.Icc 0 T := fun x hx ↦ ⟨hksub hx, hT hx⟩
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ (β - 1) / Real.Gamma β) (Set.Ioc 0 T) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0).mp
        ((intervalIntegral.intervalIntegrable_rpow' (r := β - 1) (by linarith)
          (a := 0) (b := T)).div_const (Real.Gamma β))
    exact (hint.congr_set_ae Ioc_ae_eq_Icc.symm).mono_set hk_sub

/-- For $0 < \beta \le 1$ and $1 \le p \le \infty$, `fun t ↦ convOp p (resolventKernel b β t)`
is a resolvent family on $\ell^p(\mathbb{Z})$ with generator `convOp p b` and kernel
$a(t) = t^{\beta - 1} / \Gamma(\beta)$. -/
theorem isResolventFamily_convOp_resolventKernel (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ConvL1)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    IsResolventFamily ((convOp p b).toLinearMap.toPMap ⊤)
      (fun t : ℝ ↦ t ^ (β - 1) / Real.Gamma β) (fun t ↦ convOp p (resolventKernel b β t)) := by
  rw [isResolventFamily_def]
  refine ⟨isClosed_toPMap_top (convOp p b), locallyIntegrableOn_rpow_div_gamma hβ0, fun x ↦ ?_,
    ?_, fun t _ x ↦ ⟨trivial, ?_⟩, fun t ht x ↦ ?_⟩
  · exact (((continuous_convOp p).comp_continuousOn
      (continuousOn_resolventKernel b hβ0 hβ1)).clm_apply continuousOn_const)
  · rw [resolventKernel_zero b hβ0 hβ1, map_one]; rfl
  · change convOp p b (convOp p (resolventKernel b β t) x) =
      convOp p (resolventKernel b β t) (convOp p b x)
    simp only [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul]
    rw [(Commute.all b (resolventKernel b β t)).eq]
  · rcases ht.eq_or_lt with rfl | hpos
    · simp [resolventKernel_zero b hβ0 hβ1]
    · let convCLM : ConvL1 →L[ℝ] (lpSeq p →L[ℝ] lpSeq p) :=
        ⟨(convOp p).toLinearMap, continuous_convOp p⟩
      let ex : ConvL1 →L[ℝ] lpSeq p :=
        (ContinuousLinearMap.apply ℝ (lpSeq p) (x : lpSeq p)).comp convCLM
      have hint_ker : IntervalIntegrable
          (fun s : ℝ ↦ ((t - s) ^ (β - 1) / Real.Gamma β) • (b * resolventKernel b β s))
          volume 0 t := by
        have hp : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (β - 1) / Real.Gamma β) volume 0 t :=
          (TauCeti.intervalIntegrable_sub_rpow (r := β - 1) (by linarith) 0 t).div_const _
        have hc : ContinuousOn (fun s : ℝ ↦ b * resolventKernel b β s) (uIcc 0 t) := by
          rw [uIcc_of_le hpos.le]
          exact continuousOn_const.mul
            ((continuousOn_resolventKernel b hβ0 hβ1).mono Icc_subset_Ici_self)
        exact hp.smul_continuousOn hc
      have hres := congrArg ex (resolventKernel_resolvent_eq b hβ0 hβ1 hpos.le)
      rw [map_add, ← ex.intervalIntegral_comp_comm hint_ker] at hres
      change convOp p (resolventKernel b β t) (x : lpSeq p) = convOp p 1 (x : lpSeq p) +
        ∫ s in (0 : ℝ)..t, ex (((t - s) ^ (β - 1) / Real.Gamma β) • (b * resolventKernel b β s))
        at hres
      rw [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at hres
      refine hres.trans (congrArg ((x : lpSeq p) + ·) ?_)
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [map_smul]; congr 1
      change convOp p (b * resolventKernel b β s) (x : lpSeq p) =
        convOp p (resolventKernel b β s) (convOp p b (x : lpSeq p))
      rw [(Commute.all b (resolventKernel b β s)).eq, map_mul]; rfl

/-- At $\beta = 1$, `fun t ↦ convOp p (integralResolventKernel b 1 t)` is an integral resolvent
family on $\ell^p(\mathbb{Z})$ with generator `convOp p b` and kernel $a \equiv 1$. -/
theorem isIntegralResolventFamily_convOp_integralResolventKernel_one
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ConvL1) :
    IsIntegralResolventFamily ((convOp p b).toLinearMap.toPMap ⊤) (fun _ ↦ 1)
      (fun t ↦ convOp p (integralResolventKernel b 1 t)) := by
  have hres := isResolventFamily_convOp_resolventKernel p b zero_lt_one le_rfl
  have heq (t : ℝ) :
      convOp p (integralResolventKernel b 1 t) = convOp p (resolventKernel b 1 t) := by
    rw [integralResolventKernel_one, resolventKernel_one]
  rw [isIntegralResolventFamily_def]
  refine ⟨hres.isClosed, continuousOn_const, ?_, ?_, ?_, ?_⟩
  · intro x; simp_rw [heq]; exact hres.continuousOn_apply x
  · simp_rw [heq]; rw [hres.map_zero, one_smul]
  · intro t ht x; simp_rw [heq]; exact ⟨hres.map_mem_domain ht x.property, hres.commute ht x⟩
  · intro t ht x; simp_rw [heq, one_smul]
    simpa only [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, one_smul] using
      hres.integral_eq ht x

end Papers.arxiv_2207_14110
