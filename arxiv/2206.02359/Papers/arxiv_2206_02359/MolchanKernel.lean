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

public import Papers.arxiv_2206_02359.SphericalBasis
public import Papers.arxiv_2206_02359.FbmIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum

/-!
# Molchan–Golosov Kernel and Singular-Regime Transfer Operator (`H ∈ (0, 1 / 2)`)

This module defines the Molchan–Golosov kernel `K_H(t, s)` and corrected adjoint transfer operator
`(K_{H,t}^* φ)(s)` for `H ∈ (0, 1 / 2)` from Section 2, Equation (2.1) of Jing Li, Hao Cheng, and
Xiaoxiao Geng, *"An inverse random source problem for the Helium production-diffusion equation
driven by a fractional Brownian motion"* (`arXiv:2206.02359v1`), and establishes their core
analytic, scaling, hypergeometric series, and derivative-pairing identities.

## Main declarations

* `Papers.arxiv_2206_02359.fbmBeta`, `Papers.arxiv_2206_02359.fbmBeta_pos`: Euler Beta
  integral `β(p, q)` and positivity for `0 < p, q`.
* `Papers.arxiv_2206_02359.molchanConstant`, `Papers.arxiv_2206_02359.molchanConstant_pos`:
  Molchan–Golosov constant `c_H` for `H ∈ (0, 1 / 2)`.
* `Papers.arxiv_2206_02359.molchanKernel`, `Papers.arxiv_2206_02359.molchanAdjointOp`:
  Molchan–Golosov kernel `K_H(t, s)` and corrected transfer operator `(K_{H,t}^* φ)(s)` restoring
  the omitted factor `(H - 1 / 2)` before the second integral of Equation (2.1).
* `Papers.arxiv_2206_02359.integral_molchanKernel_mul_rpow_one`,
  `Papers.arxiv_2206_02359.integral_molchanKernel_mul_deriv_eq`: hypergeometric power and
  kernel-derivative integral identities used to establish the Equation (2.1) covariance formula.

## Source correspondence

* Section 2, Equation (2.1), Molchan–Golosov kernel `K_H(t, s)` and transfer operator
  `K_{H,t}^* φ` for `H ∈ (0, 1 / 2)`.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Real InnerProductSpace Topology

namespace Papers.arxiv_2206_02359

section MolchanKernel

/-- Euler Beta function `β(p, q) = ∫₀¹ t ^ (p - 1) * (1 - t) ^ (q - 1) dt` from Equation (2.1). -/
@[expose] public noncomputable def fbmBeta (p q : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(1 : ℝ), t ^ (p - 1) * (1 - t) ^ (q - 1)

/-- Definitional unfolding of `fbmBeta`. -/
public theorem fbmBeta_def (p q : ℝ) :
    fbmBeta p q = ∫ t in (0 : ℝ)..(1 : ℝ), t ^ (p - 1) * (1 - t) ^ (q - 1) := rfl

/-- Positivity of `fbmBeta p q` for `0 < p` and `0 < q` via `Real.betaIntegral_eq_gamma_div`. -/
public theorem fbmBeta_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < fbmBeta p q := by
  have heq : fbmBeta p q = Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) := by
    unfold fbmBeta; rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact Real.betaIntegral_eq_gamma_div hp hq
  rw [heq]; exact div_pos (mul_pos (Real.Gamma_pos_of_pos hp) (Real.Gamma_pos_of_pos hq))
    (Real.Gamma_pos_of_pos (by linarith))

/-- Molchan–Golosov normalizing constant `c_H = √(2H / ((1 - 2H) β(1 - 2H, H + 1/2)))`
for `H ∈ (0, 1 / 2)` (Equation (2.1)). -/
@[expose] public noncomputable def molchanConstant (H : ℝ) : ℝ :=
  Real.sqrt (2 * H / ((1 - 2 * H) * fbmBeta (1 - 2 * H) (H + 1 / 2)))

/-- Definitional unfolding of `molchanConstant`. -/
public theorem molchanConstant_def (H : ℝ) :
    molchanConstant H =
      Real.sqrt (2 * H / ((1 - 2 * H) * fbmBeta (1 - 2 * H) (H + 1 / 2))) := rfl

/-- Positivity of `molchanConstant H` for `H ∈ (0, 1 / 2)`. -/
public theorem molchanConstant_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    0 < molchanConstant H := by
  unfold molchanConstant
  exact Real.sqrt_pos.mpr
    (div_pos (by linarith) (mul_pos (by linarith) (fbmBeta_pos (by linarith) (by linarith))))

/-- Molchan–Golosov kernel `K_H(t, s)` on `0 < s < t` for `H ∈ (0, 1 / 2)` (Equation (2.1)):
`K_H(t, s) = c_H * ((t / s) ^ (H - 1 / 2) * (t - s) ^ (H - 1 / 2) -
  (H - 1 / 2) * s ^ (1 / 2 - H) * ∫ u in s..t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2))`. -/
@[expose] public noncomputable def molchanKernel (H t s : ℝ) : ℝ :=
  molchanConstant H *
    ((t / s) ^ (H - 1 / 2) * (t - s) ^ (H - 1 / 2) -
      (H - 1 / 2) * s ^ (1 / 2 - H) *
        ∫ u in s..t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2))

/-- Definitional unfolding of `molchanKernel`. -/
public theorem molchanKernel_def (H t s : ℝ) :
    molchanKernel H t s =
      molchanConstant H *
        ((t / s) ^ (H - 1 / 2) * (t - s) ^ (H - 1 / 2) -
          (H - 1 / 2) * s ^ (1 / 2 - H) *
            ∫ u in s..t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2)) := rfl

/-- Corrected Molchan–Golosov adjoint transfer operator `(K_{H,t}^* φ)(s)` for `H ∈ (0, 1 / 2)`
(Equation (2.1), restoring the omitted factor `(H - 1 / 2)` in the second term). -/
@[expose] public noncomputable def molchanAdjointOp (H t : ℝ) (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  molchanKernel H t s * φ s +
    (H - 1 / 2) *
      ∫ u in s..t,
        (φ u - φ s) * molchanConstant H * (u / s) ^ (H - 1 / 2) * (u - s) ^ (H - 3 / 2)

/-- Definitional unfolding of `molchanAdjointOp`. -/
public theorem molchanAdjointOp_def (H t : ℝ) (φ : ℝ → ℝ) (s : ℝ) :
    molchanAdjointOp H t φ s =
      molchanKernel H t s * φ s +
        (H - 1 / 2) *
          ∫ u in s..t,
            (φ u - φ s) * molchanConstant H * (u / s) ^ (H - 1 / 2) * (u - s) ^ (H - 3 / 2) := rfl

/-- Nonnegativity of `molchanKernel H t s` for `0 < H < 1 / 2` and `0 < s < t`. -/
public theorem molchanKernel_nonneg {H t s : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hs : 0 < s) (hst : s < t) : 0 ≤ molchanKernel H t s := by
  have hc := molchanConstant_pos hH0 hH1
  have hint_nn : 0 ≤ ∫ u in s..t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2) :=
    intervalIntegral.integral_nonneg hst.le fun u hu ↦
      mul_nonneg (Real.rpow_nonneg (hs.le.trans hu.1) _) (Real.rpow_nonneg (sub_nonneg.mpr hu.1) _)
  have h1 : 0 ≤ (t / s) ^ (H - 1 / 2) * (t - s) ^ (H - 1 / 2) :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg (hs.trans hst).le hs.le) _)
      (Real.rpow_nonneg (sub_nonneg.mpr hst.le) _)
  have h2 : 0 ≤ -(H - 1 / 2) * s ^ (1 / 2 - H) *
      ∫ u in s..t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2) :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hs.le _)) hint_nn
  unfold molchanKernel; nlinarith

/-- Diagonal vanishing `K_H(s, s) = 0` for `H ≠ 1 / 2`. -/
public theorem molchanKernel_self {H s : ℝ} (hH : H ≠ 1 / 2) :
    molchanKernel H s s = 0 := by
  unfold molchanKernel
  rw [sub_self, Real.zero_rpow (sub_ne_zero.mpr hH), mul_zero, intervalIntegral.integral_same,
    mul_zero, sub_self, mul_zero]

/-- Right-argument boundary vanishing `K_H(r, 0) = 0` for `H ≠ 1 / 2`. -/
public theorem molchanKernel_zero_right {H r : ℝ} (hH : H ≠ 1 / 2) :
    molchanKernel H r 0 = 0 := by
  unfold molchanKernel
  rw [div_zero, Real.zero_rpow (sub_ne_zero.mpr hH), zero_mul,
    Real.zero_rpow (sub_ne_zero.mpr hH.symm), mul_zero, zero_mul, sub_self, mul_zero]

/-- Joint Borel measurability of `(t, s) ↦ molchanKernel H t s`. -/
public theorem measurable_molchanKernel (H : ℝ) :
    Measurable (Function.uncurry (molchanKernel H)) := by
  unfold molchanKernel Function.uncurry
  have h1 : Measurable fun p : ℝ × ℝ ↦
      molchanConstant H * ((p.1 / p.2) ^ (H - 1 / 2) * (p.1 - p.2) ^ (H - 1 / 2)) := by fun_prop
  have h2_pref : Measurable fun p : ℝ × ℝ ↦
      molchanConstant H * ((H - 1 / 2) * p.2 ^ (1 / 2 - H)) := by fun_prop
  let g0 : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.2 ^ (H - 3 / 2) * (q.2 - q.1.2) ^ (H - 1 / 2)
  have hg0 : Measurable g0 :=
    (measurable_snd.pow_const _).mul
      ((measurable_snd.sub (measurable_snd.comp measurable_fst)).pow_const _)
  let fpos : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ if q.1.2 < q.2 ∧ q.2 ≤ q.1.1 then g0 q else 0
  let fneg : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ if q.1.1 < q.2 ∧ q.2 ≤ q.1.2 then -(g0 q) else 0
  have hfpos : Measurable fpos := Measurable.ite
    ((measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))) hg0 measurable_const
  have hfneg : Measurable fneg := Measurable.ite
    ((measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)))
    hg0.neg measurable_const
  have hint_m : Measurable fun p : ℝ × ℝ ↦
      ∫ u in p.2..p.1, u ^ (H - 3 / 2) * (u - p.2) ^ (H - 1 / 2) := by
    have heq : (fun p : ℝ × ℝ ↦ ∫ u : ℝ, (fpos (p, u) + fneg (p, u))) =
        fun p : ℝ × ℝ ↦ ∫ u in p.2..p.1, u ^ (H - 3 / 2) * (u - p.2) ^ (H - 1 / 2) := by
      ext p; by_cases hp : p.2 ≤ p.1
      · have hfn : ∀ u : ℝ, fneg (p, u) = 0 := fun u ↦
          ite_eq_right_iff.mpr fun h ↦ by linarith [h.1, h.2]
        simp_rw [hfn, add_zero]
        rw [intervalIntegral.integral_of_le hp, ← integral_indicator measurableSet_Ioc]
        exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [fpos, g0, Set.indicator, mem_Ioc])
      · have hlt : p.1 < p.2 := not_le.mp hp
        have hfp : ∀ u : ℝ, fpos (p, u) = 0 := fun u ↦
          ite_eq_right_iff.mpr fun h ↦ by linarith [h.1, h.2]
        simp_rw [hfp, zero_add]
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hlt.le,
          ← integral_neg, ← integral_indicator measurableSet_Ioc]
        exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [fneg, g0, Set.indicator, mem_Ioc])
    rw [← heq]; exact (hfpos.add hfneg).stronglyMeasurable.integral_prod_right'.measurable
  have hring : ((fun p : ℝ × ℝ ↦
        molchanConstant H * ((p.1 / p.2) ^ (H - 1 / 2) * (p.1 - p.2) ^ (H - 1 / 2))) -
      (fun p : ℝ × ℝ ↦ molchanConstant H * ((H - 1 / 2) * p.2 ^ (1 / 2 - H))) *
        fun p : ℝ × ℝ ↦ ∫ u in p.2..p.1, u ^ (H - 3 / 2) * (u - p.2) ^ (H - 1 / 2)) =
      fun p : ℝ × ℝ ↦ molchanConstant H * ((p.1 / p.2) ^ (H - 1 / 2) * (p.1 - p.2) ^ (H - 1 / 2) -
        (H - 1 / 2) * p.2 ^ (1 / 2 - H) *
          ∫ u in p.2..p.1, u ^ (H - 3 / 2) * (u - p.2) ^ (H - 1 / 2)) := by
    ext p; dsimp; ring
  rw [← hring]; exact h1.sub (h2_pref.mul hint_m)

/-- Interval integrability of the inner Molchan–Golosov integrand
`w ^ (H - 3 / 2) * (w - s) ^ (H - 1 / 2)` on `[a, b]` for `0 < H` and `0 < s ≤ a ≤ b`. -/
public theorem intervalIntegrable_molchanKernel_inner {H s a b : ℝ}
    (hH0 : 0 < H) (hs : 0 < s) (hsa : s ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun w : ℝ ↦ w ^ (H - 3 / 2) * (w - s) ^ (H - 1 / 2)) volume a b := by
  have hr : IntervalIntegrable (fun w : ℝ ↦ (w - s) ^ (H - 1 / 2)) volume a b := by
    simpa only [Function.comp_def, sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' (r := H - 1 / 2) (by linarith)
        (a := a - s) (b := b - s)).comp_sub_right s
  have hc : ContinuousOn (fun w : ℝ ↦ w ^ (H - 3 / 2)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_id.rpow_const fun w hw ↦ Or.inl (by dsimp; linarith [hw.1])
  simpa only [mul_comm] using hr.continuousOn_mul hc

/-- Fundamental theorem of calculus for `t ↦ molchanKernel H t s` on `s < r ≤ u`:
`K_H(u, s) - K_H(r, s) =
  ∫ v in r..u, (H - 1 / 2) c_H (v / s) ^ (H - 1 / 2) (v - s) ^ (H - 3 / 2)`. -/
public theorem molchanKernel_sub_eq_integral {H s r u : ℝ}
    (hH0 : 0 < H) (hs : 0 < s) (hsr : s < r) (hru : r ≤ u) :
    molchanKernel H u s - molchanKernel H r s =
      ∫ v in r..u,
        (H - 1 / 2) * molchanConstant H * (v / s) ^ (H - 1 / 2) * (v - s) ^ (H - 3 / 2) := by
  let f : ℝ → ℝ := fun v ↦ (v / s) ^ (H - 1 / 2) * (v - s) ^ (H - 1 / 2)
  let f' : ℝ → ℝ := fun v ↦
    (H - 1 / 2) * s ^ (1 / 2 - H) * v ^ (H - 3 / 2) * (v - s) ^ (H - 1 / 2) +
      (H - 1 / 2) * (v / s) ^ (H - 1 / 2) * (v - s) ^ (H - 3 / 2)
  have hf_deriv : ∀ v ∈ uIcc r u, HasDerivAt f (f' v) v := by
    intro v hv; rw [uIcc_of_le hru] at hv
    have hv_pos : 0 < v := by linarith [hv.1]
    have hvs_ne : v - s ≠ 0 := by linarith [hv.1]
    have hd1 := ((hasDerivAt_id v).div_const s).rpow_const (p := H - 1 / 2)
      (Or.inl (div_pos hv_pos hs).ne')
    have hd2 := ((hasDerivAt_id v).sub_const s).rpow_const (p := H - 1 / 2) (Or.inl hvs_ne)
    refine (hd1.mul hd2).congr_deriv ?_
    have hpow1 : 1 / s * (H - 1 / 2) * (v / s) ^ (H - 1 / 2 - 1) =
        (H - 1 / 2) * s ^ (1 / 2 - H) * v ^ (H - 3 / 2) := by
      rw [Real.div_rpow hv_pos.le hs.le, div_eq_mul_inv (v ^ _), ← Real.rpow_neg hs.le,
        one_div, ← Real.rpow_neg_one,
        show s ^ (-1 : ℝ) * (H - 1 / 2) * (v ^ (H - 1 / 2 - 1) * s ^ (-(H - 1 / 2 - 1))) =
          (H - 1 / 2) * (s ^ (-1 : ℝ) * s ^ (-(H - 1 / 2 - 1))) * v ^ (H - 1 / 2 - 1) by ring,
        ← Real.rpow_add hs]
      congr 1 <;> [congr 2; congr 1] <;> ring
    dsimp only [f', id_eq]; rw [hpow1, show H - 1 / 2 - 1 = H - 3 / 2 by ring, one_mul]; ring
  have hc2 : ContinuousOn
      (fun v : ℝ ↦ (H - 1 / 2) * (v / s) ^ (H - 1 / 2) * (v - s) ^ (H - 3 / 2)) (uIcc r u) := by
    rw [uIcc_of_le hru]
    exact (continuousOn_const.mul ((continuous_id.div_const s).continuousOn.rpow_const
      fun v hv ↦ Or.inl (div_pos (by dsimp; linarith [hv.1]) hs).ne')).mul
      ((continuous_id.sub continuous_const).continuousOn.rpow_const
      fun v hv ↦ Or.inl (by dsimp; linarith [hv.1]))
  have hint1 : IntervalIntegrable
      (fun v : ℝ ↦ (H - 1 / 2) * s ^ (1 / 2 - H) * v ^ (H - 3 / 2) * (v - s) ^ (H - 1 / 2))
      volume r u := by
    simpa only [mul_assoc] using
      (intervalIntegrable_molchanKernel_inner hH0 hs hsr.le hru).const_mul
        ((H - 1 / 2) * s ^ (1 / 2 - H))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv
    (hint1.add hc2.intervalIntegrable)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_molchanKernel_inner hH0 hs le_rfl hsr.le)
    (intervalIntegrable_molchanKernel_inner hH0 hs hsr.le hru)
  have hsplit := intervalIntegral.integral_add hint1 hc2.intervalIntegrable
  have hcm1 : (∫ v in r..u,
      (H - 1 / 2) * s ^ (1 / 2 - H) * v ^ (H - 3 / 2) * (v - s) ^ (H - 1 / 2)) =
      (H - 1 / 2) * s ^ (1 / 2 - H) *
        ∫ v in r..u, v ^ (H - 3 / 2) * (v - s) ^ (H - 1 / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun v _ ↦ by ring
  unfold molchanKernel
  calc molchanConstant H * (f u - (H - 1 / 2) * s ^ (1 / 2 - H) *
          ∫ w in s..u, w ^ (H - 3 / 2) * (w - s) ^ (H - 1 / 2)) -
        molchanConstant H * (f r - (H - 1 / 2) * s ^ (1 / 2 - H) *
          ∫ w in s..r, w ^ (H - 3 / 2) * (w - s) ^ (H - 1 / 2))
    _ = molchanConstant H * ((f u - f r) - (H - 1 / 2) * s ^ (1 / 2 - H) *
          ∫ v in r..u, v ^ (H - 3 / 2) * (v - s) ^ (H - 1 / 2)) := by rw [← hadj]; ring
    _ = molchanConstant H *
          ∫ v in r..u, (H - 1 / 2) * (v / s) ^ (H - 1 / 2) * (v - s) ^ (H - 3 / 2) := by
        rw [← hftc]; dsimp only [f']; rw [hsplit, hcm1]; ring
    _ = ∫ v in r..u,
          (H - 1 / 2) * molchanConstant H * (v / s) ^ (H - 1 / 2) * (v - s) ^ (H - 3 / 2) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun v _ ↦ by ring

/-- Antitonicity of `t ↦ molchanKernel H t s` for `0 < H < 1 / 2` and `0 < s < r ≤ u`. -/
public theorem molchanKernel_anti_left {H s r u : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hs : 0 < s) (hsr : s < r) (hru : r ≤ u) :
    molchanKernel H u s ≤ molchanKernel H r s := by
  have hc := molchanConstant_pos hH0 hH1
  have hH_neg : H - 1 / 2 ≤ 0 := by linarith
  have hsub := molchanKernel_sub_eq_integral hH0 hs hsr hru
  have hnonpos : 0 ≤ -(∫ v in r..u,
      (H - 1 / 2) * molchanConstant H * (v / s) ^ (H - 1 / 2) * (v - s) ^ (H - 3 / 2)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hru fun v hv ↦ ?_
    have h1 : 0 ≤ (v / s) ^ (H - 1 / 2) * (v - s) ^ (H - 3 / 2) :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg (by linarith [hv.1]) hs.le) _)
        (Real.rpow_nonneg (by linarith [hv.1]) _)
    have hprod := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hH_neg hc.le) h1
    linarith
  linarith

/-- Self-similar scaling `K_H(c t, c s) = c ^ (H - 1 / 2) K_H(t, s)` for `0 < c` and `0 < s < t`. -/
public theorem molchanKernel_scaling {H c t s : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hst : s < t) :
    molchanKernel H (c * t) (c * s) = c ^ (H - 1 / 2) * molchanKernel H t s := by
  have hint_eq : (∫ w in (c * s)..(c * t), w ^ (H - 3 / 2) * (w - c * s) ^ (H - 1 / 2)) =
      c ^ (2 * H - 1) * ∫ u in s..t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun w : ℝ ↦ w ^ (H - 3 / 2) * (w - c * s) ^ (H - 1 / 2)) hc.ne' (a := s) (b := t)
    rw [smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hc.ne'] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hst.le] at hu
    rw [show c * u - c * s = c * (u - s) by ring,
      Real.mul_rpow hc.le (hs.le.trans hu.1), Real.mul_rpow hc.le (sub_nonneg.mpr hu.1),
      show c * (c ^ (H - 3 / 2) * u ^ (H - 3 / 2) * (c ^ (H - 1 / 2) * (u - s) ^ (H - 1 / 2))) =
        (c ^ (H - 3 / 2) * c ^ (H - 1 / 2) * c) *
          (u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2)) by ring,
      ← Real.rpow_add hc, ← Real.rpow_add_one hc.ne']
    congr 2; ring
  unfold molchanKernel
  rw [mul_div_mul_left _ _ hc.ne', show c * t - c * s = c * (t - s) by ring,
    Real.mul_rpow hc.le (sub_nonneg.mpr hst.le), Real.mul_rpow hc.le hs.le, hint_eq,
    show molchanConstant H * ((t / s) ^ (H - 1 / 2) * (c ^ (H - 1 / 2) * (t - s) ^ (H - 1 / 2)) -
        (H - 1 / 2) * (c ^ (1 / 2 - H) * s ^ (1 / 2 - H)) *
          (c ^ (2 * H - 1) * ∫ u in s..t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2))) =
      c ^ (H - 1 / 2) * (molchanConstant H * ((t / s) ^ (H - 1 / 2) * (t - s) ^ (H - 1 / 2))) -
        (c ^ (1 / 2 - H) * c ^ (2 * H - 1)) * (molchanConstant H * ((H - 1 / 2) *
          s ^ (1 / 2 - H) * ∫ u in s..t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2))) by ring,
    ← Real.rpow_add hc, show 1 / 2 - H + (2 * H - 1) = H - 1 / 2 by ring]
  ring

private lemma integrableOn_of_lintegral_ofReal_eq {s : Set ℝ}
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict s))
    (hnn : 0 ≤ᵐ[volume.restrict s] f) {C : ℝ} (hC : 0 ≤ C)
    (hlint : ∫⁻ x in s, ENNReal.ofReal (f x) = ENNReal.ofReal C) :
    IntegrableOn f s ∧ ∫ x in s, f x = C := by
  have hfin : HasFiniteIntegral f (volume.restrict s) := by
    rw [hasFiniteIntegral_iff_eNorm,
      lintegral_congr_ae (hnn.mono fun _ hx ↦ Real.eNorm_eq_ofReal hx), hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨hf, hfin⟩, ?_⟩
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) hC,
    ofReal_integral_eq_lintegral_ofReal ⟨hf, hfin⟩ hnn, hlint]

/-- Integrability of the Euler Beta integrand `t ^ (p - 1) * (1 - t) ^ (q - 1)` on `(0, 1]`
for `0 < p` and `0 < q`. -/
public theorem integrableOn_beta_Ioc {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * (1 - t) ^ (q - 1)) (Ioc 0 1) := by
  refine (integrableOn_Ioc_iff_integrableOn_Ioo' (by simp)).mpr ?_
  have hlint : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (p - 1) * (1 - t) ^ (q - 1)) =
      ENNReal.ofReal (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) := by
    rw [Real.lintegral_beta_eq_gamma_div hp hq]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ t ^ (p - 1) * (1 - t) ^ (q - 1) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
  exact (integrableOn_of_lintegral_ofReal_eq (by fun_prop) hnn
    (div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hp).le (Real.Gamma_pos_of_pos hq).le)
      (Real.Gamma_pos_of_pos (by linarith)).le) hlint).1

private lemma hasSum_of_lintegral_ofReal_eq {g : ℕ → ℝ} (hnn : ∀ n, 0 ≤ g n)
    {C : ℝ} (hC : 0 ≤ C) (hsum : ∑' n : ℕ, ENNReal.ofReal (g n) = ENNReal.ofReal C) :
    HasSum g C := by
  have hsumm : Summable g := summable_of_sum_le hnn fun s ↦ by
    rw [← ENNReal.ofReal_le_ofReal_iff hC, ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hnn n, ← hsum]
    exact sum_le_tsum s
  have heq : ∑' n, g n = C := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn) hC,
      ENNReal.ofReal_tsum_of_nonneg hnn hsumm, hsum]
  exact heq ▸ hsumm.hasSum

private lemma lintegral_ofReal_tsum_Ioo {f : ℕ → ℝ → ℝ}
    (hf_meas : ∀ n, Measurable (f n)) (hf_nn : ∀ n x, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ f n x)
    (hf_sum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun n ↦ f n x) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (∑' n, f n x) =
      ∑' n, ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (f n x) := by
  rw [setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦
    ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hf_nn n x hx) (hf_sum x hx),
    lintegral_tsum fun n ↦ (hf_meas n).ennreal_ofReal.aemeasurable]

private lemma lintegral_ofReal_beta_Ioo {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (c * (x ^ (a - 1) * (1 - x) ^ (b - 1)))) =
      ENNReal.ofReal (c * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))) := by
  simp_rw [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul _ (by fun_prop), Real.lintegral_beta_eq_gamma_div ha hb,
    ← ENNReal.ofReal_mul hc]

private noncomputable def molchanSeriesCoeff (H : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma (1 / 2 - H + n) * Real.Gamma (H + 1 / 2) /
    (Real.Gamma (1 / 2 - H) * Real.Gamma (H + 1 / 2 + n))

private lemma molchanSeriesCoeff_zero {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    molchanSeriesCoeff H 0 = 1 := by
  unfold molchanSeriesCoeff; simp only [CharP.cast_eq_zero, add_zero, mul_comm]
  exact div_self (mul_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
    (Real.Gamma_pos_of_pos (by linarith)).ne')

private lemma molchanSeriesCoeff_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (n : ℕ) :
    0 < molchanSeriesCoeff H n :=
  div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])))

private lemma hasSum_molchanKernel_one_sub {H z : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ molchanConstant H * z ^ (H - 1 / 2) * (1 - z) ^ (1 / 2 - H) *
        molchanSeriesCoeff H n * z ^ n) (molchanKernel H 1 (1 - z)) := by
  have hz0 : 0 < z := hz.1; have h1z : 0 < 1 - z := sub_pos.mpr hz.2
  have hint_chg : (∫ u in (1 - z)..1, u ^ (H - 3 / 2) * (u - (1 - z)) ^ (H - 1 / 2)) =
      z ^ (H + 1 / 2) *
        ∫ y in (0 : ℝ)..(1 : ℝ), (1 - z * y) ^ (H - 3 / 2) * (1 - y) ^ (H - 1 / 2) := by
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ u ^ (H - 3 / 2) * (u - (1 - z)) ^ (H - 1 / 2)) (1 : ℝ) (a := (0 : ℝ)) (b := z)
    rw [sub_zero] at h1
    have h2 := intervalIntegral.integral_comp_mul_left
      (fun x : ℝ ↦ (1 - x) ^ (H - 3 / 2) * (1 - x - (1 - z)) ^ (H - 1 / 2)) hz0.ne'
      (a := (0 : ℝ)) (b := (1 : ℝ))
    rw [mul_zero, mul_one, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hz0.ne'] at h2
    rw [← h1, ← h2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    rw [show 1 - z * y - (1 - z) = z * (1 - y) by ring, Real.mul_rpow hz0.le (sub_nonneg.mpr hy.2),
      show z * ((1 - z * y) ^ (H - 3 / 2) * (z ^ (H - 1 / 2) * (1 - y) ^ (H - 1 / 2))) =
        (z ^ (H - 1 / 2) * z) * ((1 - z * y) ^ (H - 3 / 2) * (1 - y) ^ (H - 1 / 2)) by ring,
      ← Real.rpow_add_one hz0.ne', show H - 1 / 2 + 1 = H + 1 / 2 by ring]
  let g : ℕ → ℝ := fun m ↦ molchanSeriesCoeff H (m + 1) * z ^ (m + 1)
  have hg_nn : ∀ m : ℕ, 0 ≤ g m := fun m ↦
    mul_nonneg (molchanSeriesCoeff_pos hH0 hH1 (m + 1)).le (pow_nonneg hz0.le _)
  have hGa : 0 < Real.Gamma (3 / 2 - H) := Real.Gamma_pos_of_pos (by linarith)
  have hGb : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG12 : 0 < Real.Gamma (1 / 2 - H) := Real.Gamma_pos_of_pos (by linarith)
  have hGamma_rel : Real.Gamma (3 / 2 - H) = (1 / 2 - H) * Real.Gamma (1 / 2 - H) := by
    have := Real.Gamma_add_one (by linarith : (1 / 2 - H) ≠ 0)
    rwa [show (1 / 2 - H) + 1 = 3 / 2 - H by ring] at this
  have hbeta_sum :
      ∫⁻ y in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 / 2 - H) * z * ((1 - z * y) ^ (H - 3 / 2) * (1 - y) ^ (H - 1 / 2))) =
      ∑' m : ℕ, ENNReal.ofReal (g m) := by
    let term : ℕ → ℝ → ℝ := fun m y ↦
      ((1 / 2 - H) * z *
        (Real.Gamma (3 / 2 - H + m) / (Real.Gamma (3 / 2 - H) * (Nat.factorial m : ℝ))) * z ^ m) *
        (y ^ ((m : ℝ) + 1 - 1) * (1 - y) ^ (H + 1 / 2 - 1))
    have hterm_eq : ∀ y ∈ Ioo (0 : ℝ) 1, ∀ m : ℕ,
        ((1 / 2 - H) * z *
          ((Real.Gamma (3 / 2 - H + m) / (Real.Gamma (3 / 2 - H) * (Nat.factorial m : ℝ))) *
            (z * y) ^ m)) * (1 - y) ^ (H - 1 / 2) = term m y := by
      intro y _ m; dsimp only [term]
      rw [add_sub_cancel_right, Real.rpow_natCast, show H + 1 / 2 - 1 = H - 1 / 2 by ring, mul_pow]
      ring
    have hpt : ∀ y ∈ Ioo (0 : ℝ) 1,
        (1 / 2 - H) * z * ((1 - z * y) ^ (H - 3 / 2) * (1 - y) ^ (H - 1 / 2)) =
        ∑' m : ℕ, term m y := by
      intro y hy
      have hnb := Real.hasSum_negBinom (by linarith : 0 < 3 / 2 - H)
        (mul_nonneg hz0.le hy.1.le) (by nlinarith [hz.2, hy.2])
      rw [show (1 - z * y) ^ (H - 3 / 2) = (1 - z * y) ^ (-(3 / 2 - H)) by ring_nf,
        ← hnb.tsum_eq, ← tsum_mul_right, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_; dsimp only [term]
      rw [add_sub_cancel_right, Real.rpow_natCast, show H + 1 / 2 - 1 = H - 1 / 2 by ring, mul_pow]
      ring
    have hterm_nn : ∀ m y, y ∈ Ioo (0 : ℝ) 1 → 0 ≤ term m y := fun m y hy ↦ by
      dsimp only [term]
      have := (Real.Gamma_pos_of_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) m] : 0 < 3 / 2 - H + m)).le
      have := hy.1.le; have := sub_nonneg.mpr hy.2.le; positivity
    have hterm_sum : ∀ y ∈ Ioo (0 : ℝ) 1, Summable fun m ↦ term m y := fun y hy ↦
      (((Real.hasSum_negBinom (by linarith : 0 < 3 / 2 - H)
        (mul_nonneg hz0.le hy.1.le) (by nlinarith [hz.2, hy.2])).summable.mul_left
        ((1 / 2 - H) * z)).mul_right ((1 - y) ^ (H - 1 / 2))).congr (hterm_eq y hy)
    rw [setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ congrArg ENNReal.ofReal (hpt y hy),
      lintegral_ofReal_tsum_Ioo (fun m ↦ by fun_prop) hterm_nn hterm_sum]
    refine tsum_congr fun m ↦ ?_
    have hGm_pos := (Real.Gamma_pos_of_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) m] : 0 < 3 / 2 - H + m)).le
    rw [lintegral_ofReal_beta_Ioo (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (by linarith)]; congr 1
    have hm_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have h12_ne : (1 / 2 - H) ≠ 0 := by linarith
    dsimp only [g, molchanSeriesCoeff]
    rw [Real.Gamma_nat_eq_factorial m, hGamma_rel, Nat.cast_add, Nat.cast_one, pow_succ,
      show 3 / 2 - H + (m : ℝ) = 1 / 2 - H + ((m : ℝ) + 1) by ring,
      show (m : ℝ) + 1 + (H + 1 / 2) = H + 1 / 2 + ((m : ℝ) + 1) by ring]
    set c12 : ℝ := 1 / 2 - H; field_simp [hG12.ne', hGb.ne', hm_ne, h12_ne]
  have hint_pos_y : IntegrableOn
      (fun y : ℝ ↦ (1 / 2 - H) * z * ((1 - z * y) ^ (H - 3 / 2) * (1 - y) ^ (H - 1 / 2)))
      (Ioo 0 1) := by
    have hb : IntervalIntegrable (fun y : ℝ ↦ (1 - y) ^ (H - 1 / 2)) volume 0 1 := by
      simpa only [Function.comp_def, sub_zero, sub_self] using
        ((intervalIntegral.intervalIntegrable_rpow' (r := H - 1 / 2) (by linarith)
          (a := (0 : ℝ)) (b := (1 : ℝ))).comp_sub_left (1 : ℝ)).symm
    have hdom : IntegrableOn
        (fun y : ℝ ↦ (1 / 2 - H) * z * ((1 - z) ^ (H - 3 / 2) * (1 - y) ^ (H - 1 / 2)))
        (Ioo 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        ((hb.const_mul ((1 - z) ^ (H - 3 / 2))).const_mul ((1 / 2 - H) * z))).mono_set
        Ioo_subset_Ioc_self
    refine hdom.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have h1y : 0 ≤ (1 - y) ^ (H - 1 / 2) := Real.rpow_nonneg (sub_nonneg.mpr hy.2.le) _
    have hle := Real.rpow_le_rpow_of_nonpos h1z
      (by nlinarith [hz0, hy.2] : 1 - z ≤ 1 - z * y) (by linarith : H - 3 / 2 ≤ 0)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by linarith) hz0.le)
      (mul_nonneg (Real.rpow_nonneg (by nlinarith [hz.2, hy.2]) _) h1y))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle h1y)
      (mul_nonneg (by linarith) hz0.le)
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun y : ℝ ↦ (1 / 2 - H) * z * ((1 - z * y) ^ (H - 3 / 2) * (1 - y) ^ (H - 1 / 2)) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ by
      have : 0 ≤ 1 - z * y := by nlinarith [hz.2, hy.2]
      have : 0 ≤ 1 - y := sub_nonneg.mpr hy.2.le; positivity
  have hval : ((1 / 2 - H) * z *
      ∫ y in (0 : ℝ)..(1 : ℝ), (1 - z * y) ^ (H - 3 / 2) * (1 - y) ^ (H - 1 / 2)) =
      ∫ y in Ioo (0 : ℝ) 1,
        (1 / 2 - H) * z * ((1 - z * y) ^ (H - 3 / 2) * (1 - y) ^ (H - 1 / 2)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_const_mul]
  have hsum_g := hasSum_of_lintegral_ofReal_eq hg_nn (integral_nonneg_of_ae hnn_ae)
    (hbeta_sum.symm.trans (ofReal_integral_eq_lintegral_ofReal hint_pos_y hnn_ae).symm)
  have hsplit : 1 + (1 / 2 - H) * z *
      (∫ y in (0 : ℝ)..(1 : ℝ), (1 - z * y) ^ (H - 3 / 2) * (1 - y) ^ (H - 1 / 2)) =
      (∫ x in Ioo (0 : ℝ) 1,
        (1 / 2 - H) * z * ((1 - z * x) ^ (H - 3 / 2) * (1 - x) ^ (H - 1 / 2))) +
        ∑ k ∈ Finset.range 1, molchanSeriesCoeff H k * z ^ k := by
    rw [Finset.sum_range_one, pow_zero, mul_one, molchanSeriesCoeff_zero hH0 hH1, hval, add_comm]
  have hsum_all : HasSum (fun n : ℕ ↦ molchanSeriesCoeff H n * z ^ n)
      (1 + (1 / 2 - H) * z *
        ∫ y in (0 : ℝ)..(1 : ℝ), (1 - z * y) ^ (H - 3 / 2) * (1 - y) ^ (H - 1 / 2)) := by
    rw [hsplit, ← hasSum_nat_add_iff 1]; exact hsum_g
  have hkernel_eq : molchanKernel H 1 (1 - z) =
      (molchanConstant H * z ^ (H - 1 / 2) * (1 - z) ^ (1 / 2 - H)) *
        (1 + (1 / 2 - H) * z *
          ∫ y in (0 : ℝ)..(1 : ℝ), (1 - z * y) ^ (H - 3 / 2) * (1 - y) ^ (H - 1 / 2)) := by
    unfold molchanKernel
    rw [hint_chg, one_div, Real.inv_rpow h1z.le, ← Real.rpow_neg h1z.le,
      show 1 - (1 - z) = z by ring, show -(H - 1 / 2) = 1 / 2 - H by ring,
      show (molchanConstant H * z ^ (H - 1 / 2) * (1 - z) ^ (1 / 2 - H)) *
          (1 + (1 / 2 - H) * z *
            ∫ y in (0 : ℝ)..(1 : ℝ), (1 - z * y) ^ (H - 3 / 2) * (1 - y) ^ (H - 1 / 2)) =
        molchanConstant H * ((1 - z) ^ (1 / 2 - H) * z ^ (H - 1 / 2) -
          (H - 1 / 2) * (1 - z) ^ (1 / 2 - H) * ((z ^ (H - 1 / 2) * z) *
            ∫ y in (0 : ℝ)..(1 : ℝ), (1 - z * y) ^ (H - 3 / 2) * (1 - y) ^ (H - 1 / 2))) by ring,
      ← Real.rpow_add_one hz0.ne', show H - 1 / 2 + 1 = H + 1 / 2 by ring]
  rw [hkernel_eq]; simpa only [mul_assoc] using
    hsum_all.mul_left (molchanConstant H * z ^ (H - 1 / 2) * (1 - z) ^ (1 / 2 - H))

/-- Power moment `∫₀¹ K_H(1, s) s ^ (H - 1 / 2) ds = c_H / (2 H)` for `H ∈ (0, 1 / 2)`. -/
public theorem integral_molchanKernel_mul_rpow_one {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    ∫ s in (0 : ℝ)..(1 : ℝ), molchanKernel H 1 s * s ^ (H - 1 / 2) =
      molchanConstant H / (2 * H) := by
  have hc := molchanConstant_pos hH0 hH1
  have hchg : (∫ s in (0 : ℝ)..(1 : ℝ), molchanKernel H 1 s * s ^ (H - 1 / 2)) =
      ∫ z in (0 : ℝ)..(1 : ℝ), molchanKernel H 1 (1 - z) * (1 - z) ^ (H - 1 / 2) := by
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ molchanKernel H 1 s * s ^ (H - 1 / 2)) (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
    simpa only [sub_zero, sub_self] using h1.symm
  let f : ℕ → ℝ := fun n ↦ molchanConstant H * molchanSeriesCoeff H n / (H + 1 / 2 + n)
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n ↦
    div_nonneg (mul_nonneg hc.le (molchanSeriesCoeff_pos hH0 hH1 n).le)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let term : ℕ → ℝ → ℝ := fun n z ↦
    (molchanConstant H * molchanSeriesCoeff H n) * z ^ (H - 1 / 2 + n)
  have hterm_eq : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ n : ℕ,
      molchanConstant H * z ^ (H - 1 / 2) * (1 - z) ^ (1 / 2 - H) *
        molchanSeriesCoeff H n * z ^ n * (1 - z) ^ (H - 1 / 2) = term n z := by
    intro z hz n; dsimp only [term]
    rw [show molchanConstant H * z ^ (H - 1 / 2) * (1 - z) ^ (1 / 2 - H) *
          molchanSeriesCoeff H n * z ^ n * (1 - z) ^ (H - 1 / 2) =
        (molchanConstant H * molchanSeriesCoeff H n) *
          ((1 - z) ^ (1 / 2 - H) * (1 - z) ^ (H - 1 / 2)) * (z ^ (H - 1 / 2) * z ^ n) by ring,
      ← Real.rpow_add (sub_pos.mpr hz.2), show (1 / 2 - H) + (H - 1 / 2) = 0 by ring,
      Real.rpow_zero, mul_one, ← Real.rpow_natCast z n, ← Real.rpow_add hz.1]
  have hpt_eq : ∀ z ∈ Ioo (0 : ℝ) 1,
      molchanKernel H 1 (1 - z) * (1 - z) ^ (H - 1 / 2) = ∑' n : ℕ, term n z := fun z hz ↦
    (((hasSum_molchanKernel_one_sub hH0 hH1 hz).mul_right
      ((1 - z) ^ (H - 1 / 2))).tsum_eq).symm.trans (tsum_congr (hterm_eq z hz))
  have hlint :
      ∫⁻ z in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (molchanKernel H 1 (1 - z) * (1 - z) ^ (H - 1 / 2)) =
      ∑' n : ℕ, ENNReal.ofReal (f n) := by
    rw [setLIntegral_congr_fun measurableSet_Ioo fun z hz ↦ congrArg ENNReal.ofReal (hpt_eq z hz),
      lintegral_ofReal_tsum_Ioo (fun n ↦ by fun_prop)
        (fun n z hz ↦ mul_nonneg (mul_nonneg hc.le (molchanSeriesCoeff_pos hH0 hH1 n).le)
          (Real.rpow_nonneg hz.1.le _))
        (fun z hz ↦ ((hasSum_molchanKernel_one_sub hH0 hH1 hz).mul_right
          ((1 - z) ^ (H - 1 / 2))).summable.congr (hterm_eq z hz))]
    refine tsum_congr fun n ↦ ?_
    have hc_nn : 0 ≤ molchanConstant H * molchanSeriesCoeff H n :=
      mul_nonneg hc.le (molchanSeriesCoeff_pos hH0 hH1 n).le
    have hp : -1 < H - 1 / 2 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hnn_r : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun z : ℝ ↦ z ^ (H - 1 / 2 + (n : ℝ)) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦ Real.rpow_nonneg hz.1.le _
    dsimp only [term, f]; simp_rw [ENNReal.ofReal_mul hc_nn]
    rw [lintegral_const_mul _ (by fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hp) hnn_r,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl hp),
      Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n] : H - 1 / 2 + (n : ℝ) + 1 ≠ 0),
      Real.one_rpow, sub_zero, show H - 1 / 2 + (n : ℝ) + 1 = H + 1 / 2 + n by ring,
      ← ENNReal.ofReal_mul hc_nn, mul_one_div]
  have hG12 : 0 < Real.Gamma (1 / 2 - H) := Real.Gamma_pos_of_pos (by linarith)
  have hGb : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2H : 0 < Real.Gamma (2 * H) := Real.Gamma_pos_of_pos (mul_pos two_pos hH0)
  have hsum_f : HasSum f (molchanConstant H / (2 * H)) := by
    have hgauss := Real.hasSum_gaussHypergeom_one
      (a := 1 / 2 - H) (b := 1) (c := H + 3 / 2) (by linarith) zero_lt_one (by linarith)
    have hval_simp :
        (molchanConstant H * Real.Gamma (H + 1 / 2) / Real.Gamma (1 / 2 - H)) *
          (Real.Gamma (1 / 2 - H) * Real.Gamma 1 * Real.Gamma (H + 3 / 2 - (1 / 2 - H) - 1) /
            (Real.Gamma (H + 3 / 2 - (1 / 2 - H)) * Real.Gamma (H + 3 / 2 - 1))) =
        molchanConstant H / (2 * H) := by
      rw [show H + 3 / 2 - (1 / 2 - H) - 1 = 2 * H by ring,
        show H + 3 / 2 - (1 / 2 - H) = 2 * H + 1 by ring,
        show H + 3 / 2 - 1 = H + 1 / 2 by ring,
        Real.Gamma_one, Real.Gamma_add_one (mul_ne_zero two_ne_zero hH0.ne')]
      have h2H_ne : (2 : ℝ) * H ≠ 0 := mul_ne_zero two_ne_zero hH0.ne'
      set c12 : ℝ := 1 / 2 - H; field_simp [hG12.ne', hGb.ne', hG2H.ne', h2H_ne]
    rw [← hval_simp]
    refine (hgauss.mul_left
      (molchanConstant H * Real.Gamma (H + 1 / 2) / Real.Gamma (1 / 2 - H))).congr_fun fun n ↦ ?_
    have hGn1 : Real.Gamma (1 + (n : ℝ)) = (Nat.factorial n : ℝ) := by
      rw [add_comm]; exact Real.Gamma_nat_eq_factorial n
    have hGc : Real.Gamma (H + 3 / 2 + n) = (H + 1 / 2 + n) * Real.Gamma (H + 1 / 2 + n) := by
      have := Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n] : H + 1 / 2 + n ≠ 0)
      rwa [show H + 1 / 2 + (n : ℝ) + 1 = H + 3 / 2 + n by ring] at this
    have hm_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hGb_n : Real.Gamma (H + 1 / 2 + n) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
    have hden : H + 1 / 2 + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp only [f, molchanSeriesCoeff]; rw [hGn1, hGc]
    field_simp [hG12.ne', hGb.ne', hm_ne, hGb_n, hden]
  have hmeas_tsum : AEStronglyMeasurable
      (fun z : ℝ ↦ molchanKernel H 1 (1 - z) * (1 - z) ^ (H - 1 / 2))
      (volume.restrict (Ioo 0 1)) :=
    (Measurable.tsum fun n ↦ by fun_prop).aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦ (hpt_eq z hz).symm)
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun z : ℝ ↦ molchanKernel H 1 (1 - z) * (1 - z) ^ (H - 1 / 2) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦
      mul_nonneg (molchanKernel_nonneg hH0 hH1 (sub_pos.mpr hz.2) (by linarith [hz.1]))
        (Real.rpow_nonneg (sub_nonneg.mpr hz.2.le) _)
  rw [hchg, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact (integrableOn_of_lintegral_ofReal_eq hmeas_tsum hnn_ae
    (div_nonneg hc.le (mul_nonneg zero_le_two hH0.le))
    (hlint.trans ((ENNReal.ofReal_tsum_of_nonneg hf_nn hsum_f.summable).symm.trans
      (by rw [hsum_f.tsum_eq])))).2

/-- Kernel derivative pairing identity for `0 < H < 1 / 2` and `0 < r < v`:
`(H - 1 / 2) c_H ∫₀ʳ K_H(r, s) (v / s) ^ (H - 1 / 2) (v - s) ^ (H - 3 / 2) ds =
  H (v ^ (2H - 1) - (v - r) ^ (2H - 1))`. -/
public theorem integral_molchanKernel_mul_deriv_eq {H r v : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hr : 0 < r) (hrv : r < v) :
    IntegrableOn
        (fun s : ℝ ↦ molchanKernel H r s * (v / s) ^ (H - 1 / 2) * (v - s) ^ (H - 3 / 2))
        (Ioc 0 r) ∧
      (H - 1 / 2) * molchanConstant H *
          ∫ s in (0 : ℝ)..r,
            molchanKernel H r s * (v / s) ^ (H - 1 / 2) * (v - s) ^ (H - 3 / 2) =
        H * (v ^ (2 * H - 1) - (v - r) ^ (2 * H - 1)) := by
  have hc := molchanConstant_pos hH0 hH1
  have hv : 0 < v := hr.trans hrv
  set w : ℝ := r / v
  have hw0 : 0 < w := div_pos hr hv
  have hw1 : w < 1 := (div_lt_one hv).mpr hrv
  have hG12 : 0 < Real.Gamma (1 / 2 - H) := Real.Gamma_pos_of_pos (by linarith)
  have hG32 : 0 < Real.Gamma (3 / 2 - H) := Real.Gamma_pos_of_pos (by linarith)
  have hGb : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG12H : 0 < Real.Gamma (1 - 2 * H) := Real.Gamma_pos_of_pos (by linarith)
  let g : ℝ → ℝ := fun x ↦ molchanKernel H 1 x * x ^ (1 / 2 - H) * (1 - w * x) ^ (H - 3 / 2)
  have hscale_pt : ∀ x ∈ Ioo (0 : ℝ) 1,
      molchanKernel H r (r * x) * (v / (r * x)) ^ (H - 1 / 2) * (v - r * x) ^ (H - 3 / 2) =
        (v ^ (2 * H - 1) * w / r) * g x := by
    intro x hx
    have hsc := molchanKernel_scaling (H := H) hr hx.1 hx.2; rw [mul_one] at hsc
    have hvs : (v / (r * x)) ^ (H - 1 / 2) = w ^ (1 / 2 - H) * x ^ (1 / 2 - H) := by
      rw [show v / (r * x) = (w * x)⁻¹ by dsimp [w]; field_simp [hr.ne', hv.ne', hx.1.ne'],
        Real.inv_rpow (mul_nonneg hw0.le hx.1.le), Real.mul_rpow hw0.le hx.1.le, mul_inv,
        ← Real.rpow_neg hw0.le, ← Real.rpow_neg hx.1.le, show -(H - 1 / 2) = 1 / 2 - H by ring]
    have hvsub : (v - r * x) ^ (H - 3 / 2) = v ^ (H - 3 / 2) * (1 - w * x) ^ (H - 3 / 2) := by
      rw [show v - r * x = v * (1 - w * x) by dsimp [w]; field_simp [hv.ne'],
        Real.mul_rpow hv.le (by nlinarith [hw1, hx.2])]
    have hpref : v ^ (2 * H - 1) * w / r = r ^ (H - 1 / 2) * w ^ (1 / 2 - H) * v ^ (H - 3 / 2) := by
      rw [div_eq_iff hr.ne']; dsimp [w]
      rw [Real.div_rpow hr.le hv.le, div_eq_mul_inv (r ^ _), ← Real.rpow_neg hv.le,
        show (r ^ (H - 1 / 2) * (r ^ (1 / 2 - H) * v ^ (-(1 / 2 - H))) * v ^ (H - 3 / 2)) * r =
          (r ^ (H - 1 / 2) * r ^ (1 / 2 - H) * r) * (v ^ (-(1 / 2 - H)) * v ^ (H - 3 / 2)) by ring,
        ← Real.rpow_add hr, show H - 1 / 2 + (1 / 2 - H) = 0 by ring, Real.rpow_zero,
        one_mul, ← Real.rpow_add hv, show -(1 / 2 - H) + (H - 3 / 2) = 2 * H - 2 by ring,
        show v ^ (2 * H - 1) * (r / v) = (v ^ (2 * H - 1) * v⁻¹) * r by ring,
        ← Real.rpow_neg_one, ← Real.rpow_add hv, show 2 * H - 1 + -1 = 2 * H - 2 by ring]; ring
    dsimp only [g]; rw [hsc, hvs, hvsub, hpref]; ring
  have hchg : (∫ s in (0 : ℝ)..r,
      molchanKernel H r s * (v / s) ^ (H - 1 / 2) * (v - s) ^ (H - 3 / 2)) =
      (v ^ (2 * H - 1) * w) * ∫ x in (0 : ℝ)..(1 : ℝ), g x := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun s : ℝ ↦ molchanKernel H r s * (v / s) ^ (H - 1 / 2) * (v - s) ^ (H - 3 / 2))
      hr.ne' (a := (0 : ℝ)) (b := (1 : ℝ))
    rw [mul_zero, mul_one, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hr.ne'] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul r,
      ← intervalIntegral.integral_const_mul (v ^ (2 * H - 1) * w)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    have hH12 : H - 2⁻¹ ≠ 0 := by linarith
    have h12H : 2⁻¹ - H ≠ 0 := by linarith
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simp [g, molchanKernel, Real.zero_rpow hH12, Real.zero_rpow h12H]
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · simp [g, molchanKernel, Real.zero_rpow hH12]
    rw [hscale_pt x ⟨hx0, hx1⟩]; field_simp [hr.ne']
  let term : ℕ × ℕ → ℝ → ℝ := fun p x ↦
    (molchanConstant H * molchanSeriesCoeff H p.1 *
      (Real.Gamma (3 / 2 - H + p.2) / (Real.Gamma (3 / 2 - H) * (Nat.factorial p.2 : ℝ))) *
      w ^ p.2) * (x ^ ((2 - 2 * H + (p.2 : ℝ)) - 1) * (1 - x) ^ ((H + 1 / 2 + (p.1 : ℝ)) - 1))
  have hterm_nn : ∀ p x, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ term p x := fun p x hx ↦ by
    dsimp only [term]
    have := (molchanSeriesCoeff_pos hH0 hH1 p.1).le
    have := (Real.Gamma_pos_of_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) p.2] : 0 < 3 / 2 - H + p.2)).le
    have := hx.1.le; have := sub_nonneg.mpr hx.2.le; positivity
  have hterm_prod : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ p : ℕ × ℕ,
      (molchanConstant H * (1 - x) ^ (H - 1 / 2) * x ^ (1 / 2 - H) *
        molchanSeriesCoeff H p.1 * (1 - x) ^ p.1) *
      (((Real.Gamma (3 / 2 - H + p.2) / (Real.Gamma (3 / 2 - H) * (Nat.factorial p.2 : ℝ))) *
        (w * x) ^ p.2) * x ^ (1 / 2 - H)) = term p x := by
    intro x hx p; dsimp only [term]
    rw [mul_pow, show (molchanConstant H * (1 - x) ^ (H - 1 / 2) * x ^ (1 / 2 - H) *
          molchanSeriesCoeff H p.1 * (1 - x) ^ p.1) *
        (((Real.Gamma (3 / 2 - H + p.2) / (Real.Gamma (3 / 2 - H) * (Nat.factorial p.2 : ℝ))) *
          (w ^ p.2 * x ^ p.2)) * x ^ (1 / 2 - H)) =
        (molchanConstant H * molchanSeriesCoeff H p.1 *
          (Real.Gamma (3 / 2 - H + p.2) / (Real.Gamma (3 / 2 - H) * (Nat.factorial p.2 : ℝ))) *
          w ^ p.2) *
          ((x ^ (1 / 2 - H) * x ^ (1 / 2 - H) * x ^ p.2) *
            ((1 - x) ^ (H - 1 / 2) * (1 - x) ^ p.1)) by ring,
      ← Real.rpow_natCast x p.2, ← Real.rpow_add hx.1, ← Real.rpow_add hx.1,
      ← Real.rpow_natCast (1 - x) p.1, ← Real.rpow_add (sub_pos.mpr hx.2),
      show 1 / 2 - H + (1 / 2 - H) + (p.2 : ℝ) = (2 - 2 * H + (p.2 : ℝ)) - 1 by ring,
      show H - 1 / 2 + (p.1 : ℝ) = (H + 1 / 2 + (p.1 : ℝ)) - 1 by ring]
  have hpt_g : ∀ x ∈ Ioo (0 : ℝ) 1, g x = ∑' p : ℕ × ℕ, term p x := by
    intro x hx
    have hs1 := hasSum_molchanKernel_one_sub hH0 hH1 ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩
    rw [sub_sub_cancel] at hs1
    have hs2 := Real.hasSum_negBinom (by linarith : 0 < 3 / 2 - H)
      (mul_nonneg hw0.le hx.1.le) (by nlinarith [hw1, hx.2])
    have h2 : (∑' m : ℕ,
          (Real.Gamma (3 / 2 - H + m) / (Real.Gamma (3 / 2 - H) * (Nat.factorial m : ℝ))) *
            (w * x) ^ m) * x ^ (1 / 2 - H) =
        ∑' m : ℕ,
          ((Real.Gamma (3 / 2 - H + m) / (Real.Gamma (3 / 2 - H) * (Nat.factorial m : ℝ))) *
            (w * x) ^ m) * x ^ (1 / 2 - H) := tsum_mul_right.symm
    dsimp only [g]
    rw [show H - 3 / 2 = -(3 / 2 - H) by ring_nf,
      show molchanKernel H 1 x * x ^ (1 / 2 - H) * (1 - w * x) ^ (-(3 / 2 - H)) =
        molchanKernel H 1 x * ((1 - w * x) ^ (-(3 / 2 - H)) * x ^ (1 / 2 - H)) by ring,
      ← hs1.tsum_eq, ← hs2.tsum_eq, h2]
    exact (tsum_mul_tsum_of_summable_norm hs1.summable.norm
      (hs2.summable.mul_right _).norm).trans (tsum_congr (hterm_prod x hx))
  let outerTerm0 : ℕ → ℝ := fun m ↦
    molchanConstant H * (Real.Gamma (H + 1 / 2) / Real.Gamma (3 / 2 - H)) *
      (Real.Gamma (2 - 2 * H + m) / (Nat.factorial (m + 1) : ℝ)) * w ^ m
  have houter0_nn : ∀ m : ℕ, 0 ≤ outerTerm0 m := fun m ↦ by
    dsimp only [outerTerm0]
    have := (Real.Gamma_pos_of_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) m] : 0 < 2 - 2 * H + m)).le; positivity
  have houter0_sum : HasSum outerTerm0
      (w⁻¹ * (molchanConstant H * fbmBeta (1 - 2 * H) (H + 1 / 2) *
        ((1 - w) ^ (2 * H - 1) - 1))) := by
    let nbTerm : ℕ → ℝ := fun k ↦
      (Real.Gamma (1 - 2 * H + k) / (Real.Gamma (1 - 2 * H) * (Nat.factorial k : ℝ))) * w ^ k
    have hnb := Real.hasSum_negBinom (by linarith : 0 < 1 - 2 * H) hw0.le hw1
    have hnb_shift : HasSum (fun m : ℕ ↦ nbTerm (m + 1)) ((1 - w) ^ (2 * H - 1) - 1) := by
      rw [hasSum_nat_add_iff 1]
      simpa [nbTerm, hG12H.ne', show -(1 - 2 * H) = 2 * H - 1 by ring_nf] using hnb
    have hbeta_eq : fbmBeta (1 - 2 * H) (H + 1 / 2) =
        Real.Gamma (H + 1 / 2) * Real.Gamma (1 - 2 * H) / Real.Gamma (3 / 2 - H) := by
      unfold fbmBeta; rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        Real.betaIntegral_eq_gamma_div (by linarith) (by linarith),
        mul_comm (Real.Gamma (1 - 2 * H)), show 1 - 2 * H + (H + 1 / 2) = 3 / 2 - H by ring]
    have hw_sum : HasSum (fun m : ℕ ↦ w * outerTerm0 m)
        (molchanConstant H * fbmBeta (1 - 2 * H) (H + 1 / 2) *
          ((1 - w) ^ (2 * H - 1) - 1)) := by
      rw [hbeta_eq]
      refine (hnb_shift.mul_left
        (molchanConstant H * (Real.Gamma (H + 1 / 2) * Real.Gamma (1 - 2 * H) /
          Real.Gamma (3 / 2 - H)))).congr_fun fun m ↦ ?_
      dsimp only [outerTerm0, nbTerm]
      rw [Nat.cast_add, Nat.cast_one, show 1 - 2 * H + ((m : ℝ) + 1) = 2 - 2 * H + m by ring,
        pow_succ]
      field_simp [hG12H.ne', hG32.ne']
      exact (mul_div_mul_right _ _ (Real.Gamma_pos_of_pos (by linarith)).ne').symm
    simpa [inv_mul_cancel_left₀ hw0.ne'] using hw_sum.mul_left w⁻¹
  have hlint_g :
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (g x) =
        ENNReal.ofReal (w⁻¹ * (molchanConstant H * fbmBeta (1 - 2 * H) (H + 1 / 2) *
          ((1 - w) ^ (2 * H - 1) - 1))) := by
    have hpt_enn : ∀ x ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (g x) = ∑' p : ℕ × ℕ, ENNReal.ofReal (term p x) := by
      intro x hx
      have hs1 := hasSum_molchanKernel_one_sub hH0 hH1 ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩
      rw [sub_sub_cancel] at hs1
      have hs2 := Real.hasSum_negBinom (by linarith : 0 < 3 / 2 - H)
        (mul_nonneg hw0.le hx.1.le) (by nlinarith [hw1, hx.2])
      have hsumm : Summable fun p : ℕ × ℕ ↦ term p x :=
        (summable_mul_of_summable_norm hs1.summable.norm
          (hs2.summable.mul_right (x ^ (1 / 2 - H))).norm).congr fun p ↦ hterm_prod x hx p
      rw [hpt_g x hx, ENNReal.ofReal_tsum_of_nonneg (fun p ↦ hterm_nn p x hx) hsumm]
    rw [setLIntegral_congr_fun measurableSet_Ioo hpt_enn,
      lintegral_tsum fun p ↦ (by fun_prop : Measurable _).ennreal_ofReal.aemeasurable,
      tsum_prod', tsum_comm]
    refine (tsum_congr fun m ↦ ?_).trans
      ((ENNReal.ofReal_tsum_of_nonneg houter0_nn houter0_sum.summable).symm.trans
        (by rw [houter0_sum.tsum_eq]))
    have hinner : HasSum
        (fun n : ℕ ↦
          molchanConstant H * molchanSeriesCoeff H n *
            (Real.Gamma (3 / 2 - H + m) / (Real.Gamma (3 / 2 - H) * (Nat.factorial m : ℝ))) *
            w ^ m * (Real.Gamma (2 - 2 * H + m) * Real.Gamma (H + 1 / 2 + n) /
              Real.Gamma (2 - 2 * H + m + (H + 1 / 2 + n))))
        (outerTerm0 m) := by
      have hgauss := Real.hasSum_gaussHypergeom_one
        (a := 1 / 2 - H) (b := 1) (c := 5 / 2 - H + m)
        (by linarith) zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have hGm1 : Real.Gamma (5 / 2 - H + m - (1 / 2 - H) - 1) = (Nat.factorial m : ℝ) := by
        rw [show 5 / 2 - H + (m : ℝ) - (1 / 2 - H) - 1 = (m : ℝ) + 1 by ring]
        exact Real.Gamma_nat_eq_factorial m
      have hGm2 : Real.Gamma (5 / 2 - H + m - (1 / 2 - H)) = (Nat.factorial (m + 1) : ℝ) := by
        rw [show 5 / 2 - H + (m : ℝ) - (1 / 2 - H) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
        exact Real.Gamma_nat_eq_factorial (m + 1)
      have hG3m : Real.Gamma (5 / 2 - H + m - 1) = Real.Gamma (3 / 2 - H + m) := by congr 1; ring
      have hG3m_ne : Real.Gamma (3 / 2 - H + m) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
      have hm_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hm1_ne : (Nat.factorial (m + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
      have hpref_eq :
          (molchanConstant H * Real.Gamma (H + 1 / 2) *
            Real.Gamma (3 / 2 - H + m) * Real.Gamma (2 - 2 * H + m) * w ^ m /
            (Real.Gamma (1 / 2 - H) * Real.Gamma (3 / 2 - H) * (Nat.factorial m : ℝ))) *
          (Real.Gamma (1 / 2 - H) * Real.Gamma 1 *
            Real.Gamma (5 / 2 - H + m - (1 / 2 - H) - 1) /
            (Real.Gamma (5 / 2 - H + m - (1 / 2 - H)) * Real.Gamma (5 / 2 - H + m - 1))) =
          outerTerm0 m := by
        dsimp only [outerTerm0]; rw [hGm1, hGm2, hG3m, Real.Gamma_one]
        have h1 : Real.Gamma ((3 - H * 2 + 2 * (m : ℝ)) / 2) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
        have h2 : Real.Gamma ((1 - H * 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
        have h3 : Real.Gamma ((3 - H * 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
        field_simp [hG12.ne', hG32.ne', hGb.ne', hG3m_ne, hm_ne, hm1_ne, h1, h2, h3]
      rw [← hpref_eq]
      refine (hgauss.mul_left
        (molchanConstant H * Real.Gamma (H + 1 / 2) *
          Real.Gamma (3 / 2 - H + m) * Real.Gamma (2 - 2 * H + m) * w ^ m /
          (Real.Gamma (1 / 2 - H) * Real.Gamma (3 / 2 - H) * (Nat.factorial m : ℝ)))).congr_fun
        fun n ↦ ?_
      have hGn1 : Real.Gamma (1 + (n : ℝ)) = (Nat.factorial n : ℝ) := by
        rw [add_comm]; exact Real.Gamma_nat_eq_factorial n
      have hGb_n : Real.Gamma (H + 1 / 2 + n) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
      have hG5_n : Real.Gamma (5 / 2 - H + m + n) ≠ 0 :=
        (Real.Gamma_pos_of_pos
          (by linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n])).ne'
      have hn_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      dsimp only [molchanSeriesCoeff]
      rw [hGn1, show 2 - 2 * H + m + (H + 1 / 2 + n) = 5 / 2 - H + m + n by ring]
      field_simp [hG12.ne', hG32.ne', hGb.ne', hGb_n, hG5_n, hn_ne]
    have hinner_nn : ∀ n : ℕ, 0 ≤
        molchanConstant H * molchanSeriesCoeff H n *
          (Real.Gamma (3 / 2 - H + m) / (Real.Gamma (3 / 2 - H) * (Nat.factorial m : ℝ))) *
          w ^ m * (Real.Gamma (2 - 2 * H + m) * Real.Gamma (H + 1 / 2 + n) /
            Real.Gamma (2 - 2 * H + m + (H + 1 / 2 + n))) := fun n ↦ by
      have := (molchanSeriesCoeff_pos hH0 hH1 n).le
      have := (Real.Gamma_pos_of_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) m] : 0 < 3 / 2 - H + m)).le
      have := (Real.Gamma_pos_of_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) m] : 0 < 2 - 2 * H + m)).le
      have := (Real.Gamma_pos_of_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) n] : 0 < H + 1 / 2 + n)).le
      have := (Real.Gamma_pos_of_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n] :
          0 < 2 - 2 * H + m + (H + 1 / 2 + n))).le; positivity
    have hbeta_eq : ∀ n : ℕ,
        (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (term (n, m) x)) =
          ENNReal.ofReal
            (molchanConstant H * molchanSeriesCoeff H n *
              (Real.Gamma (3 / 2 - H + m) / (Real.Gamma (3 / 2 - H) * (Nat.factorial m : ℝ))) *
              w ^ m * (Real.Gamma (2 - 2 * H + m) * Real.Gamma (H + 1 / 2 + n) /
                Real.Gamma (2 - 2 * H + m + (H + 1 / 2 + n)))) := fun n ↦ by
      have h1 := (molchanSeriesCoeff_pos hH0 hH1 n).le
      have h2 := (Real.Gamma_pos_of_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) m] : 0 < 3 / 2 - H + m)).le
      exact lintegral_ofReal_beta_Ioo (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact (tsum_congr hbeta_eq).trans
      ((ENNReal.ofReal_tsum_of_nonneg hinner_nn hinner.summable).symm.trans
        (by rw [hinner.tsum_eq]))
  have hmeas_g : AEStronglyMeasurable g (volume.restrict (Ioo 0 1)) :=
    (Measurable.tsum fun p : ℕ × ℕ ↦ by fun_prop).aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ (hpt_g x hx).symm)
  have hnn_g : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
      mul_nonneg (mul_nonneg (molchanKernel_nonneg hH0 hH1 hx.1 hx.2) (Real.rpow_nonneg hx.1.le _))
        (Real.rpow_nonneg (by nlinarith [hw1, hx.2]) _)
  have hC_nn : 0 ≤ w⁻¹ * (molchanConstant H * fbmBeta (1 - 2 * H) (H + 1 / 2) *
      ((1 - w) ^ (2 * H - 1) - 1)) := by
    refine mul_nonneg (inv_nonneg.mpr hw0.le)
      (mul_nonneg (mul_nonneg hc.le (fbmBeta_pos (by linarith) (by linarith)).le) ?_)
    have h1 : (1 : ℝ) ≤ (1 - w) ^ (2 * H - 1) := by
      conv_lhs => rw [← Real.one_rpow (2 * H - 1)]
      exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hw1) (by linarith : 1 - w ≤ 1)
        (by linarith : 2 * H - 1 ≤ 0)
    linarith
  obtain ⟨hg_int_oo, hg_val⟩ := integrableOn_of_lintegral_ofReal_eq hmeas_g hnn_g hC_nn hlint_g
  have hg_int_oc : IntegrableOn g (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo' (by simp)).mpr hg_int_oo
  have hdom : IntegrableOn
      (fun s : ℝ ↦ molchanKernel H r s * (v / s) ^ (H - 1 / 2) * (v - s) ^ (H - 3 / 2))
      (Ioc 0 r) := by
    have hmap_vol : Measure.map (fun s : ℝ ↦ r⁻¹ * s) volume = ENNReal.ofReal r • volume := by
      rw [Real.map_volume_mul_left (inv_ne_zero hr.ne')]; congr 2; rw [inv_inv, abs_of_pos hr]
    have hpre : ((fun s : ℝ ↦ r⁻¹ * s) ⁻¹' Ioc 0 1) = Ioc 0 r := by
      ext s; simp [Ioc, inv_pos, hr, inv_mul_le_iff₀ hr]
    have hmap : IntegrableOn (fun s : ℝ ↦ g (s / r)) (Ioc 0 r) := by
      have h1 : IntegrableOn g (Ioc 0 1) (Measure.map (fun s : ℝ ↦ r⁻¹ * s) volume) := by
        rw [hmap_vol]; change Integrable g ((ENNReal.ofReal r • volume).restrict (Ioc 0 1))
        rw [Measure.restrict_smul]; exact hg_int_oc.smul_measure ENNReal.ofReal_ne_top
      have h2 := (integrableOn_map_equiv
        (Homeomorph.mulLeft₀ r⁻¹ (inv_ne_zero hr.ne')).toMeasurableEquiv).mp h1
      simp only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_mulLeft₀] at h2
      rw [hpre] at h2; simpa only [Function.comp_def, div_eq_inv_mul] using h2
    refine MeasureTheory.IntegrableOn.congr_fun (hmap.const_mul (v ^ (2 * H - 1) * w / r))
      (fun s hs ↦ ?_) measurableSet_Ioc
    rcases eq_or_lt_of_le hs.2 with hsr_eq | hsr
    · rw [hsr_eq, div_self hr.ne']
      simp [g, molchanKernel, Real.zero_rpow (by linarith : H - 2⁻¹ ≠ 0)]
    have hpt := hscale_pt (s / r) ⟨div_pos hs.1 hr, (div_lt_one hr).mpr hsr⟩
    rw [mul_div_cancel₀ _ hr.ne'] at hpt; exact hpt.symm
  refine ⟨hdom, ?_⟩
  rw [hchg, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hg_val]
  have hc2 : molchanConstant H ^ 2 * fbmBeta (1 - 2 * H) (H + 1 / 2) = 2 * H / (1 - 2 * H) := by
    set bval := fbmBeta (1 - 2 * H) (H + 1 / 2)
    have hb_pos : 0 < bval := fbmBeta_pos (by linarith) (by linarith)
    have hmc : molchanConstant H = Real.sqrt (2 * H / ((1 - 2 * H) * bval)) := rfl
    rw [hmc, sq, Real.mul_self_sqrt (div_nonneg (by linarith) (mul_nonneg (by linarith) hb_pos.le))]
    field_simp [hb_pos.ne', (by linarith : 1 - 2 * H ≠ 0)]
  have hv_alg : v ^ (2 * H - 1) * ((1 - w) ^ (2 * H - 1) - 1) =
      (v - r) ^ (2 * H - 1) - v ^ (2 * H - 1) := by
    dsimp [w]; rw [mul_sub, mul_one, ← Real.mul_rpow hv.le (by nlinarith [hw1]),
      show v * (1 - r / v) = v - r by field_simp [hv.ne']]
  calc (H - 1 / 2) * molchanConstant H *
        ((v ^ (2 * H - 1) * w) *
          (w⁻¹ * (molchanConstant H * fbmBeta (1 - 2 * H) (H + 1 / 2) *
            ((1 - w) ^ (2 * H - 1) - 1))))
    _ = ((H - 1 / 2) * (molchanConstant H ^ 2 * fbmBeta (1 - 2 * H) (H + 1 / 2))) *
          (v ^ (2 * H - 1) * ((1 - w) ^ (2 * H - 1) - 1)) * (w * w⁻¹) := by ring
    _ = ((H - 1 / 2) * (2 * H / (1 - 2 * H))) *
          ((v - r) ^ (2 * H - 1) - v ^ (2 * H - 1)) * 1 := by
        rw [hc2, hv_alg, mul_inv_cancel₀ hw0.ne']
    _ = H * (v ^ (2 * H - 1) - (v - r) ^ (2 * H - 1)) := by
        rw [mul_one, ← mul_div_assoc, div_mul_eq_mul_div,
          div_eq_iff (by linarith : 1 - 2 * H ≠ 0)]; ring

end MolchanKernel

end Papers.arxiv_2206_02359
