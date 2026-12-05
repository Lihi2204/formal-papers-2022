module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fausto Colantoni,
"Variance Gamma (non-local) equations", arXiv:2210.09816 (v1),
https://arxiv.org/abs/2210.09816. Original paper copyright (c) 2022 Fausto Colantoni,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2210_09816.VarianceGammaEquations

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Spatial Second-Order Time-Difference Equation for the Variance Gamma Density

Formalizes the Preliminaries spatial-second-derivative / temporal-shift equation of Beghin
(2014, Remark 3.3) cited in Fausto Colantoni, *Variance Gamma (non-local) equations*
(`arXiv:2210.09816v1`, Section 2, lines 166–173):
$$\frac{\partial^2}{\partial x^2} p(t, x) = b \left(p(t, x) - p\left(t - \frac{1}{a},
x\right)\right),
  \quad a t > 1.$$

## Main declarations

* `deriv_deriv_vgDensity_eq_sub_of_ne_zero`: pointwise identity on $\mathbb{R} \setminus \{0\}$
  under the exact paper threshold $1 < a t$.
* `deriv_deriv_vgDensity_eq_sub`: global pointwise identity on all of $\mathbb{R}$ (including
  $x = 0$) in the $C^2(\mathbb{R})$ regime $3 < 2 a t$.
* `beghin_origin_breakdown_of_two_mul_le_three` and `counterexample_beghin_at_zero`: sharp
  origin ($x = 0$) counterexamples showing that for $1 < a t \le 3/2$ (e.g. $a = b = 1, t = 5/4$),
  $p(t, \cdot)$ is not twice differentiable at $0$, $p(t - 1/a, x) \to +\infty$ as $x \to 0$, and
  the pointwise equality fails at $x = 0$.

## Source correspondence

* `main.tex` (`arXiv:2210.09816v1`, Section 2, lines 166–173).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2210_09816

/-- **Second-order spatial / temporal-difference equation away from the origin**
(`main.tex`, Section 2, lines 166–170, after Beghin 2014 Remark 3.3): for `0 < a`, `0 < b`,
`0 < t` with `1 < a * t`, and every `x ≠ 0`,
$$\partial_x^2 p(t, x) = b \left(p(t, x) - p\left(t - \frac{1}{a}, x\right)\right).$$ -/
theorem deriv_deriv_vgDensity_eq_sub_of_ne_zero {a b t x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < a * t) (hx : x ≠ 0) :
    deriv (deriv (vgDensity a b t)) x =
      b * (vgDensity a b t x - vgDensity a b (t - 1 / a) x) := by
  have ht' : 0 < t - 1 / a := by rw [sub_pos, div_lt_iff₀ ha]; linarith
  have hat' : a * (t - 1 / a) = a * t - 1 := by field_simp [ha.ne']
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  let C : ℝ := b ^ (a * t) / Real.sqrt Real.pi / Real.Gamma (a * t) *
    (1 / (2 * Real.sqrt b)) ^ (a * t - 1 / 2)
  let C' : ℝ := b ^ (a * (t - 1 / a)) / Real.sqrt Real.pi / Real.Gamma (a * (t - 1 / a)) *
    (1 / (2 * Real.sqrt b)) ^ (a * (t - 1 / a) - 1 / 2)
  let ν : ℝ := a * t - 1 / 2
  have hd1_ev : deriv (vgDensity a b t) =ᶠ[𝓝 x] fun y : ℝ ↦ C * deriv (scaledAbsBesselK ν b) y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    have hev_y : vgDensity a b t =ᶠ[𝓝 y] fun z : ℝ ↦ C * scaledAbsBesselK ν b z := by
      filter_upwards [isOpen_ne.mem_nhds hy] with z hz
      exact vgDensity_eq_besselK ha hb ht hz
    rw [hev_y.deriv_eq, deriv_const_mul]
    exact (contDiffAt_scaledAbsBesselK ν hb hy).differentiableAt (by simp)
  have hd2_x : deriv (deriv (vgDensity a b t)) x = C * deriv (deriv (scaledAbsBesselK ν b)) x := by
    rw [hd1_ev.deriv_eq, deriv_const_mul]
    exact ((contDiffAt_scaledAbsBesselK ν hb hx).derivWithin (m := 1) (by simp)).differentiableAt
      one_ne_zero
  have hν1 : ν - 1 = a * (t - 1 / a) - 1 / 2 := by dsimp [ν]; rw [hat']; ring
  have h2ν1 : 2 * ν - 1 = 2 * (a * t - 1) := by dsimp [ν]; ring
  have hγ : Real.Gamma (a * t) = (a * t - 1) * Real.Gamma (a * (t - 1 / a)) := by
    rw [hat']
    simpa [sub_add_cancel] using Real.Gamma_add_one (show a * t - 1 ≠ 0 by linarith)
  have hbpow : b ^ (a * t) = b ^ (a * (t - 1 / a)) * b := by
    rw [show a * t = a * (t - 1 / a) + 1 by rw [hat']; ring, Real.rpow_add hb, Real.rpow_one]
  have hspow : (1 / (2 * Real.sqrt b)) ^ (a * t - 1 / 2) =
      (1 / (2 * Real.sqrt b)) ^ (a * (t - 1 / a) - 1 / 2) * (1 / (2 * Real.sqrt b)) := by
    rw [show a * t - 1 / 2 = (a * (t - 1 / a) - 1 / 2) + 1 by rw [hat']; ring,
      Real.rpow_add (by positivity), Real.rpow_one]
  have hcoeff : C * (Real.sqrt b * (2 * ν - 1)) = b * C' := by
    dsimp [C, C']
    rw [hbpow, hγ, hspow, h2ν1]
    have hat1_ne : a * t - 1 ≠ 0 := by linarith
    have hγ'_ne : Real.Gamma (a * (t - 1 / a)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (mul_pos ha ht')).ne'
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hat1_ne, hγ'_ne, hpi_ne, hsb.ne']
  rw [hd2_x, deriv_deriv_scaledAbsBesselK ν hb hx,
    vgDensity_eq_besselK ha hb ht hx, vgDensity_eq_besselK ha hb ht' hx, hν1]
  dsimp only [C, C', ν] at hcoeff ⊢
  calc C * (b * scaledAbsBesselK ν b x -
          Real.sqrt b * (2 * ν - 1) * scaledAbsBesselK (a * (t - 1 / a) - 1 / 2) b x)
      = b * (C * scaledAbsBesselK ν b x) -
          (C * (Real.sqrt b * (2 * ν - 1))) * scaledAbsBesselK (a * (t - 1 / a) - 1 / 2) b x := by
          ring
    _ = b * (C * scaledAbsBesselK ν b x - C' * scaledAbsBesselK (a * (t - 1 / a) - 1 / 2) b x) := by
          rw [hcoeff]; ring

/-- **Second-order spatial / temporal-difference equation on all of $\mathbb{R}$**
(`main.tex`, Section 2, lines 166–170, after Beghin 2014 Remark 3.3): for `0 < a`, `0 < b`,
`0 < t` with `3 < 2 * a * t`, and every `x : ℝ` (including `x = 0`),
$$\partial_x^2 p(t, x) = b \left(p(t, x) - p\left(t - \frac{1}{a}, x\right)\right).$$ -/
theorem deriv_deriv_vgDensity_eq_sub {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 3 < 2 * a * t) (x : ℝ) :
    deriv (deriv (vgDensity a b t)) x =
      b * (vgDensity a b t x - vgDensity a b (t - 1 / a) x) := by
  have hat1 : 1 < a * t := by linarith
  have ht' : 0 < t - 1 / a := by rw [sub_pos, div_lt_iff₀ ha]; linarith
  have hat' : 1 < 2 * a * (t - 1 / a) := by
    have heq : 2 * a * (t - 1 / a) = 2 * a * t - 2 := by field_simp [ha.ne']
    linarith
  have hlhs_cont : Continuous (deriv (deriv (vgDensity a b t))) :=
    continuous_deriv_deriv_vgDensity ha hb ht hat
  have hrhs_cont :
      Continuous (fun y : ℝ ↦ b * (vgDensity a b t y - vgDensity a b (t - 1 / a) y)) :=
    continuous_const.mul
      ((differentiable_vgDensity ha hb ht hat1).continuous.sub
        (continuous_vgDensity_of_two_mul_gt_one ha hb ht' hat'))
  exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hlhs_cont hrhs_cont fun y hy ↦
    deriv_deriv_vgDensity_eq_sub_of_ne_zero ha hb ht hat1 hy) x

/-- Strict positivity of `vgDensity a b t 0` in the finite-origin regime `1 < 2 * a * t`. -/
private lemma vgDensity_zero_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hat : 1 < 2 * a * t) : 0 < vgDensity a b t 0 := by
  rw [vgDensity_of_pos ha hb ht]
  let f : ℝ → ℝ := fun s ↦ heatKernelPDE s 0 * gammaSubordinatorDensity a b t s
  have hf_int : IntegrableOn f (Ioi 0) := by
    let c : ℝ := (4 * Real.pi) ^ (-(1 / 2 : ℝ))
    have hgam : IntegrableOn
        (fun s : ℝ ↦ Real.exp (-(b * s)) * (b * s) ^ ((a * t - 1 / 2) - 1)) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff
        (fun y : ℝ ↦ Real.exp (-y) * y ^ ((a * t - 1 / 2) - 1)) 0 hb).mpr
        (by simpa [mul_zero] using
          Real.GammaIntegral_convergent (show 0 < a * t - 1 / 2 by linarith))
    let K : ℝ := c * (b ^ (a * t) / Real.Gamma (a * t)) * (b ^ ((a * t - 1 / 2) - 1))⁻¹
    have hbound_int : IntegrableOn
        (fun s : ℝ ↦ c * s ^ (-(1 / 2 : ℝ)) * gammaSubordinatorDensity a b t s) (Ioi 0) := by
      refine IntegrableOn.congr_fun (hgam.const_mul K) (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
      dsimp [K]
      rw [gammaSubordinatorDensity_of_pos ha hb ht hs, Real.mul_rpow hb.le hs.le,
        show (a * t - 1 / 2) - 1 = -(1 / 2 : ℝ) + (a * t - 1) by ring, Real.rpow_add hs]
      have hb_ne : b ^ (-(1 / 2 : ℝ) + (a * t - 1)) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
      field_simp [hb_ne]
    refine hbound_int.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_of_nonneg
      (mul_nonneg (heatKernelPDE_nonneg s 0) (gammaSubordinatorDensity_nonneg a b t s))]
    have hk : heatKernelPDE s 0 ≤ c * s ^ (-(1 / 2 : ℝ)) := by
      refine (heatKernelPDE_le_inv_sqrt hs 0).trans_eq ?_
      dsimp [c]
      rw [one_div, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (4 * Real.pi),
        Real.sqrt_eq_rpow s, mul_inv, Real.rpow_neg (by positivity), Real.rpow_neg hs.le]
    exact mul_le_mul_of_nonneg_right hk (gammaSubordinatorDensity_nonneg a b t s)
  have hf_pos : ∀ s ∈ Ioi (0 : ℝ), 0 < f s := fun s (hs : 0 < s) ↦ by
    dsimp [f]
    refine mul_pos (heatKernelPDE_pos hs 0) ?_
    rw [gammaSubordinatorDensity_of_pos ha hb ht hs]
    have hgam_pos : 0 < Real.Gamma (a * t) := Real.Gamma_pos_of_pos (mul_pos ha ht)
    positivity
  have hsupp : Function.support f ∩ Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s; simp only [mem_inter_iff, Function.mem_support]
    exact ⟨fun h ↦ h.2, fun hs ↦ ⟨(hf_pos s hs).ne', hs⟩⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact (hf_pos s hs).le)
    hf_int, hsupp]
  simp

/-- **Origin breakdown of Beghin's difference equation in the regime `1 < a * t` and
`2 * a * t ≤ 3`** (`main.tex`, Section 2, lines 166–173): although `a * t > 1` holds,
at `x = 0` the density `p(t, ·)` fails to be twice differentiable, the shifted subordination
integral for `p(t - 1 / a, 0)` diverges (with `p(t - 1 / a, x) → +∞` as `x → 0`), and the
pointwise equality fails. -/
theorem beghin_origin_breakdown_of_two_mul_le_three {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (h1 : 1 < a * t) (h2 : 2 * a * t ≤ 3) :
    ¬ DifferentiableAt ℝ (deriv (vgDensity a b t)) 0 ∧
    ¬ IntegrableOn (fun s ↦ heatKernelPDE s 0 * gammaSubordinatorDensity a b (t - 1 / a) s)
      (Ioi 0) ∧
    Tendsto (vgDensity a b (t - 1 / a)) (𝓝[≠] 0) atTop ∧
    deriv (deriv (vgDensity a b t)) 0 ≠
      b * (vgDensity a b t 0 - vgDensity a b (t - 1 / a) 0) := by
  have ht' : 0 < t - 1 / a := by rw [sub_pos, div_lt_iff₀ ha]; linarith
  have hat' : 2 * a * (t - 1 / a) ≤ 1 := by
    have heq : 2 * a * (t - 1 / a) = 2 * a * t - 2 := by field_simp [ha.ne']
    linarith
  have hnd : ¬ DifferentiableAt ℝ (deriv (vgDensity a b t)) 0 :=
    not_differentiableAt_deriv_vgDensity_zero_of_two_mul_le_three ha hb ht h1 h2
  have hni : ¬ IntegrableOn
      (fun s ↦ heatKernelPDE s 0 * gammaSubordinatorDensity a b (t - 1 / a) s) (Ioi 0) :=
    not_integrableOn_vgDensity_zero_of_two_mul_le_one ha hb ht' hat'
  have htop : Tendsto (vgDensity a b (t - 1 / a)) (𝓝[≠] 0) atTop :=
    tendsto_vgDensity_nhdsWithin_zero_atTop ha hb ht' hat'
  refine ⟨hnd, hni, htop, ?_⟩
  rw [deriv_zero_of_not_differentiableAt hnd, vgDensity_of_pos ha hb ht', integral_undef hni,
    sub_zero]
  have hp0 : 0 < vgDensity a b t 0 := vgDensity_zero_pos ha hb ht (by linarith)
  exact (mul_pos hb hp0).ne

/-- **Explicit counterexample to Beghin's equation at `x = 0` under `1 < a * t` alone**
(`main.tex`, Section 2, lines 166–173): instantiated at `(a, b, t) = (1, 1, 5 / 4)`, where
`a * t = 5 / 4 > 1`, `deriv (vgDensity 1 1 (5 / 4))` is not differentiable at `0`,
`vgDensity 1 1 (1 / 4)` diverges to `+∞` as `x → 0`, and the pointwise identity fails at `0`. -/
theorem counterexample_beghin_at_zero :
    ∃ a b t : ℝ, 0 < a ∧ 0 < b ∧ 0 < t ∧ 1 < a * t ∧
      ¬ DifferentiableAt ℝ (deriv (vgDensity a b t)) 0 ∧
      ¬ IntegrableOn (fun s ↦ heatKernelPDE s 0 * gammaSubordinatorDensity a b (t - 1 / a) s)
        (Ioi 0) ∧
      Tendsto (vgDensity a b (t - 1 / a)) (𝓝[≠] 0) atTop ∧
      deriv (deriv (vgDensity a b t)) 0 ≠
        b * (vgDensity a b t 0 - vgDensity a b (t - 1 / a) 0) :=
  ⟨1, 1, 5 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
    beghin_origin_breakdown_of_two_mul_le_three (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩

end Papers.arxiv_2210_09816
