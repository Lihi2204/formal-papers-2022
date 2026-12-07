module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Polekhin, "Asymptotically Stable
   Non-Falling Solutions of the Kapitza-Whitney Pendulum", arXiv:2205.12057 (v2),
   https://arxiv.org/abs/2205.12057. Original paper copyright (c) 2022 Ivan Polekhin, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PeriodicStability.LyapunovSystem
public import PaperLib.Analysis.ODE.PeriodicStability.NonautStability
public import PaperLib.Analysis.ODE.PeriodicStability.Sobolev
public import Papers.arxiv_2205_12057.EquationsOfMotion

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Errata Counterexamples for Statement Discrepancies (`arXiv:2205.12057v2`)

Machine-checked counterexamples on genuine canonical carriers demonstrating the exact hypotheses
needed in repaired versions of Theorem 1, Theorem 2, and Proposition 3's proof in
`main.tex` (documented in `README.md#formalization-notes`).

## Main declarations

* `Papers.arxiv_2205_12057.theorem_one_half_integer_resonance_counterexample`: counterexample to
  Theorem 1 without the second-order nonresonance assumption `2 * λ ∉ ℤ`
  (`λ = 1/2`).
* `Papers.arxiv_2205_12057.theorem_two_reversed_sign_counterexample`: counterexample to
  Theorem 2 with the reversed boundary signs `g(t, α) < 0` and `g(t, β) > 0` (`α > β`).
* `Papers.arxiv_2205_12057.proposition_three_proof_sign_counterexample`: disproof of the sign
  inequality `\cos φ + (a^2 / 2) \cos(2φ) ≤ 0` and bound `≤ 2 / π` in Proposition 3's proof.

## Source correspondence

- `main.tex`: Section 3.1, Theorem 1 (lines 191--212), Theorem 2
  (lines 236--261), and Proposition 3 proof (lines 286--300).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2205_12057

section ErrataCounterexamples

/-- **Counterexample to Theorem 1 without `2 * λ ∉ ℤ`**: at `λ = 1/2 ∉ ℤ`, with `S ≡ 0` and the
real-analytic `2π`-periodic perturbation
`F_x(t, (x, y), μ) = (-1 + 2 cos t) x + (2 sin t) y`,
`F_y(t, (x, y), μ) = (2 sin t) x + (-1 - 2 cos t) y`,
every hypothesis of Theorem 1 (with `∂_x F_x + ∂_y F_y = -2`, so negative averaged divergence
`-4 π μ < 0` for all `μ > 0`) is satisfied, yet the trivial `2π`-periodic solution `(0, 0)` is
**not** Lyapunov stable for any `μ > 0` (witnessed by `(δ e^{μ t} cos(t/2), δ e^{μ t} sin(t/2))`).
-/
theorem theorem_one_half_integer_resonance_counterexample :
    let lam : ℝ := 1 / 2
    let S : ℝ × ℝ → ℝ := fun _ ↦ 0
    let fx : ℝ × ℝ → ℝ := fun _ ↦ 0
    let fy : ℝ × ℝ → ℝ := fun _ ↦ 0
    let Fx : ℝ × (ℝ × ℝ) × ℝ → ℝ := fun q ↦
      (-1 + 2 * Real.cos q.1) * q.2.1.1 + 2 * Real.sin q.1 * q.2.1.2
    let Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ := fun q ↦
      2 * Real.sin q.1 * q.2.1.1 + (-1 - 2 * Real.cos q.1) * q.2.1.2
    (∀ n : ℤ, lam ≠ (n : ℝ)) ∧
    AnalyticOnNhd ℝ S univ ∧
    (∀ z : ℝ × ℝ, fx z = -fderiv ℝ (fun y ↦ S (z.1, y)) z.2 1 ∧
      fy z = fderiv ℝ (fun x ↦ S (x, z.2)) z.1 1) ∧
    AnalyticOnNhd ℝ Fx univ ∧ AnalyticOnNhd ℝ Fy univ ∧
    (∀ t z μ, Fx (t + 2 * Real.pi, z, μ) = Fx (t, z, μ) ∧
      Fy (t + 2 * Real.pi, z, μ) = Fy (t, z, μ)) ∧
    (∀ μ : ℝ, 0 < μ →
      μ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (fderiv ℝ (fun x ↦ Fx (t, (x, 0), 0)) 0 1 +
          fderiv ℝ (fun y ↦ Fy (t, (0, y), 0)) 0 1) < 0 ∧
      ODE.IsNonautPeriodicODESol (2 * Real.pi)
        (fun t ↦ ODE.lyapunovSystemField lam fx fy Fx Fy t μ) (fun _ ↦ (0, 0)) ∧
      ¬ ODE.IsNonautLyapunovStableOn
          (fun t ↦ ODE.lyapunovSystemField lam fx fy Fx Fy t μ) (fun _ ↦ (0, 0)) 0) := by
  intro lam S fx fy Fx Fy
  have hlam : ∀ n : ℤ, lam ≠ (n : ℝ) := fun n hn ↦ by
    have h2 : (1 : ℤ) = 2 * n := by
      exact_mod_cast (by dsimp [lam] at hn; linarith : (1 : ℝ) = 2 * n)
    omega
  have hFx_an : AnalyticOnNhd ℝ Fx univ := fun q _ ↦ by
    have hcos : AnalyticAt ℝ (fun p : ℝ × (ℝ × ℝ) × ℝ ↦ -1 + 2 * Real.cos p.1) q :=
      analyticAt_const.add (analyticAt_const.mul (Real.analyticAt_cos.comp analyticAt_fst))
    have hsin : AnalyticAt ℝ (fun p : ℝ × (ℝ × ℝ) × ℝ ↦ 2 * Real.sin p.1) q :=
      analyticAt_const.mul (Real.analyticAt_sin.comp analyticAt_fst)
    have hcos2 : AnalyticAt ℝ (fun p : ℝ × (ℝ × ℝ) × ℝ ↦ 2 * Real.cos p.1) q :=
      analyticAt_const.mul (Real.analyticAt_cos.comp analyticAt_fst)
    have hx : AnalyticAt ℝ (fun p : ℝ × (ℝ × ℝ) × ℝ ↦ p.2.1.1) q :=
      analyticAt_fst.comp (analyticAt_fst.comp analyticAt_snd)
    have hy : AnalyticAt ℝ (fun p : ℝ × (ℝ × ℝ) × ℝ ↦ p.2.1.2) q :=
      analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)
    exact (hcos.mul hx).add (hsin.mul hy)
  have hFy_an : AnalyticOnNhd ℝ Fy univ := fun q _ ↦ by
    have hsin : AnalyticAt ℝ (fun p : ℝ × (ℝ × ℝ) × ℝ ↦ 2 * Real.sin p.1) q :=
      analyticAt_const.mul (Real.analyticAt_sin.comp analyticAt_fst)
    have hcos : AnalyticAt ℝ (fun p : ℝ × (ℝ × ℝ) × ℝ ↦ -1 - 2 * Real.cos p.1) q :=
      analyticAt_const.sub (analyticAt_const.mul (Real.analyticAt_cos.comp analyticAt_fst))
    have hx : AnalyticAt ℝ (fun p : ℝ × (ℝ × ℝ) × ℝ ↦ p.2.1.1) q :=
      analyticAt_fst.comp (analyticAt_fst.comp analyticAt_snd)
    have hy : AnalyticAt ℝ (fun p : ℝ × (ℝ × ℝ) × ℝ ↦ p.2.1.2) q :=
      analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)
    exact (hsin.mul hx).add (hcos.mul hy)
  refine ⟨hlam, analyticOnNhd_const, fun z ↦ by simp [S, fx, fy], hFx_an, hFy_an,
    fun t z μ ↦ ⟨by simp [Fx, Real.cos_add_two_pi, Real.sin_add_two_pi],
      by simp [Fy, Real.cos_add_two_pi, Real.sin_add_two_pi]⟩, fun μ hμ ↦ ?_⟩
  have hdiv : ∫ t in (0 : ℝ)..(2 * Real.pi),
      (fderiv ℝ (fun x ↦ Fx (t, (x, 0), 0)) 0 1 +
        fderiv ℝ (fun y ↦ Fy (t, (0, y), 0)) 0 1) = -(4 * Real.pi) := by
    have hcongr : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
        fderiv ℝ (fun x ↦ Fx (t, (x, 0), 0)) 0 1 +
          fderiv ℝ (fun y ↦ Fy (t, (0, y), 0)) 0 1 = -2 := fun t _ ↦ by
      have hdx : HasDerivAt (fun x : ℝ ↦ Fx (t, (x, 0), 0)) (-1 + 2 * Real.cos t) 0 := by
        simpa [Fx] using ((hasDerivAt_id (0 : ℝ)).const_mul (-1 + 2 * Real.cos t)).congr_deriv
          (by ring)
      have hdy : HasDerivAt (fun y : ℝ ↦ Fy (t, (0, y), 0)) (-1 - 2 * Real.cos t) 0 := by
        simpa [Fy] using ((hasDerivAt_id (0 : ℝ)).const_mul (-1 - 2 * Real.cos t)).congr_deriv
          (by ring)
      rw [hdx.hasFDerivAt.fderiv, hdy.hasFDerivAt.fderiv]; simp; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]; ring
  have hneg : μ * ∫ t in (0 : ℝ)..(2 * Real.pi),
      (fderiv ℝ (fun x ↦ Fx (t, (x, 0), 0)) 0 1 +
        fderiv ℝ (fun y ↦ Fy (t, (0, y), 0)) 0 1) < 0 := by
    rw [hdiv]; have hpi := Real.pi_pos; nlinarith
  have hper : ODE.IsNonautPeriodicODESol (2 * Real.pi)
      (fun t ↦ ODE.lyapunovSystemField lam fx fy Fx Fy t μ) (fun _ ↦ (0, 0)) := by
    refine ⟨fun _ ↦ rfl, fun t ↦ ?_⟩
    exact (hasDerivAt_const t ((0 : ℝ), (0 : ℝ))).congr_deriv
      (by ext <;> simp [ODE.lyapunovSystemField_apply, fx, fy, Fx, Fy])
  refine ⟨hneg, hper, fun hstab ↦ ?_⟩
  obtain ⟨δ, hδ, _, hbd⟩ := hstab.2 1 zero_lt_one
  let c : ℝ := δ / 2
  have hc_pos : 0 < c := half_pos hδ
  let x : ℝ → ℝ × ℝ := fun t ↦
    (c * Real.exp (μ * t) * Real.cos (t / 2), c * Real.exp (μ * t) * Real.sin (t / 2))
  have hx_sol : ODE.IsNonautForwardODESolIci
      (fun t ↦ ODE.lyapunovSystemField lam fx fy Fx Fy t μ) 0 x := by
    intro t _
    have hexp : HasDerivAt (fun s : ℝ ↦ c * Real.exp (μ * s))
        (μ * (c * Real.exp (μ * t))) t := by
      have h := (((hasDerivAt_id' t).const_mul μ).exp).const_mul c
      exact h.congr_deriv (by ring)
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s / 2)) (-Real.sin (t / 2) * (1 / 2)) t :=
      (Real.hasDerivAt_cos (t / 2)).comp (h := fun s : ℝ ↦ s / 2) t
        ((hasDerivAt_id' t).div_const 2)
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s / 2)) (Real.cos (t / 2) * (1 / 2)) t :=
      (Real.hasDerivAt_sin (t / 2)).comp (h := fun s : ℝ ↦ s / 2) t
        ((hasDerivAt_id' t).div_const 2)
    have htr1 : Real.cos t * Real.cos (t / 2) + Real.sin t * Real.sin (t / 2) =
        Real.cos (t / 2) := by
      rw [← Real.cos_sub]; congr 1; ring
    have htr2 : Real.sin t * Real.cos (t / 2) - Real.cos t * Real.sin (t / 2) =
        Real.sin (t / 2) := by
      rw [← Real.sin_sub]; congr 1; ring
    have h1 : HasDerivAt (fun s ↦ c * Real.exp (μ * s) * Real.cos (s / 2))
        (ODE.lyapunovSystemField lam fx fy Fx Fy t μ (x t)).1 t :=
      (hexp.mul hcos).congr_deriv (by
        simp only [ODE.lyapunovSystemField_apply, lam, fx, Fx, x]
        linear_combination -2 * μ * c * Real.exp (μ * t) * htr1)
    have h2 : HasDerivAt (fun s ↦ c * Real.exp (μ * s) * Real.sin (s / 2))
        (ODE.lyapunovSystemField lam fx fy Fx Fy t μ (x t)).2 t :=
      (hexp.mul hsin).congr_deriv (by
        simp only [ODE.lyapunovSystemField_apply, lam, fy, Fy, x]
        linear_combination -2 * μ * c * Real.exp (μ * t) * htr2)
    exact h1.hasDerivWithinAt.prodMk h2.hasDerivWithinAt
  have hx0 : ‖x 0 - (0, 0)‖ < δ := by
    simp [x, c, Real.norm_of_nonneg hc_pos.le]
    linarith
  have ht_tend : Tendsto (fun n : ℕ ↦ c * Real.exp (μ * (4 * Real.pi * (n : ℝ)))) atTop atTop := by
    have ht1 : Tendsto (fun n : ℕ ↦ (μ * (4 * Real.pi)) * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hμ (by positivity : 0 < 4 * Real.pi))
    have ht2 := (Real.tendsto_exp_atTop.comp ht1).const_mul_atTop hc_pos
    refine ht2.congr fun n ↦ ?_
    dsimp only [Function.comp_def]; ring_nf
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp ht_tend 2).exists
  have hN_nonneg : (0 : ℝ) ≤ 4 * Real.pi * (N : ℝ) := by positivity
  have hmem := hbd x hx_sol hx0 (4 * Real.pi * (N : ℝ)) hN_nonneg
  have hxN : x (4 * Real.pi * (N : ℝ)) = (c * Real.exp (μ * (4 * Real.pi * (N : ℝ))), 0) := by
    have harg : (4 * Real.pi * (N : ℝ)) / 2 = ((N : ℕ) : ℝ) * (2 * Real.pi) := by ring
    have hsin0 : Real.sin (((N : ℕ) : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show ((N : ℕ) : ℝ) * (2 * Real.pi) = ((2 * N : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]
    simp [x, harg, Real.cos_nat_mul_two_pi, hsin0]
  have hnorm : ‖x (4 * Real.pi * (N : ℝ)) - (0, 0)‖ =
      c * Real.exp (μ * (4 * Real.pi * (N : ℝ))) := by
    rw [hxN, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_zero,
      Real.norm_of_nonneg (mul_pos hc_pos (Real.exp_pos _)).le, norm_zero,
      max_eq_left (mul_pos hc_pos (Real.exp_pos _)).le]
  rw [hnorm] at hmem
  linarith [hN]

/-- **Counterexample to Theorem 2 with reversed boundary signs**: for `c = 1`, `α = 1 > β = -1`,
`g(t, x) = -x`, and `f(t) = 1 / 10`, we have `g(t, α) = -1 < 0`, `g(t, β) = 1 > 0`,
`f ∈ ODE.MemDampedTorresSet ⊤ 1`, and `∂_x g(t, x) = -1 ≤ f(t)` everywhere. Yet every global
solution `x` of `x'' + x' + g(t, x) = 0` remaining in `(-1, 1)` for all `t : ℝ` is identically
`0`, and `0` is **not** Lyapunov stable. -/
theorem theorem_two_reversed_sign_counterexample :
    let c : ℝ := 1
    let α : ℝ := 1
    let β : ℝ := -1
    let g : ℝ → ℝ → ℝ := fun _ x ↦ -x
    let f : ℝ → ℝ := fun _ ↦ 1 / 10
    β < α ∧
    (∀ t : ℝ, g t α < 0 ∧ 0 < g t β) ∧
    ODE.MemDampedTorresSet ⊤ c f ∧
    (∀ t x : ℝ, deriv (fun y ↦ g t y) x ≤ f t) ∧
    (∀ x : ℝ → ℝ, ContDiff ℝ 2 x →
      (∀ t : ℝ, deriv (deriv x) t + c * deriv x t + g t (x t) = 0) →
      (∀ t : ℝ, x t ∈ Ioo β α) → ∀ t : ℝ, x t = 0) ∧
    ¬ ODE.IsNonautLyapunovStableOn (fun t (z : ℝ × ℝ) ↦ (z.2, -c * z.2 - g t z.1))
        (fun _ ↦ (0, 0)) 0 := by
  intro c α β g f
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set μ_m : Measure ℝ := Measure.restrict volume (Ioo 0 (2 * Real.pi))
  have hμ_ne : μ_m ≠ 0 := by
    intro h0
    have h1 : μ_m univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
    linarith
  have hf_mem : ODE.MemDampedTorresSet ⊤ c f := by
    refine ⟨(le_top : (1 : ℝ≥0∞) ≤ ⊤),
      ODE.IsPosPeriodicAE.of_pos_on_Ioo h2pi (fun _ _ ↦ by norm_num),
      memLp_const (1 / 10 : ℝ), ?_⟩
    rw [eLpNorm_exponent_top aestronglyMeasurable_const, eLpNormEssSup_const (1 / 10 : ℝ) hμ_ne]
    simp [c]
    norm_num
  have hdx : ∀ t x : ℝ, deriv (fun y ↦ g t y) x ≤ f t := fun t x ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ g t y) (-1) x := (hasDerivAt_id' x).neg
    rw [hd.deriv]; dsimp [f]; norm_num
  refine ⟨by norm_num, fun _ ↦ ⟨by norm_num, by norm_num⟩, hf_mem, hdx, ?_, ?_⟩
  · intro x hx_c2 hx_ode hx_Ioo
    let r₁ : ℝ := (-1 + Real.sqrt 5) / 2
    let r₂ : ℝ := (-1 - Real.sqrt 5) / 2
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hr_sum : r₁ + r₂ = -1 := by dsimp [r₁, r₂]; ring
    have hr_prod : r₁ * r₂ = -1 := by
      dsimp [r₁, r₂]; linear_combination -hsq5 / 4
    have hr₁_pos : 0 < r₁ := by
      have h1 : 1 < Real.sqrt 5 := by
        simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 5)
      dsimp [r₁]; linarith
    have hr₂_neg : r₂ < 0 := by
      have h1 : 1 < Real.sqrt 5 := by
        simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 5)
      dsimp [r₂]; linarith
    have hr_diff : r₁ - r₂ ≠ 0 := by linarith
    have hx_d1 : ∀ t, HasDerivAt x (deriv x t) t := fun t ↦
      (hx_c2.differentiable (by norm_num) t).hasDerivAt
    have hx_d2 : ∀ t, HasDerivAt (deriv x) (-deriv x t + x t) t := fun t ↦ by
      have hd := ((contDiff_succ_iff_deriv.mp hx_c2).2.2.differentiable one_ne_zero t).hasDerivAt
      refine hd.congr_deriv ?_
      have h0 := hx_ode t; dsimp [c, g] at h0; linarith
    let w₁ : ℝ → ℝ := fun t ↦ Real.exp (-r₁ * t) * (deriv x t - r₂ * x t)
    let w₂ : ℝ → ℝ := fun t ↦ Real.exp (-r₂ * t) * (deriv x t - r₁ * x t)
    have hw₁_const : ∀ t, w₁ t = w₁ 0 := fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ by
      have h1 : HasDerivAt (fun τ ↦ Real.exp (-r₁ * τ)) (-r₁ * Real.exp (-r₁ * s)) s :=
        (((hasDerivAt_id' s).const_mul (-r₁)).exp).congr_deriv (by ring)
      have h2 := (hx_d2 s).sub ((hx_d1 s).const_mul r₂)
      have hd0 : (-r₁ * Real.exp (-r₁ * s)) * (deriv x s - r₂ * x s) +
          Real.exp (-r₁ * s) * (-deriv x s + x s - r₂ * deriv x s) = 0 := by
        linear_combination Real.exp (-r₁ * s) * (-deriv x s * hr_sum + x s * hr_prod)
      exact (hd0 ▸ h1.mul h2).differentiableAt) (fun s ↦ by
      have h1 : HasDerivAt (fun τ ↦ Real.exp (-r₁ * τ)) (-r₁ * Real.exp (-r₁ * s)) s :=
        (((hasDerivAt_id' s).const_mul (-r₁)).exp).congr_deriv (by ring)
      have h2 := (hx_d2 s).sub ((hx_d1 s).const_mul r₂)
      have hd0 : (-r₁ * Real.exp (-r₁ * s)) * (deriv x s - r₂ * x s) +
          Real.exp (-r₁ * s) * (-deriv x s + x s - r₂ * deriv x s) = 0 := by
        linear_combination Real.exp (-r₁ * s) * (-deriv x s * hr_sum + x s * hr_prod)
      exact (hd0 ▸ h1.mul h2).deriv) t 0
    have hw₂_const : ∀ t, w₂ t = w₂ 0 := fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ by
      have h1 : HasDerivAt (fun τ ↦ Real.exp (-r₂ * τ)) (-r₂ * Real.exp (-r₂ * s)) s :=
        (((hasDerivAt_id' s).const_mul (-r₂)).exp).congr_deriv (by ring)
      have h2 := (hx_d2 s).sub ((hx_d1 s).const_mul r₁)
      have hd0 : (-r₂ * Real.exp (-r₂ * s)) * (deriv x s - r₁ * x s) +
          Real.exp (-r₂ * s) * (-deriv x s + x s - r₁ * deriv x s) = 0 := by
        linear_combination Real.exp (-r₂ * s) * (-deriv x s * hr_sum + x s * hr_prod)
      exact (hd0 ▸ h1.mul h2).differentiableAt) (fun s ↦ by
      have h1 : HasDerivAt (fun τ ↦ Real.exp (-r₂ * τ)) (-r₂ * Real.exp (-r₂ * s)) s :=
        (((hasDerivAt_id' s).const_mul (-r₂)).exp).congr_deriv (by ring)
      have h2 := (hx_d2 s).sub ((hx_d1 s).const_mul r₁)
      have hd0 : (-r₂ * Real.exp (-r₂ * s)) * (deriv x s - r₁ * x s) +
          Real.exp (-r₂ * s) * (-deriv x s + x s - r₁ * deriv x s) = 0 := by
        linear_combination Real.exp (-r₂ * s) * (-deriv x s * hr_sum + x s * hr_prod)
      exact (hd0 ▸ h1.mul h2).deriv) t 0
    have hsol : ∀ t, (r₁ - r₂) * x t = w₁ 0 * Real.exp (r₁ * t) - w₂ 0 * Real.exp (r₂ * t) :=
      fun t ↦ by
        have e1 : deriv x t - r₂ * x t = w₁ 0 * Real.exp (r₁ * t) := by
          have h := hw₁_const t
          dsimp [w₁] at h
          have hmul := congrArg (fun z ↦ Real.exp (r₁ * t) * z) h
          have hleft : Real.exp (r₁ * t) * (Real.exp (-r₁ * t) * (deriv x t - r₂ * x t)) =
              deriv x t - r₂ * x t := by
            rw [← mul_assoc, ← Real.exp_add, show r₁ * t + -r₁ * t = 0 by ring, Real.exp_zero,
              one_mul]
          rw [hleft, mul_comm (Real.exp (r₁ * t)) (w₁ 0)] at hmul
          exact hmul
        have e2 : deriv x t - r₁ * x t = w₂ 0 * Real.exp (r₂ * t) := by
          have h := hw₂_const t
          dsimp [w₂] at h
          have hmul := congrArg (fun z ↦ Real.exp (r₂ * t) * z) h
          have hleft : Real.exp (r₂ * t) * (Real.exp (-r₂ * t) * (deriv x t - r₁ * x t)) =
              deriv x t - r₁ * x t := by
            rw [← mul_assoc, ← Real.exp_add, show r₂ * t + -r₂ * t = 0 by ring, Real.exp_zero,
              one_mul]
          rw [hleft, mul_comm (Real.exp (r₂ * t)) (w₂ 0)] at hmul
          exact hmul
        linarith
    have hw₁_zero : w₁ 0 = 0 := by
      by_contra hne
      have hdiv : Tendsto (fun t : ℝ ↦ Real.exp (-r₁ * t) * ((r₁ - r₂) * x t)) atTop (𝓝 0) := by
        have hlim0 : Tendsto (fun t : ℝ ↦ |r₁ - r₂| * Real.exp (-r₁ * t)) atTop (𝓝 0) := by
          have he := Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr₁_pos))
          simpa using he.const_mul |r₁ - r₂|
        refine squeeze_zero_norm (fun t ↦ ?_) hlim0
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hxt : |x t| ≤ 1 := abs_le.mpr ⟨(hx_Ioo t).1.le, (hx_Ioo t).2.le⟩
        have hm1 : |r₁ - r₂| * |x t| ≤ |r₁ - r₂| := mul_le_of_le_one_right (abs_nonneg _) hxt
        calc Real.exp (-r₁ * t) * (|r₁ - r₂| * |x t|)
            ≤ Real.exp (-r₁ * t) * |r₁ - r₂| :=
              mul_le_mul_of_nonneg_left hm1 (Real.exp_pos _).le
          _ = |r₁ - r₂| * Real.exp (-r₁ * t) := mul_comm _ _
      have hlim2 : Tendsto (fun t : ℝ ↦ Real.exp (-r₁ * t) * ((r₁ - r₂) * x t)) atTop
          (𝓝 (w₁ 0)) := by
        have heq : (fun t : ℝ ↦ Real.exp (-r₁ * t) * ((r₁ - r₂) * x t)) =
            fun t ↦ w₁ 0 - w₂ 0 * Real.exp ((r₂ - r₁) * t) := by
          funext t; rw [hsol t, mul_sub]
          have h1 : Real.exp (-r₁ * t) * (w₁ 0 * Real.exp (r₁ * t)) = w₁ 0 := by
            rw [mul_left_comm, ← Real.exp_add, show -r₁ * t + r₁ * t = 0 by ring, Real.exp_zero,
              mul_one]
          have h2 : Real.exp (-r₁ * t) * (w₂ 0 * Real.exp (r₂ * t)) =
              w₂ 0 * Real.exp ((r₂ - r₁) * t) := by
            rw [mul_left_comm, ← Real.exp_add, show -r₁ * t + r₂ * t = (r₂ - r₁) * t by ring]
          rw [h1, h2]
        rw [heq]
        have hexp : Tendsto (fun t : ℝ ↦ Real.exp ((r₂ - r₁) * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
        simpa using (tendsto_const_nhds (x := w₁ 0)).sub (hexp.const_mul (w₂ 0))
      exact hne (tendsto_nhds_unique hlim2 hdiv)
    have hw₂_zero : w₂ 0 = 0 := by
      by_contra hne
      have hdiv : Tendsto (fun t : ℝ ↦ Real.exp (-r₂ * t) * ((r₁ - r₂) * x t)) atBot (𝓝 0) := by
        have hlim0 : Tendsto (fun t : ℝ ↦ |r₁ - r₂| * Real.exp (-r₂ * t)) atBot (𝓝 0) := by
          have he := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (neg_pos.mpr hr₂_neg))
          simpa using he.const_mul |r₁ - r₂|
        refine squeeze_zero_norm (fun t ↦ ?_) hlim0
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hxt : |x t| ≤ 1 := abs_le.mpr ⟨(hx_Ioo t).1.le, (hx_Ioo t).2.le⟩
        have hm1 : |r₁ - r₂| * |x t| ≤ |r₁ - r₂| := mul_le_of_le_one_right (abs_nonneg _) hxt
        calc Real.exp (-r₂ * t) * (|r₁ - r₂| * |x t|)
            ≤ Real.exp (-r₂ * t) * |r₁ - r₂| :=
              mul_le_mul_of_nonneg_left hm1 (Real.exp_pos _).le
          _ = |r₁ - r₂| * Real.exp (-r₂ * t) := mul_comm _ _
      have hlim2 : Tendsto (fun t : ℝ ↦ Real.exp (-r₂ * t) * ((r₁ - r₂) * x t)) atBot
          (𝓝 (-w₂ 0)) := by
        have heq : (fun t : ℝ ↦ Real.exp (-r₂ * t) * ((r₁ - r₂) * x t)) =
            fun t ↦ w₁ 0 * Real.exp ((r₁ - r₂) * t) - w₂ 0 := by
          funext t; rw [hsol t, hw₁_zero, zero_mul, zero_sub, mul_neg]
          have h2 : Real.exp (-r₂ * t) * (w₂ 0 * Real.exp (r₂ * t)) = w₂ 0 := by
            rw [mul_left_comm, ← Real.exp_add, show -r₂ * t + r₂ * t = 0 by ring, Real.exp_zero,
              mul_one]
          rw [h2, zero_mul, zero_sub]
        rw [heq]
        have hexp : Tendsto (fun t : ℝ ↦ Real.exp ((r₁ - r₂) * t)) atBot (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by linarith))
        simpa using (hexp.const_mul (w₁ 0)).sub (tendsto_const_nhds (x := w₂ 0))
      exact hne (by linarith [tendsto_nhds_unique hlim2 hdiv])
    intro t
    have h0 := hsol t
    rw [hw₁_zero, hw₂_zero, zero_mul, zero_mul, sub_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left hr_diff
  · intro hstab
    obtain ⟨δ, hδ, _, hbd⟩ := hstab.2 1 zero_lt_one
    let r₁ : ℝ := (-1 + Real.sqrt 5) / 2
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hr₁_pos : 0 < r₁ := by
      have h1 : 1 < Real.sqrt 5 := by
        simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 5)
      dsimp [r₁]; linarith
    have hr₁_sq : r₁ ^ 2 + r₁ - 1 = 0 := by dsimp [r₁]; linear_combination hsq5 / 4
    let a₀ : ℝ := δ / (2 * (1 + r₁))
    have ha₀_pos : 0 < a₀ := div_pos hδ (by positivity)
    let z : ℝ → ℝ × ℝ := fun t ↦ (a₀ * Real.exp (r₁ * t), a₀ * r₁ * Real.exp (r₁ * t))
    have hz_sol : ODE.IsNonautForwardODESolIci
        (fun t (w : ℝ × ℝ) ↦ (w.2, -c * w.2 - g t w.1)) 0 z := by
      intro t _
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (r₁ * s)) (r₁ * Real.exp (r₁ * t)) t :=
        (((hasDerivAt_id' t).const_mul r₁).exp).congr_deriv (by ring)
      have h1 : HasDerivAt (fun s : ℝ ↦ a₀ * Real.exp (r₁ * s))
          (a₀ * r₁ * Real.exp (r₁ * t)) t := by
        simpa only [z] using (hexp.const_mul a₀).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ ↦ a₀ * r₁ * Real.exp (r₁ * s))
          (-c * (a₀ * r₁ * Real.exp (r₁ * t)) - g t (a₀ * Real.exp (r₁ * t))) t := by
        refine (hexp.const_mul (a₀ * r₁)).congr_deriv ?_
        simp only [c, g]; linear_combination a₀ * Real.exp (r₁ * t) * hr₁_sq
      exact h1.hasDerivWithinAt.prodMk h2.hasDerivWithinAt
    have hz0 : ‖z 0 - (0, 0)‖ < δ := by
      have hnorm : ‖z 0 - (0, 0)‖ = max a₀ (a₀ * r₁) := by
        simp [z, Prod.norm_def, Real.norm_of_nonneg ha₀_pos.le,
          Real.norm_of_nonneg (mul_pos ha₀_pos hr₁_pos).le]
      rw [hnorm]
      have h1 : a₀ ≤ a₀ * (1 + r₁) := by nlinarith
      have h2 : a₀ * r₁ ≤ a₀ * (1 + r₁) := by nlinarith
      have h3 : a₀ * (1 + r₁) = δ / 2 := by
        dsimp [a₀]; field_simp [(by positivity : (1 + r₁) ≠ 0)]
      linarith [max_le h1 h2]
    have ht_tend : Tendsto (fun t : ℝ ↦ a₀ * Real.exp (r₁ * t)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr₁_pos)).const_mul_atTop ha₀_pos
    obtain ⟨T, hT⟩ := eventually_atTop.mp (tendsto_atTop.mp ht_tend 2)
    have hmem := hbd z hz_sol hz0 (max T 0) (le_max_right _ _)
    have hnormT : a₀ * Real.exp (r₁ * max T 0) ≤ ‖z (max T 0) - (0, 0)‖ := by
      have h1 : a₀ * Real.exp (r₁ * max T 0) = |(z (max T 0) - (0, 0)).1| := by
        simp [z, abs_of_pos (mul_pos ha₀_pos (Real.exp_pos _))]
      rw [h1]; exact le_max_left _ _
    linarith [hT (max T 0) (le_max_left _ _)]

/-- **Counterexample to the sign and constant claims in Proposition 3's proof**: for every `a`
with `2 < a ^ 2`, `π ∈ [phiMaxTwo a, phiMinTwo a]` and
`cos π + (a ^ 2 / 2) cos(2 π) = a ^ 2 / 2 - 1 > 0` (disproving line 297's claim `≤ 0`), and at
`a = 3, μ = 1` it exceeds both `2 / π` and `ODE.dampedTorresBound ⊤ 1 = 1 / 2`. -/
theorem proposition_three_proof_sign_counterexample :
    (∀ a : ℝ, 2 < a ^ 2 →
      Real.pi ∈ Icc (phiMaxTwo a) (phiMinTwo a) ∧
      0 < Real.cos Real.pi + (a ^ 2 / 2) * Real.cos (2 * Real.pi)) ∧
    ((2 / Real.pi : ℝ) < Real.cos Real.pi + ((3 : ℝ) ^ 2 / 2) * Real.cos (2 * Real.pi) ∧
      ODE.dampedTorresBound ⊤ 1 <
        Real.cos Real.pi + ((3 : ℝ) ^ 2 / 2) * Real.cos (2 * Real.pi)) := by
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · have hmax := phiMaxTwo_mem_Ioo ha
    have hmin := phiMinTwo_mem_Ioo ha
    refine ⟨⟨hmax.2.le, hmin.1.le⟩, ?_⟩
    rw [Real.cos_pi, Real.cos_two_pi]
    linarith
  · rw [Real.cos_pi, Real.cos_two_pi, ODE.dampedTorresBound_top]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h2pi : (2 / Real.pi : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h1 : (2 / Real.pi : ℝ) < -1 + (3 : ℝ) ^ 2 / 2 * 1 := by linarith
    have h2 : (1 + (1 : ℝ) ^ 2) / 4 < -1 + (3 : ℝ) ^ 2 / 2 * 1 := by norm_num
    exact ⟨h1, h2⟩

end ErrataCounterexamples

end Papers.arxiv_2205_12057
