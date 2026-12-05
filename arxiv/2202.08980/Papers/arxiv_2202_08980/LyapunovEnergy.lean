module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Szilárd Csaba, "On the strong
   convergence of the trajectories of a Tikhonov regularized second order dynamical system with
   asymptotically vanishing damping", arXiv:2202.08980 (v1), https://arxiv.org/abs/2202.08980, DOI:
   https://doi.org/10.1016/j.jde.2023.03.014. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2202_08980.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section 2 Lyapunov Functional and Differential Inequalities

This module formalizes the parameterized Lyapunov functional $\mathcal{E}(t)$ (`\eqref{Lyapunov}`)
and its exact time-derivative identity (`\eqref{engyderiv2}`), strong-convexity differential
inequality (`\eqref{engyderiv3}`), quadratic upper bound (`\eqref{forgronwal1}`), Gronwall-type
combined differential inequality (`\eqref{engyderivforgronwall}`), and lower-bound coercivity
estimates used across Theorems 1, 4, and 7 and Remarks 3 and 5 of `arXiv:2202.08980v1`.

## Main declarations

* `Papers.arxiv_2202_08980.lyapunovEnergy`: the Section 2 Lyapunov functional $\mathcal{E}(t)$
  (`\eqref{Lyapunov}`).
* `Papers.arxiv_2202_08980.hasDerivAt_lyapunovEnergy`: exact interior derivative identity
  `\eqref{engyderiv2}` along any classical solution on `(t₀, ∞)`.
* `Papers.arxiv_2202_08980.lyapunovEnergy_deriv_le`: differential inequality `\eqref{engyderiv3}`
  obtained via strong convexity of $g_t$.
* `Papers.arxiv_2202_08980.lyapunovEnergy_le` and
  `Papers.arxiv_2202_08980.lyapunovEnergy_deriv_add_div_rpow_le`: upper bound
  `\eqref{forgronwal1}` and combined Gronwall inequality `\eqref{engyderivforgronwall}`.
* `Papers.arxiv_2202_08980.sub_le_of_lyapunovEnergy` and
  `Papers.arxiv_2202_08980.norm_deriv_sq_le_of_lyapunovEnergy`: coercivity bounds extracting
  $g(x(t)) - g(x^*)$ and $\|\dot{x}(t)\|^2$ bounds from $\mathcal{E}(t)$.

## Source correspondence

* Equations `\eqref{Lyapunov}`–`\eqref{engyderivforgronwall}` (`arXiv:2202.08980v1`, Section 2,
  `strconv1.tex` L253–319): `lyapunovEnergy`, `hasDerivAt_lyapunovEnergy`,
  `lyapunovEnergy_deriv_le`, `lyapunovEnergy_le`, `lyapunovEnergy_deriv_add_div_rpow_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_08980

open Filter InnerProductSpace Set
open scoped Gradient Topology

section LyapunovEnergyDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Section 2 Lyapunov energy functional `\eqref{Lyapunov}`:
$$\mathcal{E}(t) = t^{2q}(g(x(t)) - g(x^*)) + \frac{a}{2 t^{p-2q}}\|x(t)\|^2
  + \frac{1}{2}\|b(x(t) - x^*) + t^q \dot{x}(t)\|^2
  + \frac{b(\alpha - b - q t^{q-1})}{2}\|x(t) - x^*\|^2.$$ -/
noncomputable def lyapunovEnergy (g : H → ℝ) (α q a p b : ℝ) (x_star : H)
    (x : ℝ → H) (t : ℝ) : ℝ :=
  t ^ (2 * q) * (g (x t) - g x_star) +
    a / (2 * t ^ (p - 2 * q)) * ‖x t‖ ^ 2 +
    (1 / 2) * ‖b • (x t - x_star) + t ^ q • deriv x t‖ ^ 2 +
    b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - x_star‖ ^ 2

theorem lyapunovEnergy_def (g : H → ℝ) (α q a p b : ℝ) (x_star : H) (x : ℝ → H) :
    lyapunovEnergy g α q a p b x_star x = fun t ↦
      t ^ (2 * q) * (g (x t) - g x_star) +
        a / (2 * t ^ (p - 2 * q)) * ‖x t‖ ^ 2 +
        (1 / 2) * ‖b • (x t - x_star) + t ^ q • deriv x t‖ ^ 2 +
        b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - x_star‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem lyapunovEnergy_apply (g : H → ℝ) (α q a p b : ℝ) (x_star : H) (x : ℝ → H) (t : ℝ) :
    lyapunovEnergy g α q a p b x_star x t =
      t ^ (2 * q) * (g (x t) - g x_star) +
        a / (2 * t ^ (p - 2 * q)) * ‖x t‖ ^ 2 +
        (1 / 2) * ‖b • (x t - x_star) + t ^ q • deriv x t‖ ^ 2 +
        b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - x_star‖ ^ 2 := by
  rfl

/-- **Quadratic upper bound on `lyapunovEnergy`** (`\eqref{forgronwal1}`) for `0 ≤ t`:
$$\mathcal{E}(t) \le t^{2q}(g(x(t)) - g(x^*)) + \frac{a}{2 t^{p-2q}}\|x(t)\|^2
  + t^{2q}\|\dot{x}(t)\|^2 + \frac{b(\alpha + b - q t^{q-1})}{2}\|x(t) - x^*\|^2.$$ -/
theorem lyapunovEnergy_le (g : H → ℝ) (α q a p b : ℝ) (x_star : H) (x : ℝ → H)
    {t : ℝ} (ht : 0 ≤ t) :
    lyapunovEnergy g α q a p b x_star x t ≤
      t ^ (2 * q) * (g (x t) - g x_star) +
        a / (2 * t ^ (p - 2 * q)) * ‖x t‖ ^ 2 +
        t ^ (2 * q) * ‖deriv x t‖ ^ 2 +
        b * (α + b - q * t ^ (q - 1)) / 2 * ‖x t - x_star‖ ^ 2 := by
  set u := b • (x t - x_star)
  set v := t ^ q • deriv x t
  have hquad :
      (1 / 2 : ℝ) * ‖u + v‖ ^ 2 ≤ b ^ 2 * ‖x t - x_star‖ ^ 2 + (t ^ q) ^ 2 * ‖deriv x t‖ ^ 2 := by
    have hp1 := norm_add_sq_real u v
    have hp2 := norm_sub_sq_real u v
    have hnn : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
    have hu_n : ‖u‖ ^ 2 = b ^ 2 * ‖x t - x_star‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hv_n : ‖v‖ ^ 2 = (t ^ q) ^ 2 * ‖deriv x t‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linarith
  have h2q : (t ^ q) ^ 2 = t ^ (2 * q) := by
    rw [← Real.rpow_natCast (t ^ q) 2, ← Real.rpow_mul ht, Nat.cast_ofNat, mul_comm]
  rw [h2q] at hquad
  simp only [lyapunovEnergy_apply]
  linarith

/-- Objective-gap bound: when `0 ≤ a`, `0 ≤ b`, `0 < t`, and `0 ≤ α - b - q * t ^ (q - 1)`,
`lyapunovEnergy` dominates `t ^ (2 * q) * (g (x t) - g x_star)`. -/
theorem sub_le_of_lyapunovEnergy {g : H → ℝ} {α q a p b t : ℝ} (x_star : H) (x : ℝ → H)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) (hcoef : 0 ≤ α - b - q * t ^ (q - 1)) :
    t ^ (2 * q) * (g (x t) - g x_star) ≤ lyapunovEnergy g α q a p b x_star x t := by
  have h2 : 0 ≤ a / (2 * t ^ (p - 2 * q)) * ‖x t‖ ^ 2 :=
    mul_nonneg (div_nonneg ha (mul_nonneg zero_le_two (Real.rpow_pos_of_pos ht _).le))
      (sq_nonneg _)
  have h3 : 0 ≤ (1 / 2 : ℝ) * ‖b • (x t - x_star) + t ^ q • deriv x t‖ ^ 2 := by positivity
  have h4 : 0 ≤ b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - x_star‖ ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg hb hcoef) zero_le_two) (sq_nonneg _)
  simp only [lyapunovEnergy_apply]
  linarith

/-- Nonnegativity of `lyapunovEnergy` when `x_star ∈ argminSet g`, `0 ≤ a`, `0 ≤ b`, `0 < t`, and
`0 ≤ α - b - q * t ^ (q - 1)`. -/
theorem lyapunovEnergy_nonneg {g : H → ℝ} {α q a p b t : ℝ} {x_star : H} {x : ℝ → H}
    (hx_star : x_star ∈ argminSet g) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t)
    (hcoef : 0 ≤ α - b - q * t ^ (q - 1)) :
    0 ≤ lyapunovEnergy g α q a p b x_star x t := by
  have hg_nn : 0 ≤ g (x t) - g x_star := sub_nonneg.mpr (mem_argminSet_iff.mp hx_star (x t))
  have h1 : 0 ≤ t ^ (2 * q) * (g (x t) - g x_star) :=
    mul_nonneg (Real.rpow_pos_of_pos ht (2 * q)).le hg_nn
  exact h1.trans (sub_le_of_lyapunovEnergy x_star x ha hb ht hcoef)

/-- Velocity coercivity bound: when `x_star ∈ argminSet g`, `0 ≤ a`, `0 < b`, `0 < δ`, `0 < t`,
and `δ ≤ α - b - q * t ^ (q - 1)`, we have
`t ^ (2 * q) * ‖deriv x t‖ ^ 2 ≤ (4 + 4 * b / δ) * lyapunovEnergy g α q a p b x_star x t`. -/
theorem norm_deriv_sq_le_of_lyapunovEnergy {g : H → ℝ} {α q a p b δ t : ℝ} {x_star : H}
    {x : ℝ → H} (hx_star : x_star ∈ argminSet g) (ha : 0 ≤ a) (hb : 0 < b) (hδ : 0 < δ)
    (ht : 0 < t) (hcoef : δ ≤ α - b - q * t ^ (q - 1)) :
    t ^ (2 * q) * ‖deriv x t‖ ^ 2 ≤
      (4 + 4 * b / δ) * lyapunovEnergy g α q a p b x_star x t := by
  have hg_nn : 0 ≤ t ^ (2 * q) * (g (x t) - g x_star) :=
    mul_nonneg (Real.rpow_pos_of_pos ht (2 * q)).le
      (sub_nonneg.mpr (mem_argminSet_iff.mp hx_star (x t)))
  have hreg_nn : 0 ≤ a / (2 * t ^ (p - 2 * q)) * ‖x t‖ ^ 2 :=
    mul_nonneg (div_nonneg ha (mul_nonneg zero_le_two (Real.rpow_pos_of_pos ht _).le))
      (sq_nonneg _)
  set u := b • (x t - x_star)
  set v := t ^ q • deriv x t
  have hv_norm : ‖v‖ ^ 2 = t ^ (2 * q) * ‖deriv x t‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht q), mul_pow, sq,
      ← Real.rpow_add ht, ← two_mul]
  have hu_norm : ‖u‖ ^ 2 = b ^ 2 * ‖x t - x_star‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb, mul_pow]
  have htri_sq : ‖v‖ ^ 2 ≤ 2 * ‖u + v‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    set w := u + v
    have hp1 := norm_add_sq_real w u
    have hp2 := norm_sub_sq_real w u
    have heq : w - u = v := add_sub_cancel_left u v
    have hnn : 0 ≤ ‖w + u‖ ^ 2 := sq_nonneg _
    rw [heq] at hp2
    linarith
  have hterm3 : (1 / 2 : ℝ) * ‖u + v‖ ^ 2 ≤ lyapunovEnergy g α q a p b x_star x t := by
    have h4 : 0 ≤ b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - x_star‖ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg hb.le (hδ.le.trans hcoef)) zero_le_two) (sq_nonneg _)
    simp only [lyapunovEnergy_apply]
    linarith
  have hterm4 : b * δ / 2 * ‖x t - x_star‖ ^ 2 ≤ lyapunovEnergy g α q a p b x_star x t := by
    have h3 : 0 ≤ (1 / 2 : ℝ) * ‖u + v‖ ^ 2 := by positivity
    have hmono : b * δ / 2 * ‖x t - x_star‖ ^ 2 ≤
        b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - x_star‖ ^ 2 := by
      gcongr
    simp only [lyapunovEnergy_apply]
    linarith
  have hmul3 := mul_le_mul_of_nonneg_left hterm3 (show (0 : ℝ) ≤ 4 by norm_num)
  have hmul4 := mul_le_mul_of_nonneg_left hterm4 (show (0 : ℝ) ≤ 4 * b / δ by positivity)
  have hcancel :
      (4 * b / δ) * (b * δ / 2 * ‖x t - x_star‖ ^ 2) = 2 * (b ^ 2 * ‖x t - x_star‖ ^ 2) := by
    field_simp
    ring
  rw [← hv_norm]
  linarith [htri_sq, hu_norm, hmul3, hmul4, hcancel]

end LyapunovEnergyDef

section LyapunovEnergyCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `lyapunovEnergy` is continuous on `(t₀, ∞)` along any classical solution when `t₀ > 0` and `g`
is continuous. -/
theorem continuousOn_lyapunovEnergy_Ioi {g : H → ℝ} {α q a p t₀ : ℝ} {u₀ v₀ : H}
    {x : ℝ → H} (b : ℝ) (x_star : H) (hg_cont : Continuous g) (ht₀ : 0 < t₀)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    ContinuousOn (lyapunovEnergy g α q a p b x_star x) (Set.Ioi t₀) := by
  have hx_cont : ContinuousOn x (Set.Ioi t₀) := hx.continuousOn.mono Ioi_subset_Ici_self
  have hv_cont : ContinuousOn (deriv x) (Set.Ioi t₀) := hx.continuous_deriv_on_Ioi
  have hpos : ∀ t ∈ Set.Ioi t₀, (t : ℝ) ≠ 0 := fun t ht ↦ (ht₀.trans ht).ne'
  have hrpow (r : ℝ) : ContinuousOn (fun t : ℝ ↦ t ^ r) (Set.Ioi t₀) :=
    continuousOn_id.rpow_const fun t ht ↦ Or.inl (hpos t ht)
  have hc1 : ContinuousOn (fun t ↦ t ^ (2 * q) * (g (x t) - g x_star)) (Set.Ioi t₀) :=
    (hrpow (2 * q)).mul ((hg_cont.comp_continuousOn hx_cont).sub continuousOn_const)
  have hc2 : ContinuousOn (fun t ↦ a / (2 * t ^ (p - 2 * q)) * ‖x t‖ ^ 2) (Set.Ioi t₀) := by
    refine (continuousOn_const.div (continuousOn_const.mul (hrpow (p - 2 * q))) ?_).mul
      (hx_cont.norm.pow 2)
    intro t ht
    exact mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (ht₀.trans ht) (p - 2 * q)).ne'
  have hc3 : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * ‖b • (x t - x_star) + t ^ q • deriv x t‖ ^ 2)
      (Set.Ioi t₀) :=
    continuousOn_const.mul
      (((continuousOn_const.smul (hx_cont.sub continuousOn_const)).add
        ((hrpow q).smul hv_cont)).norm.pow 2)
  have hc4 : ContinuousOn (fun t ↦ b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - x_star‖ ^ 2)
      (Set.Ioi t₀) :=
    (((continuousOn_const.mul
      (continuousOn_const.sub (continuousOn_const.mul (hrpow (q - 1))))).div_const 2).mul
      ((hx_cont.sub continuousOn_const).norm.pow 2))
  exact (((hc1.add hc2).add hc3).add hc4).congr fun _ _ ↦ by simp [lyapunovEnergy_apply]

private lemma hasDerivAt_reg_coeff (a p q : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ a / (2 * s ^ (p - 2 * q)))
      (a * (2 * q - p) * t ^ (2 * q - p - 1) / 2) t := by
  have hev : (fun s : ℝ ↦ a / (2 * s ^ (p - 2 * q))) =ᶠ[𝓝 t]
      fun s : ℝ ↦ (a / 2) * s ^ (2 * q - p) := by
    refine eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ ?_
    have hneg : 2 * q - p = -(p - 2 * q) := by ring
    rw [hneg, Real.rpow_neg hs.le]
    ring
  have hd := ((Real.hasDerivAt_rpow_const (p := 2 * q - p) (Or.inl ht.ne')).const_mul
    (a / 2)).congr_of_eventuallyEq hev
  exact hd.congr_deriv (by ring)

/-- **Exact interior derivative of `lyapunovEnergy`** (`\eqref{engyderiv2}`): along any classical
solution `x` on `(t₀, ∞)` (`t₀ > 0`), at every `t > t₀`,
$$\dot{\mathcal{E}}(t) = 2q t^{2q-1}(g(x(t)) - g(x^*))
  + (b + q t^{q-1} - \alpha) t^q \|\dot{x}(t)\|^2 + \frac{a(2q - p) t^{2q-p-1}}{2}\|x(t)\|^2
  - b t^q \langle \nabla g(x(t)) + \frac{a}{t^p} x(t), x(t) - x^* \rangle
  + \frac{b q (1 - q) t^{q-2}}{2}\|x(t) - x^*\|^2.$$ -/
theorem hasDerivAt_lyapunovEnergy {g : H → ℝ} {α q a p t₀ t : ℝ} {u₀ v₀ : H}
    {x : ℝ → H} (b : ℝ) (x_star : H) (hd : Differentiable ℝ g) (ht₀ : 0 < t₀)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) (ht : t₀ < t) :
    HasDerivAt (lyapunovEnergy g α q a p b x_star x)
      (2 * q * t ^ (2 * q - 1) * (g (x t) - g x_star) +
        (b + q * t ^ (q - 1) - α) * t ^ q * ‖deriv x t‖ ^ 2 +
        a * (2 * q - p) * t ^ (2 * q - p - 1) / 2 * ‖x t‖ ^ 2 -
        b * t ^ q * ⟪gradient g (x t) + (a / t ^ p) • x t, x t - x_star⟫_ℝ +
        b * q * (1 - q) * t ^ (q - 2) / 2 * ‖x t - x_star‖ ^ 2) t := by
  have ht_pos : 0 < t := ht₀.trans ht
  have hx' : HasDerivAt x (deriv x t) t := hx.hasDerivAt_of_gt ht
  have hv' : HasDerivAt (deriv x) (deriv (deriv x) t) t := hx.hasDerivAt_deriv_of_gt ht
  have hg_comp : HasDerivAt (fun s ↦ g (x s) - g x_star) ⟪gradient g (x t), deriv x t⟫_ℝ t := by
    simpa only [Function.comp_def, inner_gradient_left] using
      ((hd (x t)).hasFDerivAt.comp_hasDerivAt t hx').sub_const (g x_star)
  have hd1 : HasDerivAt (fun s ↦ s ^ (2 * q) * (g (x s) - g x_star))
      ((2 * q * t ^ (2 * q - 1)) * (g (x t) - g x_star) +
        t ^ (2 * q) * ⟪gradient g (x t), deriv x t⟫_ℝ) t :=
    (Real.hasDerivAt_rpow_const (p := 2 * q) (Or.inl ht_pos.ne')).mul hg_comp
  have hd2 : HasDerivAt (fun s ↦ a / (2 * s ^ (p - 2 * q)) * ‖x s‖ ^ 2)
      (a * (2 * q - p) * t ^ (2 * q - p - 1) / 2 * ‖x t‖ ^ 2 +
        a / (2 * t ^ (p - 2 * q)) * (2 * ⟪x t, deriv x t⟫_ℝ)) t :=
    (hasDerivAt_reg_coeff a p q ht_pos).mul hx'.norm_sq
  have hu : HasDerivAt (fun s ↦ b • (x s - x_star) + s ^ q • deriv x s)
      (b • deriv x t + (t ^ q • deriv (deriv x) t + (q * t ^ (q - 1)) • deriv x t)) t :=
    ((hx'.sub_const x_star).const_smul b).add
      ((Real.hasDerivAt_rpow_const (p := q) (Or.inl ht_pos.ne')).smul hv')
  have hd3 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖b • (x s - x_star) + s ^ q • deriv x s‖ ^ 2)
      ((1 / 2 : ℝ) * (2 * ⟪b • (x t - x_star) + t ^ q • deriv x t,
        b • deriv x t + (t ^ q • deriv (deriv x) t + (q * t ^ (q - 1)) • deriv x t)⟫_ℝ)) t :=
    hu.norm_sq.const_mul (1 / 2 : ℝ)
  have hcoeff4 : HasDerivAt (fun s ↦ b * (α - b - q * s ^ (q - 1)) / 2)
      (b * q * (1 - q) * t ^ (q - 2) / 2) t := by
    have hr := Real.hasDerivAt_rpow_const (x := t) (p := q - 1) (Or.inl ht_pos.ne')
    have hc := (((hasDerivAt_const t (α - b)).sub (hr.const_mul q)).const_mul b).div_const 2
    refine hc.congr_deriv ?_
    have hexp : q - 1 - 1 = q - 2 := by ring
    rw [hexp]
    ring
  have hd4 : HasDerivAt (fun s ↦ b * (α - b - q * s ^ (q - 1)) / 2 * ‖x s - x_star‖ ^ 2)
      (b * q * (1 - q) * t ^ (q - 2) / 2 * ‖x t - x_star‖ ^ 2 +
        b * (α - b - q * t ^ (q - 1)) / 2 * (2 * ⟪x t - x_star, deriv x t⟫_ℝ)) t :=
    hcoeff4.mul (hx'.sub_const x_star).norm_sq
  have hsum : HasDerivAt (lyapunovEnergy g α q a p b x_star x)
      (((2 * q * t ^ (2 * q - 1)) * (g (x t) - g x_star) +
        t ^ (2 * q) * ⟪gradient g (x t), deriv x t⟫_ℝ) +
        (a * (2 * q - p) * t ^ (2 * q - p - 1) / 2 * ‖x t‖ ^ 2 +
          a / (2 * t ^ (p - 2 * q)) * (2 * ⟪x t, deriv x t⟫_ℝ)) +
        (1 / 2 : ℝ) * (2 * ⟪b • (x t - x_star) + t ^ q • deriv x t,
          b • deriv x t + (t ^ q • deriv (deriv x) t + (q * t ^ (q - 1)) • deriv x t)⟫_ℝ) +
        (b * q * (1 - q) * t ^ (q - 2) / 2 * ‖x t - x_star‖ ^ 2 +
          b * (α - b - q * t ^ (q - 1)) / 2 * (2 * ⟪x t - x_star, deriv x t⟫_ℝ))) t :=
    (((hd1.add hd2).add hd3).add hd4).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [lyapunovEnergy_apply])
  refine hsum.congr_deriv ?_
  have htq_pos : 0 < t ^ q := Real.rpow_pos_of_pos ht_pos q
  have htp2q : a / (2 * t ^ (p - 2 * q)) * (2 * ⟪x t, deriv x t⟫_ℝ) =
      a * t ^ (2 * q - p) * ⟪x t, deriv x t⟫_ℝ := by
    have hneg : 2 * q - p = -(p - 2 * q) := by ring
    rw [hneg, Real.rpow_neg ht_pos.le]
    have hne : t ^ (p - 2 * q) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    field_simp
  have hu'_eq :
      b • deriv x t + (t ^ q • deriv (deriv x) t + (q * t ^ (q - 1)) • deriv x t) =
        (b + q * t ^ (q - 1) - α) • deriv x t - (t ^ q * (a / t ^ p)) • x t -
          t ^ q • gradient g (x t) := by
    rw [hx.deriv_deriv_eq_of_gt ht, neg_smul, smul_sub, smul_sub, smul_neg, smul_smul, smul_smul]
    have hα_cancel : t ^ q * (α / t ^ q) = α := mul_div_cancel₀ α htq_pos.ne'
    rw [hα_cancel]
    module
  rw [hu'_eq, htp2q]
  have h2q : t ^ q * t ^ q = t ^ (2 * q) := by
    rw [← Real.rpow_add ht_pos, ← two_mul]
  have h2qp : t ^ q * (t ^ q * (a / t ^ p)) = a * t ^ (2 * q - p) := by
    rw [← mul_assoc, h2q, mul_div_assoc', mul_comm (t ^ (2 * q)) a, mul_div_assoc,
      ← Real.rpow_sub ht_pos (2 * q) p]
  simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (deriv x t) (x t), real_inner_comm (deriv x t) (gradient g (x t)),
    real_inner_comm x_star (x t), real_inner_comm x_star (gradient g (x t)),
    real_inner_comm (x t) (gradient g (x t)), ← h2qp, ← h2q]
  ring

/-- **Lyapunov differential inequality** (`\eqref{engyderiv3}`): for convex $C^1$ `g`,
`0 ≤ b`, and `t > t₀ > 0`,
$$\dot{\mathcal{E}}(t) \le (2q t^{2q-1} - b t^q)(g(x(t)) - g(x^*))
  + (b + q t^{q-1} - \alpha) t^q \|\dot{x}(t)\|^2
  + \frac{a(2q - p) t^{2q-p-1} - a b t^{q-p}}{2}\|x(t)\|^2
  + \frac{b q (1 - q) t^{q-2} - a b t^{q-p}}{2}\|x(t) - x^*\|^2
  + \frac{a b t^{q-p}}{2}\|x^*\|^2.$$ -/
theorem lyapunovEnergy_deriv_le {g : H → ℝ} {α q a p b t₀ t : ℝ} {u₀ v₀ : H}
    {x : ℝ → H} (x_star : H) (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (ht₀ : 0 < t₀) (hb : 0 ≤ b)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) (ht : t₀ < t) :
    deriv (lyapunovEnergy g α q a p b x_star x) t ≤
      (2 * q * t ^ (2 * q - 1) - b * t ^ q) * (g (x t) - g x_star) +
        (b + q * t ^ (q - 1) - α) * t ^ q * ‖deriv x t‖ ^ 2 +
        (a * (2 * q - p) * t ^ (2 * q - p - 1) - a * b * t ^ (q - p)) / 2 * ‖x t‖ ^ 2 +
        (b * q * (1 - q) * t ^ (q - 2) - a * b * t ^ (q - p)) / 2 * ‖x t - x_star‖ ^ 2 +
        a * b * t ^ (q - p) / 2 * ‖x_star‖ ^ 2 := by
  have ht_pos : 0 < t := ht₀.trans ht
  have hd_eq := (hasDerivAt_lyapunovEnergy b x_star hg_diff ht₀ hx ht).deriv
  rw [hd_eq]
  have hsc := tikhonovObj_sub_ge_inner_add_norm_sq a p t hg_conv hg_diff (x t) x_star
  simp only [tikhonovObj_apply, ge_iff_le] at hsc
  have hinner_neg : ⟪gradient g (x t) + (a / t ^ p) • x t, x_star - x t⟫_ℝ =
      -⟪gradient g (x t) + (a / t ^ p) • x t, x t - x_star⟫_ℝ := by
    rw [← neg_sub (x t) x_star, inner_neg_right]
  rw [hinner_neg] at hsc
  have hbtq : 0 ≤ b * t ^ q := mul_nonneg hb (Real.rpow_pos_of_pos ht_pos q).le
  have hmul := mul_le_mul_of_nonneg_left hsc hbtq
  have hqp : t ^ q / (2 * t ^ p) = t ^ (q - p) / 2 := by
    rw [Real.rpow_sub ht_pos q p]
    ring
  have hinsert :
      -(b * t ^ q * ⟪gradient g (x t) + (a / t ^ p) • x t, x t - x_star⟫_ℝ) ≤
        -b * t ^ q * (g (x t) - g x_star) + a * b * t ^ (q - p) / 2 * ‖x_star‖ ^ 2 -
          a * b * t ^ (q - p) / 2 * ‖x t‖ ^ 2 -
          a * b * t ^ (q - p) / 2 * ‖x t - x_star‖ ^ 2 := by
    have hrewrite :
        b * t ^ q * (g x_star + a / (2 * t ^ p) * ‖x_star‖ ^ 2 -
          (g (x t) + a / (2 * t ^ p) * ‖x t‖ ^ 2)) -
          b * t ^ q * (a / (2 * t ^ p) * ‖x t - x_star‖ ^ 2) =
        -b * t ^ q * (g (x t) - g x_star) + a * (b * (t ^ q / (2 * t ^ p))) * ‖x_star‖ ^ 2 -
          a * (b * (t ^ q / (2 * t ^ p))) * ‖x t‖ ^ 2 -
          a * (b * (t ^ q / (2 * t ^ p))) * ‖x t - x_star‖ ^ 2 := by
      ring
    rw [hqp] at hrewrite
    linarith
  linarith

/-- **Combined Gronwall differential inequality** (`\eqref{engyderivforgronwall}`): for `K ≥ 0`,
`b ≥ 0`, and `t > t₀ > 0`, bounds `deriv E t + (K / t ^ r) * E t`. -/
theorem lyapunovEnergy_deriv_add_div_rpow_le {g : H → ℝ} {α q a p b K t₀ t : ℝ}
    {u₀ v₀ : H} {x : ℝ → H} (r : ℝ) (x_star : H)
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (ht₀ : 0 < t₀) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) (ht : t₀ < t) :
    deriv (lyapunovEnergy g α q a p b x_star x) t +
        (K / t ^ r) * lyapunovEnergy g α q a p b x_star x t ≤
      (2 * q * t ^ (2 * q - 1) - b * t ^ q + K * t ^ (2 * q - r)) * (g (x t) - g x_star) +
        (b + q * t ^ (q - 1) - α + K * t ^ (q - r)) * t ^ q * ‖deriv x t‖ ^ 2 +
        (a * (2 * q - p) * t ^ (2 * q - p - 1) - a * b * t ^ (q - p) +
          a * K * t ^ (2 * q - p - r)) / 2 * ‖x t‖ ^ 2 +
        (b * q * (1 - q) * t ^ (q - 2) - a * b * t ^ (q - p) +
          K * b * (α + b - q * t ^ (q - 1)) * t ^ (-r)) / 2 * ‖x t - x_star‖ ^ 2 +
        a * b * t ^ (q - p) / 2 * ‖x_star‖ ^ 2 := by
  have ht_pos : 0 < t := ht₀.trans ht
  have h1 := lyapunovEnergy_deriv_le (b := b) x_star hg_conv hg_diff ht₀ hb hx ht
  have h2 := mul_le_mul_of_nonneg_left
    (lyapunovEnergy_le g α q a p b x_star x ht_pos.le)
    (div_nonneg hK (Real.rpow_pos_of_pos ht_pos r).le)
  have he1 : (K / t ^ r) * t ^ (2 * q) = K * t ^ (2 * q - r) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub ht_pos (2 * q) r]
  have he2 : (K / t ^ r) * (a / (2 * t ^ (p - 2 * q))) = a * K * t ^ (2 * q - p - r) / 2 := by
    have hexp : 2 * q - p - r = -(p - 2 * q + r) := by ring
    rw [hexp, Real.rpow_neg ht_pos.le, Real.rpow_add ht_pos (p - 2 * q) r]
    have hne1 : t ^ (p - 2 * q) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    have hne2 : t ^ r ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    field_simp
  have he3 : K * t ^ (2 * q - r) = (K * t ^ (q - r)) * t ^ q := by
    rw [mul_assoc, ← Real.rpow_add ht_pos (q - r) q]
    ring_nf
  have he4 : (K / t ^ r) * (b * (α + b - q * t ^ (q - 1)) / 2) =
      K * b * (α + b - q * t ^ (q - 1)) * t ^ (-r) / 2 := by
    rw [Real.rpow_neg ht_pos.le]
    ring
  linear_combination h1 + h2 +
    (g (x t) - g x_star) * he1 +
    ‖x t‖ ^ 2 * he2 +
    ‖deriv x t‖ ^ 2 * (he1.trans he3) +
    ‖x t - x_star‖ ^ 2 * he4

end LyapunovEnergyCalculus

end Papers.arxiv_2202_08980
