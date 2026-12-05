module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lili Ju, Xiao Li, and Zhonghua Qiao, "Generalized SAV-Exponential Integrator Schemes for
Allen--Cahn Type Gradient Flows", arXiv:2203.04532, https://arxiv.org/abs/2203.04532
(journal version: SIAM Journal on Numerical Analysis (2022), DOI: 10.1137/21M1446496).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2203_04532.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Concrete Allen--Cahn Models: Double-Well and Flory--Huggins Potentials

This module provides the concrete Allen--Cahn potential and reaction pairs used in Section 4 of
`arXiv:2203.04532`:

1. `doubleWellPotential` and `doubleWellReaction`, together with
   continuity, $C^1$ regularity, derivative formula $F'(x) = -f(x)$, boundary signs at $\pm 1$,
   and the uniform bound $\|f'\|_{C[-1, 1]} \le 2$.
2. `floryHugginsPotential` and `floryHugginsReaction`, together
   with $F'(x) = -f(x)$ on $(-1, 1)$.

## Source correspondence

* `GSAV-EI_f.tex` (`arXiv:2203.04532`), Section 4: `doubleWellPotential`, `doubleWellReaction`,
  `floryHugginsPotential`, `floryHugginsReaction`.

## Formalization Notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2203_04532

/-- The double-well potential $F(x) = \frac{1}{4}(1 - x^2)^2$. -/
noncomputable def doubleWellPotential (x : ℝ) : ℝ := (1 / 4 : ℝ) * (1 - x ^ 2) ^ 2

theorem doubleWellPotential_def (x : ℝ) :
    doubleWellPotential x = (1 / 4 : ℝ) * (1 - x ^ 2) ^ 2 := rfl

/-- The double-well reaction $f(x) = x - x^3 = -F'(x)$. -/
def doubleWellReaction (x : ℝ) : ℝ := x - x ^ 3

theorem doubleWellReaction_def (x : ℝ) : doubleWellReaction x = x - x ^ 3 := rfl

theorem continuous_doubleWellPotential : Continuous doubleWellPotential := by
  unfold doubleWellPotential; fun_prop

theorem hasDerivAt_doubleWellPotential (x : ℝ) :
    HasDerivAt doubleWellPotential (-doubleWellReaction x) x := by
  have heq : doubleWellPotential = fun t : ℝ ↦ (1 / 4 : ℝ) * (1 - t ^ 2) ^ 2 := rfl
  rw [heq, doubleWellReaction_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
    have hsub := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)
    refine hsub.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have h2 := ((hasDerivAt_pow 2 (1 - x ^ 2)).comp x h1).const_mul (1 / 4 : ℝ)
  exact h2.congr_deriv (by ring)

theorem contDiff_doubleWellReaction : ContDiff ℝ 1 doubleWellReaction := by
  unfold doubleWellReaction; exact contDiff_id.sub (contDiff_id.pow 3)

theorem deriv_doubleWellReaction (x : ℝ) :
    deriv doubleWellReaction x = 1 - 3 * x ^ 2 := by
  have hd : HasDerivAt doubleWellReaction (1 - 3 * x ^ 2) x := by
    have heq : doubleWellReaction = fun t : ℝ ↦ t - t ^ 3 := rfl
    rw [heq]
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    have hsub := hid.fun_sub (hasDerivAt_pow 3 x)
    exact hsub.congr_deriv (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one])
  exact hd.deriv

theorem doubleWellReaction_one_le : doubleWellReaction 1 ≤ 0 := by
  rw [doubleWellReaction_def]; norm_num

theorem doubleWellReaction_neg_one_nonneg : 0 ≤ doubleWellReaction (-1) := by
  rw [doubleWellReaction_def]; norm_num

theorem c0NormOn_deriv_doubleWellReaction_le :
    c0NormOn 1 (deriv doubleWellReaction) ≤ 2 := by
  refine c0NormOn_le_of_forall_le (by norm_num) fun x hx ↦ ?_
  rw [deriv_doubleWellReaction]
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hnn : 0 ≤ x ^ 2 := sq_nonneg x
  rw [abs_le]; constructor <;> linarith

/-- The Flory--Huggins potential
$F(x) = \frac{\theta}{2}((1 + x)\ln(1 + x) + (1 - x)\ln(1 - x)) - \frac{\theta_c}{2}x^2$. -/
noncomputable def floryHugginsPotential (θ θc x : ℝ) : ℝ :=
  (θ / 2) * ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) - (θc / 2) * x ^ 2

theorem floryHugginsPotential_def (θ θc x : ℝ) :
    floryHugginsPotential θ θc x =
      (θ / 2) * ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) -
        (θc / 2) * x ^ 2 := rfl

/-- The Flory--Huggins reaction
$f(x) = \frac{\theta}{2}\ln\frac{1 - x}{1 + x} + \theta_c x = -F'(x)$ on $(-1, 1)$. -/
noncomputable def floryHugginsReaction (θ θc x : ℝ) : ℝ :=
  (θ / 2) * Real.log ((1 - x) / (1 + x)) + θc * x

theorem floryHugginsReaction_def (θ θc x : ℝ) :
    floryHugginsReaction θ θc x = (θ / 2) * Real.log ((1 - x) / (1 + x)) + θc * x := rfl

theorem hasDerivAt_floryHugginsPotential (θ θc : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (floryHugginsPotential θ θc) (-floryHugginsReaction θ θc x) x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := by linarith [hx.2]
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have hd_p : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
    simpa only [zero_add] using (hasDerivAt_const x (1 : ℝ)).fun_add hid
  have hd_m : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa only [zero_sub] using (hasDerivAt_const x (1 : ℝ)).fun_sub hid
  have hlog_p : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹ * 1) x :=
    (Real.hasDerivAt_log hp.ne').comp x hd_p
  have hlog_m : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log hm.ne').comp x hd_m
  have hd1 : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t))
      (1 * Real.log (1 + x) + (1 + x) * ((1 + x)⁻¹ * 1)) x :=
    hd_p.fun_mul hlog_p
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t))
      ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x :=
    hd_m.fun_mul hlog_m
  have hd3 : HasDerivAt (fun t : ℝ ↦ (θc / 2) * t ^ 2) ((θc / 2) * (2 * x)) x :=
    ((hasDerivAt_pow 2 x).congr_deriv (by ring)).const_mul (θc / 2)
  have htot := ((hd1.fun_add hd2).const_mul (θ / 2)).fun_sub hd3
  have heq : floryHugginsPotential θ θc = fun t : ℝ ↦
      (θ / 2) * ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) -
        (θc / 2) * t ^ 2 := rfl
  rw [heq, floryHugginsReaction_def]
  refine htot.congr_deriv ?_
  have hlog_div : Real.log ((1 - x) / (1 + x)) = Real.log (1 - x) - Real.log (1 + x) :=
    Real.log_div hm.ne' hp.ne'
  rw [hlog_div]
  field_simp [hp.ne', hm.ne']
  ring

end Papers.arxiv_2203_04532
