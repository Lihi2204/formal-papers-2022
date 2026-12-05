module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Landysh N. Bakirova, Marina A. Shurygina,
   Vadim V. Shurygin,, "Symmetries of the Black-Scholes-Merton equation for European options",
   arXiv:2212.12476, https://arxiv.org/abs/2212.12476. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12476.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_2212_12476.ReductionCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Constant-Volatility Reductions 2.1.2–2.1.3: Subalgebras `{Y₂, X₄ + k X₃}` and `{Y₂, X₆ - k X₃}`

Formalization of Subsections 2.1.2 (`{Y₂, X₄ + k X₃}`) and 2.1.3 (`{Y₂, X₆ - k X₃}`) for constant
volatility `f(y) = f₀` of L.N. Bakirova, M.A. Shurygina, and V.V. Shurygin, jr.,
*Symmetries of the Black-Scholes-Merton equation for European options* (`arXiv:2212.12476v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Subalgebra `{Y₂, X₄ + k X₃}`: `constVolAnsatz2`, `constVolReducedOde2`, `constVolClosedSol2`
  (with `_def` lemmas), `constVolAnsatz2_invariant`, `bsmPde_constVolAnsatz2_iff`,
  `constVolClosedSol2_solves_reducedOde2`, `constVolClosedSol2_solves_bsmPde`.
- Subalgebra `{Y₂, X₆ - k X₃}`: `constVolAnsatz3`, `constVolReducedOde3`, `constVolClosedSol3`
  (with `_def` lemmas), `constVolAnsatz3_invariant`, `bsmPde_constVolAnsatz3_iff`,
  `constVolClosedSol3_solves_reducedOde3`, `constVolClosedSol3_solves_bsmPde`.

## Source correspondence

`main.tex` (`arXiv:2212.12476v1`, Subsection 2.1, lines 244–290):
- Subalgebra `{Y₂, X₄ + k X₃}` (`main.tex:244-264`);
- Subalgebra `{Y₂, X₆ + k X₃}` (`main.tex:266-290`).

## Formalization Notes

- In Subalgebra `{Y₂, X₆ + k X₃}` (`main.tex:266, 270-272`), the generator matching the minus
  sign in the exponent of the invariant ansatz is `X₆ - k X₃`.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2212_12476

open Manifold

/-! ### Subalgebra `{Y₂, X₄ + k X₃}` (`main.tex:244-264`) -/

/-- Invariant ansatz `u(x, y, t) = exp(k e^{α t} y) x^{k₂} w(t)` for `{Y₂, X₄ + k X₃}`. -/
@[expose] noncomputable def constVolAnsatz2 (alpha k k₂ : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) : ℝ :=
  Real.exp (k * Real.exp (alpha * z 2) * z 1) * (z 0) ^ k₂ * w (z 2)

lemma constVolAnsatz2_def (alpha k k₂ : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) :
    constVolAnsatz2 alpha k k₂ w z =
      Real.exp (k * Real.exp (alpha * z 2) * z 1) * (z 0) ^ k₂ * w (z 2) := rfl

/-- Reduced first-order ODE for `w(t)` under `{Y₂, X₄ + k X₃}` (`main.tex:250-257`). -/
@[expose] noncomputable def constVolReducedOde2 (r ρ m mu alpha beta f₀ k k₂ : ℝ)
    (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * f₀ * deriv w t +
    (beta ^ 2 * k ^ 2 * f₀ * Real.exp (2 * alpha * t) +
      2 * k * beta * ρ *
        (k₂ * f₀ ^ 2 + alpha * m * f₀ / (ρ * beta) - (mu - r)) * Real.exp (alpha * t) +
      (k₂ - 1) * f₀ * (k₂ * f₀ ^ 2 + 2 * r)) * w t

lemma constVolReducedOde2_def (r ρ m mu alpha beta f₀ k k₂ : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    constVolReducedOde2 r ρ m mu alpha beta f₀ k k₂ w t =
      2 * f₀ * deriv w t +
        (beta ^ 2 * k ^ 2 * f₀ * Real.exp (2 * alpha * t) +
          2 * k * beta * ρ *
            (k₂ * f₀ ^ 2 + alpha * m * f₀ / (ρ * beta) - (mu - r)) * Real.exp (alpha * t) +
          (k₂ - 1) * f₀ * (k₂ * f₀ ^ 2 + 2 * r)) * w t := rfl

/-- Exact closed-form solution `w(t)` for `{Y₂, X₄ + k X₃}` (`main.tex:261-263`). -/
@[expose] noncomputable def constVolClosedSol2 (r ρ m mu alpha beta f₀ k k₂ C t : ℝ) : ℝ :=
  C * Real.exp (-beta ^ 2 * k ^ 2 / (4 * alpha) * Real.exp (2 * alpha * t) -
    k * beta * ρ / (alpha * f₀) * Real.exp (alpha * t) *
      (f₀ ^ 2 * k₂ + alpha * f₀ * m / (beta * ρ) - mu + r) -
    (1 / 2 : ℝ) * t * (k₂ - 1) * (f₀ ^ 2 * k₂ + 2 * r))

lemma constVolClosedSol2_def (r ρ m mu alpha beta f₀ k k₂ C t : ℝ) :
    constVolClosedSol2 r ρ m mu alpha beta f₀ k k₂ C t =
      C * Real.exp (-beta ^ 2 * k ^ 2 / (4 * alpha) * Real.exp (2 * alpha * t) -
        k * beta * ρ / (alpha * f₀) * Real.exp (alpha * t) *
          (f₀ ^ 2 * k₂ + alpha * f₀ * m / (beta * ρ) - mu + r) -
        (1 / 2 : ℝ) * t * (k₂ - 1) * (f₀ ^ 2 * k₂ + 2 * r)) := rfl

private noncomputable def constVolPot2 (alpha k k₂ : ℝ) (z : Fin 3 → ℝ) : ℝ :=
  k * Real.exp (alpha * z 2) * z 1 + k₂ * Real.log (z 0)

private lemma constVolPot2_data (alpha k k₂ : ℝ) {z : Fin 3 → ℝ} (hx : 0 < z 0) :
    let P := constVolPot2 alpha k k₂
    ContDiffAt ℝ 2 P z ∧
      spatialPartial 0 P z = k₂ * (z 0)⁻¹ ∧
      spatialPartial 0 (spatialPartial 0 P) z = -k₂ * ((z 0) ^ 2)⁻¹ ∧
      spatialPartial 1 P z = k * Real.exp (alpha * z 2) ∧
      spatialPartial 0 (spatialPartial 1 P) z = 0 ∧
      spatialPartial 1 (spatialPartial 1 P) z = 0 ∧
      spatialPartial 2 P z = alpha * k * Real.exp (alpha * z 2) * z 1 := by
  intro P
  have hle : (2 : ℕ∞ω) ≤ ∞ := by norm_num
  have hy0 := (contDiffAt_coord 0 z).of_le hle
  have hy1 := (contDiffAt_coord 1 z).of_le hle
  have hy2 := (contDiffAt_coord 2 z).of_le hle
  have hcd : ContDiffAt ℝ 2 P z :=
    ((contDiffAt_const.mul ((contDiffAt_const.mul hy2).exp)).mul hy1).add
      (contDiffAt_const.mul (hy0.log hx.ne'))
  have hU : IsOpen {q : Fin 3 → ℝ | 0 < q 0} := isOpen_lt continuous_const (continuous_apply 0)
  have hdu0 : ∀ q ∈ {q : Fin 3 → ℝ | 0 < q 0},
      HasSpatialDerivAt 0 P (k₂ * (q 0)⁻¹) q := fun q hq ↦ by
    have h1 : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦ k * Real.exp (alpha * v 2) * v 1) 0 q :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have h2 := ((hasSpatialDerivAt_coord_self 0 q).log hq.ne').const_mul k₂
    exact (h1.add h2).congr_deriv (by simp [div_eq_mul_inv])
  have hinv0 : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦ k₂ * (v 0)⁻¹)
      (-k₂ * ((z 0) ^ 2)⁻¹) z :=
    (((hasSpatialDerivAt_coord_self 0 z).comp_real (hasDerivAt_inv hx.ne')).const_mul
      k₂).congr_deriv (by ring)
  have hdu1 : ∀ q : Fin 3 → ℝ, HasSpatialDerivAt 1 P (k * Real.exp (alpha * q 2)) q := fun q ↦ by
    have h1 := (hasSpatialDerivAt_const_of_indep (i := 1)
      (u := fun v : Fin 3 → ℝ ↦ k * Real.exp (alpha * v 2)) fun τ ↦ by simp).mul
      (hasSpatialDerivAt_coord_self 1 q)
    have h2 : HasSpatialDerivAt 1 (fun v : Fin 3 → ℝ ↦ k₂ * Real.log (v 0)) 0 q :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    exact (h1.add h2).congr_deriv (by ring)
  have h2 : spatialPartial 2 P z = alpha * k * Real.exp (alpha * z 2) * z 1 := by
    have hexp := (((hasSpatialDerivAt_coord_self 2 z).const_mul alpha).exp).const_mul k
    have h1 := hexp.mul (hasSpatialDerivAt_coord_ne (i := 2) 1 (by decide) z)
    have h2' : HasSpatialDerivAt 2 (fun v : Fin 3 → ℝ ↦ k₂ * Real.log (v 0)) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    exact ((h1.add h2').congr_deriv (by ring)).spatialPartial_eq
  exact ⟨hcd, (hdu0 z hx).spatialPartial_eq,
    spatialPartial_eq_of_forall_mem hU hx hdu0 hinv0, (hdu1 z).spatialPartial_eq,
    spatialPartial_eq_of_forall_mem isOpen_univ (Set.mem_univ z) (fun q _ ↦ hdu1 q)
      (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp),
    spatialPartial_eq_of_forall_mem isOpen_univ (Set.mem_univ z) (fun q _ ↦ hdu1 q)
      (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp),
    h2⟩

private lemma constVolAnsatz2_eventuallyEq (alpha k k₂ : ℝ) (w : ℝ → ℝ) {z : Fin 3 → ℝ}
    (hx : 0 < z 0) :
    constVolAnsatz2 alpha k k₂ w =ᶠ[𝓝 z]
      fun y ↦ Real.exp (constVolPot2 alpha k k₂ y) * w (y 2) := by
  refine (eventually_pos_coord0 hx).mono fun y hy ↦ ?_
  rw [constVolAnsatz2_def, Real.rpow_def_of_pos hy, ← Real.exp_add]
  dsimp only [constVolPot2]
  ring_nf

/-- Subalgebra `{Y₂, X₄ + k X₃}` invariance of `constVolAnsatz2`. -/
theorem constVolAnsatz2_invariant (alpha k k₂ : ℝ) {w : ℝ → ℝ} {z : Fin 3 → ℝ} (hx : 0 < z 0)
    (hw : DifferentiableAt ℝ w (z 2)) :
    (bsmX2 + k₂ • bsmX3).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - constVolAnsatz2 alpha k k₂ w q.1) z
        (constVolAnsatz2 alpha k k₂ w z) = 0 ∧
      (bsmConstX4 alpha + k • bsmX3).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - constVolAnsatz2 alpha k k₂ w q.1) z
        (constVolAnsatz2 alpha k k₂ w z) = 0 := by
  have hev := constVolAnsatz2_eventuallyEq alpha k k₂ w hx
  obtain ⟨hP, hP0, _, hP1, _, _, _⟩ := constVolPot2_data alpha k k₂ hx
  have hΨ : DifferentiableAt ℝ (fun y ↦ Real.exp (constVolPot2 alpha k k₂ y) * w (y 2)) z :=
    ((hP.differentiableAt (by norm_num)).exp).mul (hw.comp z (diffAt_coord 2 z))
  exact ⟨by
      rw [actionBase_sub_graph_congr_nhds hev hΨ]
      exact actionBase_Y2_exp_mul_time k₂ hx hP hw hP0,
    by
      rw [actionBase_sub_graph_congr_nhds hev hΨ]
      exact actionBase_X4k_exp_mul_time alpha k hP hw hP1⟩

/-- Exact PDE-to-ODE equivalence for subalgebra `{Y₂, X₄ + k X₃}` (`main.tex:250-257`). -/
theorem bsmPde_constVolAnsatz2_iff (r ρ m mu alpha beta f₀ k k₂ : ℝ) {w : ℝ → ℝ}
    {z : Fin 3 → ℝ} (hx : 0 < z 0) (hρ : ρ ≠ 0) (hbeta : beta ≠ 0) (hf₀ : f₀ ≠ 0)
    (hw : DifferentiableAt ℝ w (z 2)) :
    bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)
        (jet3Ext (constVolAnsatz2 alpha k k₂ w) z) = 0 ↔
      constVolReducedOde2 r ρ m mu alpha beta f₀ k k₂ w (z 2) = 0 := by
  obtain ⟨hP, hP0, hP00, hP1, hP01, hP11, hP2⟩ := constVolPot2_data alpha k k₂ hx
  rw [jet3Ext_congr_nhds (constVolAnsatz2_eventuallyEq alpha k k₂ w hx),
    bsmPde_exp_mul_time_of_partials r ρ m mu alpha beta f₀ hP hw hP0 hP00 hP1 hP01 hP11 hP2]
  have hexp2 : Real.exp (2 * alpha * z 2) = (Real.exp (alpha * z 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  refine iff_zero_of_mul_eq_mul (a := 2 * f₀) (mul_ne_zero two_ne_zero hf₀)
    (c := Real.exp (constVolPot2 alpha k k₂ z)) (Real.exp_ne_zero _) ?_
  rw [constVolReducedOde2_def, hexp2]; field_simp [hx.ne', hρ, hbeta, hf₀]; ring

/-- Exact closed-form solution verification for `{Y₂, X₄ + k X₃}` (`main.tex:261-263`). -/
theorem constVolClosedSol2_solves_reducedOde2 (r ρ m mu alpha beta f₀ k k₂ C t : ℝ)
    (hρ : ρ ≠ 0) (halpha : alpha ≠ 0) (hbeta : beta ≠ 0) (hf₀ : f₀ ≠ 0) :
    DifferentiableAt ℝ (constVolClosedSol2 r ρ m mu alpha beta f₀ k k₂ C) t ∧
      constVolReducedOde2 r ρ m mu alpha beta f₀ k k₂
        (constVolClosedSol2 r ρ m mu alpha beta f₀ k k₂ C) t = 0 := by
  set E : ℝ → ℝ := fun s ↦
    -beta ^ 2 * k ^ 2 / (4 * alpha) * Real.exp (2 * alpha * s) -
      k * beta * ρ / (alpha * f₀) * Real.exp (alpha * s) *
        (f₀ ^ 2 * k₂ + alpha * f₀ * m / (beta * ρ) - mu + r) -
      (1 / 2 : ℝ) * s * (k₂ - 1) * (f₀ ^ 2 * k₂ + 2 * r)
  set dE : ℝ :=
    -beta ^ 2 * k ^ 2 / (2 * alpha) * alpha * Real.exp (2 * alpha * t) -
      k * beta * ρ / (alpha * f₀) * (alpha * Real.exp (alpha * t)) *
        (f₀ ^ 2 * k₂ + alpha * f₀ * m / (beta * ρ) - mu + r) -
      (1 / 2 : ℝ) * (k₂ - 1) * (f₀ ^ 2 * k₂ + 2 * r)
  have hdE : HasDerivAt E dE t := by
    have h1 := ((hasDerivAt_id' t).const_mul (2 * alpha)).exp.const_mul
      (-beta ^ 2 * k ^ 2 / (4 * alpha))
    have h2 := (((hasDerivAt_id' t).const_mul alpha).exp.const_mul
      (k * beta * ρ / (alpha * f₀))).mul_const
      (f₀ ^ 2 * k₂ + alpha * f₀ * m / (beta * ρ) - mu + r)
    have h3 := (((hasDerivAt_id' t).const_mul (1 / 2 : ℝ)).mul_const (k₂ - 1)).mul_const
      (f₀ ^ 2 * k₂ + 2 * r)
    exact ((h1.fun_sub h2).fun_sub h3).congr_deriv (by dsimp [dE]; ring)
  have heq : constVolClosedSol2 r ρ m mu alpha beta f₀ k k₂ C =
      fun s ↦ C * Real.exp (E s) := by
    ext s; rw [constVolClosedSol2_def]
  have hsol : HasDerivAt (constVolClosedSol2 r ρ m mu alpha beta f₀ k k₂ C)
      (C * (Real.exp (E t) * dE)) t := by
    rw [heq]; exact (hdE.exp).const_mul C
  refine ⟨hsol.differentiableAt, ?_⟩
  rw [constVolReducedOde2_def, hsol.deriv, heq]
  dsimp [dE]; field_simp [hρ, halpha, hbeta, hf₀]; ring

/-- Exact PDE solution induced by `constVolClosedSol2` (`main.tex:247, 261-263`). -/
theorem constVolClosedSol2_solves_bsmPde (r ρ m mu alpha beta f₀ k k₂ C : ℝ) {z : Fin 3 → ℝ}
    (hx : 0 < z 0) (hρ : ρ ≠ 0) (halpha : alpha ≠ 0) (hbeta : beta ≠ 0) (hf₀ : f₀ ≠ 0) :
    bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)
      (jet3Ext (constVolAnsatz2 alpha k k₂
        (constVolClosedSol2 r ρ m mu alpha beta f₀ k k₂ C)) z) = 0 := by
  obtain ⟨hd, hode⟩ := constVolClosedSol2_solves_reducedOde2 r ρ m mu alpha beta f₀ k k₂ C (z 2)
    hρ halpha hbeta hf₀
  exact (bsmPde_constVolAnsatz2_iff r ρ m mu alpha beta f₀ k k₂ hx hρ hbeta hf₀ hd).mpr hode

/-! ### Subalgebra `{Y₂, X₆ - k X₃}` (`main.tex:266-290`) -/

/-- Invariant ansatz for `{Y₂, X₆ - k X₃}` (`main.tex:270-272`). -/
@[expose] noncomputable def constVolAnsatz3 (r ρ m mu alpha beta f₀ k k₂ : ℝ) (w : ℝ → ℝ)
    (z : Fin 3 → ℝ) : ℝ :=
  Real.exp (alpha / beta ^ 2 * (z 1) ^ 2 -
    ((2 * alpha * f₀ * m + k * Real.exp (-alpha * z 2)) / (beta ^ 2 * f₀) +
      2 * ρ * (r - mu + f₀ ^ 2 * k₂) / (beta * f₀)) * z 1) * (z 0) ^ k₂ * w (z 2)

lemma constVolAnsatz3_def (r ρ m mu alpha beta f₀ k k₂ : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) :
    constVolAnsatz3 r ρ m mu alpha beta f₀ k k₂ w z =
      Real.exp (alpha / beta ^ 2 * (z 1) ^ 2 -
        ((2 * alpha * f₀ * m + k * Real.exp (-alpha * z 2)) / (beta ^ 2 * f₀) +
          2 * ρ * (r - mu + f₀ ^ 2 * k₂) / (beta * f₀)) * z 1) * (z 0) ^ k₂ * w (z 2) := rfl

/-- Reduced first-order ODE for `w(t)` under `{Y₂, X₆ - k X₃}` (`main.tex:276-278`). -/
@[expose] noncomputable def constVolReducedOde3 (r ρ m mu alpha beta f₀ k k₂ : ℝ)
    (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * beta ^ 2 * f₀ ^ 2 * deriv w t +
    (f₀ ^ 2 * beta ^ 2 * (2 * alpha + (k₂ - 1) * (f₀ ^ 2 * k₂ + 2 * r)) +
      2 * k * (k₂ * beta * f₀ ^ 2 * ρ + alpha * f₀ * m + beta * ρ * (r - mu)) *
        Real.exp (-alpha * t) +
      k ^ 2 * Real.exp (-2 * alpha * t)) * w t

lemma constVolReducedOde3_def (r ρ m mu alpha beta f₀ k k₂ : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    constVolReducedOde3 r ρ m mu alpha beta f₀ k k₂ w t =
      2 * beta ^ 2 * f₀ ^ 2 * deriv w t +
        (f₀ ^ 2 * beta ^ 2 * (2 * alpha + (k₂ - 1) * (f₀ ^ 2 * k₂ + 2 * r)) +
          2 * k * (k₂ * beta * f₀ ^ 2 * ρ + alpha * f₀ * m + beta * ρ * (r - mu)) *
            Real.exp (-alpha * t) +
          k ^ 2 * Real.exp (-2 * alpha * t)) * w t := rfl

/-- Exact closed-form solution `w(t)` for `{Y₂, X₆ - k X₃}` (`main.tex:282-289`). -/
@[expose] noncomputable def constVolClosedSol3 (r ρ m mu alpha beta f₀ k k₂ C t : ℝ) : ℝ :=
  C * Real.exp ((1 / (4 * alpha * beta ^ 2 * f₀ ^ 2)) *
    (k ^ 2 * Real.exp (-2 * alpha * t) +
      4 * k * (k₂ * beta * f₀ ^ 2 * ρ + alpha * f₀ * m + beta * ρ * (r - mu)) *
        Real.exp (-alpha * t) -
      2 * t * alpha * beta ^ 2 * f₀ ^ 2 * (2 * alpha + (k₂ - 1) * (f₀ ^ 2 * k₂ + 2 * r))))

lemma constVolClosedSol3_def (r ρ m mu alpha beta f₀ k k₂ C t : ℝ) :
    constVolClosedSol3 r ρ m mu alpha beta f₀ k k₂ C t =
      C * Real.exp ((1 / (4 * alpha * beta ^ 2 * f₀ ^ 2)) *
        (k ^ 2 * Real.exp (-2 * alpha * t) +
          4 * k * (k₂ * beta * f₀ ^ 2 * ρ + alpha * f₀ * m + beta * ρ * (r - mu)) *
            Real.exp (-alpha * t) -
          2 * t * alpha * beta ^ 2 * f₀ ^ 2 *
            (2 * alpha + (k₂ - 1) * (f₀ ^ 2 * k₂ + 2 * r)))) := rfl

private noncomputable def constVolPot3 (r ρ m mu alpha beta f₀ k k₂ : ℝ)
    (z : Fin 3 → ℝ) : ℝ :=
  alpha / beta ^ 2 * (z 1) ^ 2 -
    ((2 * alpha * f₀ * m + k * Real.exp (-alpha * z 2)) / (beta ^ 2 * f₀) +
      2 * ρ * (r - mu + f₀ ^ 2 * k₂) / (beta * f₀)) * z 1 +
    k₂ * Real.log (z 0)

private lemma constVolPot3_data (r ρ m mu alpha beta f₀ k k₂ : ℝ) {z : Fin 3 → ℝ} (hx : 0 < z 0) :
    let P := constVolPot3 r ρ m mu alpha beta f₀ k k₂
    let B : ℝ → ℝ := fun t ↦
      (2 * alpha * f₀ * m + k * Real.exp (-alpha * t)) / (beta ^ 2 * f₀) +
        2 * ρ * (r - mu + f₀ ^ 2 * k₂) / (beta * f₀)
    ContDiffAt ℝ 2 P z ∧
      spatialPartial 0 P z = k₂ * (z 0)⁻¹ ∧
      spatialPartial 0 (spatialPartial 0 P) z = -k₂ * ((z 0) ^ 2)⁻¹ ∧
      spatialPartial 1 P z = 2 * (alpha / beta ^ 2) * z 1 - B (z 2) ∧
      spatialPartial 0 (spatialPartial 1 P) z = 0 ∧
      spatialPartial 1 (spatialPartial 1 P) z = 2 * (alpha / beta ^ 2) ∧
      spatialPartial 2 P z = alpha * k * Real.exp (-alpha * z 2) / (beta ^ 2 * f₀) * z 1 := by
  intro P B
  have hle : (2 : ℕ∞ω) ≤ ∞ := by norm_num
  have hy0 := (contDiffAt_coord 0 z).of_le hle
  have hy1 := (contDiffAt_coord 1 z).of_le hle
  have hy2 := (contDiffAt_coord 2 z).of_le hle
  have hB : ContDiffAt ℝ 2 B (z 2) :=
    ((contDiffAt_const.add (contDiffAt_const.mul
      ((contDiffAt_const.mul contDiffAt_id).exp))).div_const _).add contDiffAt_const
  have hcd : ContDiffAt ℝ 2 P z :=
    ((contDiffAt_const.mul (hy1.pow 2)).sub ((hB.comp z hy2).mul hy1)).add
      (contDiffAt_const.mul (hy0.log hx.ne'))
  have hU : IsOpen {q : Fin 3 → ℝ | 0 < q 0} := isOpen_lt continuous_const (continuous_apply 0)
  have hdu0 : ∀ q ∈ {q : Fin 3 → ℝ | 0 < q 0},
      HasSpatialDerivAt 0 P (k₂ * (q 0)⁻¹) q := fun q hq ↦ by
    have h1 : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦
        alpha / beta ^ 2 * (v 1) ^ 2 - B (v 2) * v 1) 0 q :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have h2 := ((hasSpatialDerivAt_coord_self 0 q).log hq.ne').const_mul k₂
    exact (h1.add h2).congr_deriv (by simp [div_eq_mul_inv])
  have hinv0 : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦ k₂ * (v 0)⁻¹)
      (-k₂ * ((z 0) ^ 2)⁻¹) z :=
    (((hasSpatialDerivAt_coord_self 0 z).comp_real (hasDerivAt_inv hx.ne')).const_mul
      k₂).congr_deriv (by ring)
  have hdu1 : ∀ q : Fin 3 → ℝ,
      HasSpatialDerivAt 1 P (2 * (alpha / beta ^ 2) * q 1 - B (q 2)) q := fun q ↦ by
    have h1 := ((hasSpatialDerivAt_coord_self 1 q).pow 2).const_mul (alpha / beta ^ 2)
    have h2 := (hasSpatialDerivAt_const_of_indep (i := 1)
      (u := fun v : Fin 3 → ℝ ↦ B (v 2)) fun τ ↦ by simp).mul (hasSpatialDerivAt_coord_self 1 q)
    have h3 : HasSpatialDerivAt 1 (fun v : Fin 3 → ℝ ↦ k₂ * Real.log (v 0)) 0 q :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    exact ((h1.sub h2).add h3).congr_deriv (by simp; ring)
  have h11 : HasSpatialDerivAt 1 (fun q : Fin 3 → ℝ ↦ 2 * (alpha / beta ^ 2) * q 1 - B (q 2))
      (2 * (alpha / beta ^ 2)) z := by
    have h1 := (hasSpatialDerivAt_coord_self 1 z).const_mul (2 * (alpha / beta ^ 2))
    have h2 : HasSpatialDerivAt 1 (fun q : Fin 3 → ℝ ↦ B (q 2)) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    exact (h1.sub h2).congr_deriv (by ring)
  have h2 : spatialPartial 2 P z =
      alpha * k * Real.exp (-alpha * z 2) / (beta ^ 2 * f₀) * z 1 := by
    have hdB : HasDerivAt B (-alpha * k * Real.exp (-alpha * z 2) / (beta ^ 2 * f₀)) (z 2) :=
      (((((hasDerivAt_id' (z 2)).const_mul (-alpha)).exp.const_mul k).const_add
        (2 * alpha * f₀ * m)).div_const (beta ^ 2 * f₀)).add_const
        (2 * ρ * (r - mu + f₀ ^ 2 * k₂) / (beta * f₀)) |>.congr_deriv (by ring)
    have h1 : HasSpatialDerivAt 2 (fun v : Fin 3 → ℝ ↦ alpha / beta ^ 2 * (v 1) ^ 2) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have hB2 := ((hasSpatialDerivAt_coord_self 2 z).comp_real hdB).mul
      (hasSpatialDerivAt_coord_ne (i := 2) 1 (by decide) z)
    have h3 : HasSpatialDerivAt 2 (fun v : Fin 3 → ℝ ↦ k₂ * Real.log (v 0)) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    exact (((h1.sub hB2).add h3).congr_deriv (by ring)).spatialPartial_eq
  exact ⟨hcd, (hdu0 z hx).spatialPartial_eq,
    spatialPartial_eq_of_forall_mem hU hx hdu0 hinv0, (hdu1 z).spatialPartial_eq,
    spatialPartial_eq_of_forall_mem isOpen_univ (Set.mem_univ z) (fun q _ ↦ hdu1 q)
      (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp),
    spatialPartial_eq_of_forall_mem isOpen_univ (Set.mem_univ z) (fun q _ ↦ hdu1 q) h11, h2⟩

private lemma constVolAnsatz3_eventuallyEq (r ρ m mu alpha beta f₀ k k₂ : ℝ) (w : ℝ → ℝ)
    {z : Fin 3 → ℝ} (hx : 0 < z 0) :
    constVolAnsatz3 r ρ m mu alpha beta f₀ k k₂ w =ᶠ[𝓝 z]
      fun y ↦ Real.exp (constVolPot3 r ρ m mu alpha beta f₀ k k₂ y) * w (y 2) := by
  refine (eventually_pos_coord0 hx).mono fun y hy ↦ ?_
  rw [constVolAnsatz3_def, Real.rpow_def_of_pos hy, ← Real.exp_add]
  dsimp only [constVolPot3]
  ring_nf

/-- Subalgebra `{Y₂, X₆ - k X₃}` invariance of `constVolAnsatz3`. -/
theorem constVolAnsatz3_invariant (r ρ m mu alpha beta f₀ k k₂ : ℝ) {w : ℝ → ℝ}
    {z : Fin 3 → ℝ} (hx : 0 < z 0) (hbeta : beta ≠ 0) (hf₀ : f₀ ≠ 0)
    (hw : DifferentiableAt ℝ w (z 2)) :
    (bsmX2 + k₂ • bsmX3).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - constVolAnsatz3 r ρ m mu alpha beta f₀ k k₂ w q.1) z
        (constVolAnsatz3 r ρ m mu alpha beta f₀ k k₂ w z) = 0 ∧
      (bsmConstX6 r ρ m mu alpha beta f₀ - k • bsmX3).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - constVolAnsatz3 r ρ m mu alpha beta f₀ k k₂ w q.1) z
        (constVolAnsatz3 r ρ m mu alpha beta f₀ k k₂ w z) = 0 := by
  have hev := constVolAnsatz3_eventuallyEq r ρ m mu alpha beta f₀ k k₂ w hx
  obtain ⟨hP, hP0, _, hP1, _, _, _⟩ := constVolPot3_data r ρ m mu alpha beta f₀ k k₂ hx
  obtain ⟨h0, _, h1, _, _, _⟩ := spatialPartial_exp_mul_time hP hw
  have hΨ : DifferentiableAt ℝ
      (fun y ↦ Real.exp (constVolPot3 r ρ m mu alpha beta f₀ k k₂ y) * w (y 2)) z :=
    ((hP.differentiableAt (by norm_num)).exp).mul (hw.comp z (diffAt_coord 2 z))
  constructor
  · rw [actionBase_sub_graph_congr_nhds hev hΨ]
    exact actionBase_Y2_exp_mul_time k₂ hx hP hw hP0
  · rw [actionBase_sub_graph_congr_nhds hev hΨ, actionBase_sub_graph hΨ]
    simp only [ScalarPdeVectorField.sub_eta, bsmConstX6_eta, ScalarPdeVectorField.smul_eta,
      bsmX3_eta, ScalarPdeVectorField.sub_xi, bsmConstX6_xi, ScalarPdeVectorField.smul_xi,
      bsmX3_xi, Pi.sub_apply, Pi.zero_apply, smul_zero, sub_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      h0, h1, hP0, hP1]
    have hexp_cancel : Real.exp (alpha * z 2) * Real.exp (-alpha * z 2) = 1 := by
      rw [← Real.exp_add]; simp
    calc (-2 * Real.exp (alpha * z 2) * (alpha * f₀ * (m - z 1) + beta * ρ * (r - mu)) *
            (Real.exp (constVolPot3 r ρ m mu alpha beta f₀ k k₂ z) * w (z 2)) -
            k * (Real.exp (constVolPot3 r ρ m mu alpha beta f₀ k k₂ z) * w (z 2))) -
          (2 * beta * f₀ ^ 2 * ρ * Real.exp (alpha * z 2) * z 0 *
              (Real.exp (constVolPot3 r ρ m mu alpha beta f₀ k k₂ z) * (k₂ * (z 0)⁻¹) * w (z 2)) +
            beta ^ 2 * f₀ * Real.exp (alpha * z 2) *
              (Real.exp (constVolPot3 r ρ m mu alpha beta f₀ k k₂ z) *
                (2 * (alpha / beta ^ 2) * z 1 -
                  ((2 * alpha * f₀ * m + k * Real.exp (-alpha * z 2)) / (beta ^ 2 * f₀) +
                    2 * ρ * (r - mu + f₀ ^ 2 * k₂) / (beta * f₀))) * w (z 2)) +
            0 * spatialPartial 2
              (fun y ↦ Real.exp (constVolPot3 r ρ m mu alpha beta f₀ k k₂ y) * w (y 2)) z)
        = (Real.exp (constVolPot3 r ρ m mu alpha beta f₀ k k₂ z) * w (z 2)) *
            (k * (Real.exp (alpha * z 2) * Real.exp (-alpha * z 2) - 1)) := by
          field_simp [hx.ne', hbeta, hf₀]; ring
      _ = 0 := by rw [hexp_cancel]; ring

/-- Exact PDE-to-ODE equivalence for subalgebra `{Y₂, X₆ - k X₃}` (`main.tex:276-278`). -/
theorem bsmPde_constVolAnsatz3_iff (r ρ m mu alpha beta f₀ k k₂ : ℝ) {w : ℝ → ℝ}
    {z : Fin 3 → ℝ} (hx : 0 < z 0) (hbeta : beta ≠ 0) (hf₀ : f₀ ≠ 0)
    (hw : DifferentiableAt ℝ w (z 2)) :
    bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)
        (jet3Ext (constVolAnsatz3 r ρ m mu alpha beta f₀ k k₂ w) z) = 0 ↔
      constVolReducedOde3 r ρ m mu alpha beta f₀ k k₂ w (z 2) = 0 := by
  obtain ⟨hP, hP0, hP00, hP1, hP01, hP11, hP2⟩ := constVolPot3_data r ρ m mu alpha beta f₀ k k₂ hx
  rw [jet3Ext_congr_nhds (constVolAnsatz3_eventuallyEq r ρ m mu alpha beta f₀ k k₂ w hx),
    bsmPde_exp_mul_time_of_partials r ρ m mu alpha beta f₀ hP hw hP0 hP00 hP1 hP01 hP11 hP2]
  have hexp2 : Real.exp (-2 * alpha * z 2) = (Real.exp (-alpha * z 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  refine iff_zero_of_mul_eq_mul (a := 2 * beta ^ 2 * f₀ ^ 2) (by positivity)
    (c := Real.exp (constVolPot3 r ρ m mu alpha beta f₀ k k₂ z)) (Real.exp_ne_zero _) ?_
  rw [constVolReducedOde3_def, hexp2]; field_simp [hx.ne', hbeta, hf₀]; ring

/-- Exact closed-form solution verification for `{Y₂, X₆ - k X₃}` (`main.tex:282-289`). -/
theorem constVolClosedSol3_solves_reducedOde3 (r ρ m mu alpha beta f₀ k k₂ C t : ℝ)
    (halpha : alpha ≠ 0) (hbeta : beta ≠ 0) (hf₀ : f₀ ≠ 0) :
    DifferentiableAt ℝ (constVolClosedSol3 r ρ m mu alpha beta f₀ k k₂ C) t ∧
      constVolReducedOde3 r ρ m mu alpha beta f₀ k k₂
        (constVolClosedSol3 r ρ m mu alpha beta f₀ k k₂ C) t = 0 := by
  set S : ℝ := k₂ * beta * f₀ ^ 2 * ρ + alpha * f₀ * m + beta * ρ * (r - mu)
  set c0 : ℝ := 2 * alpha + (k₂ - 1) * (f₀ ^ 2 * k₂ + 2 * r)
  set E : ℝ → ℝ := fun s ↦
    (1 / (4 * alpha * beta ^ 2 * f₀ ^ 2)) *
      (k ^ 2 * Real.exp (-2 * alpha * s) + 4 * k * S * Real.exp (-alpha * s) -
        2 * s * alpha * beta ^ 2 * f₀ ^ 2 * c0)
  set dE : ℝ :=
    (1 / (4 * alpha * beta ^ 2 * f₀ ^ 2)) *
      (k ^ 2 * (-2 * alpha * Real.exp (-2 * alpha * t)) +
        4 * k * S * (-alpha * Real.exp (-alpha * t)) -
        2 * alpha * beta ^ 2 * f₀ ^ 2 * c0)
  have hdE : HasDerivAt E dE t := by
    have h1 := ((hasDerivAt_id' t).const_mul (-2 * alpha)).exp.const_mul (k ^ 2)
    have h2 := ((hasDerivAt_id' t).const_mul (-alpha)).exp.const_mul (4 * k * S)
    have h3 := (((((hasDerivAt_id' t).const_mul (2 : ℝ)).mul_const alpha).mul_const
      (beta ^ 2)).mul_const (f₀ ^ 2)).mul_const c0
    exact (((h1.fun_add h2).fun_sub h3).const_mul
      (1 / (4 * alpha * beta ^ 2 * f₀ ^ 2))).congr_deriv (by dsimp [dE]; ring)
  have heq : constVolClosedSol3 r ρ m mu alpha beta f₀ k k₂ C =
      fun s ↦ C * Real.exp (E s) := by
    ext s; rw [constVolClosedSol3_def]
  have hsol : HasDerivAt (constVolClosedSol3 r ρ m mu alpha beta f₀ k k₂ C)
      (C * (Real.exp (E t) * dE)) t := by
    rw [heq]; exact (hdE.exp).const_mul C
  refine ⟨hsol.differentiableAt, ?_⟩
  rw [constVolReducedOde3_def, hsol.deriv, heq]
  dsimp [dE, S, c0]; field_simp [halpha, hbeta, hf₀]; ring

/-- Exact PDE solution induced by `constVolClosedSol3` (`main.tex:270-289`). -/
theorem constVolClosedSol3_solves_bsmPde (r ρ m mu alpha beta f₀ k k₂ C : ℝ) {z : Fin 3 → ℝ}
    (hx : 0 < z 0) (halpha : alpha ≠ 0) (hbeta : beta ≠ 0) (hf₀ : f₀ ≠ 0) :
    bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)
      (jet3Ext (constVolAnsatz3 r ρ m mu alpha beta f₀ k k₂
        (constVolClosedSol3 r ρ m mu alpha beta f₀ k k₂ C)) z) = 0 := by
  obtain ⟨hd, hode⟩ := constVolClosedSol3_solves_reducedOde3 r ρ m mu alpha beta f₀ k k₂ C (z 2)
    halpha hbeta hf₀
  exact (bsmPde_constVolAnsatz3_iff r ρ m mu alpha beta f₀ k k₂ hx hbeta hf₀ hd).mpr hode

end Papers.arxiv_2212_12476
