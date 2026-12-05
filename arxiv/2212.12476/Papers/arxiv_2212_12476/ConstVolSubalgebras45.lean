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
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Constant-Volatility Reductions 2.1.4–2.1.5: Subalgebras `{X₅, X₄ + k X₃}` and `{X₅, X₆}`

Formalization of Subsections 2.1.4 (`{X₅, X₄ + k X₃}`) and 2.1.5 (`{X₅, X₆}`) for constant
volatility `f(y) = f₀` of L.N. Bakirova, M.A. Shurygina, and V.V. Shurygin, jr.,
*Symmetries of the Black-Scholes-Merton equation for European options* (`arXiv:2212.12476v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Subalgebra `{X₅, X₄ + k X₃}`: `constVolPsi4`, `constVolAnsatz4`, `constVolReducedOde4`
  (with `_def` lemmas), `constVolAnsatz4_invariant`, `bsmPde_constVolAnsatz4_iff`.
- Subalgebra `{X₅, X₆}`: `constVolPot5`, `constVolAnsatz5`, `constVolReducedOde5`,
  `constVolClosedSol5` (with `_def` lemmas), `constVolAnsatz5_invariant`,
  `bsmPde_constVolAnsatz5_iff`, `constVolClosedSol5_solves_reducedOde5`,
  `constVolClosedSol5_solves_bsmPde`.

## Source correspondence

`main.tex` (`arXiv:2212.12476v1`, Subsection 2.1, lines 292–355):
- Subalgebra `{X₅, X₄ + k X₃}` (`main.tex:292-324`);
- Subalgebra `{X₅, X₆}` (`main.tex:328-355`).

## Formalization Notes

- In Subalgebra `{X₅, X₄ + k X₃}` (`main.tex:314`), the constant term inside the `e^{α t}`
  bracket reads `- 1` instead of `+ k f₀³ β ρ³`; `constVolReducedOde4` uses the exact coefficient.
- In Subalgebra `{X₅, X₆}` (`main.tex:340-345`), `ψ(t)` (`main.tex:337`) is exact, while
  `φ(x, y, t)` omits the denominator `2 β² f₀² (α t - ρ²)`, which `constVolPot5` restores; at
  `main.tex:353`, the first term of `ξ(t)` omits the factor `t` before `(α t - ρ²)`, which
  `constVolClosedSol5` restores and `constVolReducedOde5` reflects.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2212_12476

open Manifold

/-! ### Subalgebra `{X₅, X₄ + k X₃}` (`main.tex:292-324`) -/

/-- Exponent `ψ(t)` in the `{X₅, X₄ + k X₃}` invariant ansatz (`main.tex:301-302`). -/
@[expose] noncomputable def constVolPsi4 (r ρ alpha beta f₀ k t : ℝ) : ℝ :=
  -(2 * k * beta * ρ * f₀ * Real.exp (alpha * t) + (2 * r - f₀ ^ 2) * t * alpha) /
    (2 * f₀ ^ 2 * (ρ ^ 2 + alpha * t))

lemma constVolPsi4_def (r ρ alpha beta f₀ k t : ℝ) :
    constVolPsi4 r ρ alpha beta f₀ k t =
      -(2 * k * beta * ρ * f₀ * Real.exp (alpha * t) + (2 * r - f₀ ^ 2) * t * alpha) /
        (2 * f₀ ^ 2 * (ρ ^ 2 + alpha * t)) := rfl

/-- Invariant ansatz for `{X₅, X₄ + k X₃}` (`main.tex:295-298`). -/
@[expose] noncomputable def constVolAnsatz4 (r ρ alpha beta f₀ k : ℝ) (w : ℝ → ℝ)
    (z : Fin 3 → ℝ) : ℝ :=
  Real.exp (k * z 1 * Real.exp (alpha * z 2) +
    alpha * (Real.log (z 0)) ^ 2 / (2 * f₀ ^ 2 * (ρ ^ 2 + alpha * z 2))) *
    (z 0) ^ (constVolPsi4 r ρ alpha beta f₀ k (z 2)) * w (z 2)

lemma constVolAnsatz4_def (r ρ alpha beta f₀ k : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) :
    constVolAnsatz4 r ρ alpha beta f₀ k w z =
      Real.exp (k * z 1 * Real.exp (alpha * z 2) +
        alpha * (Real.log (z 0)) ^ 2 / (2 * f₀ ^ 2 * (ρ ^ 2 + alpha * z 2))) *
        (z 0) ^ (constVolPsi4 r ρ alpha beta f₀ k (z 2)) * w (z 2) := rfl

/-- Reduced first-order ODE for `w(t)` under `{X₅, X₄ + k X₃}` (with the repaired
`+ k * f₀ ^ 3 * beta * ρ ^ 3` constant term inside the `e^{α t}` bracket; `main.tex:306-323`). -/
@[expose] noncomputable def constVolReducedOde4 (r ρ m mu alpha beta f₀ k : ℝ)
    (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  8 * f₀ ^ 2 * (ρ ^ 2 + alpha * t) ^ 2 * deriv w t +
    (4 * Real.exp (2 * alpha * t) * k ^ 2 * f₀ ^ 2 * beta ^ 2 *
      (alpha ^ 2 * t ^ 2 + ρ ^ 2 - ρ ^ 4) +
      4 * Real.exp (alpha * t) *
        (k * f₀ * alpha ^ 2 *
          (beta * f₀ ^ 2 * ρ + 2 * f₀ * alpha * m - 2 * ρ * beta * mu) * t ^ 2 +
          k * alpha * ρ ^ 2 * f₀ *
            (beta * f₀ ^ 2 * ρ + 4 * alpha * f₀ * m + 2 * beta * ρ * (r - 2 * mu)) * t +
          (2 * k * f₀ ^ 2 * alpha * m * ρ ^ 4 -
            2 * k * beta * ρ ^ 3 * f₀ * (ρ ^ 2 * (mu - r) + r) +
            k * f₀ ^ 3 * beta * ρ ^ 3)) -
      (alpha ^ 2 * (2 * r + f₀ ^ 2) ^ 2 * t ^ 2 +
        2 * alpha *
          (f₀ ^ 4 * ρ ^ 2 + 2 * f₀ ^ 2 * (2 * r * ρ ^ 2 - alpha) + 4 * r ^ 2 * ρ ^ 2) * t +
        4 * f₀ ^ 2 * ρ ^ 2 * (2 * r * ρ ^ 2 - alpha))) * w t

lemma constVolReducedOde4_def (r ρ m mu alpha beta f₀ k : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    constVolReducedOde4 r ρ m mu alpha beta f₀ k w t =
      8 * f₀ ^ 2 * (ρ ^ 2 + alpha * t) ^ 2 * deriv w t +
        (4 * Real.exp (2 * alpha * t) * k ^ 2 * f₀ ^ 2 * beta ^ 2 *
          (alpha ^ 2 * t ^ 2 + ρ ^ 2 - ρ ^ 4) +
          4 * Real.exp (alpha * t) *
            (k * f₀ * alpha ^ 2 *
              (beta * f₀ ^ 2 * ρ + 2 * f₀ * alpha * m - 2 * ρ * beta * mu) * t ^ 2 +
              k * alpha * ρ ^ 2 * f₀ *
                (beta * f₀ ^ 2 * ρ + 4 * alpha * f₀ * m +
                  2 * beta * ρ * (r - 2 * mu)) * t +
              (2 * k * f₀ ^ 2 * alpha * m * ρ ^ 4 -
                2 * k * beta * ρ ^ 3 * f₀ * (ρ ^ 2 * (mu - r) + r) +
                k * f₀ ^ 3 * beta * ρ ^ 3)) -
          (alpha ^ 2 * (2 * r + f₀ ^ 2) ^ 2 * t ^ 2 +
            2 * alpha *
              (f₀ ^ 4 * ρ ^ 2 + 2 * f₀ ^ 2 * (2 * r * ρ ^ 2 - alpha) +
                4 * r ^ 2 * ρ ^ 2) * t +
            4 * f₀ ^ 2 * ρ ^ 2 * (2 * r * ρ ^ 2 - alpha))) * w t := rfl

private noncomputable def constVolPot4 (r ρ alpha beta f₀ k : ℝ) (z : Fin 3 → ℝ) : ℝ :=
  alpha / (2 * f₀ ^ 2 * (ρ ^ 2 + alpha * z 2)) * (Real.log (z 0)) ^ 2 +
    constVolPsi4 r ρ alpha beta f₀ k (z 2) * Real.log (z 0) +
    k * Real.exp (alpha * z 2) * z 1

private lemma constVolPot4_data (r ρ alpha beta f₀ k : ℝ) {z : Fin 3 → ℝ} (hx : 0 < z 0)
    (hf₀ : f₀ ≠ 0) (hD : ρ ^ 2 + alpha * z 2 ≠ 0) :
    let P := constVolPot4 r ρ alpha beta f₀ k
    let D : ℝ := ρ ^ 2 + alpha * z 2
    let ψ : ℝ := constVolPsi4 r ρ alpha beta f₀ k (z 2)
    let dψ : ℝ := (-2 * alpha * beta * ρ * f₀ * k * Real.exp (alpha * z 2) * (D - 1) -
      (2 * r - f₀ ^ 2) * alpha * ρ ^ 2) / (2 * f₀ ^ 2 * D ^ 2)
    ContDiffAt ℝ 2 P z ∧
      spatialPartial 0 P z = (alpha * Real.log (z 0) / (f₀ ^ 2 * D) + ψ) * (z 0)⁻¹ ∧
      spatialPartial 0 (spatialPartial 0 P) z =
        (alpha / (f₀ ^ 2 * D) - alpha * Real.log (z 0) / (f₀ ^ 2 * D) - ψ) * ((z 0) ^ 2)⁻¹ ∧
      spatialPartial 1 P z = k * Real.exp (alpha * z 2) ∧
      spatialPartial 0 (spatialPartial 1 P) z = 0 ∧
      spatialPartial 1 (spatialPartial 1 P) z = 0 ∧
      spatialPartial 2 P z = alpha * k * z 1 * Real.exp (alpha * z 2) -
        alpha ^ 2 * (Real.log (z 0)) ^ 2 / (2 * f₀ ^ 2 * D ^ 2) + dψ * Real.log (z 0) := by
  intro P D ψ dψ
  set a : ℝ → ℝ := fun t ↦ alpha / (2 * f₀ ^ 2 * (ρ ^ 2 + alpha * t))
  set psi : ℝ → ℝ := constVolPsi4 r ρ alpha beta f₀ k
  have hden_ne : 2 * f₀ ^ 2 * D ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hf₀)) hD
  have hle : (2 : ℕ∞ω) ≤ ∞ := by norm_num
  have hy0 := (contDiffAt_coord 0 z).of_le hle
  have hy1 := (contDiffAt_coord 1 z).of_le hle
  have hy2 := (contDiffAt_coord 2 z).of_le hle
  have hlog_cd : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ ↦ Real.log (q 0)) z := hy0.log hx.ne'
  have hden_cd : ContDiffAt ℝ 2
      (fun q : Fin 3 → ℝ ↦ 2 * f₀ ^ 2 * (ρ ^ 2 + alpha * q 2)) z :=
    (contDiffAt_const (c := 2 * f₀ ^ 2)).mul
      ((contDiffAt_const (c := ρ ^ 2)).add ((contDiffAt_const (c := alpha)).mul hy2))
  have ha_cd : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ ↦ a (q 2)) z :=
    (contDiffAt_const (c := alpha)).div hden_cd hden_ne
  have hd_cd : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ ↦ psi (q 2)) z :=
    ((((contDiffAt_const (c := 2 * k * beta * ρ * f₀)).mul
      (((contDiffAt_const (c := alpha)).mul hy2).exp)).add
      (((contDiffAt_const (c := 2 * r - f₀ ^ 2)).mul hy2).mul
        (contDiffAt_const (c := alpha)))).neg).div hden_cd hden_ne
  have he_cd : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ ↦ k * Real.exp (alpha * q 2)) z :=
    (contDiffAt_const (c := k)).mul (((contDiffAt_const (c := alpha)).mul hy2).exp)
  have hP_eq : P = fun q ↦ a (q 2) * (Real.log (q 0)) ^ 2 +
      psi (q 2) * Real.log (q 0) + k * Real.exp (alpha * q 2) * q 1 := rfl
  have hcd : ContDiffAt ℝ 2 P z := by
    rw [hP_eq]
    exact ((ha_cd.mul (hlog_cd.pow 2)).add (hd_cd.mul hlog_cd)).add (he_cd.mul hy1)
  have hU : IsOpen {q : Fin 3 → ℝ | 0 < q 0} := isOpen_lt continuous_const (continuous_apply 0)
  have hdu0 : ∀ q ∈ {q : Fin 3 → ℝ | 0 < q 0},
      HasSpatialDerivAt 0 P ((2 * a (q 2) * Real.log (q 0) + psi (q 2)) * (q 0)⁻¹) q := by
    intro q hq
    have hlog := (hasSpatialDerivAt_coord_self 0 q).log hq.ne'
    have h1 := (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun v : Fin 3 → ℝ ↦ a (v 2))
      fun τ ↦ by simp).mul (hlog.pow 2)
    have h2 := (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun v : Fin 3 → ℝ ↦ psi (v 2))
      fun τ ↦ by simp).mul hlog
    have h3 : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦ k * Real.exp (alpha * v 2) * v 1) 0 q :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    exact ((h1.add h2).add h3).congr_deriv (by simp [div_eq_mul_inv]; ring)
  have h0 : spatialPartial 0 P z = (alpha * Real.log (z 0) / (f₀ ^ 2 * D) + ψ) * (z 0)⁻¹ := by
    rw [(hdu0 z hx).spatialPartial_eq]
    dsimp [a, psi, D, ψ]; field_simp [hx.ne', hf₀, hD]
  have h00 : spatialPartial 0 (spatialPartial 0 P) z =
      (alpha / (f₀ ^ 2 * D) - alpha * Real.log (z 0) / (f₀ ^ 2 * D) - ψ) * ((z 0) ^ 2)⁻¹ := by
    have hlog := (hasSpatialDerivAt_coord_self 0 z).log hx.ne'
    have hnum := ((hasSpatialDerivAt_const_of_indep (i := 0)
      (u := fun v : Fin 3 → ℝ ↦ 2 * a (v 2)) fun τ ↦ by simp).mul hlog).add
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun v : Fin 3 → ℝ ↦ psi (v 2))
        fun τ ↦ by simp)
    have hnum' : HasSpatialDerivAt 0
        (fun v : Fin 3 → ℝ ↦ 2 * a (v 2) * Real.log (v 0) + psi (v 2))
        (2 * a (z 2) * (z 0)⁻¹) z :=
      hnum.congr_deriv (by simp [div_eq_mul_inv])
    have hinv : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦ (v 0)⁻¹) (-(z 0 ^ 2)⁻¹ * 1) z :=
      (hasSpatialDerivAt_coord_self 0 z).comp_real (hasDerivAt_inv hx.ne')
    have hfull : HasSpatialDerivAt 0
        (fun w : Fin 3 → ℝ ↦ (2 * a (w 2) * Real.log (w 0) + psi (w 2)) * (w 0)⁻¹)
        ((alpha / (f₀ ^ 2 * D) - alpha * Real.log (z 0) / (f₀ ^ 2 * D) - ψ) *
          ((z 0) ^ 2)⁻¹) z :=
      (hnum'.mul hinv).congr_deriv (by dsimp [a, psi, D, ψ]; field_simp [hx.ne', hf₀, hD]; ring)
    exact spatialPartial_eq_of_forall_mem hU hx hdu0 (by
      simpa only [mul_assoc] using hfull)
  have hdu1 : ∀ q : Fin 3 → ℝ, HasSpatialDerivAt 1 P (k * Real.exp (alpha * q 2)) q := fun q ↦ by
    have h1 : HasSpatialDerivAt 1 (fun v : Fin 3 → ℝ ↦
        a (v 2) * (Real.log (v 0)) ^ 2 + psi (v 2) * Real.log (v 0)) 0 q :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have h2 := (hasSpatialDerivAt_const_of_indep (i := 1)
      (u := fun v : Fin 3 → ℝ ↦ k * Real.exp (alpha * v 2)) fun τ ↦ by simp).mul
      (hasSpatialDerivAt_coord_self 1 q)
    exact (h1.add h2).congr_deriv (by ring)
  have h2 : spatialPartial 2 P z = alpha * k * z 1 * Real.exp (alpha * z 2) -
      alpha ^ 2 * (Real.log (z 0)) ^ 2 / (2 * f₀ ^ 2 * D ^ 2) + dψ * Real.log (z 0) := by
    have hden_d : HasDerivAt (fun t : ℝ ↦ 2 * f₀ ^ 2 * (ρ ^ 2 + alpha * t))
        (2 * f₀ ^ 2 * alpha) (z 2) :=
      ((((hasDerivAt_id' (z 2)).const_mul alpha).const_add (ρ ^ 2)).const_mul
        (2 * f₀ ^ 2)).congr_deriv (by ring)
    have ha_d : HasDerivAt a (-alpha ^ 2 / (2 * f₀ ^ 2 * D ^ 2)) (z 2) :=
      ((hasDerivAt_const (z 2) alpha).div hden_d hden_ne).congr_deriv
        (by dsimp [D]; field_simp [hf₀, hD]; ring)
    have hd_d : HasDerivAt psi dψ (z 2) := by
      have hnum := (((((hasDerivAt_id' (z 2)).const_mul alpha).exp.const_mul
        (2 * k * beta * ρ * f₀)).fun_add
        (((hasDerivAt_id' (z 2)).const_mul (2 * r - f₀ ^ 2)).mul_const alpha)).fun_neg)
      have hpsi : psi = fun t ↦ -(2 * k * beta * ρ * f₀ * Real.exp (alpha * t) +
          (2 * r - f₀ ^ 2) * t * alpha) / (2 * f₀ ^ 2 * (ρ ^ 2 + alpha * t)) := rfl
      rw [hpsi]
      exact (hnum.div hden_d hden_ne).congr_deriv (by dsimp [dψ, D]; field_simp [hf₀, hD]; ring)
    have he_d : HasDerivAt (fun t : ℝ ↦ k * Real.exp (alpha * t))
        (alpha * k * Real.exp (alpha * z 2)) (z 2) :=
      ((((hasDerivAt_id' (z 2)).const_mul alpha).exp).const_mul k).congr_deriv (by ring)
    have hx2 : HasSpatialDerivAt 2 (fun v : Fin 3 → ℝ ↦ Real.log (v 0)) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have h1 := ((hasSpatialDerivAt_coord_self 2 z).comp_real ha_d).mul (hx2.pow 2)
    have h2' := ((hasSpatialDerivAt_coord_self 2 z).comp_real hd_d).mul hx2
    have h3 := ((hasSpatialDerivAt_coord_self 2 z).comp_real he_d).mul
      (hasSpatialDerivAt_coord_ne (i := 2) 1 (by decide) z)
    exact (((h1.add h2').add h3).congr_deriv (by ring)).spatialPartial_eq
  exact ⟨hcd, h0, h00, (hdu1 z).spatialPartial_eq,
    spatialPartial_eq_of_forall_mem isOpen_univ (Set.mem_univ z) (fun q _ ↦ hdu1 q)
      (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp),
    spatialPartial_eq_of_forall_mem isOpen_univ (Set.mem_univ z) (fun q _ ↦ hdu1 q)
      (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp),
    h2⟩

private lemma constVolAnsatz4_eventuallyEq (r ρ alpha beta f₀ k : ℝ) (w : ℝ → ℝ)
    {z : Fin 3 → ℝ} (hx : 0 < z 0) :
    constVolAnsatz4 r ρ alpha beta f₀ k w =ᶠ[𝓝 z]
      fun y ↦ Real.exp (constVolPot4 r ρ alpha beta f₀ k y) * w (y 2) := by
  refine (eventually_pos_coord0 hx).mono fun y hy ↦ ?_
  rw [constVolAnsatz4_def, Real.rpow_def_of_pos hy, ← Real.exp_add]
  dsimp only [constVolPot4]
  ring_nf

/-- Subalgebra `{X₅, X₄ + k X₃}` invariance of `constVolAnsatz4`. -/
theorem constVolAnsatz4_invariant (r ρ alpha beta f₀ k : ℝ) {w : ℝ → ℝ} {z : Fin 3 → ℝ}
    (hx : 0 < z 0) (hf₀ : f₀ ≠ 0) (hD : ρ ^ 2 + alpha * z 2 ≠ 0)
    (hw : DifferentiableAt ℝ w (z 2)) :
    (bsmConstX5 r ρ alpha beta f₀).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - constVolAnsatz4 r ρ alpha beta f₀ k w q.1) z
        (constVolAnsatz4 r ρ alpha beta f₀ k w z) = 0 ∧
      (bsmConstX4 alpha + k • bsmX3).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - constVolAnsatz4 r ρ alpha beta f₀ k w q.1) z
        (constVolAnsatz4 r ρ alpha beta f₀ k w z) = 0 := by
  have hev := constVolAnsatz4_eventuallyEq r ρ alpha beta f₀ k w hx
  obtain ⟨hP, hP0, _, hP1, _, _, _⟩ := constVolPot4_data r ρ alpha beta f₀ k hx hf₀ hD
  obtain ⟨h0, _, h1, _, _, _⟩ := spatialPartial_exp_mul_time hP hw
  have hΨ : DifferentiableAt ℝ
      (fun y ↦ Real.exp (constVolPot4 r ρ alpha beta f₀ k y) * w (y 2)) z :=
    ((hP.differentiableAt (by norm_num)).exp).mul (hw.comp z (diffAt_coord 2 z))
  constructor
  · rw [actionBase_sub_graph_congr_nhds hev hΨ, actionBase_sub_graph hΨ]
    simp only [bsmConstX5_eta, bsmConstX5_xi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, h0, h1, hP0, hP1, constVolPsi4_def]
    field_simp [hx.ne', hf₀, hD]; ring
  · rw [actionBase_sub_graph_congr_nhds hev hΨ]
    exact actionBase_X4k_exp_mul_time alpha k hP hw hP1

/-- Exact PDE-to-ODE equivalence for subalgebra `{X₅, X₄ + k X₃}` (with repaired constant term
`+ k * f₀ ^ 3 * beta * ρ ^ 3` in place of `- 1` at `main.tex:314`). -/
theorem bsmPde_constVolAnsatz4_iff (r ρ m mu alpha beta f₀ k : ℝ) {w : ℝ → ℝ}
    {z : Fin 3 → ℝ} (hx : 0 < z 0) (hf₀ : f₀ ≠ 0) (hD : ρ ^ 2 + alpha * z 2 ≠ 0)
    (hw : DifferentiableAt ℝ w (z 2)) :
    bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)
        (jet3Ext (constVolAnsatz4 r ρ alpha beta f₀ k w) z) = 0 ↔
      constVolReducedOde4 r ρ m mu alpha beta f₀ k w (z 2) = 0 := by
  obtain ⟨hP, hP0, hP00, hP1, hP01, hP11, hP2⟩ := constVolPot4_data r ρ alpha beta f₀ k hx hf₀ hD
  rw [jet3Ext_congr_nhds (constVolAnsatz4_eventuallyEq r ρ alpha beta f₀ k w hx),
    bsmPde_exp_mul_time_of_partials r ρ m mu alpha beta f₀ hP hw hP0 hP00 hP1 hP01 hP11 hP2]
  have hexp2 : Real.exp (2 * alpha * z 2) = (Real.exp (alpha * z 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  refine iff_zero_of_mul_eq_mul (a := 8 * f₀ ^ 2 * (ρ ^ 2 + alpha * z 2) ^ 2) (by positivity)
    (c := Real.exp (constVolPot4 r ρ alpha beta f₀ k z)) (Real.exp_ne_zero _) ?_
  rw [constVolReducedOde4_def, constVolPsi4_def, hexp2]
  field_simp [hx.ne', hf₀, hD]; ring

/-! ### Subalgebra `{X₅, X₆}` (`main.tex:328-355`) -/

/-- Joint `{X₅, X₆}`-invariant exponent potential `S(x, y, t)` (`main.tex:337-345`, restoring the
`2 β² f₀² (α t - ρ²)` denominator on `φ`). -/
@[expose] noncomputable def constVolPot5 (r ρ m mu alpha beta f₀ : ℝ) (z : Fin 3 → ℝ) : ℝ :=
  (alpha * beta ^ 2 * (Real.log (z 0)) ^ 2 -
      4 * alpha * beta * f₀ * ρ * Real.log (z 0) * z 1 +
      2 * alpha * f₀ ^ 2 * (ρ ^ 2 + alpha * z 2) * (z 1) ^ 2 +
      (alpha * beta * z 2 * (f₀ ^ 2 - 2 * r) + 4 * alpha * f₀ * ρ * m +
        4 * beta * ρ ^ 2 * (r - mu)) * beta * Real.log (z 0) -
      2 * f₀ * (2 * (ρ ^ 2 + alpha * z 2) * (alpha * f₀ * m + beta * ρ * (r - mu)) +
        alpha * beta * ρ * z 2 * (f₀ ^ 2 - 2 * r)) * z 1) /
    (2 * beta ^ 2 * f₀ ^ 2 * (alpha * z 2 - ρ ^ 2))

lemma constVolPot5_def (r ρ m mu alpha beta f₀ : ℝ) (z : Fin 3 → ℝ) :
    constVolPot5 r ρ m mu alpha beta f₀ z =
      (alpha * beta ^ 2 * (Real.log (z 0)) ^ 2 -
          4 * alpha * beta * f₀ * ρ * Real.log (z 0) * z 1 +
          2 * alpha * f₀ ^ 2 * (ρ ^ 2 + alpha * z 2) * (z 1) ^ 2 +
          (alpha * beta * z 2 * (f₀ ^ 2 - 2 * r) + 4 * alpha * f₀ * ρ * m +
            4 * beta * ρ ^ 2 * (r - mu)) * beta * Real.log (z 0) -
          2 * f₀ * (2 * (ρ ^ 2 + alpha * z 2) * (alpha * f₀ * m + beta * ρ * (r - mu)) +
            alpha * beta * ρ * z 2 * (f₀ ^ 2 - 2 * r)) * z 1) /
        (2 * beta ^ 2 * f₀ ^ 2 * (alpha * z 2 - ρ ^ 2)) := rfl

/-- Invariant ansatz `u(x, y, t) = exp(S(x, y, t)) w(t)` for subalgebra `{X₅, X₆}`
(`main.tex:331`). -/
@[expose] noncomputable def constVolAnsatz5 (r ρ m mu alpha beta f₀ : ℝ) (w : ℝ → ℝ)
    (z : Fin 3 → ℝ) : ℝ :=
  Real.exp (constVolPot5 r ρ m mu alpha beta f₀ z) * w (z 2)

lemma constVolAnsatz5_def (r ρ m mu alpha beta f₀ : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) :
    constVolAnsatz5 r ρ m mu alpha beta f₀ w z =
      Real.exp (constVolPot5 r ρ m mu alpha beta f₀ z) * w (z 2) := rfl

/-- Reduced first-order ODE for `w(t)` under `{X₅, X₆}` (including the `- β² (α t - ρ²)² M`
term corresponding to the missing `t` factor in `ξ(t)` at `main.tex:353`). -/
@[expose] noncomputable def constVolReducedOde5 (r ρ m mu alpha beta f₀ : ℝ)
    (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  8 * beta ^ 2 * f₀ ^ 2 * (alpha * t - ρ ^ 2) ^ 2 * deriv w t +
    (4 * alpha * beta ^ 2 * f₀ ^ 2 * (alpha * t - ρ ^ 2) +
      ρ ^ 2 * (beta * ρ * (f₀ ^ 2 - 4 * mu + 2 * r) + 4 * alpha * f₀ * m) ^ 2 -
      beta ^ 2 * (alpha * t - ρ ^ 2) ^ 2 * ((2 * r + f₀ ^ 2) ^ 2 - 8 * f₀ ^ 2 * alpha)) * w t

lemma constVolReducedOde5_def (r ρ m mu alpha beta f₀ : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    constVolReducedOde5 r ρ m mu alpha beta f₀ w t =
      8 * beta ^ 2 * f₀ ^ 2 * (alpha * t - ρ ^ 2) ^ 2 * deriv w t +
        (4 * alpha * beta ^ 2 * f₀ ^ 2 * (alpha * t - ρ ^ 2) +
          ρ ^ 2 * (beta * ρ * (f₀ ^ 2 - 4 * mu + 2 * r) + 4 * alpha * f₀ * m) ^ 2 -
          beta ^ 2 * (alpha * t - ρ ^ 2) ^ 2 *
            ((2 * r + f₀ ^ 2) ^ 2 - 8 * f₀ ^ 2 * alpha)) * w t := rfl

/-- Exact closed-form solution `w(t)` for `{X₅, X₆}` (`main.tex:348-354`, restoring the missing
factor `t` before `(α t - ρ²)` in `ξ(t)` at `main.tex:353`). -/
@[expose] noncomputable def constVolClosedSol5 (r ρ m mu alpha beta f₀ C t : ℝ) : ℝ :=
  let ξ := (1 / 8 : ℝ) *
    (alpha * beta ^ 2 * t * (alpha * t - ρ ^ 2) * ((2 * r + f₀ ^ 2) ^ 2 - 8 * f₀ ^ 2 * alpha) +
      ρ ^ 2 * (beta * ρ * (f₀ ^ 2 - 4 * mu + 2 * r) + 4 * alpha * f₀ * m) ^ 2)
  C * Real.exp (ξ / (alpha * beta ^ 2 * f₀ ^ 2 * (alpha * t - ρ ^ 2))) /
    Real.sqrt (alpha * t - ρ ^ 2)

lemma constVolClosedSol5_def (r ρ m mu alpha beta f₀ C t : ℝ) :
    constVolClosedSol5 r ρ m mu alpha beta f₀ C t =
      C * Real.exp (((1 / 8 : ℝ) *
        (alpha * beta ^ 2 * t * (alpha * t - ρ ^ 2) *
            ((2 * r + f₀ ^ 2) ^ 2 - 8 * f₀ ^ 2 * alpha) +
          ρ ^ 2 *
            (beta * ρ * (f₀ ^ 2 - 4 * mu + 2 * r) + 4 * alpha * f₀ * m) ^ 2)) /
        (alpha * beta ^ 2 * f₀ ^ 2 * (alpha * t - ρ ^ 2))) /
        Real.sqrt (alpha * t - ρ ^ 2) := rfl

private lemma constVolPot5_data (r ρ m mu alpha beta f₀ : ℝ) {z : Fin 3 → ℝ} (hx : 0 < z 0)
    (hbeta : beta ≠ 0) (hf₀ : f₀ ≠ 0) (hΔ : alpha * z 2 - ρ ^ 2 ≠ 0) :
    let P := constVolPot5 r ρ m mu alpha beta f₀
    let Δ := alpha * z 2 - ρ ^ 2
    let sx : ℝ := (2 * alpha * beta * Real.log (z 0) + 4 * alpha * f₀ * ρ * (m - z 1) +
      alpha * beta * z 2 * (f₀ ^ 2 - 2 * r) + 4 * beta * ρ ^ 2 * (r - mu)) /
      (2 * beta * f₀ ^ 2 * Δ)
    let sy : ℝ := (-2 * alpha * beta * ρ * Real.log (z 0) -
      2 * (ρ ^ 2 + alpha * z 2) * (alpha * f₀ * (m - z 1) + beta * ρ * (r - mu)) -
      alpha * beta * ρ * z 2 * (f₀ ^ 2 - 2 * r)) / (beta ^ 2 * f₀ * Δ)
    ContDiffAt ℝ 2 P z ∧
      spatialPartial 0 P z = sx * (z 0)⁻¹ ∧
      spatialPartial 0 (spatialPartial 0 P) z =
        (alpha / (f₀ ^ 2 * Δ) - sx) * ((z 0) ^ 2)⁻¹ ∧
      spatialPartial 1 P z = sy ∧
      spatialPartial 0 (spatialPartial 1 P) z =
        (-2 * alpha * ρ / (beta * f₀ * Δ)) * (z 0)⁻¹ ∧
      spatialPartial 1 (spatialPartial 1 P) z =
        2 * alpha * (ρ ^ 2 + alpha * z 2) / (beta ^ 2 * Δ) ∧
      spatialPartial 2 P z =
        (-alpha ^ 2 / (2 * f₀ ^ 2 * Δ ^ 2)) * (Real.log (z 0)) ^ 2 +
          (2 * alpha ^ 2 * ρ / (beta * f₀ * Δ ^ 2)) * Real.log (z 0) * z 1 +
          (-2 * alpha ^ 2 * ρ ^ 2 / (beta ^ 2 * Δ ^ 2)) * (z 1) ^ 2 +
          ((-alpha * beta * ρ ^ 2 * (f₀ ^ 2 - 2 * r) -
              4 * alpha ^ 2 * f₀ * ρ * m - 4 * alpha * beta * ρ ^ 2 * (r - mu)) /
            (2 * beta * f₀ ^ 2 * Δ ^ 2)) * Real.log (z 0) +
          ((4 * alpha * ρ ^ 2 * (alpha * f₀ * m + beta * ρ * (r - mu)) +
              alpha * beta * ρ ^ 3 * (f₀ ^ 2 - 2 * r)) /
            (beta ^ 2 * f₀ * Δ ^ 2)) * z 1 := by
  intro P Δ sx sy
  set num : (Fin 3 → ℝ) → ℝ := fun q ↦
    alpha * beta ^ 2 * (Real.log (q 0)) ^ 2 -
      4 * alpha * beta * f₀ * ρ * Real.log (q 0) * q 1 +
      2 * alpha * f₀ ^ 2 * (ρ ^ 2 + alpha * q 2) * (q 1) ^ 2 +
      (alpha * beta * q 2 * (f₀ ^ 2 - 2 * r) + 4 * alpha * f₀ * ρ * m +
        4 * beta * ρ ^ 2 * (r - mu)) * beta * Real.log (q 0) -
      2 * f₀ * (2 * (ρ ^ 2 + alpha * q 2) * (alpha * f₀ * m + beta * ρ * (r - mu)) +
        alpha * beta * ρ * q 2 * (f₀ ^ 2 - 2 * r)) * q 1
  set den : (Fin 3 → ℝ) → ℝ := fun q ↦ 2 * beta ^ 2 * f₀ ^ 2 * (alpha * q 2 - ρ ^ 2)
  have hP_eq : P = fun q ↦ num q / den q := rfl
  have hden_ne : den z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hbeta))
      (pow_ne_zero 2 hf₀)) hΔ
  have hle : (2 : ℕ∞ω) ≤ ∞ := by norm_num
  have hy0 := (contDiffAt_coord 0 z).of_le hle
  have hy1 := (contDiffAt_coord 1 z).of_le hle
  have hy2 := (contDiffAt_coord 2 z).of_le hle
  have hlog_cd : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ ↦ Real.log (q 0)) z := hy0.log hx.ne'
  have hnum_cd : ContDiffAt ℝ 2 num z :=
    ((((contDiffAt_const.mul (hlog_cd.pow 2)).sub
      ((contDiffAt_const.mul hlog_cd).mul hy1)).add
      ((contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_const.mul hy2))).mul
        (hy1.pow 2))).add
      ((((((contDiffAt_const.mul hy2).mul contDiffAt_const).add contDiffAt_const).add
        contDiffAt_const).mul contDiffAt_const).mul hlog_cd)).sub
      ((contDiffAt_const.mul (((contDiffAt_const.mul
        (contDiffAt_const.add (contDiffAt_const.mul hy2))).mul contDiffAt_const).add
        ((contDiffAt_const.mul hy2).mul contDiffAt_const))).mul hy1)
  have hden_cd : ContDiffAt ℝ 2 den z :=
    contDiffAt_const.mul ((contDiffAt_const.mul hy2).sub contDiffAt_const)
  have hcd : ContDiffAt ℝ 2 P z := by rw [hP_eq]; exact hnum_cd.div hden_cd hden_ne
  set U : Set (Fin 3 → ℝ) := {q | 0 < q 0 ∧ alpha * q 2 - ρ ^ 2 ≠ 0}
  have hU : IsOpen U := (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_ne.preimage ((continuous_const.mul (continuous_apply 2)).sub continuous_const))
  have hzU : z ∈ U := ⟨hx, hΔ⟩
  set sxFn : (Fin 3 → ℝ) → ℝ := fun q ↦
    (2 * alpha * beta * Real.log (q 0) + 4 * alpha * f₀ * ρ * (m - q 1) +
      alpha * beta * q 2 * (f₀ ^ 2 - 2 * r) + 4 * beta * ρ ^ 2 * (r - mu)) /
      (2 * beta * f₀ ^ 2 * (alpha * q 2 - ρ ^ 2))
  set syFn : (Fin 3 → ℝ) → ℝ := fun q ↦
    (-2 * alpha * beta * ρ * Real.log (q 0) -
      2 * (ρ ^ 2 + alpha * q 2) * (alpha * f₀ * (m - q 1) + beta * ρ * (r - mu)) -
      alpha * beta * ρ * q 2 * (f₀ ^ 2 - 2 * r)) / (beta ^ 2 * f₀ * (alpha * q 2 - ρ ^ 2))
  have hdu0 : ∀ q ∈ U, HasSpatialDerivAt 0 P (sxFn q * (q 0)⁻¹) q := by
    intro q hq
    have hq_den : den q ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hbeta))
        (pow_ne_zero 2 hf₀)) hq.2
    have hlog := (hasSpatialDerivAt_coord_self 0 q).log hq.1.ne'
    have hy1_0 : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦ v 1) 0 q :=
      hasSpatialDerivAt_coord_ne 1 (by decide) q
    have h1 := (hlog.pow 2).const_mul (alpha * beta ^ 2)
    have h2 := ((hlog.const_mul (4 * alpha * beta * f₀ * ρ)).mul hy1_0)
    have h3 : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦
        2 * alpha * f₀ ^ 2 * (ρ ^ 2 + alpha * v 2) * (v 1) ^ 2) 0 q :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have h4 := (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun v : Fin 3 → ℝ ↦
        (alpha * beta * v 2 * (f₀ ^ 2 - 2 * r) + 4 * alpha * f₀ * ρ * m +
          4 * beta * ρ ^ 2 * (r - mu)) * beta) fun τ ↦ by simp).mul hlog
    have h5 : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦
        2 * f₀ * (2 * (ρ ^ 2 + alpha * v 2) * (alpha * f₀ * m + beta * ρ * (r - mu)) +
          alpha * beta * ρ * v 2 * (f₀ ^ 2 - 2 * r)) * v 1) 0 q :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have hden0 : HasSpatialDerivAt 0 den 0 q :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp [den]
    rw [hP_eq]
    refine (((((h1.sub h2).add h3).add h4).sub h5).div hden0 hq_den).congr_deriv ?_
    dsimp [sxFn, den]; field_simp [hq.1.ne', hbeta, hf₀, hq.2]; ring
  have h00 : spatialPartial 0 (spatialPartial 0 P) z =
      (alpha / (f₀ ^ 2 * Δ) - sx) * ((z 0) ^ 2)⁻¹ := by
    have hlog := (hasSpatialDerivAt_coord_self 0 z).log hx.ne'
    have hsx0 : HasSpatialDerivAt 0 sxFn (alpha / (f₀ ^ 2 * Δ) * (z 0)⁻¹) z := by
      have hnum0 := (((hlog.const_mul (2 * alpha * beta)).add
        (hasSpatialDerivAt_const_of_indep (i := 0)
          (u := fun v : Fin 3 → ℝ ↦ 4 * alpha * f₀ * ρ * (m - v 1)) fun τ ↦ by simp)).add
        (hasSpatialDerivAt_const_of_indep (i := 0)
          (u := fun v : Fin 3 → ℝ ↦ alpha * beta * v 2 * (f₀ ^ 2 - 2 * r))
          fun τ ↦ by simp)).add
        (hasSpatialDerivAt_const 0 (4 * beta * ρ ^ 2 * (r - mu)) z)
      have hden0 : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦
          2 * beta * f₀ ^ 2 * (alpha * v 2 - ρ ^ 2)) 0 z :=
        hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
      have hd_ne : 2 * beta * f₀ ^ 2 * Δ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hbeta) (pow_ne_zero 2 hf₀)) hΔ
      exact (hnum0.div hden0 hd_ne).congr_deriv
        (by dsimp [Δ]; field_simp [hx.ne', hbeta, hf₀, hΔ]; ring)
    have hinv : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦ (v 0)⁻¹) (-(z 0 ^ 2)⁻¹ * 1) z :=
      (hasSpatialDerivAt_coord_self 0 z).comp_real (hasDerivAt_inv hx.ne')
    exact spatialPartial_eq_of_forall_mem hU hzU hdu0
      ((hsx0.mul hinv).congr_deriv (by
        show alpha / (f₀ ^ 2 * Δ) * (z 0)⁻¹ * (z 0)⁻¹ + sxFn z * (-(z 0 ^ 2)⁻¹ * 1) =
          (alpha / (f₀ ^ 2 * Δ) - sx) * ((z 0) ^ 2)⁻¹
        dsimp [sxFn, sx, Δ]; field_simp [hx.ne', hbeta, hf₀, hΔ]; ring))
  have hdu1 : ∀ q ∈ U, HasSpatialDerivAt 1 P (syFn q) q := by
    intro q hq
    have hq_den : den q ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hbeta))
        (pow_ne_zero 2 hf₀)) hq.2
    have hy1 := hasSpatialDerivAt_coord_self 1 q
    have h1 : HasSpatialDerivAt 1 (fun v : Fin 3 → ℝ ↦
        alpha * beta ^ 2 * (Real.log (v 0)) ^ 2) 0 q :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have h2 := (hasSpatialDerivAt_const_of_indep (i := 1) (u := fun v : Fin 3 → ℝ ↦
        4 * alpha * beta * f₀ * ρ * Real.log (v 0)) fun τ ↦ by simp).mul hy1
    have h3 := (hasSpatialDerivAt_const_of_indep (i := 1) (u := fun v : Fin 3 → ℝ ↦
        2 * alpha * f₀ ^ 2 * (ρ ^ 2 + alpha * v 2)) fun τ ↦ by simp).mul (hy1.pow 2)
    have h4 : HasSpatialDerivAt 1 (fun v : Fin 3 → ℝ ↦
        (alpha * beta * v 2 * (f₀ ^ 2 - 2 * r) + 4 * alpha * f₀ * ρ * m +
          4 * beta * ρ ^ 2 * (r - mu)) * beta * Real.log (v 0)) 0 q :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have h5 := (hasSpatialDerivAt_const_of_indep (i := 1) (u := fun v : Fin 3 → ℝ ↦
        2 * f₀ * (2 * (ρ ^ 2 + alpha * v 2) * (alpha * f₀ * m + beta * ρ * (r - mu)) +
          alpha * beta * ρ * v 2 * (f₀ ^ 2 - 2 * r))) fun τ ↦ by simp).mul hy1
    have hden1 : HasSpatialDerivAt 1 den 0 q :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp [den]
    rw [hP_eq]
    exact (((((h1.sub h2).add h3).add h4).sub h5).div hden1 hq_den).congr_deriv (by
      simp only [syFn, den, Nat.cast_ofNat, mul_one, zero_sub, add_zero, mul_zero, sub_zero]
      field_simp [hbeta, hf₀, hq.2]; ring)
  have hd_sy_ne : beta ^ 2 * f₀ * Δ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hbeta) hf₀) hΔ
  have h01 : spatialPartial 0 (spatialPartial 1 P) z =
      (-2 * alpha * ρ / (beta * f₀ * Δ)) * (z 0)⁻¹ := by
    have hlog := (hasSpatialDerivAt_coord_self 0 z).log hx.ne'
    have hnum0 := ((hlog.const_mul (-2 * alpha * beta * ρ)).sub
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun v : Fin 3 → ℝ ↦
        2 * (ρ ^ 2 + alpha * v 2) * (alpha * f₀ * (m - v 1) + beta * ρ * (r - mu)))
        fun τ ↦ by simp)).sub
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun v : Fin 3 → ℝ ↦
        alpha * beta * ρ * v 2 * (f₀ ^ 2 - 2 * r)) fun τ ↦ by simp)
    have hden0 : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦
        beta ^ 2 * f₀ * (alpha * v 2 - ρ ^ 2)) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    exact spatialPartial_eq_of_forall_mem hU hzU hdu1
      ((hnum0.div hden0 hd_sy_ne).congr_deriv
        (by dsimp [Δ]; field_simp [hx.ne', hbeta, hf₀, hΔ]; ring))
  have h11 : spatialPartial 1 (spatialPartial 1 P) z =
      2 * alpha * (ρ ^ 2 + alpha * z 2) / (beta ^ 2 * Δ) := by
    have hy1 := hasSpatialDerivAt_coord_self 1 z
    have hlin := ((hasSpatialDerivAt_const 1 m z).sub hy1).const_mul (alpha * f₀)
    have hmid := (hasSpatialDerivAt_const_of_indep (i := 1) (u := fun v : Fin 3 → ℝ ↦
        2 * (ρ ^ 2 + alpha * v 2)) fun τ ↦ by simp).mul
      (hlin.add (hasSpatialDerivAt_const 1 (beta * ρ * (r - mu)) z))
    have hnum1 := ((hasSpatialDerivAt_const_of_indep (i := 1) (u := fun v : Fin 3 → ℝ ↦
        -2 * alpha * beta * ρ * Real.log (v 0)) fun τ ↦ by simp).sub hmid).sub
      (hasSpatialDerivAt_const_of_indep (i := 1) (u := fun v : Fin 3 → ℝ ↦
        alpha * beta * ρ * v 2 * (f₀ ^ 2 - 2 * r)) fun τ ↦ by simp)
    have hden1 : HasSpatialDerivAt 1 (fun v : Fin 3 → ℝ ↦
        beta ^ 2 * f₀ * (alpha * v 2 - ρ ^ 2)) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    exact spatialPartial_eq_of_forall_mem hU hzU hdu1
      ((hnum1.div hden1 hd_sy_ne).congr_deriv
        (by dsimp [Δ]; field_simp [hbeta, hf₀, hΔ]; ring))
  have h2 : spatialPartial 2 P z =
      (-alpha ^ 2 / (2 * f₀ ^ 2 * Δ ^ 2)) * (Real.log (z 0)) ^ 2 +
        (2 * alpha ^ 2 * ρ / (beta * f₀ * Δ ^ 2)) * Real.log (z 0) * z 1 +
        (-2 * alpha ^ 2 * ρ ^ 2 / (beta ^ 2 * Δ ^ 2)) * (z 1) ^ 2 +
        ((-alpha * beta * ρ ^ 2 * (f₀ ^ 2 - 2 * r) -
            4 * alpha ^ 2 * f₀ * ρ * m - 4 * alpha * beta * ρ ^ 2 * (r - mu)) /
          (2 * beta * f₀ ^ 2 * Δ ^ 2)) * Real.log (z 0) +
        ((4 * alpha * ρ ^ 2 * (alpha * f₀ * m + beta * ρ * (r - mu)) +
            alpha * beta * ρ ^ 3 * (f₀ ^ 2 - 2 * r)) /
          (beta ^ 2 * f₀ * Δ ^ 2)) * z 1 := by
    have ht := hasSpatialDerivAt_coord_self 2 z
    have hx2 : HasSpatialDerivAt 2 (fun v : Fin 3 → ℝ ↦ Real.log (v 0)) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have hy2 := hasSpatialDerivAt_coord_ne (i := 2) 1 (by decide) z
    have h1 : HasSpatialDerivAt 2 (fun v : Fin 3 → ℝ ↦
        alpha * beta ^ 2 * (Real.log (v 0)) ^ 2) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have h2' : HasSpatialDerivAt 2 (fun v : Fin 3 → ℝ ↦
        4 * alpha * beta * f₀ * ρ * Real.log (v 0) * v 1) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have h3 := (((hasSpatialDerivAt_const 2 (ρ ^ 2) z).add (ht.const_mul alpha)).const_mul
      (2 * alpha * f₀ ^ 2)).mul (hy2.pow 2)
    have h4 := ((((((ht.const_mul (alpha * beta)).mul
      (hasSpatialDerivAt_const 2 (f₀ ^ 2 - 2 * r) z)).add
      (hasSpatialDerivAt_const 2 (4 * alpha * f₀ * ρ * m) z)).add
      (hasSpatialDerivAt_const 2 (4 * beta * ρ ^ 2 * (r - mu)) z)).mul
      (hasSpatialDerivAt_const 2 beta z)).mul hx2)
    have h5 := (((((hasSpatialDerivAt_const 2 (ρ ^ 2) z).add (ht.const_mul alpha)).const_mul
      2).mul (hasSpatialDerivAt_const 2 (alpha * f₀ * m + beta * ρ * (r - mu)) z)).add
      ((ht.const_mul (alpha * beta * ρ)).mul
        (hasSpatialDerivAt_const 2 (f₀ ^ 2 - 2 * r) z))).const_mul (2 * f₀) |>.mul hy2
    have hden2 := (((ht.const_mul alpha).sub
      (hasSpatialDerivAt_const 2 (ρ ^ 2) z)).const_mul (2 * beta ^ 2 * f₀ ^ 2))
    rw [hP_eq]
    exact ((((((h1.sub h2').add h3).add h4).sub h5).div hden2 hden_ne).congr_deriv (by
      dsimp [den, Δ]; field_simp [hbeta, hf₀, hΔ]; ring)).spatialPartial_eq
  exact ⟨hcd, (hdu0 z hzU).spatialPartial_eq, h00, (hdu1 z hzU).spatialPartial_eq, h01, h11, h2⟩

/-- Subalgebra `{X₅, X₆}` invariance of `constVolAnsatz5`. -/
theorem constVolAnsatz5_invariant (r ρ m mu alpha beta f₀ : ℝ) {w : ℝ → ℝ} {z : Fin 3 → ℝ}
    (hx : 0 < z 0) (hbeta : beta ≠ 0) (hf₀ : f₀ ≠ 0) (hΔ : alpha * z 2 - ρ ^ 2 ≠ 0)
    (hw : DifferentiableAt ℝ w (z 2)) :
    (bsmConstX5 r ρ alpha beta f₀).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - constVolAnsatz5 r ρ m mu alpha beta f₀ w q.1) z
        (constVolAnsatz5 r ρ m mu alpha beta f₀ w z) = 0 ∧
      (bsmConstX6 r ρ m mu alpha beta f₀).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - constVolAnsatz5 r ρ m mu alpha beta f₀ w q.1) z
        (constVolAnsatz5 r ρ m mu alpha beta f₀ w z) = 0 := by
  obtain ⟨hP, hP0, _, hP1, _, _, _⟩ := constVolPot5_data r ρ m mu alpha beta f₀ hx hbeta hf₀ hΔ
  obtain ⟨h0, _, h1, _, _, _⟩ := spatialPartial_exp_mul_time hP hw
  have hΨ_eq : constVolAnsatz5 r ρ m mu alpha beta f₀ w =
      fun y ↦ Real.exp (constVolPot5 r ρ m mu alpha beta f₀ y) * w (y 2) :=
    funext fun y ↦ constVolAnsatz5_def r ρ m mu alpha beta f₀ w y
  have hΨ : DifferentiableAt ℝ (constVolAnsatz5 r ρ m mu alpha beta f₀ w) z :=
    ((hP.differentiableAt (by norm_num)).exp).mul (hw.comp z (diffAt_coord 2 z))
  constructor
  · rw [actionBase_sub_graph hΨ, hΨ_eq]
    simp only [bsmConstX5_eta, bsmConstX5_xi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, h0, h1, hP0, hP1]
    field_simp [hx.ne', hbeta, hf₀, hΔ]; ring
  · rw [actionBase_sub_graph hΨ, hΨ_eq]
    simp only [bsmConstX6_eta, bsmConstX6_xi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, h0, h1, hP0, hP1]
    field_simp [hx.ne', hbeta, hf₀, hΔ]; ring

/-- Exact PDE-to-ODE equivalence for subalgebra `{X₅, X₆}`. -/
theorem bsmPde_constVolAnsatz5_iff (r ρ m mu alpha beta f₀ : ℝ) {w : ℝ → ℝ}
    {z : Fin 3 → ℝ} (hx : 0 < z 0) (hbeta : beta ≠ 0) (hf₀ : f₀ ≠ 0)
    (hΔ : alpha * z 2 - ρ ^ 2 ≠ 0) (hw : DifferentiableAt ℝ w (z 2)) :
    bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)
        (jet3Ext (constVolAnsatz5 r ρ m mu alpha beta f₀ w) z) = 0 ↔
      constVolReducedOde5 r ρ m mu alpha beta f₀ w (z 2) = 0 := by
  obtain ⟨hP, hP0, hP00, hP1, hP01, hP11, hP2⟩ :=
    constVolPot5_data r ρ m mu alpha beta f₀ hx hbeta hf₀ hΔ
  change bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)
      (jet3Ext (fun y ↦
        Real.exp (constVolPot5 r ρ m mu alpha beta f₀ y) * w (y 2)) z) = 0 ↔ _
  rw [bsmPde_exp_mul_time_of_partials r ρ m mu alpha beta f₀ hP hw hP0 hP00 hP1 hP01 hP11 hP2]
  refine iff_zero_of_mul_eq_mul
    (a := 8 * beta ^ 2 * f₀ ^ 2 * (alpha * z 2 - ρ ^ 2) ^ 2) (by positivity)
    (c := Real.exp (constVolPot5 r ρ m mu alpha beta f₀ z)) (Real.exp_ne_zero _) ?_
  rw [constVolReducedOde5_def]; field_simp [hx.ne', hbeta, hf₀, hΔ]; ring

/-- Exact closed-form solution verification for `{X₅, X₆}` (`main.tex:348-354`). -/
theorem constVolClosedSol5_solves_reducedOde5 (r ρ m mu alpha beta f₀ C t : ℝ)
    (halpha : alpha ≠ 0) (hbeta : beta ≠ 0) (hf₀ : f₀ ≠ 0)
    (hΔ : 0 < alpha * t - ρ ^ 2) :
    DifferentiableAt ℝ (constVolClosedSol5 r ρ m mu alpha beta f₀ C) t ∧
      constVolReducedOde5 r ρ m mu alpha beta f₀
        (constVolClosedSol5 r ρ m mu alpha beta f₀ C) t = 0 := by
  set K : ℝ := beta * ρ * (f₀ ^ 2 - 4 * mu + 2 * r) + 4 * alpha * f₀ * m
  set M : ℝ := (2 * r + f₀ ^ 2) ^ 2 - 8 * f₀ ^ 2 * alpha
  set Q : ℝ → ℝ := fun s ↦
    ((1 / 8 : ℝ) * (alpha * beta ^ 2 * s * (alpha * s - ρ ^ 2) * M + ρ ^ 2 * K ^ 2)) /
      (alpha * beta ^ 2 * f₀ ^ 2 * (alpha * s - ρ ^ 2))
  set dQ : ℝ := (beta ^ 2 * (alpha * t - ρ ^ 2) ^ 2 * M - ρ ^ 2 * K ^ 2) /
    (8 * beta ^ 2 * f₀ ^ 2 * (alpha * t - ρ ^ 2) ^ 2)
  have hden_ne : alpha * beta ^ 2 * f₀ ^ 2 * (alpha * t - ρ ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero halpha (pow_ne_zero 2 hbeta)) (pow_ne_zero 2 hf₀))
      hΔ.ne'
  have hQ : HasDerivAt Q dQ t := by
    have hlin := ((hasDerivAt_id' t).const_mul alpha).sub_const (ρ ^ 2)
    have ht_lin := (hasDerivAt_id' t).const_mul (alpha * beta ^ 2)
    have hnum := (((ht_lin.mul hlin).mul_const M).add_const (ρ ^ 2 * K ^ 2)).const_mul
      (1 / 8 : ℝ)
    have hden := hlin.const_mul (alpha * beta ^ 2 * f₀ ^ 2)
    exact (hnum.div hden hden_ne).congr_deriv
      (by dsimp [dQ]; field_simp [halpha, hbeta, hf₀, hΔ.ne']; ring)
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (alpha * s - ρ ^ 2))
      ((2 * Real.sqrt (alpha * t - ρ ^ 2))⁻¹ * alpha) t :=
    ((Real.hasDerivAt_sqrt hΔ.ne').comp t
      (((hasDerivAt_id' t).const_mul alpha).sub_const (ρ ^ 2))).congr_deriv (by ring)
  have heq : constVolClosedSol5 r ρ m mu alpha beta f₀ C =
      fun s ↦ C * Real.exp (Q s) / Real.sqrt (alpha * s - ρ ^ 2) := by
    ext s; rw [constVolClosedSol5_def]
  have hsol : HasDerivAt (constVolClosedSol5 r ρ m mu alpha beta f₀ C)
      (((C * (Real.exp (Q t) * dQ)) * Real.sqrt (alpha * t - ρ ^ 2) -
        C * Real.exp (Q t) * ((2 * Real.sqrt (alpha * t - ρ ^ 2))⁻¹ * alpha)) /
        (Real.sqrt (alpha * t - ρ ^ 2)) ^ 2) t := by
    rw [heq]; exact ((hQ.exp).const_mul C).div hsqrt (Real.sqrt_ne_zero'.mpr hΔ)
  refine ⟨hsol.differentiableAt, ?_⟩
  rw [constVolReducedOde5_def, hsol.deriv, heq]
  have hsq : Real.sqrt (alpha * t - ρ ^ 2) ^ 2 = alpha * t - ρ ^ 2 := Real.sq_sqrt hΔ.le
  have hsqrt_ne : Real.sqrt (alpha * t - ρ ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hΔ
  dsimp [dQ, K, M]; rw [hsq]; field_simp [halpha, hbeta, hf₀, hΔ.ne', hsqrt_ne]; rw [hsq]; ring

/-- Exact PDE solution induced by `constVolClosedSol5` (`main.tex:331, 348-354`). -/
theorem constVolClosedSol5_solves_bsmPde (r ρ m mu alpha beta f₀ C : ℝ) {z : Fin 3 → ℝ}
    (hx : 0 < z 0) (halpha : alpha ≠ 0) (hbeta : beta ≠ 0) (hf₀ : f₀ ≠ 0)
    (hΔ : 0 < alpha * z 2 - ρ ^ 2) :
    bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)
      (jet3Ext (constVolAnsatz5 r ρ m mu alpha beta f₀
        (constVolClosedSol5 r ρ m mu alpha beta f₀ C)) z) = 0 := by
  obtain ⟨hd, hode⟩ := constVolClosedSol5_solves_reducedOde5 r ρ m mu alpha beta f₀ C (z 2)
    halpha hbeta hf₀ hΔ
  exact (bsmPde_constVolAnsatz5_iff r ρ m mu alpha beta f₀ hx hbeta hf₀ hΔ.ne' hd).mpr hode

end Papers.arxiv_2212_12476
