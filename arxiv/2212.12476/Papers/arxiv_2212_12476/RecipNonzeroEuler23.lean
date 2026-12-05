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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reciprocal-Volatility Subalgebras 2.2.2 and 2.2.3 (Euler Reductions, `g ≠ 0`)

Formalization of Subalgebras 2.2.2 and 2.2.3 in Subsection 2.2 of L.N. Bakirova, M.A. Shurygina,
and V.V. Shurygin, jr., *Symmetries of the Black-Scholes-Merton equation for European options*
(`arXiv:2212.12476v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), for `f(y) = k / (y - m)` with `g ≠ 0`:

- Subalgebra 2.2.2 (`{X₁ + a X₃, X₄}`): invariant ansatz `recipNonzeroAnsatz2`, subalgebra
  invariance `recipNonzeroAnsatz2_invariant`, reduced Euler ODE `recipNonzeroOde2`, and
  PDE-to-ODE reductions `bsmReciprocalPde_recipNonzeroAnsatz2` and
  `bsmReciprocalPde_recipNonzeroAnsatz2_eq_zero`;
- Subalgebra 2.2.3 (`{X₂ + b X₃, X₄}`): invariant ansatz `recipNonzeroAnsatz3`, subalgebra
  invariance `recipNonzeroAnsatz3_invariant`, reduced Euler ODE `recipNonzeroOde3`, and
  PDE-to-ODE reductions `bsmReciprocalPde_recipNonzeroAnsatz3` and
  `bsmReciprocalPde_recipNonzeroAnsatz3_eq_zero`.

## Main declarations

- `recipNonzeroAnsatz2`, `recipNonzeroAnsatz2_def`, `recipNonzeroOde2`, `recipNonzeroOde2_def`,
  `recipNonzeroAnsatz2_invariant`, `bsmReciprocalPde_recipNonzeroAnsatz2`,
  `bsmReciprocalPde_recipNonzeroAnsatz2_eq_zero`.
- `recipNonzeroAnsatz3`, `recipNonzeroAnsatz3_def`, `recipNonzeroOde3`, `recipNonzeroOde3_def`,
  `recipNonzeroAnsatz3_invariant`, `bsmReciprocalPde_recipNonzeroAnsatz3`,
  `bsmReciprocalPde_recipNonzeroAnsatz3_eq_zero`.

## Source correspondence

`main.tex` (`arXiv:2212.12476v1`, Subsections 2.2.2–2.2.3):
- Subalgebra 2 (`{X₁ + a X₃, X₄}`): `main.tex:421-433`;
- Subalgebra 3 (`{X₂ + b X₃, X₄}`): `main.tex:435-451`.

## Formalization Notes

- In Subalgebra 2 (`main.tex:432`), the `h w'` bracket has `2 a - r (g + 1)` and `a - r (g + 1)`
  rather than `2 a - g (r + 1)` and `a - g (r + 1)`.
- In Subalgebra 3 (`main.tex:450`), the `w` coefficient carries an overall factor `(b - 1)`.
-/

public section

namespace Papers.arxiv_2212_12476

open Manifold

private lemma isOpen_posXgtY_quad (m : ℝ) : IsOpen {z : Fin 3 → ℝ | 0 < z 0 ∧ m < z 1} :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 1))

/-! ### 2.2.2 Subalgebra `{X₁ + a X₃, X₄}` -/

/-- Invariant ansatz `u(x, y, t) = e^{a t} x^{1 - a / r} w(x^g (y - m)^{2 r})` for
`{X₁ + a X₃, X₄}`. -/
@[expose] noncomputable def recipNonzeroAnsatz2 (r g a m : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) : ℝ :=
  Real.exp (a * z 2) * z 0 ^ (1 - a / r) * w (z 0 ^ g * (z 1 - m) ^ (2 * r))

lemma recipNonzeroAnsatz2_def (r g a m : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) :
    recipNonzeroAnsatz2 r g a m w z =
      Real.exp (a * z 2) * z 0 ^ (1 - a / r) * w (z 0 ^ g * (z 1 - m) ^ (2 * r)) := rfl

/-- Reduced second-order Euler ODE (with repaired `r (g + 1)` in both `h w'` terms) for
`{X₁ + a X₃, X₄}`. -/
@[expose] noncomputable def recipNonzeroOde2 (r ρ beta k g a : ℝ) (w : ℝ → ℝ) (h : ℝ) : ℝ :=
  r ^ 2 * (4 * beta ^ 2 * r ^ 2 + g ^ 2 * k ^ 2 + 4 * r * k * g * ρ * beta) * h ^ 2 *
      deriv (deriv w) h -
    r * (k ^ 2 * g * (2 * a - r * (g + 1)) + 4 * r * ρ * beta * (a - r * (g + 1)) * k -
      2 * r ^ 2 * beta ^ 2 * (2 * r - 1)) * h * deriv w h +
    a * k ^ 2 * (a - r) * w h

lemma recipNonzeroOde2_def (r ρ beta k g a : ℝ) (w : ℝ → ℝ) (h : ℝ) :
    recipNonzeroOde2 r ρ beta k g a w h =
      r ^ 2 * (4 * beta ^ 2 * r ^ 2 + g ^ 2 * k ^ 2 + 4 * r * k * g * ρ * beta) * h ^ 2 *
          deriv (deriv w) h -
        r * (k ^ 2 * g * (2 * a - r * (g + 1)) + 4 * r * ρ * beta * (a - r * (g + 1)) * k -
          2 * r ^ 2 * beta ^ 2 * (2 * r - 1)) * h * deriv w h +
        a * k ^ 2 * (a - r) * w h := rfl

private lemma recipNonzeroAnsatz2_derivs1 (r g a m : ℝ) {w : ℝ → ℝ} {q : Fin 3 → ℝ}
    (hq0 : 0 < q 0) (hq1 : m < q 1)
    (hw : DifferentiableAt ℝ w (q 0 ^ g * (q 1 - m) ^ (2 * r))) :
    let p := 1 - a / r
    let h := q 0 ^ g * (q 1 - m) ^ (2 * r)
    HasSpatialDerivAt 0 (recipNonzeroAnsatz2 r g a m w)
        (Real.exp (a * q 2) * (p * q 0 ^ (p - 1) * w h +
          q 0 ^ p * deriv w h * (g * q 0 ^ (g - 1) * (q 1 - m) ^ (2 * r)))) q ∧
      HasSpatialDerivAt 1 (recipNonzeroAnsatz2 r g a m w)
        (Real.exp (a * q 2) * q 0 ^ p * deriv w h *
          (2 * r * q 0 ^ g * (q 1 - m) ^ (2 * r - 1))) q ∧
      HasSpatialDerivAt 2 (recipNonzeroAnsatz2 r g a m w)
        (a * Real.exp (a * q 2) * q 0 ^ p * w h) q := by
  intro p h
  have dh0 : HasSpatialDerivAt 0 (fun s : Fin 3 → ℝ ↦ s 0 ^ g * (s 1 - m) ^ (2 * r))
      (g * q 0 ^ (g - 1) * (q 1 - m) ^ (2 * r)) q := by
    refine (((hasSpatialDerivAt_coord_self 0 q).rpow_const g hq0).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ (s 1 - m) ^ (2 * r))
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have dh1 : HasSpatialDerivAt 1 (fun s : Fin 3 → ℝ ↦ s 0 ^ g * (s 1 - m) ^ (2 * r))
      (2 * r * q 0 ^ g * (q 1 - m) ^ (2 * r - 1)) q := by
    refine ((hasSpatialDerivAt_const_of_indep (i := 1) (u := fun s ↦ s 0 ^ g)
        (fun τ ↦ by simp)).mul
      (((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 m q)).rpow_const
        (2 * r) (sub_pos.mpr hq1))).congr_deriv ?_
    ring
  refine ⟨?_, ?_, ?_⟩
  · refine (((hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ Real.exp (a * s 2))
        (fun τ ↦ by simp)).mul
      ((hasSpatialDerivAt_coord_self 0 q).rpow_const p hq0)).mul
      (dh0.deriv_comp hw)).congr_deriv ?_
    ring
  · refine ((hasSpatialDerivAt_const_of_indep (i := 1)
        (u := fun s ↦ Real.exp (a * s 2) * s 0 ^ p) (fun τ ↦ by simp)).mul
      (dh1.deriv_comp hw)).congr_deriv ?_
    ring
  · refine ((((hasSpatialDerivAt_const 2 a q).mul (hasSpatialDerivAt_coord_self 2 q)).exp.mul
      (hasSpatialDerivAt_const_of_indep (i := 2) (u := fun s ↦ s 0 ^ p)
        (fun τ ↦ by simp))).mul
      (hasSpatialDerivAt_const_of_indep (i := 2)
        (u := fun s ↦ w (s 0 ^ g * (s 1 - m) ^ (2 * r))) (fun τ ↦ by simp))).congr_deriv ?_
    ring

/-- Subalgebra `{X₁ + a X₃, X₄}` invariance of `recipNonzeroAnsatz2`. -/
theorem recipNonzeroAnsatz2_invariant (r g a m : ℝ) {w : ℝ → ℝ} {z : Fin 3 → ℝ}
    (hr : r ≠ 0) (hx : 0 < z 0) (hy : m < z 1)
    (hw : DifferentiableAt ℝ w (z 0 ^ g * (z 1 - m) ^ (2 * r))) :
    (bsmX1 + a • bsmX3).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipNonzeroAnsatz2 r g a m w q.1) z
        (recipNonzeroAnsatz2 r g a m w z) = 0 ∧
      (bsmRecipNonzeroX4 r m g).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipNonzeroAnsatz2 r g a m w q.1) z
        (recipNonzeroAnsatz2 r g a m w z) = 0 := by
  obtain ⟨h0, h1, h2⟩ := recipNonzeroAnsatz2_derivs1 r g a m hx hy hw
  have hym : z 1 - m ≠ 0 := (sub_pos.mpr hy).ne'
  have hdiff : DifferentiableAt ℝ (recipNonzeroAnsatz2 r g a m w) z := by
    have hexp := ((differentiableAt_const a).mul (diffAt_coord 2 z)).exp
    have hxp := (Real.differentiableAt_rpow_const_of_ne (1 - a / r) hx.ne').comp z
      (diffAt_coord 0 z)
    have hxg := (Real.differentiableAt_rpow_const_of_ne g hx.ne').comp z (diffAt_coord 0 z)
    have hyr := (Real.differentiableAt_rpow_const_of_ne (2 * r) hym).comp z
      ((diffAt_coord 1 z).sub (differentiableAt_const m))
    exact (hexp.mul hxp).mul (hw.comp z (hxg.mul hyr))
  constructor
  · rw [actionBase_sub_graph hdiff]
    simp [recipNonzeroAnsatz2_def, h2.spatialPartial_eq]
    ring
  · rw [actionBase_sub_graph hdiff]
    simp only [bsmRecipNonzeroX4_eta, bsmRecipNonzeroX4_xi, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      h0.spatialPartial_eq, h1.spatialPartial_eq, h2.spatialPartial_eq, recipNonzeroAnsatz2_def]
    rw [Real.rpow_sub_one hx.ne' (1 - a / r), Real.rpow_sub_one hx.ne' g,
      Real.rpow_sub_one hym (2 * r)]
    field_simp [hx.ne', hym, hr]
    ring

/-- Exact PDE-to-ODE reduction identity for `{X₁ + a X₃, X₄}`. -/
theorem bsmReciprocalPde_recipNonzeroAnsatz2 (r ρ m beta k g a : ℝ) (hr : r ≠ 0) {w : ℝ → ℝ}
    (hw1 : ∀ y, 0 < y → DifferentiableAt ℝ w y) {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1)
    (hw2 : DifferentiableAt ℝ (deriv w) (z 0 ^ g * (z 1 - m) ^ (2 * r))) :
    let h := z 0 ^ g * (z 1 - m) ^ (2 * r)
    bsmReciprocalPde r ρ m beta k g (jet3Ext (recipNonzeroAnsatz2 r g a m w) z) =
      (Real.exp (a * z 2) * z 0 ^ (1 - a / r) / (2 * r ^ 2 * (z 1 - m) ^ 2)) *
        recipNonzeroOde2 r ρ beta k g a w h := by
  intro h
  set p := 1 - a / r
  let U : Set (Fin 3 → ℝ) := {q | 0 < q 0 ∧ m < q 1}
  have hzU : z ∈ U := ⟨hx, hy⟩
  have hpos : ∀ q : Fin 3 → ℝ, 0 < q 0 → m < q 1 →
      0 < q 0 ^ g * (q 1 - m) ^ (2 * r) := fun q hq0 hq1 ↦
    mul_pos (Real.rpow_pos_of_pos hq0 g) (Real.rpow_pos_of_pos (sub_pos.mpr hq1) (2 * r))
  have dh0 : ∀ q : Fin 3 → ℝ, 0 < q 0 →
      HasSpatialDerivAt 0 (fun s : Fin 3 → ℝ ↦ s 0 ^ g * (s 1 - m) ^ (2 * r))
        (g * q 0 ^ (g - 1) * (q 1 - m) ^ (2 * r)) q := fun q hq0 ↦ by
    refine (((hasSpatialDerivAt_coord_self 0 q).rpow_const g hq0).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ (s 1 - m) ^ (2 * r))
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have dh1 : ∀ q : Fin 3 → ℝ, m < q 1 →
      HasSpatialDerivAt 1 (fun s : Fin 3 → ℝ ↦ s 0 ^ g * (s 1 - m) ^ (2 * r))
        (2 * r * q 0 ^ g * (q 1 - m) ^ (2 * r - 1)) q := fun q hq1 ↦ by
    refine ((hasSpatialDerivAt_const_of_indep (i := 1) (u := fun s ↦ s 0 ^ g)
        (fun τ ↦ by simp)).mul
      (((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 m q)).rpow_const
        (2 * r) (sub_pos.mpr hq1))).congr_deriv ?_
    ring
  have du0 : ∀ q ∈ U, HasSpatialDerivAt 0 (recipNonzeroAnsatz2 r g a m w)
      (Real.exp (a * q 2) * (p * q 0 ^ (p - 1) * w (q 0 ^ g * (q 1 - m) ^ (2 * r)) +
        q 0 ^ p * deriv w (q 0 ^ g * (q 1 - m) ^ (2 * r)) *
          (g * q 0 ^ (g - 1) * (q 1 - m) ^ (2 * r)))) q := fun q ⟨hq0, hq1⟩ ↦
    (recipNonzeroAnsatz2_derivs1 r g a m hq0 hq1 (hw1 _ (hpos q hq0 hq1))).1
  have du1 : ∀ q ∈ U, HasSpatialDerivAt 1 (recipNonzeroAnsatz2 r g a m w)
      (Real.exp (a * q 2) * q 0 ^ p * deriv w (q 0 ^ g * (q 1 - m) ^ (2 * r)) *
        (2 * r * q 0 ^ g * (q 1 - m) ^ (2 * r - 1))) q := fun q ⟨hq0, hq1⟩ ↦
    (recipNonzeroAnsatz2_derivs1 r g a m hq0 hq1 (hw1 _ (hpos q hq0 hq1))).2.1
  have du2 : HasSpatialDerivAt 2 (recipNonzeroAnsatz2 r g a m w)
      (a * Real.exp (a * z 2) * z 0 ^ p * w h) z :=
    (recipNonzeroAnsatz2_derivs1 r g a m hx hy (hw1 _ (hpos z hx hy))).2.2
  have ddh0_0 : HasSpatialDerivAt 0 (fun q : Fin 3 → ℝ ↦ g * q 0 ^ (g - 1) * (q 1 - m) ^ (2 * r))
      (g * (g - 1) * z 0 ^ (g - 1 - 1) * (z 1 - m) ^ (2 * r)) z := by
    refine (((hasSpatialDerivAt_const 0 g z).mul
      ((hasSpatialDerivAt_coord_self 0 z).rpow_const (g - 1) hx)).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ (s 1 - m) ^ (2 * r))
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have du00 : HasSpatialDerivAt 0
      (fun q : Fin 3 → ℝ ↦ Real.exp (a * q 2) *
        (p * q 0 ^ (p - 1) * w (q 0 ^ g * (q 1 - m) ^ (2 * r)) +
          q 0 ^ p * deriv w (q 0 ^ g * (q 1 - m) ^ (2 * r)) *
            (g * q 0 ^ (g - 1) * (q 1 - m) ^ (2 * r))))
      (Real.exp (a * z 2) *
        (p * (p - 1) * z 0 ^ (p - 1 - 1) * w h +
          2 * p * z 0 ^ (p - 1) * deriv w h * (g * z 0 ^ (g - 1) * (z 1 - m) ^ (2 * r)) +
          z 0 ^ p * (deriv (deriv w) h * (g * z 0 ^ (g - 1) * (z 1 - m) ^ (2 * r)) ^ 2 +
            deriv w h * (g * (g - 1) * z 0 ^ (g - 1 - 1) * (z 1 - m) ^ (2 * r))))) z := by
    have hA := ((hasSpatialDerivAt_const 0 p z).mul
      ((hasSpatialDerivAt_coord_self 0 z).rpow_const (p - 1) hx)).mul
      ((dh0 z hx).deriv_comp (hw1 _ (hpos z hx hy)))
    have hB := (((hasSpatialDerivAt_coord_self 0 z).rpow_const p hx).mul
      ((dh0 z hx).deriv_comp hw2)).mul ddh0_0
    refine ((hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ Real.exp (a * s 2))
        (fun τ ↦ by simp)).mul (hA.add hB)).congr_deriv ?_
    ring
  have ddh1_0 : HasSpatialDerivAt 0
      (fun q : Fin 3 → ℝ ↦ 2 * r * q 0 ^ g * (q 1 - m) ^ (2 * r - 1))
      (2 * r * g * z 0 ^ (g - 1) * (z 1 - m) ^ (2 * r - 1)) z := by
    refine (((hasSpatialDerivAt_const 0 (2 * r) z).mul
      ((hasSpatialDerivAt_coord_self 0 z).rpow_const g hx)).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ (s 1 - m) ^ (2 * r - 1))
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have du10 : HasSpatialDerivAt 0
      (fun q : Fin 3 → ℝ ↦ Real.exp (a * q 2) * q 0 ^ p *
        deriv w (q 0 ^ g * (q 1 - m) ^ (2 * r)) *
        (2 * r * q 0 ^ g * (q 1 - m) ^ (2 * r - 1)))
      (Real.exp (a * z 2) *
        (p * z 0 ^ (p - 1) * deriv w h * (2 * r * z 0 ^ g * (z 1 - m) ^ (2 * r - 1)) +
          z 0 ^ p * (deriv (deriv w) h * (g * z 0 ^ (g - 1) * (z 1 - m) ^ (2 * r)) *
              (2 * r * z 0 ^ g * (z 1 - m) ^ (2 * r - 1)) +
            deriv w h * (2 * r * g * z 0 ^ (g - 1) * (z 1 - m) ^ (2 * r - 1))))) z := by
    refine ((((hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ Real.exp (a * s 2))
          (fun τ ↦ by simp)).mul
        ((hasSpatialDerivAt_coord_self 0 z).rpow_const p hx)).mul
      ((dh0 z hx).deriv_comp hw2)).mul ddh1_0).congr_deriv ?_
    ring
  have ddh1_1 : HasSpatialDerivAt 1
      (fun q : Fin 3 → ℝ ↦ 2 * r * q 0 ^ g * (q 1 - m) ^ (2 * r - 1))
      (2 * r * (2 * r - 1) * z 0 ^ g * (z 1 - m) ^ (2 * r - 1 - 1)) z := by
    refine ((hasSpatialDerivAt_const_of_indep (i := 1) (u := fun s ↦ 2 * r * s 0 ^ g)
        (fun τ ↦ by simp)).mul
      (((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).rpow_const
        (2 * r - 1) (sub_pos.mpr hy))).congr_deriv ?_
    ring
  have du11 : HasSpatialDerivAt 1
      (fun q : Fin 3 → ℝ ↦ Real.exp (a * q 2) * q 0 ^ p *
        deriv w (q 0 ^ g * (q 1 - m) ^ (2 * r)) *
        (2 * r * q 0 ^ g * (q 1 - m) ^ (2 * r - 1)))
      (Real.exp (a * z 2) * z 0 ^ p *
        (deriv (deriv w) h * (2 * r * z 0 ^ g * (z 1 - m) ^ (2 * r - 1)) ^ 2 +
          deriv w h * (2 * r * (2 * r - 1) * z 0 ^ g * (z 1 - m) ^ (2 * r - 1 - 1)))) z := by
    refine (((hasSpatialDerivAt_const_of_indep (i := 1)
          (u := fun s ↦ Real.exp (a * s 2) * s 0 ^ p) (fun τ ↦ by simp)).mul
        ((dh1 z hy).deriv_comp hw2)).mul ddh1_1).congr_deriv ?_
    ring
  have hx0 : z 0 ≠ 0 := hx.ne'
  have hym : z 1 - m ≠ 0 := (sub_pos.mpr hy).ne'
  have hxp : z 0 ^ p ≠ 0 := (Real.rpow_pos_of_pos hx p).ne'
  have hxg : z 0 ^ g ≠ 0 := (Real.rpow_pos_of_pos hx g).ne'
  have hyr : (z 1 - m) ^ (2 * r) ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hy) (2 * r)).ne'
  have hp1 : z 0 ^ (p - 1) = z 0 ^ p / z 0 := Real.rpow_sub_one hx0 p
  have hp2 : z 0 ^ (p - 1 - 1) = z 0 ^ p / z 0 ^ 2 := by
    rw [Real.rpow_sub_one hx0 (p - 1), hp1]; field_simp [hx0]
  have hg1 : z 0 ^ (g - 1) = z 0 ^ g / z 0 := Real.rpow_sub_one hx0 g
  have hg2 : z 0 ^ (g - 1 - 1) = z 0 ^ g / z 0 ^ 2 := by
    rw [Real.rpow_sub_one hx0 (g - 1), hg1]; field_simp [hx0]
  have hr1 : (z 1 - m) ^ (2 * r - 1) = (z 1 - m) ^ (2 * r) / (z 1 - m) :=
    Real.rpow_sub_one hym (2 * r)
  have hr2 : (z 1 - m) ^ (2 * r - 1 - 1) = (z 1 - m) ^ (2 * r) / (z 1 - m) ^ 2 := by
    rw [Real.rpow_sub_one hym (2 * r - 1), hr1]; field_simp [hym]
  rw [bsmReciprocalPde_def, jet3Ext_def, recipNonzeroAnsatz2_def, recipNonzeroOde2_def]
  dsimp only
  rw [(du0 z hzU).spatialPartial_eq, (du1 z hzU).spatialPartial_eq, du2.spatialPartial_eq,
    spatialPartial_eq_of_forall_mem (isOpen_posXgtY_quad m) hzU du0 du00,
    spatialPartial_eq_of_forall_mem (isOpen_posXgtY_quad m) hzU du1 du10,
    spatialPartial_eq_of_forall_mem (isOpen_posXgtY_quad m) hzU du1 du11,
    hp1, hp2, hg1, hg2, hr1, hr2]
  dsimp only [h, p]
  field_simp [hx0, hym, hxp, hxg, hyr, hr]
  ring

/-- Any twice-differentiable solution `w` of `recipNonzeroOde2` yields a solution
`recipNonzeroAnsatz2` of `bsmReciprocalPde` on `0 < x`, `m < y` when `r ≠ 0`. -/
theorem bsmReciprocalPde_recipNonzeroAnsatz2_eq_zero (r ρ m beta k g a : ℝ) (hr : r ≠ 0)
    {w : ℝ → ℝ} (hw1 : ∀ y, 0 < y → DifferentiableAt ℝ w y) {z : Fin 3 → ℝ} (hx : 0 < z 0)
    (hy : m < z 1) (hw2 : DifferentiableAt ℝ (deriv w) (z 0 ^ g * (z 1 - m) ^ (2 * r)))
    (hode : recipNonzeroOde2 r ρ beta k g a w (z 0 ^ g * (z 1 - m) ^ (2 * r)) = 0) :
    bsmReciprocalPde r ρ m beta k g (jet3Ext (recipNonzeroAnsatz2 r g a m w) z) = 0 := by
  rw [bsmReciprocalPde_recipNonzeroAnsatz2 r ρ m beta k g a hr hw1 hx hy hw2, hode, mul_zero]

/-! ### 2.2.3 Subalgebra `{X₂ + b X₃, X₄}` -/

/-- Invariant ansatz `u(x, y, t) = x^b (y - m)^{2 r (b - 1) / g} w(e^{g t} (y - m)^2)` for
`{X₂ + b X₃, X₄}`. -/
@[expose] noncomputable def recipNonzeroAnsatz3 (r g b m : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) : ℝ :=
  z 0 ^ b * (z 1 - m) ^ (2 * r * (b - 1) / g) * w (Real.exp (g * z 2) * (z 1 - m) ^ 2)

lemma recipNonzeroAnsatz3_def (r g b m : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) :
    recipNonzeroAnsatz3 r g b m w z =
      z 0 ^ b * (z 1 - m) ^ (2 * r * (b - 1) / g) *
        w (Real.exp (g * z 2) * (z 1 - m) ^ 2) := rfl

/-- Reduced second-order Euler ODE (with repaired `(b - 1)` factor on `w`) for
`{X₂ + b X₃, X₄}`. -/
@[expose] noncomputable def recipNonzeroOde3 (r ρ beta k g b : ℝ) (w : ℝ → ℝ) (h : ℝ) : ℝ :=
  4 * beta ^ 2 * g ^ 2 * h ^ 2 * deriv (deriv w) h +
    2 * g * beta * (g * (2 * b * k * ρ + beta) + 4 * r * beta * (b - 1)) * h * deriv w h +
    (b - 1) * (b * (k ^ 2 * g ^ 2 + 4 * r ^ 2 * beta ^ 2 + 4 * k * g * r * ρ * beta) -
      2 * r * beta ^ 2 * (2 * r + g)) * w h

lemma recipNonzeroOde3_def (r ρ beta k g b : ℝ) (w : ℝ → ℝ) (h : ℝ) :
    recipNonzeroOde3 r ρ beta k g b w h =
      4 * beta ^ 2 * g ^ 2 * h ^ 2 * deriv (deriv w) h +
        2 * g * beta * (g * (2 * b * k * ρ + beta) + 4 * r * beta * (b - 1)) * h * deriv w h +
        (b - 1) * (b * (k ^ 2 * g ^ 2 + 4 * r ^ 2 * beta ^ 2 + 4 * k * g * r * ρ * beta) -
          2 * r * beta ^ 2 * (2 * r + g)) * w h := rfl

private lemma recipNonzeroAnsatz3_derivs1 (r g b m : ℝ) {w : ℝ → ℝ} {q : Fin 3 → ℝ}
    (hq0 : 0 < q 0) (hq1 : m < q 1)
    (hw : DifferentiableAt ℝ w (Real.exp (g * q 2) * (q 1 - m) ^ 2)) :
    let γ := 2 * r * (b - 1) / g
    let h := Real.exp (g * q 2) * (q 1 - m) ^ 2
    HasSpatialDerivAt 0 (recipNonzeroAnsatz3 r g b m w)
        (b * q 0 ^ (b - 1) * (q 1 - m) ^ γ * w h) q ∧
      HasSpatialDerivAt 1 (recipNonzeroAnsatz3 r g b m w)
        (q 0 ^ b * (γ * (q 1 - m) ^ (γ - 1) * w h +
          (q 1 - m) ^ γ * deriv w h * (2 * Real.exp (g * q 2) * (q 1 - m)))) q ∧
      HasSpatialDerivAt 2 (recipNonzeroAnsatz3 r g b m w)
        (q 0 ^ b * (q 1 - m) ^ γ * deriv w h * (g * Real.exp (g * q 2) * (q 1 - m) ^ 2)) q := by
  intro γ h
  have dh1 : HasSpatialDerivAt 1 (fun s : Fin 3 → ℝ ↦ Real.exp (g * s 2) * (s 1 - m) ^ 2)
      (2 * Real.exp (g * q 2) * (q 1 - m)) q := by
    refine ((hasSpatialDerivAt_const_of_indep (i := 1) (u := fun s ↦ Real.exp (g * s 2))
        (fun τ ↦ by simp)).mul
      (((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 m q)).pow
        2)).congr_deriv ?_
    ring
  have dh2 : HasSpatialDerivAt 2 (fun s : Fin 3 → ℝ ↦ Real.exp (g * s 2) * (s 1 - m) ^ 2)
      (g * Real.exp (g * q 2) * (q 1 - m) ^ 2) q := by
    refine ((((hasSpatialDerivAt_const 2 g q).mul (hasSpatialDerivAt_coord_self 2 q)).exp).mul
      (hasSpatialDerivAt_const_of_indep (i := 2) (u := fun s ↦ (s 1 - m) ^ 2)
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  refine ⟨?_, ?_, ?_⟩
  · refine ((((hasSpatialDerivAt_coord_self 0 q).rpow_const b hq0).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ (s 1 - m) ^ γ)
        (fun τ ↦ by simp))).mul
      (hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun s ↦ w (Real.exp (g * s 2) * (s 1 - m) ^ 2)) (fun τ ↦ by simp))).congr_deriv ?_
    ring
  · refine (((hasSpatialDerivAt_const_of_indep (i := 1) (u := fun s ↦ s 0 ^ b)
        (fun τ ↦ by simp)).mul
      (((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 m q)).rpow_const
        γ (sub_pos.mpr hq1))).mul (dh1.deriv_comp hw)).congr_deriv ?_
    ring
  · refine ((hasSpatialDerivAt_const_of_indep (i := 2) (u := fun s ↦ s 0 ^ b * (s 1 - m) ^ γ)
        (fun τ ↦ by simp)).mul
      (dh2.deriv_comp hw)).congr_deriv ?_
    ring

/-- Subalgebra `{X₂ + b X₃, X₄}` invariance of `recipNonzeroAnsatz3`. -/
theorem recipNonzeroAnsatz3_invariant (r g b m : ℝ) {w : ℝ → ℝ} {z : Fin 3 → ℝ}
    (hg : g ≠ 0) (hx : 0 < z 0) (hy : m < z 1)
    (hw : DifferentiableAt ℝ w (Real.exp (g * z 2) * (z 1 - m) ^ 2)) :
    (bsmX2 + b • bsmX3).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipNonzeroAnsatz3 r g b m w q.1) z
        (recipNonzeroAnsatz3 r g b m w z) = 0 ∧
      (bsmRecipNonzeroX4 r m g).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipNonzeroAnsatz3 r g b m w q.1) z
        (recipNonzeroAnsatz3 r g b m w z) = 0 := by
  obtain ⟨h0, h1, h2⟩ := recipNonzeroAnsatz3_derivs1 r g b m hx hy hw
  have hym : z 1 - m ≠ 0 := (sub_pos.mpr hy).ne'
  have hdiff : DifferentiableAt ℝ (recipNonzeroAnsatz3 r g b m w) z := by
    have hxb := (Real.differentiableAt_rpow_const_of_ne b hx.ne').comp z (diffAt_coord 0 z)
    have hyγ := (Real.differentiableAt_rpow_const_of_ne (2 * r * (b - 1) / g) hym).comp z
      ((diffAt_coord 1 z).sub (differentiableAt_const m))
    have hexp := ((differentiableAt_const g).mul (diffAt_coord 2 z)).exp
    have hsq := ((diffAt_coord 1 z).sub (differentiableAt_const m)).pow 2
    exact (hxb.mul hyγ).mul (hw.comp z (hexp.mul hsq))
  constructor
  · rw [actionBase_sub_graph hdiff]
    simp only [ScalarPdeVectorField.add_eta, bsmX2_eta, ScalarPdeVectorField.smul_eta,
      bsmX3_eta, zero_add, ScalarPdeVectorField.add_xi, bsmX2_xi,
      ScalarPdeVectorField.smul_xi, bsmX3_xi, Pi.add_apply, Pi.zero_apply,
      smul_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, zero_mul, h0.spatialPartial_eq, recipNonzeroAnsatz3_def]
    rw [Real.rpow_sub_one hx.ne' b]
    field_simp [hx.ne']
    ring
  · rw [actionBase_sub_graph hdiff]
    simp only [bsmRecipNonzeroX4_eta, bsmRecipNonzeroX4_xi, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      h0.spatialPartial_eq, h1.spatialPartial_eq, h2.spatialPartial_eq, recipNonzeroAnsatz3_def]
    rw [Real.rpow_sub_one hx.ne' b, Real.rpow_sub_one hym (2 * r * (b - 1) / g)]
    field_simp [hx.ne', hym, hg]
    ring

/-- Exact PDE-to-ODE reduction identity for `{X₂ + b X₃, X₄}`. -/
theorem bsmReciprocalPde_recipNonzeroAnsatz3 (r ρ m beta k g b : ℝ) (hg : g ≠ 0) {w : ℝ → ℝ}
    (hw1 : ∀ y, 0 < y → DifferentiableAt ℝ w y) {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1)
    (hw2 : DifferentiableAt ℝ (deriv w) (Real.exp (g * z 2) * (z 1 - m) ^ 2)) :
    let h := Real.exp (g * z 2) * (z 1 - m) ^ 2
    bsmReciprocalPde r ρ m beta k g (jet3Ext (recipNonzeroAnsatz3 r g b m w) z) =
      (z 0 ^ b * (z 1 - m) ^ (2 * r * (b - 1) / g) / (2 * g ^ 2 * (z 1 - m) ^ 2)) *
        recipNonzeroOde3 r ρ beta k g b w h := by
  intro h
  set γ := 2 * r * (b - 1) / g
  let U : Set (Fin 3 → ℝ) := {q | 0 < q 0 ∧ m < q 1}
  have hzU : z ∈ U := ⟨hx, hy⟩
  have hpos : ∀ q : Fin 3 → ℝ, m < q 1 → 0 < Real.exp (g * q 2) * (q 1 - m) ^ 2 := fun q hq1 ↦
    mul_pos (Real.exp_pos _) (sq_pos_of_pos (sub_pos.mpr hq1))
  have dh1 : ∀ q : Fin 3 → ℝ,
      HasSpatialDerivAt 1 (fun s : Fin 3 → ℝ ↦ Real.exp (g * s 2) * (s 1 - m) ^ 2)
        (2 * Real.exp (g * q 2) * (q 1 - m)) q := fun q ↦ by
    refine ((hasSpatialDerivAt_const_of_indep (i := 1) (u := fun s ↦ Real.exp (g * s 2))
        (fun τ ↦ by simp)).mul
      (((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 m q)).pow
        2)).congr_deriv ?_
    ring
  have du0 : ∀ q ∈ U, HasSpatialDerivAt 0 (recipNonzeroAnsatz3 r g b m w)
      (b * q 0 ^ (b - 1) * (q 1 - m) ^ γ * w (Real.exp (g * q 2) * (q 1 - m) ^ 2)) q :=
    fun q ⟨hq0, hq1⟩ ↦ (recipNonzeroAnsatz3_derivs1 r g b m hq0 hq1 (hw1 _ (hpos q hq1))).1
  have du1 : ∀ q ∈ U, HasSpatialDerivAt 1 (recipNonzeroAnsatz3 r g b m w)
      (q 0 ^ b * (γ * (q 1 - m) ^ (γ - 1) * w (Real.exp (g * q 2) * (q 1 - m) ^ 2) +
        (q 1 - m) ^ γ * deriv w (Real.exp (g * q 2) * (q 1 - m) ^ 2) *
          (2 * Real.exp (g * q 2) * (q 1 - m)))) q := fun q ⟨hq0, hq1⟩ ↦
    (recipNonzeroAnsatz3_derivs1 r g b m hq0 hq1 (hw1 _ (hpos q hq1))).2.1
  have du2 : HasSpatialDerivAt 2 (recipNonzeroAnsatz3 r g b m w)
      (z 0 ^ b * (z 1 - m) ^ γ * deriv w h * (g * Real.exp (g * z 2) * (z 1 - m) ^ 2)) z :=
    (recipNonzeroAnsatz3_derivs1 r g b m hx hy (hw1 _ (hpos z hy))).2.2
  have du00 : HasSpatialDerivAt 0
      (fun q : Fin 3 → ℝ ↦ b * q 0 ^ (b - 1) * (q 1 - m) ^ γ *
        w (Real.exp (g * q 2) * (q 1 - m) ^ 2))
      (b * (b - 1) * z 0 ^ (b - 1 - 1) * (z 1 - m) ^ γ * w h) z := by
    refine ((((hasSpatialDerivAt_const 0 b z).mul
      ((hasSpatialDerivAt_coord_self 0 z).rpow_const (b - 1) hx)).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ (s 1 - m) ^ γ)
        (fun τ ↦ by simp))).mul
      (hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun s ↦ w (Real.exp (g * s 2) * (s 1 - m) ^ 2)) (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have du10 : HasSpatialDerivAt 0
      (fun q : Fin 3 → ℝ ↦ q 0 ^ b *
        (γ * (q 1 - m) ^ (γ - 1) * w (Real.exp (g * q 2) * (q 1 - m) ^ 2) +
          (q 1 - m) ^ γ * deriv w (Real.exp (g * q 2) * (q 1 - m) ^ 2) *
            (2 * Real.exp (g * q 2) * (q 1 - m))))
      (b * z 0 ^ (b - 1) * (γ * (z 1 - m) ^ (γ - 1) * w h +
        (z 1 - m) ^ γ * deriv w h * (2 * Real.exp (g * z 2) * (z 1 - m)))) z := by
    refine (((hasSpatialDerivAt_coord_self 0 z).rpow_const b hx).mul
      (hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun s ↦ γ * (s 1 - m) ^ (γ - 1) * w (Real.exp (g * s 2) * (s 1 - m) ^ 2) +
          (s 1 - m) ^ γ * deriv w (Real.exp (g * s 2) * (s 1 - m) ^ 2) *
            (2 * Real.exp (g * s 2) * (s 1 - m)))
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have ddh1_1 : HasSpatialDerivAt 1 (fun q : Fin 3 → ℝ ↦ 2 * Real.exp (g * q 2) * (q 1 - m))
      (2 * Real.exp (g * z 2)) z := by
    refine ((hasSpatialDerivAt_const_of_indep (i := 1) (u := fun s ↦ 2 * Real.exp (g * s 2))
        (fun τ ↦ by simp)).mul
      ((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z))).congr_deriv ?_
    ring
  have du11 : HasSpatialDerivAt 1
      (fun q : Fin 3 → ℝ ↦ q 0 ^ b *
        (γ * (q 1 - m) ^ (γ - 1) * w (Real.exp (g * q 2) * (q 1 - m) ^ 2) +
          (q 1 - m) ^ γ * deriv w (Real.exp (g * q 2) * (q 1 - m) ^ 2) *
            (2 * Real.exp (g * q 2) * (q 1 - m))))
      (z 0 ^ b * (γ * (γ - 1) * (z 1 - m) ^ (γ - 1 - 1) * w h +
        2 * γ * (z 1 - m) ^ (γ - 1) * deriv w h * (2 * Real.exp (g * z 2) * (z 1 - m)) +
        (z 1 - m) ^ γ * (deriv (deriv w) h * (2 * Real.exp (g * z 2) * (z 1 - m)) ^ 2 +
          deriv w h * (2 * Real.exp (g * z 2))))) z := by
    have hym := sub_pos.mpr hy
    have ha := ((hasSpatialDerivAt_const 1 γ z).mul
      (((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).rpow_const
        (γ - 1) hym)).mul ((dh1 z).deriv_comp (hw1 _ (hpos z hy)))
    have hb := ((((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).rpow_const
        γ hym).mul ((dh1 z).deriv_comp hw2)).mul ddh1_1
    refine ((hasSpatialDerivAt_const_of_indep (i := 1) (u := fun s ↦ s 0 ^ b)
        (fun τ ↦ by simp)).mul (ha.add hb)).congr_deriv ?_
    ring
  have hx0 : z 0 ≠ 0 := hx.ne'
  have hym : z 1 - m ≠ 0 := (sub_pos.mpr hy).ne'
  have hxb : z 0 ^ b ≠ 0 := (Real.rpow_pos_of_pos hx b).ne'
  have hyγ : (z 1 - m) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hy) γ).ne'
  have hp1 : z 0 ^ (b - 1) = z 0 ^ b / z 0 := Real.rpow_sub_one hx0 b
  have hp2 : z 0 ^ (b - 1 - 1) = z 0 ^ b / z 0 ^ 2 := by
    rw [Real.rpow_sub_one hx0 (b - 1), hp1]; field_simp [hx0]
  have hg1 : (z 1 - m) ^ (γ - 1) = (z 1 - m) ^ γ / (z 1 - m) := Real.rpow_sub_one hym γ
  have hg2 : (z 1 - m) ^ (γ - 1 - 1) = (z 1 - m) ^ γ / (z 1 - m) ^ 2 := by
    rw [Real.rpow_sub_one hym (γ - 1), hg1]; field_simp [hym]
  rw [bsmReciprocalPde_def, jet3Ext_def, recipNonzeroAnsatz3_def, recipNonzeroOde3_def]
  dsimp only
  rw [(du0 z hzU).spatialPartial_eq, (du1 z hzU).spatialPartial_eq, du2.spatialPartial_eq,
    spatialPartial_eq_of_forall_mem (isOpen_posXgtY_quad m) hzU du0 du00,
    spatialPartial_eq_of_forall_mem (isOpen_posXgtY_quad m) hzU du1 du10,
    spatialPartial_eq_of_forall_mem (isOpen_posXgtY_quad m) hzU du1 du11,
    hp1, hp2, hg1, hg2]
  dsimp only [h, γ]
  field_simp [hx0, hym, hxb, hyγ, hg]
  ring

/-- Any twice-differentiable solution `w` of `recipNonzeroOde3` yields a solution
`recipNonzeroAnsatz3` of `bsmReciprocalPde` on `0 < x`, `m < y` when `g ≠ 0`. -/
theorem bsmReciprocalPde_recipNonzeroAnsatz3_eq_zero (r ρ m beta k g b : ℝ) (hg : g ≠ 0)
    {w : ℝ → ℝ} (hw1 : ∀ y, 0 < y → DifferentiableAt ℝ w y) {z : Fin 3 → ℝ} (hx : 0 < z 0)
    (hy : m < z 1) (hw2 : DifferentiableAt ℝ (deriv w) (Real.exp (g * z 2) * (z 1 - m) ^ 2))
    (hode : recipNonzeroOde3 r ρ beta k g b w (Real.exp (g * z 2) * (z 1 - m) ^ 2) = 0) :
    bsmReciprocalPde r ρ m beta k g (jet3Ext (recipNonzeroAnsatz3 r g b m w) z) = 0 := by
  rw [bsmReciprocalPde_recipNonzeroAnsatz3 r ρ m beta k g b hg hw1 hx hy hw2, hode, mul_zero]

end Papers.arxiv_2212_12476
