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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Reciprocal-Volatility Subalgebras 2.3.3 and 2.3.4 (`g = 0`)

Formalization of Subalgebras 2.3.3 `{X₂ + b X₃, X₅}` and 2.3.4 `{X₄, X₅}` in Subsection 2.3 of
L.N. Bakirova, M.A. Shurygina, and V.V. Shurygin, jr., *Symmetries of the Black-Scholes-Merton
equation for European options* (`arXiv:2212.12476v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Subalgebra 2.3.3 (`{X₂ + b X₃, X₅}`): `recipZeroAnsatz3`, `recipZeroAnsatz3_invariant`,
  `recipZeroOde3`, `bsmReciprocalPde_recipZeroAnsatz3`, `bsmReciprocalPde_recipZeroAnsatz3_eq_zero`,
  `recipZeroPowerExpSol`, `recipZeroOde3_powerExpSol`, `bsmReciprocalPde_recipZeroPowerExpSol`.
- Subalgebra 2.3.4 (`{X₄, X₅}`): `recipZeroAnsatz4`, `recipZeroAnsatz4_invariant`,
  `recipZeroOde4`, `bsmReciprocalPde_recipZeroAnsatz4`, `bsmReciprocalPde_recipZeroAnsatz4_eq_zero`,
  `recipZeroExpSol`, `recipZeroOde4_expSol`, `bsmReciprocalPde_recipZeroExpSol`.

## Source correspondence

`main.tex` (`arXiv:2212.12476v1`, Subsection 2.3):
- Subalgebra `{X₂ + b X₃, X₅}` (`main.tex:612-645`).
- Subalgebra `{X₄, X₅}` (`main.tex:648-657`, `664`).

## Formalization Notes

- In `main.tex:623`, the denominator in the first term of `φ(t, y)` is `2 β² t` rather than `2 β t`.
- In `main.tex:633`, the `h² w` coefficient in the reduced ODE for `{X₂ + b X₃, X₅}` has
  `+ ρ β` (`4 k b (k (b - 1) - k b ρ² + ρ β)`) rather than `- ρ β`, matching the PDE substitution
  and the `+ 4 b k β ρ` term of `main.tex:644`.
- In `main.tex:639`, the exponential denominator is `2 β² h` rather than `β² h`.
- In `main.tex:664`, the coefficient of `w'` in the reduced ODE for `{X₄, X₅}` is
  `-k β (k + β ρ - 2 k ρ²)` rather than `+k β (k + β ρ - 2 k ρ²)`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2212_12476

open Manifold

private lemma rpow_sub_two {x : ℝ} (hx : x ≠ 0) (p : ℝ) :
    x ^ (p - 1 - 1) = x ^ p / x ^ 2 := by
  rw [Real.rpow_sub_one hx (p - 1), Real.rpow_sub_one hx p]; field_simp [hx]

private lemma isOpen_quadrant (m : ℝ) :
    IsOpen {q : Fin 3 → ℝ | 0 < q 0 ∧ m < q 1 ∧ 0 < q 2} :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt continuous_const (continuous_apply 2)))

private lemma indep {i : Fin 3} (u : (Fin 3 → ℝ) → ℝ) {z : Fin 3 → ℝ}
    (h : ∀ τ : ℝ, u (z + τ • Pi.single i 1) = u z) : HasSpatialDerivAt i u 0 z :=
  hasSpatialDerivAt_const_of_indep h

private lemma diffAt_div {f g : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hgz : g z ≠ 0) :
    DifferentiableAt ℝ (fun q ↦ f q / g q) z := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hgz)

private lemma HasSpatialDerivAt.eq_of {i : Fin 3} {u v : (Fin 3 → ℝ) → ℝ} {d : ℝ}
    {z : Fin 3 → ℝ} (hv : HasSpatialDerivAt i v d z)
    (h : ∀ τ : ℝ, u (z + τ • Pi.single i 1) = v (z + τ • Pi.single i 1)) :
    HasSpatialDerivAt i u d z :=
  hasSpatialDerivAt_of_eq h hv

/-! ### Subalgebra 2.3.3 `{X₂ + b X₃, X₅}` (`main.tex:612-645`) -/

/-- Invariant ansatz
`u(x, y, t) = x^b (y - m)^{-1/2 - b ρ k / β} *`
`exp(y (y - m) / (2 β² t) - r (b - 1) t y / (y - m)) w(t / (y - m))`
for `{X₂ + b X₃, X₅}` (`main.tex:616-625`, repaired `2 β² t`). -/
@[expose] noncomputable def recipZeroAnsatz3 (r ρ m beta k b : ℝ) (w : ℝ → ℝ)
    (z : Fin 3 → ℝ) : ℝ :=
  z 0 ^ b * (z 1 - m) ^ (-(1 / 2 : ℝ) - b * ρ * k / beta) *
    Real.exp (z 1 * (z 1 - m) / (2 * beta ^ 2 * z 2) - r * (b - 1) * z 2 * z 1 / (z 1 - m)) *
    w (z 2 / (z 1 - m))

lemma recipZeroAnsatz3_def (r ρ m beta k b : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) :
    recipZeroAnsatz3 r ρ m beta k b w z =
      z 0 ^ b * (z 1 - m) ^ (-(1 / 2 : ℝ) - b * ρ * k / beta) *
        Real.exp (z 1 * (z 1 - m) / (2 * beta ^ 2 * z 2) - r * (b - 1) * z 2 * z 1 / (z 1 - m)) *
        w (z 2 / (z 1 - m)) := rfl

private lemma ansatz3_derivs (r ρ m beta k b : ℝ) (hbeta : beta ≠ 0) {q : Fin 3 → ℝ}
    (hq0 : 0 < q 0) (hq1 : m < q 1) (hq2 : q 2 ≠ 0) :
    let γ := -(1 / 2 : ℝ) - b * ρ * k / beta
    let φf : (Fin 3 → ℝ) → ℝ :=
      fun s ↦ s 1 * (s 1 - m) / (2 * beta ^ 2 * s 2) - r * (b - 1) * s 2 * s 1 / (s 1 - m)
    let A : (Fin 3 → ℝ) → ℝ := fun s ↦ s 0 ^ b * (s 1 - m) ^ γ * Real.exp (φf s)
    let H : (Fin 3 → ℝ) → ℝ := fun s ↦ s 2 / (s 1 - m)
    let dφ1 := (2 * q 1 - m) / (2 * beta ^ 2 * q 2) + m * r * (b - 1) * q 2 / (q 1 - m) ^ 2
    let dφ2 := -q 1 * (q 1 - m) / (2 * beta ^ 2 * q 2 ^ 2) - r * (b - 1) * q 1 / (q 1 - m)
    HasSpatialDerivAt 1 φf dφ1 q ∧
      HasSpatialDerivAt 0 A (b * q 0 ^ (b - 1) * (q 1 - m) ^ γ * Real.exp (φf q)) q ∧
      HasSpatialDerivAt 1 A (q 0 ^ b *
        (γ * (q 1 - m) ^ (γ - 1) + (q 1 - m) ^ γ * dφ1) * Real.exp (φf q)) q ∧
      HasSpatialDerivAt 2 A (q 0 ^ b * (q 1 - m) ^ γ * (Real.exp (φf q) * dφ2)) q ∧
      HasSpatialDerivAt 1 H (-q 2 / (q 1 - m) ^ 2) q ∧ HasSpatialDerivAt 2 H (1 / (q 1 - m)) q := by
  intro γ φf A H dφ1 dφ2
  have hqm : 0 < q 1 - m := sub_pos.mpr hq1
  have hdφ1 : HasSpatialDerivAt 1 φf dφ1 q := by
    have h1 := ((hasSpatialDerivAt_coord_self 1 q).mul
      ((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 m q))).div_const
      (2 * beta ^ 2 * q 2)
    have h2 := ((hasSpatialDerivAt_const 1 (r * (b - 1) * q 2) q).mul
      (hasSpatialDerivAt_coord_self 1 q)).div
      ((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 m q)) hqm.ne'
    refine (hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [φf]; simp) (h1.sub h2)).congr_deriv ?_
    dsimp only [dφ1]; field_simp [hqm.ne', hq2, hbeta]; ring
  have hdφ2 : HasSpatialDerivAt 2 φf dφ2 q := by
    have h1 := (hasSpatialDerivAt_const 2 (q 1 * (q 1 - m)) q).div
      ((hasSpatialDerivAt_const 2 (2 * beta ^ 2) q).mul (hasSpatialDerivAt_coord_self 2 q))
      (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hbeta)) hq2)
    have h2 := (((hasSpatialDerivAt_const 2 (r * (b - 1)) q).mul
      (hasSpatialDerivAt_coord_self 2 q)).mul (hasSpatialDerivAt_const 2 (q 1) q)).div_const
      (q 1 - m)
    refine (hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [φf]; simp) (h1.sub h2)).congr_deriv ?_
    dsimp only [dφ2]; field_simp [hqm.ne', hq2, hbeta]; ring
  refine ⟨hdφ1, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((((hasSpatialDerivAt_coord_self 0 q).rpow_const b hq0).mul
      (indep (fun s ↦ (s 1 - m) ^ γ) fun τ ↦ by simp)).mul
      (indep (fun s ↦ Real.exp (φf s)) fun τ ↦ by simp [φf])).congr_deriv (by ring)
  · exact (hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [A]; ring)
      ((indep (fun s ↦ s 0 ^ b) fun τ ↦ by simp).mul
        ((((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 m q)).rpow_const
          γ hqm).mul hdφ1.exp))).congr_deriv (by ring)
  · exact ((indep (fun s ↦ s 0 ^ b * (s 1 - m) ^ γ) fun τ ↦ by simp).mul
      hdφ2.exp).congr_deriv (by ring)
  · exact (hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [H]; simp)
      ((hasSpatialDerivAt_const 1 (q 2) q).div
        ((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 m q))
        hqm.ne')).congr_deriv (by ring)
  · exact hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [H]; simp)
      (((hasSpatialDerivAt_coord_self 2 q).div_const (q 1 - m)).congr_deriv (by ring))

/-- Subalgebra `{X₂ + b X₃, X₅}` invariance of `recipZeroAnsatz3`. -/
theorem recipZeroAnsatz3_invariant (r ρ m beta k b : ℝ) (hbeta : beta ≠ 0) {w : ℝ → ℝ}
    {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1) (ht : 0 < z 2)
    (hw : DifferentiableAt ℝ w (z 2 / (z 1 - m))) :
    (bsmX2 + b • bsmX3).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipZeroAnsatz3 r ρ m beta k b w q.1) z
        (recipZeroAnsatz3 r ρ m beta k b w z) = 0 ∧
      (bsmRecipZeroX5 r ρ m beta k).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipZeroAnsatz3 r ρ m beta k b w q.1) z
        (recipZeroAnsatz3 r ρ m beta k b w z) = 0 := by
  let γ := -(1 / 2 : ℝ) - b * ρ * k / beta
  have hym : 0 < z 1 - m := sub_pos.mpr hy
  have ⟨_, hdA0, hdA1, hdA2, hdH1, hdH2⟩ := ansatz3_derivs r ρ m beta k b hbeta hx hy ht.ne'
  have hdiff : DifferentiableAt ℝ (recipZeroAnsatz3 r ρ m beta k b w) z := by
    have h0 := (diffAt_coord 0 z).rpow_const (p := b) (Or.inl hx.ne')
    have h1 := ((diffAt_coord 1 z).sub_const m).rpow_const (p := γ) (Or.inl hym.ne')
    have hφ1 := diffAt_div ((diffAt_coord 1 z).fun_mul ((diffAt_coord 1 z).sub_const m))
      ((diffAt_coord 2 z).const_mul (2 * beta ^ 2)) (by positivity)
    have hφ2 := diffAt_div
      (((diffAt_coord 2 z).const_mul (r * (b - 1))).fun_mul (diffAt_coord 1 z))
      ((diffAt_coord 1 z).sub_const m) hym.ne'
    have hH := diffAt_div (diffAt_coord 2 z) ((diffAt_coord 1 z).sub_const m) hym.ne'
    exact ((h0.fun_mul h1).fun_mul (hφ1.fun_sub hφ2).exp).fun_mul (hw.comp z hH)
  have d0 := (hdA0.mul (indep (fun q ↦ w (q 2 / (q 1 - m))) fun τ ↦ by simp)).eq_of
    (u := recipZeroAnsatz3 r ρ m beta k b w) (fun _ ↦ rfl)
  have d1 := (hdA1.mul (hdH1.deriv_comp hw)).eq_of
    (u := recipZeroAnsatz3 r ρ m beta k b w) (fun _ ↦ rfl)
  have d2 := (hdA2.mul (hdH2.deriv_comp hw)).eq_of
    (u := recipZeroAnsatz3 r ρ m beta k b w) (fun _ ↦ rfl)
  rw [actionBase_sub_graph hdiff, actionBase_sub_graph hdiff]
  refine ⟨?_, ?_⟩
  · simp only [ScalarPdeVectorField.add_eta, ScalarPdeVectorField.smul_eta,
      ScalarPdeVectorField.add_xi, ScalarPdeVectorField.smul_xi, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, bsmX2_eta, bsmX3_eta, bsmX2_xi, bsmX3_xi, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, d0.spatialPartial_eq, recipZeroAnsatz3_def, Real.rpow_sub_one hx.ne' b]
    field_simp [hx.ne']; ring
  · simp only [bsmRecipZeroX5_eta, bsmRecipZeroX5_xi, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      d0.spatialPartial_eq, d1.spatialPartial_eq, d2.spatialPartial_eq, recipZeroAnsatz3_def,
      Real.rpow_sub_one hx.ne' b]
    rw [Real.rpow_sub_one hym.ne' (-(1 / 2 : ℝ) - b * ρ * k / beta)]
    field_simp [hx.ne', hym.ne', ht.ne', hbeta]; ring

/-- Reduced second-order ODE (`main.tex:628-635`, repaired `+ ρ β`) for `{X₂ + b X₃, X₅}`. -/
@[expose] noncomputable def recipZeroOde3 (r ρ m beta k b : ℝ) (w : ℝ → ℝ) (h : ℝ) : ℝ :=
  4 * beta ^ 4 * h ^ 4 * deriv (deriv w) h -
    4 * beta ^ 2 * h ^ 2 * (2 * beta ^ 2 * r * m * (b - 1) * h ^ 2 - 3 * beta ^ 2 * h + m) *
      deriv w h +
    (4 * beta ^ 4 * r ^ 2 * m ^ 2 * (b - 1) ^ 2 * h ^ 4 -
      12 * beta ^ 4 * r * m * (b - 1) * h ^ 3 +
      beta ^ 2 * (4 * k * b * (k * (b - 1) - k * b * ρ ^ 2 + ρ * beta) +
        4 * m ^ 2 * r * (b - 1) + 3 * beta ^ 2) * h ^ 2 -
      2 * beta ^ 2 * m * h + m ^ 2) * w h

lemma recipZeroOde3_def (r ρ m beta k b : ℝ) (w : ℝ → ℝ) (h : ℝ) :
    recipZeroOde3 r ρ m beta k b w h =
      4 * beta ^ 4 * h ^ 4 * deriv (deriv w) h -
        4 * beta ^ 2 * h ^ 2 * (2 * beta ^ 2 * r * m * (b - 1) * h ^ 2 - 3 * beta ^ 2 * h + m) *
          deriv w h +
        (4 * beta ^ 4 * r ^ 2 * m ^ 2 * (b - 1) ^ 2 * h ^ 4 -
          12 * beta ^ 4 * r * m * (b - 1) * h ^ 3 +
          beta ^ 2 * (4 * k * b * (k * (b - 1) - k * b * ρ ^ 2 + ρ * beta) +
            4 * m ^ 2 * r * (b - 1) + 3 * beta ^ 2) * h ^ 2 -
          2 * beta ^ 2 * m * h + m ^ 2) * w h := rfl

private lemma bsmReciprocalPde_recipZeroAnsatz3_on (r ρ m beta k b : ℝ) (hbeta : beta ≠ 0)
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {w : ℝ → ℝ} {z : Fin 3 → ℝ} (hzU : z ∈ U)
    (hUdom : ∀ q ∈ U, 0 < q 0 ∧ m < q 1 ∧ 0 < q 2)
    (hw1 : ∀ q ∈ U, DifferentiableAt ℝ w (q 2 / (q 1 - m)))
    (hw2 : DifferentiableAt ℝ (deriv w) (z 2 / (z 1 - m))) :
    let γ := -(1 / 2 : ℝ) - b * ρ * k / beta
    let φ := z 1 * (z 1 - m) / (2 * beta ^ 2 * z 2) - r * (b - 1) * z 2 * z 1 / (z 1 - m)
    let h := z 2 / (z 1 - m)
    bsmReciprocalPde r ρ m beta k 0 (jet3Ext (recipZeroAnsatz3 r ρ m beta k b w) z) =
      (z 0 ^ b * (z 1 - m) ^ γ * Real.exp φ / (8 * beta ^ 2 * (z 1 - m) ^ 2 * h ^ 2)) *
        recipZeroOde3 r ρ m beta k b w h := by
  intro γ φ h
  obtain ⟨hx, hy, ht⟩ := hUdom z hzU
  have hym : 0 < z 1 - m := sub_pos.mpr hy
  let φf : (Fin 3 → ℝ) → ℝ :=
    fun s ↦ s 1 * (s 1 - m) / (2 * beta ^ 2 * s 2) - r * (b - 1) * s 2 * s 1 / (s 1 - m)
  let A : (Fin 3 → ℝ) → ℝ := fun q ↦ q 0 ^ b * (q 1 - m) ^ γ * Real.exp (φf q)
  let H : (Fin 3 → ℝ) → ℝ := fun q ↦ q 2 / (q 1 - m)
  let A0 : (Fin 3 → ℝ) → ℝ := fun q ↦ b * q 0 ^ (b - 1) * (q 1 - m) ^ γ * Real.exp (φf q)
  let A1 : (Fin 3 → ℝ) → ℝ := fun q ↦ q 0 ^ b *
    (γ * (q 1 - m) ^ (γ - 1) +
      (q 1 - m) ^ γ *
        ((2 * q 1 - m) / (2 * beta ^ 2 * q 2) + m * r * (b - 1) * q 2 / (q 1 - m) ^ 2)) *
    Real.exp (φf q)
  let H1 : (Fin 3 → ℝ) → ℝ := fun q ↦ -q 2 / (q 1 - m) ^ 2
  have hd_z := ansatz3_derivs r ρ m beta k b hbeta hx hy ht.ne'
  have ddφ1 : HasSpatialDerivAt 1
      (fun q : Fin 3 → ℝ ↦
        (2 * q 1 - m) / (2 * beta ^ 2 * q 2) + m * r * (b - 1) * q 2 / (q 1 - m) ^ 2)
      (1 / (beta ^ 2 * z 2) - 2 * m * r * (b - 1) * z 2 / (z 1 - m) ^ 3) z := by
    have h1 := (((hasSpatialDerivAt_const 1 2 z).mul (hasSpatialDerivAt_coord_self 1 z)).sub
      (hasSpatialDerivAt_const 1 m z)).div_const (2 * beta ^ 2 * z 2)
    have hden := ((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).pow 2
    have h2 := (hasSpatialDerivAt_const 1 (m * r * (b - 1) * z 2) z).div hden
      (pow_ne_zero 2 hym.ne')
    exact (hasSpatialDerivAt_of_eq (fun τ ↦ by simp) (h1.add h2)).congr_deriv (by
      norm_num; field_simp [hym.ne', ht.ne', hbeta]; ring)
  have hH11 : HasSpatialDerivAt 1 H1 (2 * z 2 / (z 1 - m) ^ 3) z := by
    have hden := ((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).pow 2
    exact (hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [H1]; simp)
      ((hasSpatialDerivAt_const 1 (-z 2) z).div hden (pow_ne_zero 2 hym.ne'))).congr_deriv (by
      norm_num; field_simp [hym.ne'])
  have hA11 : HasSpatialDerivAt 1 A1
      (z 0 ^ b * (((γ * (γ - 1) * (z 1 - m) ^ (γ - 1 - 1) +
          γ * (z 1 - m) ^ (γ - 1) *
            ((2 * z 1 - m) / (2 * beta ^ 2 * z 2) + m * r * (b - 1) * z 2 / (z 1 - m) ^ 2) +
          (z 1 - m) ^ γ *
            (1 / (beta ^ 2 * z 2) - 2 * m * r * (b - 1) * z 2 / (z 1 - m) ^ 3)) +
        (γ * (z 1 - m) ^ (γ - 1) +
          (z 1 - m) ^ γ *
            ((2 * z 1 - m) / (2 * beta ^ 2 * z 2) + m * r * (b - 1) * z 2 / (z 1 - m) ^ 2)) *
          ((2 * z 1 - m) / (2 * beta ^ 2 * z 2) + m * r * (b - 1) * z 2 / (z 1 - m) ^ 2)) *
        Real.exp (φf z))) z := by
    have hpow := ((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).rpow_const
      γ hym
    have hcoef := ((hasSpatialDerivAt_const 1 γ z).mul
      (((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).rpow_const
        (γ - 1) hym)).add (hpow.mul ddφ1)
    exact (hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [A1]; ring)
      ((indep (fun s ↦ s 0 ^ b) fun τ ↦ by simp).mul (hcoef.mul hd_z.1.exp))).congr_deriv
      (by ring)
  have hdz := fun q hq ↦ ansatz3_derivs r ρ m beta k b hbeta
    (hUdom q hq).1 (hUdom q hq).2.1 (hUdom q hq).2.2.ne'
  have hmul := bsmReciprocalPde_jet3Ext_mul_comp r ρ m beta k 0 hU hzU
    hw1 hw2 (A := A) (H := H) (A0 := A0) (A1 := A1) (A2 := _)
    (A00 := b * (b - 1) * z 0 ^ (b - 1 - 1) * (z 1 - m) ^ γ * Real.exp (φf z))
    (A10 := b * z 0 ^ (b - 1) * (γ * (z 1 - m) ^ (γ - 1) +
      (z 1 - m) ^ γ *
        ((2 * z 1 - m) / (2 * beta ^ 2 * z 2) + m * r * (b - 1) * z 2 / (z 1 - m) ^ 2)) *
      Real.exp (φf z))
    (A11 := _) (H0 := fun _ ↦ 0) (H1 := H1) (H2 := 1 / (z 1 - m))
    (H00 := 0) (H10 := 0) (H11 := 2 * z 2 / (z 1 - m) ^ 3)
    (fun q hq ↦ (hdz q hq).2.1) (fun q hq ↦ (hdz q hq).2.2.1) hd_z.2.2.2.1
    (((((hasSpatialDerivAt_const 0 b z).mul
      ((hasSpatialDerivAt_coord_self 0 z).rpow_const (b - 1) hx)).mul
      (indep (fun s ↦ (s 1 - m) ^ γ) fun τ ↦ by simp)).mul
      (indep (fun s ↦ Real.exp (φf s)) fun τ ↦ by simp [φf])).congr_deriv (by ring))
    ((hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [A1]; ring)
      (((hasSpatialDerivAt_coord_self 0 z).rpow_const b hx).mul
        (indep (fun s ↦ (γ * (s 1 - m) ^ (γ - 1) + (s 1 - m) ^ γ *
          ((2 * s 1 - m) / (2 * beta ^ 2 * s 2) + m * r * (b - 1) * s 2 / (s 1 - m) ^ 2)) *
          Real.exp (φf s)) fun τ ↦ by simp [φf]))).congr_deriv (by ring))
    hA11 (fun q _ ↦ indep H fun τ ↦ by simp [H]) (fun q hq ↦ (hdz q hq).2.2.2.2.1)
    hd_z.2.2.2.2.2 (hasSpatialDerivAt_const 0 0 z) (indep H1 fun τ ↦ by simp [H1]) hH11
  have hxb : z 0 ^ b ≠ 0 := (Real.rpow_pos_of_pos hx b).ne'
  have hyγ : (z 1 - m) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hym γ).ne'
  rw [show recipZeroAnsatz3 r ρ m beta k b w = fun q ↦ A q * w (H q) from rfl,
    hmul, recipZeroOde3_def]
  dsimp only [A, H, A0, A1, H1, φf]
  rw [Real.rpow_sub_one hx.ne' b, rpow_sub_two hx.ne' b,
    Real.rpow_sub_one hym.ne' γ, rpow_sub_two hym.ne' γ]
  set w0 := w (z 2 / (z 1 - m))
  set w1 := deriv w (z 2 / (z 1 - m))
  set w2 := deriv (deriv w) (z 2 / (z 1 - m))
  dsimp only [φ, h, γ]; field_simp [hx.ne', hym.ne', ht.ne', hxb, hyγ, hbeta]; ring

/-- Exact PDE-to-ODE reduction identity for `{X₂ + b X₃, X₅}` (`main.tex:628-635`,
repaired `+ ρ β`). -/
theorem bsmReciprocalPde_recipZeroAnsatz3 (r ρ m beta k b : ℝ) (hbeta : beta ≠ 0) {w : ℝ → ℝ}
    (hw1 : ∀ y, 0 < y → DifferentiableAt ℝ w y) {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1)
    (ht : 0 < z 2) (hw2 : DifferentiableAt ℝ (deriv w) (z 2 / (z 1 - m))) :
    let γ := -(1 / 2 : ℝ) - b * ρ * k / beta
    let φ := z 1 * (z 1 - m) / (2 * beta ^ 2 * z 2) - r * (b - 1) * z 2 * z 1 / (z 1 - m)
    let h := z 2 / (z 1 - m)
    bsmReciprocalPde r ρ m beta k 0 (jet3Ext (recipZeroAnsatz3 r ρ m beta k b w) z) =
      (z 0 ^ b * (z 1 - m) ^ γ * Real.exp φ / (8 * beta ^ 2 * (z 1 - m) ^ 2 * h ^ 2)) *
        recipZeroOde3 r ρ m beta k b w h :=
  bsmReciprocalPde_recipZeroAnsatz3_on r ρ m beta k b hbeta (isOpen_quadrant m) ⟨hx, hy, ht⟩
    (fun _ hq ↦ hq) (fun _ hq ↦ hw1 _ (div_pos hq.2.2 (sub_pos.mpr hq.2.1))) hw2

/-- Any twice-differentiable solution `w` of `recipZeroOde3` yields a solution
`recipZeroAnsatz3` of `bsmReciprocalPde` on `0 < x`, `m < y`, `0 < t` when `beta ≠ 0`. -/
theorem bsmReciprocalPde_recipZeroAnsatz3_eq_zero (r ρ m beta k b : ℝ) (hbeta : beta ≠ 0)
    {w : ℝ → ℝ} (hw1 : ∀ y, 0 < y → DifferentiableAt ℝ w y) {z : Fin 3 → ℝ} (hx : 0 < z 0)
    (hy : m < z 1) (ht : 0 < z 2) (hw2 : DifferentiableAt ℝ (deriv w) (z 2 / (z 1 - m)))
    (hode : recipZeroOde3 r ρ m beta k b w (z 2 / (z 1 - m)) = 0) :
    bsmReciprocalPde r ρ m beta k 0 (jet3Ext (recipZeroAnsatz3 r ρ m beta k b w) z) = 0 := by
  rw [bsmReciprocalPde_recipZeroAnsatz3 r ρ m beta k b hbeta hw1 hx hy ht hw2, hode, mul_zero]

/-- Closed-form power-exponential solution (`main.tex:639-644`, repaired `2 β² h` in
exponent) of `recipZeroOde3`. -/
@[expose] noncomputable def recipZeroPowerExpSol (r m beta b C₁ C₂ lam1 lam2 : ℝ) (h : ℝ) : ℝ :=
  (C₁ * h ^ lam1 + C₂ * h ^ lam2) *
    Real.exp (m * (2 * r * beta ^ 2 * (b - 1) * h ^ 2 - 1) / (2 * beta ^ 2 * h))

lemma recipZeroPowerExpSol_def (r m beta b C₁ C₂ lam1 lam2 h : ℝ) :
    recipZeroPowerExpSol r m beta b C₁ C₂ lam1 lam2 h =
      (C₁ * h ^ lam1 + C₂ * h ^ lam2) *
        Real.exp (m * (2 * r * beta ^ 2 * (b - 1) * h ^ 2 - 1) / (2 * beta ^ 2 * h)) := rfl

private lemma recipZeroPowerExpSol_hasDerivAt (r m beta b C₁ C₂ lam1 lam2 : ℝ)
    (hbeta : beta ≠ 0) {t : ℝ} (ht : 0 < t) :
    let ψ : ℝ → ℝ := fun s ↦ m * (2 * r * beta ^ 2 * (b - 1) * s ^ 2 - 1) / (2 * beta ^ 2 * s)
    let P : ℝ → ℝ := fun s ↦ C₁ * s ^ lam1 + C₂ * s ^ lam2
    let P1 : ℝ → ℝ := fun s ↦ C₁ * lam1 * s ^ (lam1 - 1) + C₂ * lam2 * s ^ (lam2 - 1)
    let dψ : ℝ → ℝ := fun s ↦ m * r * (b - 1) + m / (2 * beta ^ 2 * s ^ 2)
    HasDerivAt ψ (dψ t) t ∧ HasDerivAt P (P1 t) t ∧
      HasDerivAt (recipZeroPowerExpSol r m beta b C₁ C₂ lam1 lam2)
        ((P1 t + P t * dψ t) * Real.exp (ψ t)) t := by
  intro ψ P P1 dψ
  have hψ : HasDerivAt ψ (dψ t) t := by
    have hnum := ((((hasDerivAt_id' t).fun_pow 2).const_mul (2 * r * beta ^ 2 * (b - 1))).sub_const
      1).const_mul m
    refine (hnum.div ((hasDerivAt_id' t).const_mul (2 * beta ^ 2)) (by positivity)).congr_deriv ?_
    norm_num; dsimp only [dψ]; field_simp [ht.ne', hbeta]; ring
  have hP : HasDerivAt P (P1 t) t :=
    ((((hasDerivAt_id' t).rpow_const (p := lam1) (Or.inl ht.ne')).const_mul C₁).add
      (((hasDerivAt_id' t).rpow_const (p := lam2) (Or.inl ht.ne')).const_mul C₂)).congr_deriv
      (by dsimp only [P1]; ring)
  exact ⟨hψ, hP, (hP.fun_mul hψ.exp).congr_deriv (by ring)⟩

private lemma recipZeroPowerExpSol_hasDerivAt2 (r m beta b C₁ C₂ lam1 lam2 : ℝ)
    (hbeta : beta ≠ 0) {h : ℝ} (hh : 0 < h) :
    let ψ : ℝ → ℝ := fun t ↦ m * (2 * r * beta ^ 2 * (b - 1) * t ^ 2 - 1) / (2 * beta ^ 2 * t)
    let P : ℝ → ℝ := fun t ↦ C₁ * t ^ lam1 + C₂ * t ^ lam2
    let P1 : ℝ → ℝ := fun t ↦ C₁ * lam1 * t ^ (lam1 - 1) + C₂ * lam2 * t ^ (lam2 - 1)
    let dψ : ℝ → ℝ := fun t ↦ m * r * (b - 1) + m / (2 * beta ^ 2 * t ^ 2)
    HasDerivAt (deriv (recipZeroPowerExpSol r m beta b C₁ C₂ lam1 lam2))
      (((C₁ * lam1 * (lam1 - 1) * h ^ (lam1 - 1 - 1) +
          C₂ * lam2 * (lam2 - 1) * h ^ (lam2 - 1 - 1)) +
        (P1 h * dψ h + P h * (-m / (beta ^ 2 * h ^ 3)))) * Real.exp (ψ h) +
       (P1 h + P h * dψ h) * (Real.exp (ψ h) * dψ h)) h := by
  intro ψ P P1 dψ
  have hd := recipZeroPowerExpSol_hasDerivAt r m beta b C₁ C₂ lam1 lam2 hbeta hh
  have hd1_ev : deriv (recipZeroPowerExpSol r m beta b C₁ C₂ lam1 lam2) =ᶠ[𝓝 h]
      fun t ↦ (P1 t + P t * dψ t) * Real.exp (ψ t) := by
    filter_upwards [eventually_gt_nhds hh] with t ht
    exact (recipZeroPowerExpSol_hasDerivAt r m beta b C₁ C₂ lam1 lam2 hbeta ht).2.2.deriv
  have hP1 : HasDerivAt P1
      (C₁ * lam1 * (lam1 - 1) * h ^ (lam1 - 1 - 1) +
        C₂ * lam2 * (lam2 - 1) * h ^ (lam2 - 1 - 1)) h :=
    ((((hasDerivAt_id' h).rpow_const (p := lam1 - 1) (Or.inl hh.ne')).const_mul
        (C₁ * lam1)).add
      (((hasDerivAt_id' h).rpow_const (p := lam2 - 1) (Or.inl hh.ne')).const_mul
        (C₂ * lam2))).congr_deriv (by ring)
  have hdψ : HasDerivAt dψ (-m / (beta ^ 2 * h ^ 3)) h := by
    refine ((hasDerivAt_const h (m * r * (b - 1))).add
      ((hasDerivAt_const h m).div (((hasDerivAt_id' h).fun_pow 2).const_mul (2 * beta ^ 2))
        (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hbeta))
          (pow_ne_zero 2 hh.ne')))).congr_deriv ?_
    norm_num; field_simp [hh.ne', hbeta]
  exact ((hP1.add (hd.2.1.mul hdψ)).mul hd.1.exp).congr_of_eventuallyEq hd1_ev

/-- `recipZeroPowerExpSol` solves `recipZeroOde3` on `0 < h` whenever `lam1, lam2` satisfy the
indicial quadratic `main.tex:643-644`. -/
theorem recipZeroOde3_powerExpSol (r ρ m beta k b C₁ C₂ lam1 lam2 : ℝ) (hbeta : beta ≠ 0)
    (hlam1 : lam1 ^ 2 + 2 * lam1 + (1 / (4 * beta ^ 2)) *
      (4 * (1 - ρ ^ 2) * b ^ 2 * k ^ 2 + 3 * beta ^ 2 - 4 * k ^ 2 * b + 4 * b * k * beta * ρ) = 0)
    (hlam2 : lam2 ^ 2 + 2 * lam2 + (1 / (4 * beta ^ 2)) *
      (4 * (1 - ρ ^ 2) * b ^ 2 * k ^ 2 + 3 * beta ^ 2 - 4 * k ^ 2 * b + 4 * b * k * beta * ρ) = 0)
    {h : ℝ} (hh : 0 < h) :
    recipZeroOde3 r ρ m beta k b (recipZeroPowerExpSol r m beta b C₁ C₂ lam1 lam2) h = 0 := by
  have hd := recipZeroPowerExpSol_hasDerivAt r m beta b C₁ C₂ lam1 lam2 hbeta hh
  have hd2 := recipZeroPowerExpSol_hasDerivAt2 r m beta b C₁ C₂ lam1 lam2 hbeta hh
  rw [recipZeroOde3_def, hd2.deriv, hd.2.2.deriv, recipZeroPowerExpSol_def]
  dsimp only
  set E := Real.exp (m * (2 * r * beta ^ 2 * (b - 1) * h ^ 2 - 1) / (2 * beta ^ 2 * h))
  have hexp_ne : E ≠ 0 := Real.exp_ne_zero _
  rw [Real.rpow_sub_one hh.ne' lam1, rpow_sub_two hh.ne' lam1,
    Real.rpow_sub_one hh.ne' lam2, rpow_sub_two hh.ne' lam2]
  field_simp [hbeta] at hlam1 hlam2
  field_simp [hexp_ne, hh.ne', hbeta]
  linear_combination (4 * C₁ * h ^ lam1 * h ^ 2 * beta ^ 2 * E) * hlam1 +
    (4 * C₂ * h ^ lam2 * h ^ 2 * beta ^ 2 * E) * hlam2

/-- `recipZeroAnsatz3` instantiated with `recipZeroPowerExpSol` solves `bsmReciprocalPde` on
`0 < x`, `m < y`, `0 < t`. -/
theorem bsmReciprocalPde_recipZeroPowerExpSol (r ρ m beta k b C₁ C₂ lam1 lam2 : ℝ)
    (hbeta : beta ≠ 0)
    (hlam1 : lam1 ^ 2 + 2 * lam1 + (1 / (4 * beta ^ 2)) *
      (4 * (1 - ρ ^ 2) * b ^ 2 * k ^ 2 + 3 * beta ^ 2 - 4 * k ^ 2 * b + 4 * b * k * beta * ρ) = 0)
    (hlam2 : lam2 ^ 2 + 2 * lam2 + (1 / (4 * beta ^ 2)) *
      (4 * (1 - ρ ^ 2) * b ^ 2 * k ^ 2 + 3 * beta ^ 2 - 4 * k ^ 2 * b + 4 * b * k * beta * ρ) = 0)
    {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1) (ht : 0 < z 2) :
    bsmReciprocalPde r ρ m beta k 0
      (jet3Ext (recipZeroAnsatz3 r ρ m beta k b
        (recipZeroPowerExpSol r m beta b C₁ C₂ lam1 lam2)) z) = 0 := by
  have hh_pos : 0 < z 2 / (z 1 - m) := div_pos ht (sub_pos.mpr hy)
  exact bsmReciprocalPde_recipZeroAnsatz3_eq_zero r ρ m beta k b hbeta
    (fun _ hy' ↦ (recipZeroPowerExpSol_hasDerivAt r m beta b C₁ C₂ lam1 lam2 hbeta
      hy').2.2.differentiableAt)
    hx hy ht
    (recipZeroPowerExpSol_hasDerivAt2 r m beta b C₁ C₂ lam1 lam2 hbeta hh_pos).differentiableAt
    (recipZeroOde3_powerExpSol r ρ m beta k b C₁ C₂ lam1 lam2 hbeta hlam1 hlam2 hh_pos)

/-! #### 2.3.4 Subalgebra `{X₄, X₅}` (`main.tex:648-657, 664`) -/

/-- Invariant ansatz
`u(x, y, t) = x √(r t) exp((y - m)^2 / (2 β^2 t)) (y - m)^{-1 - k ρ / β} *`
`w(k ρ ln(y - m) + β (r t - ln x))` for `{X₄, X₅}` (`main.tex:652-657`). -/
@[expose] noncomputable def recipZeroAnsatz4 (r ρ m beta k : ℝ) (w : ℝ → ℝ)
    (z : Fin 3 → ℝ) : ℝ :=
  z 0 * Real.sqrt (r * z 2) * Real.exp ((z 1 - m) ^ 2 / (2 * beta ^ 2 * z 2)) *
    (z 1 - m) ^ (-1 - k * ρ / beta) *
    w (k * ρ * Real.log (z 1 - m) + beta * (r * z 2 - Real.log (z 0)))

lemma recipZeroAnsatz4_def (r ρ m beta k : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) :
    recipZeroAnsatz4 r ρ m beta k w z =
      z 0 * Real.sqrt (r * z 2) * Real.exp ((z 1 - m) ^ 2 / (2 * beta ^ 2 * z 2)) *
        (z 1 - m) ^ (-1 - k * ρ / beta) *
        w (k * ρ * Real.log (z 1 - m) + beta * (r * z 2 - Real.log (z 0))) := rfl

private lemma ansatz4_derivs (r ρ m beta k : ℝ) (hbeta : beta ≠ 0) (hr : 0 < r)
    {q : Fin 3 → ℝ} (hq0 : 0 < q 0) (hq1 : m < q 1) (hq2 : 0 < q 2) :
    let γ := -1 - k * ρ / beta
    let φf : (Fin 3 → ℝ) → ℝ := fun s ↦ (s 1 - m) ^ 2 / (2 * beta ^ 2 * s 2)
    let A : (Fin 3 → ℝ) → ℝ :=
      fun s ↦ s 0 * Real.sqrt (r * s 2) * Real.exp (φf s) * (s 1 - m) ^ γ
    let H : (Fin 3 → ℝ) → ℝ :=
      fun s ↦ k * ρ * Real.log (s 1 - m) + beta * (r * s 2 - Real.log (s 0))
    HasSpatialDerivAt 1 φf ((q 1 - m) / (beta ^ 2 * q 2)) q ∧
      HasSpatialDerivAt 0 A (Real.sqrt (r * q 2) * Real.exp (φf q) * (q 1 - m) ^ γ) q ∧
      HasSpatialDerivAt 1 A (q 0 * Real.sqrt (r * q 2) * Real.exp (φf q) *
        ((q 1 - m) / (beta ^ 2 * q 2) * (q 1 - m) ^ γ + γ * (q 1 - m) ^ (γ - 1))) q ∧
      HasSpatialDerivAt 2 A (q 0 * (q 1 - m) ^ γ * Real.exp (φf q) *
        (r / (2 * Real.sqrt (r * q 2)) +
          Real.sqrt (r * q 2) * (-(q 1 - m) ^ 2 / (2 * beta ^ 2 * q 2 ^ 2)))) q ∧
      HasSpatialDerivAt 0 H (-beta / q 0) q ∧
      HasSpatialDerivAt 1 H (k * ρ / (q 1 - m)) q ∧
      HasSpatialDerivAt 2 H (beta * r) q := by
  intro γ φf A H
  have hqm : 0 < q 1 - m := sub_pos.mpr hq1
  have hdφ1 : HasSpatialDerivAt 1 φf ((q 1 - m) / (beta ^ 2 * q 2)) q := by
    refine (hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [φf]; simp)
      ((((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 m q)).pow
        2).div_const (2 * beta ^ 2 * q 2))).congr_deriv ?_
    norm_num; ring
  have hdφ2 : HasSpatialDerivAt 2 φf (-(q 1 - m) ^ 2 / (2 * beta ^ 2 * q 2 ^ 2)) q := by
    refine (hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [φf]; simp)
      ((hasSpatialDerivAt_const 2 ((q 1 - m) ^ 2) q).div
        ((hasSpatialDerivAt_const 2 (2 * beta ^ 2) q).mul (hasSpatialDerivAt_coord_self 2 q))
        (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hbeta)) hq2.ne'))).congr_deriv ?_
    field_simp [hq2.ne', hbeta]; ring
  have hsqrt := ((hasSpatialDerivAt_const 2 r q).mul
    (hasSpatialDerivAt_coord_self 2 q)).sqrt (mul_pos hr hq2).ne'
  refine ⟨hdφ1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((((hasSpatialDerivAt_coord_self 0 q).mul
      (indep (fun s ↦ Real.sqrt (r * s 2)) fun τ ↦ by simp)).mul
      (indep (fun s ↦ Real.exp (φf s)) fun τ ↦ by simp [φf])).mul
      (indep (fun s ↦ (s 1 - m) ^ γ) fun τ ↦ by simp)).congr_deriv (by ring)
  · exact (hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [A]; ring)
      ((indep (fun s ↦ s 0 * Real.sqrt (r * s 2)) fun τ ↦ by simp).mul (hdφ1.exp.mul
        (((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 m q)).rpow_const
          γ hqm)))).congr_deriv (by ring)
  · exact (hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [A]; ring)
      (((indep (fun s ↦ s 0) fun τ ↦ by simp).mul (hsqrt.mul hdφ2.exp)).mul
        (indep (fun s ↦ (s 1 - m) ^ γ) fun τ ↦ by simp))).congr_deriv (by ring)
  · exact ((indep (fun s ↦ k * ρ * Real.log (s 1 - m)) fun τ ↦ by simp).add
      ((hasSpatialDerivAt_const 0 beta q).mul
        ((indep (fun s ↦ r * s 2) fun τ ↦ by simp).sub
          ((hasSpatialDerivAt_coord_self 0 q).log hq0.ne')))).congr_deriv (by ring)
  · exact (((hasSpatialDerivAt_const 1 (k * ρ) q).mul
        (((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 m q)).log hqm.ne')).add
      (indep (fun s ↦ beta * (r * s 2 - Real.log (s 0))) fun τ ↦ by simp)).congr_deriv (by ring)
  · exact ((indep (fun s ↦ k * ρ * Real.log (s 1 - m)) fun τ ↦ by simp).add
      ((hasSpatialDerivAt_const 2 beta q).mul
        (((hasSpatialDerivAt_const 2 r q).mul (hasSpatialDerivAt_coord_self 2 q)).sub
          (indep (fun s ↦ Real.log (s 0)) fun τ ↦ by simp)))).congr_deriv (by ring)

/-- Subalgebra `{X₄, X₅}` invariance of `recipZeroAnsatz4`. -/
theorem recipZeroAnsatz4_invariant (r ρ m beta k : ℝ) (hbeta : beta ≠ 0) (hr : 0 < r)
    {w : ℝ → ℝ} {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1) (ht : 0 < z 2)
    (hw : DifferentiableAt ℝ w
      (k * ρ * Real.log (z 1 - m) + beta * (r * z 2 - Real.log (z 0)))) :
    (bsmRecipZeroX4 r ρ m beta k).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipZeroAnsatz4 r ρ m beta k w q.1) z
        (recipZeroAnsatz4 r ρ m beta k w z) = 0 ∧
      (bsmRecipZeroX5 r ρ m beta k).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipZeroAnsatz4 r ρ m beta k w q.1) z
        (recipZeroAnsatz4 r ρ m beta k w z) = 0 := by
  have hym : 0 < z 1 - m := sub_pos.mpr hy
  have hrt_pos : 0 < r * z 2 := mul_pos hr ht
  have ⟨_, hdA0, hdA1, hdA2, hdH0, hdH1, hdH2⟩ := ansatz4_derivs r ρ m beta k hbeta hr hx hy ht
  have hdiff : DifferentiableAt ℝ (recipZeroAnsatz4 r ρ m beta k w) z := by
    have hs := ((diffAt_coord 2 z).const_mul r).sqrt hrt_pos.ne'
    have hφd := diffAt_div (((diffAt_coord 1 z).sub_const m).fun_pow 2)
      ((diffAt_coord 2 z).const_mul (2 * beta ^ 2)) (by positivity)
    have hgam := ((diffAt_coord 1 z).sub_const m).rpow_const
      (p := -1 - k * ρ / beta) (Or.inl hym.ne')
    have hHd := ((((diffAt_coord 1 z).sub_const m).log hym.ne').const_mul (k * ρ)).fun_add
      ((((diffAt_coord 2 z).const_mul r).fun_sub ((diffAt_coord 0 z).log hx.ne')).const_mul beta)
    exact ((((diffAt_coord 0 z).fun_mul hs).fun_mul hφd.exp).fun_mul hgam).fun_mul (hw.comp z hHd)
  have d0 := (hdA0.mul (hdH0.deriv_comp hw)).eq_of
    (u := recipZeroAnsatz4 r ρ m beta k w) (fun _ ↦ rfl)
  have d1 := (hdA1.mul (hdH1.deriv_comp hw)).eq_of
    (u := recipZeroAnsatz4 r ρ m beta k w) (fun _ ↦ rfl)
  have d2 := (hdA2.mul (hdH2.deriv_comp hw)).eq_of
    (u := recipZeroAnsatz4 r ρ m beta k w) (fun _ ↦ rfl)
  have hsqrt_div : r / (2 * Real.sqrt (r * z 2)) = Real.sqrt (r * z 2) / (2 * z 2) := by
    field_simp [(Real.sqrt_pos.mpr hrt_pos).ne', ht.ne']; rw [Real.sq_sqrt hrt_pos.le]
  rw [actionBase_sub_graph hdiff, actionBase_sub_graph hdiff]
  refine ⟨?_, ?_⟩
  · simp only [bsmRecipZeroX4_eta, bsmRecipZeroX4_xi, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      d0.spatialPartial_eq, d1.spatialPartial_eq, d2.spatialPartial_eq, hsqrt_div,
      recipZeroAnsatz4_def]
    rw [Real.rpow_sub_one hym.ne' (-1 - k * ρ / beta)]
    field_simp [hx.ne', hym.ne', ht.ne', hbeta]; ring
  · simp only [bsmRecipZeroX5_eta, bsmRecipZeroX5_xi, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      d0.spatialPartial_eq, d1.spatialPartial_eq, d2.spatialPartial_eq, hsqrt_div,
      recipZeroAnsatz4_def]
    rw [Real.rpow_sub_one hym.ne' (-1 - k * ρ / beta)]
    field_simp [hx.ne', hym.ne', ht.ne', hbeta]; ring

/-- Reduced constant-coefficient second-order ODE (`main.tex:664`, repaired minus sign on `w'`)
for `{X₄, X₅}`. -/
@[expose] noncomputable def recipZeroOde4 (ρ beta k : ℝ) (w : ℝ → ℝ) (h : ℝ) : ℝ :=
  k ^ 2 * beta ^ 2 * (1 - ρ ^ 2) * deriv (deriv w) h -
    k * beta * (k + beta * ρ - 2 * k * ρ ^ 2) * deriv w h +
    (beta + k * ρ) * (2 * beta - k * ρ) * w h

lemma recipZeroOde4_def (ρ beta k : ℝ) (w : ℝ → ℝ) (h : ℝ) :
    recipZeroOde4 ρ beta k w h =
      k ^ 2 * beta ^ 2 * (1 - ρ ^ 2) * deriv (deriv w) h -
        k * beta * (k + beta * ρ - 2 * k * ρ ^ 2) * deriv w h +
        (beta + k * ρ) * (2 * beta - k * ρ) * w h := rfl

/-- Exact PDE-to-ODE reduction identity for `{X₄, X₅}` (`main.tex:664`). -/
theorem bsmReciprocalPde_recipZeroAnsatz4 (r ρ m beta k : ℝ) (hbeta : beta ≠ 0) (hr : 0 < r)
    {w : ℝ → ℝ} {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1) (ht : 0 < z 2)
    (hw1 : ∀ᶠ y in 𝓝 (k * ρ * Real.log (z 1 - m) + beta * (r * z 2 - Real.log (z 0))),
      DifferentiableAt ℝ w y)
    (hw2 : DifferentiableAt ℝ (deriv w)
      (k * ρ * Real.log (z 1 - m) + beta * (r * z 2 - Real.log (z 0)))) :
    let γ := -1 - k * ρ / beta
    let φ := (z 1 - m) ^ 2 / (2 * beta ^ 2 * z 2)
    let h := k * ρ * Real.log (z 1 - m) + beta * (r * z 2 - Real.log (z 0))
    bsmReciprocalPde r ρ m beta k 0 (jet3Ext (recipZeroAnsatz4 r ρ m beta k w) z) =
      (z 0 * Real.sqrt (r * z 2) * Real.exp φ * (z 1 - m) ^ γ / (2 * (z 1 - m) ^ 2)) *
        recipZeroOde4 ρ beta k w h := by
  intro γ φ h
  have hym : 0 < z 1 - m := sub_pos.mpr hy
  let φf : (Fin 3 → ℝ) → ℝ := fun s ↦ (s 1 - m) ^ 2 / (2 * beta ^ 2 * s 2)
  let A : (Fin 3 → ℝ) → ℝ :=
    fun q ↦ q 0 * Real.sqrt (r * q 2) * Real.exp (φf q) * (q 1 - m) ^ γ
  let H : (Fin 3 → ℝ) → ℝ :=
    fun s ↦ k * ρ * Real.log (s 1 - m) + beta * (r * s 2 - Real.log (s 0))
  let A0 : (Fin 3 → ℝ) → ℝ := fun q ↦ Real.sqrt (r * q 2) * Real.exp (φf q) * (q 1 - m) ^ γ
  let A1 : (Fin 3 → ℝ) → ℝ := fun q ↦ q 0 * Real.sqrt (r * q 2) * Real.exp (φf q) *
    ((q 1 - m) / (beta ^ 2 * q 2) * (q 1 - m) ^ γ + γ * (q 1 - m) ^ (γ - 1))
  let H0 : (Fin 3 → ℝ) → ℝ := fun q ↦ -beta / q 0
  let H1 : (Fin 3 → ℝ) → ℝ := fun q ↦ k * ρ / (q 1 - m)
  have hd_z := ansatz4_derivs r ρ m beta k hbeta hr hx hy ht
  have hH_cont : ContinuousAt H z := by
    have c0 : ContinuousAt (fun s : Fin 3 → ℝ ↦ s 0) z := (continuous_apply 0).continuousAt
    have c1 : ContinuousAt (fun s : Fin 3 → ℝ ↦ s 1) z := (continuous_apply 1).continuousAt
    have c2 : ContinuousAt (fun s : Fin 3 → ℝ ↦ s 2) z := (continuous_apply 2).continuousAt
    exact (continuousAt_const.mul ((c1.sub continuousAt_const).log hym.ne')).add
      (continuousAt_const.mul ((continuousAt_const.mul c2).sub (c0.log hx.ne')))
  obtain ⟨U, hU_sub, hU_open, hzU⟩ := mem_nhds_iff.mp
    (Filter.inter_mem ((isOpen_quadrant m).mem_nhds ⟨hx, hy, ht⟩) (hH_cont.preimage_mem_nhds hw1))
  have hA11 : HasSpatialDerivAt 1 A1
      (z 0 * Real.sqrt (r * z 2) * Real.exp (φf z) *
        ((1 / (beta ^ 2 * z 2) * (z 1 - m) ^ γ +
            (z 1 - m) / (beta ^ 2 * z 2) * (γ * (z 1 - m) ^ (γ - 1)) +
            γ * (γ - 1) * (z 1 - m) ^ (γ - 1 - 1)) +
          ((z 1 - m) / (beta ^ 2 * z 2)) *
            ((z 1 - m) / (beta ^ 2 * z 2) * (z 1 - m) ^ γ + γ * (z 1 - m) ^ (γ - 1)))) z := by
    have hpow := ((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).rpow_const
      γ hym
    have hd_lin :=
      (((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).div_const
        (beta ^ 2 * z 2)).mul hpow
    have hd_gam := (hasSpatialDerivAt_const 1 γ z).mul
      (((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).rpow_const
        (γ - 1) hym)
    exact (hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [A1, φf]; simp; ring)
      ((indep (fun s ↦ s 0 * Real.sqrt (r * s 2)) fun τ ↦ by simp).mul
        ((hd_lin.add hd_gam).mul hd_z.1.exp))).congr_deriv (by ring)
  have hdz := fun (q : Fin 3 → ℝ) (hq0 : 0 < q 0) (hq1 : m < q 1) (hq2 : 0 < q 2) ↦
    ansatz4_derivs r ρ m beta k hbeta hr hq0 hq1 hq2
  have hmul := bsmReciprocalPde_jet3Ext_mul_comp r ρ m beta k 0 hU_open hzU
    (fun q hq ↦ (hU_sub hq).2) hw2 (A := A) (H := H) (A0 := A0) (A1 := A1)
    (A2 := _) (A00 := 0)
    (A10 := Real.sqrt (r * z 2) * Real.exp (φf z) *
      ((z 1 - m) / (beta ^ 2 * z 2) * (z 1 - m) ^ γ + γ * (z 1 - m) ^ (γ - 1)))
    (A11 := _) (H0 := H0) (H1 := H1) (H2 := beta * r)
    (H00 := beta / z 0 ^ 2) (H10 := 0) (H11 := -k * ρ / (z 1 - m) ^ 2)
    (fun q hq ↦ (hdz q (hU_sub hq).1.1 (hU_sub hq).1.2.1 (hU_sub hq).1.2.2).2.1)
    (fun q hq ↦ (hdz q (hU_sub hq).1.1 (hU_sub hq).1.2.1 (hU_sub hq).1.2.2).2.2.1)
    hd_z.2.2.2.1 (indep A0 fun τ ↦ by simp [A0, φf])
    ((hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [A1]; ring)
      ((hasSpatialDerivAt_coord_self 0 z).mul
        (indep (fun s ↦ Real.sqrt (r * s 2) * Real.exp (φf s) *
          ((s 1 - m) / (beta ^ 2 * s 2) * (s 1 - m) ^ γ + γ * (s 1 - m) ^ (γ - 1)))
          fun τ ↦ by simp [φf]))).congr_deriv (by ring))
    hA11 (fun q hq ↦ (hdz q (hU_sub hq).1.1 (hU_sub hq).1.2.1 (hU_sub hq).1.2.2).2.2.2.2.1)
    (fun q hq ↦ (hdz q (hU_sub hq).1.1 (hU_sub hq).1.2.1 (hU_sub hq).1.2.2).2.2.2.2.2.1)
    hd_z.2.2.2.2.2.2
    (((hasSpatialDerivAt_const 0 (-beta) z).div (hasSpatialDerivAt_coord_self 0 z)
      hx.ne').congr_deriv (by ring))
    (indep H1 fun τ ↦ by simp [H1])
    (((hasSpatialDerivAt_const 1 (k * ρ) z).div
      ((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z))
      hym.ne').congr_deriv (by ring))
  rw [show recipZeroAnsatz4 r ρ m beta k w = fun q ↦ A q * w (H q) from rfl,
    hmul, recipZeroOde4_def]
  dsimp only [A, H, A0, A1, H0, H1, φf]
  rw [Real.rpow_sub_one hym.ne' γ, rpow_sub_two hym.ne' γ]
  set w0 := w h; set w1 := deriv w h; set w2 := deriv (deriv w) h
  dsimp only [φ, h, γ]
  set E := Real.exp ((z 1 - m) ^ 2 / (2 * beta ^ 2 * z 2))
  set P := (z 1 - m) ^ (-1 - k * ρ / beta)
  set S := Real.sqrt (r * z 2)
  have hyγ : P ≠ 0 := (Real.rpow_pos_of_pos hym _).ne'
  have hsr_ne : S ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsr_sq : S ^ 2 = r * z 2 := Real.sq_sqrt (by positivity)
  field_simp [hx.ne', hym.ne', ht.ne', hyγ, hsr_ne, hbeta, hr.ne']
  ring_nf; rw [hsr_sq]; ring

/-- Any twice-differentiable solution `w` of `recipZeroOde4` yields a solution
`recipZeroAnsatz4` of `bsmReciprocalPde` on `0 < x`, `m < y`, `0 < t` when `beta ≠ 0` and
`0 < r`. -/
theorem bsmReciprocalPde_recipZeroAnsatz4_eq_zero (r ρ m beta k : ℝ) (hbeta : beta ≠ 0)
    (hr : 0 < r) {w : ℝ → ℝ} {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1) (ht : 0 < z 2)
    (hw1 : ∀ᶠ y in 𝓝 (k * ρ * Real.log (z 1 - m) + beta * (r * z 2 - Real.log (z 0))),
      DifferentiableAt ℝ w y)
    (hw2 : DifferentiableAt ℝ (deriv w)
      (k * ρ * Real.log (z 1 - m) + beta * (r * z 2 - Real.log (z 0))))
    (hode : recipZeroOde4 ρ beta k w
      (k * ρ * Real.log (z 1 - m) + beta * (r * z 2 - Real.log (z 0))) = 0) :
    bsmReciprocalPde r ρ m beta k 0 (jet3Ext (recipZeroAnsatz4 r ρ m beta k w) z) = 0 := by
  rw [bsmReciprocalPde_recipZeroAnsatz4 r ρ m beta k hbeta hr hx hy ht hw1 hw2, hode, mul_zero]

/-- Constant-coefficient exponential solution `w(h) = C₁ e^{λ₁ h} + C₂ e^{λ₂ h}` of
`recipZeroOde4` (`main.tex:664`). -/
@[expose] noncomputable def recipZeroExpSol (C₁ C₂ lam1 lam2 h : ℝ) : ℝ :=
  C₁ * Real.exp (lam1 * h) + C₂ * Real.exp (lam2 * h)

lemma recipZeroExpSol_def (C₁ C₂ lam1 lam2 h : ℝ) :
    recipZeroExpSol C₁ C₂ lam1 lam2 h = C₁ * Real.exp (lam1 * h) + C₂ * Real.exp (lam2 * h) := rfl

private lemma recipZeroExpSol_hasDerivAt (C₁ C₂ lam1 lam2 t : ℝ) :
    HasDerivAt (recipZeroExpSol C₁ C₂ lam1 lam2)
      (C₁ * lam1 * Real.exp (lam1 * t) + C₂ * lam2 * Real.exp (lam2 * t)) t := by
  have h1 := ((hasDerivAt_id' t).const_mul lam1).exp.const_mul C₁
  have h2 := ((hasDerivAt_id' t).const_mul lam2).exp.const_mul C₂
  exact (h1.add h2).congr_deriv (by ring)

private lemma recipZeroExpSol_deriv (C₁ C₂ lam1 lam2 : ℝ) :
    deriv (recipZeroExpSol C₁ C₂ lam1 lam2) =
      fun t : ℝ ↦ C₁ * lam1 * Real.exp (lam1 * t) + C₂ * lam2 * Real.exp (lam2 * t) :=
  funext fun t ↦ (recipZeroExpSol_hasDerivAt C₁ C₂ lam1 lam2 t).deriv

/-- `recipZeroExpSol` solves `recipZeroOde4` whenever `lam1, lam2` are roots of the
characteristic polynomial `k² β² (1 - ρ²) λ² - k β (k + β ρ - 2 k ρ²) λ + (β + k ρ)(2 β - k ρ) = 0`.
-/
theorem recipZeroOde4_expSol (ρ beta k C₁ C₂ lam1 lam2 h : ℝ)
    (hlam1 : k ^ 2 * beta ^ 2 * (1 - ρ ^ 2) * lam1 ^ 2 -
      k * beta * (k + beta * ρ - 2 * k * ρ ^ 2) * lam1 +
      (beta + k * ρ) * (2 * beta - k * ρ) = 0)
    (hlam2 : k ^ 2 * beta ^ 2 * (1 - ρ ^ 2) * lam2 ^ 2 -
      k * beta * (k + beta * ρ - 2 * k * ρ ^ 2) * lam2 +
      (beta + k * ρ) * (2 * beta - k * ρ) = 0) :
    recipZeroOde4 ρ beta k (recipZeroExpSol C₁ C₂ lam1 lam2) h = 0 := by
  have hd2 : HasDerivAt (deriv (recipZeroExpSol C₁ C₂ lam1 lam2))
      (C₁ * lam1 ^ 2 * Real.exp (lam1 * h) + C₂ * lam2 ^ 2 * Real.exp (lam2 * h)) h := by
    rw [recipZeroExpSol_deriv]
    exact ((((hasDerivAt_id' h).const_mul lam1).exp.const_mul (C₁ * lam1)).add
      (((hasDerivAt_id' h).const_mul lam2).exp.const_mul (C₂ * lam2))).congr_deriv (by ring)
  rw [recipZeroOde4_def, hd2.deriv, recipZeroExpSol_deriv, recipZeroExpSol_def]
  linear_combination (C₁ * Real.exp (lam1 * h)) * hlam1 + (C₂ * Real.exp (lam2 * h)) * hlam2

/-- `recipZeroAnsatz4` instantiated with `recipZeroExpSol` solves `bsmReciprocalPde` on
`0 < x`, `m < y`, `0 < t`. -/
theorem bsmReciprocalPde_recipZeroExpSol (r ρ m beta k C₁ C₂ lam1 lam2 : ℝ)
    (hbeta : beta ≠ 0) (hr : 0 < r)
    (hlam1 : k ^ 2 * beta ^ 2 * (1 - ρ ^ 2) * lam1 ^ 2 -
      k * beta * (k + beta * ρ - 2 * k * ρ ^ 2) * lam1 +
      (beta + k * ρ) * (2 * beta - k * ρ) = 0)
    (hlam2 : k ^ 2 * beta ^ 2 * (1 - ρ ^ 2) * lam2 ^ 2 -
      k * beta * (k + beta * ρ - 2 * k * ρ ^ 2) * lam2 +
      (beta + k * ρ) * (2 * beta - k * ρ) = 0)
    {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1) (ht : 0 < z 2) :
    bsmReciprocalPde r ρ m beta k 0
      (jet3Ext (recipZeroAnsatz4 r ρ m beta k (recipZeroExpSol C₁ C₂ lam1 lam2)) z) = 0 := by
  have hw2 : DifferentiableAt ℝ (deriv (recipZeroExpSol C₁ C₂ lam1 lam2))
      (k * ρ * Real.log (z 1 - m) + beta * (r * z 2 - Real.log (z 0))) := by
    rw [recipZeroExpSol_deriv]
    exact (((hasDerivAt_id' _).const_mul lam1).exp.const_mul (C₁ * lam1) |>.add
      (((hasDerivAt_id' _).const_mul lam2).exp.const_mul (C₂ * lam2))).differentiableAt
  exact bsmReciprocalPde_recipZeroAnsatz4_eq_zero r ρ m beta k hbeta hr hx hy ht
    (Filter.Eventually.of_forall fun y ↦
      (recipZeroExpSol_hasDerivAt C₁ C₂ lam1 lam2 y).differentiableAt)
    hw2 (recipZeroOde4_expSol ρ beta k C₁ C₂ lam1 lam2 _ hlam1 hlam2)

end Papers.arxiv_2212_12476
