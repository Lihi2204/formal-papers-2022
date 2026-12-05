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
public import PaperLib.Analysis.SpecialFunctions.Whittaker

import Papers.arxiv_2212_12476.ReductionCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Reciprocal-Volatility Subalgebra 2.3.2 (`g = 0`)

Formalization of Subalgebra 2.3.2 `{X₂ + b X₃, X₄}` in Subsection 2.3 of L.N. Bakirova,
M.A. Shurygina, and V.V. Shurygin, jr., *Symmetries of the Black-Scholes-Merton equation for
European options* (`arXiv:2212.12476v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `recipZeroAnsatz2`, `recipZeroAnsatz2_invariant`, `recipZeroOde2`,
  `bsmReciprocalPde_recipZeroAnsatz2`, `bsmReciprocalPde_recipZeroAnsatz2_eq_zero`.
- `recipZeroKummerSol`, `recipZeroOde2_kummerSol`, `bsmReciprocalPde_recipZeroKummerSol`.

## Source correspondence

`main.tex` (`arXiv:2212.12476v1`, Subsection 2.3, lines `577-610`):
- Subalgebra `{X₂ + b X₃, X₄}` (`main.tex:577-610`).

## Formalization Notes

- In `main.tex:604`, the coefficient of `U(...)` is an independent constant `C₂` rather than a
  duplicate `C₁`.
- In `main.tex:609`, the Kummer parameter is
  `γ = (β + √(4 (ρ² - 1) k² b² + 4 k (k - ρ β) b + β²)) / (4 β)` rather than
  `γ = (β + √(4 (ρ² - 1) k² b² + 4 k (k - 4 ρ β) b + β²)) / (4 β)`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2212_12476

open Manifold

private lemma rpow_sub_two {x : ℝ} (hx : x ≠ 0) (p : ℝ) :
    x ^ (p - 1 - 1) = x ^ p / x ^ 2 := by
  rw [Real.rpow_sub_one hx (p - 1), Real.rpow_sub_one hx p]; field_simp [hx]

private lemma diffAt_div {f g : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hgz : g z ≠ 0) :
    DifferentiableAt ℝ (fun q ↦ f q / g q) z := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hgz)

/-! ### Subalgebra 2.3.2 `{X₂ + b X₃, X₄}` (`main.tex:577-610`) -/

/-- Invariant ansatz `u(x, y, t) = x^b (y - m)^{-b ρ k / β} e^{φ(t, y)} w(t / (y - m)^2)` for
`{X₂ + b X₃, X₄}` (`main.tex:581-590`). -/
@[expose] noncomputable def recipZeroAnsatz2 (r ρ m beta k b : ℝ) (w : ℝ → ℝ)
    (z : Fin 3 → ℝ) : ℝ :=
  z 0 ^ b * (z 1 - m) ^ (-b * ρ * k / beta) *
    Real.exp (r * (b - 1) * (2 * m - z 1) * z 2 * z 1 / (z 1 - m) ^ 2) *
    w (z 2 / (z 1 - m) ^ 2)

lemma recipZeroAnsatz2_def (r ρ m beta k b : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) :
    recipZeroAnsatz2 r ρ m beta k b w z =
      z 0 ^ b * (z 1 - m) ^ (-b * ρ * k / beta) *
        Real.exp (r * (b - 1) * (2 * m - z 1) * z 2 * z 1 / (z 1 - m) ^ 2) *
        w (z 2 / (z 1 - m) ^ 2) := rfl

/-- Subalgebra `{X₂ + b X₃, X₄}` invariance of `recipZeroAnsatz2`. -/
theorem recipZeroAnsatz2_invariant (r ρ m beta k b : ℝ) (hbeta : beta ≠ 0) {w : ℝ → ℝ}
    {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1)
    (hw : DifferentiableAt ℝ w (z 2 / (z 1 - m) ^ 2)) :
    (bsmX2 + b • bsmX3).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipZeroAnsatz2 r ρ m beta k b w q.1) z
        (recipZeroAnsatz2 r ρ m beta k b w z) = 0 ∧
      (bsmRecipZeroX4 r ρ m beta k).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipZeroAnsatz2 r ρ m beta k b w q.1) z
        (recipZeroAnsatz2 r ρ m beta k b w z) = 0 := by
  let γ := -b * ρ * k / beta
  let φf : (Fin 3 → ℝ) → ℝ :=
    fun s ↦ r * (b - 1) * (2 * m - s 1) * s 2 * s 1 / (s 1 - m) ^ 2
  let H : (Fin 3 → ℝ) → ℝ := fun q ↦ q 2 / (q 1 - m) ^ 2
  have hym : 0 < z 1 - m := sub_pos.mpr hy
  have hdiff : DifferentiableAt ℝ (recipZeroAnsatz2 r ρ m beta k b w) z := by
    have h0 : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 0 ^ b) z :=
      (diffAt_coord 0 z).rpow_const (Or.inl hx.ne')
    have h1 : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ (q 1 - m) ^ γ) z :=
      ((diffAt_coord 1 z).sub_const m).rpow_const (Or.inl hym.ne')
    have hden : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ (q 1 - m) ^ 2) z :=
      ((diffAt_coord 1 z).sub_const m).pow 2
    have hφd : DifferentiableAt ℝ φf z := by
      have hc : DifferentiableAt ℝ (fun _ : Fin 3 → ℝ ↦ 2 * m) z := differentiableAt_const (2 * m)
      exact diffAt_div
        ((((hc.sub (diffAt_coord 1 z)).const_mul (r * (b - 1))).mul
          (diffAt_coord 2 z)).mul (diffAt_coord 1 z))
        hden (pow_ne_zero 2 hym.ne')
    have hHd : DifferentiableAt ℝ H z :=
      diffAt_div (diffAt_coord 2 z) hden (pow_ne_zero 2 hym.ne')
    exact ((h0.mul h1).mul hφd.exp).mul (hw.comp z hHd)
  have d0 : HasSpatialDerivAt 0 (recipZeroAnsatz2 r ρ m beta k b w)
      (b * z 0 ^ (b - 1) * (z 1 - m) ^ γ * Real.exp (φf z) * w (H z)) z := by
    refine (((((hasSpatialDerivAt_coord_self 0 z).rpow_const b hx).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun q ↦ (q 1 - m) ^ γ)
        (fun τ ↦ by simp))).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun q ↦ Real.exp (φf q))
        (fun τ ↦ by simp [φf]))).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun q ↦ w (H q))
        (fun τ ↦ by simp [H]))).congr_deriv ?_
    ring
  have dφ1 : HasSpatialDerivAt 1 φf (-2 * m ^ 2 * r * (b - 1) * z 2 / (z 1 - m) ^ 3) z := by
    have hnum := ((((hasSpatialDerivAt_const 1 (r * (b - 1)) z).mul
      ((hasSpatialDerivAt_const 1 (2 * m) z).sub (hasSpatialDerivAt_coord_self 1 z))).mul
      (hasSpatialDerivAt_coord_ne 2 (by decide) z)).mul (hasSpatialDerivAt_coord_self 1 z))
    have hden := ((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).pow 2
    refine (hnum.div hden (pow_ne_zero 2 hym.ne')).congr_deriv ?_
    norm_num; field_simp [hym.ne']; ring
  have dH1 : HasSpatialDerivAt 1 H (-2 * z 2 / (z 1 - m) ^ 3) z := by
    have hden := ((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).pow 2
    refine ((hasSpatialDerivAt_coord_ne 2 (by decide) z).div hden
      (pow_ne_zero 2 hym.ne')).congr_deriv ?_
    norm_num; field_simp [hym.ne']
  have d1 : HasSpatialDerivAt 1 (recipZeroAnsatz2 r ρ m beta k b w)
      (z 0 ^ b *
        ((γ * (z 1 - m) ^ (γ - 1) +
            (z 1 - m) ^ γ * (-2 * m ^ 2 * r * (b - 1) * z 2 / (z 1 - m) ^ 3)) *
          Real.exp (φf z) * w (H z) +
          (z 1 - m) ^ γ * Real.exp (φf z) * (deriv w (H z) * (-2 * z 2 / (z 1 - m) ^ 3)))) z := by
    have hpow := ((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).rpow_const
      γ hym
    refine (hasSpatialDerivAt_of_eq (fun τ ↦ by simp only [recipZeroAnsatz2_def]; ring)
      ((hasSpatialDerivAt_const_of_indep (i := 1) (u := fun q ↦ q 0 ^ b)
          (fun τ ↦ by simp)).mul
        ((hpow.mul dφ1.exp).mul (dH1.deriv_comp hw)))).congr_deriv ?_
    ring
  have dφ2 : HasSpatialDerivAt 2 φf (r * (b - 1) * (2 * m - z 1) * z 1 / (z 1 - m) ^ 2) z :=
    hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [φf]; simp; ring)
      (((hasSpatialDerivAt_coord_self 2 z).const_mul
        (r * (b - 1) * (2 * m - z 1) * z 1 / (z 1 - m) ^ 2)).congr_deriv (by ring))
  have dH2 : HasSpatialDerivAt 2 H (1 / (z 1 - m) ^ 2) z :=
    hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [H]; simp)
      (((hasSpatialDerivAt_coord_self 2 z).div_const ((z 1 - m) ^ 2)).congr_deriv (by ring))
  have d2 : HasSpatialDerivAt 2 (recipZeroAnsatz2 r ρ m beta k b w)
      (z 0 ^ b * (z 1 - m) ^ γ *
        (Real.exp (φf z) * (r * (b - 1) * (2 * m - z 1) * z 1 / (z 1 - m) ^ 2) * w (H z) +
          Real.exp (φf z) * (deriv w (H z) * (1 / (z 1 - m) ^ 2)))) z := by
    refine (hasSpatialDerivAt_of_eq (fun τ ↦ by simp only [recipZeroAnsatz2_def]; ring)
      ((hasSpatialDerivAt_const_of_indep (i := 2)
          (u := fun q ↦ q 0 ^ b * (q 1 - m) ^ γ) (fun τ ↦ by simp)).mul
        (dφ2.exp.mul (dH2.deriv_comp hw)))).congr_deriv ?_
    ring
  rw [actionBase_sub_graph hdiff, actionBase_sub_graph hdiff]
  refine ⟨?_, ?_⟩
  · simp only [ScalarPdeVectorField.add_eta, ScalarPdeVectorField.smul_eta,
      ScalarPdeVectorField.add_xi, ScalarPdeVectorField.smul_xi, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, bsmX2_eta, bsmX3_eta, bsmX2_xi, bsmX3_xi, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, d0.spatialPartial_eq, recipZeroAnsatz2_def, Real.rpow_sub_one hx.ne' b]
    dsimp only [φf, H, γ]
    field_simp [hx.ne']
    ring
  · simp only [bsmRecipZeroX4_eta, bsmRecipZeroX4_xi, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      d0.spatialPartial_eq, d1.spatialPartial_eq, d2.spatialPartial_eq, recipZeroAnsatz2_def,
      Real.rpow_sub_one hx.ne' b, Real.rpow_sub_one hym.ne' γ]
    dsimp only [φf, H, γ]
    field_simp [hx.ne', hym.ne', hbeta]
    ring

/-- Reduced second-order ODE (`main.tex:594-599`) for `{X₂ + b X₃, X₄}`. -/
@[expose] noncomputable def recipZeroOde2 (r ρ m beta k b : ℝ) (w : ℝ → ℝ) (h : ℝ) : ℝ :=
  4 * beta ^ 2 * h ^ 2 * deriv (deriv w) h +
    2 * (4 * r * m ^ 2 * beta ^ 2 * (b - 1) * h ^ 2 + 3 * beta ^ 2 * h + 1) * deriv w h +
    (4 * m ^ 4 * r ^ 2 * beta ^ 2 * (b - 1) ^ 2 * h ^ 2 +
      6 * r * m ^ 2 * beta ^ 2 * (b - 1) * h +
      (k ^ 2 * b + 2 * m ^ 2 * r) * (b - 1) + b * k * ρ * (beta - b * k * ρ)) * w h

lemma recipZeroOde2_def (r ρ m beta k b : ℝ) (w : ℝ → ℝ) (h : ℝ) :
    recipZeroOde2 r ρ m beta k b w h =
      4 * beta ^ 2 * h ^ 2 * deriv (deriv w) h +
        2 * (4 * r * m ^ 2 * beta ^ 2 * (b - 1) * h ^ 2 + 3 * beta ^ 2 * h + 1) * deriv w h +
        (4 * m ^ 4 * r ^ 2 * beta ^ 2 * (b - 1) ^ 2 * h ^ 2 +
          6 * r * m ^ 2 * beta ^ 2 * (b - 1) * h +
          (k ^ 2 * b + 2 * m ^ 2 * r) * (b - 1) + b * k * ρ * (beta - b * k * ρ)) * w h := rfl

private lemma bsmReciprocalPde_recipZeroAnsatz2_on (r ρ m beta k b : ℝ) (hbeta : beta ≠ 0)
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {w : ℝ → ℝ} {z : Fin 3 → ℝ} (hzU : z ∈ U)
    (hUdom : ∀ q ∈ U, 0 < q 0 ∧ m < q 1)
    (hw1 : ∀ q ∈ U, DifferentiableAt ℝ w (q 2 / (q 1 - m) ^ 2))
    (hw2 : DifferentiableAt ℝ (deriv w) (z 2 / (z 1 - m) ^ 2)) :
    let γ := -b * ρ * k / beta
    let φ := r * (b - 1) * (2 * m - z 1) * z 2 * z 1 / (z 1 - m) ^ 2
    let h := z 2 / (z 1 - m) ^ 2
    bsmReciprocalPde r ρ m beta k 0 (jet3Ext (recipZeroAnsatz2 r ρ m beta k b w) z) =
      (z 0 ^ b * (z 1 - m) ^ γ * Real.exp φ / (2 * (z 1 - m) ^ 2)) *
        recipZeroOde2 r ρ m beta k b w h := by
  intro γ φ h
  obtain ⟨hx, hy⟩ := hUdom z hzU
  let φf : (Fin 3 → ℝ) → ℝ :=
    fun s ↦ r * (b - 1) * (2 * m - s 1) * s 2 * s 1 / (s 1 - m) ^ 2
  let A : (Fin 3 → ℝ) → ℝ := fun q ↦ q 0 ^ b * (q 1 - m) ^ γ * Real.exp (φf q)
  let H : (Fin 3 → ℝ) → ℝ := fun q ↦ q 2 / (q 1 - m) ^ 2
  let A0 : (Fin 3 → ℝ) → ℝ := fun q ↦ b * q 0 ^ (b - 1) * (q 1 - m) ^ γ * Real.exp (φf q)
  let A1 : (Fin 3 → ℝ) → ℝ := fun q ↦ q 0 ^ b *
    (γ * (q 1 - m) ^ (γ - 1) +
      (q 1 - m) ^ γ * (-2 * m ^ 2 * r * (b - 1) * q 2 / (q 1 - m) ^ 3)) * Real.exp (φf q)
  let H1 : (Fin 3 → ℝ) → ℝ := fun q ↦ -2 * q 2 / (q 1 - m) ^ 3
  have dφ1 : ∀ q ∈ U,
      HasSpatialDerivAt 1 φf (-2 * m ^ 2 * r * (b - 1) * q 2 / (q 1 - m) ^ 3) q :=
    fun q hq ↦ by
      have hqm1 : q 1 - m ≠ 0 := (sub_pos.mpr (hUdom q hq).2).ne'
      have hnum := ((((hasSpatialDerivAt_const 1 (r * (b - 1)) q).mul
        ((hasSpatialDerivAt_const 1 (2 * m) q).sub (hasSpatialDerivAt_coord_self 1 q))).mul
        (hasSpatialDerivAt_coord_ne 2 (by decide) q)).mul (hasSpatialDerivAt_coord_self 1 q))
      have hden := ((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 m q)).pow 2
      exact (hnum.div hden (pow_ne_zero 2 hqm1)).congr_deriv (by
        norm_num; field_simp [hqm1]; ring)
  have ddφ1 : HasSpatialDerivAt 1
      (fun q : Fin 3 → ℝ ↦ -2 * m ^ 2 * r * (b - 1) * q 2 / (q 1 - m) ^ 3)
      (6 * m ^ 2 * r * (b - 1) * z 2 / (z 1 - m) ^ 4) z := by
    have hym := sub_pos.mpr hy
    have hnum := (hasSpatialDerivAt_const 1 (-2 * m ^ 2 * r * (b - 1)) z).mul
      (hasSpatialDerivAt_coord_ne 2 (by decide) z)
    have hden := ((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).pow 3
    exact (hnum.div hden (pow_ne_zero 3 hym.ne')).congr_deriv (by
      norm_num; field_simp [hym.ne']; ring)
  have dφ2 : HasSpatialDerivAt 2 φf (r * (b - 1) * (2 * m - z 1) * z 1 / (z 1 - m) ^ 2) z :=
    hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [φf]; simp; ring)
      (((hasSpatialDerivAt_coord_self 2 z).const_mul
        (r * (b - 1) * (2 * m - z 1) * z 1 / (z 1 - m) ^ 2)).congr_deriv (by ring))
  have hH1 : ∀ q ∈ U, HasSpatialDerivAt 1 H (H1 q) q := fun q hq ↦ by
    have hqm1 : q 1 - m ≠ 0 := (sub_pos.mpr (hUdom q hq).2).ne'
    have hden := ((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 m q)).pow 2
    exact ((hasSpatialDerivAt_coord_ne 2 (by decide) q).div hden
      (pow_ne_zero 2 hqm1)).congr_deriv (by
      dsimp only [H1]; norm_num; field_simp [hqm1])
  have hH11 : HasSpatialDerivAt 1 H1 (6 * z 2 / (z 1 - m) ^ 4) z := by
    have hym := sub_pos.mpr hy
    have hnum := (hasSpatialDerivAt_const 1 (-2 : ℝ) z).mul
      (hasSpatialDerivAt_coord_ne 2 (by decide) z)
    have hden := ((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).pow 3
    exact (hnum.div hden (pow_ne_zero 3 hym.ne')).congr_deriv (by
      norm_num; field_simp [hym.ne']; ring)
  have hA11 : HasSpatialDerivAt 1 A1
      (z 0 ^ b * (((γ * (γ - 1) * (z 1 - m) ^ (γ - 1 - 1) +
          γ * (z 1 - m) ^ (γ - 1) * (-2 * m ^ 2 * r * (b - 1) * z 2 / (z 1 - m) ^ 3) +
          (z 1 - m) ^ γ * (6 * m ^ 2 * r * (b - 1) * z 2 / (z 1 - m) ^ 4)) +
        (γ * (z 1 - m) ^ (γ - 1) +
          (z 1 - m) ^ γ * (-2 * m ^ 2 * r * (b - 1) * z 2 / (z 1 - m) ^ 3)) *
          (-2 * m ^ 2 * r * (b - 1) * z 2 / (z 1 - m) ^ 3)) * Real.exp (φf z))) z := by
    have hym := sub_pos.mpr hy
    have hpow := ((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).rpow_const
      γ hym
    have hexp := (dφ1 z hzU).exp
    have hcoef := ((hasSpatialDerivAt_const 1 γ z).mul
      (((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).rpow_const
        (γ - 1) hym)).add (hpow.mul ddφ1)
    exact (hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [A1]; ring)
      ((hasSpatialDerivAt_const_of_indep (i := 1) (u := fun s ↦ s 0 ^ b)
          (fun τ ↦ by simp)).mul (hcoef.mul hexp))).congr_deriv (by ring)
  have hmul := bsmReciprocalPde_jet3Ext_mul_comp r ρ m beta k 0 hU hzU
    hw1 hw2 (A := A) (H := H) (A0 := A0) (A1 := A1)
    (A2 := z 0 ^ b * (z 1 - m) ^ γ *
      (Real.exp (φf z) * (r * (b - 1) * (2 * m - z 1) * z 1 / (z 1 - m) ^ 2)))
    (A00 := b * (b - 1) * z 0 ^ (b - 1 - 1) * (z 1 - m) ^ γ * Real.exp (φf z))
    (A10 := b * z 0 ^ (b - 1) * (γ * (z 1 - m) ^ (γ - 1) +
      (z 1 - m) ^ γ * (-2 * m ^ 2 * r * (b - 1) * z 2 / (z 1 - m) ^ 3)) * Real.exp (φf z))
    (A11 := _) (H0 := fun _ ↦ 0) (H1 := H1) (H2 := 1 / (z 1 - m) ^ 2)
    (H00 := 0) (H10 := 0) (H11 := 6 * z 2 / (z 1 - m) ^ 4)
    (fun q hq ↦
      (((((hasSpatialDerivAt_coord_self 0 q).rpow_const b (hUdom q hq).1).mul
        (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ (s 1 - m) ^ γ)
          (fun τ ↦ by simp))).mul
        (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ Real.exp (φf s))
          (fun τ ↦ by simp [φf])))).congr_deriv (by dsimp only [A0]; ring))
    (fun q hq ↦
      (hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [A]; ring)
        ((hasSpatialDerivAt_const_of_indep (i := 1) (u := fun s ↦ s 0 ^ b)
            (fun τ ↦ by simp)).mul
          ((((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 m q)).rpow_const
            γ (sub_pos.mpr (hUdom q hq).2)).mul (dφ1 q hq).exp))).congr_deriv
        (by dsimp only [A1]; ring))
    (((hasSpatialDerivAt_const_of_indep (i := 2) (u := fun s ↦ s 0 ^ b * (s 1 - m) ^ γ)
        (fun τ ↦ by simp)).mul dφ2.exp).congr_deriv (by ring))
    (((((hasSpatialDerivAt_const 0 b z).mul
      ((hasSpatialDerivAt_coord_self 0 z).rpow_const (b - 1) hx)).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ (s 1 - m) ^ γ)
        (fun τ ↦ by simp))).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ Real.exp (φf s))
        (fun τ ↦ by simp [φf]))).congr_deriv (by ring))
    ((hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [A1]; ring)
      (((hasSpatialDerivAt_coord_self 0 z).rpow_const b hx).mul
        (hasSpatialDerivAt_const_of_indep (i := 0)
          (u := fun s ↦ (γ * (s 1 - m) ^ (γ - 1) +
            (s 1 - m) ^ γ * (-2 * m ^ 2 * r * (b - 1) * s 2 / (s 1 - m) ^ 3)) *
            Real.exp (φf s)) (fun τ ↦ by simp [φf])))).congr_deriv (by ring))
    hA11 (fun q _ ↦ hasSpatialDerivAt_const_of_indep (i := 0) (u := H) (fun τ ↦ by simp [H]))
    hH1
    (hasSpatialDerivAt_of_eq (fun τ ↦ by dsimp only [H]; simp)
      (((hasSpatialDerivAt_coord_self 2 z).div_const ((z 1 - m) ^ 2)).congr_deriv (by ring)))
    (hasSpatialDerivAt_const 0 0 z)
    (hasSpatialDerivAt_const_of_indep (i := 0) (u := H1) (fun τ ↦ by simp [H1])) hH11
  have hx0 : z 0 ≠ 0 := hx.ne'
  have hym : z 1 - m ≠ 0 := (sub_pos.mpr hy).ne'
  have hxb : z 0 ^ b ≠ 0 := (Real.rpow_pos_of_pos hx b).ne'
  have hyγ : (z 1 - m) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hy) γ).ne'
  change bsmReciprocalPde r ρ m beta k 0 (jet3Ext (fun q ↦ A q * w (H q)) z) = _
  rw [hmul, recipZeroOde2_def]
  dsimp only [A, H, A0, A1, H1, φf]
  rw [Real.rpow_sub_one hx0 b, rpow_sub_two hx0 b, Real.rpow_sub_one hym γ, rpow_sub_two hym γ]
  set w0 := w (z 2 / (z 1 - m) ^ 2)
  set w1 := deriv w (z 2 / (z 1 - m) ^ 2)
  set w2 := deriv (deriv w) (z 2 / (z 1 - m) ^ 2)
  dsimp only [φ, h, γ]
  field_simp [hx0, hym, hxb, hyγ, hbeta]
  ring

/-- Exact PDE-to-ODE reduction identity for `{X₂ + b X₃, X₄}` (`main.tex:594-599`). -/
theorem bsmReciprocalPde_recipZeroAnsatz2 (r ρ m beta k b : ℝ) (hbeta : beta ≠ 0) {w : ℝ → ℝ}
    (hw1 : ∀ y, 0 < y → DifferentiableAt ℝ w y) {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1)
    (ht : 0 < z 2) (hw2 : DifferentiableAt ℝ (deriv w) (z 2 / (z 1 - m) ^ 2)) :
    let γ := -b * ρ * k / beta
    let φ := r * (b - 1) * (2 * m - z 1) * z 2 * z 1 / (z 1 - m) ^ 2
    let h := z 2 / (z 1 - m) ^ 2
    bsmReciprocalPde r ρ m beta k 0 (jet3Ext (recipZeroAnsatz2 r ρ m beta k b w) z) =
      (z 0 ^ b * (z 1 - m) ^ γ * Real.exp φ / (2 * (z 1 - m) ^ 2)) *
        recipZeroOde2 r ρ m beta k b w h := by
  let U : Set (Fin 3 → ℝ) := {q | 0 < q 0 ∧ m < q 1 ∧ 0 < q 2}
  have hU : IsOpen U := (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt continuous_const (continuous_apply 2)))
  exact bsmReciprocalPde_recipZeroAnsatz2_on r ρ m beta k b hbeta hU ⟨hx, hy, ht⟩
    (fun _ hq ↦ ⟨hq.1, hq.2.1⟩)
    (fun _ hq ↦ hw1 _ (div_pos hq.2.2 (sq_pos_of_pos (sub_pos.mpr hq.2.1)))) hw2

/-- Any twice-differentiable solution `w` of `recipZeroOde2` yields a solution
`recipZeroAnsatz2` of `bsmReciprocalPde` on `0 < x`, `m < y`, `0 < t` when `beta ≠ 0`. -/
theorem bsmReciprocalPde_recipZeroAnsatz2_eq_zero (r ρ m beta k b : ℝ) (hbeta : beta ≠ 0)
    {w : ℝ → ℝ} (hw1 : ∀ y, 0 < y → DifferentiableAt ℝ w y) {z : Fin 3 → ℝ} (hx : 0 < z 0)
    (hy : m < z 1) (ht : 0 < z 2)
    (hw2 : DifferentiableAt ℝ (deriv w) (z 2 / (z 1 - m) ^ 2))
    (hode : recipZeroOde2 r ρ m beta k b w (z 2 / (z 1 - m) ^ 2) = 0) :
    bsmReciprocalPde r ρ m beta k 0 (jet3Ext (recipZeroAnsatz2 r ρ m beta k b w) z) = 0 := by
  rw [bsmReciprocalPde_recipZeroAnsatz2 r ρ m beta k b hbeta hw1 hx hy ht hw2, hode, mul_zero]

/-- Kummer / Tricomi confluent hypergeometric solution (`main.tex:603-609`, repaired
`4 * k * (k - ρ * beta) * b` in `γ`) of `recipZeroOde2`. -/
@[expose] noncomputable def recipZeroKummerSol (r ρ m beta k b C₁ C₂ : ℝ) (h : ℝ) : ℝ :=
  let γ : ℝ := (beta + Real.sqrt (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 +
    4 * k * (k - ρ * beta) * b + beta ^ 2)) / (4 * beta)
  let ξ : ℝ := 1 / (2 * beta ^ 2 * h)
  Real.exp (-m ^ 2 * h * r * (b - 1)) * h ^ (-γ) *
    (C₁ * (Complex.kummerM (γ : ℂ) ((2 * γ + 1 / 2 : ℝ) : ℂ) (ξ : ℂ)).re +
      C₂ * (Complex.tricomiU (γ : ℂ) ((2 * γ + 1 / 2 : ℝ) : ℂ) (ξ : ℂ)).re)

lemma recipZeroKummerSol_def (r ρ m beta k b C₁ C₂ h : ℝ) :
    recipZeroKummerSol r ρ m beta k b C₁ C₂ h =
      Real.exp (-m ^ 2 * h * r * (b - 1)) *
        h ^ (-((beta + Real.sqrt (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 +
          4 * k * (k - ρ * beta) * b + beta ^ 2)) / (4 * beta))) *
        (C₁ * (Complex.kummerM
            (((beta + Real.sqrt (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 +
              4 * k * (k - ρ * beta) * b + beta ^ 2)) / (4 * beta) : ℝ) : ℂ)
            ((2 * ((beta + Real.sqrt (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 +
              4 * k * (k - ρ * beta) * b + beta ^ 2)) / (4 * beta)) + 1 / 2 : ℝ) : ℂ)
            ((1 / (2 * beta ^ 2 * h) : ℝ) : ℂ)).re +
          C₂ * (Complex.tricomiU
            (((beta + Real.sqrt (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 +
              4 * k * (k - ρ * beta) * b + beta ^ 2)) / (4 * beta) : ℝ) : ℂ)
            ((2 * ((beta + Real.sqrt (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 +
              4 * k * (k - ρ * beta) * b + beta ^ 2)) / (4 * beta)) + 1 / 2 : ℝ) : ℂ)
            ((1 / (2 * beta ^ 2 * h) : ℝ) : ℂ)).re) := rfl

private lemma hasDerivAt_re_of_complex {f : ℂ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' (x : ℂ)) :
    HasDerivAt (fun t : ℝ ↦ (f (t : ℂ)).re) f'.re x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ f (t : ℂ)) f' x := by
    simpa [Function.comp_def] using hf.scomp x Complex.ofRealCLM.hasDerivAt
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1

private lemma kummer_combo_differentiable (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0)
    (C₁ C₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ
      (fun t : ℝ ↦ C₁ * (Complex.kummerM (a : ℂ) (b : ℂ) (t : ℂ)).re +
        C₂ * (Complex.tricomiU (a : ℂ) (b : ℂ) (t : ℂ)).re) x ∧
    DifferentiableAt ℝ
      (deriv (fun t : ℝ ↦ C₁ * (Complex.kummerM (a : ℂ) (b : ℂ) (t : ℂ)).re +
        C₂ * (Complex.tricomiU (a : ℂ) (b : ℂ) (t : ℂ)).re)) x := by
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n ↦ by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (hb n)
  have hb1C : ∀ n : ℕ, (b : ℂ) + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hbC (n + 1)
  have hM : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ ↦ (Complex.kummerM (a : ℂ) (b : ℂ) (s : ℂ)).re)
        (((a : ℂ) / (b : ℂ) * Complex.kummerM ((a : ℂ) + 1) ((b : ℂ) + 1) (t : ℂ)).re) t :=
    fun t _ ↦ hasDerivAt_re_of_complex (Complex.hasDerivAt_kummerM (a : ℂ) hbC (t : ℂ))
  have hU : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ ↦ (Complex.tricomiU (a : ℂ) (b : ℂ) (s : ℂ)).re)
        ((-(a : ℂ) * Complex.tricomiU ((a : ℂ) + 1) ((b : ℂ) + 1) (t : ℂ)).re) t :=
    fun t ht ↦ hasDerivAt_re_of_complex
      (Complex.hasDerivAt_tricomiU (a : ℂ) (b : ℂ) (by simpa using ht))
  refine ⟨(((hM x hx).differentiableAt).const_mul C₁).add
    (((hU x hx).differentiableAt).const_mul C₂), ?_⟩
  have hev : deriv (fun t : ℝ ↦ C₁ * (Complex.kummerM (a : ℂ) (b : ℂ) (t : ℂ)).re +
        C₂ * (Complex.tricomiU (a : ℂ) (b : ℂ) (t : ℂ)).re) =ᶠ[𝓝 x]
      fun t : ℝ ↦ C₁ * (((a : ℂ) / (b : ℂ) *
          Complex.kummerM ((a : ℂ) + 1) ((b : ℂ) + 1) (t : ℂ)).re) +
        C₂ * ((-(a : ℂ) *
          Complex.tricomiU ((a : ℂ) + 1) ((b : ℂ) + 1) (t : ℂ)).re) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [deriv_fun_add ((hM t ht).differentiableAt.const_mul C₁)
        ((hU t ht).differentiableAt.const_mul C₂),
      deriv_const_mul C₁ (hM t ht).differentiableAt,
      deriv_const_mul C₂ (hU t ht).differentiableAt,
      (hM t ht).deriv, (hU t ht).deriv]
  rw [hev.differentiableAt_iff]
  have hdM1 := hasDerivAt_re_of_complex
    ((Complex.hasDerivAt_kummerM ((a : ℂ) + 1) hb1C (x : ℂ)).const_mul ((a : ℂ) / (b : ℂ)))
  have hdU1 := hasDerivAt_re_of_complex
    ((Complex.hasDerivAt_tricomiU ((a : ℂ) + 1) ((b : ℂ) + 1) (by simpa using hx)).const_mul
      (-(a : ℂ)))
  exact (hdM1.differentiableAt.const_mul C₁).add (hdU1.differentiableAt.const_mul C₂)

private lemma kummer_combo_ode (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0)
    (C₁ C₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    let K := fun t : ℝ ↦ C₁ * (Complex.kummerM (a : ℂ) (b : ℂ) (t : ℂ)).re +
      C₂ * (Complex.tricomiU (a : ℂ) (b : ℂ) (t : ℂ)).re
    x * deriv (deriv K) x + (b - x) * deriv K x - a * K x = 0 := by
  intro K
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n ↦ by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (hb n)
  have hb1C : ∀ n : ℕ, (b : ℂ) + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hbC (n + 1)
  have hM : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ ↦ (Complex.kummerM (a : ℂ) (b : ℂ) (s : ℂ)).re)
        (((a : ℂ) / (b : ℂ) * Complex.kummerM ((a : ℂ) + 1) ((b : ℂ) + 1) (t : ℂ)).re) t :=
    fun t _ ↦ hasDerivAt_re_of_complex (Complex.hasDerivAt_kummerM (a : ℂ) hbC (t : ℂ))
  have hU : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ ↦ (Complex.tricomiU (a : ℂ) (b : ℂ) (s : ℂ)).re)
        ((-(a : ℂ) * Complex.tricomiU ((a : ℂ) + 1) ((b : ℂ) + 1) (t : ℂ)).re) t :=
    fun t ht ↦ hasDerivAt_re_of_complex
      (Complex.hasDerivAt_tricomiU (a : ℂ) (b : ℂ) (by simpa using ht))
  have hdM1 := hasDerivAt_re_of_complex
    ((Complex.hasDerivAt_kummerM ((a : ℂ) + 1) hb1C (x : ℂ)).const_mul ((a : ℂ) / (b : ℂ)))
  have hdU1 := hasDerivAt_re_of_complex
    ((Complex.hasDerivAt_tricomiU ((a : ℂ) + 1) ((b : ℂ) + 1) (by simpa using hx)).const_mul
      (-(a : ℂ)))
  have hd1 : deriv K =ᶠ[𝓝 x]
      fun t : ℝ ↦ C₁ * (((a : ℂ) / (b : ℂ) *
          Complex.kummerM ((a : ℂ) + 1) ((b : ℂ) + 1) (t : ℂ)).re) +
        C₂ * ((-(a : ℂ) *
          Complex.tricomiU ((a : ℂ) + 1) ((b : ℂ) + 1) (t : ℂ)).re) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [deriv_fun_add ((hM t ht).differentiableAt.const_mul C₁)
        ((hU t ht).differentiableAt.const_mul C₂),
      deriv_const_mul C₁ (hM t ht).differentiableAt,
      deriv_const_mul C₂ (hU t ht).differentiableAt,
      (hM t ht).deriv, (hU t ht).deriv]
  have hd2 : deriv (deriv K) x =
      C₁ * (((a : ℂ) / (b : ℂ) *
          deriv (Complex.kummerM ((a : ℂ) + 1) ((b : ℂ) + 1)) (x : ℂ)).re) +
        C₂ * ((-(a : ℂ) *
          deriv (Complex.tricomiU ((a : ℂ) + 1) ((b : ℂ) + 1)) (x : ℂ)).re) := by
    rw [hd1.deriv_eq, deriv_fun_add (hdM1.differentiableAt.const_mul C₁)
        (hdU1.differentiableAt.const_mul C₂),
      deriv_const_mul C₁ hdM1.differentiableAt,
      deriv_const_mul C₂ hdU1.differentiableAt,
      hdM1.deriv, hdU1.deriv,
      Complex.deriv_kummerM ((a : ℂ) + 1) hb1C (x : ℂ),
      Complex.deriv_tricomiU ((a : ℂ) + 1) ((b : ℂ) + 1) (by simpa using hx)]
  have hM_ode := Complex.kummerM_ode (a : ℂ) hbC (x : ℂ)
  have hU_ode := Complex.tricomiU_ode (a : ℂ) (b : ℂ) (z := (x : ℂ)) (by simpa using hx)
  have hM_d1 : deriv (Complex.kummerM (a : ℂ) (b : ℂ)) (x : ℂ) =
      (a : ℂ) / (b : ℂ) * Complex.kummerM ((a : ℂ) + 1) ((b : ℂ) + 1) (x : ℂ) :=
    Complex.deriv_kummerM (a : ℂ) hbC (x : ℂ)
  have hM_d2 : deriv (deriv (Complex.kummerM (a : ℂ) (b : ℂ))) (x : ℂ) =
      (a : ℂ) / (b : ℂ) * deriv (Complex.kummerM ((a : ℂ) + 1) ((b : ℂ) + 1)) (x : ℂ) := by
    rw [funext (Complex.deriv_kummerM (a : ℂ) hbC), deriv_const_mul]
    exact ((Complex.analyticOnNhd_kummerM ((a : ℂ) + 1) hb1C) (x : ℂ)
      (Set.mem_univ _)).differentiableAt
  have hU_d1 : deriv (Complex.tricomiU (a : ℂ) (b : ℂ)) (x : ℂ) =
      -(a : ℂ) * Complex.tricomiU ((a : ℂ) + 1) ((b : ℂ) + 1) (x : ℂ) :=
    Complex.deriv_tricomiU (a : ℂ) (b : ℂ) (z := (x : ℂ)) (by simpa using hx)
  have hU_d2 : deriv (deriv (Complex.tricomiU (a : ℂ) (b : ℂ))) (x : ℂ) =
      -(a : ℂ) * deriv (Complex.tricomiU ((a : ℂ) + 1) ((b : ℂ) + 1)) (x : ℂ) := by
    have hUopen : IsOpen {w : ℂ | (0 : ℝ) < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hev : deriv (Complex.tricomiU (a : ℂ) (b : ℂ)) =ᶠ[𝓝 (x : ℂ)]
        fun w : ℂ ↦ -(a : ℂ) * Complex.tricomiU ((a : ℂ) + 1) ((b : ℂ) + 1) w := by
      filter_upwards [hUopen.mem_nhds (by simpa using hx)] with w hw
      exact Complex.deriv_tricomiU (a : ℂ) (b : ℂ) hw
    rw [hev.deriv_eq, deriv_const_mul]
    exact (Complex.hasDerivAt_tricomiU ((a : ℂ) + 1) ((b : ℂ) + 1) (z := (x : ℂ))
      (by simpa using hx)).differentiableAt
  have hab : (a : ℂ) / (b : ℂ) = ((a / b : ℝ) : ℂ) := by push_cast; rfl
  rw [hM_d1, hM_d2, hab] at hM_ode
  rw [hU_d1, hU_d2] at hU_ode
  have hM_re := congrArg Complex.re hM_ode
  have hU_re := congrArg Complex.re hU_ode
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im, neg_zero, zero_mul, sub_zero,
    Complex.zero_re] at hM_re hU_re
  rw [hd2, hd1.eq_of_nhds]
  simp only [hab, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    Complex.neg_im, neg_zero, zero_mul, sub_zero]
  dsimp only [K]
  linear_combination C₁ * hM_re + C₂ * hU_re

private lemma recipZeroKummerSol_differentiable (r ρ m beta k b C₁ C₂ : ℝ)
    (hbeta : 0 < beta) :
    (∀ h : ℝ, 0 < h → DifferentiableAt ℝ (recipZeroKummerSol r ρ m beta k b C₁ C₂) h) ∧
    (∀ h : ℝ, 0 < h →
      DifferentiableAt ℝ (deriv (recipZeroKummerSol r ρ m beta k b C₁ C₂)) h) := by
  set D := 4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 + 4 * k * (k - ρ * beta) * b + beta ^ 2
  set γ := (beta + Real.sqrt D) / (4 * beta)
  set A := m ^ 2 * r * (b - 1)
  have hγ_pos : 0 < γ := by
    have : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
    dsimp only [γ]; positivity
  have hb : ∀ n : ℕ, 2 * γ + 1 / 2 + n ≠ 0 := fun n ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  set K : ℝ → ℝ := fun t ↦ C₁ * (Complex.kummerM (γ : ℂ) ((2 * γ + 1 / 2 : ℝ) : ℂ) (t : ℂ)).re +
    C₂ * (Complex.tricomiU (γ : ℂ) ((2 * γ + 1 / 2 : ℝ) : ℂ) (t : ℂ)).re
  set ξ : ℝ → ℝ := fun t ↦ 1 / (2 * beta ^ 2 * t)
  set E : ℝ → ℝ := fun t ↦ Real.exp (-A * t) * t ^ (-γ)
  have hξ_pos : ∀ t : ℝ, 0 < t → 0 < ξ t := fun t ht ↦ by dsimp only [ξ]; positivity
  have hξ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt ξ (-ξ t / t) t := fun t ht ↦ by
    refine ((hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id' t).const_mul (2 * beta ^ 2))
      (by positivity)).congr_deriv ?_
    dsimp only [ξ]
    field_simp [ht.ne', hbeta.ne']
    ring
  have hE_deriv : ∀ t : ℝ, 0 < t → HasDerivAt E (E t * (-A - γ / t)) t := fun t ht ↦ by
    have h1 := ((hasDerivAt_id' t).const_mul (-A)).exp
    have h2 := (hasDerivAt_id' t).rpow_const (p := -γ) (Or.inl ht.ne')
    refine (h1.fun_mul h2).congr_deriv ?_
    dsimp only [E]
    rw [Real.rpow_sub_one ht.ne']
    field_simp [ht.ne']
    ring
  have hEq : recipZeroKummerSol r ρ m beta k b C₁ C₂ = fun s ↦ E s * K (ξ s) := by
    ext s; dsimp only [recipZeroKummerSol, E, K, ξ, A, γ, D]; ring_nf
  have hd1 : ∀ t : ℝ, 0 < t →
      HasDerivAt (recipZeroKummerSol r ρ m beta k b C₁ C₂)
        (E t * ((-A - γ / t) * K (ξ t) - (ξ t / t) * deriv K (ξ t))) t := fun t ht ↦ by
    have hK1 := (kummer_combo_differentiable γ hb C₁ C₂ (hξ_pos t ht)).1
    have hKζ : HasDerivAt (fun s ↦ K (ξ s)) (deriv K (ξ t) * (-ξ t / t)) t :=
      hK1.hasDerivAt.comp t (hξ_deriv t ht)
    rw [hEq]
    refine ((hE_deriv t ht).fun_mul hKζ).congr_deriv ?_
    ring
  refine ⟨fun t ht ↦ (hd1 t ht).differentiableAt, fun h hh ↦ ?_⟩
  have hd1_ev : deriv (recipZeroKummerSol r ρ m beta k b C₁ C₂) =ᶠ[𝓝 h]
      fun t ↦ E t * ((-A - γ / t) * K (ξ t) - (ξ t / t) * deriv K (ξ t)) := by
    filter_upwards [eventually_gt_nhds hh] with t ht using (hd1 t ht).deriv
  rw [hd1_ev.differentiableAt_iff]
  have hK_diff := kummer_combo_differentiable γ hb C₁ C₂ (hξ_pos h hh)
  have h1_term : DifferentiableAt ℝ (fun t : ℝ ↦ -A - γ / t) h :=
    (differentiableAt_const (-A)).sub ((differentiableAt_const γ).div differentiableAt_id hh.ne')
  have h2_term : DifferentiableAt ℝ (fun t : ℝ ↦ ξ t / t) h :=
    (hξ_deriv h hh).differentiableAt.div differentiableAt_id hh.ne'
  exact (hE_deriv h hh).differentiableAt.mul
    ((h1_term.mul (hK_diff.1.comp h (hξ_deriv h hh).differentiableAt)).sub
      (h2_term.mul (hK_diff.2.comp h (hξ_deriv h hh).differentiableAt)))

/-- The Kummer / Tricomi combination `recipZeroKummerSol` solves `recipZeroOde2` on `0 < h`
whenever `0 < beta` and the discriminant inside `γ` is nonnegative. -/
theorem recipZeroOde2_kummerSol (r ρ m beta k b C₁ C₂ : ℝ)
    (hbeta : 0 < beta) (hdisc : 0 ≤ 4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 +
      4 * k * (k - ρ * beta) * b + beta ^ 2)
    {h : ℝ} (hh : 0 < h) :
    recipZeroOde2 r ρ m beta k b (recipZeroKummerSol r ρ m beta k b C₁ C₂) h = 0 := by
  set D := 4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 + 4 * k * (k - ρ * beta) * b + beta ^ 2
  set γ := (beta + Real.sqrt D) / (4 * beta)
  set A := m ^ 2 * r * (b - 1)
  have hγ_pos : 0 < γ := by
    have : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
    dsimp only [γ]; positivity
  have hb : ∀ n : ℕ, 2 * γ + 1 / 2 + n ≠ 0 := fun n ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  set K : ℝ → ℝ := fun t ↦ C₁ * (Complex.kummerM (γ : ℂ) ((2 * γ + 1 / 2 : ℝ) : ℂ) (t : ℂ)).re +
    C₂ * (Complex.tricomiU (γ : ℂ) ((2 * γ + 1 / 2 : ℝ) : ℂ) (t : ℂ)).re
  set ξ : ℝ → ℝ := fun t ↦ 1 / (2 * beta ^ 2 * t)
  set E : ℝ → ℝ := fun t ↦ Real.exp (-A * t) * t ^ (-γ)
  have hξ_pos : ∀ t : ℝ, 0 < t → 0 < ξ t := fun t ht ↦ by dsimp only [ξ]; positivity
  have hξ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt ξ (-ξ t / t) t := fun t ht ↦ by
    refine ((hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id' t).const_mul (2 * beta ^ 2))
      (by positivity)).congr_deriv ?_
    dsimp only [ξ]
    field_simp [ht.ne', hbeta.ne']
    ring
  have hE_deriv : ∀ t : ℝ, 0 < t → HasDerivAt E (E t * (-A - γ / t)) t := fun t ht ↦ by
    have h1 := ((hasDerivAt_id' t).const_mul (-A)).exp
    have h2 := (hasDerivAt_id' t).rpow_const (p := -γ) (Or.inl ht.ne')
    refine (h1.fun_mul h2).congr_deriv ?_
    dsimp only [E]
    rw [Real.rpow_sub_one ht.ne']
    field_simp [ht.ne']
    ring
  have hEq : recipZeroKummerSol r ρ m beta k b C₁ C₂ = fun s ↦ E s * K (ξ s) := by
    ext s; dsimp only [recipZeroKummerSol, E, K, ξ, A, γ, D]; ring_nf
  have hd1_formula : ∀ t : ℝ, 0 < t →
      deriv (recipZeroKummerSol r ρ m beta k b C₁ C₂) t =
        E t * ((-A - γ / t) * K (ξ t) - (ξ t / t) * deriv K (ξ t)) := fun t ht ↦ by
    have hK1 := (kummer_combo_differentiable γ hb C₁ C₂ (hξ_pos t ht)).1
    have hKζ : HasDerivAt (fun s ↦ K (ξ s)) (deriv K (ξ t) * (-ξ t / t)) t :=
      hK1.hasDerivAt.comp t (hξ_deriv t ht)
    rw [hEq, ((hE_deriv t ht).fun_mul hKζ).deriv]
    ring
  have hd1_ev : deriv (recipZeroKummerSol r ρ m beta k b C₁ C₂) =ᶠ[𝓝 h]
      fun t ↦ E t * ((-A - γ / t) * K (ξ t) - (ξ t / t) * deriv K (ξ t)) := by
    filter_upwards [eventually_gt_nhds hh] with t ht using hd1_formula t ht
  have hK_diff := kummer_combo_differentiable γ hb C₁ C₂ (hξ_pos h hh)
  have hKζ1 : HasDerivAt (fun s ↦ K (ξ s)) (deriv K (ξ h) * (-ξ h / h)) h :=
    hK_diff.1.hasDerivAt.comp h (hξ_deriv h hh)
  have hKζ2 : HasDerivAt (fun s ↦ deriv K (ξ s)) (deriv (deriv K) (ξ h) * (-ξ h / h)) h :=
    hK_diff.2.hasDerivAt.comp h (hξ_deriv h hh)
  have h1_term : HasDerivAt (fun t : ℝ ↦ -A - γ / t) (γ / h ^ 2) h := by
    refine ((hasDerivAt_const h (-A)).sub
      ((hasDerivAt_const h γ).div (hasDerivAt_id' h) hh.ne')).congr_deriv ?_
    ring
  have h2_term : HasDerivAt (fun t : ℝ ↦ ξ t / t) (-2 * ξ h / h ^ 2) h := by
    refine ((hξ_deriv h hh).div (hasDerivAt_id' h) hh.ne').congr_deriv ?_
    field_simp [hh.ne']; ring
  have hd2 := ((hE_deriv h hh).fun_mul
    ((h1_term.fun_mul hKζ1).fun_sub (h2_term.fun_mul hKζ2))).congr_of_eventuallyEq hd1_ev
  rw [recipZeroOde2_def, hd2.deriv, hd1_formula h hh, hEq]
  dsimp only
  have hodeK := kummer_combo_ode γ hb C₁ C₂ (hξ_pos h hh)
  dsimp only at hodeK
  have hξ_ne : ξ h ≠ 0 := (hξ_pos h hh).ne'
  have hdK2 : deriv (deriv K) (ξ h) =
      (γ * K (ξ h) - (2 * γ + 1 / 2 - ξ h) * deriv K (ξ h)) / ξ h := by
    rw [eq_div_iff hξ_ne]
    linear_combination hodeK
  have hE_ne : E h ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) (Real.rpow_pos_of_pos hh (-γ)).ne'
  have hsqrt_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hdisc
  rw [hdK2]
  set k0 := K (ξ h)
  set k1 := deriv K (ξ h)
  dsimp only [ξ, A, γ]
  field_simp [hE_ne, hh.ne', hbeta.ne']
  linear_combination (4 * E h * k0 * h ^ 2 * beta ^ 2) * hsqrt_sq

/-- `recipZeroAnsatz2` instantiated with `recipZeroKummerSol` solves `bsmReciprocalPde` on
`0 < x`, `m < y`, `0 < t`. -/
theorem bsmReciprocalPde_recipZeroKummerSol (r ρ m beta k b C₁ C₂ : ℝ)
    (hbeta : 0 < beta) (hdisc : 0 ≤ 4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 +
      4 * k * (k - ρ * beta) * b + beta ^ 2)
    {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1) (ht : 0 < z 2) :
    bsmReciprocalPde r ρ m beta k 0
      (jet3Ext (recipZeroAnsatz2 r ρ m beta k b
        (recipZeroKummerSol r ρ m beta k b C₁ C₂)) z) = 0 := by
  have hd := recipZeroKummerSol_differentiable r ρ m beta k b C₁ C₂ hbeta
  have hh_pos : 0 < z 2 / (z 1 - m) ^ 2 := div_pos ht (sq_pos_of_pos (sub_pos.mpr hy))
  exact bsmReciprocalPde_recipZeroAnsatz2_eq_zero r ρ m beta k b hbeta.ne'
    hd.1 hx hy ht (hd.2 _ hh_pos)
    (recipZeroOde2_kummerSol r ρ m beta k b C₁ C₂ hbeta hdisc hh_pos)

end Papers.arxiv_2212_12476
