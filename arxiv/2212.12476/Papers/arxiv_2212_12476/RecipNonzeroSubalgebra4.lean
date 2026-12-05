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
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.BesselSecondKind

import Papers.arxiv_2212_12476.ReductionCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Reciprocal-Volatility Subalgebra 2.2.4 (`{X₂ + b X₃, X₅ + p X₃}`) and Bessel Solution

Formalization of Subalgebra 2.2.4 in Subsection 2.2 of L.N. Bakirova, M.A. Shurygina, and
V.V. Shurygin, jr., *Symmetries of the Black-Scholes-Merton equation for European options*
(`arXiv:2212.12476v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), for `f(y) = k / (y - m)` with `g ≠ 0`:

- Invariant ansatz `recipNonzeroAnsatz4` and subalgebra invariance `recipNonzeroAnsatz4_invariant`;
- Exact reduced Bessel-type ODE `recipNonzeroOde4` and PDE-to-ODE reductions
  `bsmReciprocalPde_recipNonzeroAnsatz4`, `bsmReciprocalPde_recipNonzeroAnsatz4_eq_zero`;
- Bessel special-function solution `recipNonzeroBesselSol`, ODE verification
  `recipNonzeroOde4_besselSol`, and PDE solution `bsmReciprocalPde_recipNonzeroBesselSol`.

## Main declarations

- `recipNonzeroAnsatz4`, `recipNonzeroAnsatz4_def`, `recipNonzeroOde4`, `recipNonzeroOde4_def`.
- `recipNonzeroAnsatz4_invariant`.
- `bsmReciprocalPde_recipNonzeroAnsatz4`, `bsmReciprocalPde_recipNonzeroAnsatz4_eq_zero`.
- `recipNonzeroBesselSol`, `recipNonzeroBesselSol_def`, `recipNonzeroOde4_besselSol`,
  `bsmReciprocalPde_recipNonzeroBesselSol`.

## Source correspondence

`main.tex` (`arXiv:2212.12476v1`, Subsection 2.2.4, lines 454–481).

## Formalization Notes

- In Subalgebra 4 (`main.tex:479`), the Bessel order radicand is
  `4 (ρ² - 1) k² b² + 4 k (k - ρ β) b + β²` rather than
  `4 (ρ² - 1) k² b² - 4 k (4 β ρ - k) b + β²`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2212_12476

open Manifold

private lemma isOpen_posXgtY_quad (m : ℝ) : IsOpen {z : Fin 3 → ℝ | 0 < z 0 ∧ m < z 1} :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 1))

/-- Invariant ansatz `u(x, y, t) = x^b (y - m)^{γ₀} e^{φ(t, y)} w((y - m)^2 e^{-g t})` for
`{X₂ + b X₃, X₅ + p X₃}`. -/
@[expose] noncomputable def recipNonzeroAnsatz4 (r ρ m beta k g b p : ℝ) (w : ℝ → ℝ)
    (z : Fin 3 → ℝ) : ℝ :=
  let γ₀ := -((g - 2 * r + 2 * r * b) * beta + 2 * b * ρ * k * g) / (g * beta)
  let φ := -(g ^ 2 * z 1 * (2 * m - z 1) + 2 * p * beta ^ 2 * Real.exp (-g * z 2)) /
    (2 * g * beta ^ 2)
  z 0 ^ b * (z 1 - m) ^ γ₀ * Real.exp φ * w ((z 1 - m) ^ 2 * Real.exp (-g * z 2))

lemma recipNonzeroAnsatz4_def (r ρ m beta k g b p : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) :
    recipNonzeroAnsatz4 r ρ m beta k g b p w z =
      z 0 ^ b *
        (z 1 - m) ^ (-((g - 2 * r + 2 * r * b) * beta + 2 * b * ρ * k * g) / (g * beta)) *
        Real.exp (-(g ^ 2 * z 1 * (2 * m - z 1) + 2 * p * beta ^ 2 * Real.exp (-g * z 2)) /
          (2 * g * beta ^ 2)) *
        w ((z 1 - m) ^ 2 * Real.exp (-g * z 2)) := rfl

/-- Reduced Bessel-type second-order ODE for `{X₂ + b X₃, X₅ + p X₃}`. -/
@[expose] noncomputable def recipNonzeroOde4 (r ρ beta k g b p : ℝ) (w : ℝ → ℝ) (h : ℝ) : ℝ :=
  4 * g ^ 2 * beta ^ 2 * h ^ 2 * deriv (deriv w) h -
    2 * beta * g * (g * beta + 2 * b * ρ * k * g + 4 * beta * r * (b - 1)) * h * deriv w h +
    (2 * p * g ^ 2 * h +
      (6 * g * beta ^ 2 * r * b - 8 * beta ^ 2 * r ^ 2 * b + 4 * beta ^ 2 * r ^ 2 * b ^ 2 -
        6 * g * beta ^ 2 * r + k ^ 2 * b ^ 2 * g ^ 2 - k ^ 2 * b * g ^ 2 +
        4 * b ^ 2 * ρ * beta * k * g * r + 2 * g ^ 2 * beta ^ 2 + 4 * beta ^ 2 * r ^ 2 +
        4 * g ^ 2 * beta * b * ρ * k - 4 * b * ρ * beta * r * k * g)) * w h

lemma recipNonzeroOde4_def (r ρ beta k g b p : ℝ) (w : ℝ → ℝ) (h : ℝ) :
    recipNonzeroOde4 r ρ beta k g b p w h =
      4 * g ^ 2 * beta ^ 2 * h ^ 2 * deriv (deriv w) h -
        2 * beta * g * (g * beta + 2 * b * ρ * k * g + 4 * beta * r * (b - 1)) * h * deriv w h +
        (2 * p * g ^ 2 * h +
          (6 * g * beta ^ 2 * r * b - 8 * beta ^ 2 * r ^ 2 * b + 4 * beta ^ 2 * r ^ 2 * b ^ 2 -
            6 * g * beta ^ 2 * r + k ^ 2 * b ^ 2 * g ^ 2 - k ^ 2 * b * g ^ 2 +
            4 * b ^ 2 * ρ * beta * k * g * r + 2 * g ^ 2 * beta ^ 2 + 4 * beta ^ 2 * r ^ 2 +
            4 * g ^ 2 * beta * b * ρ * k - 4 * b * ρ * beta * r * k * g)) * w h := rfl

private lemma recipNonzeroAnsatz4_derivs1 (r ρ m beta k g b p : ℝ) (hg : g ≠ 0)
    (hbeta : beta ≠ 0) {w : ℝ → ℝ} {q : Fin 3 → ℝ} (hq0 : 0 < q 0) (hq1 : m < q 1)
    (hw : DifferentiableAt ℝ w ((q 1 - m) ^ 2 * Real.exp (-g * q 2))) :
    let γ₀ := -((g - 2 * r + 2 * r * b) * beta + 2 * b * ρ * k * g) / (g * beta)
    let φ := -(g ^ 2 * q 1 * (2 * m - q 1) + 2 * p * beta ^ 2 * Real.exp (-g * q 2)) /
      (2 * g * beta ^ 2)
    let h := (q 1 - m) ^ 2 * Real.exp (-g * q 2)
    HasSpatialDerivAt 0 (recipNonzeroAnsatz4 r ρ m beta k g b p w)
        (b * q 0 ^ (b - 1) * (q 1 - m) ^ γ₀ * Real.exp φ * w h) q ∧
      HasSpatialDerivAt 1 (recipNonzeroAnsatz4 r ρ m beta k g b p w)
        (q 0 ^ b *
          ((γ₀ * (q 1 - m) ^ (γ₀ - 1) +
              (q 1 - m) ^ γ₀ * (g ^ 2 * (q 1 - m) / (g * beta ^ 2))) *
              Real.exp φ * w h +
            (q 1 - m) ^ γ₀ * Real.exp φ * deriv w h *
              (2 * (q 1 - m) * Real.exp (-g * q 2)))) q ∧
      HasSpatialDerivAt 2 (recipNonzeroAnsatz4 r ρ m beta k g b p w)
        (q 0 ^ b * (q 1 - m) ^ γ₀ * Real.exp φ *
          ((2 * p * beta ^ 2 * g * Real.exp (-g * q 2) / (2 * g * beta ^ 2)) * w h +
            deriv w h * (-g * (q 1 - m) ^ 2 * Real.exp (-g * q 2)))) q := by
  intro γ₀ φ h
  have dφ1 : HasSpatialDerivAt 1
      (fun s : Fin 3 → ℝ ↦
        -(g ^ 2 * s 1 * (2 * m - s 1) + 2 * p * beta ^ 2 * Real.exp (-g * s 2)) /
          (2 * g * beta ^ 2))
      (g ^ 2 * (q 1 - m) / (g * beta ^ 2)) q := by
    refine (((((hasSpatialDerivAt_const 1 (g ^ 2) q).mul (hasSpatialDerivAt_coord_self 1 q)).mul
      ((hasSpatialDerivAt_const 1 (2 * m) q).sub (hasSpatialDerivAt_coord_self 1 q))).add
      (hasSpatialDerivAt_const_of_indep (i := 1)
        (u := fun s ↦ 2 * p * beta ^ 2 * Real.exp (-g * s 2))
        (fun τ ↦ by simp))).neg.div_const (2 * g * beta ^ 2)).congr_deriv ?_
    field_simp [hg, hbeta]; ring
  have dφ2 : HasSpatialDerivAt 2
      (fun s : Fin 3 → ℝ ↦
        -(g ^ 2 * s 1 * (2 * m - s 1) + 2 * p * beta ^ 2 * Real.exp (-g * s 2)) /
          (2 * g * beta ^ 2))
      (2 * p * beta ^ 2 * g * Real.exp (-g * q 2) / (2 * g * beta ^ 2)) q := by
    refine (((hasSpatialDerivAt_const_of_indep (i := 2)
        (u := fun s ↦ g ^ 2 * s 1 * (2 * m - s 1)) (fun τ ↦ by simp)).add
      ((hasSpatialDerivAt_const 2 (2 * p * beta ^ 2) q).mul
        (((hasSpatialDerivAt_const 2 (-g) q).mul
          (hasSpatialDerivAt_coord_self 2 q)).exp))).neg.div_const (2 * g * beta ^ 2)).congr_deriv
      ?_
    ring
  have dh1 : HasSpatialDerivAt 1 (fun s : Fin 3 → ℝ ↦ (s 1 - m) ^ 2 * Real.exp (-g * s 2))
      (2 * (q 1 - m) * Real.exp (-g * q 2)) q := by
    refine ((((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 m q)).pow 2).mul
      (hasSpatialDerivAt_const_of_indep (i := 1) (u := fun s ↦ Real.exp (-g * s 2))
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have dh2 : HasSpatialDerivAt 2 (fun s : Fin 3 → ℝ ↦ (s 1 - m) ^ 2 * Real.exp (-g * s 2))
      (-g * (q 1 - m) ^ 2 * Real.exp (-g * q 2)) q := by
    refine ((hasSpatialDerivAt_const_of_indep (i := 2) (u := fun s ↦ (s 1 - m) ^ 2)
        (fun τ ↦ by simp)).mul
      (((hasSpatialDerivAt_const 2 (-g) q).mul
        (hasSpatialDerivAt_coord_self 2 q)).exp)).congr_deriv ?_
    ring
  refine ⟨?_, ?_, ?_⟩
  · refine (((((hasSpatialDerivAt_coord_self 0 q).rpow_const b hq0).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ (s 1 - m) ^ γ₀)
        (fun τ ↦ by simp))).mul
      (hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun s ↦ Real.exp (-(g ^ 2 * s 1 * (2 * m - s 1) +
          2 * p * beta ^ 2 * Real.exp (-g * s 2)) / (2 * g * beta ^ 2)))
        (fun τ ↦ by simp))).mul
      (hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun s ↦ w ((s 1 - m) ^ 2 * Real.exp (-g * s 2)))
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  · refine ((((hasSpatialDerivAt_const_of_indep (i := 1) (u := fun s ↦ s 0 ^ b)
        (fun τ ↦ by simp)).mul
      (((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 m q)).rpow_const
        γ₀ (sub_pos.mpr hq1))).mul dφ1.exp).mul (dh1.deriv_comp hw)).congr_deriv ?_
    ring
  · refine (((hasSpatialDerivAt_const_of_indep (i := 2) (u := fun s ↦ s 0 ^ b * (s 1 - m) ^ γ₀)
        (fun τ ↦ by simp)).mul dφ2.exp).mul (dh2.deriv_comp hw)).congr_deriv ?_
    ring

/-- Subalgebra `{X₂ + b X₃, X₅ + p X₃}` invariance of `recipNonzeroAnsatz4`. -/
theorem recipNonzeroAnsatz4_invariant (r ρ m beta k g b p : ℝ) {w : ℝ → ℝ} {z : Fin 3 → ℝ}
    (hg : g ≠ 0) (hbeta : beta ≠ 0) (hx : 0 < z 0) (hy : m < z 1)
    (hw : DifferentiableAt ℝ w ((z 1 - m) ^ 2 * Real.exp (-g * z 2))) :
    (bsmX2 + b • bsmX3).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipNonzeroAnsatz4 r ρ m beta k g b p w q.1) z
        (recipNonzeroAnsatz4 r ρ m beta k g b p w z) = 0 ∧
      (bsmRecipNonzeroX5 r ρ m beta k g + p • bsmX3).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipNonzeroAnsatz4 r ρ m beta k g b p w q.1) z
        (recipNonzeroAnsatz4 r ρ m beta k g b p w z) = 0 := by
  obtain ⟨h0, h1, h2⟩ := recipNonzeroAnsatz4_derivs1 r ρ m beta k g b p hg hbeta hx hy hw
  have hym : z 1 - m ≠ 0 := (sub_pos.mpr hy).ne'
  set γ₀ := -((g - 2 * r + 2 * r * b) * beta + 2 * b * ρ * k * g) / (g * beta)
  have hdiff : DifferentiableAt ℝ (recipNonzeroAnsatz4 r ρ m beta k g b p w) z := by
    have hxb := (Real.differentiableAt_rpow_const_of_ne b hx.ne').comp z (diffAt_coord 0 z)
    have hyγ := (Real.differentiableAt_rpow_const_of_ne γ₀ hym).comp z
      ((diffAt_coord 1 z).sub (differentiableAt_const m))
    have hexp_t : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ Real.exp (-g * q 2)) z :=
      ((diffAt_coord 2 z).const_mul (-g)).exp
    have hφ : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦
        -(g ^ 2 * q 1 * (2 * m - q 1) + 2 * p * beta ^ 2 * Real.exp (-g * q 2)) /
          (2 * g * beta ^ 2)) z := by
      have h1' : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ g ^ 2 * q 1 * (2 * m - q 1)) z :=
        ((diffAt_coord 1 z).const_mul (g ^ 2)).fun_mul ((diffAt_coord 1 z).const_sub (2 * m))
      have h2' : DifferentiableAt ℝ
          (fun q : Fin 3 → ℝ ↦ 2 * p * beta ^ 2 * Real.exp (-g * q 2)) z :=
        hexp_t.const_mul (2 * p * beta ^ 2)
      simpa only [div_eq_mul_inv] using
        ((h1'.fun_add h2').fun_neg).mul_const (2 * g * beta ^ 2)⁻¹
    have hh : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ (q 1 - m) ^ 2 * Real.exp (-g * q 2)) z :=
      (((diffAt_coord 1 z).sub_const m).fun_pow 2).fun_mul hexp_t
    exact ((hxb.mul hyγ).mul hφ.exp).mul (hw.comp z hh)
  constructor
  · rw [actionBase_sub_graph hdiff]
    simp only [ScalarPdeVectorField.add_eta, bsmX2_eta, ScalarPdeVectorField.smul_eta,
      bsmX3_eta, zero_add, ScalarPdeVectorField.add_xi, bsmX2_xi,
      ScalarPdeVectorField.smul_xi, bsmX3_xi, Pi.add_apply, Pi.zero_apply,
      smul_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, zero_mul, h0.spatialPartial_eq, recipNonzeroAnsatz4_def]
    rw [Real.rpow_sub_one hx.ne' b]
    dsimp only [γ₀]
    field_simp [hx.ne']
    ring
  · rw [actionBase_sub_graph hdiff]
    simp only [ScalarPdeVectorField.add_eta, bsmRecipNonzeroX5_eta, ScalarPdeVectorField.smul_eta,
      bsmX3_eta, ScalarPdeVectorField.add_xi, bsmRecipNonzeroX5_xi,
      ScalarPdeVectorField.smul_xi, bsmX3_xi, Pi.add_apply, Pi.zero_apply,
      smul_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, h0.spatialPartial_eq, h1.spatialPartial_eq,
      h2.spatialPartial_eq, recipNonzeroAnsatz4_def]
    have hexp : Real.exp (-g * z 2) = (Real.exp (g * z 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [Real.rpow_sub_one hx.ne' b, Real.rpow_sub_one hym γ₀, hexp]
    dsimp only [γ₀]
    field_simp [hx.ne', hym, hg, hbeta, Real.exp_ne_zero (g * z 2)]
    ring

/-- Exact PDE-to-ODE reduction identity for `{X₂ + b X₃, X₅ + p X₃}`. -/
theorem bsmReciprocalPde_recipNonzeroAnsatz4 (r ρ m beta k g b p : ℝ)
    (hg : g ≠ 0) (hbeta : beta ≠ 0) {w : ℝ → ℝ} (hw1 : ∀ y, 0 < y → DifferentiableAt ℝ w y)
    {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1)
    (hw2 : DifferentiableAt ℝ (deriv w) ((z 1 - m) ^ 2 * Real.exp (-g * z 2))) :
    let γ₀ := -((g - 2 * r + 2 * r * b) * beta + 2 * b * ρ * k * g) / (g * beta)
    let φ := -(g ^ 2 * z 1 * (2 * m - z 1) + 2 * p * beta ^ 2 * Real.exp (-g * z 2)) /
      (2 * g * beta ^ 2)
    let h := (z 1 - m) ^ 2 * Real.exp (-g * z 2)
    bsmReciprocalPde r ρ m beta k g (jet3Ext (recipNonzeroAnsatz4 r ρ m beta k g b p w) z) =
      (z 0 ^ b * (z 1 - m) ^ γ₀ * Real.exp φ / (2 * g ^ 2 * (z 1 - m) ^ 2)) *
        recipNonzeroOde4 r ρ beta k g b p w h := by
  intro γ₀ φ h
  let U : Set (Fin 3 → ℝ) := {q | 0 < q 0 ∧ m < q 1}
  have hzU : z ∈ U := ⟨hx, hy⟩
  have hpos : ∀ q : Fin 3 → ℝ, m < q 1 → 0 < (q 1 - m) ^ 2 * Real.exp (-g * q 2) := fun q hq1 ↦
    mul_pos (sq_pos_of_pos (sub_pos.mpr hq1)) (Real.exp_pos _)
  have dφ1 : ∀ q : Fin 3 → ℝ, HasSpatialDerivAt 1
      (fun s : Fin 3 → ℝ ↦
        -(g ^ 2 * s 1 * (2 * m - s 1) + 2 * p * beta ^ 2 * Real.exp (-g * s 2)) /
          (2 * g * beta ^ 2))
      (g ^ 2 * (q 1 - m) / (g * beta ^ 2)) q := fun q ↦ by
    refine (((((hasSpatialDerivAt_const 1 (g ^ 2) q).mul (hasSpatialDerivAt_coord_self 1 q)).mul
      ((hasSpatialDerivAt_const 1 (2 * m) q).sub (hasSpatialDerivAt_coord_self 1 q))).add
      (hasSpatialDerivAt_const_of_indep (i := 1)
        (u := fun s ↦ 2 * p * beta ^ 2 * Real.exp (-g * s 2))
        (fun τ ↦ by simp))).neg.div_const (2 * g * beta ^ 2)).congr_deriv ?_
    field_simp [hg, hbeta]; ring
  have dh1 : ∀ q : Fin 3 → ℝ,
      HasSpatialDerivAt 1 (fun s : Fin 3 → ℝ ↦ (s 1 - m) ^ 2 * Real.exp (-g * s 2))
        (2 * (q 1 - m) * Real.exp (-g * q 2)) q := fun q ↦ by
    refine ((((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 m q)).pow 2).mul
      (hasSpatialDerivAt_const_of_indep (i := 1) (u := fun s ↦ Real.exp (-g * s 2))
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have du0 : ∀ q ∈ U, HasSpatialDerivAt 0 (recipNonzeroAnsatz4 r ρ m beta k g b p w)
      (b * q 0 ^ (b - 1) * (q 1 - m) ^ γ₀ *
        Real.exp (-(g ^ 2 * q 1 * (2 * m - q 1) + 2 * p * beta ^ 2 * Real.exp (-g * q 2)) /
          (2 * g * beta ^ 2)) *
        w ((q 1 - m) ^ 2 * Real.exp (-g * q 2))) q := fun q ⟨hq0, hq1⟩ ↦
    (recipNonzeroAnsatz4_derivs1 r ρ m beta k g b p hg hbeta hq0 hq1 (hw1 _ (hpos q hq1))).1
  have du1 : ∀ q ∈ U, HasSpatialDerivAt 1 (recipNonzeroAnsatz4 r ρ m beta k g b p w)
      (q 0 ^ b *
        ((γ₀ * (q 1 - m) ^ (γ₀ - 1) + (q 1 - m) ^ γ₀ * (g ^ 2 * (q 1 - m) / (g * beta ^ 2))) *
            Real.exp (-(g ^ 2 * q 1 * (2 * m - q 1) + 2 * p * beta ^ 2 * Real.exp (-g * q 2)) /
              (2 * g * beta ^ 2)) *
            w ((q 1 - m) ^ 2 * Real.exp (-g * q 2)) +
          (q 1 - m) ^ γ₀ *
            Real.exp (-(g ^ 2 * q 1 * (2 * m - q 1) + 2 * p * beta ^ 2 * Real.exp (-g * q 2)) /
              (2 * g * beta ^ 2)) *
            deriv w ((q 1 - m) ^ 2 * Real.exp (-g * q 2)) *
            (2 * (q 1 - m) * Real.exp (-g * q 2)))) q := fun q ⟨hq0, hq1⟩ ↦
    (recipNonzeroAnsatz4_derivs1 r ρ m beta k g b p hg hbeta hq0 hq1 (hw1 _ (hpos q hq1))).2.1
  have du2 : HasSpatialDerivAt 2 (recipNonzeroAnsatz4 r ρ m beta k g b p w)
      (z 0 ^ b * (z 1 - m) ^ γ₀ * Real.exp φ *
        ((2 * p * beta ^ 2 * g * Real.exp (-g * z 2) / (2 * g * beta ^ 2)) * w h +
          deriv w h * (-g * (z 1 - m) ^ 2 * Real.exp (-g * z 2)))) z :=
    (recipNonzeroAnsatz4_derivs1 r ρ m beta k g b p hg hbeta hx hy (hw1 _ (hpos z hy))).2.2
  have du00 : HasSpatialDerivAt 0
      (fun q : Fin 3 → ℝ ↦ b * q 0 ^ (b - 1) * (q 1 - m) ^ γ₀ *
        Real.exp (-(g ^ 2 * q 1 * (2 * m - q 1) + 2 * p * beta ^ 2 * Real.exp (-g * q 2)) /
          (2 * g * beta ^ 2)) *
        w ((q 1 - m) ^ 2 * Real.exp (-g * q 2)))
      (b * (b - 1) * z 0 ^ (b - 1 - 1) * (z 1 - m) ^ γ₀ * Real.exp φ * w h) z := by
    refine (((((hasSpatialDerivAt_const 0 b z).mul
      ((hasSpatialDerivAt_coord_self 0 z).rpow_const (b - 1) hx)).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ (s 1 - m) ^ γ₀)
        (fun τ ↦ by simp))).mul
      (hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun s ↦ Real.exp (-(g ^ 2 * s 1 * (2 * m - s 1) +
          2 * p * beta ^ 2 * Real.exp (-g * s 2)) / (2 * g * beta ^ 2)))
        (fun τ ↦ by simp))).mul
      (hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun s ↦ w ((s 1 - m) ^ 2 * Real.exp (-g * s 2)))
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have du10 : HasSpatialDerivAt 0
      (fun q : Fin 3 → ℝ ↦ q 0 ^ b *
        ((γ₀ * (q 1 - m) ^ (γ₀ - 1) + (q 1 - m) ^ γ₀ * (g ^ 2 * (q 1 - m) / (g * beta ^ 2))) *
            Real.exp (-(g ^ 2 * q 1 * (2 * m - q 1) + 2 * p * beta ^ 2 * Real.exp (-g * q 2)) /
              (2 * g * beta ^ 2)) *
            w ((q 1 - m) ^ 2 * Real.exp (-g * q 2)) +
          (q 1 - m) ^ γ₀ *
            Real.exp (-(g ^ 2 * q 1 * (2 * m - q 1) + 2 * p * beta ^ 2 * Real.exp (-g * q 2)) /
              (2 * g * beta ^ 2)) *
            deriv w ((q 1 - m) ^ 2 * Real.exp (-g * q 2)) *
            (2 * (q 1 - m) * Real.exp (-g * q 2))))
      (b * z 0 ^ (b - 1) *
        ((γ₀ * (z 1 - m) ^ (γ₀ - 1) + (z 1 - m) ^ γ₀ * (g ^ 2 * (z 1 - m) / (g * beta ^ 2))) *
            Real.exp φ * w h +
          (z 1 - m) ^ γ₀ * Real.exp φ * deriv w h *
            (2 * (z 1 - m) * Real.exp (-g * z 2)))) z := by
    refine (((hasSpatialDerivAt_coord_self 0 z).rpow_const b hx).mul
      (hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun s ↦ (γ₀ * (s 1 - m) ^ (γ₀ - 1) +
            (s 1 - m) ^ γ₀ * (g ^ 2 * (s 1 - m) / (g * beta ^ 2))) *
            Real.exp (-(g ^ 2 * s 1 * (2 * m - s 1) +
              2 * p * beta ^ 2 * Real.exp (-g * s 2)) / (2 * g * beta ^ 2)) *
            w ((s 1 - m) ^ 2 * Real.exp (-g * s 2)) +
          (s 1 - m) ^ γ₀ *
            Real.exp (-(g ^ 2 * s 1 * (2 * m - s 1) +
              2 * p * beta ^ 2 * Real.exp (-g * s 2)) / (2 * g * beta ^ 2)) *
            deriv w ((s 1 - m) ^ 2 * Real.exp (-g * s 2)) *
            (2 * (s 1 - m) * Real.exp (-g * s 2)))
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have ddh1_1 : HasSpatialDerivAt 1 (fun q : Fin 3 → ℝ ↦ 2 * (q 1 - m) * Real.exp (-g * q 2))
      (2 * Real.exp (-g * z 2)) z := by
    refine (((hasSpatialDerivAt_const 1 2 z).mul
      ((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z))).mul
      (hasSpatialDerivAt_const_of_indep (i := 1) (u := fun s ↦ Real.exp (-g * s 2))
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have du11 : HasSpatialDerivAt 1
      (fun q : Fin 3 → ℝ ↦ q 0 ^ b *
        ((γ₀ * (q 1 - m) ^ (γ₀ - 1) + (q 1 - m) ^ γ₀ * (g ^ 2 * (q 1 - m) / (g * beta ^ 2))) *
            Real.exp (-(g ^ 2 * q 1 * (2 * m - q 1) + 2 * p * beta ^ 2 * Real.exp (-g * q 2)) /
              (2 * g * beta ^ 2)) *
            w ((q 1 - m) ^ 2 * Real.exp (-g * q 2)) +
          (q 1 - m) ^ γ₀ *
            Real.exp (-(g ^ 2 * q 1 * (2 * m - q 1) + 2 * p * beta ^ 2 * Real.exp (-g * q 2)) /
              (2 * g * beta ^ 2)) *
            deriv w ((q 1 - m) ^ 2 * Real.exp (-g * q 2)) *
            (2 * (q 1 - m) * Real.exp (-g * q 2))))
      (z 0 ^ b * Real.exp φ *
        (((γ₀ * (γ₀ - 1) * (z 1 - m) ^ (γ₀ - 1 - 1) +
            γ₀ * (z 1 - m) ^ (γ₀ - 1) * (g ^ 2 * (z 1 - m) / (g * beta ^ 2)) +
            (z 1 - m) ^ γ₀ * (g ^ 2 / (g * beta ^ 2))) +
          (γ₀ * (z 1 - m) ^ (γ₀ - 1) + (z 1 - m) ^ γ₀ * (g ^ 2 * (z 1 - m) / (g * beta ^ 2))) *
            (g ^ 2 * (z 1 - m) / (g * beta ^ 2))) * w h +
          2 * (γ₀ * (z 1 - m) ^ (γ₀ - 1) + (z 1 - m) ^ γ₀ * (g ^ 2 * (z 1 - m) / (g * beta ^ 2))) *
            deriv w h * (2 * (z 1 - m) * Real.exp (-g * z 2)) +
          (z 1 - m) ^ γ₀ *
            (deriv (deriv w) h * (2 * (z 1 - m) * Real.exp (-g * z 2)) ^ 2 +
              deriv w h * (2 * Real.exp (-g * z 2))))) z := by
    have hym := sub_pos.mpr hy
    have hpow := ((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).rpow_const
      γ₀ hym
    have hexp := (dφ1 z).exp
    have hcoef := ((hasSpatialDerivAt_const 1 γ₀ z).mul
      (((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).rpow_const
        (γ₀ - 1) hym)).add
      (hpow.mul (((hasSpatialDerivAt_const 1 (g ^ 2) z).mul
        ((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z))).div_const
        (g * beta ^ 2)))
    have ha := (hcoef.mul hexp).mul ((dh1 z).deriv_comp (hw1 _ (hpos z hy)))
    have hb := ((hpow.mul hexp).mul ((dh1 z).deriv_comp hw2)).mul ddh1_1
    refine ((hasSpatialDerivAt_const_of_indep (i := 1) (u := fun s ↦ s 0 ^ b)
        (fun τ ↦ by simp)).mul (ha.add hb)).congr_deriv ?_
    ring
  have hx0 : z 0 ≠ 0 := hx.ne'
  have hym : z 1 - m ≠ 0 := (sub_pos.mpr hy).ne'
  have hxb : z 0 ^ b ≠ 0 := (Real.rpow_pos_of_pos hx b).ne'
  have hyγ : (z 1 - m) ^ γ₀ ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hy) γ₀).ne'
  have hp1 : z 0 ^ (b - 1) = z 0 ^ b / z 0 := Real.rpow_sub_one hx0 b
  have hp2 : z 0 ^ (b - 1 - 1) = z 0 ^ b / z 0 ^ 2 := by
    rw [Real.rpow_sub_one hx0 (b - 1), hp1]; field_simp [hx0]
  have hg1 : (z 1 - m) ^ (γ₀ - 1) = (z 1 - m) ^ γ₀ / (z 1 - m) := Real.rpow_sub_one hym γ₀
  have hg2 : (z 1 - m) ^ (γ₀ - 1 - 1) = (z 1 - m) ^ γ₀ / (z 1 - m) ^ 2 := by
    rw [Real.rpow_sub_one hym (γ₀ - 1), hg1]; field_simp [hym]
  rw [bsmReciprocalPde_def, jet3Ext_def, recipNonzeroAnsatz4_def, recipNonzeroOde4_def]
  dsimp only
  rw [(du0 z hzU).spatialPartial_eq, (du1 z hzU).spatialPartial_eq, du2.spatialPartial_eq,
    spatialPartial_eq_of_forall_mem (isOpen_posXgtY_quad m) hzU du0 du00,
    spatialPartial_eq_of_forall_mem (isOpen_posXgtY_quad m) hzU du1 du10,
    spatialPartial_eq_of_forall_mem (isOpen_posXgtY_quad m) hzU du1 du11,
    hp1, hp2, hg1, hg2]
  dsimp only [φ, h, γ₀]
  field_simp [hx0, hym, hxb, hyγ, hg, hbeta]
  ring

/-- Any twice-differentiable solution `w` of `recipNonzeroOde4` yields a solution
`recipNonzeroAnsatz4` of `bsmReciprocalPde` on `0 < x`, `m < y` when `g ≠ 0` and `beta ≠ 0`. -/
theorem bsmReciprocalPde_recipNonzeroAnsatz4_eq_zero (r ρ m beta k g b p : ℝ)
    (hg : g ≠ 0) (hbeta : beta ≠ 0) {w : ℝ → ℝ} (hw1 : ∀ y, 0 < y → DifferentiableAt ℝ w y)
    {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1)
    (hw2 : DifferentiableAt ℝ (deriv w) ((z 1 - m) ^ 2 * Real.exp (-g * z 2)))
    (hode : recipNonzeroOde4 r ρ beta k g b p w ((z 1 - m) ^ 2 * Real.exp (-g * z 2)) = 0) :
    bsmReciprocalPde r ρ m beta k g (jet3Ext (recipNonzeroAnsatz4 r ρ m beta k g b p w) z) = 0 := by
  rw [bsmReciprocalPde_recipNonzeroAnsatz4 r ρ m beta k g b p hg hbeta hw1 hx hy hw2, hode,
    mul_zero]

/-- Bessel special-function solution (with `γ = ((4 r (b - 1) + 3 g) β + 2 b k g ρ) / (4 g β)`
and repaired order `n = √(4 (ρ² - 1) k² b² + 4 k (k - ρ β) b + β²) / (2 β)`) of
`recipNonzeroOde4`. -/
@[expose] noncomputable def recipNonzeroBesselSol (r ρ beta k g b p C₁ C₂ : ℝ) (h : ℝ) : ℝ :=
  let γ := ((4 * r * (b - 1) + 3 * g) * beta + 2 * b * k * g * ρ) / (4 * g * beta)
  let n := Real.sqrt (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 + 4 * k * (k - ρ * beta) * b + beta ^ 2) /
    (2 * beta)
  let ξ := Real.sqrt (2 * p * h) / beta
  h ^ γ * (C₁ * Real.besselJ n ξ + C₂ * Real.besselY n ξ)

lemma recipNonzeroBesselSol_def (r ρ beta k g b p C₁ C₂ h : ℝ) :
    recipNonzeroBesselSol r ρ beta k g b p C₁ C₂ h =
      h ^ (((4 * r * (b - 1) + 3 * g) * beta + 2 * b * k * g * ρ) / (4 * g * beta)) *
        (C₁ * Real.besselJ
            (Real.sqrt
                (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 + 4 * k * (k - ρ * beta) * b + beta ^ 2) /
              (2 * beta))
            (Real.sqrt (2 * p * h) / beta) +
          C₂ * Real.besselY
            (Real.sqrt
                (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 + 4 * k * (k - ρ * beta) * b + beta ^ 2) /
              (2 * beta))
            (Real.sqrt (2 * p * h) / beta)) := rfl

private lemma bessel_combo_differentiable (n C₁ C₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (fun t ↦ C₁ * Real.besselJ n t + C₂ * Real.besselY n t) x ∧
    DifferentiableAt ℝ
      (deriv (fun t ↦ C₁ * Real.besselJ n t + C₂ * Real.besselY n t)) x := by
  have hJ : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (Real.besselJ n) t :=
    fun t ht ↦ (Real.hasDerivAt_besselJ_div n ht).differentiableAt
  have hY : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (Real.besselY n) t :=
    fun t ht ↦ (Real.hasDerivAt_besselY_div n ht).differentiableAt
  refine ⟨((hJ x hx).const_mul C₁).add ((hY x hx).const_mul C₂), ?_⟩
  have hev : deriv (fun t ↦ C₁ * Real.besselJ n t + C₂ * Real.besselY n t) =ᶠ[𝓝 x]
      fun t ↦ C₁ * ((Real.besselJ (n - 1) t - Real.besselJ (n + 1) t) / 2) +
        C₂ * ((Real.besselY (n - 1) t - Real.besselY (n + 1) t) / 2) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [deriv_fun_add ((hJ t ht).const_mul C₁) ((hY t ht).const_mul C₂),
      deriv_const_mul C₁ (hJ t ht), deriv_const_mul C₂ (hY t ht),
      Real.deriv_besselJ_eq_sub_div n ht, Real.deriv_besselY_eq_sub_div n ht]
  rw [hev.differentiableAt_iff]
  exact (((((Real.hasDerivAt_besselJ_div (n - 1) hx).differentiableAt.sub
      (Real.hasDerivAt_besselJ_div (n + 1) hx).differentiableAt).div_const 2).const_mul C₁).add
    ((((Real.hasDerivAt_besselY_div (n - 1) hx).differentiableAt.sub
      (Real.hasDerivAt_besselY_div (n + 1) hx).differentiableAt).div_const 2).const_mul C₂))

private lemma bessel_combo_ode (n C₁ C₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    let Z := fun t ↦ C₁ * Real.besselJ n t + C₂ * Real.besselY n t
    x ^ 2 * deriv (deriv Z) x + x * deriv Z x + (x ^ 2 - n ^ 2) * Z x = 0 := by
  intro Z
  have hJ : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (Real.besselJ n) t :=
    fun t ht ↦ (Real.hasDerivAt_besselJ_div n ht).differentiableAt
  have hY : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (Real.besselY n) t :=
    fun t ht ↦ (Real.hasDerivAt_besselY_div n ht).differentiableAt
  have hd1 : deriv Z =ᶠ[𝓝 x]
      fun t ↦ C₁ * deriv (Real.besselJ n) t + C₂ * deriv (Real.besselY n) t := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [deriv_fun_add ((hJ t ht).const_mul C₁) ((hY t ht).const_mul C₂),
      deriv_const_mul C₁ (hJ t ht), deriv_const_mul C₂ (hY t ht)]
  have hdJ1 : DifferentiableAt ℝ (deriv (Real.besselJ n)) x := by
    simpa using (bessel_combo_differentiable n 1 0 hx).2
  have hdY1 : DifferentiableAt ℝ (deriv (Real.besselY n)) x := by
    simpa using (bessel_combo_differentiable n 0 1 hx).2
  rw [hd1.deriv_eq, hd1.eq_of_nhds, deriv_fun_add (hdJ1.const_mul C₁) (hdY1.const_mul C₂),
    deriv_const_mul C₁ hdJ1, deriv_const_mul C₂ hdY1]
  dsimp only [Z]
  linear_combination C₁ * Real.sq_mul_deriv_deriv_besselJ_add n hx +
    C₂ * Real.sq_mul_deriv_deriv_besselY_add n hx

private lemma recipNonzeroBesselSol_differentiable (r ρ beta k g b p C₁ C₂ : ℝ)
    (hbeta : 0 < beta) (hp : 0 < p) :
    (∀ h : ℝ, 0 < h → DifferentiableAt ℝ (recipNonzeroBesselSol r ρ beta k g b p C₁ C₂) h) ∧
    (∀ h : ℝ, 0 < h →
      DifferentiableAt ℝ (deriv (recipNonzeroBesselSol r ρ beta k g b p C₁ C₂)) h) := by
  set γ := ((4 * r * (b - 1) + 3 * g) * beta + 2 * b * k * g * ρ) / (4 * g * beta)
  set D := 4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 + 4 * k * (k - ρ * beta) * b + beta ^ 2
  set n := Real.sqrt D / (2 * beta)
  set Z : ℝ → ℝ := fun t ↦ C₁ * Real.besselJ n t + C₂ * Real.besselY n t
  set ξ : ℝ → ℝ := fun t ↦ Real.sqrt (2 * p * t) / beta
  have hξ_pos : ∀ t : ℝ, 0 < t → 0 < ξ t := fun t ht ↦ by dsimp only [ξ]; positivity
  have hξ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt ξ (ξ t / (2 * t)) t := fun t ht ↦ by
    have h2pt : 2 * p * t ≠ 0 := by positivity
    refine ((((hasDerivAt_id' t).const_mul (2 * p)).sqrt h2pt).div_const beta).congr_deriv ?_
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 2 * p * t)
    have hsr : Real.sqrt (2 * p * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [ξ]
    field_simp [ht.ne', hbeta.ne', hsr]
    linarith
  have hd1 : ∀ t : ℝ, 0 < t →
      HasDerivAt (recipNonzeroBesselSol r ρ beta k g b p C₁ C₂)
        (t ^ γ * ((γ / t) * Z (ξ t) + (ξ t / (2 * t)) * deriv Z (ξ t))) t := fun t ht ↦ by
    have hZ1 := (bessel_combo_differentiable n C₁ C₂ (hξ_pos t ht)).1
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ γ) (1 * γ * t ^ (γ - 1)) t :=
      (hasDerivAt_id' t).rpow_const (Or.inl ht.ne')
    refine (hpow.mul (hZ1.hasDerivAt.comp t (hξ_deriv t ht))).congr_deriv ?_
    dsimp only [Z, Function.comp_apply]
    rw [Real.rpow_sub_one ht.ne']
    field_simp [ht.ne']
  refine ⟨fun t ht ↦ (hd1 t ht).differentiableAt, fun h hh ↦ ?_⟩
  have hd1_ev : deriv (recipNonzeroBesselSol r ρ beta k g b p C₁ C₂) =ᶠ[𝓝 h]
      fun t ↦ t ^ γ * ((γ / t) * Z (ξ t) + (ξ t / (2 * t)) * deriv Z (ξ t)) := by
    filter_upwards [eventually_gt_nhds hh] with t ht using (hd1 t ht).deriv
  rw [hd1_ev.differentiableAt_iff]
  have hZ_diff := bessel_combo_differentiable n C₁ C₂ (hξ_pos h hh)
  have h1_term : DifferentiableAt ℝ (fun t : ℝ ↦ γ / t) h :=
    (differentiableAt_const γ).div differentiableAt_id hh.ne'
  have h2_term : DifferentiableAt ℝ (fun t : ℝ ↦ ξ t / (2 * t)) h :=
    (hξ_deriv h hh).differentiableAt.div (differentiableAt_id.const_mul 2) (by positivity)
  exact ((differentiableAt_id.rpow_const (Or.inl hh.ne') :
      DifferentiableAt ℝ (fun t : ℝ ↦ t ^ γ) h)).mul
    ((h1_term.mul (hZ_diff.1.comp h (hξ_deriv h hh).differentiableAt)).add
      (h2_term.mul (hZ_diff.2.comp h (hξ_deriv h hh).differentiableAt)))

/-- The Bessel function combination `recipNonzeroBesselSol` solves `recipNonzeroOde4` on
`0 < h` whenever `g ≠ 0`, `0 < beta`, `0 < p`, and the order discriminant is nonnegative. -/
theorem recipNonzeroOde4_besselSol (r ρ beta k g b p C₁ C₂ : ℝ)
    (hg : g ≠ 0) (hbeta : 0 < beta) (hp : 0 < p)
    (hdisc : 0 ≤ 4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 + 4 * k * (k - ρ * beta) * b + beta ^ 2)
    {h : ℝ} (hh : 0 < h) :
    recipNonzeroOde4 r ρ beta k g b p (recipNonzeroBesselSol r ρ beta k g b p C₁ C₂) h = 0 := by
  set γ := ((4 * r * (b - 1) + 3 * g) * beta + 2 * b * k * g * ρ) / (4 * g * beta)
  set D := 4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 + 4 * k * (k - ρ * beta) * b + beta ^ 2
  set n := Real.sqrt D / (2 * beta)
  set Z : ℝ → ℝ := fun t ↦ C₁ * Real.besselJ n t + C₂ * Real.besselY n t
  set ξ : ℝ → ℝ := fun t ↦ Real.sqrt (2 * p * t) / beta
  have hξ_pos : ∀ t : ℝ, 0 < t → 0 < ξ t := fun t ht ↦ by dsimp only [ξ]; positivity
  have hξ_sq : ∀ t : ℝ, 0 < t → ξ t ^ 2 = 2 * p * t / beta ^ 2 := fun t ht ↦ by
    dsimp only [ξ]; rw [div_pow, Real.sq_sqrt (by positivity)]
  have hξ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt ξ (ξ t / (2 * t)) t := fun t ht ↦ by
    have h2pt : 2 * p * t ≠ 0 := by positivity
    refine ((((hasDerivAt_id' t).const_mul (2 * p)).sqrt h2pt).div_const beta).congr_deriv ?_
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 2 * p * t)
    have hsr : Real.sqrt (2 * p * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [ξ]
    field_simp [ht.ne', hbeta.ne', hsr]
    linarith
  have hd1_formula : ∀ t : ℝ, 0 < t →
      deriv (recipNonzeroBesselSol r ρ beta k g b p C₁ C₂) t =
        t ^ γ * ((γ / t) * Z (ξ t) + (ξ t / (2 * t)) * deriv Z (ξ t)) := fun t ht ↦ by
    have hZ1 := (bessel_combo_differentiable n C₁ C₂ (hξ_pos t ht)).1
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ γ) (1 * γ * t ^ (γ - 1)) t :=
      (hasDerivAt_id' t).rpow_const (Or.inl ht.ne')
    have hprod : HasDerivAt (fun s ↦ s ^ γ * Z (ξ s))
        (1 * γ * t ^ (γ - 1) * Z (ξ t) + t ^ γ * (deriv Z (ξ t) * (ξ t / (2 * t)))) t :=
      hpow.mul (hZ1.hasDerivAt.comp t (hξ_deriv t ht))
    have heq : recipNonzeroBesselSol r ρ beta k g b p C₁ C₂ = fun s ↦ s ^ γ * Z (ξ s) :=
      funext fun s ↦ rfl
    rw [heq, hprod.deriv, Real.rpow_sub_one ht.ne']
    field_simp [ht.ne']
  have hd1_ev : deriv (recipNonzeroBesselSol r ρ beta k g b p C₁ C₂) =ᶠ[𝓝 h]
      fun t ↦ t ^ γ * ((γ / t) * Z (ξ t) + (ξ t / (2 * t)) * deriv Z (ξ t)) := by
    filter_upwards [eventually_gt_nhds hh] with t ht using hd1_formula t ht
  have hZ_diff := bessel_combo_differentiable n C₁ C₂ (hξ_pos h hh)
  have h1_term : HasDerivAt (fun t : ℝ ↦ γ / t) (-γ / h ^ 2) h := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hh.ne').const_mul γ
  have h2_term : HasDerivAt (fun t : ℝ ↦ ξ t / (2 * t)) (-ξ h / (4 * h ^ 2)) h := by
    have hden : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 h := by
      simpa using (hasDerivAt_id' h).const_mul 2
    refine ((hξ_deriv h hh).div hden (by positivity)).congr_deriv ?_
    field_simp [hh.ne']; ring
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ γ) (1 * γ * h ^ (γ - 1)) h :=
    (hasDerivAt_id' h).rpow_const (Or.inl hh.ne')
  have hd2 : HasDerivAt (deriv (recipNonzeroBesselSol r ρ beta k g b p C₁ C₂))
      (1 * γ * h ^ (γ - 1) * ((γ / h) * Z (ξ h) + (ξ h / (2 * h)) * deriv Z (ξ h)) +
        h ^ γ * ((-γ / h ^ 2 * Z (ξ h) + (γ / h) * (deriv Z (ξ h) * (ξ h / (2 * h)))) +
          ((-ξ h / (4 * h ^ 2)) * deriv Z (ξ h) +
            (ξ h / (2 * h)) * (deriv (deriv Z) (ξ h) * (ξ h / (2 * h)))))) h :=
    (hpow.mul
      ((h1_term.mul (hZ_diff.1.hasDerivAt.comp h (hξ_deriv h hh))).add
        (h2_term.mul (hZ_diff.2.hasDerivAt.comp h (hξ_deriv h hh))))).congr_of_eventuallyEq
      hd1_ev
  rw [recipNonzeroOde4_def, hd2.deriv, hd1_formula h hh]
  change 4 * g ^ 2 * beta ^ 2 * h ^ 2 * _ -
    2 * beta * g * (g * beta + 2 * b * ρ * k * g + 4 * beta * r * (b - 1)) * h * _ + _ *
      (h ^ γ * Z (ξ h)) = 0
  have hodeZ : ξ h ^ 2 * deriv (deriv Z) (ξ h) + ξ h * deriv Z (ξ h) +
      (ξ h ^ 2 - n ^ 2) * Z (ξ h) = 0 := bessel_combo_ode n C₁ C₂ (hξ_pos h hh)
  have hddZ : ξ h ^ 2 * deriv (deriv Z) (ξ h) =
      -(ξ h * deriv Z (ξ h) + (ξ h ^ 2 - n ^ 2) * Z (ξ h)) := by
    linear_combination hodeZ
  have hdZ2 : (ξ h / (2 * h)) * (deriv (deriv Z) (ξ h) * (ξ h / (2 * h))) =
      -(ξ h * deriv Z (ξ h) + (ξ h ^ 2 - n ^ 2) * Z (ξ h)) / (4 * h ^ 2) := by
    calc (ξ h / (2 * h)) * (deriv (deriv Z) (ξ h) * (ξ h / (2 * h)))
        = (ξ h ^ 2 * deriv (deriv Z) (ξ h)) / (4 * h ^ 2) := by ring
      _ = -(ξ h * deriv Z (ξ h) + (ξ h ^ 2 - n ^ 2) * Z (ξ h)) / (4 * h ^ 2) := by rw [hddZ]
  have hhγ : h ^ γ ≠ 0 := (Real.rpow_pos_of_pos hh γ).ne'
  have hn_sq : n ^ 2 = D / (4 * beta ^ 2) := by
    dsimp only [n]; rw [div_pow, Real.sq_sqrt hdisc]; ring
  rw [hdZ2, Real.rpow_sub_one hh.ne', hξ_sq h hh, hn_sq]
  set z0 := Z (ξ h)
  set z1 := deriv Z (ξ h)
  dsimp only [γ, D]
  field_simp [hh.ne', hhγ, hg, hbeta.ne', hp.ne']
  ring

/-- `recipNonzeroAnsatz4` instantiated with `recipNonzeroBesselSol` solves `bsmReciprocalPde` on
`0 < x`, `m < y` when `g ≠ 0`, `0 < beta`, `0 < p`, and the order discriminant is nonnegative. -/
theorem bsmReciprocalPde_recipNonzeroBesselSol (r ρ m beta k g b p C₁ C₂ : ℝ)
    (hg : g ≠ 0) (hbeta : 0 < beta) (hp : 0 < p)
    (hdisc : 0 ≤ 4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 + 4 * k * (k - ρ * beta) * b + beta ^ 2)
    {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1) :
    bsmReciprocalPde r ρ m beta k g
      (jet3Ext (recipNonzeroAnsatz4 r ρ m beta k g b p
        (recipNonzeroBesselSol r ρ beta k g b p C₁ C₂)) z) = 0 := by
  have hd := recipNonzeroBesselSol_differentiable r ρ beta k g b p C₁ C₂ hbeta hp
  have hh_pos : 0 < (z 1 - m) ^ 2 * Real.exp (-g * z 2) :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hy)) (Real.exp_pos _)
  exact bsmReciprocalPde_recipNonzeroAnsatz4_eq_zero r ρ m beta k g b p hg hbeta.ne' hd.1 hx hy
    (hd.2 _ hh_pos) (recipNonzeroOde4_besselSol r ρ beta k g b p C₁ C₂ hg hbeta hp hdisc hh_pos)

end Papers.arxiv_2212_12476
