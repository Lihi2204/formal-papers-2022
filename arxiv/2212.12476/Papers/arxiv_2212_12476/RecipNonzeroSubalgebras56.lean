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
# Reciprocal-Volatility Subalgebras 2.2.5 and 2.2.6 (`g ≠ 0`)

Formalization of Subalgebras 2.2.5 and 2.2.6 in Subsection 2.2 of L.N. Bakirova, M.A. Shurygina,
and V.V. Shurygin, jr., *Symmetries of the Black-Scholes-Merton equation for European options*
(`arXiv:2212.12476v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), for `f(y) = k / (y - m)` with `g ≠ 0`:

- Subalgebra 2.2.5 (`{X₂ + a X₁, X₄}`): invariant ansatz `recipNonzeroAnsatz5`, subalgebra
  invariance `recipNonzeroAnsatz5_invariant`, reduced Euler ODE `recipNonzeroOde5`, and
  PDE-to-ODE reductions `bsmReciprocalPde_recipNonzeroAnsatz5` and
  `bsmReciprocalPde_recipNonzeroAnsatz5_eq_zero`;
- Subalgebra 2.2.6 (`{X₂ + a X₁, X₅}`): invariant ansatz `recipNonzeroAnsatz6`, subalgebra
  invariance `recipNonzeroAnsatz6_invariant`, reduced Euler ODE `recipNonzeroOde6`, and
  PDE-to-ODE reductions `bsmReciprocalPde_recipNonzeroAnsatz6` and
  `bsmReciprocalPde_recipNonzeroAnsatz6_eq_zero`.

## Main declarations

- `recipNonzeroAnsatz5`, `recipNonzeroAnsatz5_def`, `recipNonzeroOde5`, `recipNonzeroOde5_def`,
  `recipNonzeroAnsatz5_invariant`, `bsmReciprocalPde_recipNonzeroAnsatz5`,
  `bsmReciprocalPde_recipNonzeroAnsatz5_eq_zero`.
- `recipNonzeroAnsatz6`, `recipNonzeroAnsatz6_def`, `recipNonzeroOde6`, `recipNonzeroOde6_def`,
  `recipNonzeroAnsatz6_invariant`, `bsmReciprocalPde_recipNonzeroAnsatz6`,
  `bsmReciprocalPde_recipNonzeroAnsatz6_eq_zero`.

## Source correspondence

`main.tex` (`arXiv:2212.12476v1`, Subsections 2.2.5–2.2.6):
- Subalgebra 5 (`{X₂ + a X₁, X₄}`): `main.tex:483-498`;
- Subalgebra 6 (`{X₂ + a X₁, X₅}`): `main.tex:501-520`.

## Formalization Notes

- In Subalgebra 5 (`main.tex:495`), the constant term inside the `h w'` bracket is
  `2 (g - 4 r) β²` rather than `2 g β²`.
- In Subalgebra 6 (`main.tex:519`), the `w` coefficient is `2 g² β² (g - r)(g - 2 r)` rather than
  `(g - r)(g - 2 r)`.
-/

public section

namespace Papers.arxiv_2212_12476

open Manifold

private lemma isOpen_posXgtY_quad (m : ℝ) : IsOpen {z : Fin 3 → ℝ | 0 < z 0 ∧ m < z 1} :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 1))

/-! ### 2.2.5 Subalgebra `{X₂ + a X₁, X₄}` -/

/-- Invariant ansatz `u(x, y, t) = (y - m)^{-2 r / g} w(e^{g t} x^{-a g} (y - m)^{2 (1 - a r)})`
for `{X₂ + a X₁, X₄}`. -/
@[expose] noncomputable def recipNonzeroAnsatz5 (r g a m : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) : ℝ :=
  (z 1 - m) ^ (-2 * r / g) *
    w (Real.exp (g * z 2) * z 0 ^ (-a * g) * (z 1 - m) ^ (2 * (1 - a * r)))

lemma recipNonzeroAnsatz5_def (r g a m : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) :
    recipNonzeroAnsatz5 r g a m w z =
      (z 1 - m) ^ (-2 * r / g) *
        w (Real.exp (g * z 2) * z 0 ^ (-a * g) * (z 1 - m) ^ (2 * (1 - a * r))) := rfl

/-- Reduced second-order Euler ODE (with repaired `2 (g - 4 r) β²` in place of `2 g β²`) for
`{X₂ + a X₁, X₄}`. -/
@[expose] noncomputable def recipNonzeroOde5 (r ρ beta k g a : ℝ) (w : ℝ → ℝ) (h : ℝ) : ℝ :=
  g ^ 2 * ((4 * beta ^ 2 * r ^ 2 + 4 * k * g * r * ρ * beta + k ^ 2 * g ^ 2) * a ^ 2 -
      4 * beta * (g * k * ρ + 2 * beta * r) * a + 4 * beta ^ 2) * h ^ 2 * deriv (deriv w) h +
    g * (g * (4 * beta ^ 2 * r ^ 2 + 4 * k * g * r * ρ * beta + k ^ 2 * g ^ 2) * a ^ 2 +
      (k ^ 2 * g ^ 2 + 8 * beta ^ 2 * r ^ 2 + 4 * k * g * r * ρ * beta -
        6 * g * r * beta ^ 2 - 4 * k * g ^ 2 * ρ * beta) * a +
      2 * (g - 4 * r) * beta ^ 2) * h * deriv w h +
    2 * r * beta ^ 2 * (2 * r + g) * w h

lemma recipNonzeroOde5_def (r ρ beta k g a : ℝ) (w : ℝ → ℝ) (h : ℝ) :
    recipNonzeroOde5 r ρ beta k g a w h =
      g ^ 2 * ((4 * beta ^ 2 * r ^ 2 + 4 * k * g * r * ρ * beta + k ^ 2 * g ^ 2) * a ^ 2 -
          4 * beta * (g * k * ρ + 2 * beta * r) * a + 4 * beta ^ 2) * h ^ 2 *
        deriv (deriv w) h +
        g * (g * (4 * beta ^ 2 * r ^ 2 + 4 * k * g * r * ρ * beta + k ^ 2 * g ^ 2) * a ^ 2 +
          (k ^ 2 * g ^ 2 + 8 * beta ^ 2 * r ^ 2 + 4 * k * g * r * ρ * beta -
            6 * g * r * beta ^ 2 - 4 * k * g ^ 2 * ρ * beta) * a +
          2 * (g - 4 * r) * beta ^ 2) * h * deriv w h +
        2 * r * beta ^ 2 * (2 * r + g) * w h := rfl

private lemma recipNonzeroAnsatz5_derivs1 (r g a m : ℝ) {w : ℝ → ℝ} {s : Fin 3 → ℝ}
    (hs0 : 0 < s 0) (hs1 : m < s 1)
    (hw : DifferentiableAt ℝ w
      (Real.exp (g * s 2) * s 0 ^ (-a * g) * (s 1 - m) ^ (2 * (1 - a * r)))) :
    let γ := -2 * r / g
    let p := -a * g
    let q := 2 * (1 - a * r)
    let h := Real.exp (g * s 2) * s 0 ^ p * (s 1 - m) ^ q
    HasSpatialDerivAt 0 (recipNonzeroAnsatz5 r g a m w)
        ((s 1 - m) ^ γ * deriv w h *
          (Real.exp (g * s 2) * p * s 0 ^ (p - 1) * (s 1 - m) ^ q)) s ∧
      HasSpatialDerivAt 1 (recipNonzeroAnsatz5 r g a m w)
        (γ * (s 1 - m) ^ (γ - 1) * w h +
          (s 1 - m) ^ γ * deriv w h *
            (Real.exp (g * s 2) * s 0 ^ p * q * (s 1 - m) ^ (q - 1))) s ∧
      HasSpatialDerivAt 2 (recipNonzeroAnsatz5 r g a m w)
        ((s 1 - m) ^ γ * deriv w h *
          (g * Real.exp (g * s 2) * s 0 ^ p * (s 1 - m) ^ q)) s := by
  intro γ p q h
  have dh0 : HasSpatialDerivAt 0 (fun u : Fin 3 → ℝ ↦ Real.exp (g * u 2) * u 0 ^ p * (u 1 - m) ^ q)
      (Real.exp (g * s 2) * p * s 0 ^ (p - 1) * (s 1 - m) ^ q) s := by
    refine (((hasSpatialDerivAt_const_of_indep (i := 0) (u := fun u ↦ Real.exp (g * u 2))
        (fun τ ↦ by simp)).mul
      ((hasSpatialDerivAt_coord_self 0 s).rpow_const p hs0)).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun u ↦ (u 1 - m) ^ q)
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have dh1 : HasSpatialDerivAt 1 (fun u : Fin 3 → ℝ ↦ Real.exp (g * u 2) * u 0 ^ p * (u 1 - m) ^ q)
      (Real.exp (g * s 2) * s 0 ^ p * q * (s 1 - m) ^ (q - 1)) s := by
    refine ((hasSpatialDerivAt_const_of_indep (i := 1)
        (u := fun u ↦ Real.exp (g * u 2) * u 0 ^ p) (fun τ ↦ by simp)).mul
      (((hasSpatialDerivAt_coord_self 1 s).sub (hasSpatialDerivAt_const 1 m s)).rpow_const
        q (sub_pos.mpr hs1))).congr_deriv ?_
    ring
  have dh2 : HasSpatialDerivAt 2 (fun u : Fin 3 → ℝ ↦ Real.exp (g * u 2) * u 0 ^ p * (u 1 - m) ^ q)
      (g * Real.exp (g * s 2) * s 0 ^ p * (s 1 - m) ^ q) s := by
    refine ((((hasSpatialDerivAt_const 2 g s).mul (hasSpatialDerivAt_coord_self 2 s)).exp.mul
      (hasSpatialDerivAt_const_of_indep (i := 2) (u := fun u ↦ u 0 ^ p)
        (fun τ ↦ by simp))).mul
      (hasSpatialDerivAt_const_of_indep (i := 2) (u := fun u ↦ (u 1 - m) ^ q)
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  refine ⟨?_, ?_, ?_⟩
  · refine ((hasSpatialDerivAt_const_of_indep (i := 0) (u := fun u ↦ (u 1 - m) ^ γ)
        (fun τ ↦ by simp)).mul
      (dh0.deriv_comp hw)).congr_deriv ?_
    ring
  · refine ((((hasSpatialDerivAt_coord_self 1 s).sub (hasSpatialDerivAt_const 1 m s)).rpow_const
      γ (sub_pos.mpr hs1)).mul (dh1.deriv_comp hw)).congr_deriv ?_
    ring
  · refine ((hasSpatialDerivAt_const_of_indep (i := 2) (u := fun u ↦ (u 1 - m) ^ γ)
        (fun τ ↦ by simp)).mul
      (dh2.deriv_comp hw)).congr_deriv ?_
    ring

/-- Subalgebra `{X₂ + a X₁, X₄}` invariance of `recipNonzeroAnsatz5`. -/
theorem recipNonzeroAnsatz5_invariant (r g a m : ℝ) {w : ℝ → ℝ} {z : Fin 3 → ℝ}
    (hg : g ≠ 0) (hx : 0 < z 0) (hy : m < z 1)
    (hw : DifferentiableAt ℝ w
      (Real.exp (g * z 2) * z 0 ^ (-a * g) * (z 1 - m) ^ (2 * (1 - a * r)))) :
    (bsmX2 + a • bsmX1).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipNonzeroAnsatz5 r g a m w q.1) z
        (recipNonzeroAnsatz5 r g a m w z) = 0 ∧
      (bsmRecipNonzeroX4 r m g).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipNonzeroAnsatz5 r g a m w q.1) z
        (recipNonzeroAnsatz5 r g a m w z) = 0 := by
  obtain ⟨h0, h1, h2⟩ := recipNonzeroAnsatz5_derivs1 r g a m hx hy hw
  have hym : z 1 - m ≠ 0 := (sub_pos.mpr hy).ne'
  have hdiff : DifferentiableAt ℝ (recipNonzeroAnsatz5 r g a m w) z := by
    have hyγ := (Real.differentiableAt_rpow_const_of_ne (-2 * r / g) hym).comp z
      ((diffAt_coord 1 z).sub (differentiableAt_const m))
    have hexp := ((differentiableAt_const g).mul (diffAt_coord 2 z)).exp
    have hxp := (Real.differentiableAt_rpow_const_of_ne (-a * g) hx.ne').comp z (diffAt_coord 0 z)
    have hyq := (Real.differentiableAt_rpow_const_of_ne (2 * (1 - a * r)) hym).comp z
      ((diffAt_coord 1 z).sub (differentiableAt_const m))
    exact hyγ.mul (hw.comp z ((hexp.mul hxp).mul hyq))
  constructor
  · rw [actionBase_sub_graph hdiff]
    simp only [ScalarPdeVectorField.add_eta, bsmX2_eta, ScalarPdeVectorField.smul_eta,
      bsmX1_eta, add_zero, ScalarPdeVectorField.add_xi, bsmX2_xi,
      ScalarPdeVectorField.smul_xi, bsmX1_xi, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, add_zero, zero_add, mul_zero, h0.spatialPartial_eq,
      h2.spatialPartial_eq, recipNonzeroAnsatz5_def]
    rw [Real.rpow_sub_one hx.ne' (-a * g)]
    field_simp [hx.ne']
    ring
  · rw [actionBase_sub_graph hdiff]
    simp only [bsmRecipNonzeroX4_eta, bsmRecipNonzeroX4_xi, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      h0.spatialPartial_eq, h1.spatialPartial_eq, h2.spatialPartial_eq, recipNonzeroAnsatz5_def]
    have hexp : Real.exp (-g * z 2) = (Real.exp (g * z 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [Real.rpow_sub_one hx.ne' (-a * g), Real.rpow_sub_one hym (-2 * r / g),
      Real.rpow_sub_one hym (2 * (1 - a * r)), hexp]
    field_simp [hx.ne', hym, hg, Real.exp_ne_zero (g * z 2)]
    ring

/-- Exact PDE-to-ODE reduction identity for `{X₂ + a X₁, X₄}`. -/
theorem bsmReciprocalPde_recipNonzeroAnsatz5 (r ρ m beta k g a : ℝ) (hg : g ≠ 0) {w : ℝ → ℝ}
    (hw1 : ∀ y, 0 < y → DifferentiableAt ℝ w y) {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1)
    (hw2 : DifferentiableAt ℝ (deriv w)
      (Real.exp (g * z 2) * z 0 ^ (-a * g) * (z 1 - m) ^ (2 * (1 - a * r)))) :
    let h := Real.exp (g * z 2) * z 0 ^ (-a * g) * (z 1 - m) ^ (2 * (1 - a * r))
    bsmReciprocalPde r ρ m beta k g (jet3Ext (recipNonzeroAnsatz5 r g a m w) z) =
      ((z 1 - m) ^ (-2 * r / g) / (2 * g ^ 2 * (z 1 - m) ^ 2)) *
        recipNonzeroOde5 r ρ beta k g a w h := by
  intro h
  set γ := -2 * r / g
  set p := -a * g
  set q := 2 * (1 - a * r)
  let U : Set (Fin 3 → ℝ) := {s | 0 < s 0 ∧ m < s 1}
  have hzU : z ∈ U := ⟨hx, hy⟩
  have hpos : ∀ s : Fin 3 → ℝ, 0 < s 0 → m < s 1 →
      0 < Real.exp (g * s 2) * s 0 ^ p * (s 1 - m) ^ q := fun s hs0 hs1 ↦
    mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hs0 p))
      (Real.rpow_pos_of_pos (sub_pos.mpr hs1) q)
  have dh0 : ∀ s : Fin 3 → ℝ, 0 < s 0 →
      HasSpatialDerivAt 0 (fun u : Fin 3 → ℝ ↦ Real.exp (g * u 2) * u 0 ^ p * (u 1 - m) ^ q)
        (Real.exp (g * s 2) * p * s 0 ^ (p - 1) * (s 1 - m) ^ q) s := fun s hs0 ↦ by
    refine (((hasSpatialDerivAt_const_of_indep (i := 0) (u := fun u ↦ Real.exp (g * u 2))
        (fun τ ↦ by simp)).mul
      ((hasSpatialDerivAt_coord_self 0 s).rpow_const p hs0)).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun u ↦ (u 1 - m) ^ q)
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have dh1 : ∀ s : Fin 3 → ℝ, m < s 1 →
      HasSpatialDerivAt 1 (fun u : Fin 3 → ℝ ↦ Real.exp (g * u 2) * u 0 ^ p * (u 1 - m) ^ q)
        (Real.exp (g * s 2) * s 0 ^ p * q * (s 1 - m) ^ (q - 1)) s := fun s hs1 ↦ by
    refine ((hasSpatialDerivAt_const_of_indep (i := 1)
        (u := fun u ↦ Real.exp (g * u 2) * u 0 ^ p) (fun τ ↦ by simp)).mul
      (((hasSpatialDerivAt_coord_self 1 s).sub (hasSpatialDerivAt_const 1 m s)).rpow_const
        q (sub_pos.mpr hs1))).congr_deriv ?_
    ring
  have du0 : ∀ s ∈ U, HasSpatialDerivAt 0 (recipNonzeroAnsatz5 r g a m w)
      ((s 1 - m) ^ γ * deriv w (Real.exp (g * s 2) * s 0 ^ p * (s 1 - m) ^ q) *
        (Real.exp (g * s 2) * p * s 0 ^ (p - 1) * (s 1 - m) ^ q)) s := fun s ⟨hs0, hs1⟩ ↦
    (recipNonzeroAnsatz5_derivs1 r g a m hs0 hs1 (hw1 _ (hpos s hs0 hs1))).1
  have du1 : ∀ s ∈ U, HasSpatialDerivAt 1 (recipNonzeroAnsatz5 r g a m w)
      (γ * (s 1 - m) ^ (γ - 1) * w (Real.exp (g * s 2) * s 0 ^ p * (s 1 - m) ^ q) +
        (s 1 - m) ^ γ * deriv w (Real.exp (g * s 2) * s 0 ^ p * (s 1 - m) ^ q) *
          (Real.exp (g * s 2) * s 0 ^ p * q * (s 1 - m) ^ (q - 1))) s := fun s ⟨hs0, hs1⟩ ↦
    (recipNonzeroAnsatz5_derivs1 r g a m hs0 hs1 (hw1 _ (hpos s hs0 hs1))).2.1
  have du2 : HasSpatialDerivAt 2 (recipNonzeroAnsatz5 r g a m w)
      ((z 1 - m) ^ γ * deriv w h * (g * Real.exp (g * z 2) * z 0 ^ p * (z 1 - m) ^ q)) z :=
    (recipNonzeroAnsatz5_derivs1 r g a m hx hy (hw1 _ (hpos z hx hy))).2.2
  have ddh0_0 : HasSpatialDerivAt 0
      (fun s : Fin 3 → ℝ ↦ Real.exp (g * s 2) * p * s 0 ^ (p - 1) * (s 1 - m) ^ q)
      (Real.exp (g * z 2) * p * (p - 1) * z 0 ^ (p - 1 - 1) * (z 1 - m) ^ q) z := by
    refine (((hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun s ↦ Real.exp (g * s 2) * p) (fun τ ↦ by simp)).mul
      ((hasSpatialDerivAt_coord_self 0 z).rpow_const (p - 1) hx)).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ (s 1 - m) ^ q)
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have du00 : HasSpatialDerivAt 0
      (fun s : Fin 3 → ℝ ↦ (s 1 - m) ^ γ *
        deriv w (Real.exp (g * s 2) * s 0 ^ p * (s 1 - m) ^ q) *
        (Real.exp (g * s 2) * p * s 0 ^ (p - 1) * (s 1 - m) ^ q))
      ((z 1 - m) ^ γ *
        (deriv (deriv w) h * (Real.exp (g * z 2) * p * z 0 ^ (p - 1) * (z 1 - m) ^ q) ^ 2 +
          deriv w h *
            (Real.exp (g * z 2) * p * (p - 1) * z 0 ^ (p - 1 - 1) * (z 1 - m) ^ q))) z := by
    refine (((hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ (s 1 - m) ^ γ)
        (fun τ ↦ by simp)).mul
      ((dh0 z hx).deriv_comp hw2)).mul ddh0_0).congr_deriv ?_
    ring
  have ddh1_0 : HasSpatialDerivAt 0
      (fun s : Fin 3 → ℝ ↦ Real.exp (g * s 2) * s 0 ^ p * q * (s 1 - m) ^ (q - 1))
      (Real.exp (g * z 2) * p * z 0 ^ (p - 1) * q * (z 1 - m) ^ (q - 1)) z := by
    refine ((((hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ Real.exp (g * s 2))
        (fun τ ↦ by simp)).mul
      ((hasSpatialDerivAt_coord_self 0 z).rpow_const p hx)).mul
      (hasSpatialDerivAt_const 0 q z)).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ (s 1 - m) ^ (q - 1))
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have du10 : HasSpatialDerivAt 0
      (fun s : Fin 3 → ℝ ↦ γ * (s 1 - m) ^ (γ - 1) *
          w (Real.exp (g * s 2) * s 0 ^ p * (s 1 - m) ^ q) +
        (s 1 - m) ^ γ * deriv w (Real.exp (g * s 2) * s 0 ^ p * (s 1 - m) ^ q) *
          (Real.exp (g * s 2) * s 0 ^ p * q * (s 1 - m) ^ (q - 1)))
      (γ * (z 1 - m) ^ (γ - 1) * deriv w h *
          (Real.exp (g * z 2) * p * z 0 ^ (p - 1) * (z 1 - m) ^ q) +
        (z 1 - m) ^ γ *
          (deriv (deriv w) h * (Real.exp (g * z 2) * p * z 0 ^ (p - 1) * (z 1 - m) ^ q) *
              (Real.exp (g * z 2) * z 0 ^ p * q * (z 1 - m) ^ (q - 1)) +
            deriv w h * (Real.exp (g * z 2) * p * z 0 ^ (p - 1) * q * (z 1 - m) ^ (q - 1)))) z := by
    have ha := (hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun s ↦ γ * (s 1 - m) ^ (γ - 1)) (fun τ ↦ by simp)).mul
      ((dh0 z hx).deriv_comp (hw1 _ (hpos z hx hy)))
    have hb := ((hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ (s 1 - m) ^ γ)
        (fun τ ↦ by simp)).mul
      ((dh0 z hx).deriv_comp hw2)).mul ddh1_0
    refine (ha.add hb).congr_deriv ?_
    ring
  have ddh1_1 : HasSpatialDerivAt 1
      (fun s : Fin 3 → ℝ ↦ Real.exp (g * s 2) * s 0 ^ p * q * (s 1 - m) ^ (q - 1))
      (Real.exp (g * z 2) * z 0 ^ p * q * (q - 1) * (z 1 - m) ^ (q - 1 - 1)) z := by
    refine ((hasSpatialDerivAt_const_of_indep (i := 1)
        (u := fun s ↦ Real.exp (g * s 2) * s 0 ^ p * q) (fun τ ↦ by simp)).mul
      (((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).rpow_const
        (q - 1) (sub_pos.mpr hy))).congr_deriv ?_
    ring
  have du11 : HasSpatialDerivAt 1
      (fun s : Fin 3 → ℝ ↦ γ * (s 1 - m) ^ (γ - 1) *
          w (Real.exp (g * s 2) * s 0 ^ p * (s 1 - m) ^ q) +
        (s 1 - m) ^ γ * deriv w (Real.exp (g * s 2) * s 0 ^ p * (s 1 - m) ^ q) *
          (Real.exp (g * s 2) * s 0 ^ p * q * (s 1 - m) ^ (q - 1)))
      (γ * (γ - 1) * (z 1 - m) ^ (γ - 1 - 1) * w h +
        2 * γ * (z 1 - m) ^ (γ - 1) * deriv w h *
          (Real.exp (g * z 2) * z 0 ^ p * q * (z 1 - m) ^ (q - 1)) +
        (z 1 - m) ^ γ *
          (deriv (deriv w) h * (Real.exp (g * z 2) * z 0 ^ p * q * (z 1 - m) ^ (q - 1)) ^ 2 +
            deriv w h * (Real.exp (g * z 2) * z 0 ^ p * q * (q - 1) *
              (z 1 - m) ^ (q - 1 - 1)))) z := by
    have hym := sub_pos.mpr hy
    have ha := ((hasSpatialDerivAt_const 1 γ z).mul
      (((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).rpow_const
        (γ - 1) hym)).mul ((dh1 z hy).deriv_comp (hw1 _ (hpos z hx hy)))
    have hb := ((((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).rpow_const
        γ hym).mul ((dh1 z hy).deriv_comp hw2)).mul ddh1_1
    refine (ha.add hb).congr_deriv ?_
    ring
  have hx0 : z 0 ≠ 0 := hx.ne'
  have hym : z 1 - m ≠ 0 := (sub_pos.mpr hy).ne'
  have hyγ : (z 1 - m) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hy) γ).ne'
  have hxp : z 0 ^ p ≠ 0 := (Real.rpow_pos_of_pos hx p).ne'
  have hyq : (z 1 - m) ^ q ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hy) q).ne'
  have hp1 : z 0 ^ (p - 1) = z 0 ^ p / z 0 := Real.rpow_sub_one hx0 p
  have hp2 : z 0 ^ (p - 1 - 1) = z 0 ^ p / z 0 ^ 2 := by
    rw [Real.rpow_sub_one hx0 (p - 1), hp1]; field_simp [hx0]
  have hg1 : (z 1 - m) ^ (γ - 1) = (z 1 - m) ^ γ / (z 1 - m) := Real.rpow_sub_one hym γ
  have hg2 : (z 1 - m) ^ (γ - 1 - 1) = (z 1 - m) ^ γ / (z 1 - m) ^ 2 := by
    rw [Real.rpow_sub_one hym (γ - 1), hg1]; field_simp [hym]
  have hq1 : (z 1 - m) ^ (q - 1) = (z 1 - m) ^ q / (z 1 - m) := Real.rpow_sub_one hym q
  have hq2 : (z 1 - m) ^ (q - 1 - 1) = (z 1 - m) ^ q / (z 1 - m) ^ 2 := by
    rw [Real.rpow_sub_one hym (q - 1), hq1]; field_simp [hym]
  rw [bsmReciprocalPde_def, jet3Ext_def, recipNonzeroAnsatz5_def, recipNonzeroOde5_def]
  dsimp only
  rw [(du0 z hzU).spatialPartial_eq, (du1 z hzU).spatialPartial_eq, du2.spatialPartial_eq,
    spatialPartial_eq_of_forall_mem (isOpen_posXgtY_quad m) hzU du0 du00,
    spatialPartial_eq_of_forall_mem (isOpen_posXgtY_quad m) hzU du1 du10,
    spatialPartial_eq_of_forall_mem (isOpen_posXgtY_quad m) hzU du1 du11,
    hp1, hp2, hg1, hg2, hq1, hq2]
  dsimp only [h, γ, p, q]
  field_simp [hx0, hym, hyγ, hxp, hyq, hg]
  ring

/-- Any twice-differentiable solution `w` of `recipNonzeroOde5` yields a solution
`recipNonzeroAnsatz5` of `bsmReciprocalPde` on `0 < x`, `m < y` when `g ≠ 0`. -/
theorem bsmReciprocalPde_recipNonzeroAnsatz5_eq_zero (r ρ m beta k g a : ℝ) (hg : g ≠ 0)
    {w : ℝ → ℝ} (hw1 : ∀ y, 0 < y → DifferentiableAt ℝ w y) {z : Fin 3 → ℝ} (hx : 0 < z 0)
    (hy : m < z 1) (hw2 : DifferentiableAt ℝ (deriv w)
      (Real.exp (g * z 2) * z 0 ^ (-a * g) * (z 1 - m) ^ (2 * (1 - a * r))))
    (hode : recipNonzeroOde5 r ρ beta k g a w
      (Real.exp (g * z 2) * z 0 ^ (-a * g) * (z 1 - m) ^ (2 * (1 - a * r))) = 0) :
    bsmReciprocalPde r ρ m beta k g (jet3Ext (recipNonzeroAnsatz5 r g a m w) z) = 0 := by
  rw [bsmReciprocalPde_recipNonzeroAnsatz5 r ρ m beta k g a hg hw1 hx hy hw2, hode, mul_zero]

/-! ### 2.2.6 Subalgebra `{X₂ + a X₁, X₅}` -/

/-- Invariant ansatz
`u(x, y, t) = (y - m)^{-1 + 2 r / g} exp(g y (y - 2 m) / (2 β²)) w((y - m)^γ e^{β g t} x^{-a β g})`
with `γ = 2 (a g k ρ + a r β - β)` for `{X₂ + a X₁, X₅}`. -/
@[expose] noncomputable def recipNonzeroAnsatz6 (r ρ m beta k g a : ℝ) (w : ℝ → ℝ)
    (z : Fin 3 → ℝ) : ℝ :=
  let γ := 2 * (a * g * k * ρ + a * r * beta - beta)
  (z 1 - m) ^ (-1 + 2 * r / g) * Real.exp (g * z 1 * (z 1 - 2 * m) / (2 * beta ^ 2)) *
    w ((z 1 - m) ^ γ * Real.exp (beta * g * z 2) * z 0 ^ (-a * beta * g))

lemma recipNonzeroAnsatz6_def (r ρ m beta k g a : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) :
    recipNonzeroAnsatz6 r ρ m beta k g a w z =
      (z 1 - m) ^ (-1 + 2 * r / g) * Real.exp (g * z 1 * (z 1 - 2 * m) / (2 * beta ^ 2)) *
        w ((z 1 - m) ^ (2 * (a * g * k * ρ + a * r * beta - beta)) *
          Real.exp (beta * g * z 2) * z 0 ^ (-a * beta * g)) := rfl

/-- Reduced second-order Euler ODE (with repaired `2 g² β² (g - r)(g - 2 r)` in place of
`(g - r)(g - 2 r)`) for `{X₂ + a X₁, X₅}`. -/
@[expose] noncomputable def recipNonzeroOde6 (r ρ beta k g a : ℝ) (w : ℝ → ℝ) (h : ℝ) : ℝ :=
  g ^ 4 * beta ^ 2 * (a ^ 2 * (4 * r ^ 2 * beta ^ 2 + 4 * r * g * k * beta * ρ + k ^ 2 * g ^ 2) -
      4 * a * beta * (g * k * ρ + 2 * beta * r) + 4 * beta ^ 2) * h ^ 2 * deriv (deriv w) h +
    g ^ 3 * beta * (4 * g * (a * r - 1) ^ 2 * beta ^ 3 +
      2 * (a * r - 1) * (2 * a * g ^ 2 * k * ρ + 4 * r - 3 * g) * beta ^ 2 +
      a * g * k * (a * k * g ^ 2 + 4 * ρ * (r - g)) * beta + k ^ 2 * g ^ 2 * a) * h * deriv w h +
    2 * g ^ 2 * beta ^ 2 * (g - r) * (g - 2 * r) * w h

lemma recipNonzeroOde6_def (r ρ beta k g a : ℝ) (w : ℝ → ℝ) (h : ℝ) :
    recipNonzeroOde6 r ρ beta k g a w h =
      g ^ 4 * beta ^ 2 *
          (a ^ 2 * (4 * r ^ 2 * beta ^ 2 + 4 * r * g * k * beta * ρ + k ^ 2 * g ^ 2) -
          4 * a * beta * (g * k * ρ + 2 * beta * r) + 4 * beta ^ 2) * h ^ 2 *
        deriv (deriv w) h +
        g ^ 3 * beta * (4 * g * (a * r - 1) ^ 2 * beta ^ 3 +
          2 * (a * r - 1) * (2 * a * g ^ 2 * k * ρ + 4 * r - 3 * g) * beta ^ 2 +
          a * g * k * (a * k * g ^ 2 + 4 * ρ * (r - g)) * beta + k ^ 2 * g ^ 2 * a) * h *
          deriv w h +
        2 * g ^ 2 * beta ^ 2 * (g - r) * (g - 2 * r) * w h := rfl

private lemma recipNonzeroAnsatz6_derivs1 (r ρ m beta k g a : ℝ) {w : ℝ → ℝ} {s : Fin 3 → ℝ}
    (hs0 : 0 < s 0) (hs1 : m < s 1)
    (hw : DifferentiableAt ℝ w
      ((s 1 - m) ^ (2 * (a * g * k * ρ + a * r * beta - beta)) *
        Real.exp (beta * g * s 2) * s 0 ^ (-a * beta * g))) :
    let α₀ := -1 + 2 * r / g
    let γ := 2 * (a * g * k * ρ + a * r * beta - beta)
    let p := -a * beta * g
    let ψ := g * s 1 * (s 1 - 2 * m) / (2 * beta ^ 2)
    let h := (s 1 - m) ^ γ * Real.exp (beta * g * s 2) * s 0 ^ p
    HasSpatialDerivAt 0 (recipNonzeroAnsatz6 r ρ m beta k g a w)
        ((s 1 - m) ^ α₀ * Real.exp ψ * deriv w h *
          ((s 1 - m) ^ γ * Real.exp (beta * g * s 2) * p * s 0 ^ (p - 1))) s ∧
      HasSpatialDerivAt 1 (recipNonzeroAnsatz6 r ρ m beta k g a w)
        ((α₀ * (s 1 - m) ^ (α₀ - 1) + (s 1 - m) ^ α₀ * (g * (s 1 - m) / beta ^ 2)) *
            Real.exp ψ * w h +
          (s 1 - m) ^ α₀ * Real.exp ψ * deriv w h *
            (γ * (s 1 - m) ^ (γ - 1) * Real.exp (beta * g * s 2) * s 0 ^ p)) s ∧
      HasSpatialDerivAt 2 (recipNonzeroAnsatz6 r ρ m beta k g a w)
        ((s 1 - m) ^ α₀ * Real.exp ψ * deriv w h *
          (beta * g * (s 1 - m) ^ γ * Real.exp (beta * g * s 2) * s 0 ^ p)) s := by
  intro α₀ γ p ψ h
  have dψ1 : HasSpatialDerivAt 1 (fun u : Fin 3 → ℝ ↦ g * u 1 * (u 1 - 2 * m) / (2 * beta ^ 2))
      (g * (s 1 - m) / beta ^ 2) s := by
    refine ((((hasSpatialDerivAt_const 1 g s).mul (hasSpatialDerivAt_coord_self 1 s)).mul
      ((hasSpatialDerivAt_coord_self 1 s).sub
        (hasSpatialDerivAt_const 1 (2 * m) s))).div_const (2 * beta ^ 2)).congr_deriv (by ring)
  have dh0 : HasSpatialDerivAt 0
      (fun u : Fin 3 → ℝ ↦ (u 1 - m) ^ γ * Real.exp (beta * g * u 2) * u 0 ^ p)
      ((s 1 - m) ^ γ * Real.exp (beta * g * s 2) * p * s 0 ^ (p - 1)) s := by
    refine ((hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun u ↦ (u 1 - m) ^ γ * Real.exp (beta * g * u 2)) (fun τ ↦ by simp)).mul
      ((hasSpatialDerivAt_coord_self 0 s).rpow_const p hs0)).congr_deriv ?_
    ring
  have dh1 : HasSpatialDerivAt 1
      (fun u : Fin 3 → ℝ ↦ (u 1 - m) ^ γ * Real.exp (beta * g * u 2) * u 0 ^ p)
      (γ * (s 1 - m) ^ (γ - 1) * Real.exp (beta * g * s 2) * s 0 ^ p) s := by
    refine (((((hasSpatialDerivAt_coord_self 1 s).sub (hasSpatialDerivAt_const 1 m s)).rpow_const
      γ (sub_pos.mpr hs1)).mul
      (hasSpatialDerivAt_const_of_indep (i := 1) (u := fun u ↦ Real.exp (beta * g * u 2))
        (fun τ ↦ by simp))).mul
      (hasSpatialDerivAt_const_of_indep (i := 1) (u := fun u ↦ u 0 ^ p)
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have dh2 : HasSpatialDerivAt 2
      (fun u : Fin 3 → ℝ ↦ (u 1 - m) ^ γ * Real.exp (beta * g * u 2) * u 0 ^ p)
      (beta * g * (s 1 - m) ^ γ * Real.exp (beta * g * s 2) * s 0 ^ p) s := by
    refine (((hasSpatialDerivAt_const_of_indep (i := 2) (u := fun u ↦ (u 1 - m) ^ γ)
        (fun τ ↦ by simp)).mul
      (((hasSpatialDerivAt_const 2 (beta * g) s).mul
        (hasSpatialDerivAt_coord_self 2 s)).exp)).mul
      (hasSpatialDerivAt_const_of_indep (i := 2) (u := fun u ↦ u 0 ^ p)
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  refine ⟨?_, ?_, ?_⟩
  · refine ((hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun u ↦ (u 1 - m) ^ α₀ * Real.exp (g * u 1 * (u 1 - 2 * m) / (2 * beta ^ 2)))
        (fun τ ↦ by simp)).mul
      (dh0.deriv_comp hw)).congr_deriv ?_
    ring
  · refine (((((hasSpatialDerivAt_coord_self 1 s).sub (hasSpatialDerivAt_const 1 m s)).rpow_const
      α₀ (sub_pos.mpr hs1)).mul dψ1.exp).mul (dh1.deriv_comp hw)).congr_deriv ?_
    ring
  · refine ((hasSpatialDerivAt_const_of_indep (i := 2)
        (u := fun u ↦ (u 1 - m) ^ α₀ * Real.exp (g * u 1 * (u 1 - 2 * m) / (2 * beta ^ 2)))
        (fun τ ↦ by simp)).mul
      (dh2.deriv_comp hw)).congr_deriv ?_
    ring

/-- Subalgebra `{X₂ + a X₁, X₅}` invariance of `recipNonzeroAnsatz6`. -/
theorem recipNonzeroAnsatz6_invariant (r ρ m beta k g a : ℝ) {w : ℝ → ℝ} {z : Fin 3 → ℝ}
    (hg : g ≠ 0) (hbeta : beta ≠ 0) (hx : 0 < z 0) (hy : m < z 1)
    (hw : DifferentiableAt ℝ w
      ((z 1 - m) ^ (2 * (a * g * k * ρ + a * r * beta - beta)) *
        Real.exp (beta * g * z 2) * z 0 ^ (-a * beta * g))) :
    (bsmX2 + a • bsmX1).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipNonzeroAnsatz6 r ρ m beta k g a w q.1) z
        (recipNonzeroAnsatz6 r ρ m beta k g a w z) = 0 ∧
      (bsmRecipNonzeroX5 r ρ m beta k g).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipNonzeroAnsatz6 r ρ m beta k g a w q.1) z
        (recipNonzeroAnsatz6 r ρ m beta k g a w z) = 0 := by
  obtain ⟨h0, h1, h2⟩ := recipNonzeroAnsatz6_derivs1 r ρ m beta k g a hx hy hw
  have hym : z 1 - m ≠ 0 := (sub_pos.mpr hy).ne'
  set α₀ := -1 + 2 * r / g
  set γ := 2 * (a * g * k * ρ + a * r * beta - beta)
  set p := -a * beta * g
  have hdiff : DifferentiableAt ℝ (recipNonzeroAnsatz6 r ρ m beta k g a w) z := by
    have hyα := (Real.differentiableAt_rpow_const_of_ne α₀ hym).comp z
      ((diffAt_coord 1 z).sub (differentiableAt_const m))
    have hψ : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦
        g * q 1 * (q 1 - 2 * m) / (2 * beta ^ 2)) z := by
      simpa only [div_eq_mul_inv] using
        (((diffAt_coord 1 z).const_mul g).fun_mul
          ((diffAt_coord 1 z).sub_const (2 * m))).mul_const (2 * beta ^ 2)⁻¹
    have hyγ := (Real.differentiableAt_rpow_const_of_ne γ hym).comp z
      ((diffAt_coord 1 z).sub (differentiableAt_const m))
    have hexpt := ((differentiableAt_const (beta * g)).mul (diffAt_coord 2 z)).exp
    have hxp := (Real.differentiableAt_rpow_const_of_ne p hx.ne').comp z (diffAt_coord 0 z)
    exact (hyα.mul hψ.exp).mul (hw.comp z ((hyγ.mul hexpt).mul hxp))
  constructor
  · rw [actionBase_sub_graph hdiff]
    simp only [ScalarPdeVectorField.add_eta, bsmX2_eta, ScalarPdeVectorField.smul_eta,
      bsmX1_eta, add_zero, ScalarPdeVectorField.add_xi, bsmX2_xi,
      ScalarPdeVectorField.smul_xi, bsmX1_xi, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, add_zero, zero_add, mul_zero, h0.spatialPartial_eq,
      h2.spatialPartial_eq, recipNonzeroAnsatz6_def]
    rw [Real.rpow_sub_one hx.ne' p]
    dsimp only [p]
    field_simp [hx.ne']
    ring
  · rw [actionBase_sub_graph hdiff]
    simp only [bsmRecipNonzeroX5_eta, bsmRecipNonzeroX5_xi, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      h0.spatialPartial_eq, h1.spatialPartial_eq, h2.spatialPartial_eq, recipNonzeroAnsatz6_def]
    rw [Real.rpow_sub_one hx.ne' p, Real.rpow_sub_one hym α₀, Real.rpow_sub_one hym γ]
    dsimp only [α₀, γ, p]
    field_simp [hx.ne', hym, hg, hbeta]
    ring

/-- Exact PDE-to-ODE reduction identity for `{X₂ + a X₁, X₅}`. -/
theorem bsmReciprocalPde_recipNonzeroAnsatz6 (r ρ m beta k g a : ℝ)
    (hg : g ≠ 0) (hbeta : beta ≠ 0) {w : ℝ → ℝ} (hw1 : ∀ y, 0 < y → DifferentiableAt ℝ w y)
    {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1)
    (hw2 : DifferentiableAt ℝ (deriv w)
      ((z 1 - m) ^ (2 * (a * g * k * ρ + a * r * beta - beta)) *
        Real.exp (beta * g * z 2) * z 0 ^ (-a * beta * g))) :
    let γ := 2 * (a * g * k * ρ + a * r * beta - beta)
    let h := (z 1 - m) ^ γ * Real.exp (beta * g * z 2) * z 0 ^ (-a * beta * g)
    bsmReciprocalPde r ρ m beta k g (jet3Ext (recipNonzeroAnsatz6 r ρ m beta k g a w) z) =
      ((z 1 - m) ^ (-1 + 2 * r / g) * Real.exp (g * z 1 * (z 1 - 2 * m) / (2 * beta ^ 2)) /
        (2 * g ^ 4 * (z 1 - m) ^ 2)) *
        recipNonzeroOde6 r ρ beta k g a w h := by
  intro γ h
  set α₀ := -1 + 2 * r / g
  set p := -a * beta * g
  let U : Set (Fin 3 → ℝ) := {s | 0 < s 0 ∧ m < s 1}
  have hzU : z ∈ U := ⟨hx, hy⟩
  have hpos : ∀ s : Fin 3 → ℝ, 0 < s 0 → m < s 1 →
      0 < (s 1 - m) ^ γ * Real.exp (beta * g * s 2) * s 0 ^ p := fun s hs0 hs1 ↦
    mul_pos (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs1) γ) (Real.exp_pos _))
      (Real.rpow_pos_of_pos hs0 p)
  have dψ1 : ∀ s : Fin 3 → ℝ,
      HasSpatialDerivAt 1 (fun u : Fin 3 → ℝ ↦ g * u 1 * (u 1 - 2 * m) / (2 * beta ^ 2))
        (g * (s 1 - m) / beta ^ 2) s := fun s ↦ by
    refine ((((hasSpatialDerivAt_const 1 g s).mul (hasSpatialDerivAt_coord_self 1 s)).mul
      ((hasSpatialDerivAt_coord_self 1 s).sub
        (hasSpatialDerivAt_const 1 (2 * m) s))).div_const (2 * beta ^ 2)).congr_deriv (by ring)
  have dh0 : ∀ s : Fin 3 → ℝ, 0 < s 0 →
      HasSpatialDerivAt 0
        (fun u : Fin 3 → ℝ ↦ (u 1 - m) ^ γ * Real.exp (beta * g * u 2) * u 0 ^ p)
        ((s 1 - m) ^ γ * Real.exp (beta * g * s 2) * p * s 0 ^ (p - 1)) s := fun s hs0 ↦ by
    refine ((hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun u ↦ (u 1 - m) ^ γ * Real.exp (beta * g * u 2)) (fun τ ↦ by simp)).mul
      ((hasSpatialDerivAt_coord_self 0 s).rpow_const p hs0)).congr_deriv ?_
    ring
  have dh1 : ∀ s : Fin 3 → ℝ, m < s 1 →
      HasSpatialDerivAt 1
        (fun u : Fin 3 → ℝ ↦ (u 1 - m) ^ γ * Real.exp (beta * g * u 2) * u 0 ^ p)
        (γ * (s 1 - m) ^ (γ - 1) * Real.exp (beta * g * s 2) * s 0 ^ p) s := fun s hs1 ↦ by
    refine (((((hasSpatialDerivAt_coord_self 1 s).sub (hasSpatialDerivAt_const 1 m s)).rpow_const
      γ (sub_pos.mpr hs1)).mul
      (hasSpatialDerivAt_const_of_indep (i := 1) (u := fun u ↦ Real.exp (beta * g * u 2))
        (fun τ ↦ by simp))).mul
      (hasSpatialDerivAt_const_of_indep (i := 1) (u := fun u ↦ u 0 ^ p)
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have du0 : ∀ s ∈ U, HasSpatialDerivAt 0 (recipNonzeroAnsatz6 r ρ m beta k g a w)
      ((s 1 - m) ^ α₀ * Real.exp (g * s 1 * (s 1 - 2 * m) / (2 * beta ^ 2)) *
        deriv w ((s 1 - m) ^ γ * Real.exp (beta * g * s 2) * s 0 ^ p) *
        ((s 1 - m) ^ γ * Real.exp (beta * g * s 2) * p * s 0 ^ (p - 1))) s :=
    fun s ⟨hs0, hs1⟩ ↦ (recipNonzeroAnsatz6_derivs1 r ρ m beta k g a hs0 hs1
      (hw1 _ (hpos s hs0 hs1))).1
  have du1 : ∀ s ∈ U, HasSpatialDerivAt 1 (recipNonzeroAnsatz6 r ρ m beta k g a w)
      ((α₀ * (s 1 - m) ^ (α₀ - 1) + (s 1 - m) ^ α₀ * (g * (s 1 - m) / beta ^ 2)) *
          Real.exp (g * s 1 * (s 1 - 2 * m) / (2 * beta ^ 2)) *
          w ((s 1 - m) ^ γ * Real.exp (beta * g * s 2) * s 0 ^ p) +
        (s 1 - m) ^ α₀ * Real.exp (g * s 1 * (s 1 - 2 * m) / (2 * beta ^ 2)) *
          deriv w ((s 1 - m) ^ γ * Real.exp (beta * g * s 2) * s 0 ^ p) *
          (γ * (s 1 - m) ^ (γ - 1) * Real.exp (beta * g * s 2) * s 0 ^ p)) s :=
    fun s ⟨hs0, hs1⟩ ↦ (recipNonzeroAnsatz6_derivs1 r ρ m beta k g a hs0 hs1
      (hw1 _ (hpos s hs0 hs1))).2.1
  have du2 : HasSpatialDerivAt 2 (recipNonzeroAnsatz6 r ρ m beta k g a w)
      ((z 1 - m) ^ α₀ * Real.exp (g * z 1 * (z 1 - 2 * m) / (2 * beta ^ 2)) * deriv w h *
        (beta * g * (z 1 - m) ^ γ * Real.exp (beta * g * z 2) * z 0 ^ p)) z :=
    (recipNonzeroAnsatz6_derivs1 r ρ m beta k g a hx hy (hw1 _ (hpos z hx hy))).2.2
  have ddh0_0 : HasSpatialDerivAt 0
      (fun s : Fin 3 → ℝ ↦ (s 1 - m) ^ γ * Real.exp (beta * g * s 2) * p * s 0 ^ (p - 1))
      ((z 1 - m) ^ γ * Real.exp (beta * g * z 2) * p * (p - 1) * z 0 ^ (p - 1 - 1)) z := by
    refine ((hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun s ↦ (s 1 - m) ^ γ * Real.exp (beta * g * s 2) * p) (fun τ ↦ by simp)).mul
      ((hasSpatialDerivAt_coord_self 0 z).rpow_const (p - 1) hx)).congr_deriv ?_
    ring
  have du00 : HasSpatialDerivAt 0
      (fun s : Fin 3 → ℝ ↦ (s 1 - m) ^ α₀ *
        Real.exp (g * s 1 * (s 1 - 2 * m) / (2 * beta ^ 2)) *
        deriv w ((s 1 - m) ^ γ * Real.exp (beta * g * s 2) * s 0 ^ p) *
        ((s 1 - m) ^ γ * Real.exp (beta * g * s 2) * p * s 0 ^ (p - 1)))
      ((z 1 - m) ^ α₀ * Real.exp (g * z 1 * (z 1 - 2 * m) / (2 * beta ^ 2)) *
        (deriv (deriv w) h *
            ((z 1 - m) ^ γ * Real.exp (beta * g * z 2) * p * z 0 ^ (p - 1)) ^ 2 +
          deriv w h *
            ((z 1 - m) ^ γ * Real.exp (beta * g * z 2) * p * (p - 1) * z 0 ^ (p - 1 - 1)))) z := by
    refine (((hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun s ↦ (s 1 - m) ^ α₀ * Real.exp (g * s 1 * (s 1 - 2 * m) / (2 * beta ^ 2)))
        (fun τ ↦ by simp)).mul
      ((dh0 z hx).deriv_comp hw2)).mul ddh0_0).congr_deriv ?_
    ring
  have ddh1_0 : HasSpatialDerivAt 0
      (fun s : Fin 3 → ℝ ↦ γ * (s 1 - m) ^ (γ - 1) * Real.exp (beta * g * s 2) * s 0 ^ p)
      (γ * (z 1 - m) ^ (γ - 1) * Real.exp (beta * g * z 2) * p * z 0 ^ (p - 1)) z := by
    refine ((hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun s ↦ γ * (s 1 - m) ^ (γ - 1) * Real.exp (beta * g * s 2))
        (fun τ ↦ by simp)).mul
      ((hasSpatialDerivAt_coord_self 0 z).rpow_const p hx)).congr_deriv ?_
    ring
  have du10 : HasSpatialDerivAt 0
      (fun s : Fin 3 → ℝ ↦ (α₀ * (s 1 - m) ^ (α₀ - 1) +
            (s 1 - m) ^ α₀ * (g * (s 1 - m) / beta ^ 2)) *
          Real.exp (g * s 1 * (s 1 - 2 * m) / (2 * beta ^ 2)) *
          w ((s 1 - m) ^ γ * Real.exp (beta * g * s 2) * s 0 ^ p) +
        (s 1 - m) ^ α₀ * Real.exp (g * s 1 * (s 1 - 2 * m) / (2 * beta ^ 2)) *
          deriv w ((s 1 - m) ^ γ * Real.exp (beta * g * s 2) * s 0 ^ p) *
          (γ * (s 1 - m) ^ (γ - 1) * Real.exp (beta * g * s 2) * s 0 ^ p))
      ((α₀ * (z 1 - m) ^ (α₀ - 1) + (z 1 - m) ^ α₀ * (g * (z 1 - m) / beta ^ 2)) *
          Real.exp (g * z 1 * (z 1 - 2 * m) / (2 * beta ^ 2)) * deriv w h *
          ((z 1 - m) ^ γ * Real.exp (beta * g * z 2) * p * z 0 ^ (p - 1)) +
        (z 1 - m) ^ α₀ * Real.exp (g * z 1 * (z 1 - 2 * m) / (2 * beta ^ 2)) *
          (deriv (deriv w) h *
              ((z 1 - m) ^ γ * Real.exp (beta * g * z 2) * p * z 0 ^ (p - 1)) *
              (γ * (z 1 - m) ^ (γ - 1) * Real.exp (beta * g * z 2) * z 0 ^ p) +
            deriv w h *
              (γ * (z 1 - m) ^ (γ - 1) * Real.exp (beta * g * z 2) * p * z 0 ^ (p - 1)))) z := by
    have ha := (hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun s ↦ (α₀ * (s 1 - m) ^ (α₀ - 1) +
            (s 1 - m) ^ α₀ * (g * (s 1 - m) / beta ^ 2)) *
          Real.exp (g * s 1 * (s 1 - 2 * m) / (2 * beta ^ 2))) (fun τ ↦ by simp)).mul
      ((dh0 z hx).deriv_comp (hw1 _ (hpos z hx hy)))
    have hb := ((hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun s ↦ (s 1 - m) ^ α₀ * Real.exp (g * s 1 * (s 1 - 2 * m) / (2 * beta ^ 2)))
        (fun τ ↦ by simp)).mul
      ((dh0 z hx).deriv_comp hw2)).mul ddh1_0
    refine (ha.add hb).congr_deriv ?_
    ring
  have ddh1_1 : HasSpatialDerivAt 1
      (fun s : Fin 3 → ℝ ↦ γ * (s 1 - m) ^ (γ - 1) * Real.exp (beta * g * s 2) * s 0 ^ p)
      (γ * (γ - 1) * (z 1 - m) ^ (γ - 1 - 1) * Real.exp (beta * g * z 2) * z 0 ^ p) z := by
    refine ((((hasSpatialDerivAt_const 1 γ z).mul
      (((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).rpow_const
        (γ - 1) (sub_pos.mpr hy))).mul
      (hasSpatialDerivAt_const_of_indep (i := 1)
        (u := fun s ↦ Real.exp (beta * g * s 2)) (fun τ ↦ by simp))).mul
      (hasSpatialDerivAt_const_of_indep (i := 1)
        (u := fun s ↦ s 0 ^ p) (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have du11 : HasSpatialDerivAt 1
      (fun s : Fin 3 → ℝ ↦ (α₀ * (s 1 - m) ^ (α₀ - 1) +
            (s 1 - m) ^ α₀ * (g * (s 1 - m) / beta ^ 2)) *
          Real.exp (g * s 1 * (s 1 - 2 * m) / (2 * beta ^ 2)) *
          w ((s 1 - m) ^ γ * Real.exp (beta * g * s 2) * s 0 ^ p) +
        (s 1 - m) ^ α₀ * Real.exp (g * s 1 * (s 1 - 2 * m) / (2 * beta ^ 2)) *
          deriv w ((s 1 - m) ^ γ * Real.exp (beta * g * s 2) * s 0 ^ p) *
          (γ * (s 1 - m) ^ (γ - 1) * Real.exp (beta * g * s 2) * s 0 ^ p))
      (Real.exp (g * z 1 * (z 1 - 2 * m) / (2 * beta ^ 2)) *
        (((α₀ * (α₀ - 1) * (z 1 - m) ^ (α₀ - 1 - 1) +
            α₀ * (z 1 - m) ^ (α₀ - 1) * (g * (z 1 - m) / beta ^ 2) +
            (z 1 - m) ^ α₀ * (g / beta ^ 2)) +
          (α₀ * (z 1 - m) ^ (α₀ - 1) + (z 1 - m) ^ α₀ * (g * (z 1 - m) / beta ^ 2)) *
            (g * (z 1 - m) / beta ^ 2)) * w h +
          2 * (α₀ * (z 1 - m) ^ (α₀ - 1) + (z 1 - m) ^ α₀ * (g * (z 1 - m) / beta ^ 2)) *
            deriv w h * (γ * (z 1 - m) ^ (γ - 1) * Real.exp (beta * g * z 2) * z 0 ^ p) +
          (z 1 - m) ^ α₀ *
            (deriv (deriv w) h *
                (γ * (z 1 - m) ^ (γ - 1) * Real.exp (beta * g * z 2) * z 0 ^ p) ^ 2 +
              deriv w h *
                (γ * (γ - 1) * (z 1 - m) ^ (γ - 1 - 1) * Real.exp (beta * g * z 2) *
                  z 0 ^ p)))) z := by
    have hym := sub_pos.mpr hy
    have hpow := ((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).rpow_const
      α₀ hym
    have hexp := (dψ1 z).exp
    have hcoef := ((hasSpatialDerivAt_const 1 α₀ z).mul
      (((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).rpow_const
        (α₀ - 1) hym)).add
      (hpow.mul (((hasSpatialDerivAt_const 1 g z).mul
        ((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z))).div_const
        (beta ^ 2)))
    have ha := (hcoef.mul hexp).mul ((dh1 z hy).deriv_comp (hw1 _ (hpos z hx hy)))
    have hb := ((hpow.mul hexp).mul ((dh1 z hy).deriv_comp hw2)).mul ddh1_1
    refine (ha.add hb).congr_deriv ?_
    ring
  have hx0 : z 0 ≠ 0 := hx.ne'
  have hym : z 1 - m ≠ 0 := (sub_pos.mpr hy).ne'
  have hyα : (z 1 - m) ^ α₀ ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hy) α₀).ne'
  have hyγ : (z 1 - m) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hy) γ).ne'
  have hxp : z 0 ^ p ≠ 0 := (Real.rpow_pos_of_pos hx p).ne'
  have hexpψ : Real.exp (g * z 1 * (z 1 - 2 * m) / (2 * beta ^ 2)) ≠ 0 := Real.exp_ne_zero _
  have hexpt : Real.exp (beta * g * z 2) ≠ 0 := Real.exp_ne_zero _
  have ha1 : (z 1 - m) ^ (α₀ - 1) = (z 1 - m) ^ α₀ / (z 1 - m) := Real.rpow_sub_one hym α₀
  have ha2 : (z 1 - m) ^ (α₀ - 1 - 1) = (z 1 - m) ^ α₀ / (z 1 - m) ^ 2 := by
    rw [Real.rpow_sub_one hym (α₀ - 1), ha1]; field_simp [hym]
  have hg1 : (z 1 - m) ^ (γ - 1) = (z 1 - m) ^ γ / (z 1 - m) := Real.rpow_sub_one hym γ
  have hg2 : (z 1 - m) ^ (γ - 1 - 1) = (z 1 - m) ^ γ / (z 1 - m) ^ 2 := by
    rw [Real.rpow_sub_one hym (γ - 1), hg1]; field_simp [hym]
  have hp1 : z 0 ^ (p - 1) = z 0 ^ p / z 0 := Real.rpow_sub_one hx0 p
  have hp2 : z 0 ^ (p - 1 - 1) = z 0 ^ p / z 0 ^ 2 := by
    rw [Real.rpow_sub_one hx0 (p - 1), hp1]; field_simp [hx0]
  rw [bsmReciprocalPde_def, jet3Ext_def, recipNonzeroAnsatz6_def, recipNonzeroOde6_def]
  dsimp only
  rw [(du0 z hzU).spatialPartial_eq, (du1 z hzU).spatialPartial_eq, du2.spatialPartial_eq,
    spatialPartial_eq_of_forall_mem (isOpen_posXgtY_quad m) hzU du0 du00,
    spatialPartial_eq_of_forall_mem (isOpen_posXgtY_quad m) hzU du1 du10,
    spatialPartial_eq_of_forall_mem (isOpen_posXgtY_quad m) hzU du1 du11,
    ha1, ha2, hg1, hg2, hp1, hp2]
  dsimp only [h, α₀, γ, p]
  field_simp [hx0, hym, hyα, hyγ, hxp, hexpψ, hexpt, hg, hbeta]
  ring

/-- Any twice-differentiable solution `w` of `recipNonzeroOde6` yields a solution
`recipNonzeroAnsatz6` of `bsmReciprocalPde` on `0 < x`, `m < y` when `g ≠ 0` and `beta ≠ 0`. -/
theorem bsmReciprocalPde_recipNonzeroAnsatz6_eq_zero (r ρ m beta k g a : ℝ)
    (hg : g ≠ 0) (hbeta : beta ≠ 0) {w : ℝ → ℝ} (hw1 : ∀ y, 0 < y → DifferentiableAt ℝ w y)
    {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1)
    (hw2 : DifferentiableAt ℝ (deriv w)
      ((z 1 - m) ^ (2 * (a * g * k * ρ + a * r * beta - beta)) *
        Real.exp (beta * g * z 2) * z 0 ^ (-a * beta * g)))
    (hode : recipNonzeroOde6 r ρ beta k g a w
      ((z 1 - m) ^ (2 * (a * g * k * ρ + a * r * beta - beta)) *
        Real.exp (beta * g * z 2) * z 0 ^ (-a * beta * g)) = 0) :
    bsmReciprocalPde r ρ m beta k g (jet3Ext (recipNonzeroAnsatz6 r ρ m beta k g a w) z) = 0 := by
  rw [bsmReciprocalPde_recipNonzeroAnsatz6 r ρ m beta k g a hg hbeta hw1 hx hy hw2, hode, mul_zero]

end Papers.arxiv_2212_12476
