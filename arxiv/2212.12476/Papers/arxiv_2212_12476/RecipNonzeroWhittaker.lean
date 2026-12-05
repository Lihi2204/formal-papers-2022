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
# Reciprocal-Volatility Subalgebra 2.2.1 (`{X₁ + a X₃, X₂ + b X₃}`) and Whittaker Solution

Formalization of Subalgebra 2.2.1 in Subsection 2.2 of L.N. Bakirova, M.A. Shurygina, and
V.V. Shurygin, jr., *Symmetries of the Black-Scholes-Merton equation for European options*
(`arXiv:2212.12476v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), for `f(y) = k / (y - m)` with `g ≠ 0`:

- Invariant ansatz `recipNonzeroAnsatz1` and subalgebra invariance `recipNonzeroAnsatz1_invariant`;
- Exact reduced ODE `recipNonzeroOde1` and PDE-to-ODE reductions
  `bsmReciprocalPde_recipNonzeroAnsatz1`, `bsmReciprocalPde_recipNonzeroAnsatz1_eq_zero`;
- Whittaker special-function solution `recipNonzeroWhittakerSol`, ODE verification
  `recipNonzeroOde1_whittakerSol`, and PDE solution `bsmReciprocalPde_recipNonzeroWhittakerSol`.

## Main declarations

- `recipNonzeroAnsatz1`, `recipNonzeroAnsatz1_def`, `recipNonzeroOde1`, `recipNonzeroOde1_def`.
- `recipNonzeroAnsatz1_invariant`.
- `bsmReciprocalPde_recipNonzeroAnsatz1`, `bsmReciprocalPde_recipNonzeroAnsatz1_eq_zero`.
- `recipNonzeroWhittakerSol`, `recipNonzeroWhittakerSol_def`, `recipNonzeroOde1_whittakerSol`,
  `bsmReciprocalPde_recipNonzeroWhittakerSol`.

## Source correspondence

`main.tex` (`arXiv:2212.12476v1`, Subsection 2.2.1, lines 394–419).

## Formalization Notes

- In Subalgebra 1 (`main.tex:412`), the power-law exponent in the Whittaker solution is
  `γ = -1 / 2 - k b ρ / β` rather than `-1 / 2 + k b ρ / β`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2212_12476

open Manifold

private lemma isOpen_posXgtY_quad (m : ℝ) : IsOpen {z : Fin 3 → ℝ | 0 < z 0 ∧ m < z 1} :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 1))

/-- Invariant ansatz `u(x, y, t) = e^{a t} x^b w(y)` for `{X₁ + a X₃, X₂ + b X₃}`. -/
@[expose] noncomputable def recipNonzeroAnsatz1 (a b : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) : ℝ :=
  Real.exp (a * z 2) * z 0 ^ b * w (z 1)

lemma recipNonzeroAnsatz1_def (a b : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) :
    recipNonzeroAnsatz1 a b w z = Real.exp (a * z 2) * z 0 ^ b * w (z 1) := rfl

/-- Reduced second-order ODE for `{X₁ + a X₃, X₂ + b X₃}`. -/
@[expose] noncomputable def recipNonzeroOde1 (r ρ m beta k g a b : ℝ) (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  beta ^ 2 * (y - m) ^ 2 * deriv (deriv w) y +
    (2 * beta * ρ * b * k - g * (y - m) ^ 2) * (y - m) * deriv w y +
    (2 * (a + r * (b - 1)) * (y - m) ^ 2 + k ^ 2 * b * (b - 1)) * w y

lemma recipNonzeroOde1_def (r ρ m beta k g a b : ℝ) (w : ℝ → ℝ) (y : ℝ) :
    recipNonzeroOde1 r ρ m beta k g a b w y =
      beta ^ 2 * (y - m) ^ 2 * deriv (deriv w) y +
        (2 * beta * ρ * b * k - g * (y - m) ^ 2) * (y - m) * deriv w y +
        (2 * (a + r * (b - 1)) * (y - m) ^ 2 + k ^ 2 * b * (b - 1)) * w y := rfl

private lemma recipNonzeroAnsatz1_derivs1 (a b : ℝ) {w : ℝ → ℝ} {q : Fin 3 → ℝ}
    (hq0 : 0 < q 0) (hw : DifferentiableAt ℝ w (q 1)) :
    HasSpatialDerivAt 0 (recipNonzeroAnsatz1 a b w)
        (Real.exp (a * q 2) * b * q 0 ^ (b - 1) * w (q 1)) q ∧
      HasSpatialDerivAt 1 (recipNonzeroAnsatz1 a b w)
        (Real.exp (a * q 2) * q 0 ^ b * deriv w (q 1)) q ∧
      HasSpatialDerivAt 2 (recipNonzeroAnsatz1 a b w)
        (a * Real.exp (a * q 2) * q 0 ^ b * w (q 1)) q := by
  refine ⟨?_, ?_, ?_⟩
  · refine (((hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ Real.exp (a * s 2))
        (fun τ ↦ by simp)).mul
      ((hasSpatialDerivAt_coord_self 0 q).rpow_const b hq0)).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun s ↦ w (s 1))
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  · refine ((hasSpatialDerivAt_const_of_indep (i := 1)
        (u := fun s ↦ Real.exp (a * s 2) * s 0 ^ b) (fun τ ↦ by simp)).mul
      ((hasSpatialDerivAt_coord_self 1 q).deriv_comp hw)).congr_deriv ?_
    ring
  · refine ((((hasSpatialDerivAt_const 2 a q).mul (hasSpatialDerivAt_coord_self 2 q)).exp.mul
      (hasSpatialDerivAt_const_of_indep (i := 2) (u := fun s ↦ s 0 ^ b)
        (fun τ ↦ by simp))).mul
      (hasSpatialDerivAt_const_of_indep (i := 2) (u := fun s ↦ w (s 1))
        (fun τ ↦ by simp))).congr_deriv ?_
    ring

/-- Subalgebra `{X₁ + a X₃, X₂ + b X₃}` invariance of `recipNonzeroAnsatz1`. -/
theorem recipNonzeroAnsatz1_invariant (a b : ℝ) {w : ℝ → ℝ} {z : Fin 3 → ℝ}
    (hx : 0 < z 0) (hw : DifferentiableAt ℝ w (z 1)) :
    (bsmX1 + a • bsmX3).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipNonzeroAnsatz1 a b w q.1) z
        (recipNonzeroAnsatz1 a b w z) = 0 ∧
      (bsmX2 + b • bsmX3).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipNonzeroAnsatz1 a b w q.1) z
        (recipNonzeroAnsatz1 a b w z) = 0 := by
  obtain ⟨h0, _, h2⟩ := recipNonzeroAnsatz1_derivs1 a b hx hw
  have hdiff : DifferentiableAt ℝ (recipNonzeroAnsatz1 a b w) z := by
    have hexp := ((differentiableAt_const a).mul (diffAt_coord 2 z)).exp
    have hpow := (Real.differentiableAt_rpow_const_of_ne b hx.ne').comp z (diffAt_coord 0 z)
    have hw1 := hw.comp z (diffAt_coord 1 z)
    exact (hexp.mul hpow).mul hw1
  constructor
  · rw [actionBase_sub_graph hdiff]
    simp [recipNonzeroAnsatz1_def, h2.spatialPartial_eq]
    ring
  · rw [actionBase_sub_graph hdiff]
    simp only [ScalarPdeVectorField.add_eta, bsmX2_eta, ScalarPdeVectorField.smul_eta,
      bsmX3_eta, zero_add, ScalarPdeVectorField.add_xi, bsmX2_xi, ScalarPdeVectorField.smul_xi,
      bsmX3_xi, Pi.add_apply, Pi.zero_apply, smul_zero, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      h0.spatialPartial_eq, recipNonzeroAnsatz1_def]
    rw [Real.rpow_sub_one hx.ne' b]
    field_simp [hx.ne']
    ring

/-- Exact PDE-to-ODE reduction identity for `{X₁ + a X₃, X₂ + b X₃}`. -/
theorem bsmReciprocalPde_recipNonzeroAnsatz1 (r ρ m beta k g a b : ℝ) {w : ℝ → ℝ}
    (hw1 : ∀ y, m < y → DifferentiableAt ℝ w y) {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1)
    (hw2 : DifferentiableAt ℝ (deriv w) (z 1)) :
    bsmReciprocalPde r ρ m beta k g (jet3Ext (recipNonzeroAnsatz1 a b w) z) =
      (Real.exp (a * z 2) * z 0 ^ b / (2 * (z 1 - m) ^ 2)) *
        recipNonzeroOde1 r ρ m beta k g a b w (z 1) := by
  let U : Set (Fin 3 → ℝ) := {q | 0 < q 0 ∧ m < q 1}
  have hzU : z ∈ U := ⟨hx, hy⟩
  have du0 : ∀ q ∈ U, HasSpatialDerivAt 0 (recipNonzeroAnsatz1 a b w)
      (Real.exp (a * q 2) * b * q 0 ^ (b - 1) * w (q 1)) q := fun q ⟨hq0, hq1⟩ ↦
    (recipNonzeroAnsatz1_derivs1 a b hq0 (hw1 (q 1) hq1)).1
  have du1 : ∀ q ∈ U, HasSpatialDerivAt 1 (recipNonzeroAnsatz1 a b w)
      (Real.exp (a * q 2) * q 0 ^ b * deriv w (q 1)) q := fun q ⟨hq0, hq1⟩ ↦
    (recipNonzeroAnsatz1_derivs1 a b hq0 (hw1 (q 1) hq1)).2.1
  have du2 : HasSpatialDerivAt 2 (recipNonzeroAnsatz1 a b w)
      (a * Real.exp (a * z 2) * z 0 ^ b * w (z 1)) z :=
    (recipNonzeroAnsatz1_derivs1 a b hx (hw1 (z 1) hy)).2.2
  have du00 : HasSpatialDerivAt 0 (fun q ↦ Real.exp (a * q 2) * b * q 0 ^ (b - 1) * w (q 1))
      (Real.exp (a * z 2) * b * (b - 1) * z 0 ^ (b - 1 - 1) * w (z 1)) z := by
    refine (((hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun q ↦ Real.exp (a * q 2) * b) (fun τ ↦ by simp)).mul
      ((hasSpatialDerivAt_coord_self 0 z).rpow_const (b - 1) hx)).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun q ↦ w (q 1))
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have du10 : HasSpatialDerivAt 0 (fun q ↦ Real.exp (a * q 2) * q 0 ^ b * deriv w (q 1))
      (Real.exp (a * z 2) * b * z 0 ^ (b - 1) * deriv w (z 1)) z := by
    refine (((hasSpatialDerivAt_const_of_indep (i := 0) (u := fun q ↦ Real.exp (a * q 2))
        (fun τ ↦ by simp)).mul
      ((hasSpatialDerivAt_coord_self 0 z).rpow_const b hx)).mul
      (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun q ↦ deriv w (q 1))
        (fun τ ↦ by simp))).congr_deriv ?_
    ring
  have du11 : HasSpatialDerivAt 1 (fun q ↦ Real.exp (a * q 2) * q 0 ^ b * deriv w (q 1))
      (Real.exp (a * z 2) * z 0 ^ b * deriv (deriv w) (z 1)) z := by
    refine ((hasSpatialDerivAt_const_of_indep (i := 1)
        (u := fun q ↦ Real.exp (a * q 2) * q 0 ^ b) (fun τ ↦ by simp)).mul
      ((hasSpatialDerivAt_coord_self 1 z).deriv_comp hw2)).congr_deriv ?_
    ring
  have hx0 : z 0 ≠ 0 := hx.ne'
  have hym : z 1 - m ≠ 0 := (sub_pos.mpr hy).ne'
  have hxb : z 0 ^ b ≠ 0 := (Real.rpow_pos_of_pos hx b).ne'
  have hp1 : z 0 ^ (b - 1) = z 0 ^ b / z 0 := Real.rpow_sub_one hx0 b
  have hp2 : z 0 ^ (b - 1 - 1) = z 0 ^ b / z 0 ^ 2 := by
    rw [Real.rpow_sub_one hx0 (b - 1), hp1]; field_simp [hx0]
  rw [bsmReciprocalPde_def, jet3Ext_def, recipNonzeroAnsatz1_def, recipNonzeroOde1_def]
  dsimp only
  rw [(du0 z hzU).spatialPartial_eq, (du1 z hzU).spatialPartial_eq, du2.spatialPartial_eq,
    spatialPartial_eq_of_forall_mem (isOpen_posXgtY_quad m) hzU du0 du00,
    spatialPartial_eq_of_forall_mem (isOpen_posXgtY_quad m) hzU du1 du10,
    spatialPartial_eq_of_forall_mem (isOpen_posXgtY_quad m) hzU du1 du11, hp1, hp2]
  field_simp [hx0, hym, hxb]
  ring

/-- Any twice-differentiable solution `w` of `recipNonzeroOde1` yields a solution
`recipNonzeroAnsatz1 a b w` of `bsmReciprocalPde` on `0 < x`, `m < y`. -/
theorem bsmReciprocalPde_recipNonzeroAnsatz1_eq_zero (r ρ m beta k g a b : ℝ) {w : ℝ → ℝ}
    (hw1 : ∀ y, m < y → DifferentiableAt ℝ w y) {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1)
    (hw2 : DifferentiableAt ℝ (deriv w) (z 1))
    (hode : recipNonzeroOde1 r ρ m beta k g a b w (z 1) = 0) :
    bsmReciprocalPde r ρ m beta k g (jet3Ext (recipNonzeroAnsatz1 a b w) z) = 0 := by
  rw [bsmReciprocalPde_recipNonzeroAnsatz1 r ρ m beta k g a b hw1 hx hy hw2, hode, mul_zero]

/-- Whittaker special-function solution (with repaired exponent `γ = -1 / 2 - k b ρ / β`) of
`recipNonzeroOde1`. -/
@[expose] noncomputable def recipNonzeroWhittakerSol (r ρ m beta k g a b C₁ C₂ : ℝ) (y : ℝ) : ℝ :=
  let γ := -(1 / 2 : ℝ) - k * b * ρ / beta
  let κ := ((beta + 2 * k * b * ρ) * g + 4 * beta * (a + r * (b - 1))) / (4 * g * beta)
  let ν := Real.sqrt (beta ^ 2 + 4 * k * (k - ρ * beta) * b - 4 * k ^ 2 * b ^ 2 * (1 - ρ ^ 2)) /
    (4 * beta)
  let ζ := g * (y - m) ^ 2 / (2 * beta ^ 2)
  Real.exp (g * (y - m) ^ 2 / (4 * beta ^ 2)) * (y - m) ^ γ *
    (C₁ * Real.whittakerM κ ν ζ + C₂ * Real.whittakerW κ ν ζ)

lemma recipNonzeroWhittakerSol_def (r ρ m beta k g a b C₁ C₂ y : ℝ) :
    recipNonzeroWhittakerSol r ρ m beta k g a b C₁ C₂ y =
      Real.exp (g * (y - m) ^ 2 / (4 * beta ^ 2)) *
        (y - m) ^ (-(1 / 2 : ℝ) - k * b * ρ / beta) *
        (C₁ * Real.whittakerM
            (((beta + 2 * k * b * ρ) * g + 4 * beta * (a + r * (b - 1))) / (4 * g * beta))
            (Real.sqrt (beta ^ 2 + 4 * k * (k - ρ * beta) * b -
              4 * k ^ 2 * b ^ 2 * (1 - ρ ^ 2)) / (4 * beta))
            (g * (y - m) ^ 2 / (2 * beta ^ 2)) +
          C₂ * Real.whittakerW
            (((beta + 2 * k * b * ρ) * g + 4 * beta * (a + r * (b - 1))) / (4 * g * beta))
            (Real.sqrt (beta ^ 2 + 4 * k * (k - ρ * beta) * b -
              4 * k ^ 2 * b ^ 2 * (1 - ρ ^ 2)) / (4 * beta))
            (g * (y - m) ^ 2 / (2 * beta ^ 2))) := rfl

private lemma whittaker_combo_differentiable (κ : ℝ) {ν : ℝ} (hν : ∀ n : ℕ, 1 + 2 * ν + n ≠ 0)
    (C₁ C₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (fun t ↦ C₁ * Real.whittakerM κ ν t + C₂ * Real.whittakerW κ ν t) x ∧
    DifferentiableAt ℝ
      (deriv (fun t ↦ C₁ * Real.whittakerM κ ν t + C₂ * Real.whittakerW κ ν t)) x := by
  have hM : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (Real.whittakerM κ ν) t :=
    fun t ht ↦ (Real.hasDerivAt_whittakerM κ hν ht).differentiableAt
  have hW : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (Real.whittakerW κ ν) t :=
    fun t ht ↦ (Real.hasDerivAt_whittakerW κ ν ht).differentiableAt
  have hM1 : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (Real.whittakerM (κ + 1) ν) t :=
    fun t ht ↦ (Real.hasDerivAt_whittakerM (κ + 1) hν ht).differentiableAt
  have hW1 : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (Real.whittakerW (κ + 1) ν) t :=
    fun t ht ↦ (Real.hasDerivAt_whittakerW (κ + 1) ν ht).differentiableAt
  refine ⟨((hM x hx).const_mul C₁).add ((hW x hx).const_mul C₂), ?_⟩
  have hev : deriv (fun t ↦ C₁ * Real.whittakerM κ ν t + C₂ * Real.whittakerW κ ν t) =ᶠ[𝓝 x]
      fun t ↦ C₁ * ((1 / 2 - κ / t) * Real.whittakerM κ ν t +
          ((1 / 2 + κ + ν) / t) * Real.whittakerM (κ + 1) ν t) +
        C₂ * ((1 / 2 - κ / t) * Real.whittakerW κ ν t -
          (1 / t) * Real.whittakerW (κ + 1) ν t) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [deriv_fun_add ((hM t ht).const_mul C₁) ((hW t ht).const_mul C₂),
      deriv_const_mul C₁ (hM t ht), deriv_const_mul C₂ (hW t ht),
      Real.deriv_whittakerM κ hν ht, Real.deriv_whittakerW κ ν ht]
  rw [hev.differentiableAt_iff]
  have hinv : DifferentiableAt ℝ (fun t : ℝ ↦ t⁻¹) x := differentiableAt_inv hx.ne'
  have hc1 : DifferentiableAt ℝ (fun t : ℝ ↦ 1 / 2 - κ / t) x := by
    simpa [div_eq_mul_inv] using (differentiableAt_const (1 / 2 : ℝ)).sub (hinv.const_mul κ)
  have hc2 : DifferentiableAt ℝ (fun t : ℝ ↦ (1 / 2 + κ + ν) / t) x := by
    simpa [div_eq_mul_inv] using hinv.const_mul (1 / 2 + κ + ν)
  have hc3 : DifferentiableAt ℝ (fun t : ℝ ↦ 1 / t) x := by simpa [one_div] using hinv
  exact (((hc1.mul (hM x hx)).add (hc2.mul (hM1 x hx))).const_mul C₁).add
    (((hc1.mul (hW x hx)).sub (hc3.mul (hW1 x hx))).const_mul C₂)

private lemma whittaker_combo_ode (κ : ℝ) {ν : ℝ} (hν : ∀ n : ℕ, 1 + 2 * ν + n ≠ 0)
    (C₁ C₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    let W := fun t ↦ C₁ * Real.whittakerM κ ν t + C₂ * Real.whittakerW κ ν t
    deriv (deriv W) x + (-1 / 4 + κ / x + (1 / 4 - ν ^ 2) / x ^ 2) * W x = 0 := by
  intro W
  have hM : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (Real.whittakerM κ ν) t :=
    fun t ht ↦ (Real.hasDerivAt_whittakerM κ hν ht).differentiableAt
  have hW : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (Real.whittakerW κ ν) t :=
    fun t ht ↦ (Real.hasDerivAt_whittakerW κ ν ht).differentiableAt
  have hd1 : deriv W =ᶠ[𝓝 x]
      fun t ↦ C₁ * deriv (Real.whittakerM κ ν) t + C₂ * deriv (Real.whittakerW κ ν) t := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [deriv_fun_add ((hM t ht).const_mul C₁) ((hW t ht).const_mul C₂),
      deriv_const_mul C₁ (hM t ht), deriv_const_mul C₂ (hW t ht)]
  have hdM1 : DifferentiableAt ℝ (deriv (Real.whittakerM κ ν)) x := by
    simpa using (whittaker_combo_differentiable κ hν 1 0 hx).2
  have hdW1 : DifferentiableAt ℝ (deriv (Real.whittakerW κ ν)) x := by
    simpa using (whittaker_combo_differentiable κ hν 0 1 hx).2
  rw [hd1.deriv_eq, deriv_fun_add (hdM1.const_mul C₁) (hdW1.const_mul C₂),
    deriv_const_mul C₁ hdM1, deriv_const_mul C₂ hdW1]
  dsimp only [W]
  linear_combination C₁ * Real.whittakerM_ode κ hν hx + C₂ * Real.whittakerW_ode κ ν hx

private lemma recipNonzeroWhittakerSol_differentiable (r ρ m beta k g a b C₁ C₂ : ℝ)
    (hbeta : 0 < beta) (hg : 0 < g) :
    (∀ y : ℝ, m < y →
      DifferentiableAt ℝ (recipNonzeroWhittakerSol r ρ m beta k g a b C₁ C₂) y) ∧
    (∀ y : ℝ, m < y →
      DifferentiableAt ℝ (deriv (recipNonzeroWhittakerSol r ρ m beta k g a b C₁ C₂)) y) := by
  set γ := -(1 / 2 : ℝ) - k * b * ρ / beta
  set κ := ((beta + 2 * k * b * ρ) * g + 4 * beta * (a + r * (b - 1))) / (4 * g * beta)
  set D := beta ^ 2 + 4 * k * (k - ρ * beta) * b - 4 * k ^ 2 * b ^ 2 * (1 - ρ ^ 2)
  set ν := Real.sqrt D / (4 * beta)
  have hν_nonneg : 0 ≤ ν := div_nonneg (Real.sqrt_nonneg D) (by positivity)
  have hν : ∀ n : ℕ, 1 + 2 * ν + n ≠ 0 := fun n ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  set W : ℝ → ℝ := fun t ↦ C₁ * Real.whittakerM κ ν t + C₂ * Real.whittakerW κ ν t
  set ζ : ℝ → ℝ := fun t ↦ g * (t - m) ^ 2 / (2 * beta ^ 2)
  set E : ℝ → ℝ := fun t ↦ Real.exp (g * (t - m) ^ 2 / (4 * beta ^ 2)) * (t - m) ^ γ
  have hζ_pos : ∀ t : ℝ, m < t → 0 < ζ t := fun t ht ↦ by
    have : 0 < t - m := sub_pos.mpr ht
    dsimp only [ζ]; positivity
  have hζ_deriv : ∀ t : ℝ, HasDerivAt ζ (g * (t - m) / beta ^ 2) t := fun t ↦ by
    refine (((((hasDerivAt_id' t).sub_const m).pow 2).const_mul g).div_const
      (2 * beta ^ 2)).congr_deriv ?_
    ring
  have hE_deriv : ∀ t : ℝ, m < t →
      HasDerivAt E (E t * ((ζ t + γ) / (t - m))) t := fun t ht ↦ by
    have htm : 0 < t - m := sub_pos.mpr ht
    have h1 : HasDerivAt (fun x ↦ g * (x - m) ^ 2 / (4 * beta ^ 2))
        (g * (2 * (t - m)) / (4 * beta ^ 2)) t :=
      (((((hasDerivAt_id' t).sub_const m).pow 2).const_mul g).div_const
        (4 * beta ^ 2)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun x ↦ (x - m) ^ γ) (1 * γ * (t - m) ^ (γ - 1)) t :=
      ((hasDerivAt_id' t).sub_const m).rpow_const (Or.inl htm.ne')
    refine ((h1.exp).mul h2).congr_deriv ?_
    dsimp only [E, ζ]
    rw [Real.rpow_sub_one htm.ne']
    field_simp [htm.ne', hbeta.ne']
    ring
  have hd1 : ∀ t : ℝ, m < t →
      HasDerivAt (recipNonzeroWhittakerSol r ρ m beta k g a b C₁ C₂)
        (E t * (((ζ t + γ) / (t - m)) * W (ζ t) + (2 * ζ t / (t - m)) * deriv W (ζ t))) t :=
    fun t ht ↦ by
      have htm : t - m ≠ 0 := (sub_pos.mpr ht).ne'
      have hW1 := (whittaker_combo_differentiable κ hν C₁ C₂ (hζ_pos t ht)).1
      refine ((hE_deriv t ht).mul (hW1.hasDerivAt.comp t (hζ_deriv t))).congr_deriv ?_
      dsimp only [ζ, Function.comp_apply]
      field_simp [htm, hbeta.ne']
      ring
  refine ⟨fun t ht ↦ (hd1 t ht).differentiableAt, fun y hy ↦ ?_⟩
  have hd1_ev : deriv (recipNonzeroWhittakerSol r ρ m beta k g a b C₁ C₂) =ᶠ[𝓝 y]
      fun t ↦ E t * (((ζ t + γ) / (t - m)) * W (ζ t) + (2 * ζ t / (t - m)) * deriv W (ζ t)) := by
    filter_upwards [eventually_gt_nhds hy] with t ht using (hd1 t ht).deriv
  rw [hd1_ev.differentiableAt_iff]
  have hym : 0 < y - m := sub_pos.mpr hy
  have hW_diff := whittaker_combo_differentiable κ hν C₁ C₂ (hζ_pos y hy)
  have h1_term : DifferentiableAt ℝ (fun t : ℝ ↦ (ζ t + γ) / (t - m)) y :=
    ((hζ_deriv y).differentiableAt.add_const γ).div
      ((hasDerivAt_id' y).sub_const m).differentiableAt hym.ne'
  have h2_term : DifferentiableAt ℝ (fun t : ℝ ↦ 2 * ζ t / (t - m)) y :=
    ((hζ_deriv y).differentiableAt.const_mul 2).div
      ((hasDerivAt_id' y).sub_const m).differentiableAt hym.ne'
  exact (hE_deriv y hy).differentiableAt.mul
    ((h1_term.mul (hW_diff.1.comp y (hζ_deriv y).differentiableAt)).add
      (h2_term.mul (hW_diff.2.comp y (hζ_deriv y).differentiableAt)))

/-- The Whittaker function combination `recipNonzeroWhittakerSol` solves `recipNonzeroOde1` on
`m < y` whenever `0 < g`, `0 < beta`, and the discriminant under the square root is nonnegative. -/
theorem recipNonzeroOde1_whittakerSol (r ρ m beta k g a b C₁ C₂ : ℝ)
    (hbeta : 0 < beta) (hg : 0 < g)
    (hdisc : 0 ≤ beta ^ 2 + 4 * k * (k - ρ * beta) * b - 4 * k ^ 2 * b ^ 2 * (1 - ρ ^ 2))
    {y : ℝ} (hy : m < y) :
    recipNonzeroOde1 r ρ m beta k g a b
      (recipNonzeroWhittakerSol r ρ m beta k g a b C₁ C₂) y = 0 := by
  set γ := -(1 / 2 : ℝ) - k * b * ρ / beta
  set κ := ((beta + 2 * k * b * ρ) * g + 4 * beta * (a + r * (b - 1))) / (4 * g * beta)
  set D := beta ^ 2 + 4 * k * (k - ρ * beta) * b - 4 * k ^ 2 * b ^ 2 * (1 - ρ ^ 2)
  set ν := Real.sqrt D / (4 * beta)
  have hν_nonneg : 0 ≤ ν := div_nonneg (Real.sqrt_nonneg D) (by positivity)
  have hν : ∀ n : ℕ, 1 + 2 * ν + n ≠ 0 := fun n ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  set W : ℝ → ℝ := fun t ↦ C₁ * Real.whittakerM κ ν t + C₂ * Real.whittakerW κ ν t
  set ζ : ℝ → ℝ := fun t ↦ g * (t - m) ^ 2 / (2 * beta ^ 2)
  set E : ℝ → ℝ := fun t ↦ Real.exp (g * (t - m) ^ 2 / (4 * beta ^ 2)) * (t - m) ^ γ
  have hζ_pos : ∀ t : ℝ, m < t → 0 < ζ t := fun t ht ↦ by
    have : 0 < t - m := sub_pos.mpr ht
    dsimp only [ζ]; positivity
  have hζ_deriv : ∀ t : ℝ, HasDerivAt ζ (g * (t - m) / beta ^ 2) t := fun t ↦ by
    refine (((((hasDerivAt_id' t).sub_const m).pow 2).const_mul g).div_const
      (2 * beta ^ 2)).congr_deriv ?_
    ring
  have hE_deriv : ∀ t : ℝ, m < t →
      HasDerivAt E (E t * ((ζ t + γ) / (t - m))) t := fun t ht ↦ by
    have htm : 0 < t - m := sub_pos.mpr ht
    have h1 : HasDerivAt (fun x ↦ g * (x - m) ^ 2 / (4 * beta ^ 2))
        (g * (2 * (t - m)) / (4 * beta ^ 2)) t :=
      (((((hasDerivAt_id' t).sub_const m).pow 2).const_mul g).div_const
        (4 * beta ^ 2)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun x ↦ (x - m) ^ γ) (1 * γ * (t - m) ^ (γ - 1)) t :=
      ((hasDerivAt_id' t).sub_const m).rpow_const (Or.inl htm.ne')
    refine ((h1.exp).mul h2).congr_deriv ?_
    dsimp only [E, ζ]
    rw [Real.rpow_sub_one htm.ne']
    field_simp [htm.ne', hbeta.ne']
    ring
  have hd1_formula : ∀ t : ℝ, m < t →
      deriv (recipNonzeroWhittakerSol r ρ m beta k g a b C₁ C₂) t =
        E t * (((ζ t + γ) / (t - m)) * W (ζ t) + (2 * ζ t / (t - m)) * deriv W (ζ t)) :=
    fun t ht ↦ by
      have htm : t - m ≠ 0 := (sub_pos.mpr ht).ne'
      have hW1 := (whittaker_combo_differentiable κ hν C₁ C₂ (hζ_pos t ht)).1
      have hprod : HasDerivAt (fun s ↦ E s * W (ζ s))
          (E t * ((ζ t + γ) / (t - m)) * W (ζ t) +
            E t * (deriv W (ζ t) * (g * (t - m) / beta ^ 2))) t :=
        (hE_deriv t ht).mul (hW1.hasDerivAt.comp t (hζ_deriv t))
      have heq : recipNonzeroWhittakerSol r ρ m beta k g a b C₁ C₂ = fun s ↦ E s * W (ζ s) :=
        funext fun s ↦ rfl
      rw [heq, hprod.deriv]
      dsimp only [ζ]
      field_simp [htm, hbeta.ne']
  have hd1_ev : deriv (recipNonzeroWhittakerSol r ρ m beta k g a b C₁ C₂) =ᶠ[𝓝 y]
      fun t ↦ E t * (((ζ t + γ) / (t - m)) * W (ζ t) + (2 * ζ t / (t - m)) * deriv W (ζ t)) := by
    filter_upwards [eventually_gt_nhds hy] with t ht using hd1_formula t ht
  have hym : 0 < y - m := sub_pos.mpr hy
  have hW_diff := whittaker_combo_differentiable κ hν C₁ C₂ (hζ_pos y hy)
  have h1_term : HasDerivAt (fun t : ℝ ↦ (ζ t + γ) / (t - m))
      ((ζ y - γ) / (y - m) ^ 2) y := by
    refine (((hζ_deriv y).add_const γ).div ((hasDerivAt_id' y).sub_const m) hym.ne').congr_deriv ?_
    dsimp only [ζ]
    field_simp [hym.ne', hbeta.ne']
    ring
  have h2_term : HasDerivAt (fun t : ℝ ↦ 2 * ζ t / (t - m))
      (2 * ζ y / (y - m) ^ 2) y := by
    refine (((hζ_deriv y).const_mul 2).div ((hasDerivAt_id' y).sub_const m) hym.ne').congr_deriv ?_
    dsimp only [ζ]
    field_simp [hym.ne', hbeta.ne']
    ring
  have hd2 : HasDerivAt (deriv (recipNonzeroWhittakerSol r ρ m beta k g a b C₁ C₂))
      (E y * ((ζ y + γ) / (y - m)) *
          (((ζ y + γ) / (y - m)) * W (ζ y) + (2 * ζ y / (y - m)) * deriv W (ζ y)) +
        E y * (((ζ y - γ) / (y - m) ^ 2 * W (ζ y) +
            ((ζ y + γ) / (y - m)) * (deriv W (ζ y) * (g * (y - m) / beta ^ 2))) +
          ((2 * ζ y / (y - m) ^ 2) * deriv W (ζ y) +
            (2 * ζ y / (y - m)) * (deriv (deriv W) (ζ y) * (g * (y - m) / beta ^ 2))))) y :=
    ((hE_deriv y hy).mul
      ((h1_term.mul (hW_diff.1.hasDerivAt.comp y (hζ_deriv y))).add
        (h2_term.mul (hW_diff.2.hasDerivAt.comp y (hζ_deriv y))))).congr_of_eventuallyEq hd1_ev
  rw [recipNonzeroOde1_def, hd2.deriv, hd1_formula y hy]
  change beta ^ 2 * (y - m) ^ 2 * _ +
    (2 * beta * ρ * b * k - g * (y - m) ^ 2) * (y - m) * _ +
    (2 * (a + r * (b - 1)) * (y - m) ^ 2 + k ^ 2 * b * (b - 1)) * (E y * W (ζ y)) = 0
  have hodeW := whittaker_combo_ode κ hν C₁ C₂ (hζ_pos y hy)
  dsimp only at hodeW
  have hE_ne : E y ≠ 0 :=
    mul_ne_zero (Real.exp_ne_zero _) (Real.rpow_pos_of_pos hym γ).ne'
  have hν_sq : ν ^ 2 = D / (16 * beta ^ 2) := by
    dsimp only [ν]; rw [div_pow, Real.sq_sqrt hdisc]; ring
  have hdW2 : deriv (deriv W) (ζ y) =
      -(-1 / 4 + κ / ζ y + (1 / 4 - ν ^ 2) / ζ y ^ 2) * W (ζ y) := by
    linear_combination hodeW
  rw [hdW2, hν_sq]
  set w0 := W (ζ y)
  set w1 := deriv W (ζ y)
  dsimp only [ζ, γ, κ, D]
  field_simp [hE_ne, hym.ne', hbeta.ne', hg.ne']
  ring

/-- `recipNonzeroAnsatz1` instantiated with `recipNonzeroWhittakerSol` solves `bsmReciprocalPde`
on `0 < x`, `m < y` when `0 < beta`, `0 < g`, and the discriminant is nonnegative. -/
theorem bsmReciprocalPde_recipNonzeroWhittakerSol (r ρ m beta k g a b C₁ C₂ : ℝ)
    (hbeta : 0 < beta) (hg : 0 < g)
    (hdisc : 0 ≤ beta ^ 2 + 4 * k * (k - ρ * beta) * b - 4 * k ^ 2 * b ^ 2 * (1 - ρ ^ 2))
    {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1) :
    bsmReciprocalPde r ρ m beta k g
      (jet3Ext (recipNonzeroAnsatz1 a b (recipNonzeroWhittakerSol r ρ m beta k g a b C₁ C₂)) z) =
      0 := by
  have hd := recipNonzeroWhittakerSol_differentiable r ρ m beta k g a b C₁ C₂ hbeta hg
  exact bsmReciprocalPde_recipNonzeroAnsatz1_eq_zero r ρ m beta k g a b hd.1 hx hy (hd.2 (z 1) hy)
    (recipNonzeroOde1_whittakerSol r ρ m beta k g a b C₁ C₂ hbeta hg hdisc hy)

end Papers.arxiv_2212_12476
