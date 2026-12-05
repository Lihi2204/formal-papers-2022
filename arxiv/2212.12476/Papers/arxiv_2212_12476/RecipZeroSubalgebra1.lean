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
# Reciprocal-Volatility Subalgebra 2.3.1 Reduction (`g = 0`)

Formalization of Subalgebra 2.3.1 `{X₁ + a X₃, X₂ + b X₃}` in Subsection 2.3 of L.N. Bakirova,
M.A. Shurygina, and V.V. Shurygin, jr., *Symmetries of the Black-Scholes-Merton equation for
European options* (`arXiv:2212.12476v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `recipZeroAnsatz1`, `recipZeroAnsatz1_invariant`, `recipZeroOde1`,
  `bsmReciprocalPde_recipZeroAnsatz1`, `bsmReciprocalPde_recipZeroAnsatz1_eq_zero`.
- `recipZeroWhittakerSol`, `recipZeroOde1_whittakerSol`, `bsmReciprocalPde_recipZeroWhittakerSol`.

## Source correspondence

`main.tex` (`arXiv:2212.12476v1`, Subsection 2.3, lines `553-574`):
- Subalgebra `{X₁ + a X₃, X₂ + b X₃}` (`main.tex:553-574`).

## Formalization Notes

None in this module.
-/

public section

open Filter Topology

namespace Papers.arxiv_2212_12476

open Manifold

private lemma rpow_sub_two {x : ℝ} (hx : x ≠ 0) (p : ℝ) :
    x ^ (p - 1 - 1) = x ^ p / x ^ 2 := by
  rw [Real.rpow_sub_one hx (p - 1), Real.rpow_sub_one hx p]; field_simp [hx]

/-! ### Subalgebra 2.3.1 `{X₁ + a X₃, X₂ + b X₃}` (`main.tex:553-574`) -/

/-- Invariant ansatz `u(x, y, t) = e^{a t} x^b w(y)` for `{X₁ + a X₃, X₂ + b X₃}`. -/
@[expose] noncomputable def recipZeroAnsatz1 (a b : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) : ℝ :=
  Real.exp (a * z 2) * z 0 ^ b * w (z 1)

lemma recipZeroAnsatz1_def (a b : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) :
    recipZeroAnsatz1 a b w z = Real.exp (a * z 2) * z 0 ^ b * w (z 1) := rfl

/-- Subalgebra `{X₁ + a X₃, X₂ + b X₃}` invariance of `recipZeroAnsatz1`. -/
theorem recipZeroAnsatz1_invariant (a b : ℝ) {w : ℝ → ℝ} {z : Fin 3 → ℝ}
    (hx : 0 < z 0) (hw : DifferentiableAt ℝ w (z 1)) :
    (bsmX1 + a • bsmX3).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipZeroAnsatz1 a b w q.1) z
        (recipZeroAnsatz1 a b w z) = 0 ∧
      (bsmX2 + b • bsmX3).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - recipZeroAnsatz1 a b w q.1) z
        (recipZeroAnsatz1 a b w z) = 0 := by
  have hexp : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ Real.exp (a * q 2)) z :=
    ((differentiableAt_const a).mul (diffAt_coord 2 z)).exp
  have hpow : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 0 ^ b) z :=
    (diffAt_coord 0 z).rpow_const (Or.inl hx.ne')
  have hw1 : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ w (q 1)) z :=
    hw.comp z (diffAt_coord 1 z)
  have hdiff : DifferentiableAt ℝ (recipZeroAnsatz1 a b w) z :=
    (hexp.mul hpow).mul hw1
  have h0 : spatialPartial 0 (recipZeroAnsatz1 a b w) z =
      Real.exp (a * z 2) * (b * z 0 ^ (b - 1)) * w (z 1) := by
    have hd : HasSpatialDerivAt 0 (recipZeroAnsatz1 a b w)
        (Real.exp (a * z 2) * (b * z 0 ^ (b - 1)) * w (z 1)) z :=
      (((hasSpatialDerivAt_const_of_indep (i := 0) (u := fun q ↦ Real.exp (a * q 2))
          (fun τ ↦ by simp)).mul
        ((hasSpatialDerivAt_coord_self 0 z).rpow_const b hx)).mul
        (hasSpatialDerivAt_const_of_indep (i := 0) (u := fun q ↦ w (q 1))
          (fun τ ↦ by simp))).congr_deriv (by ring)
    exact hd.spatialPartial_eq
  have h2 : spatialPartial 2 (recipZeroAnsatz1 a b w) z =
      a * Real.exp (a * z 2) * z 0 ^ b * w (z 1) := by
    have hd : HasSpatialDerivAt 2 (recipZeroAnsatz1 a b w)
        (a * Real.exp (a * z 2) * z 0 ^ b * w (z 1)) z :=
      (((((hasSpatialDerivAt_const 2 a z).mul (hasSpatialDerivAt_coord_self 2 z)).exp).mul
        (hasSpatialDerivAt_const_of_indep (i := 2) (u := fun q ↦ q 0 ^ b)
          (fun τ ↦ by simp))).mul
        (hasSpatialDerivAt_const_of_indep (i := 2) (u := fun q ↦ w (q 1))
          (fun τ ↦ by simp))).congr_deriv (by ring)
    exact hd.spatialPartial_eq
  rw [actionBase_sub_graph hdiff, actionBase_sub_graph hdiff]
  refine ⟨?_, ?_⟩
  · simp only [ScalarPdeVectorField.add_eta, ScalarPdeVectorField.smul_eta,
      ScalarPdeVectorField.add_xi, ScalarPdeVectorField.smul_xi, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, bsmX1_eta, bsmX3_eta, bsmX1_xi, bsmX3_xi, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_add, h2, recipZeroAnsatz1_def]
    ring
  · simp only [ScalarPdeVectorField.add_eta, ScalarPdeVectorField.smul_eta,
      ScalarPdeVectorField.add_xi, ScalarPdeVectorField.smul_xi, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, bsmX2_eta, bsmX3_eta, bsmX2_xi, bsmX3_xi, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, h0, recipZeroAnsatz1_def, Real.rpow_sub_one hx.ne' b]
    field_simp [hx.ne']
    ring

/-- Reduced second-order ODE (`main.tex:561-563`) for `{X₁ + a X₃, X₂ + b X₃}`. -/
@[expose] noncomputable def recipZeroOde1 (r ρ m beta k a b : ℝ) (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  beta ^ 2 * (y - m) ^ 2 * deriv (deriv w) y +
    2 * beta * ρ * b * k * (y - m) * deriv w y +
    (2 * (a + r * (b - 1)) * (y - m) ^ 2 + k ^ 2 * b * (b - 1)) * w y

lemma recipZeroOde1_def (r ρ m beta k a b : ℝ) (w : ℝ → ℝ) (y : ℝ) :
    recipZeroOde1 r ρ m beta k a b w y =
      beta ^ 2 * (y - m) ^ 2 * deriv (deriv w) y +
        2 * beta * ρ * b * k * (y - m) * deriv w y +
        (2 * (a + r * (b - 1)) * (y - m) ^ 2 + k ^ 2 * b * (b - 1)) * w y := rfl

/-- Exact PDE-to-ODE reduction identity for `{X₁ + a X₃, X₂ + b X₃}` (`main.tex:561-563`). -/
theorem bsmReciprocalPde_recipZeroAnsatz1 (r ρ m beta k a b : ℝ) {w : ℝ → ℝ}
    (hw1 : ∀ y, m < y → DifferentiableAt ℝ w y) {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1)
    (hw2 : DifferentiableAt ℝ (deriv w) (z 1)) :
    bsmReciprocalPde r ρ m beta k 0 (jet3Ext (recipZeroAnsatz1 a b w) z) =
      (Real.exp (a * z 2) * z 0 ^ b / (2 * (z 1 - m) ^ 2)) *
        recipZeroOde1 r ρ m beta k a b w (z 1) := by
  let U : Set (Fin 3 → ℝ) := {q | 0 < q 0 ∧ m < q 1}
  have hU : IsOpen U := (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 1))
  have hzU : z ∈ U := ⟨hx, hy⟩
  let A : (Fin 3 → ℝ) → ℝ := fun q ↦ Real.exp (a * q 2) * q 0 ^ b
  let H : (Fin 3 → ℝ) → ℝ := fun q ↦ q 1
  let A0 : (Fin 3 → ℝ) → ℝ := fun q ↦ Real.exp (a * q 2) * b * q 0 ^ (b - 1)
  have hmul := bsmReciprocalPde_jet3Ext_mul_comp r ρ m beta k 0 hU hzU
    (fun q hq ↦ hw1 (q 1) hq.2) hw2
    (A := A) (H := H) (A0 := A0) (A1 := fun _ ↦ 0)
    (A2 := a * Real.exp (a * z 2) * z 0 ^ b)
    (A00 := Real.exp (a * z 2) * b * (b - 1) * z 0 ^ (b - 1 - 1))
    (A10 := 0) (A11 := 0)
    (H0 := fun _ ↦ 0) (H1 := fun _ ↦ 1) (H2 := 0) (H00 := 0) (H10 := 0) (H11 := 0)
    (fun q hq ↦ ((hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun s ↦ Real.exp (a * s 2)) (fun τ ↦ by simp)).mul
      ((hasSpatialDerivAt_coord_self 0 q).rpow_const b hq.1)).congr_deriv
      (by dsimp only [A0]; ring))
    (fun q _ ↦ hasSpatialDerivAt_const_of_indep (i := 1) (u := A) (fun τ ↦ by simp [A]))
    ((((hasSpatialDerivAt_const 2 a z).mul (hasSpatialDerivAt_coord_self 2 z)).exp.mul
      (hasSpatialDerivAt_const_of_indep (i := 2) (u := fun s ↦ s 0 ^ b)
        (fun τ ↦ by simp))).congr_deriv (by ring))
    (((hasSpatialDerivAt_const_of_indep (i := 0)
        (u := fun s ↦ Real.exp (a * s 2) * b) (fun τ ↦ by simp)).mul
      ((hasSpatialDerivAt_coord_self 0 z).rpow_const (b - 1) hx)).congr_deriv (by ring))
    (hasSpatialDerivAt_const 0 0 z) (hasSpatialDerivAt_const 1 0 z)
    (fun q _ ↦ hasSpatialDerivAt_coord_ne 1 (by decide) q)
    (fun q _ ↦ hasSpatialDerivAt_coord_self 1 q)
    (hasSpatialDerivAt_coord_ne 1 (by decide) z)
    (hasSpatialDerivAt_const 0 0 z) (hasSpatialDerivAt_const 0 1 z) (hasSpatialDerivAt_const 1 1 z)
  have hx0 : z 0 ≠ 0 := hx.ne'
  have hym : z 1 - m ≠ 0 := (sub_pos.mpr hy).ne'
  have hxb : z 0 ^ b ≠ 0 := (Real.rpow_pos_of_pos hx b).ne'
  change bsmReciprocalPde r ρ m beta k 0 (jet3Ext (fun q ↦ A q * w (H q)) z) = _
  rw [hmul, recipZeroOde1_def]
  dsimp only [A, H, A0]
  rw [Real.rpow_sub_one hx0 b, rpow_sub_two hx0 b]
  set w0 := w (z 1)
  set w1 := deriv w (z 1)
  set w2 := deriv (deriv w) (z 1)
  field_simp [hx0, hym, hxb]
  ring

/-- Any twice-differentiable solution `w` of `recipZeroOde1` yields a solution
`recipZeroAnsatz1 a b w` of `bsmReciprocalPde` on `0 < x`, `m < y`. -/
theorem bsmReciprocalPde_recipZeroAnsatz1_eq_zero (r ρ m beta k a b : ℝ) {w : ℝ → ℝ}
    (hw1 : ∀ y, m < y → DifferentiableAt ℝ w y) {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1)
    (hw2 : DifferentiableAt ℝ (deriv w) (z 1))
    (hode : recipZeroOde1 r ρ m beta k a b w (z 1) = 0) :
    bsmReciprocalPde r ρ m beta k 0 (jet3Ext (recipZeroAnsatz1 a b w) z) = 0 := by
  rw [bsmReciprocalPde_recipZeroAnsatz1 r ρ m beta k a b hw1 hx hy hw2, hode, mul_zero]

/-- Whittaker special-function solution (`main.tex:567-573`) of `recipZeroOde1`. -/
@[expose] noncomputable def recipZeroWhittakerSol (r ρ m beta k a b C₁ C₂ : ℝ) (y : ℝ) : ℝ :=
  let ν := Real.sqrt (4 * b * (1 - b + b * ρ ^ 2) * k ^ 2 + beta * (beta - 4 * b * k * ρ)) /
    (2 * beta)
  let ζ := 2 * Real.sqrt ((2 - 2 * b) * r - 2 * a) * (y - m) / beta
  (y - m) ^ (-b * k * ρ / beta) * (C₁ * Real.whittakerM 0 ν ζ + C₂ * Real.whittakerW 0 ν ζ)

lemma recipZeroWhittakerSol_def (r ρ m beta k a b C₁ C₂ y : ℝ) :
    recipZeroWhittakerSol r ρ m beta k a b C₁ C₂ y =
      (y - m) ^ (-b * k * ρ / beta) *
        (C₁ * Real.whittakerM 0
            (Real.sqrt (4 * b * (1 - b + b * ρ ^ 2) * k ^ 2 + beta * (beta - 4 * b * k * ρ)) /
              (2 * beta))
            (2 * Real.sqrt ((2 - 2 * b) * r - 2 * a) * (y - m) / beta) +
          C₂ * Real.whittakerW 0
            (Real.sqrt (4 * b * (1 - b + b * ρ ^ 2) * k ^ 2 + beta * (beta - 4 * b * k * ρ)) /
              (2 * beta))
            (2 * Real.sqrt ((2 - 2 * b) * r - 2 * a) * (y - m) / beta)) := rfl

private lemma whittaker0_combo_differentiable {ν : ℝ} (hν : ∀ n : ℕ, 1 + 2 * ν + n ≠ 0)
    (C₁ C₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (fun t ↦ C₁ * Real.whittakerM 0 ν t + C₂ * Real.whittakerW 0 ν t) x ∧
    DifferentiableAt ℝ
      (deriv (fun t ↦ C₁ * Real.whittakerM 0 ν t + C₂ * Real.whittakerW 0 ν t)) x := by
  have hM : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (Real.whittakerM 0 ν) t :=
    fun t ht ↦ (Real.hasDerivAt_whittakerM 0 hν ht).differentiableAt
  have hW : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (Real.whittakerW 0 ν) t :=
    fun t ht ↦ (Real.hasDerivAt_whittakerW 0 ν ht).differentiableAt
  have hM1 : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (Real.whittakerM (0 + 1) ν) t :=
    fun t ht ↦ (Real.hasDerivAt_whittakerM (0 + 1) hν ht).differentiableAt
  have hW1 : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (Real.whittakerW (0 + 1) ν) t :=
    fun t ht ↦ (Real.hasDerivAt_whittakerW (0 + 1) ν ht).differentiableAt
  refine ⟨((hM x hx).const_mul C₁).add ((hW x hx).const_mul C₂), ?_⟩
  have hev : deriv (fun t ↦ C₁ * Real.whittakerM 0 ν t + C₂ * Real.whittakerW 0 ν t) =ᶠ[𝓝 x]
      fun t ↦ C₁ * ((1 / 2 - 0 / t) * Real.whittakerM 0 ν t +
          ((1 / 2 + 0 + ν) / t) * Real.whittakerM (0 + 1) ν t) +
        C₂ * ((1 / 2 - 0 / t) * Real.whittakerW 0 ν t -
          (1 / t) * Real.whittakerW (0 + 1) ν t) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [deriv_fun_add ((hM t ht).const_mul C₁) ((hW t ht).const_mul C₂),
      deriv_const_mul C₁ (hM t ht), deriv_const_mul C₂ (hW t ht),
      Real.deriv_whittakerM 0 hν ht, Real.deriv_whittakerW 0 ν ht]
  rw [hev.differentiableAt_iff]
  have hinv : DifferentiableAt ℝ (fun t : ℝ ↦ t⁻¹) x := differentiableAt_inv hx.ne'
  have hc1 : DifferentiableAt ℝ (fun t : ℝ ↦ 1 / 2 - 0 / t) x := by
    simp [div_eq_mul_inv]
  have hc2 : DifferentiableAt ℝ (fun t : ℝ ↦ (1 / 2 + 0 + ν) / t) x := by
    simpa [div_eq_mul_inv] using hinv.const_mul (1 / 2 + 0 + ν)
  have hc3 : DifferentiableAt ℝ (fun t : ℝ ↦ 1 / t) x := by simpa [one_div] using hinv
  exact (((hc1.mul (hM x hx)).add (hc2.mul (hM1 x hx))).const_mul C₁).add
    (((hc1.mul (hW x hx)).sub (hc3.mul (hW1 x hx))).const_mul C₂)

private lemma whittaker0_combo_ode {ν : ℝ} (hν : ∀ n : ℕ, 1 + 2 * ν + n ≠ 0)
    (C₁ C₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    let W := fun t ↦ C₁ * Real.whittakerM 0 ν t + C₂ * Real.whittakerW 0 ν t
    deriv (deriv W) x + (-1 / 4 + (1 / 4 - ν ^ 2) / x ^ 2) * W x = 0 := by
  intro W
  have hM : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (Real.whittakerM 0 ν) t :=
    fun t ht ↦ (Real.hasDerivAt_whittakerM 0 hν ht).differentiableAt
  have hW : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (Real.whittakerW 0 ν) t :=
    fun t ht ↦ (Real.hasDerivAt_whittakerW 0 ν ht).differentiableAt
  have hd1 : deriv W =ᶠ[𝓝 x]
      fun t ↦ C₁ * deriv (Real.whittakerM 0 ν) t + C₂ * deriv (Real.whittakerW 0 ν) t := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [deriv_fun_add ((hM t ht).const_mul C₁) ((hW t ht).const_mul C₂),
      deriv_const_mul C₁ (hM t ht), deriv_const_mul C₂ (hW t ht)]
  have hdM1 : DifferentiableAt ℝ (deriv (Real.whittakerM 0 ν)) x := by
    simpa using (whittaker0_combo_differentiable hν 1 0 hx).2
  have hdW1 : DifferentiableAt ℝ (deriv (Real.whittakerW 0 ν)) x := by
    simpa using (whittaker0_combo_differentiable hν 0 1 hx).2
  rw [hd1.deriv_eq, deriv_fun_add (hdM1.const_mul C₁) (hdW1.const_mul C₂),
    deriv_const_mul C₁ hdM1, deriv_const_mul C₂ hdW1]
  dsimp only [W]
  have hM0 := Real.whittakerM_ode 0 hν hx
  have hW0 := Real.whittakerW_ode 0 ν hx
  simp only [zero_div, add_zero] at hM0 hW0
  linear_combination C₁ * hM0 + C₂ * hW0

private lemma recipZeroWhittakerSol_differentiable (r ρ m beta k a b C₁ C₂ : ℝ)
    (hbeta : 0 < beta) (hA : 0 < (2 - 2 * b) * r - 2 * a) :
    (∀ y : ℝ, m < y →
      DifferentiableAt ℝ (recipZeroWhittakerSol r ρ m beta k a b C₁ C₂) y) ∧
    (∀ y : ℝ, m < y →
      DifferentiableAt ℝ (deriv (recipZeroWhittakerSol r ρ m beta k a b C₁ C₂)) y) := by
  set γ := -b * k * ρ / beta
  set D := 4 * b * (1 - b + b * ρ ^ 2) * k ^ 2 + beta * (beta - 4 * b * k * ρ)
  set ν := Real.sqrt D / (2 * beta)
  set c := 2 * Real.sqrt ((2 - 2 * b) * r - 2 * a) / beta
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hν_nonneg : 0 ≤ ν := div_nonneg (Real.sqrt_nonneg D) (by positivity)
  have hν : ∀ n : ℕ, 1 + 2 * ν + n ≠ 0 := fun n ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  set W : ℝ → ℝ := fun t ↦ C₁ * Real.whittakerM 0 ν t + C₂ * Real.whittakerW 0 ν t
  set ζ : ℝ → ℝ := fun t ↦ c * (t - m)
  have hζ_pos : ∀ t : ℝ, m < t → 0 < ζ t := fun t ht ↦ mul_pos hc_pos (sub_pos.mpr ht)
  have hζ_deriv : ∀ t : ℝ, HasDerivAt ζ c t := fun t ↦
    (((hasDerivAt_id' t).sub_const m).const_mul c).congr_deriv (by ring)
  have hEq : recipZeroWhittakerSol r ρ m beta k a b C₁ C₂ = fun s ↦ (s - m) ^ γ * W (ζ s) := by
    ext s; dsimp only [recipZeroWhittakerSol, W, ζ, c, ν, D, γ]; ring_nf
  have hd1 : ∀ t : ℝ, m < t →
      HasDerivAt (recipZeroWhittakerSol r ρ m beta k a b C₁ C₂)
        ((t - m) ^ γ * ((γ / (t - m)) * W (ζ t) + c * deriv W (ζ t))) t := fun t ht ↦ by
    have htm : 0 < t - m := sub_pos.mpr ht
    have hW1 := (whittaker0_combo_differentiable hν C₁ C₂ (hζ_pos t ht)).1
    have hWζ : HasDerivAt (fun s ↦ W (ζ s)) (deriv W (ζ t) * c) t :=
      hW1.hasDerivAt.comp t (hζ_deriv t)
    have hpow : HasDerivAt (fun s : ℝ ↦ (s - m) ^ γ) (1 * γ * (t - m) ^ (γ - 1)) t :=
      ((hasDerivAt_id' t).sub_const m).rpow_const (Or.inl htm.ne')
    rw [hEq]
    refine (hpow.fun_mul hWζ).congr_deriv ?_
    rw [Real.rpow_sub_one htm.ne']; field_simp [htm.ne']
  refine ⟨fun t ht ↦ (hd1 t ht).differentiableAt, fun y hy ↦ ?_⟩
  have hd1_ev : deriv (recipZeroWhittakerSol r ρ m beta k a b C₁ C₂) =ᶠ[𝓝 y]
      fun t ↦ (t - m) ^ γ * ((γ / (t - m)) * W (ζ t) + c * deriv W (ζ t)) := by
    filter_upwards [eventually_gt_nhds hy] with t ht using (hd1 t ht).deriv
  rw [hd1_ev.differentiableAt_iff]
  have hym : 0 < y - m := sub_pos.mpr hy
  have hW_diff := whittaker0_combo_differentiable hν C₁ C₂ (hζ_pos y hy)
  have hpow_y : DifferentiableAt ℝ (fun t : ℝ ↦ (t - m) ^ γ) y :=
    ((hasDerivAt_id' y).sub_const m).differentiableAt.rpow_const (Or.inl hym.ne')
  have h1_term : DifferentiableAt ℝ (fun t : ℝ ↦ γ / (t - m)) y :=
    (differentiableAt_const γ).div ((hasDerivAt_id' y).sub_const m).differentiableAt hym.ne'
  exact hpow_y.mul
    ((h1_term.mul (hW_diff.1.comp y (hζ_deriv y).differentiableAt)).add
      ((hW_diff.2.comp y (hζ_deriv y).differentiableAt).const_mul c))

/-- The Whittaker function combination `recipZeroWhittakerSol` solves `recipZeroOde1` on `m < y`
whenever `0 < beta`, `0 < (2 - 2 * b) * r - 2 * a`, and the discriminant inside `ν` is
nonnegative. -/
theorem recipZeroOde1_whittakerSol (r ρ m beta k a b C₁ C₂ : ℝ)
    (hbeta : 0 < beta) (hA : 0 < (2 - 2 * b) * r - 2 * a)
    (hdisc : 0 ≤ 4 * b * (1 - b + b * ρ ^ 2) * k ^ 2 + beta * (beta - 4 * b * k * ρ))
    {y : ℝ} (hy : m < y) :
    recipZeroOde1 r ρ m beta k a b (recipZeroWhittakerSol r ρ m beta k a b C₁ C₂) y = 0 := by
  set γ := -b * k * ρ / beta
  set D := 4 * b * (1 - b + b * ρ ^ 2) * k ^ 2 + beta * (beta - 4 * b * k * ρ)
  set ν := Real.sqrt D / (2 * beta)
  set c := 2 * Real.sqrt ((2 - 2 * b) * r - 2 * a) / beta
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hν_nonneg : 0 ≤ ν := div_nonneg (Real.sqrt_nonneg D) (by positivity)
  have hν : ∀ n : ℕ, 1 + 2 * ν + n ≠ 0 := fun n ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  set W : ℝ → ℝ := fun t ↦ C₁ * Real.whittakerM 0 ν t + C₂ * Real.whittakerW 0 ν t
  set ζ : ℝ → ℝ := fun t ↦ c * (t - m)
  have hζ_pos : ∀ t : ℝ, m < t → 0 < ζ t := fun t ht ↦ mul_pos hc_pos (sub_pos.mpr ht)
  have hζ_deriv : ∀ t : ℝ, HasDerivAt ζ c t := fun t ↦
    (((hasDerivAt_id' t).sub_const m).const_mul c).congr_deriv (by ring)
  have hEq : recipZeroWhittakerSol r ρ m beta k a b C₁ C₂ = fun s ↦ (s - m) ^ γ * W (ζ s) := by
    ext s; dsimp only [recipZeroWhittakerSol, W, ζ, c, ν, D, γ]; ring_nf
  have hd1_formula : ∀ t : ℝ, m < t →
      deriv (recipZeroWhittakerSol r ρ m beta k a b C₁ C₂) t =
        (t - m) ^ γ * ((γ / (t - m)) * W (ζ t) + c * deriv W (ζ t)) := fun t ht ↦ by
    have htm : 0 < t - m := sub_pos.mpr ht
    have hW1 := (whittaker0_combo_differentiable hν C₁ C₂ (hζ_pos t ht)).1
    have hWζ : HasDerivAt (fun s ↦ W (ζ s)) (deriv W (ζ t) * c) t :=
      hW1.hasDerivAt.comp t (hζ_deriv t)
    have hpow : HasDerivAt (fun s : ℝ ↦ (s - m) ^ γ) (1 * γ * (t - m) ^ (γ - 1)) t :=
      ((hasDerivAt_id' t).sub_const m).rpow_const (Or.inl htm.ne')
    rw [hEq, (hpow.fun_mul hWζ).deriv, Real.rpow_sub_one htm.ne']
    field_simp [htm.ne']
  have hd1_ev : deriv (recipZeroWhittakerSol r ρ m beta k a b C₁ C₂) =ᶠ[𝓝 y]
      fun t ↦ (t - m) ^ γ * ((γ / (t - m)) * W (ζ t) + c * deriv W (ζ t)) := by
    filter_upwards [eventually_gt_nhds hy] with t ht using hd1_formula t ht
  have hym : 0 < y - m := sub_pos.mpr hy
  have hW_diff := whittaker0_combo_differentiable hν C₁ C₂ (hζ_pos y hy)
  have hWζ1 : HasDerivAt (fun s ↦ W (ζ s)) (deriv W (ζ y) * c) y :=
    hW_diff.1.hasDerivAt.comp y (hζ_deriv y)
  have hWζ2 : HasDerivAt (fun s ↦ deriv W (ζ s)) (deriv (deriv W) (ζ y) * c) y :=
    hW_diff.2.hasDerivAt.comp y (hζ_deriv y)
  have h1_term : HasDerivAt (fun t : ℝ ↦ γ / (t - m)) (-γ / (y - m) ^ 2) y :=
    ((hasDerivAt_const y γ).div ((hasDerivAt_id' y).sub_const m) hym.ne').congr_deriv (by ring)
  have hpow_y : HasDerivAt (fun t : ℝ ↦ (t - m) ^ γ) (1 * γ * (y - m) ^ (γ - 1)) y :=
    ((hasDerivAt_id' y).sub_const m).rpow_const (Or.inl hym.ne')
  have hd2 := (hpow_y.fun_mul
    ((h1_term.fun_mul hWζ1).fun_add (hWζ2.const_mul c))).congr_of_eventuallyEq hd1_ev
  rw [recipZeroOde1_def, hd2.deriv, hd1_formula y hy, hEq]
  dsimp only
  have hodeW := whittaker0_combo_ode hν C₁ C₂ (hζ_pos y hy)
  dsimp only at hodeW
  have hdW2 : deriv (deriv W) (ζ y) =
      -(-1 / 4 + (1 / 4 - ν ^ 2) / ζ y ^ 2) * W (ζ y) := by
    linear_combination hodeW
  have hc_sq : c ^ 2 = 4 * ((2 - 2 * b) * r - 2 * a) / beta ^ 2 := by
    dsimp only [c]; rw [div_pow, mul_pow, Real.sq_sqrt hA.le]; ring
  have hν_sq : ν ^ 2 = D / (4 * beta ^ 2) := by
    dsimp only [ν]; rw [div_pow, Real.sq_sqrt hdisc]; ring
  have hζ_sq : ζ y ^ 2 = c ^ 2 * (y - m) ^ 2 := by dsimp only [ζ]; ring
  have hdd : c * (deriv (deriv W) (ζ y) * c) =
      (((2 - 2 * b) * r - 2 * a) / beta ^ 2 -
        (1 / 4 - D / (4 * beta ^ 2)) / (y - m) ^ 2) * W (ζ y) := by
    rw [hdW2, hζ_sq, hν_sq]
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have h_pre : c * (-(-1 / 4 + (1 / 4 - D / (4 * beta ^ 2)) / (c ^ 2 * (y - m) ^ 2)) *
        W (ζ y) * c) =
        (c ^ 2 / 4 - (1 / 4 - D / (4 * beta ^ 2)) / (y - m) ^ 2) * W (ζ y) := by
      field_simp [hc_ne, hym.ne']
      ring
    rw [h_pre, hc_sq]
    ring
  rw [hdd, Real.rpow_sub_one hym.ne']
  set w0 := W (ζ y)
  set w1 := deriv W (ζ y)
  dsimp only [γ, D]
  field_simp [hym.ne', hbeta.ne']
  ring

/-- `recipZeroAnsatz1` instantiated with `recipZeroWhittakerSol` solves `bsmReciprocalPde` on
`0 < x`, `m < y`. -/
theorem bsmReciprocalPde_recipZeroWhittakerSol (r ρ m beta k a b C₁ C₂ : ℝ)
    (hbeta : 0 < beta) (hA : 0 < (2 - 2 * b) * r - 2 * a)
    (hdisc : 0 ≤ 4 * b * (1 - b + b * ρ ^ 2) * k ^ 2 + beta * (beta - 4 * b * k * ρ))
    {z : Fin 3 → ℝ} (hx : 0 < z 0) (hy : m < z 1) :
    bsmReciprocalPde r ρ m beta k 0
      (jet3Ext (recipZeroAnsatz1 a b (recipZeroWhittakerSol r ρ m beta k a b C₁ C₂)) z) = 0 := by
  have hd := recipZeroWhittakerSol_differentiable r ρ m beta k a b C₁ C₂ hbeta hA
  exact bsmReciprocalPde_recipZeroAnsatz1_eq_zero r ρ m beta k a b hd.1 hx hy (hd.2 (z 1) hy)
    (recipZeroOde1_whittakerSol r ρ m beta k a b C₁ C₂ hbeta hA hdisc hy)

end Papers.arxiv_2212_12476
