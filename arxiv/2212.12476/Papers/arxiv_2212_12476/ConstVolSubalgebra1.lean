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
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentLimit

import Papers.arxiv_2212_12476.ReductionCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Constant-Volatility Reduction 2.1.1: Subalgebra `{Y₁, Y₂}`

Formalization of Subsection 2.1.1 (subalgebra `{Y₁, Y₂} = {X₁ + k₁ X₃, X₂ + k₂ X₃}` for
constant volatility `f(y) = f₀`) of L.N. Bakirova, M.A. Shurygina, and V.V. Shurygin, jr.,
*Symmetries of the Black-Scholes-Merton equation for European options* (`arXiv:2212.12476v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `constVolAnsatz1`, `constVolReducedOde1`, `constVolKummerArg`, `constVolKummerParam`,
  `constVolKummerSol` (with `_def` lemmas).
- `constVolAnsatz1_invariant`, `bsmPde_constVolAnsatz1_iff`.
- `constVolKummerSol_solves_reducedOde1`, `constVolKummerSol_solves_bsmPde`.

## Source correspondence

`main.tex` (`arXiv:2212.12476v1`, Subsection 2.1.1, lines 223–242):
- Invariant ansatz, reduced ODE, and Kummer solution (`main.tex:223-242`).

## Formalization Notes

- In Subalgebra `{Y₁, Y₂}` (`main.tex:231`), the `w` coefficient omits the overall factor `f₀`;
  `constVolReducedOde1` includes `f₀ * ((k₂ - 1) * (f₀ ^ 2 * k₂ + 2 * r) + 2 * k₁) * w y`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2212_12476

open Manifold

/-- Invariant ansatz `u(x, y, t) = exp(k₁ t) x^{k₂} w(y)` for subalgebra
`{X₁ + k₁ X₃, X₂ + k₂ X₃}`. -/
@[expose] noncomputable def constVolAnsatz1 (k₁ k₂ : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) : ℝ :=
  Real.exp (k₁ * z 2) * (z 0) ^ k₂ * w (z 1)

lemma constVolAnsatz1_def (k₁ k₂ : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) :
    constVolAnsatz1 k₁ k₂ w z = Real.exp (k₁ * z 2) * (z 0) ^ k₂ * w (z 1) := rfl

/-- Reduced second-order ODE for `w(y)` under `{X₁ + k₁ X₃, X₂ + k₂ X₃}` (with the repaired
factor `f₀` on the `w(y)` term). -/
@[expose] noncomputable def constVolReducedOde1 (r ρ m mu alpha beta f₀ k₁ k₂ : ℝ)
    (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  beta ^ 2 * f₀ * deriv (deriv w) y +
    2 * (ρ * beta * f₀ ^ 2 * k₂ + alpha * (m - y) * f₀ + beta * ρ * (r - mu)) * deriv w y +
    f₀ * ((k₂ - 1) * (f₀ ^ 2 * k₂ + 2 * r) + 2 * k₁) * w y

lemma constVolReducedOde1_def (r ρ m mu alpha beta f₀ k₁ k₂ : ℝ) (w : ℝ → ℝ) (y : ℝ) :
    constVolReducedOde1 r ρ m mu alpha beta f₀ k₁ k₂ w y =
      beta ^ 2 * f₀ * deriv (deriv w) y +
        2 * (ρ * beta * f₀ ^ 2 * k₂ + alpha * (m - y) * f₀ + beta * ρ * (r - mu)) * deriv w y +
        f₀ * ((k₂ - 1) * (f₀ ^ 2 * k₂ + 2 * r) + 2 * k₁) * w y := rfl

/-- Similarity argument `z(y)` in the Kummer special-function solution of `{Y₁, Y₂}`. -/
@[expose] noncomputable def constVolKummerArg (r ρ m mu alpha beta f₀ k₂ y : ℝ) : ℝ :=
  (k₂ * ρ * beta * f₀ ^ 2 + beta * ρ * (r - mu) - alpha * f₀ * (y - m)) ^ 2 /
    (alpha * beta ^ 2 * f₀ ^ 2)

lemma constVolKummerArg_def (r ρ m mu alpha beta f₀ k₂ y : ℝ) :
    constVolKummerArg r ρ m mu alpha beta f₀ k₂ y =
      (k₂ * ρ * beta * f₀ ^ 2 + beta * ρ * (r - mu) - alpha * f₀ * (y - m)) ^ 2 /
        (alpha * beta ^ 2 * f₀ ^ 2) := rfl

/-- Kummer parameter `γ` in the solution of `{Y₁, Y₂}`. -/
@[expose] noncomputable def constVolKummerParam (r alpha f₀ k₁ k₂ : ℝ) : ℝ :=
  (k₂ * (1 - k₂) * f₀ ^ 2 + 2 * r * (1 - k₂) - 2 * k₁) / (4 * alpha)

lemma constVolKummerParam_def (r alpha f₀ k₁ k₂ : ℝ) :
    constVolKummerParam r alpha f₀ k₁ k₂ =
      (k₂ * (1 - k₂) * f₀ ^ 2 + 2 * r * (1 - k₂) - 2 * k₁) / (4 * alpha) := rfl

/-- General Kummer confluent hypergeometric solution
`w(y) = C₁ Re M(γ, 1/2, z(y)) + C₂ Re U(γ, 1/2, z(y))`. -/
@[expose] noncomputable def constVolKummerSol (r ρ m mu alpha beta f₀ k₁ k₂ C₁ C₂ y : ℝ) : ℝ :=
  let γ := constVolKummerParam r alpha f₀ k₁ k₂
  let ζ := constVolKummerArg r ρ m mu alpha beta f₀ k₂ y
  C₁ * (Complex.kummerM (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (ζ : ℂ)).re +
    C₂ * (Complex.tricomiU (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (ζ : ℂ)).re

lemma constVolKummerSol_def (r ρ m mu alpha beta f₀ k₁ k₂ C₁ C₂ y : ℝ) :
    constVolKummerSol r ρ m mu alpha beta f₀ k₁ k₂ C₁ C₂ y =
      C₁ * (Complex.kummerM ((constVolKummerParam r alpha f₀ k₁ k₂ : ℝ) : ℂ)
        ((1 / 2 : ℝ) : ℂ) ((constVolKummerArg r ρ m mu alpha beta f₀ k₂ y : ℝ) : ℂ)).re +
      C₂ * (Complex.tricomiU ((constVolKummerParam r alpha f₀ k₁ k₂ : ℝ) : ℂ)
        ((1 / 2 : ℝ) : ℂ) ((constVolKummerArg r ρ m mu alpha beta f₀ k₂ y : ℝ) : ℂ)).re := rfl

private lemma constVolAnsatz1_partials (k₁ k₂ : ℝ) {w : ℝ → ℝ} {z : Fin 3 → ℝ}
    (hx : 0 < z 0) (hw : ContDiffAt ℝ 2 w (z 1)) :
    let u := constVolAnsatz1 k₁ k₂ w
    let E := Real.exp (k₁ * z 2) * (z 0) ^ k₂
    spatialPartial 0 u z = k₂ * (z 0)⁻¹ * E * w (z 1) ∧
      spatialPartial 0 (spatialPartial 0 u) z =
        k₂ * (k₂ - 1) * ((z 0) ^ 2)⁻¹ * E * w (z 1) ∧
      spatialPartial 1 u z = E * deriv w (z 1) ∧
      spatialPartial 0 (spatialPartial 1 u) z = k₂ * (z 0)⁻¹ * E * deriv w (z 1) ∧
      spatialPartial 1 (spatialPartial 1 u) z = E * deriv (deriv w) (z 1) ∧
      spatialPartial 2 u z = k₁ * E * w (z 1) := by
  intro u E
  have hdw1 : DifferentiableAt ℝ (deriv w) (z 1) := by
    have hfd := ((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const 1)
    simpa [fderiv_apply_one_eq_deriv] using hfd
  have hrpow_eq : ∀ {u₀ : ℝ}, 0 < u₀ → u₀ ^ (k₂ - 1) = u₀⁻¹ * u₀ ^ k₂ := fun hu₀ ↦ by
    rw [Real.rpow_sub hu₀, Real.rpow_one, div_eq_mul_inv, mul_comm]
  have hdu0 : ∀ {y : Fin 3 → ℝ}, 0 < y 0 →
      HasSpatialDerivAt 0 u
        (k₂ * (y 0)⁻¹ * (Real.exp (k₁ * y 2) * (y 0) ^ k₂) * w (y 1)) y := fun {y} hy ↦ by
    have hexp : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦ Real.exp (k₁ * v 2)) 0 y :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have hpow := (hasSpatialDerivAt_coord_self 0 y).rpow_const k₂ hy
    have hw0 : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦ w (v 1)) 0 y :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    refine ((hexp.mul hpow).mul hw0).congr_deriv ?_
    rw [hrpow_eq hy]; ring
  have hu0_nhds : spatialPartial 0 u =ᶠ[𝓝 z]
      fun y ↦ k₂ * (y 0)⁻¹ * (Real.exp (k₁ * y 2) * (y 0) ^ k₂) * w (y 1) :=
    (eventually_pos_coord0 hx).mono fun y hy ↦ (hdu0 hy).spatialPartial_eq
  have h00 : spatialPartial 0 (spatialPartial 0 u) z =
      k₂ * (k₂ - 1) * ((z 0) ^ 2)⁻¹ * E * w (z 1) := by
    rw [spatialPartial_congr_nhds 0 hu0_nhds]
    have hinv : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦ (v 0)⁻¹) (-(z 0 ^ 2)⁻¹ * 1) z :=
      (hasSpatialDerivAt_coord_self 0 z).comp_real (hasDerivAt_inv hx.ne')
    have hexp : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦ Real.exp (k₁ * v 2)) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have hpow := (hasSpatialDerivAt_coord_self 0 z).rpow_const k₂ hx
    have hw0 : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦ w (v 1)) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    refine ((((hinv.const_mul k₂).mul (hexp.mul hpow)).mul hw0).congr_deriv ?_).spatialPartial_eq
    rw [hrpow_eq hx]; dsimp [E]; field_simp [hx.ne']; ring
  have hdu1 : ∀ {y : Fin 3 → ℝ}, DifferentiableAt ℝ w (y 1) →
      HasSpatialDerivAt 1 u ((Real.exp (k₁ * y 2) * (y 0) ^ k₂) * deriv w (y 1)) y :=
    fun {y} hy ↦ by
      have hE : HasSpatialDerivAt 1
          (fun v : Fin 3 → ℝ ↦ Real.exp (k₁ * v 2) * (v 0) ^ k₂) 0 y :=
        hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
      have hw1 := (hasSpatialDerivAt_coord_self 1 y).deriv_comp hy
      exact (hE.mul hw1).congr_deriv (by ring)
  have hu1_nhds : spatialPartial 1 u =ᶠ[𝓝 z]
      fun y ↦ (Real.exp (k₁ * y 2) * (y 0) ^ k₂) * deriv w (y 1) := by
    have hev : ∀ᶠ s in 𝓝 (z 1), DifferentiableAt ℝ w s :=
      (hw.eventually (by norm_num)).mono fun s hs ↦ hs.differentiableAt (by norm_num)
    exact ((diffAt_coord 1 z).continuousAt.eventually hev).mono fun y hy ↦
      (hdu1 hy).spatialPartial_eq
  have h01 : spatialPartial 0 (spatialPartial 1 u) z = k₂ * (z 0)⁻¹ * E * deriv w (z 1) := by
    rw [spatialPartial_congr_nhds 0 hu1_nhds]
    have hexp : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦ Real.exp (k₁ * v 2)) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have hpow := (hasSpatialDerivAt_coord_self 0 z).rpow_const k₂ hx
    have hdw0 : HasSpatialDerivAt 0 (fun v : Fin 3 → ℝ ↦ deriv w (v 1)) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    refine ((hexp.mul hpow).mul hdw0).congr_deriv ?_ |>.spatialPartial_eq
    rw [hrpow_eq hx]; dsimp [E]; ring
  have h11 : spatialPartial 1 (spatialPartial 1 u) z = E * deriv (deriv w) (z 1) := by
    rw [spatialPartial_congr_nhds 1 hu1_nhds]
    have hE : HasSpatialDerivAt 1
        (fun v : Fin 3 → ℝ ↦ Real.exp (k₁ * v 2) * (v 0) ^ k₂) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have hdw := (hasSpatialDerivAt_coord_self 1 z).deriv_comp hdw1
    exact ((hE.mul hdw).congr_deriv (by dsimp [E]; ring)).spatialPartial_eq
  have h2 : spatialPartial 2 u z = k₁ * E * w (z 1) := by
    have hexp := ((hasSpatialDerivAt_coord_self 2 z).const_mul k₁).exp
    have hpow : HasSpatialDerivAt 2 (fun v : Fin 3 → ℝ ↦ (v 0) ^ k₂) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have hw2 : HasSpatialDerivAt 2 (fun v : Fin 3 → ℝ ↦ w (v 1)) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    exact (((hexp.mul hpow).mul hw2).congr_deriv (by dsimp [E]; ring)).spatialPartial_eq
  exact ⟨hu0_nhds.eq_of_nhds, h00, hu1_nhds.eq_of_nhds, h01, h11, h2⟩

/-- Subalgebra `{X₁ + k₁ X₃, X₂ + k₂ X₃}` invariance of `constVolAnsatz1`. -/
theorem constVolAnsatz1_invariant (k₁ k₂ : ℝ) {w : ℝ → ℝ} {z : Fin 3 → ℝ} (hx : 0 < z 0)
    (hw : ContDiffAt ℝ 2 w (z 1)) :
    (bsmX1 + k₁ • bsmX3).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - constVolAnsatz1 k₁ k₂ w q.1) z
        (constVolAnsatz1 k₁ k₂ w z) = 0 ∧
      (bsmX2 + k₂ • bsmX3).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - constVolAnsatz1 k₁ k₂ w q.1) z
        (constVolAnsatz1 k₁ k₂ w z) = 0 := by
  obtain ⟨h0, _, _, _, _, h2⟩ := constVolAnsatz1_partials k₁ k₂ hx hw
  have hdiff : DifferentiableAt ℝ (constVolAnsatz1 k₁ k₂ w) z := by
    have hpow := (Real.differentiableAt_rpow_const_of_ne k₂ hx.ne').comp z (diffAt_coord 0 z)
    have hexp := ((differentiableAt_const k₁).mul (diffAt_coord 2 z)).exp
    have hw1 := (hw.differentiableAt (by norm_num)).comp z (diffAt_coord 1 z)
    exact (hexp.mul hpow).mul hw1
  constructor
  · rw [actionBase_sub_graph hdiff]; simp [constVolAnsatz1_def, h2]; ring
  · rw [actionBase_sub_graph hdiff]; simp [constVolAnsatz1_def, h0]; field_simp [hx.ne']; ring

/-- Exact PDE-to-ODE equivalence for subalgebra `{X₁ + k₁ X₃, X₂ + k₂ X₃}`. -/
theorem bsmPde_constVolAnsatz1_iff (r ρ m mu alpha beta f₀ k₁ k₂ : ℝ) {w : ℝ → ℝ}
    {z : Fin 3 → ℝ} (hx : 0 < z 0) (hf₀ : f₀ ≠ 0) (hw : ContDiffAt ℝ 2 w (z 1)) :
    bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)
        (jet3Ext (constVolAnsatz1 k₁ k₂ w) z) = 0 ↔
      constVolReducedOde1 r ρ m mu alpha beta f₀ k₁ k₂ w (z 1) = 0 := by
  obtain ⟨h0, h00, h1, h01, h11, h2⟩ := constVolAnsatz1_partials k₁ k₂ hx hw
  have hid : 2 * f₀ * bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)
      (jet3Ext (constVolAnsatz1 k₁ k₂ w) z) =
      Real.exp (k₁ * z 2) * (z 0) ^ k₂ *
        constVolReducedOde1 r ρ m mu alpha beta f₀ k₁ k₂ w (z 1) := by
    simp only [bsmPde_def, jet3Ext_def, constVolAnsatz1_def, constVolReducedOde1_def,
      h0, h00, h1, h01, h11, h2]
    field_simp [hx.ne', hf₀]; ring
  exact iff_zero_of_mul_eq_mul (mul_ne_zero two_ne_zero hf₀)
    (mul_ne_zero (Real.exp_ne_zero _) (Real.rpow_pos_of_pos hx k₂).ne') hid

private lemma contDiffAt_re_of_holomorphic {G : ℂ → ℂ} {ζ : ℝ} (hG : ContDiffAt ℂ 2 G (ζ : ℂ)) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ (G (t : ℂ)).re) ζ ∧
      deriv (fun t : ℝ ↦ (G (t : ℂ)).re) ζ = (deriv G (ζ : ℂ)).re ∧
      deriv (deriv (fun t : ℝ ↦ (G (t : ℂ)).re)) ζ = (deriv (deriv G) (ζ : ℂ)).re := by
  have hG_real : ContDiffAt ℝ 2 G (ζ : ℂ) := hG.restrict_scalars ℝ
  have hcomp : ContDiffAt ℝ 2 (fun t : ℝ ↦ (G (t : ℂ)).re) ζ :=
    Complex.reCLM.contDiff.contDiffAt.comp ζ
      (hG_real.comp ζ Complex.ofRealCLM.contDiff.contDiffAt)
  have hG' : DifferentiableAt ℂ (deriv G) (ζ : ℂ) := by
    have hfd := ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℂ))
    simpa [fderiv_apply_one_eq_deriv] using hfd
  have hd1 : deriv (fun s : ℝ ↦ (G (s : ℂ)).re) =ᶠ[𝓝 ζ] fun t : ℝ ↦ (deriv G (t : ℂ)).re := by
    have hev : ∀ᶠ w in 𝓝 (ζ : ℂ), DifferentiableAt ℂ G w :=
      (hG.eventually (by norm_num)).mono fun w hw ↦ hw.differentiableAt (by norm_num)
    refine (Complex.continuous_ofReal.continuousAt.eventually hev).mono fun t ht ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ G (s : ℂ)) (deriv G (t : ℂ)) t := by
      simpa [Function.comp_def] using ht.hasDerivAt.scomp t Complex.ofRealCLM.hasDerivAt
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1).deriv
  have hd2 : deriv (fun t : ℝ ↦ (deriv G (t : ℂ)).re) ζ = (deriv (deriv G) (ζ : ℂ)).re := by
    have h2 : HasDerivAt (fun s : ℝ ↦ deriv G (s : ℂ)) (deriv (deriv G) (ζ : ℂ)) ζ := by
      simpa [Function.comp_def] using hG'.hasDerivAt.scomp ζ Complex.ofRealCLM.hasDerivAt
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt ζ h2).deriv
  refine ⟨hcomp, hd1.eq_of_nhds, ?_⟩
  rw [Filter.EventuallyEq.deriv_eq hd1, hd2]

private lemma half_add_nat_ne_zero (n : ℕ) : ((1 / 2 : ℝ) : ℂ) + (n : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma constDiffAt_re_kummerM (γ ζ : ℝ) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ (Complex.kummerM (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (t : ℂ)).re) ζ ∧
      ζ * deriv (deriv (fun t : ℝ ↦
        (Complex.kummerM (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (t : ℂ)).re)) ζ +
      (1 / 2 - ζ) * deriv (fun t : ℝ ↦
        (Complex.kummerM (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (t : ℂ)).re) ζ -
      γ * (Complex.kummerM (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (ζ : ℂ)).re = 0 := by
  have han : ContDiffAt ℂ 2 (Complex.kummerM (γ : ℂ) ((1 / 2 : ℝ) : ℂ)) (ζ : ℂ) :=
    (Complex.analyticOnNhd_kummerM (γ : ℂ) half_add_nat_ne_zero (ζ : ℂ)
      (Set.mem_univ _)).contDiffAt
  obtain ⟨h2, hd1, hd2⟩ := contDiffAt_re_of_holomorphic han
  refine ⟨h2, ?_⟩
  have hode := Complex.kummerM_ode (γ : ℂ) half_add_nat_ne_zero (ζ : ℂ)
  rw [← Complex.ofReal_sub] at hode
  have hre := congrArg Complex.re hode
  simp only [Complex.add_re, Complex.sub_re, Complex.zero_re, Complex.re_ofReal_mul] at hre
  rw [hd1, hd2]; linarith

private lemma constDiffAt_re_tricomiU (γ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ (Complex.tricomiU (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (t : ℂ)).re) ζ ∧
      ζ * deriv (deriv (fun t : ℝ ↦
        (Complex.tricomiU (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (t : ℂ)).re)) ζ +
      (1 / 2 - ζ) * deriv (fun t : ℝ ↦
        (Complex.tricomiU (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (t : ℂ)).re) ζ -
      γ * (Complex.tricomiU (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (ζ : ℂ)).re = 0 := by
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (Complex.tricomiU (γ : ℂ) ((1 / 2 : ℝ) : ℂ))
      {w : ℂ | 0 < w.re} := fun w hw ↦
    (Complex.hasDerivAt_tricomiU (γ : ℂ)
      ((1 / 2 : ℝ) : ℂ) hw).differentiableAt.differentiableWithinAt
  have han : ContDiffAt ℂ 2 (Complex.tricomiU (γ : ℂ) ((1 / 2 : ℝ) : ℂ)) (ζ : ℂ) :=
    (hdiff.analyticOnNhd hopen (ζ : ℂ) (by simpa using hζ)).contDiffAt
  obtain ⟨h2, hd1, hd2⟩ := contDiffAt_re_of_holomorphic han
  refine ⟨h2, ?_⟩
  have hode := Complex.tricomiU_ode (γ : ℂ) ((1 / 2 : ℝ) : ℂ)
    (by rw [Complex.ofReal_re]; exact hζ)
  rw [← Complex.ofReal_sub] at hode
  have hre := congrArg Complex.re hode
  simp only [Complex.add_re, Complex.sub_re, Complex.zero_re, Complex.re_ofReal_mul] at hre
  rw [hd1, hd2]; linarith

/-- Smoothness (`C²`) and reduced-ODE verification for the Kummer special-function solution
`constVolKummerSol` on `0 < constVolKummerArg ...` (`main.tex:235-242`). -/
theorem constVolKummerSol_solves_reducedOde1 (r ρ m mu alpha beta f₀ k₁ k₂ C₁ C₂ y : ℝ)
    (halpha : alpha ≠ 0) (hbeta : beta ≠ 0) (hf₀ : f₀ ≠ 0)
    (hζ : 0 < constVolKummerArg r ρ m mu alpha beta f₀ k₂ y) :
    ContDiffAt ℝ 2 (constVolKummerSol r ρ m mu alpha beta f₀ k₁ k₂ C₁ C₂) y ∧
      constVolReducedOde1 r ρ m mu alpha beta f₀ k₁ k₂
        (constVolKummerSol r ρ m mu alpha beta f₀ k₁ k₂ C₁ C₂) y = 0 := by
  set γ := constVolKummerParam r alpha f₀ k₁ k₂
  set arg : ℝ → ℝ := constVolKummerArg r ρ m mu alpha beta f₀ k₂
  set L : ℝ → ℝ := fun s ↦
    k₂ * ρ * beta * f₀ ^ 2 + beta * ρ * (r - mu) - alpha * f₀ * (s - m)
  obtain ⟨hM2, hMode⟩ := constDiffAt_re_kummerM γ (arg y)
  obtain ⟨hU2, hUode⟩ := constDiffAt_re_tricomiU γ hζ
  set F : ℝ → ℝ := fun t ↦
    C₁ * (Complex.kummerM (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (t : ℂ)).re +
      C₂ * (Complex.tricomiU (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (t : ℂ)).re
  have hF2 : ContDiffAt ℝ 2 F (arg y) := (hM2.const_smul C₁).add (hU2.const_smul C₂)
  have harg_cd : ContDiff ℝ 2 arg :=
    (((contDiff_const.sub
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).pow 2).div_const _)
  have hsol_eq : constVolKummerSol r ρ m mu alpha beta f₀ k₁ k₂ C₁ C₂ = fun s ↦ F (arg s) := rfl
  have hsol2 : ContDiffAt ℝ 2 (constVolKummerSol r ρ m mu alpha beta f₀ k₁ k₂ C₁ C₂) y := by
    rw [hsol_eq]; exact hF2.comp y harg_cd.contDiffAt
  have hdarg : ∀ s : ℝ, HasDerivAt arg (-2 * L s / (beta ^ 2 * f₀)) s := fun s ↦ by
    have hL : HasDerivAt L (-alpha * f₀) s :=
      ((hasDerivAt_const s _).sub
        (((hasDerivAt_id' s).sub_const m).const_mul (alpha * f₀))).congr_deriv (by ring)
    have hsq := (hL.pow 2).div_const (alpha * beta ^ 2 * f₀ ^ 2)
    have harg_eq : arg = fun x ↦ (L x) ^ 2 / (alpha * beta ^ 2 * f₀ ^ 2) := rfl
    rw [harg_eq]
    exact hsq.congr_deriv (by field_simp [halpha, hbeta, hf₀]; ring)
  have hd2arg : HasDerivAt (fun s : ℝ ↦ -2 * L s / (beta ^ 2 * f₀)) (2 * alpha / beta ^ 2) y := by
    have hL : HasDerivAt L (-alpha * f₀) y :=
      ((hasDerivAt_const y _).sub
        (((hasDerivAt_id' y).sub_const m).const_mul (alpha * f₀))).congr_deriv (by ring)
    exact ((hL.const_mul (-2)).div_const (beta ^ 2 * f₀)).congr_deriv
      (by field_simp [hbeta, hf₀])
  have hd1_eq : deriv (constVolKummerSol r ρ m mu alpha beta f₀ k₁ k₂ C₁ C₂) =ᶠ[𝓝 y]
      fun s ↦ deriv F (arg s) * (-2 * L s / (beta ^ 2 * f₀)) := by
    have hev : ∀ᶠ t in 𝓝 (arg y), DifferentiableAt ℝ F t :=
      (hF2.eventually (by norm_num)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
    refine ((hdarg y).continuousAt.eventually hev).mono fun s hs ↦ ?_
    rw [hsol_eq]; exact (hs.hasDerivAt.comp s (hdarg s)).deriv
  have hderiv1 : ∀ {g : ℝ → ℝ} {t : ℝ},
      ContDiffAt ℝ 2 g t → DifferentiableAt ℝ (deriv g) t := by
    intro g t hg
    have hfd := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const 1)
    simpa [fderiv_apply_one_eq_deriv] using hfd
  have hd2_val : deriv (deriv (constVolKummerSol r ρ m mu alpha beta f₀ k₁ k₂ C₁ C₂)) y =
      deriv (deriv F) (arg y) * (-2 * L y / (beta ^ 2 * f₀)) ^ 2 +
        deriv F (arg y) * (2 * alpha / beta ^ 2) := by
    have hdF1 : HasDerivAt (fun s : ℝ ↦ deriv F (arg s))
        (deriv (deriv F) (arg y) * (-2 * L y / (beta ^ 2 * f₀))) y :=
      (hderiv1 hF2).hasDerivAt.comp y (hdarg y)
    have hcomp : HasDerivAt (fun s : ℝ ↦ deriv F (arg s) * (-2 * L s / (beta ^ 2 * f₀)))
        (deriv (deriv F) (arg y) * (-2 * L y / (beta ^ 2 * f₀)) ^ 2 +
          deriv F (arg y) * (2 * alpha / beta ^ 2)) y :=
      (hdF1.fun_mul hd2arg).congr_deriv (by ring)
    rw [Filter.EventuallyEq.deriv_eq hd1_eq, hcomp.deriv]
  have hF_d1 : deriv F (arg y) =
      C₁ * deriv (fun t : ℝ ↦
        (Complex.kummerM (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (t : ℂ)).re) (arg y) +
      C₂ * deriv (fun t : ℝ ↦
        (Complex.tricomiU (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (t : ℂ)).re) (arg y) := by
    change deriv (fun t ↦ C₁ * _ + C₂ * _) (arg y) = _
    rw [deriv_fun_add ((hM2.differentiableAt (by norm_num)).const_mul C₁)
      ((hU2.differentiableAt (by norm_num)).const_mul C₂),
      deriv_const_mul_field, deriv_const_mul_field]
  have hF_d2 : deriv (deriv F) (arg y) =
      C₁ * deriv (deriv fun t : ℝ ↦
        (Complex.kummerM (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (t : ℂ)).re) (arg y) +
      C₂ * deriv (deriv fun t : ℝ ↦
        (Complex.tricomiU (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (t : ℂ)).re) (arg y) := by
    have hevF : deriv F =ᶠ[𝓝 (arg y)] fun t ↦
        C₁ * deriv (fun s : ℝ ↦
          (Complex.kummerM (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (s : ℂ)).re) t +
        C₂ * deriv (fun s : ℝ ↦
          (Complex.tricomiU (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (s : ℂ)).re) t := by
      refine ((hM2.eventually (by norm_num)).and (hU2.eventually (by norm_num))).mono
        fun t ht ↦ ?_
      change deriv (fun s ↦ C₁ * _ + C₂ * _) t = _
      rw [deriv_fun_add ((ht.1.differentiableAt (by norm_num)).const_mul C₁)
        ((ht.2.differentiableAt (by norm_num)).const_mul C₂),
        deriv_const_mul_field, deriv_const_mul_field]
    rw [Filter.EventuallyEq.deriv_eq hevF,
      deriv_fun_add ((hderiv1 hM2).const_mul C₁) ((hderiv1 hU2).const_mul C₂),
      deriv_const_mul_field, deriv_const_mul_field]
  have hFode : arg y * deriv (deriv F) (arg y) + (1 / 2 - arg y) * deriv F (arg y) -
      γ * F (arg y) = 0 := by
    rw [hF_d1, hF_d2]; dsimp [F]
    have hM' : C₁ * (arg y * deriv (deriv fun t : ℝ ↦
        (Complex.kummerM (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (t : ℂ)).re) (arg y) +
        (1 / 2 - arg y) * deriv (fun t : ℝ ↦
          (Complex.kummerM (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (t : ℂ)).re) (arg y) -
        γ * (Complex.kummerM (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (arg y : ℂ)).re) = 0 := by
      rw [hMode, mul_zero]
    have hU' : C₂ * (arg y * deriv (deriv fun t : ℝ ↦
        (Complex.tricomiU (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (t : ℂ)).re) (arg y) +
        (1 / 2 - arg y) * deriv (fun t : ℝ ↦
          (Complex.tricomiU (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (t : ℂ)).re) (arg y) -
        γ * (Complex.tricomiU (γ : ℂ) ((1 / 2 : ℝ) : ℂ) (arg y : ℂ)).re) = 0 := by
      rw [hUode, mul_zero]
    linarith
  refine ⟨hsol2, ?_⟩
  have hLsq : (L y) ^ 2 = alpha * beta ^ 2 * f₀ ^ 2 * arg y := by
    dsimp [arg, constVolKummerArg_def, L]; field_simp [halpha, hbeta, hf₀]
  have hid : constVolReducedOde1 r ρ m mu alpha beta f₀ k₁ k₂
      (constVolKummerSol r ρ m mu alpha beta f₀ k₁ k₂ C₁ C₂) y =
      4 * alpha * f₀ * (arg y * deriv (deriv F) (arg y) +
        (1 / 2 - arg y) * deriv F (arg y) - γ * F (arg y)) := by
    rw [constVolReducedOde1_def, hd1_eq.eq_of_nhds, hd2_val]
    have hcoeff : ρ * beta * f₀ ^ 2 * k₂ + alpha * (m - y) * f₀ + beta * ρ * (r - mu) = L y := by
      dsimp [L]; ring
    rw [hcoeff]
    have h1' : beta ^ 2 * f₀ * (deriv (deriv F) (arg y) * (-2 * L y / (beta ^ 2 * f₀)) ^ 2 +
        deriv F (arg y) * (2 * alpha / beta ^ 2)) =
        4 * alpha * f₀ * arg y * deriv (deriv F) (arg y) +
          2 * alpha * f₀ * deriv F (arg y) := by
      calc beta ^ 2 * f₀ * (deriv (deriv F) (arg y) * (-2 * L y / (beta ^ 2 * f₀)) ^ 2 +
              deriv F (arg y) * (2 * alpha / beta ^ 2))
          = 4 * (L y) ^ 2 / (beta ^ 2 * f₀) * deriv (deriv F) (arg y) +
              2 * alpha * f₀ * deriv F (arg y) := by field_simp [hbeta, hf₀]; ring
        _ = 4 * (alpha * beta ^ 2 * f₀ ^ 2 * arg y) / (beta ^ 2 * f₀) *
              deriv (deriv F) (arg y) + 2 * alpha * f₀ * deriv F (arg y) := by rw [hLsq]
        _ = 4 * alpha * f₀ * arg y * deriv (deriv F) (arg y) +
              2 * alpha * f₀ * deriv F (arg y) := by field_simp [hbeta, hf₀]
    have h2' : 2 * L y * (deriv F (arg y) * (-2 * L y / (beta ^ 2 * f₀))) =
        -4 * alpha * f₀ * arg y * deriv F (arg y) := by
      calc 2 * L y * (deriv F (arg y) * (-2 * L y / (beta ^ 2 * f₀)))
          = -4 * (L y) ^ 2 / (beta ^ 2 * f₀) * deriv F (arg y) := by field_simp [hbeta, hf₀]; ring
        _ = -4 * (alpha * beta ^ 2 * f₀ ^ 2 * arg y) / (beta ^ 2 * f₀) * deriv F (arg y) := by
            rw [hLsq]
        _ = -4 * alpha * f₀ * arg y * deriv F (arg y) := by field_simp [hbeta, hf₀]
    have h3' : f₀ * ((k₂ - 1) * (f₀ ^ 2 * k₂ + 2 * r) + 2 * k₁) *
        constVolKummerSol r ρ m mu alpha beta f₀ k₁ k₂ C₁ C₂ y =
        -4 * alpha * f₀ * γ * F (arg y) := by
      change f₀ * ((k₂ - 1) * (f₀ ^ 2 * k₂ + 2 * r) + 2 * k₁) * F (arg y) = _
      dsimp [γ, constVolKummerParam_def]; field_simp [halpha]; ring
    linarith
  rw [hid, hFode, mul_zero]

/-- Exact Black-Scholes-Merton PDE solution induced by `constVolKummerSol` (`main.tex:235`). -/
theorem constVolKummerSol_solves_bsmPde (r ρ m mu alpha beta f₀ k₁ k₂ C₁ C₂ : ℝ)
    {z : Fin 3 → ℝ} (hx : 0 < z 0) (halpha : alpha ≠ 0) (hbeta : beta ≠ 0) (hf₀ : f₀ ≠ 0)
    (hζ : 0 < constVolKummerArg r ρ m mu alpha beta f₀ k₂ (z 1)) :
    bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)
      (jet3Ext (constVolAnsatz1 k₁ k₂
        (constVolKummerSol r ρ m mu alpha beta f₀ k₁ k₂ C₁ C₂)) z) = 0 := by
  obtain ⟨h2, hode⟩ := constVolKummerSol_solves_reducedOde1 r ρ m mu alpha beta f₀ k₁ k₂ C₁ C₂
    (z 1) halpha hbeta hf₀ hζ
  exact (bsmPde_constVolAnsatz1_iff r ρ m mu alpha beta f₀ k₁ k₂ hx hf₀ h2).mpr hode

end Papers.arxiv_2212_12476
