module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Maciel, Inocencio Ortiz, Christian E.
   Schaerer, "A Herglotz-based integrator for nonholonomic mechanical systems",
   arXiv:2210.07388 (arXiv:2210.07388v1), https://arxiv.org/abs/2210.07388. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2210_07388.FallingDiskKinematics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Falling Rolling Disk Contact Integrator and Appendix A Variational Equivalence

Discrete contact Lagrangian, verbatim Appendix A integrator equations, autonomous and
time-dependent constrained discrete Herglotz variational equivalences (`↔`), and physical rolling
witnesses for the falling rolling disk in Maciel–Ortiz–Schaerer (`arXiv:2210.07388v1`, Section 4.2,
Section 4.4, and Appendix A) under standard Lean axioms.

## Main declarations
- Discrete Lagrangian & derivatives: `diskDiscreteLagrangianPanel`, `diskDiscreteLagrangian`,
  `diskDiscreteLagrangianPanel_eq_midpoint`, `hasStrictFDerivAt_diskDiscreteLagrangianPanel`,
  `diskDiscreteD1Vec`, `diskDiscreteD2Vec`, `discreteHerglotzD1_diskDiscreteLagrangianPanel`,
  `discreteHerglotzD2_diskDiscreteLagrangianPanel`, `discreteHerglotzD3_diskDiscreteLagrangian`,
  `discreteHerglotzD4_diskDiscreteLagrangian`.
- Appendix A system & equivalences: `diskAppendixEq1`–`diskAppendixEq5`,
  `IsFallingDiskAppendixIntegrator`, `diskAppendixEq2_and_eq3_iff`, `diskPanelLagrangian`,
  `IsPanelDiscreteHerglotzAction`, `IsPanelConstrainedDiscreteHerglotzEL`,
  `isConstrainedDiscreteHerglotzEL_fallingDisk_iff`,
  `isConstrainedDiscreteHerglotzStationary_fallingDisk_iff`,
  `isPanelConstrainedDiscreteHerglotzStationary_fallingDisk_iff`, `diskExperiment3Force`,
  `isPanelConstrainedDiscreteHerglotzStationary_experiment3_iff`,
  `fallingDisk_experiment1_rolling_witness`,
  `not_isConstrainedDiscreteHerglotzStationary_experiment1_constSpin`.

## Source correspondence & errata
- `Article-NonHolonomic_corrected_ARXIV.tex` (`arXiv:2210.07388v1`):
  Section 4.2 (lines 427–446), Section 4.4 (lines 541–545, 600–615), Appendix A (lines 718–830).
- Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2210_07388

open Filter Matrix VariationalIntegrator
open scoped ContDiff Matrix Topology

private lemma forall_fin5' {P : Fin 5 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := by simp [Fin.forall_fin_succ]
private lemma strongDual_fin5_apply (φ : StrongDual ℝ (Fin 5 → ℝ)) (v : Fin 5 → ℝ) :
    φ v = ∑ i : Fin 5, φ (Pi.single i 1) * v i := by
  conv_lhs => rw [show v = ∑ i : Fin 5, v i • (Pi.single i (1 : ℝ) : Fin 5 → ℝ) by
    ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-! ### 1. Discrete Falling-Disk Contact Lagrangian and Exact Partial Derivatives -/

/-- First-slot spatial partial derivative covector `D₁` of `diskDiscreteLagrangianPanel`. -/
noncomputable def diskDiscreteD1Vec (m R IA IT g h : ℝ) (F₀ q₀ q₁ : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![F₀ 0 / 2 + m * (q₀ 0 - q₁ 0) / h ^ 2, F₀ 1 / 2 + m * (q₀ 1 - q₁ 1) / h ^ 2,
    F₀ 2 / 2 + (1 / 2) * IT * (2 * (q₀ 2 - q₁ 2) / h ^ 2 -
        Real.sin (q₀ 2 + q₁ 2) / 2 * ((q₀ 3 - q₁ 3) ^ 2 / h ^ 2)) + (1 / 2) * m * g * R *
      Real.sin (q₀ 2) + (1 / 2) * m * R ^ 2 * (Real.sin ((q₀ 2 + q₁ 2) / 2) ^ 2 *
        (2 * (q₀ 2 - q₁ 2) / h ^ 2) + Real.sin (q₀ 2 + q₁ 2) / 2 * ((q₀ 2 - q₁ 2) ^ 2 / h ^ 2)) -
      (1 / 2) * IA * (q₀ 3 - q₁ 3) * Real.cos ((q₀ 2 + q₁ 2) / 2) *
        ((q₀ 4 - q₁ 4) / h ^ 2 - Real.sin ((q₀ 2 + q₁ 2) / 2) * ((q₀ 3 - q₁ 3) / h ^ 2)),
    F₀ 3 / 2 + IT * Real.cos ((q₀ 2 + q₁ 2) / 2) ^ 2 * ((q₀ 3 - q₁ 3) / h ^ 2) - IA *
      Real.sin ((q₀ 2 + q₁ 2) / 2) * ((q₀ 4 - q₁ 4) / h ^ 2 -
        Real.sin ((q₀ 2 + q₁ 2) / 2) * ((q₀ 3 - q₁ 3) / h ^ 2)),
    F₀ 4 / 2 + IA * ((q₀ 4 - q₁ 4) / h ^ 2 -
      Real.sin ((q₀ 2 + q₁ 2) / 2) * ((q₀ 3 - q₁ 3) / h ^ 2))]
/-- Second-slot spatial partial derivative covector `D₂` of `diskDiscreteLagrangianPanel`. -/
noncomputable def diskDiscreteD2Vec (m R IA IT g h : ℝ) (F₁ q₀ q₁ : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![F₁ 0 / 2 - m * (q₀ 0 - q₁ 0) / h ^ 2, F₁ 1 / 2 - m * (q₀ 1 - q₁ 1) / h ^ 2,
    F₁ 2 / 2 - (1 / 2) * IT * (2 * (q₀ 2 - q₁ 2) / h ^ 2 +
        Real.sin (q₀ 2 + q₁ 2) / 2 * ((q₀ 3 - q₁ 3) ^ 2 / h ^ 2)) + (1 / 2) * m * g * R *
      Real.sin (q₁ 2) - (1 / 2) * m * R ^ 2 * (Real.sin ((q₀ 2 + q₁ 2) / 2) ^ 2 *
        (2 * (q₀ 2 - q₁ 2) / h ^ 2) - Real.sin (q₀ 2 + q₁ 2) / 2 * ((q₀ 2 - q₁ 2) ^ 2 / h ^ 2)) -
      (1 / 2) * IA * (q₀ 3 - q₁ 3) * Real.cos ((q₀ 2 + q₁ 2) / 2) *
        ((q₀ 4 - q₁ 4) / h ^ 2 - Real.sin ((q₀ 2 + q₁ 2) / 2) * ((q₀ 3 - q₁ 3) / h ^ 2)),
    F₁ 3 / 2 - IT * Real.cos ((q₀ 2 + q₁ 2) / 2) ^ 2 * ((q₀ 3 - q₁ 3) / h ^ 2) + IA *
      Real.sin ((q₀ 2 + q₁ 2) / 2) * ((q₀ 4 - q₁ 4) / h ^ 2 -
        Real.sin ((q₀ 2 + q₁ 2) / 2) * ((q₀ 3 - q₁ 3) / h ^ 2)),
    F₁ 4 / 2 - IA * ((q₀ 4 - q₁ 4) / h ^ 2 -
      Real.sin ((q₀ 2 + q₁ 2) / 2) * ((q₀ 3 - q₁ 3) / h ^ 2))]

section DiscreteLagrangian
variable (m R IA IT g α h : ℝ)
/-- Panel discrete contact Lagrangian for the falling rolling disk on `(q₀, q₁)` with endpoint
forces `(F₀, F₁)`, midpoint kinetic quadrature, trapezoidal potential, and midpoint dissipation. -/
noncomputable def diskDiscreteLagrangianPanel (F₀ F₁ q₀ q₁ : Fin 5 → ℝ) (z₀ z₁ : ℝ) : ℝ :=
  (1 / 2) * m * (((q₁ 0 - q₀ 0) / h) ^ 2 + ((q₁ 1 - q₀ 1) / h) ^ 2 +
      R ^ 2 * Real.sin ((q₀ 2 + q₁ 2) / 2) ^ 2 * ((q₁ 2 - q₀ 2) / h) ^ 2) +
    (1 / 2) * (IA * ((q₁ 4 - q₀ 4) / h - ((q₁ 3 - q₀ 3) / h) * Real.sin ((q₀ 2 + q₁ 2) / 2)) ^ 2 +
      IT * (((q₁ 2 - q₀ 2) / h) ^ 2 + ((q₁ 3 - q₀ 3) / h) ^ 2 * Real.cos ((q₀ 2 + q₁ 2) / 2) ^ 2)) -
    (1 / 2) * m * g * R * (Real.cos (q₀ 2) + Real.cos (q₁ 2)) - α * ((z₀ + z₁) / 2) +
    (1 / 2) * ∑ i : Fin 5, (F₀ i * q₀ i + F₁ i * q₁ i)
lemma diskDiscreteLagrangianPanel_def (F₀ F₁ q₀ q₁ : Fin 5 → ℝ) (z₀ z₁ : ℝ) :
    diskDiscreteLagrangianPanel m R IA IT g α h F₀ F₁ q₀ q₁ z₀ z₁ =
      (1 / 2) * m * (((q₁ 0 - q₀ 0) / h) ^ 2 + ((q₁ 1 - q₀ 1) / h) ^ 2 +
          R ^ 2 * Real.sin ((q₀ 2 + q₁ 2) / 2) ^ 2 * ((q₁ 2 - q₀ 2) / h) ^ 2) +
        (1 / 2) * (IA * ((q₁ 4 - q₀ 4) / h -
              ((q₁ 3 - q₀ 3) / h) * Real.sin ((q₀ 2 + q₁ 2) / 2)) ^ 2 +
          IT * (((q₁ 2 - q₀ 2) / h) ^ 2 +
              ((q₁ 3 - q₀ 3) / h) ^ 2 * Real.cos ((q₀ 2 + q₁ 2) / 2) ^ 2)) -
        (1 / 2) * m * g * R * (Real.cos (q₀ 2) + Real.cos (q₁ 2)) - α * ((z₀ + z₁) / 2) +
        (1 / 2) * ∑ i : Fin 5, (F₀ i * q₀ i + F₁ i * q₁ i) := rfl
/-- Autonomous discrete contact Lagrangian for the falling rolling disk under constant force `F`. -/
noncomputable def diskDiscreteLagrangian (F q₀ q₁ : Fin 5 → ℝ) (z₀ z₁ : ℝ) : ℝ :=
  diskDiscreteLagrangianPanel m R IA IT g α h F F q₀ q₁ z₀ z₁
lemma diskDiscreteLagrangian_def (F q₀ q₁ : Fin 5 → ℝ) (z₀ z₁ : ℝ) :
    diskDiscreteLagrangian m R IA IT g α h F q₀ q₁ z₀ z₁ =
      diskDiscreteLagrangianPanel m R IA IT g α h F F q₀ q₁ z₀ z₁ := rfl
@[simp, grind =] lemma diskDiscreteLagrangian_apply (F q₀ q₁ : Fin 5 → ℝ) (z₀ z₁ : ℝ) :
    diskDiscreteLagrangian m R IA IT g α h F q₀ q₁ z₀ z₁ =
      diskDiscreteLagrangianPanel m R IA IT g α h F F q₀ q₁ z₀ z₁ := rfl
/-- Midpoint/trapezoidal decomposition of `diskDiscreteLagrangianPanel`. -/
theorem diskDiscreteLagrangianPanel_eq_midpoint (F₀ F₁ q₀ q₁ : Fin 5 → ℝ) (z₀ z₁ : ℝ) :
    diskDiscreteLagrangianPanel m R IA IT g α h F₀ F₁ q₀ q₁ z₀ z₁ =
      diskKineticEnergy m R IA IT (midpointDiscretization h q₀ q₁).1
        (midpointDiscretization h q₀ q₁).2 - (1 / 2) * (diskPotentialEnergy m R g q₀ +
          diskPotentialEnergy m R g q₁) - α * midpointActionDiscretization z₀ z₁ +
        (1 / 2) * ∑ i : Fin 5, (F₀ i * q₀ i + F₁ i * q₁ i) := by
  simp only [diskDiscreteLagrangianPanel_def, diskKineticEnergy_def, diskPotentialEnergy_def,
    midpointDiscretization_fst, midpointDiscretization_snd, midpointActionDiscretization_apply,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  rw [show (2 : ℝ)⁻¹ * (q₀ 2 + q₁ 2) = (q₀ 2 + q₁ 2) / 2 by ring]; ring
/-- Discrete time-reversal symmetry of `diskDiscreteLagrangianPanel`. -/
theorem diskDiscreteLagrangianPanel_symm (F₀ F₁ q₀ q₁ : Fin 5 → ℝ) (z₀ z₁ : ℝ) :
    diskDiscreteLagrangianPanel m R IA IT g α (-h) F₁ F₀ q₁ q₀ z₁ z₀ =
      diskDiscreteLagrangianPanel m R IA IT g α h F₀ F₁ q₀ q₁ z₀ z₁ := by
  simp only [diskDiscreteLagrangianPanel_def, Fin.sum_univ_five, div_neg, add_comm (q₁ 2) (q₀ 2)]
  ring
/-- Joint $C^\infty$ smoothness of `diskDiscreteLagrangianPanel` in `(q₀, q₁, z₀, z₁)`. -/
theorem contDiff_diskDiscreteLagrangianPanel (F₀ F₁ : Fin 5 → ℝ) :
    ContDiff ℝ ∞ (fun t : (Fin 5 → ℝ) × (Fin 5 → ℝ) × ℝ × ℝ ↦
      diskDiscreteLagrangianPanel m R IA IT g α h F₀ F₁ t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  simp only [diskDiscreteLagrangianPanel_def]; fun_prop
/-- Strict Fréchet differentiability of `diskDiscreteLagrangianPanel` at `(q₀, q₁, z₀, z₁)`. -/
theorem hasStrictFDerivAt_diskDiscreteLagrangianPanel (F₀ F₁ q₀ q₁ : Fin 5 → ℝ) (z₀ z₁ : ℝ) :
    ∃ L' : ((Fin 5 → ℝ) × (Fin 5 → ℝ) × ℝ × ℝ) →L[ℝ] ℝ,
      HasStrictFDerivAt (fun t : (Fin 5 → ℝ) × (Fin 5 → ℝ) × ℝ × ℝ ↦
        diskDiscreteLagrangianPanel m R IA IT g α h F₀ F₁ t.1 t.2.1 t.2.2.1 t.2.2.2) L'
        (q₀, q₁, z₀, z₁) :=
  ⟨_, (contDiff_diskDiscreteLagrangianPanel m R IA IT g α h F₀ F₁).contDiffAt
    |>.hasStrictFDerivAt_fderiv (by simp)⟩
/-- Strict Fréchet differentiability of `diskDiscreteLagrangian` at `(q₀, q₁, z₀, z₁)`. -/
theorem hasStrictFDerivAt_diskDiscreteLagrangian (F q₀ q₁ : Fin 5 → ℝ) (z₀ z₁ : ℝ) :
    ∃ L' : ((Fin 5 → ℝ) × (Fin 5 → ℝ) × ℝ × ℝ) →L[ℝ] ℝ,
      HasStrictFDerivAt (fun t : (Fin 5 → ℝ) × (Fin 5 → ℝ) × ℝ × ℝ ↦
        diskDiscreteLagrangian m R IA IT g α h F t.1 t.2.1 t.2.2.1 t.2.2.2) L' (q₀, q₁, z₀, z₁) :=
  hasStrictFDerivAt_diskDiscreteLagrangianPanel m R IA IT g α h F F q₀ q₁ z₀ z₁
private lemma deriv_quad_scalar {f : ℝ → ℝ} (x₀ a b c : ℝ)
    (hf : ∀ x, f x = a * x ^ 2 + b * x + c) : deriv f x₀ = 2 * a * x₀ + b := by
  have hx := hasDerivAt_id' x₀; rw [funext hf]
  exact HasDerivAt.deriv (by convert (((hx.fun_pow 2).const_mul a).add
    (hx.const_mul b)).add_const c using 1; ring)
private lemma sin_sum_div_two (a b : ℝ) :
    Real.sin (a + b) / 2 = Real.sin ((a + b) / 2) * Real.cos ((a + b) / 2) := by
  conv_lhs => rw [show a + b = 2 * ((a + b) / 2) by ring, Real.sin_two_mul]
  ring
private lemma discreteHerglotzD1_diskPanel_single (F₀ F₁ q₀ q₁ : Fin 5 → ℝ) (z₀ z₁ : ℝ)
    (i : Fin 5) :
    discreteHerglotzD1 (diskDiscreteLagrangianPanel m R IA IT g α h F₀ F₁) q₀ q₁ z₀ z₁
        (Pi.single i 1) = diskDiscreteD1Vec m R IA IT g h F₀ q₀ q₁ i := by
  let Ld0 := diskDiscreteLagrangianPanel m R IA IT g α h F₀ F₁
  have hdiff := (hasStrictFDerivAt_diskDiscreteLagrangianPanel m R IA IT g α h F₀ F₁
    q₀ q₁ z₀ z₁).choose_spec.hasFDerivAt.differentiableAt
  have hquad (k : Fin 5) (a b : ℝ) (hf : ∀ x, Ld0 (Function.update q₀ k x) q₁ z₀ z₁ =
      a * x ^ 2 + b * x + Ld0 (Function.update q₀ k 0) q₁ z₀ z₁) :
      deriv (fun x ↦ Ld0 (Function.update q₀ k x) q₁ z₀ z₁) (q₀ k) = 2 * a * q₀ k + b :=
    deriv_quad_scalar (q₀ k) a b _ hf
  rw [discreteHerglotzD1_single i hdiff]; revert i; rw [forall_fin5']; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hquad 0 ((1 / 2) * m / h ^ 2) (-m * q₁ 0 / h ^ 2 + F₀ 0 / 2) fun x ↦ by
      simp only [Ld0, diskDiscreteLagrangianPanel_def, Fin.sum_univ_five]; dsimp [Function.update]
      ring).trans (by dsimp [diskDiscreteD1Vec]; ring)
  · exact (hquad 1 ((1 / 2) * m / h ^ 2) (-m * q₁ 1 / h ^ 2 + F₀ 1 / 2) fun x ↦ by
      simp only [Ld0, diskDiscreteLagrangianPanel_def, Fin.sum_univ_five]; dsimp [Function.update]
      ring).trans (by dsimp [diskDiscreteD1Vec]; ring)
  · have hmid : HasDerivAt (fun x : ℝ ↦ (x + q₁ 2) / 2) (1 / 2) (q₀ 2) := by
      convert ((hasDerivAt_id' (q₀ 2)).add_const (q₁ 2)).div_const 2 using 1
    have hdθ : HasDerivAt (fun x : ℝ ↦ (q₁ 2 - x) / h) (-1 / h) (q₀ 2) := by
      convert ((hasDerivAt_id' (q₀ 2)).const_sub (q₁ 2)).div_const h using 1
    have hs := hmid.sin; have hc := hmid.cos
    let C := (1 / 2) * m * (((q₁ 0 - q₀ 0) / h) ^ 2 + ((q₁ 1 - q₀ 1) / h) ^ 2) -
      α * ((z₀ + z₁) / 2) + (1 / 2) * (F₀ 0 * q₀ 0 + F₁ 0 * q₁ 0 + F₀ 1 * q₀ 1 + F₁ 1 * q₁ 1 +
        F₁ 2 * q₁ 2 + F₀ 3 * q₀ 3 + F₁ 3 * q₁ 3 + F₀ 4 * q₀ 4 + F₁ 4 * q₁ 4)
    exact HasDerivAt.deriv (by
      convert (((((hs.fun_pow 2).mul (hdθ.fun_pow 2)).const_mul ((1 / 2) * m * R ^ 2)).add
        ((((hs.const_mul ((q₁ 3 - q₀ 3) / h)).const_sub ((q₁ 4 - q₀ 4) / h)).fun_pow 2).const_mul
          ((1 / 2) * IA))).add (((hdθ.fun_pow 2).add ((hc.fun_pow 2).const_mul
            (((q₁ 3 - q₀ 3) / h) ^ 2))).const_mul ((1 / 2) * IT)) |>.sub
        (((Real.hasDerivAt_cos (q₀ 2)).add_const (Real.cos (q₁ 2))).const_mul
          ((1 / 2) * m * g * R)) |>.add
        ((hasDerivAt_id' (q₀ 2)).const_mul (F₀ 2 / 2))).add_const C using 1
      · funext x; simp only [diskDiscreteLagrangianPanel_def, Fin.sum_univ_five]
        dsimp [Function.update, C]; ring
      · dsimp [diskDiscreteD1Vec]; rw [sin_sum_div_two]; ring)
  · exact (hquad 3 ((1 / 2) * (IA * Real.sin ((q₀ 2 + q₁ 2) / 2) ^ 2 +
        IT * Real.cos ((q₀ 2 + q₁ 2) / 2) ^ 2) / h ^ 2) (F₀ 3 / 2 -
        IT * Real.cos ((q₀ 2 + q₁ 2) / 2) ^ 2 * q₁ 3 / h ^ 2 - IA * Real.sin ((q₀ 2 + q₁ 2) / 2) *
          ((q₀ 4 - q₁ 4) / h ^ 2 + Real.sin ((q₀ 2 + q₁ 2) / 2) * q₁ 3 / h ^ 2)) fun x ↦ by
      simp only [Ld0, diskDiscreteLagrangianPanel_def, Fin.sum_univ_five]; dsimp [Function.update]
      ring).trans (by dsimp [diskDiscreteD1Vec]; ring)
  · exact (hquad 4 ((1 / 2) * IA / h ^ 2)
      (F₀ 4 / 2 - IA * q₁ 4 / h ^ 2 - IA * Real.sin ((q₀ 2 + q₁ 2) / 2) * (q₀ 3 - q₁ 3) / h ^ 2)
      fun x ↦ by simp only [Ld0, diskDiscreteLagrangianPanel_def, Fin.sum_univ_five]
                 dsimp [Function.update]; ring).trans (by dsimp [diskDiscreteD1Vec]; ring)
private lemma discreteHerglotzD2_diskPanel_single (F₀ F₁ q₀ q₁ : Fin 5 → ℝ) (z₀ z₁ : ℝ)
    (i : Fin 5) :
    discreteHerglotzD2 (diskDiscreteLagrangianPanel m R IA IT g α h F₀ F₁) q₀ q₁ z₀ z₁
        (Pi.single i 1) = diskDiscreteD2Vec m R IA IT g h F₁ q₀ q₁ i := by
  have hfun : (fun y ↦ diskDiscreteLagrangianPanel m R IA IT g α h F₀ F₁ q₀ y z₀ z₁) =
      fun y ↦ diskDiscreteLagrangianPanel m R IA IT g α (-h) F₁ F₀ y q₀ z₁ z₀ :=
    funext fun y ↦ (diskDiscreteLagrangianPanel_symm m R IA IT g α h F₀ F₁ q₀ y z₀ z₁).symm
  rw [discreteHerglotzD2_apply, hfun, ← discreteHerglotzD1_apply,
    discreteHerglotzD1_diskPanel_single]; revert i; rw [forall_fin5']
  dsimp [diskDiscreteD1Vec, diskDiscreteD2Vec]; rw [add_comm (q₁ 2) (q₀ 2)]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩
/-- Exact first-slot Fréchet derivative `D₁` of `diskDiscreteLagrangianPanel`. -/
theorem discreteHerglotzD1_diskDiscreteLagrangianPanel (F₀ F₁ q₀ q₁ : Fin 5 → ℝ) (z₀ z₁ : ℝ)
    (v : Fin 5 → ℝ) :
    discreteHerglotzD1 (diskDiscreteLagrangianPanel m R IA IT g α h F₀ F₁) q₀ q₁ z₀ z₁ v =
      ∑ i : Fin 5, diskDiscreteD1Vec m R IA IT g h F₀ q₀ q₁ i * v i := by
  rw [strongDual_fin5_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [discreteHerglotzD1_diskPanel_single]
/-- Exact second-slot Fréchet derivative `D₂` of `diskDiscreteLagrangianPanel`. -/
theorem discreteHerglotzD2_diskDiscreteLagrangianPanel (F₀ F₁ q₀ q₁ : Fin 5 → ℝ) (z₀ z₁ : ℝ)
    (v : Fin 5 → ℝ) :
    discreteHerglotzD2 (diskDiscreteLagrangianPanel m R IA IT g α h F₀ F₁) q₀ q₁ z₀ z₁ v =
      ∑ i : Fin 5, diskDiscreteD2Vec m R IA IT g h F₁ q₀ q₁ i * v i := by
  rw [strongDual_fin5_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [discreteHerglotzD2_diskPanel_single]
/-- Exact first action partial derivative `∂₃ = -α / 2` of `diskDiscreteLagrangianPanel`. -/
@[simp, grind =] theorem discreteHerglotzD3_diskDiscreteLagrangianPanel (F₀ F₁ q₀ q₁ : Fin 5 → ℝ)
    (z₀ z₁ : ℝ) :
    discreteHerglotzD3 (diskDiscreteLagrangianPanel m R IA IT g α h F₀ F₁) q₀ q₁ z₀ z₁ =
      -α / 2 := by
  rw [discreteHerglotzD3_def]; exact (deriv_quad_scalar z₀ 0 (-α / 2)
    (diskDiscreteLagrangianPanel m R IA IT g α h F₀ F₁ q₀ q₁ 0 z₁) fun w ↦ by
      simp only [diskDiscreteLagrangianPanel_def]; ring).trans (by ring)
/-- Exact second action partial derivative `∂₄ = -α / 2` of `diskDiscreteLagrangianPanel`. -/
@[simp, grind =] theorem discreteHerglotzD4_diskDiscreteLagrangianPanel (F₀ F₁ q₀ q₁ : Fin 5 → ℝ)
    (z₀ z₁ : ℝ) :
    discreteHerglotzD4 (diskDiscreteLagrangianPanel m R IA IT g α h F₀ F₁) q₀ q₁ z₀ z₁ =
      -α / 2 := by
  rw [discreteHerglotzD4_def]; exact (deriv_quad_scalar z₁ 0 (-α / 2)
    (diskDiscreteLagrangianPanel m R IA IT g α h F₀ F₁ q₀ q₁ z₀ 0) fun w ↦ by
      simp only [diskDiscreteLagrangianPanel_def]; ring).trans (by ring)
/-- Exact first-slot Fréchet derivative `D₁` of `diskDiscreteLagrangian`. -/
theorem discreteHerglotzD1_diskDiscreteLagrangian (F q₀ q₁ : Fin 5 → ℝ) (z₀ z₁ : ℝ)
    (v : Fin 5 → ℝ) :
    discreteHerglotzD1 (diskDiscreteLagrangian m R IA IT g α h F) q₀ q₁ z₀ z₁ v =
      ∑ i : Fin 5, diskDiscreteD1Vec m R IA IT g h F q₀ q₁ i * v i :=
  discreteHerglotzD1_diskDiscreteLagrangianPanel m R IA IT g α h F F q₀ q₁ z₀ z₁ v
/-- Exact second-slot Fréchet derivative `D₂` of `diskDiscreteLagrangian`. -/
theorem discreteHerglotzD2_diskDiscreteLagrangian (F q₀ q₁ : Fin 5 → ℝ) (z₀ z₁ : ℝ)
    (v : Fin 5 → ℝ) :
    discreteHerglotzD2 (diskDiscreteLagrangian m R IA IT g α h F) q₀ q₁ z₀ z₁ v =
      ∑ i : Fin 5, diskDiscreteD2Vec m R IA IT g h F q₀ q₁ i * v i :=
  discreteHerglotzD2_diskDiscreteLagrangianPanel m R IA IT g α h F F q₀ q₁ z₀ z₁ v
/-- Exact first action partial derivative `∂₃ = -α / 2` of `diskDiscreteLagrangian`. -/
@[simp, grind =] theorem discreteHerglotzD3_diskDiscreteLagrangian (F q₀ q₁ : Fin 5 → ℝ)
    (z₀ z₁ : ℝ) :
    discreteHerglotzD3 (diskDiscreteLagrangian m R IA IT g α h F) q₀ q₁ z₀ z₁ = -α / 2 :=
  discreteHerglotzD3_diskDiscreteLagrangianPanel m R IA IT g α h F F q₀ q₁ z₀ z₁
/-- Exact second action partial derivative `∂₄ = -α / 2` of `diskDiscreteLagrangian`. -/
@[simp, grind =] theorem discreteHerglotzD4_diskDiscreteLagrangian (F q₀ q₁ : Fin 5 → ℝ)
    (z₀ z₁ : ℝ) :
    discreteHerglotzD4 (diskDiscreteLagrangian m R IA IT g α h F) q₀ q₁ z₀ z₁ = -α / 2 :=
  discreteHerglotzD4_diskDiscreteLagrangianPanel m R IA IT g α h F F q₀ q₁ z₀ z₁
end DiscreteLagrangian

/-! ### 2. Verbatim Appendix A Equations and Midpoint Non-Slipping Equivalence -/

section AppendixEquations
/-- First discrete integrator equation (spin balance along `diskKerPsi`). -/
def diskAppendixEq1 (m R IA α h : ℝ) (Fj qPrev qCurr qNext : Fin 5 → ℝ) : Prop :=
  R * Real.cos (qCurr 3) * (Fj 0 / 2 - 1 / (α * h / 2 + 1) *
        (Fj 0 / 2 - m * (qPrev 0 - qCurr 0) / h ^ 2) * (α * h / 2 - 1) +
      m * (qCurr 0 - qNext 0) / h ^ 2) +
    R * Real.sin (qCurr 3) * (Fj 1 / 2 - 1 / (α * h / 2 + 1) *
        (Fj 1 / 2 - m * (qPrev 1 - qCurr 1) / h ^ 2) * (α * h / 2 - 1) +
      m * (qCurr 1 - qNext 1) / h ^ 2) -
    1 / (α * h / 2 + 1) * (α * h / 2 - 1) * (Fj 4 / 2 - 1 / h * IA * ((qPrev 4 - qCurr 4) / h -
        Real.sin ((qPrev 2 + qCurr 2) / 2) * ((qPrev 3 - qCurr 3) / h))) +
    1 / h * IA * ((qCurr 4 - qNext 4) / h -
      Real.sin ((qCurr 2 + qNext 2) / 2) * ((qCurr 3 - qNext 3) / h)) + Fj 4 / 2 = 0
/-- Second discrete integrator equation (first midpoint non-slipping constraint). -/
def diskAppendixEq2 (R h : ℝ) (q₀ q₁ : Fin 5 → ℝ) : Prop :=
  R * Real.cos ((q₀ 3 + q₁ 3) / 2) * ((q₀ 4 - q₁ 4) / h) - (q₀ 0 - q₁ 0) / h -
    R * Real.cos ((q₀ 3 + q₁ 3) / 2) * Real.sin ((q₀ 2 + q₁ 2) / 2) * ((q₀ 3 - q₁ 3) / h) -
    R * Real.cos ((q₀ 2 + q₁ 2) / 2) * Real.sin ((q₀ 3 + q₁ 3) / 2) * ((q₀ 2 - q₁ 2) / h) = 0
/-- Third discrete integrator equation (second midpoint non-slipping constraint). -/
def diskAppendixEq3 (R h : ℝ) (q₀ q₁ : Fin 5 → ℝ) : Prop :=
  R * Real.sin ((q₀ 3 + q₁ 3) / 2) * ((q₀ 4 - q₁ 4) / h) - (q₀ 1 - q₁ 1) / h -
    R * Real.sin ((q₀ 3 + q₁ 3) / 2) * Real.sin ((q₀ 2 + q₁ 2) / 2) * ((q₀ 3 - q₁ 3) / h) +
    R * Real.cos ((q₀ 3 + q₁ 3) / 2) * Real.cos ((q₀ 2 + q₁ 2) / 2) * ((q₀ 2 - q₁ 2) / h) = 0
/-- Fourth discrete integrator equation (inclination balance along `diskKerTheta`). -/
def diskAppendixEq4 (m R IA IT g α h : ℝ) (Fj qPrev qCurr qNext : Fin 5 → ℝ) : Prop :=
  Fj 2 / m + IT / m * (2 * (qCurr 2 - qNext 2) / h ^ 2 -
      Real.sin (qCurr 2 + qNext 2) / 2 * ((qCurr 3 - qNext 3) ^ 2 / h ^ 2)) + R * g *
    Real.sin (qCurr 2) + R ^ 2 * (Real.sin ((qCurr 2 + qNext 2) / 2) ^ 2 *
      (2 * (qCurr 2 - qNext 2) / h ^ 2) + Real.sin (qCurr 2 + qNext 2) / 2 *
        ((qCurr 2 - qNext 2) ^ 2 / h ^ 2)) + (α * h - 2) / (α * h + 2) *
      (IT / m * (2 * (qPrev 2 - qCurr 2) / h ^ 2 + Real.sin (qPrev 2 + qCurr 2) / 2 *
          ((qPrev 3 - qCurr 3) ^ 2 / h ^ 2)) - Fj 2 / m - R * g * Real.sin (qCurr 2) +
        R ^ 2 * (Real.sin ((qPrev 2 + qCurr 2) / 2) ^ 2 * (2 * (qPrev 2 - qCurr 2) / h ^ 2) -
          Real.sin (qPrev 2 + qCurr 2) / 2 * ((qPrev 2 - qCurr 2) ^ 2 / h ^ 2)) +
        IA * (qPrev 3 - qCurr 3) / m * Real.cos ((qPrev 2 + qCurr 2) / 2) *
          ((qPrev 4 - qCurr 4) / h ^ 2 -
            Real.sin ((qPrev 2 + qCurr 2) / 2) * ((qPrev 3 - qCurr 3) / h ^ 2))) +
    2 * R * Real.cos (qCurr 3) * Real.cos (qCurr 2) * (Fj 1 / (2 * m) - (α * h - 2) / (α * h + 2) *
        (Fj 1 / (2 * m) - (qPrev 1 - qCurr 1) / h ^ 2) + (qCurr 1 - qNext 1) / h ^ 2) -
    2 * R * Real.cos (qCurr 2) * Real.sin (qCurr 3) * (Fj 0 / (2 * m) - (α * h - 2) / (α * h + 2) *
        (Fj 0 / (2 * m) - (qPrev 0 - qCurr 0) / h ^ 2) + (qCurr 0 - qNext 0) / h ^ 2) -
    IA * (qCurr 3 - qNext 3) / m * Real.cos ((qCurr 2 + qNext 2) / 2) *
      ((qCurr 4 - qNext 4) / h ^ 2 -
        Real.sin ((qCurr 2 + qNext 2) / 2) * ((qCurr 3 - qNext 3) / h ^ 2)) = 0
/-- Fifth discrete integrator equation (precession balance along `diskKerPhi`). -/
def diskAppendixEq5 (m R IA IT α h : ℝ) (Fj qPrev qCurr qNext : Fin 5 → ℝ) : Prop :=
  Fj 3 / 2 + IT * Real.cos ((qCurr 2 + qNext 2) / 2) ^ 2 * ((qCurr 3 - qNext 3) / h ^ 2) -
    (α * h - 2) / (α * h + 2) * (Fj 3 / 2 -
      IT * Real.cos ((qPrev 2 + qCurr 2) / 2) ^ 2 * ((qPrev 3 - qCurr 3) / h ^ 2) +
      IA * Real.sin ((qPrev 2 + qCurr 2) / 2) * ((qPrev 4 - qCurr 4) / h ^ 2 -
        Real.sin ((qPrev 2 + qCurr 2) / 2) * ((qPrev 3 - qCurr 3) / h ^ 2))) -
    R * Real.cos (qCurr 3) * Real.sin (qCurr 2) * (Fj 0 / 2 - (α * h - 2) / (α * h + 2) *
        (Fj 0 / 2 - m * (qPrev 0 - qCurr 0) / h ^ 2) + m * (qCurr 0 - qNext 0) / h ^ 2) -
    R * Real.sin (qCurr 3) * Real.sin (qCurr 2) * (Fj 1 / 2 - (α * h - 2) / (α * h + 2) *
        (Fj 1 / 2 - m * (qPrev 1 - qCurr 1) / h ^ 2) + m * (qCurr 1 - qNext 1) / h ^ 2) -
    IA * Real.sin ((qCurr 2 + qNext 2) / 2) * ((qCurr 4 - qNext 4) / h ^ 2 -
      Real.sin ((qCurr 2 + qNext 2) / 2) * ((qCurr 3 - qNext 3) / h ^ 2)) = 0
/-- Full multiplier-eliminated discrete contact integrator system for the falling rolling disk. -/
def IsFallingDiskAppendixIntegrator (m R IA IT g α h : ℝ) {N : ℕ}
    (F q : Fin (N + 1) → Fin 5 → ℝ) : Prop :=
  (∀ j : Fin N, diskAppendixEq2 R h (q j.castSucc) (q j.succ) ∧
      diskAppendixEq3 R h (q j.castSucc) (q j.succ)) ∧
    ∀ (j : Fin N) (hj : j.1 + 1 < N),
      diskAppendixEq1 m R IA α h (F j.succ) (q j.castSucc) (q j.succ) (q ⟨j.1 + 2, by omega⟩) ∧
        diskAppendixEq4 m R IA IT g α h (F j.succ) (q j.castSucc) (q j.succ)
          (q ⟨j.1 + 2, by omega⟩) ∧
        diskAppendixEq5 m R IA IT α h (F j.succ) (q j.castSucc) (q j.succ) (q ⟨j.1 + 2, by omega⟩)
@[simp, grind =] lemma isFallingDiskAppendixIntegrator_iff {m R IA IT g α h : ℝ} {N : ℕ}
    {F q : Fin (N + 1) → Fin 5 → ℝ} :
    IsFallingDiskAppendixIntegrator m R IA IT g α h F q ↔
      (∀ j : Fin N, diskAppendixEq2 R h (q j.castSucc) (q j.succ) ∧
          diskAppendixEq3 R h (q j.castSucc) (q j.succ)) ∧
        ∀ (j : Fin N) (hj : j.1 + 1 < N),
          diskAppendixEq1 m R IA α h (F j.succ) (q j.castSucc) (q j.succ) (q ⟨j.1 + 2, by omega⟩) ∧
            diskAppendixEq4 m R IA IT g α h (F j.succ) (q j.castSucc) (q j.succ)
              (q ⟨j.1 + 2, by omega⟩) ∧
            diskAppendixEq5 m R IA IT α h (F j.succ) (q j.castSucc) (q j.succ)
              (q ⟨j.1 + 2, by omega⟩) := Iff.rfl
private lemma eq_zero_iff_of_mul_eq {a b h : ℝ} (hh : h ≠ 0) (hab : h * a = h * b) :
    a = 0 ↔ b = 0 := by rw [← mul_eq_zero_iff_left hh, hab, mul_eq_zero_iff_left hh]
/-- Equivalence between `diskAppendixEq2 ∧ diskAppendixEq3` and vanishing of `discreteConstraintMap`
for `diskConstraintMatrix R` and `midpointDiscretization h` when `h ≠ 0`. -/
theorem diskAppendixEq2_and_eq3_iff (R : ℝ) {h : ℝ} (hh : h ≠ 0) (q₀ q₁ : Fin 5 → ℝ) :
    (diskAppendixEq2 R h q₀ q₁ ∧ diskAppendixEq3 R h q₀ q₁) ↔
      discreteConstraintMap (diskConstraintMatrix R) 0 (midpointDiscretization h) q₀ q₁ = 0 := by
  dsimp only [diskAppendixEq2, diskAppendixEq3]; rw [funext_iff, Fin.forall_fin_two]
  simp only [discreteConstraintMap_apply, Pi.zero_apply, add_zero, midpointDiscretization_fst,
    midpointDiscretization_snd, mulVec_diskConstraintMatrix_zero, mulVec_diskConstraintMatrix_one,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  have h2a : (2 : ℝ)⁻¹ * (q₀ 2 + q₁ 2) = (q₀ 2 + q₁ 2) / 2 := by ring
  have h2b : (2 : ℝ)⁻¹ * (q₀ 3 + q₁ 3) = (q₀ 3 + q₁ 3) / 2 := by ring
  refine and_congr (eq_zero_iff_of_mul_eq hh ?_) (eq_zero_iff_of_mul_eq hh ?_) <;>
    (rw [h2a, h2b]; ring)
end AppendixEquations

/-! ### 3. Multiplier Elimination and Constrained Discrete Herglotz Equivalences -/

section VariationalEquivalence
/-- Panel-indexed falling-disk discrete contact Lagrangian for time-dependent nodal force `F`. -/
noncomputable def diskPanelLagrangian (m R IA IT g α h : ℝ) {N : ℕ}
    (F : Fin (N + 1) → Fin 5 → ℝ) (j : Fin N) : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ → ℝ → ℝ :=
  diskDiscreteLagrangianPanel m R IA IT g α h (F j.castSucc) (F j.succ)
lemma diskPanelLagrangian_def (m R IA IT g α h : ℝ) {N : ℕ} (F : Fin (N + 1) → Fin 5 → ℝ)
    (j : Fin N) : diskPanelLagrangian m R IA IT g α h F j =
      diskDiscreteLagrangianPanel m R IA IT g α h (F j.castSucc) (F j.succ) := rfl
/-- Panel-indexed discrete Herglotz action evolution for nonautonomous discrete Lagrangians. -/
def IsPanelDiscreteHerglotzAction {E : Type*} {N : ℕ} (Ld : Fin N → E → E → ℝ → ℝ → ℝ) (h : ℝ)
    (q : Fin (N + 1) → E) (z : Fin (N + 1) → ℝ) : Prop := ∀ j : Fin N,
  z j.succ - z j.castSucc = h * Ld j (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ)
@[simp, grind =] lemma isPanelDiscreteHerglotzAction_iff {E : Type*} {N : ℕ}
    {Ld : Fin N → E → E → ℝ → ℝ → ℝ} {h : ℝ} {q : Fin (N + 1) → E} {z : Fin (N + 1) → ℝ} :
    IsPanelDiscreteHerglotzAction Ld h q z ↔ ∀ j : Fin N,
      z j.succ - z j.castSucc = h * Ld j (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) :=
  Iff.rfl
/-- Panel-indexed constrained discrete Herglotz Euler–Lagrange equations on `Fin n → ℝ`. -/
def IsPanelConstrainedDiscreteHerglotzEL {m n N : ℕ}
    (Ld : Fin N → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ → ℝ) (h : ℝ)
    (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) (b : (Fin n → ℝ) → (Fin m → ℝ))
    (Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ))
    (q : Fin (N + 1) → Fin n → ℝ) (z : Fin (N + 1) → ℝ) : Prop :=
  (∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
    ∀ (j : Fin N) (hj : j.1 + 1 < N), let j1 : Fin N := ⟨j.1 + 1, hj⟩; ∃ lam : Fin m → ℝ, ∀ i,
      (discreteHerglotzD1 (Ld j1) (q j1.castSucc) (q j1.succ) (z j1.castSucc) (z j1.succ) +
        ((1 + h * discreteHerglotzD3 (Ld j1) (q j1.castSucc) (q j1.succ)
            (z j1.castSucc) (z j1.succ)) / (1 - h * discreteHerglotzD4 (Ld j) (q j.castSucc)
              (q j.succ) (z j.castSucc) (z j.succ))) •
          discreteHerglotzD2 (Ld j) (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ))
        (Pi.single i 1) = (A (q j.succ))ᵀ.mulVec lam i
@[simp, grind =] lemma isPanelConstrainedDiscreteHerglotzEL_iff {m n N : ℕ}
    {Ld : Fin N → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ → ℝ} {h : ℝ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {b : (Fin n → ℝ) → (Fin m → ℝ)}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {q : Fin (N + 1) → Fin n → ℝ} {z : Fin (N + 1) → ℝ} :
    IsPanelConstrainedDiscreteHerglotzEL Ld h A b Ψ₁ q z ↔
      (∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
        ∀ (j : Fin N) (hj : j.1 + 1 < N), let j1 : Fin N := ⟨j.1 + 1, hj⟩; ∃ lam : Fin m → ℝ, ∀ i,
          (discreteHerglotzD1 (Ld j1) (q j1.castSucc) (q j1.succ) (z j1.castSucc) (z j1.succ) +
            ((1 + h * discreteHerglotzD3 (Ld j1) (q j1.castSucc) (q j1.succ)
                (z j1.castSucc) (z j1.succ)) / (1 - h * discreteHerglotzD4 (Ld j) (q j.castSucc)
                  (q j.succ) (z j.castSucc) (z j.succ))) •
              discreteHerglotzD2 (Ld j) (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ))
            (Pi.single i 1) = (A (q j.succ))ᵀ.mulVec lam i := Iff.rfl

variable {m R IA IT g α h : ℝ}
private noncomputable def diskNodalCovector (m R IA IT g α h : ℝ)
    (Fj qPrev qCurr qNext : Fin 5 → ℝ) : Fin 5 → ℝ := fun i ↦
  diskDiscreteD1Vec m R IA IT g h Fj qCurr qNext i +
    ((1 + h * (-α / 2)) / (1 - h * (-α / 2))) * diskDiscreteD2Vec m R IA IT g h Fj qPrev qCurr i
private lemma damping_factor_eq (hαp : α * h + 2 ≠ 0) :
    (1 + h * (-α / 2)) / (1 - h * (-α / 2)) = -((α * h - 2) / (α * h + 2)) := by
  rw [div_eq_iff (fun heq ↦ hαp (by linarith)), ← neg_div, eq_comm, div_mul_eq_mul_div,
    div_eq_iff hαp]; ring
private lemma damping_factor_half_eq (hαp : α * h + 2 ≠ 0) :
    1 / (α * h / 2 + 1) * (α * h / 2 - 1) = (α * h - 2) / (α * h + 2) := by
  rw [one_div_mul_eq_div, div_eq_div_iff (fun heq ↦ hαp (by linarith)) hαp]; ring
private lemma nodal_pairing_iff_appendix (hm : m ≠ 0) (hh : h ≠ 0) (hαp : α * h + 2 ≠ 0)
    (Fj qPrev qCurr qNext : Fin 5 → ℝ) :
    (∃ lam : Fin 2 → ℝ, ∀ i : Fin 5, diskNodalCovector m R IA IT g α h Fj qPrev qCurr qNext i =
        (diskConstraintMatrix R qCurr)ᵀ.mulVec lam i) ↔
      diskAppendixEq1 m R IA α h Fj qPrev qCurr qNext ∧
        diskAppendixEq4 m R IA IT g α h Fj qPrev qCurr qNext ∧
        diskAppendixEq5 m R IA IT α h Fj qPrev qCurr qNext := by
  rw [(exists_congr fun _ ↦ funext_iff).symm, diskKerBasis_iff]
  have hdamp := damping_factor_eq hαp; have hhalf := damping_factor_half_eq hαp
  have hhalf_mid (x : ℝ) : 1 / (α * h / 2 + 1) * x * (α * h / 2 - 1) =
      (α * h - 2) / (α * h + 2) * x := by rw [mul_right_comm, hhalf]
  have hdivh (a b s : ℝ) :
      1 / h * IA * (a / h - s * (b / h)) = IA * (a / h ^ 2 - s * (b / h ^ 2)) := by field_simp
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [diskAppendixEq1, Fin.sum_univ_five, diskNodalCovector, hdamp, hhalf_mid, hhalf,
      hdivh]
    dsimp [diskDiscreteD1Vec, diskDiscreteD2Vec, diskKerPsi_def]
    exact iff_of_eq (congrArg (· = 0) (by ring))
  · dsimp only [diskAppendixEq4]
    rw [← mul_eq_zero_iff_left (div_ne_zero two_ne_zero hm : (2 : ℝ) / m ≠ 0)]
    simp only [Fin.sum_univ_five, diskNodalCovector, hdamp]
    dsimp [diskDiscreteD1Vec, diskDiscreteD2Vec, diskKerTheta_def]
    exact iff_of_eq (congrArg (· = 0) (by
      generalize (α * h - 2) / (α * h + 2) = c
      field_simp [hm]; ring))
  · simp only [diskAppendixEq5, Fin.sum_univ_five, diskNodalCovector, hdamp]
    dsimp [diskDiscreteD1Vec, diskDiscreteD2Vec, diskKerPhi_def]
    exact iff_of_eq (congrArg (· = 0) (by ring))
/-- Nonautonomous Euler–Lagrange equivalence between `IsPanelConstrainedDiscreteHerglotzEL` for
`diskPanelLagrangian` and `IsFallingDiskAppendixIntegrator`. -/
theorem isPanelConstrainedDiscreteHerglotzEL_fallingDisk_iff (hm : m ≠ 0) (hh : h ≠ 0)
    (hαp : α * h + 2 ≠ 0) {N : ℕ} (F q : Fin (N + 1) → Fin 5 → ℝ) (z : Fin (N + 1) → ℝ) :
    IsPanelConstrainedDiscreteHerglotzEL (diskPanelLagrangian m R IA IT g α h F) h
        (diskConstraintMatrix R) 0 (midpointDiscretization h) q z ↔
      IsFallingDiskAppendixIntegrator m R IA IT g α h F q := by
  rw [isPanelConstrainedDiscreteHerglotzEL_iff, isFallingDiskAppendixIntegrator_iff]
  refine and_congr (forall_congr' fun j ↦ (diskAppendixEq2_and_eq3_iff R hh _ _).symm)
    (forall₂_congr fun j hj ↦ (exists_congr fun lam ↦ forall_congr' fun i ↦ ?_).trans
      (nodal_pairing_iff_appendix hm hh hαp (F j.succ) (q j.castSucc) (q j.succ)
        (q ⟨j.1 + 2, by omega⟩)))
  simp only [diskPanelLagrangian_def, add_apply, smul_apply, smul_eq_mul,
    discreteHerglotzD1_diskPanel_single, discreteHerglotzD2_diskPanel_single,
    discreteHerglotzD3_diskDiscreteLagrangianPanel, discreteHerglotzD4_diskDiscreteLagrangianPanel,
    show (⟨j.1 + 1, hj⟩ : Fin N).castSucc = j.succ from Fin.ext rfl]; rfl
/-- Autonomous Euler–Lagrange equivalence between `IsConstrainedDiscreteHerglotzEL` for
`diskDiscreteLagrangian` and `IsFallingDiskAppendixIntegrator` under constant force `F`. -/
theorem isConstrainedDiscreteHerglotzEL_fallingDisk_iff (hm : m ≠ 0) (hh : h ≠ 0)
    (hαp : α * h + 2 ≠ 0) {N : ℕ} (F : Fin 5 → ℝ) (q : Fin (N + 1) → Fin 5 → ℝ)
    (z : Fin (N + 1) → ℝ) :
    IsConstrainedDiscreteHerglotzEL (diskDiscreteLagrangian m R IA IT g α h F) h
        (diskConstraintMatrix R) 0 (midpointDiscretization h) q z ↔
      IsFallingDiskAppendixIntegrator m R IA IT g α h (fun _ ↦ F) q :=
  isPanelConstrainedDiscreteHerglotzEL_fallingDisk_iff hm hh hαp (fun _ ↦ F) q z
/-- Autonomous terminal constrained discrete Herglotz variational principle for the falling disk. -/
theorem isConstrainedDiscreteHerglotzStationary_fallingDisk_iff (hm : m ≠ 0) (hh : h ≠ 0)
    (hαp : α * h + 2 ≠ 0) (hαm : α * h - 2 ≠ 0) {N : ℕ} (F : Fin 5 → ℝ)
    {q : Fin (N + 1) → Fin 5 → ℝ} {z : Fin (N + 1) → ℝ}
    (hact : IsDiscreteHerglotzAction (diskDiscreteLagrangian m R IA IT g α h F) h q z) :
    ((∀ j : Fin N, discreteConstraintMap (diskConstraintMatrix R) 0 (midpointDiscretization h)
          (q j.castSucc) (q j.succ) = 0) ∧
      ∀ (δq : Fin (N + 1) → Fin 5 → ℝ), IsAdmissibleVariation (diskConstraintMatrix R) q δq →
        ∀ (zFam : ℝ → Fin (N + 1) → ℝ), zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
          (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction (diskDiscreteLagrangian m R IA IT g α h F) h
            (fun i ↦ q i + ε • δq i) (zFam ε)) →
          (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
          HasDerivAt (fun ε ↦ zFam ε (Fin.last N)) 0 0) ↔
      IsFallingDiskAppendixIntegrator m R IA IT g α h (fun _ ↦ F) q := by
  refine (isConstrainedDiscreteHerglotzStationary_iff hh hact
    (fun j ↦ hasStrictFDerivAt_diskDiscreteLagrangian m R IA IT g α h F _ _ _ _)
    (fun j ↦ ?_) (fun j ↦ ?_)).trans (isConstrainedDiscreteHerglotzEL_fallingDisk_iff hm hh hαp F
      q z)
  · rw [discreteHerglotzD3_diskDiscreteLagrangian]; exact fun heq ↦ hαm (by linarith)
  · rw [discreteHerglotzD4_diskDiscreteLagrangian]; exact fun heq ↦ hαp (by linarith)
private noncomputable def diskPanelActionRec (m R IA IT g α h : ℝ) {N : ℕ}
    (F : Fin (N + 1) → Fin 5 → ℝ) (z₀ : ℝ) (q : Fin (N + 1) → Fin 5 → ℝ) : Fin (N + 1) → ℝ :=
  Fin.induction z₀ fun j prev ↦ ((1 - α * h / 2) * prev +
    h * diskPanelLagrangian m R IA IT g α h F j (q j.castSucc) (q j.succ) 0 0) / (1 + α * h / 2)
private lemma diskPanelAction_step_iff (hαp : α * h + 2 ≠ 0) {N : ℕ}
    (F : Fin (N + 1) → Fin 5 → ℝ) (j : Fin N) (q₀ q₁ : Fin 5 → ℝ) (z₀ z₁ : ℝ) :
    z₁ - z₀ = h * diskPanelLagrangian m R IA IT g α h F j q₀ q₁ z₀ z₁ ↔ z₁ = ((1 - α * h / 2) * z₀ +
        h * diskPanelLagrangian m R IA IT g α h F j q₀ q₁ 0 0) / (1 + α * h / 2) := by
  have hsplit : diskPanelLagrangian m R IA IT g α h F j q₀ q₁ z₀ z₁ =
      diskPanelLagrangian m R IA IT g α h F j q₀ q₁ 0 0 - α * ((z₀ + z₁) / 2) := by
    simp only [diskPanelLagrangian_def, diskDiscreteLagrangianPanel_def]; ring
  rw [hsplit, eq_div_iff (fun heq ↦ hαp (by linarith))]; constructor <;> intro heq <;> linarith
/-- Global existence of a differentiable perturbed discrete Herglotz action family for
`diskPanelLagrangian` whenever `α * h + 2 ≠ 0`. -/
theorem exists_panelDiscreteHerglotzAction_fallingDisk_family (hαp : α * h + 2 ≠ 0) {N : ℕ}
    (F : Fin (N + 1) → Fin 5 → ℝ) {q : Fin (N + 1) → Fin 5 → ℝ} {z : Fin (N + 1) → ℝ}
    (hact : IsPanelDiscreteHerglotzAction (diskPanelLagrangian m R IA IT g α h F) h q z)
    (δq : Fin (N + 1) → Fin 5 → ℝ) :
    ∃ zFam : ℝ → Fin (N + 1) → ℝ, zFam 0 = z ∧ (∀ ε, zFam ε 0 = z 0) ∧
      (∀ ε, IsPanelDiscreteHerglotzAction (diskPanelLagrangian m R IA IT g α h F) h
        (fun i ↦ q i + ε • δq i) (zFam ε)) ∧ (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) := by
  let zFam : ℝ → Fin (N + 1) → ℝ :=
    fun ε : ℝ ↦ diskPanelActionRec m R IA IT g α h F (z 0) (fun i ↦ q i + ε • δq i)
  refine ⟨zFam, ?_, fun _ ↦ Fin.induction_zero _ _, fun ε j ↦
    (diskPanelAction_step_iff hαp F j _ _ _ _).mpr (Fin.induction_succ _ _ j), ?_⟩
  · ext i; refine Fin.induction (by simp [zFam, diskPanelActionRec]) (fun j ih ↦ ?_) i
    change ((1 - α * h / 2) * zFam 0 j.castSucc + h * diskPanelLagrangian m R IA IT g α h F j
      (q j.castSucc + (0 : ℝ) • δq j.castSucc) (q j.succ + (0 : ℝ) • δq j.succ) 0 0) /
      (1 + α * h / 2) = z j.succ
    rw [ih, zero_smul, zero_smul, add_zero, add_zero]
    exact ((diskPanelAction_step_iff hαp F j _ _ _ _).mp (hact j)).symm
  · intro i; refine Fin.induction (differentiableAt_const (z 0)) (fun j ih ↦ ?_) i
    simp only [zFam, diskPanelActionRec, Fin.induction_succ]
    have hcd : ContDiff ℝ ∞ (fun ε : ℝ ↦
        (q j.castSucc + ε • δq j.castSucc, q j.succ + ε • δq j.succ, (0 : ℝ), (0 : ℝ))) := by
      fun_prop
    exact ((ih.const_mul _).add ((((contDiff_diskDiscreteLagrangianPanel m R IA IT g α h
      (F j.castSucc) (F j.succ)).comp hcd).differentiable (by simp) 0).const_mul h)).div_const _
private lemma panel_action_deriv_step (hαp : α * h + 2 ≠ 0) {N : ℕ}
    {F q δq : Fin (N + 1) → Fin 5 → ℝ} {z : Fin (N + 1) → ℝ} {zFam : ℝ → Fin (N + 1) → ℝ}
    (hz0 : zFam 0 = z) (hact : ∀ᶠ ε in 𝓝 0, IsPanelDiscreteHerglotzAction
      (diskPanelLagrangian m R IA IT g α h F) h (fun i ↦ q i + ε • δq i) (zFam ε))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) (j : Fin N) :
    deriv (fun ε ↦ zFam ε j.succ) 0 =
      ((1 - α * h / 2) / (1 + α * h / 2)) * deriv (fun ε ↦ zFam ε j.castSucc) 0 +
        (h / (1 + α * h / 2)) * (discreteHerglotzD1 (diskPanelLagrangian m R IA IT g α h F j)
            (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) (δq j.castSucc) +
          discreteHerglotzD2 (diskPanelLagrangian m R IA IT g α h F j)
            (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) (δq j.succ)) := by
  let Lpj := diskPanelLagrangian m R IA IT g α h F j
  let q2 := ![q j.castSucc, q j.succ]; let δq2 := ![δq j.castSucc, δq j.succ]
  let z2 := ![z j.castSucc, z j.succ]; let zFam2 := fun ε ↦ ![zFam ε j.castSucc, zFam ε j.succ]
  have hden_eq : 1 - h * (-α / 2) = 1 + α * h / 2 := by ring
  have hD4 : 1 - h * discreteHerglotzD4 Lpj (q2 (0 : Fin 1).castSucc) (q2 (0 : Fin 1).succ)
      (z2 (0 : Fin 1).castSucc) (z2 (0 : Fin 1).succ) ≠ 0 := by
    rw [show Lpj = _ from diskPanelLagrangian_def m R IA IT g α h F j,
      discreteHerglotzD4_diskDiscreteLagrangianPanel, hden_eq]; exact fun heq ↦ hαp (by linarith)
  have hstep := (hasDerivAt_discreteHerglotzAction_succ (δq := δq2)
    (by ext k; fin_cases k <;> simp [zFam2, z2, hz0] : zFam2 0 = z2)
    (hact.mono fun ε hε k ↦ by fin_cases k; exact hε j)
    (fun k ↦ by fin_cases k; exacts [hdiff j.castSucc, hdiff j.succ])
    (fun _ ↦ (hasStrictFDerivAt_diskDiscreteLagrangianPanel m R IA IT g α h _ _ _ _ _ _)
      |>.choose_spec.hasFDerivAt.differentiableAt) (0 : Fin 1) hD4).deriv
  simp only [q2, δq2, z2, zFam2, Fin.castSucc_zero, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hstep
  rw [hstep, diskPanelLagrangian_def, discreteHerglotzD3_diskDiscreteLagrangianPanel,
    discreteHerglotzD4_diskDiscreteLagrangianPanel, hden_eq,
    show 1 + h * (-α / 2) = 1 - α * h / 2 by ring]; ring
private lemma sum_fin_sub {n : ℕ} (u : Fin (n + 1) → ℝ) :
    (∑ j : Fin n, (u j.succ - u j.castSucc)) = u (Fin.last n) - u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun i : Fin (n + 1) ↦ u i.castSucc)
    have hcs (j : Fin n) : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
    rw [Fin.sum_univ_castSucc]; simp only [hcs, h1, Fin.succ_last, Fin.castSucc_zero]; ring
private lemma linear_action_recurrence_last {M : ℕ} {γ : ℝ} (hγ : γ ≠ 0) (β : ℝ)
    (D1 D2 : Fin (M + 1) → StrongDual ℝ (Fin 5 → ℝ)) (δq : Fin (M + 2) → Fin 5 → ℝ)
    (hfix : IsFixedEndpointVariation δq) (d : Fin (M + 2) → ℝ) (hd0 : d 0 = 0)
    (hrec : ∀ j : Fin (M + 1),
      d j.succ = γ * d j.castSucc + β * (D1 j (δq j.castSucc) + D2 j (δq j.succ))) :
    (γ⁻¹) ^ (M + 1) * d (Fin.last (M + 1)) = ∑ k : Fin M, (γ⁻¹) ^ (k.1 + 2) * β *
      (D1 k.succ (δq k.castSucc.succ) + γ * D2 k.castSucc (δq k.castSucc.succ)) := by
  let u : Fin (M + 2) → ℝ := fun i ↦ (γ⁻¹) ^ i.1 * d i
  have hu (j : Fin (M + 1)) : u j.succ - u j.castSucc = (γ⁻¹) ^ (j.1 + 1) * β *
      D1 j (δq j.castSucc) + (γ⁻¹) ^ (j.1 + 1) * β * D2 j (δq j.succ) := by
    simp only [u, Fin.val_succ, Fin.val_castSucc, hrec j, pow_succ]
    rw [show (γ⁻¹) ^ j.1 * γ⁻¹ * (γ * d j.castSucc + β * (D1 j (δq j.castSucc) +
        D2 j (δq j.succ))) = (γ⁻¹) ^ j.1 * (γ⁻¹ * γ) * d j.castSucc +
        (γ⁻¹) ^ j.1 * γ⁻¹ * β * (D1 j (δq j.castSucc) + D2 j (δq j.succ)) by ring,
      inv_mul_cancel₀ hγ]; ring
  have htel := (sum_fin_sub u).symm
  simp only [u, Fin.val_last, Fin.val_zero, hd0, mul_zero, sub_zero, hu,
    Finset.sum_add_distrib] at htel
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at htel
  have hcs (k : Fin M) : k.succ.castSucc = k.castSucc.succ := Fin.ext rfl
  have hpow (k : Fin M) : (γ⁻¹) ^ (k.1 + 1) = (γ⁻¹) ^ (k.1 + 2) * γ := by
    calc (γ⁻¹) ^ (k.1 + 1) = (γ⁻¹) ^ (k.1 + 1) * (γ⁻¹ * γ) := by rw [inv_mul_cancel₀ hγ, mul_one]
      _ = ((γ⁻¹) ^ (k.1 + 1) * γ⁻¹) * γ := by ring
      _ = (γ⁻¹) ^ (k.1 + 2) * γ := by rw [← pow_succ]
  simp only [Fin.castSucc_zero, hfix.1, Fin.succ_last, hfix.2, map_zero, mul_zero, zero_add,
    add_zero, Fin.val_succ, Fin.val_castSucc, hcs, ← Finset.sum_add_distrib] at htel
  exact htel.trans (Finset.sum_congr rfl fun k _ ↦ by rw [hpow k]; ring)
private lemma strongDual_annihilator_iff (A : Matrix (Fin 2) (Fin 5) ℝ)
    (φ : StrongDual ℝ (Fin 5 → ℝ)) :
    (∃ lam : Fin 2 → ℝ, ∀ i : Fin 5, φ (Pi.single i 1) = Aᵀ.mulVec lam i) ↔
      ∀ v : Fin 5 → ℝ, A.mulVec v = 0 → φ v = 0 :=
  (exists_congr fun _ ↦ funext_iff).symm.trans
    ((exists_transpose_mulVec_iff_forall_mulVec_eq_zero A (fun i ↦ φ (Pi.single i 1))).trans
      (forall₂_congr fun v _ ↦ by rw [strongDual_fin5_apply]))
/-- Nonautonomous time-dependent force variational principle for the falling disk: midpoint
non-slipping feasibility plus terminal action stationarity over admissible variations holds if and
only if `q` solves `IsFallingDiskAppendixIntegrator m R IA IT g α h F q`. -/
theorem isPanelConstrainedDiscreteHerglotzStationary_fallingDisk_iff (hm : m ≠ 0) (hh : h ≠ 0)
    (hαp : α * h + 2 ≠ 0) (hαm : α * h - 2 ≠ 0) {N : ℕ} (F : Fin (N + 1) → Fin 5 → ℝ)
    {q : Fin (N + 1) → Fin 5 → ℝ} {z : Fin (N + 1) → ℝ}
    (hact : IsPanelDiscreteHerglotzAction (diskPanelLagrangian m R IA IT g α h F) h q z) :
    ((∀ j : Fin N, discreteConstraintMap (diskConstraintMatrix R) 0 (midpointDiscretization h)
          (q j.castSucc) (q j.succ) = 0) ∧
      ∀ (δq : Fin (N + 1) → Fin 5 → ℝ), IsAdmissibleVariation (diskConstraintMatrix R) q δq →
        ∀ (zFam : ℝ → Fin (N + 1) → ℝ), zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
          (∀ᶠ ε in 𝓝 0, IsPanelDiscreteHerglotzAction (diskPanelLagrangian m R IA IT g α h F) h
            (fun i ↦ q i + ε • δq i) (zFam ε)) →
          (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
          HasDerivAt (fun ε ↦ zFam ε (Fin.last N)) 0 0) ↔
      IsFallingDiskAppendixIntegrator m R IA IT g α h F q := by
  rw [← isPanelConstrainedDiscreteHerglotzEL_fallingDisk_iff hm hh hαp F q z,
    isPanelConstrainedDiscreteHerglotzEL_iff]; refine and_congr_right fun _ ↦ ?_
  cases N with
  | zero => exact ⟨fun _ j _ ↦ Fin.elim0 j, fun _ _ _ zFam _ hinit _ _ ↦ by
      rw [(funext hinit : (fun ε ↦ zFam ε (Fin.last 0)) = fun _ ↦ z 0)]
      exact hasDerivAt_const (0 : ℝ) (z 0)⟩
  | succ M =>
    let Lp := diskPanelLagrangian m R IA IT g α h F
    let γ := (1 - α * h / 2) / (1 + α * h / 2); let β := h / (1 + α * h / 2)
    have hden : 1 + α * h / 2 ≠ 0 := fun heq ↦ hαp (by linarith)
    have hγ : γ ≠ 0 := div_ne_zero (fun heq ↦ hαm (by linarith)) hden
    have hβ : β ≠ 0 := div_ne_zero hh hden
    let D1 : Fin (M + 1) → StrongDual ℝ (Fin 5 → ℝ) := fun j ↦
      discreteHerglotzD1 (Lp j) (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ)
    let D2 : Fin (M + 1) → StrongDual ℝ (Fin 5 → ℝ) := fun j ↦
      discreteHerglotzD2 (Lp j) (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ)
    simp only [diskPanelLagrangian_def, discreteHerglotzD3_diskDiscreteLagrangianPanel,
      discreteHerglotzD4_diskDiscreteLagrangianPanel,
      show 1 - h * (-α / 2) = 1 + α * h / 2 by ring, show 1 + h * (-α / 2) = 1 - α * h / 2 by ring]
    constructor
    · intro hstat j hj
      change ∃ lam : Fin 2 → ℝ, ∀ i : Fin 5, (D1 ⟨j.1 + 1, hj⟩ + γ • D2 j) (Pi.single i 1) =
        (diskConstraintMatrix R (q j.succ))ᵀ.mulVec lam i
      rw [strongDual_annihilator_iff]; intro v hv
      have hadm : IsAdmissibleVariation (diskConstraintMatrix R) q (Pi.single j.succ v) :=
        ⟨isFixedEndpointVariation_single (by simp [Fin.val_succ]) (by simpa [Fin.val_succ] using hj)
          v, fun k ↦ by by_cases hk : k = j.succ
                        · subst hk; simpa using hv
                        · simp [Pi.single_eq_of_ne hk]⟩
      obtain ⟨zFam, hz0, hinit, hactAll, hdiff⟩ :=
        exists_panelDiscreteHerglotzAction_fallingDisk_family hαp F hact (Pi.single j.succ v)
      have hd0 : deriv (fun ε ↦ zFam ε 0) 0 = 0 := by
        rw [(funext hinit : (fun ε ↦ zFam ε 0) = fun _ ↦ z 0), deriv_const]
      have hlast := linear_action_recurrence_last hγ β D1 D2 (Pi.single j.succ v) hadm.1
        (fun i ↦ deriv (fun ε ↦ zFam ε i) 0) hd0
        (fun k ↦ panel_action_deriv_step hαp hz0 (Eventually.of_forall hactAll) hdiff k)
      let k₀ : Fin M := ⟨j.1, by omega⟩
      rw [(hstat _ hadm zFam hz0 hinit (Eventually.of_forall hactAll) hdiff).deriv, mul_zero,
        Finset.sum_eq_single k₀] at hlast
      · rw [show k₀.succ = ⟨j.1 + 1, hj⟩ from Fin.ext rfl, show k₀.castSucc = j from Fin.ext rfl,
          Pi.single_eq_same] at hlast
        simpa [add_apply, smul_apply, smul_eq_mul] using
          (mul_eq_zero.mp hlast.symm).resolve_left (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hγ)) hβ)
      · exact fun k _ hk ↦ by simp [Pi.single_eq_of_ne fun heq : k.castSucc.succ = j.succ ↦
          hk (Fin.ext (Nat.succ.inj (congrArg Fin.val heq)))]
      · exact fun hk0 ↦ absurd (Finset.mem_univ k₀) hk0
    · intro hel δq hadm zFam hz0 hinit hact' hdiff
      have hd0 : deriv (fun ε ↦ zFam ε 0) 0 = 0 := by
        rw [(funext hinit : (fun ε ↦ zFam ε 0) = fun _ ↦ z 0), deriv_const]
      have hlast := linear_action_recurrence_last hγ β D1 D2 δq hadm.1
        (fun i ↦ deriv (fun ε ↦ zFam ε i) 0) hd0
        (fun k ↦ panel_action_deriv_step hαp hz0 hact' hdiff k)
      have hsum0 : (∑ k : Fin M, (γ⁻¹) ^ (k.1 + 2) * β *
          (D1 k.succ (δq k.castSucc.succ) + γ * D2 k.castSucc (δq k.castSucc.succ))) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk : k.castSucc.1 + 1 < M + 1 := by simp [k.isLt]
        have h1 : ∃ lam : Fin 2 → ℝ, ∀ i : Fin 5, (D1 k.succ + γ • D2 k.castSucc) (Pi.single i 1) =
            (diskConstraintMatrix R (q k.castSucc.succ))ᵀ.mulVec lam i := hel k.castSucc hk
        have h0 := (strongDual_annihilator_iff _ _).mp h1 (δq k.castSucc.succ)
          (hadm.2 k.castSucc.succ)
        simp only [add_apply, smul_apply, smul_eq_mul] at h0; rw [h0, mul_zero]
      rw [hsum0] at hlast; have hd := (hdiff (Fin.last (M + 1))).hasDerivAt
      rwa [(mul_eq_zero.mp hlast).resolve_left (pow_ne_zero _ (inv_ne_zero hγ))] at hd
/-- Time-dependent force `F(t_k) = (0, 0, 0, k * h / 16, k * h / 16)` at nodes `t_k = k * h`. -/
noncomputable def diskExperiment3Force (h : ℝ) {N : ℕ} (k : Fin (N + 1)) : Fin 5 → ℝ :=
  ![0, 0, 0, (k.1 : ℝ) * h / 16, (k.1 : ℝ) * h / 16]
lemma diskExperiment3Force_def (h : ℝ) {N : ℕ} (k : Fin (N + 1)) :
    diskExperiment3Force h k = ![0, 0, 0, (k.1 : ℝ) * h / 16, (k.1 : ℝ) * h / 16] := rfl
/-- Specialization of `isPanelConstrainedDiscreteHerglotzStationary_fallingDisk_iff` to
`diskExperiment3Force h`. -/
theorem isPanelConstrainedDiscreteHerglotzStationary_experiment3_iff (hm : m ≠ 0) (hh : h ≠ 0)
    (hαp : α * h + 2 ≠ 0) (hαm : α * h - 2 ≠ 0) {N : ℕ}
    {q : Fin (N + 1) → Fin 5 → ℝ} {z : Fin (N + 1) → ℝ}
    (hact : IsPanelDiscreteHerglotzAction
      (diskPanelLagrangian m R IA IT g α h (diskExperiment3Force h)) h q z) :
    ((∀ j : Fin N, discreteConstraintMap (diskConstraintMatrix R) 0 (midpointDiscretization h)
          (q j.castSucc) (q j.succ) = 0) ∧
      ∀ (δq : Fin (N + 1) → Fin 5 → ℝ), IsAdmissibleVariation (diskConstraintMatrix R) q δq →
        ∀ (zFam : ℝ → Fin (N + 1) → ℝ), zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
          (∀ᶠ ε in 𝓝 0, IsPanelDiscreteHerglotzAction
            (diskPanelLagrangian m R IA IT g α h (diskExperiment3Force h)) h
            (fun i ↦ q i + ε • δq i) (zFam ε)) →
          (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
          HasDerivAt (fun ε ↦ zFam ε (Fin.last N)) 0 0) ↔
      IsFallingDiskAppendixIntegrator m R IA IT g α h (diskExperiment3Force h) q :=
  isPanelConstrainedDiscreteHerglotzStationary_fallingDisk_iff hm hh hαp hαm
    (diskExperiment3Force h) hact
end VariationalEquivalence

/-! ### 4. Physical Falling-Disk Rolling Witness and Sharpness Counterexample -/

section PhysicalRollingWitness
/-- Three-node (`N = 2`) upright rolling trajectory on the physical falling-disk parameters. -/
noncomputable def diskExperiment1RollingPath : Fin 3 → Fin 5 → ℝ := fun
  | 0 => ![0, 0, 0, 0, 0] | 1 => ![1 / 20, 0, 0, 0, 1 / 10]
  | 2 => ![304 / 3015, 0, 0, 0, 608 / 3015]
/-- Exact discrete Herglotz action sequence paired with `diskExperiment1RollingPath`. -/
noncomputable def diskExperiment1RollingAction : Fin 3 → ℝ :=
  ![0, -1885 / 804, -113467292 / 24361803]
/-- Joint non-vacuity witness on the physical falling-disk parameters (`m = 5`, `R = 1 / 2`,
`IA = 5 / 8`, `IT = 5 / 16`, `g = 981 / 100`, `h = 1 / 10`, `α = 1 / 10`,
`F = ![0, 0, 0, 0, 1 / 2]`, `N = 2`) with non-constant spin `ψ_0 ≠ ψ_1`, `ψ_1 ≠ ψ_2`. -/
theorem fallingDisk_experiment1_rolling_witness :
    let m : ℝ := 5; let R : ℝ := 1 / 2; let IA : ℝ := 5 / 8; let IT : ℝ := 5 / 16
    let g : ℝ := 981 / 100; let h : ℝ := 1 / 10; let α : ℝ := 1 / 10
    let F : Fin 5 → ℝ := ![0, 0, 0, 0, 1 / 2]; let Ld := diskDiscreteLagrangian m R IA IT g α h F
    let q := diskExperiment1RollingPath; let z := diskExperiment1RollingAction
    (IA = (1 / 2) * m * R ^ 2 ∧ IT = (1 / 4) * m * R ^ 2) ∧ (q 0 4 ≠ q 1 4 ∧ q 1 4 ≠ q 2 4) ∧
      (∀ k : Fin 3, q k 0 = R * q k 4 ∧ q k 2 = 0 ∧ q k 3 = 0) ∧
      (m ≠ 0 ∧ h ≠ 0 ∧ (∀ j : Fin 2, 1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ)
          (z j.castSucc) (z j.succ) ≠ 0) ∧
        (∀ j : Fin 2, 1 + h * discreteHerglotzD3 Ld (q j.castSucc) (q j.succ)
          (z j.castSucc) (z j.succ) ≠ 0)) ∧
      IsDiscreteHerglotzAction Ld h q z ∧
      IsFallingDiskAppendixIntegrator m R IA IT g α h (fun _ ↦ F) q ∧
      IsConstrainedDiscreteHerglotzEL Ld h (diskConstraintMatrix R) 0 (midpointDiscretization h)
        q z ∧
      ∀ (δq : Fin 3 → Fin 5 → ℝ), IsAdmissibleVariation (diskConstraintMatrix R) q δq →
        ∀ (zFam : ℝ → Fin 3 → ℝ), zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
          (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld h (fun i ↦ q i + ε • δq i) (zFam ε)) →
          (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
          HasDerivAt (fun ε ↦ zFam ε (Fin.last 2)) 0 0 := by
  intro m R IA IT g h α F Ld q z
  have hm : m ≠ 0 := by norm_num [m]
  have hh : h ≠ 0 := by norm_num [h]
  have hαp : α * h + 2 ≠ 0 := by norm_num [α, h]
  have hαm : α * h - 2 ≠ 0 := by norm_num [α, h]
  have hact : IsDiscreteHerglotzAction Ld h q z := fun j ↦ by
    fin_cases j <;> (simp only [Ld, diskDiscreteLagrangian_apply, diskDiscreteLagrangianPanel_def,
      Fin.sum_univ_five]; dsimp [q, z, diskExperiment1RollingPath, diskExperiment1RollingAction,
      m, R, IA, IT, g, h, α, F]; norm_num)
  have happ : IsFallingDiskAppendixIntegrator m R IA IT g α h (fun _ ↦ F) q := by
    rw [isFallingDiskAppendixIntegrator_iff]; refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases j <;>
        (dsimp [diskAppendixEq2, diskAppendixEq3, q, diskExperiment1RollingPath, R, h]; norm_num)
    · have hj0 : j = 0 := Fin.ext (by omega); subst hj0
      dsimp [diskAppendixEq1, diskAppendixEq4, diskAppendixEq5, q, diskExperiment1RollingPath,
        m, R, IA, IT, g, h, α, F]; norm_num
  exact ⟨⟨by norm_num [m, R, IA], by norm_num [m, R, IT]⟩,
    ⟨by norm_num [q, diskExperiment1RollingPath], by norm_num [q, diskExperiment1RollingPath]⟩,
    fun k ↦ by fin_cases k <;> norm_num [q, diskExperiment1RollingPath, R],
    ⟨hm, hh, fun _ ↦ by rw [discreteHerglotzD4_diskDiscreteLagrangian]; norm_num [α, h],
      fun _ ↦ by rw [discreteHerglotzD3_diskDiscreteLagrangian]; norm_num [α, h]⟩,
    hact, happ, (isConstrainedDiscreteHerglotzEL_fallingDisk_iff hm hh hαp F q z).mpr happ,
    ((isConstrainedDiscreteHerglotzStationary_fallingDisk_iff hm hh hαp hαm F hact).mpr happ).2⟩
/-- Constant-spin upright rolling trajectory (`ψ = 0, 1 / 10, 1 / 5`) used as a negative
stationarity witness under nonzero torque `F^\psi = 1 / 2`. -/
noncomputable def diskExperiment1ConstSpinPath : Fin 3 → Fin 5 → ℝ := fun
  | 0 => ![0, 0, 0, 0, 0]
  | 1 => ![1 / 20, 0, 0, 0, 1 / 10]
  | 2 => ![1 / 10, 0, 0, 0, 1 / 5]

/-- Exact discrete Herglotz action sequence along `diskExperiment1ConstSpinPath`. -/
noncomputable def diskExperiment1ConstSpinAction : Fin 3 → ℝ :=
  ![0, -1885 / 804, -188299 / 40401]

/-- Negative sharpness witness: on the same physical parameters, a constant-spin upright rolling
path (`ψ = 0, 1 / 10, 1 / 5`) satisfies midpoint non-slipping constraints on every panel, yet
violates `IsFallingDiskAppendixIntegrator` and fails terminal discrete Herglotz stationarity. -/
theorem not_isConstrainedDiscreteHerglotzStationary_experiment1_constSpin :
    let m : ℝ := 5; let R : ℝ := 1 / 2; let IA : ℝ := 5 / 8; let IT : ℝ := 5 / 16
    let g : ℝ := 981 / 100; let h : ℝ := 1 / 10; let α : ℝ := 1 / 10
    let F : Fin 5 → ℝ := ![0, 0, 0, 0, 1 / 2]; let Ld := diskDiscreteLagrangian m R IA IT g α h F
    let qBad := diskExperiment1ConstSpinPath
    let zBad := diskExperiment1ConstSpinAction
    (∀ j : Fin 2, discreteConstraintMap (diskConstraintMatrix R) 0 (midpointDiscretization h)
        (qBad j.castSucc) (qBad j.succ) = 0) ∧ IsDiscreteHerglotzAction Ld h qBad zBad ∧
      ¬ IsFallingDiskAppendixIntegrator m R IA IT g α h (fun _ ↦ F) qBad ∧
      ¬ (∀ (δq : Fin 3 → Fin 5 → ℝ), IsAdmissibleVariation (diskConstraintMatrix R) qBad δq →
          ∀ (zFam : ℝ → Fin 3 → ℝ), zFam 0 = zBad → (∀ ε, zFam ε 0 = zBad 0) →
            (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld h (fun i ↦ qBad i + ε • δq i) (zFam ε)) →
            (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
            HasDerivAt (fun ε ↦ zFam ε (Fin.last 2)) 0 0) := by
  intro m R IA IT g h α F Ld qBad zBad
  have hm : m ≠ 0 := by norm_num [m]
  have hh : h ≠ 0 := by norm_num [h]
  have hαp : α * h + 2 ≠ 0 := by norm_num [α, h]
  have hαm : α * h - 2 ≠ 0 := by norm_num [α, h]
  have hfeas : ∀ j : Fin 2, discreteConstraintMap (diskConstraintMatrix R) 0
      (midpointDiscretization h) (qBad j.castSucc) (qBad j.succ) = 0 := fun j ↦ by
    rw [← diskAppendixEq2_and_eq3_iff R hh]
    fin_cases j <;>
      (dsimp [diskAppendixEq2, diskAppendixEq3, qBad, diskExperiment1ConstSpinPath, R, h];
       norm_num)
  have hact : IsDiscreteHerglotzAction Ld h qBad zBad := fun j ↦ by
    fin_cases j <;>
      (simp only [Ld, diskDiscreteLagrangian_apply, diskDiscreteLagrangianPanel_def,
         Fin.sum_univ_five];
       dsimp [qBad, zBad, diskExperiment1ConstSpinPath, diskExperiment1ConstSpinAction,
         m, R, IA, IT, g, h, α, F];
       norm_num)
  have hnotApp : ¬ IsFallingDiskAppendixIntegrator m R IA IT g α h (fun _ ↦ F) qBad := fun happ ↦ by
    have h1 := (happ.2 0 (by decide)).1
    dsimp [diskAppendixEq1, qBad, diskExperiment1ConstSpinPath, m, R, IA, h, α, F] at h1
    norm_num at h1
  exact ⟨hfeas, hact, hnotApp, fun hstat ↦ hnotApp <|
    (isConstrainedDiscreteHerglotzStationary_fallingDisk_iff hm hh hαp hαm F hact).mp
      ⟨hfeas, hstat⟩⟩
end PhysicalRollingWitness

end Papers.arxiv_2210_07388
