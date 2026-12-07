module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Kozachek, Alexey Bobtsov, and
   Nikolay Nikolaev, "Adaptive observer for a nonlinear system with partially unknown state
   matrix and delayed measurements", arXiv:2211.08827, https://arxiv.org/abs/2211.08827.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Biquadratic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Delayed Nonlinear Plant Model, Assumptions, and Preliminary Transformations

Formalization of the delayed nonlinear plant model, sinusoidal parameter dynamics,
structural Assumptions 1–4, and the preliminary logarithmic quadratic-energy transformations
on `Set.Ici d` from Kozachek, Bobtsov, and Nikolaev (`arXiv:2211.08827`, Sections 2 and 3.1).

## Main declarations

* **Delay map and delayed plant system**:
  `Papers.arxiv_2211_08827.delayMap`, `Papers.arxiv_2211_08827.delayMap_def`,
  `Papers.arxiv_2211_08827.delayMap_apply`, `Papers.arxiv_2211_08827.delayMap_nonneg_iff`,
  `Papers.arxiv_2211_08827.IsDelayedPlantSolOn`,
  `Papers.arxiv_2211_08827.isDelayedPlantSolOn_def`,
  `Papers.arxiv_2211_08827.isDelayedPlantSolOn_iff`,
  `Papers.arxiv_2211_08827.IsHarmonicParam`, `Papers.arxiv_2211_08827.isHarmonicParam_def`,
  `Papers.arxiv_2211_08827.isHarmonicParam_iff`,
  `Papers.arxiv_2211_08827.isHarmonicParam_iff_exists_sin_cos`.
* **Assumptions 1–4 and derived positivity**:
  `Papers.arxiv_2211_08827.output_eq_of_isDelayedPlantSolOn`,
  `Papers.arxiv_2211_08827.IsOrthogonalScaledProjFamily`,
  `Papers.arxiv_2211_08827.isOrthogonalScaledProjFamily_def`,
  `Papers.arxiv_2211_08827.isOrthogonalScaledProjFamily_iff`,
  `Papers.arxiv_2211_08827.IsQuadFormPositiveOn`,
  `Papers.arxiv_2211_08827.isQuadFormPositiveOn_def`,
  `Papers.arxiv_2211_08827.isQuadFormPositiveOn_iff`,
  `Papers.arxiv_2211_08827.pos_of_isOrthogonalScaledProjFamily_of_isQuadFormPositiveOn`,
  `Papers.arxiv_2211_08827.one_le_of_isOrthogonalScaledProjFamily_of_isQuadFormPositiveOn`,
  `Papers.arxiv_2211_08827.cast_ne_zero_of_isOrthogonalScaledProjFamily_of_isQuadFormPositiveOn`,
  `two_mul_cast_ne_zero_of_isOrthogonalScaledProjFamily_of_isQuadFormPositiveOn`,
  `Papers.arxiv_2211_08827.IsAffineInStateForm`,
  `Papers.arxiv_2211_08827.isAffineInStateForm_def`,
  `Papers.arxiv_2211_08827.isAffineInStateForm_iff`,
  `Papers.arxiv_2211_08827.hasDerivWithinAt_plant_of_isAffineInStateForm`.
* **Preliminary delayed-coordinate transformations on `Set.Ici d`**:
  `Papers.arxiv_2211_08827.delayedState`, `Papers.arxiv_2211_08827.delayedState_def`,
  `Papers.arxiv_2211_08827.delayedState_apply`, `Papers.arxiv_2211_08827.delayedInput`,
  `Papers.arxiv_2211_08827.delayedInput_def`, `Papers.arxiv_2211_08827.delayedInput_apply`,
  `Papers.arxiv_2211_08827.delayedNonlin`, `Papers.arxiv_2211_08827.delayedNonlin_def`,
  `Papers.arxiv_2211_08827.delayedNonlin_apply`, `Papers.arxiv_2211_08827.delayedParam`,
  `Papers.arxiv_2211_08827.delayedParam_def`, `Papers.arxiv_2211_08827.delayedParam_apply`,
  `Papers.arxiv_2211_08827.delayedState_eq_output`,
  `Papers.arxiv_2211_08827.hasDerivWithinAt_delayedState`,
  `Papers.arxiv_2211_08827.IsDelayedPlantSolOn.hasDerivWithinAt_delayedState`,
  `Papers.arxiv_2211_08827.isHarmonicParam_delayedParam`,
  `Papers.arxiv_2211_08827.delayedParam_eq_sin_cos_of_isHarmonicParam`,
  `Papers.arxiv_2211_08827.quadEnergy`,
  `Papers.arxiv_2211_08827.quadEnergy_def`, `Papers.arxiv_2211_08827.quadEnergy_apply`,
  `Papers.arxiv_2211_08827.quadEnergy_delayedState_eq_output`,
  `Papers.arxiv_2211_08827.alphaCoeff`,
  `Papers.arxiv_2211_08827.alphaCoeff_def`, `Papers.arxiv_2211_08827.alphaCoeff_apply`,
  `Papers.arxiv_2211_08827.alphaCoeff_eq_two_mul_dotProduct`,
  `Papers.arxiv_2211_08827.hasDerivWithinAt_quadEnergy_of_hasDerivWithinAt`,
  `Papers.arxiv_2211_08827.hasDerivWithinAt_quadEnergy_sum`,
  `Papers.arxiv_2211_08827.hasDerivWithinAt_quadEnergy`,
  `Papers.arxiv_2211_08827.betaCoeff`, `Papers.arxiv_2211_08827.betaCoeff_def`,
  `Papers.arxiv_2211_08827.betaCoeff_apply`,
  `Papers.arxiv_2211_08827.logQuadEnergy`, `Papers.arxiv_2211_08827.logQuadEnergy_def`,
  `Papers.arxiv_2211_08827.logQuadEnergy_apply`,
  `Papers.arxiv_2211_08827.hasDerivWithinAt_logQuadEnergy`,
  `Papers.arxiv_2211_08827.delayedParam_eq_div_two_mul_k`,
  `Papers.arxiv_2211_08827.delayedParam_eq_div_two_mul_k_of_hasDerivWithinAt`.
* **Non-vacuity and sharpness witnesses**:
  `Papers.arxiv_2211_08827.exists_delayedPlant_assumptions_witness`,
  `Papers.arxiv_2211_08827.not_isOrthogonalScaledProjFamily_zero_of_isQuadFormPositiveOn`.

## Source correspondence

- Specification file: `ifacconf.tex` (Sections 2 and 3.1).
- Equations (1), (2), and `\phi(t) = t - d`:
  `Papers.arxiv_2211_08827.delayMap`, `Papers.arxiv_2211_08827.delayMap_nonneg_iff`,
  `Papers.arxiv_2211_08827.IsDelayedPlantSolOn`.
- Equations (4) and (5):
  `Papers.arxiv_2211_08827.IsHarmonicParam`,
  `Papers.arxiv_2211_08827.isHarmonicParam_iff_exists_sin_cos`.
- Assumption 1 (`C(t) = I_{n \times n}`):
  `Papers.arxiv_2211_08827.output_eq_of_isDelayedPlantSolOn`,
  `Papers.arxiv_2211_08827.delayedState_eq_output`.
- Assumption 2 (`Q_i Q_j = 0`, `Q_i = Q_i^T`, `Q_i^2 = k Q_i`):
  `Papers.arxiv_2211_08827.IsOrthogonalScaledProjFamily`.
- Assumption 3 (`y^T Q_i y > 0`):
  `Papers.arxiv_2211_08827.IsQuadFormPositiveOn`,
  `Papers.arxiv_2211_08827.pos_of_isOrthogonalScaledProjFamily_of_isQuadFormPositiveOn`.
- Assumption 4 (`f(x, u) = A(y, u) x + B(y, u) u`):
  `Papers.arxiv_2211_08827.IsAffineInStateForm`,
  `Papers.arxiv_2211_08827.hasDerivWithinAt_plant_of_isAffineInStateForm`.
- Equations (13), (14b), and (15):
  `Papers.arxiv_2211_08827.delayedState`, `Papers.arxiv_2211_08827.delayedInput`,
  `Papers.arxiv_2211_08827.delayedNonlin`, `Papers.arxiv_2211_08827.delayedParam`,
  `Papers.arxiv_2211_08827.hasDerivWithinAt_delayedState`,
  `Papers.arxiv_2211_08827.isHarmonicParam_delayedParam`,
  `Papers.arxiv_2211_08827.delayedParam_eq_sin_cos_of_isHarmonicParam`.
- Equations (16) and (17) and `\dot{\Psi}_j = \alpha_j + 2k\eta_j\Psi_j`:
  `Papers.arxiv_2211_08827.quadEnergy`,
  `Papers.arxiv_2211_08827.quadEnergy_delayedState_eq_output`,
  `Papers.arxiv_2211_08827.alphaCoeff`,
  `Papers.arxiv_2211_08827.alphaCoeff_eq_two_mul_dotProduct`,
  `Papers.arxiv_2211_08827.hasDerivWithinAt_quadEnergy_sum`,
  `Papers.arxiv_2211_08827.hasDerivWithinAt_quadEnergy`.
- Definition `\xi_j = \ln \Psi_j`, `\beta_j = \alpha_j / \Psi_j`, and (22):
  `Papers.arxiv_2211_08827.betaCoeff`, `Papers.arxiv_2211_08827.logQuadEnergy`,
  `Papers.arxiv_2211_08827.hasDerivWithinAt_logQuadEnergy`,
  `Papers.arxiv_2211_08827.delayedParam_eq_div_two_mul_k`.

## Formalization Notes

- In Section 2 (`ifacconf.tex` line 139), `$f(x(t), u(t)) \in \mathbb{R}^n$` is described in prose
  alongside `$C(t) \in \mathbb{R}^{n \times n}$` as "known matrices", whereas `$f$` is a vector
  field into `\mathbb{R}^n`.
- In Assumption 2, the source specifies only `$k \in \mathbb{Z}$` without explicitly proving
  `$k > 0$` (needed to divide by `$2k$` in (22)). Together with Assumption 3 and
  `$n \ge 1$`, positivity `$0 < k$` is forced mathematically and proved here in
  `Papers.arxiv_2211_08827.pos_of_isOrthogonalScaledProjFamily_of_isQuadFormPositiveOn`.
- In Section 3.1 (`ifacconf.tex` line 214), `$f_d$` drops a closing parenthesis and depends on
  `$u(\phi(t))$` as well as `$x_d$` (similarly `\alpha_j` and `\beta_j` depend on `$f_d$` and
  `$y$`), which is made explicit in `Papers.arxiv_2211_08827.delayedNonlin`,
  `Papers.arxiv_2211_08827.alphaCoeff`, and `Papers.arxiv_2211_08827.betaCoeff`.
- In (37) (`ifacconf.tex` line 355), the first frequency is misprinted as
  `\omega_j` instead of `\omega_i`;
  `Papers.arxiv_2211_08827.delayedParam_eq_sin_cos_of_isHarmonicParam` uses the intended
  `\omega_i`.
-/

public section

namespace Papers.arxiv_2211_08827

open scoped Matrix

/-! ### 1. Section 2: Delayed Plant System, Harmonic Parameters, and Assumptions 1–4 -/

section SystemAndAssumptions

/-- The constant-delay measurement time map `\phi(t) = t - d`. -/
@[expose] def delayMap (d t : ℝ) : ℝ := t - d

/-- Explicit defining formula for `Papers.arxiv_2211_08827.delayMap`. -/
theorem delayMap_def (d : ℝ) : delayMap d = fun t ↦ t - d := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2211_08827.delayMap`. -/
@[simp, grind =]
theorem delayMap_apply (d t : ℝ) : delayMap d t = t - d := rfl

/-- Nonnegativity of `delayMap d t = t - d` holds if and only if `d ≤ t`. -/
theorem delayMap_nonneg_iff (d t : ℝ) : 0 ≤ delayMap d t ↔ d ≤ t :=
  sub_nonneg

/-- Solution predicate for the delayed nonlinear plant
`\dot{x}(t) = f(x(t), u(t)) + \sum_i \theta_i(t) Q_i x(t)` on `J` with delayed output
`y(t) = C(t) x(t - d)` for `d ≤ t`. -/
@[expose] def IsDelayedPlantSolOn (n : ℕ) (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (u : ℝ → ℝ)
    (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ → ℝ)
    (C : ℝ → Matrix (Fin n) (Fin n) ℝ) (d : ℝ) (x y : ℝ → Fin n → ℝ) (J : Set ℝ) : Prop :=
  (∀ t ∈ J, HasDerivWithinAt x (f (x t) (u t) + ∑ i : Fin n, θ i t • (Q i *ᵥ x t)) J t) ∧
    (∀ t : ℝ, d ≤ t → y t = C t *ᵥ x (t - d))

/-- Explicit defining formula for `Papers.arxiv_2211_08827.IsDelayedPlantSolOn`. -/
theorem isDelayedPlantSolOn_def (n : ℕ) (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (u : ℝ → ℝ)
    (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ → ℝ)
    (C : ℝ → Matrix (Fin n) (Fin n) ℝ) (d : ℝ) (x y : ℝ → Fin n → ℝ) (J : Set ℝ) :
    IsDelayedPlantSolOn n f u Q θ C d x y J =
      ((∀ t ∈ J, HasDerivWithinAt x (f (x t) (u t) + ∑ i : Fin n, θ i t • (Q i *ᵥ x t)) J t) ∧
        (∀ t : ℝ, d ≤ t → y t = C t *ᵥ x (t - d))) := rfl

/-- Unfolding equivalence for `Papers.arxiv_2211_08827.IsDelayedPlantSolOn`. -/
@[simp, grind =]
theorem isDelayedPlantSolOn_iff (n : ℕ) (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (u : ℝ → ℝ)
    (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ → ℝ)
    (C : ℝ → Matrix (Fin n) (Fin n) ℝ) (d : ℝ) (x y : ℝ → Fin n → ℝ) (J : Set ℝ) :
    IsDelayedPlantSolOn n f u Q θ C d x y J ↔
      (∀ t ∈ J, HasDerivWithinAt x (f (x t) (u t) + ∑ i : Fin n, θ i t • (Q i *ᵥ x t)) J t) ∧
        (∀ t : ℝ, d ≤ t → y t = C t *ᵥ x (t - d)) := Iff.rfl

/-- Harmonic-oscillator parameter dynamics: for every index `i : Fin n`, `0 < ω i` and `θ i`
solves `\ddot{\theta}_i(t) = -ω_i^2 \theta_i(t)`. -/
@[expose] def IsHarmonicParam {n : ℕ} (ω : Fin n → ℝ) (θ : Fin n → ℝ → ℝ) : Prop :=
  ∀ i : Fin n, 0 < ω i ∧ ODE.IsHarmonicOscillatorSol (ω i) (θ i)

/-- Explicit defining formula for `Papers.arxiv_2211_08827.IsHarmonicParam`. -/
theorem isHarmonicParam_def {n : ℕ} (ω : Fin n → ℝ) (θ : Fin n → ℝ → ℝ) :
    IsHarmonicParam ω θ =
      (∀ i : Fin n, 0 < ω i ∧ ODE.IsHarmonicOscillatorSol (ω i) (θ i)) := rfl

/-- Unfolding equivalence for `Papers.arxiv_2211_08827.IsHarmonicParam`. -/
@[simp, grind =]
theorem isHarmonicParam_iff {n : ℕ} (ω : Fin n → ℝ) (θ : Fin n → ℝ → ℝ) :
    IsHarmonicParam ω θ ↔
      ∀ i : Fin n, 0 < ω i ∧ ODE.IsHarmonicOscillatorSol (ω i) (θ i) := Iff.rfl

/-- Classical sinusoidal representation of `IsHarmonicParam`: each `θ i` equals
`a₁ * sin (ω i * t) + a₂ * cos (ω i * t)` for constant amplitudes `a₁, a₂ : ℝ`. -/
theorem isHarmonicParam_iff_exists_sin_cos {n : ℕ} {ω : Fin n → ℝ} {θ : Fin n → ℝ → ℝ} :
    IsHarmonicParam ω θ ↔
      ∀ i : Fin n, 0 < ω i ∧
        ∃ a₁ a₂ : ℝ, ∀ t : ℝ, θ i t = a₁ * Real.sin (ω i * t) + a₂ * Real.cos (ω i * t) := by
  rw [isHarmonicParam_iff]
  refine forall_congr' fun i ↦ and_congr_right fun hω ↦ ?_
  rw [ODE.isHarmonicOscillatorSol_iff_exists_cos_sin hω.ne']
  constructor
  · rintro ⟨a₂, a₁, h⟩
    refine ⟨a₁, a₂, fun t ↦ ?_⟩
    simpa [smul_eq_mul, add_comm, mul_comm] using h t
  · rintro ⟨a₁, a₂, h⟩
    refine ⟨a₂, a₁, fun t ↦ ?_⟩
    simpa [smul_eq_mul, add_comm, mul_comm] using h t

/-- Under Assumption 1 (`∀ t, C t = 1`), the output of a delayed plant solution equals `x (t - d)`
for all `d ≤ t`. -/
theorem output_eq_of_isDelayedPlantSolOn {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {u : ℝ → ℝ} {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d : ℝ} {x y : ℝ → Fin n → ℝ} {J : Set ℝ}
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y J)
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ)) {t : ℝ} (ht : d ≤ t) :
    y t = x (t - d) := by
  rw [((isDelayedPlantSolOn_iff _ _ _ _ _ _ _ _ _ _).mp hsol).2 t ht, hC t, Matrix.one_mulVec]

/-- Assumption 2: the family `Q : Fin n → Matrix (Fin n) (Fin n) ℝ` consists of pairwise
orthogonal symmetric scaled projections with integer scaling `k : ℤ`. -/
@[expose] def IsOrthogonalScaledProjFamily {n : ℕ} (k : ℤ)
    (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, i ≠ j → Q i * Q j = 0) ∧
    (∀ i : Fin n, (Q i)ᵀ = Q i) ∧
    (∀ i : Fin n, Q i * Q i = (k : ℝ) • Q i)

/-- Explicit defining formula for `Papers.arxiv_2211_08827.IsOrthogonalScaledProjFamily`. -/
theorem isOrthogonalScaledProjFamily_def {n : ℕ} (k : ℤ)
    (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    IsOrthogonalScaledProjFamily k Q =
      ((∀ i j : Fin n, i ≠ j → Q i * Q j = 0) ∧
        (∀ i : Fin n, (Q i)ᵀ = Q i) ∧
        (∀ i : Fin n, Q i * Q i = (k : ℝ) • Q i)) := rfl

/-- Unfolding equivalence for `Papers.arxiv_2211_08827.IsOrthogonalScaledProjFamily`. -/
@[simp, grind =]
theorem isOrthogonalScaledProjFamily_iff {n : ℕ} (k : ℤ)
    (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    IsOrthogonalScaledProjFamily k Q ↔
      (∀ i j : Fin n, i ≠ j → Q i * Q j = 0) ∧
        (∀ i : Fin n, (Q i)ᵀ = Q i) ∧
        (∀ i : Fin n, Q i * Q i = (k : ℝ) • Q i) := Iff.rfl

/-- Assumption 3: each quadratic form `y t ⬝ᵥ (Q i *ᵥ y t)` is strictly positive on `J`. -/
@[expose] def IsQuadFormPositiveOn {n : ℕ} (Q : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (y : ℝ → Fin n → ℝ) (J : Set ℝ) : Prop :=
  ∀ i : Fin n, ∀ t ∈ J, 0 < y t ⬝ᵥ (Q i *ᵥ y t)

/-- Explicit defining formula for `Papers.arxiv_2211_08827.IsQuadFormPositiveOn`. -/
theorem isQuadFormPositiveOn_def {n : ℕ} (Q : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (y : ℝ → Fin n → ℝ) (J : Set ℝ) :
    IsQuadFormPositiveOn Q y J = (∀ i : Fin n, ∀ t ∈ J, 0 < y t ⬝ᵥ (Q i *ᵥ y t)) := rfl

/-- Unfolding equivalence for `Papers.arxiv_2211_08827.IsQuadFormPositiveOn`. -/
@[simp, grind =]
theorem isQuadFormPositiveOn_iff {n : ℕ} (Q : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (y : ℝ → Fin n → ℝ) (J : Set ℝ) :
    IsQuadFormPositiveOn Q y J ↔ ∀ i : Fin n, ∀ t ∈ J, 0 < y t ⬝ᵥ (Q i *ᵥ y t) := Iff.rfl

private lemma pos_of_isOrthogonalScaledProjFamily_at {n : ℕ} {k : ℤ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {y : ℝ → Fin n → ℝ} {J : Set ℝ}
    (hQ : IsOrthogonalScaledProjFamily k Q) (hpos : IsQuadFormPositiveOn Q y J)
    (j : Fin n) {t : ℝ} (ht : t ∈ J) : (0 : ℤ) < k := by
  rw [isOrthogonalScaledProjFamily_iff] at hQ
  rw [isQuadFormPositiveOn_iff] at hpos
  have hQsymm : (Q j)ᵀ = Q j := hQ.2.1 j
  have hQsq : Q j * Q j = (k : ℝ) • Q j := hQ.2.2 j
  have hvpos : 0 < y t ⬝ᵥ (Q j *ᵥ y t) := hpos j t ht
  set w : Fin n → ℝ := Q j *ᵥ y t
  have hw_nonneg : 0 ≤ w ⬝ᵥ w :=
    Finset.sum_nonneg fun m _ ↦ mul_self_nonneg (w m)
  have hw_eq : w ⬝ᵥ w = (k : ℝ) * (y t ⬝ᵥ (Q j *ᵥ y t)) := by
    calc
      w ⬝ᵥ w = (Q j *ᵥ y t) ⬝ᵥ (Q j *ᵥ y t) := rfl
      _ = y t ⬝ᵥ ((Q j)ᵀ *ᵥ (Q j *ᵥ y t)) := by
        rw [Matrix.dotProduct_transpose_mulVec]
      _ = y t ⬝ᵥ ((Q j * Q j) *ᵥ y t) := by
        rw [hQsymm, Matrix.mulVec_mulVec]
      _ = y t ⬝ᵥ (((k : ℝ) • Q j) *ᵥ y t) := by rw [hQsq]
      _ = (k : ℝ) * (y t ⬝ᵥ (Q j *ᵥ y t)) := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hk_real : (0 : ℝ) < (k : ℝ) := by
    by_contra hk_le
    push Not at hk_le
    have hk_prod_le : (k : ℝ) * (y t ⬝ᵥ (Q j *ᵥ y t)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hk_le hvpos.le
    have hw_zero : w ⬝ᵥ w = 0 := le_antisymm (hw_eq ▸ hk_prod_le) hw_nonneg
    have hmul_zero : (k : ℝ) * (y t ⬝ᵥ (Q j *ᵥ y t)) = 0 := hw_eq.symm.trans hw_zero
    rcases mul_eq_zero.mp hmul_zero with hk0 | hquad0
    · have hw_coord : ∀ m : Fin n, w m * w m = 0 := by
        intro m
        exact Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (w i)) |>.mp
          hw_zero m (Finset.mem_univ m)
      have hw_vec : w = 0 := funext fun m ↦ mul_self_eq_zero.mp (hw_coord m)
      have hcontr : y t ⬝ᵥ (Q j *ᵥ y t) = 0 := by
        change y t ⬝ᵥ w = 0
        rw [hw_vec, dotProduct_zero]
      exact hvpos.ne' hcontr
    · exact hvpos.ne' hquad0
  exact Int.cast_pos.mp hk_real

/-- For `[NeZero n]`, Assumptions 2 and 3 on a nonempty set `J` force the integer scaling factor
`k` in `Q_i^2 = k Q_i` to satisfy `(0 : ℤ) < k`. -/
theorem pos_of_isOrthogonalScaledProjFamily_of_isQuadFormPositiveOn {n : ℕ} [NeZero n] {k : ℤ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {y : ℝ → Fin n → ℝ} {J : Set ℝ}
    (hQ : IsOrthogonalScaledProjFamily k Q) (hpos : IsQuadFormPositiveOn Q y J)
    (hJ : J.Nonempty) : (0 : ℤ) < k := by
  obtain ⟨t, ht⟩ := hJ
  exact pos_of_isOrthogonalScaledProjFamily_at hQ hpos 0 ht

/-- Corollary of Assumptions 2 and 3 for `[NeZero n]` and nonempty `J`: `1 ≤ k`. -/
theorem one_le_of_isOrthogonalScaledProjFamily_of_isQuadFormPositiveOn {n : ℕ} [NeZero n] {k : ℤ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {y : ℝ → Fin n → ℝ} {J : Set ℝ}
    (hQ : IsOrthogonalScaledProjFamily k Q) (hpos : IsQuadFormPositiveOn Q y J)
    (hJ : J.Nonempty) : (1 : ℤ) ≤ k :=
  pos_of_isOrthogonalScaledProjFamily_of_isQuadFormPositiveOn hQ hpos hJ

/-- Corollary of Assumptions 2 and 3 for `[NeZero n]` and nonempty `J`: `(k : ℝ) ≠ 0`. -/
theorem cast_ne_zero_of_isOrthogonalScaledProjFamily_of_isQuadFormPositiveOn {n : ℕ} [NeZero n]
    {k : ℤ} {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {y : ℝ → Fin n → ℝ} {J : Set ℝ}
    (hQ : IsOrthogonalScaledProjFamily k Q) (hpos : IsQuadFormPositiveOn Q y J)
    (hJ : J.Nonempty) : (k : ℝ) ≠ 0 := by
  have hk : (0 : ℤ) < k :=
    pos_of_isOrthogonalScaledProjFamily_of_isQuadFormPositiveOn hQ hpos hJ
  exact Int.cast_ne_zero.mpr hk.ne'

/-- Corollary of Assumptions 2 and 3 for `[NeZero n]` and nonempty `J`: `2 * (k : ℝ) ≠ 0`. -/
theorem two_mul_cast_ne_zero_of_isOrthogonalScaledProjFamily_of_isQuadFormPositiveOn {n : ℕ}
    [NeZero n] {k : ℤ} {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {y : ℝ → Fin n → ℝ} {J : Set ℝ}
    (hQ : IsOrthogonalScaledProjFamily k Q) (hpos : IsQuadFormPositiveOn Q y J)
    (hJ : J.Nonempty) : 2 * (k : ℝ) ≠ 0 :=
  mul_ne_zero two_ne_zero
    (cast_ne_zero_of_isOrthogonalScaledProjFamily_of_isQuadFormPositiveOn hQ hpos hJ)

/-- Assumption 4: on `J`, the nonlinearity admits the output-dependent state-affine
representation `f(x(t), u(t)) = A(y(t), u(t)) x(t) + u(t) • B(y(t), u(t))`. -/
@[expose] def IsAffineInStateForm {n : ℕ} (A : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (y : ℝ → Fin n → ℝ) (u : ℝ → ℝ) (x : ℝ → Fin n → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, f (x t) (u t) = A (y t) (u t) *ᵥ x t + u t • B (y t) (u t)

/-- Explicit defining formula for `Papers.arxiv_2211_08827.IsAffineInStateForm`. -/
theorem isAffineInStateForm_def {n : ℕ} (A : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (y : ℝ → Fin n → ℝ) (u : ℝ → ℝ) (x : ℝ → Fin n → ℝ) (J : Set ℝ) :
    IsAffineInStateForm A B f y u x J =
      (∀ t ∈ J, f (x t) (u t) = A (y t) (u t) *ᵥ x t + u t • B (y t) (u t)) := rfl

/-- Unfolding equivalence for `Papers.arxiv_2211_08827.IsAffineInStateForm`. -/
@[simp, grind =]
theorem isAffineInStateForm_iff {n : ℕ} (A : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (y : ℝ → Fin n → ℝ) (u : ℝ → ℝ) (x : ℝ → Fin n → ℝ) (J : Set ℝ) :
    IsAffineInStateForm A B f y u x J ↔
      ∀ t ∈ J, f (x t) (u t) = A (y t) (u t) *ᵥ x t + u t • B (y t) (u t) := Iff.rfl

/-- Under Assumption 4, the plant differential equation along a solution `x` on `J` takes the
state-affine form `\dot{x}(t) = A(y(t), u(t)) x(t) + u(t) • B(y(t), u(t)) + \sum_i \theta_i(t)
Q_i x(t)`. -/
theorem hasDerivWithinAt_plant_of_isAffineInStateForm {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d : ℝ} {x y : ℝ → Fin n → ℝ} {J : Set ℝ}
    {A : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y J)
    (haff : IsAffineInStateForm A B f y u x J) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt x
      (A (y t) (u t) *ᵥ x t + u t • B (y t) (u t) + ∑ i : Fin n, θ i t • (Q i *ᵥ x t))
      J t := by
  rw [← (isAffineInStateForm_iff A B f y u x J).mp haff t ht]
  exact ((isDelayedPlantSolOn_iff _ _ _ _ _ _ _ _ _ _).mp hsol).1 t ht

end SystemAndAssumptions

/-! ### 2. Section 3.1: Preliminary Transformations on `Set.Ici d` -/

section PreliminaryTransformations

/-- The delayed state trajectory `x_d(t) = x(t - d)`. -/
@[expose] def delayedState {n : ℕ} (x : ℝ → Fin n → ℝ) (d t : ℝ) : Fin n → ℝ := x (t - d)

/-- Explicit defining formula for `Papers.arxiv_2211_08827.delayedState`. -/
theorem delayedState_def {n : ℕ} (x : ℝ → Fin n → ℝ) (d : ℝ) :
    delayedState x d = fun t ↦ x (t - d) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2211_08827.delayedState`. -/
@[simp, grind =]
theorem delayedState_apply {n : ℕ} (x : ℝ → Fin n → ℝ) (d t : ℝ) :
    delayedState x d t = x (t - d) := rfl

/-- The delayed control input `u_d(t) = u(t - d)`. -/
@[expose] def delayedInput (u : ℝ → ℝ) (d t : ℝ) : ℝ := u (t - d)

/-- Explicit defining formula for `Papers.arxiv_2211_08827.delayedInput`. -/
theorem delayedInput_def (u : ℝ → ℝ) (d : ℝ) :
    delayedInput u d = fun t ↦ u (t - d) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2211_08827.delayedInput`. -/
@[simp, grind =]
theorem delayedInput_apply (u : ℝ → ℝ) (d t : ℝ) :
    delayedInput u d t = u (t - d) := rfl

/-- The delayed known vector field `f_d(t) = f(x(t - d), u(t - d))`. -/
@[expose] def delayedNonlin {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → Fin n → ℝ)
    (u : ℝ → ℝ) (d t : ℝ) : Fin n → ℝ :=
  f (x (t - d)) (u (t - d))

/-- Explicit defining formula for `Papers.arxiv_2211_08827.delayedNonlin`. -/
theorem delayedNonlin_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → Fin n → ℝ)
    (u : ℝ → ℝ) (d : ℝ) :
    delayedNonlin f x u d = fun t ↦ f (x (t - d)) (u (t - d)) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2211_08827.delayedNonlin`. -/
@[simp, grind =]
theorem delayedNonlin_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → Fin n → ℝ)
    (u : ℝ → ℝ) (d t : ℝ) :
    delayedNonlin f x u d t = f (x (t - d)) (u (t - d)) := rfl

/-- The delayed unknown parameter `\eta_i(t) = \theta_i(t - d)`. -/
@[expose] def delayedParam {n : ℕ} (θ : Fin n → ℝ → ℝ) (d : ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  θ i (t - d)

/-- Explicit defining formula for `Papers.arxiv_2211_08827.delayedParam`. -/
theorem delayedParam_def {n : ℕ} (θ : Fin n → ℝ → ℝ) (d : ℝ) (i : Fin n) :
    delayedParam θ d i = fun t ↦ θ i (t - d) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2211_08827.delayedParam`. -/
@[simp, grind =]
theorem delayedParam_apply {n : ℕ} (θ : Fin n → ℝ → ℝ) (d : ℝ) (i : Fin n) (t : ℝ) :
    delayedParam θ d i t = θ i (t - d) := rfl

/-- Under Assumption 1 (`∀ s, C s = 1`), the delayed state `delayedState x d t` agrees with the
measured output `y t` for all `d ≤ t`. -/
theorem delayedState_eq_output {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d : ℝ} {x y : ℝ → Fin n → ℝ} {J : Set ℝ}
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y J)
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ)) {t : ℝ} (ht : d ≤ t) :
    delayedState x d t = y t :=
  (output_eq_of_isDelayedPlantSolOn hsol hC ht).symm

/-- Shifting a plant solution `x` on `Set.Ici 0` by delay `d` yields a `HasDerivWithinAt`
equation for `delayedState x d` on `Set.Ici d`. -/
theorem hasDerivWithinAt_delayedState {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {u : ℝ → ℝ} {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ} {d : ℝ}
    {x : ℝ → Fin n → ℝ}
    (hx : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (f (x s) (u s) + ∑ i : Fin n, θ i s • (Q i *ᵥ x s)) (Set.Ici 0) s)
    {t : ℝ} (ht : t ∈ Set.Ici d) :
    HasDerivWithinAt (delayedState x d)
      (delayedNonlin f x u d t + ∑ i : Fin n, delayedParam θ d i t • (Q i *ᵥ delayedState x d t))
      (Set.Ici d) t := by
  have hmaps : Set.MapsTo (delayMap d) (Set.Ici d) (Set.Ici 0) :=
    fun s hs ↦ (delayMap_nonneg_iff d s).mpr hs
  have hshift : HasDerivWithinAt (delayMap d) 1 (Set.Ici d) t := by
    rw [delayMap_def]
    exact ((hasDerivAt_id t).sub_const d).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (x ∘ delayMap d)
      ((1 : ℝ) • (f (x (t - d)) (u (t - d)) +
        ∑ i : Fin n, θ i (t - d) • (Q i *ᵥ x (t - d))))
      (Set.Ici d) t :=
    (hx (t - d) (hmaps ht)).scomp t hshift hmaps
  rw [delayedState_def]
  simpa only [one_smul, Function.comp_def, delayMap_apply, delayedNonlin_apply,
    delayedParam_apply] using hcomp

/-- Dot-notation wrapper deriving the delayed-state ODE on `Set.Ici d` directly from
`IsDelayedPlantSolOn` on `Set.Ici 0`. -/
theorem IsDelayedPlantSolOn.hasDerivWithinAt_delayedState {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d : ℝ} {x y : ℝ → Fin n → ℝ}
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Set.Ici 0))
    {t : ℝ} (ht : t ∈ Set.Ici d) :
    HasDerivWithinAt (delayedState x d)
      (delayedNonlin f x u d t + ∑ i : Fin n, delayedParam θ d i t • (Q i *ᵥ delayedState x d t))
      (Set.Ici d) t :=
  Papers.arxiv_2211_08827.hasDerivWithinAt_delayedState
    ((isDelayedPlantSolOn_iff _ _ _ _ _ _ _ _ _ _).mp hsol).1 ht

/-- Time-shifting a harmonic parameter family preserves `IsHarmonicParam`. -/
theorem isHarmonicParam_delayedParam {n : ℕ} {ω : Fin n → ℝ} {θ : Fin n → ℝ → ℝ}
    (hθ : IsHarmonicParam ω θ) (d : ℝ) :
    IsHarmonicParam ω (delayedParam θ d) := by
  rw [isHarmonicParam_iff_exists_sin_cos] at hθ
  rw [isHarmonicParam_iff]
  intro i
  obtain ⟨hωi, a₁, a₂, hrep⟩ := hθ i
  refine ⟨hωi, (ODE.isHarmonicOscillatorSol_iff_exists_cos_sin hωi.ne').mpr ?_⟩
  refine ⟨a₂ * Real.cos (ω i * d) - a₁ * Real.sin (ω i * d),
    a₁ * Real.cos (ω i * d) + a₂ * Real.sin (ω i * d), fun t ↦ ?_⟩
  rw [delayedParam_apply, hrep (t - d), mul_sub, Real.sin_sub, Real.cos_sub]
  simp only [smul_eq_mul]
  ring

/-- Sinusoidal representation of the delayed parameter `\eta_i(t) = \theta_i(t - d)` in terms of
`\omega_i (t - d)`. -/
theorem delayedParam_eq_sin_cos_of_isHarmonicParam {n : ℕ} {ω : Fin n → ℝ} {θ : Fin n → ℝ → ℝ}
    (hθ : IsHarmonicParam ω θ) (d : ℝ) :
    ∀ i : Fin n, ∃ a₁ a₂ : ℝ, ∀ t : ℝ,
      delayedParam θ d i t = a₁ * Real.sin (ω i * (t - d)) + a₂ * Real.cos (ω i * (t - d)) := by
  rw [isHarmonicParam_iff_exists_sin_cos] at hθ
  intro i
  obtain ⟨_, a₁, a₂, hrep⟩ := hθ i
  exact ⟨a₁, a₂, fun t ↦ hrep (t - d)⟩

/-- Quadratic output energy `\Psi_j(t) = y(t)^T Q_j y(t)`. -/
@[expose] def quadEnergy {n : ℕ} (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (y : ℝ → Fin n → ℝ)
    (j : Fin n) (t : ℝ) : ℝ :=
  y t ⬝ᵥ (Q j *ᵥ y t)

/-- Explicit defining formula for `Papers.arxiv_2211_08827.quadEnergy`. -/
theorem quadEnergy_def {n : ℕ} (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (y : ℝ → Fin n → ℝ)
    (j : Fin n) :
    quadEnergy Q y j = fun t ↦ y t ⬝ᵥ (Q j *ᵥ y t) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2211_08827.quadEnergy`. -/
@[simp, grind =]
theorem quadEnergy_apply {n : ℕ} (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (y : ℝ → Fin n → ℝ)
    (j : Fin n) (t : ℝ) :
    quadEnergy Q y j t = y t ⬝ᵥ (Q j *ᵥ y t) := rfl

/-- Under Assumption 1 (`∀ s, C s = 1`), `quadEnergy` evaluated on `delayedState x d` equals
`quadEnergy` on the output `y` for `d ≤ t`. -/
theorem quadEnergy_delayedState_eq_output {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {u : ℝ → ℝ} {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d : ℝ} {x y : ℝ → Fin n → ℝ} {J : Set ℝ}
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y J)
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ)) (j : Fin n) {t : ℝ} (ht : d ≤ t) :
    quadEnergy Q (delayedState x d) j t = quadEnergy Q y j t := by
  simp only [quadEnergy_apply, delayedState_eq_output hsol hC ht]

/-- Known bilinear drift coefficient `\alpha_j(t) = f_d(t)^T Q_j y(t) + y(t)^T Q_j f_d(t)`. -/
@[expose] def alphaCoeff {n : ℕ} (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (f_d y : ℝ → Fin n → ℝ)
    (j : Fin n) (t : ℝ) : ℝ :=
  f_d t ⬝ᵥ (Q j *ᵥ y t) + y t ⬝ᵥ (Q j *ᵥ f_d t)

/-- Explicit defining formula for `Papers.arxiv_2211_08827.alphaCoeff`. -/
theorem alphaCoeff_def {n : ℕ} (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (f_d y : ℝ → Fin n → ℝ)
    (j : Fin n) :
    alphaCoeff Q f_d y j = fun t ↦ f_d t ⬝ᵥ (Q j *ᵥ y t) + y t ⬝ᵥ (Q j *ᵥ f_d t) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2211_08827.alphaCoeff`. -/
@[simp, grind =]
theorem alphaCoeff_apply {n : ℕ} (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (f_d y : ℝ → Fin n → ℝ)
    (j : Fin n) (t : ℝ) :
    alphaCoeff Q f_d y j t = f_d t ⬝ᵥ (Q j *ᵥ y t) + y t ⬝ᵥ (Q j *ᵥ f_d t) := rfl

/-- When `(Q j)ᵀ = Q j`, `\alpha_j(t) = 2 (y(t)^T Q_j f_d(t))`. -/
theorem alphaCoeff_eq_two_mul_dotProduct {n : ℕ} {Q : Fin n → Matrix (Fin n) (Fin n) ℝ}
    {j : Fin n} (hQj : (Q j)ᵀ = Q j) (f_d y : ℝ → Fin n → ℝ) (t : ℝ) :
    alphaCoeff Q f_d y j t = 2 * (y t ⬝ᵥ (Q j *ᵥ f_d t)) := by
  have hsym : f_d t ⬝ᵥ (Q j *ᵥ y t) = y t ⬝ᵥ (Q j *ᵥ f_d t) := by
    calc
      f_d t ⬝ᵥ (Q j *ᵥ y t) = f_d t ⬝ᵥ ((Q j)ᵀ *ᵥ y t) := by rw [hQj]
      _ = y t ⬝ᵥ (Q j *ᵥ f_d t) := Matrix.dotProduct_transpose_mulVec (Q j) (f_d t) (y t)
  rw [alphaCoeff_apply, hsym, two_mul]

/-- Derivative of the quadratic form `quadEnergy Q y j` along any function `y` with
`HasDerivWithinAt y v s t`. -/
theorem hasDerivWithinAt_quadEnergy_of_hasDerivWithinAt {n : ℕ}
    (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) {y : ℝ → Fin n → ℝ} {v : Fin n → ℝ}
    {s : Set ℝ} {t : ℝ} (j : Fin n) (hy : HasDerivWithinAt y v s t) :
    HasDerivWithinAt (quadEnergy Q y j) (v ⬝ᵥ (Q j *ᵥ y t) + y t ⬝ᵥ (Q j *ᵥ v)) s t := by
  have hyc : ∀ p : Fin n, HasDerivWithinAt (fun z ↦ y z p) (v p) s t :=
    hasDerivWithinAt_pi.mp hy
  have hsum : HasDerivWithinAt
      (fun z ↦ ∑ p : Fin n, y z p * ∑ q : Fin n, Q j p q * y z q)
      (∑ p : Fin n, (v p * ∑ q : Fin n, Q j p q * y t q +
        y t p * ∑ q : Fin n, Q j p q * v q)) s t := by
    refine HasDerivWithinAt.fun_sum fun p _ ↦ ?_
    have hrow : HasDerivWithinAt (fun z ↦ ∑ q : Fin n, Q j p q * y z q)
        (∑ q : Fin n, Q j p q * v q) s t :=
      HasDerivWithinAt.fun_sum fun q _ ↦ (hyc q).const_mul (Q j p q)
    exact (hyc p).mul hrow
  have hfun : (fun z ↦ ∑ p : Fin n, y z p * ∑ q : Fin n, Q j p q * y z q) =
      quadEnergy Q y j := by
    funext z
    simp only [quadEnergy_apply, dotProduct, Matrix.mulVec]
  have hval : (∑ p : Fin n, (v p * ∑ q : Fin n, Q j p q * y t q +
        y t p * ∑ q : Fin n, Q j p q * v q)) =
      v ⬝ᵥ (Q j *ᵥ y t) + y t ⬝ᵥ (Q j *ᵥ v) := by
    rw [Finset.sum_add_distrib]
    simp only [dotProduct, Matrix.mulVec]
  rw [hfun, hval] at hsum
  exact hsum

private lemma hasDerivWithinAt_output_of_isDelayedPlantSolOn {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d : ℝ} {x y : ℝ → Fin n → ℝ}
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Set.Ici 0))
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ))
    {t : ℝ} (ht : t ∈ Set.Ici d) :
    HasDerivWithinAt y
      (delayedNonlin f x u d t + ∑ i : Fin n, delayedParam θ d i t • (Q i *ᵥ y t))
      (Set.Ici d) t := by
  have hy_eq : ∀ s ∈ Set.Ici d, y s = delayedState x d s :=
    fun s hs ↦ (delayedState_eq_output hsol hC hs).symm
  have hd := hsol.hasDerivWithinAt_delayedState ht
  rw [← hy_eq t ht] at hd
  exact hd.congr hy_eq (hy_eq t ht)

/-- Pre-simplification derivative identity for `\Psi_j` on `Set.Ici d` prior to applying
Assumption 2. -/
theorem hasDerivWithinAt_quadEnergy_sum {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d : ℝ} {x y : ℝ → Fin n → ℝ}
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Set.Ici 0))
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ))
    (j : Fin n) {t : ℝ} (ht : t ∈ Set.Ici d) :
    HasDerivWithinAt (quadEnergy Q y j)
      (alphaCoeff Q (delayedNonlin f x u d) y j t +
        ((∑ i : Fin n, delayedParam θ d i t • (Q i *ᵥ y t)) ⬝ᵥ (Q j *ᵥ y t) +
          y t ⬝ᵥ (Q j *ᵥ ∑ i : Fin n, delayedParam θ d i t • (Q i *ᵥ y t))))
      (Set.Ici d) t := by
  have hy := hasDerivWithinAt_output_of_isDelayedPlantSolOn hsol hC ht
  have hq := hasDerivWithinAt_quadEnergy_of_hasDerivWithinAt Q j hy
  have hval :
      (delayedNonlin f x u d t + ∑ i : Fin n, delayedParam θ d i t • (Q i *ᵥ y t)) ⬝ᵥ
          (Q j *ᵥ y t) +
        y t ⬝ᵥ
          (Q j *ᵥ (delayedNonlin f x u d t + ∑ i : Fin n, delayedParam θ d i t • (Q i *ᵥ y t))) =
      alphaCoeff Q (delayedNonlin f x u d) y j t +
        ((∑ i : Fin n, delayedParam θ d i t • (Q i *ᵥ y t)) ⬝ᵥ (Q j *ᵥ y t) +
          y t ⬝ᵥ (Q j *ᵥ ∑ i : Fin n, delayedParam θ d i t • (Q i *ᵥ y t))) := by
    rw [add_dotProduct, Matrix.mulVec_add, dotProduct_add, alphaCoeff_apply]
    ring
  rwa [hval] at hq

/-- Under Assumptions 1 and 2, the derivative of `\Psi_j` on `Set.Ici d` satisfies
`\dot{\Psi}_j = \alpha_j + 2 k \eta_j \Psi_j`. -/
theorem hasDerivWithinAt_quadEnergy {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d : ℝ} {x y : ℝ → Fin n → ℝ} {k : ℤ}
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Set.Ici 0))
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ))
    (hQ : IsOrthogonalScaledProjFamily k Q)
    (j : Fin n) {t : ℝ} (ht : t ∈ Set.Ici d) :
    HasDerivWithinAt (quadEnergy Q y j)
      (alphaCoeff Q (delayedNonlin f x u d) y j t +
        2 * (k : ℝ) * delayedParam θ d j t * quadEnergy Q y j t)
      (Set.Ici d) t := by
  rw [isOrthogonalScaledProjFamily_iff] at hQ
  have hraw := hasDerivWithinAt_quadEnergy_sum hsol hC j ht
  have hterm : ∀ i : Fin n,
      (delayedParam θ d i t • (Q i *ᵥ y t)) ⬝ᵥ (Q j *ᵥ y t) =
        if i = j then (k : ℝ) * delayedParam θ d j t * quadEnergy Q y j t else 0 := by
    intro i
    calc
      (delayedParam θ d i t • (Q i *ᵥ y t)) ⬝ᵥ (Q j *ᵥ y t)
          = delayedParam θ d i t * ((Q i *ᵥ y t) ⬝ᵥ (Q j *ᵥ y t)) := by
            rw [smul_dotProduct, smul_eq_mul]
      _ = delayedParam θ d i t * (y t ⬝ᵥ ((Q i)ᵀ *ᵥ (Q j *ᵥ y t))) := by
            rw [← Matrix.vecMul_transpose (Q i), ← Matrix.dotProduct_mulVec]
      _ = delayedParam θ d i t * (y t ⬝ᵥ ((Q i * Q j) *ᵥ y t)) := by
            rw [hQ.2.1 i, Matrix.mulVec_mulVec]
      _ = if i = j then (k : ℝ) * delayedParam θ d j t * quadEnergy Q y j t else 0 := by
            split_ifs with hij
            · rw [hij, hQ.2.2 j, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
                quadEnergy_apply]
              ring
            · rw [hQ.1 i j hij, Matrix.zero_mulVec, dotProduct_zero, mul_zero]
  have hleft :
      (∑ i : Fin n, delayedParam θ d i t • (Q i *ᵥ y t)) ⬝ᵥ (Q j *ᵥ y t) =
        (k : ℝ) * delayedParam θ d j t * quadEnergy Q y j t := by
    rw [sum_dotProduct]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have htermR : ∀ i : Fin n,
      y t ⬝ᵥ (Q j *ᵥ (delayedParam θ d i t • (Q i *ᵥ y t))) =
        if i = j then (k : ℝ) * delayedParam θ d j t * quadEnergy Q y j t else 0 := by
    intro i
    calc
      y t ⬝ᵥ (Q j *ᵥ (delayedParam θ d i t • (Q i *ᵥ y t)))
          = delayedParam θ d i t * (y t ⬝ᵥ ((Q j * Q i) *ᵥ y t)) := by
            rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Matrix.mulVec_mulVec]
      _ = if i = j then (k : ℝ) * delayedParam θ d j t * quadEnergy Q y j t else 0 := by
            split_ifs with hij
            · rw [hij, hQ.2.2 j, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
                quadEnergy_apply]
              ring
            · rw [hQ.1 j i (Ne.symm hij), Matrix.zero_mulVec, dotProduct_zero, mul_zero]
  have hright :
      y t ⬝ᵥ (Q j *ᵥ ∑ i : Fin n, delayedParam θ d i t • (Q i *ᵥ y t)) =
        (k : ℝ) * delayedParam θ d j t * quadEnergy Q y j t := by
    rw [Matrix.mulVec_sum, dotProduct_sum]
    simp only [htermR, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_eq :
      alphaCoeff Q (delayedNonlin f x u d) y j t +
          ((∑ i : Fin n, delayedParam θ d i t • (Q i *ᵥ y t)) ⬝ᵥ (Q j *ᵥ y t) +
            y t ⬝ᵥ (Q j *ᵥ ∑ i : Fin n, delayedParam θ d i t • (Q i *ᵥ y t))) =
        alphaCoeff Q (delayedNonlin f x u d) y j t +
          2 * (k : ℝ) * delayedParam θ d j t * quadEnergy Q y j t := by
    rw [hleft, hright]
    ring
  rwa [hsum_eq] at hraw

/-- Normalized drift ratio `\beta_j(t) = \alpha_j(t) / \Psi_j(t)`. -/
@[expose] noncomputable def betaCoeff {n : ℕ} (Q : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (f_d y : ℝ → Fin n → ℝ) (j : Fin n) (t : ℝ) : ℝ :=
  alphaCoeff Q f_d y j t / quadEnergy Q y j t

/-- Explicit defining formula for `Papers.arxiv_2211_08827.betaCoeff`. -/
theorem betaCoeff_def {n : ℕ} (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (f_d y : ℝ → Fin n → ℝ)
    (j : Fin n) :
    betaCoeff Q f_d y j = fun t ↦ alphaCoeff Q f_d y j t / quadEnergy Q y j t := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2211_08827.betaCoeff`. -/
@[simp, grind =]
theorem betaCoeff_apply {n : ℕ} (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (f_d y : ℝ → Fin n → ℝ)
    (j : Fin n) (t : ℝ) :
    betaCoeff Q f_d y j t = alphaCoeff Q f_d y j t / quadEnergy Q y j t := rfl

/-- Logarithmic quadratic energy `\xi_j(t) = \ln \Psi_j(t)`. -/
@[expose] noncomputable def logQuadEnergy {n : ℕ} (Q : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (y : ℝ → Fin n → ℝ) (j : Fin n) (t : ℝ) : ℝ :=
  Real.log (quadEnergy Q y j t)

/-- Explicit defining formula for `Papers.arxiv_2211_08827.logQuadEnergy`. -/
theorem logQuadEnergy_def {n : ℕ} (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (y : ℝ → Fin n → ℝ)
    (j : Fin n) :
    logQuadEnergy Q y j = fun t ↦ Real.log (quadEnergy Q y j t) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2211_08827.logQuadEnergy`. -/
@[simp, grind =]
theorem logQuadEnergy_apply {n : ℕ} (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (y : ℝ → Fin n → ℝ)
    (j : Fin n) (t : ℝ) :
    logQuadEnergy Q y j t = Real.log (quadEnergy Q y j t) := rfl

/-- Under Assumptions 1–3, `\xi_j = \ln \Psi_j` has derivative
`\beta_j + 2 k \eta_j` within `Set.Ici d` at every `t ∈ Set.Ici d`. -/
theorem hasDerivWithinAt_logQuadEnergy {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d : ℝ} {x y : ℝ → Fin n → ℝ} {k : ℤ}
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Set.Ici 0))
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ))
    (hQ : IsOrthogonalScaledProjFamily k Q)
    (hpos : IsQuadFormPositiveOn Q y (Set.Ici d))
    (j : Fin n) {t : ℝ} (ht : t ∈ Set.Ici d) :
    HasDerivWithinAt (logQuadEnergy Q y j)
      (betaCoeff Q (delayedNonlin f x u d) y j t + 2 * (k : ℝ) * delayedParam θ d j t)
      (Set.Ici d) t := by
  have hpsi_pos : 0 < quadEnergy Q y j t :=
    (isQuadFormPositiveOn_iff Q y (Set.Ici d)).mp hpos j t ht
  have hpsi_ne : quadEnergy Q y j t ≠ 0 := hpsi_pos.ne'
  have hlog := (hasDerivWithinAt_quadEnergy hsol hC hQ j ht).log hpsi_ne
  have hval :
      (alphaCoeff Q (delayedNonlin f x u d) y j t +
          2 * (k : ℝ) * delayedParam θ d j t * quadEnergy Q y j t) / quadEnergy Q y j t =
        betaCoeff Q (delayedNonlin f x u d) y j t + 2 * (k : ℝ) * delayedParam θ d j t := by
    rw [betaCoeff_apply, add_div, mul_div_cancel_right₀ _ hpsi_ne]
  rw [logQuadEnergy_def]
  rwa [hval] at hlog

/-- Algebraic inversion of `\dot{\xi}_j = \beta_j + 2 k \eta_j` from a given derivative on
`Set.Ici d` when `0 < k`. -/
theorem delayedParam_eq_div_two_mul_k_of_hasDerivWithinAt {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ} {d : ℝ}
    {x y : ℝ → Fin n → ℝ} {k : ℤ} (hk : (0 : ℤ) < k) (j : Fin n) {t : ℝ}
    (ht : t ∈ Set.Ici d)
    (hderiv : HasDerivWithinAt (logQuadEnergy Q y j)
      (betaCoeff Q (delayedNonlin f x u d) y j t + 2 * (k : ℝ) * delayedParam θ d j t)
      (Set.Ici d) t) :
    delayedParam θ d j t =
      (derivWithin (logQuadEnergy Q y j) (Set.Ici d) t -
        betaCoeff Q (delayedNonlin f x u d) y j t) / (2 * (k : ℝ)) := by
  have hk_ne : 2 * (k : ℝ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hk.ne')
  have hd : derivWithin (logQuadEnergy Q y j) (Set.Ici d) t =
      betaCoeff Q (delayedNonlin f x u d) y j t + 2 * (k : ℝ) * delayedParam θ d j t :=
    hderiv.derivWithin (uniqueDiffOn_Ici d t ht)
  rw [hd]
  field_simp [hk_ne]
  ring

/-- Recovery identity `\eta_j(t) = (\dot{\xi}_j(t) - \beta_j(t)) / (2 k)` on `Set.Ici d` under
Assumptions 1–3, where `0 < k` and `0 < quadEnergy Q y j t` are both guaranteed from the plant
assumptions. -/
theorem delayedParam_eq_div_two_mul_k {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d : ℝ} {x y : ℝ → Fin n → ℝ} {k : ℤ}
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Set.Ici 0))
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ))
    (hQ : IsOrthogonalScaledProjFamily k Q)
    (hpos : IsQuadFormPositiveOn Q y (Set.Ici d))
    (j : Fin n) {t : ℝ} (ht : t ∈ Set.Ici d) :
    delayedParam θ d j t =
      (derivWithin (logQuadEnergy Q y j) (Set.Ici d) t -
        betaCoeff Q (delayedNonlin f x u d) y j t) / (2 * (k : ℝ)) := by
  have hk : (0 : ℤ) < k := pos_of_isOrthogonalScaledProjFamily_at hQ hpos j ht
  exact delayedParam_eq_div_two_mul_k_of_hasDerivWithinAt hk j ht
    (hasDerivWithinAt_logQuadEnergy hsol hC hQ hpos j ht)

end PreliminaryTransformations

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Intended-domain non-vacuity witness in dimension `n = 2` with delay `d = 2` and scaling
`k = 1`, jointly satisfying the delayed plant equation, sinusoidal parameter dynamics, and all four
Assumptions 1–4 with non-constant harmonic parameters. -/
theorem exists_delayedPlant_assumptions_witness :
    ∃ (f : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)) (u : ℝ → ℝ)
      (Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (θ : Fin 2 → ℝ → ℝ)
      (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) (x y : ℝ → Fin 2 → ℝ)
      (ω : Fin 2 → ℝ) (k : ℤ)
      (A : (Fin 2 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (B : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)),
      0 < d ∧
      IsDelayedPlantSolOn 2 f u Q θ C d x y (Set.Ici 0) ∧
      IsHarmonicParam ω θ ∧
      (∀ s : ℝ, C s = 1) ∧
      IsOrthogonalScaledProjFamily k Q ∧
      IsQuadFormPositiveOn Q y (Set.Ici d) ∧
      IsAffineInStateForm A B f y u x (Set.Ici 0) ∧
      (0 : ℤ) < k ∧
      (∃ t : ℝ, θ 0 t ≠ 0) := by
  let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun i ↦ Matrix.of (fun r c : Fin 2 ↦ if r = i ∧ c = i then 1 else 0)
  let ω : Fin 2 → ℝ := fun _ ↦ 5
  let θ : Fin 2 → ℝ → ℝ := fun _ t ↦ Real.sin (5 * t)
  let x : ℝ → Fin 2 → ℝ := fun t _ ↦ Real.exp (-Real.cos (5 * t) / 5)
  let d : ℝ := 2
  let y : ℝ → Fin 2 → ℝ := fun t ↦ x (t - d)
  let f : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun _ _ ↦ 0
  let u : ℝ → ℝ := fun _ ↦ 0
  let C : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let A : (Fin 2 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
  let B : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun _ _ ↦ 0
  refine ⟨f, u, Q, θ, C, d, x, y, ω, 1, A, B, by norm_num, ?_, ?_, fun _ ↦ rfl, ?_, ?_, ?_,
    by decide, ⟨Real.pi / 10, ?_⟩⟩
  · refine ⟨fun t _ ↦ ?_, fun t _ ↦ by simp [C, y]⟩
    refine hasDerivWithinAt_pi.mpr fun j ↦ ?_
    have hinner : HasDerivAt (fun s : ℝ ↦ -Real.cos (5 * s) / 5) (Real.sin (5 * t)) t := by
      have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (5 * s)) (-Real.sin (5 * t) * 5) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ (5 : ℝ) * s) 5 t := by
          simpa using (hasDerivAt_id t).const_mul (5 : ℝ)
        simpa using hlin.cos
      convert (hc.neg.div_const (5 : ℝ)) using 1
      ring
    have hexp : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-Real.cos (5 * s) / 5))
        (Real.exp (-Real.cos (5 * t) / 5) * Real.sin (5 * t)) (Set.Ici 0) t :=
      (hinner.exp).hasDerivWithinAt
    have hsum : (f (x t) (u t) + ∑ i : Fin 2, θ i t • (Q i *ᵥ x t)) j =
        Real.exp (-Real.cos (5 * t) / 5) * Real.sin (5 * t) := by
      fin_cases j <;>
        simp [f, θ, Q, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    rwa [hsum]
  · rw [isHarmonicParam_iff_exists_sin_cos]
    intro i
    exact ⟨by norm_num, 1, 0, fun t ↦ by simp [θ, ω]⟩
  · refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · ext r c
      fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
        simp_all [Q, Matrix.mul_apply]
    · ext r c
      fin_cases i <;> fin_cases r <;> fin_cases c <;> simp [Q]
    · ext r c
      fin_cases i <;> fin_cases r <;> fin_cases c <;>
        simp [Q, Matrix.mul_apply]
  · intro i t _
    fin_cases i <;> simp [Q, y, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro t _
    simp [f, A, B, u]
  · have harg : 5 * (Real.pi / 10) = Real.pi / 2 := by ring
    simp [θ, harg]

/-- Sharpness witness: when `[NeZero n]` and `J.Nonempty`, `IsQuadFormPositiveOn Q y J` is
incompatible with `k = 0` in `IsOrthogonalScaledProjFamily`. -/
theorem not_isOrthogonalScaledProjFamily_zero_of_isQuadFormPositiveOn {n : ℕ} [NeZero n]
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {y : ℝ → Fin n → ℝ} {J : Set ℝ}
    (hpos : IsQuadFormPositiveOn Q y J) (hJ : J.Nonempty) :
    ¬ IsOrthogonalScaledProjFamily 0 Q := by
  intro hQ
  exact (pos_of_isOrthogonalScaledProjFamily_of_isQuadFormPositiveOn hQ hpos hJ).false

end Witnesses

end Papers.arxiv_2211_08827
