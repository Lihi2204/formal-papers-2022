module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Kolar, Johannes Diwold, Conrad
   Gstöttner, Markus Schöberl, "Discrete-time Flatness and Linearization along Trajectories",
   arXiv:2210.09247 (v1), https://arxiv.org/abs/2210.09247, DOI:
   https://doi.org/10.1016/j.ifacol.2023.10.1405. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2210_09247.LinearizationTheorem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Non-Flat Nonlinear System Example and Counterexample Witnesses

This module formalizes the three-state, two-input nonlinear discrete-time system example and
nonlinear statement-discrepancy counterexample witnesses under standard Lean axioms:

1. **Three-state, two-input nonlinear system**: `nonFlatSys`, smoothness, origin equilibrium, exact
   submersivity locus `Real.cos (p.1 0 - p.1 2) ≠ 0`, and submersivity along `(0, 0)`.
2. **Trajectory linearization and matrix annihilation**: explicit matrices `nonFlatLinStateMat` and
   `nonFlatLinInputMat`, agreement with `linStateMat` and `linInputMat`, and two-time annihilation
   `linStateMat nonFlatSys x u k₁ * linInputMat nonFlatSys x u k₂ = 0`.
3. **Linear and nonlinear non-reachability and non-flatness**: failure of linear steerability,
   uniform and pointwise linear reachability, global linear flatness, local flatness along any
   `(x, u)` or equilibrium `(x₀, u₀)`, and local nonlinear reachability via the control-independent
   invariant `x(k + 1)₀ - x(k + 1)₂ = -sin(x(k)₀ - x(k)₂)`.
4. **Statement-discrepancy counterexamples**: smooth submersive locally flat `2`-state `1`-input
   systems around `(0, 0)` refuting the uncontracted state-index sum and demonstrating
   compatibility of `A(k) B(k) = 0` with local flatness around an equilibrium.

## Main declarations

* `Papers.arxiv_2210_09247.nonFlatSys`, `Papers.arxiv_2210_09247.contDiff_nonFlatSys`,
  `Papers.arxiv_2210_09247.isEquilibrium_nonFlatSys_zero`,
  `Papers.arxiv_2210_09247.isSubmersiveAt_nonFlatSys_iff`,
  `Papers.arxiv_2210_09247.isSubmersiveAt_nonFlatSys_of_cos_ne_zero`,
  `Papers.arxiv_2210_09247.isSubmersiveAt_nonFlatSys_of_abs_sin_ne_one`,
  `Papers.arxiv_2210_09247.isSubmersiveAlong_nonFlatSys_zero`.
* `Papers.arxiv_2210_09247.nonFlatLinStateMat`, `Papers.arxiv_2210_09247.nonFlatLinInputMat`,
  `Papers.arxiv_2210_09247.linStateMat_nonFlatSys`,
  `Papers.arxiv_2210_09247.linInputMat_nonFlatSys`,
  `Papers.arxiv_2210_09247.nonFlatSys_linStateMat_mul_linInputMat_eq_zero`,
  `Papers.arxiv_2210_09247.nonFlatSys_linStateMat_mul_linInputMat_same`,
  `Papers.arxiv_2210_09247.nonFlatSys_linStateMat_succ_mul_linInputMat`.
* `Papers.arxiv_2210_09247.nonFlatSys_not_isLinearSteerableBetween`,
  `Papers.arxiv_2210_09247.nonFlatSys_not_isUniformlyLinearReachable`,
  `Papers.arxiv_2210_09247.nonFlatSys_not_isLinearReachable`,
  `Papers.arxiv_2210_09247.nonFlatSys_not_isLinearFlat`,
  `Papers.arxiv_2210_09247.nonFlatSys_not_isLocallyFlatAlong`,
  `Papers.arxiv_2210_09247.nonFlatSys_not_isLocallyFlatAroundEquilibrium`,
  `Papers.arxiv_2210_09247.nonFlatSys_state_diff_eq_iterate`,
  `Papers.arxiv_2210_09247.nonFlatSys_not_isLocallyReachable`.
* `exists_locallyFlatOutputAlong_refuting_uncontracted_state_index`,
  `exists_locallyFlatAroundEquilibrium_with_linStateMat_mul_linInputMat_eq_zero`.

## Source correspondence

`arXiv:2210.09247v1` (`IFAC_2023.tex`):
* Section 4.2 (, lines 728–751): nonlinear system (`nonFlatSys`),
  linearization (`nonFlatLinStateMat`, `nonFlatLinInputMat`, `linStateMat_nonFlatSys`,
  `linInputMat_nonFlatSys`), matrix annihilation (`nonFlatSys_linStateMat_mul_linInputMat_eq_zero`),
  non-reachability and non-flatness (`nonFlatSys_not_isLinearReachable`,
  `nonFlatSys_not_isLinearFlat`, `nonFlatSys_not_isLocallyFlatAlong`), and direct nonlinear
  non-reachability (`nonFlatSys_state_diff_eq_iterate`, `nonFlatSys_not_isLocallyReachable`).

## Formalization Notes

1. `arXiv:2210.09247v1` (`IFAC_2023.tex`, Section 3, line 623) prints the free row index `i` instead
   of the summation index `s` inside `F_{x,j}^{i,\alpha^j}`.
   `exists_locallyFlatOutputAlong_refuting_uncontracted_state_index` refutes the uncontracted sum at
   `k = 0, i = 0` on the smooth submersive `2`-state `1`-input shift system around `(0, 0)`.
2. `arXiv:2210.09247v1` (`IFAC_2023.tex`, Section 4.2, lines 740–743) infers non-reachability of
   the linearized time-varying system from `A(k) B(k) = 0` alone.
   `exists_locallyFlatAroundEquilibrium_with_linStateMat_mul_linInputMat_eq_zero` exhibits a
   smooth submersive `2`-periodic `2`-state `1`-input system locally flat around `(0, 0)` with
   `A(k) B(k) = 0` for all `k : ℤ`, whereas `nonFlatSys` also satisfies `A(k + 1) B(k) = 0`
   (`nonFlatSys_linStateMat_succ_mul_linInputMat`), which genuinely implies non-reachability.
-/

public section

noncomputable section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2210_09247

/-! ### 1. Three-state, two-input nonlinear system, smoothness, and submersivity -/

/-- Autonomous three-state, two-input discrete-time nonlinear control system mapping `(x, u)` to
`(-sin(x₀ - x₂) + u₁, (1 - sin(x₀ - x₂)) u₀, u₁)`. -/
def nonFlatSys (_k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) : Fin 3 → ℝ
  | ⟨0, _⟩ => -Real.sin (p.1 0 - p.1 2) + p.2 1
  | ⟨1, _⟩ => (1 - Real.sin (p.1 0 - p.1 2)) * p.2 0
  | ⟨2, _⟩ => p.2 1

/-- Function-level definitional characterization of `nonFlatSys`. -/
theorem nonFlatSys_def (k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    nonFlatSys k p = fun
      | ⟨0, _⟩ => -Real.sin (p.1 0 - p.1 2) + p.2 1
      | ⟨1, _⟩ => (1 - Real.sin (p.1 0 - p.1 2)) * p.2 0
      | ⟨2, _⟩ => p.2 1 := by rfl

/-- First state-component evaluation of `nonFlatSys`. -/
@[simp, grind =]
theorem nonFlatSys_apply_zero (k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    nonFlatSys k p 0 = -Real.sin (p.1 0 - p.1 2) + p.2 1 := by rfl

/-- Second state-component evaluation of `nonFlatSys`. -/
@[simp, grind =]
theorem nonFlatSys_apply_one (k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    nonFlatSys k p 1 = (1 - Real.sin (p.1 0 - p.1 2)) * p.2 0 := by rfl

/-- Third state-component evaluation of `nonFlatSys`. -/
@[simp, grind =]
theorem nonFlatSys_apply_two (k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    nonFlatSys k p 2 = p.2 1 := by rfl

private def nonFlatProjX (j : Fin 3) : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))

private def nonFlatProjU (j : Fin 2) : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))

/-- Smoothness (`C^∞`) of `nonFlatSys k` for every time step `k : ℤ`. -/
theorem contDiff_nonFlatSys (k : ℤ) : ContDiff ℝ ⊤ (nonFlatSys k) := by
  refine contDiff_pi.2 fun i ↦ ?_
  have hsin : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ Real.sin (p.1 0 - p.1 2)) :=
    Real.contDiff_sin.comp ((nonFlatProjX 0).contDiff.sub (nonFlatProjX 2).contDiff)
  match i with
  | ⟨0, _⟩ => exact hsin.neg.add (nonFlatProjU 1).contDiff
  | ⟨1, _⟩ => exact (contDiff_const.sub hsin).mul (nonFlatProjU 0).contDiff
  | ⟨2, _⟩ => exact (nonFlatProjU 1).contDiff

/-- The origin `(0, 0)` is an equilibrium of `nonFlatSys`. -/
theorem isEquilibrium_nonFlatSys_zero : IsEquilibrium nonFlatSys 0 0 := fun _ ↦ by
  ext i; fin_cases i <;> simp

private lemma fderiv_nonFlatSys_apply (k : ℤ) (p dp : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    fderiv ℝ (nonFlatSys k) p dp 0 = -Real.cos (p.1 0 - p.1 2) * (dp.1 0 - dp.1 2) + dp.2 1 ∧
      fderiv ℝ (nonFlatSys k) p dp 1 = (1 - Real.sin (p.1 0 - p.1 2)) * dp.2 0 -
        Real.cos (p.1 0 - p.1 2) * (dp.1 0 - dp.1 2) * p.2 0 ∧
      fderiv ℝ (nonFlatSys k) p dp 2 = dp.2 1 := by
  have hθ : HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ q.1 0 - q.1 2)
      (nonFlatProjX 0 - nonFlatProjX 2) p :=
    (nonFlatProjX 0).hasFDerivAt.fun_sub (nonFlatProjX 2).hasFDerivAt
  have hsin' := (Real.hasDerivAt_sin (p.1 0 - p.1 2)).comp_hasFDerivAt p hθ
  have hsin : HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ Real.sin (q.1 0 - q.1 2))
      (Real.cos (p.1 0 - p.1 2) • (nonFlatProjX 0 - nonFlatProjX 2)) p := hsin'
  have h2 : HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ q.2 1) (nonFlatProjU 1) p :=
    (nonFlatProjU 1).hasFDerivAt
  have hu0 : HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ q.2 0) (nonFlatProjU 0) p :=
    (nonFlatProjU 0).hasFDerivAt
  have h0 := hsin.fun_neg.fun_add h2
  have h1 := ((hasFDerivAt_const (1 : ℝ) p).fun_sub hsin).fun_mul hu0
  have hpi : HasFDerivAt (nonFlatSys k)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        match i with
        | ⟨0, _⟩ => -(Real.cos (p.1 0 - p.1 2) • (nonFlatProjX 0 - nonFlatProjX 2)) + nonFlatProjU 1
        | ⟨1, _⟩ => (1 - Real.sin (p.1 0 - p.1 2)) • nonFlatProjU 0 +
            p.2 0 • (0 - Real.cos (p.1 0 - p.1 2) • (nonFlatProjX 0 - nonFlatProjX 2))
        | ⟨2, _⟩ => nonFlatProjU 1) p :=
    hasFDerivAt_pi.2 fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2
  rw [hpi.fderiv]
  refine ⟨by simp [nonFlatProjX, nonFlatProjU], ?_, rfl⟩
  simp [nonFlatProjX, nonFlatProjU]; ring

private lemma one_sub_sin_ne_zero_of_cos_ne_zero {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    1 - Real.sin θ ≠ 0 := fun hsub ↦ by
  have hsin : Real.sin θ = 1 := by linarith
  have hsq := Real.sin_sq_add_cos_sq θ
  rw [hsin, one_pow] at hsq
  exact hcos (sq_eq_zero_iff.mp (by linarith : Real.cos θ ^ 2 = 0))

/-- Necessary and sufficient condition for submersivity of `nonFlatSys k` at `p`: the state-input
Jacobian is surjective if and only if `Real.cos (p.1 0 - p.1 2) ≠ 0`. -/
theorem isSubmersiveAt_nonFlatSys_iff (k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    IsSubmersiveAt (nonFlatSys k) p ↔ Real.cos (p.1 0 - p.1 2) ≠ 0 := by
  rw [isSubmersiveAt_iff]
  constructor
  · rintro ⟨_, hsurj⟩ hcos
    obtain ⟨dp, hdp⟩ := hsurj (fun i ↦ if i = 0 then 1 else 0)
    obtain ⟨h0, _, h2⟩ := fderiv_nonFlatSys_apply k p dp
    have hv0 : fderiv ℝ (nonFlatSys k) p dp 0 = 1 := by rw [hdp]; simp
    have hv2 : fderiv ℝ (nonFlatSys k) p dp 2 = 0 := by rw [hdp]; simp
    rw [hcos, neg_zero, zero_mul, zero_add] at h0; linarith
  · intro hcos
    refine ⟨(contDiff_nonFlatSys k).contDiffAt, fun v ↦ ?_⟩
    set θ := p.1 0 - p.1 2
    have h1sin : 1 - Real.sin θ ≠ 0 := one_sub_sin_ne_zero_of_cos_ne_zero hcos
    let dx : Fin 3 → ℝ | ⟨0, _⟩ => -(v 0 - v 2) / Real.cos θ | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0
    let du : Fin 2 → ℝ | ⟨0, _⟩ => (v 1 - (v 0 - v 2) * p.2 0) / (1 - Real.sin θ) | ⟨1, _⟩ => v 2
    refine ⟨(dx, du), ?_⟩
    obtain ⟨h0, h1, h2⟩ := fderiv_nonFlatSys_apply k p (dx, du)
    ext i; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [h0]; dsimp [dx, du, θ] at *; field_simp [hcos]; ring
    · rw [h1]; dsimp [dx, du, θ] at *; field_simp [hcos, h1sin]; ring
    · exact h2

/-- Pointwise submersivity of `nonFlatSys k` whenever `Real.cos (p.1 0 - p.1 2) ≠ 0`. -/
theorem isSubmersiveAt_nonFlatSys_of_cos_ne_zero {k : ℤ} {p : (Fin 3 → ℝ) × (Fin 2 → ℝ)}
    (hcos : Real.cos (p.1 0 - p.1 2) ≠ 0) : IsSubmersiveAt (nonFlatSys k) p :=
  (isSubmersiveAt_nonFlatSys_iff k p).2 hcos

/-- Pointwise submersivity of `nonFlatSys k` whenever `|Real.sin (p.1 0 - p.1 2)| ≠ 1`. -/
theorem isSubmersiveAt_nonFlatSys_of_abs_sin_ne_one {k : ℤ} {p : (Fin 3 → ℝ) × (Fin 2 → ℝ)}
    (hsin : |Real.sin (p.1 0 - p.1 2)| ≠ 1) : IsSubmersiveAt (nonFlatSys k) p := by
  refine isSubmersiveAt_nonFlatSys_of_cos_ne_zero fun hcos ↦ hsin ?_
  have hsq := Real.sin_sq_add_cos_sq (p.1 0 - p.1 2)
  have h1 : |Real.sin (p.1 0 - p.1 2)| ^ 2 = 1 ^ 2 := by rw [sq_abs, hcos] at *; linarith
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp h1

/-- Submersivity of `nonFlatSys` along the zero equilibrium trajectory `(0, 0)`. -/
theorem isSubmersiveAlong_nonFlatSys_zero : IsSubmersiveAlong nonFlatSys 0 0 := fun _ ↦
  isSubmersiveAt_nonFlatSys_of_cos_ne_zero (by simp)

/-! ### 2. Linearization along an arbitrary trajectory and matrix annihilation -/

/-- Explicit `3 × 3` linearized state matrix `A(k)` of `nonFlatSys` along `(x, u)`. -/
def nonFlatLinStateMat (x : ℤ → Fin 3 → ℝ) (u : ℤ → Fin 2 → ℝ) (k : ℤ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun
    | ⟨0, _⟩, ⟨0, _⟩ => -Real.cos (x k 0 - x k 2) | ⟨0, _⟩, ⟨1, _⟩ => 0
    | ⟨0, _⟩, ⟨2, _⟩ => Real.cos (x k 0 - x k 2)
    | ⟨1, _⟩, ⟨0, _⟩ => -Real.cos (x k 0 - x k 2) * u k 0 | ⟨1, _⟩, ⟨1, _⟩ => 0
    | ⟨1, _⟩, ⟨2, _⟩ => Real.cos (x k 0 - x k 2) * u k 0
    | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 0 | ⟨2, _⟩, ⟨2, _⟩ => 0

/-- Definitional characterization of `nonFlatLinStateMat`. -/
theorem nonFlatLinStateMat_def (x : ℤ → Fin 3 → ℝ) (u : ℤ → Fin 2 → ℝ) (k : ℤ) :
    nonFlatLinStateMat x u k = Matrix.of fun
      | ⟨0, _⟩, ⟨0, _⟩ => -Real.cos (x k 0 - x k 2) | ⟨0, _⟩, ⟨1, _⟩ => 0
      | ⟨0, _⟩, ⟨2, _⟩ => Real.cos (x k 0 - x k 2)
      | ⟨1, _⟩, ⟨0, _⟩ => -Real.cos (x k 0 - x k 2) * u k 0 | ⟨1, _⟩, ⟨1, _⟩ => 0
      | ⟨1, _⟩, ⟨2, _⟩ => Real.cos (x k 0 - x k 2) * u k 0
      | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 0 | ⟨2, _⟩, ⟨2, _⟩ => 0 := by rfl

/-- Explicit `3 × 2` linearized input matrix `B(k)` of `nonFlatSys` along `(x, u)`. -/
def nonFlatLinInputMat (x : ℤ → Fin 3 → ℝ) (k : ℤ) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun
    | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 1 - Real.sin (x k 0 - x k 2) | ⟨1, _⟩, ⟨1, _⟩ => 0
    | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 1

/-- Definitional characterization of `nonFlatLinInputMat`. -/
theorem nonFlatLinInputMat_def (x : ℤ → Fin 3 → ℝ) (k : ℤ) :
    nonFlatLinInputMat x k = Matrix.of fun
      | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1
      | ⟨1, _⟩, ⟨0, _⟩ => 1 - Real.sin (x k 0 - x k 2) | ⟨1, _⟩, ⟨1, _⟩ => 0
      | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 1 := by rfl

/-- The state Jacobian `linStateMat nonFlatSys x u k` agrees with `nonFlatLinStateMat x u k` for
every sequence `(x, u)` and time `k : ℤ`. -/
theorem linStateMat_nonFlatSys (x : ℤ → Fin 3 → ℝ) (u : ℤ → Fin 2 → ℝ) (k : ℤ) :
    linStateMat nonFlatSys x u k = nonFlatLinStateMat x u k := by
  ext i j; rw [linStateMat_apply]
  obtain ⟨h0, h1, h2⟩ := fderiv_nonFlatSys_apply k (x k, u k) (Pi.single j 1, 0)
  fin_cases i <;> fin_cases j <;> simp_all [nonFlatLinStateMat_def]

/-- The input Jacobian `linInputMat nonFlatSys x u k` agrees with `nonFlatLinInputMat x k` for
every sequence `(x, u)` and time `k : ℤ`. -/
theorem linInputMat_nonFlatSys (x : ℤ → Fin 3 → ℝ) (u : ℤ → Fin 2 → ℝ) (k : ℤ) :
    linInputMat nonFlatSys x u k = nonFlatLinInputMat x k := by
  ext i j; rw [linInputMat_apply]
  obtain ⟨h0, h1, h2⟩ := fderiv_nonFlatSys_apply k (x k, u k) (0, Pi.single j 1)
  fin_cases i <;> fin_cases j <;> simp_all [nonFlatLinInputMat_def]

/-- Universal two-time annihilation `A(k₁) B(k₂) = 0` for the linearization of `nonFlatSys` along
any sequence `(x, u)` and any times `k₁, k₂ : ℤ`. -/
theorem nonFlatSys_linStateMat_mul_linInputMat_eq_zero
    (x : ℤ → Fin 3 → ℝ) (u : ℤ → Fin 2 → ℝ) (k₁ k₂ : ℤ) :
    linStateMat nonFlatSys x u k₁ * linInputMat nonFlatSys x u k₂ = 0 := by
  rw [linStateMat_nonFlatSys, linInputMat_nonFlatSys]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nonFlatLinStateMat_def, nonFlatLinInputMat_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- Same-step annihilation `A(k) B(k) = 0` for the linearization of `nonFlatSys`. -/
theorem nonFlatSys_linStateMat_mul_linInputMat_same
    (x : ℤ → Fin 3 → ℝ) (u : ℤ → Fin 2 → ℝ) (k : ℤ) :
    linStateMat nonFlatSys x u k * linInputMat nonFlatSys x u k = 0 :=
  nonFlatSys_linStateMat_mul_linInputMat_eq_zero x u k k

/-- Adjacent-step annihilation `A(k + 1) B(k) = 0` for the linearization of `nonFlatSys`. -/
theorem nonFlatSys_linStateMat_succ_mul_linInputMat
    (x : ℤ → Fin 3 → ℝ) (u : ℤ → Fin 2 → ℝ) (k : ℤ) :
    linStateMat nonFlatSys x u (k + 1) * linInputMat nonFlatSys x u k = 0 :=
  nonFlatSys_linStateMat_mul_linInputMat_eq_zero x u (k + 1) k

/-! ### 3. Linear and nonlinear non-reachability and non-flatness -/

/-- No pair of times `(k_i, k_f)` admits state-to-state linear steering for the linearization of
`nonFlatSys` along `(x, u)`. -/
theorem nonFlatSys_not_isLinearSteerableBetween
    (x : ℤ → Fin 3 → ℝ) (u : ℤ → Fin 2 → ℝ) (k_i k_f : ℤ) :
    ¬ IsLinearSteerableBetween (linStateMat nonFlatSys x u) (linInputMat nonFlatSys x u)
        k_i k_f :=
  not_isLinearSteerableBetween_of_mul_succ_eq_zero (by omega : 2 < 3)
    (nonFlatSys_linStateMat_succ_mul_linInputMat x u)

/-- The linearization of `nonFlatSys` along any `(x, u)` is not uniformly linearly reachable. -/
theorem nonFlatSys_not_isUniformlyLinearReachable (x : ℤ → Fin 3 → ℝ) (u : ℤ → Fin 2 → ℝ) :
    ¬ IsUniformlyLinearReachable (linStateMat nonFlatSys x u) (linInputMat nonFlatSys x u) :=
  not_isUniformlyLinearReachable_of_mul_succ_eq_zero (by omega : 2 < 3)
    (nonFlatSys_linStateMat_succ_mul_linInputMat x u)

/-- The linearization of `nonFlatSys` along any `(x, u)` is not pointwise linearly reachable, even
when the step horizon `N` is allowed to depend on the target state. -/
theorem nonFlatSys_not_isLinearReachable (x : ℤ → Fin 3 → ℝ) (u : ℤ → Fin 2 → ℝ) :
    ¬ IsLinearReachable (linStateMat nonFlatSys x u) (linInputMat nonFlatSys x u) := by
  intro hreach
  obtain ⟨N, Δu, hN⟩ := hreach 0 0 (fun i ↦ if i = 0 then 1 else 0)
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · have h0 := congr_fun hN 0; simp at h0
  · rw [Matrix.discreteTimeVaryingRollout_zero_of_mul_succ_eq_zero
      (nonFlatSys_linStateMat_succ_mul_linInputMat x u) 0 Δu hpos, zero_add, linInputMat_nonFlatSys]
      at hN
    have hc0 := congr_fun hN 0; have hc2 := congr_fun hN 2
    simp [nonFlatLinInputMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hc0 hc2; linarith

/-- The linearization of `nonFlatSys` along any `(x, u)` is not globally linearly flat. -/
theorem nonFlatSys_not_isLinearFlat (x : ℤ → Fin 3 → ℝ) (u : ℤ → Fin 2 → ℝ) :
    ¬ IsLinearFlat (linStateMat nonFlatSys x u) (linInputMat nonFlatSys x u) :=
  not_isLinearFlat_of_mul_succ_eq_zero (by omega : 2 < 3)
    (nonFlatSys_linStateMat_succ_mul_linInputMat x u)

/-- `nonFlatSys` is not locally flat along any state-input sequence `(x, u)`. -/
theorem nonFlatSys_not_isLocallyFlatAlong (x : ℤ → Fin 3 → ℝ) (u : ℤ → Fin 2 → ℝ) :
    ¬ IsLocallyFlatAlong nonFlatSys x u :=
  not_isLocallyFlatAlong_of_mul_succ_eq_zero (by omega : 2 < 3)
    (nonFlatSys_linStateMat_succ_mul_linInputMat x u)

/-- `nonFlatSys` is not locally flat around any candidate equilibrium `(x₀, u₀)`. -/
theorem nonFlatSys_not_isLocallyFlatAroundEquilibrium (x₀ : Fin 3 → ℝ) (u₀ : Fin 2 → ℝ) :
    ¬ IsLocallyFlatAroundEquilibrium nonFlatSys x₀ u₀ :=
  not_isLocallyFlatAroundEquilibrium_of_mul_succ_eq_zero (by omega : 2 < 3)
    (nonFlatSys_linStateMat_succ_mul_linInputMat (fun _ ↦ x₀) (fun _ ↦ u₀))

/-- Along every finite-horizon solution of `nonFlatSys` on `[k_i, k_f]`, the difference
`x' k_f 0 - x' k_f 2` equals the `(k_f - k_i)`-fold iterate of `s ↦ -Real.sin s` applied to
`x' k_i 0 - x' k_i 2`, independently of the input sequence `u'`. -/
theorem nonFlatSys_state_diff_eq_iterate {k_i k_f : ℤ} (hk : k_i ≤ k_f)
    {x' : ℤ → Fin 3 → ℝ} {u' : ℤ → Fin 2 → ℝ}
    (hx' : ∀ t : ℤ, k_i ≤ t → t < k_f → x' (t + 1) = nonFlatSys t (x' t, u' t)) :
    x' k_f 0 - x' k_f 2 =
      ((fun s : ℝ ↦ -Real.sin s)^[(k_f - k_i).toNat]) (x' k_i 0 - x' k_i 2) := by
  have hstep : ∀ d : ℕ, d ≤ (k_f - k_i).toNat → x' (k_i + d) 0 - x' (k_i + d) 2 =
      ((fun s : ℝ ↦ -Real.sin s)^[d]) (x' k_i 0 - x' k_i 2) := fun d hd ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have hxt := hx' (k_i + d) (by omega) (by omega)
      have hcast : k_i + ((d + 1 : ℕ) : ℤ) = k_i + (d : ℤ) + 1 := by push_cast; ring
      rw [hcast, hxt, nonFlatSys_apply_zero, nonFlatSys_apply_two, add_sub_cancel_right,
        Function.iterate_succ_apply', ih (by omega)]
  have hfinal := hstep (k_f - k_i).toNat le_rfl
  rwa [show k_i + ((k_f - k_i).toNat : ℤ) = k_f by omega] at hfinal

/-- `nonFlatSys` is not locally reachable along any state sequence `x`. -/
theorem nonFlatSys_not_isLocallyReachable (x : ℤ → Fin 3 → ℝ) :
    ¬ IsLocallyReachable nonFlatSys x := by
  rw [isLocallyReachable_def]; rintro ⟨rHorizon, hreach⟩
  rw [isLocallyReachableWithHorizon_def] at hreach; set k_f : ℤ := (rHorizon : ℤ)
  obtain ⟨U_i, hU_i, U_f, hU_f, hsteer⟩ := hreach 0 k_f (by omega)
  have hxi : x 0 ∈ U_i := mem_of_mem_nhds hU_i
  let γ : ℝ → (Fin 3 → ℝ) := fun ε ↦ x k_f + Pi.single 0 ε
  have hγ_cont : Continuous γ := continuous_const.add (continuous_pi fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simpa using continuous_id'
    · simpa [Pi.single_eq_of_ne hi] using continuous_const)
  have hγ0 : γ 0 = x k_f := by ext i; simp [γ]
  have hpre : γ ⁻¹' U_f ∈ 𝓝 (0 : ℝ) := hγ_cont.continuousAt.preimage_mem_nhds (hγ0 ▸ hU_f)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have h0_mem : γ 0 ∈ U_f := hγ0 ▸ mem_of_mem_nhds hU_f
  have hhalf_mem : γ (δ / 2) ∈ U_f := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith)
  obtain ⟨x₁, u₁, hx₁_i, hx₁_f, hx₁_step⟩ := hsteer (x 0) hxi (γ 0) h0_mem
  obtain ⟨x₂, u₂, hx₂_i, hx₂_f, hx₂_step⟩ := hsteer (x 0) hxi (γ (δ / 2)) hhalf_mem
  have hdiff₁ := nonFlatSys_state_diff_eq_iterate (by omega : (0 : ℤ) ≤ k_f) hx₁_step
  have hdiff₂ := nonFlatSys_state_diff_eq_iterate (by omega : (0 : ℤ) ≤ k_f) hx₂_step
  rw [hx₁_i, hx₁_f] at hdiff₁; rw [hx₂_i, hx₂_f] at hdiff₂
  have heq : γ (δ / 2) 0 - γ (δ / 2) 2 = γ 0 0 - γ 0 2 := hdiff₂.trans hdiff₁.symm
  simp only [γ, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), add_zero] at heq
  linarith

/-! ### 4. Genuine-carrier nonlinear counterexample witnesses -/

private abbrev proj2X (i : Fin 2) : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))

private abbrev proj2U : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
    (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))

private abbrev projShiftX (i : Fin 2) : ShiftCoord 2 1 0 0 →L[ℝ] (Fin 1 → ℝ) :=
  ContinuousLinearMap.pi fun _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin 0 → Fin 1 → ℝ) _))

private def shiftFuCLM : FlatJet 1 (fun _ ↦ 2) →L[ℝ] (Fin 1 → ℝ) :=
  ContinuousLinearMap.pi fun _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin 3 → ℝ) 0)

section CounterexampleA

private def shiftSysCLM : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun | ⟨0, _⟩ => proj2X 1 | ⟨1, _⟩ => proj2U

private def shiftExtCLM : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (Fin 1 → ℝ) :=
  ContinuousLinearMap.pi fun _ ↦ proj2X 0

private def shiftInvCLM : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ((Fin 2 → ℝ) × (Fin 1 → ℝ)) :=
  (ContinuousLinearMap.pi fun | ⟨0, _⟩ => proj2U | ⟨1, _⟩ => proj2X 0).prod
    (ContinuousLinearMap.pi fun _ ↦ proj2X 1)

private def shiftPhiCLM : ShiftCoord 2 1 0 0 →L[ℝ] (Fin 1 → ℝ) := projShiftX 0

private def shiftFxCLM : FlatStateJet 1 (fun _ ↦ 2) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin 2 → ℝ) 0)

private lemma shiftSys_isLocallyFlatOutputAlong :
    IsLocallyFlatOutputAlong (fun _ ↦ shiftSysCLM) (fun _ ↦ shiftExtCLM) 0 0 0 0 (fun _ ↦ 2)
      (fun _ ↦ shiftPhiCLM) (fun _ ↦ shiftFxCLM) (fun _ ↦ shiftFuCLM) where
  is_trajectory _ := shiftSysCLM.map_zero.symm
  is_extension _ := by
    refine ⟨shiftSysCLM.contDiff.contDiffAt, shiftExtCLM.contDiff.contDiffAt, ?_⟩
    let P := shiftSysCLM.prod shiftExtCLM
    let e : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) ≃L[ℝ] ((Fin 2 → ℝ) × (Fin 1 → ℝ)) :=
      ContinuousLinearEquiv.equivOfInverse P shiftInvCLM
        (fun q ↦ Prod.ext (by ext i; fin_cases i <;> rfl) (by ext j; fin_cases j; rfl))
        (fun y ↦ Prod.ext (by ext i; fin_cases i <;> rfl) (by ext j; fin_cases j; rfl))
    have hfeq : (fun q ↦ (shiftSysCLM q, shiftExtCLM q)) = ⇑P := rfl
    rw [hfeq, P.fderiv]; exact ⟨e, rfl⟩
  phi_smooth _ := shiftPhiCLM.contDiff.contDiffAt
  fx_smooth _ := shiftFxCLM.contDiff.contDiffAt
  fu_smooth _ := shiftFuCLM.contDiff.contDiffAt
  identity_state _ := Filter.Eventually.of_forall fun _ ↦ by
    ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [shiftFxCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, shiftFlatOutputState_def] <;> rfl
  identity_input _ := Filter.Eventually.of_forall fun _ ↦ by
    ext j; obtain rfl := Fin.eq_zero j
    simp only [shiftFuCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, shiftFlatOutputJet_def]; rfl
  param_identity _ := Filter.Eventually.of_forall fun _ ↦ by
    ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
  inverse_identity _ := Filter.Eventually.of_forall fun _ ↦ by
    ext j; obtain rfl := Fin.eq_zero j; rfl

/-- Smooth submersive `2`-state `1`-input shift system around `(0, 0)` witnessing local flatness
while refuting the uncontracted state-index expression where the summation index `s` is replaced by
the row index `i = 0` inside `partialFlatState` at `k = 0`. -/
theorem exists_locallyFlatOutputAlong_refuting_uncontracted_state_index :
    ∃ (f : ℤ → (Fin 2 → ℝ) × (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (g : ℤ → (Fin 2 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (φ : ℤ → ShiftCoord 2 1 0 0 → (Fin 1 → ℝ))
      (F_x : ℤ → FlatStateJet 1 (fun _ ↦ 2) → (Fin 2 → ℝ))
      (F_u : ℤ → FlatJet 1 (fun _ ↦ 2) → (Fin 1 → ℝ)),
      (∀ k : ℤ, ContDiff ℝ ⊤ (f k)) ∧ IsEquilibrium f 0 0 ∧ IsSubmersiveAlong f 0 0 ∧
      IsLocallyFlatOutputAlong f g 0 0 0 0 (fun _ ↦ 2) φ F_x F_u ∧
      ∃ Δy : FlatJet 1 (fun _ ↦ 2),
        let r : Fin 1 → ℕ := fun _ ↦ 2
        let y₀ := flatOutputTraj g 0 0 φ
        (∑ j : Fin 1, ∑ α : Fin (r j),
          partialFlatState (F_x (0 + 1)) (flatStateJetTraj r y₀ (0 + 1)) 0 j α * Δy j α.succ) ≠
          (∑ s : Fin 2, linStateMat f 0 0 0 0 s * ∑ j : Fin 1, ∑ α : Fin (r j),
              partialFlatState (F_x 0) (flatStateJetTraj r y₀ 0) 0 j α * Δy j α.castSucc) +
          (∑ l : Fin 1, linInputMat f 0 0 0 0 l * ∑ j : Fin 1, ∑ α : Fin (r j + 1),
              partialFlatInput (F_u 0) (flatJetTraj r y₀ 0) l j α * Δy j α) := by
  refine ⟨fun _ ↦ shiftSysCLM, fun _ ↦ shiftExtCLM, fun _ ↦ shiftPhiCLM,
    fun _ ↦ shiftFxCLM, fun _ ↦ shiftFuCLM, fun _ ↦ shiftSysCLM.contDiff,
    fun _ ↦ shiftSysCLM.map_zero, shiftSys_isLocallyFlatOutputAlong.isSubmersiveAlong,
    shiftSys_isLocallyFlatOutputAlong, ⟨fun _ a ↦ if a = 1 then 1 else 0, ?_⟩⟩
  dsimp only
  simp only [partialFlatState_def, partialFlatInput_def, linStateMat_apply, linInputMat_apply,
    ContinuousLinearMap.fderiv, Fin.sum_univ_one, Fin.sum_univ_two]
  norm_num [shiftSysCLM, shiftFxCLM, shiftFuCLM, proj2X, proj2U, Pi.single_apply,
    Fin.sum_univ_three]

end CounterexampleA

section CounterexampleB

private def perSysCLM (k : ℤ) : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (Fin 2 → ℝ) :=
  if 2 ∣ k then ContinuousLinearMap.pi fun | ⟨0, _⟩ => proj2X 0 | ⟨1, _⟩ => proj2U
  else ContinuousLinearMap.pi fun | ⟨0, _⟩ => proj2U | ⟨1, _⟩ => proj2X 1

private def perExtCLM (k : ℤ) : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (Fin 1 → ℝ) :=
  ContinuousLinearMap.pi fun _ ↦ proj2X (if 2 ∣ k then 1 else 0)

private def perPhiCLM (k : ℤ) : ShiftCoord 2 1 0 0 →L[ℝ] (Fin 1 → ℝ) :=
  projShiftX (if 2 ∣ k then 1 else 0)

private def perFxCLM (k : ℤ) : FlatStateJet 1 (fun _ ↦ 2) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
      (if 2 ∣ k then (if i = 0 then 1 else 0) else i)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin 2 → ℝ) 0)

private lemma perSys_isLocallyFlatOutputAlong :
    IsLocallyFlatOutputAlong (fun t ↦ perSysCLM t) (fun t ↦ perExtCLM t) 0 0 0 0 (fun _ ↦ 2)
      (fun t ↦ perPhiCLM t) (fun t ↦ perFxCLM t) (fun _ ↦ shiftFuCLM) where
  is_trajectory k := (perSysCLM k).map_zero.symm
  is_extension k := by
    refine ⟨(perSysCLM k).contDiff.contDiffAt, (perExtCLM k).contDiff.contDiffAt, ?_⟩
    let P := (perSysCLM k).prod (perExtCLM k)
    have hinv : ∀ q, P (P q) = q := fun q ↦ by
      by_cases hk : 2 ∣ k <;>
        exact Prod.ext (by ext i; fin_cases i <;> simp [P, perSysCLM, perExtCLM, hk])
          (by ext j; fin_cases j; simp [P, perSysCLM, perExtCLM, hk])
    have hfeq : (fun q ↦ (perSysCLM k q, perExtCLM k q)) = ⇑P := rfl
    rw [hfeq, P.fderiv]; exact ⟨ContinuousLinearEquiv.equivOfInverse P P hinv hinv, rfl⟩
  phi_smooth k := (perPhiCLM k).contDiff.contDiffAt
  fx_smooth k := (perFxCLM k).contDiff.contDiffAt
  fu_smooth _ := shiftFuCLM.contDiff.contDiffAt
  identity_state k := Filter.Eventually.of_forall fun p ↦ by
    have ha0 : shiftFlatOutputState (fun t ↦ perSysCLM t) (fun t ↦ perExtCLM t)
        (fun _ ↦ 2) (fun t ↦ perPhiCLM t) k p 0 0 = p.2.1 (if 2 ∣ k then 1 else 0) := by
      rw [shiftFlatOutputState_def, iterShiftOp_apply]; simp only [Fin.isValue, Fin.val_zero]
      rw [iterForwardShiftCoord_zero]; simp [perPhiCLM]
    have ha1 : shiftFlatOutputState (fun t ↦ perSysCLM t) (fun t ↦ perExtCLM t)
        (fun _ ↦ 2) (fun t ↦ perPhiCLM t) k p 0 1 =
        perSysCLM k (p.2.1, p.2.2 0) (if 2 ∣ k + 1 then 1 else 0) := by
      rw [shiftFlatOutputState_def, iterShiftOp_apply]; simp only [Fin.isValue, Fin.val_one]
      rw [iterForwardShiftCoord_succ, iterForwardShiftCoord_zero]; simp [perPhiCLM, Fin.castLE_zero]
    ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> by_cases hk : 2 ∣ k
    · have hk1 : ¬ 2 ∣ k + 1 := by omega
      simp only [perFxCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, hk, ↓reduceIte, ha1, hk1]; simp [perSysCLM, hk]
    · simp [perFxCLM, hk, ha0]
    · simp [perFxCLM, hk, ha0]
    · have hk1 : 2 ∣ k + 1 := by omega
      simp only [perFxCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, hk, ↓reduceIte, ha1, hk1]; simp [perSysCLM, hk]
  identity_input k := Filter.Eventually.of_forall fun p ↦ by
    ext j; obtain rfl := Fin.eq_zero j
    simp only [shiftFuCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, shiftFlatOutputJet_def, iterShiftOp_apply,
      Fin.isValue, Fin.val_two]
    rw [iterForwardShiftCoord_succ, iterForwardShiftCoord_succ, iterForwardShiftCoord_zero]
    by_cases hk : 2 ∣ k
    · have hk1 : ¬ 2 ∣ k + 1 := by omega
      simp [perPhiCLM, perSysCLM, hk, hk1, Fin.castLE_zero]
    · have hk1 : 2 ∣ k + 1 := by omega
      simp [perPhiCLM, perSysCLM, hk, hk1, Fin.castLE_zero]
  param_identity k := Filter.Eventually.of_forall fun y ↦ by
    ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> by_cases hk : 2 ∣ k <;>
      (have hk1 : (2 ∣ k + 1) ↔ ¬ 2 ∣ k := by omega
       simp [perFxCLM, perSysCLM, shiftFuCLM, hk, hk1])
  inverse_identity k := Filter.Eventually.of_forall fun w ↦ by
    ext j; obtain rfl := Fin.eq_zero j
    by_cases hk : 2 ∣ k <;> simp [paramShiftCoord_def, perPhiCLM, perFxCLM, hk]

/-- Smooth submersive `2`-state `1`-input `2`-periodic discrete-time system that is locally flat
around the equilibrium `(0, 0)` (with globally linearly flat and uniformly reachable
linearization) while satisfying the same-step matrix annihilation identity `A(k) B(k) = 0` for all
`k : ℤ`. -/
theorem exists_locallyFlatAroundEquilibrium_with_linStateMat_mul_linInputMat_eq_zero :
    ∃ f : ℤ → (Fin 2 → ℝ) × (Fin 1 → ℝ) → (Fin 2 → ℝ),
      (∀ k : ℤ, ContDiff ℝ ⊤ (f k)) ∧ IsEquilibrium f 0 0 ∧ IsSubmersiveAlong f 0 0 ∧
      IsLocallyFlatAroundEquilibrium f 0 0 ∧
      IsLinearFlat (linStateMat f 0 0) (linInputMat f 0 0) ∧
      IsUniformlyLinearReachable (linStateMat f 0 0) (linInputMat f 0 0) ∧
      (∀ k : ℤ, linStateMat f 0 0 k * linInputMat f 0 0 k = 0) := by
  have heq : IsEquilibrium (fun t ↦ perSysCLM t) 0 0 := fun k ↦ (perSysCLM k).map_zero
  have hflat : IsLocallyFlatAlong (fun t ↦ perSysCLM t) 0 0 :=
    ⟨fun t ↦ perExtCLM t, 0, 0, fun _ ↦ 2, fun t ↦ perPhiCLM t, fun t ↦ perFxCLM t,
      fun _ ↦ shiftFuCLM, perSys_isLocallyFlatOutputAlong⟩
  refine ⟨fun t ↦ perSysCLM t, fun k ↦ (perSysCLM k).contDiff, heq,
    perSys_isLocallyFlatOutputAlong.isSubmersiveAlong, ⟨heq, hflat⟩,
    perSys_isLocallyFlatOutputAlong.isLinearFlat,
    perSys_isLocallyFlatOutputAlong.isUniformlyLinearReachable, fun k ↦ ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, linStateMat_apply, linInputMat_apply,
    ContinuousLinearMap.fderiv]
  fin_cases i <;> fin_cases j <;> by_cases hk : 2 ∣ k <;> simp [perSysCLM, hk]

end CounterexampleB

end Papers.arxiv_2210_09247

end
