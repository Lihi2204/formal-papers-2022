module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yingnan Cui and Anuradha M. Annaswamy, "Accelerated Performance and Accelerated Learning with
Discrete-Time High-Order Tuners", arXiv:2203.16438, https://arxiv.org/abs/2203.16438. Original
paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2203_16438.HeavyBall
public import Papers.arxiv_2203_16438.Nesterov

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Simulation Regressors, Hyperparameters, and Intended-Domain Non-Vacuity Witnesses

This module formalizes Section 5 (*Numerical Simulations*, `main.tex:632-668`) of Yingnan Cui and
Anuradha M. Annaswamy, "Accelerated Performance and Accelerated Learning with Discrete-Time
High-Order Tuners" (`arXiv:2203.16438`), together with concrete intended-domain instantiations of
Theorems 3.1 and 4.1 on `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms.

## Main declarations

- **Section 5.1 piecewise-constant regression setup**:
  `Papers.arxiv_2203_16438.simTrueParam`, `Papers.arxiv_2203_16438.simTrueParam_def`,
  `Papers.arxiv_2203_16438.simTrueParam_apply`, `Papers.arxiv_2203_16438.simConstRegressor`,
  `Papers.arxiv_2203_16438.simConstRegressor_def`,
  `Papers.arxiv_2203_16438.simConstRegressor_apply`, `Papers.arxiv_2203_16438.simBeta`,
  `Papers.arxiv_2203_16438.simBeta_def`, `Papers.arxiv_2203_16438.simGamma`,
  `Papers.arxiv_2203_16438.simGamma_def`, `Papers.arxiv_2203_16438.simAlpha`,
  `Papers.arxiv_2203_16438.simAlpha_def`, `Papers.arxiv_2203_16438.simAlpha_eq_mul`,
  `Papers.arxiv_2203_16438.simAlpha_mem_Ioo`,
  `Papers.arxiv_2203_16438.memℓp_infty_simConstRegressor`,
  `Papers.arxiv_2203_16438.not_isPersistentlyExciting_simConstRegressor`,
  `Papers.arxiv_2203_16438.simConst_ngdTrajectory_memℓp_infty`.
- **Section 5.2 sinusoidal persistently exciting regressor**:
  `Papers.arxiv_2203_16438.simPeRegressor`, `Papers.arxiv_2203_16438.simPeRegressor_def`,
  `Papers.arxiv_2203_16438.simPeRegressor_apply`,
  `Papers.arxiv_2203_16438.memℓp_infty_simPeRegressor`.
- **Joint intended-domain non-vacuity witnesses for Theorems 3.1 and 4.1**:
  `Papers.arxiv_2203_16438.supSqrtNormalizingSignal_altBasis2_eq`,
  `Papers.arxiv_2203_16438.witness_theorem1_altBasis2`,
  `Papers.arxiv_2203_16438.witness_theorem2_altBasis2`.

## Source correspondence

Anchored to `main.tex`:

- Section 5.1 (`main.tex:635-653`): `Papers.arxiv_2203_16438.simTrueParam`,
  `Papers.arxiv_2203_16438.simConstRegressor`, `Papers.arxiv_2203_16438.simBeta`,
  `Papers.arxiv_2203_16438.simGamma`, `Papers.arxiv_2203_16438.simAlpha`,
  `Papers.arxiv_2203_16438.memℓp_infty_simConstRegressor`, and
  `Papers.arxiv_2203_16438.not_isPersistentlyExciting_simConstRegressor`.
- Section 5.2 (`main.tex:655-668`): `Papers.arxiv_2203_16438.simPeRegressor` and
  `Papers.arxiv_2203_16438.memℓp_infty_simPeRegressor`.
- Intended-domain non-vacuity for `Theorem 3.1` and `Theorem 4.1`:
  `Papers.arxiv_2203_16438.witness_theorem1_altBasis2` and
  `Papers.arxiv_2203_16438.witness_theorem2_altBasis2`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2203_16438

/-! ### 1. Section 5.1: Piecewise-constant regression setup and hyperparameters -/

section ConstantInputs

/-- True parameter vector `θ^* = [20, -3, 1]ᵀ ∈ EuclideanSpace ℝ (Fin 3)` used in Section 5. -/
@[nolint defsWithUnderscore]
def simTrueParam : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![20, -3, 1]

/-- Definitional equality for `Papers.arxiv_2203_16438.simTrueParam`. -/
theorem simTrueParam_def : simTrueParam = WithLp.toLp 2 ![20, -3, 1] := by
  rfl

@[simp, grind =]
theorem simTrueParam_apply (i : Fin 3) : simTrueParam i = (![20, -3, 1] : Fin 3 → ℝ) i := by
  rfl

/-- Piecewise-constant regressor sequence `φ_k ∈ EuclideanSpace ℝ (Fin 3)` from Section 5.1,
taking value `[1, -2, 1]ᵀ` for `k < 251` and jumping to `[2, -1, -2]ᵀ` for `k ≥ 251`. -/
@[nolint defsWithUnderscore]
def simConstRegressor (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (if k < 251 then ![1, -2, 1] else ![2, -1, -2])

/-- Definitional equality for `Papers.arxiv_2203_16438.simConstRegressor`. -/
theorem simConstRegressor_def :
    simConstRegressor = fun k ↦ WithLp.toLp 2 (if k < 251 then ![1, -2, 1] else ![2, -1, -2]) := by
  rfl

@[simp, grind =]
theorem simConstRegressor_apply (k : ℕ) :
    simConstRegressor k = WithLp.toLp 2 (if k < 251 then ![1, -2, 1] else ![2, -1, -2]) := by
  rfl

/-- Hyperparameter `β = 0.5`. -/
@[nolint defsWithUnderscore]
noncomputable def simBeta : ℝ := 1 / 2

/-- Definitional equality for `Papers.arxiv_2203_16438.simBeta`. -/
theorem simBeta_def : simBeta = 1 / 2 := by
  rfl

/-- Hyperparameter `γ = 0.0938`. -/
@[nolint defsWithUnderscore]
noncomputable def simGamma : ℝ := 938 / 10000

/-- Definitional equality for `Papers.arxiv_2203_16438.simGamma`. -/
theorem simGamma_def : simGamma = 938 / 10000 := by
  rfl

/-- Normalized gradient descent step size `α = γ * β = 0.0469`. -/
@[nolint defsWithUnderscore]
noncomputable def simAlpha : ℝ := 469 / 10000

/-- Definitional equality for `Papers.arxiv_2203_16438.simAlpha`. -/
theorem simAlpha_def : simAlpha = 469 / 10000 := by
  rfl

/-- Verification of the hyperparameter relation `α = γ * β` in `Eq. (35)` (`main.tex:637-644`). -/
theorem simAlpha_eq_mul : simAlpha = simGamma * simBeta := by
  norm_num [simAlpha, simGamma, simBeta]

/-- Verification that `simAlpha` satisfies the NGD stability range `0 < α < 2`. -/
theorem simAlpha_mem_Ioo : 0 < simAlpha ∧ simAlpha < 2 := by
  norm_num [simAlpha]

/-- The piecewise-constant regressor `simConstRegressor` belongs to `ℓ^∞`. -/
theorem memℓp_infty_simConstRegressor : Memℓp simConstRegressor ∞ := by
  refine Optimization.memℓp_infty_of_norm_le (C := 3) fun k ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  by_cases hk : k < 251 <;> simp [hk] <;> norm_num

/-- The piecewise-constant regressor `simConstRegressor` is not persistently exciting for any
window `ΔT` and level `ε`: after the jump at `k = 251`, every regressor lies along `[2, -1, -2]ᵀ`,
which is orthogonal to the unit vector `(1 / √5, 2 / √5, 0)`. -/
theorem not_isPersistentlyExciting_simConstRegressor (ΔT : ℕ) (ε : ℝ) :
    ¬ Optimization.IsPersistentlyExciting simConstRegressor ΔT ε := by
  intro h
  rw [Optimization.isPersistentlyExciting_iff] at h
  obtain ⟨_, hε, hall⟩ := h
  set w : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![1 / Real.sqrt 5, 2 / Real.sqrt 5, 0]
  have hw_norm : ‖w‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, div_pow, hsq5]
    norm_num
  have hbad := hall 251 w hw_norm
  have hsum_zero : ∑ i ∈ Finset.Ico 251 (251 + ΔT), |⟪simConstRegressor i, w⟫_ℝ| = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_ge : ¬ i < 251 := by
      simp only [Finset.mem_Ico] at hi
      omega
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [simConstRegressor_apply, hi_ge, ↓reduceIte, w, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring_nf
    simp
  rw [hsum_zero, mul_zero] at hbad
  linarith

/-- Normalized gradient descent with `simAlpha` produces a uniformly `ℓ^∞`-bounded parameter
error trajectory on `simConstRegressor`. -/
theorem simConst_ngdTrajectory_memℓp_infty (θ₀ : EuclideanSpace ℝ (Fin 3)) :
    Memℓp (fun k ↦ ngdTrajectory simConstRegressor simTrueParam simAlpha θ₀ k - simTrueParam) ∞ :=
  ngdTrajectory_memℓp_infty simConstRegressor simTrueParam simAlpha_mem_Ioo.1 simAlpha_mem_Ioo.2 θ₀

end ConstantInputs

/-! ### 2. Section 5.2: Sinusoidal persistently exciting regressor -/

section SinusoidalInputs

/-- Sinusoidal regressor sequence `φ_k = [1, 2 sin(k), 2 sin(2k)]ᵀ ∈ EuclideanSpace ℝ (Fin 3)`
used in Section 5.2. -/
@[nolint defsWithUnderscore]
noncomputable def simPeRegressor (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 2 * Real.sin (k : ℝ), 2 * Real.sin (2 * (k : ℝ))]

/-- Definitional equality for `Papers.arxiv_2203_16438.simPeRegressor`. -/
theorem simPeRegressor_def :
    simPeRegressor = fun k : ℕ ↦
      WithLp.toLp 2 ![1, 2 * Real.sin (k : ℝ), 2 * Real.sin (2 * (k : ℝ))] := by
  rfl

@[simp, grind =]
theorem simPeRegressor_apply (k : ℕ) :
    simPeRegressor k =
      WithLp.toLp 2 ![1, 2 * Real.sin (k : ℝ), 2 * Real.sin (2 * (k : ℝ))] := by
  rfl

/-- The sinusoidal regressor `simPeRegressor` belongs to `ℓ^∞` (`‖φ_k‖ ≤ 3`). -/
theorem memℓp_infty_simPeRegressor : Memℓp simPeRegressor ∞ := by
  refine Optimization.memℓp_infty_of_norm_le (C := 3) fun k ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [simPeRegressor_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hs1 : Real.sin (k : ℝ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hs2 : Real.sin (2 * (k : ℝ)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  nlinarith

end SinusoidalInputs

/-! ### 3. Joint intended-domain non-vacuity witnesses for Theorems 1 and 2 -/

section NonVacuityWitnesses

/-- Exact uniform square-root normalizer bound `supSqrtNormalizingSignal altBasis2 = √2` on the
alternating standard-basis regressor sequence in `EuclideanSpace ℝ (Fin 2)`. -/
theorem supSqrtNormalizingSignal_altBasis2_eq :
    Optimization.supSqrtNormalizingSignal Optimization.altBasis2 = Real.sqrt 2 := by
  have hterm : ∀ k : ℕ, Real.sqrt (Optimization.normalizingSignal Optimization.altBasis2 k) =
      Real.sqrt 2 := by
    intro k
    congr 1
    rw [Optimization.normalizingSignal_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    by_cases hk : k % 2 = 0 <;> simp [hk] <;> norm_num
  rw [Optimization.supSqrtNormalizingSignal_def]
  simp only [hterm, Set.range_const, csSup_singleton]

/-- Concrete intended-domain non-vacuity witness for **Theorem 1**: on
`EuclideanSpace ℝ (Fin 2)` with `φ = Optimization.altBasis2` (`ΔT = 2, ε = 1 / 2`),
`β = 1 / 2`, `γ = 3 / 32`, `λ = 1 / 2`, `η = 1`, and true parameter `θ^* = [3, -4]ᵀ`, all
hypotheses of `Papers.arxiv_2203_16438.heavyBall_bounded_and_exp_convergence` hold jointly,
yielding uniform `ℓ^∞` boundedness, strict positivity of the exponential decay rate `μ`, and
exponential Lyapunov convergence. -/
theorem witness_theorem1_altBasis2 :
    let φ := Optimization.altBasis2;
    let θstar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, -4];
    let β : ℝ := 1 / 2;
    let γ : ℝ := 3 / 32;
    let lam : ℝ := 1 / 2;
    let η : ℝ := 1;
    let μ := hbMu 2 β γ (hbEps1 φ (1 / 2)) lam η;
    Memℓp (fun k ↦ (hbTrajectory φ θstar β γ 0 0 k).1 - θstar) ∞ ∧
    Memℓp (fun k ↦ (hbTrajectory φ θstar β γ 0 0 k).2 - (hbTrajectory φ θstar β γ 0 0 k).1) ∞ ∧
    0 < μ ∧
    ∀ k : ℕ, htLyapunov θstar γ (hbTrajectory φ θstar β γ 0 0 k) ≤
      Real.exp (-μ * (Nat.floor ((k : ℝ) / (2 : ℝ)) : ℝ)) * htLyapunov θstar γ (0, 0) := by
  intro φ θstar β γ lam η μ
  have hpe : Optimization.IsPersistentlyExciting φ 2 (1 / 2) :=
    Optimization.isPersistentlyExciting_altBasis2
  have hφ : Memℓp φ ∞ := Optimization.memℓp_infty_altBasis2
  have hβ₀ : 0 < β := by norm_num [β]
  have hβ₂ : β < 2 := by norm_num [β]
  have hγ₀ : 0 < γ := by norm_num [γ]
  have hγ_le : γ ≤ β * (2 - β) / 8 := by norm_num [β, γ]
  have hlam₀ : 0 < lam := by norm_num [lam]
  have hlam₁ : lam < 1 := by norm_num [lam]
  have hη₀ : 0 < η := by norm_num [η]
  have hη_lt : γ * η * |1 - β| < hbEps1 φ (1 / 2) := by
    rw [hbEps1_apply, supSqrtNormalizingSignal_altBasis2_eq]
    have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hcoeff : γ * η * |1 - β| = 3 / 64 := by
      have habs : |1 - β| = 1 / 2 := by
        rw [abs_of_pos (by norm_num [β] : 0 < 1 - β)]
        norm_num [β]
      rw [habs]
      norm_num [γ, η]
    rw [hcoeff, lt_div_iff₀ hsqrt2_pos]
    linarith
  obtain ⟨hb1, hb2, hexp⟩ := heavyBall_bounded_and_exp_convergence
    hpe hφ hβ₀ hβ₂ hγ₀ hγ_le hlam₀ hlam₁ hη₀ hη_lt θstar 0 0
  have hμ_pos : 0 < μ :=
    hbMu_pos (by norm_num) hγ₀ hlam₀ hlam₁ hη₀ hη_lt
  exact ⟨hb1, hb2, hμ_pos, hexp⟩

/-- Concrete intended-domain non-vacuity witness for **Theorem 2**: on
`EuclideanSpace ℝ (Fin 2)` with `φ = Optimization.altBasis2` (`ΔT = 2, ε = 1 / 2`),
`β = 1 / 2`, `γ = 1 / 16`, `λ = 1 / 2`, `η = 1`, `ζ = 1`, and true parameter `θ^* = [3, -4]ᵀ`,
all hypotheses of `Papers.arxiv_2203_16438.nesterov_bounded_and_exp_convergence` hold jointly,
yielding uniform `ℓ^∞` boundedness, strict positivity of the exponential decay rate `μ`, and
exponential Lyapunov convergence. -/
theorem witness_theorem2_altBasis2 :
    let φ := Optimization.altBasis2;
    let θstar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, -4];
    let β : ℝ := 1 / 2;
    let γ : ℝ := 1 / 16;
    let lam : ℝ := 1 / 2;
    let η : ℝ := 1;
    let ζ : ℝ := 1;
    let μ := naMu 2 β γ (naEps2 φ (1 / 2)) lam η ζ;
    Memℓp (fun k ↦ (nesterovTrajectory φ θstar β γ 0 0 k).1 - θstar) ∞ ∧
    Memℓp (fun k ↦ (nesterovTrajectory φ θstar β γ 0 0 k).2 -
      (nesterovTrajectory φ θstar β γ 0 0 k).1) ∞ ∧
    0 < μ ∧
    ∀ k : ℕ, naLyapunov θstar γ (nesterovTrajectory φ θstar β γ 0 0 k) ≤
      Real.exp (-μ * (Nat.floor ((k : ℝ) / (2 : ℝ)) : ℝ)) * naLyapunov θstar γ (0, 0) := by
  intro φ θstar β γ lam η ζ μ
  have hpe : Optimization.IsPersistentlyExciting φ 2 (1 / 2) :=
    Optimization.isPersistentlyExciting_altBasis2
  have hφ : Memℓp φ ∞ := Optimization.memℓp_infty_altBasis2
  have hβ₀ : 0 < β := by norm_num [β]
  have hβ₁ : β < 1 := by norm_num [β]
  have hγ₀ : 0 < γ := by norm_num [γ]
  have hγ_le : γ ≤ β * (2 - β) / (8 + β ^ 2) := by norm_num [β, γ]
  have hlam₀ : 0 < lam := by norm_num [lam]
  have hlam₁ : lam < 1 := by norm_num [lam]
  have hη₀ : 0 < η := by norm_num [η]
  have hη_lt : η < naEps2 φ (1 / 2) / (γ * (1 - β)) := by
    rw [naEps2_apply, supSqrtNormalizingSignal_altBasis2_eq]
    have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hden : γ * (1 - β) = 1 / 32 := by norm_num [γ, β]
    rw [hden, div_div, lt_div_iff₀ (mul_pos hsqrt2_pos (by norm_num : (0 : ℝ) < 1 / 32))]
    linarith
  have hζ₀ : 0 < ζ := by norm_num [ζ]
  have hζ_lt : ζ < (2 : ℝ) * (1 - γ * β) / (γ * ((2 : ℝ) * (1 + β - γ * β) + β)) := by
    norm_num [β, γ, ζ]
  exact nesterov_bounded_and_exp_convergence
    hpe hφ hβ₀ hβ₁ hγ₀ hγ_le hlam₀ hlam₁ hη₀ hη_lt hζ₀ hζ_lt θstar 0 0

end NonVacuityWitnesses

end Papers.arxiv_2203_16438
