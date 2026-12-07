module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Sheng Chen, Zong-Ying Wu, Yen-Jia Chen,
   Jann-Long Chern, "Data Forecasts of the Epidemic COVID-19 by Deterministic and Stochastic
   Time-Dependent Models", arXiv:2209.02880 (v1), https://arxiv.org/abs/2209.02880. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time-Varying Parametric SAIVRD Model and FIR Ridge-Regression Forecast (`arXiv:2209.02880`)

Formalization of Section 3 of Bo-Sheng Chen, Zong-Ying Wu, Yen-Jia Chen, and Jann-Long Chern,
*"Data Forecasts of the Epidemic COVID-19 by Deterministic and Stochastic Time-Dependent Models"*
(`arXiv:2209.02880v1`, CC BY 4.0), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_02880.discreteSAIVRDStep` — daily discrete-time SAIVRD compartment update
  (Eq. (4)).
- `Papers.arxiv_2209_02880.recoverRates` — exact algebraic recovery of
  `(\rho(t), \gamma(t), w(t), v(t), \beta(t))` from consecutive compartment states (Eq. (5)),
  with left and right inverse theorems `recoverRates_left_inv` and `discreteSAIVRDStep_right_inv`.
- `Papers.arxiv_2209_02880.firEval` & `Papers.arxiv_2209_02880.ridgeObjective` — Finite Impulse
  Response (FIR) predictor (Eq. (6)) and `\ell^2`-regularized least-squares objective (Eq. (7)).
- `Papers.arxiv_2209_02880.firGramMatrix` & `Papers.arxiv_2209_02880.firTargetVec` — normal
  equation Gram matrix `A` and right-hand vector `\mathbf{b}`.
- `Papers.arxiv_2209_02880.ridgeMatrix_posDef_of_pos` &
  `Papers.arxiv_2209_02880.normalGradient_unique_minimizer` — positive definiteness of
  `\alpha I + A` for `\alpha > 0` and unique global optimality of
  `(\alpha I + A)^{-1}\mathbf{b}` (Section 3).
- `Papers.arxiv_2209_02880.preprocessCompartments` — cumulative-to-active compartment
  preprocessing (Section 3).
- `Papers.arxiv_2209_02880.bestOrderSearcher`, `Papers.arxiv_2209_02880.shortTermPredict`,
  and `Papers.arxiv_2209_02880.multiDayPredict` — formalizations of Algorithms 1, 2, and 3.

## Source correspondence

- Section 3: difference system (Eq. (4)), rate recovery (Eq. (5)), FIR filter (Eq. (6)), ridge
  minimization (Eq. (7)), normal gradient equation, Algorithm 1, Algorithm 2, and Algorithm 3.
-/

public section

namespace Papers.arxiv_2209_02880

open Matrix BigOperators

/-- One-day discrete-time SAIVRD update advancing `(S, A, I, V, R, D)` with rates
`(\rho, \gamma, w, v, \beta)` (Eq. (4)). -/
noncomputable def discreteSAIVRDStep (B μ N₀ ρ γ w v β : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  let (S, A, I, V, R, D) := x
  (S + B - (v + μ) * S - (β / N₀) * A * S,
   A + (β / N₀) * A * S - (w + μ) * A,
   I + w * A - (ρ + γ + μ) * I,
   V + v * S - μ * V,
   R + γ * I - μ * R,
   D + ρ * I)

/-- Definition unfolding lemma for `discreteSAIVRDStep`. -/
theorem discreteSAIVRDStep_def (B μ N₀ ρ γ w v β : ℝ) (x : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :
    discreteSAIVRDStep B μ N₀ ρ γ w v β x =
      (x.1 + B - (v + μ) * x.1 - (β / N₀) * x.2.1 * x.1,
       x.2.1 + (β / N₀) * x.2.1 * x.1 - (w + μ) * x.2.1,
       x.2.2.1 + w * x.2.1 - (ρ + γ + μ) * x.2.2.1,
       x.2.2.2.1 + v * x.1 - μ * x.2.2.2.1,
       x.2.2.2.2.1 + γ * x.2.2.1 - μ * x.2.2.2.2.1,
       x.2.2.2.2.2 + ρ * x.2.2.1) := by
  rcases x with ⟨S, A, I, V, R, D⟩
  rw [discreteSAIVRDStep]

/-- Total population balance identity across one discrete step:
`N(t+1) = (1 - \mu) N(t) + B + \mu D(t)` (reflecting that cumulative deaths `D` have no `-\mu D`
decay term in Eq. (4)). -/
theorem discreteSAIVRDStep_total_population (B μ N₀ ρ γ w v β : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :
    let (S', A', I', V', R', D') := discreteSAIVRDStep B μ N₀ ρ γ w v β x
    let (S, A, I, V, R, D) := x
    S' + A' + I' + V' + R' + D' = (1 - μ) * (S + A + I + V + R + D) + B + μ * D := by
  rcases x with ⟨S, A, I, V, R, D⟩
  simp only [discreteSAIVRDStep]
  ring

/-- Algebraic recovery of `(\rho(t), \gamma(t), w(t), v(t), \beta(t))` from consecutive
compartment states `x(t)` and `x(t+1)` (Eq. (5)). -/
noncomputable def recoverRates (μ N₀ : ℝ)
    (x x' : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let (S, A, I, V, R, D) := x
  let (_, A', I', V', R', D') := x'
  let ρ := (D' - D) / I
  let γ := (R' - (1 - μ) * R) / I
  let w := (I' + (ρ + γ + μ - 1) * I) / A
  let v := (V' - (1 - μ) * V) / S
  let β := ((A' + (w + μ - 1) * A) / (A * S)) * N₀
  (ρ, γ, w, v, β)

/-- Definition unfolding lemma for `recoverRates`. -/
theorem recoverRates_def (μ N₀ : ℝ) (x x' : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :
    recoverRates μ N₀ x x' =
      let ρ := (x'.2.2.2.2.2 - x.2.2.2.2.2) / x.2.2.1
      let γ := (x'.2.2.2.2.1 - (1 - μ) * x.2.2.2.2.1) / x.2.2.1
      let w := (x'.2.2.1 + (ρ + γ + μ - 1) * x.2.2.1) / x.2.1
      let v := (x'.2.2.2.1 - (1 - μ) * x.2.2.2.1) / x.1
      (ρ, γ, w, v, ((x'.2.1 + (w + μ - 1) * x.2.1) / (x.2.1 * x.1)) * N₀) := by
  rcases x with ⟨S, A, I, V, R, D⟩
  rcases x' with ⟨S', A', I', V', R', D'⟩
  rw [recoverRates]

/-- Left-inverse property: recovering rates from `x` and `discreteSAIVRDStep ... x` yields the
exact rates `(\rho, \gamma, w, v, \beta)` whenever `I, A, S, N₀ \neq 0`. -/
theorem recoverRates_left_inv {B μ N₀ ρ γ w v β : ℝ} {x : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ}
    (hN₀ : N₀ ≠ 0) (hS : x.1 ≠ 0) (hA : x.2.1 ≠ 0) (hI : x.2.2.1 ≠ 0) :
    recoverRates μ N₀ x (discreteSAIVRDStep B μ N₀ ρ γ w v β x) = (ρ, γ, w, v, β) := by
  rcases x with ⟨S, A, I, V, R, D⟩
  dsimp only at hS hA hI
  simp only [recoverRates, discreteSAIVRDStep, Prod.mk.injEq]
  have hρ : (D + ρ * I - D) / I = ρ := by
    field_simp [hI]
    ring
  have hγ : (R + γ * I - μ * R - (1 - μ) * R) / I = γ := by
    field_simp [hI]
    ring
  rw [hρ, hγ]
  have hw : (I + w * A - (ρ + γ + μ) * I + (ρ + γ + μ - 1) * I) / A = w := by
    field_simp [hA]
    ring
  rw [hw]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · field_simp [hS]
    ring
  · field_simp [hA, hS, hN₀]
    ring

/-- Right-inverse property: advancing `x` with `recoverRates μ N₀ x x'` reproduces `x'` whenever
`I, A, S, N₀ \neq 0` and total population satisfies `N' = (1 - \mu) N + B + \mu D`. -/
theorem discreteSAIVRDStep_right_inv {B μ N₀ : ℝ} {x x' : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ}
    (hN₀ : N₀ ≠ 0) (hS : x.1 ≠ 0) (hA : x.2.1 ≠ 0) (hI : x.2.2.1 ≠ 0)
    (htot : x'.1 + x'.2.1 + x'.2.2.1 + x'.2.2.2.1 + x'.2.2.2.2.1 + x'.2.2.2.2.2 =
      (1 - μ) * (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2) + B +
        μ * x.2.2.2.2.2) :
    let (ρ, γ, w, v, β) := recoverRates μ N₀ x x'
    discreteSAIVRDStep B μ N₀ ρ γ w v β x = x' := by
  rcases x with ⟨S, A, I, V, R, D⟩
  rcases x' with ⟨S', A', I', V', R', D'⟩
  dsimp only at hS hA hI htot
  simp only [recoverRates, discreteSAIVRDStep, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hS, hA, hI, hN₀] at htot ⊢
    linarith
  · field_simp [hS, hA, hN₀]
    ring
  · field_simp [hA, hI]
    ring
  · field_simp [hS]
    ring
  · field_simp [hI]
    ring
  · field_simp [hI]
    ring

/-- FIR linear predictor `\hat{f}(t) = x_0 + \sum_{j=1}^J x_j f(t - j)` (Eq. (6)). -/
def firEval {J : ℕ} (x : Fin (J + 1) → ℝ) (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  x 0 + ∑ j : Fin J, x j.succ * f (t - (j.1 + 1))

/-- Definition unfolding lemma for `firEval`. -/
theorem firEval_def {J : ℕ} (x : Fin (J + 1) → ℝ) (f : ℕ → ℝ) (t : ℕ) :
    firEval x f t = x 0 + ∑ j : Fin J, x j.succ * f (t - (j.1 + 1)) := by
  rw [firEval]

/-- Ridge-regression regularized sum of squared residuals
`F(\mathbf{x}; \alpha) = \sum_{t=J}^{T-2} (f(t) - \hat{f}(t))^2 + \alpha \sum_{j=0}^J x_j^2`
(Eq. (7)). -/
def ridgeObjective (f : ℕ → ℝ) (T J : ℕ) (α : ℝ) (x : Fin (J + 1) → ℝ) : ℝ :=
  (∑ t ∈ Finset.Icc J (T - 2), (f t - firEval x f t) ^ 2) + α * ∑ j : Fin (J + 1), (x j) ^ 2

/-- Definition unfolding lemma for `ridgeObjective`. -/
theorem ridgeObjective_def (f : ℕ → ℝ) (T J : ℕ) (α : ℝ) (x : Fin (J + 1) → ℝ) :
    ridgeObjective f T J α x =
      (∑ t ∈ Finset.Icc J (T - 2), (f t - firEval x f t) ^ 2) +
        α * ∑ j : Fin (J + 1), (x j) ^ 2 := by
  rw [ridgeObjective]

/-- Design matrix `\Phi` of size `|[J, T-2]| \times (J + 1)` with `\Phi_{t,0} = 1` and
`\Phi_{t,j} = f(t - j)` for `1 \le j \le J`. -/
def firDesignMatrix (f : ℕ → ℝ) (T J : ℕ) : Matrix (Finset.Icc J (T - 2)) (Fin (J + 1)) ℝ :=
  fun t j ↦ if j.1 = 0 then 1 else f (t.1 - j.1)

/-- Normal equation Gram matrix `A = \Phi^T \Phi` of size `(J + 1) \times (J + 1)`. -/
def firGramMatrix (f : ℕ → ℝ) (T J : ℕ) : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ :=
  (firDesignMatrix f T J)ᵀ * firDesignMatrix f T J

/-- Normal equation right-hand vector `\mathbf{b} = \Phi^T y`. -/
def firTargetVec (f : ℕ → ℝ) (T J : ℕ) : Fin (J + 1) → ℝ :=
  (firDesignMatrix f T J)ᵀ *ᵥ fun t : Finset.Icc J (T - 2) ↦ f t.1

/-- Evaluation of `firDesignMatrix` on `x` reproduces `firEval x f t`. -/
theorem firDesignMatrix_mulVec_apply (f : ℕ → ℝ) (T J : ℕ) (x : Fin (J + 1) → ℝ)
    (t : Finset.Icc J (T - 2)) :
    (firDesignMatrix f T J *ᵥ x) t = firEval x f t.1 := by
  simp only [mulVec, dotProduct, firDesignMatrix, firEval, Fin.sum_univ_succ,
    Fin.val_zero, ↓reduceIte, one_mul, Fin.val_succ, add_eq_zero, one_ne_zero, and_false]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Exact entry formulas for the Gram matrix `A` (`A_{0,0} = |[J, T-2]|`,
`A_{0,j} = \sum_{t=J}^{T-2} f(t-j)`, `A_{i,j} = \sum_{t=J}^{T-2} f(t-i)f(t-j)` for `i, j \ge 1`). -/
theorem firGramMatrix_entries (f : ℕ → ℝ) (T J : ℕ) :
    firGramMatrix f T J 0 0 = (Finset.Icc J (T - 2)).card ∧
    (∀ j : Fin J, firGramMatrix f T J 0 j.succ = ∑ t ∈ Finset.Icc J (T - 2), f (t - (j.1 + 1))) ∧
    (∀ i : Fin J, firGramMatrix f T J i.succ 0 = ∑ t ∈ Finset.Icc J (T - 2), f (t - (i.1 + 1))) ∧
    (∀ i j : Fin J, firGramMatrix f T J i.succ j.succ =
      ∑ t ∈ Finset.Icc J (T - 2), f (t - (i.1 + 1)) * f (t - (j.1 + 1))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [firGramMatrix, Matrix.mul_apply, firDesignMatrix]
  · intro j
    simp only [firGramMatrix, Matrix.mul_apply, Matrix.transpose_apply, firDesignMatrix,
      Fin.val_zero, ↓reduceIte, Fin.val_succ, add_eq_zero, one_ne_zero, and_false, one_mul]
    exact Finset.sum_attach (Finset.Icc J (T - 2)) (fun t ↦ f (t - (j.1 + 1)))
  · intro i
    simp only [firGramMatrix, Matrix.mul_apply, Matrix.transpose_apply, firDesignMatrix,
      Fin.val_zero, ↓reduceIte, Fin.val_succ, add_eq_zero, one_ne_zero, and_false, mul_one]
    exact Finset.sum_attach (Finset.Icc J (T - 2)) (fun t ↦ f (t - (i.1 + 1)))
  · intro i j
    simp only [firGramMatrix, Matrix.mul_apply, Matrix.transpose_apply, firDesignMatrix,
      Fin.val_succ, add_eq_zero, one_ne_zero, and_false, ↓reduceIte]
    exact Finset.sum_attach (Finset.Icc J (T - 2))
      (fun t ↦ f (t - (i.1 + 1)) * f (t - (j.1 + 1)))

/-- Top-left entry of the Gram matrix `A`: when `2 \le T` and `J \le T - 1`,
`A_{0,0} = T - J - 1` (Section 3). -/
theorem firGramMatrix_zero_zero_eq_sub (f : ℕ → ℝ) {T J : ℕ} (hT : 2 ≤ T) (hJ : J ≤ T - 1) :
    firGramMatrix f T J 0 0 = ((T - J - 1 : ℕ) : ℝ) := by
  rw [(firGramMatrix_entries f T J).1, Nat.card_Icc]
  have hsub : T - 1 - J + J = T - 1 := Nat.sub_add_cancel hJ
  congr 1
  omega

/-- Exact entry formulas for `\mathbf{b}` (`b_0 = \sum_{t=J}^{T-2} f(t)` and
`b_j = \sum_{t=J}^{T-2} f(t) f(t - j)` for `1 \le j \le J`). -/
theorem firTargetVec_entries (f : ℕ → ℝ) (T J : ℕ) :
    firTargetVec f T J 0 = ∑ t ∈ Finset.Icc J (T - 2), f t ∧
    (∀ j : Fin J, firTargetVec f T J j.succ =
      ∑ t ∈ Finset.Icc J (T - 2), f t * f (t - (j.1 + 1))) := by
  refine ⟨?_, ?_⟩
  · simp only [firTargetVec, mulVec, dotProduct, Matrix.transpose_apply, firDesignMatrix,
      Fin.val_zero, ↓reduceIte, one_mul]
    exact Finset.sum_attach (Finset.Icc J (T - 2)) f
  · intro j
    simp only [firTargetVec, mulVec, dotProduct, Matrix.transpose_apply, firDesignMatrix,
      Fin.val_succ, add_eq_zero, one_ne_zero, and_false, ↓reduceIte]
    have hmul : (∑ x : Finset.Icc J (T - 2), f (x.1 - (j.1 + 1)) * f x.1) =
        ∑ x : Finset.Icc J (T - 2), f x.1 * f (x.1 - (j.1 + 1)) :=
      Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [hmul]
    exact Finset.sum_attach (Finset.Icc J (T - 2)) (fun t ↦ f t * f (t - (j.1 + 1)))

private lemma dotProduct_mulVec_left {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    dotProduct u (B *ᵥ v) = dotProduct (Bᵀ *ᵥ u) v := by
  simp only [dotProduct, mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Quadratic expansion of the ridge objective:
`F(\mathbf{x}; \alpha) =`
`\mathbf{x} \cdot ((\alpha I + A)\mathbf{x}) - 2(\mathbf{b} \cdot \mathbf{x}) +`
`\sum_{t=J}^{T-2} f(t)^2`. -/
theorem ridgeObjective_eq_quadratic (f : ℕ → ℝ) (T J : ℕ) (α : ℝ) (x : Fin (J + 1) → ℝ) :
    ridgeObjective f T J α x =
      dotProduct x ((α • (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) + firGramMatrix f T J) *ᵥ x) -
        2 * dotProduct (firTargetVec f T J) x + ∑ t ∈ Finset.Icc J (T - 2), (f t) ^ 2 := by
  set Φ := firDesignMatrix f T J
  set y : Finset.Icc J (T - 2) → ℝ := fun t ↦ f t.1
  have hsum : (∑ t ∈ Finset.Icc J (T - 2), (f t - firEval x f t) ^ 2) =
      dotProduct (y - Φ *ᵥ x) (y - Φ *ᵥ x) := by
    rw [← Finset.sum_coe_sort (Finset.Icc J (T - 2)) (fun t ↦ (f t - firEval x f t) ^ 2)]
    simp only [dotProduct, Pi.sub_apply, firDesignMatrix_mulVec_apply, Φ, y, sq]
  have hquad1 : dotProduct (y - Φ *ᵥ x) (y - Φ *ᵥ x) =
      dotProduct x (firGramMatrix f T J *ᵥ x) - 2 * dotProduct (firTargetVec f T J) x +
        dotProduct y y := by
    have h1 : dotProduct (Φ *ᵥ x) (Φ *ᵥ x) = dotProduct x (firGramMatrix f T J *ᵥ x) := by
      rw [dotProduct_mulVec_left, firGramMatrix, mulVec_mulVec, dotProduct_comm]
    have h2 : dotProduct y (Φ *ᵥ x) = dotProduct (firTargetVec f T J) x := by
      rw [dotProduct_mulVec_left, firTargetVec]
    have h3 : dotProduct (Φ *ᵥ x) y = dotProduct (firTargetVec f T J) x := by
      rw [dotProduct_comm, h2]
    simp only [dotProduct_sub, sub_dotProduct, h1, h2, h3]
    ring
  have hquad2 : α * ∑ j : Fin (J + 1), (x j) ^ 2 =
      dotProduct x ((α • (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ)) *ᵥ x) := by
    simp only [dotProduct, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hyy : dotProduct y y = ∑ t ∈ Finset.Icc J (T - 2), (f t) ^ 2 := by
    rw [← Finset.sum_coe_sort (Finset.Icc J (T - 2)) (fun t ↦ (f t) ^ 2)]
    simp [dotProduct, y, sq]
  rw [ridgeObjective, hsum, hquad1, hquad2, hyy, add_mulVec, dotProduct_add]
  ring

/-- For any `\alpha > 0`, the ridge matrix `\alpha I + A` is symmetric positive definite (`PosDef`),
hence invertible. -/
theorem ridgeMatrix_posDef_of_pos (f : ℕ → ℝ) (T J : ℕ) {α : ℝ} (hα : 0 < α) :
    (α • (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) + firGramMatrix f T J).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp [firGramMatrix, Matrix.mul_apply]
    · simp [firGramMatrix, Matrix.mul_apply, hij, Ne.symm hij, mul_comm]
  · intro x hx
    have h1 : dotProduct x ((α • (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ)) *ᵥ x) =
        α * ∑ j : Fin (J + 1), (x j) ^ 2 := by
      simp only [dotProduct, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, sq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have h2 : dotProduct x (firGramMatrix f T J *ᵥ x) =
        dotProduct (firDesignMatrix f T J *ᵥ x) (firDesignMatrix f T J *ᵥ x) := by
      rw [firGramMatrix, ← mulVec_mulVec, dotProduct_mulVec_left, Matrix.transpose_transpose]
    simp only [star_trivial, add_mulVec, dotProduct_add, h1, h2]
    have hne : ∃ j : Fin (J + 1), x j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    obtain ⟨j₀, hj₀⟩ := hne
    have hsum_pos : 0 < ∑ j : Fin (J + 1), (x j) ^ 2 :=
      Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
    have hgram_nonneg : 0 ≤ dotProduct (firDesignMatrix f T J *ᵥ x)
        (firDesignMatrix f T J *ᵥ x) :=
      Finset.sum_nonneg fun t _ ↦ mul_self_nonneg _
    linarith [mul_pos hα hsum_pos]

/-- Normal Gradient Equation: whenever `\alpha \ge 0` and `\alpha I + A` is invertible (`IsUnit`),
`\mathbf{x}^* = (\alpha I + A)^{-1} \mathbf{b}` is the unique global minimizer of
`ridgeObjective f T J \alpha`. -/
theorem normalGradient_unique_minimizer (f : ℕ → ℝ) (T J : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (hunit : IsUnit (α • (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) + firGramMatrix f T J)) :
    let M := α • (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) + firGramMatrix f T J
    let x_star := M⁻¹ *ᵥ firTargetVec f T J
    (∀ x : Fin (J + 1) → ℝ,
      ridgeObjective f T J α x - ridgeObjective f T J α x_star =
        dotProduct (x - x_star) (M *ᵥ (x - x_star))) ∧
    (∀ x : Fin (J + 1) → ℝ, ridgeObjective f T J α x_star ≤ ridgeObjective f T J α x) ∧
    (∀ x : Fin (J + 1) → ℝ,
      ridgeObjective f T J α x = ridgeObjective f T J α x_star ↔ x = x_star) := by
  intro M x_star
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  have hM_symm : Mᵀ = M := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [M, firGramMatrix, Matrix.mul_apply]
    · simp [M, firGramMatrix, Matrix.mul_apply, hij, Ne.symm hij, mul_comm]
  have hMx : M *ᵥ x_star = firTargetVec f T J := by
    simp only [x_star, mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, one_mulVec]
  have hdiff : ∀ x : Fin (J + 1) → ℝ,
      ridgeObjective f T J α x - ridgeObjective f T J α x_star =
        dotProduct (x - x_star) (M *ᵥ (x - x_star)) := by
    intro x
    rw [ridgeObjective_eq_quadratic f T J α x, ridgeObjective_eq_quadratic f T J α x_star]
    have hsym : dotProduct x_star (M *ᵥ x) = dotProduct x (M *ᵥ x_star) := by
      rw [dotProduct_mulVec_left, hM_symm, dotProduct_comm]
    have hb1 : dotProduct (firTargetVec f T J) x = dotProduct x (M *ᵥ x_star) := by
      rw [hMx, dotProduct_comm]
    have hb2 : dotProduct (firTargetVec f T J) x_star = dotProduct x_star (M *ᵥ x_star) := by
      rw [hMx, dotProduct_comm]
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hsym, hb1, hb2]
    ring
  have hpsd : ∀ d : Fin (J + 1) → ℝ, 0 ≤ dotProduct d (M *ᵥ d) := by
    intro d
    have h1 : dotProduct d ((α • (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ)) *ᵥ d) =
        α * ∑ j : Fin (J + 1), (d j) ^ 2 := by
      simp only [dotProduct, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, sq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have h2 : dotProduct d (firGramMatrix f T J *ᵥ d) =
        dotProduct (firDesignMatrix f T J *ᵥ d) (firDesignMatrix f T J *ᵥ d) := by
      rw [firGramMatrix, ← mulVec_mulVec, dotProduct_mulVec_left, Matrix.transpose_transpose]
    simp only [M, add_mulVec, dotProduct_add, h1, h2]
    refine add_nonneg (mul_nonneg hα (Finset.sum_nonneg fun j _ ↦ sq_nonneg (d j))) ?_
    exact Finset.sum_nonneg fun t _ ↦ mul_self_nonneg _
  refine ⟨hdiff, ?_, ?_⟩
  · intro x
    have := hpsd (x - x_star)
    linarith [hdiff x]
  · intro x
    constructor
    · intro heq
      have h0 : dotProduct (x - x_star) (M *ᵥ (x - x_star)) = 0 := by
        linarith [hdiff x]
      have h1 : dotProduct (x - x_star) ((α • (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ)) *ᵥ
          (x - x_star)) = α * ∑ j : Fin (J + 1), ((x - x_star) j) ^ 2 := by
        simp only [dotProduct, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, sq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have h2 : dotProduct (x - x_star) (firGramMatrix f T J *ᵥ (x - x_star)) =
          dotProduct (firDesignMatrix f T J *ᵥ (x - x_star))
            (firDesignMatrix f T J *ᵥ (x - x_star)) := by
        rw [firGramMatrix, ← mulVec_mulVec, dotProduct_mulVec_left, Matrix.transpose_transpose]
      simp only [M, add_mulVec, dotProduct_add, h1, h2] at h0
      have hterm1 : 0 ≤ α * ∑ j : Fin (J + 1), ((x - x_star) j) ^ 2 :=
        mul_nonneg hα (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
      have hterm2 : 0 ≤ dotProduct (firDesignMatrix f T J *ᵥ (x - x_star))
          (firDesignMatrix f T J *ᵥ (x - x_star)) :=
        Finset.sum_nonneg fun t _ ↦ mul_self_nonneg _
      have h2_zero : dotProduct (firDesignMatrix f T J *ᵥ (x - x_star))
          (firDesignMatrix f T J *ᵥ (x - x_star)) = 0 := by linarith
      have h1_zero : α * ∑ j : Fin (J + 1), ((x - x_star) j) ^ 2 = 0 := by linarith
      have hΦd : firDesignMatrix f T J *ᵥ (x - x_star) = 0 := by
        ext t
        have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg _)).mp h2_zero
          t (Finset.mem_univ t)
        exact mul_self_eq_zero.mp hsq
      have hMd : M *ᵥ (x - x_star) = 0 := by
        rcases eq_or_lt_of_le hα with rfl | hα_pos
        · simp [M, firGramMatrix, ← mulVec_mulVec, hΦd]
        · have hsum0 : ∑ j : Fin (J + 1), ((x - x_star) j) ^ 2 = 0 :=
            (mul_eq_zero.mp h1_zero).resolve_left (ne_of_gt hα_pos)
          have hd0 : x - x_star = 0 := by
            ext j
            have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp hsum0
              j (Finset.mem_univ j)
            exact sq_eq_zero_iff.mp hsq
          simp [hd0]
      have hinv := congrArg (fun v ↦ M⁻¹ *ᵥ v) hMd
      simp only [mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, one_mulVec, mulVec_zero] at hinv
      exact sub_eq_zero.mp hinv
    · rintro rfl
      rfl

/-- Normal Gradient Equation under `\det(\alpha I + A) \neq 0` (Section 3). -/
theorem normalGradient_unique_minimizer_of_det_ne_zero (f : ℕ → ℝ) (T J : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (hdet : (α • (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) + firGramMatrix f T J).det ≠ 0) :
    let M := α • (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) + firGramMatrix f T J
    let x_star := M⁻¹ *ᵥ firTargetVec f T J
    (∀ x : Fin (J + 1) → ℝ, ridgeObjective f T J α x - ridgeObjective f T J α x_star =
      dotProduct (x - x_star) (M *ᵥ (x - x_star))) ∧
    (∀ x : Fin (J + 1) → ℝ, ridgeObjective f T J α x_star ≤ ridgeObjective f T J α x) ∧
    (∀ x : Fin (J + 1) → ℝ,
      ridgeObjective f T J α x = ridgeObjective f T J α x_star ↔ x = x_star) :=
  normalGradient_unique_minimizer f T J hα
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))

/-- Normal Gradient Equation for `\alpha > 0` (Section 3). -/
theorem normalGradient_unique_minimizer_of_pos (f : ℕ → ℝ) (T J : ℕ) {α : ℝ} (hα : 0 < α) :
    let M := α • (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) + firGramMatrix f T J
    let x_star := M⁻¹ *ᵥ firTargetVec f T J
    (∀ x : Fin (J + 1) → ℝ, ridgeObjective f T J α x - ridgeObjective f T J α x_star =
      dotProduct (x - x_star) (M *ᵥ (x - x_star))) ∧
    (∀ x : Fin (J + 1) → ℝ, ridgeObjective f T J α x_star ≤ ridgeObjective f T J α x) ∧
    (∀ x : Fin (J + 1) → ℝ,
      ridgeObjective f T J α x = ridgeObjective f T J α x_star ↔ x = x_star) :=
  normalGradient_unique_minimizer f T J (le_of_lt hα) (ridgeMatrix_posDef_of_pos f T J hα).isUnit

/-- Counterexample showing `0 \le \alpha` is necessary in
`normalGradient_unique_minimizer_of_det_ne_zero` (`main.tex:290`): for `f = 0`, `T = 2`, `J = 0`,
and `\alpha = -2 < 0`, `\det(\alpha I + A) = -1 \neq 0`, yet `(\alpha I + A)^{-1} \mathbf{b}`
strictly maximizes `F(\cdot; \alpha)` instead of minimizing it. -/
theorem erratum_normalGradient_neg_alpha_counterexample :
    let f : ℕ → ℝ := fun _ ↦ 0
    let M := (-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + firGramMatrix f 2 0
    let x_star := M⁻¹ *ᵥ firTargetVec f 2 0
    M.det ≠ 0 ∧ ridgeObjective f 2 0 (-2) (fun _ ↦ 1) < ridgeObjective f 2 0 (-2) x_star := by
  intro f M x_star
  have hM : M = Matrix.of ![![(-1 : ℝ)]] := by
    have hgram := (firGramMatrix_entries f 2 0).1
    simp only [Nat.sub_self, Finset.Icc_self, Finset.card_singleton, Nat.cast_one] at hgram
    ext i j
    fin_cases i; fin_cases j
    simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.of_apply]
    change -2 + firGramMatrix f 2 0 0 0 = (-1 : ℝ)
    rw [hgram]
    norm_num
  have hdet : M.det = -1 := by
    rw [hM, Matrix.det_fin_one]
    rfl
  have hb : firTargetVec f 2 0 = 0 := by
    have htar := (firTargetVec_entries f 2 0).1
    simp only [f, Finset.sum_const_zero] at htar
    ext i
    fin_cases i
    exact htar
  have hx : x_star = 0 := by
    simp [x_star, hb]
  have hobj_star : ridgeObjective f 2 0 (-2) x_star = 0 := by
    simp [ridgeObjective, firEval, f, hx]
  have hobj_one : ridgeObjective f 2 0 (-2) (fun _ ↦ 1) = -1 := by
    simp [ridgeObjective, firEval, f]
    norm_num
  refine ⟨by rw [hdet]; norm_num, ?_⟩
  linarith

/-- Data preprocessing transforming cumulative confirmed cases `\tilde{I}` and cumulative
vaccinations `\tilde{V}` into active simultaneous compartments `(S, A, I, V, R, D)` at day `t`. -/
noncomputable def preprocessCompartments (N₀ B μ σ p : ℝ)
    (I_cum V_cum R D : ℕ → ℝ) (t : ℕ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  let I_t := (I_cum t - R t - D t) * (1 - μ)
  let V_t := V_cum t * σ * (1 - μ)
  let A_t := p * I_t
  let S_t := (N₀ - A_t - I_t - V_t - R t - D t + (t : ℝ) * B) * (1 - μ)
  (S_t, A_t, I_t, V_t, R t, D t)

/-- Definition unfolding lemma for `preprocessCompartments`. -/
theorem preprocessCompartments_def (N₀ B μ σ p : ℝ) (I_cum V_cum R D : ℕ → ℝ) (t : ℕ) :
    preprocessCompartments N₀ B μ σ p I_cum V_cum R D t =
      let I_t := (I_cum t - R t - D t) * (1 - μ); let V_t := V_cum t * σ * (1 - μ)
      let A_t := p * I_t
      ((N₀ - A_t - I_t - V_t - R t - D t + (t : ℝ) * B) * (1 - μ), A_t, I_t, V_t, R t, D t) := by
  rw [preprocessCompartments]

/-- Recursive multi-step FIR forecast `\hat{f}_J(t)` for `t \ge \ell_T`, using observed data
`f(s)` for `s < \ell_T` and previously predicted values `\hat{f}_J(s)` for `s \ge \ell_T`
(Algorithm 1). -/
noncomputable def firAutoregressiveForecast {J : ℕ} (x : Fin (J + 1) → ℝ) (f : ℕ → ℝ) (lT : ℕ) :
    ℕ → ℝ
  | 0 => f 0
  | t + 1 =>
    if t + 1 < lT then f (t + 1)
    else x 0 + ∑ j : Fin J, x j.succ * firAutoregressiveForecast x f lT (t + 1 - (j.1 + 1))
termination_by t => t
decreasing_by omega

/-- Validation residual `\mathrm{err}(J) = \sum_{t=\ell_T}^{T-2} |\hat{f}_J(t) - f(t)|` for
order `J` (Algorithm 1). -/
noncomputable def firValidationError (f : ℕ → ℝ) (T lT : ℕ) (α : ℝ) (J : ℕ) : ℝ :=
  let M := α • (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) + firGramMatrix f (lT + 1) J
  let x := M⁻¹ *ᵥ firTargetVec f (lT + 1) J
  ∑ t ∈ Finset.Icc lT (T - 2), |firAutoregressiveForecast x f lT t - f t|

private noncomputable def argminList (score : ℕ → ℝ) : ℕ → List ℕ → ℕ
  | best, [] => best
  | best, y :: ys =>
    if score y < score best then argminList score y ys else argminList score best ys

private lemma argminList_spec (score : ℕ → ℝ) (best : ℕ) (ys : List ℕ) :
    argminList score best ys ∈ best :: ys ∧
      ∀ z ∈ best :: ys, score (argminList score best ys) ≤ score z := by
  induction ys generalizing best with
  | nil =>
    simp [argminList]
  | cons y ys ih =>
    simp only [argminList]
    split_ifs with hlt
    · obtain ⟨hmem, hle⟩ := ih y
      refine ⟨?_, ?_⟩
      · rcases List.mem_cons.mp hmem with heq | htail
        · rw [heq]
          exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact le_trans (hle y (List.mem_cons_self ..)) (le_of_lt hlt)
        · exact hle z hz'
    · obtain ⟨hmem, hle⟩ := ih best
      refine ⟨?_, ?_⟩
      · rcases List.mem_cons.mp hmem with heq | htail
        · rw [heq]
          exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hle z (List.mem_cons_self ..)
        · rcases List.mem_cons.mp hz' with rfl | htail
          · exact le_trans (hle best (List.mem_cons_self ..)) (not_lt.mp hlt)
          · exact hle z (List.mem_cons_of_mem _ htail)

/-- Algorithm 1: Best Order Searcher selecting `J_{\mathrm{fit}} \in [L_J, U_J]` minimizing
validation residual `\mathrm{err}(J)`. -/
noncomputable def bestOrderSearcher (f : ℕ → ℝ) (T lT L_J U_J : ℕ) (α : ℝ) : ℕ :=
  argminList (firValidationError f T lT α) L_J ((Finset.Icc L_J U_J).toList)

/-- Whenever `L_J \le U_J`, `bestOrderSearcher` returns an order in `[L_J, U_J]` whose
validation error is at most `firValidationError f T lT \alpha J` for every `J \in [L_J, U_J]`. -/
theorem bestOrderSearcher_minimizes_err {f : ℕ → ℝ} {T lT L_J U_J : ℕ} (hLU : L_J ≤ U_J)
    (α : ℝ) :
    bestOrderSearcher f T lT L_J U_J α ∈ Finset.Icc L_J U_J ∧
      ∀ J ∈ Finset.Icc L_J U_J,
        firValidationError f T lT α (bestOrderSearcher f T lT L_J U_J α) ≤
          firValidationError f T lT α J := by
  obtain ⟨hmem, hle⟩ :=
    argminList_spec (firValidationError f T lT α) L_J (Finset.Icc L_J U_J).toList
  rw [bestOrderSearcher]
  refine ⟨?_, ?_⟩
  · rcases List.mem_cons.mp hmem with heq | htail
    · rw [heq]
      exact Finset.left_mem_Icc.mpr hLU
    · exact Finset.mem_toList.mp htail
  · intro J hJ
    exact hle J (List.mem_cons_of_mem _ (Finset.mem_toList.mpr hJ))

/-- One-step FIR rate prediction helper used in Algorithm 2. -/
noncomputable def predictNextRate (series : ℕ → ℝ) (T lT L_J U_J : ℕ) (α : ℝ) : ℝ :=
  let J := bestOrderSearcher series T lT L_J U_J α
  let M := α • (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) + firGramMatrix series T J
  let x := M⁻¹ *ᵥ firTargetVec series T J
  firEval x series (T - 1)

/-- Algorithm 2: Short-Term Prediction for day `T - 1` rates and day `T` compartments, clamping
negative `\beta(t)` and `\hat{\beta}(T - 1)` to `0`. -/
noncomputable def shortTermPredict (N₀ B μ : ℝ) (T lT L_J U_J : ℕ)
    (α₁ α₂ α₃ α₄ α₅ : ℝ) (hist : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :
    (ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
  let rates : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ := fun t ↦
    let (ρ, γ, w, v, β) := recoverRates μ N₀ (hist t) (hist (t + 1))
    (ρ, γ, w, v, max β 0)
  let ρ_hat := predictNextRate (fun t ↦ (rates t).1) T lT L_J U_J α₁
  let γ_hat := predictNextRate (fun t ↦ (rates t).2.1) T lT L_J U_J α₂
  let w_hat := predictNextRate (fun t ↦ (rates t).2.2.1) T lT L_J U_J α₃
  let v_hat := predictNextRate (fun t ↦ (rates t).2.2.2.1) T lT L_J U_J α₄
  let β_hat := max (predictNextRate (fun t ↦ (rates t).2.2.2.2) T lT L_J U_J α₅) 0
  let nextState := discreteSAIVRDStep B μ N₀ ρ_hat γ_hat w_hat v_hat β_hat (hist (T - 1))
  ((ρ_hat, γ_hat, w_hat, v_hat, β_hat), nextState)

/-- Definition unfolding lemma for `shortTermPredict`. -/
theorem shortTermPredict_def (N₀ B μ : ℝ) (T lT L_J U_J : ℕ)
    (α₁ α₂ α₃ α₄ α₅ : ℝ) (hist : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :
    shortTermPredict N₀ B μ T lT L_J U_J α₁ α₂ α₃ α₄ α₅ hist =
      let rates : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ := fun t ↦
        let r := recoverRates μ N₀ (hist t) (hist (t + 1))
        (r.1, r.2.1, r.2.2.1, r.2.2.2.1, max r.2.2.2.2 0)
      let ρ_hat := predictNextRate (fun t ↦ (rates t).1) T lT L_J U_J α₁
      let γ_hat := predictNextRate (fun t ↦ (rates t).2.1) T lT L_J U_J α₂
      let w_hat := predictNextRate (fun t ↦ (rates t).2.2.1) T lT L_J U_J α₃
      let v_hat := predictNextRate (fun t ↦ (rates t).2.2.2.1) T lT L_J U_J α₄
      let β_hat := max (predictNextRate (fun t ↦ (rates t).2.2.2.2) T lT L_J U_J α₅) 0
      ((ρ_hat, γ_hat, w_hat, v_hat, β_hat),
        discreteSAIVRDStep B μ N₀ ρ_hat γ_hat w_hat v_hat β_hat (hist (T - 1))) := by
  rw [shortTermPredict]

/-- The predicted transmission rate `\hat{\beta}(T - 1)` produced by `shortTermPredict` is
always non-negative. -/
theorem shortTermPredict_beta_nonneg (N₀ B μ : ℝ) (T lT L_J U_J : ℕ)
    (α₁ α₂ α₃ α₄ α₅ : ℝ) (hist : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :
    0 ≤ (shortTermPredict N₀ B μ T lT L_J U_J α₁ α₂ α₃ α₄ α₅ hist).1.2.2.2.2 :=
  le_max_right _ 0

/-- Algorithm 3: Multi-day iterative forecast extending `hist` by `d + 1` days
(`T, T + 1, \dots, T + d`). -/
noncomputable def multiDayPredict (N₀ B μ : ℝ) (T lT L_J U_J : ℕ)
    (α₁ α₂ α₃ α₄ α₅ : ℝ) (hist : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :
    ℕ → (ℝ × ℝ × ℝ × ℝ × ℝ) × (ℕ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)
  | 0 =>
    let step := shortTermPredict N₀ B μ T lT L_J U_J α₁ α₂ α₃ α₄ α₅ hist
    (step.1, fun t ↦ if t = T then step.2 else hist t)
  | d + 1 =>
    let prev := multiDayPredict N₀ B μ T lT L_J U_J α₁ α₂ α₃ α₄ α₅ hist d
    let T' := T + d + 1
    let step := shortTermPredict N₀ B μ T' lT L_J U_J α₁ α₂ α₃ α₄ α₅ prev.2
    (step.1, fun t ↦ if t = T' then step.2 else prev.2 t)

/-- Algorithm 3 yields non-negative `\hat{\beta}` on every forecast day `d`. -/
theorem multiDayPredict_beta_nonneg (N₀ B μ : ℝ) (T lT L_J U_J : ℕ)
    (α₁ α₂ α₃ α₄ α₅ : ℝ) (hist : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (d : ℕ) :
    0 ≤ (multiDayPredict N₀ B μ T lT L_J U_J α₁ α₂ α₃ α₄ α₅ hist d).1.2.2.2.2 := by
  cases d with
  | zero => exact shortTermPredict_beta_nonneg N₀ B μ T lT L_J U_J α₁ α₂ α₃ α₄ α₅ hist
  | succ d => exact shortTermPredict_beta_nonneg N₀ B μ (T + d + 1) lT L_J U_J α₁ α₂ α₃ α₄ α₅ _

/-- Algorithm 3 preserves `hist t` for every historical day `t < T`. -/
theorem multiDayPredict_hist_eq_of_lt (N₀ B μ : ℝ) (T lT L_J U_J : ℕ)
    (α₁ α₂ α₃ α₄ α₅ : ℝ) (hist : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (d : ℕ) {t : ℕ} (ht : t < T) :
    (multiDayPredict N₀ B μ T lT L_J U_J α₁ α₂ α₃ α₄ α₅ hist d).2 t = hist t := by
  induction d with
  | zero => simp [multiDayPredict, Nat.ne_of_lt ht]
  | succ d ih =>
    dsimp only [multiDayPredict]
    rw [ite_eq_right (by omega), ih]

/-- Algorithm 3 preserves each day's predicted compartment state across subsequent iterative rollout
days (`d₁ \le d₂` and `t \le T + d₁`). -/
theorem multiDayPredict_eq_of_le (N₀ B μ : ℝ) (T lT L_J U_J : ℕ)
    (α₁ α₂ α₃ α₄ α₅ : ℝ) (hist : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {t : ℕ} (ht : t ≤ T + d₁) :
    (multiDayPredict N₀ B μ T lT L_J U_J α₁ α₂ α₃ α₄ α₅ hist d₂).2 t =
      (multiDayPredict N₀ B μ T lT L_J U_J α₁ α₂ α₃ α₄ α₅ hist d₁).2 t := by
  induction d₂ with
  | zero =>
    obtain rfl : d₁ = 0 := by omega
    rfl
  | succ d ih =>
    rcases eq_or_lt_of_le hd with rfl | hlt
    · rfl
    · dsimp only [multiDayPredict]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ih (by omega)]

private noncomputable def witnessHist : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
  | 0 => (500, 10, 10, 10, 10, 10)
  | t + 1 =>
    discreteSAIVRDStep 10 (1 / 100) 1000
      (1 / 100) (1 / 10) (1 / 10) (1 / 100) (1 / ((t : ℝ) + 1000)) (witnessHist t)

private lemma witnessHist_pos_and_bounded (t : ℕ) :
    0 < (witnessHist t).1 ∧ (witnessHist t).1 ≤ 1000 ∧
    0 < (witnessHist t).2.1 ∧ (witnessHist t).2.1 ≤ 10 ∧
    0 < (witnessHist t).2.2.1 ∧
    0 < (witnessHist t).2.2.2.1 ∧
    0 < (witnessHist t).2.2.2.2.1 ∧
    0 < (witnessHist t).2.2.2.2.2 := by
  induction t with
  | zero =>
    simp only [witnessHist]
    norm_num
  | succ t ih =>
    obtain ⟨S, A, I, V, R, D, hEq⟩ :
        ∃ S A I V R D, witnessHist t = (S, A, I, V, R, D) := ⟨_, _, _, _, _, _, rfl⟩
    rw [hEq] at ih
    rcases ih with ⟨hS_pos, hS_le, hA_pos, hA_le, hI_pos, hV_pos, hR_pos, hD_pos⟩
    simp only [witnessHist, hEq, discreteSAIVRDStep]
    set β : ℝ := 1 / ((t : ℝ) + 1000)
    have hβ_pos : 0 < β := by positivity
    have hβ_le : β ≤ 1 / 1000 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) t])
    have hβAS_pos : 0 < (β / 1000) * A * S := by positivity
    have hβA_le : (β / 1000) * A ≤ 1 / 100000 := by nlinarith
    have hβAS_le : (β / 1000) * A * S ≤ (1 / 100000) * S := by nlinarith
    have hβS_le : (β / 1000) * S ≤ 1 / 1000 := by nlinarith
    have hβSA_le : (β / 1000) * A * S ≤ (1 / 1000) * A := by nlinarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Unconditional non-vacuity witness for Section 3: on concrete strictly
positive inputs `(N₀, B, μ, T, lT, L_J, U_J, α) = (1000, 10, 1/100, 5, 3, 1, 2, 1/10)` and a
strictly positive compartment history `hist`, `recoverRates_left_inv` holds on consecutive days,
`ridgeMatrix_posDef_of_pos` and `normalGradient_unique_minimizer_of_pos` hold for candidate FIR
orders `J ∈ [1, 2]`, `bestOrderSearcher_minimizes_err` holds on `[1, 2]`, and both
`shortTermPredict` and `multiDayPredict` yield non-negative `\hat{\beta}`. -/
theorem timeVaryingForecast_witness :
    ∃ hist : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ,
      (∀ t, 0 < (hist t).1 ∧ 0 < (hist t).2.1 ∧ 0 < (hist t).2.2.1 ∧
        0 < (hist t).2.2.2.1 ∧ 0 < (hist t).2.2.2.2.1 ∧ 0 < (hist t).2.2.2.2.2) ∧
      (∀ t, hist (t + 1) = discreteSAIVRDStep 10 (1 / 100) 1000
        (1 / 100) (1 / 10) (1 / 10) (1 / 100) (1 / ((t : ℝ) + 1000)) (hist t) ∧
        recoverRates (1 / 100) 1000 (hist t) (hist (t + 1)) =
          (1 / 100, 1 / 10, 1 / 10, 1 / 100, 1 / ((t : ℝ) + 1000))) ∧
      (let f : ℕ → ℝ := fun t ↦ (recoverRates (1 / 100) 1000 (hist t) (hist (t + 1))).2.2.2.2
       (∀ J ∈ Finset.Icc 1 2,
         ((1 / 10 : ℝ) • (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) +
           firGramMatrix f 5 J).PosDef) ∧
       (∀ J ∈ Finset.Icc 1 2,
         let M := (1 / 10 : ℝ) • (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) +
           firGramMatrix f 5 J
         let x_star := M⁻¹ *ᵥ firTargetVec f 5 J
         (∀ x : Fin (J + 1) → ℝ, ridgeObjective f 5 J (1 / 10) x -
           ridgeObjective f 5 J (1 / 10) x_star =
             dotProduct (x - x_star) (M *ᵥ (x - x_star))) ∧
         (∀ x : Fin (J + 1) → ℝ,
           ridgeObjective f 5 J (1 / 10) x_star ≤ ridgeObjective f 5 J (1 / 10) x) ∧
         (∀ x : Fin (J + 1) → ℝ,
           ridgeObjective f 5 J (1 / 10) x = ridgeObjective f 5 J (1 / 10) x_star ↔ x = x_star)) ∧
       (bestOrderSearcher f 5 3 1 2 (1 / 10) ∈ Finset.Icc 1 2 ∧
         ∀ J ∈ Finset.Icc 1 2,
           firValidationError f 5 3 (1 / 10) (bestOrderSearcher f 5 3 1 2 (1 / 10)) ≤
             firValidationError f 5 3 (1 / 10) J)) ∧
      0 ≤ (shortTermPredict 1000 10 (1 / 100) 5 3 1 2
        (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10) hist).1.2.2.2.2 ∧
      (∀ d : ℕ, 0 ≤ (multiDayPredict 1000 10 (1 / 100) 5 3 1 2
        (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10) hist d).1.2.2.2.2) := by
  refine ⟨witnessHist, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨hS, _, hA, _, hI, hV, hR, hD⟩ := witnessHist_pos_and_bounded t
    exact ⟨hS, hA, hI, hV, hR, hD⟩
  · intro t
    obtain ⟨hS, _, hA, _, hI, _⟩ := witnessHist_pos_and_bounded t
    refine ⟨rfl, ?_⟩
    exact recoverRates_left_inv (by norm_num) (ne_of_gt hS) (ne_of_gt hA) (ne_of_gt hI)
  · dsimp only
    set f : ℕ → ℝ :=
      fun t ↦ (recoverRates (1 / 100) 1000 (witnessHist t) (witnessHist (t + 1))).2.2.2.2
    refine ⟨?_, ?_, ?_⟩
    · intro J _
      exact ridgeMatrix_posDef_of_pos f 5 J (by norm_num)
    · intro J _
      exact normalGradient_unique_minimizer_of_pos f 5 J (by norm_num)
    · exact bestOrderSearcher_minimizes_err (by decide : 1 ≤ 2) (1 / 10)
  · exact shortTermPredict_beta_nonneg 1000 10 (1 / 100) 5 3 1 2
      (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10) witnessHist
  · intro d
    exact multiDayPredict_beta_nonneg 1000 10 (1 / 100) 5 3 1 2
      (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10) witnessHist d

end Papers.arxiv_2209_02880
