module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niall F. Robertson, Albert Akhriev, Jiri
   Vala, Sergiy Zhuk, "Escaping barren plateaus in approximate quantum compiling",
   arXiv:2210.09191, https://arxiv.org/abs/2210.09191. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2210_09191.BarrenPlateaus
public import Papers.arxiv_2210_09191.Trotter
public import Papers.arxiv_2210_09191.TruncatedCost

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Adaptive Weighting, Surrogate Cost Models, Hysteresis, and Non-Degenerate Witnesses

Formalizes Section 4 (adaptive `α(k)` tightening-grip convergence), Appendix A (Equation (36):
exponentially smoothed weighting schedule `w^k`), and Appendix B (Equations (37)–(38), Footnote 1,
exact surrogate equivalence, envelope fast-gradient identity, max-surrogate bounds, and 10%
hysteresis leader update) of Robertson, Akhriev, Vala, and Zhuk,
*"Escaping barren plateaus in approximate quantum compiling"* (`arXiv:2210.09191`), together with
unconditional non-degenerate multi-qubit witnesses of the main theorems.

## Main definitions

* `adaptiveWeight`: smoothed weight recurrence `w^k = 0.1 √(C^{k-1}) + 0.9 w^{k-1}`, `w^0 = 1`
  (Appendix A, Eq. (36)).
* `flipAmplitudeVec`, `compositeFlipState`: single-flip amplitude vector
  `y = (⟨0|V†|ψ₀⟩, ⟨0|X₁ V†|ψ₀⟩, …, ⟨0|Xₙ V†|ψ₀⟩)` and composite state
  `β₀ |0⟩ + ∑_j β_j X_j |0⟩` (Appendix B, Footnote 1).
* `surrogateObj`, `optimalSurrogateBeta`, `surrogateCost`: fixed-`β` surrogate objective,
  Cauchy–Schwarz maximizer `β^* ∝ y`, and minimized surrogate cost `C_lhs^surr(θ; α)` (Eq. (37)).
* `maxFlipProbSq`, `maxSurrogateCost`: single-component max-surrogate cost `C_lhs^max(θ; α)`
  (Appendix B, Eq. (38)).
* `hysteresisUpdate`: 10% hysteresis rule for updating the leading component `j_max` (Appendix B).

## Main results

* `mul_stateGlobalCost_le_truncatedLocalCost1`, `tendsto_stateGlobalCost_of_adaptive`:
  quantitative tightening-grip inequality `(1 - α) C_G ≤ C_L^{(1)}(α)` and convergence
  `C_L^{(1)}(α_k) → 0, α_k → 0 ⟹ C_G → 0` (Section 4).
* `adaptiveWeight_mem_Icc`, `tendsto_adaptiveWeight_zero`: `[0, 1]`-invariance and convergence
  `C^k → 0 ⟹ w^k → 0` for Equation (36) (Appendix A).
* `inner_compositeFlipState_eq_inner_flipAmplitudeVec`, `surrogateObj_ge_truncatedLocalCost1`,
  `surrogateObj_optimalSurrogateBeta`, `surrogateCost_eq_truncatedLocalCost1`: exact equality
  `C_lhs^surr(θ; α) = C_L^{(1)}(α)` via Cauchy–Schwarz (Appendix B, Eq. (37) & Footnote 1).
* `hasDerivAt_surrogateObj_iff`, `deriv_surrogateObj_eq_deriv_truncatedLocalCost1`: envelope /
  fast-gradient theorem proving that differentiating the fixed-`β^*` surrogate (two dot products)
  yields the exact derivative of `C_L^{(1)}(α)` (Appendix B).
* `maxSurrogateCost_bounds`, `maxSurrogateCost_eq_zero_iff`, `one_sub_maxSurrogateCost_ge`:
  sandwich `0 ≤ C_L^{(1)}(α) = C_lhs^surr ≤ C_lhs^max ≤ C_G ≤ 1`, minimizer preservation for
  `α < 1`, and `(1/(n+1))`-factor progress bound (Appendix B, Eq. (38)).
* `hysteresisUpdate_ge`: 90%-of-maximum amplitude retention under hysteresis (Appendix B).
* `witness_twoQubit_paramCircuit`, `witness_threeQubit_variance`, `witness_twoSite_and_xxxChain`:
  unconditional non-degenerate multi-qubit witnesses of the main theorems.
-/

public section

namespace Papers.arxiv_2210_09191

open Complex Matrix Cslib.Quantum Filter
open scoped Topology

/-! ### Section 4 & Appendix A: Tightening-grip convergence and smoothed weights (Eq. (36)) -/

/-- **Section 4 (line 469)**: Quantitative tightening-grip inequality
`(1 - α) C_G(V, ψ₀) ≤ C_L^{(1)}(α)(V, ψ₀)` for `α ≥ 0` and normalized `ψ₀`. -/
theorem mul_stateGlobalCost_le_truncatedLocalCost1 {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) {ψ₀ : Qubits n} (hψ : ‖ψ₀‖ = 1) :
    (1 - α) * stateGlobalCost V ψ₀ ≤ truncatedLocalCost1 α V ψ₀ := by
  have h1 := truncatedLocalCost1_nonneg (α := 1) le_rfl V hψ
  rw [truncatedLocalCost1_eq] at h1 ⊢
  rw [stateGlobalCost_eq_one_sub_inner_sq]
  have hsum_le : ∑ j : Fin n, ‖inner ℂ (ketZero n) (unitaryEquiv (pauliXAt j * star V) ψ₀)‖ ^ 2 ≤
      1 - ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2 := by
    linarith
  nlinarith

/-- For `0 ≤ α < 1` and normalized `ψ₀`, `C_G ≤ C_L^{(1)}(α) / (1 - α)`. -/
theorem stateGlobalCost_le_truncatedLocalCost1_div {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) {ψ₀ : Qubits n} (hψ : ‖ψ₀‖ = 1) :
    stateGlobalCost V ψ₀ ≤ truncatedLocalCost1 α V ψ₀ / (1 - α) := by
  rw [le_div_iff₀ (by linarith)]
  linarith [mul_stateGlobalCost_le_truncatedLocalCost1 hα0 V hψ]

/-- Bounds `0 ≤ C_G(V, ψ₀) ≤ 1` for any unitary `V` and normalized state `ψ₀`. -/
theorem stateGlobalCost_bounds {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) {ψ₀ : Qubits n} (hψ : ‖ψ₀‖ = 1) :
    0 ≤ stateGlobalCost V ψ₀ ∧ stateGlobalCost V ψ₀ ≤ 1 := by
  rw [stateGlobalCost_eq_one_sub_inner_sq]
  have hcs : ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ≤ 1 := by
    calc ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖
        ≤ ‖ketZero n‖ * ‖unitaryEquiv (star V) ψ₀‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [norm_ketZero, LinearIsometryEquiv.norm_map, hψ, mul_one]
  exact ⟨by nlinarith [norm_nonneg (inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀))],
    by nlinarith [sq_nonneg ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖]⟩

/-- **Section 4 (line 469)**: Whenever `α_k → 0` (`α_k ≥ 0`) and `C_L^{(1)}(α_k; V_k, ψ₀) → 0`,
the global cost `C_G(V_k, ψ₀)` converges to `0`. -/
theorem tendsto_stateGlobalCost_of_adaptive {n : ℕ} {ψ₀ : Qubits n} (hψ : ‖ψ₀‖ = 1)
    {V : ℕ → Matrix.unitaryGroup (Fin n → Bool) ℂ} {α : ℕ → ℝ}
    (hα0 : ∀ k, 0 ≤ α k) (hα : Tendsto α atTop (𝓝 0))
    (hcost : Tendsto (fun k ↦ truncatedLocalCost1 (α k) (V k) ψ₀) atTop (𝓝 0)) :
    Tendsto (fun k ↦ stateGlobalCost (V k) ψ₀) atTop (𝓝 0) := by
  have hden : Tendsto (fun k ↦ 1 - α k) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hα
  have hdiv : Tendsto (fun k ↦ truncatedLocalCost1 (α k) (V k) ψ₀ / (1 - α k)) atTop (𝓝 0) := by
    simpa [Pi.div_def] using hcost.div hden (by norm_num : (1 - 0 : ℝ) ≠ 0)
  have hlt1 : ∀ᶠ k in atTop, α k < 1 :=
    hα.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  refine squeeze_zero' (Eventually.of_forall fun k ↦ (stateGlobalCost_bounds (V k) hψ).1) ?_ hdiv
  filter_upwards [hlt1] with k hk
  exact stateGlobalCost_le_truncatedLocalCost1_div (hα0 k) hk (V k) hψ

/-- **Appendix A, Equation (36) (`eq:weight`)**: Exponentially smoothed adaptive weight recurrence
`w^0 = 1`, `w^{k+1} = 0.1 √(C^k) + 0.9 w^k`. -/
noncomputable def adaptiveWeight (C : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 / 10 : ℝ) * Real.sqrt (C k) + (9 / 10 : ℝ) * adaptiveWeight C k

@[simp] theorem adaptiveWeight_zero (C : ℕ → ℝ) : adaptiveWeight C 0 = 1 := by rfl

theorem adaptiveWeight_succ (C : ℕ → ℝ) (k : ℕ) :
    adaptiveWeight C (k + 1) =
      (1 / 10 : ℝ) * Real.sqrt (C k) + (9 / 10 : ℝ) * adaptiveWeight C k := by
  rfl

/-- Equation (36) preserves `[0, 1]` whenever every cost iterate lies in `[0, 1]`. -/
theorem adaptiveWeight_mem_Icc {C : ℕ → ℝ} (hC : ∀ k, C k ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    adaptiveWeight C k ∈ Set.Icc (0 : ℝ) 1 := by
  induction k with
  | zero => simp [adaptiveWeight_zero]
  | succ k ih =>
    rw [adaptiveWeight_succ]
    have hsq0 : 0 ≤ Real.sqrt (C k) := Real.sqrt_nonneg _
    have hsq1 : Real.sqrt (C k) ≤ 1 := Real.sqrt_le_one.mpr (hC k).2
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

/-- Equation (36): If `C^k → 0`, then the smoothed weights satisfy `w^k → 0`. -/
theorem tendsto_adaptiveWeight_zero {C : ℕ → ℝ} (hC : Tendsto C atTop (𝓝 0)) :
    Tendsto (adaptiveWeight C) atTop (𝓝 0) := by
  have hw0 : ∀ k, 0 ≤ adaptiveWeight C k := by
    intro k
    induction k with
    | zero => norm_num [adaptiveWeight_zero]
    | succ k ih =>
      rw [adaptiveWeight_succ]
      have := Real.sqrt_nonneg (C k)
      linarith
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (C k)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hC
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hsqrt) (ε / 2) (by linarith)
  have hbound : ∀ m : ℕ, adaptiveWeight C (N₁ + m) ≤
      ε / 2 + (9 / 10 : ℝ) ^ m * adaptiveWeight C N₁ := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, pow_zero, one_mul]
      linarith
    | succ m ih =>
      rw [← add_assoc, adaptiveWeight_succ, pow_succ']
      have hsq : Real.sqrt (C (N₁ + m)) < ε / 2 := by
        have h := hN₁ (N₁ + m) (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h
        exact h
      nlinarith
  have hpow : Tendsto (fun m : ℕ ↦ (9 / 10 : ℝ) ^ m * adaptiveWeight C N₁) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by norm_num : (9 / 10 : ℝ) < 1)).mul_const (adaptiveWeight C N₁)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hpow) (ε / 2) (by linarith)
  refine ⟨N₁ + N₂, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hw0 k)]
  have hkeq : k = N₁ + (k - N₁) := by omega
  have h1 := hbound (k - N₁)
  rw [← hkeq] at h1
  have h2 := hN₂ (k - N₁) (by omega)
  have hnn : 0 ≤ (9 / 10 : ℝ) ^ (k - N₁) * adaptiveWeight C N₁ :=
    mul_nonneg (by positivity) (hw0 N₁)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h2
  linarith

/-! ### Appendix B: Surrogate model `C_lhs^surr` and Footnote 1 (Equation (37)) -/

/-- Appendix B (Footnote 1): Single-flip amplitude vector `y ∈ ℂ^{n+1}` indexed by `Option (Fin n)`
with `y none = ⟨0| V† |ψ₀⟩` and `y (some j) = ⟨0| X_j V† |ψ₀⟩`. -/
noncomputable def flipAmplitudeVec {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    EuclideanSpace ℂ (Option (Fin n)) :=
  WithLp.toLp 2 (Option.elim'
    (inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀))
    (fun j ↦ inner ℂ (ketZero n) (unitaryEquiv (pauliXAt j * star V) ψ₀)))

@[simp] theorem flipAmplitudeVec_none {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    (flipAmplitudeVec V ψ₀).ofLp none = inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀) := by
  rfl

@[simp] theorem flipAmplitudeVec_some {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) (j : Fin n) :
    (flipAmplitudeVec V ψ₀).ofLp (some j) =
      inner ℂ (ketZero n) (unitaryEquiv (pauliXAt j * star V) ψ₀) := by
  rfl

/-- Squared Euclidean norm of `flipAmplitudeVec V ψ₀` equals `|y₀|² + ∑_j |y_j|²`. -/
theorem norm_sq_flipAmplitudeVec {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    ‖flipAmplitudeVec V ψ₀‖ ^ 2 =
      ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2 +
        ∑ j : Fin n, ‖inner ℂ (ketZero n) (unitaryEquiv (pauliXAt j * star V) ψ₀)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
  simp only [flipAmplitudeVec_none, flipAmplitudeVec_some]

/-- Appendix B (Eq. (37), line 656): Composite state `|Φ(β)⟩ = β₀ |0⟩ + ∑_{j=1}^n β_j X_j |0⟩`,
whose bra `⟨Φ(β)| = β₀* ⟨0| + ∑_{j=1}^n β_j* ⟨0| X_j` appears in Equation (37). -/
noncomputable def compositeFlipState {n : ℕ} (β : EuclideanSpace ℂ (Option (Fin n))) : Qubits n :=
  β.ofLp none • ketZero n +
    ∑ j : Fin n, β.ofLp (some j) • unitaryEquiv (pauliXAt j) (ketZero n)

private theorem pauliXAt_star {n : ℕ} (j : Fin n) : star (pauliXAt j) = pauliXAt j := by
  apply Subtype.ext
  ext y x
  rw [pauliXAt_eq_pauliXSubset_singleton]
  change star ((pauliXSubset {j} : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x y) =
    (pauliXSubset {j} : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x
  rw [pauliXSubset_apply, pauliXSubset_apply]
  have hiff : (x = flipBits {j} y) ↔ (y = flipBits {j} x) := by
    constructor <;> intro h <;> rw [h, flipBits_involutive]
  simp [hiff]

private theorem inner_pauliXAt_ketZero {n : ℕ} (j : Fin n)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    inner ℂ (unitaryEquiv (pauliXAt j) (ketZero n)) (unitaryEquiv (star V) ψ₀) =
      inner ℂ (ketZero n) (unitaryEquiv (pauliXAt j * star V) ψ₀) := by
  have h1 := (unitaryEquiv (pauliXAt j)).inner_map_map (ketZero n)
    (unitaryEquiv (pauliXAt j * star V) ψ₀)
  rw [← h1]
  congr 1
  have hsq : pauliXAt j * pauliXAt j = 1 := by
    nth_rw 1 [← pauliXAt_star j]
    exact Unitary.coe_star_mul_self _ |> Subtype.ext
  rw [← unitaryEquiv_mul (pauliXAt j) (pauliXAt j * star V), ← mul_assoc, hsq, one_mul]

/-- **Appendix B, Footnote 1**: The composite-state overlap equals the inner product
`⟨β, y⟩ = ∑_i β_i* y_i` in `ℂ^{n+1}`. -/
theorem inner_compositeFlipState_eq_inner_flipAmplitudeVec {n : ℕ}
    (β : EuclideanSpace ℂ (Option (Fin n)))
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    inner ℂ (compositeFlipState β) (unitaryEquiv (star V) ψ₀) =
      inner ℂ β (flipAmplitudeVec V ψ₀) := by
  unfold compositeFlipState
  rw [inner_add_left, inner_smul_left, sum_inner]
  conv_rhs => rw [PiLp.inner_apply, Fintype.sum_option]
  simp only [flipAmplitudeVec_none, flipAmplitudeVec_some, RCLike.inner_apply,
    starRingEnd_apply]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_left, inner_pauliXAt_ketZero]
    simp only [starRingEnd_apply]
    ring

/-- Fixed-`β` objective inside the minimum of Equation (37):
`1 - (1 - α) |⟨0| V† |ψ₀⟩|² - α |⟨Φ(β)| V† |ψ₀⟩|²`. -/
noncomputable def surrogateObj {n : ℕ} (α : ℝ)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n)
    (β : EuclideanSpace ℂ (Option (Fin n))) : ℝ :=
  1 - (1 - α) * ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2 -
    α * ‖inner ℂ (compositeFlipState β) (unitaryEquiv (star V) ψ₀)‖ ^ 2

theorem surrogateObj_eq {n : ℕ} (α : ℝ)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n)
    (β : EuclideanSpace ℂ (Option (Fin n))) :
    surrogateObj α V ψ₀ β =
      1 - (1 - α) * ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2 -
        α * ‖inner ℂ (compositeFlipState β) (unitaryEquiv (star V) ψ₀)‖ ^ 2 := by
  rfl

/-- **Appendix B, Equation (37) (`eq:fobj-sur`)**: The surrogate cost function
`C_lhs^surr(θ; α) = inf_{‖β‖ = 1} surrogateObj α V ψ₀ β`. -/
noncomputable def surrogateCost {n : ℕ} (α : ℝ)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) : ℝ :=
  sInf { r : ℝ | ∃ β : EuclideanSpace ℂ (Option (Fin n)), ‖β‖ = 1 ∧ r = surrogateObj α V ψ₀ β }

/-- Normalized optimal vector `β^* ∝ y` attaining the minimum in Equation (37)
(falling back to `e_none` when `y = 0`). -/
noncomputable def optimalSurrogateBeta {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    EuclideanSpace ℂ (Option (Fin n)) :=
  if flipAmplitudeVec V ψ₀ = 0 then
    WithLp.toLp 2 (Pi.single (none : Option (Fin n)) (1 : ℂ))
  else
    ((‖flipAmplitudeVec V ψ₀‖ : ℂ)⁻¹) • flipAmplitudeVec V ψ₀

/-- `optimalSurrogateBeta V ψ₀` is always a unit vector (`‖β^*‖ = 1`). -/
theorem norm_optimalSurrogateBeta {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    ‖optimalSurrogateBeta V ψ₀‖ = 1 := by
  unfold optimalSurrogateBeta
  split_ifs with h0
  · rw [PiLp.norm_eq_of_L2]
    simp [Pi.single_apply]
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]

/-- Cauchy–Schwarz lower bound: for `α ≥ 0` and every unit vector `‖β‖ = 1`,
`C_L^{(1)}(α) ≤ surrogateObj α V ψ₀ β`. -/
theorem surrogateObj_ge_truncatedLocalCost1 {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n)
    {β : EuclideanSpace ℂ (Option (Fin n))} (hβ : ‖β‖ = 1) :
    truncatedLocalCost1 α V ψ₀ ≤ surrogateObj α V ψ₀ β := by
  rw [surrogateObj_eq, inner_compositeFlipState_eq_inner_flipAmplitudeVec, truncatedLocalCost1_eq]
  have hcs : ‖inner ℂ β (flipAmplitudeVec V ψ₀)‖ ≤ ‖flipAmplitudeVec V ψ₀‖ := by
    calc ‖inner ℂ β (flipAmplitudeVec V ψ₀)‖
        ≤ ‖β‖ * ‖flipAmplitudeVec V ψ₀‖ := norm_inner_le_norm _ _
      _ = ‖flipAmplitudeVec V ψ₀‖ := by rw [hβ, one_mul]
  have hsq : ‖inner ℂ β (flipAmplitudeVec V ψ₀)‖ ^ 2 ≤ ‖flipAmplitudeVec V ψ₀‖ ^ 2 := by
    nlinarith [norm_nonneg (inner ℂ β (flipAmplitudeVec V ψ₀)),
      norm_nonneg (flipAmplitudeVec V ψ₀)]
  rw [norm_sq_flipAmplitudeVec] at hsq
  nlinarith

/-- Alignment identity `‖⟨β^*, y⟩‖ = ‖y‖` at `β^* = optimalSurrogateBeta V ψ₀`. -/
theorem norm_inner_optimalSurrogateBeta {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    ‖inner ℂ (optimalSurrogateBeta V ψ₀) (flipAmplitudeVec V ψ₀)‖ =
      ‖flipAmplitudeVec V ψ₀‖ := by
  unfold optimalSurrogateBeta
  split_ifs with h0
  · simp [h0]
  · rw [inner_smul_left, inner_self_eq_norm_sq_to_K, map_inv₀,
      Complex.conj_ofReal, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0), one_mul]

/-- Attainment: at `β^* = optimalSurrogateBeta V ψ₀`, `surrogateObj` equals `C_L^{(1)}(α)`. -/
theorem surrogateObj_optimalSurrogateBeta {n : ℕ} (α : ℝ)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    surrogateObj α V ψ₀ (optimalSurrogateBeta V ψ₀) = truncatedLocalCost1 α V ψ₀ := by
  rw [surrogateObj_eq, inner_compositeFlipState_eq_inner_flipAmplitudeVec,
    norm_inner_optimalSurrogateBeta, norm_sq_flipAmplitudeVec, truncatedLocalCost1_eq]
  ring

/-- **Appendix B, Equation (37) Exact Equivalence Theorem**: For all `α ≥ 0`, the minimized
surrogate cost equals `C_L^{(1)}(α)` identically:
`C_lhs^surr(θ; α) = C_L^{(1)}(α)`. -/
theorem surrogateCost_eq_truncatedLocalCost1 {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    surrogateCost α V ψ₀ = truncatedLocalCost1 α V ψ₀ := by
  apply IsLeast.csInf_eq
  refine ⟨⟨optimalSurrogateBeta V ψ₀, norm_optimalSurrogateBeta V ψ₀,
    (surrogateObj_optimalSurrogateBeta α V ψ₀).symm⟩, ?_⟩
  rintro r ⟨β, hβ, rfl⟩
  exact surrogateObj_ge_truncatedLocalCost1 hα V ψ₀ hβ

/-- Helper: real differentiability of `t ↦ ‖f t‖²` for any `HasDerivAt f f' t₀` into a complex
inner product space. -/
private theorem hasDerivAt_norm_sq_complex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {f : ℝ → E} {f' : E} {t₀ : ℝ} (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun t : ℝ ↦ ‖f t‖ ^ 2)
      ((inner ℂ (f t₀) f' + inner ℂ f' (f t₀)).re) t₀ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ inner ℂ (f t) (f t))
      (inner ℂ (f t₀) f' + inner ℂ f' (f t₀)) t₀ := hf.inner ℂ hf
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ h1
  have hfun : (Complex.reCLM ∘ fun t : ℝ ↦ inner ℂ (f t) (f t)) = (fun t : ℝ ↦ ‖f t‖ ^ 2) := by
    ext t
    simpa [Function.comp_def, RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (f t)
  rw [hfun] at h2
  exact h2

/-- **Appendix B (line 656) — Envelope / Fast-Gradient Equivalence Theorem**:
Let `y : ℝ → ℂ^{n+1}` be a differentiable curve of flip amplitudes `t ↦ flipAmplitudeVec (V(t)) ψ₀`
along any circuit parameter, and freeze `β₀` at the optimal unit vector aligned with `y(t₀)`
(`‖β₀‖ = 1` and `‖⟨β₀, y(t₀)⟩‖ = ‖y(t₀)‖`). Then the fixed-`β₀` surrogate objective (requiring only
two inner products) has the **exact same derivative at `t₀`** as `C_L^{(1)}(α)` (requiring `n + 1`
inner products). -/
theorem hasDerivAt_surrogateObj_iff {n : ℕ} (α : ℝ)
    {y : ℝ → EuclideanSpace ℂ (Option (Fin n))} {y' : EuclideanSpace ℂ (Option (Fin n))}
    {t₀ : ℝ} (hy : HasDerivAt y y' t₀)
    {β₀ : EuclideanSpace ℂ (Option (Fin n))} (hβ₀ : ‖β₀‖ = 1)
    (halign : ‖inner ℂ β₀ (y t₀)‖ = ‖y t₀‖) (d : ℝ) :
    HasDerivAt
      (fun t ↦ 1 - (1 - α) * ‖(y t).ofLp none‖ ^ 2 - α * ‖inner ℂ β₀ (y t)‖ ^ 2) d t₀ ↔
    HasDerivAt
      (fun t ↦ 1 - ‖(y t).ofLp none‖ ^ 2 - α * ∑ j : Fin n, ‖(y t).ofLp (some j)‖ ^ 2) d t₀ := by
  let g : ℝ → ℝ := fun t ↦ ‖y t‖ ^ 2 - ‖inner ℂ β₀ (y t)‖ ^ 2
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := by
    intro t
    have hcs : ‖inner ℂ β₀ (y t)‖ ≤ ‖y t‖ := by
      calc ‖inner ℂ β₀ (y t)‖ ≤ ‖β₀‖ * ‖y t‖ := norm_inner_le_norm _ _
        _ = ‖y t‖ := by rw [hβ₀, one_mul]
    change 0 ≤ ‖y t‖ ^ 2 - ‖inner ℂ β₀ (y t)‖ ^ 2
    nlinarith [norm_nonneg (inner ℂ β₀ (y t)), norm_nonneg (y t)]
  have hg0 : g t₀ = 0 := by
    change ‖y t₀‖ ^ 2 - ‖inner ℂ β₀ (y t₀)‖ ^ 2 = 0
    rw [halign, sub_self]
  have hmin : IsLocalMin g t₀ :=
    Filter.Eventually.of_forall fun t ↦ by rw [hg0]; exact hg_nonneg t
  have hinner : HasDerivAt (fun t ↦ inner ℂ β₀ (y t)) (inner ℂ β₀ y') t₀ := by
    have h := (hasDerivAt_const t₀ β₀).inner ℂ hy
    simpa using h
  have hg_deriv : ∃ dg : ℝ, HasDerivAt g dg t₀ :=
    ⟨_, (hasDerivAt_norm_sq_complex hy).sub (hasDerivAt_norm_sq_complex hinner)⟩
  obtain ⟨dg, hdg⟩ := hg_deriv
  have hdg0 : dg = 0 := hmin.hasDerivAt_eq_zero hdg
  rw [hdg0] at hdg
  have hdiff_eq : ∀ t : ℝ,
      (1 - (1 - α) * ‖(y t).ofLp none‖ ^ 2 - α * ‖inner ℂ β₀ (y t)‖ ^ 2) -
        (1 - ‖(y t).ofLp none‖ ^ 2 - α * ∑ j : Fin n, ‖(y t).ofLp (some j)‖ ^ 2) =
      α * g t := by
    intro t
    have hnorm : ‖y t‖ ^ 2 =
        ‖(y t).ofLp none‖ ^ 2 + ∑ j : Fin n, ‖(y t).ofLp (some j)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
    change _ = α * (‖y t‖ ^ 2 - ‖inner ℂ β₀ (y t)‖ ^ 2)
    rw [hnorm]
    ring
  have hαg : HasDerivAt (fun t ↦ α * g t) 0 t₀ := by
    simpa using hdg.const_mul α
  constructor
  · intro h
    have hsub := h.sub hαg
    have hfun : ((fun t ↦ 1 - (1 - α) * ‖(y t).ofLp none‖ ^ 2 - α * ‖inner ℂ β₀ (y t)‖ ^ 2) -
        (fun t ↦ α * g t)) =
        (fun t ↦ 1 - ‖(y t).ofLp none‖ ^ 2 - α * ∑ j : Fin n, ‖(y t).ofLp (some j)‖ ^ 2) := by
      ext t; simp only [Pi.sub_apply]; linarith [hdiff_eq t]
    rw [hfun, sub_zero] at hsub
    exact hsub
  · intro h
    have hadd := h.add hαg
    have hfun : ((fun t ↦ 1 - ‖(y t).ofLp none‖ ^ 2 - α * ∑ j : Fin n, ‖(y t).ofLp (some j)‖ ^ 2) +
        (fun t ↦ α * g t)) =
        (fun t ↦ 1 - (1 - α) * ‖(y t).ofLp none‖ ^ 2 - α * ‖inner ℂ β₀ (y t)‖ ^ 2) := by
      ext t; simp only [Pi.add_apply]; linarith [hdiff_eq t]
    rw [hfun, add_zero] at hadd
    exact hadd

/-- Corollary of `hasDerivAt_surrogateObj_iff`: equality of `deriv` at `t₀`. -/
theorem deriv_surrogateObj_eq_deriv_truncatedLocalCost1 {n : ℕ} (α : ℝ)
    {y : ℝ → EuclideanSpace ℂ (Option (Fin n))} {y' : EuclideanSpace ℂ (Option (Fin n))}
    {t₀ : ℝ} (hy : HasDerivAt y y' t₀)
    {β₀ : EuclideanSpace ℂ (Option (Fin n))} (hβ₀ : ‖β₀‖ = 1)
    (halign : ‖inner ℂ β₀ (y t₀)‖ = ‖y t₀‖) :
    deriv (fun t ↦ 1 - (1 - α) * ‖(y t).ofLp none‖ ^ 2 - α * ‖inner ℂ β₀ (y t)‖ ^ 2) t₀ =
      deriv (fun t ↦ 1 - ‖(y t).ofLp none‖ ^ 2 -
        α * ∑ j : Fin n, ‖(y t).ofLp (some j)‖ ^ 2) t₀ := by
  have hy0 : HasDerivAt (fun t ↦ (y t).ofLp none) (y'.ofLp none) t₀ := by
    have h := ((EuclideanSpace.proj (𝕜 := ℂ) (none : Option (Fin n))).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt t₀ hy
    simpa [Function.comp_def] using h
  have hinner : HasDerivAt (fun t ↦ inner ℂ β₀ (y t)) (inner ℂ β₀ y') t₀ := by
    simpa using (hasDerivAt_const t₀ β₀).inner ℂ hy
  have h1 : HasDerivAt (fun t ↦ 1 - (1 - α) * ‖(y t).ofLp none‖ ^ 2 - α * ‖inner ℂ β₀ (y t)‖ ^ 2)
      (0 - (1 - α) * ((inner ℂ ((y t₀).ofLp none) (y'.ofLp none) +
          inner ℂ (y'.ofLp none) ((y t₀).ofLp none)).re) -
        α * ((inner ℂ (inner ℂ β₀ (y t₀)) (inner ℂ β₀ y') +
          inner ℂ (inner ℂ β₀ y') (inner ℂ β₀ (y t₀))).re)) t₀ :=
    ((hasDerivAt_const t₀ (1 : ℝ)).sub ((hasDerivAt_norm_sq_complex hy0).const_mul (1 - α))).sub
      ((hasDerivAt_norm_sq_complex hinner).const_mul α)
  have h2 := (hasDerivAt_surrogateObj_iff α hy hβ₀ halign _).mp h1
  rw [h1.deriv, h2.deriv]

/-! ### Appendix B: Max-surrogate `C_lhs^max` (Equation (38)) and hysteresis -/

/-- Maximum squared projection `max_{i ∈ {0,…,n}} |y_i|²` among `|0⟩` and `{X_j |0⟩}`. -/
noncomputable def maxFlipProbSq {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun o : Option (Fin n) ↦
    ‖(flipAmplitudeVec V ψ₀).ofLp o‖ ^ 2)

/-- **Appendix B, Equation (38) (`eq:fobj-sur-max`)**: Max-surrogate objective
`C_lhs^max(θ; α) = 1 - (1 - α) |⟨0| V† |ψ₀⟩|² - α max_i |y_i|²`. -/
noncomputable def maxSurrogateCost {n : ℕ} (α : ℝ)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) : ℝ :=
  1 - (1 - α) * ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2 -
    α * maxFlipProbSq V ψ₀

theorem maxSurrogateCost_eq {n : ℕ} (α : ℝ)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    maxSurrogateCost α V ψ₀ =
      1 - (1 - α) * ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2 -
        α * maxFlipProbSq V ψ₀ := by
  rfl

/-- `C_L^{(1)}(α) ≤ C_lhs^max(α)` for all `α ≥ 0`. -/
theorem truncatedLocalCost1_le_maxSurrogateCost {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    truncatedLocalCost1 α V ψ₀ ≤ maxSurrogateCost α V ψ₀ := by
  rw [truncatedLocalCost1_eq, maxSurrogateCost_eq]
  have hle : maxFlipProbSq V ψ₀ ≤ ‖flipAmplitudeVec V ψ₀‖ ^ 2 := by
    unfold maxFlipProbSq
    rw [Finset.sup'_le_iff]
    intro o _
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum
      (f := fun o : Option (Fin n) ↦ ‖(flipAmplitudeVec V ψ₀).ofLp o‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ o)
  rw [norm_sq_flipAmplitudeVec] at hle
  nlinarith

/-- `C_lhs^max(α) ≤ C_G` for all `α ≥ 0`. -/
theorem maxSurrogateCost_le_stateGlobalCost {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    maxSurrogateCost α V ψ₀ ≤ stateGlobalCost V ψ₀ := by
  rw [maxSurrogateCost_eq, stateGlobalCost_eq_one_sub_inner_sq]
  have hge : ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2 ≤ maxFlipProbSq V ψ₀ := by
    have h := Finset.le_sup' (f := fun o : Option (Fin n) ↦ ‖(flipAmplitudeVec V ψ₀).ofLp o‖ ^ 2)
      (Finset.mem_univ (none : Option (Fin n)))
    rw [flipAmplitudeVec_none] at h
    exact h
  nlinarith

/-- Full sandwich for `α ∈ [0, 1]` and normalized `ψ₀`:
`0 ≤ C_L^{(1)}(α) = C_lhs^surr(α) ≤ C_lhs^max(α) ≤ C_G ≤ 1`. -/
theorem maxSurrogateCost_bounds {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) {ψ₀ : Qubits n} (hψ : ‖ψ₀‖ = 1) :
    0 ≤ truncatedLocalCost1 α V ψ₀ ∧
      truncatedLocalCost1 α V ψ₀ = surrogateCost α V ψ₀ ∧
      surrogateCost α V ψ₀ ≤ maxSurrogateCost α V ψ₀ ∧
      maxSurrogateCost α V ψ₀ ≤ stateGlobalCost V ψ₀ ∧
      stateGlobalCost V ψ₀ ≤ 1 := by
  refine ⟨truncatedLocalCost1_nonneg hα1 V hψ,
    (surrogateCost_eq_truncatedLocalCost1 hα0 V ψ₀).symm, ?_,
    maxSurrogateCost_le_stateGlobalCost hα0 V ψ₀,
    (stateGlobalCost_bounds V hψ).2⟩
  rw [surrogateCost_eq_truncatedLocalCost1 hα0 V ψ₀]
  exact truncatedLocalCost1_le_maxSurrogateCost hα0 V ψ₀

/-- Minimizer preservation for Equation (38): for `0 ≤ α < 1` and normalized `ψ₀`,
`C_lhs^max(α) = 0 ↔ C_G = 0`. -/
theorem maxSurrogateCost_eq_zero_iff {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) {ψ₀ : Qubits n} (hψ : ‖ψ₀‖ = 1) :
    maxSurrogateCost α V ψ₀ = 0 ↔ stateGlobalCost V ψ₀ = 0 := by
  have h1 := truncatedLocalCost1_nonneg hα1.le V hψ
  have h2 := truncatedLocalCost1_le_maxSurrogateCost hα0 V ψ₀
  have h3 := maxSurrogateCost_le_stateGlobalCost hα0 V ψ₀
  constructor
  · intro hm
    have htr : truncatedLocalCost1 α V ψ₀ = 0 := le_antisymm (by linarith) h1
    exact (truncatedLocalCost1_eq_zero_iff hα1 V hψ).mp htr
  · intro hg
    have htr : truncatedLocalCost1 α V ψ₀ = 0 :=
      (truncatedLocalCost1_eq_zero_iff hα1 V hψ).mpr hg
    linarith

/-- Quantitative comparison: `1 - C_lhs^max(α) ≥ (1 / (n + 1)) (1 - C_L^{(1)}(α))` for
`α ∈ [0, 1]`. -/
theorem one_sub_maxSurrogateCost_ge {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    (1 / ((n : ℝ) + 1)) * (1 - truncatedLocalCost1 α V ψ₀) ≤ 1 - maxSurrogateCost α V ψ₀ := by
  rw [truncatedLocalCost1_eq, maxSurrogateCost_eq]
  have havg : ‖flipAmplitudeVec V ψ₀‖ ^ 2 ≤ ((n : ℝ) + 1) * maxFlipProbSq V ψ₀ := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hle : ∑ o : Option (Fin n), ‖(flipAmplitudeVec V ψ₀).ofLp o‖ ^ 2 ≤
        ∑ _o : Option (Fin n), maxFlipProbSq V ψ₀ := by
      refine Finset.sum_le_sum fun o _ ↦ ?_
      exact Finset.le_sup' (f := fun o : Option (Fin n) ↦ ‖(flipAmplitudeVec V ψ₀).ofLp o‖ ^ 2)
        (Finset.mem_univ o)
    simpa [Finset.sum_const, Fintype.card_option, nsmul_eq_mul] using hle
  rw [norm_sq_flipAmplitudeVec] at havg
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdiv : (1 / ((n : ℝ) + 1)) *
      (‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2 +
        ∑ j : Fin n, ‖inner ℂ (ketZero n) (unitaryEquiv (pauliXAt j * star V) ψ₀)‖ ^ 2) ≤
      maxFlipProbSq V ψ₀ := by
    rw [one_div, inv_mul_le_iff₀ hpos]
    exact havg
  have hy0_nn : 0 ≤ ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2 := sq_nonneg _
  have h1le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hpos]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hterm1 : (1 - α) * ((1 / ((n : ℝ) + 1)) *
      ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2) ≤
      (1 - α) * ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2 := by
    have : (1 / ((n : ℝ) + 1)) * ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2 ≤
        1 * ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h1le hy0_nn
    nlinarith
  have hterm2 : α * ((1 / ((n : ℝ) + 1)) *
      (‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2 +
        ∑ j : Fin n, ‖inner ℂ (ketZero n) (unitaryEquiv (pauliXAt j * star V) ψ₀)‖ ^ 2)) ≤
      α * maxFlipProbSq V ψ₀ :=
    mul_le_mul_of_nonneg_left hdiv hα0
  linarith

/-- **Appendix B (line 670)**: Hysteresis leader update rule. The previous leading component `prev`
is replaced by `currBest` if and only if its projection amplitude is strictly more than 10% below
that of `currBest`. -/
noncomputable def hysteresisUpdate {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n)
    (prev currBest : Option (Fin n)) : Option (Fin n) :=
  if ‖(flipAmplitudeVec V ψ₀).ofLp prev‖ <
      (9 / 10 : ℝ) * ‖(flipAmplitudeVec V ψ₀).ofLp currBest‖ then
    currBest
  else
    prev

/-- Hysteresis invariant: the selected leader always retains at least 90% of the maximum
projection amplitude. -/
theorem hysteresisUpdate_ge {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n)
    (prev currBest : Option (Fin n)) :
    (9 / 10 : ℝ) * ‖(flipAmplitudeVec V ψ₀).ofLp currBest‖ ≤
      ‖(flipAmplitudeVec V ψ₀).ofLp (hysteresisUpdate V ψ₀ prev currBest)‖ := by
  unfold hysteresisUpdate
  by_cases h : ‖(flipAmplitudeVec V ψ₀).ofLp prev‖ <
      (9 / 10 : ℝ) * ‖(flipAmplitudeVec V ψ₀).ofLp currBest‖
  · simp only [h, ↓reduceIte]
    linarith [norm_nonneg ((flipAmplitudeVec V ψ₀).ofLp currBest)]
  · simp only [h, ↓reduceIte]
    exact not_lt.mp h

/-! ### Unconditional non-degenerate multi-qubit witnesses of the main theorems -/

/-- Non-degenerate 2-qubit witness (`n = 2, L = 1`) instantiating `paramCircuit`,
`stateLocalCost_eq_bitFlipLocalCost`, `surrogateCost_eq_truncatedLocalCost1`, and
`maxSurrogateCost_bounds` on an actual parameterized CNOT-block circuit and normalized state. -/
theorem witness_twoQubit_paramCircuit :
    ∃ (V : Matrix.unitaryGroup (Fin 2 → Bool) ℂ) (ψ₀ : Qubits 2),
      ‖ψ₀‖ = 1 ∧
      stateLocalCost V ψ₀ = stateBitFlipLocalCost V ψ₀ ∧
      0 ≤ truncatedLocalCost1 (1 / 2) V ψ₀ ∧
      truncatedLocalCost1 (1 / 2) V ψ₀ = surrogateCost (1 / 2) V ψ₀ ∧
      surrogateCost (1 / 2) V ψ₀ ≤ maxSurrogateCost (1 / 2) V ψ₀ ∧
      maxSurrogateCost (1 / 2) V ψ₀ ≤ stateGlobalCost V ψ₀ ∧
      stateGlobalCost V ψ₀ ≤ 1 := by
  let ct : Fin 1 → { p : Fin 2 × Fin 2 // p.1 ≠ p.2 } :=
    fun _ ↦ ⟨(0, 1), by decide⟩
  let θInit : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ Real.pi / 4
  let θBlock : Fin 1 → Fin 4 → ℝ := fun _ _ ↦ Real.pi / 3
  let V : Matrix.unitaryGroup (Fin 2 → Bool) ℂ :=
    (paramCircuit ct θInit θBlock).matrix
  refine ⟨V, ketZero 2, norm_ketZero 2, stateLocalCost_eq_bitFlipLocalCost V (ketZero 2), ?_⟩
  exact maxSurrogateCost_bounds (by norm_num) (by norm_num) V (norm_ketZero 2)

/-- Non-degenerate 3-qubit (`n = 3, k = 1, p = 0`) witness evaluating the exact barren-plateau
gradient variance formula `variance_partialDeriv_truncatedLocalCost`:
`Var[∂₀ C_L^{(1)}(α*)] = 5 / 288`. -/
theorem witness_threeQubit_variance :
    ProbabilityTheory.variance
      (partialDeriv (fun θ : Fin 3 → ℝ ↦
        truncatedLocalCost 1 (optimalAlpha 3 1) (productRxUnitary θ) (ketZero 3)) 0)
      (unifAnglesMeasure 3) = (5 : ℝ) / 288 := by
  rw [variance_partialDeriv_truncatedLocalCost (n := 3) (k := 1) (by omega) 0]
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- Non-degenerate 2-site & 4-qubit (`m = 2`) witness instantiating Figure 7's 3-CNOT circuit
identity at non-zero angles `(π/4, π/6, π/3)` together with the 4-qubit Heisenberg XXX even/odd
splitting `H_XXX = H_1 + H_2`. -/
theorem witness_twoSite_and_xxxChain :
    twoSiteCircuitMatrix (Real.pi / 2 - 2 * (Real.pi / 3))
      (2 * (Real.pi / 4) - Real.pi / 2) (Real.pi / 2 - 2 * (Real.pi / 6)) =
      Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) •
        twoSiteOp (Real.pi / 4) (Real.pi / 6) (Real.pi / 3) ∧
      xxxHam 2 = xxxHamOdd 2 + xxxHamEven 2 :=
  ⟨twoSiteCircuitMatrix_eq_twoSiteOp _ _ _, xxxHam_eq_add 2⟩

end Papers.arxiv_2210_09191
