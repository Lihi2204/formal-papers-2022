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

public import Papers.arxiv_2210_09191.CostFunctions

import Mathlib.Data.Nat.Choose.Sum

/-!
# Truncated Local Cost Functions and Optimal Elimination Weights

Formalizes the truncated local cost family `C_L^{(k)}(α₁, …, α_k)` from Section 3
(Equations (15)–(18), (21)–(26)) and Section 4 (Equation (31) and non-negativity of `C_L^{(1)}(α)`)
of Robertson, Akhriev, Vala, and Zhuk,
*"Escaping barren plateaus in approximate quantum compiling"* (`arXiv:2210.09191`).

## Main definitions

* `truncatedLocalCost`, `truncatedLocalCost1`: `k`-th order truncated local cost
  `C_L^{(k)}(α₁, …, α_k)` (Eq. (21)) and its `k = 1` specialization `C_L^{(1)}(α)` (Eq. (31)).
* `optimalAlpha`: unique solution `α_r^* = C(n - r, k - r) / C(n, k) = C(k, r) / C(n, r)` to the
  `k × k` elimination linear system generalizing Equation (25).

## Main results

* `truncatedLocalCost_full`: setting `k = n - 1`, `α_r = (n - r) / n` recovers `C_lhs^state`.
* `truncatedLocalCost_nonneg`, `truncatedLocalCost1_nonneg`, `truncatedLocalCost1_eq_zero_iff`:
  non-negativity for `α_r ≤ 1` (including `α = 1`, Section 4) and minimizer preservation for
  `α ∈ [0, 1)`.
* `stateGlobalCost_productRx`, `stateLocalCost_productRx`: Equations (17)–(18).
* `linEqns_k2_iff`: uniqueness and explicit solution of Equation (25).
* `truncatedLocalCost_productRx_optimal`, `truncatedLocalCost1_productRx_optimal`: exact
  general-`k` elimination identity (repaired Equations (23), (26), and general `k`), together
  with `eq23_literal_halfAngle_counterexample`.
-/

public section

namespace Papers.arxiv_2210_09191

open Complex Matrix Cslib.Quantum

/-! ### Truncated local cost function `C_L^{(k)}(α)` (Equations (21) and (31)) -/

/-- Equation (21) (`cost_func_alpha`): The `k`-th order truncated local cost function
`C_L^{(k)}(α₁, …, α_k)` with bit-flip weights `α r` for `1 ≤ r ≤ k`. -/
noncomputable def truncatedLocalCost {n : ℕ} (k : ℕ) (α : ℕ → ℝ)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) : ℝ :=
  1 - ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2 -
    ∑ r ∈ Finset.Icc 1 k, α r *
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        ‖inner ℂ (ketZero n) (unitaryEquiv (pauliXSubset S * star V) ψ₀)‖ ^ 2

/-- Equation (31) (`cost_func_alpha2`): First-order truncated local cost `C_L^{(1)}(α)`. -/
noncomputable def truncatedLocalCost1 {n : ℕ} (α : ℝ)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) : ℝ :=
  truncatedLocalCost 1 (fun _ ↦ α) V ψ₀

/-- Semantic formula for `truncatedLocalCost` (Equation (21)). -/
theorem truncatedLocalCost_eq_one_sub_sum {n : ℕ} (k : ℕ) (α : ℕ → ℝ)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    truncatedLocalCost k α V ψ₀ =
      1 - ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2 -
        ∑ r ∈ Finset.Icc 1 k, α r *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            ‖inner ℂ (ketZero n) (unitaryEquiv (pauliXSubset S * star V) ψ₀)‖ ^ 2 := by
  rfl

/-- At `k = 0`, `C_L^{(0)}` is the global state-preparation cost `C_hs^state`. -/
theorem truncatedLocalCost_zero {n : ℕ} (α : ℕ → ℝ)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    truncatedLocalCost 0 α V ψ₀ = stateGlobalCost V ψ₀ := by
  rw [truncatedLocalCost_eq_one_sub_sum, stateGlobalCost_eq_one_sub_inner_sq]
  simp

/-- Explicit single-qubit bit-flip form of Equation (31):
`C_L^{(1)}(α) = 1 - |⟨0| V† |ψ₀⟩|² - α ∑_j |⟨0| X_j V† |ψ₀⟩|²`. -/
theorem truncatedLocalCost1_eq {n : ℕ} (α : ℝ)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    truncatedLocalCost1 α V ψ₀ =
      1 - ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2 -
        α * ∑ j : Fin n, ‖inner ℂ (ketZero n) (unitaryEquiv (pauliXAt j * star V) ψ₀)‖ ^ 2 := by
  unfold truncatedLocalCost1 truncatedLocalCost
  have hIcc : Finset.Icc 1 1 = {1} := by decide
  rw [hIcc, Finset.sum_singleton]
  congr 2
  rw [Finset.powersetCard_one, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.Embedding.coeFn_mk, pauliXAt_eq_pauliXSubset_singleton]

/-- Section 3 (line 366): Setting `k = n - 1` and `α_r = (n - r) / n` recovers `C_lhs^state`. -/
theorem truncatedLocalCost_full {n : ℕ} (hn : 0 < n)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ₀ : Qubits n) :
    truncatedLocalCost (n - 1) (fun r ↦ (n - r : ℝ) / (n : ℝ)) V ψ₀ =
      stateLocalCost V ψ₀ := by
  rw [stateLocalCost_eq_bitFlipLocalCost, stateBitFlipLocalCost_eq_one_sub_sum,
    truncatedLocalCost_eq_one_sub_sum]
  have hrange : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  have hpow0 : ((Finset.univ : Finset (Fin n)).powersetCard 0) = {∅} := by
    ext S; simp
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Nat.cast_zero, sub_zero, div_self hn0, one_mul, hpow0, Finset.sum_singleton,
    pauliXSubset_empty, one_mul]
  ring

/-- Non-negativity of `C_L^{(k)}(α)` whenever `‖ψ₀‖ = 1` and `α_r ≤ 1` for `1 ≤ r ≤ k`. -/
theorem truncatedLocalCost_nonneg {n : ℕ} (k : ℕ) {α : ℕ → ℝ}
    (hα : ∀ r ∈ Finset.Icc 1 k, α r ≤ 1)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) {ψ₀ : Qubits n} (hψ : ‖ψ₀‖ = 1) :
    0 ≤ truncatedLocalCost k α V ψ₀ := by
  set φ : Qubits n := unitaryEquiv (star V) ψ₀
  have hφ : ‖φ‖ = 1 := by simp [φ, hψ]
  unfold truncatedLocalCost
  have hterm : ∀ S : Finset (Fin n),
      ‖inner ℂ (ketZero n) (unitaryEquiv (pauliXSubset S * star V) ψ₀)‖ ^ 2 =
        ‖φ.ofLp (indicatorBits S)‖ ^ 2 := by
    intro S
    rw [unitaryEquiv_mul, inner_ketZero_pauliXSubset]
  have h0 : ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2 =
      ‖φ.ofLp (indicatorBits ∅)‖ ^ 2 := by
    change ‖inner ℂ (ketZero n) φ‖ ^ 2 = _
    rw [inner_ketZero_eq, indicatorBits_empty]
  simp_rw [hterm]
  rw [h0]
  have hsum_le : ∑ r ∈ Finset.Icc 1 k, α r *
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ‖φ.ofLp (indicatorBits S)‖ ^ 2 ≤
      ∑ r ∈ Finset.Icc 1 k,
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ‖φ.ofLp (indicatorBits S)‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro r hr
    calc α r * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            ‖φ.ofLp (indicatorBits S)‖ ^ 2
        ≤ 1 * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            ‖φ.ofLp (indicatorBits S)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hα r hr) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      _ = _ := one_mul _
  have htotal : ‖φ.ofLp (indicatorBits ∅)‖ ^ 2 +
      ∑ r ∈ Finset.Icc 1 k,
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ‖φ.ofLp (indicatorBits S)‖ ^ 2 ≤
      1 := by
    have hnorm : ∑ S : Finset (Fin n), ‖φ.ofLp (indicatorBits S)‖ ^ 2 = 1 := by
      have h1 := Equiv.sum_comp (subsetEquivBits n) (fun x : Fin n → Bool ↦ ‖φ.ofLp x‖ ^ 2)
      simp only [subsetEquivBits_apply] at h1
      rw [h1, ← EuclideanSpace.norm_sq_eq, hφ, one_pow]
    rw [← hnorm]
    have hdisj : ∑ r ∈ insert 0 (Finset.Icc 1 k),
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ‖φ.ofLp (indicatorBits S)‖ ^ 2 =
        ‖φ.ofLp (indicatorBits ∅)‖ ^ 2 +
        ∑ r ∈ Finset.Icc 1 k,
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ‖φ.ofLp (indicatorBits S)‖ ^ 2 := by
      rw [Finset.sum_insert (by simp)]
      have hpow0 : ((Finset.univ : Finset (Fin n)).powersetCard 0) = {∅} := by ext S; simp
      rw [hpow0, Finset.sum_singleton]
    rw [← hdisj]
    have hsub : ∑ r ∈ insert 0 (Finset.Icc 1 k),
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ‖φ.ofLp (indicatorBits S)‖ ^ 2 =
        ∑ S ∈ (insert 0 (Finset.Icc 1 k)).biUnion
            (fun r ↦ (Finset.univ : Finset (Fin n)).powersetCard r),
          ‖φ.ofLp (indicatorBits S)‖ ^ 2 := by
      symm
      apply Finset.sum_biUnion
      intro a _ b _ hab
      change Disjoint ((Finset.univ : Finset (Fin n)).powersetCard a)
        ((Finset.univ : Finset (Fin n)).powersetCard b)
      rw [Finset.disjoint_left]
      intro S hSa hSb
      exact hab ((Finset.mem_powersetCard.mp hSa).2.symm.trans (Finset.mem_powersetCard.mp hSb).2)
    rw [hsub]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
  linarith

/-- Section 4 (line 469): `C_L^{(1)}(α)` is always non-negative for `α ≤ 1` (including `α = 1`). -/
theorem truncatedLocalCost1_nonneg {n : ℕ} {α : ℝ} (hα : α ≤ 1)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) {ψ₀ : Qubits n} (hψ : ‖ψ₀‖ = 1) :
    0 ≤ truncatedLocalCost1 α V ψ₀ :=
  truncatedLocalCost_nonneg 1 (fun _ _ ↦ hα) V hψ

/-- For `α < 1` and unit `ψ₀`, `C_L^{(1)}(α) = 0 ↔ C_hs^state = 0`. -/
theorem truncatedLocalCost1_eq_zero_iff {n : ℕ} {α : ℝ} (hα1 : α < 1)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) {ψ₀ : Qubits n} (hψ : ‖ψ₀‖ = 1) :
    truncatedLocalCost1 α V ψ₀ = 0 ↔ stateGlobalCost V ψ₀ = 0 := by
  have h1 := truncatedLocalCost1_nonneg (α := 1) le_rfl V hψ
  rw [truncatedLocalCost1_eq] at h1 ⊢
  rw [stateGlobalCost_eq_one_sub_inner_sq]
  set p0 : ℝ := ‖inner ℂ (ketZero n) (unitaryEquiv (star V) ψ₀)‖ ^ 2
  set p1 : ℝ := ∑ j : Fin n, ‖inner ℂ (ketZero n) (unitaryEquiv (pauliXAt j * star V) ψ₀)‖ ^ 2
  have hp1 : 0 ≤ p1 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hbound : p0 + p1 ≤ 1 := by linarith
  constructor
  · intro h
    have hdiff : (1 - α) * p1 ≤ 0 := by linarith
    have hp1_zero : p1 = 0 := by nlinarith
    rw [hp1_zero, mul_zero, sub_zero] at h
    exact h
  · intro h
    have hp0 : p0 = 1 := by linarith
    have hp1_zero : p1 = 0 := by linarith
    rw [hp0, hp1_zero]
    ring

/-! ### Product `R_x` ansatz, linear elimination system, and optimal weights (Eqs. (15)–(26)) -/

/-- Equation (17) (`global_cost_val`): For `V(θ) = ⊗_j R_x(θ_j)` and `|ψ₀⟩ = |0⟩`,
`C_hs^state(θ) = 1 - ∏_j cos²(θ_j / 2)`. -/
theorem stateGlobalCost_productRx {n : ℕ} (θ : Fin n → ℝ) :
    stateGlobalCost (productRxUnitary θ) (ketZero n) =
      1 - ∏ j : Fin n, Real.cos (θ j / 2) ^ 2 := by
  rw [stateGlobalCost_eq_one_sub_inner_sq]
  have h := norm_sq_bitFlip_productRx θ ∅
  simp only [pauliXSubset_empty, one_mul, Finset.prod_empty, Finset.compl_empty] at h
  rw [h]

/-- Equation (18) (`local_cost_val`): For `V(θ) = ⊗_j R_x(θ_j)` and `|ψ₀⟩ = |0⟩`,
`C_lhs^state(θ) = 1 - (1/n) ∑_j cos²(θ_j / 2)`. -/
theorem stateLocalCost_productRx {n : ℕ} (θ : Fin n → ℝ) :
    stateLocalCost (productRxUnitary θ) (ketZero n) =
      1 - (1 / (n : ℝ)) * ∑ j : Fin n, Real.cos (θ j / 2) ^ 2 := by
  rw [stateLocalCost_eq_one_sub_avg]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [qubitZeroProb_eq_measureProb]
  have hprob : measureProb (unitaryEquiv (star (productRxUnitary θ)) (ketZero n))
      (Finset.univ.filter fun x : Fin n → Bool ↦ x j = false) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S ↦ j ∉ S),
        (∏ i ∈ S, Real.sin (θ i / 2) ^ 2) * (∏ i ∈ Sᶜ, Real.cos (θ i / 2) ^ 2) := by
    rw [measureProb, Finset.sum_filter, ← Equiv.sum_comp (subsetEquivBits n)]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    simp only [subsetEquivBits_apply, indicatorBits_apply, decide_eq_false_iff_not]
    split_ifs
    · rfl
    · have hamp := norm_sq_bitFlip_productRx θ S
      rw [unitaryEquiv_mul, inner_ketZero_pauliXSubset] at hamp
      exact hamp
  rw [hprob]
  have hset : (Finset.univ : Finset (Finset (Fin n))).filter (fun S ↦ j ∉ S) =
      (Finset.univ.erase j).powerset := by
    ext S
    simp [Finset.mem_powerset, Finset.subset_iff]
  rw [hset]
  have hfactor : ∀ S ∈ (Finset.univ.erase j).powerset,
      (∏ i ∈ S, Real.sin (θ i / 2) ^ 2) * (∏ i ∈ Sᶜ, Real.cos (θ i / 2) ^ 2) =
        Real.cos (θ j / 2) ^ 2 *
          ((∏ i ∈ S, Real.sin (θ i / 2) ^ 2) *
            (∏ i ∈ (Finset.univ.erase j) \ S, Real.cos (θ i / 2) ^ 2)) := by
    intro S hS
    have hjS : j ∉ S := fun hj ↦ by
      have := Finset.mem_powerset.mp hS hj
      simp at this
    have hjc : j ∈ Sᶜ := Finset.mem_compl.mpr hjS
    have herase : Sᶜ.erase j = (Finset.univ.erase j) \ S := by
      ext i; simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ,
        and_true]
    rw [← Finset.mul_prod_erase Sᶜ (fun i ↦ Real.cos (θ i / 2) ^ 2) hjc, herase]
    ring
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
  have hone : ∑ S ∈ (Finset.univ.erase j).powerset,
      (∏ i ∈ S, Real.sin (θ i / 2) ^ 2) *
        (∏ i ∈ (Finset.univ.erase j) \ S, Real.cos (θ i / 2) ^ 2) = 1 := by
    rw [← Finset.prod_add]
    apply Finset.prod_eq_one
    intro i _
    exact Real.sin_sq_add_cos_sq (θ i / 2)
  rw [hone, mul_one]

/-- Optimal bit-flip coefficients `α_r^* = C(n - r, k - r) / C(n, k)` solving the general `k × k`
elimination system generalizing Equation (25). -/
noncomputable def optimalAlpha (n k r : ℕ) : ℝ :=
  (((n - r).choose (k - r) : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ)

/-- Semantic formula for `optimalAlpha`. -/
theorem optimalAlpha_eq_choose_div (n k r : ℕ) :
    optimalAlpha n k r = (((n - r).choose (k - r) : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ) := by
  rfl

/-- Equivalent ratio formula `α_r^* = C(k, r) / C(n, r)` for `r ≤ k ≤ n`. -/
theorem optimalAlpha_eq_ratio {n k r : ℕ} (hrk : r ≤ k) (hkn : k ≤ n) :
    optimalAlpha n k r = ((k.choose r : ℕ) : ℝ) / ((n.choose r : ℕ) : ℝ) := by
  unfold optimalAlpha
  have h1 : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have h2 : (n.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (hrk.trans hkn)).ne'
  rw [div_eq_div_iff h1 h2]
  norm_cast
  have hmul : n.choose k * k.choose r = n.choose r * (n - r).choose (k - r) :=
    Nat.choose_mul (n := n) hrk
  linarith

/-- At `r = 0`, `optimalAlpha n k 0 = 1` for `k ≤ n`. -/
theorem optimalAlpha_zero {n k : ℕ} (hkn : k ≤ n) : optimalAlpha n k 0 = 1 := by
  unfold optimalAlpha
  have hpos : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  simp [div_self hpos]

/-- For `k = 1` and `n ≥ 1`, `optimalAlpha n 1 1 = 1 / n` (Equation (23)). -/
theorem optimalAlpha_one {n : ℕ} (hn : 1 ≤ n) : optimalAlpha n 1 1 = 1 / (n : ℝ) := by
  rw [optimalAlpha_eq_ratio le_rfl hn]
  simp

/-- Equation (25) (`lin_eqns`): For `n ≥ 2`, the linear system
`n α₁ - C(n, 2) α₂ = 1`, `-α₁ + (n - 1) α₂ = 0` has unique solution
`α₁ = 2 / n`, `α₂ = 2 / (n (n - 1))`, matching `optimalAlpha n 2`. -/
theorem linEqns_k2_iff {n : ℕ} (hn : 2 ≤ n) (α₁ α₂ : ℝ) :
    ((n : ℝ) * α₁ - (n.choose 2 : ℝ) * α₂ = 1 ∧ -α₁ + ((n : ℝ) - 1) * α₂ = 0) ↔
      (α₁ = optimalAlpha n 2 1 ∧ α₂ = optimalAlpha n 2 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hchoose2 : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hmul : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hcast : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have h1 : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast hmul
      rw [h1, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith
  have hα1 : optimalAlpha n 2 1 = 2 / (n : ℝ) := by
    rw [optimalAlpha_eq_ratio (by omega) hn]
    simp
  have hα2 : optimalAlpha n 2 2 = 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [optimalAlpha_eq_ratio le_rfl hn, Nat.choose_self, Nat.cast_one, hchoose2]
    field_simp [hn0, hn1]
  rw [hα1, hα2, hchoose2]
  constructor
  · rintro ⟨heq1, heq2⟩
    have h1 : α₁ = ((n : ℝ) - 1) * α₂ := by linarith
    rw [h1] at heq1
    have h2 : (n : ℝ) * ((n : ℝ) - 1) * α₂ = 2 := by linarith
    have hα2' : α₂ = 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
      field_simp [hn0, hn1]
      linarith
    refine ⟨?_, hα2'⟩
    rw [h1, hα2']
    field_simp [hn0, hn1]
  · rintro ⟨rfl, rfl⟩
    constructor <;> (field_simp [hn0, hn1]; ring)

/-- Algebraic expansion of weight-`r` bit-flip sums into elementary symmetric sums of `c_j`. -/
private theorem sum_powersetCard_prod_one_sub_mul_prod {n : ℕ} (c : Fin n → ℝ)
    {r : ℕ} (hr : r ≤ n) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (∏ j ∈ S, (1 - c j)) * (∏ j ∈ Sᶜ, c j) =
      ∑ m ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ (r - m) * (((n - m).choose (r - m) : ℕ) : ℝ) *
          ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard m, ∏ j ∈ Uᶜ, c j := by
  have hexpand : ∀ S : Finset (Fin n),
      (∏ j ∈ S, (1 - c j)) * (∏ j ∈ Sᶜ, c j) =
        ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ j ∈ (S \ T)ᶜ, c j := by
    intro S
    have hprod : ∏ j ∈ S, (1 - c j) = ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ j ∈ T, c j := by
      have h1 : ∏ j ∈ S, (1 - c j) = ∏ j ∈ S, (-c j + 1) :=
        Finset.prod_congr rfl fun j _ ↦ by ring
      rw [h1, Finset.prod_add]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
    rw [hprod, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    rw [mul_assoc, ← Finset.prod_union]
    · congr 1
      apply Finset.prod_congr _ (fun _ _ ↦ rfl)
      ext j
      simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff]
      by_cases h1 : j ∈ S
      · by_cases h2 : j ∈ T <;> simp [h1, h2]
      · have h2 : j ∉ T := fun h ↦ h1 (hTS h)
        simp [h1, h2]
    · rw [Finset.disjoint_left]
      intro j hjT hjSc
      exact (Finset.mem_compl.mp hjSc) (hTS hjT)
  simp_rw [hexpand]
  have hreindex : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ j ∈ (S \ T)ᶜ, c j =
        ∑ U ∈ S.powerset, (-1 : ℝ) ^ (r - U.card) * ∏ j ∈ Uᶜ, c j := by
    intro S hS
    have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
    refine Finset.sum_bij (fun T _ ↦ S \ T) ?_ ?_ ?_ ?_
    · intro T _
      exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 := Finset.mem_powerset.mp hT₁
      have h2 := Finset.mem_powerset.mp hT₂
      calc T₁ = S \ (S \ T₁) := (Finset.sdiff_sdiff_eq_self h1).symm
        _ = S \ (S \ T₂) := by rw [heq]
        _ = T₂ := Finset.sdiff_sdiff_eq_self h2
    · intro U hU
      refine ⟨S \ U, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU)⟩
    · intro T hT
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      have hcard : (S \ T).card = r - T.card := by
        rw [Finset.card_sdiff_of_subset hTS, hScard]
      have hle : T.card ≤ r := hScard ▸ Finset.card_le_card hTS
      have hcardT : T.card = r - (S \ T).card := by omega
      rw [hcardT]
  rw [Finset.sum_congr rfl hreindex]
  have hswap :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        ∑ U ∈ S.powerset, (-1 : ℝ) ^ (r - U.card) * ∏ j ∈ Uᶜ, c j =
      ∑ U : Finset (Fin n),
        ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun S ↦ U ⊆ S),
          (-1 : ℝ) ^ (r - U.card) * ∏ j ∈ Uᶜ, c j := by
    trans ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        ∑ U : Finset (Fin n),
          if U ⊆ S then (-1 : ℝ) ^ (r - U.card) * ∏ j ∈ Uᶜ, c j else 0
    · apply Finset.sum_congr rfl
      intro S _
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ ↦ rfl)
      ext U; simp
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro U _
      rw [Finset.sum_filter]
  rw [hswap]
  have hcount : ∀ U : Finset (Fin n),
      (((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun S ↦ U ⊆ S)).card =
        if U.card ≤ r then (n - U.card).choose (r - U.card) else 0 := by
    intro U
    by_cases hUr : U.card ≤ r
    · simp only [hUr, ↓reduceIte]
      have hcard_c : Uᶜ.card = n - U.card := by rw [Finset.card_compl, Fintype.card_fin]
      rw [← hcard_c, ← Finset.card_powersetCard]
      refine Finset.card_bij (fun S _ ↦ S \ U) ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
        rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_sdiff] at hx
          exact Finset.mem_compl.mpr hx.2
        · rw [Finset.card_sdiff_of_subset hS.2, hS.1]
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [Finset.mem_filter] at hS₁ hS₂
        calc S₁ = (S₁ \ U) ∪ U := (Finset.sdiff_union_of_subset hS₁.2).symm
          _ = (S₂ \ U) ∪ U := by rw [heq]
          _ = S₂ := Finset.sdiff_union_of_subset hS₂.2
      · intro V hV
        rw [Finset.mem_powersetCard] at hV
        refine ⟨V ∪ U, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          have hdisj : Disjoint V U := by
            rw [Finset.disjoint_left]
            intro x hxV hxU
            exact (Finset.mem_compl.mp (hV.1 hxV)) hxU
          refine ⟨?_, Finset.subset_union_right⟩
          rw [Finset.card_union_of_disjoint hdisj, hV.2]
          omega
        · have hdisj : Disjoint V U := by
            rw [Finset.disjoint_left]
            intro x hxV hxU
            exact (Finset.mem_compl.mp (hV.1 hxV)) hxU
          exact Finset.union_sdiff_cancel_right hdisj
    · simp only [hUr, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS hUS
      have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
      exact hUr (hScard ▸ Finset.card_le_card hUS)
  simp_rw [Finset.sum_const, nsmul_eq_mul, hcount]
  have hfiber :
      ∑ U : Finset (Fin n),
        ((if U.card ≤ r then (n - U.card).choose (r - U.card) else 0 : ℕ) : ℝ) *
          ((-1 : ℝ) ^ (r - U.card) * ∏ j ∈ Uᶜ, c j) =
      ∑ m ∈ Finset.range (n + 1),
        ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          ((if U.card ≤ r then (n - U.card).choose (r - U.card) else 0 : ℕ) : ℝ) *
            ((-1 : ℝ) ^ (r - U.card) * ∏ j ∈ Uᶜ, c j) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))]
    · apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr _ (fun _ _ ↦ rfl)
      ext U; simp [Finset.mem_powersetCard]
    · intro U _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using U.card_le_univ))
  rw [hfiber]
  have hsub_range : Finset.range (r + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (Nat.succ_le_succ hr)
  rw [← Finset.sum_subset hsub_range]
  · apply Finset.sum_congr rfl
    intro m hm
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U hU
    have hUc : U.card = m := (Finset.mem_powersetCard.mp hU).2
    simp only [hUc, hmr, ↓reduceIte]
    ring
  · intro m _ hm
    apply Finset.sum_eq_zero
    intro U hU
    have hUc : U.card = m := (Finset.mem_powersetCard.mp hU).2
    have hgt : ¬(m ≤ r) := by
      rw [Finset.mem_range] at hm
      omega
    simp only [hUc, hgt, ↓reduceIte, Nat.cast_zero, zero_mul]

/-- Binomial inversion identity: for `m ≤ k ≤ n`,
`∑_{r=m}^k (-1)^{r-m} C(n-m, r-m) C(n-r, k-r) = 1` if `m = k` and `0` if `m < k`. -/
private theorem alternating_sum_choose_optimal {n k m : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    ∑ r ∈ Finset.Icc m k,
        (-1 : ℝ) ^ (r - m) * (((n - m).choose (r - m) : ℕ) : ℝ) *
          (((n - r).choose (k - r) : ℕ) : ℝ) =
      if m = k then 1 else 0 := by
  have hterm : ∀ r ∈ Finset.Icc m k,
      (-1 : ℝ) ^ (r - m) * (((n - m).choose (r - m) : ℕ) : ℝ) *
        (((n - r).choose (k - r) : ℕ) : ℝ) =
      (((n - m).choose (k - m) : ℕ) : ℝ) *
        ((-1 : ℝ) ^ (r - m) * (((k - m).choose (r - m) : ℕ) : ℝ)) := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hmr, hrk⟩
    have hmul : (n - m).choose (k - m) * (k - m).choose (r - m) =
        (n - m).choose (r - m) * (n - r).choose (k - r) := by
      have h1 := Nat.choose_mul (n := n - m) (k := k - m) (s := r - m) (by omega)
      have h2 : n - m - (r - m) = n - r := by omega
      have h3 : k - m - (r - m) = k - r := by omega
      rw [h2, h3] at h1
      exact h1
    have hmulR : (((n - m).choose (k - m) : ℕ) : ℝ) * (((k - m).choose (r - m) : ℕ) : ℝ) =
        (((n - m).choose (r - m) : ℕ) : ℝ) * (((n - r).choose (k - r) : ℕ) : ℝ) := by
      exact_mod_cast hmul
    linear_combination -((-1 : ℝ) ^ (r - m)) * hmulR
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hshift : ∑ r ∈ Finset.Icc m k,
      (-1 : ℝ) ^ (r - m) * (((k - m).choose (r - m) : ℕ) : ℝ) =
      ∑ j ∈ Finset.range (k - m + 1),
        (-1 : ℝ) ^ j * (((k - m).choose j : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun r _ ↦ r - m) ?_ ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hmr, hrk⟩
      rw [Finset.mem_range]; omega
    · intro r₁ hr₁ r₂ hr₂ heq
      rcases Finset.mem_Icc.mp hr₁ with ⟨h1, _⟩
      rcases Finset.mem_Icc.mp hr₂ with ⟨h2, _⟩
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨j + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hshift]
  have hbinom : ∑ j ∈ Finset.range (k - m + 1),
      (-1 : ℝ) ^ j * (((k - m).choose j : ℕ) : ℝ) = (-1 + 1 : ℝ) ^ (k - m) := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_comm]
  rw [hbinom]
  by_cases h : m = k
  · subst h; simp
  · have hpos : k - m ≠ 0 := by omega
    simp [h, zero_pow hpos]

/-- **General-`k` elimination theorem (repaired Equations (23), (26), and general `k`)**:
For `k ≤ n`, evaluating `C_L^{(k)}` on `V(θ) = ⊗_j R_x(θ_j)` at the optimal weights
`α_r^* = C(n - r, k - r) / C(n, k)` eliminates all higher-order products of `cos²(θ_j / 2)`,
yielding `C_L^{(k)}(α^*) = 1 - (1 / C(n, k)) ∑_{|U|=k} ∏_{j ∉ U} cos²(θ_j / 2)`. -/
theorem truncatedLocalCost_productRx_optimal {n k : ℕ} (hkn : k ≤ n) (θ : Fin n → ℝ) :
    truncatedLocalCost k (optimalAlpha n k) (productRxUnitary θ) (ketZero n) =
      1 - (1 / ((n.choose k : ℕ) : ℝ)) *
        ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∏ j ∈ Uᶜ, Real.cos (θ j / 2) ^ 2 := by
  let c : Fin n → ℝ := fun j ↦ Real.cos (θ j / 2) ^ 2
  have hsin : ∀ j : Fin n, Real.sin (θ j / 2) ^ 2 = 1 - c j := fun j ↦ by
    dsimp only [c]
    linarith [Real.sin_sq_add_cos_sq (θ j / 2)]
  have hcombine : truncatedLocalCost k (optimalAlpha n k) (productRxUnitary θ) (ketZero n) =
      1 - ∑ r ∈ Finset.range (k + 1), optimalAlpha n k r *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          (∏ j ∈ S, (1 - c j)) * (∏ j ∈ Sᶜ, c j) := by
    unfold truncatedLocalCost
    have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    have hpow0 : ((Finset.univ : Finset (Fin n)).powersetCard 0) = {∅} := by ext S; simp
    have hterm0 : ‖inner ℂ (ketZero n) (unitaryEquiv (star (productRxUnitary θ)) (ketZero n))‖ ^ 2 =
        ∏ j : Fin n, c j := by
      have h := norm_sq_bitFlip_productRx θ ∅
      simpa [c] using h
    have htermr : ∀ r ∈ Finset.Icc 1 k,
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ‖inner ℂ (ketZero n)
            (unitaryEquiv (pauliXSubset S * star (productRxUnitary θ)) (ketZero n))‖ ^ 2 =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          (∏ j ∈ S, (1 - c j)) * (∏ j ∈ Sᶜ, c j) := by
      intro r _
      apply Finset.sum_congr rfl
      intro S _
      rw [norm_sq_bitFlip_productRx]
      simp_rw [hsin]
      rfl
    rw [Finset.sum_congr rfl (fun r hr ↦ by rw [htermr r hr])]
    simp only [optimalAlpha_zero hkn, one_mul, hpow0, Finset.sum_singleton, Finset.prod_empty,
      Finset.compl_empty, hterm0]
    ring
  rw [hcombine]
  congr 1
  have hexp : ∀ r ∈ Finset.range (k + 1),
      optimalAlpha n k r *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          (∏ j ∈ S, (1 - c j)) * (∏ j ∈ Sᶜ, c j) =
      ∑ m ∈ Finset.range (r + 1),
        (1 / ((n.choose k : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ (r - m) * (((n - m).choose (r - m) : ℕ) : ℝ) *
            (((n - r).choose (k - r) : ℕ) : ℝ)) *
          ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard m, ∏ j ∈ Uᶜ, c j := by
    intro r hr
    have hrn : r ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans hkn
    rw [sum_powersetCard_prod_one_sub_mul_prod c hrn, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    unfold optimalAlpha
    ring
  rw [Finset.sum_congr rfl hexp]
  have hswap :
      ∑ r ∈ Finset.range (k + 1),
        ∑ m ∈ Finset.range (r + 1),
          (1 / ((n.choose k : ℕ) : ℝ)) *
            ((-1 : ℝ) ^ (r - m) * (((n - m).choose (r - m) : ℕ) : ℝ) *
              (((n - r).choose (k - r) : ℕ) : ℝ)) *
            ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard m, ∏ j ∈ Uᶜ, c j =
      ∑ m ∈ Finset.range (k + 1),
        ((1 / ((n.choose k : ℕ) : ℝ)) *
          (∑ r ∈ Finset.Icc m k,
            (-1 : ℝ) ^ (r - m) * (((n - m).choose (r - m) : ℕ) : ℝ) *
              (((n - r).choose (k - r) : ℕ) : ℝ))) *
          ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard m, ∏ j ∈ Uᶜ, c j := by
    trans ∑ r ∈ Finset.range (k + 1),
        ∑ m ∈ Finset.range (k + 1),
          if m ≤ r then
            (1 / ((n.choose k : ℕ) : ℝ)) *
              ((-1 : ℝ) ^ (r - m) * (((n - m).choose (r - m) : ℕ) : ℝ) *
                (((n - r).choose (k - r) : ℕ) : ℝ)) *
              ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard m, ∏ j ∈ Uᶜ, c j
          else 0
    · apply Finset.sum_congr rfl
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ ↦ rfl)
      ext m; simp only [Finset.mem_range, Finset.mem_filter]; omega
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (k + 1)).filter (fun r ↦ m ≤ r) = Finset.Icc m k := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hfilt, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hswap]
  have hcollapse : ∀ m ∈ Finset.range (k + 1),
      ((1 / ((n.choose k : ℕ) : ℝ)) *
        (∑ r ∈ Finset.Icc m k,
          (-1 : ℝ) ^ (r - m) * (((n - m).choose (r - m) : ℕ) : ℝ) *
            (((n - r).choose (k - r) : ℕ) : ℝ))) *
        ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard m, ∏ j ∈ Uᶜ, c j =
      if m = k then
        (1 / ((n.choose k : ℕ) : ℝ)) *
          ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ j ∈ Uᶜ, c j
      else 0 := by
    intro m hm
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [alternating_sum_choose_optimal hmk hkn]
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl hcollapse, Finset.sum_ite_eq']
  simp only [Finset.mem_range, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte]
  rfl

/-- Repaired Equation (23): For `n ≥ 1`,
`C_L^{(1)}(1/n) = 1 - (1/n) ∑_i ∏_{j ≠ i} cos²(θ_j / 2)`. -/
theorem truncatedLocalCost1_productRx_optimal {n : ℕ} (hn : 1 ≤ n) (θ : Fin n → ℝ) :
    truncatedLocalCost1 (1 / (n : ℝ)) (productRxUnitary θ) (ketZero n) =
      1 - (1 / (n : ℝ)) * ∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, Real.cos (θ j / 2) ^ 2 := by
  have heq : truncatedLocalCost1 (1 / (n : ℝ)) (productRxUnitary θ) (ketZero n) =
      truncatedLocalCost 1 (optimalAlpha n 1) (productRxUnitary θ) (ketZero n) := by
    unfold truncatedLocalCost1 truncatedLocalCost
    congr 1
    have hIcc : Finset.Icc 1 1 = {1} := by decide
    rw [hIcc, Finset.sum_singleton, Finset.sum_singleton, optimalAlpha_one hn]
  rw [heq, truncatedLocalCost_productRx_optimal hn θ]
  simp only [Nat.choose_one_right, Finset.powersetCard_one, Finset.sum_map]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.Embedding.coeFn_mk]
  apply Finset.prod_congr _ (fun _ _ ↦ rfl)
  ext j; simp

/-- Counterexample showing the omitted `/2` half-angle in literal Equations (22)–(23) (`sin² θ_i`
and `cos² θ_j` instead of `sin²(θ_i/2)` and `cos²(θ_j/2)`) disagrees with `C_L^{(1)}(1/n)` on
`V(θ) = ⊗_j R_x(θ_j)` at `n = 2`, `θ = (π, 0)`: actual `C_L^{(1)}(1/2) = 1/2`, whereas the
missing-`/2` expression `1 - (1/2)(cos² 0 + cos² π)` evaluates to `0`. -/
theorem eq23_literal_halfAngle_counterexample :
    ∃ θ : Fin 2 → ℝ,
      truncatedLocalCost1 (1 / 2) (productRxUnitary θ) (ketZero 2) ≠
        1 - (1 / 2 : ℝ) * ∑ i : Fin 2, ∏ j ∈ Finset.univ.erase i, Real.cos (θ j) ^ 2 := by
  refine ⟨![Real.pi, 0], ?_⟩
  rw [show (1 / 2 : ℝ) = 1 / ((2 : ℕ) : ℝ) by norm_num,
    truncatedLocalCost1_productRx_optimal (by decide : 1 ≤ 2)]
  have h0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have h1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]
  simp [Real.cos_pi_div_two]

end Papers.arxiv_2210_09191
