/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Wang, Mikael Johansson, "On Uniform
   Boundedness Properties of SGD and its Momentum Variants", arXiv:2201.10245 (v1),
   https://arxiv.org/abs/2201.10245. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10245.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Scalar Helpers and Neural Network Application Models for `arXiv:2201.10245v1`

Elementary analytical inequalities and neural network dissipativity models for Xiaoyu Wang and
Mikael Johansson, *On Uniform Boundedness Properties of SGD and its Momentum Variants*
(`arXiv:2201.10245v1`).

## Source correspondence

From `main_extension.tex`:

* Section 3.1 (L382–395) and Appendix D.1 (L1654–1856):
  - Shallow 2-layer ReLU neural network with weight decay: `app_two_layer_relu_nn`.
  - Shallow 2-layer sigmoid neural network with weight decay: `app_two_layer_sigmoid_nn`.
  - 3-layer ReLU neural network with weight decay: `app_three_layer_relu_nn`.
  - Deep `S`-layer ReLU neural network with weight decay: `app_s_layer_relu_nn`.
* Section 4.1 (L577–581) and Appendix D.2 (L1876–1879):
  - Deep `S`-layer ReLU neural network with `ℓ₁` regularizer: `app_s_layer_l1_nn`.

## Axioms

All results in this module rely solely on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open Finset
open scoped InnerProductSpace

namespace Papers.arxiv_2201_10245

/-! ### Elementary scalar and Euclidean inequalities -/

/-- Coordinatewise sign function `sign(t) ∈ {-1, 0, 1}` used in subgradients of `|t|`. -/
def realSign (t : ℝ) : ℝ :=
  if 0 < t then 1 else if t < 0 then -1 else 0

theorem realSign_def (t : ℝ) :
    realSign t = if 0 < t then 1 else if t < 0 then -1 else 0 := by rfl

@[simp, grind =]
theorem realSign_mul_self (t : ℝ) : realSign t * t = |t| := by
  rw [realSign_def]
  split_ifs with h1 h2
  · rw [one_mul, abs_of_pos h1]
  · rw [neg_one_mul, abs_of_neg h2]
  · have ht : t = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    simp [ht]

@[simp, grind =]
theorem mul_realSign_self (t : ℝ) : t * realSign t = |t| := by
  rw [mul_comm, realSign_mul_self]

theorem abs_realSign_le_one (t : ℝ) : |realSign t| ≤ 1 := by
  rw [realSign_def]
  split_ifs <;> norm_num

theorem realSign_sq_le_one (t : ℝ) : realSign t ^ 2 ≤ 1 := by
  rw [realSign_def]
  split_ifs <;> norm_num

/-- Coordinatewise sign vector on a finite-dimensional Euclidean space. -/
def signVec {ι : Type*} (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ realSign (x.ofLp i))

theorem signVec_def {ι : Type*} (x : EuclideanSpace ℝ ι) :
    signVec x = WithLp.toLp 2 (fun i ↦ realSign (x.ofLp i)) := by rfl

@[simp, grind =]
theorem signVec_apply {ι : Type*} (x : EuclideanSpace ℝ ι) (i : ι) :
    (signVec x).ofLp i = realSign (x.ofLp i) := by rfl

theorem inner_signVec_self {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ⟪signVec x, x⟫_ℝ = ∑ i : ι, |x.ofLp i| := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

theorem norm_sq_signVec_le {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖signVec x‖ ^ 2 ≤ (Fintype.card ι : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  calc
    ∑ i : ι, ‖(signVec x).ofLp i‖ ^ 2 = ∑ i : ι, realSign (x.ofLp i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [signVec_apply, Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ realSign_sq_le_one (x.ofLp i)
    _ = (Fintype.card ι : ℝ) := by simp

theorem norm_le_sum_abs {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ ∑ i : ι, |x.ofLp i| := by
  have hnonneg : 0 ≤ ∑ i : ι, |x.ofLp i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg x) hnonneg, EuclideanSpace.norm_sq_eq]
  have hsq : ∑ i : ι, ‖x.ofLp i‖ ^ 2 = ∑ i : ι, |x.ofLp i| ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs]
  rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ ↦ abs_nonneg _)

/-- Weighted Young inequality `a * b ≤ (c / 2) * a ^ 2 + (1 / (2 * c)) * b ^ 2` for `c > 0`. -/
theorem mul_le_young_sq {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    a * b ≤ c / 2 * a ^ 2 + 1 / (2 * c) * b ^ 2 := by
  have hsq : 0 ≤ (c * a - b) ^ 2 := sq_nonneg _
  have hdiv : 0 ≤ (c * a - b) ^ 2 / (2 * c) := div_nonneg hsq (by positivity)
  have heq : (c * a - b) ^ 2 / (2 * c) = c / 2 * a ^ 2 + 1 / (2 * c) * b ^ 2 - a * b := by
    field_simp [hc.ne']
    ring
  linarith

/-- Rectified linear unit (ReLU) activation `σ(z) = max(0, z)`. -/
def relu (z : ℝ) : ℝ := max 0 z

theorem relu_def (z : ℝ) : relu z = max 0 z := by rfl

/-- Right-continuous subgradient `∂σ(z) = 1_{z ≥ 0}` of ReLU. -/
def reluSubgrad (z : ℝ) : ℝ := if 0 ≤ z then 1 else 0

theorem reluSubgrad_def (z : ℝ) : reluSubgrad z = if 0 ≤ z then 1 else 0 := by rfl

@[simp, grind =]
theorem reluSubgrad_mul_self (z : ℝ) : reluSubgrad z * z = relu z := by
  rw [reluSubgrad_def, relu_def]
  split_ifs with h
  · rw [one_mul, max_eq_right h]
  · rw [zero_mul, max_eq_left (le_of_not_ge h)]

/-- Logistic sigmoid activation `σ(z) = 1 / (1 + exp(-z))`. -/
def sigmoid (z : ℝ) : ℝ := (1 + Real.exp (-z))⁻¹

theorem sigmoid_def (z : ℝ) : sigmoid z = (1 + Real.exp (-z))⁻¹ := by rfl

/-- Derivative `σ'(z) = σ(z) (1 - σ(z))` of the sigmoid activation. -/
def sigmoidDeriv (z : ℝ) : ℝ := sigmoid z * (1 - sigmoid z)

theorem sigmoidDeriv_def (z : ℝ) : sigmoidDeriv z = sigmoid z * (1 - sigmoid z) := by rfl

theorem sigmoid_pos (z : ℝ) : 0 < sigmoid z := by
  rw [sigmoid_def]
  exact inv_pos.mpr (by positivity)

theorem sigmoid_nonneg (z : ℝ) : 0 ≤ sigmoid z := le_of_lt (sigmoid_pos z)

theorem sigmoid_lt_one (z : ℝ) : sigmoid z < 1 := by
  rw [sigmoid_def]
  have h1 : 1 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
  exact inv_lt_one_of_one_lt₀ h1

theorem sigmoid_le_one (z : ℝ) : sigmoid z ≤ 1 := le_of_lt (sigmoid_lt_one z)

theorem one_sub_sigmoid (z : ℝ) : 1 - sigmoid z = sigmoid (-z) := by
  rw [sigmoid_def, sigmoid_def, neg_neg]
  have h1 : 0 < 1 + Real.exp (-z) := by positivity
  have h2 : 0 < 1 + Real.exp z := by positivity
  have hexp : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  field_simp [h1.ne', h2.ne']
  linarith

theorem hasDerivAt_sigmoid (z : ℝ) : HasDerivAt sigmoid (sigmoidDeriv z) z := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-z) * (-1)) z :=
    (hasDerivAt_neg z).exp
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (0 + Real.exp (-z) * (-1)) z :=
    (hasDerivAt_const z (1 : ℝ)).add hexp
  have hne : 1 + Real.exp (-z) ≠ 0 := by positivity
  have hinv := h1.inv hne
  have heq : -(0 + Real.exp (-z) * (-1)) / (1 + Real.exp (-z)) ^ 2 = sigmoidDeriv z := by
    rw [sigmoidDeriv_def, sigmoid_def]
    field_simp [hne]
    ring
  rw [heq] at hinv
  exact hinv

/-- Elementary bound `2 * u < 1 + exp u` for all real `u`. -/
theorem two_mul_lt_one_add_exp (u : ℝ) : 2 * u < 1 + Real.exp u := by
  by_cases hu : 0 ≤ u
  · have h1 : u / 2 + 1 ≤ Real.exp (u / 2) := Real.add_one_le_exp (u / 2)
    have h2 : (u / 2 + 1) ^ 2 ≤ Real.exp u := by
      have hexp : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
        rw [← Real.exp_add]
        ring_nf
      nlinarith
    nlinarith [sq_nonneg (u / 2 - 1)]
  · linarith [Real.exp_pos u]

/-- Key logistic inequality `u * exp(-u) / (1 + exp(-u)) < 1 / 2` for all `u : ℝ`. -/
theorem mul_exp_neg_div_one_add_lt_half (u : ℝ) :
    u * Real.exp (-u) / (1 + Real.exp (-u)) < 1 / 2 := by
  have hden : 0 < 1 + Real.exp (-u) := by positivity
  have hexp : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1 : 2 * u < 1 + Real.exp u := two_mul_lt_one_add_exp u
  rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  have hmul : 2 * u * Real.exp (-u) < (1 + Real.exp u) * Real.exp (-u) :=
    mul_lt_mul_of_pos_right h1 (Real.exp_pos (-u))
  nlinarith

/-- Logistic bound `u * exp(-u) / (1 + exp(-u)) ≤ 1` (`main_extension.tex:1694, 1851`). -/
private theorem mul_exp_neg_div_one_add_le_one (u : ℝ) :
    u * Real.exp (-u) / (1 + Real.exp (-u)) ≤ 1 := by
  linarith [mul_exp_neg_div_one_add_lt_half u]

/-- Lower bound `-1 / 2 ≤ u * exp u / (1 + exp u)` (`main_extension.tex:1872`). -/
theorem neg_half_le_mul_exp_div_one_add (u : ℝ) :
    -(1 / 2 : ℝ) ≤ u * Real.exp u / (1 + Real.exp u) := by
  have h := mul_exp_neg_div_one_add_lt_half (-u)
  rw [neg_neg] at h
  linarith [show (-u) * Real.exp u / (1 + Real.exp u) =
      -(u * Real.exp u / (1 + Real.exp u)) by ring]

/-- Sigmoid inequality `(1 - σ(z)) * z ≤ 1` (`main_extension.tex:1714`). -/
theorem one_sub_sigmoid_mul_le_one (z : ℝ) : (1 - sigmoid z) * z ≤ 1 := by
  have hden : 0 < 1 + Real.exp (-z) := by positivity
  have heq : (1 - sigmoid z) * z = z * Real.exp (-z) / (1 + Real.exp (-z)) := by
    rw [sigmoid_def]
    field_simp [hden.ne']
    ring
  rw [heq]
  exact mul_exp_neg_div_one_add_le_one z

/-- Average lower bound: if every `f j ≥ c` for `j : Fin n` (`n > 0`), then `(1/n) ∑ f j ≥ c`. -/
theorem avg_ge_of_forall {n : ℕ} (hn : 0 < n) {f : Fin n → ℝ} {c : ℝ}
    (h : ∀ j : Fin n, c ≤ f j) : c ≤ (1 / (n : ℝ)) * ∑ j : Fin n, f j := by
  have hsum : (n : ℝ) * c ≤ ∑ j : Fin n, f j := by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h j
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 1 / n by positivity)
  have hcancel : (1 / (n : ℝ)) * ((n : ℝ) * c) = c := by field_simp [hn_pos.ne']
  linarith

/-! ### Shallow 2-layer neural networks (`main_extension.tex:382–391, 1654–1754`) -/

/-- Parameter space `ℝ^{m d + m}` of a fully connected 2-layer neural network with `m` hidden
units and input dimension `d` (`main_extension.tex:1658`). -/
abbrev TwoLayerParams (m d : ℕ) := EuclideanSpace ℝ (Fin m × Fin d ⊕ Fin m)

/-- First-layer weight vector `X₁[i] ∈ ℝ^d` for hidden unit `i`. -/
def twoLayerW1 {m d : ℕ} (X : TwoLayerParams m d) (i : Fin m) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ X.ofLp (Sum.inl (i, k)))

theorem twoLayerW1_def {m d : ℕ} (X : TwoLayerParams m d) (i : Fin m) :
    twoLayerW1 X i = WithLp.toLp 2 (fun k ↦ X.ofLp (Sum.inl (i, k))) := by rfl

@[simp, grind =]
theorem twoLayerW1_apply {m d : ℕ} (X : TwoLayerParams m d) (i : Fin m) (k : Fin d) :
    (twoLayerW1 X i).ofLp k = X.ofLp (Sum.inl (i, k)) := by rfl

/-- Second-layer scalar weight `X₂[i] ∈ ℝ` for hidden unit `i`. -/
def twoLayerW2 {m d : ℕ} (X : TwoLayerParams m d) (i : Fin m) : ℝ :=
  X.ofLp (Sum.inr i)

theorem twoLayerW2_def {m d : ℕ} (X : TwoLayerParams m d) (i : Fin m) :
    twoLayerW2 X i = X.ofLp (Sum.inr i) := by rfl

/-- Scalar output `∑_{i=1}^m X₂[i] σ₁(⟪X₁[i], a⟫)` of the 2-layer neural network. -/
def twoLayerOutput {m d : ℕ} (σ₁ : ℝ → ℝ) (X : TwoLayerParams m d)
    (a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin m, twoLayerW2 X i * σ₁ ⟪twoLayerW1 X i, a⟫_ℝ

theorem twoLayerOutput_def {m d : ℕ} (σ₁ : ℝ → ℝ) (X : TwoLayerParams m d)
    (a : EuclideanSpace ℝ (Fin d)) :
    twoLayerOutput σ₁ X a = ∑ i : Fin m, twoLayerW2 X i * σ₁ ⟪twoLayerW1 X i, a⟫_ℝ := by rfl

/-- Weight-decay regularized binary cross-entropy objective for a 2-layer neural network
(`main_extension.tex:1661`). -/
def twoLayerLoss {n m d : ℕ} (σ₁ : ℝ → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (lam : ℝ) (X : TwoLayerParams m d) : ℝ :=
  (1 / (n : ℝ)) * ∑ j : Fin n, Real.log (1 + Real.exp (-b j * twoLayerOutput σ₁ X (a j))) +
    (lam / 2) * ‖X‖ ^ 2

theorem twoLayerLoss_def {n m d : ℕ} (σ₁ : ℝ → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (lam : ℝ) (X : TwoLayerParams m d) :
    twoLayerLoss σ₁ a b lam X =
      (1 / (n : ℝ)) * ∑ j : Fin n, Real.log (1 + Real.exp (-b j * twoLayerOutput σ₁ X (a j))) +
        (lam / 2) * ‖X‖ ^ 2 := by rfl

/-- Single-sample gradient (or subgradient) of the 2-layer neural network objective
(`main_extension.tex:1668–1669`). -/
def twoLayerSampleSubgrad {m d : ℕ} (σ₁ dσ₁ : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin d))
    (b lam : ℝ) (X : TwoLayerParams m d) : TwoLayerParams m d :=
  let u := b * twoLayerOutput σ₁ X a
  let coeff := -(b * Real.exp (-u) / (1 + Real.exp (-u)))
  WithLp.toLp 2 fun p ↦
    match p with
    | Sum.inl (i, k) =>
        coeff * (twoLayerW2 X i * dσ₁ ⟪twoLayerW1 X i, a⟫_ℝ * a.ofLp k) +
          lam * X.ofLp (Sum.inl (i, k))
    | Sum.inr i =>
        coeff * σ₁ ⟪twoLayerW1 X i, a⟫_ℝ + lam * X.ofLp (Sum.inr i)

/-- Empirical-risk gradient (or subgradient) `∇F(X) = (1 / n) ∑_j ∇F_j(X)` of the 2-layer
neural network objective (`main_extension.tex:1668–1669`). -/
def twoLayerSubgrad {n m d : ℕ} (σ₁ dσ₁ : ℝ → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (lam : ℝ) (X : TwoLayerParams m d) : TwoLayerParams m d :=
  ((1 / (n : ℝ)) : ℝ) • ∑ j : Fin n, twoLayerSampleSubgrad σ₁ dσ₁ (a j) (b j) lam X

theorem twoLayerSubgrad_def {n m d : ℕ} (σ₁ dσ₁ : ℝ → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (lam : ℝ)
    (X : TwoLayerParams m d) :
    twoLayerSubgrad σ₁ dσ₁ a b lam X =
      ((1 / (n : ℝ)) : ℝ) •
        ∑ j : Fin n, twoLayerSampleSubgrad σ₁ dσ₁ (a j) (b j) lam X := by rfl

/-- Exact inner-product identity for a single sample of the 2-layer neural network
(`main_extension.tex:1675`). -/
theorem inner_twoLayerSampleSubgrad {m d : ℕ} (σ₁ dσ₁ : ℝ → ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (b lam : ℝ) (X : TwoLayerParams m d) :
    ⟪X, twoLayerSampleSubgrad σ₁ dσ₁ a b lam X⟫_ℝ =
      lam * ‖X‖ ^ 2 -
        (b * Real.exp (-(b * twoLayerOutput σ₁ X a)) /
          (1 + Real.exp (-(b * twoLayerOutput σ₁ X a)))) *
          ∑ i : Fin m,
            (twoLayerW2 X i * dσ₁ ⟪twoLayerW1 X i, a⟫_ℝ * ⟪twoLayerW1 X i, a⟫_ℝ +
              twoLayerW2 X i * σ₁ ⟪twoLayerW1 X i, a⟫_ℝ) := by
  set u := b * twoLayerOutput σ₁ X a
  set c := b * Real.exp (-u) / (1 + Real.exp (-u))
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, star_trivial, Fintype.sum_sum_type, Fintype.sum_prod_type,
    twoLayerSampleSubgrad, Real.norm_eq_abs, sq_abs]
  have h1 :
      ∑ i : Fin m, ∑ k : Fin d,
          (-c * (twoLayerW2 X i * dσ₁ ⟪twoLayerW1 X i, a⟫_ℝ * a.ofLp k) +
            lam * X.ofLp (Sum.inl (i, k))) * X.ofLp (Sum.inl (i, k)) =
        -c * ∑ i : Fin m, twoLayerW2 X i * dσ₁ ⟪twoLayerW1 X i, a⟫_ℝ * ⟪twoLayerW1 X i, a⟫_ℝ +
          lam * ∑ i : Fin m, ∑ k : Fin d, X.ofLp (Sum.inl (i, k)) ^ 2 := by
    have hinner : ∀ i : Fin m,
        ∑ k : Fin d, a.ofLp k * X.ofLp (Sum.inl (i, k)) = ⟪twoLayerW1 X i, a⟫_ℝ := by
      intro i
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, twoLayerW1_apply]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hinner i, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 :
      ∑ i : Fin m, (-c * σ₁ ⟪twoLayerW1 X i, a⟫_ℝ + lam * X.ofLp (Sum.inr i)) *
          X.ofLp (Sum.inr i) =
        -c * ∑ i : Fin m, twoLayerW2 X i * σ₁ ⟪twoLayerW1 X i, a⟫_ℝ +
          lam * ∑ i : Fin m, X.ofLp (Sum.inr i) ^ 2 := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [twoLayerW2_def]; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2]
  simp_rw [Finset.sum_add_distrib]
  ring

/-- Shallow 2-layer ReLU neural network with weight decay (`main_extension.tex:382–386, 1678–1699`):
lower bound `λ ‖X‖^2 - 2 ≤ ⟪X, ∇F(X)⟫` and origin-centered dissipativity. -/
theorem app_two_layer_relu_nn {n m d : ℕ} (hn : 0 < n)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (∀ X : TwoLayerParams m d,
      lam * ‖X‖ ^ 2 - 2 ≤ ⟪X, twoLayerSubgrad (m := m) relu reluSubgrad a b lam X⟫_ℝ) ∧
      IsRDissipative (twoLayerSubgrad (m := m) relu reluSubgrad a b lam) 0 lam 2 0 := by
  have hbound : ∀ X : TwoLayerParams m d,
      lam * ‖X‖ ^ 2 - 2 ≤ ⟪X, twoLayerSubgrad (m := m) relu reluSubgrad a b lam X⟫_ℝ := by
    intro X
    rw [twoLayerSubgrad_def, inner_smul_right, inner_sum]
    have hterm : ∀ j : Fin n,
        lam * ‖X‖ ^ 2 - 2 ≤
          ⟪X, twoLayerSampleSubgrad (m := m) relu reluSubgrad (a j) (b j) lam X⟫_ℝ := by
      intro j
      rw [inner_twoLayerSampleSubgrad]
      set u := b j * twoLayerOutput relu X (a j)
      have hsum :
          ∑ i : Fin m,
            (twoLayerW2 X i * reluSubgrad ⟪twoLayerW1 X i, a j⟫_ℝ * ⟪twoLayerW1 X i, a j⟫_ℝ +
              twoLayerW2 X i * relu ⟪twoLayerW1 X i, a j⟫_ℝ) =
            2 * twoLayerOutput relu X (a j) := by
        rw [twoLayerOutput_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_assoc, reluSubgrad_mul_self]
        ring
      rw [hsum]
      have hrew :
          b j * Real.exp (-u) / (1 + Real.exp (-u)) * (2 * twoLayerOutput relu X (a j)) =
            2 * (u * Real.exp (-u) / (1 + Real.exp (-u))) := by
        dsimp only [u]; ring
      rw [hrew]
      linarith [mul_exp_neg_div_one_add_le_one u]
    exact avg_ge_of_forall hn hterm
  refine ⟨hbound, ?_⟩
  exact Optimization.isRDissipative_iff.mpr
    ⟨hlam, by norm_num, le_rfl, fun X _ ↦ by simpa only [sub_zero] using hbound X⟩

/-- Single-term upper bound for the sigmoid derivative contribution in the 2-layer sigmoid
neural network (`main_extension.tex:1718–1746`). -/
private theorem sigmoid_term_le {lam b w z : ℝ} (hlam : 0 < lam) (hb : b = 1 ∨ b = -1) :
    b * w * (sigmoid z * (1 - sigmoid z)) * z ≤ lam / 2 * w ^ 2 + 1 / (2 * lam) := by
  have hbw_sq : (b * w) ^ 2 = w ^ 2 := by rcases hb with rfl | rfl <;> ring
  have hlam_inv : 0 ≤ 1 / (2 * lam) := by positivity
  by_cases hbw : 0 ≤ b * w
  · have h1 : b * w * (sigmoid z * (1 - sigmoid z)) * z ≤ b * w * sigmoid z := by
      have hmul := mul_le_mul_of_nonneg_left (one_sub_sigmoid_mul_le_one z)
        (mul_nonneg hbw (sigmoid_pos z).le)
      linarith
    have hyoung := mul_le_young_sq hlam (b * w) (sigmoid z)
    have hsig_sq : sigmoid z ^ 2 ≤ 1 := by nlinarith [sigmoid_pos z, sigmoid_le_one z]
    nlinarith [mul_le_mul_of_nonneg_left hsig_sq hlam_inv]
  · push Not at hbw
    by_cases hz : 0 ≤ z
    · have h1 : 0 ≤ sigmoid z * (1 - sigmoid z) * z := by
        have : 0 ≤ 1 - sigmoid z := by linarith [sigmoid_le_one z]
        have : 0 ≤ sigmoid z := sigmoid_nonneg z
        positivity
      have hrhs : 0 ≤ lam / 2 * w ^ 2 + 1 / (2 * lam) := by positivity
      nlinarith
    · push Not at hz
      have h1 : b * w * (sigmoid z * (1 - sigmoid z)) * z ≤ -(b * w) * sigmoid (-z) := by
        have hrew : b * w * (sigmoid z * (1 - sigmoid z)) * z =
            (-(b * w) * sigmoid (-z)) * ((1 - sigmoid (-z)) * (-z)) := by
          rw [one_sub_sigmoid, one_sub_sigmoid, neg_neg]; ring
        have hmul := mul_le_mul_of_nonneg_left (one_sub_sigmoid_mul_le_one (-z))
          (mul_nonneg (show 0 ≤ -(b * w) by linarith) (sigmoid_pos (-z)).le)
        linarith
      have hyoung := mul_le_young_sq hlam (-(b * w)) (sigmoid (-z))
      have hmsig_sq : sigmoid (-z) ^ 2 ≤ 1 := by nlinarith [sigmoid_pos (-z), sigmoid_le_one (-z)]
      have hneg_sq : (-(b * w)) ^ 2 = w ^ 2 := by rw [neg_sq, hbw_sq]
      nlinarith [mul_le_mul_of_nonneg_left hmsig_sq hlam_inv]

/-- Shallow 2-layer sigmoid neural network with weight decay
(`main_extension.tex:387–391, 1700–1754`):
lower bound `(λ / 2) ‖X‖^2 - (1 + m / (2 λ)) ≤ ⟪X, ∇F(X)⟫` and origin-centered dissipativity. -/
theorem app_two_layer_sigmoid_nn {n m d : ℕ} (hn : 0 < n)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hb : ∀ j, b j = 1 ∨ b j = -1) {lam : ℝ} (hlam : 0 < lam) :
    (∀ X : TwoLayerParams m d,
      (lam / 2) * ‖X‖ ^ 2 - (1 + (m : ℝ) / (2 * lam)) ≤
        ⟪X, twoLayerSubgrad (m := m) sigmoid sigmoidDeriv a b lam X⟫_ℝ) ∧
      IsRDissipative (twoLayerSubgrad (m := m) sigmoid sigmoidDeriv a b lam) 0 (lam / 2)
        (1 + (m : ℝ) / (2 * lam)) 0 := by
  have hbound : ∀ X : TwoLayerParams m d,
      (lam / 2) * ‖X‖ ^ 2 - (1 + (m : ℝ) / (2 * lam)) ≤
        ⟪X, twoLayerSubgrad (m := m) sigmoid sigmoidDeriv a b lam X⟫_ℝ := by
    intro X
    rw [twoLayerSubgrad_def, inner_smul_right, inner_sum]
    have hX2_le : ∑ i : Fin m, twoLayerW2 X i ^ 2 ≤ ‖X‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have hnonneg : 0 ≤ ∑ p : Fin m × Fin d, ‖X.ofLp (Sum.inl p)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hr : ∑ i : Fin m, ‖X.ofLp (Sum.inr i)‖ ^ 2 = ∑ i : Fin m, twoLayerW2 X i ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, twoLayerW2_def]
      linarith
    have hterm : ∀ j : Fin n,
        (lam / 2) * ‖X‖ ^ 2 - (1 + (m : ℝ) / (2 * lam)) ≤
          ⟪X, twoLayerSampleSubgrad (m := m) sigmoid sigmoidDeriv (a j) (b j) lam X⟫_ℝ := by
      intro j
      rw [inner_twoLayerSampleSubgrad]
      set u := b j * twoLayerOutput sigmoid X (a j)
      set Sterm := ∑ i : Fin m, b j * twoLayerW2 X i *
        (sigmoid ⟪twoLayerW1 X i, a j⟫_ℝ * (1 - sigmoid ⟪twoLayerW1 X i, a j⟫_ℝ)) *
        ⟪twoLayerW1 X i, a j⟫_ℝ
      have hsplit :
          (b j * Real.exp (-u) / (1 + Real.exp (-u))) *
            ∑ i : Fin m,
              (twoLayerW2 X i * sigmoidDeriv ⟪twoLayerW1 X i, a j⟫_ℝ * ⟪twoLayerW1 X i, a j⟫_ℝ +
                twoLayerW2 X i * sigmoid ⟪twoLayerW1 X i, a j⟫_ℝ) =
          (Real.exp (-u) / (1 + Real.exp (-u))) * Sterm +
            u * Real.exp (-u) / (1 + Real.exp (-u)) := by
        rw [Finset.sum_add_distrib, mul_add]
        congr 1
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sigmoidDeriv_def]; ring
        · rw [← twoLayerOutput_def]; dsimp only [u]; ring
      rw [hsplit]
      have hsum_bd : Sterm ≤ lam / 2 * (∑ i : Fin m, twoLayerW2 X i ^ 2) + (m : ℝ) / (2 * lam) := by
        calc
          Sterm ≤ ∑ i : Fin m, (lam / 2 * twoLayerW2 X i ^ 2 + 1 / (2 * lam)) :=
            Finset.sum_le_sum fun i _ ↦ sigmoid_term_le hlam (hb j)
          _ = lam / 2 * (∑ i : Fin m, twoLayerW2 X i ^ 2) + (m : ℝ) / (2 * lam) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; ring
      have hcoeff_le : Real.exp (-u) / (1 + Real.exp (-u)) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < 1 + Real.exp (-u))]; linarith
      have hsecond : (Real.exp (-u) / (1 + Real.exp (-u))) * Sterm ≤
          lam / 2 * ‖X‖ ^ 2 + (m : ℝ) / (2 * lam) := by
        have h1 : Sterm ≤ lam / 2 * ‖X‖ ^ 2 + (m : ℝ) / (2 * lam) := by nlinarith
        have h0 : 0 ≤ Real.exp (-u) / (1 + Real.exp (-u)) := by positivity
        have hrhs : 0 ≤ lam / 2 * ‖X‖ ^ 2 + (m : ℝ) / (2 * lam) := by positivity
        calc
          (Real.exp (-u) / (1 + Real.exp (-u))) * Sterm ≤
              (Real.exp (-u) / (1 + Real.exp (-u))) * (lam / 2 * ‖X‖ ^ 2 + (m : ℝ) / (2 * lam)) :=
            mul_le_mul_of_nonneg_left h1 h0
          _ ≤ 1 * (lam / 2 * ‖X‖ ^ 2 + (m : ℝ) / (2 * lam)) :=
            mul_le_mul_of_nonneg_right hcoeff_le hrhs
          _ = lam / 2 * ‖X‖ ^ 2 + (m : ℝ) / (2 * lam) := one_mul _
      linarith [mul_exp_neg_div_one_add_le_one u]
    exact avg_ge_of_forall hn hterm
  refine ⟨hbound, ?_⟩
  exact Optimization.isRDissipative_iff.mpr
    ⟨by positivity, by positivity, le_rfl, fun X _ ↦ by simpa only [sub_zero] using hbound X⟩

/-! ### Deep `S`-layer ReLU neural networks (`main_extension.tex:392–395, 577–581, 1756–1879`) -/

/-- Parameter space of a fully connected `S`-layer neural network with layer widths `w 0, ..., w S`
(`main_extension.tex:1805`). Layer `s : Fin S` maps `ℝ^{w s}` to `ℝ^{w (s + 1)}`. -/
abbrev DeepNetParams (S : ℕ) (w : ℕ → ℕ) :=
  EuclideanSpace ℝ (Σ s : Fin S, Fin (w (s.1 + 1)) × Fin (w s.1))

/-- Forward-pass activation vector at depth `k` for an `S`-layer ReLU network: inner layers
`k < S` apply ReLU componentwise while the output layer `k = S` is linear. -/
def deepNetAct {S : ℕ} {w : ℕ → ℕ} (X : DeepNetParams S w) (a : Fin (w 0) → ℝ) :
    (k : ℕ) → Fin (w k) → ℝ
  | 0 => a
  | k + 1 =>
    if hk : k < S then
      fun i ↦
        let z := ∑ l : Fin (w k), X.ofLp ⟨⟨k, hk⟩, (i, l)⟩ * deepNetAct X a k l
        if k + 1 < S then relu z else z
    else
      fun _ ↦ 0

/-- Pre-activation vector `z_k = X_k h_k` at layer `k : Fin S`. -/
def deepNetPre {S : ℕ} {w : ℕ → ℕ} (X : DeepNetParams S w) (a : Fin (w 0) → ℝ)
    (k : Fin S) (i : Fin (w (k.1 + 1))) : ℝ :=
  ∑ l : Fin (w k.1), X.ofLp ⟨k, (i, l)⟩ * deepNetAct X a k.1 l

theorem deepNetPre_def {S : ℕ} {w : ℕ → ℕ} (X : DeepNetParams S w) (a : Fin (w 0) → ℝ)
    (k : Fin S) (i : Fin (w (k.1 + 1))) :
    deepNetPre X a k i = ∑ l : Fin (w k.1), X.ofLp ⟨k, (i, l)⟩ * deepNetAct X a k.1 l := by rfl

theorem deepNetAct_succ_of_lt {S : ℕ} {w : ℕ → ℕ} (X : DeepNetParams S w) (a : Fin (w 0) → ℝ)
    {k : Fin S} (hk : k.1 + 1 < S) (i : Fin (w (k.1 + 1))) :
    deepNetAct X a (k.1 + 1) i = relu (deepNetPre X a k i) := by
  simp only [deepNetAct, k.isLt, ↓reduceDIte, hk, ↓reduceIte, deepNetPre]

theorem deepNetAct_succ_of_eq {S : ℕ} {w : ℕ → ℕ} (X : DeepNetParams S w) (a : Fin (w 0) → ℝ)
    {k : Fin S} (hk : k.1 + 1 = S) (i : Fin (w (k.1 + 1))) :
    deepNetAct X a (k.1 + 1) i = deepNetPre X a k i := by
  have hnot : ¬ (k.1 + 1 < S) := by omega
  simp only [deepNetAct, k.isLt, ↓reduceDIte, hnot, ↓reduceIte, deepNetPre]

/-- Scalar network output `∑ i, h_S(i)` (for binary classification `w S = 1`, this is the unique
output logit). -/
def deepNetOut {S : ℕ} {w : ℕ → ℕ} (X : DeepNetParams S w) (a : Fin (w 0) → ℝ) : ℝ :=
  ∑ i : Fin (w S), deepNetAct X a S i

theorem deepNetOut_def {S : ℕ} {w : ℕ → ℕ} (X : DeepNetParams S w) (a : Fin (w 0) → ℝ) :
    deepNetOut X a = ∑ i : Fin (w S), deepNetAct X a S i := by rfl

/-- Backpropagation sensitivity `δ_k = ∂(deepNetOut) / ∂z_k` computed by downward recursion
from layer `S - 1` to layer `0` (`main_extension.tex:1813–1818`). -/
def deepNetDeltaAux {S : ℕ} {w : ℕ → ℕ} (X : DeepNetParams S w) (a : Fin (w 0) → ℝ) :
    (d : ℕ) → (k : Fin S) → (S - 1 - k.1 = d) → Fin (w (k.1 + 1)) → ℝ
  | 0, _, _ => fun _ ↦ 1
  | d + 1, k, hd =>
    have hk : k.1 + 1 < S := by omega
    fun i ↦
      (∑ r : Fin (w (k.1 + 2)),
        deepNetDeltaAux X a d ⟨k.1 + 1, hk⟩ (by dsimp; omega) r *
          X.ofLp ⟨⟨k.1 + 1, hk⟩, (r, i)⟩) *
        reluSubgrad (deepNetPre X a k i)

/-- Backpropagation sensitivity `δ_k` at layer `k : Fin S`. -/
def deepNetDelta {S : ℕ} {w : ℕ → ℕ} (X : DeepNetParams S w) (a : Fin (w 0) → ℝ)
    (k : Fin S) : Fin (w (k.1 + 1)) → ℝ :=
  deepNetDeltaAux X a (S - 1 - k.1) k rfl

private theorem sum_fin_congr {w : ℕ → ℕ} (f : (m : ℕ) → Fin (w m) → ℝ)
    {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    ∑ i : Fin (w m₁), f m₁ i = ∑ i : Fin (w m₂), f m₂ i := by
  subst h; rfl

/-- Key Euler-homogeneity identity for ReLU backpropagation (`main_extension.tex:1827–1844`):
for every layer `k : Fin S`, `∑ i, δ_k(i) * z_k(i) = deepNetOut X a`. -/
private theorem sum_deepNetDeltaAux_mul_pre {S : ℕ} {w : ℕ → ℕ}
    (X : DeepNetParams S w) (a : Fin (w 0) → ℝ) :
    ∀ (d : ℕ) (k : Fin S) (hd : S - 1 - k.1 = d),
      ∑ i : Fin (w (k.1 + 1)), deepNetDeltaAux X a d k hd i * deepNetPre X a k i =
        deepNetOut X a
  | 0, k, hd => by
    have hkS : k.1 + 1 = S := by omega
    simp only [deepNetDeltaAux, one_mul, deepNetOut_def]
    have hact : ∀ i : Fin (w (k.1 + 1)),
        deepNetPre X a k i = deepNetAct X a (k.1 + 1) i :=
      fun i ↦ (deepNetAct_succ_of_eq X a hkS i).symm
    simp_rw [hact]
    exact sum_fin_congr (deepNetAct X a) hkS
  | d + 1, k, hd => by
    have hk : k.1 + 1 < S := by omega
    have hih := sum_deepNetDeltaAux_mul_pre X a d ⟨k.1 + 1, hk⟩ (by dsimp; omega)
    calc
      ∑ i : Fin (w (k.1 + 1)), deepNetDeltaAux X a (d + 1) k hd i * deepNetPre X a k i
        = ∑ i : Fin (w (k.1 + 1)),
            (∑ r : Fin (w (k.1 + 2)),
              deepNetDeltaAux X a d ⟨k.1 + 1, hk⟩ (by dsimp; omega) r *
                X.ofLp ⟨⟨k.1 + 1, hk⟩, (r, i)⟩) *
              deepNetAct X a (k.1 + 1) i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [deepNetDeltaAux]
          rw [mul_assoc, reluSubgrad_mul_self, deepNetAct_succ_of_lt X a hk i]
      _ = ∑ r : Fin (w (k.1 + 2)),
            deepNetDeltaAux X a d ⟨k.1 + 1, hk⟩ (by dsimp; omega) r *
              deepNetPre X a ⟨k.1 + 1, hk⟩ r := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [deepNetPre_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = deepNetOut X a := hih

/-- Layerwise inner-product identity: for each layer `k : Fin S`,
`∑ i, ∑ l, X_k(i, l) * (δ_k(i) * h_k(l)) = deepNetOut X a`. -/
theorem deepNet_layer_euler_identity {S : ℕ} {w : ℕ → ℕ}
    (X : DeepNetParams S w) (a : Fin (w 0) → ℝ) (k : Fin S) :
    ∑ i : Fin (w (k.1 + 1)), ∑ l : Fin (w k.1),
      X.ofLp ⟨k, (i, l)⟩ * (deepNetDelta X a k i * deepNetAct X a k.1 l) =
      deepNetOut X a := by
  calc
    ∑ i : Fin (w (k.1 + 1)), ∑ l : Fin (w k.1),
        X.ofLp ⟨k, (i, l)⟩ * (deepNetDelta X a k i * deepNetAct X a k.1 l)
      = ∑ i : Fin (w (k.1 + 1)), deepNetDelta X a k i * deepNetPre X a k i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [deepNetPre_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = deepNetOut X a := sum_deepNetDeltaAux_mul_pre X a (S - 1 - k.1) k rfl

/-- Single-sample cross-entropy data subgradient (without regularizer) for the `S`-layer
ReLU network (`main_extension.tex:1813–1818`). -/
def deepNetDataSubgrad {S : ℕ} {w : ℕ → ℕ} (a : Fin (w 0) → ℝ) (b : ℝ)
    (X : DeepNetParams S w) : DeepNetParams S w :=
  let u := b * deepNetOut X a
  let coeff := -(b * Real.exp (-u) / (1 + Real.exp (-u)))
  WithLp.toLp 2 fun p ↦ coeff * (deepNetDelta X a p.1 p.2.1 * deepNetAct X a p.1.1 p.2.2)

theorem inner_deepNetDataSubgrad {S : ℕ} {w : ℕ → ℕ} (a : Fin (w 0) → ℝ) (b : ℝ)
    (X : DeepNetParams S w) :
    ⟪X, deepNetDataSubgrad a b X⟫_ℝ =
      -(S : ℝ) *
        ((b * deepNetOut X a) * Real.exp (-(b * deepNetOut X a)) /
          (1 + Real.exp (-(b * deepNetOut X a)))) := by
  set u := b * deepNetOut X a
  set c := b * Real.exp (-u) / (1 + Real.exp (-u))
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fintype.sum_sigma, Fintype.sum_prod_type,
    deepNetDataSubgrad]
  have hsum :
      ∑ k : Fin S, ∑ i : Fin (w (k.1 + 1)), ∑ l : Fin (w k.1),
          (-(b * Real.exp (-u) / (1 + Real.exp (-u))) *
            (deepNetDelta X a k i * deepNetAct X a k.1 l)) * X.ofLp ⟨k, (i, l)⟩ =
        ∑ _k : Fin S, (-c * deepNetOut X a) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← deepNet_layer_euler_identity X a k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by dsimp only [c]; ring
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [c, u]
  ring

/-- Empirical-risk subgradient of the `S`-layer ReLU neural network with `ℓ₂` weight decay
(`main_extension.tex:1805, 1813–1818`). -/
def deepNetL2Subgrad {n S : ℕ} {w : ℕ → ℕ} (a : Fin n → Fin (w 0) → ℝ) (b : Fin n → ℝ)
    (lam : ℝ) (X : DeepNetParams S w) : DeepNetParams S w :=
  ((1 / (n : ℝ)) : ℝ) • (∑ j : Fin n, deepNetDataSubgrad (a j) (b j) X) + lam • X

theorem deepNetL2Subgrad_def {n S : ℕ} {w : ℕ → ℕ} (a : Fin n → Fin (w 0) → ℝ) (b : Fin n → ℝ)
    (lam : ℝ) (X : DeepNetParams S w) :
    deepNetL2Subgrad a b lam X =
      ((1 / (n : ℝ)) : ℝ) •
        (∑ j : Fin n, deepNetDataSubgrad (a j) (b j) X) + lam • X := by rfl

/-- Deep `S`-layer ReLU neural network with weight decay (`main_extension.tex:392–395, 1803–1856`):
`λ ‖X‖^2 - S ≤ ⟪X, ∇F(X)⟫` and origin-centered dissipativity `IsRDissipative ... 0 lam S 0`. -/
theorem app_s_layer_relu_nn {n S : ℕ} {w : ℕ → ℕ} (hn : 0 < n)
    (a : Fin n → Fin (w 0) → ℝ) (b : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (∀ X : DeepNetParams S w,
      lam * ‖X‖ ^ 2 - (S : ℝ) ≤ ⟪X, deepNetL2Subgrad (S := S) a b lam X⟫_ℝ) ∧
      IsRDissipative (deepNetL2Subgrad (S := S) a b lam) 0 lam (S : ℝ) 0 := by
  have hbound : ∀ X : DeepNetParams S w,
      lam * ‖X‖ ^ 2 - (S : ℝ) ≤ ⟪X, deepNetL2Subgrad (S := S) a b lam X⟫_ℝ := by
    intro X
    rw [deepNetL2Subgrad_def, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, inner_sum]
    have hterm : ∀ j : Fin n, -(S : ℝ) ≤ ⟪X, deepNetDataSubgrad (a j) (b j) X⟫_ℝ := by
      intro j
      rw [inner_deepNetDataSubgrad]
      have h1 := mul_exp_neg_div_one_add_le_one (b j * deepNetOut X (a j))
      have hS : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
      nlinarith
    linarith [avg_ge_of_forall hn hterm]
  refine ⟨hbound, ?_⟩
  exact Optimization.isRDissipative_iff.mpr
    ⟨hlam, Nat.cast_nonneg S, le_rfl, fun X _ ↦ by simpa only [sub_zero] using hbound X⟩

/-- 3-layer ReLU neural network with weight decay (`main_extension.tex:1756–1800`):
specialization of `app_s_layer_relu_nn` to `S = 3`. -/
theorem app_three_layer_relu_nn {n : ℕ} {w : ℕ → ℕ} (hn : 0 < n)
    (a : Fin n → Fin (w 0) → ℝ) (b : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (∀ X : DeepNetParams 3 w,
      lam * ‖X‖ ^ 2 - 3 ≤ ⟪X, deepNetL2Subgrad (S := 3) a b lam X⟫_ℝ) ∧
      IsRDissipative (deepNetL2Subgrad (S := 3) a b lam) 0 lam 3 0 := by
  simpa using app_s_layer_relu_nn (S := 3) (w := w) hn a b hlam

/-- Empirical-risk subgradient of the `S`-layer ReLU neural network with `ℓ₁` regularizer
(`main_extension.tex:577–581, 1876–1879`). -/
def deepNetL1Subgrad {n S : ℕ} {w : ℕ → ℕ} (a : Fin n → Fin (w 0) → ℝ) (b : Fin n → ℝ)
    (lam : ℝ) (X : DeepNetParams S w) : DeepNetParams S w :=
  ((1 / (n : ℝ)) : ℝ) • (∑ j : Fin n, deepNetDataSubgrad (a j) (b j) X) + lam • signVec X

theorem deepNetL1Subgrad_def {n S : ℕ} {w : ℕ → ℕ} (a : Fin n → Fin (w 0) → ℝ) (b : Fin n → ℝ)
    (lam : ℝ) (X : DeepNetParams S w) :
    deepNetL1Subgrad a b lam X =
      ((1 / (n : ℝ)) : ℝ) • (∑ j : Fin n, deepNetDataSubgrad (a j) (b j) X) +
        lam • signVec X := by rfl

/-- Deep `S`-layer ReLU neural network with `ℓ₁` regularizer (`main_extension.tex:577–581,
1876–1879`): `λ ‖X‖₂ - S ≤ λ ‖X‖₁ - S ≤ ⟪∂F(X), X⟫` and generalized `R`-dissipativity with
`p = 1, θ₁ = λ, θ₂ = S, R = 0`. -/
theorem app_s_layer_l1_nn {n S : ℕ} {w : ℕ → ℕ} (hn : 0 < n)
    (a : Fin n → Fin (w 0) → ℝ) (b : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (∀ X : DeepNetParams S w,
      lam * ‖X‖ - (S : ℝ) ≤
        lam * (∑ p : (Σ s : Fin S, Fin (w (s.1 + 1)) × Fin (w s.1)), |X.ofLp p|) - (S : ℝ) ∧
      lam * (∑ p : (Σ s : Fin S, Fin (w (s.1 + 1)) × Fin (w s.1)), |X.ofLp p|) - (S : ℝ) ≤
        ⟪deepNetL1Subgrad (S := S) a b lam X, X⟫_ℝ) ∧
      IsGeneralizedRDissipative (deepNetL1Subgrad (S := S) a b lam) 0 1 lam (S : ℝ) 0 := by
  have hbound : ∀ X : DeepNetParams S w,
      lam * ‖X‖ - (S : ℝ) ≤
        lam * (∑ p : (Σ s : Fin S, Fin (w (s.1 + 1)) × Fin (w s.1)), |X.ofLp p|) - (S : ℝ) ∧
      lam * (∑ p : (Σ s : Fin S, Fin (w (s.1 + 1)) × Fin (w s.1)), |X.ofLp p|) - (S : ℝ) ≤
        ⟪deepNetL1Subgrad (S := S) a b lam X, X⟫_ℝ := by
    intro X
    refine ⟨by nlinarith [norm_le_sum_abs X], ?_⟩
    rw [deepNetL1Subgrad_def, inner_add_left, inner_smul_left, inner_smul_left,
      inner_signVec_self, conj_trivial, conj_trivial, sum_inner]
    have hterm : ∀ j : Fin n, -(S : ℝ) ≤ ⟪deepNetDataSubgrad (a j) (b j) X, X⟫_ℝ := by
      intro j
      rw [real_inner_comm, inner_deepNetDataSubgrad]
      have h1 := mul_exp_neg_div_one_add_le_one (b j * deepNetOut X (a j))
      have hS : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
      nlinarith
    linarith [avg_ge_of_forall hn hterm]
  refine ⟨hbound, ?_⟩
  refine Optimization.isGeneralizedRDissipative_iff.mpr
    ⟨by norm_num, by norm_num, hlam, Nat.cast_nonneg S, le_rfl, fun X _ ↦ ?_⟩
  have ⟨h1, h2⟩ := hbound X
  simpa only [sub_zero, Real.rpow_one] using le_trans h1 h2

/-! ### Non-vacuity witness for the neural network models -/

/-- Unconditional non-degenerate witness inhabiting all 2-layer ReLU, 2-layer sigmoid, 3-layer
ReLU, and `S`-layer `ℓ₁` neural network hypotheses on nontrivial data (`n = 2, m = 2, d = 2`). -/
theorem nonvacuous_neural_network_models :
    ∃ (a : Fin 2 → EuclideanSpace ℝ (Fin 2)) (b : Fin 2 → ℝ) (lam : ℝ),
      0 < lam ∧ (∀ j, b j = 1 ∨ b j = -1) ∧
      IsRDissipative (twoLayerSubgrad (m := 2) relu reluSubgrad a b lam) 0 lam 2 0 ∧
      IsRDissipative (twoLayerSubgrad (m := 2) sigmoid sigmoidDeriv a b lam) 0 (lam / 2)
        (1 + (2 : ℝ) / (2 * lam)) 0 ∧
      IsRDissipative
        (deepNetL2Subgrad (S := 3) (w := fun _ ↦ 2) (fun j ↦ (a j).ofLp) b lam) 0 lam 3 0 ∧
      IsGeneralizedRDissipative
        (deepNetL1Subgrad (S := 3) (w := fun _ ↦ 2) (fun j ↦ (a j).ofLp) b lam) 0 1 lam 3 0 := by
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ WithLp.toLp 2 (fun k ↦ if j = k then (1 : ℝ) else 0)
  let b : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else -1
  have hb : ∀ j : Fin 2, b j = 1 ∨ b j = -1 := by
    intro j; fin_cases j <;> simp [b]
  refine ⟨a, b, 1, by norm_num, hb, ?_, ?_, ?_, ?_⟩
  · exact (app_two_layer_relu_nn (n := 2) (m := 2) (d := 2) (by decide) a b
      (by norm_num)).2
  · exact (app_two_layer_sigmoid_nn (n := 2) (m := 2) (d := 2) (by decide) a b hb
      (by norm_num)).2
  · exact (app_three_layer_relu_nn (n := 2) (w := fun _ ↦ 2) (by decide)
      (fun j ↦ (a j).ofLp) b (by norm_num)).2
  · simpa using (app_s_layer_l1_nn (n := 2) (S := 3) (w := fun _ ↦ 2) (by decide)
      (fun j ↦ (a j).ofLp) b (lam := 1) (by norm_num)).2

end Papers.arxiv_2201_10245
