module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoya Ozaki, Stefano Campagnola, and Ryu
   Funase, "Tube Stochastic Optimal Control for Nonlinear Constrained Trajectory Optimization
   Problems", arXiv:2202.12158 (v1), https://arxiv.org/abs/2202.12158 (DOI:
   https://doi.org/10.2514/1.G004363). Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12158.TubeTranscription

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tube Stochastic Optimal Control: Deterministic Objective Transcription

This module formalizes the unscented-transform deterministic transcription of the finite-horizon
stochastic optimal control objective function from Section 3.3 of Ozaki, Campagnola, and Funase
(`arXiv:2202.12158v1`):

* `Papers.arxiv_2202_12158.tsocStageCost`: weighted stage cost over independent state and
  uncertainty sigma-point ensembles.
* `Papers.arxiv_2202_12158.tsocTerminalCost`: weighted terminal cost over state sigma points,
  with exact quadratic terminal trace identity `tsocTerminalCost_quadratic_eq`.
* `Papers.arxiv_2202_12158.tsocObjective`: deterministic finite-horizon objective `J_D(X_0, Π)`.

## Source correspondence

Anchored to `arXiv:2202.12158v1`, `contents/3_tsoc_by_ut.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_12158

/-! ### Deterministic transcription of the objective function -/

section DeterministicObjective

/-- Deterministic stage cost `L_k(X_k, U_k, W_k)` obtained by summing the product UT weights over
independent state and uncertainty sigma points. -/
noncomputable def tsocStageCost {nx nu nw : ℕ} (κx κw : ℝ)
    (l : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → ℝ)
    (X : SigmaState nx) (U : SigmaControl nx nu) (W : SigmaNoise nw) : ℝ :=
  ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
    utWeight nx κx i * utWeight nw κw j * l (X i) (U i) (W j)

/-- Definitional unfolding of `tsocStageCost`. -/
theorem tsocStageCost_def {nx nu nw : ℕ} (κx κw : ℝ)
    (l : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → ℝ)
    (X : SigmaState nx) (U : SigmaControl nx nu) (W : SigmaNoise nw) :
    tsocStageCost κx κw l X U W =
      ∑ i : Fin (2 * nx + 1), ∑ j : Fin (2 * nw + 1),
        utWeight nx κx i * utWeight nw κw j * l (X i) (U i) (W j) :=
  rfl

@[simp, grind =]
lemma tsocStageCost_zero_cost {nx nu nw : ℕ} (κx κw : ℝ)
    (X : SigmaState nx) (U : SigmaControl nx nu) (W : SigmaNoise nw) :
    tsocStageCost κx κw (fun _ _ _ ↦ 0) X U W = 0 := by
  simp [tsocStageCost_def]

/-- Nonnegativity of `tsocStageCost` when both sigma-point weight families are nonnegative and the
stage cost is nonnegative at all sigma-point pairs. -/
theorem tsocStageCost_nonneg {nx nu nw : ℕ} {κx κw : ℝ}
    (hx : 0 < (nx : ℝ) + κx) (hκx : 0 ≤ κx) (hw : 0 < (nw : ℝ) + κw) (hκw : 0 ≤ κw)
    {l : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → ℝ}
    {X : SigmaState nx} {U : SigmaControl nx nu} {W : SigmaNoise nw}
    (hl : ∀ i j, 0 ≤ l (X i) (U i) (W j)) :
    0 ≤ tsocStageCost κx κw l X U W := by
  rw [tsocStageCost_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg
    (mul_nonneg (utWeight_nonneg_of_nonneg hx hκx i) (utWeight_nonneg_of_nonneg hw hκw j))
    (hl i j)

/-- When the stage cost is independent of the disturbance `w`, `tsocStageCost` collapses to the
state-only UT scalar mean whenever `nw + κw ≠ 0`. -/
theorem tsocStageCost_eq_utScalarMean_of_indep {nx nu nw : ℕ} {κx κw : ℝ}
    (hw : (nw : ℝ) + κw ≠ 0) (l₀ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (μ : (Fin nx → ℝ) → (Fin nu → ℝ))
    (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ) (W : SigmaNoise nw) :
    tsocStageCost κx κw (fun x u _ ↦ l₀ x u)
      (utSigmaEnsemble κx xbar P)
      (evalPolicyOnSigma μ (utSigmaEnsemble κx xbar P)) W =
      utScalarMean (fun x ↦ l₀ x (μ x)) κx xbar P := by
  rw [tsocStageCost_def, utScalarMean_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : ∑ j : Fin (2 * nw + 1),
      utWeight nx κx i * utWeight nw κw j *
        l₀ (utSigmaEnsemble κx xbar P i)
          (evalPolicyOnSigma μ (utSigmaEnsemble κx xbar P) i) =
      (∑ j : Fin (2 * nw + 1), utWeight nw κw j) *
        (utWeight nx κx i * l₀ (utSigmaPoint κx xbar P i) (μ (utSigmaPoint κx xbar P i))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [utSigmaEnsemble_apply, evalPolicyOnSigma_apply]
    ring
  rw [hrow, sum_utWeight nw hw, one_mul]

/-- At zero state and disturbance covariances, `tsocStageCost` reduces to evaluating `l` at
`(xbar, μ(xbar), 0)`. -/
theorem tsocStageCost_zero_cov {nx nu nw : ℕ} {κx κw : ℝ}
    (hx : (nx : ℝ) + κx ≠ 0) (hw : (nw : ℝ) + κw ≠ 0)
    (l : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → ℝ)
    (μ : (Fin nx → ℝ) → (Fin nu → ℝ)) (xbar : Fin nx → ℝ) :
    tsocStageCost κx κw l (utSigmaEnsemble κx xbar 0)
      (evalPolicyOnSigma μ (utSigmaEnsemble κx xbar 0))
      (utNoiseEnsemble κw 0) = l xbar (μ xbar) 0 := by
  rw [tsocStageCost_def]
  have hterm : ∀ (i : Fin (2 * nx + 1)) (j : Fin (2 * nw + 1)),
      utWeight nx κx i * utWeight nw κw j *
        l (utSigmaEnsemble κx xbar 0 i)
          (evalPolicyOnSigma μ (utSigmaEnsemble κx xbar 0) i)
          (utNoiseEnsemble κw 0 j) =
        utWeight nx κx i * utWeight nw κw j * l xbar (μ xbar) 0 := by
    intro i j
    simp [utSigmaEnsemble_apply, utNoiseEnsemble_apply, evalPolicyOnSigma_apply]
  simp_rw [hterm, ← Finset.sum_mul, sum_utWeight_prod nx nw hx hw, one_mul]

/-- Deterministic terminal cost `Φ(X_N) = ∑_i c_x^{(i)} φ(X_N^{(i)})`. -/
noncomputable def tsocTerminalCost {nx : ℕ} (κx : ℝ) (φ : (Fin nx → ℝ) → ℝ)
    (X : SigmaState nx) : ℝ :=
  ∑ i : Fin (2 * nx + 1), utWeight nx κx i * φ (X i)

/-- Definitional unfolding of `tsocTerminalCost`. -/
theorem tsocTerminalCost_def {nx : ℕ} (κx : ℝ) (φ : (Fin nx → ℝ) → ℝ) (X : SigmaState nx) :
    tsocTerminalCost κx φ X = ∑ i : Fin (2 * nx + 1), utWeight nx κx i * φ (X i) :=
  rfl

@[simp, grind =]
lemma tsocTerminalCost_zero_cost {nx : ℕ} (κx : ℝ) (X : SigmaState nx) :
    tsocTerminalCost κx (fun _ ↦ 0) X = 0 := by
  simp [tsocTerminalCost_def]

/-- On `utSigmaEnsemble κx xbar P`, `tsocTerminalCost` coincides with `utScalarMean φ κx xbar P`. -/
theorem tsocTerminalCost_eq_utScalarMean {nx : ℕ} (κx : ℝ) (φ : (Fin nx → ℝ) → ℝ)
    (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ) :
    tsocTerminalCost κx φ (utSigmaEnsemble κx xbar P) = utScalarMean φ κx xbar P :=
  rfl

/-- Nonnegativity of `tsocTerminalCost` for nonnegative UT weights and nonnegative `φ`. -/
theorem tsocTerminalCost_nonneg {nx : ℕ} {κx : ℝ} (hx : 0 < (nx : ℝ) + κx) (hκx : 0 ≤ κx)
    {φ : (Fin nx → ℝ) → ℝ} {X : SigmaState nx} (hφ : ∀ i, 0 ≤ φ (X i)) :
    0 ≤ tsocTerminalCost κx φ X :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (utWeight_nonneg_of_nonneg hx hκx i) (hφ i)

/-- At zero state covariance, `tsocTerminalCost` evaluates `φ xbar` whenever `nx + κx ≠ 0`. -/
theorem tsocTerminalCost_zero_cov {nx : ℕ} {κx : ℝ} (hx : (nx : ℝ) + κx ≠ 0)
    (φ : (Fin nx → ℝ) → ℝ) (xbar : Fin nx → ℝ) :
    tsocTerminalCost κx φ (utSigmaEnsemble κx xbar 0) = φ xbar := by
  rw [tsocTerminalCost_def]
  have hterm : ∀ i : Fin (2 * nx + 1),
      utWeight nx κx i * φ (utSigmaEnsemble κx xbar 0 i) = utWeight nx κx i * φ xbar := by
    intro i
    simp [utSigmaEnsemble_apply]
  simp_rw [hterm, ← Finset.sum_mul, sum_utWeight nx hx, one_mul]

/-- Exact quadratic terminal cost identity: for `φ(x) = cf * ((x - xTarget) ⬝ᵥ (x - xTarget))`,
positive-semidefinite `P`, and `nx + κx > 0`, `tsocTerminalCost` equals
`cf * ((xbar - xTarget) ⬝ᵥ (xbar - xTarget)) + cf * P.trace`. -/
theorem tsocTerminalCost_quadratic_eq {nx : ℕ} {κx : ℝ} (hx : 0 < (nx : ℝ) + κx)
    (cf : ℝ) (xTarget xbar : Fin nx → ℝ) {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.PosSemidef) :
    tsocTerminalCost κx (fun x ↦ cf * ((x - xTarget) ⬝ᵥ (x - xTarget)))
      (utSigmaEnsemble κx xbar P) =
      cf * ((xbar - xTarget) ⬝ᵥ (xbar - xTarget)) + cf * P.trace := by
  have hmul :
      tsocTerminalCost κx (fun x ↦ cf * ((x - xTarget) ⬝ᵥ (x - xTarget)))
          (utSigmaEnsemble κx xbar P) =
        cf * utScalarMean (fun x ↦ ∑ r : Fin nx, (x r - xTarget r) ^ 2) κx xbar P := by
    rw [tsocTerminalCost_def, utScalarMean_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdot : (utSigmaPoint κx xbar P i - xTarget) ⬝ᵥ (utSigmaPoint κx xbar P i - xTarget) =
        ∑ r : Fin nx, (utSigmaPoint κx xbar P i r - xTarget r) ^ 2 := by
      simp [dotProduct, sq]
    simp only [utSigmaEnsemble_apply, hdot]
    ring
  have hmean := utScalarMean_sq_norm_sub hx xbar hP xTarget
  have hdot0 : (xbar - xTarget) ⬝ᵥ (xbar - xTarget) = ∑ r : Fin nx, (xbar r - xTarget r) ^ 2 := by
    simp [dotProduct, sq]
  rw [hmul, hmean, hdot0]
  ring

/-- Deterministic TSOC finite-horizon objective function `J_D(X_0, Π)` combining the summed
deterministic stage costs over `k < N` and the deterministic terminal cost at stage `N`. -/
noncomputable def tsocObjective (N : ℕ) {nx nu nw : ℕ} (κx κw : ℝ)
    (l : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → ℝ)
    (φ : (Fin nx → ℝ) → ℝ)
    (X : ℕ → SigmaState nx) (U : ℕ → SigmaControl nx nu) (W : ℕ → SigmaNoise nw) : ℝ :=
  (∑ k ∈ Finset.range N, tsocStageCost κx κw (l k) (X k) (U k) (W k)) +
    tsocTerminalCost κx φ (X N)

/-- Definitional unfolding of `tsocObjective`. -/
theorem tsocObjective_def (N : ℕ) {nx nu nw : ℕ} (κx κw : ℝ)
    (l : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → ℝ)
    (φ : (Fin nx → ℝ) → ℝ)
    (X : ℕ → SigmaState nx) (U : ℕ → SigmaControl nx nu) (W : ℕ → SigmaNoise nw) :
    tsocObjective N κx κw l φ X U W =
      (∑ k ∈ Finset.range N, tsocStageCost κx κw (l k) (X k) (U k) (W k)) +
        tsocTerminalCost κx φ (X N) :=
  rfl

@[simp, grind =]
lemma tsocObjective_zero {nx nu nw : ℕ} (κx κw : ℝ)
    (l : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → ℝ)
    (φ : (Fin nx → ℝ) → ℝ)
    (X : ℕ → SigmaState nx) (U : ℕ → SigmaControl nx nu) (W : ℕ → SigmaNoise nw) :
    tsocObjective 0 κx κw l φ X U W = tsocTerminalCost κx φ (X 0) := by
  simp [tsocObjective_def]

/-- Nonnegativity of `tsocObjective` when weights and all stage/terminal costs are nonnegative. -/
theorem tsocObjective_nonneg (N : ℕ) {nx nu nw : ℕ} {κx κw : ℝ}
    (hx : 0 < (nx : ℝ) + κx) (hκx : 0 ≤ κx) (hw : 0 < (nw : ℝ) + κw) (hκw : 0 ≤ κw)
    {l : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → ℝ}
    {φ : (Fin nx → ℝ) → ℝ}
    {X : ℕ → SigmaState nx} {U : ℕ → SigmaControl nx nu} {W : ℕ → SigmaNoise nw}
    (hl : ∀ k < N, ∀ i j, 0 ≤ l k (X k i) (U k i) (W k j))
    (hφ : ∀ i, 0 ≤ φ (X N i)) :
    0 ≤ tsocObjective N κx κw l φ X U W := by
  rw [tsocObjective_def]
  refine add_nonneg (Finset.sum_nonneg fun k hk ↦ ?_) (tsocTerminalCost_nonneg hx hκx hφ)
  exact tsocStageCost_nonneg hx hκx hw hκw (hl k (Finset.mem_range.mp hk))

/-- Horizon congruence of `tsocObjective`: agreeing on `X k, U k, W k` for `k < N` and on `X N`
yields equal deterministic objective values. -/
theorem tsocObjective_congr {N : ℕ} {nx nu nw : ℕ} (κx κw : ℝ)
    (l : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nw → ℝ) → ℝ)
    (φ : (Fin nx → ℝ) → ℝ)
    {X₁ X₂ : ℕ → SigmaState nx} {U₁ U₂ : ℕ → SigmaControl nx nu} {W₁ W₂ : ℕ → SigmaNoise nw}
    (hX : ∀ k ≤ N, X₁ k = X₂ k) (hU : ∀ k < N, U₁ k = U₂ k) (hW : ∀ k < N, W₁ k = W₂ k) :
    tsocObjective N κx κw l φ X₁ U₁ W₁ = tsocObjective N κx κw l φ X₂ U₂ W₂ := by
  rw [tsocObjective_def, tsocObjective_def, hX N le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  rw [hX k hkN.le, hU k hkN, hW k hkN]

end DeterministicObjective

end Papers.arxiv_2202_12158
