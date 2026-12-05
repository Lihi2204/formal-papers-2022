/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asil Koc, Tho Le-Ngoc, "Nature-Inspired
   Intelligent {\alpha}-Fair Hybrid Precoding in Multiuser Massive Multiple-Input
   Multiple-Output Systems", arXiv:2207.08588 (v1), https://arxiv.org/abs/2207.08588. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08588.SystemModel
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Fréchet Calculus, Sphere KKT Stationarity, and Double-Sum Cancellation

Calculus and Karush–Kuhn–Tucker stationarity engine supporting Proposition 1
(`\eqref{eq_BB_vector}`) and Appendix A of Asil Koc and Tho Le-Ngoc,
*Nature-Inspired Intelligent $\alpha$-Fair Hybrid Precoding in Multiuser Massive Multiple-Input
Multiple-Output Systems* (`arXiv:2207.08588v1`).

## Main declarations

- `Papers.arxiv_2207_08588.bbRealInner`, `Papers.arxiv_2207_08588.bbNormSq`,
  `Papers.arxiv_2207_08588.bbRealInnerCLM`: real inner product and squared Frobenius norm on the
  baseband precoder space `Fin K → EuclideanSpace ℂ (Fin N_RF)`.
- `Papers.arxiv_2207_08588.sinrDenom`, `Papers.arxiv_2207_08588.alphaFairRealObj`,
  `Papers.arxiv_2207_08588.kktSignalWeight`, `Papers.arxiv_2207_08588.kktInterfWeight`,
  `Papers.arxiv_2207_08588.alphaFairGradVec`: real-valued $\alpha$-fairness objective, KKT
  weights, and exact real Fréchet gradient vector.
- `Papers.arxiv_2207_08588.hasFDerivAt_alphaFairRealObj`: exact Fréchet derivative of
  `alphaFairRealObj` for every `α : ℝ` under `(α = 0 ∨ ∀ u, 0 < sinr h F B σSq u)`.
- `Papers.arxiv_2207_08588.ball_localMax_stationarity`: sphere/ball KKT stationarity theorem
  for local maximizers on `{B | bbNormSq B ≤ P_T}`.
- `Papers.arxiv_2207_08588.kktDualMatrix`,
  `Papers.arxiv_2207_08588.double_sum_cancellation`,
  `Papers.arxiv_2207_08588.alphaFair_ball_localMax_kkt`,
  `Papers.arxiv_2207_08588.alphaFair_hp_ball_localMax_kkt`: dual matrix
  `I + ∑ u, (β_u / σ^2) A_u`, double-sum cancellation `lam * bbNormSq BStar = ∑ k, w_k * σSq`,
  and normalized rank-1 KKT equation.
- `Papers.arxiv_2207_08588.appendixA_eq_Lagrangian_1_counterexample`: concrete `N_RF = 2, K = 2`
  witness refuting the cross-term simplification in Appendix A `\eqref{eq_Lagrangian_1}`.

## Source correspondence

- `\label{eq_BB_vector}` & `\label{app_NOBF_A}`: `hasFDerivAt_alphaFairRealObj`,
  `ball_localMax_stationarity`, `kkt_rankOne_eq_of_gradVec_eq_smul`, `double_sum_cancellation`,
  `alphaFair_ball_localMax_kkt`, `alphaFair_hp_ball_localMax_kkt`.
- `\label{eq_Lagrangian_1}`: `appendixA_eq_Lagrangian_1_counterexample`.

## Formalization Notes

In Appendix A (`\eqref{eq_Lagrangian_1}`), the gradient of
`\sum_{u=1}^K \log_2(1 + \mathrm{SINR}_u)^{1 - \alpha}` with respect to `b_k` incorrectly pulls
`A_k b_k` out of the interference sum `\sum_{u \ne k}` with a `+` sign (and defines `\chi_k` as
the reciprocal of the chain-rule factor `(1 - \alpha) / (\ln 2 (\|h_k^T F B\|^2 + \sigma_n^2))`).
Each `u \ne k` term actually contributes `-2 w_u A_u b_k` (proportional to `A_u b_k`, not
`A_k b_k`), as demonstrated in `appendixA_eq_Lagrangian_1_counterexample`. The true KKT equation
retains `- \sum_{u=1}^K w_u A_u b_k` and recovers Proposition 1 (`\eqref{eq_BB_vector}`) directly
by double-sum cancellation.
-/

public section

namespace Papers.arxiv_2207_08588

open Complex Matrix Optimization Topology
open scoped InnerProductSpace

/-! ### Real inner product and squared Frobenius norm on baseband precoders -/

section RealInner

/-- Real inner product `∑ k, Re ⟪X k, Y k⟫_ℂ` on `Fin K → EuclideanSpace ℂ (Fin N_RF)`. -/
noncomputable def bbRealInner {N_RF K : ℕ}
    (X Y : Fin K → EuclideanSpace ℂ (Fin N_RF)) : ℝ :=
  ∑ k : Fin K, Complex.re ⟪X k, Y k⟫_ℂ

/-- Definitional unfolding of `bbRealInner`. -/
theorem bbRealInner_def {N_RF K : ℕ} (X Y : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbRealInner X Y = ∑ k : Fin K, Complex.re ⟪X k, Y k⟫_ℂ := by
  rw [bbRealInner]

/-- Squared Frobenius norm `∑ k, ‖X k‖^2` on `Fin K → EuclideanSpace ℂ (Fin N_RF)`. -/
noncomputable def bbNormSq {N_RF K : ℕ}
    (X : Fin K → EuclideanSpace ℂ (Fin N_RF)) : ℝ :=
  ∑ k : Fin K, ‖X k‖ ^ 2

/-- Definitional unfolding of `bbNormSq`. -/
theorem bbNormSq_def {N_RF K : ℕ} (X : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbNormSq X = ∑ k : Fin K, ‖X k‖ ^ 2 := by
  rw [bbNormSq]

theorem bbNormSq_nonneg {N_RF K : ℕ} (X : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    0 ≤ bbNormSq X := by
  rw [bbNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem bbRealInner_symm {N_RF K : ℕ} (X Y : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbRealInner X Y = bbRealInner Y X := by
  rw [bbRealInner_def, bbRealInner_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← inner_conj_symm, Complex.conj_re]

theorem bbRealInner_self {N_RF K : ℕ} (X : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbRealInner X X = bbNormSq X := by
  rw [bbRealInner_def, bbNormSq_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

theorem bbRealInner_add_left {N_RF K : ℕ}
    (X Y Z : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbRealInner (X + Y) Z = bbRealInner X Z + bbRealInner Y Z := by
  simp only [bbRealInner_def, Pi.add_apply, inner_add_left, Complex.add_re,
    Finset.sum_add_distrib]

theorem bbRealInner_add_right {N_RF K : ℕ}
    (X Y Z : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbRealInner X (Y + Z) = bbRealInner X Y + bbRealInner X Z := by
  rw [bbRealInner_symm, bbRealInner_add_left, bbRealInner_symm Y X, bbRealInner_symm Z X]

theorem bbRealInner_neg_left {N_RF K : ℕ}
    (X Y : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbRealInner (-X) Y = -bbRealInner X Y := by
  simp only [bbRealInner_def, Pi.neg_apply, inner_neg_left, Complex.neg_re,
    Finset.sum_neg_distrib]

theorem bbRealInner_neg_right {N_RF K : ℕ}
    (X Y : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbRealInner X (-Y) = -bbRealInner X Y := by
  rw [bbRealInner_symm, bbRealInner_neg_left, bbRealInner_symm]

theorem bbRealInner_sub_left {N_RF K : ℕ}
    (X Y Z : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbRealInner (X - Y) Z = bbRealInner X Z - bbRealInner Y Z := by
  rw [sub_eq_add_neg, bbRealInner_add_left, bbRealInner_neg_left, sub_eq_add_neg]

theorem bbRealInner_sub_right {N_RF K : ℕ}
    (X Y Z : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbRealInner X (Y - Z) = bbRealInner X Y - bbRealInner X Z := by
  rw [sub_eq_add_neg, bbRealInner_add_right, bbRealInner_neg_right, sub_eq_add_neg]

theorem bbRealInner_smul_left {N_RF K : ℕ} (c : ℝ)
    (X Y : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbRealInner (c • X) Y = c * bbRealInner X Y := by
  simp only [bbRealInner_def, Pi.smul_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]

theorem bbRealInner_smul_right {N_RF K : ℕ} (c : ℝ)
    (X Y : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbRealInner X (c • Y) = c * bbRealInner X Y := by
  rw [bbRealInner_symm, bbRealInner_smul_left, bbRealInner_symm]

@[simp]
theorem bbRealInner_zero_left {N_RF K : ℕ} (Y : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbRealInner 0 Y = 0 := by
  simp [bbRealInner_def]

@[simp]
theorem bbRealInner_zero_right {N_RF K : ℕ} (X : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbRealInner X 0 = 0 := by
  simp [bbRealInner_def]

theorem bbRealInner_single_left {N_RF K : ℕ} (j : Fin K) (w : EuclideanSpace ℂ (Fin N_RF))
    (V : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbRealInner (Pi.single j w) V = Complex.re ⟪w, V j⟫_ℂ := by
  classical
  rw [bbRealInner_def]
  have hterm : ∀ k : Fin K,
      Complex.re ⟪(Pi.single j w : Fin K → EuclideanSpace ℂ (Fin N_RF)) k, V k⟫_ℂ =
        if k = j then Complex.re ⟪w, V j⟫_ℂ else 0 := fun k ↦ by
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  simp_rw [hterm, Finset.sum_ite_eq']
  simp

theorem bbNormSq_eq_zero_iff {N_RF K : ℕ} {X : Fin K → EuclideanSpace ℂ (Fin N_RF)} :
    bbNormSq X = 0 ↔ X = 0 := by
  rw [bbNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h k _ ↦ by simp [h]⟩
  have hk := h k (Finset.mem_univ k)
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hk)

theorem bbNormSq_pos_iff {N_RF K : ℕ} {X : Fin K → EuclideanSpace ℂ (Fin N_RF)} :
    0 < bbNormSq X ↔ X ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, bbNormSq_eq_zero_iff, ← ne_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨bbNormSq_nonneg X, h⟩⟩

theorem bbNormSq_add {N_RF K : ℕ} (X Y : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbNormSq (X + Y) = bbNormSq X + 2 * bbRealInner X Y + bbNormSq Y := by
  rw [← bbRealInner_self, bbRealInner_add_left, bbRealInner_add_right, bbRealInner_add_right,
    bbRealInner_symm Y X, bbRealInner_self, bbRealInner_self]
  ring

theorem bbNormSq_smul {N_RF K : ℕ} (c : ℝ) (X : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbNormSq (c • X) = c ^ 2 * bbNormSq X := by
  rw [← bbRealInner_self, bbRealInner_smul_left, bbRealInner_smul_right, bbRealInner_self]
  ring

theorem bbNormSq_single {N_RF K : ℕ} (j : Fin K) (w : EuclideanSpace ℂ (Fin N_RF)) :
    bbNormSq (Pi.single j w) = ‖w‖ ^ 2 := by
  rw [← bbRealInner_self, bbRealInner_single_left, Pi.single_eq_same, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem continuous_bbNormSq {N_RF K : ℕ} :
    Continuous (bbNormSq : (Fin K → EuclideanSpace ℂ (Fin N_RF)) → ℝ) := by
  have hcont : ∀ s : Finset (Fin K),
      Continuous (fun X : Fin K → EuclideanSpace ℂ (Fin N_RF) ↦ ∑ k ∈ s, ‖X k‖ ^ 2) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((continuous_norm.comp (continuous_apply a)).pow 2).add ih
  have hfun : (bbNormSq : (Fin K → EuclideanSpace ℂ (Fin N_RF)) → ℝ) =
      fun X ↦ ∑ k ∈ Finset.univ, ‖X k‖ ^ 2 := funext bbNormSq_def
  rw [hfun]
  exact hcont Finset.univ

theorem eq_of_forall_bbRealInner_eq {N_RF K : ℕ}
    {X Y : Fin K → EuclideanSpace ℂ (Fin N_RF)}
    (h : ∀ V, bbRealInner X V = bbRealInner Y V) :
    X = Y := by
  have h0 : bbNormSq (X - Y) = 0 := by
    rw [← bbRealInner_self, bbRealInner_sub_left, h (X - Y), sub_self]
  exact sub_eq_zero.1 (bbNormSq_eq_zero_iff.1 h0)

/-- Continuous `ℝ`-linear functional `V ↦ bbRealInner X V`. -/
noncomputable def bbRealInnerCLM {N_RF K : ℕ}
    (X : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    (Fin K → EuclideanSpace ℂ (Fin N_RF)) →L[ℝ] ℝ :=
  ∑ k : Fin K, Complex.reCLM.comp
    (((innerSL ℂ (X k)).restrictScalars ℝ).comp (ContinuousLinearMap.proj k))

@[simp]
theorem bbRealInnerCLM_apply {N_RF K : ℕ}
    (X V : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbRealInnerCLM X V = bbRealInner X V := by
  rw [bbRealInnerCLM, bbRealInner_def, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rfl

theorem bbRealInnerCLM_add {N_RF K : ℕ} (X Y : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbRealInnerCLM (X + Y) = bbRealInnerCLM X + bbRealInnerCLM Y := by
  ext V
  simp [bbRealInner_add_left]

theorem bbRealInnerCLM_sub {N_RF K : ℕ} (X Y : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbRealInnerCLM (X - Y) = bbRealInnerCLM X - bbRealInnerCLM Y := by
  ext V
  simp [bbRealInner_sub_left]

theorem bbRealInnerCLM_smul {N_RF K : ℕ} (c : ℝ)
    (X : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbRealInnerCLM (c • X) = c • bbRealInnerCLM X := by
  ext V
  simp [bbRealInner_smul_left]

theorem bbRealInnerCLM_sum {N_RF K : ℕ} {ι : Type*} (s : Finset ι)
    (X : ι → Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    bbRealInnerCLM (∑ i ∈ s, X i) = ∑ i ∈ s, bbRealInnerCLM (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext V; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, bbRealInnerCLM_add, ih]

end RealInner

/-! ### Fréchet derivatives of `sinr`, `ueRate`, and `alphaFairRealObj` -/

section ObjectiveCalculus

/-- Interference-plus-noise denominator `D_u(B) = ∑_{i ≠ u} ‖⟪h̃_u, B_i⟫‖^2 + σ^2` of `sinr`. -/
noncomputable def sinrDenom {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq : ℝ) (u : Fin K) : ℝ :=
  (∑ i ∈ Finset.univ.erase u, ‖⟪effectiveChannelVec F (h u), B i⟫_ℂ‖ ^ 2) + σSq

/-- Definitional unfolding of `sinrDenom`. -/
theorem sinrDenom_def {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq : ℝ) (u : Fin K) :
    sinrDenom h F B σSq u =
      (∑ i ∈ Finset.univ.erase u, ‖⟪effectiveChannelVec F (h u), B i⟫_ℂ‖ ^ 2) + σSq := by
  rw [sinrDenom]

theorem sinrDenom_pos {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    {σSq : ℝ} (hσ : 0 < σSq) (u : Fin K) :
    0 < sinrDenom h F B σSq u := by
  rw [sinrDenom_def]
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hσ

theorem sinr_eq_div_sinrDenom {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq : ℝ) (u : Fin K) :
    sinr h F B σSq u =
      ‖⟪effectiveChannelVec F (h u), B u⟫_ℂ‖ ^ 2 / sinrDenom h F B σSq u := by
  rw [sinr_eq_norm_inner_sq, sinrDenom_def]

theorem one_add_sinr_mul_sinrDenom {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    {σSq : ℝ} (hσ : 0 < σSq) (u : Fin K) :
    (1 + sinr h F B σSq u) * sinrDenom h F B σSq u =
      (∑ i : Fin K, ‖⟪effectiveChannelVec F (h u), B i⟫_ℂ‖ ^ 2) + σSq := by
  have hD : sinrDenom h F B σSq u ≠ 0 := (sinrDenom_pos h F B hσ u).ne'
  rw [sinr_eq_div_sinrDenom, add_mul, one_mul, div_mul_cancel₀ _ hD, sinrDenom_def]
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ‖⟪effectiveChannelVec F (h u), B i⟫_ℂ‖ ^ 2)
    (Finset.mem_univ u)]
  ring

theorem ueRate_pos_of_sinr_pos {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    {σSq : ℝ} {u : Fin K} (hS : 0 < sinr h F B σSq u) :
    0 < ueRate h F B σSq u := by
  rw [ueRate_def, Real.logb]
  exact div_pos (Real.log_pos (by linarith)) (Real.log_pos one_lt_two)

/-- Real-valued $\alpha$-fairness objective `∑ u, alphaUtilityReal α (ueRate h F B σSq u)`. -/
noncomputable def alphaFairRealObj {M N_RF K : ℕ} (α : ℝ) (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (σSq : ℝ)
    (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) : ℝ :=
  ∑ u : Fin K, alphaUtilityReal α (ueRate h F B σSq u)

/-- Definitional unfolding of `alphaFairRealObj`. -/
theorem alphaFairRealObj_def {M N_RF K : ℕ} (α : ℝ) (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (σSq : ℝ)
    (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    alphaFairRealObj α h F σSq B =
      ∑ u : Fin K, alphaUtilityReal α (ueRate h F B σSq u) := by
  rw [alphaFairRealObj]

theorem hpAlphaFairObj_eq_coe_alphaFairRealObj {M N_RF K : ℕ} (α : ℝ)
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hpos : α = 0 ∨ ∀ u, 0 < sinr h F B σSq u) :
    hpAlphaFairObj α h F B σSq = ((alphaFairRealObj α h F σSq B : ℝ) : EReal) := by
  rw [hpAlphaFairObj_def, alphaFairRealObj_def]
  rcases hpos with rfl | hS
  · exact alphaFairnessObj_eq_coe_sum_of_nonneg_of_lt_one zero_lt_one
      fun u ↦ ueRate_nonneg h F B hσ u
  · exact alphaFairnessObj_eq_coe_sum_of_pos α fun u ↦ ueRate_pos_of_sinr_pos h F B (hS u)

/-- Diagonal KKT signal weight `s_k = R_k^{-α} / (ln 2 · (1 + SINR_k) · D_k)`. -/
noncomputable def kktSignalWeight {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq α : ℝ) (k : Fin K) : ℝ :=
  (ueRate h F B σSq k) ^ (-α) /
    (Real.log 2 * (1 + sinr h F B σSq k) * sinrDenom h F B σSq k)

/-- Definitional unfolding of `kktSignalWeight`. -/
theorem kktSignalWeight_def {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq α : ℝ) (k : Fin K) :
    kktSignalWeight h F B σSq α k =
      (ueRate h F B σSq k) ^ (-α) /
        (Real.log 2 * (1 + sinr h F B σSq k) * sinrDenom h F B σSq k) := by
  rw [kktSignalWeight]

/-- Off-diagonal KKT interference weight
`w_u = R_u^{-α} / (ln 2 · (1 + SINR_u)) · (SINR_u / D_u)`. -/
noncomputable def kktInterfWeight {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq α : ℝ) (u : Fin K) : ℝ :=
  (ueRate h F B σSq u) ^ (-α) / (Real.log 2 * (1 + sinr h F B σSq u)) *
    (sinr h F B σSq u / sinrDenom h F B σSq u)

/-- Definitional unfolding of `kktInterfWeight`. -/
theorem kktInterfWeight_def {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq α : ℝ) (u : Fin K) :
    kktInterfWeight h F B σSq α u =
      (ueRate h F B σSq u) ^ (-α) / (Real.log 2 * (1 + sinr h F B σSq u)) *
        (sinr h F B σSq u / sinrDenom h F B σSq u) := by
  rw [kktInterfWeight]

private lemma rpow_neg_alpha_pos {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq α : ℝ) (hpos : α = 0 ∨ ∀ u, 0 < sinr h F B σSq u) (u : Fin K) :
    0 < (ueRate h F B σSq u) ^ (-α) := by
  rcases hpos with rfl | hS
  · simp
  · exact Real.rpow_pos_of_pos (ueRate_pos_of_sinr_pos h F B (hS u)) (-α)

theorem kktSignalWeight_pos {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    {σSq : ℝ} (α : ℝ) (hσ : 0 < σSq)
    (hpos : α = 0 ∨ ∀ u, 0 < sinr h F B σSq u) (k : Fin K) :
    0 < kktSignalWeight h F B σSq α k := by
  rw [kktSignalWeight_def]
  have hrpow := rpow_neg_alpha_pos h F B σSq α hpos k
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1S : 0 < 1 + sinr h F B σSq k := by linarith [sinr_nonneg h F B hσ.le k]
  have hD : 0 < sinrDenom h F B σSq k := sinrDenom_pos h F B hσ k
  positivity

theorem kktInterfWeight_nonneg {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    {σSq : ℝ} (α : ℝ) (hσ : 0 ≤ σSq) (u : Fin K) :
    0 ≤ kktInterfWeight h F B σSq α u := by
  rw [kktInterfWeight_def]
  have hrpow : 0 ≤ (ueRate h F B σSq u) ^ (-α) :=
    Real.rpow_nonneg (ueRate_nonneg h F B hσ u) _
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hS : 0 ≤ sinr h F B σSq u := sinr_nonneg h F B hσ u
  have hD : 0 ≤ sinrDenom h F B σSq u := by
    rw [sinrDenom_def]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hσ
  positivity

theorem kktInterfWeight_pos_iff {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    {σSq : ℝ} (α : ℝ) (hσ : 0 < σSq)
    (hpos : α = 0 ∨ ∀ u, 0 < sinr h F B σSq u) (u : Fin K) :
    0 < kktInterfWeight h F B σSq α u ↔ 0 < sinr h F B σSq u := by
  rw [kktInterfWeight_def]
  have hrpow := rpow_neg_alpha_pos h F B σSq α hpos u
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1S : 0 < 1 + sinr h F B σSq u := by linarith [sinr_nonneg h F B hσ.le u]
  have hD : 0 < sinrDenom h F B σSq u := sinrDenom_pos h F B hσ u
  have hc : 0 < (ueRate h F B σSq u) ^ (-α) / (Real.log 2 * (1 + sinr h F B σSq u)) := by
    positivity
  rw [mul_pos_iff_of_pos_left hc, div_pos_iff_of_pos_right hD]

theorem kktInterfWeight_mul_sinrDenom_eq {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    {σSq : ℝ} (α : ℝ) (hσ : 0 < σSq) (u : Fin K) :
    kktInterfWeight h F B σSq α u * sinrDenom h F B σSq u =
      kktSignalWeight h F B σSq α u * ‖⟪effectiveChannelVec F (h u), B u⟫_ℂ‖ ^ 2 := by
  have hD : sinrDenom h F B σSq u ≠ 0 := (sinrDenom_pos h F B hσ u).ne'
  rw [kktInterfWeight_def, kktSignalWeight_def, sinr_eq_div_sinrDenom]
  field_simp [hD]

/-- Exact KKT gradient vector `(gradVec)_k = (s_k + w_k) A_k b_k - ∑_u w_u A_u b_k` for
`alphaFairRealObj` (half of the Fréchet gradient). -/
noncomputable def alphaFairGradVec {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq α : ℝ) : Fin K → EuclideanSpace ℂ (Fin N_RF) :=
  fun k ↦ WithLp.toLp 2
    (((kktSignalWeight h F B σSq α k + kktInterfWeight h F B σSq α k : ℝ) : ℂ) •
        (gramChannelMatrix F (h k) *ᵥ WithLp.ofLp (B k)) -
      ∑ u : Fin K, ((kktInterfWeight h F B σSq α u : ℝ) : ℂ) •
        (gramChannelMatrix F (h u) *ᵥ WithLp.ofLp (B k)))

/-- Definitional unfolding of `alphaFairGradVec`. -/
theorem alphaFairGradVec_def {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq α : ℝ) :
    alphaFairGradVec h F B σSq α =
      fun k ↦ WithLp.toLp 2
        (((kktSignalWeight h F B σSq α k + kktInterfWeight h F B σSq α k : ℝ) : ℂ) •
            (gramChannelMatrix F (h k) *ᵥ WithLp.ofLp (B k)) -
          ∑ u : Fin K, ((kktInterfWeight h F B σSq α u : ℝ) : ℂ) •
            (gramChannelMatrix F (h u) *ᵥ WithLp.ofLp (B k))) := by
  funext k
  rw [alphaFairGradVec]

theorem alphaFairGradVec_eq_erase {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq α : ℝ) (k : Fin K) :
    alphaFairGradVec h F B σSq α k =
      WithLp.toLp 2
        (((kktSignalWeight h F B σSq α k : ℝ) : ℂ) •
            (gramChannelMatrix F (h k) *ᵥ WithLp.ofLp (B k)) -
          ∑ u ∈ Finset.univ.erase k, ((kktInterfWeight h F B σSq α u : ℝ) : ℂ) •
            (gramChannelMatrix F (h u) *ᵥ WithLp.ofLp (B k))) := by
  rw [alphaFairGradVec_def]
  dsimp only
  congr 1
  rw [← Finset.add_sum_erase Finset.univ
    (fun u ↦ ((kktInterfWeight h F B σSq α u : ℝ) : ℂ) •
      (gramChannelMatrix F (h u) *ᵥ WithLp.ofLp (B k)))
    (Finset.mem_univ k), Complex.ofReal_add, add_smul]
  abel

private lemma hasFDerivAt_complex_norm_sq (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2)
      ((2 : ℝ) • Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (star z))) z := by
  have hfun : (fun w : ℂ ↦ ‖w‖ ^ 2) =
      fun w ↦ Complex.reCLM w * Complex.reCLM w + Complex.imCLM w * Complex.imCLM w := by
    ext w
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rfl
  rw [hfun]
  have h1 : HasFDerivAt (fun w : ℂ ↦ Complex.reCLM w * Complex.reCLM w)
      (Complex.reCLM z • Complex.reCLM + Complex.reCLM z • Complex.reCLM) z :=
    (Complex.reCLM.hasFDerivAt (x := z)).fun_mul (Complex.reCLM.hasFDerivAt (x := z))
  have h2 : HasFDerivAt (fun w : ℂ ↦ Complex.imCLM w * Complex.imCLM w)
      (Complex.imCLM z • Complex.imCLM + Complex.imCLM z • Complex.imCLM) z :=
    (Complex.imCLM.hasFDerivAt (x := z)).fun_mul (Complex.imCLM.hasFDerivAt (x := z))
  refine (h1.fun_add h2).congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.mul_apply',
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem hasFDerivAt_norm_inner_sq_proj {N_RF K : ℕ}
    (u : EuclideanSpace ℂ (Fin N_RF)) (j : Fin K)
    (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    HasFDerivAt (fun B' : Fin K → EuclideanSpace ℂ (Fin N_RF) ↦ ‖⟪u, B' j⟫_ℂ‖ ^ 2)
      ((2 : ℝ) • bbRealInnerCLM (Pi.single j (⟪u, B j⟫_ℂ • u))) B := by
  let Llin : (Fin K → EuclideanSpace ℂ (Fin N_RF)) →L[ℝ] ℂ :=
    ((innerSL ℂ u).restrictScalars ℝ).comp (ContinuousLinearMap.proj j)
  have hcomp : HasFDerivAt (fun B' ↦ ‖Llin B'‖ ^ 2)
      (((2 : ℝ) • Complex.reCLM.comp
        (ContinuousLinearMap.mul ℝ ℂ (star (Llin B)))).comp Llin) B :=
    (hasFDerivAt_complex_norm_sq (Llin B)).comp B Llin.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext V
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.coe_comp, Function.comp_apply,
    Complex.reCLM_apply, ContinuousLinearMap.mul_apply', Llin,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.proj_apply, innerSL_apply_apply,
    bbRealInnerCLM_apply, bbRealInner_single_left, inner_smul_left, starRingEnd_apply]

theorem hasFDerivAt_sinrDenom {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq : ℝ) (u : Fin K) :
    HasFDerivAt (fun B' ↦ sinrDenom h F B' σSq u)
      ((2 : ℝ) • bbRealInnerCLM (∑ j ∈ Finset.univ.erase u,
        Pi.single j (⟪effectiveChannelVec F (h u), B j⟫_ℂ •
          effectiveChannelVec F (h u)))) B := by
  have hfun : (fun B' ↦ sinrDenom h F B' σSq u) = fun B' ↦
      (∑ j ∈ Finset.univ.erase u, ‖⟪effectiveChannelVec F (h u), B' j⟫_ℂ‖ ^ 2) + σSq := by
    ext B'; exact sinrDenom_def h F B' σSq u
  rw [hfun]
  have hsum : HasFDerivAt
      (fun B' ↦ ∑ j ∈ Finset.univ.erase u, ‖⟪effectiveChannelVec F (h u), B' j⟫_ℂ‖ ^ 2)
      (∑ j ∈ Finset.univ.erase u, (2 : ℝ) • bbRealInnerCLM
        (Pi.single j (⟪effectiveChannelVec F (h u), B j⟫_ℂ •
          effectiveChannelVec F (h u)))) B :=
    HasFDerivAt.fun_sum fun j _ ↦
      hasFDerivAt_norm_inner_sq_proj (effectiveChannelVec F (h u)) j B
  refine (hsum.add_const σSq).congr_fderiv ?_
  rw [← Finset.smul_sum, bbRealInnerCLM_sum]

theorem hasFDerivAt_sinr {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    {σSq : ℝ} (hσ : 0 < σSq) (u : Fin K) :
    HasFDerivAt (fun B' ↦ sinr h F B' σSq u)
      ((2 / sinrDenom h F B σSq u) • bbRealInnerCLM
          (Pi.single u (⟪effectiveChannelVec F (h u), B u⟫_ℂ •
            effectiveChannelVec F (h u))) -
        (2 * sinr h F B σSq u / sinrDenom h F B σSq u) • bbRealInnerCLM
          (∑ j ∈ Finset.univ.erase u,
            Pi.single j (⟪effectiveChannelVec F (h u), B j⟫_ℂ •
              effectiveChannelVec F (h u)))) B := by
  have hfun : (fun B' ↦ sinr h F B' σSq u) =
      fun B' ↦ ‖⟪effectiveChannelVec F (h u), B' u⟫_ℂ‖ ^ 2 *
        (sinrDenom h F B' σSq u)⁻¹ := by
    ext B'; rw [sinr_eq_div_sinrDenom, div_eq_mul_inv]
  rw [hfun]
  have hnum := hasFDerivAt_norm_inner_sq_proj (effectiveChannelVec F (h u)) u B
  have hden := hasFDerivAt_sinrDenom h F B σSq u
  have hD : sinrDenom h F B σSq u ≠ 0 := (sinrDenom_pos h F B hσ u).ne'
  have hinv := (hasDerivAt_inv hD).comp_hasFDerivAt B hden
  refine (hnum.fun_mul hinv).congr_fderiv ?_
  ext V
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, bbRealInnerCLM_apply,
    Function.comp_apply]
  rw [sinr_eq_div_sinrDenom]
  field_simp [hD]
  ring

theorem continuousAt_sinr {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    {σSq : ℝ} (hσ : 0 < σSq) (u : Fin K) :
    ContinuousAt (fun B' ↦ sinr h F B' σSq u) B :=
  (hasFDerivAt_sinr h F B hσ u).continuousAt

theorem hasFDerivAt_ueRate {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    {σSq : ℝ} (hσ : 0 < σSq) (u : Fin K) :
    HasFDerivAt (fun B' ↦ ueRate h F B' σSq u)
      ((Real.log 2 * (1 + sinr h F B σSq u))⁻¹ •
        ((2 / sinrDenom h F B σSq u) • bbRealInnerCLM
            (Pi.single u (⟪effectiveChannelVec F (h u), B u⟫_ℂ •
              effectiveChannelVec F (h u))) -
          (2 * sinr h F B σSq u / sinrDenom h F B σSq u) • bbRealInnerCLM
            (∑ j ∈ Finset.univ.erase u,
              Pi.single j (⟪effectiveChannelVec F (h u), B j⟫_ℂ •
                effectiveChannelVec F (h u))))) B := by
  have hfun : (fun B' ↦ ueRate h F B' σSq u) =
      fun B' ↦ Real.log (1 + sinr h F B' σSq u) * (Real.log 2)⁻¹ := by
    ext B'; rw [ueRate_def, Real.logb, div_eq_mul_inv]
  rw [hfun]
  have h1S : 1 + sinr h F B σSq u ≠ 0 := by linarith [sinr_nonneg h F B hσ.le u]
  have hlog : HasDerivAt Real.log (1 + sinr h F B σSq u)⁻¹ (1 + sinr h F B σSq u) :=
    Real.hasDerivAt_log h1S
  have hcomp := HasDerivAt.comp_hasFDerivAt B hlog
    ((hasFDerivAt_sinr h F B hσ u).const_add 1)
  have hmul := HasFDerivAt.mul_const hcomp (Real.log 2)⁻¹
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hD : sinrDenom h F B σSq u ≠ 0 := (sinrDenom_pos h F B hσ u).ne'
  refine hmul.congr_fderiv ?_
  ext V
  simp only [smul_apply, sub_apply, smul_eq_mul, inv_mul_eq_div]
  field_simp [hlog2, h1S, hD]

theorem hasFDerivAt_alphaFairRealObj {M N_RF K : ℕ} (α : ℝ)
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) {σSq : ℝ} (hσ : 0 < σSq)
    (hpos : α = 0 ∨ ∀ u, 0 < sinr h F B σSq u) :
    HasFDerivAt (alphaFairRealObj α h F σSq)
      ((2 : ℝ) • bbRealInnerCLM (alphaFairGradVec h F B σSq α)) B := by
  have hfun : alphaFairRealObj α h F σSq =
      fun B' ↦ ∑ u : Fin K, alphaUtilityReal α (ueRate h F B' σSq u) := by
    ext B'; exact alphaFairRealObj_def α h F σSq B'
  rw [hfun]
  have hterm : ∀ u : Fin K, HasFDerivAt (fun B' ↦ alphaUtilityReal α (ueRate h F B' σSq u))
      ((2 : ℝ) • bbRealInnerCLM
        (kktSignalWeight h F B σSq α u •
            (Pi.single u (⟪effectiveChannelVec F (h u), B u⟫_ℂ •
              effectiveChannelVec F (h u)) : Fin K → EuclideanSpace ℂ (Fin N_RF)) -
          kktInterfWeight h F B σSq α u • ∑ j ∈ Finset.univ.erase u,
            (Pi.single j (⟪effectiveChannelVec F (h u), B j⟫_ℂ •
              effectiveChannelVec F (h u)) : Fin K → EuclideanSpace ℂ (Fin N_RF)))) B :=
    fun u ↦ by
      have hout : HasDerivAt (alphaUtilityReal α) ((ueRate h F B σSq u) ^ (-α))
          (ueRate h F B σSq u) := by
        rcases hpos with rfl | hS
        · have hid : alphaUtilityReal 0 = id := funext alphaUtilityReal_zero_param
          rw [hid]
          simpa using hasDerivAt_id (ueRate h F B σSq u)
        · exact hasDerivAt_alphaUtilityReal α (ueRate_pos_of_sinr_pos h F B (hS u))
      have hcomp := HasDerivAt.comp_hasFDerivAt B hout (hasFDerivAt_ueRate h F B hσ u)
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      have h1S : 1 + sinr h F B σSq u ≠ 0 := by linarith [sinr_nonneg h F B hσ.le u]
      have hD : sinrDenom h F B σSq u ≠ 0 := (sinrDenom_pos h F B hσ u).ne'
      refine hcomp.congr_fderiv ?_
      ext V
      simp only [smul_apply, sub_apply, smul_eq_mul, bbRealInnerCLM_apply, bbRealInner_sub_left,
        bbRealInner_smul_left, kktSignalWeight_def, kktInterfWeight_def]
      field_simp [hlog2, h1S, hD]
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun u _ ↦ hterm u
  refine hsum.congr_fderiv ?_
  rw [← Finset.smul_sum, ← bbRealInnerCLM_sum]
  congr 1
  congr 1
  funext k
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply]
  have h1 : (∑ u : Fin K, kktSignalWeight h F B σSq α u •
      (Pi.single u (⟪effectiveChannelVec F (h u), B u⟫_ℂ •
        effectiveChannelVec F (h u)) : Fin K → EuclideanSpace ℂ (Fin N_RF)) k) =
      kktSignalWeight h F B σSq α k •
        (⟪effectiveChannelVec F (h k), B k⟫_ℂ • effectiveChannelVec F (h k)) := by
    have hite : ∀ u : Fin K,
        kktSignalWeight h F B σSq α u •
          (Pi.single u (⟪effectiveChannelVec F (h u), B u⟫_ℂ •
            effectiveChannelVec F (h u)) : Fin K → EuclideanSpace ℂ (Fin N_RF)) k =
        if u = k then kktSignalWeight h F B σSq α k •
          (⟪effectiveChannelVec F (h k), B k⟫_ℂ • effectiveChannelVec F (h k)) else 0 :=
      fun u ↦ by
        by_cases huk : u = k
        · subst huk; simp
        · simp [huk]
    simp_rw [hite, Finset.sum_ite_eq']
    simp
  have h2 : (∑ u : Fin K, kktInterfWeight h F B σSq α u •
      (∑ j ∈ Finset.univ.erase u, (Pi.single j
        (⟪effectiveChannelVec F (h u), B j⟫_ℂ •
          effectiveChannelVec F (h u)) : Fin K → EuclideanSpace ℂ (Fin N_RF))) k) =
      ∑ u ∈ Finset.univ.erase k, kktInterfWeight h F B σSq α u •
        (⟪effectiveChannelVec F (h u), B k⟫_ℂ • effectiveChannelVec F (h u)) := by
    have hrow : ∀ u : Fin K,
        kktInterfWeight h F B σSq α u •
          (∑ j ∈ Finset.univ.erase u, (Pi.single j
            (⟪effectiveChannelVec F (h u), B j⟫_ℂ •
              effectiveChannelVec F (h u)) : Fin K → EuclideanSpace ℂ (Fin N_RF))) k =
        if u ∈ Finset.univ.erase k then kktInterfWeight h F B σSq α u •
          (⟪effectiveChannelVec F (h u), B k⟫_ℂ • effectiveChannelVec F (h u)) else 0 :=
      fun u ↦ by
        rw [Finset.sum_apply]
        have hcol : ∀ j ∈ Finset.univ.erase u,
            (Pi.single j (⟪effectiveChannelVec F (h u), B j⟫_ℂ •
              effectiveChannelVec F (h u)) : Fin K → EuclideanSpace ℂ (Fin N_RF)) k =
            if j = k then ⟪effectiveChannelVec F (h u), B k⟫_ℂ •
              effectiveChannelVec F (h u) else 0 := fun j _ ↦ by
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk]
        rw [Finset.sum_congr rfl hcol, Finset.sum_ite_eq']
        by_cases huk : u = k
        · subst huk; simp
        · have hkmem : k ∈ Finset.univ.erase u :=
            Finset.mem_erase.2 ⟨Ne.symm huk, Finset.mem_univ k⟩
          have humem : u ∈ Finset.univ.erase k :=
            Finset.mem_erase.2 ⟨huk, Finset.mem_univ u⟩
          simp [hkmem, humem]
    simp_rw [hrow, Finset.sum_ite_mem, Finset.univ_inter]
  have hA : ∀ u : Fin K,
      WithLp.toLp 2 (gramChannelMatrix F (h u) *ᵥ WithLp.ofLp (B k)) =
        ⟪effectiveChannelVec F (h u), B k⟫_ℂ • effectiveChannelVec F (h u) := fun u ↦ by
    rw [gramChannelMatrix_mulVec_eq]
  simp only [Finset.sum_apply] at h2
  rw [Finset.sum_sub_distrib, h1, h2, alphaFairGradVec_eq_erase]
  simp_rw [← hA, ← Complex.coe_smul]
  ext i
  simp [Finset.sum_apply]

theorem isLocalMaxOn_alphaFairRealObj_of_hpAlphaFairObj {M N_RF K : ℕ} (α : ℝ)
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {S : Set (Fin K → EuclideanSpace ℂ (Fin N_RF))}
    {B : Fin K → EuclideanSpace ℂ (Fin N_RF)} {σSq : ℝ} (hσ : 0 < σSq)
    (hpos : α = 0 ∨ ∀ u, 0 < sinr h F B σSq u)
    (hmax : IsLocalMaxOn (fun B' ↦ hpAlphaFairObj α h F B' σSq) S B) :
    IsLocalMaxOn (alphaFairRealObj α h F σSq) S B := by
  have hev : ∀ᶠ B' in 𝓝[S] B, α = 0 ∨ ∀ u, 0 < sinr h F B' σSq u := by
    rcases hpos with rfl | hS
    · exact Filter.Eventually.of_forall fun _ ↦ Or.inl rfl
    · have hcont : ∀ u : Fin K, ∀ᶠ B' in 𝓝 B, 0 < sinr h F B' σSq u := fun u ↦
        continuousAt_const.eventually_lt (continuousAt_sinr h F B hσ u) (hS u)
      have hall : ∀ᶠ B' in 𝓝 B, ∀ u : Fin K, 0 < sinr h F B' σSq u :=
        Filter.eventually_all.2 hcont
      exact (hall.filter_mono nhdsWithin_le_nhds).mono fun _ hB' ↦ Or.inr hB'
  filter_upwards [hmax, hev] with B' hle hB'
  rw [hpAlphaFairObj_eq_coe_alphaFairRealObj α h F B' hσ.le hB',
    hpAlphaFairObj_eq_coe_alphaFairRealObj α h F B hσ.le hpos, EReal.coe_le_coe_iff] at hle
  exact hle

end ObjectiveCalculus

/-! ### Sphere/ball KKT stationarity, double-sum cancellation, and rank-1 equation -/

section KKTStationarity

private lemma hasDerivAt_ball_radial {N_RF K : ℕ}
    (BStar : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) • BStar) (-BStar) 0 := by
  have hfun : (fun t : ℝ ↦ (1 - t) • BStar) = fun t ↦ BStar + t • (-BStar) := by
    ext t k i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, sub_smul, one_smul, smul_neg]
    abel
  rw [hfun]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-BStar)).const_add BStar

private lemma nonneg_deriv_of_isLocalMaxOn_Icc_zero_one {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' 0) (hmax : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ g 0) :
    g' ≤ 0 := by
  have hlim : Filter.Tendsto (slope g 0) (𝓝[>] (0 : ℝ)) (𝓝 g') :=
    (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).1 hg.hasDerivWithinAt
  refine le_of_tendsto hlim ?_
  filter_upwards [hmax, self_mem_nhdsWithin] with t hle ht
  rw [slope_def_field, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle) ht.le

/-- **Sphere/Ball KKT Stationarity**: any Fréchet-differentiable real objective locally maximized
on `{B | bbNormSq B ≤ P_T}` at `BStar` satisfies `L V = 2 * lam * bbRealInner BStar V` for some
nonnegative Lagrange multiplier `lam ≥ 0`. -/
theorem ball_localMax_stationarity {N_RF K : ℕ} {P_T : ℝ} (hP : 0 < P_T)
    {BStar : Fin K → EuclideanSpace ℂ (Fin N_RF)} (hB : bbNormSq BStar ≤ P_T)
    {f : (Fin K → EuclideanSpace ℂ (Fin N_RF)) → ℝ}
    {L : (Fin K → EuclideanSpace ℂ (Fin N_RF)) →L[ℝ] ℝ}
    (hf : HasFDerivAt f L BStar)
    (hmax : IsLocalMaxOn f {B | bbNormSq B ≤ P_T} BStar) :
    ∃ lam : ℝ, 0 ≤ lam ∧ ∀ V, L V = 2 * lam * bbRealInner BStar V := by
  rcases lt_or_eq_of_le hB with hlt | heq
  · have hopen : IsOpen {B : Fin K → EuclideanSpace ℂ (Fin N_RF) | bbNormSq B < P_T} :=
      isOpen_lt continuous_bbNormSq continuous_const
    have hnhds : {B : Fin K → EuclideanSpace ℂ (Fin N_RF) | bbNormSq B ≤ P_T} ∈ 𝓝 BStar :=
      Filter.mem_of_superset (hopen.mem_nhds hlt) fun _ (hx : bbNormSq _ < P_T) ↦ hx.le
    have hloc : IsLocalMax f BStar := by
      rwa [IsLocalMaxOn, IsMaxFilter, nhdsWithin_eq_nhds.2 hnhds] at hmax
    have hL : L = 0 := hloc.hasFDerivAt_eq_zero hf
    exact ⟨0, le_rfl, fun V ↦ by simp [hL]⟩
  · have hB0 : (1 - (0 : ℝ)) • BStar = BStar := by simp
    have hrad_deriv : HasDerivAt (fun t : ℝ ↦ f ((1 - t) • BStar)) (L (-BStar)) 0 :=
      (hB0 ▸ hf).comp_hasDerivAt 0 (hasDerivAt_ball_radial BStar)
    have hrad_max : ∀ᶠ t in 𝓝[>] (0 : ℝ), f ((1 - t) • BStar) ≤ f ((1 - (0 : ℝ)) • BStar) := by
      rw [hB0]
      have hcont : Filter.Tendsto (fun t : ℝ ↦ (1 - t) • BStar) (𝓝 0) (𝓝 BStar) := by
        simpa using (hasDerivAt_ball_radial BStar).continuousAt.tendsto
      have hev_nhds : ∀ᶠ t in 𝓝 (0 : ℝ),
          (bbNormSq ((1 - t) • BStar) ≤ P_T → f ((1 - t) • BStar) ≤ f BStar) :=
        hcont.eventually (eventually_nhdsWithin_iff.1 hmax)
      filter_upwards [hev_nhds.filter_mono nhdsWithin_le_nhds,
        Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht hIoo
      refine ht ?_
      rw [bbNormSq_smul, heq]
      have hsq : (1 - t) ^ 2 ≤ 1 := by nlinarith [hIoo.1, hIoo.2]
      nlinarith
    have hLB_nonneg : 0 ≤ L BStar := by
      have hle := nonneg_deriv_of_isLocalMaxOn_Icc_zero_one hrad_deriv hrad_max
      rwa [map_neg, neg_nonpos] at hle
    have htan_zero : ∀ V : Fin K → EuclideanSpace ℂ (Fin N_RF),
        bbRealInner BStar V = 0 → L V = 0 := by
      intro V hV
      let d : ℝ → ℝ := fun t ↦ P_T + t ^ 2 * bbNormSq V
      let c : ℝ → ℝ := fun t ↦ Real.sqrt P_T / Real.sqrt (d t)
      let γ : ℝ → Fin K → EuclideanSpace ℂ (Fin N_RF) := fun t ↦ c t • (BStar + t • V)
      have hd_pos : ∀ t : ℝ, 0 < d t := fun t ↦ by
        dsimp [d]
        have : 0 ≤ t ^ 2 * bbNormSq V := mul_nonneg (sq_nonneg t) (bbNormSq_nonneg V)
        linarith
      have hnorm_γ : ∀ t : ℝ, bbNormSq (γ t) = P_T := fun t ↦ by
        have hsum : bbNormSq (BStar + t • V) = d t := by
          rw [bbNormSq_add, heq, bbRealInner_smul_right, hV, mul_zero, mul_zero, add_zero,
            bbNormSq_smul]
        rw [bbNormSq_smul, hsum, div_pow, Real.sq_sqrt hP.le, Real.sq_sqrt (hd_pos t).le,
          div_mul_cancel₀ _ (hd_pos t).ne']
      have hγ0 : γ 0 = BStar := by
        simp [γ, c, d, div_self (Real.sqrt_pos.2 hP).ne']
      have hd_deriv : HasDerivAt d 0 0 := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 * bbNormSq V) (2 * (0 : ℝ) * bbNormSq V) 0 := by
          simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (bbNormSq V))
        simpa [d] using hsq.const_add P_T
      have hc_deriv : HasDerivAt c 0 0 := by
        have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (d t)) 0 0 := by
          simpa using hd_deriv.sqrt (hd_pos 0).ne'
        have hdiv := (hasDerivAt_const 0 (Real.sqrt P_T)).fun_div hsqrt
          (Real.sqrt_ne_zero'.mpr (hd_pos 0))
        simpa [c] using hdiv
      have hline_deriv : HasDerivAt (fun t : ℝ ↦ BStar + t • V) V 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add BStar
      have hγ_deriv : HasDerivAt γ V 0 := by
        have hc0 : c 0 = 1 := by simp [c, d, div_self (Real.sqrt_pos.2 hP).ne']
        simpa only [hc0, one_smul, zero_smul, add_zero] using hc_deriv.fun_smul hline_deriv
      have hf' : HasFDerivAt f L (γ 0) := hγ0.symm ▸ hf
      have hfγ_deriv : HasDerivAt (f ∘ γ) (L V) 0 := hf'.comp_hasDerivAt 0 hγ_deriv
      have hfγ_max : IsLocalMax (f ∘ γ) 0 := by
        have hγ_tend : Filter.Tendsto γ (𝓝 0) (𝓝 BStar) :=
          hγ0 ▸ hγ_deriv.continuousAt.tendsto
        have hev := hγ_tend.eventually (eventually_nhdsWithin_iff.1 hmax)
        filter_upwards [hev] with t ht
        change f (γ t) ≤ f (γ 0)
        rw [hγ0]
        exact ht (hnorm_γ t).le
      exact hfγ_max.hasDerivAt_eq_zero hfγ_deriv
    refine ⟨L BStar / (2 * P_T), by positivity, fun Y ↦ ?_⟩
    let α0 : ℝ := bbRealInner BStar Y / P_T
    let V : Fin K → EuclideanSpace ℂ (Fin N_RF) := Y - α0 • BStar
    have hV_orth : bbRealInner BStar V = 0 := by
      simp only [V, bbRealInner_sub_right, bbRealInner_smul_right, bbRealInner_self, heq, α0]
      field_simp [hP.ne']
      ring
    have hY_eq : Y = V + α0 • BStar := by simp [V]
    have hLV := htan_zero V hV_orth
    conv_lhs => rw [hY_eq]
    rw [map_add, map_smul, hLV, zero_add, smul_eq_mul]
    dsimp [α0]
    field_simp [hP.ne']

theorem alphaFairGradVec_eq_smul_of_isLocalMaxOn {M N_RF K : ℕ} {α σSq P_T : ℝ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (hσ : 0 < σSq) (hP : 0 < P_T)
    {BStar : Fin K → EuclideanSpace ℂ (Fin N_RF)} (hB : bbNormSq BStar ≤ P_T)
    (hpos : α = 0 ∨ ∀ u, 0 < sinr h F BStar σSq u)
    (hmax : IsLocalMaxOn (alphaFairRealObj α h F σSq) {B | bbNormSq B ≤ P_T} BStar) :
    ∃ lam : ℝ, 0 ≤ lam ∧ alphaFairGradVec h F BStar σSq α = lam • BStar := by
  obtain ⟨lam, hlam, hL⟩ := ball_localMax_stationarity hP hB
    (hasFDerivAt_alphaFairRealObj α h F BStar hσ hpos) hmax
  refine ⟨lam, hlam, eq_of_forall_bbRealInner_eq fun V ↦ ?_⟩
  have hLV := hL V
  simp only [smul_apply, smul_eq_mul, bbRealInnerCLM_apply] at hLV
  rw [bbRealInner_smul_left]
  linarith

theorem kkt_rankOne_eq_of_gradVec_eq_smul {M N_RF K : ℕ} {α σSq lam : ℝ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {BStar : Fin K → EuclideanSpace ℂ (Fin N_RF)}
    (hgrad : alphaFairGradVec h F BStar σSq α = lam • BStar) (k : Fin K) :
    ((lam : ℂ) • (1 : Matrix (Fin N_RF) (Fin N_RF) ℂ) +
        ∑ u : Fin K, ((kktInterfWeight h F BStar σSq α u : ℝ) : ℂ) •
          gramChannelMatrix F (h u)) *ᵥ WithLp.ofLp (BStar k) =
      (((kktSignalWeight h F BStar σSq α k +
          kktInterfWeight h F BStar σSq α k : ℝ) : ℂ) *
        ⟪effectiveChannelVec F (h k), BStar k⟫_ℂ) •
          WithLp.ofLp (effectiveChannelVec F (h k)) := by
  have hk := congrArg (fun X ↦ WithLp.ofLp (X k)) hgrad
  rw [alphaFairGradVec_def] at hk
  simp only [Pi.smul_apply, WithLp.ofLp_smul] at hk
  have hsub : ((kktSignalWeight h F BStar σSq α k + kktInterfWeight h F BStar σSq α k : ℝ) : ℂ) •
          (gramChannelMatrix F (h k) *ᵥ WithLp.ofLp (BStar k)) -
        ∑ u : Fin K, ((kktInterfWeight h F BStar σSq α u : ℝ) : ℂ) •
          (gramChannelMatrix F (h u) *ᵥ WithLp.ofLp (BStar k)) =
      (lam : ℂ) • WithLp.ofLp (BStar k) := by
    rw [Complex.coe_smul]
    exact hk
  have hadd : (lam : ℂ) • WithLp.ofLp (BStar k) +
      ∑ u : Fin K, ((kktInterfWeight h F BStar σSq α u : ℝ) : ℂ) •
        (gramChannelMatrix F (h u) *ᵥ WithLp.ofLp (BStar k)) =
      ((kktSignalWeight h F BStar σSq α k + kktInterfWeight h F BStar σSq α k : ℝ) : ℂ) •
        (gramChannelMatrix F (h k) *ᵥ WithLp.ofLp (BStar k)) := by
    rw [← hsub]
    abel
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec]
  rw [hadd, gramChannelMatrix_mulVec_eq, WithLp.ofLp_smul, smul_smul]

theorem double_sum_cancellation {M N_RF K : ℕ} {α σSq lam : ℝ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {BStar : Fin K → EuclideanSpace ℂ (Fin N_RF)} (hσ : 0 < σSq)
    (hgrad : alphaFairGradVec h F BStar σSq α = lam • BStar) :
    lam * bbNormSq BStar = ∑ k : Fin K, kktInterfWeight h F BStar σSq α k * σSq := by
  have hterm : ∀ k : Fin K,
      lam * ‖BStar k‖ ^ 2 +
          ∑ u : Fin K, kktInterfWeight h F BStar σSq α u *
            ‖⟪effectiveChannelVec F (h u), BStar k⟫_ℂ‖ ^ 2 =
        (kktSignalWeight h F BStar σSq α k + kktInterfWeight h F BStar σSq α k) *
          ‖⟪effectiveChannelVec F (h k), BStar k⟫_ℂ‖ ^ 2 := fun k ↦ by
    have hinner : Complex.re ⟪BStar k,
        WithLp.toLp 2 (((lam : ℂ) • (1 : Matrix (Fin N_RF) (Fin N_RF) ℂ) +
          ∑ u : Fin K, ((kktInterfWeight h F BStar σSq α u : ℝ) : ℂ) •
            gramChannelMatrix F (h u)) *ᵥ WithLp.ofLp (BStar k))⟫_ℂ =
        Complex.re ⟪BStar k,
          WithLp.toLp 2 ((((kktSignalWeight h F BStar σSq α k +
            kktInterfWeight h F BStar σSq α k : ℝ) : ℂ) *
            ⟪effectiveChannelVec F (h k), BStar k⟫_ℂ) •
            WithLp.ofLp (effectiveChannelVec F (h k)))⟫_ℂ := by
      rw [kkt_rankOne_eq_of_gradVec_eq_smul h F hgrad k]
    have hA_inner : ∀ u : Fin K,
        Complex.re ⟪BStar k,
          WithLp.toLp 2 (gramChannelMatrix F (h u) *ᵥ WithLp.ofLp (BStar k))⟫_ℂ =
          ‖⟪effectiveChannelVec F (h u), BStar k⟫_ℂ‖ ^ 2 := fun u ↦ by
      rw [gramChannelMatrix_mulVec_eq]
      change Complex.re ⟪BStar k,
        ⟪effectiveChannelVec F (h u), BStar k⟫_ℂ • effectiveChannelVec F (h u)⟫_ℂ = _
      rw [inner_smul_right, ← inner_conj_symm (effectiveChannelVec F (h u)) (BStar k),
        ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
        Complex.norm_conj]
    have hlhs : Complex.re ⟪BStar k,
        WithLp.toLp 2 (((lam : ℂ) • (1 : Matrix (Fin N_RF) (Fin N_RF) ℂ) +
          ∑ u : Fin K, ((kktInterfWeight h F BStar σSq α u : ℝ) : ℂ) •
            gramChannelMatrix F (h u)) *ᵥ WithLp.ofLp (BStar k))⟫_ℂ =
        lam * ‖BStar k‖ ^ 2 +
          ∑ u : Fin K, kktInterfWeight h F BStar σSq α u *
            ‖⟪effectiveChannelVec F (h u), BStar k⟫_ℂ‖ ^ 2 := by
      have hvec : WithLp.toLp 2 (((lam : ℂ) • (1 : Matrix (Fin N_RF) (Fin N_RF) ℂ) +
            ∑ u : Fin K, ((kktInterfWeight h F BStar σSq α u : ℝ) : ℂ) •
              gramChannelMatrix F (h u)) *ᵥ WithLp.ofLp (BStar k)) =
          lam • BStar k + ∑ u : Fin K, kktInterfWeight h F BStar σSq α u •
            WithLp.toLp 2 (gramChannelMatrix F (h u) *ᵥ WithLp.ofLp (BStar k)) := by
        ext i
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec,
          Pi.add_apply, PiLp.add_apply, PiLp.smul_apply, Finset.sum_apply, Pi.smul_apply,
          Complex.coe_smul]
        rw [WithLp.ofLp_sum]
        simp [Finset.sum_apply]
      rw [hvec, inner_add_right, Complex.add_re, inner_sum, Complex.re_sum]
      congr 1
      · rw [← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K,
          Complex.re_ofReal_mul]
        norm_cast
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul, hA_inner u]
    have hrhs : Complex.re ⟪BStar k,
        WithLp.toLp 2 ((((kktSignalWeight h F BStar σSq α k +
          kktInterfWeight h F BStar σSq α k : ℝ) : ℂ) *
          ⟪effectiveChannelVec F (h k), BStar k⟫_ℂ) •
          WithLp.ofLp (effectiveChannelVec F (h k)))⟫_ℂ =
        (kktSignalWeight h F BStar σSq α k + kktInterfWeight h F BStar σSq α k) *
          ‖⟪effectiveChannelVec F (h k), BStar k⟫_ℂ‖ ^ 2 := by
      have hvec : WithLp.toLp 2 ((((kktSignalWeight h F BStar σSq α k +
            kktInterfWeight h F BStar σSq α k : ℝ) : ℂ) *
            ⟪effectiveChannelVec F (h k), BStar k⟫_ℂ) •
            WithLp.ofLp (effectiveChannelVec F (h k))) =
          (kktSignalWeight h F BStar σSq α k + kktInterfWeight h F BStar σSq α k) •
            (⟪effectiveChannelVec F (h k), BStar k⟫_ℂ • effectiveChannelVec F (h k)) := by
        ext i
        simp [mul_assoc]
      rw [hvec, ← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul, inner_smul_right,
        ← inner_conj_symm (effectiveChannelVec F (h k)) (BStar k),
        ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
        Complex.norm_conj]
    linarith [hinner, hlhs, hrhs]
  have hsum_eq := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ hterm k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_eq
  rw [← bbNormSq_def] at hsum_eq
  have hrhs_term : ∀ k : Fin K,
      (kktSignalWeight h F BStar σSq α k + kktInterfWeight h F BStar σSq α k) *
          ‖⟪effectiveChannelVec F (h k), BStar k⟫_ℂ‖ ^ 2 =
        kktInterfWeight h F BStar σSq α k *
          (∑ i : Fin K, ‖⟪effectiveChannelVec F (h k), BStar i⟫_ℂ‖ ^ 2) +
          kktInterfWeight h F BStar σSq α k * σSq := fun k ↦ by
    rw [add_mul, ← kktInterfWeight_mul_sinrDenom_eq h F BStar α hσ k, sinrDenom_def,
      ← mul_add, ← mul_add]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ
      (fun i ↦ ‖⟪effectiveChannelVec F (h k), BStar i⟫_ℂ‖ ^ 2) (Finset.mem_univ k)]
    ring
  have hrhs_sum : (∑ k : Fin K, (kktSignalWeight h F BStar σSq α k +
      kktInterfWeight h F BStar σSq α k) *
      ‖⟪effectiveChannelVec F (h k), BStar k⟫_ℂ‖ ^ 2) =
      (∑ k : Fin K, kktInterfWeight h F BStar σSq α k *
        ∑ i : Fin K, ‖⟪effectiveChannelVec F (h k), BStar i⟫_ℂ‖ ^ 2) +
      ∑ k : Fin K, kktInterfWeight h F BStar σSq α k * σSq := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hrhs_term k
  have hswap : (∑ k : Fin K, ∑ u : Fin K, kktInterfWeight h F BStar σSq α u *
      ‖⟪effectiveChannelVec F (h u), BStar k⟫_ℂ‖ ^ 2) =
      ∑ k : Fin K, kktInterfWeight h F BStar σSq α k *
        ∑ i : Fin K, ‖⟪effectiveChannelVec F (h k), BStar i⟫_ℂ‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
  linarith [hsum_eq, hrhs_sum, hswap]

/-- Dual regularized channel Gram matrix `I + ∑ u, (β u / σ^2) A_u` appearing in
Proposition 1 (`\eqref{eq_BB_vector}`) and Appendix A (`\eqref{eq_APP_BB_vect}`). -/
noncomputable def kktDualMatrix {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (σSq : ℝ) (β : Fin K → ℝ) :
    Matrix (Fin N_RF) (Fin N_RF) ℂ :=
  (1 : Matrix (Fin N_RF) (Fin N_RF) ℂ) +
    ∑ u : Fin K, ((β u / σSq : ℝ) : ℂ) • gramChannelMatrix F (h u)

/-- Definitional unfolding of `kktDualMatrix`. -/
theorem kktDualMatrix_def {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (σSq : ℝ) (β : Fin K → ℝ) :
    kktDualMatrix h F σSq β = (1 : Matrix (Fin N_RF) (Fin N_RF) ℂ) +
      ∑ u : Fin K, ((β u / σSq : ℝ) : ℂ) • gramChannelMatrix F (h u) := by
  rw [kktDualMatrix]

theorem kkt_multiplier_pos_and_beta_eq {M N_RF K : ℕ} {α σSq lam : ℝ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {BStar : Fin K → EuclideanSpace ℂ (Fin N_RF)} (hσ : 0 < σSq)
    (hlam : 0 ≤ lam) (hpos : α = 0 ∨ ∀ u, 0 < sinr h F BStar σSq u)
    (hsinr : ∃ k : Fin K, 0 < sinr h F BStar σSq k)
    (hgrad : alphaFairGradVec h F BStar σSq α = lam • BStar) :
    0 < lam ∧ 0 < bbNormSq BStar ∧
      let β : Fin K → ℝ := fun u ↦ σSq * kktInterfWeight h F BStar σSq α u / lam
      (∀ u, 0 ≤ β u) ∧ (∑ u : Fin K, β u = bbNormSq BStar) ∧
        ∀ k : Fin K, kktDualMatrix h F σSq β *ᵥ WithLp.ofLp (BStar k) =
          ((((kktSignalWeight h F BStar σSq α k + kktInterfWeight h F BStar σSq α k) / lam :
            ℝ) : ℂ) * ⟪effectiveChannelVec F (h k), BStar k⟫_ℂ) •
            WithLp.ofLp (effectiveChannelVec F (h k)) := by
  obtain ⟨k0, hk0⟩ := hsinr
  have hw_pos : 0 < kktInterfWeight h F BStar σSq α k0 * σSq :=
    mul_pos ((kktInterfWeight_pos_iff h F BStar α hσ hpos k0).2 hk0) hσ
  have hw_nonneg : ∀ u : Fin K, 0 ≤ kktInterfWeight h F BStar σSq α u * σSq := fun u ↦
    mul_nonneg (kktInterfWeight_nonneg h F BStar α hσ.le u) hσ.le
  have hsum_pos : 0 < ∑ k : Fin K, kktInterfWeight h F BStar σSq α k * σSq :=
    Finset.sum_pos' (fun u _ ↦ hw_nonneg u) ⟨k0, Finset.mem_univ k0, hw_pos⟩
  have hcancel := double_sum_cancellation h F hσ hgrad
  have hprod_pos : 0 < lam * bbNormSq BStar := hcancel.symm ▸ hsum_pos
  have hlam_pos : 0 < lam := by
    by_contra hle
    push Not at hle
    have h0 : lam = 0 := le_antisymm hle hlam
    rw [h0, zero_mul] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  have hnorm_pos : 0 < bbNormSq BStar :=
    pos_of_mul_pos_right hprod_pos hlam
  refine ⟨hlam_pos, hnorm_pos, ?_, ?_, ?_⟩
  · intro u
    exact div_nonneg (mul_nonneg hσ.le (kktInterfWeight_nonneg h F BStar α hσ.le u)) hlam_pos.le
  · calc
      ∑ u : Fin K, σSq * kktInterfWeight h F BStar σSq α u / lam
          = (∑ u : Fin K, kktInterfWeight h F BStar σSq α u * σSq) / lam := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun u _ ↦ by rw [mul_comm σSq]
      _ = (lam * bbNormSq BStar) / lam := by rw [hcancel]
      _ = bbNormSq BStar := mul_div_cancel_left₀ _ hlam_pos.ne'
  · intro k
    rw [kktDualMatrix_def]
    have hrank := kkt_rankOne_eq_of_gradVec_eq_smul h F hgrad k
    have hscaled := congrArg (fun v ↦ ((lam⁻¹ : ℝ) : ℂ) • v) hrank
    have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam_pos.ne'
    have hdiv_eq : ∀ u : Fin K,
        (lam⁻¹ : ℂ) * (kktInterfWeight h F BStar σSq α u : ℂ) =
          (((σSq * kktInterfWeight h F BStar σSq α u / lam / σSq : ℝ) : ℂ)) := fun u ↦ by
      have : lam⁻¹ * kktInterfWeight h F BStar σSq α u =
          σSq * kktInterfWeight h F BStar σSq α u / lam / σSq := by
        field_simp [hσ.ne', hlam_pos.ne']
      exact_mod_cast this
    have hlhs : ((lam⁻¹ : ℝ) : ℂ) • (((lam : ℂ) • (1 : Matrix (Fin N_RF) (Fin N_RF) ℂ) +
          ∑ u : Fin K, ((kktInterfWeight h F BStar σSq α u : ℝ) : ℂ) •
            gramChannelMatrix F (h u)) *ᵥ WithLp.ofLp (BStar k)) =
        ((1 : Matrix (Fin N_RF) (Fin N_RF) ℂ) +
          ∑ u : Fin K, ((σSq * kktInterfWeight h F BStar σSq α u / lam / σSq : ℝ) : ℂ) •
            gramChannelMatrix F (h u)) *ᵥ WithLp.ofLp (BStar k) := by
      rw [← Matrix.smul_mulVec, smul_add, smul_smul, Complex.ofReal_inv,
        inv_mul_cancel₀ hlam_c, one_smul, Finset.smul_sum]
      congr 2
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [smul_smul, hdiv_eq u]
    have hrhs : ((lam⁻¹ : ℝ) : ℂ) • ((((kktSignalWeight h F BStar σSq α k +
          kktInterfWeight h F BStar σSq α k : ℝ) : ℂ) *
          ⟪effectiveChannelVec F (h k), BStar k⟫_ℂ) •
          WithLp.ofLp (effectiveChannelVec F (h k))) =
        ((((kktSignalWeight h F BStar σSq α k + kktInterfWeight h F BStar σSq α k) / lam : ℝ) :
          ℂ) * ⟪effectiveChannelVec F (h k), BStar k⟫_ℂ) •
          WithLp.ofLp (effectiveChannelVec F (h k)) := by
      rw [smul_smul]
      congr 1
      push_cast [div_eq_mul_inv]
      ring
    rw [← hlhs, ← hrhs]
    exact hscaled

theorem exists_sinr_pos_and_bbNormSq_eq_of_isLocalMaxOn {M N_RF K : ℕ} {α σSq P_T : ℝ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (hσ : 0 < σSq) (hP : 0 < P_T)
    {BStar : Fin K → EuclideanSpace ℂ (Fin N_RF)} (hB : bbNormSq BStar ≤ P_T)
    (hpos : α = 0 ∨ ∀ u, 0 < sinr h F BStar σSq u)
    (hchan : ∃ k : Fin K, effectiveChannelVec F (h k) ≠ 0)
    (hmax : IsLocalMaxOn (alphaFairRealObj α h F σSq) {B | bbNormSq B ≤ P_T} BStar) :
    (∃ k : Fin K, 0 < sinr h F BStar σSq k) ∧ bbNormSq BStar = P_T := by
  have hsinr_pos : ∃ k : Fin K, 0 < sinr h F BStar σSq k := by
    rcases hpos with rfl | hS
    · obtain ⟨k, hk⟩ := hchan
      by_contra hnone
      push Not at hnone
      have hsinr0 : ∀ u : Fin K, sinr h F BStar σSq u = 0 := fun u ↦
        le_antisymm (hnone u) (sinr_nonneg h F BStar hσ.le u)
      have hinner0 : ∀ u : Fin K, ⟪effectiveChannelVec F (h u), BStar u⟫_ℂ = 0 := fun u ↦ by
        have hs0 := hsinr0 u
        rw [sinr_eq_div_sinrDenom, div_eq_zero_iff] at hs0
        rcases hs0 with hsq0 | hD0
        · exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
        · exact absurd hD0 (sinrDenom_pos h F BStar hσ u).ne'
      have hobj0 : alphaFairRealObj 0 h F σSq BStar = 0 := by
        rw [alphaFairRealObj_def]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        rw [alphaUtilityReal_zero_param, ueRate_def, hsinr0 u, add_zero, Real.logb_one]
      have hk_pos : 0 < ‖effectiveChannelVec F (h k)‖ := norm_pos_iff.2 hk
      let U : Fin K → EuclideanSpace ℂ (Fin N_RF) :=
        (Real.sqrt P_T / ‖effectiveChannelVec F (h k)‖) •
          Pi.single k (effectiveChannelVec F (h k))
      let BCurve : ℝ → Fin K → EuclideanSpace ℂ (Fin N_RF) :=
        fun t ↦ (1 - t ^ 2) • BStar + t • U
      have hU_norm : bbNormSq U = P_T := by
        rw [bbNormSq_smul, bbNormSq_single, div_pow, Real.sq_sqrt hP.le,
          div_mul_cancel₀ _ (pow_pos hk_pos 2).ne']
      have hBU_orth : bbRealInner BStar U = 0 := by
        rw [bbRealInner_smul_right, bbRealInner_symm, bbRealInner_single_left,
          hinner0 k, Complex.zero_re, mul_zero]
      have hBCurve_norm : ∀ t ∈ Set.Ioo (0 : ℝ) 1, bbNormSq (BCurve t) ≤ P_T := fun t ht ↦ by
        have h1 : (1 - t ^ 2) ^ 2 + t ^ 2 ≤ 1 := by
          have hsq : 0 ≤ t ^ 2 * (1 - t ^ 2) :=
            mul_nonneg (sq_nonneg t) (sub_nonneg.2 (by nlinarith [ht.1, ht.2]))
          nlinarith
        calc
          bbNormSq (BCurve t)
              = (1 - t ^ 2) ^ 2 * bbNormSq BStar +
                  2 * ((1 - t ^ 2) * (t * bbRealInner BStar U)) + t ^ 2 * bbNormSq U := by
                rw [bbNormSq_add, bbRealInner_smul_left, bbRealInner_smul_right,
                  bbNormSq_smul, bbNormSq_smul]
          _ = (1 - t ^ 2) ^ 2 * bbNormSq BStar + t ^ 2 * P_T := by
                rw [hBU_orth, hU_norm]; ring
          _ ≤ (1 - t ^ 2) ^ 2 * P_T + t ^ 2 * P_T := by
                gcongr
          _ = ((1 - t ^ 2) ^ 2 + t ^ 2) * P_T := by ring
          _ ≤ 1 * P_T := by gcongr
          _ = P_T := one_mul P_T
      have hBCurve_cont : Continuous BCurve := by
        have h1 : Continuous (fun t : ℝ ↦ (1 - t ^ 2 : ℝ)) :=
          continuous_const.sub (continuous_pow 2)
        exact (h1.smul continuous_const).add (continuous_id.smul continuous_const)
      have hBCurve0 : BCurve 0 = BStar := by simp [BCurve]
      have hev_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), alphaFairRealObj 0 h F σSq (BCurve t) ≤ 0 := by
        have hBCurve_tend : Filter.Tendsto BCurve (𝓝 0) (𝓝 BStar) :=
          hBCurve0 ▸ hBCurve_cont.continuousAt.tendsto
        have hev := hBCurve_tend.eventually (eventually_nhdsWithin_iff.1 hmax)
        filter_upwards [hev.filter_mono nhdsWithin_le_nhds,
          Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht hIoo
        exact le_trans (ht (hBCurve_norm t hIoo)) hobj0.le
      have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < alphaFairRealObj 0 h F σSq (BCurve t) := by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
        have hinner_t : ⟪effectiveChannelVec F (h k), BCurve t k⟫_ℂ =
            ((t * Real.sqrt P_T * ‖effectiveChannelVec F (h k)‖ : ℝ) : ℂ) := by
          simp only [BCurve, U, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
            inner_add_right, ← Complex.coe_smul, inner_smul_right, hinner0 k, mul_zero,
            zero_add, inner_self_eq_norm_sq_to_K]
          have hr : t * (Real.sqrt P_T / ‖effectiveChannelVec F (h k)‖) *
              ‖effectiveChannelVec F (h k)‖ ^ 2 =
              t * Real.sqrt P_T * ‖effectiveChannelVec F (h k)‖ := by
            field_simp [hk_pos.ne']
          have hcast : ((t * (Real.sqrt P_T / ‖effectiveChannelVec F (h k)‖) *
              ‖effectiveChannelVec F (h k)‖ ^ 2 : ℝ) : ℂ) =
              ((t * Real.sqrt P_T * ‖effectiveChannelVec F (h k)‖ : ℝ) : ℂ) :=
            congrArg ((↑) : ℝ → ℂ) hr
          simpa [Complex.ofReal_mul, Complex.ofReal_div, mul_assoc] using hcast
        have hsinr_tk : 0 < sinr h F (BCurve t) σSq k := by
          rw [sinr_eq_div_sinrDenom]
          refine div_pos (sq_pos_of_pos ?_) (sinrDenom_pos h F (BCurve t) hσ k)
          rw [hinner_t, Complex.norm_real, Real.norm_of_nonneg
            (mul_nonneg (mul_nonneg ht.1.le (Real.sqrt_nonneg P_T)) hk_pos.le)]
          exact mul_pos (mul_pos ht.1 (Real.sqrt_pos.2 hP)) hk_pos
        have hr_tk : 0 < ueRate h F (BCurve t) σSq k :=
          ueRate_pos_of_sinr_pos h F (BCurve t) hsinr_tk
        rw [alphaFairRealObj_def]
        have hnonneg : ∀ u : Fin K, 0 ≤ alphaUtilityReal 0 (ueRate h F (BCurve t) σSq u) :=
          fun u ↦ by rw [alphaUtilityReal_zero_param]; exact ueRate_nonneg h F (BCurve t) hσ.le u
        exact Finset.sum_pos' (fun u _ ↦ hnonneg u)
          ⟨k, Finset.mem_univ k, by rwa [alphaUtilityReal_zero_param]⟩
      obtain ⟨t, ht_le, ht_pos⟩ := (hev_le.and hev_pos).exists
      exact absurd ht_pos (not_lt.2 ht_le)
    · obtain ⟨k, _⟩ := hchan
      exact ⟨k, hS k⟩
  refine ⟨hsinr_pos, ?_⟩
  rcases lt_or_eq_of_le hB with hlt | heq
  · have hopen : IsOpen {B : Fin K → EuclideanSpace ℂ (Fin N_RF) | bbNormSq B < P_T} :=
      isOpen_lt continuous_bbNormSq continuous_const
    have hnhds : {B : Fin K → EuclideanSpace ℂ (Fin N_RF) | bbNormSq B ≤ P_T} ∈ 𝓝 BStar :=
      Filter.mem_of_superset (hopen.mem_nhds hlt) fun _ (hx : bbNormSq _ < P_T) ↦ hx.le
    have hloc : IsLocalMax (alphaFairRealObj α h F σSq) BStar := by
      rwa [IsLocalMaxOn, IsMaxFilter, nhdsWithin_eq_nhds.2 hnhds] at hmax
    have hL0 := hloc.hasFDerivAt_eq_zero (hasFDerivAt_alphaFairRealObj α h F BStar hσ hpos)
    have hgrad0 : alphaFairGradVec h F BStar σSq α = (0 : ℝ) • BStar := by
      refine eq_of_forall_bbRealInner_eq fun V ↦ ?_
      have hLV := DFunLike.congr_fun hL0 V
      simp only [smul_apply, smul_eq_mul, bbRealInnerCLM_apply, zero_apply] at hLV
      rw [zero_smul, bbRealInner_zero_left]
      linarith
    have hcancel := double_sum_cancellation h F hσ hgrad0
    obtain ⟨k0, hk0⟩ := hsinr_pos
    have hw_pos : 0 < kktInterfWeight h F BStar σSq α k0 * σSq :=
      mul_pos ((kktInterfWeight_pos_iff h F BStar α hσ hpos k0).2 hk0) hσ
    have hw_nonneg : ∀ u : Fin K, 0 ≤ kktInterfWeight h F BStar σSq α u * σSq := fun u ↦
      mul_nonneg (kktInterfWeight_nonneg h F BStar α hσ.le u) hσ.le
    have hsum_pos : 0 < ∑ k : Fin K, kktInterfWeight h F BStar σSq α k * σSq :=
      Finset.sum_pos' (fun u _ ↦ hw_nonneg u) ⟨k0, Finset.mem_univ k0, hw_pos⟩
    linarith [hcancel]
  · exact heq

/-- Complete KKT characterization for local maximizers of `alphaFairRealObj` on the power ball
`{B | bbNormSq B ≤ P_T}`: establishes strict positivity of the Lagrange multiplier `lam`,
tightness of the power budget `bbNormSq BStar = P_T`, dual parameters `β u ≥ 0` summing to `P_T`,
and the normalized rank-1 matrix equation. -/
theorem alphaFair_ball_localMax_kkt {M N_RF K : ℕ} {α σSq P_T : ℝ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (hσ : 0 < σSq) (hP : 0 < P_T)
    {BStar : Fin K → EuclideanSpace ℂ (Fin N_RF)} (hB : bbNormSq BStar ≤ P_T)
    (hpos : α = 0 ∨ ∀ u, 0 < sinr h F BStar σSq u)
    (hchan : ∃ k : Fin K, effectiveChannelVec F (h k) ≠ 0)
    (hmax : IsLocalMaxOn (alphaFairRealObj α h F σSq) {B | bbNormSq B ≤ P_T} BStar) :
    ∃ lam : ℝ, 0 < lam ∧ bbNormSq BStar = P_T ∧
      let β : Fin K → ℝ := fun u ↦ σSq * kktInterfWeight h F BStar σSq α u / lam
      (∀ u, 0 ≤ β u) ∧ (∑ u : Fin K, β u = P_T) ∧
        ∀ k : Fin K,
          0 < (kktSignalWeight h F BStar σSq α k + kktInterfWeight h F BStar σSq α k) / lam ∧
            kktDualMatrix h F σSq β *ᵥ WithLp.ofLp (BStar k) =
              ((((kktSignalWeight h F BStar σSq α k +
                  kktInterfWeight h F BStar σSq α k) / lam : ℝ) : ℂ) *
                ⟪effectiveChannelVec F (h k), BStar k⟫_ℂ) •
                WithLp.ofLp (effectiveChannelVec F (h k)) := by
  obtain ⟨hsinr, hnorm⟩ :=
    exists_sinr_pos_and_bbNormSq_eq_of_isLocalMaxOn h F hσ hP hB hpos hchan hmax
  obtain ⟨lam, hlam, hgrad⟩ :=
    alphaFairGradVec_eq_smul_of_isLocalMaxOn h F hσ hP hB hpos hmax
  obtain ⟨hlam_pos, _, hβ_nonneg, hβ_sum, hrank⟩ :=
    kkt_multiplier_pos_and_beta_eq h F hσ hlam hpos hsinr hgrad
  refine ⟨lam, hlam_pos, hnorm, hβ_nonneg, hnorm ▸ hβ_sum, fun k ↦ ?_⟩
  have hs_pos := kktSignalWeight_pos h F BStar α hσ hpos k
  have hw_nonneg := kktInterfWeight_nonneg h F BStar α hσ.le k
  exact ⟨div_pos (add_pos_of_pos_of_nonneg hs_pos hw_nonneg) hlam_pos, hrank k⟩

/-- Specialization of `alphaFair_ball_localMax_kkt` to local maximizers of the extended-real
objective `hpAlphaFairObj`. -/
theorem alphaFair_hp_ball_localMax_kkt {M N_RF K : ℕ} {α σSq P_T : ℝ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (hσ : 0 < σSq) (hP : 0 < P_T)
    {BStar : Fin K → EuclideanSpace ℂ (Fin N_RF)} (hB : bbNormSq BStar ≤ P_T)
    (hpos : α = 0 ∨ ∀ u, 0 < sinr h F BStar σSq u)
    (hchan : ∃ k : Fin K, effectiveChannelVec F (h k) ≠ 0)
    (hmax : IsLocalMaxOn (fun B' ↦ hpAlphaFairObj α h F B' σSq)
      {B | bbNormSq B ≤ P_T} BStar) :
    ∃ lam : ℝ, 0 < lam ∧ bbNormSq BStar = P_T ∧
      let β : Fin K → ℝ := fun u ↦ σSq * kktInterfWeight h F BStar σSq α u / lam
      (∀ u, 0 ≤ β u) ∧ (∑ u : Fin K, β u = P_T) ∧
        ∀ k : Fin K,
          0 < (kktSignalWeight h F BStar σSq α k + kktInterfWeight h F BStar σSq α k) / lam ∧
            kktDualMatrix h F σSq β *ᵥ WithLp.ofLp (BStar k) =
              ((((kktSignalWeight h F BStar σSq α k +
                  kktInterfWeight h F BStar σSq α k) / lam : ℝ) : ℂ) *
                ⟪effectiveChannelVec F (h k), BStar k⟫_ℂ) •
                WithLp.ofLp (effectiveChannelVec F (h k)) :=
  alphaFair_ball_localMax_kkt h F hσ hP hB hpos hchan
    (isLocalMaxOn_alphaFairRealObj_of_hpAlphaFairObj α h F hσ hpos hmax)

end KKTStationarity

/-! ### Erratum counterexample for Appendix A (`\eqref{eq_Lagrangian_1}`) -/

section ErratumWitness

/-- **Appendix A `\eqref{eq_Lagrangian_1}` counterexample**: for `M = N_RF = K = 2`, `F = 1`
(semi-unitary), orthonormal channels `h 0 = ![1, 0]`, `h 1 = ![0, 1]`, `σ^2 = 1`, `α = 0`, and
`B = (![1, 1], ![0, 1])`, all SINRs are strictly positive and `alphaFairGradVec` has a nonzero
component along `A_1 *ᵥ b_0 = ![0, 1]` orthogonal to `A_0 *ᵥ b_0 = ![1, 0]`, refuting the claim
in `\eqref{eq_Lagrangian_1}` that `\partial \mathcal{L}_1 / \partial \mathbf{b}_k` is a scalar
multiple of `\mathbf{A}_k \mathbf{b}_k`. -/
theorem appendixA_eq_Lagrangian_1_counterexample :
    let h : Fin 2 → Fin 2 → ℂ := fun k i ↦ if k = i then 1 else 0
    let F : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      fun k ↦ if k = 0 then WithLp.toLp 2 ![1, 1] else WithLp.toLp 2 ![0, 1]
    let V : Fin 2 → EuclideanSpace ℂ (Fin 2) := Pi.single 0 (WithLp.toLp 2 ![0, 1])
    Fᴴ * F = 1 ∧ (∀ k : Fin 2, 0 < sinr h F B 1 k) ∧ bbNormSq B = 3 ∧
      HasFDerivAt (alphaFairRealObj 0 h F 1)
        ((2 : ℝ) • bbRealInnerCLM (alphaFairGradVec h F B 1 0)) B ∧
      ((2 : ℝ) • bbRealInnerCLM (alphaFairGradVec h F B 1 0)) V = -(3 * Real.log 2)⁻¹ ∧
      ((2 : ℝ) • bbRealInnerCLM (alphaFairGradVec h F B 1 0)) V < 0 ∧
      ⟪WithLp.toLp 2 (gramChannelMatrix F (h 0) *ᵥ WithLp.ofLp (B 0)), V 0⟫_ℂ = 0 ∧
      (∀ c : ℂ, alphaFairGradVec h F B 1 0 0 ≠
        c • WithLp.toLp 2 (gramChannelMatrix F (h 0) *ᵥ WithLp.ofLp (B 0))) := by
  extract_lets h F B V
  have hF : Fᴴ * F = 1 := by simp [F]
  have heff0 : effectiveChannelVec F (h 0) = WithLp.toLp 2 ![1, 0] := by
    ext i
    fin_cases i <;> simp [effectiveChannelVec_apply, F, h, Matrix.mulVec, dotProduct]
  have heff1 : effectiveChannelVec F (h 1) = WithLp.toLp 2 ![0, 1] := by
    ext i
    fin_cases i <;> simp [effectiveChannelVec_apply, F, h, Matrix.mulVec, dotProduct]
  have hin00 : ⟪effectiveChannelVec F (h 0), B 0⟫_ℂ = 1 := by
    rw [heff0, EuclideanSpace.inner_eq_star_dotProduct]
    simp [B, dotProduct, Fin.sum_univ_two]
  have hin01 : ⟪effectiveChannelVec F (h 0), B 1⟫_ℂ = 0 := by
    rw [heff0, EuclideanSpace.inner_eq_star_dotProduct]
    simp [B, dotProduct, Fin.sum_univ_two]
  have hin10 : ⟪effectiveChannelVec F (h 1), B 0⟫_ℂ = 1 := by
    rw [heff1, EuclideanSpace.inner_eq_star_dotProduct]
    simp [B, dotProduct, Fin.sum_univ_two]
  have hin11 : ⟪effectiveChannelVec F (h 1), B 1⟫_ℂ = 1 := by
    rw [heff1, EuclideanSpace.inner_eq_star_dotProduct]
    simp [B, dotProduct, Fin.sum_univ_two]
  have hD0 : sinrDenom h F B 1 0 = 1 := by
    rw [sinrDenom_def]
    have her : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    rw [her, Finset.sum_singleton, hin01]
    norm_num
  have hD1 : sinrDenom h F B 1 1 = 2 := by
    rw [sinrDenom_def]
    have her : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
    rw [her, Finset.sum_singleton, hin10]
    norm_num
  have hS0 : sinr h F B 1 0 = 1 := by
    rw [sinr_eq_div_sinrDenom, hD0, hin00]
    norm_num
  have hS1 : sinr h F B 1 1 = 1 / 2 := by
    rw [sinr_eq_div_sinrDenom, hD1, hin11]
    norm_num
  have hS_pos : ∀ k : Fin 2, 0 < sinr h F B 1 k := fun k ↦ by
    fin_cases k
    · simp [hS0]
    · simp [hS1]
  have hnorm : bbNormSq B = 3 := by
    rw [bbNormSq_def, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [B, Fin.sum_univ_two]
    norm_num
  have hderiv : HasFDerivAt (alphaFairRealObj 0 h F 1)
      ((2 : ℝ) • bbRealInnerCLM (alphaFairGradVec h F B 1 0)) B :=
    hasFDerivAt_alphaFairRealObj 0 h F B zero_lt_one (Or.inl rfl)
  have hw1 : kktInterfWeight h F B 1 0 1 = (6 * Real.log 2)⁻¹ := by
    rw [kktInterfWeight_def, neg_zero, Real.rpow_zero, hS1, hD1]
    field_simp
    ring
  have hs0 : kktSignalWeight h F B 1 0 0 = (2 * Real.log 2)⁻¹ := by
    rw [kktSignalWeight_def, neg_zero, Real.rpow_zero, hS0, hD0]
    ring
  have hA0 : WithLp.toLp 2 (gramChannelMatrix F (h 0) *ᵥ WithLp.ofLp (B 0)) =
      WithLp.toLp 2 ![1, 0] := by
    rw [gramChannelMatrix_mulVec_eq, hin00, one_smul, heff0]
  have hA1 : WithLp.toLp 2 (gramChannelMatrix F (h 1) *ᵥ WithLp.ofLp (B 0)) =
      WithLp.toLp 2 ![0, 1] := by
    rw [gramChannelMatrix_mulVec_eq, hin10, one_smul, heff1]
  have hgrad0 : alphaFairGradVec h F B 1 0 0 =
      WithLp.toLp 2 ![((2 * Real.log 2 : ℝ)⁻¹ : ℂ), -((6 * Real.log 2 : ℝ)⁻¹ : ℂ)] := by
    have hA0' : gramChannelMatrix F (h 0) *ᵥ WithLp.ofLp (B 0) = ![1, 0] :=
      congrArg WithLp.ofLp hA0
    have hA1' : gramChannelMatrix F (h 1) *ᵥ WithLp.ofLp (B 0) = ![0, 1] :=
      congrArg WithLp.ofLp hA1
    rw [alphaFairGradVec_eq_erase]
    have her : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    rw [her, Finset.sum_singleton, hs0, hw1, hA0', hA1']
    ext i
    fin_cases i <;>
      simp [Complex.ofReal_inv, Complex.ofReal_mul]
  have hdir : ((2 : ℝ) • bbRealInnerCLM (alphaFairGradVec h F B 1 0)) V =
      -(3 * Real.log 2)⁻¹ := by
    rw [smul_apply, smul_eq_mul, bbRealInnerCLM_apply, bbRealInner_symm,
      bbRealInner_single_left, hgrad0]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_zero, mul_zero, star_one,
      mul_one, zero_add, Complex.neg_re, ← Complex.ofReal_inv, Complex.ofReal_re]
    ring
  have hdir_neg : ((2 : ℝ) • bbRealInnerCLM (alphaFairGradVec h F B 1 0)) V < 0 := by
    rw [hdir, neg_lt_zero, inv_pos]
    exact mul_pos (by norm_num) (Real.log_pos one_lt_two)
  have horth : ⟪WithLp.toLp 2 (gramChannelMatrix F (h 0) *ᵥ WithLp.ofLp (B 0)), V 0⟫_ℂ = 0 := by
    rw [hA0]
    simp [V, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  refine ⟨hF, hS_pos, hnorm, hderiv, hdir, hdir_neg, horth, fun c hc ↦ ?_⟩
  have hc1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hc
  rw [hgrad0, hA0] at hc1
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
    mul_zero] at hc1
  have hreal := congrArg Complex.re hc1
  simp only [Complex.neg_re, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.zero_re] at hreal
  have hpos : 0 < (6 * Real.log 2)⁻¹ :=
    inv_pos.2 (mul_pos (by norm_num) (Real.log_pos one_lt_two))
  linarith

end ErratumWitness

end Papers.arxiv_2207_08588
