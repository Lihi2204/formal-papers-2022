module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Bavaud, "Exact first moments of
   the RV coefficient by invariant orthogonal integration", arXiv:2210.00639,
   https://arxiv.org/abs/2210.00639. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00639.WeightedMDS
public import Papers.arxiv_2210_00639.InvariantIntegration

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Order Moments of the Weighted CV and RV Coefficients

This module derives the exact first and second moments (uncentered and centered) of the rotated
CV coefficient under invariant orthogonal integration, together with the low-order orthogonal
monomial integrals and overlap expectations, proved in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2210_00639.sum_orthHaarIntegral_pair_left`,
  `Papers.arxiv_2210_00639.sum_orthHaarIntegral_pair_right`: orthogonal row/column pair
  contraction identities for Haar monomial integrals.
- `Papers.arxiv_2210_00639.joint_orthogonality_dot`,
  `Papers.arxiv_2210_00639.joint_orthogonality_contract_one`,
  `Papers.arxiv_2210_00639.joint_orthogonality_contract_two`: joint-orthogonality contraction
  identities for one and two index pairs.
- `Papers.arxiv_2210_00639.orthHaarIntegral_two_same`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_two_eq`,
  `Papers.arxiv_2210_00639.integral_overlapMatrixRot`,
  `Papers.arxiv_2210_00639.cvMoment_one`: first-order orthogonal coefficients, expected overlap,
  and first moment of `cvCoeffRot`.
- `Papers.arxiv_2210_00639.kappa2`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_four_E`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_four_F_lower`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_four_F_upper`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_four_G`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_four_H`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_four_same_upper`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_four_pair_upper_of_ne`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_four_pair_upper`,
  `Papers.arxiv_2210_00639.integral_mul_overlapMatrixRot`,
  `Papers.arxiv_2210_00639.cvCoeffRotCentered`,
  `Papers.arxiv_2210_00639.cvCenteredMoment`,
  `Papers.arxiv_2210_00639.cvMoment_two`,
  `Papers.arxiv_2210_00639.cvCenteredMoment_two`: second-order orthogonal coefficients, second
  overlap expectation, and second uncentered and centered moments.

## Source correspondence

- `ArXivVersionFirstRvMomentsFB.tex`:
  - Section 3.3 (, Lemma 2 / , Eq. (26) /
    , lines 436--448):
    `sum_orthHaarIntegral_pair_left`, `sum_orthHaarIntegral_pair_right`.
  - Section 3.4 (, lines 453--517, Eqs. (27)--(33) /  through
    ) and Section 3.1 (Theorem 1 parts 1--2, Eqs. (6)--(7) /
    , ):
    `orthHaarIntegral_two_same`, `orthHaarIntegral_two_eq`, `integral_overlapMatrixRot`,
    `cvMoment_one`, `kappa2`, `orthHaarIntegral_four_E`, `orthHaarIntegral_four_F_lower`,
    `orthHaarIntegral_four_F_upper`, `orthHaarIntegral_four_G`, `orthHaarIntegral_four_H`,
    `orthHaarIntegral_four_same_upper`, `orthHaarIntegral_four_pair_upper_of_ne`,
    `orthHaarIntegral_four_pair_upper`, `integral_mul_overlapMatrixRot`, `cvMoment_two`,
    `cvCenteredMoment_two`.
  - Section 3.6 (, Lemma 6 / , lines 731--746):
    `cvCoeffRotCentered_eq_centered_eigenvalues`, `cvCenteredMoment_eq_cvMoment_centered`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix

namespace Papers.arxiv_2210_00639

/-! ### 1. Orthogonal Pair Contraction -/

section PairContraction

private lemma continuous_orthTail (d k : ℕ) (e ε : Fin k → Fin d) :
    Continuous fun T : Matrix.orthogonalGroup (Fin d) ℝ ↦
      ∏ r : Fin k, (T : Matrix (Fin d) (Fin d) ℝ) (e r) (ε r) :=
  continuous_finsetProd _ fun r _ ↦
    (continuous_apply (ε r)).comp ((continuous_apply (e r)).comp continuous_subtype_val)

private lemma integrable_orthTail (d k : ℕ) (e ε : Fin k → Fin d) :
    MeasureTheory.Integrable
      (fun T : Matrix.orthogonalGroup (Fin d) ℝ ↦
        ∏ r : Fin k, (T : Matrix (Fin d) (Fin d) ℝ) (e r) (ε r))
      (MeasureTheory.orthogonalHaarProbMeasure d) :=
  (continuous_orthTail d k e ε).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Summation over a repeated lower index pair in an orthogonal monomial integral contracts
against the corresponding upper indices via a Kronecker delta:
$\sum_{a=1}^d \mathcal{I}_{aa\mathbf{e}}^{\alpha\beta\bm{\varepsilon}} =
\delta_{\alpha\beta} \mathcal{I}_{\mathbf{e}}^{\bm{\varepsilon}}$. -/
theorem sum_orthHaarIntegral_pair_left (d k : ℕ) (α β : Fin d) (e ε : Fin k → Fin d) :
    ∑ a : Fin d,
      orthHaarIntegral d (k + 2)
        (Fin.cases a (Fin.cases a e)) (Fin.cases α (Fin.cases β ε)) =
      (if α = β then (1 : ℝ) else 0) * orthHaarIntegral d k e ε := by
  have hint : ∀ a : Fin d,
      MeasureTheory.Integrable
        (fun T : Matrix.orthogonalGroup (Fin d) ℝ ↦
          ∏ r : Fin (k + 2),
            T.1 (Fin.cases a (Fin.cases a e) r) (Fin.cases α (Fin.cases β ε) r))
        (MeasureTheory.orthogonalHaarProbMeasure d) := fun a ↦
    (continuous_orthTail d (k + 2) _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [orthHaarIntegral_def]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦ hint a]
  have hpt : ∀ T : Matrix.orthogonalGroup (Fin d) ℝ,
      (∑ a : Fin d, ∏ r : Fin (k + 2),
        T.1 (Fin.cases a (Fin.cases a e) r) (Fin.cases α (Fin.cases β ε) r)) =
      (if α = β then (1 : ℝ) else 0) * ∏ r : Fin k, T.1 (e r) (ε r) := by
    intro T
    have hprod : ∀ a : Fin d,
        (∏ r : Fin (k + 2),
          T.1 (Fin.cases a (Fin.cases a e) r) (Fin.cases α (Fin.cases β ε) r)) =
        (T.1 a α * T.1 a β) * ∏ r : Fin k, T.1 (e r) (ε r) := fun a ↦ by
      simp only [Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ, mul_assoc]
    simp_rw [hprod, ← Finset.sum_mul]
    have hTtT : (∑ a : Fin d, T.1 a α * T.1 a β) = if α = β then (1 : ℝ) else 0 := by
      have h1 : T.1ᵀ * T.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp T.2
      have h2 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M α β) h1
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h2
    rw [hTtT]
  simp_rw [hpt, MeasureTheory.integral_const_mul]

/-- Summation over a repeated upper index pair in an orthogonal monomial integral contracts
against the corresponding lower indices via a Kronecker delta:
$\sum_{\alpha=1}^d \mathcal{I}_{ab\mathbf{e}}^{\alpha\alpha\bm{\varepsilon}} =
\delta_{ab} \mathcal{I}_{\mathbf{e}}^{\bm{\varepsilon}}$. -/
theorem sum_orthHaarIntegral_pair_right (d k : ℕ) (a b : Fin d) (e ε : Fin k → Fin d) :
    ∑ α : Fin d,
      orthHaarIntegral d (k + 2)
        (Fin.cases a (Fin.cases b e)) (Fin.cases α (Fin.cases α ε)) =
      (if a = b then (1 : ℝ) else 0) * orthHaarIntegral d k e ε := by
  have h1 : ∀ α : Fin d,
      orthHaarIntegral d (k + 2)
        (Fin.cases a (Fin.cases b e)) (Fin.cases α (Fin.cases α ε)) =
      orthHaarIntegral d (k + 2)
        (Fin.cases α (Fin.cases α ε)) (Fin.cases a (Fin.cases b e)) :=
    fun α ↦ orthHaarIntegral_symm _ _
  simp_rw [h1, sum_orthHaarIntegral_pair_left, orthHaarIntegral_symm ε e]

end PairContraction

/-! ### 2. Joint-Orthogonality Contraction Helpers -/

section ContractionHelpers

private noncomputable def frameInner {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (a β : Fin m) : ℝ :=
  ∑ i : Fin n, U i a * V i β

private lemma frameInner_mul_eq {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (a b β δ : Fin m) :
    (∑ i : Fin n, ∑ j : Fin n, U i a * U j b * V i β * V j δ) =
      frameInner U V a β * frameInner U V b δ := by
  rw [frameInner, frameInner, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Single-pair contraction under joint orthogonality `Vᵀ * U * Uᵀ * V = 1`:
$\sum_{a=1}^m (\sum_i U_{ia} V_{i\beta}) (\sum_j U_{ja} V_{j\delta}) = \delta_{\beta\delta}$. -/
theorem joint_orthogonality_dot {n m : ℕ} {U V : Matrix (Fin n) (Fin m) ℝ}
    (hjoint : Vᵀ * U * Uᵀ * V = 1) (β δ : Fin m) :
    (∑ a : Fin m, (∑ i : Fin n, U i a * V i β) * (∑ j : Fin n, U j a * V j δ)) =
      if β = δ then 1 else 0 := by
  have h1 : ((Vᵀ * U) * (Uᵀ * V)) β δ = (1 : Matrix (Fin m) (Fin m) ℝ) β δ := by
    rw [← Matrix.mul_assoc, hjoint]
  rw [Matrix.mul_apply, Matrix.one_apply] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma contract_pair_sum {n m : ℕ} {U V : Matrix (Fin n) (Fin m) ℝ}
    (hjoint : Vᵀ * U * Uᵀ * V = 1) (β δ : Fin m) :
    (∑ a : Fin m, ∑ b : Fin m,
      (if a = b then (1 : ℝ) else 0) * (frameInner U V a β * frameInner U V b δ)) =
      if β = δ then 1 else 0 := by
  have hinner : ∀ a : Fin m,
      (∑ b : Fin m, (if a = b then (1 : ℝ) else 0) *
        (frameInner U V a β * frameInner U V b δ)) =
      frameInner U V a β * frameInner U V a δ := fun a ↦ by
    have hterm : ∀ b : Fin m,
        (if a = b then (1 : ℝ) else 0) * (frameInner U V a β * frameInner U V b δ) =
        if b = a then frameInner U V a β * frameInner U V b δ else 0 := fun b ↦ by
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := Ne.symm hab
        simp [hab, hba]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hinner]
  exact joint_orthogonality_dot hjoint β δ

/-- One-pair overlap contraction under joint orthogonality `Vᵀ * U * Uᵀ * V = 1`. -/
theorem joint_orthogonality_contract_one {n m : ℕ} {U V : Matrix (Fin n) (Fin m) ℝ}
    (hjoint : Vᵀ * U * Uᵀ * V = 1) (β : Fin m) :
    (∑ a : Fin m, ∑ b : Fin m,
      (if a = b then (1 : ℝ) else 0) *
        (∑ i : Fin n, ∑ j : Fin n, U i a * U j b * V i β * V j β)) = 1 := by
  simp_rw [frameInner_mul_eq]
  rw [contract_pair_sum hjoint β β]
  simp

private lemma contract_four_ab_cd {n m : ℕ} {U V : Matrix (Fin n) (Fin m) ℝ}
    (hjoint : Vᵀ * U * Uᵀ * V = 1) (β δ : Fin m) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (if a = b ∧ c = d then (1 : ℝ) else 0) *
        (frameInner U V a β * frameInner U V b β * frameInner U V c δ * frameInner U V d δ)) =
      1 := by
  have hsplit : ∀ a b c d : Fin m,
      (if a = b ∧ c = d then (1 : ℝ) else 0) *
        (frameInner U V a β * frameInner U V b β * frameInner U V c δ * frameInner U V d δ) =
      ((if a = b then (1 : ℝ) else 0) * (frameInner U V a β * frameInner U V b β)) *
        ((if c = d then (1 : ℝ) else 0) * (frameInner U V c δ * frameInner U V d δ)) := by
    intro a b c d
    by_cases hab : a = b <;> by_cases hcd : c = d <;> simp [hab, hcd, mul_assoc]
  simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, contract_pair_sum hjoint]
  simp

private lemma contract_four_ac_bd {n m : ℕ} {U V : Matrix (Fin n) (Fin m) ℝ}
    (hjoint : Vᵀ * U * Uᵀ * V = 1) (β δ : Fin m) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (if a = c ∧ b = d then (1 : ℝ) else 0) *
        (frameInner U V a β * frameInner U V b β * frameInner U V c δ * frameInner U V d δ)) =
      if β = δ then 1 else 0 := by
  have hsplit : ∀ a b c d : Fin m,
      (if a = c ∧ b = d then (1 : ℝ) else 0) *
        (frameInner U V a β * frameInner U V b β * frameInner U V c δ * frameInner U V d δ) =
      ((if a = c then (1 : ℝ) else 0) * (frameInner U V a β * frameInner U V c δ)) *
        ((if b = d then (1 : ℝ) else 0) * (frameInner U V b β * frameInner U V d δ)) := by
    intro a b c d
    by_cases hac : a = c <;> by_cases hbd : b = d <;> simp [hac, hbd]; ring
  simp_rw [hsplit]
  have hswap : (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        ((if a = c then (1 : ℝ) else 0) * (frameInner U V a β * frameInner U V c δ)) *
          ((if b = d then (1 : ℝ) else 0) * (frameInner U V b β * frameInner U V d δ))) =
      (∑ a : Fin m, ∑ c : Fin m,
        (if a = c then (1 : ℝ) else 0) * (frameInner U V a β * frameInner U V c δ)) *
      (∑ b : Fin m, ∑ d : Fin m,
        (if b = d then (1 : ℝ) else 0) * (frameInner U V b β * frameInner U V d δ)) := by
    have h1 : ∀ a b : Fin m,
        (∑ c : Fin m, ∑ d : Fin m,
          ((if a = c then (1 : ℝ) else 0) * (frameInner U V a β * frameInner U V c δ)) *
            ((if b = d then (1 : ℝ) else 0) * (frameInner U V b β * frameInner U V d δ))) =
        (∑ c : Fin m, (if a = c then (1 : ℝ) else 0) * (frameInner U V a β * frameInner U V c δ)) *
          (∑ d : Fin m,
            (if b = d then (1 : ℝ) else 0) * (frameInner U V b β * frameInner U V d δ)) :=
      fun a b ↦ by
        have h0 : ∀ c : Fin m,
            (∑ d : Fin m,
              ((if a = c then (1 : ℝ) else 0) * (frameInner U V a β * frameInner U V c δ)) *
                ((if b = d then (1 : ℝ) else 0) *
                  (frameInner U V b β * frameInner U V d δ))) =
            ((if a = c then (1 : ℝ) else 0) * (frameInner U V a β * frameInner U V c δ)) *
              ∑ d : Fin m, (if b = d then (1 : ℝ) else 0) *
                (frameInner U V b β * frameInner U V d δ) :=
          fun c ↦ (Finset.mul_sum _ _ _).symm
        rw [Finset.sum_congr rfl fun c _ ↦ h0 c, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ h1 a b]
    have h2 : ∀ a : Fin m,
        (∑ b : Fin m,
          (∑ c : Fin m,
            (if a = c then (1 : ℝ) else 0) * (frameInner U V a β * frameInner U V c δ)) *
            (∑ d : Fin m,
              (if b = d then (1 : ℝ) else 0) * (frameInner U V b β * frameInner U V d δ))) =
        (∑ c : Fin m,
          (if a = c then (1 : ℝ) else 0) * (frameInner U V a β * frameInner U V c δ)) *
          ∑ b : Fin m, ∑ d : Fin m,
            (if b = d then (1 : ℝ) else 0) * (frameInner U V b β * frameInner U V d δ) :=
      fun a ↦ (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl fun a _ ↦ h2 a, ← Finset.sum_mul]
  rw [hswap, contract_pair_sum hjoint β δ]
  by_cases hβδ : β = δ <;> simp [hβδ]

private lemma contract_four_ad_bc {n m : ℕ} {U V : Matrix (Fin n) (Fin m) ℝ}
    (hjoint : Vᵀ * U * Uᵀ * V = 1) (β δ : Fin m) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (if a = d ∧ b = c then (1 : ℝ) else 0) *
        (frameInner U V a β * frameInner U V b β * frameInner U V c δ * frameInner U V d δ)) =
      if β = δ then 1 else 0 := by
  have hswap : (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        (if a = d ∧ b = c then (1 : ℝ) else 0) *
          (frameInner U V a β * frameInner U V b β * frameInner U V c δ * frameInner U V d δ)) =
      (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        (if a = c ∧ b = d then (1 : ℝ) else 0) *
          (frameInner U V a β * frameInner U V b β * frameInner U V c δ * frameInner U V d δ)) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    ring_nf
  rw [hswap, contract_four_ac_bd hjoint β δ]

/-- Two-pair overlap contraction under joint orthogonality `Vᵀ * U * Uᵀ * V = 1`. -/
theorem joint_orthogonality_contract_two {n m : ℕ} {U V : Matrix (Fin n) (Fin m) ℝ}
    (hjoint : Vᵀ * U * Uᵀ * V = 1) (β δ : Fin m) (c₁ c₂ : ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (c₁ * (if a = b ∧ c = d then (1 : ℝ) else 0) +
       c₂ * ((if a = c ∧ b = d then (1 : ℝ) else 0) +
         (if a = d ∧ b = c then (1 : ℝ) else 0))) *
        ((∑ i : Fin n, ∑ j : Fin n, U i a * U j b * V i β * V j β) *
         (∑ i : Fin n, ∑ j : Fin n, U i c * U j d * V i δ * V j δ))) =
      c₁ + 2 * c₂ * (if β = δ then (1 : ℝ) else 0) := by
  have hprod : ∀ a b c d : Fin m,
      (c₁ * (if a = b ∧ c = d then (1 : ℝ) else 0) +
       c₂ * ((if a = c ∧ b = d then (1 : ℝ) else 0) +
         (if a = d ∧ b = c then (1 : ℝ) else 0))) *
        ((∑ i : Fin n, ∑ j : Fin n, U i a * U j b * V i β * V j β) *
         (∑ i : Fin n, ∑ j : Fin n, U i c * U j d * V i δ * V j δ)) =
      c₁ * ((if a = b ∧ c = d then (1 : ℝ) else 0) *
        (frameInner U V a β * frameInner U V b β * frameInner U V c δ * frameInner U V d δ)) +
      c₂ * ((if a = c ∧ b = d then (1 : ℝ) else 0) *
        (frameInner U V a β * frameInner U V b β * frameInner U V c δ * frameInner U V d δ)) +
      c₂ * ((if a = d ∧ b = c then (1 : ℝ) else 0) *
        (frameInner U V a β * frameInner U V b β * frameInner U V c δ * frameInner U V d δ)) := by
    intro a b c d
    rw [frameInner_mul_eq U V a b β β, frameInner_mul_eq U V c d δ δ]
    ring
  simp_rw [hprod, Finset.sum_add_distrib, ← Finset.mul_sum,
    contract_four_ab_cd hjoint β δ, contract_four_ac_bd hjoint β δ,
    contract_four_ad_bc hjoint β δ]
  ring

private lemma contract_six_generic {n m : ℕ} {U V : Matrix (Fin n) (Fin m) ℝ}
    (hjoint : Vᵀ * U * Uᵀ * V = 1) (u₁ v₁ u₂ v₂ u₃ v₃ : Fin m) :
    (∑ x₁ : Fin m, ∑ y₁ : Fin m, ∑ x₂ : Fin m, ∑ y₂ : Fin m, ∑ x₃ : Fin m, ∑ y₃ : Fin m,
      (if x₁ = y₁ ∧ x₂ = y₂ ∧ x₃ = y₃ then (1 : ℝ) else 0) *
        ((frameInner U V x₁ u₁ * frameInner U V y₁ v₁) *
         (frameInner U V x₂ u₂ * frameInner U V y₂ v₂) *
         (frameInner U V x₃ u₃ * frameInner U V y₃ v₃))) =
      (if u₁ = v₁ then (1 : ℝ) else 0) *
      (if u₂ = v₂ then (1 : ℝ) else 0) *
      (if u₃ = v₃ then (1 : ℝ) else 0) := by
  have h1 : ∀ x₁ y₁ x₂ y₂ x₃ y₃ : Fin m,
      (if x₁ = y₁ ∧ x₂ = y₂ ∧ x₃ = y₃ then (1 : ℝ) else 0) *
        ((frameInner U V x₁ u₁ * frameInner U V y₁ v₁) *
         (frameInner U V x₂ u₂ * frameInner U V y₂ v₂) *
         (frameInner U V x₃ u₃ * frameInner U V y₃ v₃)) =
      ((if x₁ = y₁ then (1 : ℝ) else 0) * (frameInner U V x₁ u₁ * frameInner U V y₁ v₁)) *
      (((if x₂ = y₂ then (1 : ℝ) else 0) * (frameInner U V x₂ u₂ * frameInner U V y₂ v₂)) *
       ((if x₃ = y₃ then (1 : ℝ) else 0) * (frameInner U V x₃ u₃ * frameInner U V y₃ v₃))) := by
    intro x₁ y₁ x₂ y₂ x₃ y₃
    by_cases h12 : x₁ = y₁ <;> by_cases h34 : x₂ = y₂ <;> by_cases h56 : x₃ = y₃ <;>
      simp [h12, h34, h56, mul_assoc]
  simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, contract_pair_sum hjoint]
  ring

end ContractionHelpers

/-! ### 3. First and Second Moments -/

section FirstAndSecondMoments

private lemma cast_sub_one {n : ℕ} (hn : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub hn, Nat.cast_one]

private lemma cast_sub_two {n : ℕ} (hn : 2 ≤ n) : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
  rw [Nat.cast_sub hn]
  norm_num

private lemma cast_sub_three {n : ℕ} (hn : 3 ≤ n) : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
  rw [Nat.cast_sub hn]
  norm_num

private lemma vec2_eq_cases {α : Type*} (x y : α) :
    ![x, y] = Fin.cases x (Fin.cases y Fin.elim0) := by
  ext i
  fin_cases i <;> rfl

private lemma vec4_eq_cases {α : Type*} (w x y z : α) :
    ![w, x, y, z] = Fin.cases w (Fin.cases x (Fin.cases y (Fin.cases z Fin.elim0))) := by
  ext i
  fin_cases i <;> rfl

private lemma vec6_eq_cases {α : Type*} (u v w x y z : α) :
    ![u, v, w, x, y, z] =
      Fin.cases u (Fin.cases v (Fin.cases w (Fin.cases x (Fin.cases y (Fin.cases z Fin.elim0))))) :=
  by
  ext i
  fin_cases i <;> rfl

private lemma orthHaarIntegral_zero (d : ℕ) :
    orthHaarIntegral d 0 Fin.elim0 Fin.elim0 = 1 := by
  rw [orthHaarIntegral_def]
  simp

/-- Diagonal second-order orthogonal monomial integral $\mathcal{I}_{aa}^{\alpha\alpha} = d^{-1}$.
-/
theorem orthHaarIntegral_two_same {d : ℕ} (hd : 0 < d) (a α : Fin d) :
    orthHaarIntegral d 2 ![a, a] ![α, α] = (d : ℝ)⁻¹ := by
  have hconst : ∀ x : Fin d,
      orthHaarIntegral d 2 ![x, x] ![α, α] = orthHaarIntegral d 2 ![a, a] ![α, α] := by
    intro x
    have hcomp : Equiv.swap a x ∘ ![a, a] = ![x, x] := by
      ext i
      fin_cases i <;> simp
    rw [← hcomp]
    exact orthHaarIntegral_perm_left (Equiv.swap a x) ![a, a] ![α, α]
  have hsum : ∑ x : Fin d, orthHaarIntegral d 2 ![x, x] ![α, α] = 1 := by
    simp_rw [vec2_eq_cases]
    rw [sum_orthHaarIntegral_pair_left d 0 α α Fin.elim0 Fin.elim0, orthHaarIntegral_zero]
    simp
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  exact eq_inv_of_mul_eq_one_right hsum

/-- General second-order orthogonal monomial integral
$\mathcal{I}_{ab}^{\alpha\beta} = \delta_{ab} \delta_{\alpha\beta} d^{-1}$. -/
theorem orthHaarIntegral_two_eq {d : ℕ} (hd : 0 < d) (a b α β : Fin d) :
    orthHaarIntegral d 2 ![a, b] ![α, β] =
      (if a = b then (1 : ℝ) else 0) * (if α = β then (1 : ℝ) else 0) * (d : ℝ)⁻¹ := by
  by_cases hab : a = b
  · subst hab
    by_cases hαβ : α = β
    · subst hαβ
      simp [orthHaarIntegral_two_same hd a α]
    · have hodd : Odd (Finset.univ.filter fun r : Fin 2 ↦ ![α, β] r = α).card := by
        have hcard : (Finset.univ.filter fun r : Fin 2 ↦ ![α, β] r = α).card = 1 :=
          Finset.card_eq_one.mpr ⟨0, Finset.ext fun r ↦ by
            fin_cases r <;> simp [Ne.symm hαβ]⟩
        rw [hcard]
        exact odd_one
      have h0 : orthHaarIntegral d 2 ![a, a] ![α, β] = 0 :=
        orthHaarIntegral_eq_zero_of_odd_count _ _ (Or.inr ⟨α, hodd⟩)
      simp [hαβ, h0]
  · have hodd : Odd (Finset.univ.filter fun r : Fin 2 ↦ ![a, b] r = a).card := by
      have hcard : (Finset.univ.filter fun r : Fin 2 ↦ ![a, b] r = a).card = 1 :=
        Finset.card_eq_one.mpr ⟨0, Finset.ext fun r ↦ by
          fin_cases r <;> simp [Ne.symm hab]⟩
      rw [hcard]
      exact odd_one
    have h0 : orthHaarIntegral d 2 ![a, b] ![α, β] = 0 :=
      orthHaarIntegral_eq_zero_of_odd_count _ _ (Or.inl ⟨a, hodd⟩)
    simp [hab, h0]

private lemma continuous_orthEntry (d : ℕ) (a α : Fin d) :
    Continuous fun T : Matrix.orthogonalGroup (Fin d) ℝ ↦ T.1 a α :=
  (continuous_apply α).comp ((continuous_apply a).comp continuous_subtype_val)

private lemma integral_sum_univ {d : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → Matrix.orthogonalGroup (Fin d) ℝ → ℝ)
    (hf : ∀ x, Continuous (f x)) :
    (∫ T : Matrix.orthogonalGroup (Fin d) ℝ,
      ∑ x : ι, f x T ∂MeasureTheory.orthogonalHaarProbMeasure d) =
    ∑ x : ι, ∫ T : Matrix.orthogonalGroup (Fin d) ℝ,
      f x T ∂MeasureTheory.orthogonalHaarProbMeasure d :=
  MeasureTheory.integral_finsetSum Finset.univ fun x _ ↦
    (hf x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_overlapMatrixRot {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (α β : Fin m) :
    Continuous fun T : Matrix.orthogonalGroup (Fin m) ℝ ↦ overlapMatrixRot U V T α β := by
  simp_rw [overlapMatrixRot_apply]
  refine continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
    Continuous.mul ?_ continuous_const
  exact (continuous_orthEntry m a α).mul (continuous_orthEntry m b α)

private lemma integrable_overlapMatrixRot {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (α β : Fin m) :
    MeasureTheory.Integrable
      (fun T : Matrix.orthogonalGroup (Fin m) ℝ ↦ overlapMatrixRot U V T α β)
      (MeasureTheory.orthogonalHaarProbMeasure m) :=
  (continuous_overlapMatrixRot U V α β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Expected overlap entry $\mathbb{E}(P_{\alpha\beta}) = (n - 1)^{-1}$ under invariant
orthogonal integration for `2 ≤ n` and joint orthogonality `Vᵀ * U * Uᵀ * V = 1`. -/
theorem integral_overlapMatrixRot {n : ℕ} (hn : 2 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (α β : Fin (n - 1)) :
    (∫ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
        overlapMatrixRot U V T α β ∂MeasureTheory.orthogonalHaarProbMeasure (n - 1)) =
      ((n - 1 : ℕ) : ℝ)⁻¹ := by
  have hd : 0 < n - 1 := by omega
  have hcont : ∀ a b : Fin (n - 1),
      Continuous fun T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ ↦
        T.1 a α * T.1 b α * ∑ i : Fin n, ∑ j : Fin n, U i a * U j b * V i β * V j β :=
    fun a b ↦
      ((continuous_orthEntry (n - 1) a α).mul (continuous_orthEntry (n - 1) b α)).mul
        continuous_const
  simp_rw [overlapMatrixRot_apply]
  rw [MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦
    (continuous_finsetSum _ fun b _ ↦ hcont a b).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  have hinner : ∀ a : Fin (n - 1),
      (∫ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
          ∑ b : Fin (n - 1),
            T.1 a α * T.1 b α * ∑ i : Fin n, ∑ j : Fin n, U i a * U j b * V i β * V j β
            ∂MeasureTheory.orthogonalHaarProbMeasure (n - 1)) =
      ∑ b : Fin (n - 1),
        orthHaarIntegral (n - 1) 2 ![a, b] ![α, α] *
          ∑ i : Fin n, ∑ j : Fin n, U i a * U j b * V i β * V j β := by
    intro a
    rw [MeasureTheory.integral_finsetSum Finset.univ fun b _ ↦
      (hcont a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [MeasureTheory.integral_mul_const, orthHaarIntegral_def]
    congr 1
    refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun T ↦ ?_)
    simp [Fin.prod_univ_two]
  simp_rw [hinner, orthHaarIntegral_two_eq hd]
  have hsimp : ∀ a b : Fin (n - 1),
      (if a = b then (1 : ℝ) else 0) * (if True then (1 : ℝ) else 0) * ((n - 1 : ℕ) : ℝ)⁻¹ *
        (∑ i : Fin n, ∑ j : Fin n, U i a * U j b * V i β * V j β) =
      ((n - 1 : ℕ) : ℝ)⁻¹ * ((if a = b then (1 : ℝ) else 0) *
        (∑ i : Fin n, ∑ j : Fin n, U i a * U j b * V i β * V j β)) := by
    intro a b
    have hα : (if True then (1 : ℝ) else 0) = 1 := ite_eq_left_iff.mpr fun h ↦ (h trivial).elim
    rw [hα]
    ring
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hsimp a b]
  have hpull : ∀ a : Fin (n - 1),
      (∑ b : Fin (n - 1), ((n - 1 : ℕ) : ℝ)⁻¹ * ((if a = b then (1 : ℝ) else 0) *
        ∑ i : Fin n, ∑ j : Fin n, U i a * U j b * V i β * V j β)) =
      ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ b : Fin (n - 1), (if a = b then (1 : ℝ) else 0) *
        ∑ i : Fin n, ∑ j : Fin n, U i a * U j b * V i β * V j β :=
    fun a ↦ (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_congr rfl fun a _ ↦ hpull a, ← Finset.mul_sum,
    joint_orthogonality_contract_one hjoint β, mul_one]

/-- First moment of the rotated CV coefficient in sum form:
$\mathbb{E}({\tt CV}) = (n - 1)^{-1} \sum_{\alpha,\beta} \lambda_\alpha \mu_\beta$. -/
theorem cvMoment_one_eq_sum {n : ℕ} (hn : 2 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (lam μ : Fin (n - 1) → ℝ) :
    cvMoment U V lam μ 1 =
      ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ α : Fin (n - 1), ∑ β : Fin (n - 1), lam α * μ β := by
  let F : Fin (n - 1) → Fin (n - 1) → Matrix.orthogonalGroup (Fin (n - 1)) ℝ → ℝ :=
    fun α β T ↦ lam α * μ β * overlapMatrixRot U V T α β
  have h1 : ∀ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
      cvCoeffRot U V lam μ T ^ 1 = ∑ α : Fin (n - 1), ∑ β : Fin (n - 1), F α β T := fun T ↦ by
    rw [pow_one, cvCoeffRot_eq_sum]
  rw [cvMoment_def, MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ h1)]
  rw [integral_sum_univ (fun α T ↦ ∑ β : Fin (n - 1), F α β T) fun α ↦
    continuous_finsetSum _ fun β _ ↦ continuous_const.mul (continuous_overlapMatrixRot U V α β)]
  have hinner : ∀ α : Fin (n - 1),
      (∫ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
          ∑ β : Fin (n - 1), F α β T ∂MeasureTheory.orthogonalHaarProbMeasure (n - 1)) =
      ∑ β : Fin (n - 1), lam α * μ β * ((n - 1 : ℕ) : ℝ)⁻¹ := by
    intro α
    rw [integral_sum_univ (F α) fun β ↦
      continuous_const.mul (continuous_overlapMatrixRot U V α β)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    dsimp only [F]
    rw [MeasureTheory.integral_const_mul, integral_overlapMatrixRot hn hjoint α β]
  have hpull : ∀ α : Fin (n - 1),
      (∑ β : Fin (n - 1), lam α * μ β * ((n - 1 : ℕ) : ℝ)⁻¹) =
      (∑ β : Fin (n - 1), lam α * μ β) * ((n - 1 : ℕ) : ℝ)⁻¹ :=
    fun α ↦ (Finset.sum_mul _ _ _).symm
  rw [Finset.sum_congr rfl fun α _ ↦ hinner α,
    Finset.sum_congr rfl fun α _ ↦ hpull α, ← Finset.sum_mul]
  ring

/-- First moment of the rotated CV coefficient:
$\mathbb{E}({\tt CV}) = (n - 1) \overline{\bm{\lambda}} \overline{\bm{\mu}}$. -/
theorem cvMoment_one {n : ℕ} (hn : 2 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (lam μ : Fin (n - 1) → ℝ) :
    cvMoment U V lam μ 1 =
      ((n : ℝ) - 1) * spectralMoment lam 1 * spectralMoment μ 1 := by
  rw [cvMoment_one_eq_sum hn hjoint, spectralMoment_def, spectralMoment_def]
  simp only [pow_one]
  have hprod : (∑ α : Fin (n - 1), ∑ β : Fin (n - 1), lam α * μ β) =
      (∑ α : Fin (n - 1), lam α) * (∑ β : Fin (n - 1), μ β) := by
    have h1 : ∀ α : Fin (n - 1),
        (∑ β : Fin (n - 1), lam α * μ β) = lam α * ∑ β : Fin (n - 1), μ β :=
      fun α ↦ (Finset.mul_sum _ _ _).symm
    simp_rw [h1, ← Finset.sum_mul]
  rw [hprod]
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := cast_sub_one (by omega)
  have hm0 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [hm_cast]
  have hm0' : (n : ℝ) - 1 ≠ 0 := by rwa [← hm_cast]
  field_simp

/-- Second-order denominator constant $\kappa = ((n - 2)(n - 1)(n + 1))^{-1}$. -/
noncomputable def kappa2 (n : ℕ) : ℝ :=
  1 / (((n : ℝ) - 2) * ((n : ℝ) - 1) * ((n : ℝ) + 1))

/-- Definitional unfolding for `kappa2`. -/
theorem kappa2_def (n : ℕ) :
    kappa2 n = 1 / (((n : ℝ) - 2) * ((n : ℝ) - 1) * ((n : ℝ) + 1)) :=
  rfl

private lemma sum_fin_split_one {d : ℕ} (a c : Fin d)
    (f : Fin d → ℝ) (hf : ∀ x : Fin d, x ≠ a → f x = f c) :
    (∑ x : Fin d, f x) = f a + ((d : ℝ) - 1) * f c := by
  have hd : 1 ≤ d := Fin.pos a
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
  have hcongr : (∑ x ∈ Finset.univ.erase a, f x) = ∑ _x ∈ Finset.univ.erase a, f c :=
    Finset.sum_congr rfl fun x hx ↦ hf x (Finset.ne_of_mem_erase hx)
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, cast_sub_one hd]

private def permPair {d : ℕ} (x₁ x₂ y₁ y₂ : Fin d) : Equiv.Perm (Fin d) :=
  Equiv.swap (Equiv.swap x₁ y₁ x₂) y₂ * Equiv.swap x₁ y₁

private lemma permPair_left {d : ℕ} {x₁ x₂ y₁ y₂ : Fin d} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    permPair x₁ x₂ y₁ y₂ x₁ = y₁ := by
  simp only [permPair, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ hx ((Equiv.swap x₁ y₁).injective (by simpa using h))) hy

private lemma permPair_right {d : ℕ} {x₁ x₂ y₁ y₂ : Fin d} :
    permPair x₁ x₂ y₁ y₂ x₂ = y₂ := by
  simp [permPair]

private def permTriple {d : ℕ} (x₁ x₂ x₃ y₁ y₂ y₃ : Fin d) : Equiv.Perm (Fin d) :=
  Equiv.swap (permPair x₁ x₂ y₁ y₂ x₃) y₃ * permPair x₁ x₂ y₁ y₂

private lemma permTriple_one {d : ℕ} {x₁ x₂ x₃ y₁ y₂ y₃ : Fin d}
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) :
    permTriple x₁ x₂ x₃ y₁ y₂ y₃ x₁ = y₁ := by
  have h1 : permPair x₁ x₂ y₁ y₂ x₁ = y₁ := permPair_left hx12 hy12
  rw [permTriple, Equiv.Perm.coe_mul, Function.comp_apply, h1]
  exact Equiv.swap_apply_of_ne_of_ne
    (fun h : y₁ = permPair x₁ x₂ y₁ y₂ x₃ ↦
      hx13 ((permPair x₁ x₂ y₁ y₂).injective (h.symm.trans h1.symm)).symm) hy13

private lemma permTriple_two {d : ℕ} {x₁ x₂ x₃ y₁ y₂ y₃ : Fin d}
    (hx23 : x₂ ≠ x₃) (hy23 : y₂ ≠ y₃) :
    permTriple x₁ x₂ x₃ y₁ y₂ y₃ x₂ = y₂ := by
  have h2 : permPair x₁ x₂ y₁ y₂ x₂ = y₂ := permPair_right
  rw [permTriple, Equiv.Perm.coe_mul, Function.comp_apply, h2]
  exact Equiv.swap_apply_of_ne_of_ne
    (fun h : y₂ = permPair x₁ x₂ y₁ y₂ x₃ ↦
      hx23 ((permPair x₁ x₂ y₁ y₂).injective (h.symm.trans h2.symm)).symm) hy23

private lemma permTriple_three {d : ℕ} {x₁ x₂ x₃ y₁ y₂ y₃ : Fin d} :
    permTriple x₁ x₂ x₃ y₁ y₂ y₃ x₃ = y₃ := by
  simp [permTriple]

private lemma orth4_F_rel {n : ℕ} (hn : 3 ≤ n) {a c α γ : Fin (n - 1)}
    (hac : a ≠ c) (hαγ : α ≠ γ) :
    let F := orthHaarIntegral (n - 1) 4 ![a, a, a, a] ![α, α, γ, γ]
    let G := orthHaarIntegral (n - 1) 4 ![a, a, c, c] ![α, α, γ, γ]
    let H := orthHaarIntegral (n - 1) 4 ![a, a, c, c] ![α, γ, α, γ]
    F = G + 2 * H ∧
      ((n : ℝ) - 2) * G + F = ((n : ℝ) - 1)⁻¹ ∧
      ((n : ℝ) - 2) * H + F = 0 := by
  have hd : 0 < n - 1 := by omega
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := cast_sub_one (by omega)
  have hpair := orthHaarIntegral_four_same_pair hαγ Fin.elim0 (fun r ↦ Fin.elim0 r) a c Fin.elim0
  simp only [← vec4_eq_cases] at hpair
  have hF_eq : orthHaarIntegral (n - 1) 4 ![a, a, c, c] ![α, α, α, α] =
      orthHaarIntegral (n - 1) 4 ![a, a, a, a] ![α, α, γ, γ] := by
    rw [orthHaarIntegral_symm ![a, a, c, c] ![α, α, α, α]]
    let σ := Equiv.swap α a
    let τ := permPair a c α γ
    have hL : σ ∘ ![α, α, α, α] = ![a, a, a, a] := by
      funext i
      fin_cases i <;> simp [σ]
    have hR : τ ∘ ![a, a, c, c] = ![α, α, γ, γ] := by
      funext i
      fin_cases i <;> simp [τ, permPair_left hac hαγ, permPair_right]
    rw [← hL, ← hR]
    rw [orthHaarIntegral_perm_left σ, orthHaarIntegral_perm_right τ]
  refine ⟨hF_eq.symm.trans hpair, ?_, ?_⟩
  · have hsum := sum_orthHaarIntegral_pair_left (n - 1) 2 α α ![a, a] ![γ, γ]
    have hterm_eq : ∀ x : Fin (n - 1),
        orthHaarIntegral (n - 1) 4
          (Fin.cases x (Fin.cases x ![a, a])) (Fin.cases α (Fin.cases α ![γ, γ])) =
        orthHaarIntegral (n - 1) 4 ![x, x, a, a] ![α, α, γ, γ] := fun x ↦ by
      congr 1
    simp_rw [hterm_eq] at hsum
    have hsplit := sum_fin_split_one a c
      (fun x ↦ orthHaarIntegral (n - 1) 4 ![x, x, a, a] ![α, α, γ, γ])
      (fun x hxa ↦ by
        have hcomp : Equiv.swap c x ∘ ![c, c, a, a] = ![x, x, a, a] := by
          funext i
          fin_cases i <;> dsimp
          · simp
          · simp
          · exact Equiv.swap_apply_of_ne_of_ne hac hxa.symm
          · exact Equiv.swap_apply_of_ne_of_ne hac hxa.symm
        rw [← hcomp]
        exact orthHaarIntegral_perm_left (Equiv.swap c x) ![c, c, a, a] ![α, α, γ, γ])
    have hG_swap : orthHaarIntegral (n - 1) 4 ![c, c, a, a] ![α, α, γ, γ] =
        orthHaarIntegral (n - 1) 4 ![a, a, c, c] ![α, α, γ, γ] := by
      have hcomp : Equiv.swap a c ∘ ![a, a, c, c] = ![c, c, a, a] := by
        funext i
        fin_cases i <;> simp
      rw [← hcomp]
      exact orthHaarIntegral_perm_left (Equiv.swap a c) ![a, a, c, c] ![α, α, γ, γ]
    rw [hsplit, hm_cast, hG_swap] at hsum
    have hrhs : orthHaarIntegral (n - 1) 2 ![a, a] ![γ, γ] = ((n : ℝ) - 1)⁻¹ := by
      rw [orthHaarIntegral_two_same hd a γ, hm_cast]
    simp only [ite_true, one_mul, hrhs] at hsum
    linarith
  · have hsum := sum_orthHaarIntegral_pair_left (n - 1) 2 α γ ![a, a] ![α, γ]
    have hterm_eq : ∀ x : Fin (n - 1),
        orthHaarIntegral (n - 1) 4
          (Fin.cases x (Fin.cases x ![a, a])) (Fin.cases α (Fin.cases γ ![α, γ])) =
        orthHaarIntegral (n - 1) 4 ![x, x, a, a] ![α, γ, α, γ] := fun x ↦ by
      congr 1
    simp_rw [hterm_eq] at hsum
    have hsplit := sum_fin_split_one a c
      (fun x ↦ orthHaarIntegral (n - 1) 4 ![x, x, a, a] ![α, γ, α, γ])
      (fun x hxa ↦ by
        have hcomp : Equiv.swap c x ∘ ![c, c, a, a] = ![x, x, a, a] := by
          funext i
          fin_cases i <;> dsimp
          · simp
          · simp
          · exact Equiv.swap_apply_of_ne_of_ne hac hxa.symm
          · exact Equiv.swap_apply_of_ne_of_ne hac hxa.symm
        rw [← hcomp]
        exact orthHaarIntegral_perm_left (Equiv.swap c x) ![c, c, a, a] ![α, γ, α, γ])
    have hF_perm : orthHaarIntegral (n - 1) 4 ![a, a, a, a] ![α, γ, α, γ] =
        orthHaarIntegral (n - 1) 4 ![a, a, a, a] ![α, α, γ, γ] := by
      let π : Equiv.Perm (Fin 4) := Equiv.swap 1 2
      have h1 : ![a, a, a, a] ∘ π = ![a, a, a, a] := by funext i; fin_cases i <;> rfl
      have h2 : ![α, γ, α, γ] ∘ π = ![α, α, γ, γ] := by funext i; fin_cases i <;> rfl
      rw [← orthHaarIntegral_comp_perm π ![a, a, a, a] ![α, γ, α, γ], h1, h2]
    have hH_swap : orthHaarIntegral (n - 1) 4 ![c, c, a, a] ![α, γ, α, γ] =
        orthHaarIntegral (n - 1) 4 ![a, a, c, c] ![α, γ, α, γ] := by
      have hcomp : Equiv.swap a c ∘ ![a, a, c, c] = ![c, c, a, a] := by
        funext i; fin_cases i <;> simp
      rw [← hcomp]
      exact orthHaarIntegral_perm_left (Equiv.swap a c) ![a, a, c, c] ![α, γ, α, γ]
    simp only [hαγ, ite_false, zero_mul] at hsum
    rw [hsplit, hm_cast, hF_perm, hH_swap] at hsum
    linarith

/-- Second-order mixed-index orthogonal coefficient
$H = \mathcal{I}_{aacc}^{\alpha\gamma\alpha\gamma} = -\kappa$ for `a ≠ c` and `α ≠ γ`. -/
theorem orthHaarIntegral_four_H {n : ℕ} (hn : 3 ≤ n) {a c α γ : Fin (n - 1)}
    (hac : a ≠ c) (hαγ : α ≠ γ) :
    orthHaarIntegral (n - 1) 4 ![a, a, c, c] ![α, γ, α, γ] = -kappa2 n := by
  obtain ⟨h1, h2, h3⟩ := orth4_F_rel hn hac hαγ
  have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hnp1 : (n : ℝ) + 1 ≠ 0 := by have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  set H := orthHaarIntegral (n - 1) 4 ![a, a, c, c] ![α, γ, α, γ]
  set G := orthHaarIntegral (n - 1) 4 ![a, a, c, c] ![α, α, γ, γ]
  set F := orthHaarIntegral (n - 1) 4 ![a, a, a, a] ![α, α, γ, γ]
  have hG : G = -(n : ℝ) * H := by linear_combination h3 - h1
  have hprod : -((n : ℝ) - 2) * ((n : ℝ) + 1) * H = ((n : ℝ) - 1)⁻¹ := by
    linear_combination h2 - ((n : ℝ) - 1) * hG - h1
  have hprod2 : -((n : ℝ) - 2) * ((n : ℝ) - 1) * ((n : ℝ) + 1) * H = 1 := by
    calc -((n : ℝ) - 2) * ((n : ℝ) - 1) * ((n : ℝ) + 1) * H
        = ((n : ℝ) - 1) * (-((n : ℝ) - 2) * ((n : ℝ) + 1) * H) := by ring
      _ = ((n : ℝ) - 1) * ((n : ℝ) - 1)⁻¹ := by rw [hprod]
      _ = 1 := mul_inv_cancel₀ hn1
  rw [kappa2_def, eq_neg_iff_add_eq_zero]
  field_simp
  linear_combination -hprod2

/-- Second-order paired-index orthogonal coefficient
$G = \mathcal{I}_{aacc}^{\alpha\alpha\gamma\gamma} = n \kappa$ for `a ≠ c` and `α ≠ γ`. -/
theorem orthHaarIntegral_four_G {n : ℕ} (hn : 3 ≤ n) {a c α γ : Fin (n - 1)}
    (hac : a ≠ c) (hαγ : α ≠ γ) :
    orthHaarIntegral (n - 1) 4 ![a, a, c, c] ![α, α, γ, γ] = (n : ℝ) * kappa2 n := by
  obtain ⟨h1, _, h3⟩ := orth4_F_rel hn hac hαγ
  rw [orthHaarIntegral_four_H hn hac hαγ] at h1 h3
  linarith

/-- Second-order repeated-lower-index orthogonal coefficient
$F = \mathcal{I}_{aaaa}^{\alpha\alpha\gamma\gamma} = (n - 2) \kappa$ for `α ≠ γ`. -/
theorem orthHaarIntegral_four_F_upper {n : ℕ} (hn : 3 ≤ n) (a : Fin (n - 1))
    {α γ : Fin (n - 1)} (hαγ : α ≠ γ) :
    orthHaarIntegral (n - 1) 4 ![a, a, a, a] ![α, α, γ, γ] = ((n : ℝ) - 2) * kappa2 n := by
  let c : Fin (n - 1) := if a = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hac : a ≠ c := by
    by_cases ha : a = ⟨0, by omega⟩
    · subst ha; simp [c, Fin.ext_iff]
    · simp [c, ha]
  obtain ⟨h1, _, _⟩ := orth4_F_rel hn hac hαγ
  rw [orthHaarIntegral_four_G hn hac hαγ, orthHaarIntegral_four_H hn hac hαγ] at h1
  linarith

/-- Second-order repeated-upper-index orthogonal coefficient
$F = \mathcal{I}_{aacc}^{\alpha\alpha\alpha\alpha} = (n - 2) \kappa$ for `a ≠ c`. -/
theorem orthHaarIntegral_four_F_lower {n : ℕ} (hn : 3 ≤ n) {a c : Fin (n - 1)}
    (hac : a ≠ c) (α : Fin (n - 1)) :
    orthHaarIntegral (n - 1) 4 ![a, a, c, c] ![α, α, α, α] = ((n : ℝ) - 2) * kappa2 n := by
  let γ : Fin (n - 1) := if α = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hαγ : α ≠ γ := by
    by_cases hα : α = ⟨0, by omega⟩
    · subst hα; simp [γ, Fin.ext_iff]
    · simp [γ, hα]
  rw [orthHaarIntegral_symm]
  let σ := permPair α γ a c
  let τ := Equiv.swap a α
  have hL : σ ∘ ![α, α, γ, γ] = ![a, a, c, c] := by
    funext i; fin_cases i <;> simp [σ, permPair_left hαγ hac, permPair_right]
  have hR : τ ∘ ![a, a, a, a] = ![α, α, α, α] := by
    funext i; fin_cases i <;> simp [τ]
  rw [← hL, ← hR]
  rw [orthHaarIntegral_perm_left τ, orthHaarIntegral_perm_right σ]
  exact orthHaarIntegral_four_F_upper hn a hαγ

/-- Second-order diagonal orthogonal coefficient
$E = \mathcal{I}_{aaaa}^{\alpha\alpha\alpha\alpha} = 3(n - 2)\kappa$. -/
theorem orthHaarIntegral_four_E {n : ℕ} (hn : 3 ≤ n) (a α : Fin (n - 1)) :
    orthHaarIntegral (n - 1) 4 ![a, a, a, a] ![α, α, α, α] = 3 * ((n : ℝ) - 2) * kappa2 n := by
  let γ : Fin (n - 1) := if α = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hαγ : α ≠ γ := by
    by_cases hα : α = ⟨0, by omega⟩
    · subst hα; simp [γ, Fin.ext_iff]
    · simp [γ, hα]
  have hall := orthHaarIntegral_four_same_all hαγ Fin.elim0 (fun r ↦ Fin.elim0 r) a Fin.elim0
  simp only [← vec4_eq_cases] at hall
  rw [hall, orthHaarIntegral_four_F_upper hn a hαγ]
  ring

private lemma card_filter_fin4 {d : ℕ} (a b c d₁ x : Fin d) :
    (Finset.univ.filter fun r : Fin 4 ↦ ![a, b, c, d₁] r = x).card =
      (if a = x then 1 else 0) + (if b = x then 1 else 0) +
      (if c = x then 1 else 0) + (if d₁ = x then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_four]
  rfl

private lemma odd_fin4_first {d : ℕ} {a b c d₁ : Fin d}
    (hb : b ≠ a) (hc : c ≠ a) (hd : d₁ ≠ a) :
    Odd (Finset.univ.filter fun r : Fin 4 ↦ ![a, b, c, d₁] r = a).card := by
  rw [card_filter_fin4]
  split_ifs <;> simp_all

private lemma odd_fin4_second {d : ℕ} {a b c d₁ : Fin d}
    (ha : a ≠ b) (hc : c ≠ b) (hd : d₁ ≠ b) :
    Odd (Finset.univ.filter fun r : Fin 4 ↦ ![a, b, c, d₁] r = b).card := by
  rw [card_filter_fin4]
  split_ifs <;> simp_all

private lemma odd_fin4_third {d : ℕ} {a b c d₁ : Fin d}
    (ha : a ≠ c) (hb : b ≠ c) (hd : d₁ ≠ c) :
    Odd (Finset.univ.filter fun r : Fin 4 ↦ ![a, b, c, d₁] r = c).card := by
  rw [card_filter_fin4]
  split_ifs <;> simp_all

private lemma odd_fin4_fourth {d : ℕ} {a b c d₁ : Fin d}
    (ha : a ≠ d₁) (hb : b ≠ d₁) (hc : c ≠ d₁) :
    Odd (Finset.univ.filter fun r : Fin 4 ↦ ![a, b, c, d₁] r = d₁).card := by
  rw [card_filter_fin4]
  split_ifs <;> simp_all

private lemma exists_odd_count_fin4 {d : ℕ} (a b c d₁ : Fin d)
    (h1 : ¬(a = b ∧ c = d₁)) (h2 : ¬(a = c ∧ b = d₁)) (h3 : ¬(a = d₁ ∧ b = c)) :
    ∃ x : Fin d, Odd (Finset.univ.filter fun r : Fin 4 ↦ ![a, b, c, d₁] r = x).card := by
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases had : a = d₁
  · exact (h1 ⟨hab, hac.symm.trans had⟩).elim
  · exact ⟨d₁, odd_fin4_fourth had (hab ▸ had) (hac ▸ had)⟩
  · exact ⟨c, odd_fin4_third hac (hab ▸ hac) (had ▸ hac)⟩
  · exact ⟨c, odd_fin4_third hac (hab ▸ hac) fun h ↦ h1 ⟨hab, h.symm⟩⟩
  · exact ⟨b, odd_fin4_second hab (hac ▸ hab) (had ▸ hab)⟩
  · exact ⟨b, odd_fin4_second hab (hac ▸ hab) fun h ↦ h2 ⟨hac, h.symm⟩⟩
  · exact ⟨b, odd_fin4_second hab (fun h ↦ h3 ⟨had, h.symm⟩) (had ▸ hab)⟩
  · exact ⟨a, odd_fin4_first (Ne.symm hab) (Ne.symm hac) (Ne.symm had)⟩

private lemma ite_and_self {α : Type*} [DecidableEq α] (x y : α) :
    (if x = x ∧ y = y then (1 : ℝ) else 0) = 1 :=
  ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, rfl⟩).elim

private lemma ite_and_false {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬(P ∧ Q)) :
    (if P ∧ Q then (1 : ℝ) else 0) = 0 :=
  ite_eq_right_iff.mpr fun hpq ↦ (h hpq).elim

/-- Fourth-order orthogonal integral with four identical upper indices and arbitrary lower indices:
$\mathcal{I}_{abcd}^{\alpha\alpha\alpha\alpha} =
(\delta_{ab}\delta_{cd} + \delta_{ac}\delta_{bd} + \delta_{ad}\delta_{bc}) (n - 2)\kappa$. -/
theorem orthHaarIntegral_four_same_upper {n : ℕ} (hn : 3 ≤ n)
    (a b c d₁ α : Fin (n - 1)) :
    orthHaarIntegral (n - 1) 4 ![a, b, c, d₁] ![α, α, α, α] =
      ((if a = b ∧ c = d₁ then (1 : ℝ) else 0) +
       (if a = c ∧ b = d₁ then (1 : ℝ) else 0) +
       (if a = d₁ ∧ b = c then (1 : ℝ) else 0)) * ((n : ℝ) - 2) * kappa2 n := by
  by_cases h1 : a = b ∧ c = d₁
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases hac : a = c
    · subst hac
      rw [orthHaarIntegral_four_E hn a α, ite_and_self]
      ring
    · rw [orthHaarIntegral_four_F_lower hn hac α, ite_and_self,
        ite_and_false (fun h ↦ hac h.1)]
      ring
  · by_cases h2 : a = c ∧ b = d₁
    · rcases h2 with ⟨rfl, rfl⟩
      have hab : a ≠ b := fun h ↦ h1 ⟨h, h⟩
      let π : Equiv.Perm (Fin 4) := Equiv.swap 1 2
      have hL : ![a, b, a, b] ∘ π = ![a, a, b, b] := by funext i; fin_cases i <;> rfl
      have hR : ![α, α, α, α] ∘ π = ![α, α, α, α] := by funext i; fin_cases i <;> rfl
      rw [← orthHaarIntegral_comp_perm π ![a, b, a, b] ![α, α, α, α], hL, hR,
        orthHaarIntegral_four_F_lower hn hab α, ite_and_false h1, ite_and_self,
        ite_and_false (fun h ↦ hab h.1)]
      ring
    · by_cases h3 : a = d₁ ∧ b = c
      · rcases h3 with ⟨rfl, rfl⟩
        have hab : a ≠ b := fun h ↦ h1 ⟨h, h.symm⟩
        let π : Equiv.Perm (Fin 4) := Equiv.swap 1 3
        have hL : ![a, b, b, a] ∘ π = ![a, a, b, b] := by funext i; fin_cases i <;> rfl
        have hR : ![α, α, α, α] ∘ π = ![α, α, α, α] := by funext i; fin_cases i <;> rfl
        rw [← orthHaarIntegral_comp_perm π ![a, b, b, a] ![α, α, α, α], hL, hR,
          orthHaarIntegral_four_F_lower hn hab α, ite_and_false h1, ite_and_self a b]
        ring
      · obtain ⟨x, hx⟩ := exists_odd_count_fin4 a b c d₁ h1 h2 h3
        rw [orthHaarIntegral_eq_zero_of_odd_count _ _ (Or.inl ⟨x, hx⟩),
          ite_and_false h1, ite_and_false h2, ite_and_false h3]
        ring

/-- Fourth-order orthogonal integral with distinct upper pairs $\alpha \neq \gamma$ and arbitrary
lower indices:
$\mathcal{I}_{abcd}^{\alpha\alpha\gamma\gamma} =
\delta_{ab}\delta_{cd} G + (\delta_{ac}\delta_{bd} + \delta_{ad}\delta_{bc}) H$. -/
theorem orthHaarIntegral_four_pair_upper_of_ne {n : ℕ} (hn : 3 ≤ n)
    (a b c d₁ : Fin (n - 1)) {α γ : Fin (n - 1)} (hαγ : α ≠ γ) :
    orthHaarIntegral (n - 1) 4 ![a, b, c, d₁] ![α, α, γ, γ] =
      (if a = b ∧ c = d₁ then (1 : ℝ) else 0) * (n : ℝ) * kappa2 n +
      ((if a = c ∧ b = d₁ then (1 : ℝ) else 0) +
       (if a = d₁ ∧ b = c then (1 : ℝ) else 0)) * (-kappa2 n) := by
  by_cases h1 : a = b ∧ c = d₁
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases hac : a = c
    · subst hac
      rw [orthHaarIntegral_four_F_upper hn a hαγ, ite_and_self]
      ring
    · rw [orthHaarIntegral_four_G hn hac hαγ, ite_and_self,
        ite_and_false (fun h ↦ hac h.1)]
      ring
  · by_cases h2 : a = c ∧ b = d₁
    · rcases h2 with ⟨rfl, rfl⟩
      have hab : a ≠ b := fun h ↦ h1 ⟨h, h⟩
      let π : Equiv.Perm (Fin 4) := Equiv.swap 1 2
      have hL : ![a, b, a, b] ∘ π = ![a, a, b, b] := by funext i; fin_cases i <;> rfl
      have hR : ![α, α, γ, γ] ∘ π = ![α, γ, α, γ] := by funext i; fin_cases i <;> rfl
      rw [← orthHaarIntegral_comp_perm π ![a, b, a, b] ![α, α, γ, γ], hL, hR,
        orthHaarIntegral_four_H hn hab hαγ, ite_and_false h1, ite_and_self,
        ite_and_false (fun h ↦ hab h.1)]
      ring
    · by_cases h3 : a = d₁ ∧ b = c
      · rcases h3 with ⟨rfl, rfl⟩
        have hab : a ≠ b := fun h ↦ h1 ⟨h, h.symm⟩
        let π : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 2 3
        have hL : ![a, b, b, a] ∘ π = ![a, a, b, b] := by funext i; fin_cases i <;> rfl
        have hR : ![α, α, γ, γ] ∘ π = ![α, γ, α, γ] := by funext i; fin_cases i <;> rfl
        rw [← orthHaarIntegral_comp_perm π ![a, b, b, a] ![α, α, γ, γ], hL, hR,
          orthHaarIntegral_four_H hn hab hαγ, ite_and_false h1, ite_and_self a b]
        ring
      · obtain ⟨x, hx⟩ := exists_odd_count_fin4 a b c d₁ h1 h2 h3
        rw [orthHaarIntegral_eq_zero_of_odd_count _ _ (Or.inl ⟨x, hx⟩),
          ite_and_false h1, ite_and_false h2, ite_and_false h3]
        ring

/-- Unrestricted fourth-order orthogonal integral for arbitrary upper pairs
$(\alpha,\alpha,\gamma,\gamma)$ and lower indices $(a,b,c,d)$:
$\mathcal{I}_{abcd}^{\alpha\alpha\gamma\gamma} = \kappa [ n \delta_{ab}\delta_{cd} -
(\delta_{ac}\delta_{bd} + \delta_{ad}\delta_{bc}) - 2\delta_{\alpha\gamma}\delta_{ab}\delta_{cd} +
(n-1)\delta_{\alpha\gamma}(\delta_{ac}\delta_{bd} + \delta_{ad}\delta_{bc}) ]$. -/
theorem orthHaarIntegral_four_pair_upper {n : ℕ} (hn : 3 ≤ n)
    (a b c d₁ α γ : Fin (n - 1)) :
    orthHaarIntegral (n - 1) 4 ![a, b, c, d₁] ![α, α, γ, γ] =
      kappa2 n * ((n : ℝ) * (if a = b ∧ c = d₁ then (1 : ℝ) else 0) -
        ((if a = c ∧ b = d₁ then (1 : ℝ) else 0) + (if a = d₁ ∧ b = c then (1 : ℝ) else 0)) -
        2 * (if α = γ then (1 : ℝ) else 0) * (if a = b ∧ c = d₁ then (1 : ℝ) else 0) +
        ((n : ℝ) - 1) * (if α = γ then (1 : ℝ) else 0) *
          ((if a = c ∧ b = d₁ then (1 : ℝ) else 0) + (if a = d₁ ∧ b = c then (1 : ℝ) else 0))) := by
  by_cases hαγ : α = γ
  · subst hαγ
    rw [orthHaarIntegral_four_same_upper hn a b c d₁ α]
    simp only [ite_true]
    ring
  · rw [orthHaarIntegral_four_pair_upper_of_ne hn a b c d₁ hαγ]
    simp only [hαγ, ite_false]
    ring

private lemma continuous_mul_overlapMatrixRot {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (α β γ δ : Fin m) :
    Continuous fun T : Matrix.orthogonalGroup (Fin m) ℝ ↦
      overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ :=
  (continuous_overlapMatrixRot U V α β).mul (continuous_overlapMatrixRot U V γ δ)

private lemma integral_sum_univ4 {d : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → ι → ι → ι → Matrix.orthogonalGroup (Fin d) ℝ → ℝ)
    (hf : ∀ a b c d₁, Continuous (f a b c d₁)) :
    (∫ T : Matrix.orthogonalGroup (Fin d) ℝ,
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d₁ : ι, f a b c d₁ T
        ∂MeasureTheory.orthogonalHaarProbMeasure d) =
    ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d₁ : ι,
      ∫ T : Matrix.orthogonalGroup (Fin d) ℝ, f a b c d₁ T
        ∂MeasureTheory.orthogonalHaarProbMeasure d := by
  rw [integral_sum_univ _ fun a ↦
    continuous_finsetSum _ fun b _ ↦ continuous_finsetSum _ fun c _ ↦
      continuous_finsetSum _ fun d₁ _ ↦ hf a b c d₁]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_sum_univ _ fun b ↦
    continuous_finsetSum _ fun c _ ↦ continuous_finsetSum _ fun d₁ _ ↦ hf a b c d₁]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_sum_univ _ fun c ↦ continuous_finsetSum _ fun d₁ _ ↦ hf a b c d₁]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact integral_sum_univ _ fun d₁ ↦ hf a b c d₁

/-- Expected product of two overlap entries under invariant orthogonal integration:
$\mathbb{E}(P_{\alpha\beta} P_{\gamma\delta}) = \kappa [n - 2\delta_{\alpha\gamma} -
2\delta_{\beta\delta} + 2(n-1)\delta_{\alpha\gamma}\delta_{\beta\delta}]$. -/
theorem integral_mul_overlapMatrixRot {n : ℕ} (hn : 3 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (α β γ δ : Fin (n - 1)) :
    (∫ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
        overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ
          ∂MeasureTheory.orthogonalHaarProbMeasure (n - 1)) =
      kappa2 n * ((n : ℝ) - 2 * (if α = γ then (1 : ℝ) else 0) -
        2 * (if β = δ then (1 : ℝ) else 0) +
        2 * ((n : ℝ) - 1) * (if α = γ then (1 : ℝ) else 0) *
          (if β = δ then (1 : ℝ) else 0)) := by
  let W : Fin (n - 1) → Fin (n - 1) → Fin (n - 1) → ℝ := fun x y z ↦
    ∑ i : Fin n, ∑ j : Fin n, U i x * U j y * V i z * V j z
  have hprod : ∀ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
      overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ =
      ∑ a : Fin (n - 1), ∑ b : Fin (n - 1), ∑ c : Fin (n - 1), ∑ d : Fin (n - 1),
        (T.1 a α * T.1 b α * T.1 c γ * T.1 d γ) * (W a b β * W c d δ) := by
    intro T
    rw [overlapMatrixRot_apply, overlapMatrixRot_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp only [W]
    ring
  have hcont4 : ∀ a b c d : Fin (n - 1),
      Continuous fun T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ ↦
        (T.1 a α * T.1 b α * T.1 c γ * T.1 d γ) * (W a b β * W c d δ) := fun a b c d ↦
    ((((continuous_orthEntry (n - 1) a α).mul (continuous_orthEntry (n - 1) b α)).mul
      (continuous_orthEntry (n - 1) c γ)).mul (continuous_orthEntry (n - 1) d γ)).mul
      continuous_const
  rw [MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ hprod),
    integral_sum_univ4 _ hcont4]
  have hint_eq : ∀ a b c d : Fin (n - 1),
      (∫ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
          (T.1 a α * T.1 b α * T.1 c γ * T.1 d γ) * (W a b β * W c d δ)
            ∂MeasureTheory.orthogonalHaarProbMeasure (n - 1)) =
      orthHaarIntegral (n - 1) 4 ![a, b, c, d] ![α, α, γ, γ] * (W a b β * W c d δ) := by
    intro a b c d
    rw [MeasureTheory.integral_mul_const, orthHaarIntegral_def]
    congr 1
    refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun T ↦ ?_)
    simp [Fin.prod_univ_four, mul_assoc]
  simp_rw [hint_eq]
  have hrearrange : ∀ a b c d : Fin (n - 1),
      orthHaarIntegral (n - 1) 4 ![a, b, c, d] ![α, α, γ, γ] * (W a b β * W c d δ) =
      (kappa2 n * ((n : ℝ) - 2 * (if α = γ then (1 : ℝ) else 0)) *
        (if a = b ∧ c = d then (1 : ℝ) else 0) +
       kappa2 n * (((n : ℝ) - 1) * (if α = γ then (1 : ℝ) else 0) - 1) *
        ((if a = c ∧ b = d then (1 : ℝ) else 0) + (if a = d ∧ b = c then (1 : ℝ) else 0))) *
        (W a b β * W c d δ) := by
    intro a b c d
    rw [orthHaarIntegral_four_pair_upper hn a b c d α γ]
    ring
  simp_rw [hrearrange]
  rw [joint_orthogonality_contract_two hjoint β δ
    (kappa2 n * ((n : ℝ) - 2 * (if α = γ then (1 : ℝ) else 0)))
    (kappa2 n * (((n : ℝ) - 1) * (if α = γ then (1 : ℝ) else 0) - 1))]
  ring

/-- Second uncentered moment of the rotated CV coefficient:
$\mathbb{E}({\tt CV}^2) = \kappa (n - 1)^3 \bigl[
n(n-1) \overline{\bm{\lambda}}^2 \overline{\bm{\mu}}^2 -
2 \overline{\bm{\lambda}}^2 \overline{\bm{\mu}^2} -
2 \overline{\bm{\lambda}^2} \overline{\bm{\mu}}^2 +
2 \overline{\bm{\lambda}^2} \overline{\bm{\mu}^2} \bigr]$. -/
theorem cvMoment_two {n : ℕ} (hn : 3 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (lam μ : Fin (n - 1) → ℝ) :
    cvMoment U V lam μ 2 =
      kappa2 n * ((n : ℝ) - 1) ^ 3 *
        ((n : ℝ) * ((n : ℝ) - 1) * spectralMoment lam 1 ^ 2 * spectralMoment μ 1 ^ 2 -
         2 * spectralMoment lam 1 ^ 2 * spectralMoment μ 2 -
         2 * spectralMoment lam 2 * spectralMoment μ 1 ^ 2 +
         2 * spectralMoment lam 2 * spectralMoment μ 2) := by
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := cast_sub_one (by omega)
  have hm0 : (n : ℝ) - 1 ≠ 0 := by have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  let F : Fin (n - 1) → Fin (n - 1) → Fin (n - 1) → Fin (n - 1) →
      Matrix.orthogonalGroup (Fin (n - 1)) ℝ → ℝ :=
    fun α β γ δ T ↦ (lam α * lam γ * μ β * μ δ) *
      (overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ)
  have hsq : ∀ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
      cvCoeffRot U V lam μ T ^ 2 =
      ∑ α : Fin (n - 1), ∑ β : Fin (n - 1), ∑ γ : Fin (n - 1), ∑ δ : Fin (n - 1),
        F α β γ δ T := by
    intro T
    rw [sq, cvCoeffRot_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    dsimp only [F]
    ring
  rw [cvMoment_def, MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ hsq),
    integral_sum_univ4 F fun α β γ δ ↦
      continuous_const.mul (continuous_mul_overlapMatrixRot U V α β γ δ)]
  have hint_eq : ∀ α β γ δ : Fin (n - 1),
      (∫ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
          F α β γ δ T ∂MeasureTheory.orthogonalHaarProbMeasure (n - 1)) =
      (lam α * lam γ * μ β * μ δ) *
        (kappa2 n * ((n : ℝ) - 2 * (if α = γ then (1 : ℝ) else 0) -
          2 * (if β = δ then (1 : ℝ) else 0) +
          2 * ((n : ℝ) - 1) * (if α = γ then (1 : ℝ) else 0) *
            (if β = δ then (1 : ℝ) else 0))) := by
    intro α β γ δ
    dsimp only [F]
    rw [MeasureTheory.integral_const_mul, integral_mul_overlapMatrixRot hn hjoint]
  simp_rw [hint_eq]
  have hsum_lam1 : (∑ α : Fin (n - 1), lam α) = ((n : ℝ) - 1) * spectralMoment lam 1 := by
    rw [spectralMoment_def, hm_cast]
    simp only [pow_one]
    field_simp
  have hsum_lam2 : (∑ α : Fin (n - 1), lam α ^ 2) = ((n : ℝ) - 1) * spectralMoment lam 2 := by
    rw [spectralMoment_def, hm_cast]
    field_simp
  have hsum_mu1 : (∑ β : Fin (n - 1), μ β) = ((n : ℝ) - 1) * spectralMoment μ 1 := by
    rw [spectralMoment_def, hm_cast]
    simp only [pow_one]
    field_simp
  have hsum_mu2 : (∑ β : Fin (n - 1), μ β ^ 2) = ((n : ℝ) - 1) * spectralMoment μ 2 := by
    rw [spectralMoment_def, hm_cast]
    field_simp
  have hdiag_lam : (∑ α : Fin (n - 1), ∑ γ : Fin (n - 1),
        lam α * lam γ * (if α = γ then (1 : ℝ) else 0)) =
      ((n : ℝ) - 1) * spectralMoment lam 2 := by
    have h1 : ∀ α : Fin (n - 1),
        (∑ γ : Fin (n - 1), lam α * lam γ * (if α = γ then (1 : ℝ) else 0)) = lam α ^ 2 := by
      intro α
      have h2 : ∀ γ : Fin (n - 1),
          lam α * lam γ * (if α = γ then (1 : ℝ) else 0) =
          if γ = α then lam α * lam γ else 0 := fun γ ↦ by
        by_cases hαγ : α = γ
        · subst hαγ; simp
        · have hγα : γ ≠ α := Ne.symm hαγ
          simp [hαγ, hγα]
      simp_rw [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sq]
    simp_rw [h1, hsum_lam2]
  have hdiag_mu : (∑ β : Fin (n - 1), ∑ δ : Fin (n - 1),
        μ β * μ δ * (if β = δ then (1 : ℝ) else 0)) =
      ((n : ℝ) - 1) * spectralMoment μ 2 := by
    have h1 : ∀ β : Fin (n - 1),
        (∑ δ : Fin (n - 1), μ β * μ δ * (if β = δ then (1 : ℝ) else 0)) = μ β ^ 2 := by
      intro β
      have h2 : ∀ δ : Fin (n - 1),
          μ β * μ δ * (if β = δ then (1 : ℝ) else 0) =
          if δ = β then μ β * μ δ else 0 := fun δ ↦ by
        by_cases hβδ : β = δ
        · subst hβδ; simp
        · have hδβ : δ ≠ β := Ne.symm hβδ
          simp [hβδ, hδβ]
      simp_rw [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sq]
    simp_rw [h1, hsum_mu2]
  have hexp : ∀ α β γ δ : Fin (n - 1),
      (lam α * lam γ * μ β * μ δ) *
        (kappa2 n * ((n : ℝ) - 2 * (if α = γ then (1 : ℝ) else 0) -
          2 * (if β = δ then (1 : ℝ) else 0) +
          2 * ((n : ℝ) - 1) * (if α = γ then (1 : ℝ) else 0) *
            (if β = δ then (1 : ℝ) else 0))) =
      kappa2 n * (n : ℝ) * ((lam α * lam γ) * (μ β * μ δ)) -
      2 * kappa2 n * ((lam α * lam γ * (if α = γ then (1 : ℝ) else 0)) * (μ β * μ δ)) -
      2 * kappa2 n * ((lam α * lam γ) * (μ β * μ δ * (if β = δ then (1 : ℝ) else 0))) +
      2 * kappa2 n * ((n : ℝ) - 1) *
        ((lam α * lam γ * (if α = γ then (1 : ℝ) else 0)) *
         (μ β * μ δ * (if β = δ then (1 : ℝ) else 0))) := fun α β γ δ ↦ by ring
  have hsep : ∀ (F : Fin (n - 1) → Fin (n - 1) → ℝ) (G : Fin (n - 1) → Fin (n - 1) → ℝ),
      (∑ α : Fin (n - 1), ∑ β : Fin (n - 1), ∑ γ : Fin (n - 1), ∑ δ : Fin (n - 1),
        F α γ * G β δ) =
      (∑ α : Fin (n - 1), ∑ γ : Fin (n - 1), F α γ) *
        (∑ β : Fin (n - 1), ∑ δ : Fin (n - 1), G β δ) := by
    intro F G
    have h1 : ∀ α β : Fin (n - 1),
        (∑ γ : Fin (n - 1), ∑ δ : Fin (n - 1), F α γ * G β δ) =
        (∑ γ : Fin (n - 1), F α γ) * (∑ δ : Fin (n - 1), G β δ) := by
      intro α β
      have h0 : ∀ γ : Fin (n - 1),
          (∑ δ : Fin (n - 1), F α γ * G β δ) = F α γ * ∑ δ : Fin (n - 1), G β δ :=
        fun γ ↦ (Finset.mul_sum _ _ _).symm
      simp_rw [h0, ← Finset.sum_mul]
    simp_rw [h1]
    have h2 : ∀ α : Fin (n - 1),
        (∑ β : Fin (n - 1), (∑ γ : Fin (n - 1), F α γ) * (∑ δ : Fin (n - 1), G β δ)) =
        (∑ γ : Fin (n - 1), F α γ) * (∑ β : Fin (n - 1), ∑ δ : Fin (n - 1), G β δ) := by
      intro α
      rw [← Finset.mul_sum]
    simp_rw [h2, ← Finset.sum_mul]
  have hprod_lam1 : (∑ α : Fin (n - 1), ∑ γ : Fin (n - 1), lam α * lam γ) =
      ((n : ℝ) - 1) ^ 2 * spectralMoment lam 1 ^ 2 := by
    have h0 : ∀ α : Fin (n - 1),
        (∑ γ : Fin (n - 1), lam α * lam γ) = lam α * ∑ γ : Fin (n - 1), lam γ :=
      fun α ↦ (Finset.mul_sum _ _ _).symm
    simp_rw [h0, ← Finset.sum_mul, hsum_lam1]
    ring
  have hprod_mu1 : (∑ β : Fin (n - 1), ∑ δ : Fin (n - 1), μ β * μ δ) =
      ((n : ℝ) - 1) ^ 2 * spectralMoment μ 1 ^ 2 := by
    have h0 : ∀ β : Fin (n - 1),
        (∑ δ : Fin (n - 1), μ β * μ δ) = μ β * ∑ δ : Fin (n - 1), μ δ :=
      fun β ↦ (Finset.mul_sum _ _ _).symm
    simp_rw [h0, ← Finset.sum_mul, hsum_mu1]
    ring
  have hpull4 : ∀ (c : ℝ) (f : Fin (n - 1) → Fin (n - 1) → Fin (n - 1) → Fin (n - 1) → ℝ),
      (∑ α : Fin (n - 1), ∑ β : Fin (n - 1), ∑ γ : Fin (n - 1), ∑ δ : Fin (n - 1),
        c * f α β γ δ) =
      c * ∑ α : Fin (n - 1), ∑ β : Fin (n - 1), ∑ γ : Fin (n - 1), ∑ δ : Fin (n - 1),
        f α β γ δ := fun c f ↦ by
    simp_rw [← Finset.mul_sum]
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hpull4, hpull4, hpull4, hpull4, hsep, hsep, hsep, hsep,
    hprod_lam1, hprod_mu1, hdiag_lam, hdiag_mu]
  ring

/-- Centered rotated CV coefficient
${\tt CV}_c(\mathbf{T}) = {\tt CV}(\mathbf{T}) - \mathbb{E}({\tt CV})$. -/
noncomputable def cvCoeffRotCentered {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) (T : Matrix.orthogonalGroup (Fin m) ℝ) : ℝ :=
  cvCoeffRot U V lam μ T - cvMoment U V lam μ 1

/-- Definitional unfolding for `cvCoeffRotCentered`. -/
theorem cvCoeffRotCentered_def {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) (T : Matrix.orthogonalGroup (Fin m) ℝ) :
    cvCoeffRotCentered U V lam μ T = cvCoeffRot U V lam μ T - cvMoment U V lam μ 1 :=
  rfl

/-- Centered `q`-th moment of the rotated CV coefficient:
$\mathbb{E}({\tt CV}_c^q) =
\int_{\mathbb{O}_m} ({\tt CV}(\mathbf{T}) - \mathbb{E}({\tt CV}))^q \, d\mu(\mathbf{T})$. -/
noncomputable def cvCenteredMoment {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) (q : ℕ) : ℝ :=
  ∫ T : Matrix.orthogonalGroup (Fin m) ℝ,
    cvCoeffRotCentered U V lam μ T ^ q ∂MeasureTheory.orthogonalHaarProbMeasure m

/-- Definitional unfolding for `cvCenteredMoment`. -/
theorem cvCenteredMoment_def {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) (q : ℕ) :
    cvCenteredMoment U V lam μ q =
      ∫ T : Matrix.orthogonalGroup (Fin m) ℝ,
        cvCoeffRotCentered U V lam μ T ^ q ∂MeasureTheory.orthogonalHaarProbMeasure m :=
  rfl

/-- Centered CV coefficient expressed in terms of centered eigenvalues
$\lambda_\alpha^c = \lambda_\alpha - \overline{\bm{\lambda}}$ and
$\mu_\beta^c = \mu_\beta - \overline{\bm{\mu}}$:
${\tt CV}_c(\mathbf{T}) =
\sum_{\alpha,\beta} \lambda_\alpha^c \mu_\beta^c P_{\alpha\beta}(\mathbf{T})$. -/
theorem cvCoeffRotCentered_eq_centered_eigenvalues {n : ℕ} (hn : 2 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} {s : Fin n → ℝ}
    (hU : U * Uᵀ = 1 - Matrix.vecMulVec s s) (hU' : Uᵀ * U = 1) (hUs : Uᵀ *ᵥ s = 0)
    (hV : V * Vᵀ = 1 - Matrix.vecMulVec s s) (hV' : Vᵀ * V = 1) (hVs : Vᵀ *ᵥ s = 0)
    (lam μ : Fin (n - 1) → ℝ) (T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ) :
    cvCoeffRotCentered U V lam μ T =
      cvCoeffRot U V (fun α ↦ lam α - spectralMoment lam 1)
        (fun β ↦ μ β - spectralMoment μ 1) T := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  have hjoint : Vᵀ * U * Uᵀ * V = 1 := joint_orthogonality hU hV' hVs
  have hUT1 : (U * T.1) * (U * T.1)ᵀ = 1 - Matrix.vecMulVec s s := by
    have hTT : T.1 * T.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin (n - 1)) ℝ).mp T.2
    calc (U * T.1) * (U * T.1)ᵀ
        = U * (T.1 * T.1ᵀ) * Uᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 - Matrix.vecMulVec s s := by rw [hTT, Matrix.mul_one, hU]
  have hUT2 : (U * T.1)ᵀ * (U * T.1) = 1 := by
    have hTT : T.1ᵀ * T.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (n - 1)) ℝ).mp T.2
    calc (U * T.1)ᵀ * (U * T.1)
        = T.1ᵀ * (Uᵀ * U) * T.1 := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU', Matrix.mul_one, hTT]
  have hUTs : (U * T.1)ᵀ *ᵥ s = 0 := by
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hUs, Matrix.mulVec_zero]
  let P : Fin (n - 1) → Fin (n - 1) → ℝ := fun α β ↦ overlapMatrixRot U V T α β
  have hcol : ∀ β : Fin (n - 1), ∑ α : Fin (n - 1), P α β = 1 :=
    overlapMatrix_sum_left hUT1 hV' hVs
  have hrow : ∀ α : Fin (n - 1), ∑ β : Fin (n - 1), P α β = 1 :=
    overlapMatrix_sum_right hV hUT2 hUTs
  rw [cvCoeffRot_eq_sum, cvCoeffRotCentered_def, cvMoment_one hn hjoint, cvCoeffRot_eq_sum]
  change (∑ α : Fin (n - 1), ∑ β : Fin (n - 1), lam α * μ β * P α β) -
      ((n : ℝ) - 1) * spectralMoment lam 1 * spectralMoment μ 1 =
    ∑ α : Fin (n - 1), ∑ β : Fin (n - 1),
      (lam α - spectralMoment lam 1) * (μ β - spectralMoment μ 1) * P α β
  set lo := spectralMoment lam 1
  set mo := spectralMoment μ 1
  have hexp : ∀ α β : Fin (n - 1),
      (lam α - lo) * (μ β - mo) * P α β =
      lam α * μ β * P α β - lo * (μ β * P α β) - mo * (lam α * P α β) + lo * mo * P α β :=
    fun α β ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hT1 : (∑ α : Fin (n - 1), ∑ β : Fin (n - 1), lo * (μ β * P α β)) =
      lo * (((n : ℝ) - 1) * mo) := by
    have h0 : ∀ α : Fin (n - 1),
        (∑ β : Fin (n - 1), lo * (μ β * P α β)) = lo * ∑ β : Fin (n - 1), μ β * P α β :=
      fun α ↦ (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl fun α _ ↦ h0 α, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have h1 : ∀ β : Fin (n - 1), (∑ α : Fin (n - 1), μ β * P α β) = μ β := fun β ↦ by
      rw [← Finset.mul_sum, hcol β, mul_one]
    simp_rw [h1]
    dsimp only [mo]
    rw [spectralMoment_def, cast_sub_one hn1]
    have hm0 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
    simp only [pow_one]
    field_simp
  have hT2 : (∑ α : Fin (n - 1), ∑ β : Fin (n - 1), mo * (lam α * P α β)) =
      mo * (((n : ℝ) - 1) * lo) := by
    have h0 : ∀ α : Fin (n - 1),
        (∑ β : Fin (n - 1), mo * (lam α * P α β)) = mo * ∑ β : Fin (n - 1), lam α * P α β :=
      fun α ↦ (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl fun α _ ↦ h0 α, ← Finset.mul_sum]
    congr 1
    have h1 : ∀ α : Fin (n - 1), (∑ β : Fin (n - 1), lam α * P α β) = lam α := fun α ↦ by
      rw [← Finset.mul_sum, hrow α, mul_one]
    simp_rw [h1]
    dsimp only [lo]
    rw [spectralMoment_def, cast_sub_one hn1]
    have hm0 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
    simp only [pow_one]
    field_simp
  have hT3 : (∑ α : Fin (n - 1), ∑ β : Fin (n - 1), lo * mo * P α β) =
      lo * mo * ((n : ℝ) - 1) := by
    have h0 : ∀ α : Fin (n - 1),
        (∑ β : Fin (n - 1), lo * mo * P α β) = (lo * mo) * ∑ β : Fin (n - 1), P α β :=
      fun α ↦ (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl fun α _ ↦ h0 α, ← Finset.mul_sum]
    congr 1
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      cast_sub_one hn1]
  rw [hT1, hT2, hT3]
  ring

/-- The centered CV moments coincide with the uncentered CV moments evaluated at centered
eigenvalues. -/
theorem cvCenteredMoment_eq_cvMoment_centered {n : ℕ} (hn : 2 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} {s : Fin n → ℝ}
    (hU : U * Uᵀ = 1 - Matrix.vecMulVec s s) (hU' : Uᵀ * U = 1) (hUs : Uᵀ *ᵥ s = 0)
    (hV : V * Vᵀ = 1 - Matrix.vecMulVec s s) (hV' : Vᵀ * V = 1) (hVs : Vᵀ *ᵥ s = 0)
    (lam μ : Fin (n - 1) → ℝ) (q : ℕ) :
    cvCenteredMoment U V lam μ q =
      cvMoment U V (fun α ↦ lam α - spectralMoment lam 1)
        (fun β ↦ μ β - spectralMoment μ 1) q := by
  rw [cvCenteredMoment_def, cvMoment_def]
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun T ↦ ?_)
  dsimp only
  rw [cvCoeffRotCentered_eq_centered_eigenvalues hn hU hU' hUs hV hV' hVs lam μ T]

/-- Second centered moment in terms of uncentered moments:
$\mathbb{E}({\tt CV}_c^2) = \mathbb{E}({\tt CV}^2) - \mathbb{E}({\tt CV})^2$. -/
theorem cvCenteredMoment_two_eq {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) :
    cvCenteredMoment U V lam μ 2 = cvMoment U V lam μ 2 - cvMoment U V lam μ 1 ^ 2 := by
  rw [cvCenteredMoment_def]
  set c := cvMoment U V lam μ 1
  have hexp : ∀ T : Matrix.orthogonalGroup (Fin m) ℝ,
      cvCoeffRotCentered U V lam μ T ^ 2 =
      (cvCoeffRot U V lam μ T ^ 2 - 2 * c * cvCoeffRot U V lam μ T) + c ^ 2 := fun T ↦ by
    rw [cvCoeffRotCentered_def]
    ring
  rw [MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ hexp)]
  have hint2 := integrable_cvCoeffRot_pow U V lam μ 2
  have hint1 : MeasureTheory.Integrable
      (fun T : Matrix.orthogonalGroup (Fin m) ℝ ↦ 2 * c * cvCoeffRot U V lam μ T)
      (MeasureTheory.orthogonalHaarProbMeasure m) := by
    simpa only [pow_one] using (integrable_cvCoeffRot_pow U V lam μ 1).const_mul (2 * c)
  have hint12 : MeasureTheory.Integrable
      (fun T : Matrix.orthogonalGroup (Fin m) ℝ ↦
        cvCoeffRot U V lam μ T ^ 2 - 2 * c * cvCoeffRot U V lam μ T)
      (MeasureTheory.orthogonalHaarProbMeasure m) :=
    hint2.sub hint1
  have hintc : MeasureTheory.Integrable
      (fun _ : Matrix.orthogonalGroup (Fin m) ℝ ↦ c ^ 2)
      (MeasureTheory.orthogonalHaarProbMeasure m) :=
    MeasureTheory.integrable_const _
  rw [MeasureTheory.integral_add hint12 hintc,
    MeasureTheory.integral_sub hint2 hint1,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const]
  have hm1 : (∫ T : Matrix.orthogonalGroup (Fin m) ℝ,
      cvCoeffRot U V lam μ T ∂MeasureTheory.orthogonalHaarProbMeasure m) = c := by
    simpa only [pow_one] using (cvMoment_def U V lam μ 1).symm
  simp only [MeasureTheory.probReal_univ, one_smul, ← cvMoment_def, hm1]
  ring

/-- Second centered moment of the rotated CV coefficient:
$\mathbb{E}({\tt CV}_c^2) = \frac{2(n - 1)^2}{(n - 2)(n + 1)}
\overline{\bm{\lambda}_c^2} \overline{\bm{\mu}_c^2}$. -/
theorem cvCenteredMoment_two {n : ℕ} (hn : 3 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (lam μ : Fin (n - 1) → ℝ) :
    cvCenteredMoment U V lam μ 2 =
      2 * ((n : ℝ) - 1) ^ 2 / (((n : ℝ) - 2) * ((n : ℝ) + 1)) *
        centeredSpectralMoment lam 2 * centeredSpectralMoment μ 2 := by
  have hd : 0 < n - 1 := by omega
  have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hnp1 : (n : ℝ) + 1 ≠ 0 := by have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  rw [cvCenteredMoment_two_eq, cvMoment_two hn hjoint, cvMoment_one (by omega) hjoint,
    centeredSpectralMoment_two hd lam, centeredSpectralMoment_two hd μ, kappa2_def]
  field_simp
  ring

end FirstAndSecondMoments

end Papers.arxiv_2210_00639

