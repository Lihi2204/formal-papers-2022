module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Tsan-Cheng Yu,
   "Limit theorems for patterns in ranked tree‐child networks", arXiv:2204.07676 (v1),
   https://arxiv.org/abs/2204.07676, DOI: https://doi.org/10.1002/rsa.21177. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07676.Asymptotics
public import Papers.arxiv_2204_07676.Defs
public import Papers.arxiv_2204_07676.FrequentMeans
public import Papers.arxiv_2204_07676.FrequentRecurrence
public import Papers.arxiv_2204_07676.FrequentTollLimits
public import Papers.arxiv_2204_07676.MomentLimits
public import Papers.arxiv_2204_07676.TridentCherry

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Papers.arxiv_2204_07676.FrequentPartition

/-!
# Frequent Patterns `(c-i)` and `(c-ii)`: Isserlis Moment-Pumping and Normal Limit Laws

Formalizes the positive-semidefinite trivariate covariance matrices `sigmaC1` and `sigmaC2`, the
Isserlis eigenvalue identities, lexicographic
moment-pumping for all shifted-mean trivariate central moments, the trivariate central limit
theorems (`Proposition 3`, ), and the univariate marginal normal limit laws of
`Theorem 2(C)` for patterns `(c-i)` and `(c-ii)` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2204_07676.sigmaC1`, `Papers.arxiv_2204_07676.sigmaC1_posSemidef`,
  `Papers.arxiv_2204_07676.sigmaC2`, `Papers.arxiv_2204_07676.sigmaC2_posSemidef`.
* `Papers.arxiv_2204_07676.isserlis_eigen_sigmaC1`,
  `Papers.arxiv_2204_07676.isserlis_eigen_sigmaC2`.
* `Papers.arxiv_2204_07676.asymptoticSim_centralC1Moment`,
  `Papers.arxiv_2204_07676.asymptoticSim_centralC2Moment`.
* `Papers.arxiv_2204_07676.tendstoInDistribution_c1_trivariate_forward`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_c2_trivariate_forward`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_c1_forward`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_c2_forward`.

## Source correspondence

From `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`):
* Section 1 (`Theorem 2(C)`, ):
  `tendstoInDistribution_c1_forward`, `tendstoInDistribution_c2_forward`.
* Section 3 (`Proposition 3`, , , ,
  and the analogous proof for `(c-ii)`): `sigmaC1`, `sigmaC2`, `isserlis_eigen_sigmaC1`,
  `isserlis_eigen_sigmaC2`, `asymptoticSim_centralC1Moment`, `asymptoticSim_centralC2Moment`,
  `tendstoInDistribution_c1_trivariate_forward`, `tendstoInDistribution_c2_trivariate_forward`.

## Formalization Notes

* Section 3 (`Proposition 3`, , line 753 of `pattern-RTCN-sub.tex`): the display
  prints the prefactor `1 / n` instead of `1 / √n`; `tendstoInDistribution_c1_trivariate_forward`
  formalizes the true `1 / √n` scaling matching the variance growth `O(n)` and `Theorem 2(C)`.
* Section 3 (line 784 between  and ): the printed
  expansion of `c_{r-1, s, t+1}` contains a typographical index/sign slip that cancels in
   and `isserlis_eigen_sigmaC1`.
-/

public section

namespace Papers.arxiv_2204_07676

open Asymptotics Filter Finset FreqPart MeasureTheory PhylogeneticTree ProbabilityTheory WithLp
open scoped BigOperators Topology

/-! ### 1. Covariance Matrices `sigmaC1`, `sigmaC2` and Positive Semidefiniteness -/

/-- Exact limiting `3 × 3` covariance matrix `Σ` for `(Y_n, X_n, T_n)` in `(c-i)`
(`Proposition 3`, ). -/
noncomputable def sigmaC1 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1002796 / 203664825, 433528 / 62537475, -32 / 13377],
    ![433528 / 62537475, 4575916 / 137582445, -608 / 119119],
    ![-32 / 13377, -608 / 119119, 24 / 637]]

/-- Unfolding characterization of `sigmaC1`. -/
theorem sigmaC1_def :
    sigmaC1 =
      ![![1002796 / 203664825, 433528 / 62537475, -32 / 13377],
        ![433528 / 62537475, 4575916 / 137582445, -608 / 119119],
        ![-32 / 13377, -608 / 119119, 24 / 637]] := by rfl

/-- Exact limiting `3 × 3` covariance matrix for `(Y_n, X_n, T_n)` in `(c-ii)`. -/
noncomputable def sigmaC2 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![270496 / 203664825, 139276 / 62537475, -8 / 13377],
    ![139276 / 62537475, 2930764 / 137582445, -304 / 119119],
    ![-8 / 13377, -304 / 119119, 24 / 637]]

/-- Unfolding characterization of `sigmaC2`. -/
theorem sigmaC2_def :
    sigmaC2 =
      ![![270496 / 203664825, 139276 / 62537475, -8 / 13377],
        ![139276 / 62537475, 2930764 / 137582445, -304 / 119119],
        ![-8 / 13377, -304 / 119119, 24 / 637]] := by rfl

@[simp] theorem sigmaC1_00 : sigmaC1 0 0 = 1002796 / 203664825 := by rfl
@[simp] theorem sigmaC1_01 : sigmaC1 0 1 = 433528 / 62537475 := by rfl
@[simp] theorem sigmaC1_02 : sigmaC1 0 2 = -32 / 13377 := by rfl
@[simp] theorem sigmaC1_10 : sigmaC1 1 0 = 433528 / 62537475 := by rfl
@[simp] theorem sigmaC1_11 : sigmaC1 1 1 = 4575916 / 137582445 := by rfl
@[simp] theorem sigmaC1_12 : sigmaC1 1 2 = -608 / 119119 := by rfl
@[simp] theorem sigmaC1_20 : sigmaC1 2 0 = -32 / 13377 := by rfl
@[simp] theorem sigmaC1_21 : sigmaC1 2 1 = -608 / 119119 := by rfl
@[simp] theorem sigmaC1_22 : sigmaC1 2 2 = 24 / 637 := by rfl

@[simp] theorem sigmaC2_00 : sigmaC2 0 0 = 270496 / 203664825 := by rfl
@[simp] theorem sigmaC2_01 : sigmaC2 0 1 = 139276 / 62537475 := by rfl
@[simp] theorem sigmaC2_02 : sigmaC2 0 2 = -8 / 13377 := by rfl
@[simp] theorem sigmaC2_10 : sigmaC2 1 0 = 139276 / 62537475 := by rfl
@[simp] theorem sigmaC2_11 : sigmaC2 1 1 = 2930764 / 137582445 := by rfl
@[simp] theorem sigmaC2_12 : sigmaC2 1 2 = -304 / 119119 := by rfl
@[simp] theorem sigmaC2_20 : sigmaC2 2 0 = -8 / 13377 := by rfl
@[simp] theorem sigmaC2_21 : sigmaC2 2 1 = -304 / 119119 := by rfl
@[simp] theorem sigmaC2_22 : sigmaC2 2 2 = 24 / 637 := by rfl

private lemma quadForm_fin3 (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    star x ⬝ᵥ M.mulVec x =
      x 0 * (M 0 0 * x 0 + M 0 1 * x 1 + M 0 2 * x 2) +
      x 1 * (M 1 0 * x 0 + M 1 1 * x 1 + M 1 2 * x 2) +
      x 2 * (M 2 0 * x 0 + M 2 1 * x 1 + M 2 2 * x 2) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial]

/-- `sigmaC1` is positive semidefinite. -/
theorem sigmaC1_posSemidef : sigmaC1.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · rw [quadForm_fin3]
    simp only [sigmaC1_00, sigmaC1_01, sigmaC1_02, sigmaC1_10, sigmaC1_11, sigmaC1_12,
      sigmaC1_20, sigmaC1_21, sigmaC1_22]
    have hnn : 0 ≤ (1002796 / 203664825 : ℝ) *
          (x 0 + 66004638 / 46880713 * x 1 - 121800 / 250699 * x 2) ^ 2 +
        (5299633411252 / 225523185939975 : ℝ) *
          (x 1 - 97885187400 / 1324908352813 * x 2) ^ 2 +
        (2362205958424 / 64920509287837 : ℝ) * x 2 ^ 2 := by positivity
    have heq : x 0 * (1002796 / 203664825 * x 0 + 433528 / 62537475 * x 1 + -32 / 13377 * x 2) +
        x 1 * (433528 / 62537475 * x 0 + 4575916 / 137582445 * x 1 + -608 / 119119 * x 2) +
        x 2 * (-32 / 13377 * x 0 + -608 / 119119 * x 1 + 24 / 637 * x 2) =
        (1002796 / 203664825 : ℝ) *
          (x 0 + 66004638 / 46880713 * x 1 - 121800 / 250699 * x 2) ^ 2 +
        (5299633411252 / 225523185939975 : ℝ) *
          (x 1 - 97885187400 / 1324908352813 * x 2) ^ 2 +
        (2362205958424 / 64920509287837 : ℝ) * x 2 ^ 2 := by ring
    exact heq ▸ hnn

/-- `sigmaC2` is positive semidefinite. -/
theorem sigmaC2_posSemidef : sigmaC2.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · rw [quadForm_fin3]
    simp only [sigmaC2_00, sigmaC2_01, sigmaC2_02, sigmaC2_10, sigmaC2_11, sigmaC2_12,
      sigmaC2_20, sigmaC2_21, sigmaC2_22]
    have hnn : 0 ≤ (270496 / 203664825 : ℝ) *
          (x 0 + 21204771 / 12645688 * x 1 - 15225 / 33812 * x 2) ^ 2 +
        (267169865707 / 15208257637650 : ℝ) *
          (x 1 - 23561410950 / 267169865707 * x 2) ^ 2 +
        (487922708536 / 13091323419643 : ℝ) * x 2 ^ 2 := by positivity
    have heq : x 0 * (270496 / 203664825 * x 0 + 139276 / 62537475 * x 1 + -8 / 13377 * x 2) +
        x 1 * (139276 / 62537475 * x 0 + 2930764 / 137582445 * x 1 + -304 / 119119 * x 2) +
        x 2 * (-8 / 13377 * x 0 + -304 / 119119 * x 1 + 24 / 637 * x 2) =
        (270496 / 203664825 : ℝ) *
          (x 0 + 21204771 / 12645688 * x 1 - 15225 / 33812 * x 2) ^ 2 +
        (267169865707 / 15208257637650 : ℝ) *
          (x 1 - 23561410950 / 267169865707 * x 2) ^ 2 +
        (487922708536 / 13091323419643 : ℝ) * x 2 ^ 2 := by ring
    exact heq ▸ hnn

/-! ### 2. Isserlis Eigenvalue Identities ( and ) -/

private lemma cast_mul_pred_eq_two_choose_two (n : ℕ) :
    (n : ℝ) * ((n - 1 : ℕ) : ℝ) = 2 * (n.choose 2 : ℝ) := by
  rw [Nat.cast_choose_two]
  rcases n with _ | k
  · simp
  · push_cast; ring

private lemma isserlis_mul_second_succ_third {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.PosSemidef) (r s t : ℕ) :
    (s : ℝ) * trivariateGaussianMoment S r (s - 1) (t + 1) =
      (r : ℝ) * (s : ℝ) * S 2 0 * trivariateGaussianMoment S (r - 1) (s - 1) t +
      2 * (s.choose 2 : ℝ) * S 2 1 * trivariateGaussianMoment S r (s - 2) t +
      (s : ℝ) * (t : ℝ) * S 2 2 * trivariateGaussianMoment S r (s - 1) (t - 1) := by
  rcases s with _ | s'
  · simp
  · rw [Nat.add_sub_cancel, trivariateGaussianMoment_succ_third hS r s' t,
      show s' - 1 = s' + 1 - 2 by omega]
    have hch := cast_mul_pred_eq_two_choose_two (s' + 1)
    rw [Nat.add_sub_cancel] at hch
    linear_combination (S 2 1 * trivariateGaussianMoment S r (s' + 1 - 2) t) * hch

private lemma isserlis_mul_first_succ_third {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.PosSemidef) (r s t : ℕ) :
    (r : ℝ) * trivariateGaussianMoment S (r - 1) s (t + 1) =
      2 * (r.choose 2 : ℝ) * S 2 0 * trivariateGaussianMoment S (r - 2) s t +
      (r : ℝ) * (s : ℝ) * S 2 1 * trivariateGaussianMoment S (r - 1) (s - 1) t +
      (r : ℝ) * (t : ℝ) * S 2 2 * trivariateGaussianMoment S (r - 1) s (t - 1) := by
  rcases r with _ | r'
  · simp
  · rw [Nat.add_sub_cancel, trivariateGaussianMoment_succ_third hS r' s t,
      show r' - 1 = r' + 1 - 2 by omega]
    have hch := cast_mul_pred_eq_two_choose_two (r' + 1)
    rw [Nat.add_sub_cancel] at hch
    linear_combination (S 2 0 * trivariateGaussianMoment S (r' + 1 - 2) s t) * hch

private lemma isserlis_mul_first {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef) (r s t : ℕ) :
    (r : ℝ) * trivariateGaussianMoment S r s t =
      2 * (r.choose 2 : ℝ) * S 0 0 * trivariateGaussianMoment S (r - 2) s t +
      (r : ℝ) * (s : ℝ) * S 0 1 * trivariateGaussianMoment S (r - 1) (s - 1) t +
      (r : ℝ) * (t : ℝ) * S 0 2 * trivariateGaussianMoment S (r - 1) s (t - 1) := by
  rcases r with _ | r'
  · simp
  · rw [trivariateGaussianMoment_succ_first hS r' s t, show r' - 1 = r' + 1 - 2 by omega]
    have hch := cast_mul_pred_eq_two_choose_two (r' + 1)
    simp only [Nat.add_sub_cancel] at hch ⊢
    linear_combination (S 0 0 * trivariateGaussianMoment S (r' + 1 - 2) s t) * hch

private lemma isserlis_mul_second {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef) (r s t : ℕ) :
    (s : ℝ) * trivariateGaussianMoment S r s t =
      (r : ℝ) * (s : ℝ) * S 1 0 * trivariateGaussianMoment S (r - 1) (s - 1) t +
      2 * (s.choose 2 : ℝ) * S 1 1 * trivariateGaussianMoment S r (s - 2) t +
      (s : ℝ) * (t : ℝ) * S 1 2 * trivariateGaussianMoment S r (s - 1) (t - 1) := by
  rcases s with _ | s'
  · simp
  · rw [trivariateGaussianMoment_succ_second hS r s' t, show s' - 1 = s' + 1 - 2 by omega]
    have hch := cast_mul_pred_eq_two_choose_two (s' + 1)
    simp only [Nat.add_sub_cancel] at hch ⊢
    linear_combination (S 1 1 * trivariateGaussianMoment S r (s' + 1 - 2) t) * hch

private lemma isserlis_mul_third {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef) (r s t : ℕ) :
    (t : ℝ) * trivariateGaussianMoment S r s t =
      (r : ℝ) * (t : ℝ) * S 2 0 * trivariateGaussianMoment S (r - 1) s (t - 1) +
      (s : ℝ) * (t : ℝ) * S 2 1 * trivariateGaussianMoment S r (s - 1) (t - 1) +
      2 * (t.choose 2 : ℝ) * S 2 2 * trivariateGaussianMoment S r s (t - 2) := by
  rcases t with _ | t'
  · simp
  · rw [trivariateGaussianMoment_succ_third hS r s t', show t' - 1 = t' + 1 - 2 by omega]
    have hch := cast_mul_pred_eq_two_choose_two (t' + 1)
    simp only [Nat.add_sub_cancel] at hch ⊢
    linear_combination (S 2 2 * trivariateGaussianMoment S r s (t' + 1 - 2)) * hch

/-- **Isserlis eigenvalue identity for `(c-i)`** ( → ):
`\tilde{c}_{r, s, t} = ((29/2) r + (21/2) s + (13/2) t) c_{r, s, t}` on `sigmaC1`. -/
theorem isserlis_eigen_sigmaC1 (r s t : ℕ) :
    tildeC .c1 r s t (trivariateGaussianMoment sigmaC1) =
      ((29 / 2 : ℝ) * (r : ℝ) + (21 / 2 : ℝ) * (s : ℝ) + (13 / 2 : ℝ) * (t : ℝ)) *
        trivariateGaussianMoment sigmaC1 r s t := by
  rw [tildeC_c1,
    show 4 * (s : ℝ) * trivariateGaussianMoment sigmaC1 r (s - 1) (t + 1) =
      4 * ((s : ℝ) * trivariateGaussianMoment sigmaC1 r (s - 1) (t + 1)) by ring,
    show (8 / 7 : ℝ) * (r : ℝ) * trivariateGaussianMoment sigmaC1 (r - 1) s (t + 1) =
      (8 / 7 : ℝ) * ((r : ℝ) * trivariateGaussianMoment sigmaC1 (r - 1) s (t + 1)) by ring,
    isserlis_mul_second_succ_third sigmaC1_posSemidef,
    isserlis_mul_first_succ_third sigmaC1_posSemidef]
  have hr := isserlis_mul_first sigmaC1_posSemidef r s t
  have hs := isserlis_mul_second sigmaC1_posSemidef r s t
  have ht := isserlis_mul_third sigmaC1_posSemidef r s t
  have hcomb : ((29 / 2 : ℝ) * (r : ℝ) + (21 / 2 : ℝ) * (s : ℝ) + (13 / 2 : ℝ) * (t : ℝ)) *
      trivariateGaussianMoment sigmaC1 r s t =
      (29 / 2 : ℝ) * ((r : ℝ) * trivariateGaussianMoment sigmaC1 r s t) +
      (21 / 2 : ℝ) * ((s : ℝ) * trivariateGaussianMoment sigmaC1 r s t) +
      (13 / 2 : ℝ) * ((t : ℝ) * trivariateGaussianMoment sigmaC1 r s t) := by ring
  rw [hcomb, hr, hs, ht]
  simp only [sigmaC1_00, sigmaC1_01, sigmaC1_02, sigmaC1_10, sigmaC1_11, sigmaC1_12,
    sigmaC1_20, sigmaC1_21, sigmaC1_22]
  ring

/-- **Isserlis eigenvalue identity for `(c-ii)`**:
`\tilde{c}_{r, s, t} = ((29/2) r + (21/2) s + (13/2) t) c_{r, s, t}` on `sigmaC2`. -/
theorem isserlis_eigen_sigmaC2 (r s t : ℕ) :
    tildeC .c2 r s t (trivariateGaussianMoment sigmaC2) =
      ((29 / 2 : ℝ) * (r : ℝ) + (21 / 2 : ℝ) * (s : ℝ) + (13 / 2 : ℝ) * (t : ℝ)) *
        trivariateGaussianMoment sigmaC2 r s t := by
  rw [tildeC_c2,
    show 2 * (s : ℝ) * trivariateGaussianMoment sigmaC2 r (s - 1) (t + 1) =
      2 * ((s : ℝ) * trivariateGaussianMoment sigmaC2 r (s - 1) (t + 1)) by ring,
    show (2 / 7 : ℝ) * (r : ℝ) * trivariateGaussianMoment sigmaC2 (r - 1) s (t + 1) =
      (2 / 7 : ℝ) * ((r : ℝ) * trivariateGaussianMoment sigmaC2 (r - 1) s (t + 1)) by ring,
    isserlis_mul_second_succ_third sigmaC2_posSemidef,
    isserlis_mul_first_succ_third sigmaC2_posSemidef]
  have hr := isserlis_mul_first sigmaC2_posSemidef r s t
  have hs := isserlis_mul_second sigmaC2_posSemidef r s t
  have ht := isserlis_mul_third sigmaC2_posSemidef r s t
  have hcomb : ((29 / 2 : ℝ) * (r : ℝ) + (21 / 2 : ℝ) * (s : ℝ) + (13 / 2 : ℝ) * (t : ℝ)) *
      trivariateGaussianMoment sigmaC2 r s t =
      (29 / 2 : ℝ) * ((r : ℝ) * trivariateGaussianMoment sigmaC2 r s t) +
      (21 / 2 : ℝ) * ((s : ℝ) * trivariateGaussianMoment sigmaC2 r s t) +
      (13 / 2 : ℝ) * ((t : ℝ) * trivariateGaussianMoment sigmaC2 r s t) := by ring
  rw [hcomb, hr, hs, ht]
  simp only [sigmaC2_00, sigmaC2_01, sigmaC2_02, sigmaC2_10, sigmaC2_11, sigmaC2_12,
    sigmaC2_20, sigmaC2_21, sigmaC2_22]
  ring

/-! ### 3. Lexicographic Moment-Pumping for `(c-i)` and `(c-ii)` -/

private lemma asymptoticSim_centralCMoment (mode : CMode) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : S.PosSemidef) (hS22 : S 2 2 = 24 / 637)
    (heigen : ∀ r s t : ℕ, tildeC mode r s t (trivariateGaussianMoment S) =
      ((29 / 2 : ℝ) * (r : ℝ) + (21 / 2 : ℝ) * (s : ℝ) + (13 / 2 : ℝ) * (t : ℝ)) *
        trivariateGaussianMoment S r s t)
    (r s t : ℕ) :
    AsymptoticSim (fun n ↦ centralCMoment mode n r s t) (trivariateGaussianMoment S r s t)
      (fun n ↦ (n : ℝ) ^ (((r + s + t : ℕ) : ℝ) / 2)) := by
  have hwf : WellFounded (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) :
      (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → Prop) :=
    wellFounded_lt.prod_lex (wellFounded_lt.prod_lex wellFounded_lt)
  let P (p : ℕ × ℕ × ℕ) : Prop :=
    AsymptoticSim (fun n ↦ centralCMoment mode n p.2.1 p.1 p.2.2)
      (trivariateGaussianMoment S p.2.1 p.1 p.2.2)
      (fun n ↦ (n : ℝ) ^ (((p.2.1 + p.1 + p.2.2 : ℕ) : ℝ) / 2))
  change P (s, r, t)
  refine hwf.induction (C := P) (s, r, t) fun ⟨s, r, t⟩ ih ↦ ?_
  dsimp only [P]
  by_cases hbase : s = 0 ∧ r = 0
  · obtain ⟨rfl, rfl⟩ := hbase
    have hmom : trivariateGaussianMoment S 0 0 t =
        stdNormalMoment t * (24 / 637 : ℝ) ^ ((t : ℝ) / 2) := by
      rw [trivariateGaussianMoment_zero_zero hS t, hS22]
    rw [hmom, show 0 + 0 + t = t by omega]
    refine (asymptoticSim_tridentCentralMoment t).congr_eventually ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [centralCMoment_of_two_le mode hn, tridentCentralMoment_of_two_le hn,
      pow_zero, one_mul]
  · have hpos_sr : 1 ≤ r ∨ 1 ≤ s := by omega
    let κ : ℕ := 7 * r + 5 * s + 3 * t
    let α : ℝ := ((r + s + t : ℕ) : ℝ) / 2 - 1
    let ψ (n : ℕ) : ℝ := ∑ q ∈ lowerLexBox r s t,
      centralCMoment mode n q.1 q.2.1 q.2.2 * tollC mode r s t q.1 q.2.1 q.2.2 n
    have hrec : ∀ n : ℕ, κ + 1 ≤ n → centralCMoment mode (n + 1) r s t =
        (1 - (κ : ℝ) / (n : ℝ)) ^ 2 * centralCMoment mode n r s t + ψ n := fun n hn ↦ by
      have hn2 : 2 ≤ n := by dsimp only [κ] at hn; omega
      rw [centralCMoment_succ mode hn2 r s t]; dsimp only [κ, ψ]; push_cast; rfl
    have hψ : AsymptoticSim ψ (tildeC mode r s t (trivariateGaussianMoment S))
        (fun n ↦ (n : ℝ) ^ α) := by
      refine asymptoticSim_tollC_sum mode r s t (trivariateGaussianMoment S) fun q hq ↦ ?_
      rw [lowerLexBox_def, Finset.mem_filter] at hq
      exact ih (q.2.1, q.1, q.2.2) hq.2
    have hα_gt : -(2 * (κ : ℝ)) - 1 < α := by
      have hκ1 : (1 : ℝ) ≤ (κ : ℝ) := by
        dsimp only [κ]; exact_mod_cast (by omega : 1 ≤ 7 * r + 5 * s + 3 * t)
      have hrst : (0 : ℝ) ≤ ((r + s + t : ℕ) : ℝ) := Nat.cast_nonneg _
      dsimp only [α]; linarith
    have htrans := asymptoticSim_of_recurrence
      (φ := fun n ↦ centralCMoment mode n r s t) hα_gt hrec hψ
    have hden_eq : 2 * (κ : ℝ) + α + 1 =
        (29 / 2 : ℝ) * (r : ℝ) + (21 / 2 : ℝ) * (s : ℝ) + (13 / 2 : ℝ) * (t : ℝ) := by
      dsimp only [κ, α]; push_cast; ring
    have hden_pos :
        0 < (29 / 2 : ℝ) * (r : ℝ) + (21 / 2 : ℝ) * (s : ℝ) + (13 / 2 : ℝ) * (t : ℝ) := by
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      rcases hpos_sr with h1 | h1 <;>
        [have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr h1;
         have : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr h1] <;> linarith
    have hconst : tildeC mode r s t (trivariateGaussianMoment S) / (2 * (κ : ℝ) + α + 1) =
        trivariateGaussianMoment S r s t := by
      rw [hden_eq, heigen r s t, mul_div_cancel_left₀ _ hden_pos.ne']
    have hexp : α + 1 = ((r + s + t : ℕ) : ℝ) / 2 := by dsimp only [α]; ring
    rwa [hconst, hexp] at htrans

/-- **Shifted-mean trivariate moment asymptotics for `(c-i)`**: for all `r, s, t : ℕ`,
`E[(Y_n - τ_n)^r (X_n - ρ_n)^s (T_n - μ_n)^t] ~ c_{r,s,t} n^{(r+s+t)/2}` where `c_{r,s,t}` is
the corresponding mixed moment of `N(0, sigmaC1)`. -/
theorem asymptoticSim_centralC1Moment (r s t : ℕ) :
    AsymptoticSim (fun n ↦ centralC1Moment n r s t)
      (trivariateGaussianMoment sigmaC1 r s t)
      (fun n ↦ (n : ℝ) ^ (((r + s + t : ℕ) : ℝ) / 2)) := by
  have heq (n : ℕ) : centralC1Moment n r s t = centralCMoment .c1 n r s t := by
    simp only [centralC1Moment_def, centralCMoment_def, meanY_c1, meanX_c1,
      countOverlapC_c1, countC_c1]
  exact (asymptoticSim_centralCMoment .c1 sigmaC1 sigmaC1_posSemidef sigmaC1_22
    isserlis_eigen_sigmaC1 r s t).congr_eventually (Eventually.of_forall fun n ↦ (heq n).symm)

/-- **Shifted-mean trivariate moment asymptotics for `(c-ii)`**: for all `r, s, t : ℕ`,
`E[(Y_n - τ_n)^r (X_n - ρ_n)^s (T_n - μ_n)^t] ~ c_{r,s,t} n^{(r+s+t)/2}` where `c_{r,s,t}` is
the corresponding mixed moment of `N(0, sigmaC2)`. -/
theorem asymptoticSim_centralC2Moment (r s t : ℕ) :
    AsymptoticSim (fun n ↦ centralC2Moment n r s t)
      (trivariateGaussianMoment sigmaC2 r s t)
      (fun n ↦ (n : ℝ) ^ (((r + s + t : ℕ) : ℝ) / 2)) := by
  have heq (n : ℕ) : centralC2Moment n r s t = centralCMoment .c2 n r s t := by
    simp only [centralC2Moment_def, centralCMoment_def, meanY_c2, meanX_c2,
      countOverlapC_c2, countC_c2]
  exact (asymptoticSim_centralCMoment .c2 sigmaC2 sigmaC2_posSemidef sigmaC2_22
    isserlis_eigen_sigmaC2 r s t).congr_eventually (Eventually.of_forall fun n ↦ (heq n).symm)

/-! ### 4. Trivariate CLTs (Proposition 3) and Marginal CLTs (Theorem 2(C)) -/

private lemma scaledVec_moment_eq {n : ℕ} (hn : 2 ≤ n) (Y X T : ForwardHistory n → ℝ)
    (r s t : ℕ) :
    (∫ h, ((1 / Real.sqrt (n : ℝ)) • toLp 2 ![Y h, X h, T h]) 0 ^ r *
        ((1 / Real.sqrt (n : ℝ)) • toLp 2 ![Y h, X h, T h]) 1 ^ s *
        ((1 / Real.sqrt (n : ℝ)) • toLp 2 ![Y h, X h, T h]) 2 ^ t ∂(forwardMeasure ⟨n, hn⟩)) =
      (∫ h, Y h ^ r * X h ^ s * T h ^ t ∂(forwardMeasure ⟨n, hn⟩)) /
        (n : ℝ) ^ (((r + s + t : ℕ) : ℝ) / 2) := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (1 / Real.sqrt (n : ℝ)) ^ r * (1 / Real.sqrt (n : ℝ)) ^ s *
      (1 / Real.sqrt (n : ℝ)) ^ t = ((n : ℝ) ^ (((r + s + t : ℕ) : ℝ) / 2))⁻¹ := by
    rw [one_div, inv_pow, inv_pow, inv_pow, ← mul_inv, ← mul_inv, ← pow_add, ← pow_add,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
      show (1 / 2 : ℝ) * ((r + s + t : ℕ) : ℝ) = ((r + s + t : ℕ) : ℝ) / 2 by ring]
  have hint (h : ForwardHistory n) :
      ((1 / Real.sqrt (n : ℝ)) • toLp 2 ![Y h, X h, T h]) 0 ^ r *
        ((1 / Real.sqrt (n : ℝ)) • toLp 2 ![Y h, X h, T h]) 1 ^ s *
        ((1 / Real.sqrt (n : ℝ)) • toLp 2 ![Y h, X h, T h]) 2 ^ t =
      ((n : ℝ) ^ (((r + s + t : ℕ) : ℝ) / 2))⁻¹ * (Y h ^ r * X h ^ s * T h ^ t) := by
    simp only [PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_pow]
    linear_combination (Y h ^ r * X h ^ s * T h ^ t) * hpow
  simp_rw [hint, integral_const_mul, div_eq_inv_mul]

/-- **Proposition 3 on `ForwardHistory`** (with exact `1 / √n` scaling):
`(1 / √n) • (Y_n - E[Y_n], X_n - E[X_n], T_n - E[T_n])` converges in distribution to the
trivariate centered Gaussian `N(0, sigmaC1)`. -/
theorem tendstoInDistribution_c1_trivariate_forward :
    TendstoInDistribution
      (fun (n : NatGe2) (h : ForwardHistory n.1) ↦
        (1 / Real.sqrt (n.1 : ℝ)) •
          toLp 2 ![((countOverlapC1 h : ℝ) - meanOverlapC1 n.1),
            ((countC1 h : ℝ) - meanC1 n.1), ((tridentCount h : ℝ) - tridentMean n.1)])
      atTop id forwardMeasure (ProbabilityTheory.multivariateGaussian 0 sigmaC1) := by
  refine tendstoInDistribution_multivariateGaussian_fin3
    (fun _ ↦ Measurable.of_discrete.aemeasurable) sigmaC1
    (fun _ _ _ ↦ Eventually.of_forall fun _ ↦ Integrable.of_finite) fun r s t ↦ ?_
  have hsim := (asymptoticSim_iff_tendsto_div ((eventually_ge_atTop 1).mono fun n hn ↦
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne')).mp (asymptoticSim_centralC1Moment r s t)
  refine (tendsto_natGe2_atTop_iff.mpr hsim).congr fun ⟨v, hv⟩ ↦ ?_
  dsimp only
  rw [scaledVec_moment_eq hv, centralC1Moment_def]
  simp only [hv, ↓reduceDIte]

/-- Trivariate centered Gaussian CLT on `ForwardHistory` for pattern `(c-ii)` with covariance
`sigmaC2`. -/
theorem tendstoInDistribution_c2_trivariate_forward :
    TendstoInDistribution
      (fun (n : NatGe2) (h : ForwardHistory n.1) ↦
        (1 / Real.sqrt (n.1 : ℝ)) •
          toLp 2 ![((countOverlapC2 h : ℝ) - meanOverlapC2 n.1),
            ((countC2 h : ℝ) - meanC2 n.1), ((tridentCount h : ℝ) - tridentMean n.1)])
      atTop id forwardMeasure (ProbabilityTheory.multivariateGaussian 0 sigmaC2) := by
  refine tendstoInDistribution_multivariateGaussian_fin3
    (fun _ ↦ Measurable.of_discrete.aemeasurable) sigmaC2
    (fun _ _ _ ↦ Eventually.of_forall fun _ ↦ Integrable.of_finite) fun r s t ↦ ?_
  have hsim := (asymptoticSim_iff_tendsto_div ((eventually_ge_atTop 1).mono fun n hn ↦
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne')).mp (asymptoticSim_centralC2Moment r s t)
  refine (tendsto_natGe2_atTop_iff.mpr hsim).congr fun ⟨v, hv⟩ ↦ ?_
  dsimp only
  rw [scaledVec_moment_eq hv, centralC2Moment_def]
  simp only [hv, ↓reduceDIte]

private lemma tendsto_inv_sqrt : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    tendsto_natCast_atTop_atTop).congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  dsimp only [Function.comp_def]
  rw [Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow, inv_eq_one_div]

/-- **Theorem 2(C) for pattern `(c-i)` on `ForwardHistory`**:
`((countC1 h : ℝ) - (4 / 77) * n) / (√(4575916 / 137582445) * √n)` converges in distribution
to `N(0, 1)`. -/
theorem tendstoInDistribution_c1_forward :
    TendstoInDistribution
      (fun (n : NatGe2) (h : ForwardHistory n.1) ↦
        ((countC1 h : ℝ) - (4 / 77 : ℝ) * (n.1 : ℝ)) /
          (Real.sqrt (4575916 / 137582445) * Real.sqrt (n.1 : ℝ)))
      atTop id forwardMeasure (ProbabilityTheory.gaussianReal 0 1) := by
  let σ : ℝ := Real.sqrt (4575916 / 137582445)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by norm_num)
  have hcoord := tendstoInDistribution_coord1_of_multivariateGaussian_fin3 sigmaC1_posSemidef
    (by simp only [sigmaC1_11]; norm_num) tendstoInDistribution_c1_trivariate_forward
  have hfn : (fun (n : NatGe2) (h : ForwardHistory n.1) ↦
        ((1 / Real.sqrt (n.1 : ℝ)) •
          toLp 2 ![((countOverlapC1 h : ℝ) - meanOverlapC1 n.1),
            ((countC1 h : ℝ) - meanC1 n.1), ((tridentCount h : ℝ) - tridentMean n.1)]) 1 /
          Real.sqrt (sigmaC1 1 1)) =
      fun (n : NatGe2) (h : ForwardHistory n.1) ↦
        ((countC1 h : ℝ) - meanC1 n.1) / (σ * Real.sqrt (n.1 : ℝ)) := by
    ext n h
    simp only [σ, sigmaC1_11, PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, one_div]
    ring
  have hclt : TendstoInDistribution
      (fun (n : NatGe2) (h : ForwardHistory n.1) ↦
        ((countC1 h : ℝ) - meanC1 n.1) / (σ * Real.sqrt (n.1 : ℝ)))
      atTop id forwardMeasure (ProbabilityTheory.gaussianReal 0 1) := by
    rwa [hfn] at hcoord
  have hshift : Tendsto (fun n : NatGe2 ↦
      (meanC1 n.1 - (4 / 77 : ℝ) * (n.1 : ℝ)) / Real.sqrt (n.1 : ℝ)) atTop (𝓝 0) := by
    obtain ⟨lam, hlam, hlam0⟩ := exists_hasCompleteAsymptoticExpansion_meanC1_div
    have hbdd := hlam0 ▸ hlam.tendsto_mul_sub_lam_zero
    have hmul := hbdd.mul tendsto_inv_sqrt
    rw [mul_zero] at hmul
    have hlim : Tendsto (fun k : ℕ ↦
        (meanC1 k - (4 / 77 : ℝ) * (k : ℝ)) / Real.sqrt (k : ℝ)) atTop (𝓝 0) :=
      hmul.congr' <| (eventually_ge_atTop 1).mono fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only; field_simp [hn0]
    exact tendsto_natGe2_atTop_iff.mpr hlim
  exact tendstoInDistribution_shift_mean_real hσ hclt hshift

/-- **Theorem 2(C) for pattern `(c-ii)` on `ForwardHistory`**:
`((countC2 h : ℝ) - (2 / 77) * n) / (√(2930764 / 137582445) * √n)` converges in distribution
to `N(0, 1)`. -/
theorem tendstoInDistribution_c2_forward :
    TendstoInDistribution
      (fun (n : NatGe2) (h : ForwardHistory n.1) ↦
        ((countC2 h : ℝ) - (2 / 77 : ℝ) * (n.1 : ℝ)) /
          (Real.sqrt (2930764 / 137582445) * Real.sqrt (n.1 : ℝ)))
      atTop id forwardMeasure (ProbabilityTheory.gaussianReal 0 1) := by
  let σ : ℝ := Real.sqrt (2930764 / 137582445)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by norm_num)
  have hcoord := tendstoInDistribution_coord1_of_multivariateGaussian_fin3 sigmaC2_posSemidef
    (by simp only [sigmaC2_11]; norm_num) tendstoInDistribution_c2_trivariate_forward
  have hfn : (fun (n : NatGe2) (h : ForwardHistory n.1) ↦
        ((1 / Real.sqrt (n.1 : ℝ)) •
          toLp 2 ![((countOverlapC2 h : ℝ) - meanOverlapC2 n.1),
            ((countC2 h : ℝ) - meanC2 n.1), ((tridentCount h : ℝ) - tridentMean n.1)]) 1 /
          Real.sqrt (sigmaC2 1 1)) =
      fun (n : NatGe2) (h : ForwardHistory n.1) ↦
        ((countC2 h : ℝ) - meanC2 n.1) / (σ * Real.sqrt (n.1 : ℝ)) := by
    ext n h
    simp only [σ, sigmaC2_11, PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, one_div]
    ring
  have hclt : TendstoInDistribution
      (fun (n : NatGe2) (h : ForwardHistory n.1) ↦
        ((countC2 h : ℝ) - meanC2 n.1) / (σ * Real.sqrt (n.1 : ℝ)))
      atTop id forwardMeasure (ProbabilityTheory.gaussianReal 0 1) := by
    rwa [hfn] at hcoord
  have hshift : Tendsto (fun n : NatGe2 ↦
      (meanC2 n.1 - (2 / 77 : ℝ) * (n.1 : ℝ)) / Real.sqrt (n.1 : ℝ)) atTop (𝓝 0) := by
    obtain ⟨lam, hlam, hlam0⟩ := exists_hasCompleteAsymptoticExpansion_meanC2_div
    have hbdd := hlam0 ▸ hlam.tendsto_mul_sub_lam_zero
    have hmul := hbdd.mul tendsto_inv_sqrt
    rw [mul_zero] at hmul
    have hlim : Tendsto (fun k : ℕ ↦
        (meanC2 k - (2 / 77 : ℝ) * (k : ℝ)) / Real.sqrt (k : ℝ)) atTop (𝓝 0) :=
      hmul.congr' <| (eventually_ge_atTop 1).mono fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only; field_simp [hn0]
    exact tendsto_natGe2_atTop_iff.mpr hlim
  exact tendstoInDistribution_shift_mean_real hσ hclt hshift

end Papers.arxiv_2204_07676
