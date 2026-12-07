module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliane Rosemeier, Terry Haut, Beth
   Wingate, "Multilevel Parareal Algorithm with Averaging for Oscillatory Problems",
   arXiv:2211.17239, https://arxiv.org/abs/2211.17239, DOI: https://doi.org/10.1137/23m1547123.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Parareal
public import Papers.arxiv_2211_17239.Defs
public import TauCeti.Dynamics.Flow.TimeDependent

import PaperLib.NumericalAnalysis.TimeIntegration.ModulationStability
import PaperLib.NumericalAnalysis.TimeIntegration.Parareal.Convergence
import PaperLib.NumericalAnalysis.TimeIntegration.Parareal.Recurrence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix A Recurrence Lemmas and Two-Level Parareal Convergence (`arXiv:2211.17239v4`)

Formalization of Appendix A (Lemmas A.1–A.4) and the two-level Parareal convergence theory
(Theorems 3.1, 3.2, and 3.3, together with a general `(α, β, γ, δ₀)` two-level helper and
non-vacuity oscillatory ODE witnesses) from Rosemeier, Haut, and Wingate,
*"Multilevel Parareal Algorithm with Averaging for Oscillatory Problems"* (`arXiv:2211.17239v4`)
under standard Lean axioms:

1. **Appendix A recurrence and binomial generating-function estimates**:
   - `lemma_A1_recurrence`, `lemma_A1_recurrence_lt`.
   - `lemma_A2_binomial_bound_one`.
   - `lemma_A3_binomial_bound_two`.
   - `lemma_A4_multilevel_induction`.
2. **Two-level exact-fine and averaged Parareal estimates**:
   - `thm_3_1_standard_two_level`, `thm_3_1_standard_two_level_of_le`
     (Theorem 3.1, Gander–Hairer superlinear bound).
   - `scaledFlowStep`, `averagingTwoLevelConst`, `thm_3_2_two_level_averaging_const`,
     `thm_3_2_two_level_averaging` (Theorem 3.2, two-level averaging theorem citing
     Peddle–Haut–Wingate on genuine `TauCeti.timeDependentFlow` and
     `NumericalAnalysis.averagedVecField`).
3. **Two-level Parareal with non-exact fine propagator (repaired `U_n^k`)**:
   - `thm_3_3_two_level_nonexact_binomial`, `thm_3_3_two_level_nonexact`,
     `thm_3_3_two_level_nonexact_of_le`.
4. **General two-level binomial helper and non-vacuity ODE witnesses**:
   - `two_level_parareal_general_binom_le` for arbitrary parameters `(α, β, γ, δ₀)`.
   - `oscillatory_two_level_averaging_witness` and `oscillatory_two_level_nonexact_witness` on
     `N τ x = Real.cos τ * Real.sin x`.

## Source correspondence

- `version2.tex`:
  - `L298-306` (Theorem 3.1): `thm_3_1_standard_two_level`,
    `thm_3_1_standard_two_level_of_le`.
  - `L309-325` (Theorem 3.2): `thm_3_2_two_level_averaging_const`,
    `thm_3_2_two_level_averaging`.
  - `L341-354` (Theorem 3.3):
    `thm_3_3_two_level_nonexact_binomial`, `thm_3_3_two_level_nonexact`,
    `thm_3_3_two_level_nonexact_of_le`.
  - `L1101-1114` (Lemma A.1): `lemma_A1_recurrence`,
    `lemma_A1_recurrence_lt`.
  - `L1170-1179` (Lemma A.2):
    `lemma_A2_binomial_bound_one`.
  - `L1207-1216` (Lemma A.3):
    `lemma_A3_binomial_bound_two`.
  - `L1316-1328` (Lemma A.4): `lemma_A4_multilevel_induction`.

## Formalization Notes

- In Theorem 3.2 (`version2.tex`, `L309-325`), `thm_3_2_two_level_averaging_const` and
  `thm_3_2_two_level_averaging` explicitly assume spatial `C^{1,1}` bounds `(M, K₁, K₂)` on `N`,
  matching Appendix B Lemma B.2 (`L1685-1748`); see
  `erratum_thm_3_2_lipschitz_only_M1_counterexample` in `ErrataCounterexamples.lean` and
  `README.md#formalization-notes`.
- In Theorem 3.3 (`version2.tex`, `L348-351`), the
  source prints `U_n^{k+1}` on the left-hand side while the right-hand side and proof (`L413-420`)
  bound the `k`-th iterate `U_n^k` (with exponent `k_1` printed instead of `k` in `L350`);
  formalized here for `U_n^k` (`pararealIter G P₀ u₀ (seqTraj G u₀) k n`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2211_17239

open NumericalAnalysis NumericalAnalysis.Parareal

/-! ### 1. Appendix A Recurrence and Generating-Function Lemmas -/

section AppendixALemmas

/-- Closed-form binomial-plus-defect upper bound on a two-parameter sequence `e n k`
satisfying the discrete Parareal error recurrence up to horizon `N`, yielding an explicit
mean-value parameter `α₀ ∈ Set.Icc 0 α`. -/
theorem lemma_A1_recurrence {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 1 ≤ β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) {e : ℕ → ℕ → ℝ} {N : ℕ} (h0 : ∀ k, e 0 k ≤ 0)
    (hk0 : ∀ n < N, e (n + 1) 0 ≤ γ + β * e n 0)
    (hstep : ∀ n < N, ∀ k, e (n + 1) (k + 1) ≤ α * e n k + β * e n (k + 1) + δ)
    {n : ℕ} (hn : n ≤ N) (k : ℕ) :
    ∃ α₀ ∈ Set.Icc 0 α,
      e n k ≤ (n.choose (k + 1) : ℝ) * γ * α ^ k * β ^ (n - k - 1) +
        (n : ℝ) * δ * β ^ (n - 1) * (1 + α₀) ^ (n - 1) := by
  have hcomp := le_pararealRecurrence_of_le hα (by linarith) h0 hk0 hstep hn k
  obtain ⟨α₀, hα₀, hrec⟩ := pararealRecurrence_le hα hβ hγ hδ n k
  exact ⟨α₀, hα₀, hcomp.trans hrec⟩

/-- Equality-recurrence form of the two-parameter Parareal error bound when `k < n`, including
strict positivity of the binomial coefficient `n.choose (k + 1)`. -/
theorem lemma_A1_recurrence_lt {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 1 ≤ β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) {e : ℕ → ℕ → ℝ} {δSeq : ℕ → ℝ} (hδ_pos : ∀ m, 1 ≤ m → δSeq m = δ)
    (h0 : ∀ k, e 0 k = 0) {n k : ℕ} (hk0 : ∀ m < n, e (m + 1) 0 = γ + β * e m 0)
    (hstep : ∀ m < n, ∀ j, e (m + 1) (j + 1) = α * e m j + β * e m (j + 1) + δSeq (m + 1))
    (hk : k < n) :
    ∃ α₀ ∈ Set.Icc 0 α,
      e n k ≤ (n.choose (k + 1) : ℝ) * γ * α ^ k * β ^ (n - k - 1) +
        (n : ℝ) * δ * β ^ (n - 1) * (1 + α₀) ^ (n - 1) ∧
      1 ≤ n.choose (k + 1) := by
  obtain ⟨α₀, hα₀, hbd⟩ := lemma_A1_recurrence hα hβ hγ hδ
    (fun j ↦ (h0 j).le) (fun m hm ↦ (hk0 m hm).le)
    (fun m hm j ↦ (hstep m hm j).le.trans_eq (by rw [hδ_pos (m + 1) (by omega)])) le_rfl k
  exact ⟨α₀, hα₀, hbd, Nat.choose_pos hk⟩

/-- First generating-function binomial bound comparing
`γ * α ^ k * ζ ^ (k + 1) / ((1 - ζ) * (1 - β * ζ) ^ (k + 1))` against the shifted negative
binomial series for `1 ≤ β` and `0 < ζ < 1 / β`. -/
theorem lemma_A2_binomial_bound_one {α β γ ζ : ℝ} (hβ : 1 ≤ β) (hζ₀ : 0 < ζ)
    (hζ₁ : ζ < 1 / β) (hγ : 0 ≤ γ) (hα : 0 ≤ α) (k : ℕ) :
    γ * α ^ k * ζ ^ (k + 1) / ((1 - ζ) * (1 - β * ζ) ^ (k + 1)) ≤
      ∑' j, if k + 1 ≤ j then
        (j.choose (k + 1) : ℝ) * γ * α ^ k * β ^ (j - k - 1) * ζ ^ j else 0 := by
  have hβ_pos : 0 < β := by linarith
  have hβζ : β * ζ < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hβ_pos).mp (by simpa [one_div] using hζ₁)
  exact binomial_bound_one hβ hζ₀ hβζ hγ hα k

/-- Second generating-function binomial bound estimating the geometric sum over `r < k` by a
power series with per-index mean-value constants `α₀ n ∈ Set.Icc 0 α`. -/
theorem lemma_A3_binomial_bound_two {α β δ ζ : ℝ} (hβ : 1 ≤ β) (hζ : 0 < ζ)
    (hβζ : β * ζ < 1) (hαζ : α * ζ / (1 - β * ζ) < 1) (hα : 0 ≤ α) (hδ : 0 ≤ δ) (k : ℕ) :
    ∃ α₀ : ℕ → ℝ, (∀ n, α₀ n ∈ Set.Icc 0 α) ∧
      δ * ζ / (1 - ζ) * ∑ r ∈ Finset.range k, (α * ζ) ^ r / (1 - β * ζ) ^ (r + 1) ≤
        ∑' n : ℕ, if 1 ≤ n then
          (n : ℝ) * δ * β ^ (n - 1) * (1 + α₀ n) ^ (n - 1) * ζ ^ n else 0 := by
  exact binomial_bound_two hβ hζ hβζ hαζ hα hδ k

private lemma multilevel_unroll_step_aux (E A : ℕ → ℝ) (δ₀ : ℝ) (l : ℕ) :
    E (l + 1) + A (l + 1) *
        (∑ j ∈ Finset.Icc 1 l, E j * ∏ m ∈ Finset.Icc (j + 1) l, A m +
          δ₀ * ∏ j ∈ Finset.Icc 1 l, A j) =
      ∑ j ∈ Finset.Icc 1 (l + 1), E j * ∏ m ∈ Finset.Icc (j + 1) (l + 1), A m +
        δ₀ * ∏ j ∈ Finset.Icc 1 (l + 1), A j := by
  rw [mul_add, Finset.mul_sum, Finset.sum_Icc_succ_top (by omega : 1 ≤ l + 1),
    Finset.prod_Icc_succ_top (by omega : 1 ≤ l + 1),
    Finset.Icc_eq_empty (by omega : ¬ l + 1 + 1 ≤ l + 1), Finset.prod_empty, mul_one,
    ← add_assoc]
  congr 1
  · rw [add_comm (E (l + 1)), add_left_inj]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_of_lt (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))]
    ring
  · ring

/-- Multi-level error unrolling across levels `1, ..., l` for every step `n ≤ N` from the
one-level recurrence `e (l + 1) n ≤ E (l + 1) + A (l + 1) * e l N`. -/
theorem lemma_A4_multilevel_induction {e : ℕ → ℕ → ℝ} {E A : ℕ → ℝ} {δ₀ : ℝ} {N : ℕ}
    (he0 : ∀ n ≤ N, e 0 n ≤ δ₀) (hA : ∀ l, 0 ≤ A (l + 1))
    (hstep : ∀ l n, n ≤ N → e (l + 1) n ≤ E (l + 1) + A (l + 1) * e l N)
    (l : ℕ) {n : ℕ} (hn : n ≤ N) :
    e l n ≤
      ∑ j ∈ Finset.Icc 1 l, E j * ∏ m ∈ Finset.Icc (j + 1) l, A m +
        δ₀ * ∏ j ∈ Finset.Icc 1 l, A j := by
  cases l with
  | zero => simpa using he0 n hn
  | succ l =>
    have htop := hstep l n hn
    have hbot := multilevel_induction_le (he0 N le_rfl) hA hstep l
    have hmul : E (l + 1) + A (l + 1) * e l N ≤
        E (l + 1) + A (l + 1) *
          (∑ j ∈ Finset.Icc 1 l, E j * ∏ m ∈ Finset.Icc (j + 1) l, A m +
            δ₀ * ∏ j ∈ Finset.Icc 1 l, A j) := by
      gcongr; exact hA l
    exact (htop.trans hmul).trans_eq (multilevel_unroll_step_aux E A δ₀ l)

end AppendixALemmas

/-! ### 2. Two-Level Exact-Fine Convergence (Gander–Hairer) -/

section Theorem31

/-- Standard two-level Parareal convergence bound with exact fine solver `exactStep` over coarse
time steps of size `ΔT₁`, valid for all `n, k : ℕ`. -/
theorem thm_3_1_standard_two_level {E : Type*} [NormedAddCommGroup E]
    (G exactStep : ℕ → E → E) (u₀ : E) (p₁ n k : ℕ) {C₁ C₂ C₃ ΔT₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hΔT : 0 ≤ ΔT₁)
    (hG_lip : ∀ m < n, ∀ x y : E, ‖G m x - G m y‖ ≤ (1 + C₂ * ΔT₁) * ‖x - y‖)
    (hdiff_lip : ∀ m < n, ∀ x y : E,
      ‖(exactStep m x - G m x) - (exactStep m y - G m y)‖ ≤ C₁ * ΔT₁ ^ (p₁ + 1) * ‖x - y‖)
    (hloc : ∀ m < n,
      ‖exactStep m (seqTraj exactStep u₀ m) - G m (seqTraj exactStep u₀ m)‖ ≤
        C₃ * ΔT₁ ^ (p₁ + 1)) :
    ‖pararealIter G exactStep u₀ (seqTraj G u₀) k n - seqTraj exactStep u₀ n‖ ≤
      C₃ * C₁ ^ k * ((n : ℝ) * ΔT₁) ^ (k + 1) / ((k + 1).factorial : ℝ) *
        Real.exp (C₂ * (((n - k - 1 : ℕ) : ℝ) * ΔT₁)) * ΔT₁ ^ (p₁ * (k + 1)) := by
  refine (norm_pararealIter_sub_exactFine_le G exactStep u₀ p₁ n k hC₁ hC₂ hC₃ hΔT
    hG_lip hdiff_lip hloc).trans_eq ?_
  rw [mul_pow, ← pow_mul, mul_assoc C₂]
  ring

/-- Standard two-level Parareal convergence bound written in terms of the grid points
`T_n = n * ΔT₁` and `T_{k+1} = (k + 1) * ΔT₁` under `k + 1 ≤ n`. -/
theorem thm_3_1_standard_two_level_of_le {E : Type*} [NormedAddCommGroup E]
    (G exactStep : ℕ → E → E) (u₀ : E) (p₁ n k : ℕ) {C₁ C₂ C₃ ΔT₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hΔT : 0 ≤ ΔT₁) (hk : k + 1 ≤ n)
    (hG_lip : ∀ m < n, ∀ x y : E, ‖G m x - G m y‖ ≤ (1 + C₂ * ΔT₁) * ‖x - y‖)
    (hdiff_lip : ∀ m < n, ∀ x y : E,
      ‖(exactStep m x - G m x) - (exactStep m y - G m y)‖ ≤ C₁ * ΔT₁ ^ (p₁ + 1) * ‖x - y‖)
    (hloc : ∀ m < n,
      ‖exactStep m (seqTraj exactStep u₀ m) - G m (seqTraj exactStep u₀ m)‖ ≤
        C₃ * ΔT₁ ^ (p₁ + 1)) :
    let Tₙ : ℝ := (n : ℝ) * ΔT₁
    let Tₖ : ℝ := ((k + 1 : ℕ) : ℝ) * ΔT₁
    ‖pararealIter G exactStep u₀ (seqTraj G u₀) k n - seqTraj exactStep u₀ n‖ ≤
      C₃ * C₁ ^ k * Tₙ ^ (k + 1) / ((k + 1).factorial : ℝ) *
        Real.exp (C₂ * (Tₙ - Tₖ)) * ΔT₁ ^ (p₁ * (k + 1)) := by
  have h := thm_3_1_standard_two_level G exactStep u₀ p₁ n k hC₁ hC₂ hC₃ hΔT
    hG_lip hdiff_lip hloc
  have hcast : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - ((k + 1 : ℕ) : ℝ) := by
    rw [show n - k - 1 = n - (k + 1) by omega, Nat.cast_sub hk]
  simpa [hcast, sub_mul] using h

end Theorem31

/-! ### 3. Two-Level Parareal with Averaging (Peddle–Haut–Wingate) -/

section Theorem32

/-- One physical-time step of length `ΔT` from `m * ΔT` to `(m + 1) * ΔT` for the
time-dependent flow of `t x ↦ v (t / ε) x`. -/
noncomputable def scaledFlowStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v : ℝ → E → E) (ε : ℝ) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension fun t x ↦ v (t / ε) x))
    (ΔT : ℝ) (m : ℕ) (x : E) : E :=
  TauCeti.timeDependentFlow (fun t y ↦ v (t / ε) y) hv
    ((m : ℝ) * ΔT) (((m + 1 : ℕ) : ℝ) * ΔT) x

lemma scaledFlowStep_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v : ℝ → E → E) (ε : ℝ) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension fun t x ↦ v (t / ε) x))
    (ΔT : ℝ) (m : ℕ) (x : E) :
    scaledFlowStep v ε hv ΔT m x =
      TauCeti.timeDependentFlow (fun t y ↦ v (t / ε) y) hv
        ((m : ℝ) * ΔT) (((m + 1 : ℕ) : ℝ) * ΔT) x := by rfl

@[simp, grind =]
lemma scaledFlowStep_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v : ℝ → E → E) (ε : ℝ) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension fun t x ↦ v (t / ε) x))
    (ΔT : ℝ) (m : ℕ) (x : E) :
    scaledFlowStep v ε hv ΔT m x =
      TauCeti.timeDependentFlow (fun t y ↦ v (t / ε) y) hv
        ((m : ℝ) * ΔT) (((m + 1 : ℕ) : ℝ) * ΔT) x := by rfl

private lemma lipschitzWith_slowRescaled_of_phys {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (N : ℝ → E → E) {ε : ℝ} (hε : 0 < ε) {K : ℝ≥0}
    (hphys : LipschitzWith K (TauCeti.timeDependentSuspension fun t x ↦ N (t / ε) x)) :
    LipschitzWith (Real.toNNReal ε * K * max (Real.toNNReal ε) 1)
      (TauCeti.timeDependentSuspension (slowRescaledVecField N ε)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  rintro ⟨τ₁, x₁⟩ ⟨τ₂, x₂⟩
  rw [TauCeti.timeDependentSuspension_apply, TauCeti.timeDependentSuspension_apply,
    Prod.dist_eq, dist_self, max_eq_right dist_nonneg, slowRescaledVecField_apply,
    slowRescaledVecField_apply, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hε.le,
    ← dist_eq_norm]
  have hbase := hphys.dist_le_mul (ε * τ₁, x₁) (ε * τ₂, x₂)
  rw [TauCeti.timeDependentSuspension_apply, TauCeti.timeDependentSuspension_apply,
    Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
    mul_div_cancel_left₀ _ hε.ne', mul_div_cancel_left₀ _ hε.ne'] at hbase
  have hdist_le : dist (ε * τ₁, x₁) (ε * τ₂, x₂) ≤ max ε 1 * dist (τ₁, x₁) (τ₂, x₂) := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hε]
    exact max_le
      (le_trans (mul_le_mul_of_nonneg_right (le_max_left ε 1) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (le_max_of_le_right zero_le_one)))
      (le_trans (le_mul_of_one_le_left dist_nonneg (le_max_right ε 1))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (le_max_of_le_right zero_le_one)))
  calc ε * dist (N τ₁ x₁) (N τ₂ x₂)
      ≤ ε * ((K : ℝ) * dist (ε * τ₁, x₁) (ε * τ₂, x₂)) :=
        mul_le_mul_of_nonneg_left hbase hε.le
    _ ≤ ε * ((K : ℝ) * (max ε 1 * dist (τ₁, x₁) (τ₂, x₂))) := by gcongr
    _ = ((Real.toNNReal ε * K * max (Real.toNNReal ε) 1 : ℝ≥0) : ℝ) *
          dist (τ₁, x₁) (τ₂, x₂) := by
        simp only [NNReal.coe_mul, NNReal.coe_max, NNReal.coe_one, Real.coe_toNNReal _ hε.le]
        ring

private lemma seqTraj_scaledFlowStep_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v : ℝ → E → E) (ε : ℝ) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension fun t x ↦ v (t / ε) x))
    (ΔT : ℝ) (u₀ : E) (m : ℕ) :
    seqTraj (scaledFlowStep v ε hv ΔT) u₀ m =
      TauCeti.timeDependentFlow (fun t y ↦ v (t / ε) y) hv 0 ((m : ℝ) * ΔT) u₀ := by
  induction m with
  | zero => simp [TauCeti.timeDependentFlow_self]
  | succ m ih =>
    rw [seqTraj_succ, scaledFlowStep_apply, ih]
    exact TauCeti.timeDependentFlow_trans _ hv 0 ((m : ℝ) * ΔT) (((m + 1 : ℕ) : ℝ) * ΔT) u₀

private lemma norm_seqTraj_avg_sub_phys_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (N : ℝ → E → E) {T ΔT ε η M K₁ : ℝ} {n : ℕ}
    {K_phys K_avg K_slow K_slow_avg : ℝ≥0}
    (hΔT : 0 ≤ ΔT) (hε : 0 < ε) (hη : 0 ≤ η) (hM : 0 ≤ M) (hK₁ : 0 ≤ K₁)
    (hnT : (n : ℝ) * ΔT ≤ T)
    (hphys : LipschitzWith K_phys (TauCeti.timeDependentSuspension fun t x ↦ N (t / ε) x))
    (hphys_avg : LipschitzWith K_avg
      (TauCeti.timeDependentSuspension fun t x ↦ averagedVecField N η (t / ε) x))
    (hslow : LipschitzWith K_slow (TauCeti.timeDependentSuspension (slowRescaledVecField N ε)))
    (hslow_avg : LipschitzWith K_slow_avg
      (TauCeti.timeDependentSuspension (slowRescaledAvgVecField N ε η)))
    (hcont : ContinuousOn (fun p : ℝ × E ↦ N p.1 p.2)
      (Set.Icc (-η / 2) (T / ε + η / 2) ×ˢ Set.univ))
    (hbnd : ∀ τ ∈ Set.Icc (-η / 2) (T / ε + η / 2), ∀ x : E, ‖N τ x‖ ≤ M)
    (hlip : ∀ τ ∈ Set.Icc (-η / 2) (T / ε + η / 2), ∀ x y : E, ‖N τ x - N τ y‖ ≤ K₁ * ‖x - y‖)
    (u₀ : E) {m : ℕ} (hm : m ≤ n) :
    ‖seqTraj (scaledFlowStep (averagedVecField N η) ε hphys_avg ΔT) u₀ m -
        seqTraj (scaledFlowStep N ε hphys ΔT) u₀ m‖ ≤
      M * (1 + (1 / 2 : ℝ) * K₁ * T) * Real.exp (K₁ * T) * (ε * η) := by
  rw [seqTraj_scaledFlowStep_eq, seqTraj_scaledFlowStep_eq,
    timeDependentFlow_avg_physical_eq_slow N hε.ne' η hphys_avg hslow_avg,
    timeDependentFlow_physical_eq_slow N hε.ne' hphys hslow]
  simp only [zero_div]
  have hmT : (m : ℝ) * ΔT ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hΔT).trans hnT
  have hm_mem : (m : ℝ) * ΔT / ε ∈ Set.Icc 0 (T / ε) :=
    ⟨by positivity, div_le_div_of_nonneg_right hmT hε.le⟩
  have hsub := norm_timeDependentFlow_sub_averaged_le (T := T / ε) (ε := ε) (η := η) (M := M)
    (K := K₁) hε.le hη hM hK₁ hslow hslow_avg hcont hbnd hlip u₀
    ((m : ℝ) * ΔT / ε) hm_mem
  rw [norm_sub_rev]
  refine hsub.trans ?_
  have hεT : (1 / 2 : ℝ) * ε * K₁ * (T / ε) = (1 / 2 : ℝ) * K₁ * T := by field_simp [hε.ne']
  have hm_le : ε * K₁ * ((m : ℝ) * ΔT / ε) ≤ K₁ * T := by
    rw [show ε * K₁ * ((m : ℝ) * ΔT / ε) = K₁ * ((m : ℝ) * ΔT) by field_simp [hε.ne']]
    exact mul_le_mul_of_nonneg_left hmT hK₁
  have hT : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg n) hΔT).trans hnT
  rw [hεT]
  calc ε * η * M * (1 + (1 / 2 : ℝ) * K₁ * T) * Real.exp (ε * K₁ * ((m : ℝ) * ΔT / ε))
      ≤ ε * η * M * (1 + (1 / 2 : ℝ) * K₁ * T) * Real.exp (K₁ * T) := by gcongr
    _ = M * (1 + (1 / 2 : ℝ) * K₁ * T) * Real.exp (K₁ * T) * (ε * η) := by ring

private lemma norm_scaledFlowStep_sub_avg_diff_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (N : ℝ → E → E) (DN : ℝ → E → E →L[ℝ] E)
    {T ΔT ε η M K₁ K₂ : ℝ} {n : ℕ} {K_phys K_avg K_slow K_slow_avg : ℝ≥0}
    (hΔT : 0 ≤ ΔT) (hΔT_le_T : ΔT ≤ T) (hε : 0 < ε) (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hnT : (n : ℝ) * ΔT ≤ T)
    (hphys : LipschitzWith K_phys (TauCeti.timeDependentSuspension fun t x ↦ N (t / ε) x))
    (hphys_avg : LipschitzWith K_avg
      (TauCeti.timeDependentSuspension fun t x ↦ averagedVecField N η (t / ε) x))
    (hslow : LipschitzWith K_slow (TauCeti.timeDependentSuspension (slowRescaledVecField N ε)))
    (hslow_avg : LipschitzWith K_slow_avg
      (TauCeti.timeDependentSuspension (slowRescaledAvgVecField N ε η)))
    (hcont : ContinuousOn (fun p : ℝ × E ↦ N p.1 p.2)
      (Set.Icc (-η / 2) (T / ε + η / 2) ×ˢ Set.univ))
    (hbnd : ∀ τ ∈ Set.Icc (-η / 2) (T / ε + η / 2), ∀ x : E, ‖N τ x‖ ≤ M)
    (hfderiv : ∀ τ ∈ Set.Icc (-η / 2) (T / ε + η / 2), ∀ x : E, HasFDerivAt (N τ) (DN τ x) x)
    (hDN_cont : ∀ τ ∈ Set.Icc (-η / 2) (T / ε + η / 2), Continuous (DN τ))
    (hDN_bnd : ∀ τ ∈ Set.Icc (-η / 2) (T / ε + η / 2), ∀ x : E, ‖DN τ x‖ ≤ K₁)
    (hDN_lip : ∀ τ ∈ Set.Icc (-η / 2) (T / ε + η / 2),
      ∀ u v : E, ‖DN τ u - DN τ v‖ ≤ K₂ * ‖u - v‖)
    {m : ℕ} (hm : m < n) (x y : E) :
    ‖(scaledFlowStep N ε hphys ΔT m x -
          scaledFlowStep (averagedVecField N η) ε hphys_avg ΔT m x) -
        (scaledFlowStep N ε hphys ΔT m y -
          scaledFlowStep (averagedVecField N η) ε hphys_avg ΔT m y)‖ ≤
      (Real.exp (K₁ * T) *
        (K₁ + (1 / 2 : ℝ) * T * (K₁ ^ 2 + 2 * K₂ * M) +
          2 * T * K₂ * M * (1 + (1 / 2 : ℝ) * K₁ * T) * Real.exp (K₁ * T)) *
        Real.exp (K₁ * T)) * (ε * η) * ‖x - y‖ := by
  set τ₀ : ℝ := (m : ℝ) * ΔT / ε
  set δ : ℝ := ΔT / ε
  have hτ₀_nn : 0 ≤ τ₀ := by positivity
  have hδ_nn : 0 ≤ δ := by positivity
  have hsum_eq : ((m + 1 : ℕ) : ℝ) * ΔT / ε = τ₀ + δ := by dsimp only [τ₀, δ]; push_cast; ring
  have hsum_le : τ₀ + δ ≤ T / ε := by
    rw [← hsum_eq]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hΔT).trans hnT) hε.le
  have hshift_lip := lipschitzWith_timeDependentSuspension_shifted hslow τ₀
  have hshift_avg_lip := lipschitzWith_timeDependentSuspension_shifted hslow_avg τ₀
  have hshift_eq : shiftedVecField (slowRescaledAvgVecField N ε η) τ₀ =
      fun τ z ↦ ε • averagedVecField (shiftedVecField N τ₀) η τ z := by
    ext τ z
    simp only [shiftedVecField_apply, slowRescaledAvgVecField_apply]
    rw [← shiftedVecField_apply (averagedVecField N η) τ₀ τ z, shiftedVecField_averagedVecField]
  have havg_lip' : LipschitzWith K_slow_avg (TauCeti.timeDependentSuspension
      fun τ z ↦ ε • averagedVecField (shiftedVecField N τ₀) η τ z) := by
    rw [← hshift_eq]; exact hshift_avg_lip
  have hstep_phys : ∀ z : E,
      scaledFlowStep N ε hphys ΔT m z =
        TauCeti.timeDependentFlow (fun τ w ↦ ε • shiftedVecField N τ₀ τ w)
          hshift_lip 0 δ z := fun z ↦ by
    rw [scaledFlowStep_apply, timeDependentFlow_physical_eq_slow N hε.ne' hphys hslow, hsum_eq]
    exact timeDependentFlow_shift hslow τ₀ δ z
  have hstep_avg : ∀ z : E,
      scaledFlowStep (averagedVecField N η) ε hphys_avg ΔT m z =
        TauCeti.timeDependentFlow
          (fun τ w ↦ ε • averagedVecField (shiftedVecField N τ₀) η τ w) havg_lip' 0 δ z := by
    intro z
    rw [scaledFlowStep_apply,
      timeDependentFlow_avg_physical_eq_slow N hε.ne' η hphys_avg hslow_avg, hsum_eq,
      timeDependentFlow_shift hslow_avg τ₀ δ z]
    let y : ℝ → E := fun u ↦
      TauCeti.timeDependentFlow (shiftedVecField (slowRescaledAvgVecField N ε η) τ₀)
        hshift_avg_lip 0 u z
    have hy : ∀ u, HasDerivAt y
        (ε • averagedVecField (shiftedVecField N τ₀) η u (y u)) u := fun u ↦ by
      rw [← congrFun (congrFun hshift_eq u) (y u)]
      exact TauCeti.hasDerivAt_timeDependentFlow _ hshift_avg_lip 0 u z
    exact (TauCeti.eq_timeDependentFlow _ havg_lip' hy 0 δ).trans
      (by simp [y, TauCeti.timeDependentFlow_self])
  have hmap : ∀ τ ∈ Set.Icc (-η / 2) (δ + η / 2),
      τ₀ + τ ∈ Set.Icc (-η / 2) (T / ε + η / 2) := fun τ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hcont_s : ContinuousOn (fun p : ℝ × E ↦ shiftedVecField N τ₀ p.1 p.2)
      (Set.Icc (-η / 2) (δ + η / 2) ×ˢ Set.univ) :=
    hcont.comp ((continuousOn_const.add continuousOn_fst).prodMk continuousOn_snd)
      fun p hp ↦ ⟨hmap p.1 hp.1, Set.mem_univ _⟩
  have hdiff := norm_timeDependentFlow_averaged_diff_le (N := shiftedVecField N τ₀)
    (DN := fun τ w ↦ DN (τ₀ + τ) w) (T := δ) (ε := ε) (η := η) (M := M) (K₁ := K₁) (K₂ := K₂)
    hδ_nn hε.le hη hM hK₁ hK₂ hshift_lip havg_lip' hcont_s
    (fun τ hτ z ↦ hbnd _ (hmap τ hτ) z) (fun τ hτ z ↦ hfderiv _ (hmap τ hτ) z)
    (fun τ hτ ↦ hDN_cont _ (hmap τ hτ)) (fun τ hτ z ↦ hDN_bnd _ (hmap τ hτ) z)
    (fun τ hτ u v ↦ hDN_lip _ (hmap τ hτ) u v) x y δ ⟨hδ_nn, le_rfl⟩
  rw [← hstep_phys x, ← hstep_avg x, ← hstep_phys y, ← hstep_avg y] at hdiff
  refine hdiff.trans ?_
  have hεδ : ε * δ = ΔT := by dsimp only [δ]; field_simp [hε.ne']
  have hT : 0 ≤ T := hΔT.trans hΔT_le_T
  rw [show ε * K₁ * δ = K₁ * ΔT by rw [mul_right_comm, hεδ, mul_comm],
    show (1 / 2 : ℝ) * ε * δ = (1 / 2 : ℝ) * ΔT by rw [mul_assoc, hεδ],
    show 2 * ε * δ = 2 * ΔT by rw [mul_assoc, hεδ],
    show (1 / 2 : ℝ) * ε * K₁ * δ = (1 / 2 : ℝ) * K₁ * ΔT by
      dsimp only [δ]; field_simp [hε.ne']]
  have hexp_le : Real.exp (K₁ * ΔT) ≤ Real.exp (K₁ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hΔT_le_T hK₁)
  calc ε * η * ‖x - y‖ * Real.exp (K₁ * ΔT) *
        (K₁ + (1 / 2 : ℝ) * ΔT * (K₁ ^ 2 + 2 * K₂ * M) +
          2 * ΔT * K₂ * M * (1 + (1 / 2 : ℝ) * K₁ * ΔT) * Real.exp (K₁ * ΔT)) *
        Real.exp (K₁ * ΔT)
      ≤ ε * η * ‖x - y‖ * Real.exp (K₁ * T) *
          (K₁ + (1 / 2 : ℝ) * T * (K₁ ^ 2 + 2 * K₂ * M) +
            2 * T * K₂ * M * (1 + (1 / 2 : ℝ) * K₁ * T) * Real.exp (K₁ * T)) *
          Real.exp (K₁ * T) := by gcongr
    _ = _ := by ring

private lemma seqTraj_coarse_sub_avg_accum_le {E : Type*} [NormedAddCommGroup E]
    (Gbar exactAvgStep : ℕ → E → E) (u₀ : E) {C₂ ΔT κ T : ℝ} {n p₁ : ℕ}
    (hC₂ : 0 ≤ C₂) (hΔT : 0 ≤ ΔT) (hκ : 0 ≤ κ) (hnT : (n : ℝ) * ΔT ≤ T)
    (hG_lip : ∀ m < n, ∀ x y : E, ‖Gbar m x - Gbar m y‖ ≤ (1 + C₂ * ΔT) * ‖x - y‖)
    (hG_loc : ∀ m < n,
      ‖exactAvgStep m (seqTraj exactAvgStep u₀ m) -
          Gbar m (seqTraj exactAvgStep u₀ m)‖ ≤
        κ * ΔT ^ (p₁ + 1)) :
    ∀ m ≤ n, ‖seqTraj Gbar u₀ m - seqTraj exactAvgStep u₀ m‖ ≤
      T * κ * ΔT ^ p₁ * (1 + C₂ * ΔT) ^ m := by
  have hstep : ∀ m ≤ n, ‖seqTraj Gbar u₀ m - seqTraj exactAvgStep u₀ m‖ ≤
      (m : ℝ) * κ * ΔT ^ (p₁ + 1) * (1 + C₂ * ΔT) ^ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < n := Nat.lt_of_succ_le hm
      have hpow_ge : 1 ≤ (1 + C₂ * ΔT) ^ (m + 1) :=
        one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hC₂ hΔT))
      have hsplit : seqTraj Gbar u₀ (m + 1) - seqTraj exactAvgStep u₀ (m + 1) =
          (Gbar m (seqTraj Gbar u₀ m) - Gbar m (seqTraj exactAvgStep u₀ m)) -
            (exactAvgStep m (seqTraj exactAvgStep u₀ m) -
              Gbar m (seqTraj exactAvgStep u₀ m)) := by
        simp only [seqTraj_succ]; abel
      have hnorm : ‖seqTraj Gbar u₀ (m + 1) - seqTraj exactAvgStep u₀ (m + 1)‖ ≤
          (1 + C₂ * ΔT) * ‖seqTraj Gbar u₀ m - seqTraj exactAvgStep u₀ m‖ +
            κ * ΔT ^ (p₁ + 1) := by
        rw [hsplit]
        exact (norm_sub_le _ _).trans (add_le_add (hG_lip m hm_lt _ _) (hG_loc m hm_lt))
      refine hnorm.trans ?_
      calc (1 + C₂ * ΔT) * ‖seqTraj Gbar u₀ m - seqTraj exactAvgStep u₀ m‖ + κ * ΔT ^ (p₁ + 1)
          ≤ (1 + C₂ * ΔT) * ((m : ℝ) * κ * ΔT ^ (p₁ + 1) * (1 + C₂ * ΔT) ^ m) +
              κ * ΔT ^ (p₁ + 1) := by gcongr; exact ih hm_lt.le
        _ ≤ (1 + C₂ * ΔT) * ((m : ℝ) * κ * ΔT ^ (p₁ + 1) * (1 + C₂ * ΔT) ^ m) +
              κ * ΔT ^ (p₁ + 1) * (1 + C₂ * ΔT) ^ (m + 1) :=
            add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hpow_ge)
        _ = ((m + 1 : ℕ) : ℝ) * κ * ΔT ^ (p₁ + 1) * (1 + C₂ * ΔT) ^ (m + 1) := by
            rw [pow_succ', Nat.cast_add, Nat.cast_one]; ring
  intro m hm
  refine (hstep m hm).trans ?_
  have hmT : (m : ℝ) * ΔT ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hΔT).trans hnT
  rw [pow_succ']
  calc (m : ℝ) * κ * (ΔT * ΔT ^ p₁) * (1 + C₂ * ΔT) ^ m
      = ((m : ℝ) * ΔT) * κ * ΔT ^ p₁ * (1 + C₂ * ΔT) ^ m := by ring
    _ ≤ T * κ * ΔT ^ p₁ * (1 + C₂ * ΔT) ^ m := by gcongr

/-- Explicit constant depending only on `M, K₁, K₂, C₂, T` for the two-level averaging Parareal
error estimate. -/
noncomputable def averagingTwoLevelConst (M K₁ K₂ C₂ T : ℝ) : ℝ :=
  let A₀ : ℝ := M * (1 + (1 / 2 : ℝ) * K₁ * T) * Real.exp (K₁ * T)
  let A₁ : ℝ := Real.exp (K₁ * T) *
    (K₁ + (1 / 2 : ℝ) * T * (K₁ ^ 2 + 2 * K₂ * M) +
      2 * T * K₂ * M * (1 + (1 / 2 : ℝ) * K₁ * T) * Real.exp (K₁ * T)) *
    Real.exp (K₁ * T)
  max (max (2 * max A₀ T) (2 * T * max A₁ 1)) (C₂ * T)

lemma averagingTwoLevelConst_nonneg (M K₁ K₂ : ℝ) {C₂ T : ℝ} (hC₂ : 0 ≤ C₂) (hT : 0 ≤ T) :
    0 ≤ averagingTwoLevelConst M K₁ K₂ C₂ T := by
  dsimp only [averagingTwoLevelConst]
  exact (mul_nonneg hC₂ hT).trans (le_max_right _ _)

private lemma nat_succ_le_two_pow (k : ℕ) : (k + 1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
  have h : k + 1 ≤ 2 ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      calc k + 1 + 1 ≤ 2 ^ k + 1 := by omega
        _ ≤ 2 ^ k + 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by ring
  exact_mod_cast (h.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))

/-- Two-level Parareal convergence theorem with temporal averaging on the coarse level, using the
explicit constant `C = averagingTwoLevelConst M K₁ K₂ C₂ T` independent of `ε`, `η`, `ΔT`, `κ`,
`n`, `p₁`, and `k₁`. -/
theorem thm_3_2_two_level_averaging_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (N : ℝ → E → E) (DN : ℝ → E → E →L[ℝ] E) (Gbar : ℕ → E → E) (u₀ : E)
    (n p₁ : ℕ) {T ΔT ε η M K₁ K₂ C₂ κ : ℝ} {K_phys : ℝ≥0}
    (hΔT : 0 < ΔT) (hε : 0 < ε) (hη : 0 ≤ η) (hM : 0 ≤ M) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hC₂ : 0 ≤ C₂) (hκ : 0 ≤ κ) (hnT : (n : ℝ) * ΔT ≤ T)
    (hphys : LipschitzWith K_phys (TauCeti.timeDependentSuspension fun t x ↦ N (t / ε) x))
    (hcont : ContinuousOn (fun p : ℝ × E ↦ N p.1 p.2)
      (Set.Icc (-η / 2) (T / ε + η / 2) ×ˢ Set.univ))
    (hbnd : ∀ τ ∈ Set.Icc (-η / 2) (T / ε + η / 2), ∀ x : E, ‖N τ x‖ ≤ M)
    (hfderiv : ∀ τ ∈ Set.Icc (-η / 2) (T / ε + η / 2), ∀ x : E, HasFDerivAt (N τ) (DN τ x) x)
    (hDN_cont : ∀ τ ∈ Set.Icc (-η / 2) (T / ε + η / 2), Continuous (DN τ))
    (hDN_bnd : ∀ τ ∈ Set.Icc (-η / 2) (T / ε + η / 2), ∀ x : E, ‖DN τ x‖ ≤ K₁)
    (hDN_lip : ∀ τ ∈ Set.Icc (-η / 2) (T / ε + η / 2),
      ∀ u v : E, ‖DN τ u - DN τ v‖ ≤ K₂ * ‖u - v‖)
    (hG_lip : ∀ m < n, ∀ x y : E, ‖Gbar m x - Gbar m y‖ ≤ (1 + C₂ * ΔT) * ‖x - y‖)
    (hG_loc : ∀ m < n,
      ‖scaledFlowStep (averagedVecField N η) ε
          (lipschitzWith_timeDependentSuspension_averaged_div N hε η hphys) ΔT m
          (seqTraj (scaledFlowStep (averagedVecField N η) ε
            (lipschitzWith_timeDependentSuspension_averaged_div N hε η hphys) ΔT) u₀ m) -
        Gbar m (seqTraj (scaledFlowStep (averagedVecField N η) ε
          (lipschitzWith_timeDependentSuspension_averaged_div N hε η hphys) ΔT) u₀ m)‖ ≤
        κ * ΔT ^ (p₁ + 1))
    (hG_diff : ∀ m < n, ∀ x y : E,
      ‖(scaledFlowStep (averagedVecField N η) ε
          (lipschitzWith_timeDependentSuspension_averaged_div N hε η hphys) ΔT m x - Gbar m x) -
        (scaledFlowStep (averagedVecField N η) ε
          (lipschitzWith_timeDependentSuspension_averaged_div N hε η hphys) ΔT m y -
          Gbar m y)‖ ≤
        κ * ΔT ^ (p₁ + 1) * ‖x - y‖)
    (k₁ : ℕ) :
    let C : ℝ := averagingTwoLevelConst M K₁ K₂ C₂ T
    ‖pararealIter Gbar (scaledFlowStep N ε hphys ΔT) u₀ (seqTraj Gbar u₀) k₁ n -
        seqTraj (scaledFlowStep N ε hphys ΔT) u₀ n‖ ≤
      C ^ (k₁ + 1) / ((k₁ + 1).factorial : ℝ) * Real.exp C *
        (ε * η + κ * ΔT ^ p₁) * (ε * η / ΔT + κ * ΔT ^ p₁) ^ k₁ := by
  have hT : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg n) hΔT.le).trans hnT
  set C : ℝ := averagingTwoLevelConst M K₁ K₂ C₂ T
  have hC_nn : 0 ≤ C := averagingTwoLevelConst_nonneg M K₁ K₂ hC₂ hT
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hzero :
        pararealIter Gbar (scaledFlowStep N ε hphys ΔT) u₀ (seqTraj Gbar u₀) k₁ 0 -
          seqTraj (scaledFlowStep N ε hphys ΔT) u₀ 0 = 0 := by
      cases k₁ <;> simp
    rw [hzero, norm_zero]
    positivity
  · have hΔT_le_T : ΔT ≤ T :=
      (le_mul_of_one_le_left hΔT.le (by exact_mod_cast hn_pos)).trans hnT
    have hphys_avg := lipschitzWith_timeDependentSuspension_averaged_div N hε η hphys
    have hslow := lipschitzWith_slowRescaled_of_phys N hε hphys
    have hslow_avg := lipschitzWith_timeDependentSuspension_smul_averagedVecField N ε η hslow
    set exactStep := scaledFlowStep N ε hphys ΔT
    set exactAvgStep := scaledFlowStep (averagedVecField N η) ε hphys_avg ΔT
    set A₀ : ℝ := M * (1 + (1 / 2 : ℝ) * K₁ * T) * Real.exp (K₁ * T)
    set A₁ : ℝ := Real.exp (K₁ * T) *
      (K₁ + (1 / 2 : ℝ) * T * (K₁ ^ 2 + 2 * K₂ * M) +
        2 * T * K₂ * M * (1 + (1 / 2 : ℝ) * K₁ * T) * Real.exp (K₁ * T)) *
      Real.exp (K₁ * T)
    have hA₀_nn : 0 ≤ A₀ := by positivity
    have hA₁_nn : 0 ≤ A₁ := by positivity
    have hlip_N : ∀ τ ∈ Set.Icc (-η / 2) (T / ε + η / 2), ∀ x y : E,
        ‖N τ x - N τ y‖ ≤ K₁ * ‖x - y‖ := fun τ hτ x y ↦
      convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun w _ ↦ (hfderiv τ hτ w).hasFDerivWithinAt) (fun w _ ↦ hDN_bnd τ hτ w)
        (Set.mem_univ y) (Set.mem_univ x)
    have hinit_avg :=
      seqTraj_coarse_sub_avg_accum_le Gbar exactAvgStep u₀ hC₂ hΔT.le hκ hnT hG_lip hG_loc
    have hinit : ∀ m ≤ n, ‖seqTraj Gbar u₀ m - seqTraj exactStep u₀ m‖ ≤
        (A₀ * (ε * η) + T * (κ * ΔT ^ p₁)) * (1 + C₂ * ΔT) ^ m := by
      intro m hm
      have h1 := hinit_avg m hm
      have h2 := norm_seqTraj_avg_sub_phys_le N hΔT.le hε hη hM hK₁ hnT hphys hphys_avg
        hslow hslow_avg hcont hbnd hlip_N u₀ hm
      change ‖seqTraj exactAvgStep u₀ m - seqTraj exactStep u₀ m‖ ≤ A₀ * (ε * η) at h2
      have hpow_ge : 1 ≤ (1 + C₂ * ΔT) ^ m :=
        one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hC₂ hΔT.le))
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (seqTraj Gbar u₀ m) (seqTraj exactAvgStep u₀ m) (seqTraj exactStep u₀ m)
      calc ‖seqTraj Gbar u₀ m - seqTraj exactStep u₀ m‖
          ≤ T * κ * ΔT ^ p₁ * (1 + C₂ * ΔT) ^ m + A₀ * (ε * η) := by linarith
        _ ≤ T * κ * ΔT ^ p₁ * (1 + C₂ * ΔT) ^ m + A₀ * (ε * η) * (1 + C₂ * ΔT) ^ m :=
            add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hpow_ge)
        _ = (A₀ * (ε * η) + T * (κ * ΔT ^ p₁)) * (1 + C₂ * ΔT) ^ m := by ring
    have hdiff_lip : ∀ m < n, ∀ x y : E,
        ‖(exactStep m x - Gbar m x) - (exactStep m y - Gbar m y)‖ ≤
          (A₁ * (ε * η) + κ * ΔT ^ (p₁ + 1)) * ‖x - y‖ := by
      intro m hm x y
      have hsplit : (exactStep m x - Gbar m x) - (exactStep m y - Gbar m y) =
          ((exactStep m x - exactAvgStep m x) - (exactStep m y - exactAvgStep m y)) +
            ((exactAvgStep m x - Gbar m x) - (exactAvgStep m y - Gbar m y)) := by abel
      have h1 := norm_scaledFlowStep_sub_avg_diff_le N DN hΔT.le hΔT_le_T hε hη hM hK₁ hK₂ hnT
        hphys hphys_avg hslow hslow_avg hcont hbnd hfderiv hDN_cont hDN_bnd hDN_lip hm x y
      have h2 := hG_diff m hm x y
      calc ‖(exactStep m x - Gbar m x) - (exactStep m y - Gbar m y)‖
          ≤ ‖(exactStep m x - exactAvgStep m x) - (exactStep m y - exactAvgStep m y)‖ +
              ‖(exactAvgStep m x - Gbar m x) - (exactAvgStep m y - Gbar m y)‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ A₁ * (ε * η) * ‖x - y‖ + κ * ΔT ^ (p₁ + 1) * ‖x - y‖ := add_le_add h1 h2
        _ = (A₁ * (ε * η) + κ * ΔT ^ (p₁ + 1)) * ‖x - y‖ := by ring
    set γ₀ : ℝ := A₀ * (ε * η) + T * (κ * ΔT ^ p₁)
    set α : ℝ := A₁ * (ε * η) + κ * ΔT ^ (p₁ + 1)
    have hγ₀_nn : 0 ≤ γ₀ := by positivity
    have hα_nn : 0 ≤ α := by positivity
    have hbase := norm_pararealIter_sub_of_init_le Gbar exactStep exactStep u₀ (seqTraj Gbar u₀)
      n k₁ hα_nn hC₂ hΔT hγ₀_nn le_rfl rfl hnT hG_lip hdiff_lip hinit
      (fun _ _ _ ↦ by simp)
    simp only [mul_zero, zero_mul, add_zero] at hbase
    have hγ₀_le : γ₀ ≤ max A₀ T * (ε * η + κ * ΔT ^ p₁) := by
      have h1 := mul_le_mul_of_nonneg_right (le_max_left A₀ T) (mul_nonneg hε.le hη)
      have h2 := mul_le_mul_of_nonneg_right (le_max_right A₀ T) (by positivity : 0 ≤ κ * ΔT ^ p₁)
      dsimp only [γ₀]; linarith
    have hα_div_le : α / ΔT ≤ max A₁ 1 * (ε * η / ΔT + κ * ΔT ^ p₁) := by
      rw [show α / ΔT = A₁ * (ε * η / ΔT) + κ * ΔT ^ p₁ by
        dsimp only [α]; rw [pow_succ]; field_simp [hΔT.ne']]
      have h1 := mul_le_mul_of_nonneg_right (le_max_left A₁ 1) (by positivity : 0 ≤ ε * η / ΔT)
      have h2 := le_mul_of_one_le_left (by positivity : 0 ≤ κ * ΔT ^ p₁) (le_max_right A₁ 1)
      linarith
    have hC₁_ge : 2 * max A₀ T ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hC₂_ge : 2 * T * max A₁ 1 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have hm1 : 0 ≤ max A₀ T := hA₀_nn.trans (le_max_left _ _)
    have hm2 : 0 ≤ T * max A₁ 1 := mul_nonneg hT (hA₁_nn.trans (le_max_left _ _))
    have hk_fac : (1 : ℝ) / (k₁.factorial : ℝ) ≤
        (2 : ℝ) ^ (k₁ + 1) / ((k₁ + 1).factorial : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (nat_succ_le_two_pow k₁) (by positivity)
    have hcoeff_le : max A₀ T * (T * max A₁ 1) ^ k₁ / (k₁.factorial : ℝ) ≤
        C ^ (k₁ + 1) / ((k₁ + 1).factorial : ℝ) := by
      calc max A₀ T * (T * max A₁ 1) ^ k₁ / (k₁.factorial : ℝ)
          = (max A₀ T * (T * max A₁ 1) ^ k₁) * ((1 : ℝ) / (k₁.factorial : ℝ)) := by ring
        _ ≤ (max A₀ T * (T * max A₁ 1) ^ k₁) * ((2 : ℝ) ^ (k₁ + 1) / ((k₁ + 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hk_fac (mul_nonneg hm1 (pow_nonneg hm2 _))
        _ = (2 * max A₀ T) * (2 * T * max A₁ 1) ^ k₁ / ((k₁ + 1).factorial : ℝ) := by
            rw [pow_succ', mul_pow, mul_pow]; ring
        _ ≤ C * C ^ k₁ / ((k₁ + 1).factorial : ℝ) := div_le_div_of_nonneg_right
            (mul_le_mul hC₁_ge (pow_le_pow_left₀ (by positivity) hC₂_ge k₁) (by positivity) hC_nn)
            (by positivity)
        _ = C ^ (k₁ + 1) / ((k₁ + 1).factorial : ℝ) := by rw [pow_succ']
    have hstep1 : γ₀ * (T * (α / ΔT)) ^ k₁ ≤
        (max A₀ T * (ε * η + κ * ΔT ^ p₁)) *
          (T * (max A₁ 1 * (ε * η / ΔT + κ * ΔT ^ p₁))) ^ k₁ :=
      mul_le_mul hγ₀_le
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hα_div_le hT) k₁)
        (by positivity) (mul_nonneg hm1 (by positivity))
    have hstep2 : (max A₀ T * (T * max A₁ 1) ^ k₁ / (k₁.factorial : ℝ)) * Real.exp (C₂ * T) ≤
        C ^ (k₁ + 1) / ((k₁ + 1).factorial : ℝ) * Real.exp C :=
      mul_le_mul hcoeff_le (Real.exp_le_exp.mpr (le_max_right _ _)) (Real.exp_pos _).le
        (div_nonneg (pow_nonneg hC_nn _) (by positivity))
    calc ‖pararealIter Gbar exactStep u₀ (seqTraj Gbar u₀) k₁ n - seqTraj exactStep u₀ n‖
        ≤ γ₀ * (T * (α / ΔT)) ^ k₁ / (k₁.factorial : ℝ) * Real.exp (C₂ * T) := hbase
      _ ≤ (max A₀ T * (ε * η + κ * ΔT ^ p₁)) *
            (T * (max A₁ 1 * (ε * η / ΔT + κ * ΔT ^ p₁))) ^ k₁ / (k₁.factorial : ℝ) *
            Real.exp (C₂ * T) := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hstep1 (by positivity)) (Real.exp_pos _).le
      _ = ((max A₀ T * (T * max A₁ 1) ^ k₁ / (k₁.factorial : ℝ)) * Real.exp (C₂ * T)) *
            (ε * η + κ * ΔT ^ p₁) * (ε * η / ΔT + κ * ΔT ^ p₁) ^ k₁ := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ (C ^ (k₁ + 1) / ((k₁ + 1).factorial : ℝ) * Real.exp C) *
            (ε * η + κ * ΔT ^ p₁) * (ε * η / ΔT + κ * ΔT ^ p₁) ^ k₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep2 (by positivity))
            (by positivity)

/-- Two-level Parareal convergence theorem with temporal averaging on the coarse level,
establishing an `ε`-, `η`-, `ΔT`-, `κ`-, and `k₁`-independent constant `C ≥ 0`. -/
theorem thm_3_2_two_level_averaging {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (N : ℝ → E → E) (DN : ℝ → E → E →L[ℝ] E) (Gbar : ℕ → E → E) (u₀ : E)
    (n p₁ : ℕ) {T ΔT ε η M K₁ K₂ C₂ κ : ℝ} {K_phys : ℝ≥0}
    (hΔT : 0 < ΔT) (hε : 0 < ε) (hη : 0 ≤ η) (hM : 0 ≤ M) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hC₂ : 0 ≤ C₂) (hκ : 0 ≤ κ) (hnT : (n : ℝ) * ΔT ≤ T)
    (hphys : LipschitzWith K_phys (TauCeti.timeDependentSuspension fun t x ↦ N (t / ε) x))
    (hcont : ContinuousOn (fun p : ℝ × E ↦ N p.1 p.2)
      (Set.Icc (-η / 2) (T / ε + η / 2) ×ˢ Set.univ))
    (hbnd : ∀ τ ∈ Set.Icc (-η / 2) (T / ε + η / 2), ∀ x : E, ‖N τ x‖ ≤ M)
    (hfderiv : ∀ τ ∈ Set.Icc (-η / 2) (T / ε + η / 2), ∀ x : E, HasFDerivAt (N τ) (DN τ x) x)
    (hDN_cont : ∀ τ ∈ Set.Icc (-η / 2) (T / ε + η / 2), Continuous (DN τ))
    (hDN_bnd : ∀ τ ∈ Set.Icc (-η / 2) (T / ε + η / 2), ∀ x : E, ‖DN τ x‖ ≤ K₁)
    (hDN_lip : ∀ τ ∈ Set.Icc (-η / 2) (T / ε + η / 2),
      ∀ u v : E, ‖DN τ u - DN τ v‖ ≤ K₂ * ‖u - v‖)
    (hG_lip : ∀ m < n, ∀ x y : E, ‖Gbar m x - Gbar m y‖ ≤ (1 + C₂ * ΔT) * ‖x - y‖)
    (hG_loc : ∀ m < n,
      ‖scaledFlowStep (averagedVecField N η) ε
          (lipschitzWith_timeDependentSuspension_averaged_div N hε η hphys) ΔT m
          (seqTraj (scaledFlowStep (averagedVecField N η) ε
            (lipschitzWith_timeDependentSuspension_averaged_div N hε η hphys) ΔT) u₀ m) -
        Gbar m (seqTraj (scaledFlowStep (averagedVecField N η) ε
          (lipschitzWith_timeDependentSuspension_averaged_div N hε η hphys) ΔT) u₀ m)‖ ≤
        κ * ΔT ^ (p₁ + 1))
    (hG_diff : ∀ m < n, ∀ x y : E,
      ‖(scaledFlowStep (averagedVecField N η) ε
          (lipschitzWith_timeDependentSuspension_averaged_div N hε η hphys) ΔT m x - Gbar m x) -
        (scaledFlowStep (averagedVecField N η) ε
          (lipschitzWith_timeDependentSuspension_averaged_div N hε η hphys) ΔT m y -
          Gbar m y)‖ ≤
        κ * ΔT ^ (p₁ + 1) * ‖x - y‖) :
    ∃ C ≥ 0, ∀ k₁ : ℕ,
      ‖pararealIter Gbar (scaledFlowStep N ε hphys ΔT) u₀ (seqTraj Gbar u₀) k₁ n -
          seqTraj (scaledFlowStep N ε hphys ΔT) u₀ n‖ ≤
        C ^ (k₁ + 1) / ((k₁ + 1).factorial : ℝ) * Real.exp C *
          (ε * η + κ * ΔT ^ p₁) * (ε * η / ΔT + κ * ΔT ^ p₁) ^ k₁ := by
  have hT : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg n) hΔT.le).trans hnT
  exact ⟨averagingTwoLevelConst M K₁ K₂ C₂ T,
    averagingTwoLevelConst_nonneg M K₁ K₂ hC₂ hT,
    fun k₁ ↦ thm_3_2_two_level_averaging_const N DN Gbar u₀ n p₁ hΔT hε hη hM hK₁ hK₂ hC₂ hκ
      hnT hphys hcont hbnd hfderiv hDN_cont hDN_bnd hDN_lip hG_lip hG_loc hG_diff k₁⟩

end Theorem32

/-! ### 4. Two-Level Parareal with Non-Exact Fine Propagator -/

section Theorem33

/-- Binomial two-level Parareal error bound for the `k`-th iterate `U_n^k` when the fine
propagator `P₀` has one-step truncation error `c * ΔT₁ * ΔT₀ ^ p₀` over coarse steps of size
`ΔT₁` with `n * ΔT₁ ≤ T`. -/
theorem thm_3_3_two_level_nonexact_binomial {E : Type*} [NormedAddCommGroup E]
    (G P₀ exactStep : ℕ → E → E) (u₀ : E) (p₁ p₀ n k : ℕ)
    {C₁ C₂ C₃ c ΔT₁ ΔT₀ T : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hc : 0 ≤ c)
    (hΔT₁ : 0 ≤ ΔT₁) (hΔT₀ : 0 ≤ ΔT₀) (hnT : (n : ℝ) * ΔT₁ ≤ T)
    (hG_lip : ∀ m < n, ∀ x y : E, ‖G m x - G m y‖ ≤ (1 + C₂ * ΔT₁) * ‖x - y‖)
    (hdiff_lip : ∀ m < n, ∀ x y : E,
      ‖(exactStep m x - G m x) - (exactStep m y - G m y)‖ ≤ C₁ * ΔT₁ ^ (p₁ + 1) * ‖x - y‖)
    (hloc : ∀ m < n,
      ‖exactStep m (seqTraj exactStep u₀ m) - G m (seqTraj exactStep u₀ m)‖ ≤
        C₃ * ΔT₁ ^ (p₁ + 1))
    (hfine : ∀ m < n, ∀ x : E, ‖P₀ m x - exactStep m x‖ ≤ c * ΔT₁ * ΔT₀ ^ p₀) :
    ‖pararealIter G P₀ u₀ (seqTraj G u₀) k n - seqTraj exactStep u₀ n‖ ≤
      (n.choose (k + 1) : ℝ) * (C₃ * ΔT₁ ^ (p₁ + 1)) * (C₁ * ΔT₁ ^ (p₁ + 1)) ^ k *
          (1 + C₂ * ΔT₁) ^ (n - k - 1) +
        c * T * ΔT₀ ^ p₀ * (1 + C₂ * ΔT₁) ^ (n - 1) *
          (1 + C₁ * ΔT₁ ^ (p₁ + 1)) ^ (n - 1) := by
  obtain ⟨α₀, hα₀, hbin⟩ := norm_pararealIter_sub_binomial_le G P₀ exactStep u₀ p₁ n k
    hC₁ hC₂ hC₃ hΔT₁ (by positivity) hG_lip hdiff_lip hloc hfine
  have h1pα₀ : 0 ≤ 1 + α₀ := by linarith [hα₀.1]
  have hpow_α : (1 + α₀) ^ (n - 1) ≤ (1 + C₁ * ΔT₁ ^ (p₁ + 1)) ^ (n - 1) :=
    pow_le_pow_left₀ h1pα₀ (by linarith [hα₀.2]) (n - 1)
  have hT : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg n) hΔT₁).trans hnT
  have hrem : (n : ℝ) * (c * ΔT₁ * ΔT₀ ^ p₀) * (1 + C₂ * ΔT₁) ^ (n - 1) * (1 + α₀) ^ (n - 1) ≤
      c * T * ΔT₀ ^ p₀ * (1 + C₂ * ΔT₁) ^ (n - 1) * (1 + C₁ * ΔT₁ ^ (p₁ + 1)) ^ (n - 1) := by
    have hcoeff : (n : ℝ) * (c * ΔT₁ * ΔT₀ ^ p₀) ≤ c * T * ΔT₀ ^ p₀ := by
      calc (n : ℝ) * (c * ΔT₁ * ΔT₀ ^ p₀) = c * ((n : ℝ) * ΔT₁) * ΔT₀ ^ p₀ := by ring
        _ ≤ c * T * ΔT₀ ^ p₀ := by gcongr
    gcongr
  exact hbin.trans (add_le_add le_rfl hrem)

/-- Exponential two-level Parareal error bound for the `k`-th iterate `U_n^k` when the fine
propagator `P₀` has one-step truncation error `c * ΔT₁ * ΔT₀ ^ p₀` over coarse steps of size
`ΔT₁` with `n * ΔT₁ ≤ T`. -/
theorem thm_3_3_two_level_nonexact {E : Type*} [NormedAddCommGroup E]
    (G P₀ exactStep : ℕ → E → E) (u₀ : E) (p₁ p₀ n k : ℕ)
    {C₁ C₂ C₃ c ΔT₁ ΔT₀ T : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hc : 0 ≤ c)
    (hΔT₁ : 0 ≤ ΔT₁) (hΔT₀ : 0 ≤ ΔT₀) (hnT : (n : ℝ) * ΔT₁ ≤ T)
    (hG_lip : ∀ m < n, ∀ x y : E, ‖G m x - G m y‖ ≤ (1 + C₂ * ΔT₁) * ‖x - y‖)
    (hdiff_lip : ∀ m < n, ∀ x y : E,
      ‖(exactStep m x - G m x) - (exactStep m y - G m y)‖ ≤ C₁ * ΔT₁ ^ (p₁ + 1) * ‖x - y‖)
    (hloc : ∀ m < n,
      ‖exactStep m (seqTraj exactStep u₀ m) - G m (seqTraj exactStep u₀ m)‖ ≤
        C₃ * ΔT₁ ^ (p₁ + 1))
    (hfine : ∀ m < n, ∀ x : E, ‖P₀ m x - exactStep m x‖ ≤ c * ΔT₁ * ΔT₀ ^ p₀) :
    ‖pararealIter G P₀ u₀ (seqTraj G u₀) k n - seqTraj exactStep u₀ n‖ ≤
      C₃ * C₁ ^ k * ((n : ℝ) * ΔT₁) ^ (k + 1) / ((k + 1).factorial : ℝ) *
          Real.exp (C₂ * (((n - k - 1 : ℕ) : ℝ) * ΔT₁)) * ΔT₁ ^ (p₁ * (k + 1)) +
        Real.exp (C₂ * (((n - 1 : ℕ) : ℝ) * ΔT₁) +
            C₁ * ΔT₁ ^ p₁ * (((n - 1 : ℕ) : ℝ) * ΔT₁)) *
          (c * T * ΔT₀ ^ p₀) := by
  have hbase := norm_pararealIter_sub_le G P₀ exactStep u₀ p₁ n k hC₁ hC₂ hC₃ hΔT₁
    (by positivity) hG_lip hdiff_lip hloc hfine
  refine hbase.trans ?_
  have h1 :
      C₃ * C₁ ^ k * (ΔT₁ ^ p₁ * ((n : ℝ) * ΔT₁)) ^ (k + 1) / ((k + 1).factorial : ℝ) *
          Real.exp (C₂ * ((n - k - 1 : ℕ) : ℝ) * ΔT₁) =
        C₃ * C₁ ^ k * ((n : ℝ) * ΔT₁) ^ (k + 1) / ((k + 1).factorial : ℝ) *
          Real.exp (C₂ * (((n - k - 1 : ℕ) : ℝ) * ΔT₁)) * ΔT₁ ^ (p₁ * (k + 1)) := by
    rw [mul_pow, ← pow_mul, mul_assoc C₂]; ring
  have h2 :
      (n : ℝ) * (c * ΔT₁ * ΔT₀ ^ p₀) * Real.exp (C₂ * ((n - 1 : ℕ) : ℝ) * ΔT₁) *
          Real.exp (((n - 1 : ℕ) : ℝ) * (C₁ * ΔT₁ ^ (p₁ + 1))) ≤
        Real.exp (C₂ * (((n - 1 : ℕ) : ℝ) * ΔT₁) +
            C₁ * ΔT₁ ^ p₁ * (((n - 1 : ℕ) : ℝ) * ΔT₁)) *
          (c * T * ΔT₀ ^ p₀) := by
    have hcoeff : (n : ℝ) * (c * ΔT₁ * ΔT₀ ^ p₀) ≤ c * T * ΔT₀ ^ p₀ := by
      calc (n : ℝ) * (c * ΔT₁ * ΔT₀ ^ p₀) = c * ((n : ℝ) * ΔT₁) * ΔT₀ ^ p₀ := by ring
        _ ≤ c * T * ΔT₀ ^ p₀ := by gcongr
    have hexp :
        Real.exp (C₂ * ((n - 1 : ℕ) : ℝ) * ΔT₁) *
            Real.exp (((n - 1 : ℕ) : ℝ) * (C₁ * ΔT₁ ^ (p₁ + 1))) =
          Real.exp (C₂ * (((n - 1 : ℕ) : ℝ) * ΔT₁) +
            C₁ * ΔT₁ ^ p₁ * (((n - 1 : ℕ) : ℝ) * ΔT₁)) := by
      rw [← Real.exp_add]; congr 1; rw [pow_succ']; ring
    calc (n : ℝ) * (c * ΔT₁ * ΔT₀ ^ p₀) * Real.exp (C₂ * ((n - 1 : ℕ) : ℝ) * ΔT₁) *
          Real.exp (((n - 1 : ℕ) : ℝ) * (C₁ * ΔT₁ ^ (p₁ + 1)))
        = ((n : ℝ) * (c * ΔT₁ * ΔT₀ ^ p₀)) *
            (Real.exp (C₂ * ((n - 1 : ℕ) : ℝ) * ΔT₁) *
              Real.exp (((n - 1 : ℕ) : ℝ) * (C₁ * ΔT₁ ^ (p₁ + 1)))) := by ring
      _ ≤ (c * T * ΔT₀ ^ p₀) *
            Real.exp (C₂ * (((n - 1 : ℕ) : ℝ) * ΔT₁) +
              C₁ * ΔT₁ ^ p₁ * (((n - 1 : ℕ) : ℝ) * ΔT₁)) := by rw [hexp]; gcongr
      _ = _ := by ring
  linarith

/-- Exponential two-level Parareal error bound for `U_n^k` with non-exact fine propagator `P₀`,
written explicitly in terms of the grid times `T_n = n * ΔT₁`, `T_{k+1} = (k + 1) * ΔT₁`, and
`T_1 = ΔT₁` under `k + 1 ≤ n`. -/
theorem thm_3_3_two_level_nonexact_of_le {E : Type*} [NormedAddCommGroup E]
    (G P₀ exactStep : ℕ → E → E) (u₀ : E) (p₁ p₀ n k : ℕ)
    {C₁ C₂ C₃ c ΔT₁ ΔT₀ T : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hc : 0 ≤ c)
    (hΔT₁ : 0 ≤ ΔT₁) (hΔT₀ : 0 ≤ ΔT₀) (hk : k + 1 ≤ n) (hnT : (n : ℝ) * ΔT₁ ≤ T)
    (hG_lip : ∀ m < n, ∀ x y : E, ‖G m x - G m y‖ ≤ (1 + C₂ * ΔT₁) * ‖x - y‖)
    (hdiff_lip : ∀ m < n, ∀ x y : E,
      ‖(exactStep m x - G m x) - (exactStep m y - G m y)‖ ≤ C₁ * ΔT₁ ^ (p₁ + 1) * ‖x - y‖)
    (hloc : ∀ m < n,
      ‖exactStep m (seqTraj exactStep u₀ m) - G m (seqTraj exactStep u₀ m)‖ ≤
        C₃ * ΔT₁ ^ (p₁ + 1))
    (hfine : ∀ m < n, ∀ x : E, ‖P₀ m x - exactStep m x‖ ≤ c * ΔT₁ * ΔT₀ ^ p₀) :
    let Tₙ : ℝ := (n : ℝ) * ΔT₁
    let Tₖ : ℝ := ((k + 1 : ℕ) : ℝ) * ΔT₁
    ‖pararealIter G P₀ u₀ (seqTraj G u₀) k n - seqTraj exactStep u₀ n‖ ≤
      C₃ * C₁ ^ k * Tₙ ^ (k + 1) / ((k + 1).factorial : ℝ) *
          Real.exp (C₂ * (Tₙ - Tₖ)) * ΔT₁ ^ (p₁ * (k + 1)) +
        Real.exp (C₂ * (Tₙ - ΔT₁) + C₁ * ΔT₁ ^ p₁ * (Tₙ - ΔT₁)) *
          (c * T * ΔT₀ ^ p₀) := by
  have h := thm_3_3_two_level_nonexact G P₀ exactStep u₀ p₁ p₀ n k hC₁ hC₂ hC₃ hc
    hΔT₁ hΔT₀ hnT hG_lip hdiff_lip hloc hfine
  have hn1 : 1 ≤ n := le_trans (Nat.succ_le_succ (Nat.zero_le k)) hk
  have hcast_k : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - ((k + 1 : ℕ) : ℝ) := by
    rw [show n - k - 1 = n - (k + 1) by omega, Nat.cast_sub hk]
  have hcast_1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  simpa [hcast_k, hcast_1, sub_mul, one_mul] using h

end Theorem33

/-! ### 5. General Two-Level Helper and Oscillatory Non-Vacuity Witnesses -/

section GeneralAndWitnesses

/-- General two-level Parareal binomial error bound with arbitrary non-negative Lipschitz defect
`α`, coarse stability factor `β ≥ 1`, initial truncation bound `γ`, and fine-solver error `δ₀`. -/
theorem two_level_parareal_general_binom_le {E : Type*} [NormedAddCommGroup E]
    (G F exactStep : ℕ → E → E) (u₀ : E) (n k : ℕ) {α β γ δ₀ : ℝ}
    (hα : 0 ≤ α) (hβ : 1 ≤ β) (hγ : 0 ≤ γ) (hδ₀ : 0 ≤ δ₀)
    (hG_lip : ∀ m < n, ∀ x y : E, ‖G m x - G m y‖ ≤ β * ‖x - y‖)
    (hdiff_lip : ∀ m < n, ∀ x y : E,
      ‖(exactStep m x - G m x) - (exactStep m y - G m y)‖ ≤ α * ‖x - y‖)
    (hloc : ∀ m < n,
      ‖exactStep m (seqTraj exactStep u₀ m) - G m (seqTraj exactStep u₀ m)‖ ≤ γ)
    (hfine : ∀ m < n, ∀ x : E, ‖F m x - exactStep m x‖ ≤ δ₀) :
    ∃ α₀ ∈ Set.Icc 0 α,
      ‖pararealIter G F u₀ (seqTraj G u₀) k n - seqTraj exactStep u₀ n‖ ≤
        (n.choose (k + 1) : ℝ) * γ * α ^ k * β ^ (n - k - 1) +
          (n : ℝ) * δ₀ * β ^ (n - 1) * (1 + α₀) ^ (n - 1) := by
  have h := norm_pararealIter_sub_binomial_le G F exactStep u₀ 0 n k hα (sub_nonneg.mpr hβ) hγ
    zero_le_one hδ₀
    (fun m hm x y ↦ by simpa only [mul_one, add_sub_cancel] using hG_lip m hm x y)
    (fun m hm x y ↦ by simpa only [zero_add, pow_one, mul_one] using hdiff_lip m hm x y)
    (fun m hm ↦ by simpa only [zero_add, pow_one, mul_one] using hloc m hm)
    hfine
  simpa only [zero_add, pow_one, mul_one, add_sub_cancel] using h

private lemma sin_sub_sub_sin_sub_le (a b c d : ℝ) :
    |(Real.sin a - Real.sin b) - (Real.sin c - Real.sin d)| ≤
      |(a - b) - (c - d)| + (|a - c| + |b - d|) * |c - d| := by
  have hint : ∀ x y : ℝ, IntervalIntegrable
      (fun θ : ℝ ↦ Real.cos (y + θ * (x - y)) * (x - y)) volume 0 1 := fun _ _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hrep : ∀ x y : ℝ, Real.sin x - Real.sin y =
      ∫ θ in (0 : ℝ)..1, Real.cos (y + θ * (x - y)) * (x - y) := fun x y ↦ by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ Real.sin (y + s * (x - y)))
        (Real.cos (y + θ * (x - y)) * (x - y)) θ := fun θ _ ↦
      (Real.hasDerivAt_sin _).comp θ
        (by simpa using ((hasDerivAt_id' θ).mul_const (x - y)).const_add y)
    simpa [one_mul, zero_mul, add_zero, add_sub_cancel] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint x y)).symm
  rw [hrep a b, hrep c d, ← intervalIntegral.integral_sub (hint a b) (hint c d)]
  have hle : ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
      ‖Real.cos (b + θ * (a - b)) * (a - b) - Real.cos (d + θ * (c - d)) * (c - d)‖ ≤
        |(a - b) - (c - d)| + (|a - c| + |b - d|) * |c - d| := by
    intro θ hθ
    rw [Real.norm_eq_abs, show Real.cos (b + θ * (a - b)) * (a - b) -
        Real.cos (d + θ * (c - d)) * (c - d) =
        Real.cos (b + θ * (a - b)) * ((a - b) - (c - d)) +
          (Real.cos (b + θ * (a - b)) - Real.cos (d + θ * (c - d))) * (c - d) by ring]
    have h1 : |Real.cos (b + θ * (a - b)) * ((a - b) - (c - d))| ≤ |(a - b) - (c - d)| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    have harg : |(b + θ * (a - b)) - (d + θ * (c - d))| ≤ |a - c| + |b - d| := by
      rw [show (b + θ * (a - b)) - (d + θ * (c - d)) = (1 - θ) * (b - d) + θ * (a - c) by ring]
      have h1m : |1 - θ| = 1 - θ := abs_of_nonneg (sub_nonneg.mpr hθ.2)
      have hθa : |θ| = θ := abs_of_pos hθ.1
      calc |(1 - θ) * (b - d) + θ * (a - c)|
          ≤ (1 - θ) * |b - d| + θ * |a - c| := by
            simpa only [abs_mul, h1m, hθa] using abs_add_le ((1 - θ) * (b - d)) (θ * (a - c))
        _ ≤ 1 * |b - d| + 1 * |a - c| := add_le_add
            (mul_le_mul_of_nonneg_right (by linarith [hθ.1]) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hθ.2 (abs_nonneg _))
        _ = |a - c| + |b - d| := by ring
    have h2 : |(Real.cos (b + θ * (a - b)) - Real.cos (d + θ * (c - d))) * (c - d)| ≤
        (|a - c| + |b - d|) * |c - d| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((Real.abs_cos_sub_cos_le _ _).trans harg) (abs_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  exact (intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (Eventually.of_forall hle) intervalIntegrable_const).trans_eq (by simp)

private lemma lipschitzWith_sin_prod (f : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hf_bnd : ∀ t : ℝ, |f t| ≤ 1) (hf_lip : ∀ t₁ t₂ : ℝ, |f t₁ - f t₂| ≤ L * |t₁ - t₂|) :
    LipschitzWith (Real.toNNReal (L + 1))
      (TauCeti.timeDependentSuspension fun t x ↦ f t * Real.sin x) := by
  rw [lipschitzWith_iff_dist_le_mul]; rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩
  rw [TauCeti.timeDependentSuspension_apply, TauCeti.timeDependentSuspension_apply,
    Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, Real.norm_eq_abs]
  dsimp only
  rw [show f t₁ * Real.sin x₁ - f t₂ * Real.sin x₂ =
      (f t₁ - f t₂) * Real.sin x₁ + f t₂ * (Real.sin x₁ - Real.sin x₂) by ring]
  have h1 : |(f t₁ - f t₂) * Real.sin x₁| ≤ L * dist (t₁, x₁) (t₂, x₂) := by
    rw [abs_mul]
    exact ((mul_le_mul (hf_lip t₁ t₂) (Real.abs_sin_le_one x₁) (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)).trans
      (by rw [← Real.dist_eq]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hL)
  have h2 : |f t₂ * (Real.sin x₁ - Real.sin x₂)| ≤ dist (t₁, x₁) (t₂, x₂) := by
    rw [abs_mul]
    exact ((mul_le_mul (hf_bnd t₂) (Real.abs_sin_sub_sin_le x₁ x₂) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)).trans (by rw [← Real.dist_eq]; exact le_max_right _ _)
  exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq
    (by rw [Real.coe_toNNReal _ (by linarith)]; ring)

private lemma continuous_of_lip_real {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ t₁ t₂ : ℝ, |f t₁ - f t₂| ≤ L * |t₁ - t₂|) : Continuous f := by
  have h : LipschitzWith (Real.toNNReal L) f :=
    lipschitzWith_iff_dist_le_mul.mpr fun t₁ t₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L hL]
      exact hf_lip t₁ t₂
  exact h.continuous

private lemma sin_prod_flow_lip (f : ℝ → ℝ) (hf_bnd : ∀ t : ℝ, |f t| ≤ 1)
    {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension fun t x ↦ f t * Real.sin x))
    {t₀ t : ℝ} (ht0 : t₀ ≤ t) (x y : ℝ) :
    |TauCeti.timeDependentFlow (fun s z ↦ f s * Real.sin z) hv t₀ t x -
        TauCeti.timeDependentFlow (fun s z ↦ f s * Real.sin z) hv t₀ t y| ≤
      Real.exp (t - t₀) * |x - y| := by
  set φx := fun r ↦ TauCeti.timeDependentFlow (fun s z ↦ f s * Real.sin z) hv t₀ (t₀ + r) x
  set φy := fun r ↦ TauCeti.timeDependentFlow (fun s z ↦ f s * Real.sin z) hv t₀ (t₀ + r) y
  have hderiv : ∀ z r,
      HasDerivAt (fun u ↦ TauCeti.timeDependentFlow (fun s w ↦ f s * Real.sin w) hv t₀ (t₀ + u) z)
        ((1 : ℝ) • (f (t₀ + r) * Real.sin
          (TauCeti.timeDependentFlow (fun s w ↦ f s * Real.sin w) hv t₀ (t₀ + r) z))) r :=
    fun z r ↦ by
      rw [one_smul]
      simpa only [Function.comp_def, one_smul] using
        (TauCeti.hasDerivAt_timeDependentFlow _ hv t₀ (t₀ + r) z).scomp r
          ((hasDerivAt_id' r).const_add t₀)
  have hgb := norm_sub_le_exp_of_hasDerivAt (N := fun r z ↦ f (t₀ + r) * Real.sin z)
    (S := Set.univ) (T := t - t₀) (ε := 1) (K := 1)
    (sub_nonneg.mpr ht0) zero_le_one
    (fun r _ u _ w _ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul, one_mul]
      exact (mul_le_mul (hf_bnd _) (Real.abs_sin_sub_sin_le u w)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    (fun r _ ↦ hderiv x r) (fun r _ ↦ hderiv y r) (t - t₀) ⟨sub_nonneg.mpr ht0, le_rfl⟩
  have h0 : φx 0 - φy 0 = x - y := by simp [φx, φy, TauCeti.timeDependentFlow_self]
  simpa only [φx, φy, add_sub_cancel, h0, Real.norm_eq_abs, one_mul, mul_one, mul_comm] using hgb

private lemma sin_prod_flow_bounds (f : ℝ → ℝ) {L ΔT : ℝ} (hL : 0 ≤ L)
    (hΔT0 : 0 ≤ ΔT) (hΔT1 : ΔT ≤ 1) (hf_bnd : ∀ t : ℝ, |f t| ≤ 1)
    (hf_lip : ∀ t₁ t₂ : ℝ, |f t₁ - f t₂| ≤ L * |t₁ - t₂|)
    {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension fun t x ↦ f t * Real.sin x)) :
    let step : ℝ → ℝ → ℝ := fun t₀ x ↦
      TauCeti.timeDependentFlow (fun t y ↦ f t * Real.sin y) hv t₀ (t₀ + ΔT) x
    let euler : ℝ → ℝ → ℝ := fun t₀ x ↦ x + ΔT * (f t₀ * Real.sin x)
    (∀ t₀ x y, ‖euler t₀ x - euler t₀ y‖ ≤ (1 + ΔT) * ‖x - y‖) ∧
      (∀ t₀ x, ‖step t₀ x - euler t₀ x‖ ≤ (L + 1) * ΔT ^ 2) ∧
      (∀ t₀ x y, ‖(step t₀ x - euler t₀ x) - (step t₀ y - euler t₀ y)‖ ≤
        (L + 7) * ΔT ^ 2 * ‖x - y‖) := by
  intro step euler
  have hcont_f : Continuous f := continuous_of_lip_real hL hf_lip
  have hcont_z : ∀ t₀ z : ℝ, Continuous fun s ↦
      f s * Real.sin (TauCeti.timeDependentFlow (fun u w ↦ f u * Real.sin w) hv t₀ s z) :=
    fun _ _ ↦ hcont_f.mul (Real.continuous_sin.comp
      ((TauCeti.continuous_timeDependentFlow _ hv).comp
        ((continuous_const.prodMk continuous_id).prodMk continuous_const)))
  have hstep_sub : ∀ t₀ z : ℝ, step t₀ z - euler t₀ z =
      ∫ s in t₀..(t₀ + ΔT),
        (f s * Real.sin (TauCeti.timeDependentFlow (fun u w ↦ f u * Real.sin w) hv t₀ s z) -
          f t₀ * Real.sin z) := fun t₀ z ↦ by
    dsimp only [step, euler]
    rw [TauCeti.timeDependentFlow_eq_integral _ hv t₀ (t₀ + ΔT) z,
      show ΔT * (f t₀ * Real.sin z) = ∫ _ in t₀..(t₀ + ΔT), f t₀ * Real.sin z by
        rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul],
      add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        ((hcont_z t₀ z).intervalIntegrable _ _) intervalIntegrable_const]
  have hflow_bnd : ∀ t₀ t x, t ∈ Set.Icc t₀ (t₀ + ΔT) →
      |TauCeti.timeDependentFlow (fun s y ↦ f s * Real.sin y) hv t₀ t x - x| ≤ ΔT := by
    intro t₀ t x ht
    rw [TauCeti.timeDependentFlow_eq_integral _ hv t₀ t x, add_sub_cancel_left]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t) (C := 1)
      (f := fun s ↦ f s * Real.sin (TauCeti.timeDependentFlow _ hv t₀ s x)) fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hf_bnd s) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
    rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hle
    exact hle.trans (by linarith [ht.2])
  have hflow_lip : ∀ t₀ t x y, t ∈ Set.Icc t₀ (t₀ + ΔT) →
      |TauCeti.timeDependentFlow (fun s z ↦ f s * Real.sin z) hv t₀ t x -
          TauCeti.timeDependentFlow (fun s z ↦ f s * Real.sin z) hv t₀ t y| ≤
        3 * |x - y| := fun t₀ t x y ht ↦ by
    have hexp : Real.exp (t - t₀) ≤ 3 :=
      (Real.exp_le_exp.mpr (by linarith [ht.2])).trans Real.exp_one_lt_three.le
    exact (sin_prod_flow_lip f hf_bnd hv ht.1 x y).trans
      (mul_le_mul_of_nonneg_right hexp (abs_nonneg _))
  refine ⟨?_, ?_, ?_⟩
  · intro t₀ x y
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [euler]
    rw [show (x + ΔT * (f t₀ * Real.sin x)) - (y + ΔT * (f t₀ * Real.sin y)) =
        (x - y) + ΔT * (f t₀ * (Real.sin x - Real.sin y)) by ring]
    have h2 : |ΔT * (f t₀ * (Real.sin x - Real.sin y))| ≤ ΔT * |x - y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hΔT0]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul (hf_bnd t₀) (Real.abs_sin_sub_sin_le x y)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) hΔT0
    exact (abs_add_le _ _).trans ((add_le_add le_rfl h2).trans_eq (by ring))
  · intro t₀ x
    rw [hstep_sub t₀ x]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t₀ + ΔT)
      (C := (L + 1) * ΔT)
      (f := fun s ↦ f s * Real.sin (TauCeti.timeDependentFlow _ hv t₀ s x) - f t₀ * Real.sin x)
      fun s hs ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hs
        have hs_mem : s ∈ Set.Icc t₀ (t₀ + ΔT) := Ioc_subset_Icc_self hs
        rw [Real.norm_eq_abs, show f s * Real.sin (TauCeti.timeDependentFlow _ hv t₀ s x) -
            f t₀ * Real.sin x =
            (f s - f t₀) * Real.sin (TauCeti.timeDependentFlow _ hv t₀ s x) +
              f t₀ * (Real.sin (TauCeti.timeDependentFlow _ hv t₀ s x) - Real.sin x) by ring]
        have ha : |(f s - f t₀) * Real.sin (TauCeti.timeDependentFlow _ hv t₀ s x)| ≤ L * ΔT := by
          rw [abs_mul]
          calc |f s - f t₀| * |Real.sin _|
              ≤ (L * |s - t₀|) * 1 := mul_le_mul (hf_lip s t₀) (Real.abs_sin_le_one _)
                (abs_nonneg _) (by positivity)
            _ ≤ L * ΔT := by
                rw [mul_one, abs_of_nonneg (sub_nonneg.mpr hs_mem.1)]
                exact mul_le_mul_of_nonneg_left (by linarith [hs_mem.2]) hL
        have hb : |f t₀ * (Real.sin (TauCeti.timeDependentFlow _ hv t₀ s x) - Real.sin x)| ≤
            ΔT := by
          rw [abs_mul]
          exact ((mul_le_mul (hf_bnd t₀) (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul _)).trans (hflow_bnd t₀ s x hs_mem)
        exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
    rw [add_sub_cancel_left, abs_of_nonneg hΔT0] at hle
    exact hle.trans_eq (by ring)
  · intro t₀ x y
    rw [hstep_sub t₀ x, hstep_sub t₀ y, ← intervalIntegral.integral_sub
      ((hcont_z t₀ x).intervalIntegrable _ _ |>.sub intervalIntegrable_const)
      ((hcont_z t₀ y).intervalIntegrable _ _ |>.sub intervalIntegrable_const)]
    have hdiff_flow : ∀ t ∈ Set.Icc t₀ (t₀ + ΔT),
        |(TauCeti.timeDependentFlow (fun s w ↦ f s * Real.sin w) hv t₀ t x - x) -
            (TauCeti.timeDependentFlow (fun s w ↦ f s * Real.sin w) hv t₀ t y - y)| ≤
          3 * ΔT * |x - y| := by
      intro t ht
      rw [TauCeti.timeDependentFlow_eq_integral _ hv t₀ t x,
        TauCeti.timeDependentFlow_eq_integral _ hv t₀ t y, add_sub_cancel_left,
        add_sub_cancel_left, ← intervalIntegral.integral_sub
          ((hcont_z t₀ x).intervalIntegrable t₀ t) ((hcont_z t₀ y).intervalIntegrable t₀ t)]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t)
        (C := 3 * |x - y|)
        (f := fun s ↦ f s * Real.sin (TauCeti.timeDependentFlow _ hv t₀ s x) -
          f s * Real.sin (TauCeti.timeDependentFlow _ hv t₀ s y)) fun s hs ↦ by
          rw [Set.uIoc_of_le ht.1] at hs
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
          exact ((mul_le_mul (hf_bnd s) (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul _)).trans
            (hflow_lip t₀ s x y ⟨hs.1.le, hs.2.trans ht.2⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hle
      exact (hle.trans (mul_le_mul_of_nonneg_left (b := t - t₀) (c := ΔT)
        (by linarith [ht.2]) (by positivity))).trans_eq (by ring)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t₀ + ΔT)
      (C := (L + 7) * ΔT * ‖x - y‖)
      (f := fun s ↦ (f s * Real.sin (TauCeti.timeDependentFlow _ hv t₀ s x) - f t₀ * Real.sin x) -
        (f s * Real.sin (TauCeti.timeDependentFlow _ hv t₀ s y) - f t₀ * Real.sin y))
      fun s hs ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hs
        have hs_mem : s ∈ Set.Icc t₀ (t₀ + ΔT) := Ioc_subset_Icc_self hs
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        set φx := TauCeti.timeDependentFlow (fun u w ↦ f u * Real.sin w) hv t₀ s x
        set φy := TauCeti.timeDependentFlow (fun u w ↦ f u * Real.sin w) hv t₀ s y
        rw [show (f s * Real.sin φx - f t₀ * Real.sin x) -
            (f s * Real.sin φy - f t₀ * Real.sin y) =
            f s * ((Real.sin φx - Real.sin x) - (Real.sin φy - Real.sin y)) +
              (f s - f t₀) * (Real.sin x - Real.sin y) by ring]
        have ha1 : |(Real.sin φx - Real.sin x) - (Real.sin φy - Real.sin y)| ≤
            7 * ΔT * |x - y| := by
          have h1 := hdiff_flow s hs_mem
          have h2 := hflow_lip t₀ s x y hs_mem
          have h3 := hflow_bnd t₀ s y hs_mem
          calc |(Real.sin φx - Real.sin x) - (Real.sin φy - Real.sin y)|
              ≤ |(φx - x) - (φy - y)| + (|φx - φy| + |x - y|) * |φy - y| :=
                sin_sub_sub_sin_sub_le φx x φy y
            _ ≤ 3 * ΔT * |x - y| + (3 * |x - y| + |x - y|) * ΔT := by gcongr
            _ = 7 * ΔT * |x - y| := by ring
        have ha : |f s * ((Real.sin φx - Real.sin x) - (Real.sin φy - Real.sin y))| ≤
            7 * ΔT * |x - y| := by
          rw [abs_mul]
          exact (mul_le_mul (hf_bnd s) ha1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hb : |(f s - f t₀) * (Real.sin x - Real.sin y)| ≤ L * ΔT * |x - y| := by
          rw [abs_mul]
          have hfs : |f s - f t₀| ≤ L * ΔT := (hf_lip s t₀).trans
            (by rw [abs_of_nonneg (sub_nonneg.mpr hs_mem.1)]
                exact mul_le_mul_of_nonneg_left (by linarith [hs_mem.2]) hL)
          exact mul_le_mul hfs (Real.abs_sin_sub_sin_le x y) (abs_nonneg _) (by positivity)
        exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
    rw [add_sub_cancel_left, abs_of_nonneg hΔT0] at hle
    exact hle.trans_eq (by ring)

private noncomputable def oscAvgKernel (η τ : ℝ) : ℝ :=
  if 0 < η then ∫ r in (-1 / 2 : ℝ)..(1 / 2), avgBump r * Real.cos (τ + η * r) else Real.cos τ

private lemma averagedVecField_cos_sin (η τ x : ℝ) :
    averagedVecField (fun s y ↦ Real.cos s * Real.sin y) η τ x =
      oscAvgKernel η τ * Real.sin x := by
  by_cases hη : 0 < η
  · rw [averagedVecField_eq_normalized _ hη]
    simp only [oscAvgKernel, hη, ↓reduceIte, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [smul_eq_mul]; ring
  · simp only [oscAvgKernel, averagedVecField_def, hη, ↓reduceIte]

private lemma oscAvgKernel_bnd (η τ : ℝ) : |oscAvgKernel η τ| ≤ 1 := by
  by_cases hη : 0 < η
  · simp only [oscAvgKernel, hη, ↓reduceIte]
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (a := (-1 / 2 : ℝ)) (b := (1 / 2)) (by norm_num)
      (f := fun r ↦ avgBump r * Real.cos (τ + η * r))
      (Eventually.of_forall fun r _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (avgBump_nonneg r)]
        exact mul_le_of_le_one_right (avgBump_nonneg r) (Real.abs_cos_le_one _))
      ((continuous_avgBump).intervalIntegrable _ _)
    rw [Real.norm_eq_abs, integral_avgBump] at hle
    exact hle
  · simp only [oscAvgKernel, hη, ↓reduceIte]; exact Real.abs_cos_le_one τ

private lemma oscAvgKernel_lip (η τ₁ τ₂ : ℝ) :
    |oscAvgKernel η τ₁ - oscAvgKernel η τ₂| ≤ |τ₁ - τ₂| := by
  by_cases hη : 0 < η
  · simp only [oscAvgKernel, hη, ↓reduceIte]
    have hint : ∀ τ : ℝ, IntervalIntegrable
        (fun r : ℝ ↦ avgBump r * Real.cos (τ + η * r)) volume (-1 / 2 : ℝ) (1 / 2) := fun τ ↦
      (continuous_avgBump.mul (Real.continuous_cos.comp
        (continuous_const.add (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (hint τ₁) (hint τ₂)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (a := (-1 / 2 : ℝ)) (b := (1 / 2)) (by norm_num)
      (f := fun r ↦ avgBump r * Real.cos (τ₁ + η * r) - avgBump r * Real.cos (τ₂ + η * r))
      (Eventually.of_forall fun r _ ↦ by
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (avgBump_nonneg r)]
        refine mul_le_mul_of_nonneg_left ?_ (avgBump_nonneg r)
        simpa [add_sub_add_right_eq_sub] using Real.abs_cos_sub_cos_le (τ₁ + η * r) (τ₂ + η * r))
      ((continuous_avgBump.mul_const |τ₁ - τ₂|).intervalIntegrable _ _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, integral_avgBump, one_mul] at hle
    exact hle
  · simp only [oscAvgKernel, hη, ↓reduceIte]; exact Real.abs_cos_sub_cos_le τ₁ τ₂

/-- Non-vacuity witness for the two-level averaging Parareal theorem on the oscillatory ODE
`y'(t) = cos (t / ε) * sin (y t)` (`ε = 1 / 4`, `η = 1 / 2`, `ΔT = 1 / 4`, `T = 1`, `n = 4`)
with Forward Euler coarse propagation on the averaged vector field. -/
theorem oscillatory_two_level_averaging_witness (u₀ : ℝ) :
    let N : ℝ → ℝ → ℝ := fun τ x ↦ Real.cos τ * Real.sin x
    let ε : ℝ := 1 / 4
    let η : ℝ := 1 / 2
    let ΔT : ℝ := 1 / 4
    let Gbar : ℕ → ℝ → ℝ := fun m x ↦ x + ΔT * averagedVecField N η ((m : ℝ) * ΔT / ε) x
    N 0 1 ≠ 0 ∧ N Real.pi 1 ≠ N 0 1 ∧ Gbar 0 1 ≠ 1 ∧
      ∃ (K_phys : ℝ≥0)
        (hphys : LipschitzWith K_phys (TauCeti.timeDependentSuspension fun t x ↦ N (t / ε) x)),
        ∃ C ≥ 0, ∀ k₁ : ℕ,
          ‖pararealIter Gbar (scaledFlowStep N ε hphys ΔT) u₀ (seqTraj Gbar u₀) k₁ 4 -
              seqTraj (scaledFlowStep N ε hphys ΔT) u₀ 4‖ ≤
            C ^ (k₁ + 1) / ((k₁ + 1).factorial : ℝ) * Real.exp C *
              (ε * η + 11 * ΔT ^ 1) * (ε * η / ΔT + 11 * ΔT ^ 1) ^ k₁ := by
  intro N ε η ΔT Gbar
  let DN : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun τ x ↦
    (Real.cos τ * Real.cos x) • ContinuousLinearMap.id ℝ ℝ
  have hphys := lipschitzWith_sin_prod (fun t ↦ Real.cos (t / ε)) (L := 4) (by norm_num)
    (fun _ ↦ Real.abs_cos_le_one _)
    (fun t₁ t₂ ↦ (Real.abs_cos_sub_cos_le _ _).trans_eq (by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < ε)]
      dsimp only [ε]; ring))
  have hphys_avg := lipschitzWith_timeDependentSuspension_averaged_div N (by norm_num : 0 < ε) η
    hphys
  let fAvg : ℝ → ℝ := fun t ↦ oscAvgKernel η (t / ε)
  have hfAvg_bnd : ∀ t, |fAvg t| ≤ 1 := fun t ↦ oscAvgKernel_bnd η (t / ε)
  have hfAvg_lip : ∀ t₁ t₂, |fAvg t₁ - fAvg t₂| ≤ 4 * |t₁ - t₂| := fun t₁ t₂ ↦
    (oscAvgKernel_lip η (t₁ / ε) (t₂ / ε)).trans_eq (by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < ε)]; ring)
  have hphys_avg' := lipschitzWith_sin_prod fAvg (by norm_num) hfAvg_bnd hfAvg_lip
  have havg_eq : (fun t x ↦ averagedVecField N η (t / ε) x) =
      fun t x ↦ fAvg t * Real.sin x := by
    ext t x; exact averagedVecField_cos_sin η (t / ε) x
  have hstep_avg_eq : ∀ m x,
      scaledFlowStep (averagedVecField N η) ε hphys_avg ΔT m x =
        TauCeti.timeDependentFlow (fun t y ↦ fAvg t * Real.sin y) hphys_avg'
          ((m : ℝ) * ΔT) ((m : ℝ) * ΔT + ΔT) x := fun m x ↦ by
    rw [scaledFlowStep_apply, show (((m + 1 : ℕ) : ℝ) * ΔT) = (m : ℝ) * ΔT + ΔT by
      push_cast; ring]
    let y : ℝ → ℝ := fun u ↦
      TauCeti.timeDependentFlow (fun t w ↦ averagedVecField N η (t / ε) w) hphys_avg
        ((m : ℝ) * ΔT) u x
    have hy : ∀ u, HasDerivAt y (fAvg u * Real.sin (y u)) u := fun u ↦ by
      rw [← congrFun (congrFun havg_eq u) (y u)]
      exact TauCeti.hasDerivAt_timeDependentFlow _ hphys_avg ((m : ℝ) * ΔT) u x
    exact (TauCeti.eq_timeDependentFlow _ hphys_avg' hy ((m : ℝ) * ΔT) ((m : ℝ) * ΔT + ΔT)).trans
      (by simp [y, TauCeti.timeDependentFlow_self])
  have hGbar_eq : ∀ m x, Gbar m x = x + ΔT * (fAvg ((m : ℝ) * ΔT) * Real.sin x) := fun m x ↦ by
    dsimp only [Gbar]; rw [averagedVecField_cos_sin]
  obtain ⟨hGlip_b, hloc_b, hdiff_b⟩ :=
    sin_prod_flow_bounds fAvg (L := 4) (ΔT := ΔT) (by norm_num) (by norm_num) (by norm_num)
      hfAvg_bnd hfAvg_lip hphys_avg'
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  refine ⟨?_, ?_, ?_, _, hphys, ?_⟩
  · dsimp only [N]; rw [Real.cos_zero, one_mul]; exact hsin1.ne'
  · dsimp only [N]; rw [Real.cos_pi, Real.cos_zero]; linarith
  · dsimp only [Gbar]; rw [Nat.cast_zero, zero_mul, zero_div, averagedVecField_cos_sin]
    have hker_pos : 0 < oscAvgKernel η 0 := by
      simp only [oscAvgKernel, show (0 : ℝ) < η by norm_num, ↓reduceIte]
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        ((continuous_avgBump.mul (Real.continuous_cos.comp
          (continuous_const.add (continuous_const.mul continuous_id)))).intervalIntegrable _ _)
        (fun r hr ↦ mul_pos (avgBump_pos_of_abs_lt (abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩))
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.1, Real.two_le_pi],
            by linarith [hr.2, Real.two_le_pi]⟩))
        (by norm_num)
    have hpos : 0 < ΔT * (oscAvgKernel η 0 * Real.sin 1) :=
      mul_pos (by dsimp only [ΔT]; norm_num) (mul_pos hker_pos hsin1)
    linarith
  · exact thm_3_2_two_level_averaging N DN Gbar u₀ 4 1 (T := 1) (ΔT := ΔT) (ε := ε) (η := η)
      (M := 1) (K₁ := 1) (K₂ := 1) (C₂ := 1) (κ := 11)
      (by norm_num) (by norm_num) (by norm_num) zero_le_one zero_le_one zero_le_one zero_le_one
      (by norm_num) (by norm_num) hphys
      ((Real.continuous_cos.comp continuous_fst).mul
        (Real.continuous_sin.comp continuous_snd)).continuousOn
      (fun τ _ x ↦ by
        rw [Real.norm_eq_abs]; dsimp only [N]; rw [abs_mul]
        exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      (fun τ _ x ↦ ((Real.hasDerivAt_sin x).const_mul (Real.cos τ)).hasFDerivAt.congr_fderiv
        (by ext; simp [DN, mul_comm]))
      (fun τ _ ↦ by dsimp only [DN]; fun_prop)
      (fun τ _ x ↦ by
        dsimp only [DN]
        refine (norm_smul_le _ _).trans ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul ((mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
          ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      (fun τ _ u v ↦ by
        dsimp only [DN]; rw [← sub_smul]
        refine (norm_smul_le _ _).trans ?_
        rw [← mul_sub, Real.norm_eq_abs, abs_mul]
        have h1 : |Real.cos τ| * |Real.cos u - Real.cos v| ≤ 1 * |u - v| :=
          mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_sub_cos_le u v)
            (abs_nonneg _) zero_le_one
        exact (mul_le_mul h1 ContinuousLinearMap.norm_id_le (norm_nonneg _)
          (by positivity)).trans_eq (by rw [mul_one, Real.norm_eq_abs]))
      (fun m _ x y ↦ by simpa only [hGbar_eq, one_mul] using hGlip_b ((m : ℝ) * ΔT) x y)
      (fun m _ ↦ by
        have h1 := hloc_b ((m : ℝ) * ΔT)
          (seqTraj (scaledFlowStep (averagedVecField N η) ε hphys_avg ΔT) u₀ m)
        dsimp only at h1; rw [← hstep_avg_eq, ← hGbar_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)))
      (fun m _ x y ↦ by
        have h1 := hdiff_b ((m : ℝ) * ΔT) x y
        dsimp only at h1; rw [← hstep_avg_eq, ← hstep_avg_eq, ← hGbar_eq, ← hGbar_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) (norm_nonneg _)))

/-- Non-vacuity witness for the repaired two-level non-exact Parareal theorem on the oscillatory
ODE `y'(t) = cos (4 t) * sin (y t)` (`ΔT₁ = 1 / 4`, `ΔT₀ = 1 / 16`, `T = 1`, `n = 4`) using
Forward Euler coarse propagation `G` and 4-substep Forward Euler fine propagation `P₀`. -/
theorem oscillatory_two_level_nonexact_witness (u₀ : ℝ) (k : ℕ) :
    let f : ℝ → ℝ := fun t ↦ Real.cos (4 * t)
    let ΔT₁ : ℝ := 1 / 4
    let ΔT₀ : ℝ := 1 / 16
    let G : ℕ → ℝ → ℝ := fun m x ↦ x + ΔT₁ * (f ((m : ℝ) * ΔT₁) * Real.sin x)
    let P₀ : ℕ → ℝ → ℝ := fun m x ↦
      seqTraj (fun j y ↦ y + ΔT₀ * (f (((m * 4 + j : ℕ) : ℝ) * ΔT₀) * Real.sin y)) x 4
    G 0 1 ≠ 1 ∧ P₀ 0 1 ≠ 1 ∧
      ∃ (K : ℝ≥0)
        (hv : LipschitzWith K (TauCeti.timeDependentSuspension fun t x ↦ f t * Real.sin x)),
        let exactStep : ℕ → ℝ → ℝ := fun m x ↦
          TauCeti.timeDependentFlow (fun t y ↦ f t * Real.sin y) hv
            ((m : ℝ) * ΔT₁) (((m + 1 : ℕ) : ℝ) * ΔT₁) x
        ‖pararealIter G P₀ u₀ (seqTraj G u₀) k 4 - seqTraj exactStep u₀ 4‖ ≤
          11 * 11 ^ k * ((4 : ℝ) * ΔT₁) ^ (k + 1) / ((k + 1).factorial : ℝ) *
              Real.exp (1 * (((4 - k - 1 : ℕ) : ℝ) * ΔT₁)) * ΔT₁ ^ (1 * (k + 1)) +
            Real.exp (1 * (((4 - 1 : ℕ) : ℝ) * ΔT₁) +
                11 * ΔT₁ ^ 1 * (((4 - 1 : ℕ) : ℝ) * ΔT₁)) *
              (15 * 1 * ΔT₀ ^ 1) := by
  intro f ΔT₁ ΔT₀ G P₀
  have hf_bnd : ∀ t : ℝ, |f t| ≤ 1 := fun _ ↦ Real.abs_cos_le_one _
  have hf_lip : ∀ t₁ t₂ : ℝ, |f t₁ - f t₂| ≤ 4 * |t₁ - t₂| := fun t₁ t₂ ↦
    (Real.abs_cos_sub_cos_le _ _).trans_eq (by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)])
  have hv := lipschitzWith_sin_prod f (by norm_num) hf_bnd hf_lip
  set exactStep : ℕ → ℝ → ℝ := fun m x ↦
    TauCeti.timeDependentFlow (fun t y ↦ f t * Real.sin y) hv
      ((m : ℝ) * ΔT₁) (((m + 1 : ℕ) : ℝ) * ΔT₁) x
  obtain ⟨hGlip1, hGloc1, hGdiff1⟩ := sin_prod_flow_bounds f (L := 4) (ΔT := ΔT₁)
    (by norm_num) (by norm_num) (by norm_num) hf_bnd hf_lip hv
  obtain ⟨_, hPloc0, _⟩ := sin_prod_flow_bounds f (L := 4) (ΔT := ΔT₀)
    (by norm_num) (by norm_num) (by norm_num) hf_bnd hf_lip hv
  have hexact_eq : ∀ m x, exactStep m x =
      TauCeti.timeDependentFlow (fun t y ↦ f t * Real.sin y) hv
        ((m : ℝ) * ΔT₁) ((m : ℝ) * ΔT₁ + ΔT₁) x := fun m x ↦ by
    dsimp only [exactStep]
    rw [show (((m + 1 : ℕ) : ℝ) * ΔT₁) = (m : ℝ) * ΔT₁ + ΔT₁ by push_cast; ring]
  have hfine : ∀ m < 4, ∀ x : ℝ, ‖P₀ m x - exactStep m x‖ ≤ 15 * ΔT₁ * ΔT₀ ^ 1 := by
    intro m _ x
    let z := seqTraj (fun j y ↦ y + ΔT₀ * (f (((m * 4 + j : ℕ) : ℝ) * ΔT₀) * Real.sin y)) x
    let w : ℕ → ℝ := fun j ↦ TauCeti.timeDependentFlow (fun t y ↦ f t * Real.sin y) hv
      ((m : ℝ) * ΔT₁) (((m * 4 + j : ℕ) : ℝ) * ΔT₀) x
    have hind : ∀ j : ℕ, ‖z j - w j‖ ≤ (j : ℝ) * Real.exp ((j : ℝ) * ΔT₀) * (5 * ΔT₀ ^ 2) := by
      intro j
      induction j with
      | zero =>
        have hw0 : w 0 = x := by
          dsimp only [w]
          rw [show ((m * 4 + 0 : ℕ) : ℝ) * ΔT₀ = (m : ℝ) * ΔT₁ by
            dsimp only [ΔT₀, ΔT₁]; push_cast; ring]
          exact TauCeti.timeDependentFlow_self _ hv _ x
        simp [z, hw0]
      | succ j ih =>
        set tj : ℝ := ((m * 4 + j : ℕ) : ℝ) * ΔT₀
        have hw_next : w (j + 1) =
            TauCeti.timeDependentFlow (fun t y ↦ f t * Real.sin y) hv tj (tj + ΔT₀) (w j) := by
          dsimp only [w]
          rw [show ((m * 4 + (j + 1) : ℕ) : ℝ) * ΔT₀ = tj + ΔT₀ by
            dsimp only [tj]; push_cast; ring]
          exact (TauCeti.timeDependentFlow_trans _ hv ((m : ℝ) * ΔT₁) tj (tj + ΔT₀) x).symm
        have hz_next : z (j + 1) = z j + ΔT₀ * (f tj * Real.sin (z j)) := by
          dsimp only [z]; rw [seqTraj_succ]
        rw [hz_next, hw_next]
        have ha : ‖(z j + ΔT₀ * (f tj * Real.sin (z j))) -
            TauCeti.timeDependentFlow (fun t y ↦ f t * Real.sin y) hv tj (tj + ΔT₀) (z j)‖ ≤
            5 * ΔT₀ ^ 2 := by
          rw [norm_sub_rev]; exact (hPloc0 tj (z j)).trans_eq (by norm_num)
        have hb : ‖TauCeti.timeDependentFlow (fun t y ↦ f t * Real.sin y) hv tj (tj + ΔT₀) (z j) -
            TauCeti.timeDependentFlow (fun t y ↦ f t * Real.sin y) hv tj (tj + ΔT₀) (w j)‖ ≤
            Real.exp ΔT₀ * ‖z j - w j‖ := by
          have ht0 : tj ≤ tj + ΔT₀ := by dsimp only [ΔT₀]; linarith
          simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
            sin_prod_flow_lip f hf_bnd hv ht0 (z j) (w j)
        have hexp_ge : 1 ≤ Real.exp (((j + 1 : ℕ) : ℝ) * ΔT₀) := Real.one_le_exp (by positivity)
        have hexp_add : Real.exp ΔT₀ * Real.exp ((j : ℝ) * ΔT₀) =
            Real.exp (((j + 1 : ℕ) : ℝ) * ΔT₀) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        calc ‖(z j + ΔT₀ * (f tj * Real.sin (z j))) -
              TauCeti.timeDependentFlow (fun t y ↦ f t * Real.sin y) hv tj (tj + ΔT₀) (w j)‖
            ≤ ‖(z j + ΔT₀ * (f tj * Real.sin (z j))) -
                TauCeti.timeDependentFlow (fun t y ↦ f t * Real.sin y) hv tj (tj + ΔT₀) (z j)‖ +
              ‖TauCeti.timeDependentFlow (fun t y ↦ f t * Real.sin y) hv tj (tj + ΔT₀) (z j) -
                TauCeti.timeDependentFlow (fun t y ↦ f t * Real.sin y) hv tj (tj + ΔT₀) (w j)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ 5 * ΔT₀ ^ 2 + Real.exp ΔT₀ * ((j : ℝ) * Real.exp ((j : ℝ) * ΔT₀) *
                (5 * ΔT₀ ^ 2)) :=
              add_le_add ha (hb.trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le))
          _ ≤ 5 * ΔT₀ ^ 2 * Real.exp (((j + 1 : ℕ) : ℝ) * ΔT₀) +
                (j : ℝ) * (Real.exp ΔT₀ * Real.exp ((j : ℝ) * ΔT₀)) * (5 * ΔT₀ ^ 2) :=
              add_le_add (le_mul_of_one_le_right (by positivity) hexp_ge) (le_of_eq (by ring))
          _ = ((j + 1 : ℕ) : ℝ) * Real.exp (((j + 1 : ℕ) : ℝ) * ΔT₀) * (5 * ΔT₀ ^ 2) := by
              rw [hexp_add]; push_cast; ring
    have hw4 : w 4 = exactStep m x := by
      dsimp only [w, exactStep]
      rw [show ((m * 4 + 4 : ℕ) : ℝ) * ΔT₀ = (((m + 1 : ℕ) : ℝ) * ΔT₁) by
        dsimp only [ΔT₀, ΔT₁]; push_cast; ring]
    rw [← hw4]
    refine (hind 4).trans ?_
    have hexp_le : Real.exp ((4 : ℝ) * ΔT₀) ≤ 3 :=
      (Real.exp_le_exp.mpr (by dsimp only [ΔT₀]; norm_num)).trans Real.exp_one_lt_three.le
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num]
    calc 4 * Real.exp (4 * ΔT₀) * (5 * ΔT₀ ^ 2) ≤ 4 * 3 * (5 * ΔT₀ ^ 2) := by gcongr
      _ = 15 * ΔT₁ * ΔT₀ ^ 1 := by dsimp only [ΔT₀, ΔT₁]; norm_num
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  refine ⟨?_, ?_, _, hv, ?_⟩
  · dsimp only [G, f]; rw [Nat.cast_zero, zero_mul, mul_zero, Real.cos_zero, one_mul]
    have hpos : 0 < ΔT₁ * Real.sin 1 := mul_pos (by dsimp only [ΔT₁]; norm_num) hsin1
    linarith
  · let z := seqTraj (fun j y ↦ y + ΔT₀ * (Real.cos (4 * ((j : ℝ) * ΔT₀)) * Real.sin y)) 1
    have hz_bounds : ∀ j ≤ 4, 1 ≤ z j ∧ z j ≤ 1 + (j : ℝ) * ΔT₀ ∧ (0 < j → 1 < z j) := by
      intro j hj; induction j with
      | zero => simp [z]
      | succ j ih =>
        obtain ⟨hj1, hj2, _⟩ := ih (Nat.le_of_succ_le hj)
        have hj3 : (j : ℝ) ≤ 3 := by exact_mod_cast (by omega : j ≤ 3)
        have hΔ₀ : ΔT₀ = 1 / 16 := rfl
        have hmul : (j : ℝ) * ΔT₀ ≤ 3 / 16 := by rw [hΔ₀]; linarith [hj3]
        have hsin_pos : 0 < Real.sin (z j) := Real.sin_pos_of_pos_of_lt_pi (by linarith)
          ((hj2.trans (add_le_add (le_refl 1) hmul)).trans_lt (by linarith [Real.two_le_pi]))
        have hcos_pos : 0 < Real.cos (4 * ((j : ℝ) * ΔT₀)) := by
          have harg0 : 0 ≤ 4 * ((j : ℝ) * ΔT₀) := by rw [hΔ₀]; positivity
          have harg1 : 4 * ((j : ℝ) * ΔT₀) ≤ 3 / 4 := by rw [hΔ₀]; linarith [hj3]
          exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi],
            by linarith [Real.two_le_pi]⟩
        have hstep_pos : 0 < ΔT₀ * (Real.cos (4 * ((j : ℝ) * ΔT₀)) * Real.sin (z j)) :=
          mul_pos (by rw [hΔ₀]; norm_num) (mul_pos hcos_pos hsin_pos)
        have hstep_le : ΔT₀ * (Real.cos (4 * ((j : ℝ) * ΔT₀)) * Real.sin (z j)) ≤ ΔT₀ :=
          (mul_le_mul_of_nonneg_left ((mul_le_mul (Real.cos_le_one _) (Real.sin_le_one _)
            hsin_pos.le zero_le_one).trans_eq (one_mul 1)) (by rw [hΔ₀]; norm_num)).trans_eq
            (mul_one _)
        rw [show z (j + 1) = z j + ΔT₀ * (Real.cos (4 * ((j : ℝ) * ΔT₀)) * Real.sin (z j)) by
          dsimp only [z]; rw [seqTraj_succ]]
        exact ⟨by linarith, (add_le_add hj2 hstep_le).trans_eq (by push_cast; ring),
          fun _ ↦ by linarith⟩
    rw [show P₀ 0 1 = z 4 by simp [P₀, z, f]]
    exact ((hz_bounds 4 le_rfl).2.2 (by norm_num)).ne'
  · exact thm_3_3_two_level_nonexact G P₀ exactStep u₀ 1 1 4 k
      (C₁ := 11) (C₂ := 1) (C₃ := 11) (c := 15) (ΔT₁ := ΔT₁) (ΔT₀ := ΔT₀) (T := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by dsimp only [ΔT₁]; norm_num)
      (fun m _ x y ↦ by simpa only [G, one_mul] using hGlip1 ((m : ℝ) * ΔT₁) x y)
      (fun m _ x y ↦ by
        dsimp only [G]; have h := hGdiff1 ((m : ℝ) * ΔT₁) x y; dsimp only at h
        rw [← hexact_eq m x, ← hexact_eq m y] at h
        exact h.trans_eq (by norm_num))
      (fun m _ ↦ by
        dsimp only [G]; have h := hGloc1 ((m : ℝ) * ΔT₁) (seqTraj exactStep u₀ m); dsimp only at h
        rw [← hexact_eq m _] at h
        exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)))
      hfine

end GeneralAndWitnesses

end Papers.arxiv_2211_17239
