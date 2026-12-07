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
public import PaperLib.NumericalAnalysis.TimeIntegration.Parareal.Convergence
public import PaperLib.NumericalAnalysis.TimeIntegration.ModulationAveraging
public import TauCeti.Dynamics.Flow.TimeDependent
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2211_17239.Defs

import PaperLib.NumericalAnalysis.TimeIntegration.OscillatoryDamping
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples for Discrepancies in `arXiv:2211.17239v4`

Formal counterexamples on genuine Parareal, ODE flow, and multilevel recurrence instances verifying
the discrepancies documented in `README.md#formalization-notes` for `version2.tex`:

1. **Theorem 3.3 (lines 348–351)**: states the error bound for
   `U_n^{k+1}` rather than `U_n^k`; disproved at `n = 2, k = 0` on the affine ODE flow
   `u'(t) = (Real.log 3) * (u(t) - 1)` (`exactStep _ x = 3 * x - 2`, `G _ _ = 0`, `F = exactStep`,
   `u₀ = 1`).
2. **Corollary 3.4.1 (lines 489–498)**: states `U_n^{k+1}` rather than `U_n^k` and uses `ΔT₁`
   instead of `ΔT_{L-1}` (with `ΔT₁` missing `^{p_c}` in the second exponential); disproved on a
   3-level uniform-coarsening Parareal instance (`L = 3, N = 2`) both verbatim and with `U_n^k`.
3. **Lemma A.5 (line 1356)**: states `δ₀` using `p_c` instead of `p₀`; disproved when `p_c = 1`
   and `p₀ = 2`.
4. **Lemma A.6 (lines 1390, 1393)**: omits one factor of `ΔT_{L-1}` (exponent `k p_c + k + p_c`
   instead of `k p_c + k + p_c + 1`) and omits `^{p_c}` on `ΔT_{L-1}` in the exponential; disproved
   at `L = 2, N = 3, ΔT₁ = 2, p_c = 1, k = 0`.
5. **Lemma A.7 (line 1427)**: writes `1 - 1 / N^(L - 1 - l)` instead of `1 - 1 / N^(L - l)` in
   the `C₂ * T` exponent; disproved at `L = 2, l = 1, N = 2, C₂ = 1, T = 2`.
6. **Section 5.5 RSWE complexity comparisons (lines 1074, 1076)**: states `k₂ < 28` for the `F = 1`
   three-level complexity advantage (`N₀ = N₁ = 20, N₂ = 240, k₁ = 3`), whereas
   `threeLevelComplexity 3 19 20 20 240 = 7460 > 7280 = twoLevelComplexity 40 2400 2` (so the
   strict advantage holds for `k₂ ≤ 18`, still covering `k₂ = 13`); and for `F = 1 / 100`,
   states `4560` instead of `twoLevelComplexity 60 1500 2 = 4620` (plus `N = 1/100` for
   `F = 1/100`).
7. **Theorem 3.2 / Lemma B.2 spatial regularity (lines 311–318, 1685–1748)**: boundedness and
   global spatial `1`-Lipschitzness of `N` alone do not yield an `O(ε * η)` Lipschitz constant for
   `M₁ = E - Ē`; disproved on `N τ (x, y) = (cos τ, sin τ * min (max x 0) 1)` on `ℝ × ℝ`, showing
   why spatial `C^{1,1}` (`K₂`, as used in Appendix B) is mathematically necessary.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2211_17239

open NumericalAnalysis.Parareal

/-! ### 1. Theorem 3.3 (`U_n^{k+1}` vs `U_n^k`) -/

/-- Exact flow of `u'(t) = Real.log 3 * (u t - 1)` over unit time step `ΔT₁ = 1` evaluates to
`3 * x - 2`. -/
theorem affineDecay_unitFlow_eq (x : ℝ) :
    let u : ℝ → ℝ := fun t ↦ 1 + (x - 1) * Real.exp (Real.log 3 * t)
    u 0 = x ∧ (∀ t : ℝ, HasDerivAt u (Real.log 3 * (u t - 1)) t) ∧ u 1 = 3 * x - 2 := by
  intro u
  refine ⟨by simp [u], fun t ↦ ?_, ?_⟩
  · have hlin : HasDerivAt (fun s : ℝ ↦ Real.log 3 * s) (Real.log 3) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.log 3)
    have hexp : HasDerivAt (fun s : ℝ ↦ 1 + (x - 1) * Real.exp (Real.log 3 * s))
        (0 + (x - 1) * (Real.exp (Real.log 3 * t) * Real.log 3)) t :=
      (hasDerivAt_const t (1 : ℝ)).add ((hlin.exp).const_mul (x - 1))
    refine hexp.congr_deriv ?_
    dsimp only [u]; ring
  · simp only [u, mul_one, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    ring

/-- Counterexample showing that the two-level non-exact fine-propagator error bound fails if the
left-hand side uses iterate `k + 1` instead of `k`: on the time-1 flow `exactStep _ x = 3 * x - 2`
of `u' = (log 3)(u - 1)` with `G _ _ = 0`, `F = exactStep`, `u₀ = 1`, `ΔT₁ = 1`, `C₁ = 3`,
`C₂ = 0`, `C₃ = 1`, `c = 0`, `p₁ = 1`, `n = 2`, `k = 0`, all coarse and fine hypotheses hold
while `‖u(T_2) - U_2^{0+1}‖ = 3 > 2`. -/
theorem erratum_thm_3_3_counterexample :
    let G : ℕ → ℝ → ℝ := fun _ _ ↦ 0
    let exactStep : ℕ → ℝ → ℝ := fun _ x ↦ 3 * x - 2
    let F : ℕ → ℝ → ℝ := exactStep
    let u₀ : ℝ := 1
    let ΔT₁ : ℝ := 1
    let ΔT₀ : ℝ := 1
    let T : ℝ := 2
    let C₁ : ℝ := 3
    let C₂ : ℝ := 0
    let C₃ : ℝ := 1
    let c : ℝ := 0
    let p₁ : ℕ := 1
    let p₀ : ℕ := 1
    let n : ℕ := 2
    let k : ℕ := 0
    (∀ m < n, ∀ x y : ℝ, ‖G m x - G m y‖ ≤ (1 + C₂ * ΔT₁) * ‖x - y‖) ∧
    (∀ m < n, ∀ x y : ℝ,
      ‖(exactStep m x - G m x) - (exactStep m y - G m y)‖ ≤ C₁ * ΔT₁ ^ (p₁ + 1) * ‖x - y‖) ∧
    (∀ m < n,
      ‖exactStep m (seqTraj exactStep u₀ m) - G m (seqTraj exactStep u₀ m)‖ ≤
        C₃ * ΔT₁ ^ (p₁ + 1)) ∧
    (∀ m < n, ∀ x : ℝ, ‖F m x - exactStep m x‖ ≤ c * ΔT₁ * ΔT₀ ^ p₀) ∧
    ((n.choose (k + 1) : ℝ) * (C₃ * ΔT₁ ^ (p₁ + 1)) * (C₁ * ΔT₁ ^ (p₁ + 1)) ^ k *
        (1 + C₂ * ΔT₁) ^ (n - k - 1) +
      (c * T * ΔT₀ ^ p₀) * (1 + C₂ * ΔT₁) ^ (n - 1) *
        (1 + C₁ * ΔT₁ ^ (p₁ + 1)) ^ (n - 1) <
      ‖seqTraj exactStep u₀ n - pararealIter G F u₀ (seqTraj G u₀) (k + 1) n‖) ∧
    (C₃ * C₁ ^ k * (((n : ℝ) * ΔT₁) ^ (k + 1)) / ((k + 1).factorial : ℝ) *
        Real.exp (C₂ * (((n : ℝ) * ΔT₁) - ((k + 1 : ℕ) : ℝ) * ΔT₁)) *
        ΔT₁ ^ (p₁ * (k + 1)) +
      Real.exp (C₂ * (((n : ℝ) * ΔT₁) - ΔT₁) +
        C₁ * ΔT₁ ^ p₁ * (((n : ℝ) * ΔT₁) - ΔT₁)) * (c * T * ΔT₀ ^ p₀) <
      ‖seqTraj exactStep u₀ n - pararealIter G F u₀ (seqTraj G u₀) (k + 1) n‖) := by
  intro G exactStep F u₀ ΔT₁ ΔT₀ T C₁ C₂ C₃ c p₁ p₀ n k
  have hseq : ∀ m : ℕ, seqTraj exactStep u₀ m = 1 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp only [seqTraj_succ, ih, exactStep]; norm_num
  have hU0 : seqTraj G u₀ 0 = 1 ∧ seqTraj G u₀ 1 = 0 ∧ seqTraj G u₀ 2 = 0 := by
    refine ⟨rfl, rfl, rfl⟩
  have hU1_2 : pararealIter G F u₀ (seqTraj G u₀) 1 2 = -2 := by
    rw [pararealIter_succ, pararealIter_zero, pararealStep_succ, pararealStep_succ,
      pararealStep_zero]
    simp [G, F, exactStep, u₀]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ x y; simp [G, C₂]
  · intro _ _ x y
    dsimp only [exactStep, G, C₁, ΔT₁, p₁]
    simp only [sub_zero, one_pow, mul_one]
    have hmul : (3 * x - 2) - (3 * y - 2) = 3 * (x - y) := by ring
    rw [hmul, norm_mul, Real.norm_of_nonneg (by norm_num)]
  · intro m _; rw [hseq m]
    dsimp only [exactStep, G, C₃, ΔT₁, p₁]; norm_num
  · intro _ _ _; simp [F, c]
  · rw [hseq 2, hU1_2]
    norm_num [C₁, C₂, C₃, ΔT₁, ΔT₀, T, c, p₁, p₀, n, k]
  · rw [hseq 2, hU1_2]
    norm_num [C₁, C₂, C₃, ΔT₁, ΔT₀, T, c, p₁, p₀, n, k]

/-! ### 2. Uniform-Coarsening Corollary (`U_n^{k+1}` and `ΔT₁` vs `ΔT_{L-1}`) -/

/-- Counterexample on a 3-level uniform-coarsening Parareal hierarchy (`L = 3, N = 2`, `E₀ _ x = x`,
`F₀ = E₀`, `G 1 _ x = x`, `G 2 _ x = -x + 1`, `u₀ = 0`, `ΔT₀ = 1`, `ΔT₁ = 2`, `ΔT₂ = 4`, `T = 8`,
`C₁ = 1 / 32`, `C₂ = 0`, `C₃ = 1 / 64`, `c = 0`, `p_c = 2`, `k = 0`) where all hypotheses hold while
the `U_n^{k+1}` and `ΔT₁` bound evaluates to `exp(4 / 7) / 3 < 1`, strictly below the actual
error `2`. -/
theorem erratum_cor_3_5_verbatim_counterexample :
    let E₀ : ℕ → ℝ → ℝ := fun _ x ↦ x
    let F₀ : ℕ → ℝ → ℝ := E₀
    let G : ℕ → ℕ → ℝ → ℝ := fun j _ x ↦ if j = 1 then x else -x + 1
    let N : ℕ := 2
    let L : ℕ := 3
    let ΔT₀ : ℝ := 1
    let ΔT₁ : ℝ := 2
    let T : ℝ := 8
    let C₁ : ℝ := 1 / 32
    let C₂ : ℝ := 0
    let C₃ : ℝ := 1 / 64
    let c : ℝ := 0
    let p_c : ℕ := 2
    let p₀ : ℕ := 1
    let k : ℕ := 0
    let u₀ : ℝ := 0
    (∀ j ∈ Finset.Icc 1 (L - 1), ∀ (m : ℕ) (x y : ℝ),
      ‖G j m x - G j m y‖ ≤ (1 + C₂ * levelStep ΔT₀ N j) * ‖x - y‖) ∧
    (∀ j ∈ Finset.Icc 1 (L - 1), ∀ (m : ℕ) (x y : ℝ),
      ‖(exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x) -
          (exactMultilevelRollout E₀ N (j - 1) (m * N) y N - G j m y)‖ ≤
        C₁ * levelStep ΔT₀ N j ^ (p_c + 1) * ‖x - y‖) ∧
    (∀ j ∈ Finset.Icc 1 (L - 1), ∀ (m : ℕ),
      ‖exactMultilevelRollout E₀ N (j - 1) (m * N) u₀ N - G j m u₀‖ ≤
        C₃ * levelStep ΔT₀ N j ^ (p_c + 1)) ∧
    (∀ (offset : ℕ) (x : ℝ),
      ‖seqTraj (fun m ↦ F₀ (offset + m)) x N - seqTraj (fun m ↦ E₀ (offset + m)) x N‖ ≤
        c * ΔT₁ * ΔT₀ ^ p₀) ∧
    (c * T * ΔT₀ ^ p₀ * Real.exp (C₂ * T * (1 - 1 / (N : ℝ) ^ L) / (1 - 1 / (N : ℝ)) +
          C₁ * T * ΔT₁ ^ p_c * (1 - 1 / (N : ℝ) ^ (L * (p_c + 1))) /
            (1 - 1 / (N : ℝ) ^ (p_c + 1))) +
        Real.exp (C₂ * T / (1 - 1 / (N : ℝ)) +
            C₁ * T * ΔT₁ / (1 - 1 / (N : ℝ) ^ (p_c + 1))) *
          C₃ * C₁ ^ k * (N.choose (k + 1) : ℝ) /
            (1 - 1 / (N : ℝ) ^ (k * p_c + k + p_c)) *
            ΔT₁ ^ (k * p_c + k + p_c + 1) <
      ‖exactMultilevelRollout E₀ N (L - 1) 0 u₀ N -
        multilevelParareal G F₀ N (fun _ ↦ k + 1) (L - 1) 0 u₀ N‖) := by
  intro E₀ F₀ G N L ΔT₀ ΔT₁ T C₁ C₂ C₃ c p_c p₀ k u₀
  have hE_all : ∀ j offset (x : ℝ) n, exactMultilevelRollout E₀ N j offset x n = x := by
    intro j offset x n
    rw [exactMultilevelRollout_eq_seqTraj]
    induction (n * N ^ j) with
    | zero => rfl
    | succ m ih => simp [seqTraj_succ, E₀, ih]
  have hP_top : multilevelParareal G F₀ N (fun _ ↦ 1) 2 0 0 2 = 2 := by
    rw [multilevelParareal_succ, pararealIter_succ, pararealIter_zero,
      pararealStep_succ, pararealStep_succ, pararealStep_zero]
    have h01 : seqTraj (fun m ↦ G 2 (0 + m)) (0 : ℝ) 1 = 1 := by
      simp only [seqTraj_succ, seqTraj_zero, G, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      norm_num
    rw [h01]
    simp only [G, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    norm_num
  have hstep1 : levelStep ΔT₀ N 1 = 2 := by
    rw [levelStep_succ, levelStep_zero]; norm_num [ΔT₀, N]
  have hstep2 : levelStep ΔT₀ N 2 = 4 := by
    rw [levelStep_succ, hstep1]; norm_num [N]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj m x y
    have hj_cases : j = 1 ∨ j = 2 := by
      have := Finset.mem_Icc.mp hj; omega
    rcases hj_cases with rfl | rfl
    · rw [hstep1]; dsimp only [G, C₂]; simp
    · rw [hstep2]
      simp only [G, C₂, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_mul, add_zero, one_mul]
      have hsub : (-x + 1) - (-y + 1) = -(x - y) := by ring
      rw [hsub, norm_neg]
  · intro j hj m x y
    have hj_cases : j = 1 ∨ j = 2 := by
      have := Finset.mem_Icc.mp hj; omega
    rcases hj_cases with rfl | rfl
    · rw [hstep1, Nat.sub_self, hE_all, hE_all]
      dsimp only [G, C₁]; simp only [↓reduceIte, sub_self, norm_zero]; positivity
    · rw [show 2 - 1 = 1 by rfl, hstep2, hE_all, hE_all]
      simp only [G, C₁, p_c, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      have hsub : (x - (-x + 1)) - (y - (-y + 1)) = 2 * (x - y) := by ring
      rw [hsub, norm_mul, Real.norm_of_nonneg (by norm_num)]
      norm_num
  · intro j hj m
    have hj_cases : j = 1 ∨ j = 2 := by
      have := Finset.mem_Icc.mp hj; omega
    rcases hj_cases with rfl | rfl
    · rw [hstep1, Nat.sub_self, hE_all]
      dsimp only [G, u₀]; simp only [↓reduceIte, sub_self, norm_zero]; positivity
    · rw [show 2 - 1 = 1 by rfl, hstep2, hE_all]
      simp only [G, C₃, p_c, u₀, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      norm_num
  · intro _ _
    simp [F₀, c]
  · rw [show L - 1 = 2 by rfl, hE_all, hP_top]
    have hnorm : ‖(0 : ℝ) - 2‖ = 2 := by norm_num
    rw [hnorm]
    have hleft : c * T * ΔT₀ ^ p₀ * Real.exp (C₂ * T * (1 - 1 / (N : ℝ) ^ L) /
          (1 - 1 / (N : ℝ)) + C₁ * T * ΔT₁ ^ p_c * (1 - 1 / (N : ℝ) ^ (L * (p_c + 1))) /
          (1 - 1 / (N : ℝ) ^ (p_c + 1))) = 0 := by
      simp [c]
    rw [hleft, zero_add]
    have hexp_eq : C₂ * T / (1 - 1 / (N : ℝ)) + C₁ * T * ΔT₁ /
        (1 - 1 / (N : ℝ) ^ (p_c + 1)) = 4 / 7 := by
      norm_num [C₁, C₂, T, ΔT₁, N, p_c]
    have hcoeff_eq : C₃ * C₁ ^ k * (N.choose (k + 1) : ℝ) /
        (1 - 1 / (N : ℝ) ^ (k * p_c + k + p_c)) * ΔT₁ ^ (k * p_c + k + p_c + 1) = 1 / 3 := by
      norm_num [C₃, C₁, k, N, p_c, ΔT₁]
    have hexp_bound : Real.exp (4 / 7 : ℝ) < 3 :=
      (Real.exp_lt_exp.mpr (by norm_num)).trans (Real.exp_one_lt_d9.trans (by norm_num))
    calc Real.exp (C₂ * T / (1 - 1 / (N : ℝ)) + C₁ * T * ΔT₁ / (1 - 1 / (N : ℝ) ^ (p_c + 1))) *
          C₃ * C₁ ^ k * (N.choose (k + 1) : ℝ) / (1 - 1 / (N : ℝ) ^ (k * p_c + k + p_c)) *
          ΔT₁ ^ (k * p_c + k + p_c + 1)
        = Real.exp (C₂ * T / (1 - 1 / (N : ℝ)) + C₁ * T * ΔT₁ / (1 - 1 / (N : ℝ) ^ (p_c + 1))) *
            (C₃ * C₁ ^ k * (N.choose (k + 1) : ℝ) /
              (1 - 1 / (N : ℝ) ^ (k * p_c + k + p_c)) *
              ΔT₁ ^ (k * p_c + k + p_c + 1)) := by ring
      _ = Real.exp (4 / 7 : ℝ) * (1 / 3) := by rw [hexp_eq, hcoeff_eq]
      _ < 3 * (1 / 3) := by gcongr
      _ = 1 := by norm_num
      _ < 2 := by norm_num

/-- Counterexample isolating the `ΔT₁` vs `ΔT_{L-1}` step-size subscript error in the
uniform-coarsening error bound even when the left-hand side uses `U_n^k`: on a 3-level hierarchy
(`L = 3, N = 2, ΔT₀ = 1 / 8, ΔT₁ = 1 / 4, ΔT₂ = 1 / 2, T = 1`, `C₁ = C₂ = 0`, `C₃ = 1`, `c = 0`,
`p_c = 1`, `k = 0`), the actual error is `1 / 2` while the `ΔT₁` formula yields `1 / 4`. -/
theorem erratum_cor_3_5_step_subscript_counterexample :
    let E₀ : ℕ → ℝ → ℝ := fun _ x ↦ x
    let F₀ : ℕ → ℝ → ℝ := E₀
    let G : ℕ → ℕ → ℝ → ℝ := fun j _ x ↦ if j = 1 then x else x + 1 / 4
    let N : ℕ := 2
    let L : ℕ := 3
    let ΔT₀ : ℝ := 1 / 8
    let ΔT₁ : ℝ := 1 / 4
    let T : ℝ := 1
    let C₁ : ℝ := 0
    let C₂ : ℝ := 0
    let C₃ : ℝ := 1
    let c : ℝ := 0
    let p_c : ℕ := 1
    let p₀ : ℕ := 1
    let k : ℕ := 0
    let u₀ : ℝ := 0
    (∀ j ∈ Finset.Icc 1 (L - 1), ∀ (m : ℕ) (x y : ℝ),
      ‖G j m x - G j m y‖ ≤ (1 + C₂ * levelStep ΔT₀ N j) * ‖x - y‖) ∧
    (∀ j ∈ Finset.Icc 1 (L - 1), ∀ (m : ℕ) (x y : ℝ),
      ‖(exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x) -
          (exactMultilevelRollout E₀ N (j - 1) (m * N) y N - G j m y)‖ ≤
        C₁ * levelStep ΔT₀ N j ^ (p_c + 1) * ‖x - y‖) ∧
    (∀ j ∈ Finset.Icc 1 (L - 1), ∀ (m : ℕ),
      ‖exactMultilevelRollout E₀ N (j - 1) (m * N) u₀ N - G j m u₀‖ ≤
        C₃ * levelStep ΔT₀ N j ^ (p_c + 1)) ∧
    (∀ (offset : ℕ) (x : ℝ),
      ‖seqTraj (fun m ↦ F₀ (offset + m)) x N - seqTraj (fun m ↦ E₀ (offset + m)) x N‖ ≤
        c * ΔT₁ * ΔT₀ ^ p₀) ∧
    (c * T * ΔT₀ ^ p₀ * Real.exp (C₂ * T * (1 - 1 / (N : ℝ) ^ L) / (1 - 1 / (N : ℝ)) +
          C₁ * T * ΔT₁ ^ p_c * (1 - 1 / (N : ℝ) ^ (L * (p_c + 1))) /
            (1 - 1 / (N : ℝ) ^ (p_c + 1))) +
        Real.exp (C₂ * T / (1 - 1 / (N : ℝ)) +
            C₁ * T * ΔT₁ / (1 - 1 / (N : ℝ) ^ (p_c + 1))) *
          C₃ * C₁ ^ k * (N.choose (k + 1) : ℝ) /
            (1 - 1 / (N : ℝ) ^ (k * p_c + k + p_c)) *
            ΔT₁ ^ (k * p_c + k + p_c + 1) <
      ‖exactMultilevelRollout E₀ N (L - 1) 0 u₀ N -
        multilevelParareal G F₀ N (fun _ ↦ k) (L - 1) 0 u₀ N‖) := by
  intro E₀ F₀ G N L ΔT₀ ΔT₁ T C₁ C₂ C₃ c p_c p₀ k u₀
  have hE_all : ∀ j offset (x : ℝ) n, exactMultilevelRollout E₀ N j offset x n = x := by
    intro j offset x n
    rw [exactMultilevelRollout_eq_seqTraj]
    induction (n * N ^ j) with
    | zero => rfl
    | succ m ih => simp [seqTraj_succ, E₀, ih]
  have hP_0 : multilevelParareal G F₀ N (fun _ ↦ 0) 2 0 0 2 = 1 / 2 := by
    rw [multilevelParareal_succ, pararealIter_zero]
    simp only [seqTraj_succ, seqTraj_zero, G]
    norm_num
  have hstep1 : levelStep ΔT₀ N 1 = 1 / 4 := by
    rw [levelStep_succ, levelStep_zero]; norm_num [ΔT₀, N]
  have hstep2 : levelStep ΔT₀ N 2 = 1 / 2 := by
    rw [levelStep_succ, hstep1]; norm_num [N]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj m x y
    have hj_cases : j = 1 ∨ j = 2 := by
      have := Finset.mem_Icc.mp hj; omega
    rcases hj_cases with rfl | rfl <;> simp [G, C₂]
  · intro j hj m x y
    have hj_cases : j = 1 ∨ j = 2 := by
      have := Finset.mem_Icc.mp hj; omega
    rcases hj_cases with rfl | rfl
    · rw [Nat.sub_self, hE_all, hE_all]; simp [G, C₁]
    · rw [show 2 - 1 = 1 by rfl, hE_all, hE_all]
      dsimp only [G, C₁]; simp
  · intro j hj m
    have hj_cases : j = 1 ∨ j = 2 := by
      have := Finset.mem_Icc.mp hj; omega
    rcases hj_cases with rfl | rfl
    · rw [Nat.sub_self, hE_all]
      dsimp only [G, u₀]; simp only [↓reduceIte, sub_self, norm_zero]; positivity
    · rw [show 2 - 1 = 1 by rfl, hE_all, hstep2]
      dsimp only [G, C₃, p_c, u₀]; norm_num
  · intro _ _; simp [F₀, c]
  · rw [show L - 1 = 2 by rfl, hE_all, hP_0]
    norm_num [C₁, C₂, C₃, c, T, ΔT₁, ΔT₀, N, p_c, p₀, k, u₀]

/-! ### 3. Level-Zero Defect Exponent (`p_c` vs `p₀` in `δ₀`) -/

/-- Counterexample showing that the level-zero amplification bound fails when the exponent `p₀` in
`δ₀ = c * ΔT_{L-1}^{p₀+1} / N^((L-1)(p₀+1)-1)` is replaced by `p_c` (`L = 2, N = 2, p_c = 1`,
`p₀ = 2, ΔT₁ = 1/2, T = 1, c = 1, C₁ = C₂ = 0`, giving `1 / 16 < 1 / 4`). -/
theorem erratum_lemma_A5_counterexample :
    let L : ℕ := 2
    let N : ℕ := 2
    let p_c : ℕ := 1
    let p₀ : ℕ := 2
    let ΔT_coarsest : ℝ := 1 / 2
    let ΔT₀ : ℝ := ΔT_coarsest / (N : ℝ) ^ (L - 1)
    let T : ℝ := (N : ℝ) * ΔT_coarsest
    let c : ℝ := 1
    let C₁ : ℝ := 0
    let C₂ : ℝ := 0
    let δ₀ : ℝ := c * ΔT_coarsest ^ (p_c + 1) / (N : ℝ) ^ ((L - 1) * (p_c + 1) - 1)
    let A : ℕ → ℝ := fun l ↦
      (N : ℝ) * Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - l) +
        C₁ * T * ΔT_coarsest ^ p_c / (N : ℝ) ^ ((L - 1 - l) * (p_c + 1)))
    c * T * ΔT₀ ^ p₀ * Real.exp (C₂ * T * (1 - 1 / (N : ℝ) ^ L) / (1 - 1 / (N : ℝ)) +
        C₁ * T * ΔT_coarsest ^ p_c * (1 - 1 / (N : ℝ) ^ (L * (p_c + 1))) /
          (1 - 1 / (N : ℝ) ^ (p_c + 1))) <
      δ₀ * ∏ l ∈ Finset.Icc 1 (L - 1), A l := by
  norm_num

/-! ### 4. Summed Multilevel Bound (Missing `ΔT_{L-1}` Factor and `^{p_c}`) -/

/-- Counterexample showing that the summed multilevel bound fails when
`ΔT_{L-1} ^ (k p_c + k + p_c)` replaces `ΔT_{L-1} ^ (k p_c + k + p_c + 1)` (`L = 2, N = 3`,
`ΔT₁ = 2, T = 6, p_c = 1, k = 0, C₁ = C₂ = 0, C₃ = 1`: exact sum `E₁ = 12`, claimed bound `9`).
-/
theorem erratum_lemma_A6_counterexample :
    let L : ℕ := 2
    let N : ℕ := 3
    let p_c : ℕ := 1
    let k : ℕ := 0
    let k_l : ℕ → ℕ := fun _ ↦ 0
    let ΔT₁ : ℝ := 2
    let ΔT : ℕ → ℝ := fun _ ↦ ΔT₁
    let T : ℝ := (N : ℝ) * ΔT₁
    let C₁ : ℝ := 0
    let C₂ : ℝ := 0
    let C₃ : ℝ := 1
    let E : ℕ → ℝ := fun l ↦
      (N.choose (k_l l + 1) : ℝ) * C₁ ^ (k_l l) * C₃ * ΔT l ^ ((k_l l + 1) * (p_c + 1)) *
        Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - l))
    let A : ℕ → ℝ := fun l ↦
      (N : ℝ) * Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - l) +
        C₁ * T * ΔT₁ ^ p_c / (N : ℝ) ^ ((L - 1 - l) * (p_c + 1)))
    Real.exp (C₂ * T / (1 - 1 / (N : ℝ)) + C₁ * T * ΔT₁ / (1 - 1 / (N : ℝ) ^ (p_c + 1))) *
        ((N.choose (k_l 1 + 1) : ℝ) * C₃ * C₁ ^ (k_l 1)) *
        (ΔT₁ ^ (k * p_c + k + p_c) / (1 - (1 / (N : ℝ)) ^ (k * p_c + k + p_c))) <
      ∑ l ∈ Finset.Icc 1 (L - 1), E l * ∏ j ∈ Finset.Icc (l + 1) (L - 1), A j := by
  norm_num

/-! ### 5. Single-Level Product Bound (`1 - 1 / N^(L - 1 - l)` vs `1 - 1 / N^(L - l)`) -/

/-- Counterexample showing that the single-level product bound fails when the `C₂ * T` geometric sum
factor uses `1 - 1 / N ^ (L - 1 - l)` instead of `1 - 1 / N ^ (L - l)` (`L = 2, l = 1, N = 2`,
`k₁ = 0, p_c = 1, C₁ = 0, C₂ = 1, C₃ = 1, ΔT₁ = 1, T = 2`: exact `E₁ = 2 * exp 2`, whereas
`1 - 1 / N ^ 0 = 0` yields RHS `2`). -/
theorem erratum_lemma_A7_counterexample :
    let L : ℕ := 2
    let l : ℕ := 1
    let N : ℕ := 2
    let k₁ : ℕ := 0
    let p_c : ℕ := 1
    let C₁ : ℝ := 0
    let C₂ : ℝ := 1
    let C₃ : ℝ := 1
    let ΔT₁ : ℝ := 1
    let T : ℝ := (N : ℝ) * ΔT₁
    let E₁ : ℝ := (N.choose (k₁ + 1) : ℝ) * C₁ ^ k₁ * C₃ * ΔT₁ ^ ((k₁ + 1) * (p_c + 1)) *
      Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - l))
    let A : ℕ → ℝ := fun j ↦
      (N : ℝ) * Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - j) +
        C₁ * T * ΔT₁ ^ p_c / (N : ℝ) ^ ((L - 1 - j) * (p_c + 1)))
    (N.choose (k₁ + 1) : ℝ) * C₁ ^ k₁ * C₃ * ΔT₁ ^ (k₁ * p_c + k₁ + p_c) * ΔT₁ *
        Real.exp (C₂ * T * (1 - 1 / (N : ℝ) ^ (L - 1 - l)) / (1 - 1 / (N : ℝ)) +
          C₁ * T * ΔT₁ ^ p_c * (1 - 1 / (N : ℝ) ^ ((p_c + 1) * (L - 1 - l))) /
            (1 - 1 / (N : ℝ) ^ (p_c + 1))) <
      E₁ * ∏ j ∈ Finset.Icc (l + 1) (L - 1), A j := by
  intro L l N k₁ p_c C₁ C₂ C₃ ΔT₁ T E₁ A
  have hprod : ∏ j ∈ Finset.Icc (l + 1) (L - 1), A j = 1 := by
    simp [l, L]
  have hrhs : E₁ * ∏ j ∈ Finset.Icc (l + 1) (L - 1), A j = 2 * Real.exp 2 := by
    rw [hprod, mul_one]; norm_num [E₁, N, k₁, C₁, C₃, ΔT₁, p_c, C₂, T, L, l]
  have hlhs : (N.choose (k₁ + 1) : ℝ) * C₁ ^ k₁ * C₃ * ΔT₁ ^ (k₁ * p_c + k₁ + p_c) * ΔT₁ *
      Real.exp (C₂ * T * (1 - 1 / (N : ℝ) ^ (L - 1 - l)) / (1 - 1 / (N : ℝ)) +
        C₁ * T * ΔT₁ ^ p_c * (1 - 1 / (N : ℝ) ^ ((p_c + 1) * (L - 1 - l))) /
          (1 - 1 / (N : ℝ) ^ (p_c + 1))) = 2 := by
    norm_num [N, k₁, C₁, C₃, ΔT₁, p_c, C₂, T, L, l]
  rw [hrhs, hlhs]
  linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)]

/-! ### 6. RSWE Complexity Comparisons (`k₂ < 28` and `4560`) -/

/-- Counterexample showing that for `F = 1` (`N₀ = N₁ = 20, N₂ = 240, k₁ = 3`), the three-level
step count `threeLevelComplexity 3 k₂ 20 20 240 = 380 * k₂ + 240` already exceeds the two-level
step count `7280` at `k₂ = 19 < 28` (`7460 > 7280`), and that for `F = 1 / 100`
(`N₀ = 60, N₁ = 1500, k₁ = 2`), `twoLevelComplexity 60 1500 2 = 4620` rather than `4560`. -/
theorem erratum_rswe_complexity_counterexample :
    19 < 28 ∧ twoLevelComplexity 40 2400 2 = 7280 ∧
      threeLevelComplexity 3 19 20 20 240 = 7460 ∧
      twoLevelComplexity 40 2400 2 < threeLevelComplexity 3 19 20 20 240 ∧
      twoLevelComplexity 60 1500 2 = 4620 ∧ (4560 : ℕ) < twoLevelComplexity 60 1500 2 := by
  norm_num [twoLevelComplexity_apply, threeLevelComplexity_apply]

/-! ### 7. Spatial `C^{1,1}` Necessity for `M₁` Lipschitzness (Theorem 3.2 / Lemma B.2) -/

private lemma abs_clamp_sub_le (x y : ℝ) :
    |min (max x 0) 1 - min (max y 0) 1| ≤ |x - y| := by
  have hmax : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]; constructor <;>
    · rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
        simp [ha, hb] <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hmin : ∀ a b : ℝ, |min a 1 - min b 1| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]; constructor <;>
    · rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
        simp [ha, hb] <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  exact (hmin _ _).trans (hmax x y)

private lemma integral_avgBump_sin_eq_zero (η : ℝ) :
    ∫ r in (-1 / 2 : ℝ)..(1 / 2), NumericalAnalysis.avgBump r * Real.sin (η * r) = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg
    (f := fun r : ℝ ↦ NumericalAnalysis.avgBump r * Real.sin (η * r))
    (a := (-1 / 2 : ℝ)) (b := (1 / 2))
  have hneg : (∫ r in (-1 / 2 : ℝ)..(1 / 2),
      NumericalAnalysis.avgBump (-r) * Real.sin (η * (-r))) =
      -(∫ r in (-1 / 2 : ℝ)..(1 / 2), NumericalAnalysis.avgBump r * Real.sin (η * r)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [NumericalAnalysis.avgBump_even, mul_neg, Real.sin_neg, mul_neg]
  norm_num at hcomp
  linarith

private lemma integral_avgBump_cos_eq_re_avgDamping {η : ℝ} (hη : 0 < η) :
    ∫ r in (-1 / 2 : ℝ)..(1 / 2), NumericalAnalysis.avgBump r * Real.cos (η * r) =
      (NumericalAnalysis.avgDamping 1 η).re := by
  rw [NumericalAnalysis.avgDamping_eq_normalized hη]
  have hint : IntervalIntegrable
      (fun r : ℝ ↦ (NumericalAnalysis.avgBump r : ℂ) *
        Complex.exp (Complex.I * ((1 * η * r : ℝ) : ℂ)))
      MeasureTheory.volume (-1 / 2 : ℝ) (1 / 2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hre : (∫ r in (-1 / 2 : ℝ)..(1 / 2),
      ((NumericalAnalysis.avgBump r : ℂ) *
        Complex.exp (Complex.I * ((1 * η * r : ℝ) : ℂ))).re) =
      (∫ r in (-1 / 2 : ℝ)..(1 / 2),
        (NumericalAnalysis.avgBump r : ℂ) *
          Complex.exp (Complex.I * ((1 * η * r : ℝ) : ℂ))).re := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.intervalIntegral_comp_comm hint
  rw [← hre]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [one_mul, mul_comm Complex.I, Complex.exp_mul_I, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]

private lemma averagedVecField_clampOsc {η : ℝ} (hη : 0 < η) (τ : ℝ) (p : ℝ × ℝ) :
    NumericalAnalysis.averagedVecField
        (fun s (q : ℝ × ℝ) ↦ (Real.cos s, Real.sin s * min (max q.1 0) 1)) η τ p =
      ((NumericalAnalysis.avgDamping 1 η).re * Real.cos τ,
        (NumericalAnalysis.avgDamping 1 η).re * Real.sin τ * min (max p.1 0) 1) := by
  rw [NumericalAnalysis.averagedVecField_eq_normalized _ hη]
  have hint : IntervalIntegrable
      (fun r : ℝ ↦ NumericalAnalysis.avgBump r •
        (Real.cos (τ + η * r), Real.sin (τ + η * r) * min (max p.1 0) 1))
      MeasureTheory.volume (-1 / 2 : ℝ) (1 / 2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hc : IntervalIntegrable (fun r : ℝ ↦ NumericalAnalysis.avgBump r * Real.cos (η * r))
      MeasureTheory.volume (-1 / 2 : ℝ) (1 / 2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hs : IntervalIntegrable (fun r : ℝ ↦ NumericalAnalysis.avgBump r * Real.sin (η * r))
      MeasureTheory.volume (-1 / 2 : ℝ) (1 / 2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  apply Prod.ext
  · have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hint
    simp only [ContinuousLinearMap.coe_fst'] at h1
    rw [← h1]
    have hcongr : ∀ r ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
        (NumericalAnalysis.avgBump r •
          (Real.cos (τ + η * r), Real.sin (τ + η * r) * min (max p.1 0) 1)).1 =
        Real.cos τ * (NumericalAnalysis.avgBump r * Real.cos (η * r)) -
          Real.sin τ * (NumericalAnalysis.avgBump r * Real.sin (η * r)) := fun r _ ↦ by
      simp only [Prod.smul_fst, smul_eq_mul, Real.cos_add]; ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub (hc.const_mul _) (hs.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_avgBump_cos_eq_re_avgDamping hη, integral_avgBump_sin_eq_zero η]
    ring
  · have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hint
    simp only [ContinuousLinearMap.coe_snd'] at h2
    rw [← h2]
    have hcongr : ∀ r ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
        (NumericalAnalysis.avgBump r •
          (Real.cos (τ + η * r), Real.sin (τ + η * r) * min (max p.1 0) 1)).2 =
        (Real.sin τ * min (max p.1 0) 1) * (NumericalAnalysis.avgBump r * Real.cos (η * r)) +
          (Real.cos τ * min (max p.1 0) 1) * (NumericalAnalysis.avgBump r * Real.sin (η * r)) :=
      fun r _ ↦ by
        simp only [Prod.smul_snd, smul_eq_mul, Real.sin_add]; ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add (hc.const_mul _) (hs.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_avgBump_cos_eq_re_avgDamping hη, integral_avgBump_sin_eq_zero η]
    ring

private lemma clampOsc_exact_flows {c ε : ℝ} {m : ℕ} {K : ℝ≥0}
    (hc : |c| ≤ 1) (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hε_eq : 1 / ε = 2 * Real.pi * (m : ℝ))
    {v : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hv_eq : ∀ t p, v t p = (c * Real.cos (t / ε), c * Real.sin (t / ε) * min (max p.1 0) 1))
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) :
    TauCeti.timeDependentFlow v hv 0 1 (-ε, 0) = (-ε, 0) ∧
    TauCeti.timeDependentFlow v hv 0 1 (ε, 0) = (ε, c ^ 2 * ε / 2) := by
  have h1eps : 1 / ε = ((2 * m : ℕ) : ℝ) * Real.pi := by
    rw [hε_eq]; push_cast; ring
  have hsin_end : Real.sin (1 / ε) = 0 := by
    rw [h1eps]; exact Real.sin_nat_mul_pi (2 * m)
  have hcos_end : Real.cos (1 / ε) = 1 := by
    rw [h1eps, Real.cos_nat_mul_pi, pow_mul]; norm_num
  have hsin2_end : Real.sin (2 * 1 / ε) = 0 := by
    rw [show 2 * 1 / ε = ((4 * m : ℕ) : ℝ) * Real.pi by
      rw [mul_one, div_eq_mul_inv, ← one_div, hε_eq]; push_cast; ring]
    exact Real.sin_nat_mul_pi (4 * m)
  have hdiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s / ε) (1 / ε) t := fun t ↦ by
    simpa only [one_div] using (hasDerivAt_id' t).div_const ε
  constructor
  · let φ : ℝ → ℝ × ℝ := fun t ↦ (-ε + c * ε * Real.sin (t / ε), 0)
    have hφ0 : φ 0 = (-ε, 0) := by simp [φ]
    have hφ1 : φ 1 = (-ε, 0) := by
      dsimp only [φ]; rw [hsin_end, mul_zero, add_zero]
    have hderiv : ∀ t : ℝ, HasDerivAt φ (v t (φ t)) t := fun t ↦ by
      have hx_le : (φ t).1 ≤ 0 := by
        dsimp only [φ]
        have h1 : c * ε * Real.sin (t / ε) ≤ ε := by
          have ha : |c * ε * Real.sin (t / ε)| ≤ ε := by
            rw [abs_mul, abs_mul, abs_of_pos hε0]
            calc |c| * ε * |Real.sin (t / ε)| ≤ 1 * ε * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hc hε0.le) (Real.abs_sin_le_one _)
                    (abs_nonneg _) (by positivity)
              _ = ε := by ring
          exact (le_abs_self _).trans ha
        linarith
      have hclamp0 : min (max (φ t).1 0) 1 = 0 := by
        rw [max_eq_right hx_le, min_eq_left zero_le_one]
      have hx : HasDerivAt (fun s : ℝ ↦ -ε + c * ε * Real.sin (s / ε))
          (c * Real.cos (t / ε)) t := by
        have h1 := ((Real.hasDerivAt_sin (t / ε)).comp t (hdiv t)).const_mul (c * ε)
        have h2 := h1.const_add (-ε)
        refine h2.congr_deriv ?_
        field_simp [hε0.ne']
      rw [hv_eq, hclamp0, mul_zero]
      exact hx.prodMk (hasDerivAt_const t (0 : ℝ))
    have heq := TauCeti.eq_timeDependentFlow v hv hderiv 0 1
    rw [hφ0, hφ1] at heq
    exact heq.symm
  · let φ : ℝ → ℝ × ℝ := fun t ↦
      (ε + c * ε * Real.sin (t / ε),
        c * ε ^ 2 * (1 - Real.cos (t / ε)) +
          c ^ 2 * ε / 2 * (t - ε / 2 * Real.sin (2 * t / ε)))
    have hφ0 : φ 0 = (ε, 0) := by simp [φ]
    have hφ1 : φ 1 = (ε, c ^ 2 * ε / 2) := by
      dsimp only [φ]
      rw [hsin_end, hcos_end, hsin2_end]
      apply Prod.ext <;> ring
    have hderiv : ∀ t : ℝ, HasDerivAt φ (v t (φ t)) t := fun t ↦ by
      have ha : |c * ε * Real.sin (t / ε)| ≤ ε := by
        rw [abs_mul, abs_mul, abs_of_pos hε0]
        calc |c| * ε * |Real.sin (t / ε)| ≤ 1 * ε * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hc hε0.le) (Real.abs_sin_le_one _)
                (abs_nonneg _) (by positivity)
          _ = ε := by ring
      have hx_ge : 0 ≤ (φ t).1 := by
        dsimp only [φ]; linarith [neg_le_abs (c * ε * Real.sin (t / ε))]
      have hx_le : (φ t).1 ≤ 1 := by
        dsimp only [φ]; linarith [le_abs_self (c * ε * Real.sin (t / ε))]
      have hclamp : min (max (φ t).1 0) 1 = (φ t).1 := by
        rw [max_eq_left hx_ge, min_eq_left hx_le]
      have hx : HasDerivAt (fun s : ℝ ↦ ε + c * ε * Real.sin (s / ε))
          (c * Real.cos (t / ε)) t := by
        have h1 := ((Real.hasDerivAt_sin (t / ε)).comp t (hdiv t)).const_mul (c * ε)
        have h2 := h1.const_add ε
        refine h2.congr_deriv ?_
        field_simp [hε0.ne']
      have hdiv2 : HasDerivAt (fun s : ℝ ↦ 2 * s / ε) (2 / ε) t := by
        have h := ((hasDerivAt_id' t).const_mul (2 : ℝ)).div_const ε
        simpa only [mul_one] using h
      have hy : HasDerivAt (fun s : ℝ ↦
            c * ε ^ 2 * (1 - Real.cos (s / ε)) +
              c ^ 2 * ε / 2 * (s - ε / 2 * Real.sin (2 * s / ε)))
          (c * Real.sin (t / ε) * (ε + c * ε * Real.sin (t / ε))) t := by
        have hy1 := ((hasDerivAt_const t (1 : ℝ)).sub
          ((Real.hasDerivAt_cos (t / ε)).comp t (hdiv t))).const_mul (c * ε ^ 2)
        have hy2 := ((hasDerivAt_id' t).sub
          (((Real.hasDerivAt_sin (2 * t / ε)).comp t hdiv2).const_mul (ε / 2))).const_mul
            (c ^ 2 * ε / 2)
        refine (hy1.add hy2).congr_deriv ?_
        have hcos2 : Real.cos (2 * t / ε) = 1 - 2 * Real.sin (t / ε) ^ 2 := by
          rw [show 2 * t / ε = 2 * (t / ε) by ring, Real.cos_two_mul']
          linarith [Real.sin_sq_add_cos_sq (t / ε)]
        rw [hcos2]
        field_simp [hε0.ne']
        ring
      rw [hv_eq, hclamp]
      exact hx.prodMk hy
    have heq := TauCeti.eq_timeDependentFlow v hv hderiv 0 1
    rw [hφ0, hφ1] at heq
    exact heq.symm

/-- Counterexample showing that global boundedness (`‖N τ p‖ ≤ 1`) and spatial `1`-Lipschitz
continuity (`‖N τ p - N τ q‖ ≤ ‖p - q‖`) alone do not yield an `O(ε * η)` Lipschitz bound on the
modulation operator `M₁ = E - Ē` over `[0, 1]` (Theorem 3.2 / Lemma B.2): for
`N τ (x, y) = (cos τ, sin τ * min (max x 0) 1)` on `ℝ × ℝ`, there is a fixed window `η ≥ 1` such
that for every candidate constant `C ≥ 0`, some `ε > 0` and distinct initial states `v₀, w₀`
satisfy `‖M₁(w₀) - M₁(v₀)‖ > C * ε * η * ‖w₀ - v₀‖` (in fact `‖M₁(w₀) - M₁(v₀)‖ ≥ (3 / 16) *
‖w₀ - v₀‖`). Hence additional spatial regularity such as `C^{1,1}` (`K₂`, as used in Appendix B) is
mathematically necessary. -/
theorem erratum_thm_3_2_lipschitz_only_M1_counterexample :
    let N : ℝ → ℝ × ℝ → ℝ × ℝ := fun τ p ↦ (Real.cos τ, Real.sin τ * min (max p.1 0) 1)
    (∀ τ p, ‖N τ p‖ ≤ 1) ∧
    (∀ τ p q, ‖N τ p - N τ q‖ ≤ ‖p - q‖) ∧
    ∃ η : ℝ, 1 ≤ η ∧ ∀ C : ℝ, 0 ≤ C →
      ∃ (ε : ℝ) (hε : 0 < ε) (K_phys : ℝ≥0)
        (hphys : LipschitzWith K_phys (TauCeti.timeDependentSuspension fun t p ↦ N (t / ε) p))
        (v₀ w₀ : ℝ × ℝ),
        v₀ ≠ w₀ ∧
          let E_step : ℝ × ℝ → ℝ × ℝ :=
            TauCeti.timeDependentFlow (fun t p ↦ N (t / ε) p) hphys 0 1
          let Ebar_step : ℝ × ℝ → ℝ × ℝ :=
            TauCeti.timeDependentFlow
              (fun t p ↦ NumericalAnalysis.averagedVecField N η (t / ε) p)
              (lipschitzWith_timeDependentSuspension_averaged_div N hε η hphys)
              0 1
          C * ε * η * ‖w₀ - v₀‖ <
            ‖modErrorM1 E_step Ebar_step w₀ - modErrorM1 E_step Ebar_step v₀‖ := by
  intro N
  have hclamp_bnd : ∀ x : ℝ, |min (max x 0) 1| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (le_min (le_max_right x 0) zero_le_one)]; exact min_le_right _ _
  refine ⟨fun τ p ↦ ?_, fun τ p q ↦ ?_, ?_⟩
  · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le (Real.abs_cos_le_one τ) ?_
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one τ) (hclamp_bnd p.1) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  · rw [Prod.norm_def, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, N, sub_self, abs_zero]
    refine max_le (le_trans (abs_nonneg _) (le_max_left _ _)) ?_
    rw [← mul_sub, abs_mul]
    exact ((mul_le_mul (Real.abs_sin_le_one τ) (abs_clamp_sub_le p.1 q.1) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)).trans (le_max_left _ _)
  · let η : ℝ := max 1 (2 * NumericalAnalysis.avgDampingConst 1)
    have hη1 : 1 ≤ η := le_max_left _ _
    have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one hη1
    let d : ℝ := (NumericalAnalysis.avgDamping 1 η).re
    have hd_abs : |d| ≤ 1 / 2 := by
      have h1 : |d| ≤ ‖NumericalAnalysis.avgDamping 1 η‖ := Complex.abs_re_le_norm _
      have h2 := NumericalAnalysis.norm_avgDamping_le_pow (ω := 1) one_ne_zero hη_pos 1
      rw [abs_one, one_mul, pow_one] at h2
      have h3 : NumericalAnalysis.avgDampingConst 1 / η ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hη_pos (by norm_num : (0 : ℝ) < 2)]
        have hη_ge : 2 * NumericalAnalysis.avgDampingConst 1 ≤ η := le_max_right _ _
        linarith
      exact h1.trans (h2.trans h3)
    refine ⟨η, hη1, fun C hC ↦ ?_⟩
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (16 * C * η / (6 * Real.pi))
    let m : ℕ := max m₀ 1
    have hm1 : 1 ≤ m := le_max_right _ _
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_gt : 16 * C * η / (6 * Real.pi) < (m : ℝ) :=
      hm₀.trans_le (by exact_mod_cast le_max_left m₀ 1)
    let ε : ℝ := 1 / (2 * Real.pi * (m : ℝ))
    have hε : 0 < ε := by positivity
    have hε_inv : 1 / ε = 2 * Real.pi * (m : ℝ) := by
      dsimp only [ε]; rw [one_div_one_div]
    have hε_half : ε ≤ 1 / 2 := by
      dsimp only [ε]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith [Real.two_le_pi]
    have hphys : LipschitzWith (Real.toNNReal (1 / ε + 1))
        (TauCeti.timeDependentSuspension fun t p ↦ N (t / ε) p) := by
      rw [lipschitzWith_iff_dist_le_mul]
      rintro ⟨t₁, p₁⟩ ⟨t₂, p₂⟩
      rw [TauCeti.timeDependentSuspension_apply, TauCeti.timeDependentSuspension_apply,
        Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Prod.dist_eq, Real.dist_eq,
        Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      have ht_le : |t₁ - t₂| ≤ dist (t₁, p₁) (t₂, p₂) := by
        rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
      have hp_le : |p₁.1 - p₂.1| ≤ dist (t₁, p₁) (t₂, p₂) := by
        have h1 : |p₁.1 - p₂.1| ≤ dist p₁ p₂ := by
          rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
        exact h1.trans (by rw [Prod.dist_eq]; exact le_max_right _ _)
      have hdiv_dist : |t₁ / ε - t₂ / ε| ≤ (1 / ε) * dist (t₁, p₁) (t₂, p₂) := by
        rw [← sub_div, abs_div, abs_of_pos hε, div_eq_mul_inv, mul_comm, ← one_div]
        exact mul_le_mul_of_nonneg_left ht_le (by positivity)
      refine max_le ?_ ?_
      · have h1 := (Real.abs_cos_sub_cos_le (t₁ / ε) (t₂ / ε)).trans hdiv_dist
        have hnn : 0 ≤ dist (t₁, p₁) (t₂, p₂) := dist_nonneg
        nlinarith
      · dsimp only [N]
        rw [show Real.sin (t₁ / ε) * min (max p₁.1 0) 1 -
            Real.sin (t₂ / ε) * min (max p₂.1 0) 1 =
            (Real.sin (t₁ / ε) - Real.sin (t₂ / ε)) * min (max p₁.1 0) 1 +
              Real.sin (t₂ / ε) * (min (max p₁.1 0) 1 - min (max p₂.1 0) 1) by ring]
        have ha : |(Real.sin (t₁ / ε) - Real.sin (t₂ / ε)) * min (max p₁.1 0) 1| ≤
            (1 / ε) * dist (t₁, p₁) (t₂, p₂) := by
          rw [abs_mul]
          exact ((mul_le_mul ((Real.abs_sin_sub_sin_le _ _).trans hdiv_dist) (hclamp_bnd p₁.1)
            (abs_nonneg _) (by positivity)).trans_eq (mul_one _))
        have hb : |Real.sin (t₂ / ε) * (min (max p₁.1 0) 1 - min (max p₂.1 0) 1)| ≤
            dist (t₁, p₁) (t₂, p₂) := by
          rw [abs_mul]
          exact ((mul_le_mul (Real.abs_sin_le_one _) (abs_clamp_sub_le p₁.1 p₂.1)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)).trans hp_le
        exact ((abs_add_le _ _).trans (add_le_add ha hb)).trans_eq (by ring)
    refine ⟨ε, hε, _, hphys, (-ε, 0), (ε, 0), ?_, ?_⟩
    · intro h
      have h1 : -ε = ε := congrArg Prod.fst h
      linarith
    · intro E_step Ebar_step
      have hE := clampOsc_exact_flows (c := 1) (by norm_num) hε hε_half hε_inv
        (fun t p ↦ by simp [N]) hphys
      have hEbar := clampOsc_exact_flows (c := d) (by linarith [hd_abs]) hε hε_half hε_inv
        (fun t p ↦ averagedVecField_clampOsc hη_pos (t / ε) p)
        (lipschitzWith_timeDependentSuspension_averaged_div N hε η hphys)
      have hM1_v : modErrorM1 E_step Ebar_step (-ε, 0) = (0, 0) := by
        rw [modErrorM1_apply]; dsimp only [E_step, Ebar_step]
        rw [hE.1, hEbar.1, sub_self]; rfl
      have hM1_w : modErrorM1 E_step Ebar_step (ε, 0) = (0, (1 - d ^ 2) * ε / 2) := by
        rw [modErrorM1_apply]; dsimp only [E_step, Ebar_step]
        rw [hE.2, hEbar.2]
        apply Prod.ext <;> simp; ring
      have hnorm_vw : ‖((ε, 0) : ℝ × ℝ) - (-ε, 0)‖ = 2 * ε := by
        rw [Prod.norm_def]; simp only [Prod.fst_sub, Prod.snd_sub, sub_neg_eq_add, sub_self,
          Real.norm_eq_abs, abs_zero]
        rw [max_eq_left (abs_nonneg _), abs_of_pos (by linarith)]; ring
      have hd2 : 3 / 4 ≤ 1 - d ^ 2 := by
        have hsq : d ^ 2 ≤ (1 / 2) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd_abs 2
        linarith
      have hnorm_M1 : ‖modErrorM1 E_step Ebar_step (ε, 0) -
          modErrorM1 E_step Ebar_step (-ε, 0)‖ = (1 - d ^ 2) * ε / 2 := by
        rw [hM1_w, hM1_v, Prod.norm_def]
        simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, Real.norm_eq_abs, abs_zero]
        rw [max_eq_right (abs_nonneg _), abs_of_nonneg (by positivity)]
      rw [hnorm_vw, hnorm_M1]
      have hC_lt : C * ε * η < 3 / 16 := by
        have hpi : 0 < 6 * Real.pi := by positivity
        rw [div_lt_iff₀ hpi] at hm_gt
        have hprod : 16 * (C * ε * η) < 3 := by
          dsimp only [ε]
          rw [show 16 * (C * (1 / (2 * Real.pi * (m : ℝ))) * η) =
              16 * C * η / (2 * Real.pi * (m : ℝ)) by ring,
            div_lt_iff₀ (by positivity)]
          linarith
        linarith
      have hmul_lt : C * ε * η * (2 * ε) < 3 / 16 * (2 * ε) :=
        mul_lt_mul_of_pos_right hC_lt (by linarith)
      nlinarith

end Papers.arxiv_2211_17239
