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
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2211_17239.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counterexamples for Discrepancies in `arXiv:2211.17239v2`

Formal counterexamples on genuine Parareal and multilevel recurrence instances verifying the six
discrepancies documented in `README.md#formalization-notes` for `version2.tex`:

1. **Theorem 3.3 (`eq:non-exact_fine_propagator`, lines 348, 350)**: states the error bound for
   `U_n^{k+1}` rather than `U_n^k`; disproved at `n = 2, k = 0` on the affine ODE flow
   `u'(t) = (Real.log 3) * (u(t) - 1)` (`exactStep _ x = 3 * x - 2`, `G _ _ = 0`, `F = exactStep`,
   `u₀ = 1`).
2. **Corollary 3.5 (lines 489–498)**: states `U_n^{k+1}` rather than `U_n^k` and uses `ΔT₁`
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
-/

@[expose] public section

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

end Papers.arxiv_2211_17239
