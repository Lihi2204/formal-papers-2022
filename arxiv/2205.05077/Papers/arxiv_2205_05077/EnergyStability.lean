module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Ngondiep, "Unconditional Stability Of
   A Two-Step Fourth-Order Modified Explicit Euler/Crank-Nicolson Approach For Solving
   Time-Variable Fractional Mobile-Immobile Advection-Dispersion Equation", arXiv:2205.05077v1,
   https://arxiv.org/abs/2205.05077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2205_05077.StepwiseEnergy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Stability and Optimal `O(k + h^4)` Convergence Estimates (Theorem 3.1)

Formalizes repaired Theorem 3.1 (`\label{50}` and `\label{51}`) for the two-step
fourth-order modified explicit Euler/Crank–Nicolson scheme with arbitrary time-variable
fractional order `0 < βt(t) ≤ βbar < 2 / 3` from Section 3 of Eric Ngondiep
(`arXiv:2205.05077v1`), under standard Lean axioms, together with the half-step vs.
integer-step max-norm discrepancy witness (`lines 1301–1309`).

## Main declarations

- **Stability constants & discrete norms**: `stabilityConst`, `stabilityConst_pos`,
  `stabilityIntConst`, `stabilityIntConst_pos`, `gridIntMaxNorm`, `gridOddHalfMaxNorm`.
- **Main theorems (`Theorem 3.1`)**: `theorem31_error_estimate`,
  `theorem31_unconditional_stability`.
- **Half-step vs. integer-step max-norm discrepancy witness**:
  `not_theorem31_halfStep_maxNorm_integer_only`.

## Source correspondence

- `A_two_step_explicit_Euler_Crank_Nicolson_mobile_immobile_model.tex`:
  - Section 3 (`\label{52}`–`\label{79}`, Theorem `\ref{t}`, `\label{50}`–`\label{51}`):
    `theorem31_error_estimate`, `theorem31_unconditional_stability`, and
    `not_theorem31_halfStep_maxNorm_integer_only`.

## Formalization notes

1. Theorem `\ref{t}` requires `α ∈ [1/5, 1/2)` (from Lemma `\ref{l2}` and small-`α`
   blowup), smallness `k ≤ stabilityK0 βbar` (uniform in `h` and `M`, used in `(59)`–`(60)`
   and `(71)`–`(72)`), `IsBoundedContDiff63On L₀ L T_ext u B` with `T + α * k < T_ext`, and
   `HasExactTwoLayerBC L₀ L T M N u U` (from Lemma `\ref{l6}`).
2. Estimates `(60a)`–`(61)` and `(73)`–`(74)` drop `O(k ‖δ_x e‖_2^2)` terms by sending
   `α → 1/2` and `α → 1/4` simultaneously for a fixed scheme parameter `α`; the proof here
   absorbs the mixed `L_h` terms uniformly on `α ∈ [1/5, 1/2)` using `stepEnergy`.
3. The telescoping step `(53)`–`(54)` / `(60)` requires spatially independent `β = βt(t)`;
   when `β` varies in space, the pointwise weighted sum can strictly exceed
   `max_{m ≤ 2} ‖e^m‖_2^2` (`not_spatial_var_beta_weighted_sum_le_maxStepEnergy`).
4. Lines `1301–1309` bound `max_{n < N} ‖U^{n+1/2}‖_2` using integer-only
   `|||u|||_{∞, 2} = max_{n ≤ N} ‖u^n‖_2` as if `‖u^{n+1/2}‖_2 ≤ |||u|||_{∞, 2}`
   (`not_theorem31_halfStep_maxNorm_integer_only`); `theorem31_unconditional_stability`
   establishes both the half-step-inclusive `gridMaxNorm h (2 * N)` estimate with `Ĉ` and
   the integer-only `gridIntMaxNorm h N` estimate with `stabilityIntConst`.
-/

public section

namespace Papers.arxiv_2205_05077

noncomputable section

open MeasureTheory NumericalAnalysis
open scoped ContDiff Topology

/-! ### 3. Theorem 3.1: Unconditional Stability and `O(k + h^4)` Convergence -/

section Theorem31

/-- Uniform stability constant `Ĉ` for Theorem 3.1 (`\label{50}`–`\label{51}`), independent of
`h`, `k`, `M`, `N`, `βt`, and `α ∈ [1/5, 1/2)`. -/
def stabilityConst (L₀ L T_ext T B : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (207 * T) * (5 + 488 * (L - L₀) ^ 2) * (L - L₀) *
    (errorResConst T_ext B ^ 2 + 1)

lemma stabilityConst_def (L₀ L T_ext T B : ℝ) :
    stabilityConst L₀ L T_ext T B =
      (1 / 2 : ℝ) * Real.exp (207 * T) * (5 + 488 * (L - L₀) ^ 2) * (L - L₀) *
        (errorResConst T_ext B ^ 2 + 1) := by rfl

lemma stabilityConst_pos {L₀ L : ℝ} (hL : L₀ < L) (T_ext T B : ℝ) :
    0 < stabilityConst L₀ L T_ext T B := by
  rw [stabilityConst_def]
  have hLL : 0 < L - L₀ := sub_pos.mpr hL
  positivity

/-- Adjusted stability constant for integer-level `|||u|||_{∞,2}` bounds on odd half-steps. -/
def stabilityIntConst (L₀ L T_ext T B : ℝ) : ℝ :=
  2 * stabilityConst L₀ L T_ext T B + (L - L₀) * B ^ 2 / (4 * T)

lemma stabilityIntConst_def (L₀ L T_ext T B : ℝ) :
    stabilityIntConst L₀ L T_ext T B =
      2 * stabilityConst L₀ L T_ext T B + (L - L₀) * B ^ 2 / (4 * T) := by rfl

lemma stabilityIntConst_pos {L₀ L T : ℝ} (hL : L₀ < L) (hT : 0 < T) (T_ext B : ℝ) :
    0 < stabilityIntConst L₀ L T_ext T B := by
  rw [stabilityIntConst_def]
  have hLL : 0 < L - L₀ := sub_pos.mpr hL
  have hc := stabilityConst_pos hL T_ext T B
  positivity

lemma stabilityConst_le_stabilityIntConst {L₀ L T : ℝ} (hL : L₀ < L) (hT : 0 < T)
    (T_ext B : ℝ) :
    stabilityConst L₀ L T_ext T B ≤ stabilityIntConst L₀ L T_ext T B := by
  rw [stabilityIntConst_def]
  have hLL : 0 < L - L₀ := sub_pos.mpr hL
  have hc := stabilityConst_pos hL T_ext T B
  have hrem : 0 ≤ (L - L₀) * B ^ 2 / (4 * T) := by positivity
  linarith

/-- Integer-step maximum discrete `L^2` norm `max_{0 ≤ n ≤ N} ‖U^n‖_2`. -/
def gridIntMaxNorm (h : ℝ) (N : ℕ) {M : ℕ} (U : ℕ → Fin (M + 1) → ℝ) : ℝ :=
  (Finset.Icc 0 N).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le N)⟩ fun n ↦ gridNorm h (U (2 * n))

lemma gridIntMaxNorm_def (h : ℝ) (N : ℕ) {M : ℕ} (U : ℕ → Fin (M + 1) → ℝ) :
    gridIntMaxNorm h N U =
      (Finset.Icc 0 N).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le N)⟩
        fun n ↦ gridNorm h (U (2 * n)) := by rfl

lemma gridIntMaxNorm_le_iff {h C : ℝ} {N M : ℕ} (U : ℕ → Fin (M + 1) → ℝ) :
    gridIntMaxNorm h N U ≤ C ↔ ∀ n ≤ N, gridNorm h (U (2 * n)) ≤ C := by
  rw [gridIntMaxNorm_def]
  exact ⟨fun hle n hn ↦ (Finset.le_sup' (fun r ↦ gridNorm h (U (2 * r)))
      (Finset.mem_Icc.mpr ⟨Nat.zero_le n, hn⟩)).trans hle,
    fun hle ↦ Finset.sup'_le _ _ fun n hn ↦ hle n (Finset.mem_Icc.mp hn).2⟩

lemma le_gridIntMaxNorm {h : ℝ} {N n M : ℕ} (U : ℕ → Fin (M + 1) → ℝ) (hn : n ≤ N) :
    gridNorm h (U (2 * n)) ≤ gridIntMaxNorm h N U :=
  (gridIntMaxNorm_le_iff U).mp le_rfl n hn

lemma gridIntMaxNorm_le_gridMaxNorm (h : ℝ) (N : ℕ) {M : ℕ} (U : ℕ → Fin (M + 1) → ℝ) :
    gridIntMaxNorm h N U ≤ gridMaxNorm h (2 * N) U :=
  (gridIntMaxNorm_le_iff U).mpr fun n hn ↦ le_gridMaxNorm U (by omega)

/-- Odd half-step maximum discrete `L^2` norm `max_{0 ≤ n ≤ N-1} ‖U^{n+1/2}‖_2` (totalized to `0`
at `N = 0`). -/
def gridOddHalfMaxNorm (h : ℝ) (N : ℕ) {M : ℕ} (U : ℕ → Fin (M + 1) → ℝ) : ℝ :=
  if hN : 0 < N then
    (Finset.range N).sup' ⟨0, Finset.mem_range.mpr hN⟩ fun n ↦ gridNorm h (U (2 * n + 1))
  else 0

lemma gridOddHalfMaxNorm_of_pos {h : ℝ} {N M : ℕ} (hN : 0 < N) (U : ℕ → Fin (M + 1) → ℝ) :
    gridOddHalfMaxNorm h N U =
      (Finset.range N).sup' ⟨0, Finset.mem_range.mpr hN⟩ fun n ↦ gridNorm h (U (2 * n + 1)) := by
  rw [gridOddHalfMaxNorm]; split_ifs; rfl

lemma gridOddHalfMaxNorm_le_iff {h C : ℝ} {N M : ℕ} (hN : 0 < N) (U : ℕ → Fin (M + 1) → ℝ) :
    gridOddHalfMaxNorm h N U ≤ C ↔ ∀ n < N, gridNorm h (U (2 * n + 1)) ≤ C := by
  rw [gridOddHalfMaxNorm_of_pos hN]
  exact ⟨fun hle n hn ↦ (Finset.le_sup' (fun r ↦ gridNorm h (U (2 * r + 1)))
      (Finset.mem_range.mpr hn)).trans hle,
    fun hle ↦ Finset.sup'_le _ _ fun n hn ↦ hle n (Finset.mem_range.mp hn)⟩

lemma le_gridOddHalfMaxNorm {h : ℝ} {N n M : ℕ} (hn : n < N) (U : ℕ → Fin (M + 1) → ℝ) :
    gridNorm h (U (2 * n + 1)) ≤ gridOddHalfMaxNorm h N U :=
  (gridOddHalfMaxNorm_le_iff (Nat.zero_lt_of_lt hn) U).mp le_rfl n hn

lemma gridOddHalfMaxNorm_le_gridMaxNorm (h : ℝ) {N M : ℕ} (hN : 0 < N)
    (U : ℕ → Fin (M + 1) → ℝ) :
    gridOddHalfMaxNorm h N U ≤ gridMaxNorm h (2 * N) U :=
  (gridOddHalfMaxNorm_le_iff hN U).mpr fun n hn ↦ le_gridMaxNorm U (by omega)

private lemma exactGrid_half_sub_even_norm_le {L₀ L T T_ext B : ℝ} {M N n : ℕ}
    {u : ℝ → ℝ → ℝ} (hL : L₀ < L) (hT : 0 < T) (hExt : T ≤ T_ext) (hM : 4 ≤ M) (hN : 0 < N)
    (hn : n < N) (hu : IsBoundedContDiff63On L₀ L T_ext u B) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    gridNorm h (exactGrid L₀ L T M N u (2 * n + 1) - exactGrid L₀ L T M N u (2 * n)) ≤
      Real.sqrt (L - L₀) * (B / 2) * k := by
  intro h k
  have hh : 0 ≤ h := gridStepX_nonneg hL.le
  have hk : 0 < k := gridStepT_pos hT hN
  have hB : 0 ≤ B := hu.nonneg
  set t₀ := gridNodeHalfT k (2 * n)
  set t₁ := gridNodeHalfT k (2 * n + 1)
  have ht₁_eq : t₁ = t₀ + k / 2 := gridNodeHalfT_succ k (2 * n)
  have ht₀_ge : 0 ≤ t₀ := (gridNodeHalfT_mem_Icc hT.le hN (by omega : 2 * n ≤ 2 * N)).1
  have ht₁_le : t₁ ≤ T_ext :=
    (gridNodeHalfT_mem_Icc hT.le hN (by omega : 2 * n + 1 ≤ 2 * N)).2.trans hExt
  have ht₀₁ : t₀ < t₁ := by linarith [half_pos hk]
  have hpt : ∀ j ∈ Finset.Icc 2 (M - 2),
      |valAt (exactGrid L₀ L T M N u (2 * n + 1) - exactGrid L₀ L T M N u (2 * n)) j| ≤
        (B / 2) * k := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have hjM : j ≤ M := by omega
    rw [valAt_sub, valAt_exactGrid u hjM, valAt_exactGrid u hjM]
    set x := gridNodeX L₀ h j
    have hx := gridNodeX_mem_Icc hL.le (by omega) hjM
    have hg := hu.temporal_contDiffOn hx
    have hsub : Set.Icc t₀ t₁ ⊆ Set.Icc 0 T_ext := Set.Icc_subset_Icc ht₀_ge ht₁_le
    have hdiff : DifferentiableOn ℝ (fun s ↦ u x s) (Set.Ioo t₀ t₁) :=
      ((hg.mono (Set.Ioo_subset_Icc_self.trans hsub)).of_le (by norm_num)).differentiableOn
        one_ne_zero
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ u x s)
      (deriv (fun s ↦ u x s)) ht₀₁ (hg.continuousOn.mono hsub)
      fun s hs ↦ (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
    have hdiff_eq : u x t₁ - u x t₀ = (k / 2) * deriv (fun s ↦ u x s) ξ := by
      have hne : t₁ - t₀ ≠ 0 := (sub_pos.mpr ht₀₁).ne'
      rw [eq_div_iff hne] at hslope
      have ht_sub : t₁ - t₀ = k / 2 := by linarith [ht₁_eq]
      rw [ht_sub] at hslope
      linarith [hslope]
    have hξ_mem : ξ ∈ Set.Icc 0 T_ext := hsub (Set.Ioo_subset_Icc_self hξ)
    have hd_bd : |deriv (fun s ↦ u x s) ξ| ≤ B := by
      rw [← iteratedDeriv_one]; exact hu.abs_temporal_le hx hξ_mem (s := 1) (by omega)
    rw [hdiff_eq, abs_mul, abs_of_pos (half_pos hk)]
    exact (mul_le_mul_of_nonneg_left hd_bd (half_pos hk).le).trans_eq (by ring)
  have hsum : gridNormSq h (exactGrid L₀ L T M N u (2 * n + 1) -
        exactGrid L₀ L T M N u (2 * n)) ≤ (L - L₀) * ((B / 2) * k) ^ 2 := by
    have hle : ∑ j ∈ Finset.Icc 2 (M - 2),
          valAt (exactGrid L₀ L T M N u (2 * n + 1) - exactGrid L₀ L T M N u (2 * n)) j ^ 2 ≤
        (M : ℝ) * ((B / 2) * k) ^ 2 := by
      refine (Finset.sum_le_sum (g := fun _ ↦ ((B / 2) * k) ^ 2) fun j hj ↦ ?_).trans ?_
      · have hbd := abs_le.mp (hpt j hj)
        exact sq_le_sq' hbd.1 hbd.2
      · rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : M - 2 + 1 - 2 ≤ M))
          (sq_nonneg _)
    rw [gridNormSq_def, gridInner_def]; simp_rw [← sq]
    exact (mul_le_mul_of_nonneg_left hle hh).trans_eq <| by
      rw [← mul_assoc, mul_comm h (M : ℝ), mul_gridStepX (by omega)]
  rw [gridNorm_def]
  exact (Real.sqrt_le_sqrt hsum).trans_eq <| by
    rw [Real.sqrt_mul (sub_nonneg.mpr hL.le), Real.sqrt_sq (by positivity)]; ring

/-- Time-variable extension of repaired Theorem 3.1 (`\label{51}`): unconditional `O(k + h^4)`
convergence in discrete `L^∞(0, T; L^2)` on `α ∈ [1/5, 1/2)` for any time-variable order
`β(x, t) = βt t ∈ (0, βbar]` (`βbar < 2/3`) and uniform `k ≤ stabilityK0 βbar`, under
`IsBoundedContDiff63On` (`T + α k < T_ext`) and `HasExactTwoLayerBC`. -/
theorem theorem31_error_estimate_timeVar {L₀ L T T_ext α βbar B : ℝ} {M N : ℕ}
    {βt : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {u₀ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {U : ℕ → Fin (M + 1) → ℝ}
    (hL : L₀ < L) (hT : 0 < T) (hM : 4 ≤ M) (hN : 0 < N)
    (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) (hβ23 : βbar < 2 / 3)
    (hβt : ∀ t ∈ Set.Icc 0 T_ext, 0 < βt t ∧ βt t ≤ βbar)
    (hExt : T + α * gridStepT T N < T_ext) (hk0 : gridStepT T N ≤ stabilityK0 βbar)
    (hu : IsBoundedContDiff63On L₀ L T_ext u B)
    (hsol : IsMobileImmobilePdeSolOn L₀ L T_ext (fun _ t ↦ βt t) f u₀ g₁ g₂ u)
    (hU : IsTwoStepEulerCNSol L₀ L T M N α (fun _ t ↦ βt t) f u₀ g₁ g₂ U)
    (hbc2 : HasExactTwoLayerBC L₀ L T M N u U) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    let e := gridError L₀ L T M N u U
    let C := stabilityConst L₀ L T_ext T B
    gridMaxNorm h (2 * N) e ≤
        Real.sqrt (2 * C * T) * (k + k ^ (2 - βbar) + k ^ 2 + h ^ 4) ∧
      gridMaxNorm h (2 * N) e ≤ 3 * Real.sqrt (2 * C * T) * (k + h ^ 4) ∧
      gridOddHalfMaxNorm h N e ≤ 3 * Real.sqrt (2 * C * T) * (k + h ^ 4) ∧
      gridIntMaxNorm h N e ≤ 3 * Real.sqrt (2 * C * T) * (k + h ^ 4) := by
  intro h k e C
  have hh : 0 < h := gridStepX_pos hL (by omega)
  have hk : 0 < k := gridStepT_pos hT hN
  have hk1 : k ≤ 1 := (hk0.trans_eq (stabilityK0_def βbar)).trans (min_le_left _ _)
  have hα0 : 0 < α := by linarith
  have hExt_le : T ≤ T_ext := by linarith [mul_pos hα0 hk]
  set R := k + k ^ (2 - βbar) + k ^ 2 + h ^ 4
  have hR_nn : 0 ≤ R :=
    add_nonneg (add_nonneg (add_nonneg hk.le (Real.rpow_nonneg hk.le _)) (sq_nonneg k))
      (pow_nonneg hh.le 4)
  set S := (5 + 488 * (L - L₀) ^ 2) * (L - L₀) * errorResConst T_ext B ^ 2 * (k * R ^ 2)
  have hS_nn : 0 ≤ S := by
    have hLL : 0 ≤ L - L₀ := sub_nonneg.mpr hL.le
    positivity
  have he0 : e 0 = 0 := gridError_zero hL.le (by omega) hsol hU
  have hgron := gronwall_two_step hk.le hS_nn (fun n ↦ maxStepEnergy h k α e (2 * n))
    (by simp [maxStepEnergy_zero h k α he0]) N
    (fun n hn ↦ maxStepEnergy_two_mul_step_le hL hT hM hN hn hαlo hαhi hβ23 hβt hExt hk0
      hu hsol hU hbc2) N le_rfl
  have hNk : (N : ℝ) * k = T := mul_gridStepT hN
  have hNS : (N : ℝ) * S =
      (5 + 488 * (L - L₀) ^ 2) * (L - L₀) * errorResConst T_ext B ^ 2 * T * R ^ 2 := by
    dsimp [S]
    calc (N : ℝ) * ((5 + 488 * (L - L₀) ^ 2) * (L - L₀) * errorResConst T_ext B ^ 2 *
          (k * R ^ 2))
        = (5 + 488 * (L - L₀) ^ 2) * (L - L₀) * errorResConst T_ext B ^ 2 *
            ((N : ℝ) * k) * R ^ 2 := by ring
      _ = _ := by rw [hNk]
  have hmax_bd : maxStepEnergy h k α e (2 * N) ≤ 2 * C * T * R ^ 2 := by
    have hC_eq : 2 * C * T * R ^ 2 =
        Real.exp (207 * T) *
          ((5 + 488 * (L - L₀) ^ 2) * (L - L₀) * (errorResConst T_ext B ^ 2 + 1) *
            T * R ^ 2) := by
      dsimp [C]; rw [stabilityConst_def]; ring
    have hexp_eq : Real.exp (207 * (N : ℝ) * k) = Real.exp (207 * T) := by
      rw [mul_assoc, hNk]
    have hres_le : errorResConst T_ext B ^ 2 ≤ errorResConst T_ext B ^ 2 + 1 :=
      le_add_of_nonneg_right zero_le_one
    have hmain : Real.exp (207 * (N : ℝ) * k) * ((N : ℝ) * S) ≤ 2 * C * T * R ^ 2 := by
      rw [hexp_eq, hNS, hC_eq]
      have hLL : 0 ≤ L - L₀ := sub_nonneg.mpr hL.le
      gcongr
    exact hgron.trans hmain
  have hC_pos : 0 < C := stabilityConst_pos hL T_ext T B
  have hbound : gridMaxNorm h (2 * N) e ≤ Real.sqrt (2 * C * T) * R := by
    rw [gridMaxNorm_le_iff]
    intro m hm
    have hbc_m := hasHomogeneousTwoLayerBC_gridError hL.le hT.le hExt_le hM hN hsol hU hbc2 hm
    have hsq : gridNormSq h (e m) ≤ 2 * C * T * R ^ 2 :=
      ((gridNormSq_le_stepEnergy hh.le hk.le hα0.le hbc_m).trans
        (le_maxStepEnergy h k α e hm)).trans hmax_bd
    rw [gridNorm_def]
    exact (Real.sqrt_le_sqrt hsq).trans_eq <| by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hR_nn]
  have hrpow_le : k ^ (2 - βbar) ≤ k :=
    (Real.rpow_le_rpow_of_exponent_ge hk hk1 (by linarith only [hβ23])).trans_eq
      (Real.rpow_one k)
  have hksq_le : k ^ 2 ≤ k := by rw [sq]; exact mul_le_of_le_one_right hk.le hk1
  have hR_le : R ≤ 3 * (k + h ^ 4) := by
    have hh4 : 0 ≤ h ^ 4 := pow_nonneg hh.le 4
    dsimp [R]; linarith only [hrpow_le, hksq_le, hh4]
  have hlin : gridMaxNorm h (2 * N) e ≤ 3 * Real.sqrt (2 * C * T) * (k + h ^ 4) := by
    calc gridMaxNorm h (2 * N) e ≤ Real.sqrt (2 * C * T) * R := hbound
      _ ≤ Real.sqrt (2 * C * T) * (3 * (k + h ^ 4)) :=
          mul_le_mul_of_nonneg_left hR_le (Real.sqrt_nonneg _)
      _ = 3 * Real.sqrt (2 * C * T) * (k + h ^ 4) := by ring
  exact ⟨hbound, hlin,
    (gridOddHalfMaxNorm_le_gridMaxNorm h hN e).trans hlin,
    (gridIntMaxNorm_le_gridMaxNorm h N e).trans hlin⟩

/-- Repaired Theorem 3.1 (`\label{51}`): unconditional `O(k + h^4)` convergence in discrete
`L^∞(0, T; L^2)` on `α ∈ [1/5, 1/2)` for constant `β̄ ∈ (0, 2/3)` and uniform
`k ≤ stabilityK0 βbar`, under `IsBoundedContDiff63On` (`T + α k < T_ext`) and
`HasExactTwoLayerBC`. -/
theorem theorem31_error_estimate {L₀ L T T_ext α βbar B : ℝ} {M N : ℕ}
    {f : ℝ → ℝ → ℝ} {u₀ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {U : ℕ → Fin (M + 1) → ℝ}
    (hL : L₀ < L) (hT : 0 < T) (hM : 4 ≤ M) (hN : 0 < N)
    (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) (hβ0 : 0 < βbar) (hβ23 : βbar < 2 / 3)
    (hExt : T + α * gridStepT T N < T_ext) (hk0 : gridStepT T N ≤ stabilityK0 βbar)
    (hu : IsBoundedContDiff63On L₀ L T_ext u B)
    (hsol : IsMobileImmobilePdeSolOn L₀ L T_ext (fun _ _ ↦ βbar) f u₀ g₁ g₂ u)
    (hU : IsTwoStepEulerCNSol L₀ L T M N α (fun _ _ ↦ βbar) f u₀ g₁ g₂ U)
    (hbc2 : HasExactTwoLayerBC L₀ L T M N u U) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    let e := gridError L₀ L T M N u U
    let C := stabilityConst L₀ L T_ext T B
    gridMaxNorm h (2 * N) e ≤
        Real.sqrt (2 * C * T) * (k + k ^ (2 - βbar) + k ^ 2 + h ^ 4) ∧
      gridMaxNorm h (2 * N) e ≤ 3 * Real.sqrt (2 * C * T) * (k + h ^ 4) ∧
      gridOddHalfMaxNorm h N e ≤ 3 * Real.sqrt (2 * C * T) * (k + h ^ 4) ∧
      gridIntMaxNorm h N e ≤ 3 * Real.sqrt (2 * C * T) * (k + h ^ 4) :=
  theorem31_error_estimate_timeVar (βt := fun _ ↦ βbar) hL hT hM hN hαlo hαhi hβ23
    (fun _ _ ↦ ⟨hβ0, le_rfl⟩) hExt hk0 hu hsol hU hbc2

/-- Time-variable extension of repaired Theorem 3.1 (`\label{50}`): unconditional stability in
both the half-step-inclusive `gridMaxNorm` (with `stabilityConst`) and the integer-step
`|||u|||_{∞,2}` (`gridIntMaxNorm`, with `stabilityIntConst` for odd half-steps). -/
theorem theorem31_unconditional_stability_timeVar {L₀ L T T_ext α βbar B : ℝ} {M N : ℕ}
    {βt : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {u₀ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {U : ℕ → Fin (M + 1) → ℝ}
    (hL : L₀ < L) (hT : 0 < T) (hM : 4 ≤ M) (hN : 0 < N)
    (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) (hβ23 : βbar < 2 / 3)
    (hβt : ∀ t ∈ Set.Icc 0 T_ext, 0 < βt t ∧ βt t ≤ βbar)
    (hExt : T + α * gridStepT T N < T_ext) (hk0 : gridStepT T N ≤ stabilityK0 βbar)
    (hu : IsBoundedContDiff63On L₀ L T_ext u B)
    (hsol : IsMobileImmobilePdeSolOn L₀ L T_ext (fun _ t ↦ βt t) f u₀ g₁ g₂ u)
    (hU : IsTwoStepEulerCNSol L₀ L T M N α (fun _ t ↦ βt t) f u₀ g₁ g₂ U)
    (hbc2 : HasExactTwoLayerBC L₀ L T M N u U) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    let R := k + k ^ (2 - βbar) + k ^ 2 + h ^ 4
    let uE := exactGrid L₀ L T M N u
    gridMaxNorm h (2 * N) U ≤
        gridMaxNorm h (2 * N) uE + Real.sqrt (2 * stabilityConst L₀ L T_ext T B * T) * R ∧
      gridIntMaxNorm h N U ≤
        gridIntMaxNorm h N uE + Real.sqrt (2 * stabilityConst L₀ L T_ext T B * T) * R ∧
      gridOddHalfMaxNorm h N U ≤
        gridIntMaxNorm h N uE + Real.sqrt (2 * stabilityIntConst L₀ L T_ext T B * T) * R := by
  intro h k R uE
  have hh : 0 < h := gridStepX_pos hL (by omega)
  have hk : 0 < k := gridStepT_pos hT hN
  have hExt_le : T ≤ T_ext := by linarith [mul_pos (by linarith : 0 < α) hk]
  have herr := (theorem31_error_estimate_timeVar hL hT hM hN hαlo hαhi hβ23 hβt hExt hk0 hu hsol
    hU hbc2).1
  have hUm_sub : ∀ m ≤ 2 * N,
      gridNorm h (U m) ≤ gridNorm h (uE m) + gridNorm h (gridError L₀ L T M N u U m) :=
    fun m _ ↦ by
      have htri := abs_gridNorm_sub_gridNorm_le hh.le (U m) (uE m)
      have hneg : gridNorm h (U m - uE m) = gridNorm h (gridError L₀ L T M N u U m) := by
        rw [← gridNorm_neg, neg_sub, gridError_def]
      linarith [(le_abs_self _).trans (htri.trans_eq hneg)]
  have hmax : gridMaxNorm h (2 * N) U ≤
      gridMaxNorm h (2 * N) uE + Real.sqrt (2 * stabilityConst L₀ L T_ext T B * T) * R :=
    (gridMaxNorm_le_iff U).mpr fun m hm ↦
      (hUm_sub m hm).trans (add_le_add (le_gridMaxNorm uE hm)
        ((le_gridMaxNorm _ hm).trans herr))
  have hint : gridIntMaxNorm h N U ≤
      gridIntMaxNorm h N uE + Real.sqrt (2 * stabilityConst L₀ L T_ext T B * T) * R :=
    (gridIntMaxNorm_le_iff U).mpr fun n hn ↦
      (hUm_sub (2 * n) (by omega)).trans (add_le_add (le_gridIntMaxNorm uE hn)
        ((le_gridMaxNorm _ (by omega)).trans herr))
  have hodd : gridOddHalfMaxNorm h N U ≤
      gridIntMaxNorm h N uE + Real.sqrt (2 * stabilityIntConst L₀ L T_ext T B * T) * R := by
    rw [gridOddHalfMaxNorm_le_iff hN]
    intro n hn
    have hmvt := exactGrid_half_sub_even_norm_le hL hT hExt_le hM hN hn hu
    have hu_half : gridNorm h (uE (2 * n + 1)) ≤
        gridIntMaxNorm h N uE + Real.sqrt (L - L₀) * (B / 2) * k := by
      have htri := (le_abs_self _).trans (abs_gridNorm_sub_gridNorm_le hh.le (uE (2 * n + 1))
        (uE (2 * n)))
      linarith only [htri, hmvt, le_gridIntMaxNorm (h := h) uE (Nat.le_of_lt hn)]
    have hk_le_R : k ≤ R := by
      have h1 : 0 ≤ k ^ (2 - βbar) := Real.rpow_nonneg hk.le _
      have h2 : 0 ≤ k ^ 2 := sq_nonneg k
      have h3 : 0 ≤ h ^ 4 := pow_nonneg hh.le 4
      dsimp [R]; linarith only [h1, h2, h3]
    have hcoeff_le : Real.sqrt (L - L₀) * (B / 2) +
        Real.sqrt (2 * stabilityConst L₀ L T_ext T B * T) ≤
        Real.sqrt (2 * stabilityIntConst L₀ L T_ext T B * T) := by
      have hB : 0 ≤ B := hu.nonneg
      have hC_pos : 0 < stabilityConst L₀ L T_ext T B := stabilityConst_pos hL T_ext T B
      have hsq : (Real.sqrt (L - L₀) * (B / 2) +
            Real.sqrt (2 * stabilityConst L₀ L T_ext T B * T)) ^ 2 ≤
          2 * stabilityIntConst L₀ L T_ext T B * T := by
        set a := Real.sqrt (L - L₀) * (B / 2)
        set b := Real.sqrt (2 * stabilityConst L₀ L T_ext T B * T)
        have ha2 : a ^ 2 = (L - L₀) * B ^ 2 / 4 := by
          dsimp [a]; rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hL.le)]; ring
        have hb2 : b ^ 2 = 2 * stabilityConst L₀ L T_ext T B * T :=
          Real.sq_sqrt (by positivity)
        have ham : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
        have hrhs : 2 * a ^ 2 + 2 * b ^ 2 = 2 * stabilityIntConst L₀ L T_ext T B * T := by
          rw [ha2, hb2, stabilityIntConst_def]; field_simp [hT.ne']; ring
        exact ham.trans_eq hrhs
      exact (Real.sqrt_le_sqrt hsq).trans_eq' (Real.sqrt_sq (by positivity))
    calc gridNorm h (U (2 * n + 1))
          ≤ gridNorm h (uE (2 * n + 1)) + gridNorm h (gridError L₀ L T M N u U (2 * n + 1)) :=
            hUm_sub (2 * n + 1) (by omega)
      _ ≤ (gridIntMaxNorm h N uE + Real.sqrt (L - L₀) * (B / 2) * k) +
            Real.sqrt (2 * stabilityConst L₀ L T_ext T B * T) * R :=
            add_le_add hu_half ((le_gridMaxNorm _ (by omega)).trans herr)
      _ ≤ (gridIntMaxNorm h N uE + Real.sqrt (L - L₀) * (B / 2) * R) +
            Real.sqrt (2 * stabilityConst L₀ L T_ext T B * T) * R := by
            have hnn : 0 ≤ Real.sqrt (L - L₀) * (B / 2) :=
              mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hu.nonneg (by norm_num))
            gcongr
      _ = gridIntMaxNorm h N uE + (Real.sqrt (L - L₀) * (B / 2) +
            Real.sqrt (2 * stabilityConst L₀ L T_ext T B * T)) * R := by ring
      _ ≤ gridIntMaxNorm h N uE + Real.sqrt (2 * stabilityIntConst L₀ L T_ext T B * T) * R :=
            by have hR_nn : 0 ≤ R := hk.le.trans hk_le_R; gcongr
  exact ⟨hmax, hint, hodd⟩

/-- Repaired Theorem 3.1 (`\label{50}`): unconditional stability for constant `β̄ ∈ (0, 2/3)` in
both the half-step-inclusive `gridMaxNorm` (with `stabilityConst`) and the integer-step
`|||u|||_{∞,2}` (`gridIntMaxNorm`, with `stabilityIntConst` for odd half-steps). -/
theorem theorem31_unconditional_stability {L₀ L T T_ext α βbar B : ℝ} {M N : ℕ}
    {f : ℝ → ℝ → ℝ} {u₀ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {U : ℕ → Fin (M + 1) → ℝ}
    (hL : L₀ < L) (hT : 0 < T) (hM : 4 ≤ M) (hN : 0 < N)
    (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) (hβ0 : 0 < βbar) (hβ23 : βbar < 2 / 3)
    (hExt : T + α * gridStepT T N < T_ext) (hk0 : gridStepT T N ≤ stabilityK0 βbar)
    (hu : IsBoundedContDiff63On L₀ L T_ext u B)
    (hsol : IsMobileImmobilePdeSolOn L₀ L T_ext (fun _ _ ↦ βbar) f u₀ g₁ g₂ u)
    (hU : IsTwoStepEulerCNSol L₀ L T M N α (fun _ _ ↦ βbar) f u₀ g₁ g₂ U)
    (hbc2 : HasExactTwoLayerBC L₀ L T M N u U) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    let R := k + k ^ (2 - βbar) + k ^ 2 + h ^ 4
    let uE := exactGrid L₀ L T M N u
    gridMaxNorm h (2 * N) U ≤
        gridMaxNorm h (2 * N) uE + Real.sqrt (2 * stabilityConst L₀ L T_ext T B * T) * R ∧
      gridIntMaxNorm h N U ≤
        gridIntMaxNorm h N uE + Real.sqrt (2 * stabilityConst L₀ L T_ext T B * T) * R ∧
      gridOddHalfMaxNorm h N U ≤
        gridIntMaxNorm h N uE + Real.sqrt (2 * stabilityIntConst L₀ L T_ext T B * T) * R :=
  theorem31_unconditional_stability_timeVar (βt := fun _ ↦ βbar) hL hT hM hN hαlo hαhi hβ23
    (fun _ _ ↦ ⟨hβ0, le_rfl⟩) hExt hk0 hu hsol hU hbc2

/-- Disproof witness for the half-step vs. integer-step max-norm step `(1301)`–`(1309)` in the
proof of Theorem `\ref{t}`: for `u(x, t) = t (1 - t) x^2 (1 - x)^2` on `[0, 1] × [0, 1]` and
`M = 4`, for every odd `N = 2 r + 1` (arbitrarily small `k = 1 / (2 r + 1)`), the odd half-step
maximum `‖u^{n+1/2}‖_2` strictly exceeds the integer-step maximum `|||u|||_{∞,2}`. -/
theorem not_theorem31_halfStep_maxNorm_integer_only :
    let u : ℝ → ℝ → ℝ := fun x t ↦ t * (1 - t) * x ^ 2 * (1 - x) ^ 2
    let h := gridStepX 0 1 4
    ∀ r : ℕ,
      let N := 2 * r + 1
      let uE := exactGrid 0 1 1 4 N u
      gridIntMaxNorm h N uE < gridNorm h (uE (2 * r + 1)) ∧
        gridIntMaxNorm h N uE < gridOddHalfMaxNorm h N uE := by
  intro u h r N uE
  have hh : h = 1 / 4 := by dsimp [h]; rw [gridStepX_def]; norm_num
  have hnorm_eq : ∀ m : ℕ, gridNorm h (uE m) =
      (1 / 32 : ℝ) * |gridNodeHalfT (gridStepT 1 N) m * (1 - gridNodeHalfT (gridStepT 1 N) m)| :=
    fun m ↦ by
      rw [gridNorm_def, gridNormSq_def, gridInner_def]
      have hIcc : Finset.Icc 2 (4 - 2) = {2} := by decide
      rw [hIcc, Finset.sum_singleton, hh]
      dsimp only [uE]
      rw [valAt_exactGrid u (by omega : 2 ≤ 4)]
      have hx2 : gridNodeX 0 (1 / 4) 2 = 1 / 2 := by rw [gridNodeX_def]; norm_num
      have hstep : gridStepX 0 1 4 = 1 / 4 := hh
      rw [hstep, hx2]
      dsimp only [u]
      set s := gridNodeHalfT (gridStepT 1 N) m * (1 - gridNodeHalfT (gridStepT 1 N) m)
      have hexpr : (1 / 4 : ℝ) * ((s * (1 / 2) ^ 2 * (1 - 1 / 2) ^ 2) *
          (s * (1 / 2) ^ 2 * (1 - 1 / 2) ^ 2)) = ((1 / 32 : ℝ) * s) ^ 2 := by ring
      rw [hexpr, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]
  have hmid : gridNorm h (uE (2 * r + 1)) = 1 / 128 := by
    rw [hnorm_eq (2 * r + 1)]
    have ht : gridNodeHalfT (gridStepT 1 N) (2 * r + 1) = 1 / 2 := by
      rw [gridNodeHalfT_def, gridStepT_def]
      have hNpos : ((N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [N] at hNpos ⊢
      push_cast
      have hNne : ((2 : ℝ) * (r : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hNne]
    rw [ht]; norm_num
  have hint_lt : gridIntMaxNorm h N uE < 1 / 128 := by
    have hNpos : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : gridIntMaxNorm h N uE ≤ 1 / 128 - 1 / (128 * ((2 * r + 1 : ℕ) : ℝ) ^ 2) := by
      refine (gridIntMaxNorm_le_iff uE).mpr fun n hn ↦ ?_
      rw [hnorm_eq (2 * n)]
      set t := gridNodeHalfT (gridStepT 1 N) (2 * n)
      have ht_eq : t = (n : ℝ) / ((2 * r + 1 : ℕ) : ℝ) := by
        dsimp [t, N]; rw [gridNodeHalfT_two_mul, gridStepT_def]; ring
      have hdiff_le : (1 : ℝ) / (2 * ((2 * r + 1 : ℕ) : ℝ)) ≤ |t - 1 / 2| := by
        have hsep : (1 : ℝ) ≤ |2 * (n : ℝ) - ((2 * r + 1 : ℕ) : ℝ)| := by
          rcases Nat.lt_or_gt_of_ne (by omega : 2 * n ≠ 2 * r + 1) with hlt | hgt
          · have h2 : (2 * (n : ℝ) : ℝ) + 1 ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
            rw [abs_of_nonpos (by linarith)]; linarith
          · have h2 : ((2 * r + 1 : ℕ) : ℝ) + 1 ≤ (2 * (n : ℝ) : ℝ) := by exact_mod_cast hgt
            rw [abs_of_nonneg (by linarith)]; linarith
        rw [ht_eq, show (n : ℝ) / ((2 * r + 1 : ℕ) : ℝ) - 1 / 2 =
            (2 * (n : ℝ) - ((2 * r + 1 : ℕ) : ℝ)) / (2 * ((2 * r + 1 : ℕ) : ℝ)) by
          field_simp [hNpos.ne'], abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * ((2 * r + 1 : ℕ) : ℝ))]
        exact div_le_div_of_nonneg_right hsep
          (by positivity : (0 : ℝ) ≤ 2 * ((2 * r + 1 : ℕ) : ℝ))
      have hsq_ge : (1 : ℝ) / (4 * ((2 * r + 1 : ℕ) : ℝ) ^ 2) ≤ (t - 1 / 2) ^ 2 := by
        calc (1 : ℝ) / (4 * ((2 * r + 1 : ℕ) : ℝ) ^ 2)
            = (1 / (2 * ((2 * r + 1 : ℕ) : ℝ))) ^ 2 := by ring
          _ ≤ |t - 1 / 2| ^ 2 := pow_le_pow_left₀ (by positivity) hdiff_le 2
          _ = (t - 1 / 2) ^ 2 := sq_abs _
      have ht_le : t * (1 - t) ≤ 1 / 4 - 1 / (4 * ((2 * r + 1 : ℕ) : ℝ) ^ 2) := by
        have hid : t * (1 - t) = 1 / 4 - (t - 1 / 2) ^ 2 := by ring
        linarith
      have ht_nn : 0 ≤ t * (1 - t) := by
        have hm := gridNodeHalfT_mem_Icc (T := 1) zero_le_one (by omega : 0 < N)
          (by omega : 2 * n ≤ 2 * N)
        exact mul_nonneg hm.1 (sub_nonneg.mpr hm.2)
      rw [abs_of_nonneg ht_nn]
      have hid : (1 : ℝ) / (128 * ((2 * r + 1 : ℕ) : ℝ) ^ 2) =
          (1 / 32 : ℝ) * (1 / (4 * ((2 * r + 1 : ℕ) : ℝ) ^ 2)) := by ring
      linarith only [ht_le, hid]
    have hgap : (0 : ℝ) < 1 / (128 * ((2 * r + 1 : ℕ) : ℝ) ^ 2) := by positivity
    linarith
  refine ⟨hint_lt.trans_eq hmid.symm, hint_lt.trans_le ?_⟩
  exact hmid.symm.trans_le (le_gridOddHalfMaxNorm (n := r) (by omega : r < N) uE)

end Theorem31

end

end Papers.arxiv_2205_05077
