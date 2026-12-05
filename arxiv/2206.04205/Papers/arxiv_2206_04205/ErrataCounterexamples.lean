module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Li, Wanming Hao, Fuhui Zhou, Shouyi
   Yang, Naofal Al-Dhahir, "Min-Max Latency Optimization for IRS-aided Cell-Free Mobile Edge
   Computing Systems", arXiv:2206.04205 (v1), https://arxiv.org/abs/2206.04205. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04205.BeamformingSdrSca
public import Papers.arxiv_2206_04205.MudOptimization
public import Papers.arxiv_2206_04205.OffloadingSubproblem
public import Papers.arxiv_2206_04205.ScaAndConvergence
public import Papers.arxiv_2206_04205.SingleDevice
public import Papers.arxiv_2206_04205.SystemModel

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Counterexamples and Intended-Domain Non-Vacuity Witnesses (`arXiv:2206.04205v1`)

This module provides:
1. Concrete counterexamples on genuine system carriers satisfying all standing paper assumptions
   for the compiled statement discrepancies documented in `README.md#formalization-notes`.
2. Concrete non-degenerate multi-BS, multi-IRS, multi-WD system witnesses (`K = 2`, `B = 2`,
   `I = 1`, `M = 2`, `N = 2`) verifying joint satisfiability of `P0`, `P1`, `P2.2`, `P3.3`,
   and `P3.9` and non-vacuous instantiation of the main repaired theorems.

## Main declarations
- `counterexample_optL1_missing_fl`: disproves equivalence between `OptD1` (`P2.1`) and the
  literal `OptL1` inequality in `main.tex` line 277 when `f_k^l ≠ 1`.
- `counterexample_alg4_step2_reversed_ineq`: disproves the reversed Step 2 inequality in
  `main.tex` line 523.
- `counterexample_eq37_missing_cross_term`: disproves the un-squared sum upper bound `Eq37` in
  `main.tex` line 591 when direct and reflected paths align constructively.
- `counterexample_sca_nonreal_linear_term`: shows that the un-projected linear term in
  `main.tex` line 492 has nonzero imaginary part on unit-modulus IRS phase shifts.
- `counterexample_socp_conjTranspose_A`: shows that using `A^H e_k` instead of `A e_k` in
  `P3.3` (`main.tex` lines 357, 369) transposes desired/interfering users (`w_k` vs `w_j`).
- `counterexample_socp_missing_sqrt_pt`: shows that omitting `√P_t` on the left-hand side of
  `eq3` / `OptH` (`P3.3`, `main.tex` lines 357, 368) breaks feasibility equivalence with `P3.2`
  when `P_t ≠ 1`.
- `counterexample_linearCrossVec_missing_sqrt_pt`: shows that writing `√P_t` instead of `P_t`
  in `u_{k,j}` (`main.tex` line 389) breaks the quadratic-linear power expansion (`Eq. (21)`,
  `main.tex` lines 385–387) whenever `P_t ≠ 1`.
- `counterexample_steeringCrossVec_wrong_index`: shows that writing `h_{r,k}^H` instead of
  `h_{r,j}^H` in `a_{k,j}` (`main.tex` line 382) breaks `Eq. (21)` when `k ≠ j`.
- `counterexample_singleWd_mrc_norm_gt_one`: shows that the unnormalized MRC vector
  `w* = √P_t h / σ` (`main.tex` line 587) violates `‖w‖^2 ≤ 1` in `OptN` (`P4.2`) whenever
  `P_t ‖h‖^2 > σ^2`.
- `counterexample_p3_9_nonconvex_unit_modulus`: shows that `P3.9` (`main.tex` lines 502, 505) is
  non-convex under the literal unit-modulus equality constraint `|v_n|^2 = 1`.
- `intendedDomain_joint_nonvacuity`: concrete `K = 2, B = 2, I = 1, M = 2, N = 2` non-vacuity
  witness jointly inhabiting `IsFeasibleP0`, `IsFeasibleP1`, `IsFeasibleP2_2`, `IsFeasibleP3_3`,
  and `IsFeasibleP3_9` and instantiating the repaired main theorems.
- `intendedDomain_algorithms_nonvacuity`: concrete `K = 2, B = 2, I = 1, M = 2, N = 2` witness
  jointly instantiating Proposition 1, Proposition 2, Algorithm 3, Algorithm 4, and single-WD BCD.

## Source correspondence
- `main.tex` lines 272–280 (`OptL1`), lines 357 & 368–369 (`P3.3`), lines 382 & 389 (`a_{k,j}`,
  `u_{k,j}`), lines 492 & 502–505 (`\mathcal{F}_k^{\mathrm{up}}`, `P3.9`), line 523 (Section III-C
  Step 2 inequality), line 587 (`OptN` MRC), and line 591 (`Eq37`).

## Formalization Notes
- Supplies the compiling counterexamples referenced in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2206_04205

open scoped InnerProductSpace Matrix ComplexConjugate

private lemma isValidPhaseShifts_zero {I N : ℕ} :
    IsValidPhaseShifts (fun (_ : Fin I) (_ : Fin N) => (0 : ℝ)) :=
  (isValidPhaseShifts_def _).mpr fun _ _ => ⟨le_rfl, Real.two_pi_pos⟩

private lemma isValidMudMatrix_stdBasis2 :
    IsValidMudMatrix (fun (k : Fin 2) =>
      (WithLp.toLp 2 (fun bm : Fin 2 × Fin 2 =>
        if bm.1 = k ∧ bm.2 = 0 then (1 : ℂ) else 0) : EuclideanSpace ℂ (Fin 2 × Fin 2))) := by
  rw [isValidMudMatrix_def]
  intro k
  rw [EuclideanSpace.norm_sq_eq]
  fin_cases k <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two]

section ErrataCounterexamples

/-- **Counterexample 1 (`main.tex` lines 272 & 277, `OptL1`)**:
In transforming `OptD1` (`P2.1`) into `OptL1` (`P2.2`), `main.tex` writes
`(L_k c_k^2 R_k + L_k c_k f_k^e) - t (f_k^e + c_k R_k (f_k^e + f_k^l)) ≤ 0`, omitting the factor
`f_k^l` in `f_k^e f_k^l`. Under genuine positive system parameters (`L_k = 100`, `c_k = 1`,
`R_k = 1`, `f_k^l = 10`, `f_k^e = 10`, `t = 10`), `OptD1` holds strictly (`1100 / 120 ≤ 10`),
whereas the literal `OptL1` expression evaluates to `+800 > 0` and violates `≤ 0`. -/
theorem counterexample_optL1_missing_fl :
    ∃ (L_k : ℕ) (c_k R_k f_l f_e t : ℝ),
      0 < L_k ∧ 0 < c_k ∧ 0 < R_k ∧ 0 < f_l ∧ 0 < f_e ∧ 0 < t ∧
      optContinuousLatency R_k L_k c_k f_l f_e ≤ t ∧
      ¬ (((L_k : ℝ) * c_k ^ 2 * R_k + (L_k : ℝ) * c_k * f_e) -
          t * (f_e + c_k * R_k * (f_e + f_l)) ≤ 0) := by
  refine ⟨100, 1, 1, 10, 10, 10, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [optContinuousLatency_def]
    norm_num
  · norm_num

/-- **Counterexample 2 (`main.tex` line 523, Section III-C Step 2 inequality)**:
In Section III-C, `main.tex` writes `g(ℓ^{(l_4)}, f^{e(l_4)}, W^{(l_4-1)}, θ^{(l_4-1)}) ≥
g(ℓ^{(l_4-1)}, f^{e(l_4-1)}, W^{(l_4-1)}, θ^{(l_4-1)})` for the overall maximum WD latency `g`
after minimizing `(ℓ, f^e)` in Step 2 (Algorithm 1) from a feasible iterate. On a concrete
2-WD, 2-BS, 1-IRS system, starting from feasible `ℓ_prev = 0` (`maxOverallLatency = 7`), the
optimal Step 2 update `ℓ_next = 2` strictly decreases `maxOverallLatency` to `5 < 7`, refuting
`≥`. -/
theorem counterexample_alg4_step2_reversed_ineq :
    ∃ (B_bw P_t σ_sq : ℝ)
      (h_d : Fin 2 → Fin 2 → Fin 1 → ℂ)
      (G_bs : Fin 2 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ)
      (h_r : Fin 2 → Fin 1 → Fin 1 → ℂ)
      (L : Fin 2 → ℕ) (c f_l : Fin 2 → ℝ) (f_total_e : ℝ)
      (ℓ_prev ℓ_next : Fin 2 → ℕ) (f_e_prev f_e_next : Fin 2 → ℝ)
      (w : Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 1))
      (θ : Fin 1 → Fin 1 → ℝ),
      0 < B_bw ∧ 0 < P_t ∧ 0 < σ_sq ∧ (∀ k, 0 < L k) ∧ (∀ k, 0 < c k) ∧
      (∀ k, 0 < f_l k) ∧ 0 < f_total_e ∧
      IsFeasibleP0 B_bw P_t σ_sq h_d G_bs h_r L f_total_e ℓ_prev f_e_prev w θ ∧
      IsFeasibleP0 B_bw P_t σ_sq h_d G_bs h_r L f_total_e ℓ_next f_e_next w θ ∧
      (∀ ℓ' f_e',
        IsFeasibleP0 B_bw P_t σ_sq h_d G_bs h_r L f_total_e ℓ' f_e' w θ →
        maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ_next f_e_next w θ ≤
          maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ' f_e' w θ) ∧
      ¬ (maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ_next f_e_next w θ ≥
          maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ_prev f_e_prev w θ) := by
  let h_d : Fin 2 → Fin 2 → Fin 1 → ℂ := fun k b _ => if k = b then 1 else 0
  let G_bs : Fin 2 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => 0
  let h_r : Fin 2 → Fin 1 → Fin 1 → ℂ := fun _ _ _ => 0
  let L : Fin 2 → ℕ := fun _ => 7
  let c : Fin 2 → ℝ := fun _ => 1
  let f_l : Fin 2 → ℝ := fun _ => 1
  let w : Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 1) :=
    fun k => WithLp.toLp 2 (fun bm => if bm.1 = k then 1 else 0)
  let θ : Fin 1 → Fin 1 → ℝ := fun _ _ => 0
  let ℓ_prev : Fin 2 → ℕ := fun _ => 0
  let ℓ_next : Fin 2 → ℕ := fun _ => 2
  let f_e : Fin 2 → ℝ := fun _ => 2
  have h_valid_θ : IsValidPhaseShifts θ := isValidPhaseShifts_zero
  have h_valid_w : IsValidMudMatrix w := by
    rw [isValidMudMatrix_def]
    intro k
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases k <;> simp [w, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h_rate : ∀ k : Fin 2, achievableRate (1 / 2) 1 1 h_d G_bs h_r θ w k = 1 / 2 := by
    intro k
    have h_pow_same : receivedSignalPower 1 h_d G_bs h_r θ w k k = 1 := by
      rw [receivedSignalPower_def, EuclideanSpace.inner_eq_star_dotProduct]
      fin_cases k <;>
        simp [w, h_d, G_bs, h_r, stackedEffectiveChannel_apply, effectiveChannel_def,
          dotProduct, Fintype.sum_prod_type]
    have h_int : interferenceNoisePower 1 1 h_d G_bs h_r θ w k = 1 := by
      rw [interferenceNoisePower_def]
      fin_cases k <;>
        simp [receivedSignalPower_def, EuclideanSpace.inner_eq_star_dotProduct,
          w, h_d, G_bs, h_r, stackedEffectiveChannel_apply, effectiveChannel_def,
          dotProduct, Fintype.sum_prod_type]
    rw [achievableRate_def, sinr_def, h_pow_same, h_int]
    have hlog : Real.logb 2 (1 + 1 / 1) = 1 := by norm_num
    rw [hlog]
    norm_num
  refine ⟨1 / 2, 1, 1, h_d, G_bs, h_r, L, c, f_l, 4, ℓ_prev, ℓ_next, f_e, f_e, w, θ,
    by norm_num, by norm_num, by norm_num, fun _ => by norm_num, fun _ => by norm_num,
    fun _ => by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [isFeasibleP0_def]
    exact ⟨h_valid_θ, fun _ => by simp [ℓ_prev, L],
      by norm_num [f_e, Fin.sum_univ_two], fun _ => by norm_num [f_e], h_valid_w,
      fun k _ => ⟨by rw [h_rate k]; norm_num, by norm_num [f_e]⟩⟩
  · rw [isFeasibleP0_def]
    exact ⟨h_valid_θ, fun _ => by simp [ℓ_next, L],
      by norm_num [f_e, Fin.sum_univ_two], fun _ => by norm_num [f_e], h_valid_w,
      fun k _ => ⟨by rw [h_rate k]; norm_num, by norm_num [f_e]⟩⟩
  · have h_next_val :
        maxOverallLatency (1 / 2) 1 1 h_d G_bs h_r L c f_l ℓ_next f_e w θ = 5 := by
      rw [maxOverallLatency_def]
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro k _
        rw [h_rate k, overallLatency_def, localLatency_def, edgeLatency_def]
        norm_num [L, c, f_l, ℓ_next, f_e]
      · refine le_trans ?_ (Finset.le_sup' (f := fun k =>
          overallLatency (achievableRate (1 / 2) 1 1 h_d G_bs h_r θ w k)
            (L k) (c k) (f_l k) (f_e k) (ℓ_next k)) (Finset.mem_univ (0 : Fin 2)))
        rw [h_rate 0, overallLatency_def, localLatency_def, edgeLatency_def]
        norm_num [L, c, f_l, ℓ_next, f_e]
    intro ℓ' f_e' hfeas'
    rw [isFeasibleP0_def] at hfeas'
    rcases hfeas' with ⟨_, _, _, hfe'_nonneg, _, _⟩
    rw [h_next_val, maxOverallLatency_def]
    by_cases h0 : ℓ' 0 ≤ 2
    · refine le_trans ?_ (Finset.le_sup' (f := fun k =>
        overallLatency (achievableRate (1 / 2) 1 1 h_d G_bs h_r θ w k)
          (L k) (c k) (f_l k) (f_e' k) (ℓ' k)) (Finset.mem_univ (0 : Fin 2)))
      rw [overallLatency_def]
      refine le_max_of_le_left ?_
      rw [localLatency_def]
      have hcast : (ℓ' 0 : ℝ) ≤ 2 := by exact_mod_cast h0
      norm_num [L, c, f_l]
      linarith
    · push Not at h0
      have h0_ge : (3 : ℝ) ≤ ℓ' 0 := by exact_mod_cast h0
      refine le_trans ?_ (Finset.le_sup' (f := fun k =>
        overallLatency (achievableRate (1 / 2) 1 1 h_d G_bs h_r θ w k)
          (L k) (c k) (f_l k) (f_e' k) (ℓ' k)) (Finset.mem_univ (0 : Fin 2)))
      rw [h_rate 0, overallLatency_def]
      refine le_max_of_le_right ?_
      rw [edgeLatency_def]
      have h_proc_nonneg : 0 ≤ (ℓ' 0 : ℝ) * c 0 / f_e' 0 :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num [c])) (hfe'_nonneg 0)
      linarith
  · have h_next_le :
        maxOverallLatency (1 / 2) 1 1 h_d G_bs h_r L c f_l ℓ_next f_e w θ ≤ 5 := by
      rw [maxOverallLatency_def, Finset.sup'_le_iff]
      intro k _
      rw [h_rate k, overallLatency_def, localLatency_def, edgeLatency_def]
      norm_num [L, c, f_l, ℓ_next, f_e]
    have h_prev_ge :
        7 ≤ maxOverallLatency (1 / 2) 1 1 h_d G_bs h_r L c f_l ℓ_prev f_e w θ := by
      rw [maxOverallLatency_def]
      refine le_trans ?_ (Finset.le_sup' (f := fun k =>
        overallLatency (achievableRate (1 / 2) 1 1 h_d G_bs h_r θ w k)
          (L k) (c k) (f_l k) (f_e k) (ℓ_prev k)) (Finset.mem_univ (0 : Fin 2)))
      rw [h_rate 0, overallLatency_def, localLatency_def, edgeLatency_def]
      norm_num [L, c, f_l, ℓ_prev, f_e]
    linarith

/-- **Counterexample 3 (`main.tex` line 591, `Eq37`)**:
In Section IV, `main.tex` states the SNR upper bound
`P_t |w^H (h_d + G Θ h_r)|^2 / (σ^2 ‖w‖^2) ≤
 P_t |w^H h_d|^2 / (σ^2 ‖w‖^2) + P_t |w^H G Θ h_r|^2 / (σ^2 ‖w‖^2)`
without the cross-term `2 |w^H h_d| |w^H G Θ h_r|`. Whenever `w^H h_d = 1` and
`w^H G Θ h_r = 1` align constructively (`θ = 0`), the left-hand side equals `4`, whereas the
literal right-hand side equals `1 + 1 = 2 < 4`. -/
theorem counterexample_eq37_missing_cross_term :
    ∃ (P_t σ_sq : ℝ)
      (h_d : Fin 1 → Fin 1 → Fin 1 → ℂ)
      (G_bs : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ)
      (h_r : Fin 1 → Fin 1 → Fin 1 → ℂ)
      (θ : Fin 1 → Fin 1 → ℝ)
      (w : EuclideanSpace ℂ (Fin 1 × Fin 1)),
      0 < P_t ∧ 0 < σ_sq ∧ IsValidPhaseShifts θ ∧ ‖w‖ ^ 2 = 1 ∧ w ≠ 0 ∧
      ¬ (singleWdSinr P_t σ_sq h_d G_bs h_r θ w ≤
          P_t * ‖singleWdDirectTerm h_d w‖ ^ 2 / (σ_sq * ‖w‖ ^ 2) +
            P_t * ‖singleWdReflectedTerm G_bs h_r θ w‖ ^ 2 / (σ_sq * ‖w‖ ^ 2)) := by
  let h_d : Fin 1 → Fin 1 → Fin 1 → ℂ := fun _ _ _ => 1
  let G_bs : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => Matrix.of fun _ _ => 1
  let h_r : Fin 1 → Fin 1 → Fin 1 → ℂ := fun _ _ _ => 1
  let θ : Fin 1 → Fin 1 → ℝ := fun _ _ => 0
  let w : EuclideanSpace ℂ (Fin 1 × Fin 1) := WithLp.toLp 2 (fun _ => 1)
  have h_valid_θ : IsValidPhaseShifts θ := isValidPhaseShifts_zero
  have hw_norm_sq : ‖w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [w]
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0] at hw_norm_sq
    norm_num at hw_norm_sq
  have h_dir : singleWdDirectTerm h_d w = 1 := by
    rw [singleWdDirectTerm_def, EuclideanSpace.inner_eq_star_dotProduct]
    simp [w, h_d, dotProduct, Fintype.sum_prod_type]
  have h_ref : singleWdReflectedTerm G_bs h_r θ w = 1 := by
    rw [singleWdReflectedTerm_def]
    simp [singleWdReflectCoeff_def, w, G_bs, h_r, θ]
  refine ⟨1, 1, h_d, G_bs, h_r, θ, w, by norm_num, by norm_num,
    h_valid_θ, hw_norm_sq, hw_ne, ?_⟩
  rw [singleWdSinr_def, inner_effectiveChannel_eq_direct_add_reflected,
    h_dir, h_ref, hw_norm_sq]
  have h2 : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
  rw [h2, norm_one]
  norm_num

/-- **Counterexample 4 (`main.tex` line 492, `\mathcal{F}_k^{\mathrm{up}}` linear term)**:
In Eq. (29) (`main.tex` lines 487–495, line 492), the first-order Taylor expansion term
`-2 (C_{k,k}^H v^{(l-1)} + u_{k,k})^H (v - v^{(l-1)})` omits `\mathrm{Re}\{\cdot\}`. On
unit-modulus IRS phase vectors `v_0 = [1]` (`θ = 0`) and `v = [i]` (`θ = π/2`) with nonzero
channel `a = [1]`, `d = 0`, this complex inner product has strictly nonzero imaginary part, so
real inequality `≤ z` in `P3.9` requires taking `\mathrm{Re}\{\cdot\}`. -/
theorem counterexample_sca_nonreal_linear_term :
    ∃ (θ₀ θ : Fin 1 → Fin 1 → ℝ) (a : Fin 1 × Fin 1 → ℂ) (d : ℂ),
      IsValidPhaseShifts θ₀ ∧ IsValidPhaseShifts θ ∧
      (((star ((quadChannelMatrix a).conjTranspose.mulVec (irsPhaseVec θ₀) +
          linearCrossVec d a)) ⬝ᵥ (irsPhaseVec θ - irsPhaseVec θ₀)).im ≠ 0) := by
  let θ₀ : Fin 1 → Fin 1 → ℝ := fun _ _ => 0
  let θ : Fin 1 → Fin 1 → ℝ := fun _ _ => Real.pi / 2
  let a : Fin 1 × Fin 1 → ℂ := fun _ => 1
  have h_θ₀ : IsValidPhaseShifts θ₀ := isValidPhaseShifts_zero
  have h_θ : IsValidPhaseShifts θ := by
    rw [isValidPhaseShifts_def]
    intro _ _
    dsimp [θ]
    exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  refine ⟨θ₀, θ, a, 0, h_θ₀, h_θ, ?_⟩
  have hexp₀ : Complex.exp (Complex.I * ((θ₀ 0 0 : ℝ) : ℂ)) = 1 := by
    simp [θ₀]
  have hexp : Complex.exp (Complex.I * ((θ 0 0 : ℝ) : ℂ)) = Complex.I := by
    dsimp [θ]
    have harg : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ↑Real.pi / 2 * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, a,
    quadChannelMatrix_apply, linearCrossVec_apply, hexp₀, hexp]

/-- **Counterexample 5 (`main.tex` lines 357 & 369, `A^H e_k` vs `A e_k` in `P3.3`)**:
Defining `A_{j,k} = √P_t w_k^H h_j`, the literal Hermitian transpose product `A^H e_k` has `j`-th
entry `star (A_{k,j}) = √P_t h_k^H w_j` (swapping detector `w_k` with `w_j`), whereas the true
received signal vector in `P3.3` (`socpResidualVec`) has `j`-th entry `√P_t w_k^H h_j`
(`(A e_k)_j`). On a 2-WD system where `w_0` nulls `h_1` (`w_0^H h_1 = 0`) while `w_1^H h_0 = 1`,
`‖[A^H e_0; σ]‖^2 = 3 ≠ 2 = ‖[A e_0; σ]‖^2`. -/
theorem counterexample_socp_conjTranspose_A :
    ∃ (P_t σ : ℝ)
      (h_d : Fin 2 → Fin 1 → Fin 1 → ℂ)
      (G_bs : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ)
      (h_r : Fin 2 → Fin 1 → Fin 1 → ℂ)
      (θ : Fin 1 → Fin 1 → ℝ)
      (w : Fin 2 → EuclideanSpace ℂ (Fin 1 × Fin 1)),
      0 < P_t ∧ 0 < σ ∧ IsValidPhaseShifts θ ∧ IsValidMudMatrix w ∧
      let A : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.of fun j k =>
          (Real.sqrt P_t : ℂ) * ⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ j)⟫_ℂ
      let wrongVec : EuclideanSpace ℂ (Option (Fin 2)) :=
        WithLp.toLp 2 (fun o => Option.elim o (σ : ℂ) fun j =>
          (A.conjTranspose.mulVec (fun i => if i = 0 then 1 else 0)) j)
      ‖wrongVec‖ ^ 2 ≠ ‖socpResidualVec P_t σ h_d G_bs h_r θ w 0‖ ^ 2 := by
  let h_d : Fin 2 → Fin 1 → Fin 1 → ℂ := fun k _ _ => if k = 0 then 1 else 0
  let G_bs : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => 0
  let h_r : Fin 2 → Fin 1 → Fin 1 → ℂ := fun _ _ _ => 0
  let θ : Fin 1 → Fin 1 → ℝ := fun _ _ => 0
  let w : Fin 2 → EuclideanSpace ℂ (Fin 1 × Fin 1) := fun _ => WithLp.toLp 2 (fun _ => 1)
  have h_valid_θ : IsValidPhaseShifts θ := isValidPhaseShifts_zero
  have h_valid_w : IsValidMudMatrix w := by
    rw [isValidMudMatrix_def]
    intro k
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases k <;> simp [w]
  refine ⟨1, 1, h_d, G_bs, h_r, θ, w, by norm_num, by norm_num, h_valid_θ, h_valid_w, ?_⟩
  dsimp only
  rw [norm_sq_socpResidualVec (by norm_num), EuclideanSpace.norm_sq_eq, Fintype.sum_option,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec,
    Fintype.sum_prod_type, effectiveChannel_def, w, h_d, G_bs, h_r]

/-- **Counterexample 6 (`main.tex` line 389, missing `√P_t` factor in `u_{k,j}`)**:
In Eq. (21) (`main.tex` lines 385–389), `u_{k,j}` is written with `√P_t` instead of
`P_t = √P_t · √P_t`. On a 1-WD, 1-BS, 1-IRS system with `P_t = 4`, `h_d = 1`, `G = 1`, `h_r = 1`,
`w = 1`, `θ = 0`, `receivedSignalPower = 16`, whereas scaling `linearCrossVec` by
`√P_t / P_t = 1 / 2` yields `4 + 2 · 2 + 4 = 12 ≠ 16`. -/
theorem counterexample_linearCrossVec_missing_sqrt_pt :
    ∃ (P_t : ℝ)
      (h_d : Fin 1 → Fin 1 → Fin 1 → ℂ)
      (G_bs : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ)
      (h_r : Fin 1 → Fin 1 → Fin 1 → ℂ)
      (θ : Fin 1 → Fin 1 → ℝ)
      (w : Fin 1 → EuclideanSpace ℂ (Fin 1 × Fin 1)),
      0 < P_t ∧ IsValidPhaseShifts θ ∧ IsValidMudMatrix w ∧
      receivedSignalPower P_t h_d G_bs h_r θ w 0 0 ≠
        ((star (irsPhaseVec θ)) ⬝ᵥ
          ((quadChannelMatrix (steeringCrossVec P_t G_bs h_r w 0 0)).mulVec
            (irsPhaseVec θ))).re +
        2 * ((star (irsPhaseVec θ)) ⬝ᵥ
          (((Real.sqrt P_t / P_t : ℝ) : ℂ) •
            linearCrossVec (directChannelCoeff P_t h_d w 0 0)
              (steeringCrossVec P_t G_bs h_r w 0 0))).re +
        ‖directChannelCoeff P_t h_d w 0 0‖ ^ 2 := by
  let h_d : Fin 1 → Fin 1 → Fin 1 → ℂ := fun _ _ _ => 1
  let G_bs : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => Matrix.of fun _ _ => 1
  let h_r : Fin 1 → Fin 1 → Fin 1 → ℂ := fun _ _ _ => 1
  let θ : Fin 1 → Fin 1 → ℝ := fun _ _ => 0
  let w : Fin 1 → EuclideanSpace ℂ (Fin 1 × Fin 1) := fun _ => WithLp.toLp 2 (fun _ => 1)
  have h_valid_θ : IsValidPhaseShifts θ := isValidPhaseShifts_zero
  have h_valid_w : IsValidMudMatrix w := by
    rw [isValidMudMatrix_def]
    intro k
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases k
    simp [w]
  refine ⟨4, h_d, G_bs, h_r, θ, w, by norm_num, h_valid_θ, h_valid_w, ?_⟩
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h_lhs : receivedSignalPower 4 h_d G_bs h_r θ w 0 0 = 16 := by
    rw [receivedSignalPower_def, EuclideanSpace.inner_eq_star_dotProduct]
    simp [w, h_d, G_bs, h_r, θ, effectiveChannel_def,
      irsDiagMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    norm_num
  rw [h_lhs]
  simp [irsPhaseVec_def, quadChannelMatrix_apply, linearCrossVec_apply,
    steeringCrossVec_apply, directChannelCoeff_def, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Matrix.mulVec, Fintype.sum_prod_type, w, h_d, G_bs, h_r, θ, hsqrt4]
  norm_num

/-- **Counterexample 7 (`main.tex` line 587, `w* = √P_t (h_d + G Θ h_r) / σ` norm bound)**:
In Section IV (`OptN` / `P4.2`), the feasible set enforces `‖w‖^2 ≤ 1` (`main.tex` line 583), yet
line 587 sets `w* = √P_t (h_d + G Θ h_r) / σ` (`singleWdMrcPaperVec`), which has
`‖w*‖^2 = P_t ‖h‖^2 / σ^2`. Whenever `P_t ‖h‖^2 > σ^2` (e.g. `P_t = 4`, `σ = 1`, `‖h‖ = 1`),
`‖w*‖^2 = 4 > 1`, violating the unit-norm constraint of `OptN`. -/
theorem counterexample_singleWd_mrc_norm_gt_one :
    ∃ (P_t σ : ℝ)
      (h_d : Fin 1 → Fin 1 → Fin 1 → ℂ)
      (G_bs : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ)
      (h_r : Fin 1 → Fin 1 → Fin 1 → ℂ)
      (θ : Fin 1 → Fin 1 → ℝ),
      0 < P_t ∧ 0 < σ ∧ IsValidPhaseShifts θ ∧
      ¬ (‖singleWdMrcPaperVec P_t σ h_d G_bs h_r θ‖ ^ 2 ≤ 1) := by
  let h_d : Fin 1 → Fin 1 → Fin 1 → ℂ := fun _ _ _ => 1
  let G_bs : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => 0
  let h_r : Fin 1 → Fin 1 → Fin 1 → ℂ := fun _ _ _ => 0
  let θ : Fin 1 → Fin 1 → ℝ := fun _ _ => 0
  have h_valid_θ : IsValidPhaseShifts θ := isValidPhaseShifts_zero
  have h_ne : WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0) ≠ 0 := by
    intro h0
    have h00 := congr_fun (congrArg WithLp.ofLp h0) (0, 0)
    simp [effectiveChannel_def, h_d, G_bs, h_r] at h00
  have h_norm_h : ‖WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fintype.sum_prod_type, effectiveChannel_def, h_d, G_bs, h_r]
  refine ⟨4, 1, h_d, G_bs, h_r, θ, by norm_num, by norm_num, h_valid_θ, ?_⟩
  have h_iff := (singleWd_mrc_paper_formula_optimal (by norm_num : (0 : ℝ) < 4)
    (by norm_num : (0 : ℝ) < 1) h_d G_bs h_r θ h_ne).2.2
  rw [h_iff, h_norm_h]
  norm_num

/-- **Counterexample 8 (`main.tex` lines 357 & 368, missing `√P_t` on the LHS of `eq3`/`OptH`)**:
In `eq3` (`main.tex` line 357) and `OptH` (`P3.3`, line 368), the matrix entries of `A` include
`√P_t`, whereas the left-hand side omits `√P_t`. On a 1-WD, 1-BS, 1-IRS system with `B_bw = 1`,
`P_t = 4`, `σ = 1`, `ℓ = 1`, `c = 1`, `f_e = 1`, `t = 3/2`, `h_d = 1`, `G = 0`, `h_r = 0`, `θ = 0`,
`w = 1` satisfies both `P3.2` (`R = log_2 5 > 2`, so `D^e = 1 / log_2 5 + 1 < 3/2`) and the
repaired `P3.3`, yet **no** unit-norm, phase-aligned (`eq2`) vector `w'` satisfies the literal
`eq3`/`OptH` inequality without `√P_t` (since `4 r^2 + 1 > (4/3) r^2` for all `r ≥ 0`). -/
theorem counterexample_socp_missing_sqrt_pt :
    ∃ (B_bw P_t σ : ℝ)
      (h_d : Fin 1 → Fin 1 → Fin 1 → ℂ)
      (G_bs : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ)
      (h_r : Fin 1 → Fin 1 → Fin 1 → ℂ)
      (c : Fin 1 → ℝ) (ℓ : Fin 1 → ℕ) (f_e : Fin 1 → ℝ)
      (θ : Fin 1 → Fin 1 → ℝ)
      (w : Fin 1 → EuclideanSpace ℂ (Fin 1 × Fin 1)) (t : ℝ),
      0 < B_bw ∧ 0 < P_t ∧ 0 < σ ∧ (∀ k, 0 < c k) ∧ (∀ k, 0 < ℓ k) ∧ (∀ k, 0 < f_e k) ∧
      (∀ k, (ℓ k : ℝ) * c k / f_e k < t) ∧ IsValidPhaseShifts θ ∧
      IsFeasibleP3_2 B_bw P_t (σ ^ 2) h_d G_bs h_r c ℓ f_e θ t w ∧
      IsFeasibleP3_3 B_bw P_t σ h_d G_bs h_r c ℓ f_e θ t w ∧
      ¬ ∃ w' : Fin 1 → EuclideanSpace ℂ (Fin 1 × Fin 1),
        IsValidMudMatrix w' ∧
        (∀ k, 0 ≤ (⟪w' k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).re ∧
          (⟪w' k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).im = 0) ∧
        (∀ k, ‖socpResidualVec P_t σ h_d G_bs h_r θ w' k‖ ≤
          Real.sqrt (1 + 1 / ((2 : ℝ) ^ ((ℓ k : ℝ) /
              (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1)) *
            (⟪w' k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).re) := by
  let h_d : Fin 1 → Fin 1 → Fin 1 → ℂ := fun _ _ _ => 1
  let G_bs : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => 0
  let h_r : Fin 1 → Fin 1 → Fin 1 → ℂ := fun _ _ _ => 0
  let c : Fin 1 → ℝ := fun _ => 1
  let ℓ : Fin 1 → ℕ := fun _ => 1
  let f_e : Fin 1 → ℝ := fun _ => 1
  let θ : Fin 1 → Fin 1 → ℝ := fun _ _ => 0
  let w : Fin 1 → EuclideanSpace ℂ (Fin 1 × Fin 1) := fun _ => WithLp.toLp 2 (fun _ => 1)
  have h_valid_θ : IsValidPhaseShifts θ := isValidPhaseShifts_zero
  have h_valid_w : IsValidMudMatrix w := by
    rw [isValidMudMatrix_def]
    intro k
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases k
    simp [w]
  have h_inner : ⟪w 0, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0)⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [w, h_d, G_bs, h_r, effectiveChannel_def, dotProduct, Fintype.sum_prod_type]
  have h_sinr : sinr 4 (1 ^ 2) h_d G_bs h_r θ w 0 = 4 := by
    rw [sinr_def, receivedSignalPower_def, interferenceNoisePower_def, h_inner]
    simp
  have h_rate_gt_two : 2 < achievableRate 1 4 (1 ^ 2) h_d G_bs h_r θ w 0 := by
    rw [achievableRate_def, h_sinr, one_mul]
    have h4 : (2 : ℝ) = Real.logb 2 4 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [this, Real.logb_rpow (by norm_num) (by norm_num)]
    calc (2 : ℝ) = Real.logb 2 4 := h4
      _ < Real.logb 2 (1 + 4) := Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have h_p3_2 : IsFeasibleP3_2 1 4 (1 ^ 2) h_d G_bs h_r c ℓ f_e θ (3 / 2) w := by
    rw [isFeasibleP3_2_def]
    refine ⟨h_valid_w, fun k _ => ?_, fun k => ?_⟩
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      exact ⟨by linarith, by simp [f_e]⟩
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [edgeLatency_def]
      have hdiv : (1 : ℝ) / achievableRate 1 4 (1 ^ 2) h_d G_bs h_r θ w 0 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      dsimp [ℓ, c, f_e]
      norm_num at hdiv ⊢
      linarith
  have h_p3_3 : IsFeasibleP3_3 1 4 1 h_d G_bs h_r c ℓ f_e θ (3 / 2) w := by
    rw [isFeasibleP3_3_def]
    refine ⟨h_valid_w, fun k => ?_, fun k => ?_⟩
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      simp [h_inner]
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      have hnorm_sq : ‖socpResidualVec 4 1 h_d G_bs h_r θ w 0‖ ^ 2 = 5 := by
        rw [norm_sq_socpResidualVec (by norm_num)]
        simp [h_inner]
        norm_num
      have hsqrt_rhs :
          Real.sqrt 4 *
            Real.sqrt (1 + 1 / ((2 : ℝ) ^ ((ℓ 0 : ℝ) /
              (1 * ((3 / 2 : ℝ) - (ℓ 0 : ℝ) * c 0 / f_e 0))) - 1)) *
            (⟪w 0, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0)⟫_ℂ).re =
            Real.sqrt (16 / 3) := by
        rw [h_inner]
        have hcoeff :
            1 + 1 / ((2 : ℝ) ^ ((ℓ 0 : ℝ) /
              (1 * ((3 / 2 : ℝ) - (ℓ 0 : ℝ) * c 0 / f_e 0))) - 1) = 4 / 3 := by
          norm_num [ℓ, c, f_e]
        rw [hcoeff, Complex.one_re, mul_one, ← Real.sqrt_mul (by norm_num)]
        norm_num
      rw [hsqrt_rhs, ← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
      exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨1, 4, 1, h_d, G_bs, h_r, c, ℓ, f_e, θ, w, 3 / 2,
    by norm_num, by norm_num, by norm_num, fun _ => by simp [c], fun _ => by simp [ℓ],
    fun _ => by simp [f_e], fun _ => by norm_num [ℓ, c, f_e], h_valid_θ, h_p3_2, h_p3_3, ?_⟩
  rintro ⟨w', _, heq2, hprinted⟩
  have h0 := hprinted 0
  have hre_nonneg : 0 ≤ (⟪w' 0, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0)⟫_ℂ).re :=
    (heq2 0).1
  have him_zero : (⟪w' 0, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0)⟫_ℂ).im = 0 :=
    (heq2 0).2
  set z : ℂ := ⟪w' 0, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0)⟫_ℂ
  have hcoeff :
      1 + 1 / ((2 : ℝ) ^ ((ℓ 0 : ℝ) /
        (1 * ((3 / 2 : ℝ) - (ℓ 0 : ℝ) * c 0 / f_e 0))) - 1) = 4 / 3 := by
    norm_num [ℓ, c, f_e]
  rw [hcoeff] at h0
  have hsq : ‖socpResidualVec 4 1 h_d G_bs h_r θ w' 0‖ ^ 2 ≤ (Real.sqrt (4 / 3) * z.re) ^ 2 := by
    have hprod_nonneg : 0 ≤ Real.sqrt (4 / 3) * z.re :=
      mul_nonneg (Real.sqrt_nonneg _) hre_nonneg
    nlinarith [norm_nonneg (socpResidualVec 4 1 h_d G_bs h_r θ w' 0)]
  rw [norm_sq_socpResidualVec (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  have hz_norm_sq : ‖z‖ ^ 2 = z.re ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, him_zero]
    ring
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, z, hz_norm_sq] at hsq
  nlinarith [sq_nonneg z.re]

/-- **Counterexample 9 (`main.tex` lines 502 & 505, non-convexity of literal `P3.9`)**:
In Section III-B2 (`main.tex` line 505), the preprint states that `P3.9` has been transformed into
a convex problem while retaining the unit-modulus equality constraint `|v_n|^2 = 1` (`OptI2`, line
502). On a 1-WD, 1-BS, 1-IRS (`N = 1`) system satisfying all standing assumptions, both
`(v_1, z) = ([1], z)` and `(v_2, z) = ([-1], z)` are feasible for `P3.9` at large enough `z`, yet
their midpoint `((1/2) • v_1 + (1/2) • v_2, z) = ([0], z)` has `|0|^2 = 0 ≠ 1`, so the feasible
set of `P3.9` is not convex over `ℝ`. -/
theorem counterexample_p3_9_nonconvex_unit_modulus :
    ∃ (B_bw P_t σ_sq : ℝ)
      (h_d : Fin 1 → Fin 1 → Fin 1 → ℂ)
      (G_bs : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ)
      (h_r : Fin 1 → Fin 1 → Fin 1 → ℂ)
      (c : Fin 1 → ℝ) (ℓ : Fin 1 → ℕ) (f_e : Fin 1 → ℝ)
      (w : Fin 1 → EuclideanSpace ℂ (Fin 1 × Fin 1))
      (t : ℝ) (v₀ : Fin 1 × Fin 1 → ℂ),
      0 < B_bw ∧ 0 < P_t ∧ 0 < σ_sq ∧ (∀ k, 0 < c k) ∧ (∀ k, 0 < ℓ k) ∧ (∀ k, 0 < f_e k) ∧
      (∀ k, (ℓ k : ℝ) * c k / f_e k < t) ∧ IsValidMudMatrix w ∧ IsUnitModulusVec v₀ ∧
      ¬ Convex ℝ {p : (Fin 1 × Fin 1 → ℂ) × ℝ |
        IsFeasibleP3_9 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w t v₀ p.1 p.2} := by
  let h_d : Fin 1 → Fin 1 → Fin 1 → ℂ := fun _ _ _ => 1
  let G_bs : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => Matrix.of fun _ _ => 1
  let h_r : Fin 1 → Fin 1 → Fin 1 → ℂ := fun _ _ _ => 1
  let c : Fin 1 → ℝ := fun _ => 1
  let ℓ : Fin 1 → ℕ := fun _ => 1
  let f_e : Fin 1 → ℝ := fun _ => 1
  let w : Fin 1 → EuclideanSpace ℂ (Fin 1 × Fin 1) := fun _ => WithLp.toLp 2 (fun _ => 1)
  let v₁ : Fin 1 × Fin 1 → ℂ := fun _ => 1
  let v₂ : Fin 1 × Fin 1 → ℂ := fun _ => -1
  have h_valid_w : IsValidMudMatrix w := by
    rw [isValidMudMatrix_def]
    intro k
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases k
    simp [w]
  have hv₁ : IsUnitModulusVec v₁ := by
    rw [isUnitModulusVec_def]
    intro _
    simp [v₁]
  have hv₂ : IsUnitModulusVec v₂ := by
    rw [isUnitModulusVec_def]
    intro _
    simp [v₂]
  refine ⟨1, 1, 1, h_d, G_bs, h_r, c, ℓ, f_e, w, 2, v₁,
    by norm_num, by norm_num, by norm_num, fun _ => by simp [c], fun _ => by simp [ℓ],
    fun _ => by simp [f_e], fun _ => by norm_num [ℓ, c, f_e], h_valid_w, hv₁, ?_⟩
  intro hconv
  let z : ℝ := max (scaMajorizerFun 1 1 1 h_d G_bs h_r c ℓ f_e w v₁ 2 v₁ 0)
    (scaMajorizerFun 1 1 1 h_d G_bs h_r c ℓ f_e w v₂ 2 v₁ 0)
  have hmem₁ : (v₁, z) ∈ {p : (Fin 1 × Fin 1 → ℂ) × ℝ |
      IsFeasibleP3_9 1 1 1 h_d G_bs h_r c ℓ f_e w 2 v₁ p.1 p.2} := by
    rw [Set.mem_ofPred_eq, isFeasibleP3_9_def]
    refine ⟨hv₁, fun k => ?_⟩
    fin_cases k
    exact le_max_left _ _
  have hmem₂ : (v₂, z) ∈ {p : (Fin 1 × Fin 1 → ℂ) × ℝ |
      IsFeasibleP3_9 1 1 1 h_d G_bs h_r c ℓ f_e w 2 v₁ p.1 p.2} := by
    rw [Set.mem_ofPred_eq, isFeasibleP3_9_def]
    refine ⟨hv₂, fun k => ?_⟩
    fin_cases k
    exact le_max_right _ _
  have hmid := hconv hmem₁ hmem₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [Set.mem_ofPred_eq, isFeasibleP3_9_def] at hmid
  have hunit := (isUnitModulusVec_def _).mp hmid.1 (0, 0)
  simp [v₁, v₂] at hunit

/-- **Counterexample 10 (`main.tex` line 382, wrong subscript `h_{r,k}^H` in `a_{k,j}`)**:
Line 382 defines `a_{k,j} = √P_t diag(h_{r,k}^H) G^H w_k` (with subscript `k` instead of `j`) and
uses `C_{k,j} = a_{k,j} a_{k,j}^H` in Eq. (21) (`main.tex` lines 385–387). On a 2-WD, 1-BS, 1-IRS
system with `P_t = 1`, `h_d = 0`, `G = 1`, `h_{r,0} = 0`, `h_{r,1} = 1`, `w_k = 1`, `θ = 0`, the
true interference power `P_t |w_0^H h_1|^2 = 1`, whereas substituting `a_{0,0}` (using `h_{r,0}^H`)
into `C_{0,1}` yields `0 ≠ 1`. -/
theorem counterexample_steeringCrossVec_wrong_index :
    ∃ (P_t : ℝ)
      (h_d : Fin 2 → Fin 1 → Fin 1 → ℂ)
      (G_bs : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ)
      (h_r : Fin 2 → Fin 1 → Fin 1 → ℂ)
      (θ : Fin 1 → Fin 1 → ℝ)
      (w : Fin 2 → EuclideanSpace ℂ (Fin 1 × Fin 1)),
      0 < P_t ∧ IsValidPhaseShifts θ ∧ IsValidMudMatrix w ∧
      receivedSignalPower P_t h_d G_bs h_r θ w 0 1 ≠
        ((star (irsPhaseVec θ)) ⬝ᵥ
          ((quadChannelMatrix (steeringCrossVec P_t G_bs h_r w 0 0)).mulVec
            (irsPhaseVec θ))).re +
        2 * ((star (irsPhaseVec θ)) ⬝ᵥ
          (linearCrossVec (directChannelCoeff P_t h_d w 0 1)
            (steeringCrossVec P_t G_bs h_r w 0 1))).re +
        ‖directChannelCoeff P_t h_d w 0 1‖ ^ 2 := by
  let h_d : Fin 2 → Fin 1 → Fin 1 → ℂ := fun _ _ _ => 0
  let G_bs : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => Matrix.of fun _ _ => 1
  let h_r : Fin 2 → Fin 1 → Fin 1 → ℂ := fun k _ _ => if k = 1 then 1 else 0
  let θ : Fin 1 → Fin 1 → ℝ := fun _ _ => 0
  let w : Fin 2 → EuclideanSpace ℂ (Fin 1 × Fin 1) := fun _ => WithLp.toLp 2 (fun _ => 1)
  have h_valid_θ : IsValidPhaseShifts θ := isValidPhaseShifts_zero
  have h_valid_w : IsValidMudMatrix w := by
    rw [isValidMudMatrix_def]
    intro k
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases k <;> simp [w]
  refine ⟨1, h_d, G_bs, h_r, θ, w, by norm_num, h_valid_θ, h_valid_w, ?_⟩
  have h_lhs : receivedSignalPower 1 h_d G_bs h_r θ w 0 1 = 1 := by
    rw [receivedSignalPower_def, EuclideanSpace.inner_eq_star_dotProduct]
    simp [w, h_d, G_bs, h_r, θ, effectiveChannel_def,
      irsDiagMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [h_lhs]
  simp [irsPhaseVec_def, quadChannelMatrix_apply, linearCrossVec_apply,
    steeringCrossVec_apply, directChannelCoeff_def, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Matrix.mulVec, Fintype.sum_prod_type, w, h_d, G_bs, h_r, θ]

end ErrataCounterexamples

section IntendedDomainNonVacuity

/-- Concrete non-vacuity witness on a multi-WD (`K = 2`), multi-BS (`B = 2`, `M = 2`),
multi-element IRS (`I = 1`, `N = 2`) cell-free MEC system, proving that the feasible sets
`IsFeasibleP0`, `IsFeasibleP1`, `IsFeasibleP2_2`, `IsFeasibleP3_3`, and `IsFeasibleP3_9` are
jointly inhabited with positive SINR, positive achievable offloading rates, and positive
partial offloading volumes, and jointly satisfying the repaired SOCP equivalence and SCA
monotonicity hypotheses. -/
theorem intendedDomain_joint_nonvacuity :
    ∃ (B_bw P_t σ : ℝ)
      (h_d : Fin 2 → Fin 2 → Fin 2 → ℂ)
      (G_bs : Fin 2 → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (h_r : Fin 2 → Fin 1 → Fin 2 → ℂ)
      (L : Fin 2 → ℕ) (c f_l : Fin 2 → ℝ) (f_total_e : ℝ)
      (ℓ : Fin 2 → ℕ) (f_e : Fin 2 → ℝ)
      (w : Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2))
      (θ : Fin 1 → Fin 2 → ℝ) (t z : ℝ),
      0 < B_bw ∧ 0 < P_t ∧ 0 < σ ∧
      (∀ k, 0 < L k) ∧ (∀ k, 0 < ℓ k) ∧ (∀ k, 0 < c k) ∧ (∀ k, 0 < f_l k) ∧
      (∀ k, 0 < f_e k) ∧
      (∀ k, 0 < sinr P_t (σ ^ 2) h_d G_bs h_r θ w k) ∧
      (∀ k, 0 < achievableRate B_bw P_t (σ ^ 2) h_d G_bs h_r θ w k) ∧
      IsFeasibleP0 B_bw P_t (σ ^ 2) h_d G_bs h_r L f_total_e ℓ f_e w θ ∧
      IsFeasibleP1 B_bw P_t (σ ^ 2) h_d G_bs h_r L c f_l f_total_e ℓ f_e w θ t ∧
      IsFeasibleP2_2 (fun k => achievableRate B_bw P_t (σ ^ 2) h_d G_bs h_r θ w k)
        L c f_l f_total_e f_e t ∧
      IsFeasibleP3_3 B_bw P_t σ h_d G_bs h_r c ℓ f_e θ t w ∧
      IsFeasibleP3_2 B_bw P_t (σ ^ 2) h_d G_bs h_r c ℓ f_e θ t w ∧
      IsFeasibleP3_9 B_bw P_t (σ ^ 2) h_d G_bs h_r c ℓ f_e w t
        (irsPhaseVec θ) (irsPhaseVec θ) z := by
  let h_d : Fin 2 → Fin 2 → Fin 2 → ℂ :=
    fun k b m => if b = k ∧ m = 0 then 1 else 0
  let G_bs : Fin 2 → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun b _ => Matrix.of fun m n => if m = 1 ∧ n = b then 1 else 0
  let h_r : Fin 2 → Fin 1 → Fin 2 → ℂ :=
    fun k _ n => if n = k then 1 else 0
  let L : Fin 2 → ℕ := fun _ => 10
  let ℓ : Fin 2 → ℕ := fun _ => 2
  let c : Fin 2 → ℝ := fun _ => 1
  let f_l : Fin 2 → ℝ := fun _ => 1
  let f_e : Fin 2 → ℝ := fun _ => 2
  let w : Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2) :=
    fun k => WithLp.toLp 2 (fun bm => if bm.1 = k ∧ bm.2 = 0 then 1 else 0)
  let θ : Fin 1 → Fin 2 → ℝ := fun _ _ => 0
  have h_valid_θ : IsValidPhaseShifts θ := isValidPhaseShifts_zero
  have h_valid_w : IsValidMudMatrix w := isValidMudMatrix_stdBasis2
  have h_inner_same : ∀ k : Fin 2,
      ⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ = 1 := by
    intro k
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases k <;>
      simp [w, h_d, G_bs, h_r, θ, stackedEffectiveChannel_apply, effectiveChannel_def,
        irsDiagMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h_inner_diff : ∀ k j : Fin 2, j ≠ k →
      ⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ j)⟫_ℂ = 0 := by
    intro k j hjk
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases k <;> fin_cases j
    · exact absurd rfl hjk
    · simp [w, h_d, G_bs, h_r, θ, stackedEffectiveChannel_apply, effectiveChannel_def,
        irsDiagMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    · simp [w, h_d, G_bs, h_r, θ, stackedEffectiveChannel_apply, effectiveChannel_def,
        irsDiagMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    · exact absurd rfl hjk
  have h_sinr : ∀ k : Fin 2, sinr 1 (1 ^ 2) h_d G_bs h_r θ w k = 1 := by
    intro k
    have h_pow : receivedSignalPower 1 h_d G_bs h_r θ w k k = 1 := by
      rw [receivedSignalPower_def, h_inner_same k]
      norm_num
    have h_int : interferenceNoisePower 1 (1 ^ 2) h_d G_bs h_r θ w k = 1 := by
      rw [interferenceNoisePower_def]
      have h_erase : ∑ j ∈ Finset.univ.erase k, receivedSignalPower 1 h_d G_bs h_r θ w k j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [receivedSignalPower_def, h_inner_diff k j (Finset.ne_of_mem_erase hj)]
        norm_num
      rw [h_erase]
      norm_num
    rw [sinr_def, h_pow, h_int]
    norm_num
  have h_rate : ∀ k : Fin 2, achievableRate 1 1 (1 ^ 2) h_d G_bs h_r θ w k = 1 := by
    intro k
    rw [achievableRate_def, h_sinr k]
    have hlog : Real.logb 2 (1 + 1) = 1 := by norm_num
    rw [hlog, one_mul]
  have h_p0 : IsFeasibleP0 1 1 (1 ^ 2) h_d G_bs h_r L 4 ℓ f_e w θ := by
    rw [isFeasibleP0_def]
    exact ⟨h_valid_θ, fun _ => by simp [ℓ, L], by norm_num [f_e, Fin.sum_univ_two],
      fun _ => by norm_num [f_e], h_valid_w,
      fun k _ => ⟨by rw [h_rate k]; norm_num, by norm_num [f_e]⟩⟩
  have h_p3_3 : IsFeasibleP3_3 1 1 1 h_d G_bs h_r c ℓ f_e θ 10 w := by
    rw [isFeasibleP3_3_def]
    refine ⟨h_valid_w, fun k => ?_, fun k => ?_⟩
    · rw [h_inner_same k]; norm_num
    · have h_socp_sq : ‖socpResidualVec 1 1 h_d G_bs h_r θ w k‖ ^ 2 = 2 := by
        rw [norm_sq_socpResidualVec (by norm_num)]
        have h_sum : ∑ j : Fin 2,
            ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ j)⟫_ℂ‖ ^ 2 = 1 := by
          rw [Fin.sum_univ_two]
          rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
          · rw [h_inner_same 0, h_inner_diff 0 1 (by decide)]
            norm_num
          · rw [h_inner_diff 1 0 (by decide), h_inner_same 1]
            norm_num
        rw [h_sum]
        norm_num
      have h_socp_norm : ‖socpResidualVec 1 1 h_d G_bs h_r θ w k‖ = Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), h_socp_sq]
      rw [h_inner_same k, h_socp_norm]
      simp only [Complex.one_re, mul_one, Real.sqrt_one, one_mul]
      dsimp [ℓ, c, f_e]
      have h_pow_lt : (2 : ℝ) ^ ((2 : ℝ) / (10 - (2 : ℝ) * 1 / 2)) - 1 ≤ 1 := by
        have h_exp : (2 : ℝ) / (10 - (2 : ℝ) * 1 / 2) ≤ 1 := by norm_num
        have h_rpow : (2 : ℝ) ^ ((2 : ℝ) / (10 - (2 : ℝ) * 1 / 2)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h_exp
        rw [Real.rpow_one] at h_rpow
        linarith
      have h_pos : 0 < (2 : ℝ) ^ ((2 : ℝ) / (10 - (2 : ℝ) * 1 / 2)) - 1 := by
        have h_exp : (0 : ℝ) < (2 : ℝ) / (10 - (2 : ℝ) * 1 / 2) := by norm_num
        have h_rpow : (1 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / (10 - (2 : ℝ) * 1 / 2)) :=
          Real.one_lt_rpow (by norm_num) h_exp
        linarith
      have h_ge_two : 2 ≤ 1 + 1 / ((2 : ℝ) ^ ((2 : ℝ) / (10 - (2 : ℝ) * 1 / 2)) - 1) := by
        have h1 : 1 ≤ 1 / ((2 : ℝ) ^ ((2 : ℝ) / (10 - (2 : ℝ) * 1 / 2)) - 1) :=
          one_le_div h_pos |>.mpr h_pow_lt
        linarith
      exact Real.sqrt_le_sqrt h_ge_two
  have h_p3_2 : IsFeasibleP3_2 1 1 (1 ^ 2) h_d G_bs h_r c ℓ f_e θ 10 w :=
    isFeasibleP3_3_imp_p3_2 (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≠ 0) h_d G_bs h_r c ℓ f_e θ
      (fun _ => by simp [ℓ]) (fun _ => by simp [f_e])
      (fun _ => by norm_num [ℓ, c, f_e]) h_p3_3
  let z0 := Finset.sup' Finset.univ Finset.univ_nonempty
    (fun k => scaAuxFun 1 1 (1 ^ 2) h_d G_bs h_r c ℓ f_e w (irsPhaseVec θ) 10 k)
  refine ⟨1, 1, 1, h_d, G_bs, h_r, L, c, f_l, 4, ℓ, f_e, w, θ, 10, z0,
    by norm_num, by norm_num, by norm_num,
    fun _ => by simp [L], fun _ => by simp [ℓ], fun _ => by simp [c], fun _ => by simp [f_l],
    fun _ => by simp [f_e],
    fun k => by rw [h_sinr k]; norm_num,
    fun k => by rw [h_rate k]; norm_num,
    h_p0, ?_, ?_, h_p3_3, h_p3_2, ?_⟩
  · rw [isFeasibleP1_def]
    refine ⟨h_p0, fun k => ?_⟩
    rw [h_rate k, overallLatency_def, localLatency_def, edgeLatency_def]
    norm_num [L, ℓ, c, f_l, f_e]
  · rw [isFeasibleP2_2_def]
    refine ⟨fun k => ?_, by norm_num [f_e, Fin.sum_univ_two], fun _ => by norm_num [f_e]⟩
    rw [h_rate k]
    norm_num [L, c, f_l, f_e]
  · exact p3_9_feasible_exists 1 1 (1 ^ 2) h_d G_bs h_r c ℓ f_e w 10
      (isUnitModulusVec_irsPhaseVec θ)

/-- Concrete non-vacuity witness on a multi-WD (`K = 2`), multi-BS (`B = 2`, `M = 2`),
multi-element IRS (`I = 1`, `N = 2`) system instantiating the hypotheses and conclusions of
Proposition 1 (`proposition1_integer_offloading_optimal`), Proposition 2
(`proposition2_alg2_monotone`), Algorithm 3 (`alg3_sca_monotone`), Algorithm 4
(`alg4_objective_converges`), and the single-WD BCD update (`singleWd_bcd_snr_monotone`) with
strictly positive transmission rates, positive offloading volumes, and positive edge CPU
allocations. -/
theorem intendedDomain_algorithms_nonvacuity :
    ∃ (B_bw P_t σ : ℝ)
      (h_d : Fin 2 → Fin 2 → Fin 2 → ℂ)
      (G_bs : Fin 2 → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (h_r : Fin 2 → Fin 1 → Fin 2 → ℂ)
      (L : Fin 2 → ℕ) (c f_l : Fin 2 → ℝ) (f_total_e : ℝ)
      (ℓ : Fin 2 → ℕ) (f_e : Fin 2 → ℝ)
      (w : Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2))
      (θ : Fin 1 → Fin 2 → ℝ),
      0 < B_bw ∧ 0 < P_t ∧ 0 < σ ∧
      (∀ k, 0 < ℓ k) ∧ (∀ k, 0 < f_e k) ∧
      (∀ k, 0 < achievableRate B_bw P_t (σ ^ 2) h_d G_bs h_r θ w k) ∧
      IsFeasibleP0 B_bw P_t (σ ^ 2) h_d G_bs h_r L f_total_e ℓ f_e w θ ∧
      (∀ k, ∀ m : ℕ, m ≤ L k →
        let ℓ_star := optimalContinuousOffloading (L k) (c k)
          (achievableRate B_bw P_t (σ ^ 2) h_d G_bs h_r θ w k) (f_l k) (f_e k)
        min (overallLatency (achievableRate B_bw P_t (σ ^ 2) h_d G_bs h_r θ w k)
              (L k) (c k) (f_l k) (f_e k) (Nat.floor ℓ_star))
            (overallLatency (achievableRate B_bw P_t (σ ^ 2) h_d G_bs h_r θ w k)
              (L k) (c k) (f_l k) (f_e k) (Nat.ceil ℓ_star)) ≤
          overallLatency (achievableRate B_bw P_t (σ ^ 2) h_d G_bs h_r θ w k)
            (L k) (c k) (f_l k) (f_e k) m) ∧
      maxEdgeLatency B_bw P_t (σ ^ 2) h_d G_bs h_r c ℓ f_e w θ ≤
        maxEdgeLatency B_bw P_t (σ ^ 2) h_d G_bs h_r c ℓ f_e w θ ∧
      Filter.Tendsto
        (fun _ : ℕ => maxEdgeLatency B_bw P_t (σ ^ 2) h_d G_bs h_r c ℓ f_e w θ)
        Filter.atTop
        (nhds (⨅ _ : ℕ, maxEdgeLatency B_bw P_t (σ ^ 2) h_d G_bs h_r c ℓ f_e w θ)) ∧
      Filter.Tendsto
        (fun _ : ℕ => maxOverallLatency B_bw P_t (σ ^ 2) h_d G_bs h_r L c f_l ℓ f_e w θ)
        Filter.atTop
        (nhds (⨅ _ : ℕ, maxOverallLatency B_bw P_t (σ ^ 2) h_d G_bs h_r L c f_l ℓ f_e w θ)) ∧
      singleWdSinr P_t (σ ^ 2) (fun _ => h_d 0) G_bs (fun _ => h_r 0) θ (w 0) ≤
        singleWdSinr P_t (σ ^ 2) (fun _ => h_d 0) G_bs (fun _ => h_r 0)
          (singleWdOptimalPhase (fun _ => h_d 0) G_bs (fun _ => h_r 0)
            (if WithLp.toLp 2 (stackedEffectiveChannel (fun _ => h_d 0) G_bs
              (fun _ => h_r 0) θ (0 : Fin 1)) = 0 then w 0
             else singleWdMrcUnitVec (fun _ => h_d 0) G_bs (fun _ => h_r 0) θ))
          (if WithLp.toLp 2 (stackedEffectiveChannel (fun _ => h_d 0) G_bs
            (fun _ => h_r 0) θ (0 : Fin 1)) = 0 then w 0
           else singleWdMrcUnitVec (fun _ => h_d 0) G_bs (fun _ => h_r 0) θ) := by
  let h_d : Fin 2 → Fin 2 → Fin 2 → ℂ :=
    fun k b m => if b = k ∧ m = 0 then 1 else 0
  let G_bs : Fin 2 → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ => 0
  let h_r : Fin 2 → Fin 1 → Fin 2 → ℂ := fun _ _ _ => 0
  let L : Fin 2 → ℕ := fun _ => 6
  let ℓ : Fin 2 → ℕ := fun _ => 3
  let c : Fin 2 → ℝ := fun _ => 1
  let f_l : Fin 2 → ℝ := fun _ => 1
  let f_e : Fin 2 → ℝ := fun _ => 3
  let w : Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2) :=
    fun k => WithLp.toLp 2 (fun bm => if bm.1 = k ∧ bm.2 = 0 then 1 else 0)
  let θ : Fin 1 → Fin 2 → ℝ := fun _ _ => 0
  have h_valid_θ : IsValidPhaseShifts θ := isValidPhaseShifts_zero
  have h_valid_w : IsValidMudMatrix w := isValidMudMatrix_stdBasis2
  have h_rate_le_one : ∀ θ' w' k, IsValidMudMatrix w' →
      achievableRate 1 1 (1 ^ 2) h_d G_bs h_r θ' w' k ≤ 1 := by
    intro θ' w' k hw'
    have hw'_norm : ‖w' k‖ ≤ 1 := by
      have hsq := (isValidMudMatrix_def w').mp hw' k
      nlinarith [norm_nonneg (w' k)]
    have hh_norm : ‖WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ' k)‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ' k)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        fin_cases k <;>
          simp [h_d, G_bs, h_r, stackedEffectiveChannel_apply, effectiveChannel_def,
            Fintype.sum_prod_type, Fin.sum_univ_two]
      nlinarith [norm_nonneg (WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ' k))]
    have h_cs := norm_inner_le_norm (𝕜 := ℂ) (w' k)
      (WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ' k))
    rw [hh_norm, mul_one] at h_cs
    have h_pow_le : receivedSignalPower 1 h_d G_bs h_r θ' w' k k ≤ 1 := by
      rw [receivedSignalPower_def, one_mul]
      nlinarith [norm_nonneg ⟪w' k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ' k)⟫_ℂ]
    have h_int_ge : 1 ≤ interferenceNoisePower 1 (1 ^ 2) h_d G_bs h_r θ' w' k := by
      rw [interferenceNoisePower_def]
      have hsum_nonneg :
          0 ≤ ∑ j ∈ Finset.univ.erase k, receivedSignalPower 1 h_d G_bs h_r θ' w' k j :=
        Finset.sum_nonneg fun j _ => receivedSignalPower_nonneg (by norm_num) h_d G_bs h_r θ' w' k j
      linarith
    have h_sinr_le : sinr 1 (1 ^ 2) h_d G_bs h_r θ' w' k ≤ 1 := by
      rw [sinr_def]
      exact (div_le_one (by linarith)).mpr (h_pow_le.trans h_int_ge)
    rw [achievableRate_def, one_mul]
    have h_sinr_nonneg := sinr_nonneg (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 1 ^ 2) h_d G_bs h_r θ' w' k
    calc Real.logb 2 (1 + sinr 1 (1 ^ 2) h_d G_bs h_r θ' w' k)
        ≤ Real.logb 2 (1 + 1) := by
          by_cases hlt : sinr 1 (1 ^ 2) h_d G_bs h_r θ' w' k < 1
          · exact (Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)).le
          · have heq : sinr 1 (1 ^ 2) h_d G_bs h_r θ' w' k = 1 :=
              le_antisymm h_sinr_le (by linarith)
            rw [heq]
      _ = 1 := by norm_num
  have h_rate_eq : ∀ k : Fin 2, achievableRate 1 1 (1 ^ 2) h_d G_bs h_r θ w k = 1 := by
    intro k
    have h_pow : receivedSignalPower 1 h_d G_bs h_r θ w k k = 1 := by
      rw [receivedSignalPower_def, EuclideanSpace.inner_eq_star_dotProduct]
      fin_cases k <;>
        simp [w, h_d, G_bs, h_r, stackedEffectiveChannel_apply, effectiveChannel_def,
          dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    have h_int : interferenceNoisePower 1 (1 ^ 2) h_d G_bs h_r θ w k = 1 := by
      rw [interferenceNoisePower_def]
      fin_cases k <;>
        simp [receivedSignalPower_def, EuclideanSpace.inner_eq_star_dotProduct,
          w, h_d, G_bs, h_r, stackedEffectiveChannel_apply, effectiveChannel_def,
          dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [achievableRate_def, sinr_def, h_pow, h_int]
    norm_num
  have h_edge_val : maxEdgeLatency 1 1 (1 ^ 2) h_d G_bs h_r c ℓ f_e w θ = 4 := by
    rw [maxEdgeLatency_def]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro k _
      rw [h_rate_eq k, edgeLatency_def]
      norm_num [ℓ, c, f_e]
    · refine le_trans ?_ (Finset.le_sup' (f := fun k =>
        edgeLatency (achievableRate 1 1 (1 ^ 2) h_d G_bs h_r θ w k) (c k) (f_e k) (ℓ k))
        (Finset.mem_univ (0 : Fin 2)))
      rw [h_rate_eq 0, edgeLatency_def]
      norm_num [ℓ, c, f_e]
  have h_overall_val : maxOverallLatency 1 1 (1 ^ 2) h_d G_bs h_r L c f_l ℓ f_e w θ = 4 := by
    rw [maxOverallLatency_def]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro k _
      rw [h_rate_eq k, overallLatency_def, localLatency_def, edgeLatency_def]
      norm_num [L, ℓ, c, f_l, f_e]
    · refine le_trans ?_ (Finset.le_sup' (f := fun k =>
        overallLatency (achievableRate 1 1 (1 ^ 2) h_d G_bs h_r θ w k)
          (L k) (c k) (f_l k) (f_e k) (ℓ k))
        (Finset.mem_univ (0 : Fin 2)))
      rw [h_rate_eq 0, overallLatency_def, localLatency_def, edgeLatency_def]
      norm_num [L, ℓ, c, f_l, f_e]
  have h_p3 : IsFeasibleP3 1 1 (1 ^ 2) h_d G_bs h_r c ℓ f_e w θ
      (maxEdgeLatency 1 1 (1 ^ 2) h_d G_bs h_r c ℓ f_e w θ) := by
    rw [isFeasibleP3_def]
    refine ⟨h_valid_θ, h_valid_w, fun k _ => ⟨by rw [h_rate_eq k]; norm_num, by simp [f_e]⟩, ?_⟩
    exact (maxEdgeLatency_le_iff ..).mp le_rfl
  have h_theta_opt : ∀ θ',
      IsFeasibleP3 1 1 (1 ^ 2) h_d G_bs h_r c ℓ f_e w θ'
        (maxEdgeLatency 1 1 (1 ^ 2) h_d G_bs h_r c ℓ f_e w θ') →
      maxEdgeLatency 1 1 (1 ^ 2) h_d G_bs h_r c ℓ f_e w θ ≤
        maxEdgeLatency 1 1 (1 ^ 2) h_d G_bs h_r c ℓ f_e w θ' := by
    intro θ' hθ'
    rw [h_edge_val, maxEdgeLatency_def]
    have hk := ((isFeasibleP3_def ..).mp hθ').2.2.1 0 (by simp [ℓ])
    have hle1 := h_rate_le_one θ' w 0 h_valid_w
    refine le_trans ?_ (Finset.le_sup' (f := fun k =>
      edgeLatency (achievableRate 1 1 (1 ^ 2) h_d G_bs h_r θ' w k) (c k) (f_e k) (ℓ k))
      (Finset.mem_univ (0 : Fin 2)))
    rw [edgeLatency_def]
    have hdiv : (3 : ℝ) ≤ (ℓ 0 : ℝ) / achievableRate 1 1 (1 ^ 2) h_d G_bs h_r θ' w 0 := by
      rw [le_div_iff₀ hk.1]
      dsimp [ℓ]
      linarith
    have hproc : (ℓ 0 : ℝ) * c 0 / f_e 0 = 1 := by norm_num [ℓ, c, f_e]
    linarith
  have h_w_opt : ∀ w',
      IsFeasibleP3_1 1 1 (1 ^ 2) h_d G_bs h_r c ℓ f_e θ w'
        (maxEdgeLatency 1 1 (1 ^ 2) h_d G_bs h_r c ℓ f_e w' θ) →
      maxEdgeLatency 1 1 (1 ^ 2) h_d G_bs h_r c ℓ f_e w θ ≤
        maxEdgeLatency 1 1 (1 ^ 2) h_d G_bs h_r c ℓ f_e w' θ := by
    intro w' hw'
    rw [h_edge_val, maxEdgeLatency_def]
    rcases (isFeasibleP3_1_def ..).mp hw' with ⟨hw'_valid, hw'_pos, _⟩
    have hk := hw'_pos 0 (by simp [ℓ])
    have hle1 := h_rate_le_one θ w' 0 hw'_valid
    refine le_trans ?_ (Finset.le_sup' (f := fun k =>
      edgeLatency (achievableRate 1 1 (1 ^ 2) h_d G_bs h_r θ w' k) (c k) (f_e k) (ℓ k))
      (Finset.mem_univ (0 : Fin 2)))
    rw [edgeLatency_def]
    have hdiv : (3 : ℝ) ≤ (ℓ 0 : ℝ) / achievableRate 1 1 (1 ^ 2) h_d G_bs h_r θ w' 0 := by
      rw [le_div_iff₀ hk.1]
      dsimp [ℓ]
      linarith
    have hproc : (ℓ 0 : ℝ) * c 0 / f_e 0 = 1 := by norm_num [ℓ, c, f_e]
    linarith
  have h_prop2_conv := proposition2_alg2_seq_converges (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 ^ 2) h_d G_bs h_r ℓ
    (fun _ => by simp [c]) (fun _ => by simp [f_e])
    (fun _ => w) (fun _ => θ) (fun _ => h_p3) (fun _ => h_p3)
    (fun _ => h_theta_opt) (fun _ => h_w_opt)
  have h_alg3 := alg3_sca_monotone (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 ^ 2) h_d G_bs h_r c ℓ f_e h_p3
    (fun _ => by simp [ℓ]) (fun _ => by simp [f_e])
    (fun _ => by rw [h_edge_val]; norm_num [ℓ, c, f_e])
    (p3_9_feasible_exists 1 1 (1 ^ 2) h_d G_bs h_r c ℓ f_e w
      (maxEdgeLatency 1 1 (1 ^ 2) h_d G_bs h_r c ℓ f_e w θ) (isUnitModulusVec_irsPhaseVec θ))
    le_rfl h_w_opt
  have h_p0 : IsFeasibleP0 1 1 (1 ^ 2) h_d G_bs h_r L 6 ℓ f_e w θ := by
    rw [isFeasibleP0_def]
    exact ⟨h_valid_θ, fun _ => by simp [ℓ, L], by norm_num [f_e, Fin.sum_univ_two],
      fun _ => by norm_num [f_e], h_valid_w,
      fun k _ => ⟨by rw [h_rate_eq k]; norm_num, by norm_num [f_e]⟩⟩
  have h_step2_opt : ∀ ℓ' f_e',
      IsFeasibleP0 1 1 (1 ^ 2) h_d G_bs h_r L 6 ℓ' f_e' w θ →
      maxOverallLatency 1 1 (1 ^ 2) h_d G_bs h_r L c f_l ℓ f_e w θ ≤
        maxOverallLatency 1 1 (1 ^ 2) h_d G_bs h_r L c f_l ℓ' f_e' w θ := by
    intro ℓ' f_e' hfeas'
    rw [isFeasibleP0_def] at hfeas'
    rcases hfeas' with ⟨_, _, hsum_fe, hfe_nonneg, _, hpos'⟩
    rw [h_overall_val, maxOverallLatency_def]
    have hmin_fe : f_e' 0 ≤ 3 ∨ f_e' 1 ≤ 3 := by
      rw [Fin.sum_univ_two] at hsum_fe
      by_contra hnot
      push Not at hnot
      linarith
    rcases hmin_fe with hfe0 | hfe1
    · by_cases hℓ0 : ℓ' 0 ≤ 2
      · refine le_trans ?_ (Finset.le_sup' (f := fun k =>
          overallLatency (achievableRate 1 1 (1 ^ 2) h_d G_bs h_r θ w k)
            (L k) (c k) (f_l k) (f_e' k) (ℓ' k)) (Finset.mem_univ (0 : Fin 2)))
        rw [overallLatency_def]
        refine le_max_of_le_left ?_
        rw [localLatency_def]
        have hcast : (ℓ' 0 : ℝ) ≤ 2 := by exact_mod_cast hℓ0
        norm_num [L, c, f_l]
        linarith
      · push Not at hℓ0
        have hℓ0_pos : 0 < ℓ' 0 := by omega
        have hℓ0_ge : (3 : ℝ) ≤ ℓ' 0 := by exact_mod_cast hℓ0
        have hfe0_pos := (hpos' 0 hℓ0_pos).2
        refine le_trans ?_ (Finset.le_sup' (f := fun k =>
          overallLatency (achievableRate 1 1 (1 ^ 2) h_d G_bs h_r θ w k)
            (L k) (c k) (f_l k) (f_e' k) (ℓ' k)) (Finset.mem_univ (0 : Fin 2)))
        rw [h_rate_eq 0, overallLatency_def]
        refine le_max_of_le_right ?_
        rw [edgeLatency_def]
        have hproc : 1 ≤ (ℓ' 0 : ℝ) * c 0 / f_e' 0 := by
          rw [one_le_div hfe0_pos]
          dsimp [c]
          linarith
        linarith
    · by_cases hℓ1 : ℓ' 1 ≤ 2
      · refine le_trans ?_ (Finset.le_sup' (f := fun k =>
          overallLatency (achievableRate 1 1 (1 ^ 2) h_d G_bs h_r θ w k)
            (L k) (c k) (f_l k) (f_e' k) (ℓ' k)) (Finset.mem_univ (1 : Fin 2)))
        rw [overallLatency_def]
        refine le_max_of_le_left ?_
        rw [localLatency_def]
        have hcast : (ℓ' 1 : ℝ) ≤ 2 := by exact_mod_cast hℓ1
        norm_num [L, c, f_l]
        linarith
      · push Not at hℓ1
        have hℓ1_pos : 0 < ℓ' 1 := by omega
        have hℓ1_ge : (3 : ℝ) ≤ ℓ' 1 := by exact_mod_cast hℓ1
        have hfe1_pos := (hpos' 1 hℓ1_pos).2
        refine le_trans ?_ (Finset.le_sup' (f := fun k =>
          overallLatency (achievableRate 1 1 (1 ^ 2) h_d G_bs h_r θ w k)
            (L k) (c k) (f_l k) (f_e' k) (ℓ' k)) (Finset.mem_univ (1 : Fin 2)))
        rw [h_rate_eq 1, overallLatency_def]
        refine le_max_of_le_right ?_
        rw [edgeLatency_def]
        have hproc : 1 ≤ (ℓ' 1 : ℝ) * c 1 / f_e' 1 := by
          rw [one_le_div hfe1_pos]
          dsimp [c]
          linarith
        linarith
  have h_alg4 := alg4_objective_converges h_d G_bs h_r L 6
    (fun _ => by simp [c]) (fun _ => by simp [f_l])
    (fun _ => ℓ) (fun _ => f_e) (fun _ => w) (fun _ => θ)
    (fun _ => h_p0) (fun _ => h_step2_opt) (fun _ => h_alg3)
  have hw0_ne : w 0 ≠ 0 := by
    intro h0
    have h00 := congr_fun (congrArg WithLp.ofLp h0) (0, 0)
    simp [w] at h00
  have h_swd := (singleWd_bcd_snr_monotone (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 1 ^ 2) (fun _ => h_d 0) G_bs (fun _ => h_r 0) θ hw0_ne).2.2
  refine ⟨1, 1, 1, h_d, G_bs, h_r, L, c, f_l, 6, ℓ, f_e, w, θ,
    by norm_num, by norm_num, by norm_num,
    fun _ => by simp [ℓ], fun _ => by simp [f_e],
    fun k => by rw [h_rate_eq k]; norm_num, h_p0,
    fun k m hm => (proposition1_integer_offloading_optimal
      (by simp [c]) (by rw [h_rate_eq k]; norm_num) (by simp [f_l]) (by simp [f_e])).2.2 m hm,
    h_alg3, h_prop2_conv, h_alg4, h_swd⟩

end IntendedDomainNonVacuity

end Papers.arxiv_2206_04205
