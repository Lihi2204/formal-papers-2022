module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Dolhare, Vivek Borkar, "A
   Concentration Bound for Distributed Stochastic Approximation", arXiv:2210.04253 (v1),
   https://arxiv.org/abs/2210.04253. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.Pseudotrajectory
public import Papers.arxiv_2210_04253.AlgorithmAndPrelims
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Probability.MarkovChain.FiniteMixing

/-!
# Counterexamples to Literal Discrepancies in `arXiv:2210.04253v1`

Self-contained mathematical counterexamples documenting the four statement-discrepancy families
identified during the formalization of Dolhare–Borkar, *A Concentration Bound for Distributed
Stochastic Approximation* (`arXiv:2210.04253v1`, `Allerton-paper.tex`):

1. **Periodic gossip matrices and `H - 1` non-strictness** (`Allerton-paper.tex`, Section 2,
   lines 80–108, `\eqref{Lia}`, Lemma `\ref{contraction}`):
   - `swapMatrix_irreducible_not_schurStable_and_no_posDef_stein`: the `2 × 2` swap matrix is
     row-stochastic and irreducible, yet `Q = P - Π` is not Schur stable and admits no solution to
     `Qᵀ * H * Q - H = -1`.
   - `not_posDef_lyapunovH_sub_one`: for every primitive row-stochastic matrix `P`, the difference
     `lyapunovH hStoch hPrim - 1` fails to be positive definite since `(H - 1) *ᵥ 1 = 0`.
2. **Uniform step-count growth vs. Robbins–Monro step sizes** (`Allerton-paper.tex`, Section 2,
   lines 131–141, `\eqref{stepbdd}`):
   - `no_uniform_horizon_step_bound_of_robbinsMonro`: no Robbins–Monro step-size sequence can
     advance `stepClock a` by `T > 0` within `m - n ≤ C * T` steps uniformly for all `n : ℕ`.
3. **Initial consensus error omission and `‖·‖_F` vs. `‖·‖_H` mismatch** (`Allerton-paper.tex`,
   Lemma `\ref{bound-lemma}`, lines 166, 175–180, 255–265, 291, 314):
   - `counterexample_literal_lemma2_omits_consensus_error`: for the primitive lazy gossip matrix
     `P = ![![3/4, 1/4], ![1/4, 3/4]]` (`gossipResidual P ≠ 0`), harmonic Robbins–Monro step sizes
     `a n = 1 / (n + 1)`, zero drift, zero martingale noise, and the genuine all-time bounded
     trajectory `X n = (2 : ℝ) ^ n₀ • (P ^ n * X₀)` satisfying `IsDistributedSA P a 0 X 0` for
     every `n : ℕ`, the continuous-time tracking error at `t = stepClock a n₀` equals `√(8/3)` for
     all `n₀`, strictly exceeding `K_n^* + K_T * max_l ‖noiseConv‖_H` for every deterministic
     sequence `K_n^* → 0`.
   - `exists_primitive_stochastic_frobenius_lt_matHNorm`: for `![![3/4, 1/4], ![1/4, 3/4]]`, a
     zero-consensus-mean vector `G` satisfies `‖G‖ < matHNorm (lyapunovH hStoch hPrim) G`
     (`√2 < √(8/3)`).
4. **Non-contractive `ℓ²` norm of stochastic matrices and trapping time `τ`**
   (`Allerton-paper.tex`, Section 4, lines 312, 348–355):
   - `exists_primitive_stochastic_mulVec_l2_norm_gt`: a primitive row-stochastic `2 × 2` matrix
     `P` and vector `x` with `‖WithLp.toLp 2 x‖ < ‖WithLp.toLp 2 (P *ᵥ x)‖` (`1 < √(81/50)`).
   - `counterexample_literal_trapping_time_tau`: admissible Lyapunov/ODE horizon parameters where
     `3 * T * (supV - ε) / Δ < T1_sub_T0` (and `3 * (supV - ε) / Δ * (T + 1) < T1_sub_T0`), so
     zero complete `[T₀, T₁]` blocks fit inside `[T₀, T₀ + τ_lit]`, while the repaired horizon
     `(3 * (supV - ε) / Δ + 1) * T` covers at least `[T₀, T₀ + T]`.

## Main declarations

* `swapMatrix_irreducible_not_schurStable_and_no_posDef_stein`
* `not_posDef_lyapunovH_sub_one`
* `no_uniform_horizon_step_bound_of_robbinsMonro`
* `counterexample_literal_lemma2_omits_consensus_error`
* `exists_primitive_stochastic_frobenius_lt_matHNorm`
* `exists_primitive_stochastic_mulVec_l2_norm_gt`
* `counterexample_literal_trapping_time_tau`

## Source correspondence

* `Allerton-paper.tex` (`arXiv:2210.04253v1`), Sections 2–4:
  `\eqref{Lia}`, Lemma `\ref{contraction}`, `\eqref{stepbdd}`, Lemma `\ref{bound-lemma}`, and
  Section 4 trapping-time and `ℓ²` norm estimates.

## Formalization Notes

* Formalizes concrete counterexamples to each of the four statement-discrepancy families repaired
  in the companion formalization modules.
-/

public section

namespace Papers.arxiv_2210_04253

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

/-! ### 1. Periodic gossip matrices and `H - 1` non-strictness -/

section PeriodicGossipAndLyapunov

/-- The `2 × 2` periodic swap matrix `swapMatrixFinTwo` is row-stochastic and irreducible with
stationary projection entries `1 / 2`, yet its centered residual `Q = P - Π` is neither Schur
stable nor admits any positive-definite solution `H` to `Qᵀ * H * Q - H = -1`. -/
theorem swapMatrix_irreducible_not_schurStable_and_no_posDef_stein :
    let P : Matrix (Fin 2) (Fin 2) ℝ := swapMatrixFinTwo
    let proj : Matrix (Fin 2) (Fin 2) ℝ :=
      (isIrreducible_swapMatrixFinTwo.isUnichain
        isStochasticMatrix_swapMatrixFinTwo).stationaryMatrix
    let Q : Matrix (Fin 2) (Fin 2) ℝ := P - proj
    IsStochasticMatrix P ∧
      P.IsIrreducible ∧
      (∀ i j : Fin 2, proj i j = 1 / 2) ∧
      ¬ Q.IsSchurStable ∧
      ¬ ∃ H : Matrix (Fin 2) (Fin 2) ℝ, H.PosDef ∧ Qᵀ * H * Q - H = -1 := by
  dsimp only
  set proj : Matrix (Fin 2) (Fin 2) ℝ :=
    (isIrreducible_swapMatrixFinTwo.isUnichain
      isStochasticMatrix_swapMatrixFinTwo).stationaryMatrix
  set Q : Matrix (Fin 2) (Fin 2) ℝ := swapMatrixFinTwo - proj
  have hproj : ∀ i j : Fin 2, proj i j = 1 / 2 := fun i j ↦ by
    have hstat : (isIrreducible_swapMatrixFinTwo.isUnichain
        isStochasticMatrix_swapMatrixFinTwo).stationary =
        isUnichain_swapMatrixFinTwo.stationary := rfl
    exact ((isIrreducible_swapMatrixFinTwo.isUnichain
      isStochasticMatrix_swapMatrixFinTwo).stationaryMatrix_apply i j).trans
      (hstat ▸ congrFun stationary_swapMatrixFinTwo j)
  let x : Fin 2 → ℝ := ![1, -1]
  have hQx : Q *ᵥ x = -x := by
    ext i
    fin_cases i <;>
      norm_num [Q, x, mulVec, dotProduct, Fin.sum_univ_two, swapMatrixFinTwo_apply, hproj]
  have hQpow : ∀ k : ℕ, (Q ^ (2 * k)) *ᵥ x = x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [hstep, pow_succ, ← mulVec_mulVec, hQx, mulVec_neg,
        pow_succ, ← mulVec_mulVec, hQx, mulVec_neg, neg_neg, ih]
  refine ⟨isStochasticMatrix_swapMatrixFinTwo, isIrreducible_swapMatrixFinTwo, hproj, ?_, ?_⟩
  · intro hSchur
    rw [isSchurStable_iff] at hSchur
    have hcont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (M *ᵥ x) 0) := by fun_prop
    have hzero : ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) 0 = 0 := by simp
    have h0 : Tendsto (fun k : ℕ ↦ ((Q ^ k) *ᵥ x) 0) atTop (𝓝 0) :=
      hzero ▸ (hcont.tendsto 0).comp hSchur
    have heven : Tendsto (fun k : ℕ ↦ ((Q ^ (2 * k)) *ᵥ x) 0) atTop (𝓝 0) :=
      h0.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
    have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
      heven.congr fun k ↦ by rw [hQpow k]; rfl
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst)
  · rintro ⟨H, _, hstein⟩
    have hq := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ x ⬝ᵥ (M *ᵥ x)) hstein
    rw [sub_mulVec, neg_mulVec, one_mulVec, dotProduct_sub, dotProduct_neg,
      Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, hQx, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg,
      sub_self] at hq
    have hxx : x ⬝ᵥ x = 2 := by norm_num [x, dotProduct, Fin.sum_univ_two]
    linarith

/-- For every nonempty finite state space `ι` and every primitive row-stochastic matrix
`P : Matrix ι ι ℝ`, `lyapunovH hStoch hPrim - 1` is not strictly positive definite because the
nonzero all-ones vector lies in its kernel. -/
theorem not_posDef_lyapunovH_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive) :
    ¬ (lyapunovH hStoch hPrim - 1).PosDef := by
  intro hPD
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hone_ne : (1 : ι → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h i₀)
  have hpos := hPD.dotProduct_mulVec_pos hone_ne
  rw [sub_mulVec, lyapunovH_mulVec_one hStoch hPrim, one_mulVec, sub_self,
    dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

end PeriodicGossipAndLyapunov

/-! ### 2. Step-count growth vs. Robbins–Monro step sizes -/

section RobbinsMonroStepGrowth

/-- No Robbins–Monro step-size sequence `a : ℕ → ℝ` can advance `stepClock a` by a positive
horizon `T > 0` within a uniformly bounded number of steps `m - n ≤ C * T` for all `n : ℕ`. -/
theorem no_uniform_horizon_step_bound_of_robbinsMonro {a : ℕ → ℝ}
    (ha : IsRobbinsMonroStepSize a) {T : ℝ} (hT : 0 < T) (C : ℝ) :
    ¬ ∀ n : ℕ, ∃ m ≥ n, T ≤ stepClock a m - stepClock a n ∧ (m - n : ℝ) ≤ C * T := by
  intro h
  let B : ℝ := max 1 (C * T + 1)
  have hB_pos : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hCB_lt : C * T < B := (lt_add_one (C * T)).trans_le (le_max_right _ _)
  have hTB_pos : 0 < T / B := div_pos hT hB_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha.tendsto_zero.eventually (gt_mem_nhds hTB_pos))
  obtain ⟨m, hmN, hclock, hspan⟩ := h N
  have hsum_le : stepClock a m - stepClock a N ≤ ((m : ℝ) - (N : ℝ)) * (T / B) := by
    rw [stepClock_sub_of_le hmN]
    calc
      ∑ k ∈ Finset.Ico N m, a k
          ≤ ∑ _k ∈ Finset.Ico N m, (T / B) :=
            Finset.sum_le_sum fun k hk ↦ (hN k (Finset.mem_Ico.mp hk).1).le
      _ = ((m - N : ℕ) : ℝ) * (T / B) := by simp
      _ = ((m : ℝ) - (N : ℝ)) * (T / B) := by rw [Nat.cast_sub hmN]
  have hlt : ((m : ℝ) - (N : ℝ)) * (T / B) < T := by
    calc
      ((m : ℝ) - (N : ℝ)) * (T / B)
          < B * (T / B) := mul_lt_mul_of_pos_right (hspan.trans_lt hCB_lt) hTB_pos
      _ = T := mul_div_cancel₀ T hB_pos.ne'
  exact lt_irrefl T (hclock.trans_lt (hsum_le.trans_lt hlt))

end RobbinsMonroStepGrowth

/-! ### 3. Initial consensus error omission and `‖·‖_F` vs. `‖·‖_H` mismatch -/

section ConsensusErrorAndNormMismatch

private lemma posTwoByTwo_stoch_prim (a b c d : ℝ)
    (hnn : ∀ i j : Fin 2, 0 ≤ Matrix.of ![![a, b], ![c, d]] i j)
    (hsum : ∀ i : Fin 2, ∑ j : Fin 2, Matrix.of ![![a, b], ![c, d]] i j = 1)
    (hpos : ∀ i j : Fin 2, 0 < Matrix.of ![![a, b], ![c, d]] i j) :
    IsStochasticMatrix (Matrix.of ![![a, b], ![c, d]]) ∧
      (Matrix.of ![![a, b], ![c, d]]).IsPrimitive :=
  ⟨⟨hnn, hsum⟩, ⟨hnn, ⟨1, Nat.one_pos, fun i j ↦ by rw [pow_one]; exact hpos i j⟩⟩⟩

open scoped Matrix.Norms.Frobenius in
/-- Under the primitive lazy gossip matrix `P = ![![3/4, 1/4], ![1/4, 3/4]]` (`gossipResidual ≠ 0`),
harmonic Robbins–Monro step sizes `a n = 1 / (n + 1)`, zero drift `h = 0`, zero martingale noise
`M = 0`, and antipodal state `X₀` (`X₀ 0 0 = 1`, `X₀ 1 0 = -1`), for every `n₀ : ℕ` the all-time
trajectory `X n := ((2 : ℝ) ^ n₀ * (1 / 2 : ℝ) ^ n) • X₀` satisfies the full recursion
`IsDistributedSA P a 0 X 0` for **every** `n : ℕ` as well as `(A1)` (`∀ n, ‖X n‖ ≤ ‖X 0‖`), has
`X n₀ = X₀` with zero stationary mean `π ᵥ* X n₀ = 0`, and achieves tracking error `√(8 / 3)` at
`t = stepClock a n₀`, strictly exceeding `K_star n₀ + K_T * matHNorm H (noiseConv P a 0 n₀ l)` for
every deterministic sequence `K_star n → 0` and constant `K_T` once `n₀` is sufficiently large. -/
theorem counterexample_literal_lemma2_omits_consensus_error :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
      (a : ℕ → ℝ) (X₀ : Matrix (Fin 2) (Fin 1) ℝ),
      gossipResidual P hStoch hPrim ≠ 0 ∧
        IsRobbinsMonroStepSize a ∧
        (∀ n, 0 < a n) ∧
        stationaryDist hStoch hPrim ᵥ* X₀ = 0 ∧
        matHNorm (lyapunovH hStoch hPrim)
          (X₀ - replicateRow (Fin 2)
            (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X₀))) = √(8 / 3) ∧
        ∀ (K_star : ℕ → ℝ) (K_T : ℝ),
          Tendsto K_star atTop (𝓝 0) →
          ∃ N : ℕ, ∀ n₀ ≥ N,
            let X : ℕ → Matrix (Fin 2) (Fin 1) ℝ :=
              fun n ↦ ((2 : ℝ) ^ n₀ * (1 / 2 : ℝ) ^ n) • X₀
            IsDistributedSA P a (fun _ _ ↦ 0) X (fun _ ↦ 0) ∧
              (∀ n : ℕ, ‖X n‖ ≤ ‖X 0‖) ∧
              X n₀ = X₀ ∧
              (∀ l : ℕ,
                K_star n₀ + K_T * matHNorm (lyapunovH hStoch hPrim)
                    (noiseConv P a (fun _ ↦ (0 : Matrix (Fin 2) (Fin 1) ℝ)) n₀ l) <
                  matHNorm (lyapunovH hStoch hPrim)
                    (interpolatedPath a X (stepClock a n₀) -
                      replicateRow (Fin 2)
                        (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X n₀)))) ∧
              matHNorm (lyapunovH hStoch hPrim)
                (interpolatedPath a X (stepClock a n₀) -
                  replicateRow (Fin 2)
                    (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X n₀))) = √(8 / 3) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
  obtain ⟨hStoch, hPrim⟩ := posTwoByTwo_stoch_prim (3 / 4) (1 / 4) (1 / 4) (3 / 4)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num)
  have hπ : stationaryDist hStoch hPrim = fun _ ↦ (1 / 2 : ℝ) := by
    rw [stationaryDist_def]; symm
    refine (hPrim.isIrreducible.isUnichain hStoch).eq_stationary ?_ ?_
    · rw [isProbDist_iff]; exact ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩
    · rw [isStationaryMeasure_iff]
      ext j; fin_cases j <;> norm_num [P, vecMul, dotProduct, Fin.sum_univ_two]
  have hQ_ne : gossipResidual P hStoch hPrim ≠ 0 := by
    intro h0
    have h00 : gossipResidual P hStoch hPrim 0 0 = 0 := by rw [h0]; rfl
    rw [gossipResidual_def, Matrix.sub_apply, stationaryProj_apply, hπ] at h00
    norm_num [P] at h00
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ha_rm : IsRobbinsMonroStepSize a := isRobbinsMonroStepSize_one_div_succ
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp [a]; positivity
  let X₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else -1
  have hPX₀ : P * X₀ = (1 / 2 : ℝ) • X₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, X₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hmean : stationaryDist hStoch hPrim ᵥ* X₀ = 0 := by
    ext j; fin_cases j; norm_num [hπ, X₀, vecMul, dotProduct, Fin.sum_univ_two]
  have hzero_mat :
      replicateRow (Fin 2) (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X₀)) = 0 := by
    ext i j; simp [hmean]
  let v : Fin 2 → ℝ := fun i ↦ X₀ i 0
  let Q := gossipResidual P hStoch hPrim
  let H := lyapunovH hStoch hPrim
  have hQv : Q *ᵥ v = (1 / 2 : ℝ) • v := by
    ext i
    fin_cases i <;>
      norm_num [Q, P, X₀, v, gossipResidual_def, stationaryProj_apply, hπ,
        mulVec, dotProduct, Fin.sum_univ_two]
  have hstein := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ v ⬝ᵥ (M *ᵥ v))
    (lyapunovH_stein hStoch hPrim)
  rw [sub_mulVec, neg_mulVec, one_mulVec, dotProduct_sub, dotProduct_neg,
    Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose] at hstein
  change (Q *ᵥ v) ⬝ᵥ (H *ᵥ (Q *ᵥ v)) - v ⬝ᵥ (H *ᵥ v) = -(v ⬝ᵥ v) at hstein
  rw [hQv, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hstein
  have hvv : v ⬝ᵥ v = 2 := by norm_num [v, X₀, dotProduct, Fin.sum_univ_two]
  have hvHv : v ⬝ᵥ (H *ᵥ v) = 8 / 3 := by linarith
  have hnormX₀ : matHNorm H X₀ = √(8 / 3) := by
    rw [matHNorm_def, Fin.sum_univ_one]
    exact congrArg Real.sqrt hvHv
  have hinit : matHNorm H
      (X₀ - replicateRow (Fin 2) (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X₀))) =
      √(8 / 3) := by
    rw [hzero_mat, sub_zero, hnormX₀]
  refine ⟨P, hStoch, hPrim, a, X₀, hQ_ne, ha_rm, ha_pos, hmean, hinit,
    fun K_star K_T hK_tend ↦ ?_⟩
  have hc_pos : (0 : ℝ) < √(8 / 3) := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hK_tend.eventually (gt_mem_nhds hc_pos))
  refine ⟨N, fun n₀ hn₀ ↦ ?_⟩
  dsimp only
  let X : ℕ → Matrix (Fin 2) (Fin 1) ℝ :=
    fun n ↦ ((2 : ℝ) ^ n₀ * (1 / 2 : ℝ) ^ n) • X₀
  have hSA : IsDistributedSA P a (fun _ _ ↦ 0) X (fun _ ↦ 0) := by
    rw [isDistributedSA_iff]
    intro n
    have hdr0 : distributedDrift (fun (_ : Fin 2) (_ : EuclideanSpace ℝ (Fin 1)) ↦
        (0 : EuclideanSpace ℝ (Fin 1))) (X n) = 0 := by ext i j; simp
    rw [hdr0, add_zero, smul_zero, add_zero]
    dsimp [X]
    rw [Matrix.mul_smul, hPX₀, smul_smul, pow_succ]
    congr 1; ring
  have hbdd : ∀ n : ℕ, ‖X n‖ ≤ ‖X 0‖ := fun n ↦ by
    dsimp [X]
    rw [pow_zero, mul_one, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hpow_le : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hpow_le) (norm_nonneg X₀)
  have hXn₀ : X n₀ = X₀ := by
    dsimp [X]
    rw [← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_smul]
  have htrack : matHNorm H
      (interpolatedPath a X (stepClock a n₀) -
        replicateRow (Fin 2) (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X n₀))) =
      √(8 / 3) := by
    rw [interpolatedPath_stepClock ha_pos, hXn₀, hinit]
  refine ⟨hSA, hbdd, hXn₀, fun l ↦ ?_, htrack⟩
  have hnc0 : noiseConv P a (fun _ ↦ (0 : Matrix (Fin 2) (Fin 1) ℝ)) n₀ l = 0 := by
    simp [noiseConv_def]
  rw [hnc0, matHNorm_zero, mul_zero, add_zero, htrack]
  exact hN n₀ hn₀

open scoped Matrix.Norms.Frobenius in
/-- There exist a primitive row-stochastic `2 × 2` gossip matrix `P`
(`![![3/4, 1/4], ![1/4, 3/4]]`), a column matrix `G` with zero stationary projection
`stationaryProj hStoch hPrim * G = 0`, and a threshold `δ > 0` such that
`‖G‖ < δ < matHNorm (lyapunovH hStoch hPrim) G` (`√2 < δ < √(8/3)`). -/
theorem exists_primitive_stochastic_frobenius_lt_matHNorm :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (hStoch : IsStochasticMatrix P)
      (hPrim : P.IsPrimitive) (G : Matrix (Fin 2) (Fin 1) ℝ) (δ : ℝ),
      0 < δ ∧
        stationaryProj hStoch hPrim * G = 0 ∧
        ‖G‖ < δ ∧
        δ < matHNorm (lyapunovH hStoch hPrim) G := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
  have hStoch : IsStochasticMatrix P :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
      fun i ↦ by fin_cases i <;> norm_num [P, Fin.sum_univ_two]⟩
  have hPrim : P.IsPrimitive :=
    ⟨hStoch.nonneg, ⟨1, Nat.one_pos,
      fun i j ↦ by rw [pow_one]; fin_cases i <;> fin_cases j <;> norm_num [P]⟩⟩
  have hπ : stationaryDist hStoch hPrim = fun _ ↦ (1 / 2 : ℝ) := by
    rw [stationaryDist_def]
    symm
    refine (hPrim.isIrreducible.isUnichain hStoch).eq_stationary ?_ ?_
    · rw [isProbDist_iff]
      exact ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩
    · rw [isStationaryMeasure_iff]
      ext j
      fin_cases j <;> norm_num [P, vecMul, dotProduct, Fin.sum_univ_two]
  let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else -1
  have hProjG : stationaryProj hStoch hPrim * G = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [G, Matrix.mul_apply, Fin.sum_univ_two, stationaryProj_apply, hπ]
  let v : Fin 2 → ℝ := fun i ↦ G i 0
  let Q := gossipResidual P hStoch hPrim
  let H := lyapunovH hStoch hPrim
  have hQv : Q *ᵥ v = (1 / 2 : ℝ) • v := by
    ext i
    fin_cases i <;>
      norm_num [Q, P, G, v, gossipResidual_def, stationaryProj_apply, hπ,
        mulVec, dotProduct, Fin.sum_univ_two]
  have hstein := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ v ⬝ᵥ (M *ᵥ v))
    (lyapunovH_stein hStoch hPrim)
  rw [sub_mulVec, neg_mulVec, one_mulVec, dotProduct_sub, dotProduct_neg,
    Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose] at hstein
  change (Q *ᵥ v) ⬝ᵥ (H *ᵥ (Q *ᵥ v)) - v ⬝ᵥ (H *ᵥ v) = -(v ⬝ᵥ v) at hstein
  rw [hQv, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hstein
  have hvv : v ⬝ᵥ v = 2 := by norm_num [v, G, dotProduct, Fin.sum_univ_two]
  have hvHv : v ⬝ᵥ (H *ᵥ v) = 8 / 3 := by linarith
  have hmatH : matHNorm H G = √(8 / 3) := by
    rw [matHNorm_def, Fin.sum_univ_one]
    exact congrArg Real.sqrt hvHv
  have hfrob : ‖G‖ = √2 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    norm_num [G, Fin.sum_univ_two, Fin.sum_univ_one]
  have hlt : ‖G‖ < matHNorm H G := by
    rw [hfrob, hmatH]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨P, hStoch, hPrim, G, (‖G‖ + matHNorm H G) / 2, ?_, hProjG, by linarith, by linarith⟩
  have hG_nn : 0 ≤ ‖G‖ := norm_nonneg G
  linarith

end ConsensusErrorAndNormMismatch

/-! ### 4. Non-contractive `ℓ²` norm of stochastic matrices and trapping time `τ` -/

section L2ExpansionAndTrappingTime

/-- There exist a primitive row-stochastic `2 × 2` matrix `P` (`![![9/10, 1/10], ![9/10, 1/10]]`)
and a vector `x : Fin 2 → ℝ` (`![1, 0]`) such that `‖WithLp.toLp 2 x‖ < ‖WithLp.toLp 2 (P *ᵥ x)‖`
(`1 < √(81/50)`), refuting `ℓ²` non-expansiveness of general row-stochastic matrices. -/
theorem exists_primitive_stochastic_mulVec_l2_norm_gt :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      IsStochasticMatrix P ∧
        P.IsPrimitive ∧
        ‖WithLp.toLp 2 x‖ < ‖WithLp.toLp 2 (P *ᵥ x)‖ := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![9 / 10, 1 / 10], ![9 / 10, 1 / 10]]
  let x : Fin 2 → ℝ := ![1, 0]
  have hStoch : IsStochasticMatrix P :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
      fun i ↦ by fin_cases i <;> norm_num [P, Fin.sum_univ_two]⟩
  have hPrim : P.IsPrimitive :=
    ⟨hStoch.nonneg, ⟨1, Nat.one_pos,
      fun i j ↦ by rw [pow_one]; fin_cases i <;> fin_cases j <;> norm_num [P]⟩⟩
  refine ⟨P, x, hStoch, hPrim, ?_⟩
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  norm_num [P, x, mulVec, dotProduct, Fin.sum_univ_two]

/-- There exist admissible Lyapunov/ODE horizon parameters `supV`, `ε`, `Δ`, `T`, and
`T1_sub_T0` (`0 < ε < supV`, `0 < Δ`, `0 < T ≤ T1_sub_T0`, realized by `V(x) = x ^ 2` under the
scalar linear ODE flow `Φ_T(x) = exp(-T) * x`) for which both `3 * T * (supV - ε) / Δ < T1_sub_T0`
and `3 * (supV - ε) / Δ * (T + 1) < T1_sub_T0` hold (so `[T₀, T₀ + τ]` contains zero complete
blocks `[T₀, T₁]`), whereas the repaired horizon `(3 * (supV - ε) / Δ + 1) * T` satisfies
`T ≤ (3 * (supV - ε) / Δ + 1) * T`. -/
theorem counterexample_literal_trapping_time_tau :
    ∃ supV ε Δ T T1_sub_T0 : ℝ,
      0 < ε ∧
        ε < supV ∧
        0 < Δ ∧
        0 < T ∧
        T ≤ T1_sub_T0 ∧
        (∀ x : ℝ, ε < x ^ 2 → Δ < x ^ 2 - (Real.exp (-T) * x) ^ 2) ∧
        3 * T * (supV - ε) / Δ < T1_sub_T0 ∧
        3 * (supV - ε) / Δ * (T + 1) < T1_sub_T0 ∧
        T ≤ (3 * (supV - ε) / Δ + 1) * T := by
  refine ⟨11 / 10, 1, 9 / 10, 10, 10, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun x hx ↦ ?_, by norm_num, by norm_num, by norm_num⟩
  have hexp20 : Real.exp (-20) ≤ 1 / 21 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (20 : ℝ)])
  have hsq : (Real.exp (-10) * x) ^ 2 = Real.exp (-20) * x ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_num
  rw [hsq]
  nlinarith

end L2ExpansionAndTrappingTime

end Papers.arxiv_2210_04253

end
