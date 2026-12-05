module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "On The Memory Complexity of Uniformity Testing", arXiv:2206.09395 (v1),
   https://arxiv.org/abs/2206.09395. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_09395.ReachableAbelBound
public import Papers.arxiv_2206_09395.UpperBound

/-!
# Unconditional Memory Complexity Lower Bound (Theorem 2) and Minimax Characterization

This module proves Theorem 2 (`\label{thm:lower_bound}`) of
`uniformity.tex` (`arXiv:2206.09395v1`) unconditionally under
standard Lean axioms for **every** time-invariant randomized (and deterministic) $S$-state
uniformity tester $T$, without any irreducibility, unichain, aperiodicity, or even-alphabet
restriction, and combines Theorem 1 and Theorem 2 to sandwich `randMinimaxMemory` and
`detMinimaxMemory` simultaneously:
1. **Unconditional $\Omega(1/\varepsilon)$ state-space lower bound**:
   `unconditional_inv_eps_lower_bound_states` ($n \ge 2$, $\varepsilon \in (0, 1/3)$) and
   `unconditional_inv_eps_lower_bound_states_even` (even $n \ge 2$, $\varepsilon \in (0, 1/2)$).
2. **Headline Theorem 2 (`thm_lower_bound`) and unconditional minimax memory bounds**:
   `thm_lower_bound`, `thm_lower_bound_even`, `thm_lower_bound_det`,
   `randMinimaxMemory_lower_bound`, `detMinimaxMemory_lower_bound`, and two-sided
   `minimaxMemory_tight_bounds` (with zero auxiliary non-emptiness hypotheses, discharged via
   `randTesterSet_nonempty` and `detTesterSet_nonempty`), together with an explicit $5$-state
   deterministic birth-death tester on $n = 2$ jointly witnessing non-vacuity of all hypotheses
   (`nonvacuous_witness_thm_lower_bound`).

## Main declarations

- `Papers.«arxiv-2206.09395».unconditional_inv_eps_lower_bound_states`,
  `Papers.«arxiv-2206.09395».unconditional_inv_eps_lower_bound_states_even`.
- `Papers.«arxiv-2206.09395».thm_lower_bound`,
  `Papers.«arxiv-2206.09395».thm_lower_bound_even`,
  `Papers.«arxiv-2206.09395».thm_lower_bound_det`,
  `Papers.«arxiv-2206.09395».randMinimaxMemory_lower_bound`,
  `Papers.«arxiv-2206.09395».detMinimaxMemory_lower_bound`,
  `Papers.«arxiv-2206.09395».minimaxMemory_tight_bounds`,
  `Papers.«arxiv-2206.09395».nonvacuous_witness_thm_lower_bound`.

## Source correspondence

Source file: `uniformity.tex` (`arXiv:2206.09395v1`):
- Section 1 (lines 100–111, Theorem 1 `\label{thm:upper_bound}` and Theorem 2
  `\label{thm:lower_bound}`): `thm_lower_bound`, `thm_lower_bound_even`, `thm_lower_bound_det`,
  `randMinimaxMemory_lower_bound`, `detMinimaxMemory_lower_bound`, `minimaxMemory_tight_bounds`.
- Sections 5.1–5.3 (lines 288–389): `unconditional_inv_eps_lower_bound_states`,
  `unconditional_inv_eps_lower_bound_states_even`.
-/

public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2206_09395

/-! ### 1. Unconditional $\Omega(1/\varepsilon)$ state-space lower bounds -/

private lemma inv_eps_bound_of_genPaninskiDist_mem {S n : ℕ} [NeZero n]
    (T : RandUniformityTester S n) {ε δ c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hmem : genPaninskiDist n c ∈ altHypothesisSet n ε)
    (herr0 : T.errorProbH0 ≤ δ) (herr1 : T.errorProbH1 ε ≤ δ) :
    ((1 - c) / (2 * c)) * Real.log ((1 - δ) / δ) ≤ ((S - 1 : ℕ) : ℝ) := by
  have hu : IsProbDist (uniformDist n) := isProbDist_uniformDist n
  have hq : IsProbDist (genPaninskiDist n c) := (mem_altHypothesisSet_iff.mp hmem).1
  have h1m : 0 < 1 - c := by linarith
  have hsum_le : T.stationaryErrorH0 (T.cesaroLimitDist (genPaninskiDist n c)) ≤
      (1 / (1 - c)) ^ (2 * (S - 1)) * T.stationaryErrorH0 (T.cesaroLimitDist (uniformDist n)) := by
    rw [RandUniformityTester.stationaryErrorH0_def, RandUniformityTester.stationaryErrorH0_def,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ ↦ (cesaroLimitDist_genPaninskiDist_ratio_le T hc0.le hc1 r).1
  have h0_le : T.stationaryErrorH0 (T.cesaroLimitDist (uniformDist n)) ≤ δ := by
    rwa [← T.asymptoticDecisionProb_true_eq_cesaroLimitDist hu,
      ← RandUniformityTester.errorProbH0_def]
  have h1_le : T.stationaryErrorH1 (T.cesaroLimitDist (genPaninskiDist n c)) ≤ δ := by
    rw [← T.asymptoticDecisionProb_false_eq_cesaroLimitDist hq]
    exact (T.asymptoticDecisionProb_false_le_errorProbH1 hmem).trans herr1
  have hcomp := T.stationaryErrorH0_add_stationaryErrorH1
    (T.isProbDist_cesaroLimitDist hq).sum_eq_one
  have htrade : 1 - δ ≤ (1 / (1 - c)) ^ (2 * (S - 1)) * δ :=
    (by linarith : 1 - δ ≤ T.stationaryErrorH0 (T.cesaroLimitDist (genPaninskiDist n c))).trans
      (hsum_le.trans (mul_le_mul_of_nonneg_left h0_le (by positivity)))
  have hlog_le : Real.log ((1 - δ) / δ) ≤
      (2 * ((S - 1 : ℕ) : ℝ)) * Real.log (1 / (1 - c)) := by
    have h := Real.log_le_log (div_pos (by linarith) hδ0) ((div_le_iff₀ hδ0).mpr htrade)
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hlog_c : Real.log (1 / (1 - c)) ≤ c / (1 - c) := by
    have h := Real.log_le_sub_one_of_pos (div_pos one_pos h1m)
    have hsub : 1 / (1 - c) - 1 = c / (1 - c) := by field_simp [h1m.ne']; ring
    linarith
  have hlog_bound := hlog_le.trans (mul_le_mul_of_nonneg_left hlog_c (by positivity))
  exact (mul_le_mul_of_nonneg_left hlog_bound (by positivity : 0 ≤ (1 - c) / (2 * c))).trans_eq
    (by field_simp [hc0.ne', h1m.ne'])

private lemma inv_eps_bound_of_forall_gt {S n : ℕ} (T : RandUniformityTester S n)
    {c₀ δ : ℝ} (hc₀0 : 0 < c₀) (_hc₀1 : c₀ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hc_bound : ∀ c : ℝ, c₀ < c → c < 1 →
      ((1 - c) / (2 * c)) * Real.log ((1 - δ) / δ) ≤ ((S - 1 : ℕ) : ℝ)) :
    ((1 - c₀) / (2 * c₀)) * Real.log ((1 - δ) / δ) ≤ ((S - 1 : ℕ) : ℝ) ∧
      1 + ((1 - c₀) / (2 * c₀)) * Real.log ((1 - δ) / δ) ≤ (S : ℝ) := by
  have hL_pos : 0 < Real.log ((1 - δ) / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hmain : ((1 - c₀) / (2 * c₀)) * Real.log ((1 - δ) / δ) ≤ ((S - 1 : ℕ) : ℝ) := by
    by_contra! hlt
    set L : ℝ := Real.log ((1 - δ) / δ)
    set B : ℝ := ((S - 1 : ℕ) : ℝ) / L
    set A : ℝ := (1 - c₀) / (2 * c₀)
    have hB_nn : 0 ≤ B := div_nonneg (Nat.cast_nonneg _) hL_pos.le
    have hB_lt_A : B < A := (div_lt_iff₀ hL_pos).mpr hlt
    set M : ℝ := (B + A) / 2
    have h2M1_pos : 0 < 2 * M + 1 := by dsimp [M]; linarith
    set c : ℝ := 1 / (2 * M + 1)
    have hc_lt_one : c < 1 := (div_lt_one h2M1_pos).mpr (by dsimp [M]; linarith)
    have hc_gt : c₀ < c := by
      rw [lt_div_iff₀ h2M1_pos]
      have hMA : M * (2 * c₀) < 1 - c₀ := (lt_div_iff₀ (by linarith)).mp (by dsimp [M]; linarith)
      linarith
    have hc_val : (1 - c) / (2 * c) = M := by dsimp [c]; field_simp [h2M1_pos.ne']; ring
    have hle := hc_bound c hc_gt hc_lt_one; rw [hc_val] at hle
    have hBL : B * L = ((S - 1 : ℕ) : ℝ) := div_mul_cancel₀ _ hL_pos.ne'
    have hB_lt_M : B < M := by dsimp [M]; linarith
    nlinarith
  have hS_pos : 1 ≤ S := by rcases S with _ | S' <;> [exact Fin.elim0 T.sInit; omega]
  exact ⟨hmain, by rw [Nat.cast_sub hS_pos, Nat.cast_one] at hmain; linarith⟩

/-- **Unconditional $\Omega(1/\varepsilon)$ State-Space Lower Bound for All $n \ge 2$**: every
(irreducible or reducible) $S$-state randomized uniformity tester $T$ over $\mathrm{Fin}\,n$
($n \ge 2$) achieving `T.errorProbH0 ≤ δ` and `T.errorProbH1 ε ≤ δ` with $\varepsilon \in (0, 1/3)$
and $\delta \in (0, 1/2)$ satisfies
$1 + \frac{1 - 3\varepsilon}{6\varepsilon}\log\frac{1 - \delta}{\delta} \le S$. -/
theorem unconditional_inv_eps_lower_bound_states {S n : ℕ} (hn : 2 ≤ n)
    (T : RandUniformityTester S n) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (herr0 : T.errorProbH0 ≤ δ) (herr1 : T.errorProbH1 ε ≤ δ) :
    ((1 - 3 * ε) / (6 * ε)) * Real.log ((1 - δ) / δ) ≤ ((S - 1 : ℕ) : ℝ) ∧
      1 + ((1 - 3 * ε) / (6 * ε)) * Real.log ((1 - δ) / δ) ≤ (S : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  have hfrac_ge : (1 / 3 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr (by omega))]
    have hreal : (n : ℝ) ≤ ((3 * (n / 2) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at hreal; linarith
  rw [show (1 - 3 * ε) / (6 * ε) = (1 - 3 * ε) / (2 * (3 * ε)) by ring]
  refine inv_eps_bound_of_forall_gt T (by linarith) (by linarith) hδ0 hδ1 fun c hc_low hc_high ↦ ?_
  have hc_pos : 0 < c := by linarith
  refine inv_eps_bound_of_genPaninskiDist_mem T hc_pos hc_high hδ0 hδ1 ?_ herr0 herr1
  rw [mem_altHypothesisSet_iff, tvDistVec_genPaninskiDist_uniformDist n hc_pos.le,
    mul_div_right_comm]
  exact ⟨isProbDist_genPaninskiDist n hc_pos.le hc_high.le,
    (by linarith : ε < (1 / 3 : ℝ) * c).trans_le (mul_le_mul_of_nonneg_right hfrac_ge hc_pos.le)⟩

/-- **Unconditional $\Omega(1/\varepsilon)$ State-Space Lower Bound for Even Alphabets**: when
$n \ge 2$ is even and $\varepsilon \in (0, 1/2)$, every (irreducible or reducible) $S$-state
randomized uniformity tester $T$ achieving `T.errorProbH0 ≤ δ` and `T.errorProbH1 ε ≤ δ`
($\delta \in (0, 1/2)$) satisfies
$1 + \frac{1 - 2\varepsilon}{4\varepsilon}\log\frac{1 - \delta}{\delta} \le S$. -/
theorem unconditional_inv_eps_lower_bound_states_even {S n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (T : RandUniformityTester S n) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (herr0 : T.errorProbH0 ≤ δ) (herr1 : T.errorProbH1 ε ≤ δ) :
    ((1 - 2 * ε) / (4 * ε)) * Real.log ((1 - δ) / δ) ≤ ((S - 1 : ℕ) : ℝ) ∧
      1 + ((1 - 2 * ε) / (4 * ε)) * Real.log ((1 - δ) / δ) ≤ (S : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, rfl⟩ := heven
  have hfrac_eq : (((m + m) / 2 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ) = 1 / 2 := by
    rw [show (m + m) / 2 = m by omega]; push_cast
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm_ne]; ring
  rw [show (1 - 2 * ε) / (4 * ε) = (1 - 2 * ε) / (2 * (2 * ε)) by ring]
  refine inv_eps_bound_of_forall_gt T (by linarith) (by linarith) hδ0 hδ1 fun c hc_low hc_high ↦ ?_
  have hc_pos : 0 < c := by linarith
  refine inv_eps_bound_of_genPaninskiDist_mem T hc_pos hc_high hδ0 hδ1 ?_ herr0 herr1
  rw [mem_altHypothesisSet_iff, tvDistVec_genPaninskiDist_uniformDist (m + m) hc_pos.le,
    mul_div_right_comm, hfrac_eq]
  exact ⟨isProbDist_genPaninskiDist (m + m) hc_pos.le hc_high.le, by linarith⟩

/-! ### 2. Unconditional Theorem 2 (`thm_lower_bound`) and Minimax Memory Characterization -/

/-- **Theorem 2 (`\label{thm:lower_bound}` — Unconditional Memory Complexity Lower Bound)**:
for every alphabet size $n \ge 2$, distance threshold $\varepsilon \in (0, 1/3)$, error threshold
$\delta \in (0, 1/2)$, state count $S \in \mathbb{N}$, and time-invariant randomized tester
`T : RandUniformityTester S n` (irreducible or reducible) satisfying `T.errorProbH0 ≤ δ` and
`T.errorProbH1 ε ≤ δ`, the number of states $S$ satisfies both $\Omega(n)$ and
$\Omega(1/\varepsilon)$ lower bounds:
$$\frac{1 - 2\varepsilon}{2}\,n - \frac{1}{2} \le S, \qquad
  1 + \frac{1 - 3\varepsilon}{6\varepsilon}\log\frac{1 - \delta}{\delta} \le S,$$
and hence $S = \Omega(n + 1/\varepsilon)$. -/
theorem thm_lower_bound {S n : ℕ} (hn : 2 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (T : RandUniformityTester S n)
    (herr0 : T.errorProbH0 ≤ δ) (herr1 : T.errorProbH1 ε ≤ δ) :
    ((1 - 2 * ε) / 2) * (n : ℝ) - 1 / 2 ≤ (S : ℝ) ∧
      1 + ((1 - 3 * ε) / (6 * ε)) * Real.log ((1 - δ) / δ) ≤ (S : ℝ) ∧
      (1 / 2 : ℝ) * (((1 - 2 * ε) / 2) * (n : ℝ) + 1 / 2 +
        ((1 - 3 * ε) / (6 * ε)) * Real.log ((1 - δ) / δ)) ≤ (S : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  have hlin := (unconditional_linear_lower_bound_states T hε0.le hδ1 herr0 herr1).1
  have hinv := (unconditional_inv_eps_lower_bound_states hn T hε0 hε1 hδ0 hδ1 herr0 herr1).2
  exact ⟨hlin, hinv, by linarith⟩

/-- **Theorem 2 for Even Alphabets (`thm_lower_bound_even`)**: when $n \ge 2$ is even and
$\varepsilon \in (0, 1/2)$, every (irreducible or reducible) $S$-state randomized uniformity tester
$T$ satisfying `T.errorProbH0 ≤ δ` and `T.errorProbH1 ε ≤ δ` ($\delta \in (0, 1/2)$) satisfies both
$\frac{1 - 2\varepsilon}{2}\,n - \frac{1}{2} \le S$ and
$1 + \frac{1 - 2\varepsilon}{4\varepsilon}\log\frac{1 - \delta}{\delta} \le S$. -/
theorem thm_lower_bound_even {S n : ℕ} (hn : 2 ≤ n) (heven : Even n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (T : RandUniformityTester S n)
    (herr0 : T.errorProbH0 ≤ δ) (herr1 : T.errorProbH1 ε ≤ δ) :
    ((1 - 2 * ε) / 2) * (n : ℝ) - 1 / 2 ≤ (S : ℝ) ∧
      1 + ((1 - 2 * ε) / (4 * ε)) * Real.log ((1 - δ) / δ) ≤ (S : ℝ) ∧
      (1 / 2 : ℝ) * (((1 - 2 * ε) / 2) * (n : ℝ) + 1 / 2 +
        ((1 - 2 * ε) / (4 * ε)) * Real.log ((1 - δ) / δ)) ≤ (S : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  have hlin := (unconditional_linear_lower_bound_states T hε0.le hδ1 herr0 herr1).1
  have hinv :=
    (unconditional_inv_eps_lower_bound_states_even hn heven T hε0 hε1 hδ0 hδ1 herr0 herr1).2
  exact ⟨hlin, hinv, by linarith⟩

/-- **Deterministic Theorem 2 Corollary (`thm_lower_bound_det`)**: every deterministic $S$-state
uniformity tester `T : DetUniformityTester S n` ($n \ge 2$, $\varepsilon \in (0, 1/3)$,
$\delta \in (0, 1/2)$) achieving `T.errorProbH0 ≤ δ` and `T.errorProbH1 ε ≤ δ` satisfies the
$\Omega(n + 1/\varepsilon)$ state lower bounds of Theorem 2. -/
theorem thm_lower_bound_det {S n : ℕ} (hn : 2 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (T : DetUniformityTester S n)
    (herr0 : T.errorProbH0 ≤ δ) (herr1 : T.errorProbH1 ε ≤ δ) :
    ((1 - 2 * ε) / 2) * (n : ℝ) - 1 / 2 ≤ (S : ℝ) ∧
      1 + ((1 - 3 * ε) / (6 * ε)) * Real.log ((1 - δ) / δ) ≤ (S : ℝ) ∧
      (1 / 2 : ℝ) * (((1 - 2 * ε) / 2) * (n : ℝ) + 1 / 2 +
        ((1 - 3 * ε) / (6 * ε)) * Real.log ((1 - δ) / δ)) ≤ (S : ℝ) := by
  rw [DetUniformityTester.errorProbH0_def] at herr0
  rw [DetUniformityTester.errorProbH1_def] at herr1
  exact thm_lower_bound hn hε0 hε1 hδ0 hδ1 T.toRandTester herr0 herr1

/-- **Unconditional Minimax Memory Lower Bound for Randomized Testers**: for all $n \ge 2$,
$\varepsilon \in (0, 1/3)$, and $\delta \in (0, 1/2)$, `randMinimaxMemory n ε δ` satisfies the
$\Omega(n + 1/\varepsilon)$ lower bounds of Theorem 2 (with non-emptiness discharged automatically
via `randTesterSet_nonempty`). -/
theorem randMinimaxMemory_lower_bound {n : ℕ} (hn : 2 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ((1 - 2 * ε) / 2) * (n : ℝ) - 1 / 2 ≤ (randMinimaxMemory n ε δ : ℝ) ∧
      1 + ((1 - 3 * ε) / (6 * ε)) * Real.log ((1 - δ) / δ) ≤ (randMinimaxMemory n ε δ : ℝ) ∧
      (1 / 2 : ℝ) * (((1 - 2 * ε) / 2) * (n : ℝ) + 1 / 2 +
        ((1 - 3 * ε) / (6 * ε)) * Real.log ((1 - δ) / δ)) ≤ (randMinimaxMemory n ε δ : ℝ) := by
  obtain ⟨T, h0, h1⟩ := exists_randUniformityTester_randMinimaxMemory
    (randTesterSet_nonempty (by omega : 1 ≤ n) hε0 hδ0 hδ1)
  exact thm_lower_bound hn hε0 hε1 hδ0 hδ1 T h0 h1

/-- **Unconditional Minimax Memory Lower Bound for Deterministic Testers**: for all $n \ge 2$,
$\varepsilon \in (0, 1/3)$, and $\delta \in (0, 1/2)$, `detMinimaxMemory n ε δ` satisfies the
$\Omega(n + 1/\varepsilon)$ lower bounds of Theorem 2. -/
theorem detMinimaxMemory_lower_bound {n : ℕ} (hn : 2 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ((1 - 2 * ε) / 2) * (n : ℝ) - 1 / 2 ≤ (detMinimaxMemory n ε δ : ℝ) ∧
      1 + ((1 - 3 * ε) / (6 * ε)) * Real.log ((1 - δ) / δ) ≤ (detMinimaxMemory n ε δ : ℝ) ∧
      (1 / 2 : ℝ) * (((1 - 2 * ε) / 2) * (n : ℝ) + 1 / 2 +
        ((1 - 3 * ε) / (6 * ε)) * Real.log ((1 - δ) / δ)) ≤ (detMinimaxMemory n ε δ : ℝ) := by
  obtain ⟨T, h0, h1⟩ := exists_detUniformityTester_detMinimaxMemory
    (detTesterSet_nonempty (by omega : 1 ≤ n) hε0 hδ0 hδ1)
  exact thm_lower_bound_det hn hε0 hε1 hδ0 hδ1 T h0 h1

/-- **Two-Sided Minimax Memory Complexity Sandwich (Theorems 1 & 2 Combined)**: for all $n \ge 2$,
$\varepsilon \in (0, 1/3)$, and $\delta \in (0, 1/2)$,
$$\Omega(n + 1/\varepsilon) \le S^*_{\mathrm{rand}}(n, \varepsilon) \le S^*(n, \varepsilon) \le
  12n + \frac{312n}{\varepsilon}\log\frac{40n}{\delta}.$$ -/
theorem minimaxMemory_tight_bounds {n : ℕ} (hn : 2 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (1 / 2 : ℝ) * (((1 - 2 * ε) / 2) * (n : ℝ) + 1 / 2 +
        ((1 - 3 * ε) / (6 * ε)) * Real.log ((1 - δ) / δ)) ≤ (randMinimaxMemory n ε δ : ℝ) ∧
      (randMinimaxMemory n ε δ : ℝ) ≤ (detMinimaxMemory n ε δ : ℝ) ∧
      (detMinimaxMemory n ε δ : ℝ) ≤
        12 * (n : ℝ) + (13 * 24 * (n : ℝ) / ε) * Real.log (40 * (n : ℝ) / δ) := by
  have hlb := (randMinimaxMemory_lower_bound hn hε0 hε1 hδ0 hδ1).2.2
  have hub := minimaxMemory_upper_bound_all_n (by omega : 1 ≤ n) hε0 (by linarith) hδ0 hδ1
  exact ⟨hlb, hub.1, hub.2⟩

/-! ### 3. Concrete joint non-vacuity witness for Theorem 2 (`n = 2`, `ε = 3/10`, `δ = 2/5`) -/

private def birthDeathTester5 : DetUniformityTester 5 2 where
  sInit := ⟨2, by decide⟩
  step s x := if x.1 = 0 then ⟨min (s.1 + 1) 4, by omega⟩ else ⟨s.1 - 1, by omega⟩
  decide s := decide (s.1 = 0 ∨ s.1 = 4)

private lemma birthDeathTester5_balance {p : Fin 2 → ℝ} (hp : IsProbDist p) :
    let π := birthDeathTester5.toRandTester.cesaroLimitDist p
    π 0 + π 1 + π 2 + π 3 + π 4 = 1 ∧ (∀ k : Fin 5, 0 ≤ π k) ∧
      π 1 * p 1 = π 0 * p 0 ∧ π 2 * p 1 = π 1 * p 0 ∧
      π 3 * p 1 = π 2 * p 0 ∧ π 4 * p 1 = π 3 * p 0 := by
  intro π
  let T := birthDeathTester5.toRandTester
  have hπ_prob : IsProbDist π := T.isProbDist_cesaroLimitDist hp
  have hπ_stat : π ᵥ* T.inducedMatrix p = π :=
    (isStationaryMeasure_iff _ _).mp (T.isStationaryMeasure_cesaroLimitDist hp)
  have hp_sum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.sum_eq_one
  have hsum5 : π 0 + π 1 + π 2 + π 3 + π 4 = 1 := by
    have hs := hπ_prob.sum_eq_one
    rw [Fin.sum_univ_five] at hs; exact hs
  have hmat (i j : Fin 5) : T.inducedMatrix p i j =
      (if min (i.1 + 1) 4 = j.1 then p 0 else 0) + (if i.1 - 1 = j.1 then p 1 else 0) := by
    rw [RandUniformityTester.inducedMatrix_apply, Fin.sum_univ_two]
    simp only [T, DetUniformityTester.toRandTester_transProb, birthDeathTester5, Fin.val_zero,
      Fin.val_one, ↓reduceIte, Nat.one_ne_zero, Fin.ext_iff]
    split_ifs <;> ring
  have heq (j : Fin 5) : (∑ i : Fin 5, π i * ((if min (i.1 + 1) 4 = j.1 then p 0 else 0) +
      (if i.1 - 1 = j.1 then p 1 else 0))) = π j := by
    simpa only [Matrix.vecMul, dotProduct, hmat] using congrFun hπ_stat j
  have e0 := heq 0; have e1 := heq 1; have e2 := heq 2; have e3 := heq 3
  rw [Fin.sum_univ_five] at e0 e1 e2 e3
  norm_num at e0 e1 e2 e3
  have hpi (k : Fin 5) : π k * p 0 + π k * p 1 = π k := by
    rw [← mul_add, hp_sum, mul_one]
  have b0 : π 1 * p 1 = π 0 * p 0 := by linarith [hpi 0]
  have b1 : π 2 * p 1 = π 1 * p 0 := by linarith [hpi 1]
  have b2 : π 3 * p 1 = π 2 * p 0 := by linarith [hpi 2]
  have b3 : π 4 * p 1 = π 3 * p 0 := by linarith [hpi 3]
  exact ⟨hsum5, hπ_prob.nonneg, b0, b1, b2, b3⟩

/-- **Joint Non-Vacuity Witness for Theorem 2 (`nonvacuous_witness_thm_lower_bound`)**: on alphabet
size $n = 2 \ge 2$, distance threshold $\varepsilon = 3 / 10 \in (0, 1/3)$, and error threshold
$\delta = 2 / 5 \in (0, 1/2)$, there exists an explicit $5$-state deterministic (and hence
randomized) uniformity tester satisfying all hypotheses of `thm_lower_bound`,
`thm_lower_bound_det`, `randMinimaxMemory_lower_bound`, and `detMinimaxMemory_lower_bound`. -/
theorem nonvacuous_witness_thm_lower_bound :
    ∃ T : DetUniformityTester 5 2,
      T.errorProbH0 ≤ 2 / 5 ∧ T.errorProbH1 (3 / 10) ≤ 2 / 5 ∧
        1 < (randMinimaxMemory 2 (3 / 10) (2 / 5) : ℝ) ∧
        (detMinimaxMemory 2 (3 / 10) (2 / 5) : ℝ) ≤ 5 := by
  let T := birthDeathTester5.toRandTester
  have hfilt_true : (Finset.univ.filter (fun s : Fin 5 ↦ T.decide s = true)) = {0, 4} := by
    ext s; fin_cases s <;> simp [T, birthDeathTester5]
  have hfilt_false : (Finset.univ.filter (fun s : Fin 5 ↦ T.decide s = false)) = {1, 2, 3} := by
    ext s; fin_cases s <;> simp [T, birthDeathTester5]
  have herr0 : birthDeathTester5.errorProbH0 ≤ 2 / 5 := by
    rw [DetUniformityTester.errorProbH0_def, RandUniformityTester.errorProbH0_def,
      T.asymptoticDecisionProb_true_eq_cesaroLimitDist (isProbDist_uniformDist 2),
      RandUniformityTester.stationaryErrorH0_def, hfilt_true, Finset.sum_pair (by decide)]
    obtain ⟨hsum, _, b0, b1, b2, b3⟩ := birthDeathTester5_balance (isProbDist_uniformDist 2)
    simp only [uniformDist_apply, Nat.cast_ofNat] at b0 b1 b2 b3
    linarith
  have herr1 : birthDeathTester5.errorProbH1 (3 / 10) ≤ 2 / 5 := by
    rw [DetUniformityTester.errorProbH1_def, RandUniformityTester.errorProbH1_def]
    refine csSup_le ((altHypothesisSet_nonempty (by norm_num)).image _) ?_
    rintro _ ⟨q, hq, rfl⟩
    dsimp only
    obtain ⟨hq_prob, hq_tv⟩ := mem_altHypothesisSet_iff.mp hq
    have hq_sum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq_prob.sum_eq_one
    have hq0_nn := hq_prob.nonneg 0; have hq1_nn := hq_prob.nonneg 1
    rw [tvDistVec_apply, Fin.sum_univ_two, uniformDist_apply, uniformDist_apply] at hq_tv
    norm_num at hq_tv
    have hsep : 4 * q 1 < q 0 ∨ 4 * q 0 < q 1 := by
      rw [show |q 1 - 1 / 2| = |q 0 - 1 / 2| by
        rw [show q 1 - 1 / 2 = -(q 0 - 1 / 2) by linarith, abs_neg]] at hq_tv
      rcases abs_cases (q 0 - 1 / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> linarith
    rw [T.asymptoticDecisionProb_false_eq_cesaroLimitDist hq_prob,
      RandUniformityTester.stationaryErrorH1_def, hfilt_false]
    obtain ⟨hsum, hnn, b0, b1, b2, b3⟩ := birthDeathTester5_balance hq_prob
    have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2; have h3 := hnn 3; have h4 := hnn 4
    simp only [Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2, 3} : Finset _)),
      Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3} : Finset _)), Finset.sum_singleton]
    rcases hsep with hgt | hgt
    · rcases eq_or_lt_of_le hq1_nn with hq1_zero | hq1_pos
      · rw [← hq1_zero] at b0 b1 b2 b3; nlinarith
      · have r0 : 4 * T.cesaroLimitDist q 0 ≤ T.cesaroLimitDist q 1 := by nlinarith
        have r1 : 4 * T.cesaroLimitDist q 1 ≤ T.cesaroLimitDist q 2 := by nlinarith
        have r2 : 4 * T.cesaroLimitDist q 2 ≤ T.cesaroLimitDist q 3 := by nlinarith
        have r3 : 4 * T.cesaroLimitDist q 3 ≤ T.cesaroLimitDist q 4 := by nlinarith
        linarith
    · rcases eq_or_lt_of_le hq0_nn with hq0_zero | hq0_pos
      · rw [← hq0_zero] at b0 b1 b2 b3; nlinarith
      · have r0 : 4 * T.cesaroLimitDist q 1 ≤ T.cesaroLimitDist q 0 := by nlinarith
        have r1 : 4 * T.cesaroLimitDist q 2 ≤ T.cesaroLimitDist q 1 := by nlinarith
        have r2 : 4 * T.cesaroLimitDist q 3 ≤ T.cesaroLimitDist q 2 := by nlinarith
        have r3 : 4 * T.cesaroLimitDist q 4 ≤ T.cesaroLimitDist q 3 := by nlinarith
        linarith
  have hlb := (randMinimaxMemory_lower_bound (n := 2) (ε := 3 / 10) (δ := 2 / 5)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
  have hlog_pos : 0 < Real.log ((1 - (2 / 5 : ℝ)) / (2 / 5 : ℝ)) := Real.log_pos (by norm_num)
  have hgt1 : 1 < (randMinimaxMemory 2 (3 / 10) (2 / 5) : ℝ) := by nlinarith
  have hub : (detMinimaxMemory 2 (3 / 10) (2 / 5) : ℝ) ≤ 5 := by
    exact_mod_cast detMinimaxMemory_le_of_tester birthDeathTester5 herr0 herr1
  exact ⟨birthDeathTester5, herr0, herr1, hgt1, hub⟩

end Papers.arxiv_2206_09395
