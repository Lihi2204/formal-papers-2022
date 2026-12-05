module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kokorin, Alexander Fedorov, Trevor
   Brown, Vitaly Aksenov, "Unexpected Scaling in Path Copying Trees", arXiv:2212.00521,
   https://arxiv.org/abs/2212.00521. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2212_00521.ExpectedModifiedNodes
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Round-Robin Retry Model and `Ω(log N)` Scaling Analysis

Formalization of Section 3.1 (`main.tex:383-404`) and Appendix A (`\label{math-section}`,
`main.tex:526-602`) of Kokorin, Fedorov, Brown, and Aksenov, *Unexpected Scaling in Path Copying
Trees* (`arXiv:2212.00521`).

## Main definitions

* `Papers.arxiv_2212_00521.rrWinner`, `Papers.arxiv_2212_00521.rrFailedTries`: synchronous
  round-robin completion schedule for `P` concurrent processes and per-process failed-try counter
  (`main.tex:548-569`, Figs. `p-failures-1-succes-pic` and `retries-diagram-pic`).
* `Papers.arxiv_2212_00521.seqOpCost`, `Papers.arxiv_2212_00521.seqTotalTime`,
  `Papers.arxiv_2212_00521.firstRetryCost`, `Papers.arxiv_2212_00521.subsequentRetryCost`,
  `Papers.arxiv_2212_00521.singleOpParallelWork`, `Papers.arxiv_2212_00521.parallelTotalTime`,
  `Papers.arxiv_2212_00521.highLevelSpeedup`, `Papers.arxiv_2212_00521.modelSpeedup`:
  sequential cost, parallel cost, and speedup functions from Section 3.1 and Appendix A.

## Main results

* `Papers.arxiv_2212_00521.rr_failures_per_round`: each successful try causes `P - 1`
  unsuccessful tries on other processes (`main.tex:550`).
* `Papers.arxiv_2212_00521.rr_winner_prior_failures`,
  `Papers.arxiv_2212_00521.rr_steady_state_retries`: the first `P - 1` completed operations
  suffer fewer than `P - 1` failures, while every subsequent completed operation consists of
  exactly `P - 1` unsuccessful retries and `1` successful try (`main.tex:568`).
* `Papers.arxiv_2212_00521.speedup_eq_modelSpeedup`: exact algebraic simplification of
  `seqTotalTime / parallelTotalTime` to the displayed Appendix A speedup ratio (`main.tex:601`).
* `Papers.arxiv_2212_00521.highLevelSpeedup_lower_bound`,
  `Papers.arxiv_2212_00521.highLevelSpeedup_isOmega_log`: quantitative and asymptotic
  `Ω(log N)` speedup in the Section 3.1 high-level model (`main.tex:403`).
* `Papers.arxiv_2212_00521.modelSpeedup_lower_bound`,
  `Papers.arxiv_2212_00521.modelSpeedup_isOmega_log`: quantitative and asymptotic `Ω(log N)`
  speedup in the full Appendix A model when `M = O(N^{1 - ε})`, `R = Ω(log N)`, and
  `P = Ω(min(R, log N))` (`main.tex:236, 387, 601`).
* `Papers.arxiv_2212_00521.modelSpeedup_tendsto_highLevelSpeedup`,
  `Papers.arxiv_2212_00521.modelSpeedup_mono_P`,
  `Papers.arxiv_2212_00521.modelSpeedup_le_P`,
  `Papers.arxiv_2212_00521.highLevelSpeedup_le_half_log`: large-`P` limit connecting Appendix A
  to Section 3.1, monotonicity in `P`, `Θ(log N)` matching upper bound, and sharpness of
  hypotheses (`R`, `P`, and `M`).
* `Papers.arxiv_2212_00521.end_to_end_pathCopy_speedup_lower_bound`: end-to-end speedup bound
  linking `ExtTree.pathCopy` (`PathCopyingBST`), `expected_pathCopy_retry_cost_le`
  (`ExpectedModifiedNodes`), and `modelSpeedup_lower_bound`.
-/

public section

namespace Papers.arxiv_2212_00521

open Filter Asymptotics
open scoped Topology

universe u

/-! ### Synchronous round-robin failure and retry schedule (`main.tex:548-569`) -/

/-- Process completing its successful modifying try in round `r` under the round-robin completion
pattern on `P > 0` processes (`main.tex:559`). -/
@[expose]
def rrWinner (P : ℕ) (hP : 0 < P) (r : ℕ) : Fin P :=
  ⟨r % P, Nat.mod_lt r hP⟩

/-- Number of unsuccessful retries accumulated by process `q` at the start of round `r` (before
round `r` executes). In round `r`, the winner `rrWinner P hP r` completes and starts a fresh
operation at `0` failures, while every other process increments its failed-try count by `1`
(`main.tex:550-568`). -/
@[expose]
def rrFailedTries (P : ℕ) (hP : 0 < P) : ℕ → Fin P → ℕ
  | 0, _ => 0
  | r + 1, q =>
    if q = rrWinner P hP r then 0 else rrFailedTries P hP r q + 1

/-- In every round `r`, each successful try causes exactly `P - 1` unsuccessful tries on the other
processes (`main.tex:550`, Fig. `p-failures-1-succes-pic`). -/
theorem rr_failures_per_round (P : ℕ) (hP : 0 < P) (r : ℕ) :
    (Finset.univ.filter fun q : Fin P => q ≠ rrWinner P hP r).card = P - 1 := by
  have hfilt : (Finset.univ.filter fun q : Fin P => q ≠ rrWinner P hP r) =
      Finset.univ.erase (rrWinner P hP r) := by
    ext q
    simp [Finset.mem_erase]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Exact closed form for the per-process failure count at the start of round `r`. -/
theorem rrFailedTries_eq (P : ℕ) (hP : 0 < P) (r : ℕ) (q : Fin P) :
    rrFailedTries P hP r q = if r ≤ q.val then r else (r - 1 - q.val) % P := by
  induction r with
  | zero =>
    simp [rrFailedTries]
  | succ r ih =>
    simp only [rrFailedTries, ih]
    by_cases hw : q = rrWinner P hP r
    · subst hw
      have hq_val : (rrWinner P hP r).val = r % P := rfl
      have hnotle : ¬ r + 1 ≤ r % P := by
        have := Nat.mod_le r P
        omega
      simp only [↓reduceIte, hq_val, hnotle]
      have hsub : r + 1 - 1 - r % P = P * (r / P) := by
        have hdiv := Nat.div_add_mod r P
        omega
      rw [hsub, Nat.mul_mod_right]
    · have hne : q.val ≠ r % P := fun h => hw (Fin.ext h)
      simp only [hw, ↓reduceIte]
      by_cases hle : r + 1 ≤ q.val
      · have hle' : r ≤ q.val := by omega
        simp [hle, hle']
      · simp only [hle, ↓reduceIte]
        by_cases hle' : r ≤ q.val
        · have hreq : r = q.val := by omega
          have hmod_lt : r < P := hreq ▸ q.isLt
          have hrmod : r % P = r := Nat.mod_eq_of_lt hmod_lt
          exact absurd (hreq.symm.trans hrmod.symm) hne
        · simp only [hle', ↓reduceIte]
          have hlt : q.val < r := by omega
          have hne_mod : (r - 1 - q.val) % P + 1 ≠ P := by
            intro hsum
            have h1 : (r - q.val) % P = 0 := by
              have hstep : r - q.val = (r - 1 - q.val) + 1 := by omega
              rw [hstep, Nat.add_mod, show 1 % P = if 1 < P then 1 else 0 from by
                split_ifs with hp1
                · exact Nat.mod_eq_of_lt hp1
                · have hp_eq : P = 1 := by omega
                  simp [hp_eq]]
              by_cases hp1 : 1 < P
              · simp only [hp1, ↓reduceIte, hsum, Nat.mod_self]
              · have hp_eq : P = 1 := by omega
                simp [hp_eq]
                omega
            have h2 : r % P = q.val % P := by
              have hdiv : P ∣ r - q.val := Nat.dvd_of_mod_eq_zero h1
              obtain ⟨c, hc⟩ := hdiv
              have hr_eq : r = q.val + P * c := by omega
              rw [hr_eq, Nat.add_mul_mod_self_left]
            rw [Nat.mod_eq_of_lt q.isLt] at h2
            exact hne h2.symm
          have hmod_lt : (r - 1 - q.val) % P < P := Nat.mod_lt _ hP
          have hadd_lt : (r - 1 - q.val) % P + 1 < P := by omega
          have hstep : r + 1 - 1 - q.val = (r - 1 - q.val) + 1 := by omega
          rw [hstep, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < P by omega),
            Nat.mod_eq_of_lt hadd_lt]

/-- **Exact prior-failure count of the `r`-th completing operation** (`main.tex:568`, Fig.
`retries-diagram-pic`): the completing operation in round `r` is preceded by `min r (P - 1)`
unsuccessful retries. -/
theorem rr_winner_prior_failures (P : ℕ) (hP : 0 < P) (r : ℕ) :
    rrFailedTries P hP r (rrWinner P hP r) = min r (P - 1) := by
  rw [rrFailedTries_eq]
  change (if r ≤ r % P then r else (r - 1 - r % P) % P) = min r (P - 1)
  by_cases hlt : r < P
  · have hrm : r % P = r := Nat.mod_eq_of_lt hlt
    simp only [hrm, Nat.le_refl, ↓reduceIte]
    omega
  · have hge : P ≤ r := by omega
    have hrm_lt : r % P < P := Nat.mod_lt r hP
    have hnotle : ¬ r ≤ r % P := by omega
    simp only [hnotle, ↓reduceIte]
    have hdiv := Nat.div_add_mod r P
    have hq_pos : 1 ≤ r / P := Nat.div_pos hge hP
    have hsub : r - 1 - r % P = P * (r / P - 1) + (P - 1) := by
      have hmul : P * (r / P) = P * (r / P - 1) + P := by
        calc
          P * (r / P) = P * (r / P - 1 + 1) := by rw [Nat.sub_add_cancel hq_pos]
          _ = P * (r / P - 1) + P := by rw [Nat.mul_add, mul_one]
      omega
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega

/-- **Steady-state retry theorem** (`main.tex:568`):
1. The first `P - 1` completed operations (`r < P - 1`) have strictly fewer than `P - 1`
   unsuccessful retries.
2. Every subsequent completed operation (`r ≥ P - 1`) consists of exactly `P - 1` unsuccessful
   retries and `1` successful try (`P` tries total). -/
theorem rr_steady_state_retries (P : ℕ) (hP : 0 < P) :
    (∀ r < P - 1, rrFailedTries P hP r (rrWinner P hP r) < P - 1) ∧
    (∀ r ≥ P - 1, rrFailedTries P hP r (rrWinner P hP r) = P - 1 ∧
      rrFailedTries P hP r (rrWinner P hP r) + 1 = P) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rw [rr_winner_prior_failures P hP r]
    omega
  · rw [rr_winner_prior_failures P hP r]
    omega

/-! ### Sequential cost, parallel cost, and exact speedup formulas (`main.tex:392-403, 544-601`) -/

/-- Sequential cost of one operation on a balanced external tree of `N` keys with cache size `M`
and RAM fetch latency `R`: `log₂ M + R · (log₂ N - log₂ M)` (`main.tex:392, 542`). -/
@[expose]
noncomputable def seqOpCost (N M R : ℝ) : ℝ :=
  Real.logb 2 M + R * (Real.logb 2 N - Real.logb 2 M)

/-- Sequential execution time for `T` operations (`main.tex:544`). -/
@[expose]
noncomputable def seqTotalTime (T N M R : ℝ) : ℝ :=
  T * seqOpCost N M R

/-- Cost of the first retry of an operation (all `log₂ N` nodes uncached):
`R · log₂ N` (`main.tex:570`). -/
@[expose]
noncomputable def firstRetryCost (N R : ℝ) : ℝ :=
  R * Real.logb 2 N

/-- Expected cost upper bound for each subsequent retry (at most `2` modified uncached nodes and
`log₂ N - 2` cached nodes): `2 · R + log₂ N - 2` (`main.tex:402, 594`). -/
@[expose]
noncomputable def subsequentRetryCost (N R : ℝ) : ℝ :=
  2 * R + Real.logb 2 N - 2

/-- Total per-operation work across `1` initial retry and `P - 1` subsequent retries
(`main.tex:596`). -/
@[expose]
noncomputable def singleOpParallelWork (N R P : ℝ) : ℝ :=
  firstRetryCost N R + (P - 1) * subsequentRetryCost N R

/-- Parallel execution time for `T` operations executed on `P` processes (`main.tex:598`). -/
@[expose]
noncomputable def parallelTotalTime (T N R P : ℝ) : ℝ :=
  (T * firstRetryCost N R + T * (P - 1) * subsequentRetryCost N R) / P

/-- High-level large-`P` speedup from Section 3.1 (`main.tex:403`):
`((log₂ N - log₂ M) · R + log₂ M) / (2 · R + log₂ N - 2)`. -/
@[expose]
noncomputable def highLevelSpeedup (N M R : ℝ) : ℝ :=
  seqOpCost N M R / subsequentRetryCost N R

/-- Full Appendix A speedup ratio for `P` processes (`main.tex:601`):
`P · (log₂ M + R · (log₂ N - log₂ M)) / (R · log₂ N + (P - 1) · (2 · R + log₂ N - 2))`. -/
@[expose]
noncomputable def modelSpeedup (N M R P : ℝ) : ℝ :=
  P * (seqOpCost N M R / singleOpParallelWork N R P)

theorem singleOpParallelWork_eq (N R P : ℝ) :
    singleOpParallelWork N R P =
      (R - 1) * (Real.logb 2 N - 2) + P * subsequentRetryCost N R := by
  unfold singleOpParallelWork firstRetryCost subsequentRetryCost
  ring

theorem parallelTotalTime_eq (T N R P : ℝ) :
    parallelTotalTime T N R P = T * singleOpParallelWork N R P / P := by
  unfold parallelTotalTime singleOpParallelWork
  ring

/-- **Exact algebraic speedup identity** (`main.tex:601`): for `T ≠ 0` and `P ≠ 0`, the ratio of
sequential execution time to parallel execution time equals `modelSpeedup N M R P`. -/
theorem speedup_eq_modelSpeedup {T N M R P : ℝ} (hT : T ≠ 0) (hP : P ≠ 0) :
    seqTotalTime T N M R / parallelTotalTime T N R P = modelSpeedup N M R P := by
  rw [parallelTotalTime_eq]
  unfold seqTotalTime modelSpeedup
  by_cases hW : singleOpParallelWork N R P = 0
  · simp [hW]
  · field_simp

/-! ### Basic logarithmic bounds -/

private theorem two_le_logb_of_four_le {N : ℝ} (hN : 4 ≤ N) : 2 ≤ Real.logb 2 N := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [h4, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  calc
    (2 : ℝ) = Real.logb 2 4 := hlog4.symm
    _ ≤ Real.logb 2 N := Real.logb_le_logb_of_le one_lt_two (by norm_num) hN

private theorem logb_two_nonneg_of_one_le {M : ℝ} (hM : 1 ≤ M) : 0 ≤ Real.logb 2 M :=
  Real.logb_nonneg (by norm_num) hM

/-! ### Quantitative and asymptotic `Ω(log N)` speedup theorems (`main.tex:236, 387, 403, 601`) -/

/-- **Quantitative high-level `Ω(log N)` speedup** (`main.tex:403`): whenever `N ≥ 4`, `M ≥ 1`,
`log₂ N - log₂ M ≥ ε · log₂ N` (`ε > 0`), and `R ≥ c_R · log₂ N` (`c_R > 0`),
`highLevelSpeedup N M R ≥ (ε / (2 + 1 / c_R)) · log₂ N`. -/
theorem highLevelSpeedup_lower_bound {N M R ε c_R : ℝ}
    (hN : 4 ≤ N) (hM : 1 ≤ M) (hε : 0 < ε)
    (hgap : ε * Real.logb 2 N ≤ Real.logb 2 N - Real.logb 2 M)
    (hcR : 0 < c_R) (hR : c_R * Real.logb 2 N ≤ R) :
    (ε / (2 + 1 / c_R)) * Real.logb 2 N ≤ highLevelSpeedup N M R := by
  have hL : 2 ≤ Real.logb 2 N := two_le_logb_of_four_le hN
  have hL_pos : 0 < Real.logb 2 N := by linarith
  have hm : 0 ≤ Real.logb 2 M := logb_two_nonneg_of_one_le hM
  have hR_pos : 0 < R := by nlinarith
  have hden_pos : 0 < subsequentRetryCost N R := by
    unfold subsequentRetryCost; linarith
  have hden_ub : subsequentRetryCost N R ≤ (2 + 1 / c_R) * R := by
    unfold subsequentRetryCost
    have hL_le : Real.logb 2 N ≤ (1 / c_R) * R := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hcR]
      linarith
    linarith
  have hnum_lb : ε * Real.logb 2 N * R ≤ seqOpCost N M R := by
    unfold seqOpCost
    nlinarith
  have hc_pos : 0 < 2 + 1 / c_R := by positivity
  unfold highLevelSpeedup
  rw [le_div_iff₀ hden_pos]
  calc
    (ε / (2 + 1 / c_R)) * Real.logb 2 N * subsequentRetryCost N R
      ≤ (ε / (2 + 1 / c_R)) * Real.logb 2 N * ((2 + 1 / c_R) * R) := by
          gcongr
    _ = ε * Real.logb 2 N * R := by
          field_simp
    _ ≤ seqOpCost N M R := hnum_lb

/-- **Quantitative full-model `Ω(log N)` speedup** (`main.tex:601`): whenever `N ≥ 4`, `M ≥ 1`,
`log₂ N - log₂ M ≥ ε · log₂ N` (`ε > 0`), `R ≥ c_R · log₂ N` (`c_R > 0`), `P ≥ 1`, and
`P ≥ c_P · min(R, log₂ N)` (`c_P > 0`),
`modelSpeedup N M R P ≥ (ε / (1 / (c_P · min(c_R, 1)) + 2 + 1 / c_R)) · log₂ N`. -/
theorem modelSpeedup_lower_bound {N M R P ε c_R c_P : ℝ}
    (hN : 4 ≤ N) (hM : 1 ≤ M) (hε : 0 < ε)
    (hgap : ε * Real.logb 2 N ≤ Real.logb 2 N - Real.logb 2 M)
    (hcR : 0 < c_R) (hR : c_R * Real.logb 2 N ≤ R)
    (hP1 : 1 ≤ P) (hcP : 0 < c_P) (hP : c_P * min R (Real.logb 2 N) ≤ P) :
    (ε / (1 / (c_P * min c_R 1) + 2 + 1 / c_R)) * Real.logb 2 N ≤ modelSpeedup N M R P := by
  have hL : 2 ≤ Real.logb 2 N := two_le_logb_of_four_le hN
  have hL_pos : 0 < Real.logb 2 N := by linarith
  have hm : 0 ≤ Real.logb 2 M := logb_two_nonneg_of_one_le hM
  have hR_pos : 0 < R := by nlinarith
  have hP_pos : 0 < P := by linarith
  have hsub_pos : 0 < subsequentRetryCost N R := by
    unfold subsequentRetryCost; linarith
  have hwork_pos : 0 < singleOpParallelWork N R P := by
    unfold singleOpParallelWork firstRetryCost
    have h1 : 0 < R * Real.logb 2 N := mul_pos hR_pos hL_pos
    have h2 : 0 ≤ (P - 1) * subsequentRetryCost N R := mul_nonneg (by linarith) hsub_pos.le
    linarith
  -- Step 1: Lower bound `P ≥ c_P · min(c_R, 1) · log₂ N`.
  have hmin_c : 0 < min c_R 1 := lt_min hcR one_pos
  have hc' : 0 < c_P * min c_R 1 := mul_pos hcP hmin_c
  have hmin_ge : min c_R 1 * Real.logb 2 N ≤ min R (Real.logb 2 N) := by
    apply le_min
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left c_R 1) hL_pos.le) hR
    · calc
        min c_R 1 * Real.logb 2 N ≤ 1 * Real.logb 2 N :=
          mul_le_mul_of_nonneg_right (min_le_right c_R 1) hL_pos.le
        _ = Real.logb 2 N := one_mul _
  have hP_lb : (c_P * min c_R 1) * Real.logb 2 N ≤ P := by
    calc
      (c_P * min c_R 1) * Real.logb 2 N = c_P * (min c_R 1 * Real.logb 2 N) := by ring
      _ ≤ c_P * min R (Real.logb 2 N) := mul_le_mul_of_nonneg_left hmin_ge hcP.le
      _ ≤ P := hP
  -- Step 2: Upper bound `singleOpParallelWork N R P` in terms of `P * R`.
  have hfirst_ub : firstRetryCost N R ≤ (1 / (c_P * min c_R 1)) * P * R := by
    unfold firstRetryCost
    have hL_le : Real.logb 2 N ≤ (1 / (c_P * min c_R 1)) * P := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc']
      linarith
    nlinarith
  have hsub_ub : subsequentRetryCost N R ≤ (2 + 1 / c_R) * R := by
    unfold subsequentRetryCost
    have hL_le : Real.logb 2 N ≤ (1 / c_R) * R := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hcR]
      linarith
    linarith
  have hwork_ub :
      singleOpParallelWork N R P ≤ (1 / (c_P * min c_R 1) + 2 + 1 / c_R) * P * R := by
    unfold singleOpParallelWork
    have hsub_P : (P - 1) * subsequentRetryCost N R ≤ P * ((2 + 1 / c_R) * R) := by
      calc
        (P - 1) * subsequentRetryCost N R ≤ P * subsequentRetryCost N R :=
          mul_le_mul_of_nonneg_right (by linarith) hsub_pos.le
        _ ≤ P * ((2 + 1 / c_R) * R) := mul_le_mul_of_nonneg_left hsub_ub hP_pos.le
    linarith
  -- Step 3: Combine with numerator lower bound `seqOpCost N M R ≥ ε · log₂ N · R`.
  have hnum_lb : ε * Real.logb 2 N * R ≤ seqOpCost N M R := by
    unfold seqOpCost
    nlinarith
  set K := 1 / (c_P * min c_R 1) + 2 + 1 / c_R
  have hK_pos : 0 < K := by positivity
  unfold modelSpeedup
  rw [mul_div_assoc', le_div_iff₀ hwork_pos]
  calc
    (ε / K) * Real.logb 2 N * singleOpParallelWork N R P
      ≤ (ε / K) * Real.logb 2 N * (K * P * R) := by gcongr
    _ = P * (ε * Real.logb 2 N * R) := by field_simp
    _ ≤ P * seqOpCost N M R := mul_le_mul_of_nonneg_left hnum_lb hP_pos.le

/-- From `M(N) = O(N^{1 - ε})` (`ε > 0`) with `M(N) ≥ 1`, eventually
`log₂ N - log₂ (M N) ≥ (ε / 2) · log₂ N` as `N → ∞` (`main.tex:392, 533`). -/
theorem logb_sub_logb_eventually_ge {M : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hM_bigO : M =O[atTop] fun N : ℝ => N ^ (1 - ε))
    (hM_ge : ∀ᶠ N in atTop, 1 ≤ M N) :
    ∀ᶠ N in atTop, (ε / 2) * Real.logb 2 N ≤ Real.logb 2 N - Real.logb 2 (M N) := by
  obtain ⟨C, hC_pos, hC_ev⟩ := Asymptotics.isBigO_iff'.mp hM_bigO
  have hlog_atTop : Tendsto (fun N : ℝ => Real.logb 2 N) atTop atTop := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : (fun N : ℝ => Real.logb 2 N) = fun N => Real.log N / Real.log 2 := rfl
    rw [this]
    exact Real.tendsto_log_atTop.atTop_div_const hlog2_pos
  have hlog_large : ∀ᶠ N : ℝ in atTop, Real.logb 2 C ≤ (ε / 2) * Real.logb 2 N := by
    have hmul : Tendsto (fun N : ℝ => (ε / 2) * Real.logb 2 N) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) hlog_atTop
    exact hmul.eventually_ge_atTop (Real.logb 2 C)
  filter_upwards [hC_ev, hM_ge, hlog_large, eventually_ge_atTop (4 : ℝ)] with N hCN hM1 hlarge hN4
  have hN_pos : 0 < N := by linarith
  have hM_pos : 0 < M N := by linarith
  have hpow_pos : 0 < N ^ (1 - ε) := Real.rpow_pos_of_pos hN_pos (1 - ε)
  have hM_le : M N ≤ C * N ^ (1 - ε) := by
    rw [Real.norm_of_nonneg hM_pos.le, Real.norm_of_nonneg hpow_pos.le] at hCN
    exact hCN
  have hlogM_le : Real.logb 2 (M N) ≤ Real.logb 2 C + (1 - ε) * Real.logb 2 N := by
    calc
      Real.logb 2 (M N) ≤ Real.logb 2 (C * N ^ (1 - ε)) :=
        Real.logb_le_logb_of_le (by norm_num) hM_pos hM_le
      _ = Real.logb 2 C + Real.logb 2 (N ^ (1 - ε)) :=
        Real.logb_mul hC_pos.ne' hpow_pos.ne'
      _ = Real.logb 2 C + (1 - ε) * Real.logb 2 N := by
        rw [Real.logb_rpow_eq_mul_logb_of_pos hN_pos]
  linarith

/-- **Asymptotic `Ω(log N)` speedup in the Section 3.1 high-level model** (`main.tex:403`):
if `M(N) = O(N^{1 - ε})` (`ε > 0`, `M(N) ≥ 1`) and `R(N) = Ω(log₂ N)`, then
`highLevelSpeedup N (M N) (R N) = Ω(log₂ N)` (written as `log₂ N = O(highLevelSpeedup)`). -/
theorem highLevelSpeedup_isOmega_log {M R : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hM_bigO : M =O[atTop] fun N : ℝ => N ^ (1 - ε))
    (hM_ge : ∀ᶠ N in atTop, 1 ≤ M N)
    (hR_omega : (fun N : ℝ => Real.logb 2 N) =O[atTop] R)
    (hR_pos : ∀ᶠ N in atTop, 0 < R N) :
    (fun N : ℝ => Real.logb 2 N) =O[atTop] fun N => highLevelSpeedup N (M N) (R N) := by
  have hgap_ev := logb_sub_logb_eventually_ge hε hM_bigO hM_ge
  obtain ⟨CR, hCR_pos, hCR_ev⟩ := Asymptotics.isBigO_iff'.mp hR_omega
  set cR := 1 / CR
  have hcR : 0 < cR := by positivity
  set α := (ε / 2) / (2 + 1 / cR)
  have hα_pos : 0 < α := by positivity
  rw [Asymptotics.isBigO_iff']
  refine ⟨1 / α, by positivity, ?_⟩
  filter_upwards [hgap_ev, hM_ge, hCR_ev, hR_pos, eventually_ge_atTop (4 : ℝ)]
    with N hgap hM1 hRN hRp hN4
  have hL : 2 ≤ Real.logb 2 N := two_le_logb_of_four_le hN4
  have hL_pos : 0 < Real.logb 2 N := by linarith
  have hR_lb : cR * Real.logb 2 N ≤ R N := by
    rw [Real.norm_of_nonneg hL_pos.le, Real.norm_of_nonneg hRp.le] at hRN
    simp only [cR, one_div, inv_mul_eq_div]
    exact (div_le_iff₀ hCR_pos).mpr (by linarith)
  have hsp := highLevelSpeedup_lower_bound hN4 hM1 (by positivity : 0 < ε / 2) hgap hcR hR_lb
  have hsp_pos : 0 < highLevelSpeedup N (M N) (R N) := lt_of_lt_of_le (mul_pos hα_pos hL_pos) hsp
  rw [Real.norm_of_nonneg hL_pos.le, Real.norm_of_nonneg hsp_pos.le, one_div, inv_mul_eq_div,
    le_div_iff₀ hα_pos]
  linarith

/-- **Main Asymptotic Scaling Theorem** (`main.tex:236, 387, 601`):
when `M(N) = O(N^{1 - ε})` (`ε > 0`, `M(N) ≥ 1`), `R(N) = Ω(log₂ N)`, and
`P(N) = Ω(min(R(N), log₂ N))` (`P(N) ≥ 1`), the Appendix A parallel speedup satisfies
`modelSpeedup N (M N) (R N) (P N) = Ω(log₂ N)` (written as `log₂ N = O(modelSpeedup)`). -/
theorem modelSpeedup_isOmega_log {M R P : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hM_bigO : M =O[atTop] fun N : ℝ => N ^ (1 - ε))
    (hM_ge : ∀ᶠ N in atTop, 1 ≤ M N)
    (hR_omega : (fun N : ℝ => Real.logb 2 N) =O[atTop] R)
    (hR_pos : ∀ᶠ N in atTop, 0 < R N)
    (hP_omega : (fun N : ℝ => min (R N) (Real.logb 2 N)) =O[atTop] P)
    (hP_ge : ∀ᶠ N in atTop, 1 ≤ P N) :
    (fun N : ℝ => Real.logb 2 N) =O[atTop] fun N => modelSpeedup N (M N) (R N) (P N) := by
  have hgap_ev := logb_sub_logb_eventually_ge hε hM_bigO hM_ge
  obtain ⟨CR, hCR_pos, hCR_ev⟩ := Asymptotics.isBigO_iff'.mp hR_omega
  obtain ⟨CP, hCP_pos, hCP_ev⟩ := Asymptotics.isBigO_iff'.mp hP_omega
  set cR := 1 / CR
  set cP := 1 / CP
  have hcR : 0 < cR := by positivity
  have hcP : 0 < cP := by positivity
  set α := (ε / 2) / (1 / (cP * min cR 1) + 2 + 1 / cR)
  have hα_pos : 0 < α := by
    have : 0 < min cR 1 := lt_min hcR one_pos
    positivity
  rw [Asymptotics.isBigO_iff']
  refine ⟨1 / α, by positivity, ?_⟩
  filter_upwards [hgap_ev, hM_ge, hCR_ev, hR_pos, hCP_ev, hP_ge, eventually_ge_atTop (4 : ℝ)]
    with N hgap hM1 hRN hRp hPN hP1 hN4
  have hL : 2 ≤ Real.logb 2 N := two_le_logb_of_four_le hN4
  have hL_pos : 0 < Real.logb 2 N := by linarith
  have hP_pos : 0 < P N := by linarith
  have hmin_pos : 0 < min (R N) (Real.logb 2 N) := lt_min hRp hL_pos
  have hR_lb : cR * Real.logb 2 N ≤ R N := by
    rw [Real.norm_of_nonneg hL_pos.le, Real.norm_of_nonneg hRp.le] at hRN
    simp only [cR, one_div, inv_mul_eq_div]
    exact (div_le_iff₀ hCR_pos).mpr (by linarith)
  have hP_lb : cP * min (R N) (Real.logb 2 N) ≤ P N := by
    rw [Real.norm_of_nonneg hmin_pos.le, Real.norm_of_nonneg hP_pos.le] at hPN
    simp only [cP, one_div, inv_mul_eq_div]
    exact (div_le_iff₀ hCP_pos).mpr (by linarith)
  have hsp := modelSpeedup_lower_bound hN4 hM1 (by positivity : 0 < ε / 2) hgap hcR hR_lb hP1
    hcP hP_lb
  have hsp_pos : 0 < modelSpeedup N (M N) (R N) (P N) :=
    lt_of_lt_of_le (mul_pos hα_pos hL_pos) hsp
  rw [Real.norm_of_nonneg hL_pos.le, Real.norm_of_nonneg hsp_pos.le, one_div, inv_mul_eq_div,
    le_div_iff₀ hα_pos]
  linarith

/-! ### Large-`P` limit, monotonicity, matching `O(log N)` upper bound, and sharpness -/

/-- The Appendix A finite-`P` speedup is always bounded above by the Section 3.1 large-`P`
speedup (`main.tex:403, 601`). -/
theorem modelSpeedup_le_highLevelSpeedup {N M R P : ℝ}
    (hN : 4 ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N) (hR : 1 ≤ R) (hP : 0 < P) :
    modelSpeedup N M R P ≤ highLevelSpeedup N M R := by
  have hL : 2 ≤ Real.logb 2 N := two_le_logb_of_four_le hN
  have hm : 0 ≤ Real.logb 2 M := logb_two_nonneg_of_one_le hM
  have hmL : Real.logb 2 M ≤ Real.logb 2 N :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hMN
  have hnum_nonneg : 0 ≤ seqOpCost N M R := by
    unfold seqOpCost; nlinarith
  have hsub_pos : 0 < subsequentRetryCost N R := by
    unfold subsequentRetryCost; linarith
  have hwork_ge : P * subsequentRetryCost N R ≤ singleOpParallelWork N R P := by
    rw [singleOpParallelWork_eq]
    have hnonneg : 0 ≤ (R - 1) * (Real.logb 2 N - 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hwork_pos : 0 < singleOpParallelWork N R P :=
    lt_of_lt_of_le (mul_pos hP hsub_pos) hwork_ge
  unfold modelSpeedup highLevelSpeedup
  rw [mul_div_assoc', div_le_div_iff₀ hwork_pos hsub_pos]
  nlinarith

/-- **Large-`P` limit bridging Appendix A (`main.tex:601`) and Section 3.1 (`main.tex:403`)**:
as the number of processes `P → ∞`, `modelSpeedup N M R P → highLevelSpeedup N M R`. -/
theorem modelSpeedup_tendsto_highLevelSpeedup {N M R : ℝ} (hN : 4 ≤ N) (hR : 1 ≤ R) :
    Tendsto (fun P : ℝ => modelSpeedup N M R P) atTop (𝓝 (highLevelSpeedup N M R)) := by
  have hL : 2 ≤ Real.logb 2 N := two_le_logb_of_four_le hN
  have hsub_pos : 0 < subsequentRetryCost N R := by
    unfold subsequentRetryCost; linarith
  set a := (R - 1) * (Real.logb 2 N - 2)
  set b := subsequentRetryCost N R
  have hlim_den : Tendsto (fun P : ℝ => a / P + b) atTop (𝓝 (0 + b)) :=
    (tendsto_id.const_div_atTop a).add tendsto_const_nhds
  rw [zero_add] at hlim_den
  have hlim_ratio :
      Tendsto (fun P : ℝ => seqOpCost N M R / (a / P + b)) atTop
        (𝓝 (seqOpCost N M R / b)) :=
    tendsto_const_nhds.div hlim_den hsub_pos.ne'
  refine hlim_ratio.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
  unfold modelSpeedup
  rw [singleOpParallelWork_eq]
  change seqOpCost N M R / (a / P + b) = P * (seqOpCost N M R / (a + P * b))
  have hwork_pos : 0 < a + P * b := by
    have ha : 0 ≤ a := mul_nonneg (by linarith) (by linarith)
    have hPb : 0 < P * b := mul_pos hP hsub_pos
    linarith
  have hden_pos : 0 < a / P + b := by
    have : 0 ≤ a / P := div_nonneg (mul_nonneg (by linarith) (by linarith)) hP.le
    linarith
  field_simp

/-- Monotonicity of `modelSpeedup` in the process count `P > 0`. -/
theorem modelSpeedup_mono_P {N M R P₁ P₂ : ℝ}
    (hN : 4 ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N) (hR : 1 ≤ R) (hP₁ : 0 < P₁) (hP₁₂ : P₁ ≤ P₂) :
    modelSpeedup N M R P₁ ≤ modelSpeedup N M R P₂ := by
  have hL : 2 ≤ Real.logb 2 N := two_le_logb_of_four_le hN
  have hm : 0 ≤ Real.logb 2 M := logb_two_nonneg_of_one_le hM
  have hmL : Real.logb 2 M ≤ Real.logb 2 N :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hMN
  have hnum_nonneg : 0 ≤ seqOpCost N M R := by
    unfold seqOpCost; nlinarith
  have hsub_pos : 0 < subsequentRetryCost N R := by
    unfold subsequentRetryCost; linarith
  have ha_nonneg : 0 ≤ (R - 1) * (Real.logb 2 N - 2) := mul_nonneg (by linarith) (by linarith)
  have hW₁ : 0 < singleOpParallelWork N R P₁ := by
    rw [singleOpParallelWork_eq]; nlinarith
  have hW₂ : 0 < singleOpParallelWork N R P₂ := by
    rw [singleOpParallelWork_eq]; nlinarith
  unfold modelSpeedup
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hW₁ hW₂]
  have hstep : P₁ * singleOpParallelWork N R P₂ ≤ P₂ * singleOpParallelWork N R P₁ := by
    rw [singleOpParallelWork_eq, singleOpParallelWork_eq]
    nlinarith
  nlinarith

/-- Speedup never exceeds the process count `P` (sharpness of `P = Ω(min(R, log N))`). -/
theorem modelSpeedup_le_P {N M R P : ℝ}
    (hN : 4 ≤ N) (hM : 1 ≤ M) (hR : 1 ≤ R) (hP : 1 ≤ P) :
    modelSpeedup N M R P ≤ P := by
  have hL : 2 ≤ Real.logb 2 N := two_le_logb_of_four_le hN
  have hm : 0 ≤ Real.logb 2 M := logb_two_nonneg_of_one_le hM
  have hsub_pos : 0 < subsequentRetryCost N R := by
    unfold subsequentRetryCost; linarith
  have hfirst_pos : 0 < firstRetryCost N R := by
    unfold firstRetryCost; nlinarith
  have hwork_ge : firstRetryCost N R ≤ singleOpParallelWork N R P := by
    unfold singleOpParallelWork
    have : 0 ≤ (P - 1) * subsequentRetryCost N R := mul_nonneg (by linarith) hsub_pos.le
    linarith
  have hwork_pos : 0 < singleOpParallelWork N R P := lt_of_lt_of_le hfirst_pos hwork_ge
  have hnum_le : seqOpCost N M R ≤ firstRetryCost N R := by
    unfold seqOpCost firstRetryCost
    nlinarith
  unfold modelSpeedup
  have hratio : seqOpCost N M R / singleOpParallelWork N R P ≤ 1 :=
    (div_le_one hwork_pos).mpr (le_trans hnum_le hwork_ge)
  nlinarith

/-- Matching upper bound `highLevelSpeedup N M R ≤ (log₂ N) / 2`, showing the scaling is tight at
`Θ(log N)`. -/
theorem highLevelSpeedup_le_half_log {N M R : ℝ}
    (hN : 4 ≤ N) (hM : 1 ≤ M) (hR : 1 ≤ R) :
    highLevelSpeedup N M R ≤ Real.logb 2 N / 2 := by
  have hL : 2 ≤ Real.logb 2 N := two_le_logb_of_four_le hN
  have hm : 0 ≤ Real.logb 2 M := logb_two_nonneg_of_one_le hM
  have hsub_ge : 2 * R ≤ subsequentRetryCost N R := by
    unfold subsequentRetryCost; linarith
  have hsub_pos : 0 < subsequentRetryCost N R := by linarith
  have hnum_le : seqOpCost N M R ≤ R * Real.logb 2 N := by
    unfold seqOpCost; nlinarith
  unfold highLevelSpeedup
  rw [div_le_div_iff₀ hsub_pos zero_lt_two]
  nlinarith

/-- Sharpness of `R = Ω(log N)`: if `R ≤ C` is bounded by a constant `C`, then speedup is bounded
by `2 * C` independently of `N`. -/
theorem highLevelSpeedup_le_of_bounded_R {N M R C : ℝ}
    (hN : 4 ≤ N) (hM : 1 ≤ M) (hR : 1 ≤ R) (hRC : R ≤ C) :
    highLevelSpeedup N M R ≤ 2 * C := by
  have hL : 2 ≤ Real.logb 2 N := two_le_logb_of_four_le hN
  have hm : 0 ≤ Real.logb 2 M := logb_two_nonneg_of_one_le hM
  have hsub_ge : Real.logb 2 N / 2 ≤ subsequentRetryCost N R := by
    unfold subsequentRetryCost; linarith
  have hsub_pos : 0 < subsequentRetryCost N R := by linarith
  have hnum_le : seqOpCost N M R ≤ C * Real.logb 2 N := by
    unfold seqOpCost; nlinarith
  unfold highLevelSpeedup
  rw [div_le_iff₀ hsub_pos]
  nlinarith

/-- Sharpness of `M = O(N^{1 - ε})`: if the entire tree fits in cache (`M = N`), then speedup is
at most `1` (no speedup at all). -/
theorem highLevelSpeedup_le_one_of_full_cache {N R : ℝ} (hN : 4 ≤ N) (hR : 1 ≤ R) :
    highLevelSpeedup N N R ≤ 1 := by
  have hL : 2 ≤ Real.logb 2 N := two_le_logb_of_four_le hN
  have hsub_pos : 0 < subsequentRetryCost N R := by
    unfold subsequentRetryCost; linarith
  unfold highLevelSpeedup seqOpCost subsequentRetryCost
  rw [sub_self, mul_zero, add_zero, div_le_one (by linarith)]
  linarith

/-! ### End-to-end integration with persistent external binary trees (`ExtTree.pathCopy`) -/

/-- **End-to-end path-copying speedup theorem** (`main.tex:387, 529-602`):
for any height-`h` (`h ≥ 2`, `N = 2^h` leaves) persistent external binary tree `t : ExtTree α h`
with cached path `x`, fresh watermark `nextAddr`, cache size `1 ≤ M` satisfying
`h - log₂ M ≥ ε · h`, RAM latency `R ≥ max 1 (c_R · h)`, and `P ≥ max 1 (c_P · min(R, h))`
processes executing `T > 0` operations, let `E_sub` be the exact expected subsequent-retry fetch
cost under a uniformly random concurrent `ExtTree.pathCopy` update. Then the exact expected
parallel time `(T · R · h + T · (P - 1) · E_sub) / P` yields speedup at least
`(ε / (1 / (c_P · min(c_R, 1)) + 2 + 1 / c_R)) · h = Ω(log₂ N)`. -/
theorem end_to_end_pathCopy_speedup_lower_bound {α : Type u} {h : ℕ} (hh : 2 ≤ h)
    {nextAddr : ℕ} {t : ExtTree α h} {cache : Finset ℕ} (x : LeafPath h) (v : α)
    (hcached : ∀ a ∈ t.internalPathAddrs x, a ∈ cache)
    (hfresh : ∀ a ∈ cache, a < nextAddr)
    {T M R P ε c_R c_P : ℝ} (hT : 0 < T) (hM : 1 ≤ M) (hε : 0 < ε)
    (hgap : ε * (h : ℝ) ≤ (h : ℝ) - Real.logb 2 M)
    (hR1 : 1 ≤ R) (hcR : 0 < c_R) (hR : c_R * (h : ℝ) ≤ R)
    (hP1 : 1 ≤ P) (hcP : 0 < c_P) (hP : c_P * min R (h : ℝ) ≤ P) :
    let N : ℝ := (2 : ℝ) ^ h
    let expSub : ℝ := uniformExpect fun y : LeafPath h =>
      retryFetchCost h R (uncachedLoads cache ((t.pathCopy nextAddr y v).1.internalPathAddrs x))
    let exactParTime : ℝ := (T * firstRetryCost N R + T * (P - 1) * expSub) / P
    (ε / (1 / (c_P * min c_R 1) + 2 + 1 / c_R)) * (h : ℝ) ≤
      seqTotalTime T N M R / exactParTime := by
  intro N expSub exactParTime
  have hlogN : Real.logb 2 N = (h : ℝ) := by
    simp only [N, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hN4 : (4 : ℝ) ≤ N := by
    have h2 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ h := pow_le_pow_right₀ (by norm_num) hh
    norm_num at h2
    exact h2
  have hexpSub_le : expSub ≤ subsequentRetryCost N R := by
    have h1 := expected_pathCopy_retry_cost_le (by omega) x v hR1 hcached hfresh
    unfold subsequentRetryCost
    rwa [hlogN]
  have hexpSub_pos : 0 < expSub := by
    have h1 := expected_pathCopy_retry_cost_eq (by omega) x v R hcached hfresh
    have hpow : (1 : ℝ) / (2 : ℝ) ^ (h - 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    have hterm : 0 ≤ (2 - 1 / (2 : ℝ) ^ (h - 1)) * (R - 1) :=
      mul_nonneg (by linarith) (by linarith)
    change uniformExpect _ > 0
    linarith
  have hP_pos : 0 < P := by linarith
  have hfirst_pos : 0 < firstRetryCost N R := by
    unfold firstRetryCost
    rw [hlogN]
    have : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    nlinarith
  have hexact_pos : 0 < exactParTime := by
    unfold exactParTime
    apply div_pos _ hP_pos
    have h1 : 0 < T * firstRetryCost N R := mul_pos hT hfirst_pos
    have h2 : 0 ≤ T * (P - 1) * expSub :=
      mul_nonneg (mul_nonneg hT.le (by linarith)) hexpSub_pos.le
    linarith
  have hexact_le : exactParTime ≤ parallelTotalTime T N R P := by
    unfold exactParTime parallelTotalTime
    apply div_le_div_of_nonneg_right _ hP_pos.le
    have hcoeff : 0 ≤ T * (P - 1) := mul_nonneg hT.le (by linarith)
    nlinarith
  have hseq_nonneg : 0 ≤ seqTotalTime T N M R := by
    unfold seqTotalTime seqOpCost
    rw [hlogN]
    have hm : 0 ≤ Real.logb 2 M := logb_two_nonneg_of_one_le hM
    have hh_nonneg : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    have hdiff : 0 ≤ (h : ℝ) - Real.logb 2 M := by nlinarith
    exact mul_nonneg hT.le (by nlinarith)
  have hpar_pos : 0 < parallelTotalTime T N R P := lt_of_lt_of_le hexact_pos hexact_le
  have hratio_ge :
      seqTotalTime T N M R / parallelTotalTime T N R P ≤ seqTotalTime T N M R / exactParTime :=
    div_le_div_of_nonneg_left hseq_nonneg hexact_pos hexact_le
  have hgap' : ε * Real.logb 2 N ≤ Real.logb 2 N - Real.logb 2 M := by rwa [hlogN]
  have hR' : c_R * Real.logb 2 N ≤ R := by rwa [hlogN]
  have hP' : c_P * min R (Real.logb 2 N) ≤ P := by rwa [hlogN]
  have hlb := modelSpeedup_lower_bound hN4 hM hε hgap' hcR hR' hP1 hcP hP'
  rw [hlogN] at hlb
  rw [speedup_eq_modelSpeedup hT.ne' hP_pos.ne'] at hratio_ge
  exact le_trans hlb hratio_ge

/-! ### Unconditional non-degenerate joint-hypothesis witnesses -/

/-- Non-vacuity witness for `modelSpeedup_isOmega_log` on the concrete non-degenerate family
`M(N) = N^(1/2)`, `R(N) = log₂ N`, `P(N) = log₂ N` (`ε = 1/2`). -/
theorem modelSpeedup_asymptotic_nonvacuity :
    (fun N : ℝ => Real.logb 2 N) =O[atTop]
      fun N => modelSpeedup N (N ^ (1 / 2 : ℝ)) (Real.logb 2 N) (Real.logb 2 N) := by
  refine modelSpeedup_isOmega_log (ε := 1 / 2) (by norm_num) ?_ ?_ (Asymptotics.isBigO_refl _ _) ?_
    ?_ ?_
  · have heq : (fun N : ℝ => N ^ (1 / 2 : ℝ)) = (fun N : ℝ => N ^ (1 - (1 / 2 : ℝ))) := by
      ext N; norm_num
    rw [heq]
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
    exact Real.one_le_rpow hN (by norm_num)
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with N hN
    have := two_le_logb_of_four_le hN
    linarith
  · have hmin : (fun N : ℝ => min (Real.logb 2 N) (Real.logb 2 N)) =
        fun N : ℝ => Real.logb 2 N := by
      ext N; exact min_self _
    rw [hmin]
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with N hN
    have := two_le_logb_of_four_le hN
    linarith

/-- Non-vacuity witness for `modelSpeedup_lower_bound` on concrete parameters `N = 2^20`,
`M = 2^10`, `R = 20`, `P = 20` (`ε = 1/2`, `c_R = 1`, `c_P = 1`), giving speedup `≥ 2.5`. -/
theorem modelSpeedup_concrete_nonvacuity :
    (5 / 2 : ℝ) ≤ modelSpeedup ((2 : ℝ) ^ 20) ((2 : ℝ) ^ 10) 20 20 := by
  have h := modelSpeedup_lower_bound (N := (2 : ℝ) ^ 20) (M := (2 : ℝ) ^ 10)
    (R := 20) (P := 20) (ε := 1 / 2) (c_R := 1) (c_P := 1)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) (by norm_num) ?_
  · have hlog20 : Real.logb 2 ((2 : ℝ) ^ 20) = 20 := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
    rw [hlog20] at h
    calc
      (5 / 2 : ℝ) = (1 / 2 / (1 / (1 * min 1 1) + 2 + 1 / 1)) * 20 := by norm_num
      _ ≤ modelSpeedup ((2 : ℝ) ^ 20) ((2 : ℝ) ^ 10) 20 20 := h
  · have hlog20 : Real.logb 2 ((2 : ℝ) ^ 20) = 20 := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
    have hlog10 : Real.logb 2 ((2 : ℝ) ^ 10) = 10 := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
    rw [hlog20, hlog10]; norm_num
  · have hlog20 : Real.logb 2 ((2 : ℝ) ^ 20) = 20 := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
    rw [hlog20]; norm_num
  · have hlog20 : Real.logb 2 ((2 : ℝ) ^ 20) = 20 := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
    rw [hlog20]; norm_num

end Papers.arxiv_2212_00521
