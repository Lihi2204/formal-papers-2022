module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Sheng Chen, Zong-Ying Wu, Yen-Jia Chen,
   Jann-Long Chern, "Data Forecasts of the Epidemic COVID-19 by Deterministic and Stochastic
   Time-Dependent Models", arXiv:2209.02880 (v1), https://arxiv.org/abs/2209.02880. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02880.StochasticSARV
public import PaperLib.Probability.MarkovChain.Inhomogeneous

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time-Dependent Final and Maximum Size in the Stochastic SARV Model (`arXiv:2209.02880`)

Formalization of Section 4.2 of Bo-Sheng Chen, Zong-Ying Wu, Yen-Jia Chen, and Jann-Long Chern,
*"Data Forecasts of the Epidemic COVID-19 by Deterministic and Stochastic Time-Dependent Models"*
(`arXiv:2209.02880v1`, CC BY 4.0), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_02880.sarvStepIndex` & `Papers.arxiv_2209_02880.IsValidSARVPath` —
  step-count invariant `j = 2(N - 1 - s) - (a - 1)` for active sample paths starting from
  `(1, N - 1)` (`isValidSARVPath_iff`, `sarvStepIndex_def`, `sarvStepIndex_of_validPath`).
- `Papers.arxiv_2209_02880.timeDepSarvRates` & `Papers.arxiv_2209_02880.timeDepSarvKernel` —
  daily-to-step scaled time-dependent parameters (Eqs. (11)–(12)) and the
  time-inhomogeneous Markov kernel (`timeDepSarvRates_def`, `isMarkovKernel_timeDepSarvKernel`).
- `Papers.arxiv_2209_02880.timeDepFinalSizeProb` — time-dependent final size recurrence
  (Eq. (13)) and exact coupling to `ProbabilityTheory.inhomMarkovChainLaw`
  (`timeDepFinalSizeProb_mem_Icc`, `sum_timeDepFinalSizeProb_eq_one`,
  `timeDepFinalSizeProb_eq_inhomMarkovChainLaw_absorption`,
  `timeDepFinalSizeProb_init_eq_inhomMarkovChainLaw`).
- `Papers.arxiv_2209_02880.timeDepMaxSizeProb` — time-dependent maximum simultaneous infection
  recurrence (Eq. (14)) with Algorithm 4 diagonal normalization and exact coupling to
  `ProbabilityTheory.inhomMarkovChainLaw` (`timeDepMaxSizeProb_mem_Icc`,
  `sum_timeDepMaxSizeProb_eq_one`, `timeDepMaxSizeProb_diag_eq_one_sub_sum`,
  `timeDepMaxSizeProb_eq_inhomMarkovChainLaw_sup`,
  `timeDepMaxSizeProb_init_eq_inhomMarkovChainLaw`).
- `Papers.arxiv_2209_02880.algFinalAndMaxSize` — Algorithm 4 (`algFinalAndMaxSize_sum_eq_one`,
  `algFinalAndMaxSize_mem_Icc`, `algFinalAndMaxSize_eq_inhomMarkovChainLaw`), with literal
  counterexample (`literalAlg4FinalSizeProb`, `erratum_alg4_literal_finalSize_deficiency`).
- `Papers.arxiv_2209_02880.timeDependentSARV_witness` — unconditional non-vacuity witness on
  strictly positive time-varying daily parameters.

## Source correspondence

- Section 4.2: daily-to-step parameter scaling (Eqs. (11)–(12)), step-count path invariant
  (`main.tex:451`), time-dependent final size recurrence (Eq. (13)), time-dependent maximum size
  recurrence (Eq. (14)), and Algorithm 4.
-/

public section

namespace Papers.arxiv_2209_02880

open MeasureTheory ProbabilityTheory BigOperators

/-! ### 1. Step-Index Invariant and Valid Active Paths -/

/-- Step-index formula `j = 2(N - 1 - s) - (a - 1)` counting the number of transitions needed to
reach `(a, s)` from `(1, N - 1)` (Section 4.2). -/
def sarvStepIndex (N a s : ℕ) : ℕ :=
  2 * (N - 1 - s) - (a - 1)

/-- Definitional equation for `sarvStepIndex`. -/
theorem sarvStepIndex_def (N a s : ℕ) :
    sarvStepIndex N a s = 2 * (N - 1 - s) - (a - 1) := by
  rw [sarvStepIndex]

/-- At the initial state `(1, N - 1)`, the step index is `0`. -/
@[simp]
theorem sarvStepIndex_init (N : ℕ) :
    sarvStepIndex N 1 (N - 1) = 0 := by
  simp [sarvStepIndex]

/-- Valid active sample-path predicate for the discrete-time SARV chain starting from `(1, N - 1)`
with `a \ge 1`. -/
def IsValidSARVPath (N j a s : ℕ) : Prop :=
  1 ≤ N ∧
  ∃ path : Fin (j + 1) → ℕ × ℕ,
    path 0 = (1, N - 1) ∧
    path ⟨j, Nat.lt_succ_self j⟩ = (a, s) ∧
    ∀ k : Fin j,
      1 ≤ (path k.castSucc).1 ∧
      ((1 ≤ (path k.castSucc).2 ∧
          path k.succ = ((path k.castSucc).1 + 1, (path k.castSucc).2 - 1)) ∨
       (2 ≤ (path k.castSucc).1 ∧
          path k.succ = ((path k.castSucc).1 - 1, (path k.castSucc).2)))

/-- Unfolding characterization for `IsValidSARVPath`. -/
theorem isValidSARVPath_iff (N j a s : ℕ) :
    IsValidSARVPath N j a s ↔
      1 ≤ N ∧
      ∃ path : Fin (j + 1) → ℕ × ℕ,
        path 0 = (1, N - 1) ∧ path ⟨j, Nat.lt_succ_self j⟩ = (a, s) ∧
        ∀ k : Fin j,
          1 ≤ (path k.castSucc).1 ∧
          ((1 ≤ (path k.castSucc).2 ∧
              path k.succ = ((path k.castSucc).1 + 1, (path k.castSucc).2 - 1)) ∨
           (2 ≤ (path k.castSucc).1 ∧
              path k.succ = ((path k.castSucc).1 - 1, (path k.castSucc).2))) :=
  Iff.rfl

private lemma sarvValidPath_invariant {N j : ℕ} {path : Fin (j + 1) → ℕ × ℕ}
    (h0 : path 0 = (1, N - 1))
    (hstep : ∀ k : Fin j, 1 ≤ (path k.castSucc).1 ∧
      ((1 ≤ (path k.castSucc).2 ∧
          path k.succ = ((path k.castSucc).1 + 1, (path k.castSucc).2 - 1)) ∨
       (2 ≤ (path k.castSucc).1 ∧
          path k.succ = ((path k.castSucc).1 - 1, (path k.castSucc).2))))
    (k : ℕ) (hk : k ≤ j) :
    1 ≤ (path ⟨k, Nat.lt_succ_of_le hk⟩).1 ∧ (path ⟨k, Nat.lt_succ_of_le hk⟩).2 ≤ N - 1 ∧
      k + ((path ⟨k, Nat.lt_succ_of_le hk⟩).1 - 1) =
        2 * (N - 1 - (path ⟨k, Nat.lt_succ_of_le hk⟩).2) := by
  induction k with
  | zero =>
    rw [show (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (j + 1)) = 0 from rfl, h0]
    exact ⟨le_rfl, le_rfl, by simp⟩
  | succ k ih =>
    obtain ⟨ha, hs, heq⟩ := ih (Nat.le_of_succ_le hk)
    have hcast :
        (⟨k, hk⟩ : Fin j).castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
    obtain ⟨_, ⟨hs1, hnext⟩ | ⟨ha2, hnext⟩⟩ := hstep ⟨k, hk⟩ <;>
      · change path ⟨k + 1, Nat.lt_succ_of_le hk⟩ = _ at hnext
        rw [hnext]; rw [hcast] at *; dsimp; omega

/-- State bounds along any valid active SARV sample path starting from `(1, N - 1)`. -/
theorem sarvStepIndex_bounds_of_validPath {N j a s : ℕ} (hpath : IsValidSARVPath N j a s) :
    1 ≤ a ∧ s ≤ N - 1 ∧ a - 1 ≤ 2 * (N - 1 - s) := by
  obtain ⟨_, path, h0, hend, hstep⟩ := hpath
  have hinv := sarvValidPath_invariant h0 hstep j le_rfl
  rw [hend] at hinv; exact ⟨hinv.1, hinv.2.1, by omega⟩

/-- Path-length invariant (Section 4.2): every valid active SARV path from `(1, N - 1)` to
`(a, s)` has length `j = 2(N - 1 - s) - (a - 1)`. -/
theorem sarvStepIndex_of_validPath {N j a s : ℕ} (hpath : IsValidSARVPath N j a s) :
    j = sarvStepIndex N a s := by
  obtain ⟨_, path, h0, hend, hstep⟩ := hpath
  have hinv := sarvValidPath_invariant h0 hstep j le_rfl
  rw [hend] at hinv; simp only [sarvStepIndex]; omega

/-! ### 2. Daily-to-Step Time-Dependent Parameters and Markov Kernel -/

/-- Daily-to-step scaled time-dependent SARV parameters `(\lambda(j), \alpha(j), \theta(j)) =`
`(\beta(\lfloor j / r \rfloor) / r, w(\lfloor j / r \rfloor) / r,`
`v(\lfloor j / r \rfloor) / r)` (Eqs. (11)–(12)). -/
noncomputable def timeDepSarvRates (r : ℕ) (beta w v : ℕ → ℝ) (j : ℕ) : ℝ × ℝ × ℝ :=
  (beta (j / r) / (r : ℝ), w (j / r) / (r : ℝ), v (j / r) / (r : ℝ))

/-- Definitional equation for `timeDepSarvRates`. -/
theorem timeDepSarvRates_def (r : ℕ) (beta w v : ℕ → ℝ) (j : ℕ) :
    timeDepSarvRates r beta w v j =
      (beta (j / r) / (r : ℝ), w (j / r) / (r : ℝ), v (j / r) / (r : ℝ)) := by
  rw [timeDepSarvRates]

/-- Time-inhomogeneous one-step Markov transition kernel on `SARVState N` at step `j`, using
daily parameters `\beta, w, v` divided by `r` steps per day (Eqs. (11)–(12)). -/
noncomputable def timeDepSarvKernel (N r : ℕ) (beta w v : ℕ → ℝ) (j : ℕ) :
    Kernel (SARVState N) (SARVState N) :=
  sarvTransitionKernel N
    (beta (j / r) / (r : ℝ)) (w (j / r) / (r : ℝ)) (v (j / r) / (r : ℝ))

/-- Definitional equation for `timeDepSarvKernel`. -/
theorem timeDepSarvKernel_def (N r : ℕ) (beta w v : ℕ → ℝ) (j : ℕ) :
    timeDepSarvKernel N r beta w v j =
      sarvTransitionKernel N
        (beta (j / r) / (r : ℝ)) (w (j / r) / (r : ℝ)) (v (j / r) / (r : ℝ)) := by
  rw [timeDepSarvKernel]

private lemma timeDepSarvKernel_apply_zero (N r : ℕ) (beta w v : ℕ → ℝ) (j s : ℕ)
    (hs : 0 + s ≤ N) :
    timeDepSarvKernel N r beta w v j ⟨(0, s), hs⟩ = Measure.dirac ⟨(0, s), hs⟩ := by
  rw [timeDepSarvKernel_def]; exact sarvTransitionKernel_apply_zero _ _ _ _ s (by omega)

private lemma timeDepSarvKernel_apply_succ_zero (N r : ℕ) (beta w v : ℕ → ℝ) (j a : ℕ)
    (has : a + 1 ≤ N) :
    timeDepSarvKernel N r beta w v j ⟨(a + 1, 0), has⟩ =
      Measure.dirac ⟨(a, 0), by omega⟩ := by
  rw [timeDepSarvKernel_def, sarvTransitionKernel_apply_succ_zero]

private lemma timeDepSarvKernel_apply_succ_succ (N r : ℕ) (beta w v : ℕ → ℝ) (j a s : ℕ)
    (has : a + 1 + (s + 1) ≤ N) :
    timeDepSarvKernel N r beta w v j ⟨(a + 1, s + 1), has⟩ =
      ENNReal.ofReal
          (sarvInfProb N (beta (j / r) / (r : ℝ)) (w (j / r) / (r : ℝ))
            (v (j / r) / (r : ℝ)) (s + 1)) •
        Measure.dirac ⟨(a + 2, s), by omega⟩ +
      ENNReal.ofReal
          (sarvRecProb N (beta (j / r) / (r : ℝ)) (w (j / r) / (r : ℝ))
            (v (j / r) / (r : ℝ)) (s + 1)) •
        Measure.dirac ⟨(a, s + 1), by omega⟩ := by
  rw [timeDepSarvKernel_def, sarvTransitionKernel_apply_succ_succ]

/-- Every time-step kernel `timeDepSarvKernel N r beta w v j` is a Markov kernel whenever `N > 0`,
`r > 0`, `\beta(t) \ge 0`, `w(t) > 0`, and `v(t) \le r` for all `t`. -/
theorem isMarkovKernel_timeDepSarvKernel {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t) (hv : ∀ t, v t ≤ r) (j : ℕ) :
    IsMarkovKernel (timeDepSarvKernel N r beta w v j) := by
  rw [timeDepSarvKernel_def]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  exact isMarkovKernel_sarvTransitionKernel hN
    (div_nonneg (hbeta (j / r)) hr_pos.le) (div_pos (hw (j / r)) hr_pos)
    ((div_le_one hr_pos).mpr (hv (j / r)))

private lemma td_sarvProb_props {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t) (hv : ∀ t, v t ≤ r) (t s : ℕ) :
    0 ≤ sarvInfProb N (beta t / (r : ℝ)) (w t / (r : ℝ)) (v t / (r : ℝ)) s ∧
    0 ≤ sarvRecProb N (beta t / (r : ℝ)) (w t / (r : ℝ)) (v t / (r : ℝ)) s ∧
    sarvInfProb N (beta t / (r : ℝ)) (w t / (r : ℝ)) (v t / (r : ℝ)) s +
      sarvRecProb N (beta t / (r : ℝ)) (w t / (r : ℝ)) (v t / (r : ℝ)) s = 1 ∧
    sarvInfProb N (beta t / (r : ℝ)) (w t / (r : ℝ)) (v t / (r : ℝ)) s ≤ 1 ∧
    sarvRecProb N (beta t / (r : ℝ)) (w t / (r : ℝ)) (v t / (r : ℝ)) s ≤ 1 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  exact sarvProb_props hN (div_nonneg (hbeta t) hr_pos.le) (div_pos (hw t) hr_pos)
    ((div_le_one hr_pos).mpr (hv t)) s

/-! ### 3. Time-Dependent Final Size Distribution (Eq. (13)) -/

/-- Time-dependent final size recurrence (Eq. (13), `t_j = \lfloor j / r \rfloor`), completing
`P_m(0, s) = 0` (`s > N - m`) and `P_m(a + 1, 0) = P_m(a, 0)` (`P_N(a, 0) = 1`). -/
noncomputable def timeDepFinalSizeProb (N r : ℕ) (beta w v : ℕ → ℝ) (m a s : ℕ) : ℝ :=
  match a, s with
  | 0, s => if s = N - m ∧ m ≤ N then 1 else 0
  | a + 1, 0 => timeDepFinalSizeProb N r beta w v m a 0
  | a + 1, s + 1 =>
    let tj := sarvStepIndex N (a + 1) (s + 1) / r
    let lam_j := beta tj / (r : ℝ)
    let alpha_j := w tj / (r : ℝ)
    let theta_j := v tj / (r : ℝ)
    sarvInfProb N lam_j alpha_j theta_j (s + 1) *
      timeDepFinalSizeProb N r beta w v m (a + 2) s +
    sarvRecProb N lam_j alpha_j theta_j (s + 1) *
      timeDepFinalSizeProb N r beta w v m a (s + 1)
termination_by a + 2 * s

/-- Boundary equation for `timeDepFinalSizeProb` at `a = 0`. -/
theorem timeDepFinalSizeProb_zero (N r : ℕ) (beta w v : ℕ → ℝ) (m s : ℕ) :
    timeDepFinalSizeProb N r beta w v m 0 s = if s = N - m ∧ m ≤ N then 1 else 0 := by
  rw [timeDepFinalSizeProb]

/-- Boundary reduction for `timeDepFinalSizeProb` at `s = 0` and `a + 1`. -/
theorem timeDepFinalSizeProb_succ_zero (N r : ℕ) (beta w v : ℕ → ℝ) (m a : ℕ) :
    timeDepFinalSizeProb N r beta w v m (a + 1) 0 =
      timeDepFinalSizeProb N r beta w v m a 0 := by
  rw [timeDepFinalSizeProb]

/-- Boundary condition (Eq. (8), first line) for `timeDepFinalSizeProb`:
`P_m(a, s) = 0` whenever `s < N - m`. -/
theorem timeDepFinalSizeProb_zero_of_lt (N r : ℕ) (beta w v : ℕ → ℝ) {m a s : ℕ}
    (hs : s < N - m) :
    timeDepFinalSizeProb N r beta w v m a s = 0 := by
  revert hs
  induction h : a + 2 * s using Nat.strong_induction_on generalizing a s with
  | _ k ih =>
    intro hs
    rcases a with _ | a <;> rcases s with _ | s
    · rw [timeDepFinalSizeProb]; simp [Nat.ne_of_lt hs]
    · rw [timeDepFinalSizeProb]; simp [Nat.ne_of_lt hs]
    · rw [timeDepFinalSizeProb]; exact ih (a + 2 * 0) (by omega) rfl hs
    · rw [timeDepFinalSizeProb]
      have h1 := ih (a + 2 + 2 * s) (by omega) rfl (by omega : s < N - m)
      have h2 := ih (a + 2 * (s + 1)) (by omega) rfl hs; simp [h1, h2]

/-- Boundary condition (Eq. (8), second line) for `timeDepFinalSizeProb`:
`P_m(0, N - m) = 1` for `m \le N`. -/
theorem timeDepFinalSizeProb_zero_eq_one (N r : ℕ) (beta w v : ℕ → ℝ) {m : ℕ} (hm : m ≤ N) :
    timeDepFinalSizeProb N r beta w v m 0 (N - m) = 1 := by rw [timeDepFinalSizeProb]; simp [hm]

/-- Time-dependent recurrence relation (Eq. (13)) for `P_m(a, s)` at `a \ge 1, s \ge 1`. -/
theorem timeDepFinalSizeProb_succ_succ (N r : ℕ) (beta w v : ℕ → ℝ) (m a s : ℕ) :
    timeDepFinalSizeProb N r beta w v m (a + 1) (s + 1) =
      let tj := sarvStepIndex N (a + 1) (s + 1) / r
      let lam_j := beta tj / (r : ℝ)
      let alpha_j := w tj / (r : ℝ)
      let theta_j := v tj / (r : ℝ)
      sarvInfProb N lam_j alpha_j theta_j (s + 1) *
        timeDepFinalSizeProb N r beta w v m (a + 2) s +
      sarvRecProb N lam_j alpha_j theta_j (s + 1) *
        timeDepFinalSizeProb N r beta w v m a (s + 1) := by
  rw [timeDepFinalSizeProb]

/-- Non-negativity and unit upper bound `0 \le P_m(a, s) \le 1` for `timeDepFinalSizeProb`. -/
theorem timeDepFinalSizeProb_mem_Icc {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t) (hv : ∀ t, v t ≤ r) (m a s : ℕ) :
    0 ≤ timeDepFinalSizeProb N r beta w v m a s ∧
      timeDepFinalSizeProb N r beta w v m a s ≤ 1 := by
  induction h : a + 2 * s using Nat.strong_induction_on generalizing a s with
  | _ k ih =>
    rcases a with _ | a <;> rcases s with _ | s
    · rw [timeDepFinalSizeProb]; split_ifs <;> norm_num
    · rw [timeDepFinalSizeProb]; split_ifs <;> norm_num
    · rw [timeDepFinalSizeProb]; exact ih (a + 2 * 0) (by omega) a 0 rfl
    · rw [timeDepFinalSizeProb]
      obtain ⟨hinf, hrec, hsum, _, _⟩ := td_sarvProb_props hN hr hbeta hw hv
        (sarvStepIndex N (a + 1) (s + 1) / r) (s + 1)
      obtain ⟨h1_lo, h1_hi⟩ := ih (a + 2 + 2 * s) (by omega) (a + 2) s rfl
      obtain ⟨h2_lo, h2_hi⟩ := ih (a + 2 * (s + 1)) (by omega) a (s + 1) rfl
      exact ⟨add_nonneg (mul_nonneg hinf h1_lo) (mul_nonneg hrec h2_lo), by nlinarith⟩

/-- Normalization of the time-dependent final size distribution:
`\sum_{m=0}^N P_m(a, s) = 1` for every state `(a, s)` with `a + s \le N`. -/
theorem sum_timeDepFinalSizeProb_eq_one {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t) (hv : ∀ t, v t ≤ r)
    {a s : ℕ} (has : a + s ≤ N) :
    ∑ m ∈ Finset.range (N + 1), timeDepFinalSizeProb N r beta w v m a s = 1 := by
  revert has
  induction h : a + 2 * s using Nat.strong_induction_on generalizing a s with
  | _ k ih =>
    intro has
    rcases a with _ | a <;> rcases s with _ | s
    · simp only [timeDepFinalSizeProb]
      rw [Finset.sum_eq_single N]
      · simp
      · intro m hm _; have hmN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        exact ite_eq_right (by rintro ⟨heq, _⟩; omega)
      · simp
    · simp only [timeDepFinalSizeProb]
      rw [Finset.sum_eq_single (N - (s + 1))]
      · exact ite_eq_left ⟨by omega, Nat.sub_le N _⟩
      · intro m hm _; have hmN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        exact ite_eq_right (by rintro ⟨heq, _⟩; omega)
      · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
    · simp only [timeDepFinalSizeProb]; exact ih (a + 2 * 0) (by omega) rfl (by omega)
    · simp only [timeDepFinalSizeProb]
      have ih1 := ih (a + 2 + 2 * s) (by omega) rfl (by omega)
      have ih2 := ih (a + 2 * (s + 1)) (by omega) rfl (by omega)
      obtain ⟨_, _, hsum, _, _⟩ := td_sarvProb_props hN hr hbeta hw hv
        (sarvStepIndex N (a + 1) (s + 1) / r) (s + 1)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ih1, ih2, mul_one]
      exact hsum

/-! ### 4. Inhomogeneous Markov Chain Shift Helpers and Final-Size Coupling -/

private lemma inhomMarkovChainLaw_congr_kernel {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) {κ₁ κ₂ : ℕ → Kernel X X}
    (h₁ : ∀ n, IsMarkovKernel (κ₁ n)) (h₂ : ∀ n, IsMarkovKernel (κ₂ n))
    (h : κ₁ = κ₂) :
    @ProbabilityTheory.inhomMarkovChainLaw X _ μ₀ κ₁ h₁ =
      @ProbabilityTheory.inhomMarkovChainLaw X _ μ₀ κ₂ h₂ := by
  subst h; rfl

private lemma td_law_shift_eq {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r) (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t)
    (hv : ∀ t, v t ≤ r) (x : SARVState N)
    {κ₁ : ℕ → Kernel (SARVState N) (SARVState N)} (h₁ : ∀ i, IsMarkovKernel (κ₁ i))
    (j₂ : ℕ) (h : κ₁ = fun i ↦ timeDepSarvKernel N r beta w v (j₂ + i)) :
    @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _ (Measure.dirac x) κ₁ h₁ =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _ (Measure.dirac x)
        (fun i ↦ timeDepSarvKernel N r beta w v (j₂ + i))
        (fun i ↦ isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv (j₂ + i)) := by
  subst h; rfl

private lemma inhomMarkovChainLaw_shift_map_prefix_succ {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) [SFinite μ₀]
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)] (k n : ℕ) :
    ((ProbabilityTheory.inhomMarkovChainLaw μ₀ κ).map (fun ω j ↦ ω (j + k))).map
        (fun ω : ℕ → X ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))) =
      (((ProbabilityTheory.inhomMarkovChainLaw μ₀ κ).map (fun ω j ↦ ω (j + k))).map
        (fun ω : ℕ → X ↦ fun i : Fin (n + 1) ↦ ω i.1)) ⊗ₘ
        (κ (n + k)).comap (fun w : Fin (n + 1) → X ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n)) := by
  let g : ((_ : ↥(Finset.Iic (n + k))) → X) → Fin (n + 1) → X :=
    fun u i ↦ u ⟨i.1 + k, Finset.mem_Iic.2 (Nat.add_le_add_right (Nat.lt_succ_iff.1 i.2) k)⟩
  have hg : Measurable g := by fun_prop
  have hlast : Measurable fun w : Fin (n + 1) → X ↦ w (Fin.last n) :=
    measurable_pi_apply (Fin.last n)
  have hstep : ProbabilityTheory.inhomMarkovStep κ (n + k) =
      ((κ (n + k)).comap (fun w : Fin (n + 1) → X ↦ w (Fin.last n)) hlast).comap g hg := by
    ext u s _; simp [ProbabilityTheory.inhomMarkovStep_def, Kernel.comap_apply, g]
  have hshift : Measurable (fun (ω : ℕ → X) j ↦ ω (j + k)) := by fun_prop
  have hmap : Measurable (Prod.map g (id : X → X)) := hg.prodMap measurable_id
  have hcomp_lhs :
      (fun ω : ℕ → X ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))) ∘
        (fun (ω : ℕ → X) j ↦ ω (j + k)) =
      Prod.map g (id : X → X) ∘
        (fun ω : ℕ → X ↦ (Preorder.frestrictLe (n + k) ω, ω (n + k + 1))) := by
    funext ω; simp [g, Prod.map, Nat.add_right_comm]
  have hcomp_rhs :
      (fun (ω : ℕ → X) (i : Fin (n + 1)) ↦ ω i.1) ∘ (fun (ω : ℕ → X) j ↦ ω (j + k)) =
      g ∘ Preorder.frestrictLe (n + k) := rfl
  have hpair : Measurable (fun ω : ℕ → X ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))) := by
    fun_prop
  have hpre : Measurable (fun (ω : ℕ → X) (i : Fin (n + 1)) ↦ ω i.1) := by fun_prop
  calc ((ProbabilityTheory.inhomMarkovChainLaw μ₀ κ).map (fun ω j ↦ ω (j + k))).map
        (fun ω : ℕ → X ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1)))
      = (ProbabilityTheory.inhomMarkovChainLaw μ₀ κ).map
          (Prod.map g (id : X → X) ∘
            (fun ω : ℕ → X ↦ (Preorder.frestrictLe (n + k) ω, ω (n + k + 1)))) := by
        rw [Measure.map_map hpair hshift, hcomp_lhs]
    _ = ((ProbabilityTheory.inhomMarkovChainLaw μ₀ κ).map
          (fun ω : ℕ → X ↦ (Preorder.frestrictLe (n + k) ω, ω (n + k + 1)))).map
          (Prod.map g (id : X → X)) := by
        rw [Measure.map_map hmap (by fun_prop)]
    _ = (((ProbabilityTheory.inhomMarkovChainLaw μ₀ κ).map (Preorder.frestrictLe (n + k))) ⊗ₘ
          ProbabilityTheory.inhomMarkovStep κ (n + k)).map (Prod.map g (id : X → X)) := by
        rw [ProbabilityTheory.inhomMarkovChainLaw_def,
          Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite]
    _ = ((ProbabilityTheory.inhomMarkovChainLaw μ₀ κ).map (Preorder.frestrictLe (n + k))).map g ⊗ₘ
          (κ (n + k)).comap (fun w : Fin (n + 1) → X ↦ w (Fin.last n)) hlast := by
        rw [hstep]; exact Measure.map_prodMap_compProd_comap _ _ hg
    _ = (((ProbabilityTheory.inhomMarkovChainLaw μ₀ κ).map (fun ω j ↦ ω (j + k))).map
          (fun ω : ℕ → X ↦ fun i : Fin (n + 1) ↦ ω i.1)) ⊗ₘ
          (κ (n + k)).comap (fun w : Fin (n + 1) → X ↦ w (Fin.last n)) hlast := by
        rw [Measure.map_map hpre hshift, hcomp_rhs,
          ← Measure.map_map hg (Preorder.measurable_frestrictLe (n + k))]

private lemma inhomMarkovChainLaw_map_shift {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) [IsFiniteMeasure μ₀]
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)] :
    (ProbabilityTheory.inhomMarkovChainLaw μ₀ κ).map (fun ω j ↦ ω (j + 1)) =
      ProbabilityTheory.inhomMarkovChainLaw (κ 0 ∘ₘ μ₀) (fun n ↦ κ (n + 1)) := by
  let μ := (ProbabilityTheory.inhomMarkovChainLaw μ₀ κ).map (fun ω j ↦ ω (j + 1))
  let ν := ProbabilityTheory.inhomMarkovChainLaw (κ 0 ∘ₘ μ₀) (fun n ↦ κ (n + 1))
  have hshift : Measurable (fun (ω : ℕ → X) j ↦ ω (j + 1)) := by fun_prop
  have h0 : μ.map (fun ω ↦ ω 0) = ν.map (fun ω ↦ ω 0) := by
    have hcomp0 : (fun ω : ℕ → X ↦ ω 0) ∘ (fun (ω : ℕ → X) j ↦ ω (j + 1)) =
        fun ω ↦ ω 1 := rfl
    rw [Measure.map_map (measurable_pi_apply 0) hshift, hcomp0,
      ProbabilityTheory.inhomMarkovChainLaw_map_eval_succ,
      ProbabilityTheory.inhomMarkovChainLaw_map_eval_zero,
      ProbabilityTheory.inhomMarkovChainLaw_map_eval_zero]
  have hpre : ∀ n : ℕ, μ.map (fun ω (i : Fin (n + 1)) ↦ ω i.1) =
      ν.map (fun ω (i : Fin (n + 1)) ↦ ω i.1) := by
    intro n
    induction n with
    | zero =>
      have hc : (fun (ω : ℕ → X) (i : Fin 1) ↦ ω i.1) =
          (fun (a : X) (_ : Fin 1) ↦ a) ∘ (fun ω : ℕ → X ↦ ω 0) := by
        funext ω i; simp [Fin.fin_one_eq_zero i]
      have hconst : Measurable (fun (a : X) (_ : Fin 1) ↦ a) :=
        Measurable.of_eval (fun _ ↦ measurable_id)
      rw [hc, ← Measure.map_map hconst (measurable_pi_apply 0),
        ← Measure.map_map hconst (measurable_pi_apply 0), h0]
    | succ n ih =>
      have hc : (fun (ω : ℕ → X) (i : Fin (n + 2)) ↦ ω i.1) =
          (fun p : (Fin (n + 1) → X) × X ↦ Fin.snoc p.1 p.2) ∘
            (fun ω : ℕ → X ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))) := by
        funext ω i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      have hsnoc : Measurable
          fun p : (Fin (n + 1) → X) × X ↦ (Fin.snoc p.1 p.2 : Fin (n + 2) → X) :=
        measurable_pi_iff.2 fun i ↦ Fin.lastCases (by simp only [Fin.snoc_last]; fun_prop)
          (fun j ↦ by simp only [Fin.snoc_castSucc]; fun_prop) i
      have hp : Measurable (fun ω : ℕ → X ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))) := by
        fun_prop
      rw [hc, ← Measure.map_map hsnoc hp, ← Measure.map_map hsnoc hp]
      congr 1
      have h1 := inhomMarkovChainLaw_shift_map_prefix_succ (κ 0 ∘ₘ μ₀) (fun n ↦ κ (n + 1)) 0 n
      rw [show (fun (ω : ℕ → X) j ↦ ω (j + 0)) = id from rfl, Measure.map_id] at h1
      simp only [add_zero] at h1
      rw [inhomMarkovChainLaw_shift_map_prefix_succ μ₀ κ 1 n, ih, h1]
  refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n ↦ ?_
  have hc : TauCeti.Probability.prefixProj X n =
      (fun (w : Fin (n + 1) → X) (i : Fin n) ↦ w i.castSucc) ∘
        (fun ω (i : Fin (n + 1)) ↦ ω i.1) := by funext ω i; simp
  have hdrop : Measurable (fun (w : Fin (n + 1) → X) (i : Fin n) ↦ w i.castSucc) := by fun_prop
  have hpre_m : Measurable (fun (ω : ℕ → X) (i : Fin (n + 1)) ↦ ω i.1) := by fun_prop
  rw [hc, ← Measure.map_map hdrop hpre_m, ← Measure.map_map hdrop hpre_m, hpre n]

private lemma inhomMarkovChainLaw_bind_dirac
    {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (μ₀ : Measure X)
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)]
    {E : Set (ℕ → X)} (hE : MeasurableSet E) :
    ProbabilityTheory.inhomMarkovChainLaw μ₀ κ E =
      ∑' z : X, μ₀ {z} * ProbabilityTheory.inhomMarkovChainLaw (Measure.dirac z) κ E := by
  let e : X ≃ᵐ ((_ : ↥(Finset.Iic (0 : ℕ))) → X) :=
    (MeasurableEquiv.piUnique fun _ : ↥(Finset.Iic (0 : ℕ)) ↦ X).symm
  let K : Kernel X (ℕ → X) :=
    (Kernel.traj (X := fun _ ↦ X) (ProbabilityTheory.inhomMarkovStep κ) 0).comap e e.measurable
  have hlaw : ProbabilityTheory.inhomMarkovChainLaw μ₀ κ = μ₀.bind K := by
    rw [ProbabilityTheory.inhomMarkovChainLaw_def, Kernel.trajMeasure,
      Measure.bind_map e.measurable.aemeasurable (Kernel.measurable _).aemeasurable]; rfl
  have hK : ∀ z : X, K z = ProbabilityTheory.inhomMarkovChainLaw (Measure.dirac z) κ := fun z ↦ by
    rw [ProbabilityTheory.inhomMarkovChainLaw_def, Kernel.trajMeasure,
      Measure.map_dirac' e.measurable, Measure.dirac_bind (Kernel.measurable _)]
    exact Kernel.comap_apply _ e.measurable z
  rw [hlaw, Measure.bind_apply hE K.aemeasurable, lintegral_countable']
  refine tsum_congr fun z ↦ ?_; rw [hK z, mul_comm]

private lemma inhomMarkovChainLaw_dirac_shift_apply
    {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)] (x : X)
    {E : Set (ℕ → X)} (hE : MeasurableSet E) :
    ProbabilityTheory.inhomMarkovChainLaw (Measure.dirac x) κ
        {w | (fun j ↦ w (j + 1)) ∈ E} =
      ∑' z : X,
        κ 0 x {z} * ProbabilityTheory.inhomMarkovChainLaw (Measure.dirac z)
          (fun n ↦ κ (n + 1)) E := by
  have hm : Measurable (fun (w : ℕ → X) j ↦ w (j + 1)) := by fun_prop
  change (ProbabilityTheory.inhomMarkovChainLaw (Measure.dirac x) κ)
    ((fun (w : ℕ → X) j ↦ w (j + 1)) ⁻¹' E) = _
  rw [← Measure.map_apply hm hE, inhomMarkovChainLaw_map_shift,
    Measure.dirac_bind (Kernel.measurable _),
    inhomMarkovChainLaw_bind_dirac (κ 0 x) (fun n ↦ κ (n + 1)) hE]

private lemma inhomMarkovChainLaw_dirac_ae_apply_zero
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)] (x₀ : X) :
    ∀ᵐ ω ∂(ProbabilityTheory.inhomMarkovChainLaw (Measure.dirac x₀) κ), ω 0 = x₀ := by
  rw [ae_iff]
  have hmeas : MeasurableSet ({x₀}ᶜ : Set X) := (measurableSet_singleton x₀).compl
  change ProbabilityTheory.inhomMarkovChainLaw (Measure.dirac x₀) κ
    ((fun ω : ℕ → X ↦ ω 0) ⁻¹' {x₀}ᶜ) = 0
  rw [← Measure.map_apply (measurable_pi_apply 0) hmeas,
    ProbabilityTheory.inhomMarkovChainLaw_map_eval_zero, Measure.dirac_apply' _ hmeas]; simp

private lemma inhomMarkovChainLaw_dirac_eval_eq_ite_of_absorbing
    {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] [DecidableEq X]
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)] (x₀ : X)
    (habs : ∀ n, κ n x₀ = Measure.dirac x₀) (n : ℕ) (y : X) :
    ProbabilityTheory.inhomMarkovChainLaw (Measure.dirac x₀) κ {ω | ω n = y} =
      if x₀ = y then 1 else 0 := by
  induction n generalizing κ with
  | zero =>
    have h0 := inhomMarkovChainLaw_dirac_ae_apply_zero κ x₀
    have hcongr : ProbabilityTheory.inhomMarkovChainLaw (Measure.dirac x₀) κ
        {ω | ω 0 = y} =
      ProbabilityTheory.inhomMarkovChainLaw (Measure.dirac x₀) κ {ω | x₀ = y} := by
      refine measure_congr ?_
      filter_upwards [h0] with ω hω; simp [hω]
    rw [hcongr]; by_cases hxy : x₀ = y <;> simp [hxy]
  | succ n ihn =>
    change ProbabilityTheory.inhomMarkovChainLaw (Measure.dirac x₀) κ
      {ω | (fun j ↦ ω (j + 1)) ∈ {ω | ω n = y}} = _
    rw [inhomMarkovChainLaw_dirac_shift_apply κ x₀
      (measurableSet_eq_fun (measurable_pi_apply n) measurable_const)]
    have hdirac : ∀ z : X, κ 0 x₀ {z} = if z = x₀ then 1 else 0 := fun z ↦ by
      rw [habs 0, Measure.dirac_apply' _ (measurableSet_singleton z)]
      by_cases hzx : z = x₀ <;> simp [hzx]
    simp_rw [hdirac, ite_mul, one_mul, zero_mul, tsum_ite_eq]
    exact ihn (fun k ↦ κ (k + 1)) (fun k ↦ habs (k + 1))

private lemma timeDepFinalSizeProb_eq_inhomMarkovChainLaw_absorption_zero
    {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t) (hv : ∀ t, v t ≤ r)
    {m s : ℕ} (hm : m ≤ N) (has : 0 + s ≤ N) (j₀ : ℕ) :
    ENNReal.ofReal (timeDepFinalSizeProb N r beta w v m 0 s) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(0, s), has⟩ : SARVState N))
        (fun k ↦ timeDepSarvKernel N r beta w v (j₀ + k))
        (fun k ↦ isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv (j₀ + k))
        {ω | ω (0 + 2 * s) = ⟨(0, N - m), by omega⟩} := by
  let κ := fun k ↦ timeDepSarvKernel N r beta w v (j₀ + k)
  have hκ : ∀ k, IsMarkovKernel (κ k) := fun k ↦
    isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv (j₀ + k)
  let x₀ : SARVState N := ⟨(0, s), has⟩
  have habs : ∀ k, κ k x₀ = Measure.dirac x₀ := fun k ↦
    timeDepSarvKernel_apply_zero N r beta w v (j₀ + k) s has
  rw [inhomMarkovChainLaw_dirac_eval_eq_ite_of_absorbing κ x₀ habs (0 + 2 * s)
    ⟨(0, N - m), by omega⟩, timeDepFinalSizeProb_zero]
  simp only [x₀, Subtype.mk.injEq, Prod.mk.injEq, true_and]
  by_cases hNm : s = N - m <;> simp [hNm, hm]

private lemma timeDepFinalSizeProb_eq_inhomMarkovChainLaw_absorption_succ_zero
    {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t) (hv : ∀ t, v t ≤ r)
    {m a : ℕ} (has : a + 1 + 0 ≤ N)
    (hih : ENNReal.ofReal (timeDepFinalSizeProb N r beta w v m a 0) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a, 0), by omega⟩ : SARVState N))
        (fun i ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N (a + 1) 0 + (i + 1)))
        (fun i ↦ isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv
          (sarvStepIndex N (a + 1) 0 + (i + 1)))
        {ω | ω a = ⟨(0, N - m), by omega⟩}) :
    ENNReal.ofReal (timeDepFinalSizeProb N r beta w v m (a + 1) 0) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a + 1, 0), has⟩ : SARVState N))
        (fun k ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N (a + 1) 0 + k))
        (fun k ↦ isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv
          (sarvStepIndex N (a + 1) 0 + k))
        {ω | ω (a + 1 + 2 * 0) = ⟨(0, N - m), by omega⟩} := by
  let κ := fun i ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N (a + 1) 0 + i)
  have hκ : ∀ i, IsMarkovKernel (κ i) := fun i ↦
    isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv (sarvStepIndex N (a + 1) 0 + i)
  let x₀ : SARVState N := ⟨(a + 1, 0), has⟩
  let x₁ : SARVState N := ⟨(a, 0), by omega⟩
  have hE : MeasurableSet {ω : ℕ → SARVState N | ω a = ⟨(0, N - m), by omega⟩} :=
    measurableSet_eq_fun (measurable_pi_apply a) measurable_const
  change ENNReal.ofReal (timeDepFinalSizeProb N r beta w v m (a + 1) 0) =
    @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _ (Measure.dirac x₀) κ hκ
      {ω | (fun j ↦ ω (j + 1)) ∈ {ω | ω a = ⟨(0, N - m), by omega⟩}}
  rw [timeDepFinalSizeProb_succ_zero, inhomMarkovChainLaw_dirac_shift_apply κ x₀ hE]
  have hdirac : ∀ z : SARVState N, κ 0 x₀ {z} = if z = x₁ then 1 else 0 := fun z ↦ by
    simp [κ, x₀, x₁, timeDepSarvKernel_apply_succ_zero, Pi.single_apply, eq_comm]
  simp_rw [hdirac, ite_mul, one_mul, zero_mul, tsum_ite_eq]; exact hih

private lemma timeDepFinalSizeProb_eq_inhomMarkovChainLaw_absorption_succ_succ
    {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t) (hv : ∀ t, v t ≤ r)
    {m a s : ℕ} (has : a + 1 + (s + 1) ≤ N)
    (ih1 : ENNReal.ofReal (timeDepFinalSizeProb N r beta w v m (a + 2) s) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a + 2, s), by omega⟩ : SARVState N))
        (fun i ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N (a + 1) (s + 1) + (i + 1)))
        (fun i ↦ isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv
          (sarvStepIndex N (a + 1) (s + 1) + (i + 1)))
        {ω | ω (a + 2 + 2 * s) = ⟨(0, N - m), by omega⟩})
    (ih2 : ENNReal.ofReal (timeDepFinalSizeProb N r beta w v m a (s + 1)) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a, s + 1), by omega⟩ : SARVState N))
        (fun i ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N (a + 1) (s + 1) + (i + 1)))
        (fun i ↦ isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv
          (sarvStepIndex N (a + 1) (s + 1) + (i + 1)))
        {ω | ω (a + 2 + 2 * s) = ⟨(0, N - m), by omega⟩}) :
    ENNReal.ofReal (timeDepFinalSizeProb N r beta w v m (a + 1) (s + 1)) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a + 1, s + 1), has⟩ : SARVState N))
        (fun k ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N (a + 1) (s + 1) + k))
        (fun k ↦ isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv
          (sarvStepIndex N (a + 1) (s + 1) + k))
        {ω | ω (a + 1 + 2 * (s + 1)) = ⟨(0, N - m), by omega⟩} := by
  let j := sarvStepIndex N (a + 1) (s + 1)
  let κ := fun i ↦ timeDepSarvKernel N r beta w v (j + i)
  have hκ : ∀ i, IsMarkovKernel (κ i) := fun i ↦
    isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv (j + i)
  let x₀ : SARVState N := ⟨(a + 1, s + 1), has⟩
  let x₁ : SARVState N := ⟨(a + 2, s), by omega⟩
  let x₂ : SARVState N := ⟨(a, s + 1), by omega⟩
  have hE : MeasurableSet
      {ω : ℕ → SARVState N | ω (a + 2 + 2 * s) = ⟨(0, N - m), by omega⟩} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  rw [show a + 1 + 2 * (s + 1) = a + 2 + 2 * s + 1 by omega]
  change ENNReal.ofReal (timeDepFinalSizeProb N r beta w v m (a + 1) (s + 1)) =
    @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _ (Measure.dirac x₀) κ hκ
      {ω | (fun i ↦ ω (i + 1)) ∈ {ω | ω (a + 2 + 2 * s) = ⟨(0, N - m), by omega⟩}}
  rw [timeDepFinalSizeProb_succ_succ, inhomMarkovChainLaw_dirac_shift_apply κ x₀ hE]
  set tj := j / r
  set lam_j := beta tj / (r : ℝ)
  set alpha_j := w tj / (r : ℝ)
  set theta_j := v tj / (r : ℝ)
  obtain ⟨hinf, hrec, _, _, _⟩ := td_sarvProb_props hN hr hbeta hw hv tj (s + 1)
  have hdirac : ∀ z : SARVState N, κ 0 x₀ {z} =
      (if z = x₁ then ENNReal.ofReal (sarvInfProb N lam_j alpha_j theta_j (s + 1)) else 0) +
      (if z = x₂ then ENNReal.ofReal (sarvRecProb N lam_j alpha_j theta_j (s + 1)) else 0) :=
    fun z ↦ by
      simp [κ, x₀, x₁, x₂, tj, lam_j, alpha_j, theta_j,
        timeDepSarvKernel_apply_succ_succ, Pi.single_apply, eq_comm]
  simp_rw [hdirac, add_mul, tsum_add, ite_mul, zero_mul, tsum_ite_eq]
  obtain ⟨h1_lo, _⟩ := timeDepFinalSizeProb_mem_Icc hN hr hbeta hw hv m (a + 2) s
  obtain ⟨h2_lo, _⟩ := timeDepFinalSizeProb_mem_Icc hN hr hbeta hw hv m a (s + 1)
  rw [ENNReal.ofReal_add (mul_nonneg hinf h1_lo) (mul_nonneg hrec h2_lo),
    ENNReal.ofReal_mul hinf, ENNReal.ofReal_mul hrec, ← ih1, ← ih2]

/-- Exact coupling between `timeDepFinalSizeProb` and the canonical inhomogeneous trajectory
measure `ProbabilityTheory.inhomMarkovChainLaw`: for any state `(a, s)` reachable along active
SARV paths, `P_m(a, s)` equals the probability that the time-inhomogeneous SARV chain started at
`(a, s)` with transition kernels `k ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N a s + k)` is
absorbed at `(0, N - m)` by step `a + 2 s`. -/
theorem timeDepFinalSizeProb_eq_inhomMarkovChainLaw_absorption
    {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t) (hv : ∀ t, v t ≤ r)
    {m a s : ℕ} (hm : m ≤ N) (has : a + s ≤ N)
    (hvalid : 1 ≤ a → s ≤ N - 1 ∧ a - 1 ≤ 2 * (N - 1 - s)) :
    ENNReal.ofReal (timeDepFinalSizeProb N r beta w v m a s) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a, s), has⟩ : SARVState N))
        (fun k ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N a s + k))
        (fun k ↦ isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv
          (sarvStepIndex N a s + k))
        {ω | ω (a + 2 * s) = ⟨(0, N - m), by omega⟩} := by
  revert has hvalid
  induction h : a + 2 * s using Nat.strong_induction_on generalizing a s with
  | _ k ih =>
    intro has hvalid
    rcases a with _ | a
    · rw [← h]
      exact timeDepFinalSizeProb_eq_inhomMarkovChainLaw_absorption_zero hN hr hbeta hw hv
        hm has (sarvStepIndex N 0 s)
    · obtain ⟨hs_le, ha_le⟩ := hvalid (by omega)
      rcases s with _ | s
      · rw [← h]
        refine timeDepFinalSizeProb_eq_inhomMarkovChainLaw_absorption_succ_zero hN hr hbeta hw hv
          has ?_
        rcases a with _ | a
        · rw [td_law_shift_eq hN hr hbeta hw hv _ _ (sarvStepIndex N 1 0 + 1)
            (by funext i; congr 1; simp only [sarvStepIndex]; omega)]
          exact timeDepFinalSizeProb_eq_inhomMarkovChainLaw_absorption_zero hN hr hbeta hw hv
            hm (by omega : 0 + 0 ≤ N) (sarvStepIndex N 1 0 + 1)
        · rw [td_law_shift_eq hN hr hbeta hw hv _ _ (sarvStepIndex N (a + 1) 0)
            (by funext i; congr 1; simp only [sarvStepIndex]; omega)]
          exact ih (a + 1 + 2 * 0) (by omega) rfl (by omega : a + 1 + 0 ≤ N)
            (fun _ ↦ ⟨hs_le, by omega⟩)
      · rw [← h]
        refine timeDepFinalSizeProb_eq_inhomMarkovChainLaw_absorption_succ_succ hN hr hbeta hw hv
          has ?_ ?_
        · rw [td_law_shift_eq hN hr hbeta hw hv _ _ (sarvStepIndex N (a + 2) s)
            (by funext i; congr 1; simp only [sarvStepIndex]; omega)]
          exact ih (a + 2 + 2 * s) (by omega) rfl (by omega : a + 2 + s ≤ N)
            (fun _ ↦ ⟨by omega, by omega⟩)
        · rw [show a + 2 + 2 * s = a + 2 * (s + 1) from by omega]
          rcases a with _ | a
          · rw [td_law_shift_eq hN hr hbeta hw hv _ _ (sarvStepIndex N 1 (s + 1) + 1)
              (by funext i; congr 1; simp only [sarvStepIndex]; omega)]
            exact timeDepFinalSizeProb_eq_inhomMarkovChainLaw_absorption_zero hN hr hbeta hw hv
              hm (by omega : 0 + (s + 1) ≤ N) (sarvStepIndex N 1 (s + 1) + 1)
          · rw [td_law_shift_eq hN hr hbeta hw hv _ _ (sarvStepIndex N (a + 1) (s + 1))
              (by funext i; congr 1; simp only [sarvStepIndex]; omega)]
            exact ih (a + 1 + 2 * (s + 1)) (by omega) rfl (by omega : a + 1 + (s + 1) ≤ N)
              (fun _ ↦ ⟨hs_le, by omega⟩)

/-- Initial-state corollary of `timeDepFinalSizeProb_eq_inhomMarkovChainLaw_absorption` at
`(1, N - 1)`, directly coupling `P_m(1, N - 1)` to `inhomMarkovChainLaw` with transition kernel
family `timeDepSarvKernel N r beta w v`. -/
theorem timeDepFinalSizeProb_init_eq_inhomMarkovChainLaw
    {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t) (hv : ∀ t, v t ≤ r)
    {m : ℕ} (hm : m ≤ N) :
    ENNReal.ofReal (timeDepFinalSizeProb N r beta w v m 1 (N - 1)) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(1, N - 1), by omega⟩ : SARVState N))
        (timeDepSarvKernel N r beta w v)
        (isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv)
        {ω | ω (2 * N - 1) = ⟨(0, N - m), by omega⟩} := by
  have hmain := timeDepFinalSizeProb_eq_inhomMarkovChainLaw_absorption
    hN hr hbeta hw hv hm (by omega : 1 + (N - 1) ≤ N) (fun _ ↦ ⟨le_rfl, by simp⟩)
  have hidx : (fun k ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N 1 (N - 1) + k)) =
      timeDepSarvKernel N r beta w v := by funext k; simp [sarvStepIndex]
  have hstep : 1 + 2 * (N - 1) = 2 * N - 1 := by omega
  rw [inhomMarkovChainLaw_congr_kernel _ _ (isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv)
    hidx] at hmain; simpa [hstep] using hmain

/-! ### 5. Time-Dependent Maximum Size Distribution (Eq. (14)) -/

private lemma sum_range_shift_eq_sum_Icc_td (a s : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (s + 1), f (a + 2 + i) =
      ∑ k ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)), f k :=
  Finset.sum_bij (fun i _ ↦ a + 2 + i)
    (fun _ hi ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - (a + 2), Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
      by rw [Finset.mem_Icc] at hk; omega⟩)
    (fun _ _ ↦ rfl)

/-- Time-dependent maximum size recurrence (Eq. (14)) combined with the Algorithm 4
diagonal boundary condition `Q_a(a, s) = 1 - \sum_{m=a+1}^{a+s} Q_m(a, s)`. -/
noncomputable def timeDepMaxSizeProb (N r : ℕ) (beta w v : ℕ → ℝ) (m a s : ℕ) : ℝ :=
  match a, s with
  | 0, _ => if m = 0 then 1 else 0
  | a + 1, 0 => if m = a + 1 then 1 else 0
  | a + 1, s + 1 =>
    if m < a + 1 ∨ a + 1 + (s + 1) < m then 0
    else if m = a + 1 then
      1 - ∑ i ∈ Finset.range (s + 1),
        timeDepMaxSizeProb N r beta w v (a + 2 + i) (a + 1) (s + 1)
    else
      let tj := sarvStepIndex N (a + 1) (s + 1) / r
      let lam_j := beta tj / (r : ℝ)
      let alpha_j := w tj / (r : ℝ)
      let theta_j := v tj / (r : ℝ)
      sarvInfProb N lam_j alpha_j theta_j (s + 1) *
        timeDepMaxSizeProb N r beta w v m (a + 2) s +
      sarvRecProb N lam_j alpha_j theta_j (s + 1) *
        timeDepMaxSizeProb N r beta w v m a (s + 1)
termination_by (a + 2 * s, if m = a then 1 else 0)
decreasing_by
  all_goals
    first
    | exact Prod.Lex.right _ (by split_ifs <;> omega)
    | exact Prod.Lex.left _ _ (by omega)

/-- Boundary equation for `timeDepMaxSizeProb` at `a = 0`. -/
theorem timeDepMaxSizeProb_zero (N r : ℕ) (beta w v : ℕ → ℝ) (m s : ℕ) :
    timeDepMaxSizeProb N r beta w v m 0 s = if m = 0 then 1 else 0 := by
  rw [timeDepMaxSizeProb]

/-- Boundary equation for `timeDepMaxSizeProb` at `s = 0` and `a + 1`. -/
theorem timeDepMaxSizeProb_succ_zero (N r : ℕ) (beta w v : ℕ → ℝ) (m a : ℕ) :
    timeDepMaxSizeProb N r beta w v m (a + 1) 0 = if m = a + 1 then 1 else 0 := by
  rw [timeDepMaxSizeProb]

/-- Recurrence and boundary equation for `timeDepMaxSizeProb` at `(a + 1, s + 1)` (Eq. (14)
and Algorithm 4). -/
theorem timeDepMaxSizeProb_succ_succ (N r : ℕ) (beta w v : ℕ → ℝ) (m a s : ℕ) :
    timeDepMaxSizeProb N r beta w v m (a + 1) (s + 1) =
      if m < a + 1 ∨ a + 1 + (s + 1) < m then 0
      else if m = a + 1 then
        1 - ∑ i ∈ Finset.range (s + 1),
          timeDepMaxSizeProb N r beta w v (a + 2 + i) (a + 1) (s + 1)
      else
        let tj := sarvStepIndex N (a + 1) (s + 1) / r
        let lam_j := beta tj / (r : ℝ)
        let alpha_j := w tj / (r : ℝ)
        let theta_j := v tj / (r : ℝ)
        sarvInfProb N lam_j alpha_j theta_j (s + 1) *
          timeDepMaxSizeProb N r beta w v m (a + 2) s +
        sarvRecProb N lam_j alpha_j theta_j (s + 1) *
          timeDepMaxSizeProb N r beta w v m a (s + 1) := by
  rw [timeDepMaxSizeProb]

/-- Support bound (Eq. (10), fifth clause) for `timeDepMaxSizeProb`:
`Q_m(a, s) = 0` whenever `m < a` or `a + s < m`. -/
theorem timeDepMaxSizeProb_zero_of_outside (N r : ℕ) (beta w v : ℕ → ℝ) {m a s : ℕ}
    (hout : m < a ∨ a + s < m) :
    timeDepMaxSizeProb N r beta w v m a s = 0 := by
  rcases a with _ | a <;> rcases s with _ | s
  · rw [timeDepMaxSizeProb]; exact ite_eq_right (by omega)
  · rw [timeDepMaxSizeProb]; exact ite_eq_right (by omega)
  · rw [timeDepMaxSizeProb]; exact ite_eq_right (by omega)
  · rw [timeDepMaxSizeProb]; exact ite_eq_left hout

/-- Normalization of the time-dependent maximum size distribution:
`\sum_{m = a}^{a + s} Q_m(a, s) = 1` for every `(a, s)`. -/
theorem sum_timeDepMaxSizeProb_eq_one (N r : ℕ) (beta w v : ℕ → ℝ) (a s : ℕ) :
    ∑ m ∈ Finset.Icc a (a + s), timeDepMaxSizeProb N r beta w v m a s = 1 := by
  rcases a with _ | a <;> rcases s with _ | s
  · simp [timeDepMaxSizeProb]
  · simp only [zero_add, timeDepMaxSizeProb]
    rw [Finset.sum_eq_single 0 (fun m _ hm ↦ by simp [hm]) (by simp)]; simp
  · simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, timeDepMaxSizeProb, ↓reduceIte]
  · have hsplit : Finset.Icc (a + 1) (a + 1 + (s + 1)) =
        insert (a + 1) (Finset.Icc (a + 2) (a + 1 + (s + 1))) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hdiag : timeDepMaxSizeProb N r beta w v (a + 1) (a + 1) (s + 1) =
        1 - ∑ k ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
          timeDepMaxSizeProb N r beta w v k (a + 1) (s + 1) := by
      rw [timeDepMaxSizeProb, ite_eq_right (by omega), ite_eq_left rfl,
        sum_range_shift_eq_sum_Icc_td a s
          (fun k ↦ timeDepMaxSizeProb N r beta w v k (a + 1) (s + 1))]
    rw [hsplit, Finset.sum_insert (by simp), hdiag, sub_add_cancel]

/-- Complement identity used in Algorithm 4:
`Q_a(a, s) = 1 - \sum_{m = a + 1}^{a + s} Q_m(a, s)`. -/
theorem timeDepMaxSizeProb_diag_eq_one_sub_sum (N r : ℕ) (beta w v : ℕ → ℝ) (a s : ℕ) :
    timeDepMaxSizeProb N r beta w v a a s =
      1 - ∑ m ∈ Finset.Icc (a + 1) (a + s), timeDepMaxSizeProb N r beta w v m a s := by
  have htot := sum_timeDepMaxSizeProb_eq_one N r beta w v a s
  have hsplit : Finset.Icc a (a + s) = insert a (Finset.Icc (a + 1) (a + s)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at htot; linarith

/-- Non-negativity and unit upper bound `0 \le Q_m(a, s) \le 1` for `timeDepMaxSizeProb`. -/
theorem timeDepMaxSizeProb_mem_Icc {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t) (hv : ∀ t, v t ≤ r) (m a s : ℕ) :
    0 ≤ timeDepMaxSizeProb N r beta w v m a s ∧
      timeDepMaxSizeProb N r beta w v m a s ≤ 1 := by
  induction h : a + 2 * s using Nat.strong_induction_on generalizing m a s with
  | _ k ih =>
    rcases a with _ | a <;> rcases s with _ | s
    · rw [timeDepMaxSizeProb]; split_ifs <;> norm_num
    · rw [timeDepMaxSizeProb]; split_ifs <;> norm_num
    · rw [timeDepMaxSizeProb]; split_ifs <;> norm_num
    · set tj := sarvStepIndex N (a + 1) (s + 1) / r
      obtain ⟨hinf, hrec, hsum, _, _⟩ := td_sarvProb_props hN hr hbeta hw hv tj (s + 1)
      have hstep_off : ∀ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
          timeDepMaxSizeProb N r beta w v m' (a + 1) (s + 1) =
            sarvInfProb N (beta tj / (r : ℝ)) (w tj / (r : ℝ)) (v tj / (r : ℝ)) (s + 1) *
                timeDepMaxSizeProb N r beta w v m' (a + 2) s +
              sarvRecProb N (beta tj / (r : ℝ)) (w tj / (r : ℝ)) (v tj / (r : ℝ)) (s + 1) *
                timeDepMaxSizeProb N r beta w v m' a (s + 1) := by
        intro m' hm'; rw [Finset.mem_Icc] at hm'; rw [timeDepMaxSizeProb]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have htail_nonneg : 0 ≤ ∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
          timeDepMaxSizeProb N r beta w v m' (a + 1) (s + 1) :=
        Finset.sum_nonneg fun m' hm' ↦ by
          rw [hstep_off m' hm']
          exact add_nonneg
            (mul_nonneg hinf (ih (a + 2 + 2 * s) (by omega) m' (a + 2) s rfl).1)
            (mul_nonneg hrec (ih (a + 2 * (s + 1)) (by omega) m' a (s + 1) rfl).1)
      have htail_le : ∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
          timeDepMaxSizeProb N r beta w v m' (a + 1) (s + 1) ≤ 1 := by
        have hs1 : ∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
            timeDepMaxSizeProb N r beta w v m' (a + 2) s = 1 := by
          rw [show a + 1 + (s + 1) = a + 2 + s by omega, sum_timeDepMaxSizeProb_eq_one]
        have hs2 : ∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
            timeDepMaxSizeProb N r beta w v m' a (s + 1) ≤ 1 := by
          have hsub : Finset.Icc (a + 2) (a + 1 + (s + 1)) ⊆ Finset.Icc a (a + 1 + (s + 1)) :=
            Finset.Icc_subset_Icc (by omega) le_rfl
          have hle_big := Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun x _ _ ↦ (ih (a + 2 * (s + 1)) (by omega) x a (s + 1) rfl).1
          have hsplit_big : Finset.Icc a (a + 1 + (s + 1)) =
              insert (a + 1 + (s + 1)) (Finset.Icc a (a + (s + 1))) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit_big, Finset.sum_insert (by simp),
            timeDepMaxSizeProb_zero_of_outside N r beta w v (Or.inr (by omega)), zero_add,
            sum_timeDepMaxSizeProb_eq_one] at hle_big; exact hle_big
        rw [Finset.sum_congr rfl hstep_off, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hs1, mul_one]; nlinarith
      rw [timeDepMaxSizeProb]
      split_ifs with hout hdiag
      · norm_num
      · rw [sum_range_shift_eq_sum_Icc_td a s
          (fun k ↦ timeDepMaxSizeProb N r beta w v k (a + 1) (s + 1))]
        exact ⟨sub_nonneg.mpr htail_le, by linarith⟩
      · obtain ⟨h1_lo, h1_hi⟩ := ih (a + 2 + 2 * s) (by omega) m (a + 2) s rfl
        obtain ⟨h2_lo, h2_hi⟩ := ih (a + 2 * (s + 1)) (by omega) m a (s + 1) rfl
        exact ⟨add_nonneg (mul_nonneg hinf h1_lo) (mul_nonneg hrec h2_lo), by nlinarith⟩

/-! ### 6. Inhomogeneous Trajectory-Law Coupling for Maximum Size -/

private lemma sup_Icc_succ_td (f : ℕ → ℕ) (n : ℕ) :
    (Finset.Icc 0 (n + 1)).sup f = max (f 0) ((Finset.Icc 0 n).sup (fun j ↦ f (j + 1))) := by
  have hIcc : Finset.Icc 0 (n + 1) = insert 0 ((Finset.Icc 0 n).image (· + 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    refine ⟨fun ⟨_, hk⟩ ↦ ?_, by rintro (rfl | ⟨j, ⟨_, hj⟩, rfl⟩) <;> omega⟩
    rcases k with _ | k
    · exact Or.inl rfl
    · exact Or.inr ⟨k, ⟨Nat.zero_le _, by omega⟩, rfl⟩
  rw [hIcc, Finset.sup_insert, Finset.sup_image]; rfl

private lemma measurableSet_sup_Icc_eq_td {N : ℕ} (n m : ℕ) :
    MeasurableSet {w : ℕ → SARVState N | (Finset.Icc 0 n).sup (fun j ↦ (w j).1.1) = m} := by
  let proj : (ℕ → SARVState N) → (↥(Finset.Icc 0 n) → SARVState N) := fun w j ↦ w j.1
  have hfact : {w : ℕ → SARVState N | (Finset.Icc 0 n).sup (fun j ↦ (w j).1.1) = m} =
      proj ⁻¹' {v | (Finset.Icc 0 n).attach.sup (fun j ↦ (v j).1.1) = m} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hsup : (Finset.Icc 0 n).sup (fun j ↦ (w j).1.1) =
        (Finset.Icc 0 n).attach.sup (fun j ↦ (w j.1).1.1) := by
      conv_lhs => rw [← Finset.attach_map_val (s := Finset.Icc 0 n), Finset.sup_map]
      rfl
    rw [hsup]
  rw [hfact]
  exact (Measurable.of_eval fun j ↦ measurable_pi_apply j.1) MeasurableSet.of_discrete

private lemma timeDepMaxSizeProb_eq_inhomMarkovChainLaw_sup_zero
    {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t) (hv : ∀ t, v t ≤ r)
    {m s : ℕ} (has : 0 + s ≤ N) (j₀ : ℕ) :
    ENNReal.ofReal (timeDepMaxSizeProb N r beta w v m 0 s) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(0, s), has⟩ : SARVState N))
        (fun k ↦ timeDepSarvKernel N r beta w v (j₀ + k))
        (fun k ↦ isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv (j₀ + k))
        {ω | (Finset.Icc 0 (0 + 2 * s)).sup (fun j ↦ (ω j).1.1) = m} := by
  let κ := fun k ↦ timeDepSarvKernel N r beta w v (j₀ + k)
  have hκ : ∀ k, IsMarkovKernel (κ k) := fun k ↦
    isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv (j₀ + k)
  let x₀ : SARVState N := ⟨(0, s), has⟩
  have habs : ∀ k, κ k x₀ = Measure.dirac x₀ := fun k ↦
    timeDepSarvKernel_apply_zero N r beta w v (j₀ + k) s has
  have hae_j : ∀ j : ℕ,
      ∀ᵐ ω ∂(@ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _ (Measure.dirac x₀) κ hκ),
        ω j = x₀ := fun j ↦ by
    rw [ae_iff]
    have hmeas : MeasurableSet {ω : ℕ → SARVState N | ω j = x₀} :=
      measurableSet_eq_fun (measurable_pi_apply j) measurable_const
    have hc : {ω : ℕ → SARVState N | ω j = x₀}ᶜ = {ω : ℕ → SARVState N | ω j ≠ x₀} := rfl
    rw [← hc, prob_compl_eq_one_sub hmeas,
      inhomMarkovChainLaw_dirac_eval_eq_ite_of_absorbing κ x₀ habs j x₀,
      ite_eq_left rfl, tsub_self]
  have hae : ∀ᵐ ω ∂(@ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
      (Measure.dirac x₀) κ hκ), ∀ j ≤ 0 + 2 * s, ω j = x₀ := by
    have hall := (Finset.Iic (0 + 2 * s)).eventually_all.mpr fun j _ ↦ hae_j j
    filter_upwards [hall] with ω hω j hj; exact hω j (Finset.mem_Iic.mpr hj)
  rw [timeDepMaxSizeProb_zero]
  have hcongr : @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
      (Measure.dirac x₀) κ hκ {ω | (Finset.Icc 0 (0 + 2 * s)).sup (fun j ↦ (ω j).1.1) = m} =
    @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
      (Measure.dirac x₀) κ hκ {ω | (0 : ℕ) = m} := by
    refine measure_congr ?_
    filter_upwards [hae] with ω hω
    have hsup0 : (Finset.Icc 0 (0 + 2 * s)).sup (fun j ↦ (ω j).1.1) = 0 :=
      le_antisymm (Finset.sup_le fun j hj ↦ by rw [hω j (Finset.mem_Icc.mp hj).2]) (Nat.zero_le _)
    simp only [hsup0, eq_comm]
  rw [hcongr]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hne : (0 : ℕ) ≠ m := Ne.symm hm0; simp [hm0, hne]

private lemma timeDepMaxSizeProb_eq_inhomMarkovChainLaw_sup_succ_zero
    {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t) (hv : ∀ t, v t ≤ r)
    {m a : ℕ} (has : a + 1 + 0 ≤ N)
    (hih : ENNReal.ofReal (timeDepMaxSizeProb N r beta w v a a 0) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a, 0), by omega⟩ : SARVState N))
        (fun i ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N (a + 1) 0 + (i + 1)))
        (fun i ↦ isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv
          (sarvStepIndex N (a + 1) 0 + (i + 1)))
        {ω | (Finset.Icc 0 a).sup (fun j ↦ (ω j).1.1) = a}) :
    ENNReal.ofReal (timeDepMaxSizeProb N r beta w v m (a + 1) 0) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a + 1, 0), has⟩ : SARVState N))
        (fun k ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N (a + 1) 0 + k))
        (fun k ↦ isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv
          (sarvStepIndex N (a + 1) 0 + k))
        {ω | (Finset.Icc 0 (a + 1 + 2 * 0)).sup (fun j ↦ (ω j).1.1) = m} := by
  let κ := fun i ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N (a + 1) 0 + i)
  have hκ : ∀ i, IsMarkovKernel (κ i) := fun i ↦
    isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv (sarvStepIndex N (a + 1) 0 + i)
  let x₀ : SARVState N := ⟨(a + 1, 0), has⟩
  let x₁ : SARVState N := ⟨(a, 0), by omega⟩
  have hdirac : ∀ z : SARVState N, κ 0 x₀ {z} = if z = x₁ then 1 else 0 := fun z ↦ by
    simp [κ, x₀, x₁, timeDepSarvKernel_apply_succ_zero, Pi.single_apply, eq_comm]
  have hae_tail : ∀ᵐ ω ∂(@ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
      (Measure.dirac x₀) κ hκ), (Finset.Icc 0 a).sup (fun j ↦ (ω (j + 1)).1.1) = a := by
    rw [ae_iff]
    have hm : Measurable (fun (ω : ℕ → SARVState N) j ↦ ω (j + 1)) := by fun_prop
    have hE : MeasurableSet {ω : ℕ → SARVState N |
        (Finset.Icc 0 a).sup (fun j ↦ (ω j).1.1) = a} := measurableSet_sup_Icc_eq_td a a
    change @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _ (Measure.dirac x₀) κ hκ
      ((fun (ω : ℕ → SARVState N) j ↦ ω (j + 1)) ⁻¹'
        {ω | (Finset.Icc 0 a).sup (fun j ↦ (ω j).1.1) = a})ᶜ = 0
    rw [prob_compl_eq_one_sub (hm hE)]
    have h1 : @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _ (Measure.dirac x₀) κ hκ
        ((fun (ω : ℕ → SARVState N) j ↦ ω (j + 1)) ⁻¹'
          {ω | (Finset.Icc 0 a).sup (fun j ↦ (ω j).1.1) = a}) = 1 := by
      change @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _ (Measure.dirac x₀) κ hκ
        {ω | (fun j ↦ ω (j + 1)) ∈ {ω | (Finset.Icc 0 a).sup (fun j ↦ (ω j).1.1) = a}} = 1
      rw [inhomMarkovChainLaw_dirac_shift_apply κ x₀ hE]
      simp_rw [hdirac, ite_mul, one_mul, zero_mul, tsum_ite_eq]
      have hmax : timeDepMaxSizeProb N r beta w v a a 0 = 1 := by
        rcases a with _ | a' <;> simp [timeDepMaxSizeProb_zero, timeDepMaxSizeProb_succ_zero]
      rw [hmax, ENNReal.ofReal_one] at hih; exact hih.symm
    rw [h1, tsub_self]
  have h0 := inhomMarkovChainLaw_dirac_ae_apply_zero κ x₀
  rw [timeDepMaxSizeProb_succ_zero]
  have hcongr : @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _ (Measure.dirac x₀) κ hκ
      {ω | (Finset.Icc 0 (a + 1 + 2 * 0)).sup (fun j ↦ (ω j).1.1) = m} =
    @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _ (Measure.dirac x₀) κ hκ
      {ω | a + 1 = m} := by
    refine measure_congr ?_
    filter_upwards [h0, hae_tail] with ω hω0 hωtail; simp only [mul_zero, add_zero]
    rw [sup_Icc_succ_td (fun j ↦ (ω j).1.1), hω0, hωtail]
    have hmax : max (a + 1) a = a + 1 := Nat.max_eq_left (by omega)
    simp only [x₀, hmax, eq_comm]
  rw [hcongr]
  by_cases hma : m = a + 1
  · subst hma; simp
  · have hne : a + 1 ≠ m := Ne.symm hma; simp [hma, hne]

private lemma timeDepMaxSizeProb_sup_tail_formula
    {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t) (hv : ∀ t, v t ≤ r)
    {a s : ℕ} (has : a + 1 + (s + 1) ≤ N)
    (ih1 : ∀ m', ENNReal.ofReal (timeDepMaxSizeProb N r beta w v m' (a + 2) s) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a + 2, s), by omega⟩ : SARVState N))
        (fun i ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N (a + 1) (s + 1) + (i + 1)))
        (fun i ↦ isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv
          (sarvStepIndex N (a + 1) (s + 1) + (i + 1)))
        {ω | (Finset.Icc 0 (a + 2 + 2 * s)).sup (fun i ↦ (ω i).1.1) = m'})
    (ih2 : ∀ m', ENNReal.ofReal (timeDepMaxSizeProb N r beta w v m' a (s + 1)) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a, s + 1), by omega⟩ : SARVState N))
        (fun i ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N (a + 1) (s + 1) + (i + 1)))
        (fun i ↦ isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv
          (sarvStepIndex N (a + 1) (s + 1) + (i + 1)))
        {ω | (Finset.Icc 0 (a + 2 + 2 * s)).sup (fun i ↦ (ω i).1.1) = m'})
    (m' : ℕ) :
    let tj := sarvStepIndex N (a + 1) (s + 1) / r
    @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a + 1, s + 1), has⟩ : SARVState N))
        (fun i ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N (a + 1) (s + 1) + i))
        (fun i ↦ isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv
          (sarvStepIndex N (a + 1) (s + 1) + i))
        {ω | (Finset.Icc 0 (a + 2 + 2 * s)).sup (fun i ↦ (ω (i + 1)).1.1) = m'} =
      ENNReal.ofReal
        (sarvInfProb N (beta tj / (r : ℝ)) (w tj / (r : ℝ)) (v tj / (r : ℝ)) (s + 1) *
            timeDepMaxSizeProb N r beta w v m' (a + 2) s +
         sarvRecProb N (beta tj / (r : ℝ)) (w tj / (r : ℝ)) (v tj / (r : ℝ)) (s + 1) *
            timeDepMaxSizeProb N r beta w v m' a (s + 1)) := by
  let j := sarvStepIndex N (a + 1) (s + 1)
  let κ := fun i ↦ timeDepSarvKernel N r beta w v (j + i)
  have hκ : ∀ i, IsMarkovKernel (κ i) := fun i ↦
    isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv (j + i)
  let x₀ : SARVState N := ⟨(a + 1, s + 1), has⟩
  let x₁ : SARVState N := ⟨(a + 2, s), by omega⟩
  let x₂ : SARVState N := ⟨(a, s + 1), by omega⟩
  set tj := j / r
  set lam_j := beta tj / (r : ℝ)
  set alpha_j := w tj / (r : ℝ)
  set theta_j := v tj / (r : ℝ)
  obtain ⟨hinf, hrec, _, _, _⟩ := td_sarvProb_props hN hr hbeta hw hv tj (s + 1)
  have hdirac : ∀ z : SARVState N, κ 0 x₀ {z} =
      (if z = x₁ then ENNReal.ofReal (sarvInfProb N lam_j alpha_j theta_j (s + 1)) else 0) +
      (if z = x₂ then ENNReal.ofReal (sarvRecProb N lam_j alpha_j theta_j (s + 1)) else 0) :=
    fun z ↦ by
      simp [κ, x₀, x₁, x₂, tj, lam_j, alpha_j, theta_j,
        timeDepSarvKernel_apply_succ_succ, Pi.single_apply, eq_comm]
  change @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _ (Measure.dirac x₀) κ hκ
    {ω | (fun i ↦ ω (i + 1)) ∈
      {ω | (Finset.Icc 0 (a + 2 + 2 * s)).sup (fun i ↦ (ω i).1.1) = m'}} = _
  rw [inhomMarkovChainLaw_dirac_shift_apply κ x₀ (measurableSet_sup_Icc_eq_td (a + 2 + 2 * s) m')]
  simp_rw [hdirac, add_mul, tsum_add, ite_mul, zero_mul, tsum_ite_eq]
  obtain ⟨h1_lo, _⟩ := timeDepMaxSizeProb_mem_Icc hN hr hbeta hw hv m' (a + 2) s
  obtain ⟨h2_lo, _⟩ := timeDepMaxSizeProb_mem_Icc hN hr hbeta hw hv m' a (s + 1)
  rw [ENNReal.ofReal_add (mul_nonneg hinf h1_lo) (mul_nonneg hrec h2_lo),
    ENNReal.ofReal_mul hinf, ENNReal.ofReal_mul hrec, ← ih1 m', ← ih2 m']

private lemma timeDepMaxSizeProb_eq_inhomMarkovChainLaw_sup_succ_succ
    {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t) (hv : ∀ t, v t ≤ r)
    {m a s : ℕ} (has : a + 1 + (s + 1) ≤ N)
    (ih1 : ∀ m', ENNReal.ofReal (timeDepMaxSizeProb N r beta w v m' (a + 2) s) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a + 2, s), by omega⟩ : SARVState N))
        (fun i ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N (a + 1) (s + 1) + (i + 1)))
        (fun i ↦ isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv
          (sarvStepIndex N (a + 1) (s + 1) + (i + 1)))
        {ω | (Finset.Icc 0 (a + 2 + 2 * s)).sup (fun i ↦ (ω i).1.1) = m'})
    (ih2 : ∀ m', ENNReal.ofReal (timeDepMaxSizeProb N r beta w v m' a (s + 1)) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a, s + 1), by omega⟩ : SARVState N))
        (fun i ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N (a + 1) (s + 1) + (i + 1)))
        (fun i ↦ isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv
          (sarvStepIndex N (a + 1) (s + 1) + (i + 1)))
        {ω | (Finset.Icc 0 (a + 2 + 2 * s)).sup (fun i ↦ (ω i).1.1) = m'}) :
    ENNReal.ofReal (timeDepMaxSizeProb N r beta w v m (a + 1) (s + 1)) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a + 1, s + 1), has⟩ : SARVState N))
        (fun i ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N (a + 1) (s + 1) + i))
        (fun i ↦ isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv
          (sarvStepIndex N (a + 1) (s + 1) + i))
        {ω | (Finset.Icc 0 ((a + 1) + 2 * (s + 1))).sup (fun i ↦ (ω i).1.1) = m} := by
  let n := a + 2 + 2 * s
  let κ := fun i ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N (a + 1) (s + 1) + i)
  have hκ : ∀ i, IsMarkovKernel (κ i) := fun i ↦
    isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv (sarvStepIndex N (a + 1) (s + 1) + i)
  let x₀ : SARVState N := ⟨(a + 1, s + 1), has⟩
  have hx₀_a : x₀.1.1 = a + 1 := rfl
  have htail : ∀ m', @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _ (Measure.dirac x₀) κ hκ
      {ω | (Finset.Icc 0 n).sup (fun i ↦ (ω (i + 1)).1.1) = m'} = _ :=
    timeDepMaxSizeProb_sup_tail_formula hN hr hbeta hw hv has ih1 ih2
  have h0 := inhomMarkovChainLaw_dirac_ae_apply_zero κ x₀
  have hcongr_tail : ∀ m' : ℕ, a + 1 < m' →
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _ (Measure.dirac x₀) κ hκ
        {ω | (Finset.Icc 0 (n + 1)).sup (fun i ↦ (ω i).1.1) = m'} =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _ (Measure.dirac x₀) κ hκ
        {ω | (Finset.Icc 0 n).sup (fun i ↦ (ω (i + 1)).1.1) = m'} := fun m' hm' ↦ by
    refine measure_congr ?_
    filter_upwards [h0] with ω hω
    rw [sup_Icc_succ_td (fun i ↦ (ω i).1.1), hω, hx₀_a, Nat.max_def]
    split_ifs <;> omega
  have hoff_case : ∀ m' : ℕ, m' < a + 1 ∨ a + 1 + (s + 1) < m' →
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _ (Measure.dirac x₀) κ hκ
        {ω | (Finset.Icc 0 (n + 1)).sup (fun i ↦ (ω i).1.1) = m'} = 0 := by
    intro m' hout'
    rcases hout' with hlt | hgt
    · rw [← measure_empty (μ := @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac x₀) κ hκ)]
      refine measure_congr ?_
      filter_upwards [h0] with ω hω
      rw [sup_Icc_succ_td (fun i ↦ (ω i).1.1), hω, hx₀_a, Nat.max_def]
      simp only [Set.mem_empty_iff_false, iff_false]; split_ifs <;> omega
    · rw [hcongr_tail m' (by omega), htail,
        timeDepMaxSizeProb_zero_of_outside N r beta w v (Or.inr (by omega)),
        timeDepMaxSizeProb_zero_of_outside N r beta w v (Or.inr (by omega)),
        mul_zero, mul_zero, add_zero, ENNReal.ofReal_zero]
  have hgt_case : ∀ m' : ℕ, a + 2 ≤ m' → m' ≤ a + 1 + (s + 1) →
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _ (Measure.dirac x₀) κ hκ
          {ω | (Finset.Icc 0 (n + 1)).sup (fun i ↦ (ω i).1.1) = m'} =
        ENNReal.ofReal (timeDepMaxSizeProb N r beta w v m' (a + 1) (s + 1)) := by
    intro m' hlo hhi
    rw [hcongr_tail m' (by omega), htail, timeDepMaxSizeProb_succ_succ]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [show (a + 1) + 2 * (s + 1) = n + 1 from by omega]
  by_cases hout : m < a + 1 ∨ a + 1 + (s + 1) < m
  · rw [timeDepMaxSizeProb_zero_of_outside N r beta w v hout, ENNReal.ofReal_zero, hoff_case m hout]
  · rcases eq_or_ne m (a + 1) with rfl | hma
    · have hdisj : ∀ S : Set ℕ, S.PairwiseDisjoint fun m' ↦
          {ω : ℕ → SARVState N | (Finset.Icc 0 (n + 1)).sup (fun i ↦ (ω i).1.1) = m'} :=
        fun _ _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
          hne ((Set.mem_ofPred_eq.mp h1).symm.trans (Set.mem_ofPred_eq.mp h2))
      have hae_range : ∀ᵐ ω ∂(@ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
          (Measure.dirac x₀) κ hκ),
          (Finset.Icc 0 (n + 1)).sup (fun i ↦ (ω i).1.1) ∈
            Finset.Icc (a + 1) (a + 1 + (s + 1)) := by
        have hleN : ∀ᵐ ω ∂(@ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
            (Measure.dirac x₀) κ hκ), (Finset.Icc 0 (n + 1)).sup (fun i ↦ (ω i).1.1) ≤ N :=
          Filter.Eventually.of_forall fun ω ↦ Finset.sup_le fun i _ ↦ by have := (ω i).2; omega
        have hge : ∀ᵐ ω ∂(@ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
            (Measure.dirac x₀) κ hκ), a + 1 ≤ (Finset.Icc 0 (n + 1)).sup (fun i ↦ (ω i).1.1) := by
          filter_upwards [h0] with ω hω
          simpa [hω, hx₀_a] using Finset.le_sup (f := fun i ↦ (ω i).1.1)
            (Finset.left_mem_Icc.mpr (Nat.zero_le (n + 1)))
        have hbig_zero : @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
            (Measure.dirac x₀) κ hκ
            (⋃ m' ∈ Finset.Icc (a + 1 + (s + 1) + 1) N,
              {ω | (Finset.Icc 0 (n + 1)).sup (fun i ↦ (ω i).1.1) = m'}) = 0 := by
          rw [measure_biUnion_finset (hdisj _) (fun m' _ ↦ measurableSet_sup_Icc_eq_td (n + 1) m')]
          exact Finset.sum_eq_zero fun m' hm' ↦
            hoff_case m' (Or.inr (by have := (Finset.mem_Icc.mp hm').1; omega))
        have hae_nb : ∀ᵐ ω ∂(@ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
            (Measure.dirac x₀) κ hκ),
            ω ∉ ⋃ m' ∈ Finset.Icc (a + 1 + (s + 1) + 1) N,
              {ω | (Finset.Icc 0 (n + 1)).sup (fun i ↦ (ω i).1.1) = m'} := by
          rw [ae_iff]; convert hbig_zero using 2; ext ω; exact not_not
        filter_upwards [hleN, hge, hae_nb] with ω h1 h2 h3
        refine Finset.mem_Icc.mpr ⟨h2, ?_⟩; by_contra hgt; apply h3
        exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h1⟩, rfl⟩⟩
      have huniv : (1 : ENNReal) = ∑ m' ∈ Finset.Icc (a + 1) (a + 1 + (s + 1)),
          @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _ (Measure.dirac x₀) κ hκ
            {ω | (Finset.Icc 0 (n + 1)).sup (fun i ↦ (ω i).1.1) = m'} := by
        rw [← measure_univ (μ := @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
          (Measure.dirac x₀) κ hκ), ← measure_biUnion_finset (hdisj _)
          (fun m' _ ↦ measurableSet_sup_Icc_eq_td (n + 1) m')]
        refine measure_congr ?_
        filter_upwards [hae_range] with ω hω
        simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, true_iff]
        exact ⟨_, hω, rfl⟩
      have hsplit : Finset.Icc (a + 1) (a + 1 + (s + 1)) =
          insert (a + 1) (Finset.Icc (a + 2) (a + 1 + (s + 1))) := by
        ext m'; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)] at huniv
      have htail_eq : ∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
          @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _ (Measure.dirac x₀) κ hκ
            {ω | (Finset.Icc 0 (n + 1)).sup (fun i ↦ (ω i).1.1) = m'} =
        ENNReal.ofReal (∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
          timeDepMaxSizeProb N r beta w v m' (a + 1) (s + 1)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun m' _ ↦
          (timeDepMaxSizeProb_mem_Icc hN hr hbeta hw hv m' (a + 1) (s + 1)).1)]
        exact Finset.sum_congr rfl fun m' hm' ↦
          hgt_case m' (Finset.mem_Icc.mp hm').1 (Finset.mem_Icc.mp hm').2
      rw [htail_eq] at huniv
      have henn_sum :
          ENNReal.ofReal (timeDepMaxSizeProb N r beta w v (a + 1) (a + 1) (s + 1)) +
          ENNReal.ofReal (∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
            timeDepMaxSizeProb N r beta w v m' (a + 1) (s + 1)) = 1 := by
        rw [← ENNReal.ofReal_add
          (timeDepMaxSizeProb_mem_Icc hN hr hbeta hw hv (a + 1) (a + 1) (s + 1)).1
          (Finset.sum_nonneg fun m' _ ↦
            (timeDepMaxSizeProb_mem_Icc hN hr hbeta hw hv m' (a + 1) (s + 1)).1),
          timeDepMaxSizeProb_diag_eq_one_sub_sum, sub_add_cancel, ENNReal.ofReal_one]
      exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (henn_sum.trans huniv)
    · exact (hgt_case m (by omega) (by omega)).symm

/-- Exact coupling between `timeDepMaxSizeProb` and the canonical inhomogeneous trajectory
measure `ProbabilityTheory.inhomMarkovChainLaw`: for any state `(a, s)` reachable along active
SARV paths, `Q_m(a, s)` equals the probability that the maximum number of simultaneous infections
over steps `0, \dots, a + 2 s` started from `(a, s)` with transition kernels
`k ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N a s + k)` equals `m`. -/
theorem timeDepMaxSizeProb_eq_inhomMarkovChainLaw_sup
    {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t) (hv : ∀ t, v t ≤ r)
    {m a s : ℕ} (has : a + s ≤ N)
    (hvalid : 1 ≤ a → s ≤ N - 1 ∧ a - 1 ≤ 2 * (N - 1 - s)) :
    ENNReal.ofReal (timeDepMaxSizeProb N r beta w v m a s) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a, s), has⟩ : SARVState N))
        (fun k ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N a s + k))
        (fun k ↦ isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv
          (sarvStepIndex N a s + k))
        {ω | (Finset.Icc 0 (a + 2 * s)).sup (fun j ↦ (ω j).1.1) = m} := by
  revert has hvalid
  induction h : a + 2 * s using Nat.strong_induction_on generalizing m a s with
  | _ k ih =>
    intro has hvalid
    rcases a with _ | a
    · rw [← h]
      exact timeDepMaxSizeProb_eq_inhomMarkovChainLaw_sup_zero hN hr hbeta hw hv
        has (sarvStepIndex N 0 s)
    · obtain ⟨hs_le, ha_le⟩ := hvalid (by omega)
      rcases s with _ | s
      · rw [← h]
        refine timeDepMaxSizeProb_eq_inhomMarkovChainLaw_sup_succ_zero hN hr hbeta hw hv
          (m := m) has ?_
        rcases a with _ | a
        · rw [td_law_shift_eq hN hr hbeta hw hv _ _ (sarvStepIndex N 1 0 + 1)
            (by funext i; congr 1; simp only [sarvStepIndex]; omega)]
          exact timeDepMaxSizeProb_eq_inhomMarkovChainLaw_sup_zero hN hr hbeta hw hv
            (by omega : 0 + 0 ≤ N) (sarvStepIndex N 1 0 + 1)
        · rw [td_law_shift_eq hN hr hbeta hw hv _ _ (sarvStepIndex N (a + 1) 0)
            (by funext i; congr 1; simp only [sarvStepIndex]; omega)]
          exact ih (a + 1 + 2 * 0) (by omega) rfl (by omega : a + 1 + 0 ≤ N)
            (fun _ ↦ ⟨hs_le, by omega⟩)
      · rw [← h]
        refine timeDepMaxSizeProb_eq_inhomMarkovChainLaw_sup_succ_succ hN hr hbeta hw hv
          (m := m) has (fun m' ↦ ?_) (fun m' ↦ ?_)
        · rw [td_law_shift_eq hN hr hbeta hw hv _ _ (sarvStepIndex N (a + 2) s)
            (by funext i; congr 1; simp only [sarvStepIndex]; omega)]
          exact ih (a + 2 + 2 * s) (by omega) rfl (by omega : a + 2 + s ≤ N)
            (fun _ ↦ ⟨by omega, by omega⟩)
        · rw [show a + 2 + 2 * s = a + 2 * (s + 1) from by omega]
          rcases a with _ | a
          · rw [td_law_shift_eq hN hr hbeta hw hv _ _ (sarvStepIndex N 1 (s + 1) + 1)
              (by funext i; congr 1; simp only [sarvStepIndex]; omega)]
            exact timeDepMaxSizeProb_eq_inhomMarkovChainLaw_sup_zero hN hr hbeta hw hv
              (by omega : 0 + (s + 1) ≤ N) (sarvStepIndex N 1 (s + 1) + 1)
          · rw [td_law_shift_eq hN hr hbeta hw hv _ _ (sarvStepIndex N (a + 1) (s + 1))
              (by funext i; congr 1; simp only [sarvStepIndex]; omega)]
            exact ih (a + 1 + 2 * (s + 1)) (by omega) rfl
              (by omega : a + 1 + (s + 1) ≤ N) (fun _ ↦ ⟨hs_le, by omega⟩)

/-- Initial-state corollary of `timeDepMaxSizeProb_eq_inhomMarkovChainLaw_sup` at `(1, N - 1)`,
directly coupling `Q_m(1, N - 1)` to `inhomMarkovChainLaw` with transition kernel family
`timeDepSarvKernel N r beta w v`. -/
theorem timeDepMaxSizeProb_init_eq_inhomMarkovChainLaw
    {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t) (hv : ∀ t, v t ≤ r)
    (m : ℕ) :
    ENNReal.ofReal (timeDepMaxSizeProb N r beta w v m 1 (N - 1)) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(1, N - 1), by omega⟩ : SARVState N))
        (timeDepSarvKernel N r beta w v)
        (isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv)
        {ω | (Finset.Icc 0 (2 * N - 1)).sup (fun j ↦ (ω j).1.1) = m} := by
  have hmain := timeDepMaxSizeProb_eq_inhomMarkovChainLaw_sup
    hN hr hbeta hw hv (m := m) (by omega : 1 + (N - 1) ≤ N) (fun _ ↦ ⟨le_rfl, by simp⟩)
  have hidx : (fun k ↦ timeDepSarvKernel N r beta w v (sarvStepIndex N 1 (N - 1) + k)) =
      timeDepSarvKernel N r beta w v := by funext k; simp [sarvStepIndex]
  have hstep : 1 + 2 * (N - 1) = 2 * N - 1 := by omega
  rw [inhomMarkovChainLaw_congr_kernel _ _ (isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv)
    hidx] at hmain
  simpa [hstep] using hmain

/-! ### 7. Algorithm 4 and Non-Vacuity Witness -/

/-- Algorithm 4 (`(P_m(1, N-1))_{m=0}^N`, `(Q_m(1, N-1))_{m=0}^N`; completes `P_N(a, 0) = 1`). -/
noncomputable def algFinalAndMaxSize (N r : ℕ) (beta w v : ℕ → ℝ) :
    (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) :=
  (fun m ↦ timeDepFinalSizeProb N r beta w v m.1 1 (N - 1),
   fun m ↦ timeDepMaxSizeProb N r beta w v m.1 1 (N - 1))

/-- Definitional equation for `algFinalAndMaxSize`. -/
theorem algFinalAndMaxSize_def (N r : ℕ) (beta w v : ℕ → ℝ) :
    algFinalAndMaxSize N r beta w v =
      (fun m ↦ timeDepFinalSizeProb N r beta w v m.1 1 (N - 1),
       fun m ↦ timeDepMaxSizeProb N r beta w v m.1 1 (N - 1)) := by
  rw [algFinalAndMaxSize]

/-- Both distributions returned by Algorithm 4 sum to `1`. -/
theorem algFinalAndMaxSize_sum_eq_one {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t) (hv : ∀ t, v t ≤ r) :
    (∑ m : Fin (N + 1), (algFinalAndMaxSize N r beta w v).1 m = 1) ∧
    (∑ m : Fin (N + 1), (algFinalAndMaxSize N r beta w v).2 m = 1) := by
  refine ⟨?_, ?_⟩
  · simp only [algFinalAndMaxSize]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ timeDepFinalSizeProb N r beta w v m 1 (N - 1))]
    exact sum_timeDepFinalSizeProb_eq_one hN hr hbeta hw hv (by omega)
  · simp only [algFinalAndMaxSize]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ timeDepMaxSizeProb N r beta w v m 1 (N - 1))]
    have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 (1 + (N - 1))) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp),
      timeDepMaxSizeProb_zero_of_outside N r beta w v (Or.inl (by omega)), zero_add,
      sum_timeDepMaxSizeProb_eq_one]

/-- Every entry of both distributions returned by Algorithm 4 lies in `[0, 1]`. -/
theorem algFinalAndMaxSize_mem_Icc {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t) (hv : ∀ t, v t ≤ r)
    (m : Fin (N + 1)) :
    (0 ≤ (algFinalAndMaxSize N r beta w v).1 m ∧
      (algFinalAndMaxSize N r beta w v).1 m ≤ 1) ∧
    (0 ≤ (algFinalAndMaxSize N r beta w v).2 m ∧
      (algFinalAndMaxSize N r beta w v).2 m ≤ 1) :=
  ⟨timeDepFinalSizeProb_mem_Icc hN hr hbeta hw hv m.1 1 (N - 1),
   timeDepMaxSizeProb_mem_Icc hN hr hbeta hw hv m.1 1 (N - 1)⟩

/-- Exact trajectory-law coupling for Algorithm 4: the `m`-th entry of the
first (resp. second) vector equals the probability that the time-inhomogeneous Markov SARV chain
started at `(1, N - 1)` has final size `m` (resp. maximum simultaneous infections `m`). -/
theorem algFinalAndMaxSize_eq_inhomMarkovChainLaw
    {N r : ℕ} {beta w v : ℕ → ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hbeta : ∀ t, 0 ≤ beta t) (hw : ∀ t, 0 < w t) (hv : ∀ t, v t ≤ r)
    (m : Fin (N + 1)) :
    ENNReal.ofReal ((algFinalAndMaxSize N r beta w v).1 m) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(1, N - 1), by omega⟩ : SARVState N))
        (timeDepSarvKernel N r beta w v)
        (isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv)
        {ω | ω (2 * N - 1) = ⟨(0, N - m.1), by omega⟩} ∧
    ENNReal.ofReal ((algFinalAndMaxSize N r beta w v).2 m) =
      @ProbabilityTheory.inhomMarkovChainLaw (SARVState N) _
        (Measure.dirac (⟨(1, N - 1), by omega⟩ : SARVState N))
        (timeDepSarvKernel N r beta w v)
        (isMarkovKernel_timeDepSarvKernel hN hr hbeta hw hv)
        {ω | (Finset.Icc 0 (2 * N - 1)).sup (fun j ↦ (ω j).1.1) = m.1} :=
  ⟨timeDepFinalSizeProb_init_eq_inhomMarkovChainLaw hN hr hbeta hw hv (Nat.lt_succ_iff.mp m.2),
   timeDepMaxSizeProb_init_eq_inhomMarkovChainLaw hN hr hbeta hw hv m.1⟩

/-- Literal `P_m(a, s)` from Algorithm 4 (`main.tex:465-477`, leaving `P_N(a + 1, 0) = 0`). -/
noncomputable def literalAlg4FinalSizeProb (N r : ℕ) (beta w v : ℕ → ℝ) (m a s : ℕ) : ℝ :=
  match a, s with
  | 0, s => if s = N - m ∧ m ≤ N then 1 else 0
  | _ + 1, 0 => 0
  | a + 1, s + 1 =>
    if a + 1 + (s + 1) ≤ N then
      let tj := sarvStepIndex N (a + 1) (s + 1) / r
      sarvInfProb N (beta tj / r) (w tj / r) (v tj / r) (s + 1) *
        literalAlg4FinalSizeProb N r beta w v m (a + 2) s +
      sarvRecProb N (beta tj / r) (w tj / r) (v tj / r) (s + 1) *
        literalAlg4FinalSizeProb N r beta w v m a (s + 1)
    else 0
termination_by a + 2 * s

/-- Literal Algorithm 4 gives `P_N^{\mathrm{lit}}(a, s) = 0` for all `a \ge 1`, `s \ge 0`. -/
theorem literalAlg4FinalSizeProb_N_eq_zero (N r : ℕ) (beta w v : ℕ → ℝ)
    {a s : ℕ} (ha : 0 < a) : literalAlg4FinalSizeProb N r beta w v N a s = 0 := by
  revert ha; induction h : a + 2 * s using Nat.strong_induction_on generalizing a s with
  | _ k ih =>
    intro ha; rcases a with _ | a; · omega
    rcases s with _ | s <;> rw [literalAlg4FinalSizeProb]
    split_ifs
    · have h1 := ih (a + 2 + 2 * s) (by omega) rfl (by omega)
      rcases a with _ | a'
      · simp [literalAlg4FinalSizeProb, h1]
      · simp [h1, ih (a' + 1 + 2 * (s + 1)) (by omega) rfl (by omega)]
    · rfl

/-- Literal Algorithm 4 counterexample (`main.tex:465-477`): `N = 1` gives sum `0` vs. `1`;
`N = 2` gives `P_2^{\mathrm{lit}}(1, 1) = 0` and sum `< 1` (`2/3` vs. `P_2 = 1/3`). -/
theorem erratum_alg4_literal_finalSize_deficiency :
    (∀ (r : ℕ) (beta w v : ℕ → ℝ),
      (∑ m : Fin 2, literalAlg4FinalSizeProb 1 r beta w v m.1 1 0 = 0) ∧
      (algFinalAndMaxSize 1 r beta w v).1 ⟨1, by omega⟩ = 1) ∧
    (∀ (r : ℕ) (beta w v : ℕ → ℝ), 0 < r → 0 < beta 0 → 0 < w 0 → v 0 < r →
      literalAlg4FinalSizeProb 2 r beta w v 2 1 1 = 0 ∧
      0 < (algFinalAndMaxSize 2 r beta w v).1 ⟨2, by omega⟩ ∧
      ∑ m : Fin 3, literalAlg4FinalSizeProb 2 r beta w v m.1 1 1 < 1) ∧
    (literalAlg4FinalSizeProb 2 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 2 1 1 = 0 ∧
      (algFinalAndMaxSize 2 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)).1 ⟨2, by omega⟩ = 1 / 3 ∧
      ∑ m : Fin 3, literalAlg4FinalSizeProb 2 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) m.1 1 1 =
        2 / 3) := by
  refine ⟨fun r beta w v ↦ ⟨?_, ?_⟩, fun r beta w v hr hbeta0 hw0 hv0 ↦ ?_,
    literalAlg4FinalSizeProb_N_eq_zero 2 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (by omega), ?_, ?_⟩
  · rw [Fin.sum_univ_two, literalAlg4FinalSizeProb, literalAlg4FinalSizeProb]; norm_num
  · simp [algFinalAndMaxSize, timeDepFinalSizeProb]
  · have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have h1 := mul_pos (div_pos hbeta0 hrp) (sub_pos.mpr ((div_lt_one hrp).mpr hv0))
    have h2 : 0 < (2 : ℝ) * (w 0 / r) := mul_pos two_pos (div_pos hw0 hrp)
    refine ⟨literalAlg4FinalSizeProb_N_eq_zero 2 r beta w v (by omega), ?_, ?_⟩
    · simpa [algFinalAndMaxSize, timeDepFinalSizeProb, sarvStepIndex, sarvInfProb_def] using
        div_pos h1 (by linarith)
    · simpa [Fin.sum_univ_three, literalAlg4FinalSizeProb, sarvStepIndex, sarvRecProb_def] using
        (div_lt_one (add_pos h1 h2)).mpr (by linarith)
  · simp only [algFinalAndMaxSize, timeDepFinalSizeProb, sarvInfProb_def]; norm_num
  · rw [Fin.sum_univ_three]; simp only [literalAlg4FinalSizeProb, sarvRecProb_def]; norm_num

/-- Non-vacuity witness for Section 4.2: on `N = 3`, `r = 2`, and
strictly positive time-varying daily parameters `\beta(t) = 1 / (t + 2)`,
`w(t) = (t + 1) / (t + 3)`, `v(t) = 1 / (t + 4)`, all transition kernels are Markov, active
sample paths satisfy `sarvStepIndex_of_validPath`, Algorithm 4 produces normalized distributions
matching `ProbabilityTheory.inhomMarkovChainLaw`, and `P_1(1, 2) > 0`. -/
theorem timeDependentSARV_witness :
    ∃ (N r : ℕ) (beta w v : ℕ → ℝ),
      0 < N ∧ 0 < r ∧
      (∀ t, 0 < beta t) ∧ (∀ t, 0 < w t) ∧ (∀ t, 0 < v t ∧ v t ≤ r) ∧
      (∀ j, IsMarkovKernel (timeDepSarvKernel N r beta w v j)) ∧
      IsValidSARVPath N 2 1 1 ∧ sarvStepIndex N 1 1 = 2 ∧
      (∑ m : Fin (N + 1), (algFinalAndMaxSize N r beta w v).1 m = 1) ∧
      (∑ m : Fin (N + 1), (algFinalAndMaxSize N r beta w v).2 m = 1) ∧
      0 < (algFinalAndMaxSize N r beta w v).1 (1 : Fin (N + 1)) := by
  let beta : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 2)
  let w : ℕ → ℝ := fun t ↦ ((t : ℝ) + 1) / ((t : ℝ) + 3)
  let v : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 4)
  have hbeta_pos : ∀ t, 0 < beta t := fun t ↦ by positivity
  have hbeta_nn : ∀ t, 0 ≤ beta t := fun t ↦ (hbeta_pos t).le
  have hw_pos : ∀ t, 0 < w t := fun t ↦ by positivity
  have hv_pos : ∀ t, 0 < v t := fun t ↦ by positivity
  have hv_le : ∀ t, v t ≤ (2 : ℕ) := fun t ↦ by
    have h0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    exact le_trans (div_le_one_of_le₀ (by linarith) (by positivity)) (by norm_num)
  refine ⟨3, 2, beta, w, v, by omega, by omega, hbeta_pos, hw_pos,
    fun t ↦ ⟨hv_pos t, hv_le t⟩,
    fun j ↦ isMarkovKernel_timeDepSarvKernel (by omega) (by omega) hbeta_nn hw_pos hv_le j,
    ⟨by omega, ![(1, 2), (2, 1), (1, 1)], rfl, rfl, fun k ↦ by fin_cases k <;> simp⟩,
    by decide,
    (algFinalAndMaxSize_sum_eq_one (by omega) (by omega) hbeta_nn hw_pos hv_le).1,
    (algFinalAndMaxSize_sum_eq_one (by omega) (by omega) hbeta_nn hw_pos hv_le).2, ?_⟩
  simp only [algFinalAndMaxSize]
  rw [show (1 : Fin (3 + 1)).1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl,
    timeDepFinalSizeProb_succ_succ]
  simp only [sarvStepIndex]; rw [show (2 * (3 - 1 - (1 + 1)) - (0 + 1 - 1)) / 2 = 0 from rfl]
  have h0 : timeDepFinalSizeProb 3 2 beta w v 1 0 2 = 1 := by rw [timeDepFinalSizeProb_zero]; simp
  have h1_nn : 0 ≤ timeDepFinalSizeProb 3 2 beta w v 1 2 1 :=
    (timeDepFinalSizeProb_mem_Icc (by omega) (by omega) hbeta_nn hw_pos hv_le 1 2 1).1
  have hinf_nn : 0 ≤ sarvInfProb 3 (beta 0 / (2 : ℝ)) (w 0 / (2 : ℝ)) (v 0 / (2 : ℝ)) 2 := by
    rw [sarvInfProb_def]; dsimp [beta, w, v]; norm_num
  have hrec_pos : 0 < sarvRecProb 3 (beta 0 / (2 : ℝ)) (w 0 / (2 : ℝ)) (v 0 / (2 : ℝ)) 2 := by
    rw [sarvRecProb_def]; dsimp [beta, w, v]; norm_num
  have hmul_nn : 0 ≤ sarvInfProb 3 (beta 0 / (2 : ℝ)) (w 0 / (2 : ℝ)) (v 0 / (2 : ℝ)) 2 *
      timeDepFinalSizeProb 3 2 beta w v 1 2 1 := mul_nonneg hinf_nn h1_nn
  rw [h0, mul_one]; norm_num; linarith

end Papers.arxiv_2209_02880
