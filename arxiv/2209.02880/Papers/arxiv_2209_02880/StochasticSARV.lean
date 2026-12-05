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

public import Mathlib.Basic.Real.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Final Size and Maximum Size Distributions in the Stochastic SARV Model (`arXiv:2209.02880`)

Formalization of Section 4.1 (`\label{final}`) of Bo-Sheng Chen, Zong-Ying Wu, Yen-Jia Chen, and
Jann-Long Chern, *"Data Forecasts of the Epidemic COVID-19 by Deterministic and Stochastic
Time-Dependent Models"* (`arXiv:2209.02880v1`, CC BY 4.0), proved under standard Lean axioms. The
time-varying extensions in Section 4.2 (`\label{secmartime}`) are formalized in
`Papers.«arxiv-2209.02880».TimeDependentSARV`.

## Main declarations

- `Papers.«arxiv-2209.02880».SARVState` — finite state space
  `X = \{ (a, s) \in \mathbb{N}^2 : a + s \le N \}` of the discrete-time Markov SARV chain.
- `Papers.«arxiv-2209.02880».sarvInfProb` & `Papers.«arxiv-2209.02880».sarvRecProb` — one-step
  infection and recovery transition probabilities (`sarvInfProb_def`, `sarvRecProb_def`,
  `sarvProb_props`).
- `Papers.«arxiv-2209.02880».erratum_sarv_timeIndep_j_factor_counterexample` — refutation of the
  extraneous `j` factor in `(1 - j\theta)` in the Section 4.1 display equations.
- `Papers.«arxiv-2209.02880».sarvTransitionKernel` — canonical `ProbabilityTheory.Kernel` on
  `SARVState N`, defining the trajectory measure via `TauCeti.Probability.markovChainLaw`.
- `Papers.«arxiv-2209.02880».finalSizeProb` — final outbreak size distribution `P_m(a, s)`
  (`finalSizeProb_zero_of_lt`, `finalSizeProb_zero_eq_one`, `finalSizeProb_succ_succ`,
  `finalSizeProb_mem_Icc`, `sum_finalSizeProb_eq_one`,
  `finalSizeProb_eq_markovChainLaw_absorption`).
- `Papers.«arxiv-2209.02880».maxSizeProb` — maximum simultaneous infection distribution `Q_m(a, s)`
  (`sum_maxSizeProb_eq_one`, `maxSizeProb_diag_eq_one_sub_sum`, `maxSizeProb_mem_Icc`,
  `maxSizeProb_eq_markovChainLaw_sup`, and `erratum_maxSizeProb_literal_deficiency`).

## Source correspondence

- Section 4.1 (`\label{final}`): transition probabilities, boundary conditions (`\label{eq7}`),
  final size recurrence (`\label{eq8}`), and maximum size recurrence (`\label{eq9}`).
-/

public section

namespace Papers.arxiv_2209_02880

open MeasureTheory ProbabilityTheory BigOperators

/-- State space `X = \{ (a, s) \in \mathbb{N} \times \mathbb{N} : a + s \le N \}` of the
discrete-time Markov SARV model with total population `N`. -/
abbrev SARVState (N : ℕ) : Type :=
  {p : ℕ × ℕ // p.1 + p.2 ≤ N}

/-- One-step infection probability
`\frac{\lambda s (1 - \theta)}{\lambda s (1 - \theta) + N \alpha}`
from a state with `s` susceptibles. -/
noncomputable def sarvInfProb (N : ℕ) (lam alpha theta : ℝ) (s : ℕ) : ℝ :=
  (lam * (s : ℝ) * (1 - theta)) / (lam * (s : ℝ) * (1 - theta) + (N : ℝ) * alpha)

/-- One-step recovery probability `\frac{N \alpha}{\lambda s (1 - \theta) + N \alpha}` from a
state with `s` susceptibles. -/
noncomputable def sarvRecProb (N : ℕ) (lam alpha theta : ℝ) (s : ℕ) : ℝ :=
  ((N : ℝ) * alpha) / (lam * (s : ℝ) * (1 - theta) + (N : ℝ) * alpha)

/-- Definitional equation for `sarvInfProb`. -/
theorem sarvInfProb_def (N : ℕ) (lam alpha theta : ℝ) (s : ℕ) :
    sarvInfProb N lam alpha theta s =
      (lam * (s : ℝ) * (1 - theta)) / (lam * (s : ℝ) * (1 - theta) + (N : ℝ) * alpha) := by
  rw [sarvInfProb]

/-- Definitional equation for `sarvRecProb`. -/
theorem sarvRecProb_def (N : ℕ) (lam alpha theta : ℝ) (s : ℕ) :
    sarvRecProb N lam alpha theta s =
      ((N : ℝ) * alpha) / (lam * (s : ℝ) * (1 - theta) + (N : ℝ) * alpha) := by
  rw [sarvRecProb]

/-- Basic algebraic and non-negativity properties of `sarvInfProb` and `sarvRecProb`. -/
theorem sarvProb_props {N : ℕ} {lam alpha theta : ℝ}
    (hN : 0 < N) (hlam : 0 ≤ lam) (halpha : 0 < alpha) (htheta : theta ≤ 1) (s : ℕ) :
    0 ≤ sarvInfProb N lam alpha theta s ∧
    0 ≤ sarvRecProb N lam alpha theta s ∧
    sarvInfProb N lam alpha theta s + sarvRecProb N lam alpha theta s = 1 ∧
    sarvInfProb N lam alpha theta s ≤ 1 ∧
    sarvRecProb N lam alpha theta s ≤ 1 := by
  have h1 : 0 ≤ lam * (s : ℝ) * (1 - theta) :=
    mul_nonneg (mul_nonneg hlam (Nat.cast_nonneg s)) (sub_nonneg.mpr htheta)
  have h2 : 0 < (N : ℝ) * alpha := mul_pos (Nat.cast_pos.mpr hN) halpha
  have hden : 0 < lam * (s : ℝ) * (1 - theta) + (N : ℝ) * alpha := by linarith
  have hsum : sarvInfProb N lam alpha theta s + sarvRecProb N lam alpha theta s = 1 := by
    simp only [sarvInfProb, sarvRecProb, ← add_div]
    exact div_self (ne_of_gt hden)
  have hinf : 0 ≤ sarvInfProb N lam alpha theta s := div_nonneg h1 (le_of_lt hden)
  have hrec : 0 ≤ sarvRecProb N lam alpha theta s := div_nonneg (le_of_lt h2) (le_of_lt hden)
  exact ⟨hinf, hrec, hsum, by linarith, by linarith⟩

@[simp]
theorem sarvInfProb_zero (N : ℕ) (lam alpha theta : ℝ) :
    sarvInfProb N lam alpha theta 0 = 0 := by
  simp [sarvInfProb]

@[simp]
theorem sarvRecProb_zero {N : ℕ} {lam alpha theta : ℝ} (hN : N ≠ 0) (halpha : alpha ≠ 0) :
    sarvRecProb N lam alpha theta 0 = 1 := by
  simp only [sarvRecProb, Nat.cast_zero, mul_zero, zero_mul, zero_add]
  exact div_self (mul_ne_zero (Nat.cast_ne_zero.mpr hN) halpha)

/-- Erratum counterexample for the extraneous step-index factor `j` in `(1 - j\theta)` in the two
time-independent transition-probability display equations of Section 4.1 (`main.tex:395–396`):
for `j \ge 2` and `0 < \theta \le 1`, the literal expression differs from `sarvInfProb` and can
even be strictly negative when `j\theta > 1`. -/
theorem erratum_sarv_timeIndep_j_factor_counterexample :
    (∀ {N j s : ℕ} {lam alpha theta : ℝ},
      0 < N → 2 ≤ j → 1 ≤ s → 0 < lam → 0 < alpha → 0 < theta → theta ≤ 1 →
      lam * (s : ℝ) * (1 - (j : ℝ) * theta) + (N : ℝ) * alpha ≠ 0 →
      (lam * (s : ℝ) * (1 - (j : ℝ) * theta)) /
          (lam * (s : ℝ) * (1 - (j : ℝ) * theta) + (N : ℝ) * alpha) ≠
        sarvInfProb N lam alpha theta s) ∧
    (∃ (N j s : ℕ) (lam alpha theta : ℝ),
      0 < N ∧ 2 ≤ j ∧ 1 ≤ s ∧ 0 < lam ∧ 0 < alpha ∧ 0 < theta ∧ theta ≤ 1 ∧
      (lam * (s : ℝ) * (1 - (j : ℝ) * theta)) /
          (lam * (s : ℝ) * (1 - (j : ℝ) * theta) + (N : ℝ) * alpha) < 0) := by
  refine ⟨?_, ⟨10, 2, 1, 1, 1, 3 / 4, by omega, by omega, by omega,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  intro N j s lam alpha theta hN hj hs hlam halpha htheta _ hden1 heq
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hj_ge : (2 : ℝ) ≤ j := Nat.cast_le.mpr hj
  have hden2 : 0 < lam * (s : ℝ) * (1 - theta) + (N : ℝ) * alpha := by
    have : 0 ≤ lam * (s : ℝ) * (1 - theta) :=
      mul_nonneg (mul_nonneg (le_of_lt hlam) (le_of_lt hs_pos)) (by linarith)
    nlinarith
  simp only [sarvInfProb] at heq
  rw [div_eq_div_iff hden1 (ne_of_gt hden2)] at heq
  have hdiff : lam * (s : ℝ) * ((N : ℝ) * alpha) * (((j : ℝ) - 1) * theta) = 0 := by linarith
  have hpos : 0 < lam * (s : ℝ) * ((N : ℝ) * alpha) * (((j : ℝ) - 1) * theta) :=
    mul_pos (mul_pos (mul_pos hlam hs_pos) (mul_pos hN_pos halpha)) (by nlinarith)
  linarith

private noncomputable def sarvStepMeasure (N : ℕ) (lam alpha theta : ℝ) (x : SARVState N) :
    Measure (SARVState N) :=
  match hx : x.1 with
  | (0, _) => Measure.dirac x
  | (a + 1, 0) =>
    Measure.dirac ⟨(a, 0), by have := x.2; simp only [hx] at this; omega⟩
  | (a + 1, s + 1) =>
    ENNReal.ofReal (sarvInfProb N lam alpha theta (s + 1)) •
      Measure.dirac ⟨(a + 2, s), by have := x.2; simp only [hx] at this; omega⟩ +
    ENNReal.ofReal (sarvRecProb N lam alpha theta (s + 1)) •
      Measure.dirac ⟨(a, s + 1), by have := x.2; simp only [hx] at this; omega⟩

/-- One-step Markov transition kernel on `SARVState N` for the discrete-time SARV process.
Combined with `TauCeti.Probability.markovChainLaw`, this induces the canonical probability law on
trajectories `ℕ → SARVState N`. -/
noncomputable def sarvTransitionKernel (N : ℕ) (lam alpha theta : ℝ) :
    Kernel (SARVState N) (SARVState N) where
  toFun := sarvStepMeasure N lam alpha theta
  measurable' := measurable_of_countable _

@[simp]
theorem sarvTransitionKernel_apply_zero (N : ℕ) (lam alpha theta : ℝ) (s : ℕ)
    (hs : s ≤ N) :
    sarvTransitionKernel N lam alpha theta ⟨(0, s), by omega⟩ =
      Measure.dirac ⟨(0, s), by omega⟩ := by
  simp [sarvTransitionKernel, sarvStepMeasure]

@[simp]
theorem sarvTransitionKernel_apply_succ_zero (N : ℕ) (lam alpha theta : ℝ) (a : ℕ)
    (has : a + 1 ≤ N) :
    sarvTransitionKernel N lam alpha theta ⟨(a + 1, 0), has⟩ =
      Measure.dirac ⟨(a, 0), by omega⟩ := by
  simp [sarvTransitionKernel, sarvStepMeasure]

@[simp]
theorem sarvTransitionKernel_apply_succ_succ (N : ℕ) (lam alpha theta : ℝ) (a s : ℕ)
    (has : a + 1 + (s + 1) ≤ N) :
    sarvTransitionKernel N lam alpha theta ⟨(a + 1, s + 1), has⟩ =
      ENNReal.ofReal (sarvInfProb N lam alpha theta (s + 1)) •
        Measure.dirac ⟨(a + 2, s), by omega⟩ +
      ENNReal.ofReal (sarvRecProb N lam alpha theta (s + 1)) •
        Measure.dirac ⟨(a, s + 1), by omega⟩ := by
  simp [sarvTransitionKernel, sarvStepMeasure]

/-- The transition kernel `sarvTransitionKernel` is a Markov kernel whenever `N > 0`,
`\lambda \ge 0`, `\alpha > 0`, and `\theta \le 1`. -/
theorem isMarkovKernel_sarvTransitionKernel {N : ℕ} {lam alpha theta : ℝ}
    (hN : 0 < N) (hlam : 0 ≤ lam) (halpha : 0 < alpha) (htheta : theta ≤ 1) :
    IsMarkovKernel (sarvTransitionKernel N lam alpha theta) where
  isProbabilityMeasure x := by
    constructor
    simp only [sarvTransitionKernel, Kernel.coe_mk, sarvStepMeasure]
    rcases x with ⟨⟨_ | a, _ | s⟩, hle⟩
    · simp
    · simp
    · simp
    · obtain ⟨hinf, hrec, hsum, _, _⟩ := sarvProb_props hN hlam halpha htheta (s + 1)
      simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add hinf hrec, hsum, ENNReal.ofReal_one]

/-- Final size probability `P_m(a, s)` solving the boundary-value recurrence (`\label{eq7}`,
`\label{eq8}`), defined by well-founded recursion on `a + 2 s`. -/
noncomputable def finalSizeProb (N : ℕ) (lam alpha theta : ℝ) (m a s : ℕ) : ℝ :=
  match a, s with
  | 0, s => if s = N - m ∧ m ≤ N then 1 else 0
  | a + 1, 0 => finalSizeProb N lam alpha theta m a 0
  | a + 1, s + 1 =>
    sarvInfProb N lam alpha theta (s + 1) * finalSizeProb N lam alpha theta m (a + 2) s +
      sarvRecProb N lam alpha theta (s + 1) * finalSizeProb N lam alpha theta m a (s + 1)
termination_by a + 2 * s

/-- Boundary equation for `finalSizeProb` at `a = 0`. -/
theorem finalSizeProb_zero (N : ℕ) (lam alpha theta : ℝ) (m s : ℕ) :
    finalSizeProb N lam alpha theta m 0 s = if s = N - m ∧ m ≤ N then 1 else 0 := by
  rw [finalSizeProb]

/-- Boundary reduction for `finalSizeProb` at `s = 0` and `a + 1`. -/
theorem finalSizeProb_succ_zero (N : ℕ) (lam alpha theta : ℝ) (m a : ℕ) :
    finalSizeProb N lam alpha theta m (a + 1) 0 = finalSizeProb N lam alpha theta m a 0 := by
  rw [finalSizeProb]

/-- Boundary condition (`\label{eq7}`, first line): `P_m(a, s) = 0` whenever `s < N - m`. -/
theorem finalSizeProb_zero_of_lt (N : ℕ) (lam alpha theta : ℝ) {m a s : ℕ}
    (hs : s < N - m) :
    finalSizeProb N lam alpha theta m a s = 0 := by
  revert hs
  induction h : a + 2 * s using Nat.strong_induction_on generalizing a s with
  | _ k ih =>
    intro hs
    rcases a with _ | a <;> rcases s with _ | s
    · rw [finalSizeProb]; simp [Nat.ne_of_lt hs]
    · rw [finalSizeProb]; simp [Nat.ne_of_lt hs]
    · rw [finalSizeProb]; exact ih (a + 2 * 0) (by omega) rfl hs
    · rw [finalSizeProb]
      have h1 := ih (a + 2 + 2 * s) (by omega) rfl (by omega : s < N - m)
      have h2 := ih (a + 2 * (s + 1)) (by omega) rfl hs
      simp [h1, h2]

/-- Boundary condition (`\label{eq7}`, second line): `P_m(0, N - m) = 1` for `m \le N`. -/
theorem finalSizeProb_zero_eq_one (N : ℕ) (lam alpha theta : ℝ) {m : ℕ} (hm : m ≤ N) :
    finalSizeProb N lam alpha theta m 0 (N - m) = 1 := by
  rw [finalSizeProb]; simp [hm]

/-- Recurrence relation (`\label{eq8}`) for `P_m(a, s)` at `a \ge 1, s \ge 1`. -/
theorem finalSizeProb_succ_succ (N : ℕ) (lam alpha theta : ℝ) (m a s : ℕ) :
    finalSizeProb N lam alpha theta m (a + 1) (s + 1) =
      sarvInfProb N lam alpha theta (s + 1) * finalSizeProb N lam alpha theta m (a + 2) s +
        sarvRecProb N lam alpha theta (s + 1) * finalSizeProb N lam alpha theta m a (s + 1) := by
  rw [finalSizeProb]

/-- Non-negativity and unit upper bound `0 \le P_m(a, s) \le 1` for all `m, a, s`. -/
theorem finalSizeProb_mem_Icc {N : ℕ} {lam alpha theta : ℝ}
    (hN : 0 < N) (hlam : 0 ≤ lam) (halpha : 0 < alpha) (htheta : theta ≤ 1) (m a s : ℕ) :
    0 ≤ finalSizeProb N lam alpha theta m a s ∧ finalSizeProb N lam alpha theta m a s ≤ 1 := by
  induction h : a + 2 * s using Nat.strong_induction_on generalizing a s with
  | _ k ih =>
    rcases a with _ | a <;> rcases s with _ | s
    · rw [finalSizeProb]; split_ifs <;> norm_num
    · rw [finalSizeProb]; split_ifs <;> norm_num
    · rw [finalSizeProb]; exact ih (a + 2 * 0) (by omega) a 0 rfl
    · rw [finalSizeProb]
      obtain ⟨hinf, hrec, hsum, _, _⟩ := sarvProb_props hN hlam halpha htheta (s + 1)
      obtain ⟨h1_lo, h1_hi⟩ := ih (a + 2 + 2 * s) (by omega) (a + 2) s rfl
      obtain ⟨h2_lo, h2_hi⟩ := ih (a + 2 * (s + 1)) (by omega) a (s + 1) rfl
      refine ⟨add_nonneg (mul_nonneg hinf h1_lo) (mul_nonneg hrec h2_lo), ?_⟩
      nlinarith

/-- Normalization of the final size distribution: `\sum_{m=0}^N P_m(a, s) = 1` for every state
`(a, s)` with `a + s \le N`. -/
theorem sum_finalSizeProb_eq_one {N : ℕ} {lam alpha theta : ℝ}
    (hN : 0 < N) (hlam : 0 ≤ lam) (halpha : 0 < alpha) (htheta : theta ≤ 1)
    {a s : ℕ} (has : a + s ≤ N) :
    ∑ m ∈ Finset.range (N + 1), finalSizeProb N lam alpha theta m a s = 1 := by
  revert has
  induction h : a + 2 * s using Nat.strong_induction_on generalizing a s with
  | _ k ih =>
    intro has
    rcases a with _ | a <;> rcases s with _ | s
    · simp only [finalSizeProb]
      rw [Finset.sum_eq_single N]
      · simp
      · intro m hm _
        have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hneq : ¬ (0 = N - m ∧ m ≤ N) := by rintro ⟨heq, _⟩; omega
        simp [hneq]
      · simp
    · simp only [finalSizeProb]
      rw [Finset.sum_eq_single (N - (s + 1))]
      · exact ite_eq_left ⟨by omega, Nat.sub_le N _⟩
      · intro m hm _
        have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hneq : ¬ (s + 1 = N - m ∧ m ≤ N) := by rintro ⟨heq, _⟩; omega
        simp [hneq]
      · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
    · simp only [finalSizeProb]; exact ih (a + 2 * 0) (by omega) rfl (by omega)
    · simp only [finalSizeProb]
      have ih1 := ih (a + 2 + 2 * s) (by omega) rfl (by omega)
      have ih2 := ih (a + 2 * (s + 1)) (by omega) rfl (by omega)
      obtain ⟨_, _, hsum, _, _⟩ := sarvProb_props hN hlam halpha htheta (s + 1)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ih1, ih2, mul_one]
      exact hsum

private lemma markovChainLaw_dirac_map_shift {N : ℕ} (κ : Kernel (SARVState N) (SARVState N))
    [IsMarkovKernel κ] (x : SARVState N) :
    (@TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x) κ _).map
      (fun w j ↦ w (j + 1)) =
      @TauCeti.Probability.markovChainLaw (SARVState N) _ (κ x) κ _ := by
  have hlaw : HasLaw (fun (w : ℕ → SARVState N) j ↦ w (j + 1))
      (@TauCeti.Probability.markovChainLaw (SARVState N) _ (κ x) κ _)
      (@TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x) κ _) := by
    rw [TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton (κ x) κ
      (fun n ↦ (measurable_pi_apply (n + 1)).aemeasurable)]
    intro n u
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
    have hcomp : (fun (w : ℕ → SARVState N) (i : Fin (n + 1)) ↦ w (i.1 + 1)) =
        (fun (v : Fin (n + 2) → SARVState N) (i : Fin (n + 1)) ↦ v i.succ) ∘
          (fun (w : ℕ → SARVState N) (i : Fin (n + 2)) ↦ w i.1) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_apply (by fun_prop) (measurableSet_singleton u)]
    have hpre : ((fun (v : Fin (n + 2) → SARVState N) (i : Fin (n + 1)) ↦ v i.succ) ⁻¹' {u}) =
        ⋃ z : SARVState N, {Fin.cons z u} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, funext_iff]
      exact ⟨fun h ↦ ⟨v 0, fun i ↦ Fin.cases rfl h i⟩, fun ⟨z, hz⟩ i ↦ by simpa using hz i.succ⟩
    rw [hpre, measure_iUnion (fun z₁ z₂ hne ↦ Set.disjoint_singleton.mpr fun heq ↦
          hne (by simpa using congrFun heq 0))
        (fun _ ↦ measurableSet_singleton _)]
    simp_rw [TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
      Measure.dirac_apply' x (measurableSet_singleton _), Set.indicator_singleton,
      Pi.single_apply]
    rw [tsum_eq_single x (fun z hz ↦ by simp [Ne.symm hz])]
    simp [Fin.prod_univ_succ]
  exact hlaw.map_eq

private lemma markovChainLaw_dirac_shift_apply {N : ℕ} (κ : Kernel (SARVState N) (SARVState N))
    [IsMarkovKernel κ] (x : SARVState N) {E : Set (ℕ → SARVState N)} (hE : MeasurableSet E) :
    @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x) κ _
        {w | (fun j ↦ w (j + 1)) ∈ E} =
      ∑' z : SARVState N,
        κ x {z} * @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac z) κ _ E := by
  have hm : Measurable (fun (w : ℕ → SARVState N) j ↦ w (j + 1)) := by fun_prop
  change (@TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x) κ _)
    ((fun (w : ℕ → SARVState N) j ↦ w (j + 1)) ⁻¹' E) = _
  rw [← Measure.map_apply hm hE, markovChainLaw_dirac_map_shift, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hE (Kernel.aemeasurable _), lintegral_countable']
  refine tsum_congr fun z ↦ ?_
  rw [ProbabilityTheory.Kernel.markovChainKernel_apply, mul_comm]

/-- Exact coupling between `finalSizeProb` and the canonical trajectory measure
`TauCeti.Probability.markovChainLaw`: `P_m(a, s)` equals the probability that the chain started at
`(a, s)` is absorbed at `(0, N - m)` by step `a + 2 s`. -/
theorem finalSizeProb_eq_markovChainLaw_absorption {N : ℕ} {lam alpha theta : ℝ}
    (hN : 0 < N) (hlam : 0 ≤ lam) (halpha : 0 < alpha) (htheta : theta ≤ 1)
    {m a s : ℕ} (hm : m ≤ N) (has : a + s ≤ N) :
    ENNReal.ofReal (finalSizeProb N lam alpha theta m a s) =
      @TauCeti.Probability.markovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a, s), has⟩ : SARVState N))
        (sarvTransitionKernel N lam alpha theta)
        (isMarkovKernel_sarvTransitionKernel hN hlam halpha htheta)
        {w | w (a + 2 * s) = ⟨(0, N - m), by omega⟩} := by
  let κ := sarvTransitionKernel N lam alpha theta
  have : IsMarkovKernel κ := isMarkovKernel_sarvTransitionKernel hN hlam halpha htheta
  have hstep : ∀ (x : SARVState N) (n : ℕ) (y : SARVState N),
      @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x) κ _
          {w | w (n + 1) = y} =
        ∑' z : SARVState N,
          κ x {z} * @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac z) κ _
            {w | w n = y} := fun x n y ↦
    markovChainLaw_dirac_shift_apply κ x ((measurable_pi_apply n) (measurableSet_singleton y))
  revert has
  induction h : a + 2 * s using Nat.strong_induction_on generalizing a s with
  | _ k ih =>
    intro has
    rcases a with _ | a <;> rcases s with _ | s
    · rw [finalSizeProb, ← h]
      have h0 := @MeasureTheory.Measure.markovChainLaw_setOf_apply_eq_comp
        (SARVState N) _ (Measure.dirac (⟨(0, 0), has⟩ : SARVState N)) κ _ _ 0
        ⟨(0, N - m), by omega⟩
      simp only [pow_zero] at h0
      have h1 : (⇑(1 : ProbabilityTheory.Kernel (SARVState N) (SARVState N))) = Measure.dirac := rfl
      rw [h1, Measure.bind_dirac] at h0
      rw [h0]
      simp [Measure.dirac_apply', Pi.single_apply, eq_comm]
      by_cases hNm : 0 = N - m <;> simp [hNm, hm, Ne.symm]
    · have hk : 0 + 2 * (s + 1) = (2 * s + 1) + 1 := by omega
      rw [finalSizeProb, ← h, hk, hstep]
      have hdirac : ∀ z : SARVState N,
          κ ⟨(0, s + 1), has⟩ {z} = if z = ⟨(0, s + 1), has⟩ then 1 else 0 := fun z ↦ by
        simp [κ, sarvTransitionKernel, sarvStepMeasure, Pi.single_apply, eq_comm]
      simp_rw [hdirac, ite_mul, one_mul, zero_mul, tsum_ite_eq]
      have hself : ∀ (n : ℕ) (y : SARVState N),
          @TauCeti.Probability.markovChainLaw (SARVState N) _
              (Measure.dirac (⟨(0, s + 1), has⟩ : SARVState N)) κ _
            {w | w n = y} = if ⟨(0, s + 1), has⟩ = y then 1 else 0 := by
        intro n y
        induction n with
        | zero =>
          have h0 := @MeasureTheory.Measure.markovChainLaw_setOf_apply_eq_comp
            (SARVState N) _ (Measure.dirac (⟨(0, s + 1), has⟩ : SARVState N)) κ _ _ 0 y
          simp only [pow_zero] at h0
          have h1 : (⇑(1 : ProbabilityTheory.Kernel (SARVState N) (SARVState N))) =
              Measure.dirac := rfl
          rw [h1, Measure.bind_dirac] at h0
          rw [h0]
          simp [Measure.dirac_apply', Pi.single_apply, eq_comm]
        | succ n ihn =>
          rw [hstep]
          simp_rw [hdirac, ite_mul, one_mul, zero_mul, tsum_ite_eq, ihn]
      rw [hself]
      simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and]
      by_cases hNm : s + 1 = N - m <;> simp [hNm, hm]
    · have hkeq : k = a + 1 := by omega
      subst hkeq
      let x₀ : SARVState N := ⟨(a + 1, 0), has⟩
      let x₁ : SARVState N := ⟨(a, 0), by omega⟩
      change ENNReal.ofReal (finalSizeProb N lam alpha theta m (a + 1) 0) =
        @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
          {w | w (a + 1) = ⟨(0, N - m), by omega⟩}
      rw [finalSizeProb, hstep]
      have hdirac : ∀ z : SARVState N, κ x₀ {z} = if z = x₁ then 1 else 0 := fun z ↦ by
        simp [κ, sarvTransitionKernel, sarvStepMeasure, x₀, x₁, Pi.single_apply, eq_comm]
      simp_rw [hdirac, ite_mul, one_mul, zero_mul, tsum_ite_eq]
      simpa [x₁] using ih (a + 2 * 0) (by omega) rfl (by omega)
    · have hkeq : k = (a + 2 + 2 * s) + 1 := by omega
      subst hkeq
      let x₀ : SARVState N := ⟨(a + 1, s + 1), has⟩
      let x₁ : SARVState N := ⟨(a + 2, s), by omega⟩
      let x₂ : SARVState N := ⟨(a, s + 1), by omega⟩
      change ENNReal.ofReal (finalSizeProb N lam alpha theta m (a + 1) (s + 1)) =
        @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
          {w | w ((a + 2 + 2 * s) + 1) = ⟨(0, N - m), by omega⟩}
      rw [finalSizeProb, hstep]
      obtain ⟨hinf, hrec, _, _, _⟩ := sarvProb_props hN hlam halpha htheta (s + 1)
      have hdirac : ∀ z : SARVState N,
          κ x₀ {z} =
            (if z = x₁ then ENNReal.ofReal (sarvInfProb N lam alpha theta (s + 1)) else 0) +
            (if z = x₂ then ENNReal.ofReal (sarvRecProb N lam alpha theta (s + 1)) else 0) :=
        fun z ↦ by
          simp [κ, sarvTransitionKernel, sarvStepMeasure, x₀, x₁, x₂, Pi.single_apply, eq_comm]
      simp_rw [hdirac, add_mul, tsum_add, ite_mul, zero_mul, tsum_ite_eq]
      have ih1 := ih (a + 2 + 2 * s) (by omega) rfl (by omega)
      have ih2 := ih (a + 2 * (s + 1)) (by omega) rfl (by omega)
      have h2eq : a + 2 + 2 * s = a + 2 * (s + 1) := by omega
      obtain ⟨h1_lo, _⟩ := finalSizeProb_mem_Icc hN hlam halpha htheta m (a + 2) s
      obtain ⟨h2_lo, _⟩ := finalSizeProb_mem_Icc hN hlam halpha htheta m a (s + 1)
      rw [ENNReal.ofReal_add (mul_nonneg hinf h1_lo) (mul_nonneg hrec h2_lo),
        ENNReal.ofReal_mul hinf, ENNReal.ofReal_mul hrec, ih1, h2eq, ih2]

private lemma sum_range_shift_eq_sum_Icc (a s : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (s + 1), f (a + 2 + i) =
      ∑ k ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)), f k := by
  refine Finset.sum_bij (fun i _ ↦ a + 2 + i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro _ _ _ _ h; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨k - (a + 2), Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

/-- Maximum simultaneous infection distribution `Q_m(a, s)` solving (`\label{eq9}`) together with
the diagonal normalization `Q_a(a, s) = 1 - \sum_{m=a+1}^{a+s} Q_m(a, s)` from Algorithm 4
(`\label{algfinal}`). -/
noncomputable def maxSizeProb (N : ℕ) (lam alpha theta : ℝ) (m a s : ℕ) : ℝ :=
  match a, s with
  | 0, _ => if m = 0 then 1 else 0
  | a + 1, 0 => if m = a + 1 then 1 else 0
  | a + 1, s + 1 =>
    if m < a + 1 ∨ a + 1 + (s + 1) < m then 0
    else if m = a + 1 then
      1 - ∑ i ∈ Finset.range (s + 1),
        maxSizeProb N lam alpha theta (a + 2 + i) (a + 1) (s + 1)
    else
      sarvInfProb N lam alpha theta (s + 1) * maxSizeProb N lam alpha theta m (a + 2) s +
        sarvRecProb N lam alpha theta (s + 1) * maxSizeProb N lam alpha theta m a (s + 1)
termination_by (a + 2 * s, if m = a then 1 else 0)
decreasing_by
  all_goals
    first
    | exact Prod.Lex.right _ (by split_ifs <;> omega)
    | exact Prod.Lex.left _ _ (by omega)

/-- Boundary equation for `maxSizeProb` at `a = 0`. -/
theorem maxSizeProb_zero (N : ℕ) (lam alpha theta : ℝ) (m s : ℕ) :
    maxSizeProb N lam alpha theta m 0 s = if m = 0 then 1 else 0 := by
  rw [maxSizeProb]

/-- Boundary equation for `maxSizeProb` at `s = 0` and `a + 1`. -/
theorem maxSizeProb_succ_zero (N : ℕ) (lam alpha theta : ℝ) (m a : ℕ) :
    maxSizeProb N lam alpha theta m (a + 1) 0 = if m = a + 1 then 1 else 0 := by
  rw [maxSizeProb]

/-- Recurrence and boundary equation for `maxSizeProb` at `(a + 1, s + 1)`. -/
theorem maxSizeProb_succ_succ (N : ℕ) (lam alpha theta : ℝ) (m a s : ℕ) :
    maxSizeProb N lam alpha theta m (a + 1) (s + 1) =
      if m < a + 1 ∨ a + 1 + (s + 1) < m then 0
      else if m = a + 1 then
        1 - ∑ i ∈ Finset.range (s + 1),
          maxSizeProb N lam alpha theta (a + 2 + i) (a + 1) (s + 1)
      else
        sarvInfProb N lam alpha theta (s + 1) * maxSizeProb N lam alpha theta m (a + 2) s +
          sarvRecProb N lam alpha theta (s + 1) * maxSizeProb N lam alpha theta m a (s + 1) := by
  rw [maxSizeProb]

/-- Literal recurrence (`\label{eq9}`) without the `m > a` restriction on the recurrence clause,
which yields `Q_1^{\mathrm{lit}}(1, s) = 0` because `Q_1(0, s) = 0`. -/
noncomputable def literalMaxSizeProb (N : ℕ) (lam alpha theta : ℝ) (m a s : ℕ) : ℝ :=
  match a, s with
  | 0, _ => if m = 0 then 1 else 0
  | a + 1, 0 => if m = a + 1 then 1 else 0
  | a + 1, s + 1 =>
    if m < a + 1 ∨ a + 1 + (s + 1) < m then 0
    else
      sarvInfProb N lam alpha theta (s + 1) * literalMaxSizeProb N lam alpha theta m (a + 2) s +
        sarvRecProb N lam alpha theta (s + 1) * literalMaxSizeProb N lam alpha theta m a (s + 1)
termination_by a + 2 * s

/-- Erratum counterexample for (`\label{eq9}`): applying the recurrence clause at `m = a = 1, s = 1`
gives `Q_1^{\mathrm{lit}}(1, 1) = 0` and total mass `p_{\mathrm{inf}}(1) < 1` whenever
`\alpha > 0`. -/
theorem erratum_maxSizeProb_literal_deficiency {N : ℕ} {lam alpha theta : ℝ}
    (hN : 0 < N) (hlam : 0 ≤ lam) (halpha : 0 < alpha) (htheta : theta ≤ 1) :
    literalMaxSizeProb N lam alpha theta 1 1 1 = 0 ∧
      literalMaxSizeProb N lam alpha theta 1 1 1 +
        literalMaxSizeProb N lam alpha theta 2 1 1 < 1 := by
  have h1 : literalMaxSizeProb N lam alpha theta 1 1 1 = 0 := by
    rw [literalMaxSizeProb]; simp [literalMaxSizeProb]
  have h2 : literalMaxSizeProb N lam alpha theta 2 1 1 = sarvInfProb N lam alpha theta 1 := by
    rw [literalMaxSizeProb]; simp [literalMaxSizeProb]
  obtain ⟨_, hrec, hsum, _, _⟩ := sarvProb_props hN hlam halpha htheta 1
  have hrec_pos : 0 < sarvRecProb N lam alpha theta 1 := by
    simp only [sarvRecProb]
    have hnum : 0 < (N : ℝ) * alpha := mul_pos (Nat.cast_pos.mpr hN) halpha
    have hinf_nn : 0 ≤ lam * (1 : ℕ) * (1 - theta) :=
      mul_nonneg (mul_nonneg hlam (Nat.cast_nonneg 1)) (sub_nonneg.mpr htheta)
    exact div_pos hnum (by linarith)
  exact ⟨h1, by linarith⟩

/-- Support bound (`\label{eq9}`, fifth clause): `Q_m(a, s) = 0` whenever `m < a` or `a + s < m`. -/
theorem maxSizeProb_zero_of_outside (N : ℕ) (lam alpha theta : ℝ) {m a s : ℕ}
    (hout : m < a ∨ a + s < m) :
    maxSizeProb N lam alpha theta m a s = 0 := by
  rcases a with _ | a <;> rcases s with _ | s
  · rw [maxSizeProb]; exact ite_eq_right (by omega)
  · rw [maxSizeProb]; exact ite_eq_right (by omega)
  · rw [maxSizeProb]; exact ite_eq_right (by omega)
  · rw [maxSizeProb]; exact ite_eq_left hout

/-- Normalization of the maximum size distribution: `\sum_{m = a}^{a + s} Q_m(a, s) = 1` for
every `(a, s)`. -/
theorem sum_maxSizeProb_eq_one (N : ℕ) (lam alpha theta : ℝ) (a s : ℕ) :
    ∑ m ∈ Finset.Icc a (a + s), maxSizeProb N lam alpha theta m a s = 1 := by
  rcases a with _ | a <;> rcases s with _ | s
  · simp [maxSizeProb]
  · simp only [zero_add, maxSizeProb]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm; simp [hm]
    · simp
  · simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, maxSizeProb, ↓reduceIte]
  · have hsplit : Finset.Icc (a + 1) (a + 1 + (s + 1)) =
        insert (a + 1) (Finset.Icc (a + 2) (a + 1 + (s + 1))) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hdiag : maxSizeProb N lam alpha theta (a + 1) (a + 1) (s + 1) =
        1 - ∑ k ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
          maxSizeProb N lam alpha theta k (a + 1) (s + 1) := by
      rw [maxSizeProb]
      have hnot : ¬ (a + 1 < a + 1 ∨ a + 1 + (s + 1) < a + 1) := by omega
      rw [ite_eq_right hnot, ite_eq_left rfl,
        sum_range_shift_eq_sum_Icc a s (fun k ↦ maxSizeProb N lam alpha theta k (a + 1) (s + 1))]
    rw [hsplit, Finset.sum_insert (by simp), hdiag, sub_add_cancel]

/-- Complement identity used in Algorithm 4 (`\label{algfinal}`):
`Q_a(a, s) = 1 - \sum_{m = a + 1}^{a + s} Q_m(a, s)`. -/
theorem maxSizeProb_diag_eq_one_sub_sum (N : ℕ) (lam alpha theta : ℝ) (a s : ℕ) :
    maxSizeProb N lam alpha theta a a s =
      1 - ∑ m ∈ Finset.Icc (a + 1) (a + s), maxSizeProb N lam alpha theta m a s := by
  have htot := sum_maxSizeProb_eq_one N lam alpha theta a s
  have hsplit : Finset.Icc a (a + s) = insert a (Finset.Icc (a + 1) (a + s)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at htot
  linarith

/-- Non-negativity and unit upper bound `0 \le Q_m(a, s) \le 1` for all `m, a, s`. -/
theorem maxSizeProb_mem_Icc {N : ℕ} {lam alpha theta : ℝ}
    (hN : 0 < N) (hlam : 0 ≤ lam) (halpha : 0 < alpha) (htheta : theta ≤ 1) (m a s : ℕ) :
    0 ≤ maxSizeProb N lam alpha theta m a s ∧ maxSizeProb N lam alpha theta m a s ≤ 1 := by
  induction h : a + 2 * s using Nat.strong_induction_on generalizing m a s with
  | _ k ih =>
    rcases a with _ | a <;> rcases s with _ | s
    · rw [maxSizeProb]; split_ifs <;> norm_num
    · rw [maxSizeProb]; split_ifs <;> norm_num
    · rw [maxSizeProb]; split_ifs <;> norm_num
    · obtain ⟨hinf, hrec, hsum, _, _⟩ := sarvProb_props hN hlam halpha htheta (s + 1)
      have hoff : ∀ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
          0 ≤ maxSizeProb N lam alpha theta m' (a + 1) (s + 1) := by
        intro m' hm'
        rw [Finset.mem_Icc] at hm'; rw [maxSizeProb]
        have hnot : ¬ (m' < a + 1 ∨ a + 1 + (s + 1) < m') := by omega
        have hne : m' ≠ a + 1 := by omega
        rw [ite_eq_right hnot, ite_eq_right hne]
        obtain ⟨h1_lo, _⟩ := ih (a + 2 + 2 * s) (by omega) m' (a + 2) s rfl
        obtain ⟨h2_lo, _⟩ := ih (a + 2 * (s + 1)) (by omega) m' a (s + 1) rfl
        exact add_nonneg (mul_nonneg hinf h1_lo) (mul_nonneg hrec h2_lo)
      have htail_le : ∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
          maxSizeProb N lam alpha theta m' (a + 1) (s + 1) ≤ 1 := by
        have hcongr : ∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
            maxSizeProb N lam alpha theta m' (a + 1) (s + 1) =
            sarvInfProb N lam alpha theta (s + 1) *
              (∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
                maxSizeProb N lam alpha theta m' (a + 2) s) +
            sarvRecProb N lam alpha theta (s + 1) *
              (∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
                maxSizeProb N lam alpha theta m' a (s + 1)) := by
          have hitem : ∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
              maxSizeProb N lam alpha theta m' (a + 1) (s + 1) =
              ∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
                (sarvInfProb N lam alpha theta (s + 1) *
                    maxSizeProb N lam alpha theta m' (a + 2) s +
                  sarvRecProb N lam alpha theta (s + 1) *
                    maxSizeProb N lam alpha theta m' a (s + 1)) := by
            refine Finset.sum_congr rfl fun m' hm' ↦ ?_
            rw [Finset.mem_Icc] at hm'; rw [maxSizeProb]
            have hnot : ¬ (m' < a + 1 ∨ a + 1 + (s + 1) < m') := by omega
            have hne : m' ≠ a + 1 := by omega
            rw [ite_eq_right hnot, ite_eq_right hne]
          rw [hitem, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hs1 : ∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
            maxSizeProb N lam alpha theta m' (a + 2) s = 1 := by
          have heq_idx : a + 1 + (s + 1) = a + 2 + s := by omega
          rw [heq_idx, sum_maxSizeProb_eq_one]
        have hs2 : ∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
            maxSizeProb N lam alpha theta m' a (s + 1) ≤ 1 := by
          have hsub : Finset.Icc (a + 2) (a + 1 + (s + 1)) ⊆
              Finset.Icc a (a + 1 + (s + 1)) := fun x hx ↦ by
            rw [Finset.mem_Icc] at hx ⊢; omega
          have hle_big := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦
            (ih (a + 2 * (s + 1)) (by omega) x a (s + 1) rfl).1
          have hsplit_big : Finset.Icc a (a + 1 + (s + 1)) =
              insert (a + 1 + (s + 1)) (Finset.Icc a (a + (s + 1))) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit_big, Finset.sum_insert (by simp),
            maxSizeProb_zero_of_outside N lam alpha theta (Or.inr (by omega)), zero_add,
            sum_maxSizeProb_eq_one] at hle_big
          exact hle_big
        rw [hcongr, hs1, mul_one]; nlinarith
      have htail_nonneg : 0 ≤ ∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
          maxSizeProb N lam alpha theta m' (a + 1) (s + 1) :=
        Finset.sum_nonneg hoff
      rw [maxSizeProb]
      split_ifs with hout hdiag
      · norm_num
      · rw [sum_range_shift_eq_sum_Icc a s
          (fun k ↦ maxSizeProb N lam alpha theta k (a + 1) (s + 1))]
        exact ⟨sub_nonneg.mpr htail_le, by linarith⟩
      · obtain ⟨h1_lo, h1_hi⟩ := ih (a + 2 + 2 * s) (by omega) m (a + 2) s rfl
        obtain ⟨h2_lo, h2_hi⟩ := ih (a + 2 * (s + 1)) (by omega) m a (s + 1) rfl
        refine ⟨add_nonneg (mul_nonneg hinf h1_lo) (mul_nonneg hrec h2_lo), ?_⟩
        nlinarith

private lemma sup_Icc_succ (f : ℕ → ℕ) (n : ℕ) :
    (Finset.Icc 0 (n + 1)).sup f = max (f 0) ((Finset.Icc 0 n).sup (fun j ↦ f (j + 1))) := by
  have hIcc : Finset.Icc 0 (n + 1) = insert 0 ((Finset.Icc 0 n).image (· + 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    refine ⟨fun ⟨_, hk⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases k with _ | k
      · exact Or.inl rfl
      · exact Or.inr ⟨k, ⟨Nat.zero_le _, by omega⟩, rfl⟩
    · rcases h with rfl | ⟨j, ⟨_, hj⟩, rfl⟩ <;> omega
  rw [hIcc, Finset.sup_insert, Finset.sup_image]; rfl

private lemma measurableSet_sup_Icc_eq {N : ℕ} (n m : ℕ) :
    MeasurableSet {w : ℕ → SARVState N | (Finset.Icc 0 n).sup (fun j ↦ (w j).1.1) = m} := by
  let proj : (ℕ → SARVState N) → (↥(Finset.Icc 0 n) → SARVState N) := fun w j ↦ w j.1
  have hproj : Measurable proj := Measurable.of_eval fun j ↦ measurable_pi_apply j.1
  have hfact : {w : ℕ → SARVState N | (Finset.Icc 0 n).sup (fun j ↦ (w j).1.1) = m} =
      proj ⁻¹' {v : ↥(Finset.Icc 0 n) → SARVState N |
        (Finset.Icc 0 n).attach.sup (fun j ↦ (v j).1.1) = m} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hsup : (Finset.Icc 0 n).sup (fun j ↦ (w j).1.1) =
        (Finset.Icc 0 n).attach.sup (fun j ↦ (w j.1).1.1) := by
      conv_lhs => rw [← Finset.attach_map_val (s := Finset.Icc 0 n), Finset.sup_map]
      rfl
    rw [hsup]
  rw [hfact]
  exact hproj (measurableSet_eq_fun Measurable.of_discrete measurable_const)

private lemma maxSizeProb_eq_markovChainLaw_sup_zero {N : ℕ} {lam alpha theta : ℝ}
    (hN : 0 < N) (hlam : 0 ≤ lam) (halpha : 0 < alpha) (htheta : theta ≤ 1)
    {m s : ℕ} (has : 0 + s ≤ N) :
    ENNReal.ofReal (maxSizeProb N lam alpha theta m 0 s) =
      @TauCeti.Probability.markovChainLaw (SARVState N) _
        (Measure.dirac (⟨(0, s), has⟩ : SARVState N))
        (sarvTransitionKernel N lam alpha theta)
        (isMarkovKernel_sarvTransitionKernel hN hlam halpha htheta)
        {w | (Finset.Icc 0 (0 + 2 * s)).sup (fun j ↦ (w j).1.1) = m} := by
  let κ := sarvTransitionKernel N lam alpha theta
  have : IsMarkovKernel κ := isMarkovKernel_sarvTransitionKernel hN hlam halpha htheta
  let x₀ : SARVState N := ⟨(0, s), has⟩
  have hdirac : ∀ z : SARVState N, κ x₀ {z} = if z = x₀ then 1 else 0 := fun z ↦ by
    rcases s with _ | s <;>
      simp [κ, sarvTransitionKernel, sarvStepMeasure, x₀, Pi.single_apply, eq_comm]
  have hmeas_all : ∀ n : ℕ, MeasurableSet {w : ℕ → SARVState N | ∀ j ≤ n, w j = x₀} := by
    intro n
    have heq : {w : ℕ → SARVState N | ∀ j ≤ n, w j = x₀} =
        ⋂ j ∈ Finset.Iic n, {w | w j = x₀} := by ext w; simp [Finset.mem_Iic]
    rw [heq]; exact Finset.measurableSet_biInter _ fun j _ ↦
      measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  have hstay : ∀ n : ℕ, @TauCeti.Probability.markovChainLaw (SARVState N) _
      (Measure.dirac x₀) κ _ {w | ∀ j ≤ n, w j = x₀} = 1 := by
    intro n
    induction n with
    | zero =>
      have h0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ x₀
      rw [← measure_univ (μ := @TauCeti.Probability.markovChainLaw (SARVState N) _
        (Measure.dirac x₀) κ _)]
      refine measure_congr ?_
      filter_upwards [h0] with w hw; simp [hw]
    | succ n ihn =>
      have h0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ x₀
      have hcongr : @TauCeti.Probability.markovChainLaw (SARVState N) _
          (Measure.dirac x₀) κ _ {w | ∀ j ≤ n + 1, w j = x₀} =
        @TauCeti.Probability.markovChainLaw (SARVState N) _
          (Measure.dirac x₀) κ _ {w | ∀ j ≤ n, w (j + 1) = x₀} := by
        refine measure_congr ?_
        filter_upwards [h0] with w hw
        exact ⟨fun hall j hj ↦ hall (j + 1) (by omega), fun hall j hj ↦ by
          rcases j with _ | j
          · exact hw
          · exact hall j (by omega)⟩
      rw [hcongr]
      change @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
        {w | (fun j ↦ w (j + 1)) ∈ {w | ∀ j ≤ n, w j = x₀}} = 1
      rw [markovChainLaw_dirac_shift_apply κ x₀ (hmeas_all n)]
      simp_rw [hdirac, ite_mul, one_mul, zero_mul, tsum_ite_eq, ihn]
  have hae : ∀ᵐ w ∂(@TauCeti.Probability.markovChainLaw (SARVState N) _
      (Measure.dirac x₀) κ _), ∀ j ≤ 0 + 2 * s, w j = x₀ := by
    rw [ae_iff]
    change @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
      {w | ∀ j ≤ 0 + 2 * s, w j = x₀}ᶜ = 0
    rw [prob_compl_eq_one_sub (hmeas_all (0 + 2 * s)), hstay (0 + 2 * s), tsub_self]
  rw [maxSizeProb]
  have hcongr : @TauCeti.Probability.markovChainLaw (SARVState N) _
      (Measure.dirac x₀) κ _ {w | (Finset.Icc 0 (0 + 2 * s)).sup (fun j ↦ (w j).1.1) = m} =
    @TauCeti.Probability.markovChainLaw (SARVState N) _
      (Measure.dirac x₀) κ _ {w | (0 : ℕ) = m} := by
    refine measure_congr ?_
    filter_upwards [hae] with w hw
    have hsup0 : (Finset.Icc 0 (0 + 2 * s)).sup (fun j ↦ (w j).1.1) = 0 :=
      le_antisymm (Finset.sup_le fun j hj ↦ by rw [hw j (Finset.mem_Icc.mp hj).2]) (Nat.zero_le _)
    simp only [hsup0, eq_comm]
  rw [hcongr]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hne : (0 : ℕ) ≠ m := Ne.symm hm0; simp [hm0, hne]

/-- Exact coupling between `maxSizeProb` and the canonical trajectory measure
`TauCeti.Probability.markovChainLaw`: `Q_m(a, s)` equals the probability that the maximum number
of simultaneous infections over steps `0, \dots, a + 2 s` started from `(a, s)` equals `m`. -/
theorem maxSizeProb_eq_markovChainLaw_sup {N : ℕ} {lam alpha theta : ℝ}
    (hN : 0 < N) (hlam : 0 ≤ lam) (halpha : 0 < alpha) (htheta : theta ≤ 1)
    {m a s : ℕ} (has : a + s ≤ N) :
    ENNReal.ofReal (maxSizeProb N lam alpha theta m a s) =
      @TauCeti.Probability.markovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a, s), has⟩ : SARVState N))
        (sarvTransitionKernel N lam alpha theta)
        (isMarkovKernel_sarvTransitionKernel hN hlam halpha htheta)
        {w | (Finset.Icc 0 (a + 2 * s)).sup (fun j ↦ (w j).1.1) = m} := by
  let κ := sarvTransitionKernel N lam alpha theta
  have : IsMarkovKernel κ := isMarkovKernel_sarvTransitionKernel hN hlam halpha htheta
  revert has
  induction h : a + 2 * s using Nat.strong_induction_on generalizing m a s with
  | _ k ih =>
    intro has
    rcases a with _ | a
    · rw [← h]; exact maxSizeProb_eq_markovChainLaw_sup_zero hN hlam halpha htheta has
    · rcases s with _ | s
      · have hkeq : k = a + 1 := by omega
        subst hkeq
        let x₀ : SARVState N := ⟨(a + 1, 0), has⟩
        let x₁ : SARVState N := ⟨(a, 0), by omega⟩
        have hdirac : ∀ z : SARVState N, κ x₀ {z} = if z = x₁ then 1 else 0 := fun z ↦ by
          simp [κ, sarvTransitionKernel, sarvStepMeasure, x₀, x₁, Pi.single_apply, eq_comm]
        have hae_tail : ∀ᵐ w ∂(@TauCeti.Probability.markovChainLaw (SARVState N) _
            (Measure.dirac x₀) κ _), (Finset.Icc 0 a).sup (fun j ↦ (w (j + 1)).1.1) = a := by
          rw [ae_iff]
          change @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
            ((fun (w : ℕ → SARVState N) j ↦ w (j + 1)) ⁻¹'
              {w | (Finset.Icc 0 a).sup (fun j ↦ (w j).1.1) = a})ᶜ = 0
          have hm : Measurable (fun (w : ℕ → SARVState N) j ↦ w (j + 1)) := by fun_prop
          rw [prob_compl_eq_one_sub (hm (measurableSet_sup_Icc_eq a a))]
          have h1 : @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
              ((fun (w : ℕ → SARVState N) j ↦ w (j + 1)) ⁻¹'
                {w | (Finset.Icc 0 a).sup (fun j ↦ (w j).1.1) = a}) = 1 := by
            change @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
              {w | (fun j ↦ w (j + 1)) ∈ {w | (Finset.Icc 0 a).sup (fun j ↦ (w j).1.1) = a}} = 1
            rw [markovChainLaw_dirac_shift_apply κ x₀ (measurableSet_sup_Icc_eq a a)]
            simp_rw [hdirac, ite_mul, one_mul, zero_mul, tsum_ite_eq]
            have hih := @ih (a + 2 * 0) (by omega) a a 0 rfl (by omega : a + 0 ≤ N)
            have hmax : maxSizeProb N lam alpha theta a a 0 = 1 := by
              rcases a with _ | a'
              · rw [maxSizeProb_zero]; simp
              · rw [maxSizeProb_succ_zero]; simp
            simp only [hmax, ENNReal.ofReal_one] at hih
            exact hih.symm
          rw [h1, tsub_self]
        have h0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ x₀
        rw [maxSizeProb]
        have hcongr : @TauCeti.Probability.markovChainLaw (SARVState N) _
            (Measure.dirac x₀) κ _
            {w | (Finset.Icc 0 (a + 1)).sup (fun j ↦ (w j).1.1) = m} =
          @TauCeti.Probability.markovChainLaw (SARVState N) _
            (Measure.dirac x₀) κ _ {w | a + 1 = m} := by
          refine measure_congr ?_
          filter_upwards [h0, hae_tail] with w hw0 hwtail
          rw [sup_Icc_succ (fun j ↦ (w j).1.1), hw0, hwtail]
          have hmax : max (a + 1) a = a + 1 := Nat.max_eq_left (by omega)
          simp only [x₀, hmax, eq_comm]
        rw [hcongr]
        by_cases hma : m = a + 1
        · subst hma; simp
        · have hne : a + 1 ≠ m := Ne.symm hma; simp [hma, hne]
      · have hkeq : k = (a + 2 + 2 * s) + 1 := by omega
        subst hkeq
        let n := a + 2 + 2 * s
        let x₀ : SARVState N := ⟨(a + 1, s + 1), has⟩
        let x₁ : SARVState N := ⟨(a + 2, s), by omega⟩
        let x₂ : SARVState N := ⟨(a, s + 1), by omega⟩
        have hx₀_a : x₀.1.1 = a + 1 := rfl
        obtain ⟨hinf, hrec, _, _, _⟩ := sarvProb_props hN hlam halpha htheta (s + 1)
        have hdirac : ∀ z : SARVState N,
            κ x₀ {z} =
              (if z = x₁ then ENNReal.ofReal (sarvInfProb N lam alpha theta (s + 1)) else 0) +
              (if z = x₂ then ENNReal.ofReal (sarvRecProb N lam alpha theta (s + 1)) else 0) :=
          fun z ↦ by
            simp [κ, sarvTransitionKernel, sarvStepMeasure, x₀, x₁, x₂, Pi.single_apply, eq_comm]
        have htail_formula : ∀ m' : ℕ,
            @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
                {w | (Finset.Icc 0 n).sup (fun j ↦ (w (j + 1)).1.1) = m'} =
              ENNReal.ofReal
                (sarvInfProb N lam alpha theta (s + 1) * maxSizeProb N lam alpha theta m' (a +
                  2) s +
                 sarvRecProb N lam alpha theta (s + 1) * maxSizeProb N lam alpha theta m' a (s +
                   1)) := by
          intro m'
          change @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
            {w | (fun j ↦ w (j + 1)) ∈ {w | (Finset.Icc 0 n).sup (fun j ↦ (w j).1.1) = m'}} = _
          rw [markovChainLaw_dirac_shift_apply κ x₀ (measurableSet_sup_Icc_eq n m')]
          simp_rw [hdirac, add_mul, tsum_add, ite_mul, zero_mul, tsum_ite_eq]
          have ih1 := @ih (a + 2 + 2 * s) (by omega) m' (a + 2) s rfl (by omega : a + 2 + s ≤ N)
          have ih2 := @ih (a + 2 * (s + 1)) (by omega) m' a (s + 1) rfl
            (by omega : a + (s + 1) ≤ N)
          have h2eq : a + 2 * (s + 1) = n := by omega
          rw [h2eq] at ih2
          obtain ⟨h1_lo, _⟩ := maxSizeProb_mem_Icc hN hlam halpha htheta m' (a + 2) s
          obtain ⟨h2_lo, _⟩ := maxSizeProb_mem_Icc hN hlam halpha htheta m' a (s + 1)
          rw [ENNReal.ofReal_add (mul_nonneg hinf h1_lo) (mul_nonneg hrec h2_lo),
            ENNReal.ofReal_mul hinf, ENNReal.ofReal_mul hrec, ih1, ih2]
        have h0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ x₀
        have hoff_case : ∀ m' : ℕ, m' < a + 1 ∨ a + 1 + (s + 1) < m' →
            @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
              {w | (Finset.Icc 0 (n + 1)).sup (fun j ↦ (w j).1.1) = m'} = 0 := by
          intro m' hout'
          rcases hout' with hlt | hgt
          · have hcongr : @TauCeti.Probability.markovChainLaw (SARVState N) _
                (Measure.dirac x₀) κ _
                {w | (Finset.Icc 0 (n + 1)).sup (fun j ↦ (w j).1.1) = m'} =
              @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _ ∅ := by
              refine measure_congr ?_
              filter_upwards [h0] with w hw
              rw [sup_Icc_succ (fun j ↦ (w j).1.1), hw, hx₀_a, Nat.max_def]
              simp only [Set.mem_empty_iff_false, iff_false]
              split_ifs <;> omega
            rw [hcongr, measure_empty]
          · have hcongr : @TauCeti.Probability.markovChainLaw (SARVState N) _
                (Measure.dirac x₀) κ _
                {w | (Finset.Icc 0 (n + 1)).sup (fun j ↦ (w j).1.1) = m'} =
              @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
                {w | (Finset.Icc 0 n).sup (fun j ↦ (w (j + 1)).1.1) = m'} := by
              refine measure_congr ?_
              filter_upwards [h0] with w hw
              rw [sup_Icc_succ (fun j ↦ (w j).1.1), hw, hx₀_a, Nat.max_def]
              split_ifs <;> omega
            rw [hcongr, htail_formula,
              maxSizeProb_zero_of_outside N lam alpha theta (Or.inr (by omega)),
              maxSizeProb_zero_of_outside N lam alpha theta (Or.inr (by omega)),
              mul_zero, mul_zero, add_zero, ENNReal.ofReal_zero]
        have hgt_case : ∀ m' : ℕ, a + 2 ≤ m' → m' ≤ a + 1 + (s + 1) →
            @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
                {w | (Finset.Icc 0 (n + 1)).sup (fun j ↦ (w j).1.1) = m'} =
              ENNReal.ofReal (maxSizeProb N lam alpha theta m' (a + 1) (s + 1)) := by
          intro m' hlo hhi
          have hcongr : @TauCeti.Probability.markovChainLaw (SARVState N) _
              (Measure.dirac x₀) κ _
              {w | (Finset.Icc 0 (n + 1)).sup (fun j ↦ (w j).1.1) = m'} =
            @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
              {w | (Finset.Icc 0 n).sup (fun j ↦ (w (j + 1)).1.1) = m'} := by
            refine measure_congr ?_
            filter_upwards [h0] with w hw
            rw [sup_Icc_succ (fun j ↦ (w j).1.1), hw, hx₀_a, Nat.max_def]
            split_ifs <;> omega
          rw [hcongr, htail_formula, maxSizeProb]
          have hnot : ¬ (m' < a + 1 ∨ a + 1 + (s + 1) < m') := by omega
          have hne : m' ≠ a + 1 := by omega
          rw [ite_eq_right hnot, ite_eq_right hne]
        by_cases hout : m < a + 1 ∨ a + 1 + (s + 1) < m
        · rw [maxSizeProb_zero_of_outside N lam alpha theta hout, ENNReal.ofReal_zero,
            hoff_case m hout]
        · rcases eq_or_ne m (a + 1) with rfl | hma
          · have hdisj : (Finset.Icc (a + 1 + (s + 1) + 1) N : Set ℕ).PairwiseDisjoint
                fun m' ↦ {w : ℕ →
                  SARVState N | (Finset.Icc 0 (n + 1)).sup (fun j ↦ (w j).1.1) = m'} :=
              fun m₁ _ m₂ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
                hne ((Set.mem_ofPred_eq.mp h1).symm.trans (Set.mem_ofPred_eq.mp h2))
            have hdisj2 : (Finset.Icc (a + 1) (a + 1 + (s + 1)) : Set ℕ).PairwiseDisjoint
                fun m' ↦ {w : ℕ →
                  SARVState N | (Finset.Icc 0 (n + 1)).sup (fun j ↦ (w j).1.1) = m'} :=
              fun m₁ _ m₂ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
                hne ((Set.mem_ofPred_eq.mp h1).symm.trans (Set.mem_ofPred_eq.mp h2))
            have hae_range : ∀ᵐ w ∂(@TauCeti.Probability.markovChainLaw (SARVState N) _
                (Measure.dirac x₀) κ _),
                (Finset.Icc 0 (n + 1)).sup (fun j ↦ (w j).1.1) ∈
                  Finset.Icc (a + 1) (a + 1 + (s + 1)) := by
              have hae_leN : ∀ᵐ w ∂(@TauCeti.Probability.markovChainLaw (SARVState N) _
                  (Measure.dirac x₀) κ _),
                  (Finset.Icc 0 (n + 1)).sup (fun j ↦ (w j).1.1) ≤ N :=
                Filter.Eventually.of_forall fun w ↦ Finset.sup_le fun j _ ↦ by
                  have := (w j).2; omega
              have hae_ge : ∀ᵐ w ∂(@TauCeti.Probability.markovChainLaw (SARVState N) _
                  (Measure.dirac x₀) κ _),
                  a + 1 ≤ (Finset.Icc 0 (n + 1)).sup (fun j ↦ (w j).1.1) := by
                filter_upwards [h0] with w hw
                have hle0 := Finset.le_sup (f := fun j ↦ (w j).1.1)
                  (Finset.left_mem_Icc.mpr (Nat.zero_le (n + 1)))
                simp only [hw, hx₀_a] at hle0; exact hle0
              have hbig_zero : @TauCeti.Probability.markovChainLaw (SARVState N) _
                  (Measure.dirac x₀) κ _
                  (⋃ m' ∈ Finset.Icc (a + 1 + (s + 1) + 1) N,
                    {w | (Finset.Icc 0 (n + 1)).sup (fun j ↦ (w j).1.1) = m'}) = 0 := by
                rw [measure_biUnion_finset hdisj (fun m' _ ↦ measurableSet_sup_Icc_eq (n + 1) m')]
                exact Finset.sum_eq_zero fun m' hm' ↦
                  hoff_case m' (Or.inr (by have := (Finset.mem_Icc.mp hm').1; omega))
              have hae_nb : ∀ᵐ w ∂(@TauCeti.Probability.markovChainLaw (SARVState N) _
                  (Measure.dirac x₀) κ _),
                  w ∉ ⋃ m' ∈ Finset.Icc (a + 1 + (s + 1) + 1) N,
                    {w | (Finset.Icc 0 (n + 1)).sup (fun j ↦ (w j).1.1) = m'} :=
                compl_mem_ae_iff.mpr (by simpa using hbig_zero)
              filter_upwards [hae_leN, hae_ge, hae_nb] with w hleN hge hnb
              rw [Finset.mem_Icc]; refine ⟨hge, ?_⟩
              by_contra hgt; apply hnb
              simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq, exists_prop]
              exact ⟨(Finset.Icc 0 (n + 1)).sup (fun j ↦ (w j).1.1), ⟨by omega, hleN⟩, rfl⟩
            have huniv : (1 : ENNReal) =
                ∑ m' ∈ Finset.Icc (a + 1) (a + 1 + (s + 1)),
                  @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
                    {w | (Finset.Icc 0 (n + 1)).sup (fun j ↦ (w j).1.1) = m'} := by
              have hcongr_u : @TauCeti.Probability.markovChainLaw (SARVState N) _
                  (Measure.dirac x₀) κ _ Set.univ =
                @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
                  (⋃ m' ∈ Finset.Icc (a + 1) (a + 1 + (s + 1)),
                    {w | (Finset.Icc 0 (n + 1)).sup (fun j ↦ (w j).1.1) = m'}) := by
                refine measure_congr ?_
                filter_upwards [hae_range] with w hw
                simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, true_iff]
                exact ⟨_, hw, rfl⟩
              have huniv_one : @TauCeti.Probability.markovChainLaw (SARVState N) _
                  (Measure.dirac x₀) κ _ Set.univ = 1 := measure_univ
              rw [← huniv_one, hcongr_u,
                measure_biUnion_finset hdisj2 (fun m' _ ↦ measurableSet_sup_Icc_eq (n + 1) m')]
            have hsplit : Finset.Icc (a + 1) (a + 1 + (s + 1)) =
                insert (a + 1) (Finset.Icc (a + 2) (a + 1 + (s + 1))) := by
              ext m'; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)] at huniv
            have htail_eq : ∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
                @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
                  {w | (Finset.Icc 0 (n + 1)).sup (fun j ↦ (w j).1.1) = m'} =
              ENNReal.ofReal (∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
                maxSizeProb N lam alpha theta m' (a + 1) (s + 1)) := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun m' _ ↦
                (maxSizeProb_mem_Icc hN hlam halpha htheta m' (a + 1) (s + 1)).1)]
              exact Finset.sum_congr rfl fun m' hm' ↦
                hgt_case m' (Finset.mem_Icc.mp hm').1 (Finset.mem_Icc.mp hm').2
            rw [htail_eq] at huniv
            have hreal_sum : maxSizeProb N lam alpha theta (a + 1) (a + 1) (s + 1) +
                ∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
                  maxSizeProb N lam alpha theta m' (a + 1) (s + 1) = 1 := by
              rw [maxSizeProb_diag_eq_one_sub_sum, sub_add_cancel]
            have henn_sum : ENNReal.ofReal (maxSizeProb N lam alpha theta (a + 1) (a + 1) (s + 1)) +
                ENNReal.ofReal (∑ m' ∈ Finset.Icc (a + 2) (a + 1 + (s + 1)),
                  maxSizeProb N lam alpha theta m' (a + 1) (s + 1)) = 1 := by
              rw [← ENNReal.ofReal_add
                (maxSizeProb_mem_Icc hN hlam halpha htheta (a + 1) (a + 1) (s + 1)).1
                (Finset.sum_nonneg fun m' _ ↦
                  (maxSizeProb_mem_Icc hN hlam halpha htheta m' (a + 1) (s + 1)).1),
                hreal_sum, ENNReal.ofReal_one]
            exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (henn_sum.trans huniv)
          · exact (hgt_case m (by omega) (by omega)).symm

private def sarvGoodStep {N : ℕ} (x y : SARVState N) : Prop :=
  (x.1.1 = 0 → y = x) ∧ (x.1.1 ≠ 0 → y.1.1 + 2 * y.1.2 + 1 = x.1.1 + 2 * x.1.2)

private lemma sarvTransitionKernel_not_goodStep_eq_zero {N : ℕ}
    (lam alpha theta : ℝ) (x : SARVState N) :
    sarvTransitionKernel N lam alpha theta x {y | ¬ sarvGoodStep x y} = 0 := by
  rcases x with ⟨⟨_ | a, _ | s⟩, hle⟩
  · have hgood : sarvGoodStep (⟨(0, 0), hle⟩ : SARVState N) ⟨(0, 0), hle⟩ :=
      ⟨fun _ ↦ rfl, fun h ↦ (h rfl).elim⟩
    rw [sarvTransitionKernel_apply_zero N lam alpha theta 0 hle,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp [hgood]
  · have hgood : sarvGoodStep (⟨(0, s + 1), hle⟩ : SARVState N) ⟨(0, s + 1), hle⟩ :=
      ⟨fun _ ↦ rfl, fun h ↦ (h rfl).elim⟩
    rw [sarvTransitionKernel_apply_zero N lam alpha theta (s + 1) (by omega),
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp [hgood]
  · have hgood : sarvGoodStep (⟨(a + 1, 0), hle⟩ : SARVState N) ⟨(a, 0), by omega⟩ :=
      ⟨fun h ↦ by simp at h, fun _ ↦ by simp⟩
    rw [sarvTransitionKernel_apply_succ_zero N lam alpha theta a hle,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp [hgood]
  · have hgood1 : sarvGoodStep (⟨(a + 1, s + 1), hle⟩ : SARVState N) ⟨(a + 2, s), by omega⟩ :=
      ⟨fun h ↦ by simp at h, fun _ ↦ by simp; omega⟩
    have hgood2 : sarvGoodStep (⟨(a + 1, s + 1), hle⟩ : SARVState N) ⟨(a, s + 1), by omega⟩ :=
      ⟨fun h ↦ by simp at h, fun _ ↦ by simp; omega⟩
    rw [sarvTransitionKernel_apply_succ_succ N lam alpha theta a s hle]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp [hgood1, hgood2]

private lemma markovChainLaw_dirac_ae_goodStep {N : ℕ} {lam alpha theta : ℝ}
    (hN : 0 < N) (hlam : 0 ≤ lam) (halpha : 0 < alpha) (htheta : theta ≤ 1)
    (x₀ : SARVState N) (j : ℕ) :
    ∀ᵐ w ∂(@TauCeti.Probability.markovChainLaw (SARVState N) _
        (Measure.dirac x₀)
        (sarvTransitionKernel N lam alpha theta)
        (isMarkovKernel_sarvTransitionKernel hN hlam halpha htheta)),
      sarvGoodStep (w j) (w (j + 1)) := by
  let κ := sarvTransitionKernel N lam alpha theta
  have : IsMarkovKernel κ := isMarkovKernel_sarvTransitionKernel hN hlam halpha htheta
  rw [ae_iff]
  induction j generalizing x₀ with
  | zero =>
    have h0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ x₀
    have hcongr : @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
        {w | ¬ sarvGoodStep (w 0) (w 1)} =
      @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
        {w | (fun k ↦ w (k + 1)) ∈ {v | ¬ sarvGoodStep x₀ (v 0)}} := by
      refine measure_congr ?_
      filter_upwards [h0] with w hw
      rw [hw]
    have hpre : {v : ℕ → SARVState N | ¬ sarvGoodStep x₀ (v 0)} =
        (fun v : ℕ → SARVState N ↦ v 0) ⁻¹' {y : SARVState N | ¬ sarvGoodStep x₀ y} := by
      ext v; simp
    have hmeas : MeasurableSet {v : ℕ → SARVState N | ¬ sarvGoodStep x₀ (v 0)} := by
      rw [hpre]
      exact (measurable_pi_apply 0) MeasurableSet.of_discrete
    change @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
      {w | ¬ sarvGoodStep (w 0) (w 1)} = 0
    rw [hcongr, markovChainLaw_dirac_shift_apply κ x₀ hmeas]
    refine tsum_eq_zero_iff.mpr fun z ↦ ?_
    by_cases hgood : sarvGoodStep x₀ z
    · have hz0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ z
      have hzero : @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac z) κ _
          {v | ¬ sarvGoodStep x₀ (v 0)} = 0 := by
        rw [← measure_empty (μ := @TauCeti.Probability.markovChainLaw (SARVState N) _
          (Measure.dirac z) κ _)]
        refine measure_congr ?_
        filter_upwards [hz0] with v hv
        simp [hv, hgood]
      rw [hzero, mul_zero]
    · have hk0 : κ x₀ {z} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hgood)
          (sarvTransitionKernel_not_goodStep_eq_zero lam alpha theta x₀)
      rw [hk0, zero_mul]
  | succ j ih =>
    have hpre : {v : ℕ → SARVState N | ¬ sarvGoodStep (v j) (v (j + 1))} =
        (fun v : ℕ → SARVState N ↦ (v j, v (j + 1))) ⁻¹'
          {p : SARVState N × SARVState N | ¬ sarvGoodStep p.1 p.2} := by
      ext v; simp
    have hmeas : MeasurableSet {v : ℕ → SARVState N | ¬ sarvGoodStep (v j) (v (j + 1))} := by
      rw [hpre]
      exact ((measurable_pi_apply j).prodMk (measurable_pi_apply (j + 1)))
        MeasurableSet.of_discrete
    change @TauCeti.Probability.markovChainLaw (SARVState N) _ (Measure.dirac x₀) κ _
      {w | (fun k ↦ w (k + 1)) ∈ {v | ¬ sarvGoodStep (v j) (v (j + 1))}} = 0
    rw [markovChainLaw_dirac_shift_apply κ x₀ hmeas]
    refine tsum_eq_zero_iff.mpr fun z ↦ ?_
    rw [ih z, mul_zero]

private lemma sarvGoodStep_const_of_zero {N : ℕ} {w : ℕ → SARVState N}
    (hstep : ∀ j, sarvGoodStep (w j) (w (j + 1))) {j n : ℕ}
    (hj : (w j).1.1 = 0) (hjn : j ≤ n) :
    w n = w j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjn
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (w (j + k)).1.1 = 0 := by rw [ih (by omega)]; exact hj
    exact (hstep (j + k)).1 hk |>.trans (ih (by omega))

private lemma sarvGoodStep_invariant {N : ℕ} {w : ℕ → SARVState N} {a s : ℕ} {has : a + s ≤ N}
    (hw0 : w 0 = ⟨(a, s), has⟩) (hstep : ∀ j, sarvGoodStep (w j) (w (j + 1))) (j : ℕ) :
    (w j).1.1 = 0 ∨ (w j).1.1 + 2 * (w j).1.2 + j = a + 2 * s := by
  induction j with
  | zero =>
    right
    rw [hw0]
    simp
  | succ j ih =>
    rcases ih with hj0 | hjinv
    · left
      rw [(hstep j).1 hj0]
      exact hj0
    · by_cases hj0 : (w j).1.1 = 0
      · left
        rw [(hstep j).1 hj0]
        exact hj0
      · right
        have hdec := (hstep j).2 hj0
        omega

/-- Almost sure absorption and trajectory stationarity at and after `a + 2 * s`:
along the discrete-time SARV chain started at `(a, s)`, almost surely `A(a + 2 * s) = 0`,
the chain remains constant for all `n ≥ a + 2 * s`, and hence the running maximum of active
infectious individuals stabilizes by step `a + 2 * s`. -/
theorem sarvTransitionKernel_ae_eq_of_ge_absorption {N : ℕ} {lam alpha theta : ℝ}
    (hN : 0 < N) (hlam : 0 ≤ lam) (halpha : 0 < alpha) (htheta : theta ≤ 1)
    {a s : ℕ} (has : a + s ≤ N) :
    ∀ᵐ w ∂(@TauCeti.Probability.markovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a, s), has⟩ : SARVState N))
        (sarvTransitionKernel N lam alpha theta)
        (isMarkovKernel_sarvTransitionKernel hN hlam halpha htheta)),
      (w (a + 2 * s)).1.1 = 0 ∧
      (∀ n ≥ a + 2 * s, w n = w (a + 2 * s)) ∧
      (∀ n ≥ a + 2 * s,
        (Finset.Icc 0 n).sup (fun j ↦ (w j).1.1) =
          (Finset.Icc 0 (a + 2 * s)).sup (fun j ↦ (w j).1.1)) := by
  let κ := sarvTransitionKernel N lam alpha theta
  have : IsMarkovKernel κ := isMarkovKernel_sarvTransitionKernel hN hlam halpha htheta
  let x₀ : SARVState N := ⟨(a, s), has⟩
  have h0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ x₀
  have hstep_all : ∀ᵐ w ∂(@TauCeti.Probability.markovChainLaw (SARVState N) _
      (Measure.dirac x₀) κ _), ∀ j : ℕ, sarvGoodStep (w j) (w (j + 1)) :=
    ae_all_iff.mpr fun j ↦ markovChainLaw_dirac_ae_goodStep hN hlam halpha htheta x₀ j
  filter_upwards [h0, hstep_all] with w hw0 hstep
  have hzero : (w (a + 2 * s)).1.1 = 0 := by
    rcases sarvGoodStep_invariant hw0 hstep (a + 2 * s) with h | h
    · exact h
    · omega
  have hconst : ∀ n ≥ a + 2 * s, w n = w (a + 2 * s) :=
    fun n hn ↦ sarvGoodStep_const_of_zero hstep hzero hn
  refine ⟨hzero, hconst, fun n hn ↦ le_antisymm ?_ ?_⟩
  · refine Finset.sup_le fun j hj ↦ ?_
    have hj_le : j ≤ n := (Finset.mem_Icc.mp hj).2
    by_cases hja : j ≤ a + 2 * s
    · exact Finset.le_sup (f := fun j ↦ (w j).1.1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hja⟩)
    · have hwj : w j = w (a + 2 * s) := hconst j (by omega)
      rw [hwj, hzero]
      exact Nat.zero_le _
  · exact Finset.sup_le fun j hj ↦
      Finset.le_sup (f := fun j ↦ (w j).1.1)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_trans (Finset.mem_Icc.mp hj).2 hn⟩)

/-- Exact coupling between the fixed time horizon `a + 2 * s` and the hitting time
`\tau = \inf \{j \ge 0 : A(j) = 0\}` (`\label{final}`): almost surely `\tau \le a + 2 * s`,
`A(\tau) = 0`, the chain at `a + 2 * s` agrees with the chain at `\tau`, and the running
maximum up to `\tau` equals the running maximum up to `a + 2 * s`. -/
theorem sarvTransitionKernel_ae_hittingTime {N : ℕ} {lam alpha theta : ℝ}
    (hN : 0 < N) (hlam : 0 ≤ lam) (halpha : 0 < alpha) (htheta : theta ≤ 1)
    {a s : ℕ} (has : a + s ≤ N) :
    ∀ᵐ w ∂(@TauCeti.Probability.markovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a, s), has⟩ : SARVState N))
        (sarvTransitionKernel N lam alpha theta)
        (isMarkovKernel_sarvTransitionKernel hN hlam halpha htheta)),
      sInf {j : ℕ | (w j).1.1 = 0} ≤ a + 2 * s ∧
      (w (sInf {j : ℕ | (w j).1.1 = 0})).1.1 = 0 ∧
      w (a + 2 * s) = w (sInf {j : ℕ | (w j).1.1 = 0}) ∧
      (Finset.Icc 0 (sInf {j : ℕ | (w j).1.1 = 0})).sup (fun j ↦ (w j).1.1) =
        (Finset.Icc 0 (a + 2 * s)).sup (fun j ↦ (w j).1.1) := by
  let κ := sarvTransitionKernel N lam alpha theta
  have : IsMarkovKernel κ := isMarkovKernel_sarvTransitionKernel hN hlam halpha htheta
  let x₀ : SARVState N := ⟨(a, s), has⟩
  have h0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ x₀
  have hstep_all : ∀ᵐ w ∂(@TauCeti.Probability.markovChainLaw (SARVState N) _
      (Measure.dirac x₀) κ _), ∀ j : ℕ, sarvGoodStep (w j) (w (j + 1)) :=
    ae_all_iff.mpr fun j ↦ markovChainLaw_dirac_ae_goodStep hN hlam halpha htheta x₀ j
  filter_upwards [h0, hstep_all] with w hw0 hstep
  have hzero : (w (a + 2 * s)).1.1 = 0 := by
    rcases sarvGoodStep_invariant hw0 hstep (a + 2 * s) with h | h
    · exact h
    · omega
  have hmem : a + 2 * s ∈ {j : ℕ | (w j).1.1 = 0} := hzero
  have hle : sInf {j : ℕ | (w j).1.1 = 0} ≤ a + 2 * s := Nat.sInf_le hmem
  have hτ_zero : (w (sInf {j : ℕ | (w j).1.1 = 0})).1.1 = 0 :=
    Nat.sInf_mem ⟨a + 2 * s, hmem⟩
  have hweq : w (a + 2 * s) = w (sInf {j : ℕ | (w j).1.1 = 0}) :=
    sarvGoodStep_const_of_zero hstep hτ_zero hle
  refine ⟨hle, hτ_zero, hweq, le_antisymm ?_ ?_⟩
  · exact Finset.sup_le fun j hj ↦
      Finset.le_sup (f := fun j ↦ (w j).1.1)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_trans (Finset.mem_Icc.mp hj).2 hle⟩)
  · refine Finset.sup_le fun j hj ↦ ?_
    by_cases hjτ : j ≤ sInf {j : ℕ | (w j).1.1 = 0}
    · exact Finset.le_sup (f := fun j ↦ (w j).1.1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hjτ⟩)
    · have hwj : w j = w (sInf {j : ℕ | (w j).1.1 = 0}) :=
        sarvGoodStep_const_of_zero hstep hτ_zero (by omega)
      rw [hwj, hτ_zero]
      exact Nat.zero_le _

/-- Final size probability `P_m(a, s)` expressed directly at the hitting time
`\tau = \inf \{j \ge 0 : A(j) = 0\}`. -/
theorem finalSizeProb_eq_markovChainLaw_hittingTime {N : ℕ} {lam alpha theta : ℝ}
    (hN : 0 < N) (hlam : 0 ≤ lam) (halpha : 0 < alpha) (htheta : theta ≤ 1)
    {m a s : ℕ} (hm : m ≤ N) (has : a + s ≤ N) :
    ENNReal.ofReal (finalSizeProb N lam alpha theta m a s) =
      @TauCeti.Probability.markovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a, s), has⟩ : SARVState N))
        (sarvTransitionKernel N lam alpha theta)
        (isMarkovKernel_sarvTransitionKernel hN hlam halpha htheta)
        {w | w (sInf {j : ℕ | (w j).1.1 = 0}) = ⟨(0, N - m), by omega⟩} := by
  rw [finalSizeProb_eq_markovChainLaw_absorption hN hlam halpha htheta hm has]
  refine measure_congr ?_
  filter_upwards [sarvTransitionKernel_ae_hittingTime hN hlam halpha htheta has] with w hw
  rw [hw.2.2.1]

/-- Maximum simultaneous infection probability `Q_m(a, s)` expressed directly as the supremum
over `[0, \tau]` at the hitting time `\tau = \inf \{j \ge 0 : A(j) = 0\}`. -/
theorem maxSizeProb_eq_markovChainLaw_hittingTime {N : ℕ} {lam alpha theta : ℝ}
    (hN : 0 < N) (hlam : 0 ≤ lam) (halpha : 0 < alpha) (htheta : theta ≤ 1)
    {m a s : ℕ} (has : a + s ≤ N) :
    ENNReal.ofReal (maxSizeProb N lam alpha theta m a s) =
      @TauCeti.Probability.markovChainLaw (SARVState N) _
        (Measure.dirac (⟨(a, s), has⟩ : SARVState N))
        (sarvTransitionKernel N lam alpha theta)
        (isMarkovKernel_sarvTransitionKernel hN hlam halpha htheta)
        {w | (Finset.Icc 0 (sInf {j : ℕ | (w j).1.1 = 0})).sup (fun j ↦ (w j).1.1) = m} := by
  rw [maxSizeProb_eq_markovChainLaw_sup hN hlam halpha htheta has]
  refine measure_congr ?_
  filter_upwards [sarvTransitionKernel_ae_hittingTime hN hlam halpha htheta has] with w hw
  rw [hw.2.2.2]

end Papers.arxiv_2209_02880
