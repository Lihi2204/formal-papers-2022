module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fu-Bo Li, Kun Xu, Ze-Chun Hu, "A study on
   the Poisson, geometric and Pascal distributions motivated by Chv\'{a}tal's conjecture",
   arXiv:2210.16515, https://arxiv.org/abs/2210.16515. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16515.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Section 2: Poisson Distribution Tail Probability `P(X_λ ≤ E[X_λ])`

Formalizes Section 2 of Li, Xu, and Hu, *A study on the Poisson, geometric and Pascal
distributions motivated by Chv\'{a}tal's conjecture* (`arXiv:2210.16515`), establishing the
expectation identity `E[X_λ] = λ`, the finite sum expansion of `P(X_λ ≤ λ)`, the left-hand limit
`lim_{λ ↑ 1} P(X_λ ≤ λ) = e⁻¹`, strict monotonicity along the integer upper endpoints
`P(X_{k + 1} ≤ k)`, the strict lower bound `e⁻¹ < P(X_λ ≤ λ)` for all `λ > 0`, and
Proposition 2.1 (`\label{pro-2.1}`, `\label{pro-2.1-a}`, `\label{pro-2.1-b}`).

## Main declarations

- `Papers.«arxiv-2210.16515».poissonTruncSum`: truncated Poisson cumulative sum
  `g_n(x) = e^{-x} ∑_{j = 0}^n x^j / j!`.
- `Papers.«arxiv-2210.16515».integral_id_map_cast_poissonMeasure_of_pos`: `E[X_λ] = λ` for
  `λ > 0` (`main.tex:86-87`).
- `Papers.«arxiv-2210.16515».poissonProbLeMean_eq_sum`: finite sum expansion of `P(X_λ ≤ λ)` for
  `λ > 0` (`main.tex:87-90`).
- `Papers.«arxiv-2210.16515».poissonProbLeMean_eq_exp_neg_of_lt_one`,
  `Papers.«arxiv-2210.16515».sInf_poissonProbLeMean_Ioo`, and
  `Papers.«arxiv-2210.16515».tendsto_poissonProbLeMean_nhdsWithin_one`: behavior on `(0, 1)` and
  left limit at `1` (`\label{pro-2.1-b}`, `main.tex:106-113`).
- `Papers.«arxiv-2210.16515».poissonTruncSum_strictMono_diag` and
  `Papers.«arxiv-2210.16515».exp_neg_one_lt_poissonProbLeMean`: strict monotonicity of
  `g_k(k + 1)` and strict lower bound `e⁻¹ < P(X_λ ≤ λ)` (`main.tex:115-143`).
- `Papers.«arxiv-2210.16515».not_exists_isMinOn_poissonProbLeMean`,
  `Papers.«arxiv-2210.16515».sInf_poissonProbLeMean`, and
  `Papers.«arxiv-2210.16515».proposition_2_1`: Proposition 2.1 (`\label{pro-2.1}`,
  `\label{pro-2.1-a}`, `main.tex:100-104`).

## Source correspondence

- `main.tex:83-144` (`Section 2`, `\label{pro-2.1}`, `\label{pro-2.1-a}`, `\label{pro-2.1-b}`)
-/

public section

namespace Papers.arxiv_2210_16515

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Nat

/-- Truncated Poisson cumulative probability `g_n(x) := e^{-x} ∑_{j = 0}^n x^j / j!`. -/
noncomputable def poissonTruncSum (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) * ∑ j ∈ Finset.range (n + 1), x ^ j / (j.factorial : ℝ)

lemma poissonTruncSum_def (n : ℕ) (x : ℝ) :
    poissonTruncSum n x =
      Real.exp (-x) * ∑ j ∈ Finset.range (n + 1), x ^ j / (j.factorial : ℝ) := by
  rfl

@[simp]
lemma poissonTruncSum_apply (n : ℕ) (x : ℝ) :
    poissonTruncSum n x =
      Real.exp (-x) * ∑ j ∈ Finset.range (n + 1), x ^ j / (j.factorial : ℝ) := by
  rfl

/-- For `λ > 0`, the expectation of a `Poisson(λ)` random variable is `λ` (`main.tex:86-87`). -/
theorem integral_id_map_cast_poissonMeasure_of_pos {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, x ∂((poissonMeasure lam.toNNReal).map (Nat.cast : ℕ → ℝ)) = lam := by
  rw [TauCeti.Probability.integral_id_map_cast_poissonMeasure, Real.coe_toNNReal lam hlam.le]

/-- Finite sum representation `P(X_λ ≤ λ) = ∑_{k = 0}^{⌊λ⌋₊} e^{-λ} λ^k / k!` for `λ > 0`
(`main.tex:87-90`). -/
theorem poissonProbLeMean_eq_sum {lam : ℝ} (hlam : 0 < lam) :
    poissonProbLeMean lam =
      ∑ k ∈ Finset.range (⌊lam⌋₊ + 1), Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) := by
  rw [poissonProbLeMean_apply]
  have hset : {k : ℕ | (k : ℝ) ≤ lam} =
      ⋃ k ∈ Finset.range (⌊lam⌋₊ + 1), ({k} : Set ℕ) := by
    ext k
    simp [Nat.le_floor_iff hlam.le]
  rw [hset, measureReal_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
    (fun _ _ ↦ measurableSet_singleton _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [poissonMeasure_real_singleton, Real.coe_toNNReal lam hlam.le]

/-- Expresses `P(X_λ ≤ λ)` in terms of `poissonTruncSum ⌊lam⌋₊ lam` for `λ > 0`. -/
theorem poissonProbLeMean_eq_truncSum {lam : ℝ} (hlam : 0 < lam) :
    poissonProbLeMean lam = poissonTruncSum ⌊lam⌋₊ lam := by
  rw [poissonProbLeMean_eq_sum hlam, poissonTruncSum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- On `(0, 1)`, `P(X_λ ≤ λ) = e^{-λ}` (`main.tex:106-109`). -/
theorem poissonProbLeMean_eq_exp_neg_of_lt_one {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    poissonProbLeMean lam = Real.exp (-lam) := by
  rw [poissonProbLeMean_eq_sum hlam0, Nat.floor_eq_zero.mpr hlam1]
  simp

/-- Left-hand limit `lim_{λ ↑ 1} P(X_λ ≤ λ) = e⁻¹` (`\label{pro-2.1-b}`, `main.tex:111-113`). -/
theorem tendsto_poissonProbLeMean_nhdsWithin_one :
    Tendsto poissonProbLeMean (nhdsWithin 1 (Iio 1)) (nhds (Real.exp (-1))) := by
  have hcont : Tendsto (fun lam : ℝ ↦ Real.exp (-lam)) (nhdsWithin 1 (Iio 1))
      (nhds (Real.exp (-1))) :=
    ((Real.continuous_exp.comp continuous_neg).tendsto 1).mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  have hIoo : Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Iio 1) := by
    rw [← Ioi_inter_Iio]
    exact Filter.inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds zero_lt_one))
      self_mem_nhdsWithin
  filter_upwards [hIoo] with lam hlam
  exact (poissonProbLeMean_eq_exp_neg_of_lt_one hlam.1 hlam.2).symm

/-- Infimum on `(0, 1)`: `inf_{λ ∈ (0, 1)} P(X_λ ≤ λ) = e⁻¹` (`\label{pro-2.1-b}`,
`main.tex:111-113`). -/
theorem sInf_poissonProbLeMean_Ioo :
    sInf (poissonProbLeMean '' Ioo (0 : ℝ) 1) = Real.exp (-1) := by
  have hne : (poissonProbLeMean '' Ioo (0 : ℝ) 1).Nonempty :=
    ⟨poissonProbLeMean (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hlb : Real.exp (-1) ∈ lowerBounds (poissonProbLeMean '' Ioo (0 : ℝ) 1) := by
    rintro _ ⟨lam, ⟨hlam0, hlam1⟩, rfl⟩
    rw [poissonProbLeMean_eq_exp_neg_of_lt_one hlam0 hlam1]
    exact Real.exp_le_exp.mpr (neg_le_neg hlam1.le)
  refine le_antisymm ?_ (le_csInf hne hlb)
  let u : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hu_mem : ∀ n : ℕ, u n ∈ Ioo (0 : ℝ) 1 := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine ⟨?_, ?_⟩
    · dsimp [u]
      rw [sub_pos, div_lt_one hn]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · dsimp [u]
      linarith [div_pos one_pos hn]
  have hu_tendsto : Tendsto u atTop (nhds 1) := by
    have htwo : (1 : ℝ) + 1 = 2 := by norm_num
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
      have hbase : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      simpa [Nat.cast_add, add_assoc, htwo] using hbase
    simpa [u] using tendsto_const_nhds.sub h1
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-u n)) atTop (nhds (Real.exp (-1))) :=
    ((Real.continuous_exp.comp continuous_neg).tendsto 1).comp hu_tendsto
  refine ge_of_tendsto' hlim fun n ↦ ?_
  have hmem : poissonProbLeMean (u n) ∈ poissonProbLeMean '' Ioo (0 : ℝ) 1 :=
    ⟨u n, hu_mem n, rfl⟩
  rw [← poissonProbLeMean_eq_exp_neg_of_lt_one (hu_mem n).1 (hu_mem n).2]
  exact csInf_le ⟨Real.exp (-1), hlb⟩ hmem

private lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
  have h : HasDerivAt (Real.exp ∘ Neg.neg) (Real.exp (-x) * (-1)) x :=
    HasDerivAt.comp x (Real.hasDerivAt_exp (-x)) (hasDerivAt_neg x)
  have hfn : (Real.exp ∘ Neg.neg : ℝ → ℝ) = fun t ↦ Real.exp (-t) := rfl
  rw [hfn] at h
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_polyTruncSum (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 1), t ^ j / (j.factorial : ℝ))
      (∑ j ∈ Finset.range n, x ^ j / (j.factorial : ℝ)) x := by
  induction n with
  | zero =>
    simp [hasDerivAt_const]
  | succ n ih =>
    have hsplit : (fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 1 + 1), t ^ j / (j.factorial : ℝ)) =
        (fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 1), t ^ j / (j.factorial : ℝ)) +
          (fun t : ℝ ↦ t ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
      ext t
      simp [Finset.sum_range_succ]
    have hterm : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) / ((n + 1).factorial : ℝ))
        (x ^ n / (n.factorial : ℝ)) x := by
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
        simpa using hasDerivAt_pow (n + 1) x
      convert hpow.div_const ((n + 1).factorial : ℝ) using 1
      have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hfac]
      field_simp [hn1]
    rw [hsplit]
    simpa [Finset.sum_range_succ] using ih.add hterm

private lemma hasDerivAt_poissonTruncSum (n : ℕ) (x : ℝ) :
    HasDerivAt (poissonTruncSum n) (-Real.exp (-x) * x ^ n / (n.factorial : ℝ)) x := by
  have hmul := (hasDerivAt_exp_neg x).mul (hasDerivAt_polyTruncSum n x)
  have hfn : ((fun t : ℝ ↦ Real.exp (-t)) *
      fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 1), t ^ j / (j.factorial : ℝ)) =
      poissonTruncSum n := rfl
  rw [hfn] at hmul
  refine hmul.congr_deriv ?_
  rw [Finset.sum_range_succ]
  ring

private lemma strictAntiOn_poissonTruncSum (n : ℕ) :
    StrictAntiOn (poissonTruncSum n) (Ioi (0 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x _ ↦ (hasDerivAt_poissonTruncSum n x).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_poissonTruncSum n x).deriv]
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hpow : 0 < x ^ n := pow_pos hx n
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpos : 0 < Real.exp (-x) * x ^ n / (n.factorial : ℝ) := by positivity
  have hneg : -Real.exp (-x) * x ^ n / (n.factorial : ℝ) =
      -(Real.exp (-x) * x ^ n / (n.factorial : ℝ)) := by ring
  rw [hneg]
  exact neg_lt_zero.mpr hpos

private lemma strictAntiOn_poissonTerm {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (fun x : ℝ ↦ x ^ n * Real.exp (-x)) (Ici (n : ℝ)) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ n * Real.exp (-t))
      (x ^ (n - 1) * Real.exp (-x) * ((n : ℝ) - x)) x := by
    intro x
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ n) ((n : ℝ) * x ^ (n - 1)) x := by
      simpa using hasDerivAt_pow n x
    have hxpow : x * x ^ (n - 1) = x ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    refine (hpow.mul (hasDerivAt_exp_neg x)).congr_deriv ?_
    calc
      (n : ℝ) * x ^ (n - 1) * Real.exp (-x) + x ^ n * -Real.exp (-x)
          = x ^ (n - 1) * Real.exp (-x) * (n : ℝ) - (x * x ^ (n - 1)) * Real.exp (-x) := by
          rw [hxpow]
          ring
      _ = x ^ (n - 1) * Real.exp (-x) * ((n : ℝ) - x) := by
          ring
  refine strictAntiOn_of_deriv_neg (convex_Ici (n : ℝ))
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(hderiv x).deriv]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hx_pos : 0 < x := lt_trans hn_pos hx
  have h1 : 0 < x ^ (n - 1) := pow_pos hx_pos (n - 1)
  have h2 : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have h3 : (n : ℝ) - x < 0 := sub_neg.mpr hx
  exact mul_neg_of_pos_of_neg (mul_pos h1 h2) h3

private lemma poissonTruncSum_diag_step {n : ℕ} (hn : 1 ≤ n) :
    poissonTruncSum (n - 1) (n : ℝ) < poissonTruncSum n ((n : ℝ) + 1) := by
  have hftc : ∫ x in (n : ℝ)..((n : ℝ) + 1), (-Real.exp (-x) * x ^ n / (n.factorial : ℝ)) =
      poissonTruncSum n ((n : ℝ) + 1) - poissonTruncSum n (n : ℝ) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_poissonTruncSum n x) ?_
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop
  have hdiff_n : poissonTruncSum n (n : ℝ) - poissonTruncSum (n - 1) (n : ℝ) =
      Real.exp (-(n : ℝ)) * (n : ℝ) ^ n / (n.factorial : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [Nat.succ_sub_one, poissonTruncSum_apply, Finset.sum_range_succ, pow_succ']
    ring
  have hneg : ∫ x in (n : ℝ)..((n : ℝ) + 1), (-Real.exp (-x) * x ^ n / (n.factorial : ℝ)) =
      -(1 / (n.factorial : ℝ)) * ∫ x in (n : ℝ)..((n : ℝ) + 1), x ^ n * Real.exp (-x) := by
    have hcongr : (fun x : ℝ ↦ -Real.exp (-x) * x ^ n / (n.factorial : ℝ)) =
        fun x : ℝ ↦ -(1 / (n.factorial : ℝ)) * (x ^ n * Real.exp (-x)) := by
      ext x
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  have hcomb : poissonTruncSum n ((n : ℝ) + 1) - poissonTruncSum (n - 1) (n : ℝ) =
      (1 / (n.factorial : ℝ)) *
        ((n : ℝ) ^ n * Real.exp (-(n : ℝ)) -
          ∫ x in (n : ℝ)..((n : ℝ) + 1), x ^ n * Real.exp (-x)) := by
    calc
      poissonTruncSum n ((n : ℝ) + 1) - poissonTruncSum (n - 1) (n : ℝ)
          = (poissonTruncSum n (n : ℝ) - poissonTruncSum (n - 1) (n : ℝ)) +
              (poissonTruncSum n ((n : ℝ) + 1) - poissonTruncSum n (n : ℝ)) := by ring
      _ = Real.exp (-(n : ℝ)) * (n : ℝ) ^ n / (n.factorial : ℝ) -
            (1 / (n.factorial : ℝ)) *
              ∫ x in (n : ℝ)..((n : ℝ) + 1), x ^ n * Real.exp (-x) := by
          rw [hdiff_n, ← hftc, hneg]
          ring
      _ = (1 / (n.factorial : ℝ)) *
            ((n : ℝ) ^ n * Real.exp (-(n : ℝ)) -
              ∫ x in (n : ℝ)..((n : ℝ) + 1), x ^ n * Real.exp (-x)) := by ring
  have hab : (n : ℝ) < (n : ℝ) + 1 := lt_add_one (n : ℝ)
  have hint_lt : ∫ x in (n : ℝ)..((n : ℝ) + 1), x ^ n * Real.exp (-x) <
      ∫ _ in (n : ℝ)..((n : ℝ) + 1), (n : ℝ) ^ n * Real.exp (-(n : ℝ)) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (by fun_prop) continuousOn_const ?_ ?_
    · intro x hx
      exact (strictAntiOn_poissonTerm hn).antitoneOn (mem_Ici.mpr le_rfl)
        (mem_Ici.mpr hx.1.le) hx.1.le
    · refine ⟨(n : ℝ) + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
      exact strictAntiOn_poissonTerm hn (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith))
        (by linarith)
  have hconst : ∫ _ in (n : ℝ)..((n : ℝ) + 1), (n : ℝ) ^ n * Real.exp (-(n : ℝ)) =
      (n : ℝ) ^ n * Real.exp (-(n : ℝ)) := by
    simp
  rw [hconst] at hint_lt
  have hfac : (0 : ℝ) < 1 / (n.factorial : ℝ) := by positivity
  have hpos : 0 < poissonTruncSum n ((n : ℝ) + 1) - poissonTruncSum (n - 1) (n : ℝ) := by
    rw [hcomb]
    exact mul_pos hfac (sub_pos.mpr hint_lt)
  linarith

/-- Strict monotonicity of the diagonal truncated Poisson sums `g_k(k + 1) = P(X_{k + 1} ≤ k)`
for `k : ℕ` (`main.tex:138-140`). -/
theorem poissonTruncSum_strictMono_diag {k m : ℕ} (hkm : k < m) :
    poissonTruncSum k ((k : ℝ) + 1) < poissonTruncSum m ((m : ℝ) + 1) := by
  have hmono : StrictMono (fun n : ℕ ↦ poissonTruncSum n ((n : ℝ) + 1)) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    simpa [Nat.cast_add] using poissonTruncSum_diag_step (Nat.succ_le_succ (Nat.zero_le n))
  exact hmono hkm

/-- For every `λ > 0`, `e⁻¹ < P(X_λ ≤ λ)` (`main.tex:116-142`). -/
theorem exp_neg_one_lt_poissonProbLeMean {lam : ℝ} (hlam : 0 < lam) :
    Real.exp (-1) < poissonProbLeMean lam := by
  by_cases hlt1 : lam < 1
  · rw [poissonProbLeMean_eq_exp_neg_of_lt_one hlam hlt1]
    exact Real.exp_lt_exp.mpr (neg_lt_neg hlt1)
  · push Not at hlt1
    set n := ⌊lam⌋₊
    have hn1 : 1 ≤ n := (Nat.le_floor_iff hlam.le).mpr (by exact_mod_cast hlt1)
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
    have hlam_lt : lam < (n : ℝ) + 1 := Nat.lt_floor_add_one lam
    have hstep1 : poissonTruncSum n ((n : ℝ) + 1) < poissonTruncSum n lam :=
      strictAntiOn_poissonTruncSum n (mem_Ioi.mpr hlam) (mem_Ioi.mpr (by positivity)) hlam_lt
    have hstep2 : Real.exp (-1) < poissonTruncSum n ((n : ℝ) + 1) := by
      have h0 : poissonTruncSum 0 ((0 : ℕ) + 1) = Real.exp (-1) := by simp
      rw [← h0]
      exact poissonTruncSum_strictMono_diag hn_pos
    rw [poissonProbLeMean_eq_truncSum hlam]
    exact lt_trans hstep2 hstep1

/-- Global infimum on `(0, ∞)`: `inf_{λ ∈ (0, ∞)} P(X_λ ≤ λ) = e⁻¹` (`\label{pro-2.1-a}`,
`main.tex:102-103`). -/
theorem sInf_poissonProbLeMean :
    sInf (poissonProbLeMean '' Ioi (0 : ℝ)) = Real.exp (-1) := by
  have hne : (poissonProbLeMean '' Ioi (0 : ℝ)).Nonempty :=
    ⟨poissonProbLeMean 1, 1, zero_lt_one, rfl⟩
  have hlb : Real.exp (-1) ∈ lowerBounds (poissonProbLeMean '' Ioi (0 : ℝ)) := by
    rintro _ ⟨lam, hlam, rfl⟩
    exact (exp_neg_one_lt_poissonProbLeMean hlam).le
  refine le_antisymm ?_ (le_csInf hne hlb)
  rw [← sInf_poissonProbLeMean_Ioo]
  have hne_Ioo : (poissonProbLeMean '' Ioo (0 : ℝ) 1).Nonempty :=
    ⟨poissonProbLeMean (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  exact csInf_le_csInf ⟨Real.exp (-1), hlb⟩ hne_Ioo (image_mono Ioo_subset_Ioi_self)

/-- `P(X_λ ≤ λ)` attains no minimum on `(0, ∞)` (`\label{pro-2.1}`, `main.tex:101`). -/
theorem not_exists_isMinOn_poissonProbLeMean :
    ¬ ∃ lam₀ ∈ Ioi (0 : ℝ), IsMinOn poissonProbLeMean (Ioi 0) lam₀ := by
  rintro ⟨lam₀, hlam₀, hmin⟩
  have hlb : poissonProbLeMean lam₀ ∈ lowerBounds (poissonProbLeMean '' Ioi (0 : ℝ)) := by
    rintro _ ⟨lam, hlam, rfl⟩
    exact hmin hlam
  have hne : (poissonProbLeMean '' Ioi (0 : ℝ)).Nonempty :=
    ⟨poissonProbLeMean 1, 1, zero_lt_one, rfl⟩
  have hle : poissonProbLeMean lam₀ ≤ Real.exp (-1) := by
    rw [← sInf_poissonProbLeMean]
    exact le_csInf hne hlb
  exact not_lt_of_ge hle (exp_neg_one_lt_poissonProbLeMean hlam₀)

/-- Proposition 2.1 (`\label{pro-2.1}`, `\label{pro-2.1-a}`, `main.tex:100-104`): the function
`λ ↦ P(X_λ ≤ λ)` has no minimum on `(0, ∞)`, its infimum on `(0, ∞)` is `e⁻¹`, and its left-hand
limit as `λ ↑ 1` is `e⁻¹`. -/
theorem proposition_2_1 :
    (¬ ∃ lam₀ ∈ Ioi (0 : ℝ), IsMinOn poissonProbLeMean (Ioi 0) lam₀) ∧
      sInf (poissonProbLeMean '' Ioi (0 : ℝ)) = Real.exp (-1) ∧
      Tendsto poissonProbLeMean (nhdsWithin 1 (Iio 1)) (nhds (Real.exp (-1))) :=
  ⟨not_exists_isMinOn_poissonProbLeMean, sInf_poissonProbLeMean,
    tendsto_poissonProbLeMean_nhdsWithin_one⟩

end Papers.arxiv_2210_16515
