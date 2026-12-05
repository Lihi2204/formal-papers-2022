module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Callison, Dan E. Browne, "Improved
   maximum-likelihood quantum amplitude estimation", arXiv:2209.03321,
   https://arxiv.org/abs/2209.03321. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2209_03321.FisherInformation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exceptional Amplitude Values and Bernstein–von Mises Regularity Breakdown

Formalizes Section 3.2 (`main.tex:536-541`, `eq:exceptional_values`) and Section 4
(`main.tex:571-634`, `sec:exceptionalvalues`) of Callison and Browne, *Improved maximum-likelihood
quantum amplitude estimation* (`arXiv:2209.03321`).

## Main definitions

* `Papers.arxiv_2209_03321.exceptionalAngle`: the exceptional angle
  `θ_k^{(d)} = k π / (2 (2d + 1))`.
* `Papers.arxiv_2209_03321.exceptionalAmplitude`: the exceptional amplitude
  `a_k^{(d)} = sin²(k π / (2 (2d + 1)))` (`main.tex:539`, `eq:exceptional_values`).

## Main results

* `Papers.arxiv_2209_03321.goodProbAmp_eq_zero_or_one_iff`: exact classification of `a ∈ [0, 1]`
  with `p_d(a) ∈ {0, 1}` as `a = a_k^{(d)}` for `k ∈ {0, ..., 2d + 1}` (`main.tex:536-540`).
* `Papers.arxiv_2209_03321.goodProb_exceptionalAngle_symm` and
  `singleDepthLikelihood_exceptionalAngle_symm`: reflection symmetry of `p_d` and `L_d` around
  every exceptional angle, explaining paired likelihood peaks near `a_k^{(d)}` (`main.tex:580-588`).
* `Papers.arxiv_2209_03321.recordLikelihood_exceptionalAngle_eq_zero`,
  `tendsto_log_singleDepthLikelihood_atBot`, and `not_differentiableAt_log_singleDepthLikelihood`:
  when both good and bad outcomes occur (`0 < h < N`), the likelihood vanishes at `θ_k^{(d)}` and
  the log-likelihood diverges to `-∞`, violating Bernstein–von Mises regularity conditions 1 and 2
  (`main.tex:625-631`).
* `Papers.arxiv_2209_03321.contDiffOn_log_recordLikelihood`: on any domain avoiding exceptional
  angles of all depths in the schedule, `log L(θ; h)` is `C^∞` smooth (`main.tex:632`).
-/

public section

namespace Papers.arxiv_2209_03321

open Filter Topology Real Finset

/-! ### Exceptional angles and amplitudes (`eq:exceptional_values`) -/

/-- The `k`-th exceptional angle `θ_k^{(d)} = k π / (2 (2d + 1))` at Grover depth `d`. -/
noncomputable def exceptionalAngle (d k : ℕ) : ℝ :=
  (k : ℝ) * π / (2 * (2 * (d : ℝ) + 1))

/-- The `k`-th exceptional amplitude `a_k^{(d)} = sin²(k π / (2 (2d + 1)))`
(`main.tex:539`, `eq:exceptional_values`). -/
noncomputable def exceptionalAmplitude (d k : ℕ) : ℝ :=
  Real.sin (exceptionalAngle d k) ^ 2

/-- Nonnegativity of `exceptionalAngle`. -/
theorem exceptionalAngle_nonneg (d k : ℕ) : 0 ≤ exceptionalAngle d k := by
  unfold exceptionalAngle
  positivity

/-- Upper bound `θ_k^{(d)} ≤ π / 2` for `k ≤ 2d + 1`. -/
theorem exceptionalAngle_le_pi_div_two {d k : ℕ} (hk : k ≤ 2 * d + 1) :
    exceptionalAngle d k ≤ π / 2 := by
  unfold exceptionalAngle
  have hden : 0 < 2 * (2 * (d : ℝ) + 1) := by positivity
  rw [div_le_div_iff₀ hden two_pos]
  have hkR : (k : ℝ) ≤ 2 * (d : ℝ) + 1 := by exact_mod_cast hk
  nlinarith [Real.pi_pos]

/-- Strict monotonicity of `k ↦ θ_k^{(d)}`. -/
theorem exceptionalAngle_strictMono (d : ℕ) : StrictMono (exceptionalAngle d) := by
  intro k₁ k₂ hk
  unfold exceptionalAngle
  have hden : 0 < 2 * (2 * (d : ℝ) + 1) := by positivity
  have hkR : (k₁ : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hkR Real.pi_pos) hden

/-- Boundary values `θ_0^{(d)} = 0` and `a_0^{(d)} = 0`. -/
@[simp]
theorem exceptionalAngle_zero (d : ℕ) : exceptionalAngle d 0 = 0 := by
  simp [exceptionalAngle]

/-- Boundary amplitude `a_0^{(d)} = 0`. -/
@[simp]
theorem exceptionalAmplitude_zero (d : ℕ) : exceptionalAmplitude d 0 = 0 := by
  simp [exceptionalAmplitude]

/-- Top boundary angle `θ_{2d + 1}^{(d)} = π / 2`. -/
@[simp]
theorem exceptionalAngle_top (d : ℕ) : exceptionalAngle d (2 * d + 1) = π / 2 := by
  unfold exceptionalAngle
  have hne : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hne]

/-- Top boundary amplitude `a_{2d + 1}^{(d)} = 1`. -/
@[simp]
theorem exceptionalAmplitude_top (d : ℕ) : exceptionalAmplitude d (2 * d + 1) = 1 := by
  rw [exceptionalAmplitude, exceptionalAngle_top, Real.sin_pi_div_two, one_pow]

/-- Exceptional amplitudes lie in `[0, 1]`. -/
theorem exceptionalAmplitude_mem_Icc (d k : ℕ) :
    0 ≤ exceptionalAmplitude d k ∧ exceptionalAmplitude d k ≤ 1 :=
  ⟨sq_nonneg _, Real.sin_sq_le_one _⟩

/-- Recovering `θ_k^{(d)}` from `a_k^{(d)}` via `amplitudeAngle` for `k ≤ 2d + 1`. -/
theorem amplitudeAngle_exceptionalAmplitude {d k : ℕ} (hk : k ≤ 2 * d + 1) :
    amplitudeAngle (exceptionalAmplitude d k) = exceptionalAngle d k :=
  amplitudeAngle_sin_sq (exceptionalAngle_nonneg d k) (exceptionalAngle_le_pi_div_two hk)

/-- Strict monotonicity of `k ↦ a_k^{(d)}` for `0 ≤ k₁ < k₂ ≤ 2d + 1`. -/
theorem exceptionalAmplitude_strictMono {d k₁ k₂ : ℕ} (h12 : k₁ < k₂) (hk₂ : k₂ ≤ 2 * d + 1) :
    exceptionalAmplitude d k₁ < exceptionalAmplitude d k₂ := by
  unfold exceptionalAmplitude
  have hlt : exceptionalAngle d k₁ < exceptionalAngle d k₂ := exceptionalAngle_strictMono d h12
  have h0 : 0 ≤ exceptionalAngle d k₁ := exceptionalAngle_nonneg d k₁
  have hpi : exceptionalAngle d k₂ ≤ π / 2 := exceptionalAngle_le_pi_div_two hk₂
  have hsin_lt : Real.sin (exceptionalAngle d k₁) < Real.sin (exceptionalAngle d k₂) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hpi hlt
  have hsin_nonneg : 0 ≤ Real.sin (exceptionalAngle d k₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  nlinarith

/-- At even `k`, the depth-`d` good-state probability vanishes: `p_d(θ_k^{(d)}) = 0`
(`main.tex:528, 536-540`). -/
theorem goodProb_exceptionalAngle_even (d : ℕ) {k : ℕ} (hk : Even k) :
    goodProb d (exceptionalAngle d k) = 0 := by
  rcases hk with ⟨m, rfl⟩
  rw [goodProb_eq, exceptionalAngle]
  have hne : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  have harg : (2 * (d : ℝ) + 1) * (((m + m : ℕ) : ℝ) * π / (2 * (2 * (d : ℝ) + 1))) =
      (m : ℝ) * π := by
    push_cast
    field_simp [hne]
    ring
  rw [harg, Real.sin_nat_mul_pi, zero_pow two_ne_zero]

/-- At odd `k`, the depth-`d` good-state probability equals `1`: `p_d(θ_k^{(d)}) = 1`
(`main.tex:528, 536-540`). -/
theorem goodProb_exceptionalAngle_odd (d : ℕ) {k : ℕ} (hk : Odd k) :
    goodProb d (exceptionalAngle d k) = 1 := by
  rcases hk with ⟨m, rfl⟩
  rw [goodProb_eq, exceptionalAngle]
  have hne : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  have harg : (2 * (d : ℝ) + 1) * (((2 * m + 1 : ℕ) : ℝ) * π / (2 * (2 * (d : ℝ) + 1))) =
      (m : ℝ) * π + π / 2 := by
    push_cast
    field_simp [hne]
  rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, ← pow_mul, mul_comm, pow_mul,
    neg_one_sq, one_pow]

/-- Exact characterization of exceptional angles in `[0, π / 2]`:
`p_d(θ) ∈ {0, 1}` iff `θ = θ_k^{(d)}` for some `k ≤ 2d + 1`. -/
theorem goodProb_eq_zero_or_one_iff {d : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ π / 2) :
    (goodProb d θ = 0 ∨ goodProb d θ = 1) ↔ ∃ k ≤ 2 * d + 1, θ = exceptionalAngle d k := by
  constructor
  · intro h
    have hsin2 : Real.sin (2 * ((2 * (d : ℝ) + 1) * θ)) = 0 := by
      rw [Real.sin_two_mul]
      rcases h with h0' | h1'
      · have hs : Real.sin ((2 * (d : ℝ) + 1) * θ) = 0 := by
          rw [goodProb_eq] at h0'
          exact sq_eq_zero_iff.mp h0'
        simp [hs]
      · have hc : Real.cos ((2 * (d : ℝ) + 1) * θ) = 0 := by
          have hcos := one_sub_goodProb d θ
          rw [h1', sub_self] at hcos
          exact sq_eq_zero_iff.mp hcos.symm
        simp [hc]
    rcases Real.sin_eq_zero_iff.mp hsin2 with ⟨n, hn⟩
    have hn0 : 0 ≤ n := by
      have hnonneg : (0 : ℝ) ≤ (n : ℝ) * π := by
        rw [hn]
        positivity
      have : (0 : ℝ) ≤ (n : ℝ) := nonneg_of_mul_nonneg_left hnonneg Real.pi_pos
      exact_mod_cast this
    lift n to ℕ using hn0
    rw [Int.cast_natCast] at hn
    have hn_le : n ≤ 2 * d + 1 := by
      have hle : (n : ℝ) * π ≤ (2 * (d : ℝ) + 1) * π := by
        rw [hn]
        have hpos : (0 : ℝ) ≤ 2 * (d : ℝ) + 1 := by positivity
        nlinarith
      have : (n : ℝ) ≤ 2 * (d : ℝ) + 1 := le_of_mul_le_mul_right hle Real.pi_pos
      exact_mod_cast this
    refine ⟨n, hn_le, ?_⟩
    unfold exceptionalAngle
    have hden : (2 * (2 * (d : ℝ) + 1)) ≠ 0 := by positivity
    rw [eq_div_iff hden]
    linarith
  · rintro ⟨k, _, rfl⟩
    rcases Nat.even_or_odd k with hev | hodd
    · exact Or.inl (goodProb_exceptionalAngle_even d hev)
    · exact Or.inr (goodProb_exceptionalAngle_odd d hodd)

/-- **Exact characterization of exceptional amplitudes** (`main.tex:536-541`,
`eq:exceptional_values`): for `a ∈ [0, 1]`, `p_d(a) ∈ {0, 1}` iff `a = a_k^{(d)}` for some
`k ∈ {0, 1, ..., 2d + 1}`. -/
theorem goodProbAmp_eq_zero_or_one_iff {d : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (goodProbAmp d a = 0 ∨ goodProbAmp d a = 1) ↔
      ∃ k ≤ 2 * d + 1, a = exceptionalAmplitude d k := by
  rw [goodProbAmp_eq, goodProb_eq_zero_or_one_iff (amplitudeAngle_nonneg a)
    (amplitudeAngle_le_pi_div_two a)]
  constructor
  · rintro ⟨k, hk, hθ⟩
    refine ⟨k, hk, ?_⟩
    rw [← sin_sq_amplitudeAngle ha0 ha1, hθ, exceptionalAmplitude]
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, amplitudeAngle_exceptionalAmplitude hk⟩

/-- At Grover depth `d = 0`, there are no interior exceptional amplitudes in `(0, 1)`
(`main.tex:680`). -/
theorem goodProbAmp_zero_depth_strict {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < goodProbAmp 0 a ∧ goodProbAmp 0 a < 1 := by
  rw [goodProbAmp_zero_depth ha0.le ha1.le]
  exact ⟨ha0, ha1⟩

/-! ### Reflection symmetry and paired likelihood peaks (`main.tex:580-588`) -/

/-- Reflection symmetry of `p_d(θ)` about every exceptional angle `θ_k^{(d)}`:
`p_d(θ_k^{(d)} + δ) = p_d(θ_k^{(d)} - δ)` (`main.tex:580-586`). -/
theorem goodProb_exceptionalAngle_symm (d k : ℕ) (δ : ℝ) :
    goodProb d (exceptionalAngle d k + δ) = goodProb d (exceptionalAngle d k - δ) := by
  rw [goodProb_eq, goodProb_eq, exceptionalAngle]
  have hne : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  set c : ℝ := (2 * (d : ℝ) + 1) * δ
  have hplus : (2 * (d : ℝ) + 1) * ((k : ℝ) * π / (2 * (2 * (d : ℝ) + 1)) + δ) =
      (k : ℝ) * (π / 2) + c := by
    dsimp only [c]; field_simp [hne]
  have hminus : (2 * (d : ℝ) + 1) * ((k : ℝ) * π / (2 * (2 * (d : ℝ) + 1)) - δ) =
      (k : ℝ) * (π / 2) - c := by
    dsimp only [c]; field_simp [hne]
  rw [hplus, hminus]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (((m + m : ℕ) : ℝ) * (π / 2) + c) = (m : ℝ) * π + c := by push_cast; ring
    have h2 : (((m + m : ℕ) : ℝ) * (π / 2) - c) = (m : ℝ) * π + (-c) := by push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_add, Real.sin_nat_mul_pi]
    simp [Real.sin_neg]
  · have h1 : (((2 * m + 1 : ℕ) : ℝ) * (π / 2) + c) = (m : ℝ) * π + (c + π / 2) := by
      push_cast; ring
    have h2 : (((2 * m + 1 : ℕ) : ℝ) * (π / 2) - c) = (m : ℝ) * π + ((-c) + π / 2) := by
      push_cast; ring
    rw [h1, h2, Real.sin_add ((m : ℝ) * π), Real.sin_add ((m : ℝ) * π), Real.sin_nat_mul_pi,
      Real.sin_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_neg]
    ring

/-- Reflection symmetry of the depth-`d` likelihood about every exceptional angle `θ_k^{(d)}`:
`L_d(θ_k^{(d)} + δ; h) = L_d(θ_k^{(d)} - δ; h)` (`main.tex:584-588`). -/
theorem singleDepthLikelihood_exceptionalAngle_symm (d N h k : ℕ) (δ : ℝ) :
    singleDepthLikelihood d N h (exceptionalAngle d k + δ) =
      singleDepthLikelihood d N h (exceptionalAngle d k - δ) := by
  rw [singleDepthLikelihood_eq, singleDepthLikelihood_eq, goodProb_exceptionalAngle_symm]

/-- Near any interior exceptional angle `θ_k^{(d)}` (`1 ≤ k ≤ 2d`), every angle `θ_k^{(d)} + δ`
with `0 < |δ| < π / (2 (2d + 1))` has a distinct mirror angle `θ_false = θ_k^{(d)} - δ ∈ (0, π/2)`
producing the exact same depth-`d` measurement probability and likelihood (`main.tex:584-588`). -/
theorem exists_mirror_angle_same_likelihood {d k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * d)
    {δ : ℝ} (hδ0 : δ ≠ 0) (hδ : |δ| < π / (2 * (2 * (d : ℝ) + 1))) (N h : ℕ) :
    let θ := exceptionalAngle d k + δ
    let θFalse := exceptionalAngle d k - δ
    0 < θFalse ∧ θFalse < π / 2 ∧ θFalse ≠ θ ∧
      goodProb d θFalse = goodProb d θ ∧
      singleDepthLikelihood d N h θFalse = singleDepthLikelihood d N h θ := by
  intro θ θFalse
  have hden : 0 < 2 * (2 * (d : ℝ) + 1) := by positivity
  have habs := abs_lt.mp hδ
  have hθ_ge : π / (2 * (2 * (d : ℝ) + 1)) ≤ exceptionalAngle d k := by
    unfold exceptionalAngle
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hden.le
  have hθ_le : exceptionalAngle d k ≤ (2 * (d : ℝ)) * π / (2 * (2 * (d : ℝ) + 1)) := by
    unfold exceptionalAngle
    have hk2R : (k : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hk2
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hden.le
  have hgap : (2 * (d : ℝ)) * π / (2 * (2 * (d : ℝ) + 1)) + π / (2 * (2 * (d : ℝ) + 1)) =
      π / 2 := by
    have hne : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  refine ⟨?_, ?_, ?_, (goodProb_exceptionalAngle_symm d k δ).symm,
    (singleDepthLikelihood_exceptionalAngle_symm d N h k δ).symm⟩
  · dsimp only [θFalse]; linarith
  · dsimp only [θFalse]; linarith
  · dsimp only [θ, θFalse]; intro heq; exact hδ0 (by linarith)

/-! ### Vanishing likelihood, log-likelihood divergence, and smoothness recovery
(`main.tex:621-633`) -/

/-- When both good and bad outcomes are observed (`0 < h < N`), the single-depth likelihood
vanishes at every exceptional angle `θ_k^{(d)}` (`main.tex:631`). -/
theorem singleDepthLikelihood_exceptionalAngle_eq_zero {d N h : ℕ}
    (hh0 : 0 < h) (hhN : h < N) (k : ℕ) :
    singleDepthLikelihood d N h (exceptionalAngle d k) = 0 := by
  rw [singleDepthLikelihood_eq]
  rcases Nat.even_or_odd k with hev | hodd
  · rw [goodProb_exceptionalAngle_even d hev, zero_pow hh0.ne', zero_mul]
  · rw [goodProb_exceptionalAngle_odd d hodd, sub_self, zero_pow (Nat.sub_ne_zero_of_lt hhN),
      mul_zero]

/-- When both good and bad outcomes are observed at depth `d_j` (`0 < h_j < N`), the combined
likelihood `L(θ; h)` vanishes at every exceptional angle of depth `d_j` (`main.tex:631`). -/
theorem recordLikelihood_exceptionalAngle_eq_zero {q : ℕ} (D : Fin q → ℕ) {N : ℕ}
    (h : Fin q → ℕ) (j : Fin q) (hh0 : 0 < h j) (hhN : h j < N) (k : ℕ) :
    recordLikelihood D N h (exceptionalAngle (D j) k) = 0 := by
  rw [recordLikelihood_eq]
  exact Finset.prod_eq_zero (Finset.mem_univ j)
    (singleDepthLikelihood_exceptionalAngle_eq_zero hh0 hhN k)

/-- In a punctured neighborhood of `θ_k^{(d)}`, the depth-`d` probability lies strictly in `(0, 1)`
so the likelihood is strictly positive. -/
theorem goodProb_strict_in_punctured_nbhd (d k : ℕ) {θ : ℝ}
    (hne : θ ≠ exceptionalAngle d k)
    (hclose : |θ - exceptionalAngle d k| < π / (2 * (2 * (d : ℝ) + 1))) :
    0 < goodProb d θ ∧ goodProb d θ < 1 := by
  have hsin2_ne : Real.sin (2 * ((2 * (d : ℝ) + 1) * θ)) ≠ 0 := by
    intro hzero
    rcases Real.sin_eq_zero_iff.mp hzero with ⟨n, hn⟩
    have hθ_eq : θ = (n : ℝ) * π / (2 * (2 * (d : ℝ) + 1)) := by
      have hden : (2 * (2 * (d : ℝ) + 1)) ≠ 0 := by positivity
      rw [eq_div_iff hden]
      linarith
    have hdiff : θ - exceptionalAngle d k = ((n : ℝ) - (k : ℝ)) * π / (2 * (2 * (d : ℝ) + 1)) := by
      rw [hθ_eq, exceptionalAngle]
      ring
    have hnk : (n : ℝ) ≠ (k : ℝ) := by
      intro heq
      apply hne
      rw [hθ_eq, exceptionalAngle, heq]
    have hnk_int : n ≠ (k : ℤ) := fun heq => hnk (by exact_mod_cast heq)
    have habs_int : (1 : ℝ) ≤ |(n : ℝ) - (k : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |n - (k : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hnk_int)
      exact_mod_cast h1
    have hden_pos : 0 < 2 * (2 * (d : ℝ) + 1) := by positivity
    rw [hdiff, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hden_pos] at hclose
    have hle : π / (2 * (2 * (d : ℝ) + 1)) ≤
        |(n : ℝ) - (k : ℝ)| * π / (2 * (2 * (d : ℝ) + 1)) := by
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hden_pos.le
    linarith
  have hsin_ne : Real.sin ((2 * (d : ℝ) + 1) * θ) ≠ 0 := by
    intro hs
    apply hsin2_ne
    rw [Real.sin_two_mul, hs, mul_zero, zero_mul]
  have hcos_ne : Real.cos ((2 * (d : ℝ) + 1) * θ) ≠ 0 := by
    intro hc
    apply hsin2_ne
    rw [Real.sin_two_mul, hc, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [goodProb_eq]
    exact sq_pos_of_ne_zero hsin_ne
  · have hcos_pos : 0 < 1 - goodProb d θ := by
      rw [one_sub_goodProb]
      exact sq_pos_of_ne_zero hcos_ne
    linarith

/-- **Log-likelihood divergence at exceptional angles** (`main.tex:631`): when both good and bad
outcomes occur (`0 < h < N`), `log L_d(θ; h)` diverges to `-∞` as `θ → θ_k^{(d)}` (`θ ≠ θ_k^{(d)}`),
violating Bernstein–von Mises regularity conditions 1 and 2 (`main.tex:625-627`). -/
theorem tendsto_log_singleDepthLikelihood_atBot {d N h : ℕ}
    (hh0 : 0 < h) (hhN : h < N) (k : ℕ) :
    Tendsto (fun θ => Real.log (singleDepthLikelihood d N h θ))
      (𝓝[≠] exceptionalAngle d k) atBot := by
  have hcont : Continuous (singleDepthLikelihood d N h) := by
    have hfun : singleDepthLikelihood d N h = fun θ =>
        (Real.sin ((2 * (d : ℝ) + 1) * θ) ^ 2) ^ h *
          (1 - Real.sin ((2 * (d : ℝ) + 1) * θ) ^ 2) ^ (N - h) := by
      funext θ; rw [singleDepthLikelihood_eq, goodProb_eq]
    rw [hfun]
    fun_prop
  have hzero : singleDepthLikelihood d N h (exceptionalAngle d k) = 0 :=
    singleDepthLikelihood_exceptionalAngle_eq_zero hh0 hhN k
  have hpos_ev : ∀ᶠ θ in 𝓝[≠] exceptionalAngle d k, 0 < singleDepthLikelihood d N h θ := by
    have hrad : 0 < π / (2 * (2 * (d : ℝ) + 1)) := by positivity
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (exceptionalAngle d k) hrad),
      self_mem_nhdsWithin] with θ hclose hne
    rw [Metric.mem_ball, Real.dist_eq] at hclose
    have ⟨hp0, hp1⟩ := goodProb_strict_in_punctured_nbhd d k hne hclose
    rw [singleDepthLikelihood_eq]
    have h1p : 0 < 1 - goodProb d θ := sub_pos.mpr hp1
    positivity
  have htend_gt : Tendsto (singleDepthLikelihood d N h) (𝓝[≠] exceptionalAngle d k) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hpos_ev⟩
    have hc : Tendsto (singleDepthLikelihood d N h) (𝓝[≠] exceptionalAngle d k)
        (𝓝 (singleDepthLikelihood d N h (exceptionalAngle d k))) :=
      (hcont.continuousAt (x := exceptionalAngle d k)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [hzero] at hc
  exact Real.tendsto_log_nhdsGT_zero.comp htend_gt

/-- When `0 < h < N`, `θ ↦ log L_d(θ; h)` is not continuous at any exceptional angle `θ_k^{(d)}`
(`main.tex:625, 631`). -/
theorem not_continuousAt_log_singleDepthLikelihood {d N h : ℕ}
    (hh0 : 0 < h) (hhN : h < N) (k : ℕ) :
    ¬ ContinuousAt (fun θ => Real.log (singleDepthLikelihood d N h θ)) (exceptionalAngle d k) := by
  intro hcont
  have ht1 : Tendsto (fun θ => Real.log (singleDepthLikelihood d N h θ))
      (𝓝[≠] exceptionalAngle d k)
      (𝓝 (Real.log (singleDepthLikelihood d N h (exceptionalAngle d k)))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 := tendsto_log_singleDepthLikelihood_atBot (d := d) hh0 hhN k
  have hneBot : (𝓝[≠] exceptionalAngle d k).NeBot := by
    infer_instance
  have hlt := ht2.eventually (Filter.eventually_lt_atBot
    (Real.log (singleDepthLikelihood d N h (exceptionalAngle d k)) - 1))
  have hgt := ht1.eventually (lt_mem_nhds (by linarith :
    Real.log (singleDepthLikelihood d N h (exceptionalAngle d k)) - 1 <
      Real.log (singleDepthLikelihood d N h (exceptionalAngle d k))))
  rcases (hlt.and hgt).exists with ⟨θ, h1, h2⟩
  linarith

/-- When `0 < h < N`, `θ ↦ log L_d(θ; h)` is not differentiable at any exceptional angle
`θ_k^{(d)}` (`main.tex:625-627, 631`). -/
theorem not_differentiableAt_log_singleDepthLikelihood {d N h : ℕ}
    (hh0 : 0 < h) (hhN : h < N) (k : ℕ) :
    ¬ DifferentiableAt ℝ (fun θ => Real.log (singleDepthLikelihood d N h θ))
      (exceptionalAngle d k) :=
  fun hd => not_continuousAt_log_singleDepthLikelihood hh0 hhN k hd.continuousAt

/-- **Regularity recovery away from exceptional angles** (`main.tex:632`): on any set `U ⊆ ℝ`
where `0 < p_{d_j}(θ) < 1` for every depth `d_j` in the schedule, both the combined likelihood
`L(θ; h)` and its logarithm `log L(θ; h)` are `C^∞` smooth on `U` (satisfying Bernstein–von Mises
regularity conditions 1 and 2 of `main.tex:625-627`). -/
theorem contDiffOn_log_recordLikelihood {q : ℕ} (D : Fin q → ℕ) (N : ℕ) (h : Fin q → ℕ)
    {U : Set ℝ} (hU : ∀ j : Fin q, ∀ θ ∈ U, 0 < goodProb (D j) θ ∧ goodProb (D j) θ < 1) :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) (recordLikelihood D N h) U ∧
      ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun θ => Real.log (recordLikelihood D N h θ)) U := by
  have hL_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) (recordLikelihood D N h) := by
    have hfun : recordLikelihood D N h = fun θ => ∏ j : Fin q,
        (Real.sin ((2 * (D j : ℝ) + 1) * θ) ^ 2) ^ (h j) *
          (1 - Real.sin ((2 * (D j : ℝ) + 1) * θ) ^ 2) ^ (N - h j) := by
      funext θ
      rw [recordLikelihood_eq]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [singleDepthLikelihood_eq, goodProb_eq]
    rw [hfun]
    have hterm : ∀ j : Fin q, ContDiff ℝ (⊤ : WithTop ℕ∞) (fun θ : ℝ =>
        (Real.sin ((2 * (D j : ℝ) + 1) * θ) ^ 2) ^ (h j) *
          (1 - Real.sin ((2 * (D j : ℝ) + 1) * θ) ^ 2) ^ (N - h j)) := by
      intro j
      have hsin : ContDiff ℝ (⊤ : WithTop ℕ∞)
          (fun θ : ℝ => Real.sin ((2 * (D j : ℝ) + 1) * θ)) :=
        Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
      exact (hsin.pow 2 |>.pow (h j)).mul ((contDiff_const.sub (hsin.pow 2)).pow (N - h j))
    suffices ∀ s : Finset (Fin q), ContDiff ℝ (⊤ : WithTop ℕ∞) (fun θ =>
        ∏ j ∈ s, (Real.sin ((2 * (D j : ℝ) + 1) * θ) ^ 2) ^ (h j) *
          (1 - Real.sin ((2 * (D j : ℝ) + 1) * θ) ^ 2) ^ (N - h j)) from this Finset.univ
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using contDiff_const
    | cons a s ha ih =>
      simpa only [Finset.prod_cons] using (hterm a).mul ih
  have hL_ne : ∀ θ ∈ U, recordLikelihood D N h θ ≠ 0 := by
    intro θ hθ
    rw [recordLikelihood_eq]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    rw [singleDepthLikelihood_eq]
    have ⟨hp0, hp1⟩ := hU j θ hθ
    have h1p : 0 < 1 - goodProb (D j) θ := sub_pos.mpr hp1
    positivity
  exact ⟨hL_smooth.contDiffOn, hL_smooth.contDiffOn.log hL_ne⟩

end Papers.arxiv_2209_03321
