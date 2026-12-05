module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kyzioł and Andrzej Okniński,
   "Asymmetric Duffing oscillator: jump manifold and border set", arXiv:2203.05017 (v1),
   https://arxiv.org/abs/2203.05017. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05017.BernsteinCertificates
public import Papers.arxiv_2203_05017.JumpProjection

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# Solution Multiplicity and Equal-Frequency Jump Crossings

Formalization of Subsection 4.3 of Jan Kyzioł and Andrzej Okniński,
*Asymmetric Duffing oscillator: jump manifold and border set* (`arXiv:2203.05017v1`,
`Duffing1-2-3-v6b.tex`, lines 589–626): equal-frequency
double-tangency crossings at `(γ, ζ, F) = (0.0783, 0.025, 0.1)` and exact five strictly ordered
positive steady-state solutions across `F₀ ∈ [0.301008, 0.429165]` (see `SolutionBenchmarks` for
the `(Ω, F₀) = (0.67, 0.4)` and `(0.1, 0.4)` benchmarks).

## Main declarations

* `Papers.arxiv_2203_05017.exists_equal_freq_jumps_near_0_301`,
  `Papers.arxiv_2203_05017.exists_equal_freq_jumps_near_0_429`:
  double vertical-tangency crossings near `F₀ = 0.301007` and `F₀ = 0.429166`.
* `Papers.arxiv_2203_05017.exists_five_steadyStates_on_band`:
  exact five strictly ordered positive steady-state solutions and completeness for all
  `F₀ ∈ [0.301008, 0.429165]`.

## Source correspondence

* `Duffing1-2-3-v6b.tex` (`arXiv:2203.05017v1`, Subsec. 4.3,
  ): lines 597–605 (`exists_equal_freq_jumps_near_0_301`,
  `exists_equal_freq_jumps_near_0_429`) and line 616 (`exists_five_steadyStates_on_band`).

## Formalization Notes

None in this module (line 616 states `(0.301, 0.429)`; `exists_five_steadyStates_on_band` holds
with exact-five completeness on `[0.301008, 0.429165]`).
-/

public section

namespace Papers.arxiv_2203_05017

/-! ### 1. Implicit-Root Tracking, Shifted Polynomial Bounds, and Crossing Helper -/

private lemma continuous_root_of_strictMonoOn {Φ : ℝ → ℝ → ℝ} {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ < a₂)
    (hcont : Continuous fun p : ℝ × ℝ ↦ Φ p.1 p.2)
    (hlo : ∀ y ∈ Set.Icc b₁ b₂, Φ y a₁ < 0) (hhi : ∀ y ∈ Set.Icc b₁ b₂, 0 < Φ y a₂)
    (hmono : ∀ y ∈ Set.Icc b₁ b₂, StrictMonoOn (Φ y) (Set.Icc a₁ a₂)) :
    ∃ r : Set.Icc b₁ b₂ → ℝ, Continuous r ∧
      (∀ y : Set.Icc b₁ b₂, r y ∈ Set.Ioo a₁ a₂ ∧ Φ y.1 (r y) = 0) := by
  let B := Set.Icc b₁ b₂; let A := Set.Icc a₁ a₂; let G := {p : B × A // Φ p.1.1 p.2.1 = 0}
  have : CompactSpace B := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace A := isCompact_iff_compactSpace.mp isCompact_Icc
  have hGc : IsClosed {p : B × A | Φ p.1.1 p.2.1 = 0} := isClosed_singleton.preimage
    (hcont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)))
  have : CompactSpace G := isCompact_iff_compactSpace.mp hGc.isCompact
  let π : G → B := fun p ↦ p.1.1
  have hπ_inj : Function.Injective π := fun p q hpq ↦ Subtype.ext (Prod.ext hpq
    (Subtype.ext ((hmono p.1.1.1 p.1.1.2).injOn p.1.2.2 q.1.2.2
      (p.2.trans ((congrArg (fun b : B ↦ Φ b.1 q.1.2.1) hpq).trans q.2).symm))))
  have hπ_surj : Function.Surjective π := fun y ↦ by
    obtain ⟨x, hxA, hx0⟩ := intermediate_value_Icc ha.le
      (hcont.comp (continuous_const.prodMk continuous_id)).continuousOn
      ⟨(hlo y.1 y.2).le, (hhi y.1 y.2).le⟩
    exact ⟨⟨(y, ⟨x, hxA⟩), hx0⟩, rfl⟩
  let h : G ≃ₜ B := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective π ⟨hπ_inj, hπ_surj⟩) (continuous_fst.comp continuous_subtype_val)
  refine ⟨fun y ↦ (h.symm y).1.2.1, continuous_subtype_val.comp
    (continuous_snd.comp (continuous_subtype_val.comp h.symm.continuous)), fun y ↦ ?_⟩
  have h1 : (h.symm y).1.1 = y := h.apply_symm_apply y
  have hz : Φ y.1 (h.symm y).1.2.1 = 0 :=
    (congrArg (fun b : B ↦ Φ b.1 (h.symm y).1.2.1) h1.symm).trans (h.symm y).2
  have hxA := (h.symm y).1.2.2
  refine ⟨⟨lt_of_le_of_ne hxA.1 fun heq ↦ (hlo y.1 y.2).ne (by rwa [heq]),
    lt_of_le_of_ne hxA.2 fun heq ↦ (hhi y.1 y.2).ne' (by rwa [← heq])⟩, hz⟩

private lemma abs_mul_pow_le {d t δ : ℝ} (ht : |t| ≤ δ) (k : ℕ) :
    -(|d| * δ ^ k) ≤ d * t ^ k ∧ d * t ^ k ≤ |d| * δ ^ k := by
  have habs : |d * t ^ k| ≤ |d| * δ ^ k := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht _) (abs_nonneg _)
  exact ⟨by linarith [neg_abs_le (d * t ^ k)], by linarith [le_abs_self (d * t ^ k)]⟩

private def jc1 (a γ ζ F : ℝ) : ℝ :=
  -16000 * γ ^ 6 * ζ ^ 2 * a ^ 18 - 1920 * F ^ 2 * γ ^ 5 * a ^ 14 +
    768 * F ^ 2 * γ ^ 4 * ζ ^ 2 * a ^ 12 + 36 * F ^ 4 * γ ^ 3 * a ^ 8
private def jc2 (a γ ζ F : ℝ) : ℝ :=
  23880 * γ ^ 5 * ζ ^ 2 * a ^ 15 + 2166 * F ^ 2 * γ ^ 4 * a ^ 11 -
    72 * F ^ 2 * γ ^ 3 * ζ ^ 2 * a ^ 9 + 9 * F ^ 4 * γ ^ 2 * a ^ 5
private def jc3 (a γ ζ F : ℝ) : ℝ :=
  -15512 * γ ^ 4 * ζ ^ 2 * a ^ 12 - 978 * F ^ 2 * γ ^ 3 * a ^ 8 -
    240 * F ^ 2 * γ ^ 2 * ζ ^ 2 * a ^ 6
private def jc4 (a γ ζ F : ℝ) : ℝ :=
  3248 * γ ^ 3 * ζ ^ 2 * a ^ 9 + 138 * F ^ 2 * γ ^ 2 * a ^ 5 + 24 * F ^ 2 * γ * ζ ^ 2 * a ^ 3
private def jc5 (a γ ζ F : ℝ) : ℝ := 528 * γ ^ 2 * ζ ^ 2 * a ^ 6 - 6 * F ^ 2 * γ * a ^ 2
private def jc6 (a γ ζ : ℝ) : ℝ := -152 * γ * ζ ^ 2 * a ^ 3
private def jc7 (ζ : ℝ) : ℝ := 8 * ζ ^ 2

private def jd1 (a γ ζ F c : ℝ) : ℝ := jc1 a γ ζ F + 2 * jc2 a γ ζ F * c +
  3 * jc3 a γ ζ F * c ^ 2 + 4 * jc4 a γ ζ F * c ^ 3 + 5 * jc5 a γ ζ F * c ^ 4 +
  6 * jc6 a γ ζ * c ^ 5 + 7 * jc7 ζ * c ^ 6
private def jd2 (a γ ζ F c : ℝ) : ℝ := jc2 a γ ζ F + 3 * jc3 a γ ζ F * c +
  6 * jc4 a γ ζ F * c ^ 2 + 10 * jc5 a γ ζ F * c ^ 3 + 15 * jc6 a γ ζ * c ^ 4 +
  21 * jc7 ζ * c ^ 5
private def jd3 (a γ ζ F c : ℝ) : ℝ := jc3 a γ ζ F + 4 * jc4 a γ ζ F * c +
  10 * jc5 a γ ζ F * c ^ 2 + 20 * jc6 a γ ζ * c ^ 3 + 35 * jc7 ζ * c ^ 4
private def jd4 (a γ ζ F c : ℝ) : ℝ :=
  jc4 a γ ζ F + 5 * jc5 a γ ζ F * c + 15 * jc6 a γ ζ * c ^ 2 + 35 * jc7 ζ * c ^ 3
private def jd5 (a γ ζ F c : ℝ) : ℝ := jc5 a γ ζ F + 6 * jc6 a γ ζ * c + 21 * jc7 ζ * c ^ 2
private def jd6 (a γ ζ c : ℝ) : ℝ := jc6 a γ ζ + 7 * jc7 ζ * c

private def jfTaylorRem (a γ ζ F c δ : ℝ) : ℝ :=
  |jd1 a γ ζ F c| * δ + |jd2 a γ ζ F c| * δ ^ 2 + |jd3 a γ ζ F c| * δ ^ 3 +
    |jd4 a γ ζ F c| * δ ^ 4 + |jd5 a γ ζ F c| * δ ^ 5 + |jd6 a γ ζ c| * δ ^ 6 +
    |jc7 ζ| * δ ^ 7

private lemma jumpFn_bounds_Icc (a γ ζ F c δ y : ℝ) (hy : y ∈ Set.Icc (c - δ) (c + δ)) :
    jumpFn a γ ζ F c - jfTaylorRem a γ ζ F c δ ≤ jumpFn a γ ζ F y ∧
      jumpFn a γ ζ F y ≤ jumpFn a γ ζ F c + jfTaylorRem a γ ζ F c δ := by
  set t := y - c
  have ht : |t| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hshift : jumpFn a γ ζ F y = jumpFn a γ ζ F c + jd1 a γ ζ F c * t + jd2 a γ ζ F c * t ^ 2 +
      jd3 a γ ζ F c * t ^ 3 + jd4 a γ ζ F c * t ^ 4 + jd5 a γ ζ F c * t ^ 5 +
      jd6 a γ ζ c * t ^ 6 + jc7 ζ * t ^ 7 := by
    rw [jumpFn_eq_factored, jumpFn_eq_factored, show y = c + t by simp only [t]; ring]
    simp only [jd1, jd2, jd3, jd4, jd5, jd6, jc1, jc2, jc3, jc4, jc5, jc6, jc7]; ring
  rw [hshift]; dsimp only [jfTaylorRem]
  have h1 := abs_mul_pow_le (d := jd1 a γ ζ F c) ht 1; simp only [pow_one] at h1
  have h2 := abs_mul_pow_le (d := jd2 a γ ζ F c) ht 2
  have h3 := abs_mul_pow_le (d := jd3 a γ ζ F c) ht 3
  have h4 := abs_mul_pow_le (d := jd4 a γ ζ F c) ht 4
  have h5 := abs_mul_pow_le (d := jd5 a γ ζ F c) ht 5
  have h6 := abs_mul_pow_le (d := jd6 a γ ζ c) ht 6
  have h7 := abs_mul_pow_le (d := jc7 ζ) ht 7
  exact ⟨by linarith [h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1],
    by linarith [h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2]⟩

private def dJPos (a γ ζ F b : ℝ) : ℝ :=
  84000 * γ ^ 7 * ζ ^ 2 * a ^ 20 + 10200 * F ^ 2 * γ ^ 6 * a ^ 16 +
    358200 * γ ^ 5 * ζ ^ 2 * b ^ 2 * a ^ 14 + 9216 * F ^ 2 * γ ^ 4 * ζ ^ 2 * b * a ^ 11 +
    (396 * F ^ 4 * γ ^ 4 + 23826 * F ^ 2 * γ ^ 4 * b ^ 2) * a ^ 10 +
    29232 * γ ^ 3 * ζ ^ 2 * b ^ 4 * a ^ 8 + 288 * F ^ 4 * γ ^ 3 * b * a ^ 7 +
    3168 * γ ^ 2 * ζ ^ 2 * b ^ 5 * a ^ 5 +
    (45 * F ^ 4 * γ ^ 2 * b ^ 2 + 690 * F ^ 2 * γ ^ 2 * b ^ 4) * a ^ 4 +
    72 * F ^ 2 * γ * ζ ^ 2 * b ^ 4 * a ^ 2

private def dJNeg (a γ ζ F b : ℝ) : ℝ :=
  288000 * γ ^ 6 * ζ ^ 2 * b * a ^ 17 + 7200 * F ^ 2 * γ ^ 5 * ζ ^ 2 * a ^ 14 +
    26880 * F ^ 2 * γ ^ 5 * b * a ^ 13 + 186144 * γ ^ 4 * ζ ^ 2 * b ^ 3 * a ^ 11 +
    648 * F ^ 2 * γ ^ 3 * ζ ^ 2 * b ^ 2 * a ^ 8 + 7824 * F ^ 2 * γ ^ 3 * b ^ 3 * a ^ 7 +
    1440 * F ^ 2 * γ ^ 2 * ζ ^ 2 * b ^ 3 * a ^ 5 + 456 * γ * ζ ^ 2 * b ^ 6 * a ^ 2 +
    12 * F ^ 2 * γ * b ^ 5 * a

open Polynomial in
private lemma deriv_jumpFn_eq_dJPos_sub_dJNeg (a γ ζ F b : ℝ) :
    deriv (fun x ↦ jumpFn x γ ζ F b) a = dJPos a γ ζ F b - dJNeg a γ ζ F b := by
  have hd : HasDerivAt (fun x ↦ jumpFn x γ ζ F b) ((jumpPolyA0 γ ζ F b).derivative.eval a) a := by
    have : (fun x ↦ jumpFn x γ ζ F b) = fun x ↦ (jumpPolyA0 γ ζ F b).eval x :=
      funext fun x ↦ jumpFn_def x γ ζ F b
    rw [this]; exact (jumpPolyA0 γ ζ F b).hasDerivAt a
  rw [hd.deriv, jumpPolyA0_def]
  simp only [derivative_add, derivative_C_mul, derivative_X_pow, derivative_C,
    eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero, Nat.cast_ofNat]
  rw [dJPos, dJNeg]; ring

private lemma dJ_bounds {a₁ a₂ b₁ b₂ x y γ ζ F : ℝ} (ha₁ : 0 ≤ a₁) (hx : x ∈ Set.Icc a₁ a₂)
    (hb₁ : 0 ≤ b₁) (hy : y ∈ Set.Icc b₁ b₂) (hγ : 0 ≤ γ) :
    dJPos a₁ γ ζ F b₁ ≤ dJPos x γ ζ F y ∧ dJPos x γ ζ F y ≤ dJPos a₂ γ ζ F b₂ ∧
      dJNeg a₁ γ ζ F b₁ ≤ dJNeg x γ ζ F y ∧ dJNeg x γ ζ F y ≤ dJNeg a₂ γ ζ F b₂ := by
  have hx₀ : 0 ≤ x := ha₁.trans hx.1; have hy₀ : 0 ≤ y := hb₁.trans hy.1
  have ha₂ : 0 ≤ a₂ := hx₀.trans hx.2; have hb₂ : 0 ≤ b₂ := hy₀.trans hy.2
  have hz : 0 ≤ ζ ^ 2 := sq_nonneg _; have hF2 : 0 ≤ F ^ 2 := sq_nonneg _
  have hF4 : 0 ≤ F ^ 4 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first
    | (rw [dJPos, dJPos]; gcongr <;> first | exact hx.1 | exact hx.2 | exact hy.1 | exact hy.2)
    | (rw [dJNeg, dJNeg]; gcongr <;> first | exact hx.1 | exact hx.2 | exact hy.1 | exact hy.2)

private def numPos (a γ F b : ℝ) : ℝ :=
  95 * γ ^ 3 * b * a ^ 9 + 6 * F ^ 2 * γ ^ 2 * a ^ 6 + 3 * F ^ 2 * γ * b * a ^ 3 + b ^ 4

private def numNeg (a γ b : ℝ) : ℝ :=
  50 * γ ^ 4 * a ^ 12 + 39 * γ ^ 2 * b ^ 2 * a ^ 6 + 7 * γ * b ^ 3 * a ^ 3

private lemma jumpFreqNum_bounds {a₁ a₂ b₁ b₂ x y γ F : ℝ}
    (ha₁ : 0 ≤ a₁) (hx : x ∈ Set.Icc a₁ a₂) (hb₁ : 0 ≤ b₁) (hy : y ∈ Set.Icc b₁ b₂) (hγ : 0 ≤ γ) :
    numPos a₁ γ F b₁ - numNeg a₂ γ b₂ ≤ jumpFreqNum x γ F y ∧
      jumpFreqNum x γ F y ≤ numPos a₂ γ F b₂ - numNeg a₁ γ b₁ := by
  have hx₀ : 0 ≤ x := ha₁.trans hx.1; have hy₀ : 0 ≤ y := hb₁.trans hy.1
  have ha₂ : 0 ≤ a₂ := hx₀.trans hx.2; have hb₂ : 0 ≤ b₂ := hy₀.trans hy.2
  have hf2 : 0 ≤ F ^ 2 := sq_nonneg _
  rw [show jumpFreqNum x γ F y = numPos x γ F y - numNeg x γ y by
    rw [jumpFreqNum_def, numPos, numNeg]; ring]
  refine ⟨sub_le_sub ?_ ?_, sub_le_sub ?_ ?_⟩ <;> first
    | (rw [numPos, numPos]; gcongr <;> first | exact hx.1 | exact hx.2 | exact hy.1 | exact hy.2)
    | (rw [numNeg, numNeg]; gcongr <;> first | exact hx.1 | exact hx.2 | exact hy.1 | exact hy.2)

private lemma jumpFreqSq_bounds_of_den_pos {a₁ a₂ b₁ b₂ x y γ F : ℝ}
    (ha₁ : 0 < a₁) (hx : x ∈ Set.Icc a₁ a₂) (hb₁ : 0 < b₁) (hy : y ∈ Set.Icc b₁ b₂) (hγ : 0 ≤ γ)
    (h10 : 0 < b₁ - 10 * γ * a₂ ^ 3) (h1 : 0 < b₁ - γ * a₂ ^ 3)
    (hn_lo : 0 ≤ numPos a₁ γ F b₁ - numNeg a₂ γ b₂) :
    (numPos a₁ γ F b₁ - numNeg a₂ γ b₂) /
        (2 * a₂ * (b₂ - 10 * γ * a₁ ^ 3) * (b₂ - γ * a₁ ^ 3) ^ 2) ≤ jumpFreqSq x γ F y ∧
      jumpFreqSq x γ F y ≤
        (numPos a₂ γ F b₂ - numNeg a₁ γ b₁) /
          (2 * a₁ * (b₁ - 10 * γ * a₂ ^ 3) * (b₁ - γ * a₂ ^ 3) ^ 2) := by
  have hx0 : 0 < x := lt_of_lt_of_le ha₁ hx.1; have ha₂ : 0 ≤ a₂ := hx0.le.trans hx.2
  have hx3h := pow_le_pow_left₀ hx0.le hx.2 3; have hx3l := pow_le_pow_left₀ ha₁.le hx.1 3
  have h10l : b₁ - 10 * γ * a₂ ^ 3 ≤ y - 10 * γ * x ^ 3 := by nlinarith [hy.1]
  have h10h : y - 10 * γ * x ^ 3 ≤ b₂ - 10 * γ * a₁ ^ 3 := by nlinarith [hy.2]
  have h1l : b₁ - γ * a₂ ^ 3 ≤ y - γ * x ^ 3 := by nlinarith [hy.1]
  have h1h : y - γ * x ^ 3 ≤ b₂ - γ * a₁ ^ 3 := by nlinarith [hy.2]
  have h10p := h10.trans_le h10l; have hb₁₀h := h10p.le.trans h10h; have h1p := h1.trans_le h1l
  have hdl : 2 * a₁ * (b₁ - 10 * γ * a₂ ^ 3) * (b₁ - γ * a₂ ^ 3) ^ 2 ≤ jumpFreqDen x γ y := by
    rw [jumpFreqDen_def]; gcongr; exact hx.1
  have hdh : jumpFreqDen x γ y ≤ 2 * a₂ * (b₂ - 10 * γ * a₁ ^ 3) * (b₂ - γ * a₁ ^ 3) ^ 2 := by
    rw [jumpFreqDen_def]; gcongr; exact hx.2
  have hdlp : 0 < 2 * a₁ * (b₁ - 10 * γ * a₂ ^ 3) * (b₁ - γ * a₂ ^ 3) ^ 2 := by positivity
  obtain ⟨hnl, hnh⟩ := jumpFreqNum_bounds (F := F) ha₁.le hx hb₁.le hy hγ; rw [jumpFreqSq_def]
  exact ⟨div_le_div₀ (hn_lo.trans hnl) hnl (hdlp.trans_le hdl) hdh,
    div_le_div₀ ((hn_lo.trans hnl).trans hnh) hnh hdlp hdl⟩

private lemma jumpFreqSq_bounds_of_den_neg {a₁ a₂ b₁ b₂ x y γ F : ℝ}
    (ha₁ : 0 < a₁) (hx : x ∈ Set.Icc a₁ a₂) (hb₁ : 0 < b₁) (hy : y ∈ Set.Icc b₁ b₂) (hγ : 0 ≤ γ)
    (h10 : 0 < 10 * γ * a₁ ^ 3 - b₂) (h1 : 0 < b₁ - γ * a₂ ^ 3)
    (hn_hi : numPos a₂ γ F b₂ - numNeg a₁ γ b₁ ≤ 0) :
    (-(numPos a₂ γ F b₂ - numNeg a₁ γ b₁)) /
        (2 * a₂ * (10 * γ * a₂ ^ 3 - b₁) * (b₂ - γ * a₁ ^ 3) ^ 2) ≤ jumpFreqSq x γ F y ∧
      jumpFreqSq x γ F y ≤
        (-(numPos a₁ γ F b₁ - numNeg a₂ γ b₂)) /
          (2 * a₁ * (10 * γ * a₁ ^ 3 - b₂) * (b₁ - γ * a₂ ^ 3) ^ 2) := by
  have hx0 : 0 < x := lt_of_lt_of_le ha₁ hx.1; have ha₂ : 0 ≤ a₂ := hx0.le.trans hx.2
  have hx3h := pow_le_pow_left₀ hx0.le hx.2 3; have hx3l := pow_le_pow_left₀ ha₁.le hx.1 3
  have h10l : 10 * γ * a₁ ^ 3 - b₂ ≤ 10 * γ * x ^ 3 - y := by nlinarith [hy.2]
  have h10h : 10 * γ * x ^ 3 - y ≤ 10 * γ * a₂ ^ 3 - b₁ := by nlinarith [hy.1]
  have h1l : b₁ - γ * a₂ ^ 3 ≤ y - γ * x ^ 3 := by nlinarith [hy.1]
  have h1h : y - γ * x ^ 3 ≤ b₂ - γ * a₁ ^ 3 := by nlinarith [hy.2]
  have h10p := h10.trans_le h10l; have h10nn := h10p.le.trans h10h; have h1p := h1.trans_le h1l
  have hnd : -jumpFreqDen x γ y = 2 * x * (10 * γ * x ^ 3 - y) * (y - γ * x ^ 3) ^ 2 := by
    rw [jumpFreqDen_def]; ring
  have hdl : 2 * a₁ * (10 * γ * a₁ ^ 3 - b₂) * (b₁ - γ * a₂ ^ 3) ^ 2 ≤ -jumpFreqDen x γ y := by
    rw [hnd]; gcongr; exact hx.1
  have hdh : -jumpFreqDen x γ y ≤ 2 * a₂ * (10 * γ * a₂ ^ 3 - b₁) * (b₂ - γ * a₁ ^ 3) ^ 2 := by
    rw [hnd]; gcongr; exact hx.2
  have hdlp : 0 < 2 * a₁ * (10 * γ * a₁ ^ 3 - b₂) * (b₁ - γ * a₂ ^ 3) ^ 2 := by positivity
  obtain ⟨hnl, hnh⟩ := jumpFreqNum_bounds (F := F) ha₁.le hx hb₁.le hy hγ
  rw [jumpFreqSq_def, show jumpFreqNum x γ F y / jumpFreqDen x γ y =
      (-jumpFreqNum x γ F y) / (-jumpFreqDen x γ y) by ring]
  exact ⟨div_le_div₀ (by linarith) (by linarith) (hdlp.trans_le hdl) hdh,
    div_le_div₀ (by linarith) (by linarith) hdlp hdl⟩

private noncomputable def bJ (a b : ℝ) : ℝ := jumpFn a benchmarkGamma benchmarkZeta benchmarkF b
private noncomputable def bRem (a c δ : ℝ) : ℝ :=
  jfTaylorRem a benchmarkGamma benchmarkZeta benchmarkF c δ
private noncomputable def bdJP (a b : ℝ) : ℝ := dJPos a benchmarkGamma benchmarkZeta benchmarkF b
private noncomputable def bdJN (a b : ℝ) : ℝ := dJNeg a benchmarkGamma benchmarkZeta benchmarkF b
private noncomputable def bNP (a b : ℝ) : ℝ := numPos a benchmarkGamma benchmarkF b
private noncomputable def bNN (a b : ℝ) : ℝ := numNeg a benchmarkGamma b

private lemma bracket_of_strictMonoOn {f : ℝ → ℝ} {a₁ a₂ c₁ c₂ r : ℝ}
    (hmono : StrictMonoOn f (Set.Icc a₁ a₂))
    (hc₁ : c₁ ∈ Set.Icc a₁ a₂) (hc₂ : c₂ ∈ Set.Icc a₁ a₂) (hr : r ∈ Set.Icc a₁ a₂)
    (hfc₁ : f c₁ < 0) (hfc₂ : 0 < f c₂) (hfr : f r = 0) : r ∈ Set.Icc c₁ c₂ := by
  refine ⟨?_, ?_⟩ <;> by_contra! hlt
  · linarith [hmono.monotoneOn hr hc₁ hlt.le]
  · linarith [hmono.monotoneOn hc₂ hr hlt.le]

private lemma track_jump_root {a₁ a₂ b₁ b₂ cb δb d₁₁ d₁₂ d₂₁ d₂₂ s : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂)
    (hcb : b₁ ∈ Set.Icc (cb - δb) (cb + δb) ∧ b₂ ∈ Set.Icc (cb - δb) (cb + δb))
    (hgeo : a₁ < a₂ ∧ d₁₁ ∈ Set.Icc a₁ a₂ ∧ d₁₂ ∈ Set.Icc a₁ a₂ ∧
      d₂₁ ∈ Set.Icc a₁ a₂ ∧ d₂₂ ∈ Set.Icc a₁ a₂)
    (hmono_num : (s = 1 ∧ 0 < bdJP a₁ b₁ - bdJN a₂ b₂) ∨
      (s = -1 ∧ bdJP a₂ b₂ - bdJN a₁ b₁ < 0))
    (hnum : bRem a₁ cb δb < -(s * bJ a₁ cb) ∧ bRem a₂ cb δb < s * bJ a₂ cb ∧
      s * bJ d₁₁ b₁ < 0 ∧ 0 < s * bJ d₁₂ b₁ ∧ s * bJ d₂₁ b₂ < 0 ∧ 0 < s * bJ d₂₂ b₂) :
    ∃ r : Set.Icc b₁ b₂ → ℝ, Continuous r ∧
      (∀ y : Set.Icc b₁ b₂, r y ∈ Set.Ioo a₁ a₂ ∧ bJ (r y) y.1 = 0) ∧
      r ⟨b₁, Set.left_mem_Icc.2 hb⟩ ∈ Set.Icc d₁₁ d₁₂ ∧
      r ⟨b₂, Set.right_mem_Icc.2 hb⟩ ∈ Set.Icc d₂₁ d₂₂ := by
  dsimp only [bdJP, bdJN] at hmono_num; dsimp only [bRem, bJ] at hnum
  have hγ : 0 ≤ benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hcont : Continuous fun p : ℝ × ℝ ↦ s * bJ p.2 p.1 := by
    simp_rw [bJ, jumpFn_eq_factored]; fun_prop
  have hmono : ∀ y ∈ Set.Icc b₁ b₂, StrictMonoOn (fun x ↦ s * bJ x y) (Set.Icc a₁ a₂) := by
    refine fun y hy ↦ strictMonoOn_of_deriv_pos (convex_Icc a₁ a₂)
      (by simp_rw [bJ, jumpFn_eq_factored]; fun_prop) fun x hx ↦ ?_
    have hd : Differentiable ℝ (fun x ↦ bJ x y) := by simp_rw [bJ, jumpFn_eq_factored]; fun_prop
    rw [(hd.differentiableAt.hasDerivAt.const_mul s).deriv]; simp_rw [bJ]
    rw [deriv_jumpFn_eq_dJPos_sub_dJNeg, interior_Icc] at *
    have hbd := dJ_bounds (ζ := benchmarkZeta) (F := benchmarkF) ha₁ ⟨hx.1.le, hx.2.le⟩ hb₁ hy hγ
    rcases hmono_num with ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩ <;> linarith
  have hIcc : ∀ y ∈ Set.Icc b₁ b₂, y ∈ Set.Icc (cb - δb) (cb + δb) := fun y hy ↦
    ⟨by linarith [hy.1, hcb.1.1], by linarith [hy.2, hcb.2.2]⟩
  obtain ⟨r, hrc, hrm⟩ := continuous_root_of_strictMonoOn hgeo.1 hcont
    (fun y hy ↦ by
      have hbd := jumpFn_bounds_Icc a₁ benchmarkGamma benchmarkZeta benchmarkF cb δb y (hIcc y hy)
      change s * jumpFn a₁ _ _ _ y < 0
      rcases hmono_num with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith [hnum.1])
    (fun y hy ↦ by
      have hbd := jumpFn_bounds_Icc a₂ benchmarkGamma benchmarkZeta benchmarkF cb δb y (hIcc y hy)
      change 0 < s * jumpFn a₂ _ _ _ y
      rcases hmono_num with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith [hnum.2.1])
    hmono
  have hs_ne : s ≠ 0 := by rcases hmono_num with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  refine ⟨r, hrc, fun y ↦ ⟨(hrm y).1, (mul_eq_zero.mp (hrm y).2).resolve_left hs_ne⟩,
    bracket_of_strictMonoOn (hmono b₁ (Set.left_mem_Icc.2 hb)) hgeo.2.1 hgeo.2.2.1
      ⟨(hrm _).1.1.le, (hrm _).1.2.le⟩ hnum.2.2.1 hnum.2.2.2.1 (hrm _).2,
    bracket_of_strictMonoOn (hmono b₂ (Set.right_mem_Icc.2 hb)) hgeo.2.2.2.1 hgeo.2.2.2.2
      ⟨(hrm _).1.1.le, (hrm _).1.2.le⟩ hnum.2.2.2.2.1 hnum.2.2.2.2.2 (hrm _).2⟩

private lemma crossing_from_tracked_roots
    (b₁ b₂ cb δb a₁₁ a₁₂ a₂₁ a₂₂ c₁₁ c₁₂ c₂₁ c₂₂ d₁₁ d₁₂ d₂₁ d₂₂ s₁ s₂ ω_lo ω_hi : ℝ)
    (hpos : (0 < b₁ ∧ b₁ ≤ b₂ ∧ 0 < a₁₁ ∧ 0 ≤ a₂₁ ∧ 0 < c₁₁ ∧ 0 < c₂₁ ∧ 0 < d₁₁ ∧ 0 < d₂₁ ∧
        0 ≤ ω_lo ∧ 0 < ω_hi) ∧
      (b₁ ∈ Set.Icc (cb - δb) (cb + δb) ∧ b₂ ∈ Set.Icc (cb - δb) (cb + δb)) ∧
      (a₁₁ < a₁₂ ∧ c₁₁ ∈ Set.Icc a₁₁ a₁₂ ∧ c₁₂ ∈ Set.Icc a₁₁ a₁₂ ∧
        d₁₁ ∈ Set.Icc a₁₁ a₁₂ ∧ d₁₂ ∈ Set.Icc a₁₁ a₁₂) ∧
      (a₂₁ < a₂₂ ∧ c₂₁ ∈ Set.Icc a₂₁ a₂₂ ∧ c₂₂ ∈ Set.Icc a₂₁ a₂₂ ∧
        d₂₁ ∈ Set.Icc a₂₁ a₂₂ ∧ d₂₂ ∈ Set.Icc a₂₁ a₂₂))
    (hmono₁ : (s₁ = 1 ∧ 0 < bdJP a₁₁ b₁ - bdJN a₁₂ b₂) ∨
      (s₁ = -1 ∧ bdJP a₁₂ b₂ - bdJN a₁₁ b₁ < 0))
    (hmono₂ : (s₂ = 1 ∧ 0 < bdJP a₂₁ b₁ - bdJN a₂₂ b₂) ∨
      (s₂ = -1 ∧ bdJP a₂₂ b₂ - bdJN a₂₁ b₁ < 0))
    (hnum : (bRem a₁₁ cb δb < -(s₁ * bJ a₁₁ cb) ∧ bRem a₁₂ cb δb < s₁ * bJ a₁₂ cb ∧
        s₁ * bJ c₁₁ b₁ < 0 ∧ 0 < s₁ * bJ c₁₂ b₁ ∧ s₁ * bJ d₁₁ b₂ < 0 ∧ 0 < s₁ * bJ d₁₂ b₂) ∧
      (bRem a₂₁ cb δb < -(s₂ * bJ a₂₁ cb) ∧ bRem a₂₂ cb δb < s₂ * bJ a₂₂ cb ∧
        s₂ * bJ c₂₁ b₁ < 0 ∧ 0 < s₂ * bJ c₂₂ b₁ ∧ s₂ * bJ d₂₁ b₂ < 0 ∧ 0 < s₂ * bJ d₂₂ b₂))
    (hfreq : (0 < b₁ - 10 * benchmarkGamma * a₁₂ ^ 3 ∧ 0 < b₁ - benchmarkGamma * a₁₂ ^ 3 ∧
        0 ≤ bNP a₁₁ b₁ - bNN a₁₂ b₂ ∧
        ω_lo ^ 2 < (bNP a₁₁ b₁ - bNN a₁₂ b₂) /
          (2 * a₁₂ * (b₂ - 10 * benchmarkGamma * a₁₁ ^ 3) * (b₂ - benchmarkGamma * a₁₁ ^ 3) ^ 2) ∧
        (bNP a₁₂ b₂ - bNN a₁₁ b₁) /
          (2 * a₁₁ * (b₁ - 10 * benchmarkGamma * a₁₂ ^ 3) *
            (b₁ - benchmarkGamma * a₁₂ ^ 3) ^ 2) < ω_hi ^ 2) ∧
      (0 < b₁ - 10 * benchmarkGamma * c₁₂ ^ 3 ∧ 0 < b₁ - benchmarkGamma * c₁₂ ^ 3 ∧
        0 ≤ bNP c₁₁ b₁ - bNN c₁₂ b₁ ∧
        0 < 10 * benchmarkGamma * c₂₁ ^ 3 - b₁ ∧ 0 < b₁ - benchmarkGamma * c₂₂ ^ 3 ∧
        bNP c₂₂ b₁ - bNN c₂₁ b₁ ≤ 0 ∧
        (-(bNP c₂₁ b₁ - bNN c₂₂ b₁)) /
            (2 * c₂₁ * (10 * benchmarkGamma * c₂₁ ^ 3 - b₁) * (b₁ - benchmarkGamma * c₂₂ ^ 3) ^ 2) <
          (bNP c₁₁ b₁ - bNN c₁₂ b₁) /
            (2 * c₁₂ * (b₁ - 10 * benchmarkGamma * c₁₁ ^ 3) *
              (b₁ - benchmarkGamma * c₁₁ ^ 3) ^ 2)) ∧
      (0 < b₂ - 10 * benchmarkGamma * d₁₂ ^ 3 ∧ 0 < b₂ - benchmarkGamma * d₁₂ ^ 3 ∧
        0 ≤ bNP d₁₁ b₂ - bNN d₁₂ b₂ ∧
        0 < 10 * benchmarkGamma * d₂₁ ^ 3 - b₂ ∧ 0 < b₂ - benchmarkGamma * d₂₂ ^ 3 ∧
        bNP d₂₂ b₂ - bNN d₂₁ b₂ ≤ 0 ∧
        (bNP d₁₂ b₂ - bNN d₁₁ b₂) /
            (2 * d₁₁ * (b₂ - 10 * benchmarkGamma * d₁₂ ^ 3) * (b₂ - benchmarkGamma * d₁₂ ^ 3) ^ 2) <
          (-(bNP d₂₂ b₂ - bNN d₂₁ b₂)) /
            (2 * d₂₂ * (10 * benchmarkGamma * d₂₂ ^ 3 - b₂) *
              (b₂ - benchmarkGamma * d₂₁ ^ 3) ^ 2))) :
    ∃ F₀ ∈ Set.Icc b₁ b₂, ∃ Ω ∈ Set.Ioo ω_lo ω_hi,
      ∃ A₀₁ ∈ Set.Ioo a₁₁ a₁₂, ∃ A₀₂ ∈ Set.Ioo a₂₁ a₂₂, ∃ B₁ > 0, ∃ B₂ > 0,
        IsPhysicalJumpPoint Ω A₀₁ B₁ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
        IsPhysicalJumpPoint Ω A₀₂ B₂ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
        steadyFnA1 Ω B₁ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 ∧
        steadyFnA1 Ω B₂ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 := by
  rcases hpos with
    ⟨⟨hb₁, hb, ha₁₁, ha₂₁, hc₁₁, hc₂₁, hd₁₁, hd₂₁, hω_lo, hω_hi⟩, hcb, hgeo₁, hgeo₂⟩
  dsimp only [bNP, bNN] at hfreq; rcases hfreq with ⟨hω_num, hsep₁, hsep₂⟩
  obtain ⟨r₁, hr₁_cont, hr₁_mem, hr₁_b₁, hr₁_b₂⟩ :=
    track_jump_root ha₁₁.le hb₁.le hb hcb hgeo₁ hmono₁ hnum.1
  obtain ⟨r₂, hr₂_cont, hr₂_mem, hr₂_b₁, hr₂_b₂⟩ :=
    track_jump_root ha₂₁ hb₁.le hb hcb hgeo₂ hmono₂ hnum.2
  have hb₂_pos : 0 < b₂ := lt_of_lt_of_le hb₁ hb
  have hγ_pos : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hζ_ne : benchmarkZeta ≠ 0 := by rw [benchmarkZeta_def]; norm_num
  have hF_ne : benchmarkF ≠ 0 := by rw [benchmarkF_def]; norm_num
  have hden : ∀ (r : Set.Icc b₁ b₂ → ℝ), (∀ y, bJ (r y) y.1 = 0) →
      ∀ y, jumpFreqDen (r y) benchmarkGamma y.1 ≠ 0 := fun r hr y ↦
    jumpFreqDen_ne_zero_of_jumpFn_eq_zero hγ_pos.ne' hζ_ne hF_ne
      (lt_of_lt_of_le hb₁ y.2.1).ne' (hr y)
  have hden₁ := hden r₁ fun y ↦ (hr₁_mem y).2; have hden₂ := hden r₂ fun y ↦ (hr₂_mem y).2
  have hb₁_p := jumpFreqSq_bounds_of_den_pos (F := benchmarkF) hc₁₁ hr₁_b₁ hb₁
    (Set.mem_Icc.2 ⟨le_rfl, le_rfl⟩) hγ_pos.le hsep₁.1 hsep₁.2.1 hsep₁.2.2.1
  have hb₁_n := jumpFreqSq_bounds_of_den_neg (F := benchmarkF) hc₂₁ hr₂_b₁ hb₁
    (Set.mem_Icc.2 ⟨le_rfl, le_rfl⟩) hγ_pos.le hsep₁.2.2.2.1 hsep₁.2.2.2.2.1 hsep₁.2.2.2.2.2.1
  have hb₂_p := jumpFreqSq_bounds_of_den_pos (F := benchmarkF) hd₁₁ hr₁_b₂ hb₂_pos
    (Set.mem_Icc.2 ⟨le_rfl, le_rfl⟩) hγ_pos.le hsep₂.1 hsep₂.2.1 hsep₂.2.2.1
  have hb₂_n := jumpFreqSq_bounds_of_den_neg (F := benchmarkF) hd₂₁ hr₂_b₂ hb₂_pos
    (Set.mem_Icc.2 ⟨le_rfl, le_rfl⟩) hγ_pos.le hsep₂.2.2.2.1 hsep₂.2.2.2.2.1 hsep₂.2.2.2.2.2.1
  have hcont_g : ∀ (r : Set.Icc b₁ b₂ → ℝ), Continuous r →
      (∀ y, jumpFreqDen (r y) benchmarkGamma y.1 ≠ 0) → ContinuousOn
        (fun y ↦ jumpFreqSq (r (Set.projIcc b₁ b₂ hb y)) benchmarkGamma benchmarkF y)
        (Set.Icc b₁ b₂) := fun r hr hd ↦ by
    have hrc : Continuous fun y ↦ r (Set.projIcc b₁ b₂ hb y) :=
      hr.comp (continuous_projIcc (h := hb))
    simp_rw [jumpFreqSq_def, jumpFreqNum_def, jumpFreqDen_def]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ by
      rw [Set.projIcc_of_mem hb hy]; simpa [jumpFreqDen_def] using hd ⟨y, hy⟩
  have hφ_b₁ : 0 < jumpFreqSq (r₁ (Set.projIcc b₁ b₂ hb b₁)) benchmarkGamma benchmarkF b₁ -
      jumpFreqSq (r₂ (Set.projIcc b₁ b₂ hb b₁)) benchmarkGamma benchmarkF b₁ := by
    rw [Set.projIcc_of_mem hb (Set.left_mem_Icc.2 hb)]
    linarith [hb₁_p.1, hb₁_n.2, hsep₁.2.2.2.2.2.2]
  have hφ_b₂ : jumpFreqSq (r₁ (Set.projIcc b₁ b₂ hb b₂)) benchmarkGamma benchmarkF b₂ -
      jumpFreqSq (r₂ (Set.projIcc b₁ b₂ hb b₂)) benchmarkGamma benchmarkF b₂ < 0 := by
    rw [Set.projIcc_of_mem hb (Set.right_mem_Icc.2 hb)]
    linarith [hb₂_p.2, hb₂_n.1, hsep₂.2.2.2.2.2.2]
  obtain ⟨F₀, hF₀_mem, hφ0⟩ := intermediate_value_Icc' hb
    ((hcont_g r₁ hr₁_cont hden₁).sub (hcont_g r₂ hr₂_cont hden₂)) ⟨hφ_b₂.le, hφ_b₁.le⟩
  let y₀ : Set.Icc b₁ b₂ := ⟨F₀, hF₀_mem⟩
  have heq_sq : jumpFreqSq (r₁ y₀) benchmarkGamma benchmarkF F₀ =
      jumpFreqSq (r₂ y₀) benchmarkGamma benchmarkF F₀ := by
    rw [Pi.sub_apply, Set.projIcc_of_mem hb hF₀_mem] at hφ0; linarith
  have hω_box := jumpFreqSq_bounds_of_den_pos (F := benchmarkF) ha₁₁
    ⟨(hr₁_mem y₀).1.1.le, (hr₁_mem y₀).1.2.le⟩ hb₁ hF₀_mem hγ_pos.le
    hω_num.1 hω_num.2.1 hω_num.2.2.1
  have hw_lo : ω_lo ^ 2 < jumpFreqSq (r₁ y₀) benchmarkGamma benchmarkF F₀ := by linarith [hω_box.1]
  have hw_hi : jumpFreqSq (r₁ y₀) benchmarkGamma benchmarkF F₀ < ω_hi ^ 2 := by linarith [hω_box.2]
  let Ω := √(jumpFreqSq (r₁ y₀) benchmarkGamma benchmarkF F₀)
  have hΩ_sq : Ω ^ 2 = jumpFreqSq (r₁ y₀) benchmarkGamma benchmarkF F₀ :=
    Real.sq_sqrt (le_trans (sq_nonneg ω_lo) hw_lo.le)
  have hF0_pos : 0 < F₀ := lt_of_lt_of_le hb₁ hF₀_mem.1
  obtain ⟨B₁, hB₁, hp₁⟩ := (exists_pos_isPhysicalJumpPoint_iff_isJumpPoint hγ_pos hF_ne hF0_pos).mpr
    ((isJumpPoint_iff_jumpFn_and_sol2 hγ_pos.ne' hF_ne hF0_pos.ne').mpr
      ⟨(hr₁_mem y₀).2, hden₁ y₀, hΩ_sq⟩)
  obtain ⟨B₂, hB₂, hp₂⟩ := (exists_pos_isPhysicalJumpPoint_iff_isJumpPoint hγ_pos hF_ne hF0_pos).mpr
    ((isJumpPoint_iff_jumpFn_and_sol2 hγ_pos.ne' hF_ne hF0_pos.ne').mpr
      ⟨(hr₂_mem y₀).2, hden₂ y₀, hΩ_sq.trans heq_sq⟩)
  exact ⟨F₀, hF₀_mem, Ω, ⟨(Real.lt_sqrt hω_lo).mpr hw_lo, (Real.sqrt_lt' hω_hi).mpr hw_hi⟩,
    r₁ y₀, (hr₁_mem y₀).1, r₂ y₀, (hr₂_mem y₀).1, B₁, hB₁, B₂, hB₂, hp₁, hp₂,
    (steadyFnA1_eq_zero_iff hγ_pos.ne').mpr ⟨r₁ y₀, ((isPhysicalJumpPoint_iff ..).mp hp₁).1⟩,
    (steadyFnA1_eq_zero_iff hγ_pos.ne').mpr ⟨r₂ y₀, ((isPhysicalJumpPoint_iff ..).mp hp₂).1⟩⟩

/-! ### 2. Equal-Frequency Double-Tangency Crossings (`F₀ ≈ 0.301007` and `F₀ ≈ 0.429166`) -/

/-- Equal-frequency double vertical-tangency crossing near `F₀ = 0.301007`, `Ω = 0.597114` at
the benchmark parameters `(γ, ζ, F) = (0.0783, 0.025, 0.1)`, producing two physical jump points
`(Ω, A₀₁, B₁)` near `A₀₁ = 0.679284` and `(Ω, A₀₂, B₂)` near `A₀₂ = 1.411787` at the same
frequency `Ω` and forcing `F₀`. -/
theorem exists_equal_freq_jumps_near_0_301 :
    ∃ F₀ ∈ Set.Ioo (301007 / 1000000 : ℝ) (301008 / 1000000),
      ∃ Ω ∈ Set.Ioo (597113 / 1000000 : ℝ) (597115 / 1000000),
        ∃ A₀₁ ∈ Set.Ioo (679283 / 1000000 : ℝ) (679285 / 1000000),
          ∃ A₀₂ ∈ Set.Ioo (1411786 / 1000000 : ℝ) (1411789 / 1000000),
            ∃ B₁ > 0, ∃ B₂ > 0,
              IsPhysicalJumpPoint Ω A₀₁ B₁ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
              IsPhysicalJumpPoint Ω A₀₂ B₂ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
              steadyFnA1 Ω B₁ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 ∧
              steadyFnA1 Ω B₂ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 := by
  obtain ⟨F₀, hF₀, Ω, hΩ, A₀₁, hA₁, A₀₂, hA₂, B₁, hB₁, B₂, hB₂, hp₁, hp₂, hs₁, hs₂⟩ :=
    crossing_from_tracked_roots (301007215 / 10 ^ 9) (301007225 / 10 ^ 9)
      (301007220 / 10 ^ 9) (5 / 10 ^ 9) (679283942 / 10 ^ 9) (679283960 / 10 ^ 9)
      (14117873 / 10 ^ 7) (14117876 / 10 ^ 7) (67928394678 / 10 ^ 11) (67928394679 / 10 ^ 11)
      (141178741831 / 10 ^ 11) (141178741832 / 10 ^ 11) (67928395539 / 10 ^ 11)
      (67928395540 / 10 ^ 11) (141178743774 / 10 ^ 11) (141178743775 / 10 ^ 11)
      1 1 (597113 / 1000000) (597115 / 1000000)
      (by simp only [Set.mem_Icc]; norm_num)
      (Or.inl ⟨rfl, by simp only [bdJP, bdJN, dJPos, dJNeg, benchmarkGamma_def, benchmarkZeta_def,
        benchmarkF_def]; norm_num⟩)
      (Or.inl ⟨rfl, by simp only [bdJP, bdJN, dJPos, dJNeg, benchmarkGamma_def, benchmarkZeta_def,
        benchmarkF_def]; norm_num⟩)
      (by simp only [bRem, bJ, jfTaylorRem, jd1, jd2, jd3, jd4, jd5, jd6, jc1, jc2, jc3, jc4, jc5,
        jc6, jc7, jumpFn_eq_factored, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]
          norm_num)
      (by simp only [bNP, bNN, numPos, numNeg, benchmarkGamma_def, benchmarkF_def]; norm_num)
  exact ⟨F₀, ⟨by linarith [hF₀.1], by linarith [hF₀.2]⟩, Ω, hΩ,
    A₀₁, ⟨by linarith [hA₁.1], by linarith [hA₁.2]⟩,
    A₀₂, ⟨by linarith [hA₂.1], by linarith [hA₂.2]⟩, B₁, hB₁, B₂, hB₂, hp₁, hp₂, hs₁, hs₂⟩

/-- Equal-frequency double vertical-tangency crossing near `F₀ = 0.429166`, `Ω = 0.714419` at
the benchmark parameters `(γ, ζ, F) = (0.0783, 0.025, 0.1)`, producing two physical jump points
`(Ω, A₀₁, B₁)` near `A₀₁ = 0.459118` and `(Ω, A₀₂, B₂)` near `A₀₂ = 1.628271` at the same
frequency `Ω` and forcing `F₀`. -/
theorem exists_equal_freq_jumps_near_0_429 :
    ∃ F₀ ∈ Set.Ioo (429165 / 1000000 : ℝ) (429167 / 1000000),
      ∃ Ω ∈ Set.Ioo (714418 / 1000000 : ℝ) (714420 / 1000000),
        ∃ A₀₁ ∈ Set.Ioo (459117 / 1000000 : ℝ) (459119 / 1000000),
          ∃ A₀₂ ∈ Set.Ioo (1628270 / 1000000 : ℝ) (1628272 / 1000000),
            ∃ B₁ > 0, ∃ B₂ > 0,
              IsPhysicalJumpPoint Ω A₀₁ B₁ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
              IsPhysicalJumpPoint Ω A₀₂ B₂ benchmarkGamma benchmarkZeta benchmarkF F₀ ∧
              steadyFnA1 Ω B₁ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 ∧
              steadyFnA1 Ω B₂ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 := by
  obtain ⟨F₀, hF₀, Ω, hΩ, A₀₁, hA₁, A₀₂, hA₂, B₁, hB₁, B₂, hB₂, hp₁, hp₂, hs₁, hs₂⟩ :=
    crossing_from_tracked_roots (42916610 / 10 ^ 8) (42916613 / 10 ^ 8)
      (429166115 / 10 ^ 9) (15 / 10 ^ 9) (45911794 / 10 ^ 8) (45911802 / 10 ^ 8)
      (16282709 / 10 ^ 7) (16282712 / 10 ^ 7) (459117964862 / 10 ^ 12) (459117964863 / 10 ^ 12)
      (1628271024220 / 10 ^ 12) (1628271024221 / 10 ^ 12) (459117999296 / 10 ^ 12)
      (459117999297 / 10 ^ 12) (1628271068819 / 10 ^ 12) (1628271068820 / 10 ^ 12)
      (-1) 1 (714418 / 1000000) (714420 / 1000000)
      (by simp only [Set.mem_Icc]; norm_num)
      (Or.inr ⟨rfl, by simp only [bdJP, bdJN, dJPos, dJNeg, benchmarkGamma_def, benchmarkZeta_def,
        benchmarkF_def]; norm_num⟩)
      (Or.inl ⟨rfl, by simp only [bdJP, bdJN, dJPos, dJNeg, benchmarkGamma_def, benchmarkZeta_def,
        benchmarkF_def]; norm_num⟩)
      (by simp only [bRem, bJ, jfTaylorRem, jd1, jd2, jd3, jd4, jd5, jd6, jc1, jc2, jc3, jc4, jc5,
        jc6, jc7, jumpFn_eq_factored, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]
          norm_num)
      (by simp only [bNP, bNN, numPos, numNeg, benchmarkGamma_def, benchmarkF_def]; norm_num)
  exact ⟨F₀, ⟨by linarith [hF₀.1], by linarith [hF₀.2]⟩, Ω, hΩ,
    A₀₁, ⟨by linarith [hA₁.1], by linarith [hA₁.2]⟩,
    A₀₂, ⟨by linarith [hA₂.1], by linarith [hA₂.2]⟩, B₁, hB₁, B₂, hB₂, hp₁, hp₂, hs₁, hs₂⟩

/-! ### 3. Exact Five-Solution Band `[0.301008, 0.429165]` -/

private def fbandRows : List (List ℤ) :=
  [
    [-909102516059750400, 4307353984696980480, -5137866318810828144, -1971730619343360000,
     4481818649361792000, 1336492494428346900, -922723468560000000, -1457296817049000000, 0,
     400040572500000000],
    [-1161176956931404800, 5039064618982876800, -5447445657148168727, -1812313740386880000,
     3334989787710552000, 847997815161882600, -392858234865000000, -463938956073000000, 0, 0],
    [-494382060508219200, 1948462258600723860, -1905054010341270830, -385804849085010000,
     607479180520536000, 134510953237190100, 0, 0, 0, 0],
    [-70162611102863100, 248571868895179860, -220159900817606279, 0, 0, 0, 0, 0, 0, 0]
  ]

private def dfbandRows : List (List ℤ) := fbandRows.map lDeriv1
private def ndfbandRows : List (List ℤ) := dfbandRows.map (lScale (-1))
private def ddfbandRows : List (List ℤ) := dfbandRows.map lDeriv1

private def nfL2 : List ℤ :=
  [176339505292979625874470433182608233203, 22686728471539096019660949350336648246493173,
   24350736093907075313007007706355326641819308, 11506844212711387862128237962740853033866948,
   2692465791179312862108218462743940677591578, 151627303802327360648925547048682748456422,
   -39888843476163606048853360127271805962948, 1061543851610835642876151054932366820692,
   25189981440837489066518833282160482827, -870020452835462302809419576677801203]

private def nfL4 : List ℤ :=
  [149311500438402714412246113724273557, 31082124796734410901202167593270757070787,
   11479656103559953370909433504819459256052, 1034056012947564064395293193203573526812,
   -211293861687343654923072337604013250218, -142128722378021896006641539796544036182,
   -31915973470824621169681360673470794012, -4040680728123340391380232497710008052,
   -433016616058887754584899925156187587, -12454285501876640355766910619851157]

private lemma lEval2D_fbandRows (a u : ℝ) :
    lEval2D fbandRows a u =
      (10 ^ 20 / 3 : ℝ) *
        steadyFnX (7130923 / 20000000 + (2270171 / 20000000) * u) a
          benchmarkGamma benchmarkZeta benchmarkF
          (301008 / 1000000 + (128157 / 1000000) * u) := by
  rw [steadyFnX_def, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]
  simp only [fbandRows, lEval2D_cons, lEval2D_nil, lEval_cons, lEval_nil]
  ring

private lemma deriv_fbandRows (a u : ℝ) :
    deriv (fun x ↦ lEval2D fbandRows x u) a = lEval2D dfbandRows a u :=
  (lEval2D_hasDerivAt_lDeriv1 fbandRows a u).deriv

private lemma deriv2_fbandRows (a u : ℝ) :
    deriv (deriv fun x ↦ lEval2D fbandRows x u) a = lEval2D ddfbandRows a u := by
  have hfn : deriv (fun x ↦ lEval2D fbandRows x u) = fun x ↦ lEval2D dfbandRows x u :=
    funext fun x ↦ deriv_fbandRows x u
  rw [hfn]
  exact (lEval2D_hasDerivAt_lDeriv1 dfbandRows a u).deriv

private lemma band_pos_2d {nx : ℕ} {xss : List (List ℤ)} {qx px rx qy py ry : ℤ}
    (hne : xss ≠ []) (hrows : xss.all (·.length == nx + 1) = true)
    (hcert : (0 < qx && px < rx && 0 < qy && py < ry &&
      let res := lHomShift2DFast qx px rx qy py ry xss
      (res.length == xss.length &&
        res.all (fun xs ↦ xs.length == nx + 1 && xs.all (· > 0)))) = true)
    {p q u : ℝ} (hpq : (px : ℝ) / qx ≤ p ∧ q ≤ (rx : ℝ) / qx)
    (hu : u ∈ Set.Icc ((py : ℝ) / qy) ((ry : ℝ) / qy)) :
    ∀ x ∈ Set.Icc p q, 0 < lEval2D xss x u := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨hqx, hpx⟩, hqy⟩, hpy⟩, hc⟩
  exact fun x hx ↦
    lEval2D_pos_Icc hqx hpx hqy hpy hne hrows ((Bool.and_eq_true _ _).mpr hc) x
      ⟨hpq.1.trans hx.1, hx.2.trans hpq.2⟩ u hu

private lemma band_f_pos (qx px rx qy py ry : ℤ)
    (hcert : (0 < qx && px < rx && 0 < qy && py < ry &&
      let res := lHomShift2DFast qx px rx qy py ry fbandRows
      (res.length == fbandRows.length &&
        res.all (fun xs ↦ xs.length == 10 && xs.all (· > 0)))) = true)
    {p q u : ℝ} (hpq : (px : ℝ) / qx ≤ p ∧ q ≤ (rx : ℝ) / qx)
    (hu : u ∈ Set.Icc ((py : ℝ) / qy) ((ry : ℝ) / qy)) :
    ∀ x ∈ Set.Icc p q, 0 < lEval2D fbandRows x u :=
  band_pos_2d (by decide) (by decide) hcert hpq hu

private lemma band_df_pos (qx px rx qy py ry : ℤ)
    (hcert : (0 < qx && px < rx && 0 < qy && py < ry &&
      let res := lHomShift2DFast qx px rx qy py ry dfbandRows
      (res.length == dfbandRows.length &&
        res.all (fun xs ↦ xs.length == 9 && xs.all (· > 0)))) = true)
    {p q u : ℝ} (hpq : (px : ℝ) / qx ≤ p ∧ q ≤ (rx : ℝ) / qx)
    (hu : u ∈ Set.Icc ((py : ℝ) / qy) ((ry : ℝ) / qy)) :
    ∀ x ∈ Set.Icc p q, 0 < lEval2D dfbandRows x u :=
  band_pos_2d (by decide) (by decide) hcert hpq hu

private lemma band_ndf_pos (qx px rx qy py ry : ℤ)
    (hcert : (0 < qx && px < rx && 0 < qy && py < ry &&
      let res := lHomShift2DFast qx px rx qy py ry ndfbandRows
      (res.length == ndfbandRows.length &&
        res.all (fun xs ↦ xs.length == 9 && xs.all (· > 0)))) = true)
    {p q u : ℝ} (hpq : (px : ℝ) / qx ≤ p ∧ q ≤ (rx : ℝ) / qx)
    (hu : u ∈ Set.Icc ((py : ℝ) / qy) ((ry : ℝ) / qy)) :
    ∀ x ∈ Set.Icc p q, 0 < lEval2D ndfbandRows x u :=
  band_pos_2d (by decide) (by decide) hcert hpq hu

private lemma band_ddf_pos (qx px rx qy py ry : ℤ)
    (hcert : (0 < qx && px < rx && 0 < qy && py < ry &&
      let res := lHomShift2DFast qx px rx qy py ry ddfbandRows
      (res.length == ddfbandRows.length &&
        res.all (fun xs ↦ xs.length == 8 && xs.all (· > 0)))) = true)
    {p q u : ℝ} (hpq : (px : ℝ) / qx ≤ p ∧ q ≤ (rx : ℝ) / qx)
    (hu : u ∈ Set.Icc ((py : ℝ) / qy) ((ry : ℝ) / qy)) :
    ∀ x ∈ Set.Icc p q, 0 < lEval2D ddfbandRows x u :=
  band_pos_2d (by decide) (by decide) hcert hpq hu

private lemma band_mono_0_99 {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∀ x ∈ Set.Icc (0 : ℝ) (99 / 200), 0 < lEval2D dfbandRows x u := by
  by_cases h1 : u ≤ 7 / 20
  · exact band_df_pos 200 0 99 20 0 7 (by decide) ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hu.1], by linarith [h1]⟩
  · by_cases h2 : u ≤ 7 / 10
    · exact band_df_pos 200 0 99 20 7 14 (by decide) ⟨by norm_num, by norm_num⟩
        ⟨by linarith, by linarith⟩
    · exact band_df_pos 200 0 99 10 7 10 (by decide) ⟨by norm_num, by norm_num⟩
        ⟨by linarith, by linarith [hu.2]⟩

private lemma band_pos_99_53 {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∀ x ∈ Set.Icc (99 / 200 : ℝ) (53 / 100), 0 < lEval2D fbandRows x u := by
  by_cases h1 : u ≤ 7 / 20
  · exact band_f_pos 200 99 106 20 0 7 (by decide) ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hu.1], by linarith [h1]⟩
  · by_cases h2 : u ≤ 7 / 10
    · exact band_f_pos 200 99 106 20 7 14 (by decide) ⟨by norm_num, by norm_num⟩
        ⟨by linarith, by linarith⟩
    · exact band_f_pos 200 99 106 10 7 10 (by decide) ⟨by norm_num, by norm_num⟩
        ⟨by linarith, by linarith [hu.2]⟩

private lemma band_pos_11_27 {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∀ x ∈ Set.Icc (11 / 10 : ℝ) (27 / 20), 0 < lEval2D fbandRows x u := by
  by_cases h1 : u ≤ 7 / 20
  · exact band_f_pos 20 22 27 20 0 7 (by decide) ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hu.1], by linarith [h1]⟩
  · by_cases h2 : u ≤ 7 / 10
    · exact band_f_pos 20 22 27 20 7 14 (by decide) ⟨by norm_num, by norm_num⟩
        ⟨by linarith, by linarith⟩
    · exact band_f_pos 20 22 27 10 7 10 (by decide) ⟨by norm_num, by norm_num⟩
        ⟨by linarith, by linarith [hu.2]⟩

private lemma band_dip_no_three {u p : ℝ} (a b : ℝ) {q r₁ r₂ r₃ : ℝ}
    (h1 : ∀ x ∈ Set.Icc p a, 0 < lEval2D ndfbandRows x u)
    (h2 : ∀ x ∈ Set.Icc a b, 0 < lEval2D ddfbandRows x u)
    (h3 : ∀ x ∈ Set.Icc b q, 0 < lEval2D dfbandRows x u)
    (hr₁ : r₁ ∈ Set.Icc p q) (hr₃ : r₃ ∈ Set.Icc p q) (hord : r₁ < r₂ ∧ r₂ < r₃)
    (hz₁ : lEval2D fbandRows r₁ u = 0) (hz₂ : lEval2D fbandRows r₂ u = 0)
    (hz₃ : lEval2D fbandRows r₃ u = 0) : False := by
  have hdiff : Differentiable ℝ (fun x ↦ lEval2D fbandRows x u) := fun x ↦
    (lEval2D_hasDerivAt_lDeriv1 fbandRows x u).differentiableAt
  have hcont_d : Continuous (deriv fun x ↦ lEval2D fbandRows x u) := by
    have hfn : deriv (fun x ↦ lEval2D fbandRows x u) = fun x ↦ lEval2D dfbandRows x u :=
      funext fun x ↦ deriv_fbandRows x u
    rw [hfn]
    exact continuous_lEval2D_fst dfbandRows u
  refine at_most_two_roots_of_convex_dip (a := a) (b := b)
    hdiff hcont_d ?_ ?_ ?_ hr₁ hr₃ hord hz₁ hz₂ hz₃
  · intro x hx
    have hlt := h1 x ⟨hx.1.le, hx.2.le⟩
    rw [ndfbandRows, lEval2D_map_lScale] at hlt
    push_cast at hlt
    rw [deriv_fbandRows]
    linarith
  · intro x hx
    rw [deriv2_fbandRows]
    exact h2 x ⟨hx.1.le, hx.2.le⟩
  · intro x hx
    rw [deriv_fbandRows]
    exact h3 x ⟨hx.1.le, hx.2.le⟩

private lemma band_dip1_no_three {u r₁ r₂ r₃ : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hr₁ : r₁ ∈ Set.Icc (53 / 100 : ℝ) (11 / 10))
    (hr₃ : r₃ ∈ Set.Icc (53 / 100 : ℝ) (11 / 10))
    (hord : r₁ < r₂ ∧ r₂ < r₃) (hz₁ : lEval2D fbandRows r₁ u = 0)
    (hz₂ : lEval2D fbandRows r₂ u = 0) (hz₃ : lEval2D fbandRows r₃ u = 0) : False := by
  by_cases h1 : u ≤ 1 / 5
  · exact band_dip_no_three (13 / 20) (3 / 4)
      (band_ndf_pos 100 53 65 5 0 1 (by decide) ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hu.1], by linarith [h1]⟩)
      (band_ddf_pos 20 13 15 5 0 1 (by decide) ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hu.1], by linarith [h1]⟩)
      (band_df_pos 20 15 22 5 0 1 (by decide) ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hu.1], by linarith [h1]⟩)
      hr₁ hr₃ hord hz₁ hz₂ hz₃
  · by_cases h2 : u ≤ 2 / 5
    · exact band_dip_no_three (7 / 10) (4 / 5)
        (band_ndf_pos 100 53 70 5 1 2 (by decide) ⟨by norm_num, by norm_num⟩
          ⟨by linarith, by linarith [h2]⟩)
        (band_ddf_pos 10 7 8 5 1 2 (by decide) ⟨by norm_num, by norm_num⟩
          ⟨by linarith, by linarith [h2]⟩)
        (band_df_pos 10 8 11 5 1 2 (by decide) ⟨by norm_num, by norm_num⟩
          ⟨by linarith, by linarith [h2]⟩)
        hr₁ hr₃ hord hz₁ hz₂ hz₃
    · by_cases h3 : u ≤ 7 / 10
      · exact band_dip_no_three (3 / 4) (17 / 20)
          (band_ndf_pos 100 53 75 10 4 7 (by decide) ⟨by norm_num, by norm_num⟩
            ⟨by linarith, by linarith [h3]⟩)
          (band_ddf_pos 20 15 17 10 4 7 (by decide) ⟨by norm_num, by norm_num⟩
            ⟨by linarith, by linarith [h3]⟩)
          (band_df_pos 20 17 22 10 4 7 (by decide) ⟨by norm_num, by norm_num⟩
            ⟨by linarith, by linarith [h3]⟩)
          hr₁ hr₃ hord hz₁ hz₂ hz₃
      · exact band_dip_no_three (4 / 5) (17 / 20)
          (band_ndf_pos 100 53 80 10 7 10 (by decide) ⟨by norm_num, by norm_num⟩
            ⟨by linarith, by linarith [hu.2]⟩)
          (band_ddf_pos 20 16 17 10 7 10 (by decide) ⟨by norm_num, by norm_num⟩
            ⟨by linarith, by linarith [hu.2]⟩)
          (band_df_pos 20 17 22 10 7 10 (by decide) ⟨by norm_num, by norm_num⟩
            ⟨by linarith, by linarith [hu.2]⟩)
          hr₁ hr₃ hord hz₁ hz₂ hz₃

private lemma band_dip2_no_three {u r₁ r₂ r₃ : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hr₁ : r₁ ∈ Set.Icc (27 / 20 : ℝ) (9 / 5))
    (hr₃ : r₃ ∈ Set.Icc (27 / 20 : ℝ) (9 / 5))
    (hord : r₁ < r₂ ∧ r₂ < r₃) (hz₁ : lEval2D fbandRows r₁ u = 0)
    (hz₂ : lEval2D fbandRows r₂ u = 0) (hz₃ : lEval2D fbandRows r₃ u = 0) : False := by
  by_cases h1 : u ≤ 1 / 5
  · exact band_dip_no_three (7 / 5) (3 / 2)
      (band_ndf_pos 20 27 28 5 0 1 (by decide) ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hu.1], by linarith [h1]⟩)
      (band_ddf_pos 10 14 15 5 0 1 (by decide) ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hu.1], by linarith [h1]⟩)
      (band_df_pos 10 15 18 5 0 1 (by decide) ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hu.1], by linarith [h1]⟩)
      hr₁ hr₃ hord hz₁ hz₂ hz₃
  · by_cases h2 : u ≤ 2 / 5
    · exact band_dip_no_three (29 / 20) (31 / 20)
        (band_ndf_pos 20 27 29 5 1 2 (by decide) ⟨by norm_num, by norm_num⟩
          ⟨by linarith, by linarith [h2]⟩)
        (band_ddf_pos 20 29 31 5 1 2 (by decide) ⟨by norm_num, by norm_num⟩
          ⟨by linarith, by linarith [h2]⟩)
        (band_df_pos 20 31 36 5 1 2 (by decide) ⟨by norm_num, by norm_num⟩
          ⟨by linarith, by linarith [h2]⟩)
        hr₁ hr₃ hord hz₁ hz₂ hz₃
    · by_cases h3 : u ≤ 7 / 10
      · exact band_dip_no_three (3 / 2) (8 / 5)
          (band_ndf_pos 20 27 30 10 4 7 (by decide) ⟨by norm_num, by norm_num⟩
            ⟨by linarith, by linarith [h3]⟩)
          (band_ddf_pos 10 15 16 10 4 7 (by decide) ⟨by norm_num, by norm_num⟩
            ⟨by linarith, by linarith [h3]⟩)
          (band_df_pos 10 16 18 10 4 7 (by decide) ⟨by norm_num, by norm_num⟩
            ⟨by linarith, by linarith [h3]⟩)
          hr₁ hr₃ hord hz₁ hz₂ hz₃
      · exact band_dip_no_three (31 / 20) (33 / 20)
          (band_ndf_pos 20 27 31 10 7 10 (by decide) ⟨by norm_num, by norm_num⟩
            ⟨by linarith, by linarith [hu.2]⟩)
          (band_ddf_pos 20 31 33 10 7 10 (by decide) ⟨by norm_num, by norm_num⟩
            ⟨by linarith, by linarith [hu.2]⟩)
          (band_df_pos 20 33 36 10 7 10 (by decide) ⟨by norm_num, by norm_num⟩
            ⟨by linarith, by linarith [hu.2]⟩)
          hr₁ hr₃ hord hz₁ hz₂ hz₃

private lemma steadyFn_root_of_opp_signs (Ω a b : ℝ) {γ ζ F F₀ : ℝ} (hab : a < b)
    (hopp : (steadyFn Ω a γ ζ F F₀ < 0 ∧ 0 < steadyFn Ω b γ ζ F F₀) ∨
      (0 < steadyFn Ω a γ ζ F F₀ ∧ steadyFn Ω b γ ζ F F₀ < 0)) :
    ∃ r ∈ Set.Ioo a b, steadyFn Ω r γ ζ F F₀ = 0 := by
  have hcont : Continuous fun x ↦ steadyFn Ω x γ ζ F F₀ := by
    simp_rw [steadyFn_eq_factored]; fun_prop
  rcases hopp with ⟨hfa, hfb⟩ | ⟨hfa, hfb⟩
  · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hab.le hcont.continuousOn ⟨hfa.le, hfb.le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 fun h ↦ by subst h; linarith,
      lt_of_le_of_ne hr.2 fun h ↦ by subst h; linarith⟩, hr0⟩
  · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hab.le hcont.continuousOn ⟨hfb.le, hfa.le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 fun h ↦ by subst h; linarith,
      lt_of_le_of_ne hr.2 fun h ↦ by subst h; linarith⟩, hr0⟩

private lemma physical_five_of_steadyFn_roots {Ω F₀ : ℝ} {A₀ : Fin 5 → ℝ} (hmono : StrictMono A₀)
    (hroots : ∀ i, steadyFn Ω (A₀ i) benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    (hF0 : 0 < F₀) : ∃ B : Fin 5 → ℝ, (∀ i, 0 < B i) ∧ Function.Injective B ∧
      (∀ i, ImplicitSteadyState Ω (A₀ i) (B i) benchmarkGamma benchmarkZeta benchmarkF F₀) ∧
      (∀ i, steadyFnA1 Ω (B i) benchmarkGamma benchmarkZeta benchmarkF F₀ = 0) := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF : benchmarkF ≠ 0 := by rw [benchmarkF_def]; norm_num
  have hex : ∀ i, ∃ b > 0,
      ImplicitSteadyState Ω (A₀ i) b benchmarkGamma benchmarkZeta benchmarkF F₀ := fun i ↦
    (exists_pos_implicitSteadyState_iff_steadyFn_eq_zero hγ hF hF0).mpr (hroots i)
  let B : Fin 5 → ℝ := fun i ↦ (hex i).choose
  refine ⟨B, fun i ↦ (hex i).choose_spec.1, fun i j hij ↦ ?_, fun i ↦ (hex i).choose_spec.2,
    fun i ↦ (steadyFnA1_eq_zero_iff hγ.ne').mpr ⟨A₀ i, (hex i).choose_spec.2⟩⟩
  have hi : A₀ i = cardanoA0 (B i) benchmarkGamma F₀ := (eq1e_iff_eq_cardanoA0 hγ.ne').mp
    ((implicitSteadyState_iff ..).mp (hex i).choose_spec.2).2
  have hj : A₀ j = cardanoA0 (B j) benchmarkGamma F₀ := (eq1e_iff_eq_cardanoA0 hγ.ne').mp
    ((implicitSteadyState_iff ..).mp (hex j).choose_spec.2).2
  rw [hij] at hi; exact hmono.injective (hi.trans hj.symm)

private lemma eq_or_eq_of_no_three {u p q r₁ r₂ a : ℝ}
    (hno : ∀ x y z, x ∈ Set.Icc p q → z ∈ Set.Icc p q → x < y ∧ y < z →
      lEval2D fbandRows x u = 0 → lEval2D fbandRows y u = 0 → lEval2D fbandRows z u = 0 → False)
    (hr₁ : r₁ ∈ Set.Icc p q) (hr₂ : r₂ ∈ Set.Icc p q) (hr : r₁ < r₂)
    (ha : a ∈ Set.Icc p q)
    (hz₁ : lEval2D fbandRows r₁ u = 0) (hz₂ : lEval2D fbandRows r₂ u = 0)
    (hza : lEval2D fbandRows a u = 0) : a = r₁ ∨ a = r₂ := by
  rcases lt_trichotomy a r₁ with hlt1 | rfl | hgt1
  · exact False.elim (hno a r₁ r₂ ha hr₂ ⟨hlt1, hr⟩ hza hz₁ hz₂)
  · exact Or.inl rfl
  · rcases lt_trichotomy a r₂ with hlt2 | rfl | hgt2
    · exact False.elim (hno r₁ a r₂ hr₁ hr₂ ⟨hgt1, hlt2⟩ hz₁ hza hz₂)
    · exact Or.inr rfl
    · exact False.elim (hno r₁ r₂ a hr₁ ha ⟨hr, hgt2⟩ hz₁ hz₂ hza)

/-- Across the parameter band `F₀ ∈ [0.301008, 0.429165]` strictly inside the two double-tangency
crossings at `(γ, ζ, F) = (0.0783, 0.025, 0.1)`, there exist `Ω > 0`, five strictly ordered
positive DC amplitudes `A₀`, and five pairwise distinct positive AC amplitudes `B` solving
`steadyFn`, `ImplicitSteadyState`, and `steadyFnA1`, with exact five-root completeness for both
`steadyFn` and positive-`A₁` `ImplicitSteadyState` solutions. -/
theorem exists_five_steadyStates_on_band {F₀ : ℝ}
    (hF0 : F₀ ∈ Set.Icc (301008 / 1000000 : ℝ) (429165 / 1000000)) :
    ∃ Ω > 0, ∃ A₀ B : Fin 5 → ℝ,
      StrictMono A₀ ∧ (∀ i, 0 < A₀ i) ∧ (∀ i, 0 < B i) ∧ Function.Injective B ∧
      (∀ i, steadyFn Ω (A₀ i) benchmarkGamma benchmarkZeta benchmarkF F₀ = 0) ∧
      (∀ i, ImplicitSteadyState Ω (A₀ i) (B i) benchmarkGamma benchmarkZeta benchmarkF F₀) ∧
      (∀ i, steadyFnA1 Ω (B i) benchmarkGamma benchmarkZeta benchmarkF F₀ = 0) ∧
      (∀ a : ℝ, steadyFn Ω a benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 →
        ∃ i : Fin 5, a = A₀ i) ∧
      (∀ a b : ℝ, 0 < b →
        ImplicitSteadyState Ω a b benchmarkGamma benchmarkZeta benchmarkF F₀ →
        ∃ i : Fin 5, a = A₀ i ∧ b = B i) := by
  let u : ℝ := (F₀ - 301008 / 1000000) / (429165 / 1000000 - 301008 / 1000000)
  have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hF0.1) (by norm_num),
     (div_le_one (by norm_num)).2 (by linarith [hF0.2])⟩
  have hF0_eq : F₀ = 301008 / 1000000 + (128157 / 1000000) * u := by simp only [u]; ring
  let w : ℝ := 7130923 / 20000000 + (2270171 / 20000000) * u
  have hw_pos : 0 < w := by dsimp [w]; nlinarith [hu.1]
  let Ω : ℝ := √w
  have hΩ_pos : 0 < Ω := Real.sqrt_pos.mpr hw_pos
  have hΩ_sq : Ω ^ 2 = w := Real.sq_sqrt hw_pos.le
  have hband_eq : ∀ a : ℝ, lEval2D fbandRows a u =
      (10 ^ 20 / 3 : ℝ) * steadyFn Ω a benchmarkGamma benchmarkZeta benchmarkF F₀ := fun a ↦ by
    rw [steadyFn_eq_steadyFnX, hΩ_sq, hF0_eq, lEval2D_fbandRows]
  let L2 : ℝ := 6793 / 10000 + (4 / 5 - 6793 / 10000) * u
  let L4 : ℝ := 5647 / 4000 + (8 / 5 - 5647 / 4000) * u
  have hL2_mem : L2 ∈ Set.Ioo (53 / 100 : ℝ) (11 / 10) :=
    ⟨by dsimp [L2]; nlinarith [hu.1], by dsimp [L2]; nlinarith [hu.2]⟩
  have hL4_mem : L4 ∈ Set.Ioo (27 / 20 : ℝ) (9 / 5) :=
    ⟨by dsimp [L4]; nlinarith [hu.1], by dsimp [L4]; nlinarith [hu.2]⟩
  have hf0 : steadyFn Ω 0 benchmarkGamma benchmarkZeta benchmarkF F₀ < 0 := by
    have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
    have hF : benchmarkF ≠ 0 := by rw [benchmarkF_def]; norm_num
    exact steadyFn_neg_of_nonpos hγ hF (lt_of_lt_of_le (by norm_num) hF0.1) le_rfl
  have hf99 : 0 < steadyFn Ω (99 / 200) benchmarkGamma benchmarkZeta benchmarkF F₀ := by
    have hp := band_pos_99_53 hu (99 / 200) ⟨le_rfl, by norm_num⟩
    rw [hband_eq] at hp
    nlinarith
  have hf53 : 0 < steadyFn Ω (53 / 100) benchmarkGamma benchmarkZeta benchmarkF F₀ := by
    have hp := band_pos_99_53 hu (53 / 100) ⟨by norm_num, le_rfl⟩
    rw [hband_eq] at hp
    nlinarith
  have hfL2 : steadyFn Ω L2 benchmarkGamma benchmarkZeta benchmarkF F₀ < 0 := by
    have hp := lEval_pos_Icc (xs := nfL2) (q := 1) (p := 0) (r := 1)
      (by decide) (by decide) (by decide) (by decide) u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hid : lEval nfL2 u =
        -(4 * 10 ^ 46 / 3 : ℝ) * steadyFn Ω L2 benchmarkGamma benchmarkZeta benchmarkF F₀ := by
      rw [steadyFn_eq_steadyFnX, hΩ_sq, hF0_eq, steadyFnX_def, benchmarkGamma_def,
        benchmarkZeta_def, benchmarkF_def]
      simp only [nfL2, lEval_cons, lEval_nil, L2, w]
      ring
    rw [hid] at hp
    nlinarith
  have hf11 : 0 < steadyFn Ω (11 / 10) benchmarkGamma benchmarkZeta benchmarkF F₀ := by
    have hp := band_pos_11_27 hu (11 / 10) ⟨le_rfl, by norm_num⟩
    rw [hband_eq] at hp
    nlinarith
  have hf27 : 0 < steadyFn Ω (27 / 20) benchmarkGamma benchmarkZeta benchmarkF F₀ := by
    have hp := band_pos_11_27 hu (27 / 20) ⟨by norm_num, le_rfl⟩
    rw [hband_eq] at hp
    nlinarith
  have hfL4 : steadyFn Ω L4 benchmarkGamma benchmarkZeta benchmarkF F₀ < 0 := by
    have hp := lEval_pos_Icc (xs := nfL4) (q := 1) (p := 0) (r := 1)
      (by decide) (by decide) (by decide) (by decide) u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hid : lEval nfL4 u =
        -(1048576 * 10 ^ 37 / 3 : ℝ) *
          steadyFn Ω L4 benchmarkGamma benchmarkZeta benchmarkF F₀ := by
      rw [steadyFn_eq_steadyFnX, hΩ_sq, hF0_eq, steadyFnX_def, benchmarkGamma_def,
        benchmarkZeta_def, benchmarkF_def]
      simp only [nfL4, lEval_cons, lEval_nil, L4, w]
      ring
    rw [hid] at hp
    nlinarith
  have hf95 : 0 < steadyFn Ω (9 / 5) benchmarkGamma benchmarkZeta benchmarkF F₀ := by
    rw [steadyFn_eq_factored]
    have h1 : 0 < benchmarkGamma * (9 / 5 : ℝ) ^ 3 - F₀ := by
      rw [benchmarkGamma_def]
      linarith [hF0.2]
    rw [benchmarkGamma_def, benchmarkF_def] at *
    positivity
  obtain ⟨a₀, ha₀, hr₀⟩ := steadyFn_root_of_opp_signs Ω 0 (99 / 200) (by norm_num)
    (Or.inl ⟨hf0, hf99⟩)
  obtain ⟨a₁, ha₁, hr₁⟩ := steadyFn_root_of_opp_signs Ω (53 / 100) L2 hL2_mem.1
    (Or.inr ⟨hf53, hfL2⟩)
  obtain ⟨a₂, ha₂, hr₂⟩ := steadyFn_root_of_opp_signs Ω L2 (11 / 10) hL2_mem.2
    (Or.inl ⟨hfL2, hf11⟩)
  obtain ⟨a₃, ha₃, hr₃⟩ := steadyFn_root_of_opp_signs Ω (27 / 20) L4 hL4_mem.1
    (Or.inr ⟨hf27, hfL4⟩)
  obtain ⟨a₄, ha₄, hr₄⟩ := steadyFn_root_of_opp_signs Ω L4 (9 / 5) hL4_mem.2
    (Or.inl ⟨hfL4, hf95⟩)
  let A₀ : Fin 5 → ℝ := ![a₀, a₁, a₂, a₃, a₄]
  have hmono : StrictMono A₀ := Fin.strictMono_iff_lt_succ.2 fun i ↦ by
    fin_cases i <;> simp [A₀] <;>
      linarith [ha₀.2, ha₁.1, ha₁.2, ha₂.1, ha₂.2, ha₃.1, ha₃.2, ha₄.1]
  have hA0_pos : ∀ i, 0 < A₀ i := fun i ↦ by
    fin_cases i <;> simp [A₀] <;>
      linarith [ha₀.1, ha₁.1, ha₂.1, ha₃.1, ha₄.1, hL2_mem.1, hL4_mem.1]
  have hroots : ∀ i, steadyFn Ω (A₀ i) benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 := fun i ↦ by
    fin_cases i <;> simp [A₀, hr₀, hr₁, hr₂, hr₃, hr₄]
  have hF0_pos : 0 < F₀ := lt_of_lt_of_le (by norm_num) hF0.1
  obtain ⟨B, hB_pos, hB_inj, hImp, hA1⟩ := physical_five_of_steadyFn_roots hmono hroots hF0_pos
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF : benchmarkF ≠ 0 := by rw [benchmarkF_def]; norm_num
  have hall : ∀ a : ℝ, steadyFn Ω a benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 →
      ∃ i : Fin 5, a = A₀ i := by
    intro a ha
    obtain ⟨ha_pos, hcub⟩ := pos_and_cube_lt_of_steadyFn_eq_zero hγ hF hF0_pos ha
    have ha_lt : a < 9 / 5 := by
      by_contra! hge
      have hp3 : (9 / 5 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      rw [benchmarkGamma_def] at hcub
      linarith [hF0.2]
    have hfa : lEval2D fbandRows a u = 0 := by rw [hband_eq, ha, mul_zero]
    have hfa0 : lEval2D fbandRows a₀ u = 0 := by rw [hband_eq, hr₀, mul_zero]
    have hfa1 : lEval2D fbandRows a₁ u = 0 := by rw [hband_eq, hr₁, mul_zero]
    have hfa2 : lEval2D fbandRows a₂ u = 0 := by rw [hband_eq, hr₂, mul_zero]
    have hfa3 : lEval2D fbandRows a₃ u = 0 := by rw [hband_eq, hr₃, mul_zero]
    have hfa4 : lEval2D fbandRows a₄ u = 0 := by rw [hband_eq, hr₄, mul_zero]
    by_cases c1 : a ≤ 99 / 200
    · refine ⟨0, ?_⟩
      have huniq := at_most_one_root_of_deriv_pos
        (continuous_lEval2D_fst fbandRows u).continuousOn (fun x hx ↦ by
          rw [deriv_fbandRows]; exact band_mono_0_99 hu x ⟨hx.1.le, hx.2.le⟩)
        ⟨ha_pos.le, c1⟩ ⟨ha₀.1.le, ha₀.2.le⟩ hfa hfa0
      exact huniq.trans (by simp [A₀])
    · by_cases c2 : a ≤ 53 / 100
      · exact False.elim ((band_pos_99_53 hu a ⟨by linarith, c2⟩).ne' hfa)
      · by_cases c3 : a ≤ 11 / 10
        · rcases eq_or_eq_of_no_three
            (fun x y z hx hz hord hzx hzy hzz ↦
              band_dip1_no_three hu hx hz hord hzx hzy hzz)
            ⟨ha₁.1.le, by linarith [ha₁.2, hL2_mem.2]⟩
            ⟨by linarith [ha₂.1, hL2_mem.1], ha₂.2.le⟩
            (lt_trans ha₁.2 ha₂.1) ⟨by linarith, c3⟩ hfa1 hfa2 hfa with rfl | rfl
          · exact ⟨1, by simp [A₀]⟩
          · exact ⟨2, by simp [A₀]⟩
        · by_cases c4 : a ≤ 27 / 20
          · exact False.elim ((band_pos_11_27 hu a ⟨by linarith, c4⟩).ne' hfa)
          · rcases eq_or_eq_of_no_three
              (fun x y z hx hz hord hzx hzy hzz ↦
                band_dip2_no_three hu hx hz hord hzx hzy hzz)
              ⟨ha₃.1.le, by linarith [ha₃.2, hL4_mem.2]⟩
              ⟨by linarith [ha₄.1, hL4_mem.1], ha₄.2.le⟩
              (lt_trans ha₃.2 ha₄.1) ⟨by linarith, ha_lt.le⟩ hfa3 hfa4 hfa with rfl | rfl
            · exact ⟨3, by simp [A₀]⟩
            · exact ⟨4, by simp [A₀]⟩
  refine ⟨Ω, hΩ_pos, A₀, B, hmono, hA0_pos, hB_pos, hB_inj, hroots, hImp, hA1, hall, ?_⟩
  intro a b hb himp
  obtain ⟨i, rfl⟩ := hall a (steadyFn_eq_zero_of_implicitSteadyState himp)
  have ha_pos := hA0_pos i
  have h1e1 := ((implicitSteadyState_iff ..).mp himp).2
  have h1e2 := ((implicitSteadyState_iff ..).mp (hImp i)).2
  rw [eq1e_def] at h1e1 h1e2
  have hsq : b ^ 2 = (B i) ^ 2 := by
    have : (3 / 2) * benchmarkGamma * A₀ i * (b ^ 2 - (B i) ^ 2) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by positivity))
  exact ⟨i, rfl, by rwa [sq_eq_sq_iff_abs_eq_abs, abs_of_pos hb, abs_of_pos (hB_pos i)] at hsq⟩

end Papers.arxiv_2203_05017
