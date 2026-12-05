module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchaloem Wunkaew, Yuqing Liu, Kirill V.
   Golubnichiy, "Using the Newton-Raphson Method with Automatic Differentiation to Numerically
   Solve Implied Volatility of Stock Option through Binomial Model", arXiv:2207.09033,
   https://arxiv.org/abs/2207.09033. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09033.BinomialModel

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue

/-!
# General-Rate CRR Volatility Monotonicity, Boundary Limits, and Implied Volatility

General-interest-rate (`r : ℝ`) Cox--Ross--Rubinstein (CRR) option pricing properties and
contrast with the linearized-probability binomial model of Wunkaew, Liu, and Golubnichiy
(`arXiv:2207.09033`):

1. **Backward secant representation & convexity preservation**: `crrStepCallValue` evaluates the
   secant interpolation `crrSecantEval` of a convex value function between `S * d(σ)` and
   `S * u(σ)` at `S * R`, preserving convexity on `(0, ∞)` and increasing with `σ > |r| * √(T / N)`.
2. **General-`r` CRR monotonicity**: `monoOn_crrBinomCallPrice_vol` on `(|r| * √(T / N), ∞)`,
   `strictMonoOn_crrBinomCallPrice_vol` on the open strike-straddling volatility ray, and
   `strictMonoOn_crrBinomCallPrice_vol_of_threshold_support` on all of `(|r| * √(T / N), ∞)`.
3. **Boundary limits & unique implied volatility**: `tendsto_crrBinomCallPrice_vol_atTop` (`→ S₀`),
   `tendsto_crrBinomCallPrice_vol_nhdsWithin_threshold` (`→ max (S₀ - K * exp (-r * T)) 0`), and
   `existsUnique_crrBinomImpliedVol` on `max (S₀ - K * exp (-r * T)) 0 < C < S₀`.
4. **Positive-rate breakdown of `paperTenLayerCallPrice`**: `r = 1 / 2 > 0` divergence
   `tendsto_paperTenLayerCallPrice_nhdsWithin_zero_of_r_pos` and non-monotonicity witness
   `exists_r_pos_tenLayer_non_monotone` paired with a valid `r > 0` CRR implied-volatility root.

## Main declarations

* `Papers.«arxiv-2207.09033».crrStepCallValue`, `Papers.«arxiv-2207.09033».crrSecantEval`
* `Papers.«arxiv-2207.09033».monoOn_crrBinomCallPrice_vol`,
  `Papers.«arxiv-2207.09033».strictMonoOn_crrBinomCallPrice_vol`,
  `Papers.«arxiv-2207.09033».strictMonoOn_crrBinomCallPrice_vol_of_threshold_support`
* `Papers.«arxiv-2207.09033».crrBinomCallPrice_le_spot`,
  `Papers.«arxiv-2207.09033».crrBinomCallPrice_ge_intrinsic`,
  `Papers.«arxiv-2207.09033».tendsto_crrBinomCallPrice_vol_atTop`,
  `Papers.«arxiv-2207.09033».tendsto_crrBinomCallPrice_vol_nhdsWithin_threshold`,
  `Papers.«arxiv-2207.09033».existsUnique_crrBinomImpliedVol`
* `Papers.«arxiv-2207.09033».tendsto_paperTenLayerCallPrice_nhdsWithin_zero_of_r_pos`,
  `Papers.«arxiv-2207.09033».exists_r_pos_tenLayer_non_monotone`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.09033`):
* Sections *Binomial Model* and *Calculating implied volatility inversely via binomial model*:
  general-rate no-arbitrage domain `|r| * √(T / N) < σ`, monotonicity, boundary limits, and
  unique implied volatility inversion for `crrBinomCallPrice`.
* Sections *Testing with the real world data* and *Discussion*: breakdown of the linearized
  up-probability `paperLinearUpProb` and non-monotonicity of `paperTenLayerCallPrice` for `r > 0`.
-/

public section

noncomputable section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2207_09033

/-! ### 1. Backward Secant Representation and Convexity Preservation -/

section CrrSecantOperator

/-- Two-point secant line of `V : ℝ → ℝ` through `(x₁, V x₁)` and `(x₂, V x₂)` evaluated at
`x₀`. -/
def crrSecantEval (V : ℝ → ℝ) (x₁ x₂ x₀ : ℝ) : ℝ :=
  ((x₀ - x₁) * V x₂ + (x₂ - x₀) * V x₁) / (x₂ - x₁)

/-- Definitional formula for `crrSecantEval`. -/
theorem crrSecantEval_def (V : ℝ → ℝ) (x₁ x₂ x₀ : ℝ) :
    crrSecantEval V x₁ x₂ x₀ = ((x₀ - x₁) * V x₂ + (x₂ - x₀) * V x₁) / (x₂ - x₁) :=
  (rfl)

/-- Recursive spot-indexed backward CRR European call valuation over `m` remaining steps of length
`dt`, rate `r`, strike `K`, and volatility `σ`. -/
def crrStepCallValue (r dt K σ : ℝ) : ℕ → ℝ → ℝ
  | 0, S => ProbabilityTheory.callPayoff K S
  | m + 1, S =>
      (binomGrossRate r dt)⁻¹ *
        (crrUpProb r σ dt * crrStepCallValue r dt K σ m (S * binomUp σ dt) +
          (1 - crrUpProb r σ dt) * crrStepCallValue r dt K σ m (S * binomDown σ dt))

/-- Base-case evaluation of `crrStepCallValue` at `0` remaining steps. -/
@[simp]
theorem crrStepCallValue_zero (r dt K σ S : ℝ) :
    crrStepCallValue r dt K σ 0 S = ProbabilityTheory.callPayoff K S :=
  (rfl)

/-- One-step backward recurrence for `crrStepCallValue`. -/
theorem crrStepCallValue_succ (r dt K σ : ℝ) (m : ℕ) (S : ℝ) :
    crrStepCallValue r dt K σ (m + 1) S =
      (binomGrossRate r dt)⁻¹ *
        (crrUpProb r σ dt * crrStepCallValue r dt K σ m (S * binomUp σ dt) +
          (1 - crrUpProb r σ dt) * crrStepCallValue r dt K σ m (S * binomDown σ dt)) :=
  (rfl)

private lemma crrStep_weighted_eq_secant (V : ℝ → ℝ) {r dt σ S : ℝ}
    (hσ : 0 < σ) (hdt : 0 < dt) (hS : 0 < S) :
    (binomGrossRate r dt)⁻¹ *
      (crrUpProb r σ dt * V (S * binomUp σ dt) +
        (1 - crrUpProb r σ dt) * V (S * binomDown σ dt)) =
    (binomGrossRate r dt)⁻¹ *
      crrSecantEval V (S * binomDown σ dt) (S * binomUp σ dt) (S * binomGrossRate r dt) := by
  have hud : binomUp σ dt ≠ binomDown σ dt := (binomDown_lt_binomUp hσ hdt).ne'
  have hne1 : binomUp σ dt - binomDown σ dt ≠ 0 := sub_ne_zero.mpr hud
  have hne2 : S * binomUp σ dt - S * binomDown σ dt ≠ 0 := by
    rw [← mul_sub]; exact mul_ne_zero hS.ne' hne1
  rw [crrSecantEval_def, crrUpProb_apply,
    ProbabilityTheory.one_sub_crrRiskNeutralProb hud, ProbabilityTheory.crrRiskNeutralProb_def]
  congr 1; field_simp [hne1, hne2]

/-- Expressing a single backward CRR step at spot `S > 0` as the discounted secant interpolation
of `crrStepCallValue r dt K σ m` between `S * binomDown σ dt` and `S * binomUp σ dt` evaluated
at `S * binomGrossRate r dt`. -/
theorem crrStepCallValue_succ_eq_secant {r dt K σ S : ℝ} (hσ : 0 < σ) (hdt : 0 < dt)
    (hS : 0 < S) (m : ℕ) :
    crrStepCallValue r dt K σ (m + 1) S =
      (binomGrossRate r dt)⁻¹ *
        crrSecantEval (crrStepCallValue r dt K σ m)
          (S * binomDown σ dt) (S * binomUp σ dt) (S * binomGrossRate r dt) :=
  crrStep_weighted_eq_secant (crrStepCallValue r dt K σ m) hσ hdt hS

/-- Secant interpolation of a convex function on `Set.Ioi 0` increases monotonically when the
interval `[x₁, x₂]` around `x₀` expands to `[y₁, y₂]` (`0 < y₁ ≤ x₁ < x₀ < x₂ ≤ y₂`). -/
theorem crrSecantEval_mono_endpoints {V : ℝ → ℝ} (hV : ConvexOn ℝ (Set.Ioi 0) V)
    {y₁ x₁ x₀ x₂ y₂ : ℝ} (hy₁ : 0 < y₁) (hyx₁ : y₁ ≤ x₁) (hx₁₀ : x₁ < x₀)
    (hx₀₂ : x₀ < x₂) (hxy₂ : x₂ ≤ y₂) :
    crrSecantEval V x₁ x₂ x₀ ≤ crrSecantEval V y₁ y₂ x₀ := by
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le hy₁ hyx₁
  have hx₂_pos : 0 < x₂ := lt_trans (lt_trans hx₁_pos hx₁₀) hx₀₂
  have hy₂_pos : 0 < y₂ := lt_of_lt_of_le hx₂_pos hxy₂
  have hstep1 : crrSecantEval V x₁ x₂ x₀ ≤ crrSecantEval V y₁ x₂ x₀ := by
    rcases eq_or_lt_of_le hyx₁ with rfl | hlt
    · exact le_rfl
    · have hy₁x₂ : 0 < x₂ - y₁ := by linarith
      have hx₁x₂ : 0 < x₂ - x₁ := by linarith
      set a : ℝ := (x₂ - x₁) / (x₂ - y₁)
      set b : ℝ := (x₁ - y₁) / (x₂ - y₁)
      have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hy₁x₂.ne']; ring
      have hx₁_comb : a * y₁ + b * x₂ = x₁ := by dsimp only [a, b]; field_simp [hy₁x₂.ne']; ring
      have hconv : V x₁ ≤ a * V y₁ + b * V x₂ := by
        rw [← hx₁_comb]
        simpa only [smul_eq_mul] using hV.2 hy₁ hx₂_pos
          (div_nonneg hx₁x₂.le hy₁x₂.le) (div_nonneg (sub_nonneg.mpr hlt.le) hy₁x₂.le) hab
      rw [crrSecantEval_def, crrSecantEval_def, div_le_div_iff₀ hx₁x₂ hy₁x₂]
      have hmul := mul_le_mul_of_nonneg_left hconv (sub_nonneg.mpr hx₀₂.le)
      have hid : ((x₀ - x₁) * V x₂ + (x₂ - x₀) * (a * V y₁ + b * V x₂)) * (x₂ - y₁) =
          ((x₀ - y₁) * V x₂ + (x₂ - x₀) * V y₁) * (x₂ - x₁) := by
        dsimp only [a, b]; field_simp [hy₁x₂.ne']; ring
      nlinarith
  have hstep2 : crrSecantEval V y₁ x₂ x₀ ≤ crrSecantEval V y₁ y₂ x₀ := by
    rcases eq_or_lt_of_le hxy₂ with rfl | hlt
    · exact le_rfl
    · have hy₁x₂ : 0 < x₂ - y₁ := by linarith
      have hy₁y₂ : 0 < y₂ - y₁ := by linarith
      set a : ℝ := (y₂ - x₂) / (y₂ - y₁)
      set b : ℝ := (x₂ - y₁) / (y₂ - y₁)
      have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hy₁y₂.ne']; ring
      have hx₂_comb : a * y₁ + b * y₂ = x₂ := by dsimp only [a, b]; field_simp [hy₁y₂.ne']; ring
      have hconv : V x₂ ≤ a * V y₁ + b * V y₂ := by
        rw [← hx₂_comb]
        simpa only [smul_eq_mul] using hV.2 hy₁ hy₂_pos
          (div_nonneg (sub_nonneg.mpr hlt.le) hy₁y₂.le) (div_nonneg hy₁x₂.le hy₁y₂.le) hab
      rw [crrSecantEval_def, crrSecantEval_def, div_le_div_iff₀ hy₁x₂ hy₁y₂]
      have hmul := mul_le_mul_of_nonneg_left hconv (sub_nonneg.mpr (by linarith : y₁ ≤ x₀))
      have hid : ((x₀ - y₁) * (a * V y₁ + b * V y₂) + (x₂ - x₀) * V y₁) * (y₂ - y₁) =
          ((x₀ - y₁) * V y₂ + (y₂ - x₀) * V y₁) * (x₂ - y₁) := by
        dsimp only [a, b]; field_simp [hy₁y₂.ne']; ring
      nlinarith
  exact hstep1.trans hstep2

/-- Strict secant expansion inequality for `ProbabilityTheory.callPayoff K` when the inner
interval `[x₁, x₂]` straddles the strike (`x₁ ≤ K < x₂`) and expands strictly on both sides
(`0 < y₁ < x₁ < x₀ < x₂ < y₂`). -/
theorem crrSecantEval_callPayoff_strict (K : ℝ) {y₁ x₁ x₀ x₂ y₂ : ℝ}
    (hy₁ : 0 < y₁) (hyx₁ : y₁ < x₁) (hx₁₀ : x₁ < x₀) (hx₀₂ : x₀ < x₂)
    (hxy₂ : x₂ < y₂) (hx₁K : x₁ ≤ K) (hKx₂ : K < x₂) :
    crrSecantEval (ProbabilityTheory.callPayoff K) x₁ x₂ x₀ <
      crrSecantEval (ProbabilityTheory.callPayoff K) y₁ y₂ x₀ := by
  have hconv : ConvexOn ℝ (Set.Ioi 0) (ProbabilityTheory.callPayoff K) :=
    (ProbabilityTheory.convexOn_callPayoff_right K).subset (Set.subset_univ _) (convex_Ioi 0)
  have hle := crrSecantEval_mono_endpoints hconv hy₁ hyx₁.le hx₁₀ hx₀₂ (le_rfl : x₂ ≤ x₂)
  have hstrict :
      crrSecantEval (ProbabilityTheory.callPayoff K) y₁ x₂ x₀ <
        crrSecantEval (ProbabilityTheory.callPayoff K) y₁ y₂ x₀ := by
    rw [crrSecantEval_def, crrSecantEval_def,
      ProbabilityTheory.callPayoff_of_le (le_trans hyx₁.le hx₁K),
      ProbabilityTheory.callPayoff_of_ge hKx₂.le,
      ProbabilityTheory.callPayoff_of_ge (le_trans hKx₂.le hxy₂.le),
      mul_zero, add_zero, mul_zero, add_zero, div_lt_div_iff₀ (by linarith) (by linarith)]
    have hpos : 0 < (x₀ - y₁) * (K - y₁) * (y₂ - x₂) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    nlinarith
  exact hle.trans_lt hstrict

/-- Convexity preservation along backward CRR induction: for `0 < dt` and `|r| * √dt < σ`,
`crrStepCallValue r dt K σ m` is convex on `Set.Ioi 0` for every `m : ℕ`. -/
theorem convexOn_crrStepCallValue {r dt σ : ℝ} (K : ℝ) (hdt : 0 < dt)
    (hrσ : |r| * √dt < σ) (m : ℕ) :
    ConvexOn ℝ (Set.Ioi 0) (crrStepCallValue r dt K σ m) := by
  induction m with
  | zero =>
    exact (ProbabilityTheory.convexOn_callPayoff_right K).subset (Set.subset_univ _) (convex_Ioi 0)
  | succ m ih =>
    obtain ⟨hq0, hq1⟩ := crrUpProb_mem_Ioo hrσ hdt
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, crrStepCallValue_succ]
    have h1 := ih.2 (mul_pos hx (binomUp_pos σ dt)) (mul_pos hy (binomUp_pos σ dt)) ha hb hab
    have h2 := ih.2 (mul_pos hx (binomDown_pos σ dt)) (mul_pos hy (binomDown_pos σ dt)) ha hb hab
    simp only [smul_eq_mul] at h1 h2
    rw [show a * (x * binomUp σ dt) + b * (y * binomUp σ dt) =
      (a * x + b * y) * binomUp σ dt by ring] at h1
    rw [show a * (x * binomDown σ dt) + b * (y * binomDown σ dt) =
      (a * x + b * y) * binomDown σ dt by ring] at h2
    have hcomb :
        crrUpProb r σ dt * crrStepCallValue r dt K σ m ((a * x + b * y) * binomUp σ dt) +
          (1 - crrUpProb r σ dt) *
            crrStepCallValue r dt K σ m ((a * x + b * y) * binomDown σ dt) ≤
        a * (crrUpProb r σ dt * crrStepCallValue r dt K σ m (x * binomUp σ dt) +
              (1 - crrUpProb r σ dt) * crrStepCallValue r dt K σ m (x * binomDown σ dt)) +
          b * (crrUpProb r σ dt * crrStepCallValue r dt K σ m (y * binomUp σ dt) +
                (1 - crrUpProb r σ dt) * crrStepCallValue r dt K σ m (y * binomDown σ dt)) := by
      nlinarith [sub_nonneg.mpr hq1.le]
    rw [mul_left_comm a, mul_left_comm b, ← mul_add]
    exact mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr (binomGrossRate_pos r dt).le)

private lemma crrStepCallValue_sub_eq_latticeBackwardPrice (N : ℕ) (S₀ K r dt σ : ℝ)
    (m : ℕ) :
    ∀ k ≤ N, N - k = m → ∀ j ≤ k,
      crrStepCallValue r dt K σ m (S₀ * binomUp σ dt ^ j * binomDown σ dt ^ (k - j)) =
        latticeBackwardPrice N (binomGrossRate r dt) (crrUpProb r σ dt)
          (fun i ↦ ProbabilityTheory.callPayoff K
            (S₀ * binomUp σ dt ^ i * binomDown σ dt ^ (N - i))) k j := by
  induction m with
  | zero =>
    intro k hk hmk j _
    have hkN : k = N := by omega
    subst hkN; simp
  | succ m ih =>
    intro k hk hmk j hjk
    have hklt : k < N := by omega
    have hu_eq : S₀ * binomUp σ dt ^ j * binomDown σ dt ^ (k - j) * binomUp σ dt =
        S₀ * binomUp σ dt ^ (j + 1) * binomDown σ dt ^ (k + 1 - (j + 1)) := by
      rw [show k + 1 - (j + 1) = k - j from by omega, pow_succ]; ring
    have hd_eq : S₀ * binomUp σ dt ^ j * binomDown σ dt ^ (k - j) * binomDown σ dt =
        S₀ * binomUp σ dt ^ j * binomDown σ dt ^ (k + 1 - j) := by
      rw [show k + 1 - j = (k - j) + 1 from by omega, pow_succ]; ring
    rw [crrStepCallValue_succ, latticeBackwardPrice_of_lt _ _ _ _ hklt, hu_eq, hd_eq,
      ih (k + 1) hklt (by omega) (j + 1) (by omega), ih (k + 1) hklt (by omega) j (by omega)]

/-- Identification of `crrStepCallValue r (T / N) K σ N S₀` with `crrBinomCallPrice N S₀ K r T σ`
when `1 ≤ N`, `0 < T`, and `|r| * √(T / N) < σ`. -/
theorem crrStepCallValue_eq_crrBinomCallPrice {N : ℕ} (hN : 1 ≤ N)
    {S₀ K r T σ : ℝ} (hT : 0 < T) (hrσ : |r| * √(T / N) < σ) :
    crrStepCallValue r (T / N) K σ N S₀ = crrBinomCallPrice N S₀ K r T σ := by
  rw [crrBinomCallPrice_eq_latticeBackwardPrice hN hT hrσ]
  simpa only [pow_zero, mul_one, Nat.sub_zero] using
    crrStepCallValue_sub_eq_latticeBackwardPrice N S₀ K r (T / N) σ
      N 0 (Nat.zero_le N) (Nat.sub_zero N) 0 le_rfl

end CrrSecantOperator

/-! ### 2. General-Rate CRR Volatility Monotonicity and Strict Monotonicity -/

section CrrVolatilityMonotonicity

private lemma binomUp_mono_vol {dt σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    binomUp σ₁ dt ≤ binomUp σ₂ dt := by
  rw [binomUp_apply, binomUp_apply, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right hσ (Real.sqrt_nonneg dt)

private lemma binomUp_strictMono_vol {dt σ₁ σ₂ : ℝ} (hdt : 0 < dt) (hσ : σ₁ < σ₂) :
    binomUp σ₁ dt < binomUp σ₂ dt := by
  rw [binomUp_apply, binomUp_apply, Real.exp_lt_exp]
  exact mul_lt_mul_of_pos_right hσ (Real.sqrt_pos.mpr hdt)

private lemma binomDown_anti_vol {dt σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    binomDown σ₂ dt ≤ binomDown σ₁ dt := by
  rw [binomDown_apply, binomDown_apply, Real.exp_le_exp]; nlinarith [Real.sqrt_nonneg dt]

private lemma binomDown_strictAnti_vol {dt σ₁ σ₂ : ℝ} (hdt : 0 < dt) (hσ : σ₁ < σ₂) :
    binomDown σ₂ dt < binomDown σ₁ dt := by
  rw [binomDown_apply, binomDown_apply, Real.exp_lt_exp]; nlinarith [Real.sqrt_pos.mpr hdt]

/-- Pointwise monotonicity of `crrStepCallValue` with respect to volatility `σ > |r| * √dt` for
every spot `S > 0` and horizon `m : ℕ`. -/
theorem crrStepCallValue_mono_vol {r dt σ₁ σ₂ : ℝ} (K : ℝ) (hdt : 0 < dt)
    (hrσ₁ : |r| * √dt < σ₁) (hσ₁₂ : σ₁ ≤ σ₂) (m : ℕ) {S : ℝ} (hS : 0 < S) :
    crrStepCallValue r dt K σ₁ m S ≤ crrStepCallValue r dt K σ₂ m S := by
  have hrσ₂ : |r| * √dt < σ₂ := lt_of_lt_of_le hrσ₁ hσ₁₂
  have hσ₁ : 0 < σ₁ := lt_of_le_of_lt (mul_nonneg (abs_nonneg r) (Real.sqrt_nonneg dt)) hrσ₁
  have hσ₂ : 0 < σ₂ := lt_of_lt_of_le hσ₁ hσ₁₂
  induction m generalizing S with
  | zero => exact le_rfl
  | succ m ih =>
    obtain ⟨hq0, hq1⟩ := crrUpProb_mem_Ioo hrσ₁ hdt
    obtain ⟨hdR₁, hRu₁⟩ := binomDown_lt_grossRate_lt_binomUp hrσ₁ hdt
    have hR_pos : 0 < binomGrossRate r dt := binomGrossRate_pos r dt
    have hstep_ih :
        crrStepCallValue r dt K σ₁ (m + 1) S ≤
          (binomGrossRate r dt)⁻¹ *
            (crrUpProb r σ₁ dt * crrStepCallValue r dt K σ₂ m (S * binomUp σ₁ dt) +
              (1 - crrUpProb r σ₁ dt) *
                crrStepCallValue r dt K σ₂ m (S * binomDown σ₁ dt)) := by
      rw [crrStepCallValue_succ]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (ih (mul_pos hS (binomUp_pos σ₁ dt))) hq0.le)
        (mul_le_mul_of_nonneg_left (ih (mul_pos hS (binomDown_pos σ₁ dt)))
          (sub_nonneg.mpr hq1.le))) (inv_nonneg.mpr hR_pos.le)
    have hsec_le := crrSecantEval_mono_endpoints (convexOn_crrStepCallValue K hdt hrσ₂ m)
      (mul_pos hS (binomDown_pos σ₂ dt))
      (mul_le_mul_of_nonneg_left (binomDown_anti_vol hσ₁₂) hS.le)
      (mul_lt_mul_of_pos_left hdR₁ hS) (mul_lt_mul_of_pos_left hRu₁ hS)
      (mul_le_mul_of_nonneg_left (binomUp_mono_vol hσ₁₂) hS.le)
    rw [crrStepCallValue_succ_eq_secant hσ₂ hdt hS m]
    exact hstep_ih.trans ((crrStep_weighted_eq_secant _ hσ₁ hdt hS).trans_le
      (mul_le_mul_of_nonneg_left hsec_le (inv_nonneg.mpr hR_pos.le)))

/-- **General-rate CRR call price monotonicity in volatility**: for `1 ≤ N`, `0 < S₀`, `0 < K`,
`0 < T`, and any interest rate `r : ℝ`, `σ ↦ crrBinomCallPrice N S₀ K r T σ` is monotone on
`Set.Ioi (|r| * √(T / N))`. -/
theorem monoOn_crrBinomCallPrice_vol {N : ℕ} (hN : 1 ≤ N)
    {S₀ K T : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T) (r : ℝ) :
    MonotoneOn (fun σ ↦ crrBinomCallPrice N S₀ K r T σ) (Set.Ioi (|r| * √(T / N))) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hσ₁₂
  change |r| * √(T / N) < σ₁ at hσ₁; change |r| * √(T / N) < σ₂ at hσ₂; dsimp only
  rw [← crrStepCallValue_eq_crrBinomCallPrice hN hT hσ₁,
    ← crrStepCallValue_eq_crrBinomCallPrice hN hT hσ₂]
  exact crrStepCallValue_mono_vol K (div_pos hT (Nat.cast_pos.mpr hN)) hσ₁ hσ₁₂ N hS₀

private lemma exists_node_straddling_strike {N : ℕ} {S₀ K dt σ : ℝ}
    (hlow : S₀ * binomDown σ dt ^ N < K) (hhigh : K < S₀ * binomUp σ dt ^ N) :
    ∃ j < N,
      S₀ * binomUp σ dt ^ j * binomDown σ dt ^ (N - 1 - j) * binomDown σ dt ≤ K ∧
      K < S₀ * binomUp σ dt ^ j * binomDown σ dt ^ (N - 1 - j) * binomUp σ dt := by
  let a : ℕ → ℝ := fun j ↦ S₀ * binomUp σ dt ^ j * binomDown σ dt ^ (N - j)
  have hex : ∃ j ∈ range N, a j ≤ K ∧ K < a (j + 1) := by
    by_contra hno; push Not at hno
    have hind : ∀ k ≤ N, a k ≤ K := fun k hk ↦ by
      induction k with
      | zero => simpa [a] using hlow.le
      | succ m ih => exact hno m (mem_range.mpr hk) (ih (by omega))
    have haN : K < a N := by simpa [a] using hhigh
    linarith [hind N le_rfl]
  obtain ⟨j, hj, hlo_j, hhi_j⟩ := hex
  have hjN : j < N := mem_range.mp hj
  refine ⟨j, hjN, ?_, ?_⟩
  · dsimp only [a] at hlo_j
    rw [show N - j = (N - 1 - j) + 1 from by omega, pow_succ] at hlo_j
    linarith [show S₀ * binomUp σ dt ^ j * (binomDown σ dt ^ (N - 1 - j) * binomDown σ dt) =
      S₀ * binomUp σ dt ^ j * binomDown σ dt ^ (N - 1 - j) * binomDown σ dt from by ring]
  · dsimp only [a] at hhi_j
    rw [show N - (j + 1) = N - 1 - j from by omega, pow_succ] at hhi_j
    linarith [show S₀ * (binomUp σ dt ^ j * binomUp σ dt) * binomDown σ dt ^ (N - 1 - j) =
      S₀ * binomUp σ dt ^ j * binomDown σ dt ^ (N - 1 - j) * binomUp σ dt from by ring]

private lemma crrStepCallValue_strict_backprop {N : ℕ} {S₀ K r dt σ₁ σ₂ : ℝ}
    (hS₀ : 0 < S₀) (hdt : 0 < dt) (hrσ₁ : |r| * √dt < σ₁) (hσ₁₂ : σ₁ < σ₂)
    {j₀ : ℕ} (hj₀ : j₀ < N)
    (hbase : crrStepCallValue r dt K σ₁ 1
        (S₀ * binomUp σ₁ dt ^ j₀ * binomDown σ₁ dt ^ (N - 1 - j₀)) <
      crrStepCallValue r dt K σ₂ 1
        (S₀ * binomUp σ₁ dt ^ j₀ * binomDown σ₁ dt ^ (N - 1 - j₀))) :
    ∀ m ≤ N - 1,
      crrStepCallValue r dt K σ₁ (m + 1)
        (S₀ * binomUp σ₁ dt ^ min j₀ (N - 1 - m) *
          binomDown σ₁ dt ^ (N - 1 - m - min j₀ (N - 1 - m))) <
      crrStepCallValue r dt K σ₂ (m + 1)
        (S₀ * binomUp σ₁ dt ^ min j₀ (N - 1 - m) *
          binomDown σ₁ dt ^ (N - 1 - m - min j₀ (N - 1 - m))) := by
  have hrσ₂ : |r| * √dt < σ₂ := lt_trans hrσ₁ hσ₁₂
  have hσ₁ : 0 < σ₁ := lt_of_le_of_lt (mul_nonneg (abs_nonneg r) (Real.sqrt_nonneg dt)) hrσ₁
  have hσ₂ : 0 < σ₂ := lt_trans hσ₁ hσ₁₂
  obtain ⟨hq0, hq1⟩ := crrUpProb_mem_Ioo hrσ₁ hdt
  obtain ⟨hdR₁, hRu₁⟩ := binomDown_lt_grossRate_lt_binomUp hrσ₁ hdt
  have hR_pos : 0 < binomGrossRate r dt := binomGrossRate_pos r dt
  intro m hm
  induction m with
  | zero => rw [show min j₀ (N - 1 - 0) = j₀ by omega]; exact hbase
  | succ m ih =>
    have ih' := ih (by omega)
    set k := N - 1 - (m + 1)
    set i := min j₀ k
    set S := S₀ * binomUp σ₁ dt ^ i * binomDown σ₁ dt ^ (k - i)
    have hS : 0 < S := by
      dsimp only [S]; have := binomUp_pos σ₁ dt; have := binomDown_pos σ₁ dt; positivity
    have hchild :
        crrUpProb r σ₁ dt * crrStepCallValue r dt K σ₁ (m + 1) (S * binomUp σ₁ dt) +
          (1 - crrUpProb r σ₁ dt) *
            crrStepCallValue r dt K σ₁ (m + 1) (S * binomDown σ₁ dt) <
        crrUpProb r σ₁ dt * crrStepCallValue r dt K σ₂ (m + 1) (S * binomUp σ₁ dt) +
          (1 - crrUpProb r σ₁ dt) *
            crrStepCallValue r dt K σ₂ (m + 1) (S * binomDown σ₁ dt) := by
      by_cases hcase : j₀ ≤ k
      · have hi_eq : i = j₀ := Nat.min_eq_left hcase
        rw [show min j₀ (N - 1 - m) = j₀ by omega] at ih'
        have hd_match : S * binomDown σ₁ dt =
            S₀ * binomUp σ₁ dt ^ j₀ * binomDown σ₁ dt ^ (N - 1 - m - j₀) := by
          dsimp only [S]
          rw [hi_eq, show N - 1 - m - j₀ = (k - j₀) + 1 from by omega, pow_succ]; ring
        have h1 := mul_le_mul_of_nonneg_left
          (crrStepCallValue_mono_vol K hdt hrσ₁ hσ₁₂.le (m + 1)
            (mul_pos hS (binomUp_pos σ₁ dt))) hq0.le
        have h2 := mul_lt_mul_of_pos_left (hd_match ▸ ih') (sub_pos.mpr hq1)
        linarith
      · have hi_eq : i = k := Nat.min_eq_right (by omega)
        rw [show min j₀ (N - 1 - m) = k + 1 by omega] at ih'
        have hu_match : S * binomUp σ₁ dt =
            S₀ * binomUp σ₁ dt ^ (k + 1) * binomDown σ₁ dt ^ (N - 1 - m - (k + 1)) := by
          dsimp only [S]
          rw [hi_eq, Nat.sub_self, pow_zero, mul_one,
            show N - 1 - m - (k + 1) = 0 from by omega, pow_zero, mul_one, pow_succ]; ring
        have h1 := mul_lt_mul_of_pos_left (hu_match ▸ ih') hq0
        have h2 := mul_le_mul_of_nonneg_left
          (crrStepCallValue_mono_vol K hdt hrσ₁ hσ₁₂.le (m + 1)
            (mul_pos hS (binomDown_pos σ₁ dt))) (sub_nonneg.mpr hq1.le)
        linarith
    have hsec_le := crrSecantEval_mono_endpoints (convexOn_crrStepCallValue K hdt hrσ₂ (m + 1))
      (mul_pos hS (binomDown_pos σ₂ dt))
      (mul_le_mul_of_nonneg_left (binomDown_anti_vol hσ₁₂.le) hS.le)
      (mul_lt_mul_of_pos_left hdR₁ hS) (mul_lt_mul_of_pos_left hRu₁ hS)
      (mul_le_mul_of_nonneg_left (binomUp_mono_vol hσ₁₂.le) hS.le)
    change crrStepCallValue r dt K σ₁ (m + 2) S < crrStepCallValue r dt K σ₂ (m + 2) S
    rw [crrStepCallValue_succ, crrStepCallValue_succ_eq_secant hσ₂ hdt hS (m + 1)]
    exact (mul_lt_mul_of_pos_left hchild (inv_pos.mpr hR_pos)).trans_le
      ((crrStep_weighted_eq_secant _ hσ₁ hdt hS).trans_le
        (mul_le_mul_of_nonneg_left hsec_le (inv_nonneg.mpr hR_pos.le)))

/-- Strict increase of `crrBinomCallPrice` from `σ₁` to `σ₂` whenever `|r| * √(T / N) < σ₁ < σ₂`
and `K` lies strictly between the lowest and highest terminal stock prices at `σ₁`. -/
theorem crrBinomCallPrice_lt_of_lt {N : ℕ} (hN : 1 ≤ N)
    {S₀ K r T σ₁ σ₂ : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T)
    (hrσ₁ : |r| * √(T / N) < σ₁) (hσ₁₂ : σ₁ < σ₂)
    (hlow : S₀ * binomDown σ₁ (T / N) ^ N < K) (hhigh : K < S₀ * binomUp σ₁ (T / N) ^ N) :
    crrBinomCallPrice N S₀ K r T σ₁ < crrBinomCallPrice N S₀ K r T σ₂ := by
  have hrσ₂ : |r| * √(T / N) < σ₂ := lt_trans hrσ₁ hσ₁₂
  have hdt : 0 < T / N := div_pos hT (Nat.cast_pos.mpr hN)
  have hσ₁ : 0 < σ₁ := lt_of_le_of_lt (mul_nonneg (abs_nonneg r) (Real.sqrt_nonneg _)) hrσ₁
  have hσ₂ : 0 < σ₂ := lt_trans hσ₁ hσ₁₂
  obtain ⟨hdR₁, hRu₁⟩ := binomDown_lt_grossRate_lt_binomUp hrσ₁ hdt
  obtain ⟨j₀, hj₀, hlo_j₀, hhi_j₀⟩ := exists_node_straddling_strike hlow hhigh
  set S_j₀ := S₀ * binomUp σ₁ (T / N) ^ j₀ * binomDown σ₁ (T / N) ^ (N - 1 - j₀)
  have hS_j₀ : 0 < S_j₀ := by
    dsimp only [S_j₀]; have := binomUp_pos σ₁ (T / N); have := binomDown_pos σ₁ (T / N); positivity
  have hbase : crrStepCallValue r (T / N) K σ₁ 1 S_j₀ <
      crrStepCallValue r (T / N) K σ₂ 1 S_j₀ := by
    rw [crrStepCallValue_succ_eq_secant hσ₁ hdt hS_j₀ 0,
      crrStepCallValue_succ_eq_secant hσ₂ hdt hS_j₀ 0]
    exact mul_lt_mul_of_pos_left (crrSecantEval_callPayoff_strict K
      (mul_pos hS_j₀ (binomDown_pos σ₂ (T / N)))
      (mul_lt_mul_of_pos_left (binomDown_strictAnti_vol hdt hσ₁₂) hS_j₀)
      (mul_lt_mul_of_pos_left hdR₁ hS_j₀) (mul_lt_mul_of_pos_left hRu₁ hS_j₀)
      (mul_lt_mul_of_pos_left (binomUp_strictMono_vol hdt hσ₁₂) hS_j₀)
      hlo_j₀ hhi_j₀) (inv_pos.mpr (binomGrossRate_pos r (T / N)))
  have hprop := crrStepCallValue_strict_backprop hS₀ hdt hrσ₁ hσ₁₂ hj₀ hbase (N - 1) le_rfl
  rw [Nat.sub_add_cancel hN, Nat.sub_self, Nat.min_zero, pow_zero, mul_one,
    Nat.sub_zero, pow_zero, mul_one] at hprop
  rw [← crrStepCallValue_eq_crrBinomCallPrice hN hT hrσ₁,
    ← crrStepCallValue_eq_crrBinomCallPrice hN hT hrσ₂]
  exact hprop

/-- **Strict volatility monotonicity on the open strike-straddling ray**: for `1 ≤ N`, `0 < S₀`,
`0 < K`, `0 < T`, and any `r : ℝ`, `crrBinomCallPrice N S₀ K r T` is strictly monotone on the set
of volatilities `σ > |r| * √(T / N)` whose terminal support `(S₀ * d(σ)^N, S₀ * u(σ)^N)`
contains `K`. -/
theorem strictMonoOn_crrBinomCallPrice_vol {N : ℕ} (hN : 1 ≤ N)
    {S₀ K T : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T) (r : ℝ) :
    StrictMonoOn (fun σ ↦ crrBinomCallPrice N S₀ K r T σ)
      {σ ∈ Set.Ioi (|r| * √(T / N)) |
        S₀ * binomDown σ (T / N) ^ N < K ∧ K < S₀ * binomUp σ (T / N) ^ N} :=
  fun _ hσ₁ _ _ hσ₁₂ ↦ crrBinomCallPrice_lt_of_lt hN hS₀ hT hσ₁.1 hσ₁₂ hσ₁.2.1 hσ₁.2.2

/-- **Strict volatility monotonicity on the full no-arbitrage domain `(|r| * √(T / N), ∞)`**:
whenever `K` already lies strictly inside the terminal binomial support at the threshold
`σ₀ = |r| * √(T / N)` (which holds automatically when `S₀ = K` and `r ≠ 0`),
`crrBinomCallPrice N S₀ K r T` is strictly monotone on all of `Set.Ioi (|r| * √(T / N))`. -/
theorem strictMonoOn_crrBinomCallPrice_vol_of_threshold_support {N : ℕ} (hN : 1 ≤ N)
    {S₀ K T : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T) (r : ℝ)
    (hlow : S₀ * binomDown (|r| * √(T / N)) (T / N) ^ N < K)
    (hhigh : K < S₀ * binomUp (|r| * √(T / N)) (T / N) ^ N) :
    StrictMonoOn (fun σ ↦ crrBinomCallPrice N S₀ K r T σ) (Set.Ioi (|r| * √(T / N))) := by
  intro σ₁ hσ₁ σ₂ _ hσ₁₂
  change |r| * √(T / N) < σ₁ at hσ₁
  have hdt : 0 < T / N := div_pos hT (Nat.cast_pos.mpr hN)
  exact crrBinomCallPrice_lt_of_lt hN hS₀ hT hσ₁ hσ₁₂
    (lt_trans (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (binomDown_strictAnti_vol hdt hσ₁) (binomDown_pos _ _).le (by omega)) hS₀)
      hlow)
    (lt_trans hhigh (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (binomUp_strictMono_vol hdt hσ₁) (binomUp_pos _ _).le (by omega)) hS₀))

end CrrVolatilityMonotonicity

/-! ### 3. Boundary Volatility Limits and General-Rate Implied Volatility -/

section CrrVolatilityLimitsAndImpliedVol

private lemma binomGrossRate_pow_inv_eq_exp {N : ℕ} (hN : 1 ≤ N) (r T : ℝ) :
    (binomGrossRate r (T / N) ^ N)⁻¹ = Real.exp (-r * T) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [binomGrossRate_apply, ← Real.exp_nat_mul, ← Real.exp_neg]
  congr 1
  field_simp [hN0]

private lemma binomSum_pow_eq (N : ℕ) (a b : ℝ) :
    ∑ j ∈ range (N + 1), (N.choose j : ℝ) * a ^ j * b ^ (N - j) = (a + b) ^ N := by
  rw [add_pow]
  refine sum_congr rfl fun j _ ↦ by ring

private lemma tendsto_finset_sum_nhds {ι : Type*} {α : Type*} {l : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (a : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (hf i (mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

private lemma continuousOn_finset_sum_set {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (t : Set ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (hf i (mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

private lemma crr_expected_terminal_spot {N : ℕ} (S₀ r dt σ : ℝ)
    (hdt : 0 < dt) (hσ : 0 < σ) :
    ∑ j ∈ range (N + 1), (N.choose j : ℝ) * crrUpProb r σ dt ^ j *
      (1 - crrUpProb r σ dt) ^ (N - j) * (S₀ * binomUp σ dt ^ j * binomDown σ dt ^ (N - j)) =
    S₀ * binomGrossRate r dt ^ N := by
  have hR_pos : 0 < binomGrossRate r dt := binomGrossRate_pos r dt
  have hrew :
      ∑ j ∈ range (N + 1), (N.choose j : ℝ) * crrUpProb r σ dt ^ j *
        (1 - crrUpProb r σ dt) ^ (N - j) *
          (S₀ * binomUp σ dt ^ j * binomDown σ dt ^ (N - j)) =
      S₀ * ∑ j ∈ range (N + 1), (N.choose j : ℝ) *
        (crrUpProb r σ dt * binomUp σ dt) ^ j *
          ((1 - crrUpProb r σ dt) * binomDown σ dt) ^ (N - j) := by
    rw [mul_sum]; refine sum_congr rfl fun j _ ↦ by rw [mul_pow, mul_pow]; ring
  rw [hrew, binomSum_pow_eq]
  have hmart := crrUpProb_martingale (r := r) hσ hdt
  have hstep : crrUpProb r σ dt * binomUp σ dt + (1 - crrUpProb r σ dt) * binomDown σ dt =
      binomGrossRate r dt := by
    rw [inv_mul_eq_iff_eq_mul₀ hR_pos.ne', mul_one] at hmart; exact hmart
  rw [hstep]

/-- Upper no-arbitrage bound `crrBinomCallPrice N S₀ K r T σ ≤ S₀` for `1 ≤ N`, `0 < S₀`,
`0 < K`, `0 < T`, and `|r| * √(T / N) < σ`. -/
theorem crrBinomCallPrice_le_spot {N : ℕ} (hN : 1 ≤ N)
    {S₀ K r T σ : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) (hT : 0 < T)
    (hrσ : |r| * √(T / N) < σ) :
    crrBinomCallPrice N S₀ K r T σ ≤ S₀ := by
  have hdt : 0 < T / N := div_pos hT (Nat.cast_pos.mpr hN)
  have hσ : 0 < σ := lt_of_le_of_lt (mul_nonneg (abs_nonneg r) (Real.sqrt_nonneg _)) hrσ
  obtain ⟨hq0, hq1⟩ := crrUpProb_mem_Ioo hrσ hdt
  have hR_pos : 0 < binomGrossRate r (T / N) := binomGrossRate_pos r (T / N)
  rw [crrBinomCallPrice_eq_latticeBackwardPrice hN hT hrσ, latticeBackwardPrice_zero_eq_sum]
  set R := binomGrossRate r (T / N)
  have hsum_le :
      ∑ j ∈ range (N + 1), (N.choose j : ℝ) * crrUpProb r σ (T / N) ^ j *
        (1 - crrUpProb r σ (T / N)) ^ (N - j) *
          ProbabilityTheory.callPayoff K
            (S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j)) ≤
      ∑ j ∈ range (N + 1), (N.choose j : ℝ) * crrUpProb r σ (T / N) ^ j *
        (1 - crrUpProb r σ (T / N)) ^ (N - j) *
          (S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j)) := by
    refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le _))
        (pow_nonneg (sub_nonneg.mpr hq1.le) _))
    rw [ProbabilityTheory.callPayoff_apply]
    have hstk : 0 ≤ S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j) := by
      have := binomUp_pos σ (T / N); have := binomDown_pos σ (T / N); positivity
    exact max_le (by linarith) hstk
  calc (R ^ N)⁻¹ * ∑ j ∈ range (N + 1), (N.choose j : ℝ) * crrUpProb r σ (T / N) ^ j *
        (1 - crrUpProb r σ (T / N)) ^ (N - j) *
          ProbabilityTheory.callPayoff K
            (S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j))
      ≤ (R ^ N)⁻¹ * (S₀ * R ^ N) :=
        mul_le_mul_of_nonneg_left
          (hsum_le.trans_eq (crr_expected_terminal_spot S₀ r (T / N) σ hdt hσ))
          (inv_nonneg.mpr (pow_nonneg hR_pos.le N))
    _ = S₀ := by have hRN0 : R ^ N ≠ 0 := (pow_pos hR_pos N).ne'; field_simp [hRN0]

/-- Lower no-arbitrage bound `max (S₀ - K * Real.exp (-r * T)) 0 ≤ crrBinomCallPrice N S₀ K r T σ`
for `1 ≤ N`, `0 < T`, and `|r| * √(T / N) < σ`. -/
theorem crrBinomCallPrice_ge_intrinsic {N : ℕ} (hN : 1 ≤ N)
    {S₀ K r T σ : ℝ} (hT : 0 < T) (hrσ : |r| * √(T / N) < σ) :
    max (S₀ - K * Real.exp (-r * T)) 0 ≤ crrBinomCallPrice N S₀ K r T σ := by
  have hdt : 0 < T / N := div_pos hT (Nat.cast_pos.mpr hN)
  have hσ : 0 < σ := lt_of_le_of_lt (mul_nonneg (abs_nonneg r) (Real.sqrt_nonneg _)) hrσ
  obtain ⟨hq0, hq1⟩ := crrUpProb_mem_Ioo hrσ hdt
  have hR_pos : 0 < binomGrossRate r (T / N) := binomGrossRate_pos r (T / N)
  have hRN0 : binomGrossRate r (T / N) ^ N ≠ 0 := (pow_pos hR_pos N).ne'
  rw [crrBinomCallPrice_eq_latticeBackwardPrice hN hT hrσ, latticeBackwardPrice_zero_eq_sum]
  set R := binomGrossRate r (T / N)
  set u := binomUp σ (T / N)
  set d := binomDown σ (T / N)
  set q := crrUpProb r σ (T / N)
  have hwt_nonneg : ∀ j, 0 ≤ (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j) := fun j ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le _))
      (pow_nonneg (sub_nonneg.mpr hq1.le) _)
  refine max_le ?_ ?_
  · have hsum_ge : S₀ * R ^ N - K ≤
        ∑ j ∈ range (N + 1), (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j) *
          ProbabilityTheory.callPayoff K (S₀ * u ^ j * d ^ (N - j)) := by
      have h1 : ∑ j ∈ range (N + 1), (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j) *
            (S₀ * u ^ j * d ^ (N - j) - K) ≤
          ∑ j ∈ range (N + 1), (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j) *
            ProbabilityTheory.callPayoff K (S₀ * u ^ j * d ^ (N - j)) := by
        refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hwt_nonneg j)
        rw [ProbabilityTheory.callPayoff_apply]; exact le_max_left _ _
      have h2 : ∑ j ∈ range (N + 1), (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j) *
            (S₀ * u ^ j * d ^ (N - j) - K) = S₀ * R ^ N - K := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
        rw [crr_expected_terminal_spot S₀ r (T / N) σ hdt hσ, binomSum_pow_eq,
          add_sub_cancel, one_pow, one_mul]
      exact h2 ▸ h1
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (pow_nonneg hR_pos.le N))
    have heq : (R ^ N)⁻¹ * (S₀ * R ^ N - K) = S₀ - K * Real.exp (-r * T) := by
      rw [mul_sub, mul_comm (R ^ N)⁻¹ K, ← binomGrossRate_pow_inv_eq_exp hN r T]
      congr 1; field_simp [hRN0]
    rwa [heq] at hmul
  · exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hR_pos.le N))
      (sum_nonneg fun j _ ↦ mul_nonneg (hwt_nonneg j) (ProbabilityTheory.callPayoff_nonneg _ _))

/-- **High-volatility limit of `crrBinomCallPrice`**: for `1 ≤ N`, `0 < S₀`, `0 < K`, `0 < T`,
and any `r : ℝ`, `crrBinomCallPrice N S₀ K r T σ → S₀` as `σ → +∞`. -/
theorem tendsto_crrBinomCallPrice_vol_atTop {N : ℕ} (hN : 1 ≤ N)
    {S₀ K T : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) (hT : 0 < T) (r : ℝ) :
    Tendsto (fun σ ↦ crrBinomCallPrice N S₀ K r T σ) atTop (nhds S₀) := by
  have hdt : 0 < T / N := div_pos hT (Nat.cast_pos.mpr hN)
  have hsq : 0 < √(T / N) := Real.sqrt_pos.mpr hdt
  set R := binomGrossRate r (T / N)
  have hR_pos : 0 < R := binomGrossRate_pos r (T / N)
  have hRN0 : R ^ N ≠ 0 := (pow_pos hR_pos N).ne'
  have hu_top : Tendsto (fun σ ↦ binomUp σ (T / N)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hsq)
  have hd_zero : Tendsto (fun σ ↦ binomDown σ (T / N)) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp hu_top).congr fun σ ↦ (binomDown_eq_inv_binomUp σ (T / N)).symm
  have hq_zero : Tendsto (fun σ ↦ crrUpProb r σ (T / N)) atTop (nhds 0) := by
    have hden : Tendsto (fun σ ↦ binomUp σ (T / N) - binomDown σ (T / N)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-1) hu_top)
      filter_upwards [hd_zero.eventually (gt_mem_nhds zero_lt_one)] with σ hσ; linarith
    exact ((by simpa using tendsto_const_nhds.sub hd_zero :
      Tendsto (fun σ ↦ R - binomDown σ (T / N)) atTop (nhds R)).div_atTop hden).congr fun σ ↦ by
      rw [crrUpProb_apply, ProbabilityTheory.crrRiskNeutralProb_def]
  have hqu_R : Tendsto (fun σ ↦ crrUpProb r σ (T / N) * binomUp σ (T / N)) atTop (nhds R) := by
    have hnum : Tendsto (fun σ ↦ R - binomDown σ (T / N)) atTop (nhds R) := by
      simpa using tendsto_const_nhds.sub hd_zero
    have hden :
        Tendsto (fun σ ↦ 1 - binomDown σ (T / N) * (binomUp σ (T / N))⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (hd_zero.mul (tendsto_inv_atTop_zero.comp hu_top))
    have hdiv : Tendsto (fun σ ↦ (R - binomDown σ (T / N)) /
        (1 - binomDown σ (T / N) * (binomUp σ (T / N))⁻¹)) atTop (nhds R) := by
      have h := Tendsto.div hnum hden one_ne_zero; rwa [div_one] at h
    refine hdiv.congr' ?_
    filter_upwards [hu_top.eventually_gt_atTop 1] with σ huσ
    have hu0 : binomUp σ (T / N) ≠ 0 := (lt_trans zero_lt_one huσ).ne'
    have hud0 : binomUp σ (T / N) - binomDown σ (T / N) ≠ 0 := by
      rw [binomDown_eq_inv_binomUp]; have := inv_lt_one_of_one_lt₀ huσ; linarith
    have hden0 : 1 - binomDown σ (T / N) * (binomUp σ (T / N))⁻¹ ≠ 0 := by
      rw [binomDown_eq_inv_binomUp]
      have hpos : (binomUp σ (T / N))⁻¹ * (binomUp σ (T / N))⁻¹ < 1 * 1 :=
        mul_lt_mul'' (inv_lt_one_of_one_lt₀ huσ) (inv_lt_one_of_one_lt₀ huσ)
          (inv_nonneg.mpr (lt_trans zero_lt_one huσ).le)
          (inv_nonneg.mpr (lt_trans zero_lt_one huσ).le)
      linarith
    rw [crrUpProb_apply, ProbabilityTheory.crrRiskNeutralProb_def]
    dsimp only [R]; field_simp [hu0, hud0, hden0]
  have hlow_lim :
      Tendsto (fun σ ↦ (R ^ N)⁻¹ *
        (S₀ * (crrUpProb r σ (T / N) * binomUp σ (T / N)) ^ N -
          K * crrUpProb r σ (T / N) ^ N)) atTop (nhds S₀) := by
    have h2 : Tendsto (fun σ ↦ crrUpProb r σ (T / N) ^ N) atTop (nhds 0) := by
      simpa only [zero_pow (by omega : N ≠ 0)] using hq_zero.pow N
    have h3 := (((hqu_R.pow N).const_mul S₀).sub (h2.const_mul K)).const_mul (R ^ N)⁻¹
    have hval : (R ^ N)⁻¹ * (S₀ * R ^ N - K * 0) = S₀ := by field_simp [hRN0]; ring
    rwa [hval] at h3
  have huN_top : Tendsto (fun σ ↦ S₀ * binomUp σ (T / N) ^ N) atTop atTop :=
    ((tendsto_pow_atTop (by omega : N ≠ 0)).comp hu_top).const_mul_atTop hS₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (|r| * √(T / N)),
      huN_top.eventually_ge_atTop K] with σ hrσ hK_le
    obtain ⟨hq0, hq1⟩ := crrUpProb_mem_Ioo hrσ hdt
    rw [crrBinomCallPrice_eq_latticeBackwardPrice hN hT hrσ, latticeBackwardPrice_zero_eq_sum,
      sum_range_succ]
    have hnonneg : 0 ≤ ∑ j ∈ range N, (N.choose j : ℝ) * crrUpProb r σ (T / N) ^ j *
          (1 - crrUpProb r σ (T / N)) ^ (N - j) *
            ProbabilityTheory.callPayoff K
              (S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j)) :=
      sum_nonneg fun j _ ↦ mul_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le _))
          (pow_nonneg (sub_nonneg.mpr hq1.le) _))
        (ProbabilityTheory.callPayoff_nonneg _ _)
    have htop_term : (N.choose N : ℝ) * crrUpProb r σ (T / N) ^ N *
          (1 - crrUpProb r σ (T / N)) ^ (N - N) *
            ProbabilityTheory.callPayoff K
              (S₀ * binomUp σ (T / N) ^ N * binomDown σ (T / N) ^ (N - N)) =
        S₀ * (crrUpProb r σ (T / N) * binomUp σ (T / N)) ^ N -
          K * crrUpProb r σ (T / N) ^ N := by
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
      rw [ProbabilityTheory.callPayoff_of_ge hK_le, mul_pow]; ring
    rw [htop_term]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (pow_nonneg hR_pos.le N))
  · filter_upwards [eventually_gt_atTop (|r| * √(T / N))] with σ hrσ
    exact crrBinomCallPrice_le_spot hN hS₀ hK hT hrσ

private lemma tendsto_crr_binom_sum {l : Filter ℝ} (N : ℕ) (S₀ K r dt q₀ u₀ d₀ : ℝ)
    (hq : Tendsto (fun σ ↦ crrUpProb r σ dt) l (nhds q₀))
    (hu : Tendsto (fun σ ↦ binomUp σ dt) l (nhds u₀))
    (hd : Tendsto (fun σ ↦ binomDown σ dt) l (nhds d₀)) :
    Tendsto (fun σ ↦ ∑ j ∈ range (N + 1),
        (N.choose j : ℝ) * crrUpProb r σ dt ^ j * (1 - crrUpProb r σ dt) ^ (N - j) *
          ProbabilityTheory.callPayoff K (S₀ * binomUp σ dt ^ j * binomDown σ dt ^ (N - j)))
      l (nhds (∑ j ∈ range (N + 1),
        (N.choose j : ℝ) * q₀ ^ j * (1 - q₀) ^ (N - j) *
          max (S₀ * u₀ ^ j * d₀ ^ (N - j) - K) 0)) := by
  refine tendsto_finset_sum_nhds _ _ _ fun j _ ↦ ?_
  have hpay : Tendsto (fun σ ↦ ProbabilityTheory.callPayoff K
        (S₀ * binomUp σ dt ^ j * binomDown σ dt ^ (N - j)))
      l (nhds (max (S₀ * u₀ ^ j * d₀ ^ (N - j) - K) 0)) := by
    rw [ProbabilityTheory.callPayoff_def]
    exact (((((hu.pow j).const_mul S₀).mul (hd.pow (N - j))).sub
      (tendsto_const_nhds (x := K))).max tendsto_const_nhds)
  exact ((((hq.pow j).const_mul (N.choose j : ℝ)).mul
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hq).pow (N - j))).mul hpay)

/-- **Lower-threshold volatility limit of `crrBinomCallPrice`**: for `1 ≤ N`, `0 < S₀`, `0 < K`,
`0 < T`, and any `r : ℝ`, as `σ → (|r| * √(T / N))⁺`, `crrBinomCallPrice N S₀ K r T σ` converges
to the discounted intrinsic value `max (S₀ - K * Real.exp (-r * T)) 0`. -/
theorem tendsto_crrBinomCallPrice_vol_nhdsWithin_threshold {N : ℕ} (hN : 1 ≤ N)
    {S₀ K T : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T) (r : ℝ) :
    Tendsto (fun σ ↦ crrBinomCallPrice N S₀ K r T σ)
      (nhdsWithin (|r| * √(T / N)) (Set.Ioi (|r| * √(T / N))))
      (nhds (max (S₀ - K * Real.exp (-r * T)) 0)) := by
  have hdt : 0 < T / N := div_pos hT (Nat.cast_pos.mpr hN)
  have hsq : 0 < √(T / N) := Real.sqrt_pos.mpr hdt
  set σ₀ := |r| * √(T / N)
  set R := binomGrossRate r (T / N)
  have hR_pos : 0 < R := binomGrossRate_pos r (T / N)
  have hRN0 : R ^ N ≠ 0 := (pow_pos hR_pos N).ne'
  have hu_lim : Tendsto (fun σ ↦ binomUp σ (T / N)) (nhdsWithin σ₀ (Set.Ioi σ₀))
      (nhds (binomUp σ₀ (T / N))) :=
    (by simp only [binomUp_apply]; fun_prop :
      Continuous fun σ ↦ binomUp σ (T / N)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hd_lim : Tendsto (fun σ ↦ binomDown σ (T / N)) (nhdsWithin σ₀ (Set.Ioi σ₀))
      (nhds (binomDown σ₀ (T / N))) :=
    (by simp only [binomDown_apply]; fun_prop :
      Continuous fun σ ↦ binomDown σ (T / N)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hdisc_max : (R ^ N)⁻¹ * max (S₀ * R ^ N - K) 0 = max (S₀ - K * Real.exp (-r * T)) 0 := by
    have hinv_nonneg : 0 ≤ (R ^ N)⁻¹ := inv_nonneg.mpr (pow_nonneg hR_pos.le N)
    have hprod_eq : (R ^ N)⁻¹ * (S₀ * R ^ N - K) = S₀ - K * Real.exp (-r * T) := by
      rw [mul_sub, mul_comm (R ^ N)⁻¹ K, ← binomGrossRate_pow_inv_eq_exp hN r T]
      congr 1; field_simp [hRN0]
    rcases le_total (S₀ * R ^ N) K with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), mul_zero,
        max_eq_right (hprod_eq ▸ mul_nonpos_of_nonneg_of_nonpos hinv_nonneg (sub_nonpos.mpr h))]
    · rw [max_eq_left (sub_nonneg.mpr h), hprod_eq,
        max_eq_left (hprod_eq ▸ mul_nonneg hinv_nonneg (sub_nonneg.mpr h))]
  have hcongr_ev : ∀ᶠ σ in nhdsWithin σ₀ (Set.Ioi σ₀),
      crrBinomCallPrice N S₀ K r T σ =
        (R ^ N)⁻¹ * ∑ j ∈ range (N + 1),
          (N.choose j : ℝ) * crrUpProb r σ (T / N) ^ j * (1 - crrUpProb r σ (T / N)) ^ (N - j) *
            ProbabilityTheory.callPayoff K
              (S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j)) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [crrBinomCallPrice_eq_latticeBackwardPrice hN hT hσ, latticeBackwardPrice_zero_eq_sum]
  rw [tendsto_congr' hcongr_ev, ← hdisc_max]
  have hq_of_lim : ∀ {l : Filter ℝ} {u₀ d₀ : ℝ},
      Tendsto (fun σ ↦ binomUp σ (T / N)) l (nhds u₀) →
      Tendsto (fun σ ↦ binomDown σ (T / N)) l (nhds d₀) → u₀ - d₀ ≠ 0 →
      Tendsto (fun σ ↦ crrUpProb r σ (T / N)) l (nhds ((R - d₀) / (u₀ - d₀))) := by
    intro l u₀ d₀ hu hd hud
    exact ((tendsto_const_nhds.sub hd).div (hu.sub hd) hud).congr fun σ ↦ by
      rw [Pi.div_apply, crrUpProb_apply, ProbabilityTheory.crrRiskNeutralProb_def]
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hσ₀_pos : 0 < σ₀ := mul_pos (abs_pos.mpr hr_neg.ne) hsq
    have hd₀_eq : binomDown σ₀ (T / N) = R := by
      dsimp only [σ₀, R]; rw [binomDown_apply, binomGrossRate_apply, abs_of_neg hr_neg]
      congr 1; calc -(-r * √(T / N)) * √(T / N) = r * (√(T / N) * √(T / N)) := by ring
        _ = r * (T / N) := by rw [Real.mul_self_sqrt hdt.le]
    have hud₀_ne : binomUp σ₀ (T / N) - binomDown σ₀ (T / N) ≠ 0 :=
      (sub_pos.mpr (binomDown_lt_binomUp hσ₀_pos hdt)).ne'
    have hq_lim : Tendsto (fun σ ↦ crrUpProb r σ (T / N))
        (nhdsWithin σ₀ (Set.Ioi σ₀)) (nhds 0) := by
      have h := hq_of_lim hu_lim hd_lim hud₀_ne
      rwa [hd₀_eq, sub_self, zero_div] at h
    have hsum_val :
        ∑ j ∈ range (N + 1), (N.choose j : ℝ) * (0 : ℝ) ^ j * (1 - 0) ^ (N - j) *
          max (S₀ * binomUp σ₀ (T / N) ^ j * R ^ (N - j) - K) 0 = max (S₀ * R ^ N - K) 0 := by
      rw [sum_range_succ']
      have htail : ∑ j ∈ range N, (N.choose (j + 1) : ℝ) * (0 : ℝ) ^ (j + 1) *
          (1 - 0) ^ (N - (j + 1)) *
            max (S₀ * binomUp σ₀ (T / N) ^ (j + 1) * R ^ (N - (j + 1)) - K) 0 = 0 :=
        sum_eq_zero fun j _ ↦ by simp [zero_pow (Nat.succ_ne_zero j)]
      rw [htail, zero_add]; simp
    exact (hsum_val ▸ tendsto_crr_binom_sum N S₀ K r (T / N) 0 (binomUp σ₀ (T / N)) R
      hq_lim hu_lim (hd₀_eq ▸ hd_lim)).const_mul (R ^ N)⁻¹
  · have hσ₀_eq : σ₀ = 0 := by simp [σ₀]
    have hR_eq : R = 1 := by simp [R, binomGrossRate_apply]
    have hu₀_eq : binomUp σ₀ (T / N) = 1 := by simp [σ₀, binomUp_apply]
    have hd₀_eq : binomDown σ₀ (T / N) = 1 := by simp [σ₀, binomDown_apply]
    have hq_lim : Tendsto (fun σ ↦ crrUpProb 0 σ (T / N))
        (nhdsWithin σ₀ (Set.Ioi σ₀)) (nhds (1 / 2)) := by
      have hden : Tendsto (fun σ ↦ binomUp σ (T / N) + 1)
          (nhdsWithin σ₀ (Set.Ioi σ₀)) (nhds 2) := by
        have h := hu_lim.add (tendsto_const_nhds (x := (1 : ℝ)))
        rw [hu₀_eq] at h; norm_num at h ⊢; exact h
      refine ((Tendsto.div (tendsto_const_nhds (x := (1 : ℝ))) hden two_ne_zero).congr
        fun σ ↦ Pi.div_apply _ _ σ).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      rw [hσ₀_eq] at hσ; change 0 < σ at hσ
      have hu1 : 1 < binomUp σ (T / N) := by
        rw [binomUp_apply, Real.one_lt_exp_iff]; exact mul_pos hσ hsq
      have hu0 : binomUp σ (T / N) ≠ 0 := (lt_trans zero_lt_one hu1).ne'
      have hu_sub : binomUp σ (T / N) - 1 ≠ 0 := sub_ne_zero.mpr hu1.ne'
      have hu2 : binomUp σ (T / N) ^ 2 - 1 ≠ 0 := by nlinarith
      rw [crrUpProb_apply, show binomGrossRate 0 (T / N) = 1 by simp [binomGrossRate_apply],
        binomDown_eq_inv_binomUp, ProbabilityTheory.crrRiskNeutralProb_def]
      field_simp [hu0, hu_sub, hu2]; ring
    have hsum_val :
        ∑ j ∈ range (N + 1), (N.choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2) ^ (N - j) *
          max (S₀ * (1 : ℝ) ^ j * (1 : ℝ) ^ (N - j) - K) 0 = max (S₀ * R ^ N - K) 0 := by
      simp only [one_pow, mul_one, hR_eq]; rw [← sum_mul, binomSum_pow_eq]; norm_num
    exact (hsum_val ▸ tendsto_crr_binom_sum N S₀ K 0 (T / N) (1 / 2) 1 1
      hq_lim (hu₀_eq ▸ hu_lim) (hd₀_eq ▸ hd_lim)).const_mul (R ^ N)⁻¹
  · have hσ₀_pos : 0 < σ₀ := mul_pos (abs_pos.mpr hr_pos.ne') hsq
    have hu₀_eq : binomUp σ₀ (T / N) = R := by
      dsimp only [σ₀, R]; rw [binomUp_apply, binomGrossRate_apply, abs_of_pos hr_pos]
      congr 1; calc r * √(T / N) * √(T / N) = r * (√(T / N) * √(T / N)) := by ring
        _ = r * (T / N) := by rw [Real.mul_self_sqrt hdt.le]
    have hud₀_ne : binomUp σ₀ (T / N) - binomDown σ₀ (T / N) ≠ 0 :=
      (sub_pos.mpr (binomDown_lt_binomUp hσ₀_pos hdt)).ne'
    have hq_lim : Tendsto (fun σ ↦ crrUpProb r σ (T / N))
        (nhdsWithin σ₀ (Set.Ioi σ₀)) (nhds 1) := by
      have h := hq_of_lim hu_lim hd_lim hud₀_ne
      rwa [hu₀_eq, div_self (hu₀_eq ▸ hud₀_ne)] at h
    have hsum_val :
        ∑ j ∈ range (N + 1), (N.choose j : ℝ) * (1 : ℝ) ^ j * (1 - 1) ^ (N - j) *
          max (S₀ * R ^ j * binomDown σ₀ (T / N) ^ (N - j) - K) 0 = max (S₀ * R ^ N - K) 0 := by
      rw [sum_range_succ]
      have hinit : ∑ j ∈ range N, (N.choose j : ℝ) * (1 : ℝ) ^ j * (1 - 1) ^ (N - j) *
          max (S₀ * R ^ j * binomDown σ₀ (T / N) ^ (N - j) - K) 0 = 0 :=
        sum_eq_zero fun j hj ↦ by
          have hjN : j < N := mem_range.mp hj
          simp [sub_self, zero_pow (by omega : N - j ≠ 0)]
      rw [hinit, zero_add]; simp
    exact (hsum_val ▸ tendsto_crr_binom_sum N S₀ K r (T / N) 1 R (binomDown σ₀ (T / N))
      hq_lim (hu₀_eq ▸ hu_lim) hd_lim).const_mul (R ^ N)⁻¹

private lemma continuousOn_crrBinomCallPrice_vol {N : ℕ} (hN : 1 ≤ N)
    {S₀ K T : ℝ} (hT : 0 < T) (r : ℝ) :
    ContinuousOn (fun σ ↦ crrBinomCallPrice N S₀ K r T σ) (Set.Ioi (|r| * √(T / N))) := by
  have hdt : 0 < T / N := div_pos hT (Nat.cast_pos.mpr hN)
  have hu_cont : Continuous (fun σ ↦ binomUp σ (T / N)) := by
    simp only [binomUp_apply]; fun_prop
  have hd_cont : Continuous (fun σ ↦ binomDown σ (T / N)) := by
    simp only [binomDown_apply]; fun_prop
  have hsum_cont : ContinuousOn (fun σ ↦ (binomGrossRate r (T / N) ^ N)⁻¹ *
        ∑ j ∈ range (N + 1), (N.choose j : ℝ) * crrUpProb r σ (T / N) ^ j *
          (1 - crrUpProb r σ (T / N)) ^ (N - j) *
            ProbabilityTheory.callPayoff K
              (S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j)))
      (Set.Ioi (|r| * √(T / N))) := by
    refine ContinuousOn.mul continuousOn_const (continuousOn_finset_sum_set _ _ _ fun j _ ↦ ?_)
    have hq_cont : ContinuousOn (fun σ ↦ crrUpProb r σ (T / N)) (Set.Ioi (|r| * √(T / N))) := by
      intro σ hσ; change |r| * √(T / N) < σ at hσ
      have hσ_pos : 0 < σ := lt_of_le_of_lt (mul_nonneg (abs_nonneg r) (Real.sqrt_nonneg _)) hσ
      have hud : binomUp σ (T / N) - binomDown σ (T / N) ≠ 0 :=
        sub_ne_zero.mpr (binomDown_lt_binomUp hσ_pos hdt).ne'
      have hdiv : ContinuousWithinAt (fun σ' ↦ (binomGrossRate r (T / N) - binomDown σ' (T / N)) /
            (binomUp σ' (T / N) - binomDown σ' (T / N))) (Set.Ioi (|r| * √(T / N))) σ :=
        ((continuous_const (y := binomGrossRate r (T / N))).sub hd_cont).continuousWithinAt.div
          (hu_cont.sub hd_cont).continuousWithinAt hud
      simpa [crrUpProb_apply, ProbabilityTheory.crrRiskNeutralProb_def] using hdiv
    have hpay_cont : Continuous (fun σ ↦ ProbabilityTheory.callPayoff K
        (S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j))) := by
      rw [ProbabilityTheory.callPayoff_def]
      exact (((hu_cont.pow j).const_mul S₀).mul (hd_cont.pow (N - j))).sub continuous_const |>.max
        continuous_const
    exact (((hq_cont.pow j).const_mul (N.choose j : ℝ)).mul
      ((continuousOn_const.sub hq_cont).pow (N - j))).mul hpay_cont.continuousOn
  refine hsum_cont.congr fun σ hσ ↦ ?_
  rw [crrBinomCallPrice_eq_latticeBackwardPrice hN hT hσ, latticeBackwardPrice_zero_eq_sum]

private lemma crrBinomCallPrice_eq_zero_of_up_pow_le {N : ℕ} (hN : 1 ≤ N)
    {S₀ K r T σ : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T) (hrσ : |r| * √(T / N) < σ)
    (hhigh : S₀ * binomUp σ (T / N) ^ N ≤ K) :
    crrBinomCallPrice N S₀ K r T σ = 0 := by
  have hdt : 0 < T / N := div_pos hT (Nat.cast_pos.mpr hN)
  have hσ : 0 < σ := lt_of_le_of_lt (mul_nonneg (abs_nonneg r) (Real.sqrt_nonneg _)) hrσ
  have hdu : binomDown σ (T / N) ≤ binomUp σ (T / N) := (binomDown_lt_binomUp hσ hdt).le
  rw [crrBinomCallPrice_eq_latticeBackwardPrice hN hT hrσ, latticeBackwardPrice_zero_eq_sum]
  have hsum0 : ∑ j ∈ range (N + 1), (N.choose j : ℝ) * crrUpProb r σ (T / N) ^ j *
        (1 - crrUpProb r σ (T / N)) ^ (N - j) *
          ProbabilityTheory.callPayoff K
            (S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j)) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hle : S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j) ≤ K := by
      have hpow : binomDown σ (T / N) ^ (N - j) ≤ binomUp σ (T / N) ^ (N - j) :=
        pow_le_pow_left₀ (binomDown_pos _ _).le hdu _
      calc S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j)
          ≤ S₀ * binomUp σ (T / N) ^ j * binomUp σ (T / N) ^ (N - j) :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg hS₀.le (pow_nonneg (binomUp_pos _ _).le _))
        _ = S₀ * (binomUp σ (T / N) ^ j * binomUp σ (T / N) ^ (N - j)) := by ring
        _ = S₀ * binomUp σ (T / N) ^ N := by rw [← pow_add, Nat.add_sub_of_le hjN]
        _ ≤ K := hhigh
    rw [ProbabilityTheory.callPayoff_of_le hle, mul_zero]
  rw [hsum0, mul_zero]

private lemma crrBinomCallPrice_eq_sub_of_le_down_pow {N : ℕ} (hN : 1 ≤ N)
    {S₀ K r T σ : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T) (hrσ : |r| * √(T / N) < σ)
    (hlow : K ≤ S₀ * binomDown σ (T / N) ^ N) :
    crrBinomCallPrice N S₀ K r T σ = S₀ - K * Real.exp (-r * T) := by
  have hdt : 0 < T / N := div_pos hT (Nat.cast_pos.mpr hN)
  have hσ : 0 < σ := lt_of_le_of_lt (mul_nonneg (abs_nonneg r) (Real.sqrt_nonneg _)) hrσ
  have hdu : binomDown σ (T / N) ≤ binomUp σ (T / N) := (binomDown_lt_binomUp hσ hdt).le
  have hR_pos : 0 < binomGrossRate r (T / N) := binomGrossRate_pos r (T / N)
  have hRN0 : binomGrossRate r (T / N) ^ N ≠ 0 := (pow_pos hR_pos N).ne'
  rw [crrBinomCallPrice_eq_latticeBackwardPrice hN hT hrσ, latticeBackwardPrice_zero_eq_sum]
  set R := binomGrossRate r (T / N)
  set u := binomUp σ (T / N)
  set d := binomDown σ (T / N)
  set q := crrUpProb r σ (T / N)
  have hsum_eq : ∑ j ∈ range (N + 1), (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j) *
        ProbabilityTheory.callPayoff K (S₀ * u ^ j * d ^ (N - j)) = S₀ * R ^ N - K := by
    have hpt : ∀ j ∈ range (N + 1), (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j) *
          ProbabilityTheory.callPayoff K (S₀ * u ^ j * d ^ (N - j)) =
        (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j) * (S₀ * u ^ j * d ^ (N - j)) -
          K * ((N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j)) := by
      intro j hj
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hge : K ≤ S₀ * u ^ j * d ^ (N - j) := by
        have hpow : d ^ j ≤ u ^ j := pow_le_pow_left₀ (binomDown_pos _ _).le hdu _
        calc K ≤ S₀ * d ^ N := hlow
          _ = S₀ * (d ^ j * d ^ (N - j)) := by rw [← pow_add, Nat.add_sub_of_le hjN]
          _ = (S₀ * d ^ j) * d ^ (N - j) := by ring
          _ ≤ (S₀ * u ^ j) * d ^ (N - j) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hS₀.le)
                (pow_nonneg (binomDown_pos _ _).le _)
      rw [ProbabilityTheory.callPayoff_of_ge hge]; ring
    rw [sum_congr rfl hpt, sum_sub_distrib, ← mul_sum,
      crr_expected_terminal_spot S₀ r (T / N) σ hdt hσ, binomSum_pow_eq,
      add_sub_cancel, one_pow, mul_one]
  rw [hsum_eq, mul_sub, ← binomGrossRate_pow_inv_eq_exp hN r T]
  field_simp [hRN0]; ring

/-- **Existence and uniqueness of general-rate CRR implied volatility**: for `1 ≤ N`, `0 < S₀`,
`0 < K`, `0 < T`, any risk-free rate `r : ℝ`, and any call option price `C` strictly between the
arbitrage bounds `max (S₀ - K * Real.exp (-r * T)) 0 < C < S₀`, there exists a unique volatility
`σ ∈ Set.Ioi (|r| * √(T / N))` such that `crrBinomCallPrice N S₀ K r T σ = C`. -/
theorem existsUnique_crrBinomImpliedVol {N : ℕ} (hN : 1 ≤ N)
    {S₀ K T C : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) (hT : 0 < T) (r : ℝ)
    (hlo : max (S₀ - K * Real.exp (-r * T)) 0 < C) (hhi : C < S₀) :
    ∃! σ ∈ Set.Ioi (|r| * √(T / N)), crrBinomCallPrice N S₀ K r T σ = C := by
  set σ₀ := |r| * √(T / N)
  obtain ⟨a, ha_lt, ha_mem⟩ := (((tendsto_crrBinomCallPrice_vol_nhdsWithin_threshold hN hS₀ hT r
    ).eventually (gt_mem_nhds hlo)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_gt, hab⟩ := (((tendsto_crrBinomCallPrice_vol_atTop hN hS₀ hK hT r
    ).eventually (lt_mem_nhds hhi)).and (eventually_ge_atTop a)).exists
  have hcont : ContinuousOn (fun σ ↦ crrBinomCallPrice N S₀ K r T σ) (Set.Icc a b) :=
    (continuousOn_crrBinomCallPrice_vol hN hT r).mono fun _ hσ ↦ lt_of_lt_of_le ha_mem hσ.1
  obtain ⟨σHat, hσHat_mem, hσHat_eq⟩ := intermediate_value_Icc hab hcont ⟨ha_lt.le, hb_gt.le⟩
  have hσHat_pos : σHat ∈ Set.Ioi σ₀ := lt_of_lt_of_le ha_mem hσHat_mem.1
  have hsupp : ∀ σ ∈ Set.Ioi σ₀, crrBinomCallPrice N S₀ K r T σ = C →
      σ ∈ {σ' ∈ Set.Ioi σ₀ |
        S₀ * binomDown σ' (T / N) ^ N < K ∧ K < S₀ * binomUp σ' (T / N) ^ N} := by
    intro σ hσ hC
    refine ⟨hσ, ?_, ?_⟩
    · by_contra hnot; push Not at hnot
      have := crrBinomCallPrice_eq_sub_of_le_down_pow hN hS₀ hT hσ hnot
      linarith [le_max_left (S₀ - K * Real.exp (-r * T)) 0]
    · by_contra hnot; push Not at hnot
      have := crrBinomCallPrice_eq_zero_of_up_pow_le hN hS₀ hT hσ hnot
      linarith [le_max_right (S₀ - K * Real.exp (-r * T)) 0]
  refine ⟨σHat, ⟨hσHat_pos, hσHat_eq⟩, ?_⟩
  rintro σ' ⟨hσ'_pos, hσ'_eq⟩
  exact (strictMonoOn_crrBinomCallPrice_vol hN hS₀ hT r).injOn
    (hsupp σ' hσ'_pos hσ'_eq) (hsupp σHat hσHat_pos hσHat_eq) (hσ'_eq.trans hσHat_eq.symm)

end CrrVolatilityLimitsAndImpliedVol

/-! ### 4. Positive-Rate Breakdown of the Linearized Model and Concrete Witnesses -/

section PositiveRateBreakdownAndWitnesses

/-- **Positive-rate small-volatility blowup of `paperTenLayerCallPrice`**: at `S₀ = 100`,
`K = 100`, `r = 1 / 2`, `T = 1`, `N = 10`, as `σ → 0⁺` the linearized up-probability
`paperLinearUpProb (1 / 2) σ (1 / 10)` diverges to `+∞` and `paperTenLayerCallPrice` diverges
to `+∞`. -/
theorem tendsto_paperTenLayerCallPrice_nhdsWithin_zero_of_r_pos :
    Tendsto (fun σ ↦ paperTenLayerCallPrice 100 100 (1 / 2) 1 σ)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  set dt : ℝ := (1 : ℝ) / (10 : ℕ)
  have hdt : 0 < dt := by norm_num [dt]
  have hsq : 0 < √dt := Real.sqrt_pos.mpr hdt
  have hR_inv : (binomGrossRate (1 / 2) dt ^ 10)⁻¹ = Real.exp (-(1 / 2)) := by
    simpa [dt] using binomGrossRate_pow_inv_eq_exp (N := 10) (by omega) (1 / 2) 1
  let eps : ℝ → ℝ := fun σ ↦ σ * √dt
  let p : ℝ → ℝ := fun σ ↦ paperLinearUpProb (1 / 2) σ dt
  have heps_nhds : Tendsto eps (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within eps ?_ ?_
    · have h := (tendsto_id (x := (nhds (0 : ℝ)))).mul_const √dt
      rw [zero_mul] at h; exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ; exact mul_pos hσ hsq
  have hpeps_lim : Tendsto (fun σ ↦ p σ * eps σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 40)) := by
    have hlim : Tendsto (fun σ : ℝ ↦ (1 / 2 : ℝ) * σ * √dt + 1 / 40)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 40)) := by
      have h := (((tendsto_id (x := (nhds (0 : ℝ)))).const_mul (1 / 2 : ℝ)).mul_const √dt).add
        (tendsto_const_nhds (x := (1 / 40 : ℝ)))
      simpa only [id_eq, mul_zero, zero_mul, zero_add] using h.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    change 0 < σ at hσ; dsimp only [p, eps]; rw [paperLinearUpProb_apply]
    have hsq2 : √dt * √dt = dt := Real.mul_self_sqrt hdt.le
    symm
    calc (1 / 2 + (1 / 2 * √dt) / (2 * σ)) * (σ * √dt)
        = (1 / 2) * σ * √dt + (1 / 4) * (√dt * √dt) := by field_simp [hσ.ne']; ring
      _ = (1 / 2) * σ * √dt + 1 / 40 := by rw [hsq2]; norm_num [dt]
  have hp_top : Tendsto p (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    refine (hpeps_lim.pos_mul_atTop (by norm_num : (0 : ℝ) < 1 / 40)
      (tendsto_inv_nhdsGT_zero.comp heps_nhds)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have heps0 : eps σ ≠ 0 := (mul_pos hσ hsq).ne'
    change p σ * eps σ * (eps σ)⁻¹ = p σ; field_simp [heps0]
  have hp_inv_zero : Tendsto (fun σ ↦ (p σ)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_inv_atTop_zero.comp hp_top
  have hfactor2 : Tendsto (fun σ ↦ p σ ^ 10 * eps σ) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have heps9 :
        Tendsto (fun σ ↦ eps σ ^ 9) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (heps_nhds.mono_right nhdsWithin_le_nhds).pow 9)
        (by filter_upwards [self_mem_nhdsWithin] with σ hσ; exact pow_pos (mul_pos hσ hsq) 9)
    refine ((hpeps_lim.pow 10).pos_mul_atTop (by norm_num : (0 : ℝ) < (1 / 40 : ℝ) ^ 10)
      (tendsto_inv_nhdsGT_zero.comp heps9)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have heps0 : eps σ ≠ 0 := (mul_pos hσ hsq).ne'
    change (p σ * eps σ) ^ 10 * (eps σ ^ 9)⁻¹ = p σ ^ 10 * eps σ
    rw [mul_pow, show eps σ ^ 10 = eps σ ^ 9 * eps σ by ring]
    have heps9_0 : eps σ ^ 9 ≠ 0 := pow_ne_zero 9 heps0
    field_simp [heps9_0]
  have hfactor3 :
      Tendsto (fun σ ↦ ∑ j ∈ range 11, (Nat.choose 10 j : ℝ) * ((p σ)⁻¹ - 1) ^ (10 - j) *
        (max (100 * Real.exp ((2 * (j : ℝ) - 10) * eps σ) - 100) 0 / eps σ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 14000) := by
    have hsum_val : ∑ j ∈ range 11, (Nat.choose 10 j : ℝ) * (-1 : ℝ) ^ (10 - j) *
          (if 5 < j then 100 * (2 * (j : ℝ) - 10) else 0) = 14000 := by
      norm_num [Finset.sum_range_succ, Nat.choose]
    rw [← hsum_val]
    refine tendsto_finset_sum_nhds _ _ _ fun j _ ↦ ?_
    have hcoeff : Tendsto (fun σ ↦ (Nat.choose 10 j : ℝ) * ((p σ)⁻¹ - 1) ^ (10 - j))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Nat.choose 10 j : ℝ) * (-1 : ℝ) ^ (10 - j))) := by
      have hsub : Tendsto (fun σ ↦ (p σ)⁻¹ - 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
        simpa using hp_inv_zero.sub (tendsto_const_nhds (x := (1 : ℝ)))
      exact (hsub.pow (10 - j)).const_mul (Nat.choose 10 j : ℝ)
    split_ifs with hj5
    · set c : ℝ := 2 * (j : ℝ) - 10
      have hc_pos : 0 < c := by
        have hj6 : (6 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj5; dsimp only [c]; linarith
      have hderiv : HasDerivAt (fun x : ℝ ↦ 100 * (Real.exp (c * x) - 1)) (100 * c) 0 := by
        have h1 : HasDerivAt (fun x : ℝ ↦ c * x) c 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
        have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (c * x) - 1) c 0 := by
          simpa using ((Real.hasDerivAt_exp (c * 0)).comp 0 h1).sub_const (1 : ℝ)
        simpa using h2.const_mul (100 : ℝ)
      have hslope : Tendsto (fun x : ℝ ↦ (100 * (Real.exp (c * x) - 1)) / x)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (100 * c)) := by
        have h := hderiv.tendsto_slope_zero.mono_left
          (nhdsWithin_mono 0 fun (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ hx.ne')
        simpa [slope_def_field, div_eq_inv_mul] using h
      refine hcoeff.mul ((hslope.comp heps_nhds).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hexp_ge : 0 ≤ 100 * Real.exp (c * eps σ) - 100 := by
        have : 1 ≤ Real.exp (c * eps σ) := Real.one_le_exp (mul_pos hc_pos (mul_pos hσ hsq)).le
        linarith
      dsimp only [Function.comp_def]; rw [max_eq_left hexp_ge]; ring
    · have hpay_lim :
          Tendsto (fun σ ↦ max (100 * Real.exp ((2 * (j : ℝ) - 10) * eps σ) - 100) 0 / eps σ)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        have hj_le : (j : ℝ) ≤ 5 := Nat.cast_le.mpr (not_lt.mp hj5)
        have hexp_le : 100 * Real.exp ((2 * (j : ℝ) - 10) * eps σ) - 100 ≤ 0 := by
          have : Real.exp ((2 * (j : ℝ) - 10) * eps σ) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hσ hsq).le)
          linarith
        rw [max_eq_right hexp_le, zero_div]
      simpa using hcoeff.mul hpay_lim
  refine ((hfactor3.pos_mul_atTop (by norm_num : (0 : ℝ) < 14000) hfactor2).const_mul_atTop
    (Real.exp_pos (-(1 / 2)))).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hp_top.eventually_gt_atTop 0] with σ hσ hp_pos
  have heps0 : eps σ ≠ 0 := (mul_pos hσ hsq).ne'
  have hp0 : p σ ≠ 0 := hp_pos.ne'
  symm
  rw [paperTenLayerCallPrice_apply, paperBinomCallPrice_def, latticeBackwardPrice_zero_eq_sum]
  change (binomGrossRate (1 / 2) dt ^ 10)⁻¹ *
      ∑ j ∈ range 11, (Nat.choose 10 j : ℝ) * p σ ^ j * (1 - p σ) ^ (10 - j) *
        ProbabilityTheory.callPayoff 100 (100 * binomUp σ dt ^ j * binomDown σ dt ^ (10 - j)) = _
  rw [hR_inv, mul_comm _ (p σ ^ 10 * eps σ), ← mul_assoc, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj10 : j ≤ 10 := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hstk : 100 * binomUp σ dt ^ j * binomDown σ dt ^ (10 - j) =
      100 * Real.exp ((2 * (j : ℝ) - 10) * eps σ) := by
    rw [binomUp_apply, binomDown_apply, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      mul_assoc 100, ← Real.exp_add, Nat.cast_sub hj10]
    dsimp only [eps]; congr 2; norm_num; ring
  rw [ProbabilityTheory.callPayoff_apply, hstk]
  have hp_pow : p σ ^ 10 * ((p σ)⁻¹ - 1) ^ (10 - j) = p σ ^ j * (1 - p σ) ^ (10 - j) := by
    have hsplit : p σ ^ 10 = p σ ^ j * p σ ^ (10 - j) := by rw [← pow_add, Nat.add_sub_of_le hj10]
    have h1p : p σ * ((p σ)⁻¹ - 1) = 1 - p σ := by field_simp [hp0]
    rw [hsplit, mul_assoc, ← mul_pow, h1p]
  calc Real.exp (-(1 / 2)) *
        ((Nat.choose 10 j : ℝ) * p σ ^ j * (1 - p σ) ^ (10 - j) *
          max (100 * Real.exp ((2 * (j : ℝ) - 10) * eps σ) - 100) 0)
      = Real.exp (-(1 / 2)) * ((Nat.choose 10 j : ℝ) * (p σ ^ 10 * ((p σ)⁻¹ - 1) ^ (10 - j)) *
          max (100 * Real.exp ((2 * (j : ℝ) - 10) * eps σ) - 100) 0) := by rw [hp_pow]; ring
    _ = Real.exp (-(1 / 2)) * (p σ ^ 10 * eps σ) *
          ((Nat.choose 10 j : ℝ) * ((p σ)⁻¹ - 1) ^ (10 - j) *
            (max (100 * Real.exp ((2 * (j : ℝ) - 10) * eps σ) - 100) 0 / eps σ)) := by
        field_simp [heps0]

/-- **Positive-rate non-monotonicity of `paperTenLayerCallPrice` alongside a valid CRR root**:
at `S₀ = 100`, `K = 100`, `r = 1 / 2`, `T = 1`, `N = 10`:
1. `paperTenLayerCallPrice 100 100 (1 / 2) 1` is NOT monotone on `Set.Ioi 0`: there exist
   `0 < σ₁ < σ₂` with `paperTenLayerCallPrice 100 100 (1 / 2) 1 σ₂ <
   paperTenLayerCallPrice 100 100 (1 / 2) 1 σ₁` (in fact `paperTenLayerCallPrice → +∞` as
   `σ → 0⁺`).
2. Simultaneously, for `C := crrBinomCallPrice 10 100 100 (1 / 2) 1 (1 / 2)`,
   `C` lies strictly inside `(max (100 - 100 * exp (-1 / 2)) 0, 100)` and admits a unique CRR
   implied volatility in `Set.Ioi (|1 / 2| * √(1 / 10))`. -/
theorem exists_r_pos_tenLayer_non_monotone :
    (∃ σ₁ σ₂, 0 < σ₁ ∧ σ₁ < σ₂ ∧
      paperTenLayerCallPrice 100 100 (1 / 2) 1 σ₂ <
        paperTenLayerCallPrice 100 100 (1 / 2) 1 σ₁) ∧
    (let C := crrBinomCallPrice 10 100 100 (1 / 2) 1 (1 / 2);
      max (100 - 100 * Real.exp (-(1 / 2 : ℝ) * 1)) 0 < C ∧ C < 100 ∧
      ∃! σ ∈ Set.Ioi (|(1 / 2 : ℝ)| * √(1 / (10 : ℕ))),
        crrBinomCallPrice 10 100 100 (1 / 2) 1 σ = C) := by
  refine ⟨?_, ?_⟩
  · set B := paperTenLayerCallPrice 100 100 (1 / 2) 1 1
    obtain ⟨σ₁, ⟨hgt, hpos⟩, hlt1⟩ :=
      (((tendsto_paperTenLayerCallPrice_nhdsWithin_zero_of_r_pos.eventually
        (eventually_gt_atTop B)).and self_mem_nhdsWithin).and
        (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one))).exists
    exact ⟨σ₁, 1, hpos, hlt1, hgt⟩
  · intro C
    have hdt : (0 : ℝ) < 1 / (10 : ℕ) := by norm_num
    have hsq_half : √(1 / (10 : ℕ)) < 1 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have habs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    have hrσ_small : |(1 / 2 : ℝ)| * √(1 / (10 : ℕ)) < 1 / 4 := by rw [habs]; nlinarith
    have hσ_mid : |(1 / 2 : ℝ)| * √(1 / (10 : ℕ)) < 1 / 3 := by linarith
    have hrσ : |(1 / 2 : ℝ)| * √(1 / (10 : ℕ)) < 1 / 2 := by linarith
    have hsupp_bound : ∀ {σ : ℝ}, 0 < σ →
        (100 : ℝ) * binomDown σ (1 / (10 : ℕ)) ^ 10 < 100 ∧
          (100 : ℝ) < 100 * binomUp σ (1 / (10 : ℕ)) ^ 10 := by
      intro σ hσ
      refine ⟨?_, ?_⟩
      · have hd1 : binomDown σ (1 / (10 : ℕ)) < 1 := by
          rw [binomDown_apply, Real.exp_lt_one_iff]
          exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hσ) (Real.sqrt_pos.mpr hdt)
        have hpow : binomDown σ (1 / (10 : ℕ)) ^ 10 < 1 :=
          pow_lt_one₀ (binomDown_pos _ _).le hd1 (by omega)
        linarith
      · have hu1 : 1 < binomUp σ (1 / (10 : ℕ)) := by
          rw [binomUp_apply, Real.one_lt_exp_iff]; exact mul_pos hσ (Real.sqrt_pos.mpr hdt)
        have hpow : 1 < binomUp σ (1 / (10 : ℕ)) ^ 10 := one_lt_pow₀ hu1 (by omega)
        linarith
    obtain ⟨hlow_mid, hhigh_mid⟩ := hsupp_bound (by norm_num : (0 : ℝ) < 1 / 3)
    obtain ⟨hlow, hhigh⟩ := hsupp_bound (by norm_num : (0 : ℝ) < 1 / 2)
    have hhi : C < 100 := by
      dsimp only [C]
      refine lt_of_lt_of_le
        (crrBinomCallPrice_lt_of_lt (N := 10) (by omega) (by norm_num) zero_lt_one
          hrσ (by norm_num : (1 / 2 : ℝ) < 1) hlow hhigh)
        (crrBinomCallPrice_le_spot (N := 10) (by omega) (by norm_num) (by norm_num) zero_lt_one
          (lt_trans hrσ (by norm_num)))
    have hlo : max (100 - 100 * Real.exp (-(1 / 2 : ℝ) * 1)) 0 < C :=
      lt_of_le_of_lt
        (crrBinomCallPrice_ge_intrinsic (N := 10) (by omega) zero_lt_one hrσ_small)
        (lt_of_le_of_lt
          (monoOn_crrBinomCallPrice_vol (N := 10) (by omega) (by norm_num) zero_lt_one (1 / 2)
            hrσ_small hσ_mid (by norm_num))
          (crrBinomCallPrice_lt_of_lt (N := 10) (by omega) (by norm_num) zero_lt_one
            hσ_mid (by norm_num : (1 / 3 : ℝ) < 1 / 2) hlow_mid hhigh_mid))
    exact ⟨hlo, hhi, existsUnique_crrBinomImpliedVol (N := 10) (by omega)
      (by norm_num) (by norm_num) zero_lt_one (1 / 2) hlo hhi⟩

end PositiveRateBreakdownAndWitnesses

end Papers.arxiv_2207_09033
