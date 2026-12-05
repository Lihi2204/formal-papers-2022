module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Alankrita Bhatt, "On Confidence
   Sequences for Bounded Random Processes via Universal Gambling Strategies", arXiv:2207.12382,
   https://arxiv.org/abs/2207.12382, DOI: https://doi.org/10.1109/tit.2024.3448461. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.Distributions.Beta

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Asymmetric Krichevsky–Trofimov Beta-Mixture Potential and Binary Relative Entropy

This module develops the real-valued binary Shannon entropy exponential-power identities and binary
relative entropy calculus, the constant-bettor cumulative wealth and best constant bettor in
hindsight for continuous and discrete two-horse races, and the asymmetric Krichevsky–Trofimov (KT)
Beta-mixture potential, including its `Beta(1 / 2, 1 / 2)` integral representations, strict
hindsight gap, step recurrences, one-step consistency equality, and one-step slice convexity under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_12382.exp_neg_mul_binEntropy_div`,
  `Papers.arxiv_2207_12382.exp_neg_natCast_mul_binEntropy_div`: exponential-entropy binomial-power
  identities using `Real.binEntropy`.
* `Papers.arxiv_2207_12382.binKLReal`, `Papers.arxiv_2207_12382.binKLReal_def`,
  `Papers.arxiv_2207_12382.binKLReal_self`, `Papers.arxiv_2207_12382.binKLReal_zero_left`,
  `Papers.arxiv_2207_12382.binKLReal_one_left`, `Papers.arxiv_2207_12382.binKLReal_one_sub`,
  `Papers.arxiv_2207_12382.ofReal_binKLReal_eq_binaryKL`,
  `Papers.arxiv_2207_12382.binKLReal_eq_neg_mul_log_sub_binEntropy`,
  `Papers.arxiv_2207_12382.two_mul_sq_sub_le_binKLReal`,
  `Papers.arxiv_2207_12382.binKLReal_nonneg`,
  `Papers.arxiv_2207_12382.binKLReal_eq_zero_iff`,
  `Papers.arxiv_2207_12382.convexOn_binKLReal_right`: real-valued binary relative entropy,
  bridge to `InformationTheory.binaryKL`, cross-entropy decomposition, Pinsker lower bound, and
  right-argument convexity on `(0, 1)`.
* `Papers.arxiv_2207_12382.constBettorWealth`,
  `Papers.arxiv_2207_12382.constBettorWealth_def`,
  `Papers.arxiv_2207_12382.constBettorWealth_zero`,
  `Papers.arxiv_2207_12382.constBettorWealth_snoc`,
  `Papers.arxiv_2207_12382.constBettorWealth_nonneg`,
  `Papers.arxiv_2207_12382.twoHorseGain_eq_rpow_mul_rpow`,
  `Papers.arxiv_2207_12382.constBettorWealth_eq_rpow`,
  `Papers.arxiv_2207_12382.isGreatest_constBettorWealth_div`: constant-bettor cumulative wealth
  in a continuous two-horse race, discrete `{0, 1}` power collapse, and exact hindsight maximum.
* `Papers.arxiv_2207_12382.ktBetaRatio`, `Papers.arxiv_2207_12382.ktBetaRatio_def`,
  `Papers.arxiv_2207_12382.beta_half_half`, `Papers.arxiv_2207_12382.ktBetaRatio_zero`,
  `Papers.arxiv_2207_12382.ktBetaRatio_pos`,
  `Papers.arxiv_2207_12382.integral_rpow_mul_one_sub_rpow_betaMeasure_half`,
  `Papers.arxiv_2207_12382.ktBetaRatio_lt_exp_neg_mul_binEntropy`,
  `Papers.arxiv_2207_12382.ktBetaRatio_succ_succ`, `Papers.arxiv_2207_12382.ktBetaRatio_succ`,
  `Papers.arxiv_2207_12382.asymmetricKTPotential`,
  `Papers.arxiv_2207_12382.asymmetricKTPotential_def`,
  `Papers.arxiv_2207_12382.asymmetricKTPotential_zero`,
  `Papers.arxiv_2207_12382.asymmetricKTPotential_pos`,
  `Papers.arxiv_2207_12382.integral_rpow_mul_rpow_betaMeasure_eq_asymmetricKTPotential`,
  `Papers.arxiv_2207_12382.asymmetricKTPotential_consistency`,
  `Papers.arxiv_2207_12382.convexOn_asymmetricKTPotential_add`: normalized `Beta(1 / 2, 1 / 2)`
  moment ratio and asymmetric KT potential, `Beta(1 / 2, 1 / 2)` integral representations, strict
  hindsight gap, step recurrences, consistency equality, and one-step convexity.

## Source correspondence

* `arXiv:2207.12382` (`main_text.tex`):
  * Lines 130–131 (discrete two-horse multiplicative gain):
    `Papers.arxiv_2207_12382.twoHorseGain_eq_rpow_mul_rpow`.
  * Lines 350–353, 571–576 (`\eqref{eq:cum_wealth}`):
    `Papers.arxiv_2207_12382.constBettorWealth`,
    `Papers.arxiv_2207_12382.constBettorWealth_eq_rpow`.
  * Lines 363–369 (`\eqref{eq:best_constant_bettor_wealth}`):
    `Papers.arxiv_2207_12382.exp_neg_mul_binEntropy_div`,
    `Papers.arxiv_2207_12382.exp_neg_natCast_mul_binEntropy_div`,
    `Papers.arxiv_2207_12382.isGreatest_constBettorWealth_div`.
  * Lines 381–388 (binary relative entropy decomposition, convexity, and Pinsker bound):
    `Papers.arxiv_2207_12382.binKLReal`,
    `Papers.arxiv_2207_12382.ofReal_binKLReal_eq_binaryKL`,
    `Papers.arxiv_2207_12382.binKLReal_eq_neg_mul_log_sub_binEntropy`,
    `Papers.arxiv_2207_12382.convexOn_binKLReal_right`,
    `Papers.arxiv_2207_12382.two_mul_sq_sub_le_binKLReal`.
  * Lines 425–430, 447, 535 (`\eqref{eq:defn_asymmetric_potential}`, `\eqref{eq:qtkt}`):
    `Papers.arxiv_2207_12382.ktBetaRatio`,
    `Papers.arxiv_2207_12382.asymmetricKTPotential`,
    `Papers.arxiv_2207_12382.integral_rpow_mul_one_sub_rpow_betaMeasure_half`,
    `Papers.arxiv_2207_12382.integral_rpow_mul_rpow_betaMeasure_eq_asymmetricKTPotential`,
    `Papers.arxiv_2207_12382.ktBetaRatio_lt_exp_neg_mul_binEntropy`.
* `arXiv:2207.12382` (`appendix.tex`):
  * Lines 290–313 (verification of `(A1')` and `(A2')` for the asymmetric KT potential):
    `Papers.arxiv_2207_12382.asymmetricKTPotential_consistency`,
    `Papers.arxiv_2207_12382.convexOn_asymmetricKTPotential_add`.
-/

public section

namespace Papers.arxiv_2207_12382

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

/-! ### Exponential binary Shannon entropy and binary Kullback–Leibler divergence on `ℝ` -/

private lemma binEntropy_eq_neg_mul_log (p : ℝ) :
    Real.binEntropy p = -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  ring

/-- Exponential-entropy identity `exp (-t * h(x / t)) = (x / t) ^ x * (1 - x / t) ^ (t - x)`
for `0 < t` and `x ∈ Set.Icc 0 t`, including the boundary points `x = 0` and `x = t`. -/
theorem exp_neg_mul_binEntropy_div {t x : ℝ} (ht : 0 < t) (hx : x ∈ Set.Icc 0 t) :
    Real.exp (-t * Real.binEntropy (x / t)) = (x / t) ^ x * (1 - x / t) ^ (t - x) := by
  rcases hx.1.eq_or_lt with rfl | hx0
  · simp
  rcases hx.2.eq_or_lt with rfl | hxt
  · simp [div_self ht.ne']
  have hxt_pos : 0 < x / t := div_pos hx0 ht
  have h1m_pos : 0 < 1 - x / t := sub_pos.mpr ((div_lt_one ht).mpr hxt)
  have hlin1 : t * (x / t) = x := mul_div_cancel₀ x ht.ne'
  have hlin2 : t * (1 - x / t) = t - x := by linarith
  have hexp : -t * Real.binEntropy (x / t) =
      Real.log (x / t) * x + Real.log (1 - x / t) * (t - x) := by
    rw [binEntropy_eq_neg_mul_log]
    linear_combination Real.log (x / t) * hlin1 + Real.log (1 - x / t) * hlin2
  rw [hexp, Real.exp_add, ← Real.rpow_def_of_pos hxt_pos, ← Real.rpow_def_of_pos h1m_pos]

/-- Natural-number horizon specialization of `exp_neg_mul_binEntropy_div`: for `0 < t` and
`x ∈ Set.Icc 0 (t : ℝ)`,
`exp (-(t : ℝ) * Real.binEntropy (x / t)) = (x / t) ^ x * (1 - x / t) ^ ((t : ℝ) - x)`. -/
theorem exp_neg_natCast_mul_binEntropy_div {t : ℕ} (ht : 0 < t) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (t : ℝ)) :
    Real.exp (-(t : ℝ) * Real.binEntropy (x / t)) =
      (x / t) ^ x * (1 - x / t) ^ ((t : ℝ) - x) :=
  exp_neg_mul_binEntropy_div (Nat.cast_pos.mpr ht) hx

/-- Real-valued binary Kullback–Leibler divergence
`d(p ‖ q) = p log (p / q) + (1 - p) log ((1 - p) / (1 - q))`, agreeing with `-log (1 - q)` at
`p = 0` and `-log q` at `p = 1`. -/
noncomputable def binKLReal (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- Definitional formula for `binKLReal`. -/
theorem binKLReal_def (p q : ℝ) :
    binKLReal p q = p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by rfl

@[simp, grind =]
theorem binKLReal_self (q : ℝ) : binKLReal q q = 0 := by
  by_cases hq0 : q = 0
  · simp [binKLReal_def, hq0]
  · by_cases hq1 : q = 1
    · simp [binKLReal_def, hq1]
    · simp [binKLReal_def, div_self hq0, div_self (sub_ne_zero.mpr (Ne.symm hq1))]

@[simp, grind =]
theorem binKLReal_zero_left (q : ℝ) : binKLReal 0 q = -Real.log (1 - q) := by
  simp [binKLReal_def, div_eq_mul_inv]

@[simp, grind =]
theorem binKLReal_one_left (q : ℝ) : binKLReal 1 q = -Real.log q := by
  simp [binKLReal_def, div_eq_mul_inv]

/-- Reflection symmetry `d(1 - p ‖ 1 - q) = d(p ‖ q)` of `binKLReal`. -/
theorem binKLReal_one_sub (p q : ℝ) : binKLReal (1 - p) (1 - q) = binKLReal p q := by
  simp only [binKLReal_def, sub_sub_cancel]
  ring

/-- Bridge from `binKLReal` to `InformationTheory.binaryKL` for `p ∈ Set.Icc 0 1` and
`q ∈ Set.Ioo 0 1`. -/
theorem ofReal_binKLReal_eq_binaryKL {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (binKLReal p q) =
      InformationTheory.binaryKL ⟨p, hp⟩ ⟨q, ⟨hq.1.le, hq.2.le⟩⟩ := by
  rw [InformationTheory.binaryKL_of_pos_of_lt_one ⟨p, hp⟩ hq.1 hq.2, binKLReal_def]

/-- Cross-entropy minus binary-entropy decomposition of `binKLReal p q` for `p ∈ Set.Icc 0 1`
and `q ∈ Set.Ioo 0 1`:
`binKLReal p q = -p * log q - (1 - p) * log (1 - q) - Real.binEntropy p`. -/
theorem binKLReal_eq_neg_mul_log_sub_binEntropy {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Ioo 0 1) :
    binKLReal p q = -p * Real.log q - (1 - p) * Real.log (1 - q) - Real.binEntropy p := by
  rcases hp.1.eq_or_lt with rfl | hp0
  · simp
  rcases hp.2.eq_or_lt with rfl | hp1
  · simp
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  rw [binKLReal_def, binEntropy_eq_neg_mul_log, Real.log_div hp0.ne' hq.1.ne',
    Real.log_div h1p.ne' h1q.ne']
  ring

/-- **Binary Pinsker inequality** in `ℝ`: for `p ∈ Set.Icc 0 1` and `q ∈ Set.Ioo 0 1`,
`2 * (p - q) ^ 2 ≤ binKLReal p q`. -/
theorem two_mul_sq_sub_le_binKLReal {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    2 * (p - q) ^ 2 ≤ binKLReal p q := by
  rcases eq_or_ne p q with rfl | hpq
  · simp
  have hsq_pos : 0 < 2 * (p - q) ^ 2 := by
    have hsub : p - q ≠ 0 := sub_ne_zero.mpr hpq
    positivity
  have hle : ENNReal.ofReal (2 * (p - q) ^ 2) ≤ ENNReal.ofReal (binKLReal p q) := by
    rw [ofReal_binKLReal_eq_binaryKL hp hq]
    exact InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL ⟨p, hp⟩ ⟨q, ⟨hq.1.le, hq.2.le⟩⟩
  have hkl_pos : 0 < binKLReal p q :=
    ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hsq_pos).trans_le hle)
  exact (ENNReal.ofReal_le_ofReal_iff hkl_pos.le).mp hle

/-- Nonnegativity of `binKLReal p q` for `p ∈ Set.Icc 0 1` and `q ∈ Set.Ioo 0 1`. -/
theorem binKLReal_nonneg {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    0 ≤ binKLReal p q :=
  (by positivity : 0 ≤ 2 * (p - q) ^ 2).trans (two_mul_sq_sub_le_binKLReal hp hq)

/-- For `p ∈ Set.Icc 0 1` and `q ∈ Set.Ioo 0 1`, `binKLReal p q = 0` if and only if `p = q`. -/
theorem binKLReal_eq_zero_iff {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    binKLReal p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ binKLReal_self q⟩
  have hsq : (p - q) ^ 2 ≤ 0 := by linarith [two_mul_sq_sub_le_binKLReal hp hq]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- For any `p ∈ Set.Icc 0 1`, `m ↦ binKLReal p m` is convex on `Set.Ioo 0 1`. -/
theorem convexOn_binKLReal_right {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ConvexOn ℝ (Set.Ioo 0 1) (binKLReal p) := by
  refine ⟨convex_Ioo 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ Set.Ioo 0 1 := (convex_Ioo 0 1) hx hy ha hb hab
  have hlog1 : -(Real.log (a * x + b * y)) ≤ a * (-Real.log x) + b * (-Real.log y) := by
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (show 0 < x from hx.1) (show 0 < y from hy.1)
      ha hb hab
    simp only [smul_eq_mul] at h
    linarith
  have hlog2 : -(Real.log (1 - (a * x + b * y))) ≤
      a * (-Real.log (1 - x)) + b * (-Real.log (1 - y)) := by
    have hlin : 1 - (a * x + b * y) = a • (1 - x) + b • (1 - y) := by
      simp only [smul_eq_mul]
      linarith
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (sub_pos.mpr hx.2) (sub_pos.mpr hy.2) ha hb hab
    rw [← hlin] at h
    simp only [smul_eq_mul] at h
    linarith
  rw [binKLReal_eq_neg_mul_log_sub_binEntropy hp hxy,
    binKLReal_eq_neg_mul_log_sub_binEntropy hp hx,
    binKLReal_eq_neg_mul_log_sub_binEntropy hp hy]
  simp only [smul_eq_mul]
  have hmul1 := mul_le_mul_of_nonneg_left hlog1 hp.1
  have hmul2 := mul_le_mul_of_nonneg_left hlog2 (sub_nonneg.mpr hp.2)
  have hconst : (a + b) * (-Real.binEntropy p) = -Real.binEntropy p := by rw [hab, one_mul]
  linarith [show a * (-p * Real.log x - (1 - p) * Real.log (1 - x) - Real.binEntropy p) +
      b * (-p * Real.log y - (1 - p) * Real.log (1 - y) - Real.binEntropy p) =
      (a + b) * (-Real.binEntropy p) + p * (a * (-Real.log x) + b * (-Real.log y)) +
        (1 - p) * (a * (-Real.log (1 - x)) + b * (-Real.log (1 - y))) by ring]

/-! ### Constant-bettor wealth and best constant bettor in hindsight -/

private lemma rpow_add_of_nonneg {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a ^ (x + y) = a ^ x * a ^ y := by
  rcases ha.eq_or_lt with rfl | ha
  · rcases hx.eq_or_lt with rfl | hx
    · simp
    · have hxy : x + y ≠ 0 := by linarith
      rw [Real.zero_rpow hxy, Real.zero_rpow hx.ne', zero_mul]
  · exact Real.rpow_add ha x y

private lemma rpow_sum_of_nonneg {ι : Type*} (s : Finset ι) {a : ℝ} (ha : 0 ≤ a)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.prod_insert his,
      rpow_add_of_nonneg ha (hf i (Finset.mem_insert_self i s))
        (Finset.sum_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma mem_Icc_of_eq_zero_or_one {x : ℝ} (hx : x = 0 ∨ x = 1) :
    x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hx with rfl | rfl <;> simp

private lemma sum_mem_Icc_natCast {t : ℕ} {c : Fin t → ℝ}
    (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i : Fin t, c i) ∈ Set.Icc (0 : ℝ) (t : ℝ) := by
  refine ⟨Finset.sum_nonneg fun i _ ↦ (hc i).1, ?_⟩
  calc
    ∑ i : Fin t, c i ≤ ∑ _i : Fin t, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hc i).2
    _ = (t : ℝ) := by simp

/-- Cumulative wealth `w₀ * ∏ i, (o₁ * c i * b + o₂ * (1 - c i) * (1 - b))` of a constant bettor
placing fraction `b` on horse `1` across `t` rounds of a continuous two-horse race with odds
`o₁, o₂` and outcome sequence `c : Fin t → ℝ`. -/
noncomputable def constBettorWealth (w₀ b o₁ o₂ : ℝ) {t : ℕ} (c : Fin t → ℝ) : ℝ :=
  w₀ * ∏ i : Fin t, (o₁ * c i * b + o₂ * (1 - c i) * (1 - b))

/-- Definitional product formula for `constBettorWealth`. -/
theorem constBettorWealth_def (w₀ b o₁ o₂ : ℝ) {t : ℕ} (c : Fin t → ℝ) :
    constBettorWealth w₀ b o₁ o₂ c =
      w₀ * ∏ i : Fin t, (o₁ * c i * b + o₂ * (1 - c i) * (1 - b)) := by rfl

@[simp, grind =]
theorem constBettorWealth_zero (w₀ b o₁ o₂ : ℝ) (c : Fin 0 → ℝ) :
    constBettorWealth w₀ b o₁ o₂ c = w₀ := by
  simp [constBettorWealth_def]

@[simp, grind =]
theorem constBettorWealth_snoc (w₀ b o₁ o₂ : ℝ) {t : ℕ} (c : Fin t → ℝ) (ct : ℝ) :
    constBettorWealth w₀ b o₁ o₂ (Fin.snoc c ct) =
      constBettorWealth w₀ b o₁ o₂ c * (o₁ * ct * b + o₂ * (1 - ct) * (1 - b)) := by
  rw [constBettorWealth_def, Fin.prod_univ_castSucc, Fin.snoc_last]
  simp only [Fin.snoc_castSucc, constBettorWealth_def, mul_assoc]

/-- Nonnegativity of `constBettorWealth` for nonnegative initial wealth `w₀`, bet fraction
`b ∈ Set.Icc 0 1`, nonnegative odds `o₁, o₂`, and outcomes `c i ∈ Set.Icc 0 1`. -/
theorem constBettorWealth_nonneg {w₀ b o₁ o₂ : ℝ} (hw₀ : 0 ≤ w₀) (hb : b ∈ Set.Icc 0 1)
    (ho₁ : 0 ≤ o₁) (ho₂ : 0 ≤ o₂) {t : ℕ} {c : Fin t → ℝ} (hc : ∀ i, c i ∈ Set.Icc 0 1) :
    0 ≤ constBettorWealth w₀ b o₁ o₂ c := by
  rw [constBettorWealth_def]
  refine mul_nonneg hw₀ (Finset.prod_nonneg fun i _ ↦ ?_)
  have hci := hc i
  have h1b : 0 ≤ 1 - b := sub_nonneg.mpr hb.2
  have h1c : 0 ≤ 1 - c i := sub_nonneg.mpr hci.2
  exact add_nonneg (mul_nonneg (mul_nonneg ho₁ hci.1) hb.1)
    (mul_nonneg (mul_nonneg ho₂ h1c) h1b)

/-- Single-round discrete two-horse gain identity: for `c = 0 ∨ c = 1`,
`o₁ * c * b + o₂ * (1 - c) * (1 - b) = (o₁ * b) ^ c * (o₂ * (1 - b)) ^ (1 - c)`. -/
theorem twoHorseGain_eq_rpow_mul_rpow {o₁ o₂ b c : ℝ} (hc : c = 0 ∨ c = 1) :
    o₁ * c * b + o₂ * (1 - c) * (1 - b) = (o₁ * b) ^ c * (o₂ * (1 - b)) ^ (1 - c) := by
  rcases hc with rfl | rfl <;> simp

/-- Product collapse of `constBettorWealth` for `{0, 1}`-valued outcome sequences: when
`0 ≤ o₁`, `0 ≤ o₂`, `b ∈ Set.Icc 0 1`, and `∀ i, c i = 0 ∨ c i = 1`, `constBettorWealth` equals
`w₀ * (o₁ * b) ^ (∑ i, c i) * (o₂ * (1 - b)) ^ (t - ∑ i, c i)`. -/
theorem constBettorWealth_eq_rpow {w₀ b o₁ o₂ : ℝ} (ho₁ : 0 ≤ o₁) (ho₂ : 0 ≤ o₂)
    (hb : b ∈ Set.Icc 0 1) {t : ℕ} {c : Fin t → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1) :
    constBettorWealth w₀ b o₁ o₂ c =
      w₀ * (o₁ * b) ^ (∑ i, c i) * (o₂ * (1 - b)) ^ ((t : ℝ) - ∑ i, c i) := by
  have hc_mem : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ mem_Icc_of_eq_zero_or_one (hc i)
  have hsum_compl : ∑ i : Fin t, (1 - c i) = (t : ℝ) - ∑ i : Fin t, c i := by
    simp [Finset.sum_sub_distrib]
  rw [constBettorWealth_def]
  have hprod : ∏ i : Fin t, (o₁ * c i * b + o₂ * (1 - c i) * (1 - b)) =
      (∏ i : Fin t, (o₁ * b) ^ c i) * (∏ i : Fin t, (o₂ * (1 - b)) ^ (1 - c i)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ twoHorseGain_eq_rpow_mul_rpow (hc i)
  rw [hprod, ← rpow_sum_of_nonneg Finset.univ (mul_nonneg ho₁ hb.1) (fun i _ ↦ (hc_mem i).1),
    ← rpow_sum_of_nonneg Finset.univ (mul_nonneg ho₂ (sub_nonneg.mpr hb.2))
      (fun i _ ↦ sub_nonneg.mpr (hc_mem i).2),
    hsum_compl, mul_assoc]

private lemma rpow_mul_one_sub_rpow_le_div {t S θ : ℝ} (ht : 0 < t) (hS : S ∈ Set.Icc 0 t)
    (hθ : θ ∈ Set.Icc 0 1) :
    θ ^ S * (1 - θ) ^ (t - S) ≤ (S / t) ^ S * (1 - S / t) ^ (t - S) := by
  rcases hS.1.eq_or_lt with rfl | hS0
  · simp only [Real.rpow_zero, one_mul, zero_div, sub_zero, Real.one_rpow]
    exact Real.rpow_le_one (sub_nonneg.mpr hθ.2) (sub_le_self 1 hθ.1) ht.le
  rcases hS.2.eq_or_lt with rfl | hSt
  · simp only [sub_self, Real.rpow_zero, mul_one, div_self ht.ne', Real.one_rpow]
    exact Real.rpow_le_one hθ.1 hθ.2 ht.le
  have hp_mem : S / t ∈ Set.Icc 0 1 :=
    ⟨div_nonneg hS0.le ht.le, (div_le_one ht).mpr hSt.le⟩
  have hrhs_nn : 0 ≤ (S / t) ^ S * (1 - S / t) ^ (t - S) :=
    mul_nonneg (Real.rpow_nonneg hp_mem.1 _) (Real.rpow_nonneg (sub_nonneg.mpr hp_mem.2) _)
  rcases hθ.1.eq_or_lt with rfl | hθ0
  · rw [Real.zero_rpow hS0.ne', zero_mul]
    exact hrhs_nn
  rcases hθ.2.eq_or_lt with rfl | hθ1
  · rw [sub_self, Real.zero_rpow (sub_pos.mpr hSt).ne', mul_zero]
    exact hrhs_nn
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hkl := binKLReal_nonneg hp_mem ⟨hθ0, hθ1⟩
  rw [binKLReal_eq_neg_mul_log_sub_binEntropy hp_mem ⟨hθ0, hθ1⟩] at hkl
  have hmul_kl := mul_nonneg ht.le hkl
  have hlin1 : t * (S / t) = S := mul_div_cancel₀ S ht.ne'
  have hlin2 : t * (1 - S / t) = t - S := by linarith
  have hident : t * (-(S / t) * Real.log θ - (1 - S / t) * Real.log (1 - θ) -
      Real.binEntropy (S / t)) =
      -t * Real.binEntropy (S / t) -
        (Real.log θ * S + Real.log (1 - θ) * (t - S)) := by
    linear_combination -Real.log θ * hlin1 - Real.log (1 - θ) * hlin2
  have hexp_le : Real.log θ * S + Real.log (1 - θ) * (t - S) ≤
      -t * Real.binEntropy (S / t) := by
    linarith
  calc
    θ ^ S * (1 - θ) ^ (t - S)
        = Real.exp (Real.log θ * S + Real.log (1 - θ) * (t - S)) := by
          rw [Real.exp_add, ← Real.rpow_def_of_pos hθ0, ← Real.rpow_def_of_pos h1θ]
    _ ≤ Real.exp (-t * Real.binEntropy (S / t)) :=
          Real.exp_le_exp.mpr hexp_le
    _ = (S / t) ^ S * (1 - S / t) ^ (t - S) :=
          exp_neg_mul_binEntropy_div ht hS

/-- **Best constant bettor in hindsight**: for `1 ≤ t`, binary outcomes `∀ i, c i = 0 ∨ c i = 1`,
`0 < w₀`, `0 < o₁`, and `0 < o₂`, the normalized constant-bettor wealth
`constBettorWealth w₀ θ o₁ o₂ c / w₀` over `θ ∈ Set.Icc 0 1` achieves its maximum
`o₁ ^ S * o₂ ^ (t - S) * exp (-t * Real.binEntropy (S / t))` at the empirical frequency
`θ = S / t` where `S = ∑ i, c i`. -/
theorem isGreatest_constBettorWealth_div {t : ℕ} (ht : 1 ≤ t) {c : Fin t → ℝ}
    (hc : ∀ i, c i = 0 ∨ c i = 1) {w₀ o₁ o₂ : ℝ} (hw₀ : 0 < w₀) (ho₁ : 0 < o₁) (ho₂ : 0 < o₂) :
    IsGreatest ((fun θ ↦ constBettorWealth w₀ θ o₁ o₂ c / w₀) '' Set.Icc 0 1)
      (o₁ ^ (∑ i, c i) * o₂ ^ ((t : ℝ) - ∑ i, c i) *
        Real.exp (-(t : ℝ) * Real.binEntropy ((∑ i, c i) / t))) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp ht))
  set S : ℝ := ∑ i, c i
  have hc_mem : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ mem_Icc_of_eq_zero_or_one (hc i)
  have hS_mem : S ∈ Set.Icc (0 : ℝ) (t : ℝ) := sum_mem_Icc_natCast hc_mem
  have heval : ∀ {θ : ℝ}, θ ∈ Set.Icc (0 : ℝ) 1 →
      constBettorWealth w₀ θ o₁ o₂ c / w₀ =
        o₁ ^ S * o₂ ^ ((t : ℝ) - S) * (θ ^ S * (1 - θ) ^ ((t : ℝ) - S)) := by
    intro θ hθ
    rw [constBettorWealth_eq_rpow ho₁.le ho₂.le hθ hc, mul_assoc,
      mul_div_cancel_left₀ _ hw₀.ne', Real.mul_rpow ho₁.le hθ.1,
      Real.mul_rpow ho₂.le (sub_nonneg.mpr hθ.2)]
    ring
  refine ⟨⟨S / (t : ℝ), ⟨div_nonneg hS_mem.1 ht_pos.le, (div_le_one ht_pos).mpr hS_mem.2⟩, ?_⟩,
    ?_⟩
  · dsimp only
    rw [heval ⟨div_nonneg hS_mem.1 ht_pos.le, (div_le_one ht_pos).mpr hS_mem.2⟩,
      exp_neg_mul_binEntropy_div ht_pos hS_mem]
  · rintro _ ⟨θ, hθ, rfl⟩
    dsimp only
    rw [heval hθ, exp_neg_mul_binEntropy_div ht_pos hS_mem]
    exact mul_le_mul_of_nonneg_left (rpow_mul_one_sub_rpow_le_div ht_pos hS_mem hθ)
      (mul_pos (Real.rpow_pos_of_pos ho₁ _) (Real.rpow_pos_of_pos ho₂ _)).le

/-! ### Asymmetric Krichevsky–Trofimov Beta-mixture potential -/

/-- Normalized `Beta(1 / 2, 1 / 2)` moment ratio
`B(x + 1 / 2, t - x + 1 / 2) / B(1 / 2, 1 / 2)` appearing in the Krichevsky–Trofimov potential. -/
noncomputable def ktBetaRatio (t : ℕ) (x : ℝ) : ℝ :=
  ProbabilityTheory.beta (x + 1 / 2) ((t : ℝ) - x + 1 / 2) /
    ProbabilityTheory.beta (1 / 2) (1 / 2)

/-- Definitional formula for `ktBetaRatio`. -/
theorem ktBetaRatio_def (t : ℕ) (x : ℝ) :
    ktBetaRatio t x =
      ProbabilityTheory.beta (x + 1 / 2) ((t : ℝ) - x + 1 / 2) /
        ProbabilityTheory.beta (1 / 2) (1 / 2) := by rfl

/-- Evaluation of Euler's beta function at `(1 / 2, 1 / 2)`: `beta (1 / 2) (1 / 2) = π`. -/
theorem beta_half_half : ProbabilityTheory.beta (1 / 2) (1 / 2) = Real.pi := by
  rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq]
  norm_num
  exact Real.mul_self_sqrt Real.pi_pos.le

@[simp, grind =]
theorem ktBetaRatio_zero : ktBetaRatio 0 0 = 1 := by
  rw [ktBetaRatio_def]
  have hpos : 0 < ProbabilityTheory.beta (1 / 2) (1 / 2) :=
    beta_pos (by norm_num) (by norm_num)
  norm_num [div_self hpos.ne']

/-- Strict positivity of `ktBetaRatio t x` for `x ∈ Set.Icc 0 (t : ℝ)`. -/
theorem ktBetaRatio_pos {t : ℕ} {x : ℝ} (hx : x ∈ Set.Icc 0 (t : ℝ)) :
    0 < ktBetaRatio t x := by
  rw [ktBetaRatio_def]
  exact div_pos (beta_pos (by linarith [hx.1]) (by linarith [hx.2]))
    (beta_pos (by norm_num) (by norm_num))

/-- `Beta(1 / 2, 1 / 2)` mixed-moment representation of `ktBetaRatio t x` for
`x ∈ Set.Icc 0 (t : ℝ)`. -/
theorem integral_rpow_mul_one_sub_rpow_betaMeasure_half {t : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc 0 (t : ℝ)) :
    ∫ b, b ^ x * (1 - b) ^ ((t : ℝ) - x) ∂ProbabilityTheory.betaMeasure (1 / 2) (1 / 2) =
      ktBetaRatio t x := by
  rw [TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure (by norm_num) (by norm_num)
    (by linarith [hx.1]) (by linarith [hx.2]), ktBetaRatio_def, add_comm (1 / 2) x,
    add_comm (1 / 2) ((t : ℝ) - x)]

private lemma ae_ne_betaMeasure (α β c : ℝ) :
    ∀ᵐ b ∂ProbabilityTheory.betaMeasure α β, b ≠ c := by
  rw [ae_iff]
  simp only [not_ne_iff, Set.ofPred_eq_eq_singleton]
  exact (withDensity_absolutelyContinuous volume (betaPDF α β)) Real.volume_singleton

/-- Strict hindsight gap for the `Beta(1 / 2, 1 / 2)` mixture: for `1 ≤ t` and
`x ∈ Set.Icc 0 (t : ℝ)`, `ktBetaRatio t x < exp (-(t : ℝ) * Real.binEntropy (x / t))`. -/
theorem ktBetaRatio_lt_exp_neg_mul_binEntropy {t : ℕ} (ht : 1 ≤ t) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (t : ℝ)) :
    ktBetaRatio t x < Real.exp (-(t : ℝ) * Real.binEntropy (x / t)) := by
  set μ : Measure ℝ := ProbabilityTheory.betaMeasure (1 / 2) (1 / 2)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have ht_pos : (0 : ℝ) < (t : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp ht))
  set M : ℝ := (x / t) ^ x * (1 - x / t) ^ ((t : ℝ) - x)
  rw [← integral_rpow_mul_one_sub_rpow_betaMeasure_half hx,
    exp_neg_mul_binEntropy_div ht_pos hx]
  change (∫ b, b ^ x * (1 - b) ^ ((t : ℝ) - x) ∂μ) < M
  have hint_f : Integrable (fun b : ℝ ↦ b ^ x * (1 - b) ^ ((t : ℝ) - x)) μ :=
    (TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff
      (by norm_num) (by norm_num)).mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint_M : Integrable (fun _ : ℝ ↦ M) μ := integrable_const M
  have hae_lt : ∀ᵐ b ∂μ, b ^ x * (1 - b) ^ ((t : ℝ) - x) < M := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2),
      ae_ne_betaMeasure (1 / 2) (1 / 2) (x / t)] with b hb hb_ne
    dsimp only [M]
    rcases hx.1.eq_or_lt with rfl | hx0
    · simp only [Real.rpow_zero, one_mul, zero_div, sub_zero, Real.one_rpow]
      exact Real.rpow_lt_one (sub_pos.mpr hb.2).le (sub_lt_self 1 hb.1) ht_pos
    rcases hx.2.eq_or_lt with rfl | hxt
    · simp only [sub_self, Real.rpow_zero, mul_one, div_self ht_pos.ne', Real.one_rpow]
      exact Real.rpow_lt_one hb.1.le hb.2 ht_pos
    have hp_mem : x / t ∈ Set.Icc 0 1 :=
      ⟨div_nonneg hx0.le ht_pos.le, (div_le_one ht_pos).mpr hxt.le⟩
    have hkl_pos : 0 < binKLReal (x / t) b :=
      lt_of_le_of_ne (binKLReal_nonneg hp_mem hb) fun h0 ↦
        hb_ne ((binKLReal_eq_zero_iff hp_mem hb).mp h0.symm).symm
    rw [binKLReal_eq_neg_mul_log_sub_binEntropy hp_mem hb] at hkl_pos
    have hmul_kl := mul_pos ht_pos hkl_pos
    have hlin1 : (t : ℝ) * (x / t) = x := mul_div_cancel₀ x ht_pos.ne'
    have hlin2 : (t : ℝ) * (1 - x / t) = (t : ℝ) - x := by linarith
    have hident : (t : ℝ) * (-(x / t) * Real.log b - (1 - x / t) * Real.log (1 - b) -
        Real.binEntropy (x / t)) =
        -(t : ℝ) * Real.binEntropy (x / t) -
          (Real.log b * x + Real.log (1 - b) * ((t : ℝ) - x)) := by
      linear_combination -Real.log b * hlin1 - Real.log (1 - b) * hlin2
    have hexp_lt : Real.log b * x + Real.log (1 - b) * ((t : ℝ) - x) <
        -(t : ℝ) * Real.binEntropy (x / t) := by
      linarith
    calc
      b ^ x * (1 - b) ^ ((t : ℝ) - x)
          = Real.exp (Real.log b * x + Real.log (1 - b) * ((t : ℝ) - x)) := by
            rw [Real.exp_add, ← Real.rpow_def_of_pos hb.1,
              ← Real.rpow_def_of_pos (sub_pos.mpr hb.2)]
      _ < Real.exp (-(t : ℝ) * Real.binEntropy (x / t)) :=
            Real.exp_lt_exp.mpr hexp_lt
      _ = (x / t) ^ x * (1 - x / t) ^ ((t : ℝ) - x) :=
            exp_neg_mul_binEntropy_div ht_pos hx
  have hdiff_pos : 0 < ∫ b, (M - b ^ x * (1 - b) ^ ((t : ℝ) - x)) ∂μ := by
    have hnn : ∀ᵐ b ∂μ, 0 ≤ M - b ^ x * (1 - b) ^ ((t : ℝ) - x) :=
      hae_lt.mono fun b hlt ↦ sub_nonneg.mpr hlt.le
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun h0 ↦ ?_
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hnn (hint_M.sub hint_f)).mp h0.symm
    have hae_false : ∀ᵐ _b ∂μ, False := by
      filter_upwards [hae_lt, hae_zero] with b hlt hz
      simp only [Pi.zero_apply] at hz
      linarith
    have hμ0 : μ univ = 0 := by simpa using ae_iff.mp hae_false
    exact zero_ne_one (hμ0.symm.trans measure_univ)
  rw [integral_sub hint_M hint_f, integral_const, probReal_univ, one_smul] at hdiff_pos
  linarith

/-- Forward step recurrence of `ktBetaRatio` when both `t` and `x` increase by `1`. -/
theorem ktBetaRatio_succ_succ {t : ℕ} {x : ℝ} (hx : x ∈ Set.Icc 0 (t : ℝ)) :
    ktBetaRatio (t + 1) (x + 1) = ((x + 1 / 2) / (t + 1 : ℝ)) * ktBetaRatio t x := by
  rw [ktBetaRatio_def, ktBetaRatio_def]
  have harg1 : x + 1 + 1 / 2 = (x + 1 / 2) + 1 := by ring
  have harg2 : ((t + 1 : ℕ) : ℝ) - (x + 1) + 1 / 2 = (t : ℝ) - x + 1 / 2 := by push_cast; ring
  have hsum : (x + 1 / 2) + ((t : ℝ) - x + 1 / 2) = (t : ℝ) + 1 := by ring
  rw [harg1, harg2,
    ProbabilityTheory.beta_add_one_left (by linarith [hx.1]) (by linarith [hsum]),
    hsum, mul_div_assoc]

/-- Forward step recurrence of `ktBetaRatio` when `t` increases by `1` at fixed `x`. -/
theorem ktBetaRatio_succ {t : ℕ} {x : ℝ} (hx : x ∈ Set.Icc 0 (t : ℝ)) :
    ktBetaRatio (t + 1) x = (((t : ℝ) - x + 1 / 2) / (t + 1 : ℝ)) * ktBetaRatio t x := by
  rw [ktBetaRatio_def, ktBetaRatio_def]
  have harg : ((t + 1 : ℕ) : ℝ) - x + 1 / 2 = ((t : ℝ) - x + 1 / 2) + 1 := by push_cast; ring
  have hsum : ((t : ℝ) - x + 1 / 2) + (x + 1 / 2) = (t : ℝ) + 1 := by ring
  rw [harg, ProbabilityTheory.beta_comm (x + 1 / 2),
    ProbabilityTheory.beta_add_one_left (by linarith [hx.2]) (by linarith [hsum]),
    ProbabilityTheory.beta_comm ((t : ℝ) - x + 1 / 2), hsum, mul_div_assoc]

/-- Asymmetric Krichevsky–Trofimov potential
`ϕ̃_t(x; o₁, o₂) = o₁ ^ x * o₂ ^ (t - x) * ktBetaRatio t x`. -/
noncomputable def asymmetricKTPotential (t : ℕ) (x o₁ o₂ : ℝ) : ℝ :=
  o₁ ^ x * o₂ ^ ((t : ℝ) - x) * ktBetaRatio t x

/-- Definitional formula for `asymmetricKTPotential`. -/
theorem asymmetricKTPotential_def (t : ℕ) (x o₁ o₂ : ℝ) :
    asymmetricKTPotential t x o₁ o₂ = o₁ ^ x * o₂ ^ ((t : ℝ) - x) * ktBetaRatio t x := by rfl

@[simp, grind =]
theorem asymmetricKTPotential_zero (o₁ o₂ : ℝ) : asymmetricKTPotential 0 0 o₁ o₂ = 1 := by
  simp [asymmetricKTPotential_def]

/-- Strict positivity of `asymmetricKTPotential t x o₁ o₂` for `x ∈ Set.Icc 0 (t : ℝ)`,
`0 < o₁`, and `0 < o₂`. -/
theorem asymmetricKTPotential_pos {t : ℕ} {x o₁ o₂ : ℝ} (hx : x ∈ Set.Icc 0 (t : ℝ))
    (ho₁ : 0 < o₁) (ho₂ : 0 < o₂) :
    0 < asymmetricKTPotential t x o₁ o₂ :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos ho₁ _) (Real.rpow_pos_of_pos ho₂ _)) (ktBetaRatio_pos hx)

private lemma integrable_mul_rpow_betaMeasure_half {t : ℕ} {x : ℝ} (hx : x ∈ Set.Icc 0 (t : ℝ))
    {o₁ o₂ : ℝ} (ho₁ : 0 ≤ o₁) (ho₂ : 0 ≤ o₂) :
    Integrable (fun b : ℝ ↦ (o₁ * b) ^ x * (o₂ * (1 - b)) ^ ((t : ℝ) - x))
      (ProbabilityTheory.betaMeasure (1 / 2) (1 / 2)) := by
  have hint := ((TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff
    (α := 1 / 2) (β := 1 / 2) (q := x) (s := (t : ℝ) - x) (by norm_num) (by norm_num)).mpr
    ⟨by linarith [hx.1], by linarith [hx.2]⟩).const_mul (o₁ ^ x * o₂ ^ ((t : ℝ) - x))
  refine hint.congr ?_
  filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure (1 / 2) (1 / 2)] with b hb
  rw [Real.mul_rpow ho₁ hb.1, Real.mul_rpow ho₂ (sub_nonneg.mpr hb.2)]
  ring

/-- `Beta(1 / 2, 1 / 2)` mixture identity for `asymmetricKTPotential`: for `x ∈ Set.Icc 0 (t : ℝ)`
and nonnegative odds `0 ≤ o₁`, `0 ≤ o₂`,
`∫ b, (o₁ * b) ^ x * (o₂ * (1 - b)) ^ (t - x) ∂betaMeasure (1 / 2) (1 / 2) =
  asymmetricKTPotential t x o₁ o₂`. -/
theorem integral_rpow_mul_rpow_betaMeasure_eq_asymmetricKTPotential {t : ℕ} {x o₁ o₂ : ℝ}
    (hx : x ∈ Set.Icc 0 (t : ℝ)) (ho₁ : 0 ≤ o₁) (ho₂ : 0 ≤ o₂) :
    ∫ b, (o₁ * b) ^ x * (o₂ * (1 - b)) ^ ((t : ℝ) - x)
        ∂ProbabilityTheory.betaMeasure (1 / 2) (1 / 2) =
      asymmetricKTPotential t x o₁ o₂ := by
  have hae : (fun b : ℝ ↦ (o₁ * b) ^ x * (o₂ * (1 - b)) ^ ((t : ℝ) - x)) =ᵐ[
      ProbabilityTheory.betaMeasure (1 / 2) (1 / 2)]
      fun b : ℝ ↦ (o₁ ^ x * o₂ ^ ((t : ℝ) - x)) * (b ^ x * (1 - b) ^ ((t : ℝ) - x)) := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure (1 / 2) (1 / 2)] with b hb
    rw [Real.mul_rpow ho₁ hb.1, Real.mul_rpow ho₂ (sub_nonneg.mpr hb.2)]
    ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_rpow_mul_one_sub_rpow_betaMeasure_half hx, asymmetricKTPotential_def]

/-- Exact one-step consistency equality for `asymmetricKTPotential`: for `x ∈ Set.Icc 0 (t : ℝ)`,
`0 < o₁`, and `0 < o₂`,
`(1 / o₁) * asymmetricKTPotential (t + 1) (x + 1) o₁ o₂ +
  (1 / o₂) * asymmetricKTPotential (t + 1) x o₁ o₂ = asymmetricKTPotential t x o₁ o₂`. -/
theorem asymmetricKTPotential_consistency {t : ℕ} {x o₁ o₂ : ℝ} (hx : x ∈ Set.Icc 0 (t : ℝ))
    (ho₁ : 0 < o₁) (ho₂ : 0 < o₂) :
    (1 / o₁) * asymmetricKTPotential (t + 1) (x + 1) o₁ o₂ +
      (1 / o₂) * asymmetricKTPotential (t + 1) x o₁ o₂ =
      asymmetricKTPotential t x o₁ o₂ := by
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  have hexp1 : ((t + 1 : ℕ) : ℝ) - (x + 1) = (t : ℝ) - x := by push_cast; ring
  have hexp2 : ((t + 1 : ℕ) : ℝ) - x = ((t : ℝ) - x) + 1 := by push_cast; ring
  rw [asymmetricKTPotential_def, asymmetricKTPotential_def, asymmetricKTPotential_def,
    ktBetaRatio_succ_succ hx, ktBetaRatio_succ hx, hexp1, hexp2,
    Real.rpow_add_one ho₁.ne' x, Real.rpow_add_one ho₂.ne' ((t : ℝ) - x)]
  field_simp [ho₁.ne', ho₂.ne', ht1]
  ring

/-- One-step slice convexity of `asymmetricKTPotential`: for `x ∈ Set.Icc 0 (t : ℝ)`,
`0 < o₁`, and `0 < o₂`, `c ↦ asymmetricKTPotential (t + 1) (x + c) o₁ o₂` is convex on
`Set.Icc 0 1`. -/
theorem convexOn_asymmetricKTPotential_add {t : ℕ} {x o₁ o₂ : ℝ} (hx : x ∈ Set.Icc 0 (t : ℝ))
    (ho₁ : 0 < o₁) (ho₂ : 0 < o₂) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun c ↦ asymmetricKTPotential (t + 1) (x + c) o₁ o₂) := by
  set μ : Measure ℝ := ProbabilityTheory.betaMeasure (1 / 2) (1 / 2)
  have hmem_t1 : ∀ {c : ℝ}, c ∈ Set.Icc (0 : ℝ) 1 →
      x + c ∈ Set.Icc (0 : ℝ) ((t + 1 : ℕ) : ℝ) := fun hc ↦ by
    refine ⟨add_nonneg hx.1 hc.1, ?_⟩
    push_cast
    linarith [hx.2, hc.2]
  refine ⟨convex_Icc 0 1, fun c₁ hc₁ c₂ hc₂ u v hu hv huv ↦ ?_⟩
  have hcomb : u • c₁ + v • c₂ ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc 0 1) hc₁ hc₂ hu hv huv
  dsimp only
  rw [← integral_rpow_mul_rpow_betaMeasure_eq_asymmetricKTPotential (hmem_t1 hcomb) ho₁.le ho₂.le,
    ← integral_rpow_mul_rpow_betaMeasure_eq_asymmetricKTPotential (hmem_t1 hc₁) ho₁.le ho₂.le,
    ← integral_rpow_mul_rpow_betaMeasure_eq_asymmetricKTPotential (hmem_t1 hc₂) ho₁.le ho₂.le]
  simp only [smul_eq_mul]
  have hint1 := integrable_mul_rpow_betaMeasure_half (hmem_t1 hc₁) ho₁.le ho₂.le
  have hint2 := integrable_mul_rpow_betaMeasure_half (hmem_t1 hc₂) ho₁.le ho₂.le
  have hintc := integrable_mul_rpow_betaMeasure_half (hmem_t1 hcomb) ho₁.le ho₂.le
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint1.const_mul u) (hint2.const_mul v)]
  refine integral_mono_ae hintc ((hint1.const_mul u).add (hint2.const_mul v)) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2)] with b hb
  have hob1 : 0 < o₁ * b := mul_pos ho₁ hb.1
  have hob2 : 0 < o₂ * (1 - b) := mul_pos ho₂ (sub_pos.mpr hb.2)
  let L : ℝ → ℝ := fun c ↦
    Real.log (o₁ * b) * (x + c) + Real.log (o₂ * (1 - b)) * (((t + 1 : ℕ) : ℝ) - (x + c))
  have hpow_eq : ∀ c : ℝ,
      (o₁ * b) ^ (x + c) * (o₂ * (1 - b)) ^ (((t + 1 : ℕ) : ℝ) - (x + c)) = Real.exp (L c) := by
    intro c
    dsimp only [L]
    rw [Real.exp_add, ← Real.rpow_def_of_pos hob1, ← Real.rpow_def_of_pos hob2]
  have hL_aff : L (u * c₁ + v * c₂) = u * L c₁ + v * L c₂ := by
    dsimp only [L]
    linear_combination
      -(Real.log (o₁ * b) * x + Real.log (o₂ * (1 - b)) * (((t + 1 : ℕ) : ℝ) - x)) * huv
  rw [hpow_eq (u * c₁ + v * c₂), hpow_eq c₁, hpow_eq c₂, hL_aff]
  exact convexOn_exp.2 trivial trivial hu hv huv

end Papers.arxiv_2207_12382
