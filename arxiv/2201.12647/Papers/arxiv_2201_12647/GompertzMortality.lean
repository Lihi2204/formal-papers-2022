module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova,
   "Supercentenarian paradox", arXiv:2201.12647, https://arxiv.org/abs/2201.12647. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GompertzMakeham
public import Papers.arxiv_2201_12647.TailRegimes

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gompertz.Cdf

/-!
# Gompertz and Gompertz–Makeham Actuarial Mortality Models

Formalization under standard Lean axioms of the Gompertz and Gompertz–Makeham mortality
calculations from Sections 1–2 (`\label{s1}`, lines 162–322) and Buffon's 1777 odds comparison from
Section 3 (lines 352–356) of Vladimir Gurvich and Mariya Naumova, *Supercentenarian paradox*
(`arXiv:2201.12647`).

## Main declarations

- `Papers.arxiv_2201_12647.gompertzPDFReal_eq_exp_add`,
  `Papers.arxiv_2201_12647.cdf_gompertzMeasure_of_nonneg`,
  `Papers.arxiv_2201_12647.survivalFun_gompertzMeasure_of_nonneg`,
  `Papers.arxiv_2201_12647.condSurvivalProb_gompertzMeasure`,
  `Papers.arxiv_2201_12647.strictAntiOn_condSurvivalProb_gompertzMeasure`: Gompertz density,
  CDF, survival function, conditional survival ratio $\exp(-\eta e^{b t}(e^{b \Delta t} - 1))$, and
  strict antitonicity in current age $t$.
- `Papers.arxiv_2201_12647.gompertzBetThreshold`,
  `Papers.arxiv_2201_12647.condSurvivalProb_gompertzMeasure_ge_iff`,
  `Papers.arxiv_2201_12647.condSurvivalProb_gompertzMeasure_le_iff`,
  `Papers.arxiv_2201_12647.not_isLeast_gompertzBetThreshold_ge`: exact threshold age
  $t^* = b^{-1}\log((-\log p)/(\eta(e^{b \Delta t} - 1)))$, proving it is the greatest age with
  winning probability $\ge p$ (and least age with winning probability $\le p$), together with a
  counterexample to the paper's stated minimality direction on line 181.
- `Papers.arxiv_2201_12647.gompertzMode`,
  `Papers.arxiv_2201_12647.gompertzPDFReal_le_mode`,
  `Papers.arxiv_2201_12647.gompertzPDFReal_lt_mode_of_ne`,
  `Papers.arxiv_2201_12647.isMaxOn_gompertzPDFReal_seventyFive_iff`: unique interior mode
  $-b^{-1}\log \eta$ of the Gompertz density for $\eta \in (0, 1)$, and equivalence of mode $75$
  with $b = -(1 / 75)\log \eta$.
- `Papers.arxiv_2201_12647.gompertzMode75Threshold`,
  `Papers.arxiv_2201_12647.gompertzBetThreshold_mode75`,
  `Papers.arxiv_2201_12647.gompertzMode75Threshold_three_second_bounds`,
  `Papers.arxiv_2201_12647.one_hundred_twenty_five_lt_gompertzMode75Threshold_eight_day`:
  closed-form mode-$75$ threshold curves and verified numerical lower bounds exceeding $125$ years
  (and $t \in (128, 130)$ for $\eta = e^{-75/3}$, $b = 1/3$, $\Delta t = 1\,\mathrm{s}$).
- `Papers.arxiv_2201_12647.condSurvivalProb_gompertzMakehamMeasure`,
  `Papers.arxiv_2201_12647.tendsto_condSurvivalProb_gompertzMakehamMeasure_atTop`,
  `Papers.arxiv_2201_12647.exists_threshold_condSurvivalProb_gompertzMakehamMeasure_lt`,
  `Papers.arxiv_2201_12647.forall_lt_threshold_condSurvivalProb_gompertzMeasure_gt`:
  Gompertz–Makeham conditional survival, asymptotic extinction as $t \to \infty$, and practical
  threshold dominance when all ages in a population lie below $t^*$.

## Source correspondence

`main.tex`:
- Section 1 (`\label{s1}`, lines 162–180): `gompertzPDFReal_eq_exp_add`,
  `cdf_gompertzMeasure_of_nonneg`, `survivalFun_gompertzMeasure_of_nonneg`,
  `condSurvivalProb_gompertzMeasure`.
- Section 1 (lines 181–184): `gompertzBetThreshold`, `condSurvivalProb_gompertzMeasure_ge_iff`,
  `condSurvivalProb_gompertzMeasure_le_iff`, `not_isLeast_gompertzBetThreshold_ge`,
  `gompertzMode`, `gompertzPDFReal_le_mode`, `isMaxOn_gompertzPDFReal_seventyFive_iff`.
- Section 1 (Table 1 / `\ref{t1}`, Fig. 1 / `\ref{f2}`, lines 208–301) & Section 2 (line 313):
  `gompertzMode75Threshold`, `gompertzBetThreshold_mode75`,
  `gompertzMode75Threshold_three_second_bounds`,
  `one_hundred_twenty_five_lt_gompertzMode75Threshold_eight_day`.
- Section 2 (lines 302–322): `condSurvivalProb_gompertzMakehamMeasure`,
  `tendsto_condSurvivalProb_gompertzMakehamMeasure_atTop`,
  `exists_threshold_condSurvivalProb_gompertzMakehamMeasure_lt`,
  `forall_lt_threshold_condSurvivalProb_gompertzMeasure_gt`.
- Section 3 (lines 352–356): `buffon_odds_one_day_death_prob_lt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_12647

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Topology

/-! ### 1. Gompertz density, distribution function, and conditional survival -/

section GompertzSurvival

/-- Algebraic identity matching the unnumbered Gompertz density formula in Section 1 of the paper:
on `(0, ∞)`, `gompertzPDFReal η b x` equals
`b * η * Real.exp (η + b * x - η * Real.exp (b * x))`. -/
theorem gompertzPDFReal_eq_exp_add {η b x : ℝ} (hη : 0 < η) (hb : 0 < b) (hx : 0 < x) :
    gompertzPDFReal η b x = b * η * Real.exp (η + b * x - η * Real.exp (b * x)) := by
  rw [gompertzPDFReal_of_pos hη hb hx, mul_comm η b, mul_assoc (b * η), ← Real.exp_add]
  congr 2
  ring

/-- Closed-form cumulative distribution function of `gompertzMeasure η b` on `[0, ∞)` (the
unnumbered Gompertz CDF formula in Section 1 of the paper). -/
theorem cdf_gompertzMeasure_of_nonneg {η b x : ℝ} (hη : 0 < η) (hb : 0 < b) (hx : 0 ≤ x) :
    cdf (gompertzMeasure η b) x = 1 - Real.exp (-η * (Real.exp (b * x) - 1)) := by
  rw [← gompertzMakehamMeasure_zero_makeham η b,
    cdf_gompertzMakehamMeasure_eq hη hb le_rfl x]
  split_ifs with h
  · have hx0 : x = 0 := le_antisymm h hx
    simp [hx0]
  · simp

/-- Closed-form survival function of `gompertzMeasure η b` on `[0, ∞)`. -/
theorem survivalFun_gompertzMeasure_of_nonneg {η b x : ℝ} (hη : 0 < η) (hb : 0 < b) (hx : 0 ≤ x) :
    survivalFun (gompertzMeasure η b) x = Real.exp (-η * (Real.exp (b * x) - 1)) := by
  rw [survivalFun_def, cdf_gompertzMeasure_of_nonneg hη hb hx]
  ring

/-- Conditional survival probability for the Gompertz law on `[0, ∞)` (the unnumbered Gompertz
conditional survival formula in Section 1 of the paper):
`condSurvivalProb (gompertzMeasure η b) t Δt` equals
`Real.exp (-η * Real.exp (b * t) * (Real.exp (b * Δt) - 1))`. -/
theorem condSurvivalProb_gompertzMeasure {η b t Δt : ℝ} (hη : 0 < η) (hb : 0 < b)
    (ht : 0 ≤ t) (hΔt : 0 ≤ Δt) :
    condSurvivalProb (gompertzMeasure η b) t Δt =
      Real.exp (-η * Real.exp (b * t) * (Real.exp (b * Δt) - 1)) := by
  rw [condSurvivalProb_def, ← gompertzMakehamMeasure_zero_makeham η b,
    survivalFun_div_gompertzMakehamMeasure hη hb le_rfl ht hΔt]
  simp

/-- For fixed `η > 0`, `b > 0`, and `Δt > 0`, the Gompertz conditional survival probability is
strictly antitone (strictly decreasing) in current age `t` on `[0, ∞)`. -/
theorem strictAntiOn_condSurvivalProb_gompertzMeasure {η b Δt : ℝ} (hη : 0 < η) (hb : 0 < b)
    (hΔt : 0 < Δt) :
    StrictAntiOn (fun t ↦ condSurvivalProb (gompertzMeasure η b) t Δt) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  dsimp only
  rw [condSurvivalProb_gompertzMeasure hη hb ht₁ hΔt.le,
    condSurvivalProb_gompertzMeasure hη hb ht₂ hΔt.le, Real.exp_lt_exp]
  have hexp_lt : Real.exp (b * t₁) < Real.exp (b * t₂) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hb)
  have hfactor : 0 < η * (Real.exp (b * Δt) - 1) :=
    mul_pos hη (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hb hΔt)))
  have hmul : η * (Real.exp (b * Δt) - 1) * Real.exp (b * t₁) <
      η * (Real.exp (b * Δt) - 1) * Real.exp (b * t₂) :=
    mul_lt_mul_of_pos_left hexp_lt hfactor
  linarith

end GompertzSurvival

/-! ### 2. Bet-probability threshold age and monotonicity direction -/

section GompertzThreshold

/-- Threshold age $t^* = b^{-1}\log((-\log p)/(\eta(e^{b \Delta t} - 1)))$ solving
$\exp(-\eta e^{b t}(e^{b \Delta t} - 1)) = p$. -/
def gompertzBetThreshold (η b Δt p : ℝ) : ℝ :=
  Real.log (-Real.log p / (η * (Real.exp (b * Δt) - 1))) / b

/-- Definitional expansion of `gompertzBetThreshold`. -/
theorem gompertzBetThreshold_def (η b Δt p : ℝ) :
    gompertzBetThreshold η b Δt p =
      Real.log (-Real.log p / (η * (Real.exp (b * Δt) - 1))) / b := by rfl

private lemma gompertzBetThreshold_ratio_pos {η b Δt p : ℝ} (hη : 0 < η) (hb : 0 < b)
    (hΔt : 0 < Δt) (hp₀ : 0 < p) (hp₁ : p < 1) :
    0 < -Real.log p / (η * (Real.exp (b * Δt) - 1)) := by
  have hlog : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp₀ hp₁)
  have hexp : 0 < η * (Real.exp (b * Δt) - 1) :=
    mul_pos hη (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hb hΔt)))
  exact div_pos hlog hexp

/-- For `0 < η`, `0 < b`, `0 ≤ t`, `0 < Δt`, and `p ∈ (0, 1)`, the probability of winning the bet
$B(t, \Delta t)$ is at least `p` if and only if `t ≤ gompertzBetThreshold η b Δt p`. -/
theorem condSurvivalProb_gompertzMeasure_ge_iff {η b t Δt p : ℝ} (hη : 0 < η) (hb : 0 < b)
    (ht : 0 ≤ t) (hΔt : 0 < Δt) (hp₀ : 0 < p) (hp₁ : p < 1) :
    p ≤ condSurvivalProb (gompertzMeasure η b) t Δt ↔ t ≤ gompertzBetThreshold η b Δt p := by
  have hexp_pos : 0 < η * (Real.exp (b * Δt) - 1) :=
    mul_pos hη (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hb hΔt)))
  have hrat_pos : 0 < -Real.log p / (η * (Real.exp (b * Δt) - 1)) :=
    gompertzBetThreshold_ratio_pos hη hb hΔt hp₀ hp₁
  rw [condSurvivalProb_gompertzMeasure hη hb ht hΔt.le, ← Real.log_le_iff_le_exp hp₀]
  have h1 : Real.log p ≤ -η * Real.exp (b * t) * (Real.exp (b * Δt) - 1) ↔
      Real.exp (b * t) * (η * (Real.exp (b * Δt) - 1)) ≤ -Real.log p := by
    constructor <;> intro h <;> linarith
  rw [h1, ← le_div_iff₀ hexp_pos, ← Real.le_log_iff_exp_le hrat_pos, ← le_div_iff₀' hb,
    gompertzBetThreshold_def]

/-- For `0 < η`, `0 < b`, `0 ≤ t`, `0 < Δt`, and `p ∈ (0, 1)`, the probability of winning the bet
$B(t, \Delta t)$ is at most `p` if and only if `gompertzBetThreshold η b Δt p ≤ t`. -/
theorem condSurvivalProb_gompertzMeasure_le_iff {η b t Δt p : ℝ} (hη : 0 < η) (hb : 0 < b)
    (ht : 0 ≤ t) (hΔt : 0 < Δt) (hp₀ : 0 < p) (hp₁ : p < 1) :
    condSurvivalProb (gompertzMeasure η b) t Δt ≤ p ↔ gompertzBetThreshold η b Δt p ≤ t := by
  have hexp_pos : 0 < η * (Real.exp (b * Δt) - 1) :=
    mul_pos hη (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hb hΔt)))
  have hrat_pos : 0 < -Real.log p / (η * (Real.exp (b * Δt) - 1)) :=
    gompertzBetThreshold_ratio_pos hη hb hΔt hp₀ hp₁
  rw [condSurvivalProb_gompertzMeasure hη hb ht hΔt.le, ← Real.le_log_iff_exp_le hp₀]
  have h1 : -η * Real.exp (b * t) * (Real.exp (b * Δt) - 1) ≤ Real.log p ↔
      -Real.log p ≤ Real.exp (b * t) * (η * (Real.exp (b * Δt) - 1)) := by
    constructor <;> intro h <;> linarith
  rw [h1, ← div_le_iff₀ hexp_pos, ← Real.log_le_iff_le_exp hrat_pos, ← div_le_iff₀' hb,
    gompertzBetThreshold_def]

/-- Strict threshold equivalence: `condSurvivalProb (gompertzMeasure η b) t Δt < p` if and only if
`gompertzBetThreshold η b Δt p < t`. -/
theorem condSurvivalProb_gompertzMeasure_lt_iff {η b t Δt p : ℝ} (hη : 0 < η) (hb : 0 < b)
    (ht : 0 ≤ t) (hΔt : 0 < Δt) (hp₀ : 0 < p) (hp₁ : p < 1) :
    condSurvivalProb (gompertzMeasure η b) t Δt < p ↔ gompertzBetThreshold η b Δt p < t := by
  rw [← not_le, condSurvivalProb_gompertzMeasure_ge_iff hη hb ht hΔt hp₀ hp₁, not_le]

/-- At a nonnegative threshold age `t* = gompertzBetThreshold η b Δt p`, the Gompertz conditional
survival probability equals `p`. -/
theorem condSurvivalProb_gompertzMeasure_threshold {η b Δt p : ℝ} (hη : 0 < η) (hb : 0 < b)
    (hΔt : 0 < Δt) (hp₀ : 0 < p) (hp₁ : p < 1) (ht : 0 ≤ gompertzBetThreshold η b Δt p) :
    condSurvivalProb (gompertzMeasure η b) (gompertzBetThreshold η b Δt p) Δt = p :=
  le_antisymm
    ((condSurvivalProb_gompertzMeasure_le_iff hη hb ht hΔt hp₀ hp₁).mpr le_rfl)
    ((condSurvivalProb_gompertzMeasure_ge_iff hη hb ht hΔt hp₀ hp₁).mpr le_rfl)

/-- Counterexample to the minimality wording on line 181 of the paper: for `η = Real.exp (-25)`,
`b = 1 / 3`, `Δt = 1`, and `p = 1 / 2`, the threshold `t* = gompertzBetThreshold η b Δt p` is
strictly positive (`t* > 75`), and at age `0 < t*` the probability of winning the bet already
exceeds `1 / 2`; thus `t*` is not minimal among nonnegative ages with winning probability `≥ p`. -/
theorem not_isLeast_gompertzBetThreshold_ge :
    let η : ℝ := Real.exp (-25)
    let b : ℝ := 1 / 3
    let Δt : ℝ := 1
    let p : ℝ := 1 / 2
    0 < gompertzBetThreshold η b Δt p ∧
      p ≤ condSurvivalProb (gompertzMeasure η b) 0 Δt ∧
      ¬ IsLeast {t : ℝ | 0 ≤ t ∧ p ≤ condSurvivalProb (gompertzMeasure η b) t Δt}
        (gompertzBetThreshold η b Δt p) := by
  dsimp only
  have hη : 0 < Real.exp (-25) := Real.exp_pos _
  have hb : (0 : ℝ) < 1 / 3 := by norm_num
  have hΔt : (0 : ℝ) < 1 := zero_lt_one
  have hp₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hp₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have ht_pos : 0 < gompertzBetThreshold (Real.exp (-25)) (1 / 3) 1 (1 / 2) := by
    rw [gompertzBetThreshold_def]
    refine div_pos (Real.log_pos ?_) hb
    rw [one_lt_div (mul_pos hη (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hb hΔt))))]
    have hlog2 : 1 / 2 < -Real.log (1 / 2 : ℝ) := by
      rw [one_div, Real.log_inv, neg_neg]
      linarith [Real.log_two_gt_d9]
    have hexp_lt : Real.exp (-25) * (Real.exp (1 / 3 * 1) - 1) < 1 / 2 := by
      have he13 : Real.exp (1 / 3 : ℝ) < 2 := by
        have h3 : Real.exp (1 / 3 : ℝ) ^ 3 < (2 : ℝ) ^ 3 := by
          rw [← Real.exp_nat_mul]
          norm_num
          linarith [Real.exp_one_lt_d9]
        by_contra hle
        push Not at hle
        have hpow : (2 : ℝ) ^ 3 ≤ Real.exp (1 / 3 : ℝ) ^ 3 :=
          pow_le_pow_left₀ zero_le_two hle 3
        linarith
      have he25 : Real.exp (-25 : ℝ) < 1 / 4 := by
        have h1 : Real.exp (-1 : ℝ) < 1 / 2 := Real.exp_neg_one_lt_half
        calc
          Real.exp (-25 : ℝ) = Real.exp (-1 : ℝ) ^ 25 := by
            rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (1 / 2 : ℝ) ^ 25 := pow_le_pow_left₀ (Real.exp_pos _).le h1.le 25
          _ < 1 / 4 := by norm_num
      nlinarith [Real.exp_pos (-25 : ℝ)]
    linarith
  have hzero_ge : (1 / 2 : ℝ) ≤
      condSurvivalProb (gompertzMeasure (Real.exp (-25)) (1 / 3)) 0 1 :=
    (condSurvivalProb_gompertzMeasure_ge_iff hη hb le_rfl hΔt hp₀ hp₁).mpr ht_pos.le
  refine ⟨ht_pos, hzero_ge, fun hleast ↦ ?_⟩
  have hle : gompertzBetThreshold (Real.exp (-25)) (1 / 3) 1 (1 / 2) ≤ 0 :=
    hleast.2 ⟨le_rfl, hzero_ge⟩
  linarith

end GompertzThreshold

/-! ### 3. Mode of the Gompertz distribution and mode-75 parameterization -/

section GompertzMode

/-- Interior mode `-Real.log η / b` of the Gompertz density for `η ∈ (0, 1)` and `b > 0`. -/
def gompertzMode (η b : ℝ) : ℝ :=
  -Real.log η / b

/-- Definitional expansion of `gompertzMode`. -/
theorem gompertzMode_def (η b : ℝ) :
    gompertzMode η b = -Real.log η / b := by rfl

/-- When `η ∈ (0, 1)` and `b > 0`, `gompertzMode η b` is strictly positive. -/
theorem gompertzMode_pos {η b : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) (hb : 0 < b) :
    0 < gompertzMode η b :=
  div_pos (neg_pos.mpr (Real.log_neg hη₀ hη₁)) hb

/-- Evaluation of `gompertzPDFReal` at `gompertzMode η b`: `b * Real.exp (η - 1)`. -/
theorem gompertzPDFReal_gompertzMode {η b : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) (hb : 0 < b) :
    gompertzPDFReal η b (gompertzMode η b) = b * Real.exp (η - 1) := by
  have hm_pos : 0 < gompertzMode η b := gompertzMode_pos hη₀ hη₁ hb
  rw [gompertzPDFReal_of_pos hη₀ hb hm_pos, gompertzMode_def, mul_div_cancel₀ _ hb.ne',
    Real.exp_neg, Real.exp_log hη₀,
    show η * b * η⁻¹ = b * (η * η⁻¹) by ring, mul_inv_cancel₀ hη₀.ne', mul_one]
  congr 2
  field_simp [hη₀.ne']
  ring

private lemma mul_exp_neg_le_exp_neg_one (u : ℝ) :
    u * Real.exp (-u) ≤ Real.exp (-1) := by
  have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  calc
    u * Real.exp (-u) ≤ Real.exp (u - 1) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-1) := by
      rw [← Real.exp_add]
      congr 1
      ring

private lemma mul_exp_neg_lt_exp_neg_one {u : ℝ} (hu : u ≠ 1) :
    u * Real.exp (-u) < Real.exp (-1) := by
  have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu
  have h1 : u < Real.exp (u - 1) := by
    linarith [Real.add_one_lt_exp hne]
  calc
    u * Real.exp (-u) < Real.exp (u - 1) * Real.exp (-u) :=
      mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
    _ = Real.exp (-1) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Global maximality of `gompertzMode η b` on `[0, ∞)` for `η ∈ (0, 1)` and `b > 0`. -/
theorem gompertzPDFReal_le_mode {η b x : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) (hb : 0 < b) (hx : 0 ≤ x) :
    gompertzPDFReal η b x ≤ gompertzPDFReal η b (gompertzMode η b) := by
  rw [gompertzPDFReal_gompertzMode hη₀ hη₁ hb]
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [gompertzPDFReal_of_nonpos le_rfl]
    positivity
  · rw [gompertzPDFReal_of_pos hη₀ hb hx_pos]
    set u : ℝ := η * Real.exp (b * x)
    have hrewrite :
        η * b * Real.exp (b * x) * Real.exp (-η * (Real.exp (b * x) - 1)) =
          b * Real.exp η * (u * Real.exp (-u)) := by
      dsimp only [u]
      rw [show -η * (Real.exp (b * x) - 1) = η + -(η * Real.exp (b * x)) by ring,
        Real.exp_add]
      ring
    rw [hrewrite, show b * Real.exp (η - 1) = b * Real.exp η * Real.exp (-1) by
      rw [sub_eq_add_neg, Real.exp_add]; ring]
    exact mul_le_mul_of_nonneg_left (mul_exp_neg_le_exp_neg_one u) (by positivity)

/-- Strict global maximality of `gompertzMode η b` on `[0, ∞)`: any `x ≥ 0` distinct from
`gompertzMode η b` has strictly smaller density. -/
theorem gompertzPDFReal_lt_mode_of_ne {η b x : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) (hb : 0 < b)
    (hx : 0 ≤ x) (hne : x ≠ gompertzMode η b) :
    gompertzPDFReal η b x < gompertzPDFReal η b (gompertzMode η b) := by
  rw [gompertzPDFReal_gompertzMode hη₀ hη₁ hb]
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [gompertzPDFReal_of_nonpos le_rfl]
    positivity
  · rw [gompertzPDFReal_of_pos hη₀ hb hx_pos]
    set u : ℝ := η * Real.exp (b * x)
    have hu1 : u ≠ 1 := by
      intro hu_eq
      apply hne
      have hu_eq' : η * Real.exp (b * x) = 1 := hu_eq
      have hexp : Real.exp (b * x) = η⁻¹ := by
        calc
          Real.exp (b * x) = η⁻¹ * (η * Real.exp (b * x)) := by field_simp [hη₀.ne']
          _ = η⁻¹ * 1 := by rw [hu_eq']
          _ = η⁻¹ := mul_one _
      have hbx : b * x = -Real.log η :=
        Real.exp_injective (by rw [hexp, Real.exp_neg, Real.exp_log hη₀])
      rw [gompertzMode_def]
      field_simp [hb.ne']
      linarith
    have hrewrite :
        η * b * Real.exp (b * x) * Real.exp (-η * (Real.exp (b * x) - 1)) =
          b * Real.exp η * (u * Real.exp (-u)) := by
      dsimp only [u]
      rw [show -η * (Real.exp (b * x) - 1) = η + -(η * Real.exp (b * x)) by ring,
        Real.exp_add]
      ring
    rw [hrewrite, show b * Real.exp (η - 1) = b * Real.exp η * Real.exp (-1) by
      rw [sub_eq_add_neg, Real.exp_add]; ring]
    exact mul_lt_mul_of_pos_left (mul_exp_neg_lt_exp_neg_one hu1) (by positivity)

/-- For `η ∈ (0, 1)` and `b > 0`, `gompertzMode η b = 75` iff `b = -(1 / 75) * Real.log η`. -/
theorem gompertzMode_eq_seventyFive_iff {η b : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) (hb : 0 < b) :
    gompertzMode η b = 75 ↔ b = -(1 / 75) * Real.log η := by
  have hlog : 0 < -Real.log η := neg_pos.mpr (Real.log_neg hη₀ hη₁)
  rw [gompertzMode_def]
  constructor
  · intro h
    have hmul : -Real.log η = 75 * b := (div_eq_iff hb.ne').mp h
    linarith
  · intro h
    have hne : Real.log η ≠ 0 := (Real.log_neg hη₀ hη₁).ne
    rw [h]
    field_simp [hne]

/-- Characterization of mode `75` on `[0, ∞)` (Section 1, line 184): for `η ∈ (0, 1)` and
`b > 0`, `75` maximizes `gompertzPDFReal η b` on `[0, ∞)` iff `b = -(1 / 75) * Real.log η`. -/
theorem isMaxOn_gompertzPDFReal_seventyFive_iff {η b : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) (hb : 0 < b) :
    IsMaxOn (gompertzPDFReal η b) (Set.Ici 0) 75 ↔ b = -(1 / 75) * Real.log η := by
  constructor
  · intro hmax
    rw [← gompertzMode_eq_seventyFive_iff hη₀ hη₁ hb]
    by_contra hne
    have hlt := gompertzPDFReal_lt_mode_of_ne hη₀ hη₁ hb (by norm_num : (0 : ℝ) ≤ 75)
      (Ne.symm hne)
    have hle : gompertzPDFReal η b (gompertzMode η b) ≤ gompertzPDFReal η b 75 :=
      hmax (gompertzMode_pos hη₀ hη₁ hb).le
    linarith
  · intro h
    rw [← gompertzMode_eq_seventyFive_iff hη₀ hη₁ hb] at h
    rw [← h]
    exact fun x hx ↦ gompertzPDFReal_le_mode hη₀ hη₁ hb hx

end GompertzMode

/-! ### 4. Mode-75 curves (Fig. 1) and benchmark numerical bounds -/

section Mode75Benchmarks

/-- Threshold curve `k * (Real.log (Real.log 2) + 75 / k - Real.log (Real.exp (Δt / k) - 1))`
for a mode-`75` Gompertz distribution with `η = Real.exp (-75 / k)`, `b = 1 / k`, and `p = 1 / 2`
(Fig. 1 / `\ref{f2}` of the paper). -/
def gompertzMode75Threshold (k Δt : ℝ) : ℝ :=
  k * (Real.log (Real.log 2) + 75 / k - Real.log (Real.exp (Δt / k) - 1))

/-- Definitional expansion of `gompertzMode75Threshold`. -/
theorem gompertzMode75Threshold_def (k Δt : ℝ) :
    gompertzMode75Threshold k Δt =
      k * (Real.log (Real.log 2) + 75 / k - Real.log (Real.exp (Δt / k) - 1)) := by rfl

/-- Exact specialization of `gompertzBetThreshold` to `η = Real.exp (-75 / k)`, `b = 1 / k`,
and `p = 1 / 2` for `k > 0` and `Δt > 0`. -/
theorem gompertzBetThreshold_mode75 {k Δt : ℝ} (hk : 0 < k) (hΔt : 0 < Δt) :
    gompertzBetThreshold (Real.exp (-75 / k)) (1 / k) Δt (1 / 2) =
      gompertzMode75Threshold k Δt := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp_pos : 0 < Real.exp (Δt / k) - 1 :=
    sub_pos.mpr (one_lt_exp_iff.mpr (div_pos hΔt hk))
  have hneg_log : -Real.log (1 / 2 : ℝ) = Real.log 2 := by
    rw [one_div, Real.log_inv, neg_neg]
  rw [gompertzBetThreshold_def, gompertzMode75Threshold_def, hneg_log, one_div_mul_eq_div,
    div_div_eq_mul_div, div_one]
  have hratio :
      Real.log 2 / (Real.exp (-75 / k) * (Real.exp (Δt / k) - 1)) =
        Real.log 2 * Real.exp (75 / k) / (Real.exp (Δt / k) - 1) := by
    rw [show (-75 : ℝ) / k = -(75 / k) by ring, Real.exp_neg, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [hratio, Real.log_div (by positivity) hexp_pos.ne',
    Real.log_mul hlog2.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

private lemma log_log_two_bounds :
    -(37 / 100 : ℝ) < Real.log (Real.log 2) ∧ Real.log (Real.log 2) < -(36 / 100 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlo_exp : Real.exp (-(37 / 100 : ℝ)) < Real.log 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 37 / 100 by norm_num) 4
    have hpoly : (1446 / 1000 : ℝ) ≤ Real.exp (37 / 100 : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have h2 : Real.exp (-(37 / 100 : ℝ)) = (Real.exp (37 / 100 : ℝ))⁻¹ := Real.exp_neg _
    have hinv : (Real.exp (37 / 100 : ℝ))⁻¹ ≤ (1446 / 1000 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hpoly
    norm_num at hinv
    linarith [Real.log_two_gt_d9]
  have hhi_exp : Real.log 2 < Real.exp (-(36 / 100 : ℝ)) := by
    have hbnd := Real.exp_bound (x := 36 / 100) (by norm_num) (n := 4) (by norm_num)
    have hexp_le : Real.exp (36 / 100 : ℝ) ≤ 144 / 100 := by
      have habs := (abs_sub_le_iff.mp hbnd).1
      norm_num [Finset.sum_range_succ, Nat.factorial] at habs
      linarith
    have h2 : Real.exp (-(36 / 100 : ℝ)) = (Real.exp (36 / 100 : ℝ))⁻¹ := Real.exp_neg _
    have hinv : (144 / 100 : ℝ)⁻¹ ≤ (Real.exp (36 / 100 : ℝ))⁻¹ :=
      inv_anti₀ (Real.exp_pos _) hexp_le
    norm_num at hinv
    linarith [Real.log_two_lt_d9]
  exact ⟨(Real.lt_log_iff_exp_lt hlog2_pos).mpr hlo_exp,
    (Real.log_lt_iff_lt_exp hlog2_pos).mpr hhi_exp⟩

private lemma log_three_bounds :
    (1098612287 / 1000000000 : ℝ) < Real.log 3 ∧ Real.log 3 < (1098612289 / 1000000000 : ℝ) := by
  have h := abs_sub_le_iff.mp Real.log_three_near_10
  constructor <;> linarith

private lemma log_exp_sub_one_bounds {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1 / 1000) :
    Real.log x ≤ Real.log (Real.exp x - 1) ∧
      Real.log (Real.exp x - 1) ≤ Real.log ((101 / 100) * x) := by
  have hlo : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hhi : Real.exp x - 1 ≤ (101 / 100) * x := by
    have hneg : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
    have hmul : (-x + 1) * Real.exp x ≤ 1 := by
      calc
        (-x + 1) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_right hneg (Real.exp_pos x).le
        _ = Real.exp (-x + x) := (Real.exp_add (-x) x).symm
        _ = 1 := by simp
    nlinarith
  exact ⟨Real.log_le_log hx₀ hlo,
    Real.log_le_log (sub_pos.mpr (one_lt_exp_iff.mpr hx₀)) hhi⟩

/-- Benchmark verification for Section 1 (line 300, Table `\ref{t1}` row `1 second` column
`e^{-75/3}`) and Section 2 (line 313): for `η = e^{-75/3}`, `b = 1 / 3`, and
`Δt = 1 / (365 * 24 * 60 * 60)` (one second), the 50% threshold age lies strictly between `128`
and `130` years (hence strictly exceeds `125` years). -/
theorem gompertzMode75Threshold_three_second_bounds :
    let Δt : ℝ := 1 / (365 * 24 * 60 * 60)
    128 < gompertzMode75Threshold 3 Δt ∧ gompertzMode75Threshold 3 Δt < 130 := by
  dsimp only
  set N : ℝ := 94608000
  set x : ℝ := 1 / N
  have hN_pos : (0 : ℝ) < N := by dsimp only [N]; norm_num
  have hx_pos : 0 < x := one_div_pos.mpr hN_pos
  have hx_small : x < 1 / 1000 := by dsimp only [x, N]; norm_num
  have hlogx : Real.log x = -Real.log N := by
    dsimp only [x]
    rw [one_div, Real.log_inv]
  have hlog2x : Real.log ((101 / 100) * x) = Real.log (101 / 100) - Real.log N := by
    rw [Real.log_mul (by norm_num) hx_pos.ne', hlogx]
    ring
  have hlog101 : Real.log (101 / 100 : ℝ) ≤ 1 / 100 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 101 / 100 by norm_num)]
  set M : ℝ := (2 : ℝ) ^ 17 * (3 : ℝ) ^ 6
  have hM_pos : (0 : ℝ) < M := by dsimp only [M]; norm_num
  have hlogM : Real.log M = 17 * Real.log 2 + 6 * Real.log 3 := by
    dsimp only [M]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlogN_hi : Real.log N < 17 * Real.log 2 + 6 * Real.log 3 := by
    rw [← hlogM]
    exact Real.log_lt_log hN_pos (by dsimp only [N, M]; norm_num)
  have hlogN_lo : 17 * Real.log 2 + 6 * Real.log 3 - 1 / 100 < Real.log N := by
    have hdiv_pos : 0 < N / M := div_pos hN_pos hM_pos
    have hlog_div : -(1 / 100 : ℝ) < Real.log (N / M) := by
      have h1 : 1 - (N / M)⁻¹ ≤ Real.log (N / M) := Real.one_sub_inv_le_log_of_pos hdiv_pos
      have h2 : -(1 / 100 : ℝ) < 1 - (N / M)⁻¹ := by dsimp only [N, M]; norm_num
      linarith
    rw [Real.log_div hN_pos.ne' hM_pos.ne', hlogM] at hlog_div
    linarith
  have hsub := log_exp_sub_one_bounds hx_pos hx_small
  have hsub1 : -Real.log N ≤ Real.log (Real.exp x - 1) := hlogx ▸ hsub.1
  have hsub2 : Real.log (Real.exp x - 1) ≤ Real.log (101 / 100) - Real.log N := hlog2x ▸ hsub.2
  have hll2 := log_log_two_bounds
  have hll2_1 : -(37 / 100 : ℝ) < Real.log (Real.log 2) := hll2.1
  have hll2_2 : Real.log (Real.log 2) < -(36 / 100 : ℝ) := hll2.2
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hl3 := log_three_bounds
  have hl3_1 : (1098612287 / 1000000000 : ℝ) < Real.log 3 := hl3.1
  have hl3_2 : Real.log 3 < (1098612289 / 1000000000 : ℝ) := hl3.2
  have harg : (1 / (365 * 24 * 60 * 60 : ℝ)) / 3 = x := by
    dsimp only [x, N]; norm_num
  rw [gompertzMode75Threshold_def, harg, mul_sub, mul_add, mul_div_cancel₀ _ (by norm_num)]
  simp only [sub_eq_add_neg] at *
  constructor <;> linarith

/-- Benchmark verification for Section 1 (Table `\ref{t1}` row `1 day` column `e^{-75/8}`) and
Section 2 (line 313): for `η = e^{-75/8}`, `b = 1 / 8`, and `Δt = 1 / 365` (one day), the 50%
threshold age strictly exceeds `125` years. -/
theorem one_hundred_twenty_five_lt_gompertzMode75Threshold_eight_day :
    125 < gompertzMode75Threshold 8 (1 / 365) := by
  set x : ℝ := 1 / 2920
  have hx_pos : 0 < x := by dsimp only [x]; norm_num
  have hx_small : x < 1 / 1000 := by dsimp only [x]; norm_num
  have hlog2x : Real.log ((101 / 100) * x) ≤ -Real.log 1460 := by
    have hle : (101 / 100 : ℝ) * x ≤ (1460 : ℝ)⁻¹ := by dsimp only [x]; norm_num
    calc
      Real.log ((101 / 100) * x) ≤ Real.log ((1460 : ℝ)⁻¹) :=
        Real.log_le_log (by positivity) hle
      _ = -Real.log 1460 := Real.log_inv _
  have hlog1460 : 10 * Real.log 2 < Real.log 1460 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 10)
      (by norm_num : (2 : ℝ) ^ 10 < (1460 : ℝ))
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hsub := log_exp_sub_one_bounds hx_pos hx_small
  have hsub2 : Real.log (Real.exp x - 1) ≤ -Real.log 1460 := hsub.2.trans hlog2x
  have hll2 := log_log_two_bounds
  have hll2_1 : -(37 / 100 : ℝ) < Real.log (Real.log 2) := hll2.1
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have harg : (1 / 365 : ℝ) / 8 = x := by dsimp only [x]; norm_num
  rw [gompertzMode75Threshold_def, harg, mul_sub, mul_add, mul_div_cancel₀ _ (by norm_num)]
  simp only [sub_eq_add_neg] at *
  have h8 : 8 * Real.log 1460 ≤ -(8 * Real.log (Real.exp x + -1)) := by linarith
  linarith

end Mode75Benchmarks

/-! ### 5. Gompertz–Makeham actuarial model and asymptotic extinction (Section 2) -/

section ActuarialModels

/-- Conditional survival probability for the Gompertz–Makeham mortality model on `[0, ∞)`
(Section 2, lines 307–311): `condSurvivalProb (gompertzMakehamMeasure η b lam) t Δt` equals
`Real.exp (-η * Real.exp (b * t) * (Real.exp (b * Δt) - 1) - lam * Δt)`. -/
theorem condSurvivalProb_gompertzMakehamMeasure {η b lam t Δt : ℝ} (hη : 0 < η) (hb : 0 < b)
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hΔt : 0 ≤ Δt) :
    condSurvivalProb (gompertzMakehamMeasure η b lam) t Δt =
      Real.exp (-η * Real.exp (b * t) * (Real.exp (b * Δt) - 1) - lam * Δt) := by
  rw [condSurvivalProb_def]
  exact survivalFun_div_gompertzMakehamMeasure hη hb hlam ht hΔt

/-- For any fixed horizon `Δt > 0`, the Gompertz–Makeham conditional survival probability
`Pr(B(t, Δt))` converges to `0` as `t → +∞` (Section 2, line 311). -/
theorem tendsto_condSurvivalProb_gompertzMakehamMeasure_atTop {η b lam Δt : ℝ} (hη : 0 < η)
    (hb : 0 < b) (hlam : 0 ≤ lam) (hΔt : 0 < Δt) :
    Tendsto (fun t ↦ condSurvivalProb (gompertzMakehamMeasure η b lam) t Δt) atTop (𝓝 0) := by
  simp_rw [condSurvivalProb_def]
  exact tendsto_survivalFun_div_gompertzMakehamMeasure_atTop hη hb hlam hΔt

/-- Special case `lam = 0`: for any fixed `Δt > 0`, the Gompertz conditional survival probability
converges to `0` as `t → +∞`. -/
theorem tendsto_condSurvivalProb_gompertzMeasure_atTop {η b Δt : ℝ} (hη : 0 < η) (hb : 0 < b)
    (hΔt : 0 < Δt) :
    Tendsto (fun t ↦ condSurvivalProb (gompertzMeasure η b) t Δt) atTop (𝓝 0) := by
  simpa only [gompertzMakehamMeasure_zero_makeham] using
    tendsto_condSurvivalProb_gompertzMakehamMeasure_atTop hη hb le_rfl hΔt

/-- For arbitrarily small positive `Δt` and `ε`, there exists `T` such that for all `t ≥ T`, the
Gompertz–Makeham conditional survival probability is strictly below `ε` (Section 2, lines
311–312). -/
theorem exists_threshold_condSurvivalProb_gompertzMakehamMeasure_lt {η b lam Δt ε : ℝ}
    (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam) (hΔt : 0 < Δt) (hε : 0 < ε) :
    ∃ T : ℝ, ∀ t ≥ T, condSurvivalProb (gompertzMakehamMeasure η b lam) t Δt < ε :=
  eventually_atTop.mp
    ((tendsto_condSurvivalProb_gompertzMakehamMeasure_atTop hη hb hlam hΔt).eventually
      (Iio_mem_nhds hε))

/-- Practical threshold dominance (Section 2, lines 313–314): if every living person in a population
has age `t` strictly below `gompertzBetThreshold η b Δt p`, then for every person in the
population the Gompertz conditional survival probability strictly exceeds `p`. -/
theorem forall_lt_threshold_condSurvivalProb_gompertzMeasure_gt {η b Δt p : ℝ} (hη : 0 < η)
    (hb : 0 < b) (hΔt : 0 < Δt) (hp₀ : 0 < p) (hp₁ : p < 1) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht_lt : t < gompertzBetThreshold η b Δt p) :
    p < condSurvivalProb (gompertzMeasure η b) t Δt := by
  rw [← not_le, condSurvivalProb_gompertzMeasure_le_iff hη hb ht₀ hΔt hp₀ hp₁, not_le]
  exact ht_lt

/-- Buffon's 1777 odds comparison (Section 3, lines 352–356): odds of `10189` to `1` against dying
within 24 hours correspond to a death probability of `1 / 10190 < 1 / 10000`. -/
theorem buffon_odds_one_day_death_prob_lt :
    (1 : ℝ) / (10189 + 1) < 1 / 10000 := by
  norm_num

end ActuarialModels

end Papers.arxiv_2201_12647
