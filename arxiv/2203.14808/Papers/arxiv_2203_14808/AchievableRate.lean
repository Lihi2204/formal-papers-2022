module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lokendra Chouhan, Prabhat Kumar Upadhyay,
   Prabhat Kumar Sharma, Anas M. Salhab, "On Anomalous Diffusion of Devices in Molecular
   Communication Network", arXiv:2203.14808 (v1), https://arxiv.org/abs/2203.14808. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import «Papers».arxiv_2203_14808.FirstHittingTime
public import «Papers».arxiv_2203_14808.HittingProbability

/-!
# Achievable Information Rate of Timing-Modulated Mobile Molecular Channels

Formalizes Section III (Eqs. (5)–(11)) of *On Anomalous Diffusion of Devices in Molecular
Communication Network* (`arXiv:2203.14808v1`):
- Timing-modulation transition probabilities $p_0, p_1$ and erasure probabilities
  $\epsilon_0, \epsilon_1$ (Eqs. (5)–(6)) induced by the cumulative hitting probability function
  $F_h$, decision threshold $\eta$, release time $T_1$, and channel-use duration $T_u$, together
  with their simplex validity bounds.
- Output symbol probabilities $\Pr(T_a = 0)$, $\Pr(T_a = 1)$, and $\Pr(T_a = \epsilon)$ (Eqs.
  (9)–(11)) under a Bernoulli($\beta$) release distribution.
- Discrete memoryless timing channel on `InformationTheory.DiscreteChannel Bool (Option Bool)`.
- Base-$2$ output entropy $H(T_a)$ (Eq. (8)), conditional output entropy $H(T_a \mid T_r)$, and
  exact equality with `InformationTheory.channelMutualInfo`.
- Achievable information rate $C = \max_\beta I(T_r; T_a)$ (Eq. (7)) via
  `InformationTheory.infoCapacity`, capacity bounds $0 \le C \le 1$, attainment by a Bernoulli
  input distribution, specialization to a pure symmetric binary erasure channel $C = 1 - \epsilon$,
  and end-to-end bridges from `hittingProb`.

## Main declarations

- `Papers.arxiv_2203_14808.correctProbZero`, `Papers.arxiv_2203_14808.correctProbOne`,
  `Papers.arxiv_2203_14808.erasureProbZero`, `Papers.arxiv_2203_14808.erasureProbOne`,
  `Papers.arxiv_2203_14808.tailErasureProbZero`, `Papers.arxiv_2203_14808.tailErasureProbOne`,
  `Papers.arxiv_2203_14808.timingProbs_valid`,
  `Papers.arxiv_2203_14808.timingProbs_valid_of_tendsto_one`.
- `Papers.arxiv_2203_14808.outputProbZero`, `Papers.arxiv_2203_14808.outputProbOne`,
  `Papers.arxiv_2203_14808.outputProbErasure`,
  `Papers.arxiv_2203_14808.outputProb_sum_eq_one`, `Papers.arxiv_2203_14808.outputProb_nonneg`.
- `Papers.arxiv_2203_14808.timingChannel`, `Papers.arxiv_2203_14808.bernoulliInputPMF`,
  `Papers.arxiv_2203_14808.channelOutputPMF_bernoulliInputPMF`.
- `Papers.arxiv_2203_14808.negMulLog2`, `Papers.arxiv_2203_14808.outputEntropyBase2`,
  `Papers.arxiv_2203_14808.condOutputEntropyBase2`,
  `Papers.arxiv_2203_14808.channelMutualInfo_timingChannel_eq`,
  `Papers.arxiv_2203_14808.channelMutualInfo_timingChannel_nonneg`,
  `Papers.arxiv_2203_14808.channelMutualInfo_timingChannel_le_one`.
- `Papers.arxiv_2203_14808.achievableInfoRate`,
  `Papers.arxiv_2203_14808.achievableInfoRate_nonneg`,
  `Papers.arxiv_2203_14808.achievableInfoRate_le_one`,
  `Papers.arxiv_2203_14808.exists_optimal_bernoulliInput`,
  `Papers.arxiv_2203_14808.achievableInfoRate_pureBEC`.
- `Papers.arxiv_2203_14808.hittingProb_timingProbs_valid`,
  `Papers.arxiv_2203_14808.scaledHittingProb_timingProbs_valid`,
  `Papers.arxiv_2203_14808.erasureProbZero_scaledHittingProb_eq_tail`,
  `Papers.arxiv_2203_14808.erasureProbOne_scaledHittingProb_eq_tail`,
  `Papers.arxiv_2203_14808.erasureProbZero_hittingProb_sub_tail`,
  `Papers.arxiv_2203_14808.exists_intended_timingChannel_witness`.

## Source correspondence

- Section III, Eqs. (5)–(6) (`correctProbZero`, `correctProbOne`, `erasureProbZero`,
  `erasureProbOne`, `tailErasureProbZero`, `tailErasureProbOne`, `timingProbs_valid`,
  `timingProbs_valid_of_tendsto_one`).
- Section III, Eq. (7) (`achievableInfoRate`, `achievableInfoRate_nonneg`,
  `achievableInfoRate_le_one`, `exists_optimal_bernoulliInput`, `achievableInfoRate_pureBEC`).
- Section III, Eqs. (8)–(11) (`negMulLog2`, `outputEntropyBase2`, `condOutputEntropyBase2`,
  `outputProbZero`, `outputProbOne`, `outputProbErasure`, `outputProb_sum_eq_one`,
  `outputProb_nonneg`, `timingChannel`, `bernoulliInputPMF`, `channelOutputPMF_bernoulliInputPMF`,
  `channelMutualInfo_timingChannel_eq`).
-/

namespace Papers.arxiv_2203_14808

open scoped BigOperators ENNReal NNReal
open InformationTheory Real Set Filter Topology

public section

/-! ### Timing-modulation transition and erasure probabilities (Eqs. (5)–(6)) -/

/-- Correct detection probability $p_0 = F_h(\eta)$ when bit $0$ is released at $T_0 = 0$ and
compared against receiver decision threshold $\eta$. -/
@[expose] def correctProbZero (F_h : ℝ → ℝ) (η : ℝ) : ℝ :=
  F_h η

/-- Definitional unfolding of `correctProbZero`. -/
lemma correctProbZero_def (F_h : ℝ → ℝ) (η : ℝ) :
    correctProbZero F_h η = F_h η := rfl

/-- Correct detection probability $p_1 = F_h(T_u - T_1) - F_h(\eta - T_1)$ when bit $1$ is
released at $T_1$ within a channel-use interval of duration $T_u$. -/
@[expose] def correctProbOne (F_h : ℝ → ℝ) (η T_u T₁ : ℝ) : ℝ :=
  F_h (T_u - T₁) - F_h (η - T₁)

/-- Definitional unfolding of `correctProbOne`. -/
lemma correctProbOne_def (F_h : ℝ → ℝ) (η T_u T₁ : ℝ) :
    correctProbOne F_h η T_u T₁ = F_h (T_u - T₁) - F_h (η - T₁) := rfl

/-- Erasure probability $\epsilon_0 = 1 - F_h(T_u)$ (Eq. (6) under unit-mass normalization
$F_h(\infty) = 1$, matching $1 - p_0 - \epsilon_0$ in Eq. (10)) when bit $0$ is released at
$T_0 = 0$ and fails to arrive within the channel-use duration $T_u$. -/
@[expose] def erasureProbZero (F_h : ℝ → ℝ) (T_u : ℝ) : ℝ :=
  1 - F_h T_u

/-- Definitional unfolding of `erasureProbZero`. -/
lemma erasureProbZero_def (F_h : ℝ → ℝ) (T_u : ℝ) :
    erasureProbZero F_h T_u = 1 - F_h T_u := rfl

/-- Erasure probability $\epsilon_1 = 1 - F_h(T_u - T_1)$ (Eq. (6) under unit-mass normalization
$F_h(\infty) = 1$, matching $1 - p_1 - \epsilon_1$ in Eq. (9)) when bit $1$ is released at $T_1$
and fails to arrive before the end of the channel-use interval $T_u$. -/
@[expose] def erasureProbOne (F_h : ℝ → ℝ) (T_u T₁ : ℝ) : ℝ :=
  1 - F_h (T_u - T₁)

/-- Definitional unfolding of `erasureProbOne`. -/
lemma erasureProbOne_def (F_h : ℝ → ℝ) (T_u T₁ : ℝ) :
    erasureProbOne F_h T_u T₁ = 1 - F_h (T_u - T₁) := rfl

/-- General tail-mass erasure expression $F_\infty - F_h(T_u)$ (literal Eq. (6)
$F_h(\infty) - F_h(T_u)$ without assuming $F_\infty = 1$). Coincides with `erasureProbZero` when
$F_\infty = 1$. -/
@[expose] def tailErasureProbZero (F_h : ℝ → ℝ) (F_inf T_u : ℝ) : ℝ :=
  F_inf - F_h T_u

/-- Definitional unfolding of `tailErasureProbZero`. -/
lemma tailErasureProbZero_def (F_h : ℝ → ℝ) (F_inf T_u : ℝ) :
    tailErasureProbZero F_h F_inf T_u = F_inf - F_h T_u := rfl

/-- General tail-mass erasure expression $F_\infty - F_h(T_u - T_1)$ (literal Eq. (6)
$F_h(\infty - T_1) - F_h(T_u - T_1)$ without assuming $F_\infty = 1$). Coincides with
`erasureProbOne` when $F_\infty = 1$. -/
@[expose] def tailErasureProbOne (F_h : ℝ → ℝ) (F_inf T_u T₁ : ℝ) : ℝ :=
  F_inf - F_h (T_u - T₁)

/-- Definitional unfolding of `tailErasureProbOne`. -/
lemma tailErasureProbOne_def (F_h : ℝ → ℝ) (F_inf T_u T₁ : ℝ) :
    tailErasureProbOne F_h F_inf T_u T₁ = F_inf - F_h (T_u - T₁) := rfl

/-- When $F_h : \mathbb{R} \to \mathbb{R}$ is monotone on $[0, \infty)$ with $F_h(0) = 0$ and
values in $[0, 1]$ on $[0, \infty)$, and $0 \le T_1 \le \eta \le T_u$, the timing-modulation
probabilities $(p_0, \epsilon_0)$ and $(p_1, \epsilon_1)$ form valid probability distributions. -/
theorem timingProbs_valid {F_h : ℝ → ℝ} (hmono : MonotoneOn F_h (Ici 0)) (h0 : F_h 0 = 0)
    (hbnd : ∀ t ≥ 0, 0 ≤ F_h t ∧ F_h t ≤ 1) {η T_u T₁ : ℝ}
    (hT₁ : 0 ≤ T₁) (hη : T₁ ≤ η) (hTu : η ≤ T_u) :
    0 ≤ correctProbZero F_h η ∧
      0 ≤ erasureProbZero F_h T_u ∧
      correctProbZero F_h η + erasureProbZero F_h T_u ≤ 1 ∧
      0 ≤ correctProbOne F_h η T_u T₁ ∧
      0 ≤ erasureProbOne F_h T_u T₁ ∧
      correctProbOne F_h η T_u T₁ + erasureProbOne F_h T_u T₁ ≤ 1 := by
  have hη_nonneg : 0 ≤ η := hT₁.trans hη
  have hTu_nonneg : 0 ≤ T_u := hη_nonneg.trans hTu
  have hηT₁_nonneg : 0 ≤ η - T₁ := sub_nonneg.mpr hη
  have hTuT₁_nonneg : 0 ≤ T_u - T₁ := sub_nonneg.mpr (hη.trans hTu)
  have hη_le_Tu : η - T₁ ≤ T_u - T₁ := sub_le_sub_right hTu T₁
  have hp₀ : 0 ≤ correctProbZero F_h η := by
    rw [correctProbZero_def, ← h0]
    exact hmono (le_refl (0 : ℝ)) hη_nonneg hη_nonneg
  have hε₀ : 0 ≤ erasureProbZero F_h T_u := by
    rw [erasureProbZero_def]
    linarith [(hbnd T_u hTu_nonneg).2]
  have hq₀ : correctProbZero F_h η + erasureProbZero F_h T_u ≤ 1 := by
    rw [correctProbZero_def, erasureProbZero_def]
    have hle : F_h η ≤ F_h T_u := hmono hη_nonneg hTu_nonneg hTu
    linarith
  have hp₁ : 0 ≤ correctProbOne F_h η T_u T₁ := by
    rw [correctProbOne_def]
    have hle : F_h (η - T₁) ≤ F_h (T_u - T₁) := hmono hηT₁_nonneg hTuT₁_nonneg hη_le_Tu
    linarith
  have hε₁ : 0 ≤ erasureProbOne F_h T_u T₁ := by
    rw [erasureProbOne_def]
    linarith [(hbnd (T_u - T₁) hTuT₁_nonneg).2]
  have hq₁ : correctProbOne F_h η T_u T₁ + erasureProbOne F_h T_u T₁ ≤ 1 := by
    rw [correctProbOne_def, erasureProbOne_def]
    linarith [(hbnd (η - T₁) hηT₁_nonneg).1]
  exact ⟨hp₀, hε₀, hq₀, hp₁, hε₁, hq₁⟩

/-- Any cumulative hitting function $F_h : \mathbb{R} \to \mathbb{R}$ that is monotone on
$[0, \infty)$ with $F_h(0) = 0$ and $\lim_{t \to \infty} F_h(t) = 1$ automatically satisfies
the unit bounds $F_h(t) \in [0, 1]$ for all $t \ge 0$ and induces valid timing-modulation
probabilities $(p_0, \epsilon_0)$ and $(p_1, \epsilon_1)$ where `erasureProbZero` and
`erasureProbOne` equal the true asymptotic tail differences `tailErasureProbZero F_h 1` and
`tailErasureProbOne F_h 1`. -/
theorem timingProbs_valid_of_tendsto_one {F_h : ℝ → ℝ} (hmono : MonotoneOn F_h (Ici 0))
    (h0 : F_h 0 = 0) (hlim : Tendsto F_h atTop (nhds 1)) {η T_u T₁ : ℝ}
    (hT₁ : 0 ≤ T₁) (hη : T₁ ≤ η) (hTu : η ≤ T_u) :
    0 ≤ correctProbZero F_h η ∧
      0 ≤ erasureProbZero F_h T_u ∧
      correctProbZero F_h η + erasureProbZero F_h T_u ≤ 1 ∧
      0 ≤ correctProbOne F_h η T_u T₁ ∧
      0 ≤ erasureProbOne F_h T_u T₁ ∧
      correctProbOne F_h η T_u T₁ + erasureProbOne F_h T_u T₁ ≤ 1 := by
  refine timingProbs_valid hmono h0 (fun t ht ↦ ?_) hT₁ hη hTu
  refine ⟨?_, ?_⟩
  · rw [← h0]
    exact hmono (le_refl (0 : ℝ)) ht ht
  · refine ge_of_tendsto hlim ?_
    exact (eventually_ge_atTop t).mono fun s hs ↦ hmono ht (ht.trans hs) hs

/-! ### Output symbol probabilities under Bernoulli($\beta$) release -/

/-- Probability $\Pr(T_a = 0) = \beta p_0 + (1 - \beta)(1 - p_1 - \epsilon_1)$ of decoding symbol
$0$ at the receiver when bit $0$ is transmitted with prior probability $\beta$. -/
@[expose] def outputProbZero (p₀ p₁ ε₁ β : ℝ) : ℝ :=
  β * p₀ + (1 - β) * (1 - p₁ - ε₁)

/-- Definitional unfolding of `outputProbZero`. -/
lemma outputProbZero_def (p₀ p₁ ε₁ β : ℝ) :
    outputProbZero p₀ p₁ ε₁ β = β * p₀ + (1 - β) * (1 - p₁ - ε₁) := rfl

/-- Probability $\Pr(T_a = 1) = (1 - \beta) p_1 + \beta (1 - p_0 - \epsilon_0)$ of decoding symbol
$1$ at the receiver when bit $0$ is transmitted with prior probability $\beta$. -/
@[expose] def outputProbOne (p₀ p₁ ε₀ β : ℝ) : ℝ :=
  (1 - β) * p₁ + β * (1 - p₀ - ε₀)

/-- Definitional unfolding of `outputProbOne`. -/
lemma outputProbOne_def (p₀ p₁ ε₀ β : ℝ) :
    outputProbOne p₀ p₁ ε₀ β = (1 - β) * p₁ + β * (1 - p₀ - ε₀) := rfl

/-- Probability $\Pr(T_a = \epsilon) = (1 - \beta)\epsilon_1 + \beta \epsilon_0$ of an erasure
event at the receiver when bit $0$ is transmitted with prior probability $\beta$. -/
@[expose] def outputProbErasure (ε₀ ε₁ β : ℝ) : ℝ :=
  (1 - β) * ε₁ + β * ε₀

/-- Definitional unfolding of `outputProbErasure`. -/
lemma outputProbErasure_def (ε₀ ε₁ β : ℝ) :
    outputProbErasure ε₀ ε₁ β = (1 - β) * ε₁ + β * ε₀ := rfl

/-- The three receiver output symbol probabilities sum to $1$. -/
theorem outputProb_sum_eq_one (p₀ p₁ ε₀ ε₁ β : ℝ) :
    outputProbZero p₀ p₁ ε₁ β + outputProbOne p₀ p₁ ε₀ β + outputProbErasure ε₀ ε₁ β = 1 := by
  rw [outputProbZero_def, outputProbOne_def, outputProbErasure_def]
  ring

/-- Each receiver output symbol probability is nonnegative when $\beta \in [0, 1]$ and the channel
transition parameters satisfy $p_i, \epsilon_i \ge 0$ and $p_i + \epsilon_i \le 1$. -/
theorem outputProb_nonneg {p₀ p₁ ε₀ ε₁ β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hp₀ : 0 ≤ p₀) (hε₀ : 0 ≤ ε₀) (hq₀ : p₀ + ε₀ ≤ 1)
    (hp₁ : 0 ≤ p₁) (hε₁ : 0 ≤ ε₁) (hq₁ : p₁ + ε₁ ≤ 1) :
    0 ≤ outputProbZero p₀ p₁ ε₁ β ∧
      0 ≤ outputProbOne p₀ p₁ ε₀ β ∧
      0 ≤ outputProbErasure ε₀ ε₁ β := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁
  have hq₀' : 0 ≤ 1 - p₀ - ε₀ := by linarith
  have hq₁' : 0 ≤ 1 - p₁ - ε₁ := by linarith
  rw [outputProbZero_def, outputProbOne_def, outputProbErasure_def]
  exact ⟨add_nonneg (mul_nonneg hβ₀ hp₀) (mul_nonneg h1β hq₁'),
    add_nonneg (mul_nonneg h1β hp₁) (mul_nonneg hβ₀ hq₀'),
    add_nonneg (mul_nonneg h1β hε₁) (mul_nonneg hβ₀ hε₀)⟩

/-! ### Discrete memoryless timing channel and Bernoulli input PMF -/

/-- Discrete memoryless timing channel on binary input `Bool` (`false` = bit $0$, `true` = bit $1$)
and ternary output `Option Bool` (`some false` = $0$, `some true` = $1$, `none` = erasure
$\epsilon$) parameterized by transition probabilities $(p_0, \epsilon_0)$ and
$(p_1, \epsilon_1)$. -/
@[expose] noncomputable def timingChannel (p₀ p₁ ε₀ ε₁ : ℝ)
    (hp₀ : 0 ≤ p₀) (hε₀ : 0 ≤ ε₀) (hq₀ : p₀ + ε₀ ≤ 1)
    (hp₁ : 0 ≤ p₁) (hε₁ : 0 ≤ ε₁) (hq₁ : p₁ + ε₁ ≤ 1) :
    DiscreteChannel Bool (Option Bool)
  | false =>
    PMF.ofFintype
      (fun y : Option Bool ↦ match y with
        | some false => ENNReal.ofReal p₀
        | some true => ENNReal.ofReal (1 - p₀ - ε₀)
        | none => ENNReal.ofReal ε₀)
      (by
        rw [Fintype.sum_option, Fintype.sum_bool,
          ← ENNReal.ofReal_add (by linarith) hp₀,
          ← ENNReal.ofReal_add hε₀ (by linarith)]
        have hsum : ε₀ + ((1 - p₀ - ε₀) + p₀) = 1 := by ring
        rw [hsum, ENNReal.ofReal_one])
  | true =>
    PMF.ofFintype
      (fun y : Option Bool ↦ match y with
        | some false => ENNReal.ofReal (1 - p₁ - ε₁)
        | some true => ENNReal.ofReal p₁
        | none => ENNReal.ofReal ε₁)
      (by
        rw [Fintype.sum_option, Fintype.sum_bool,
          ← ENNReal.ofReal_add hp₁ (by linarith),
          ← ENNReal.ofReal_add hε₁ (by linarith)]
        have hsum : ε₁ + (p₁ + (1 - p₁ - ε₁)) = 1 := by ring
        rw [hsum, ENNReal.ofReal_one])

/-- Transition probability of receiving `some false` given input `false`. -/
@[simp] lemma timingChannel_false_some_false (p₀ p₁ ε₀ ε₁ : ℝ)
    (hp₀ : 0 ≤ p₀) (hε₀ : 0 ≤ ε₀) (hq₀ : p₀ + ε₀ ≤ 1)
    (hp₁ : 0 ≤ p₁) (hε₁ : 0 ≤ ε₁) (hq₁ : p₁ + ε₁ ≤ 1) :
    timingChannel p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁ false (some false) =
      ENNReal.ofReal p₀ := rfl

/-- Transition probability of receiving `some true` given input `false`. -/
@[simp] lemma timingChannel_false_some_true (p₀ p₁ ε₀ ε₁ : ℝ)
    (hp₀ : 0 ≤ p₀) (hε₀ : 0 ≤ ε₀) (hq₀ : p₀ + ε₀ ≤ 1)
    (hp₁ : 0 ≤ p₁) (hε₁ : 0 ≤ ε₁) (hq₁ : p₁ + ε₁ ≤ 1) :
    timingChannel p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁ false (some true) =
      ENNReal.ofReal (1 - p₀ - ε₀) := rfl

/-- Transition probability of receiving erasure `none` given input `false`. -/
@[simp] lemma timingChannel_false_none (p₀ p₁ ε₀ ε₁ : ℝ)
    (hp₀ : 0 ≤ p₀) (hε₀ : 0 ≤ ε₀) (hq₀ : p₀ + ε₀ ≤ 1)
    (hp₁ : 0 ≤ p₁) (hε₁ : 0 ≤ ε₁) (hq₁ : p₁ + ε₁ ≤ 1) :
    timingChannel p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁ false none =
      ENNReal.ofReal ε₀ := rfl

/-- Transition probability of receiving `some false` given input `true`. -/
@[simp] lemma timingChannel_true_some_false (p₀ p₁ ε₀ ε₁ : ℝ)
    (hp₀ : 0 ≤ p₀) (hε₀ : 0 ≤ ε₀) (hq₀ : p₀ + ε₀ ≤ 1)
    (hp₁ : 0 ≤ p₁) (hε₁ : 0 ≤ ε₁) (hq₁ : p₁ + ε₁ ≤ 1) :
    timingChannel p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁ true (some false) =
      ENNReal.ofReal (1 - p₁ - ε₁) := rfl

/-- Transition probability of receiving `some true` given input `true`. -/
@[simp] lemma timingChannel_true_some_true (p₀ p₁ ε₀ ε₁ : ℝ)
    (hp₀ : 0 ≤ p₀) (hε₀ : 0 ≤ ε₀) (hq₀ : p₀ + ε₀ ≤ 1)
    (hp₁ : 0 ≤ p₁) (hε₁ : 0 ≤ ε₁) (hq₁ : p₁ + ε₁ ≤ 1) :
    timingChannel p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁ true (some true) =
      ENNReal.ofReal p₁ := rfl

/-- Transition probability of receiving erasure `none` given input `true`. -/
@[simp] lemma timingChannel_true_none (p₀ p₁ ε₀ ε₁ : ℝ)
    (hp₀ : 0 ≤ p₀) (hε₀ : 0 ≤ ε₀) (hq₀ : p₀ + ε₀ ≤ 1)
    (hp₁ : 0 ≤ p₁) (hε₁ : 0 ≤ ε₁) (hq₁ : p₁ + ε₁ ≤ 1) :
    timingChannel p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁ true none =
      ENNReal.ofReal ε₁ := rfl

/-- Bernoulli input probability mass function on `Bool` assigning probability $\beta$ to `false`
(symbol $0$) and $1 - \beta$ to `true` (symbol $1$). -/
@[expose] noncomputable def bernoulliInputPMF (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦ match b with
      | false => ENNReal.ofReal β
      | true => ENNReal.ofReal (1 - β))
    (by
      rw [Fintype.sum_bool, ← ENNReal.ofReal_add (sub_nonneg.mpr hβ₁) hβ₀]
      have hsum : (1 - β) + β = 1 := by ring
      rw [hsum, ENNReal.ofReal_one])

/-- Probability of input `false` under `bernoulliInputPMF`. -/
@[simp] lemma bernoulliInputPMF_false (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    bernoulliInputPMF β hβ₀ hβ₁ false = ENNReal.ofReal β := rfl

/-- Probability of input `true` under `bernoulliInputPMF`. -/
@[simp] lemma bernoulliInputPMF_true (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    bernoulliInputPMF β hβ₀ hβ₁ true = ENNReal.ofReal (1 - β) := rfl

/-- Evaluating `channelOutputPMF` for `bernoulliInputPMF` and `timingChannel` at `some false`,
`some true`, and `none` recovers `ENNReal.ofReal` of `outputProbZero`, `outputProbOne`, and
`outputProbErasure`. -/
theorem channelOutputPMF_bernoulliInputPMF (p₀ p₁ ε₀ ε₁ β : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hp₀ : 0 ≤ p₀) (hε₀ : 0 ≤ ε₀) (hq₀ : p₀ + ε₀ ≤ 1)
    (hp₁ : 0 ≤ p₁) (hε₁ : 0 ≤ ε₁) (hq₁ : p₁ + ε₁ ≤ 1) :
    channelOutputPMF (bernoulliInputPMF β hβ₀ hβ₁)
        (timingChannel p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁) (some false) =
      ENNReal.ofReal (outputProbZero p₀ p₁ ε₁ β) ∧
    channelOutputPMF (bernoulliInputPMF β hβ₀ hβ₁)
        (timingChannel p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁) (some true) =
      ENNReal.ofReal (outputProbOne p₀ p₁ ε₀ β) ∧
    channelOutputPMF (bernoulliInputPMF β hβ₀ hβ₁)
        (timingChannel p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁) none =
      ENNReal.ofReal (outputProbErasure ε₀ ε₁ β) := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁
  have hq₀' : 0 ≤ 1 - p₀ - ε₀ := by linarith
  have hq₁' : 0 ≤ 1 - p₁ - ε₁ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [channelOutputPMF_apply_fintype, Fintype.sum_bool]
    simp only [bernoulliInputPMF_true, bernoulliInputPMF_false,
      timingChannel_true_some_false, timingChannel_false_some_false]
    rw [← ENNReal.ofReal_mul h1β, ← ENNReal.ofReal_mul hβ₀,
      ← ENNReal.ofReal_add (mul_nonneg h1β hq₁') (mul_nonneg hβ₀ hp₀),
      outputProbZero_def, add_comm]
  · rw [channelOutputPMF_apply_fintype, Fintype.sum_bool]
    simp only [bernoulliInputPMF_true, bernoulliInputPMF_false,
      timingChannel_true_some_true, timingChannel_false_some_true]
    rw [← ENNReal.ofReal_mul h1β, ← ENNReal.ofReal_mul hβ₀,
      ← ENNReal.ofReal_add (mul_nonneg h1β hp₁) (mul_nonneg hβ₀ hq₀'),
      outputProbOne_def]
  · rw [channelOutputPMF_apply_fintype, Fintype.sum_bool]
    simp only [bernoulliInputPMF_true, bernoulliInputPMF_false,
      timingChannel_true_none, timingChannel_false_none]
    rw [← ENNReal.ofReal_mul h1β, ← ENNReal.ofReal_mul hβ₀,
      ← ENNReal.ofReal_add (mul_nonneg h1β hε₁) (mul_nonneg hβ₀ hε₀),
      outputProbErasure_def]

/-! ### Base-2 entropy and mutual information (Eq. (8)) -/

/-- Base-$2$ Shannon entropy contribution $-x \log_2 x$ (with $0 \mapsto 0$). -/
@[expose] noncomputable def negMulLog2 (x : ℝ) : ℝ :=
  if x = 0 then 0 else -x * Real.logb 2 x

/-- Definitional unfolding of `negMulLog2`. -/
lemma negMulLog2_def (x : ℝ) :
    negMulLog2 x = if x = 0 then 0 else -x * Real.logb 2 x := rfl

/-- Evaluating `negMulLog2` at $0$ gives $0$. -/
@[simp] lemma negMulLog2_zero : negMulLog2 0 = 0 := by
  simp [negMulLog2_def]

/-- Evaluating `negMulLog2` at $1$ gives $0$. -/
@[simp] lemma negMulLog2_one : negMulLog2 1 = 0 := by
  simp [negMulLog2_def]

/-- Relationship between base-$2$ `negMulLog2` and natural-base `Real.negMulLog`. -/
lemma negMulLog2_eq_negMulLog_div_log_two (x : ℝ) :
    negMulLog2 x = Real.negMulLog x / Real.log 2 := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp only [negMulLog2_def, hx, ↓reduceIte, Real.logb, Real.negMulLog_def]
    ring

private lemma negMulLog2_mul (x y : ℝ) :
    negMulLog2 (x * y) = x * negMulLog2 y + y * negMulLog2 x := by
  simp only [negMulLog2_eq_negMulLog_div_log_two, Real.negMulLog_mul]
  ring

/-- Base-$2$ entropy $H(T_a) = -\sum_{y \in \{0, 1, \epsilon\}} \Pr(T_a = y) \log_2 \Pr(T_a = y)$
of the receiver absorption outcome. -/
@[expose] noncomputable def outputEntropyBase2 (p₀ p₁ ε₀ ε₁ β : ℝ) : ℝ :=
  negMulLog2 (outputProbZero p₀ p₁ ε₁ β) +
    negMulLog2 (outputProbOne p₀ p₁ ε₀ β) +
    negMulLog2 (outputProbErasure ε₀ ε₁ β)

/-- Definitional unfolding of `outputEntropyBase2`. -/
lemma outputEntropyBase2_def (p₀ p₁ ε₀ ε₁ β : ℝ) :
    outputEntropyBase2 p₀ p₁ ε₀ ε₁ β =
      negMulLog2 (outputProbZero p₀ p₁ ε₁ β) +
        negMulLog2 (outputProbOne p₀ p₁ ε₀ β) +
        negMulLog2 (outputProbErasure ε₀ ε₁ β) := rfl

/-- Base-$2$ conditional output entropy $H(T_a \mid T_r) = \beta H(T_a \mid T_r = 0) +
(1 - \beta) H(T_a \mid T_r = 1)$ of the timing-modulated channel. -/
@[expose] noncomputable def condOutputEntropyBase2 (p₀ p₁ ε₀ ε₁ β : ℝ) : ℝ :=
  β * (negMulLog2 p₀ + negMulLog2 (1 - p₀ - ε₀) + negMulLog2 ε₀) +
    (1 - β) * (negMulLog2 (1 - p₁ - ε₁) + negMulLog2 p₁ + negMulLog2 ε₁)

/-- Definitional unfolding of `condOutputEntropyBase2`. -/
lemma condOutputEntropyBase2_def (p₀ p₁ ε₀ ε₁ β : ℝ) :
    condOutputEntropyBase2 p₀ p₁ ε₀ ε₁ β =
      β * (negMulLog2 p₀ + negMulLog2 (1 - p₀ - ε₀) + negMulLog2 ε₀) +
        (1 - β) * (negMulLog2 (1 - p₁ - ε₁) + negMulLog2 p₁ + negMulLog2 ε₁) := rfl

/-- The base-$2$ channel mutual information `channelMutualInfo` of `bernoulliInputPMF` over
`timingChannel` equals $H(T_a) - H(T_a \mid T_r)$. -/
theorem channelMutualInfo_timingChannel_eq (p₀ p₁ ε₀ ε₁ β : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hp₀ : 0 ≤ p₀) (hε₀ : 0 ≤ ε₀) (hq₀ : p₀ + ε₀ ≤ 1)
    (hp₁ : 0 ≤ p₁) (hε₁ : 0 ≤ ε₁) (hq₁ : p₁ + ε₁ ≤ 1) :
    channelMutualInfo (bernoulliInputPMF β hβ₀ hβ₁)
        (timingChannel p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁) =
      outputEntropyBase2 p₀ p₁ ε₀ ε₁ β - condOutputEntropyBase2 p₀ p₁ ε₀ ε₁ β := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁
  have hq₀' : 0 ≤ 1 - p₀ - ε₀ := by linarith
  have hq₁' : 0 ≤ 1 - p₁ - ε₁ := by linarith
  obtain ⟨hout0, hout1, houte⟩ := channelOutputPMF_bernoulliInputPMF
    p₀ p₁ ε₀ ε₁ β hβ₀ hβ₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁
  obtain ⟨hnn0, hnn1, hnne⟩ := outputProb_nonneg hβ₀ hβ₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁
  rw [channelMutualInfo_def]
  simp_rw [pmfShannonEntropyReal_def, Fintype.sum_option, Fintype.sum_bool]
  simp only [hout0, hout1, houte, bernoulliInputPMF_true, bernoulliInputPMF_false,
    timingChannel_true_some_false, timingChannel_true_some_true, timingChannel_true_none,
    timingChannel_false_some_false, timingChannel_false_some_true, timingChannel_false_none,
    ENNReal.toReal_ofReal hnn0, ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnne,
    ENNReal.toReal_ofReal hβ₀, ENNReal.toReal_ofReal h1β,
    ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal hε₀, ENNReal.toReal_ofReal hq₀',
    ENNReal.toReal_ofReal hp₁, ENNReal.toReal_ofReal hε₁, ENNReal.toReal_ofReal hq₁']
  rw [outputEntropyBase2_def, condOutputEntropyBase2_def]
  simp only [negMulLog2_eq_negMulLog_div_log_two]
  ring

/-- Base-$2$ mutual information of `timingChannel` under `bernoulliInputPMF` is nonnegative. -/
theorem channelMutualInfo_timingChannel_nonneg (p₀ p₁ ε₀ ε₁ β : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hp₀ : 0 ≤ p₀) (hε₀ : 0 ≤ ε₀) (hq₀ : p₀ + ε₀ ≤ 1)
    (hp₁ : 0 ≤ p₁) (hε₁ : 0 ≤ ε₁) (hq₁ : p₁ + ε₁ ≤ 1) :
    0 ≤ channelMutualInfo (bernoulliInputPMF β hβ₀ hβ₁)
      (timingChannel p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁) :=
  channelMutualInfo_nonneg _ _

/-- Base-$2$ mutual information of `timingChannel` under `bernoulliInputPMF` is at most $1$ bit. -/
theorem channelMutualInfo_timingChannel_le_one (p₀ p₁ ε₀ ε₁ β : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hp₀ : 0 ≤ p₀) (hε₀ : 0 ≤ ε₀) (hq₀ : p₀ + ε₀ ≤ 1)
    (hp₁ : 0 ≤ p₁) (hε₁ : 0 ≤ ε₁) (hq₁ : p₁ + ε₁ ≤ 1) :
    channelMutualInfo (bernoulliInputPMF β hβ₀ hβ₁)
      (timingChannel p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁) ≤ 1 := by
  refine (channelMutualInfo_le_logb_card_left _ _).trans_eq ?_
  rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]

/-! ### Achievable information rate and pure BEC specialization -/

/-- Achievable information rate $C = \max_{\beta \in [0, 1]} I(T_r; T_a)$ of the binary-input
ternary-output timing-modulated molecular channel. -/
@[expose] noncomputable def achievableInfoRate (p₀ p₁ ε₀ ε₁ : ℝ)
    (hp₀ : 0 ≤ p₀) (hε₀ : 0 ≤ ε₀) (hq₀ : p₀ + ε₀ ≤ 1)
    (hp₁ : 0 ≤ p₁) (hε₁ : 0 ≤ ε₁) (hq₁ : p₁ + ε₁ ≤ 1) : ℝ :=
  infoCapacity (timingChannel p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁)

/-- Definitional unfolding of `achievableInfoRate`. -/
lemma achievableInfoRate_def (p₀ p₁ ε₀ ε₁ : ℝ)
    (hp₀ : 0 ≤ p₀) (hε₀ : 0 ≤ ε₀) (hq₀ : p₀ + ε₀ ≤ 1)
    (hp₁ : 0 ≤ p₁) (hε₁ : 0 ≤ ε₁) (hq₁ : p₁ + ε₁ ≤ 1) :
    achievableInfoRate p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁ =
      infoCapacity (timingChannel p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁) := rfl

/-- The achievable information rate of the timing channel is nonnegative. -/
theorem achievableInfoRate_nonneg (p₀ p₁ ε₀ ε₁ : ℝ)
    (hp₀ : 0 ≤ p₀) (hε₀ : 0 ≤ ε₀) (hq₀ : p₀ + ε₀ ≤ 1)
    (hp₁ : 0 ≤ p₁) (hε₁ : 0 ≤ ε₁) (hq₁ : p₁ + ε₁ ≤ 1) :
    0 ≤ achievableInfoRate p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁ :=
  infoCapacity_nonneg _

/-- The achievable information rate of the binary-input timing channel is at most $1$ bit. -/
theorem achievableInfoRate_le_one (p₀ p₁ ε₀ ε₁ : ℝ)
    (hp₀ : 0 ≤ p₀) (hε₀ : 0 ≤ ε₀) (hq₀ : p₀ + ε₀ ≤ 1)
    (hp₁ : 0 ≤ p₁) (hε₁ : 0 ≤ ε₁) (hq₁ : p₁ + ε₁ ≤ 1) :
    achievableInfoRate p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁ ≤ 1 := by
  refine (infoCapacity_le_logb_card_left _).trans_eq ?_
  rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]

private lemma pmf_bool_eq_bernoulliInputPMF (p : PMF Bool) :
    ∃ (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1), bernoulliInputPMF β hβ₀ hβ₁ = p := by
  have hsum : (p true).toReal + (p false).toReal = 1 := by
    have h1 : p true + p false = 1 := by
      have h := p.tsum_coe
      rwa [tsum_fintype, Fintype.sum_bool] at h
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_add (p.apply_ne_top true) (p.apply_ne_top false), ENNReal.toReal_one] at h2
  have hβ₀ : 0 ≤ (p false).toReal := ENNReal.toReal_nonneg
  have hβ₁ : (p false).toReal ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := p true)]
  refine ⟨(p false).toReal, hβ₀, hβ₁, PMF.ext fun b ↦ ?_⟩
  cases b
  · rw [bernoulliInputPMF_false, ENNReal.ofReal_toReal (p.apply_ne_top false)]
  · have htrue : 1 - (p false).toReal = (p true).toReal := by linarith
    rw [bernoulliInputPMF_true, htrue, ENNReal.ofReal_toReal (p.apply_ne_top true)]

/-- Existence of a capacity-achieving Bernoulli input distribution $\beta \in [0, 1]$ attaining
`achievableInfoRate`. -/
theorem exists_optimal_bernoulliInput (p₀ p₁ ε₀ ε₁ : ℝ)
    (hp₀ : 0 ≤ p₀) (hε₀ : 0 ≤ ε₀) (hq₀ : p₀ + ε₀ ≤ 1)
    (hp₁ : 0 ≤ p₁) (hε₁ : 0 ≤ ε₁) (hq₁ : p₁ + ε₁ ≤ 1) :
    ∃ (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1),
      channelMutualInfo (bernoulliInputPMF β hβ₀ hβ₁)
          (timingChannel p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁) =
        achievableInfoRate p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁ := by
  obtain ⟨p, hp⟩ := (isGreatest_range_channelMutualInfo
    (timingChannel p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁)).1
  obtain ⟨β, hβ₀, hβ₁, rfl⟩ := pmf_bool_eq_bernoulliInputPMF p
  exact ⟨β, hβ₀, hβ₁, hp⟩

private lemma channelMutualInfo_pureBEC_eq (ε β : ℝ)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    channelMutualInfo (bernoulliInputPMF β hβ₀ hβ₁)
        (timingChannel (1 - ε) (1 - ε) ε ε
          (sub_nonneg.mpr hε₁) hε₀ (by linarith)
          (sub_nonneg.mpr hε₁) hε₀ (by linarith)) =
      (1 - ε) * (negMulLog2 β + negMulLog2 (1 - β)) := by
  rw [channelMutualInfo_timingChannel_eq]
  rw [outputEntropyBase2_def, condOutputEntropyBase2_def,
    outputProbZero_def, outputProbOne_def, outputProbErasure_def]
  have hz : 1 - (1 - ε) - ε = 0 := by ring
  have her : (1 - β) * ε + β * ε = ε := by ring
  rw [hz, her, negMulLog2_zero]
  simp only [mul_zero, add_zero, zero_add, negMulLog2_mul]
  ring

private lemma binaryEntropyBase2_le_one {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    negMulLog2 β + negMulLog2 (1 - β) ≤ 1 := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁
  have hent : negMulLog2 β + negMulLog2 (1 - β) =
      pmfShannonEntropyReal (bernoulliInputPMF β hβ₀ hβ₁) / Real.log 2 := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_bool,
      bernoulliInputPMF_true, bernoulliInputPMF_false,
      ENNReal.toReal_ofReal h1β, ENNReal.toReal_ofReal hβ₀,
      negMulLog2_eq_negMulLog_div_log_two, negMulLog2_eq_negMulLog_div_log_two]
    ring
  rw [hent]
  have hcard : pmfShannonEntropyReal (bernoulliInputPMF β hβ₀ hβ₁) ≤ Real.log 2 := by
    simpa [Fintype.card_bool] using pmfShannonEntropyReal_le_log_card (bernoulliInputPMF β hβ₀ hβ₁)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (div_le_one hlog2).mpr hcard

/-- Specialization to a symmetric pure binary erasure channel ($p_0 = p_1 = 1 - \epsilon$ and
$\epsilon_0 = \epsilon_1 = \epsilon$): the achievable information rate equals $1 - \epsilon$,
attained at $\beta = 1 / 2$. -/
theorem achievableInfoRate_pureBEC (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    achievableInfoRate (1 - ε) (1 - ε) ε ε
      (sub_nonneg.mpr hε₁) hε₀ (by linarith)
      (sub_nonneg.mpr hε₁) hε₀ (by linarith) = 1 - ε := by
  let W := timingChannel (1 - ε) (1 - ε) ε ε
    (sub_nonneg.mpr hε₁) hε₀ (by linarith)
    (sub_nonneg.mpr hε₁) hε₀ (by linarith)
  have hhalf_mi : channelMutualInfo (bernoulliInputPMF (1 / 2) (by norm_num) (by norm_num)) W =
      1 - ε := by
    rw [channelMutualInfo_pureBEC_eq ε (1 / 2) hε₀ hε₁ (by norm_num) (by norm_num)]
    have hlog2 : Real.logb 2 (1 / 2 : ℝ) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
    have hh : negMulLog2 (1 / 2 : ℝ) + negMulLog2 (1 - 1 / 2 : ℝ) = 1 := by
      have hsub : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [hsub, negMulLog2_def]
      norm_num [hlog2]
    rw [hh, mul_one]
  refine le_antisymm ?_ ?_
  · rw [achievableInfoRate_def, infoCapacity_def]
    refine csSup_le ⟨channelMutualInfo (bernoulliInputPMF (1 / 2) (by norm_num) (by norm_num)) W,
      ⟨bernoulliInputPMF (1 / 2) (by norm_num) (by norm_num), rfl⟩⟩ ?_
    rintro _ ⟨p, rfl⟩
    dsimp only
    obtain ⟨β, hβ₀, hβ₁, rfl⟩ := pmf_bool_eq_bernoulliInputPMF p
    rw [channelMutualInfo_pureBEC_eq ε β hε₀ hε₁ hβ₀ hβ₁]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hε₁) (binaryEntropyBase2_le_one hβ₀ hβ₁)
  · rw [achievableInfoRate_def]
    exact hhalf_mi.symm.trans_le (channelMutualInfo_le_infoCapacity _ W)

/-! ### End-to-end mobile FHTD bridge and positive-rate channel example -/

/-- End-to-end bridge from Section II (`hittingProb` of the averaged mobile FHTD) to Section III
for normal diffusion ($\alpha = 1$), where unnormalized `hittingProb` genuinely satisfies
$F_h(\infty) = 1$ (`tendsto_hittingProb_atTop_normal`). Consequently `erasureProbZero` and
`erasureProbOne` match the true tail integrals $\int_{T_u}^\infty$ and
$\int_{T_u - T_1}^\infty$, and the induced timing-modulation probabilities satisfy the simplex
validity bounds required to construct `timingChannel` and `achievableInfoRate`. (For general
$\alpha > 0$, see `scaledHittingProb_timingProbs_valid`.) -/
theorem hittingProb_timingProbs_valid {D_mr D_tr T_s α r₀ η T_u T₁ : ℝ} {k : ℕ}
    (hDmr : 0 < D_mr) (hDtr : 0 < D_tr) (hTs : 0 < T_s) (hα : α = 1)
    (hr₀ : 0 ≤ r₀) (hk : 1 ≤ k)
    (hT₁ : 0 ≤ T₁) (hT₁η : T₁ ≤ η) (hηTu : η ≤ T_u) :
    let F_h := hittingProb D_mr D_tr T_s α r₀ k
    0 ≤ correctProbZero F_h η ∧ 0 ≤ erasureProbZero F_h T_u ∧
      correctProbZero F_h η + erasureProbZero F_h T_u ≤ 1 ∧
      0 ≤ correctProbOne F_h η T_u T₁ ∧ 0 ≤ erasureProbOne F_h T_u T₁ ∧
      correctProbOne F_h η T_u T₁ + erasureProbOne F_h T_u T₁ ≤ 1 := by
  subst hα
  exact timingProbs_valid_of_tendsto_one
    (monotoneOn_hittingProb hDmr.le hDtr hTs zero_lt_one hr₀ hk)
    (hittingProb_zero D_mr D_tr T_s 1 r₀ k)
    (tendsto_hittingProb_atTop_normal hDmr hDtr hTs hr₀ hk)
    hT₁ hT₁η hηTu

/-- Across all anomalous-diffusion exponents $\alpha > 0$ (including sub-diffusion $0 < \alpha < 1$
and super-diffusion $\alpha > 1$, where unnormalized `hittingProb` has total mass $1 / \alpha$),
normalizing the cumulative hitting probability by $\alpha$ yields $F_h^{\mathrm{norm}}(t) =
\alpha\, F_h(t)$ with $\lim_{t \to \infty} F_h^{\mathrm{norm}}(t) = 1$
(`tendsto_scaledHittingProb_atTop`), so the resulting timing-modulation probabilities satisfy the
simplex validity bounds for every $\alpha > 0$. -/
theorem scaledHittingProb_timingProbs_valid {D_mr D_tr T_s α r₀ η T_u T₁ : ℝ} {k : ℕ}
    (hDmr : 0 < D_mr) (hDtr : 0 < D_tr) (hTs : 0 < T_s) (hα : 0 < α)
    (hr₀ : 0 ≤ r₀) (hk : 1 ≤ k)
    (hT₁ : 0 ≤ T₁) (hT₁η : T₁ ≤ η) (hηTu : η ≤ T_u) :
    let F_h := fun t ↦ α * hittingProb D_mr D_tr T_s α r₀ k t
    0 ≤ correctProbZero F_h η ∧ 0 ≤ erasureProbZero F_h T_u ∧
      correctProbZero F_h η + erasureProbZero F_h T_u ≤ 1 ∧
      0 ≤ correctProbOne F_h η T_u T₁ ∧ 0 ≤ erasureProbOne F_h T_u T₁ ∧
      correctProbOne F_h η T_u T₁ + erasureProbOne F_h T_u T₁ ≤ 1 :=
  timingProbs_valid_of_tendsto_one
    (fun _ ht₁ _ ht₂ hle ↦ mul_le_mul_of_nonneg_left
      (monotoneOn_hittingProb hDmr.le hDtr hTs hα hr₀ hk ht₁ ht₂ hle) hα.le)
    (by rw [hittingProb_zero, mul_zero])
    (tendsto_scaledHittingProb_atTop hDmr hDtr hTs hα hr₀ hk)
    hT₁ hT₁η hηTu

/-- For the $\alpha$-normalized cumulative hitting probability $t \mapsto \alpha F_h(t)$,
`erasureProbZero` equals the exact tail integral of $\alpha\, \overline{f_{T_h}(t_h; k)}$ over
$(T_u, \infty)$ for every $\alpha > 0$. -/
theorem erasureProbZero_scaledHittingProb_eq_tail {D_mr D_tr T_s α r₀ T_u : ℝ} {k : ℕ}
    (hDmr : 0 < D_mr) (hDtr : 0 < D_tr) (hTs : 0 < T_s) (hα : 0 < α)
    (hr₀ : 0 ≤ r₀) (hk : 1 ≤ k) (hTu : 0 ≤ T_u) :
    erasureProbZero (fun t ↦ α * hittingProb D_mr D_tr T_s α r₀ k t) T_u =
      ∫ t_h in Ioi T_u, α * avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k := by
  rw [erasureProbZero_def, MeasureTheory.integral_const_mul,
    integral_Ioi_tail_avgFHTDClosedForm hDmr hDtr hTs hα hr₀ hk hTu, mul_sub,
    mul_one_div_cancel hα.ne']

/-- For the $\alpha$-normalized cumulative hitting probability $t \mapsto \alpha F_h(t)$,
`erasureProbOne` equals the exact tail integral of $\alpha\, \overline{f_{T_h}(t_h; k)}$ over
$(T_u - T_1, \infty)$ for every $\alpha > 0$ when $T_1 \le T_u$. -/
theorem erasureProbOne_scaledHittingProb_eq_tail {D_mr D_tr T_s α r₀ T_u T₁ : ℝ} {k : ℕ}
    (hDmr : 0 < D_mr) (hDtr : 0 < D_tr) (hTs : 0 < T_s) (hα : 0 < α)
    (hr₀ : 0 ≤ r₀) (hk : 1 ≤ k) (hT₁Tu : T₁ ≤ T_u) :
    erasureProbOne (fun t ↦ α * hittingProb D_mr D_tr T_s α r₀ k t) T_u T₁ =
      ∫ t_h in Ioi (T_u - T₁), α * avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k := by
  rw [erasureProbOne_def, MeasureTheory.integral_const_mul,
    integral_Ioi_tail_avgFHTDClosedForm hDmr hDtr hTs hα hr₀ hk (sub_nonneg.mpr hT₁Tu), mul_sub,
    mul_one_div_cancel hα.ne']

/-- For unnormalized `hittingProb` (which has total mass $1 / \alpha$), `tailErasureProbZero`
evaluated at $F_\infty = 1 / \alpha$ equals the tail integral over $(T_u, \infty)$, whereas
`erasureProbZero` ($1 - F_h(T_u)$) differs from this tail integral by $1 - 1 / \alpha$. -/
theorem erasureProbZero_hittingProb_sub_tail {D_mr D_tr T_s α r₀ T_u : ℝ} {k : ℕ}
    (hDmr : 0 < D_mr) (hDtr : 0 < D_tr) (hTs : 0 < T_s) (hα : 0 < α)
    (hr₀ : 0 ≤ r₀) (hk : 1 ≤ k) (hTu : 0 ≤ T_u) :
    erasureProbZero (hittingProb D_mr D_tr T_s α r₀ k) T_u -
      (∫ t_h in Ioi T_u, avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k) = 1 - 1 / α := by
  rw [erasureProbZero_def, integral_Ioi_tail_avgFHTDClosedForm hDmr hDtr hTs hα hr₀ hk hTu]
  ring

/-- Explicit positive-rate example for the timing-modulated mobile molecular channel:
with crossover and erasure probabilities ($p_0 = p_1 = 3/4$, $\epsilon_0 = \epsilon_1 = 1/8$,
crossover $1/8$), the channel validity conditions hold jointly and the achievable information
rate is strictly positive and at most $1$ bit. -/
theorem exists_intended_timingChannel_witness :
    ∃ (p₀ p₁ ε₀ ε₁ : ℝ) (hp₀ : 0 ≤ p₀) (hε₀ : 0 ≤ ε₀) (hq₀ : p₀ + ε₀ ≤ 1)
      (hp₁ : 0 ≤ p₁) (hε₁ : 0 ≤ ε₁) (hq₁ : p₁ + ε₁ ≤ 1),
      0 < achievableInfoRate p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁ ∧
        achievableInfoRate p₀ p₁ ε₀ ε₁ hp₀ hε₀ hq₀ hp₁ hε₁ hq₁ ≤ 1 := by
  refine ⟨3 / 4, 3 / 4, 1 / 8, 1 / 8, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_,
    achievableInfoRate_le_one _ _ _ _ _ _ _ _ _ _⟩
  let W := timingChannel (3 / 4 : ℝ) (3 / 4) (1 / 8) (1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let p := bernoulliInputPMF (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hmi_pos : 0 < channelMutualInfo p W := by
    have hlog716 : Real.log (7 / 16 : ℝ) = Real.log 7 - 4 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      ring
    have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    have hlog18 : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      ring
    have hlog_comb : Real.log ((2 : ℝ) ^ 13 * 3 ^ 6 / 7 ^ 7) =
        13 * Real.log 2 + 6 * Real.log 3 - 7 * Real.log 7 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
      ring
    have hmi_eq : channelMutualInfo p W =
        (1 / 8 : ℝ) * Real.log ((2 : ℝ) ^ 13 * 3 ^ 6 / 7 ^ 7) / Real.log 2 := by
      rw [channelMutualInfo_timingChannel_eq, outputEntropyBase2_def, condOutputEntropyBase2_def,
        outputProbZero_def, outputProbOne_def, outputProbErasure_def]
      norm_num [negMulLog2_def, Real.logb]
      rw [hlog716, hlog34, hlog18,
        show (5971968 / 823543 : ℝ) = (2 : ℝ) ^ 13 * 3 ^ 6 / 7 ^ 7 by norm_num, hlog_comb]
      ring
    rw [hmi_eq]
    exact div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (Real.log_pos (by norm_num))
  rw [achievableInfoRate_def]
  exact hmi_pos.trans_le (channelMutualInfo_le_infoCapacity p W)

end

end Papers.arxiv_2203_14808
