module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gael Carranza, Sanath Kumar
   Krishnamurthy, Susan Athey, "Flexible and Efficient Contextual Bandits with Heterogeneous
   Treatment Effect Oracles", arXiv:2203.16668 (v2), https://arxiv.org/abs/2203.16668. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Find

import Mathlib.Tactic.Linarith

/-!
# Epoch Schedules, Exploration Rate Schedules, and Safe Threshold Epochs

This module formalizes epoch schedules (`dyadicTau`, `dyadicPaperTau`), the round-to-epoch
assignment map `epochOfRound`, the HTEIGW inverse-gap-weighting learning rate schedule
`igwLearningRate` and its calibration identity, safe threshold epochs in `WithTop ℕ`, and effective
round cutoffs under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_16668.dyadicTau`, `Papers.arxiv_2203_16668.dyadicPaperTau`,
  `Papers.arxiv_2203_16668.strictMono_dyadicTau`,
  `Papers.arxiv_2203_16668.dyadicTau_batch_size`,
  `Papers.arxiv_2203_16668.strictMono_dyadicPaperTau`,
  `Papers.arxiv_2203_16668.dyadicPaperTau_batch_size`: shifted ($\tau_m = 2^m - 1$) and
  unshifted ($\tau_m = 2^m$ for $m \ge 1$) dyadic epoch schedules.
- `Papers.arxiv_2203_16668.epochOfRound`, `Papers.arxiv_2203_16668.le_tau_epochOfRound`,
  `Papers.arxiv_2203_16668.epochOfRound_monotone`,
  `Papers.arxiv_2203_16668.epochOfRound_pos`,
  `Papers.arxiv_2203_16668.tau_pred_lt_of_pos`,
  `Papers.arxiv_2203_16668.epochOfRound_eq_iff`,
  `Papers.arxiv_2203_16668.two_le_epochOfRound`: round-to-epoch map $m(t)$ and characterizations.
- `Papers.arxiv_2203_16668.igwLearningRate`, `Papers.arxiv_2203_16668.igwLearningRate_one`,
  `Papers.arxiv_2203_16668.igwLearningRate_succ`,
  `Papers.arxiv_2203_16668.igwLearningRate_nonneg`,
  `Papers.arxiv_2203_16668.igwLearningRate_pos`,
  `Papers.arxiv_2203_16668.sqrt_card_div_two_mul_igwLearningRate_succ`: exploration rate
  schedule $\gamma_m$ and calibration identity $\frac{\sqrt{K}}{2\gamma_{m+1}} = \sqrt{2\xi_m}$.
- `Papers.arxiv_2203_16668.safeThresholdEpoch`,
  `Papers.arxiv_2203_16668.safeThresholdEpochPaper`,
  `Papers.arxiv_2203_16668.mul_le_rate_of_le_safeThresholdEpoch`,
  `Papers.arxiv_2203_16668.safeThresholdEpoch_zero_eq_top`,
  `Papers.arxiv_2203_16668.roundEpochCutoff`: safe threshold epochs $m^* \in \mathbb{N} \cup
  \{\infty\}$ and round cutoffs.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.16668v2`):
- Section 4: `dyadicPaperTau`, `epochOfRound`,
  `igwLearningRate`, `sqrt_card_div_two_mul_igwLearningRate_succ`.
- Appendix B.3: `safeThresholdEpoch`, `safeThresholdEpochPaper`,
  `roundEpochCutoff`.

## Formalization Notes

- Appendix B.3 writes confidence $\delta' / m^2$ (`safeThresholdEpochPaper`),
  whereas Algorithm 1 and Eq.  calibrate epoch $m+1$ at $\delta' / (m+1)^2$
  (`safeThresholdEpoch`), and the verbal characterization (`main.tex:680`: "the last epoch before
  the estimation rate ... goes below the misspecification level") is captured via prefix-safety.

-/

public section

noncomputable section

namespace Papers.arxiv_2203_16668

section EpochScheduleAndLearningRate

/-- The shifted dyadic epoch schedule $\tau_m = 2^m - 1$ ($\tau_0 = 0, \tau_1 = 1, \tau_2 = 3,
\dots$), whose epoch $m \ge 1$ has batch length $\tau_m - \tau_{m-1} = 2^{m-1}$. -/
@[expose] def dyadicTau (m : ℕ) : ℕ := 2 ^ m - 1

/-- Definitional unfolding of `dyadicTau`. -/
theorem dyadicTau_def (m : ℕ) : dyadicTau m = 2 ^ m - 1 := rfl

@[simp]
theorem dyadicTau_zero : dyadicTau 0 = 0 := rfl

@[simp]
theorem dyadicTau_one : dyadicTau 1 = 1 := rfl

/-- `dyadicTau` is strictly increasing. -/
theorem strictMono_dyadicTau : StrictMono dyadicTau :=
  strictMono_nat_of_lt_succ fun n ↦ by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 2 ^ n < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
    simp only [dyadicTau]
    omega

/-- Batch size of epoch $m \ge 1$ under `dyadicTau` is $2^{m-1}$. -/
theorem dyadicTau_batch_size {m : ℕ} (hm : 1 ≤ m) :
    dyadicTau m - dyadicTau (m - 1) = 2 ^ (m - 1) := by
  dsimp only [dyadicTau]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [Nat.add_sub_cancel, Nat.pow_succ]
  omega

/-- The power-of-two dyadic epoch schedule $\tau_0 = 0$ and $\tau_m = 2^m$ for $m \ge 1$. -/
@[expose] def dyadicPaperTau (m : ℕ) : ℕ := if m = 0 then 0 else 2 ^ m

/-- Definitional unfolding of `dyadicPaperTau`. -/
theorem dyadicPaperTau_def (m : ℕ) : dyadicPaperTau m = if m = 0 then 0 else 2 ^ m := rfl

@[simp]
theorem dyadicPaperTau_zero : dyadicPaperTau 0 = 0 := rfl

@[simp]
theorem dyadicPaperTau_apply_pos {m : ℕ} (hm : 1 ≤ m) :
    dyadicPaperTau m = 2 ^ m := by
  have hm0 : m ≠ 0 := by omega
  simp [dyadicPaperTau, hm0]

/-- `dyadicPaperTau` is strictly increasing. -/
theorem strictMono_dyadicPaperTau : StrictMono dyadicPaperTau := by
  intro a b hab
  by_cases ha : a = 0
  · subst ha
    have hb0 : b ≠ 0 := by omega
    simp [dyadicPaperTau, hb0]
  · have hb0 : b ≠ 0 := by omega
    simp only [dyadicPaperTau, ha, ↓reduceIte, hb0]
    exact Nat.pow_lt_pow_right (by norm_num) hab

/-- Batch size of epoch $m \ge 2$ under `dyadicPaperTau` is $2^{m-1}$. -/
theorem dyadicPaperTau_batch_size {m : ℕ} (hm : 2 ≤ m) :
    dyadicPaperTau m - dyadicPaperTau (m - 1) = 2 ^ (m - 1) := by
  rw [dyadicPaperTau_apply_pos (by omega), dyadicPaperTau_apply_pos (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, (Nat.sub_add_cancel hm).symm⟩
  rw [show k + 2 - 1 = k + 1 by omega, Nat.pow_succ]
  omega

/-- The epoch $m(t)$ containing round $t \ge 1$ under a strictly increasing epoch schedule
$\tau : \mathbb{N} \to \mathbb{N}$, defined as the least $m$ with $t \le \tau_m$. -/
def epochOfRound (τ : ℕ → ℕ) (hτ : StrictMono τ) (t : ℕ) : ℕ :=
  Nat.find (⟨t, hτ.id_le t⟩ : ∃ m : ℕ, t ≤ τ m)

/-- Definitional unfolding of `epochOfRound`. -/
theorem epochOfRound_def (τ : ℕ → ℕ) (hτ : StrictMono τ) (t : ℕ) :
    epochOfRound τ hτ t = Nat.find (⟨t, hτ.id_le t⟩ : ∃ m : ℕ, t ≤ τ m) := by rfl

/-- Round $t$ is at most the end-round $\tau_{m(t)}$ of its epoch. -/
theorem le_tau_epochOfRound (τ : ℕ → ℕ) (hτ : StrictMono τ) (t : ℕ) :
    t ≤ τ (epochOfRound τ hτ t) :=
  Nat.find_spec (⟨t, hτ.id_le t⟩ : ∃ m : ℕ, t ≤ τ m)

/-- `epochOfRound τ hτ` is monotone in $t$. -/
theorem epochOfRound_monotone (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    Monotone (epochOfRound τ hτ) :=
  fun _ _ hab ↦ Nat.find_le (hab.trans (le_tau_epochOfRound τ hτ _))

/-- Every round $t \ge 1$ belongs to a positive epoch $m(t) \ge 1$. -/
theorem epochOfRound_pos (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    {t : ℕ} (ht : 1 ≤ t) :
    1 ≤ epochOfRound τ hτ t := by
  by_contra! hlt
  have h0 : epochOfRound τ hτ t = 0 := by omega
  have hle := le_tau_epochOfRound τ hτ t
  rw [h0, hτ0] at hle
  omega

/-- Round $t \ge 1$ strictly exceeds the previous epoch's end-round $\tau_{m(t) - 1}$. -/
theorem tau_pred_lt_of_pos (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    {t : ℕ} (ht : 1 ≤ t) :
    τ (epochOfRound τ hτ t - 1) < t := by
  have hm := epochOfRound_pos τ hτ0 hτ ht
  have hnot := Nat.find_min (⟨t, hτ.id_le t⟩ : ∃ m : ℕ, t ≤ τ m)
    (show epochOfRound τ hτ t - 1 < epochOfRound τ hτ t by omega)
  exact Nat.lt_of_not_ge hnot

/-- Characterization of `epochOfRound τ hτ t = m` for $t \ge 1$ and $m \ge 1$:
$\tau_{m - 1} < t \le \tau_m$. -/
theorem epochOfRound_eq_iff (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    {t m : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) :
    epochOfRound τ hτ t = m ↔ τ (m - 1) < t ∧ t ≤ τ m := by
  constructor
  · rintro rfl
    exact ⟨tau_pred_lt_of_pos τ hτ0 hτ ht, le_tau_epochOfRound τ hτ t⟩
  · rintro ⟨hgt, hle⟩
    refine le_antisymm (Nat.find_le hle) ?_
    by_contra! hlt
    have hk : epochOfRound τ hτ t ≤ m - 1 := by omega
    have htau : τ (epochOfRound τ hτ t) ≤ τ (m - 1) := hτ.monotone hk
    exact Nat.lt_irrefl t
      (lt_of_le_of_lt (le_tau_epochOfRound τ hτ t) (lt_of_le_of_lt htau hgt))

/-- Rounds $1 \le t \le \tau_1$ belong to epoch $1$. -/
theorem epochOfRound_eq_one (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    {t : ℕ} (ht : 1 ≤ t) (hle : t ≤ τ 1) :
    epochOfRound τ hτ t = 1 :=
  (epochOfRound_eq_iff τ hτ0 hτ ht le_rfl).mpr ⟨by simp [hτ0]; omega, hle⟩

/-- Rounds $t > \tau_1$ belong to epoch $m(t) \ge 2$. -/
theorem two_le_epochOfRound (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    {t : ℕ} (hgt : τ 1 < t) :
    2 ≤ epochOfRound τ hτ t := by
  have ht : 1 ≤ t := by omega
  have hm1 := epochOfRound_pos τ hτ0 hτ ht
  by_contra! hlt
  have hm_eq : epochOfRound τ hτ t = 1 := by omega
  have hle := le_tau_epochOfRound τ hτ t
  rw [hm_eq] at hle
  omega

/-- Under `dyadicTau`, any round $t \le 2^k - 1$ has epoch $m(t) \le k$. -/
theorem epochOfRound_dyadicTau_le {t k : ℕ} (hle : t ≤ 2 ^ k - 1) :
    epochOfRound dyadicTau strictMono_dyadicTau t ≤ k :=
  Nat.find_le hle

/-- Under `dyadicPaperTau`, any round $t \le 2^k$ ($k \ge 1$) has epoch $m(t) \le k$. -/
theorem epochOfRound_dyadicPaperTau_le {t k : ℕ} (hk : 1 ≤ k) (hle : t ≤ 2 ^ k) :
    epochOfRound dyadicPaperTau strictMono_dyadicPaperTau t ≤ k := by
  refine Nat.find_le ?_
  rw [dyadicPaperTau_apply_pos hk]
  exact hle

/-- The HTEIGW exploration rate schedule $\gamma_m$:
$\gamma_1 = 1$, and for $m \ge 2$,
$\gamma_m = \sqrt{\frac{1}{8}}\sqrt{\frac{K}{\xi(\tau_{m-1} - \tau_{m-2}, \delta/(2m^2))}}$. -/
def igwLearningRate (K : ℕ) (ξ : ℕ → ℝ → ℝ) (δ : ℝ) (τ : ℕ → ℕ) (m : ℕ) : ℝ :=
  if m ≤ 1 then 1
  else
    Real.sqrt (1 / 8) *
      Real.sqrt ((K : ℝ) / ξ (τ (m - 1) - τ (m - 2)) (δ / (2 * (m : ℝ) ^ 2)))

/-- Definitional unfolding of `igwLearningRate`. -/
theorem igwLearningRate_def (K : ℕ) (ξ : ℕ → ℝ → ℝ) (δ : ℝ) (τ : ℕ → ℕ) (m : ℕ) :
    igwLearningRate K ξ δ τ m =
      if m ≤ 1 then 1
      else
        Real.sqrt (1 / 8) *
          Real.sqrt ((K : ℝ) / ξ (τ (m - 1) - τ (m - 2)) (δ / (2 * (m : ℝ) ^ 2))) := by rfl

@[simp]
theorem igwLearningRate_one (K : ℕ) (ξ : ℕ → ℝ → ℝ) (δ : ℝ) (τ : ℕ → ℕ) :
    igwLearningRate K ξ δ τ 1 = 1 := by
  simp [igwLearningRate_def]

/-- At epoch $m + 1$ ($m \ge 1$), `igwLearningRate` uses batch size $\tau_m - \tau_{m-1}$
and confidence $\delta / (2(m+1)^2)$. -/
theorem igwLearningRate_succ (K : ℕ) (ξ : ℕ → ℝ → ℝ) (δ : ℝ) (τ : ℕ → ℕ)
    {m : ℕ} (hm : 1 ≤ m) :
    igwLearningRate K ξ δ τ (m + 1) =
      Real.sqrt (1 / 8) *
        Real.sqrt ((K : ℝ) / ξ (τ m - τ (m - 1)) (δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2))) := by
  have hnot : ¬ (m + 1 ≤ 1) := by omega
  simp [igwLearningRate_def, hnot]

/-- Nonnegativity of `igwLearningRate`. -/
theorem igwLearningRate_nonneg (K : ℕ) (ξ : ℕ → ℝ → ℝ) (δ : ℝ) (τ : ℕ → ℕ) (m : ℕ) :
    0 ≤ igwLearningRate K ξ δ τ m := by
  rw [igwLearningRate_def]
  split_ifs
  · exact zero_le_one
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Positivity of `igwLearningRate` whenever $K \ge 1$ and the estimation rate is positive. -/
theorem igwLearningRate_pos {K : ℕ} (hK : 1 ≤ K) (ξ : ℕ → ℝ → ℝ) (δ : ℝ) (τ : ℕ → ℕ)
    (m : ℕ)
    (hξ : 2 ≤ m → 0 < ξ (τ (m - 1) - τ (m - 2)) (δ / (2 * (m : ℝ) ^ 2))) :
    0 < igwLearningRate K ξ δ τ m := by
  rw [igwLearningRate_def]
  split_ifs with hm
  · exact zero_lt_one
  · have hm2 : 2 ≤ m := by omega
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num))
      (Real.sqrt_pos.mpr (div_pos hKpos (hξ hm2)))

/-- Key calibration identity for $\gamma_{m+1}$: when $K \ge 1$ and
$\xi_m \coloneqq \xi(\tau_m - \tau_{m-1}, \delta/(2(m+1)^2)) > 0$,
$\frac{\sqrt{K}}{2\gamma_{m+1}} = \sqrt{2\xi_m}$. -/
theorem sqrt_card_div_two_mul_igwLearningRate_succ {K : ℕ} (hK : 1 ≤ K)
    (ξ : ℕ → ℝ → ℝ) (δ : ℝ) (τ : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m)
    (hξ : 0 < ξ (τ m - τ (m - 1)) (δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2))) :
    √(K : ℝ) / (2 * igwLearningRate K ξ δ τ (m + 1)) =
      √(2 * ξ (τ m - τ (m - 1)) (δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2))) := by
  rw [igwLearningRate_succ K ξ δ τ hm]
  set ξm := ξ (τ m - τ (m - 1)) (δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2))
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.mpr hKpos
  have hsξ : 0 < √ξm := Real.sqrt_pos.mpr hξ
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h18 : √(1 / 8 : ℝ) = (2 * √2)⁻¹ := by
    rw [one_div, Real.sqrt_inv, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_div hKpos.le, h18, Real.sqrt_mul (by norm_num)]
  field_simp

/-- The safe threshold epoch $m^* \in \mathbb{N} \cup \{\infty\}$ ("the last epoch before the
estimation rate of the $R$-loss oracle goes below the misspecification level", Appendix B.3) under
the epoch-$(m+1)$ confidence calibration $\delta / (2(m+1)^2)$, defined in `WithTop ℕ` so that
realizable models ($B = 0$) attain $m^* = \top$. -/
def safeThresholdEpoch (ξ : ℕ → ℝ → ℝ) (δ : ℝ) (τ : ℕ → ℕ)
    (C₀ B : ℝ) : WithTop ℕ :=
  sSup {m : WithTop ℕ | ∀ n : ℕ, 1 ≤ n → (n : WithTop ℕ) ≤ m →
    C₀ * B ≤ ξ (τ n - τ (n - 1)) (δ / (2 * ((n + 1 : ℕ) : ℝ) ^ 2))}

/-- Definitional unfolding of `safeThresholdEpoch`. -/
theorem safeThresholdEpoch_def (ξ : ℕ → ℝ → ℝ) (δ : ℝ) (τ : ℕ → ℕ) (C₀ B : ℝ) :
    safeThresholdEpoch ξ δ τ C₀ B =
      sSup {m : WithTop ℕ | ∀ n : ℕ, 1 ≤ n → (n : WithTop ℕ) ≤ m →
        C₀ * B ≤ ξ (τ n - τ (n - 1)) (δ / (2 * ((n + 1 : ℕ) : ℝ) ^ 2))} := by rfl

/-- The unshifted safe threshold epoch $m^* \in \mathbb{N} \cup \{\infty\}$ with confidence level
$\delta / (2 m^2)$ at epoch $m \ge 1$. -/
def safeThresholdEpochPaper (ξ : ℕ → ℝ → ℝ) (δ : ℝ) (τ : ℕ → ℕ)
    (C₀ B : ℝ) : WithTop ℕ :=
  sSup {m : WithTop ℕ | ∀ n : ℕ, 1 ≤ n → (n : WithTop ℕ) ≤ m →
    C₀ * B ≤ ξ (τ n - τ (n - 1)) (δ / (2 * (n : ℝ) ^ 2))}

/-- Definitional unfolding of `safeThresholdEpochPaper`. -/
theorem safeThresholdEpochPaper_def (ξ : ℕ → ℝ → ℝ) (δ : ℝ) (τ : ℕ → ℕ) (C₀ B : ℝ) :
    safeThresholdEpochPaper ξ δ τ C₀ B =
      sSup {m : WithTop ℕ | ∀ n : ℕ, 1 ≤ n → (n : WithTop ℕ) ≤ m →
        C₀ * B ≤ ξ (τ n - τ (n - 1)) (δ / (2 * (n : ℝ) ^ 2))} := by rfl

private lemma nat_le_sSup_prefix_withTop_imp {f : ℕ → ℝ} (c : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hle : (m : WithTop ℕ) ≤
      sSup {w : WithTop ℕ | ∀ n : ℕ, 1 ≤ n → (n : WithTop ℕ) ≤ w → c ≤ f n}) :
    c ≤ f m := by
  have hlt : ((m - 1 : ℕ) : WithTop ℕ) <
      sSup {w : WithTop ℕ | ∀ n : ℕ, 1 ≤ n → (n : WithTop ℕ) ≤ w → c ≤ f n} :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : m - 1 < m)) hle
  obtain ⟨w, hw_mem, hnw⟩ := lt_sSup_iff.mp hlt
  have hmw : (m : WithTop ℕ) ≤ w := by
    cases w with
    | top => exact le_top
    | coe k =>
      have hk : m - 1 < k := WithTop.coe_lt_coe.mp hnw
      have hmk : m ≤ k := by omega
      exact WithTop.coe_le_coe.mpr hmk
  exact hw_mem m hm hmw

/-- Every epoch $1 \le m \le m^*$ satisfies
$C_0 B \le \xi(\tau_m - \tau_{m-1}, \delta/(2(m+1)^2))$. -/
theorem mul_le_rate_of_le_safeThresholdEpoch {ξ : ℕ → ℝ → ℝ} {δ : ℝ} {τ : ℕ → ℕ} {C₀ B : ℝ}
    {m : ℕ} (hm : 1 ≤ m)
    (hle : (m : WithTop ℕ) ≤ safeThresholdEpoch ξ δ τ C₀ B) :
    C₀ * B ≤ ξ (τ m - τ (m - 1)) (δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) :=
  nat_le_sSup_prefix_withTop_imp (C₀ * B) hm hle

/-- Every epoch $1 \le m \le m^*_{\mathrm{paper}}$ satisfies
$C_0 B \le \xi(\tau_m - \tau_{m-1}, \delta/(2m^2))$. -/
theorem mul_le_rate_of_le_safeThresholdEpochPaper {ξ : ℕ → ℝ → ℝ} {δ : ℝ} {τ : ℕ → ℕ} {C₀ B : ℝ}
    {m : ℕ} (hm : 1 ≤ m)
    (hle : (m : WithTop ℕ) ≤ safeThresholdEpochPaper ξ δ τ C₀ B) :
    C₀ * B ≤ ξ (τ m - τ (m - 1)) (δ / (2 * (m : ℝ) ^ 2)) :=
  nat_le_sSup_prefix_withTop_imp (C₀ * B) hm hle

/-- When the per-epoch rate is non-increasing on $n \ge 1$, `safeThresholdEpoch` coincides with the
supremum of individual epochs satisfying $C_0 B \le \xi_n$. -/
theorem safeThresholdEpoch_eq_sSup_of_antitoneOn {ξ : ℕ → ℝ → ℝ} {δ : ℝ} {τ : ℕ → ℕ} {C₀ B : ℝ}
    (hanti : AntitoneOn
      (fun n : ℕ ↦ ξ (τ n - τ (n - 1)) (δ / (2 * ((n + 1 : ℕ) : ℝ) ^ 2)))
      {n : ℕ | 1 ≤ n}) :
    safeThresholdEpoch ξ δ τ C₀ B =
      sSup {m : WithTop ℕ | ∃ n : ℕ, m = (n : WithTop ℕ) ∧ 1 ≤ n ∧
        C₀ * B ≤ ξ (τ n - τ (n - 1)) (δ / (2 * ((n + 1 : ℕ) : ℝ) ^ 2))} := by
  rw [safeThresholdEpoch_def]
  refine le_antisymm (sSup_le fun w hw ↦ ?_) (sSup_le fun w hw ↦ ?_)
  · cases w with
    | top =>
      refine le_of_forall_lt fun u hu ↦ ?_
      lift u to ℕ using hu.ne_top
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self u))
        (le_sSup ⟨u + 1, rfl, by omega, hw (u + 1) (by omega) le_top⟩)
    | coe k =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact bot_le
      · exact le_sSup ⟨k, rfl, hk, hw k hk le_rfl⟩
  · obtain ⟨n, rfl, hn1, hfn⟩ := hw
    refine le_sSup fun k hk1 hkn ↦ ?_
    exact hfn.trans (hanti hk1 hn1 (WithTop.coe_le_coe.mp hkn))

/-- Under model realizability ($B = 0$) and nonnegative estimation rates, `safeThresholdEpoch`
equals $\top$. -/
theorem safeThresholdEpoch_zero_eq_top {ξ : ℕ → ℝ → ℝ} {δ : ℝ} {τ : ℕ → ℕ} {C₀ : ℝ}
    (hnn : ∀ n, 1 ≤ n → 0 ≤ ξ (τ n - τ (n - 1)) (δ / (2 * ((n + 1 : ℕ) : ℝ) ^ 2))) :
    safeThresholdEpoch ξ δ τ C₀ 0 = ⊤ := by
  rw [safeThresholdEpoch_def, eq_top_iff]
  exact le_sSup fun n hn _ ↦ by simpa using hnn n hn

/-- Under model realizability ($B = 0$) and nonnegative estimation rates, `safeThresholdEpochPaper`
equals $\top$. -/
theorem safeThresholdEpochPaper_zero_eq_top {ξ : ℕ → ℝ → ℝ} {δ : ℝ} {τ : ℕ → ℕ} {C₀ : ℝ}
    (hnn : ∀ n, 1 ≤ n → 0 ≤ ξ (τ n - τ (n - 1)) (δ / (2 * (n : ℝ) ^ 2))) :
    safeThresholdEpochPaper ξ δ τ C₀ 0 = ⊤ := by
  rw [safeThresholdEpochPaper_def, eq_top_iff]
  exact le_sSup fun n hn _ ↦ by simpa using hnn n hn

/-- Effective round cutoff $\min(T, \tau_{M + 1})$ for $M \in \mathbb{N} \cup \{\infty\}$,
evaluating to $T$ when $M = \top$ and $\min(T, \tau_{m + 1})$ when $M = m$. -/
def roundEpochCutoff (τ : ℕ → ℕ) (M : WithTop ℕ) (T : ℕ) : ℕ :=
  match M with
  | ⊤ => T
  | (m : ℕ) => min T (τ (m + 1))

@[simp]
theorem roundEpochCutoff_top (τ : ℕ → ℕ) (T : ℕ) :
    roundEpochCutoff τ ⊤ T = T := by rfl

@[simp]
theorem roundEpochCutoff_coe (τ : ℕ → ℕ) (m T : ℕ) :
    roundEpochCutoff τ (m : WithTop ℕ) T = min T (τ (m + 1)) := by rfl

/-- `roundEpochCutoff τ M T` is always at most $T$. -/
theorem roundEpochCutoff_le (τ : ℕ → ℕ) (M : WithTop ℕ) (T : ℕ) :
    roundEpochCutoff τ M T ≤ T := by
  cases M with
  | top => rw [roundEpochCutoff_top]
  | coe m =>
    change roundEpochCutoff τ (m : WithTop ℕ) T ≤ T
    rw [roundEpochCutoff_coe]
    exact min_le_left T (τ (m + 1))

/-- Every round $1 \le t \le \mathrm{roundEpochCutoff}\ \tau\ M\ T$ has epoch
$(m(t) : \mathrm{WithTop}\ \mathbb{N}) \le M + 1$. -/
theorem epochOfRound_coe_le_succ_of_le_roundEpochCutoff
    (τ : ℕ → ℕ) (hτ : StrictMono τ) {M : WithTop ℕ} {t T : ℕ}
    (ht : t ≤ roundEpochCutoff τ M T) :
    (epochOfRound τ hτ t : WithTop ℕ) ≤ M + 1 := by
  cases M with
  | top =>
    simp
  | coe m =>
    change t ≤ roundEpochCutoff τ (m : WithTop ℕ) T at ht
    rw [roundEpochCutoff_coe] at ht
    have hm : epochOfRound τ hτ t ≤ m + 1 := Nat.find_le (ht.trans (min_le_right T (τ (m + 1))))
    have hcoe : (epochOfRound τ hτ t : WithTop ℕ) ≤ ((m + 1 : ℕ) : WithTop ℕ) :=
      Nat.cast_le.mpr hm
    simpa [Nat.cast_add, Nat.cast_one] using hcoe

end EpochScheduleAndLearningRate

end Papers.arxiv_2203_16668
