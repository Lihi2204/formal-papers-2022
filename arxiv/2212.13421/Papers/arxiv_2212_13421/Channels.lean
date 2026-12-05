module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Hooshmand, Farhad Naserizadeh, Jalil
   Mazloum, "Hardware Implementation of a Polar Code-based Public Key Cryptosystem",
   arXiv:2212.13421, https://arxiv.org/abs/2212.13421. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Probability.Hellinger
public import Papers.arxiv_2212_13421.PolarCode

import CslibFrontier.Probability.PMF
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Section 2 & 2.1: B-DMC Parameters, Channel Polarization, and Bhattacharyya Sorting

This module formalizes the B-DMC channel parameters, binary erasure and binary symmetric channel
models, one-step polarization identities, recursive BEC Bhattacharyya evaluation (Equation (3)),
and channel-sorting construction (Section 2 & Section 2.1 Steps 2–4, `paper.md:25–50`) of
Hooshmand, Naserizadeh, and Mazloum (`arXiv:2212.13421`) using `PMF` and
`Cslib.Probability.PMF.bhattacharyya` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2212_13421.BDMC`, `Papers.arxiv_2212_13421.channelCapacity`,
  `Papers.arxiv_2212_13421.channelBhattacharyya`: binary-input discrete memoryless channels,
  symmetric capacity $I(W)$ (Equation (1), `paper.md:30`), and Bhattacharyya parameter $Z(W)$
  (Equation (2), `paper.md:31`, directly via `Cslib.Probability.PMF.bhattacharyya`).
* `Papers.arxiv_2212_13421.becChannel`, `Papers.arxiv_2212_13421.bscZMod2`: binary erasure
  channel $\mathrm{BEC}(\varepsilon)$ and binary symmetric channel $\mathrm{BSC}(p)$ on `ZMod 2`.
* `Papers.arxiv_2212_13421.polarMinusChannel`, `Papers.arxiv_2212_13421.polarPlusChannel`:
  Arıkan's one-step channel-splitting transforms $W^-$ and $W^+$.
* `Papers.arxiv_2212_13421.becBhattacharyyaRec`, `Papers.arxiv_2212_13421.polarBecPoly`,
  `Papers.arxiv_2212_13421.polarFinToPath`: recursive BEC Bhattacharyya parameter evaluation
  (Equation (3), `paper.md:43–48`) and binary-path polynomials.
* `Papers.arxiv_2212_13421.bhattacharyyaSortPerm`,
  `Papers.arxiv_2212_13421.bhattacharyyaInfoSet`,
  `Papers.arxiv_2212_13421.bhattacharyyaFrozenSet`: channel-sorting permutation $\pi_n$ and
  resulting information/frozen sets (Section 2.1 Steps 3–4, `paper.md:49–50`).

## Main results

* `Papers.arxiv_2212_13421.channelCapacity_mem_Icc`,
  `Papers.arxiv_2212_13421.channelBhattacharyya_mem_Icc`,
  `Papers.arxiv_2212_13421.bec_bhattacharyya_eq`,
  `Papers.arxiv_2212_13421.bec_capacity_eq`: bounds $I(W), Z(W) \in [0, 1]$ and exact
  $\mathrm{BEC}(\varepsilon)$ evaluations (`paper.md:34–35`).
* `Papers.arxiv_2212_13421.channelBhattacharyya_polarPlusChannel`,
  `Papers.arxiv_2212_13421.channelBhattacharyya_polarMinusChannel_le`,
  `Papers.arxiv_2212_13421.channelBhattacharyya_polarMinusChannel_bec`: one-step polarization
  relations $Z(W^+) = Z(W)^2$, $Z(W^-) \le 2 Z(W) - Z(W)^2$, and exact BEC equality.
* `Papers.arxiv_2212_13421.becBhattacharyyaRec_eq_polarBecPoly_reverse`,
  `Papers.arxiv_2212_13421.becBhattacharyyaRec_vs_natural_path_witness`: exact reversed-path
  identification of Equation (3) and concrete witness at $m = 2, i = 1, \varepsilon = 1/2$.
* `Papers.arxiv_2212_13421.card_bhattacharyyaInfoSet`,
  `Papers.arxiv_2212_13421.card_bhattacharyyaFrozenSet`,
  `Papers.arxiv_2212_13421.bhattacharyyaInfoSet_le_frozen`: cardinality and optimality of the
  sorted information and frozen index sets (Section 2.1 Steps 3–4, `paper.md:49–50`).
-/

public section

noncomputable section

open Cslib.Probability Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2212_13421

/-! ### 1. B-DMC capacity $I(W)$, Bhattacharyya parameter $Z(W)$, BEC, and BSC -/

/-- A binary-input discrete memoryless channel (B-DMC)
$W : \mathbb{F}_2 \to \mathrm{PMF}(\mathcal{Y})$ mapping each binary input symbol
$x \in \mathrm{ZMod}\,2$ to its output distribution $W(\cdot \mid x)$
(Section 2, `paper.md:27`). -/
abbrev BDMC (Y : Type*) := ZMod 2 → PMF Y

/-- Symmetric capacity $I(W)$ of a B-DMC $W$ (Section 2, Equation (1), `paper.md:30`):
$I(W) = \sum_{y \in \mathcal{Y}} \sum_{x \in \{0, 1\}} \frac{1}{2} W(y \mid x)
\log_2 \frac{W(y \mid x)}{\frac{1}{2} W(y \mid 0) + \frac{1}{2} W(y \mid 1)}$. -/
def channelCapacity {Y : Type*} [Fintype Y] (W : BDMC Y) : ℝ :=
  ∑ y : Y, ∑ x : ZMod 2,
    (1 / 2 : ℝ) * (W x y).toReal *
      Real.logb 2
        ((W x y).toReal / ((1 / 2 : ℝ) * (W 0 y).toReal + (1 / 2 : ℝ) * (W 1 y).toReal))

/-- Bhattacharyya parameter $Z(W) = \sum_{y \in \mathcal{Y}} \sqrt{W(y \mid 0) W(y \mid 1)}$ of a
B-DMC $W$ (Section 2, Equation (2), `paper.md:31`), defined via
`Cslib.Probability.PMF.bhattacharyya`. -/
def channelBhattacharyya {Y : Type*} (W : BDMC Y) : ℝ :=
  Cslib.Probability.PMF.bhattacharyya (W 0) (W 1)

/-- Finite-sum formula for `channelBhattacharyya` matching Equation (2) (`paper.md:31`). -/
theorem channelBhattacharyya_eq_sum {Y : Type*} [Fintype Y] (W : BDMC Y) :
    channelBhattacharyya W = ∑ y : Y, Real.sqrt ((W 0 y).toReal * (W 1 y).toReal) :=
  Cslib.Probability.PMF.bhattacharyya_eq_sum (W 0) (W 1)

/-- The Bhattacharyya parameter of any B-DMC satisfies $0 \le Z(W) \le 1$ (`paper.md:34`). -/
theorem channelBhattacharyya_mem_Icc {Y : Type*} (W : BDMC Y) :
    0 ≤ channelBhattacharyya W ∧ channelBhattacharyya W ≤ 1 :=
  ⟨Cslib.Probability.PMF.bhattacharyya_nonneg (W 0) (W 1),
    Cslib.Probability.PMF.bhattacharyya_le_one (W 0) (W 1)⟩

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

private lemma sum_zmod2_eq {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ x : ZMod 2, f x) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

/-- The symmetric capacity of any B-DMC satisfies $0 \le I(W) \le 1$ (`paper.md:34`). -/
theorem channelCapacity_mem_Icc {Y : Type*} [Fintype Y] (W : BDMC Y) :
    0 ≤ channelCapacity W ∧ channelCapacity W ≤ 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · unfold channelCapacity
    refine Finset.sum_nonneg fun y _ ↦ ?_
    let a0 : ℝ := (W 0 y).toReal
    let a1 : ℝ := (W 1 y).toReal
    let q : ℝ := (1 / 2 : ℝ) * a0 + (1 / 2 : ℝ) * a1
    have ha0 : 0 ≤ a0 := ENNReal.toReal_nonneg
    have ha1 : 0 ≤ a1 := ENNReal.toReal_nonneg
    have hq_def : q = (1 / 2 : ℝ) * a0 + (1 / 2 : ℝ) * a1 := rfl
    have hpt : ∀ a : ℝ, 0 ≤ a → a ≤ 2 * q →
        (a - q) / Real.log 2 ≤ a * Real.logb 2 (a / q) := by
      intro a ha haq
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp only [zero_mul, zero_sub]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hlog2_pos.le
      · have hq_pos : 0 < q := by linarith
        rw [Real.logb, mul_div_assoc', div_le_div_iff_of_pos_right hlog2_pos]
        have hinv : Real.log (q / a) ≤ q / a - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hq_pos ha_pos)
        have hneg : Real.log (a / q) = -Real.log (q / a) := by
          rw [← Real.log_inv, inv_div]
        rw [hneg]
        have hmul := mul_le_mul_of_nonneg_left hinv ha_pos.le
        have hcancel : a * (q / a - 1) = q - a := by field_simp
        linarith
    rw [sum_zmod2_eq]
    have h0 := hpt a0 ha0 (by linarith)
    have h1 := hpt a1 ha1 (by linarith)
    have hsum_zero : (a0 - q) / Real.log 2 + (a1 - q) / Real.log 2 = 0 := by
      rw [← add_div]
      have : a0 - q + (a1 - q) = 0 := by linarith
      rw [this, zero_div]
    change (1 / 2 : ℝ) * a0 * Real.logb 2 (a0 / q) +
        (1 / 2 : ℝ) * a1 * Real.logb 2 (a1 / q) ≥ 0
    linarith
  · unfold channelCapacity
    have hle :
        (∑ y : Y, ∑ x : ZMod 2,
            (1 / 2 : ℝ) * (W x y).toReal *
              Real.logb 2
                ((W x y).toReal /
                  ((1 / 2 : ℝ) * (W 0 y).toReal + (1 / 2 : ℝ) * (W 1 y).toReal))) ≤
          ∑ y : Y, ∑ x : ZMod 2, (1 / 2 : ℝ) * (W x y).toReal := by
      refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
      let a : ℝ := (W x y).toReal
      let q : ℝ := (1 / 2 : ℝ) * (W 0 y).toReal + (1 / 2 : ℝ) * (W 1 y).toReal
      have ha : 0 ≤ a := ENNReal.toReal_nonneg
      rcases ha.eq_or_lt with ha0 | ha_pos
      · change (1 / 2 : ℝ) * a * Real.logb 2 (a / q) ≤ (1 / 2 : ℝ) * a
        rw [← ha0]
        simp
      · have hle2q : a ≤ 2 * q := by
          have hw0 : 0 ≤ (W 0 y).toReal := ENNReal.toReal_nonneg
          have hw1 : 0 ≤ (W 1 y).toReal := ENNReal.toReal_nonneg
          rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
            · dsimp only [a, q]; linarith
        have hq_pos : 0 < q := by linarith
        have hdiv : a / q ≤ 2 := (div_le_iff₀ hq_pos).mpr (by linarith)
        have hlog : Real.logb 2 (a / q) ≤ 1 := by
          rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          exact Real.logb_le_logb_of_le (by norm_num) (div_pos ha_pos hq_pos) hdiv
        change (1 / 2 : ℝ) * a * Real.logb 2 (a / q) ≤ (1 / 2 : ℝ) * a
        nlinarith
    have hsum1 : (∑ y : Y, ∑ x : ZMod 2, (1 / 2 : ℝ) * (W x y).toReal) = 1 := by
      rw [Finset.sum_comm, sum_zmod2_eq, ← Finset.mul_sum, ← Finset.mul_sum,
        Cslib.Probability.PMF.sum_toReal (W 0), Cslib.Probability.PMF.sum_toReal (W 1)]
      norm_num
    linarith

/-- The binary erasure channel $\mathrm{BEC}(\varepsilon)$ with erasure probability
$\varepsilon \in [0, 1]$ on output alphabet `Option (ZMod 2)` (`none` denotes erasure)
(Section 2, `paper.md:34–35`). -/
def becChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : BDMC (Option (ZMod 2)) :=
  fun x ↦ PMF.ofFintype
    (fun y ↦
      match y with
      | none => ENNReal.ofReal ε
      | some z => if z = x then ENNReal.ofReal (1 - ε) else 0)
    (by
      rw [Fintype.sum_option, sum_zmod2_eq]
      rcases zmod2_eq_zero_or_one x with rfl | rfl
      · simp only [↓reduceIte, one_ne_zero, add_zero]
        rw [← ENNReal.ofReal_add hε0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
      · simp only [zero_ne_one, ↓reduceIte, zero_add]
        rw [← ENNReal.ofReal_add hε0 (by linarith), add_sub_cancel, ENNReal.ofReal_one])

/-- Transition probability formula for `becChannel ε`. -/
theorem toReal_becChannel_apply {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : ZMod 2)
    (y : Option (ZMod 2)) :
    (becChannel ε hε0 hε1 x y).toReal =
      match y with
      | none => ε
      | some z => if z = x then 1 - ε else 0 := by
  cases y with
  | none =>
    simp [becChannel, ENNReal.toReal_ofReal hε0]
  | some z =>
    by_cases h : z = x
    · simp [becChannel, h, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - ε)]
    · simp [becChannel, h]

/-- For $\mathrm{BEC}(\varepsilon)$, the Bhattacharyya parameter equals $\varepsilon$
(Section 2, `paper.md:34–35`). -/
theorem bec_bhattacharyya_eq {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    channelBhattacharyya (becChannel ε hε0 hε1) = ε := by
  rw [channelBhattacharyya_eq_sum, Fintype.sum_option, sum_zmod2_eq]
  simp only [toReal_becChannel_apply, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul,
    Real.sqrt_zero, add_zero, ← sq, Real.sqrt_sq hε0]

/-- For $\mathrm{BEC}(\varepsilon)$, the symmetric capacity satisfies
$I(\mathrm{BEC}(\varepsilon)) = 1 - \varepsilon = 1 - Z(\mathrm{BEC}(\varepsilon))$
(Section 2, `paper.md:34–35`). -/
theorem bec_capacity_eq {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    channelCapacity (becChannel ε hε0 hε1) = 1 - ε ∧
      channelCapacity (becChannel ε hε0 hε1) = 1 - channelBhattacharyya (becChannel ε hε0 hε1) := by
  have hcap : channelCapacity (becChannel ε hε0 hε1) = 1 - ε := by
    rw [channelCapacity, Fintype.sum_option, sum_zmod2_eq]
    simp only [sum_zmod2_eq, toReal_becChannel_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
      mul_zero, zero_mul, add_zero, zero_add]
    have hnone :
        (1 / 2 : ℝ) * ε * Real.logb 2 (ε / ((1 / 2 : ℝ) * ε + (1 / 2 : ℝ) * ε)) = 0 := by
      rcases hε0.eq_or_lt with rfl | hε_pos
      · simp
      · have hsum : (1 / 2 : ℝ) * ε + (1 / 2 : ℝ) * ε = ε := by ring
        rw [hsum, div_self hε_pos.ne', Real.logb_one, mul_zero]
    have hsome :
        (1 / 2 : ℝ) * (1 - ε) * Real.logb 2 ((1 - ε) / ((1 / 2 : ℝ) * (1 - ε))) =
          (1 / 2 : ℝ) * (1 - ε) := by
      rcases (sub_nonneg.mpr hε1).eq_or_lt with h1 | hpos
      · rw [← h1]; simp
      · have hdiv : (1 - ε) / ((1 / 2 : ℝ) * (1 - ε)) = 2 := by field_simp
        rw [hdiv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    rw [hnone, hsome]
    ring
  rw [hcap, bec_bhattacharyya_eq hε0 hε1]
  exact ⟨rfl, rfl⟩

/-- The binary symmetric channel $\mathrm{BSC}(p)$ on input and output alphabet `ZMod 2` with
crossover probability $p \in [0, 1]$. -/
def bscZMod2 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : BDMC (ZMod 2) :=
  fun x ↦ PMF.ofFintype
    (fun y ↦ if x = y then ENNReal.ofReal (1 - p) else ENNReal.ofReal p)
    (by
      rw [sum_zmod2_eq]
      rcases zmod2_eq_zero_or_one x with rfl | rfl
      · simp only [↓reduceIte, zero_ne_one]
        rw [← ENNReal.ofReal_add (by linarith) hp0, sub_add_cancel, ENNReal.ofReal_one]
      · simp only [one_ne_zero, ↓reduceIte]
        rw [← ENNReal.ofReal_add hp0 (by linarith), add_sub_cancel, ENNReal.ofReal_one])

/-- Transition probability formula for `bscZMod2 p`. -/
theorem toReal_bscZMod2_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : ZMod 2) :
    (bscZMod2 p hp0 hp1 x y).toReal = if x = y then 1 - p else p := by
  by_cases h : x = y
  · simp [bscZMod2, h, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]
  · simp [bscZMod2, h, ENNReal.toReal_ofReal hp0]

/-- Additive translation invariance of `bscZMod2 p`. -/
theorem toReal_bscZMod2_add (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a x y : ZMod 2) :
    (bscZMod2 p hp0 hp1 (x + a) (y + a)).toReal = (bscZMod2 p hp0 hp1 x y).toReal := by
  simp only [toReal_bscZMod2_apply, add_left_inj]

/-- Bhattacharyya parameter of $\mathrm{BSC}(p)$ equals $2\sqrt{p(1 - p)}$. -/
theorem channelBhattacharyya_bscZMod2 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    channelBhattacharyya (bscZMod2 p hp0 hp1) = 2 * Real.sqrt (p * (1 - p)) := by
  rw [channelBhattacharyya_eq_sum, sum_zmod2_eq]
  simp only [toReal_bscZMod2_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
  rw [mul_comm (1 - p) p]
  ring

/-! ### 2. One-step channel polarization transforms and Bhattacharyya inequalities -/

/-- Arıkan's one-step minus (upper) polarized channel
$W^- : \mathbb{F}_2 \to \mathrm{PMF}(Y \times Y)$:
$W^-(y_0, y_1 \mid u_0) = \frac{1}{2} \sum_{u_1} W(y_0 \mid u_0 + u_1) W(y_1 \mid u_1)$. -/
def polarMinusChannel {Y : Type*} (W : BDMC Y) : BDMC (Y × Y) :=
  fun u₀ ↦ (PMF.uniformOfFintype (ZMod 2)).bind fun u₁ ↦
    (W (u₀ + u₁)).bind fun y₀ ↦ (W u₁).map fun y₁ ↦ (y₀, y₁)

/-- Arıkan's one-step plus (lower) polarized channel
$W^+ : \mathbb{F}_2 \to \mathrm{PMF}((Y \times Y) \times \mathbb{F}_2)$:
$W^+((y_0, y_1), u_0 \mid u_1) = \frac{1}{2} W(y_0 \mid u_0 + u_1) W(y_1 \mid u_1)$. -/
def polarPlusChannel {Y : Type*} (W : BDMC Y) : BDMC ((Y × Y) × ZMod 2) :=
  fun u₁ ↦ (PMF.uniformOfFintype (ZMod 2)).bind fun u₀ ↦
    (W (u₀ + u₁)).bind fun y₀ ↦ (W u₁).map fun y₁ ↦ ((y₀, y₁), u₀)

/-- Real-valued transition probability formula for `polarMinusChannel W`. -/
theorem toReal_polarMinusChannel_apply {Y : Type*} (W : BDMC Y) (u₀ : ZMod 2) (y₀ y₁ : Y) :
    (polarMinusChannel W u₀ (y₀, y₁)).toReal =
      (1 / 2 : ℝ) * ((W u₀ y₀).toReal * (W 0 y₁).toReal +
        (W (u₀ + 1) y₀).toReal * (W 1 y₁).toReal) := by
  classical
  have hinner : ∀ u₁ : ZMod 2,
      ((W (u₀ + u₁)).bind fun a ↦ (W u₁).map fun b ↦ (a, b)) (y₀, y₁) =
        W (u₀ + u₁) y₀ * W u₁ y₁ := by
    intro u₁
    rw [PMF.bind_apply, tsum_eq_single y₀]
    · congr 1
      rw [PMF.map_apply, tsum_eq_single y₁]
      · simp
      · intro b hb
        simp [show (y₀, y₁) ≠ (y₀, b) from fun h ↦ hb (congrArg Prod.snd h).symm]
    · intro a ha
      have h0 : ((W u₁).map fun b ↦ (a, b)) (y₀, y₁) = 0 := by
        rw [PMF.map_apply]
        have hzero : ∀ b : Y, (y₀, y₁) ≠ (a, b) :=
          fun b h ↦ ha (congrArg Prod.fst h).symm
        simp [hzero]
      rw [h0, mul_zero]
  have h1 :
      polarMinusChannel W u₀ (y₀, y₁) =
        (2 : ℝ≥0∞)⁻¹ * (W u₀ y₀ * W 0 y₁ + W (u₀ + 1) y₀ * W 1 y₁) := by
    simp only [polarMinusChannel, PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card 2,
      Nat.cast_ofNat, tsum_fintype, sum_zmod2_eq, hinner, add_zero]
    rw [← mul_add]
  rw [h1, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, one_div]

/-- Real-valued transition probability formula for `polarPlusChannel W`. -/
theorem toReal_polarPlusChannel_apply {Y : Type*} (W : BDMC Y)
    (u₁ : ZMod 2) (y₀ y₁ : Y) (u₀ : ZMod 2) :
    (polarPlusChannel W u₁ ((y₀, y₁), u₀)).toReal =
      (1 / 2 : ℝ) * ((W (u₀ + u₁) y₀).toReal * (W u₁ y₁).toReal) := by
  classical
  have h1 :
      polarPlusChannel W u₁ ((y₀, y₁), u₀) =
        (2 : ℝ≥0∞)⁻¹ * (W (u₀ + u₁) y₀ * W u₁ y₁) := by
    rw [polarPlusChannel, PMF.bind_apply, tsum_eq_single u₀]
    · rw [PMF.uniformOfFintype_apply, ZMod.card 2, Nat.cast_ofNat]
      congr 1
      rw [PMF.bind_apply, tsum_eq_single y₀]
      · congr 1
        rw [PMF.map_apply, tsum_eq_single y₁]
        · simp
        · intro b hb
          simp [show ((y₀, y₁), u₀) ≠ ((y₀, b), u₀) from
            fun h ↦ hb (congrArg (fun p ↦ p.1.2) h).symm]
      · intro a ha
        have h0 : ((W u₁).map fun b ↦ ((a, b), u₀)) ((y₀, y₁), u₀) = 0 := by
          rw [PMF.map_apply]
          have hzero : ∀ b : Y, ((y₀, y₁), u₀) ≠ ((a, b), u₀) :=
            fun b h ↦ ha (congrArg (fun p ↦ p.1.1) h).symm
          simp [hzero]
        rw [h0, mul_zero]
    · intro u hu
      have h0 : ((W (u + u₁)).bind fun a ↦ (W u₁).map fun b ↦ ((a, b), u)) ((y₀, y₁), u₀) = 0 := by
        rw [PMF.bind_apply]
        have hzero : ∀ a : Y,
            W (u + u₁) a * ((W u₁).map fun b ↦ ((a, b), u)) ((y₀, y₁), u₀) = 0 := by
          intro a
          have hmap : ((W u₁).map fun b ↦ ((a, b), u)) ((y₀, y₁), u₀) = 0 := by
            rw [PMF.map_apply]
            have hz : ∀ b : Y, ((y₀, y₁), u₀) ≠ ((a, b), u) :=
              fun b h ↦ hu (congrArg Prod.snd h).symm
            simp [hz]
          rw [hmap, mul_zero]
        simp only [hzero, tsum_zero]
      rw [h0, mul_zero]
  rw [h1, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_mul, one_div]

/-- Exact one-step plus-channel Bhattacharyya identity:
$Z(W^+) = Z(W)^2$ for every finite-output B-DMC $W$ (Section 2.1, Equation (3), `paper.md:46`). -/
theorem channelBhattacharyya_polarPlusChannel {Y : Type*} [Finite Y] (W : BDMC Y) :
    channelBhattacharyya (polarPlusChannel W) = (channelBhattacharyya W) ^ 2 := by
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [channelBhattacharyya_eq_sum, channelBhattacharyya_eq_sum, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  have hinner : ∀ y₀ y₁ : Y,
      (∑ u₀ : ZMod 2,
          Real.sqrt ((polarPlusChannel W 0 ((y₀, y₁), u₀)).toReal *
            (polarPlusChannel W 1 ((y₀, y₁), u₀)).toReal)) =
        Real.sqrt ((W 0 y₀).toReal * (W 1 y₀).toReal) *
          Real.sqrt ((W 0 y₁).toReal * (W 1 y₁).toReal) := by
    intro y₀ y₁
    rw [sum_zmod2_eq]
    simp only [toReal_polarPlusChannel_apply, zero_add, add_zero,
      show (1 : ZMod 2) + 1 = 0 by decide]
    have hnn00 : 0 ≤ (W 0 y₀).toReal := ENNReal.toReal_nonneg
    have hnn10 : 0 ≤ (W 1 y₀).toReal := ENNReal.toReal_nonneg
    have hre1 :
        (1 / 2 : ℝ) * ((W 0 y₀).toReal * (W 0 y₁).toReal) *
            ((1 / 2 : ℝ) * ((W 1 y₀).toReal * (W 1 y₁).toReal)) =
          (1 / 2 : ℝ) ^ 2 * (((W 0 y₀).toReal * (W 1 y₀).toReal) *
            ((W 0 y₁).toReal * (W 1 y₁).toReal)) := by ring
    have hre2 :
        (1 / 2 : ℝ) * ((W 1 y₀).toReal * (W 0 y₁).toReal) *
            ((1 / 2 : ℝ) * ((W 0 y₀).toReal * (W 1 y₁).toReal)) =
          (1 / 2 : ℝ) ^ 2 * (((W 0 y₀).toReal * (W 1 y₀).toReal) *
            ((W 0 y₁).toReal * (W 1 y₁).toReal)) := by ring
    rw [hre1, hre2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num),
      Real.sqrt_mul (mul_nonneg hnn00 hnn10)]
    ring
  simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, sq]

private lemma sqrt_polarMinus_pointwise_le {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt ((a * c + b * d) * (b * c + a * d)) ≤
      Real.sqrt (a * b) * (c + d) + Real.sqrt (c * d) * (a + b) -
        2 * Real.sqrt (a * b) * Real.sqrt (c * d) := by
  set u := Real.sqrt a
  set v := Real.sqrt b
  set p := Real.sqrt c
  set q := Real.sqrt d
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have ha' : a = u ^ 2 := (Real.sq_sqrt ha).symm
  have hb' : b = v ^ 2 := (Real.sq_sqrt hb).symm
  have hc' : c = p ^ 2 := (Real.sq_sqrt hc).symm
  have hd' : d = q ^ 2 := (Real.sq_sqrt hd).symm
  have hab : Real.sqrt (a * b) = u * v := by rw [Real.sqrt_mul ha]
  have hcd : Real.sqrt (c * d) = p * q := by rw [Real.sqrt_mul hc]
  rw [hab, hcd, ha', hb', hc', hd']
  have hrhs_nn : 0 ≤ u * v * (p ^ 2 + q ^ 2) + p * q * (u ^ 2 + v ^ 2) - 2 * (u * v) * (p * q) := by
    have h1 : 0 ≤ u * v * (p - q) ^ 2 := mul_nonneg (mul_nonneg hu hv) (sq_nonneg _)
    have h2 : 0 ≤ p * q * (u ^ 2 + v ^ 2) := mul_nonneg (mul_nonneg hp hq) (by positivity)
    linarith
  rw [Real.sqrt_le_left hrhs_nn]
  have hdiff :
      (u * v * (p ^ 2 + q ^ 2) + p * q * (u ^ 2 + v ^ 2) - 2 * (u * v) * (p * q)) ^ 2 -
        (u ^ 2 * p ^ 2 + v ^ 2 * q ^ 2) * (v ^ 2 * p ^ 2 + u ^ 2 * q ^ 2) =
      2 * u * v * p * q * (u - v) ^ 2 * (p - q) ^ 2 := by ring
  have hpos : 0 ≤ 2 * u * v * p * q * (u - v) ^ 2 * (p - q) ^ 2 := by positivity
  linarith

private lemma polarMinus_rhs_sum_eq {Y : Type*} [Fintype Y] (W : BDMC Y) :
    (∑ y₀ : Y, ∑ y₁ : Y,
        (1 / 2 : ℝ) *
          (Real.sqrt ((W 0 y₀).toReal * (W 1 y₀).toReal) *
              ((W 0 y₁).toReal + (W 1 y₁).toReal) +
            Real.sqrt ((W 0 y₁).toReal * (W 1 y₁).toReal) *
              ((W 0 y₀).toReal + (W 1 y₀).toReal) -
            2 * Real.sqrt ((W 0 y₀).toReal * (W 1 y₀).toReal) *
              Real.sqrt ((W 0 y₁).toReal * (W 1 y₁).toReal))) =
      2 * channelBhattacharyya W - (channelBhattacharyya W) ^ 2 := by
  let f (y : Y) : ℝ := Real.sqrt ((W 0 y).toReal * (W 1 y).toReal)
  let g (y : Y) : ℝ := (W 0 y).toReal + (W 1 y).toReal
  have hf : ∑ y : Y, f y = channelBhattacharyya W := (channelBhattacharyya_eq_sum W).symm
  have hg : ∑ y : Y, g y = 2 := by
    simp only [g, Finset.sum_add_distrib, Cslib.Probability.PMF.sum_toReal (W 0),
      Cslib.Probability.PMF.sum_toReal (W 1)]
    norm_num
  have hstep :
      (∑ y₀ : Y, ∑ y₁ : Y, (1 / 2 : ℝ) * (f y₀ * g y₁ + f y₁ * g y₀ - 2 * f y₀ * f y₁)) =
        (1 / 2 : ℝ) *
          ((∑ y₀ : Y, f y₀) * (∑ y₁ : Y, g y₁) + (∑ y₁ : Y, f y₁) * (∑ y₀ : Y, g y₀) -
            2 * (∑ y₀ : Y, f y₀) * (∑ y₁ : Y, f y₁)) := by
    simp_rw [← Finset.mul_sum]
    congr 1
    have h1 : (∑ y₀ : Y, ∑ y₁ : Y, f y₀ * g y₁) = (∑ y₀ : Y, f y₀) * (∑ y₁ : Y, g y₁) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : (∑ y₀ : Y, ∑ y₁ : Y, f y₁ * g y₀) = (∑ y₁ : Y, f y₁) * (∑ y₀ : Y, g y₀) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h3 : (∑ y₀ : Y, ∑ y₁ : Y, 2 * f y₀ * f y₁) =
        2 * (∑ y₀ : Y, f y₀) * (∑ y₁ : Y, f y₁) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1, h2, h3]
  change (∑ y₀ : Y, ∑ y₁ : Y, (1 / 2 : ℝ) * (f y₀ * g y₁ + f y₁ * g y₀ - 2 * f y₀ * f y₁)) = _
  rw [hstep, hf, hg]
  ring

/-- One-step minus-channel Bhattacharyya upper bound for every finite-output B-DMC $W$:
$Z(W^-) \le 2 Z(W) - Z(W)^2$ (Section 2.1, Equation (3), `paper.md:45`). -/
theorem channelBhattacharyya_polarMinusChannel_le {Y : Type*} [Finite Y] (W : BDMC Y) :
    channelBhattacharyya (polarMinusChannel W) ≤
      2 * channelBhattacharyya W - (channelBhattacharyya W) ^ 2 := by
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [channelBhattacharyya_eq_sum, Fintype.sum_prod_type, ← polarMinus_rhs_sum_eq W]
  refine Finset.sum_le_sum fun y₀ _ ↦ Finset.sum_le_sum fun y₁ _ ↦ ?_
  simp only [toReal_polarMinusChannel_apply, zero_add, show (1 : ZMod 2) + 1 = 0 by decide]
  have hre :
      (1 / 2 : ℝ) * ((W 0 y₀).toReal * (W 0 y₁).toReal + (W 1 y₀).toReal * (W 1 y₁).toReal) *
          ((1 / 2 : ℝ) * ((W 1 y₀).toReal * (W 0 y₁).toReal +
            (W 0 y₀).toReal * (W 1 y₁).toReal)) =
        (1 / 2 : ℝ) ^ 2 *
          (((W 0 y₀).toReal * (W 0 y₁).toReal + (W 1 y₀).toReal * (W 1 y₁).toReal) *
            ((W 1 y₀).toReal * (W 0 y₁).toReal + (W 0 y₀).toReal * (W 1 y₁).toReal)) := by ring
  rw [hre, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  exact mul_le_mul_of_nonneg_left
    (sqrt_polarMinus_pointwise_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (by norm_num)

/-- Exact BEC equality for the one-step minus polarized channel:
$Z(\mathrm{BEC}(\varepsilon)^-) = 2\varepsilon - \varepsilon^2$ (Section 2.1, Equation (3)). -/
theorem channelBhattacharyya_polarMinusChannel_bec {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    channelBhattacharyya (polarMinusChannel (becChannel ε hε0 hε1)) = 2 * ε - ε ^ 2 := by
  have h1m : 0 ≤ 1 - ε := by linarith
  rw [channelBhattacharyya_eq_sum, Fintype.sum_prod_type]
  have hpair : ∀ y₀ y₁ : Option (ZMod 2),
      Real.sqrt ((polarMinusChannel (becChannel ε hε0 hε1) 0 (y₀, y₁)).toReal *
          (polarMinusChannel (becChannel ε hε0 hε1) 1 (y₀, y₁)).toReal) =
        (1 / 2 : ℝ) *
          (Real.sqrt ((becChannel ε hε0 hε1 0 y₀).toReal * (becChannel ε hε0 hε1 1 y₀).toReal) *
              ((becChannel ε hε0 hε1 0 y₁).toReal + (becChannel ε hε0 hε1 1 y₁).toReal) +
            Real.sqrt ((becChannel ε hε0 hε1 0 y₁).toReal * (becChannel ε hε0 hε1 1 y₁).toReal) *
              ((becChannel ε hε0 hε1 0 y₀).toReal + (becChannel ε hε0 hε1 1 y₀).toReal) -
            2 * Real.sqrt ((becChannel ε hε0 hε1 0 y₀).toReal *
                (becChannel ε hε0 hε1 1 y₀).toReal) *
              Real.sqrt ((becChannel ε hε0 hε1 0 y₁).toReal *
                (becChannel ε hε0 hε1 1 y₁).toReal)) := by
    intro y₀ y₁
    cases y₀ with
    | none =>
      cases y₁ with
      | none =>
        simp only [toReal_polarMinusChannel_apply, toReal_becChannel_apply, zero_add,
          show (1 : ZMod 2) + 1 = 0 by decide]
        rw [show Real.sqrt (ε * ε) = ε by rw [← sq, Real.sqrt_sq hε0],
          show (1 / 2 : ℝ) * (ε * ε + ε * ε) * ((1 / 2 : ℝ) * (ε * ε + ε * ε)) = (ε ^ 2) ^ 2 by
            ring, Real.sqrt_sq (sq_nonneg ε)]
        ring
      | some b =>
        rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
        · simp only [toReal_polarMinusChannel_apply, toReal_becChannel_apply, zero_add,
            show (1 : ZMod 2) + 1 = 0 by decide, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
            zero_mul, add_zero, zero_add, Real.sqrt_zero]
          rw [show Real.sqrt (ε * ε) = ε by rw [← sq, Real.sqrt_sq hε0],
            show (1 / 2 : ℝ) * (ε * (1 - ε)) * ((1 / 2 : ℝ) * (ε * (1 - ε))) =
              ((1 / 2 : ℝ) * (ε * (1 - ε))) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
          ring
    | some a =>
      cases y₁ with
      | none =>
        rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        · simp only [toReal_polarMinusChannel_apply, toReal_becChannel_apply, zero_add,
            show (1 : ZMod 2) + 1 = 0 by decide, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
            zero_mul, add_zero, zero_add, Real.sqrt_zero]
          rw [show Real.sqrt (ε * ε) = ε by rw [← sq, Real.sqrt_sq hε0],
            show (1 / 2 : ℝ) * ((1 - ε) * ε) * ((1 / 2 : ℝ) * ((1 - ε) * ε)) =
              ((1 / 2 : ℝ) * ((1 - ε) * ε)) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
          ring
      | some b =>
        rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
          simp [toReal_polarMinusChannel_apply, toReal_becChannel_apply,
            show (1 : ZMod 2) + 1 = 0 by decide]
  simp_rw [hpair]
  rw [polarMinus_rhs_sum_eq (becChannel ε hε0 hε1), bec_bhattacharyya_eq hε0 hε1]

/-! ### 3. Recursive BEC Bhattacharyya computation (Equation (3)) and channel sorting -/

/-- Recursive evaluation of the $2^m$ polarized BEC Bhattacharyya parameters matching
Equation (3) (`paper.md:43–48`) and Algorithm 1 Step 3 (`paper.md:123`): at step $k \to 2k$,
the first half $0 \le i < k$ applies $z \mapsto 2z - z^2$ and the second half $k \le i < 2k$
applies $z \mapsto z^2$. -/
def becBhattacharyyaRec : (m : ℕ) → ℝ → Fin (2 ^ m) → ℝ
  | 0, ε, _ => ε
  | m + 1, ε, i =>
    if h : i.val < 2 ^ m then
      let z := becBhattacharyyaRec m ε ⟨i.val, h⟩
      2 * z - z ^ 2
    else
      let z := becBhattacharyyaRec m ε ⟨i.val - 2 ^ m, by
        have := i.isLt
        have := Nat.pow_succ 2 m
        omega⟩
      z ^ 2

/-- Base case $m = 0$ of `becBhattacharyyaRec`: $Z(W_1^{(1)}) = \varepsilon$. -/
@[simp]
theorem becBhattacharyyaRec_zero (ε : ℝ) (i : Fin (2 ^ 0)) :
    becBhattacharyyaRec 0 ε i = ε := (rfl)

/-- Upper-half recursion step of Equation (3): for $0 \le i < 2^m$,
$Z(W_{2^{m+1}}^{(i)}) = 2 Z(W_{2^m}^{(i)}) - Z(W_{2^m}^{(i)})^2$. -/
theorem becBhattacharyyaRec_succ_lt (m : ℕ) (ε : ℝ) (i : Fin (2 ^ (m + 1))) (h : i.val < 2 ^ m) :
    becBhattacharyyaRec (m + 1) ε i =
      2 * becBhattacharyyaRec m ε ⟨i.val, h⟩ - (becBhattacharyyaRec m ε ⟨i.val, h⟩) ^ 2 := by
  simp [becBhattacharyyaRec, h]

/-- Lower-half recursion step of Equation (3): for $2^m \le i < 2^{m+1}$,
$Z(W_{2^{m+1}}^{(i)}) = Z(W_{2^m}^{(i - 2^m)})^2$. -/
theorem becBhattacharyyaRec_succ_ge (m : ℕ) (ε : ℝ) (i : Fin (2 ^ (m + 1)))
    (h : ¬ i.val < 2 ^ m) :
    becBhattacharyyaRec (m + 1) ε i =
      (becBhattacharyyaRec m ε ⟨i.val - 2 ^ m, by
        have := i.isLt; have := Nat.pow_succ 2 m; omega⟩) ^ 2 := by
  simp [becBhattacharyyaRec, h]

/-- Every recursively computed BEC Bhattacharyya parameter lies in $[0, 1]$ whenever
$\varepsilon \in [0, 1]$. -/
theorem becBhattacharyyaRec_mem_Icc (m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (i : Fin (2 ^ m)) :
    0 ≤ becBhattacharyyaRec m ε i ∧ becBhattacharyyaRec m ε i ≤ 1 := by
  induction m with
  | zero => exact ⟨hε0, hε1⟩
  | succ m ih =>
    by_cases h : i.val < 2 ^ m
    · rw [becBhattacharyyaRec_succ_lt m ε i h]
      obtain ⟨hz0, hz1⟩ := ih ⟨i.val, h⟩
      constructor <;> nlinarith
    · rw [becBhattacharyyaRec_succ_ge m ε i h]
      obtain ⟨hz0, hz1⟩ := ih ⟨i.val - 2 ^ m, by
        have := i.isLt; have := Nat.pow_succ 2 m; omega⟩
      constructor <;> nlinarith

/-- One-step BEC Bhattacharyya polynomial map: $x \mapsto 2x - x^2$ for `false` (minus branch)
and $x \mapsto x^2$ for `true` (plus branch). -/
def polarBecStep (b : Bool) (x : ℝ) : ℝ :=
  if b then x ^ 2 else 2 * x - x ^ 2

/-- Iterated BEC Bhattacharyya polynomial along a polarization path `α : List Bool`. -/
def polarBecPoly : List Bool → ℝ → ℝ
  | [], x => x
  | b :: α, x => polarBecPoly α (polarBecStep b x)

private lemma polarBecPoly_append (α γ : List Bool) (x : ℝ) :
    polarBecPoly (α ++ γ) x = polarBecPoly γ (polarBecPoly α x) := by
  induction α generalizing x with
  | nil => rfl
  | cons b α ih => exact ih (polarBecStep b x)

/-- MSB-first length-$m$ binary path representation of an index `i : Fin (2 ^ m)`. -/
def polarFinToPath (m : ℕ) (i : Fin (2 ^ m)) : List Bool :=
  List.ofFn fun k : Fin m ↦ i.val.testBit (m - 1 - k.val)

private lemma polarFinToPath_succ_lt (m : ℕ) (i : Fin (2 ^ (m + 1))) (h : i.val < 2 ^ m) :
    polarFinToPath (m + 1) i = false :: polarFinToPath m ⟨i.val, h⟩ := by
  apply List.ext_getElem
  · simp [polarFinToPath]
  · intro k hk1 hk2
    cases k with
    | zero =>
      simp only [polarFinToPath, List.getElem_ofFn, List.getElem_cons_zero, Nat.add_sub_cancel,
        Nat.sub_zero]
      exact Nat.testBit_lt_two_pow h
    | succ k =>
      simp only [polarFinToPath, List.getElem_ofFn, List.getElem_cons_succ]
      congr 1
      omega

private lemma polarFinToPath_succ_ge (m : ℕ) (i : Fin (2 ^ (m + 1))) (h : ¬ i.val < 2 ^ m) :
    polarFinToPath (m + 1) i =
      true :: polarFinToPath m ⟨i.val - 2 ^ m, by
        have := i.isLt; have := Nat.pow_succ 2 m; omega⟩ := by
  have hi_ge : 2 ^ m ≤ i.val := Nat.le_of_not_lt h
  have hi_lt : i.val - 2 ^ m < 2 ^ m := by
    have := i.isLt; have := Nat.pow_succ 2 m; omega
  have hsplit : i.val = (i.val - 2 ^ m) + 2 ^ m := by omega
  apply List.ext_getElem
  · simp [polarFinToPath]
  · intro k hk1 hk2
    cases k with
    | zero =>
      simp only [polarFinToPath, List.getElem_ofFn, List.getElem_cons_zero, Nat.add_sub_cancel,
        Nat.sub_zero]
      have hdiv : i.val / 2 ^ m = 1 := by
        rw [hsplit, Nat.add_div_right _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hi_lt]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      rfl
    | succ k =>
      simp only [polarFinToPath, List.getElem_ofFn, List.getElem_cons_succ]
      have hk_lt : m - 1 - k < m := by
        simp only [List.length_cons, polarFinToPath, List.length_ofFn] at hk2
        omega
      have hsub : m + 1 - 1 - (k + 1) = m - 1 - k := by omega
      rw [hsub]
      set d := m - 1 - k
      have hpow : 2 ^ m = 2 ^ d * 2 ^ (m - d) := by
        rw [← pow_add]; congr 1; omega
      have hdiv : i.val / 2 ^ d = (i.val - 2 ^ m) / 2 ^ d + 2 ^ (m - d) := by
        have heq : i.val = (i.val - 2 ^ m) + 2 ^ d * 2 ^ (m - d) :=
          hsplit.trans (congrArg (fun x ↦ (i.val - 2 ^ m) + x) hpow)
        conv_lhs => rw [heq]
        exact Nat.add_mul_div_left (i.val - 2 ^ m) (2 ^ (m - d)) (Nat.two_pow_pos d)
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]
      have heven : 2 ∣ 2 ^ (m - d) := dvd_pow_self 2 (by omega)
      rcases heven with ⟨q, hq⟩
      have hmod : ((i.val - 2 ^ m) / 2 ^ d + 2 ^ (m - d)) % 2 = ((i.val - 2 ^ m) / 2 ^ d) % 2 := by
        rw [hq]; omega
      rw [Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two, hmod]

/-- Exact identification of Equation (3)'s recursion `becBhattacharyyaRec` with the iterated BEC
polarization polynomial `polarBecPoly` along the reversed binary path
`(polarFinToPath m i).reverse`. -/
theorem becBhattacharyyaRec_eq_polarBecPoly_reverse (m : ℕ) (ε : ℝ) (i : Fin (2 ^ m)) :
    becBhattacharyyaRec m ε i = polarBecPoly (polarFinToPath m i).reverse ε := by
  induction m with
  | zero =>
    have hpath : polarFinToPath 0 i = [] := by simp [polarFinToPath]
    simp [hpath, polarBecPoly]
  | succ m ih =>
    by_cases h : i.val < 2 ^ m
    · rw [becBhattacharyyaRec_succ_lt m ε i h, polarFinToPath_succ_lt m i h,
        List.reverse_cons, polarBecPoly_append, ← ih ⟨i.val, h⟩]
      rfl
    · rw [becBhattacharyyaRec_succ_ge m ε i h, polarFinToPath_succ_ge m i h,
        List.reverse_cons, polarBecPoly_append,
        ← ih ⟨i.val - 2 ^ m, by have := i.isLt; have := Nat.pow_succ 2 m; omega⟩]
      rfl

/-- Concrete witness documenting the bit-reversal indexing difference between Equation (3) and the
natural-order polar path at $m = 2$, $i = 1$ (1-based index $2$), $\varepsilon = 1/2$:
Equation (3) yields $7/16$, whereas the natural-order path `[false, true]` yields $9/16$. -/
theorem becBhattacharyyaRec_vs_natural_path_witness :
    becBhattacharyyaRec 2 (1 / 2 : ℝ) ⟨1, by decide⟩ = 7 / 16 ∧
      polarBecPoly (polarFinToPath 2 ⟨1, by decide⟩) (1 / 2 : ℝ) = 9 / 16 ∧
      becBhattacharyyaRec 2 (1 / 2 : ℝ) ⟨1, by decide⟩ ≠
        polarBecPoly (polarFinToPath 2 ⟨1, by decide⟩) (1 / 2 : ℝ) := by
  have hrec : becBhattacharyyaRec 2 (1 / 2 : ℝ) ⟨1, by decide⟩ = 7 / 16 := by
    rw [becBhattacharyyaRec_succ_lt 1 (1 / 2) ⟨1, by decide⟩ (by decide),
      becBhattacharyyaRec_succ_ge 0 (1 / 2) ⟨1, by decide⟩ (by decide),
      becBhattacharyyaRec_zero]
    norm_num
  have hnat : polarBecPoly (polarFinToPath 2 ⟨1, by decide⟩) (1 / 2 : ℝ) = 9 / 16 := by
    have hp : polarFinToPath 2 ⟨1, by decide⟩ = [false, true] := by decide
    rw [hp]
    simp only [polarBecPoly, polarBecStep, Bool.false_eq_true, ↓reduceIte]
    norm_num
  refine ⟨hrec, hnat, ?_⟩
  rw [hrec, hnat]
  norm_num

/-- Channel-sorting permutation $\pi_n$ ordering bit-channel indices in non-decreasing order of
their Bhattacharyya parameters `Z` (Section 2.1 Step 3, `paper.md:49`). -/
def bhattacharyyaSortPerm {n : ℕ} (Z : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort Z

/-- Monotonicity of `bhattacharyyaSortPerm`: $Z(\pi_n(j)) \le Z(\pi_n(\ell))$ whenever
$j \le \ell$ (Section 2.1 Step 3, `paper.md:49`). -/
theorem bhattacharyyaSortPerm_monotone {n : ℕ} (Z : Fin n → ℝ) :
    Monotone (Z ∘ bhattacharyyaSortPerm Z) :=
  Tuple.monotone_sort Z

/-- The $k$-element information set $\mathcal{A}$ formed from the $k$ leftmost indices of the
sorting permutation $\pi_n$ (Section 2.1 Step 4, `paper.md:50`). -/
def bhattacharyyaInfoSet {n : ℕ} (Z : Fin n → ℝ) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ((bhattacharyyaSortPerm Z).symm i).val < k

/-- The $(n - k)$-element frozen set $\mathcal{A}^c$, the complement of `bhattacharyyaInfoSet Z k`
(Section 2.1 Step 4, `paper.md:50`). -/
def bhattacharyyaFrozenSet {n : ℕ} (Z : Fin n → ℝ) (k : ℕ) : Finset (Fin n) :=
  (bhattacharyyaInfoSet Z k)ᶜ

/-- Membership in `bhattacharyyaFrozenSet Z k` is exact non-membership in
`bhattacharyyaInfoSet Z k`. -/
theorem mem_bhattacharyyaFrozenSet {n : ℕ} (Z : Fin n → ℝ) (k : ℕ) {j : Fin n} :
    j ∈ bhattacharyyaFrozenSet Z k ↔ j ∉ bhattacharyyaInfoSet Z k :=
  Finset.mem_compl

/-- Cardinality of `bhattacharyyaInfoSet Z k` equals `k` whenever $k \le n$. -/
theorem card_bhattacharyyaInfoSet {n : ℕ} (Z : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    (bhattacharyyaInfoSet Z k).card = k := by
  have heq : bhattacharyyaInfoSet Z k =
      (Finset.univ : Finset (Fin k)).image
        (fun j : Fin k ↦ bhattacharyyaSortPerm Z ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) := by
    ext i
    simp only [bhattacharyyaInfoSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · intro hi
      refine ⟨⟨((bhattacharyyaSortPerm Z).symm i).val, hi⟩, ?_⟩
      simp
    · rintro ⟨j, rfl⟩
      simp [j.isLt]
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have h1 := (bhattacharyyaSortPerm Z).injective hab
    exact Fin.ext (by simpa using congrArg Fin.val h1)

/-- Cardinality of `bhattacharyyaFrozenSet Z k` equals `n - k` whenever $k \le n$. -/
theorem card_bhattacharyyaFrozenSet {n : ℕ} (Z : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    (bhattacharyyaFrozenSet Z k).card = n - k := by
  rw [bhattacharyyaFrozenSet, Finset.card_compl, Fintype.card_fin,
    card_bhattacharyyaInfoSet Z hk]

/-- Optimality of `bhattacharyyaInfoSet Z k`: every chosen information index has Bhattacharyya
parameter at most every frozen index (Section 2.1 Steps 3–4, `paper.md:49–50`). -/
theorem bhattacharyyaInfoSet_le_frozen {n : ℕ} (Z : Fin n → ℝ) (k : ℕ)
    {i j : Fin n} (hi : i ∈ bhattacharyyaInfoSet Z k) (hj : j ∈ bhattacharyyaFrozenSet Z k) :
    Z i ≤ Z j := by
  simp only [bhattacharyyaInfoSet, bhattacharyyaFrozenSet, Finset.mem_compl,
    Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi hj
  have hle : (bhattacharyyaSortPerm Z).symm i ≤ (bhattacharyyaSortPerm Z).symm j :=
    Fin.le_iff_val_le_val.mpr (lt_of_lt_of_le hi hj).le
  have hm := bhattacharyyaSortPerm_monotone Z hle
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hm

end Papers.arxiv_2212_13421
