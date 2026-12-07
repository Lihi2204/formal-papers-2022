module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pagdame Tiebekabe, Serge Adonsou, "On
   Pillai's problem involving two linear recurrent sequences : Padovan and Fibonacci",
   arXiv:2207.11331, https://arxiv.org/abs/2207.11331v2, DOI:
   https://doi.org/10.26637/mjm1003/003. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11331.PadovanFibonacci
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

import Papers.arxiv_2207_11331.TranscendentalTools
import Mathlib.Tactic

/-!
# Certified 448-Bit Logarithm Enclosures and Legendre Convergent Identification

This module constructs certified 448-bit fixed-point enclosures for $\log 2$, $\log 3$, $\log 5$,
$\log \delta$, $\log \alpha$, and $\log(\sqrt{5} a)$ via balanced binary-tree evaluation of the
hyperbolic arctangent series, and identifies the 118th continued-fraction convergent
`convP1 / convQ1` of $\tau = \log \delta / \log \alpha$ using Legendre's criterion, for Pagdame
Tiebekabe and Serge Adonsou, *On Pillai's problem involving two linear recurrent sequences : Padovan
and Fibonacci* (`arXiv:2207.11331v2`), all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_11331.scale448`, `Papers.arxiv_2207_11331.scale240`,
  `Papers.arxiv_2207_11331.scaleShift`: binary fixed-point scales ($2^{448}$, $2^{240}$,
  $2^{208}$).
* `Papers.arxiv_2207_11331.scaledRatio`, `Papers.arxiv_2207_11331.scaledRatio_sound`,
  `Papers.arxiv_2207_11331.logRatioLo`, `Papers.arxiv_2207_11331.logRatioHi`,
  `Papers.arxiv_2207_11331.logRatioBounds_sound`: certified fixed-point ratio and balanced
  binary-tree logarithm evaluators.
* `Papers.arxiv_2207_11331.convP1`, `Papers.arxiv_2207_11331.convQ1`,
  `Papers.arxiv_2207_11331.tau_convergent_eq`, `Papers.arxiv_2207_11331.tau_distInt_bound`:
  the 118th convergent of $\tau = \log \delta / \log \alpha$ with $q_1 > 6 \cdot 7 \cdot 10^{47}$
  and distance bound $7 \cdot 10^{47} \|\tau q_1\| < 10^{-10}$.
* `Papers.arxiv_2207_11331.log23_bounds_lit`, `Papers.arxiv_2207_11331.logDelta_bounds_lit`,
  `Papers.arxiv_2207_11331.logAlpha_bounds_lit`, `Papers.arxiv_2207_11331.logGamma_bounds_lit`,
  `Papers.arxiv_2207_11331.base240_bounds_lit`, `Papers.arxiv_2207_11331.u2_v0_grid_bounds`:
  precomputed integer-literal enclosures ready for downstream Baker–Davenport verification.

## Source correspondence

* `main.tex`, Section 3.2 (lines 473–523): continued-fraction
  convergent verification $q > 6 M$ and $\|\tau q\|$ control for $\tau = \log \delta / \log \alpha$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_11331

local notation "δR" => Real.goldenRatio
local notation "αP" => padovanAlpha
local notation "cA" => padovanCoeffA

/-! ## 1. Binary Fixed-Point Scales and Balanced-Tree Logarithm Enclosures -/

/-- Binary fixed-point scale $2^{448}$ used for 134-digit logarithm enclosures. -/
@[expose]
def scale448 : ℕ := (2 ^ 224) ^ 2

/-- Binary fixed-point scale $2^{240}$ used for shift corrections in Baker–Davenport reduction. -/
@[expose]
def scale240 : ℕ := (2 ^ 120) ^ 2

/-- Binary shift factor $2^{208}$ satisfying `scaleShift * scale240 = scale448`. -/
@[expose]
def scaleShift : ℕ := (2 ^ 104) ^ 2

/-- The fixed-point scale `scale448` is strictly positive. -/
theorem scale448_pos : 0 < scale448 := by unfold scale448; positivity

/-- The fixed-point scale `scale240` is strictly positive. -/
theorem scale240_pos : 0 < scale240 := by unfold scale240; positivity

/-- The shift factor `scaleShift` is strictly positive. -/
theorem scaleShift_pos : 0 < scaleShift := by unfold scaleShift; positivity

/-- Exact scaling relation `scaleShift * scale240 = scale448`. -/
theorem scaleShift_mul_scale240 : scaleShift * scale240 = scale448 := by decide

/-- Floor division on `ℕ` lower-bounds real division. -/
theorem natCast_div_le (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))]
    exact_mod_cast Nat.div_mul_le_self a b

/-- Floor division plus one on `ℕ` strictly upper-bounds real division for `0 < b`. -/
theorem div_lt_natCast_div_add_one {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) < ((a / b + 1 : ℕ) : ℝ) := by
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast (by nlinarith [Nat.div_add_mod a b, Nat.mod_lt a hb] : a < (a / b + 1) * b)

/-- Interval division enclosure `numLo / B ≤ num / B ≤ numHi / B + 1`. -/
theorem div_interval_bounds {numLo numHi B : ℕ} {num : ℝ} (hB : 0 < B)
    (hlo : (numLo : ℝ) ≤ num) (hhi : num ≤ (numHi : ℝ)) :
    ((numLo / B : ℕ) : ℝ) ≤ num / B ∧ num / B ≤ ((numHi / B + 1 : ℕ) : ℝ) :=
  ⟨(natCast_div_le _ _).trans (div_le_div_of_nonneg_right hlo (Nat.cast_nonneg B)),
    (div_le_div_of_nonneg_right hhi (Nat.cast_nonneg B)).trans (div_lt_natCast_div_add_one hB).le⟩

/-- Certified fixed-point ratio enclosure for `M * (num / den)`. -/
@[expose]
def scaledRatio (M num_lo num_hi den_lo den_hi : ℕ) : ℕ × ℕ :=
  ((num_lo * M) / den_hi, (num_hi * M) / den_lo + 1)

/-- Soundness of `scaledRatio`: encloses `M * (num / den)` for nonnegative `num` and positive
`den`. -/
theorem scaledRatio_sound {M num_lo num_hi den_lo den_hi : ℕ} {num den : ℝ}
    (hden_pos : 0 < den_lo) (hnum_nn : 0 ≤ num) (hnum_lo : (num_lo : ℝ) ≤ num)
    (hnum_hi : num ≤ (num_hi : ℝ)) (hden_lo : (den_lo : ℝ) ≤ den) (hden_hi : den ≤ (den_hi : ℝ)) :
    ((scaledRatio M num_lo num_hi den_lo den_hi).1 : ℝ) ≤ (M : ℝ) * (num / den) ∧
      (M : ℝ) * (num / den) ≤ ((scaledRatio M num_lo num_hi den_lo den_hi).2 : ℝ) := by
  have hdenR : 0 < den := (Nat.cast_pos.mpr hden_pos).trans_le hden_lo
  have hden_hiR := hdenR.trans_le hden_hi; have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  simp only [scaledRatio]; constructor
  · refine (natCast_div_le _ _).trans ?_; rw [Nat.cast_mul, mul_div_assoc', mul_comm (M : ℝ) num]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum_lo hM) hden_hiR.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hnum_nn hM) hdenR hden_hi)
  · refine le_trans ?_ (div_lt_natCast_div_add_one hden_pos).le
    rw [Nat.cast_mul, mul_div_assoc', mul_comm (M : ℝ) num]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum_hi hM) hdenR.le).trans
      (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hden_pos) hden_lo)

/-- Lower bound on `S * u ^ (2 ^ d)` by repeated squaring (expression depth `d`). -/
@[expose]
def sqPowLo (S u : ℕ) : ℕ → ℕ
  | 0 => u
  | d + 1 => let p := sqPowLo S u d; (p * p) / S

/-- Upper bound on `S * u ^ (2 ^ d)` by repeated squaring (expression depth `d`). -/
@[expose]
def sqPowHi (S u : ℕ) : ℕ → ℕ
  | 0 => u
  | d + 1 => let p := sqPowHi S u d; (p * p) / S + 1

/-- Balanced binary-tree lower bound on `S * ∑_{j=0}^{2^d - 1} u^j / (2*(a+j) + 1)`. -/
@[expose]
def atanhTreeLo (S u : ℕ) : ℕ → ℕ → ℕ
  | 0, a => S / (2 * a + 1)
  | d + 1, a =>
    atanhTreeLo S u d a + (sqPowLo S u d * atanhTreeLo S u d (a + 2 ^ d)) / S

/-- Balanced binary-tree upper bound on `S * ∑_{j=0}^{2^d - 1} u^j / (2*(a+j) + 1)`. -/
@[expose]
def atanhTreeHi (S u : ℕ) : ℕ → ℕ → ℕ
  | 0, a => S / (2 * a + 1) + 1
  | d + 1, a =>
    atanhTreeHi S u d a + (sqPowHi S u d * atanhTreeHi S u d (a + 2 ^ d)) / S + 1

/-- Certified lower bound on `S * log ((1 + w) / (1 - w))` using `2 ^ d` terms. -/
@[expose]
def logRatioLo (S w_lo d : ℕ) : ℕ :=
  let u := (w_lo * w_lo) / S
  (2 * w_lo * atanhTreeLo S u d 0) / S

/-- Certified upper bound on `S * log ((1 + w) / (1 - w))` using `2 ^ d` terms plus tail bound. -/
@[expose]
def logRatioHi (S w_hi d : ℕ) : ℕ :=
  let u := (w_hi * w_hi) / S + 1
  let rem := (sqPowHi S u d * S) / ((2 * 2 ^ d + 1) * (S - u)) + 1
  (2 * w_hi * (atanhTreeHi S u d 0 + rem)) / S + 1

private lemma sqPowLo_sound {S u_lo : ℕ} (hS : 0 < S) {u : ℝ} (hu0 : 0 ≤ u)
    (hu : (u_lo : ℝ) ≤ (S : ℝ) * u) :
    ∀ d : ℕ, (sqPowLo S u_lo d : ℝ) ≤ (S : ℝ) * u ^ (2 ^ d) := by
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  intro d; induction d with
  | zero => simpa [sqPowLo] using hu
  | succ d ih =>
    simp only [sqPowLo]; refine (natCast_div_le _ _).trans ?_
    rw [Nat.cast_mul, div_le_iff₀ hSR, pow_succ, pow_mul, sq]
    have hmul := mul_le_mul ih ih (Nat.cast_nonneg _) (by positivity)
    linarith [show (S : ℝ) * u ^ (2 ^ d) * ((S : ℝ) * u ^ (2 ^ d)) =
      (S : ℝ) * (u ^ (2 ^ d) * u ^ (2 ^ d)) * S by ring]

private lemma sqPowHi_sound {S u_hi : ℕ} (hS : 0 < S) {u : ℝ} (hu0 : 0 ≤ u)
    (hu : (S : ℝ) * u ≤ (u_hi : ℝ)) :
    ∀ d : ℕ, (S : ℝ) * u ^ (2 ^ d) ≤ (sqPowHi S u_hi d : ℝ) := by
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  intro d; induction d with
  | zero => simpa [sqPowHi] using hu
  | succ d ih =>
    simp only [sqPowHi]; refine le_trans ?_ (div_lt_natCast_div_add_one hS).le
    rw [Nat.cast_mul, le_div_iff₀ hSR, pow_succ, pow_mul, sq]
    have hmul := mul_le_mul ih ih (by positivity) (Nat.cast_nonneg _)
    linarith [show (S : ℝ) * (u ^ (2 ^ d) * u ^ (2 ^ d)) * S =
      (S : ℝ) * u ^ (2 ^ d) * ((S : ℝ) * u ^ (2 ^ d)) by ring]

private lemma atanhTreeLo_sound {S u_lo : ℕ} (hS : 0 < S) {u : ℝ} (hu0 : 0 ≤ u)
    (hu : (u_lo : ℝ) ≤ (S : ℝ) * u) :
    ∀ d a : ℕ, (atanhTreeLo S u_lo d a : ℝ) ≤
      (S : ℝ) * ∑ j ∈ Finset.range (2 ^ d), u ^ j / (2 * ((a + j : ℕ) : ℝ) + 1) := by
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  intro d; induction d with
  | zero =>
    intro a; simp only [atanhTreeLo, pow_zero, Finset.range_one, Finset.sum_singleton,
      add_zero, mul_one_div]
    simpa using natCast_div_le S (2 * a + 1)
  | succ d ih =>
    intro a; simp only [atanhTreeLo]; rw [Nat.cast_add]
    have hL := ih a; have hR := ih (a + 2 ^ d); have hP := sqPowLo_sound hS hu0 hu d
    have hprod : (((sqPowLo S u_lo d * atanhTreeLo S u_lo d (a + 2 ^ d)) / S : ℕ) : ℝ) ≤
        (S : ℝ) * (u ^ (2 ^ d) *
          ∑ j ∈ Finset.range (2 ^ d), u ^ j / (2 * ((a + 2 ^ d + j : ℕ) : ℝ) + 1)) := by
      refine (natCast_div_le _ _).trans ?_; rw [Nat.cast_mul, div_le_iff₀ hSR]
      have hmul := mul_le_mul hP hR (Nat.cast_nonneg _) (by positivity)
      linarith [show (S : ℝ) * u ^ (2 ^ d) * ((S : ℝ) *
        ∑ j ∈ Finset.range (2 ^ d), u ^ j / (2 * ((a + 2 ^ d + j : ℕ) : ℝ) + 1)) =
        (S : ℝ) * (u ^ (2 ^ d) *
          ∑ j ∈ Finset.range (2 ^ d), u ^ j / (2 * ((a + 2 ^ d + j : ℕ) : ℝ) + 1)) * S by ring]
    have hsplit : (∑ j ∈ Finset.range (2 ^ (d + 1)), u ^ j / (2 * ((a + j : ℕ) : ℝ) + 1)) =
        (∑ j ∈ Finset.range (2 ^ d), u ^ j / (2 * ((a + j : ℕ) : ℝ) + 1)) +
        u ^ (2 ^ d) * ∑ j ∈ Finset.range (2 ^ d), u ^ j / (2 * ((a + 2 ^ d + j : ℕ) : ℝ) + 1) := by
      rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [pow_succ]; ring, Finset.sum_range_add,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add, mul_div_assoc, add_assoc]
    rw [hsplit, mul_add]; linarith

private lemma atanhTreeHi_sound {S u_hi : ℕ} (hS : 0 < S) {u : ℝ} (hu0 : 0 ≤ u)
    (hu : (S : ℝ) * u ≤ (u_hi : ℝ)) :
    ∀ d a : ℕ, (S : ℝ) * ∑ j ∈ Finset.range (2 ^ d), u ^ j / (2 * ((a + j : ℕ) : ℝ) + 1) ≤
      (atanhTreeHi S u_hi d a : ℝ) := by
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  intro d; induction d with
  | zero =>
    intro a; simp only [atanhTreeHi, pow_zero, Finset.range_one, Finset.sum_singleton,
      add_zero, mul_one_div]
    have h := (div_lt_natCast_div_add_one (a := S) (b := 2 * a + 1) (by omega)).le
    simpa using h
  | succ d ih =>
    intro a; simp only [atanhTreeHi]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have hL := ih a; have hR := ih (a + 2 ^ d); have hP := sqPowHi_sound hS hu0 hu d
    have hprod : (S : ℝ) * (u ^ (2 ^ d) *
          ∑ j ∈ Finset.range (2 ^ d), u ^ j / (2 * ((a + 2 ^ d + j : ℕ) : ℝ) + 1)) ≤
        (((sqPowHi S u_hi d * atanhTreeHi S u_hi d (a + 2 ^ d)) / S + 1 : ℕ) : ℝ) := by
      refine le_trans ?_ (div_lt_natCast_div_add_one hS).le
      rw [Nat.cast_mul, le_div_iff₀ hSR]
      have hmul := mul_le_mul hP hR (by positivity) (Nat.cast_nonneg _)
      linarith [show (S : ℝ) * (u ^ (2 ^ d) *
        ∑ j ∈ Finset.range (2 ^ d), u ^ j / (2 * ((a + 2 ^ d + j : ℕ) : ℝ) + 1)) * S =
        (S : ℝ) * u ^ (2 ^ d) * ((S : ℝ) *
          ∑ j ∈ Finset.range (2 ^ d), u ^ j / (2 * ((a + 2 ^ d + j : ℕ) : ℝ) + 1)) by ring]
    have hsplit : (∑ j ∈ Finset.range (2 ^ (d + 1)), u ^ j / (2 * ((a + j : ℕ) : ℝ) + 1)) =
        (∑ j ∈ Finset.range (2 ^ d), u ^ j / (2 * ((a + j : ℕ) : ℝ) + 1)) +
        u ^ (2 ^ d) * ∑ j ∈ Finset.range (2 ^ d), u ^ j / (2 * ((a + 2 ^ d + j : ℕ) : ℝ) + 1) := by
      rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [pow_succ]; ring, Finset.sum_range_add,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add, mul_div_assoc, add_assoc]
    rw [hsplit, mul_add]; rw [Nat.cast_add, Nat.cast_one] at hprod; linarith

private lemma atanhTaylor_le_log {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (N : ℕ) :
    atanhTaylor w N ≤ Real.log ((1 + w) / (1 - w)) := by
  have h1w : 0 < 1 + w := by linarith
  have h1mw : 0 < 1 - w := by linarith
  let f : ℕ → ℝ := fun k ↦ 2 * (w ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
  have hf_sum : HasSum f (Real.log ((1 + w) / (1 - w))) := by
    rw [Real.log_div h1w.ne' h1mw.ne']
    refine (Real.hasSum_log_sub_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hw1⟩)).congr_fun ?_
    intro k; dsimp [f]; ring
  have hpart : (∑ j ∈ Finset.range N, f j) = atanhTaylor w N := by
    rw [atanhTaylor_def, Finset.mul_sum]
  have htail : HasSum (fun k : ℕ ↦ f (k + N)) (Real.log ((1 + w) / (1 - w)) - atanhTaylor w N) := by
    rw [← hpart]; refine (hasSum_nat_add_iff N).mpr ?_; rwa [sub_add_cancel]
  exact sub_nonneg.mp (htail.nonneg fun k ↦ by dsimp [f]; positivity)

/-- Soundness of the balanced-tree logarithm bounds `logRatioLo` and `logRatioHi`. -/
theorem logRatioBounds_sound {S w_lo w_hi d : ℕ} {w : ℝ} (hS : 0 < S) (hw0 : 0 ≤ w)
    (hw_lo : (w_lo : ℝ) ≤ (S : ℝ) * w) (hw_hi : (S : ℝ) * w ≤ (w_hi : ℝ))
    (hw_lt : (w_hi * w_hi) / S + 1 < S) :
    (logRatioLo S w_lo d : ℝ) ≤ (S : ℝ) * Real.log ((1 + w) / (1 - w)) ∧
      (S : ℝ) * Real.log ((1 + w) / (1 - w)) ≤ (logRatioHi S w_hi d : ℝ) := by
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hu_hi : (S : ℝ) * w ^ 2 ≤ (((w_hi * w_hi) / S + 1 : ℕ) : ℝ) := by
    refine le_trans ?_ (div_lt_natCast_div_add_one hS).le
    rw [Nat.cast_mul, le_div_iff₀ hSR]
    have hmul := mul_le_mul hw_hi hw_hi (by positivity) (Nat.cast_nonneg _)
    linarith [show (S : ℝ) * w ^ 2 * S = (S : ℝ) * w * ((S : ℝ) * w) by ring]
  have hu_lo : (((w_lo * w_lo) / S : ℕ) : ℝ) ≤ (S : ℝ) * w ^ 2 := by
    refine (natCast_div_le _ _).trans ?_; rw [Nat.cast_mul, div_le_iff₀ hSR]
    have hmul := mul_le_mul hw_lo hw_lo (Nat.cast_nonneg _) (by positivity)
    linarith [show (S : ℝ) * w * ((S : ℝ) * w) = (S : ℝ) * w ^ 2 * S by ring]
  have hw2_lt1 : w ^ 2 < 1 := by
    have h1 := hu_hi.trans_lt (Nat.cast_lt.mpr hw_lt); nlinarith
  have hw_lt1 : w < 1 := by nlinarith
  have hsum_eq : 2 * w * (∑ j ∈ Finset.range (2 ^ d), (w ^ 2) ^ j / (2 * ((0 + j : ℕ) : ℝ) + 1)) =
      atanhTaylor w (2 ^ d) := by
    rw [atanhTaylor_def, mul_assoc, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zero_add, ← pow_mul, pow_succ', mul_div_assoc]
  constructor
  · have hlo := atanhTreeLo_sound hS (sq_nonneg w) hu_lo d 0
    have hmul : ((2 * w_lo * atanhTreeLo S ((w_lo * w_lo) / S) d 0 : ℕ) : ℝ) ≤
        (S : ℝ) * Real.log ((1 + w) / (1 - w)) * (S : ℝ) := by
      push_cast
      have h1 := mul_le_mul (by linarith : 2 * (w_lo : ℝ) ≤ 2 * ((S : ℝ) * w)) hlo
        (Nat.cast_nonneg _) (by positivity)
      have h2 := atanhTaylor_le_log hw0 hw_lt1 (2 ^ d)
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hSR.le) hSR.le
      rw [← hsum_eq] at h3
      linarith [show 2 * ((S : ℝ) * w) * ((S : ℝ) *
        ∑ j ∈ Finset.range (2 ^ d), (w ^ 2) ^ j / (2 * ((0 + j : ℕ) : ℝ) + 1)) =
        (S : ℝ) * ((S : ℝ) * (2 * w *
          ∑ j ∈ Finset.range (2 ^ d), (w ^ 2) ^ j / (2 * ((0 + j : ℕ) : ℝ) + 1))) by ring,
        show (S : ℝ) * ((S : ℝ) * Real.log ((1 + w) / (1 - w))) =
          (S : ℝ) * Real.log ((1 + w) / (1 - w)) * (S : ℝ) by ring]
    exact (natCast_div_le _ _).trans ((div_le_iff₀ hSR).mpr hmul)
  · set u : ℕ := (w_hi * w_hi) / S + 1
    have hden_pos : 0 < (2 * 2 ^ d + 1) * (S - u) :=
      Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hw_lt)
    have h1mw2 : 0 < 1 - w ^ 2 := by linarith
    have hP := sqPowHi_sound hS (sq_nonneg w) hu_hi d
    have hrem : (S : ℝ) * ((w ^ 2) ^ (2 ^ d) / ((2 * ((2 ^ d : ℕ) : ℝ) + 1) * (1 - w ^ 2))) ≤
        (((sqPowHi S u d * S) / ((2 * 2 ^ d + 1) * (S - u)) + 1 : ℕ) : ℝ) := by
      refine le_trans ?_ (div_lt_natCast_div_add_one hden_pos).le
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hden_pos)]
      have hsub : ((S - u : ℕ) : ℝ) ≤ (S : ℝ) * (1 - w ^ 2) := by
        rw [Nat.cast_sub hw_lt.le]; linarith
      have hmul := mul_le_mul hP hsub (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      push_cast at hmul ⊢
      have hpos_d : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ d + 1 := by positivity
      have hmul2 := mul_le_mul_of_nonneg_right hmul hpos_d
      linarith [show (S : ℝ) * (w ^ 2) ^ (2 ^ d) * ((2 * (2 : ℝ) ^ d + 1) * ((S - u : ℕ) : ℝ)) =
          ((S : ℝ) * (w ^ 2) ^ (2 ^ d)) * ((S - u : ℕ) : ℝ) * (2 * (2 : ℝ) ^ d + 1) by ring,
        show (sqPowHi S u d : ℝ) * (S : ℝ) * ((2 * (2 : ℝ) ^ d + 1) * (1 - w ^ 2)) =
          (sqPowHi S u d : ℝ) * ((S : ℝ) * (1 - w ^ 2)) * (2 * (2 : ℝ) ^ d + 1) by ring]
    have hhi := atanhTreeHi_sound hS (sq_nonneg w) hu_hi d 0
    have hrem_log := (abs_le.mp (abs_log_one_add_div_one_sub_sub_atanhTaylor_le
      (abs_lt.mpr ⟨by linarith, hw_lt1⟩) (2 ^ d))).2
    rw [abs_of_nonneg hw0] at hrem_log
    have hlog_le : Real.log ((1 + w) / (1 - w)) ≤
        2 * w * ((∑ j ∈ Finset.range (2 ^ d), (w ^ 2) ^ j / (2 * ((0 + j : ℕ) : ℝ) + 1)) +
          (w ^ 2) ^ (2 ^ d) / ((2 * ((2 ^ d : ℕ) : ℝ) + 1) * (1 - w ^ 2))) := by
      rw [mul_add, hsum_eq]
      have htail : 2 * w * ((w ^ 2) ^ (2 ^ d) / ((2 * ((2 ^ d : ℕ) : ℝ) + 1) * (1 - w ^ 2))) =
          2 * w ^ (2 * 2 ^ d + 1) / ((2 * ((2 ^ d : ℕ) : ℝ) + 1) * (1 - w ^ 2)) := by
        rw [← pow_mul, pow_succ']; ring
      linarith
    have hmul : (S : ℝ) * Real.log ((1 + w) / (1 - w)) * (S : ℝ) ≤
        ((2 * w_hi * (atanhTreeHi S u d 0 +
          ((sqPowHi S u d * S) / ((2 * 2 ^ d + 1) * (S - u)) + 1)) : ℕ) : ℝ) := by
      push_cast
      have hsum_add : (S : ℝ) * ((∑ j ∈ Finset.range (2 ^ d),
          (w ^ 2) ^ j / (2 * ((0 + j : ℕ) : ℝ) + 1)) +
          (w ^ 2) ^ (2 ^ d) / ((2 * ((2 ^ d : ℕ) : ℝ) + 1) * (1 - w ^ 2))) ≤
          (atanhTreeHi S u d 0 : ℝ) +
            (((sqPowHi S u d * S) / ((2 * 2 ^ d + 1) * (S - u)) + 1 : ℕ) : ℝ) := by
        rw [mul_add]; linarith
      have h1 := mul_le_mul (by linarith : 2 * ((S : ℝ) * w) ≤ 2 * (w_hi : ℝ)) hsum_add
        (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le hSR.le) hSR.le
      rw [Nat.cast_add, Nat.cast_one] at h1
      linarith [show 2 * ((S : ℝ) * w) * ((S : ℝ) * ((∑ j ∈ Finset.range (2 ^ d),
          (w ^ 2) ^ j / (2 * ((0 + j : ℕ) : ℝ) + 1)) +
          (w ^ 2) ^ (2 ^ d) / ((2 * ((2 ^ d : ℕ) : ℝ) + 1) * (1 - w ^ 2)))) =
        (S : ℝ) * ((S : ℝ) * (2 * w * ((∑ j ∈ Finset.range (2 ^ d),
          (w ^ 2) ^ j / (2 * ((0 + j : ℕ) : ℝ) + 1)) +
          (w ^ 2) ^ (2 ^ d) / ((2 * ((2 ^ d : ℕ) : ℝ) + 1) * (1 - w ^ 2))))) by ring,
        show (S : ℝ) * ((S : ℝ) * Real.log ((1 + w) / (1 - w))) =
          (S : ℝ) * Real.log ((1 + w) / (1 - w)) * (S : ℝ) by ring]
    exact (le_div_iff₀ hSR).mpr hmul |>.trans (div_lt_natCast_div_add_one hS).le

/-! ## 2. Certified 448-Bit Enclosures for `log 2`, `log 3`, `log 5`, `log δ`, `log α`,
`log (√5 a)` -/

private def sqrt5Lo448 : ℕ :=
  ((((1625260796204204 * 10 ^ 30 + 955092019355181212834416376306) * 10 ^ 30 +
      2339657636393253707759547386) * 10 ^ 30 + 310056135571965151577968034935) * 10 ^ 30 +
      168009176924127939595736211461)

private def alphaLo448 : ℕ :=
  ((((962856310095253 * 10 ^ 30 + 513409469319894628155634915360) * 10 ^ 30 +
      411289384465258463469869289031) * 10 ^ 30 + 992526928746513228246031063694) * 10 ^ 30 +
      654811178265833480523557620640)

private lemma sqrt5Lo448_check :
    sqrt5Lo448 ^ 2 < 5 * scale448 ^ 2 ∧ 5 * scale448 ^ 2 < (sqrt5Lo448 + 1) ^ 2 := by decide

private lemma alphaLo448_check :
    scale448 < alphaLo448 ∧ alphaLo448 ^ 3 < alphaLo448 * scale448 ^ 2 + scale448 ^ 3 ∧
      (alphaLo448 + 1) * scale448 ^ 2 + scale448 ^ 3 < (alphaLo448 + 1) ^ 3 := by decide

private lemma sqrt5_bounds_448 :
    (sqrt5Lo448 : ℝ) < (scale448 : ℝ) * Real.sqrt 5 ∧
      (scale448 : ℝ) * Real.sqrt 5 < (sqrt5Lo448 : ℝ) + 1 := by
  have h := sqrt5Lo448_check; have hnn : 0 ≤ (scale448 : ℝ) * Real.sqrt 5 := by positivity
  have hsq : ((scale448 : ℝ) * Real.sqrt 5) ^ 2 = 5 * (scale448 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hlo : (sqrt5Lo448 : ℝ) ^ 2 < ((scale448 : ℝ) * Real.sqrt 5) ^ 2 := by
    rw [hsq]; exact_mod_cast h.1
  have hhi : ((scale448 : ℝ) * Real.sqrt 5) ^ 2 < ((sqrt5Lo448 : ℝ) + 1) ^ 2 := by
    rw [hsq]; exact_mod_cast h.2
  exact ⟨by nlinarith, by nlinarith⟩

private lemma padovanAlpha_bounds_448 :
    (alphaLo448 : ℝ) < (scale448 : ℝ) * αP ∧ (scale448 : ℝ) * αP < (alphaLo448 : ℝ) + 1 := by
  have hc := alphaLo448_check; have hS : (0 : ℝ) < scale448 := Nat.cast_pos.mpr scale448_pos
  have h1 := one_lt_padovanAlpha; have hcub := padovanAlpha_pow_three
  have hmono : ∀ x y : ℝ, 1 < x → 1 < y → x ≤ y → x ^ 3 - x ≤ y ^ 3 - y := fun x y _ _ hxy ↦
    le_of_sub_nonneg (by
      rw [show y ^ 3 - y - (x ^ 3 - x) = (y - x) * (y ^ 2 + y * x + x ^ 2 - 1) by ring]
      exact mul_nonneg (sub_nonneg.mpr hxy) (by nlinarith))
  have hlo : (alphaLo448 : ℝ) / scale448 < αP := by
    by_contra! hle
    have hgt1 : 1 < (alphaLo448 : ℝ) / scale448 := (one_lt_div hS).mpr (by exact_mod_cast hc.1)
    have hnat : (alphaLo448 : ℝ) ^ 3 < (alphaLo448 : ℝ) * scale448 ^ 2 + scale448 ^ 3 := by
      exact_mod_cast hc.2.1
    have hdiv := div_lt_div_of_pos_right hnat (by positivity : (0 : ℝ) < (scale448 : ℝ) ^ 3)
    rw [← div_pow, show ((alphaLo448 : ℝ) * scale448 ^ 2 + scale448 ^ 3) / (scale448 : ℝ) ^ 3 =
      (alphaLo448 : ℝ) / scale448 + 1 by field_simp [hS.ne']] at hdiv
    linarith [hmono αP ((alphaLo448 : ℝ) / scale448) h1 hgt1 hle]
  have hhi : αP < ((alphaLo448 : ℝ) + 1) / scale448 := by
    by_contra! hle
    have hgt1 : 1 < ((alphaLo448 : ℝ) + 1) / scale448 :=
      (one_lt_div hS).mpr (by exact_mod_cast (by omega : scale448 < alphaLo448 + 1))
    have hnat : ((alphaLo448 : ℝ) + 1) * scale448 ^ 2 + scale448 ^ 3 <
        ((alphaLo448 : ℝ) + 1) ^ 3 := by exact_mod_cast hc.2.2
    have hdiv := div_lt_div_of_pos_right hnat (by positivity : (0 : ℝ) < (scale448 : ℝ) ^ 3)
    rw [← div_pow, show (((alphaLo448 : ℝ) + 1) * scale448 ^ 2 + scale448 ^ 3) /
      (scale448 : ℝ) ^ 3 = ((alphaLo448 : ℝ) + 1) / scale448 + 1 by field_simp [hS.ne']] at hdiv
    linarith [hmono (((alphaLo448 : ℝ) + 1) / scale448) αP hgt1 h1 hle]
  rw [div_lt_iff₀ hS] at hlo; rw [lt_div_iff₀ hS] at hhi; exact ⟨by linarith, by linarith⟩

private def eulerL1Bounds : ℕ × ℕ :=
  (logRatioLo scale448 (scale448 / 31) 6, logRatioHi scale448 (scale448 / 31 + 1) 6)
private def eulerL2Bounds : ℕ × ℕ :=
  (logRatioLo scale448 (scale448 / 49) 6, logRatioHi scale448 (scale448 / 49 + 1) 6)
private def eulerL3Bounds : ℕ × ℕ :=
  (logRatioLo scale448 (scale448 / 161) 5, logRatioHi scale448 (scale448 / 161 + 1) 5)

private def log2Bounds : ℕ × ℕ :=
  (7 * eulerL1Bounds.1 + 5 * eulerL2Bounds.1 + 3 * eulerL3Bounds.1,
    7 * eulerL1Bounds.2 + 5 * eulerL2Bounds.2 + 3 * eulerL3Bounds.2)
private def log3Bounds : ℕ × ℕ :=
  (11 * eulerL1Bounds.1 + 8 * eulerL2Bounds.1 + 5 * eulerL3Bounds.1,
    11 * eulerL1Bounds.2 + 8 * eulerL2Bounds.2 + 5 * eulerL3Bounds.2)
private def log5Bounds : ℕ × ℕ :=
  (16 * eulerL1Bounds.1 + 12 * eulerL2Bounds.1 + 7 * eulerL3Bounds.1,
    16 * eulerL1Bounds.2 + 12 * eulerL2Bounds.2 + 7 * eulerL3Bounds.2)

private lemma euler_unit_log_bounds (d deg : ℕ) (hd : 2 ≤ d) :
    (logRatioLo scale448 (scale448 / d) deg : ℝ) ≤
      (scale448 : ℝ) * Real.log ((1 + (d : ℝ)⁻¹) / (1 - (d : ℝ)⁻¹)) ∧
    (scale448 : ℝ) * Real.log ((1 + (d : ℝ)⁻¹) / (1 - (d : ℝ)⁻¹)) ≤
      (logRatioHi scale448 (scale448 / d + 1) deg : ℝ) := by
  have hd0 : 0 < d := by omega
  have hmul_eq : (scale448 : ℝ) * (d : ℝ)⁻¹ = (scale448 : ℝ) / (d : ℝ) := by ring
  have hw_lt : ((scale448 / d + 1) * (scale448 / d + 1)) / scale448 + 1 < scale448 := by
    have h1 : scale448 / d ≤ scale448 / 2 := Nat.div_le_div_left hd (by decide)
    have h2 : scale448 / 2 + 1 ≤ 3 * scale448 / 4 := by decide
    have h3 : scale448 / d + 1 ≤ 3 * scale448 / 4 := by omega
    have h4 := Nat.mul_le_mul h3 h3
    have h5 : (3 * scale448 / 4) * (3 * scale448 / 4) / scale448 + 1 < scale448 := by decide
    exact (Nat.add_le_add_right (Nat.div_le_div_right h4) 1).trans_lt h5
  exact logRatioBounds_sound scale448_pos (by positivity)
    (by rw [hmul_eq]; exact natCast_div_le scale448 d)
    (by rw [hmul_eq]; exact (div_lt_natCast_div_add_one hd0).le) hw_lt

private lemma log235_bounds_448 :
    ((log2Bounds.1 : ℝ) ≤ (scale448 : ℝ) * Real.log 2 ∧
      (scale448 : ℝ) * Real.log 2 ≤ (log2Bounds.2 : ℝ)) ∧
    ((log3Bounds.1 : ℝ) ≤ (scale448 : ℝ) * Real.log 3 ∧
      (scale448 : ℝ) * Real.log 3 ≤ (log3Bounds.2 : ℝ)) ∧
    ((log5Bounds.1 : ℝ) ≤ (scale448 : ℝ) * Real.log 5 ∧
      (scale448 : ℝ) * Real.log 5 ≤ (log5Bounds.2 : ℝ)) := by
  have hL1 := euler_unit_log_bounds 31 6 (by omega)
  have hL2 := euler_unit_log_bounds 49 6 (by omega)
  have hL3 := euler_unit_log_bounds 161 5 (by omega)
  have heq1 : Real.log ((1 + (31 : ℝ)⁻¹) / (1 - (31 : ℝ)⁻¹)) =
      4 * Real.log 2 - Real.log 3 - Real.log 5 := by
    rw [show (1 + (31 : ℝ)⁻¹) / (1 - (31 : ℝ)⁻¹) = (2 : ℝ) ^ 4 / (3 * 5) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (by norm_num)]; push_cast; ring
  have heq2 : Real.log ((1 + (49 : ℝ)⁻¹) / (1 - (49 : ℝ)⁻¹)) =
      2 * Real.log 5 - 3 * Real.log 2 - Real.log 3 := by
    rw [show (1 + (49 : ℝ)⁻¹) / (1 - (49 : ℝ)⁻¹) = (5 : ℝ) ^ 2 / (2 ^ 3 * 3) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
  have heq3 : Real.log ((1 + (161 : ℝ)⁻¹) / (1 - (161 : ℝ)⁻¹)) =
      4 * Real.log 3 - 4 * Real.log 2 - Real.log 5 := by
    rw [show (1 + (161 : ℝ)⁻¹) / (1 - (161 : ℝ)⁻¹) = (3 : ℝ) ^ 4 / (2 ^ 4 * 5) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
  push_cast at hL1 hL2 hL3; rw [heq1] at hL1; rw [heq2] at hL2; rw [heq3] at hL3
  simp only [log2Bounds, log3Bounds, log5Bounds, eulerL1Bounds, eulerL2Bounds, eulerL3Bounds]
  push_cast
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private def wd448 : ℕ × ℕ :=
  let d2Lo := scale448 + sqrt5Lo448; let d2Hi := d2Lo + 1
  scaledRatio scale448 (5 * d2Lo - 16 * scale448) (5 * d2Hi - 16 * scale448)
    (5 * d2Lo + 16 * scale448) (5 * d2Hi + 16 * scale448)

private def wa448 : ℕ × ℕ :=
  scaledRatio scale448 (4 * scale448 - 3 * (alphaLo448 + 1)) (4 * scale448 - 3 * alphaLo448)
    (4 * scale448 + 3 * alphaLo448) (4 * scale448 + 3 * (alphaLo448 + 1))

private def g23Bounds448 : ℕ × ℕ :=
  let aLo := alphaLo448; let aHi := aLo + 1
  let a23Lo := (7 * aLo * aLo) / scale448 + aLo + 3 * scale448
  let a23Hi := (7 * aHi * aHi) / scale448 + 1 + aHi + 3 * scale448
  ((sqrt5Lo448 * a23Lo) / scale448, ((sqrt5Lo448 + 1) * a23Hi) / scale448 + 1)

private def wg448 : ℕ × ℕ :=
  scaledRatio scale448 (5 * g23Bounds448.1 - 184 * scale448) (5 * g23Bounds448.2 - 184 * scale448)
    (5 * g23Bounds448.1 + 184 * scale448) (5 * g23Bounds448.2 + 184 * scale448)

private def deltaRatioBounds : ℕ × ℕ :=
  (logRatioLo scale448 wd448.1 5, logRatioHi scale448 wd448.2 5)
private def alphaRatioBounds : ℕ × ℕ :=
  (logRatioLo scale448 wa448.1 5, logRatioHi scale448 wa448.2 5)
private def gammaRatioBounds : ℕ × ℕ :=
  (logRatioLo scale448 wg448.1 5, logRatioHi scale448 wg448.2 5)

private def logDeltaBounds : ℕ × ℕ :=
  (3 * log2Bounds.1 - log5Bounds.2 + deltaRatioBounds.1,
    3 * log2Bounds.2 - log5Bounds.1 + deltaRatioBounds.2)
private def logAlphaBounds : ℕ × ℕ :=
  (2 * log2Bounds.1 - log3Bounds.2 - alphaRatioBounds.2,
    2 * log2Bounds.2 - log3Bounds.1 - alphaRatioBounds.1)
private def logGammaBounds : ℕ × ℕ :=
  (3 * log2Bounds.1 - log5Bounds.2 + gammaRatioBounds.1,
    3 * log2Bounds.2 - log5Bounds.1 + gammaRatioBounds.2)

/-- Numerator $p_1$ of the 118th continued-fraction convergent of $\log \delta / \log \alpha$. -/
@[expose]
def convP1 : ℕ := 9802706228780868679330788650 * 10 ^ 30 + 659366526326031855156913821934

/-- Explicit formula for `convP1`. -/
theorem convP1_def :
    convP1 = 9802706228780868679330788650 * 10 ^ 30 + 659366526326031855156913821934 := by rfl

/-- Denominator $q_1$ of the 118th continued-fraction convergent of $\log \delta / \log \alpha$. -/
@[expose]
def convQ1 : ℕ := 5728281549200919133418704310 * 10 ^ 30 + 831889585446823649846853487649

/-- Explicit formula for `convQ1`. -/
theorem convQ1_def :
    convQ1 = 5728281549200919133418704310 * 10 ^ 30 + 831889585446823649846853487649 := by rfl

/-- Grid resolution $G = 10^9$ for circular distance verification modulo $1$. -/
@[expose]
def gridG : ℕ := 10 ^ 9

/-- Combined grid-convergent multiplier $G \cdot q_1$. -/
@[expose]
def gridGQ : ℕ := gridG * convQ1

/-- Precomputed 448-bit certified upper bound on $2^{448} \log 2$. -/
@[expose]
def log2HiLit : ℕ :=
  ((((503806212467287 * 10 ^ 30 + 336944962318911413164331589999) * 10 ^ 30 +
      686332526750892113008874715004) * 10 ^ 30 + 345470044877937781258350830018) * 10 ^ 30 +
      788825857087812047298226561377)

/-- Precomputed 448-bit certified upper bound on $2^{448} \log 3$. -/
@[expose]
def log3HiLit : ℕ :=
  ((((798513954391005 * 10 ^ 30 + 870158209861527776144301908128) * 10 ^ 30 +
      391454967477285643381134612824) * 10 ^ 30 + 995340274277743381327015940841) * 10 ^ 30 +
      140828065931550056908197444816)

/-- Precomputed 448-bit certified lower and upper bounds on $2^{448} \log \delta$. -/
@[expose]
def logDeltaLit : ℕ × ℕ :=
  (((((349763389042282 * 10 ^ 30 + 925026706633383562859871938897) * 10 ^ 30 +
      390262867817293982718439067166) * 10 ^ 30 + 500958195235756848388578827445) * 10 ^ 30 +
      572882708222751283098073188740),
   ((((349763389042282 * 10 ^ 30 + 925026706633383562859871938897) * 10 ^ 30 +
      390262867817293982718439067166) * 10 ^ 30 + 500958195235756848388578827445) * 10 ^ 30 +
      572882708222751283098073189026))

/-- Precomputed 448-bit certified lower and upper bounds on $2^{448} \log \alpha$. -/
@[expose]
def logAlphaLit : ℕ × ℕ :=
  (((((204386739873369 * 10 ^ 30 + 284208907055957981732795206177) * 10 ^ 30 +
      73194581661546368100734703846) * 10 ^ 30 + 279210881380048654504195565055) * 10 ^ 30 +
      132052915753317281186196683047),
   ((((204386739873369 * 10 ^ 30 + 284208907055957981732795206177) * 10 ^ 30 +
      73194581661546368100734703846) * 10 ^ 30 + 279210881380048654504195565055) * 10 ^ 30 +
      132052915753317281186196683241))

/-- Precomputed 448-bit certified lower and upper bounds on $2^{448} \log(\sqrt{5} a)$. -/
@[expose]
def logGammaLit : ℕ × ℕ :=
  (((((348272861409334 * 10 ^ 30 + 152026208016483845405370508450) * 10 ^ 30 +
      758101250873945858611823504474) * 10 ^ 30 + 524027301630723034744918268516) * 10 ^ 30 +
      851347773568077054985553792723),
   ((((348272861409334 * 10 ^ 30 + 152026208016483845405370508450) * 10 ^ 30 +
      758101250873945858611823504474) * 10 ^ 30 + 524027301630723034744918268516) * 10 ^ 30 +
      851347773568077054985553793011))

/-- Precomputed 240-bit certified lower and upper bounds on $2^{240} \delta$. -/
@[expose]
def delta240Lit : ℕ × ℕ :=
  (((2858818603734 * 10 ^ 30 + 413044435075551627175388271656) * 10 ^ 30 +
      660771263335003525861677846721),
   ((2858818603734 * 10 ^ 30 + 413044435075551627175388271656) * 10 ^ 30 +
      660771263335003525861677846722))

/-- Precomputed 240-bit certified lower and upper bounds on $2^{240} \alpha$. -/
@[expose]
def alpha240Lit : ℕ × ℕ :=
  (((2340574034417 * 10 ^ 30 + 96744431606586149352901470098) * 10 ^ 30 +
      74716709863130621977829194348),
   ((2340574034417 * 10 ^ 30 + 96744431606586149352901470098) * 10 ^ 30 +
      74716709863130621977829194349))

/-- Precomputed 240-bit certified lower and upper bounds on $2^{240} \alpha^2$. -/
@[expose]
def alphaSq240Lit : ℕ × ℕ :=
  (((3100600453653 * 10 ^ 30 + 110278545664937504503081177080) * 10 ^ 30 +
      233551187437803757710507377156),
   ((3100600453653 * 10 ^ 30 + 110278545664937504503081177080) * 10 ^ 30 +
      233551187437803757710507377159))

/-- Precomputed certified grid bounds on $G q_1 \cdot \log \delta / \log \alpha$. -/
@[expose]
def u2GridLit : ℕ × ℕ :=
  (((9802706 * 10 ^ 30 + 228780868679330788650659366526) * 10 ^ 30 +
      326031855156913821934000000000),
   ((9802706 * 10 ^ 30 + 228780868679330788650659366526) * 10 ^ 30 +
      326031855156913821934000000001))

/-- Precomputed certified grid bounds on $G q_1 \cdot \log(\sqrt{5} a) / \log \alpha$. -/
@[expose]
def v0GridLit : ℕ × ℕ :=
  (((9760931 * 10 ^ 30 + 689279507112527604661548263072) * 10 ^ 30 +
      355521078622347179379314879404),
   ((9760931 * 10 ^ 30 + 689279507112527604661548263072) * 10 ^ 30 +
      355521078622347179379314879405))

private lemma log_literals_eq :
    log2Bounds.2 = log2HiLit ∧ log3Bounds.2 = log3HiLit ∧
    logDeltaBounds = logDeltaLit ∧ logAlphaBounds = logAlphaLit ∧
    logGammaBounds = logGammaLit := by decide

private lemma grid_literals_eq :
    ((scale448 + sqrt5Lo448) / (2 * scaleShift),
      (scale448 + sqrt5Lo448 + 1) / (2 * scaleShift) + 1) = delta240Lit ∧
    (alphaLo448 / scaleShift, (alphaLo448 + 1) / scaleShift + 1) = alpha240Lit ∧
    ((alpha240Lit.1 * alpha240Lit.1) / scale240,
      (alpha240Lit.2 * alpha240Lit.2) / scale240 + 1) = alphaSq240Lit ∧
    scaledRatio gridGQ logDeltaLit.1 logDeltaLit.2 logAlphaLit.1 logAlphaLit.2 = u2GridLit ∧
    scaledRatio gridGQ logGammaLit.1 logGammaLit.2 logAlphaLit.1 logAlphaLit.2 = v0GridLit := by
  decide

private lemma master448_side_ok :
    (16 * scale448 ≤ 5 * (scale448 + sqrt5Lo448) ∧ (wd448.2 * wd448.2) / scale448 + 1 < scale448) ∧
    (3 * (alphaLo448 + 1) ≤ 4 * scale448 ∧ (wa448.2 * wa448.2) / scale448 + 1 < scale448) ∧
    (184 * scale448 ≤ 5 * g23Bounds448.1 ∧ (wg448.2 * wg448.2) / scale448 + 1 < scale448) ∧
    (log5Bounds.2 ≤ 3 * log2Bounds.1 ∧ log5Bounds.1 ≤ 3 * log2Bounds.2) ∧
    (log3Bounds.2 + alphaRatioBounds.2 ≤ 2 * log2Bounds.1 ∧
      log3Bounds.1 + alphaRatioBounds.1 ≤ 2 * log2Bounds.2) := by decide

private lemma master448_conv_ok :
    (0 < logAlphaLit.1 ∧ 0 < convQ1 ∧ 6 * (7 * 10 ^ 47) < convQ1 ∧
      Nat.Coprime convP1 convQ1) ∧
    (-(logAlphaLit.1 : ℤ) < 2 * (convQ1 : ℤ) *
        ((convQ1 : ℤ) * logDeltaLit.1 - (convP1 : ℤ) * logAlphaLit.2) ∧
      2 * (convQ1 : ℤ) * ((convQ1 : ℤ) * logDeltaLit.2 - (convP1 : ℤ) * logAlphaLit.1) <
        (logAlphaLit.1 : ℤ)) ∧
    (-(logAlphaLit.1 : ℤ) < 10 ^ 10 * (7 * 10 ^ 47) *
        ((convQ1 : ℤ) * logDeltaLit.1 - (convP1 : ℤ) * logAlphaLit.2) ∧
      10 ^ 10 * (7 * 10 ^ 47) *
        ((convQ1 : ℤ) * logDeltaLit.2 - (convP1 : ℤ) * logAlphaLit.1) <
        (logAlphaLit.1 : ℤ)) := by decide

private lemma log_five_eighths_bounds {X : ℝ} {C xLo xHi d : ℕ} (hX : 0 < X) (hC : 0 < C)
    (hx_lo : (xLo : ℝ) ≤ (scale448 : ℝ) * ((C : ℝ) * X))
    (hx_hi : (scale448 : ℝ) * ((C : ℝ) * X) ≤ (xHi : ℝ)) (h8C : 8 * C * scale448 ≤ 5 * xLo)
    (hw_lt : ((scaledRatio scale448 (5 * xLo - 8 * C * scale448) (5 * xHi - 8 * C * scale448)
        (5 * xLo + 8 * C * scale448) (5 * xHi + 8 * C * scale448)).2 *
      (scaledRatio scale448 (5 * xLo - 8 * C * scale448) (5 * xHi - 8 * C * scale448)
        (5 * xLo + 8 * C * scale448) (5 * xHi + 8 * C * scale448)).2) / scale448 + 1 < scale448)
    (hl5 : log5Bounds.2 ≤ 3 * log2Bounds.1) (hl5_le : log5Bounds.1 ≤ 3 * log2Bounds.2) :
    let w := scaledRatio scale448 (5 * xLo - 8 * C * scale448) (5 * xHi - 8 * C * scale448)
      (5 * xLo + 8 * C * scale448) (5 * xHi + 8 * C * scale448)
    ((3 * log2Bounds.1 - log5Bounds.2 + logRatioLo scale448 w.1 d : ℕ) : ℝ) ≤
        (scale448 : ℝ) * Real.log X ∧
      (scale448 : ℝ) * Real.log X ≤
        ((3 * log2Bounds.2 - log5Bounds.1 + logRatioHi scale448 w.2 d : ℕ) : ℝ) := by
  let S := scale448; have h235 := log235_bounds_448; have hS : 0 < S := scale448_pos
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have h8C_hi : 8 * C * S ≤ 5 * xHi :=
    le_trans h8C (Nat.mul_le_mul_left 5 (by exact_mod_cast hx_lo.trans hx_hi))
  have hnum_lo : ((5 * xLo - 8 * C * S : ℕ) : ℝ) ≤ 5 * ((S : ℝ) * (C * X)) - 8 * C * S := by
    rw [Nat.cast_sub h8C]; push_cast; linarith
  have hnum_hi : 5 * ((S : ℝ) * (C * X)) - 8 * C * S ≤ ((5 * xHi - 8 * C * S : ℕ) : ℝ) := by
    rw [Nat.cast_sub h8C_hi]; push_cast; linarith
  have hden_lo : ((5 * xLo + 8 * C * S : ℕ) : ℝ) ≤ 5 * ((S : ℝ) * (C * X)) + 8 * C * S := by
    push_cast; linarith
  have hden_hi : 5 * ((S : ℝ) * (C * X)) + 8 * C * S ≤ ((5 * xHi + 8 * C * S : ℕ) : ℝ) := by
    push_cast; linarith
  let u : ℝ := (5 * X - 8) / (5 * X + 8)
  have hu_eq : u = (5 * ((S : ℝ) * (C * X)) - 8 * C * S) /
      (5 * ((S : ℝ) * (C * X)) + 8 * C * S) := by
    dsimp [u]; rw [← mul_div_mul_left _ _ (mul_ne_zero (Nat.cast_pos.mpr hC).ne' hSR.ne')]; ring
  have hnn : 0 ≤ 5 * ((S : ℝ) * (C * X)) - 8 * C * S := (Nat.cast_nonneg _).trans hnum_lo
  have hden_pos : 0 < 5 * xLo + 8 * C * S := by positivity [hC, hS]
  have hw := scaledRatio_sound (M := S) hden_pos hnn hnum_lo hnum_hi hden_lo hden_hi
  rw [← hu_eq] at hw
  have hr := logRatioBounds_sound (d := d) hS
    (by rw [hu_eq]; exact div_nonneg hnn ((Nat.cast_pos.mpr hden_pos).le.trans hden_lo))
    hw.1 hw.2 hw_lt
  have h1 : 5 * X + 8 ≠ 0 := by positivity
  have hlog_eq : Real.log X = 3 * Real.log 2 - Real.log 5 + Real.log ((1 + u) / (1 - u)) := by
    rw [show (1 + u) / (1 - u) = 5 * X / 8 by
        rw [show 1 + u = 10 * X / (5 * X + 8) by dsimp [u]; rw [one_add_div h1]; ring,
          show 1 - u = 16 / (5 * X + 8) by dsimp [u]; rw [one_sub_div h1]; ring,
          div_div_div_cancel_right₀ h1]; ring,
      Real.log_div (mul_ne_zero (by norm_num) hX.ne') (by norm_num),
      Real.log_mul (by norm_num) hX.ne', show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  dsimp only; rw [hlog_eq, mul_add, Nat.cast_add, Nat.cast_add, Nat.cast_sub hl5,
    Nat.cast_sub hl5_le]; push_cast
  exact ⟨by linarith [h235.1.1, h235.2.2.2, hr.1], by linarith [h235.1.2, h235.2.2.1, hr.2]⟩

/-- Certified 448-bit upper bounds on $2^{448} \log 2$ and $2^{448} \log 3$. -/
theorem log23_bounds_lit :
    (scale448 : ℝ) * Real.log 2 ≤ (log2HiLit : ℝ) ∧
      (scale448 : ℝ) * Real.log 3 ≤ (log3HiLit : ℝ) := by
  rw [← log_literals_eq.1, ← log_literals_eq.2.1]
  exact ⟨log235_bounds_448.1.2, log235_bounds_448.2.1.2⟩

/-- Certified 448-bit enclosure for $2^{448} \log \delta$. -/
theorem logDelta_bounds_lit :
    (logDeltaLit.1 : ℝ) ≤ (scale448 : ℝ) * Real.log δR ∧
      (scale448 : ℝ) * Real.log δR ≤ (logDeltaLit.2 : ℝ) := by
  rw [← log_literals_eq.2.2.1]
  have hs5 := sqrt5_bounds_448
  have hd2 : 2 * δR = 1 + Real.sqrt 5 := by rw [Real.goldenRatio]; ring
  exact log_five_eighths_bounds (d := 5) Real.goldenRatio_pos (C := 2) (by omega)
    (by push_cast; rw [hd2]; linarith [hs5.1]) (by push_cast; rw [hd2]; linarith [hs5.2])
    master448_side_ok.1.1 master448_side_ok.1.2
    master448_side_ok.2.2.2.1.1 master448_side_ok.2.2.2.1.2

/-- Certified 448-bit enclosure for $2^{448} \log \alpha$. -/
theorem logAlpha_bounds_lit :
    (logAlphaLit.1 : ℝ) ≤ (scale448 : ℝ) * Real.log αP ∧
      (scale448 : ℝ) * Real.log αP ≤ (logAlphaLit.2 : ℝ) := by
  rw [← log_literals_eq.2.2.2.1]
  have ha := padovanAlpha_bounds_448; have h235 := log235_bounds_448
  let S := scale448; have hS : 0 < S := scale448_pos
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS; have ha_pos := padovanAlpha_pos
  have h3a : 3 * (alphaLo448 + 1) ≤ 4 * S := master448_side_ok.2.1.1
  have hnum_lo : (4 * S - 3 * (alphaLo448 + 1) : ℕ) ≤ 4 * (S : ℝ) - 3 * (S * αP) := by
    rw [Nat.cast_sub h3a]; push_cast; linarith [ha.2]
  have hnum_hi : 4 * (S : ℝ) - 3 * (S * αP) ≤ (4 * S - 3 * alphaLo448 : ℕ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith [ha.1]
  have hden_lo : (4 * S + 3 * alphaLo448 : ℕ) ≤ 4 * (S : ℝ) + 3 * (S * αP) := by
    push_cast; linarith [ha.1]
  have hden_hi : 4 * (S : ℝ) + 3 * (S * αP) ≤ (4 * S + 3 * (alphaLo448 + 1) : ℕ) := by
    push_cast; linarith [ha.2]
  let w : ℝ := (4 - 3 * αP) / (4 + 3 * αP)
  have hw_eq : w = (4 * (S : ℝ) - 3 * (S * αP)) / (4 * (S : ℝ) + 3 * (S * αP)) := by
    dsimp [w]; field_simp [(by positivity : 4 + 3 * αP ≠ 0),
      (by positivity [hSR] : 4 * (S : ℝ) + 3 * (S * αP) ≠ 0)]
  have hnn : 0 ≤ 4 * (S : ℝ) - 3 * (S * αP) := (Nat.cast_nonneg _).trans hnum_lo
  have har_w := scaledRatio_sound (M := S) (by positivity [hS] : 0 < 4 * S + 3 * alphaLo448)
    hnn hnum_lo hnum_hi hden_lo hden_hi
  rw [← hw_eq] at har_w
  have har : (alphaRatioBounds.1 : ℝ) ≤ (scale448 : ℝ) * Real.log ((1 + w) / (1 - w)) ∧
      (scale448 : ℝ) * Real.log ((1 + w) / (1 - w)) ≤ (alphaRatioBounds.2 : ℝ) :=
    logRatioBounds_sound (d := 5) hS (by rw [hw_eq]; exact div_nonneg hnn (by positivity [hSR]))
      har_w.1 har_w.2 master448_side_ok.2.1.2
  have hlog_eq : Real.log αP = 2 * Real.log 2 - Real.log 3 - Real.log ((1 + w) / (1 - w)) := by
    rw [show (1 + w) / (1 - w) = 4 / (3 * αP) by
        dsimp [w]; field_simp [(by positivity : 4 + 3 * αP ≠ 0), ha_pos.ne']; ring,
      Real.log_div (by norm_num) (mul_ne_zero (by norm_num) ha_pos.ne'),
      Real.log_mul (by norm_num) ha_pos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  change ((2 * log2Bounds.1 - log3Bounds.2 - alphaRatioBounds.2 : ℕ) : ℝ) ≤ _ ∧
    _ ≤ ((2 * log2Bounds.2 - log3Bounds.1 - alphaRatioBounds.1 : ℕ) : ℝ)
  rw [Nat.sub_sub, Nat.sub_sub, Nat.cast_sub master448_side_ok.2.2.2.2.1,
    Nat.cast_sub master448_side_ok.2.2.2.2.2, hlog_eq, mul_sub]; push_cast
  exact ⟨by linarith [h235.1.1, h235.2.1.2, har.2], by linarith [h235.1.2, h235.2.1.1, har.1]⟩

/-- Certified 448-bit enclosure for $2^{448} \log(\sqrt{5} a)$. -/
theorem logGamma_bounds_lit :
    (logGammaLit.1 : ℝ) ≤ (scale448 : ℝ) * Real.log (Real.sqrt 5 * cA) ∧
      (scale448 : ℝ) * Real.log (Real.sqrt 5 * cA) ≤ (logGammaLit.2 : ℝ) := by
  rw [← log_literals_eq.2.2.2.2]
  have hs5 := sqrt5_bounds_448; have ha := padovanAlpha_bounds_448
  have hS := scale448_pos; have hSR : (0 : ℝ) < scale448 := Nat.cast_pos.mpr hS
  let aLo := alphaLo448; let aHi := aLo + 1
  let a23Lo := (7 * aLo * aLo) / scale448 + aLo + 3 * scale448
  let a23Hi := (7 * aHi * aHi) / scale448 + 1 + aHi + 3 * scale448
  have ha23_eq : (scale448 : ℝ) * (23 * cA) =
      7 * ((scale448 : ℝ) * αP) ^ 2 / scale448 + (scale448 : ℝ) * αP + 3 * scale448 := by
    rw [padovanCoeffA_eq_quad]; field_simp [hSR.ne']
  have ha_hi' : (scale448 : ℝ) * αP < (aHi : ℝ) := by dsimp [aHi, aLo]; push_cast; exact ha.2
  have ha23_lo : (a23Lo : ℝ) ≤ (scale448 : ℝ) * (23 * cA) := by
    rw [ha23_eq]; have h1 := (natCast_div_le _ _).trans
      (div_le_div_of_nonneg_right (by push_cast; nlinarith [ha.1] :
        ((7 * aLo * aLo : ℕ) : ℝ) ≤ 7 * ((scale448 : ℝ) * αP) ^ 2) hSR.le)
    dsimp [a23Lo]; push_cast; linarith [ha.1]
  have ha23_hi : (scale448 : ℝ) * (23 * cA) ≤ (a23Hi : ℝ) := by
    rw [ha23_eq]; have h1 := (div_le_div_of_nonneg_right (by
      push_cast; nlinarith [ha_hi', padovanAlpha_pos] :
      7 * ((scale448 : ℝ) * αP) ^ 2 ≤ ((7 * aHi * aHi : ℕ) : ℝ)) hSR.le).trans
      (div_lt_natCast_div_add_one hS).le
    push_cast at h1; dsimp [a23Hi]; push_cast; linarith [ha_hi']
  have hg23_eq : (scale448 : ℝ) * ((23 : ℕ) * (Real.sqrt 5 * cA)) =
      ((scale448 : ℝ) * Real.sqrt 5) * ((scale448 : ℝ) * (23 * cA)) / scale448 := by
    push_cast; field_simp [hSR.ne']
  have hg_lo : (g23Bounds448.1 : ℝ) ≤ (scale448 : ℝ) * ((23 : ℕ) * (Real.sqrt 5 * cA)) := by
    rw [hg23_eq]; unfold g23Bounds448; exact (natCast_div_le _ _).trans
      (div_le_div_of_nonneg_right (by
        push_cast [a23Lo, aLo] at ha23_lo ⊢
        exact mul_le_mul hs5.1.le ha23_lo (by positivity) (by positivity)) hSR.le)
  have hg_hi : (scale448 : ℝ) * ((23 : ℕ) * (Real.sqrt 5 * cA)) ≤ (g23Bounds448.2 : ℝ) := by
    rw [hg23_eq]; unfold g23Bounds448; exact (div_le_div_of_nonneg_right (by
      push_cast [a23Hi, aHi, aLo] at ha23_hi ⊢
      exact mul_le_mul hs5.2.le ha23_hi (by positivity [padovanCoeffA_pos])
        (by positivity)) hSR.le).trans (div_lt_natCast_div_add_one hS).le
  exact log_five_eighths_bounds (X := Real.sqrt 5 * cA) (C := 23) (xLo := g23Bounds448.1)
    (xHi := g23Bounds448.2) (d := 5) (by positivity [padovanCoeffA_pos]) (by omega) hg_lo hg_hi
    master448_side_ok.2.2.1.1 master448_side_ok.2.2.1.2
    master448_side_ok.2.2.2.1.1 master448_side_ok.2.2.2.1.2

/-- Certified 240-bit literal enclosures for $2^{240} \delta$, $2^{240} \alpha$, and
$2^{240} \alpha^2$. -/
theorem base240_bounds_lit :
    ((delta240Lit.1 : ℝ) ≤ scale240 * δR ∧ scale240 * δR ≤ (delta240Lit.2 : ℝ)) ∧
    ((alpha240Lit.1 : ℝ) ≤ scale240 * αP ∧ scale240 * αP ≤ (alpha240Lit.2 : ℝ)) ∧
    ((alphaSq240Lit.1 : ℝ) ≤ scale240 * αP ^ 2 ∧ scale240 * αP ^ 2 ≤ (alphaSq240Lit.2 : ℝ)) := by
  have hs5 := sqrt5_bounds_448; have ha := padovanAlpha_bounds_448
  have hmul : (scaleShift : ℝ) * scale240 = scale448 := by exact_mod_cast scaleShift_mul_scale240
  have hd : (delta240Lit.1 : ℝ) ≤ scale240 * δR ∧ scale240 * δR ≤ (delta240Lit.2 : ℝ) := by
    rw [← grid_literals_eq.1]
    have hB : 0 < 2 * scaleShift := Nat.mul_pos (by decide) scaleShift_pos
    rw [show (scale240 : ℝ) * δR =
      ((scale448 : ℝ) + (scale448 : ℝ) * Real.sqrt 5) / ((2 * scaleShift : ℕ) : ℝ) by
      rw [eq_div_iff (Nat.cast_pos.mpr hB).ne', Real.goldenRatio]; push_cast
      linear_combination (1 + Real.sqrt 5) * hmul]
    exact div_interval_bounds hB (by push_cast; linarith [hs5.1]) (by push_cast; linarith [hs5.2])
  have hal : (alpha240Lit.1 : ℝ) ≤ scale240 * αP ∧ scale240 * αP ≤ (alpha240Lit.2 : ℝ) := by
    rw [← grid_literals_eq.2.1]
    rw [show (scale240 : ℝ) * αP = ((scale448 : ℝ) * αP) / scaleShift by
      rw [eq_div_iff (Nat.cast_pos.mpr scaleShift_pos).ne']; linear_combination αP * hmul]
    exact div_interval_bounds scaleShift_pos ha.1.le (by push_cast; linarith [ha.2])
  have hal2 : (alphaSq240Lit.1 : ℝ) ≤ scale240 * αP ^ 2 ∧
      scale240 * αP ^ 2 ≤ (alphaSq240Lit.2 : ℝ) := by
    rw [← grid_literals_eq.2.2.1]
    rw [show (scale240 : ℝ) * αP ^ 2 = ((scale240 : ℝ) * αP) ^ 2 / scale240 by
      field_simp [(Nat.cast_pos.mpr scale240_pos).ne']]
    exact div_interval_bounds scale240_pos (by push_cast; nlinarith [hal.1])
      (by push_cast; nlinarith [hal.2, padovanAlpha_pos])
  exact ⟨hd, hal, hal2⟩

/-- Certified grid enclosures for $G q_1 \cdot \frac{\log \delta}{\log \alpha}$ and
$G q_1 \cdot \frac{\log(\sqrt{5} a)}{\log \alpha}$. -/
theorem u2_v0_grid_bounds :
    ((u2GridLit.1 : ℝ) ≤ (gridGQ : ℝ) * (Real.log δR / Real.log αP) ∧
      (gridGQ : ℝ) * (Real.log δR / Real.log αP) ≤ (u2GridLit.2 : ℝ)) ∧
    ((v0GridLit.1 : ℝ) ≤ (gridGQ : ℝ) * (Real.log (Real.sqrt 5 * cA) / Real.log αP) ∧
      (gridGQ : ℝ) * (Real.log (Real.sqrt 5 * cA) / Real.log αP) ≤ (v0GridLit.2 : ℝ)) := by
  have hlA_pos := master448_conv_ok.1.1
  have hS : (0 : ℝ) < scale448 := Nat.cast_pos.mpr scale448_pos
  have hd := logDelta_bounds_lit; have ha := logAlpha_bounds_lit; have hg := logGamma_bounds_lit
  have hu := scaledRatio_sound (M := gridGQ) hlA_pos ((Nat.cast_nonneg _).trans hd.1)
    hd.1 hd.2 ha.1 ha.2
  have hv := scaledRatio_sound (M := gridGQ) hlA_pos ((Nat.cast_nonneg _).trans hg.1)
    hg.1 hg.2 ha.1 ha.2
  rw [grid_literals_eq.2.2.2.1, mul_div_mul_left _ _ hS.ne'] at hu
  rw [grid_literals_eq.2.2.2.2, mul_div_mul_left _ _ hS.ne'] at hv
  exact ⟨hu, hv⟩

/-! ## 3. Legendre Convergent Identification and Distance Bound -/

/-- Positivity and denominator bounds `0 < convQ1`, `6 * (7 * 10 ^ 47) < convQ1`, and
`0 < logAlphaLit.1`. -/
theorem convQ1_pos_and_gt :
    0 < convQ1 ∧ 6 * (7 * 10 ^ 47) < convQ1 ∧ 0 < logAlphaLit.1 :=
  ⟨master448_conv_ok.1.2.1, master448_conv_ok.1.2.2.1, master448_conv_ok.1.1⟩

private lemma tau_mul_abs_lt {C : ℝ} (hC : 0 < C)
    (h1 : -(logAlphaLit.1 : ℝ) <
      C * ((convQ1 : ℝ) * logDeltaLit.1 - (convP1 : ℝ) * logAlphaLit.2))
    (h2 : C * ((convQ1 : ℝ) * logDeltaLit.2 - (convP1 : ℝ) * logAlphaLit.1) <
      (logAlphaLit.1 : ℝ)) :
    C * |(Real.log δR / Real.log αP) * (convQ1 : ℝ) - (convP1 : ℝ)| < 1 := by
  have hd := logDelta_bounds_lit; have ha := logAlpha_bounds_lit
  have hq0 : (0 : ℝ) ≤ convQ1 := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ convP1 := Nat.cast_nonneg _
  have hLα : 0 < (scale448 : ℝ) * Real.log αP :=
    mul_pos (Nat.cast_pos.mpr scale448_pos) (Real.log_pos one_lt_padovanAlpha)
  have hmul_eq : ((scale448 : ℝ) * Real.log αP) *
      ((Real.log δR / Real.log αP) * (convQ1 : ℝ) - convP1) =
      (convQ1 : ℝ) * ((scale448 : ℝ) * Real.log δR) -
        (convP1 : ℝ) * ((scale448 : ℝ) * Real.log αP) := by
    field_simp [(Real.log_pos one_lt_padovanAlpha).ne']
  have hlo : (convQ1 : ℝ) * logDeltaLit.1 - (convP1 : ℝ) * logAlphaLit.2 ≤
      ((scale448 : ℝ) * Real.log αP) *
        ((Real.log δR / Real.log αP) * (convQ1 : ℝ) - convP1) := by rw [hmul_eq]; nlinarith
  have hhi : ((scale448 : ℝ) * Real.log αP) *
      ((Real.log δR / Real.log αP) * (convQ1 : ℝ) - convP1) ≤
      (convQ1 : ℝ) * logDeltaLit.2 - (convP1 : ℝ) * logAlphaLit.1 := by rw [hmul_eq]; nlinarith
  have h_in : |((scale448 : ℝ) * Real.log αP) *
      (C * ((Real.log δR / Real.log αP) * (convQ1 : ℝ) - (convP1 : ℝ)))| <
      ((scale448 : ℝ) * Real.log αP) * 1 := by
    rw [mul_one, mul_left_comm, abs_lt]
    exact ⟨(neg_le_neg ha.1).trans_lt (h1.trans_le (mul_le_mul_of_nonneg_left hlo hC.le)),
      ((mul_le_mul_of_nonneg_left hhi hC.le).trans_lt h2).trans_le ha.1⟩
  rw [abs_mul, abs_of_pos hLα, abs_mul, abs_of_pos hC] at h_in
  exact lt_of_mul_lt_mul_left h_in hLα.le

/-- The 118th continued-fraction convergent of $\tau = \log \delta / \log \alpha$ equals
`convP1 / convQ1`, with reduced denominator `convQ1 > 6 · 7 · 10⁴⁷`. -/
theorem tau_convergent_eq :
    ∃ idx : ℕ,
      (Real.log Real.goldenRatio / Real.log padovanAlpha).convergent idx =
        (convP1 : ℚ) / (convQ1 : ℚ) ∧
      ((Real.log Real.goldenRatio / Real.log padovanAlpha).convergent idx).den = convQ1 ∧
      ((Real.log Real.goldenRatio / Real.log padovanAlpha).convergent idx).num = (convP1 : ℤ) := by
  have hm := master448_conv_ok; have hq_pos := hm.1.2.1
  have hq0 : (0 : ℝ) < convQ1 := Nat.cast_pos.mpr hq_pos
  have habs := tau_mul_abs_lt (by positivity : (0 : ℝ) < 2 * convQ1)
    (by exact_mod_cast hm.2.1.1) (by exact_mod_cast hm.2.1.2)
  refine exists_convergent_of_abs_sub_lt hq_pos hm.1.2.2.2 ?_
  rw [Int.cast_natCast, lt_div_iff₀ (by positivity)]
  have h1 : |Real.log δR / Real.log αP - (convP1 : ℝ) / convQ1| * convQ1 =
      |(Real.log δR / Real.log αP) * (convQ1 : ℝ) - (convP1 : ℝ)| := by
    rw [← abs_of_pos hq0, ← abs_mul, abs_of_pos hq0, sub_mul, div_mul_cancel₀ _ hq0.ne']
  rwa [show |Real.log δR / Real.log αP - (convP1 : ℝ) / convQ1| * (2 * (convQ1 : ℝ) ^ 2) =
    2 * (convQ1 : ℝ) * (|Real.log δR / Real.log αP - (convP1 : ℝ) / convQ1| * convQ1) by ring, h1]

/-- Certified upper bound $7 \cdot 10^{47} \|\tau q_1\| < 10^{-10}$ for the 118th convergent. -/
theorem tau_distInt_bound :
    ((7 * 10 ^ 47 : ℕ) : ℝ) * Real.distInt ((Real.log δR / Real.log αP) * (convQ1 : ℝ)) <
      (10 : ℝ) ^ (-10 : ℤ) := by
  obtain ⟨hZ1, hZ2⟩ := master448_conv_ok.2.2
  have h1 := Int.cast_lt (R := ℝ).mpr hZ1; have h2 := Int.cast_lt (R := ℝ).mpr hZ2
  have habs := tau_mul_abs_lt (by positivity : 0 < (10 : ℝ) ^ 10 * ((7 * 10 ^ 47 : ℕ) : ℝ))
    (by simpa only [Int.cast_neg, Int.cast_natCast, Int.cast_mul, Int.cast_sub, Int.cast_pow,
      Int.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using h1)
    (by simpa only [Int.cast_natCast, Int.cast_mul, Int.cast_sub, Int.cast_pow,
      Int.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using h2)
  have habs' : ((7 * 10 ^ 47 : ℕ) : ℝ) *
      |(Real.log δR / Real.log αP) * (convQ1 : ℝ) - ((convP1 : ℤ) : ℝ)| <
      (10 : ℝ) ^ (-10 : ℤ) := by
    rw [Int.cast_natCast]; refine lt_of_mul_lt_mul_left ?_ (by positivity : (0 : ℝ) ≤ 10 ^ 10)
    simpa [show (10 : ℝ) ^ 10 * (10 : ℝ) ^ (-10 : ℤ) = 1 by norm_num, mul_assoc] using habs
  exact (mul_le_mul_of_nonneg_left (Real.distInt_le_abs_sub_int _ (convP1 : ℤ))
    (by positivity)).trans_lt habs'

end Papers.arxiv_2207_11331
