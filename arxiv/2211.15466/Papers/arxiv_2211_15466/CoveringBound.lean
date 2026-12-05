module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Hutter, Thomas Allard, Helmut
   Bölcskei, "Metric entropy of causal, discrete-time LTI systems", arXiv:2211.15466,
   https://arxiv.org/abs/2211.15466. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15466.PackingBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators

/-!
# Explicit $\epsilon$-Covering Upper Bound for $\mathcal{C}(a, b)$ (`\label{lem:covering}`)

This module formalizes Section 3 (`Lemma 3.3`, `\label{lem:covering}`) of Clemens Hutter,
Thomas Allard, and Helmut Bölcskei,
*Metric entropy of causal, discrete-time LTI systems* (`arXiv:2211.15466`).

## Main declarations

* `Papers.«arxiv-2211.15466».coveringCutoff`, `Papers.«arxiv-2211.15466».coveringStepSize`,
  `Papers.«arxiv-2211.15466».coveringGridCount`, `Papers.«arxiv-2211.15466».coveringGridMap`:
  truncation horizon $C_2$, uniform quantization step $\delta$, per-coordinate grid counts $n_t$,
  and grid maps $f_t : \{1, \dots, n_t\} \to [-a e^{-bt}, a e^{-bt}]$
  (`\eqref{eq:define_cover_delta}`, `\eqref{eq:grid_map}`).
* `Papers.«arxiv-2211.15466».coveringGridMap_one_le`,
  `Papers.«arxiv-2211.15466».coveringGridMap_count_ge`,
  `Papers.«arxiv-2211.15466».coveringGridMap_succ_sub_le`,
  `Papers.«arxiv-2211.15466».coveringGridMap_strictMonoOn`,
  `Papers.«arxiv-2211.15466».exists_coveringGridMap_close`: properties `(P1)`–`(P3)`, strict
  monotonicity on $\{1, \dots, n_t\}$, and $\delta / 2$ interval quantization.
* `Papers.«arxiv-2211.15466».coveringSet_subset_ltiDecayClass`,
  `Papers.«arxiv-2211.15466».isCover_coveringSet`,
  `Papers.«arxiv-2211.15466».coveringSystem_injective`,
  `Papers.«arxiv-2211.15466».encard_coveringSet`: proof that the quantized collection
  $\mathcal{M} \subseteq \mathcal{C}(a, b)$ is an internal $\epsilon$-covering of
  $\mathcal{C}(a, b)$ of exact cardinality $N_\epsilon = \prod_{t=0}^{C_2} n_t$.
* `Papers.«arxiv-2211.15466».logb_card_coveringSet_le`: explicit non-asymptotic upper bound
  (`\eqref{eq:cover_precise}`) on $\log_2 N_\epsilon$.
* `Papers.«arxiv-2211.15466».not_logb_ceil_le_ceil_logb_forall_pos`,
  `Papers.«arxiv-2211.15466».logb_ceil_le_ceil_logb_iff_gt_half`,
  `Papers.«arxiv-2211.15466».logb_ceil_le_ceil_logb_of_gt_half`: disproof and sharp repair
  ($x > 1/2$) of the auxiliary claim $\log_2(\lceil x \rceil) \le \lceil \log_2(x) \rceil$
  stated for all $x > 0$ at `main.tex:451`.

## Source correspondence

* `main.tex` (`arXiv:2211.15466`):
  - `\eqref{eq:define_cover_delta}`, `\eqref{eq:grid_map}`, `\eqref{teq:p1}`–`\eqref{teq:p3}`,
    `\eqref{eq:cover_def}`: `coveringCutoff`, `coveringStepSize`, `coveringGridCount`,
    `coveringGridMap`, `coveringKernel`, `coveringSystem`, `coveringSet`.
  - `\eqref{eq:quant_iir_final}`: `isCover_coveringSet`.
  - `main.tex:440`: `coveringSystem_injective`, `encard_coveringSet`.
  - `\eqref{eq:upper-and-lower-on-m}`, `\eqref{eq:cover_precise}`: `coverConstK1`–`coverConstK6`,
    `logb_card_coveringSet_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_15466

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal BigOperators

/-! ### Covering Grid Parameters and Interval Quantization (`\eqref{eq:define_cover_delta}`) -/

section CoveringConstruction

/-- Truncation horizon $C_2 := \lfloor \frac{1}{b} \log\left(\frac{2a}{\epsilon(1 - e^{-b})}\right)
\rfloor$ (`\eqref{eq:define_cover_delta}`). -/
def coveringCutoff (a b ε : ℝ) : ℕ :=
  Int.toNat ⌊(1 / b) * Real.log ((2 * a) / (ε * (1 - Real.exp (-b))))⌋

/-- Uniform per-coordinate quantization step $\delta := \frac{\epsilon}{C_2 + 1}$
(`\eqref{eq:define_cover_delta}`). -/
def coveringStepSize (a b ε : ℝ) : ℝ :=
  ε / ((coveringCutoff a b ε : ℝ) + 1)

/-- Number of quantization points $n_t := \lceil \frac{2 a e^{-bt}}{\delta} \rceil$ at time
index $t$ (`Lemma 3.3`). -/
def coveringGridCount (a b ε : ℝ) (t : ℕ) : ℕ :=
  Int.toNat ⌈(2 * a * Real.exp (-b * t)) / coveringStepSize a b ε⌉

/-- Coordinate quantization map $f_t(i) := \min\{-a e^{-bt} - \frac{\delta}{2} + i\delta, \,
a e^{-bt}\}$ (`\eqref{eq:grid_map}`). -/
def coveringGridMap (a b ε : ℝ) (t : ℕ) (i : ℕ) : ℝ :=
  min (-a * Real.exp (-b * t) - coveringStepSize a b ε / 2 +
    (i : ℝ) * coveringStepSize a b ε) (a * Real.exp (-b * t))

lemma one_sub_exp_neg_pos {b : ℝ} (hb : 0 < b) : 0 < 1 - Real.exp (-b) := by
  have : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
  linarith

lemma one_sub_exp_neg_lt_one {b : ℝ} : 1 - Real.exp (-b) < 1 := by
  have : 0 < Real.exp (-b) := Real.exp_pos (-b)
  linarith

lemma coveringCutoff_cast_eq {a b ε : ℝ} (hb : 0 < b) (hε0 : 0 < ε) (hεa : ε < a) :
    ((coveringCutoff a b ε : ℕ) : ℤ) =
      ⌊(1 / b) * Real.log ((2 * a) / (ε * (1 - Real.exp (-b))))⌋ := by
  have h1eb_pos := one_sub_exp_neg_pos hb
  have h1eb_lt := one_sub_exp_neg_lt_one (b := b)
  have hgt1 : 1 < (2 * a) / (ε * (1 - Real.exp (-b))) := by
    rw [one_lt_div (mul_pos hε0 h1eb_pos)]
    nlinarith
  have hnonneg : 0 ≤ (1 / b) * Real.log ((2 * a) / (ε * (1 - Real.exp (-b)))) :=
    mul_nonneg (one_div_nonneg.mpr hb.le) (Real.log_nonneg hgt1.le)
  exact Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnonneg)

lemma coveringCutoff_cast_real_eq {a b ε : ℝ} (hb : 0 < b) (hε0 : 0 < ε) (hεa : ε < a) :
    (coveringCutoff a b ε : ℝ) =
      (⌊(1 / b) * Real.log ((2 * a) / (ε * (1 - Real.exp (-b))))⌋ : ℝ) := by
  exact_mod_cast coveringCutoff_cast_eq hb hε0 hεa

lemma coveringStepSize_pos {a b ε : ℝ} (hε0 : 0 < ε) : 0 < coveringStepSize a b ε := by
  rw [coveringStepSize]
  positivity

lemma coveringGridCount_cast_eq {a b ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε) (t : ℕ) :
    ((coveringGridCount a b ε t : ℕ) : ℤ) =
      ⌈(2 * a * Real.exp (-b * t)) / coveringStepSize a b ε⌉ := by
  have hδ := coveringStepSize_pos (a := a) (b := b) hε0
  have hpos : 0 < (2 * a * Real.exp (-b * t)) / coveringStepSize a b ε := by positivity
  exact Int.toNat_of_nonneg (le_of_lt (Int.ceil_pos.mpr hpos))

lemma coveringGridCount_pos {a b ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε) (t : ℕ) :
    1 ≤ coveringGridCount a b ε t := by
  have hδ := coveringStepSize_pos (a := a) (b := b) hε0
  have hpos : 0 < (2 * a * Real.exp (-b * t)) / coveringStepSize a b ε := by positivity
  have hceil : (1 : ℤ) ≤ ⌈(2 * a * Real.exp (-b * t)) / coveringStepSize a b ε⌉ :=
    Int.ceil_pos.mpr hpos
  have hcast := coveringGridCount_cast_eq (b := b) ha hε0 t
  omega

/-- Property `(P1)` (`\eqref{teq:p1}`): $f_t(1) \le -a e^{-bt} + \delta / 2$. -/
lemma coveringGridMap_one_le (a b ε : ℝ) (t : ℕ) :
    coveringGridMap a b ε t 1 ≤ -a * Real.exp (-b * t) + coveringStepSize a b ε / 2 := by
  rw [coveringGridMap]
  calc min (-a * Real.exp (-b * t) - coveringStepSize a b ε / 2 +
        (1 : ℕ) * coveringStepSize a b ε) (a * Real.exp (-b * t))
      ≤ -a * Real.exp (-b * t) - coveringStepSize a b ε / 2 +
          (1 : ℕ) * coveringStepSize a b ε := min_le_left _ _
    _ = -a * Real.exp (-b * t) + coveringStepSize a b ε / 2 := by push_cast; ring

/-- Property `(P2)` (`\eqref{teq:p2}`): $f_t(n_t) \ge a e^{-bt} - \delta / 2$. -/
lemma coveringGridMap_count_ge {a b ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε) (t : ℕ) :
    a * Real.exp (-b * t) - coveringStepSize a b ε / 2 ≤
      coveringGridMap a b ε t (coveringGridCount a b ε t) := by
  have hδ := coveringStepSize_pos (a := a) (b := b) hε0
  have hnt_ge : (2 * a * Real.exp (-b * t)) / coveringStepSize a b ε ≤
      (coveringGridCount a b ε t : ℝ) := by
    have hcast : (coveringGridCount a b ε t : ℝ) =
        (⌈(2 * a * Real.exp (-b * t)) / coveringStepSize a b ε⌉ : ℝ) := by
      exact_mod_cast coveringGridCount_cast_eq (b := b) ha hε0 t
    rw [hcast]
    exact Int.le_ceil _
  have hmul : 2 * a * Real.exp (-b * t) ≤
      (coveringGridCount a b ε t : ℝ) * coveringStepSize a b ε :=
    (div_le_iff₀ hδ).mp hnt_ge
  rw [coveringGridMap]
  refine le_min ?_ ?_
  · linarith
  · linarith

private lemma coveringGridMap_left_lt_right {a b ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε) (t : ℕ)
    {i : ℕ} (hi_lt : i < coveringGridCount a b ε t) :
    -a * Real.exp (-b * t) - coveringStepSize a b ε / 2 +
      (i : ℝ) * coveringStepSize a b ε < a * Real.exp (-b * t) := by
  have hδ := coveringStepSize_pos (a := a) (b := b) hε0
  have hnt_lt : (coveringGridCount a b ε t : ℝ) <
      (2 * a * Real.exp (-b * t)) / coveringStepSize a b ε + 1 := by
    have hcast : (coveringGridCount a b ε t : ℝ) =
        (⌈(2 * a * Real.exp (-b * t)) / coveringStepSize a b ε⌉ : ℝ) := by
      exact_mod_cast coveringGridCount_cast_eq (b := b) ha hε0 t
    rw [hcast]
    exact Int.ceil_lt_add_one _
  have hi_le_sub : (i : ℝ) ≤ (coveringGridCount a b ε t : ℝ) - 1 := by
    have : i + 1 ≤ coveringGridCount a b ε t := hi_lt
    have : (i : ℝ) + 1 ≤ (coveringGridCount a b ε t : ℝ) := by exact_mod_cast this
    linarith
  have h1 : (i : ℝ) * coveringStepSize a b ε ≤
      ((coveringGridCount a b ε t : ℝ) - 1) * coveringStepSize a b ε :=
    mul_le_mul_of_nonneg_right hi_le_sub hδ.le
  have h2 : ((coveringGridCount a b ε t : ℝ) - 1) * coveringStepSize a b ε <
      2 * a * Real.exp (-b * t) :=
    (lt_div_iff₀ hδ).mp (by linarith)
  linarith

/-- Property `(P3)` (`\eqref{teq:p3}`): $f_t(i + 1) - f_t(i) \le \delta$ for
$1 \le i \le n_t - 1$. -/
lemma coveringGridMap_succ_sub_le {a b ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε) (t : ℕ) {i : ℕ}
    (hi_lt : i < coveringGridCount a b ε t) :
    coveringGridMap a b ε t (i + 1) - coveringGridMap a b ε t i ≤ coveringStepSize a b ε := by
  have hleft_lt := coveringGridMap_left_lt_right (b := b) ha hε0 t hi_lt
  have hfi : coveringGridMap a b ε t i =
      -a * Real.exp (-b * t) - coveringStepSize a b ε / 2 + (i : ℝ) * coveringStepSize a b ε :=
    min_eq_left hleft_lt.le
  rw [coveringGridMap, hfi]
  have hsucc_le : min (-a * Real.exp (-b * t) - coveringStepSize a b ε / 2 +
      ((i + 1 : ℕ) : ℝ) * coveringStepSize a b ε) (a * Real.exp (-b * t)) ≤
      -a * Real.exp (-b * t) - coveringStepSize a b ε / 2 +
        ((i + 1 : ℕ) : ℝ) * coveringStepSize a b ε := min_le_left _ _
  push_cast at hsucc_le ⊢
  linarith

/-- Strict step monotonicity of the coordinate grid map: $f_t(i) < f_t(i + 1)$ for
$i < n_t$. -/
lemma coveringGridMap_lt_succ {a b ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε) (t : ℕ) {i : ℕ}
    (hi_lt : i < coveringGridCount a b ε t) :
    coveringGridMap a b ε t i < coveringGridMap a b ε t (i + 1) := by
  have hδ := coveringStepSize_pos (a := a) (b := b) hε0
  have hleft_lt := coveringGridMap_left_lt_right (b := b) ha hε0 t hi_lt
  have hfi : coveringGridMap a b ε t i =
      -a * Real.exp (-b * t) - coveringStepSize a b ε / 2 + (i : ℝ) * coveringStepSize a b ε :=
    min_eq_left hleft_lt.le
  rw [hfi, coveringGridMap]
  refine lt_min ?_ hleft_lt
  push_cast
  linarith

/-- Strict monotonicity of `coveringGridMap` on indices up to $n_t$:
$f_t(i) < f_t(j)$ whenever $i < j \le n_t$. -/
lemma coveringGridMap_lt_of_lt {a b ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε) (t : ℕ) {i j : ℕ}
    (hij : i < j) (hj : j ≤ coveringGridCount a b ε t) :
    coveringGridMap a b ε t i < coveringGridMap a b ε t j := by
  induction j with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | him
    · exact coveringGridMap_lt_succ ha hε0 t (by omega)
    · exact (ih him (by omega)).trans (coveringGridMap_lt_succ ha hε0 t (by omega))

/-- The coordinate grid map $f_t$ is strictly increasing on $\{1, \dots, n_t\}$. -/
lemma coveringGridMap_strictMonoOn {a b ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε) (t : ℕ) :
    StrictMonoOn (coveringGridMap a b ε t) (Set.Icc 1 (coveringGridCount a b ε t)) :=
  fun _ _ _ hj hij ↦ coveringGridMap_lt_of_lt ha hε0 t hij hj.2

/-- The coordinate grid map $f_t$ is injective on $\{1, \dots, n_t\}$. -/
lemma coveringGridMap_injOn {a b ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε) (t : ℕ) :
    Set.InjOn (coveringGridMap a b ε t) (Set.Icc 1 (coveringGridCount a b ε t)) :=
  (coveringGridMap_strictMonoOn ha hε0 t).injOn

lemma coveringGridMap_mem_Icc {a b ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε) (t : ℕ) {i : ℕ}
    (hi_ge : 1 ≤ i) :
    coveringGridMap a b ε t i ∈ Set.Icc (-a * Real.exp (-b * t)) (a * Real.exp (-b * t)) := by
  have hδ := coveringStepSize_pos (a := a) (b := b) hε0
  rw [Set.mem_Icc, coveringGridMap]
  refine ⟨le_min ?_ ?_, min_le_right _ _⟩
  · have hi_r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi_ge
    have : coveringStepSize a b ε ≤ (i : ℝ) * coveringStepSize a b ε := by nlinarith
    linarith
  · have : 0 ≤ a * Real.exp (-b * t) := by positivity
    linarith

/-- One-dimensional interval quantization (`Lemma 3.3`): every $x \in [-a e^{-bt}, a e^{-bt}]$
is within $\delta / 2$ of some grid point $f_t(j + 1)$ with $j \in \{0, \dots, n_t - 1\}$. -/
lemma exists_coveringGridMap_close {a b ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε) (t : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-a * Real.exp (-b * t)) (a * Real.exp (-b * t))) :
    ∃ j : Fin (coveringGridCount a b ε t),
      |coveringGridMap a b ε t ((j : ℕ) + 1) - x| ≤ coveringStepSize a b ε / 2 := by
  set n := coveringGridCount a b ε t
  have hn_pos : 1 ≤ n := coveringGridCount_pos ha hε0 t
  set δ := coveringStepSize a b ε
  have hδ : 0 < δ := coveringStepSize_pos (a := a) (b := b) hε0
  -- Choose the smallest `k < n` such that `x ≤ f_t(k + 1) + δ / 2`
  have hex_k : ∃ k : ℕ, k < n ∧ x ≤ coveringGridMap a b ε t (k + 1) + δ / 2 := by
    refine ⟨n - 1, Nat.sub_lt (lt_of_lt_of_le zero_lt_one hn_pos) zero_lt_one, ?_⟩
    have hsub1 : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
    rw [hsub1]
    have hp2 := coveringGridMap_count_ge (b := b) ha hε0 t
    linarith [hx.2]
  classical
  obtain ⟨k₀, hk₀_lt, hk₀_le, hk₀_min⟩ :
      ∃ k₀ : ℕ, k₀ < n ∧ x ≤ coveringGridMap a b ε t (k₀ + 1) + δ / 2 ∧
        ∀ m < k₀, ¬(m < n ∧ x ≤ coveringGridMap a b ε t (m + 1) + δ / 2) :=
    ⟨Nat.find hex_k, (Nat.find_spec hex_k).1, (Nat.find_spec hex_k).2,
      fun _ hm ↦ Nat.find_min hex_k hm⟩
  refine ⟨⟨k₀, hk₀_lt⟩, ?_⟩
  dsimp only
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  rcases Nat.eq_zero_or_pos k₀ with rfl | hk₀_pos
  · simp only [zero_add]
    have hp1 : coveringGridMap a b ε t 1 ≤ -a * Real.exp (-b * t) + δ / 2 :=
      coveringGridMap_one_le a b ε t
    linarith [hx.1]
  · set m := k₀ - 1
    have hm_succ : m + 1 = k₀ := Nat.sub_add_cancel hk₀_pos
    have hk₀_le' : x ≤ coveringGridMap a b ε t (m + 1 + 1) + δ / 2 := by
      simpa [hm_succ] using hk₀_le
    rw [← hm_succ]
    have hm_lt : m < n := by omega
    have hnot := hk₀_min m (by omega)
    have hgt : coveringGridMap a b ε t (m + 1) + δ / 2 < x := by
      by_contra! hle
      exact hnot ⟨hm_lt, hle⟩
    have hp3 : coveringGridMap a b ε t (m + 1 + 1) - coveringGridMap a b ε t (m + 1) ≤ δ :=
      coveringGridMap_succ_sub_le ha hε0 t (by omega)
    linarith

/-- Multi-index type $\{0, \dots, n_0 - 1\} \times \dots \times \{0, \dots, n_{C_2} - 1\}$. -/
abbrev CoveringIndex (a b ε : ℝ) : Type :=
  ∀ t : Fin (coveringCutoff a b ε + 1), Fin (coveringGridCount a b ε t)

/-- Quantized impulse response $\widetilde{k}_{i_0, \dots, i_{C_2}}[t]$
(`\eqref{eq:cover_def}`). -/
def coveringKernel (a b ε : ℝ) (idx : CoveringIndex a b ε) (t : ℕ) : ℝ :=
  if h : t ≤ coveringCutoff a b ε then
    coveringGridMap a b ε t ((idx ⟨t, Nat.lt_succ_of_le h⟩ : ℕ) + 1)
  else 0

/-- LTI system corresponding to `coveringKernel`. -/
def coveringSystem (a b ε : ℝ) (idx : CoveringIndex a b ε) : CausalLTISystem :=
  CausalLTISystem.ofSummableAbs (coveringKernel a b ε idx) (by
    refine summable_of_ne_finset_zero (s := Finset.range (coveringCutoff a b ε + 1)) fun t ht ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at ht
    simp [coveringKernel, not_le.mpr ht])

@[simp, grind =]
lemma coveringSystem_impulse (a b ε : ℝ) (idx : CoveringIndex a b ε) (t : ℕ) :
    (coveringSystem a b ε idx).impulse t = coveringKernel a b ε idx t :=
  rfl

/-- The finite covering set $\mathcal{M}$ (`Lemma 3.3`). -/
def coveringSet (a b ε : ℝ) : Set CausalLTISystem :=
  Set.range (coveringSystem a b ε)

/-- Every element of $\mathcal{M}$ lies in $\mathcal{C}(a, b)$ (`Lemma 3.3`). -/
theorem coveringSet_subset_ltiDecayClass {a b ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε) :
    coveringSet a b ε ⊆ ltiDecayClass a b := by
  rintro _ ⟨idx, rfl⟩ t
  rw [coveringSystem_impulse, coveringKernel]
  split_ifs with ht
  · have hmem := coveringGridMap_mem_Icc (b := b) ha hε0 t
      (Nat.le_add_left 1 (idx ⟨t, Nat.lt_succ_of_le ht⟩ : ℕ))
    rw [Set.mem_Icc] at hmem
    exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  · simp only [abs_zero]
    positivity

/-- The collection $\mathcal{M}$ is an internal $\epsilon$-covering of $\mathcal{C}(a, b)$
with respect to $\rho$ (`\eqref{eq:quant_iir_final}`). -/
theorem isCover_coveringSet {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε0 : 0 < ε) (hεa : ε < a) :
    Metric.IsCover (Real.toNNReal ε) (ltiDecayClass a b) (coveringSet a b ε) := by
  intro L hL
  set C₂ : ℕ := coveringCutoff a b ε
  have hex : ∀ t : Fin (C₂ + 1),
      ∃ j : Fin (coveringGridCount a b ε t),
        |coveringGridMap a b ε t ((j : ℕ) + 1) - L.impulse t| ≤ coveringStepSize a b ε / 2 := by
    intro t
    have hmem : L.impulse t ∈ Set.Icc (-a * Real.exp (-b * t)) (a * Real.exp (-b * t)) := by
      have h1 := abs_le.mp (hL t)
      exact ⟨by linarith [h1.1], h1.2⟩
    exact exists_coveringGridMap_close ha hε0 t hmem
  choose idx hidx using hex
  refine ⟨coveringSystem a b ε idx, ?_, ?_⟩
  · exact Set.mem_range_self idx
  change edist L (coveringSystem a b ε idx) ≤ _
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hε0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have henv_sum : Summable (fun t : ℕ ↦ a * Real.exp (-b * t)) :=
    summable_exp_neg_mul a b hb
  have hl1 : Summable (fun t : ℕ ↦ |L.impulse t - (coveringSystem a b ε idx).impulse t|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun t ↦ ?_)
      (henv_sum.mul_left 2)
    have h1 := hL t
    have h2 := coveringSet_subset_ltiDecayClass (b := b) ha hε0 ⟨idx, rfl⟩ t
    calc |L.impulse t - (coveringSystem a b ε idx).impulse t|
        ≤ |L.impulse t| + |(coveringSystem a b ε idx).impulse t| := abs_sub _ _
      _ ≤ a * Real.exp (-b * t) + a * Real.exp (-b * t) := add_le_add h1 h2
      _ = 2 * (a * Real.exp (-b * t)) := by ring
  calc dist L (coveringSystem a b ε idx)
      ≤ ∑' t : ℕ, |L.impulse t - (coveringSystem a b ε idx).impulse t| :=
        L.dist_le_tsum_abs _ hl1
    _ = (∑ t ∈ Finset.range (C₂ + 1), |L.impulse t - (coveringSystem a b ε idx).impulse t|) +
          ∑' t : ℕ, |L.impulse (t + (C₂ + 1)) -
            (coveringSystem a b ε idx).impulse (t + (C₂ + 1))| :=
        (hl1.sum_add_tsum_nat_add (C₂ + 1)).symm
    _ ≤ ((C₂ + 1 : ℕ) : ℝ) * (coveringStepSize a b ε / 2) +
          ∑' t : ℕ, a * Real.exp (-b * ((t + (C₂ + 1) : ℕ) : ℝ)) := by
        refine add_le_add ?_ ?_
        · calc ∑ t ∈ Finset.range (C₂ + 1), |L.impulse t - (coveringSystem a b ε idx).impulse t|
              ≤ ∑ _t ∈ Finset.range (C₂ + 1), coveringStepSize a b ε / 2 := by
                refine Finset.sum_le_sum fun t ht ↦ ?_
                have ht_le : t ≤ C₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
                rw [coveringSystem_impulse, coveringKernel]
                split_ifs with hle
                · rw [abs_sub_comm]
                  exact hidx ⟨t, Nat.lt_succ_of_le ht_le⟩
                · exact absurd ht_le hle
            _ = ((C₂ + 1 : ℕ) : ℝ) * (coveringStepSize a b ε / 2) := by
                simp [Finset.sum_const, nsmul_eq_mul]
        · refine Summable.tsum_le_tsum (fun t ↦ ?_)
            (hl1.comp_injective (add_left_injective (C₂ + 1)))
            (henv_sum.comp_injective (add_left_injective (C₂ + 1)))
          have hgt : ¬(t + (C₂ + 1) ≤ C₂) := by omega
          rw [coveringSystem_impulse, coveringKernel]
          split_ifs with hle
          · exact absurd hle hgt
          · rw [sub_zero]
            exact hL (t + (C₂ + 1))
    _ ≤ ε / 2 + ε / 2 := by
        refine add_le_add ?_ ?_
        · rw [coveringStepSize]
          push_cast
          dsimp only [C₂]
          have hpos : (0 : ℝ) < (coveringCutoff a b ε : ℝ) + 1 := by positivity
          field_simp [hpos.ne']
          norm_num
        · have hgeom_sum : ∑' t : ℕ, a * Real.exp (-b * ((t + (C₂ + 1) : ℕ) : ℝ)) =
              a * Real.exp (-b * ((C₂ + 1 : ℕ) : ℝ)) / (1 - Real.exp (-b)) := by
            have hlt : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
            have hfactor : (fun t : ℕ ↦ a * Real.exp (-b * ((t + (C₂ + 1) : ℕ) : ℝ))) =
                fun t : ℕ ↦ (a * Real.exp (-b * ((C₂ + 1 : ℕ) : ℝ))) * (Real.exp (-b)) ^ t := by
              ext t
              rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
              congr 2
              push_cast
              ring
            rw [hfactor, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hlt,
              div_eq_mul_inv]
          rw [hgeom_sum]
          have h1eb_pos := one_sub_exp_neg_pos hb
          have hC2_gt :
              (1 / b) * Real.log ((2 * a) / (ε * (1 - Real.exp (-b)))) - 1 < (C₂ : ℝ) := by
            have hc := coveringCutoff_cast_real_eq hb hε0 hεa
            dsimp [C₂]
            rw [hc]
            have hfl := Int.sub_one_lt_floor
              ((1 / b) * Real.log ((2 * a) / (ε * (1 - Real.exp (-b)))))
            linarith
          have hexp_le : Real.exp (-b * ((C₂ + 1 : ℕ) : ℝ)) ≤
              ε * (1 - Real.exp (-b)) / (2 * a) := by
            have hbt_ge : Real.log ((2 * a) / (ε * (1 - Real.exp (-b)))) ≤
                b * ((C₂ + 1 : ℕ) : ℝ) := by
              push_cast
              have h1 :
                  (1 / b) * Real.log ((2 * a) / (ε * (1 - Real.exp (-b)))) ≤ (C₂ : ℝ) + 1 := by
                linarith
              have h2 := mul_le_mul_of_nonneg_left h1 hb.le
              rwa [one_div, mul_inv_cancel_left₀ hb.ne'] at h2
            have hpos : 0 < (2 * a) / (ε * (1 - Real.exp (-b))) := by positivity
            calc Real.exp (-b * ((C₂ + 1 : ℕ) : ℝ))
                ≤ Real.exp (-Real.log ((2 * a) / (ε * (1 - Real.exp (-b))))) :=
                  Real.exp_le_exp.mpr (by linarith)
              _ = (Real.exp (Real.log ((2 * a) / (ε * (1 - Real.exp (-b))))))⁻¹ :=
                  Real.exp_neg _
              _ = ((2 * a) / (ε * (1 - Real.exp (-b))))⁻¹ := by
                  rw [Real.exp_log hpos]
              _ = ε * (1 - Real.exp (-b)) / (2 * a) := inv_div _ _
          rw [div_le_div_iff₀ h1eb_pos (by norm_num)]
          calc a * Real.exp (-b * ((C₂ + 1 : ℕ) : ℝ)) * 2
              ≤ a * (ε * (1 - Real.exp (-b)) / (2 * a)) * 2 := by
                gcongr
            _ = ε * (1 - Real.exp (-b)) := by
                field_simp [ha.ne']
    _ = ε := add_halves ε

/-- Cardinality upper bound $N_\epsilon \le \prod_{t=0}^{C_2} n_t$ for `coveringSet a b ε`. -/
theorem encard_coveringSet_le (a b ε : ℝ) :
    (coveringSet a b ε).encard ≤
      ((∏ t ∈ Finset.range (coveringCutoff a b ε + 1), coveringGridCount a b ε t : ℕ) : ℕ∞) := by
  classical
  have hrange : Set.range (coveringSystem a b ε) =
      (Finset.univ.image (coveringSystem a b ε) : Set CausalLTISystem) := by
    ext x
    simp
  rw [coveringSet, hrange, Set.encard_coe_eq_coe_finsetCard]
  refine Nat.cast_le.mpr (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_pi,
    ← Fin.prod_univ_eq_prod_range (coveringGridCount a b ε)]
  exact le_of_eq (Finset.prod_congr rfl fun t _ ↦ Fintype.card_fin _)

/-- Injectivity of the covering system parametrization `coveringSystem a b ε`. -/
theorem coveringSystem_injective {a b ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε) :
    Function.Injective (coveringSystem a b ε) := by
  intro idx₁ idx₂ heq
  funext t
  apply Fin.ext
  have ht_le : (t : ℕ) ≤ coveringCutoff a b ε := Nat.lt_succ_iff.mp t.2
  have h0 := congrArg (fun L : CausalLTISystem ↦ L.impulse t) heq
  simp only [coveringSystem_impulse, coveringKernel, ht_le, ↓reduceDIte] at h0
  have h1 : (idx₁ t : ℕ) + 1 ∈ Set.Icc 1 (coveringGridCount a b ε t) :=
    ⟨Nat.le_add_left 1 _, Nat.succ_le_of_lt (idx₁ t).2⟩
  have h2 : (idx₂ t : ℕ) + 1 ∈ Set.Icc 1 (coveringGridCount a b ε t) :=
    ⟨Nat.le_add_left 1 _, Nat.succ_le_of_lt (idx₂ t).2⟩
  exact Nat.add_right_cancel (coveringGridMap_injOn ha hε0 t h1 h2 h0)

/-- Exact cardinality $N_\epsilon = \prod_{t=0}^{C_2} n_t$ of the covering set
$\mathcal{M}$ (`Lemma 3.3`, `main.tex:440`). -/
theorem encard_coveringSet {a b ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε) :
    (coveringSet a b ε).encard =
      ((∏ t ∈ Finset.range (coveringCutoff a b ε + 1), coveringGridCount a b ε t : ℕ) : ℕ∞) := by
  rw [coveringSet, (coveringSystem_injective ha hε0).encard_range,
    ENat.card_eq_coe_fintype_card, Fintype.card_pi]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range (coveringGridCount a b ε)]
  exact Finset.prod_congr rfl fun t _ ↦ Fintype.card_fin _

/-! ### Non-Asymptotic Covering Entropy Upper Bound (`\eqref{eq:cover_precise}`) -/

/-- Constant $K_1(b) := \frac{1}{b} \log\left(\frac{2}{1 - e^{-b}}\right)$ (`Lemma 3.3`). -/
def coverConstK1 (b : ℝ) : ℝ :=
  (1 / b) * Real.log (2 / (1 - Real.exp (-b)))

lemma coverConstK1_def (b : ℝ) :
    coverConstK1 b = (1 / b) * Real.log (2 / (1 - Real.exp (-b))) :=
  rfl

/-- Constant $K_2(b) := -\frac{\gamma b}{2} K_1(b) + \frac{\gamma b}{2} + 2$ (`Lemma 3.3`). -/
def coverConstK2 (b : ℝ) : ℝ :=
  -(gammaConst * b / 2) * coverConstK1 b + gammaConst * b / 2 + 2

/-- Constant $K_3(b) := K_1(b) + 1$ (`Lemma 3.3`). -/
def coverConstK3 (b : ℝ) : ℝ :=
  coverConstK1 b + 1

lemma coverConstK3_def (b : ℝ) :
    coverConstK3 b = coverConstK1 b + 1 :=
  rfl

/-- Constant $K_4(b) := \frac{1}{b} K_2(b) + \frac{\gamma}{2} K_3(b)$ (`Lemma 3.3`). -/
def coverConstK4 (b : ℝ) : ℝ :=
  (1 / b) * coverConstK2 b + (gammaConst / 2) * coverConstK3 b

/-- Constant $K_5(a, b) := \frac{\gamma}{b} \log(a) + \gamma K_3(b)$ (`Lemma 3.3`). -/
def coverConstK5 (a b : ℝ) : ℝ :=
  (gammaConst / b) * Real.log a + gammaConst * coverConstK3 b

/-- Constant $K_6(a, b) := K_4(b) \log(a) + K_3(b) K_2(b)$ (`Lemma 3.3`). -/
def coverConstK6 (a b : ℝ) : ℝ :=
  coverConstK4 b * Real.log a + coverConstK3 b * coverConstK2 b

private lemma grid_ratio_ge_one {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε0 : 0 < ε) (hεa : ε < a) {t : ℕ} (ht : t ≤ coveringCutoff a b ε) :
    1 ≤ (2 * a * Real.exp (-b * t)) / coveringStepSize a b ε := by
  set C₂ : ℕ := coveringCutoff a b ε
  rcases Nat.eq_zero_or_pos C₂ with hC2_0 | hC2_pos
  · have ht0 : t = 0 := by omega
    subst ht0
    rw [coveringStepSize]
    change 1 ≤ 2 * a * Real.exp (-b * (0 : ℕ)) / (ε / ((C₂ : ℝ) + 1))
    rw [hC2_0]
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, zero_add, div_one, one_le_div hε0]
    linarith
  · have hC2_le : (C₂ : ℝ) ≤ (1 / b) * Real.log ((2 * a) / (ε * (1 - Real.exp (-b)))) := by
      rw [coveringCutoff_cast_real_eq hb hε0 hεa]
      exact Int.floor_le _
    have hbt_le : b * (t : ℝ) ≤ Real.log ((2 * a) / (ε * (1 - Real.exp (-b)))) := by
      have h1 : (t : ℝ) ≤ (1 / b) * Real.log ((2 * a) / (ε * (1 - Real.exp (-b)))) :=
        (Nat.cast_le.mpr ht).trans hC2_le
      have h2 := mul_le_mul_of_nonneg_left h1 hb.le
      rwa [one_div, mul_inv_cancel_left₀ hb.ne'] at h2
    have h1eb_pos := one_sub_exp_neg_pos hb
    have hexp_ge : ε * (1 - Real.exp (-b)) / (2 * a) ≤ Real.exp (-b * (t : ℝ)) := by
      have hpos : 0 < (2 * a) / (ε * (1 - Real.exp (-b))) := by positivity
      calc ε * (1 - Real.exp (-b)) / (2 * a)
          = ((2 * a) / (ε * (1 - Real.exp (-b))))⁻¹ := (inv_div _ _).symm
        _ = (Real.exp (Real.log ((2 * a) / (ε * (1 - Real.exp (-b))))))⁻¹ := by
            rw [Real.exp_log hpos]
        _ = Real.exp (-Real.log ((2 * a) / (ε * (1 - Real.exp (-b))))) :=
            (Real.exp_neg _).symm
        _ ≤ Real.exp (-b * (t : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have hnum_ge : ε * (1 - Real.exp (-b)) ≤ 2 * a * Real.exp (-b * (t : ℝ)) := by
      have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * a)).mp hexp_ge
      linarith
    rw [coveringStepSize, div_div_eq_mul_div, one_le_div hε0]
    have hprod_ge : ε * ((1 - Real.exp (-b)) * ((C₂ : ℝ) + 1)) ≤
        2 * a * Real.exp (-b * (t : ℝ)) * ((C₂ : ℝ) + 1) := by
      calc ε * ((1 - Real.exp (-b)) * ((C₂ : ℝ) + 1))
          = (ε * (1 - Real.exp (-b))) * ((C₂ : ℝ) + 1) := by ring
        _ ≤ (2 * a * Real.exp (-b * (t : ℝ))) * ((C₂ : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hnum_ge (by positivity)
    suffices hkey : 1 ≤ (1 - Real.exp (-b)) * ((C₂ : ℝ) + 1) by nlinarith
    by_cases hb_ge : Real.log 2 ≤ b
    · have hexp_le_half : Real.exp (-b) ≤ 1 / 2 := by
        calc Real.exp (-b) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
          _ = (2 : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]
          _ = 1 / 2 := by norm_num
      have hC2_ge2 : (2 : ℝ) ≤ (C₂ : ℝ) + 1 := by
        have : (1 : ℝ) ≤ (C₂ : ℝ) := by exact_mod_cast hC2_pos
        linarith
      nlinarith
    · push Not at hb_ge
      set u : ℝ := 1 - Real.exp (-b)
      have hu_pos : 0 < u := h1eb_pos
      have hu_lt_half : u < 1 / 2 := by
        have hexp_gt_half : 1 / 2 < Real.exp (-b) := by
          calc 1 / 2 = Real.exp (-Real.log 2) := by
                rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
            _ < Real.exp (-b) := Real.exp_lt_exp.mpr (by linarith)
        dsimp [u]; linarith
      have hb_eq_log : b = Real.log (1 / (1 - u)) := by
        have h1u : 1 - u = Real.exp (-b) := by dsimp [u]; ring
        rw [h1u, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
      have hC2_gt : (1 / b) * Real.log (2 / u) < (C₂ : ℝ) + 1 := by
        have h1 : (1 / b) * Real.log ((2 * a) / (ε * u)) < (C₂ : ℝ) + 1 := by
          rw [coveringCutoff_cast_real_eq hb hε0 hεa]
          exact Int.lt_floor_add_one _
        have hgt : 2 / u < (2 * a) / (ε * u) := by
          rw [div_lt_div_iff₀ hu_pos (mul_pos hε0 hu_pos)]
          nlinarith
        have hlog_lt : Real.log (2 / u) < Real.log ((2 * a) / (ε * u)) :=
          Real.log_lt_log (by positivity) hgt
        exact (mul_lt_mul_of_pos_left hlog_lt (one_div_pos.mpr hb)).trans h1
      suffices hbu : b ≤ u * Real.log (2 / u) by
        have h1 : 1 ≤ u * ((1 / b) * Real.log (2 / u)) := by
          have := (one_le_div hb).mpr hbu
          calc 1 ≤ (u * Real.log (2 / u)) / b := this
            _ = u * ((1 / b) * Real.log (2 / u)) := by ring
        nlinarith [mul_lt_mul_of_pos_left hC2_gt hu_pos]
      by_cases hu_le : u ≤ 37 / 100
      · have hb_le1 : b ≤ (100 / 63) * u := by
          rw [hb_eq_log]
          have h1u_pos : 0 < 1 - u := by linarith
          have hlog_le := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1u_pos)
          have hsub_le : 1 / (1 - u) - 1 ≤ (100 / 63) * u := by
            rw [div_sub_one h1u_pos.ne', div_le_iff₀ h1u_pos]
            nlinarith
          linarith
        have hlog2u_ge : (8 / 5 : ℝ) ≤ Real.log (2 / u) := by
          have hexp_le : Real.exp (8 / 5) ≤ 2 / u := by
            have h1 : Real.exp (4 / 5) ≤ 9 / 4 := by
              have hbnd := Real.exp_bound (x := 4 / 5) (by norm_num) (n := 4) (by norm_num)
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
                Nat.cast_one, pow_zero, div_one, pow_one, Nat.cast_ofNat] at hbnd
              rw [abs_le] at hbnd
              linarith
            calc Real.exp (8 / 5) = Real.exp (4 / 5) * Real.exp (4 / 5) := by
                  rw [← Real.exp_add]; norm_num
              _ ≤ (9 / 4) * (9 / 4) := mul_self_le_mul_self (Real.exp_nonneg _) h1
              _ ≤ 2 / u := by rw [le_div_iff₀ hu_pos]; linarith
          calc (8 / 5 : ℝ) = Real.log (Real.exp (8 / 5)) := (Real.log_exp _).symm
            _ ≤ Real.log (2 / u) := Real.log_le_log (Real.exp_pos _) hexp_le
        nlinarith
      · push Not at hu_le
        set v : ℝ := 1 / 2 - u
        have hv_pos : 0 < v := by dsimp [v]; linarith
        have hv_lt : v < 13 / 100 := by dsimp [v]; linarith
        have hu_sub : u = 1 / 2 - v := by dsimp [v]; ring
        have h1u_sub : 1 - u = 1 / 2 + v := by dsimp [v]; ring
        have hb_v : b = Real.log 2 - Real.log (1 + 2 * v) := by
          rw [hb_eq_log, h1u_sub]
          have harg : 1 / (1 / 2 + v) = 2 / (1 + 2 * v) := by
            field_simp [show 1 / 2 + v ≠ 0 by linarith, show 1 + 2 * v ≠ 0 by linarith]
          rw [harg, Real.log_div (by norm_num) (by linarith)]
        have h2u_v : Real.log (2 / u) = 2 * Real.log 2 - Real.log (1 - 2 * v) := by
          rw [hu_sub]
          have harg : 2 / (1 / 2 - v) = 2 ^ 2 / (1 - 2 * v) := by
            field_simp [show 1 / 2 - v ≠ 0 by linarith, show 1 - 2 * v ≠ 0 by linarith]
          rw [harg, Real.log_div (by norm_num) (by linarith), Real.log_pow]
          norm_num
        rw [hb_v, h2u_v, hu_sub]
        have hlog_neg : Real.log (1 - 2 * v) ≤ -2 * v := by
          have := Real.log_le_sub_one_of_pos (show 0 < 1 - 2 * v by linarith)
          linarith
        have hlog_pos : 2 * v - 4 * v ^ 2 ≤ Real.log (1 + 2 * v) := by
          have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + 2 * v)⁻¹ by positivity)
          rw [Real.log_inv] at h1
          have h2 : 2 * v - 4 * v ^ 2 ≤ 1 - (1 + 2 * v)⁻¹ := by
            rw [← one_div, one_sub_div (by linarith : 1 + 2 * v ≠ 0),
              le_div_iff₀ (by linarith : 0 < 1 + 2 * v)]
            nlinarith [sq_nonneg v]
          linarith
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos zero_lt_two
          linarith
        have hdiff : (1 / 2 - v) * (2 * Real.log 2 - Real.log (1 - 2 * v)) -
            (Real.log 2 - Real.log (1 + 2 * v)) =
            Real.log (1 + 2 * v) + (1 / 2 - v) * (-Real.log (1 - 2 * v)) -
              2 * v * Real.log 2 := by ring
        have hprod1 : (1 / 2 - v) * (2 * v) ≤ (1 / 2 - v) * (-Real.log (1 - 2 * v)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have hprod2 : 2 * v * Real.log 2 ≤ 2 * v * 1 :=
          mul_le_mul_of_nonneg_left hlog2_le1 (by positivity)
        nlinarith [sq_nonneg v]

private lemma covering_secondFactor_nonneg {a b ε : ℝ} (hb : 0 < b)
    (hε0 : 0 < ε) (hεa : ε < a) :
    0 ≤ (gammaConst / 2) * Real.log (a / ε) +
      gammaConst * Real.log ((coveringCutoff a b ε : ℝ) + 1) + coverConstK2 b := by
  set C₂ : ℕ := coveringCutoff a b ε
  have h1eb_pos := one_sub_exp_neg_pos hb
  have hlog_ae_nonneg : 0 ≤ Real.log (a / ε) :=
    Real.log_nonneg ((one_lt_div hε0).mpr hεa).le
  have hK2_eq : coverConstK2 b = -(gammaConst / 2) * Real.log (2 / (1 - Real.exp (-b))) +
      gammaConst * b / 2 + 2 := by
    rw [coverConstK2, coverConstK1]
    field_simp [hb.ne']
  rw [hK2_eq]
  by_cases hb1 : 1 ≤ b
  · have hexp_le : Real.exp (-b) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hexp_neg1_lt : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    have hratio_lt4 : 2 / (1 - Real.exp (-b)) < 4 := by
      rw [div_lt_iff₀ h1eb_pos]
      linarith
    have hlog_lt : (gammaConst / 2) * Real.log (2 / (1 - Real.exp (-b))) < 1 := by
      have h1 : Real.log (2 / (1 - Real.exp (-b))) < 2 * Real.log 2 := by
        calc Real.log (2 / (1 - Real.exp (-b)))
            < Real.log 4 := Real.log_lt_log (by positivity) hratio_lt4
          _ = Real.log (2 ^ 2) := by norm_num
          _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have h2 : (gammaConst / 2) * (2 * Real.log 2) = 1 := by
        have : gammaConst * Real.log 2 = 1 := by
          rw [← logb_two_eq_gammaConst_mul_log, Real.logb_self_eq_one (by norm_num)]
        linarith
      nlinarith [gammaConst_pos]
    have hC2_ge1 : (1 : ℝ) ≤ (C₂ : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (C₂ : ℝ) := Nat.cast_nonneg C₂
      linarith
    have hlogC2 : 0 ≤ gammaConst * Real.log ((C₂ : ℝ) + 1) :=
      mul_nonneg gammaConst_pos.le (Real.log_nonneg hC2_ge1)
    nlinarith [gammaConst_pos]
  · push Not at hb1
    have h1eb_gt_half_b : b / 2 < 1 - Real.exp (-b) := by
      have hinv_le : (Real.exp b)⁻¹ ≤ (1 + b)⁻¹ :=
        inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp b])
      have h1b_gt : b / 2 < 1 - (1 + b)⁻¹ := by
        rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', inv_lt_comm₀ (by linarith) (by linarith)]
        rw [inv_lt_iff_one_lt_mul₀ (by linarith)]
        nlinarith
      rw [Real.exp_neg]
      linarith
    have hC2_gt_inv_b : 1 / b < (C₂ : ℝ) + 1 := by
      have h1 : (1 / b) * Real.log ((2 * a) / (ε * (1 - Real.exp (-b)))) < (C₂ : ℝ) + 1 := by
        rw [coveringCutoff_cast_real_eq hb hε0 hεa]
        exact Int.lt_floor_add_one _
      have hgt3 : 3 < (2 * a) / (ε * (1 - Real.exp (-b))) := by
        have hexp_lt : Real.exp (-1) < Real.exp (-b) := Real.exp_lt_exp.mpr (by linarith)
        have hexp1_gt : (1 : ℝ) / 3 < Real.exp (-1) := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
        rw [lt_div_iff₀ (mul_pos hε0 h1eb_pos)]
        nlinarith
      have hlog_gt1 : 1 < Real.log ((2 * a) / (ε * (1 - Real.exp (-b)))) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
          _ < Real.log ((2 * a) / (ε * (1 - Real.exp (-b)))) :=
              Real.log_lt_log (by norm_num) hgt3
      have h2 : 1 / b < (1 / b) * Real.log ((2 * a) / (ε * (1 - Real.exp (-b)))) := by
        nlinarith [one_div_pos.mpr hb]
      linarith
    have hlogC2 : -gammaConst * Real.log b < gammaConst * Real.log ((C₂ : ℝ) + 1) := by
      have h1 : Real.log (1 / b) < Real.log ((C₂ : ℝ) + 1) :=
        Real.log_lt_log (one_div_pos.mpr hb) hC2_gt_inv_b
      rw [one_div, Real.log_inv] at h1
      nlinarith [gammaConst_pos]
    have hratio_lt : 2 / (1 - Real.exp (-b)) < 4 / b := by
      rw [div_lt_div_iff₀ h1eb_pos hb]
      linarith
    have hlog_ratio : (gammaConst / 2) * Real.log (2 / (1 - Real.exp (-b))) <
        1 - (gammaConst / 2) * Real.log b := by
      have h1 : Real.log (2 / (1 - Real.exp (-b))) < 2 * Real.log 2 - Real.log b := by
        calc Real.log (2 / (1 - Real.exp (-b)))
            < Real.log (4 / b) := Real.log_lt_log (by positivity) hratio_lt
          _ = Real.log 4 - Real.log b := Real.log_div (by norm_num) hb.ne'
          _ = 2 * Real.log 2 - Real.log b := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have h2 : (gammaConst / 2) * (2 * Real.log 2) = 1 := by
        have : gammaConst * Real.log 2 = 1 := by
          rw [← logb_two_eq_gammaConst_mul_log, Real.logb_self_eq_one (by norm_num)]
        linarith
      nlinarith [gammaConst_pos]
    have hlogb_neg : Real.log b < 0 := Real.log_neg hb hb1
    nlinarith [gammaConst_pos]

private lemma covering_poly_expand {a b ε x : ℝ} (ha : 0 < a) (hb : 0 < b) (hε0 : 0 < ε) :
    ((1 / b) * Real.log (a / ε) + coverConstK3 b) *
      ((gammaConst / 2) * Real.log (a / ε) + gammaConst * x + coverConstK2 b) =
    (gammaConst / (2 * b)) * (Real.log (a / ε)) ^ 2 +
    (gammaConst / b) * Real.log (1 / ε) * x +
    coverConstK4 b * Real.log (1 / ε) +
    coverConstK5 a b * x +
    coverConstK6 a b := by
  have hlog_ae_split : Real.log (a / ε) = Real.log a + Real.log (1 / ε) := by
    rw [div_eq_mul_one_div, Real.log_mul ha.ne' (one_div_pos.mpr hε0).ne']
  simp only [coverConstK4, coverConstK5, coverConstK6]
  rw [hlog_ae_split]
  field_simp [hb.ne']
  ring

/-- Non-asymptotic upper bound (`\eqref{eq:cover_precise}`) on $\log_2 N_\epsilon$:
$$\log_2 \left(\prod_{t=0}^{C_2} n_t\right) \le
\frac{\gamma}{2b} \left(\log\left(\frac{a}{\epsilon}\right)\right)^2 +
\frac{\gamma}{b}\log\left(\frac{1}{\epsilon}\right)\log(C_2 + 1) +
K_4(b)\log\left(\frac{1}{\epsilon}\right) + K_5(a, b)\log(C_2 + 1) + K_6(a, b).$$ -/
theorem logb_card_coveringSet_le {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε0 : 0 < ε) (hεa : ε < a) :
    Real.logb 2 (∏ t ∈ Finset.range (coveringCutoff a b ε + 1), coveringGridCount a b ε t : ℕ) ≤
      (gammaConst / (2 * b)) * (Real.log (a / ε)) ^ 2 +
      (gammaConst / b) * Real.log (1 / ε) * Real.log ((coveringCutoff a b ε : ℝ) + 1) +
      coverConstK4 b * Real.log (1 / ε) +
      coverConstK5 a b * Real.log ((coveringCutoff a b ε : ℝ) + 1) +
      coverConstK6 a b := by
  set C₂ : ℕ := coveringCutoff a b ε
  set δ : ℝ := coveringStepSize a b ε
  have hδ : 0 < δ := coveringStepSize_pos (a := a) (b := b) hε0
  have hprod_ne : ∀ t ∈ Finset.range (C₂ + 1), (coveringGridCount a b ε t : ℝ) ≠ 0 :=
    fun t _ ↦ (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (coveringGridCount_pos ha hε0 t))).ne'
  rw [Nat.cast_prod, Real.logb_prod (Finset.range (C₂ + 1)) _ hprod_ne]
  have hterm_le : ∀ t ∈ Finset.range (C₂ + 1),
      Real.logb 2 (coveringGridCount a b ε t : ℝ) ≤
        -b * gammaConst * (t : ℝ) + (gammaConst * Real.log (a / δ) + 2) := by
    intro t ht
    have ht_le : t ≤ C₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    set x : ℝ := (2 * a * Real.exp (-b * t)) / δ
    have hx_ge1 : 1 ≤ x := grid_ratio_ge_one ha hb hε0 hεa ht_le
    have hcast : (coveringGridCount a b ε t : ℝ) = (⌈x⌉ : ℝ) := by
      exact_mod_cast coveringGridCount_cast_eq (b := b) ha hε0 t
    rw [hcast]
    have hceil_le : (⌈x⌉ : ℝ) ≤ 2 * x := by
      have := Int.ceil_lt_add_one x
      linarith
    calc Real.logb 2 (⌈x⌉ : ℝ)
        ≤ Real.logb 2 (2 * x) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hceil_le
      _ = 1 + Real.logb 2 x := by
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
      _ = 1 + gammaConst * Real.log x := by rw [logb_two_eq_gammaConst_mul_log]
      _ = -b * gammaConst * (t : ℝ) + (gammaConst * Real.log (a / δ) + 2) := by
          have hx_eq : x = 2 * (a / δ) * Real.exp (-b * (t : ℝ)) := by
            dsimp [x]; ring
          rw [hx_eq, Real.log_mul (by positivity) (Real.exp_ne_zero _),
            Real.log_mul (by norm_num) (div_pos ha hδ).ne', Real.log_exp]
          have hlog2_eq : gammaConst * Real.log 2 = 1 := by
            rw [← logb_two_eq_gammaConst_mul_log, Real.logb_self_eq_one (by norm_num)]
          calc 1 + gammaConst * (Real.log 2 + Real.log (a / δ) + -b * (t : ℝ))
              = -b * gammaConst * (t : ℝ) + gammaConst * Real.log (a / δ) + 1 +
                  gammaConst * Real.log 2 := by ring
            _ = -b * gammaConst * (t : ℝ) + (gammaConst * Real.log (a / δ) + 2) := by
                rw [hlog2_eq]; ring
  have hsum_le : ∑ t ∈ Finset.range (C₂ + 1), Real.logb 2 (coveringGridCount a b ε t : ℝ) ≤
      ∑ t ∈ Finset.range (C₂ + 1),
        (-b * gammaConst * (t : ℝ) + (gammaConst * Real.log (a / δ) + 2)) :=
    Finset.sum_le_sum hterm_le
  have hnat_sum : (∑ t ∈ Finset.range (C₂ + 1), (t : ℝ)) = (C₂ : ℝ) * ((C₂ : ℝ) + 1) / 2 := by
    have h2 : (∑ t ∈ Finset.range (C₂ + 1), t) * 2 = (C₂ + 1) * C₂ :=
      Finset.sum_range_id_mul_two (C₂ + 1)
    have h2r : ((∑ t ∈ Finset.range (C₂ + 1), t : ℕ) : ℝ) * 2 =
        ((C₂ + 1 : ℕ) : ℝ) * (C₂ : ℝ) := by exact_mod_cast h2
    push_cast at h2r
    linarith
  have hsum_eval : ∑ t ∈ Finset.range (C₂ + 1),
      (-b * gammaConst * (t : ℝ) + (gammaConst * Real.log (a / δ) + 2)) =
      ((C₂ : ℝ) + 1) * (gammaConst * Real.log (a / ε) +
        gammaConst * Real.log ((C₂ : ℝ) + 1) - (gammaConst * b / 2) * (C₂ : ℝ) + 2) := by
    dsimp only [C₂]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hnat_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_add_one]
    have hlog_ad :
        Real.log (a / δ) = Real.log (a / ε) + Real.log ((coveringCutoff a b ε : ℝ) + 1) := by
      have had : a / δ = (a / ε) * ((coveringCutoff a b ε : ℝ) + 1) := by
        dsimp [δ, coveringStepSize]
        field_simp [hε0.ne']
      rw [had, Real.log_mul (div_pos ha hε0).ne' (by positivity)]
    rw [hlog_ad]
    ring
  have h1eb_pos := one_sub_exp_neg_pos hb
  have hC2_bounds : (1 / b) * Real.log (a / ε) + coverConstK1 b - 1 ≤ (C₂ : ℝ) ∧
      (C₂ : ℝ) ≤ (1 / b) * Real.log (a / ε) + coverConstK1 b := by
    have hlog_split : (1 / b) * Real.log ((2 * a) / (ε * (1 - Real.exp (-b)))) =
        (1 / b) * Real.log (a / ε) + coverConstK1 b := by
      have harg : (2 * a) / (ε * (1 - Real.exp (-b))) = (a / ε) * (2 / (1 - Real.exp (-b))) := by
        field_simp [hε0.ne', h1eb_pos.ne']
      rw [harg, Real.log_mul (div_pos ha hε0).ne' (by positivity), coverConstK1]
      ring
    rw [coveringCutoff_cast_real_eq hb hε0 hεa, hlog_split]
    exact ⟨(Int.sub_one_lt_floor _).le, Int.floor_le _⟩
  have hC2_pos : 0 < (C₂ : ℝ) + 1 := by positivity
  have hstep1 : ((C₂ : ℝ) + 1) * (gammaConst * Real.log (a / ε) +
      gammaConst * Real.log ((C₂ : ℝ) + 1) - (gammaConst * b / 2) * (C₂ : ℝ) + 2) ≤
      ((C₂ : ℝ) + 1) * ((gammaConst / 2) * Real.log (a / ε) +
        gammaConst * Real.log ((C₂ : ℝ) + 1) + coverConstK2 b) := by
    refine mul_le_mul_of_nonneg_left ?_ hC2_pos.le
    have hmul_b : (gammaConst * b / 2) * ((1 / b) * Real.log (a / ε) + coverConstK1 b - 1) ≤
        (gammaConst * b / 2) * (C₂ : ℝ) :=
      mul_le_mul_of_nonneg_left hC2_bounds.1
        (mul_nonneg (mul_nonneg gammaConst_pos.le hb.le) (by norm_num))
    have hcancel : (gammaConst * b / 2) * ((1 / b) * Real.log (a / ε) + coverConstK1 b - 1) =
        (gammaConst / 2) * Real.log (a / ε) + (gammaConst * b / 2) * coverConstK1 b -
          gammaConst * b / 2 := by
      field_simp [hb.ne']
    rw [coverConstK2]
    linarith
  have hC2_upper : (C₂ : ℝ) + 1 ≤ (1 / b) * Real.log (a / ε) + coverConstK3 b := by
    rw [coverConstK3]
    linarith [hC2_bounds.2]
  have hstep2 : ((C₂ : ℝ) + 1) * ((gammaConst / 2) * Real.log (a / ε) +
      gammaConst * Real.log ((C₂ : ℝ) + 1) + coverConstK2 b) ≤
      ((1 / b) * Real.log (a / ε) + coverConstK3 b) *
        ((gammaConst / 2) * Real.log (a / ε) +
          gammaConst * Real.log ((C₂ : ℝ) + 1) + coverConstK2 b) :=
    mul_le_mul_of_nonneg_right hC2_upper (covering_secondFactor_nonneg hb hε0 hεa)
  have hexpand := covering_poly_expand (x := Real.log ((C₂ : ℝ) + 1)) ha hb hε0
  linarith

end CoveringConstruction

/-! ### Source Erratum for the Ceiling–Logarithm Inequality (`main.tex:451`) -/

/-- **Erratum disproof** (`main.tex:451`, `arXiv:2211.15466v1`):
the side claim $\log_2(\lceil x \rceil) \le \lceil \log_2(x) \rceil$ for all $x > 0$ fails at
$x = 1/2$ (where $\log_2(\lceil 1/2 \rceil) = 0 > -1 = \lceil \log_2(1/2) \rceil$). -/
theorem not_logb_ceil_le_ceil_logb_forall_pos :
    ¬ ∀ x : ℝ, 0 < x → Real.logb 2 (⌈x⌉ : ℝ) ≤ (⌈Real.logb 2 x⌉ : ℝ) := by
  intro h
  have h1 := h (1 / 2) (by norm_num)
  have hceil : ⌈(1 / 2 : ℝ)⌉ = 1 :=
    Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  rw [hceil, hlog] at h1
  norm_num at h1

/-- **Erratum sharp repair** (`main.tex:451`, `arXiv:2211.15466v1`):
for $x > 0$, $\log_2(\lceil x \rceil) \le \lceil \log_2(x) \rceil$ holds if and only if
$x > 1/2$. In the proof of Lemma 3.3, $x = 2 a e^{-bt} / \delta \ge 1 > 1/2$, so
`\eqref{teq:ceilBoundLog}` and all downstream bounds remain valid. -/
theorem logb_ceil_le_ceil_logb_iff_gt_half {x : ℝ} (hx : 0 < x) :
    Real.logb 2 (⌈x⌉ : ℝ) ≤ (⌈Real.logb 2 x⌉ : ℝ) ↔ (1 / 2 : ℝ) < x := by
  have hlog_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  constructor
  · intro hle
    by_contra! hx_le
    have hceil : ⌈x⌉ = 1 :=
      Int.ceil_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    have hlog_le : Real.logb 2 x ≤ -1 := by
      rw [← hlog_half]
      exact Real.logb_le_logb_of_le (by norm_num) hx hx_le
    have hceil_log : ⌈Real.logb 2 x⌉ ≤ -1 :=
      Int.ceil_le.mpr (by exact_mod_cast hlog_le)
    have hceil_log_r : (⌈Real.logb 2 x⌉ : ℝ) ≤ -1 := by exact_mod_cast hceil_log
    rw [hceil] at hle
    norm_num at hle
    linarith
  · intro hx_gt
    by_cases hx1 : x ≤ 1
    · have hceil : ⌈x⌉ = 1 :=
        Int.ceil_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      have hlog_gt : -1 < Real.logb 2 x := by
        rw [← hlog_half]
        exact Real.logb_lt_logb (by norm_num) (by norm_num) hx_gt
      have hceil_gt : (-1 : ℤ) < ⌈Real.logb 2 x⌉ := by
        have h1 : ((-1 : ℤ) : ℝ) < (⌈Real.logb 2 x⌉ : ℝ) := by
          push_cast
          exact lt_of_lt_of_le hlog_gt (Int.le_ceil _)
        exact_mod_cast h1
      have hceil_nonneg : (0 : ℝ) ≤ (⌈Real.logb 2 x⌉ : ℝ) := by
        have : (0 : ℤ) ≤ ⌈Real.logb 2 x⌉ := by omega
        exact_mod_cast this
      rw [hceil]
      simpa using hceil_nonneg
    · push Not at hx1
      set k : ℤ := ⌈Real.logb 2 x⌉
      have hlog_pos : 0 < Real.logb 2 x := by
        rw [← Real.logb_one (b := 2)]
        exact Real.logb_lt_logb (by norm_num) zero_lt_one hx1
      have hk_nonneg : 0 ≤ k := by
        have h1 : ((0 : ℤ) : ℝ) < (k : ℝ) := by
          push_cast
          exact lt_of_lt_of_le hlog_pos (Int.le_ceil _)
        have h2 : (0 : ℤ) < k := by exact_mod_cast h1
        omega
      have hk_nat : (k.toNat : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk_nonneg
      have hx_le_pow : x ≤ (2 : ℝ) ^ k.toNat := by
        calc x = (2 : ℝ) ^ (Real.logb 2 x) := (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
          _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.le_ceil _)
          _ = (2 : ℝ) ^ (k.toNat : ℝ) := by rw [hk_nat]
          _ = (2 : ℝ) ^ k.toNat := Real.rpow_natCast 2 k.toNat
      have hceil_le : (⌈x⌉ : ℝ) ≤ (2 : ℝ) ^ k.toNat := by
        have h1 : ⌈x⌉ ≤ ((2 ^ k.toNat : ℕ) : ℤ) :=
          Int.ceil_le.mpr (by simpa using hx_le_pow)
        have h2 : (⌈x⌉ : ℝ) ≤ (((2 ^ k.toNat : ℕ) : ℤ) : ℝ) := by exact_mod_cast h1
        simpa using h2
      have hceil_pos : (0 : ℝ) < (⌈x⌉ : ℝ) := by
        have : (0 : ℤ) < ⌈x⌉ := Int.ceil_pos.mpr hx
        exact_mod_cast this
      calc Real.logb 2 (⌈x⌉ : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ k.toNat) :=
            Real.logb_le_logb_of_le (by norm_num) hceil_pos hceil_le
        _ = (k.toNat : ℝ) * Real.logb 2 2 := Real.logb_pow 2 2 k.toNat
        _ = (k : ℝ) := by rw [Real.logb_self_eq_one (by norm_num), mul_one, hk_nat]

/-- Sharp repaired inequality $\log_2(\lceil x \rceil) \le \lceil \log_2(x) \rceil$ for
$x > 1/2$. -/
theorem logb_ceil_le_ceil_logb_of_gt_half {x : ℝ} (hx : (1 / 2 : ℝ) < x) :
    Real.logb 2 (⌈x⌉ : ℝ) ≤ (⌈Real.logb 2 x⌉ : ℝ) :=
  (logb_ceil_le_ceil_logb_iff_gt_half (by linarith)).mpr hx

end Papers.arxiv_2211_15466
