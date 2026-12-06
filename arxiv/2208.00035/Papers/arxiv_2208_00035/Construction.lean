module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Taylor Jones, "Box-counting
   dimension and differentiability of box-like statistically self-affine functions",
   arXiv:2208.00035v1, https://arxiv.org/abs/2208.00035v1, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126909. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2208_00035.Symbolic

/-!
# Construction of Box-Like Statistically Self-Affine Sets and Ratio Laws

This module formalizes the geometric construction of box-like statistically self-affine sets on
$[0, 1]$ together with the underlying probability model and parent-distinct ratio laws:
* extended vertex-height coordinates $y_{w j}$ (`extCoord`) with boundary values $y_{w 0} = 0$
  and $y_{w m} = 1$, step signed/unsigned ratios $\tilde{a}_{wi}, a_{wi}$ (`stepSignedRatio`,
  `stepRatio`), base ratios (`baseSignedRatio`, `baseRatio`), word ratios (`wordSignedRatio`,
  `wordRatio`), and rectangle heights $h_w$ (`wordSignedHeight`, `wordHeight`);
* random affine contractions $T_{wi}$ (`stepAffineMap`), word compositions
  $T_{w|_1} \circ \dots \circ T_w$ (`wordAffineMap`), vertical rectangle bounds (`wordLeftY`,
  `wordRightY`, `rectBot`, `rectTop`), rectangles $R_w$ (`wordRect`), and the attractor $\Gamma$
  (`attractorSet`), together with prefix nesting and adjacent-endpoint matching;
* the probability-model mixins `IsStatSelfAffineProcess` and `IsStatSelfAffine` plus a canonical
  i.i.d. product-space realization via `Measure.infinitePi` (`TreeSampleSpace`, `treeMeasure`,
  `treeCoord`);
* parent-distinct independence and identical distribution of vertical ratios and a.s. strict
  bounds on base ratios.

## Main declarations

* `Papers.«arxiv-2208.00035».extCoord`, `stepSignedRatio`, `stepRatio`,
  `baseSignedRatio`, `baseRatio`, `wordSignedRatio`, `wordRatio`, `wordSignedHeight`,
  `wordHeight`: vertex heights, step/word vertical ratios, and rectangle heights.
* `Papers.«arxiv-2208.00035».stepAffineMap`, `wordAffineMap`, `wordLeftY`, `wordRightY`,
  `rectBot`, `rectTop`, `wordRect`, `attractorSet`: affine maps, rectangles $R_w$, and attractor.
* `Papers.«arxiv-2208.00035».IsStatSelfAffineProcess`, `IsStatSelfAffine`,
  `TreeSampleSpace`, `treeMeasure`, `treeCoord`: model classes and canonical product builder.
* `Papers.«arxiv-2208.00035».iIndepFun_wordRatio`, `iIndepFun_wordSignedRatio`,
  `iIndepFun_wordRatio_finset`, `identDistrib_stepRatio`, `identDistrib_wordRatio`,
  `integral_wordRatio_eq`, `ae_baseRatio_lt_one`, `integral_baseRatio_lt_one`: ratio laws.

## Source correspondence

* `random-self-affine-functions.tex`:
  - `\label{sec:main results}` and `\label{eq:not-diagonal}`: `extCoord`, `stepSignedRatio`,
    `stepRatio`, `wordSignedRatio`, `wordRatio`, `wordSignedHeight`, `wordHeight`, `stepAffineMap`,
    `wordAffineMap`, `wordRect`, `attractorSet`, `IsStatSelfAffineProcess`, `IsStatSelfAffine`,
    `TreeSampleSpace`, `treeMeasure`, `treeCoord`.
  - `\label{initial set up}`: `iIndepFun_wordRatio`, `iIndepFun_wordSignedRatio`,
    `iIndepFun_wordRatio_finset`, `identDistrib_stepRatio`, `identDistrib_stepSignedRatio`,
    `identDistrib_wordRatio`, `integral_stepRatio_eq`, `integral_wordRatio_eq`.

## Formalization notes

Vertical step ratios are defined directly from the sibling height differences
$y_{\tau(i+1)} - y_{\tau i}$ of the affine maps $T_{\tau i}$ on line 200.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2208_00035

open ProbabilityTheory

/-! ### Extended coordinates, vertical ratios, and rectangle heights -/

section Ratios

variable {m : ℕ} {Θ : Type*}

/-- Extended vertex height $y_{w j} \in \mathbb{R}$ for $j \in \mathrm{Fin}\, (m + 1)$: equals
$0$ for $j = 0$, $Y_w(\theta, j - 1)$ for $1 \le j \le m - 1$, and $1$ for $j = m$. -/
def extCoord (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) (j : Fin (m + 1)) : ℝ :=
  if j.1 = 0 then 0
  else if h : j.1 - 1 < m - 1 then Y w θ ⟨j.1 - 1, h⟩
  else 1

theorem extCoord_def (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) (j : Fin (m + 1)) :
    extCoord Y w θ j =
      if j.1 = 0 then 0
      else if h : j.1 - 1 < m - 1 then Y w θ ⟨j.1 - 1, h⟩
      else 1 := rfl

@[simp, grind =]
theorem extCoord_zero (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : extCoord Y w θ 0 = 0 := by simp [extCoord]

@[simp, grind =]
theorem extCoord_last (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) (hm : 0 < m) :
    extCoord Y w θ (Fin.last m) = 1 := by simp [extCoord, hm.ne']

/-- Interior coordinate lookup: $y_{w, i + 1} = Y_w(\theta, i)$ for $i \in \mathrm{Fin}\, (m - 1)$.
-/
theorem extCoord_succ_of_lt (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) (i : Fin (m - 1)) :
    extCoord Y w θ ⟨i.1 + 1, by omega⟩ = Y w θ i := by simp [extCoord, i.isLt]

/-- Signed vertical step scaling $\tilde{a}_{wi} = y_{w(i+1)} - y_{wi}$. -/
def stepSignedRatio (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (i : Fin m) (θ : Θ) : ℝ :=
  extCoord Y w θ i.succ - extCoord Y w θ i.castSucc

theorem stepSignedRatio_def (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (i : Fin m) (θ : Θ) :
    stepSignedRatio Y w i θ = extCoord Y w θ i.succ - extCoord Y w θ i.castSucc := rfl

/-- Unsigned vertical step ratio $a_{wi} = |\tilde{a}_{wi}|$. -/
def stepRatio (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (i : Fin m) (θ : Θ) : ℝ := |stepSignedRatio Y w i θ|

theorem stepRatio_def (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (i : Fin m) (θ : Θ) :
    stepRatio Y w i θ = |stepSignedRatio Y w i θ| := rfl

/-- Base signed vertical ratio $\tilde{a}_i = \tilde{a}_{\varnothing i}$. -/
def baseSignedRatio (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (i : Fin m) (θ : Θ) : ℝ := stepSignedRatio Y [] i θ

theorem baseSignedRatio_def (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (i : Fin m) (θ : Θ) : baseSignedRatio Y i θ = stepSignedRatio Y [] i θ := rfl

/-- Base unsigned vertical ratio $a_i = a_{\varnothing i}$. -/
def baseRatio (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (i : Fin m) (θ : Θ) : ℝ := stepRatio Y [] i θ

theorem baseRatio_def (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (i : Fin m) (θ : Θ) : baseRatio Y i θ = stepRatio Y [] i θ := rfl

/-- Signed vertical ratio $\tilde{a}_w$ of a finite word $w$: $1$ when $w = []$, and
$\tilde{a}_{ui}$ when $w = u i$. -/
def wordSignedRatio (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : ℝ :=
  match w.reverse with
  | [] => 1
  | i :: u => stepSignedRatio Y u.reverse i θ

/-- Unsigned vertical ratio $a_w = |\tilde{a}_w|$ of a finite word $w$. -/
def wordRatio (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : ℝ := |wordSignedRatio Y w θ|

theorem wordSignedRatio_def (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) :
    wordSignedRatio Y w θ =
      match w.reverse with
      | [] => 1
      | i :: u => stepSignedRatio Y u.reverse i θ := rfl

theorem wordRatio_def (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : wordRatio Y w θ = |wordSignedRatio Y w θ| := rfl

@[simp, grind =]
theorem wordSignedRatio_nil (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) :
    wordSignedRatio Y [] θ = 1 := rfl

@[simp, grind =]
theorem wordRatio_nil (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) :
    wordRatio Y [] θ = 1 := by simp [wordRatio]

@[simp, grind =]
theorem wordSignedRatio_append_singleton (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (u : List (Fin m)) (i : Fin m) (θ : Θ) :
    wordSignedRatio Y (u ++ [i]) θ = stepSignedRatio Y u i θ := by
  simp [wordSignedRatio, List.reverse_append]

@[simp, grind =]
theorem wordRatio_append_singleton (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (u : List (Fin m)) (i : Fin m) (θ : Θ) :
    wordRatio Y (u ++ [i]) θ = stepRatio Y u i θ := by
  simp [wordRatio, stepRatio]

@[simp, grind =]
theorem wordSignedRatio_singleton (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (i : Fin m) (θ : Θ) : wordSignedRatio Y [i] θ = baseSignedRatio Y i θ :=
  wordSignedRatio_append_singleton Y [] i θ

@[simp, grind =]
theorem wordRatio_singleton (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (i : Fin m) (θ : Θ) : wordRatio Y [i] θ = baseRatio Y i θ :=
  wordRatio_append_singleton Y [] i θ

theorem wordSignedRatio_eq_stepSignedRatio_dropLast (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    {w : List (Fin m)} (hw : w ≠ []) (θ : Θ) :
    wordSignedRatio Y w θ = stepSignedRatio Y w.dropLast (w.getLast hw) θ := by
  conv_lhs => rw [← List.dropLast_append_getLast hw]
  simp

theorem wordRatio_eq_stepRatio_dropLast (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    {w : List (Fin m)} (hw : w ≠ []) (θ : Θ) :
    wordRatio Y w θ = stepRatio Y w.dropLast (w.getLast hw) θ := by
  conv_lhs => rw [← List.dropLast_append_getLast hw]
  simp

/-- Signed vertical height $\tilde{h}_w$ of $R_w$, equal to $\prod_{k=1}^{|w|} \tilde{a}_{w|_k}$.
-/
def wordSignedHeight (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : ℝ :=
  (List.ofFn fun k : Fin w.length ↦ wordSignedRatio Y (w.take (k.1 + 1)) θ).prod

/-- Unsigned height $h_w = |\tilde{h}_w| = \prod_{k=1}^{|w|} a_{w|_k}$ of $R_w$. -/
def wordHeight (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : ℝ := |wordSignedHeight Y w θ|

theorem wordSignedHeight_def (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) :
    wordSignedHeight Y w θ =
      (List.ofFn fun k : Fin w.length ↦ wordSignedRatio Y (w.take (k.1 + 1)) θ).prod := rfl

theorem wordHeight_def (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : wordHeight Y w θ = |wordSignedHeight Y w θ| := rfl

@[simp, grind =]
theorem wordSignedHeight_nil (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) :
    wordSignedHeight Y [] θ = 1 := by simp [wordSignedHeight]

@[simp, grind =]
theorem wordHeight_nil (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) :
    wordHeight Y [] θ = 1 := by simp [wordHeight]

/-- Product representation of $\tilde{h}_w$ over prefixes $w|_{k+1}$. -/
theorem wordSignedHeight_eq_prod (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) :
    wordSignedHeight Y w θ = ∏ k : Fin w.length, wordSignedRatio Y (w.take (k.1 + 1)) θ := by
  rw [wordSignedHeight_def, List.prod_ofFn]

/-- Product representation of $h_w$ over prefixes $w|_{k+1}$. -/
theorem wordHeight_eq_prod (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) :
    wordHeight Y w θ = ∏ k : Fin w.length, wordRatio Y (w.take (k.1 + 1)) θ := by
  rw [wordHeight_def, wordSignedHeight_eq_prod, Finset.abs_prod]; rfl

@[simp, grind =]
theorem wordSignedHeight_append_singleton (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (u : List (Fin m)) (i : Fin m) (θ : Θ) :
    wordSignedHeight Y (u ++ [i]) θ = wordSignedHeight Y u θ * stepSignedRatio Y u i θ := by
  have hlen : u.length + 1 = (u ++ [i]).length := by simp
  rw [wordSignedHeight_eq_prod, ← Fin.prod_congr' _ hlen, Fin.prod_univ_castSucc,
    wordSignedHeight_eq_prod]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [Fin.cast, Fin.val_castSucc]
    rw [List.take_append_of_le_length (by omega)]
  · have htake : List.take (u.length + 1) (u ++ [i]) = u ++ [i] := by
      rw [hlen, List.take_length]
    simp [Fin.cast, htake]

@[simp, grind =]
theorem wordHeight_append_singleton (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (u : List (Fin m)) (i : Fin m) (θ : Θ) :
    wordHeight Y (u ++ [i]) θ = wordHeight Y u θ * stepRatio Y u i θ := by
  simp [wordHeight, stepRatio, abs_mul]

@[simp, grind =]
theorem wordSignedHeight_singleton (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (i : Fin m) (θ : Θ) : wordSignedHeight Y [i] θ = baseSignedRatio Y i θ := by
  rw [show ([i] : List (Fin m)) = [] ++ [i] from rfl, wordSignedHeight_append_singleton,
    wordSignedHeight_nil, one_mul, baseSignedRatio_def]

@[simp, grind =]
theorem wordHeight_singleton (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (i : Fin m) (θ : Θ) : wordHeight Y [i] θ = baseRatio Y i θ := by
  rw [show ([i] : List (Fin m)) = [] ++ [i] from rfl, wordHeight_append_singleton,
    wordHeight_nil, one_mul, baseRatio_def]

theorem wordSignedHeight_infPrefix (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (ω : ℕ → Fin m) (n : ℕ) (θ : Θ) :
    wordSignedHeight Y (infPrefix ω n) θ =
      ∏ k ∈ Finset.range n, stepSignedRatio Y (infPrefix ω k) (ω k) θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [infPrefix_succ, wordSignedHeight_append_singleton, ih, Finset.prod_range_succ]

theorem wordHeight_infPrefix (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (ω : ℕ → Fin m) (n : ℕ) (θ : Θ) :
    wordHeight Y (infPrefix ω n) θ =
      ∏ k ∈ Finset.range n, stepRatio Y (infPrefix ω k) (ω k) θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [infPrefix_succ, wordHeight_append_singleton, ih, Finset.prod_range_succ]

theorem stepRatio_nonneg (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (i : Fin m) (θ : Θ) : 0 ≤ stepRatio Y w i θ := abs_nonneg _

theorem baseRatio_nonneg (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (i : Fin m) (θ : Θ) : 0 ≤ baseRatio Y i θ := abs_nonneg _

theorem wordRatio_nonneg (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : 0 ≤ wordRatio Y w θ := abs_nonneg _

theorem wordHeight_nonneg (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : 0 ≤ wordHeight Y w θ := abs_nonneg _

theorem sum_stepSignedRatio (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) (hm : 0 < m) :
    ∑ i : Fin m, stepSignedRatio Y w i θ = 1 := by
  have htel : ∀ k (f : Fin (k + 1) → ℝ),
      ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0 := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      have hcongr : ∑ i : Fin k, (f i.castSucc.succ - f i.castSucc.castSucc) =
          ∑ i : Fin k, (f i.succ.castSucc - f i.castSucc.castSucc) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
      rw [hcongr, ih (fun j ↦ f j.castSucc)]
      simp only [Fin.castSucc_zero, Fin.succ_last]; ring
  simpa [stepSignedRatio, extCoord_last Y w θ hm, extCoord_zero] using htel m (extCoord Y w θ)

theorem extCoord_mem_Icc (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) (hY : ∀ i, Y w θ i ∈ Icc (0 : ℝ) 1) (j : Fin (m + 1)) :
    extCoord Y w θ j ∈ Icc (0 : ℝ) 1 := by
  rw [extCoord_def]
  split_ifs with h0 hlt
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hY ⟨j.1 - 1, hlt⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem stepRatio_le_one (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (i : Fin m) (θ : Θ) (hY : ∀ j, Y w θ j ∈ Icc (0 : ℝ) 1) :
    stepRatio Y w i θ ≤ 1 := by
  have h1 := extCoord_mem_Icc Y w θ hY i.succ
  have h2 := extCoord_mem_Icc Y w θ hY i.castSucc
  rw [stepRatio_def, stepSignedRatio_def, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem baseRatio_le_one (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (i : Fin m) (θ : Θ) (hY : ∀ j, Y [] θ j ∈ Icc (0 : ℝ) 1) :
    baseRatio Y i θ ≤ 1 := stepRatio_le_one Y [] i θ hY

theorem wordRatio_le_one (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) (hY : ∀ u j, Y u θ j ∈ Icc (0 : ℝ) 1) :
    wordRatio Y w θ ≤ 1 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u i _ => rw [wordRatio_append_singleton]; exact stepRatio_le_one Y u i θ (hY u)

theorem wordHeight_le_one (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) (hY : ∀ u j, Y u θ j ∈ Icc (0 : ℝ) 1) :
    wordHeight Y w θ ≤ 1 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u i ih =>
    rw [wordHeight_append_singleton]
    exact (mul_le_mul ih (stepRatio_le_one Y u i θ (hY u)) (stepRatio_nonneg _ _ _ _)
      zero_le_one).trans_eq (one_mul 1)

theorem wordHeight_anti_of_isPrefix (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (θ : Θ) (hY : ∀ w j, Y w θ j ∈ Icc (0 : ℝ) 1) {u v : List (Fin m)} (huv : u <+: v) :
    wordHeight Y v θ ≤ wordHeight Y u θ := by
  rcases huv with ⟨t, rfl⟩
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t i ih =>
    rw [← List.append_assoc, wordHeight_append_singleton]
    exact (mul_le_of_le_one_right (wordHeight_nonneg _ _ _) (stepRatio_le_one Y _ i θ (hY _))).trans
      ih

@[fun_prop]
theorem measurable_extCoord [MeasurableSpace Θ] {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    (w : List (Fin m)) (hY : Measurable (Y w)) (j : Fin (m + 1)) :
    Measurable (fun θ ↦ extCoord Y w θ j) := by
  rw [show (fun θ ↦ extCoord Y w θ j) = _ from funext fun θ ↦ extCoord_def Y w θ j]
  split_ifs with h0 hlt
  · exact measurable_const
  · exact (measurable_pi_apply ⟨j.1 - 1, hlt⟩).comp hY
  · exact measurable_const

@[fun_prop]
theorem measurable_stepSignedRatio [MeasurableSpace Θ]
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} (w : List (Fin m)) (i : Fin m)
    (hY : Measurable (Y w)) : Measurable (stepSignedRatio Y w i) :=
  (measurable_extCoord w hY i.succ).sub (measurable_extCoord w hY i.castSucc)

@[fun_prop]
theorem measurable_stepRatio [MeasurableSpace Θ]
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} (w : List (Fin m)) (i : Fin m)
    (hY : Measurable (Y w)) : Measurable (stepRatio Y w i) :=
  continuous_abs.measurable.comp (measurable_stepSignedRatio w i hY)

@[fun_prop]
theorem measurable_baseSignedRatio [MeasurableSpace Θ]
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} (i : Fin m) (hY : Measurable (Y [])) :
    Measurable (baseSignedRatio Y i) := measurable_stepSignedRatio [] i hY

@[fun_prop]
theorem measurable_baseRatio [MeasurableSpace Θ]
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} (i : Fin m) (hY : Measurable (Y [])) :
    Measurable (baseRatio Y i) := measurable_stepRatio [] i hY

@[fun_prop]
theorem measurable_wordSignedRatio [MeasurableSpace Θ]
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} (w : List (Fin m))
    (hY : ∀ u, Measurable (Y u)) : Measurable (wordSignedRatio Y w) := by
  induction w using List.reverseRecOn with
  | nil =>
    have h0 : wordSignedRatio Y [] = fun _ ↦ (1 : ℝ) := funext fun _ ↦ wordSignedRatio_nil Y _
    rw [h0]; exact measurable_const
  | append_singleton u i _ =>
    have heq : wordSignedRatio Y (u ++ [i]) = stepSignedRatio Y u i :=
      funext fun θ ↦ wordSignedRatio_append_singleton Y u i θ
    rw [heq]; exact measurable_stepSignedRatio u i (hY u)

@[fun_prop]
theorem measurable_wordRatio [MeasurableSpace Θ]
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} (w : List (Fin m))
    (hY : ∀ u, Measurable (Y u)) : Measurable (wordRatio Y w) :=
  continuous_abs.measurable.comp (measurable_wordSignedRatio w hY)

@[fun_prop]
theorem measurable_wordSignedHeight [MeasurableSpace Θ]
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} (w : List (Fin m))
    (hY : ∀ u, Measurable (Y u)) : Measurable (wordSignedHeight Y w) := by
  have heq : wordSignedHeight Y w =
      fun θ ↦ ∏ k : Fin w.length, wordSignedRatio Y (w.take (k.1 + 1)) θ :=
    funext fun θ ↦ wordSignedHeight_eq_prod Y w θ
  rw [heq]
  exact Finset.measurable_fun_prod _ fun k _ ↦ measurable_wordSignedRatio _ hY

@[fun_prop]
theorem measurable_wordHeight [MeasurableSpace Θ]
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} (w : List (Fin m))
    (hY : ∀ u, Measurable (Y u)) : Measurable (wordHeight Y w) :=
  continuous_abs.measurable.comp (measurable_wordSignedHeight w hY)

end Ratios

/-! ### Random affine contractions, rectangles $R_w$, and attractor $\Gamma$ -/

section Geometry

variable {m : ℕ} {Θ : Type*}

/-- Random affine contraction $T_{wi} : \mathbb{R}^2 \to \mathbb{R}^2$. -/
def stepAffineMap (P : UnitPartition m) (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (i : Fin m) (θ : Θ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (P.len i * p.1 + P.pts i.castSucc, stepSignedRatio Y w i θ * p.2 + extCoord Y w θ i.castSucc)

theorem stepAffineMap_def (P : UnitPartition m) (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (i : Fin m) (θ : Θ) (p : ℝ × ℝ) :
    stepAffineMap P Y w i θ p =
      (P.len i * p.1 + P.pts i.castSucc,
        stepSignedRatio Y w i θ * p.2 + extCoord Y w θ i.castSucc) := rfl

/-- Composed random affine contraction $T_{w|_1} \circ \dots \circ T_w$ associated to $w$. -/
def wordAffineMap (P : UnitPartition m) (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : ℝ × ℝ → ℝ × ℝ :=
  match w with
  | [] => id
  | a :: t =>
    wordAffineMap P Y (a :: t).dropLast θ ∘
      stepAffineMap P Y (a :: t).dropLast ((a :: t).getLast (by simp)) θ
termination_by w.length
decreasing_by simp [List.length_dropLast]

@[simp, grind =]
theorem wordAffineMap_nil (P : UnitPartition m) (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (θ : Θ) : wordAffineMap P Y [] θ = id := by rw [wordAffineMap]

@[simp, grind =]
theorem wordAffineMap_append_singleton (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (u : List (Fin m)) (i : Fin m) (θ : Θ) :
    wordAffineMap P Y (u ++ [i]) θ =
      wordAffineMap P Y u θ ∘ stepAffineMap P Y u i θ := by
  cases h : u ++ [i] with
  | nil => simp at h
  | cons a t =>
    rw [wordAffineMap]
    have hdrop : (a :: t).dropLast = u := by rw [← h, List.dropLast_concat]
    have hlast : (a :: t).getLast (by simp) = i := by
      have hne : a :: t ≠ [] := by simp
      simpa using List.getLast_congr hne (by simp) h.symm
    simp only [hdrop, hlast]

/-- Left vertical endpoint $y_{R_w, L}$ of the rectangle $R_w$ at $x = b_w$. -/
def wordLeftY (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : ℝ :=
  match w with
  | [] => 0
  | a :: t =>
    wordLeftY Y (a :: t).dropLast θ +
      wordSignedHeight Y (a :: t).dropLast θ *
        extCoord Y (a :: t).dropLast θ ((a :: t).getLast (by simp)).castSucc
termination_by w.length
decreasing_by simp [List.length_dropLast]

/-- Right vertical endpoint $y_{R_w, R}$ of the rectangle $R_w$ at $x = b_{w'}$. -/
def wordRightY (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : ℝ := wordLeftY Y w θ + wordSignedHeight Y w θ

/-- Lower vertical bound $\min(y_{R_w, L}, y_{R_w, R})$ of the rectangle $R_w$. -/
def rectBot (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : ℝ := min (wordLeftY Y w θ) (wordRightY Y w θ)

/-- Upper vertical bound $\max(y_{R_w, L}, y_{R_w, R})$ of the rectangle $R_w$. -/
def rectTop (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : ℝ := max (wordLeftY Y w θ) (wordRightY Y w θ)

theorem wordLeftY_def (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) :
    wordLeftY Y w θ =
      match w with
      | [] => 0
      | a :: t =>
        wordLeftY Y (a :: t).dropLast θ +
          wordSignedHeight Y (a :: t).dropLast θ *
            extCoord Y (a :: t).dropLast θ ((a :: t).getLast (by simp)).castSucc := by
  cases w <;> rw [wordLeftY]

theorem wordRightY_def (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) :
    wordRightY Y w θ = wordLeftY Y w θ + wordSignedHeight Y w θ := rfl

theorem rectBot_def (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) :
    rectBot Y w θ = min (wordLeftY Y w θ) (wordRightY Y w θ) := rfl

theorem rectTop_def (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) :
    rectTop Y w θ = max (wordLeftY Y w θ) (wordRightY Y w θ) := rfl

@[simp, grind =]
theorem wordLeftY_nil (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) :
    wordLeftY Y [] θ = 0 := by rw [wordLeftY]

@[simp, grind =]
theorem wordRightY_nil (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) :
    wordRightY Y [] θ = 1 := by simp [wordRightY]

@[simp, grind =]
theorem rectBot_nil (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) :
    rectBot Y [] θ = 0 := by simp [rectBot]

@[simp, grind =]
theorem rectTop_nil (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) :
    rectTop Y [] θ = 1 := by simp [rectTop]

@[simp, grind =]
theorem wordLeftY_append_singleton (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (u : List (Fin m)) (i : Fin m) (θ : Θ) :
    wordLeftY Y (u ++ [i]) θ =
      wordLeftY Y u θ + wordSignedHeight Y u θ * extCoord Y u θ i.castSucc := by
  cases h : u ++ [i] with
  | nil => simp at h
  | cons a t =>
    rw [wordLeftY]
    have hdrop : (a :: t).dropLast = u := by rw [← h, List.dropLast_concat]
    have hlast : (a :: t).getLast (by simp) = i := by
      have hne : a :: t ≠ [] := by simp
      simpa using List.getLast_congr hne (by simp) h.symm
    simp only [hdrop, hlast]

@[simp, grind =]
theorem wordRightY_append_singleton (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (u : List (Fin m)) (i : Fin m) (θ : Θ) :
    wordRightY Y (u ++ [i]) θ =
      wordLeftY Y u θ + wordSignedHeight Y u θ * extCoord Y u θ i.succ := by
  rw [wordRightY_def, wordLeftY_append_singleton, wordSignedHeight_append_singleton,
    stepSignedRatio_def]
  ring

@[simp, grind =]
theorem wordLeftY_singleton (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (i : Fin m) (θ : Θ) : wordLeftY Y [i] θ = extCoord Y [] θ i.castSucc := by
  simpa using wordLeftY_append_singleton Y [] i θ

@[simp, grind =]
theorem wordRightY_singleton (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (i : Fin m) (θ : Θ) : wordRightY Y [i] θ = extCoord Y [] θ i.succ := by
  simpa using wordRightY_append_singleton Y [] i θ

@[simp, grind =]
theorem wordRightY_sub_wordLeftY (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) :
    wordRightY Y w θ - wordLeftY Y w θ = wordSignedHeight Y w θ := add_sub_cancel_left _ _

@[simp, grind =]
theorem rectTop_sub_rectBot (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : rectTop Y w θ - rectBot Y w θ = wordHeight Y w θ := by
  rw [rectTop_def, rectBot_def, max_sub_min_eq_abs, wordRightY_def, add_sub_cancel_left,
    wordHeight_def]

theorem rectBot_le_wordLeftY (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : rectBot Y w θ ≤ wordLeftY Y w θ := min_le_left _ _

theorem rectBot_le_wordRightY (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : rectBot Y w θ ≤ wordRightY Y w θ := min_le_right _ _

theorem wordLeftY_le_rectTop (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : wordLeftY Y w θ ≤ rectTop Y w θ := le_max_left _ _

theorem wordRightY_le_rectTop (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : wordRightY Y w θ ≤ rectTop Y w θ := le_max_right _ _

theorem rectBot_le_rectTop (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : rectBot Y w θ ≤ rectTop Y w θ := min_le_max

@[fun_prop]
theorem measurable_wordLeftY [MeasurableSpace Θ]
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} (w : List (Fin m))
    (hY : ∀ u, Measurable (Y u)) : Measurable (wordLeftY Y w) := by
  induction w using List.reverseRecOn with
  | nil =>
    have h0 : wordLeftY Y [] = fun _ ↦ (0 : ℝ) := funext fun _ ↦ wordLeftY_nil Y _
    rw [h0]
    exact measurable_const
  | append_singleton u i ih =>
    have heq : wordLeftY Y (u ++ [i]) =
        fun θ ↦ wordLeftY Y u θ + wordSignedHeight Y u θ * extCoord Y u θ i.castSucc :=
      funext fun θ ↦ wordLeftY_append_singleton Y u i θ
    rw [heq]
    exact ih.add ((measurable_wordSignedHeight u hY).mul
      (measurable_extCoord u (hY u) i.castSucc))

@[fun_prop]
theorem measurable_wordRightY [MeasurableSpace Θ]
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} (w : List (Fin m))
    (hY : ∀ u, Measurable (Y u)) : Measurable (wordRightY Y w) :=
  (measurable_wordLeftY w hY).add (measurable_wordSignedHeight w hY)

@[fun_prop]
theorem measurable_rectBot [MeasurableSpace Θ]
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} (w : List (Fin m))
    (hY : ∀ u, Measurable (Y u)) : Measurable (rectBot Y w) :=
  (measurable_wordLeftY w hY).min (measurable_wordRightY w hY)

@[fun_prop]
theorem measurable_rectTop [MeasurableSpace Θ]
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} (w : List (Fin m))
    (hY : ∀ u, Measurable (Y u)) : Measurable (rectTop Y w) :=
  (measurable_wordLeftY w hY).max (measurable_wordRightY w hY)

/-- Explicit formula for the composed affine map $T_{w|_1} \circ \dots \circ T_w$. -/
theorem wordAffineMap_apply (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (w : List (Fin m)) (θ : Θ) (p : ℝ × ℝ) :
    wordAffineMap P Y w θ p =
      (P.wordLeftPt w + P.wordLen w * p.1, wordLeftY Y w θ + wordSignedHeight Y w θ * p.2) := by
  induction w using List.reverseRecOn generalizing p with
  | nil => simp
  | append_singleton u i ih =>
    rw [wordAffineMap_append_singleton, Function.comp_apply, stepAffineMap_def, ih]
    rw [P.wordLeftPt_append, P.wordLeftPt_singleton, P.wordLen_append, P.wordLen_singleton,
      wordLeftY_append_singleton, wordSignedHeight_append_singleton]
    ext <;> simp <;> ring

/-- The construction rectangle $R_w = T_{w|_1} \circ \dots \circ T_w([0, 1]^2)$. -/
def wordRect (P : UnitPartition m) (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) : Set (ℝ × ℝ) :=
  wordAffineMap P Y w θ '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

theorem wordRect_def (P : UnitPartition m) (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) :
    wordRect P Y w θ = wordAffineMap P Y w θ '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := rfl

private lemma image_const_add_mul_Icc {a b : ℝ} :
    (fun t : ℝ ↦ a + b * t) '' Icc (0 : ℝ) 1 = Icc (min a (a + b)) (max a (a + b)) := by
  ext z
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rcases le_total b 0 with hb | hb
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hz1, hz2⟩
    rcases eq_or_ne b 0 with rfl | hb0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp only [add_zero, min_self, max_self] at hz1 hz2; linarith
    · refine ⟨(z - a) / b, ?_, by field_simp [hb0]; ring⟩
      rcases lt_or_gt_of_ne hb0 with hb | hb
      · rw [min_eq_right (by linarith)] at hz1
        rw [max_eq_left (by linarith)] at hz2
        exact ⟨div_nonneg_of_nonpos (by linarith) hb.le, (div_le_one_of_neg hb).mpr (by linarith)⟩
      · rw [min_eq_left (by linarith)] at hz1
        rw [max_eq_right (by linarith)] at hz2
        exact ⟨div_nonneg (by linarith) hb.le, (div_le_one hb).mpr (by linarith)⟩

/-- Explicit Cartesian-product characterization of $R_w$:
$R_w = [b_w, b_{w'}] \times [\mathrm{rectBot}_w, \mathrm{rectTop}_w]$. -/
theorem wordRect_eq_prod (P : UnitPartition m) (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (w : List (Fin m)) (θ : Θ) :
    wordRect P Y w θ =
      Icc (P.wordLeftPt w) (P.wordRightPt w) ×ˢ Icc (rectBot Y w θ) (rectTop Y w θ) := by
  have himg_fst : (fun x : ℝ ↦ P.wordLeftPt w + P.wordLen w * x) '' Icc 0 1 =
      Icc (P.wordLeftPt w) (P.wordRightPt w) := by
    rw [image_const_add_mul_Icc, ← P.wordRightPt_def, min_eq_left (P.wordLeftPt_le_wordRightPt w),
      max_eq_right (P.wordLeftPt_le_wordRightPt w)]
  have himg_snd : (fun y : ℝ ↦ wordLeftY Y w θ + wordSignedHeight Y w θ * y) '' Icc 0 1 =
      Icc (rectBot Y w θ) (rectTop Y w θ) := by
    rw [image_const_add_mul_Icc, ← wordRightY_def, rectBot_def, rectTop_def]
  have himg_prod :
      (fun p : ℝ × ℝ ↦ (P.wordLeftPt w + P.wordLen w * p.1,
        wordLeftY Y w θ + wordSignedHeight Y w θ * p.2)) '' (Icc 0 1 ×ˢ Icc 0 1) =
      ((fun x : ℝ ↦ P.wordLeftPt w + P.wordLen w * x) '' Icc 0 1) ×ˢ
        ((fun y : ℝ ↦ wordLeftY Y w θ + wordSignedHeight Y w θ * y) '' Icc 0 1) :=
    Set.prodMap_image_prod (fun x ↦ P.wordLeftPt w + P.wordLen w * x)
      (fun y ↦ wordLeftY Y w θ + wordSignedHeight Y w θ * y) (Icc 0 1) (Icc 0 1)
  calc wordRect P Y w θ
      = (fun p : ℝ × ℝ ↦ (P.wordLeftPt w + P.wordLen w * p.1,
          wordLeftY Y w θ + wordSignedHeight Y w θ * p.2)) '' (Icc 0 1 ×ˢ Icc 0 1) := by
          simp [wordRect, wordAffineMap_apply]
    _ = Icc (P.wordLeftPt w) (P.wordRightPt w) ×ˢ Icc (rectBot Y w θ) (rectTop Y w θ) := by
          rw [himg_prod, himg_fst, himg_snd]

theorem stepAffineMap_mem_unitSquare (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (w : List (Fin m)) (i : Fin m) (θ : Θ)
    (hY : ∀ j, Y w θ j ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    stepAffineMap P Y w i θ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  have hx1 : P.pts i.castSucc ≤ P.len i * p.1 + P.pts i.castSucc := by
    nlinarith [P.len_nonneg i, hp.1.1]
  have hx2 : P.len i * p.1 + P.pts i.castSucc ≤ P.pts i.succ := by
    have hp1 : p.1 ≤ 1 := hp.1.2; nlinarith [P.len_nonneg i, P.pts_castSucc_add_len i]
  have ha0 : 0 ≤ extCoord Y w θ i.castSucc := (extCoord_mem_Icc Y w θ hY i.castSucc).1
  have ha1 : extCoord Y w θ i.castSucc ≤ 1 := (extCoord_mem_Icc Y w θ hY i.castSucc).2
  have hb0 : 0 ≤ extCoord Y w θ i.succ := (extCoord_mem_Icc Y w θ hY i.succ).1
  have hb1 : extCoord Y w θ i.succ ≤ 1 := (extCoord_mem_Icc Y w θ hY i.succ).2
  have hy_comb : stepSignedRatio Y w i θ * p.2 + extCoord Y w θ i.castSucc =
      (1 - p.2) * extCoord Y w θ i.castSucc + p.2 * extCoord Y w θ i.succ := by
    rw [stepSignedRatio_def]; ring
  refine ⟨⟨(P.pts_nonneg i.castSucc).trans hx1, hx2.trans (P.pts_le_one i.succ)⟩, ?_⟩
  rw [stepAffineMap_def, hy_comb]
  refine ⟨by nlinarith [hp.2.1, hp.2.2], by nlinarith [hp.2.1, hp.2.2]⟩

theorem wordRect_subset_unitSquare (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (w : List (Fin m)) (θ : Θ)
    (hY : ∀ u j, Y u θ j ∈ Icc (0 : ℝ) 1) :
    wordRect P Y w θ ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  induction w using List.reverseRecOn with
  | nil => simp [wordRect]
  | append_singleton u i ih =>
    intro p hp; rcases hp with ⟨q, hq, rfl⟩
    rw [wordAffineMap_append_singleton, Function.comp_apply]
    exact ih ⟨_, stepAffineMap_mem_unitSquare P Y u i θ (hY u) hq, rfl⟩

theorem wordRect_append_singleton_subset (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (u : List (Fin m)) (i : Fin m) (θ : Θ)
    (hY : ∀ j, Y u θ j ∈ Icc (0 : ℝ) 1) :
    wordRect P Y (u ++ [i]) θ ⊆ wordRect P Y u θ := by
  intro p hp; rcases hp with ⟨q, hq, rfl⟩
  rw [wordAffineMap_append_singleton, Function.comp_apply]
  exact ⟨_, stepAffineMap_mem_unitSquare P Y u i θ hY hq, rfl⟩

theorem wordRect_subset_of_isPrefix (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ)
    (hY : ∀ w j, Y w θ j ∈ Icc (0 : ℝ) 1) {u v : List (Fin m)} (huv : u <+: v) :
    wordRect P Y v θ ⊆ wordRect P Y u θ := by
  rcases huv with ⟨t, rfl⟩
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t i ih =>
    rw [← List.append_assoc]
    exact (wordRect_append_singleton_subset P Y (u ++ t) i θ (hY _)).trans ih

theorem wordRect_nonempty (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (w : List (Fin m)) (θ : Θ) :
    (wordRect P Y w θ).Nonempty := by
  rw [wordRect_eq_prod]
  exact ⟨(P.wordLeftPt w, rectBot Y w θ),
    ⟨⟨le_rfl, P.wordLeftPt_le_wordRightPt w⟩, ⟨le_rfl, rectBot_le_rectTop Y w θ⟩⟩⟩

theorem isClosed_wordRect (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (w : List (Fin m)) (θ : Θ) :
    IsClosed (wordRect P Y w θ) := by rw [wordRect_eq_prod]; exact isClosed_Icc.prod isClosed_Icc

theorem isCompact_wordRect (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (w : List (Fin m)) (θ : Θ) :
    IsCompact (wordRect P Y w θ) := by rw [wordRect_eq_prod]; exact isCompact_Icc.prod isCompact_Icc

theorem rectBot_mono_of_isPrefix (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ)
    (hY : ∀ w j, Y w θ j ∈ Icc (0 : ℝ) 1) {u v : List (Fin m)} (huv : u <+: v) :
    rectBot Y u θ ≤ rectBot Y v θ := by
  have hsub := wordRect_subset_of_isPrefix P Y θ hY huv
  rw [wordRect_eq_prod, wordRect_eq_prod] at hsub
  have hmem : (P.wordLeftPt v, rectBot Y v θ) ∈
      Icc (P.wordLeftPt v) (P.wordRightPt v) ×ˢ Icc (rectBot Y v θ) (rectTop Y v θ) :=
    ⟨⟨le_rfl, P.wordLeftPt_le_wordRightPt v⟩, ⟨le_rfl, rectBot_le_rectTop Y v θ⟩⟩
  exact (hsub hmem).2.1

theorem rectTop_anti_of_isPrefix (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ)
    (hY : ∀ w j, Y w θ j ∈ Icc (0 : ℝ) 1) {u v : List (Fin m)} (huv : u <+: v) :
    rectTop Y v θ ≤ rectTop Y u θ := by
  have hsub := wordRect_subset_of_isPrefix P Y θ hY huv
  rw [wordRect_eq_prod, wordRect_eq_prod] at hsub
  have hmem : (P.wordLeftPt v, rectTop Y v θ) ∈
      Icc (P.wordLeftPt v) (P.wordRightPt v) ×ˢ Icc (rectBot Y v θ) (rectTop Y v θ) :=
    ⟨⟨le_rfl, P.wordLeftPt_le_wordRightPt v⟩, ⟨rectBot_le_rectTop Y v θ, le_rfl⟩⟩
  exact (hsub hmem).2.2

theorem wordLeftY_mem_Icc (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (w : List (Fin m)) (θ : Θ)
    (hY : ∀ u j, Y u θ j ∈ Icc (0 : ℝ) 1) : wordLeftY Y w θ ∈ Icc (0 : ℝ) 1 := by
  have hsub := wordRect_subset_unitSquare P Y w θ hY
  rw [wordRect_eq_prod] at hsub
  have hmem : (P.wordLeftPt w, wordLeftY Y w θ) ∈
      Icc (P.wordLeftPt w) (P.wordRightPt w) ×ˢ Icc (rectBot Y w θ) (rectTop Y w θ) :=
    ⟨⟨le_rfl, P.wordLeftPt_le_wordRightPt w⟩,
      ⟨rectBot_le_wordLeftY Y w θ, wordLeftY_le_rectTop Y w θ⟩⟩
  exact (hsub hmem).2

theorem wordRightY_mem_Icc (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (w : List (Fin m)) (θ : Θ)
    (hY : ∀ u j, Y u θ j ∈ Icc (0 : ℝ) 1) : wordRightY Y w θ ∈ Icc (0 : ℝ) 1 := by
  have hsub := wordRect_subset_unitSquare P Y w θ hY
  rw [wordRect_eq_prod] at hsub
  have hmem : (P.wordLeftPt w, wordRightY Y w θ) ∈
      Icc (P.wordLeftPt w) (P.wordRightPt w) ×ˢ Icc (rectBot Y w θ) (rectTop Y w θ) :=
    ⟨⟨le_rfl, P.wordLeftPt_le_wordRightPt w⟩,
      ⟨rectBot_le_wordRightY Y w θ, wordRightY_le_rectTop Y w θ⟩⟩
  exact (hsub hmem).2

theorem rectBot_mem_Icc (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (w : List (Fin m)) (θ : Θ)
    (hY : ∀ u j, Y u θ j ∈ Icc (0 : ℝ) 1) : rectBot Y w θ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (wordLeftY_mem_Icc P Y w θ hY).1 (wordRightY_mem_Icc P Y w θ hY).1,
    min_le_of_left_le (wordLeftY_mem_Icc P Y w θ hY).2⟩

theorem rectTop_mem_Icc (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (w : List (Fin m)) (θ : Θ)
    (hY : ∀ u j, Y u θ j ∈ Icc (0 : ℝ) 1) : rectTop Y w θ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_of_le_left (wordLeftY_mem_Icc P Y w θ hY).1,
    max_le (wordLeftY_mem_Icc P Y w θ hY).2 (wordRightY_mem_Icc P Y w θ hY).2⟩

theorem wordRightY_append_singleton_eq_wordLeftY_append_succ
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (u : List (Fin m)) (i : Fin m)
    (h : i.1 + 1 < m) (θ : Θ) :
    wordRightY Y (u ++ [i]) θ = wordLeftY Y (u ++ [⟨i.1 + 1, h⟩]) θ := by
  have hcast : (⟨i.1 + 1, h⟩ : Fin m).castSucc = i.succ := by ext; rfl
  rw [wordRightY_append_singleton, wordLeftY_append_singleton, hcast]

@[grind =]
theorem wordLeftY_append_zero_mk (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (u : List (Fin m)) {h : 0 < m} (θ : Θ) :
    wordLeftY Y (u ++ [⟨0, h⟩]) θ = wordLeftY Y u θ := by
  have h0 : (⟨0, h⟩ : Fin m).castSucc = 0 := by ext; rfl
  simp [h0]

@[simp, grind =]
theorem wordLeftY_append_replicate_zero_mk (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (u : List (Fin m)) (k : ℕ) {h : 0 < m} (θ : Θ) :
    wordLeftY Y (u ++ List.replicate k ⟨0, h⟩) θ = wordLeftY Y u θ := by
  induction k generalizing u with
  | zero => simp
  | succ k ih => rw [List.replicate_succ', ← List.append_assoc, wordLeftY_append_zero_mk, ih]

@[grind =]
theorem wordRightY_append_last_mk (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (u : List (Fin m)) {hm : 0 < m} (θ : Θ) :
    wordRightY Y (u ++ [⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩]) θ = wordRightY Y u θ := by
  have hlast : (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).succ = Fin.last m := by
    ext; simp [Nat.sub_add_cancel hm]
  rw [wordRightY_append_singleton, hlast, extCoord_last Y u θ hm, mul_one, wordRightY_def]

@[simp, grind =]
theorem wordRightY_append_replicate_last_mk (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (u : List (Fin m)) (k : ℕ) {hm : 0 < m} (θ : Θ) :
    wordRightY Y (u ++ List.replicate k ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) θ =
      wordRightY Y u θ := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, wordRightY_append_last_mk Y (hm := hm), ih]

theorem wordLeftY_mem_Icc_append_replicate_zero (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (u : List (Fin m)) (k : ℕ) {h : 0 < m} (θ : Θ) :
    wordLeftY Y u θ ∈
      Icc (rectBot Y (u ++ List.replicate k ⟨0, h⟩) θ)
        (rectTop Y (u ++ List.replicate k ⟨0, h⟩) θ) := by
  rw [← wordLeftY_append_replicate_zero_mk Y u k (h := h) θ]
  exact ⟨rectBot_le_wordLeftY _ _ _, wordLeftY_le_rectTop _ _ _⟩

/-- The random attractor $\Gamma = \bigcap_{n \ge 1} \bigcup_{w \in \mathcal{I}_n} R_w$. -/
def attractorSet (P : UnitPartition m) (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (θ : Θ) : Set (ℝ × ℝ) :=
  ⋂ n : {n : ℕ // 1 ≤ n}, ⋃ w ∈ wordsOfLength m n.1, wordRect P Y w θ

theorem attractorSet_def (P : UnitPartition m) (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (θ : Θ) :
    attractorSet P Y θ =
      ⋂ n : {n : ℕ // 1 ≤ n}, ⋃ w ∈ wordsOfLength m n.1, wordRect P Y w θ := rfl

theorem attractorSet_eq_iInter_nat (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ)
    (hY : ∀ w j, Y w θ j ∈ Icc (0 : ℝ) 1) :
    attractorSet P Y θ = ⋂ n : ℕ, ⋃ w ∈ wordsOfLength m n, wordRect P Y w θ := by
  apply le_antisymm
  · intro p hp
    simp only [mem_iInter, mem_iUnion, exists_prop]
    intro n
    rcases n with _ | n
    · have hp1 := (mem_iInter.mp hp) ⟨1, le_rfl⟩
      simp only [mem_iUnion, exists_prop] at hp1
      rcases hp1 with ⟨w, _, hpw⟩
      exact ⟨[], by simp, by simpa [wordRect] using wordRect_subset_unitSquare P Y w θ hY hpw⟩
    · have hpn := (mem_iInter.mp hp) ⟨n + 1, Nat.succ_pos n⟩
      simpa [mem_iUnion, exists_prop] using hpn
  · intro p hp
    simp only [attractorSet, mem_iInter]
    intro ⟨n, _⟩; exact mem_iInter.mp hp n

theorem isClosed_attractorSet (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ) :
    IsClosed (attractorSet P Y θ) :=
  isClosed_iInter fun n ↦
    (wordsOfLength m n.1).finite_toSet.isClosed_biUnion fun w _ ↦ isClosed_wordRect P Y w θ

theorem attractorSet_subset_unitSquare (P : UnitPartition m)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (θ : Θ)
    (hY : ∀ w j, Y w θ j ∈ Icc (0 : ℝ) 1) :
    attractorSet P Y θ ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rw [attractorSet_eq_iInter_nat P Y θ hY]
  intro p hp
  have hp0 := mem_iInter.mp hp 0
  simp only [wordsOfLength_zero, Finset.mem_singleton, iUnion_iUnion_eq_left] at hp0
  exact wordRect_subset_unitSquare P Y [] θ hY hp0

end Geometry

/-! ### Statistical self-affine model mixins and canonical product space -/

section ModelClasses

/-- A statistically self-affine random-vector family $\{\mathbf{Y}_w\}_{w \in \mathcal{I}^*}$ on
$(\Theta, \mu)$: measurable $[0, 1]^{m-1}$-valued i.i.d. random vectors with no endpoint atoms
$\mu(Y_\varnothing(i) \in \{0, 1\}) = 0$. -/
class IsStatSelfAffineProcess {m : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) : Prop where
  /-- Each random vector $Y_w : \Theta \to \mathbb{R}^{m-1}$ is measurable. -/
  measurable : ∀ w, Measurable (Y w)
  /-- Every coordinate takes values in $[0, 1]$. -/
  mem_Icc : ∀ w θ i, Y w θ i ∈ Icc (0 : ℝ) 1
  /-- The random vectors $\{Y_w\}_{w \in \mathcal{I}^*}$ are mutually independent. -/
  iIndepFun : iIndepFun Y μ
  /-- Every $Y_w$ has the same joint distribution as the base vector $Y_{[]}$. -/
  identDistrib : ∀ w, IdentDistrib (Y w) (Y []) μ μ
  /-- No coordinate of $Y_{[]}$ charges $\{0, 1\}$. -/
  ae_not_endpoint : ∀ i : Fin (m - 1), μ {θ | Y [] θ i = 0 ∨ Y [] θ i = 1} = 0

/-- Full statistical self-affine function model for a partition `P`, adding
$\mu(y_{i+1} - y_i = b_{i+1} - b_i) < 1$ for $i = 1, \dots, m - 1$. -/
class IsStatSelfAffine {m : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) : Prop
    extends IsStatSelfAffineProcess μ Y where
  /-- For $i \ge 1$, the signed base ratio $\tilde{a}_i$ is not almost surely equal to $l_i$. -/
  prob_signedRatio_eq_len_lt_one :
    ∀ i : Fin m, i.1 ≠ 0 → μ {θ | baseSignedRatio Y i θ = P.len i} < 1

/-- Canonical infinite-product sample space $\Theta_{\mathrm{tree}} = \mathcal{I}^* \to
(\mathrm{Fin}\, (m - 1) \to [0, 1])$. -/
def TreeSampleSpace (m : ℕ) : Type := List (Fin m) → Fin (m - 1) → Icc (0 : ℝ) 1

instance instMeasurableSpaceTreeSampleSpace (m : ℕ) :
    MeasurableSpace (TreeSampleSpace m) := MeasurableSpace.pi

/-- Infinite product probability measure $\bigotimes_{w \in \mathcal{I}^*} \nu$ on
`TreeSampleSpace m`. -/
noncomputable def treeMeasure {m : ℕ} (ν : Measure (Fin (m - 1) → Icc (0 : ℝ) 1)) :
    Measure (TreeSampleSpace m) := Measure.infinitePi fun _ ↦ ν

instance instIsProbabilityMeasureTreeMeasure {m : ℕ}
    (ν : Measure (Fin (m - 1) → Icc (0 : ℝ) 1)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (treeMeasure ν) := by
  change IsProbabilityMeasure (Measure.infinitePi fun _ : List (Fin m) ↦ ν)
  infer_instance

/-- Canonical coordinate process $Y_w(\theta, i) = (\theta(w, i) : \mathbb{R})$ on
`TreeSampleSpace m`. -/
def treeCoord (m : ℕ) (w : List (Fin m)) (θ : TreeSampleSpace m) (i : Fin (m - 1)) : ℝ :=
  (θ w i : ℝ)

theorem treeCoord_def (m : ℕ) (w : List (Fin m)) (θ : TreeSampleSpace m) (i : Fin (m - 1)) :
    treeCoord m w θ i = (θ w i : ℝ) := rfl

private lemma measurable_coe_fin (m : ℕ) :
    Measurable fun (v : Fin (m - 1) → Icc (0 : ℝ) 1) (i : Fin (m - 1)) ↦ (v i : ℝ) :=
  Measurable.of_eval fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)

@[fun_prop]
theorem measurable_treeCoord (m : ℕ) (w : List (Fin m)) : Measurable (treeCoord m w) :=
  (measurable_coe_fin m).comp (measurable_pi_apply (X := fun _ : List (Fin m) ↦
    Fin (m - 1) → Icc (0 : ℝ) 1) w)

theorem identDistrib_eval_nil_treeMeasure {m : ℕ}
    (ν : Measure (Fin (m - 1) → Icc (0 : ℝ) 1)) [IsProbabilityMeasure ν] :
    IdentDistrib (fun θ : TreeSampleSpace m ↦ θ []) id (treeMeasure ν) ν where
  aemeasurable_fst := (measurable_pi_apply (X := fun _ : List (Fin m) ↦
    Fin (m - 1) → Icc (0 : ℝ) 1) []).aemeasurable
  aemeasurable_snd := aemeasurable_id
  map_eq := by
    change Measure.map (fun θ : List (Fin m) → Fin (m - 1) → Icc (0 : ℝ) 1 ↦ θ [])
        (Measure.infinitePi fun _ : List (Fin m) ↦ ν) = Measure.map id ν
    rw [Measure.infinitePi_map_eval, Measure.map_id]

theorem identDistrib_treeCoord_nil {m : ℕ}
    (ν : Measure (Fin (m - 1) → Icc (0 : ℝ) 1)) [IsProbabilityMeasure ν] :
    IdentDistrib (treeCoord m []) (fun (v : Fin (m - 1) → Icc (0 : ℝ) 1) i ↦ (v i : ℝ))
      (treeMeasure ν) ν :=
  (identDistrib_eval_nil_treeMeasure ν).comp (measurable_coe_fin m)

/-- Construct an `IsStatSelfAffineProcess` instance on `TreeSampleSpace m`. -/
theorem isStatSelfAffineProcess_treeMeasure {m : ℕ}
    (ν : Measure (Fin (m - 1) → Icc (0 : ℝ) 1)) [IsProbabilityMeasure ν]
    (hν : ∀ i : Fin (m - 1), ν {v | (v i : ℝ) = 0 ∨ (v i : ℝ) = 1} = 0) :
    IsStatSelfAffineProcess (treeMeasure ν) (treeCoord m) where
  measurable w := measurable_treeCoord m w
  mem_Icc w θ i := (θ w i).2
  iIndepFun := by
    change iIndepFun (fun (w : List (Fin m)) (θ : List (Fin m) → Fin (m - 1) → Icc (0 : ℝ) 1)
      (i : Fin (m - 1)) ↦ (θ w i : ℝ)) (Measure.infinitePi fun _ : List (Fin m) ↦ ν)
    exact iIndepFun_infinitePi (P := fun _ : List (Fin m) ↦ ν)
      (X := fun _ (v : Fin (m - 1) → Icc (0 : ℝ) 1) i ↦ (v i : ℝ)) fun _ ↦ measurable_coe_fin m
  identDistrib w := by
    refine ⟨(measurable_treeCoord m w).aemeasurable, (measurable_treeCoord m []).aemeasurable, ?_⟩
    have hmap : ∀ u : List (Fin m),
        (treeMeasure ν).map (treeCoord m u) = ν.map (fun v i ↦ (v i : ℝ)) := fun u ↦ by
      have hfu : treeCoord m u = (fun (v : Fin (m - 1) → Icc (0 : ℝ) 1) i ↦ (v i : ℝ)) ∘
          (fun θ : TreeSampleSpace m ↦ θ u) := rfl
      rw [hfu]
      change Measure.map ((fun (v : Fin (m - 1) → Icc (0 : ℝ) 1) i ↦ (v i : ℝ)) ∘
          (fun θ : List (Fin m) → Fin (m - 1) → Icc (0 : ℝ) 1 ↦ θ u))
          (Measure.infinitePi fun _ : List (Fin m) ↦ ν) = _
      rw [← Measure.map_map (measurable_coe_fin m) (measurable_pi_apply (X := fun _ : List (Fin m) ↦
        Fin (m - 1) → Icc (0 : ℝ) 1) u), Measure.infinitePi_map_eval]
    rw [hmap w, hmap []]
  ae_not_endpoint i := by
    have hpre : {θ : TreeSampleSpace m | treeCoord m [] θ i = 0 ∨ treeCoord m [] θ i = 1} =
        (fun θ : TreeSampleSpace m ↦ θ []) ⁻¹' {v | (v i : ℝ) = 0 ∨ (v i : ℝ) = 1} := rfl
    have hmset : MeasurableSet {v : Fin (m - 1) → Icc (0 : ℝ) 1 |
        (v i : ℝ) = 0 ∨ (v i : ℝ) = 1} :=
      ((measurable_subtype_coe.comp (measurable_pi_apply i)) (measurableSet_singleton 0)).union
        ((measurable_subtype_coe.comp (measurable_pi_apply i)) (measurableSet_singleton 1))
    rw [hpre, (identDistrib_eval_nil_treeMeasure ν).measure_mem_eq hmset]
    simpa using hν i

/-- Construct a full `IsStatSelfAffine` instance on `TreeSampleSpace m`. -/
theorem isStatSelfAffine_treeMeasure {m : ℕ} (P : UnitPartition m)
    (ν : Measure (Fin (m - 1) → Icc (0 : ℝ) 1)) [IsProbabilityMeasure ν]
    (hν : ∀ i : Fin (m - 1), ν {v | (v i : ℝ) = 0 ∨ (v i : ℝ) = 1} = 0)
    (hdiag : ∀ i : Fin m, i.1 ≠ 0 →
      ν {v | extCoord (fun _ (v : Fin (m - 1) → Icc (0 : ℝ) 1) j ↦ (v j : ℝ)) [] v i.succ -
        extCoord (fun _ (v : Fin (m - 1) → Icc (0 : ℝ) 1) j ↦ (v j : ℝ)) [] v i.castSucc =
          P.len i} < 1) :
    IsStatSelfAffine P (treeMeasure ν) (treeCoord m) :=
  { toIsStatSelfAffineProcess := isStatSelfAffineProcess_treeMeasure ν hν
    prob_signedRatio_eq_len_lt_one := fun i hi ↦ by
      let f : (Fin (m - 1) → ℝ) → ℝ := fun u ↦
        extCoord (fun _ (v : Fin (m - 1) → ℝ) j ↦ v j) [] u i.succ -
          extCoord (fun _ (v : Fin (m - 1) → ℝ) j ↦ v j) [] u i.castSucc
      have hf : Measurable f :=
        measurable_stepSignedRatio (Y := fun _ (v : Fin (m - 1) → ℝ) j ↦ v j) [] i measurable_id
      have hid := (identDistrib_treeCoord_nil (m := m) ν).comp hf
      have hset : {θ : TreeSampleSpace m | baseSignedRatio (treeCoord m) i θ = P.len i} =
          (f ∘ treeCoord m []) ⁻¹' {P.len i} := by
        ext θ; simp [f, baseSignedRatio, stepSignedRatio, extCoord, treeCoord]
      have hset_nu : {v : Fin (m - 1) → Icc (0 : ℝ) 1 |
          extCoord (fun _ (v : Fin (m - 1) → Icc (0 : ℝ) 1) j ↦ (v j : ℝ)) [] v i.succ -
            extCoord (fun _ (v : Fin (m - 1) → Icc (0 : ℝ) 1) j ↦ (v j : ℝ)) [] v i.castSucc =
              P.len i} =
          (f ∘ fun v j ↦ (v j : ℝ)) ⁻¹' {P.len i} := by
        ext v; simp [f, extCoord]
      rw [hset, hid.measure_mem_eq (measurableSet_singleton (P.len i)), ← hset_nu]
      exact hdiag i hi }

end ModelClasses

/-! ### Independence, identical distribution, and almost-sure bounds for vertical ratios -/

section RatioLaws

variable {m : ℕ} {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
  {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}

/-- Parent-indexed independence of step signed ratios $\tilde{a}_{u_a, d_a}$. -/
theorem iIndepFun_stepSignedRatio [IsStatSelfAffineProcess μ Y] {ι : Type*}
    (u : ι → List (Fin m)) (hu : Function.Injective u) (d : ι → Fin m) :
    iIndepFun (fun a θ ↦ stepSignedRatio Y (u a) (d a) θ) μ := by
  have hind : iIndepFun (fun a θ ↦ Y (u a) θ) μ := IsStatSelfAffineProcess.iIndepFun.precomp hu
  have hmeas : ∀ a, Measurable fun v : Fin (m - 1) → ℝ ↦
      stepSignedRatio (fun _ (x : Fin (m - 1) → ℝ) j ↦ x j) [] (d a) v := fun a ↦
    measurable_stepSignedRatio [] (d a) measurable_id
  have hcomp := hind.comp _ hmeas
  convert hcomp using 2 with a; ext θ; simp [stepSignedRatio, extCoord]

/-- Parent-indexed independence of step unsigned ratios $a_{u_a, d_a}$. -/
theorem iIndepFun_stepRatio [IsStatSelfAffineProcess μ Y] {ι : Type*}
    (u : ι → List (Fin m)) (hu : Function.Injective u) (d : ι → Fin m) :
    iIndepFun (fun a θ ↦ stepRatio Y (u a) (d a) θ) μ :=
  (iIndepFun_stepSignedRatio u hu d).comp (fun _ ↦ abs) fun _ ↦ continuous_abs.measurable

/-- Parent-distinct independence of word signed ratios $\tilde{a}_{w_a}$. -/
theorem iIndepFun_wordSignedRatio [IsStatSelfAffineProcess μ Y] {ι : Type*}
    (w : ι → List (Fin m)) (hw_ne : ∀ a, w a ≠ [])
    (hparent : Function.Injective (fun a ↦ (w a).dropLast)) :
    iIndepFun (fun a θ ↦ wordSignedRatio Y (w a) θ) μ := by
  have hcomp := iIndepFun_stepSignedRatio (Y := Y) (μ := μ)
    (fun a ↦ (w a).dropLast) hparent (fun a ↦ (w a).getLast (hw_ne a))
  convert hcomp using 2 with a
  ext θ; exact wordSignedRatio_eq_stepSignedRatio_dropLast Y (hw_ne a) θ

/-- Parent-distinct independence of word unsigned ratios $a_{w_a}$. -/
theorem iIndepFun_wordRatio [IsStatSelfAffineProcess μ Y] {ι : Type*}
    (w : ι → List (Fin m)) (hw_ne : ∀ a, w a ≠ [])
    (hparent : Function.Injective (fun a ↦ (w a).dropLast)) :
    iIndepFun (fun a θ ↦ wordRatio Y (w a) θ) μ :=
  (iIndepFun_wordSignedRatio w hw_ne hparent).comp (fun _ ↦ abs) fun _ ↦ continuous_abs.measurable

/-- Finite-set version of parent-distinct independence for $\{a_w : w \in A\}$. -/
theorem iIndepFun_wordRatio_finset [IsStatSelfAffineProcess μ Y] (A : Finset (List (Fin m)))
    (hne : ∀ w ∈ A, w ≠ [])
    (hparent : ∀ u ∈ A, ∀ v ∈ A, u.dropLast = v.dropLast → u = v) :
    iIndepFun (fun (w : A) θ ↦ wordRatio Y w.1 θ) μ :=
  iIndepFun_wordRatio (fun w : A ↦ w.1) (fun w ↦ hne w.1 w.2)
    fun u v huv ↦ Subtype.ext (hparent u.1 u.2 v.1 v.2 huv)

theorem identDistrib_stepSignedRatio [IsStatSelfAffineProcess μ Y]
    (u : List (Fin m)) (i : Fin m) :
    IdentDistrib (stepSignedRatio Y u i) (baseSignedRatio Y i) μ μ := by
  let g : (Fin (m - 1) → ℝ) → ℝ := fun v ↦
    stepSignedRatio (fun _ (x : Fin (m - 1) → ℝ) j ↦ x j) [] i v
  have hg : Measurable g := measurable_stepSignedRatio [] i measurable_id
  have hid := (IsStatSelfAffineProcess.identDistrib (μ := μ) (Y := Y) u).comp hg
  convert hid using 1 <;> ext θ <;> simp [g, baseSignedRatio, stepSignedRatio, extCoord]

theorem identDistrib_stepRatio [IsStatSelfAffineProcess μ Y]
    (u : List (Fin m)) (i : Fin m) :
    IdentDistrib (stepRatio Y u i) (baseRatio Y i) μ μ :=
  (identDistrib_stepSignedRatio u i).comp continuous_abs.measurable

theorem identDistrib_wordSignedRatio [IsStatSelfAffineProcess μ Y]
    {w : List (Fin m)} (hw : w ≠ []) :
    IdentDistrib (wordSignedRatio Y w) (baseSignedRatio Y (w.getLast hw)) μ μ := by
  have h : wordSignedRatio Y w = stepSignedRatio Y w.dropLast (w.getLast hw) := by
    ext θ; exact wordSignedRatio_eq_stepSignedRatio_dropLast Y hw θ
  rw [h]; exact identDistrib_stepSignedRatio w.dropLast (w.getLast hw)

theorem identDistrib_wordRatio [IsStatSelfAffineProcess μ Y]
    {w : List (Fin m)} (hw : w ≠ []) :
    IdentDistrib (wordRatio Y w) (baseRatio Y (w.getLast hw)) μ μ :=
  (identDistrib_wordSignedRatio hw).comp continuous_abs.measurable

theorem integral_stepRatio_eq [IsStatSelfAffineProcess μ Y]
    (u : List (Fin m)) (i : Fin m) :
    ∫ θ, stepRatio Y u i θ ∂μ = ∫ θ, baseRatio Y i θ ∂μ :=
  (identDistrib_stepRatio u i).integral_eq

theorem integral_wordRatio_eq [IsStatSelfAffineProcess μ Y]
    {w : List (Fin m)} (hw : w ≠ []) :
    ∫ θ, wordRatio Y w θ ∂μ = ∫ θ, baseRatio Y (w.getLast hw) θ ∂μ :=
  (identDistrib_wordRatio hw).integral_eq

theorem integrable_baseRatio_rpow [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y]
    (i : Fin m) {r : ℝ} (hr : 0 ≤ r) : Integrable (fun θ ↦ baseRatio Y i θ ^ r) μ := by
  have hm : Measurable fun θ ↦ baseRatio Y i θ ^ r :=
    (measurable_baseRatio i (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) [])).pow_const r
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (baseRatio_nonneg Y i θ) r)]
  exact Real.rpow_le_one (baseRatio_nonneg Y i θ)
    (baseRatio_le_one Y i θ (IsStatSelfAffineProcess.mem_Icc (μ := μ) [] θ)) hr

theorem integrable_wordHeight_rpow [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y]
    (w : List (Fin m)) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun θ ↦ wordHeight Y w θ ^ r) μ := by
  have hm : Measurable fun θ ↦ wordHeight Y w θ ^ r :=
    (measurable_wordHeight w (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y))).pow_const r
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (wordHeight_nonneg Y w θ) r)]
  exact Real.rpow_le_one (wordHeight_nonneg Y w θ)
    (wordHeight_le_one Y w θ (fun u j ↦ IsStatSelfAffineProcess.mem_Icc (μ := μ) u θ j)) hr

private lemma ae_zero_lt_and_lt_one [IsStatSelfAffineProcess μ Y] (j : Fin (m - 1)) :
    ∀ᵐ θ ∂μ, 0 < Y [] θ j ∧ Y [] θ j < 1 := by
  have hnull : μ {θ | Y [] θ j = 0 ∨ Y [] θ j = 1} = 0 :=
    IsStatSelfAffineProcess.ae_not_endpoint j
  rw [ae_iff]
  have hsub : {a | ¬ (0 < Y [] a j ∧ Y [] a j < 1)} ⊆ {θ | Y [] θ j = 0 ∨ Y [] θ j = 1} := by
    intro θ hθ
    have hmem := IsStatSelfAffineProcess.mem_Icc (μ := μ) (Y := Y) [] θ j
    by_contra hnot
    simp only [mem_ofPred_eq, not_or] at hnot
    exact hθ ⟨lt_of_le_of_ne hmem.1 (Ne.symm hnot.1), lt_of_le_of_ne hmem.2 hnot.2⟩
  exact measure_mono_null hsub hnull

/-- Almost surely $a_i < 1$ for every $i \in \mathrm{Fin}\, m$. -/
theorem ae_baseRatio_lt_one (P : UnitPartition m) [IsStatSelfAffineProcess μ Y]
    (i : Fin m) : ∀ᵐ θ ∂μ, baseRatio Y i θ < 1 := by
  have hm2 : 2 ≤ m := P.two_le
  have hall : ∀ᵐ θ ∂μ, ∀ j : Fin (m - 1), 0 < Y [] θ j ∧ Y [] θ j < 1 :=
    ae_all_iff.mpr fun j ↦ ae_zero_lt_and_lt_one j
  filter_upwards [hall] with θ hθ
  have hle : baseRatio Y i θ ≤ 1 :=
    baseRatio_le_one Y i θ (IsStatSelfAffineProcess.mem_Icc (μ := μ) [] θ)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rw [baseRatio_def, stepRatio_def, stepSignedRatio_def] at heq
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · have hlt : 0 < m - 1 := by omega
    have hcast : i.castSucc = 0 := by ext; exact hi0
    have hsucc : i.succ = ⟨1, by omega⟩ := by ext; simp [hi0]
    have hcoord1 : extCoord Y [] θ i.succ = Y [] θ ⟨0, hlt⟩ := by
      rw [hsucc]; exact extCoord_succ_of_lt Y [] θ ⟨0, hlt⟩
    rw [hcast, extCoord_zero, sub_zero, hcoord1,
      abs_of_nonneg (IsStatSelfAffineProcess.mem_Icc (μ := μ) [] θ _).1] at heq
    exact (hθ ⟨0, hlt⟩).2.ne heq
  · rcases eq_or_ne i.1 (m - 1) with him | him
    · have hi_succ_last : i.succ = Fin.last m := by ext; simp [him]; omega
      have hlt : i.1 - 1 < m - 1 := by omega
      have hcast : i.castSucc = ⟨(i.1 - 1) + 1, by omega⟩ := by ext; simp; omega
      have hcoord0 : extCoord Y [] θ i.castSucc = Y [] θ ⟨i.1 - 1, hlt⟩ := by
        rw [hcast]; exact extCoord_succ_of_lt Y [] θ ⟨i.1 - 1, hlt⟩
      have hcoord1 : extCoord Y [] θ i.succ = 1 := by rw [hi_succ_last, extCoord_last Y [] θ P.pos]
      rw [hcoord1, hcoord0] at heq
      have hmem := IsStatSelfAffineProcess.mem_Icc (μ := μ) (Y := Y) [] θ ⟨i.1 - 1, hlt⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hmem.2)] at heq
      have hy0 : Y [] θ ⟨i.1 - 1, hlt⟩ = 0 := by linarith
      exact (hθ ⟨i.1 - 1, hlt⟩).1.ne' hy0
    · have hlt0 : i.1 - 1 < m - 1 := by omega
      have hlt1 : i.1 < m - 1 := by omega
      have hcast : i.castSucc = ⟨(i.1 - 1) + 1, by omega⟩ := by ext; simp; omega
      have hsucc : i.succ = ⟨i.1 + 1, by omega⟩ := by ext; rfl
      have hcoord0 : extCoord Y [] θ i.castSucc = Y [] θ ⟨i.1 - 1, hlt0⟩ := by
        rw [hcast]; exact extCoord_succ_of_lt Y [] θ ⟨i.1 - 1, hlt0⟩
      have hcoord1 : extCoord Y [] θ i.succ = Y [] θ ⟨i.1, hlt1⟩ := by
        rw [hsucc]; exact extCoord_succ_of_lt Y [] θ ⟨i.1, hlt1⟩
      rw [hcoord1, hcoord0] at heq
      have hy0 := hθ ⟨i.1 - 1, hlt0⟩
      have hy1 := hθ ⟨i.1, hlt1⟩
      rcases abs_eq (zero_le_one' ℝ) |>.mp heq with hpos | hneg <;> linarith

/-- Almost surely $0 < a_0$. -/
theorem ae_baseRatio_zero_pos (P : UnitPartition m) [IsStatSelfAffineProcess μ Y] :
    ∀ᵐ θ ∂μ, 0 < baseRatio Y ⟨0, P.pos⟩ θ := by
  have hm2 : 2 ≤ m := P.two_le
  have h0lt : 0 < m - 1 := by omega
  filter_upwards [ae_zero_lt_and_lt_one (μ := μ) (Y := Y) ⟨0, h0lt⟩] with θ hθ
  have hcast : (⟨0, P.pos⟩ : Fin m).castSucc = 0 := by ext; rfl
  have hsucc : (⟨0, P.pos⟩ : Fin m).succ = ⟨1, by omega⟩ := by ext; rfl
  have hcoord1 : extCoord Y [] θ (⟨0, P.pos⟩ : Fin m).succ = Y [] θ ⟨0, h0lt⟩ := by
    rw [hsucc]; exact extCoord_succ_of_lt Y [] θ ⟨0, h0lt⟩
  rw [baseRatio_def, stepRatio_def, stepSignedRatio_def, hcast, extCoord_zero, sub_zero, hcoord1,
    abs_of_pos hθ.1]
  exact hθ.1

/-- Almost surely $0 < a_{m-1}$. -/
theorem ae_baseRatio_last_pos (P : UnitPartition m) [IsStatSelfAffineProcess μ Y] :
    ∀ᵐ θ ∂μ, 0 < baseRatio Y ⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩ θ := by
  have hm2 : 2 ≤ m := P.two_le
  have hlt : m - 2 < m - 1 := by omega
  filter_upwards [ae_zero_lt_and_lt_one (μ := μ) (Y := Y) ⟨m - 2, hlt⟩] with θ hθ
  have hlast : (⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩ : Fin m).succ = Fin.last m := by
    ext; simp [Nat.sub_add_cancel P.pos]
  have hcast : (⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩ : Fin m).castSucc =
      ⟨m - 2 + 1, by omega⟩ := by ext; simp; omega
  have hcoord0 : extCoord Y [] θ (⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩ : Fin m).castSucc =
      Y [] θ ⟨m - 2, hlt⟩ := by rw [hcast]; exact extCoord_succ_of_lt Y [] θ ⟨m - 2, hlt⟩
  rw [baseRatio_def, stepRatio_def, stepSignedRatio_def, hlast, extCoord_last Y [] θ P.pos,
    hcoord0, abs_of_pos (sub_pos.mpr hθ.2)]
  exact sub_pos.mpr hθ.2

private lemma integral_strict_lt_of_ae_le_ae_lt [IsProbabilityMeasure μ] {f g : Θ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : ∀ᵐ θ ∂μ, f θ ≤ g θ) (hlt : ∀ᵐ θ ∂μ, f θ < g θ) :
    ∫ θ, f θ ∂μ < ∫ θ, g θ ∂μ := by
  refine lt_of_le_of_ne (integral_mono_ae hf hg hle) fun heq ↦ ?_
  have hae_eq : f =ᵐ[μ] g := (integral_eq_iff_of_ae_le hf hg hle).mp heq
  have hae_false : ∀ᵐ θ ∂μ, False := by
    filter_upwards [hae_eq, hlt] with θ h1 h2; exact h2.ne h1
  have h1 : μ univ = 0 :=
    measure_mono_null (fun _ _ ↦ by simp) (ae_iff.mp hae_false)
  rw [measure_univ] at h1
  exact one_ne_zero h1

theorem integral_baseRatio_lt_one (P : UnitPartition m) [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (i : Fin m) : ∫ θ, baseRatio Y i θ ∂μ < 1 := by
  have hint : Integrable (baseRatio Y i) μ := by
    simpa using integrable_baseRatio_rpow (μ := μ) (Y := Y) i zero_le_one
  have hlt : ∫ θ, baseRatio Y i θ ∂μ < ∫ _ : Θ, (1 : ℝ) ∂μ :=
    integral_strict_lt_of_ae_le_ae_lt hint (integrable_const 1)
      (ae_of_all μ fun θ ↦ baseRatio_le_one Y i θ (IsStatSelfAffineProcess.mem_Icc (μ := μ) [] θ))
      (ae_baseRatio_lt_one P i)
  simpa using hlt

theorem integral_baseRatio_zero_pos (P : UnitPartition m) [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] : 0 < ∫ θ, baseRatio Y ⟨0, P.pos⟩ θ ∂μ := by
  have hint : Integrable (baseRatio Y ⟨0, P.pos⟩) μ := by
    simpa using integrable_baseRatio_rpow (μ := μ) (Y := Y) ⟨0, P.pos⟩ zero_le_one
  have hlt : ∫ _ : Θ, (0 : ℝ) ∂μ < ∫ θ, baseRatio Y ⟨0, P.pos⟩ θ ∂μ :=
    integral_strict_lt_of_ae_le_ae_lt (integrable_const 0) hint
      (ae_of_all μ fun θ ↦ baseRatio_nonneg Y _ θ) (ae_baseRatio_zero_pos P)
  simpa using hlt

theorem integral_baseRatio_last_pos (P : UnitPartition m) [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    0 < ∫ θ, baseRatio Y ⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩ θ ∂μ := by
  have hint : Integrable (baseRatio Y ⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩) μ := by
    simpa using integrable_baseRatio_rpow (μ := μ) (Y := Y) _ zero_le_one
  have hlt : ∫ _ : Θ, (0 : ℝ) ∂μ <
      ∫ θ, baseRatio Y ⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩ θ ∂μ :=
    integral_strict_lt_of_ae_le_ae_lt (integrable_const 0) hint
      (ae_of_all μ fun θ ↦ baseRatio_nonneg Y _ θ) (ae_baseRatio_last_pos P)
  simpa using hlt

end RatioLaws

end Papers.arxiv_2208_00035

