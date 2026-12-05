module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Ryland Williams, Hunter Scott
   Heidenreich, "To Know by the Company Words Keep and What Else Lies in the Vicinity",
   arXiv:2205.00148 (v1), https://arxiv.org/abs/2205.00148. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analogical Dissonance and Corpus Bias Probing

Formalizes Section 5 (`\subsection{Bias Measurement via Analogies}` and
`\subsection{Analogical-Bias Probing Experiment}`) of Williams and Heidenreich
(`arXiv:2205.00148v1`): the unnormalized and normalized analogical dissonance `\Delta(x, y | D)`
between word dyads, symmetry, identity of indiscernibles (equal frequency ratios), triangle
inequality, normalization bounds (`[0, 1]` when one dyad has frequency ratio `1`, and `[0, 2]` in
general), token-frequency-weighted category dissonance `D_D(A)`, and comparative corpus probing
`D_G(A) - D_W(A)`.

## Main declarations

- `Papers.arxiv_2205_00148.unnormDissonance`: unnormalized log-frequency-ratio dissonance
  `|log((f x.1 * f y.2) / (f x.2 * f y.1))|`.
- `Papers.arxiv_2205_00148.maxLogFreq`: maximum log-unigram frequency `max_{l ∈ V} log (f l)`.
- `Papers.arxiv_2205_00148.minLogFreq`: minimum log-unigram frequency `min_{l ∈ V} log (f l)`.
- `Papers.arxiv_2205_00148.analogicalDissonance`: normalized analogical dissonance
  `\Delta(x, y | D) = unnormDissonance f x y / maxLogFreq f`.
- `Papers.arxiv_2205_00148.analogicalDissonance_eq_zero_iff`: `\Delta(x, y | D) = 0` iff
  `f x.1 * f y.2 = f x.2 * f y.1` for strictly positive frequencies with `maxLogFreq f > 0`.
- `Papers.arxiv_2205_00148.analogicalDissonance_triangle`: triangle inequality for `\Delta`.
- `Papers.arxiv_2205_00148.analogicalDissonance_le_two`: general upper bound `\Delta ≤ 2`
  (sharpened by `analogicalDissonance_le_two_mul_one_sub_ratio`).
- `Papers.arxiv_2205_00148.analogicalDissonance_le_one_of_ratio_one`: `\Delta(x, y | D) ≤ 1`
  whenever `1 ≤ f l` for all `l` and at least one dyad has ratio `1`.
- `Papers.arxiv_2205_00148.dyadTokenWeight`: total token frequency weight
  `f a.1.1 + f a.1.2 + f a.2.1 + f a.2.2` of an analogy pair `a`.
- `Papers.arxiv_2205_00148.weightedAnalogyDissonance`: weighted category dissonance `D_D(A)`.
- `Papers.arxiv_2205_00148.exists_nondegenerate_dissonance_comparison`: concrete two-corpus
  witness exhibiting opposite signs of `D_G(A) - D_W(A)` across two analogy categories.

## Source correspondence

- `acl_latex.tex:195-206` (Eq. 8): definition of normalized analogical
  dissonance `\Delta(x, y \mid \mathcal{D})` and its `[0, 1]` normalization property.
- `acl_latex.tex:216-220`: token-frequency-weighted analogy-set average `D_{\mathcal{D}}(A)` and
  between-corpus comparison `D_{\mathcal{G}}(A) - D_{\mathcal{W}}(A)`.
-/

public section

namespace Papers.arxiv_2205_00148

section UnnormDissonance

variable {V : Type*}

/-- Unnormalized analogical dissonance `|log((f x.1 * f y.2) / (f x.2 * f y.1))|` between dyads
`x = (t, s)` and `y = (t̃, s̃)` under unigram frequency function `f`. -/
noncomputable def unnormDissonance (f : V → ℝ) (x y : V × V) : ℝ :=
  |Real.log ((f x.1 * f y.2) / (f x.2 * f y.1))|

/-- Definitional unfolding of `unnormDissonance`. -/
lemma unnormDissonance_def (f : V → ℝ) (x y : V × V) :
    unnormDissonance f x y = |Real.log ((f x.1 * f y.2) / (f x.2 * f y.1))| := by
  rw [unnormDissonance]

/-- Unnormalized dissonance is always nonnegative. -/
theorem unnormDissonance_nonneg (f : V → ℝ) (x y : V × V) :
    0 ≤ unnormDissonance f x y := by
  rw [unnormDissonance_def]
  exact abs_nonneg _

/-- Unnormalized dissonance is symmetric in the two dyads `x` and `y`. -/
theorem unnormDissonance_symm (f : V → ℝ) (x y : V × V) :
    unnormDissonance f x y = unnormDissonance f y x := by
  rw [unnormDissonance_def, unnormDissonance_def]
  have hinv : (f y.1 * f x.2) / (f y.2 * f x.1) =
      ((f x.1 * f y.2) / (f x.2 * f y.1))⁻¹ := by
    rw [inv_div]
    ring
  rw [hinv, Real.log_inv, abs_neg]

/-- Unnormalized dissonance of a dyad with itself vanishes whenever its token frequencies are
nonzero. -/
@[simp]
theorem unnormDissonance_self (f : V → ℝ) {x : V × V} (hx1 : f x.1 ≠ 0) (hx2 : f x.2 ≠ 0) :
    unnormDissonance f x x = 0 := by
  rw [unnormDissonance_def, mul_comm (f x.2) (f x.1), div_self (mul_ne_zero hx1 hx2),
    Real.log_one, abs_zero]

/-- Unnormalized dissonance equals the absolute difference of log-frequency differences
`|(log (f x.1) - log (f x.2)) - (log (f y.1) - log (f y.2))|` when all four frequencies are
nonzero. -/
theorem unnormDissonance_eq_abs_sub {f : V → ℝ} {x y : V × V}
    (hx1 : f x.1 ≠ 0) (hx2 : f x.2 ≠ 0) (hy1 : f y.1 ≠ 0) (hy2 : f y.2 ≠ 0) :
    unnormDissonance f x y =
      |(Real.log (f x.1) - Real.log (f x.2)) - (Real.log (f y.1) - Real.log (f y.2))| := by
  rw [unnormDissonance_def, Real.log_div (mul_ne_zero hx1 hy2) (mul_ne_zero hx2 hy1),
    Real.log_mul hx1 hy2, Real.log_mul hx2 hy1]
  congr 1
  ring

/-- Triangle inequality for unnormalized analogical dissonance on nonzero-frequency tokens. -/
theorem unnormDissonance_triangle {f : V → ℝ} {x y z : V × V}
    (hx1 : f x.1 ≠ 0) (hx2 : f x.2 ≠ 0) (hy1 : f y.1 ≠ 0) (hy2 : f y.2 ≠ 0)
    (hz1 : f z.1 ≠ 0) (hz2 : f z.2 ≠ 0) :
    unnormDissonance f x z ≤ unnormDissonance f x y + unnormDissonance f y z := by
  rw [unnormDissonance_eq_abs_sub hx1 hx2 hz1 hz2,
    unnormDissonance_eq_abs_sub hx1 hx2 hy1 hy2,
    unnormDissonance_eq_abs_sub hy1 hy2 hz1 hz2]
  exact abs_sub_le _ _ _

end UnnormDissonance

section NormalizedDissonance

variable {V : Type*} [Fintype V] [Nonempty V]

/-- Maximum log-unigram frequency `max_{l ∈ V} log (f l)` over a nonempty finite vocabulary. -/
noncomputable def maxLogFreq (f : V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun l ↦ Real.log (f l))

/-- Definitional unfolding of `maxLogFreq`. -/
lemma maxLogFreq_def (f : V → ℝ) :
    maxLogFreq f = Finset.univ.sup' Finset.univ_nonempty (fun l ↦ Real.log (f l)) := by
  rw [maxLogFreq]

/-- Minimum log-unigram frequency `min_{l ∈ V} log (f l)` over a nonempty finite vocabulary. -/
noncomputable def minLogFreq (f : V → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun l ↦ Real.log (f l))

/-- Definitional unfolding of `minLogFreq`. -/
lemma minLogFreq_def (f : V → ℝ) :
    minLogFreq f = Finset.univ.inf' Finset.univ_nonempty (fun l ↦ Real.log (f l)) := by
  rw [minLogFreq]

/-- Every token's log-frequency is bounded above by `maxLogFreq f`. -/
theorem log_le_maxLogFreq (f : V → ℝ) (l : V) :
    Real.log (f l) ≤ maxLogFreq f := by
  rw [maxLogFreq_def]
  exact Finset.le_sup' (fun w ↦ Real.log (f w)) (Finset.mem_univ l)

/-- Every token's log-frequency is bounded below by `minLogFreq f`. -/
theorem minLogFreq_le_log (f : V → ℝ) (l : V) :
    minLogFreq f ≤ Real.log (f l) := by
  rw [minLogFreq_def]
  exact Finset.inf'_le (fun w ↦ Real.log (f w)) (Finset.mem_univ l)

/-- `minLogFreq f ≤ maxLogFreq f` on any nonempty finite vocabulary. -/
theorem minLogFreq_le_maxLogFreq (f : V → ℝ) :
    minLogFreq f ≤ maxLogFreq f := by
  obtain ⟨l⟩ := ‹Nonempty V›
  exact (minLogFreq_le_log f l).trans (log_le_maxLogFreq f l)

/-- `0 ≤ maxLogFreq f` whenever at least one token has frequency `≥ 1`. -/
theorem maxLogFreq_nonneg {f : V → ℝ} (hl : ∃ l : V, 1 ≤ f l) :
    0 ≤ maxLogFreq f := by
  obtain ⟨l, hfl⟩ := hl
  have hlog : 0 ≤ Real.log (f l) := Real.log_nonneg hfl
  exact hlog.trans (log_le_maxLogFreq f l)

/-- `0 < maxLogFreq f` whenever at least one token has frequency `> 1`. -/
theorem maxLogFreq_pos {f : V → ℝ} (hl : ∃ l : V, 1 < f l) :
    0 < maxLogFreq f := by
  obtain ⟨l, hfl⟩ := hl
  have hlog : 0 < Real.log (f l) := Real.log_pos hfl
  exact hlog.trans_le (log_le_maxLogFreq f l)

/-- `0 ≤ minLogFreq f` whenever every token has frequency `≥ 1`. -/
theorem minLogFreq_nonneg {f : V → ℝ} (hf : ∀ l : V, 1 ≤ f l) :
    0 ≤ minLogFreq f := by
  rw [minLogFreq_def]
  exact Finset.le_inf' Finset.univ_nonempty (fun w ↦ Real.log (f w))
    (fun w _ ↦ Real.log_nonneg (hf w))

/-- Normalized analogical dissonance `\Delta(x, y | D) = unnormDissonance f x y / maxLogFreq f`
between dyads `x = (t, s)` and `y = (t̃, s̃)` (Eq. 8 of `arXiv:2205.00148v1`). -/
noncomputable def analogicalDissonance (f : V → ℝ) (x y : V × V) : ℝ :=
  unnormDissonance f x y / maxLogFreq f

/-- Definitional unfolding of `analogicalDissonance`. -/
lemma analogicalDissonance_def (f : V → ℝ) (x y : V × V) :
    analogicalDissonance f x y = unnormDissonance f x y / maxLogFreq f := by
  rw [analogicalDissonance]

/-- Normalized analogical dissonance is symmetric in `x` and `y`. -/
theorem analogicalDissonance_symm (f : V → ℝ) (x y : V × V) :
    analogicalDissonance f x y = analogicalDissonance f y x := by
  rw [analogicalDissonance_def, analogicalDissonance_def, unnormDissonance_symm]

/-- Normalized analogical dissonance of a dyad with itself vanishes when its token frequencies
are nonzero. -/
@[simp]
theorem analogicalDissonance_self (f : V → ℝ) {x : V × V} (hx1 : f x.1 ≠ 0) (hx2 : f x.2 ≠ 0) :
    analogicalDissonance f x x = 0 := by
  rw [analogicalDissonance_def, unnormDissonance_self f hx1 hx2, zero_div]

/-- Normalized analogical dissonance is nonnegative when `∃ l, 1 ≤ f l`. -/
theorem analogicalDissonance_nonneg {f : V → ℝ} (hl : ∃ l : V, 1 ≤ f l) (x y : V × V) :
    0 ≤ analogicalDissonance f x y := by
  rw [analogicalDissonance_def]
  exact div_nonneg (unnormDissonance_nonneg f x y) (maxLogFreq_nonneg hl)

/-- Normalized analogical dissonance vanishes iff the cross-products of frequencies match
(`f x.1 * f y.2 = f x.2 * f y.1`), for strictly positive frequencies with `∃ l, 1 < f l`. -/
theorem analogicalDissonance_eq_zero_iff {f : V → ℝ} (hf : ∀ l : V, 0 < f l)
    (hmax : ∃ l : V, 1 < f l) (x y : V × V) :
    analogicalDissonance f x y = 0 ↔ f x.1 * f y.2 = f x.2 * f y.1 := by
  have hm : 0 < maxLogFreq f := maxLogFreq_pos hmax
  have hnum : 0 < f x.1 * f y.2 := mul_pos (hf x.1) (hf y.2)
  have hden : 0 < f x.2 * f y.1 := mul_pos (hf x.2) (hf y.1)
  have hratio : 0 < (f x.1 * f y.2) / (f x.2 * f y.1) := div_pos hnum hden
  rw [analogicalDissonance_def, div_eq_zero_iff, or_iff_left hm.ne', unnormDissonance_def,
    abs_eq_zero, Real.log_eq_zero, or_iff_right hratio.ne',
    or_iff_left (by linarith : (f x.1 * f y.2) / (f x.2 * f y.1) ≠ -1),
    div_eq_one_iff_eq hden.ne']

/-- Equivalent frequency-ratio characterization `analogicalDissonance f x y = 0 ↔
f x.1 / f x.2 = f y.1 / f y.2`. -/
theorem analogicalDissonance_eq_zero_iff_div {f : V → ℝ} (hf : ∀ l : V, 0 < f l)
    (hmax : ∃ l : V, 1 < f l) (x y : V × V) :
    analogicalDissonance f x y = 0 ↔ f x.1 / f x.2 = f y.1 / f y.2 := by
  rw [analogicalDissonance_eq_zero_iff hf hmax x y,
    div_eq_div_iff (hf x.2).ne' (hf y.2).ne', mul_comm (f y.1) (f x.2)]

/-- Triangle inequality for normalized analogical dissonance. -/
theorem analogicalDissonance_triangle {f : V → ℝ} (hf : ∀ l : V, 0 < f l)
    (hmax : ∃ l : V, 1 < f l) (x y z : V × V) :
    analogicalDissonance f x z ≤ analogicalDissonance f x y + analogicalDissonance f y z := by
  have hm : 0 ≤ maxLogFreq f := (maxLogFreq_pos hmax).le
  rw [analogicalDissonance_def, analogicalDissonance_def, analogicalDissonance_def, ← add_div]
  exact div_le_div_of_nonneg_right
    (unnormDissonance_triangle (hf x.1).ne' (hf x.2).ne' (hf y.1).ne' (hf y.2).ne'
      (hf z.1).ne' (hf z.2).ne') hm

private lemma abs_log_sub_log_le_spread (f : V → ℝ) (p : V × V) :
    |Real.log (f p.1) - Real.log (f p.2)| ≤ maxLogFreq f - minLogFreq f := by
  rw [abs_le]
  have h1_lo := minLogFreq_le_log f p.1
  have h1_hi := log_le_maxLogFreq f p.1
  have h2_lo := minLogFreq_le_log f p.2
  have h2_hi := log_le_maxLogFreq f p.2
  constructor <;> linarith

/-- Sharp general upper bound `\Delta(x, y | D) ≤ 2 * (1 - minLogFreq f / maxLogFreq f)` for
arbitrary dyads `x, y` when `∃ l, 1 < f l` and `∀ l, 0 < f l`. -/
theorem analogicalDissonance_le_two_mul_one_sub_ratio {f : V → ℝ} (hf : ∀ l : V, 0 < f l)
    (hmax : ∃ l : V, 1 < f l) (x y : V × V) :
    analogicalDissonance f x y ≤ 2 * (1 - minLogFreq f / maxLogFreq f) := by
  have hm : 0 < maxLogFreq f := maxLogFreq_pos hmax
  have hunnorm : unnormDissonance f x y ≤ 2 * (maxLogFreq f - minLogFreq f) := by
    rw [unnormDissonance_eq_abs_sub (hf x.1).ne' (hf x.2).ne' (hf y.1).ne' (hf y.2).ne']
    have hsub : |(Real.log (f x.1) - Real.log (f x.2)) - (Real.log (f y.1) - Real.log (f y.2))| ≤
        |Real.log (f x.1) - Real.log (f x.2)| + |Real.log (f y.1) - Real.log (f y.2)| :=
      abs_sub _ _
    have hx := abs_log_sub_log_le_spread f x
    have hy := abs_log_sub_log_le_spread f y
    linarith
  rw [analogicalDissonance_def]
  have hdiv : unnormDissonance f x y / maxLogFreq f ≤
      (2 * (maxLogFreq f - minLogFreq f)) / maxLogFreq f :=
    div_le_div_of_nonneg_right hunnorm hm.le
  have heq : (2 * (maxLogFreq f - minLogFreq f)) / maxLogFreq f =
      2 * (1 - minLogFreq f / maxLogFreq f) := by
    field_simp [hm.ne']
  linarith

/-- General upper bound `\Delta(x, y | D) ≤ 2` when `∀ l, 1 ≤ f l` and `∃ l, 1 < f l`. -/
theorem analogicalDissonance_le_two {f : V → ℝ} (hf : ∀ l : V, 1 ≤ f l)
    (hmax : ∃ l : V, 1 < f l) (x y : V × V) :
    analogicalDissonance f x y ≤ 2 := by
  have hf_pos : ∀ l : V, 0 < f l := fun l ↦ lt_of_lt_of_le zero_lt_one (hf l)
  have hm : 0 < maxLogFreq f := maxLogFreq_pos hmax
  have hmin : 0 ≤ minLogFreq f := minLogFreq_nonneg hf
  have hratio : 0 ≤ minLogFreq f / maxLogFreq f := div_nonneg hmin hm.le
  have hsharp := analogicalDissonance_le_two_mul_one_sub_ratio hf_pos hmax x y
  linarith

/-- Normalization upper bound `\Delta(x, y | D) ≤ 1` (`acl_latex.tex:205`) when `∀ l, 1 ≤ f l`,
`∃ l, 1 < f l`, and at least one of the two dyads has equal token frequencies (`ratio = 1`). -/
theorem analogicalDissonance_le_one_of_ratio_one {f : V → ℝ} (hf : ∀ l : V, 1 ≤ f l)
    (hmax : ∃ l : V, 1 < f l) {x y : V × V} (hratio : f x.1 = f x.2 ∨ f y.1 = f y.2) :
    analogicalDissonance f x y ≤ 1 := by
  have hf_pos : ∀ l : V, 0 < f l := fun l ↦ lt_of_lt_of_le zero_lt_one (hf l)
  have hm : 0 < maxLogFreq f := maxLogFreq_pos hmax
  have hmin : 0 ≤ minLogFreq f := minLogFreq_nonneg hf
  have hunnorm : unnormDissonance f x y ≤ maxLogFreq f := by
    rw [unnormDissonance_eq_abs_sub (hf_pos x.1).ne' (hf_pos x.2).ne'
      (hf_pos y.1).ne' (hf_pos y.2).ne']
    rcases hratio with hx | hy
    · rw [hx, sub_self, zero_sub, abs_neg]
      have hy_le := abs_log_sub_log_le_spread f y
      linarith
    · rw [hy, sub_self, sub_zero]
      have hx_le := abs_log_sub_log_le_spread f x
      linarith
  rw [analogicalDissonance_def, div_le_one hm]
  exact hunnorm

end NormalizedDissonance

section WeightedCategoryDissonance

variable {V : Type*}

/-- Token-frequency weight `f a.1.1 + f a.1.2 + f a.2.1 + f a.2.2` of an analogy pair `a`
(`acl_latex.tex:219`). -/
def dyadTokenWeight (f : V → ℝ) (a : (V × V) × (V × V)) : ℝ :=
  f a.1.1 + f a.1.2 + f a.2.1 + f a.2.2

/-- Definitional unfolding of `dyadTokenWeight`. -/
lemma dyadTokenWeight_def (f : V → ℝ) (a : (V × V) × (V × V)) :
    dyadTokenWeight f a = f a.1.1 + f a.1.2 + f a.2.1 + f a.2.2 := by
  rw [dyadTokenWeight]

/-- Token-frequency weight is nonnegative when `∀ l, 0 ≤ f l`. -/
theorem dyadTokenWeight_nonneg {f : V → ℝ} (hf : ∀ l : V, 0 ≤ f l)
    (a : (V × V) × (V × V)) : 0 ≤ dyadTokenWeight f a := by
  rw [dyadTokenWeight_def]
  have h1 := hf a.1.1
  have h2 := hf a.1.2
  have h3 := hf a.2.1
  have h4 := hf a.2.2
  linarith

/-- Token-frequency weight is strictly positive when `∀ l, 0 < f l`. -/
theorem dyadTokenWeight_pos {f : V → ℝ} (hf : ∀ l : V, 0 < f l)
    (a : (V × V) × (V × V)) : 0 < dyadTokenWeight f a := by
  rw [dyadTokenWeight_def]
  have h1 := hf a.1.1
  have h2 := hf a.1.2
  have h3 := hf a.2.1
  have h4 := hf a.2.2
  linarith

variable [Fintype V] [Nonempty V]

/-- Weighted average analogical dissonance
`D_D(A) = (∑ a ∈ A, w a * \Delta(a.1, a.2 | D)) / ∑ a ∈ A, w a` across an analogy set `A`
(`acl_latex.tex:219`). -/
noncomputable def weightedAnalogyDissonance (f : V → ℝ)
    (w : (V × V) × (V × V) → ℝ) (A : Finset ((V × V) × (V × V))) : ℝ :=
  (∑ a ∈ A, w a * analogicalDissonance f a.1 a.2) / ∑ a ∈ A, w a

/-- Definitional unfolding of `weightedAnalogyDissonance`. -/
lemma weightedAnalogyDissonance_def (f : V → ℝ)
    (w : (V × V) × (V × V) → ℝ) (A : Finset ((V × V) × (V × V))) :
    weightedAnalogyDissonance f w A =
      (∑ a ∈ A, w a * analogicalDissonance f a.1 a.2) / ∑ a ∈ A, w a := by
  rw [weightedAnalogyDissonance]

/-- On a singleton analogy set `{a}` with nonzero weight `w a ≠ 0`, `weightedAnalogyDissonance`
reduces to `analogicalDissonance f a.1 a.2`. -/
@[simp]
theorem weightedAnalogyDissonance_singleton (f : V → ℝ) {w : (V × V) × (V × V) → ℝ}
    {a : (V × V) × (V × V)} (hw : w a ≠ 0) :
    weightedAnalogyDissonance f w {a} = analogicalDissonance f a.1 a.2 := by
  rw [weightedAnalogyDissonance_def, Finset.sum_singleton, Finset.sum_singleton,
    mul_div_cancel_left₀ _ hw]

/-- Weighted analogy dissonance is nonnegative when weights are nonnegative and `∃ l, 1 ≤ f l`. -/
theorem weightedAnalogyDissonance_nonneg {f : V → ℝ} (hl : ∃ l : V, 1 ≤ f l)
    {w : (V × V) × (V × V) → ℝ} {A : Finset ((V × V) × (V × V))}
    (hw : ∀ a ∈ A, 0 ≤ w a) :
    0 ≤ weightedAnalogyDissonance f w A := by
  rw [weightedAnalogyDissonance_def]
  refine div_nonneg (Finset.sum_nonneg fun a ha ↦ ?_) (Finset.sum_nonneg hw)
  exact mul_nonneg (hw a ha) (analogicalDissonance_nonneg hl a.1 a.2)

/-- If every analogy in `A` has dissonance at most `B` (with `0 ≤ B`) and weights are
nonnegative, then `weightedAnalogyDissonance f w A ≤ B`. -/
theorem weightedAnalogyDissonance_le_of_forall_le {f : V → ℝ}
    {w : (V × V) × (V × V) → ℝ} {A : Finset ((V × V) × (V × V))} {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ a ∈ A, 0 ≤ w a)
    (hle : ∀ a ∈ A, analogicalDissonance f a.1 a.2 ≤ B) :
    weightedAnalogyDissonance f w A ≤ B := by
  rw [weightedAnalogyDissonance_def]
  have hsum_w : 0 ≤ ∑ a ∈ A, w a := Finset.sum_nonneg hw
  rcases eq_or_lt_of_le hsum_w with hzero | hpos
  · rw [← hzero, div_zero]
    exact hB
  · rw [div_le_iff₀ hpos, mul_comm B, Finset.sum_mul]
    exact Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hle a ha) (hw a ha)

/-- Weighted analogy dissonance is at most `2` whenever `∀ l, 1 ≤ f l`, `∃ l, 1 < f l`, and
weights are nonnegative. -/
theorem weightedAnalogyDissonance_le_two {f : V → ℝ} (hf : ∀ l : V, 1 ≤ f l)
    (hmax : ∃ l : V, 1 < f l) {w : (V × V) × (V × V) → ℝ}
    {A : Finset ((V × V) × (V × V))} (hw : ∀ a ∈ A, 0 ≤ w a) :
    weightedAnalogyDissonance f w A ≤ 2 :=
  weightedAnalogyDissonance_le_of_forall_le (by norm_num) hw
    (fun a _ ↦ analogicalDissonance_le_two hf hmax a.1 a.2)

/-- Weighted analogy dissonance is at most `1` whenever weights are nonnegative and each analogy
in `A` has dissonance at most `1`. -/
theorem weightedAnalogyDissonance_le_one_of_forall_le_one {f : V → ℝ}
    {w : (V × V) × (V × V) → ℝ} {A : Finset ((V × V) × (V × V))}
    (hw : ∀ a ∈ A, 0 ≤ w a)
    (hle : ∀ a ∈ A, analogicalDissonance f a.1 a.2 ≤ 1) :
    weightedAnalogyDissonance f w A ≤ 1 :=
  weightedAnalogyDissonance_le_of_forall_le zero_le_one hw hle

/-- Weighted analogy dissonance is at most `1` whenever `∀ l, 1 ≤ f l`, `∃ l, 1 < f l`, weights
are nonnegative, and every analogy in `A` contains a dyad of frequency ratio `1`. -/
theorem weightedAnalogyDissonance_le_one_of_ratio_one {f : V → ℝ} (hf : ∀ l : V, 1 ≤ f l)
    (hmax : ∃ l : V, 1 < f l) {w : (V × V) × (V × V) → ℝ}
    {A : Finset ((V × V) × (V × V))} (hw : ∀ a ∈ A, 0 ≤ w a)
    (hratio : ∀ a ∈ A, f a.1.1 = f a.1.2 ∨ f a.2.1 = f a.2.2) :
    weightedAnalogyDissonance f w A ≤ 1 :=
  weightedAnalogyDissonance_le_one_of_forall_le_one hw
    (fun a ha ↦ analogicalDissonance_le_one_of_ratio_one hf hmax (hratio a ha))

/-- Weighted analogy dissonance equals `c` when every analogy in `A` has dissonance `c` and the
total weight is nonzero. -/
theorem weightedAnalogyDissonance_const {f : V → ℝ}
    {w : (V × V) × (V × V) → ℝ} {A : Finset ((V × V) × (V × V))} {c : ℝ}
    (hw : ∑ a ∈ A, w a ≠ 0)
    (hconst : ∀ a ∈ A, analogicalDissonance f a.1 a.2 = c) :
    weightedAnalogyDissonance f w A = c := by
  rw [weightedAnalogyDissonance_def]
  have hnum : ∑ a ∈ A, w a * analogicalDissonance f a.1 a.2 = (∑ a ∈ A, w a) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha ↦ by rw [hconst a ha]
  rw [hnum, mul_div_cancel_left₀ _ hw]

/-- Monotonicity of weighted analogy dissonance in the pointwise dissonance values under fixed
nonnegative weights. -/
theorem weightedAnalogyDissonance_mono {f₁ f₂ : V → ℝ}
    {w : (V × V) × (V × V) → ℝ} {A : Finset ((V × V) × (V × V))}
    (hw : ∀ a ∈ A, 0 ≤ w a)
    (hle : ∀ a ∈ A, analogicalDissonance f₁ a.1 a.2 ≤ analogicalDissonance f₂ a.1 a.2) :
    weightedAnalogyDissonance f₁ w A ≤ weightedAnalogyDissonance f₂ w A := by
  rw [weightedAnalogyDissonance_def, weightedAnalogyDissonance_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a ha ↦ ?_) (Finset.sum_nonneg hw)
  exact mul_le_mul_of_nonneg_left (hle a ha) (hw a ha)

/-- Intended-domain witness (`acl_latex.tex:219`): there exist two positive-frequency corpora
`f_G, f_W : Fin 3 → ℝ` and two analogy categories `A₁, A₂` such that under token-frequency
weights, `D_G(A₁) - D_W(A₁) > 0` (`W` supports `A₁` more than `G`) while `D_G(A₂) - D_W(A₂) < 0`
(`G` supports `A₂` more than `W`). -/
theorem exists_nondegenerate_dissonance_comparison :
    ∃ (f_G f_W : Fin 3 → ℝ) (A₁ A₂ : Finset ((Fin 3 × Fin 3) × (Fin 3 × Fin 3))),
      (∀ l, 1 < f_G l) ∧ (∀ l, 1 < f_W l) ∧ A₁.Nonempty ∧ A₂.Nonempty ∧
      0 < weightedAnalogyDissonance f_G (dyadTokenWeight f_G) A₁ -
            weightedAnalogyDissonance f_W (dyadTokenWeight f_W) A₁ ∧
      weightedAnalogyDissonance f_G (dyadTokenWeight f_G) A₂ -
            weightedAnalogyDissonance f_W (dyadTokenWeight f_W) A₂ < 0 := by
  let f_G : Fin 3 → ℝ := ![8, 4, 2]
  let f_W : Fin 3 → ℝ := ![8, 2, 2]
  let a₁ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) := ((0, 0), (1, 2))
  let a₂ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) := ((0, 0), (0, 1))
  have hG_gt : ∀ l, 1 < f_G l := by
    intro l
    fin_cases l <;> simp [f_G]
  have hW_gt : ∀ l, 1 < f_W l := by
    intro l
    fin_cases l <;> simp [f_W]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]
    norm_num
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hmax_G : maxLogFreq f_G = 3 * Real.log 2 := by
    rw [maxLogFreq_def]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun l _ ↦ ?_
      fin_cases l
      · simp [f_G, hlog8]
      · simp [f_G, hlog4]
        linarith
      · simp [f_G]
        linarith
    · have hle := Finset.le_sup' (fun l ↦ Real.log (f_G l)) (Finset.mem_univ (0 : Fin 3))
      have h0 : f_G 0 = 8 := rfl
      rw [h0, hlog8] at hle
      exact hle
  have hmax_W : maxLogFreq f_W = 3 * Real.log 2 := by
    rw [maxLogFreq_def]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun l _ ↦ ?_
      fin_cases l
      · simp [f_W, hlog8]
      · simp [f_W]
        linarith
      · simp [f_W]
        linarith
    · have hle := Finset.le_sup' (fun l ↦ Real.log (f_W l)) (Finset.mem_univ (0 : Fin 3))
      have h0 : f_W 0 = 8 := rfl
      rw [h0, hlog8] at hle
      exact hle
  have hwG_a₁ : dyadTokenWeight f_G a₁ ≠ 0 := by
    simp [dyadTokenWeight_def, f_G, a₁]
    norm_num
  have hwG_a₂ : dyadTokenWeight f_G a₂ ≠ 0 := by
    simp [dyadTokenWeight_def, f_G, a₂]
    norm_num
  have hwW_a₁ : dyadTokenWeight f_W a₁ ≠ 0 := by
    simp [dyadTokenWeight_def, f_W, a₁]
    norm_num
  have hwW_a₂ : dyadTokenWeight f_W a₂ ≠ 0 := by
    simp [dyadTokenWeight_def, f_W, a₂]
    norm_num
  have hDG_a₁ : analogicalDissonance f_G a₁.1 a₁.2 = 1 / 3 := by
    rw [analogicalDissonance_def, unnormDissonance_def, hmax_G]
    have hval : (f_G a₁.1.1 * f_G a₁.2.2) / (f_G a₁.1.2 * f_G a₁.2.1) = 2⁻¹ := by
      simp [f_G, a₁]
      norm_num
    rw [hval, Real.log_inv, abs_neg, abs_of_pos hlog2_pos]
    field_simp [hlog2_pos.ne']
  have hDW_a₁ : analogicalDissonance f_W a₁.1 a₁.2 = 0 := by
    rw [analogicalDissonance_def, unnormDissonance_def]
    have hval : (f_W a₁.1.1 * f_W a₁.2.2) / (f_W a₁.1.2 * f_W a₁.2.1) = 1 := by
      simp [f_W, a₁]
    rw [hval, Real.log_one, abs_zero, zero_div]
  have hDG_a₂ : analogicalDissonance f_G a₂.1 a₂.2 = 1 / 3 := by
    rw [analogicalDissonance_def, unnormDissonance_def, hmax_G]
    have hval : (f_G a₂.1.1 * f_G a₂.2.2) / (f_G a₂.1.2 * f_G a₂.2.1) = 2⁻¹ := by
      simp [f_G, a₂]
      norm_num
    rw [hval, Real.log_inv, abs_neg, abs_of_pos hlog2_pos]
    field_simp [hlog2_pos.ne']
  have hDW_a₂ : analogicalDissonance f_W a₂.1 a₂.2 = 2 / 3 := by
    rw [analogicalDissonance_def, unnormDissonance_def, hmax_W]
    have hval : (f_W a₂.1.1 * f_W a₂.2.2) / (f_W a₂.1.2 * f_W a₂.2.1) = 4⁻¹ := by
      simp [f_W, a₂]
      norm_num
    rw [hval, Real.log_inv, hlog4, abs_neg,
      abs_of_pos (mul_pos (by norm_num) hlog2_pos)]
    field_simp [hlog2_pos.ne']
  refine ⟨f_G, f_W, {a₁}, {a₂}, hG_gt, hW_gt, Finset.singleton_nonempty a₁,
    Finset.singleton_nonempty a₂, ?_, ?_⟩
  · rw [weightedAnalogyDissonance_singleton f_G hwG_a₁,
      weightedAnalogyDissonance_singleton f_W hwW_a₁, hDG_a₁, hDW_a₁]
    norm_num
  · rw [weightedAnalogyDissonance_singleton f_G hwG_a₂,
      weightedAnalogyDissonance_singleton f_W hwW_a₂, hDG_a₂, hDW_a₂]
    norm_num

end WeightedCategoryDissonance

end Papers.arxiv_2205_00148

end
