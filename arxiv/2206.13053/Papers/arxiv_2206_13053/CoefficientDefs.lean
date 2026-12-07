module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jungtaek Oh, "Run and Frequency quotas for
   q-binary trials", arXiv:2206.13053, https://arxiv.org/abs/2206.13053v6. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13053.WaitingTimes
public import Papers.arxiv_2206_13053.WordAndCellSums

/-!
# Bilinear $q$-Coefficients and Quadrant Hitting-Word Bridges

Defines all 36 bilinear $q$-weighted composition-pair coefficients (`coeffA`..`coeffT`) for
Jungtaek Oh, *"Run and Frequency quotas for $q$-binary trials"* (`arXiv:2206.13053v6`), together
with quadrant word-sum decompositions and terminal stopping-time suffix-stripping bridges.

## Main declarations

* Bilinear $q$-coefficients (`coeffA`..`coeffT`) with `_def`, `_zero_s`, and `continuous_coeff*`.
* Quadrant word-sum decompositions: `sum_words_getLast_false_eq`, `sum_words_getLast_true_pos_eq`,
  `sum_words_getLast_true_eq`, `sum_words_all_quadrants_pos_eq`.
* Prefix-word and hitting bridges: `dropLast_prefixWords`, `getLast?_prefixWords`,
  `longestRun_lt_and_le_iff`, `longestRun_sub_one_of_ne`, `count_prefixWords_sub_one_of_ne`,
  `count_prefixWords_lt_and_le_iff`, `sum_words_append_replicate_true_eq`,
  `sum_words_append_replicate_false_eq`, `qBinaryMeasure_real_prefixWords_event_eq_sum_count_false`.

## Source correspondence

* `q-sooner_and_laterf_combine_2022-12-03.tex`
  (`arXiv:2206.13053v6`): Section 3.1 (`coeffA`..`coeffD`, lines 425–870), Section 3.2
  (`coeffEBar`..`coeffH`, lines 1636–2780), Sections 4.1.2 & 4.2.2 (`coeffIBar`..`coeffL`,
  lines 3886–4250, 5353–5684), and Sections 7.2–7.4 (`coeffMBar`..`coeffT`, lines 7890–10697).

## Formalization Notes

* In Section 4.2.2 (line 5675 of `arXiv:2206.13053v6`), $L_{q, k_1, 0}(m, r, s)$ prints
  $(x_1, \ldots, x_s) \in S_{m, s}^{k_1}$ rather than $S_{m, s}^{k_1 - 1}$; `coeffL` uses
  `exceedsCompositionsInt m s (k₁ - 1)` ($S_{m, s}^{k_1 - 1}$), matching `\label{lemma:4.8}`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2206_13053

open Combinatorics MeasureTheory

private lemma cont_ite_qsum {P : Prop} [Decidable P] {expFn : List ℕ → List ℕ → ℕ}
    {X Y : Finset (List ℕ)} : Continuous fun q : ℝ ↦ if P then runPairQSum q expFn X Y else 0 := by
  split_ifs
  · simp only [runPairQSum_def]; fun_prop
  · exact continuous_const

/-! ### Part 1: All 36 Bilinear $q$-Coefficients -/

section Coefficients

variable (q : ℝ) (k₁ k₂ : ℕ) (m r u v : ℤ) (s : ℕ)

/-! #### Section 3.1 (`coeffA`..`coeffD`) -/

/-- Bilinear $(0, 0)$-type $q$-coefficient $A_{q, 0, 0}^{k_1, k_2}(m, r, s)$. -/
def coeffA (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s then runPairQSum q exp00 (boundedPosCompositionsInt (s - 1) m k₁)
    (boundedPosCompositionsInt s r k₂) else 0
theorem coeffA_def : coeffA q k₁ k₂ m r s = if 1 ≤ s then runPairQSum q exp00
    (boundedPosCompositionsInt (s - 1) m k₁) (boundedPosCompositionsInt s r k₂) else 0 := rfl
/-- Bilinear $(1, 0)$-type $q$-coefficient $B_{q, 0, 0}^{k_1, k_2}(m, r, s)$. -/
def coeffB (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s then runPairQSum q exp10 (boundedPosCompositionsInt s m k₁)
    (boundedPosCompositionsInt s r k₂) else 0
theorem coeffB_def : coeffB q k₁ k₂ m r s = if 1 ≤ s then runPairQSum q exp10
    (boundedPosCompositionsInt s m k₁) (boundedPosCompositionsInt s r k₂) else 0 := rfl
/-- Bilinear $(1, 1)$-type $q$-coefficient $C_{q, 0, 0}^{k_1, k_2}(m, r, s)$. -/
def coeffC (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s then runPairQSum q exp11 (boundedPosCompositionsInt s m k₁)
    (boundedPosCompositionsInt (s - 1) r k₂) else 0
theorem coeffC_def : coeffC q k₁ k₂ m r s = if 1 ≤ s then runPairQSum q exp11
    (boundedPosCompositionsInt s m k₁) (boundedPosCompositionsInt (s - 1) r k₂) else 0 := rfl
/-- Bilinear $(0, 1)$-type $q$-coefficient $D_{q, 0, 0}^{k_1, k_2}(m, r, s)$. -/
def coeffD (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s then runPairQSum q exp01 (boundedPosCompositionsInt s m k₁)
    (boundedPosCompositionsInt s r k₂) else 0
theorem coeffD_def : coeffD q k₁ k₂ m r s = if 1 ≤ s then runPairQSum q exp01
    (boundedPosCompositionsInt s m k₁) (boundedPosCompositionsInt s r k₂) else 0 := rfl

/-! #### Section 3.2 (`coeffEBar`..`coeffH`) -/

/-- Auxiliary $(0, 0)$-type $q$-coefficient $\overline{E}_{q, 0, 0}^{k_1, \infty}(u, v, s)$. -/
def coeffEBar (q : ℝ) (k₁ : ℕ) (u v : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s then runPairQSum q exp00 (boundedPosCompositionsInt (s - 1) u k₁)
    (posCompositionsOfLengthInt s v) else 0
theorem coeffEBar_def : coeffEBar q k₁ u v s = if 1 ≤ s then runPairQSum q exp00
    (boundedPosCompositionsInt (s - 1) u k₁) (posCompositionsOfLengthInt s v) else 0 := rfl
/-- Bilinear $(0, 0)$-type $q$-coefficient $E_{q, 0, k_2}^{k_1, \infty}(m, r, s)$. -/
def coeffE (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₂ then runPairQSum q exp00 (boundedPosCompositionsInt (s - 1) m k₁)
    (exceedsCompositionsInt r s (k₂ - 1)) else 0
theorem coeffE_def : coeffE q k₁ k₂ m r s = if 1 ≤ s ∧ 1 ≤ k₂ then runPairQSum q exp00
    (boundedPosCompositionsInt (s - 1) m k₁) (exceedsCompositionsInt r s (k₂ - 1)) else 0 := rfl
/-- Auxiliary $(1, 0)$-type $q$-coefficient $\overline{F}_{q, 0, 0}^{k_1, \infty}(u, v, s)$. -/
def coeffFBar (q : ℝ) (k₁ : ℕ) (u v : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s then runPairQSum q exp10 (boundedPosCompositionsInt s u k₁)
    (posCompositionsOfLengthInt s v) else 0
theorem coeffFBar_def : coeffFBar q k₁ u v s = if 1 ≤ s then runPairQSum q exp10
    (boundedPosCompositionsInt s u k₁) (posCompositionsOfLengthInt s v) else 0 := rfl
/-- Bilinear $(1, 0)$-type $q$-coefficient $F_{q, 0, k_2}^{k_1, \infty}(m, r, s)$. -/
def coeffF (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₂ then runPairQSum q exp10 (boundedPosCompositionsInt s m k₁)
    (exceedsCompositionsInt r s (k₂ - 1)) else 0
theorem coeffF_def : coeffF q k₁ k₂ m r s = if 1 ≤ s ∧ 1 ≤ k₂ then runPairQSum q exp10
    (boundedPosCompositionsInt s m k₁) (exceedsCompositionsInt r s (k₂ - 1)) else 0 := rfl
/-- Auxiliary $(1, 1)$-type $q$-coefficient $\overline{G}_{q, 0, 0}^{\infty, k_2}(u, v, s)$. -/
def coeffGBar (q : ℝ) (k₂ : ℕ) (u v : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s then runPairQSum q exp11 (posCompositionsOfLengthInt s u)
    (boundedPosCompositionsInt (s - 1) v k₂) else 0
theorem coeffGBar_def : coeffGBar q k₂ u v s = if 1 ≤ s then runPairQSum q exp11
    (posCompositionsOfLengthInt s u) (boundedPosCompositionsInt (s - 1) v k₂) else 0 := rfl
/-- Bilinear $(1, 1)$-type $q$-coefficient $G_{q, k_1, 0}^{\infty, k_2}(m, r, s)$. -/
def coeffG (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₁ then runPairQSum q exp11 (exceedsCompositionsInt m s (k₁ - 1))
    (boundedPosCompositionsInt (s - 1) r k₂) else 0
theorem coeffG_def : coeffG q k₁ k₂ m r s = if 1 ≤ s ∧ 1 ≤ k₁ then runPairQSum q exp11
    (exceedsCompositionsInt m s (k₁ - 1)) (boundedPosCompositionsInt (s - 1) r k₂) else 0 := rfl
/-- Auxiliary $(0, 1)$-type $q$-coefficient $\overline{H}_{q, 0, 0}^{\infty, k_2}(u, v, s)$. -/
def coeffHBar (q : ℝ) (k₂ : ℕ) (u v : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s then runPairQSum q exp01 (posCompositionsOfLengthInt s u)
    (boundedPosCompositionsInt s v k₂) else 0
theorem coeffHBar_def : coeffHBar q k₂ u v s = if 1 ≤ s then runPairQSum q exp01
    (posCompositionsOfLengthInt s u) (boundedPosCompositionsInt s v k₂) else 0 := rfl
/-- Bilinear $(0, 1)$-type $q$-coefficient $H_{q, k_1, 0}^{\infty, k_2}(m, r, s)$. -/
def coeffH (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₁ then runPairQSum q exp01 (exceedsCompositionsInt m s (k₁ - 1))
    (boundedPosCompositionsInt s r k₂) else 0
theorem coeffH_def : coeffH q k₁ k₂ m r s = if 1 ≤ s ∧ 1 ≤ k₁ then runPairQSum q exp01
    (exceedsCompositionsInt m s (k₁ - 1)) (boundedPosCompositionsInt s r k₂) else 0 := rfl

/-! #### Sections 4.1.2 & 4.2.2 (`coeffIBar`..`coeffL`) -/

/-- Unrestricted $(1, 1)$-type $q$-coefficient $\overline{I}_q(u, v, s)$. -/
def coeffIBar (q : ℝ) (u v : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s then runPairQSum q exp11 (posCompositionsOfLengthInt s u)
    (posCompositionsOfLengthInt (s - 1) v) else 0
theorem coeffIBar_def : coeffIBar q u v s = if 1 ≤ s then runPairQSum q exp11
    (posCompositionsOfLengthInt s u) (posCompositionsOfLengthInt (s - 1) v) else 0 := rfl
/-- Bilinear $(1, 1)$-type $q$-coefficient $I_{q, 0, k_2}(m, r, s)$. -/
def coeffI (q : ℝ) (k₂ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₂ then runPairQSum q exp11 (posCompositionsOfLengthInt s m)
    (exceedsCompositionsInt r (s - 1) (k₂ - 1)) else 0
theorem coeffI_def : coeffI q k₂ m r s = if 1 ≤ s ∧ 1 ≤ k₂ then runPairQSum q exp11
    (posCompositionsOfLengthInt s m) (exceedsCompositionsInt r (s - 1) (k₂ - 1)) else 0 := rfl
/-- Unrestricted $(0, 1)$-type $q$-coefficient $\overline{J}_q(u, v, s)$. -/
def coeffJBar (q : ℝ) (u v : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s then runPairQSum q exp01 (posCompositionsOfLengthInt s u)
    (posCompositionsOfLengthInt s v) else 0
theorem coeffJBar_def : coeffJBar q u v s = if 1 ≤ s then runPairQSum q exp01
    (posCompositionsOfLengthInt s u) (posCompositionsOfLengthInt s v) else 0 := rfl
/-- Bilinear $(0, 1)$-type $q$-coefficient $J_{q, 0, k_2}(m, r, s)$. -/
def coeffJ (q : ℝ) (k₂ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₂ then runPairQSum q exp01 (posCompositionsOfLengthInt s m)
    (exceedsCompositionsInt r s (k₂ - 1)) else 0
theorem coeffJ_def : coeffJ q k₂ m r s = if 1 ≤ s ∧ 1 ≤ k₂ then runPairQSum q exp01
    (posCompositionsOfLengthInt s m) (exceedsCompositionsInt r s (k₂ - 1)) else 0 := rfl
/-- Unrestricted $(0, 0)$-type $q$-coefficient $\overline{K}_q(u, v, s)$. -/
def coeffKBar (q : ℝ) (u v : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s then runPairQSum q exp00 (posCompositionsOfLengthInt (s - 1) u)
    (posCompositionsOfLengthInt s v) else 0
theorem coeffKBar_def : coeffKBar q u v s = if 1 ≤ s then runPairQSum q exp00
    (posCompositionsOfLengthInt (s - 1) u) (posCompositionsOfLengthInt s v) else 0 := rfl
/-- Bilinear $(0, 0)$-type $q$-coefficient $K_{q, k_1, 0}(m, r, s)$. -/
def coeffK (q : ℝ) (k₁ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₁ then runPairQSum q exp00 (exceedsCompositionsInt m (s - 1) (k₁ - 1))
    (posCompositionsOfLengthInt s r) else 0
theorem coeffK_def : coeffK q k₁ m r s = if 1 ≤ s ∧ 1 ≤ k₁ then runPairQSum q exp00
    (exceedsCompositionsInt m (s - 1) (k₁ - 1)) (posCompositionsOfLengthInt s r) else 0 := rfl
/-- Unrestricted $(1, 0)$-type $q$-coefficient $\overline{L}_q(u, v, s)$. -/
def coeffLBar (q : ℝ) (u v : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s then runPairQSum q exp10 (posCompositionsOfLengthInt s u)
    (posCompositionsOfLengthInt s v) else 0
theorem coeffLBar_def : coeffLBar q u v s = if 1 ≤ s then runPairQSum q exp10
    (posCompositionsOfLengthInt s u) (posCompositionsOfLengthInt s v) else 0 := rfl
/-- Bilinear $(1, 0)$-type $q$-coefficient $L_{q, k_1, 0}(m, r, s)$. -/
def coeffL (q : ℝ) (k₁ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₁ then runPairQSum q exp10 (exceedsCompositionsInt m s (k₁ - 1))
    (posCompositionsOfLengthInt s r) else 0
theorem coeffL_def : coeffL q k₁ m r s = if 1 ≤ s ∧ 1 ≤ k₁ then runPairQSum q exp10
    (exceedsCompositionsInt m s (k₁ - 1)) (posCompositionsOfLengthInt s r) else 0 := rfl

/-! #### Sections 7.2, 7.3 & 7.4 (`coeffMBar`..`coeffT`) -/

/-- Auxiliary $(0, 1)$-type $q$-coefficient $\overline{M}_{q, 0, 0}^{k_1, \infty}(u, v, s)$. -/
def coeffMBar (q : ℝ) (k₁ : ℕ) (u v : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s then runPairQSum q exp01 (boundedPosCompositionsInt s u k₁)
    (posCompositionsOfLengthInt s v) else 0
theorem coeffMBar_def : coeffMBar q k₁ u v s = if 1 ≤ s then runPairQSum q exp01
    (boundedPosCompositionsInt s u k₁) (posCompositionsOfLengthInt s v) else 0 := rfl
/-- Bilinear $(0, 1)$-type $q$-coefficient $M_{q, 0, k_2}^{k_1, \infty}(m, r, s)$. -/
def coeffM (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₂ then runPairQSum q exp01 (boundedPosCompositionsInt s m k₁)
    (exceedsCompositionsInt r s (k₂ - 1)) else 0
theorem coeffM_def : coeffM q k₁ k₂ m r s = if 1 ≤ s ∧ 1 ≤ k₂ then runPairQSum q exp01
    (boundedPosCompositionsInt s m k₁) (exceedsCompositionsInt r s (k₂ - 1)) else 0 := rfl
/-- Auxiliary $(1, 1)$-type $q$-coefficient $\overline{N}_{q, 0, 0}^{k_1, \infty}(u, v, s)$. -/
def coeffNBar (q : ℝ) (k₁ : ℕ) (u v : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s then runPairQSum q exp11 (boundedPosCompositionsInt s u k₁)
    (posCompositionsOfLengthInt (s - 1) v) else 0
theorem coeffNBar_def : coeffNBar q k₁ u v s = if 1 ≤ s then runPairQSum q exp11
    (boundedPosCompositionsInt s u k₁) (posCompositionsOfLengthInt (s - 1) v) else 0 := rfl
/-- Bilinear $(1, 1)$-type $q$-coefficient $N_{q, 0, k_2}^{k_1, \infty}(m, r, s)$. -/
def coeffN (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₂ then runPairQSum q exp11 (boundedPosCompositionsInt s m k₁)
    (exceedsCompositionsInt r (s - 1) (k₂ - 1)) else 0
theorem coeffN_def : coeffN q k₁ k₂ m r s = if 1 ≤ s ∧ 1 ≤ k₂ then runPairQSum q exp11
    (boundedPosCompositionsInt s m k₁) (exceedsCompositionsInt r (s - 1) (k₂ - 1)) else 0 := rfl
/-- Auxiliary $(0, 0)$-type $q$-coefficient $\overline{O}_{q, 0, 0}^{\infty, k_2}(u, v, s)$. -/
def coeffOBar (q : ℝ) (k₂ : ℕ) (u v : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s then runPairQSum q exp00 (posCompositionsOfLengthInt (s - 1) u)
    (boundedPosCompositionsInt s v k₂) else 0
theorem coeffOBar_def : coeffOBar q k₂ u v s = if 1 ≤ s then runPairQSum q exp00
    (posCompositionsOfLengthInt (s - 1) u) (boundedPosCompositionsInt s v k₂) else 0 := rfl
/-- Bilinear $(0, 0)$-type $q$-coefficient $O_{q, k_1, 0}^{\infty, k_2}(m, r, s)$. -/
def coeffO (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₁ then runPairQSum q exp00 (exceedsCompositionsInt m (s - 1) (k₁ - 1))
    (boundedPosCompositionsInt s r k₂) else 0
theorem coeffO_def : coeffO q k₁ k₂ m r s = if 1 ≤ s ∧ 1 ≤ k₁ then runPairQSum q exp00
    (exceedsCompositionsInt m (s - 1) (k₁ - 1)) (boundedPosCompositionsInt s r k₂) else 0 := rfl
/-- Auxiliary $(1, 0)$-type $q$-coefficient $\overline{P}_{q, 0, 0}^{\infty, k_2}(u, v, s)$. -/
def coeffPBar (q : ℝ) (k₂ : ℕ) (u v : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s then runPairQSum q exp10 (posCompositionsOfLengthInt s u)
    (boundedPosCompositionsInt s v k₂) else 0
theorem coeffPBar_def : coeffPBar q k₂ u v s = if 1 ≤ s then runPairQSum q exp10
    (posCompositionsOfLengthInt s u) (boundedPosCompositionsInt s v k₂) else 0 := rfl
/-- Bilinear $(1, 0)$-type $q$-coefficient $P_{q, k_1, 0}^{\infty, k_2}(m, r, s)$. -/
def coeffP (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₁ then runPairQSum q exp10 (exceedsCompositionsInt m s (k₁ - 1))
    (boundedPosCompositionsInt s r k₂) else 0
theorem coeffP_def : coeffP q k₁ k₂ m r s = if 1 ≤ s ∧ 1 ≤ k₁ then runPairQSum q exp10
    (exceedsCompositionsInt m s (k₁ - 1)) (boundedPosCompositionsInt s r k₂) else 0 := rfl
/-- Auxiliary $(0, 1)$-type $q$-coefficient $\overline{Q}_{q, k_1, 0}(u, v, s)$. -/
def coeffQBar (q : ℝ) (k₁ : ℕ) (u v : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₁ then runPairQSum q exp01 (exceedsCompositionsInt u s (k₁ - 1))
    (posCompositionsOfLengthInt s v) else 0
theorem coeffQBar_def : coeffQBar q k₁ u v s = if 1 ≤ s ∧ 1 ≤ k₁ then runPairQSum q exp01
    (exceedsCompositionsInt u s (k₁ - 1)) (posCompositionsOfLengthInt s v) else 0 := rfl
/-- Bilinear $(0, 1)$-type $q$-coefficient $Q_{q, k_1, k_2}(m, r, s)$. -/
def coeffQ (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₁ ∧ 1 ≤ k₂ then runPairQSum q exp01 (exceedsCompositionsInt m s (k₁ - 1))
    (exceedsCompositionsInt r s (k₂ - 1)) else 0
theorem coeffQ_def : coeffQ q k₁ k₂ m r s = if 1 ≤ s ∧ 1 ≤ k₁ ∧ 1 ≤ k₂ then runPairQSum q exp01
    (exceedsCompositionsInt m s (k₁ - 1)) (exceedsCompositionsInt r s (k₂ - 1)) else 0 := rfl
/-- Auxiliary $(0, 0)$-type $q$-coefficient $\overline{R}_{q, 0, k_2}(u, v, s)$. -/
def coeffRBar (q : ℝ) (k₂ : ℕ) (u v : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₂ then runPairQSum q exp00 (posCompositionsOfLengthInt (s - 1) u)
    (exceedsCompositionsInt v s (k₂ - 1)) else 0
theorem coeffRBar_def : coeffRBar q k₂ u v s = if 1 ≤ s ∧ 1 ≤ k₂ then runPairQSum q exp00
    (posCompositionsOfLengthInt (s - 1) u) (exceedsCompositionsInt v s (k₂ - 1)) else 0 := rfl
/-- Bilinear $(0, 0)$-type $q$-coefficient $R_{q, k_1, k_2}(m, r, s)$. -/
def coeffR (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₁ ∧ 1 ≤ k₂ then runPairQSum q exp00
    (exceedsCompositionsInt m (s - 1) (k₁ - 1)) (exceedsCompositionsInt r s (k₂ - 1)) else 0
theorem coeffR_def : coeffR q k₁ k₂ m r s = if 1 ≤ s ∧ 1 ≤ k₁ ∧ 1 ≤ k₂ then runPairQSum q exp00
    (exceedsCompositionsInt m (s - 1) (k₁ - 1)) (exceedsCompositionsInt r s (k₂ - 1)) else 0 := rfl
/-- Auxiliary $(1, 1)$-type $q$-coefficient $\overline{S}_{q, k_1, 0}(u, v, s)$. -/
def coeffSBar (q : ℝ) (k₁ : ℕ) (u v : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₁ then runPairQSum q exp11 (exceedsCompositionsInt u s (k₁ - 1))
    (posCompositionsOfLengthInt (s - 1) v) else 0
theorem coeffSBar_def : coeffSBar q k₁ u v s = if 1 ≤ s ∧ 1 ≤ k₁ then runPairQSum q exp11
    (exceedsCompositionsInt u s (k₁ - 1)) (posCompositionsOfLengthInt (s - 1) v) else 0 := rfl
/-- Bilinear $(1, 1)$-type $q$-coefficient $S_{q, k_1, k_2}(m, r, s)$. -/
def coeffS (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₁ ∧ 1 ≤ k₂ then runPairQSum q exp11 (exceedsCompositionsInt m s (k₁ - 1))
    (exceedsCompositionsInt r (s - 1) (k₂ - 1)) else 0
theorem coeffS_def : coeffS q k₁ k₂ m r s = if 1 ≤ s ∧ 1 ≤ k₁ ∧ 1 ≤ k₂ then runPairQSum q exp11
    (exceedsCompositionsInt m s (k₁ - 1)) (exceedsCompositionsInt r (s - 1) (k₂ - 1)) else 0 := rfl
/-- Auxiliary $(1, 0)$-type $q$-coefficient $\overline{T}_q(u, v, s)$. -/
def coeffTBar (q : ℝ) (k₂ : ℕ) (u v : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₂ then runPairQSum q exp10 (posCompositionsOfLengthInt s u)
    (exceedsCompositionsInt v s (k₂ - 1)) else 0
theorem coeffTBar_def : coeffTBar q k₂ u v s = if 1 ≤ s ∧ 1 ≤ k₂ then runPairQSum q exp10
    (posCompositionsOfLengthInt s u) (exceedsCompositionsInt v s (k₂ - 1)) else 0 := rfl
/-- Bilinear $(1, 0)$-type $q$-coefficient $T_{q, k_1, k_2}(m, r, s)$. -/
def coeffT (q : ℝ) (k₁ k₂ : ℕ) (m r : ℤ) (s : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ k₁ ∧ 1 ≤ k₂ then runPairQSum q exp10 (exceedsCompositionsInt m s (k₁ - 1))
    (exceedsCompositionsInt r s (k₂ - 1)) else 0
theorem coeffT_def : coeffT q k₁ k₂ m r s = if 1 ≤ s ∧ 1 ≤ k₁ ∧ 1 ≤ k₂ then runPairQSum q exp10
    (exceedsCompositionsInt m s (k₁ - 1)) (exceedsCompositionsInt r s (k₂ - 1)) else 0 := rfl

/-! #### Zero-index and continuity APIs -/

@[simp] theorem coeffA_zero_s : coeffA q k₁ k₂ m r 0 = 0 := rfl
@[simp] theorem coeffB_zero_s : coeffB q k₁ k₂ m r 0 = 0 := rfl
@[simp] theorem coeffC_zero_s : coeffC q k₁ k₂ m r 0 = 0 := rfl
@[simp] theorem coeffD_zero_s : coeffD q k₁ k₂ m r 0 = 0 := rfl
@[simp] theorem coeffEBar_zero_s : coeffEBar q k₁ u v 0 = 0 := rfl
@[simp] theorem coeffE_zero_s : coeffE q k₁ k₂ m r 0 = 0 := rfl
@[simp] theorem coeffFBar_zero_s : coeffFBar q k₁ u v 0 = 0 := rfl
@[simp] theorem coeffF_zero_s : coeffF q k₁ k₂ m r 0 = 0 := rfl
@[simp] theorem coeffGBar_zero_s : coeffGBar q k₂ u v 0 = 0 := rfl
@[simp] theorem coeffG_zero_s : coeffG q k₁ k₂ m r 0 = 0 := rfl
@[simp] theorem coeffHBar_zero_s : coeffHBar q k₂ u v 0 = 0 := rfl
@[simp] theorem coeffH_zero_s : coeffH q k₁ k₂ m r 0 = 0 := rfl
@[simp] theorem coeffIBar_zero_s : coeffIBar q u v 0 = 0 := rfl
@[simp] theorem coeffI_zero_s : coeffI q k₂ m r 0 = 0 := rfl
@[simp] theorem coeffJBar_zero_s : coeffJBar q u v 0 = 0 := rfl
@[simp] theorem coeffJ_zero_s : coeffJ q k₂ m r 0 = 0 := rfl
@[simp] theorem coeffKBar_zero_s : coeffKBar q u v 0 = 0 := rfl
@[simp] theorem coeffK_zero_s : coeffK q k₁ m r 0 = 0 := rfl
@[simp] theorem coeffLBar_zero_s : coeffLBar q u v 0 = 0 := rfl
@[simp] theorem coeffL_zero_s : coeffL q k₁ m r 0 = 0 := rfl
@[simp] theorem coeffMBar_zero_s : coeffMBar q k₁ u v 0 = 0 := rfl
@[simp] theorem coeffM_zero_s : coeffM q k₁ k₂ m r 0 = 0 := rfl
@[simp] theorem coeffNBar_zero_s : coeffNBar q k₁ u v 0 = 0 := rfl
@[simp] theorem coeffN_zero_s : coeffN q k₁ k₂ m r 0 = 0 := rfl
@[simp] theorem coeffOBar_zero_s : coeffOBar q k₂ u v 0 = 0 := rfl
@[simp] theorem coeffO_zero_s : coeffO q k₁ k₂ m r 0 = 0 := rfl
@[simp] theorem coeffPBar_zero_s : coeffPBar q k₂ u v 0 = 0 := rfl
@[simp] theorem coeffP_zero_s : coeffP q k₁ k₂ m r 0 = 0 := rfl
@[simp] theorem coeffQBar_zero_s : coeffQBar q k₁ u v 0 = 0 := rfl
@[simp] theorem coeffQ_zero_s : coeffQ q k₁ k₂ m r 0 = 0 := rfl
@[simp] theorem coeffRBar_zero_s : coeffRBar q k₂ u v 0 = 0 := rfl
@[simp] theorem coeffR_zero_s : coeffR q k₁ k₂ m r 0 = 0 := rfl
@[simp] theorem coeffSBar_zero_s : coeffSBar q k₁ u v 0 = 0 := rfl
@[simp] theorem coeffS_zero_s : coeffS q k₁ k₂ m r 0 = 0 := rfl
@[simp] theorem coeffTBar_zero_s : coeffTBar q k₂ u v 0 = 0 := rfl
@[simp] theorem coeffT_zero_s : coeffT q k₁ k₂ m r 0 = 0 := rfl

@[fun_prop] theorem continuous_coeffA : Continuous fun q ↦ coeffA q k₁ k₂ m r s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffB : Continuous fun q ↦ coeffB q k₁ k₂ m r s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffC : Continuous fun q ↦ coeffC q k₁ k₂ m r s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffD : Continuous fun q ↦ coeffD q k₁ k₂ m r s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffEBar : Continuous fun q ↦ coeffEBar q k₁ u v s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffE : Continuous fun q ↦ coeffE q k₁ k₂ m r s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffFBar : Continuous fun q ↦ coeffFBar q k₁ u v s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffF : Continuous fun q ↦ coeffF q k₁ k₂ m r s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffGBar : Continuous fun q ↦ coeffGBar q k₂ u v s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffG : Continuous fun q ↦ coeffG q k₁ k₂ m r s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffHBar : Continuous fun q ↦ coeffHBar q k₂ u v s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffH : Continuous fun q ↦ coeffH q k₁ k₂ m r s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffIBar : Continuous fun q ↦ coeffIBar q u v s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffI : Continuous fun q ↦ coeffI q k₂ m r s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffJBar : Continuous fun q ↦ coeffJBar q u v s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffJ : Continuous fun q ↦ coeffJ q k₂ m r s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffKBar : Continuous fun q ↦ coeffKBar q u v s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffK : Continuous fun q ↦ coeffK q k₁ m r s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffLBar : Continuous fun q ↦ coeffLBar q u v s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffL : Continuous fun q ↦ coeffL q k₁ m r s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffMBar : Continuous fun q ↦ coeffMBar q k₁ u v s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffM : Continuous fun q ↦ coeffM q k₁ k₂ m r s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffNBar : Continuous fun q ↦ coeffNBar q k₁ u v s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffN : Continuous fun q ↦ coeffN q k₁ k₂ m r s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffOBar : Continuous fun q ↦ coeffOBar q k₂ u v s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffO : Continuous fun q ↦ coeffO q k₁ k₂ m r s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffPBar : Continuous fun q ↦ coeffPBar q k₂ u v s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffP : Continuous fun q ↦ coeffP q k₁ k₂ m r s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffQBar : Continuous fun q ↦ coeffQBar q k₁ u v s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffQ : Continuous fun q ↦ coeffQ q k₁ k₂ m r s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffRBar : Continuous fun q ↦ coeffRBar q k₂ u v s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffR : Continuous fun q ↦ coeffR q k₁ k₂ m r s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffSBar : Continuous fun q ↦ coeffSBar q k₁ u v s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffS : Continuous fun q ↦ coeffS q k₁ k₂ m r s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffTBar : Continuous fun q ↦ coeffTBar q k₂ u v s := cont_ite_qsum
@[fun_prop] theorem continuous_coeffT : Continuous fun q ↦ coeffT q k₁ k₂ m r s := cont_ite_qsum

end Coefficients

/-! ### Part 2: Quadrant Word-Sum Decompositions and Hitting-Time Bridges -/

private lemma posCompositionsOfLength_eq_empty_of_lt {ℓ m : ℕ} (h : m < ℓ) :
    posCompositionsOfLength ℓ m = ∅ := by
  ext x; simp only [mem_posCompositionsOfLength_iff, Finset.notMem_empty, iff_false]
  rintro ⟨_, hpos, _⟩; have := length_le_sum_of_forall_pos hpos; omega

private lemma posCompositionsOfLength_zero_of_pos {r : ℕ} (hr : 1 ≤ r) :
    posCompositionsOfLength 0 r = ∅ := by
  ext x; simp only [mem_posCompositionsOfLength_iff, List.length_eq_zero_iff, Finset.notMem_empty,
    iff_false]
  rintro ⟨rfl, _, hsum⟩; simp only [List.sum_nil] at hsum; omega

private lemma head?_eq_false_or_true {w : List Bool} (hw : w ≠ []) :
    w.head? = some false ∨ w.head? = some true := by
  rcases List.exists_cons_of_ne_nil hw with ⟨b, _, rfl⟩; cases b <;> simp

private lemma getLast?_eq_false_or_true {w : List Bool} (hw : w ≠ []) :
    w.getLast? = some false ∨ w.getLast? = some true := by
  rw [List.getLast?_eq_some_getLast hw]; cases w.getLast hw <;> simp

private lemma sum_filter_split_bool {M : Type*} [AddCommMonoid M] (S : Finset (List Bool))
    (g : List Bool → Option Bool) (Q : List Bool → Prop) [DecidablePred Q]
    (hor : ∀ w ∈ S, Q w → g w = some false ∨ g w = some true) (f : List Bool → M) :
    ∑ w ∈ S.filter Q, f w =
      (∑ w ∈ S.filter (fun w ↦ g w = some false ∧ Q w), f w) +
      (∑ w ∈ S.filter (fun w ↦ g w = some true ∧ Q w), f w) := by
  have hunion : S.filter Q = S.filter (fun w ↦ g w = some false ∧ Q w) ∪
      S.filter (fun w ↦ g w = some true ∧ Q w) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hw, hQ⟩ ↦ (hor w hw hQ).elim (fun h ↦ Or.inl ⟨hw, h, hQ⟩)
      (fun h ↦ Or.inr ⟨hw, h, hQ⟩), by rintro (⟨hw, _, hQ⟩ | ⟨hw, _, hQ⟩) <;> exact ⟨hw, hQ⟩⟩
  rw [hunion, Finset.sum_union]
  refine Finset.disjoint_left.mpr fun w h1 h2 ↦ ?_
  have hf := (Finset.mem_filter.mp h1).2.1
  have ht := (Finset.mem_filter.mp h2).2.1
  rw [hf] at ht; cases ht

private lemma filter_head_comm (n r : ℕ) (b₁ b₂ : Bool)
    (P₁ P₂ : ℕ → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    (allBoolWords n).filter (fun w ↦ w.head? = some b₁ ∧ w.count false = r ∧
        w.getLast? = some b₂ ∧ P₁ (listLongestRun true w) ∧ P₂ (listLongestRun false w)) =
      (allBoolWords n).filter (fun w ↦ w.count false = r ∧ w.head? = some b₁ ∧
        w.getLast? = some b₂ ∧ P₁ (listLongestRun true w) ∧ P₂ (listLongestRun false w)) :=
  Finset.filter_congr fun _ _ ↦ by tauto

private lemma filter_getLast_comm (n r : ℕ) (b : Bool)
    (P₁ P₂ : ℕ → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    (allBoolWords n).filter (fun w ↦ w.getLast? = some b ∧ w.count false = r ∧
        P₁ (listLongestRun true w) ∧ P₂ (listLongestRun false w)) =
      (allBoolWords n).filter (fun w ↦ w.count false = r ∧ w.getLast? = some b ∧
        P₁ (listLongestRun true w) ∧ P₂ (listLongestRun false w)) :=
  Finset.filter_congr fun _ _ ↦ by tauto

private lemma sum_Icc_one_eq_of_eq_zero {a b : ℕ} {f : ℕ → ℝ}
    (ha : ∀ s, a < s → f s = 0) (hb : ∀ s, b < s → f s = 0) :
    ∑ s ∈ Finset.Icc 1 a, f s = ∑ s ∈ Finset.Icc 1 b, f s := by
  have h1 : ∑ s ∈ Finset.Icc 1 a, f s = ∑ s ∈ Finset.Icc 1 (max a b), f s :=
    Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left a b)) fun s hs hnot ↦
      ha s (by simp only [Finset.mem_Icc, not_and, not_le] at hs hnot; exact hnot hs.1)
  have h2 : ∑ s ∈ Finset.Icc 1 b, f s = ∑ s ∈ Finset.Icc 1 (max a b), f s :=
    Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right a b)) fun s hs hnot ↦
      hb s (by simp only [Finset.mem_Icc, not_and, not_le] at hs hnot; exact hnot hs.1)
  exact h1.trans h2.symm

/-- Decomposes the $q$-inversion generating sum over binary words of length `m + r` with `r`
failures (`1 ≤ r`) ending in `false` into $(0, 0)$- and $(1, 0)$-alternating composition sums. -/
theorem sum_words_getLast_false_eq (q : ℝ) (m r : ℕ) (hr : 1 ≤ r)
    (P₁ P₂ : ℕ → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    ∑ w ∈ (allBoolWords (m + r)).filter (fun w ↦
        w.count false = r ∧ w.getLast? = some false ∧
          P₁ (listLongestRun true w) ∧ P₂ (listLongestRun false w)),
      q ^ zeroOnePairs w =
    ∑ s ∈ Finset.Icc 1 r,
      (runPairQSum q exp00
          ((posCompositionsOfLength (s - 1) m).filter fun x ↦ P₁ (x.foldr max 0))
          ((posCompositionsOfLength s r).filter fun y ↦ P₂ (y.foldr max 0)) +
       runPairQSum q exp10
          ((posCompositionsOfLength s m).filter fun x ↦ P₁ (x.foldr max 0))
          ((posCompositionsOfLength s r).filter fun y ↦ P₂ (y.foldr max 0))) := by
  rw [sum_filter_split_bool _ List.head? _ (fun w hw _ ↦ head?_eq_false_or_true
      (List.ne_nil_of_length_pos (by rw [mem_allBoolWords_iff.mp hw]; omega))),
    filter_head_comm, filter_head_comm, sum_words_quadrant00_eq,
    sum_words_quadrant10_eq, Finset.sum_add_distrib]

/-- Decomposes the $q$-inversion generating sum over binary words of length `m + r` with `r`
failures (`1 ≤ r`) ending in `true` into $(1, 1)$- and $(0, 1)$-alternating composition sums. -/
theorem sum_words_getLast_true_pos_eq (q : ℝ) (m r : ℕ) (hr : 1 ≤ r)
    (P₁ P₂ : ℕ → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    ∑ w ∈ (allBoolWords (m + r)).filter (fun w ↦
        w.count false = r ∧ w.getLast? = some true ∧
          P₁ (listLongestRun true w) ∧ P₂ (listLongestRun false w)),
      q ^ zeroOnePairs w =
    (∑ s ∈ Finset.Icc 1 (r + 1), runPairQSum q exp11
      ((posCompositionsOfLength s m).filter fun x ↦ P₁ (x.foldr max 0))
      ((posCompositionsOfLength (s - 1) r).filter fun y ↦ P₂ (y.foldr max 0))) +
    (∑ s ∈ Finset.Icc 1 r, runPairQSum q exp01
      ((posCompositionsOfLength s m).filter fun x ↦ P₁ (x.foldr max 0))
      ((posCompositionsOfLength s r).filter fun y ↦ P₂ (y.foldr max 0))) := by
  rw [sum_filter_split_bool _ List.head? _ (fun w hw _ ↦ head?_eq_false_or_true
      (List.ne_nil_of_length_pos (by rw [mem_allBoolWords_iff.mp hw]; omega))),
    filter_head_comm, filter_head_comm, sum_words_quadrant01_eq,
    sum_words_quadrant11_eq, add_comm]

/-- Decomposes the $q$-inversion generating sum over binary words of length `m + r` (`1 ≤ m`, valid
for all `r : ℕ` including `r = 0`) ending in `true` into $(1, 1)$- and $(0, 1)$-alternating sums
indexed over `s ∈ Finset.Icc 1 m`. -/
theorem sum_words_getLast_true_eq (q : ℝ) (m r : ℕ) (hm : 1 ≤ m)
    (P₁ P₂ : ℕ → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    ∑ w ∈ (allBoolWords (m + r)).filter (fun w ↦
        w.count false = r ∧ w.getLast? = some true ∧
          P₁ (listLongestRun true w) ∧ P₂ (listLongestRun false w)),
      q ^ zeroOnePairs w =
    ∑ s ∈ Finset.Icc 1 m,
      (runPairQSum q exp11
          ((posCompositionsOfLength s m).filter fun x ↦ P₁ (x.foldr max 0))
          ((posCompositionsOfLength (s - 1) r).filter fun y ↦ P₂ (y.foldr max 0)) +
       runPairQSum q exp01
          ((posCompositionsOfLength s m).filter fun x ↦ P₁ (x.foldr max 0))
          ((posCompositionsOfLength s r).filter fun y ↦ P₂ (y.foldr max 0))) := by
  rw [sum_filter_split_bool _ List.head? _ (fun w hw _ ↦ head?_eq_false_or_true
      (List.ne_nil_of_length_pos (by rw [mem_allBoolWords_iff.mp hw]; omega))),
    filter_head_comm, filter_head_comm, sum_words_quadrant01_eq, sum_words_quadrant11_eq,
    add_comm, Finset.sum_add_distrib]
  congr 1
  · exact sum_Icc_one_eq_of_eq_zero
      (fun s hs ↦ by simp [posCompositionsOfLength_eq_empty_of_lt (by omega : r < s - 1)])
      (fun s hs ↦ by simp [posCompositionsOfLength_eq_empty_of_lt hs])
  · exact sum_Icc_one_eq_of_eq_zero
      (fun s hs ↦ by simp [posCompositionsOfLength_eq_empty_of_lt hs])
      (fun s hs ↦ by simp [posCompositionsOfLength_eq_empty_of_lt hs])

/-- Full four-quadrant decomposition of the $q$-inversion generating sum over all binary words of
length `m + r` with `r` failures (`1 ≤ r`), reindexing the $(1, 1)$ summand to `s + 1`. -/
theorem sum_words_all_quadrants_pos_eq (q : ℝ) (m r : ℕ) (hr : 1 ≤ r)
    (P₁ P₂ : ℕ → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    ∑ w ∈ (allBoolWords (m + r)).filter (fun w ↦
        w.count false = r ∧ P₁ (listLongestRun true w) ∧ P₂ (listLongestRun false w)),
      q ^ zeroOnePairs w =
    ∑ s ∈ Finset.Icc 1 r,
      (runPairQSum q exp01
          ((posCompositionsOfLength s m).filter fun x ↦ P₁ (x.foldr max 0))
          ((posCompositionsOfLength s r).filter fun y ↦ P₂ (y.foldr max 0)) +
       runPairQSum q exp00
          ((posCompositionsOfLength (s - 1) m).filter fun x ↦ P₁ (x.foldr max 0))
          ((posCompositionsOfLength s r).filter fun y ↦ P₂ (y.foldr max 0)) +
       runPairQSum q exp11
          ((posCompositionsOfLength (s + 1) m).filter fun x ↦ P₁ (x.foldr max 0))
          ((posCompositionsOfLength s r).filter fun y ↦ P₂ (y.foldr max 0)) +
       runPairQSum q exp10
          ((posCompositionsOfLength s m).filter fun x ↦ P₁ (x.foldr max 0))
          ((posCompositionsOfLength s r).filter fun y ↦ P₂ (y.foldr max 0))) := by
  rw [sum_filter_split_bool _ List.getLast? _ (fun w hw _ ↦ getLast?_eq_false_or_true
      (List.ne_nil_of_length_pos (by rw [mem_allBoolWords_iff.mp hw]; omega))),
    filter_getLast_comm, filter_getLast_comm, sum_words_getLast_false_eq q m r hr,
    sum_words_getLast_true_pos_eq q m r hr]
  have heq : Finset.Icc 1 (r + 1) = insert 1 ((Finset.Icc 1 r).image (· + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (fun h ↦ Or.inl h.symm)
      (fun hlt ↦ Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩),
      by rintro (rfl | ⟨s, ⟨h1, h2⟩, rfl⟩) <;> omega⟩
  have hnotmem : 1 ∉ (Finset.Icc 1 r).image (· + 1) := by simp
  rw [heq, Finset.sum_insert hnotmem,
    show posCompositionsOfLength (1 - 1) r = ∅ from posCompositionsOfLength_zero_of_pos hr,
    Finset.filter_empty, runPairQSum_empty_right, zero_add,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Nat.add_sub_cancel]; ring

/-! ### Prefix-word, terminal suffix-stripping, and hitting-event bridges -/

/-- Dropping the last entry of `prefixWords n ω` (`1 ≤ n`) yields `prefixWords (n - 1) ω`. -/
theorem dropLast_prefixWords {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → Bool) :
    (prefixWords n ω).dropLast = prefixWords (n - 1) ω := by
  conv_lhs => rw [← Nat.sub_add_cancel hn, prefixWords_succ]
  simp

/-- The last entry of `prefixWords n ω` (`1 ≤ n`) is `some (ω (n - 1))`. -/
theorem getLast?_prefixWords {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → Bool) :
    (prefixWords n ω).getLast? = some (ω (n - 1)) := by
  conv_lhs => rw [← Nat.sub_add_cancel hn, prefixWords_succ]
  simp

/-- Terminal run-quota activation equivalence: for `1 ≤ k` and `1 ≤ n`, hitting run length `k`
of symbol `b` for the first time at step `n` with `ω (n - 1) = b` is equivalent to
`listLongestRun b (prefixWords n ω).dropLast < k ∧ k ≤ listLongestRun b (prefixWords n ω)`. -/
theorem longestRun_lt_and_le_iff {b : Bool} {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (ω : ℕ → Bool) :
    longestRun b (n - 1) ω < k ∧ k ≤ longestRun b n ω ∧ ω (n - 1) = b ↔
      listLongestRun b (prefixWords n ω).dropLast < k ∧
        k ≤ listLongestRun b (prefixWords n ω) := by
  rw [longestRun_eq_listLongestRun, longestRun_eq_listLongestRun, ← dropLast_prefixWords hn]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, ?_⟩⟩
  rcases (listLongestRun_dropLast_decomp_iff hk).mp ⟨h2, h1⟩ with ⟨u, heq, _, _, _⟩
  have hgl := getLast?_prefixWords hn ω
  rw [heq] at hgl
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  rw [List.replicate_succ', ← List.append_assoc,
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b []), List.getLast?_singleton,
    Option.some.injEq] at hgl
  exact hgl.symm

/-- If trial `n - 1` (`1 ≤ n`) is not `b`, `longestRun b (n - 1) ω = longestRun b n ω`. -/
theorem longestRun_sub_one_of_ne {b : Bool} {n : ℕ} (hn : 1 ≤ n) {ω : ℕ → Bool}
    (h : ω (n - 1) ≠ b) : longestRun b (n - 1) ω = longestRun b n ω := by
  conv_rhs => rw [← Nat.sub_add_cancel hn]
  exact (longestRun_succ_of_ne h).symm

/-- If trial `n - 1` (`1 ≤ n`) is not `b`, the symbol-`b` count is unchanged from `n - 1` to `n`. -/
theorem count_prefixWords_sub_one_of_ne {b : Bool} {n : ℕ} (hn : 1 ≤ n) {ω : ℕ → Bool}
    (h : ω (n - 1) ≠ b) : (prefixWords (n - 1) ω).count b = (prefixWords n ω).count b := by
  conv_rhs => rw [← Nat.sub_add_cancel hn, prefixWords_succ]
  rw [List.count_append, List.count_singleton, beq_false_of_ne h]; simp

/-- Terminal frequency-quota activation equivalence: for `1 ≤ n`, hitting count `k` of symbol `b`
at step `n` with `ω (n - 1) = b` is equivalent to `(prefixWords n ω).count b = k ∧
(prefixWords n ω).getLast? = some b`. -/
theorem count_prefixWords_lt_and_le_iff {b : Bool} {k n : ℕ} (hn : 1 ≤ n) (ω : ℕ → Bool) :
    (prefixWords (n - 1) ω).count b < k ∧ k ≤ (prefixWords n ω).count b ∧ ω (n - 1) = b ↔
      (prefixWords n ω).count b = k ∧ (prefixWords n ω).getLast? = some b := by
  have hsucc : prefixWords n ω = prefixWords (n - 1) ω ++ [ω (n - 1)] := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, prefixWords_succ]
  rw [getLast?_prefixWords hn, Option.some.injEq]
  constructor
  · rintro ⟨hlt, hle, rfl⟩
    rw [hsucc] at hle ⊢
    simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte] at hle ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨hcnt, rfl⟩
    rw [hsucc] at hcnt ⊢
    simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte] at hcnt ⊢
    exact ⟨by omega, by omega, trivial⟩

private lemma sum_words_append_replicate_aux {M : Type*} [AddCommMonoid M] {n k : ℕ}
    (hk : 1 ≤ k) (hnk : k < n) (b : Bool) (Q : List Bool → Prop) [DecidablePred Q]
    (f : List Bool → M) :
    ∑ w ∈ (allBoolWords n).filter (fun w ↦
        listLongestRun b w.dropLast < k ∧ k ≤ listLongestRun b w ∧ Q w), f w =
    ∑ u ∈ (allBoolWords (n - k)).filter (fun u ↦
        u.getLast? = some (!b) ∧ listLongestRun b u < k ∧ Q (u ++ List.replicate k b)),
      f (u ++ List.replicate k b) := by
  refine (Finset.sum_bij (fun u _ ↦ u ++ List.replicate k b) ?_ ?_ ?_ ?_).symm
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hulen, hgl, hrun, hQ⟩
    rw [mem_allBoolWords_iff] at hulen
    have hd := (listLongestRun_dropLast_decomp_iff hk).mpr ⟨u, rfl, by simp, hrun, fun _ ↦ hgl⟩
    exact Finset.mem_filter.mpr ⟨mem_allBoolWords_iff.mpr (by simp [hulen]; omega),
      hd.2, hd.1, hQ⟩
  · exact fun _ _ _ _ ↦ List.append_cancel_right
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwlen, hlt, hge, hQ⟩
    rw [mem_allBoolWords_iff] at hwlen
    rcases (listLongestRun_dropLast_decomp_iff hk).mp ⟨hge, hlt⟩ with ⟨u, rfl, hulen, hrun, hlast⟩
    simp only [List.length_append, List.length_replicate] at hwlen hulen
    exact ⟨u, Finset.mem_filter.mpr ⟨mem_allBoolWords_iff.mpr (by omega),
      hlast (by omega), hrun, hQ⟩, rfl⟩
  · exact fun _ _ ↦ rfl

private lemma filter_run_reorder (n r k : ℕ) (b : Bool) (P : List Bool → Prop) [DecidablePred P] :
    (allBoolWords n).filter (fun w ↦
        w.count false = r ∧ listLongestRun b w.dropLast < k ∧ k ≤ listLongestRun b w ∧ P w) =
      (allBoolWords n).filter (fun w ↦
        listLongestRun b w.dropLast < k ∧ k ≤ listLongestRun b w ∧ (w.count false = r ∧ P w)) :=
  Finset.filter_congr fun _ _ ↦ by tauto

/-- Strips the terminal success run `List.replicate k true` (`1 ≤ k`, `k < n`) from binary words of
length `n` hitting longest `true`-run `k` at step `n` with `r` failures, factoring out
`q ^ (r * k)` from the $q$-inversion generating sum. -/
theorem sum_words_append_replicate_true_eq (q : ℝ) {n k : ℕ} (hk : 1 ≤ k) (hnk : k < n) (r : ℕ)
    (P₂ : ℕ → Prop) [DecidablePred P₂] :
    ∑ w ∈ (allBoolWords n).filter (fun w ↦
        w.count false = r ∧ listLongestRun true w.dropLast < k ∧
          k ≤ listLongestRun true w ∧ P₂ (listLongestRun false w)),
      q ^ zeroOnePairs w =
    q ^ (r * k) *
      ∑ u ∈ (allBoolWords (n - k)).filter (fun u ↦
          u.count false = r ∧ u.getLast? = some false ∧
            listLongestRun true u < k ∧ P₂ (listLongestRun false u)),
        q ^ zeroOnePairs u := by
  rw [filter_run_reorder, sum_words_append_replicate_aux hk hnk true, Finset.mul_sum]
  have hcf_rep : (List.replicate k true).count false = 0 := by simp [List.count_replicate]
  have hnf : (!false) = true := rfl
  have hnt : (!true) = false := rfl
  refine Finset.sum_congr (Finset.filter_congr fun u _ ↦ ?_) fun u hu ↦ ?_
  · rw [hnt, List.count_append, hcf_rep, add_zero, ← hnf,
      listLongestRun_append_replicate_not false u k]; tauto
  · rw [zeroOnePairs_append, zeroOnePairs_replicate, add_zero, List.count_replicate_self,
      (Finset.mem_filter.mp hu).2.1, pow_add, mul_comm]

/-- Strips the terminal failure run `List.replicate k false` (`1 ≤ k`, `k < n`, `k ≤ r`) from
binary words of length `n` hitting longest `false`-run `k` at step `n` with `r` total failures,
preserving the $q$-inversion generating sum and reducing the failure count to `r - k`. -/
theorem sum_words_append_replicate_false_eq (q : ℝ) {n k r : ℕ} (hk : 1 ≤ k) (hnk : k < n)
    (hkr : k ≤ r) (P₁ : ℕ → Prop) [DecidablePred P₁] :
    ∑ w ∈ (allBoolWords n).filter (fun w ↦
        w.count false = r ∧ listLongestRun false w.dropLast < k ∧
          k ≤ listLongestRun false w ∧ P₁ (listLongestRun true w)),
      q ^ zeroOnePairs w =
    ∑ u ∈ (allBoolWords (n - k)).filter (fun u ↦
        u.count false = r - k ∧ u.getLast? = some true ∧
          P₁ (listLongestRun true u) ∧ listLongestRun false u < k),
      q ^ zeroOnePairs u := by
  rw [filter_run_reorder, sum_words_append_replicate_aux hk hnk false]
  have hct_rep : (List.replicate k false).count true = 0 := by simp [List.count_replicate]
  have hnf : (!false) = true := rfl
  have hnt : (!true) = false := rfl
  refine Finset.sum_congr (Finset.filter_congr fun u _ ↦ ?_) fun u _ ↦ ?_
  · rw [hnf, List.count_append, List.count_replicate_self, ← hnt,
      listLongestRun_append_replicate_not true u k]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by omega, h1, h4, h2⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h4, by omega, h3⟩⟩
  · rw [zeroOnePairs_append, zeroOnePairs_replicate, hct_rep, mul_zero, add_zero, add_zero]

/-- Decomposes the $q$-binary probability of any decidable prefix-word event
`{ω | Q (prefixWords n ω)}` by the number of failures `r ∈ I` in the prefix word. -/
theorem qBinaryMeasure_real_prefixWords_event_eq_sum_count_false {q θ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (n : ℕ) (Q : List Bool → Prop) [DecidablePred Q] (I : Finset ℕ)
    (hI : ∀ w, w.length = n → Q w → w.count false ∈ I) :
    (qBinaryMeasure q θ).real {ω | Q (prefixWords n ω)} =
      ∑ r ∈ I, θ ^ (n - r) * (∏ j ∈ Finset.range r, (1 - θ * q ^ j)) *
        ∑ w ∈ (allBoolWords n).filter (fun w ↦ w.count false = r ∧ Q w),
          q ^ zeroOnePairs w := by
  let S := (allBoolWords n).filter Q
  have hset : {ω : ℕ → Bool | Q (prefixWords n ω)} = {ω | prefixWords n ω ∈ S} := by
    ext ω; simp [S, mem_allBoolWords_iff]
  rw [hset, qBinaryMeasure_real_prefixWords_mem_finset hq0 hq1 hθ0 hθ1 n S
      (fun w hw ↦ mem_allBoolWords_iff.mp (Finset.mem_filter.mp hw).1),
    ← Finset.sum_fiberwise_of_maps_to (g := fun w ↦ w.count false) (t := I) (fun w hw ↦ by
      rcases Finset.mem_filter.mp hw with ⟨hlen, hQ⟩
      exact hI w (mem_allBoolWords_iff.mp hlen) hQ)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr (by ext w; simp [S]; tauto) fun w hw ↦ ?_
  rcases Finset.mem_filter.mp hw with ⟨hlen, hcf, _⟩
  rw [mem_allBoolWords_iff] at hlen
  have hct : w.count true = n - r := by have := count_true_add_count_false w; omega
  rw [hct, hcf]; ring

end Papers.arxiv_2206_13053
