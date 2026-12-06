module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geyang Wang, Qi Wang, "On the size
   distribution of Levenshtein balls with radius one", arXiv:2204.02201 (2024-02-23 revision),
   https://arxiv.org/abs/2204.02201. Original paper copyright (c) 2022–2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.Azuma
public import Papers.arxiv_2204_02201.LevenshteinBall

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expectations of Word Statistics, Doob Martingales, and Azuma's Inequality

This module formalizes Section 2 (Lemma 2.2, Lemma 2.6, Theorem 2.8, Doob martingales, and
Theorem 2.9) of Geyang Wang and Qi Wang, *"On the size distribution of the fixed-length
Levenshtein balls with radius one"* (`arXiv:2204.02201`, 2024-02-23 revision):

1. **Uniform and conditional expectations on $\mathbb{Z}_m^n$ (`uniformExpect`,
   `condUniformExpectFirst`, `condUniformExpectLast`, `joinPrefixSuffix`)**:
   finite-sum uniform averages $m^{-n}\sum_{\boldsymbol{x} \in \mathbb{Z}_m^n} g(\boldsymbol{x})$,
   conditioning on the first symbol $x_1$, conditioning on the last symbol $x_n$, and conditioning
   on an arbitrary prefix $\boldsymbol{x}_{[1, i]}$.
2. **Lemma 2.2 (`expect_firstAltLen`, `condExpect_firstAltLen`,
   `expect_lastAltLen`, `condExpect_lastAltLen`)**:
   for integers $n > 0$ and $m > 1$,
   $$\mathbb{E}[h(\boldsymbol{x})] = \mathbb{E}[h(\boldsymbol{x}) \mid x_1 = a]
     = 2 - \frac{1}{m^{n-1}},$$
   $$\mathbb{E}[t(\boldsymbol{x})] = \mathbb{E}[t(\boldsymbol{x}) \mid x_n = a]
     = 2 - \frac{1}{m^{n-1}}.$$
3. **Lemma 2.6 and Theorem 2.8**:
   closed-form expectations of $\sum_{i=1}^{a(\boldsymbol{x})} s_i$, $a(\boldsymbol{x})$,
   $\rho(\boldsymbol{x})$, $\sum_{i=1}^{a(\boldsymbol{x})} s_i^2$ (with the corrected $+2/m^n$
   term of Remark 2.7), and $|L_1(\boldsymbol{x})|$ (Eq. (5)).
4. **Doob martingale and Theorem 2.9 (Azuma's inequality, `wordPrefixFiltration`,
   `uniformWordMeasure`, `wordDoobMartingale`, `martingale_wordDoobMartingale`,
   `azuma_inequality_ge`, `azuma_inequality_le`)**:
   the canonical prefix filtration $\mathcal{F}_i = \sigma(X_1, \dots, X_i)$ and uniform
   probability measure on `Word m n`, the Doob martingale
   $Z_i = \mathbb{E}[f \mid X_1, \dots, X_i]$, its `MeasureTheory.Martingale` proof, and Azuma's
   concentration inequality wrapping `PaperLib.Probability.Martingale.Azuma`.

## Main declarations

* `Papers.arxiv_2204_02201.uniformExpect`: uniform expectation on `Word m n`.
* `Papers.arxiv_2204_02201.condUniformExpectFirst`,
  `Papers.arxiv_2204_02201.condUniformExpectLast`.
* `Papers.arxiv_2204_02201.expect_firstAltLen`,
  `Papers.arxiv_2204_02201.condExpect_firstAltLen`: Lemma 2.2 Eq. (1).
* `Papers.arxiv_2204_02201.expect_lastAltLen`,
  `Papers.arxiv_2204_02201.condExpect_lastAltLen`: Lemma 2.2 Eq. (2).
* `Papers.arxiv_2204_02201.expect_sumAltSegLen`,
  `Papers.arxiv_2204_02201.expect_numAltSegments`,
  `Papers.arxiv_2204_02201.expect_numRuns`,
  `Papers.arxiv_2204_02201.expect_sumAltSegLenSq`: Lemma 2.6.
* `Papers.arxiv_2204_02201.expect_card_fllBall_one`: Theorem 2.8.
* `Papers.arxiv_2204_02201.uniformWordMeasure`,
  `Papers.arxiv_2204_02201.wordPrefixFiltration`,
  `Papers.arxiv_2204_02201.wordDoobMartingale`,
  `Papers.arxiv_2204_02201.martingale_wordDoobMartingale`.
* `Papers.arxiv_2204_02201.azuma_inequality_ge`,
  `Papers.arxiv_2204_02201.azuma_inequality_le`: Theorem 2.9.

## Source correspondence

* `fllball_arxiv.tex`, Section 2, lines 122–162 and 195–256.
-/

public section

namespace Papers.arxiv_2204_02201

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Uniform Expectation, Prefix/Suffix Reassembly, and Conditioning -/

/-- The uniform expectation $\mathbb{E}_{\boldsymbol{x} \in \mathbb{Z}_m^n}[g(\boldsymbol{x})] =
m^{-n} \sum_{\boldsymbol{x} \in \mathbb{Z}_m^n} g(\boldsymbol{x})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def uniformExpect {m n : ℕ} (g : Word m n → ℝ) : ℝ :=
  (∑ x : Word m n, g x) / ((m : ℝ) ^ n)

/-- Definitional unfolding of `uniformExpect`. -/
theorem uniformExpect_def {m n : ℕ} (g : Word m n → ℝ) :
    uniformExpect g = (∑ x : Word m n, g x) / ((m : ℝ) ^ n) :=
  rfl

/-- Conditional expectation $\mathbb{E}_{\boldsymbol{x} \in \mathbb{Z}_m^n}[g(\boldsymbol{x}) \mid
x_1 = a]$ given the first symbol $x_0 = a$ ($n \ge 1$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def condUniformExpectFirst {m n : ℕ} (hn : 0 < n) (g : Word m n → ℝ) (a : Fin m) :
    ℝ :=
  (∑ x ∈ (Finset.univ : Finset (Word m n)).filter (fun x ↦ x ⟨0, hn⟩ = a), g x) /
    ((m : ℝ) ^ (n - 1))

/-- Conditional expectation $\mathbb{E}_{\boldsymbol{x} \in \mathbb{Z}_m^n}[g(\boldsymbol{x}) \mid
x_n = a]$ given the last symbol $x_{n-1} = a$ ($n \ge 1$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def condUniformExpectLast {m n : ℕ} (hn : 0 < n) (g : Word m n → ℝ) (a : Fin m) :
    ℝ :=
  (∑ x ∈ (Finset.univ : Finset (Word m n)).filter (fun x ↦ x ⟨n - 1, by omega⟩ = a), g x) /
    ((m : ℝ) ^ (n - 1))

theorem uniformExpect_const {m n : ℕ} (hm : 0 < m) (c : ℝ) :
    uniformExpect (m := m) (n := n) (fun _ ↦ c) = c := by
  have hm_ne : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hm.ne')
  rw [uniformExpect, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    mul_div_cancel_left₀ c hm_ne]

theorem uniformExpect_add {m n : ℕ} (g₁ g₂ : Word m n → ℝ) :
    uniformExpect (fun x ↦ g₁ x + g₂ x) = uniformExpect g₁ + uniformExpect g₂ := by
  simp only [uniformExpect, Finset.sum_add_distrib, add_div]

theorem uniformExpect_sub {m n : ℕ} (g₁ g₂ : Word m n → ℝ) :
    uniformExpect (fun x ↦ g₁ x - g₂ x) = uniformExpect g₁ - uniformExpect g₂ := by
  simp only [uniformExpect, Finset.sum_sub_distrib, sub_div]

theorem uniformExpect_const_mul {m n : ℕ} (c : ℝ) (g : Word m n → ℝ) :
    uniformExpect (fun x ↦ c * g x) = c * uniformExpect g := by
  simp only [uniformExpect, ← Finset.mul_sum, mul_div_assoc]

theorem uniformExpect_le_uniformExpect {m n : ℕ} {g₁ g₂ : Word m n → ℝ}
    (h : ∀ x, g₁ x ≤ g₂ x) :
    uniformExpect g₁ ≤ uniformExpect g₂ := by
  rw [uniformExpect_def, uniformExpect_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ h x) (by positivity)

theorem sum_word_snoc {m n : ℕ} {M : Type*} [AddCommMonoid M] (g : Word m (n + 1) → M) :
    (∑ x : Word m (n + 1), g x) = ∑ x₀ : Word m n, ∑ a : Fin m, g (snocWord x₀ a) := by
  rw [← Equiv.sum_comp (snocEquiv m n), Fintype.sum_prod_type]
  rfl

/-- Reassembling a prefix `u : Word m i` and suffix `v : Word m (n - i)` (for `i ≤ n`) into a word
of length `n`. -/
@[expose, nolint defsWithUnderscore]
def joinPrefixSuffix {m n i : ℕ} (hi : i ≤ n) (u : Word m i) (v : Word m (n - i)) : Word m n :=
  fun k ↦ if hk : k.1 < i then u ⟨k.1, hk⟩ else v ⟨k.1 - i, by omega⟩

/-- Definitional unfolding of `joinPrefixSuffix`. -/
theorem joinPrefixSuffix_def {m n i : ℕ} (hi : i ≤ n) (u : Word m i) (v : Word m (n - i))
    (k : Fin n) :
    joinPrefixSuffix hi u v k = if hk : k.1 < i then u ⟨k.1, hk⟩ else v ⟨k.1 - i, by omega⟩ :=
  rfl

@[simp]
theorem prefixWord_joinPrefixSuffix {m n i : ℕ} (hi : i ≤ n) (u : Word m i) (v : Word m (n - i)) :
    prefixWord (joinPrefixSuffix hi u v) i hi = u := by
  funext k
  simp [prefixWord_apply, joinPrefixSuffix, k.2]

@[simp]
theorem suffixWord_joinPrefixSuffix {m n i : ℕ} (hi : i ≤ n) (u : Word m i) (v : Word m (n - i)) :
    suffixWord (joinPrefixSuffix hi u v) i hi = v := by
  funext k
  have hnot : ¬ (i + k.1 < i) := by omega
  simp [suffixWord_apply, joinPrefixSuffix, hnot]

@[simp]
theorem joinPrefixSuffix_prefixWord_suffixWord {m n i : ℕ} (hi : i ≤ n) (x : Word m n) :
    joinPrefixSuffix hi (prefixWord x i hi) (suffixWord x i hi) = x := by
  funext k
  by_cases hk : k.1 < i
  · simp [joinPrefixSuffix, hk]
  · have hnot : ¬ k.1 < i := hk
    simp only [joinPrefixSuffix, hnot, ↓reduceDIte, suffixWord_apply]
    congr 1
    ext
    dsimp
    omega

/-- Equivalence between `{y : Word m n // prefixWord y i hi = u}` and `Word m (n - i)` given by
`suffixWord` and `joinPrefixSuffix`. -/
theorem sum_filter_prefixWord_eq {m n i : ℕ} {M : Type*} [AddCommMonoid M] (hi : i ≤ n)
    (u : Word m i) (g : Word m n → M) :
    (∑ y ∈ (Finset.univ : Finset (Word m n)).filter (fun y ↦ prefixWord y i hi = u), g y) =
      ∑ v : Word m (n - i), g (joinPrefixSuffix hi u v) := by
  have hset :
      (Finset.univ : Finset (Word m n)).filter (fun y ↦ prefixWord y i hi = u) =
        (Finset.univ : Finset (Word m (n - i))).image (joinPrefixSuffix hi u) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hy
      refine ⟨suffixWord y i hi, ?_⟩
      rw [← hy, joinPrefixSuffix_prefixWord_suffixWord]
    · rintro ⟨v, rfl⟩
      exact prefixWord_joinPrefixSuffix hi u v
  have hinj : Function.Injective (joinPrefixSuffix hi u) := by
    intro v₁ v₂ h
    have := congrArg (fun y ↦ suffixWord y i hi) h
    simpa using this
  rw [hset, Finset.sum_image (fun a _ b _ h ↦ hinj h)]

/-! ### 2. Lemma 2.2: Expectations of $h$ and $t$ -/

/-- Exact one-step formula for `lastAltLen (snocWord x a)` on `x : Word m 1`. -/
theorem lastAltLen_snocWord_len_one {m : ℕ} (x : Word m 1) (a : Fin m) :
    lastAltLen (snocWord x a) = if x 0 = a then 1 else 2 := by
  by_cases heq : x 0 = a
  · have hlast : x (Fin.last 0) = a := heq
    simp only [heq, ↓reduceIte, lastAltLen_snocWord_of_eq x a hlast]
  · simp only [heq, ↓reduceIte]
    have hlast : x (Fin.last 0) ≠ a := heq
    have h := card_deletionSphere_inter_insertionSphere_initWord x a hlast
    have hinter :
        deletionSphere 1 (snocWord x a) ∩ insertionSphere 1 (initWord x) =
          deletionSphere 1 (snocWord x a) := by
      rw [Finset.inter_eq_left]
      intro w _
      rw [mem_insertionSphere_iff]
      exact isSubsequence_zero_left (initWord x) w
    rw [hinter, card_deletionSphere_one (by omega) (snocWord x a), numRuns_snocWord,
      numRuns_one] at h
    have hne0 : x (Fin.last 0) ≠ a := heq
    simp only [hne0, ↓reduceIte] at h
    exact h.symm

/-- Exact one-step formula for `lastAltLen (snocWord x a)` on `x : Word m (n + 2)`. -/
theorem lastAltLen_snocWord_len_ge_two {m n : ℕ} (x : Word m (n + 2)) (a : Fin m) :
    lastAltLen (snocWord x a) =
      if x (Fin.last (n + 1)) = a then 1
      else if x ⟨n, by omega⟩ = a then lastAltLen x + 1
      else 2 := by
  by_cases heq : x (Fin.last (n + 1)) = a
  · simp [heq, lastAltLen_snocWord_of_eq x a heq]
  · simp only [heq, ↓reduceIte]
    have h := card_deletionSphere_inter_insertionSphere_initWord x a heq
    rw [← h]
    set x₀ := initWord x
    set b := lastSymbol x
    have hx_eq : snocWord x₀ b = x := snocWord_initWord_lastSymbol x
    have hba : b ≠ a := heq
    set x₀₀ := initWord x₀
    set c := lastSymbol x₀
    have hc_eq : c = x ⟨n, by omega⟩ := rfl
    have hx₀_eq : snocWord x₀₀ c = x₀ := snocWord_initWord_lastSymbol x₀
    have hdecomp :
        deletionSphere 1 (snocWord x a) ∩ insertionSphere 1 x₀ =
          insert x (((deletionSphere 1 x).filter
            (fun u ↦ snocWord u a ∈ insertionSphere 1 x₀)).image (fun u ↦ snocWord u a)) := by
      ext w
      simp only [Finset.mem_inter, deletionSphere_one_snocWord, Finset.mem_insert,
        Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨hwx | ⟨u, hu, rfl⟩, hw⟩
        · exact Or.inl hwx
        · exact Or.inr ⟨u, ⟨hu, hw⟩, rfl⟩
      · rintro (hwx | ⟨u, ⟨hu, hw⟩, rfl⟩)
        · rw [hwx]
          refine ⟨Or.inl rfl, ?_⟩
          rw [mem_insertionSphere_iff]
          exact isSubsequence_initWord x
        · exact ⟨Or.inr ⟨u, hu, rfl⟩, hw⟩
    have hx_notMem :
        x ∉ ((deletionSphere 1 x).filter
          (fun u ↦ snocWord u a ∈ insertionSphere 1 x₀)).image (fun u ↦ snocWord u a) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u, _, hEq⟩
      have h1 := congrArg lastSymbol hEq
      simp only [lastSymbol_snocWord] at h1
      exact hba h1.symm
    change (deletionSphere 1 (snocWord x a) ∩ insertionSphere 1 x₀).card =
      if x ⟨n, by omega⟩ = a then lastAltLen x + 1 else 2
    rw [hdecomp, Finset.card_insert_of_notMem hx_notMem,
      Finset.card_image_of_injective _ (snocWord_injective a), ← hc_eq]
    by_cases hca : c = a
    · simp only [hca, ↓reduceIte]
      have hfilter :
          (deletionSphere 1 x).filter (fun u ↦ snocWord u a ∈ insertionSphere 1 x₀) =
            deletionSphere 1 (snocWord x₀ b) ∩ insertionSphere 1 x₀₀ := by
        ext u
        rw [Finset.mem_filter, Finset.mem_inter, ← hx_eq, ← hx₀_eq, hca,
          snocWord_mem_insertionSphere_one_iff]
        simp only [true_and]
        constructor
        · rintro ⟨hu, hu_ins | rfl⟩
          · exact ⟨hu, hu_ins⟩
          · refine ⟨hu, ?_⟩
            rw [mem_insertionSphere_iff]
            exact isSubsequence_snocWord_self x₀₀ a
        · rintro ⟨hu, hu_ins⟩
          exact ⟨hu, Or.inl hu_ins⟩
      have hcb : x₀ (Fin.last n) ≠ b := by
        change c ≠ b
        rw [hca]
        exact Ne.symm hba
      rw [hfilter, card_deletionSphere_inter_insertionSphere_initWord x₀ b hcb, hx_eq]
    · simp only [hca, ↓reduceIte]
      have hfilter :
          (deletionSphere 1 x).filter (fun u ↦ snocWord u a ∈ insertionSphere 1 x₀) = {x₀} := by
        ext u
        rw [Finset.mem_filter, Finset.mem_singleton, ← hx₀_eq,
          snocWord_mem_insertionSphere_one_iff]
        simp only [Ne.symm hca, false_and, false_or]
        refine ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨?_, h1⟩⟩
        rw [h1, hx₀_eq]
        exact initWord_mem_deletionSphere_one x
      rw [hfilter, Finset.card_singleton]

/-- Pointwise sum identity for `lastAltLen` over single-symbol extensions: for every word
`x : Word m (n + 1)` ($m \ge 1$),
$\sum_{a \in \mathbb{Z}_m} t(\boldsymbol{x}a) = t(\boldsymbol{x}) + 2(m - 1)$. -/
theorem sum_lastAltLen_snocWord {m n : ℕ} (x : Word m (n + 1)) :
    ∑ a : Fin m, lastAltLen (snocWord x a) = lastAltLen x + 2 * (m - 1) := by
  rcases n with _ | n
  · simp_rw [lastAltLen_snocWord_len_one, lastAltLen_one]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (x 0))]
    simp only [↓reduceIte]
    have hrest : ∀ a ∈ Finset.univ.erase (x 0), (if x 0 = a then 1 else 2) = 2 := by
      intro a ha
      have hne : x 0 ≠ a := Ne.symm (Finset.mem_erase.mp ha).1
      simp [hne]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (x 0)), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    omega
  · simp_rw [lastAltLen_snocWord_len_ge_two]
    set b := x (Fin.last (n + 1))
    set c := x ⟨n, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    simp only [↓reduceIte]
    by_cases hcb : c = b
    · have ht1 : lastAltLen x = 1 := by
        rw [← snocWord_initWord_lastSymbol x]
        apply lastAltLen_snocWord_of_eq (initWord x) (lastSymbol x)
        exact hcb
      have hrest :
          ∀ a ∈ Finset.univ.erase b,
            (if b = a then 1 else if c = a then lastAltLen x + 1 else 2) = 2 := by
        intro a ha
        have hba : b ≠ a := Ne.symm (Finset.mem_erase.mp ha).1
        have hca : c ≠ a := by rwa [hcb]
        simp [hba, hca]
      rw [Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, ht1]
      omega
    · have hc_mem : c ∈ Finset.univ.erase b :=
        Finset.mem_erase.mpr ⟨hcb, Finset.mem_univ c⟩
      rw [← Finset.add_sum_erase _ _ hc_mem]
      have hbc : b ≠ c := Ne.symm hcb
      simp only [hbc, ↓reduceIte]
      have hrest :
          ∀ a ∈ (Finset.univ.erase b).erase c,
            (if b = a then 1 else if c = a then lastAltLen x + 1 else 2) = 2 := by
        intro a ha
        have hca : c ≠ a := Ne.symm (Finset.mem_erase.mp ha).1
        have hba : b ≠ a := Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        simp [hba, hca]
      rw [Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem hc_mem, Finset.card_erase_of_mem (Finset.mem_univ b),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hm_ge2 : 2 ≤ m := by
        have hb_lt := b.2
        have hc_lt := c.2
        have hne_val : c.1 ≠ b.1 := fun h ↦ hcb (Fin.ext h)
        omega
      omega

/-- Exact sum of $t(\boldsymbol{x})$ over all $\boldsymbol{x} \in \mathbb{Z}_m^n$ ($n \ge 1$):
$\left(\sum_{\boldsymbol{x} \in \mathbb{Z}_m^n} t(\boldsymbol{x})\right) + m = 2 m^n$. -/
theorem sum_lastAltLen_add_eq {m n : ℕ} (hn : 0 < n) :
    (∑ x : Word m n, lastAltLen x) + m = 2 * m ^ n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hempty : IsEmpty (Word 0 n) := ⟨fun x ↦ Fin.elim0 (x ⟨0, hn⟩)⟩
    simp [Nat.zero_pow hn]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    clear hn
    induction k with
    | zero =>
      simp [Fintype.card_pi]
      omega
    | succ k ih =>
      rw [sum_word_snoc]
      simp_rw [sum_lastAltLen_snocWord]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [pow_succ (m' + 1) (k + 1)]
      linarith

/-- Exact sum of $h(\boldsymbol{x})$ over all $\boldsymbol{x} \in \mathbb{Z}_m^n$ ($n \ge 1$):
$\left(\sum_{\boldsymbol{x} \in \mathbb{Z}_m^n} h(\boldsymbol{x})\right) + m = 2 m^n$. -/
theorem sum_firstAltLen_add_eq {m n : ℕ} (hn : 0 < n) :
    (∑ x : Word m n, firstAltLen x) + m = 2 * m ^ n := by
  have hrev : (∑ x : Word m n, firstAltLen x) = ∑ x : Word m n, lastAltLen x := by
    rw [← Equiv.sum_comp (revWordEquiv m n)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact (lastAltLen_eq_firstAltLen_revWord x).symm
  rw [hrev]
  exact sum_lastAltLen_add_eq hn

lemma isAltSegment_comp_equiv {m n : ℕ} (σ : Fin m ≃ Fin m) (x : Word m n) (i j : ℕ) :
    IsAltSegment (σ ∘ x) i j ↔ IsAltSegment x i j := by
  simp only [isAltSegment_def, Function.comp_apply, σ.injective.ne_iff, σ.injective.eq_iff]

lemma firstAltLen_comp_equiv {m n : ℕ} (σ : Fin m ≃ Fin m) (x : Word m n) :
    firstAltLen (σ ∘ x) = firstAltLen x := by
  simp only [firstAltLen_def, isAltSegment_comp_equiv]

lemma lastAltLen_comp_equiv {m n : ℕ} (σ : Fin m ≃ Fin m) (x : Word m n) :
    lastAltLen (σ ∘ x) = lastAltLen x := by
  simp only [lastAltLen_def, isAltSegment_comp_equiv]

lemma sum_filter_coord_eq_of_perm_invariant {m n : ℕ} {g : Word m n → ℕ}
    (hg : ∀ (σ : Fin m ≃ Fin m) (x : Word m n), g (σ ∘ x) = g x)
    (idx : Fin n) (a : Fin m) :
    m * (∑ x ∈ (Finset.univ : Finset (Word m n)).filter (fun x ↦ x idx = a), g x) =
      ∑ x : Word m n, g x := by
  have hconst :
      ∀ b : Fin m,
        (∑ x ∈ (Finset.univ : Finset (Word m n)).filter (fun x ↦ x idx = b), g x) =
          ∑ x ∈ (Finset.univ : Finset (Word m n)).filter (fun x ↦ x idx = a), g x := by
    intro b
    let σ := Equiv.swap a b
    let e : Word m n ≃ Word m n := Equiv.piCongrRight (fun _ ↦ σ)
    have hset :
        (Finset.univ : Finset (Word m n)).filter (fun x ↦ x idx = b) =
          ((Finset.univ : Finset (Word m n)).filter (fun x ↦ x idx = a)).map e.toEmbedding := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · intro hxb
        refine ⟨σ ∘ x, ?_, ?_⟩
        · change σ (x idx) = a
          rw [hxb, Equiv.swap_apply_right]
        · funext k
          change σ (σ (x k)) = x k
          exact Equiv.swap_apply_self a b (x k)
      · rintro ⟨y, hya, rfl⟩
        change σ (y idx) = b
        rw [hya, Equiv.swap_apply_left]
    rw [hset, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact hg σ x
  have hpart :
      (∑ x : Word m n, g x) =
        ∑ b : Fin m, ∑ x ∈ (Finset.univ : Finset (Word m n)).filter (fun x ↦ x idx = b), g x := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext x
      simp
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hne (hx1.symm.trans hx2)
  rw [hpart]
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Lemma 2.2 (Eq. (1), unconditional expectation)**: for integers
$n > 0$ and $m > 1$,
$$\underset{\boldsymbol{x} \in \mathbb{Z}_m^n}{\mathbb{E}}[h(\boldsymbol{x})]
  = 2 - \frac{1}{m^{n-1}}.$$ -/
theorem expect_firstAltLen {m n : ℕ} (hm : 1 < m) (hn : 0 < n) :
    uniformExpect (fun x : Word m n ↦ (firstAltLen x : ℝ)) =
      2 - 1 / ((m : ℝ) ^ (n - 1)) := by
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hsum : (∑ x : Word m n, (firstAltLen x : ℝ)) + (m : ℝ) = 2 * ((m : ℝ) ^ n) := by
    exact_mod_cast sum_firstAltLen_add_eq (m := m) hn
  have hpow : (m : ℝ) ^ n = (m : ℝ) * (m : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [uniformExpect]
  have h1 : (∑ x : Word m n, (firstAltLen x : ℝ)) = 2 * ((m : ℝ) ^ n) - (m : ℝ) := by linarith
  rw [h1, hpow]
  field_simp

/-- **Lemma 2.2 (Eq. (1), conditional expectation given $x_1 = a$)**:
for integers $n > 0$, $m > 1$, and any symbol $a \in \mathbb{Z}_m$,
$$\underset{\boldsymbol{x} \in \mathbb{Z}_m^n}{\mathbb{E}}[h(\boldsymbol{x}) \mid x_1 = a]
 = \underset{\boldsymbol{x} \in \mathbb{Z}_m^n}{\mathbb{E}}[h(\boldsymbol{x})]
 = 2 - \frac{1}{m^{n-1}}.$$ -/
theorem condExpect_firstAltLen {m n : ℕ} (hm : 1 < m) (hn : 0 < n) (a : Fin m) :
    condUniformExpectFirst hn (fun x : Word m n ↦ (firstAltLen x : ℝ)) a =
      uniformExpect (fun x : Word m n ↦ (firstAltLen x : ℝ)) ∧
    condUniformExpectFirst hn (fun x : Word m n ↦ (firstAltLen x : ℝ)) a =
      2 - 1 / ((m : ℝ) ^ (n - 1)) := by
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hperm :
      (m : ℝ) * (∑ x ∈ (Finset.univ : Finset (Word m n)).filter (fun x ↦ x ⟨0, hn⟩ = a),
        (firstAltLen x : ℝ)) = ∑ x : Word m n, (firstAltLen x : ℝ) := by
    exact_mod_cast sum_filter_coord_eq_of_perm_invariant firstAltLen_comp_equiv ⟨0, hn⟩ a
  have hpow : (m : ℝ) ^ n = (m : ℝ) * (m : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have heq :
      condUniformExpectFirst hn (fun x : Word m n ↦ (firstAltLen x : ℝ)) a =
        uniformExpect (fun x : Word m n ↦ (firstAltLen x : ℝ)) := by
    rw [condUniformExpectFirst, uniformExpect, ← hperm, hpow]
    field_simp
  exact ⟨heq, heq.trans (expect_firstAltLen hm hn)⟩

/-- **Lemma 2.2 (Eq. (2), unconditional expectation)**: for integers
$n > 0$ and $m > 1$,
$$\underset{\boldsymbol{x} \in \mathbb{Z}_m^n}{\mathbb{E}}[t(\boldsymbol{x})]
  = 2 - \frac{1}{m^{n-1}}.$$ -/
theorem expect_lastAltLen {m n : ℕ} (hm : 1 < m) (hn : 0 < n) :
    uniformExpect (fun x : Word m n ↦ (lastAltLen x : ℝ)) =
      2 - 1 / ((m : ℝ) ^ (n - 1)) := by
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hsum : (∑ x : Word m n, (lastAltLen x : ℝ)) + (m : ℝ) = 2 * ((m : ℝ) ^ n) := by
    exact_mod_cast sum_lastAltLen_add_eq (m := m) hn
  have hpow : (m : ℝ) ^ n = (m : ℝ) * (m : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [uniformExpect]
  have h1 : (∑ x : Word m n, (lastAltLen x : ℝ)) = 2 * ((m : ℝ) ^ n) - (m : ℝ) := by linarith
  rw [h1, hpow]
  field_simp

/-- **Lemma 2.2 (Eq. (2), conditional expectation given $x_n = a$)**:
for integers $n > 0$, $m > 1$, and any symbol $a \in \mathbb{Z}_m$,
$$\underset{\boldsymbol{x} \in \mathbb{Z}_m^n}{\mathbb{E}}[t(\boldsymbol{x}) \mid x_n = a]
 = \underset{\boldsymbol{x} \in \mathbb{Z}_m^n}{\mathbb{E}}[t(\boldsymbol{x})]
 = 2 - \frac{1}{m^{n-1}}.$$ -/
theorem condExpect_lastAltLen {m n : ℕ} (hm : 1 < m) (hn : 0 < n) (a : Fin m) :
    condUniformExpectLast hn (fun x : Word m n ↦ (lastAltLen x : ℝ)) a =
      uniformExpect (fun x : Word m n ↦ (lastAltLen x : ℝ)) ∧
    condUniformExpectLast hn (fun x : Word m n ↦ (lastAltLen x : ℝ)) a =
      2 - 1 / ((m : ℝ) ^ (n - 1)) := by
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hperm :
      (m : ℝ) * (∑ x ∈ (Finset.univ : Finset (Word m n)).filter
        (fun x ↦ x ⟨n - 1, by omega⟩ = a), (lastAltLen x : ℝ)) =
        ∑ x : Word m n, (lastAltLen x : ℝ) := by
    exact_mod_cast sum_filter_coord_eq_of_perm_invariant lastAltLen_comp_equiv ⟨n - 1, by omega⟩ a
  have hpow : (m : ℝ) ^ n = (m : ℝ) * (m : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have heq :
      condUniformExpectLast hn (fun x : Word m n ↦ (lastAltLen x : ℝ)) a =
        uniformExpect (fun x : Word m n ↦ (lastAltLen x : ℝ)) := by
    rw [condUniformExpectLast, uniformExpect, ← hperm, hpow]
    field_simp
  exact ⟨heq, heq.trans (expect_lastAltLen hm hn)⟩

/-! ### 3. Lemma 2.6 and Theorem 2.8 -/

/-- Exact sum of $\rho(\boldsymbol{x})$ over all $\boldsymbol{x} \in \mathbb{Z}_m^n$ ($n \ge 1$):
$\sum_{\boldsymbol{x} \in \mathbb{Z}_m^n} \rho(\boldsymbol{x}) = m^n + (n - 1)(m - 1) m^{n-1}$. -/
theorem sum_numRuns_eq {m n : ℕ} (hn : 0 < n) :
    (∑ x : Word m n, numRuns x) = m ^ n + (n - 1) * (m - 1) * m ^ (n - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hempty : IsEmpty (Word 0 n) := ⟨fun x ↦ Fin.elim0 (x ⟨0, hn⟩)⟩
    simp [Nat.zero_pow hn]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    clear hn
    induction k with
    | zero =>
      simp [Fintype.card_pi]
    | succ k ih =>
      rw [sum_word_snoc]
      have hstep : ∀ x₀ : Word m (k + 1),
          (∑ a : Fin m, numRuns (snocWord x₀ a)) = m * numRuns x₀ + (m - 1) := by
        intro x₀
        simp_rw [numRuns_snocWord]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ (x₀ (Fin.last k)))]
        simp only [↓reduceIte, zero_add]
        have hrest :
            ∀ a ∈ Finset.univ.erase (x₀ (Fin.last k)),
              (if x₀ (Fin.last k) = a then 0 else 1) = 1 := by
          intro a ha
          have hne : x₀ (Fin.last k) ≠ a := Ne.symm (Finset.mem_erase.mp ha).1
          simp [hne]
        rw [Finset.sum_congr rfl hrest, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ (x₀ (Fin.last k))),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const, Finset.card_univ,
        Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
        smul_eq_mul]
      simp only [Nat.add_sub_cancel]
      rw [pow_succ' m (k + 1), pow_succ' m k]
      ring

/-- One-step recurrence for `#(tripleDistinctFinset (snocWord x a))` on `x : Word m (n + 2)`. -/
theorem card_tripleDistinctFinset_snocWord {m n : ℕ} (x : Word m (n + 2)) (a : Fin m) :
    (tripleDistinctFinset (snocWord x a)).card =
      (tripleDistinctFinset x).card +
        if x ⟨n, by omega⟩ ≠ x (Fin.last (n + 1)) ∧
           x (Fin.last (n + 1)) ≠ a ∧
           x ⟨n, by omega⟩ ≠ a then 1 else 0 := by
  rw [tripleDistinctFinset_def, tripleDistinctFinset_def, Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_castSucc
    (fun i : Fin (n + 1) ↦
      if (snocWord x a) ⟨i.1, by omega⟩ ≠ (snocWord x a) ⟨i.1 + 1, by omega⟩ ∧
         (snocWord x a) ⟨i.1 + 1, by omega⟩ ≠ (snocWord x a) ⟨i.1 + 2, by omega⟩ ∧
         (snocWord x a) ⟨i.1, by omega⟩ ≠ (snocWord x a) ⟨i.1 + 2, by omega⟩ then 1 else 0) |>.trans
    (by
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk1 : snocWord x a ⟨k.1, by omega⟩ = x ⟨k.1, by omega⟩ :=
          snocWord_castSucc x a ⟨k.1, by omega⟩
        have hk2 : snocWord x a ⟨k.1 + 1, by omega⟩ = x ⟨k.1 + 1, by omega⟩ :=
          snocWord_castSucc x a ⟨k.1 + 1, by omega⟩
        have hk3 : snocWord x a ⟨k.1 + 2, by omega⟩ = x ⟨k.1 + 2, by omega⟩ :=
          snocWord_castSucc x a ⟨k.1 + 2, by omega⟩
        dsimp
        simp only [hk1, hk2, hk3]
      · have hlast1 : snocWord x a ⟨n, by omega⟩ = x ⟨n, by omega⟩ :=
          snocWord_castSucc x a ⟨n, by omega⟩
        have hlast2 : snocWord x a ⟨n + 1, by omega⟩ = x (Fin.last (n + 1)) :=
          snocWord_castSucc x a (Fin.last (n + 1))
        have hlast3 : snocWord x a ⟨n + 2, by omega⟩ = a :=
          snocWord_last x a
        dsimp
        simp only [hlast1, hlast2, hlast3])

/-- Exact sum of `#(tripleDistinctFinset x)` over all $\boldsymbol{x} \in \mathbb{Z}_m^n$:
$\sum_{\boldsymbol{x} \in \mathbb{Z}_m^n} \#\mathrm{tripleDistinctFinset}(\boldsymbol{x}) =
  (n - 2)(m - 1)(m - 2) m^{n-2}$. -/
theorem sum_card_tripleDistinctFinset_eq {m n : ℕ} :
    (∑ x : Word m n, (tripleDistinctFinset x).card) =
      (n - 2) * (m - 1) * (m - 2) * m ^ (n - 2) := by
  rcases n with _ | _ | k
  · have hzero : ∀ x : Word m 0, (tripleDistinctFinset x).card = 0 := fun x ↦ by
      have h : (tripleDistinctFinset x).card ≤ Fintype.card (Fin 0) := Finset.card_le_univ _
      simpa using h
    simp [hzero]
  · have hzero : ∀ x : Word m 1, (tripleDistinctFinset x).card = 0 := fun x ↦ by
      have h : (tripleDistinctFinset x).card ≤ Fintype.card (Fin (1 - 2)) := Finset.card_le_univ _
      simpa using h
    simp [hzero]
  · induction k with
    | zero =>
      have hzero : ∀ x : Word m 2, (tripleDistinctFinset x).card = 0 := fun x ↦ by
        have h : (tripleDistinctFinset x).card ≤ Fintype.card (Fin (2 - 2)) := Finset.card_le_univ _
        simpa using h
      simp [hzero]
    | succ k ih =>
      rw [sum_word_snoc]
      have hstep :
          ∀ x : Word m (k + 2),
            (∑ a : Fin m, (tripleDistinctFinset (snocWord x a)).card) =
              m * (tripleDistinctFinset x).card +
                if x ⟨k, by omega⟩ = x (Fin.last (k + 1)) then 0 else m - 2 := by
        intro x
        simp_rw [card_tripleDistinctFinset_snocWord]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
        congr 1
        set c := x ⟨k, by omega⟩
        set b := x (Fin.last (k + 1))
        by_cases hcb : c = b
        · simp [hcb]
        · simp only [hcb, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
          have hc_mem : c ∈ Finset.univ.erase b :=
            Finset.mem_erase.mpr ⟨hcb, Finset.mem_univ c⟩
          rw [← Finset.add_sum_erase _ _ hc_mem]
          simp only [not_true_eq_false, false_and, and_false, ↓reduceIte, zero_add]
          have hrest :
              ∀ a ∈ (Finset.univ.erase b).erase c,
                (if ¬b = a ∧ ¬c = a then 1 else 0) = 1 := by
            intro a ha
            have hca : c ≠ a := Ne.symm (Finset.mem_erase.mp ha).1
            have hba : b ≠ a := Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
            simp [hba, hca]
          rw [Finset.sum_congr rfl hrest, Finset.sum_const,
            Finset.card_erase_of_mem hc_mem, Finset.card_erase_of_mem (Finset.mem_univ b),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          omega
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih]
      have hcount_ne :
          (∑ x : Word m (k + 2),
            if x ⟨k, by omega⟩ = x (Fin.last (k + 1)) then 0 else m - 2) =
          (m - 1) * (m - 2) * m ^ (k + 1) := by
        rw [sum_word_snoc]
        have Dinner :
            ∀ x₀ : Word m (k + 1),
              (∑ b : Fin m,
                if (snocWord x₀ b) ⟨k, by omega⟩ = (snocWord x₀ b) (Fin.last (k + 1))
                then 0 else m - 2) = (m - 1) * (m - 2) := by
          intro x₀
          have hs1 : ∀ b : Fin m, (snocWord x₀ b) ⟨k, by omega⟩ = x₀ (Fin.last k) := fun b ↦
            snocWord_castSucc x₀ b (Fin.last k)
          have hs2 : ∀ b : Fin m, (snocWord x₀ b) (Fin.last (k + 1)) = b := fun b ↦
            snocWord_last x₀ b
          simp_rw [hs1, hs2]
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp
          · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (x₀ (Fin.last k)))]
            simp only [↓reduceIte, zero_add]
            have hrest :
                ∀ b ∈ Finset.univ.erase (x₀ (Fin.last k)),
                  (if x₀ (Fin.last k) = b then 0 else m - 2) = m - 2 := by
              intro b hb
              have hne : x₀ (Fin.last k) ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
              simp [hne]
            rw [Finset.sum_congr rfl hrest, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ (x₀ (Fin.last k))),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        simp_rw [Dinner]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
        ring
      rw [hcount_ne]
      have hsub : k + 1 + 2 - 2 = k + 1 := rfl
      have hsub0 : k + 2 - 2 = k := rfl
      rw [hsub, hsub0, pow_succ' m k]
      ring

/-- Pointwise sum identity for `#(altSubsegments3 (snocWord x a))` over $a \in \mathbb{Z}_m$:
$\left(\sum_{a \in \mathbb{Z}_m} \#\mathrm{altSubsegments3}(\boldsymbol{x}a)\right) + 1 =
  m \cdot \#\mathrm{altSubsegments3}(\boldsymbol{x}) + t(\boldsymbol{x})$. -/
theorem sum_card_altSubsegments3_snocWord {m n : ℕ} (hm : 0 < m) (x : Word m (n + 1)) :
    (∑ a : Fin m, (altSubsegments3 (snocWord x a)).card) + 1 =
      m * (altSubsegments3 x).card + lastAltLen x := by
  have h1 :
      ∑ a : Fin m,
        ((altSubsegments3 (snocWord x a)).card + 1 +
          if x (Fin.last n) = a then 0 else 1) =
      ∑ a : Fin m, ((altSubsegments3 x).card + lastAltLen (snocWord x a)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact card_altSubsegments3_snocWord_add_lastAltLen x a
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_lastAltLen_snocWord] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  have hne_sum : (∑ a : Fin m, if x (Fin.last n) = a then 0 else 1) = m - 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (x (Fin.last n)))]
    simp only [↓reduceIte, zero_add]
    have hrest :
        ∀ a ∈ Finset.univ.erase (x (Fin.last n)),
          (if x (Fin.last n) = a then 0 else 1) = 1 := by
      intro a ha
      have hne : x (Fin.last n) ≠ a := Ne.symm (Finset.mem_erase.mp ha).1
      simp [hne]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (x (Fin.last n))),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [hne_sum] at h1
  omega

/-- Exact sum of `#(altSubsegments3 x)` over all $\boldsymbol{x} \in \mathbb{Z}_m^n$ ($m, n \ge 1$):
$(m - 1) \left(\sum_{\boldsymbol{x} \in \mathbb{Z}_m^n}
  \#\mathrm{altSubsegments3}(\boldsymbol{x})\right)
 + m^n = (n - 1)(m - 1) m^{n-1} + m$. -/
theorem sum_card_altSubsegments3_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (m - 1) * (∑ x : Word m n, (altSubsegments3 x).card) + m ^ n =
      (n - 1) * (m - 1) * m ^ (n - 1) + m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction k with
  | zero =>
    have hzero : ∀ x : Word m 1, (altSubsegments3 x).card = 0 := fun x ↦ by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ⟨p, q⟩ h
      rw [mem_altSubsegments3_iff] at h
      have := h.2.2.1
      omega
    simp [hzero]
  | succ k ih =>
    have hstep :
        (∑ x : Word m (k + 2), (altSubsegments3 x).card) + m ^ (k + 1) + m =
          m * (∑ x₀ : Word m (k + 1), (altSubsegments3 x₀).card) + 2 * m ^ (k + 1) := by
      rw [sum_word_snoc]
      have hsum1 :
          (∑ x₀ : Word m (k + 1), ∑ a : Fin m, (altSubsegments3 (snocWord x₀ a)).card) +
            m ^ (k + 1) =
          ∑ x₀ : Word m (k + 1),
            ((∑ a : Fin m, (altSubsegments3 (snocWord x₀ a)).card) + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
          smul_eq_mul, mul_one]
      rw [hsum1]
      simp_rw [sum_card_altSubsegments3_snocWord hm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc,
        sum_lastAltLen_add_eq (Nat.succ_pos k)]
    have hstep_simplified :
        (∑ x : Word m (k + 2), (altSubsegments3 x).card) + m =
          m * (∑ x₀ : Word m (k + 1), (altSubsegments3 x₀).card) + m ^ (k + 1) := by
      linarith
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    have hmul := congrArg (m' * ·) hstep_simplified
    have hih_mul := congrArg ((m' + 1) * ·) ih
    have h1 :
        m' * (∑ x : Word (m' + 1) (k + 2), (altSubsegments3 x).card) +
          m' * (m' + 1) + (m' + 1) ^ (k + 1) =
        (m' + 1) * (m' * (∑ x₀ : Word (m' + 1) (k + 1), (altSubsegments3 x₀).card) +
          (m' + 1) ^ (k + 1)) := by
      linarith [ (by ring :
        m' * ((m' + 1) * (∑ x₀ : Word (m' + 1) (k + 1), (altSubsegments3 x₀).card) +
          (m' + 1) ^ (k + 1)) + (m' + 1) ^ (k + 1) =
        (m' + 1) * (m' * (∑ x₀ : Word (m' + 1) (k + 1), (altSubsegments3 x₀).card) +
          (m' + 1) ^ (k + 1))) ]
    have h2 :
        (m' + 1) * (k * m' * (m' + 1) ^ k + (m' + 1)) + (m' + 1) ^ (k + 1 + 1) =
        (k + 1) * m' * (m' + 1) ^ (k + 1) + (m' + 1) +
          m' * (m' + 1) + (m' + 1) ^ (k + 1) := by
      rw [pow_succ' (m' + 1) (k + 1), pow_succ' (m' + 1) k]
      ring
    linarith

/-- **Lemma 2.6(1) (first equation)**: for integers
$m, n > 1$,
$$\underset{\boldsymbol{x} \in \mathbb{Z}_m^n}{\mathbb{E}}\!\left[
  \sum_{i=1}^{a(\boldsymbol{x})} s_i\right]
 = n + (n - 2) \cdot \frac{(m - 1)(m - 2)}{m^2}.$$ -/
theorem expect_sumAltSegLen {m n : ℕ} (hm : 1 < m) (hn : 1 < n) :
    uniformExpect (fun x : Word m n ↦ (sumAltSegLen x : ℝ)) =
      (n : ℝ) + ((n : ℝ) - 2) * (((m : ℝ) - 1) * ((m : ℝ) - 2) / ((m : ℝ) ^ 2)) := by
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hn_pos : 0 < n := by omega
  have hpoint :
      (fun x : Word m n ↦ (sumAltSegLen x : ℝ)) =
        fun x : Word m n ↦ (n : ℝ) + ((tripleDistinctFinset x).card : ℝ) := by
    funext x
    exact_mod_cast sumAltSegLen_eq_add_card_tripleDistinct hn_pos x
  rw [hpoint, uniformExpect_add, uniformExpect_const (by omega), uniformExpect]
  congr 1
  have hsum :
      (∑ x : Word m n, ((tripleDistinctFinset x).card : ℝ)) =
        ((n : ℝ) - 2) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) ^ (n - 2)) := by
    have hnat :
        (∑ x : Word m n, ((tripleDistinctFinset x).card : ℝ)) =
          ((n - 2 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * ((m : ℝ) ^ (n - 2)) := by
      exact_mod_cast sum_card_tripleDistinctFinset_eq (m := m) (n := n)
    rw [hnat, Nat.cast_sub hn, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub hm]
    push_cast
    ring
  have hpow : (m : ℝ) ^ n = ((m : ℝ) ^ 2) * ((m : ℝ) ^ (n - 2)) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  rw [hsum, hpow]
  field_simp

/-- **Lemma 2.6(3) (third equation)**: for integers
$m, n > 1$,
$$\underset{\boldsymbol{x} \in \mathbb{Z}_m^n}{\mathbb{E}}[\rho(\boldsymbol{x})]
 = n - \frac{n - 1}{m}.$$ -/
theorem expect_numRuns {m n : ℕ} (hm : 1 < m) (hn : 1 < n) :
    uniformExpect (fun x : Word m n ↦ (numRuns x : ℝ)) =
      (n : ℝ) - ((n : ℝ) - 1) / (m : ℝ) := by
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hn_pos : 0 < n := by omega
  have hsum :
      (∑ x : Word m n, (numRuns x : ℝ)) =
        ((m : ℝ) ^ n) + ((n : ℝ) - 1) * ((m : ℝ) - 1) * ((m : ℝ) ^ (n - 1)) := by
    have hnat :
        (∑ x : Word m n, (numRuns x : ℝ)) =
          ((m : ℝ) ^ n) + ((n - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m : ℝ) ^ (n - 1)) := by
      exact_mod_cast sum_numRuns_eq (m := m) hn_pos
    rw [hnat, Nat.cast_sub hn_pos, Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast
    ring
  have hpow : (m : ℝ) ^ n = (m : ℝ) * ((m : ℝ) ^ (n - 1)) := by
    rw [← pow_succ', Nat.sub_add_cancel hn_pos]
  rw [uniformExpect, hsum, hpow]
  field_simp
  ring

/-- **Lemma 2.6(2) (second equation)**: for integers
$m, n > 1$,
$$\underset{\boldsymbol{x} \in \mathbb{Z}_m^n}{\mathbb{E}}[a(\boldsymbol{x})]
 = 1 + \frac{(n - 2)(m - 1)(m - 2)}{m^2} + \frac{n - 1}{m}.$$ -/
theorem expect_numAltSegments {m n : ℕ} (hm : 1 < m) (hn : 1 < n) :
    uniformExpect (fun x : Word m n ↦ (numAltSegments x : ℝ)) =
      1 + ((n : ℝ) - 2) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / ((m : ℝ) ^ 2) +
        ((n : ℝ) - 1) / (m : ℝ) := by
  have hn_pos : 0 < n := by omega
  have hpoint :
      (fun x : Word m n ↦ (numAltSegments x : ℝ)) =
        fun x : Word m n ↦ ((sumAltSegLen x : ℝ) + 1) - (numRuns x : ℝ) := by
    funext x
    have h := sumAltSegLen_add_one hn_pos x
    have hr : (sumAltSegLen x : ℝ) + 1 = (numRuns x : ℝ) + (numAltSegments x : ℝ) := by
      exact_mod_cast h
    linarith
  rw [hpoint, uniformExpect_sub, uniformExpect_add, uniformExpect_const (by omega),
    expect_sumAltSegLen hm hn, expect_numRuns hm hn]
  ring

/-- Expectation of `#(altSubsegments3 x)` over uniform $\boldsymbol{x} \in \mathbb{Z}_m^n$
($m > 1, n \ge 1$). -/
theorem expect_card_altSubsegments3 {m n : ℕ} (hm : 1 < m) (hn : 0 < n) :
    uniformExpect (fun x : Word m n ↦ ((altSubsegments3 x).card : ℝ)) =
      ((n : ℝ) - 1) / (m : ℝ) -
        (((m : ℝ) ^ (n - 1) - 1) / (((m : ℝ) ^ (n - 1)) * ((m : ℝ) - 1))) := by
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hm1_pos : 0 < (m : ℝ) - 1 := by
    have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith
  have hsum :
      ((m : ℝ) - 1) * (∑ x : Word m n, ((altSubsegments3 x).card : ℝ)) + ((m : ℝ) ^ n) =
        ((n : ℝ) - 1) * ((m : ℝ) - 1) * ((m : ℝ) ^ (n - 1)) + (m : ℝ) := by
    have hnat :
        ((m - 1 : ℕ) : ℝ) * (∑ x : Word m n, ((altSubsegments3 x).card : ℝ)) + ((m : ℝ) ^ n) =
          ((n - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m : ℝ) ^ (n - 1)) + (m : ℝ) := by
      exact_mod_cast sum_card_altSubsegments3_eq (m := m) (by omega) hn
    rw [Nat.cast_sub hn, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hnat
    exact hnat
  have hpow : (m : ℝ) ^ n = (m : ℝ) * ((m : ℝ) ^ (n - 1)) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [uniformExpect]
  have h1 :
      (∑ x : Word m n, ((altSubsegments3 x).card : ℝ)) =
        (((n : ℝ) - 1) * ((m : ℝ) - 1) * ((m : ℝ) ^ (n - 1)) + (m : ℝ) - ((m : ℝ) ^ n)) /
          ((m : ℝ) - 1) := by
    rw [eq_div_iff hm1_pos.ne']
    linarith
  rw [h1, hpow]
  field_simp
  ring

/-- **Lemma 2.6(4) (Eq. (4))**: for
integers $m, n > 1$,
$$\underset{\boldsymbol{x} \in \mathbb{Z}_m^n}{\mathbb{E}}\!\left[
  \sum_{i=1}^{a(\boldsymbol{x})} s_i^2\right]
 = \frac{n(4m^2 - 3m + 2)}{m^2} + \frac{6m - 4}{m^2} - 4
   - \frac{2}{m - 1}\left(1 - \frac{1}{m^n}\right) + \frac{2}{m^n}.$$ -/
theorem expect_sumAltSegLenSq {m n : ℕ} (hm : 1 < m) (hn : 1 < n) :
    uniformExpect (fun x : Word m n ↦ (sumAltSegLenSq x : ℝ)) =
      (n : ℝ) * (4 * (m : ℝ) ^ 2 - 3 * (m : ℝ) + 2) / ((m : ℝ) ^ 2) +
        (6 * (m : ℝ) - 4) / ((m : ℝ) ^ 2) - 4 -
        (2 / ((m : ℝ) - 1)) * (1 - 1 / ((m : ℝ) ^ n)) + 2 / ((m : ℝ) ^ n) := by
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hm1_pos : 0 < (m : ℝ) - 1 := by
    have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith
  have hn_pos : 0 < n := by omega
  have hpoint :
      (fun x : Word m n ↦ (sumAltSegLenSq x : ℝ)) =
        fun x : Word m n ↦
          (3 * (sumAltSegLen x : ℝ) - 2 * (numAltSegments x : ℝ)) +
            2 * ((altSubsegments3 x).card : ℝ) := by
    funext x
    have h := half_sumAltSegLenSq_sub_three_halves x
    linarith
  rw [hpoint, uniformExpect_add, uniformExpect_sub, uniformExpect_const_mul,
    uniformExpect_const_mul, uniformExpect_const_mul, expect_sumAltSegLen hm hn,
    expect_numAltSegments hm hn, expect_card_altSubsegments3 hm hn_pos]
  have hpow : (m : ℝ) ^ n = (m : ℝ) * ((m : ℝ) ^ (n - 1)) := by
    rw [← pow_succ', Nat.sub_add_cancel hn_pos]
  rw [hpow]
  field_simp
  ring

/-- **Theorem 2.8 (Eq. (5))**: for integers
$m, n > 1$,
$$\underset{\boldsymbol{x} \in \mathbb{Z}_m^n}{\mathbb{E}}[|L_1(\boldsymbol{x})|]
 = n^2 \left(m + \frac{1}{m} - 2\right) + 2 - \frac{n}{m}
   + \frac{m^{n-1} - 1}{m^{n-1}(m - 1)}.$$ -/
theorem expect_card_fllBall_one {m n : ℕ} (hm : 1 < m) (hn : 1 < n) :
    uniformExpect (fun x : Word m n ↦ ((fllBall 1 x).card : ℝ)) =
      (n : ℝ) ^ 2 * ((m : ℝ) + 1 / (m : ℝ) - 2) + 2 - (n : ℝ) / (m : ℝ) +
        (((m : ℝ) ^ (n - 1) - 1) / (((m : ℝ) ^ (n - 1)) * ((m : ℝ) - 1))) := by
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hm1_pos : 0 < (m : ℝ) - 1 := by
    have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith
  have hn_pos : 0 < n := by omega
  have hpoint :
      (fun x : Word m n ↦ ((fllBall 1 x).card : ℝ)) =
        fun x : Word m n ↦
          (((m : ℝ) * (n : ℝ) - (n : ℝ) - 1) * (numRuns x : ℝ) + 2) -
            ((altSubsegments3 x).card : ℝ) := by
    funext x
    have h :
        ((fllBall 1 x).card : ℝ) + ((altSubsegments3 x).card : ℝ) +
          (numRuns x : ℝ) * ((n : ℝ) + 1) =
        (numRuns x : ℝ) * ((m : ℝ) * (n : ℝ)) + 2 := by
      exact_mod_cast card_fllBall_one_add_card_altSubsegments3 (by omega) hn_pos x
    linarith
  rw [hpoint, uniformExpect_sub, uniformExpect_add, uniformExpect_const_mul,
    uniformExpect_const (by omega), expect_numRuns hm hn,
    expect_card_altSubsegments3 hm hn_pos]
  field_simp
  ring

/-! ### 4. Doob Martingale and Theorem 2.9 (Azuma's Inequality) -/

/-- **Theorem 2.9 (Azuma's inequality, upper tail)**: let $Z_0, Z_1, \dots,
Z_n$ be a martingale on a probability space $(\Omega, \mathcal{F}, \mu)$ such that
$|Z_i - Z_{i-1}| \le c_{i-1}$ $\mu$-a.e. for each $1 \le i \le n$. Then for every $\lambda > 0$,
$$\Pr(Z_n - Z_0 \ge \lambda) \le
  \exp\!\left(\frac{-\lambda^2}{2\sum_{k=0}^{n-1} c_k^2}\right).$$ -/
theorem azuma_inequality_ge {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Martingale Z ℱ μ) {c : ℕ → ℝ≥0} (n : ℕ)
    (hbound : ∀ k < n, ∀ᵐ ω ∂μ, |Z (k + 1) ω - Z k ω| ≤ (c k : ℝ))
    {lam : ℝ} (hlam : 0 < lam) :
    μ.real {ω | lam ≤ Z n ω - Z 0 ω} ≤
      Real.exp (-lam ^ 2 / (2 * ∑ k ∈ Finset.range n, (c k : ℝ) ^ 2)) :=
  hZ.supermartingale.measureReal_sub_ge_le_exp n hbound hlam.le

/-- **Theorem 2.9 (Azuma's inequality, lower tail)**: let $Z_0, Z_1, \dots,
Z_n$ be a martingale on a probability space $(\Omega, \mathcal{F}, \mu)$ such that
$|Z_i - Z_{i-1}| \le c_{i-1}$ $\mu$-a.e. for each $1 \le i \le n$. Then for every $\lambda > 0$,
$$\Pr(Z_n - Z_0 \le -\lambda) \le
  \exp\!\left(\frac{-\lambda^2}{2\sum_{k=0}^{n-1} c_k^2}\right).$$ -/
theorem azuma_inequality_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Martingale Z ℱ μ) {c : ℕ → ℝ≥0} (n : ℕ)
    (hbound : ∀ k < n, ∀ᵐ ω ∂μ, |Z (k + 1) ω - Z k ω| ≤ (c k : ℝ))
    {lam : ℝ} (hlam : 0 < lam) :
    μ.real {ω | Z n ω - Z 0 ω ≤ -lam} ≤
      Real.exp (-lam ^ 2 / (2 * ∑ k ∈ Finset.range n, (c k : ℝ) ^ 2)) :=
  hZ.submartingale.measureReal_sub_le_neg_le_exp n hbound hlam.le

/-- The uniform probability measure on `Word m n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def uniformWordMeasure (m n : ℕ) : Measure (Word m n) :=
  (((m : ℝ≥0∞) ^ n)⁻¹) • (Measure.count : Measure (Word m n))

/-- Definitional unfolding of `uniformWordMeasure`. -/
theorem uniformWordMeasure_def (m n : ℕ) :
    uniformWordMeasure m n =
      (((m : ℝ≥0∞) ^ n)⁻¹) • (Measure.count : Measure (Word m n)) :=
  rfl

instance instIsProbabilityMeasureUniformWordMeasure {m n : ℕ} [NeZero m] :
    IsProbabilityMeasure (uniformWordMeasure m n) := by
  have hm : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hpow0 : (m : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero n hm
  have hpow_top : (m : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)
  constructor
  rw [uniformWordMeasure, smul_apply, smul_eq_mul, ← Finset.coe_univ,
    Measure.count_apply_finset, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
    ENNReal.inv_mul_cancel hpow0 hpow_top]

/-- Under `uniformWordMeasure m n`, the real measure of any event `S : Set (Word m n)` equals
$\#\{\boldsymbol{x} \in \mathbb{Z}_m^n \mid \boldsymbol{x} \in S\} / m^n$. -/
theorem uniformWordMeasure_real_apply {m n : ℕ} (S : Set (Word m n)) [DecidablePred (· ∈ S)] :
    (uniformWordMeasure m n).real S =
      (((Finset.univ : Finset (Word m n)).filter (· ∈ S)).card : ℝ) / ((m : ℝ) ^ n) := by
  have hS : S = ((Finset.univ : Finset (Word m n)).filter (· ∈ S) : Set (Word m n)) := by
    ext x
    simp
  rw [Measure.real, uniformWordMeasure, smul_apply, smul_eq_mul]
  conv_lhs => rw [hS]
  rw [Measure.count_apply_finset, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_inv_mul]

/-- The prefix filtration $\mathcal{F}_i = \sigma(X_1, \dots, X_{\min(i, n)})$ on `Word m n`. -/
@[expose, nolint defsWithUnderscore]
def wordPrefixFiltration (m n : ℕ) :
    Filtration ℕ (by infer_instance : MeasurableSpace (Word m n)) where
  seq i := MeasurableSpace.comap
    (fun x : Word m n ↦ prefixWord x (min i n) (min_le_right i n)) inferInstance
  mono' i j hij := by
    rintro s ⟨t, ht, rfl⟩
    have hij' : min i n ≤ min j n := by omega
    refine ⟨(fun u : Word m (min j n) ↦ prefixWord u (min i n) hij') ⁻¹' t,
      MeasurableSet.of_discrete, ?_⟩
    ext x
    simp only [Set.mem_preimage]
    have hcomp :
        prefixWord (prefixWord x (min j n) (min_le_right j n)) (min i n) hij' =
          prefixWord x (min i n) (min_le_right i n) := by
      funext k
      rfl
    rw [hcomp]
  le' i := by
    rintro s ⟨t, _, rfl⟩
    exact MeasurableSet.of_discrete

/-- The Doob martingale process $Z_i(\boldsymbol{x}) =
\mathbb{E}_{\boldsymbol{y} \in \mathbb{Z}_m^n}[g(\boldsymbol{y}) \mid
  \boldsymbol{y}_{[1, \min(i, n)]} = \boldsymbol{x}_{[1, \min(i, n)]}]$
associated with a function `g : Word m n → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def wordDoobMartingale {m n : ℕ} (g : Word m n → ℝ) (i : ℕ) (x : Word m n) : ℝ :=
  let i' := min i n
  (∑ y ∈ (Finset.univ : Finset (Word m n)).filter
    (fun y ↦ prefixWord y i' (min_le_right i n) = prefixWord x i' (min_le_right i n)), g y) /
    ((m : ℝ) ^ (n - i'))

/-- Definitional unfolding of `wordDoobMartingale`. -/
theorem wordDoobMartingale_def {m n : ℕ} (g : Word m n → ℝ) (i : ℕ) (x : Word m n) :
    wordDoobMartingale g i x =
      (∑ y ∈ (Finset.univ : Finset (Word m n)).filter
        (fun y ↦ prefixWord y (min i n) (min_le_right i n) =
          prefixWord x (min i n) (min_le_right i n)), g y) /
        ((m : ℝ) ^ (n - min i n)) :=
  rfl

/-- At step $i = 0$, $Z_0(\boldsymbol{x}) = \mathbb{E}[g(\boldsymbol{y})]$. -/
@[simp, grind =]
theorem wordDoobMartingale_zero {m n : ℕ} (g : Word m n → ℝ) (x : Word m n) :
    wordDoobMartingale g 0 x = uniformExpect g := by
  have hfilter :
      (Finset.univ : Finset (Word m n)).filter
        (fun y ↦ prefixWord y (min 0 n) (min_le_right 0 n) =
          prefixWord x (min 0 n) (min_le_right 0 n)) = Finset.univ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    funext k
    exact Fin.elim0 k
  dsimp [wordDoobMartingale, uniformExpect]
  rw [hfilter, Nat.zero_min, Nat.sub_zero]

/-- At step $i = n$, $Z_n(\boldsymbol{x}) = g(\boldsymbol{x})$. -/
@[simp, grind =]
theorem wordDoobMartingale_self {m n : ℕ} (g : Word m n → ℝ) (x : Word m n) :
    wordDoobMartingale g n x = g x := by
  have hfilter :
      (Finset.univ : Finset (Word m n)).filter
        (fun y ↦ prefixWord y (min n n) (min_le_right n n) =
          prefixWord x (min n n) (min_le_right n n)) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun k ↦ congrFun h ⟨k.1, by simp [k.2]⟩, fun h ↦ by rw [h]⟩
  dsimp [wordDoobMartingale]
  rw [hfilter, min_self, Nat.sub_self, pow_zero, div_one, Finset.sum_singleton]

/-- For $i \le n$, $Z_i(\boldsymbol{x})$ equals the uniform expectation over suffixes
$\boldsymbol{v} \in \mathbb{Z}_m^{n-i}$ of
$g(\mathrm{joinPrefixSuffix}\,hi\,\boldsymbol{x}_{[1,i]}\,\boldsymbol{v})$. -/
theorem wordDoobMartingale_eq_uniformExpect_suffix {m n : ℕ} (g : Word m n → ℝ) {i : ℕ}
    (hi : i ≤ n) (x : Word m n) :
    wordDoobMartingale g i x =
      uniformExpect (fun v : Word m (n - i) ↦
        g (joinPrefixSuffix hi (prefixWord x i hi) v)) := by
  have hfilter :
      (Finset.univ : Finset (Word m n)).filter
        (fun y ↦ prefixWord y (min i n) (min_le_right i n) =
          prefixWord x (min i n) (min_le_right i n)) =
      (Finset.univ : Finset (Word m n)).filter
        (fun y ↦ prefixWord y i hi = prefixWord x i hi) := by
    refine Finset.filter_congr fun y _ ↦ ?_
    constructor
    · intro h
      funext k
      exact congrFun h ⟨k.1, Nat.lt_min.mpr ⟨k.2, lt_of_lt_of_le k.2 hi⟩⟩
    · intro h
      funext k
      exact congrFun h ⟨k.1, (Nat.lt_min.mp k.2).1⟩
  dsimp [wordDoobMartingale, uniformExpect]
  rw [hfilter, Nat.min_eq_left hi, sum_filter_prefixWord_eq hi (prefixWord x i hi) g]

/-- The Doob martingale process `wordDoobMartingale g` is a `MeasureTheory.Martingale` with respect
to `wordPrefixFiltration m n` and `uniformWordMeasure m n`. -/
theorem martingale_wordDoobMartingale {m n : ℕ} [NeZero m] (g : Word m n → ℝ) :
    Martingale (wordDoobMartingale g) (wordPrefixFiltration m n) (uniformWordMeasure m n) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hadp : StronglyAdapted (wordPrefixFiltration m n) (wordDoobMartingale g) := by
    intro i
    let i' := min i n
    let U : Word m i' → ℝ := fun u ↦
      (∑ y ∈ (Finset.univ : Finset (Word m n)).filter
        (fun y ↦ prefixWord y i' (min_le_right i n) = u), g y) / ((m : ℝ) ^ (n - i'))
    have hcomp :
        wordDoobMartingale g i =
          U ∘ (fun x : Word m n ↦ prefixWord x i' (min_le_right i n)) := rfl
    rw [hcomp]
    have hU : StronglyMeasurable U := StronglyMeasurable.of_discrete
    have hproj :
        @Measurable (Word m n) (Word m i') ((wordPrefixFiltration m n) i) inferInstance
          (fun x : Word m n ↦ prefixWord x i' (min_le_right i n)) :=
      fun _ ht ↦ ⟨_, ht, rfl⟩
    exact hU.comp_measurable hproj
  have hint : ∀ i, Integrable (wordDoobMartingale g i) (uniformWordMeasure m n) :=
    fun _ ↦ Integrable.of_finite
  have hsetInt :
      ∀ (i : ℕ) (s : Set (Word m n)),
        MeasurableSet[(wordPrefixFiltration m n) i] s →
        ∫ ω in s, wordDoobMartingale g i ω ∂(uniformWordMeasure m n) =
          ∫ ω in s, g ω ∂(uniformWordMeasure m n) := by
    rintro i s ⟨t, _, rfl⟩
    classical
    let i' := min i n
    have hi' : i' ≤ n := min_le_right i n
    have hint_eq : ∀ f : Word m n → ℝ,
        ∫ ω in (fun x : Word m n ↦ prefixWord x i' hi') ⁻¹' t, f ω ∂(uniformWordMeasure m n) =
          (((m : ℝ) ^ n)⁻¹) *
            ∑ x ∈ (Finset.univ : Finset (Word m n)).filter
              (fun x ↦ prefixWord x i' hi' ∈ t), f x := by
      intro f
      rw [uniformWordMeasure, Measure.restrict_smul, integral_smul_measure, smul_eq_mul]
      congr 1
      · simp [ENNReal.toReal_inv, ENNReal.toReal_pow]
      · have hpre :
            (fun x : Word m n ↦ prefixWord x i' hi') ⁻¹' t =
              ((Finset.univ : Finset (Word m n)).filter
                (fun x ↦ prefixWord x i' hi' ∈ t) : Set (Word m n)) := by
          ext x; simp
        rw [hpre, setIntegral_finset _ Integrable.of_finite]
        simp
    rw [hint_eq (wordDoobMartingale g i), hint_eq g]
    congr 1
    have hbiUnion :
        (Finset.univ : Finset (Word m n)).filter (fun x ↦ prefixWord x i' hi' ∈ t) =
          ((Finset.univ : Finset (Word m i')).filter (· ∈ t)).biUnion (fun u ↦
            (Finset.univ : Finset (Word m n)).filter (fun x ↦ prefixWord x i' hi' = u)) := by
      ext x
      simp
    have hdisj :
        (((Finset.univ : Finset (Word m i')).filter (· ∈ t)) : Set (Word m i')).PairwiseDisjoint
          (fun u ↦ (Finset.univ : Finset (Word m n)).filter
            (fun x ↦ prefixWord x i' hi' = u)) := by
      intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hne (hx1.symm.trans hx2)
    rw [hbiUnion, Finset.sum_biUnion hdisj, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hconst :
        ∀ x ∈ (Finset.univ : Finset (Word m n)).filter (fun x ↦ prefixWord x i' hi' = u),
          wordDoobMartingale g i x =
            (∑ y ∈ (Finset.univ : Finset (Word m n)).filter
              (fun y ↦ prefixWord y i' hi' = u), g y) / ((m : ℝ) ^ (n - i')) := by
      intro x hx
      have hxu : prefixWord x i' hi' = u := (Finset.mem_filter.mp hx).2
      dsimp [wordDoobMartingale]
      rw [hxu]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_fiber :
        ((Finset.univ : Finset (Word m n)).filter (fun x ↦ prefixWord x i' hi' = u)).card =
          m ^ (n - i') := by
      have h1 := sum_filter_prefixWord_eq hi' u (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Fintype.card_fin] at h1
      exact h1
    rw [hcard_fiber, Nat.cast_pow,
      mul_div_cancel₀ _ (pow_ne_zero (n - i') hm_ne)]
  refine martingale_of_setIntegral_eq_succ hadp hint fun i s hs ↦ ?_
  rw [hsetInt i s hs,
    hsetInt (i + 1) s ((wordPrefixFiltration m n).mono (Nat.le_succ i) s hs)]

/-- **Doob martingale Azuma upper-tail bound on $\mathbb{Z}_m^n$**: if the Doob martingale
increments of `g : Word m n → ℝ` satisfy $|Z_{k+1}(\boldsymbol{x}) - Z_k(\boldsymbol{x})| \le c_k$
for all $0 \le k < n$ and $\boldsymbol{x} \in \mathbb{Z}_m^n$, then for every $\lambda > 0$,
$$\frac{\#\{\boldsymbol{x} \in \mathbb{Z}_m^n \mid
  g(\boldsymbol{x}) - \mathbb{E}[g] \ge \lambda\}}{m^n}
 \le \exp\!\left(\frac{-\lambda^2}{2\sum_{k=0}^{n-1} c_k^2}\right).$$ -/
theorem wordDoobMartingale_tail_ge {m n : ℕ} [NeZero m] (g : Word m n → ℝ)
    {c : ℕ → ℝ≥0}
    (hbound : ∀ k < n, ∀ x : Word m n,
      |wordDoobMartingale g (k + 1) x - wordDoobMartingale g k x| ≤ (c k : ℝ))
    {lam : ℝ} (hlam : 0 < lam) :
    (((Finset.univ : Finset (Word m n)).filter
      (fun x ↦ lam ≤ g x - uniformExpect g)).card : ℝ) / ((m : ℝ) ^ n) ≤
      Real.exp (-lam ^ 2 / (2 * ∑ k ∈ Finset.range n, (c k : ℝ) ^ 2)) := by
  have hM := martingale_wordDoobMartingale (m := m) (n := n) g
  have hazuma := azuma_inequality_ge hM n
    (fun k hk ↦ Filter.Eventually.of_forall (hbound k hk)) hlam
  rw [uniformWordMeasure_real_apply] at hazuma
  simpa only [Set.mem_ofPred_eq, wordDoobMartingale_self, wordDoobMartingale_zero] using hazuma

/-- **Doob martingale Azuma lower-tail bound on $\mathbb{Z}_m^n$**: if the Doob martingale
increments of `g : Word m n → ℝ` satisfy $|Z_{k+1}(\boldsymbol{x}) - Z_k(\boldsymbol{x})| \le c_k$
for all $0 \le k < n$ and $\boldsymbol{x} \in \mathbb{Z}_m^n$, then for every $\lambda > 0$,
$$\frac{\#\{\boldsymbol{x} \in \mathbb{Z}_m^n \mid
  g(\boldsymbol{x}) - \mathbb{E}[g] \le -\lambda\}}{m^n}
 \le \exp\!\left(\frac{-\lambda^2}{2\sum_{k=0}^{n-1} c_k^2}\right).$$ -/
theorem wordDoobMartingale_tail_le {m n : ℕ} [NeZero m] (g : Word m n → ℝ)
    {c : ℕ → ℝ≥0}
    (hbound : ∀ k < n, ∀ x : Word m n,
      |wordDoobMartingale g (k + 1) x - wordDoobMartingale g k x| ≤ (c k : ℝ))
    {lam : ℝ} (hlam : 0 < lam) :
    (((Finset.univ : Finset (Word m n)).filter
      (fun x ↦ g x - uniformExpect g ≤ -lam)).card : ℝ) / ((m : ℝ) ^ n) ≤
      Real.exp (-lam ^ 2 / (2 * ∑ k ∈ Finset.range n, (c k : ℝ) ^ 2)) := by
  have hM := martingale_wordDoobMartingale (m := m) (n := n) g
  have hazuma := azuma_inequality_le hM n
    (fun k hk ↦ Filter.Eventually.of_forall (hbound k hk)) hlam
  rw [uniformWordMeasure_real_apply] at hazuma
  simpa only [Set.mem_ofPred_eq, wordDoobMartingale_self, wordDoobMartingale_zero] using hazuma

end Papers.arxiv_2204_02201
