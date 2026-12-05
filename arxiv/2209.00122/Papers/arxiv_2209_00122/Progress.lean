module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Ferreira, Gerco van Heerdt, Alexandra
   Silva, "Tree-Based Adaptive Model Learning", arXiv:2209.00122,
   https://arxiv.org/abs/2209.00122, DOI: https://doi.org/10.1007/978-3-031-15629-8_10. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.DFA
public import Papers.arxiv_2209_00122.Algorithms

import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Progress Metric for Streams of Target and Hypothesis Automata

This module formalizes Definition 1 (`main.tex:402-407`) of Ferreira, van Heerdt, and Silva,
*Tree-Based Adaptive Model Learning* (`arXiv:2209.00122`, Section 4): the geometrically weighted
progress stream $(p_i)_{i \in \mathbb{N}}$ measuring language agreement between target and
hypothesis automata.

## Main definitions

* `wordWeight`: the geometric word weight $(1 - \alpha) \cdot (\alpha / |A|)^{|u|}$.
* `languageProgress`: total weight of words on which two languages agree.
* `automatonProgress`: progress between a target DFA `t` and hypothesis DFA `h`.
* `progressStream`: the progress stream $(p_i)_{i \in \mathbb{N}}$ of Definition 1
  (`main.tex:402-407`).

## Main results

* `hasSum_wordWeight`: for a nonempty finite alphabet `A` and `0 ≤ α < 1`, the word weights sum
  to `1`.
* `progressStream_mem_Icc`: for `α ∈ [0, 1]` and a nonempty finite alphabet `A`, every entry
  `p_i` lies in `[0, 1]` (`main.tex:403`).
* `automatonProgress_eq_one_iff`: for `α ∈ (0, 1)`, `automatonProgress α t h = 1` iff
  `t.accepts = h.accepts`.
* `languageProgress_ge_of_agree_lt`: agreement on all words of length `< n` implies
  `1 - α ^ n ≤ languageProgress α L₁ L₂`.
* `progressStream_learnStream_eq_one`: hypotheses learned by `learnStream` achieve progress `1`
  at every step for `α ∈ (0, 1)`.
-/

public section

namespace Papers.arxiv_2209_00122

universe u

section ProgressDefinitions

/-- Geometric word weight $(1 - \alpha) \cdot (\alpha / |A|)^{|u|}$ appearing in Definition 1
(`main.tex:405`). -/
@[expose]
noncomputable def wordWeight (α : ℝ) (A : Type u) [Fintype A] (u : List A) : ℝ :=
  (1 - α) * (α / (Fintype.card A : ℝ)) ^ u.length

/-- Weighted language agreement between `L₁` and `L₂` over finite alphabet `A`
(Definition 1, `main.tex:402-407`). -/
@[expose]
noncomputable def languageProgress {A : Type u} [Fintype A] (α : ℝ)
    (L₁ L₂ : Language A) : ℝ :=
  ∑' u : List A, Set.indicator { u | u ∈ L₁ ↔ u ∈ L₂ } (wordWeight α A) u

/-- Progress between a single target DFA `t` and hypothesis DFA `h`. -/
@[expose]
noncomputable def automatonProgress {A : Type u} [Fintype A] {σ₁ σ₂ : Type*}
    (α : ℝ) (t : DFA A σ₁) (h : DFA A σ₂) : ℝ :=
  languageProgress α t.accepts h.accepts

/-- Progress stream $(p_i)_{i \in \mathbb{N}}$ of a stream of target DFAs `(t i)` and hypothesis
DFAs `(h i)` (Definition 1, `main.tex:402-407`). -/
@[expose]
noncomputable def progressStream {A : Type u} [Fintype A] {σ₁ σ₂ : ℕ → Type*}
    (α : ℝ) (t : ∀ i, DFA A (σ₁ i)) (h : ∀ i, DFA A (σ₂ i)) (i : ℕ) : ℝ :=
  automatonProgress α (t i) (h i)

end ProgressDefinitions

section ProgressProperties

variable {A : Type u} [Fintype A]

private def listEquivSigma (A : Type u) : List A ≃ Σ n : ℕ, Fin n → A where
  toFun u := ⟨u.length, fun i => u.get i⟩
  invFun p := List.ofFn p.2
  left_inv u := List.ofFn_get u
  right_inv := by
    rintro ⟨n, f⟩
    dsimp only
    have hlen : (List.ofFn f).length = n := List.length_ofFn
    refine Sigma.ext hlen ?_
    refine Function.hfunext (congrArg Fin hlen) fun i j hij => ?_
    have hval : i.val = j.val := (Fin.heq_ext_iff hlen).mp hij
    have hget : (List.ofFn f).get i = f j := by
      rw [List.get_ofFn]
      exact congrArg f (Fin.ext hval)
    exact heq_of_eq hget

/-- `wordWeight` is nonnegative whenever `α ∈ [0, 1]`. -/
theorem wordWeight_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (u : List A) :
    0 ≤ wordWeight α A u := by
  unfold wordWeight
  apply mul_nonneg (sub_nonneg.mpr h1)
  exact pow_nonneg (div_nonneg h0 (Nat.cast_nonneg _)) _

/-- `wordWeight` is strictly positive whenever `A` is nonempty and `α ∈ (0, 1)`. -/
theorem wordWeight_pos [Nonempty A] {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (u : List A) :
    0 < wordWeight α A u := by
  unfold wordWeight
  apply mul_pos (sub_pos.mpr h1)
  have hcard : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact pow_pos (div_pos h0 hcard) _

/-- At `α = 1`, every word weight vanishes. -/
@[simp]
theorem wordWeight_one (u : List A) : wordWeight 1 A u = 0 := by
  simp [wordWeight]

/-- For a fixed length `n`, the sum of `wordWeight α A` over all `|A|^n` words of length `n` equals
`(1 - α) * α ^ n`. -/
theorem sum_wordWeight_length [Nonempty A] (α : ℝ) (n : ℕ) :
    ∑ f : Fin n → A, wordWeight α A (List.ofFn f) = (1 - α) * α ^ n := by
  have hcard_ne : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [wordWeight, List.length_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  rw [div_pow]
  have hpow_ne : (Fintype.card A : ℝ) ^ n ≠ 0 := pow_ne_zero n hcard_ne
  calc
    (Fintype.card A : ℝ) ^ n * ((1 - α) * (α ^ n / (Fintype.card A : ℝ) ^ n))
        = (1 - α) * ((Fintype.card A : ℝ) ^ n * (α ^ n / (Fintype.card A : ℝ) ^ n)) := by ring
    _ = (1 - α) * α ^ n := by rw [mul_div_cancel₀ _ hpow_ne]

/-- For a nonempty finite alphabet `A` and `0 ≤ α < 1`, the geometric word weights sum to `1`. -/
theorem hasSum_wordWeight [Nonempty A] {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    HasSum (wordWeight α A) 1 := by
  rw [← (listEquivSigma A).symm.hasSum_iff]
  have hgeom : HasSum (fun n : ℕ => (1 - α) * α ^ n) 1 := by
    have hg := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - α)
    have hne : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt h1)
    simpa [mul_inv_cancel₀ hne] using hg
  let g : (Σ n : ℕ, Fin n → A) → ℝ := fun p => wordWeight α A (List.ofFn p.2)
  have hfib : ∀ n : ℕ, Summable (fun f : Fin n → A => g ⟨n, f⟩) :=
    fun _ => (hasSum_fintype _).summable
  have htsum_fib :
      ∀ n : ℕ, (∑' f : Fin n → A, wordWeight α A (List.ofFn f)) = (1 - α) * α ^ n := fun n => by
    rw [tsum_fintype]
    exact sum_wordWeight_length α n
  have hsum : Summable g := by
    rw [summable_sigma_of_nonneg (fun p => wordWeight_nonneg h0 (le_of_lt h1) _)]
    refine ⟨hfib, ?_⟩
    simp only [htsum_fib]
    exact hgeom.summable
  have hval : (∑' p, g p) = 1 := by
    rw [hsum.tsum_sigma]
    simp only [g, htsum_fib]
    exact hgeom.tsum_eq
  have hhas : HasSum g 1 := hval ▸ hsum.hasSum
  exact hhas

/-- The family `wordWeight α A` is summable for all `α ∈ [0, 1]`. -/
theorem summable_wordWeight [Nonempty A] {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    Summable (wordWeight α A) := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · have hz : wordWeight 1 A = fun _ => 0 := funext wordWeight_one
    rw [hz]
    exact summable_zero
  · exact (hasSum_wordWeight h0 hlt).summable

/-- The total weight of all words over a nonempty finite alphabet `A` is `1` for `0 ≤ α < 1`. -/
theorem tsum_wordWeight [Nonempty A] {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    ∑' u : List A, wordWeight α A u = 1 :=
  (hasSum_wordWeight h0 h1).tsum_eq

/-- The summand of `languageProgress` is summable for all `α ∈ [0, 1]`. -/
theorem summable_languageProgress [Nonempty A] {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (L₁ L₂ : Language A) :
    Summable (Set.indicator { u : List A | u ∈ L₁ ↔ u ∈ L₂ } (wordWeight α A)) := by
  refine Summable.of_nonneg_of_le (fun u => ?_) (fun u => ?_) (summable_wordWeight h0 h1)
  · exact Set.indicator_nonneg (fun v _ => wordWeight_nonneg h0 h1 v) u
  · exact Set.indicator_le_self' (fun v _ => wordWeight_nonneg h0 h1 v) u

/-- `languageProgress α L₁ L₂` always lies in `[0, 1]` for `α ∈ [0, 1]` and nonempty finite `A`. -/
theorem languageProgress_mem_Icc [Nonempty A] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (L₁ L₂ : Language A) : languageProgress α L₁ L₂ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hα
  unfold languageProgress
  constructor
  · exact tsum_nonneg fun u => Set.indicator_nonneg (fun v _ => wordWeight_nonneg h0 h1 v) u
  · rcases eq_or_lt_of_le h1 with rfl | hlt
    · have hz : Set.indicator { u : List A | u ∈ L₁ ↔ u ∈ L₂ } (wordWeight 1 A) = fun _ => 0 := by
        ext u
        simp [Set.indicator]
      rw [hz, tsum_zero]
      exact zero_le_one
    · calc
        (∑' u : List A, Set.indicator { u | u ∈ L₁ ↔ u ∈ L₂ } (wordWeight α A) u)
            ≤ ∑' u : List A, wordWeight α A u := by
              refine (summable_languageProgress h0 h1 L₁ L₂).tsum_le_tsum (fun u => ?_)
                (summable_wordWeight h0 h1)
              exact Set.indicator_le_self' (fun v _ => wordWeight_nonneg h0 h1 v) u
        _ = 1 := tsum_wordWeight h0 hlt

/-- Every entry `p_i` of the progress stream lies in `[0, 1]` (Definition 1, `main.tex:403`). -/
theorem progressStream_mem_Icc [Nonempty A] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {σ₁ σ₂ : ℕ → Type*} (t : ∀ i, DFA A (σ₁ i)) (h : ∀ i, DFA A (σ₂ i)) (i : ℕ) :
    progressStream α t h i ∈ Set.Icc (0 : ℝ) 1 :=
  languageProgress_mem_Icc hα (t i).accepts (h i).accepts

/-- Progress is symmetric in its two languages. -/
theorem languageProgress_symm (α : ℝ) (L₁ L₂ : Language A) :
    languageProgress α L₁ L₂ = languageProgress α L₂ L₁ := by
  unfold languageProgress
  have hset : { u : List A | u ∈ L₁ ↔ u ∈ L₂ } = { u : List A | u ∈ L₂ ↔ u ∈ L₁ } := by
    ext u
    exact Iff.comm
  rw [hset]

/-- Progress of a language with itself equals `1` for `0 ≤ α < 1`. -/
theorem languageProgress_self [Nonempty A] {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (L : Language A) : languageProgress α L L = 1 := by
  unfold languageProgress
  have hset : { u : List A | u ∈ L ↔ u ∈ L } = Set.univ := by
    ext u
    simp
  rw [hset]
  simp only [Set.indicator_univ]
  exact tsum_wordWeight h0 h1

/-- At the boundary `α = 1`, `languageProgress 1 L₁ L₂ = 0`. -/
@[simp]
theorem languageProgress_at_one (L₁ L₂ : Language A) :
    languageProgress 1 L₁ L₂ = 0 := by
  unfold languageProgress
  have hz : Set.indicator { u : List A | u ∈ L₁ ↔ u ∈ L₂ } (wordWeight 1 A) = fun _ => 0 := by
    ext u
    simp [Set.indicator]
  rw [hz, tsum_zero]

/-- At `α = 0`, `languageProgress 0 L₁ L₂` equals `1` when `L₁` and `L₂` agree on `[]`. -/
theorem languageProgress_at_zero_of_iff {L₁ L₂ : Language A} (h : [] ∈ L₁ ↔ [] ∈ L₂) :
    languageProgress 0 L₁ L₂ = 1 := by
  unfold languageProgress
  rw [tsum_eq_single ([] : List A)]
  · have hm : ([] : List A) ∈ { u : List A | u ∈ L₁ ↔ u ∈ L₂ } := h
    simp [Set.indicator_of_mem hm, wordWeight]
  · intro u hu
    have hlen : u.length ≠ 0 := fun h0 => hu (List.eq_nil_of_length_eq_zero h0)
    have hw : wordWeight 0 A u = 0 := by simp [wordWeight, zero_pow hlen]
    by_cases hm : u ∈ { v : List A | v ∈ L₁ ↔ v ∈ L₂ }
    · simp [Set.indicator_of_mem hm, hw]
    · exact Set.indicator_of_notMem hm _

/-- At `α = 0`, `languageProgress 0 L₁ L₂` equals `0` when `L₁` and `L₂` disagree on `[]`. -/
theorem languageProgress_at_zero_of_not_iff {L₁ L₂ : Language A} (h : ¬([] ∈ L₁ ↔ [] ∈ L₂)) :
    languageProgress 0 L₁ L₂ = 0 := by
  unfold languageProgress
  rw [tsum_eq_single ([] : List A)]
  · exact Set.indicator_of_notMem h _
  · intro u hu
    have hlen : u.length ≠ 0 := fun h0 => hu (List.eq_nil_of_length_eq_zero h0)
    have hw : wordWeight 0 A u = 0 := by simp [wordWeight, zero_pow hlen]
    by_cases hm : u ∈ { v : List A | v ∈ L₁ ↔ v ∈ L₂ }
    · simp [Set.indicator_of_mem hm, hw]
    · exact Set.indicator_of_notMem hm _

/-- For `α ∈ (0, 1)` and nonempty finite `A`, `languageProgress α L₁ L₂ = 1` iff `L₁ = L₂`. -/
theorem languageProgress_eq_one_iff [Nonempty A] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (L₁ L₂ : Language A) : languageProgress α L₁ L₂ = 1 ↔ L₁ = L₂ := by
  obtain ⟨h0, h1⟩ := hα
  let s : Set (List A) := { u | u ∈ L₁ ↔ u ∈ L₂ }
  constructor
  · intro heq
    have hsum1 := summable_languageProgress (A := A) (le_of_lt h0) (le_of_lt h1) L₁ L₂
    have hsum2 := summable_wordWeight (A := A) (le_of_lt h0) (le_of_lt h1)
    have hdiff_sum : Summable (fun u : List A => wordWeight α A u - s.indicator (wordWeight α A) u)
      := hsum2.sub hsum1
    have hdiff_zero :
        (∑' u : List A, (wordWeight α A u - s.indicator (wordWeight α A) u)) = 0 := by
      rw [hsum2.tsum_sub hsum1, tsum_wordWeight (le_of_lt h0) h1]
      unfold languageProgress at heq
      linarith
    have hnonneg : ∀ u : List A, 0 ≤ wordWeight α A u - s.indicator (wordWeight α A) u := fun u =>
      sub_nonneg.mpr (Set.indicator_le_self'
        (fun v _ => wordWeight_nonneg (le_of_lt h0) (le_of_lt h1) v) u)
    have hall : ∀ u : List A, wordWeight α A u - s.indicator (wordWeight α A) u = 0 := fun u =>
      le_antisymm ((hdiff_sum.le_tsum u (fun v _ => hnonneg v)).trans (le_of_eq hdiff_zero))
        (hnonneg u)
    ext u
    have hu := hall u
    by_contra hne
    have hnot : u ∉ s := hne
    rw [Set.indicator_of_notMem hnot, sub_zero] at hu
    exact (ne_of_gt (wordWeight_pos h0 h1 u)) hu
  · rintro rfl
    exact languageProgress_self (le_of_lt h0) h1 L₁

/-- For `α ∈ (0, 1)` and nonempty finite `A`, `automatonProgress α t h = 1` iff `t` and `h` accept
the same language. -/
theorem automatonProgress_eq_one_iff [Nonempty A] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {σ₁ σ₂ : Type*} (t : DFA A σ₁) (h : DFA A σ₂) :
    automatonProgress α t h = 1 ↔ t.accepts = h.accepts :=
  languageProgress_eq_one_iff hα t.accepts h.accepts

/-- For `α ∈ (0, 1)` and nonempty finite `A`, `languageProgress α L₁ L₂ = 0` iff `L₁ = L₂ᶜ`. -/
theorem languageProgress_eq_zero_iff [Nonempty A] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (L₁ L₂ : Language A) : languageProgress α L₁ L₂ = 0 ↔ L₁ = L₂ᶜ := by
  obtain ⟨h0, h1⟩ := hα
  let s : Set (List A) := { u | u ∈ L₁ ↔ u ∈ L₂ }
  have hsum := summable_languageProgress (A := A) (le_of_lt h0) (le_of_lt h1) L₁ L₂
  have hnonneg : ∀ u : List A, 0 ≤ s.indicator (wordWeight α A) u :=
    fun u => Set.indicator_nonneg (fun v _ => wordWeight_nonneg (le_of_lt h0) (le_of_lt h1) v) u
  unfold languageProgress
  constructor
  · intro hzero
    have hall : ∀ u : List A, s.indicator (wordWeight α A) u = 0 := fun u =>
      le_antisymm ((hsum.le_tsum u (fun v _ => hnonneg v)).trans (le_of_eq hzero)) (hnonneg u)
    ext u
    have hu := hall u
    change u ∈ L₁ ↔ u ∉ L₂
    by_cases h2 : u ∈ L₂
    · simp only [h2, not_true_eq_false, iff_false]
      intro h1u
      have hm : u ∈ s := ⟨fun _ => h2, fun _ => h1u⟩
      rw [Set.indicator_of_mem hm] at hu
      exact (ne_of_gt (wordWeight_pos h0 h1 u)) hu
    · simp only [h2, not_false_eq_true, iff_true]
      by_contra h1u
      have hm : u ∈ s := ⟨fun h => False.elim (h1u h), fun h => False.elim (h2 h)⟩
      rw [Set.indicator_of_mem hm] at hu
      exact (ne_of_gt (wordWeight_pos h0 h1 u)) hu
  · intro hEq
    have hall : ∀ u : List A, s.indicator (wordWeight α A) u = 0 := by
      intro u
      have hu : u ∈ L₁ ↔ u ∉ L₂ := by
        rw [hEq]
        rfl
      have hnot : u ∉ s := fun h => iff_not_self (h.symm.trans hu)
      exact Set.indicator_of_notMem hnot _
    simp only [s] at hall
    simp only [hall, tsum_zero]

/-- If `L₁` and `L₂` agree on all words of length `< n`, then their progress is at least
`1 - α ^ n`. -/
theorem languageProgress_ge_of_agree_lt [Nonempty A] {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    {L₁ L₂ : Language A} {n : ℕ} (hagree : ∀ u : List A, u.length < n → (u ∈ L₁ ↔ u ∈ L₂)) :
    1 - α ^ n ≤ languageProgress α L₁ L₂ := by
  let s : Set (List A) := { u | u ∈ L₁ ↔ u ∈ L₂ }
  let S : Finset (Σ k : ℕ, Fin k → A) :=
    (Finset.range n).sigma (fun k => (Finset.univ : Finset (Fin k → A)))
  have hsum_S :
      ∑ p ∈ S, wordWeight α A (List.ofFn p.2) = 1 - α ^ n := by
    rw [Finset.sum_sigma]
    simp only [sum_wordWeight_length, ← Finset.mul_sum]
    have hgeom := geom_sum_mul_neg α n
    linarith
  have hsum_le :
      ∑ p ∈ S, wordWeight α A (List.ofFn p.2) ≤
        ∑' p : Σ k : ℕ, Fin k → A, s.indicator (wordWeight α A) (List.ofFn p.2) := by
    have hs : Summable (fun p : Σ k : ℕ, Fin k → A =>
        s.indicator (wordWeight α A) (List.ofFn p.2)) := by
      have hsub := summable_languageProgress h0 (le_of_lt h1) L₁ L₂
      exact (listEquivSigma A).symm.summable_iff.mpr hsub
    have hle1 :
        ∑ p ∈ S, wordWeight α A (List.ofFn p.2) =
          ∑ p ∈ S, s.indicator (wordWeight α A) (List.ofFn p.2) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hk : p.1 < n := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
      have hlen : (List.ofFn p.2).length < n := by simpa [List.length_ofFn] using hk
      exact (Set.indicator_of_mem (hagree _ hlen) _).symm
    rw [hle1]
    exact hs.sum_le_tsum S (fun p _ =>
      Set.indicator_nonneg (fun v _ => wordWeight_nonneg h0 (le_of_lt h1) v) _)
  rw [← hsum_S]
  have htsum_eq :
      languageProgress α L₁ L₂ =
        ∑' p : Σ k : ℕ, Fin k → A, s.indicator (wordWeight α A) (List.ofFn p.2) := by
    unfold languageProgress
    exact ((listEquivSigma A).symm.tsum_eq _).symm
  rw [htsum_eq]
  exact hsum_le

/-- Hypotheses learned by `learnStream` over a stream of finite-state target DFAs achieve progress
`1` at every step for `α ∈ (0, 1)`. -/
theorem progressStream_learnStream_eq_one [DecidableEq A] [Nonempty A]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {σ : ℕ → Type*} [∀ i, Finite (σ i)]
    (t : ∀ i, DFA A (σ i)) (mq : ℕ → List A → Bool)
    (hmq : ∀ i w, mq i w = true ↔ w ∈ (t i).accepts)
    (eq : ∀ i, EquivalenceOracle (t i).accepts) (i : ℕ) :
    progressStream α t
      (fun j => (learnStream (fun k => (t k).accepts) mq eq j).toDFA (mq j)) i = 1 := by
  have hreg : ∀ k, (t k).accepts.IsRegular := fun k =>
    Language.isRegular_iff.mpr ⟨σ k, Fintype.ofFinite (σ k), t k, rfl⟩
  have hacc := (learnStream_correct (fun k => (t k).accepts) hreg mq hmq eq i).1
  exact (automatonProgress_eq_one_iff hα _ _).mpr hacc.symm

end ProgressProperties

end Papers.arxiv_2209_00122

end
