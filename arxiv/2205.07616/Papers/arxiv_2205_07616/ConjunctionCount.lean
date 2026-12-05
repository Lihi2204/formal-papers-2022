module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Hall, Liam P. Shaw, "The logic of
   planetary combination in Vettius Valens", arXiv:2205.07616 (v1),
   https://arxiv.org/abs/2205.07616. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2205_07616.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum

/-!
# Combinatorial Conjunction Counts and Random Z-Code Probabilities (`arXiv:2205.07616v1`)

Formalization of the word-enumeration formulas, random Z-code conjunction probabilities, and
analysis of Eq. (12) and Table 4 in the Appendix ("Expected number of conjunctions")
of Claire Hall and Liam P. Shaw, *The logic of planetary combination in Vettius Valens*
(`arXiv:2205.07616v1`, `valens.tex`).

## Main declarations

* `Papers.arxiv_2205_07616.wordCount`, `card_filter_card_image_eq`,
  `wordCount_eq_factorial_div`: the number of length-`n` words over an `m`-letter alphabet
  using exactly `k` distinct letters equals $N(k, m, n) = \binom{m}{k} k! S_n^{(k)} =
  \frac{m!}{(m-k)!} S_n^{(k)}$ (`valens.tex`, lines 505–507).
* `Papers.arxiv_2205_07616.wordProb`, `wordProb_eq_card_div`, `sum_wordProb_eq_one`,
  `wordProb_seven_twelve_seven`: exact probability $p_k^{m, n} = N(k, m, n)/m^n$, total
  probability normalization, and $p_7^{12, 7} = 385 / 3456$ (`valens.tex`, lines 512–530).
* `Papers.arxiv_2205_07616.funProb`, `noConjunction_prob_eq`,
  `atLeastOneConjunction_prob_eq`: uniform probability of an event on a finite sample space,
  giving zero conjunctions ($385/3456$) and at least one conjunction ($3071/3456 \approx 88.9\%$)
  for `Planet → ZMod 12`.
* `Papers.arxiv_2205_07616.distinctConjCount`, `excessMultiplicity`,
  `distinctConjCount_le_excessMultiplicity`, `distinctConjCount_le_three`,
  `table4TailSum_eq_excessMultiplicity_prob`: sharp characterization and counterexamples showing
  how Eq. (12) ($\sum_{k=1}^x p_k$) and Table 4 ($\sum_{k=1}^{7-x} p_k$) differ from the
  probability of at least $x$ separate conjunction-signs for $x \ge 2$ (`valens.tex`,
  lines 532–555).

## Source correspondence

* Appendix ("Expected number of conjunctions", `valens.tex`, lines 501–555): all declarations
  in this module.

## Formalization notes

* Equation (12) (`valens.tex`, line 535) writes $P(x) = \sum_{k=1}^x p_k$ instead of the
  complement tail sum $\sum_{k=1}^{7-x} p_k$ evaluated in Table 4 (`valens.tex`, lines 544–553).
* Even $\sum_{k=1}^{7-x} p_k$ measures the excess-multiplicity event `7 - #Im(z) ≥ x` rather
  than `distinctConjCount z ≥ x` for `x ≥ 2`: in particular, `distinctConjCount z ≤ 3`
  identically, so `≥ 4` separate conjunctions has probability `0` rather than `1.1%`
  (`card_filter_four_le_distinctConjCount`, `distinctConj_prob_lt_table4TailSum`).
-/

public section

open Finset

namespace Papers.arxiv_2205_07616

/-! ### Uniform finite event probability -/

/-- Uniform probability `#{a : α | P a} / Fintype.card α` of an event `P` on a finite type `α`. -/
noncomputable def funProb {α : Type*} [Fintype α] (P : α → Prop) : ℚ := by
  classical exact (#{a : α | P a} : ℚ) / (Fintype.card α : ℚ)

theorem funProb_def {α : Type*} [Fintype α] (P : α → Prop) :
    funProb P = by classical exact (#{a : α | P a} : ℚ) / (Fintype.card α : ℚ) := by
  rfl

theorem funProb_eq {α : Type*} [Fintype α] (P : α → Prop) [inst : DecidablePred P] :
    funProb P = (#{a : α | P a} : ℚ) / (Fintype.card α : ℚ) := by
  rw [funProb_def]
  have heq : Classical.decPred P = inst := Subsingleton.elim _ _
  cases heq
  rfl

theorem funProb_congr {α : Type*} [Fintype α] {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    funProb P = funProb Q := by
  classical
  simp only [funProb_def]
  have hfin : (Finset.univ : Finset α).filter P = (Finset.univ : Finset α).filter Q :=
    Finset.filter_congr fun a _ ↦ h a
  rw [hfin]

theorem funProb_not {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop) :
    funProb (fun a ↦ ¬ P a) = 1 - funProb P := by
  classical
  rw [funProb_eq, funProb_eq]
  have hcomp : #{a : α | P a} + #{a : α | ¬ P a} = Fintype.card α := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not _
  have hden : (Fintype.card α : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hq : (#{a : α | P a} : ℚ) + (#{a : α | ¬ P a} : ℚ) = (Fintype.card α : ℚ) := by
    exact_mod_cast hcomp
  have hsub : (#{a : α | ¬ P a} : ℚ) = (Fintype.card α : ℚ) - (#{a : α | P a} : ℚ) :=
    eq_sub_of_add_eq' hq
  rw [hsub, sub_div, div_self hden]

theorem funProb_lt_of_imp_of_exists {α : Type*} [Fintype α] [Nonempty α]
    {P Q : α → Prop} (hPQ : ∀ a, P a → Q a) (hex : ∃ a, Q a ∧ ¬ P a) :
    funProb P < funProb Q := by
  classical
  simp only [funProb_def]
  have hden : (0 : ℚ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  refine div_lt_div_of_pos_right (Nat.cast_lt.2 ?_) hden
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_univ a, hPQ a ha.2⟩
  · intro heq
    obtain ⟨a, hQa, hPa⟩ := hex
    have haQ : a ∈ (Finset.univ : Finset α).filter Q :=
      Finset.mem_filter.2 ⟨Finset.mem_univ a, hQa⟩
    rw [← heq, Finset.mem_filter] at haQ
    exact hPa haQ.2

/-! ### Enumeration of words with exactly `k` distinct letters -/

/-- Exact word-count formula $N(k, m, n) = \binom{m}{k} \cdot k! \cdot S_n^{(k)}$
(`valens.tex`, line 506). -/
def wordCount (k m n : ℕ) : ℕ :=
  m.choose k * k.factorial * n.stirlingSecond k

theorem wordCount_def (k m n : ℕ) :
    wordCount k m n = m.choose k * k.factorial * n.stirlingSecond k := by
  rfl

/-- Equivalent descending-factorial form $N(k, m, n) = m^{\underline{k}} \cdot S_n^{(k)}$. -/
theorem wordCount_eq_descFactorial (k m n : ℕ) :
    wordCount k m n = m.descFactorial k * n.stirlingSecond k := by
  rw [wordCount_def, Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial (m.choose k)]

/-- Equivalent factorial-quotient form
$N(k, m, n) = \frac{m!}{(m - k)!} \cdot S_n^{(k)}$ for $k \le m$ (`valens.tex`, line 506). -/
theorem wordCount_eq_factorial_div {k m : ℕ} (hkm : k ≤ m) (n : ℕ) :
    wordCount k m n = m.factorial / (m - k).factorial * n.stirlingSecond k := by
  rw [wordCount_eq_descFactorial, Nat.descFactorial_eq_div hkm]

/-- The number of functions `f : α → β` whose image has cardinality `k` equals
`(Fintype.card β).choose k * k! * (Fintype.card α).stirlingSecond k`
(`valens.tex`, lines 503–507). -/
theorem card_filter_card_image_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (k : ℕ) :
    #{f : α → β | #(Finset.image f Finset.univ) = k} =
      wordCount k (Fintype.card β) (Fintype.card α) := by
  classical
  have hpart :
      ((Finset.univ : Finset (α → β)).filter (fun f ↦ #(Finset.image f Finset.univ) = k)) =
        ((Finset.univ : Finset β).powersetCard k).biUnion
          (fun s ↦ (Finset.univ : Finset (α → β)).filter
            (fun f ↦ Finset.image f Finset.univ = s)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hk
      exact ⟨Finset.image f Finset.univ, hk, rfl⟩
    · rintro ⟨s, hs, hfs⟩
      rw [hfs]
      exact hs
  have hdisj :
      Set.PairwiseDisjoint (↑((Finset.univ : Finset β).powersetCard k) : Set (Finset β))
        (fun s ↦ (Finset.univ : Finset (α → β)).filter
          (fun f ↦ Finset.image f Finset.univ = s)) := by
    intro s₁ _ s₂ _ hne
    refine Finset.disjoint_left.2 fun f hf₁ hf₂ ↦ ?_
    rw [Finset.mem_filter] at hf₁ hf₂
    exact hne (hf₁.2.symm.trans hf₂.2)
  have hfib : ∀ s ∈ (Finset.univ : Finset β).powersetCard k,
      #((Finset.univ : Finset (α → β)).filter (fun f ↦ Finset.image f Finset.univ = s)) =
        k.factorial * (Fintype.card α).stirlingSecond k := by
    intro s hs
    have hscard : #s = k := (Finset.mem_powersetCard.1 hs).2
    have hbij :
        #((Finset.univ : Finset (α → β)).filter (fun f ↦ Finset.image f Finset.univ = s)) =
          #{g : α → s | Function.Surjective g} := by
      refine Finset.card_bij
        (fun f hf a ↦ ⟨f a, (Finset.mem_filter.1 hf).2 ▸
          Finset.mem_image_of_mem f (Finset.mem_univ a)⟩)
        ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter] at hf ⊢
        refine ⟨Finset.mem_univ _, fun ⟨y, hy⟩ ↦ ?_⟩
        rw [← hf.2] at hy
        obtain ⟨a, _, ha⟩ := Finset.mem_image.1 hy
        exact ⟨a, Subtype.ext ha⟩
      · intro f₁ _ f₂ _ heq
        ext a
        exact congrArg Subtype.val (congrFun heq a)
      · intro g hg
        refine ⟨fun a ↦ (g a).1, ?_, by ext a; rfl⟩
        rw [Finset.mem_filter] at hg ⊢
        refine ⟨Finset.mem_univ _, Finset.ext fun y ↦ ?_⟩
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩
          exact (g a).2
        · intro hy
          obtain ⟨a, ha⟩ := hg.2 ⟨y, hy⟩
          exact ⟨a, congrArg Subtype.val ha⟩
    rw [hbij, Finset.card_filter_surjective, Fintype.card_coe, hscard]
  rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, wordCount_def, mul_assoc]

/-! ### Word probabilities `p_k^{m, n}` and exact Z-code values -/

/-- Probability $p_k^{m, n} = N(k, m, n) / m^n$ that a uniformly random length-`n` word over an
`m`-letter alphabet uses exactly `k` distinct letters (`valens.tex`, line 512). -/
def wordProb (k m n : ℕ) : ℚ :=
  (wordCount k m n : ℚ) / (m : ℚ) ^ n

theorem wordProb_def (k m n : ℕ) :
    wordProb k m n = (wordCount k m n : ℚ) / (m : ℚ) ^ n := by
  rfl

/-- `wordProb k m n` equals the fraction of functions `α → β` whose image has
cardinality `k`. -/
theorem wordProb_eq_funProb {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (k : ℕ) :
    funProb (fun f : α → β ↦ #(Finset.image f Finset.univ) = k) =
      wordProb k (Fintype.card β) (Fintype.card α) := by
  rw [funProb_eq, card_filter_card_image_eq, Fintype.card_fun, Nat.cast_pow, wordProb_def]

/-- Total probability identity: $\sum_{k=0}^{m} p_k^{m, n} = 1$ for `0 < m`. -/
theorem sum_wordProb_eq_one {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∑ k ∈ Finset.range (m + 1), wordProb k m n = 1 := by
  have hsum_nat : ∑ k ∈ Finset.range (m + 1), wordCount k m n = m ^ n := by
    have hfib : (Finset.univ : Finset (Fin n → Fin m)).card =
        ∑ k ∈ Finset.range (m + 1),
          #{f : Fin n → Fin m | #(Finset.image f Finset.univ) = k} := by
      refine Finset.card_eq_sum_card_fiberwise fun f _ ↦ ?_
      rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hfib
    simpa [card_filter_card_image_eq, Fintype.card_fin] using hfib.symm
  have hm_ne : (m : ℚ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.2 hm.ne')
  simp only [wordProb_def, ← Finset.sum_div]
  rw [← Nat.cast_sum, hsum_nat, Nat.cast_pow, div_self hm_ne]

/-- For `0 < n`, `wordProb 0 m n = 0` (every nonempty word uses at least one letter). -/
@[simp]
theorem wordProb_zero_left {n : ℕ} (hn : 0 < n) (m : ℕ) : wordProb 0 m n = 0 := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [wordProb_def, wordCount_def]

/-- Exact computation (`valens.tex`, lines 524–529):
$p_7^{12, 7} = \frac{12!}{(12-7)!} \cdot \frac{S_7^{(7)}}{12^7} = \frac{385}{3456}$. -/
theorem wordProb_seven_twelve_seven : wordProb 7 12 7 = 385 / 3456 := by
  rw [wordProb_def, wordCount_def, Nat.stirlingSecond_self]
  have hnum : (12 : ℕ).choose 7 * (7 : ℕ).factorial = 3991680 := by decide
  rw [hnum]
  norm_num

/-- Exact probability of zero conjunctions in a random seven-planet Z-code is $385 / 3456$
(`valens.tex`, lines 524–531). -/
theorem noConjunction_prob_eq :
    funProb (fun z : Planet → ZMod 12 ↦ Function.Injective z) = 385 / 3456 := by
  have hinj : ∀ z : Planet → ZMod 12,
      Function.Injective z ↔ #(Finset.image z Finset.univ) = 7 := by
    intro z
    rw [← card_planet]
    constructor
    · intro hz
      rw [Finset.card_image_of_injective _ hz, Finset.card_univ]
    · intro hcard
      have hsub := Finset.card_image_iff (s := (Finset.univ : Finset Planet)) (f := z)
      intro a b hab
      exact hsub.1 hcard (Finset.mem_univ a) (Finset.mem_univ b) hab
  rw [funProb_congr hinj, wordProb_eq_funProb, card_planet, ZMod.card,
    wordProb_seven_twelve_seven]

/-- Exact probability of at least one conjunction in a random seven-planet Z-code is
$1 - 385/3456 = 3071/3456$ ($\approx 88.86\%$, matching `valens.tex`, line 532 and Table 4). -/
theorem atLeastOneConjunction_prob_eq :
    funProb (fun z : Planet → ZMod 12 ↦ ¬ Function.Injective z) = 3071 / 3456 := by
  rw [funProb_not, noConjunction_prob_eq]
  norm_num

/-! ### Analysis of Eq. (12) and Table 4 (`valens.tex`, lines 532–555) -/

/-- Number of distinct zodiac signs containing at least two planets (a separate conjunction)
in configuration `z : Planet → ZMod 12`. -/
def distinctConjCount (z : Planet → ZMod 12) : ℕ :=
  #{s : ZMod 12 | 2 ≤ #{p : Planet | z p = s}}

/-- Excess multiplicity $7 - |\mathrm{Im}(z)|$, i.e. the number of planets beyond one per
occupied zodiac sign. -/
def excessMultiplicity (z : Planet → ZMod 12) : ℕ :=
  7 - #(Finset.image z Finset.univ)

/-- The complement tail sum $\sum_{k=1}^{7-x} p_k^{12, 7}$ actually tabulated in Table 4
(`valens.tex`, lines 544–553). -/
def table4TailSum (x : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 (7 - x), wordProb k 12 7

/-- By pigeonhole on seven planets, at most three distinct zodiac signs can each contain two or
more planets (`4 * 2 = 8 > 7`). -/
theorem distinctConjCount_le_three (z : Planet → ZMod 12) :
    distinctConjCount z ≤ 3 := by
  let S := (Finset.univ : Finset (ZMod 12)).filter (fun s ↦ 2 ≤ #{p : Planet | z p = s})
  let F : ZMod 12 → Finset Planet := fun s ↦ Finset.univ.filter (fun p ↦ z p = s)
  have hdisj : Set.PairwiseDisjoint (↑S : Set (ZMod 12)) F := by
    intro s₁ _ s₂ _ hne
    refine Finset.disjoint_left.2 fun p hp1 hp2 ↦ ?_
    exact hne ((Finset.mem_filter.1 hp1).2.symm.trans (Finset.mem_filter.1 hp2).2)
  have hbound : 2 * #S ≤ 7 := by
    calc
      2 * #S = ∑ _s ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ s ∈ S, #(F s) := Finset.sum_le_sum fun s hs ↦ (Finset.mem_filter.1 hs).2
      _ = #(S.biUnion F) := (Finset.card_biUnion hdisj).symm
      _ ≤ #(Finset.univ : Finset Planet) := Finset.card_le_card (Finset.subset_univ _)
      _ = 7 := by rw [Finset.card_univ, card_planet]
  change #S ≤ 3
  omega

/-- No seven-planet Z-code has four or more separate conjunctions (exact probability `0`,
contradicting Table 4's `1.1%` in `valens.tex`, line 551). -/
theorem card_filter_four_le_distinctConjCount :
    #{z : Planet → ZMod 12 | 4 ≤ distinctConjCount z} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _ h4
  have h3 := distinctConjCount_le_three z
  omega

/-- Exact probability of at least 4 distinct conjunctions is `0`. -/
theorem four_le_distinctConjCount_prob_eq_zero :
    funProb (fun z : Planet → ZMod 12 ↦ 4 ≤ distinctConjCount z) = 0 := by
  rw [funProb_eq, card_filter_four_le_distinctConjCount]
  norm_num

/-- Universal comparison: the number of distinct conjunction signs never exceeds the excess
multiplicity $7 - |\mathrm{Im}(z)|$. -/
theorem distinctConjCount_le_excessMultiplicity (z : Planet → ZMod 12) :
    distinctConjCount z ≤ excessMultiplicity z := by
  let im := Finset.image z Finset.univ
  let S := (Finset.univ : Finset (ZMod 12)).filter (fun s ↦ 2 ≤ #{p : Planet | z p = s})
  let F : ZMod 12 → Finset Planet := fun s ↦ Finset.univ.filter (fun p ↦ z p = s)
  have hSim : S ⊆ im := by
    intro s hs
    have hpos : 0 < #(F s) := lt_of_lt_of_le (by decide) (Finset.mem_filter.1 hs).2
    obtain ⟨p, hp⟩ := Finset.card_pos.1 hpos
    exact Finset.mem_image.2 ⟨p, Finset.mem_univ p, (Finset.mem_filter.1 hp).2⟩
  have hdisj : Set.PairwiseDisjoint (↑im : Set (ZMod 12)) F := by
    intro s₁ _ s₂ _ hne
    refine Finset.disjoint_left.2 fun p hp1 hp2 ↦ ?_
    exact hne ((Finset.mem_filter.1 hp1).2.symm.trans (Finset.mem_filter.1 hp2).2)
  have hunion : im.biUnion F = Finset.univ := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter, iff_true, F, im]
    exact ⟨z p, ⟨p, rfl⟩, rfl⟩
  have hsum_fib : ∑ s ∈ im, #(F s) = 7 := by
    rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ, card_planet]
  have hle_im : ∑ s ∈ im, 1 ≤ ∑ s ∈ im, #(F s) := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    obtain ⟨p, _, hp⟩ := Finset.mem_image.1 hs
    exact Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩⟩
  have him_le : #im ≤ 7 := by
    have := hle_im.trans_eq hsum_fib
    simpa using this
  have hS_sum : #S + #im ≤ ∑ s ∈ im, #(F s) := by
    have hsub : ∑ s ∈ S, 1 ≤ ∑ s ∈ im, (#(F s) - 1) := by
      calc
        ∑ s ∈ S, 1 ≤ ∑ s ∈ S, (#(F s) - 1) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have h2 := (Finset.mem_filter.1 hs).2
          change 2 ≤ #(F s) at h2
          omega
        _ ≤ ∑ s ∈ im, (#(F s) - 1) := Finset.sum_le_sum_of_subset hSim
    have hpos_fib : ∀ s ∈ im, 1 ≤ #(F s) := fun s hs ↦ by
      obtain ⟨p, _, hp⟩ := Finset.mem_image.1 hs
      exact Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩⟩
    have hadd : ∑ s ∈ im, (#(F s) - 1) + #im = ∑ s ∈ im, #(F s) := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ Nat.sub_add_cancel (hpos_fib s hs)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsub
    omega
  change #S ≤ 7 - #im
  omega

/-- Sharp repair of Eq. (12) and Table 4 (`valens.tex`, lines 535, 544–553): for every
$x \in \mathbb{N}$, $\sum_{k=1}^{7-x} p_k^{12, 7}$ is the exact probability that the excess
multiplicity $7 - |\mathrm{Im}(z)|$ is at least $x$. -/
theorem table4TailSum_eq_excessMultiplicity_prob (x : ℕ) :
    table4TailSum x =
      funProb (fun z : Planet → ZMod 12 ↦ x ≤ excessMultiplicity z) := by
  rw [funProb_eq]
  have him_bounds : ∀ z : Planet → ZMod 12,
      1 ≤ #(Finset.image z Finset.univ) ∧ #(Finset.image z Finset.univ) ≤ 7 := by
    intro z
    refine ⟨Finset.card_pos.2 ⟨z .saturn, Finset.mem_image_of_mem z (Finset.mem_univ _)⟩, ?_⟩
    exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, card_planet])
  have hcard_eq :
      #{z : Planet → ZMod 12 | x ≤ excessMultiplicity z} =
        #((Finset.Icc 1 (7 - x)).biUnion
          (fun k ↦ (Finset.univ : Finset (Planet → ZMod 12)).filter
            (fun z ↦ #(Finset.image z Finset.univ) = k))) := by
    refine Finset.card_bij (fun z _ ↦ z) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro z hz
      rw [Finset.mem_filter] at hz
      have hxz : x ≤ 7 - #(Finset.image z Finset.univ) := hz.2
      obtain ⟨hlo, hhi⟩ := him_bounds z
      rw [Finset.mem_biUnion]
      refine ⟨#(Finset.image z Finset.univ), Finset.mem_Icc.2 ⟨hlo, ?_⟩, ?_⟩
      · by_cases hx7 : x ≤ 7
        · rw [Nat.le_sub_iff_add_le hx7, add_comm, ← Nat.le_sub_iff_add_le hhi]
          exact hxz
        · have h0 : 7 - #(Finset.image z Finset.univ) < x := by omega
          exact absurd hxz (Nat.not_le_of_lt h0)
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    · intro z hz
      rw [Finset.mem_biUnion] at hz
      obtain ⟨k, hk, hzk⟩ := hz
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter] at hzk
      obtain ⟨hlo, hhi⟩ := him_bounds z
      refine ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [excessMultiplicity]
      by_cases hx7 : x ≤ 7
      · rw [Nat.le_sub_iff_add_le hhi, add_comm, ← Nat.le_sub_iff_add_le hx7]
        rw [← hzk.2] at hk
        exact hk.2
      · have hk0 : 7 - x = 0 := Nat.sub_eq_zero_of_le (by omega)
        omega
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.Icc 1 (7 - x)) : Set ℕ)
        (fun k ↦ (Finset.univ : Finset (Planet → ZMod 12)).filter
          (fun z ↦ #(Finset.image z Finset.univ) = k)) := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.2 fun z hz1 hz2 ↦ ?_
    exact hne ((Finset.mem_filter.1 hz1).2.symm.trans (Finset.mem_filter.1 hz2).2)
  rw [table4TailSum, hcard_eq, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hwp := wordProb_eq_funProb (α := Planet) (β := ZMod 12) k
  rw [card_planet, ZMod.card, funProb_eq] at hwp
  exact hwp.symm

/-- For `x = 1`, having at least one distinct conjunction agrees with `1 ≤ excessMultiplicity`. -/
theorem one_le_distinctConjCount_iff_excessMultiplicity (z : Planet → ZMod 12) :
    1 ≤ distinctConjCount z ↔ 1 ≤ excessMultiplicity z := by
  constructor
  · intro h
    exact h.trans (distinctConjCount_le_excessMultiplicity z)
  · intro h
    have hlt : #(Finset.image z Finset.univ) < 7 := by
      rw [excessMultiplicity] at h
      have hle : #(Finset.image z Finset.univ) ≤ 7 :=
        Finset.card_image_le.trans_eq (by rw [Finset.card_univ, card_planet])
      omega
    have hnot_inj : ¬ Function.Injective z := by
      intro hinj
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, card_planet] at hlt
      omega
    rw [Function.not_injective_iff] at hnot_inj
    obtain ⟨p₁, p₂, hp_eq, hp_ne⟩ := hnot_inj
    refine Finset.card_pos.2 ⟨z p₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have hsub : ({p₁, p₂} : Finset Planet) ⊆
        Finset.univ.filter (fun p ↦ z p = z p₁) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · simp
      · simp [hp_eq.symm]
    calc
      2 = #({p₁, p₂} : Finset Planet) := (Finset.card_pair hp_ne).symm
      _ ≤ #{p : Planet | z p = z p₁} := Finset.card_le_card hsub

/-- Counterexample disproving Eq. (12) (`valens.tex`, line 535) literally at `x = 0` and `x = 1`:
$\sum_{k=1}^0 p_k = 0 \ne 1$ and $\sum_{k=1}^1 p_k = 12 / 12^7 \ne 3071 / 3456$. -/
theorem eq12_false_at_zero_and_one :
    (∑ k ∈ Finset.Icc 1 0, wordProb k 12 7) ≠ 1 ∧
      (∑ k ∈ Finset.Icc 1 1, wordProb k 12 7) ≠
        funProb (fun z : Planet → ZMod 12 ↦ 1 ≤ distinctConjCount z) := by
  have hiff : ∀ z : Planet → ZMod 12,
      1 ≤ distinctConjCount z ↔ ¬ Function.Injective z := by
    intro z
    rw [one_le_distinctConjCount_iff_excessMultiplicity, excessMultiplicity]
    constructor
    · intro hx hinj
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, card_planet] at hx
      omega
    · intro hnot
      by_contra h0
      have hle : #(Finset.image z Finset.univ) ≤ 7 :=
        Finset.card_image_le.trans_eq (by rw [Finset.card_univ, card_planet])
      have hcard : #(Finset.image z Finset.univ) = 7 := by omega
      rw [← card_planet, ← Finset.card_univ (α := Planet)] at hcard
      exact hnot (fun a b hab ↦
        (Finset.card_image_iff.1 hcard) (Finset.mem_univ a) (Finset.mem_univ b) hab)
  rw [funProb_congr hiff, atLeastOneConjunction_prob_eq]
  refine ⟨by norm_num, ?_⟩
  simp only [Finset.Icc_self, Finset.sum_singleton, wordProb_def, wordCount_def]
  norm_num [Nat.stirlingSecond_one_right]

/-- Witness separating `excessMultiplicity ≥ 2` from `distinctConjCount ≥ 2`: a triple
conjunction with the remaining four planets in distinct signs has `#Im(z) = 5`
(`excessMultiplicity = 2`) yet `distinctConjCount = 1`. -/
def tripleConjWitness (p : Planet) : ZMod 12 :=
  match p with
  | .saturn => 0
  | .jupiter => 0
  | .mars => 0
  | .sun => 1
  | .venus => 2
  | .mercury => 3
  | .moon => 4

/-- `tripleConjWitness` has `excessMultiplicity = 2` and `distinctConjCount = 1`. -/
theorem tripleConjWitness_counts :
    excessMultiplicity tripleConjWitness = 2 ∧ distinctConjCount tripleConjWitness = 1 := by
  refine ⟨?_, ?_⟩
  · rw [excessMultiplicity]
    decide
  · rw [distinctConjCount]
    decide

/-- Witness separating `excessMultiplicity ≥ 3` from `distinctConjCount ≥ 3`: a quadruple
conjunction with the remaining three planets in distinct signs has `excessMultiplicity = 3` yet
`distinctConjCount = 1`. -/
def quadConjWitness (p : Planet) : ZMod 12 :=
  match p with
  | .saturn => 0
  | .jupiter => 0
  | .mars => 0
  | .sun => 0
  | .venus => 1
  | .mercury => 2
  | .moon => 3

/-- `quadConjWitness` has `excessMultiplicity = 3` and `distinctConjCount = 1`. -/
theorem quadConjWitness_counts :
    excessMultiplicity quadConjWitness = 3 ∧ distinctConjCount quadConjWitness = 1 := by
  refine ⟨?_, ?_⟩
  · rw [excessMultiplicity]
    decide
  · rw [distinctConjCount]
    decide

/-- Maximal-excess witness (all seven planets in sign `0`): `excessMultiplicity = 6` and
`distinctConjCount = 1`. -/
def septupleConjWitness (_ : Planet) : ZMod 12 := 0

/-- `septupleConjWitness` has `excessMultiplicity = 6` and `distinctConjCount = 1`. -/
theorem septupleConjWitness_counts :
    excessMultiplicity septupleConjWitness = 6 ∧ distinctConjCount septupleConjWitness = 1 := by
  refine ⟨?_, ?_⟩
  · rw [excessMultiplicity]
    decide
  · rw [distinctConjCount]
    decide

/-- For $2 \le x \le 6$ (in particular $x \in \{2, 3, 4\}$ in Table 4), `table4TailSum x` strictly
exceeds the exact probability of at least $x$ distinct conjunction-signs
(`valens.tex`, lines 535, 544–553). -/
theorem distinctConj_prob_lt_table4TailSum {x : ℕ} (hx2 : 2 ≤ x) (hx6 : x ≤ 6) :
    funProb (fun z : Planet → ZMod 12 ↦ x ≤ distinctConjCount z) < table4TailSum x := by
  rw [table4TailSum_eq_excessMultiplicity_prob]
  refine funProb_lt_of_imp_of_exists
    (fun z hz ↦ hz.trans (distinctConjCount_le_excessMultiplicity z)) ?_
  refine ⟨septupleConjWitness, ?_, ?_⟩
  · rw [septupleConjWitness_counts.1]
    exact hx6
  · rw [septupleConjWitness_counts.2]
    omega

end Papers.arxiv_2205_07616
