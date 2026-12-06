module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dębski, Jarosław Grytczuk,
   Bartłomiej Pawlik, "Extensions and reductions of squarefree words", arXiv:2209.08507,
   https://arxiv.org/abs/2209.08507, DOI: https://doi.org/10.1016/j.disc.2023.113825. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_2209_08507.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

/-!
# Steady Words from Lists of Size 7 (Section 2.2)

This module formalizes Section 2.2 of Michał Dębski, Jarosław Grytczuk, and Bartłomiej Pawlik,
*"Extensions and reductions of square-free words"* (`arXiv:2209.08507`), under standard Lean
axioms: Rosenfeld's counting argument for list steady words.

## Main declarations

* `Papers.arxiv_2209_08507.steadyListWords`,
  `Papers.arxiv_2209_08507.steadyListCount`,
  `Papers.arxiv_2209_08507.steadyListCountInt`: the `Finset (List α)` of steady words of length
  `n` with `i`-th letter in `A i`, its cardinality `C_n`, and its integer-indexed extension
  `C_k` (`0` for `k < 0`).
* `Papers.arxiv_2209_08507.failedExtensions`,
  `Papers.arxiv_2209_08507.failedExtensionCount`: the set $\mathbb{F}_{n+1}$ of length-`(n+1)`
  list words whose length-`n` prefix is steady yet which fail to be steady, and its cardinality
  $F_{n+1}$, satisfying `C_{n+1} + F_{n+1} = 7 * C_n`.
* `Papers.arxiv_2209_08507.failPart`, `Papers.arxiv_2209_08507.failMinHalfLen`,
  `Papers.arxiv_2209_08507.summable_claim_failsnumber_term`,
  `Papers.arxiv_2209_08507.claim_failsnumber_nat`,
  `Papers.arxiv_2209_08507.claim_failsnumber`: the partition $\mathbb{D}_j$ of
  $\mathbb{F}_{n+1}$, per-part cardinality bounds, and Claim 1.
* `Papers.arxiv_2209_08507.four_mul_steadyListCount_le_succ`,
  `Papers.arxiv_2209_08507.four_pow_le_card_steadyListWords`,
  `Papers.arxiv_2209_08507.exists_ge_four_pow_steady_list_words`: Theorem 2, proving `4 ^ N ≤ C_N`
  for alphabets of size `7` and `≥ 7`.

## Source correspondence

Corresponds to `Jumping_Thue_18.09_arxiv.tex` (`arXiv:2209.08507`,
lines 165–216):
* `\label{claim_failsnumber}`: `claim_failsnumber_nat`, `claim_failsnumber`,
  `summable_claim_failsnumber_term`.
* `\label{Theorem 7-list Steady}`: `four_pow_le_card_steadyListWords`,
  `exists_ge_four_pow_steady_list_words`.

## Formalization notes

* Proof of Claim 1 (`Jumping_Thue_18.09_arxiv.tex:184, 190`): Case `(a)` counts the `j - 2`
  lengths `2 ≤ |P| ≤ j - 1` and misprints the total as `(j - 1) C_{n+1-j}` instead of
  `(j - 2) C_{n+1-j}`, which makes the intermediate LHS on line 190 evaluate to
  `(8j - 21) C_{n+1-j} + C_{n+2-j}` whenever `C_{n+1-j} > 0`
  (`claim_failsnumber_step_count_counterexample`). The stated RHS `C_{n+2-j} + (8j - 22) C_{n+1-j}`
  and Claim 1 itself hold using the true `j - 2` count (`card_failPart_ge_three`).
-/

public section

namespace Papers.arxiv_2209_08507

open scoped BigOperators

section Definitions

variable {α : Type*}

/-- The `Finset` of steady words `w` of length `n` satisfying `w[i] ∈ A i` for all `i < n`. -/
noncomputable def steadyListWords (A : ℕ → Finset α) (n : ℕ) : Finset (List α) := by
  classical
  exact ((Fintype.piFinset fun i : Fin n ↦ A i.val).image List.ofFn).filter IsSteady

/-- Number `C_n` of steady words of length `n` from the alphabet sequence `A`. -/
noncomputable def steadyListCount (A : ℕ → Finset α) (n : ℕ) : ℕ :=
  (steadyListWords A n).card

/-- Integer-indexed extension `C_k` (`0` for `k < 0`) matching Section 2.2 sums. -/
noncomputable def steadyListCountInt (A : ℕ → Finset α) (k : ℤ) : ℕ :=
  if k < 0 then 0 else steadyListCount A k.toNat

/-- The `Finset` $\mathbb{F}_{n+1}$ of failed one-step extensions of length `n + 1`:
words `f` of length `n + 1` with `f[i] ∈ A i`, `f.take n ∈ steadyListWords A n`,
and `¬ IsSteady f`. -/
noncomputable def failedExtensions (A : ℕ → Finset α) (n : ℕ) : Finset (List α) := by
  classical
  exact ((Fintype.piFinset fun i : Fin (n + 1) ↦ A i.val).image List.ofFn).filter fun f ↦
    f.take n ∈ steadyListWords A n ∧ ¬ IsSteady f

/-- Cardinality $F_{n+1}$ of `failedExtensions A n`. -/
noncomputable def failedExtensionCount (A : ℕ → Finset α) (n : ℕ) : ℕ :=
  (failedExtensions A n).card

private def IsSquareWord (w : List α) : Prop :=
  ∃ u : List α, u ≠ [] ∧ w = u ++ u

private lemma isSquareWord_pair_iff {a b : α} : IsSquareWord [a, b] ↔ a = b := by
  refine ⟨?_, fun h ↦ ⟨[a], List.cons_ne_nil _ _, by simp [h]⟩⟩
  rintro ⟨_ | ⟨c, _ | _⟩, hu, heq⟩ <;> simp_all

private def isSuffixSquareReducibleAt (f : List α) (j : ℕ) : Prop :=
  let s := f.drop (f.length - (2 * j + 1))
  ∃ r < 2 * j, IsSquareWord (reduceAt s r)

/-- Half-length witness `j ≥ 1` of the partition $\mathbb{D}_j$ of $\mathbb{F}_{n+1}$:
`j = 1` when `f` ends with `aa` (`j = 1` square suffix) or `axa`, and otherwise the least `j ≥ 2`
such that the length-`(2j + 1)` suffix of `f` reduces to a square by deleting one non-final
letter. -/
noncomputable def failMinHalfLen (f : List α) : ℕ := by
  classical
  exact if h : ∃ j : ℕ, 1 ≤ j ∧
      (j = 1 ∧ IsSquareWord (f.drop (f.length - 2)) ∨
        2 * j + 1 ≤ f.length ∧ isSuffixSquareReducibleAt f j)
    then Nat.find h else 0

/-- Partition subset $\mathbb{D}_j \subseteq \mathbb{F}_{n+1}$ (`j ≥ 1`), consisting of failed
extensions `f ∈ failedExtensions A n` whose minimum half-length witness equals `j`. -/
noncomputable def failPart (A : ℕ → Finset α) (n j : ℕ) : Finset (List α) := by
  classical
  exact (failedExtensions A n).filter fun f ↦ failMinHalfLen f = j

end Definitions

section BasicListCounts

variable {α : Type*}

private lemma mem_piListWords_iff {A : ℕ → Finset α} {n : ℕ} {w : List α}
    [DecidableEq α] :
    w ∈ (Fintype.piFinset fun i : Fin n ↦ A i.val).image List.ofFn ↔
      ∃ h : w.length = n, ∀ i : Fin n, w[i.val]'(by omega) ∈ A i.val := by
  constructor
  · intro hw
    rw [Finset.mem_image] at hw
    rcases hw with ⟨g, hg, rfl⟩
    refine ⟨List.length_ofFn, fun i ↦ ?_⟩
    rw [List.getElem_ofFn]
    exact Fintype.mem_piFinset.mp hg i
  · rintro ⟨hlen, hmem⟩
    rw [Finset.mem_image]
    refine ⟨fun i : Fin n ↦ w[i.val]'(by omega), Fintype.mem_piFinset.mpr hmem, ?_⟩
    exact List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by simp

/-- Membership characterization for `steadyListWords A n`. -/
theorem mem_steadyListWords_iff {A : ℕ → Finset α} {n : ℕ} {w : List α} :
    w ∈ steadyListWords A n ↔
      (∃ h : w.length = n, ∀ i : Fin n, w[i.val]'(by omega) ∈ A i.val) ∧ IsSteady w := by
  classical
  unfold steadyListWords
  rw [Finset.mem_filter, mem_piListWords_iff]

/-- Length of every word in `steadyListWords A n`. -/
theorem length_eq_of_mem_steadyListWords {A : ℕ → Finset α} {n : ℕ} {w : List α}
    (hw : w ∈ steadyListWords A n) : w.length = n :=
  ((mem_steadyListWords_iff.mp hw).1).1

/-- Base case: `steadyListCount A 0 = 1`. -/
@[simp]
theorem steadyListCount_zero (A : ℕ → Finset α) : steadyListCount A 0 = 1 := by
  classical
  have hsing : steadyListWords A 0 = {[]} := by
    ext w
    rw [mem_steadyListWords_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hlen, _⟩, _⟩
      exact List.eq_nil_of_length_eq_zero hlen
    · rintro rfl
      exact ⟨⟨rfl, fun i ↦ Fin.elim0 i⟩, isSteady_nil⟩
  rw [steadyListCount, hsing, Finset.card_singleton]

/-- Prefix closure in `steadyListWords`: if `w ∈ steadyListWords A (n + 1)` then
`w.take n ∈ steadyListWords A n`. -/
theorem take_mem_steadyListWords {A : ℕ → Finset α} {n : ℕ} {w : List α}
    (hw : w ∈ steadyListWords A (n + 1)) : w.take n ∈ steadyListWords A n := by
  rw [mem_steadyListWords_iff] at hw ⊢
  rcases hw with ⟨⟨hlen, hmem⟩, hst⟩
  refine ⟨⟨by simp [hlen], fun i ↦ ?_⟩, hst.of_prefix (List.take_prefix n w)⟩
  rw [List.getElem_take]
  exact hmem ⟨i.val, by omega⟩

/-- Truncation `w.take k` of `w ∈ steadyListWords A n` lies in `steadyListWords A k` whenever
`k ≤ n`. -/
theorem take_le_mem_steadyListWords {A : ℕ → Finset α} {n k : ℕ} (hkn : k ≤ n) {w : List α}
    (hw : w ∈ steadyListWords A n) : w.take k ∈ steadyListWords A k := by
  rw [mem_steadyListWords_iff] at hw ⊢
  rcases hw with ⟨⟨hlen, hmem⟩, hst⟩
  refine ⟨⟨by simp [hlen, hkn], fun i ↦ ?_⟩, hst.of_prefix (List.take_prefix k w)⟩
  rw [List.getElem_take]
  exact hmem ⟨i.val, by omega⟩

/-- Cardinality of `steadyListWords A 1` equals `(A 0).card`. -/
theorem steadyListCount_one (A : ℕ → Finset α) : steadyListCount A 1 = (A 0).card := by
  classical
  have himg : steadyListWords A 1 = (A 0).image (fun a ↦ [a]) := by
    ext w
    rw [mem_steadyListWords_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨hlen, hmem⟩, _⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
      exact ⟨a, hmem 0, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨rfl, fun i ↦ by fin_cases i; exact ha⟩, isSteady_singleton a⟩
  rw [steadyListCount, himg, Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h)]

/-- Membership characterization for `failedExtensions A n`. -/
theorem mem_failedExtensions_iff {A : ℕ → Finset α} {n : ℕ} {f : List α} :
    f ∈ failedExtensions A n ↔
      (∃ h : f.length = n + 1, ∀ i : Fin (n + 1), f[i.val]'(by omega) ∈ A i.val) ∧
        f.take n ∈ steadyListWords A n ∧ ¬ IsSteady f := by
  classical
  unfold failedExtensions
  rw [Finset.mem_filter, mem_piListWords_iff]

/-- `failedExtensions A 0 = ∅` since every length-`1` word is steady. -/
@[simp]
theorem failedExtensions_zero (A : ℕ → Finset α) : failedExtensions A 0 = ∅ := by
  ext f
  simp only [mem_failedExtensions_iff, Finset.notMem_empty, iff_false, not_and, not_not]
  rintro ⟨hlen, _⟩ _
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
  exact isSteady_singleton a

/-- Exact one-step counting identity `C_{n+1} + F_{n+1} = |A n| * C_n`. -/
theorem steadyListCount_succ_add_failedExtensionCount (A : ℕ → Finset α) (n : ℕ) :
    steadyListCount A (n + 1) + failedExtensionCount A n = (A n).card * steadyListCount A n := by
  classical
  let extAll : Finset (List α) :=
    (steadyListWords A n).biUnion fun w ↦ (A n).image fun x ↦ w ++ [x]
  have hext_mem : ∀ f : List α, f ∈ extAll ↔
      (∃ h : f.length = n + 1, ∀ i : Fin (n + 1), f[i.val]'(by omega) ∈ A i.val) ∧
        f.take n ∈ steadyListWords A n := by
    intro f
    simp only [extAll, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, x, hx, rfl⟩
      have hw' := mem_steadyListWords_iff.mp hw
      have hlen_w : w.length = n := hw'.1.1
      have hlen_fx : (w ++ [x]).length = n + 1 := by simp [hlen_w]
      refine ⟨⟨hlen_fx, fun i ↦ ?_⟩, ?_⟩
      · by_cases hi : i.val < n
        · rw [List.getElem_append_left (by omega)]
          exact hw'.1.2 ⟨i.val, hi⟩
        · have hi_eq : i.val = n := by omega
          rw [List.getElem_append_right (by omega)]
          simp only [hlen_w, hi_eq, Nat.sub_self, List.getElem_singleton]
          exact hx
      · rwa [List.take_append, List.take_of_length_le hlen_w.le, hlen_w, Nat.sub_self,
          List.take_zero, List.append_nil]
    · rintro ⟨⟨hlen, hmem⟩, htake⟩
      refine ⟨f.take n, htake, f[n]'(by omega), hmem ⟨n, by omega⟩, ?_⟩
      have hdrop : f.drop n = [f[n]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega),
          List.drop_eq_nil_of_le (by omega)]
      have hsplit : f.take n ++ f.drop n = f := List.take_append_drop n f
      rw [hdrop] at hsplit
      exact hsplit
  have hpart : steadyListWords A (n + 1) ∪ failedExtensions A n = extAll := by
    ext f
    rw [Finset.mem_union, mem_steadyListWords_iff, mem_failedExtensions_iff, hext_mem]
    constructor
    · rintro (⟨h1, hst⟩ | ⟨h1, htake, _⟩)
      · exact ⟨h1, take_mem_steadyListWords (mem_steadyListWords_iff.mpr ⟨h1, hst⟩)⟩
      · exact ⟨h1, htake⟩
    · rintro ⟨h1, htake⟩
      by_cases hst : IsSteady f
      · exact Or.inl ⟨h1, hst⟩
      · exact Or.inr ⟨h1, htake, hst⟩
  have hdisj : Disjoint (steadyListWords A (n + 1)) (failedExtensions A n) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    exact (mem_failedExtensions_iff.mp hf2).2.2 (mem_steadyListWords_iff.mp hf1).2
  have hcard_union : steadyListCount A (n + 1) + failedExtensionCount A n = extAll.card := by
    rw [steadyListCount, failedExtensionCount, ← Finset.card_union_of_disjoint hdisj, hpart]
  have hdisj_bi : (steadyListWords A n : Set (List α)).PairwiseDisjoint
      (fun w ↦ (A n).image fun x ↦ w ++ [x]) := by
    intro w₁ hw₁ w₂ hw₂ hne
    change Disjoint ((A n).image fun x ↦ w₁ ++ [x]) ((A n).image fun x ↦ w₂ ++ [x])
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    rw [Finset.mem_image] at hf₁ hf₂
    rcases hf₁ with ⟨x₁, _, rfl⟩
    rcases hf₂ with ⟨x₂, _, heq⟩
    have hlen1 := length_eq_of_mem_steadyListWords hw₁
    have hlen2 := length_eq_of_mem_steadyListWords hw₂
    have hpref := congrArg (List.take n) heq
    have h1 : (w₁ ++ [x₁]).take n = w₁ := List.take_left' hlen1
    have h2 : (w₂ ++ [x₂]).take n = w₂ := List.take_left' hlen2
    rw [h1, h2] at hpref
    exact hne hpref.symm
  have hcard_ext : extAll.card = (A n).card * steadyListCount A n := by
    dsimp only [extAll]
    rw [Finset.card_biUnion hdisj_bi]
    have hterm : ∀ w ∈ steadyListWords A n, ((A n).image fun x ↦ w ++ [x]).card = (A n).card := by
      intro w _
      exact Finset.card_image_of_injective _ (fun x y h ↦ by simpa using h)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm, steadyListCount]
  exact hcard_union.trans hcard_ext

/-- For alphabets of size `7`, `C_{n+1} + F_{n+1} = 7 * C_n`. -/
theorem steadyListCount_succ_add_failedExtensionCount_seven {A : ℕ → Finset α}
    (hA : ∀ i, (A i).card = 7) (n : ℕ) :
    steadyListCount A (n + 1) + failedExtensionCount A n = 7 * steadyListCount A n := by
  rw [steadyListCount_succ_add_failedExtensionCount, hA n]

end BasicListCounts

section PartitionStructure

variable {α : Type*}

private lemma suffix_take_append_getLast {f : List α} {n : ℕ} (hf : f.length = n + 1) :
    f = f.take n ++ [f[n]'(by omega)] := by
  have hdrop : f.drop n = [f[n]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
  conv_lhs => rw [← List.take_append_drop n f, hdrop]

private lemma drop_reduceAt_of_le {w : List α} {r m : ℕ} (hrm : r < m) (hm : m ≤ w.length) :
    (reduceAt w r).drop (m - 1) = w.drop m := by
  rw [reduceAt_eq_take_append_drop, List.drop_append]
  have hlen_take : (w.take r).length ≤ m - 1 := by rw [List.length_take]; omega
  rw [List.drop_eq_nil_of_le hlen_take, List.nil_append, List.drop_drop, List.length_take,
    Nat.min_eq_left (by omega)]
  congr 1
  omega

private lemma reduceAt_drop_of_le {w : List α} {m r : ℕ} (hmr : m ≤ r) :
    reduceAt (w.drop m) (r - m) = (reduceAt w r).drop m := by
  rw [reduceAt_eq_take_append_drop, reduceAt_eq_take_append_drop, List.drop_append,
    List.drop_take, List.drop_drop, show m + (r - m + 1) = r + 1 by omega]
  by_cases hm : m ≤ w.length
  · rw [show m - (w.take r).length = 0 by rw [List.length_take]; omega, List.drop_zero]
  · rw [List.drop_eq_nil_of_le (by omega : w.length ≤ r + 1), List.drop_nil]

private lemma false_of_suffix_square_of_take {w p u : List α} {x : α} (hw : IsSteady w)
    (hu2 : 2 ≤ u.length) (hw_eq : p ++ (u ++ u) = w ++ [x]) : False := by
  let u' := u.dropLast
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hu'_ne : u' ≠ [] := List.ne_nil_of_length_pos (by simp [u']; omega)
  have hu_last : u = u' ++ [x] := by
    have h1 := congrArg (·.getLast?) hw_eq
    have huu_ne : u ++ u ≠ [] := List.append_ne_nil_of_left_ne_nil hu_ne u
    rw [List.getLast?_append_of_ne_nil _ huu_ne, List.getLast?_eq_some_getLast huu_ne,
      List.getLast_append_of_ne_nil _ hu_ne, List.getLast?_append_of_ne_nil _ (by simp),
      List.getLast?_singleton] at h1
    rw [← Option.some.inj h1]
    exact (List.dropLast_append_getLast hu_ne).symm
  have hconcat : (p ++ u' ++ [x] ++ u') ++ [x] = w ++ [x] := by
    simpa [List.append_assoc, ← hu_last] using hw_eq
  have hdrop := congrArg List.dropLast hconcat
  rw [List.dropLast_concat, List.dropLast_concat] at hdrop
  have hred_idx : (p ++ u').length < w.length := by
    have h1 := congrArg List.length hdrop
    simp only [List.length_append, List.length_cons, List.length_nil] at h1
    have hpu' : (p ++ u').length = p.length + u'.length := List.length_append
    have hu'_pos : 1 ≤ u'.length := List.length_pos_of_ne_nil hu'_ne
    omega
  have hred_sq : (u' ++ u') <:+: reduceAt w (p ++ u').length := by
    refine ⟨p, [], ?_⟩
    have hw_split : w = (p ++ u') ++ x :: u' := by rw [← hdrop]; simp [List.append_assoc]
    have heq_len : (p ++ u').length + 1 - (p ++ u').length = 1 := by omega
    rw [hw_split, reduceAt_eq_take_append_drop, List.take_left, List.drop_append,
      List.drop_of_length_le (Nat.le_succ _), List.nil_append, heq_len]
    simp [List.append_assoc]
  exact hw.isSquareFree_reduceAt hred_idx u' hu'_ne hred_sq

private lemma isSquare_of_suffix_not_isSquareFree {w : List α} (hw : IsSteady w) (x : α)
    (hnot : ¬ IsSteady (w ++ [x])) :
    IsSquareWord ((w ++ [x]).drop (w.length + 1 - 2)) ∨
      ∃ r < w.length, ∃ u : List α, u ≠ [] ∧
        ((reduceAt w r).drop ((reduceAt w r).length - (2 * u.length - 1)) ++ [x]) = u ++ u := by
  by_cases hsf : (w ++ [x]).IsSquareFree
  · have hred : ∃ r < (w ++ [x]).length, ¬ (reduceAt (w ++ [x]) r).IsSquareFree := by
      by_contra! hall
      exact hnot (isSteady_iff.mpr ⟨hsf, hall⟩)
    rcases hred with ⟨r, hr, hns⟩
    have hr_lt : r < w.length := by
      rcases lt_or_eq_of_le (show r ≤ w.length by simp at hr; omega) with hlt | rfl
      · exact hlt
      · exfalso
        have hdel : reduceAt (w ++ [x]) w.length = w := by
          rw [reduceAt_eq_take_append_drop, List.take_left, List.drop_append,
            List.drop_of_length_le (Nat.le_succ _), List.nil_append,
            show w.length + 1 - w.length = 1 by omega]
          simp
        rw [hdel] at hns
        exact hns hw.isSquareFree
    have hred_eq : reduceAt (w ++ [x]) r = reduceAt w r ++ [x] := by
      rw [reduceAt_apply, reduceAt_apply, List.eraseIdx_append_of_lt_length hr_lt]
    rw [hred_eq] at hns
    have hsf_r : (reduceAt w r).IsSquareFree := hw.isSquareFree_reduceAt hr_lt
    simp only [List.isSquareFree_iff, not_forall, Classical.not_not] at hns
    rcases hns with ⟨u, hu, l, r', hlr⟩
    have hr'_nil : r' = [] := by
      by_contra hr'_ne
      have hd := congrArg List.dropLast hlr
      rw [List.dropLast_append_of_ne_nil hr'_ne, List.dropLast_concat] at hd
      exact hsf_r u hu ⟨l, r'.dropLast, by simpa [List.append_assoc] using hd⟩
    subst hr'_nil
    rw [List.append_nil] at hlr
    have hlen_u_pos : 1 ≤ u.length := List.length_pos_of_ne_nil hu
    have hlen_l : l.length = (reduceAt w r).length - (2 * u.length - 1) := by
      have := congrArg List.length hlr
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    have h2u_le : 2 * u.length ≤ (reduceAt w r).length + 1 := by
      have := congrArg List.length hlr
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    right
    refine ⟨r, hr_lt, u, hu, ?_⟩
    have hd := congrArg (List.drop l.length) hlr
    rw [List.drop_left, List.drop_append_of_le_length (by omega), hlen_l] at hd
    exact hd.symm
  · left
    simp only [List.isSquareFree_iff, not_forall, Classical.not_not] at hsf
    rcases hsf with ⟨u, hu, l, r', hlr⟩
    have hr'_nil : r' = [] := by
      by_contra hr'_ne
      have hd := congrArg List.dropLast hlr
      rw [List.dropLast_append_of_ne_nil hr'_ne, List.dropLast_concat] at hd
      exact hw.isSquareFree u hu ⟨l, r'.dropLast, by simpa [List.append_assoc] using hd⟩
    subst hr'_nil
    rw [List.append_nil] at hlr
    have hu_len1 : u.length = 1 := by
      by_contra hu_ne1
      have hu2 : 2 ≤ u.length := by have := List.length_pos_of_ne_nil hu; omega
      exact false_of_suffix_square_of_take hw hu2 (by simpa [List.append_assoc] using hlr)
    have hlen_w : 1 ≤ w.length := by
      have := congrArg List.length hlr
      simp only [List.length_append, List.length_cons, List.length_nil, hu_len1] at this
      omega
    have hlen_l : l.length = w.length + 1 - 2 := by
      have := congrArg List.length hlr
      simp only [List.length_append, List.length_cons, List.length_nil, hu_len1] at this
      omega
    have hd := congrArg (List.drop l.length) hlr
    rw [List.drop_left, hlen_l] at hd
    rw [← hd]
    exact ⟨u, hu, rfl⟩

private lemma exists_witness_of_mem_failedExtensions {A : ℕ → Finset α} {n : ℕ} {f : List α}
    (hf : f ∈ failedExtensions A n) :
    ∃ j : ℕ, 1 ≤ j ∧
      (j = 1 ∧ IsSquareWord (f.drop (f.length - 2)) ∨
        2 * j + 1 ≤ f.length ∧ isSuffixSquareReducibleAt f j) := by
  have hf_mem := mem_failedExtensions_iff.mp hf
  have hlen_f : f.length = n + 1 := hf_mem.1.1
  have hw : f.take n ∈ steadyListWords A n := hf_mem.2.1
  have hst_w : IsSteady (f.take n) := (mem_steadyListWords_iff.mp hw).2
  have hlen_w : (f.take n).length = n := List.length_take_of_le (by omega)
  have hf_eq : f = f.take n ++ [f[n]'(by omega)] := suffix_take_append_getLast hlen_f
  have hnot_st : ¬ IsSteady (f.take n ++ [f[n]'(by omega)]) :=
    fun hst ↦ hf_mem.2.2 (by rwa [hf_eq])
  rcases isSquare_of_suffix_not_isSquareFree hst_w (f[n]'(by omega)) hnot_st with hsq2 | hred
  · refine ⟨1, le_rfl, Or.inl ⟨rfl, ?_⟩⟩
    have hdrop_eq : f.drop (f.length - 2) = (f.take n ++ [f[n]'(by omega)]).drop (n + 1 - 2) := by
      rw [← hf_eq, hlen_f]
    have hlen_sub : n + 1 - 2 = (f.take n).length + 1 - 2 := by rw [hlen_w]
    rw [hdrop_eq, hlen_sub]
    exact hsq2
  · rcases hred with ⟨r, hr_lt, u, hu_ne, hu_eq⟩
    let j := u.length
    have hj_pos : 1 ≤ j := List.length_pos_of_ne_nil hu_ne
    have hlen_red : (reduceAt (f.take n) r).length = n - 1 := by
      rw [reduceAt_apply, List.length_eraseIdx_of_lt hr_lt, hlen_w]
    have hlen_u2 : 2 * j ≤ (reduceAt (f.take n) r).length + 1 := by
      have := congrArg List.length hu_eq
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_drop] at this
      omega
    have h2j1 : 2 * j + 1 ≤ f.length := by omega
    by_cases hstart : f.length - (2 * j + 1) ≤ r
    · refine ⟨j, hj_pos, Or.inr ⟨h2j1, ?_⟩⟩
      let m := f.length - (2 * j + 1)
      let s := f.drop m
      refine ⟨r - m, by omega, ?_⟩
      have hs_eq : s = (f.take n).drop m ++ [f[n]'(by omega)] := by
        dsimp only [s]; conv_lhs => rw [hf_eq]
        rw [List.drop_append_of_le_length (by rw [hlen_w]; omega)]
      have hred_s :
          reduceAt s (r - m) = reduceAt ((f.take n).drop m) (r - m) ++ [f[n]'(by omega)] := by
        rw [hs_eq, reduceAt_apply, reduceAt_apply, List.eraseIdx_append_of_lt_length]
        rw [List.length_drop, hlen_w]; omega
      have hdrop_red : reduceAt ((f.take n).drop m) (r - m) = (reduceAt (f.take n) r).drop m :=
        reduceAt_drop_of_le hstart
      have hm_eq : m = (reduceAt (f.take n) r).length - (2 * j - 1) := by
        rw [hlen_red]; dsimp [m]; omega
      rw [hred_s, hdrop_red, hm_eq, hu_eq]
      exact ⟨u, hu_ne, rfl⟩
    · have hdrop_eq :
          (reduceAt (f.take n) r).drop ((reduceAt (f.take n) r).length - (2 * j - 1)) =
            (f.take n).drop (n - (2 * j - 1)) := by
        rw [hlen_red, show n - 1 - (2 * j - 1) = n - (2 * j - 1) - 1 by omega]
        exact drop_reduceAt_of_le (by omega) (by rw [hlen_w]; omega)
      have hsq_w : ((f.take n).drop (n - (2 * j - 1)) ++ [f[n]'(by omega)]) = u ++ u := by
        rwa [← hdrop_eq]
      rcases eq_or_lt_of_le hj_pos with hj1 | hj2
      · refine ⟨1, le_rfl, Or.inl ⟨rfl, ?_⟩⟩
        have hdrop2 : f.drop (f.length - 2) = u ++ u := by
          have h1 : f.drop (f.length - 2) =
              (f.take n ++ [f[n]'(by omega)]).drop (n + 1 - 2) := by
            rw [← hf_eq, hlen_f]
          rw [h1, List.drop_append_of_le_length (by rw [hlen_w]; omega),
            show n + 1 - 2 = n - (2 * j - 1) by omega]
          exact hsq_w
        rw [hdrop2]
        exact ⟨u, hu_ne, rfl⟩
      · exfalso
        have htake_eq : (f.take n).take (n - (2 * j - 1)) ++ (u ++ u) =
            f.take n ++ [f[n]'(by omega)] := by
          rw [← hsq_w, ← List.append_assoc, List.take_append_drop]
        exact false_of_suffix_square_of_take hst_w hj2 htake_eq

private lemma failMinHalfLen_spec {A : ℕ → Finset α} {n : ℕ} {f : List α}
    (hf : f ∈ failedExtensions A n) :
    let j := failMinHalfLen f
    1 ≤ j ∧
      (j = 1 ∧ IsSquareWord (f.drop (f.length - 2)) ∨
        2 * j + 1 ≤ f.length ∧ isSuffixSquareReducibleAt f j) ∧
      ∀ k : ℕ, 1 ≤ k → k < j →
        ¬ (k = 1 ∧ IsSquareWord (f.drop (f.length - 2)) ∨
            2 * k + 1 ≤ f.length ∧ isSuffixSquareReducibleAt f k) := by
  classical
  have hex := exists_witness_of_mem_failedExtensions hf
  unfold failMinHalfLen
  simp only [hex, ↓reduceDIte]
  have hspec := Nat.find_spec hex
  refine ⟨hspec.1, hspec.2, fun k hk1 hkj hpred ↦ ?_⟩
  exact Nat.find_min hex hkj ⟨hk1, hpred⟩

private lemma failMinHalfLen_le_succ {A : ℕ → Finset α} {n : ℕ} {f : List α}
    (hf : f ∈ failedExtensions A n) : failMinHalfLen f ≤ n + 1 := by
  have hlen : f.length = n + 1 := (mem_failedExtensions_iff.mp hf).1.1
  obtain ⟨_, hcase, _⟩ := failMinHalfLen_spec hf
  rcases hcase with ⟨hj1, _⟩ | ⟨h2j, _⟩ <;> omega

/-- Every failed extension of length `n + 1` belongs to `failPart A n j` for a unique `j` in
`1 .. n + 1`. -/
theorem failedExtensions_eq_biUnion_failPart (A : ℕ → Finset α) (n : ℕ) [DecidableEq α] :
    failedExtensions A n = (Finset.Icc 1 (n + 1)).biUnion (failPart A n) := by
  ext f
  simp only [Finset.mem_biUnion, Finset.mem_Icc, failPart, Finset.mem_filter]
  constructor
  · intro hf
    exact ⟨failMinHalfLen f, ⟨(failMinHalfLen_spec hf).1, failMinHalfLen_le_succ hf⟩, hf, rfl⟩
  · rintro ⟨_, _, hf, _⟩
    exact hf

/-- Counting decomposition of `failedExtensionCount A n` over the partition `failPart A n j`. -/
theorem failedExtensionCount_eq_sum_failPart (A : ℕ → Finset α) (n : ℕ) :
    failedExtensionCount A n = ∑ j ∈ Finset.Icc 1 (n + 1), (failPart A n j).card := by
  classical
  rw [failedExtensionCount, failedExtensions_eq_biUnion_failPart]
  refine Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ ?_
  simp only [failPart, Finset.mem_filter] at hf₁ hf₂
  exact hne (hf₁.2.symm.trans hf₂.2)

/-- For `2 ≤ j` and `n < 2 * j`, `failPart A n j` is empty. -/
theorem failPart_eq_empty_of_lt {A : ℕ → Finset α} {n j : ℕ} (hj : 2 ≤ j) (hn : n < 2 * j) :
    failPart A n j = ∅ := by
  classical
  ext f
  simp only [failPart, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hf hmin
  have hlen : f.length = n + 1 := (mem_failedExtensions_iff.mp hf).1.1
  obtain ⟨_, hcase, _⟩ := failMinHalfLen_spec hf
  rw [hmin] at hcase
  rcases hcase with ⟨rfl, _⟩ | ⟨h2j, _⟩ <;> omega

end PartitionStructure

section PerPartBounds

variable {α : Type*}

private lemma steadyListCountInt_cast_sub (A : ℕ → Finset α) {n m : ℕ} (hmn : m ≤ n) :
    steadyListCountInt A ((n : ℤ) - m) = steadyListCount A (n - m) := by
  unfold steadyListCountInt; split_ifs <;> [omega; (congr 1; omega)]

private lemma steadyListCountInt_eq_zero_of_neg {A : ℕ → Finset α} {k : ℤ} (hk : k < 0) :
    steadyListCountInt A k = 0 := by unfold steadyListCountInt; simp [hk]

private def extLast (w : List α) : List α :=
  match w.getLast? with | some a => w ++ [a] | none => w

private def extPenult (w : List α) : List α :=
  match w.dropLast.getLast? with | some a => w ++ [a] | none => w

private def extTwoBack (w : List α) : List α :=
  match w[w.length - 3]?, w[w.length - 2]? with | some a, some b => w ++ [a, b] | _, _ => w

private def extCaseA (j r : ℕ) (w : List α) : List α :=
  w ++ reduceAt (w.drop (w.length - (j + 1))) r

private def extCaseB0 (j : ℕ) (w : List α) : List α :=
  w ++ (w.drop (w.length - (j + 1))).take j

private def extCaseB1 (j : ℕ) (w : List α) : List α :=
  w ++ (w.drop (w.length - (j + 1))).take (j - 1)

private def extCaseB2 (j p : ℕ) (w : List α) (x : α) : List α :=
  let suf := w.drop (w.length - (j + 1))
  w ++ (suf.drop 1).take (p - 1) ++ [x] ++ (suf.drop p).take (j - p)

private lemma false_of_suffix_square_of_isSteady {f : List α} {n : ℕ} (hf_len : f.length = n + 1)
    (hw : IsSteady (f.take n)) {u : List α} (hu2 : 2 ≤ u.length)
    (hsuf : f.drop (f.length - 2 * u.length) = u ++ u) (_hle : 2 * u.length ≤ f.length) :
    False := by
  have hf_eq : f = f.take n ++ [f[n]'(by omega)] := suffix_take_append_getLast hf_len
  have htake : f.take (f.length - 2 * u.length) ++ (u ++ u) =
      f.take n ++ [f[n]'(by omega)] := by
    rw [← hsuf, List.take_append_drop, ← hf_eq]
  exact false_of_suffix_square_of_take hw hu2 htake

/-- Bound on `D_1`: `(failPart A n 1).card ≤ 2 * steadyListCount A n`. -/
theorem card_failPart_one (A : ℕ → Finset α) (n : ℕ) :
    (failPart A n 1).card ≤ 2 * steadyListCount A n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hemp : failPart A 0 1 = ∅ := by
      simp [failPart, failedExtensions_zero]
    rw [hemp, Finset.card_empty]
    omega
  · have hsub : failPart A n 1 ⊆
        (steadyListWords A n).image extLast ∪ (steadyListWords A n).image extPenult := by
      intro f hf
      simp only [failPart, Finset.mem_filter] at hf
      rcases hf with ⟨hf_mem, hmin⟩
      have hlen_f : f.length = n + 1 := (mem_failedExtensions_iff.mp hf_mem).1.1
      have hw : f.take n ∈ steadyListWords A n := (mem_failedExtensions_iff.mp hf_mem).2.1
      have hlen_w : (f.take n).length = n := List.length_take_of_le (by omega)
      have hf_eq : f = f.take n ++ [f[n]'(by omega)] := suffix_take_append_getLast hlen_f
      obtain ⟨_, hcase, _⟩ := failMinHalfLen_spec hf_mem
      rw [hmin] at hcase
      have hlast : (f.take n).getLast? = some ((f.take n)[n - 1]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)),
          List.getLast_eq_getElem]
        simp [hlen_w]
      have hfn_cases : f[n]'(by omega) = (f.take n)[n - 1]'(by omega) ∨
          ∃ _ : 2 ≤ n, f[n]'(by omega) = (f.take n)[n - 2]'(by omega) := by
        rcases hcase with ⟨_, u, hu_ne, hu_sq⟩ | ⟨hlen3, r, hr2, u, hu_ne, hu_sq⟩
        · have hsq2 : IsSquareWord [f[n - 1]'(by omega), f[n]'(by omega)] := by
            have hd2 : f.drop (n - 1) = [f[n - 1]'(by omega), f[n]'(by omega)] := by
              rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
                List.drop_eq_nil_of_le (by omega)]
              simp only [show n - 1 + 1 = n by omega]
            rw [← hd2, ← show f.drop (f.length - 2) = f.drop (n - 1) by congr 1; omega]
            exact ⟨u, hu_ne, hu_sq⟩
          left
          rw [(isSquareWord_pair_iff.mp hsq2).symm, List.getElem_take]
        · have hn2 : 2 ≤ n := by omega
          let s := f.drop (n - 2)
          have hs_drop : f.drop (f.length - 3) = s := by dsimp [s]; congr 1; omega
          have hs_eq : s = [f[n - 2]'(by omega), f[n - 1]'(by omega), f[n]'(by omega)] := by
            dsimp [s]
            rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
              List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
            simp only [show n - 2 + 1 = n - 1 by omega, show n - 1 + 1 = n by omega]
          have hs_red : IsSquareWord (reduceAt s r) := by rw [← hs_drop]; exact ⟨u, hu_ne, hu_sq⟩
          rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
          · have heq : IsSquareWord [f[n - 1]'(by omega), f[n]'(by omega)] := by
              simpa [s, hs_eq, reduceAt_apply] using hs_red
            left; rw [(isSquareWord_pair_iff.mp heq).symm, List.getElem_take]
          · have heq : IsSquareWord [f[n - 2]'(by omega), f[n]'(by omega)] := by
              simpa [s, hs_eq, reduceAt_apply] using hs_red
            right; refine ⟨hn2, ?_⟩
            rw [(isSquareWord_pair_iff.mp heq).symm, List.getElem_take]
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases hfn_cases with h1 | ⟨hn2, h2⟩
      · left; exact ⟨f.take n, hw, by dsimp [extLast]; rw [hlast, ← h1]; exact hf_eq.symm⟩
      · right
        refine ⟨f.take n, hw, ?_⟩
        have hdrop_last : (f.take n).dropLast.getLast? = some ((f.take n)[n - 2]'(by omega)) := by
          rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by simp [hlen_w]; omega)),
            List.getLast_eq_getElem, List.getElem_dropLast]
          congr 2; rw [List.length_dropLast, hlen_w]; omega
        dsimp [extPenult]
        rw [hdrop_last, ← h2]
        exact hf_eq.symm
    calc (failPart A n 1).card
        ≤ ((steadyListWords A n).image extLast ∪
            (steadyListWords A n).image extPenult).card := Finset.card_le_card hsub
      _ ≤ ((steadyListWords A n).image extLast).card +
            ((steadyListWords A n).image extPenult).card := Finset.card_union_le _ _
      _ ≤ (steadyListWords A n).card + (steadyListWords A n).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * steadyListCount A n := by rw [steadyListCount, two_mul]

/-- Bound on `D_2`: `(failPart A n 2).card ≤ steadyListCountInt A ((n : ℤ) - 1)`. -/
theorem card_failPart_two (A : ℕ → Finset α) (n : ℕ) :
    (failPart A n 2).card ≤ steadyListCountInt A ((n : ℤ) - 1) := by
  classical
  by_cases hn4 : n < 4
  · rw [failPart_eq_empty_of_lt (by omega) (by omega), Finset.card_empty]
    exact Nat.zero_le _
  · have hn_ge4 : 4 ≤ n := Nat.le_of_not_lt hn4
    have hsub : failPart A n 2 ⊆ (steadyListWords A (n - 1)).image extTwoBack := by
      intro f hf
      simp only [failPart, Finset.mem_filter] at hf
      rcases hf with ⟨hf_mem, hmin⟩
      have hf_spec := mem_failedExtensions_iff.mp hf_mem
      have hlen_f : f.length = n + 1 := hf_spec.1.1
      have hw_mem : f.take n ∈ steadyListWords A n := hf_spec.2.1
      have hst_w : IsSteady (f.take n) := (mem_steadyListWords_iff.mp hw_mem).2
      have hu_mem : f.take (n - 1) ∈ steadyListWords A (n - 1) := by
        rw [show f.take (n - 1) = (f.take n).take (n - 1) from
          by rw [List.take_take, Nat.min_eq_left (by omega)]]
        exact take_le_mem_steadyListWords (by omega) hw_mem
      have hlen_u : (f.take (n - 1)).length = n - 1 := List.length_take_of_le (by omega)
      obtain ⟨_, hcase, hnot⟩ := failMinHalfLen_spec hf_mem
      rw [hmin] at hcase hnot
      have hne_2_0 : f[n - 2]'(by omega) ≠ f[n]'(by omega) := by
        intro heq
        apply hnot 1 (by omega) (by omega)
        refine Or.inr ⟨by rw [hlen_f]; omega, 1, by omega, ?_⟩
        have hs1 : f.drop (f.length - (2 * 1 + 1)) =
            [f[n - 2]'(by omega), f[n - 1]'(by omega), f[n]'(by omega)] := by
          rw [show f.length - (2 * 1 + 1) = n - 2 by omega,
            List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
            List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
          simp only [show n - 2 + 1 = n - 1 by omega, show n - 1 + 1 = n by omega]
        rw [hs1, reduceAt_apply]
        exact ⟨[f[n]'(by omega)], List.cons_ne_nil _ _, by simp [heq]⟩
      rcases hcase with ⟨h21, _⟩ | ⟨_, r, hr4, v, hv_ne, hv_sq⟩
      · omega
      · let s := f.drop (n - 4)
        have hv_sq' : reduceAt s r = v ++ v := by
          rwa [show f.drop (f.length - (2 * 2 + 1)) = s by dsimp [s]; congr 1; omega] at hv_sq
        have hs_eq : s = [f[n - 4]'(by omega), f[n - 3]'(by omega), f[n - 2]'(by omega),
            f[n - 1]'(by omega), f[n]'(by omega)] := by
          dsimp [s]
          rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
            List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
            List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
          simp only [show n - 4 + 1 = n - 3 by omega, show n - 3 + 1 = n - 2 by omega,
            show n - 2 + 1 = n - 1 by omega, show n - 1 + 1 = n by omega]
        have hred_len : (reduceAt s r).length = 4 := by
          rw [reduceAt_apply, List.length_eraseIdx_of_lt (by rw [hs_eq]; simp; omega), hs_eq]
          simp
        have hv_len : v.length = 2 := by
          have h1 := congrArg List.length hv_sq'
          rw [hred_len, List.length_append] at h1; omega
        have hv_eq_elem : (reduceAt s r)[0]'(by omega) = (reduceAt s r)[2]'(by omega) ∧
            (reduceAt s r)[1]'(by omega) = (reduceAt s r)[3]'(by omega) := by
          obtain ⟨a, b, hv_ab⟩ := List.length_eq_two.mp hv_len
          simp only [hv_sq', hv_ab, List.cons_append, List.nil_append, List.getElem_cons_zero,
            List.getElem_cons_succ, and_self]
        have hf_match : f[n - 1]'(by omega) = f[n - 4]'(by omega) ∧
            f[n]'(by omega) = f[n - 3]'(by omega) := by
          rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
          · exfalso
            simp only [s, hs_eq, reduceAt_apply, List.eraseIdx_zero, List.tail_cons,
              List.getElem_cons_succ, List.getElem_cons_zero] at hv_eq_elem
            exact hne_2_0 hv_eq_elem.2
          · exfalso; simp only [s, hs_eq, reduceAt_apply, List.eraseIdx_cons_succ,
              List.eraseIdx_zero, List.tail_cons, List.getElem_cons_succ,
              List.getElem_cons_zero] at hv_eq_elem
            exact hne_2_0 hv_eq_elem.2
          · simp only [s, hs_eq, reduceAt_apply, List.eraseIdx_cons_succ, List.eraseIdx_zero,
              List.tail_cons, List.getElem_cons_succ, List.getElem_cons_zero] at hv_eq_elem
            exact ⟨hv_eq_elem.1.symm, hv_eq_elem.2.symm⟩
          · exfalso; simp only [s, hs_eq, reduceAt_apply, List.eraseIdx_cons_succ,
              List.eraseIdx_zero, List.tail_cons, List.getElem_cons_succ,
              List.getElem_cons_zero] at hv_eq_elem
            have hneq := hst_w.ne_getElem_add_two (i := n - 4) (by rw [List.length_take]; omega)
            rw [List.getElem_take, List.getElem_take] at hneq
            simp_rw [show n - 4 + 2 = n - 2 by omega] at hneq
            exact hneq hv_eq_elem.1
        rw [Finset.mem_image]
        refine ⟨f.take (n - 1), hu_mem, ?_⟩
        have hget3 : (f.take (n - 1))[(f.take (n - 1)).length - 3]? =
            some (f[n - 4]'(by omega)) := by
          rw [List.getElem?_eq_getElem (by rw [hlen_u]; omega), List.getElem_take]
          congr 2; rw [hlen_u]; omega
        have hget2 : (f.take (n - 1))[(f.take (n - 1)).length - 2]? =
            some (f[n - 3]'(by omega)) := by
          rw [List.getElem?_eq_getElem (by rw [hlen_u]; omega), List.getElem_take]
          congr 2; rw [hlen_u]; omega
        dsimp [extTwoBack]
        rw [hget3, hget2]
        dsimp only
        have hdrop_n1 : f.drop (n - 1) = [f[n - 1]'(by omega), f[n]'(by omega)] := by
          rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
            List.drop_eq_nil_of_le (by omega)]
          simp only [show n - 1 + 1 = n by omega]
        rw [← hf_match.1, ← hf_match.2, ← hdrop_n1, List.take_append_drop]
    have hc1 : (n : ℤ) - 1 = (n : ℤ) - (1 : ℕ) := by norm_num
    rw [hc1, steadyListCountInt_cast_sub A (by omega), steadyListCount]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Bound on `D_j` for `j ≥ 3`:
`(failPart A n j).card ≤ C_{n+2-j} + (8 * j - 22) * C_{n+1-j}`. -/
theorem card_failPart_ge_three {A : ℕ → Finset α} (hA : ∀ i, (A i).card = 7) {n j : ℕ}
    (hj : 3 ≤ j) :
    (failPart A n j).card ≤
      steadyListCountInt A ((n : ℤ) + 2 - j) +
        (8 * j - 22) * steadyListCountInt A ((n : ℤ) + 1 - j) := by
  classical
  by_cases hn2j : n < 2 * j
  · rw [failPart_eq_empty_of_lt (by omega) hn2j, Finset.card_empty]
    exact Nat.zero_le _
  · have h2jn : 2 * j ≤ n := Nat.le_of_not_lt hn2j
    let setA : Finset (List α) :=
      (Finset.Icc 2 (j - 1)).biUnion fun r ↦
        (steadyListWords A (n + 1 - j)).image (extCaseA j r)
    let setB0 : Finset (List α) := (steadyListWords A (n + 1 - j)).image (extCaseB0 j)
    let setB1 : Finset (List α) := (steadyListWords A (n + 2 - j)).image (extCaseB1 j)
    let setB2 : Finset (List α) :=
      (Finset.Icc 2 (j - 2)).biUnion fun p ↦
        (steadyListWords A (n + 1 - j)).biUnion fun w ↦
          (A (n + p - j)).image (extCaseB2 j p w)
    have hsub : failPart A n j ⊆ setA ∪ setB0 ∪ setB1 ∪ setB2 := by
      intro f hf
      simp only [failPart, Finset.mem_filter] at hf
      rcases hf with ⟨hf_mem, hmin⟩
      have hf_spec := mem_failedExtensions_iff.mp hf_mem
      have hlen_f : f.length = n + 1 := hf_spec.1.1
      have hw_mem : f.take n ∈ steadyListWords A n := hf_spec.2.1
      have hst_w : IsSteady (f.take n) := (mem_steadyListWords_iff.mp hw_mem).2
      have hf_elem : ∀ i : Fin (n + 1), f[i.val]'(by omega) ∈ A i.val := hf_spec.1.2
      obtain ⟨_, hcase, hnot⟩ := failMinHalfLen_spec hf_mem
      rw [hmin] at hcase hnot
      rcases hcase with ⟨hj1, _⟩ | ⟨_, r, hr2j, u, hu_ne, hu_sq⟩
      · omega
      · let s := f.drop (n - 2 * j)
        have hm_eq : f.length - (2 * j + 1) = n - 2 * j := by rw [hlen_f]; omega
        have hs_drop : f.drop (f.length - (2 * j + 1)) = s := by dsimp [s]; rw [hm_eq]
        have hu_sq' : reduceAt s r = u ++ u := by rwa [← hs_drop]
        have hs_len : s.length = 2 * j + 1 := by simp [s, hlen_f]; omega
        have hsr_lt : r < s.length := by omega
        have hu_len : u.length = j := by
          have h1 := congrArg List.length hu_sq'
          have hred_len : (reduceAt s r).length = 2 * j := by
            rw [reduceAt_apply, List.length_eraseIdx_of_lt hsr_lt, hs_len]
            omega
          rw [hred_len, List.length_append] at h1
          omega
        have hw0_mem : f.take (n + 1 - j) ∈ steadyListWords A (n + 1 - j) := by
          have htake_eq : f.take (n + 1 - j) = (f.take n).take (n + 1 - j) := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [htake_eq]
          exact take_le_mem_steadyListWords (by omega) hw_mem
        have hlen_w0 : (f.take (n + 1 - j)).length = n + 1 - j :=
          List.length_take_of_le (by omega)
        have hs_split : s = s.take r ++ s[r]'hsr_lt :: s.drop (r + 1) := by
          conv_lhs => rw [← List.take_append_drop r s, List.drop_eq_getElem_cons hsr_lt]
        have hred_s_eq : s.take r ++ s.drop (r + 1) = u ++ u := by
          rwa [← reduceAt_eq_take_append_drop]
        have hlen_sr : (s.take r).length = r := List.length_take_of_le (by omega)
        have split_of_s : ∀ {L R : List α} {k : ℕ},
            s = L ++ R → L.length = j + 1 → L.length + (n - 2 * j) = k → j + 1 ≤ k → k ≤ n →
            f.take k = f.take (n - 2 * j) ++ L ∧ f.drop k = R ∧
              (f.take k).drop ((f.take k).length - (j + 1)) = L := by
          intro L R k hsL hL_len hLk hjk hkn
          have h1 : f = (f.take (n - 2 * j) ++ L) ++ R := by
            have htd := (List.take_append_drop (n - 2 * j) f).symm
            change f = f.take (n - 2 * j) ++ s at htd
            rw [hsL] at htd
            simpa only [List.append_assoc] using htd
          have hk_len : (f.take (n - 2 * j) ++ L).length = k := by
            rw [List.length_append, List.length_take_of_le (by omega)]
            omega
          have htake : f.take k = f.take (n - 2 * j) ++ L := by
            conv_lhs => rw [h1]; exact List.take_left' hk_len
          have hdrop : f.drop k = R := by
            conv_lhs => rw [h1, ← htake]; exact List.drop_left' (by rw [List.length_take]; omega)
          have hdrop_k : (f.take k).drop ((f.take k).length - (j + 1)) = L := by
            have hlen_tk : (f.take k).length = k := List.length_take_of_le (by omega)
            have hlen_sub : (f.take (n - 2 * j)).length = k - (j + 1) := by
              rw [List.length_take_of_le (by omega)]; omega
            rw [hlen_tk]
            conv_lhs => rw [htake]
            exact List.drop_left' hlen_sub
          exact ⟨htake, hdrop, hdrop_k⟩
        rcases lt_or_ge r j with hr_lt | hr_ge
        · let P := u.take r
          let Q := u.drop r
          have hP_len : P.length = r := List.length_take_of_le (by omega)
          have hQ_len : Q.length = j - r := by simp [Q, hu_len]
          have hPQ : P ++ Q = u := List.take_append_drop r u
          have hs_take_r : s.take r = P := by
            have h1 := congrArg (List.take r) hred_s_eq
            rw [List.take_left' hlen_sr, List.take_append_of_le_length (by omega)] at h1
            exact h1
          have hs_drop_r : s.drop (r + 1) = Q ++ (P ++ Q) := by
            have h1 := congrArg (List.drop r) hred_s_eq
            rw [List.drop_left' hlen_sr, List.drop_append_of_le_length (by omega),
              ← hPQ] at h1
            simpa [Q, List.drop_append, hPQ, hP_len] using h1
          have hs_form : s = P ++ [s[r]'hsr_lt] ++ Q ++ (P ++ Q) := by
            conv_lhs => rw [hs_split, hs_take_r, hs_drop_r]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          have hr_ge2 : 2 ≤ r := by
            by_contra hr_lt2
            rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
            · have hs_drop1 : s.drop 1 = u ++ u := by
                simpa [P, Q, hPQ, List.take_zero] using hs_drop_r
              have hf_suf : f.drop (f.length - 2 * u.length) = u ++ u := by
                have h1 : f.drop (f.length - 2 * u.length) = s.drop 1 := by
                  dsimp [s]; rw [List.drop_drop, hlen_f, hu_len]; congr 1; omega
                rw [h1, hs_drop1]
              exact false_of_suffix_square_of_isSteady hlen_f hst_w (by omega) hf_suf
                (by rw [hlen_f, hu_len]; omega)
            · apply hnot (j - 1) (by omega) (by omega)
              refine Or.inr ⟨by rw [hlen_f]; omega, j - 1, by omega, ?_⟩
              have hdrop2 : f.drop (f.length - (2 * (j - 1) + 1)) = s.drop 2 := by
                dsimp [s]; rw [List.drop_drop, hlen_f]; congr 1; omega
              obtain ⟨a0, ha0⟩ := List.length_eq_one_iff.mp (show P.length = 1 by omega)
              have hs2 : s = [a0, s[1]'hsr_lt] ++ Q ++ ([a0] ++ Q) := by
                conv_lhs => rw [hs_form]
                rw [ha0]
                simp only [List.cons_append, List.nil_append]
              have hs_d2 : s.drop 2 = Q ++ [a0] ++ Q := by
                have hlen_p2 : ([a0, s[1]'hsr_lt] : List α).length = 2 := rfl
                conv_lhs => rw [hs2]
                rw [List.append_assoc [a0, s[1]'hsr_lt], List.drop_left' hlen_p2]
                simp only [List.append_assoc]
              have hred_idx_q : reduceAt (Q ++ [a0] ++ Q) (j - 1) = Q ++ Q := by
                rw [reduceAt_eq_take_append_drop]
                have hlen_q : Q.length = j - 1 := by omega
                have ht : (Q ++ [a0] ++ Q).take (j - 1) = Q := by
                  rw [List.append_assoc, List.take_left' hlen_q]
                have hd : (Q ++ [a0] ++ Q).drop (j - 1 + 1) = Q := by
                  rw [List.append_assoc, List.drop_append, hlen_q,
                    List.drop_of_length_le (by omega), List.nil_append,
                    show j - 1 + 1 - (j - 1) = 1 by omega]
                  rfl
                rw [ht, hd]
              rw [hdrop2, hs_d2, hred_idx_q]
              exact ⟨Q, List.ne_nil_of_length_pos (by omega), rfl⟩
          have hf_pref_suf := split_of_s (L := P ++ [s[r]'hsr_lt] ++ Q) (R := P ++ Q)
            (k := n + 1 - j) (by simpa [List.append_assoc] using hs_form)
            (by simp [hP_len, hQ_len]; omega) (by simp [hP_len, hQ_len]; omega)
            (by omega) (by omega)
          have hred_ext : extCaseA j r (f.take (n + 1 - j)) = f := by
            dsimp [extCaseA]
            have hred_pq : reduceAt (P ++ [s[r]'hsr_lt] ++ Q) r = P ++ Q := by
              rw [List.append_assoc, reduceAt_eq_take_append_drop, List.take_left' hP_len,
                List.drop_append, hP_len, List.drop_of_length_le (by omega), List.nil_append,
                Nat.add_sub_cancel_left]
              rfl
            rw [hf_pref_suf.2.2, hred_pq, ← hf_pref_suf.2.1, List.take_append_drop]
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
          rw [Finset.mem_biUnion]
          exact ⟨r, Finset.mem_Icc.mpr ⟨hr_ge2, by omega⟩,
            Finset.mem_image.mpr ⟨f.take (n + 1 - j), hw0_mem, hred_ext⟩⟩
        · let p := r - j
          have hp_lt : p < j := by omega
          let P := u.take p
          let Q := u.drop p
          have hP_len : P.length = p := List.length_take_of_le (by omega)
          have hQ_len : Q.length = j - p := by simp [Q, hu_len]
          have hPQ : P ++ Q = u := List.take_append_drop p u
          have hs_take_r : s.take r = u ++ P := by
            have h1 := congrArg (List.take r) hred_s_eq
            have hu_t : u.take r = u := List.take_of_length_le (by rw [hu_len]; omega)
            have hsub : r - u.length = p := by rw [hu_len]
            rw [List.take_left' hlen_sr, List.take_append, hu_t, hsub] at h1
            exact h1
          have hs_drop_r : s.drop (r + 1) = Q := by
            have h1 := congrArg (List.drop r) hred_s_eq
            have hu_d : u.drop r = [] := List.drop_eq_nil_of_le (by rw [hu_len]; omega)
            have hsub : r - u.length = p := by rw [hu_len]
            rw [List.drop_left' hlen_sr, List.drop_append, hu_d, List.nil_append, hsub] at h1
            exact h1
          have hs_form : s = P ++ Q ++ P ++ [s[r]'hsr_lt] ++ Q := by
            have hs_take_r' : s.take r = P ++ Q ++ P := by rw [hs_take_r, ← hPQ]
            conv_lhs => rw [hs_split, hs_take_r', hs_drop_r]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          have hp_le : p ≤ j - 2 := by
            by_contra hp_gt
            have hp_eq : p = j - 1 := by omega
            obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp (show Q.length = 1 by omega)
            have hinf_w : (P ++ [c] ++ P) <:+: f.take n := by
              have hf_eq_n : f.take n ++ [f[n]'(by omega)] = f.take (n - 2 * j) ++ s :=
                (suffix_take_append_getLast hlen_f).symm.trans
                  (List.take_append_drop (n - 2 * j) f).symm
              rw [hs_form, hc] at hf_eq_n
              have hd := congrArg List.dropLast hf_eq_n
              rw [List.dropLast_concat] at hd
              have hsuf_eq : (f.take (n - 2 * j) ++
                  (P ++ [c] ++ P ++ [s[r]'hsr_lt] ++ [c])).dropLast =
                  f.take (n - 2 * j) ++ (P ++ [c] ++ P ++ [s[r]'hsr_lt]) := by
                rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_concat]
              have hfull : f.take n = f.take (n - 2 * j) ++ P ++ [c] ++ P ++ [s[r]'hsr_lt] := by
                have hd' : f.take n = (f.take (n - 2 * j) ++
                    (P ++ [c] ++ P ++ [s[r]'hsr_lt] ++ [c])).dropLast := by
                  simpa only [List.append_assoc] using hd
                rw [hd', hsuf_eq]; simp only [List.append_assoc]
              exact ⟨f.take (n - 2 * j), [s[r]'hsr_lt],
                by rw [hfull]; simp only [List.append_assoc]⟩
            have hP_ne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hred_p : reduceAt (P ++ [c] ++ P) P.length = P ++ P := by
              rw [List.append_assoc, reduceAt_eq_take_append_drop, List.take_left' rfl,
                List.drop_append, List.drop_of_length_le (Nat.le_succ _), List.nil_append,
                Nat.add_sub_cancel_left]
              rfl
            have hsf_p := (hst_w.of_infix hinf_w).isSquareFree_reduceAt (i := P.length) (by simp)
            rw [hred_p] at hsf_p
            exact hsf_p P hP_ne (List.infix_refl _)
          rcases eq_or_lt_of_le (Nat.zero_le p) with hp0 | hp_pos
          · have hP0 : P = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hs_b0 : s = (Q ++ [s[r]'hsr_lt]) ++ Q := by
              calc s = P ++ Q ++ P ++ [s[r]'hsr_lt] ++ Q := hs_form
                _ = (Q ++ [s[r]'hsr_lt]) ++ Q := by
                    rw [hP0]; simp only [List.nil_append, List.append_assoc]
            have hps := split_of_s (k := n + 1 - j) hs_b0 (by simp [hQ_len]; omega)
              (by simp [hQ_len]; omega) (by omega) (by omega)
            have hext : extCaseB0 j (f.take (n + 1 - j)) = f := by
              dsimp [extCaseB0]
              have htake_j : (Q ++ [s[r]'hsr_lt]).take j = Q := by
                rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
              rw [hps.2.2, htake_j, ← hps.2.1, List.take_append_drop]
            refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
            exact Finset.mem_image.mpr ⟨f.take (n + 1 - j), hw0_mem, hext⟩
          · rcases eq_or_lt_of_le (show 1 ≤ p from hp_pos) with hp1 | hp_ge2
            · have hp1' : p = 1 := hp1.symm
              obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (show P.length = 1 by omega)
              have hs_b1 : s = ([a] ++ (Q ++ [a, s[r]'hsr_lt])) ++ Q := by
                calc s = P ++ Q ++ P ++ [s[r]'hsr_lt] ++ Q := hs_form
                  _ = ([a] ++ (Q ++ [a, s[r]'hsr_lt])) ++ Q := by
                      rw [ha]; simp only [List.append_assoc, List.cons_append, List.nil_append]
              have hw1_mem : f.take (n + 2 - j) ∈ steadyListWords A (n + 2 - j) := by
                rw [show f.take (n + 2 - j) = (f.take n).take (n + 2 - j) from
                  by rw [List.take_take, Nat.min_eq_left (by omega)]]
                exact take_le_mem_steadyListWords (by omega) hw_mem
              have h1 :
                  f = ((f.take (n - 2 * j) ++ [a]) ++ (Q ++ [a, s[r]'hsr_lt])) ++ Q := by
                have htd := (List.take_append_drop (n - 2 * j) f).symm
                change f = f.take (n - 2 * j) ++ s at htd
                rw [hs_b1] at htd; simpa only [List.append_assoc] using htd
              have hlen_left :
                  ((f.take (n - 2 * j) ++ [a]) ++ (Q ++ [a, s[r]'hsr_lt])).length =
                    n + 2 - j := by
                simp only [List.length_append, List.length_cons, List.length_nil,
                  List.length_take]
                omega
              have hf_pref : f.take (n + 2 - j) =
                  (f.take (n - 2 * j) ++ [a]) ++ (Q ++ [a, s[r]'hsr_lt]) := by
                conv_lhs => rw [h1]; exact List.take_left' hlen_left
              have hf_suf : f.drop (n + 2 - j) = Q := by
                conv_lhs => rw [h1, ← hf_pref]
                exact List.drop_left' (List.length_take_of_le (by omega))
              have hext : extCaseB1 j (f.take (n + 2 - j)) = f := by
                dsimp [extCaseB1]
                have hdrop_w1 : (f.take (n + 2 - j)).drop
                    ((f.take (n + 2 - j)).length - (j + 1)) = Q ++ [a, s[r]'hsr_lt] := by
                  rw [List.length_take_of_le (by omega)]
                  conv_lhs => rw [hf_pref]
                  rw [List.drop_left' (by simp; omega)]
                have htake_j1 : (Q ++ [a, s[r]'hsr_lt]).take (j - 1) = Q := by
                  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
                rw [hdrop_w1, htake_j1, ← hf_suf, List.take_append_drop]
              refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
              exact Finset.mem_image.mpr ⟨f.take (n + 2 - j), hw1_mem, hext⟩
            · have hp_ge2' : 2 ≤ p := hp_ge2
              have hP_pos : 0 < P.length := by omega
              let a0 := P[0]
              let P' := P.drop 1
              have hP_split : P = [a0] ++ P' := by
                simpa [a0, P'] using (List.cons_getElem_drop_succ (l := P) (n := 0)).symm
              have hP'_len : P'.length = p - 1 := by simp [P', hP_len]
              have hs_split2 : s = (P ++ Q ++ [a0]) ++ (P' ++ [s[r]'hsr_lt] ++ Q) := by
                calc s = P ++ Q ++ P ++ [s[r]'hsr_lt] ++ Q := hs_form
                  _ = P ++ Q ++ ([a0] ++ P') ++ [s[r]'hsr_lt] ++ Q := by
                      nth_rw 2 [hP_split]
                  _ = (P ++ Q ++ [a0]) ++ (P' ++ [s[r]'hsr_lt] ++ Q) := by
                      simp only [List.append_assoc]
              have hps := split_of_s (k := n + 1 - j) hs_split2
                (by simp [hP_len, hQ_len]; omega) (by simp [hP_len, hQ_len]; omega)
                (by omega) (by omega)
              have hx_eq : s[r]'hsr_lt = f[n + p - j]'(by omega) := by
                have hf_eq_full : f = (f.take (n + 1 - j) ++ P') ++ (s[r]'hsr_lt :: Q) := by
                  conv_lhs => rw [← List.take_append_drop (n + 1 - j) f, hps.2.1]
                  simp only [List.append_assoc, List.cons_append, List.nil_append]
                have hlen_x : (f.take (n + 1 - j) ++ P').length = n + p - j := by
                  rw [List.length_append, hlen_w0, hP'_len]; omega
                have hget := congrArg (·[n + p - j]?) hf_eq_full
                rw [List.getElem?_eq_getElem (by omega),
                  List.getElem?_append_right (by rw [hlen_x]), hlen_x, Nat.sub_self] at hget
                exact (Option.some.inj hget).symm
              have hx_mem : s[r]'hsr_lt ∈ A (n + p - j) := by
                rw [hx_eq]; exact hf_elem ⟨n + p - j, by omega⟩
              have hext : extCaseB2 j p (f.take (n + 1 - j)) (s[r]'hsr_lt) = f := by
                dsimp [extCaseB2]
                rw [hps.2.2]
                have hd1 : ((P ++ Q ++ [a0]).drop 1).take (p - 1) = P' := by
                  rw [List.append_assoc, hP_split]
                  have hdrop1 : (([a0] ++ P') ++ (Q ++ [a0])).drop 1 = P' ++ (Q ++ [a0]) := by
                    simp only [List.cons_append, List.nil_append, List.drop_succ_cons,
                      List.drop_zero]
                  rw [hdrop1, List.take_append_of_le_length (by omega),
                    List.take_of_length_le (by omega)]
                have hdp : ((P ++ Q ++ [a0]).drop p).take (j - p) = Q := by
                  rw [List.append_assoc, List.drop_left' hP_len,
                    List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
                rw [hd1, hdp]
                have hfull : f.take (n + 1 - j) ++ P' ++ [s[r]'hsr_lt] ++ Q =
                    f.take (n + 1 - j) ++ f.drop (n + 1 - j) := by
                  rw [hps.2.1]; simp only [List.append_assoc]
                rw [hfull, List.take_append_drop]
              refine Finset.mem_union_right _ ?_
              rw [Finset.mem_biUnion]
              exact ⟨p, Finset.mem_Icc.mpr ⟨hp_ge2', hp_le⟩, Finset.mem_biUnion.mpr
                ⟨f.take (n + 1 - j), hw0_mem,
                  Finset.mem_image.mpr ⟨s[r]'hsr_lt, hx_mem, hext⟩⟩⟩
    have hcard_A : setA.card ≤ (j - 2) * steadyListCount A (n + 1 - j) := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le).trans ?_
      rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc, steadyListCount,
        show j - 1 + 1 - 2 = j - 2 by omega]
    have hcard_B0 : setB0.card ≤ steadyListCount A (n + 1 - j) := Finset.card_image_le
    have hcard_B1 : setB1.card ≤ steadyListCount A (n + 2 - j) := Finset.card_image_le
    have hcard_B2 : setB2.card ≤ (j - 3) * (7 * steadyListCount A (n + 1 - j)) := by
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun p _ ↦
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦
          Finset.card_image_le.trans (le_of_eq (hA (n + p - j))))).trans ?_)
      rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
        Nat.card_Icc, steadyListCount, show j - 2 + 1 - 2 = j - 3 by omega,
        mul_comm (steadyListWords A (n + 1 - j)).card 7]
    have hsum : (failPart A n j).card ≤
        steadyListCount A (n + 2 - j) + (8 * j - 22) * steadyListCount A (n + 1 - j) := by
      calc (failPart A n j).card
          ≤ (setA ∪ setB0 ∪ setB1 ∪ setB2).card := Finset.card_le_card hsub
        _ ≤ (setA ∪ setB0 ∪ setB1).card + setB2.card := Finset.card_union_le _ _
        _ ≤ ((setA ∪ setB0).card + setB1.card) + setB2.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ ((setA.card + setB0.card) + setB1.card) + setB2.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ ≤ ((j - 2) * steadyListCount A (n + 1 - j) + steadyListCount A (n + 1 - j) +
              steadyListCount A (n + 2 - j)) +
              (j - 3) * (7 * steadyListCount A (n + 1 - j)) := by omega
        _ = steadyListCount A (n + 2 - j) +
              ((j - 2) + 1 + 7 * (j - 3)) * steadyListCount A (n + 1 - j) := by ring
        _ = steadyListCount A (n + 2 - j) + (8 * j - 22) * steadyListCount A (n + 1 - j) := by
            congr 2; omega
    have h1 : steadyListCountInt A ((n : ℤ) + 1 - j) = steadyListCount A (n + 1 - j) := by
      rw [show (n : ℤ) + 1 - (j : ℤ) = (n : ℤ) - ((j - 1 : ℕ) : ℤ) by omega,
        steadyListCountInt_cast_sub A (by omega), show n - (j - 1) = n + 1 - j by omega]
    have h2 : steadyListCountInt A ((n : ℤ) + 2 - j) = steadyListCount A (n + 2 - j) := by
      rw [show (n : ℤ) + 2 - (j : ℤ) = (n : ℤ) - ((j - 2 : ℕ) : ℤ) by omega,
        steadyListCountInt_cast_sub A (by omega), show n - (j - 2) = n + 2 - j by omega]
    rw [h1, h2]
    exact hsum

end PerPartBounds

section Claim1AndTheorem2

variable {α : Type*}

/-- **Claim 1 (`\label{claim_failsnumber}`, finite `ℕ` form)**: for all `n ≥ 1`,
`F_{n+1} ≤ 2 C_n + 2 C_{n-1} + ∑ i ∈ range (n - 1), (3 + 8 * i) * C_{n - 2 - i}`
(and for `n = 0`, `F_1 = 0`). -/
theorem claim_failsnumber_nat {A : ℕ → Finset α} (hA : ∀ i, (A i).card = 7) {n : ℕ}
    (hn : 1 ≤ n) :
    failedExtensionCount A n ≤
      2 * steadyListCount A n + 2 * steadyListCount A (n - 1) +
        ∑ i ∈ Finset.range (n - 1), (3 + 8 * i) * steadyListCount A (n - 2 - i) := by
  rw [failedExtensionCount_eq_sum_failPart]
  rcases Nat.lt_trichotomy n 2 with hn1 | rfl | hn3
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide),
      failPart_eq_empty_of_lt (n := 1) (j := 2) (by omega) (by omega), Finset.card_empty,
      add_zero]
    exact (card_failPart_one A 1).trans (Nat.le_add_right _ _)
  · have hIcc : Finset.Icc 1 3 = insert 1 (Finset.Icc 2 3) := by decide
    rw [hIcc, Finset.sum_insert (by decide)]
    have h23 : Finset.Icc 2 3 = {2, 3} := by decide
    rw [h23, Finset.sum_pair (by decide),
      failPart_eq_empty_of_lt (n := 2) (j := 3) (by omega) (by omega), Finset.card_empty,
      add_zero]
    have h1 := card_failPart_one A 2
    have h2 := card_failPart_two A 2
    rw [show ((2 : ℕ) : ℤ) - 1 = ((2 : ℕ) : ℤ) - (1 : ℕ) by norm_num,
      steadyListCountInt_cast_sub A (by omega)] at h2
    omega
  · have hIcc_split : Finset.Icc 1 (n + 1) = insert 1 (insert 2 (Finset.Icc 3 (n + 1))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_split, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hsum_j3 :
        ∑ j ∈ Finset.Icc 3 (n + 1), (failPart A n j).card ≤
          ∑ j ∈ Finset.Icc 3 (n + 1),
            (steadyListCountInt A ((n : ℤ) + 2 - j) +
              (8 * j - 22) * steadyListCountInt A ((n : ℤ) + 1 - j)) :=
      Finset.sum_le_sum fun j hj ↦ card_failPart_ge_three hA (Finset.mem_Icc.mp hj).1
    have hsum_add :
        ∑ j ∈ Finset.Icc 3 (n + 1),
            (steadyListCountInt A ((n : ℤ) + 2 - j) +
              (8 * j - 22) * steadyListCountInt A ((n : ℤ) + 1 - j)) =
          (∑ j ∈ Finset.Icc 3 (n + 1), steadyListCountInt A ((n : ℤ) + 2 - j)) +
            ∑ j ∈ Finset.Icc 3 (n + 1),
              (8 * j - 22) * steadyListCountInt A ((n : ℤ) + 1 - j) :=
      Finset.sum_add_distrib
    have hIcc_shift1 :
        ∑ j ∈ Finset.Icc 3 (n + 1), steadyListCountInt A ((n : ℤ) + 2 - j) ≤
          steadyListCount A (n - 1) +
            ∑ i ∈ Finset.range (n - 1), steadyListCount A (n - 2 - i) := by
      have hsub3 : Finset.Icc 3 (n + 1) = insert 3 (Finset.Icc 4 (n + 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub3, Finset.sum_insert (by simp)]
      have h3 : steadyListCountInt A ((n : ℤ) + 2 - (3 : ℕ)) = steadyListCount A (n - 1) := by
        rw [show (n : ℤ) + 2 - (3 : ℕ) = (n : ℤ) - (1 : ℕ) by push_cast; ring,
          steadyListCountInt_cast_sub A (by omega)]
      rw [h3]
      refine Nat.add_le_add_left ?_ _
      have hbij :
          ∑ j ∈ Finset.Icc 4 (n + 1), steadyListCountInt A ((n : ℤ) + 2 - j) =
            ∑ i ∈ Finset.range (n - 2), steadyListCount A (n - 2 - i) := by
        refine Finset.sum_bij' (fun j _ ↦ j - 4) (fun i _ ↦ i + 4) (fun j hj ↦ ?_)
          (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun i _ ↦ ?_) (fun j hj ↦ ?_)
        · rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
        · rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
        · rw [Finset.mem_Icc] at hj; omega
        · omega
        · rw [Finset.mem_Icc] at hj
          have h_eq : (n : ℤ) + 2 - (j : ℤ) = (n : ℤ) - ((j - 2 : ℕ) : ℤ) := by omega
          have hsub : n - (j - 2) = n - 2 - (j - 4) := by omega
          rw [h_eq, steadyListCountInt_cast_sub A (by omega), hsub]
      rw [hbij]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have hIcc_shift2 :
        ∑ j ∈ Finset.Icc 3 (n + 1),
            (8 * j - 22) * steadyListCountInt A ((n : ℤ) + 1 - j) =
          ∑ i ∈ Finset.range (n - 1), (8 * i + 2) * steadyListCount A (n - 2 - i) := by
      refine Finset.sum_bij' (fun j _ ↦ j - 3) (fun i _ ↦ i + 3) (fun j hj ↦ ?_)
        (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun i _ ↦ ?_) (fun j hj ↦ ?_)
      · rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · rw [Finset.mem_Icc] at hj; omega
      · omega
      · rw [Finset.mem_Icc] at hj
        have hcoeff : 8 * j - 22 = 8 * (j - 3) + 2 := by omega
        have h_eq : (n : ℤ) + 1 - (j : ℤ) = (n : ℤ) - ((j - 1 : ℕ) : ℤ) := by omega
        have hsub : n - (j - 1) = n - 2 - (j - 3) := by omega
        rw [hcoeff, h_eq, steadyListCountInt_cast_sub A (by omega), hsub]
    have hsum_comb :
        (∑ i ∈ Finset.range (n - 1), steadyListCount A (n - 2 - i)) +
            ∑ i ∈ Finset.range (n - 1), (8 * i + 2) * steadyListCount A (n - 2 - i) =
          ∑ i ∈ Finset.range (n - 1), (3 + 8 * i) * steadyListCount A (n - 2 - i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 := card_failPart_one A n
    have h2 := card_failPart_two A n
    have h2' : (failPart A n 2).card ≤ steadyListCount A (n - 1) := by
      rwa [show (n : ℤ) - 1 = (n : ℤ) - (1 : ℕ) by norm_num,
        steadyListCountInt_cast_sub A (by omega)] at h2
    calc (failPart A n 1).card + ((failPart A n 2).card +
            ∑ j ∈ Finset.Icc 3 (n + 1), (failPart A n j).card)
        ≤ 2 * steadyListCount A n + (steadyListCount A (n - 1) +
            ((∑ j ∈ Finset.Icc 3 (n + 1), steadyListCountInt A ((n : ℤ) + 2 - j)) +
              ∑ j ∈ Finset.Icc 3 (n + 1),
                (8 * j - 22) * steadyListCountInt A ((n : ℤ) + 1 - j))) := by
          rw [← hsum_add]
          exact Nat.add_le_add h1 (Nat.add_le_add h2' hsum_j3)
      _ ≤ 2 * steadyListCount A n + (steadyListCount A (n - 1) + (steadyListCount A (n - 1) +
            ((∑ i ∈ Finset.range (n - 1), steadyListCount A (n - 2 - i)) +
              ∑ i ∈ Finset.range (n - 1), (8 * i + 2) * steadyListCount A (n - 2 - i)))) := by
          rw [hIcc_shift2]
          refine Nat.add_le_add_left (Nat.add_le_add_left ?_ _) _
          rw [← add_assoc (steadyListCount A (n - 1))]
          exact Nat.add_le_add_right hIcc_shift1 _
      _ = 2 * steadyListCount A n + 2 * steadyListCount A (n - 1) +
            ∑ i ∈ Finset.range (n - 1), (3 + 8 * i) * steadyListCount A (n - 2 - i) := by
          rw [hsum_comb]; ring

/-- Explicit `Summable` theorem for the Claim 1 infinite series (`steadyListCountInt A k = 0` for
`k < 0`, so the series has finite support `Finset.range (n - 1)`). -/
theorem summable_claim_failsnumber_term (A : ℕ → Finset α) (n : ℕ) :
    Summable fun i : ℕ ↦
      (3 + 8 * (i : ℝ)) * (steadyListCountInt A ((n : ℤ) - 2 - i) : ℝ) := by
  refine summable_of_ne_finset_zero (s := Finset.range (n - 1)) fun i hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [steadyListCountInt_eq_zero_of_neg (by omega), Nat.cast_zero, mul_zero]

private lemma tsum_claim_failsnumber_eq (A : ℕ → Finset α) (n : ℕ) :
    (∑' i : ℕ, (3 + 8 * (i : ℝ)) * (steadyListCountInt A ((n : ℤ) - 2 - i) : ℝ)) =
      ∑ i ∈ Finset.range (n - 1),
        (3 + 8 * (i : ℝ)) * (steadyListCount A (n - 2 - i) : ℝ) := by
  rw [tsum_eq_sum (s := Finset.range (n - 1)) fun i hi ↦ ?_]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have h_eq : (n : ℤ) - 2 - (i : ℤ) = (n : ℤ) - ((2 + i : ℕ) : ℤ) := by push_cast; ring
    have hsub : n - (2 + i) = n - 2 - i := by omega
    rw [h_eq, steadyListCountInt_cast_sub A (by omega), hsub]
  · rw [Finset.mem_range, not_lt] at hi
    rw [steadyListCountInt_eq_zero_of_neg (by omega), Nat.cast_zero, mul_zero]

/-- **Claim 1 (`\label{claim_failsnumber}`, `ℝ` `tsum` form)**: for every `n : ℕ`,
`F_{n+1} ≤ 2 C_n + 2 C_{n-1} + ∑' i, (3 + 8i) C_{n - 2 - i}`. -/
theorem claim_failsnumber {A : ℕ → Finset α} (hA : ∀ i, (A i).card = 7) (n : ℕ) :
    (failedExtensionCount A n : ℝ) ≤
      2 * (steadyListCount A n : ℝ) + 2 * (steadyListCountInt A ((n : ℤ) - 1) : ℝ) +
        ∑' i : ℕ, (3 + 8 * (i : ℝ)) * (steadyListCountInt A ((n : ℤ) - 2 - i) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hzero : failedExtensionCount A 0 = 0 := by
      simp [failedExtensionCount, failedExtensions_zero]
    rw [hzero, Nat.cast_zero]
    have hts : 0 ≤ ∑' i : ℕ, (3 + 8 * (i : ℝ)) *
        (steadyListCountInt A ((0 : ℤ) - 2 - i) : ℝ) :=
      tsum_nonneg fun i ↦ by positivity
    positivity
  · have hnat := claim_failsnumber_nat hA hn_pos
    have hreal : (failedExtensionCount A n : ℝ) ≤
        2 * (steadyListCount A n : ℝ) + 2 * (steadyListCount A (n - 1) : ℝ) +
          ∑ i ∈ Finset.range (n - 1),
            (3 + 8 * (i : ℝ)) * (steadyListCount A (n - 2 - i) : ℝ) := by
      exact_mod_cast hnat
    have hc : (n : ℤ) - 1 = (n : ℤ) - (1 : ℕ) := by norm_num
    rw [hc, steadyListCountInt_cast_sub A hn_pos, tsum_claim_failsnumber_eq A n]
    exact hreal

private lemma four_pow_steadyListCount_le {A : ℕ → Finset α} {n : ℕ}
    (ih : ∀ m ≤ n, 4 * steadyListCount A m ≤ steadyListCount A (m + 1)) :
    ∀ k ≤ n + 1, 4 ^ k * steadyListCount A (n + 1 - k) ≤ steadyListCount A (n + 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ihk =>
    intro hk
    have hstep := ih (n - k) (by omega)
    have hsub : n + 1 - k = (n - k) + 1 := by omega
    have hsub' : n + 1 - (k + 1) = n - k := by omega
    rw [hsub', pow_succ']
    calc 4 * 4 ^ k * steadyListCount A (n - k)
        = 4 ^ k * (4 * steadyListCount A (n - k)) := by ring
      _ ≤ 4 ^ k * steadyListCount A ((n - k) + 1) := Nat.mul_le_mul_left _ hstep
      _ = 4 ^ k * steadyListCount A (n + 1 - k) := by rw [hsub]
      _ ≤ steadyListCount A (n + 1) := ihk (by omega)

private lemma claim_coeff_rhs_eq :
    (fun i : ℕ ↦ (3 + 8 * (i : ℝ)) / (4 : ℝ) ^ (2 + i)) =
      fun i : ℕ ↦ (3 / 16 : ℝ) * (1 / 4 : ℝ) ^ i +
        (1 / 2 : ℝ) * ((i : ℝ) * (1 / 4 : ℝ) ^ i) := by
  ext i; rw [pow_add, one_div, inv_pow]; ring

private lemma summable_claim_coeff_rhs :
    Summable fun i : ℕ ↦ (3 + 8 * (i : ℝ)) / (4 : ℝ) ^ (2 + i) := by
  have hs0 : Summable fun i : ℕ ↦ ((1 / 4 : ℝ) ^ i) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs1 : Summable fun i : ℕ ↦ (i : ℝ) * ((1 / 4 : ℝ) ^ i) := by
    simpa only [pow_one] using
      summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := 1 / 4) (by norm_num)
  rw [claim_coeff_rhs_eq]
  exact (hs0.mul_left (3 / 16)).add (hs1.mul_left (1 / 2))

private lemma tsum_claim_coeff_rhs :
    (∑' i : ℕ, (3 + 8 * (i : ℝ)) / (4 : ℝ) ^ (2 + i)) = 17 / 36 := by
  have hs0 : Summable fun i : ℕ ↦ ((1 / 4 : ℝ) ^ i) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs1 : Summable fun i : ℕ ↦ (i : ℝ) * ((1 / 4 : ℝ) ^ i) := by
    simpa only [pow_one] using
      summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := 1 / 4) (by norm_num)
  rw [claim_coeff_rhs_eq, (hs0.mul_left (3 / 16)).tsum_add (hs1.mul_left (1 / 2)), tsum_mul_left,
    tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    tsum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 4) (by norm_num)]
  norm_num

/-- Inductive ratio bound (L201–215): `4 * C_n ≤ C_{n+1}` for every `n : ℕ`. -/
theorem four_mul_steadyListCount_le_succ {A : ℕ → Finset α} (hA : ∀ i, (A i).card = 7)
    (n : ℕ) :
    4 * steadyListCount A n ≤ steadyListCount A (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [steadyListCount_zero, steadyListCount_one, hA 0]
      omega
    · have hpow : ∀ k ≤ n, 4 ^ k * steadyListCount A (n - k) ≤ steadyListCount A n := by
        intro k hk
        cases k with
        | zero => simp
        | succ k =>
          have ih' : ∀ m ≤ n - 1, 4 * steadyListCount A m ≤ steadyListCount A (m + 1) :=
            fun m hm ↦ ih m (by omega)
          have h1 := four_pow_steadyListCount_le ih' (k + 1) (by omega)
          rwa [Nat.sub_add_cancel hn_pos] at h1
      have hsum_rel := steadyListCount_succ_add_failedExtensionCount_seven hA n
      have hclaim := claim_failsnumber hA n
      have h_le_c1 : (steadyListCountInt A ((n : ℤ) - 1) : ℝ) ≤
          (steadyListCount A n : ℝ) / 4 := by
        rw [show (n : ℤ) - 1 = (n : ℤ) - (1 : ℕ) by norm_num,
          steadyListCountInt_cast_sub A hn_pos]
        have h1 : 4 * (steadyListCount A (n - 1) : ℝ) ≤ (steadyListCount A n : ℝ) := by
          exact_mod_cast hpow 1 hn_pos
        linarith
      have h_term : ∀ i : ℕ,
          (3 + 8 * (i : ℝ)) * (steadyListCountInt A ((n : ℤ) - 2 - i) : ℝ) ≤
            (steadyListCount A n : ℝ) * ((3 + 8 * (i : ℝ)) / 4 ^ (2 + i)) := by
        intro i
        by_cases hi : i + 2 ≤ n
        · rw [show (n : ℤ) - 2 - (i : ℤ) = (n : ℤ) - ((2 + i : ℕ) : ℤ) by push_cast; ring,
            steadyListCountInt_cast_sub A (by omega)]
          have hpow_i : (4 : ℝ) ^ (2 + i) * (steadyListCount A (n - (2 + i)) : ℝ) ≤
              (steadyListCount A n : ℝ) := by exact_mod_cast hpow (2 + i) (by omega)
          have hdiv : (steadyListCount A (n - (2 + i)) : ℝ) ≤
              (steadyListCount A n : ℝ) / (4 : ℝ) ^ (2 + i) :=
            (le_div_iff₀ (by positivity)).mpr (by linarith)
          calc (3 + 8 * (i : ℝ)) * (steadyListCount A (n - (2 + i)) : ℝ)
              ≤ (3 + 8 * (i : ℝ)) * ((steadyListCount A n : ℝ) / 4 ^ (2 + i)) :=
                mul_le_mul_of_nonneg_left hdiv (by positivity)
            _ = (steadyListCount A n : ℝ) * ((3 + 8 * (i : ℝ)) / 4 ^ (2 + i)) := by ring
        · rw [steadyListCountInt_eq_zero_of_neg (by omega), Nat.cast_zero, mul_zero]
          positivity
      have hts_le :
          (∑' i : ℕ, (3 + 8 * (i : ℝ)) * (steadyListCountInt A ((n : ℤ) - 2 - i) : ℝ)) ≤
            (steadyListCount A n : ℝ) * (17 / 36) := by
        calc (∑' i : ℕ, (3 + 8 * (i : ℝ)) * (steadyListCountInt A ((n : ℤ) - 2 - i) : ℝ))
            ≤ ∑' i : ℕ, (steadyListCount A n : ℝ) * ((3 + 8 * (i : ℝ)) / 4 ^ (2 + i)) :=
              (summable_claim_failsnumber_term A n).tsum_le_tsum h_term
                (summable_claim_coeff_rhs.mul_left (steadyListCount A n : ℝ))
          _ = (steadyListCount A n : ℝ) * ∑' i : ℕ, (3 + 8 * (i : ℝ)) / (4 : ℝ) ^ (2 + i) :=
              tsum_mul_left
          _ = (steadyListCount A n : ℝ) * (17 / 36) := by rw [tsum_claim_coeff_rhs]
      have hreal_bound : 4 * (steadyListCount A n : ℝ) ≤ (steadyListCount A (n + 1) : ℝ) := by
        have hsum_real : (steadyListCount A (n + 1) : ℝ) + (failedExtensionCount A n : ℝ) =
            7 * (steadyListCount A n : ℝ) := by exact_mod_cast hsum_rel
        linarith
      exact_mod_cast hreal_bound

/-- **Theorem 2 (`\label{Theorem 7-list Steady}`, exact cardinality `7` form)**: for any sequence
`A : ℕ → Finset α` with `(A i).card = 7` for all `i`, there are at least `4 ^ N` steady list
words of length `N`. -/
theorem four_pow_le_card_steadyListWords {A : ℕ → Finset α} (hA : ∀ i, (A i).card = 7)
    (N : ℕ) : 4 ^ N ≤ (steadyListWords A N).card := by
  induction N with
  | zero => rw [pow_zero, ← steadyListCount, steadyListCount_zero]
  | succ N ih =>
    calc 4 ^ (N + 1) = 4 * 4 ^ N := by ring
      _ ≤ 4 * steadyListCount A N := Nat.mul_le_mul_left 4 ih
      _ ≤ steadyListCount A (N + 1) := four_mul_steadyListCount_le_succ hA N

/-- **Theorem 2 (`\label{Theorem 7-list Steady}`, `7 ≤ (A i).card` form)**: for any sequence
`A : ℕ → Finset α` with `7 ≤ (A i).card` for all `i`, there are at least `4 ^ N` steady list
words of length `N`. -/
theorem exists_ge_four_pow_steady_list_words {A : ℕ → Finset α} (hA : ∀ i, 7 ≤ (A i).card)
    (N : ℕ) : 4 ^ N ≤ (steadyListWords A N).card := by
  classical
  let subA : ℕ → Finset α := fun i ↦ (Finset.exists_subset_card_eq (hA i)).choose
  have hspec : ∀ i, subA i ⊆ A i ∧ (subA i).card = 7 := fun i ↦
    (Finset.exists_subset_card_eq (hA i)).choose_spec
  refine (four_pow_le_card_steadyListWords (fun i ↦ (hspec i).2) N).trans
    (Finset.card_le_card ?_)
  intro w hw
  rw [mem_steadyListWords_iff] at hw ⊢
  exact ⟨⟨hw.1.1, fun i ↦ (hspec i.val).1 (hw.1.2 i)⟩, hw.2⟩

/-- Non-vacuity check: constant `Fin 7` alphabets yield at least `4 ^ N` steady words of length
`N`. -/
theorem four_pow_le_card_steadyListWords_fin7 (N : ℕ) :
    4 ^ N ≤ (steadyListWords (fun _ : ℕ ↦ (Finset.univ : Finset (Fin 7))) N).card :=
  four_pow_le_card_steadyListWords (fun _ ↦ by simp) N

/-- Intermediate count-step discrepancy (`Jumping_Thue_18.09_arxiv.tex:184, 190`): replacing
`(j - 2)` by the misprinted `(j - 1)` in Case `(a)` breaks the intermediate equality at `n = 3`,
`j = 3` over `Fin 7` (`C_1 = 7 > 0`). -/
theorem claim_failsnumber_step_count_counterexample :
    let A : ℕ → Finset (Fin 7) := fun _ ↦ Finset.univ
    (3 - 1) * steadyListCount A (3 + 1 - 3) + steadyListCount A (3 + 1 - 3) +
        steadyListCount A (3 + 2 - 3) + (3 - 3) * 7 * steadyListCount A (3 + 1 - 3) ≠
      steadyListCount A (3 + 2 - 3) + (8 * 3 - 22) * steadyListCount A (3 + 1 - 3) := by
  intro A
  have hc1 : steadyListCount A (3 + 1 - 3) = 7 := by
    rw [show 3 + 1 - 3 = 1 from rfl, steadyListCount_one]
    simp [A]
  rw [show (3 : ℕ) - 1 = 2 from rfl, show (3 : ℕ) - 3 = 0 from rfl, hc1]
  omega

end Claim1AndTheorem2

end Papers.arxiv_2209_08507
