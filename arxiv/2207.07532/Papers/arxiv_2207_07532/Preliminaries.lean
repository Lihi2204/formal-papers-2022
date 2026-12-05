module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinbu Cheng and Zixiang Xu, "Local Rainbow Colorings for Various Graphs", arXiv:2207.07532,
https://arxiv.org/abs/2207.07532 (published in Electron. J. Combin., 2024,
https://doi.org/10.37236/11911). Original paper copyright (c) 2022-2024 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2207_07532.Defs

import Mathlib.Algebra.Order.Chebyshev

/-!
# Local Rainbow Colorings: Preliminaries and Combinatorial Counting Lemmas

This file formalizes the preliminary counting lemmas of Cheng and Xu (`arXiv:2207.07532`,
Section 2) together with reusable pigeonhole, double-counting, monochromatic-tuple convexity,
popular-color-class covering, clique/matching extraction, and general subgraph-transfer tools used
across the dense and sparse graph lower bounds.

## Main declarations

* `Papers.arxiv_2207_07532.exists_monochromatic_subset_ge`,
  `Papers.arxiv_2207_07532.exists_monochromatic_fin_ge`:
  monochromatic fiber pigeonhole lower bounds on finite sets.
* `Papers.arxiv_2207_07532.exists_fst_fiber_card_ge`,
  `Papers.arxiv_2207_07532.exists_fst_fiber_card_ge_real`,
  `Papers.arxiv_2207_07532.exists_snd_fiber_card_ge`,
  `Papers.arxiv_2207_07532.exists_snd_fiber_card_ge_real`:
  bipartite double-counting and averaging pigeonhole bounds over product finsets.
* `Papers.arxiv_2207_07532.card_filter_color_class_lt_le`,
  `Papers.arxiv_2207_07532.exists_mem_forall_color_class_ge`,
  `Papers.arxiv_2207_07532.exists_distinct_monochromatic_family`: upper bound on elements
  belonging to small color classes and simultaneous popular-color-class intersection lemmas.
* `Papers.arxiv_2207_07532.card_monochromatic_offDiag_eq`,
  `Papers.arxiv_2207_07532.mul_card_monochromatic_offDiag_ge`,
  `Papers.arxiv_2207_07532.card_monochromatic_ordered_pairs_ge`: Cauchy–Schwarz lower bounds on
  monochromatic ordered pairs (`\binom{x}{2}` convexity).
* `Papers.arxiv_2207_07532.mul_card_monochromatic_ordered_triples_ge`,
  `Papers.arxiv_2207_07532.card_monochromatic_ordered_triples_ge`: power-mean lower bounds on
  monochromatic ordered triples (`\binom{x}{3}` convexity).
* `Papers.arxiv_2207_07532.card_edgesOn_eq_choose`,
  `Papers.arxiv_2207_07532.exists_matching_in_finset`: induced clique edge cardinality and
  vertex-disjoint matching extraction inside a finite vertex subset.
* `Papers.arxiv_2207_07532.HasLocalRainbowColoring.of_copy`,
  `Papers.arxiv_2207_07532.localRainbowNumber_le_pow_of_copy`,
  `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_of_copy`: general subgraph monotonicity
  (handling additional isolated vertices) for polynomial local rainbow lower bounds.
* `Papers.arxiv_2207_07532.lemma_star`, `Papers.arxiv_2207_07532.lemma_matching`,
  `Papers.arxiv_2207_07532.lemma_cliques`, `Papers.arxiv_2207_07532.lemma_kst`: the four
  preliminary counting lemmas for stars, matchings, cliques, and complete bipartite graphs.

## Source correspondence

Formalizes Section 2 (, Lemmas , ,
, and ) and the shared combinatorial counting machinery of
Cheng and Xu, *Local Rainbow Colorings for Various Graphs*, `arXiv:2207.07532`
(`main.tex`, lines 216–245).

## Formalization Notes

Section  states the standing convention that `n` is sufficiently large and
`k ≥ 6`, leaving implicit the relative growth bounds on `k` (`2 * k ^ 2 ≤ n` in `lemma_star`,
`3 * k ≤ n` in `lemma_matching` and `lemma_cliques`, and `2 * k ≤ n ^ 2` in `lemma_kst`) required
for distinct-pair monochromatic triple lower bounds; see `README.md#formalization-notes` and
`Papers.arxiv_2207_07532.Counterexamples`.
-/

@[expose] public section

namespace Papers.arxiv_2207_07532

open SimpleGraph

section PigeonholeAndAveraging

/-- Given a finite set `S` and a coloring `g : α → β` into a nonempty finite type `β`, some color
class in `S` has size at least `S.card / Fintype.card β` (stated multiplicatively in `ℕ`). -/
theorem exists_monochromatic_subset_ge {α β : Type*} [Fintype β] [DecidableEq β]
    (S : Finset α) (g : α → β) (hβ : 0 < Fintype.card β) :
    ∃ c : β, S.card ≤ Fintype.card β * (S.filter fun a ↦ g a = c).card := by
  have huniv : (Finset.univ : Finset β).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hβ)
  obtain ⟨c, _, hc⟩ :=
    Finset.exists_max_image Finset.univ (fun c ↦ (S.filter fun a ↦ g a = c).card) huniv
  refine ⟨c, ?_⟩
  calc S.card
      = ∑ d : β, (S.filter fun a ↦ g a = d).card :=
        Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
    _ ≤ (Finset.univ : Finset β).card • (S.filter fun a ↦ g a = c).card :=
        Finset.sum_le_card_nsmul Finset.univ _ _ fun d hd ↦ hc d hd
    _ = Fintype.card β * (S.filter fun a ↦ g a = c).card := by
        simp

/-- Real-valued monochromatic pigeonhole bound for a `Fin k`-coloring (`1 ≤ k`) of a finite set
`S`. -/
theorem exists_monochromatic_fin_ge {α : Type*} (S : Finset α) {k : ℕ} (hk : 1 ≤ k)
    (g : α → Fin k) :
    ∃ c : Fin k, (S.card : ℝ) / (k : ℝ) ≤ ((S.filter fun a ↦ g a = c).card : ℝ) := by
  obtain ⟨c, hc⟩ := exists_monochromatic_subset_ge S g (by simp; omega)
  refine ⟨c, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [div_le_iff₀' hk_pos]
  have hc' : (S.card : ℝ) ≤ (Fintype.card (Fin k) : ℝ) * ((S.filter fun a ↦ g a = c).card : ℝ) := by
    exact_mod_cast hc
  simpa using hc'

/-- Averaging over the first coordinate of a product finset `I ×ˢ J`: if `I` is nonempty, some
`a ∈ I` has fiber size at least the average number of pairs in `(I ×ˢ J).filter`. -/
theorem exists_fst_fiber_card_ge {α β : Type*} (I : Finset α) (J : Finset β)
    (R : α → β → Prop) [DecidableRel R] (hI : I.Nonempty) :
    ∃ a ∈ I,
      ((I ×ˢ J).filter fun p ↦ R p.1 p.2).card ≤ I.card * (J.filter fun b ↦ R a b).card := by
  obtain ⟨a, ha, hmax⟩ := I.exists_max_image (fun a ↦ (J.filter fun b ↦ R a b).card) hI
  refine ⟨a, ha, ?_⟩
  calc ((I ×ˢ J).filter fun p ↦ R p.1 p.2).card
      = ∑ p ∈ I ×ˢ J, if R p.1 p.2 then 1 else 0 := Finset.card_filter _ _
    _ = ∑ x ∈ I, ∑ b ∈ J, if R x b then 1 else 0 := Finset.sum_product ..
    _ = ∑ x ∈ I, (J.filter fun b ↦ R x b).card := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.card_filter]
    _ ≤ I.card • (J.filter fun b ↦ R a b).card :=
        Finset.sum_le_card_nsmul I _ _ fun x hx ↦ hmax x hx
    _ = I.card * (J.filter fun b ↦ R a b).card := by simp

/-- Real-valued averaging bound over the first coordinate of `I ×ˢ J`. -/
theorem exists_fst_fiber_card_ge_real {α β : Type*} (I : Finset α) (J : Finset β)
    (R : α → β → Prop) [DecidableRel R] (hI : I.Nonempty) {B : ℝ}
    (hB : B ≤ (((I ×ˢ J).filter fun p ↦ R p.1 p.2).card : ℝ)) :
    ∃ a ∈ I, B / (I.card : ℝ) ≤ ((J.filter fun b ↦ R a b).card : ℝ) := by
  obtain ⟨a, ha, hcard⟩ := exists_fst_fiber_card_ge I J R hI
  refine ⟨a, ha, ?_⟩
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast hI.card_pos
  rw [div_le_iff₀' hI_pos]
  have hcard_real :
      (((I ×ˢ J).filter fun p ↦ R p.1 p.2).card : ℝ) ≤
        (I.card : ℝ) * ((J.filter fun b ↦ R a b).card : ℝ) := by
    exact_mod_cast hcard
  exact hB.trans hcard_real

/-- Averaging over the second coordinate of a product finset `I ×ˢ J`: if `J` is nonempty, some
`b ∈ J` has fiber size at least the average number of pairs in `(I ×ˢ J).filter`. -/
theorem exists_snd_fiber_card_ge {α β : Type*} (I : Finset α) (J : Finset β)
    (R : α → β → Prop) [DecidableRel R] (hJ : J.Nonempty) :
    ∃ b ∈ J,
      ((I ×ˢ J).filter fun p ↦ R p.1 p.2).card ≤ J.card * (I.filter fun a ↦ R a b).card := by
  obtain ⟨b, hb, hmax⟩ := J.exists_max_image (fun b ↦ (I.filter fun a ↦ R a b).card) hJ
  refine ⟨b, hb, ?_⟩
  calc ((I ×ˢ J).filter fun p ↦ R p.1 p.2).card
      = ∑ p ∈ I ×ˢ J, if R p.1 p.2 then 1 else 0 := Finset.card_filter _ _
    _ = ∑ y ∈ J, ∑ a ∈ I, if R a y then 1 else 0 := Finset.sum_product_right ..
    _ = ∑ y ∈ J, (I.filter fun a ↦ R a y).card := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.card_filter]
    _ ≤ J.card • (I.filter fun a ↦ R a b).card :=
        Finset.sum_le_card_nsmul J _ _ fun y hy ↦ hmax y hy
    _ = J.card * (I.filter fun a ↦ R a b).card := by simp

/-- Real-valued averaging bound over the second coordinate of `I ×ˢ J`. -/
theorem exists_snd_fiber_card_ge_real {α β : Type*} (I : Finset α) (J : Finset β)
    (R : α → β → Prop) [DecidableRel R] (hJ : J.Nonempty) {B : ℝ}
    (hB : B ≤ (((I ×ˢ J).filter fun p ↦ R p.1 p.2).card : ℝ)) :
    ∃ b ∈ J, B / (J.card : ℝ) ≤ ((I.filter fun a ↦ R a b).card : ℝ) := by
  obtain ⟨b, hb, hcard⟩ := exists_snd_fiber_card_ge I J R hJ
  refine ⟨b, hb, ?_⟩
  have hJ_pos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
  rw [div_le_iff₀' hJ_pos]
  have hcard_real :
      (((I ×ˢ J).filter fun p ↦ R p.1 p.2).card : ℝ) ≤
        (J.card : ℝ) * ((I.filter fun a ↦ R a b).card : ℝ) := by
    exact_mod_cast hcard
  exact hB.trans hcard_real

end PigeonholeAndAveraging

section PopularColorClasses

/-- For `1 ≤ m` and a coloring `g : α → β` on a finite set `S`, the number of elements `x ∈ S`
whose color class in `S` has cardinality strictly less than `m` is at most
`(m - 1) * Fintype.card β`. -/
theorem card_filter_color_class_lt_le {α β : Type*} [Fintype β] [DecidableEq β]
    (S : Finset α) (g : α → β) {m : ℕ} (hm : 1 ≤ m) :
    (S.filter fun x ↦ (S.filter fun y ↦ g y = g x).card < m).card ≤
      (m - 1) * Fintype.card β := by
  let B := S.filter fun x ↦ (S.filter fun y ↦ g y = g x).card < m
  have hfiber : ∀ c : β, (B.filter fun x ↦ g x = c).card ≤ m - 1 := by
    intro c
    obtain h_emp | ⟨x₀, hx₀⟩ := (B.filter fun x ↦ g x = c).eq_empty_or_nonempty
    · simp [h_emp]
    · simp only [Finset.mem_filter, B] at hx₀
      have hsub : B.filter (fun x ↦ g x = c) ⊆ S.filter (fun y ↦ g y = g x₀) := by
        intro x hx
        simp only [Finset.mem_filter, B] at hx ⊢
        exact ⟨hx.1.1, hx.2.trans hx₀.2.symm⟩
      have hle : (B.filter fun x ↦ g x = c).card ≤ (S.filter fun y ↦ g y = g x₀).card :=
        Finset.card_le_card hsub
      have hlt : (S.filter fun y ↦ g y = g x₀).card < m := hx₀.1.2
      omega
  calc B.card
      = ∑ c : β, (B.filter fun x ↦ g x = c).card :=
        Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
    _ ≤ (Finset.univ : Finset β).card • (m - 1) :=
        Finset.sum_le_card_nsmul Finset.univ _ _ fun c _ ↦ hfiber c
    _ = (m - 1) * Fintype.card β := by
        simp [Nat.mul_comm]

/-- Simultaneous popular-color-class lemma: given finitely many colorings `g i : α → β i` on `S`
and thresholds `1 ≤ m i` such that `∑ i, (m i - 1) * Fintype.card (β i) < S.card`, there exists
an element `x ∈ S` whose color class under every `g i` has cardinality at least `m i`. -/
theorem exists_mem_forall_color_class_ge {α ι : Type*} {β : ι → Type*}
    [Fintype ι] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (S : Finset α) (g : (i : ι) → α → β i) (m : ι → ℕ) (hm : ∀ i, 1 ≤ m i)
    (hcard : (∑ i : ι, (m i - 1) * Fintype.card (β i)) < S.card) :
    ∃ x ∈ S, ∀ i : ι, m i ≤ (S.filter fun y ↦ g i y = g i x).card := by
  classical
  by_contra hno
  push Not at hno
  have hsub :
      S ⊆ Finset.univ.biUnion fun i : ι ↦
        S.filter fun x ↦ (S.filter fun y ↦ g i y = g i x).card < m i := by
    intro x hx
    obtain ⟨i, hi⟩ := hno x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hx, hi⟩⟩
  have hle : S.card ≤ ∑ i : ι, (m i - 1) * Fintype.card (β i) :=
    calc S.card
        ≤ (Finset.univ.biUnion fun i : ι ↦
            S.filter fun x ↦ (S.filter fun y ↦ g i y = g i x).card < m i).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i : ι, (S.filter fun x ↦ (S.filter fun y ↦ g i y = g i x).card < m i).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i : ι, (m i - 1) * Fintype.card (β i) :=
          Finset.sum_le_sum fun i _ ↦ card_filter_color_class_lt_le S (g i) (hm i)
  exact (not_le_of_gt hcard) hle

private lemma exists_injective_mem_sdiff {α : Type*} [DecidableEq α] :
    ∀ (r : ℕ) (U : Finset α) (F : Fin r → Finset α),
      (∀ i : Fin r, U.card + r ≤ (F i).card) →
      ∃ y : Fin r → α, (∀ i : Fin r, y i ∈ F i \ U) ∧ Function.Injective y
  | 0, _, _, _ => ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | r + 1, U, F, hF => by
    have hne : (F 0 \ U).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : F 0 ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle : (F 0).card ≤ U.card := Finset.card_le_card hsub
      have hge : U.card + (r + 1) ≤ (F 0).card := hF 0
      omega
    obtain ⟨y₀, hy₀⟩ := hne
    have hF' : ∀ j : Fin r, (insert y₀ U).card + r ≤ (F j.succ).card := by
      intro j
      have hins : (insert y₀ U).card ≤ U.card + 1 := Finset.card_insert_le y₀ U
      have hge : U.card + (r + 1) ≤ (F j.succ).card := hF j.succ
      omega
    obtain ⟨y', hy'_mem, hy'_inj⟩ :=
      exists_injective_mem_sdiff r (insert y₀ U) (fun j ↦ F j.succ) hF'
    refine ⟨Fin.cons y₀ y', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact hy₀
      · intro j
        have hj := hy'_mem j
        rw [Finset.mem_sdiff, Finset.mem_insert] at hj
        exact Finset.mem_sdiff.mpr ⟨hj.1, fun hu ↦ hj.2 (Or.inr hu)⟩
    · intro i₁ i₂ heq
      induction i₁ using Fin.cases with
      | zero =>
        induction i₂ using Fin.cases with
        | zero => rfl
        | succ j₂ =>
          exfalso
          simp only [Fin.cons_zero, Fin.cons_succ] at heq
          have hj₂ := hy'_mem j₂
          rw [Finset.mem_sdiff, Finset.mem_insert] at hj₂
          exact hj₂.2 (Or.inl heq.symm)
      | succ j₁ =>
        induction i₂ using Fin.cases with
        | zero =>
          exfalso
          simp only [Fin.cons_zero, Fin.cons_succ] at heq
          have hj₁ := hy'_mem j₁
          rw [Finset.mem_sdiff, Finset.mem_insert] at hj₁
          exact hj₁.2 (Or.inl heq)
        | succ j₂ =>
          simp only [Fin.cons_succ] at heq
          exact congrArg Fin.succ (hy'_inj heq)

/-- Given `r` colorings `g i : α → β i` on `S` with `∑ i, r * Fintype.card (β i) < S.card`, there
exist a center element `x ∈ S` and `r` pairwise distinct elements `y 0, …, y (r - 1) ∈ S`, all
distinct from `x`, such that `g i (y i) = g i x` for every `i : Fin r`. -/
theorem exists_distinct_monochromatic_family {α : Type*} {r : ℕ} {β : Fin r → Type*}
    [∀ i, Fintype (β i)]
    (S : Finset α) (g : (i : Fin r) → α → β i)
    (hcard : (∑ i : Fin r, r * Fintype.card (β i)) < S.card) :
    ∃ x ∈ S, ∃ y : Fin r → α,
      (∀ i : Fin r, y i ∈ S) ∧
      (∀ i : Fin r, y i ≠ x) ∧
      Function.Injective y ∧
      ∀ i : Fin r, g i (y i) = g i x := by
  classical
  obtain ⟨x, hx, hpop⟩ :=
    exists_mem_forall_color_class_ge S g (fun _ ↦ r + 1) (fun _ ↦ by omega)
      (by simpa using hcard)
  obtain ⟨y, hy_mem, hy_inj⟩ :=
    exists_injective_mem_sdiff r {x} (fun i ↦ S.filter fun z ↦ g i z = g i x) fun i ↦ by
      simpa [Nat.add_comm] using hpop i
  refine ⟨x, hx, y, ?_, ?_, hy_inj, ?_⟩
  · intro i
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hy_mem i)).1).1
  · intro i
    simpa using (Finset.mem_sdiff.mp (hy_mem i)).2
  · intro i
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hy_mem i)).1).2

end PopularColorClasses

section MonochromaticTuples

/-- The number of monochromatic ordered pairs of distinct elements in `S` under `g : α → β` equals
`∑ c : β, m_c * (m_c - 1)`, where `m_c` is the size of color class `c` in `S`. -/
theorem card_monochromatic_offDiag_eq {α β : Type*} [Fintype β] [DecidableEq β]
    (S : Finset α) (g : α → β) :
    (S.offDiag.filter fun p ↦ g p.1 = g p.2).card =
      ∑ c : β, (S.filter fun a ↦ g a = c).card * ((S.filter fun a ↦ g a = c).card - 1) := by
  classical
  have hbij :
      (S.offDiag.filter fun p ↦ g p.1 = g p.2) =
        Finset.univ.biUnion fun c : β ↦ (S.filter fun a ↦ g a = c).offDiag := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨ha, hb, hab⟩, hgab⟩
      exact ⟨g a, ⟨ha, rfl⟩, ⟨hb, hgab.symm⟩, hab⟩
    · rintro ⟨c, ⟨ha, hga⟩, ⟨hb, hgb⟩, hab⟩
      exact ⟨⟨ha, hb, hab⟩, hga.trans hgb.symm⟩
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  · intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun ⟨a, b⟩ h₁ h₂ ↦ ?_
    simp only [Finset.mem_offDiag, Finset.mem_filter] at h₁ h₂
    exact hne (h₁.1.2.symm.trans h₂.1.2)

/-- Natural-number Cauchy–Schwarz bound on monochromatic ordered distinct pairs in `S`. -/
theorem mul_card_monochromatic_offDiag_ge {α β : Type*} [Fintype β]
    [DecidableEq β] (S : Finset α) (g : α → β) :
    S.card ^ 2 ≤
      Fintype.card β * (S.offDiag.filter fun p ↦ g p.1 = g p.2).card +
        Fintype.card β * S.card := by
  let m : β → ℕ := fun c ↦ (S.filter fun a ↦ g a = c).card
  have hsum : ∑ c : β, m c = S.card :=
    (Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _).symm
  have hcs : (∑ c : β, m c) ^ 2 ≤ (Finset.univ : Finset β).card * ∑ c : β, m c ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsq : ∑ c : β, m c ^ 2 = (∑ c : β, m c * (m c - 1)) + ∑ c : β, m c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rcases m c with _ | n
    · simp
    · simp [Nat.pow_two, Nat.succ_mul, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm]
  rw [← hsum, card_monochromatic_offDiag_eq, ← Nat.left_distrib, ← hsq]
  simpa using hcs

/-- Real-valued Cauchy–Schwarz lower bound on monochromatic ordered distinct pairs in `S` under
a `Fin k`-coloring (`1 ≤ k`). -/
theorem card_monochromatic_ordered_pairs_ge {α : Type*}
    (S : Finset α) {k : ℕ} (hk : 1 ≤ k) (g : α → Fin k) :
    (S.card : ℝ) * ((S.card : ℝ) / (k : ℝ) - 1) ≤
      ((S.offDiag.filter fun p ↦ g p.1 = g p.2).card : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnat := mul_card_monochromatic_offDiag_ge S g
  have hreal :
      (S.card : ℝ) ^ 2 ≤
        (k : ℝ) * ((S.offDiag.filter fun p ↦ g p.1 = g p.2).card : ℝ) +
          (k : ℝ) * (S.card : ℝ) := by
    have hcast :
        ((S.card ^ 2 : ℕ) : ℝ) ≤
          ((Fintype.card (Fin k) * (S.offDiag.filter fun p ↦ g p.1 = g p.2).card +
            Fintype.card (Fin k) * S.card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa using hcast
  refine le_of_mul_le_mul_left ?_ hk_pos
  have hlhs :
      (k : ℝ) * ((S.card : ℝ) * ((S.card : ℝ) / (k : ℝ) - 1)) =
        (S.card : ℝ) ^ 2 - (k : ℝ) * (S.card : ℝ) := by
    field_simp [hk_pos.ne']
  linarith

private lemma card_distinct_triples_eq {α : Type*} [DecidableEq α] (T : Finset α) :
    ((T ×ˢ (T ×ˢ T)).filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2).card =
      T.card * (T.card - 1) * (T.card - 2) := by
  have hbij :
      ((T ×ˢ (T ×ˢ T)).filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) =
        T.biUnion fun a ↦ ({a} : Finset α) ×ˢ (T.erase a).offDiag := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_singleton,
      Finset.mem_offDiag, Finset.mem_erase]
    constructor
    · rintro ⟨⟨ha, hb, hc⟩, hab, hac, hbc⟩
      exact ⟨a, ha, rfl, ⟨hab.symm, hb⟩, ⟨hac.symm, hc⟩, hbc⟩
    · rintro ⟨a', ha', rfl, ⟨hba, hb⟩, ⟨hca, hc⟩, hbc⟩
      exact ⟨⟨ha', hb, hc⟩, hba.symm, hca.symm, hbc⟩
  rw [hbij, Finset.card_biUnion]
  · calc ∑ a ∈ T, (({a} : Finset α) ×ˢ (T.erase a).offDiag).card
        = ∑ a ∈ T, (T.card - 1) * (T.card - 2) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.offDiag_card,
            Finset.card_erase_of_mem ha]
          have hsub (x : ℕ) : x * x - x = x * (x - 1) := by
            cases x <;> simp [Nat.mul_succ]
          simpa [Nat.sub_sub] using hsub (T.card - 1)
      _ = T.card * ((T.card - 1) * (T.card - 2)) := by simp
      _ = T.card * (T.card - 1) * (T.card - 2) := (Nat.mul_assoc _ _ _).symm
  · intro a₁ _ a₂ _ hne
    refine Finset.disjoint_left.mpr fun ⟨a, b, c⟩ h₁ h₂ ↦ ?_
    simp only [Finset.mem_product, Finset.mem_singleton] at h₁ h₂
    exact hne (h₁.1.symm.trans h₂.1)

/-- Natural-number power-mean bound on monochromatic ordered triples of pairwise distinct elements
in `S` under `g : α → β`. -/
theorem mul_card_monochromatic_ordered_triples_ge {α β : Type*} [DecidableEq α] [Fintype β]
    [DecidableEq β] (S : Finset α) (g : α → β) :
    S.card ^ 3 ≤
      Fintype.card β ^ 2 *
        (((S ×ˢ (S ×ˢ S)).filter fun t ↦
          t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
            g t.1 = g t.2.1 ∧ g t.2.1 = g t.2.2).card +
          3 * S.card ^ 2) := by
  let F : β → Finset α := fun c ↦ S.filter fun a ↦ g a = c
  let m : β → ℕ := fun c ↦ (F c).card
  have hsum : ∑ c : β, m c = S.card :=
    (Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _).symm
  have hbij :
      ((S ×ˢ (S ×ˢ S)).filter fun t ↦
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
          g t.1 = g t.2.1 ∧ g t.2.1 = g t.2.2) =
        Finset.univ.biUnion fun c : β ↦
          ((F c ×ˢ (F c ×ˢ F c)).filter fun t ↦
            t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ,
      true_and, F]
    constructor
    · rintro ⟨⟨ha, hb, hc⟩, hab, hac, hbc, hgab, hgbc⟩
      exact ⟨g a, ⟨⟨ha, rfl⟩, ⟨hb, hgab.symm⟩, ⟨hc, (hgab.trans hgbc).symm⟩⟩, hab, hac, hbc⟩
    · rintro ⟨d, ⟨⟨ha, hga⟩, ⟨hb, hgb⟩, ⟨hc, hgc⟩⟩, hab, hac, hbc⟩
      exact ⟨⟨ha, hb, hc⟩, hab, hac, hbc, hga.trans hgb.symm, hgb.trans hgc.symm⟩
  have hcard_eq :
      ((S ×ˢ (S ×ˢ S)).filter fun t ↦
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
          g t.1 = g t.2.1 ∧ g t.2.1 = g t.2.2).card =
        ∑ c : β, m c * (m c - 1) * (m c - 2) := by
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun c _ ↦ card_distinct_triples_eq (F c)
    · intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun ⟨a, b, c⟩ h₁ h₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_product, F] at h₁ h₂
      exact hne (h₁.1.1.2.symm.trans h₂.1.1.2)
  have hpow3 : (∑ c : β, m c) ^ 3 ≤ (Finset.univ : Finset β).card ^ 2 * ∑ c : β, m c ^ 3 :=
    pow_sum_le_card_mul_sum_pow (fun _ _ ↦ Nat.zero_le _) 2
  have hcube : ∀ x : ℕ, x ^ 3 ≤ x * (x - 1) * (x - 2) + 3 * x ^ 2 := by
    rintro (_ | _ | x)
    · omega
    · omega
    · change (x + 2) ^ 3 ≤ (x + 2) * (x + 1) * x + 3 * (x + 2) ^ 2
      nlinarith
  have hsum_sq : ∑ c : β, m c ^ 2 ≤ S.card ^ 2 := by
    calc ∑ c : β, m c ^ 2
        = ∑ c : β, m c * m c := by simp [Nat.pow_two]
      _ ≤ ∑ c : β, m c * S.card := by
          refine Finset.sum_le_sum fun c _ ↦ Nat.mul_le_mul_left (m c) ?_
          exact Finset.card_filter_le S _
      _ = (∑ c : β, m c) * S.card := (Finset.sum_mul _ _ _).symm
      _ = S.card ^ 2 := by rw [hsum, Nat.pow_two]
  have hsum_cube :
      ∑ c : β, m c ^ 3 ≤ (∑ c : β, m c * (m c - 1) * (m c - 2)) + 3 * S.card ^ 2 := by
    calc ∑ c : β, m c ^ 3
        ≤ ∑ c : β, (m c * (m c - 1) * (m c - 2) + 3 * m c ^ 2) :=
          Finset.sum_le_sum fun c _ ↦ hcube (m c)
      _ = (∑ c : β, m c * (m c - 1) * (m c - 2)) + 3 * ∑ c : β, m c ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (∑ c : β, m c * (m c - 1) * (m c - 2)) + 3 * S.card ^ 2 := by
          gcongr
  calc S.card ^ 3
      = (∑ c : β, m c) ^ 3 := by rw [hsum]
    _ ≤ Fintype.card β ^ 2 * ∑ c : β, m c ^ 3 := by simpa using hpow3
    _ ≤ Fintype.card β ^ 2 * ((∑ c : β, m c * (m c - 1) * (m c - 2)) + 3 * S.card ^ 2) := by
        gcongr
    _ = _ := by rw [hcard_eq]

/-- Real-valued power-mean lower bound on monochromatic ordered triples of pairwise distinct
elements in `S` under a `Fin k`-coloring (`1 ≤ k`). -/
theorem card_monochromatic_ordered_triples_ge {α : Type*} [DecidableEq α]
    (S : Finset α) {k : ℕ} (hk : 1 ≤ k) (g : α → Fin k) :
    (S.card : ℝ) ^ 3 / (k : ℝ) ^ 2 - 3 * (S.card : ℝ) ^ 2 ≤
      (((S ×ˢ (S ×ˢ S)).filter fun t ↦
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
          g t.1 = g t.2.1 ∧ g t.2.1 = g t.2.2).card : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hnat := mul_card_monochromatic_ordered_triples_ge S g
  have hreal :
      (S.card : ℝ) ^ 3 ≤
        (k : ℝ) ^ 2 *
          ((((S ×ˢ (S ×ˢ S)).filter fun t ↦
              t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
                g t.1 = g t.2.1 ∧ g t.2.1 = g t.2.2).card : ℝ) +
            3 * (S.card : ℝ) ^ 2) := by
    have hcast :
        ((S.card ^ 3 : ℕ) : ℝ) ≤
          ((Fintype.card (Fin k) ^ 2 *
              (((S ×ˢ (S ×ˢ S)).filter fun t ↦
                  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
                    g t.1 = g t.2.1 ∧ g t.2.1 = g t.2.2).card +
                3 * S.card ^ 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa using hcast
  refine le_of_mul_le_mul_left ?_ hk_pos
  have hlhs :
      (k : ℝ) ^ 2 * ((S.card : ℝ) ^ 3 / (k : ℝ) ^ 2 - 3 * (S.card : ℝ) ^ 2) =
        (S.card : ℝ) ^ 3 - (k : ℝ) ^ 2 * (3 * (S.card : ℝ) ^ 2) := by
    field_simp [hk_pos.ne']
  linarith

end MonochromaticTuples

section GraphSubsetsAndCopies

/-- The number of edges of the complete graph on `V` whose endpoints both lie in `L : Finset V` is
`L.card.choose 2`. -/
theorem card_edgesOn_eq_choose {V : Type*}
    [Fintype (⊤ : SimpleGraph V).edgeSet] (L : Finset V)
    [DecidablePred fun e : (⊤ : SimpleGraph V).edgeSet ↦ ∀ v ∈ e.1, v ∈ L] :
    (Finset.univ.filter fun e : (⊤ : SimpleGraph V).edgeSet ↦ ∀ v ∈ e.1, v ∈ L).card =
      L.card.choose 2 := by
  classical
  let ι : (⊤ : SimpleGraph L) ↪g (⊤ : SimpleGraph V) :=
    { toEmbedding := Function.Embedding.subtype _
      map_rel_iff' := by intro a b; simp }
  have himg :
      (Finset.univ.filter fun e : (⊤ : SimpleGraph V).edgeSet ↦ ∀ v ∈ e.1, v ∈ L) =
        Finset.univ.image ι.toCopy.mapEdgeSet := by
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hmem
        have hu : u ∈ L := hmem u (Sym2.mem_mk_left u v)
        have hv : v ∈ L := hmem v (Sym2.mem_mk_right u v)
        have huv : (⟨u, hu⟩ : L) ≠ ⟨v, hv⟩ := fun h ↦ he (congrArg Subtype.val h)
        refine ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv⟩, ?_⟩
        apply Subtype.ext
        rfl
      · rintro ⟨⟨e', he'⟩, hmap⟩
        induction e' using Sym2.ind with
        | _ a b =>
          intro w hw
          have heq : s(a.1, b.1) = s(u, v) := congrArg Subtype.val hmap
          rw [← heq, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact a.2
          · exact b.2
  rw [himg, Finset.card_image_of_injective _ ι.toCopy.mapEdgeSet.injective, Finset.card_univ,
    SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]

/-- Any finite vertex set `A` of cardinality at least `2 * m` contains `m` pairwise disjoint
ordered vertex pairs, represented as an embedding `Fin m × Fin 2 ↪ V` into `A`. -/
theorem exists_matching_in_finset {V : Type*} (A : Finset V) {m : ℕ} (hm : 2 * m ≤ A.card) :
    ∃ emb : Fin m × Fin 2 ↪ V, ∀ p, emb p ∈ A := by
  classical
  let eA : Fin A.card ≃ A := A.equivFin.symm
  let idx : Fin m × Fin 2 → Fin A.card :=
    fun p ↦ ⟨2 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; omega⟩
  have hidx : Function.Injective idx := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    have hval : 2 * i₁.1 + b₁.1 = 2 * i₂.1 + b₂.1 := congrArg Fin.val h
    have hi : i₁.1 = i₂.1 := by
      have := b₁.2
      have := b₂.2
      omega
    have hb : b₁.1 = b₂.1 := by omega
    exact Prod.ext (Fin.ext hi) (Fin.ext hb)
  refine ⟨⟨fun p ↦ (eA (idx p)).1, fun p₁ p₂ hp ↦
    hidx (eA.injective (Subtype.ext hp))⟩, fun p ↦ (eA (idx p)).2⟩

/-- General subgraph reduction for local rainbow colorings: if `H₀` embeds as a copy into `H`
(with `W₀` nonempty and `W₀, W` finite) and `K_{n + r}` admits a local rainbow `k`-coloring for `H`
where `r = Fintype.card W - Fintype.card W₀`, then `K_n` admits a local rainbow
`k ^ (r + 1)`-coloring for `H₀`. -/
theorem HasLocalRainbowColoring.of_copy {W₀ W : Type*} [Fintype W₀] [Fintype W] [Nonempty W₀]
    {n k : ℕ} {H₀ : SimpleGraph W₀} {H : SimpleGraph W} (φ : H₀.Copy H)
    (h : HasLocalRainbowColoring (n + (Fintype.card W - Fintype.card W₀)) H k) :
    HasLocalRainbowColoring n H₀ (k ^ (Fintype.card W - Fintype.card W₀ + 1)) := by
  classical
  set r : ℕ := Fintype.card W - Fintype.card W₀
  let S_compl : Finset W := Finset.univ.filter fun w ↦ w ∉ Set.range φ
  have hS_eq : S_compl = Finset.univ \ Finset.univ.image φ := by
    ext w
    simp [S_compl, Set.mem_range]
  have hS_card : S_compl.card = r := by
    have hφ_inj : Function.Injective (φ : W₀ → W) := φ.injective
    rw [hS_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
  let e_compl : Fin r ≃ S_compl := (Finset.equivFinOfCardEq hS_card).symm
  let ψ_fun : W₀ ⊕ Fin r → W := Sum.elim φ fun i ↦ (e_compl i).1
  have hψ_bij : Function.Bijective ψ_fun := by
    constructor
    · rintro (a | i) (b | j) heq
      · exact congrArg Sum.inl (φ.injective heq)
      · exfalso
        have hmem : (e_compl j).1 ∉ Set.range φ := (Finset.mem_filter.mp (e_compl j).2).2
        exact hmem ⟨a, heq⟩
      · exfalso
        have hmem : (e_compl i).1 ∉ Set.range φ := (Finset.mem_filter.mp (e_compl i).2).2
        exact hmem ⟨b, heq.symm⟩
      · exact congrArg Sum.inr (e_compl.injective (Subtype.ext heq))
    · intro w
      by_cases hw : w ∈ Set.range φ
      · obtain ⟨w₀, rfl⟩ := hw
        exact ⟨.inl w₀, rfl⟩
      · have hw' : w ∈ S_compl := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
        refine ⟨.inr (e_compl.symm ⟨w, hw'⟩), ?_⟩
        simp [ψ_fun]
  let ψ : (H₀ ⊕g (⊥ : SimpleGraph (Fin r))).Copy H :=
    { toHom :=
        { toFun := ψ_fun
          map_rel' := by
            rintro (u | i) (v | j) hadj
            · exact φ.toHom.map_rel (by simpa using hadj)
            · simp at hadj
            · simp at hadj
            · simp at hadj }
      injective' := hψ_bij.injective }
  obtain ⟨f', hf'⟩ := h.of_bijective_copy ψ hψ_bij
  let g_tuple : Fin n → TopEdgeLabeling (Fin n) (Fin (r + 1) → Fin k) :=
    fun v e ↦
      Fin.cons ((f' (Fin.castAdd r v)).pullback (Fin.castAddEmb r) e)
        fun i : Fin r ↦ (f' (Fin.natAdd n i)).pullback (Fin.castAddEmb r) e
  let eqv : (Fin (r + 1) → Fin k) ≃ Fin (k ^ (r + 1)) :=
    (Fintype.equivFin (Fin (r + 1) → Fin k)).trans (finCongr (by simp))
  refine ⟨fun v ↦ (g_tuple v).compRight eqv, fun T₀ ↦ ?_⟩
  let T : (H₀ ⊕g (⊥ : SimpleGraph (Fin r))).Copy (⊤ : SimpleGraph (Fin (n + r))) :=
    { toHom :=
        { toFun := Sum.elim (fun w₀ ↦ Fin.castAdd r (T₀ w₀)) fun i ↦ Fin.natAdd n i
          map_rel' := by
            rintro (u | i) (v | j) hadj
            · exact (Fin.castAdd_injective n r).ne (T₀.injective.ne (by simpa using hadj.ne))
            · simp at hadj
            · simp at hadj
            · simp at hadj }
      injective' := by
        rintro (u | i) (v | j) heq
        · exact congrArg Sum.inl (T₀.injective ((Fin.castAdd_injective n r) heq))
        · exfalso
          have hval : (Fin.castAdd r (T₀ u)).1 = (Fin.natAdd n j).1 := congrArg Fin.val heq
          rw [Fin.val_castAdd, Fin.val_natAdd] at hval
          have hu := (T₀ u).2
          omega
        · exfalso
          have hval : (Fin.natAdd n i).1 = (Fin.castAdd r (T₀ v)).1 := congrArg Fin.val heq
          rw [Fin.val_natAdd, Fin.val_castAdd] at hval
          have hv := (T₀ v).2
          omega
        · exact congrArg Sum.inr ((Fin.natAdd_injective r n) heq) }
  let ι₀ : H₀ →g H₀ ⊕g (⊥ : SimpleGraph (Fin r)) :=
    { toFun := Sum.inl
      map_rel' := fun hadj ↦ by simpa using hadj }
  have hι₀_inj : Function.Injective ι₀.mapEdgeSet := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
    apply Subtype.ext
    have hval : Sym2.map Sum.inl e₁ = Sym2.map Sum.inl e₂ := congrArg Subtype.val heq
    exact (Sym2.map.injective Sum.inl_injective) hval
  have hmap_eq : ∀ e : H₀.edgeSet,
      T.toHom.mapEdgeSet (ι₀.mapEdgeSet e) =
        (Hom.mapEdgeSet ⟨Fin.castAddEmb r, by simp⟩ (T₀.toHom.mapEdgeSet e)) := by
    intro e
    apply Subtype.ext
    simp [Hom.mapEdgeSet, Sym2.map_map, T, ι₀, Function.comp_def]
  obtain ⟨w_sum, hw_sum⟩ := hf' T
  rcases w_sum with w₀ | i
  · refine ⟨w₀, fun e₁ e₂ heq ↦ ?_⟩
    have htup : g_tuple (T₀ w₀) (T₀.toHom.mapEdgeSet e₁) =
        g_tuple (T₀ w₀) (T₀.toHom.mapEdgeSet e₂) := eqv.injective heq
    have h0 := congrFun htup 0
    simp only [g_tuple, Fin.cons_zero, TopEdgeLabeling.pullback, EdgeLabeling.pullback_apply] at h0
    have hpull :
        EdgeLabeling.pullback (f' (T (.inl w₀))) T.toHom (ι₀.mapEdgeSet e₁) =
          EdgeLabeling.pullback (f' (T (.inl w₀))) T.toHom (ι₀.mapEdgeSet e₂) := by
      change f' (Fin.castAdd r (T₀ w₀)) (T.toHom.mapEdgeSet (ι₀.mapEdgeSet e₁)) =
        f' (Fin.castAdd r (T₀ w₀)) (T.toHom.mapEdgeSet (ι₀.mapEdgeSet e₂))
      rw [hmap_eq e₁, hmap_eq e₂]
      exact h0
    exact hι₀_inj (hw_sum hpull)
  · refine ⟨Classical.arbitrary W₀, fun e₁ e₂ heq ↦ ?_⟩
    let w₀ := Classical.arbitrary W₀
    have htup : g_tuple (T₀ w₀) (T₀.toHom.mapEdgeSet e₁) =
        g_tuple (T₀ w₀) (T₀.toHom.mapEdgeSet e₂) := eqv.injective heq
    have hi := congrFun htup i.succ
    simp only [g_tuple, Fin.cons_succ, TopEdgeLabeling.pullback, EdgeLabeling.pullback_apply] at hi
    have hpull :
        EdgeLabeling.pullback (f' (T (.inr i))) T.toHom (ι₀.mapEdgeSet e₁) =
          EdgeLabeling.pullback (f' (T (.inr i))) T.toHom (ι₀.mapEdgeSet e₂) := by
      change f' (Fin.natAdd n i) (T.toHom.mapEdgeSet (ι₀.mapEdgeSet e₁)) =
        f' (Fin.natAdd n i) (T.toHom.mapEdgeSet (ι₀.mapEdgeSet e₂))
      rw [hmap_eq e₁, hmap_eq e₂]
      exact hi
    exact hι₀_inj (hw_sum hpull)

/-- Quantitative local rainbow number bound along an arbitrary copy `φ : H₀.Copy H` (`W₀`
nonempty): `C(n, H₀) ≤ C(n + r, H) ^ (r + 1)` where `r = Fintype.card W - Fintype.card W₀`. -/
theorem localRainbowNumber_le_pow_of_copy {W₀ W : Type*} [Fintype W₀] [Fintype W] [Nonempty W₀]
    {n : ℕ} {H₀ : SimpleGraph W₀} {H : SimpleGraph W} (φ : H₀.Copy H) :
    localRainbowNumber n H₀ ≤
      localRainbowNumber (n + (Fintype.card W - Fintype.card W₀)) H ^
        (Fintype.card W - Fintype.card W₀ + 1) := by
  have hW : Nonempty W := ⟨φ (Classical.arbitrary W₀)⟩
  exact localRainbowNumber_le_of_hasLocalRainbowColoring
    ((hasLocalRainbowColoring_localRainbowNumber
      (n + (Fintype.card W - Fintype.card W₀)) H).of_copy φ)

/-- Polynomial lower-bound transfer along an arbitrary copy `φ : H₀.Copy H`: if
`n ^ α = O(C(n, H₀))` with `0 < α` and `W₀` nonempty, then
`n ^ (α / (|W| - |W₀| + 1)) = O(C(n, H))`. -/
theorem isBigO_rpow_localRainbowNumber_of_copy {W₀ W : Type*} [Fintype W₀] [Fintype W]
    [Nonempty W₀] {H₀ : SimpleGraph W₀} {H : SimpleGraph W} (φ : H₀.Copy H) {α : ℝ}
    (hα : 0 < α)
    (h : (fun n : ℕ ↦ (n : ℝ) ^ α) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n H₀ : ℝ))) :
    (fun n : ℕ ↦ (n : ℝ) ^ (α / (Fintype.card W - Fintype.card W₀ + 1 : ℕ))) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n H : ℝ)) := by
  set r : ℕ := Fintype.card W - Fintype.card W₀
  set m : ℕ := r + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨C, hC_pos, hC⟩ := h.exists_pos
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hC.bound
  refine Asymptotics.IsBigO.of_bound
    ((2 : ℝ) ^ (α / (m : ℝ)) * C ^ ((1 : ℝ) / (m : ℝ))) ?_
  filter_upwards [Filter.eventually_ge_atTop (max (N₁ + r) (2 * r + 2))] with N hN
  set n : ℕ := N - r
  have hn_eq : n + r = N := by omega
  have hn_ge : N₁ ≤ n := by omega
  have hN_le : N ≤ 2 * n := by omega
  have hdiv_le : (N : ℝ) / 2 ≤ (n : ℝ) := by
    have hN_real : (N : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hN_le
    linarith
  have hrpow1 : ((N : ℝ) / 2) ^ α ≤ (n : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) hdiv_le hα.le
  have hbound_n : (n : ℝ) ^ α ≤ C * (localRainbowNumber n H₀ : ℝ) := by
    have hb := hN₁ n hn_ge
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α),
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb
  have hpow_le :
      (localRainbowNumber n H₀ : ℝ) ≤ (localRainbowNumber N H : ℝ) ^ m := by
    have hnat := localRainbowNumber_le_pow_of_copy (n := n) φ
    rw [show Fintype.card W - Fintype.card W₀ = r from rfl, hn_eq] at hnat
    exact_mod_cast hnat
  have hcomb : ((N : ℝ) / 2) ^ α ≤ C * ((localRainbowNumber N H : ℝ) ^ m) :=
    hrpow1.trans (hbound_n.trans (mul_le_mul_of_nonneg_left hpow_le hC_pos.le))
  have hexp :
      (((N : ℝ) / 2) ^ α) ^ ((1 : ℝ) / (m : ℝ)) ≤
        (C * ((localRainbowNumber N H : ℝ) ^ m)) ^ ((1 : ℝ) / (m : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hcomb (by positivity)
  have hlhs :
      (((N : ℝ) / 2) ^ α) ^ ((1 : ℝ) / (m : ℝ)) =
        (N : ℝ) ^ (α / (m : ℝ)) / (2 : ℝ) ^ (α / (m : ℝ)) := by
    rw [← Real.rpow_mul (by positivity), mul_one_div,
      Real.div_rpow (Nat.cast_nonneg N) (by positivity)]
  have hrhs :
      (C * ((localRainbowNumber N H : ℝ) ^ m)) ^ ((1 : ℝ) / (m : ℝ)) =
        C ^ ((1 : ℝ) / (m : ℝ)) * (localRainbowNumber N H : ℝ) := by
    rw [Real.mul_rpow hC_pos.le (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  rw [hlhs, hrhs, div_le_iff₀ (by positivity)] at hexp
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith

end GraphSubsetsAndCopies

section PreliminaryLemmas

private lemma card_filter_product_eq_sum_fst {α β : Type*} (I : Finset α) (J : Finset β)
    (R : α × β → Prop) [DecidablePred R] :
    ((I ×ˢ J).filter R).card = ∑ a ∈ I, (J.filter fun b ↦ R (a, b)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.card_filter]

private lemma card_filter_product_eq_sum_snd {α β : Type*} (I : Finset α) (J : Finset β)
    (R : α × β → Prop) [DecidablePred R] :
    ((I ×ˢ J).filter R).card = ∑ b ∈ J, (I.filter fun a ↦ R (a, b)).card := by
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.card_filter]

private lemma sq_div_three_le_monochromatic_pairs {n k : ℕ} (hk : 1 ≤ k) (hn : 3 * k ≤ n) :
    (n : ℝ) ^ 2 / (3 * (k : ℝ)) ≤ (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) := by
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_real : 3 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hstep : (n : ℝ) / (3 * (k : ℝ)) ≤ (n : ℝ) / (k : ℝ) - 1 := by
    refine le_of_mul_le_mul_left ?_ hk_rpos
    have hlhs : (k : ℝ) * ((n : ℝ) / (3 * (k : ℝ))) = (n : ℝ) / 3 := by
      field_simp [hk_rpos.ne']
    have hrhs : (k : ℝ) * ((n : ℝ) / (k : ℝ) - 1) = (n : ℝ) - (k : ℝ) := by
      field_simp [hk_rpos.ne']
    linarith
  calc (n : ℝ) ^ 2 / (3 * (k : ℝ))
      = (n : ℝ) * ((n : ℝ) / (3 * (k : ℝ))) := by ring
    _ ≤ (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg n)

private lemma star_pair_bound_of_ge {n k : ℕ} (hk : 3 ≤ k) (hn : 2 * k ^ 2 ≤ n) {s : ℝ}
    (hs : ((n : ℝ) - 1) / (k : ℝ) ≤ s) :
    (n : ℝ) ^ 2 / (12 * (k : ℝ) ^ 3) ≤ s * (s / (k : ℝ) - 1) := by
  have hn18 : (18 : ℝ) ≤ (n : ℝ) := by
    have hnat : 18 ≤ n := by nlinarith
    exact_mod_cast hnat
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hk2_le : 2 * (k : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hS1 : (17 : ℝ) / 18 * ((n : ℝ) / (k : ℝ)) ≤ s := by
    have h1 : (17 : ℝ) / 18 * (n : ℝ) ≤ (n : ℝ) - 1 := by linarith
    have h2 := div_le_div_of_nonneg_right h1 hk_rpos.le
    rw [mul_div_assoc] at h2
    exact h2.trans hs
  have hS2 : (4 : ℝ) / 9 * ((n : ℝ) / (k : ℝ) ^ 2) ≤ s / (k : ℝ) - 1 := by
    have hdiv : ((n : ℝ) - 1) / (k : ℝ) ^ 2 ≤ s / (k : ℝ) := by
      have hstep := div_le_div_of_nonneg_right hs hk_rpos.le
      rwa [div_div, ← sq] at hstep
    have h2 : (4 : ℝ) / 9 * ((n : ℝ) / (k : ℝ) ^ 2) + 1 ≤ ((n : ℝ) - 1) / (k : ℝ) ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hk2_pos
      have hlhs :
          (k : ℝ) ^ 2 * ((4 : ℝ) / 9 * ((n : ℝ) / (k : ℝ) ^ 2) + 1) =
            (4 : ℝ) / 9 * (n : ℝ) + (k : ℝ) ^ 2 := by
        field_simp [hk2_pos.ne']
      have hrhs : (k : ℝ) ^ 2 * (((n : ℝ) - 1) / (k : ℝ) ^ 2) = (n : ℝ) - 1 := by
        field_simp [hk2_pos.ne']
      linarith
    linarith
  calc (n : ℝ) ^ 2 / (12 * (k : ℝ) ^ 3)
      ≤ ((17 : ℝ) / 18 * ((n : ℝ) / (k : ℝ))) *
          ((4 : ℝ) / 9 * ((n : ℝ) / (k : ℝ) ^ 2)) := by
        have heq1 :
            ((17 : ℝ) / 18 * ((n : ℝ) / (k : ℝ))) *
                ((4 : ℝ) / 9 * ((n : ℝ) / (k : ℝ) ^ 2)) =
              (34 / 81 : ℝ) * ((n : ℝ) ^ 2 / (k : ℝ) ^ 3) := by ring
        have heq2 :
            (n : ℝ) ^ 2 / (12 * (k : ℝ) ^ 3) =
              (1 / 12 : ℝ) * ((n : ℝ) ^ 2 / (k : ℝ) ^ 3) := by ring
        rw [heq1, heq2]
        have hnn : 0 ≤ (n : ℝ) ^ 2 / (k : ℝ) ^ 3 := by positivity
        linarith
    _ ≤ s * (s / (k : ℝ) - 1) :=
        mul_le_mul hS1 hS2 (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans hS1)

/-- Star counting lemma: for `3 ≤ k`, `2 * k ^ 2 ≤ n`, and any `n` `k`-colorings `f` of `K_n`,
there exist a center vertex `x`, a subset `S` of size between `(n - 1) / k` and `n / k + 1` not
containing `x` whose incident edges at `x` are monochromatic under `f x`, and
`P = Finset.univ \ insert x S`, such that at least `n ^ 3 / (24 * k ^ 3)` triples
`((s, s'), p) ∈ S.offDiag ×ˢ P` satisfy `(f p).get x s = (f p).get x s'`. -/
theorem lemma_star {n k : ℕ} (hk : 3 ≤ k) (hn : 2 * k ^ 2 ≤ n)
    (f : Fin n → TopEdgeLabeling (Fin n) (Fin k)) :
    ∃ (x : Fin n) (S P : Finset (Fin n)),
      x ∉ S ∧
      P = Finset.univ \ insert x S ∧
      ((n : ℝ) - 1) / (k : ℝ) ≤ (S.card : ℝ) ∧
      (S.card : ℝ) ≤ (n : ℝ) / (k : ℝ) + 1 ∧
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ (h₁ : x ≠ s₁) (h₂ : x ≠ s₂),
        (f x).get x s₁ h₁ = (f x).get x s₂ h₂) ∧
      (n : ℝ) ^ 3 / (24 * (k : ℝ) ^ 3) ≤
        (((S.offDiag ×ˢ P).filter fun q ↦
          ∃ (h₁ : x ≠ q.1.1) (h₂ : x ≠ q.1.2),
            (f q.2).get x q.1.1 h₁ = (f q.2).get x q.1.2 h₂).card : ℝ) := by
  have hn18 : 18 ≤ n := by nlinarith
  have hk_pos : 0 < k := by omega
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by positivity
  let x : Fin n := ⟨0, by omega⟩
  let U : Finset (Fin n) := Finset.univ.erase x
  let g₀ : Fin n → Fin k := fun u ↦ if h : x ≠ u then (f x).get x u h else ⟨0, hk_pos⟩
  obtain ⟨c, hc⟩ := exists_monochromatic_subset_ge U g₀ (by simp; omega)
  simp only [Fintype.card_fin, U, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    at hc
  let C : Finset (Fin n) := U.filter fun u ↦ g₀ u = c
  let m : ℕ := (n + k - 2) / k
  have hm_le_C : m ≤ C.card := by
    have hlt : (n + k - 2) / k < C.card + 1 := by
      rw [Nat.div_lt_iff_lt_mul hk_pos, show (C.card + 1) * k = k * C.card + k by ring]
      change n - 1 ≤ k * C.card at hc
      omega
    omega
  obtain ⟨S, hSC, hS_card⟩ := Finset.exists_subset_card_eq hm_le_C
  have hxS : x ∉ S := fun hx ↦
    Finset.notMem_erase x Finset.univ (Finset.mem_filter.mp (hSC hx)).1
  let P : Finset (Fin n) := Finset.univ \ insert x S
  have hScard_ge : ((n : ℝ) - 1) / (k : ℝ) ≤ (S.card : ℝ) := by
    have hkm_ge : n - 1 ≤ k * m := by
      have hdiv := Nat.div_add_mod (n + k - 2) k
      have hmod : (n + k - 2) % k < k := Nat.mod_lt _ hk_pos
      change n - 1 ≤ k * ((n + k - 2) / k)
      omega
    rw [hS_card, div_le_iff₀' hk_rpos]
    have h1 : ((n - 1 : ℕ) : ℝ) ≤ ((k * m : ℕ) : ℝ) := by exact_mod_cast hkm_ge
    rwa [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_mul] at h1
  have hScard_le : (S.card : ℝ) ≤ (n : ℝ) / (k : ℝ) + 1 := by
    have hkm_le : k * m ≤ n + k := by
      have hle : k * ((n + k - 2) / k) ≤ n + k - 2 := Nat.mul_div_le (n + k - 2) k
      change k * ((n + k - 2) / k) ≤ n + k
      omega
    rw [hS_card]
    refine le_of_mul_le_mul_left ?_ hk_rpos
    have h1 : ((k * m : ℕ) : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast hkm_le
    rw [Nat.cast_mul, Nat.cast_add] at h1
    have hrhs : (k : ℝ) * ((n : ℝ) / (k : ℝ) + 1) = (n : ℝ) + (k : ℝ) := by
      field_simp [hk_rpos.ne']
    linarith
  have hP_real : (n : ℝ) / 2 ≤ (P.card : ℝ) := by
    have hm_upper : m ≤ (n - 2) / 3 + 1 := by
      have hm_eq : m = (n - 2) / k + 1 := by
        change (n + k - 2) / k = (n - 2) / k + 1
        rw [show n + k - 2 = (n - 2) + k by omega]
        exact Nat.add_div_right (n - 2) hk_pos
      have hdiv_le : (n - 2) / k ≤ (n - 2) / 3 := Nat.div_le_div_left hk (by omega)
      omega
    have hP_eq : P.card = n - (m + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem hxS, hS_card]
    have hP_nat : n ≤ 2 * P.card := by omega
    have h1 : (n : ℝ) ≤ 2 * (P.card : ℝ) := by exact_mod_cast hP_nat
    linarith
  have hmono : ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ (h₁ : x ≠ s₁) (h₂ : x ≠ s₂),
      (f x).get x s₁ h₁ = (f x).get x s₂ h₂ := by
    intro s₁ hs₁ s₂ hs₂ h₁ h₂
    have hc₁ : g₀ s₁ = c := (Finset.mem_filter.mp (hSC hs₁)).2
    have hc₂ : g₀ s₂ = c := (Finset.mem_filter.mp (hSC hs₂)).2
    simp [g₀, h₁] at hc₁
    simp [g₀, h₂] at hc₂
    exact hc₁.trans hc₂.symm
  have hfiber_ge : ∀ p ∈ P,
      (n : ℝ) ^ 2 / (12 * (k : ℝ) ^ 3) ≤
        ((S.offDiag.filter fun q ↦
          ∃ (h₁ : x ≠ q.1) (h₂ : x ≠ q.2),
            (f p).get x q.1 h₁ = (f p).get x q.2 h₂).card : ℝ) := by
    intro p _
    let gp : Fin n → Fin k := fun s ↦ if h : x ≠ s then (f p).get x s h else ⟨0, hk_pos⟩
    have hfilt_eq :
        (S.offDiag.filter fun q ↦
          ∃ (h₁ : x ≠ q.1) (h₂ : x ≠ q.2),
            (f p).get x q.1 h₁ = (f p).get x q.2 h₂) =
          S.offDiag.filter fun q ↦ gp q.1 = gp q.2 := by
      ext ⟨s₁, s₂⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      refine and_congr_right fun ⟨hs₁, hs₂, _⟩ ↦ ?_
      have hx₁ : x ≠ s₁ := fun h ↦ hxS (h ▸ hs₁)
      have hx₂ : x ≠ s₂ := fun h ↦ hxS (h ▸ hs₂)
      simp [gp, hx₁, hx₂]
    rw [hfilt_eq]
    exact (star_pair_bound_of_ge hk hn hScard_ge).trans
      (card_monochromatic_ordered_pairs_ge S (by omega) gp)
  refine ⟨x, S, P, hxS, rfl, hScard_ge, hScard_le, hmono, ?_⟩
  rw [card_filter_product_eq_sum_snd, Nat.cast_sum]
  calc (n : ℝ) ^ 3 / (24 * (k : ℝ) ^ 3)
      = ((n : ℝ) / 2) * ((n : ℝ) ^ 2 / (12 * (k : ℝ) ^ 3)) := by ring
    _ ≤ (P.card : ℝ) * ((n : ℝ) ^ 2 / (12 * (k : ℝ) ^ 3)) := by gcongr
    _ = ∑ _p ∈ P, (n : ℝ) ^ 2 / (12 * (k : ℝ) ^ 3) := by simp
    _ ≤ _ := Finset.sum_le_sum fun p hp ↦ hfiber_ge p hp

/-- Matching counting lemma: for `1 ≤ k`, `3 * k ≤ n`, and any `3 * n` `k`-colorings `f` of
`K_{3n}`, there exist a subset `Y` of size `n` and `n` pairwise vertex-disjoint edges `M i` in the
complement of `Y` such that at least `n ^ 3 / (3 * k)` triples `((i, j), p)` with `i ≠ j` and
`p ∈ Y` satisfy `f p (M i) = f p (M j)`. -/
theorem lemma_matching {n k : ℕ} (hk : 1 ≤ k) (hn : 3 * k ≤ n)
    (f : Fin (3 * n) → TopEdgeLabeling (Fin (3 * n)) (Fin k)) :
    ∃ (Y : Finset (Fin (3 * n))) (M : Fin n → Fin (3 * n) × Fin (3 * n)),
      Y.card = n ∧
      (∀ i : Fin n, (M i).1 ∉ Y ∧ (M i).2 ∉ Y ∧ (M i).1 ≠ (M i).2) ∧
      (∀ i j : Fin n, i ≠ j →
        (M i).1 ≠ (M j).1 ∧ (M i).1 ≠ (M j).2 ∧
        (M i).2 ≠ (M j).1 ∧ (M i).2 ≠ (M j).2) ∧
      (n : ℝ) ^ 3 / (3 * (k : ℝ)) ≤
        ((((Finset.univ : Finset (Fin n)).offDiag ×ˢ Y).filter fun q ↦
          ∃ (h₁ : (M q.1.1).1 ≠ (M q.1.1).2) (h₂ : (M q.1.2).1 ≠ (M q.1.2).2),
            (f q.2).get (M q.1.1).1 (M q.1.1).2 h₁ =
              (f q.2).get (M q.1.2).1 (M q.1.2).2 h₂).card : ℝ) := by
  let yEmb : Fin n ↪ Fin (3 * n) :=
    ⟨fun i ↦ ⟨2 * n + i.1, by omega⟩, fun i j h ↦ by
      have hval : 2 * n + i.1 = 2 * n + j.1 := congrArg Fin.val h
      exact Fin.ext (by omega)⟩
  let Y : Finset (Fin (3 * n)) := Finset.univ.image yEmb
  let M : Fin n → Fin (3 * n) × Fin (3 * n) :=
    fun i ↦ (⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩)
  have hY_card : Y.card = n := by
    rw [Finset.card_image_of_injective _ yEmb.injective, Finset.card_fin]
  have hM_ne : ∀ i : Fin n, (M i).1 ≠ (M i).2 := by
    intro i h
    have hval := congrArg Fin.val h
    simp [M] at hval
  have hMY : ∀ i : Fin n, (M i).1 ∉ Y ∧ (M i).2 ∉ Y ∧ (M i).1 ≠ (M i).2 := by
    intro i
    refine ⟨?_, ?_, hM_ne i⟩
    · simp only [Y, Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨j, hj⟩
      have hval : 2 * n + j.1 = 2 * i.1 := congrArg Fin.val hj
      omega
    · simp only [Y, Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨j, hj⟩
      have hval : 2 * n + j.1 = 2 * i.1 + 1 := congrArg Fin.val hj
      omega
  have hM_disj : ∀ i j : Fin n, i ≠ j →
      (M i).1 ≠ (M j).1 ∧ (M i).1 ≠ (M j).2 ∧
      (M i).2 ≠ (M j).1 ∧ (M i).2 ≠ (M j).2 := by
    intro i j hij
    have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (intro h; have hval := congrArg Fin.val h; simp only [M] at hval; omega)
  have hfiber_ge : ∀ p ∈ Y,
      (n : ℝ) ^ 2 / (3 * (k : ℝ)) ≤
        (((Finset.univ : Finset (Fin n)).offDiag.filter fun q ↦
          ∃ (h₁ : (M q.1).1 ≠ (M q.1).2) (h₂ : (M q.2).1 ≠ (M q.2).2),
            (f p).get (M q.1).1 (M q.1).2 h₁ =
              (f p).get (M q.2).1 (M q.2).2 h₂).card : ℝ) := by
    intro p _
    let gp : Fin n → Fin k := fun i ↦ (f p).get (M i).1 (M i).2 (hM_ne i)
    have hfilt_eq :
        ((Finset.univ : Finset (Fin n)).offDiag.filter fun q ↦
          ∃ (h₁ : (M q.1).1 ≠ (M q.1).2) (h₂ : (M q.2).1 ≠ (M q.2).2),
            (f p).get (M q.1).1 (M q.1).2 h₁ =
              (f p).get (M q.2).1 (M q.2).2 h₂) =
          (Finset.univ : Finset (Fin n)).offDiag.filter fun q ↦ gp q.1 = gp q.2 := by
      ext ⟨i, j⟩
      simp [gp, hM_ne]
    rw [hfilt_eq]
    have hcs := card_monochromatic_ordered_pairs_ge (Finset.univ : Finset (Fin n)) hk gp
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    exact (sq_div_three_le_monochromatic_pairs hk hn).trans hcs
  refine ⟨Y, M, hY_card, hMY, hM_disj, ?_⟩
  rw [card_filter_product_eq_sum_snd, Nat.cast_sum]
  calc (n : ℝ) ^ 3 / (3 * (k : ℝ))
      = (Y.card : ℝ) * ((n : ℝ) ^ 2 / (3 * (k : ℝ))) := by rw [hY_card]; ring
    _ = ∑ _p ∈ Y, (n : ℝ) ^ 2 / (3 * (k : ℝ)) := by simp
    _ ≤ _ := Finset.sum_le_sum fun p hp ↦ hfiber_ge p hp

/-- Bipartite star/clique counting lemma: for `1 ≤ k`, `3 * k ≤ n`, and any `2 * n` `k`-colorings
`f` of `K_{2n}`, there exist disjoint subsets `A` and `B` of size `n` such that at least
`n ^ 3 / (3 * k)` triples `(a, (b₁, b₂)) ∈ A ×ˢ B.offDiag` satisfy
`(f a).get a b₁ = (f a).get a b₂`. -/
theorem lemma_cliques {n k : ℕ} (hk : 1 ≤ k) (hn : 3 * k ≤ n)
    (f : Fin (2 * n) → TopEdgeLabeling (Fin (2 * n)) (Fin k)) :
    ∃ A B : Finset (Fin (2 * n)),
      A.card = n ∧
      B.card = n ∧
      Disjoint A B ∧
      (n : ℝ) ^ 3 / (3 * (k : ℝ)) ≤
        (((A ×ˢ B.offDiag).filter fun q ↦
          ∃ (h₁ : q.1 ≠ q.2.1) (h₂ : q.1 ≠ q.2.2),
            (f q.1).get q.1 q.2.1 h₁ = (f q.1).get q.1 q.2.2 h₂).card : ℝ) := by
  have hk_pos : 0 < k := by omega
  let aEmb : Fin n ↪ Fin (2 * n) := Fin.castLEEmb (by omega)
  let bEmb : Fin n ↪ Fin (2 * n) :=
    ⟨fun i ↦ ⟨n + i.1, by omega⟩, fun i j h ↦ by
      have hval : n + i.1 = n + j.1 := congrArg Fin.val h
      exact Fin.ext (by omega)⟩
  let A : Finset (Fin (2 * n)) := Finset.univ.image aEmb
  let B : Finset (Fin (2 * n)) := Finset.univ.image bEmb
  have hA_card : A.card = n := by
    rw [Finset.card_image_of_injective _ aEmb.injective, Finset.card_fin]
  have hB_card : B.card = n := by
    rw [Finset.card_image_of_injective _ bEmb.injective, Finset.card_fin]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    simp only [A, B, Finset.mem_image, Finset.mem_univ, true_and] at hvA hvB
    obtain ⟨i, rfl⟩ := hvA
    obtain ⟨j, hj⟩ := hvB
    have hval : n + j.1 = i.1 := congrArg Fin.val hj
    omega
  have hAB_ne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b :=
    fun a ha b hb h ↦ Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  have hfiber_ge : ∀ a ∈ A,
      (n : ℝ) ^ 2 / (3 * (k : ℝ)) ≤
        ((B.offDiag.filter fun q ↦
          ∃ (h₁ : a ≠ q.1) (h₂ : a ≠ q.2),
            (f a).get a q.1 h₁ = (f a).get a q.2 h₂).card : ℝ) := by
    intro a ha
    let ga : Fin (2 * n) → Fin k :=
      fun b ↦ if h : a ≠ b then (f a).get a b h else ⟨0, hk_pos⟩
    have hfilt_eq :
        (B.offDiag.filter fun q ↦
          ∃ (h₁ : a ≠ q.1) (h₂ : a ≠ q.2),
            (f a).get a q.1 h₁ = (f a).get a q.2 h₂) =
          B.offDiag.filter fun q ↦ ga q.1 = ga q.2 := by
      ext ⟨b₁, b₂⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      refine and_congr_right fun ⟨hb₁, hb₂, _⟩ ↦ ?_
      have h₁ := hAB_ne a ha b₁ hb₁
      have h₂ := hAB_ne a ha b₂ hb₂
      simp [ga, h₁, h₂]
    rw [hfilt_eq]
    have hcs := card_monochromatic_ordered_pairs_ge B hk ga
    rw [hB_card] at hcs
    exact (sq_div_three_le_monochromatic_pairs hk hn).trans hcs
  refine ⟨A, B, hA_card, hB_card, hdisj, ?_⟩
  rw [card_filter_product_eq_sum_fst, Nat.cast_sum]
  calc (n : ℝ) ^ 3 / (3 * (k : ℝ))
      = (A.card : ℝ) * ((n : ℝ) ^ 2 / (3 * (k : ℝ))) := by rw [hA_card]; ring
    _ = ∑ _a ∈ A, (n : ℝ) ^ 2 / (3 * (k : ℝ)) := by simp
    _ ≤ _ := Finset.sum_le_sum fun a ha ↦ hfiber_ge a ha

/-- Complete-subgraph edge counting lemma: for `1 ≤ k`, `2 ≤ n`, `2 * k ≤ n ^ 2`, and any `3 * n`
`k`-colorings `f` of `K_{3n}`, there exist disjoint subsets `X` of size `n` and `L` of size `2 * n`
such that, writing `E_L` for the finset of edges of `K_{3n}` induced by `L`, at least
`n ^ 5 / (3 * k)` triples `(b, (e₁, e₂)) ∈ X ×ˢ E_L.offDiag` satisfy `f b e₁ = f b e₂`. -/
theorem lemma_kst {n k : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (hkn : 2 * k ≤ n ^ 2)
    (f : Fin (3 * n) → TopEdgeLabeling (Fin (3 * n)) (Fin k)) :
    ∃ X L : Finset (Fin (3 * n)),
      X.card = n ∧
      L.card = 2 * n ∧
      Disjoint X L ∧
      (let E_L : Finset (⊤ : SimpleGraph (Fin (3 * n))).edgeSet :=
        Finset.univ.filter fun e ↦ ∀ v ∈ e.1, v ∈ L
      (n : ℝ) ^ 5 / (3 * (k : ℝ)) ≤
        (((X ×ˢ E_L.offDiag).filter fun q ↦ f q.1 q.2.1 = f q.1 q.2.2).card : ℝ)) := by
  let xEmb : Fin n ↪ Fin (3 * n) := Fin.castLEEmb (by omega)
  let lEmb : Fin (2 * n) ↪ Fin (3 * n) :=
    ⟨fun i ↦ ⟨n + i.1, by omega⟩, fun i j h ↦ by
      have hval : n + i.1 = n + j.1 := congrArg Fin.val h
      exact Fin.ext (by omega)⟩
  let X : Finset (Fin (3 * n)) := Finset.univ.image xEmb
  let L : Finset (Fin (3 * n)) := Finset.univ.image lEmb
  have hX_card : X.card = n := by
    rw [Finset.card_image_of_injective _ xEmb.injective, Finset.card_fin]
  have hL_card : L.card = 2 * n := by
    rw [Finset.card_image_of_injective _ lEmb.injective, Finset.card_fin]
  have hdisj : Disjoint X L := by
    rw [Finset.disjoint_left]
    intro v hvX hvL
    simp only [X, L, Finset.mem_image, Finset.mem_univ, true_and] at hvX hvL
    obtain ⟨i, rfl⟩ := hvX
    obtain ⟨j, hj⟩ := hvL
    have hval : n + j.1 = i.1 := congrArg Fin.val hj
    omega
  refine ⟨X, L, hX_card, hL_card, hdisj, ?_⟩
  let E_L : Finset (⊤ : SimpleGraph (Fin (3 * n))).edgeSet :=
    Finset.univ.filter fun e ↦ ∀ v ∈ e.1, v ∈ L
  change (n : ℝ) ^ 5 / (3 * (k : ℝ)) ≤
    (((X ×ˢ E_L.offDiag).filter fun q ↦ f q.1 q.2.1 = f q.1 q.2.2).card : ℝ)
  have hE_card : E_L.card = n * (2 * n - 1) := by
    refine (card_edgesOn_eq_choose L).trans ?_
    rw [hL_card, Nat.choose_two_right, Nat.mul_assoc 2 n (2 * n - 1),
      Nat.mul_div_cancel_left _ (by decide)]
  have hE_ge_nat : 3 * n ^ 2 ≤ 2 * E_L.card := by
    rw [hE_card]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    have hsub : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
    rw [hsub]
    nlinarith
  have hE_real : (3 : ℝ) / 2 * (n : ℝ) ^ 2 ≤ (E_L.card : ℝ) := by
    have h1 : 3 * (n : ℝ) ^ 2 ≤ 2 * (E_L.card : ℝ) := by exact_mod_cast hE_ge_nat
    linarith
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkn_real : 2 * (k : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hkn
  have hfiber_ge : ∀ b ∈ X,
      (n : ℝ) ^ 4 / (3 * (k : ℝ)) ≤
        ((E_L.offDiag.filter fun q ↦ f b q.1 = f b q.2).card : ℝ) := by
    intro b _
    have hcs := card_monochromatic_ordered_pairs_ge E_L hk (f b)
    have hstep : (n : ℝ) ^ 2 / (k : ℝ) ≤ (E_L.card : ℝ) / (k : ℝ) - 1 := by
      have hdiv : ((3 : ℝ) / 2 * (n : ℝ) ^ 2) / (k : ℝ) ≤ (E_L.card : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right hE_real hk_rpos.le
      have h1 : (n : ℝ) ^ 2 / (k : ℝ) + 1 ≤ ((3 : ℝ) / 2 * (n : ℝ) ^ 2) / (k : ℝ) := by
        refine le_of_mul_le_mul_left ?_ hk_rpos
        have hlhs : (k : ℝ) * ((n : ℝ) ^ 2 / (k : ℝ) + 1) = (n : ℝ) ^ 2 + (k : ℝ) := by
          field_simp [hk_rpos.ne']
        have hrhs :
            (k : ℝ) * (((3 : ℝ) / 2 * (n : ℝ) ^ 2) / (k : ℝ)) = (3 : ℝ) / 2 * (n : ℝ) ^ 2 := by
          field_simp [hk_rpos.ne']
        linarith
      linarith
    calc (n : ℝ) ^ 4 / (3 * (k : ℝ))
        ≤ ((3 : ℝ) / 2 * (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 / (k : ℝ)) := by
          have heq1 : (n : ℝ) ^ 4 / (3 * (k : ℝ)) = (1 / 3 : ℝ) * ((n : ℝ) ^ 4 / (k : ℝ)) := by
            ring
          have heq2 : ((3 : ℝ) / 2 * (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 / (k : ℝ)) =
              (3 / 2 : ℝ) * ((n : ℝ) ^ 4 / (k : ℝ)) := by
            ring
          rw [heq1, heq2]
          have hnn : 0 ≤ (n : ℝ) ^ 4 / (k : ℝ) := by positivity
          linarith
      _ ≤ (E_L.card : ℝ) * ((E_L.card : ℝ) / (k : ℝ) - 1) :=
          mul_le_mul hE_real hstep (by positivity) (by positivity)
      _ ≤ _ := hcs
  rw [card_filter_product_eq_sum_fst, Nat.cast_sum]
  calc (n : ℝ) ^ 5 / (3 * (k : ℝ))
      = (X.card : ℝ) * ((n : ℝ) ^ 4 / (3 * (k : ℝ))) := by rw [hX_card]; ring
    _ = ∑ _b ∈ X, (n : ℝ) ^ 4 / (3 * (k : ℝ)) := by simp
    _ ≤ _ := Finset.sum_le_sum fun b hb ↦ hfiber_ge b hb

end PreliminaryLemmas

end Papers.arxiv_2207_07532
