module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Måns Karlsson, Ola Hössjer, "Classification
   Under Partial Reject Options", arXiv:2202.14011v1, https://arxiv.org/abs/2202.14011. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_14011.IndifferenceZones

/-!
# Discussion Extensions and Indifference-Zone Penalty Repair

Formalization of Section 6 of Karlsson and Hössjer, *Classification Under
Partial Reject Options* (`arXiv:2202.14011v1`), covering covariate-dependent quantile-regression
cost thresholds, wrong-category-count reward functions, the exact indifference-zone representation
together with a compiling counterexample disproving the compiled `g₂` formula on line 822 of
`Class_part_reject_6.tex`, multi-label set-valued classification rewards and their Bayes optimality,
and a non-degenerate witness tying together all Section 6 constructions.

## Main declarations

* `Papers.arxiv_2202_14011.quantileLinkCost`: covariate-dependent quantile-regression cost
  parameter $c(\delta; x) = g^{-1}(x^\top \beta(\delta))$ and monotonicity under monotone link
  functions.
* `Papers.arxiv_2202_14011.wrongCountReward`, `Papers.arxiv_2202_14011.indiffPenaltyOne`,
  `Papers.arxiv_2202_14011.indiffPenaltyTwo`,
  `Papers.arxiv_2202_14011.indiffPenaltyTwoCompiled`,
  `Papers.arxiv_2202_14011.indiffPenaltyPair`,
  `Papers.arxiv_2202_14011.wrongCountReward_eq_indiffReward`,
  `Papers.arxiv_2202_14011.exists_wrongCountReward_indiffPenaltyTwoCompiled_ne`,
  `Papers.arxiv_2202_14011.isBayesOptimalAt_wrongCountReward_indiffOptClassifier`:
  wrong-category-count rewards, exact equivalence between `wrongCountReward` (with repaired
  `indiffPenaltyTwo`) and `indiffReward`, compiling disproof of `indiffPenaltyTwoCompiled`, and
  Bayes optimality of `indiffOptClassifier`.
* `Papers.arxiv_2202_14011.multiLabelMapReward`,
  `Papers.arxiv_2202_14011.multiLabelInclReward`,
  `Papers.arxiv_2202_14011.multiLabelCondValue`,
  `Papers.arxiv_2202_14011.isBayesOptimalAt_multiLabelMapReward`,
  `Papers.arxiv_2202_14011.multiLabelCondValue_inclReward`,
  `Papers.arxiv_2202_14011.exists_isBayesOptimalAt_multiLabelInclReward`: multi-label zero-one
  and inclusion rewards, conditional value formulas, and Bayes optimality.
* `Papers.arxiv_2202_14011.exists_nondegenerate_discussion_witness`: concrete Section 6
  witness verifying the covariate quantile link, wrong-count equivalence and Bayes optimality, and
  multi-label MAP/inclusion optimality on a non-uniform finite model.

## Source correspondence

From `Class_part_reject_6.tex`, Section 6 (lines 805--828):

* Heteroscedastic quantile regression link: `quantileLinkCost`, `monotone_quantileLinkCost`.
* Equation (59) and indifference-zone penalty terms `g₁, g₂`: `wrongCountReward`,
  `indiffPenaltyOne`, `indiffPenaltyTwo`, `indiffPenaltyPair`, `wrongCountReward_eq_indiffReward`,
  `isBayesOptimalAt_wrongCountReward_indiffOptClassifier`.
* Multi-label MAP and size-penalized inclusion rewards: `multiLabelMapReward`,
  `multiLabelInclReward`, `multiLabelCondValue`, `isBayesOptimalAt_multiLabelMapReward`,
  `multiLabelCondValue_inclReward`, `exists_isBayesOptimalAt_multiLabelInclReward`.

## Formalization Notes

* Section 6, `Class_part_reject_6.tex` line 822: the compiled formula
  `g₂(0, m₁, m) = 1(m = m₁ + 1) - r 1(m = m₁ and m₂ = 0)` checks `m = m₁ and m₂ = 0` (which
  holds for every subset `I ⊆ {1, ..., N}` of block 1 rather than only `I = ∅`) instead of
  `m = 0` (or `m = 0 and m₁ = 0 and m₂ = 0`), causing `wrongCountReward` to return `r` rather
  than `0` on nonempty subsets of block 1 (`exists_wrongCountReward_indiffPenaltyTwoCompiled_ne`
  for `N ≥ 1`, `r ≠ 0`). Repairing the second indicator in `indiffPenaltyTwo` recovers exact
  equality with `indiffReward N r` (`wrongCountReward_eq_indiffReward`).
-/

public section

open MeasureTheory

namespace Papers.arxiv_2202_14011

/-! ### Section 6: Covariate links, wrong-count penalties, and multi-label rules -/

section Discussion

/-- Covariate-dependent quantile-regression cost $c(\delta; x) = g^{-1}(x^\top \beta(\delta))$
generalizing conformal cutoffs to heteroscedastic regression covariates. -/
def quantileLinkCost {p : ℕ} (gInv : ℝ → ℝ) (β : ℝ → Fin p → ℝ) (δ : ℝ) (x : Fin p → ℝ) : ℝ :=
  gInv (∑ k : Fin p, x k * β δ k)

lemma quantileLinkCost_def {p : ℕ} (gInv : ℝ → ℝ) (β : ℝ → Fin p → ℝ) :
    quantileLinkCost gInv β = fun δ x ↦ gInv (∑ k : Fin p, x k * β δ k) := by rfl

@[simp, grind =]
lemma quantileLinkCost_apply {p : ℕ} (gInv : ℝ → ℝ) (β : ℝ → Fin p → ℝ) (δ : ℝ)
    (x : Fin p → ℝ) :
    quantileLinkCost gInv β δ x = gInv (∑ k : Fin p, x k * β δ k) := by rfl

/-- Monotonicity in $\delta$ of `quantileLinkCost` when `gInv` is monotone, covariates `x` are
nonnegative, and quantile regression slopes `β · k` are monotone in $\delta$. -/
lemma monotone_quantileLinkCost {p : ℕ} {gInv : ℝ → ℝ} (hg : Monotone gInv)
    {β : ℝ → Fin p → ℝ} (hβ : ∀ k, Monotone (fun δ ↦ β δ k)) {x : Fin p → ℝ}
    (hx : ∀ k, 0 ≤ x k) :
    Monotone (fun δ ↦ quantileLinkCost gInv β δ x) := fun δ₁ δ₂ hδ ↦ by
  simp only [quantileLinkCost_apply]
  exact hg (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hβ k hδ) (hx k))

/-- Wrong-category-count reward function
$R(\mathcal{I}, i) = 1(i \in \mathcal{I}) - g_{k(i)}(|\mathcal{I}_{k(i)} \setminus \{i\}|,
|\mathcal{I}| - |\mathcal{I}_{k(i)}|, |\mathcal{I}|)$. -/
def wrongCountReward {K : ℕ} {κ : Type*} [DecidableEq κ] (blockOf : κ → Fin K)
    (g : Fin K → ℕ → ℕ → ℕ → ℝ) (I : Finset κ) (i : κ) : ℝ :=
  (if i ∈ I then 1 else 0) -
    g (blockOf i) (blockSlice blockOf I (blockOf i) \ {i}).card
      (I.card - (blockSlice blockOf I (blockOf i)).card) I.card

lemma wrongCountReward_def {K : ℕ} {κ : Type*} [DecidableEq κ] (blockOf : κ → Fin K)
    (g : Fin K → ℕ → ℕ → ℕ → ℝ) (I : Finset κ) :
    wrongCountReward blockOf g I = fun i ↦ (if i ∈ I then 1 else 0) -
      g (blockOf i) (blockSlice blockOf I (blockOf i) \ {i}).card
        (I.card - (blockSlice blockOf I (blockOf i)).card) I.card := by rfl

@[simp, grind =]
lemma wrongCountReward_apply {K : ℕ} {κ : Type*} [DecidableEq κ] (blockOf : κ → Fin K)
    (g : Fin K → ℕ → ℕ → ℕ → ℝ) (I : Finset κ) (i : κ) :
    wrongCountReward blockOf g I i = (if i ∈ I then 1 else 0) -
      g (blockOf i) (blockSlice blockOf I (blockOf i) \ {i}).card
        (I.card - (blockSlice blockOf I (blockOf i)).card) I.card := by rfl

/-- Penalty term $g_1(m_1, m_2, m) = 1(m = m_1 + m_2 + 1 \wedge (m_1, m_2) \ne (0, 0))$ for true
category in block 1 (`0 : Fin 2`). -/
def indiffPenaltyOne (m₁ m₂ m : ℕ) : ℝ :=
  if m = m₁ + m₂ + 1 ∧ (m₁, m₂) ≠ (0, 0) then 1 else 0

lemma indiffPenaltyOne_def :
    indiffPenaltyOne = fun m₁ m₂ m ↦
      if m = m₁ + m₂ + 1 ∧ (m₁, m₂) ≠ (0, 0) then 1 else 0 := by rfl

@[grind =]
lemma indiffPenaltyOne_apply (m₁ m₂ m : ℕ) :
    indiffPenaltyOne m₁ m₂ m =
      if m = m₁ + m₂ + 1 ∧ (m₁, m₂) ≠ (0, 0) then 1 else 0 := by rfl

/-- Repaired penalty term $g_2(m_2, m_1, m) = 1(m = m_2 + m_1 + 1) - r \cdot 1(m = 0 \wedge
m_1 = 0 \wedge m_2 = 0)$ for true category in block 2 (`1 : Fin 2`, where `Fin.last N` is the sole
member so $|\mathcal{I}_{2, (-i)}| = m_2 = 0$ identically and $|\mathcal{I}| - |\mathcal{I}_2| =
m_1$). -/
def indiffPenaltyTwo (r : ℝ) (m₂ m₁ m : ℕ) : ℝ :=
  (if m = m₂ + m₁ + 1 then 1 else 0) - if m = 0 ∧ m₁ = 0 ∧ m₂ = 0 then r else 0

lemma indiffPenaltyTwo_def (r : ℝ) :
    indiffPenaltyTwo r = fun m₂ m₁ m ↦
      (if m = m₂ + m₁ + 1 then 1 else 0) - if m = 0 ∧ m₁ = 0 ∧ m₂ = 0 then r else 0 := by rfl

@[grind =]
lemma indiffPenaltyTwo_apply (r : ℝ) (m₂ m₁ m : ℕ) :
    indiffPenaltyTwo r m₂ m₁ m =
      (if m = m₂ + m₁ + 1 then 1 else 0) - if m = 0 ∧ m₁ = 0 ∧ m₂ = 0 then r else 0 := by rfl

/-- Literal penalty formula $g_2(0, m_1, m) = 1(m = m_1 + 1) - r \cdot 1(m = m_1 \wedge m_2 = 0)$
taking `(m₂, m₁, m) = (|I_{2,(-i)}|, |I| - |I₂|, |I|)` from the wrong-category-count argument
convention. -/
def indiffPenaltyTwoCompiled (r : ℝ) (m₂ m₁ m : ℕ) : ℝ :=
  (if m = m₁ + 1 then 1 else 0) - if m = m₁ ∧ m₂ = 0 then r else 0

lemma indiffPenaltyTwoCompiled_def (r : ℝ) :
    indiffPenaltyTwoCompiled r = fun m₂ m₁ m ↦
      (if m = m₁ + 1 then 1 else 0) - if m = m₁ ∧ m₂ = 0 then r else 0 := by rfl

@[grind =]
lemma indiffPenaltyTwoCompiled_apply (r : ℝ) (m₂ m₁ m : ℕ) :
    indiffPenaltyTwoCompiled r m₂ m₁ m =
      (if m = m₁ + 1 then 1 else 0) - if m = m₁ ∧ m₂ = 0 then r else 0 := by rfl

/-- Dispatch function combining `indiffPenaltyOne` on block `0` and `g₂` on block `1`. -/
def indiffPenaltyPair (g₂ : ℕ → ℕ → ℕ → ℝ) (k : Fin 2) : ℕ → ℕ → ℕ → ℝ :=
  if k = 0 then indiffPenaltyOne else g₂

lemma indiffPenaltyPair_def (g₂ : ℕ → ℕ → ℕ → ℝ) :
    indiffPenaltyPair g₂ = fun k ↦ if k = 0 then indiffPenaltyOne else g₂ := by rfl

@[grind =]
lemma indiffPenaltyPair_apply (g₂ : ℕ → ℕ → ℕ → ℝ) (k : Fin 2) :
    indiffPenaltyPair g₂ k = if k = 0 then indiffPenaltyOne else g₂ := by rfl

/-- Exact representation of `indiffReward N r` as a `wrongCountReward` with the repaired penalty
functions `indiffPenaltyOne` and `indiffPenaltyTwo`. -/
theorem wrongCountReward_eq_indiffReward (N : ℕ) (r : ℝ) :
    wrongCountReward (indiffBlockOf N) (indiffPenaltyPair (indiffPenaltyTwo r)) =
      indiffReward N r := by
  ext I i
  simp only [wrongCountReward_apply, indiffReward_apply, indiffPenaltyPair]
  by_cases hlast : i = Fin.last N
  · subst hlast
    rw [indiffBlockOf_last]
    simp only [↓reduceIte, one_ne_zero, indiffPenaltyTwo]
    have hslice_last : blockSlice (indiffBlockOf N) I 1 ⊆ {Fin.last N} := fun x hx ↦ by
      rw [mem_blockSlice_iff, indiffBlockOf_apply] at hx
      rw [Finset.mem_singleton]
      by_contra hne
      rw [ite_eq_right hne] at hx
      exact Fin.zero_ne_one hx.2
    have hm2_zero : (blockSlice (indiffBlockOf N) I 1 \ {Fin.last N}).card = 0 := by
      rw [Finset.sdiff_eq_empty_iff_subset.mpr hslice_last, Finset.card_empty]
    have hsub_eq : I.card - (blockSlice (indiffBlockOf N) I 1).card =
        if Fin.last N ∈ I then I.card - 1 else I.card := by
      by_cases hin : Fin.last N ∈ I
      · have hslice_eq : blockSlice (indiffBlockOf N) I 1 = {Fin.last N} := by
          refine Finset.Subset.antisymm hslice_last (Finset.singleton_subset_iff.mpr ?_)
          rw [mem_blockSlice_iff]
          exact ⟨hin, indiffBlockOf_last N⟩
        rw [hslice_eq, Finset.card_singleton, ite_eq_left hin]
      · have hslice_empty : blockSlice (indiffBlockOf N) I 1 = ∅ :=
          Finset.eq_empty_of_forall_notMem fun x hx ↦
            hin (Finset.mem_singleton.mp (hslice_last hx) ▸ (mem_blockSlice_iff _ _ _ _).mp hx |>.1)
        rw [hslice_empty, Finset.card_empty, Nat.sub_zero, ite_eq_right hin]
    rw [hm2_zero, hsub_eq]
    by_cases hin : Fin.last N ∈ I
    · have hcard_pos : 1 ≤ I.card := Finset.card_pos.mpr ⟨Fin.last N, hin⟩
      have hne_empty : I ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨Fin.last N, hin⟩
      rw [ite_eq_left hin, ite_eq_left hin, ite_eq_right hne_empty,
        ite_eq_left (by omega : I.card = 0 + (I.card - 1) + 1),
        ite_eq_right (by omega : ¬ (I.card = 0 ∧ I.card - 1 = 0 ∧ 0 = 0))]
      ring
    · by_cases hI0 : I = ∅
      · subst hI0; simp [hin]
      · have hcard_pos : 0 < I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI0)
        rw [ite_eq_right hin, ite_eq_right hin, ite_eq_right hI0,
          ite_eq_right (by omega : I.card ≠ 0 + I.card + 1),
          ite_eq_right (by omega : ¬ (I.card = 0 ∧ I.card = 0 ∧ 0 = 0))]
        ring
  · have hblk0 : indiffBlockOf N i = 0 := by rw [indiffBlockOf_apply]; exact ite_eq_right hlast
    rw [hblk0, ite_eq_left (rfl : (0 : Fin 2) = 0), ite_eq_right hlast, indiffPenaltyOne]
    have hm2_eq : I.card - (blockSlice (indiffBlockOf N) I 0).card =
        (I \ blockSlice (indiffBlockOf N) I 0).card :=
      (card_sdiff_blockSlice (indiffBlockOf N) I 0).symm
    by_cases hin : i ∈ I
    · have hsub_sdiff : {i} ⊆ blockSlice (indiffBlockOf N) I 0 := by
        intro x hx
        rw [Finset.mem_singleton.mp hx, mem_blockSlice_iff]
        exact ⟨hin, hblk0⟩
      have hm1_card : (blockSlice (indiffBlockOf N) I 0 \ {i}).card + 1 =
          (blockSlice (indiffBlockOf N) I 0).card := by
        rw [Finset.card_sdiff_of_subset hsub_sdiff, Finset.card_singleton]
        have hpos : 0 < (blockSlice (indiffBlockOf N) I 0).card :=
          Finset.card_pos.mpr ⟨i, hsub_sdiff (Finset.mem_singleton_self i)⟩
        omega
      have hcard_eq : I.card = (blockSlice (indiffBlockOf N) I 0 \ {i}).card +
          (I.card - (blockSlice (indiffBlockOf N) I 0).card) + 1 := by
        have hle := card_blockSlice_le (indiffBlockOf N) I 0
        omega
      by_cases hsing : I = {i}
      · have hs0 : (blockSlice (indiffBlockOf N) I 0 \ {i}).card = 0 := by
          subst hsing
          rw [Finset.sdiff_eq_empty_iff_subset.mpr fun x hx ↦
            ((mem_blockSlice_iff _ _ _ _).mp hx).1, Finset.card_empty]
        have hs1 : I.card - (blockSlice (indiffBlockOf N) I 0).card = 0 := by
          subst hsing
          have hsub : blockSlice (indiffBlockOf N) {i} 0 = {i} := by
            ext x
            simp only [mem_blockSlice_iff, Finset.mem_singleton, and_iff_left_iff_imp]
            intro hx
            rwa [hx]
          rw [hsub, Nat.sub_self]
        rw [ite_eq_left hin, ite_eq_left hsing, hs0, hs1]
        norm_num
      · have hne00 : ¬ ((blockSlice (indiffBlockOf N) I 0 \ {i}).card = 0 ∧
            I.card - (blockSlice (indiffBlockOf N) I 0).card = 0) := by
          intro ⟨h1, h2⟩
          have heq1 : (blockSlice (indiffBlockOf N) I 0).card = 1 := by omega
          have heq2 : I.card = 1 := by omega
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp heq2
          exact hsing (by rw [Finset.mem_singleton.mp hin])
        rw [ite_eq_left hin, ite_eq_right hsing,
          ite_eq_left ⟨hcard_eq, by simpa [Prod.ext_iff] using hne00⟩]
        ring
    · have hne_sing : I ≠ {i} := fun h ↦ hin (h ▸ Finset.mem_singleton_self i)
      have hnot_sdiff : i ∉ blockSlice (indiffBlockOf N) I 0 := fun h ↦
        hin (mem_blockSlice_iff _ _ _ _ |>.mp h).1
      have hm1_eq : (blockSlice (indiffBlockOf N) I 0 \ {i}).card =
          (blockSlice (indiffBlockOf N) I 0).card := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hnot_sdiff]
      have hle := card_blockSlice_le (indiffBlockOf N) I 0
      rw [ite_eq_right hin, ite_eq_right hne_sing,
        ite_eq_right (by omega : ¬ (I.card = (blockSlice (indiffBlockOf N) I 0 \ {i}).card +
          (I.card - (blockSlice (indiffBlockOf N) I 0).card) + 1 ∧
          ((blockSlice (indiffBlockOf N) I 0 \ {i}).card,
            I.card - (blockSlice (indiffBlockOf N) I 0).card) ≠ (0, 0)))]
      ring

/-- Disproof of the literal `indiffPenaltyTwoCompiled` formula: when $N \ge 1$ and $r \ne 0$,
evaluating `wrongCountReward` with `indiffPenaltyTwoCompiled r` at `I = {0}` and `i = Fin.last N`
produces a value distinct from `indiffReward N r {0} (Fin.last N)`. -/
theorem exists_wrongCountReward_indiffPenaltyTwoCompiled_ne {N : ℕ} (hN : 0 < N) {r : ℝ}
    (hr : r ≠ 0) :
    ∃ (I : Finset (Fin (N + 1))) (i : Fin (N + 1)),
      wrongCountReward (indiffBlockOf N) (indiffPenaltyPair (indiffPenaltyTwoCompiled r)) I i ≠
        indiffReward N r I i := by
  let i₀ : Fin (N + 1) := (⟨0, hN⟩ : Fin N).castSucc
  refine ⟨{i₀}, Fin.last N, ?_⟩
  have hne : i₀ ≠ Fin.last N := Fin.castSucc_ne_last _
  have hblk_i₀ : indiffBlockOf N i₀ = 0 := indiffBlockOf_castSucc N _
  have hslice : blockSlice (indiffBlockOf N) ({i₀} : Finset (Fin (N + 1))) 1 = ∅ := by
    ext x
    simp only [mem_blockSlice_iff, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    intro hx
    rw [hx, hblk_i₀]
    exact Fin.zero_ne_one
  have hnot : Fin.last N ∉ ({i₀} : Finset (Fin (N + 1))) := by
    simp [Finset.mem_singleton, hne.symm]
  simp only [wrongCountReward_apply, indiffReward_apply, indiffBlockOf_last, indiffPenaltyPair,
    one_ne_zero, ↓reduceIte, indiffPenaltyTwoCompiled, hslice, Finset.empty_sdiff,
    Finset.card_empty, Finset.card_singleton, Nat.sub_zero, hnot, Finset.singleton_ne_empty,
    and_self]
  simpa using hr

/-- Pointwise Bayes optimality of `indiffOptClassifier` under the wrong-category-count reward
`wrongCountReward (indiffBlockOf N) (indiffPenaltyPair (indiffPenaltyTwo r))`. -/
theorem isBayesOptimalAt_wrongCountReward_indiffOptClassifier (N : ℕ) {r : ℝ} (hr : 0 ≤ r)
    {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 ≤ p i) :
    IsBayesOptimalAt
      (wrongCountReward (indiffBlockOf N) (indiffPenaltyPair (indiffPenaltyTwo r)))
      p (indiffOptClassifier N r p) := by
  rw [wrongCountReward_eq_indiffReward]
  exact isBayesOptimalAt_indiffReward_indiffOptClassifier N hr hp

/-- Multi-label zero-one MAP reward $R(\mathcal{I}, \mathcal{J}) = 1(\mathcal{I} = \mathcal{J})$
for set-valued ground truth $\mathcal{J} \subseteq \kappa$. -/
def multiLabelMapReward {κ : Type*} [DecidableEq κ] (I J : Finset κ) : ℝ :=
  if I = J then 1 else 0

lemma multiLabelMapReward_def {κ : Type*} [DecidableEq κ] (I J : Finset κ) :
    multiLabelMapReward I J = if I = J then 1 else 0 := by rfl

@[simp, grind =]
lemma multiLabelMapReward_apply {κ : Type*} [DecidableEq κ] (I J : Finset κ) :
    multiLabelMapReward I J = if I = J then 1 else 0 := by rfl

/-- Multi-label size-penalized inclusion reward
$R(\mathcal{I}, \mathcal{J}) = 1(\mathcal{J} \subseteq \mathcal{I}) - g(|\mathcal{I}|)$. -/
def multiLabelInclReward {κ : Type*} [DecidableEq κ] (g : ℕ → ℝ) (I J : Finset κ) : ℝ :=
  (if J ⊆ I then 1 else 0) - g I.card

lemma multiLabelInclReward_def {κ : Type*} [DecidableEq κ] (g : ℕ → ℝ) (I J : Finset κ) :
    multiLabelInclReward g I J = (if J ⊆ I then 1 else 0) - g I.card := by rfl

@[simp, grind =]
lemma multiLabelInclReward_apply {κ : Type*} [DecidableEq κ] (g : ℕ → ℝ) (I J : Finset κ) :
    multiLabelInclReward g I J = (if J ⊆ I then 1 else 0) - g I.card := by rfl

/-- Conditional value function for multi-label rewards over a posterior `P` on `Finset (Fin N)`. -/
def multiLabelCondValue {N : ℕ} (R : Finset (Fin N) → Finset (Fin N) → ℝ)
    (P : Finset (Fin N) → ℝ) (I : Finset (Fin N)) : ℝ :=
  ∑ J : Finset (Fin N), R I J * P J

lemma multiLabelCondValue_def {N : ℕ} (R : Finset (Fin N) → Finset (Fin N) → ℝ)
    (P : Finset (Fin N) → ℝ) :
    multiLabelCondValue R P = fun I ↦ ∑ J : Finset (Fin N), R I J * P J := by rfl

@[grind =]
lemma multiLabelCondValue_apply {N : ℕ} (R : Finset (Fin N) → Finset (Fin N) → ℝ)
    (P : Finset (Fin N) → ℝ) (I : Finset (Fin N)) :
    multiLabelCondValue R P I = ∑ J : Finset (Fin N), R I J * P J := by rfl

lemma multiLabelCondValue_mapReward {N : ℕ} (P : Finset (Fin N) → ℝ) (I : Finset (Fin N)) :
    multiLabelCondValue multiLabelMapReward P I = P I := by
  rw [multiLabelCondValue, Finset.sum_eq_single I]
  · simp [multiLabelMapReward_apply]
  · intro J _ hJI
    simp [multiLabelMapReward_apply, hJI.symm]
  · simp

/-- Bayes optimality of any mode `Istar` maximizing the set-valued posterior `P` under
`multiLabelMapReward`. -/
theorem isBayesOptimalAt_multiLabelMapReward {N : ℕ} (P : Finset (Fin N) → ℝ)
    {Istar : Finset (Fin N)} (hmax : ∀ I : Finset (Fin N), P I ≤ P Istar) (I : Finset (Fin N)) :
    multiLabelCondValue multiLabelMapReward P I ≤
      multiLabelCondValue multiLabelMapReward P Istar := by
  rw [multiLabelCondValue_mapReward, multiLabelCondValue_mapReward]
  exact hmax I

/-- Under a normalized posterior `∑ J, P J = 1`, the conditional value of `multiLabelInclReward g`
equals the upper-set probability $\sum_{J \subseteq I} P(J)$ minus the size penalty $g(|I|)$. -/
theorem multiLabelCondValue_inclReward {N : ℕ} (g : ℕ → ℝ) {P : Finset (Fin N) → ℝ}
    (hsum : ∑ J : Finset (Fin N), P J = 1) (I : Finset (Fin N)) :
    multiLabelCondValue (multiLabelInclReward g) P I =
      (∑ J ∈ (Finset.univ : Finset (Finset (Fin N))).filter (· ⊆ I), P J) - g I.card := by
  rw [multiLabelCondValue]
  have hterm : ∀ J : Finset (Fin N), multiLabelInclReward g I J * P J =
      (if J ⊆ I then P J else 0) - g I.card * P J := fun J ↦ by
    rw [multiLabelInclReward_apply]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one,
    ← Finset.sum_filter]

/-- Existence of a Bayes-optimal set classifier `Istar` for the multi-label inclusion reward
`multiLabelInclReward g`. -/
theorem exists_isBayesOptimalAt_multiLabelInclReward {N : ℕ} (g : ℕ → ℝ)
    (P : Finset (Fin N) → ℝ) :
    ∃ Istar : Finset (Fin N), ∀ I : Finset (Fin N),
      multiLabelCondValue (multiLabelInclReward g) P I ≤
        multiLabelCondValue (multiLabelInclReward g) P Istar := by
  obtain ⟨Istar, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin N)))
    (multiLabelCondValue (multiLabelInclReward g) P) Finset.univ_nonempty
  exact ⟨Istar, fun I ↦ hmax I (Finset.mem_univ I)⟩

end Discussion

/-! ### Section 6 non-degenerate witness -/

section Witness

/-- Concrete witness demonstrating heteroscedastic quantile-link monotonicity, the wrong-count
indifference representation and penalty discrepancy on a non-trivial 3-category posterior, and
simultaneous multi-label MAP / size-penalized inclusion Bayes optimality on a non-degenerate
distribution over subsets of `Fin 2`. -/
theorem exists_nondegenerate_discussion_witness :
    ∃ (p : Fin 3 → ℝ) (P : Finset (Fin 2) → ℝ) (Istar_map Istar_incl : Finset (Fin 2)),
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      Monotone (fun δ ↦ quantileLinkCost Real.exp (fun δ k ↦ ![δ, 2 * δ] k) δ ![1, 1]) ∧
      IsBayesOptimalAt
        (wrongCountReward (indiffBlockOf 2) (indiffPenaltyPair (indiffPenaltyTwo (1 / 2))))
        p (indiffOptClassifier 2 (1 / 2) p) ∧
      wrongCountReward (indiffBlockOf 2) (indiffPenaltyPair (indiffPenaltyTwoCompiled (1 / 2)))
        {0} 2 ≠ indiffReward 2 (1 / 2) {0} 2 ∧
      (∀ S, 0 < P S) ∧ (∑ S, P S = 1) ∧
      (∀ I, multiLabelCondValue multiLabelMapReward P I ≤
        multiLabelCondValue multiLabelMapReward P Istar_map) ∧
      (∀ I, multiLabelCondValue (multiLabelInclReward (fun m ↦ (m : ℝ) / 4)) P I ≤
        multiLabelCondValue (multiLabelInclReward (fun m ↦ (m : ℝ) / 4)) P Istar_incl) := by
  let p : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  let P : Finset (Fin 2) → ℝ := fun S ↦
    if S = {0} then 1 / 2
    else if S = {1} then 1 / 4
    else if S = ∅ then 1 / 8
    else 1 / 8
  have hp_pos : ∀ i : Fin 3, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp_sum : ∑ i : Fin 3, p i = 1 := by rw [Fin.sum_univ_three]; norm_num [p]
  have hlink : Monotone (fun δ ↦ quantileLinkCost Real.exp (fun δ k ↦ ![δ, 2 * δ] k) δ ![1, 1]) :=
    monotone_quantileLinkCost Real.exp_monotone
      (fun k δ₁ δ₂ hδ ↦ by
        fin_cases k
        · change δ₁ ≤ δ₂; exact hδ
        · change 2 * δ₁ ≤ 2 * δ₂; linarith)
      (fun k ↦ by fin_cases k <;> norm_num)
  have hopt_wc : IsBayesOptimalAt
      (wrongCountReward (indiffBlockOf 2) (indiffPenaltyPair (indiffPenaltyTwo (1 / 2))))
      p (indiffOptClassifier 2 (1 / 2) p) :=
    isBayesOptimalAt_wrongCountReward_indiffOptClassifier 2 (by norm_num) fun i ↦ (hp_pos i).le
  have hdiff : wrongCountReward (indiffBlockOf 2)
      (indiffPenaltyPair (indiffPenaltyTwoCompiled (1 / 2))) {0} 2 ≠
      indiffReward 2 (1 / 2) {0} 2 := by
    have hslice : blockSlice (indiffBlockOf 2) ({0} : Finset (Fin 3)) 1 = ∅ := by
      ext x
      simp only [mem_blockSlice_iff, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      rw [indiffBlockOf_apply]; decide
    have hlast2 : (2 : Fin 3) = Fin.last 2 := rfl
    rw [wrongCountReward_apply, indiffReward_apply, hlast2, indiffBlockOf_last, indiffPenaltyPair,
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hslice, Finset.empty_sdiff, Finset.card_empty,
      Finset.card_singleton, Nat.sub_zero, indiffPenaltyTwoCompiled]
    have hnot2 : Fin.last 2 ∉ ({0} : Finset (Fin 3)) := by decide
    have hneE : ({0} : Finset (Fin 3)) ≠ ∅ := by decide
    have hne_succ : (1 : ℕ) ≠ 1 + 1 := by decide
    rw [ite_eq_right hnot2, ite_eq_right hneE, ite_eq_right hne_succ, ite_eq_left (by decide)]
    norm_num
  have hP_pos : ∀ S : Finset (Fin 2), 0 < P S := fun S ↦ by
    dsimp only [P]; split_ifs <;> norm_num
  have hP_sum : ∑ S : Finset (Fin 2), P S = 1 := by
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by
      decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h0 : P ∅ = 1 / 8 := by simp [P]
    have h1 : P {0} = 1 / 2 := by simp [P]
    have h2 : P {1} = 1 / 4 := by
      have hne : ({1} : Finset (Fin 2)) ≠ {0} := by decide
      simp [P, hne]
    have h3 : P Finset.univ = 1 / 8 := by
      have hne0 : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
      have hne1 : (Finset.univ : Finset (Fin 2)) ≠ {1} := by decide
      simp [P, hne0, hne1]
    rw [h0, h1, h2, h3]; norm_num
  have hmap : ∀ I : Finset (Fin 2),
      multiLabelCondValue multiLabelMapReward P I ≤
        multiLabelCondValue multiLabelMapReward P {0} :=
    isBayesOptimalAt_multiLabelMapReward P fun I ↦ by
      have h1 : P {0} = 1 / 2 := by simp [P]
      rw [h1]
      dsimp only [P]
      split_ifs <;> norm_num
  obtain ⟨Istar_incl, hincl⟩ :=
    exists_isBayesOptimalAt_multiLabelInclReward (fun m : ℕ ↦ (m : ℝ) / 4) P
  exact ⟨p, P, {0}, Istar_incl, hp_pos, hp_sum, hlink, hopt_wc, hdiff, hP_pos, hP_sum, hmap,
    hincl⟩

end Witness

end Papers.arxiv_2202_14011
