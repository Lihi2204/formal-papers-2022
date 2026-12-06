module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonatan Carlos Carranza Alarcón, Vu-Linh
   Nguyen, "Skeptical inferences in multi-label ranking with sets of probabilities",
   arXiv:2210.08576 (v1), https://arxiv.org/abs/2210.08576. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08576.GeneralAlgorithm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disagreement-Set Realizability, Counterexamples to Algorithm 1, and Maximality Repair

This module formalizes the disagreement-set realizability predicate, counterexamples to
Algorithm 1 (including the four-label Example 3 and three- and four-label depth-cutoff
counterexamples), and the exact Maximality repair for Carranza Alarcón and Nguyen,
*"Skeptical inferences in multi-label ranking with sets of probabilities"* (`arXiv:2210.08576v1`),
in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2210_08576.IsRealizableDisagreement`,
  `Papers.arxiv_2210_08576.repairedMaximalSet`,
  `Papers.arxiv_2210_08576.repairedMaximalSet_eq_maximalSet`: realizable disagreement sets
  between complete rankings and exact repair of the Maximality set over all ranking pairs.
- `Papers.arxiv_2210_08576.fin3_nonRealizable_in_checkDisagreementSets`,
  `Papers.arxiv_2210_08576.fin4_exa_nonRealizable_in_checkDisagreementSets`,
  `Papers.arxiv_2210_08576.fin3_fullReversal_not_in_checkDisagreementSets`,
  `Papers.arxiv_2210_08576.exists_fin3_alg1_depth_cutoff_counterexample`,
  `Papers.arxiv_2210_08576.fin3_exists_checkDisagreementSets_pos_of_not_maximal`,
  `Papers.arxiv_2210_08576.exists_alg1_depth_cutoff_counterexample`,
  `Papers.arxiv_2210_08576.exists_maximalPref_not_mem_maximalSet`,
  `Papers.arxiv_2210_08576.exists_not_maximalPref_mem_maximalSet`: counterexamples showing
  that `checkDisagreementSets` produces non-realizable preference sets (such as
  $\{(0, 1), (1, 2)\}$ for $m = 3$ and $\{(1, 0), (2, 1), (3, 2)\}$ for $m = 4$) while omitting
  disagreement sets of size greater than $m - 1$ (such as full reversals of size $3$ at $m = 3$
  and size $6$ at $m = 4$), and that Algorithm 1's update rule (`∪ σ_*` on positive infimum,
  and excluding pairs on non-positive infimum) is inverted relative to `maximalSet`.

## Source correspondence

Source file: `mlc_ranking_credal.tex`:

- Example 3 (`mlc_ranking_credal.tex:371-384`):
  `fin4_exa_nonRealizable_in_checkDisagreementSets`.
- Algorithm 1 (`mlc_ranking_credal.tex:396-456`) and Example 4 (`mlc_ranking_credal.tex:604`)
  repair and counterexamples: `IsRealizableDisagreement`, `repairedMaximalSet`,
  `repairedMaximalSet_eq_maximalSet`, `fin3_nonRealizable_in_checkDisagreementSets`,
  `fin3_fullReversal_not_in_checkDisagreementSets`,
  `exists_fin3_alg1_depth_cutoff_counterexample`,
  `fin3_exists_checkDisagreementSets_pos_of_not_maximal`,
  `exists_alg1_depth_cutoff_counterexample`, `exists_maximalPref_not_mem_maximalSet`,
  `exists_not_maximalPref_mem_maximalSet`.

## Formalization Notes

1. **Algorithm 1 depth cutoff and candidate generation**: In `main()`,
   Algorithm 1 invokes `checkDisagreement(m - 1, \mathcal{W}_{\mathscr{K}}, \emptyset)`, which
   enumerates nonempty opposite-free subsets of size at most $m - 1$. For $m \ge 3$, two complete
   rankings can disagree on up to $\binom{m}{2} > m - 1$ pairs (for instance, $3$ pairs at $m = 3$
   and $6$ pairs at $m = 4$ under full reversal), so valid disagreement sets are omitted
   (`fin3_fullReversal_not_in_checkDisagreementSets`,
   `exists_fin3_alg1_depth_cutoff_counterexample`, `exists_alg1_depth_cutoff_counterexample`),
   while non-transitive opposite-free subsets such as $\{(0, 1), (1, 2)\}$ at $m = 3$ and
   $\{(1, 0), (2, 1), (3, 2)\}$ at $m = 4$ are generated despite not being realizable as
   `disagreementSet σ₁ σ₂` (`fin3_nonRealizable_in_checkDisagreementSets`,
   `fin4_exa_nonRealizable_in_checkDisagreementSets`).
2. **Maximality update inversion (`mlc_ranking_credal.tex:420-421,604`)**:
   Algorithm 1 inserts $\sigma_*$ into $\hat{\mathbb{R}}^M_{\ell_R, \mathcal{P}}$ when the
   infimum over a disagreement set is strictly positive (and Example 4 treats a negative infimum
   as excluding the pair's rankings from $\hat{\mathbb{R}}^M_{\ell_R, \mathcal{P}}$), whereas
   Proposition 1 tests strict dominance $\sigma_1 \sqsupset_{\ell_R, \mathcal{P}} \sigma_2$,
   which eliminates $\sigma_2$ rather than certifying $\sigma_1$
   (`exists_maximalPref_not_mem_maximalSet`, `exists_not_maximalPref_mem_maximalSet`).
   Quantifying over all pairs `(σ₁, σ₂)` (or all realizable disagreement sets) yields
   `repairedMaximalSet_eq_maximalSet`.
-/

public section

namespace Papers.arxiv_2210_08576

open scoped BigOperators

/-! ### Disagreement-set characterization and counterexamples to Algorithm 1 -/

/-- A set $D$ of ordered label pairs is a realizable disagreement set when $D =
\mathscr{I}_{\sigma_1 \neq \sigma_2}$ for some pair of complete rankings $\sigma_1, \sigma_2$.
-/
@[expose] def IsRealizableDisagreement {m : ℕ} (D : Finset (Fin m × Fin m)) : Prop :=
  ∃ σ₁ σ₂ : Ranking m, D = disagreementSet σ₁ σ₂

/-- Unfolding formula for `IsRealizableDisagreement`. -/
lemma isRealizableDisagreement_def {m : ℕ} (D : Finset (Fin m × Fin m)) :
    IsRealizableDisagreement D = (∃ σ₁ σ₂ : Ranking m, D = disagreementSet σ₁ σ₂) := rfl

/-- Characterization of `IsRealizableDisagreement`. -/
@[grind =]
lemma isRealizableDisagreement_iff {m : ℕ} (D : Finset (Fin m × Fin m)) :
    IsRealizableDisagreement D ↔ ∃ σ₁ σ₂ : Ranking m, D = disagreementSet σ₁ σ₂ := Iff.rfl

/-- Repaired Maximality prediction set over a probability set $\mathscr{P}$ under ranking loss,
quantifying directly over all pairs of complete rankings $(\sigma_1, \sigma_2)$ rather than the
truncated non-realizable candidate family `checkDisagreementSets m`. -/
@[expose] def repairedMaximalSet {m : ℕ} (Pset : Set (LabelVec m → ℝ)) : Set (Ranking m) :=
  {σ₂ | ∀ σ₁ : Ranking m,
    ¬ (0 < sInf ((fun P ↦ ∑ p ∈ disagreementSet σ₁ σ₂,
      (marginalProb P p.1 - marginalProb P p.2)) '' Pset))}

/-- Unfolding formula for `repairedMaximalSet`. -/
lemma repairedMaximalSet_def {m : ℕ} (Pset : Set (LabelVec m → ℝ)) :
    repairedMaximalSet Pset =
      {σ₂ | ∀ σ₁ : Ranking m,
        ¬ (0 < sInf ((fun P ↦ ∑ p ∈ disagreementSet σ₁ σ₂,
          (marginalProb P p.1 - marginalProb P p.2)) '' Pset))} := rfl

/-- Membership characterization for `repairedMaximalSet`. -/
@[simp, grind =]
lemma mem_repairedMaximalSet_iff {m : ℕ} (Pset : Set (LabelVec m → ℝ)) (σ₂ : Ranking m) :
    σ₂ ∈ repairedMaximalSet Pset ↔
      ∀ σ₁ : Ranking m,
        ¬ (0 < sInf ((fun P ↦ ∑ p ∈ disagreementSet σ₁ σ₂,
          (marginalProb P p.1 - marginalProb P p.2)) '' Pset)) := Iff.rfl

/-- Exactness of `repairedMaximalSet`: it coincides with `maximalSet rankLoss Pset` for every
set `Pset` of distributions. -/
theorem repairedMaximalSet_eq_maximalSet {m : ℕ} (Pset : Set (LabelVec m → ℝ)) :
    repairedMaximalSet Pset = maximalSet rankLoss Pset := by
  ext σ₂
  simp only [mem_repairedMaximalSet_iff, mem_maximalSet_iff, maximalPref_rankLoss_iff]

/-- Counterexample showing `checkDisagreementSets 3` generates non-realizable preference sets:
$\{(0, 1), (1, 2)\} \in \mathrm{checkDisagreementSets}\;3$, yet no rankings $\sigma_1, \sigma_2$
have $\mathscr{I}_{\sigma_1 \neq \sigma_2} = \{(0, 1), (1, 2)\}$ (by transitivity of strict
preference, $(0, 2)$ would also have to belong to $\mathscr{I}_{\sigma_1 \neq \sigma_2}$). -/
theorem fin3_nonRealizable_in_checkDisagreementSets :
    ({(0, 1), (1, 2)} : Finset (Fin 3 × Fin 3)) ∈ checkDisagreementSets 3 ∧
      ¬ IsRealizableDisagreement ({(0, 1), (1, 2)} : Finset (Fin 3 × Fin 3)) := by
  refine ⟨?_, ?_⟩
  · rw [mem_checkDisagreementSets_iff (by norm_num)]
    refine ⟨by decide, by decide, by decide, by simp only [isOppositeFree_iff]; decide⟩
  · rw [isRealizableDisagreement_iff]
    rintro ⟨σ₁, σ₂, heq⟩
    have h01 : (0, (1 : Fin 3)) ∈ disagreementSet σ₁ σ₂ := by rw [← heq]; decide
    have h12 : (1, (2 : Fin 3)) ∈ disagreementSet σ₁ σ₂ := by rw [← heq]; decide
    rw [mem_disagreementSet] at h01 h12
    have h02 : (0, (2 : Fin 3)) ∈ disagreementSet σ₁ σ₂ :=
      (mem_disagreementSet σ₁ σ₂ _).mpr ⟨lt_trans h01.1 h12.1, lt_trans h12.2 h01.2⟩
    rw [← heq] at h02
    exact absurd h02 (by decide)

/-- Four-label non-realizable candidate set example: `allPairPrefs 4` has cardinality $12$, and
$\{(1, 0), (2, 1), (3, 2)\}$ (corresponding to $\{(2, 1), (3, 2), (4, 3)\}$ in 1-based indexing)
belongs to `checkDisagreementSets 4`, yet is not a realizable disagreement set between any two
complete rankings $\sigma_1, \sigma_2$ (by transitivity of strict preference, $(2, 0)$ would also
have to belong to `disagreementSet σ₁ σ₂`). -/
theorem fin4_exa_nonRealizable_in_checkDisagreementSets :
    (allPairPrefs 4).length = 12 ∧
      ({(1, 0), (2, 1), (3, 2)} : Finset (Fin 4 × Fin 4)) ∈ checkDisagreementSets 4 ∧
      ¬ IsRealizableDisagreement ({(1, 0), (2, 1), (3, 2)} : Finset (Fin 4 × Fin 4)) := by
  refine ⟨by rw [allPairPrefs_length], ?_, ?_⟩
  · rw [mem_checkDisagreementSets_iff (by norm_num)]
    refine ⟨by decide, by decide, by decide, by simp only [isOppositeFree_iff]; decide⟩
  · rw [isRealizableDisagreement_iff]
    rintro ⟨σ₁, σ₂, heq⟩
    have h10 : (1, (0 : Fin 4)) ∈ disagreementSet σ₁ σ₂ := by rw [← heq]; decide
    have h21 : (2, (1 : Fin 4)) ∈ disagreementSet σ₁ σ₂ := by rw [← heq]; decide
    rw [mem_disagreementSet] at h10 h21
    have h20 : (2, (0 : Fin 4)) ∈ disagreementSet σ₁ σ₂ :=
      (mem_disagreementSet σ₁ σ₂ _).mpr ⟨lt_trans h21.1 h10.1, lt_trans h10.2 h21.2⟩
    rw [← heq] at h20
    exact absurd h20 (by decide)

/-- Counterexample showing `checkDisagreementSets 3` omits realizable disagreement sets of
size $3 > 3 - 1$: for $\sigma_1 = \mathrm{id}$ and $\sigma_2 = \overline{\mathrm{id}}$,
$\mathscr{I}_{\sigma_1 \neq \sigma_2} = \{(0, 1), (0, 2), (1, 2)\}$ has cardinality $3$ and
does not belong to `checkDisagreementSets 3`. -/
theorem fin3_fullReversal_not_in_checkDisagreementSets :
    let σ₁ : Ranking 3 := Equiv.refl (Fin 3)
    let σ₂ : Ranking 3 := reverseRanking (Equiv.refl (Fin 3))
    disagreementSet σ₁ σ₂ = {(0, 1), (0, 2), (1, 2)} ∧
      (disagreementSet σ₁ σ₂).card = 3 ∧
      disagreementSet σ₁ σ₂ ∉ checkDisagreementSets 3 := by
  intro σ₁ σ₂
  have hdis : disagreementSet σ₁ σ₂ = {(0, 1), (0, 2), (1, 2)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [σ₁, σ₂, mem_disagreementSet, reverseRanking_symm_apply]
  refine ⟨hdis, by rw [hdis]; decide, ?_⟩
  rw [mem_checkDisagreementSets_iff (by norm_num), hdis]
  simp only [isOppositeFree_iff]
  decide

private lemma isProbDist_comb4 {m : ℕ} {Q₀ Q₁ Q₂ Q₃ : LabelVec m → ℝ}
    (h₀ : ProbabilityTheory.IsProbDist Q₀) (h₁ : ProbabilityTheory.IsProbDist Q₁)
    (h₂ : ProbabilityTheory.IsProbDist Q₂) (h₃ : ProbabilityTheory.IsProbDist Q₃)
    {a₀ a₁ a₂ a₃ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hsum : a₀ + a₁ + a₂ + a₃ = 1) :
    ProbabilityTheory.IsProbDist (a₀ • Q₀ + a₁ • Q₁ + a₂ • Q₂ + a₃ • Q₃) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := h₀.nonneg y; have := h₁.nonneg y; have := h₂.nonneg y; have := h₃.nonneg y
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h₀.sum_eq_one, h₁.sum_eq_one, h₂.sum_eq_one, h₃.sum_eq_one,
      mul_one, hsum]

private lemma isCredalSet_segment {m : ℕ} {P₀ P₁ : LabelVec m → ℝ}
    (h₀ : ProbabilityTheory.IsProbDist P₀) (h₁ : ProbabilityTheory.IsProbDist P₁) :
    IsCredalSet (segment ℝ P₀ P₁) := by
  rw [isCredalSet_iff, isProbSet_iff]
  refine ⟨⟨⟨P₀, left_mem_segment ℝ P₀ P₁⟩, ?_⟩, convex_segment P₀ P₁⟩
  intro P hP
  rw [segment_eq_image'] at hP
  rcases hP with ⟨t, ht, rfl⟩
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hcomb : P₀ y + t * (P₁ y - P₀ y) = (1 - t) * P₀ y + t * P₁ y := by ring
    rw [hcomb]
    have ht0 : 0 ≤ t := ht.1; have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hy0 := h₀.nonneg y; have hy1 := h₁.nonneg y
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      h₀.sum_eq_one, h₁.sum_eq_one]; ring

private lemma marginalProb_pi_single {m : ℕ} (y₀ : LabelVec m) (i : Fin m) :
    marginalProb (Pi.single y₀ (1 : ℝ)) i = if y₀ i = true then 1 else 0 := by
  rw [marginalProb_def, Finset.sum_eq_single y₀]
  · simp
  · intro y _ hne; simp [hne]
  · simp

private lemma marginalProb_add {m : ℕ} (P Q : LabelVec m → ℝ) (i : Fin m) :
    marginalProb (P + Q) i = marginalProb P i + marginalProb Q i := by
  simp only [marginalProb_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> ring

private lemma marginalProb_smul {m : ℕ} (c : ℝ) (P : LabelVec m → ℝ) (i : Fin m) :
    marginalProb (c • P) i = c * marginalProb P i := by
  simp only [marginalProb_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> ring

private lemma marginalProb_sub {m : ℕ} (P Q : LabelVec m → ℝ) (i : Fin m) :
    marginalProb (P - Q) i = marginalProb P i - marginalProb Q i := by
  simp only [marginalProb_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> ring

private lemma sInf_segment_disagreement_eq {m : ℕ} (P₀ P₁ : LabelVec m → ℝ)
    (D : Finset (Fin m × Fin m)) {c₀ c₁ : ℝ}
    (h₀ : ∑ p ∈ D, (marginalProb P₀ p.1 - marginalProb P₀ p.2) = c₀)
    (h₁ : ∑ p ∈ D, (marginalProb P₁ p.1 - marginalProb P₁ p.2) = c₁) :
    sInf ((fun P ↦ ∑ p ∈ D, (marginalProb P p.1 - marginalProb P p.2)) ''
      segment ℝ P₀ P₁) = min c₀ c₁ := by
  let f : (LabelVec m → ℝ) → ℝ :=
    fun P ↦ ∑ p ∈ D, (marginalProb P p.1 - marginalProb P p.2)
  have hval : ∀ t : ℝ, f (P₀ + t • (P₁ - P₀)) = (1 - t) * c₀ + t * c₁ := by
    intro t
    simp only [f, marginalProb_add, marginalProb_smul, marginalProb_sub]
    calc
      (∑ p ∈ D,
        ((marginalProb P₀ p.1 + t * (marginalProb P₁ p.1 - marginalProb P₀ p.1)) -
          (marginalProb P₀ p.2 + t * (marginalProb P₁ p.2 - marginalProb P₀ p.2))))
        = (1 - t) * (∑ p ∈ D, (marginalProb P₀ p.1 - marginalProb P₀ p.2)) +
          t * (∑ p ∈ D, (marginalProb P₁ p.1 - marginalProb P₁ p.2)) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
      _ = (1 - t) * c₀ + t * c₁ := by rw [h₀, h₁]
  have hlow : ∀ x ∈ f '' segment ℝ P₀ P₁, min c₀ c₁ ≤ x := by
    rintro _ ⟨P, hP, rfl⟩
    rw [segment_eq_image'] at hP
    rcases hP with ⟨t, ht, rfl⟩
    rw [hval t]
    have hm0 : min c₀ c₁ ≤ c₀ := min_le_left c₀ c₁
    have hm1 : min c₀ c₁ ≤ c₁ := min_le_right c₀ c₁
    have ht0 : 0 ≤ t := ht.1; have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    nlinarith
  have hne : (f '' segment ℝ P₀ P₁).Nonempty := ⟨c₀, P₀, left_mem_segment ℝ P₀ P₁, h₀⟩
  have hbdd : BddBelow (f '' segment ℝ P₀ P₁) := ⟨min c₀ c₁, hlow⟩
  refine le_antisymm ?_ (le_csInf hne hlow)
  exact le_min (csInf_le hbdd ⟨P₀, left_mem_segment ℝ P₀ P₁, h₀⟩)
    (csInf_le hbdd ⟨P₁, right_mem_segment ℝ P₀ P₁, h₁⟩)

/-- Three-label depth-cutoff counterexample for a fixed candidate ranking $\sigma_2 = \mathrm{id}$:
on the convex credal set `segment ℝ P₀ P₁` over `LabelVec 3` with endpoint marginals
$(2/5, 1/10, 1/2)$ and $(1/2, 9/10, 3/5)$, the identity ranking $\mathrm{id}$ is strictly
dominated by $\overline{\mathrm{id}}$ (disagreement set of cardinality $3 > 2$), whereas every
ranking $\sigma_1$ whose disagreement set with $\mathrm{id}$ appears in
`checkDisagreementSets 3` fails to dominate $\mathrm{id}$. -/
theorem exists_fin3_alg1_depth_cutoff_counterexample :
    ∃ Pset : Set (LabelVec 3 → ℝ),
      IsCredalSet Pset ∧
      Equiv.refl (Fin 3) ∉ maximalSet rankLoss Pset ∧
      (∀ σ₁ : Ranking 3,
        disagreementSet σ₁ (Equiv.refl (Fin 3)) ∈ checkDisagreementSets 3 →
          ¬ (0 < sInf ((fun P ↦ ∑ p ∈ disagreementSet σ₁ (Equiv.refl (Fin 3)),
            (marginalProb P p.1 - marginalProb P p.2)) '' Pset))) := by
  let y₁₀₀ : LabelVec 3 := fun k ↦ decide (k = 0)
  let y₀₁₀ : LabelVec 3 := fun k ↦ decide (k = 1)
  let y₀₀₁ : LabelVec 3 := fun k ↦ decide (k = 2)
  let y₁₁₁ : LabelVec 3 := fun _ ↦ true
  let P₀ : LabelVec 3 → ℝ :=
    (0 : ℝ) • Pi.single y₁₁₁ 1 + (2 / 5 : ℝ) • Pi.single y₁₀₀ 1 +
      (1 / 10 : ℝ) • Pi.single y₀₁₀ 1 + (1 / 2 : ℝ) • Pi.single y₀₀₁ 1
  let P₁ : LabelVec 3 → ℝ :=
    (1 / 2 : ℝ) • Pi.single y₁₁₁ 1 + (0 : ℝ) • Pi.single y₁₀₀ 1 +
      (2 / 5 : ℝ) • Pi.single y₀₁₀ 1 + (1 / 10 : ℝ) • Pi.single y₀₀₁ 1
  have h₀ : ProbabilityTheory.IsProbDist P₀ :=
    isProbDist_comb4 (ProbabilityTheory.isProbDist_pi_single y₁₁₁)
      (ProbabilityTheory.isProbDist_pi_single y₁₀₀)
      (ProbabilityTheory.isProbDist_pi_single y₀₁₀)
      (ProbabilityTheory.isProbDist_pi_single y₀₀₁)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₁ : ProbabilityTheory.IsProbDist P₁ :=
    isProbDist_comb4 (ProbabilityTheory.isProbDist_pi_single y₁₁₁)
      (ProbabilityTheory.isProbDist_pi_single y₁₀₀)
      (ProbabilityTheory.isProbDist_pi_single y₀₁₀)
      (ProbabilityTheory.isProbDist_pi_single y₀₀₁)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP0_val : ∀ i : Fin 3, marginalProb P₀ i =
      if i = 0 then (2 / 5 : ℝ) else if i = 1 then 1 / 10 else 1 / 2 := by
    intro i
    simp only [P₀, marginalProb_add, marginalProb_smul, marginalProb_pi_single]
    fin_cases i <;> norm_num [y₁₁₁, y₁₀₀, y₀₁₀, y₀₀₁]
  have hP1_val : ∀ i : Fin 3, marginalProb P₁ i =
      if i = 0 then (1 / 2 : ℝ) else if i = 1 then 9 / 10 else 3 / 5 := by
    intro i
    simp only [P₁, marginalProb_add, marginalProb_smul, marginalProb_pi_single]
    fin_cases i <;> norm_num [y₁₁₁, y₁₀₀, y₀₁₀, y₀₀₁]
  let Pset : Set (LabelVec 3 → ℝ) := segment ℝ P₀ P₁
  refine ⟨Pset, isCredalSet_segment h₀ h₁, ?_, ?_⟩
  · rw [mem_maximalSet_iff]
    push Not
    refine ⟨reverseRanking (Equiv.refl (Fin 3)), ?_⟩
    rw [maximalPref_rankLoss_iff]
    have hdis :
        disagreementSet (reverseRanking (Equiv.refl (Fin 3))) (Equiv.refl (Fin 3)) =
          {(1, 0), (2, 0), (2, 1)} := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [mem_disagreementSet, reverseRanking_symm_apply]
    have hc₀ :
        (∑ p ∈ disagreementSet (reverseRanking (Equiv.refl (Fin 3))) (Equiv.refl (Fin 3)),
          (marginalProb P₀ p.1 - marginalProb P₀ p.2)) = 1 / 5 := by
      rw [hdis]; simp only [hP0_val]; norm_num
    have hc₁ :
        (∑ p ∈ disagreementSet (reverseRanking (Equiv.refl (Fin 3))) (Equiv.refl (Fin 3)),
          (marginalProb P₁ p.1 - marginalProb P₁ p.2)) = 1 / 5 := by
      rw [hdis]; simp only [hP1_val]; norm_num
    rw [sInf_segment_disagreement_eq P₀ P₁ _ hc₀ hc₁]; norm_num
  · intro σ₁ hmem
    rw [mem_checkDisagreementSets_iff (by norm_num)] at hmem
    have hsub :
        disagreementSet σ₁ (Equiv.refl (Fin 3)) ⊆ {(1, 0), (2, 0), (2, 1)} := by
      rintro ⟨i, j⟩ hij
      rw [mem_disagreementSet] at hij
      fin_cases i <;> fin_cases j <;> simp_all
    set D := disagreementSet σ₁ (Equiv.refl (Fin 3))
    have hD_eq :
        ∀ {p₁ p₂ p₃ : Bool},
          decide ((1, (0 : Fin 3)) ∈ D) = p₁ →
          decide ((2, (0 : Fin 3)) ∈ D) = p₂ →
          decide ((2, (1 : Fin 3)) ∈ D) = p₃ →
          D = (if p₁ then {(1, 0)} else ∅) ∪ (if p₂ then {(2, 0)} else ∅) ∪
            (if p₃ then {(2, 1)} else ∅) := by
      intro p₁ p₂ p₃ h1 h2 h3
      cases p₁ <;> cases p₂ <;> cases p₃ <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Finset.empty_union, Finset.union_empty] <;>
        (ext ⟨i, j⟩
         have hij : (i, j) = (1, 0) ∨ (i, j) = (2, 0) ∨ (i, j) = (2, 1) ∨
             (i, j) ∉ ({(1, 0), (2, 0), (2, 1)} : Finset (Fin 3 × Fin 3)) := by
           fin_cases i <;> fin_cases j <;> simp
         rcases hij with h | h | h | hnot
         · rw [h]; simp_all
         · rw [h]; simp_all
         · rw [h]; simp_all
         · have hnotD : (i, j) ∉ D := fun hm ↦ hnot (hsub hm)
           simp_all)
    cases h1 : decide ((1, (0 : Fin 3)) ∈ D) <;>
      cases h2 : decide ((2, (0 : Fin 3)) ∈ D) <;>
      cases h3 : decide ((2, (1 : Fin 3)) ∈ D) <;>
      have hD := hD_eq h1 h2 h3 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.empty_union, Finset.union_empty] at hD
    · exact absurd hD hmem.1.ne_empty
    · rw [sInf_segment_disagreement_eq P₀ P₁ _ rfl rfl, hD]
      simp [hP0_val, hP1_val]; norm_num
    · exfalso
      have h20 : (2, (0 : Fin 3)) ∈ D := by rw [hD]; exact Finset.mem_singleton_self _
      rw [mem_disagreementSet] at h20
      rcases lt_trichotomy (σ₁.symm 1) (σ₁.symm 0) with h10 | h10 | h10
      · have h10' : (1, (0 : Fin 3)) ∈ D :=
          (mem_disagreementSet σ₁ (Equiv.refl (Fin 3)) _).mpr ⟨h10, by decide⟩
        rw [hD] at h10'; exact absurd h10' (by decide)
      · exact absurd (σ₁.symm.injective h10) (by decide)
      · have h21 : (2, (1 : Fin 3)) ∈ D :=
          (mem_disagreementSet σ₁ (Equiv.refl (Fin 3)) _).mpr ⟨lt_trans h20.1 h10, by decide⟩
        rw [hD] at h21; exact absurd h21 (by decide)
    · rw [sInf_segment_disagreement_eq P₀ P₁ _ rfl rfl, hD]
      simp [hP0_val, hP1_val]; norm_num
    · rw [sInf_segment_disagreement_eq P₀ P₁ _ rfl rfl, hD]
      simp [hP0_val, hP1_val]; norm_num
    · exfalso
      have h10 : (1, (0 : Fin 3)) ∈ D := by rw [hD]; decide
      have h21 : (2, (1 : Fin 3)) ∈ D := by rw [hD]; decide
      rw [mem_disagreementSet] at h10 h21
      have h20 : (2, (0 : Fin 3)) ∈ D :=
        (mem_disagreementSet σ₁ (Equiv.refl (Fin 3)) _).mpr ⟨lt_trans h21.1 h10.1, by decide⟩
      rw [hD] at h20; exact absurd h20 (by decide)
    · rw [sInf_segment_disagreement_eq P₀ P₁ _ rfl rfl, hD]
      simp [hP0_val, hP1_val]; norm_num
    · have hcard : D.card = 3 := by rw [hD]; decide
      have hle := hmem.2.1; omega

/-- On `LabelVec 3`, if `Equiv.refl (Fin 3)` is not maximal for a probability set `Pset`, then
some candidate set `D ∈ checkDisagreementSets 3` (namely the disagreement set itself when its
cardinality is at most $2$, or the singleton $\{(2, 0)\}$ when `Equiv.refl (Fin 3)` is dominated
by its full reversal) still has strictly positive infimum. -/
theorem fin3_exists_checkDisagreementSets_pos_of_not_maximal
    {Pset : Set (LabelVec 3 → ℝ)} (hPset : IsProbSet Pset)
    (hnot : Equiv.refl (Fin 3) ∉ maximalSet rankLoss Pset) :
    ∃ D ∈ checkDisagreementSets 3,
      0 < sInf ((fun P ↦ ∑ p ∈ D, (marginalProb P p.1 - marginalProb P p.2)) '' Pset) := by
  rw [mem_maximalSet_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨σ₁, hpref⟩
  rw [maximalPref_rankLoss_iff] at hpref
  set D₁ := disagreementSet σ₁ (Equiv.refl (Fin 3))
  have hne : D₁.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have himg :
        ((fun P ↦ ∑ p ∈ D₁, (marginalProb P p.1 - marginalProb P p.2)) '' Pset) = {0} := by
      ext x
      simp only [hempty, Finset.sum_empty, Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; obtain ⟨P₀, hP₀⟩ := hPset.1; exact ⟨P₀, hP₀, rfl⟩
    rw [himg, csInf_singleton] at hpref
    exact lt_irrefl 0 hpref
  have hsub : D₁ ⊆ {(1, 0), (2, 0), (2, 1)} := by
    rintro ⟨i, j⟩ hij
    rw [mem_disagreementSet] at hij
    fin_cases i <;> fin_cases j <;> simp_all
  by_cases hle2 : D₁.card ≤ 2
  · refine ⟨D₁, ?_, hpref⟩
    rw [mem_checkDisagreementSets_iff (by norm_num)]
    refine ⟨hne, hle2, fun p hp ↦ ?_, fun p hp hswap ↦ ?_⟩
    · rw [mem_disagreementSet] at hp; exact fun heq ↦ lt_irrefl _ (heq ▸ hp.1)
    · rw [mem_disagreementSet] at hp hswap; exact lt_asymm hp.1 hswap.1
  · have hD1_eq : D₁ = {(1, 0), (2, 0), (2, 1)} := by
      apply Finset.eq_of_subset_of_card_le hsub
      have h3 : ({(1, 0), (2, 0), (2, 1)} : Finset (Fin 3 × Fin 3)).card = 3 := by decide
      omega
    refine ⟨{(2, 0)}, ?_, ?_⟩
    · rw [mem_checkDisagreementSets_iff (by norm_num)]
      refine ⟨by decide, by decide, by decide, by simp only [isOppositeFree_iff]; decide⟩
    · have hsum_eq :
          ∀ P : LabelVec 3 → ℝ,
            (∑ p ∈ D₁, (marginalProb P p.1 - marginalProb P p.2)) =
              2 * (marginalProb P 2 - marginalProb P 0) := by
        intro P
        have hd1 : (1, (0 : Fin 3)) ∉ ({(2, 0), (2, 1)} : Finset (Fin 3 × Fin 3)) := by decide
        have hd2 : (2, (0 : Fin 3)) ∉ ({(2, 1)} : Finset (Fin 3 × Fin 3)) := by decide
        rw [hD1_eq, Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_singleton]; ring
      let f : (LabelVec 3 → ℝ) → ℝ := fun P ↦ marginalProb P 2 - marginalProb P 0
      let S₁ := (fun P ↦ ∑ p ∈ D₁, (marginalProb P p.1 - marginalProb P p.2)) '' Pset
      let S₂ := f '' Pset
      have hbdd₂ : BddBelow S₂ := by
        refine ⟨-2, ?_⟩
        rintro _ ⟨P, hP, rfl⟩
        have hm0 := marginalProb_mem_Icc (hPset.2 P hP) 0
        have hm2 := marginalProb_mem_Icc (hPset.2 P hP) 2
        dsimp only [f]; linarith [hm0.1, hm0.2, hm2.1, hm2.2]
      obtain ⟨P₀, hP₀⟩ := hPset.1
      have hne₂ : S₂.Nonempty := ⟨f P₀, P₀, hP₀, rfl⟩
      have hle_sInf : sInf S₁ ≤ 2 * sInf S₂ := by
        by_contra hlt
        push Not at hlt
        have hlt2 : sInf S₂ < sInf S₁ / 2 := by linarith
        obtain ⟨y, ⟨P, hP, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hne₂ hlt2
        have hmem₁ : (fun P ↦ ∑ p ∈ D₁, (marginalProb P p.1 - marginalProb P p.2)) P ∈ S₁ :=
          ⟨P, hP, rfl⟩
        have hmem₁' : 2 * f P ∈ S₁ := by simpa only [hsum_eq P] using hmem₁
        have hbdd₁ : BddBelow S₁ := by
          refine ⟨2 * (-2), ?_⟩
          rintro _ ⟨Q, hQ, rfl⟩
          dsimp only; rw [hsum_eq Q]
          have hm0 := marginalProb_mem_Icc (hPset.2 Q hQ) 0
          have hm2 := marginalProb_mem_Icc (hPset.2 Q hQ) 2
          linarith [hm0.1, hm0.2, hm2.1, hm2.2]
        have hle₁ := csInf_le hbdd₁ hmem₁'
        linarith
      have hsInf_pos : 0 < sInf S₂ := by linarith
      simpa [S₂, f] using hsInf_pos

private lemma sum_eq_const_mul_div_five {α : Type*} (S : Finset α) (f : α → ℝ) (c : ℝ)
    (h : ∀ x ∈ S, f x = c / 5) :
    (∑ x ∈ S, f x) = c * (S.card : ℝ) / 5 := by
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]; ring

private lemma sum_le_const_mul_div_five {α : Type*} (S : Finset α) (f : α → ℝ) (c : ℝ)
    (h : ∀ x ∈ S, f x ≤ c / 5) :
    (∑ x ∈ S, f x) ≤ c * (S.card : ℝ) / 5 := by
  calc
    (∑ x ∈ S, f x) ≤ ∑ _x ∈ S, (c / 5) := Finset.sum_le_sum h
    _ = c * (S.card : ℝ) / 5 := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Depth-cutoff counterexample to Algorithm 1**: on `LabelVec 4`, there exists a nontrivial
convex credal set `Pset = segment ℝ P₀ P₁` such that `Equiv.refl (Fin 4)` is strictly dominated
by `reverseRanking (Equiv.refl (Fin 4))` (whose disagreement set has cardinality $6 > 4 - 1$), yet
every candidate set `D ∈ checkDisagreementSets 4` fails to have strictly positive infimum over
`Pset`. -/
theorem exists_alg1_depth_cutoff_counterexample :
    ∃ Pset : Set (LabelVec 4 → ℝ),
      IsCredalSet Pset ∧
      Equiv.refl (Fin 4) ∉ maximalSet rankLoss Pset ∧
      (∀ D ∈ checkDisagreementSets 4,
        ¬ (0 < sInf ((fun P ↦ ∑ p ∈ D, (marginalProb P p.1 - marginalProb P p.2)) '' Pset))) := by
  let y₀ : LabelVec 4 := fun _ ↦ false
  let y₁ : LabelVec 4 := fun k ↦ decide (k = 0)
  let y₂ : LabelVec 4 := fun k ↦ decide (k = 1)
  let y₃ : LabelVec 4 := fun k ↦ decide (k = 2)
  let y₄ : LabelVec 4 := fun k ↦ decide (k = 3)
  let P₀ : LabelVec 4 → ℝ :=
    (0 : ℝ) • Pi.single y₀ 1 + (3 / 5 : ℝ) • Pi.single y₂ 1 +
      (1 / 5 : ℝ) • Pi.single y₃ 1 + (1 / 5 : ℝ) • Pi.single y₄ 1
  let P₁ : LabelVec 4 → ℝ :=
    (1 / 5 : ℝ) • Pi.single y₁ 1 + (1 / 5 : ℝ) • Pi.single y₃ 1 +
      (1 / 5 : ℝ) • Pi.single y₄ 1 + (2 / 5 : ℝ) • Pi.single y₀ 1
  have h₀ : ProbabilityTheory.IsProbDist P₀ :=
    isProbDist_comb4 (ProbabilityTheory.isProbDist_pi_single y₀)
      (ProbabilityTheory.isProbDist_pi_single y₂)
      (ProbabilityTheory.isProbDist_pi_single y₃)
      (ProbabilityTheory.isProbDist_pi_single y₄)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₁ : ProbabilityTheory.IsProbDist P₁ :=
    isProbDist_comb4 (ProbabilityTheory.isProbDist_pi_single y₁)
      (ProbabilityTheory.isProbDist_pi_single y₃)
      (ProbabilityTheory.isProbDist_pi_single y₄)
      (ProbabilityTheory.isProbDist_pi_single y₀)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP0_val : ∀ i : Fin 4, marginalProb P₀ i =
      if i = 1 then (3 / 5 : ℝ) else if i = 0 then 0 else 1 / 5 := by
    intro i
    simp only [P₀, marginalProb_add, marginalProb_smul, marginalProb_pi_single]
    fin_cases i <;> norm_num [y₀, y₂, y₃, y₄]
  have hP1_val : ∀ i : Fin 4, marginalProb P₁ i =
      if i = 1 then (0 : ℝ) else 1 / 5 := by
    intro i
    simp only [P₁, marginalProb_add, marginalProb_smul, marginalProb_pi_single]
    fin_cases i <;> norm_num [y₀, y₁, y₃, y₄]
  let Pset : Set (LabelVec 4 → ℝ) := segment ℝ P₀ P₁
  refine ⟨Pset, isCredalSet_segment h₀ h₁, ?_, ?_⟩
  · rw [mem_maximalSet_iff]
    push Not
    refine ⟨reverseRanking (Equiv.refl (Fin 4)), ?_⟩
    rw [maximalPref_rankLoss_iff]
    have hdis :
        disagreementSet (reverseRanking (Equiv.refl (Fin 4))) (Equiv.refl (Fin 4)) =
          {(1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2)} := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [mem_disagreementSet, reverseRanking_symm_apply]
    have hsum_P0 :
        (∑ p ∈ disagreementSet (reverseRanking (Equiv.refl (Fin 4))) (Equiv.refl (Fin 4)),
          (marginalProb P₀ p.1 - marginalProb P₀ p.2)) = 1 / 5 := by
      rw [hdis]; simp only [hP0_val]; norm_num
    have hsum_P1 :
        (∑ p ∈ disagreementSet (reverseRanking (Equiv.refl (Fin 4))) (Equiv.refl (Fin 4)),
          (marginalProb P₁ p.1 - marginalProb P₁ p.2)) = 1 / 5 := by
      rw [hdis]; simp only [hP1_val]; norm_num
    rw [sInf_segment_disagreement_eq P₀ P₁ _ hsum_P0 hsum_P1]; norm_num
  · intro D hD hpos
    rw [mem_checkDisagreementSets_iff (by norm_num)] at hD
    rcases hD with ⟨-, hcard, hirr, -⟩
    set D₁ := D.filter (fun x : Fin 4 × Fin 4 ↦ x.2 = 1)
    set D₂ := D.filter (fun x : Fin 4 × Fin 4 ↦ x.1 = 1)
    set D₃ := D.filter (fun x : Fin 4 × Fin 4 ↦ x.1 ≠ 1 ∧ x.2 ≠ 1)
    have hdisj12 : Disjoint D₁ D₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [D₁, D₂, Finset.mem_filter] at hx1 hx2
      exact hirr x hx1.1 (hx2.2.trans hx1.2.symm)
    have hdisj123 : Disjoint (D₁ ∪ D₂) D₃ := by
      rw [Finset.disjoint_left]
      intro x hx12 hx3
      simp only [D₁, D₂, D₃, Finset.mem_union, Finset.mem_filter] at hx12 hx3
      rcases hx12 with ⟨-, h⟩ | ⟨-, h⟩
      · exact hx3.2.2 h
      · exact hx3.2.1 h
    have hunion : D₁ ∪ D₂ ∪ D₃ = D := by
      ext x
      simp only [D₁, D₂, D₃, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : x.1 = 1 <;> by_cases h2 : x.2 = 1 <;> tauto
    have hcards : D₁.card + D₂.card + D₃.card ≤ 3 := by
      have hsum_card : D.card = D₁.card + D₂.card + D₃.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12]
      omega
    have hsum_P1 :
        (∑ x ∈ D, (marginalProb P₁ x.1 - marginalProb P₁ x.2)) =
          ((D₁.card : ℝ) - (D₂.card : ℝ)) / 5 := by
      rw [← hunion, Finset.sum_union hdisj123, Finset.sum_union hdisj12]
      have s1 : (∑ x ∈ D₁, (marginalProb P₁ x.1 - marginalProb P₁ x.2)) =
          1 * (D₁.card : ℝ) / 5 := by
        refine sum_eq_const_mul_div_five D₁ _ 1 fun x hx ↦ ?_
        simp only [D₁, Finset.mem_filter] at hx
        have hne : x.1 ≠ 1 := fun heq ↦ hirr x hx.1 (heq.trans hx.2.symm)
        simp [hP1_val, hx.2, hne]
      have s2 : (∑ x ∈ D₂, (marginalProb P₁ x.1 - marginalProb P₁ x.2)) =
          (-1) * (D₂.card : ℝ) / 5 := by
        refine sum_eq_const_mul_div_five D₂ _ (-1) fun x hx ↦ ?_
        simp only [D₂, Finset.mem_filter] at hx
        have hne : x.2 ≠ 1 := fun heq ↦ hirr x hx.1 (hx.2.trans heq.symm)
        simp [hP1_val, hx.2, hne]; ring
      have s3 : (∑ x ∈ D₃, (marginalProb P₁ x.1 - marginalProb P₁ x.2)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        simp only [D₃, Finset.mem_filter] at hx
        simp [hP1_val, hx.2.1, hx.2.2]
      rw [s1, s2, s3]; ring
    have hsum_P0 :
        (∑ x ∈ D, (marginalProb P₀ x.1 - marginalProb P₀ x.2)) ≤
          (-2 * (D₁.card : ℝ) + 3 * (D₂.card : ℝ) + (D₃.card : ℝ)) / 5 := by
      rw [← hunion, Finset.sum_union hdisj123, Finset.sum_union hdisj12]
      have s1 : (∑ x ∈ D₁, (marginalProb P₀ x.1 - marginalProb P₀ x.2)) ≤
          (-2) * (D₁.card : ℝ) / 5 := by
        refine sum_le_const_mul_div_five D₁ _ (-2) fun x hx ↦ ?_
        simp only [D₁, Finset.mem_filter] at hx
        have hne : x.1 ≠ 1 := fun heq ↦ hirr x hx.1 (heq.trans hx.2.symm)
        simp only [hP0_val, hx.2, ↓reduceIte, hne]; split_ifs <;> norm_num
      have s2 : (∑ x ∈ D₂, (marginalProb P₀ x.1 - marginalProb P₀ x.2)) ≤
          3 * (D₂.card : ℝ) / 5 := by
        refine sum_le_const_mul_div_five D₂ _ 3 fun x hx ↦ ?_
        simp only [D₂, Finset.mem_filter] at hx
        have hne : x.2 ≠ 1 := fun heq ↦ hirr x hx.1 (hx.2.trans heq.symm)
        simp only [hP0_val, hx.2, ↓reduceIte, hne]; split_ifs <;> norm_num
      have s3 : (∑ x ∈ D₃, (marginalProb P₀ x.1 - marginalProb P₀ x.2)) ≤
          1 * (D₃.card : ℝ) / 5 := by
        refine sum_le_const_mul_div_five D₃ _ 1 fun x hx ↦ ?_
        simp only [D₃, Finset.mem_filter] at hx
        simp only [hP0_val, hx.2.1, hx.2.2, ↓reduceIte]; split_ifs <;> norm_num
      linarith
    set c₀ := ∑ x ∈ D, (marginalProb P₀ x.1 - marginalProb P₀ x.2)
    set c₁ := ∑ x ∈ D, (marginalProb P₁ x.1 - marginalProb P₁ x.2)
    rw [sInf_segment_disagreement_eq P₀ P₁ D rfl rfl] at hpos
    have hc0_pos : 0 < c₀ := lt_of_lt_of_le hpos (min_le_left c₀ c₁)
    have hc1_pos : 0 < c₁ := lt_of_lt_of_le hpos (min_le_right c₀ c₁)
    have hz1 : (0 : ℤ) < (D₁.card : ℤ) - (D₂.card : ℤ) := by
      have hr : (0 : ℝ) < (D₁.card : ℝ) - (D₂.card : ℝ) := by linarith
      exact_mod_cast hr
    have hz0 : (0 : ℤ) < -2 * (D₁.card : ℤ) + 3 * (D₂.card : ℤ) + (D₃.card : ℤ) := by
      have hr : (0 : ℝ) < -2 * (D₁.card : ℝ) + 3 * (D₂.card : ℝ) + (D₃.card : ℝ) := by linarith
      exact_mod_cast hr
    omega

/-- Counterexample to Algorithm 1's Maximality update (`mlc_ranking_credal.tex:420-421`): on a
nontrivial convex credal set `Pset = segment ℝ P₀ P₁` over `LabelVec 3`, `σ₁` strictly dominates
`σ₂` under `MaximalPref rankLoss Pset`, yet `σ₁` itself is dominated by `Equiv.refl (Fin 3)` and
does not belong to `maximalSet rankLoss Pset`. -/
theorem exists_maximalPref_not_mem_maximalSet :
    ∃ (Pset : Set (LabelVec 3 → ℝ)) (σ₁ σ₂ : Ranking 3),
      IsCredalSet Pset ∧
      MaximalPref rankLoss Pset σ₁ σ₂ ∧
      σ₁ ∉ maximalSet rankLoss Pset := by
  let y₀ : LabelVec 3 := fun _ ↦ false
  let y₁ : LabelVec 3 := fun k ↦ decide (k = 0)
  let y₂ : LabelVec 3 := fun k ↦ decide (k = 1)
  let y₃ : LabelVec 3 := fun _ ↦ true
  let P₀ : LabelVec 3 → ℝ :=
    (1 / 4 : ℝ) • Pi.single y₀ 1 + (1 / 2 : ℝ) • Pi.single y₁ 1 +
      (1 / 4 : ℝ) • Pi.single y₂ 1 + (0 : ℝ) • Pi.single y₃ 1
  let P₁ : LabelVec 3 → ℝ :=
    (1 / 6 : ℝ) • Pi.single y₀ 1 + (1 / 2 : ℝ) • Pi.single y₁ 1 +
      (1 / 3 : ℝ) • Pi.single y₂ 1 + (0 : ℝ) • Pi.single y₃ 1
  have h₀ : ProbabilityTheory.IsProbDist P₀ :=
    isProbDist_comb4 (ProbabilityTheory.isProbDist_pi_single y₀)
      (ProbabilityTheory.isProbDist_pi_single y₁)
      (ProbabilityTheory.isProbDist_pi_single y₂)
      (ProbabilityTheory.isProbDist_pi_single y₃)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₁ : ProbabilityTheory.IsProbDist P₁ :=
    isProbDist_comb4 (ProbabilityTheory.isProbDist_pi_single y₀)
      (ProbabilityTheory.isProbDist_pi_single y₁)
      (ProbabilityTheory.isProbDist_pi_single y₂)
      (ProbabilityTheory.isProbDist_pi_single y₃)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP0_val : ∀ i : Fin 3, marginalProb P₀ i =
      if i = 0 then (1 / 2 : ℝ) else if i = 1 then 1 / 4 else 0 := by
    intro i
    simp only [P₀, marginalProb_add, marginalProb_smul, marginalProb_pi_single]
    fin_cases i <;> norm_num [y₀, y₁, y₂, y₃]
  have hP1_val : ∀ i : Fin 3, marginalProb P₁ i =
      if i = 0 then (1 / 2 : ℝ) else if i = 1 then 1 / 3 else 0 := by
    intro i
    simp only [P₁, marginalProb_add, marginalProb_smul, marginalProb_pi_single]
    fin_cases i <;> norm_num [y₀, y₁, y₂, y₃]
  let Pset : Set (LabelVec 3 → ℝ) := segment ℝ P₀ P₁
  let σ₀ : Ranking 3 := Equiv.refl (Fin 3)
  let σ₁ : Ranking 3 := Equiv.swap (0 : Fin 3) 1
  let σ₂ : Ranking 3 := reverseRanking (Equiv.refl (Fin 3))
  refine ⟨Pset, σ₁, σ₂, isCredalSet_segment h₀ h₁, ?_, ?_⟩
  · rw [maximalPref_rankLoss_iff]
    have hdis : disagreementSet σ₁ σ₂ = {(0, 2), (1, 2)} := by decide
    have hc₀ : (∑ p ∈ disagreementSet σ₁ σ₂, (marginalProb P₀ p.1 - marginalProb P₀ p.2)) =
        3 / 4 := by
      rw [hdis]; simp only [hP0_val]; norm_num
    have hc₁ : (∑ p ∈ disagreementSet σ₁ σ₂, (marginalProb P₁ p.1 - marginalProb P₁ p.2)) =
        5 / 6 := by
      rw [hdis]; simp only [hP1_val]; norm_num
    rw [sInf_segment_disagreement_eq P₀ P₁ _ hc₀ hc₁]; norm_num
  · rw [mem_maximalSet_iff]
    push Not
    refine ⟨σ₀, ?_⟩
    rw [maximalPref_rankLoss_iff]
    have hdis : disagreementSet σ₀ σ₁ = {(0, 1)} := by decide
    have hc₀ : (∑ p ∈ disagreementSet σ₀ σ₁, (marginalProb P₀ p.1 - marginalProb P₀ p.2)) =
        1 / 4 := by
      rw [hdis]; simp only [hP0_val]; norm_num
    have hc₁ : (∑ p ∈ disagreementSet σ₀ σ₁, (marginalProb P₁ p.1 - marginalProb P₁ p.2)) =
        1 / 6 := by
      rw [hdis]; simp only [hP1_val]; norm_num
    rw [sInf_segment_disagreement_eq P₀ P₁ _ hc₀ hc₁]; norm_num

/-- Counterexample showing that failure of strict dominance (`¬ MaximalPref rankLoss Pset σ₁ σ₂`,
as treated in Example 4 at `mlc_ranking_credal.tex:604`) does not exclude `σ₁` or `σ₂` from
`maximalSet rankLoss Pset`: on a nontrivial convex credal set `segment ℝ P₀ P₁` over `LabelVec 3`,
two distinct rankings `σ₁` and `σ₂` fail `MaximalPref` yet both belong to `maximalSet`. -/
theorem exists_not_maximalPref_mem_maximalSet :
    ∃ (Pset : Set (LabelVec 3 → ℝ)) (σ₁ σ₂ : Ranking 3),
      IsCredalSet Pset ∧
      σ₁ ≠ σ₂ ∧
      ¬ MaximalPref rankLoss Pset σ₁ σ₂ ∧
      σ₁ ∈ maximalSet rankLoss Pset ∧
      σ₂ ∈ maximalSet rankLoss Pset := by
  let y₀ : LabelVec 3 := fun _ ↦ false
  let y₁ : LabelVec 3 := fun _ ↦ true
  let P₀ : LabelVec 3 → ℝ :=
    (1 / 2 : ℝ) • Pi.single y₀ 1 + (1 / 2 : ℝ) • Pi.single y₁ 1 +
      (0 : ℝ) • Pi.single y₀ 1 + (0 : ℝ) • Pi.single y₁ 1
  let P₁ : LabelVec 3 → ℝ :=
    (1 / 3 : ℝ) • Pi.single y₀ 1 + (2 / 3 : ℝ) • Pi.single y₁ 1 +
      (0 : ℝ) • Pi.single y₀ 1 + (0 : ℝ) • Pi.single y₁ 1
  have h₀ : ProbabilityTheory.IsProbDist P₀ :=
    isProbDist_comb4 (ProbabilityTheory.isProbDist_pi_single y₀)
      (ProbabilityTheory.isProbDist_pi_single y₁)
      (ProbabilityTheory.isProbDist_pi_single y₀)
      (ProbabilityTheory.isProbDist_pi_single y₁)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₁ : ProbabilityTheory.IsProbDist P₁ :=
    isProbDist_comb4 (ProbabilityTheory.isProbDist_pi_single y₀)
      (ProbabilityTheory.isProbDist_pi_single y₁)
      (ProbabilityTheory.isProbDist_pi_single y₀)
      (ProbabilityTheory.isProbDist_pi_single y₁)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP0_val : ∀ i : Fin 3, marginalProb P₀ i = 1 / 2 := by
    intro i
    simp only [P₀, marginalProb_add, marginalProb_smul, marginalProb_pi_single]
    fin_cases i <;> norm_num [y₀, y₁]
  have hP1_val : ∀ i : Fin 3, marginalProb P₁ i = 2 / 3 := by
    intro i
    simp only [P₁, marginalProb_add, marginalProb_smul, marginalProb_pi_single]
    fin_cases i <;> norm_num [y₀, y₁]
  let Pset : Set (LabelVec 3 → ℝ) := segment ℝ P₀ P₁
  let σ₁ : Ranking 3 := Equiv.refl (Fin 3)
  let σ₂ : Ranking 3 := Equiv.swap (0 : Fin 3) 1
  have hnot_pref : ∀ τ₁ τ₂ : Ranking 3, ¬ MaximalPref rankLoss Pset τ₁ τ₂ := by
    intro τ₁ τ₂
    rw [maximalPref_rankLoss_iff]
    have hc₀ : (∑ p ∈ disagreementSet τ₁ τ₂, (marginalProb P₀ p.1 - marginalProb P₀ p.2)) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by rw [hP0_val p.1, hP0_val p.2, sub_self]
    have hc₁ : (∑ p ∈ disagreementSet τ₁ τ₂, (marginalProb P₁ p.1 - marginalProb P₁ p.2)) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by rw [hP1_val p.1, hP1_val p.2, sub_self]
    rw [sInf_segment_disagreement_eq P₀ P₁ _ hc₀ hc₁]
    norm_num
  refine ⟨Pset, σ₁, σ₂, isCredalSet_segment h₀ h₁, by decide, hnot_pref σ₁ σ₂, ?_, ?_⟩
  · rw [mem_maximalSet_iff]; exact fun τ ↦ hnot_pref τ σ₁
  · rw [mem_maximalSet_iff]; exact fun τ ↦ hnot_pref τ σ₂

attribute [nolint defsWithUnderscore] IsRealizableDisagreement repairedMaximalSet

end Papers.arxiv_2210_08576
