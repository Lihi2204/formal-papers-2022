module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyoung Park, Huy Tuan Pham, "On a
   conjecture of Talagrand on selector processes and a consequence on positive empirical
   processes", arXiv:2204.10309, https://arxiv.org/abs/2204.10309. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10309.Defs

/-!
# Selector Scale Slices, Legal Scale Reductions, and Minimum Selector Fragments

This module formalizes the dyadic-100 scale-slice preprocessing reductions, selector feasibility,
$(S, W)$-fragments, and minimum $(S, W)$-fragment structural propositions of Jinyoung Park and
Huy Tuan Pham, *On a conjecture of Talagrand on selector processes and a consequence on positive
empirical processes* (`main.tex`), inside
`namespace Papers.arxiv_2204_10309` without `[DecidableEq X]` assumptions in public signatures:

1. **Dyadic-100 scale slices, legal scale cardinalities, and preprocessing reductions**: level-$j$
   slices `selectorScaleSlice`, slice cardinalities `selectorScaleCard`, legal scale cardinalities
   `IsLegalScaleCard`, dyadic weight discretization `exists_dyadic_scale_reduction`, legal
   scale-profile rounding `exists_legal_scale_reduction`, and the combined preprocessing theorem
   `exists_preprocessed_selector_family`.
2. **Selector feasibility and minimum $(S, W)$-fragments**: $(Z, b, \mathbf{s}_b, t)$-feasibility
   `IsSelectorFeasible`, $(S, W)$-fragments `IsSelectorFragment`, minimum fragment index
   `minSelectorFragmentIndex`, minimum fragment `minSelectorFragment`, the exact slice identity
   `biUnion_selectorScaleSlice_sdiff_eq_minSelectorFragment`, the cardinality lower bound
   `nine_tenths_sum_le_ncard_minSelectorFragment`, bad-slice index nonnegativity
   `minSelectorFragmentIndex_nonneg_of_bad`, and top-slice positivity
   `selectorScaleCard_pos_of_minSelectorFragmentIndex_eq`, together with concrete `[Nontrivial]`
   witnesses on `Fin 2`.

## Main definitions

- `Papers.arxiv_2204_10309.selectorScaleSlice`: level-$j$ slice
  $\{i \in S \mid \lambda^S(i) = 100^{-j}\}$.
- `Papers.arxiv_2204_10309.selectorScaleCard`: cardinality $|S_j|$ of
  `selectorScaleSlice lam S j`.
- `Papers.arxiv_2204_10309.IsLegalScaleCard`: legal scale cardinality predicate at level $j$.
- `Papers.arxiv_2204_10309.IsSelectorFeasible`: $(Z, b, \mathbf{s}_b, t)$-feasibility predicate on
  sets in $\mathcal{F}$.
- `Papers.arxiv_2204_10309.IsSelectorFragment`: $(S, W)$-fragment predicate at index
  $b \in \{-1, 0, \dots, \tau\}$.
- `Papers.arxiv_2204_10309.minSelectorFragmentIndex`: minimum index $b_T = b(S, W)$ over all
  $(S, W)$-fragments.
- `Papers.arxiv_2204_10309.minSelectorFragment`: minimum $(S, W)$-fragment $T = T(S, W)$
  minimizing first the index $b$ and second $|T|$.

## Main results

- `Papers.arxiv_2204_10309.ncard_biUnion_selectorScaleSlice`,
  `Papers.arxiv_2204_10309.sum_selectorScaleCard_eq_ncard`,
  `Papers.arxiv_2204_10309.sum_indicator_selectorScaleSlice_inter`,
  `Papers.arxiv_2204_10309.sum_indicator_selectorScaleSlice`,
  `Papers.arxiv_2204_10309.sum_selectorScaleSlice_indicator_inter_eq`.
- `Papers.arxiv_2204_10309.IsLegalScaleCard.exists_pow_le_of_pos`,
  `Papers.arxiv_2204_10309.IsLegalScaleCard.sq_succ_le_of_six_le_of_pos`,
  `Papers.arxiv_2204_10309.IsLegalScaleCard.succ_le_of_six_le_of_pos`.
- `Papers.arxiv_2204_10309.exists_dyadic_scale_reduction`,
  `Papers.arxiv_2204_10309.exists_legal_scale_reduction`,
  `Papers.arxiv_2204_10309.exists_preprocessed_selector_family`.
- `Papers.arxiv_2204_10309.isSelectorFragment_sdiff`,
  `Papers.arxiv_2204_10309.minSelectorFragmentIndex_le`,
  `Papers.arxiv_2204_10309.isSelectorFragment_minSelectorFragment`,
  `Papers.arxiv_2204_10309.ncard_minSelectorFragment_le`,
  `Papers.arxiv_2204_10309.minSelectorFragment_subset_sdiff`.
- `Papers.arxiv_2204_10309.biUnion_selectorScaleSlice_sdiff_eq_minSelectorFragment`,
  `Papers.arxiv_2204_10309.nine_tenths_sum_le_ncard_minSelectorFragment`,
  `Papers.arxiv_2204_10309.minSelectorFragmentIndex_nonneg_of_bad`,
  `Papers.arxiv_2204_10309.selectorScaleCard_pos_of_minSelectorFragmentIndex_eq`.
- `Papers.arxiv_2204_10309.isLegalScaleCard_zero_one`,
  `Papers.arxiv_2204_10309.not_isLegalScaleCard_zero_two`,
  `Papers.arxiv_2204_10309.isSelectorFeasible_singleton_fin_two`,
  `Papers.arxiv_2204_10309.not_isSelectorFeasible_singleton_empty_fin_two`,
  `Papers.arxiv_2204_10309.isSelectorFragment_singleton_fin_two`,
  `Papers.arxiv_2204_10309.not_isSelectorFragment_empty_fin_two`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.2 (`lines 409–451`, `\eqref{legal4}`,
  `\eqref{legal5}`): `selectorScaleSlice`, `selectorScaleCard`, `IsLegalScaleCard`,
  `exists_dyadic_scale_reduction`, `exists_legal_scale_reduction`,
  `exists_preprocessed_selector_family`.
- Section 2.2 (`lines 455–477`):
  `IsSelectorFeasible`, `IsSelectorFragment`, `isSelectorFragment_sdiff`,
  `minSelectorFragmentIndex`, `minSelectorFragment`.
- Section 2.2 (`lines 482–546`):
  `biUnion_selectorScaleSlice_sdiff_eq_minSelectorFragment`,
  `nine_tenths_sum_le_ncard_minSelectorFragment`,
  `minSelectorFragmentIndex_nonneg_of_bad`,
  `selectorScaleCard_pos_of_minSelectorFragmentIndex_eq`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_10309

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal

/-! ### 1. Scale Slices, Legal Scale Cardinalities, and Preprocessing Reductions -/

section ScaleSlices

/-- Injectivity of the dyadic-100 scale weight $j \mapsto 100^{-j}$ on $\mathbb{N}$. -/
lemma hundred_neg_zpow_inj {j₁ j₂ : ℕ} :
    (100 : ℝ) ^ (-(j₁ : ℤ)) = (100 : ℝ) ^ (-(j₂ : ℤ)) ↔ j₁ = j₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hlt := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 100)).injective h
  omega

/-- Antitonicity of $a \mapsto 100^{-a}$ on $\mathbb{Z}$. -/
lemma hundred_neg_zpow_antitone {a b : ℤ} (hab : a ≤ b) :
    (100 : ℝ) ^ (-b) ≤ (100 : ℝ) ^ (-a) := by
  have hneg : -b ≤ -a := by omega
  exact zpow_le_zpow_right₀ (by norm_num) hneg

/-- The level-$j$ dyadic-100 slice $\{i \in S \mid \lambda^S(i) = 100^{-j}\}$ of $S \subseteq X$. -/
def selectorScaleSlice {X : Type*} (lam : Set X → X → ℝ) (S : Set X) (j : ℕ) : Set X :=
  {i ∈ S | lam S i = (100 : ℝ) ^ (-(j : ℤ))}

/-- Definitional expansion of `selectorScaleSlice`. -/
lemma selectorScaleSlice_def {X : Type*} (lam : Set X → X → ℝ) (S : Set X) (j : ℕ) :
    selectorScaleSlice lam S j = {i ∈ S | lam S i = (100 : ℝ) ^ (-(j : ℤ))} := by rfl

@[simp, grind =]
theorem mem_selectorScaleSlice_iff {X : Type*} {lam : Set X → X → ℝ} {S : Set X} {j : ℕ} {i : X} :
    i ∈ selectorScaleSlice lam S j ↔ i ∈ S ∧ lam S i = (100 : ℝ) ^ (-(j : ℤ)) := by rfl

@[simp, grind =]
theorem selectorScaleSlice_empty {X : Type*} (lam : Set X → X → ℝ) (j : ℕ) :
    selectorScaleSlice lam ∅ j = ∅ := by ext i; simp

/-- Every dyadic-100 scale slice of $S$ is a subset of $S$. -/
theorem selectorScaleSlice_subset {X : Type*} (lam : Set X → X → ℝ) (S : Set X) (j : ℕ) :
    selectorScaleSlice lam S j ⊆ S := fun _ hi ↦ hi.1

/-- Distinct dyadic-100 scale slices of $S$ are pairwise disjoint. -/
theorem disjoint_selectorScaleSlice {X : Type*} (lam : Set X → X → ℝ) (S : Set X) {j₁ j₂ : ℕ}
    (hne : j₁ ≠ j₂) : Disjoint (selectorScaleSlice lam S j₁) (selectorScaleSlice lam S j₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (hundred_neg_zpow_inj.mp (h₁.2.symm.trans h₂.2))

/-- Characterization of `selectorScaleSlice` when weights on $S$ are given by an explicit integer
scale function `scale : X → ℕ`. -/
theorem selectorScaleSlice_eq_of_scale {X : Type*} {lam : Set X → X → ℝ} {S : Set X}
    {scale : X → ℕ} (hscale : ∀ i ∈ S, lam S i = (100 : ℝ) ^ (-(scale i : ℤ))) (j : ℕ) :
    selectorScaleSlice lam S j = {i ∈ S | scale i = j} := by
  ext i; simp only [mem_selectorScaleSlice_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hi, h⟩ ↦ ⟨hi, hundred_neg_zpow_inj.mp ((hscale i hi).symm.trans h)⟩,
    fun ⟨hi, hj⟩ ↦ ⟨hi, (hscale i hi).trans (hj ▸ rfl)⟩⟩

/-- When every element of $S$ has weight $100^{-j}$ for some $j \le \tau$, the scale slices for
$0 \le j \le \tau$ partition $S$. -/
theorem biUnion_selectorScaleSlice_eq {X : Type*} {τ : ℕ} {lam : Set X → X → ℝ} {S : Set X}
    (hS : ∀ i ∈ S, ∃ j ≤ τ, lam S i = (100 : ℝ) ^ (-(j : ℤ))) :
    (⋃ j ∈ Finset.range (τ + 1), selectorScaleSlice lam S j) = S := by
  ext i; simp only [Set.mem_iUnion, Finset.mem_range, mem_selectorScaleSlice_iff]
  exact ⟨fun ⟨_, _, hi, _⟩ ↦ hi, fun hi ↦ let ⟨j, hj, hEq⟩ := hS i hi; ⟨j, by omega, hi, hEq⟩⟩

/-- Cardinality $|S_j|$ of the level-$j$ slice `selectorScaleSlice lam S j`. -/
def selectorScaleCard {X : Type*} (lam : Set X → X → ℝ) (S : Set X) (j : ℕ) : ℕ :=
  (selectorScaleSlice lam S j).ncard

/-- Definitional expansion of `selectorScaleCard`. -/
lemma selectorScaleCard_def {X : Type*} (lam : Set X → X → ℝ) (S : Set X) (j : ℕ) :
    selectorScaleCard lam S j = (selectorScaleSlice lam S j).ncard := by rfl

@[simp, grind =]
theorem selectorScaleCard_empty {X : Type*} (lam : Set X → X → ℝ) (j : ℕ) :
    selectorScaleCard lam ∅ j = 0 := by simp [selectorScaleCard_def]

/-- Legal scale cardinality predicate at level $j$: either $s = 0$, or $s$ is a power of $100$
satisfying $\max(1, 100^j / (100^4 (j + 1)^2)) \le s < 2 \cdot 100^j$. -/
def IsLegalScaleCard (j s : ℕ) : Prop :=
  s = 0 ∨ (max 1 ((100 : ℝ) ^ j / (100 ^ 4 * (j + 1 : ℝ) ^ 2)) ≤ (s : ℝ) ∧
    s < 2 * 100 ^ j ∧ ∃ k : ℕ, s = 100 ^ k)

/-- Definitional expansion of `IsLegalScaleCard`. -/
lemma isLegalScaleCard_def (j s : ℕ) :
    IsLegalScaleCard j s ↔
      s = 0 ∨ (max 1 ((100 : ℝ) ^ j / (100 ^ 4 * (j + 1 : ℝ) ^ 2)) ≤ (s : ℝ) ∧
        s < 2 * 100 ^ j ∧ ∃ k : ℕ, s = 100 ^ k) := by rfl

@[simp]
theorem isLegalScaleCard_zero (j : ℕ) : IsLegalScaleCard j 0 := Or.inl rfl

/-- Any positive legal scale cardinality at level $j$ has the form $100^k$ with $k \le j$. -/
theorem IsLegalScaleCard.exists_pow_le_of_pos {j s : ℕ} (h : IsLegalScaleCard j s) (hs : 0 < s) :
    ∃ k ≤ j, s = 100 ^ k := by
  rcases h with rfl | ⟨-, hlt, k, rfl⟩
  · omega
  · refine ⟨k, ?_, rfl⟩
    by_contra hkj
    have hge := Nat.pow_le_pow_right (by norm_num : 1 ≤ 100) (by omega : j + 1 ≤ k)
    have hpow : 100 ^ (j + 1) = 100 * 100 ^ j := by ring
    omega

private lemma fourth_mul_pow_four_le_pow {j : ℕ} (hj : 6 ≤ j) :
    (j + 1 : ℝ) ^ 4 * 100 ^ 4 ≤ (100 : ℝ) ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    have hm1 : ((m + 1 : ℕ) + 1 : ℝ) ≤ 2 * (m + 1 : ℝ) := by push_cast; linarith
    have h4 : ((m + 1 : ℕ) + 1 : ℝ) ^ 4 ≤ 100 * (m + 1 : ℝ) ^ 4 :=
      (pow_le_pow_left₀ (by positivity) hm1 4).trans (by
        calc (2 * (m + 1 : ℝ)) ^ 4 = 16 * (m + 1 : ℝ) ^ 4 := by ring
          _ ≤ 100 * (m + 1 : ℝ) ^ 4 := by gcongr; norm_num)
    calc ((m + 1 : ℕ) + 1 : ℝ) ^ 4 * 100 ^ 4 ≤ 100 * ((m + 1 : ℝ) ^ 4 * 100 ^ 4) := by linarith
      _ ≤ 100 * (100 : ℝ) ^ m := by gcongr
      _ = (100 : ℝ) ^ (m + 1) := by ring

/-- For $j \ge 6$, any positive legal scale cardinality at level $j$ satisfies $(j + 1)^2 \le s$. -/
theorem IsLegalScaleCard.sq_succ_le_of_six_le_of_pos {j s : ℕ} (h : IsLegalScaleCard j s)
    (hj : 6 ≤ j) (hs : 0 < s) : (j + 1) ^ 2 ≤ s := by
  rcases h with rfl | ⟨hlb, -, -⟩
  · omega
  · have hdiv : (j + 1 : ℝ) ^ 2 ≤ (100 : ℝ) ^ j / (100 ^ 4 * (j + 1 : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith [fourth_mul_pow_four_le_pow hj]
    exact_mod_cast hdiv.trans ((le_max_right _ _).trans hlb)

/-- Linear lower bound $j + 1 \le s$ for positive legal scale cardinalities at level $j \ge 6$. -/
theorem IsLegalScaleCard.succ_le_of_six_le_of_pos {j s : ℕ} (h : IsLegalScaleCard j s)
    (hj : 6 ≤ j) (hs : 0 < s) : j + 1 ≤ s :=
  (by nlinarith : j + 1 ≤ (j + 1) ^ 2).trans (h.sq_succ_le_of_six_le_of_pos hj hs)

end ScaleSlices

section ScaleSums

private lemma ncard_biUnion_finset_disjoint {X ι : Type*} [Finite X] (s : Finset ι)
    (F : ι → Set X) (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (F i) (F j)) :
    (⋃ i ∈ s, F i).ncard = ∑ i ∈ s, (F i).ncard := by
  classical
  cases nonempty_fintype X
  let G : ι → Finset X := fun i ↦ (Set.toFinite (F i)).toFinset
  have hcard : ∀ i, (F i).ncard = (G i).card := fun i ↦
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)
  simp_rw [hcard]
  rw [← Finset.card_biUnion fun i hi j hj hne ↦ Finset.disjoint_left.mpr fun x h₁ h₂ ↦
    Set.disjoint_left.mp (hdisj i hi j hj hne)
      ((Set.Finite.mem_toFinset _).mp h₁) ((Set.Finite.mem_toFinset _).mp h₂),
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  congr 1; ext x; simp

/-- On a finite type, the cardinality of any finite union of dyadic-100 scale slices of $S$ equals
the sum of the corresponding slice cardinalities. -/
theorem ncard_biUnion_selectorScaleSlice {X : Type*} [Finite X] (s : Finset ℕ)
    (lam : Set X → X → ℝ) (S : Set X) :
    (⋃ j ∈ s, selectorScaleSlice lam S j).ncard = ∑ j ∈ s, selectorScaleCard lam S j :=
  ncard_biUnion_finset_disjoint s (selectorScaleSlice lam S) fun _ _ _ _ hne ↦
    disjoint_selectorScaleSlice lam S hne

/-- When all weights on $S$ are dyadic-100 powers at scale $\le \tau$, the slice cardinalities sum
to $|S|$. -/
theorem sum_selectorScaleCard_eq_ncard {X : Type*} [Finite X] {τ : ℕ}
    {lam : Set X → X → ℝ} {S : Set X}
    (hS : ∀ i ∈ S, ∃ j ≤ τ, lam S i = (100 : ℝ) ^ (-(j : ℤ))) :
    ∑ j ∈ Finset.range (τ + 1), selectorScaleCard lam S j = S.ncard := by
  have hcard := ncard_biUnion_selectorScaleSlice (Finset.range (τ + 1)) lam S
  rw [biUnion_selectorScaleSlice_eq hS] at hcard; exact hcard.symm

variable {X : Type*} [Fintype X]

private lemma sum_indicator_eq_sum_toFinset (B : Set X) (f : X → ℝ) :
    ∑ i : X, B.indicator f i = ∑ i ∈ (Set.toFinite B).toFinset, f i := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Set.toFinite B).toFinset)]
  · exact Finset.sum_congr rfl fun i hi ↦
      Set.indicator_of_mem ((Set.Finite.mem_toFinset _).mp hi) _
  · exact fun i _ hi ↦
      Set.indicator_of_notMem (fun hB ↦ hi ((Set.Finite.mem_toFinset _).mpr hB)) _

/-- Indicator weight sum of `selectorScaleSlice lam S j ∩ A`. -/
theorem sum_indicator_selectorScaleSlice_inter (lam : Set X → X → ℝ) (S A : Set X) (j : ℕ) :
    ∑ i : X, (selectorScaleSlice lam S j ∩ A).indicator (lam S) i =
      ((selectorScaleSlice lam S j ∩ A).ncard : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) := by
  classical
  let B : Set X := selectorScaleSlice lam S j ∩ A
  have hconst : ∀ i ∈ (Set.toFinite B).toFinset, lam S i = (100 : ℝ) ^ (-(j : ℤ)) := fun i hi ↦
    ((Set.Finite.mem_toFinset _).mp hi).1.2
  rw [sum_indicator_eq_sum_toFinset B (lam S), Finset.sum_congr rfl hconst,
    Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card B (Set.toFinite B)]

/-- Indicator weight sum of `selectorScaleSlice lam S j`. -/
theorem sum_indicator_selectorScaleSlice (lam : Set X → X → ℝ) (S : Set X) (j : ℕ) :
    ∑ i : X, (selectorScaleSlice lam S j).indicator (lam S) i =
      (selectorScaleCard lam S j : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) := by
  simpa [selectorScaleCard_def] using sum_indicator_selectorScaleSlice_inter lam S Set.univ j

/-- Decomposition of $\sum_{i \in S \cap A} \lambda^S(i)$ across scales $0 \le j \le \tau$. -/
theorem sum_selectorScaleSlice_indicator_inter_eq {τ : ℕ} {lam : Set X → X → ℝ} {S A : Set X}
    (hS : ∀ i ∈ S, ∃ j ≤ τ, lam S i = (100 : ℝ) ^ (-(j : ℤ))) :
    ∑ j ∈ Finset.range (τ + 1), ∑ i : X, (selectorScaleSlice lam S j ∩ A).indicator (lam S) i =
      ∑ i : X, (S ∩ A).indicator (lam S) i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hiA : i ∈ S ∩ A
  · obtain ⟨j₀, hj₀, hEq⟩ := hS i hiA.1
    rw [Finset.sum_eq_single j₀]
    · simp [Set.indicator_of_mem, hiA, hiA.1, hiA.2, hEq]
    · intro j _ hjne
      exact Set.indicator_of_notMem
        (fun (h : i ∈ selectorScaleSlice lam S j ∩ A) ↦
          hjne (hundred_neg_zpow_inj.mp (h.1.2.symm.trans hEq))) _
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · refine (Finset.sum_eq_zero fun j _ ↦ ?_).trans (Set.indicator_of_notMem hiA _).symm
    exact Set.indicator_of_notMem
      (fun (h : i ∈ selectorScaleSlice lam S j ∩ A) ↦ hiA ⟨h.1.1, h.2⟩) _

end ScaleSums

section PreprocessingReductions

private lemma sSup_image_indicator_le {X : Type*} [Fintype X]
    {ℱ' ℱ : Set (Set X)} {lam' lam : Set X → X → ℝ}
    (hEmpty : ℱ' = ∅ ↔ ℱ = ∅) (hnn : ∀ S ∈ ℱ, ∀ i ∈ S, 0 ≤ lam S i)
    (hdom : ∀ S' ∈ ℱ', ∃ S ∈ ℱ, S' ⊆ S ∧ ∀ i ∈ S', lam' S' i ≤ lam S i) (W : Set X) :
    sSup ((fun S' ↦ ∑ i : X, (S' ∩ W).indicator (lam' S') i) '' ℱ') ≤
      sSup ((fun S ↦ ∑ i : X, (S ∩ W).indicator (lam S) i) '' ℱ) := by
  by_cases hℱ' : ℱ'.Nonempty
  · refine csSup_le (hℱ'.image _) ?_
    rintro _ ⟨S', hS', rfl⟩
    obtain ⟨S, hS, hsub, hle⟩ := hdom S' hS'
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
      (le_csSup (Set.toFinite _).bddAbove
        (Set.mem_image_of_mem (fun S : Set X ↦ ∑ i : X, (S ∩ W).indicator (lam S) i) hS))
    by_cases hi : i ∈ S' ∩ W
    · rw [Set.indicator_of_mem hi, Set.indicator_of_mem (s := S ∩ W) ⟨hsub hi.1, hi.2⟩]
      exact hle i hi.1
    · rw [Set.indicator_of_notMem hi]
      by_cases hiSW : i ∈ S ∩ W
      · rw [Set.indicator_of_mem hiSW]; exact hnn S hS i hiSW.1
      · simp [Set.indicator_of_notMem hiSW]
  · have h1 : ℱ' = ∅ := Set.not_nonempty_iff_eq_empty.mp hℱ'
    simp [h1, hEmpty.mp h1]

/-- For any finite type $X$ and any family $\mathcal{F} \subseteq \mathcal{P}(X)$ carrying
nonnegative weights of total mass at least $1$ on each $S \in \mathcal{F}$, capping weights at $1$,
rounding down to powers $100^{-j}$, and discarding scales above $\lfloor \log_{100} |X| \rfloor + 2$
produces a refined family $\mathcal{F}_1$ whose weights are dyadic-100 powers of total mass at least
$100^{-2}$ and pointwise dominate $\mathcal{F}_1$ from above on every slice $W \subseteq X$. -/
theorem exists_dyadic_scale_reduction {X : Type*} [Fintype X]
    {ℱ : Set (Set X)} {lam : Set X → X → ℝ}
    (hlam_nn : ∀ S ∈ ℱ, ∀ i ∈ S, 0 ≤ lam S i)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ i : X, S.indicator (lam S) i) :
    ∃ (ℱ₁ : Set (Set X)) (scale₁ : Set X → X → ℕ) (lam₁ : Set X → X → ℝ),
      (∀ S ∈ ℱ, ∃ S₁ ∈ ℱ₁, S₁ ⊆ S) ∧
      (∀ S₁ ∈ ℱ₁, (∀ i ∈ S₁, scale₁ S₁ i ≤ Nat.log 100 (Fintype.card X) + 2 ∧
          lam₁ S₁ i = (100 : ℝ) ^ (-(scale₁ S₁ i : ℤ))) ∧
        ∀ i ∉ S₁, lam₁ S₁ i = 0) ∧
      (∀ S₁ ∈ ℱ₁, (100 : ℝ) ^ (-2 : ℤ) ≤ ∑ i : X, S₁.indicator (lam₁ S₁) i) ∧
      ∀ W : Set X,
        sSup ((fun S₁ ↦ ∑ i : X, (S₁ ∩ W).indicator (lam₁ S₁) i) '' ℱ₁) ≤
          sSup ((fun S ↦ ∑ i : X, (S ∩ W).indicator (lam S) i) '' ℱ) := by
  classical
  let τ : ℕ := Nat.log 100 (Fintype.card X) + 2
  let lamS : Set X → X → ℝ := fun S i ↦ if i ∈ S then lam S i else 0
  let cap : Set X → X → ℝ := fun S i ↦ min (lamS S i) 1
  let validJ : Set X → X → Finset ℕ := fun S i ↦
    (Finset.range (τ + 1)).filter fun j ↦ (100 : ℝ) ^ (-(j : ℤ)) ≤ cap S i
  let trim : Set X → Set X := fun S ↦ {i ∈ S | (100 : ℝ) ^ (-(τ : ℤ)) ≤ cap S i}
  have hvalid_ne : ∀ S i, i ∈ trim S → (validJ S i).Nonempty := fun S i hi ↦
    ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi.2⟩⟩
  let rawSc : Set X → X → ℕ := fun S i ↦
    if h : i ∈ trim S then (validJ S i).min' (hvalid_ne S i h) else 0
  let rawLam : Set X → X → ℝ := fun S i ↦
    if i ∈ trim S then (100 : ℝ) ^ (-(rawSc S i : ℤ)) else 0
  have hraw : ∀ S i (hi : i ∈ trim S),
      rawSc S i ≤ τ ∧ rawLam S i ≤ lam S i ∧ cap S i / 100 ≤ rawLam S i := by
    intro S i hi
    have hmem : rawSc S i ∈ validJ S i := by
      simp only [rawSc, hi, ↓reduceDIte]; exact Finset.min'_mem _ _
    obtain ⟨hrange, hle⟩ := Finset.mem_filter.mp hmem
    have hlt_tau := Finset.mem_range.mp hrange
    have hle' : rawLam S i ≤ cap S i := by simpa [rawLam, hi] using hle
    have hle_lam : rawLam S i ≤ lam S i := by
      have hmin := hle'.trans (min_le_left _ _)
      simpa [lamS, hi.1] using hmin
    refine ⟨by omega, hle_lam, ?_⟩
    simp only [rawLam, hi, ↓reduceIte]
    by_cases hj0 : rawSc S i = 0
    · rw [hj0]; linarith [min_le_right (lamS S i) 1]
    · have hprev : rawSc S i - 1 ∉ validJ S i := fun hm ↦ by
        have hmin : rawSc S i ≤ rawSc S i - 1 := by
          simpa [rawSc, hi] using Finset.min'_le (validJ S i) (rawSc S i - 1) hm
        omega
      have hlt_p : cap S i < (100 : ℝ) ^ (-((rawSc S i - 1 : ℕ) : ℤ)) := by
        by_contra hge
        exact hprev (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), not_lt.mp hge⟩)
      have hzpow : (100 : ℝ) ^ (-((rawSc S i - 1 : ℕ) : ℤ)) =
          100 * (100 : ℝ) ^ (-(rawSc S i : ℤ)) := by
        have hexp : -((rawSc S i - 1 : ℕ) : ℤ) = 1 + (-(rawSc S i : ℤ)) := by omega
        rw [hexp, zpow_add₀ (by norm_num), zpow_one]
      linarith
  have hraw_lb : ∀ S ∈ ℱ, (100 : ℝ) ^ (-2 : ℤ) ≤ ∑ i : X, (trim S).indicator (rawLam S) i := by
    intro S hS
    have hcap_lb : 1 ≤ ∑ i : X, S.indicator (cap S) i := by
      by_cases hex1 : ∃ i₀ ∈ S, 1 ≤ lam S i₀
      · obtain ⟨i₀, hi₀, h1⟩ := hex1
        have hnn_ind : ∀ i ∈ (Finset.univ : Finset X), 0 ≤ S.indicator (cap S) i :=
          fun i _ ↦ Set.indicator_nonneg (s := S)
            (fun j hj ↦ le_min (by simp [lamS, hj, hlam_nn S hS j hj]) zero_le_one) i
        simpa [Set.indicator_of_mem hi₀, cap, lamS, hi₀, min_eq_right h1] using
          Finset.single_le_sum hnn_ind (Finset.mem_univ i₀)
      · push Not at hex1
        have hEq : S.indicator (cap S) = S.indicator (lam S) := by
          ext i; by_cases hi : i ∈ S
          · simp [cap, lamS, hi, min_eq_left (hex1 i hi).le]
          · simp [Set.indicator_of_notMem hi]
        exact hEq ▸ hlam_lb S hS
    have hcard_lt : (Fintype.card X : ℝ) < (100 : ℝ) ^ (Nat.log 100 (Fintype.card X) + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 100) (Fintype.card X)
    have htail : (Fintype.card X : ℝ) * (100 : ℝ) ^ (-((τ + 1 : ℕ) : ℤ)) ≤ 1 / 10000 := by
      calc (Fintype.card X : ℝ) * (100 : ℝ) ^ (-((τ + 1 : ℕ) : ℤ))
          ≤ (100 : ℝ) ^ (Nat.log 100 (Fintype.card X) + 1) *
              (100 : ℝ) ^ (-((τ + 1 : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_right hcard_lt.le (by positivity)
        _ = (100 : ℝ) ^ (-2 : ℤ) := by
            rw [← zpow_natCast (100 : ℝ), ← zpow_add₀ (by norm_num)]; congr 1; omega
        _ = 1 / 10000 := by norm_num
    have hpt : ∀ i : X, S.indicator (cap S) i / 100 ≤
        (trim S).indicator (rawLam S) i + (100 : ℝ) ^ (-((τ + 1 : ℕ) : ℤ)) := fun i ↦ by
      by_cases hiS : i ∈ S
      · rw [Set.indicator_of_mem hiS]
        by_cases hit : i ∈ trim S
        · rw [Set.indicator_of_mem hit]
          have hnn : (0 : ℝ) ≤ (100 : ℝ) ^ (-((τ + 1 : ℕ) : ℤ)) := by positivity
          linarith [(hraw S i hit).2.2]
        · rw [Set.indicator_of_notMem hit, zero_add]
          have hlt : cap S i < (100 : ℝ) ^ (-(τ : ℤ)) := by
            by_contra hge; exact hit ⟨hiS, not_lt.mp hge⟩
          have hz : (100 : ℝ) ^ (-(τ : ℤ)) / 100 = (100 : ℝ) ^ (-((τ + 1 : ℕ) : ℤ)) := by
            rw [show -((τ + 1 : ℕ) : ℤ) = -(τ : ℤ) - 1 by omega,
              zpow_sub₀ (by norm_num), zpow_one]
          linarith
      · have hnot : i ∉ trim S := fun h ↦ hiS h.1
        rw [Set.indicator_of_notMem hiS, Set.indicator_of_notMem hnot, zero_div, zero_add]
        positivity
    have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset X)) ↦ hpt i
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum_pt
    have hdiv_lb := div_le_div_of_nonneg_right (c := (100 : ℝ)) hcap_lb (by norm_num)
    rw [show (100 : ℝ) ^ (-2 : ℤ) = 1 / 10000 by norm_num]; linarith
  let ℱ₁ : Set (Set X) := trim '' ℱ
  let orig : Set X → Set X := fun S₁ ↦ if h : S₁ ∈ ℱ₁ then h.choose else ∅
  let scale₁ : Set X → X → ℕ := fun S₁ ↦ rawSc (orig S₁)
  let lam₁ : Set X → X → ℝ := fun S₁ ↦ if S₁ ∈ ℱ₁ then rawLam (orig S₁) else 0
  have horig : ∀ S₁ ∈ ℱ₁, orig S₁ ∈ ℱ ∧ trim (orig S₁) = S₁ := fun S₁ hS₁ ↦ by
    simp only [orig, hS₁, ↓reduceDIte]; exact hS₁.choose_spec
  refine ⟨ℱ₁, scale₁, lam₁, fun S hS ↦ ⟨trim S, ⟨S, hS, rfl⟩, fun _ hi ↦ hi.1⟩, ?_, ?_, ?_⟩
  · intro S₁ hS₁; obtain ⟨_, hEq⟩ := horig S₁ hS₁
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hit : i ∈ trim (orig S₁) := hEq.symm ▸ hi
      exact ⟨(hraw (orig S₁) i hit).1, by simp [lam₁, hS₁, scale₁, rawLam, hit]⟩
    · have hit : i ∉ trim (orig S₁) := fun h ↦ hi (hEq ▸ h)
      simp [lam₁, hS₁, rawLam, hit]
  · intro S₁ hS₁; obtain ⟨hmem, hEq⟩ := horig S₁ hS₁
    have hind : S₁.indicator (lam₁ S₁) = (trim (orig S₁)).indicator (rawLam (orig S₁)) := by
      ext i; by_cases hi : i ∈ S₁
      · have hit : i ∈ trim (orig S₁) := hEq.symm ▸ hi; simp [hi, hit, lam₁, hS₁]
      · have hit : i ∉ trim (orig S₁) := fun h ↦ hi (hEq ▸ h); simp [hi, hit]
    simpa [hind] using hraw_lb (orig S₁) hmem
  · refine sSup_image_indicator_le Set.image_eq_empty hlam_nn fun S₁ hS₁ ↦ ?_
    obtain ⟨hmem, hEq⟩ := horig S₁ hS₁
    exact ⟨orig S₁, hmem, hEq.symm.subset.trans (fun _ hi ↦ hi.1), fun i hi ↦ by
      simpa [lam₁, hS₁] using (hraw (orig S₁) i (hEq.symm ▸ hi)).2.1⟩

private lemma exists_subset_sum_lt_two {X : Type*} {w : X → ℝ} (A : Finset X)
    (hw0 : ∀ i ∈ A, 0 ≤ w i ∧ w i ≤ 1) (hlb : (100 : ℝ) ^ (-2 : ℤ) ≤ ∑ i ∈ A, w i) :
    ∃ B ⊆ A, (100 : ℝ) ^ (-2 : ℤ) ≤ ∑ i ∈ B, w i ∧ ∑ i ∈ B, w i < 2 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, A.card = k := ⟨A.card, rfl⟩
  induction k generalizing A with
  | zero => rw [Finset.card_eq_zero.mp hk, Finset.sum_empty] at hlb; norm_num at hlb
  | succ k ih =>
    by_cases hlt : ∑ i ∈ A, w i < 2
    · exact ⟨A, Finset.Subset.refl A, hlb, hlt⟩
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hsum_eq := Finset.sum_erase_add A w hx
      obtain ⟨B, hBA', hlbB, hltB⟩ := ih (A.erase x)
        (fun i hi ↦ hw0 i (Finset.mem_of_mem_erase hi))
        (by linarith [(hw0 x hx).2, show (100 : ℝ) ^ (-2 : ℤ) ≤ 1 by norm_num])
        (by rw [Finset.card_erase_of_mem hx]; omega)
      exact ⟨B, hBA'.trans (Finset.erase_subset x A), hlbB, hltB⟩

/-- Reciprocal-square partial sum upper bound
$\sum_{j=0}^{\tau} (j + 1)^{-2} \le 2 - (\tau + 1)^{-1}$. -/
lemma sum_inv_sq_succ_le_two (τ : ℕ) :
    ∑ j ∈ Finset.range (τ + 1), (1 : ℝ) / (j + 1 : ℝ) ^ 2 ≤ 2 - 1 / (τ + 1 : ℝ) := by
  induction τ with
  | zero => norm_num
  | succ τ ih =>
    rw [Finset.sum_range_succ]
    have hp1 : (0 : ℝ) < (τ + 1 : ℝ) := by positivity
    have hp2 : (0 : ℝ) < ((τ + 1 : ℕ) + 1 : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((τ + 1 : ℕ) + 1 : ℝ) ^ 2 ≤
        1 / (τ + 1 : ℝ) - 1 / ((τ + 1 : ℕ) + 1 : ℝ) := by
      rw [div_sub_div _ _ hp1.ne' hp2.ne', one_mul, mul_one,
        show ((τ + 1 : ℕ) + 1 : ℝ) - (τ + 1 : ℝ) = 1 by push_cast; ring]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos hp1 hp2) (by push_cast; nlinarith)
    linarith

/-- Linear-vs-exponential bound $b + 2 \le 2^{b + 1}$ for natural $b$. -/
lemma add_two_le_two_pow_succ (b : ℕ) : b + 2 ≤ 2 ^ (b + 1) := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    calc b + 1 + 2 ≤ 2 * (b + 2) := by omega
      _ ≤ 2 * 2 ^ (b + 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (b + 1 + 1) := by ring

/-- Total legal-profile threshold series bound across scale indices $0 \le b \le \tau$. -/
lemma sum_scale_cost_le_one (τ : ℕ) :
    ∑ b ∈ Finset.range (τ + 1),
      (if b < 6 then ((b + 2 : ℝ) ^ (b + 1)) * (10 : ℝ) ^ (-10 : ℤ)
       else ((10 : ℝ) ^ (-9 : ℤ)) ^ (b + 1)) ≤ 1 := by
  have hgeom : ∑ b ∈ Finset.range (τ + 1), ((10 : ℝ) ^ (-9 : ℤ)) ^ (b + 1) ≤
      1 / 2 - ((10 : ℝ) ^ (-9 : ℤ)) ^ (τ + 1) / 2 := by
    induction τ with
    | zero => norm_num
    | succ τ ih =>
      rw [Finset.sum_range_succ]
      have hr : (3 / 2 : ℝ) * ((10 : ℝ) ^ (-9 : ℤ)) ^ (τ + 1 + 1) ≤
          (1 / 2 : ℝ) * ((10 : ℝ) ^ (-9 : ℤ)) ^ (τ + 1) := by
        rw [pow_succ', ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith
  calc ∑ b ∈ Finset.range (τ + 1),
        (if b < 6 then ((b + 2 : ℝ) ^ (b + 1)) * (10 : ℝ) ^ (-10 : ℤ)
         else ((10 : ℝ) ^ (-9 : ℤ)) ^ (b + 1))
      ≤ ∑ b ∈ (Finset.range (τ + 1)).filter (· ∈ Finset.range 6),
          ((b + 2 : ℝ) ^ (b + 1)) * (10 : ℝ) ^ (-10 : ℤ) +
        ∑ b ∈ Finset.range (τ + 1), ((10 : ℝ) ^ (-9 : ℤ)) ^ (b + 1) := by
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun b _ ↦ ?_
        by_cases hb : b < 6 <;> simp only [hb, ↓reduceIte, Finset.mem_range]
        · linarith [show (0 : ℝ) ≤ ((10 : ℝ) ^ (-9 : ℤ)) ^ (b + 1) by positivity]
        · linarith
    _ ≤ 1 := (add_le_add ((Finset.sum_le_sum_of_subset_of_nonneg
          (fun b hb ↦ (Finset.mem_filter.mp hb).2) fun _ _ _ ↦ by positivity).trans
          (by norm_num [Finset.sum_range_succ] :
            ∑ b ∈ Finset.range 6, ((b + 2 : ℝ) ^ (b + 1)) * (10 : ℝ) ^ (-10 : ℤ) ≤ 1 / 2))
        (hgeom.trans (sub_le_self _ (by positivity)))).trans (by norm_num)

/-- Sum of $10^{-10 \sum_j s_j}$ over legal scale profiles of bounded cardinality. -/
lemma sum_prof_pow_le {b : ℕ} (profSet : Finset (Fin (b + 1) → ℕ))
    (hcard : profSet.card ≤ (b + 2) ^ (b + 1))
    (hmem : ∀ prof ∈ profSet,
      0 < prof ⟨b, Nat.lt_succ_self b⟩ ∧ ∀ j : Fin (b + 1), IsLegalScaleCard j.1 (prof j)) :
    ∑ prof ∈ profSet, ((10 : ℝ) ^ (-10 : ℤ)) ^ (∑ j : Fin (b + 1), prof j) ≤
      if b < 6 then ((b + 2 : ℝ) ^ (b + 1)) * (10 : ℝ) ^ (-10 : ℤ)
      else ((10 : ℝ) ^ (-9 : ℤ)) ^ (b + 1) := by
  let B : ℝ := if b < 6 then ((b + 2 : ℝ) ^ (b + 1)) * (10 : ℝ) ^ (-10 : ℤ)
    else ((10 : ℝ) ^ (-9 : ℤ)) ^ (b + 1)
  have hb_pos : (0 : ℝ) < (b + 2 : ℝ) ^ (b + 1) := by positivity
  have hpt : ∀ prof ∈ profSet,
      ((10 : ℝ) ^ (-10 : ℤ)) ^ (∑ j : Fin (b + 1), prof j) ≤ B / ((b + 2 : ℝ) ^ (b + 1)) := by
    intro prof hprof; rw [le_div_iff₀ hb_pos, mul_comm]; dsimp [B]
    let ib : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
    have hp := hmem prof hprof
    have hle_sum := Finset.single_le_sum (f := prof) (fun j _ ↦ Nat.zero_le (prof j))
      (Finset.mem_univ ib)
    by_cases hb6 : b < 6
    · simp only [hb6, ↓reduceIte]
      have hle1 : ((10 : ℝ) ^ (-10 : ℤ)) ^ (∑ j, prof j) ≤ (10 : ℝ) ^ (-10 : ℤ) := by
        simpa using pow_le_pow_of_le_one (a := (10 : ℝ) ^ (-10 : ℤ)) (by positivity)
          (by norm_num) (hp.1.trans_le hle_sum)
      exact mul_le_mul_of_nonneg_left hle1 hb_pos.le
    · simp only [hb6, ↓reduceIte]
      have hsq : (b + 1) ^ 2 ≤ ∑ j, prof j :=
        ((hp.2 ib).sq_succ_le_of_six_le_of_pos (Nat.le_of_not_lt hb6) hp.1).trans hle_sum
      have h2pow : (b + 2 : ℝ) ^ (b + 1) ≤ (2 : ℝ) ^ (∑ j, prof j) := by
        exact_mod_cast (Nat.pow_le_pow_left (add_two_le_two_pow_succ b) (b + 1)).trans
          (by rw [← pow_mul, ← sq]; exact Nat.pow_le_pow_right (by norm_num) hsq)
      have hSb_ge : b + 1 ≤ ∑ j, prof j := (by nlinarith : b + 1 ≤ (b + 1) ^ 2).trans hsq
      calc ((b + 2 : ℝ) ^ (b + 1)) * ((10 : ℝ) ^ (-10 : ℤ)) ^ (∑ j, prof j)
          ≤ (2 * (10 : ℝ) ^ (-10 : ℤ)) ^ (∑ j, prof j) := by rw [mul_pow]; gcongr
        _ ≤ ((10 : ℝ) ^ (-9 : ℤ)) ^ (∑ j, prof j) := by gcongr; norm_num
        _ ≤ ((10 : ℝ) ^ (-9 : ℤ)) ^ (b + 1) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hSb_ge
  calc ∑ prof ∈ profSet, ((10 : ℝ) ^ (-10 : ℤ)) ^ (∑ j : Fin (b + 1), prof j)
      ≤ (profSet.card : ℝ) * (B / ((b + 2 : ℝ) ^ (b + 1))) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hpt
    _ ≤ ((b + 2 : ℝ) ^ (b + 1)) * (B / ((b + 2 : ℝ) ^ (b + 1))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (div_nonneg (by positivity) hb_pos.le)
    _ = B := mul_div_cancel₀ B hb_pos.ne'

private lemma exists_legal_scale_subset {X : Type*} [Fintype X] {τ : ℕ}
    {S₁ : Set X} {sc : X → ℕ} {w : X → ℝ}
    (hsc : ∀ i ∈ S₁, sc i ≤ τ ∧ w i = (100 : ℝ) ^ (-(sc i : ℤ)))
    (hlb : (100 : ℝ) ^ (-2 : ℤ) ≤ ∑ i : X, S₁.indicator w i) :
    ∃ S₂ ⊆ S₁, (∀ j : ℕ, IsLegalScaleCard j {i ∈ S₂ | sc i = j}.ncard) ∧
      (100 : ℝ) ^ (-4 : ℤ) ≤ ∑ i : X, S₂.indicator w i := by
  classical
  let A₀ : Finset X := (Set.toFinite S₁).toFinset
  have hwA₀ : ∀ i ∈ A₀, 0 ≤ w i ∧ w i ≤ 1 := fun i hi ↦ by
    rw [(hsc i ((Set.Finite.mem_toFinset _).mp hi)).2]
    exact ⟨by positivity, by simpa using hundred_neg_zpow_antitone (Nat.cast_nonneg (sc i))⟩
  obtain ⟨A, hAA₀, hlbA, hltA⟩ := exists_subset_sum_lt_two A₀ hwA₀
    ((sum_indicator_eq_sum_toFinset S₁ w) ▸ hlb)
  have hAS₁ : (A : Set X) ⊆ S₁ := fun i hi ↦
    (Set.Finite.mem_toFinset _).mp (hAA₀ (Finset.mem_coe.mp hi))
  let sliceA : ℕ → Finset X := fun j ↦ A.filter fun i ↦ sc i = j
  have hA_eq : (Finset.range (τ + 1)).biUnion sliceA = A := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_range, sliceA, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hiA, _⟩ ↦ hiA,
      fun hiA ↦ ⟨sc i, by have := (hsc i (hAS₁ hiA)).1; omega, hiA, rfl⟩⟩
  have hsum_slices : ∑ i ∈ A, w i =
      ∑ j ∈ Finset.range (τ + 1), ((sliceA j).card : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) := by
    rw [← hA_eq, Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun i h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconst : ∀ i ∈ sliceA j, w i = (100 : ℝ) ^ (-(j : ℤ)) := fun i hi ↦ by
      obtain ⟨hiA, hj⟩ := Finset.mem_filter.mp hi; rw [(hsc i (hAS₁ hiA)).2, hj]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hround : ∀ j : ℕ, ∃ B ⊆ sliceA j,
      (B.card = 0 ∨ ∃ k : ℕ, B.card = 100 ^ k) ∧ ((sliceA j).card : ℝ) / 100 ≤ (B.card : ℝ) := by
    intro j
    by_cases h0 : (sliceA j).card = 0
    · exact ⟨∅, Finset.empty_subset _, Or.inl Finset.card_empty, by simp [h0]⟩
    · let k := Nat.log 100 (sliceA j).card
      obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq (Nat.pow_log_le_self 100 h0)
      have hk_lt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 100) (sliceA j).card
      have hpow : 100 ^ (k + 1) = 100 * 100 ^ k := by ring
      have hlt_real : ((sliceA j).card : ℝ) < 100 * (B.card : ℝ) := by
        rw [hBcard]; exact_mod_cast (hpow ▸ hk_lt)
      exact ⟨B, hBsub, Or.inr ⟨k, hBcard⟩, by linarith⟩
  choose B hBsub hBpow hBdiv using hround
  let C : ℕ → Finset X := fun j ↦
    if j ≤ τ ∧ (100 : ℝ) ^ j / (100 ^ 4 * (j + 1 : ℝ) ^ 2) ≤ ((B j).card : ℝ) then B j else ∅
  let S₂_fin : Finset X := (Finset.range (τ + 1)).biUnion C
  have hC_sub : ∀ j, C j ⊆ sliceA j := fun j ↦ by
    dsimp [C]; split_ifs <;> [exact hBsub j; exact Finset.empty_subset _]
  have hdisjC : Pairwise fun j₁ j₂ ↦ Disjoint (C j₁) (C j₂) := fun j₁ j₂ hne ↦
    Finset.disjoint_left.mpr fun i h₁ h₂ ↦
      hne ((Finset.mem_filter.mp (hC_sub j₁ h₁)).2.symm.trans
        (Finset.mem_filter.mp (hC_sub j₂ h₂)).2)
  have hS₂_sub : (S₂_fin : Set X) ⊆ S₁ := fun i hi ↦ by
    obtain ⟨j, _, hiC⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hi)
    exact hAS₁ (Finset.mem_filter.mp (hC_sub j hiC)).1
  have hslice_eq : ∀ j : ℕ, {i ∈ (S₂_fin : Set X) | sc i = j} = (C j : Set X) := fun j ↦ by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, S₂_fin, Finset.mem_biUnion, Finset.mem_range]
    refine ⟨fun ⟨⟨j', _, hiC'⟩, hj⟩ ↦ ?_, fun hiC ↦ ?_⟩
    · rwa [← (Finset.mem_filter.mp (hC_sub j' hiC')).2.symm.trans hj]
    · have hjle : j ≤ τ := by by_contra hgt; simp [C, hgt] at hiC
      exact ⟨⟨j, by omega, hiC⟩, (Finset.mem_filter.mp (hC_sub j hiC)).2⟩
  refine ⟨(S₂_fin : Set X), hS₂_sub, fun j ↦ ?_, ?_⟩
  · rw [hslice_eq j, Set.ncard_coe_finset]; dsimp [C]; split_ifs with hcond
    · rcases hBpow j with h0 | ⟨k, hk⟩
      · exact Or.inl h0
      · refine Or.inr ⟨max_le (by rw [hk]; exact_mod_cast Nat.one_le_pow k 100 (by norm_num))
          hcond.2, ?_, k, hk⟩
        have hle_sum := Finset.single_le_sum
          (f := fun j' : ℕ ↦ ((sliceA j').card : ℝ) * (100 : ℝ) ^ (-(j' : ℤ)))
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega : j < τ + 1))
        have hmul : ((sliceA j).card : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) * (100 : ℝ) ^ j <
            2 * (100 : ℝ) ^ j := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        rw [mul_assoc, ← zpow_natCast (100 : ℝ) j, ← zpow_add₀ (by norm_num), neg_add_cancel,
          zpow_zero, mul_one] at hmul
        exact_mod_cast (Nat.cast_le.mpr (Finset.card_le_card (hBsub j))).trans_lt hmul
    · exact Or.inl rfl
  · have hind : ∑ i : X, (S₂_fin : Set X).indicator w i =
        ∑ j ∈ Finset.range (τ + 1), ((C j).card : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) := by
      have h1 : ∑ i : X, (S₂_fin : Set X).indicator w i = ∑ i ∈ S₂_fin, w i := by
        rw [sum_indicator_eq_sum_toFinset]; congr 1; ext i; simp
      rw [h1, Finset.sum_biUnion fun _ _ _ _ hne ↦ hdisjC hne]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hconstC : ∀ i ∈ C j, w i = (100 : ℝ) ^ (-(j : ℤ)) := fun i hi ↦ by
        rw [(hsc i (hS₂_sub (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩)))).2,
          (Finset.mem_filter.mp (hC_sub j hi)).2]
      rw [Finset.sum_congr rfl hconstC, Finset.sum_const, nsmul_eq_mul]
    have hsumB : (100 : ℝ) ^ (-3 : ℤ) ≤
        ∑ j ∈ Finset.range (τ + 1), ((B j).card : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) := by
      have h1 : (∑ j ∈ Finset.range (τ + 1),
          ((sliceA j).card : ℝ) * (100 : ℝ) ^ (-(j : ℤ))) / 100 ≤
          ∑ j ∈ Finset.range (τ + 1), ((B j).card : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) := by
        rw [Finset.sum_div]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (hBdiv j) (by positivity)
      exact ((by norm_num : (100 : ℝ) ^ (-3 : ℤ) ≤ (100 : ℝ) ^ (-2 : ℤ) / 100).trans
        (div_le_div_of_nonneg_right (hsum_slices ▸ hlbA) (by norm_num))).trans h1
    have hdrop : ∑ j ∈ Finset.range (τ + 1),
        (((B j).card : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) -
          ((C j).card : ℝ) * (100 : ℝ) ^ (-(j : ℤ))) ≤ 2 * (100 : ℝ) ^ (-4 : ℤ) := by
      calc ∑ j ∈ Finset.range (τ + 1),
            (((B j).card : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) -
              ((C j).card : ℝ) * (100 : ℝ) ^ (-(j : ℤ)))
          ≤ (100 : ℝ) ^ (-4 : ℤ) *
              ∑ j ∈ Finset.range (τ + 1), (1 : ℝ) / (j + 1 : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjle : j ≤ τ := by simpa using hj
            dsimp [C]; split_ifs with hcond
            · rw [sub_self]; positivity
            · simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero]
              have hlt : ((B j).card : ℝ) < (100 : ℝ) ^ j / (100 ^ 4 * (j + 1 : ℝ) ^ 2) := by
                by_contra hge; exact hcond ⟨hjle, not_lt.mp hge⟩
              have hc : (100 : ℝ) ^ j * (100 : ℝ) ^ (-(j : ℤ)) = 1 := by
                rw [← zpow_natCast (100 : ℝ) j, ← zpow_add₀ (by norm_num),
                  add_neg_cancel, zpow_zero]
              calc ((B j).card : ℝ) * (100 : ℝ) ^ (-(j : ℤ))
                  ≤ ((100 : ℝ) ^ j / (100 ^ 4 * (j + 1 : ℝ) ^ 2)) * (100 : ℝ) ^ (-(j : ℤ)) := by
                    gcongr
                _ = ((100 : ℝ) ^ j * (100 : ℝ) ^ (-(j : ℤ))) / (100 ^ 4 * (j + 1 : ℝ) ^ 2) :=
                    div_mul_eq_mul_div _ _ _
                _ = (100 : ℝ) ^ (-4 : ℤ) * ((1 : ℝ) / (j + 1 : ℝ) ^ 2) := by
                    rw [hc]; norm_num; ring
        _ ≤ 2 * (100 : ℝ) ^ (-4 : ℤ) := by
            have := sum_inv_sq_succ_le_two τ
            have : (0 : ℝ) ≤ 1 / (τ + 1 : ℝ) := by positivity
            have : (0 : ℝ) ≤ (100 : ℝ) ^ (-4 : ℤ) := by positivity
            nlinarith
    rw [Finset.sum_sub_distrib] at hdrop; rw [hind]
    linarith [show (100 : ℝ) ^ (-3 : ℤ) = 100 * (100 : ℝ) ^ (-4 : ℤ) by norm_num,
      show (0 : ℝ) ≤ (100 : ℝ) ^ (-4 : ℤ) by positivity]

/-- Given a family $\mathcal{F}_1 \subseteq \mathcal{P}(X)$ with dyadic-100 weights at scales at
most $\tau$ and total weight at least $100^{-2}$ on every member, trimming total mass below $2$,
rounding each nonempty slice cardinality down to a power of $100$, and dropping light scales
produces a refined family $\mathcal{F}_2$ whose slice cardinalities satisfy `IsLegalScaleCard` at
every level and retain total weight at least $100^{-4}$. -/
theorem exists_legal_scale_reduction {X : Type*} [Fintype X] {τ : ℕ}
    {ℱ₁ : Set (Set X)} {scale₁ : Set X → X → ℕ} {lam₁ : Set X → X → ℝ}
    (hscale₁ : ∀ S₁ ∈ ℱ₁, ∀ i ∈ S₁,
      scale₁ S₁ i ≤ τ ∧ lam₁ S₁ i = (100 : ℝ) ^ (-(scale₁ S₁ i : ℤ)))
    (hlb₁ : ∀ S₁ ∈ ℱ₁, (100 : ℝ) ^ (-2 : ℤ) ≤ ∑ i : X, S₁.indicator (lam₁ S₁) i) :
    ∃ (ℱ₂ : Set (Set X)) (scale₂ : Set X → X → ℕ) (lam₂ : Set X → X → ℝ),
      (∀ S₁ ∈ ℱ₁, ∃ S₂ ∈ ℱ₂, S₂ ⊆ S₁) ∧
      (∀ S₂ ∈ ℱ₂, (∀ i ∈ S₂, scale₂ S₂ i ≤ τ ∧
          lam₂ S₂ i = (100 : ℝ) ^ (-(scale₂ S₂ i : ℤ))) ∧
        ∀ i ∉ S₂, lam₂ S₂ i = 0) ∧
      (∀ S₂ ∈ ℱ₂, ∀ j : ℕ, IsLegalScaleCard j (selectorScaleCard lam₂ S₂ j)) ∧
      (∀ S₂ ∈ ℱ₂, (100 : ℝ) ^ (-4 : ℤ) ≤ ∑ i : X, S₂.indicator (lam₂ S₂) i) ∧
      ∀ W : Set X,
        sSup ((fun S₂ ↦ ∑ i : X, (S₂ ∩ W).indicator (lam₂ S₂) i) '' ℱ₂) ≤
          sSup ((fun S₁ ↦ ∑ i : X, (S₁ ∩ W).indicator (lam₁ S₁) i) '' ℱ₁) := by
  classical
  choose trim₂ htrim_sub htrim_legal htrim_lb using fun S₁ (hS₁ : S₁ ∈ ℱ₁) ↦
    exists_legal_scale_subset (hscale₁ S₁ hS₁) (hlb₁ S₁ hS₁)
  let trimMap : Set X → Set X := fun S₁ ↦ if h : S₁ ∈ ℱ₁ then trim₂ S₁ h else ∅
  let ℱ₂ : Set (Set X) := trimMap '' ℱ₁
  let orig₁ : Set X → Set X := fun S₂ ↦ if h : S₂ ∈ ℱ₂ then h.choose else ∅
  let scale₂ : Set X → X → ℕ := fun S₂ ↦ scale₁ (orig₁ S₂)
  let lam₂ : Set X → X → ℝ := fun S₂ i ↦
    if S₂ ∈ ℱ₂ ∧ i ∈ S₂ then lam₁ (orig₁ S₂) i else 0
  have horig_spec : ∀ S₂ ∈ ℱ₂, ∃ hmem : orig₁ S₂ ∈ ℱ₁,
      trim₂ (orig₁ S₂) hmem = S₂ ∧ S₂ ⊆ orig₁ S₂ := fun S₂ hS₂ ↦ by
    have horig : orig₁ S₂ ∈ ℱ₁ ∧ trimMap (orig₁ S₂) = S₂ := by
      simp only [orig₁, hS₂, ↓reduceDIte]; exact hS₂.choose_spec
    have hEq : trim₂ (orig₁ S₂) horig.1 = S₂ := by simpa [trimMap, horig.1] using horig.2
    exact ⟨horig.1, hEq, hEq.symm.subset.trans (htrim_sub (orig₁ S₂) horig.1)⟩
  refine ⟨ℱ₂, scale₂, lam₂,
    fun S₁ hS₁ ↦ ⟨trimMap S₁, ⟨S₁, hS₁, rfl⟩, by simpa [trimMap, hS₁] using htrim_sub S₁ hS₁⟩,
    ?_, ?_, ?_, ?_⟩
  · intro S₂ hS₂; obtain ⟨hmem, -, hsub⟩ := horig_spec S₂ hS₂
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ by simp [lam₂, hi]⟩
    have hsc := hscale₁ (orig₁ S₂) hmem i (hsub hi)
    exact ⟨hsc.1, by simp [lam₂, hS₂, hi, scale₂, hsc.2]⟩
  · intro S₂ hS₂ j; obtain ⟨hmem, htrim_eq, hsub⟩ := horig_spec S₂ hS₂
    have hEq := selectorScaleSlice_eq_of_scale (S := S₂) (lam := lam₂) (fun i hi ↦ by
      simpa [lam₂, hS₂, hi] using (hscale₁ (orig₁ S₂) hmem i (hsub hi)).2) j
    have hset : {i ∈ S₂ | scale₁ (orig₁ S₂) i = j} =
        {i ∈ trim₂ (orig₁ S₂) hmem | scale₁ (orig₁ S₂) i = j} := by ext i; simp [htrim_eq]
    rw [selectorScaleCard_def, hEq, hset]; exact htrim_legal (orig₁ S₂) hmem j
  · intro S₂ hS₂; obtain ⟨hmem, htrim_eq, -⟩ := horig_spec S₂ hS₂
    have hEq : ∑ i : X, S₂.indicator (lam₂ S₂) i =
        ∑ i : X, (trim₂ (orig₁ S₂) hmem).indicator (lam₁ (orig₁ S₂)) i :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : i ∈ S₂
        · have hit : i ∈ trim₂ (orig₁ S₂) hmem := htrim_eq.symm ▸ hi; simp [hi, hit, lam₂, hS₂]
        · have hit : i ∉ trim₂ (orig₁ S₂) hmem := fun h ↦ hi (htrim_eq ▸ h); simp [hi, hit]
    exact hEq ▸ htrim_lb (orig₁ S₂) hmem
  · refine sSup_image_indicator_le Set.image_eq_empty
      (fun S₁ hS₁ i hi ↦ by rw [(hscale₁ S₁ hS₁ i hi).2]; positivity) fun S₂ hS₂ ↦ ?_
    obtain ⟨hmem, -, hsub⟩ := horig_spec S₂ hS₂
    exact ⟨orig₁ S₂, hmem, hsub, fun i hi ↦ by simp [lam₂, hS₂, hi]⟩

/-- Combined dyadic-100 discretization and legal scale-profile reduction: any family
$\mathcal{F} \subseteq \mathcal{P}(X)$ with nonnegative weights of total mass at least $1$ on each
member admits a subset-refined family $\mathcal{F}'$ with dyadic-100 weights at scales at most
$\lfloor \log_{100} |X| \rfloor + 2$, legal slice cardinalities at every level, total weight at
least $100^{-4}$ on each member, and slicewise `sSup` bounded above by that of $\mathcal{F}$. -/
theorem exists_preprocessed_selector_family {X : Type*} [Fintype X]
    {ℱ : Set (Set X)} {lam : Set X → X → ℝ}
    (hlam_nn : ∀ S ∈ ℱ, ∀ i ∈ S, 0 ≤ lam S i)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ i : X, S.indicator (lam S) i) :
    ∃ (ℱ' : Set (Set X)) (scale' : Set X → X → ℕ) (lam' : Set X → X → ℝ),
      (∀ S ∈ ℱ, ∃ S' ∈ ℱ', S' ⊆ S) ∧
      (∀ S' ∈ ℱ', (∀ i ∈ S', scale' S' i ≤ Nat.log 100 (Fintype.card X) + 2 ∧
          lam' S' i = (100 : ℝ) ^ (-(scale' S' i : ℤ))) ∧
        ∀ i ∉ S', lam' S' i = 0) ∧
      (∀ S' ∈ ℱ', ∀ j : ℕ, IsLegalScaleCard j (selectorScaleCard lam' S' j)) ∧
      (∀ S' ∈ ℱ', (100 : ℝ) ^ (-4 : ℤ) ≤ ∑ i : X, S'.indicator (lam' S') i) ∧
      ∀ W : Set X,
        sSup ((fun S' ↦ ∑ i : X, (S' ∩ W).indicator (lam' S') i) '' ℱ') ≤
          sSup ((fun S ↦ ∑ i : X, (S ∩ W).indicator (lam S) i) '' ℱ) := by
  obtain ⟨ℱ₁, scale₁, lam₁, hsub₁, hsc₁, hlb₁, hsup₁⟩ :=
    exists_dyadic_scale_reduction hlam_nn hlam_lb
  obtain ⟨ℱ₂, scale₂, lam₂, hsub₂, hsc₂, hleg₂, hlb₂, hsup₂⟩ :=
    exists_legal_scale_reduction (τ := Nat.log 100 (Fintype.card X) + 2)
      (fun S₁ hS₁ ↦ (hsc₁ S₁ hS₁).1) hlb₁
  refine ⟨ℱ₂, scale₂, lam₂, fun S hS ↦ ?_, hsc₂, hleg₂, hlb₂, fun W ↦ (hsup₂ W).trans (hsup₁ W)⟩
  obtain ⟨S₁, hS₁, hsubS₁⟩ := hsub₁ S hS
  obtain ⟨S₂, hS₂, hsubS₂⟩ := hsub₂ S₁ hS₁
  exact ⟨S₂, hS₂, hsubS₂.trans hsubS₁⟩

end PreprocessingReductions

/-! ### 2. Selector Feasibility, `(S, W)`-Fragments, and Minimum Fragment Structure -/

section SelectorFragments

variable {X : Type*} [Fintype X]

/-- $(Z, b, \mathbf{s}_b, t)$-feasibility of $S' \in \mathcal{F}$ at scale cutoff $\tau$: $S'$ has
slice cardinalities $s_j$ and slices $S'_j \subseteq Z$ for all $j \le b$, and the weight of
$S' \cap Z$ above scale $b$ is at least one hundredth of the total weight of $S'$ above scale $b$
minus $100^{-b} (\sum_{j \le b} s_j - t)$. -/
def IsSelectorFeasible (τ : ℕ) (ℱ : Set (Set X)) (lam : Set X → X → ℝ) (Z : Set X) (b : ℤ)
    (s : ℕ → ℕ) (t : ℕ) (S' : Set X) : Prop :=
  S' ∈ ℱ ∧
    (∀ j : ℕ, (j : ℤ) ≤ b → selectorScaleCard lam S' j = s j) ∧
    (∀ j : ℕ, (j : ℤ) ≤ b → selectorScaleSlice lam S' j ⊆ Z) ∧
    (1 / 100 : ℝ) *
      ((∑ j ∈ (Finset.range (τ + 1)).filter (fun j : ℕ ↦ b + 1 ≤ (j : ℤ)),
          ∑ i : X, (selectorScaleSlice lam S' j).indicator (lam S') i) -
        (100 : ℝ) ^ (-b) *
          ((∑ j ∈ (Finset.range (τ + 1)).filter (fun j : ℕ ↦ (j : ℤ) ≤ b), (s j : ℝ)) -
            (t : ℝ))) ≤
      ∑ j ∈ (Finset.range (τ + 1)).filter (fun j : ℕ ↦ b + 1 ≤ (j : ℤ)),
        ∑ i : X, (selectorScaleSlice lam S' j ∩ Z).indicator (lam S') i

/-- Definitional expansion of `IsSelectorFeasible`. -/
lemma isSelectorFeasible_def (τ : ℕ) (ℱ : Set (Set X)) (lam : Set X → X → ℝ) (Z : Set X) (b : ℤ)
    (s : ℕ → ℕ) (t : ℕ) (S' : Set X) :
    IsSelectorFeasible τ ℱ lam Z b s t S' ↔
      S' ∈ ℱ ∧
        (∀ j : ℕ, (j : ℤ) ≤ b → selectorScaleCard lam S' j = s j) ∧
        (∀ j : ℕ, (j : ℤ) ≤ b → selectorScaleSlice lam S' j ⊆ Z) ∧
        (1 / 100 : ℝ) *
          ((∑ j ∈ (Finset.range (τ + 1)).filter (fun j : ℕ ↦ b + 1 ≤ (j : ℤ)),
              ∑ i : X, (selectorScaleSlice lam S' j).indicator (lam S') i) -
            (100 : ℝ) ^ (-b) *
              ((∑ j ∈ (Finset.range (τ + 1)).filter (fun j : ℕ ↦ (j : ℤ) ≤ b), (s j : ℝ)) -
                (t : ℝ))) ≤
          ∑ j ∈ (Finset.range (τ + 1)).filter (fun j : ℕ ↦ b + 1 ≤ (j : ℤ)),
            ∑ i : X, (selectorScaleSlice lam S' j ∩ Z).indicator (lam S') i := by rfl

/-- $U \subseteq X$ is an $(S, W)$-fragment at index $b \in \{-1, 0, \dots, \tau\}$ if
$U \subseteq S \setminus W$ and there exists a $(W \cup U, b, \mathbf{s}(S)_b, |U|)$-feasible
witness $S' \in \mathcal{F}$. -/
def IsSelectorFragment (τ : ℕ) (ℱ : Set (Set X)) (lam : Set X → X → ℝ) (S W : Set X) (b : ℤ)
    (U : Set X) : Prop :=
  U ⊆ S \ W ∧ -1 ≤ b ∧ b ≤ (τ : ℤ) ∧
    ∃ S' : Set X, IsSelectorFeasible τ ℱ lam (W ∪ U) b (selectorScaleCard lam S) U.ncard S'

/-- Definitional expansion of `IsSelectorFragment`. -/
lemma isSelectorFragment_def (τ : ℕ) (ℱ : Set (Set X)) (lam : Set X → X → ℝ) (S W : Set X)
    (b : ℤ) (U : Set X) :
    IsSelectorFragment τ ℱ lam S W b U ↔
      U ⊆ S \ W ∧ -1 ≤ b ∧ b ≤ (τ : ℤ) ∧
        ∃ S' : Set X,
          IsSelectorFeasible τ ℱ lam (W ∪ U) b (selectorScaleCard lam S) U.ncard S' := by rfl

/-- Index-filter simplification `{j ∈ range (τ + 1) | j ≤ b} = range (b + 1)` when `b ≤ τ`. -/
lemma filter_range_le_nat {τ b : ℕ} (hb : b ≤ τ) :
    (Finset.range (τ + 1)).filter (fun j : ℕ ↦ (j : ℤ) ≤ (b : ℤ)) = Finset.range (b + 1) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- Index-filter simplification `{j ∈ range (τ + 1) | j ≤ b - 1} = range b` when `b ≤ τ`. -/
lemma filter_range_le_pred_nat {τ b : ℕ} (hb : b ≤ τ) :
    (Finset.range (τ + 1)).filter (fun j : ℕ ↦ (j : ℤ) ≤ (b : ℤ) - 1) = Finset.range b := by
  ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- For every $S \in \mathcal{F}$ with dyadic-100 scales at most $\tau$, $S \setminus W$ is an
$(S, W)$-fragment at index $\tau$. -/
theorem isSelectorFragment_sdiff {τ : ℕ} {ℱ : Set (Set X)} {lam : Set X → X → ℝ} {S : Set X}
    (hS : S ∈ ℱ) (hsc : ∀ i ∈ S, ∃ j ≤ τ, lam S i = (100 : ℝ) ^ (-(j : ℤ))) (W : Set X) :
    IsSelectorFragment τ ℱ lam S W (τ : ℤ) (S \ W) := by
  refine ⟨Subset.rfl, by omega, le_rfl, S, hS, fun _ _ ↦ rfl, fun _ _ i hi ↦ ?_, ?_⟩
  · by_cases hiW : i ∈ W <;> [exact Or.inl hiW; exact Or.inr ⟨hi.1, hiW⟩]
  · have hempty : (Finset.range (τ + 1)).filter (fun j : ℕ ↦ (τ : ℤ) + 1 ≤ (j : ℤ)) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
    rw [hempty, filter_range_le_nat le_rfl, Finset.sum_empty, Finset.sum_empty, ← Nat.cast_sum,
      sum_selectorScaleCard_eq_ncard hsc]
    have hle : ((S \ W).ncard : ℝ) ≤ (S.ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite S)
    linarith [mul_nonneg (show (0 : ℝ) ≤ (100 : ℝ) ^ (-(τ : ℤ)) by positivity)
      (sub_nonneg.mpr hle)]

/-- The minimum fragment index $b_T = b(S, W) \in \{-1, 0, \dots, \tau\}$ minimizing $b$ over all
$(S, W)$-fragments (defaulting to $\tau$ if none exists). -/
def minSelectorFragmentIndex (τ : ℕ) (ℱ : Set (Set X)) (lam : Set X → X → ℝ)
    (S W : Set X) : ℤ := by
  classical
  let B := (Finset.Icc (-1 : ℤ) (τ : ℤ)).filter fun b ↦
    ∃ U : Set X, IsSelectorFragment τ ℱ lam S W b U
  exact if h : B.Nonempty then B.min' h else (τ : ℤ)

/-- A minimum $(S, W)$-fragment $T = T(S, W)$ minimizing first the index $b$ and second $|T|$
(defaulting to $S \setminus W$ if no $(S, W)$-fragment exists). -/
def minSelectorFragment (τ : ℕ) (ℱ : Set (Set X)) (lam : Set X → X → ℝ)
    (S W : Set X) : Set X := by
  classical
  let b₀ := minSelectorFragmentIndex τ ℱ lam S W
  exact if h : ∃ k : ℕ, ∃ U : Set X, IsSelectorFragment τ ℱ lam S W b₀ U ∧ U.ncard = k then
    (Nat.find_spec h).choose
  else S \ W

/-- `minSelectorFragmentIndex` is a lower bound on the index of any $(S, W)$-fragment. -/
theorem minSelectorFragmentIndex_le {τ : ℕ} {ℱ : Set (Set X)} {lam : Set X → X → ℝ}
    {S W : Set X} {b : ℤ} {U : Set X} (hfrag : IsSelectorFragment τ ℱ lam S W b U) :
    minSelectorFragmentIndex τ ℱ lam S W ≤ b := by
  classical
  unfold minSelectorFragmentIndex
  let B := (Finset.Icc (-1 : ℤ) (τ : ℤ)).filter fun b' ↦
    ∃ U' : Set X, IsSelectorFragment τ ℱ lam S W b' U'
  have hbB : b ∈ B :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hfrag.2.1, hfrag.2.2.1⟩, U, hfrag⟩
  have hne : B.Nonempty := ⟨b, hbB⟩
  simpa [B, hne] using Finset.min'_le B b hbB

/-- Whenever some $(S, W)$-fragment exists, `minSelectorFragment` is an $(S, W)$-fragment at index
`minSelectorFragmentIndex`. -/
theorem isSelectorFragment_minSelectorFragment {τ : ℕ} {ℱ : Set (Set X)} {lam : Set X → X → ℝ}
    {S W : Set X} (hex : ∃ b U, IsSelectorFragment τ ℱ lam S W b U) :
    IsSelectorFragment τ ℱ lam S W
      (minSelectorFragmentIndex τ ℱ lam S W) (minSelectorFragment τ ℱ lam S W) := by
  classical
  obtain ⟨b₁, U₁, hfrag₁⟩ := hex
  let B := (Finset.Icc (-1 : ℤ) (τ : ℤ)).filter fun b' ↦
    ∃ U' : Set X, IsSelectorFragment τ ℱ lam S W b' U'
  have hb₁ : b₁ ∈ B :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hfrag₁.2.1, hfrag₁.2.2.1⟩, U₁, hfrag₁⟩
  have hne : B.Nonempty := ⟨b₁, hb₁⟩
  have hb₀_eq : minSelectorFragmentIndex τ ℱ lam S W = B.min' hne := by
    unfold minSelectorFragmentIndex; simp [B, hne]
  obtain ⟨_, U₀, hfrag₀⟩ := Finset.mem_filter.mp (Finset.min'_mem B hne)
  have hex_k : ∃ k : ℕ, ∃ U : Set X,
      IsSelectorFragment τ ℱ lam S W (minSelectorFragmentIndex τ ℱ lam S W) U ∧ U.ncard = k :=
    ⟨U₀.ncard, U₀, hb₀_eq ▸ hfrag₀, rfl⟩
  unfold minSelectorFragment; simp only [hex_k, ↓reduceDIte]
  exact (Nat.find_spec hex_k).choose_spec.1

/-- `minSelectorFragment` minimizes cardinality among all $(S, W)$-fragments at
`minSelectorFragmentIndex`. -/
theorem ncard_minSelectorFragment_le {τ : ℕ} {ℱ : Set (Set X)} {lam : Set X → X → ℝ}
    {S W U : Set X}
    (hfrag : IsSelectorFragment τ ℱ lam S W (minSelectorFragmentIndex τ ℱ lam S W) U) :
    (minSelectorFragment τ ℱ lam S W).ncard ≤ U.ncard := by
  classical
  have hex_k : ∃ k : ℕ, ∃ U' : Set X,
      IsSelectorFragment τ ℱ lam S W (minSelectorFragmentIndex τ ℱ lam S W) U' ∧ U'.ncard = k :=
    ⟨U.ncard, U, hfrag, rfl⟩
  unfold minSelectorFragment; simp only [hex_k, ↓reduceDIte]
  rw [(Nat.find_spec hex_k).choose_spec.2]
  exact Nat.find_min' hex_k ⟨U, hfrag, rfl⟩

/-- `minSelectorFragment` is always contained in $S \setminus W$. -/
theorem minSelectorFragment_subset_sdiff (τ : ℕ) (ℱ : Set (Set X)) (lam : Set X → X → ℝ)
    (S W : Set X) : minSelectorFragment τ ℱ lam S W ⊆ S \ W := by
  classical
  unfold minSelectorFragment; dsimp only; split_ifs with hex
  · exact (Nat.find_spec hex).choose_spec.1.1
  · exact Subset.rfl

/-- Exact slice characterization of `minSelectorFragment`: for any witness $S'$ feasible for
`W ∪ minSelectorFragment τ ℱ lam S W` at `minSelectorFragmentIndex`, removing $W$ from the union of
the slices of $S'$ up to `minSelectorFragmentIndex` recovers `minSelectorFragment` exactly. -/
theorem biUnion_selectorScaleSlice_sdiff_eq_minSelectorFragment {τ : ℕ} {ℱ : Set (Set X)}
    {lam : Set X → X → ℝ} {S W S' : Set X}
    (hex : ∃ b U, IsSelectorFragment τ ℱ lam S W b U)
    (hfeas : IsSelectorFeasible τ ℱ lam (W ∪ minSelectorFragment τ ℱ lam S W)
      (minSelectorFragmentIndex τ ℱ lam S W) (selectorScaleCard lam S)
      (minSelectorFragment τ ℱ lam S W).ncard S') :
    (⋃ j ∈ (Finset.range (τ + 1)).filter
        (fun j : ℕ ↦ (j : ℤ) ≤ minSelectorFragmentIndex τ ℱ lam S W),
        selectorScaleSlice lam S' j) \ W =
      minSelectorFragment τ ℱ lam S W := by
  let T := minSelectorFragment τ ℱ lam S W
  let b_T := minSelectorFragmentIndex τ ℱ lam S W
  have hfragT := isSelectorFragment_minSelectorFragment hex
  apply Set.Subset.antisymm
  · rintro x ⟨hxU, hxW⟩
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_range] at hxU
    obtain ⟨j, ⟨-, hjle⟩, hxj⟩ := hxU
    exact (hfeas.2.2.1 j hjle hxj).resolve_left hxW
  · intro x (hxT : x ∈ T)
    by_contra hxnot
    have hxnotW : x ∉ W := (hfragT.1 hxT).2
    have hxnot_low : ∀ j : ℕ, (j : ℤ) ≤ b_T → x ∉ selectorScaleSlice lam S' j := fun j hj hxj ↦
      hxnot ⟨Set.mem_biUnion (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := hfragT.2.2.1; omega), hj⟩) hxj, hxnotW⟩
    let T' : Set X := T \ {x}
    have hcardT' : T'.ncard + 1 = T.ncard := by
      rw [← Set.insert_sdiff_self_of_mem hxT,
        Set.ncard_insert_of_notMem (fun (h : x ∈ T') ↦ h.2 rfl) (Set.toFinite T')]
    have hWT' : W ∪ T' = (W ∪ T) \ {x} := by
      ext y; simp only [Set.mem_union, T', Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun hW ↦ ⟨Or.inl hW, fun hyx ↦ hxnotW (hyx ▸ hW)⟩)
        (fun ⟨hT, hy⟩ ↦ ⟨Or.inr hT, hy⟩),
        fun ⟨hWT, hy⟩ ↦ hWT.elim Or.inl (fun hT ↦ Or.inr ⟨hT, hy⟩)⟩
    have hfragT' : IsSelectorFragment τ ℱ lam S W b_T T' := by
      refine ⟨Set.sdiff_subset.trans hfragT.1, hfragT.2.1, hfragT.2.2.1, S',
        hfeas.1, hfeas.2.1, fun j hj y hy ↦ ?_, ?_⟩
      · rw [hWT']; exact ⟨hfeas.2.2.1 j hj hy, fun hyx ↦ hxnot_low j hj (hyx ▸ hy)⟩
      · let J_hi := (Finset.range (τ + 1)).filter fun j : ℕ ↦ b_T + 1 ≤ (j : ℤ)
        have hinter_eq : ∀ j, selectorScaleSlice lam S' j ∩ (W ∪ T') =
            (selectorScaleSlice lam S' j ∩ (W ∪ T)) \ {x} := fun j ↦ by
          rw [hWT']; ext y; simp [and_assoc]
        have hsdiff_self : ∀ {A : Set X}, x ∉ A → A \ {x} = A := fun {A} hxA ↦ by
          ext y; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨And.left, fun hy ↦ ⟨hy, fun hyx ↦ hxA (hyx ▸ hy)⟩⟩
        have hdrop : ∑ j ∈ J_hi, ∑ i : X, (selectorScaleSlice lam S' j ∩ (W ∪ T)).indicator
            (lam S') i - (100 : ℝ) ^ (-(b_T + 1)) ≤
            ∑ j ∈ J_hi, ∑ i : X, (selectorScaleSlice lam S' j ∩ (W ∪ T')).indicator (lam S') i := by
          by_cases hex_hi : ∃ j₀ ∈ J_hi, x ∈ selectorScaleSlice lam S' j₀
          · obtain ⟨j₀, hj₀, hxj₀⟩ := hex_hi
            have hdiff : ∑ j ∈ J_hi, (∑ i : X,
                (selectorScaleSlice lam S' j ∩ (W ∪ T)).indicator (lam S') i -
                ∑ i : X, (selectorScaleSlice lam S' j ∩ (W ∪ T')).indicator (lam S') i) =
                (100 : ℝ) ^ (-(j₀ : ℤ)) := by
              rw [Finset.sum_eq_single j₀]
              · let B₀ := selectorScaleSlice lam S' j₀ ∩ (W ∪ T)
                have hmem₀ : x ∈ B₀ := ⟨hxj₀, Or.inr hxT⟩
                have hnotB₀ : x ∉ B₀ \ {x} := fun h ↦ h.2 rfl
                have hncard₀ : (B₀ \ {x}).ncard + 1 = B₀.ncard := by
                  rw [← Set.ncard_insert_of_notMem hnotB₀ (Set.toFinite _),
                    Set.insert_sdiff_self_of_mem hmem₀]
                rw [sum_indicator_selectorScaleSlice_inter, sum_indicator_selectorScaleSlice_inter,
                  hinter_eq j₀, ← hncard₀]
                push_cast; ring
              · intro j _ hjne
                have hnotj : x ∉ selectorScaleSlice lam S' j :=
                  Set.disjoint_left.mp (disjoint_selectorScaleSlice lam S' hjne.symm) hxj₀
                have hnotB : x ∉ selectorScaleSlice lam S' j ∩ (W ∪ T) := fun h ↦ hnotj h.1
                rw [hinter_eq j, hsdiff_self hnotB, sub_self]
              · exact fun hnot ↦ False.elim (hnot hj₀)
            rw [Finset.sum_sub_distrib] at hdiff
            linarith [hundred_neg_zpow_antitone (Finset.mem_filter.mp hj₀).2]
          · push Not at hex_hi
            have hEq_all : ∑ j ∈ J_hi, ∑ i : X,
                (selectorScaleSlice lam S' j ∩ (W ∪ T')).indicator (lam S') i =
                ∑ j ∈ J_hi, ∑ i : X,
                (selectorScaleSlice lam S' j ∩ (W ∪ T)).indicator (lam S') i :=
              Finset.sum_congr rfl fun j hj ↦ by
                have hnotB : x ∉ selectorScaleSlice lam S' j ∩ (W ∪ T) := fun h ↦ hex_hi j hj h.1
                rw [hinter_eq j, hsdiff_self hnotB]
            linarith [show (0 : ℝ) ≤ (100 : ℝ) ^ (-(b_T + 1)) by positivity]
        have hz_bT : (100 : ℝ) ^ (-b_T) = 100 * (100 : ℝ) ^ (-(b_T + 1)) := by
          rw [show -b_T = 1 + (-(b_T + 1)) by omega, zpow_add₀ (by norm_num), zpow_one]
        have hcard_real : (T.ncard : ℝ) = (T'.ncard : ℝ) + 1 := by exact_mod_cast hcardT'.symm
        have hfeas2 := hfeas.2.2.2
        change (1 / 100 : ℝ) * ((∑ j ∈ J_hi, _) - _) ≤ ∑ j ∈ J_hi, _ at hfeas2 ⊢
        rw [hcard_real, hz_bT] at hfeas2; rw [hz_bT]; linarith
    have hmin : T.ncard ≤ T'.ncard := ncard_minSelectorFragment_le hfragT'
    omega

/-- Discrete Abel summation: if all tail sums $\sum_{j=k}^B 100^{-j} d_j$ are nonnegative for
$k \le B$, then $\sum_{j=0}^B d_j \ge 0$. -/
lemma sum_nonneg_of_tail_weighted_nonneg {B : ℕ} {d : ℕ → ℝ}
    (hu : ∀ k ≤ B, 0 ≤ ∑ j ∈ Finset.Icc k B, (100 : ℝ) ^ (-(j : ℤ)) * d j) :
    0 ≤ ∑ j ∈ Finset.range (B + 1), d j := by
  let w : ℕ → ℝ := fun k ↦ if k = 0 then 1 else (100 : ℝ) ^ k - (100 : ℝ) ^ (k - 1)
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by
    dsimp [w]; split_ifs
    · norm_num
    · exact sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1))
  have hw_sum : ∀ j : ℕ, ∑ k ∈ Finset.range (j + 1), w k = (100 : ℝ) ^ j := fun j ↦ by
    induction j with
    | zero => simp [w]
    | succ j ih => rw [Finset.sum_range_succ, ih]; simp [w]
  have hd_eq : ∀ j ∈ Finset.range (B + 1), d j =
      ∑ k ∈ Finset.range (B + 1),
        if k ≤ j then w k * ((100 : ℝ) ^ (-(j : ℤ)) * d j) else 0 := by
    intro j hj
    have hjB : j ≤ B := by simpa using hj
    have hfilter : (Finset.range (B + 1)).filter (· ≤ j) = Finset.range (j + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [← Finset.sum_filter, hfilter, ← Finset.sum_mul, hw_sum j, ← mul_assoc,
      ← zpow_natCast (100 : ℝ) j, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul]
  rw [Finset.sum_congr rfl hd_eq, Finset.sum_comm]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  have hkB : k ≤ B := by simpa using hk
  have hfilterIcc : (Finset.range (B + 1)).filter (k ≤ ·) = Finset.Icc k B := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [← Finset.sum_filter, hfilterIcc, ← Finset.mul_sum]
  exact mul_nonneg (hw_nn k) (hu k hkB)

/-- Tail scale-weight comparison inequalities used to lower the minimum fragment index from $B$ to
$b' - 1$. -/
lemma tail_scale_sum_bounds {b' B : ℕ} (hb'B : b' ≤ B) {s : ℕ → ℕ}
    {t' t : ℕ} (ht'_le_s : (t' : ℝ) ≤ ∑ j ∈ Finset.range b', (s j : ℝ))
    (ht'_le_t : (t' : ℝ) ≤ (t : ℝ)) :
    (100 : ℝ) ^ (-((B : ℤ) + 1)) * ∑ j ∈ Finset.Icc b' B, (s j : ℝ) ≤
      (9 / 100 : ℝ) * ∑ j ∈ Finset.Icc b' B, (s j : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) ∧
    (100 : ℝ) ^ (-(b' : ℤ)) * (t' : ℝ) - (100 : ℝ) ^ (-((B : ℤ) + 1)) * (t : ℝ) ≤
      (100 : ℝ) ^ (-(b' : ℤ)) * (∑ j ∈ Finset.range b', (s j : ℝ)) -
      (100 : ℝ) ^ (-((B : ℤ) + 1)) * (∑ j ∈ Finset.range b', (s j : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjB : (j : ℤ) ≤ (B : ℤ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2
    have hz1 : (100 : ℝ) ^ (-((B : ℤ) + 1)) = (1 / 100 : ℝ) * (100 : ℝ) ^ (-(B : ℤ)) := by
      rw [show -((B : ℤ) + 1) = (-1 : ℤ) + (-(B : ℤ)) by omega,
        zpow_add₀ (by norm_num)]; norm_num
    have hmul := mul_le_mul_of_nonneg_right (hundred_neg_zpow_antitone hjB)
      (Nat.cast_nonneg (s j))
    have hnn : (0 : ℝ) ≤ (s j : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) := by positivity
    have hcomm : (100 : ℝ) ^ (-(j : ℤ)) * (s j : ℝ) = (s j : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) :=
      mul_comm _ _
    rw [hz1]; linarith
  · have := sub_nonneg.mpr (hundred_neg_zpow_antitone
      (a := (b' : ℤ)) (b := (B : ℤ) + 1) (by omega))
    have : (0 : ℝ) ≤ (100 : ℝ) ^ (-((B : ℤ) + 1)) := by positivity
    nlinarith

private lemma selector_fragment_drop_index {τ B b' : ℕ} {ℱ : Set (Set X)}
    {lam : Set X → X → ℝ} {S W S' : Set X} (hb'B : b' ≤ B) (hBτ : B ≤ τ)
    (hfragT : IsSelectorFragment τ ℱ lam S W (B : ℤ) (minSelectorFragment τ ℱ lam S W))
    (hfeas : IsSelectorFeasible τ ℱ lam (W ∪ minSelectorFragment τ ℱ lam S W) (B : ℤ)
      (selectorScaleCard lam S) (minSelectorFragment τ ℱ lam S W).ncard S')
    (T_slice : ℕ → Set X) (hT_slice : ∀ j, T_slice j = selectorScaleSlice lam S' j ∩
      minSelectorFragment τ ℱ lam S W)
    (hT_union : (⋃ j ∈ Finset.range (B + 1), T_slice j) = minSelectorFragment τ ℱ lam S W)
    (hT'_le_s : ((⋃ j ∈ Finset.range b', T_slice j).ncard : ℝ) ≤
      ∑ j ∈ Finset.range b', (selectorScaleCard lam S j : ℝ))
    (hT'_le_T : ((⋃ j ∈ Finset.range b', T_slice j).ncard : ℝ) ≤
      ((minSelectorFragment τ ℱ lam S W).ncard : ℝ))
    (hlbW : (1 / 10 : ℝ) * ∑ j ∈ Finset.Icc b' B,
        (selectorScaleCard lam S j : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) ≤
      ∑ j ∈ Finset.Icc b' B,
        ∑ i : X, (selectorScaleSlice lam S' j ∩
          (W ∪ ⋃ k ∈ Finset.range b', T_slice k)).indicator (lam S') i) :
    IsSelectorFragment τ ℱ lam S W ((b' : ℤ) - 1) (⋃ j ∈ Finset.range b', T_slice j) := by
  set T := minSelectorFragment τ ℱ lam S W
  let s := selectorScaleCard lam S
  set T' : Set X := ⋃ j ∈ Finset.range b', T_slice j
  have hT'_sub : T' ⊆ T := by
    dsimp [T']; rw [← hT_union]
    exact Set.biUnion_mono (Finset.range_mono (by omega)) fun _ _ ↦ Subset.rfl
  refine ⟨hT'_sub.trans hfragT.1, by omega, by omega, S', hfeas.1,
    fun j hj ↦ hfeas.2.1 j (by omega), fun j hj x hx ↦ ?_, ?_⟩
  · rcases hfeas.2.2.1 j (by omega) hx with hxW | hxT
    · exact Or.inl hxW
    · have hj_lt : j < b' := by omega
      exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hj_lt)
        (by rw [hT_slice]; exact ⟨hx, hxT⟩))
  · let J_hiB := (Finset.range (τ + 1)).filter fun j : ℕ ↦ (B : ℤ) + 1 ≤ (j : ℤ)
    let J_hib' := (Finset.range (τ + 1)).filter fun j : ℕ ↦ ((b' : ℤ) - 1) + 1 ≤ (j : ℤ)
    have hpart_hi : J_hib' = Finset.Icc b' B ∪ J_hiB := by
      ext j; simp only [J_hib', J_hiB, Finset.mem_filter, Finset.mem_range,
        Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj_hi : Disjoint (Finset.Icc b' B) J_hiB :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hhi_eq : ∀ j ∈ J_hiB,
        selectorScaleSlice lam S' j ∩ (W ∪ T') = selectorScaleSlice lam S' j ∩ (W ∪ T) :=
      fun j hj ↦ by
        have hjB : B + 1 ≤ j := by have := (Finset.mem_filter.mp hj).2; omega
        have hdisjT : Disjoint (selectorScaleSlice lam S' j) T := by
          rw [← hT_union, Set.disjoint_iUnion₂_right]; intro k hk
          refine (disjoint_selectorScaleSlice lam S' (j₁ := j) (j₂ := k) ?_).mono_right ?_
          · have := Finset.mem_range.mp hk; omega
          · rw [hT_slice]; exact Set.inter_subset_left
        ext x; simp only [Set.mem_inter_iff, Set.mem_union]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.imp_right (hT'_sub ·)⟩, fun ⟨h1, h2⟩ ↦
          ⟨h1, h2.elim Or.inl (fun hT ↦ False.elim (Set.disjoint_left.mp hdisjT h1 hT))⟩⟩
    have hsum_inter : ∑ j ∈ J_hib', ∑ i : X,
        (selectorScaleSlice lam S' j ∩ (W ∪ T')).indicator (lam S') i =
        ∑ j ∈ Finset.Icc b' B, ∑ i : X,
          (selectorScaleSlice lam S' j ∩ (W ∪ T')).indicator (lam S') i +
        ∑ j ∈ J_hiB, ∑ i : X, (selectorScaleSlice lam S' j ∩ (W ∪ T)).indicator (lam S') i := by
      rw [hpart_hi, Finset.sum_union hdisj_hi]
      congr 1; exact Finset.sum_congr rfl fun j hj ↦ by rw [hhi_eq j hj]
    have hsum_full : ∑ j ∈ J_hib', ∑ i : X, (selectorScaleSlice lam S' j).indicator (lam S') i =
        ∑ j ∈ Finset.Icc b' B, (s j : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) +
        ∑ j ∈ J_hiB, ∑ i : X, (selectorScaleSlice lam S' j).indicator (lam S') i := by
      rw [hpart_hi, Finset.sum_union hdisj_hi]; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : (j : ℤ) ≤ (B : ℤ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2
      rw [sum_indicator_selectorScaleSlice, hfeas.2.1 j hj_le]
    have hsplit_s : ∑ j ∈ Finset.range (B + 1), (s j : ℝ) =
        ∑ j ∈ Finset.range b', (s j : ℝ) + ∑ j ∈ Finset.Icc b' B, (s j : ℝ) := by
      rw [show Finset.range (B + 1) = Finset.range b' ∪ Finset.Icc b' B by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          have := Finset.mem_range.mp h1; have := (Finset.mem_Icc.mp h2).1; omega)]
    obtain ⟨hdag1, hdag2⟩ := tail_scale_sum_bounds hb'B hT'_le_s hT'_le_T
    have hz_b' : (100 : ℝ) ^ (-((b' : ℤ) - 1)) = 100 * (100 : ℝ) ^ (-(b' : ℤ)) := by
      rw [show -((b' : ℤ) - 1) = 1 + (-(b' : ℤ)) by omega, zpow_add₀ (by norm_num), zpow_one]
    have hz_B : (100 : ℝ) ^ (-(B : ℤ)) = 100 * (100 : ℝ) ^ (-((B : ℤ) + 1)) := by
      rw [show -(B : ℤ) = 1 + (-((B : ℤ) + 1)) by omega, zpow_add₀ (by norm_num), zpow_one]
    have hfeas2 := hfeas.2.2.2
    rw [filter_range_le_nat hBτ, hsplit_s] at hfeas2
    change _ ≤ ∑ j ∈ J_hib', _
    rw [filter_range_le_pred_nat (hb'B.trans hBτ), hsum_full, hsum_inter, hz_b']
    change (1 / 100 : ℝ) * ((∑ j ∈ J_hiB, _) - _) ≤ ∑ j ∈ J_hiB, _ at hfeas2
    dsimp only [T, s] at hdag1 hdag2 hsplit_s hlbW ⊢; rw [hz_B] at hfeas2; linarith

/-- Cardinality lower bound $|T| \ge \frac{9}{10} \sum_{j \le b_T} s_j$ on `minSelectorFragment`
whenever a feasible witness $S'$ exists at `minSelectorFragmentIndex`. -/
theorem nine_tenths_sum_le_ncard_minSelectorFragment {τ : ℕ} {ℱ : Set (Set X)}
    {lam : Set X → X → ℝ} {S W S' : Set X}
    (hex : ∃ b U, IsSelectorFragment τ ℱ lam S W b U)
    (hfeas : IsSelectorFeasible τ ℱ lam (W ∪ minSelectorFragment τ ℱ lam S W)
      (minSelectorFragmentIndex τ ℱ lam S W) (selectorScaleCard lam S)
      (minSelectorFragment τ ℱ lam S W).ncard S') :
    (9 / 10 : ℝ) *
        ∑ j ∈ (Finset.range (τ + 1)).filter
          (fun j : ℕ ↦ (j : ℤ) ≤ minSelectorFragmentIndex τ ℱ lam S W),
          (selectorScaleCard lam S j : ℝ) ≤
      ((minSelectorFragment τ ℱ lam S W).ncard : ℝ) := by
  let T := minSelectorFragment τ ℱ lam S W
  let s := selectorScaleCard lam S
  have hfragT := isSelectorFragment_minSelectorFragment hex
  by_cases hb_neg : minSelectorFragmentIndex τ ℱ lam S W < 0
  · have hempty : (Finset.range (τ + 1)).filter
        (fun j : ℕ ↦ (j : ℤ) ≤ minSelectorFragmentIndex τ ℱ lam S W) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, mul_zero]; positivity
  · push Not at hb_neg
    obtain ⟨B, hbB⟩ := Int.eq_ofNat_of_zero_le hb_neg
    have hBτ : B ≤ τ := by have := hfragT.2.2.1; omega
    have hlow_eq : (Finset.range (τ + 1)).filter
        (fun j : ℕ ↦ (j : ℤ) ≤ minSelectorFragmentIndex τ ℱ lam S W) = Finset.range (B + 1) := by
      rw [hbB]; exact filter_range_le_nat hBτ
    rw [hlow_eq]
    have hobsT := biUnion_selectorScaleSlice_sdiff_eq_minSelectorFragment hex hfeas
    rw [hlow_eq] at hobsT
    have hdisjWT : Disjoint W T := Set.disjoint_left.mpr fun x hxW hxT ↦ (hfragT.1 hxT).2 hxW
    let T_slice : ℕ → Set X := fun j ↦ selectorScaleSlice lam S' j ∩ T
    have hT_union : (⋃ j ∈ Finset.range (B + 1), T_slice j) = T := by
      ext x; simp only [Set.mem_iUnion, Finset.mem_range, T_slice, Set.mem_inter_iff]
      refine ⟨fun ⟨_, _, _, hxT⟩ ↦ hxT, fun hxT ↦ ?_⟩
      change x ∈ minSelectorFragment τ ℱ lam S W at hxT
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp (hobsT.symm ▸ hxT).1
      exact ⟨j, Finset.mem_range.mp hj, hxj, hxT⟩
    have hT_ncard : T.ncard = ∑ j ∈ Finset.range (B + 1), (T_slice j).ncard := by
      rw [← hT_union]; exact ncard_biUnion_finset_disjoint _ _ fun _ _ _ _ hne ↦
        (disjoint_selectorScaleSlice lam S' hne).mono Set.inter_subset_left Set.inter_subset_left
    have hslice_split : ∀ j ≤ B,
        (selectorScaleSlice lam S' j ∩ W).ncard + (T_slice j).ncard = s j := fun j hj ↦ by
      have hj' : (j : ℤ) ≤ minSelectorFragmentIndex τ ℱ lam S W := by omega
      have hunion :
          (selectorScaleSlice lam S' j ∩ W) ∪ T_slice j = selectorScaleSlice lam S' j := by
        ext x; simp only [Set.mem_union, Set.mem_inter_iff, T_slice]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun hx ↦ (hfeas.2.2.1 j hj' hx).elim (fun hW ↦ Or.inl ⟨hx, hW⟩)
            (fun hT ↦ Or.inr ⟨hx, hT⟩)⟩
      rw [← Set.ncard_union_eq (hdisjWT.mono Set.inter_subset_right Set.inter_subset_right)
        (Set.toFinite _) (Set.toFinite _), hunion]
      exact hfeas.2.1 j hj'
    by_contra hlt_all; push Not at hlt_all
    have hex_b' : ∃ b' ≤ B, ∑ j ∈ Finset.Icc b' B, (100 : ℝ) ^ (-(j : ℤ)) *
        (((T_slice j).ncard : ℝ) - (9 / 10 : ℝ) * (s j : ℝ)) < 0 := by
      by_contra hge; push Not at hge
      have hnn := sum_nonneg_of_tail_weighted_nonneg hge
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← hT_ncard] at hnn
      change ((T.ncard : ℝ) < _) at hlt_all; linarith
    obtain ⟨b', hb'B, hub'⟩ := hex_b'
    let T' : Set X := ⋃ j ∈ Finset.range b', T_slice j
    have hT'_ncard : T'.ncard = ∑ j ∈ Finset.range b', (T_slice j).ncard :=
      ncard_biUnion_finset_disjoint _ _ fun _ _ _ _ hne ↦
        (disjoint_selectorScaleSlice lam S' hne).mono Set.inter_subset_left Set.inter_subset_left
    have hT'_le_s : (T'.ncard : ℝ) ≤ ∑ j ∈ Finset.range b', (s j : ℝ) := by
      rw [hT'_ncard, Nat.cast_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have := hslice_split j (by have := Finset.mem_range.mp hj; omega)
      exact_mod_cast (by omega : (T_slice j).ncard ≤ s j)
    have hT'_le_T : (T'.ncard : ℝ) ≤ (T.ncard : ℝ) := by
      rw [hT'_ncard, hT_ncard]
      exact_mod_cast Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have hlbW : (1 / 10 : ℝ) * ∑ j ∈ Finset.Icc b' B, (s j : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) ≤
        ∑ j ∈ Finset.Icc b' B,
          ∑ i : X, (selectorScaleSlice lam S' j ∩ (W ∪ T')).indicator (lam S') i := by
      have h1 : (1 / 10 : ℝ) * ∑ j ∈ Finset.Icc b' B, (s j : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) ≤
          ∑ j ∈ Finset.Icc b' B,
            ((selectorScaleSlice lam S' j ∩ W).ncard : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) := by
        have hEqW : ∀ j ∈ Finset.Icc b' B,
            ((selectorScaleSlice lam S' j ∩ W).ncard : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) =
              (s j : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) -
                ((T_slice j).ncard : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) := fun j hj ↦ by
          have hsp : ((selectorScaleSlice lam S' j ∩ W).ncard : ℝ) + ((T_slice j).ncard : ℝ) =
              (s j : ℝ) := by exact_mod_cast hslice_split j (Finset.mem_Icc.mp hj).2
          linarith [congrArg (· * (100 : ℝ) ^ (-(j : ℤ))) hsp]
        have hcongr : ∑ j ∈ Finset.Icc b' B, (100 : ℝ) ^ (-(j : ℤ)) *
            (((T_slice j).ncard : ℝ) - (9 / 10 : ℝ) * (s j : ℝ)) =
            ∑ j ∈ Finset.Icc b' B, ((T_slice j).ncard : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) -
            (9 / 10 : ℝ) * ∑ j ∈ Finset.Icc b' B, (s j : ℝ) * (100 : ℝ) ^ (-(j : ℤ)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [Finset.sum_congr rfl hEqW, Finset.sum_sub_distrib]; linarith
      refine h1.trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [sum_indicator_selectorScaleSlice_inter]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard
        (Set.inter_subset_inter_right _ Set.subset_union_left) (Set.toFinite _))) (by positivity)
    have hfragT' := selector_fragment_drop_index hb'B hBτ (hbB ▸ hfragT) (hbB ▸ hfeas) T_slice
      (fun _ ↦ rfl) hT_union hT'_le_s hT'_le_T hlbW
    have := minSelectorFragmentIndex_le hfragT'; omega

/-- When every $S' \in \mathcal{F}$ has dyadic-100 scales at most $\tau$, total weight at least
$100^{-4}$, and intersection weight $\sum_{i \in S' \cap W} \lambda^{S'}(i) < 10^{-10}$, the
minimum fragment index of every $S \in \mathcal{F}$ against $W$ is nonnegative. -/
theorem minSelectorFragmentIndex_nonneg_of_bad {τ : ℕ} {ℱ : Set (Set X)} {lam : Set X → X → ℝ}
    {S W : Set X} (hS : S ∈ ℱ)
    (hsc : ∀ S' ∈ ℱ, ∀ i ∈ S', ∃ j ≤ τ, lam S' i = (100 : ℝ) ^ (-(j : ℤ)))
    (hlb : ∀ S' ∈ ℱ, (100 : ℝ) ^ (-4 : ℤ) ≤ ∑ i : X, S'.indicator (lam S') i)
    (hbad : ∀ S' ∈ ℱ, ∑ i : X, (S' ∩ W).indicator (lam S') i < (10 : ℝ) ^ (-10 : ℤ)) :
    0 ≤ minSelectorFragmentIndex τ ℱ lam S W := by
  have hex : ∃ b U, IsSelectorFragment τ ℱ lam S W b U :=
    ⟨(τ : ℤ), S \ W, isSelectorFragment_sdiff hS (hsc S hS) W⟩
  have hfrag := isSelectorFragment_minSelectorFragment hex
  by_contra hlt
  have hb_eq : minSelectorFragmentIndex τ ℱ lam S W = -1 := by have := hfrag.2.1; omega
  obtain ⟨S', hfeas⟩ := hfrag.2.2.2
  have hlow : (Finset.range (τ + 1)).filter
      (fun j : ℕ ↦ (j : ℤ) ≤ minSelectorFragmentIndex τ ℱ lam S W) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
  have hhi : (Finset.range (τ + 1)).filter
      (fun j : ℕ ↦ minSelectorFragmentIndex τ ℱ lam S W + 1 ≤ (j : ℤ)) = Finset.range (τ + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]; omega
  have hT_empty : minSelectorFragment τ ℱ lam S W = ∅ := by
    have hobs := biUnion_selectorScaleSlice_sdiff_eq_minSelectorFragment hex hfeas
    rw [hlow] at hobs; simpa using hobs.symm
  have hfeas2 := hfeas.2.2.2
  rw [hlow, hhi, hT_empty, Set.union_empty, Set.ncard_empty, Nat.cast_zero, Finset.sum_empty,
    sub_zero, mul_zero, sub_zero, sum_selectorScaleSlice_indicator_inter_eq (hsc S' hfeas.1)]
    at hfeas2
  have hfull_eq : ∑ j ∈ Finset.range (τ + 1),
      ∑ i : X, (selectorScaleSlice lam S' j).indicator (lam S') i =
      ∑ i : X, S'.indicator (lam S') i := by
    simpa using sum_selectorScaleSlice_indicator_inter_eq (A := Set.univ) (hsc S' hfeas.1)
  rw [hfull_eq] at hfeas2
  linarith [hlb S' hfeas.1, hbad S' hfeas.1,
    show (100 : ℝ) ^ (-4 : ℤ) = 100 * (10 : ℝ) ^ (-10 : ℤ) by norm_num]

/-- Minimality forces $s_b > 0$ whenever `minSelectorFragmentIndex` equals $b \ge 0$. -/
theorem selectorScaleCard_pos_of_minSelectorFragmentIndex_eq {τ : ℕ} {ℱ : Set (Set X)}
    {lam : Set X → X → ℝ} {S W : Set X} {b : ℕ}
    (hex : ∃ b₀ U, IsSelectorFragment τ ℱ lam S W b₀ U)
    (hb : minSelectorFragmentIndex τ ℱ lam S W = (b : ℤ)) :
    0 < selectorScaleCard lam S b := by
  by_contra h0
  have hsb0 : selectorScaleCard lam S b = 0 := by omega
  have hfrag := isSelectorFragment_minSelectorFragment hex
  obtain ⟨S', hfeas⟩ := hfrag.2.2.2
  let T := minSelectorFragment τ ℱ lam S W
  have hbτ : b ≤ τ := by have := hfrag.2.2.1; omega
  have hS'b_empty : selectorScaleSlice lam S' b = ∅ :=
    (Set.ncard_eq_zero (s := selectorScaleSlice lam S' b) (Set.toFinite _)).mp
      ((hfeas.2.1 b (by omega)).trans hsb0)
  have hT_le : (T.ncard : ℝ) ≤ ∑ j ∈ Finset.range b, (selectorScaleCard lam S j : ℝ) := by
    have hobs := biUnion_selectorScaleSlice_sdiff_eq_minSelectorFragment hex hfeas
    rw [hb, filter_range_le_nat hbτ] at hobs
    have hle : T.ncard ≤ ∑ j ∈ Finset.range (b + 1), selectorScaleCard lam S j := by
      calc T.ncard ≤ (⋃ j ∈ Finset.range (b + 1), selectorScaleSlice lam S' j).ncard := by
            dsimp only [T]; rw [← hobs]; exact Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
        _ = ∑ j ∈ Finset.range (b + 1), selectorScaleCard lam S' j :=
            ncard_biUnion_selectorScaleSlice _ lam S'
        _ = ∑ j ∈ Finset.range (b + 1), selectorScaleCard lam S j :=
            Finset.sum_congr rfl fun j hj ↦ hfeas.2.1 j
              (by rw [hb]; have := Finset.mem_range.mp hj; omega)
    rw [Finset.sum_range_succ, hsb0, add_zero] at hle; exact_mod_cast hle
  have hfrag' : IsSelectorFragment τ ℱ lam S W ((b : ℤ) - 1) T := by
    refine ⟨hfrag.1, by omega, by omega, S', hfeas.1,
      fun j hj ↦ hfeas.2.1 j (by omega), fun j hj ↦ hfeas.2.2.1 j (by omega), ?_⟩
    have hfeas2 := hfeas.2.2.2
    rw [hb, filter_range_le_nat hbτ, Finset.sum_range_succ, hsb0, Nat.cast_zero, add_zero] at hfeas2
    have hhi_eq : (Finset.range (τ + 1)).filter (fun j : ℕ ↦ ((b : ℤ) - 1) + 1 ≤ (j : ℤ)) =
        insert b ((Finset.range (τ + 1)).filter (fun j : ℕ ↦ (b : ℤ) + 1 ≤ (j : ℤ))) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
    have hb_not : b ∉ (Finset.range (τ + 1)).filter (fun j : ℕ ↦ (b : ℤ) + 1 ≤ (j : ℤ)) := by simp
    rw [filter_range_le_pred_nat hbτ, hhi_eq, Finset.sum_insert hb_not, Finset.sum_insert hb_not,
      hS'b_empty]
    simp only [Set.empty_inter, Set.indicator_empty, Finset.sum_const_zero, zero_add]
    have hmul_le := mul_le_mul_of_nonneg_right
      (hundred_neg_zpow_antitone (a := (b : ℤ) - 1) (b := (b : ℤ)) (by omega))
      (sub_nonneg.mpr hT_le)
    linarith
  have := minSelectorFragmentIndex_le hfrag'; omega

end SelectorFragments

/-! ### 3. `[Nontrivial]` Witnesses on `Fin 2` -/

section NontrivialWitnesses

/-- Concrete positive witness for `IsLegalScaleCard` at $j = 0, s = 1$. -/
theorem isLegalScaleCard_zero_one : IsLegalScaleCard 0 1 :=
  Or.inr ⟨by norm_num, by norm_num, 0, by norm_num⟩

/-- Concrete negative witness for `IsLegalScaleCard` at $j = 0, s = 2$. -/
theorem not_isLegalScaleCard_zero_two : ¬ IsLegalScaleCard 0 2 := by
  rw [isLegalScaleCard_def]; norm_num

/-- Concrete positive `[Nontrivial]` witness on `Fin 2` for `IsSelectorFragment`. -/
theorem isSelectorFragment_singleton_fin_two :
    IsSelectorFragment 0 ({{(0 : Fin 2)}} : Set (Set (Fin 2))) (fun _ _ ↦ 1)
      {(0 : Fin 2)} ∅ 0 {(0 : Fin 2)} := by
  simpa using isSelectorFragment_sdiff (τ := 0)
    (ℱ := ({{(0 : Fin 2)}} : Set (Set (Fin 2)))) (lam := fun _ _ ↦ 1)
    (Set.mem_singleton _) (fun _ _ ↦ ⟨0, le_rfl, by norm_num⟩) ∅

/-- Concrete negative `[Nontrivial]` witness on `Fin 2` for `IsSelectorFragment`. -/
theorem not_isSelectorFragment_empty_fin_two :
    ¬ IsSelectorFragment 0 ({{(0 : Fin 2)}} : Set (Set (Fin 2))) (fun _ _ ↦ 1)
      {(0 : Fin 2)} ∅ 0 ∅ := by
  rintro ⟨-, -, -, S', hS', -, hsub, -⟩
  rw [Set.mem_singleton_iff] at hS'; subst hS'
  simpa using hsub 0 le_rfl (by simp : (0 : Fin 2) ∈ selectorScaleSlice _ _ 0)

/-- Concrete positive `[Nontrivial]` witness on `Fin 2` for `IsSelectorFeasible`. -/
theorem isSelectorFeasible_singleton_fin_two :
    IsSelectorFeasible 0 ({{(0 : Fin 2)}} : Set (Set (Fin 2))) (fun _ _ ↦ 1)
      {(0 : Fin 2)} 0 (fun j ↦ if j = 0 then 1 else 0) 1 {(0 : Fin 2)} := by
  obtain ⟨-, -, -, S', hfeas⟩ := isSelectorFragment_singleton_fin_two
  have hS' : S' = {(0 : Fin 2)} := Set.mem_singleton_iff.mp hfeas.1
  subst hS'
  have hcard0 : selectorScaleCard (fun _ _ ↦ 1) ({(0 : Fin 2)} : Set (Fin 2)) 0 = 1 := by
    rw [selectorScaleCard_def, show selectorScaleSlice (fun _ _ ↦ (1 : ℝ)) {(0 : Fin 2)} 0 =
      {(0 : Fin 2)} by ext i; simp]
    simp
  rw [Set.empty_union, Set.ncard_singleton] at hfeas
  refine ⟨hfeas.1, fun j hj ↦ ?_, hfeas.2.2.1, ?_⟩
  · have hj0 : j = 0 := by omega
    subst hj0; simp [hcard0]
  · have hflt : (Finset.range (0 + 1)).filter (fun j : ℕ ↦ (j : ℤ) ≤ 0) = {0} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    have hfeas2 := hfeas.2.2.2
    rw [hflt] at hfeas2 ⊢
    simpa [hcard0] using hfeas2

/-- Concrete negative `[Nontrivial]` witness on `Fin 2` for `IsSelectorFeasible`. -/
theorem not_isSelectorFeasible_singleton_empty_fin_two :
    ¬ IsSelectorFeasible 0 ({{(0 : Fin 2)}} : Set (Set (Fin 2))) (fun _ _ ↦ 1)
      ∅ 0 (fun _ ↦ 1) 0 {(0 : Fin 2)} := by
  rintro ⟨-, -, hsub, -⟩
  exact hsub 0 le_rfl (by simp : (0 : Fin 2) ∈ selectorScaleSlice _ _ 0)

end NontrivialWitnesses

end Papers.arxiv_2204_10309
