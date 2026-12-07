module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Oh Woo, "Analytic Mutual Information in
   Bayesian Neural Networks", arXiv:2201.09815 (v1), https://arxiv.org/abs/2201.09815. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09815.DirichletAnalytic

/-!
# Active Learning Acquisition Functions (`BALD`, `MJEnt`, `BABA`) and Pool Selection

This module formalizes Section 6 ("Application in Active Learning", Algorithm 1
 and uncertainty acquisition functions `BALD`, `MJEnt`, and `BABA`,
lines 337–394 of `main.tex`) of Jae Oh Woo,
*Analytic Mutual Information in Bayesian Neural Networks* (`arXiv:2201.09815v3`).

## Main definitions

* `Papers.arxiv_2201_09815.dirichletMarginalizedJointEntropy`: marginalized joint entropy
  `MJEnt[x]` under Dirichlet encoding, expressed via `ProbabilityTheory.betaDiffEntropy`.
* `Papers.arxiv_2201_09815.babaAcquisition`,
  `Papers.arxiv_2201_09815.analyticBaldAcquisition`, and
  `Papers.arxiv_2201_09815.analyticBabaAcquisition`: the `BABA` ratio acquisition function and
  the closed-form analytic `BALD` and `BABA` acquisition scores under Dirichlet parameters `a`.
* `Papers.arxiv_2201_09815.selectTopK`: deterministic top-`K` candidate selection from a finite
  unlabeled pool.
* `Papers.arxiv_2201_09815.activeLearningStep`, `Papers.arxiv_2201_09815.activeLearningRun`,
  `Papers.arxiv_2201_09815.analyticBaldActiveLearningRun`, and
  `Papers.arxiv_2201_09815.analyticBabaActiveLearningRun`: iterative pool-based active learning
  (`Algorithm 1`, ) up to total budget `K_tot`.

## Main results

* `Papers.arxiv_2201_09815.dirichletMarginalizedJointEntropy_fin_two`: explicit two-class
  reduction of `MJEnt` on `Fin 2`.
* `Papers.arxiv_2201_09815.babaAcquisition_of_nonneg`,
  `Papers.arxiv_2201_09815.babaAcquisition_of_neg`, and
  `Papers.arxiv_2201_09815.babaAcquisition_pos`: sign-branch identities and positivity of `BABA`.
* `Papers.arxiv_2201_09815.selectTopK_subset`, `Papers.arxiv_2201_09815.selectTopK_card`,
  `Papers.arxiv_2201_09815.selectTopK_le_of_mem_of_notMem`, and
  `Papers.arxiv_2201_09815.selectTopK_maximal`: subset validity, exact cardinality `min K U.card`,
  threshold dominance, and sum optimality of `selectTopK`.
* `Papers.arxiv_2201_09815.activeLearningRun_subset_pool`,
  `Papers.arxiv_2201_09815.activeLearningRun_mono`,
  `Papers.arxiv_2201_09815.activeLearningRun_card_step`, and
  `Papers.arxiv_2201_09815.activeLearningRun_reaches_budget`: pool invariance, monotonicity,
  exact cardinality recurrence, and finite-round budget attainment for `Algorithm 1`.

## Source correspondence

* Section 6 (`Algorithm 1` , `BALD`, `MJEnt`, and `BABA`, lines
  337–394) of `main.tex` (`arXiv:2201.09815v3`).

## Formalization Notes

None.
-/

public section

noncomputable section

open ProbabilityTheory Real Finset

namespace Papers.arxiv_2201_09815

section AcquisitionFunctions

variable {ι : Type*} [Fintype ι]

/-- **Marginalized Joint Entropy `MJEnt[x]`** (Section 6, line 364):
`MJEnt[x] = ∑ i, (𝔼 P_i) * (h(P_i⁺) - log (𝔼 P_i))`, where `𝔼 P_i = a i / ∑ k, a k` and
`P_i⁺ ~ Beta(a i + 1, ∑_{j ≠ i} a j)` has differential entropy `betaDiffEntropy`. -/
def dirichletMarginalizedJointEntropy [DecidableEq ι] (a : ι → ℝ) : ℝ :=
  ∑ i : ι, (a i / ∑ k, a k) *
    (betaDiffEntropy (a i + 1) (∑ j ∈ Finset.univ.erase i, a j) - Real.log (a i / ∑ k, a k))

/-- Definitional unfolding of `dirichletMarginalizedJointEntropy`. -/
theorem dirichletMarginalizedJointEntropy_def [DecidableEq ι] (a : ι → ℝ) :
    dirichletMarginalizedJointEntropy a =
      ∑ i : ι, (a i / ∑ k, a k) *
        (betaDiffEntropy (a i + 1) (∑ j ∈ Finset.univ.erase i, a j) -
          Real.log (a i / ∑ k, a k)) := by
  unfold dirichletMarginalizedJointEntropy; rfl

/-- Two-class specialization of `dirichletMarginalizedJointEntropy` on `Fin 2`. -/
theorem dirichletMarginalizedJointEntropy_fin_two (α₁ α₂ : ℝ) :
    dirichletMarginalizedJointEntropy (![α₁, α₂] : Fin 2 → ℝ) =
      (α₁ / (α₁ + α₂)) * (betaDiffEntropy (α₁ + 1) α₂ - Real.log (α₁ / (α₁ + α₂))) +
        (α₂ / (α₁ + α₂)) * (betaDiffEntropy (α₂ + 1) α₁ - Real.log (α₂ / (α₁ + α₂))) := by
  rw [dirichletMarginalizedJointEntropy_def, Fin.sum_univ_two, Fin.sum_univ_two]
  have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [herase0, herase1, Finset.sum_singleton, Finset.sum_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **`BABA` acquisition function** (Section 6, lines 358–363):
returns `BALD / MJEnt` when `0 ≤ MJEnt` and `MJEnt / BALD` when `MJEnt < 0`. -/
def babaAcquisition (bald mjent : ℝ) : ℝ :=
  if 0 ≤ mjent then bald / mjent else mjent / bald

/-- Definitional unfolding of `babaAcquisition`. -/
theorem babaAcquisition_def (bald mjent : ℝ) :
    babaAcquisition bald mjent = if 0 ≤ mjent then bald / mjent else mjent / bald := by
  unfold babaAcquisition; rfl

/-- On the nonnegative `MJEnt` branch, `BABA` equals `BALD / MJEnt`. -/
@[simp]
theorem babaAcquisition_of_nonneg {bald mjent : ℝ} (h : 0 ≤ mjent) :
    babaAcquisition bald mjent = bald / mjent := by
  rw [babaAcquisition_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- On the negative `MJEnt` branch, `BABA` equals `MJEnt / BALD`. -/
@[simp]
theorem babaAcquisition_of_neg {bald mjent : ℝ} (h : mjent < 0) :
    babaAcquisition bald mjent = mjent / bald := by
  rw [babaAcquisition_def, ite_eq_right_iff.mpr fun hp ↦ absurd h (not_lt_of_ge hp)]

/-- `BABA` is strictly positive whenever both `BALD` and `MJEnt` are strictly positive. -/
theorem babaAcquisition_pos {bald mjent : ℝ} (hbald : 0 < bald) (hmjent : 0 < mjent) :
    0 < babaAcquisition bald mjent := by
  rw [babaAcquisition_of_nonneg hmjent.le]
  exact div_pos hbald hmjent

/-- Analytic `BALD` acquisition value under Dirichlet parameters `a` (Section 6, lines 357, 367). -/
def analyticBaldAcquisition [DecidableEq ι] (a : ι → ℝ) : ℝ :=
  dirichletMutualInfoExact a

/-- Definitional unfolding of `analyticBaldAcquisition`. -/
theorem analyticBaldAcquisition_def [DecidableEq ι] (a : ι → ℝ) :
    analyticBaldAcquisition a = dirichletMutualInfoExact a := by
  unfold analyticBaldAcquisition; rfl

/-- Analytic `BABA` acquisition value under Dirichlet parameters `a` (Section 6, lines 358–367). -/
def analyticBabaAcquisition [DecidableEq ι] (a : ι → ℝ) : ℝ :=
  babaAcquisition (dirichletMutualInfoExact a) (dirichletMarginalizedJointEntropy a)

/-- Definitional unfolding of `analyticBabaAcquisition`. -/
theorem analyticBabaAcquisition_def [DecidableEq ι] (a : ι → ℝ) :
    analyticBabaAcquisition a =
      babaAcquisition (dirichletMutualInfoExact a) (dirichletMarginalizedJointEntropy a) := by
  unfold analyticBabaAcquisition; rfl

end AcquisitionFunctions

section PoolSelection

variable {β : Type*}

private def pickMax (U : Finset β) (score : β → ℝ) : Option β :=
  if h : U.Nonempty then some (Classical.choose (U.exists_max_image score h)) else none

private lemma pickMax_eq_none_iff {U : Finset β} {score : β → ℝ} :
    pickMax U score = none ↔ U = ∅ := by
  unfold pickMax
  split_ifs with h
  · simp [h.ne_empty]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private lemma pickMax_mem_and_max {U : Finset β} {score : β → ℝ} {x : β}
    (hx : pickMax U score = some x) :
    x ∈ U ∧ ∀ y ∈ U, score y ≤ score x := by
  unfold pickMax at hx
  split_ifs at hx with h
  · injection hx with hxe
    subst hxe
    exact Classical.choose_spec (U.exists_max_image score h)

variable [DecidableEq β]

/-- Deterministic top-`K` candidate selection from a finite pool `U` maximizing `score`
(Section 6, Algorithm 1 line 387). -/
def selectTopK (U : Finset β) : ℕ → (β → ℝ) → Finset β
  | 0, _ => ∅
  | k + 1, score =>
    match pickMax U score with
    | none => ∅
    | some x => insert x (selectTopK (U.erase x) k score)

/-- Selecting `0` candidates yields the empty set. -/
@[simp]
theorem selectTopK_zero (U : Finset β) (score : β → ℝ) :
    selectTopK U 0 score = ∅ := by
  unfold selectTopK; rfl

/-- Selecting from the empty candidate pool yields the empty set. -/
@[simp]
theorem selectTopK_empty (K : ℕ) (score : β → ℝ) :
    selectTopK (∅ : Finset β) K score = ∅ := by
  cases K with
  | zero => exact selectTopK_zero ∅ score
  | succ k =>
    unfold selectTopK
    have hnone : pickMax (∅ : Finset β) score = none := pickMax_eq_none_iff.mpr rfl
    rw [hnone]

/-- Every element chosen by `selectTopK U K score` belongs to the candidate pool `U`. -/
theorem selectTopK_subset (U : Finset β) (K : ℕ) (score : β → ℝ) :
    selectTopK U K score ⊆ U := by
  induction K generalizing U with
  | zero =>
    rw [selectTopK_zero]
    exact Finset.empty_subset U
  | succ k ih =>
    unfold selectTopK
    cases hpick : pickMax U score with
    | none => exact Finset.empty_subset U
    | some x =>
      have hxU : x ∈ U := (pickMax_mem_and_max hpick).1
      exact Finset.insert_subset hxU ((ih (U.erase x)).trans (Finset.erase_subset x U))

/-- `selectTopK U K score` selects exactly `min K U.card` candidates. -/
theorem selectTopK_card (U : Finset β) (K : ℕ) (score : β → ℝ) :
    (selectTopK U K score).card = min K U.card := by
  induction K generalizing U with
  | zero =>
    rw [selectTopK_zero, Finset.card_empty, Nat.zero_min]
  | succ k ih =>
    unfold selectTopK
    cases hpick : pickMax U score with
    | none =>
      have hU : U = ∅ := pickMax_eq_none_iff.mp hpick
      subst hU
      simp
    | some x =>
      have hxU : x ∈ U := (pickMax_mem_and_max hpick).1
      have hx_notMem : x ∉ selectTopK (U.erase x) k score := fun hmem ↦
        Finset.notMem_erase x U (selectTopK_subset (U.erase x) k score hmem)
      rw [Finset.card_insert_of_notMem hx_notMem, ih (U.erase x), Finset.card_erase_of_mem hxU]
      have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨x, hxU⟩
      omega

/-- Every selected candidate `x ∈ selectTopK U K score` dominates every unselected candidate
`y ∈ U \ selectTopK U K score` in acquisition score. -/
theorem selectTopK_le_of_mem_of_notMem {U : Finset β} {K : ℕ} {score : β → ℝ}
    {x y : β} (hx : x ∈ selectTopK U K score) (hy : y ∈ U \ selectTopK U K score) :
    score y ≤ score x := by
  induction K generalizing U with
  | zero =>
    rw [selectTopK_zero] at hx
    exact absurd hx (Finset.notMem_empty x)
  | succ k ih =>
    unfold selectTopK at hx hy
    cases hpick : pickMax U score with
    | none =>
      rw [hpick] at hx
      exact absurd hx (Finset.notMem_empty x)
    | some m =>
      rw [hpick] at hx hy
      obtain ⟨hmU, hm_max⟩ := pickMax_mem_and_max hpick
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hy
      obtain ⟨hyU, hym, hy_notSub⟩ := hy
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx_sub
      · exact hm_max y hyU
      · exact ih hx_sub (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hym, hyU⟩, hy_notSub⟩)

/-- **Optimality of `selectTopK`**: among all subsets `T ⊆ U` of cardinality `min K U.card`,
`selectTopK U K score` achieves the maximum total acquisition score. -/
theorem selectTopK_maximal {U T : Finset β} {K : ℕ} {score : β → ℝ}
    (hTU : T ⊆ U) (hTcard : T.card = min K U.card) :
    ∑ x ∈ T, score x ≤ ∑ x ∈ selectTopK U K score, score x := by
  set S : Finset β := selectTopK U K score
  have hScard : S.card = min K U.card := selectTopK_card U K score
  have hdiff_card : (T \ S).card = (S \ T).card := by
    have h1 : (T \ S).card + (T ∩ S).card = T.card := Finset.card_sdiff_add_card_inter T S
    have h2 : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm S T] at h2
    omega
  have hsplit_T : ∑ x ∈ T, score x = (∑ x ∈ T \ S, score x) + ∑ x ∈ T ∩ S, score x := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
  have hsplit_S : ∑ x ∈ S, score x = (∑ x ∈ S \ T, score x) + ∑ x ∈ T ∩ S, score x := by
    rw [Finset.inter_comm T S, ← Finset.sum_union (Finset.disjoint_sdiff_inter S T),
      Finset.sdiff_union_inter]
  rw [hsplit_T, hsplit_S]
  have hdiff_sum : ∑ x ∈ T \ S, score x ≤ ∑ x ∈ S \ T, score x := by
    by_cases hne : (S \ T).Nonempty
    · obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image (S \ T) score hne
      have hmS : m ∈ S := (Finset.mem_sdiff.mp hm_mem).1
      have hsum_le : ∑ y ∈ T \ S, score y ≤ (T \ S).card • score m := by
        refine Finset.sum_le_card_nsmul (T \ S) score (score m) fun y hy ↦ ?_
        have hyU : y ∈ U \ S :=
          Finset.mem_sdiff.mpr ⟨hTU (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩
        exact selectTopK_le_of_mem_of_notMem hmS hyU
      have hle_sum : (S \ T).card • score m ≤ ∑ x ∈ S \ T, score x :=
        Finset.card_nsmul_le_sum (S \ T) score (score m) hm_min
      rw [hdiff_card] at hsum_le
      exact hsum_le.trans hle_sum
    · have hST_empty : S \ T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hTS_empty : T \ S = ∅ :=
        Finset.card_eq_zero.mp (by rw [hdiff_card, hST_empty, card_empty])
      simp [hST_empty, hTS_empty]
  exact add_le_add_left hdiff_sum _

end PoolSelection

section ActiveLearningAlgorithm

variable {β : Type*} [DecidableEq β]

/-- One iteration of pool-based active learning (`Algorithm 1`, ,
lines 375–389): if `|D| ≥ K_tot`, keep `D`; otherwise query the top `K` candidates from
`D_pool \ D` maximizing the round-dependent acquisition score `acq D`. -/
def activeLearningStep (D_pool : Finset β) (K K_tot : ℕ) (acq : Finset β → β → ℝ)
    (D : Finset β) : Finset β :=
  if K_tot ≤ D.card then D else D ∪ selectTopK (D_pool \ D) K (acq D)

/-- Definitional unfolding of `activeLearningStep`. -/
theorem activeLearningStep_def (D_pool : Finset β) (K K_tot : ℕ) (acq : Finset β → β → ℝ)
    (D : Finset β) :
    activeLearningStep D_pool K K_tot acq D =
      if K_tot ≤ D.card then D else D ∪ selectTopK (D_pool \ D) K (acq D) := by
  unfold activeLearningStep; rfl

/-- Iterative active learning trajectory `n ↦ D^(n)_training` starting from `D₀`
(`Algorithm 1`, ). -/
def activeLearningRun (D_pool D₀ : Finset β) (K K_tot : ℕ) (acq : Finset β → β → ℝ) :
    ℕ → Finset β
  | 0 => D₀
  | n + 1 => activeLearningStep D_pool K K_tot acq (activeLearningRun D_pool D₀ K K_tot acq n)

/-- Initial labeled dataset `D^(0)_training = D₀`. -/
@[simp]
theorem activeLearningRun_zero (D_pool D₀ : Finset β) (K K_tot : ℕ) (acq : Finset β → β → ℝ) :
    activeLearningRun D_pool D₀ K K_tot acq 0 = D₀ := by
  unfold activeLearningRun; rfl

/-- Step recurrence `D^(n+1)_training = activeLearningStep ... D^(n)_training`. -/
@[simp]
theorem activeLearningRun_succ (D_pool D₀ : Finset β) (K K_tot : ℕ) (acq : Finset β → β → ℝ)
    (n : ℕ) :
    activeLearningRun D_pool D₀ K K_tot acq (n + 1) =
      activeLearningStep D_pool K K_tot acq (activeLearningRun D_pool D₀ K K_tot acq n) := by
  conv_lhs => unfold activeLearningRun

/-- Active learning loop instantiated with analytic `BALD` acquisition on estimated Dirichlet
parameters `est D x` (Section 6, line 367). -/
def analyticBaldActiveLearningRun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D_pool D₀ : Finset β) (K K_tot : ℕ) (est : Finset β → β → (ι → ℝ)) : ℕ → Finset β :=
  activeLearningRun D_pool D₀ K K_tot fun D x ↦ analyticBaldAcquisition (est D x)

/-- Definitional unfolding of `analyticBaldActiveLearningRun`. -/
theorem analyticBaldActiveLearningRun_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D_pool D₀ : Finset β) (K K_tot : ℕ) (est : Finset β → β → (ι → ℝ)) :
    analyticBaldActiveLearningRun D_pool D₀ K K_tot est =
      activeLearningRun D_pool D₀ K K_tot fun D x ↦ analyticBaldAcquisition (est D x) := by
  unfold analyticBaldActiveLearningRun; rfl

/-- Active learning loop instantiated with analytic `BABA` acquisition on estimated Dirichlet
parameters `est D x` (Section 6, line 367). -/
def analyticBabaActiveLearningRun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D_pool D₀ : Finset β) (K K_tot : ℕ) (est : Finset β → β → (ι → ℝ)) : ℕ → Finset β :=
  activeLearningRun D_pool D₀ K K_tot fun D x ↦ analyticBabaAcquisition (est D x)

/-- Definitional unfolding of `analyticBabaActiveLearningRun`. -/
theorem analyticBabaActiveLearningRun_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D_pool D₀ : Finset β) (K K_tot : ℕ) (est : Finset β → β → (ι → ℝ)) :
    analyticBabaActiveLearningRun D_pool D₀ K K_tot est =
      activeLearningRun D_pool D₀ K K_tot fun D x ↦ analyticBabaAcquisition (est D x) := by
  unfold analyticBabaActiveLearningRun; rfl

/-- **Pool invariance**: if `D₀ ⊆ D_pool`, every iterate `D^(n)_training` stays inside `D_pool`. -/
theorem activeLearningRun_subset_pool {D_pool D₀ : Finset β} {K K_tot : ℕ}
    {acq : Finset β → β → ℝ} (h₀ : D₀ ⊆ D_pool) (n : ℕ) :
    activeLearningRun D_pool D₀ K K_tot acq n ⊆ D_pool := by
  induction n with
  | zero =>
    rw [activeLearningRun_zero]
    exact h₀
  | succ n ih =>
    rw [activeLearningRun_succ, activeLearningStep_def]
    split_ifs
    · exact ih
    · exact Finset.union_subset ih
        ((selectTopK_subset (D_pool \ _) K _).trans Finset.sdiff_subset)

/-- Single-step inclusion `D^(n)_training ⊆ D^(n+1)_training`. -/
theorem activeLearningRun_subset_succ (D_pool D₀ : Finset β) (K K_tot : ℕ)
    (acq : Finset β → β → ℝ) (n : ℕ) :
    activeLearningRun D_pool D₀ K K_tot acq n ⊆
      activeLearningRun D_pool D₀ K K_tot acq (n + 1) := by
  rw [activeLearningRun_succ, activeLearningStep_def]
  split_ifs
  · exact Finset.Subset.rfl
  · exact Finset.subset_union_left

/-- **Monotonicity of labeled datasets**: `m ≤ n → D^(m)_training ⊆ D^(n)_training`. -/
theorem activeLearningRun_mono {D_pool D₀ : Finset β} {K K_tot : ℕ}
    {acq : Finset β → β → ℝ} {m n : ℕ} (hmn : m ≤ n) :
    activeLearningRun D_pool D₀ K K_tot acq m ⊆
      activeLearningRun D_pool D₀ K K_tot acq n := by
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (activeLearningRun_subset_succ D_pool D₀ K K_tot acq _)

/-- **Exact cardinality recurrence** at iteration `n` when `D₀ ⊆ D_pool`. -/
theorem activeLearningRun_card_step {D_pool D₀ : Finset β} {K K_tot : ℕ}
    {acq : Finset β → β → ℝ} (h₀ : D₀ ⊆ D_pool) (n : ℕ) :
    (activeLearningRun D_pool D₀ K K_tot acq (n + 1)).card =
      if K_tot ≤ (activeLearningRun D_pool D₀ K K_tot acq n).card then
        (activeLearningRun D_pool D₀ K K_tot acq n).card
      else
        (activeLearningRun D_pool D₀ K K_tot acq n).card +
          min K (D_pool.card - (activeLearningRun D_pool D₀ K K_tot acq n).card) := by
  set D : Finset β := activeLearningRun D_pool D₀ K K_tot acq n
  have hD_sub : D ⊆ D_pool := activeLearningRun_subset_pool h₀ n
  rw [activeLearningRun_succ, activeLearningStep_def]
  split_ifs with hbud
  · rfl
  · have hdisj : Disjoint D (selectTopK (D_pool \ D) K (acq D)) :=
      Finset.disjoint_left.mpr fun x hxD hxSel ↦
        (Finset.mem_sdiff.mp (selectTopK_subset (D_pool \ D) K (acq D) hxSel)).2 hxD
    rw [Finset.card_union_of_disjoint hdisj, selectTopK_card, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hD_sub]

/-- Lower bound on labeled dataset size after `n` rounds. -/
theorem activeLearningRun_card_ge {D_pool D₀ : Finset β} {K K_tot : ℕ}
    {acq : Finset β → β → ℝ} (h₀ : D₀ ⊆ D_pool) (n : ℕ) :
    min (min K_tot D_pool.card) (D₀.card + n * K) ≤
      (activeLearningRun D_pool D₀ K K_tot acq n).card := by
  induction n with
  | zero =>
    rw [activeLearningRun_zero, zero_mul, add_zero]
    exact min_le_right _ _
  | succ n ih =>
    set c : ℕ := (activeLearningRun D_pool D₀ K K_tot acq n).card
    have hc_le : c ≤ D_pool.card := Finset.card_le_card (activeLearningRun_subset_pool h₀ n)
    rw [activeLearningRun_card_step h₀ n]
    split_ifs with hbud
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans hbud)
    · have hmul : D₀.card + (n + 1) * K = (D₀.card + n * K) + K := by ring
      omega

/-- **Finite-round budget attainment (`Algorithm 1`)**: whenever `D₀ ⊆ D_pool` and `1 ≤ K`,
after `n = K_tot` rounds the labeled set reaches size at least `min K_tot D_pool.card`. -/
theorem activeLearningRun_reaches_budget {D_pool D₀ : Finset β} {K K_tot : ℕ}
    {acq : Finset β → β → ℝ} (h₀ : D₀ ⊆ D_pool) (hK : 1 ≤ K) :
    min K_tot D_pool.card ≤ (activeLearningRun D_pool D₀ K K_tot acq K_tot).card := by
  have hge := activeLearningRun_card_ge (K := K) (K_tot := K_tot) (acq := acq) h₀ K_tot
  have hprod : K_tot ≤ D₀.card + K_tot * K := by
    have hmul : K_tot * 1 ≤ K_tot * K := Nat.mul_le_mul_left K_tot hK
    omega
  omega

end ActiveLearningAlgorithm

section NonVacuousInstantiation

/-- **Concrete `Beta(1, 1)` evaluation of `MJEnt` and `BABA`**:
for uniform two-class Dirichlet parameters `a = ![1, 1]`, `BALD = log 2 - 1 / 2`,
`MJEnt = 1 / 2`, and `BABA = 2 * log 2 - 1 > 0`. -/
theorem analyticBabaAcquisition_beta_one_one :
    let a : Fin 2 → ℝ := ![1, 1]
    analyticBaldAcquisition a = Real.log 2 - 1 / 2 ∧
      dirichletMarginalizedJointEntropy a = 1 / 2 ∧
      analyticBabaAcquisition a = 2 * Real.log 2 - 1 ∧
      0 < analyticBabaAcquisition a := by
  intro a
  have ha : ∀ i : Fin 2, 0 < a i := fun i ↦ by fin_cases i <;> simp [a]
  have hdig2 : Real.digamma 3 = Real.digamma 2 + 1 / 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num]
    exact Real.digamma_apply_add_one fun m ↦ by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
  have hGamma3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, Real.Gamma_two]
    norm_num
  have hbald : analyticBaldAcquisition a = Real.log 2 - 1 / 2 := by
    rw [analyticBaldAcquisition_def, thm_main1_simplified ha, dirichletMutualInfoSimplified_def,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    rw [hdig2, one_div, Real.log_inv]
    ring
  have hmjent : dirichletMarginalizedJointEntropy a = 1 / 2 := by
    rw [dirichletMarginalizedJointEntropy_fin_two, betaDiffEntropy_def, beta,
      show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, Real.Gamma_one,
      show (2 : ℝ) + 1 = 3 by norm_num, hGamma3]
    norm_num
    rw [hdig2, one_div, Real.log_inv]
    ring
  have hbaba : analyticBabaAcquisition a = 2 * Real.log 2 - 1 := by
    rw [analyticBabaAcquisition_def, ← analyticBaldAcquisition_def, hbald, hmjent,
      babaAcquisition_of_nonneg (by norm_num)]
    ring
  have hlog2 : 1 / 2 < Real.log 2 := by
    have hexp : Real.exp (1 / 2) < 2 := by
      have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        exact h1
      nlinarith [Real.exp_pos (1 / 2)]
    rw [← Real.log_exp (1 / 2)]
    exact Real.log_lt_log (Real.exp_pos (1 / 2)) hexp
  exact ⟨hbald, hmjent, hbaba, by linarith⟩

end NonVacuousInstantiation

end Papers.arxiv_2201_09815
