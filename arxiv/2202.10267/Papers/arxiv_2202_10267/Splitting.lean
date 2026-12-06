module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Rey, "Greedy approximation
   algorithms for sparse collections", arXiv:2202.10267, https://arxiv.org/abs/2202.10267, DOI:
   https://doi.org/10.5565/publmat6812411. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10267.MaximalAlgo
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Splitting Sparse Collections under Maximal Operator Bounds

This module formalizes Section 4 splitting results and Theorem A from Guillermo Rey, *Greedy
approximation algorithms for sparse
collections* (`arXiv:2202.10267`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2202_10267.IsGreedyBucketList`, `Papers.arxiv_2202_10267.IsP1List`,
  `Papers.arxiv_2202_10267.IsP1Seq`: greedy bucket condition Eq. `(4.2)` and the
  `(P_1)` decomposition condition (Remark 4.2).
* `Papers.arxiv_2202_10267.split_theorem_finset_buckets`,
  `Papers.arxiv_2202_10267.split_theorem_finset`,
  `Papers.arxiv_2202_10267.p1_decomposition_finset`,
  `Papers.arxiv_2202_10267.split_theorem_intro_finset`: finite collection splitting, `(P_1)`
  decomposition, and finite Theorem A.
* `Papers.arxiv_2202_10267.hasMaximalRWT_maximalRWTConst`: attainment of the optimal restricted
  weak-type constant `maximalRWTConst` for countable collections.
* `Papers.arxiv_2202_10267.split_theorem`, `Papers.arxiv_2202_10267.split_theorem_optimal`,
  `Papers.arxiv_2202_10267.split_theorem_set`,
  `Papers.arxiv_2202_10267.split_theorem_intro`: countable splitting theorem and Theorem A via
  ultrafilter compactness and Radon–Nikodym derivatives.

## Source correspondence

Corresponds to `snippet.tex` (`arXiv:2202.10267`), Theorem A (`snippet.tex:283-290`),
Theorem 4.1 (`snippet.tex:651-665`), and Remark 4.2 (`snippet.tex:725-733`).

## Formalization Notes

* The finite-collection induction in the proof of Theorem 4.1 is extended to arbitrary countable
  collections via an ultrafilter limit on exhausting finite subcollections and Radon–Nikodym
  differentiation.
* The countable splitting theorems (`split_theorem`, `split_theorem_optimal`, `split_theorem_set`,
  `split_theorem_intro`) require `hcar : carlesonConst μ R ≠ ⊤`, which is necessary because a
  finite union of `γ`-sparse (`γ > 0`) subcollections automatically has finite Carleson constant.
* `p1_decomposition_finset` (Remark 4.2) is stated for finite collections `s : Finset ι` under
  `(2⁻¹ : ℝ≥0∞) < 1 - η` (required to apply Theorem 4.1 at `γ = 1/2` when Eq. `(1.4)` holds at
  a single threshold `η`; infinite nested families such as `[0, 2^{-n})` also require finite
  collections for `ℕ`-indexed `(P₁)` list ordering).
-/

public noncomputable section

namespace Papers.arxiv_2202_10267

open Filter MeasureTheory Set
open scoped ENNReal Topology

section GreedyBucketAndP1

variable {α ι : Type*} [MeasurableSpace α]

/-- A duplicate-free list `L` satisfies the greedy bucket condition Eq. `(4.2)` with
parameter `γ` if each element `L[k]` intersects the union of its predecessors in measure at most
`(1 - γ) * μ (R (L[k]))`. -/
def IsGreedyBucketList (μ : Measure α) (R : ι → Set α) (γ : ℝ≥0∞) (L : List ι) : Prop :=
  L.Nodup ∧ ∀ k (hk : k < L.length),
    μ (R (L[k]) ∩ ⋃ j : Fin k, R (L[j.1]'(j.2.trans hk))) ≤ (1 - γ) * μ (R (L[k]))

theorem isGreedyBucketList_iff (μ : Measure α) (R : ι → Set α) (γ : ℝ≥0∞) (L : List ι) :
    IsGreedyBucketList μ R γ L ↔
      L.Nodup ∧ ∀ k (hk : k < L.length),
        μ (R (L[k]) ∩ ⋃ j : Fin k, R (L[j.1]'(j.2.trans hk))) ≤ (1 - γ) * μ (R (L[k])) :=
  Iff.rfl

private lemma isGreedyBucketList_nil (μ : Measure α) (R : ι → Set α) (γ : ℝ≥0∞) :
    IsGreedyBucketList μ R γ [] :=
  ⟨List.nodup_nil, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩

omit [MeasurableSpace α] in
private lemma iUnion_fin_length_eq_shadow (R : ι → Set α) (L : List ι) :
    (⋃ j : Fin L.length, R (L[j.1])) = shadow R {i | i ∈ L} := by
  ext x; simp only [mem_iUnion, mem_shadow, mem_ofPred_eq]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨L[j.1], List.getElem_mem j.2, hj⟩, fun ⟨_, hi, hxi⟩ ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hi
  exact ⟨⟨k, hk⟩, hxi⟩

private lemma isGreedyBucketList_append_singleton {μ : Measure α} {R : ι → Set α} {γ : ℝ≥0∞}
    {L : List ι} {r : ι} (hL : IsGreedyBucketList μ R γ L) (hr : r ∉ L)
    (hcond : μ (R r ∩ shadow R {i | i ∈ L}) ≤ (1 - γ) * μ (R r)) :
    IsGreedyBucketList μ R γ (L ++ [r]) := by
  refine ⟨List.nodup_append.2 ⟨hL.1, List.nodup_singleton r, fun a ha b hb ↦ ?_⟩, fun k hk ↦ ?_⟩
  · rw [List.mem_singleton] at hb; rintro rfl; rw [hb] at ha; exact hr ha
  · have hk_len : k < L.length + 1 := by simpa using hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk_len with hk' | hkeq
    · have hget_k : (L ++ [r])[k] = L[k] := List.getElem_append_left hk'
      have hget_j : ∀ j : Fin k, (L ++ [r])[j.1]'(j.2.trans hk) = L[j.1]'(j.2.trans hk') :=
        fun j ↦ List.getElem_append_left (j.2.trans hk')
      simp_rw [hget_k, hget_j]; exact hL.2 k hk'
    · subst hkeq
      have hget_last : (L ++ [r])[L.length] = r := by simp
      have hget_j : ∀ j : Fin L.length, (L ++ [r])[j.1]'(j.2.trans hk) = L[j.1] :=
        fun j ↦ List.getElem_append_left j.2
      simp_rw [hget_last, hget_j, iUnion_fin_length_eq_shadow]; exact hcond

theorem IsGreedyBucketList.isSparseFinset [DecidableEq ι] {μ : Measure α} {R : ι → Set α}
    {γ : ℝ≥0∞} {L : List ι} (hL : IsGreedyBucketList μ R γ L)
    (hR : ∀ i ∈ L, MeasurableSet (R i)) (hfin : ∀ i ∈ L, μ (R i) ≠ ⊤) (hγ : γ ≤ 1) :
    IsSparseFinset μ R L.toFinset γ := by
  let E : ι → Set α := fun i ↦ if hi : i ∈ L then
    R i \ ⋃ j : Fin (L.idxOf i), R (L[j.1]'(j.2.trans (List.idxOf_lt_length_iff.2 hi))) else ∅
  refine isSparseFinset_of_exists_disjoint E ?_ ?_ ?_ ?_
  · intro i hi; rw [List.mem_toFinset] at hi; simp only [E, hi, ↓reduceDIte]
    exact (hR i hi).diff (MeasurableSet.iUnion fun j ↦
      hR _ (List.getElem_mem (j.2.trans (List.idxOf_lt_length_iff.2 hi))))
  · intro i hi; rw [List.mem_toFinset] at hi; simp only [E, hi, ↓reduceDIte]
    exact Set.sdiff_subset
  · intro i₁ hi₁ i₂ hi₂ hne
    rw [Finset.mem_coe, List.mem_toFinset] at hi₁ hi₂
    have hk₁ : L.idxOf i₁ < L.length := List.idxOf_lt_length_iff.2 hi₁
    have hk₂ : L.idxOf i₂ < L.length := List.idxOf_lt_length_iff.2 hi₂
    have hidx_ne : L.idxOf i₁ ≠ L.idxOf i₂ := fun heq ↦
      hne (by rw [← List.getElem_idxOf hk₁, ← List.getElem_idxOf hk₂]; congr 1)
    rcases lt_or_gt_of_ne hidx_ne with hlt | hlt
    · refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
      simp only [E, hi₁, hi₂, ↓reduceDIte] at hx₁ hx₂
      exact hx₂.2 (mem_iUnion.2 ⟨⟨L.idxOf i₁, hlt⟩,
        by simpa [List.getElem_idxOf hk₁] using hx₁.1⟩)
    · refine Set.disjoint_right.2 fun x hx₂ hx₁ ↦ ?_
      simp only [E, hi₁, hi₂, ↓reduceDIte] at hx₁ hx₂
      exact hx₁.2 (mem_iUnion.2 ⟨⟨L.idxOf i₂, hlt⟩,
        by simpa [List.getElem_idxOf hk₂] using hx₂.1⟩)
  · intro i hi; rw [List.mem_toFinset] at hi
    set k := L.idxOf i; have hk : k < L.length := List.idxOf_lt_length_iff.2 hi
    let U : Set α := ⋃ j : Fin k, R (L[j.1]'(j.2.trans hk))
    have hU_meas : MeasurableSet U :=
      MeasurableSet.iUnion fun j ↦ hR _ (List.getElem_mem (j.2.trans hk))
    have hadd : μ (E i) + μ (R i ∩ U) = μ (R i) := by
      simp only [E, hi, ↓reduceDIte, U, k]; exact measure_sdiff_add_inter (R i) hU_meas
    have hle_inter : μ (R i ∩ U) ≤ (1 - γ) * μ (R i) := by
      have hki : L[k] = i := List.getElem_idxOf hk
      simpa only [U, hki] using hL.2 k hk
    have htop : (1 - γ) * μ (R i) ≠ ⊤ :=
      ENNReal.mul_ne_top (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne (hfin i hi)
    refine (ENNReal.add_le_add_iff_right htop).1 ?_
    calc γ * μ (R i) + (1 - γ) * μ (R i) = μ (R i) := by
          rw [← add_mul, add_tsub_cancel_of_le hγ, one_mul]
      _ = μ (E i) + μ (R i ∩ U) := hadd.symm
      _ ≤ μ (E i) + (1 - γ) * μ (R i) := add_le_add le_rfl hle_inter

/-- A duplicate-free list `L` has the `(P_1)` property (Remark 4.2, `snippet.tex:725-733`) if each
`R (L[k])` retains at least half its measure outside the union of earlier sets `R (L[j])`
(`j < k`). -/
def IsP1List (μ : Measure α) (R : ι → Set α) (L : List ι) : Prop :=
  L.Nodup ∧ ∀ k (hk : k < L.length),
    (1 / 2 : ℝ≥0∞) * μ (R (L[k])) ≤ μ (R (L[k]) \ ⋃ j : Fin k, R (L[j.1]'(j.2.trans hk)))

theorem isP1List_iff (μ : Measure α) (R : ι → Set α) (L : List ι) :
    IsP1List μ R L ↔
      L.Nodup ∧ ∀ k (hk : k < L.length),
        (1 / 2 : ℝ≥0∞) * μ (R (L[k])) ≤
          μ (R (L[k]) \ ⋃ j : Fin k, R (L[j.1]'(j.2.trans hk))) :=
  Iff.rfl

theorem IsGreedyBucketList.isP1List {μ : Measure α} {R : ι → Set α} {L : List ι}
    (hL : IsGreedyBucketList μ R 2⁻¹ L) (hR : ∀ i ∈ L, MeasurableSet (R i))
    (hfin : ∀ i ∈ L, μ (R i) ≠ ⊤) : IsP1List μ R L := by
  refine ⟨hL.1, fun k hk ↦ ?_⟩
  let U : Set α := ⋃ j : Fin k, R (L[j.1]'(j.2.trans hk))
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun j ↦ hR _ (List.getElem_mem (j.2.trans hk))
  have hinv_top : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by norm_num)
  have h1sub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
    ENNReal.sub_eq_of_eq_add hinv_top ENNReal.inv_two_add_inv_two.symm
  have hle_inter : μ (R (L[k]) ∩ U) ≤ 2⁻¹ * μ (R (L[k])) := by
    simpa only [U, h1sub] using hL.2 k hk
  have htop : (2⁻¹ : ℝ≥0∞) * μ (R (L[k])) ≠ ⊤ :=
    ENNReal.mul_ne_top hinv_top (hfin _ (List.getElem_mem hk))
  refine (ENNReal.add_le_add_iff_right htop).1 ?_
  calc (1 / 2 : ℝ≥0∞) * μ (R (L[k])) + 2⁻¹ * μ (R (L[k])) = μ (R (L[k])) := by
        rw [one_div, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    _ = μ (R (L[k]) \ U) + μ (R (L[k]) ∩ U) := (measure_sdiff_add_inter (R (L[k])) hU_meas).symm
    _ ≤ μ (R (L[k]) \ U) + 2⁻¹ * μ (R (L[k])) := add_le_add le_rfl hle_inter

/-- An infinite sequence `f : ℕ → ι` is of type `(P_1)` (Remark 4.2, `snippet.tex:725-733`) if
`μ (R (f k) \ ⋃ j < k, R (f j)) ≥ (1 / 2) * μ (R (f k))` for every `k : ℕ`. -/
def IsP1Seq (μ : Measure α) (R : ι → Set α) (f : ℕ → ι) : Prop :=
  ∀ k : ℕ, (1 / 2 : ℝ≥0∞) * μ (R (f k)) ≤ μ (R (f k) \ ⋃ j ∈ Finset.range k, R (f j))

theorem isP1Seq_iff (μ : Measure α) (R : ι → Set α) (f : ℕ → ι) :
    IsP1Seq μ R f ↔
      ∀ k : ℕ, (1 / 2 : ℝ≥0∞) * μ (R (f k)) ≤ μ (R (f k) \ ⋃ j ∈ Finset.range k, R (f j)) :=
  Iff.rfl

theorem IsP1Seq.injective_of_pos {μ : Measure α} {R : ι → Set α} {f : ℕ → ι}
    (hf : IsP1Seq μ R f) (hpos : ∀ k, 0 < μ (R (f k))) : Function.Injective f := by
  have hnot_lt : ∀ {a b : ℕ}, a < b → f a = f b → False := fun {a b} hab hfab ↦ by
    have hsub : R (f b) ⊆ ⋃ m ∈ Finset.range b, R (f m) :=
      hfab ▸ Set.subset_biUnion_of_mem (u := fun m ↦ R (f m)) (Finset.mem_range.2 hab)
    have hle := hf b
    rw [Set.sdiff_eq_empty.2 hsub, measure_empty, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.elim (fun h ↦ absurd h (by norm_num)) (fun h ↦ absurd h (hpos b).ne')
  intro j k hjk
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact False.elim (hnot_lt hlt hjk)
  · rfl
  · exact False.elim (hnot_lt hgt hjk.symm)

theorem IsP1Seq.isP1List_ofFn {μ : Measure α} {R : ι → Set α} {f : ℕ → ι}
    (hf : IsP1Seq μ R f) (hinj : Function.Injective f) (m : ℕ) :
    IsP1List μ R (List.ofFn fun j : Fin m ↦ f j.1) := by
  refine ⟨List.nodup_ofFn.2 fun a b hab ↦ Fin.ext (hinj hab), fun k hk ↦ ?_⟩
  rw [List.length_ofFn] at hk
  have hget_k : (List.ofFn fun j : Fin m ↦ f j.1)[k]'(by simpa using hk) = f k := by simp
  have hu : (⋃ j : Fin k, R ((List.ofFn fun j : Fin m ↦ f j.1)[j.1]'(by
      rw [List.length_ofFn]; exact j.2.trans hk))) = ⋃ j ∈ Finset.range k, R (f j) := by
    ext x; simp only [mem_iUnion, Finset.mem_range, List.getElem_ofFn, exists_prop]
    exact ⟨fun ⟨j, hx⟩ ↦ ⟨j.1, j.2, hx⟩, fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩⟩
  rw [hget_k, hu]; exact hf k

end GreedyBucketAndP1

section FiniteSplitting

variable {α ι : Type*} [MeasurableSpace α]

private lemma lt_one_of_pos_lt_one_sub {η γ : ℝ≥0∞} (hγ0 : 0 < γ) (hγ : γ < 1 - η) : η < 1 := by
  by_contra! hge; rw [tsub_eq_zero_of_le hge] at hγ; exact not_lt_zero (hγ0.trans hγ)

private lemma sum_lt_sum_nonempty_ennreal {β : Type*} {s : Finset β} (hs : s.Nonempty)
    {f g : β → ℝ≥0∞} (hfg : ∀ b ∈ s, f b < g b) : ∑ b ∈ s, f b < ∑ b ∈ s, g b := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hfg a (Finset.mem_singleton_self a)
  | cons a t _ _ ih =>
    simp only [Finset.sum_cons]
    exact ENNReal.add_lt_add (hfg a (Finset.mem_cons_self a t))
      (ih fun b hb ↦ hfg b (Finset.mem_cons_of_mem hb))

private lemma measure_sep_gt_le_of_le {μ : Measure α} {A : Set α} (hA : MeasurableSet A)
    {f : α → ℝ≥0∞} (hf : Measurable f) {c η : ℝ≥0∞} (hη1 : η < 1) (hfin : μ A ≠ ⊤)
    (hle : (1 - η) * μ A ≤ μ {x ∈ A | f x ≤ c}) : μ {x ∈ A | c < f x} ≤ η * μ A := by
  have hdisj : Disjoint {x ∈ A | f x ≤ c} {x ∈ A | c < f x} :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2.not_ge h1.2
  have hunion : {x ∈ A | f x ≤ c} ∪ {x ∈ A | c < f x} = A := by
    ext x; simp only [mem_union, mem_sep_iff]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ (le_or_gt (f x) c).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)⟩
  have hadd : μ {x ∈ A | f x ≤ c} + μ {x ∈ A | c < f x} = μ A := by
    rw [← measure_union hdisj (hA.inter (measurableSet_lt measurable_const hf)), hunion]
  have htop : (1 - η) * μ A ≠ ⊤ :=
    ENNReal.mul_ne_top (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne hfin
  refine (ENNReal.add_le_add_iff_left htop).1 ?_
  calc (1 - η) * μ A + μ {x ∈ A | c < f x}
      ≤ μ {x ∈ A | f x ≤ c} + μ {x ∈ A | c < f x} := add_le_add hle le_rfl
    _ = μ A := hadd
    _ = (1 - η) * μ A + η * μ A := by rw [← add_mul, tsub_add_cancel_of_le hη1.le, one_mul]

private lemma half_one_sub_params {η : ℝ≥0∞} (hη1 : η < 1) :
    let γ := (1 - η) / 2
    0 < γ ∧ γ < 1 - η ∧ γ ≠ ⊤ ∧ (∀ M, 2 * M * (1 - η) / (1 - η - γ) = 4 * M) ∧
      γ⁻¹ = 2 * (1 - η)⁻¹ := by
  have h1η_pos : 0 < 1 - η := tsub_pos_of_lt hη1
  have h1η_top : 1 - η ≠ ⊤ := (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
  set γ : ℝ≥0∞ := (1 - η) / 2
  have hγ0 : 0 < γ := ENNReal.div_pos h1η_pos.ne' (by norm_num)
  have hγ_lt : γ < 1 - η := by
    dsimp only [γ]; rw [div_eq_mul_inv]
    exact (ENNReal.mul_lt_mul_right h1η_pos.ne' h1η_top (by norm_num)).trans_eq (mul_one _)
  have hγ_top : γ ≠ ⊤ := ENNReal.div_ne_top h1η_top (by norm_num)
  have hsub_eq : 1 - η - γ = (1 - η) / 2 := ENNReal.sub_eq_of_eq_add hγ_top <| by
    dsimp only [γ]; rw [← two_mul, div_eq_mul_inv, mul_comm 2, mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have hinv_half : ((1 - η) / 2)⁻¹ = 2 * (1 - η)⁻¹ := by
    rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl h1η_pos.ne') (Or.inl h1η_top), inv_inv, mul_comm]
  refine ⟨hγ0, hγ_lt, hγ_top, fun M ↦ ?_, hinv_half⟩
  rw [hsub_eq, div_eq_mul_inv, hinv_half]
  calc 2 * M * (1 - η) * (2 * (1 - η)⁻¹) = 4 * M * ((1 - η) * (1 - η)⁻¹) := by ring
    _ = 4 * M := by rw [ENNReal.mul_inv_cancel h1η_pos.ne' h1η_top, mul_one]

private lemma split_finset_buckets_of_bound {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {η M γ : ℝ≥0∞} (hR : ∀ i ∈ s, MeasurableSet (R i)) (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤)
    (hM : M ≠ ⊤) (hrwt : HasMaximalRWTFinset μ R s η M) (hγ0 : 0 < γ) (hγ : γ < 1 - η)
    {N : ℕ} (hN1 : 1 ≤ N)
    (hN_bound : 2 * M * carlesonConstFinset μ R s * (1 - η) ≤ (N : ℝ≥0∞) * (1 - η - γ)) :
    ∃ B : Fin N → List ι,
      (∀ b, (∀ i ∈ B b, i ∈ s) ∧ IsGreedyBucketList μ R γ (B b)) ∧
      (∀ i ∈ s, ∃! b : Fin N, i ∈ B b) := by
  classical
  have hη1 : η < 1 := lt_one_of_pos_lt_one_sub hγ0 hγ
  have h1η_pos : 0 < 1 - η := tsub_pos_of_lt hη1
  have h1η_top : 1 - η ≠ ⊤ := (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
  have hγ_le1 : γ ≤ 1 := hγ.le.trans tsub_le_self
  obtain ⟨order, tail, hnodup, hmem_ord, htail_eq, hkey⟩ :=
    exists_order_carleson hη1 hM hR hfin hrwt
  set rev := order.reverse
  have hrev_nodup : rev.Nodup := List.nodup_reverse.2 hnodup
  have hmem_rev : ∀ i, i ∈ rev ↔ i ∈ s := fun i ↦ by
    simp only [rev, List.mem_reverse, hmem_ord]
  have hprefix : ∀ p : List ι, (∃ q : List ι, rev = p ++ q) →
      ∃ B : Fin N → List ι,
        (∀ b, (∀ i ∈ B b, i ∈ p) ∧ IsGreedyBucketList μ R γ (B b)) ∧
        (∀ i ∈ p, ∃! b : Fin N, i ∈ B b) := by
    intro p
    induction p using List.reverseRecOn with
    | nil => exact fun _ ↦
        ⟨fun _ ↦ [], fun _ ↦ ⟨fun _ h ↦ by simp at h, isGreedyBucketList_nil μ R γ⟩,
          fun _ h ↦ by simp at h⟩
    | append_singleton p₀ r ih =>
      rintro ⟨q, hrev⟩
      have hrev' : rev = p₀ ++ r :: q := by simpa [List.append_assoc] using hrev
      obtain ⟨B, hB_info, hB_uniq⟩ := ih ⟨r :: q, hrev'⟩
      have hp₀_sub : ∀ i ∈ p₀, i ∈ s := fun i hi ↦
        (hmem_rev i).1 (hrev' ▸ List.mem_append.2 (Or.inl hi))
      have hr_s : r ∈ s := (hmem_rev r).1 (hrev' ▸ List.mem_append.2 (Or.inr List.mem_cons_self))
      have hr_not_p₀ : r ∉ p₀ := fun hrp ↦
        (List.nodup_append.1 (hrev' ▸ hrev_nodup)).2.2 r hrp r List.mem_cons_self rfl
      have horder_eq : order = q.reverse ++ r :: p₀.reverse := by
        simpa [rev, List.reverse_append, List.reverse_cons, List.append_assoc] using
          congrArg List.reverse hrev'
      have htail_mem : ∀ j, j ∈ tail r ↔ j = r ∨ j ∈ p₀ := fun j ↦ by
        rw [htail_eq r hr_s q.reverse p₀.reverse horder_eq j, List.mem_cons, List.mem_reverse]
      have htail_sub : tail r ⊆ s :=
        fun j hj ↦ ((htail_mem j).1 hj).elim (fun h ↦ h ▸ hr_s) (hp₀_sub j)
      have hB_s : ∀ b, ∀ i ∈ B b, i ∈ s := fun b i hi ↦ hp₀_sub i ((hB_info b).1 i hi)
      have hstep_choice :
          ∃ b₀ : Fin N, μ (R r ∩ shadow R {i | i ∈ B b₀}) ≤ (1 - γ) * μ (R r) := by
        by_contra! hfail
        set A : Fin N → Set α := fun b ↦ R r ∩ shadow R {i | i ∈ B b}
        set Ac : Fin N → Set α := fun b ↦ R r \ A b
        have hA_meas : ∀ b, MeasurableSet (A b) := fun b ↦ by
          refine (hR r hr_s).inter ?_
          rw [show shadow R {i | i ∈ B b} = shadow R ((B b).toFinset : Set ι) by ext; simp]
          exact measurableSet_shadow_finset _ fun i hi ↦ hR i (hB_s b i (List.mem_toFinset.1 hi))
        have hAc_meas : ∀ b, MeasurableSet (Ac b) := fun b ↦ (hR r hr_s).diff (hA_meas b)
        have hAc_lt : ∀ b, μ (Ac b) < γ * μ (R r) := fun b ↦ by
          have hadd : μ (A b) + μ (Ac b) = μ (R r) := by
            rw [← measure_union disjoint_sdiff_self_right (hAc_meas b),
              Set.union_sdiff_cancel Set.inter_subset_left]
          have hsplit : (1 - γ) * μ (R r) + γ * μ (R r) = μ (R r) := by
            rw [← add_mul, tsub_add_cancel_of_le hγ_le1, one_mul]
          have hγμ_top : γ * μ (R r) ≠ ⊤ :=
            ENNReal.mul_ne_top (hγ_le1.trans_lt ENNReal.one_lt_top).ne (hfin r hr_s)
          by_contra! hge
          have hlt := ENNReal.add_lt_add_of_lt_of_le hγμ_top (hfail b) hge
          rw [hsplit, hadd] at hlt; exact lt_irrefl _ hlt
        set β : ℝ≥0∞ := γ / (1 - η)
        have hβ_lt1 : β < 1 := by
          rw [ENNReal.div_lt_iff (Or.inl h1η_pos.ne') (Or.inl h1η_top), one_mul]; exact hγ
        have hβ_top : β ≠ ⊤ := (hβ_lt1.trans ENNReal.one_lt_top).ne
        have hβ_mul : β * (1 - η) = γ := ENNReal.div_mul_cancel h1η_pos.ne' h1η_top
        have h1β_eq : 1 - β = (1 - η - γ) / (1 - η) := by
          apply ENNReal.sub_eq_of_eq_add hβ_top
          rw [← ENNReal.add_div, tsub_add_cancel_of_le hγ.le,
            ENNReal.div_self h1η_pos.ne' h1η_top]
        let countA : α → ℝ≥0∞ := fun x ↦ ∑ b : Fin N, (A b).indicator (1 : α → ℝ≥0∞) x
        let countAc : α → ℝ≥0∞ := fun x ↦ ∑ b : Fin N, (Ac b).indicator (1 : α → ℝ≥0∞) x
        have hcount_add : ∀ x ∈ R r, countA x + countAc x = (N : ℝ≥0∞) := fun x hxr ↦ by
          dsimp only [countA, countAc]; rw [← Finset.sum_add_distrib]
          calc ∑ b : Fin N, ((A b).indicator 1 x + (Ac b).indicator 1 x)
              = ∑ _b : Fin N, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun b _ ↦ by
                by_cases hxb : x ∈ A b
                · simp [indicator_of_mem hxb, indicator_of_notMem (fun h : x ∈ Ac b ↦ h.2 hxb)]
                · have hxac : x ∈ Ac b := ⟨hxr, hxb⟩
                  simp [indicator_of_notMem hxb, indicator_of_mem hxac]
            _ = (N : ℝ≥0∞) := by simp
        let U : Set α := {x ∈ R r | (1 - β) * (N : ℝ≥0∞) ≤ countA x}
        let V : Set α := R r \ U
        have hcountA_meas : Measurable countA :=
          Finset.measurable_sum Finset.univ fun b _ ↦ measurable_const.indicator (hA_meas b)
        have hcountAc_meas : Measurable countAc :=
          Finset.measurable_sum Finset.univ fun b _ ↦ measurable_const.indicator (hAc_meas b)
        have hU_meas : MeasurableSet U :=
          (hR r hr_s).inter (measurableSet_le measurable_const hcountA_meas)
        have hV_sub : V ⊆ {x | β * (N : ℝ≥0∞) ≤ countAc x} := by
          intro x hxV
          have hltA : countA x < (1 - β) * (N : ℝ≥0∞) := by
            by_contra! hge; exact hxV.2 ⟨hxV.1, hge⟩
          have hsplitN : (1 - β) * (N : ℝ≥0∞) + β * (N : ℝ≥0∞) = (N : ℝ≥0∞) := by
            rw [← add_mul, tsub_add_cancel_of_le hβ_lt1.le, one_mul]
          by_contra hnot
          have hltAc : countAc x < β * (N : ℝ≥0∞) := lt_of_not_ge (by simpa using hnot)
          have hlt := ENNReal.add_lt_add hltA hltAc
          rw [hcount_add x hxV.1, hsplitN] at hlt; exact lt_irrefl _ hlt
        have hlint_Ac : ∫⁻ x, countAc x ∂μ = ∑ b : Fin N, μ (Ac b) := by
          dsimp only [countAc]
          rw [lintegral_finsetSum (f := fun b ↦ (Ac b).indicator (1 : α → ℝ≥0∞))
            Finset.univ fun b _ ↦ measurable_const.indicator (hAc_meas b)]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [lintegral_indicator (hAc_meas b)]; simp
        have hV_bound : β * (N : ℝ≥0∞) * μ V < β * (N : ℝ≥0∞) * ((1 - η) * μ (R r)) := by
          have : Nonempty (Fin N) := ⟨⟨0, hN1⟩⟩
          calc β * (N : ℝ≥0∞) * μ V
              ≤ β * (N : ℝ≥0∞) * μ {x | β * (N : ℝ≥0∞) ≤ countAc x} :=
                mul_le_mul_right (measure_mono hV_sub) _
            _ ≤ ∫⁻ x, countAc x ∂μ := mul_meas_ge_le_lintegral₀ hcountAc_meas.aemeasurable _
            _ = ∑ b : Fin N, μ (Ac b) := hlint_Ac
            _ < ∑ _b : Fin N, γ * μ (R r) :=
                sum_lt_sum_nonempty_ennreal Finset.univ_nonempty fun b _ ↦ hAc_lt b
            _ = (N : ℝ≥0∞) * γ * μ (R r) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
            _ = β * (N : ℝ≥0∞) * ((1 - η) * μ (R r)) := by rw [← hβ_mul]; ring
        have hV_lt : μ V < (1 - η) * μ (R r) := by
          by_contra! hle; exact hV_bound.not_ge (mul_le_mul_right hle (β * (N : ℝ≥0∞)))
        have hU_gt : η * μ (R r) < μ U := by
          have hadd : μ U + μ V = μ (R r) := by
            rw [← measure_union disjoint_sdiff_self_right ((hR r hr_s).diff hU_meas),
              Set.union_sdiff_cancel (Set.sep_subset _ _)]
          have hsplit : η * μ (R r) + (1 - η) * μ (R r) = μ (R r) := by
            rw [← add_mul, add_tsub_cancel_of_le hη1.le, one_mul]
          have hU_top : μ U ≠ ⊤ :=
            (lt_of_le_of_lt (measure_mono (Set.sep_subset _ _)) (hfin r hr_s).lt_top).ne
          by_contra! hleU
          have hlt := ENNReal.add_lt_add_of_le_of_lt hU_top hleU hV_lt
          rw [hadd, hsplit] at hlt; exact lt_irrefl _ hlt
        have hU_sub :
            U ⊆ {x ∈ R r | 2 * M * carlesonConstFinset μ R s < height R (tail r) x} := by
          intro x hxU; refine ⟨hxU.1, ?_⟩
          let Sx : Finset (Fin N) := Finset.univ.filter fun b ↦ x ∈ A b
          have hcountA_eq : countA x = (Sx.card : ℝ≥0∞) := by
            have h1 : ∀ b : Fin N,
                (A b).indicator (1 : α → ℝ≥0∞) x = if x ∈ A b then 1 else 0 :=
              fun b ↦ by by_cases hx : x ∈ A b <;> simp [hx]
            simp only [countA, h1, Finset.sum_boole, Sx]
          have hSx_ge : 2 * M * carlesonConstFinset μ R s ≤ (Sx.card : ℝ≥0∞) := calc
            2 * M * carlesonConstFinset μ R s
                = (2 * M * carlesonConstFinset μ R s * (1 - η)) / (1 - η) := by
                  rw [ENNReal.mul_div_cancel_right h1η_pos.ne' h1η_top]
            _ ≤ ((N : ℝ≥0∞) * (1 - η - γ)) / (1 - η) := ENNReal.div_le_div_right hN_bound _
            _ = (1 - β) * (N : ℝ≥0∞) := by
                rw [mul_comm (N : ℝ≥0∞), ENNReal.mul_div_right_comm, h1β_eq]
            _ ≤ countA x := hxU.2
            _ = (Sx.card : ℝ≥0∞) := hcountA_eq
          have hpick : ∀ b ∈ Sx, ∃ j ∈ B b, x ∈ R j := fun b hb ↦ by
            simpa [A, mem_shadow] using (Finset.mem_filter.1 hb).2.2
          let pick : Fin N → ι := fun b ↦ if hb : b ∈ Sx then (hpick b hb).choose else r
          have hpick_mem : ∀ b ∈ Sx, pick b ∈ B b := fun b hb ↦ by
            simp only [pick, hb, ↓reduceDIte]; exact (hpick b hb).choose_spec.1
          have hpick_R : ∀ b ∈ Sx, x ∈ R (pick b) := fun b hb ↦ by
            simp only [pick, hb, ↓reduceDIte]; exact (hpick b hb).choose_spec.2
          have hpick_inj : Set.InjOn pick Sx := fun b₁ hb₁ b₂ hb₂ heq ↦
            (hB_uniq _ ((hB_info b₁).1 _ (hpick_mem b₁ hb₁))).unique
              (hpick_mem b₁ hb₁) (heq ▸ hpick_mem b₂ hb₂)
          let Tx : Finset ι := insert r (Sx.image pick)
          have hr_not_img : r ∉ Sx.image pick := by
            rw [Finset.mem_image]; rintro ⟨b, hb, hbr⟩
            exact hr_not_p₀ (hbr ▸ (hB_info b).1 _ (hpick_mem b hb))
          have hTx_sub : Tx ⊆ tail r := fun j hj ↦ by
            rw [htail_mem]; rcases Finset.mem_insert.1 hj with rfl | hj_img
            · exact Or.inl rfl
            · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj_img
              exact Or.inr ((hB_info b).1 _ (hpick_mem b hb))
          have hTx_R : ∀ j ∈ Tx, x ∈ R j := fun j hj ↦ by
            rcases Finset.mem_insert.1 hj with rfl | hj_img
            · exact hxU.1
            · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj_img; exact hpick_R b hb
          have hht_ge : (Sx.card : ℝ≥0∞) + 1 ≤ height R (tail r) x := calc
            (Sx.card : ℝ≥0∞) + 1 = ((Sx.image pick).card : ℝ≥0∞) + 1 := by
                rw [Finset.card_image_of_injOn hpick_inj]
            _ = (Tx.card : ℝ≥0∞) := by
                rw [Finset.card_insert_of_notMem hr_not_img, Nat.cast_add, Nat.cast_one]
            _ = ∑ _j ∈ Tx, (1 : ℝ≥0∞) := by simp
            _ = ∑ j ∈ Tx, (R j).indicator (1 : α → ℝ≥0∞) x :=
                Finset.sum_congr rfl fun j hj ↦
                  (indicator_of_mem (hTx_R j hj) (1 : α → ℝ≥0∞)).symm
            _ ≤ ∑ j ∈ tail r, (R j).indicator (1 : α → ℝ≥0∞) x :=
                Finset.sum_le_sum_of_subset hTx_sub
            _ = height R (tail r) x := (height_apply _ _ _).symm
          have h2MC_top : 2 * M * carlesonConstFinset μ R s ≠ ⊤ :=
            ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hM)
              (carlesonConstFinset_ne_top μ R s)
          exact (lt_of_lt_of_le (ENNReal.lt_add_right h2MC_top one_ne_zero)
            (add_le_add hSx_ge le_rfl)).trans_le hht_ge
        have hgt_le :
            μ {x ∈ R r | 2 * M * carlesonConstFinset μ R s < height R (tail r) x} ≤
              η * μ (R r) :=
          measure_sep_gt_le_of_le (hR r hr_s) (measurable_height fun j hj ↦ hR j (htail_sub hj))
            hη1 (hfin r hr_s) (hkey r hr_s)
        exact not_lt_of_ge ((measure_mono hU_sub).trans hgt_le) hU_gt
      obtain ⟨b₀, hb₀⟩ := hstep_choice
      refine ⟨fun b ↦ if b = b₀ then B b ++ [r] else B b, fun b ↦ ⟨fun i hi ↦ ?_, ?_⟩,
        fun i hi ↦ ?_⟩
      · dsimp only at hi; split_ifs at hi with hbb₀
        · rw [List.mem_append, List.mem_singleton] at hi
          exact hi.elim (fun hiB ↦ List.mem_append.2 (Or.inl ((hB_info b).1 i hiB)))
            (fun h ↦ List.mem_append.2 (Or.inr (h ▸ List.mem_singleton_self r)))
        · exact List.mem_append.2 (Or.inl ((hB_info b).1 i hi))
      · dsimp only; split_ifs with hbb₀
        · subst hbb₀
          exact isGreedyBucketList_append_singleton (hB_info b).2
            (fun h ↦ hr_not_p₀ ((hB_info b).1 r h)) hb₀
        · exact (hB_info b).2
      · rw [List.mem_append, List.mem_singleton] at hi
        rcases hi with hip₀ | rfl
        · obtain ⟨b, hb, hb_uniq⟩ := hB_uniq i hip₀
          have hir : i ≠ r := fun heq ↦ hr_not_p₀ (heq ▸ hip₀)
          refine ⟨b, by dsimp only; split_ifs <;> simp [hb], fun b' hb' ↦ ?_⟩
          dsimp only at hb'; split_ifs at hb' with hbb₀
          · rw [List.mem_append, List.mem_singleton] at hb'
            exact hb_uniq b' (hb'.resolve_right hir)
          · exact hb_uniq b' hb'
        · refine ⟨b₀, by simp, fun b' hb' ↦ ?_⟩
          dsimp only at hb'; split_ifs at hb' with hbb₀
          · exact hbb₀
          · exact absurd ((hB_info b').1 _ hb') hr_not_p₀
  obtain ⟨B, hB_info, hB_uniq⟩ := hprefix rev ⟨[], by simp⟩
  refine ⟨B, fun b ↦ ⟨fun i hi ↦ (hmem_rev i).1 ((hB_info b).1 i hi), (hB_info b).2⟩,
    fun i hi ↦ hB_uniq i ((hmem_rev i).2 hi)⟩

private lemma choose_bucket_count {M η γ C : ℝ≥0∞} (hM : M ≠ ⊤) (hC : C ≠ ⊤)
    (hγ : γ < 1 - η) :
    let X := (2 * M * (1 - η) / (1 - η - γ)) * C
    let N := max 1 (Nat.ceil X.toReal)
    1 ≤ N ∧ (N : ℝ≥0∞) ≤ 1 + X ∧ 2 * M * C * (1 - η) ≤ (N : ℝ≥0∞) * (1 - η - γ) := by
  have h1η_top : 1 - η ≠ ⊤ := (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
  have h1ηγ_pos : 0 < 1 - η - γ := tsub_pos_of_lt hγ
  have h1ηγ_top : 1 - η - γ ≠ ⊤ :=
    (lt_of_le_of_lt (tsub_le_self.trans tsub_le_self) ENNReal.one_lt_top).ne
  set X : ℝ≥0∞ := (2 * M * (1 - η) / (1 - η - γ)) * C
  have hX_top : X ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hM) h1η_top)
      h1ηγ_pos.ne') hC
  set N : ℕ := max 1 (Nat.ceil X.toReal)
  have hN1 : 1 ≤ N := le_max_left 1 _
  have hN_le : (N : ℝ≥0∞) ≤ 1 + X := by
    have hreal : (N : ℝ) ≤ 1 + X.toReal := by
      dsimp only [N]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (le_add_of_nonneg_right ENNReal.toReal_nonneg)
        ((Nat.ceil_lt_add_one ENNReal.toReal_nonneg).le.trans (le_of_eq (add_comm _ _)))
    calc (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := by simp
      _ ≤ ENNReal.ofReal (1 + X.toReal) := ENNReal.ofReal_le_ofReal hreal
      _ = 1 + X := by
          rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
            ENNReal.ofReal_toReal hX_top]
  have hX_le_N : X ≤ (N : ℝ≥0∞) :=
    (ENNReal.ofReal_toReal hX_top).symm.trans_le ((ENNReal.ofReal_le_ofReal (Nat.le_ceil _)).trans
      (by simp [N]))
  have hN_bound : 2 * M * C * (1 - η) ≤ (N : ℝ≥0∞) * (1 - η - γ) := by
    have hmul : 2 * M * C * (1 - η) = X * (1 - η - γ) := by
      dsimp only [X]; rw [mul_assoc (2 * M * (1 - η) / (1 - η - γ)), mul_comm C, ← mul_assoc,
        ENNReal.div_mul_cancel h1ηγ_pos.ne' h1ηγ_top]; ring
    exact hmul.symm ▸ mul_le_mul_left hX_le_N _
  exact ⟨hN1, hN_le, hN_bound⟩

/-- Finite-collection version of Theorem 4.1 (`snippet.tex:651-665`) returning ordered greedy
bucket lists `B : Fin N → List ι` satisfying Eq. `(4.2)`. -/
theorem split_theorem_finset_buckets {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {η M γ : ℝ≥0∞} (hR : ∀ i ∈ s, MeasurableSet (R i)) (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤)
    (hM : M ≠ ⊤) (hrwt : HasMaximalRWTFinset μ R s η M) (hγ0 : 0 < γ) (hγ : γ < 1 - η) :
    ∃ N : ℕ, 1 ≤ N ∧
      (N : ℝ≥0∞) ≤ 1 + (2 * M * (1 - η) / (1 - η - γ)) * carlesonConstFinset μ R s ∧
      ∃ B : Fin N → List ι,
        (∀ b, (∀ i ∈ B b, i ∈ s) ∧ IsGreedyBucketList μ R γ (B b)) ∧
        (∀ i ∈ s, ∃! b : Fin N, i ∈ B b) := by
  obtain ⟨hN1, hN_le, hN_bound⟩ := choose_bucket_count hM (carlesonConstFinset_ne_top μ R s) hγ
  obtain ⟨B, hB_info, hB_uniq⟩ :=
    split_finset_buckets_of_bound hR hfin hM hrwt hγ0 hγ hN1 hN_bound
  exact ⟨_, hN1, hN_le, B, hB_info, hB_uniq⟩

/-- Finite-collection version of Theorem 4.1 (`snippet.tex:651-665`) returning a coloring
`c : ι → Fin N` whose color classes are `γ`-sparse. -/
theorem split_theorem_finset {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {η M γ : ℝ≥0∞} (hR : ∀ i ∈ s, MeasurableSet (R i)) (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤)
    (hM : M ≠ ⊤) (hrwt : HasMaximalRWTFinset μ R s η M) (hγ0 : 0 < γ) (hγ : γ < 1 - η) :
    ∃ N : ℕ, 1 ≤ N ∧
      (N : ℝ≥0∞) ≤ 1 + (2 * M * (1 - η) / (1 - η - γ)) * carlesonConstFinset μ R s ∧
      ∃ c : ι → Fin N, ∀ b : Fin N,
        IsSparseFinset μ R (s.filter fun i ↦ c i = b) γ ∧
        γ ≤ sparseConstFinset μ R (s.filter fun i ↦ c i = b) := by
  classical
  obtain ⟨N, hN1, hN_le, B, hB_info, hB_uniq⟩ :=
    split_theorem_finset_buckets hR hfin hM hrwt hγ0 hγ
  let c : ι → Fin N := fun i ↦ if hi : i ∈ s then (hB_uniq i hi).exists.choose else ⟨0, hN1⟩
  have hc_mem : ∀ {i : ι} (hi : i ∈ s) {b : Fin N}, c i = b ↔ i ∈ B b := fun {i} hi {b} ↦ by
    have hc_in : i ∈ B (c i) := by
      simp only [c, hi, ↓reduceDIte]; exact (hB_uniq i hi).exists.choose_spec
    exact ⟨fun h ↦ h ▸ hc_in, fun hib ↦ (hB_uniq i hi).unique hc_in hib⟩
  refine ⟨N, hN1, hN_le, c, fun b ↦ ?_⟩
  have hflt_eq : (s.filter fun i ↦ c i = b) = (B b).toFinset := by
    ext i; simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun ⟨hi, hcb⟩ ↦ (hc_mem hi).1 hcb,
      fun hib ↦ ⟨(hB_info b).1 i hib, (hc_mem ((hB_info b).1 i hib)).2 hib⟩⟩
  have hsp : IsSparseFinset μ R (s.filter fun i ↦ c i = b) γ := by
    rw [hflt_eq]
    exact (hB_info b).2.isSparseFinset (fun i hi ↦ hR i ((hB_info b).1 i hi))
      (fun i hi ↦ hfin i ((hB_info b).1 i hi)) (hγ.le.trans tsub_le_self)
  exact ⟨hsp, hsp.le_sparseConstFinset⟩

/-- Remark 4.2 (`snippet.tex:725-733`) for finite collections: taking `γ = 2⁻¹` yields a
partition into `(P_1)` lists `IsP1List`. -/
theorem p1_decomposition_finset {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {η M : ℝ≥0∞} (hR : ∀ i ∈ s, MeasurableSet (R i)) (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤)
    (hM : M ≠ ⊤) (hrwt : HasMaximalRWTFinset μ R s η M) (hη : (2⁻¹ : ℝ≥0∞) < 1 - η) :
    ∃ N : ℕ, 1 ≤ N ∧
      (N : ℝ≥0∞) ≤ 1 + (2 * M * (1 - η) / (1 - η - 2⁻¹)) * carlesonConstFinset μ R s ∧
      ∃ B : Fin N → List ι,
        (∀ b, (∀ i ∈ B b, i ∈ s) ∧ IsP1List μ R (B b)) ∧
        (∀ i ∈ s, ∃! b : Fin N, i ∈ B b) := by
  obtain ⟨N, hN1, hN_le, B, hB_info, hB_uniq⟩ :=
    split_theorem_finset_buckets hR hfin hM hrwt (by norm_num) hη
  exact ⟨N, hN1, hN_le, B, fun b ↦ ⟨(hB_info b).1, (hB_info b).2.isP1List
    (fun i hi ↦ hR i ((hB_info b).1 i hi)) (fun i hi ↦ hfin i ((hB_info b).1 i hi))⟩, hB_uniq⟩

/-- Finite-collection version of Theorem A, obtained from
`split_theorem_finset` with `γ = (1 - η) / 2`. -/
theorem split_theorem_intro_finset {μ : Measure α} {R : ι → Set α} {s : Finset ι}
    {η M : ℝ≥0∞} (hη1 : η < 1) (hR : ∀ i ∈ s, MeasurableSet (R i))
    (hfin : ∀ i ∈ s, μ (R i) ≠ ⊤) (hM : M ≠ ⊤) (hrwt : HasMaximalRWTFinset μ R s η M) :
    ∃ N : ℕ, 1 ≤ N ∧
      (N : ℝ≥0∞) ≤ 1 + 4 * M * carlesonConstFinset μ R s ∧
      ∃ c : ι → Fin N, ∀ b : Fin N,
        carlesonConstFinset μ R (s.filter fun i ↦ c i = b) ≤ 2 * (1 - η)⁻¹ := by
  obtain ⟨hγ0, hγ_lt, hγ_top, hratio, hinv_eq⟩ := half_one_sub_params hη1
  obtain ⟨N, hN1, hN_le, c, hc⟩ := split_theorem_finset hR hfin hM hrwt hγ0 hγ_lt
  rw [hratio M] at hN_le
  refine ⟨N, hN1, hN_le, c, fun b ↦ ?_⟩
  rw [← hinv_eq]
  exact carlesonConstFinset_le_inv_of_isSparseFinset (fun i hi ↦ hR i (Finset.mem_filter.1 hi).1)
    (fun i hi ↦ hfin i (Finset.mem_filter.1 hi).1) hγ0.ne' hγ_top (hc b).1

end FiniteSplitting

section CountableSplitting

variable {α ι : Type*} [MeasurableSpace α]

/-- If `ι` is countable, `maximalRWTConst μ R η < ∞`, and `η < 1`, then the maximal operator
attains the restricted weak-type inequality with constant `maximalRWTConst μ R η`. -/
theorem hasMaximalRWT_maximalRWTConst [Countable ι] {μ : Measure α} {R : ι → Set α}
    {η : ℝ≥0∞} (hη1 : η < 1) (hR : ∀ i, MeasurableSet (R i)) (hfin : ∀ i, μ (R i) ≠ ⊤)
    (hM : maximalRWTConst μ R η ≠ ⊤) : HasMaximalRWT μ R η (maximalRWTConst μ R η) := by
  classical
  let enc : Encodable ι := Encodable.ofCountable ι
  let F : ℕ → Finset ι := fun n ↦ (Finset.range n).biUnion fun k ↦ (enc.decode k).toFinset
  have hF_mono : Monotone F :=
    fun m n hmn ↦ Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono hmn)
  have hF_mem : ∀ i : ι, i ∈ F (enc.encode i + 1) := fun i ↦
    Finset.mem_biUnion.2 ⟨enc.encode i, Finset.mem_range.2 (Nat.lt_succ_self _),
      by simp [enc.encodek i]⟩
  have hfin_rwt : ∀ n : ℕ, HasMaximalRWTFinset μ R (F n) η (maximalRWTConst μ R η) := fun n ↦ by
    have hMn := maximalRWTConstFinset_le_maximalRWTConst μ R (F n) η
    exact (hasMaximalRWTFinset_maximalRWTConstFinset hη1 (fun i _ ↦ hR i) (fun i _ ↦ hfin i)
      (lt_of_le_of_lt hMn hM.lt_top).ne).mono hMn
  rw [hasMaximalRWT_iff]; intro E hE
  let U : ℕ → Set α := fun n ↦ {x | η < collectionMaximalFinset μ R (F n) (E.indicator 1) x}
  have hU_mono : Monotone U :=
    fun m n hmn _ hx ↦ lt_of_lt_of_le hx (collectionMaximalFinset_mono (hF_mono hmn) _ _)
  have hU_eq : {x | η < collectionMaximal μ R (E.indicator 1) x} = ⋃ n : ℕ, U n := by
    ext x; simp only [U, mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦
      lt_of_lt_of_le hn (collectionMaximalFinset_le_collectionMaximal μ R (F n) _ x)⟩
    rw [collectionMaximal_apply] at hx; obtain ⟨i, hi⟩ := lt_iSup_iff.1 hx
    refine ⟨enc.encode i + 1, lt_of_lt_of_le hi ?_⟩; rw [collectionMaximalFinset_apply]
    exact le_biSup (fun j ↦ (R j).indicator 1 x *
      ((∫⁻ y in R j, (E.indicator 1) y ∂μ) / μ (R j))) (hF_mem i)
  rw [hU_eq, hU_mono.measure_iUnion]
  exact iSup_le fun n ↦ (hasMaximalRWTFinset_iff _ _ _ _ _).1 (hfin_rwt n) E hE

private lemma tendsto_limUnder_Icc (𝒰 : Ultrafilter ℕ) {C : ℝ} {f : ℕ → ℝ}
    (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) C) :
    Filter.Tendsto f (𝒰 : Filter ℕ) (𝓝 (Filter.limUnder (𝒰 : Filter ℕ) f)) := by
  have hmem : Set.Icc (0 : ℝ) C ∈ 𝒰.map f := by
    change f ⁻¹' Set.Icc (0 : ℝ) C ∈ (𝒰 : Filter ℕ)
    rw [show f ⁻¹' Set.Icc (0 : ℝ) C = Set.univ from Set.eq_univ_iff_forall.2 hf]
    exact Filter.univ_mem
  obtain ⟨y, _, hy⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map f) hmem
  exact tendsto_nhds_limUnder ⟨y, hy⟩

private lemma measure_of_ultralimit {μ : Measure α} {R₀ : Set α} (hR₀ : MeasurableSet R₀)
    (hfin : μ R₀ ≠ ⊤) (𝒰 : Ultrafilter ℕ) (seq : Set α → ℕ → ℝ)
    (hIcc : ∀ A n, seq A n ∈ Set.Icc (0 : ℝ) (μ R₀).toReal)
    (hle : ∀ A n, seq A n ≤ (μ (A ∩ R₀)).toReal) (h0 : seq ∅ = fun _ ↦ 0)
    (hadd : ∀ {A B : Set α}, MeasurableSet A → MeasurableSet B → Disjoint A B →
      seq (A ∪ B) = fun n ↦ seq A n + seq B n) :
    ∃ ν : Measure α, ν ≤ μ.restrict R₀ ∧
      ∀ A, MeasurableSet A → ν A = ENNReal.ofReal (Filter.limUnder (𝒰 : Filter ℕ) (seq A)) := by
  let L : Set α → ℝ := fun A ↦ Filter.limUnder (𝒰 : Filter ℕ) (seq A)
  have htend_L : ∀ A, Filter.Tendsto (seq A) (𝒰 : Filter ℕ) (𝓝 (L A)) :=
    fun A ↦ tendsto_limUnder_Icc 𝒰 (hIcc A)
  have hL_nonneg : ∀ A, 0 ≤ L A := fun A ↦
    ge_of_tendsto (htend_L A) (Filter.Eventually.of_forall fun n ↦ (hIcc A n).1)
  have hL_le : ∀ A, L A ≤ (μ (A ∩ R₀)).toReal := fun A ↦
    le_of_tendsto (htend_L A) (Filter.Eventually.of_forall fun n ↦ hle A n)
  have hL_empty : L ∅ = 0 :=
    tendsto_nhds_unique (htend_L ∅) (by rw [h0]; exact tendsto_const_nhds)
  have hL_union : ∀ {A B : Set α}, MeasurableSet A → MeasurableSet B → Disjoint A B →
      L (A ∪ B) = L A + L B := fun {A B} hA hB hdisj ↦
    tendsto_nhds_unique (htend_L (A ∪ B))
      (by rw [hadd hA hB hdisj]; exact (htend_L A).add (htend_L B))
  let ν : Measure α := Measure.ofMeasurable (fun A _ ↦ ENNReal.ofReal (L A)) (by simp [hL_empty])
    (fun f hf hdisj ↦ by
      let S : ℕ → Set α := fun k ↦ ⋃ j ∈ Finset.range k, f j
      have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
        MeasurableSet.biUnion (Finset.countable_toSet (Finset.range k)) fun j _ ↦ hf j
      have hL_S : ∀ k, L (S k) = ∑ j ∈ Finset.range k, L (f j) := fun k ↦ by
        induction k with
        | zero => simp [S, hL_empty]
        | succ k ih =>
          have hSk_eq : S (k + 1) = S k ∪ f k := by
            ext x; simp [S, le_iff_lt_or_eq, or_comm]
          have hdisj_k : Disjoint (S k) (f k) := Set.disjoint_left.2 fun x hxS hxk ↦ by
            simp only [S, mem_iUnion, Finset.mem_range] at hxS
            obtain ⟨j, hj, hxj⟩ := hxS; exact Set.disjoint_left.1 (hdisj hj.ne) hxj hxk
          rw [hSk_eq, hL_union (hS_meas k) (hf k) hdisj_k, ih, Finset.sum_range_succ]
      have hrem_eq : ∀ k, L (⋃ j, f j) - ∑ j ∈ Finset.range k, L (f j) =
          L ((⋃ j, f j) \ S k) := fun k ↦ by
        have hS_sub : S k ⊆ ⋃ j, f j := Set.iUnion₂_subset fun j _ ↦ Set.subset_iUnion f j
        have hU_eq : L (⋃ j, f j) = L (S k) + L ((⋃ j, f j) \ S k) := by
          conv_lhs => rw [← Set.union_sdiff_cancel hS_sub]
          exact hL_union (hS_meas k) ((MeasurableSet.iUnion hf).diff (hS_meas k))
            disjoint_sdiff_self_right
        rw [hU_eq, hL_S k, add_sub_cancel_left]
      let rem : ℕ → Set α := fun k ↦ ((⋃ j, f j) \ S k) ∩ R₀
      have hrem_inter : ⋂ k : ℕ, rem k = ∅ := by
        ext x; simp only [rem, mem_iInter, mem_inter_iff, Set.mem_sdiff,
          mem_empty_iff_false, iff_false, not_forall]
        by_cases hx : ∃ j, x ∈ f j
        · obtain ⟨j, hxj⟩ := hx
          exact ⟨j + 1, fun h ↦ h.1.2 (mem_iUnion.2
            ⟨j, mem_iUnion.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self j), hxj⟩⟩)⟩
        · exact ⟨0, fun h ↦ hx (mem_iUnion.1 h.1.1)⟩
      have htend_rem_real : Filter.Tendsto (fun k ↦ (μ (rem k)).toReal) Filter.atTop (𝓝 0) := by
        have ht := MeasureTheory.tendsto_measure_iInter_atTop
          (fun k ↦ (((MeasurableSet.iUnion hf).diff (hS_meas k)).inter hR₀).nullMeasurableSet)
          (fun m n hmn ↦ Set.inter_subset_inter_left R₀ (Set.sdiff_subset_sdiff_right
            (Set.biUnion_subset_biUnion_left (Finset.range_mono hmn))))
          ⟨0, (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hfin.lt_top).ne⟩
        rw [hrem_inter, measure_empty] at ht
        simpa only [Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
      have htend_diff : Filter.Tendsto
          (fun k ↦ L (⋃ j, f j) - ∑ j ∈ Finset.range k, L (f j)) Filter.atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rem_real
          (fun k ↦ by rw [hrem_eq k]; exact hL_nonneg _)
          (fun k ↦ by rw [hrem_eq k]; exact hL_le _)
      have htend_sum : Filter.Tendsto (fun k ↦ ∑ j ∈ Finset.range k, L (f j))
          Filter.atTop (𝓝 (L (⋃ j, f j))) := by
        simpa using (tendsto_const_nhds (x := L (⋃ j, f j))).sub htend_diff
      have htend_enn : Filter.Tendsto (fun k ↦ ∑ j ∈ Finset.range k, ENNReal.ofReal (L (f j)))
          Filter.atTop (𝓝 (ENNReal.ofReal (L (⋃ j, f j)))) := by
        simp_rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hL_nonneg (f j)]
        exact ENNReal.continuous_ofReal.tendsto _ |>.comp htend_sum
      exact tendsto_nhds_unique htend_enn (ENNReal.tendsto_nat_tsum _))
  refine ⟨ν, ?_, fun A hA ↦ Measure.ofMeasurable_apply A hA⟩
  rw [Measure.le_iff]; intro A hA
  rw [Measure.ofMeasurable_apply A hA, Measure.restrict_apply hA]
  have hAtop : μ (A ∩ R₀) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hfin.lt_top).ne
  exact (ENNReal.ofReal_le_ofReal (hL_le A)).trans_eq (ENNReal.ofReal_toReal hAtop)

private lemma null_gt_one_of_setLIntegral_le {μ : Measure α} {S : α → ℝ≥0∞}
    (hS_meas : Measurable S) {U₀ : Set α} (hU₀_top : μ U₀ < ⊤)
    (hS_supp : ∀ x ∉ U₀, S x = 0)
    (hS_int : ∀ {A : Set α}, MeasurableSet A → ∫⁻ x in A, S x ∂μ ≤ μ A) :
    μ {x | 1 < S x} = 0 := by
  let E : Set α := {x | 1 < S x}
  have hE_top : μ E ≠ ⊤ := (lt_of_le_of_lt (measure_mono fun x hx ↦ by
    by_contra hxU; rw [mem_ofPred_eq, hS_supp x hxU] at hx; exact not_lt_zero hx) hU₀_top).ne
  have hEn_zero : ∀ m : ℕ, μ {x | 1 + ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ S x} = 0 := fun m ↦ by
    let Em : Set α := {x | 1 + ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ S x}
    have h1lt : 1 < 1 + ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
    have hEm_top : μ Em ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono fun _ hx ↦ lt_of_lt_of_le h1lt hx) hE_top.lt_top).ne
    have hEm_meas : MeasurableSet Em := measurableSet_le measurable_const hS_meas
    have hle_Em : (1 + ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) * μ Em ≤ μ Em :=
      ((setLIntegral_const Em _).symm.trans_le
        (setLIntegral_mono' hEm_meas fun _ hx ↦ hx)).trans (hS_int hEm_meas)
    by_contra hnz
    exact (ENNReal.mul_lt_mul_left hnz hEm_top h1lt).not_ge (hle_Em.trans (one_mul _).ge)
  have hE_eq : E = ⋃ m : ℕ, {x | 1 + ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ S x} := by
    ext x; simp only [E, mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨m, hm⟩ ↦ lt_of_lt_of_le (ENNReal.lt_add_right ENNReal.one_ne_top
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top (m + 1)))) hm⟩
    by_cases htop : S x = ⊤
    · exact ⟨0, by simp [htop]⟩
    · obtain ⟨m, hm⟩ := exists_nat_one_div_lt
        (ENNReal.toReal_pos (tsub_pos_of_lt hx).ne' (ENNReal.sub_ne_top htop))
      have h1 : ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ S x - 1 := by
        have h' : ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ S x - 1 :=
          (ENNReal.ofReal_le_ofReal hm.le).trans_eq
            (ENNReal.ofReal_toReal (ENNReal.sub_ne_top htop))
        rwa [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ← Nat.cast_one, ← Nat.cast_add,
          ENNReal.ofReal_natCast] at h'
      exact ⟨m, (add_le_add le_rfl h1).trans_eq (add_tsub_cancel_of_le hx.le)⟩
  rw [show {x | 1 < S x} = E by rfl, hE_eq]; exact measure_iUnion_null hEn_zero

/-- Theorem 4.1 (`snippet.tex:651-665`): every countable collection of finite-measure sets whose
maximal operator satisfies Eq. `(1.4)` with constant `M < ∞` and finite Carleson constant can be
partitioned into at most `1 + (2 M (1 - η) / (1 - η - γ)) ‖ℰ‖_{Carleson(μ)}` subcollections,
each of which is `γ`-sparse. -/
theorem split_theorem [Countable ι] {μ : Measure α} {R : ι → Set α}
    (hR : ∀ i, MeasurableSet (R i)) (hfin : ∀ i, μ (R i) ≠ ⊤)
    (hcar : carlesonConst μ R ≠ ⊤)
    {η M γ : ℝ≥0∞} (hM : M ≠ ⊤) (hrwt : HasMaximalRWT μ R η M)
    (hγ0 : 0 < γ) (hγ : γ < 1 - η) :
    ∃ N : ℕ, 1 ≤ N ∧
      (N : ℝ≥0∞) ≤ 1 + (2 * M * (1 - η) / (1 - η - γ)) * carlesonConst μ R ∧
      ∃ c : ι → Fin N, ∀ b : Fin N,
        IsSparse μ (fun k : {i : ι // c i = b} ↦ R k.1) γ ∧
        γ ≤ sparseConst μ (fun k : {i : ι // c i = b} ↦ R k.1) := by
  classical
  have hγ_le1 : γ ≤ 1 := hγ.le.trans tsub_le_self
  have hγ_top : γ ≠ ⊤ := (hγ_le1.trans_lt ENNReal.one_lt_top).ne
  obtain ⟨hN1, hN_le, hN_bound⟩ := choose_bucket_count hM hcar hγ
  set N : ℕ := max 1 (Nat.ceil (((2 * M * (1 - η) / (1 - η - γ)) * carlesonConst μ R).toReal))
  let enc : Encodable ι := Encodable.ofCountable ι
  let F : ℕ → Finset ι := fun n ↦ (Finset.range n).biUnion fun k ↦ (enc.decode k).toFinset
  have hF_mem : ∀ i : ι, ∀ n ≥ enc.encode i + 1, i ∈ F n := fun i n hn ↦
    Finset.mem_biUnion.2 ⟨enc.encode i, Finset.mem_range.2 (by omega), by simp [enc.encodek i]⟩
  have hfin_step : ∀ n : ℕ, ∃ (cn : ι → Fin N) (φn : ι → α → ℝ≥0∞),
      (∀ i, Measurable (φn i)) ∧ (∀ i x, φn i x ≤ 1) ∧ (∀ i, ∀ x ∉ R i, φn i x = 0) ∧
      (∀ i ∈ F n, γ * μ (R i) ≤ ∫⁻ x in R i, φn i x ∂μ) ∧
      (∀ b : Fin N, ∀ x, ∑ i ∈ (F n).filter (fun i ↦ cn i = b), φn i x ≤ 1) := by
    intro n
    have hN_bound_n :
        2 * M * carlesonConstFinset μ R (F n) * (1 - η) ≤ (N : ℝ≥0∞) * (1 - η - γ) :=
      (mul_le_mul_left (mul_le_mul_right
        (carlesonConstFinset_le_carlesonConst μ R (F n)) (2 * M)) (1 - η)).trans hN_bound
    obtain ⟨B, hB_info, hB_uniq⟩ := split_finset_buckets_of_bound (fun i _ ↦ hR i)
      (fun i _ ↦ hfin i) hM (hrwt.hasMaximalRWTFinset (F n)) hγ0 hγ hN1 hN_bound_n
    let cn : ι → Fin N := fun i ↦ if hi : i ∈ F n then (hB_uniq i hi).exists.choose else ⟨0, hN1⟩
    have hcn_mem : ∀ {i : ι} (hi : i ∈ F n) {b : Fin N}, cn i = b ↔ i ∈ B b := fun {i} hi {b} ↦ by
      have hc_in : i ∈ B (cn i) := by
        simp only [cn, hi, ↓reduceDIte]; exact (hB_uniq i hi).exists.choose_spec
      exact ⟨fun h ↦ h ▸ hc_in, fun hib ↦ (hB_uniq i hi).unique hc_in hib⟩
    have hsp_ex : ∀ b : Fin N, ∃ ψ : ι → α → ℝ≥0∞,
        (∀ i ∈ (B b).toFinset, Measurable (ψ i)) ∧
        (∀ i ∈ (B b).toFinset, γ * μ (R i) ≤ ∫⁻ x in R i, ψ i x ∂μ) ∧
        (∀ x, ∑ i ∈ (B b).toFinset, ψ i x ≤ 1) := fun b ↦
      (isSparseFinset_iff _ _ _ _).1
        ((hB_info b).2.isSparseFinset (fun i _ ↦ hR i) (fun i _ ↦ hfin i) hγ_le1)
    let ψb : Fin N → ι → α → ℝ≥0∞ := fun b ↦ (hsp_ex b).choose
    let φn : ι → α → ℝ≥0∞ := fun i ↦ if hi : i ∈ F n then (R i).indicator (ψb (cn i) i) else 0
    refine ⟨cn, φn, fun i ↦ ?_, fun i x ↦ ?_, fun i x hx ↦ ?_, fun i hi ↦ ?_, fun b x ↦ ?_⟩
    · dsimp only [φn]; split_ifs with hi
      exacts [((hsp_ex (cn i)).choose_spec.1 i
        (List.mem_toFinset.2 ((hcn_mem hi).1 rfl))).indicator (hR i), measurable_const]
    · dsimp only [φn]; split_ifs with hi
      · have hib : i ∈ (B (cn i)).toFinset := List.mem_toFinset.2 ((hcn_mem hi).1 rfl)
        calc (R i).indicator (ψb (cn i) i) x
            ≤ ψb (cn i) i x := by by_cases hx : x ∈ R i <;> simp [hx]
          _ ≤ ∑ j ∈ (B (cn i)).toFinset, ψb (cn i) j x :=
              Finset.single_le_sum (f := fun j ↦ ψb (cn i) j x) (fun _ _ ↦ zero_le) hib
          _ ≤ 1 := (hsp_ex (cn i)).choose_spec.2.2 x
      · exact zero_le_one
    · dsimp only [φn]; split_ifs <;> simp [indicator_of_notMem hx]
    · have hib : i ∈ (B (cn i)).toFinset := List.mem_toFinset.2 ((hcn_mem hi).1 rfl)
      have hφ_eq : ∀ x ∈ R i, φn i x = ψb (cn i) i x := fun x hx ↦ by
        simp only [φn, hi, ↓reduceDIte, indicator_of_mem hx]
      rw [setLIntegral_congr_fun (hR i) hφ_eq]; exact (hsp_ex (cn i)).choose_spec.2.1 i hib
    · have hflt_eq : (F n).filter (fun i ↦ cn i = b) = (B b).toFinset := by
        ext i; simp only [Finset.mem_filter, List.mem_toFinset]
        exact ⟨fun ⟨hi, hcb⟩ ↦ (hcn_mem hi).1 hcb,
          fun hib ↦ ⟨(hB_info b).1 i hib, (hcn_mem ((hB_info b).1 i hib)).2 hib⟩⟩
      rw [hflt_eq]
      calc ∑ i ∈ (B b).toFinset, φn i x ≤ ∑ i ∈ (B b).toFinset, ψb b i x :=
            Finset.sum_le_sum fun i hi ↦ by
              have hib : i ∈ B b := List.mem_toFinset.1 hi
              have hiFn : i ∈ F n := (hB_info b).1 i hib
              simp only [φn, hiFn, ↓reduceDIte, (hcn_mem hiFn).2 hib]
              by_cases hx : x ∈ R i <;> simp [hx]
        _ ≤ 1 := (hsp_ex b).choose_spec.2.2 x
  let cn : ℕ → ι → Fin N := fun n ↦ (hfin_step n).choose
  let φn : ℕ → ι → α → ℝ≥0∞ := fun n ↦ (hfin_step n).choose_spec.choose
  have hφn : ∀ n, (∀ i, Measurable (φn n i)) ∧ (∀ i x, φn n i x ≤ 1) ∧
      (∀ i, ∀ x ∉ R i, φn n i x = 0) ∧
      (∀ i ∈ F n, γ * μ (R i) ≤ ∫⁻ x in R i, φn n i x ∂μ) ∧
      (∀ b : Fin N, ∀ x, ∑ i ∈ (F n).filter (fun i ↦ cn n i = b), φn n i x ≤ 1) :=
    fun n ↦ (hfin_step n).choose_spec.choose_spec
  let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hc_ex : ∀ i : ι, ∃ b : Fin N, {n : ℕ | cn n i = b} ∈ (𝒰 : Filter ℕ) := fun i ↦ by
    have huniv : (⋃ b ∈ (Finset.univ : Finset (Fin N)), {n : ℕ | cn n i = b}) ∈
        (𝒰 : Filter ℕ) := by
      rw [show (⋃ b ∈ (Finset.univ : Finset (Fin N)), {n : ℕ | cn n i = b}) = Set.univ by
        ext; simp]
      exact Filter.univ_mem
    obtain ⟨b, _, hb⟩ := (Ultrafilter.finite_biUnion_mem_iff (Finset.finite_toSet _)).1 huniv
    exact ⟨b, hb⟩
  let c : ι → Fin N := fun i ↦ (hc_ex i).choose
  have hc_mem : ∀ i : ι, {n : ℕ | cn n i = c i} ∈ (𝒰 : Filter ℕ) := fun i ↦ (hc_ex i).choose_spec
  have hF_mem_U : ∀ i : ι, {n : ℕ | i ∈ F n} ∈ (𝒰 : Filter ℕ) := fun i ↦
    Filter.mem_of_superset (Nat.hyperfilter_le_atTop
      (Filter.Ici_mem_atTop (enc.encode i + 1))) fun n hn ↦ hF_mem i n hn
  let seq : ι → Set α → ℕ → ℝ := fun i A n ↦ (∫⁻ x in A ∩ R i, φn n i x ∂μ).toReal
  have hseq_le : ∀ i A n, ∫⁻ x in A ∩ R i, φn n i x ∂μ ≤ μ (A ∩ R i) := fun i A n ↦
    (setLIntegral_mono measurable_const fun x _ ↦ (hφn n).2.1 i x).trans_eq (by simp)
  have hseq_Icc : ∀ i A n, seq i A n ∈ Set.Icc (0 : ℝ) (μ (R i)).toReal := fun i A n ↦
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono (hfin i)
      ((hseq_le i A n).trans (measure_mono Set.inter_subset_right))⟩
  have hν_ex : ∀ i : ι, ∃ νi : Measure α, νi ≤ μ.restrict (R i) ∧
      ∀ A, MeasurableSet A →
        νi A = ENNReal.ofReal (Filter.limUnder (𝒰 : Filter ℕ) (seq i A)) := fun i ↦
    measure_of_ultralimit (hR i) (hfin i) 𝒰 (seq i) (hseq_Icc i)
      (fun A n ↦ ENNReal.toReal_mono
        (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (hfin i).lt_top).ne (hseq_le i A n))
      (by ext n; simp [seq])
      (fun {A B} _ hB hdisj ↦ by
        ext n
        have htop : ∀ S, ∫⁻ x in S ∩ R i, φn n i x ∂μ ≠ ⊤ := fun S ↦
          (lt_of_le_of_lt ((hseq_le i S n).trans (measure_mono Set.inter_subset_right))
            (hfin i).lt_top).ne
        dsimp only [seq]
        rw [Set.union_inter_distrib_right, lintegral_union (hB.inter (hR i))
            (hdisj.mono Set.inter_subset_left Set.inter_subset_left),
          ENNReal.toReal_add (htop A) (htop B)])
  let ν : ι → Measure α := fun i ↦ (hν_ex i).choose
  have hν : ∀ i, ν i ≤ μ.restrict (R i) ∧ ∀ A, MeasurableSet A →
      ν i A = ENNReal.ofReal (Filter.limUnder (𝒰 : Filter ℕ) (seq i A)) :=
    fun i ↦ (hν_ex i).choose_spec
  have htend_seq : ∀ i A, Filter.Tendsto (seq i A) (𝒰 : Filter ℕ)
      (𝓝 (Filter.limUnder (𝒰 : Filter ℕ) (seq i A))) :=
    fun i A ↦ tendsto_limUnder_Icc 𝒰 (hseq_Icc i A)
  have : ∀ i, IsFiniteMeasure (μ.restrict (R i)) := fun i ↦
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact (hfin i).lt_top⟩
  have : ∀ i, IsFiniteMeasure (ν i) := fun i ↦ isFiniteMeasure_of_le (μ.restrict (R i)) (hν i).1
  have hν_ac : ∀ i, ν i ≪ μ.restrict (R i) := fun i ↦ Measure.absolutelyContinuous_of_le (hν i).1
  have hν_ge : ∀ i, γ * μ (R i) ≤ ν i (R i) := fun i ↦ by
    rw [(hν i).2 _ (hR i)]
    have hev : ∀ᶠ n in (𝒰 : Filter ℕ), (γ * μ (R i)).toReal ≤ seq i (R i) n :=
      Filter.mem_of_superset (hF_mem_U i) fun n hn ↦ by
        dsimp only [seq]; rw [Set.inter_self]
        have hle := hseq_le i (R i) n; rw [Set.inter_self] at hle
        exact ENNReal.toReal_mono (lt_of_le_of_lt hle (hfin i).lt_top).ne ((hφn n).2.2.2.1 i hn)
    exact (ENNReal.ofReal_toReal (ENNReal.mul_ne_top hγ_top (hfin i))).symm.trans_le
      (ENNReal.ofReal_le_ofReal (ge_of_tendsto (htend_seq i (R i)) hev))
  let g : ι → α → ℝ≥0∞ := fun i ↦ (R i).indicator (min 1 ((ν i).rnDeriv (μ.restrict (R i))))
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦
    (measurable_const.min (Measure.measurable_rnDeriv (ν i) (μ.restrict (R i)))).indicator (hR i)
  have hg_int_ge : ∀ i, γ * μ (R i) ≤ ∫⁻ x in R i, g i x ∂μ := fun i ↦ by
    have hae : (fun x ↦ min 1 ((ν i).rnDeriv (μ.restrict (R i)) x)) =ᵐ[μ.restrict (R i)]
        (ν i).rnDeriv (μ.restrict (R i)) :=
      (Measure.rnDeriv_le_one_of_le (hν i).1).mono fun _ ↦ min_eq_right
    have hcong : ∫⁻ x in R i, g i x ∂μ =
        ∫⁻ x in R i, min 1 ((ν i).rnDeriv (μ.restrict (R i)) x) ∂μ :=
      setLIntegral_congr_fun (hR i) fun _ hx ↦ indicator_of_mem hx _
    rw [hcong, lintegral_congr_ae hae]
    have hrn := Measure.setLIntegral_rnDeriv' (hν_ac i) (hR i)
    rw [Measure.restrict_restrict (hR i), Set.inter_self] at hrn
    exact hrn.symm ▸ hν_ge i
  have hsum_ν_le : ∀ (b : Fin N) (G : Finset {i : ι // c i = b}) {A : Set α},
      MeasurableSet A → ∑ k ∈ G, ν k.1 A ≤ μ A := fun b G A hA ↦ by
    by_cases hAtop : μ A = ⊤
    · rw [hAtop]; exact le_top
    · have htend_sum : ∀ H : Finset {i : ι // c i = b},
          Filter.Tendsto (fun n ↦ ∑ k ∈ H, seq k.1 A n) (𝒰 : Filter ℕ)
            (𝓝 (∑ k ∈ H, Filter.limUnder (𝒰 : Filter ℕ) (seq k.1 A))) := fun H ↦ by
        induction H using Finset.induction_on with
        | empty => simp
        | insert a t ha ih => simp_rw [Finset.sum_insert ha]; exact (htend_seq a.1 A).add ih
      have hev : ∀ᶠ n in (𝒰 : Filter ℕ), ∑ k ∈ G, seq k.1 A n ≤ (μ A).toReal := by
        have hinter : (⋂ k ∈ G, ({n : ℕ | k.1 ∈ F n} ∩ {n : ℕ | cn n k.1 = b})) ∈
            (𝒰 : Filter ℕ) := (Filter.biInter_finset_mem G).2 fun k _ ↦
          Filter.inter_mem (hF_mem_U k.1) (by simpa only [k.2] using hc_mem k.1)
        refine Filter.mem_of_superset hinter fun n hn ↦ ?_
        simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq] at hn
        have hle_enn : ∑ k ∈ G, ∫⁻ x in A ∩ R k.1, φn n k.1 x ∂μ ≤ μ A := by
          have hterm : ∀ k ∈ G,
              ∫⁻ x in A ∩ R k.1, φn n k.1 x ∂μ = ∫⁻ x in A, φn n k.1 x ∂μ := fun k _ ↦ by
            have hind : (R k.1).indicator (φn n k.1) = φn n k.1 := by
              ext x; by_cases hx : x ∈ R k.1 <;> simp [hx, (hφn n).2.2.1 k.1 x]
            conv_rhs => rw [← hind]
            rw [setLIntegral_indicator (hR k.1), Set.inter_comm A (R k.1)]
          rw [Finset.sum_congr rfl hterm, ← lintegral_finsetSum G fun k _ ↦ (hφn n).1 k.1]
          calc ∫⁻ x in A, ∑ k ∈ G, φn n k.1 x ∂μ ≤ ∫⁻ _x in A, (1 : ℝ≥0∞) ∂μ := by
                refine setLIntegral_mono' hA fun x _ ↦ ?_
                have hG'_sub : G.image Subtype.val ⊆ (F n).filter (fun i ↦ cn n i = b) := by
                  intro i hi; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
                  exact Finset.mem_filter.2 (hn k hk)
                have hsum_img : ∑ k ∈ G, φn n k.1 x = ∑ i ∈ G.image Subtype.val, φn n i x :=
                  (Finset.sum_image (f := fun i ↦ φn n i x)
                    fun _ _ _ _ hab ↦ Subtype.ext hab).symm
                rw [hsum_img]
                exact (Finset.sum_le_sum_of_subset hG'_sub).trans ((hφn n).2.2.2.2 b x)
            _ = μ A := by simp
        have htoReal : ∑ k ∈ G, seq k.1 A n =
            (∑ k ∈ G, ∫⁻ x in A ∩ R k.1, φn n k.1 x ∂μ).toReal :=
          (ENNReal.toReal_sum fun k _ ↦ (lt_of_le_of_lt ((hseq_le k.1 A n).trans
            (measure_mono Set.inter_subset_right)) (hfin k.1).lt_top).ne).symm
        change ∑ k ∈ G, seq k.1 A n ≤ (μ A).toReal
        rw [htoReal]; exact ENNReal.toReal_mono hAtop hle_enn
      calc ∑ k ∈ G, ν k.1 A
          = ∑ k ∈ G, ENNReal.ofReal (Filter.limUnder (𝒰 : Filter ℕ) (seq k.1 A)) :=
            Finset.sum_congr rfl fun k _ ↦ (hν k.1).2 _ hA
        _ = ENNReal.ofReal (∑ k ∈ G, Filter.limUnder (𝒰 : Filter ℕ) (seq k.1 A)) :=
            (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ ge_of_tendsto (htend_seq k.1 A)
              (Filter.Eventually.of_forall fun n ↦ (hseq_Icc k.1 A n).1)).symm
        _ ≤ ENNReal.ofReal (μ A).toReal :=
            ENNReal.ofReal_le_ofReal (le_of_tendsto (htend_sum G) hev)
        _ = μ A := ENNReal.ofReal_toReal hAtop
  have hbad_null : ∀ (b : Fin N) (G : Finset {i : ι // c i = b}),
      μ {x | 1 < ∑ k ∈ G, g k.1 x} = 0 := fun b G ↦ by
    refine null_gt_one_of_setLIntegral_le (Finset.measurable_sum G fun k _ ↦ hg_meas k.1)
      ((measure_biUnion_finset_le G _).trans_lt
        (ENNReal.sum_lt_top.2 fun k _ ↦ (hfin k.1).lt_top))
      (fun x hxU ↦ Finset.sum_eq_zero fun k hk ↦ by
        simp [g, indicator_of_notMem (fun h ↦ hxU (mem_biUnion hk h))])
      fun {A} hA ↦ ?_
    rw [lintegral_finsetSum G fun k _ ↦ hg_meas k.1]
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) (hsum_ν_le b G hA)
    calc ∫⁻ x in A, g k.1 x ∂μ
        ≤ ∫⁻ x in A, (R k.1).indicator ((ν k.1).rnDeriv (μ.restrict (R k.1))) x ∂μ :=
          setLIntegral_mono
            ((Measure.measurable_rnDeriv (ν k.1) (μ.restrict (R k.1))).indicator (hR k.1))
            fun x _ ↦ by by_cases hx : x ∈ R k.1 <;> simp [g, hx]
      _ = ν k.1 A := by
          rw [setLIntegral_indicator (hR k.1), Set.inter_comm (R k.1) A,
            ← Measure.restrict_restrict hA, Measure.setLIntegral_rnDeriv' (hν_ac k.1) hA]
  refine ⟨N, hN1, hN_le, c, fun b ↦ ?_⟩
  let G_b : ℕ → Finset {i : ι // c i = b} := fun n ↦ (F n).subtype (fun i ↦ c i = b)
  let Z : Set α := ⋃ n : ℕ, {x | 1 < ∑ k ∈ G_b n, g k.1 x}
  have hZ_meas : MeasurableSet Z := MeasurableSet.iUnion fun n ↦
    measurableSet_lt measurable_const (Finset.measurable_sum _ fun k _ ↦ hg_meas k.1)
  have hZ_null : μ Z = 0 := measure_iUnion_null fun n ↦ hbad_null b (G_b n)
  let ψ : {i : ι // c i = b} → α → ℝ≥0∞ := fun k ↦ Zᶜ.indicator (g k.1)
  have hsp : IsSparse μ (fun k : {i : ι // c i = b} ↦ R k.1) γ := by
    rw [isSparse_iff]
    refine ⟨ψ, fun k ↦ (hg_meas k.1).indicator hZ_meas.compl, fun k ↦ ?_, fun x ↦ ?_⟩
    · have hae : ψ k =ᵐ[μ] g k.1 := (ae_iff.2 (by simpa using hZ_null)).mono fun _ hx ↦
        indicator_of_mem (Set.mem_compl hx) (g k.1)
      rw [lintegral_congr_ae (ae_restrict_of_ae hae)]; exact hg_int_ge k.1
    · by_cases hxZ : x ∈ Z
      · have h0 : ∀ k, ψ k x = 0 := fun k ↦ indicator_of_notMem (not_not.2 hxZ) (g k.1)
        simp [h0]
      · rw [tsum_eq_iSup_sum]
        refine iSup_le fun K ↦ ?_
        let m : ℕ := K.sup (fun k ↦ enc.encode k.1 + 1)
        have hK_sub : K ⊆ G_b m := fun k hk ↦ by
          dsimp only [G_b]; rw [Finset.mem_subtype]
          exact hF_mem k.1 m (Finset.le_sup (f := fun k ↦ enc.encode k.1 + 1) hk)
        have hx_le : ∑ k ∈ G_b m, g k.1 x ≤ 1 := by
          by_contra! hgt; exact hxZ (mem_iUnion.2 ⟨m, hgt⟩)
        calc ∑ k ∈ K, ψ k x = ∑ k ∈ K, g k.1 x :=
              Finset.sum_congr rfl fun k _ ↦ indicator_of_mem (Set.mem_compl hxZ) _
          _ ≤ ∑ k ∈ G_b m, g k.1 x := Finset.sum_le_sum_of_subset hK_sub
          _ ≤ 1 := hx_le
  exact ⟨hsp, hsp.le_sparseConst⟩

/-- Optimal-constant form of Theorem 4.1 (`snippet.tex:651-665`) using `maximalRWTConst`. -/
theorem split_theorem_optimal [Countable ι] {μ : Measure α} {R : ι → Set α}
    (hR : ∀ i, MeasurableSet (R i)) (hfin : ∀ i, μ (R i) ≠ ⊤)
    (hcar : carlesonConst μ R ≠ ⊤) {η γ : ℝ≥0∞}
    (hM : maximalRWTConst μ R η ≠ ⊤) (hγ0 : 0 < γ) (hγ : γ < 1 - η) :
    ∃ N : ℕ, 1 ≤ N ∧
      (N : ℝ≥0∞) ≤
        1 + (2 * maximalRWTConst μ R η * (1 - η) / (1 - η - γ)) * carlesonConst μ R ∧
      ∃ c : ι → Fin N, ∀ b : Fin N,
        IsSparse μ (fun k : {i : ι // c i = b} ↦ R k.1) γ ∧
        γ ≤ sparseConst μ (fun k : {i : ι // c i = b} ↦ R k.1) :=
  split_theorem hR hfin hcar hM
    (hasMaximalRWT_maximalRWTConst (lt_one_of_pos_lt_one_sub hγ0 hγ) hR hfin hM) hγ0 hγ

/-- Set-partition version of Theorem 4.1 (`snippet.tex:651-665`) returning pairwise-disjoint sets
`S : Fin N → Set ι` covering `Set.univ`. -/
theorem split_theorem_set [Countable ι] {μ : Measure α} {R : ι → Set α}
    (hR : ∀ i, MeasurableSet (R i)) (hfin : ∀ i, μ (R i) ≠ ⊤)
    (hcar : carlesonConst μ R ≠ ⊤)
    {η M γ : ℝ≥0∞} (hM : M ≠ ⊤) (hrwt : HasMaximalRWT μ R η M)
    (hγ0 : 0 < γ) (hγ : γ < 1 - η) :
    ∃ N : ℕ, 1 ≤ N ∧
      (N : ℝ≥0∞) ≤ 1 + (2 * M * (1 - η) / (1 - η - γ)) * carlesonConst μ R ∧
      ∃ S : Fin N → Set ι,
        Pairwise (fun b₁ b₂ ↦ Disjoint (S b₁) (S b₂)) ∧ (⋃ b, S b = Set.univ) ∧
        ∀ b : Fin N,
          IsSparse μ (fun k : S b ↦ R k.1) γ ∧
          γ ≤ sparseConst μ (fun k : S b ↦ R k.1) := by
  obtain ⟨N, hN1, hN_le, c, hc⟩ := split_theorem hR hfin hcar hM hrwt hγ0 hγ
  refine ⟨N, hN1, hN_le, fun b ↦ {i : ι | c i = b}, fun b₁ b₂ hne ↦ ?_, ?_, hc⟩
  · exact Set.disjoint_left.2 fun i hi₁ hi₂ ↦ hne (hi₁.symm.trans hi₂)
  · ext i; simp

/-- Theorem A (`snippet.tex:283-290`): under Eq. `(1.4)`, any countable collection of
finite-measure sets with finite Carleson constant can be partitioned into
`1 + 4 M ‖ℰ‖_{Carleson(μ)}` subcollections, each having Carleson constant at most `2 (1 - η)⁻¹`.
-/
theorem split_theorem_intro [Countable ι] {μ : Measure α} {R : ι → Set α}
    {η M : ℝ≥0∞} (hη1 : η < 1) (hR : ∀ i, MeasurableSet (R i))
    (hfin : ∀ i, μ (R i) ≠ ⊤) (hcar : carlesonConst μ R ≠ ⊤)
    (hM : M ≠ ⊤) (hrwt : HasMaximalRWT μ R η M) :
    ∃ N : ℕ, 1 ≤ N ∧
      (N : ℝ≥0∞) ≤ 1 + 4 * M * carlesonConst μ R ∧
      ∃ c : ι → Fin N, ∀ b : Fin N,
        carlesonConst μ (fun k : {i : ι // c i = b} ↦ R k.1) ≤ 2 * (1 - η)⁻¹ := by
  obtain ⟨hγ0, hγ_lt, hγ_top, hratio, hinv_eq⟩ := half_one_sub_params hη1
  obtain ⟨N, hN1, hN_le, c, hc⟩ := split_theorem hR hfin hcar hM hrwt hγ0 hγ_lt
  rw [hratio M] at hN_le
  refine ⟨N, hN1, hN_le, c, fun b ↦ ?_⟩
  rw [← hinv_eq]
  exact carlesonConst_le_inv_of_isSparse
    (fun k : {i : ι // c i = b} ↦ hR k.1) (fun k : {i : ι // c i = b} ↦ hfin k.1)
    hγ0.ne' hγ_top (hc b).1

end CountableSplitting

end Papers.arxiv_2202_10267
