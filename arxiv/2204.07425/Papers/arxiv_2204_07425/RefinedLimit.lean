module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyo Hayashi, Hiroshi Hirai, Keiya Sakabe,
   "Finding Hall Blockers by Matrix Scaling", arXiv:2204.07425 (v2),
   https://arxiv.org/abs/2204.07425, DOI: https://doi.org/10.1287/moor.2022.0198. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Cover
public import Papers.arxiv_2204_07425.PolymatroidMinimizer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parametric Maximizer Chains and the Refined Sinkhorn Limit Theorem

Formalizes parametric optimization `(1 - λ) r(X) + λ c(Y)` over support-stable pairs, critical
parameters, the distributive lattice of maximizers at each critical parameter, maximal covering
chains, refined block-triangularization, exact scalability of refined diagonal blocks, and the
refined block-diagonal decomposition of `(M*, N*)` from Section 3 of Hayashi–Hirai–Sakabe,
*"Finding Hall Blockers by Matrix Scaling"* (`matrixscaling_rev.tex`,
`arXiv:2204.07425v2`, lines 1048–1124; `diagram1.pdf`). All
declarations are proved under standard Lean axioms.

## Main declarations & source correspondence

- `IsMaximizerStable`, `IsCriticalParam`, `isMaximizerStable_extremeRowSet_extremeColSet`,
  `isCriticalParam_extremeCritParam`, `isCriticalParam_iff_mem_range_extremeCritParam`: parametric
  optimization Eq. `(3.9)` (, `matrixscaling_rev.tex:1048-1057`).
- `MaximizerPair`, `instPartialOrderMaximizerPair`, `instDistribLatticeMaximizerPair`,
  `instFiniteMaximizerPair`, `botPair`, `topPair`, `isLeast_botPair`, `isGreatest_topPair`,
  `MaximizerPair.rowSet_subset_castSucc`, `MaximizerPair.succ_subset_rowSet`,
  `MaximizerPair.castSucc_subset_colSet`, `MaximizerPair.colSet_subset_succ`: distributive lattice
  of maximizers at each critical parameter (`matrixscaling_rev.tex:1071-1083`).
- `RefinedChain`, `exists_refinedChain`, `refinedRowBlock`, `refinedColBlock`,
  `refinedRowBlock_nonempty`, `refinedColBlock_nonempty`, `pairwise_disjoint_refinedRowBlock`,
  `biUnion_refinedRowBlock_eq_extremeRowBlock`, `pairwise_disjoint_refinedColBlock`,
  `biUnion_refinedColBlock_eq_extremeColBlock`, `refinedBlock_lowerLeft_zero`,
  `sum_refinedColBlock_mul_eq`: maximal chains and refined block partitions Eq. `(3.10)`
  (, `matrixscaling_rev.tex:1085-1100`).
- `refinedBlock_exactScalable`, `refinedBlockScaling`,
  `exists_isDiagonalScaling_refinedBlockScaling`, `hasMarginals_refinedBlockScaling`,
  `refinedBlockScaling_unique`: Lemma `3.5` (`matrixscaling_rev.tex:1102-1113`), exact diagonal
  block scalability.
- `sinkhornLimit_refined_offDiag_zero`, `sinkhornLimit_refined_diagBlock_eq`: Theorem `3.6`
  (, `matrixscaling_rev.tex:1117-1124`).
-/

public section

namespace Papers.arxiv_2204_07425

open Filter Matrix
open scoped Topology

private lemma mem_convSupportStable_of_isSupportStable {ι κ : Type*} {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} {X : Finset ι} {Y : Finset κ} (h : IsSupportStable A X Y) :
    stablePoint r c X Y ∈ convSupportStable A r c := by
  rw [convSupportStable_def]
  exact subset_convexHull ℝ _ (mem_stablePointSet_iff.mpr ⟨X, Y, h, rfl⟩)

private lemma eq_of_subset_of_sum_le {α : Type*} {S T : Finset α} {f : α → ℝ} (hf : ∀ x, 0 < f x)
    (hST : S ⊆ T) (hle : ∑ x ∈ T, f x ≤ ∑ x ∈ S, f x) : S = T :=
  Finset.Subset.antisymm hST fun x hx ↦ by_contra fun hxS ↦
    (Finset.sum_lt_sum_of_subset hST hx hxS (hf x) fun _ _ _ ↦ (hf _).le).not_ge hle

/-! ### Parametric optimization and critical parameters -/

section ParametricOpt
variable {ι κ : Type*}
/-- A support-stable pair `(X, Y)` maximizing `parametricObj r c lam` over all support-stable
pairs of `A`. -/
def IsMaximizerStable (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (lam : ℝ)
    (X : Finset ι) (Y : Finset κ) : Prop :=
  IsSupportStable A X Y ∧
    ∀ X' Y', IsSupportStable A X' Y' → parametricObj r c lam X' Y' ≤ parametricObj r c lam X Y
/-- Definitional equality for `IsMaximizerStable`. -/
theorem isMaximizerStable_def (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (lam : ℝ)
    (X : Finset ι) (Y : Finset κ) :
    IsMaximizerStable A r c lam X Y = (IsSupportStable A X Y ∧
      ∀ X' Y', IsSupportStable A X' Y' →
        parametricObj r c lam X' Y' ≤ parametricObj r c lam X Y) := by rfl
/-- Characterization of `IsMaximizerStable`. -/
@[simp, grind =] theorem isMaximizerStable_iff {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {lam : ℝ} {X : Finset ι} {Y : Finset κ} :
    IsMaximizerStable A r c lam X Y ↔ IsSupportStable A X Y ∧
      ∀ X' Y', IsSupportStable A X' Y' →
        parametricObj r c lam X' Y' ≤ parametricObj r c lam X Y := by rfl
/-- A parameter `lam ∈ [0, 1]` is critical if `parametricObj r c lam` has at least two distinct
support-stable maximizers. -/
def IsCriticalParam (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (lam : ℝ) : Prop :=
  lam ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ X₁ Y₁ X₂ Y₂, IsMaximizerStable A r c lam X₁ Y₁ ∧ IsMaximizerStable A r c lam X₂ Y₂ ∧
      (X₁ ≠ X₂ ∨ Y₁ ≠ Y₂)
/-- Definitional equality for `IsCriticalParam`. -/
theorem isCriticalParam_def (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (lam : ℝ) :
    IsCriticalParam A r c lam = (lam ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ X₁ Y₁ X₂ Y₂, IsMaximizerStable A r c lam X₁ Y₁ ∧ IsMaximizerStable A r c lam X₂ Y₂ ∧
        (X₁ ≠ X₂ ∨ Y₁ ≠ Y₂)) := by rfl
/-- Characterization of `IsCriticalParam`. -/
@[simp, grind =] theorem isCriticalParam_iff {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {lam : ℝ} : IsCriticalParam A r c lam ↔ lam ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ X₁ Y₁ X₂ Y₂, IsMaximizerStable A r c lam X₁ Y₁ ∧ IsMaximizerStable A r c lam X₂ Y₂ ∧
        (X₁ ≠ X₂ ∨ Y₁ ≠ Y₂) := by rfl
private lemma parametricObj_add_inter_union [DecidableEq ι] [DecidableEq κ] (r : ι → ℝ) (c : κ → ℝ)
    (lam : ℝ) (X₁ X₂ : Finset ι) (Y₁ Y₂ : Finset κ) :
    parametricObj r c lam (X₁ ∩ X₂) (Y₁ ∪ Y₂) + parametricObj r c lam (X₁ ∪ X₂) (Y₁ ∩ Y₂) =
      parametricObj r c lam X₁ Y₁ + parametricObj r c lam X₂ Y₂ := by
  simp only [parametricObj_apply]
  calc (1 - lam) * ∑ i ∈ X₁ ∩ X₂, r i + lam * ∑ j ∈ Y₁ ∪ Y₂, c j +
        ((1 - lam) * ∑ i ∈ X₁ ∪ X₂, r i + lam * ∑ j ∈ Y₁ ∩ Y₂, c j)
      = (1 - lam) * (∑ i ∈ X₁ ∪ X₂, r i + ∑ i ∈ X₁ ∩ X₂, r i) +
        lam * (∑ j ∈ Y₁ ∪ Y₂, c j + ∑ j ∈ Y₁ ∩ Y₂, c j) := by ring
    _ = (1 - lam) * (∑ i ∈ X₁, r i + ∑ i ∈ X₂, r i) +
        lam * (∑ j ∈ Y₁, c j + ∑ j ∈ Y₂, c j) := by
        rw [Finset.sum_union_inter, Finset.sum_union_inter]
    _ = _ := by ring
/-- Uncrossing maximizers via row intersection and column union preserves optimality. -/
theorem IsMaximizerStable.inter_union [DecidableEq ι] [DecidableEq κ] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} {lam : ℝ} {X₁ X₂ : Finset ι} {Y₁ Y₂ : Finset κ}
    (h₁ : IsMaximizerStable A r c lam X₁ Y₁) (h₂ : IsMaximizerStable A r c lam X₂ Y₂) :
    IsMaximizerStable A r c lam (X₁ ∩ X₂) (Y₁ ∪ Y₂) := by
  have hiu := h₁.1.inter_union h₂.1; have hui := h₁.1.union_inter h₂.1
  have hadd := parametricObj_add_inter_union r c lam X₁ X₂ Y₁ Y₂
  have hle2 := h₂.2 _ _ hui
  exact ⟨hiu, fun X' Y' h' ↦ (h₁.2 X' Y' h').trans (by linarith)⟩
/-- Uncrossing maximizers via row union and column intersection preserves optimality. -/
theorem IsMaximizerStable.union_inter [DecidableEq ι] [DecidableEq κ] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} {lam : ℝ} {X₁ X₂ : Finset ι} {Y₁ Y₂ : Finset κ}
    (h₁ : IsMaximizerStable A r c lam X₁ Y₁) (h₂ : IsMaximizerStable A r c lam X₂ Y₂) :
    IsMaximizerStable A r c lam (X₁ ∪ X₂) (Y₁ ∩ Y₂) := by
  have hiu := h₁.1.inter_union h₂.1; have hui := h₁.1.union_inter h₂.1
  have hadd := parametricObj_add_inter_union r c lam X₁ X₂ Y₁ Y₂
  have hle1 := h₁.2 _ _ hiu
  exact ⟨hui, fun X' Y' h' ↦ (h₂.2 X' Y' h').trans (by linarith)⟩
end ParametricOpt

section CriticalParamChar
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
  {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
  (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
  (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
include hA_row hA_col hr hc
/-- Both adjacent extreme support-stable pairs `(X_k, Y_k)` and `(X_{k+1}, Y_{k+1})` maximize
`parametricObj r c (extremeCritParam A r c k)`. -/
theorem isMaximizerStable_extremeRowSet_extremeColSet (k : Fin (extremeCount A r c)) :
    IsMaximizerStable A r c (extremeCritParam A r c k)
        (extremeRowSet A r c k.castSucc) (extremeColSet A r c k.castSucc) ∧
      IsMaximizerStable A r c (extremeCritParam A r c k)
        (extremeRowSet A r c k.succ) (extremeColSet A r c k.succ) := by
  have hsp m := stablePoint_extremeRowSet_extremeColSet hA_row hA_col hr hc m
  have hex m := isExtremeStable_iff.mp (isExtremeStable_extremeRowSet_extremeColSet
    hA_row hA_col hr hc m)
  have hseg {z} (hz : z ∈ convSupportStable A r c) :=
    mem_segment_iff_eq_max_at_extremeCritParam hA_row hA_col hr hc k hz
  have h1_eq : parametricObj r c (extremeCritParam A r c k)
        (extremeRowSet A r c k.succ) (extremeColSet A r c k.succ) =
      parametricObj r c (extremeCritParam A r c k)
        (extremeRowSet A r c k.castSucc) (extremeColSet A r c k.castSucc) := by
    have hmem1 : extremePointSeq A r c k.succ ∈ convSupportStable A r c :=
      extremePoints_subset (mem_extremePointFinset_iff.mp
        (extremePointSeq_mem hA_row hA_col hr hc k.succ)).2
    have heq := (hseg hmem1).2.mpr (right_mem_segment ℝ _ _)
    simpa only [parametricObj_apply, ← hsp k.castSucc, ← hsp k.succ, stablePoint_apply] using heq
  have hle0 : ∀ X' Y', IsSupportStable A X' Y' →
      parametricObj r c (extremeCritParam A r c k) X' Y' ≤
        parametricObj r c (extremeCritParam A r c k)
          (extremeRowSet A r c k.castSucc) (extremeColSet A r c k.castSucc) := fun X' Y' hX'Y' ↦ by
    have hle := (hseg (mem_convSupportStable_of_isSupportStable hX'Y')).1
    simpa only [parametricObj_apply, ← hsp k.castSucc, stablePoint_apply] using hle
  exact ⟨⟨(hex k.castSucc).1, hle0⟩, ⟨(hex k.succ).1, fun X' Y' h' ↦ (hle0 X' Y' h').trans_eq
    h1_eq.symm⟩⟩
/-- Every `extremeCritParam A r c k` is a critical parameter. -/
theorem isCriticalParam_extremeCritParam (k : Fin (extremeCount A r c)) :
    IsCriticalParam A r c (extremeCritParam A r c k) := by
  have hmem := extremeCritParam_mem_Ioo hA_row hA_col hr hc k
  have hmax := isMaximizerStable_extremeRowSet_extremeColSet hA_row hA_col hr hc k
  exact ⟨⟨hmem.1.le, hmem.2.le⟩, _, _, _, _, hmax.1, hmax.2,
    Or.inl (strictAnti_extremeRowSet hA_row hA_col hr hc (@Fin.castSucc_lt_succ _ k)).ne'⟩
/-- A parameter `lam` is critical if and only if it belongs to `Set.range (extremeCritParam A r c)`.
-/
theorem isCriticalParam_iff_mem_range_extremeCritParam {lam : ℝ} :
    IsCriticalParam A r c lam ↔ lam ∈ Set.range (extremeCritParam A r c) := by
  refine ⟨fun ⟨hlam, X₁, Y₁, X₂, Y₂, hm₁, hm₂, hne⟩ ↦ ?_,
    fun ⟨k, hk⟩ ↦ hk ▸ isCriticalParam_extremeCritParam hA_row hA_col hr hc k⟩
  by_contra hnot; classical
  let S := Finset.univ.filter fun k : Fin (extremeCount A r c) ↦ extremeCritParam A r c k < lam
  have hex : ∃ i : Fin (extremeCount A r c + 1),
      (∀ h : 0 < i.1, extremeCritParam A r c ⟨i.1 - 1, by omega⟩ < lam) ∧
      (∀ h : i.1 < extremeCount A r c, lam < extremeCritParam A r c ⟨i.1, h⟩) := by
    by_cases hS : S.Nonempty
    · let k := S.max' hS
      refine ⟨k.succ, fun _ ↦ (Finset.mem_filter.mp (S.max'_mem hS)).2, fun h1 ↦
        lt_of_le_of_ne (not_lt.mp fun hlt ↦ (Nat.lt_succ_self k.1).not_ge (Fin.le_def.mp
          (Finset.le_max' S ⟨k.succ.1, h1⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))))
        fun heq ↦ hnot ⟨⟨k.succ.1, h1⟩, heq.symm⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨0, fun h ↦ absurd h (Nat.not_lt_zero _), fun h1 ↦
        lt_of_le_of_ne (not_lt.mp fun hlt ↦ ?_) fun heq ↦ hnot ⟨⟨0, h1⟩, heq.symm⟩⟩
      exact Finset.notMem_empty (⟨0, h1⟩ : Fin (extremeCount A r c))
        (hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  obtain ⟨i, hprev, hnext⟩ := hex
  have huniq {X Y} (hm : IsMaximizerStable A r c lam X Y) :
      X = extremeRowSet A r c i ∧ Y = extremeColSet A r c i := by
    have hsp := stablePoint_extremeRowSet_extremeColSet hA_row hA_col hr hc i
    have hex_i := isExtremeStable_extremeRowSet_extremeColSet hA_row hA_col hr hc i
    have hpt : stablePoint r c X Y = extremePointSeq A r c i := by
      by_contra hne_pt
      have hlt := unique_max_between_extremeCritParam hA_row hA_col hr hc hlam.2 hprev hnext
        (mem_convSupportStable_of_isSupportStable hm.1) hne_pt
      have hle := hm.2 _ _ (isExtremeStable_iff.mp hex_i).1
      simp only [parametricObj_apply, ← hsp, stablePoint_apply] at hle hlt; linarith
    have hex_xy : IsExtremeStable A r c X Y := isExtremeStable_iff.mpr ⟨hm.1, hpt.symm ▸
      mem_extremePointFinset_iff.mp (extremePointSeq_mem hA_row hA_col hr hc i)⟩
    exact extreme_stable_injective hr hc hex_xy hex_i (hpt.trans hsp.symm)
  obtain ⟨hX₁, hY₁⟩ := huniq hm₁; obtain ⟨hX₂, hY₂⟩ := huniq hm₂
  exact hne.elim (fun h ↦ h (hX₁.trans hX₂.symm)) (fun h ↦ h (hY₁.trans hY₂.symm))
end CriticalParamChar

/-! ### Distributive lattice `MaximizerPair A r c k` -/

section MaximizerLattice
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- A support-stable pair maximizing `parametricObj r c (extremeCritParam A r c k)`. -/
@[ext] structure MaximizerPair (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (k : Fin (extremeCount A r c)) where
  /-- Row subset of the maximizer pair. -/
  rowSet : Finset ι
  /-- Column subset of the maximizer pair. -/
  colSet : Finset κ
  /-- Support-stability and parametric optimality at `extremeCritParam A r c k`. -/
  isMaximizer : IsMaximizerStable A r c (extremeCritParam A r c k) rowSet colSet
/-- Every `MaximizerPair` is support-stable. -/
theorem MaximizerPair.isSupportStable {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} (p : MaximizerPair A r c k) :
    IsSupportStable A p.rowSet p.colSet := p.isMaximizer.1
/-- Partial order on `MaximizerPair A r c k`: `p ≤ q ↔ q.rowSet ⊆ p.rowSet ∧ p.colSet ⊆ q.colSet`.
-/
instance instPartialOrderMaximizerPair {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} : PartialOrder (MaximizerPair A r c k) where
  le p q := q.rowSet ⊆ p.rowSet ∧ p.colSet ⊆ q.colSet
  le_refl _ := ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ :=
    MaximizerPair.ext (Finset.Subset.antisymm h₂.1 h₁.1) (Finset.Subset.antisymm h₁.2 h₂.2)
/-- Order characterization on `MaximizerPair A r c k`. -/
@[simp, grind =] theorem MaximizerPair.le_iff {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} {p q : MaximizerPair A r c k} :
    p ≤ q ↔ q.rowSet ⊆ p.rowSet ∧ p.colSet ⊆ q.colSet := by rfl
/-- Distributive lattice structure on `MaximizerPair A r c k`. -/
instance instDistribLatticeMaximizerPair [DecidableEq ι] [DecidableEq κ] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} {k : Fin (extremeCount A r c)} :
    DistribLattice (MaximizerPair A r c k) where
  toPartialOrder := instPartialOrderMaximizerPair
  sup p q := ⟨p.rowSet ∩ q.rowSet, p.colSet ∪ q.colSet, p.isMaximizer.inter_union q.isMaximizer⟩
  le_sup_left _ _ := ⟨Finset.inter_subset_left, Finset.subset_union_left⟩
  le_sup_right _ _ := ⟨Finset.inter_subset_right, Finset.subset_union_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨Finset.subset_inter h₁.1 h₂.1, Finset.union_subset h₁.2 h₂.2⟩
  inf p q := ⟨p.rowSet ∪ q.rowSet, p.colSet ∩ q.colSet, p.isMaximizer.union_inter q.isMaximizer⟩
  inf_le_left _ _ := ⟨Finset.subset_union_left, Finset.inter_subset_left⟩
  inf_le_right _ _ := ⟨Finset.subset_union_right, Finset.inter_subset_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨Finset.union_subset h₁.1 h₂.1, Finset.subset_inter h₁.2 h₂.2⟩
  le_sup_inf p q s := ⟨by
      change p.rowSet ∩ (q.rowSet ∪ s.rowSet) ⊆ (p.rowSet ∩ q.rowSet) ∪ (p.rowSet ∩ s.rowSet)
      rw [Finset.inter_union_distrib_left], by
      change (p.colSet ∪ q.colSet) ∩ (p.colSet ∪ s.colSet) ⊆ p.colSet ∪ (q.colSet ∩ s.colSet)
      rw [Finset.union_inter_distrib_left]⟩
/-- Row set of `p ⊔ q` in `MaximizerPair A r c k`. -/
@[simp, grind =] theorem MaximizerPair.sup_rowSet [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {k : Fin (extremeCount A r c)}
    (p q : MaximizerPair A r c k) : (p ⊔ q).rowSet = p.rowSet ∩ q.rowSet := by rfl
/-- Column set of `p ⊔ q` in `MaximizerPair A r c k`. -/
@[simp, grind =] theorem MaximizerPair.sup_colSet [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {k : Fin (extremeCount A r c)}
    (p q : MaximizerPair A r c k) : (p ⊔ q).colSet = p.colSet ∪ q.colSet := by rfl
/-- Row set of `p ⊓ q` in `MaximizerPair A r c k`. -/
@[simp, grind =] theorem MaximizerPair.inf_rowSet [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {k : Fin (extremeCount A r c)}
    (p q : MaximizerPair A r c k) : (p ⊓ q).rowSet = p.rowSet ∪ q.rowSet := by rfl
/-- Column set of `p ⊓ q` in `MaximizerPair A r c k`. -/
@[simp, grind =] theorem MaximizerPair.inf_colSet [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {k : Fin (extremeCount A r c)}
    (p q : MaximizerPair A r c k) : (p ⊓ q).colSet = p.colSet ∩ q.colSet := by rfl
/-- `MaximizerPair A r c k` is finite whenever `ι` and `κ` are finite. -/
instance instFiniteMaximizerPair {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} : Finite (MaximizerPair A r c k) :=
  Finite.of_injective (fun p : MaximizerPair A r c k ↦ (p.rowSet, p.colSet))
    fun _ _ h ↦ MaximizerPair.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

section LatticeBounds
variable [Nonempty ι] {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
  (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
  (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
include hA_row hA_col hr hc
/-- Least element `(X_{k.castSucc}, Y_{k.castSucc})` of `MaximizerPair A r c k`. -/
noncomputable def botPair (k : Fin (extremeCount A r c)) : MaximizerPair A r c k :=
  ⟨extremeRowSet A r c k.castSucc, extremeColSet A r c k.castSucc,
    (isMaximizerStable_extremeRowSet_extremeColSet hA_row hA_col hr hc k).1⟩
/-- Greatest element `(X_{k.succ}, Y_{k.succ})` of `MaximizerPair A r c k`. -/
noncomputable def topPair (k : Fin (extremeCount A r c)) : MaximizerPair A r c k :=
  ⟨extremeRowSet A r c k.succ, extremeColSet A r c k.succ,
    (isMaximizerStable_extremeRowSet_extremeColSet hA_row hA_col hr hc k).2⟩
/-- Row set of `botPair`. -/
@[simp, grind =] theorem botPair_rowSet (k : Fin (extremeCount A r c)) :
    (botPair hA_row hA_col hr hc k).rowSet = extremeRowSet A r c k.castSucc := by rfl
/-- Column set of `botPair`. -/
@[simp, grind =] theorem botPair_colSet (k : Fin (extremeCount A r c)) :
    (botPair hA_row hA_col hr hc k).colSet = extremeColSet A r c k.castSucc := by rfl
/-- Row set of `topPair`. -/
@[simp, grind =] theorem topPair_rowSet (k : Fin (extremeCount A r c)) :
    (topPair hA_row hA_col hr hc k).rowSet = extremeRowSet A r c k.succ := by rfl
/-- Column set of `topPair`. -/
@[simp, grind =] theorem topPair_colSet (k : Fin (extremeCount A r c)) :
    (topPair hA_row hA_col hr hc k).colSet = extremeColSet A r c k.succ := by rfl
private lemma maximizerPair_weight_bounds {k : Fin (extremeCount A r c)}
    (p : MaximizerPair A r c k) :
    (∑ i ∈ extremeRowSet A r c k.succ, r i ≤ ∑ i ∈ p.rowSet, r i ∧
      ∑ i ∈ p.rowSet, r i ≤ ∑ i ∈ extremeRowSet A r c k.castSucc, r i) ∧
    (∑ j ∈ extremeColSet A r c k.castSucc, c j ≤ ∑ j ∈ p.colSet, c j ∧
      ∑ j ∈ p.colSet, c j ≤ ∑ j ∈ extremeColSet A r c k.succ, c j) := by
  have hsp m := stablePoint_extremeRowSet_extremeColSet hA_row hA_col hr hc m
  have hbot := (isMaximizerStable_extremeRowSet_extremeColSet hA_row hA_col hr hc k).1
  have heq : parametricObj r c (extremeCritParam A r c k) p.rowSet p.colSet =
      parametricObj r c (extremeCritParam A r c k)
        (extremeRowSet A r c k.castSucc) (extremeColSet A r c k.castSucc) :=
    le_antisymm (hbot.2 _ _ p.isSupportStable) (p.isMaximizer.2 _ _ hbot.1)
  have hseg := (mem_segment_iff_eq_max_at_extremeCritParam hA_row hA_col hr hc k
    (mem_convSupportStable_of_isSupportStable p.isSupportStable)).2.mp
    (by simpa only [parametricObj_apply, ← hsp k.castSucc, stablePoint_apply] using heq)
  obtain ⟨a, b, ha, hb, hab, hz⟩ := hseg
  have h1 := congrArg Prod.fst hz; have h2 := congrArg Prod.snd hz
  have hfst := (strictAnti_fst_extremePointSeq hA_row hA_col hr hc (@Fin.castSucc_lt_succ _ k)).le
  have hsnd := (strictMono_snd_extremePointSeq hA_row hA_col hr hc (@Fin.castSucc_lt_succ _ k)).le
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    ← hsp k.castSucc, ← hsp k.succ, stablePoint_apply] at h1 h2 hfst hsnd
  have hr0 : a * ∑ i ∈ extremeRowSet A r c k.castSucc, r i +
      b * ∑ i ∈ extremeRowSet A r c k.castSucc, r i =
      ∑ i ∈ extremeRowSet A r c k.castSucc, r i := by rw [← add_mul, hab, one_mul]
  have hr1 : a * ∑ i ∈ extremeRowSet A r c k.succ, r i +
      b * ∑ i ∈ extremeRowSet A r c k.succ, r i =
      ∑ i ∈ extremeRowSet A r c k.succ, r i := by rw [← add_mul, hab, one_mul]
  have hc0 : a * ∑ j ∈ extremeColSet A r c k.castSucc, c j +
      b * ∑ j ∈ extremeColSet A r c k.castSucc, c j =
      ∑ j ∈ extremeColSet A r c k.castSucc, c j := by rw [← add_mul, hab, one_mul]
  have hc1 : a * ∑ j ∈ extremeColSet A r c k.succ, c j +
      b * ∑ j ∈ extremeColSet A r c k.succ, c j =
      ∑ j ∈ extremeColSet A r c k.succ, c j := by rw [← add_mul, hab, one_mul]
  have ha1 := mul_le_mul_of_nonneg_left hfst ha
  have hb1 := mul_le_mul_of_nonneg_left hfst hb
  have ha2 := mul_le_mul_of_nonneg_left hsnd ha
  have hb2 := mul_le_mul_of_nonneg_left hsnd hb
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
/-- Every maximizer at `k` has row set contained in `extremeRowSet A r c k.castSucc`. -/
theorem MaximizerPair.rowSet_subset_castSucc {k : Fin (extremeCount A r c)}
    (p : MaximizerPair A r c k) : p.rowSet ⊆ extremeRowSet A r c k.castSucc := by
  classical
  have hle := (maximizerPair_weight_bounds hA_row hA_col hr hc
    (p ⊓ botPair hA_row hA_col hr hc k)).1.2
  rw [MaximizerPair.inf_rowSet, botPair_rowSet] at hle
  exact Finset.subset_union_left.trans
    (eq_of_subset_of_sum_le hr Finset.subset_union_right hle).symm.subset
/-- Every maximizer at `k` has row set containing `extremeRowSet A r c k.succ`. -/
theorem MaximizerPair.succ_subset_rowSet {k : Fin (extremeCount A r c)}
    (p : MaximizerPair A r c k) : extremeRowSet A r c k.succ ⊆ p.rowSet := by
  classical
  have hle := (maximizerPair_weight_bounds hA_row hA_col hr hc
    (p ⊔ topPair hA_row hA_col hr hc k)).1.1
  rw [MaximizerPair.sup_rowSet, topPair_rowSet] at hle
  exact (eq_of_subset_of_sum_le hr Finset.inter_subset_right hle).symm.subset.trans
    Finset.inter_subset_left
/-- Every maximizer at `k` has column set containing `extremeColSet A r c k.castSucc`. -/
theorem MaximizerPair.castSucc_subset_colSet {k : Fin (extremeCount A r c)}
    (p : MaximizerPair A r c k) : extremeColSet A r c k.castSucc ⊆ p.colSet := by
  classical
  have hle := (maximizerPair_weight_bounds hA_row hA_col hr hc
    (p ⊓ botPair hA_row hA_col hr hc k)).2.1
  rw [MaximizerPair.inf_colSet, botPair_colSet] at hle
  exact (eq_of_subset_of_sum_le hc Finset.inter_subset_right hle).symm.subset.trans
    Finset.inter_subset_left
/-- Every maximizer at `k` has column set contained in `extremeColSet A r c k.succ`. -/
theorem MaximizerPair.colSet_subset_succ {k : Fin (extremeCount A r c)}
    (p : MaximizerPair A r c k) : p.colSet ⊆ extremeColSet A r c k.succ := by
  classical
  have hle := (maximizerPair_weight_bounds hA_row hA_col hr hc
    (p ⊔ topPair hA_row hA_col hr hc k)).2.2
  rw [MaximizerPair.sup_colSet, topPair_colSet] at hle
  exact Finset.subset_union_left.trans
    (eq_of_subset_of_sum_le hc Finset.subset_union_right hle).symm.subset
/-- `botPair` is below every element of `MaximizerPair A r c k`. -/
theorem botPair_le {k : Fin (extremeCount A r c)} (p : MaximizerPair A r c k) :
    botPair hA_row hA_col hr hc k ≤ p :=
  ⟨p.rowSet_subset_castSucc hA_row hA_col hr hc, p.castSucc_subset_colSet hA_row hA_col hr hc⟩
/-- Every element of `MaximizerPair A r c k` is below `topPair`. -/
theorem le_topPair {k : Fin (extremeCount A r c)} (p : MaximizerPair A r c k) :
    p ≤ topPair hA_row hA_col hr hc k :=
  ⟨p.succ_subset_rowSet hA_row hA_col hr hc, p.colSet_subset_succ hA_row hA_col hr hc⟩
/-- `botPair` is the least element of `MaximizerPair A r c k`. -/
theorem isLeast_botPair (k : Fin (extremeCount A r c)) :
    IsLeast Set.univ (botPair hA_row hA_col hr hc k) :=
  ⟨Set.mem_univ _, fun p _ ↦ botPair_le hA_row hA_col hr hc p⟩
/-- `topPair` is the greatest element of `MaximizerPair A r c k`. -/
theorem isGreatest_topPair (k : Fin (extremeCount A r c)) :
    IsGreatest Set.univ (topPair hA_row hA_col hr hc k) :=
  ⟨Set.mem_univ _, fun p _ ↦ le_topPair hA_row hA_col hr hc p⟩
/-- `botPair < topPair` strictly in `MaximizerPair A r c k`. -/
theorem botPair_lt_topPair (k : Fin (extremeCount A r c)) :
    botPair hA_row hA_col hr hc k < topPair hA_row hA_col hr hc k :=
  lt_of_le_of_ne (botPair_le hA_row hA_col hr hc _) fun h ↦
    (strictAnti_extremeRowSet hA_row hA_col hr hc (@Fin.castSucc_lt_succ _ k)).ne'
      (congrArg MaximizerPair.rowSet h)
private lemma maximizerPair_sdiff_ratio {k : Fin (extremeCount A r c)} [DecidableEq ι]
    [DecidableEq κ] {p q : MaximizerPair A r c k} (hle : p ≤ q) :
    (∑ i ∈ p.rowSet \ q.rowSet, r i) / extremeRowWeight A r c k =
      (∑ j ∈ q.colSet \ p.colSet, c j) / extremeColWeight A r c k := by
  have heq : parametricObj r c (extremeCritParam A r c k) p.rowSet p.colSet =
      parametricObj r c (extremeCritParam A r c k) q.rowSet q.colSet :=
    le_antisymm (q.isMaximizer.2 _ _ p.isSupportStable) (p.isMaximizer.2 _ _ q.isSupportStable)
  rw [parametricObj_apply, parametricObj_apply, extremeCritParam_eq hA_row hA_col hr hc k] at heq
  have hRk := extremeRowWeight_pos hA_row hA_col hr hc k
  have hCk := extremeColWeight_pos hA_row hA_col hr hc k
  have hsum_r := Finset.sum_sdiff hle.1 (f := r); have hsum_c := Finset.sum_sdiff hle.2 (f := c)
  have hpos : extremeRowWeight A r c k + extremeColWeight A r c k ≠ 0 := (add_pos hRk hCk).ne'
  field_simp [hpos] at heq
  rw [add_sub_cancel_left, ← hsum_r, ← hsum_c, mul_add, mul_add] at heq
  rw [div_eq_div_iff hRk.ne' hCk.ne']; linarith
private lemma maximizerPair_ssubset_of_lt {k : Fin (extremeCount A r c)}
    {p q : MaximizerPair A r c k} (hlt : p < q) :
    q.rowSet ⊂ p.rowSet ∧ p.colSet ⊂ q.colSet := by
  classical
  have hle := hlt.le; have hrat := maximizerPair_sdiff_ratio hA_row hA_col hr hc hle
  have hRk := extremeRowWeight_pos hA_row hA_col hr hc k
  have hCk := extremeColWeight_pos hA_row hA_col hr hc k
  have hne : q.rowSet ≠ p.rowSet ∨ p.colSet ≠ q.colSet := by
    by_contra! h; exact hlt.ne (MaximizerPair.ext h.1.symm h.2)
  have hne_both : (p.rowSet \ q.rowSet).Nonempty ∧ (q.colSet \ p.colSet).Nonempty := by
    rcases hne with hnr | hnc
    · have hsr : (p.rowSet \ q.rowSet).Nonempty :=
        Finset.sdiff_nonempty.mpr fun h ↦ hnr (Finset.Subset.antisymm hle.1 h)
      have hpos : 0 < (∑ j ∈ q.colSet \ p.colSet, c j) / extremeColWeight A r c k :=
        hrat ▸ div_pos (Finset.sum_pos (fun i _ ↦ hr i) hsr) hRk
      exact ⟨hsr, Finset.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hpos⟩
    · have hsc : (q.colSet \ p.colSet).Nonempty :=
        Finset.sdiff_nonempty.mpr fun h ↦ hnc (Finset.Subset.antisymm hle.2 h)
      have hpos : 0 < (∑ i ∈ p.rowSet \ q.rowSet, r i) / extremeRowWeight A r c k :=
        hrat.symm ▸ div_pos (Finset.sum_pos (fun j _ ↦ hc j) hsc) hCk
      exact ⟨Finset.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hpos, hsc⟩
  exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hle.1, fun h ↦ by simp [h] at hne_both⟩,
    Finset.ssubset_iff_subset_ne.mpr ⟨hle.2, fun h ↦ by simp [h] at hne_both⟩⟩
end LatticeBounds
end MaximizerLattice

/-! ### Maximal `CovBy`-chains and refined block partitions -/

section RefinedChains
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- A maximal `CovBy`-chain in `MaximizerPair A r c k` from `(X_k, Y_k)` to `(X_{k+1}, Y_{k+1})`.
-/
structure RefinedChain (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (k : Fin (extremeCount A r c)) where
  /-- Number of covering steps (refined blocks) in the chain. -/
  len : ℕ
  /-- The chain has at least one step. -/
  hlen : 1 ≤ len
  /-- Increasing sequence of maximizer pairs along the chain. -/
  seq : Fin (len + 1) → MaximizerPair A r c k
  /-- Row set at the initial endpoint equals `extremeRowSet A r c k.castSucc`. -/
  rowSet_zero : (seq 0).rowSet = extremeRowSet A r c k.castSucc
  /-- Column set at the initial endpoint equals `extremeColSet A r c k.castSucc`. -/
  colSet_zero : (seq 0).colSet = extremeColSet A r c k.castSucc
  /-- Row set at the final endpoint equals `extremeRowSet A r c k.succ`. -/
  rowSet_last : (seq (Fin.last len)).rowSet = extremeRowSet A r c k.succ
  /-- Column set at the final endpoint equals `extremeColSet A r c k.succ`. -/
  colSet_last : (seq (Fin.last len)).colSet = extremeColSet A r c k.succ
  /-- Each consecutive step is a covering relation in `MaximizerPair A r c k`. -/
  covBy_step : ∀ a : Fin len, CovBy (seq a.castSucc) (seq a.succ)
private lemma exists_covBy_chain_of_lt {α : Type*} [PartialOrder α] [Finite α]
    {a b : α} (hab : a < b) : ∃ (n : ℕ) (_ : 1 ≤ n) (f : Fin (n + 1) → α),
      f 0 = a ∧ f (Fin.last n) = b ∧ ∀ i : Fin n, CovBy (f i.castSucc) (f i.succ) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  suffices ∀ (m : ℕ) (a b : α), a < b →
      (Finset.univ.filter fun x : α ↦ a < x ∧ x ≤ b).card = m →
      ∃ (n : ℕ) (_ : 1 ≤ n) (f : Fin (n + 1) → α),
        f 0 = a ∧ f (Fin.last n) = b ∧ ∀ i : Fin n, CovBy (f i.castSucc) (f i.succ) from
    this _ a b hab rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a b hab hm
    let S := Finset.univ.filter fun x : α ↦ a < x ∧ x ≤ b
    obtain ⟨c, hcS, hmin⟩ := S.exists_minimal ⟨b, Finset.mem_filter.mpr
      ⟨Finset.mem_univ b, hab, le_rfl⟩⟩
    have ⟨hac, hcb⟩ := (Finset.mem_filter.mp hcS).2
    have hcov : CovBy a c := ⟨hac, fun y hay hyc ↦
      (hmin (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hay, hyc.le.trans hcb⟩) hyc.le).not_gt
        hyc⟩
    rcases eq_or_ne c b with rfl | hne
    · exact ⟨1, le_rfl, ![a, c], rfl, rfl, fun i ↦ by fin_cases i; exact hcov⟩
    · have hlt_cb : c < b := lt_of_le_of_ne hcb hne
      let S' := Finset.univ.filter fun x : α ↦ c < x ∧ x ≤ b
      have hss : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨fun x hx ↦ let ⟨hcx, hxb⟩ := (Finset.mem_filter.mp hx).2
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hac.trans hcx, hxb⟩,
        fun heq ↦ (Finset.mem_filter.mp (heq ▸ hcS)).2.1.false⟩
      obtain ⟨n', hn', f', hf0, hflast, hfcov⟩ :=
        ih S'.card (hm ▸ Finset.card_lt_card hss) c b hlt_cb rfl
      refine ⟨n' + 1, by omega, Fin.cons a f', rfl,
        by rw [← Fin.succ_last, Fin.cons_succ]; exact hflast,
        fun i ↦ Fin.cases (by simpa [hf0] using hcov) (fun j ↦ hfcov j) i⟩
/-- Every critical parameter `k` admits a maximal `CovBy`-chain `RefinedChain A r c k`. -/
theorem exists_refinedChain [Nonempty ι] {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (k : Fin (extremeCount A r c)) :
    Nonempty (RefinedChain A r c k) := by
  obtain ⟨len, hlen, seq, h0, hlast, hcov⟩ :=
    exists_covBy_chain_of_lt (botPair_lt_topPair hA_row hA_col hr hc k)
  exact ⟨⟨len, hlen, seq, congrArg MaximizerPair.rowSet h0, congrArg MaximizerPair.colSet h0,
    congrArg MaximizerPair.rowSet hlast, congrArg MaximizerPair.colSet hlast, hcov⟩⟩
/-- Refined row block `I_{k, a} = (ch.seq a.castSucc).rowSet \ (ch.seq a.succ).rowSet`. -/
noncomputable def refinedRowBlock {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k) (a : Fin ch.len) : Finset ι := by
  classical exact (ch.seq a.castSucc).rowSet \ (ch.seq a.succ).rowSet
/-- Definitional equality for `refinedRowBlock`. -/
theorem refinedRowBlock_def {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k) (a : Fin ch.len) :
    refinedRowBlock ch a =
      (by classical exact (ch.seq a.castSucc).rowSet \ (ch.seq a.succ).rowSet) := by rfl
/-- Membership characterization for `refinedRowBlock`. -/
@[simp, grind =] theorem mem_refinedRowBlock_iff {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} {ch : RefinedChain A r c k} {a : Fin ch.len} {i : ι} :
    i ∈ refinedRowBlock ch a ↔
      i ∈ (ch.seq a.castSucc).rowSet ∧ i ∉ (ch.seq a.succ).rowSet := by
  classical rw [refinedRowBlock_def, Finset.mem_sdiff]
/-- Refined column block `J_{k, a} = (ch.seq a.succ).colSet \ (ch.seq a.castSucc).colSet`. -/
noncomputable def refinedColBlock {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k) (a : Fin ch.len) : Finset κ := by
  classical exact (ch.seq a.succ).colSet \ (ch.seq a.castSucc).colSet
/-- Definitional equality for `refinedColBlock`. -/
theorem refinedColBlock_def {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k) (a : Fin ch.len) :
    refinedColBlock ch a =
      (by classical exact (ch.seq a.succ).colSet \ (ch.seq a.castSucc).colSet) := by rfl
/-- Membership characterization for `refinedColBlock`. -/
@[simp, grind =] theorem mem_refinedColBlock_iff {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} {ch : RefinedChain A r c k} {a : Fin ch.len} {j : κ} :
    j ∈ refinedColBlock ch a ↔
      j ∈ (ch.seq a.succ).colSet ∧ j ∉ (ch.seq a.castSucc).colSet := by
  classical rw [refinedColBlock_def, Finset.mem_sdiff]
/-- The sequence `ch.seq` along a `RefinedChain` is strictly increasing. -/
theorem RefinedChain.strictMono_seq {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k) : StrictMono ch.seq :=
  Fin.strictMono_iff_lt_succ.mpr fun a ↦ (ch.covBy_step a).lt
/-- Row sets along a `RefinedChain` are antitone. -/
theorem RefinedChain.antitone_rowSet {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k) :
    Antitone fun m ↦ (ch.seq m).rowSet := fun _ _ h ↦ (ch.strictMono_seq.monotone h).1
/-- Column sets along a `RefinedChain` are monotone. -/
theorem RefinedChain.monotone_colSet {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k) :
    Monotone fun m ↦ (ch.seq m).colSet := fun _ _ h ↦ (ch.strictMono_seq.monotone h).2
/-- Distinct refined row blocks within a chain are pairwise disjoint. -/
theorem pairwise_disjoint_refinedRowBlock {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k) :
    Pairwise (Function.onFun Disjoint (refinedRowBlock ch)) := fun _ _ hne ↦
  Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦ hne.lt_or_gt.elim
    (fun h ↦ (mem_refinedRowBlock_iff.mp hi₁).2 <|
      ch.antitone_rowSet (Nat.succ_le_of_lt h) (mem_refinedRowBlock_iff.mp hi₂).1)
    fun h ↦ (mem_refinedRowBlock_iff.mp hi₂).2 <|
      ch.antitone_rowSet (Nat.succ_le_of_lt h) (mem_refinedRowBlock_iff.mp hi₁).1
/-- Refined row blocks partition `extremeRowBlock A r c k`. -/
theorem biUnion_refinedRowBlock_eq_extremeRowBlock [DecidableEq ι] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k) :
    Finset.univ.biUnion (refinedRowBlock ch) = extremeRowBlock A r c k := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_refinedRowBlock_iff,
    mem_extremeRowBlock_iff, ← ch.rowSet_zero, ← ch.rowSet_last]
  refine ⟨fun ⟨_, hi0, hi1⟩ ↦ ⟨ch.antitone_rowSet (Fin.zero_le _) hi0,
      fun hl ↦ hi1 (ch.antitone_rowSet (Fin.le_last _) hl)⟩, fun ⟨h0, hlast⟩ ↦ ?_⟩
  let T := Finset.univ.filter fun m : Fin (ch.len + 1) ↦ i ∈ (ch.seq m).rowSet
  let p := T.max' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  have hp : i ∈ (ch.seq p).rowSet := (Finset.mem_filter.mp (T.max'_mem _)).2
  have hlt : p < Fin.last ch.len := (Fin.le_last p).lt_of_ne fun he ↦ hlast (he ▸ hp)
  exact ⟨⟨p.1, hlt⟩, hp, fun hs ↦ (@Fin.castSucc_lt_succ _ (⟨p.1, hlt⟩ : Fin ch.len)).not_ge
    (Finset.le_max' T _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))⟩
/-- Every refined row block is contained in `extremeRowBlock A r c k`. -/
theorem refinedRowBlock_subset_extremeRowBlock {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k) (a : Fin ch.len) :
    refinedRowBlock ch a ⊆ extremeRowBlock A r c k := by
  classical
  rw [← biUnion_refinedRowBlock_eq_extremeRowBlock ch]
  exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ a)
/-- Distinct refined column blocks within a chain are pairwise disjoint. -/
theorem pairwise_disjoint_refinedColBlock {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k) :
    Pairwise (Function.onFun Disjoint (refinedColBlock ch)) := fun _ _ hne ↦
  Finset.disjoint_left.mpr fun _ hj₁ hj₂ ↦ hne.lt_or_gt.elim
    (fun h ↦ (mem_refinedColBlock_iff.mp hj₂).2 <|
      ch.monotone_colSet (Nat.succ_le_of_lt h) (mem_refinedColBlock_iff.mp hj₁).1)
    fun h ↦ (mem_refinedColBlock_iff.mp hj₁).2 <|
      ch.monotone_colSet (Nat.succ_le_of_lt h) (mem_refinedColBlock_iff.mp hj₂).1
/-- Refined column blocks partition `extremeColBlock A r c k`. -/
theorem biUnion_refinedColBlock_eq_extremeColBlock [DecidableEq κ] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k) :
    Finset.univ.biUnion (refinedColBlock ch) = extremeColBlock A r c k := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_refinedColBlock_iff,
    mem_extremeColBlock_iff, ← ch.colSet_zero, ← ch.colSet_last]
  refine ⟨fun ⟨_, hj1, hj0⟩ ↦ ⟨ch.monotone_colSet (Fin.le_last _) hj1,
      fun h0 ↦ hj0 (ch.monotone_colSet (Fin.zero_le _) h0)⟩, fun ⟨hlast, h0⟩ ↦ ?_⟩
  let T := Finset.univ.filter fun m : Fin (ch.len + 1) ↦ j ∈ (ch.seq m).colSet
  let p := T.min' ⟨Fin.last ch.len, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩⟩
  have hp : j ∈ (ch.seq p).colSet := (Finset.mem_filter.mp (T.min'_mem _)).2
  have hpos : 0 < p.1 := Nat.pos_of_ne_zero fun he ↦ h0 ((Fin.ext he : p = 0) ▸ hp)
  let a : Fin ch.len := ⟨p.1 - 1, by omega⟩
  have has : a.succ = p := Fin.ext (by simp [a]; omega)
  exact ⟨a, has ▸ hp, fun hcs ↦ (@Fin.castSucc_lt_succ _ a).not_ge
    (has ▸ Finset.min'_le T a.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs⟩))⟩
/-- Every refined column block is contained in `extremeColBlock A r c k`. -/
theorem refinedColBlock_subset_extremeColBlock {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k) (a : Fin ch.len) :
    refinedColBlock ch a ⊆ extremeColBlock A r c k := by
  classical
  rw [← biUnion_refinedColBlock_eq_extremeColBlock ch]
  exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ a)
/-- Lower-left zero blocks within a single `RefinedChain`: `A i j = 0` for `a₂ < a₁`. -/
theorem refinedBlock_lowerLeft_zero_same {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k) {a₁ a₂ : Fin ch.len}
    (hlt : a₂ < a₁) {i : ι} (hi : i ∈ refinedRowBlock ch a₁) {j : κ}
    (hj : j ∈ refinedColBlock ch a₂) : A i j = 0 :=
  (isSupportStable_iff.mp (ch.seq a₂.succ).isSupportStable) i
    (ch.antitone_rowSet (Nat.succ_le_of_lt hlt) (mem_refinedRowBlock_iff.mp hi).1) j
    (mem_refinedColBlock_iff.mp hj).1

section RefinedStanding
variable [Nonempty ι] {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
  (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
  (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
include hA_row hA_col hr hc
/-- Every refined row block `refinedRowBlock ch a` is nonempty. -/
theorem refinedRowBlock_nonempty {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k)
    (a : Fin ch.len) : (refinedRowBlock ch a).Nonempty := by
  classical
  rw [refinedRowBlock_def]
  exact Finset.sdiff_nonempty.mpr
    (maximizerPair_ssubset_of_lt hA_row hA_col hr hc (ch.covBy_step a).lt).1.not_subset
/-- Every refined column block `refinedColBlock ch a` is nonempty. -/
theorem refinedColBlock_nonempty {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k)
    (a : Fin ch.len) : (refinedColBlock ch a).Nonempty := by
  classical
  rw [refinedColBlock_def]
  exact Finset.sdiff_nonempty.mpr
    (maximizerPair_ssubset_of_lt hA_row hA_col hr hc (ch.covBy_step a).lt).2.not_subset
/-- Lower-left zero blocks across any family of maximal chains `ch`:
`A i j = 0` whenever `k₂ < k₁` or `k₁ = k₂ ∧ a₂.1 < a₁.1`. -/
theorem refinedBlock_lowerLeft_zero (ch : ∀ k : Fin (extremeCount A r c), RefinedChain A r c k)
    {k₁ k₂ : Fin (extremeCount A r c)} {a₁ : Fin (ch k₁).len} {a₂ : Fin (ch k₂).len}
    (hlt : k₂ < k₁ ∨ (k₁ = k₂ ∧ a₂.1 < a₁.1))
    {i : ι} (hi : i ∈ refinedRowBlock (ch k₁) a₁)
    {j : κ} (hj : j ∈ refinedColBlock (ch k₂) a₂) : A i j = 0 := by
  rcases hlt with hk | ⟨rfl, ha⟩
  · exact extremeBlock_lowerLeft_zero hA_row hA_col hr hc hk
      (refinedRowBlock_subset_extremeRowBlock (ch k₁) a₁ hi)
      (refinedColBlock_subset_extremeColBlock (ch k₂) a₂ hj)
  · exact refinedBlock_lowerLeft_zero_same (ch k₁) (Fin.lt_def.mpr ha) hi hj
/-- Equal normalized block masses:
`(∑ i ∈ refinedRowBlock ch a, r i) / R_k = (∑ j ∈ refinedColBlock ch a, c j) / C_k`. -/
theorem sum_refinedColBlock_mul_eq {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k)
    (a : Fin ch.len) :
    (∑ i ∈ refinedRowBlock ch a, r i) / extremeRowWeight A r c k =
      (∑ j ∈ refinedColBlock ch a, c j) / extremeColWeight A r c k := by
  classical
  rw [refinedRowBlock_def, refinedColBlock_def]
  exact maximizerPair_sdiff_ratio hA_row hA_col hr hc (ch.covBy_step a).le
end RefinedStanding
end RefinedChains

/-! ### Exact block scalability and refined Sinkhorn limit theorem -/

section RefinedLimitTheorem
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
  {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
  (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
  (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
include hA hA_row hA_col hr hc
/-- Every refined diagonal block `A[I_{k, a}, J_{k, a}]` admits an exact
`(r^{k,a} / R_k, c^{k,a} / C_k)`-scaling. -/
theorem refinedBlock_exactScalable {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k)
    (a : Fin ch.len) :
    ∃ (B : Matrix (refinedRowBlock ch a) (refinedColBlock ch a) ℝ)
      (u : refinedRowBlock ch a → ℝ) (v : refinedColBlock ch a → ℝ),
      (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      IsDiagonalScaling B (A.submatrix Subtype.val Subtype.val) u v ∧
      HasMarginals B (fun i ↦ r i.1 / extremeRowWeight A r c k)
        (fun j ↦ c j.1 / extremeColWeight A r c k) := by
  classical
  have hRk := extremeRowWeight_pos hA_row hA_col hr hc k
  have hCk := extremeColWeight_pos hA_row hA_col hr hc k
  have hpos : extremeRowWeight A r c k + extremeColWeight A r c k ≠ 0 := (add_pos hRk hCk).ne'
  rw [rothblum_schneider_exact (A := A.submatrix Subtype.val Subtype.val)
    (fun i j ↦ hA i.1 j.1) (fun i ↦ div_pos (hr i.1) hRk) (fun j ↦ div_pos (hc j.1) hCk)]
  have hmass : (∑ i : refinedRowBlock ch a, r i.1 / extremeRowWeight A r c k) =
      ∑ j : refinedColBlock ch a, c j.1 / extremeColWeight A r c k := by
    simp only [← Finset.sum_div, Finset.sum_coe_sort]
    exact sum_refinedColBlock_mul_eq hA_row hA_col hr hc ch a
  have hlift (X₀ : Finset (refinedRowBlock ch a)) (Y₀ : Finset (refinedColBlock ch a))
      (hXY₀ : IsSupportStable (A.submatrix Subtype.val Subtype.val) X₀ Y₀) :
      let X := X₀.map ⟨Subtype.val, Subtype.coe_injective⟩
      let Y := Y₀.map ⟨Subtype.val, Subtype.coe_injective⟩
      IsSupportStable A (X ∪ (ch.seq a.succ).rowSet) (Y ∪ (ch.seq a.castSucc).colSet) ∧
      parametricObj r c (extremeCritParam A r c k)
          (ch.seq a.castSucc).rowSet (ch.seq a.castSucc).colSet -
        parametricObj r c (extremeCritParam A r c k)
          (X ∪ (ch.seq a.succ).rowSet) (Y ∪ (ch.seq a.castSucc).colSet) =
        (extremeRowWeight A r c k * extremeColWeight A r c k /
            (extremeRowWeight A r c k + extremeColWeight A r c k)) *
          ((∑ j : refinedColBlock ch a, c j.1 / extremeColWeight A r c k) -
            (∑ i ∈ X₀, r i.1 / extremeRowWeight A r c k +
              ∑ j ∈ Y₀, c j.1 / extremeColWeight A r c k)) := by
    intro X Y
    have hsp : IsSupportStable A (X ∪ (ch.seq a.succ).rowSet)
        (Y ∪ (ch.seq a.castSucc).colSet) := isSupportStable_iff.mpr fun i hi j hj ↦ by
      rcases Finset.mem_union.mp hi with hiX | hiS <;>
        rcases Finset.mem_union.mp hj with hjY | hjC
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hiX
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hjY
        exact isSupportStable_iff.mp hXY₀ x hx y hy
      · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hiX
        exact isSupportStable_iff.mp (ch.seq a.castSucc).isSupportStable x
          (mem_refinedRowBlock_iff.mp x.2).1 j hjC
      · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hjY
        exact isSupportStable_iff.mp (ch.seq a.succ).isSupportStable i hiS y
          (mem_refinedColBlock_iff.mp y.2).1
      · exact isSupportStable_iff.mp (ch.seq a.castSucc).isSupportStable i
          ((ch.covBy_step a).le.1 hiS) j hjC
    refine ⟨hsp, ?_⟩
    have hdisjX : Disjoint X (ch.seq a.succ).rowSet := Finset.disjoint_left.mpr fun _ h ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp h; exact (mem_refinedRowBlock_iff.mp x.2).2
    have hdisjY : Disjoint Y (ch.seq a.castSucc).colSet := Finset.disjoint_left.mpr fun _ h ↦ by
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp h; exact (mem_refinedColBlock_iff.mp y.2).2
    have hsum_r := Finset.sum_sdiff (ch.covBy_step a).le.1 (f := r)
    rw [← refinedRowBlock_def] at hsum_r
    rw [parametricObj_apply, parametricObj_apply, extremeCritParam_eq hA_row hA_col hr hc k,
      Finset.sum_union hdisjX, Finset.sum_union hdisjY, ← hsum_r, ← hmass]
    dsimp only [X, Y]
    simp only [← Finset.sum_div, Finset.sum_coe_sort, Finset.sum_map, Function.Embedding.coeFn_mk]
    field_simp [hpos, hRk.ne', hCk.ne']; ring
  refine ⟨hmass, fun X₀ Y₀ hXY₀ ↦ ?_, fun X₀ Y₀ hXY₀ heq i hi j hj ↦ ?_⟩
  · obtain ⟨hsp, hdiff⟩ := hlift X₀ Y₀ hXY₀
    have hge := sub_nonneg.mpr ((ch.seq a.castSucc).isMaximizer.2 _ _ hsp)
    rw [hdiff] at hge
    have hfac : 0 < extremeRowWeight A r c k * extremeColWeight A r c k /
        (extremeRowWeight A r c k + extremeColWeight A r c k) :=
      div_pos (mul_pos hRk hCk) (add_pos hRk hCk)
    nlinarith
  · obtain ⟨hsp, hdiff⟩ := hlift X₀ Y₀ hXY₀
    let X := X₀.map ⟨Subtype.val, Subtype.coe_injective⟩
    let Y := Y₀.map ⟨Subtype.val, Subtype.coe_injective⟩
    have hpar_eq : parametricObj r c (extremeCritParam A r c k)
        (X ∪ (ch.seq a.succ).rowSet) (Y ∪ (ch.seq a.castSucc).colSet) =
        parametricObj r c (extremeCritParam A r c k)
          (ch.seq a.castSucc).rowSet (ch.seq a.castSucc).colSet := by
      rw [heq, sub_self, mul_zero] at hdiff; linarith
    let p : MaximizerPair A r c k := ⟨X ∪ (ch.seq a.succ).rowSet, Y ∪ (ch.seq a.castSucc).colSet,
      ⟨hsp, fun U V hUV ↦ ((ch.seq a.castSucc).isMaximizer.2 U V hUV).trans_eq hpar_eq.symm⟩⟩
    have hle1 : ch.seq a.castSucc ≤ p := ⟨Finset.union_subset
      (fun _ hx ↦ let ⟨x', _, he⟩ := Finset.mem_map.mp hx
        he ▸ (mem_refinedRowBlock_iff.mp x'.2).1) (ch.covBy_step a).le.1, Finset.subset_union_right⟩
    have hle2 : p ≤ ch.seq a.succ := ⟨Finset.subset_union_right,
      Finset.union_subset (fun _ hy ↦ let ⟨y', _, he⟩ := Finset.mem_map.mp hy
        he ▸ (mem_refinedColBlock_iff.mp y'.2).1) (ch.covBy_step a).le.2⟩
    rcases (ch.covBy_step a).eq_or_eq hle1 hle2 with hpeq | hpeq
    · have him : i.1 ∈ X ∪ (ch.seq a.succ).rowSet := by
        have hrw : (ch.seq a.castSucc).rowSet = X ∪ (ch.seq a.succ).rowSet :=
          (congrArg MaximizerPair.rowSet hpeq).symm
        exact hrw ▸ (mem_refinedRowBlock_iff.mp i.2).1
      rcases Finset.mem_union.mp him with hiX | hiS
      · obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp hiX
        exact absurd (Subtype.ext hxe ▸ hx) hi
      · exact absurd hiS (mem_refinedRowBlock_iff.mp i.2).2
    · have hjm : j.1 ∈ Y ∪ (ch.seq a.castSucc).colSet := by
        have hrw : (ch.seq a.succ).colSet = Y ∪ (ch.seq a.castSucc).colSet :=
          (congrArg MaximizerPair.colSet hpeq).symm
        exact hrw ▸ (mem_refinedColBlock_iff.mp j.2).1
      rcases Finset.mem_union.mp hjm with hjY | hjC
      · obtain ⟨y, hy, hye⟩ := Finset.mem_map.mp hjY
        exact absurd (Subtype.ext hye ▸ hy) hj
      · exact absurd hjC (mem_refinedColBlock_iff.mp j.2).2
/-- The unique exact `(r^{k,a} / R_k, c^{k,a} / C_k)`-scaling `B_{k, a}` of the refined diagonal
block `A[I_{k, a}, J_{k, a}]`. -/
noncomputable def refinedBlockScaling {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k)
    (a : Fin ch.len) : Matrix (refinedRowBlock ch a) (refinedColBlock ch a) ℝ :=
  (refinedBlock_exactScalable hA hA_row hA_col hr hc ch a).choose
/-- `refinedBlockScaling` is a positive diagonal scaling of `A[I_{k, a}, J_{k, a}]`. -/
theorem exists_isDiagonalScaling_refinedBlockScaling {k : Fin (extremeCount A r c)}
    (ch : RefinedChain A r c k) (a : Fin ch.len) :
    ∃ (u : refinedRowBlock ch a → ℝ) (v : refinedColBlock ch a → ℝ),
      (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      IsDiagonalScaling (refinedBlockScaling hA hA_row hA_col hr hc ch a)
        (A.submatrix Subtype.val Subtype.val) u v :=
  let ⟨u, v, hu, hv, hsc, _⟩ := (refinedBlock_exactScalable hA hA_row hA_col hr hc ch a).choose_spec
  ⟨u, v, hu, hv, hsc⟩
/-- `refinedBlockScaling` has marginals `(r^{k,a} / R_k, c^{k,a} / C_k)`. -/
theorem hasMarginals_refinedBlockScaling {k : Fin (extremeCount A r c)}
    (ch : RefinedChain A r c k) (a : Fin ch.len) :
    HasMarginals (refinedBlockScaling hA hA_row hA_col hr hc ch a)
      (fun i ↦ r i.1 / extremeRowWeight A r c k)
      (fun j ↦ c j.1 / extremeColWeight A r c k) :=
  let ⟨_, _, _, _, _, hm⟩ := (refinedBlock_exactScalable hA hA_row hA_col hr hc ch a).choose_spec
  hm
/-- Uniqueness of the exact block scaling `refinedBlockScaling`. -/
theorem refinedBlockScaling_unique {k : Fin (extremeCount A r c)} (ch : RefinedChain A r c k)
    (a : Fin ch.len) {B : Matrix (refinedRowBlock ch a) (refinedColBlock ch a) ℝ}
    {u : refinedRowBlock ch a → ℝ} {v : refinedColBlock ch a → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hB : IsDiagonalScaling B (A.submatrix Subtype.val Subtype.val) u v)
    (hm : HasMarginals B (fun i ↦ r i.1 / extremeRowWeight A r c k)
      (fun j ↦ c j.1 / extremeColWeight A r c k)) :
    B = refinedBlockScaling hA hA_row hA_col hr hc ch a := by
  obtain ⟨u₀, v₀, hu₀, hv₀, hB₀⟩ :=
    exists_isDiagonalScaling_refinedBlockScaling hA hA_row hA_col hr hc ch a
  exact scaling_unique (fun i j ↦ hA i.1 j.1) hu hv hu₀ hv₀ hB hB₀ hm
    (hasMarginals_refinedBlockScaling hA hA_row hA_col hr hc ch a)
private lemma sinkhornLimit_snd_refined_upperRight_zero {k : Fin (extremeCount A r c)}
    (ch : RefinedChain A r c k) :
    ∀ (m : ℕ) (a : Fin ch.len), a.1 = m → ∀ b : Fin ch.len, a < b →
      ∑ i ∈ refinedRowBlock ch a, ∑ j ∈ refinedColBlock ch b, (sinkhornLimit A r c).2 i j = 0 := by
  classical
  obtain ⟨hN_nonneg, hN_supp⟩ := mem_supportCone_iff.mp (mem_colMarginSlice_iff.mp
    (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc)).1
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a ham b hab
    have hdiag : ∑ i ∈ refinedRowBlock ch a,
        ∑ j ∈ refinedColBlock ch a, (sinkhornLimit A r c).2 i j =
        ∑ j ∈ refinedColBlock ch a, c j := by
      have hcol : ∑ i ∈ extremeRowBlock A r c k,
          ∑ j ∈ refinedColBlock ch a, (sinkhornLimit A r c).2 i j =
          ∑ j ∈ refinedColBlock ch a, c j := by
        rw [Finset.sum_comm (f := fun i j ↦ (sinkhornLimit A r c).2 i j)]
        exact Finset.sum_congr rfl fun j hj ↦
          sinkhornLimit_snd_diagBlock_colSum hA hA_row hA_col hr hc
            (refinedColBlock_subset_extremeColBlock ch a hj)
      rw [← biUnion_refinedRowBlock_eq_extremeRowBlock ch,
        Finset.sum_biUnion fun _ _ _ _ hne ↦ pairwise_disjoint_refinedRowBlock ch hne,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)] at hcol
      have hother : ∑ g ∈ Finset.univ.erase a, ∑ i ∈ refinedRowBlock ch g,
          ∑ j ∈ refinedColBlock ch a, (sinkhornLimit A r c).2 i j = 0 :=
        Finset.sum_eq_zero fun g hg ↦ (lt_or_gt_of_ne (Finset.ne_of_mem_erase hg)).elim
          (fun hga ↦ ih g.1 (ham ▸ hga) g rfl a hga)
          fun hag ↦ Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦
            hN_supp i j (refinedBlock_lowerLeft_zero_same ch hag hi hj)
      rwa [hother, add_zero] at hcol
    have hrow : ∑ i ∈ refinedRowBlock ch a,
        ∑ j ∈ extremeColBlock A r c k, (sinkhornLimit A r c).2 i j =
        ∑ j ∈ refinedColBlock ch a, c j := by
      rw [Finset.sum_congr rfl fun i hi ↦
          sinkhornLimit_snd_diagBlock_rowSum hA hA_row hA_col hr hc
            (refinedRowBlock_subset_extremeRowBlock ch a hi), ← Finset.mul_sum]
      have hrat := sum_refinedColBlock_mul_eq hA_row hA_col hr hc ch a
      have hRk := (extremeRowWeight_pos hA_row hA_col hr hc k).ne'
      have hCk := (extremeColWeight_pos hA_row hA_col hr hc k).ne'
      rw [div_eq_div_iff hRk hCk] at hrat; field_simp [hRk]; linarith
    have hsplit : ∑ i ∈ refinedRowBlock ch a,
        ∑ j ∈ extremeColBlock A r c k, (sinkhornLimit A r c).2 i j =
        ∑ b' : Fin ch.len, ∑ i ∈ refinedRowBlock ch a,
          ∑ j ∈ refinedColBlock ch b', (sinkhornLimit A r c).2 i j := by
      rw [Finset.sum_congr rfl fun i _ ↦ by
          rw [← biUnion_refinedColBlock_eq_extremeColBlock ch,
            Finset.sum_biUnion fun _ _ _ _ hne ↦ pairwise_disjoint_refinedColBlock ch hne],
        Finset.sum_comm]
    rw [hsplit, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), hdiag] at hrow
    have herase : ∑ b' ∈ Finset.univ.erase a, ∑ i ∈ refinedRowBlock ch a,
        ∑ j ∈ refinedColBlock ch b', (sinkhornLimit A r c).2 i j = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦ Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ hN_nonneg i j).mp herase b
      (Finset.mem_erase.mpr ⟨hab.ne', Finset.mem_univ b⟩)
/-- Within a single chain `ch : RefinedChain A r c k`, all off-diagonal refined blocks of both
components of `sinkhornLimit A r c` vanish. -/
theorem sinkhornLimit_refined_offDiag_zero_same {k : Fin (extremeCount A r c)}
    (ch : RefinedChain A r c k) {a₁ a₂ : Fin ch.len} (hne : a₁ ≠ a₂)
    {i : ι} (hi : i ∈ refinedRowBlock ch a₁) {j : κ} (hj : j ∈ refinedColBlock ch a₂) :
    (sinkhornLimit A r c).1 i j = 0 ∧ (sinkhornLimit A r c).2 i j = 0 := by
  have hN_cone := (mem_colMarginSlice_iff.mp
    (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc)).1
  have hN_nonneg := (mem_supportCone_iff.mp hN_cone).1
  have h2 : (sinkhornLimit A r c).2 i j = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsum0 :=
        sinkhornLimit_snd_refined_upperRight_zero hA hA_row hA_col hr hc ch a₁.1 a₁ rfl a₂ hlt
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hN_nonneg i j').mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
          Finset.sum_nonneg fun j' _ ↦ hN_nonneg i' j').mp hsum0 i hi) j hj
    · exact (mem_supportCone_iff.mp hN_cone).2 i j (refinedBlock_lowerLeft_zero_same ch hgt hi hj)
  exact ⟨(sinkhornLimit_eq_zero_iff hA hA_row hA_col hr hc i j).mpr h2, h2⟩
/-- All off-diagonal refined blocks of both components of `sinkhornLimit A r c` vanish for any
family of maximal chains `ch`. -/
theorem sinkhornLimit_refined_offDiag_zero
    (ch : ∀ k : Fin (extremeCount A r c), RefinedChain A r c k)
    {k₁ k₂ : Fin (extremeCount A r c)} {a₁ : Fin (ch k₁).len} {a₂ : Fin (ch k₂).len}
    (hne : k₁ ≠ k₂ ∨ a₁.1 ≠ a₂.1)
    {i : ι} (hi : i ∈ refinedRowBlock (ch k₁) a₁)
    {j : κ} (hj : j ∈ refinedColBlock (ch k₂) a₂) :
    (sinkhornLimit A r c).1 i j = 0 ∧ (sinkhornLimit A r c).2 i j = 0 := by
  by_cases hk : k₁ = k₂
  · subst hk
    exact sinkhornLimit_refined_offDiag_zero_same hA hA_row hA_col hr hc (ch k₁)
      (fun heq ↦ (hne.resolve_left (not_not.mpr rfl)) (congrArg Fin.val heq)) hi hj
  · exact ⟨sinkhornLimit_fst_offDiag_zero hA hA_row hA_col hr hc hk
        (refinedRowBlock_subset_extremeRowBlock (ch k₁) a₁ hi)
        (refinedColBlock_subset_extremeColBlock (ch k₂) a₂ hj),
      sinkhornLimit_snd_offDiag_zero hA hA_row hA_col hr hc hk
        (refinedRowBlock_subset_extremeRowBlock (ch k₁) a₁ hi)
        (refinedColBlock_subset_extremeColBlock (ch k₂) a₂ hj)⟩
/-- On every refined diagonal block `I_{k, a} × J_{k, a}`, the Sinkhorn limit `(M*, N*)` equals
`(R_k * B_{k, a}, C_k * B_{k, a})`, where `B_{k, a}` is the unique exact block scaling. -/
theorem sinkhornLimit_refined_diagBlock_eq {k : Fin (extremeCount A r c)}
    (ch : RefinedChain A r c k) (a : Fin ch.len)
    (i : refinedRowBlock ch a) (j : refinedColBlock ch a) :
    (sinkhornLimit A r c).1 i.1 j.1 =
        extremeRowWeight A r c k *
          refinedBlockScaling hA hA_row hA_col hr hc ch a i j ∧
      (sinkhornLimit A r c).2 i.1 j.1 =
        extremeColWeight A r c k *
          refinedBlockScaling hA hA_row hA_col hr hc ch a i j := by
  classical
  let Rk := extremeRowWeight A r c k; let Ck := extremeColWeight A r c k
  have hRk := extremeRowWeight_pos hA_row hA_col hr hc k
  have hCk := extremeColWeight_pos hA_row hA_col hr hc k
  let A' : Matrix (refinedRowBlock ch a) (refinedColBlock ch a) ℝ :=
    A.submatrix Subtype.val Subtype.val
  let B := refinedBlockScaling hA hA_row hA_col hr hc ch a
  obtain ⟨u, v, hu, hv, hB⟩ :=
    exists_isDiagonalScaling_refinedBlockScaling hA hA_row hA_col hr hc ch a
  have hBm := hasMarginals_refinedBlockScaling hA hA_row hA_col hr hc ch a
  let Q₁ : Matrix (refinedRowBlock ch a) (refinedColBlock ch a) ℝ :=
    of fun x y ↦ (1 / Rk) * (sinkhornLimit A r c).1 x.1 y.1
  let P_seq : ℕ → Matrix (refinedRowBlock ch a) (refinedColBlock ch a) ℝ :=
    fun n ↦ of fun x y ↦ (1 / Rk) * (sinkhornPair A r c n).1 x.1 y.1
  have hscale : ∀ n, ∃ (u' : refinedRowBlock ch a → ℝ) (v' : refinedColBlock ch a → ℝ),
      (∀ x, 0 < u' x) ∧ (∀ y, 0 < v' y) ∧ IsDiagonalScaling (P_seq n) A' u' v' := fun n ↦ by
    obtain ⟨U, V, hU, hV, hsc⟩ :=
      exists_isDiagonalScaling_sinkhornPair_fst hA hA_row hA_col hr hc n
    refine ⟨fun x ↦ (1 / Rk) * U x.1, fun y ↦ V y.1,
      fun x ↦ mul_pos (one_div_pos.mpr hRk) (hU x.1), fun y ↦ hV y.1,
      (isDiagonalScaling_def _ _ _ _).mpr fun x y ↦ ?_⟩
    dsimp only [P_seq, A', of_apply, submatrix_apply]
    rw [(isDiagonalScaling_def _ _ _ _).mp hsc x.1 y.1]; ring
  have htend : Tendsto P_seq atTop (𝓝 Q₁) :=
    tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦
      ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp
        (tendsto_sinkhornPair_fst hA hA_row hA_col hr hc)) x.1)) y.1).const_mul (1 / Rk)
  have hM_cone := (mem_rowMarginSlice_iff.mp
    (sinkhornLimit_fst_mem_rowMarginSlice hA hA_row hA_col hr hc)).1
  have hQ₁_mem : Q₁ ∈ rowMarginSlice A' (fun x ↦ r x.1 / Rk) ∩
      colMarginSlice A' (fun y ↦ c y.1 / Ck) := by
    refine mem_rowMarginSlice_inter_colMarginSlice_iff.mpr ⟨⟨fun x y ↦
      mul_nonneg (one_div_pos.mpr hRk).le ((mem_supportCone_iff.mp hM_cone).1 x.1 y.1),
      fun x y h0 ↦ by
        dsimp only [Q₁, of_apply]
        rw [(mem_supportCone_iff.mp hM_cone).2 x.1 y.1 h0, mul_zero]⟩,
      (hasMarginals_def _ _ _).mpr ⟨fun x ↦ ?_, fun y ↦ ?_⟩⟩
    · dsimp only [Q₁, of_apply]
      rw [← Finset.mul_sum, Finset.sum_coe_sort (f := fun j' ↦ (sinkhornLimit A r c).1 x.1 j')]
      have hsub : ∑ j' ∈ refinedColBlock ch a, (sinkhornLimit A r c).1 x.1 j' =
          ∑ j' ∈ extremeColBlock A r c k, (sinkhornLimit A r c).1 x.1 j' := by
        rw [← biUnion_refinedColBlock_eq_extremeColBlock ch,
          Finset.sum_biUnion fun _ _ _ _ hne ↦ pairwise_disjoint_refinedColBlock ch hne,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
          Finset.sum_eq_zero fun b hb ↦ Finset.sum_eq_zero fun j' hj' ↦
            (sinkhornLimit_refined_offDiag_zero_same hA hA_row hA_col hr hc ch
              (Finset.ne_of_mem_erase hb).symm x.2 hj').1, add_zero]
      rw [hsub, sinkhornLimit_fst_diagBlock_rowSum hA hA_row hA_col hr hc
        (refinedRowBlock_subset_extremeRowBlock ch a x.2), one_div_mul_eq_div]
    · dsimp only [Q₁, of_apply]
      rw [← Finset.mul_sum, Finset.sum_coe_sort (f := fun i' ↦ (sinkhornLimit A r c).1 i' y.1)]
      have hsub : ∑ i' ∈ refinedRowBlock ch a, (sinkhornLimit A r c).1 i' y.1 =
          ∑ i' ∈ extremeRowBlock A r c k, (sinkhornLimit A r c).1 i' y.1 := by
        rw [← biUnion_refinedRowBlock_eq_extremeRowBlock ch,
          Finset.sum_biUnion fun _ _ _ _ hne ↦ pairwise_disjoint_refinedRowBlock ch hne,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
          Finset.sum_eq_zero fun b hb ↦ Finset.sum_eq_zero fun i' hi' ↦
            (sinkhornLimit_refined_offDiag_zero_same hA hA_row hA_col hr hc ch
              (Finset.ne_of_mem_erase hb) hi' y.2).1, add_zero]
      rw [hsub, sinkhornLimit_fst_diagBlock_colSum hA hA_row hA_col hr hc
        (refinedColBlock_subset_extremeColBlock ch a y.2)]
      dsimp only [Rk, Ck]; field_simp [hRk.ne', hCk.ne']
  have hQ₁_eq : Q₁ = B :=
    hB.eq_of_tendsto_isDiagonalScaling (fun x y ↦ hA x.1 y.1) hu hv hBm hscale htend hQ₁_mem
  have hM_eq : (sinkhornLimit A r c).1 i.1 j.1 = Rk * B i j := by
    have h := congrFun (congrFun hQ₁_eq i) j
    dsimp only [Q₁, of_apply] at h; rw [one_div_mul_eq_div, div_eq_iff hRk.ne'] at h; linarith
  have hN_eq : (sinkhornLimit A r c).2 i.1 j.1 = Ck * B i j := by
    have hM_row := congrFun (congrFun (sinkhornLimit_fst_eq_rowMargScale hA hA_row hA_col hr hc)
      i.1) j.1
    rw [rowMargScale_apply_of_sum_ne_zero
        (sum_sinkhornLimit_snd_row_pos hA hA_row hA_col hr hc i.1).ne',
      congrFun (sinkhornLimit_snd_rowSum_eq_optRowMarginal hA hA_row hA_col hr hc) i.1,
      optRowMarginal_eq_of_mem hA_row hA_col hr hc
        (refinedRowBlock_subset_extremeRowBlock ch a i.2), hM_eq] at hM_row
    field_simp [(hr i.1).ne', hRk.ne', hCk.ne'] at hM_row; nlinarith
  exact ⟨hM_eq, hN_eq⟩
end RefinedLimitTheorem

end Papers.arxiv_2204_07425
