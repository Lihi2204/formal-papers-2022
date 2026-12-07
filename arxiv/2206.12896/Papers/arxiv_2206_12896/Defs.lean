module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marilena Leichter, Benjamin Moseley, Kirk
   Pruhs, "On the Impossibility of Decomposing Binary Matroids", arXiv:2206.12896 (v2),
   https://arxiv.org/abs/2206.12896. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.Matroid.Intersection
public import PaperLib.Combinatorics.MatroidColoring.GraphicReduction
public import PaperLib.Combinatorics.MatroidColoring.ListColoring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# Matroid Coloring, Matroid Intersection Coloring, and `(b, c)`-Decompositions

This module formalizes Section 1 and Section 1.2 of Marilena Leichter, Benjamin Moseley, and Kirk
Pruhs, *On the Impossibility of Decomposing Binary Matroids* (`arXiv:2206.12896v2`), built directly
on the canonical shared `Matroid α`, `Matroid.Colorable`, `Matroid.chromaticNumber`,
`Matroid.CommonColorable`, `Matroid.commonChromaticNumber`, `Matroid.IsReduction`, and
`Matroid.IsPartitionMatroid` carriers:

1. **Subset $k$-colorability and coloring numbers**:
   - `IsColorable M R k`: a subset $R \subseteq M.E$ is $k$-colorable in $M$ if $R$ can be
     partitioned into $k$ pairwise disjoint independent sets $C_1, \dots, C_k$ of $M$.
   - `isColorable_iff_colorable_restrict` and `isColorable_ground_iff`: exact equivalence with
     canonical `(M ↾ R).Colorable k` and `M.Colorable k`.
   - `isColorable_iff_mulUnion_indep` and `isColorable_iff_forall_ncard_le_mul_rk`: equivalence
     with independence in `M.mulUnion k` and Edmonds' Matroid Covering Theorem
     ($|X| \le k \cdot r(X)$ for all $X \subseteq R$).
   - `subsetColoringNumber M R` (`(M ↾ R).chromaticNumber : ℕ∞`), matching `M.chromaticNumber` on
     `R = M.E`.
2. **Matroid intersection coloring**:
   - `IsHereditarySetSystem S ℐ`, `IsCommonIndep S Ms I`, `IsIntersectionColorable Ms S k`, and
     `intersectionChromaticNumber Ms S`, together with the individual-matroid lower bound
     `chromaticNumber_le_intersectionChromaticNumber` and the exact $h = 2$ equivalence with
     `Matroid.CommonColorable` and `Matroid.commonChromaticNumber`.
3. **Section 1.2 finite matroid characterization, rank, and flats**:
   - `matroidOfFiniteCardAugment` and `indep_exists_insert_of_ncard_lt`: equivalence between
     Section 1.2's finite hereditary augmentation axioms and finite `Matroid α`.
   - `rk_eq_sSup_ncard_indep` and `isFlat_iff_forall_rk_lt_insert`.
4. **`(b, c)`-decompositions, `b = 1` partition reductions, and the `[im2020matroid]` bound**:
   - `IsGroundPartition S X` and `IsNonemptyGroundPartition S X`.
   - `IsBCDecomposition M k b c X` (partial-transversal formulation, `c : ℝ`) and
     `IsBCDecompositionFull M k b c X` (full-transversal Definition 1 formulation), together with
     `IsBCDecomposable`, `IsBCDecomposableFull`, and their equivalence.
   - `isBCDecomposable_one_iff_exists_partition_reduction` and `imp20_intersection_colorable`
     ($k \cdot h \cdot c \cdot b^h$ intersection-coloring bound from `[im2020matroid]`).

## Main declarations

- `Papers.arxiv_2206_12896.IsColorable`
- `Papers.arxiv_2206_12896.isColorable_iff_colorable_restrict`
- `Papers.arxiv_2206_12896.isColorable_iff_forall_ncard_le_mul_rk`
- `Papers.arxiv_2206_12896.subsetColoringNumber`
- `Papers.arxiv_2206_12896.IsHereditarySetSystem`
- `Papers.arxiv_2206_12896.IsCommonIndep`
- `Papers.arxiv_2206_12896.IsIntersectionColorable`
- `Papers.arxiv_2206_12896.intersectionChromaticNumber`
- `Papers.arxiv_2206_12896.chromaticNumber_le_intersectionChromaticNumber`
- `Papers.arxiv_2206_12896.matroidOfFiniteCardAugment`
- `Papers.arxiv_2206_12896.rk_eq_sSup_ncard_indep`
- `Papers.arxiv_2206_12896.isFlat_iff_forall_rk_lt_insert`
- `Papers.arxiv_2206_12896.IsGroundPartition`
- `Papers.arxiv_2206_12896.IsNonemptyGroundPartition`
- `Papers.arxiv_2206_12896.IsBCDecomposition`
- `Papers.arxiv_2206_12896.IsBCDecompositionFull`
- `Papers.arxiv_2206_12896.isBCDecomposition_iff_isBCDecompositionFull`
- `Papers.arxiv_2206_12896.IsBCDecomposable`
- `Papers.arxiv_2206_12896.IsBCDecomposableFull`
- `Papers.arxiv_2206_12896.isBCDecomposable_iff_isBCDecomposableFull`
- `Papers.arxiv_2206_12896.isBCDecomposable_one_iff_exists_partition_reduction`
- `Papers.arxiv_2206_12896.imp20_intersection_colorable`

## Source correspondence

- `ArXiVmain.tex` (`arXiv:2206.12896v2`):
  - Abstract (lines 98–101) & Section 1, Definition 1 (lines 120–129): `IsBCDecomposition`,
    `IsBCDecompositionFull`, `IsBCDecomposable`, `IsBCDecomposableFull`,
    `isBCDecomposition_iff_isBCDecompositionFull`, `isBCDecomposable_iff_isBCDecomposableFull`.
  - Section 1 (lines 110–118, 130–138) & Section 1.2 (lines 170–189): `IsColorable`,
    `subsetColoringNumber`, `IsHereditarySetSystem`, `IsCommonIndep`, `IsIntersectionColorable`,
    `intersectionChromaticNumber`, `chromaticNumber_le_intersectionChromaticNumber`,
    `imp20_intersection_colorable`, `isBCDecomposable_one_iff_exists_partition_reduction`,
    `matroidOfFiniteCardAugment`, `rk_eq_sSup_ncard_indep`, `isFlat_iff_forall_rk_lt_insert`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_12896

open Set Function Matroid

/-! ### 0. Hereditary Disjointification Helper -/

private lemma exists_pairwiseDisjoint_of_hereditary {α : Type*} {P : Set α → Prop}
    (hhered : ∀ ⦃A B⦄, A ⊆ B → P B → P A) :
    ∀ {k : ℕ} {R : Set α} {C : Fin k → Set α},
      (∀ i, P (C i)) → (⋃ i, C i = R) →
      ∃ C' : Fin k → Set α, (∀ i, P (C' i)) ∧ Pairwise (Disjoint on C') ∧ ⋃ i, C' i = R
  | 0, _, C, _, hU => ⟨C, fun i ↦ i.elim0, fun i ↦ i.elim0, hU⟩
  | k + 1, R, C, hC, hU => by
    obtain ⟨C', hC'_P, hC'_disj, hC'_U⟩ :=
      exists_pairwiseDisjoint_of_hereditary hhered (k := k)
        (fun i : Fin k ↦ hhered sdiff_subset (hC i.succ)) rfl
    have hdisj₀ : ∀ i : Fin k, Disjoint (C 0) (C' i) := fun i ↦ by
      have hsub : C' i ⊆ (⋃ j : Fin k, C j.succ \ C 0) := hC'_U ▸ subset_iUnion C' i
      rw [← iUnion_sdiff] at hsub
      exact disjoint_sdiff_right.mono_right hsub
    refine ⟨Fin.cons (C 0) C', Fin.cons (hC 0) hC'_P, fun i j ↦ ?_, ?_⟩
    · refine Fin.cases (Fin.cases (fun h ↦ (h rfl).elim) fun j' _ ↦ hdisj₀ j')
        (fun i' ↦ Fin.cases (fun _ ↦ (hdisj₀ i').symm)
          fun j' hij' ↦ hC'_disj fun h ↦ hij' (congr_arg Fin.succ h)) i j
    · rw [← hU]
      ext x
      simp only [mem_iUnion, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
      have hU' : (∃ i : Fin k, x ∈ C' i) ↔ x ∈ ⋃ i : Fin k, (C i.succ \ C 0) := by
        rw [← mem_iUnion, hC'_U]
      rw [hU', mem_iUnion]
      refine ⟨fun h ↦ h.elim Or.inl fun ⟨i, hxi, _⟩ ↦ Or.inr ⟨i, hxi⟩, fun h ↦ ?_⟩
      by_cases hx0 : x ∈ C 0
      · exact Or.inl hx0
      · rcases h with hx0' | ⟨i, hxi⟩
        · exact Or.inl hx0'
        · exact Or.inr ⟨i, hxi, hx0⟩

/-! ### 1. Subset `k`-Colorability and Coloring Numbers -/

section Coloring

variable {α : Type*} {M : Matroid α} {R R₁ R₂ : Set α} {k k₁ k₂ : ℕ}

/-- A subset `R` of the ground set of a matroid `M` is `k`-colorable if `R` can be partitioned into
`k` pairwise disjoint independent sets `C 0, ..., C (k - 1)` of `M`. -/
def IsColorable (M : Matroid α) (R : Set α) (k : ℕ) : Prop :=
  ∃ C : Fin k → Set α, (∀ i, M.Indep (C i)) ∧ Pairwise (Disjoint on C) ∧ ⋃ i, C i = R

/-- Unfolded definition of `IsColorable`. -/
theorem isColorable_def (M : Matroid α) (R : Set α) (k : ℕ) :
    IsColorable M R k ↔
      ∃ C : Fin k → Set α, (∀ i, M.Indep (C i)) ∧ Pairwise (Disjoint on C) ∧ ⋃ i, C i = R :=
  Iff.rfl

/-- Every `k`-colorable subset `R` of `M` is contained in the ground set `M.E`. -/
theorem IsColorable.subset_ground (h : IsColorable M R k) : R ⊆ M.E := by
  rcases h with ⟨C, hC, -, rfl⟩
  exact iUnion_subset fun i ↦ (hC i).subset_ground

/-- The empty subset `∅` is `k`-colorable for every `k : ℕ`. -/
@[simp]
theorem isColorable_empty (M : Matroid α) (k : ℕ) : IsColorable M ∅ k :=
  ⟨fun _ ↦ ∅, fun _ ↦ M.empty_indep, fun _ _ _ ↦ disjoint_empty _, by simp⟩

/-- A subset `R` is `0`-colorable in `M` if and only if `R = ∅`. -/
@[simp, grind =]
theorem isColorable_zero_iff : IsColorable M R 0 ↔ R = ∅ := by
  refine ⟨fun ⟨C, _, _, hU⟩ ↦ by simpa using hU.symm, fun hR ↦ hR ▸ isColorable_empty M 0⟩

/-- A subset `R` is `1`-colorable in `M` if and only if `R` is independent in `M`. -/
@[simp, grind =]
theorem isColorable_one_iff : IsColorable M R 1 ↔ M.Indep R := by
  refine ⟨fun ⟨C, hC, _, hU⟩ ↦ ?_, fun hR ↦ ⟨fun _ ↦ R, fun _ ↦ hR, ?_, ?_⟩⟩
  · have hEq : (⋃ i : Fin 1, C i) = C 0 := by ext x; simp
    rw [← hU, hEq]
    exact hC 0
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  · ext x
    simp

/-- Hereditary property of `k`-colorability: if `R₂` is `k`-colorable in `M` and `R₁ ⊆ R₂`, then
`R₁` is `k`-colorable in `M`. -/
theorem IsColorable.mono (h : IsColorable M R₂ k) (hsub : R₁ ⊆ R₂) : IsColorable M R₁ k := by
  rcases h with ⟨C, hC, hdisj, hU⟩
  refine ⟨fun i ↦ C i ∩ R₁, fun i ↦ (hC i).subset inter_subset_left,
    fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left, ?_⟩
  rw [← iUnion_inter, hU, inter_eq_self_of_subset_right hsub]

/-- Monotonicity of `k`-colorability in the number of colors `k`: if `R` is `k₁`-colorable and
`k₁ ≤ k₂`, then `R` is `k₂`-colorable. -/
theorem IsColorable.of_le (h : IsColorable M R k₁) (hle : k₁ ≤ k₂) : IsColorable M R k₂ := by
  rcases h with ⟨C, hC, hdisj, hU⟩
  let C' : Fin k₂ → Set α := fun i ↦ if hi : (i : ℕ) < k₁ then C ⟨i, hi⟩ else ∅
  refine ⟨C', fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · dsimp [C']
    split_ifs with hi
    · exact hC ⟨i, hi⟩
    · exact M.empty_indep
  · dsimp [C', Function.onFun]
    split_ifs with hi hj hj
    · exact hdisj fun hEq ↦ hij (Fin.ext (congr_arg (Fin.val : Fin k₁ → ℕ) hEq))
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact disjoint_empty _
  · ext x
    simp only [C', mem_iUnion, ← hU]
    refine ⟨fun ⟨i, hx⟩ ↦ ?_, fun ⟨i, hx⟩ ↦ ⟨⟨i.1, i.2.trans_le hle⟩, by simpa [i.2] using hx⟩⟩
    split_ifs at hx with hi
    · exact ⟨⟨i.1, hi⟩, hx⟩
    · exact False.elim hx

/-- For any finite matroid `M`, `R` is `k`-colorable in `M` if and only if `R` is independent in
the `k`-fold matroid union `M.mulUnion k`. -/
theorem isColorable_iff_mulUnion_indep [M.Finite] :
    IsColorable M R k ↔ (M.mulUnion k).Indep R := by
  rw [isColorable_def, M.mulUnion_indep_iff_pairwiseDisjoint]
  exact exists_congr fun C ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ eq_comm

/-- By the hereditary property of matroid independence, a subset `R` of a matroid `M` can be
partitioned into `k` pairwise disjoint independent sets if and only if `R` is the union of `k`
(not necessarily disjoint) independent sets of `M`. -/
theorem isColorable_iff_exists_indep_iUnion_eq :
    IsColorable M R k ↔ ∃ C : Fin k → Set α, (∀ i, M.Indep (C i)) ∧ ⋃ i, C i = R :=
  ⟨fun ⟨C, hC, _, hU⟩ ↦ ⟨C, hC, hU⟩,
    fun ⟨_, hC, hU⟩ ↦ exists_pairwiseDisjoint_of_hereditary (fun _ _ h hB ↦ hB.subset h) hC hU⟩

/-- Union of a `k₁`-colorable set `R₁` and a `k₂`-colorable set `R₂` is `(k₁ + k₂)`-colorable. -/
theorem IsColorable.union (h₁ : IsColorable M R₁ k₁) (h₂ : IsColorable M R₂ k₂) :
    IsColorable M (R₁ ∪ R₂) (k₁ + k₂) := by
  rw [isColorable_iff_exists_indep_iUnion_eq] at h₁ h₂ ⊢
  rcases h₁ with ⟨C₁, hC₁, hU₁⟩
  rcases h₂ with ⟨C₂, hC₂, hU₂⟩
  refine ⟨Fin.append C₁ C₂, fun i ↦ Fin.addCases (fun i₁ ↦ by simpa using hC₁ i₁)
    (fun i₂ ↦ by simpa using hC₂ i₂) i, ?_⟩
  ext x
  simp only [mem_iUnion, mem_union, ← hU₁, ← hU₂]
  refine ⟨fun ⟨i, hx⟩ ↦ Fin.addCases (fun i₁ hx₁ ↦ Or.inl ⟨i₁, by simpa using hx₁⟩)
    (fun i₂ hx₂ ↦ Or.inr ⟨i₂, by simpa using hx₂⟩) i hx, ?_⟩
  rintro (⟨i₁, hi₁⟩ | ⟨i₂, hi₂⟩)
  · exact ⟨Fin.castAdd k₂ i₁, by simpa using hi₁⟩
  · exact ⟨Fin.natAdd k₁ i₂, by simpa using hi₂⟩

/-- A subset `R` is `k`-colorable in `M` if and only if the restriction `M ↾ R` satisfies the
canonical `Matroid.Colorable` predicate. -/
theorem isColorable_iff_colorable_restrict :
    IsColorable M R k ↔ (M ↾ R).Colorable k := by
  rw [isColorable_iff_exists_indep_iUnion_eq, Matroid.colorable_iff, restrict_ground_eq]
  refine ⟨fun ⟨C, hC, hU⟩ ↦ ⟨C, fun i ↦ ?_, hU⟩, fun ⟨C, hC, hU⟩ ↦ ⟨C, fun i ↦ ?_, hU⟩⟩
  · rw [restrict_indep_iff]
    exact ⟨hC i, (subset_iUnion C i).trans hU.subset⟩
  · exact (restrict_indep_iff.mp (hC i)).1

/-- A matroid `M` satisfies `M.Colorable k` if and only if its ground set `M.E` is
`k`-colorable in the pairwise-disjoint partition sense `IsColorable M M.E k`. -/
@[simp, grind =]
theorem isColorable_ground_iff :
    IsColorable M M.E k ↔ M.Colorable k := by
  rw [isColorable_iff_colorable_restrict, M.restrict_ground_eq_self]

/-- **Edmonds' Matroid Covering Theorem for Subset Colorability**: in any finite matroid `M`, a
subset `R ⊆ M.E` is `k`-colorable if and only if `X.ncard ≤ k * M.rk X` for every subset
`X ⊆ R`. -/
theorem isColorable_iff_forall_ncard_le_mul_rk [M.Finite] (hR : R ⊆ M.E) :
    IsColorable M R k ↔ ∀ X ⊆ R, X.ncard ≤ k * M.rk X := by
  have : (M ↾ R).Finite := ⟨M.ground_finite.subset hR⟩
  rw [isColorable_iff_colorable_restrict,
    (M ↾ R).colorable_iff_forall_ncard_le_mul_rk k, restrict_ground_eq]
  refine forall₂_congr fun X hXR ↦ ?_
  rw [restrict_rk_eq' M R X, inter_eq_self_of_subset_left hXR]

/-- If a subset `R` is `k`-colorable in a finite-rank matroid `M`, then `R` has cardinality at most
`k * M.rk R`. -/
theorem IsColorable.ncard_le_mul_rk [M.Finite] (h : IsColorable M R k) :
    R.ncard ≤ k * M.rk R :=
  (isColorable_iff_forall_ncard_le_mul_rk h.subset_ground).mp h R Subset.rfl

/-- If a subset `R` is `k`-colorable in a finite matroid `M`, then `R.ncard ≤ k * M.rank`. -/
theorem IsColorable.ncard_le_mul_rank [M.Finite] (h : IsColorable M R k) :
    R.ncard ≤ k * M.rank :=
  h.ncard_le_mul_rk.trans (Nat.mul_le_mul_left k (M.rk_le_rank R))

/-- The extended coloring number of a subset `R` in a matroid `M`, defined directly via the
canonical chromatic number `(M ↾ R).chromaticNumber : ℕ∞`. -/
noncomputable def subsetColoringNumber (M : Matroid α) (R : Set α) : ℕ∞ :=
  (M ↾ R).chromaticNumber

/-- Definitional expansion of `subsetColoringNumber`. -/
theorem subsetColoringNumber_def (M : Matroid α) (R : Set α) :
    subsetColoringNumber M R = (M ↾ R).chromaticNumber := by rfl

/-- On the full ground set `M.E`, `subsetColoringNumber M M.E` equals `M.chromaticNumber`. -/
@[simp]
theorem subsetColoringNumber_ground (M : Matroid α) :
    subsetColoringNumber M M.E = M.chromaticNumber := by
  rw [subsetColoringNumber_def, M.restrict_ground_eq_self]

/-- The coloring number of the empty set is `0`. -/
@[simp]
theorem subsetColoringNumber_empty (M : Matroid α) : subsetColoringNumber M ∅ = 0 := by
  have h0 : (M ↾ (∅ : Set α)).Colorable 0 := (colorable_zero_iff (M ↾ ∅)).mpr rfl
  exact le_antisymm (by simpa [subsetColoringNumber_def] using h0.chromaticNumber_le) zero_le

/-- A subset `R` has `subsetColoringNumber M R ≤ k` if and only if `R` is `k`-colorable in `M`. -/
theorem subsetColoringNumber_le_iff_isColorable :
    subsetColoringNumber M R ≤ k ↔ IsColorable M R k := by
  rw [subsetColoringNumber_def, Matroid.chromaticNumber_le_iff_colorable,
    isColorable_iff_colorable_restrict]

/-- If `R` is `k`-colorable in `M`, then `subsetColoringNumber M R ≤ k`. -/
theorem IsColorable.subsetColoringNumber_le (h : IsColorable M R k) :
    subsetColoringNumber M R ≤ k :=
  subsetColoringNumber_le_iff_isColorable.mpr h

/-- Monotonicity of `subsetColoringNumber`: if `R₁ ⊆ R₂`, then
`subsetColoringNumber M R₁ ≤ subsetColoringNumber M R₂`. -/
theorem subsetColoringNumber_mono (hsub : R₁ ⊆ R₂) :
    subsetColoringNumber M R₁ ≤ subsetColoringNumber M R₂ := by
  conv_rhs => rw [subsetColoringNumber_def, chromaticNumber_def]
  rw [le_iInf_iff]
  intro k
  rw [le_iInf_iff]
  intro hk
  rw [Set.mem_ofPred_eq, ← isColorable_iff_colorable_restrict] at hk
  exact (hk.mono hsub).subsetColoringNumber_le

/-- In any finite loopless matroid `M`, every subset `R ⊆ M.E` has finite
`subsetColoringNumber M R`. -/
theorem subsetColoringNumber_ne_top [M.Finite] [M.Loopless] (hR : R ⊆ M.E) :
    subsetColoringNumber M R ≠ ⊤ := by
  have hcol : IsColorable M R M.E.ncard :=
    (isColorable_ground_iff.mpr (Loopless.colorable_ncard M)).mono hR
  exact (hcol.subsetColoringNumber_le.trans_lt (ENat.natCast_lt_top _)).ne

/-- Every finite loopless matroid `M` is `M.chromaticNumber.toNat`-colorable. -/
theorem colorable_chromaticNumber_toNat (M : Matroid α) [M.Finite] [M.Loopless] :
    M.Colorable M.chromaticNumber.toNat := by
  have hne : M.chromaticNumber ≠ ⊤ := (M.chromaticNumber_ne_top_iff_loopless).mpr ‹_›
  rw [← M.chromaticNumber_le_iff_colorable, ENat.natCast_toNat hne]

/-- In any finite loopless matroid `M`, every subset `R ⊆ M.E` is
`(subsetColoringNumber M R).toNat`-colorable. -/
theorem isColorable_subsetColoringNumber_toNat [M.Finite] [M.Loopless] (hR : R ⊆ M.E) :
    IsColorable M R (subsetColoringNumber M R).toNat := by
  rw [← subsetColoringNumber_le_iff_isColorable,
    ENat.natCast_toNat (subsetColoringNumber_ne_top hR)]

end Coloring

/-! ### 2. Matroid Intersection Coloring -/

section Intersection

/-- Section 1.2 definition of a hereditary set system `(S, ℐ)`: every set in `ℐ` lies in `S`,
and `ℐ` is closed under taking subsets. -/
def IsHereditarySetSystem {α : Type*} (S : Set α) (ℐ : Set α → Prop) : Prop :=
  (∀ I, ℐ I → I ⊆ S) ∧ ∀ ⦃A B⦄, A ⊆ B → ℐ B → ℐ A

/-- Unfolded definition of `IsHereditarySetSystem`. -/
theorem isHereditarySetSystem_def {α : Type*} (S : Set α) (ℐ : Set α → Prop) :
    IsHereditarySetSystem S ℐ ↔ (∀ I, ℐ I → I ⊆ S) ∧ ∀ ⦃A B⦄, A ⊆ B → ℐ B → ℐ A :=
  Iff.rfl

/-- A subset `I` is commonly independent in a family of `h` matroids `Ms : Fin h → Matroid α` on
ground set `S` if `I ⊆ S` and `I` is independent in `Ms i` for every `i : Fin h`. -/
def IsCommonIndep {α : Type*} {h : ℕ} (S : Set α) (Ms : Fin h → Matroid α) (I : Set α) : Prop :=
  I ⊆ S ∧ ∀ i : Fin h, (Ms i).Indep I

/-- Unfolded definition of `IsCommonIndep`. -/
@[simp, grind =]
theorem isCommonIndep_iff {α : Type*} {h : ℕ} {S : Set α} {Ms : Fin h → Matroid α}
    {I : Set α} :
    IsCommonIndep S Ms I ↔ I ⊆ S ∧ ∀ i : Fin h, (Ms i).Indep I :=
  Iff.rfl

/-- The empty set `∅` is commonly independent in any family of matroids. -/
theorem isCommonIndep_empty {α : Type*} {h : ℕ} (S : Set α) (Ms : Fin h → Matroid α) :
    IsCommonIndep S Ms ∅ :=
  ⟨empty_subset S, fun i ↦ (Ms i).empty_indep⟩

/-- Section 1.2 statement: the intersection of matroids `(S, ℐ₁), ..., (S, ℐ_h)` forms a
hereditary set system on `S`. -/
theorem isHereditarySetSystem_isCommonIndep {α : Type*} {h : ℕ} (S : Set α)
    (Ms : Fin h → Matroid α) :
    IsHereditarySetSystem S (IsCommonIndep S Ms) :=
  ⟨fun _ hI ↦ hI.1, fun _ _ hAB hB ↦ ⟨hAB.trans hB.1, fun i ↦ (hB.2 i).subset hAB⟩⟩

/-- The intersection of `h` matroids `Ms : Fin h → Matroid α` on a common ground set `S` is
`k`-colorable if each `Ms i` has ground set `S` and `S` can be partitioned into `k` pairwise
disjoint sets `X 0, ..., X (k - 1)`, each commonly independent in all `Ms i`. -/
def IsIntersectionColorable {α : Type*} {h : ℕ} (Ms : Fin h → Matroid α) (S : Set α)
    (k : ℕ) : Prop :=
  (∀ i, (Ms i).E = S) ∧
    ∃ X : Fin k → Set α,
      (∀ j, IsCommonIndep S Ms (X j)) ∧ Pairwise (Disjoint on X) ∧ ⋃ j, X j = S

/-- Unfolded definition of `IsIntersectionColorable`. -/
theorem isIntersectionColorable_def {α : Type*} {h : ℕ} (Ms : Fin h → Matroid α) (S : Set α)
    (k : ℕ) :
    IsIntersectionColorable Ms S k ↔
      (∀ i, (Ms i).E = S) ∧
        ∃ X : Fin k → Set α,
          (∀ j, IsCommonIndep S Ms (X j)) ∧ Pairwise (Disjoint on X) ∧ ⋃ j, X j = S :=
  Iff.rfl

/-- Monotonicity of `IsIntersectionColorable` in the number of colors `k`. -/
theorem IsIntersectionColorable.mono {α : Type*} {h : ℕ} {Ms : Fin h → Matroid α} {S : Set α}
    {k m : ℕ} (hcol : IsIntersectionColorable Ms S k) (hkm : k ≤ m) :
    IsIntersectionColorable Ms S m := by
  rcases hcol with ⟨hE, X, hX, hdisj, hU⟩
  refine ⟨hE, fun i ↦ if hi : (i : ℕ) < k then X ⟨i, hi⟩ else ∅, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with hi
    · exact hX ⟨i, hi⟩
    · exact isCommonIndep_empty S Ms
  · dsimp only [Function.onFun]
    split_ifs with hi hj hj
    · exact hdisj fun hEq ↦ hij (Fin.ext (congr_arg (Fin.val : Fin k → ℕ) hEq))
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact disjoint_empty _
  · ext x
    simp only [mem_iUnion, ← hU]
    refine ⟨fun ⟨i, hx⟩ ↦ ?_, fun ⟨i, hx⟩ ↦ ⟨⟨i.1, i.2.trans_le hkm⟩, by simpa [i.2] using hx⟩⟩
    split_ifs at hx with hi
    · exact ⟨⟨i.1, hi⟩, hx⟩
    · exact False.elim hx

/-- If the intersection of `Ms : Fin h → Matroid α` on `S` is `k`-colorable, then `S` is
`k`-colorable in each individual matroid `Ms i`. -/
theorem IsIntersectionColorable.isColorable {α : Type*} {h : ℕ} {Ms : Fin h → Matroid α}
    {S : Set α} {k : ℕ} (hcol : IsIntersectionColorable Ms S k) (i : Fin h) :
    IsColorable (Ms i) S k := by
  rcases hcol with ⟨_, X, hX, hdisj, hU⟩
  exact ⟨X, fun j ↦ (hX j).2 i, hdisj, hU⟩

/-- If the intersection of `Ms : Fin h → Matroid α` on `S` is `k`-colorable, then each individual
matroid `Ms i` satisfies `(Ms i).Colorable k`. -/
theorem IsIntersectionColorable.colorable {α : Type*} {h : ℕ} {Ms : Fin h → Matroid α}
    {S : Set α} {k : ℕ} (hcol : IsIntersectionColorable Ms S k) (i : Fin h) :
    (Ms i).Colorable k := by
  have hS : (Ms i).E = S := hcol.1 i
  rw [← isColorable_ground_iff, hS]
  exact hcol.isColorable i

/-- The extended coloring number of the intersection of `h` matroids `Ms : Fin h → Matroid α` on
common ground set `S`: the smallest `k` for which the intersection is `k`-colorable. -/
noncomputable def intersectionChromaticNumber {α : Type*} {h : ℕ}
    (Ms : Fin h → Matroid α) (S : Set α) : ℕ∞ :=
  ⨅ k ∈ Set.ofPred (IsIntersectionColorable Ms S), (k : ℕ∞)

/-- Definitional expansion of `intersectionChromaticNumber`. -/
theorem intersectionChromaticNumber_def {α : Type*} {h : ℕ} (Ms : Fin h → Matroid α)
    (S : Set α) :
    intersectionChromaticNumber Ms S =
      ⨅ k ∈ Set.ofPred (IsIntersectionColorable Ms S), (k : ℕ∞) := by
  rfl

/-- An intersection has `intersectionChromaticNumber Ms S ≤ k` if and only if it is
`k`-colorable. -/
theorem intersectionChromaticNumber_le_iff {α : Type*} {h : ℕ} (Ms : Fin h → Matroid α)
    (S : Set α) {k : ℕ} :
    intersectionChromaticNumber Ms S ≤ k ↔ IsIntersectionColorable Ms S k := by
  refine ⟨fun hle ↦ ?_, fun hk ↦ biInf_le (fun m : ℕ ↦ (m : ℕ∞)) hk⟩
  have hex : ∃ m : ℕ, IsIntersectionColorable Ms S m := by
    simpa [intersectionChromaticNumber_def] using (lt_of_le_of_lt hle (ENat.natCast_lt_top k)).ne
  rw [intersectionChromaticNumber_def, ← ENat.natCast_sInf (s := Set.ofPred
    (IsIntersectionColorable Ms S)) hex, Nat.cast_le] at hle
  exact (Nat.sInf_mem (s := Set.ofPred (IsIntersectionColorable Ms S)) hex).mono hle

/-- As noted in Section 1 of the paper, the coloring number of each individual matroid `Ms i`
lower-bounds the coloring number of the intersection of `Ms 0, ..., Ms (h - 1)`. -/
theorem chromaticNumber_le_intersectionChromaticNumber {α : Type*} {h : ℕ}
    {Ms : Fin h → Matroid α} {S : Set α} (i : Fin h) :
    (Ms i).chromaticNumber ≤ intersectionChromaticNumber Ms S := by
  rw [intersectionChromaticNumber_def, le_iInf_iff]
  intro k
  rw [le_iInf_iff]
  intro hk
  exact (hk.colorable i).chromaticNumber_le

/-- For `h = 2` matroids `M₁, M₂`, `IsIntersectionColorable ![M₁, M₂] M₁.E k` coincides with the
canonical shared `Matroid.CommonColorable M₁ M₂ k`. -/
theorem isIntersectionColorable_pair_iff {α : Type*} {M₁ M₂ : Matroid α} {k : ℕ} :
    IsIntersectionColorable ![M₁, M₂] M₁.E k ↔ M₁.CommonColorable M₂ k := by
  rw [isIntersectionColorable_def, Matroid.commonColorable_iff]
  constructor
  · rintro ⟨hE, X, hX, -, hU⟩
    have h12 : M₁.E = M₂.E := (hE 1).symm
    exact ⟨h12, X, fun j ↦ ⟨(hX j).2 0, (hX j).2 1⟩, hU⟩
  · rintro ⟨h12, X, hX, hU⟩
    refine ⟨fun i ↦ Fin.cases rfl (fun j ↦ Subsingleton.elim j 0 ▸ h12.symm) i, ?_⟩
    have hP : ∀ j : Fin k, IsCommonIndep M₁.E ![M₁, M₂] (X j) := fun j ↦
      ⟨(hX j).1.subset_ground,
        fun i ↦ Fin.cases (hX j).1 (fun t ↦ Subsingleton.elim t 0 ▸ (hX j).2) i⟩
    exact exists_pairwiseDisjoint_of_hereditary
      (isHereditarySetSystem_isCommonIndep M₁.E ![M₁, M₂]).2 hP hU

/-- For `h = 2` matroids `M₁, M₂`, `intersectionChromaticNumber ![M₁, M₂] M₁.E` equals the
canonical shared `M₁.commonChromaticNumber M₂`. -/
theorem intersectionChromaticNumber_pair_eq {α : Type*} (M₁ M₂ : Matroid α) :
    intersectionChromaticNumber ![M₁, M₂] M₁.E = M₁.commonChromaticNumber M₂ := by
  simp only [intersectionChromaticNumber_def, Matroid.commonChromaticNumber_def,
    Set.mem_ofPred_eq, isIntersectionColorable_pair_iff]

end Intersection

/-! ### 3. Section 1.2 Finite Matroid Characterization, Rank, and Flats -/

section SectionOneTwoDefs

/-- Section 1.2 definition of rank: in any finite-rank matroid `M`, `M.rk X` is the maximum
cardinality of an independent subset of `X`. -/
theorem rk_eq_sSup_ncard_indep {α : Type*} {M : Matroid α} [M.RankFinite] (X : Set α) :
    M.rk X = sSup {k : ℕ | ∃ I ⊆ X, M.Indep I ∧ I.ncard = k} := by
  obtain ⟨B, hBX⟩ := M.exists_isBasis' X
  have hmem : M.rk X ∈ {k : ℕ | ∃ I ⊆ X, M.Indep I ∧ I.ncard = k} :=
    ⟨B, hBX.subset, hBX.indep, hBX.rk_eq_ncard.symm⟩
  refine le_antisymm (le_csSup ⟨M.rk X, ?_⟩ hmem) (csSup_le ⟨M.rk X, hmem⟩ ?_)
  · rintro k ⟨I, hIX, hI, rfl⟩
    rw [← hI.rk_eq_ncard]
    exact M.rk_mono hIX
  · rintro k ⟨I, hIX, hI, rfl⟩
    rw [← hI.rk_eq_ncard]
    exact M.rk_mono hIX

/-- Every finite matroid `M` satisfies the Section 1.2 finite cardinality augmentation axiom: if
`A, B` are independent and `A.ncard < B.ncard`, then there exists `s ∈ B \ A` such that
`insert s A` is independent. -/
theorem indep_exists_insert_of_ncard_lt {α : Type*} {M : Matroid α} [M.Finite]
    {A B : Set α} (hA : M.Indep A) (hB : M.Indep B) (hlt : A.ncard < B.ncard) :
    ∃ s ∈ B \ A, M.Indep (insert s A) :=
  hA.exists_insert_of_encard_lt hB (by
    rw [← (M.ground_finite.subset hA.subset_ground).cast_ncard_eq,
      ← (M.ground_finite.subset hB.subset_ground).cast_ncard_eq]
    exact Nat.cast_lt.mpr hlt)

/-- Section 1.2 construction of a matroid from a finite hereditary set system `(S, ℐ)` satisfying
`∅ ∈ ℐ` and the finite cardinality augmentation property. -/
def matroidOfFiniteCardAugment {α : Type*} {S : Set α} (hS : S.Finite)
    (ℐ : Set α → Prop) (hhered : IsHereditarySetSystem S ℐ) (hempty : ℐ ∅)
    (haug : ∀ ⦃A B⦄, ℐ A → ℐ B → A.ncard < B.ncard → ∃ s ∈ B \ A, ℐ (insert s A)) :
    Matroid α :=
  (IndepMatroid.ofFinite hS ℐ hempty
    (fun _ _ hB hAB ↦ ((isHereditarySetSystem_def S ℐ).mp hhered).2 hAB hB)
    (fun _ _ hA hB hlt ↦ by
      obtain ⟨s, ⟨hsB, hsA⟩, hs⟩ := haug hA hB hlt
      exact ⟨s, hsB, hsA, hs⟩)
    ((isHereditarySetSystem_def S ℐ).mp hhered).1).matroid

/-- The ground set of `matroidOfFiniteCardAugment` is `S`. -/
@[simp]
theorem matroidOfFiniteCardAugment_ground {α : Type*} {S : Set α} (hS : S.Finite)
    (ℐ : Set α → Prop) (hhered : IsHereditarySetSystem S ℐ) (hempty : ℐ ∅)
    (haug : ∀ ⦃A B⦄, ℐ A → ℐ B → A.ncard < B.ncard → ∃ s ∈ B \ A, ℐ (insert s A)) :
    (matroidOfFiniteCardAugment hS ℐ hhered hempty haug).E = S := by rfl

/-- The independent sets of `matroidOfFiniteCardAugment` are precisely `ℐ`. -/
@[simp]
theorem matroidOfFiniteCardAugment_indep_iff {α : Type*} {S : Set α} (hS : S.Finite)
    (ℐ : Set α → Prop) (hhered : IsHereditarySetSystem S ℐ) (hempty : ℐ ∅)
    (haug : ∀ ⦃A B⦄, ℐ A → ℐ B → A.ncard < B.ncard → ∃ s ∈ B \ A, ℐ (insert s A))
    {I : Set α} :
    (matroidOfFiniteCardAugment hS ℐ hhered hempty haug).Indep I ↔ ℐ I := by rfl

/-- Section 1.2 definition of a flat: in any finite-rank matroid `M`, a subset `F` is a flat of `M`
if and only if `F ⊆ M.E` and for all `y ∈ M.E \ F`, adding `y` to `F` strictly increases the
natural-number rank `M.rk`. -/
theorem isFlat_iff_forall_rk_lt_insert {α : Type*} {M : Matroid α} [M.RankFinite] {F : Set α} :
    M.IsFlat F ↔ F ⊆ M.E ∧ ∀ y ∈ M.E \ F, M.rk F < M.rk (insert y F) := by
  rw [isFlat_iff_closure_eq]
  refine ⟨fun hcl ↦ ⟨hcl ▸ M.closure_subset_ground F, fun y ⟨hyE, hyF⟩ ↦ ?_⟩,
    fun ⟨hFE, hlt⟩ ↦ Subset.antisymm (fun y hycl ↦ ?_) (M.subset_closure F hFE)⟩
  · have hnot : y ∉ M.closure F := by rwa [hcl]
    have hne : M.rk (insert y F) ≠ M.rk F :=
      (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set F) hyE).not.mp hnot
    have hle : M.rk F ≤ M.rk (insert y F) := M.rk_mono (subset_insert y F)
    omega
  · by_contra hyF
    have hyE : y ∈ M.E := M.closure_subset_ground F hycl
    have hEq : M.rk (insert y F) = M.rk F :=
      (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set F) hyE).mp hycl
    exact (hlt y ⟨hyE, hyF⟩).ne hEq.symm

end SectionOneTwoDefs

/-! ### 4. `(b, c)`-Decompositions, Partition Reductions, and `[im2020matroid]` -/

section BCDecomposition

/-- An indexed family `X : Fin ℓ → Set α` is a partition of a ground set `S` if its parts are
pairwise disjoint and their union is `S`. -/
def IsGroundPartition {α : Type*} (S : Set α) {ℓ : ℕ} (X : Fin ℓ → Set α) : Prop :=
  Pairwise (Disjoint on X) ∧ ⋃ i, X i = S

/-- Unfolded definition of `IsGroundPartition`. -/
theorem isGroundPartition_def {α : Type*} (S : Set α) {ℓ : ℕ} (X : Fin ℓ → Set α) :
    IsGroundPartition S X ↔ Pairwise (Disjoint on X) ∧ ⋃ i, X i = S := Iff.rfl

/-- An indexed family `X : Fin ℓ → Set α` is a partition of `S` into nonempty parts if it is a
ground partition of `S` and each part `X i` is nonempty. -/
def IsNonemptyGroundPartition {α : Type*} (S : Set α) {ℓ : ℕ} (X : Fin ℓ → Set α) : Prop :=
  IsGroundPartition S X ∧ ∀ i, (X i).Nonempty

/-- Unfolded definition of `IsNonemptyGroundPartition`. -/
theorem isNonemptyGroundPartition_def {α : Type*} (S : Set α) {ℓ : ℕ} (X : Fin ℓ → Set α) :
    IsNonemptyGroundPartition S X ↔ IsGroundPartition S X ∧ ∀ i, (X i).Nonempty := Iff.rfl

/-- Every part `X i` of a partition of `S` is contained in `S`. -/
theorem IsGroundPartition.subset {α : Type*} {S : Set α} {ℓ : ℕ} {X : Fin ℓ → Set α}
    (hX : IsGroundPartition S X) (i : Fin ℓ) : X i ⊆ S :=
  hX.2 ▸ subset_iUnion X i

/-- A `(b, c)`-decomposition of a `k`-colorable matroid `M` (partial-transversal formulation from
the Abstract and Section 2 proof): a partition `X : Fin ℓ → Set α` of `M.E` such that:
1. For all `i : Fin ℓ`, `((X i).ncard : ℝ) ≤ c * (k : ℝ)`, and
2. For all subsets `Y ⊆ M.E` satisfying `(Y ∩ X i).ncard ≤ 1` for every `i`, `Y` is `b`-colorable
   in `M`. -/
def IsBCDecomposition {α : Type*} (M : Matroid α) (k b : ℕ) (c : ℝ) {ℓ : ℕ}
    (X : Fin ℓ → Set α) : Prop :=
  IsGroundPartition M.E X ∧
    (∀ i : Fin ℓ, ((X i).ncard : ℝ) ≤ c * (k : ℝ)) ∧
    (∀ Y ⊆ M.E, (∀ i : Fin ℓ, (Y ∩ X i).ncard ≤ 1) → IsColorable M Y b)

/-- Unfolded definition of `IsBCDecomposition`. -/
theorem isBCDecomposition_def {α : Type*} (M : Matroid α) (k b : ℕ) (c : ℝ) {ℓ : ℕ}
    (X : Fin ℓ → Set α) :
    IsBCDecomposition M k b c X ↔
      IsGroundPartition M.E X ∧
        (∀ i : Fin ℓ, ((X i).ncard : ℝ) ≤ c * (k : ℝ)) ∧
        (∀ Y ⊆ M.E, (∀ i : Fin ℓ, (Y ∩ X i).ncard ≤ 1) → IsColorable M Y b) :=
  Iff.rfl

/-- A `(b, c)`-decomposition of a `k`-colorable matroid `M` (full-transversal formulation from
Section 1, Definition 1): a partition `X : Fin ℓ → Set α` of `M.E` into nonempty parts such that:
1. For all `i : Fin ℓ`, `((X i).ncard : ℝ) ≤ c * (k : ℝ)`, and
2. Every transversal `Y = {v 0, ..., v (ℓ - 1)}` with `v i ∈ X i` for all `i` is `b`-colorable in
   `M`. -/
def IsBCDecompositionFull {α : Type*} (M : Matroid α) (k b : ℕ) (c : ℝ) {ℓ : ℕ}
    (X : Fin ℓ → Set α) : Prop :=
  IsNonemptyGroundPartition M.E X ∧
    (∀ i : Fin ℓ, ((X i).ncard : ℝ) ≤ c * (k : ℝ)) ∧
    (∀ v : Fin ℓ → α, (∀ i : Fin ℓ, v i ∈ X i) → IsColorable M (range v) b)

/-- Unfolded definition of `IsBCDecompositionFull`. -/
theorem isBCDecompositionFull_def {α : Type*} (M : Matroid α) (k b : ℕ) (c : ℝ) {ℓ : ℕ}
    (X : Fin ℓ → Set α) :
    IsBCDecompositionFull M k b c X ↔
      IsNonemptyGroundPartition M.E X ∧
        (∀ i : Fin ℓ, ((X i).ncard : ℝ) ≤ c * (k : ℝ)) ∧
        (∀ v : Fin ℓ → α, (∀ i : Fin ℓ, v i ∈ X i) → IsColorable M (range v) b) :=
  Iff.rfl

/-- For any finite matroid `M` and any partition `X : Fin ℓ → Set α` of `M.E` into nonempty parts,
the partial-transversal formulation `IsBCDecomposition M k b c X` (Abstract and Proof of Theorem 3)
and the full-transversal formulation `IsBCDecompositionFull M k b c X` (Definition 1) are
equivalent. -/
theorem isBCDecomposition_iff_isBCDecompositionFull {α : Type*} {M : Matroid α} [M.Finite]
    {k b ℓ : ℕ} {c : ℝ} {X : Fin ℓ → Set α} (hne : ∀ i : Fin ℓ, (X i).Nonempty) :
    IsBCDecomposition M k b c X ↔ IsBCDecompositionFull M k b c X := by
  rw [isBCDecomposition_def, isBCDecompositionFull_def, isNonemptyGroundPartition_def]
  refine ⟨fun ⟨hpart, hcard, htrans⟩ ↦ ⟨⟨hpart, hne⟩, hcard, fun v hv ↦ ?_⟩,
    fun ⟨⟨hpart, _⟩, hcard, hfull⟩ ↦ ⟨hpart, hcard, fun Y hYE hY ↦ ?_⟩⟩
  · refine htrans (range v) (range_subset_iff.mpr fun i ↦ hpart.subset i (hv i)) fun i ↦ ?_
    have hsub : range v ∩ X i ⊆ {v i} := by
      rintro x ⟨⟨j, rfl⟩, hxi⟩
      rw [mem_singleton_iff]
      by_contra hne_ij
      have hij : j ≠ i := fun hEq ↦ hne_ij (congr_arg v hEq)
      exact (hpart.1 hij).le_bot ⟨hv j, hxi⟩
    exact (ncard_le_ncard hsub (finite_singleton (v i))).trans_eq (ncard_singleton (v i))
  · classical
    let v : Fin ℓ → α := fun i ↦
      if hYi : (Y ∩ X i).Nonempty then hYi.some else (hne i).some
    have hv_mem : ∀ i : Fin ℓ, v i ∈ X i := fun i ↦ by
      dsimp [v]
      split_ifs with hYi
      · exact hYi.some_mem.2
      · exact (hne i).some_mem
    have hY_sub : Y ⊆ range v := by
      intro y hy
      have hyU : y ∈ ⋃ i, X i := hpart.2.symm ▸ hYE hy
      obtain ⟨i, hyi⟩ := mem_iUnion.mp hyU
      have hYi : (Y ∩ X i).Nonempty := ⟨y, hy, hyi⟩
      have hvi_mem : v i ∈ Y ∩ X i := by simpa [v, hYi] using hYi.some_mem
      have hfin : (Y ∩ X i).Finite := M.ground_finite.subset (inter_subset_left.trans hYE)
      have hy_eq : y = v i := (ncard_le_one_iff hfin).mp (hY i) ⟨hy, hyi⟩ hvi_mem
      exact ⟨i, hy_eq.symm⟩
    exact (hfull v hv_mem).mono hY_sub

/-- A matroid `M` is `(b, c)`-decomposable with coloring parameter `k` (partial-transversal
formulation from the Abstract and Definition 1) if `M.Colorable k` and there exists a
`(b, c)`-decomposition `X : Fin ℓ → Set α` of `M`. -/
def IsBCDecomposable {α : Type*} (M : Matroid α) (k b : ℕ) (c : ℝ) : Prop :=
  M.Colorable k ∧ ∃ (ℓ : ℕ) (X : Fin ℓ → Set α), IsBCDecomposition M k b c X

/-- Unfolded definition of `IsBCDecomposable`. -/
theorem isBCDecomposable_def {α : Type*} (M : Matroid α) (k b : ℕ) (c : ℝ) :
    IsBCDecomposable M k b c ↔
      M.Colorable k ∧ ∃ (ℓ : ℕ) (X : Fin ℓ → Set α), IsBCDecomposition M k b c X :=
  Iff.rfl

/-- A matroid `M` is `(b, c)`-decomposable with coloring parameter `k` (full-transversal
formulation from Definition 1) if `M.Colorable k` and there exists a partition
`X : Fin ℓ → Set α` of `M.E` into nonempty parts forming a full-transversal `(b, c)`-decomposition
of `M`. -/
def IsBCDecomposableFull {α : Type*} (M : Matroid α) (k b : ℕ) (c : ℝ) : Prop :=
  M.Colorable k ∧ ∃ (ℓ : ℕ) (X : Fin ℓ → Set α), IsBCDecompositionFull M k b c X

/-- Unfolded definition of `IsBCDecomposableFull`. -/
theorem isBCDecomposableFull_def {α : Type*} (M : Matroid α) (k b : ℕ) (c : ℝ) :
    IsBCDecomposableFull M k b c ↔
      M.Colorable k ∧ ∃ (ℓ : ℕ) (X : Fin ℓ → Set α), IsBCDecompositionFull M k b c X :=
  Iff.rfl

/-- Filtering out any empty parts from a ground partition shows that `IsBCDecomposable M k b c` and
`IsBCDecomposableFull M k b c` are equivalent for every finite matroid `M`. -/
theorem isBCDecomposable_iff_isBCDecomposableFull {α : Type*} {M : Matroid α} [M.Finite]
    {k b : ℕ} {c : ℝ} :
    IsBCDecomposable M k b c ↔ IsBCDecomposableFull M k b c := by
  rw [isBCDecomposable_def, isBCDecomposableFull_def]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨ℓ, X, hX⟩
    rcases (isBCDecomposition_def M k b c X).mp hX with ⟨hpart, hcard, htrans⟩
    classical
    let S : Type := {i : Fin ℓ // (X i).Nonempty}
    let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
    let X' : Fin (Fintype.card S) → Set α := fun j ↦ X (e j).1
    have hne' : ∀ j, (X' j).Nonempty := fun j ↦ (e j).2
    refine ⟨Fintype.card S, X', (isBCDecomposition_iff_isBCDecompositionFull hne').mp ?_⟩
    rw [isBCDecomposition_def]
    refine ⟨⟨fun j₁ j₂ hj ↦ hpart.1 fun hEq ↦ hj (e.injective (Subtype.ext hEq)), ?_⟩,
      fun j ↦ hcard (e j).1, fun Y hYE hY ↦ htrans Y hYE fun i ↦ ?_⟩
    · ext x
      simp only [X', mem_iUnion, ← hpart.2]
      refine ⟨fun ⟨j, hxj⟩ ↦ ⟨(e j).1, hxj⟩, fun ⟨i, hxi⟩ ↦ ?_⟩
      exact ⟨e.symm ⟨i, ⟨x, hxi⟩⟩, by simpa using hxi⟩
    · by_cases hi : (X i).Nonempty
      · simpa [X'] using hY (e.symm ⟨i, hi⟩)
      · rw [not_nonempty_iff_eq_empty.mp hi, inter_empty, ncard_empty]
        exact Nat.zero_le 1
  · rintro ⟨ℓ, X, hX⟩
    have hne : ∀ i, (X i).Nonempty := ((isBCDecompositionFull_def M k b c X).mp hX).1.2
    exact ⟨ℓ, X, (isBCDecomposition_iff_isBCDecompositionFull hne).mpr hX⟩

/-- Monotonicity of `(b, c)`-decomposability in `b`: any `(b₁, c)`-decomposable matroid is also
`(b₂, c)`-decomposable whenever `b₁ ≤ b₂`. -/
theorem IsBCDecomposable.of_le_b {α : Type*} {M : Matroid α} {k b₁ b₂ : ℕ} {c : ℝ}
    (h : IsBCDecomposable M k b₁ c) (hb : b₁ ≤ b₂) :
    IsBCDecomposable M k b₂ c := by
  rcases (isBCDecomposable_def M k b₁ c).mp h with ⟨hk, ℓ, X, hX⟩
  rcases (isBCDecomposition_def M k b₁ c X).mp hX with ⟨hpart, hcard, htrans⟩
  exact ⟨hk, ℓ, X, hpart, hcard, fun Y hYE hY ↦ (htrans Y hYE hY).of_le hb⟩

/-- As noted after Definition 1 (`b = 1` partition reduction), a `(1, c)`-decomposition is a
partition `X` of `M.E` into parts of size at most `c * k` such that every partial transversal
`Y ⊆ M.E` with `(Y ∩ X i).ncard ≤ 1` is independent in `M`. -/
theorem isBCDecomposition_one_iff {α : Type*} {M : Matroid α} {k ℓ : ℕ} {c : ℝ}
    {X : Fin ℓ → Set α} :
    IsBCDecomposition M k 1 c X ↔
      IsGroundPartition M.E X ∧
        (∀ i : Fin ℓ, ((X i).ncard : ℝ) ≤ c * (k : ℝ)) ∧
        (∀ Y ⊆ M.E, (∀ i : Fin ℓ, (Y ∩ X i).ncard ≤ 1) → M.Indep Y) := by
  simp [isBCDecomposition_def]

/-- **Equivalence between `(1, c)`-decomposability and partition-matroid reductions**: a finite
`k`-colorable matroid `M` is `(1, c)`-decomposable (for `c ≥ 0`) if and only if `M` admits a
`⌊c * k⌋₊`-colorable partition-matroid reduction `N`. -/
theorem isBCDecomposable_one_iff_exists_partition_reduction {α : Type*} {M : Matroid α} [M.Finite]
    {k : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsBCDecomposable M k 1 c ↔
      M.Colorable k ∧
        ∃ N : Matroid α, N.IsReduction M ∧ N.IsPartitionMatroid ∧ N.Colorable ⌊c * (k : ℝ)⌋₊ := by
  have hck_nonneg : 0 ≤ c * (k : ℝ) := mul_nonneg hc (Nat.cast_nonneg k)
  rw [isBCDecomposable_def]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨ℓ, X, hX⟩
    rcases (isBCDecomposition_one_iff).mp hX with ⟨hpart, hcard, htrans⟩
    let N := partitionMatroid M.E X (fun _ ↦ 1) hpart.1
    have hN_fin : N.Finite := ⟨by simpa [N] using M.ground_finite⟩
    have hcov : M.E ⊆ ⋃ i, X i := hpart.2.symm.subset
    refine ⟨N, ⟨partitionMatroid_ground M.E X (fun _ ↦ 1) hpart.1, fun I hI ↦ ?_⟩,
      isUnitPartitionMatroid_partitionMatroid_one M.E X hpart.1 hcov |>.isPartitionMatroid,
      partitionMatroid_one_colorable_of_ncard_le hcov fun i ↦ ?_⟩
    · rw [partitionMatroid_indep_iff_of_subset hcov] at hI
      refine htrans I hI.1 fun i ↦ ?_
      have hfin : (I ∩ X i).Finite := M.ground_finite.subset (inter_subset_left.trans hI.1)
      have henc : ((I ∩ X i).ncard : ℕ∞) ≤ 1 := by
        rw [hfin.cast_ncard_eq]
        exact hI.2 i
      exact Nat.cast_le.mp henc
    · rw [inter_eq_right.mpr (hpart.subset i)]
      exact Nat.le_floor (hcard i)
  · rintro ⟨N₀, hr₀, hP₀, hcol₀⟩
    have hN₀_fin : N₀.Finite := ⟨hr₀.1 ▸ M.ground_finite⟩
    obtain ⟨N, hr₁, hU, hcol⟩ := hP₀.exists_isUnitPartitionMatroid_reduction hcol₀
    have hr : N.IsReduction M := hr₁.trans hr₀
    obtain ⟨S, hS, hsub, hcov, hN⟩ := Matroid.isUnitPartitionMatroid_iff.mp hU
    have hSfin : S.Finite := M.ground_finite.powerset.subset fun B hB ↦ hr.1 ▸ hsub B hB
    classical
    let _ : Fintype S := hSfin.fintype
    let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
    let X : Fin (Fintype.card S) → Set α := fun i ↦ (e i).1
    refine ⟨Fintype.card S, X, (isBCDecomposition_one_iff).mpr ⟨⟨?_, ?_⟩, fun i ↦ ?_, ?_⟩⟩
    · intro i j hij
      exact hS (e i).2 (e j).2 fun hEq ↦ hij (e.injective (Subtype.ext hEq))
    · ext x
      simp only [X, mem_iUnion]
      rw [← hr.1, ← hcov, mem_sUnion]
      exact ⟨fun ⟨i, hxi⟩ ↦ ⟨(e i).1, (e i).2, hxi⟩,
        fun ⟨B, hBS, hxB⟩ ↦ ⟨e.symm ⟨B, hBS⟩, by simpa using hxB⟩⟩
    · have hN_fin : N.Finite := ⟨hr.1 ▸ M.ground_finite⟩
      have hB_le : (X i).ncard ≤ ⌊c * (k : ℝ)⌋₊ := by
        rcases hcol with ⟨C, hC, hCU⟩
        have hsub_U : X i ⊆ ⋃ t : Fin ⌊c * (k : ℝ)⌋₊, (C t ∩ X i) := by
          intro x hx
          have hxE : x ∈ N.E := hsub (X i) (e i).2 hx
          rw [← hCU, mem_iUnion] at hxE
          obtain ⟨t, hxt⟩ := hxE
          exact mem_iUnion.mpr ⟨t, hxt, hx⟩
        have hcard_t : ∀ t : Fin ⌊c * (k : ℝ)⌋₊, (C t ∩ X i).ncard ≤ 1 := fun t ↦ by
          have ht := hC t
          rw [hN, partitionMatroid_indep_iff] at ht
          have hfin : (C t ∩ X i).Finite :=
            N.ground_finite.subset (inter_subset_right.trans (hsub _ (e i).2))
          have henc : ((C t ∩ X i).ncard : ℕ∞) ≤ 1 := by
            rw [hfin.cast_ncard_eq]
            exact ht.2.2 (e i)
          exact Nat.cast_le.mp henc
        have hfin_t : ∀ t, (C t ∩ X i).Finite := fun t ↦
          N.ground_finite.subset (inter_subset_right.trans (hsub _ (e i).2))
        have hnc_sum : (X i).ncard ≤ ∑ t : Fin ⌊c * (k : ℝ)⌋₊, (C t ∩ X i).ncard := by
          refine (ncard_le_ncard hsub_U (Set.finite_iUnion hfin_t)).trans ?_
          clear hsub_U hcard_t
          have hle : ∀ n (f : Fin n → Set α), (∀ t, (f t).Finite) →
              (⋃ t, f t).ncard ≤ ∑ t, (f t).ncard := fun n f hf ↦ by
            induction n with
            | zero => simp
            | succ n ih =>
              rw [show (⋃ t : Fin (n + 1), f t) = f 0 ∪ ⋃ t : Fin n, f t.succ by
                ext x; simp [Fin.exists_fin_succ], Fin.sum_univ_succ]
              exact (ncard_union_le _ _).trans (Nat.add_le_add_left (ih _ fun t ↦ hf t.succ) _)
          exact hle _ _ hfin_t
        calc (X i).ncard
            ≤ ∑ _t : Fin ⌊c * (k : ℝ)⌋₊, 1 :=
              hnc_sum.trans (Finset.sum_le_sum fun t _ ↦ hcard_t t)
          _ = ⌊c * (k : ℝ)⌋₊ := by simp
      exact (Nat.cast_le.mpr hB_le).trans (Nat.floor_le hck_nonneg)
    · intro Y hYE hY
      apply hr.2
      rw [hN, partitionMatroid_indep_iff_of_subset (by rw [← sUnion_eq_iUnion, hcov])]
      refine ⟨hr.1.symm ▸ hYE, fun B ↦ ?_⟩
      have hfin : (Y ∩ B.1).Finite := M.ground_finite.subset (inter_subset_left.trans hYE)
      rw [← hfin.cast_ncard_eq, ← Nat.cast_one, Nat.cast_le]
      simpa [X] using hY (e.symm B)

/-- Specializing `c = 2` connects `(1, 2)`-decomposability directly to `2 * k`-colorable
partition-matroid reductions (the `[berczi2019list]` conjecture). -/
theorem isBCDecomposable_one_two_iff {α : Type*} {M : Matroid α} [M.Finite] {k : ℕ} :
    IsBCDecomposable M k 1 (2 : ℝ) ↔
      M.Colorable k ∧
        ∃ N : Matroid α, N.IsReduction M ∧ N.IsPartitionMatroid ∧ N.Colorable (2 * k) := by
  rw [isBCDecomposable_one_iff_exists_partition_reduction (by norm_num)]
  have hfl : ⌊(2 : ℝ) * (k : ℝ)⌋₊ = 2 * k := by
    rw [show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  rw [hfl]

private lemma greedy_conflict_coloring {α : Type*} {h : ℕ} {S : Set α} (hSfin : S.Finite)
    (T : Finset α) (hTS : (T : Set α) ⊆ S) {ℓ : Fin h → ℕ}
    {X : ∀ i : Fin h, Fin (ℓ i) → Set α} (hpart : ∀ i, IsGroundPartition S (X i))
    {M : ℕ} (hM : 1 ≤ M) (hcard : ∀ i j, (X i j).ncard ≤ M) :
    ∃ f : α → Fin (h * (M - 1) + 1),
      ∀ col i j, ({e ∈ (T : Set α) | f e = col} ∩ X i j).ncard ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ ⟨0, Nat.succ_pos _⟩, fun _ _ _ ↦ ?_⟩
    simp
  | @insert a T haT ih =>
    have hTS' : (T : Set α) ⊆ S := (Finset.coe_subset.mpr (Finset.subset_insert a T)).trans hTS
    obtain ⟨f, hf⟩ := ih hTS'
    have haS : a ∈ S := hTS (Finset.mem_coe.mpr (Finset.mem_insert_self a T))
    let blk (i : Fin h) : Fin (ℓ i) := Classical.choose (mem_iUnion.mp ((hpart i).2.symm ▸ haS))
    have hblk (i : Fin h) : a ∈ X i (blk i) :=
      Classical.choose_spec (mem_iUnion.mp ((hpart i).2.symm ▸ haS))
    let bad : Finset (Fin (h * (M - 1) + 1)) :=
      Finset.univ.biUnion fun i : Fin h ↦
        (T.filter fun e ↦ e ∈ X i (blk i)).image f
    have hbad_card : bad.card ≤ h * (M - 1) := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ i : Fin h, ((T.filter fun e ↦ e ∈ X i (blk i)).image f).card
          ≤ ∑ i : Fin h, (T.filter fun e ↦ e ∈ X i (blk i)).card :=
            Finset.sum_le_sum fun i _ ↦ Finset.card_image_le
        _ ≤ ∑ _i : Fin h, (M - 1) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            let U := T.filter fun e ↦ e ∈ X i (blk i)
            have hUsub : insert a (U : Set α) ⊆ X i (blk i) :=
              insert_subset (hblk i) fun e he ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
            have haU_not : a ∉ (U : Set α) := fun hmem ↦
              haT (Finset.mem_filter.mp (Finset.mem_coe.mp hmem)).1
            have hfinX : (X i (blk i)).Finite := hSfin.subset ((hpart i).subset (blk i))
            have hle_ins : 1 + U.card ≤ (X i (blk i)).ncard := by
              have h1 : (insert a (U : Set α)).ncard ≤ (X i (blk i)).ncard :=
                ncard_le_ncard hUsub hfinX
              rw [ncard_insert_of_notMem haU_not U.finite_toSet, ncard_coe_finset] at h1
              omega
            have hle_blk := hcard i (blk i)
            change U.card ≤ M - 1
            omega
        _ = h * (M - 1) := by simp
    have hlt_univ : bad.card < (Finset.univ : Finset (Fin (h * (M - 1) + 1))).card := by
      simp only [Finset.card_fin]
      omega
    obtain ⟨col₀, hcol₀⟩ : ∃ c : Fin (h * (M - 1) + 1), c ∉ bad := by
      by_contra hnone
      push Not at hnone
      have hsub : (Finset.univ : Finset (Fin (h * (M - 1) + 1))) ⊆ bad := fun c _ ↦ hnone c
      exact hlt_univ.not_ge (Finset.card_le_card hsub)
    refine ⟨Function.update f a col₀, fun col i j ↦ ?_⟩
    rw [ncard_le_one_iff (toFinite _)]
    rintro x₁ x₂ ⟨⟨hx₁T, hfx₁⟩, hx₁X⟩ ⟨⟨hx₂T, hfx₂⟩, hx₂X⟩
    simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx₁T hx₂T
    rcases hx₁T with rfl | hx₁T <;> rcases hx₂T with rfl | hx₂T
    · rfl
    · exfalso
      have hji : j = blk i := by
        by_contra hne
        exact ((hpart i).1 hne).le_bot ⟨hx₁X, hblk i⟩
      subst hji
      have hfx₁' : col₀ = col := by simpa [Function.update_self] using hfx₁
      have hx₂_ne : x₂ ≠ x₁ := fun hEq ↦ haT (hEq ▸ hx₂T)
      have hfx₂' : f x₂ = col := by simpa [Function.update_of_ne hx₂_ne] using hfx₂
      apply hcol₀
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨x₂,
        Finset.mem_filter.mpr ⟨hx₂T, hx₂X⟩, hfx₂'.trans hfx₁'.symm⟩⟩
    · exfalso
      have hji : j = blk i := by
        by_contra hne
        exact ((hpart i).1 hne).le_bot ⟨hx₂X, hblk i⟩
      subst hji
      have hfx₂' : col₀ = col := by simpa [Function.update_self] using hfx₂
      have hx₁_ne : x₁ ≠ x₂ := fun hEq ↦ haT (hEq ▸ hx₁T)
      have hfx₁' : f x₁ = col := by simpa [Function.update_of_ne hx₁_ne] using hfx₁
      apply hcol₀
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨x₁,
        Finset.mem_filter.mpr ⟨hx₁T, hx₁X⟩, hfx₁'.trans hfx₂'.symm⟩⟩
    · have hx₁_ne : x₁ ≠ a := fun hEq ↦ haT (hEq ▸ hx₁T)
      have hx₂_ne : x₂ ≠ a := fun hEq ↦ haT (hEq ▸ hx₂T)
      have hfx₁' : f x₁ = col := by simpa [Function.update_of_ne hx₁_ne] using hfx₁
      have hfx₂' : f x₂ = col := by simpa [Function.update_of_ne hx₂_ne] using hfx₂
      exact (ncard_le_one_iff (toFinite _)).mp (hf col i j)
        ⟨⟨hx₁T, hfx₁'⟩, hx₁X⟩ ⟨⟨hx₂T, hfx₂'⟩, hx₂X⟩

/-- **Result of `[im2020matroid]` (Section 1, line 118)**: if `h ≥ 1` matroids `Ms 0, ..., Ms (h-1)`
on a common finite ground set `S` are each `(b, c)`-decomposable with coloring parameter `k`
(`0 ≤ c`), then their intersection can be colored with `m ≤ k * h * c * b ^ h` colors. -/
theorem imp20_intersection_colorable {α : Type*} {h : ℕ} (hh : 1 ≤ h)
    {Ms : Fin h → Matroid α} {S : Set α} (hSfin : S.Finite) (hE : ∀ i, (Ms i).E = S)
    {k b : ℕ} {c : ℝ} (hc : 0 ≤ c) (hdec : ∀ i, IsBCDecomposable (Ms i) k b c) :
    ∃ m : ℕ, (m : ℝ) ≤ (k : ℝ) * (h : ℝ) * c * (b : ℝ) ^ h ∧
      IsIntersectionColorable Ms S m := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · refine ⟨0, ?_, hE, Fin.elim0, fun i ↦ i.elim0, by simp⟩
    rw [Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg h)) hc)
      (pow_nonneg (Nat.cast_nonneg b) h)
  · let ℓ (i : Fin h) : ℕ := ((isBCDecomposable_def (Ms i) k b c).mp (hdec i)).2.choose
    let X (i : Fin h) : Fin (ℓ i) → Set α :=
      ((isBCDecomposable_def (Ms i) k b c).mp (hdec i)).2.choose_spec.choose
    have hX (i : Fin h) : IsBCDecomposition (Ms i) k b c (X i) :=
      ((isBCDecomposable_def (Ms i) k b c).mp (hdec i)).2.choose_spec.choose_spec
    have hpart (i : Fin h) : IsGroundPartition S (X i) := hE i ▸ (hX i).1
    have hcard (i : Fin h) (j : Fin (ℓ i)) : (X i j).ncard ≤ ⌊c * (k : ℝ)⌋₊ :=
      Nat.le_floor ((hX i).2.1 j)
    have hM_pos : 1 ≤ ⌊c * (k : ℝ)⌋₊ := by
      have i0 : Fin h := ⟨0, hh⟩
      obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp ((hpart i0).2.symm ▸ he₀)
      have hpos : 1 ≤ (X i0 j₀).ncard :=
        (ncard_pos (hSfin.subset ((hpart i0).subset j₀))).mpr ⟨e₀, hj₀⟩
      exact hpos.trans (hcard i0 j₀)
    have hb_pos : 1 ≤ b := by
      have i0 : Fin h := ⟨0, hh⟩
      have hcol0 : IsColorable (Ms i0) {e₀} b := by
        refine (hX i0).2.2 {e₀} (singleton_subset_iff.mpr ((hE i0).symm ▸ he₀)) fun j ↦ ?_
        exact (ncard_le_ncard inter_subset_left (finite_singleton e₀)).trans_eq (ncard_singleton e₀)
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · rw [isColorable_zero_iff] at hcol0
        exact (singleton_ne_empty e₀ hcol0).elim
      · exact hb
    obtain ⟨f, hf⟩ := greedy_conflict_coloring hSfin hSfin.toFinset (by simp) hpart hM_pos hcard
    let q : ℕ := h * (⌊c * (k : ℝ)⌋₊ - 1) + 1
    let Y (r : Fin q) : Set α := {e ∈ S | f e = r}
    have hY_sub (r : Fin q) : Y r ⊆ S := fun _ he ↦ he.1
    have hY_col (r : Fin q) (i : Fin h) : IsColorable (Ms i) (Y r) b := by
      refine (hX i).2.2 (Y r) ((hE i).symm ▸ hY_sub r) fun j ↦ ?_
      simpa [Y] using hf r i j
    let C (r : Fin q) (i : Fin h) : Fin b → Set α := (hY_col r i).choose
    have hC_ind (r : Fin q) (i : Fin h) (t : Fin b) : (Ms i).Indep (C r i t) :=
      (hY_col r i).choose_spec.1 t
    have hC_disj (r : Fin q) (i : Fin h) : Pairwise (Disjoint on C r i) :=
      (hY_col r i).choose_spec.2.1
    have hC_U (r : Fin q) (i : Fin h) : ⋃ t, C r i t = Y r :=
      (hY_col r i).choose_spec.2.2
    let idxEquiv : Fin (q * b ^ h) ≃ Fin q × (Fin h → Fin b) :=
      finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFinOfCardEq
        (by simp [Fintype.card_fin])).symm)
    let Z : Fin (q * b ^ h) → Set α := fun m ↦
      let p := idxEquiv m
      Y p.1 ∩ ⋂ i : Fin h, C p.1 i (p.2 i)
    refine ⟨q * b ^ h, ?_, hE, Z, fun m ↦ ?_, fun m₁ m₂ hm ↦ ?_, ?_⟩
    · have hq_le : q ≤ h * ⌊c * (k : ℝ)⌋₊ := by
        calc q = h * (⌊c * (k : ℝ)⌋₊ - 1) + 1 := rfl
          _ ≤ h * (⌊c * (k : ℝ)⌋₊ - 1) + h := Nat.add_le_add_left hh _
          _ = h * (⌊c * (k : ℝ)⌋₊ - 1 + 1) := by ring
          _ = h * ⌊c * (k : ℝ)⌋₊ := by rw [Nat.sub_add_cancel hM_pos]
      have hqR : (q : ℝ) ≤ (h : ℝ) * c * (k : ℝ) := by
        have h1 : (q : ℝ) ≤ (h : ℝ) * (⌊c * (k : ℝ)⌋₊ : ℝ) := by exact_mod_cast hq_le
        have h2 : (⌊c * (k : ℝ)⌋₊ : ℝ) ≤ c * (k : ℝ) :=
          Nat.floor_le (mul_nonneg hc (Nat.cast_nonneg k))
        calc (q : ℝ) ≤ (h : ℝ) * (⌊c * (k : ℝ)⌋₊ : ℝ) := h1
          _ ≤ (h : ℝ) * (c * (k : ℝ)) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg h)
          _ = (h : ℝ) * c * (k : ℝ) := by ring
      calc ((q * b ^ h : ℕ) : ℝ)
          = (q : ℝ) * (b : ℝ) ^ h := by push_cast; ring
        _ ≤ ((h : ℝ) * c * (k : ℝ)) * (b : ℝ) ^ h :=
            mul_le_mul_of_nonneg_right hqR (by positivity)
        _ = (k : ℝ) * (h : ℝ) * c * (b : ℝ) ^ h := by ring
    · refine ⟨inter_subset_left.trans (hY_sub _), fun i ↦ ?_⟩
      exact (hC_ind _ i _).subset (inter_subset_right.trans (iInter_subset _ i))
    · rw [Function.onFun, disjoint_left]
      intro e he₁ he₂
      rcases he₁ with ⟨⟨_, hfe₁⟩, hce₁⟩
      rcases he₂ with ⟨⟨_, hfe₂⟩, hce₂⟩
      by_cases hr : (idxEquiv m₁).1 = (idxEquiv m₂).1
      · have hg : (idxEquiv m₁).2 ≠ (idxEquiv m₂).2 := fun hEq ↦
          hm (idxEquiv.injective (Prod.ext hr hEq))
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hg
        have hc₁ : e ∈ C (idxEquiv m₁).1 i ((idxEquiv m₁).2 i) := mem_iInter.mp hce₁ i
        have hc₂ : e ∈ C (idxEquiv m₁).1 i ((idxEquiv m₂).2 i) := hr ▸ mem_iInter.mp hce₂ i
        exact (hC_disj (idxEquiv m₁).1 i hi).le_bot ⟨hc₁, hc₂⟩
      · exact hr (hfe₁.symm.trans hfe₂)
    · ext e
      simp only [Z, mem_iUnion]
      refine ⟨fun ⟨m, hm⟩ ↦ hY_sub _ hm.1, fun heS ↦ ?_⟩
      let r : Fin q := f e
      have heYr : e ∈ Y r := ⟨heS, rfl⟩
      have hex_g (i : Fin h) : ∃ t : Fin b, e ∈ C r i t := by
        simpa [← hC_U r i] using heYr
      let g : Fin h → Fin b := fun i ↦ Classical.choose (hex_g i)
      refine ⟨idxEquiv.symm (r, g), ?_⟩
      simp only [Equiv.apply_symm_apply]
      exact ⟨heYr, mem_iInter.mpr fun i ↦ Classical.choose_spec (hex_g i)⟩

/-- Natural-number version of `imp20_intersection_colorable` for integer `c : ℕ`. -/
theorem imp20_intersection_colorable_nat {α : Type*} {h : ℕ} (hh : 1 ≤ h)
    {Ms : Fin h → Matroid α} {S : Set α} (hSfin : S.Finite) (hE : ∀ i, (Ms i).E = S)
    {k b c : ℕ} (hdec : ∀ i, IsBCDecomposable (Ms i) k b (c : ℝ)) :
    IsIntersectionColorable Ms S (k * h * c * b ^ h) := by
  obtain ⟨m, hm_le, hm_col⟩ :=
    imp20_intersection_colorable hh hSfin hE (Nat.cast_nonneg c) hdec
  have hm_nat : m ≤ k * h * c * b ^ h := by
    rw [← Nat.cast_le (α := ℝ)]
    simpa [Nat.cast_mul, Nat.cast_pow] using hm_le
  exact hm_col.mono hm_nat

end BCDecomposition

end Papers.arxiv_2206_12896
