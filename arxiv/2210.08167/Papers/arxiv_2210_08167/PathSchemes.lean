module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "Combinations without
   specified separations", arXiv:2210.08167, https://arxiv.org/abs/2210.08167, DOI:
   https://doi.org/10.22049/CCO.2024.29370.1959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BoardTiling.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2210_08167.Defs

import PaperLib.Combinatorics.BoardTiling.Counting

/-!
# Path Schemes and Classical Separation-Free Cases (`arXiv:2210.08167`)

Formalizes the path-scheme simple graphs $P(n, \mathcal{Q})$ and their independent-set
bijections with $\mathcal{Q}$-separation-free subsets, together with the classical special cases
$\mathcal{Q} = \{1\}$ (Kaplansky binomial formula and Fibonacci board-tiling correspondence) and
$\mathcal{Q} = \{1, \dots, q\}$ (step-$q+1$ Fibonacci recurrence).

## Main declarations

- **Path schemes**: `pathScheme`, `pathSchemeIndepSetEquivSepFreeSubsets`,
  `pathSchemeIndepSetCardEquivSepFreeKSubsets`, `card_pathScheme_indepSet_eq_sepFreeCount`,
  `card_pathScheme_indepSet_card_eq_sepFreeKCount`, `card_indepSetFinset_pathScheme`.
- **Classical $\mathcal{Q} = \{1\}$ identities**: `sepFreeKSubsetsSingletonOneEquivChoose`,
  `card_sepFreeKSubsets_singleton_one`, `sepFreeKCount_singleton_one`,
  `sepFreeSubsetsSingletonOneEquivBoardTilings`, `card_sepFreeSubsets_singleton_one`,
  `sepFreeCount_singleton_one`.
- **Classical $\mathcal{Q} = \{1, \dots, q\}$ recurrence**: `sepFreeCount_Icc_recurrence`.

## Source correspondence

Source file: `Comb_01.tex` (`arXiv:2210.08167`):
- Section 1, lines 105–118 ($\mathcal{Q} = \{1\}$ and $\mathcal{Q} = \{1, \dots, q\}$):
  `sepFreeKSubsetsSingletonOneEquivChoose`, `card_sepFreeKSubsets_singleton_one`,
  `sepFreeSubsetsSingletonOneEquivBoardTilings`, `card_sepFreeSubsets_singleton_one`,
  `sepFreeCount_Icc_recurrence`.
- Section 1, lines 124–131 (path schemes $P(n, \mathcal{Q})$): `pathScheme`,
  `pathSchemeIndepSetEquivSepFreeSubsets`, `pathSchemeIndepSetCardEquivSepFreeKSubsets`,
  `card_pathScheme_indepSet_eq_sepFreeCount`, `card_pathScheme_indepSet_card_eq_sepFreeKCount`,
  `card_indepSetFinset_pathScheme`.
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

/-! ### Classical `Q = {1}` Bijections and Fibonacci / Binomial Counts -/

section SingletonOne

private lemma sep_one_orderEmb_gap {S : Finset ℕ} {k : ℕ} (hcard : #S = k)
    (hsep : IsSepFree {1} S) {i j : Fin k} (hij : i ≤ j) :
    S.orderEmbOfFin hcard i + 2 * (j.1 - i.1) ≤ S.orderEmbOfFin hcard j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  induction d generalizing j with
  | zero =>
    have hji : j = i := Fin.ext (by omega)
    subst hji; simp
  | succ d ih =>
    have hjk : j.1 < k := j.2
    have hj' := ih (j := ⟨i.1 + d, by omega⟩) (Fin.le_def.mpr (Nat.le_add_right _ _)) rfl
    have hlt : S.orderEmbOfFin hcard ⟨i.1 + d, by omega⟩ < S.orderEmbOfFin hcard j :=
      (S.orderEmbOfFin hcard).strictMono (Fin.lt_def.mpr (by dsimp; omega))
    have hne1 : S.orderEmbOfFin hcard j - S.orderEmbOfFin hcard ⟨i.1 + d, by omega⟩ ≠ 1 := by
      have hnot := isSepFree_iff_forall_lt.mp hsep _ (Finset.orderEmbOfFin_mem S hcard _)
        _ (Finset.orderEmbOfFin_mem S hcard j) hlt
      simpa using hnot
    dsimp at hj'; omega

private lemma sep_one_orderEmb_bounds {S : Finset ℕ} {n k : ℕ} (hsub : S ⊆ Finset.Icc 1 n)
    (hcard : #S = k) (hsep : IsSepFree {1} S) (i : Fin k) :
    1 + 2 * i.1 ≤ S.orderEmbOfFin hcard i ∧
      S.orderEmbOfFin hcard i + 2 * (k - 1 - i.1) ≤ n := by
  have hik : i.1 < k := i.2
  have h0 : 1 ≤ S.orderEmbOfFin hcard ⟨0, by omega⟩ :=
    (Finset.mem_Icc.mp (hsub (Finset.orderEmbOfFin_mem S hcard _))).1
  have hn : S.orderEmbOfFin hcard ⟨k - 1, by omega⟩ ≤ n :=
    (Finset.mem_Icc.mp (hsub (Finset.orderEmbOfFin_mem S hcard _))).2
  have hlo := sep_one_orderEmb_gap hcard hsep (i := ⟨0, by omega⟩) (j := i)
    (Fin.le_def.mpr (Nat.zero_le _))
  have hhi := sep_one_orderEmb_gap hcard hsep (i := i) (j := ⟨k - 1, by omega⟩)
    (Fin.le_def.mpr (by dsimp; omega))
  dsimp at hlo hhi
  have hdiff : k - 1 - i.1 = k - (1 + i.1) := by omega
  rw [hdiff] at hhi ⊢
  exact ⟨by omega, by omega⟩

private lemma strictMono_compress {S : Finset ℕ} {n k : ℕ} (hsub : S ⊆ Finset.Icc 1 n)
    (hcard : #S = k) (hsep : IsSepFree {1} S) :
    StrictMono (fun i : Fin k ↦ S.orderEmbOfFin hcard i - i.1) := fun i j hij ↦ by
  have hgap := sep_one_orderEmb_gap hcard hsep (le_of_lt hij)
  have hb := (sep_one_orderEmb_bounds hsub hcard hsep i).1
  have hij_lt : i.1 < j.1 := hij
  dsimp; omega

private def compressSingletonOne (n k : ℕ) (S : sepFreeKSubsets {1} n k) :
    (Finset.Icc 1 (n + 1 - k)).powersetCard k := by
  rcases mem_sepFreeKSubsets.mp S.2 with ⟨hsub, hcard, hsep⟩
  refine ⟨Finset.univ.image fun i : Fin k ↦ S.1.orderEmbOfFin hcard i - i.1,
    Finset.mem_powersetCard.mpr ⟨fun y hy ↦ ?_, ?_⟩⟩
  · rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩
    rcases sep_one_orderEmb_bounds hsub hcard hsep i with ⟨hlo, hhi⟩
    have hik : i.1 < k := i.2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Finset.card_image_of_injective _ (strictMono_compress hsub hcard hsep).injective,
      Finset.card_univ, Fintype.card_fin]

private def expandSingletonOne (n k : ℕ) (T : (Finset.Icc 1 (n + 1 - k)).powersetCard k) :
    sepFreeKSubsets {1} n k := by
  rcases Finset.mem_powersetCard.mp T.2 with ⟨hsub, hcard⟩
  have hmono : StrictMono (fun i : Fin k ↦ T.1.orderEmbOfFin hcard i + i.1) := fun i j hij ↦ by
    have he : T.1.orderEmbOfFin hcard i < T.1.orderEmbOfFin hcard j :=
      (T.1.orderEmbOfFin hcard).strictMono hij
    have hij_lt : i.1 < j.1 := hij
    dsimp; omega
  refine ⟨Finset.univ.image fun i : Fin k ↦ T.1.orderEmbOfFin hcard i + i.1,
    mem_sepFreeKSubsets.mpr ⟨fun x hx ↦ ?_, ?_, ?_⟩⟩
  · rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    rcases Finset.mem_Icc.mp (hsub (Finset.orderEmbOfFin_mem T.1 hcard i)) with ⟨h1, hhi⟩
    have hik : i.1 < k := i.2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
  · rw [isSepFree_iff_forall_lt]
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, -, rfl⟩
    have hij : i < j := hmono.lt_iff_lt.mp hxy
    have he : T.1.orderEmbOfFin hcard i < T.1.orderEmbOfFin hcard j :=
      (T.1.orderEmbOfFin hcard).strictMono hij
    have hij_lt : i.1 < j.1 := hij
    simp only [Finset.mem_singleton]; omega

/-- Kaplansky's order-preserving index-shift bijection between `k`-element `{1}`-separation-free
subsets of `{1, …, n}` and unrestricted `k`-element subsets of `{1, …, n + 1 - k}`. -/
def sepFreeKSubsetsSingletonOneEquivChoose (n k : ℕ) :
    sepFreeKSubsets {1} n k ≃ (Finset.Icc 1 (n + 1 - k)).powersetCard k where
  toFun := compressSingletonOne n k
  invFun := expandSingletonOne n k
  left_inv S := by
    apply Subtype.ext
    rcases mem_sepFreeKSubsets.mp S.2 with ⟨hsub, hcard, hsep⟩
    let T := compressSingletonOne n k S
    have hTcard : #T.1 = k := (Finset.mem_powersetCard.mp T.2).2
    have hf_eq : (fun i : Fin k ↦ S.1.orderEmbOfFin hcard i - i.1) = T.1.orderEmbOfFin hTcard :=
      Finset.orderEmbOfFin_unique hTcard (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
        (strictMono_compress hsub hcard hsep)
    change Finset.univ.image (fun i : Fin k ↦ T.1.orderEmbOfFin hTcard i + i.1) = S.1
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, ← hf_eq]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have hlo := (sep_one_orderEmb_bounds hsub hcard hsep i).1
      rw [← hi, show S.1.orderEmbOfFin hcard i - i.1 + i.1 = S.1.orderEmbOfFin hcard i by omega]
      exact Finset.orderEmbOfFin_mem S.1 hcard i
    · have hmem : x ∈ Set.range (S.1.orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hmem with ⟨i, rfl⟩
      have hlo := (sep_one_orderEmb_bounds hsub hcard hsep i).1
      exact ⟨i, by omega⟩
  right_inv T := by
    apply Subtype.ext
    rcases Finset.mem_powersetCard.mp T.2 with ⟨_, hcard⟩
    let S := expandSingletonOne n k T
    have hScard : #S.1 = k := (mem_sepFreeKSubsets.mp S.2).2.1
    have hg_mono : StrictMono (fun i : Fin k ↦ T.1.orderEmbOfFin hcard i + i.1) := fun i j hij ↦ by
      have he : T.1.orderEmbOfFin hcard i < T.1.orderEmbOfFin hcard j :=
        (T.1.orderEmbOfFin hcard).strictMono hij
      have hij_lt : i.1 < j.1 := hij
      dsimp; omega
    have hg_eq : (fun i : Fin k ↦ T.1.orderEmbOfFin hcard i + i.1) = S.1.orderEmbOfFin hScard :=
      Finset.orderEmbOfFin_unique hScard (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
        hg_mono
    change Finset.univ.image (fun i : Fin k ↦ S.1.orderEmbOfFin hScard i - i.1) = T.1
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, ← hg_eq, Nat.add_sub_cancel]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem T.1 hcard i, fun hx ↦ ?_⟩
    have hmem : x ∈ Set.range (T.1.orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    rcases hmem with ⟨i, rfl⟩; exact ⟨i, rfl⟩

/-- The number of `k`-element subsets of `{1, …, n}` with no two consecutive integers is
`(n + 1 - k).choose k`. -/
theorem card_sepFreeKSubsets_singleton_one (n k : ℕ) :
    #(sepFreeKSubsets {1} n k) = (n + 1 - k).choose k := by
  simpa [Fintype.card_coe, Finset.card_powersetCard] using
    Fintype.card_congr (sepFreeKSubsetsSingletonOneEquivChoose n k)

/-- Integer-indexed `{1}`-separation-free `k`-subset count:
`sepFreeKCount {1} n k = (n + 1 - k).choose k` for `n, k : ℕ`. -/
theorem sepFreeKCount_singleton_one (n k : ℕ) :
    sepFreeKCount {1} n k = (n + 1 - k).choose k := by
  rw [sepFreeKCount_ofNat, card_sepFreeKSubsets_singleton_one]

private lemma disjoint_domino_sq {S : Finset ℕ} {n i j : ℕ} (hi : i ∈ S)
    (hj : j ∈ Finset.Icc 1 (n + 1) \ (S ∪ S.image (· + 1))) :
    Disjoint ({i, i + 1} : Finset ℕ) ({j} : Finset ℕ) := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  rcases Finset.mem_singleton.mp hxB with rfl
  rcases Finset.mem_sdiff.mp hj with ⟨-, hjnot⟩
  simp only [Finset.mem_union, Finset.mem_image] at hjnot
  rcases Finset.mem_insert.mp hxA with rfl | hx1
  · exact hjnot (Or.inl hi)
  · exact hjnot (Or.inr ⟨i, hi, (Finset.mem_singleton.mp hx1).symm⟩)

private def tilingOfSepFreeOne (n : ℕ) (S : sepFreeSubsets {1} n) :
    Finpartition (Finset.Icc 1 (n + 1)) where
  parts := S.1.image (fun i ↦ ({i, i + 1} : Finset ℕ)) ∪
    (Finset.Icc 1 (n + 1) \ (S.1 ∪ S.1.image (· + 1))).image (fun j ↦ ({j} : Finset ℕ))
  supIndep := by
    rcases mem_sepFreeSubsets.mp S.2 with ⟨_, hsep⟩
    have hno_succ : ∀ i ∈ S.1, i + 1 ∉ S.1 := fun i hi hi1 ↦ by
      have h := isSepFree_iff_forall_lt.mp hsep i hi (i + 1) hi1 (Nat.lt_succ_self i)
      simp at h
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB; change Disjoint A B
    rcases Finset.mem_union.mp hA with hAdom | hAsq <;>
      rcases Finset.mem_union.mp hB with hBdom | hBsq
    · rcases Finset.mem_image.mp hAdom with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_image.mp hBdom with ⟨i₂, hi₂, rfl⟩
      have hne : i₁ ≠ i₂ := fun h ↦ hAB (by rw [h])
      rw [Finset.disjoint_left]; intro x hxA hxB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxA hxB
      rcases hxA with rfl | rfl <;> rcases hxB with hEq | hEq
      · exact hne hEq
      · exact hno_succ i₂ hi₂ (hEq ▸ hi₁)
      · exact hno_succ i₁ hi₁ (hEq.symm ▸ hi₂)
      · exact hne (Nat.succ.inj hEq)
    · rcases Finset.mem_image.mp hAdom with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hBsq with ⟨j, hj, rfl⟩
      exact disjoint_domino_sq hi hj
    · rcases Finset.mem_image.mp hAsq with ⟨j, hj, rfl⟩
      rcases Finset.mem_image.mp hBdom with ⟨i, hi, rfl⟩
      exact (disjoint_domino_sq hi hj).symm
    · rcases Finset.mem_image.mp hAsq with ⟨j₁, -, rfl⟩
      rcases Finset.mem_image.mp hBsq with ⟨j₂, -, rfl⟩
      exact Finset.disjoint_singleton.mpr fun h ↦ hAB (by rw [h])
  sup_parts := by
    rcases mem_sepFreeSubsets.mp S.2 with ⟨hsub, -⟩
    rw [Finset.sup_eq_biUnion]; ext x
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, id_eq, Finset.mem_Icc]
    refine ⟨fun ⟨P, hP, hxP⟩ ↦ ?_, fun ⟨hx1, hxn1⟩ ↦ ?_⟩
    · rcases hP with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · rcases Finset.mem_Icc.mp (hsub hi) with ⟨hi1, hin⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxP; omega
      · rcases Finset.mem_singleton.mp hxP with rfl
        exact Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1
    · by_cases hxS : x ∈ S.1
      · exact ⟨{x, x + 1}, Or.inl ⟨x, hxS, rfl⟩, by simp⟩
      · by_cases hxS1 : x ∈ S.1.image (· + 1)
        · rcases Finset.mem_image.mp hxS1 with ⟨i, hi, rfl⟩
          exact ⟨{i, i + 1}, Or.inl ⟨i, hi, rfl⟩, by simp⟩
        · exact ⟨{x}, Or.inr ⟨x, Finset.mem_sdiff.mpr
            ⟨Finset.mem_Icc.mpr ⟨hx1, hxn1⟩, by simp [hxS, hxS1]⟩, rfl⟩, by simp⟩
  bot_notMem := by simp

private lemma isBoardTiling_tilingOfSepFreeOne (n : ℕ) (S : sepFreeSubsets {1} n) :
    (tilingOfSepFreeOne n S).IsBoardTiling {1, 2} := by
  rcases mem_sepFreeSubsets.mp S.2 with ⟨hsub, -⟩
  rw [Finpartition.isBoardTiling_iff]; intro I hI
  rcases Finset.mem_union.mp hI with hdom | hsq
  · rcases Finset.mem_image.mp hdom with ⟨i, hi, rfl⟩
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (hsub hi)).1
    have hIcc : ({i, i + 1} : Finset ℕ) = Finset.Icc i (i + 1) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]; omega
    exact ⟨hIcc ▸ Finpartition.isContiguousInterval_Icc hi1 (Nat.le_succ i), by simp⟩
  · rcases Finset.mem_image.mp hsq with ⟨j, hj, rfl⟩
    exact ⟨Finpartition.isContiguousInterval_singleton
      (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).1, by simp⟩

private def sepFreeOneOfTiling (n : ℕ) (T : Finpartition (Finset.Icc 1 (n + 1))) :
    sepFreeSubsets {1} n :=
  ⟨(Finset.Icc 1 n).filter fun i ↦ ({i, i + 1} : Finset ℕ) ∈ T.parts, by
    refine mem_sepFreeSubsets.mpr ⟨Finset.filter_subset _ _, isSepFree_iff_forall_lt.mpr ?_⟩
    intro x hx y hy hxy hdiff
    simp only [Finset.mem_singleton] at hdiff
    have hyx : y = x + 1 := by omega
    subst hyx
    have hEq := T.eq_of_mem_parts (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      (a := x + 1) (by simp) (by simp)
    have hmem : x ∈ ({x + 1, x + 2} : Finset ℕ) := hEq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega⟩

/-- Explicit bijection between `{1}`-separation-free subsets `S` of `{1, …, n}` and
`{1, 2}`-board tilings of `{1, …, n + 1}`, sending `S` to the partition into dominoes `{i, i + 1}`
for `i ∈ S` and unit squares `{j}` on the remaining cells. -/
noncomputable def sepFreeSubsetsSingletonOneEquivBoardTilings (n : ℕ) :
    sepFreeSubsets {1} n ≃ Finpartition.boardTilings {1, 2} (n + 1) where
  toFun S := ⟨tilingOfSepFreeOne n S,
    Finpartition.mem_boardTilings.mpr (isBoardTiling_tilingOfSepFreeOne n S)⟩
  invFun T := sepFreeOneOfTiling n T.1
  left_inv S := by
    rcases mem_sepFreeSubsets.mp S.2 with ⟨hsub, -⟩
    apply Subtype.ext; ext i; simp only [sepFreeOneOfTiling, Finset.mem_filter]
    refine ⟨fun ⟨_, hmem⟩ ↦ ?_, fun hi ↦ ⟨hsub hi, ?_⟩⟩
    · simp only [tilingOfSepFreeOne, Finset.mem_union, Finset.mem_image] at hmem
      rcases hmem with ⟨i', hi', hEq⟩ | ⟨j, -, hEq⟩
      · have hi_mem : i ∈ ({i', i' + 1} : Finset ℕ) := hEq ▸ by simp
        have hi1_mem : i + 1 ∈ ({i', i' + 1} : Finset ℕ) := hEq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hi1_mem
        exact (show i = i' by omega) ▸ hi'
      · have hcard := congrArg Finset.card hEq; simp at hcard
    · simp only [tilingOfSepFreeOne, Finset.mem_union, Finset.mem_image]
      exact Or.inl ⟨i, hi, rfl⟩
  right_inv T := by
    apply Subtype.ext
    have hT := Finpartition.isBoardTiling_iff.mp (Finpartition.mem_boardTilings.mp T.2)
    set U := tilingOfSepFreeOne n (sepFreeOneOfTiling n T.1)
    have hsub : T.1.parts ⊆ U.parts := fun I hI ↦ by
      rcases hT I hI with ⟨hInt, hcard⟩
      rcases Finpartition.isContiguousInterval_iff.mp hInt with ⟨a, b, ha, hab, rfl⟩
      have hb_le : b ≤ n + 1 :=
        (Finset.mem_Icc.mp (T.1.subset hI (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))).2
      rw [Nat.card_Icc] at hcard
      rcases Set.mem_insert_iff.mp hcard with h1 | h2
      · have hba : b = a := by omega
        rw [hba, Finset.Icc_self] at hI ⊢
        simp only [U, tilingOfSepFreeOne, Finset.mem_union, Finset.mem_image]
        refine Or.inr ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨ha, hba ▸ hb_le⟩, ?_⟩, rfl⟩
        simp only [sepFreeOneOfTiling, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
          not_or, not_and, not_exists]
        refine ⟨fun _ hdom ↦ ?_, fun i ⟨_, hdom⟩ hai ↦ ?_⟩
        · have hc := congrArg Finset.card (T.1.eq_of_mem_parts hI hdom (a := a) (by simp) (by simp))
          simp at hc
        · have hc := congrArg Finset.card
            (T.1.eq_of_mem_parts hI hdom (a := a) (by simp) (by simp [hai.symm]))
          simp at hc
      · have hba : b = a + 1 := by have := Set.mem_singleton_iff.mp h2; omega
        have hpair : Finset.Icc a b = {a, a + 1} := by
          ext x; simp only [hba, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [hpair] at hI ⊢
        simp only [U, tilingOfSepFreeOne, sepFreeOneOfTiling, Finset.mem_union, Finset.mem_image,
          Finset.mem_filter, Finset.mem_Icc]
        exact Or.inl ⟨a, ⟨⟨ha, by omega⟩, hI⟩, rfl⟩
    ext I; refine ⟨fun hIU ↦ ?_, fun hIT ↦ hsub hIT⟩
    rcases U.nonempty_of_mem_parts hIU with ⟨x, hx⟩
    rcases T.1.exists_mem (U.subset hIU hx) with ⟨J, hJ, hxJ⟩
    exact (U.eq_of_mem_parts hIU (hsub hJ) hx hxJ).symm ▸ hJ

/-- The number of subsets of `{1, …, n}` with no two consecutive elements equals
`Nat.fib (n + 2)`. -/
theorem card_sepFreeSubsets_singleton_one (n : ℕ) :
    #(sepFreeSubsets {1} n) = Nat.fib (n + 2) := by
  have hcard := Fintype.card_congr (sepFreeSubsetsSingletonOneEquivBoardTilings n)
  simp only [Fintype.card_coe] at hcard
  rw [hcard, Finpartition.card_boardTilings_one_two]

/-- Integer-indexed `{1}`-separation-free subset count:
`sepFreeCount {1} n = Nat.fib (n + 2)` for every `n : ℕ`. -/
theorem sepFreeCount_singleton_one (n : ℕ) :
    sepFreeCount {1} n = Nat.fib (n + 2) := by
  rw [sepFreeCount_ofNat, card_sepFreeSubsets_singleton_one]

/-- Recurrence for $\mathcal{Q} = \{1, \dots, q\}$: for $n \ge q + 1$,
$S_n = S_{n-1} + S_{n-q-1}$ (where $S_m = 1$ for $-q \le m \le 0$). -/
theorem sepFreeCount_Icc_recurrence {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    sepFreeCount (Finset.Icc 1 q) n =
      sepFreeCount (Finset.Icc 1 q) (n - 1) +
        if q + 1 ≤ n then sepFreeCount (Finset.Icc 1 q) (n - q - 1) else 1 := by
  have hdisj : Disjoint
      ((sepFreeSubsets (Finset.Icc 1 q) n).filter fun S ↦ n ∉ S)
      ((sepFreeSubsets (Finset.Icc 1 q) n).filter fun S ↦ n ∈ S) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : sepFreeSubsets (Finset.Icc 1 q) n =
      ((sepFreeSubsets (Finset.Icc 1 q) n).filter fun S ↦ n ∉ S) ∪
      ((sepFreeSubsets (Finset.Icc 1 q) n).filter fun S ↦ n ∈ S) := by
    ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have h1 : #((sepFreeSubsets (Finset.Icc 1 q) n).filter fun S ↦ n ∉ S) =
      #(sepFreeSubsets (Finset.Icc 1 q) (n - 1)) := by
    congr 1; ext S; simp only [Finset.mem_filter, mem_sepFreeSubsets]
    refine ⟨fun ⟨⟨hsub, hsep⟩, hnS⟩ ↦ ⟨fun x hx ↦ ?_, hsep⟩, fun ⟨hsub, hsep⟩ ↦ ⟨⟨fun x hx ↦ ?_,
      hsep⟩, fun hnS ↦ ?_⟩⟩
    · rcases Finset.mem_Icc.mp (hsub hx) with ⟨hx1, hxn⟩
      exact Finset.mem_Icc.mpr ⟨hx1, by have : x ≠ n := fun h ↦ hnS (h ▸ hx); omega⟩
    · rcases Finset.mem_Icc.mp (hsub hx) with ⟨hx1, hxn1⟩
      exact Finset.mem_Icc.mpr ⟨hx1, by omega⟩
    · have := (Finset.mem_Icc.mp (hsub hnS)).2; omega
  have h2 : #((sepFreeSubsets (Finset.Icc 1 q) n).filter fun S ↦ n ∈ S) =
      if q + 1 ≤ n then #(sepFreeSubsets (Finset.Icc 1 q) (n - q - 1)) else 1 := by
    split_ifs with hqn
    · refine Finset.card_bij (fun S _ ↦ S.erase n) (fun S hS ↦ ?_) (fun S₁ h₁ S₂ h₂ hEq ↦ ?_)
        (fun T hT ↦ ?_)
      · rcases Finset.mem_filter.mp hS with ⟨hSmem, hnS⟩
        rcases mem_sepFreeSubsets.mp hSmem with ⟨hsub, hsep⟩
        refine mem_sepFreeSubsets.mpr ⟨fun x hx ↦ ?_, hsep.subset (Finset.erase_subset _ _)⟩
        rcases Finset.mem_erase.mp hx with ⟨hxne, hxS⟩
        rcases Finset.mem_Icc.mp (hsub hxS) with ⟨hx1, hxn⟩
        have hnot : n - x ∉ Finset.Icc 1 q :=
          isSepFree_iff_forall_lt.mp hsep x hxS n hnS (by omega)
        simp only [Finset.mem_Icc, not_and, not_le] at hnot
        exact Finset.mem_Icc.mpr ⟨hx1, by have := hnot (by omega); omega⟩
      · have hn1 := (Finset.mem_filter.mp h₁).2
        have hn2 := (Finset.mem_filter.mp h₂).2
        rw [← Finset.insert_erase hn1, ← Finset.insert_erase hn2, hEq]
      · rcases mem_sepFreeSubsets.mp hT with ⟨hsub, hsep⟩
        refine ⟨insert n T, Finset.mem_filter.mpr ⟨mem_sepFreeSubsets.mpr ⟨?_, ?_⟩,
          Finset.mem_insert_self _ _⟩, ?_⟩
        · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxT
          · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
          · rcases Finset.mem_Icc.mp (hsub hxT) with ⟨hx1, hxn⟩
            exact Finset.mem_Icc.mpr ⟨hx1, by omega⟩
        · rw [isSepFree_iff_forall_lt]; intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hxT <;>
            rcases Finset.mem_insert.mp hy with rfl | hyT
          · omega
          · have := (Finset.mem_Icc.mp (hsub hyT)).2; omega
          · have := (Finset.mem_Icc.mp (hsub hxT)).2
            simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
          · exact isSepFree_iff_forall_lt.mp hsep x hxT y hyT hxy
        · refine Finset.erase_insert fun hnT ↦ ?_
          have := (Finset.mem_Icc.mp (hsub hnT)).2; omega
    · have hsingle : (sepFreeSubsets (Finset.Icc 1 q) n).filter (fun S ↦ n ∈ S) = {{n}} := by
        ext S; simp only [Finset.mem_filter, mem_sepFreeSubsets, Finset.mem_singleton]
        refine ⟨fun ⟨⟨hsub, hsep⟩, hnS⟩ ↦ ?_, fun hEq ↦ ?_⟩
        · ext x; simp only [Finset.mem_singleton]
          refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hnS⟩
          by_contra hxne
          have hxlt : x < n := lt_of_le_of_ne (Finset.mem_Icc.mp (hsub hx)).2 hxne
          have h1x : 1 ≤ x := (Finset.mem_Icc.mp (hsub hx)).1
          have hnot := isSepFree_iff_forall_lt.mp hsep x hx n hnS hxlt
          simp only [Finset.mem_Icc] at hnot; omega
        · subst hEq
          exact ⟨⟨by simp [hn], isSepFree_singleton _ _⟩, Finset.mem_singleton_self _⟩
      rw [hsingle, Finset.card_singleton]
  simp only [sepFreeCount_ofNat]
  rw [hunion, Finset.card_union_of_disjoint hdisj, h1, h2]
  split_ifs with hqn
  · have hnat1 : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
    have hnat2 : ((n : ℤ) - q - 1) = ((n - q - 1 : ℕ) : ℤ) := by omega
    rw [hnat1, hnat2, sepFreeCount_ofNat, sepFreeCount_ofNat]
  · have hnat1 : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
    rw [hnat1, sepFreeCount_ofNat]

end SingletonOne

/-! ### Path Schemes and Independent-Set Equivalences -/

section PathScheme

/-- The path scheme $P(n, \mathcal{Q})$ on vertex set `↥(Finset.Icc 1 n)`, joining distinct
vertices `u` and `v` whenever `|u - v| ∈ Q`. -/
def pathScheme (n : ℕ) (Q : Finset ℕ) : SimpleGraph ↥(Finset.Icc 1 n) where
  Adj u v := (u : ℕ) ≠ (v : ℕ) ∧ Int.natAbs (((u : ℕ) : ℤ) - (v : ℕ)) ∈ Q
  symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, by rwa [← Int.natAbs_neg, neg_sub]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem pathScheme_adj {n : ℕ} {Q : Finset ℕ} {u v : ↥(Finset.Icc 1 n)} :
    (pathScheme n Q).Adj u v ↔
      (u : ℕ) ≠ (v : ℕ) ∧ Int.natAbs (((u : ℕ) : ℤ) - (v : ℕ)) ∈ Q := by rfl

/-- Decidability of adjacency in `pathScheme n Q`. -/
instance instDecidableRelPathSchemeAdj (n : ℕ) (Q : Finset ℕ) :
    DecidableRel (pathScheme n Q).Adj :=
  fun u v ↦
    inferInstanceAs (Decidable ((u : ℕ) ≠ (v : ℕ) ∧ Int.natAbs (((u : ℕ) : ℤ) - (v : ℕ)) ∈ Q))

private lemma isIndepSet_pathScheme_iff {n : ℕ} {Q : Finset ℕ}
    {s : Finset ↥(Finset.Icc 1 n)} :
    (pathScheme n Q).IsIndepSet (↑s : Set ↥(Finset.Icc 1 n)) ↔
      IsSepFree Q (s.map (Function.Embedding.subtype _)) := by
  rw [SimpleGraph.isIndepSet_iff, isSepFree_iff]
  refine ⟨fun h x hx y hy hne ↦ ?_, fun h u hu v hv _ hadj ↦ ?_⟩
  · rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
    exact fun hmem ↦ h hu hv (fun hEq ↦ hne (congrArg Subtype.val hEq)) ⟨hne, hmem⟩
  · rw [pathScheme_adj] at hadj
    exact h u.1 (Finset.mem_map_of_mem _ hu) v.1 (Finset.mem_map_of_mem _ hv) hadj.1 hadj.2

/-- Equivalence between finite independent sets of the path scheme `pathScheme n Q` and
`Q`-separation-free subsets of `{1, …, n}`. -/
def pathSchemeIndepSetEquivSepFreeSubsets (n : ℕ) (Q : Finset ℕ) :
    {s : Finset ↥(Finset.Icc 1 n) //
        (pathScheme n Q).IsIndepSet (↑s : Set ↥(Finset.Icc 1 n))} ≃
      sepFreeSubsets Q n where
  toFun s := ⟨s.1.map (Function.Embedding.subtype _), mem_sepFreeSubsets.mpr
    ⟨fun _ hx ↦ by rcases Finset.mem_map.mp hx with ⟨u, -, rfl⟩; exact u.2,
      isIndepSet_pathScheme_iff.mp s.2⟩⟩
  invFun S := ⟨S.1.subtype (· ∈ Finset.Icc 1 n), by
    rcases mem_sepFreeSubsets.mp S.2 with ⟨hsub, hsep⟩
    rwa [isIndepSet_pathScheme_iff, Finset.subtype_map_of_mem (fun _ hx ↦ hsub hx)]⟩
  left_inv s := by apply Subtype.ext; ext u; simp
  right_inv S := Subtype.ext
    (Finset.subtype_map_of_mem fun _ hx ↦ (mem_sepFreeSubsets.mp S.2).1 hx)

@[simp] theorem coe_pathSchemeIndepSetEquivSepFreeSubsets_apply (n : ℕ) (Q : Finset ℕ)
    (s : {s : Finset ↥(Finset.Icc 1 n) //
      (pathScheme n Q).IsIndepSet (↑s : Set ↥(Finset.Icc 1 n))}) :
    ((pathSchemeIndepSetEquivSepFreeSubsets n Q s : sepFreeSubsets Q n) :
      Finset ℕ) = s.1.map (Function.Embedding.subtype _) := by rfl

@[simp] theorem coe_pathSchemeIndepSetEquivSepFreeSubsets_symm_apply (n : ℕ) (Q : Finset ℕ)
    (S : sepFreeSubsets Q n) :
    ((pathSchemeIndepSetEquivSepFreeSubsets n Q).symm S).1 =
      S.1.subtype (· ∈ Finset.Icc 1 n) := by rfl

/-- Equivalence between `k`-element independent sets of `pathScheme n Q` and `k`-element
`Q`-separation-free subsets of `{1, …, n}`. -/
def pathSchemeIndepSetCardEquivSepFreeKSubsets (n k : ℕ) (Q : Finset ℕ) :
    {s : Finset ↥(Finset.Icc 1 n) //
        (pathScheme n Q).IsIndepSet (↑s : Set ↥(Finset.Icc 1 n)) ∧ #s = k} ≃
      sepFreeKSubsets Q n k where
  toFun s := ⟨s.1.map (Function.Embedding.subtype _), mem_sepFreeKSubsets.mpr
    ⟨fun _ hx ↦ by rcases Finset.mem_map.mp hx with ⟨u, -, rfl⟩; exact u.2,
      (Finset.card_map _).trans s.2.2, isIndepSet_pathScheme_iff.mp s.2.1⟩⟩
  invFun S := ⟨S.1.subtype (· ∈ Finset.Icc 1 n), by
    rcases mem_sepFreeKSubsets.mp S.2 with ⟨hsub, hcard, hsep⟩
    have hmap : (S.1.subtype (· ∈ Finset.Icc 1 n)).map (Function.Embedding.subtype _) = S.1 :=
      Finset.subtype_map_of_mem fun _ hx ↦ hsub hx
    exact ⟨by rwa [isIndepSet_pathScheme_iff, hmap],
      by rw [← Finset.card_map (Function.Embedding.subtype _), hmap, hcard]⟩⟩
  left_inv s := by apply Subtype.ext; ext u; simp
  right_inv S := Subtype.ext
    (Finset.subtype_map_of_mem fun _ hx ↦ (mem_sepFreeKSubsets.mp S.2).1 hx)

@[simp] theorem coe_pathSchemeIndepSetCardEquivSepFreeKSubsets_apply (n k : ℕ) (Q : Finset ℕ)
    (s : {s : Finset ↥(Finset.Icc 1 n) //
      (pathScheme n Q).IsIndepSet (↑s : Set ↥(Finset.Icc 1 n)) ∧ #s = k}) :
    ((pathSchemeIndepSetCardEquivSepFreeKSubsets n k Q s : sepFreeKSubsets Q n k) :
      Finset ℕ) = s.1.map (Function.Embedding.subtype _) := by rfl

@[simp] theorem coe_pathSchemeIndepSetCardEquivSepFreeKSubsets_symm_apply (n k : ℕ) (Q : Finset ℕ)
    (S : sepFreeKSubsets Q n k) :
    ((pathSchemeIndepSetCardEquivSepFreeKSubsets n k Q).symm S).1 =
      S.1.subtype (· ∈ Finset.Icc 1 n) := by rfl

/-- The number of independent sets of `pathScheme n Q` equals `sepFreeCount Q n`. -/
theorem card_pathScheme_indepSet_eq_sepFreeCount (n : ℕ) (Q : Finset ℕ) :
    Fintype.card {s : Finset ↥(Finset.Icc 1 n) //
        (pathScheme n Q).IsIndepSet (↑s : Set ↥(Finset.Icc 1 n))} =
      sepFreeCount Q n := by
  rw [Fintype.card_congr (pathSchemeIndepSetEquivSepFreeSubsets n Q), Fintype.card_coe,
    sepFreeCount_ofNat]

/-- The number of `k`-element independent sets of `pathScheme n Q` equals
`sepFreeKCount Q n k`. -/
theorem card_pathScheme_indepSet_card_eq_sepFreeKCount (n k : ℕ) (Q : Finset ℕ) :
    Fintype.card {s : Finset ↥(Finset.Icc 1 n) //
        (pathScheme n Q).IsIndepSet (↑s : Set ↥(Finset.Icc 1 n)) ∧ #s = k} =
      sepFreeKCount Q n k := by
  rw [Fintype.card_congr (pathSchemeIndepSetCardEquivSepFreeKSubsets n k Q), Fintype.card_coe,
    sepFreeKCount_ofNat]

/-- The cardinality of `(pathScheme n Q).indepSetFinset k` equals `sepFreeKCount Q n k`. -/
theorem card_indepSetFinset_pathScheme (n k : ℕ) (Q : Finset ℕ) :
    #((pathScheme n Q).indepSetFinset k) = sepFreeKCount Q n k := by
  rw [← card_pathScheme_indepSet_card_eq_sepFreeKCount, ← Fintype.card_coe]
  exact Fintype.card_congr ⟨fun s ↦ ⟨s.1, (SimpleGraph.isNIndepSet_iff _ _ _).mp
      (SimpleGraph.mem_indepSetFinset_iff.mp s.2)⟩,
    fun s ↦ ⟨s.1, SimpleGraph.mem_indepSetFinset_iff.mpr
      ((SimpleGraph.isNIndepSet_iff _ _ _).mpr s.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

end PathScheme

end Papers.arxiv_2210_08167
