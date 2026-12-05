module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Huang, Shihao Zhang, Lvzhou Li,
   "Quantum Algorithms for Identifying Hidden Strings with Applications to Matroid Problems",
   arXiv:2211.10667, https://arxiv.org/abs/2211.10667, DOI:
   https://doi.org/10.1016/j.tcs.2023.114255. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10667.MaxInnerProduct
public import Papers.arxiv_2211_10667.SubSetHSP
public import Papers.arxiv_2211_10667.ClassicalLowerBounds
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Minor.Restrict

/-!
# Applications to Identifying Bases of 2-Bases Matroids (Section 5)

This module formalizes Section 5 (Definitions 3–5 and the reduction from identifying bases of a
2-bases matroid to HSP) of Xiaowei Huang, Shihao Zhang, and Lvzhou Li,
*Quantum Algorithms for Identifying Hidden Strings with Applications to Matroid Problems*
(`arXiv:2211.10667`), using Mathlib's canonical `Matroid` carrier (`Mathlib.Combinatorics.Matroid`).

## Main definitions

* `Papers.arxiv_2211_10667.matroidBases`: the finset `ℬ(M)` of bases of a matroid on `Fin n`.
* `Papers.arxiv_2211_10667.IsKBaseMatroid`, `IsTwoBaseMatroid`: `k`-bases and `2`-bases
  matroids on ground set `Fin n` (`M.E = Set.univ`, `|ℬ(M)| = k`).
* `Papers.arxiv_2211_10667.matroidRank`: the rank function `r : 2^E → ℕ` (Definition 4).
* `Papers.arxiv_2211_10667.matroidIndepOracle`, `matroidRankOracle`: the independence oracle
  `O_i` and rank oracle `O_r` (Definition 5).
* `Papers.arxiv_2211_10667.indicatorVec`: the indicator-vector bijection `χ : 2^E → {0, 1}^n`.
* `Papers.arxiv_2211_10667.matroidOfDef3`: construction of a `Matroid (Fin n)` from Definition 3
  axioms I0–I2 via `IndepMatroid.ofFinite`.
* `Papers.arxiv_2211_10667.matroidOfHSPPair`: construction of a genuine 2-bases matroid on
  `Fin n` from any HSP pair `(s, s')` via `Matroid.ofIsBaseOfFinite`.

## Main results

* `Papers.arxiv_2211_10667.matroid_satisfies_def3`, `matroidOfDef3_indep_iff`: equivalence with
  Definition 3 (`def:matroid`).
* `Papers.arxiv_2211_10667.matroidRank_eq_sup_indep`: equivalence with Definition 4 (`def:rank`).
* `Papers.arxiv_2211_10667.indicatorVec_eq_sum_singleBit`, `natDot_indicatorVec`,
  `matroidRank_eq_max_inter`, `matroidRankOracle_eq_maxInnerProdOracle`,
  `matroidIndepOracle_eq_subSetOracle`: Section 5.2 oracle reductions.
* `Papers.arxiv_2211_10667.twoBaseMatroid_bases_isHSPPair`: every 2-bases matroid has two bases
  `B, B'` with `|B| = |B'|`, `|B △ B'| = 2`, and `IsHSPPair (χ B) (χ B')`.
* `Papers.arxiv_2211_10667.twoBaseMatroid_quantum_rank_oracle`,
  `twoBaseMatroid_quantum_rank_oracle_seven`, `twoBaseMatroid_quantum_indep_oracle`,
  `twoBaseMatroid_classical_lower_bounds`: quantum upper bounds (`O(1)` rank queries; `n/2 + O(√n)`
  independence queries) and classical lower bounds (`Ω(n / log₂ n)` rank; `n + Ω(1)` independence)
  for identifying the bases of a 2-bases matroid.
-/

public section

namespace Papers.arxiv_2211_10667

open Finset Cslib Cslib.BitString Cslib.Quantum

/-! ### Definitions 3–5 on canonical `Mathlib.Combinatorics.Matroid` -/

/-- The finset `ℬ(M)` of all bases of a matroid `M` on `Fin n`. -/
noncomputable def matroidBases {n : ℕ} (M : Matroid (Fin n)) : Finset (Finset (Fin n)) := by
  classical exact univ.filter fun B : Finset (Fin n) => M.IsBase (B : Set (Fin n))

theorem mem_matroidBases {n : ℕ} {M : Matroid (Fin n)} {B : Finset (Fin n)} :
    B ∈ matroidBases M ↔ M.IsBase (B : Set (Fin n)) := by
  classical
  simp [matroidBases]

/-- A matroid `M` on ground set `E = Fin n` (`M.E = Set.univ`) is a `k`-bases matroid if
`|ℬ(M)| = k` (`main.tex:723-724`). -/
@[expose] def IsKBaseMatroid {n : ℕ} (M : Matroid (Fin n)) (k : ℕ) : Prop :=
  M.E = Set.univ ∧ (matroidBases M).card = k

/-- A `2`-bases matroid on `Fin n` (`M.E = Set.univ` and `|ℬ(M)| = 2`). -/
@[expose] def IsTwoBaseMatroid {n : ℕ} (M : Matroid (Fin n)) : Prop :=
  IsKBaseMatroid M 2

/-- Every `Matroid (Fin n)` with `M.E = Set.univ` satisfies Definition 3 (`def:matroid`) axioms
**I0**, **I1**, **I2** (`main.tex:708-719`). -/
theorem matroid_satisfies_def3 {n : ℕ} (M : Matroid (Fin n)) :
    M.Indep (∅ : Set (Fin n)) ∧
    (∀ A' A : Finset (Fin n), A' ⊆ A → M.Indep (A : Set (Fin n)) → M.Indep (A' : Set (Fin n))) ∧
    (∀ A B : Finset (Fin n), M.Indep (A : Set (Fin n)) → M.Indep (B : Set (Fin n)) →
      A.card < B.card → ∃ x ∈ B \ A, M.Indep ((insert x A : Finset (Fin n)) : Set (Fin n))) := by
  refine ⟨M.empty_indep, fun A' A hsub hA => hA.subset (Finset.coe_subset.mpr hsub), ?_⟩
  intro A B hA hB hlt
  obtain ⟨x, hxB, hxA, hins⟩ := hA.augment_finset hB hlt
  exact ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hxA⟩, by simpa using hins⟩

/-- Conversely, any collection `I : Finset (Fin n) → Prop` satisfying Definition 3 axioms
**I0**, **I1**, **I2** defines a canonical `Matroid (Fin n)` with ground set `Set.univ`. -/
noncomputable def matroidOfDef3 {n : ℕ} (I : Finset (Fin n) → Prop)
    (hI0 : I ∅)
    (hI1 : ∀ A' A : Finset (Fin n), A' ⊆ A → I A → I A')
    (hI2 : ∀ A B : Finset (Fin n), I A → I B → A.card < B.card →
      ∃ x ∈ B \ A, I (insert x A)) : Matroid (Fin n) :=
  (IndepMatroid.ofFinite (E := (Set.univ : Set (Fin n))) Set.finite_univ
    (fun S => I (Set.toFinite S).toFinset)
    (by simpa using hI0)
    (fun S T hT hST => hI1 _ _ (by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx ⊢
      exact hST hx) hT)
    (fun S T hS hT hlt => by
      have hcard : (Set.toFinite S).toFinset.card < (Set.toFinite T).toFinset.card := by
        rw [Set.ncard_eq_toFinset_card S (Set.toFinite S),
          Set.ncard_eq_toFinset_card T (Set.toFinite T)] at hlt
        exact hlt
      obtain ⟨x, hx, hins⟩ := hI2 _ _ hS hT hcard
      rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hx
      refine ⟨x, hx.1, hx.2, ?_⟩
      have heq : (Set.toFinite (insert x S)).toFinset = insert x (Set.toFinite S).toFinset := by
        ext y; simp
      rwa [heq])
    (fun _ _ => Set.subset_univ _)).matroid

theorem matroidOfDef3_indep_iff {n : ℕ} (I : Finset (Fin n) → Prop)
    (hI0 : I ∅)
    (hI1 : ∀ A' A : Finset (Fin n), A' ⊆ A → I A → I A')
    (hI2 : ∀ A B : Finset (Fin n), I A → I B → A.card < B.card →
      ∃ x ∈ B \ A, I (insert x A))
    (A : Finset (Fin n)) :
    (matroidOfDef3 I hI0 hI1 hI2).E = Set.univ ∧
      ((matroidOfDef3 I hI0 hI1 hI2).Indep (A : Set (Fin n)) ↔ I A) := by
  refine ⟨rfl, ?_⟩
  change I (Set.toFinite (A : Set (Fin n))).toFinset ↔ I A
  have heq : (Set.toFinite (A : Set (Fin n))).toFinset = A := by ext x; simp
  rw [heq]

/-- **Definition 4 (`def:rank`, `main.tex:726-733`)**: the rank function `r(A)` of a matroid `M`
on `Fin n`, defined via Mathlib's `Matroid.eRk`. -/
noncomputable def matroidRank {n : ℕ} (M : Matroid (Fin n)) (A : Finset (Fin n)) : ℕ :=
  (M.eRk (A : Set (Fin n))).toNat

/-- Equivalence of `matroidRank` with Definition 4's formula
`r(A) = max { |X| : X ⊆ A, X ∈ ℐ }` (`main.tex:731`). -/
theorem matroidRank_eq_sup_indep {n : ℕ} {M : Matroid (Fin n)} (hE : M.E = Set.univ)
    (A : Finset (Fin n)) :
    matroidRank M A =
      by classical exact (A.powerset.filter fun X : Finset (Fin n) =>
        M.Indep (X : Set (Fin n))).sup Finset.card := by
  classical
  obtain ⟨I, hI⟩ := M.exists_isBasis (A : Set (Fin n)) (by rw [hE]; exact Set.subset_univ _)
  set Ifin : Finset (Fin n) := (Set.toFinite I).toFinset
  have hIcoe : (Ifin : Set (Fin n)) = I := Set.Finite.coe_toFinset _
  have hIA : Ifin ⊆ A := by
    intro x hx
    have : x ∈ (A : Set (Fin n)) := hI.subset (hIcoe ▸ Finset.mem_coe.mpr hx)
    exact Finset.mem_coe.mp this
  have hrk : matroidRank M A = Ifin.card := by
    rw [matroidRank, hI.eRk_eq_encard, ← hIcoe, Set.encard_coe_eq_coe_finsetCard,
      ENat.toNat_natCast]
  rw [hrk]
  apply le_antisymm
  · refine Finset.le_sup (f := Finset.card) ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIA, hIcoe.symm ▸ hI.indep⟩
  · refine Finset.sup_le fun X hX => ?_
    have ⟨hXA, hXind⟩ := Finset.mem_filter.mp hX
    have hXA' : (X : Set (Fin n)) ⊆ (A : Set (Fin n)) :=
      Finset.coe_subset.mpr (Finset.mem_powerset.mp hXA)
    have hle : M.eRk (X : Set (Fin n)) ≤ M.eRk (A : Set (Fin n)) := M.eRk_mono hXA'
    rw [hXind.eRk_eq_encard, hI.eRk_eq_encard, ← hIcoe, Set.encard_coe_eq_coe_finsetCard,
      Set.encard_coe_eq_coe_finsetCard] at hle
    exact_mod_cast hle

/-- **Definition 5 (`def:matroid-oracle`, `main.tex:736-742`)**: the matroid independence oracle
`O_i(A) = 1` iff `A ∈ ℐ(M)`. -/
noncomputable def matroidIndepOracle {n : ℕ} (M : Matroid (Fin n)) (A : Finset (Fin n)) : Bool := by
  classical exact decide (M.Indep (A : Set (Fin n)))

/-- **Definition 5 (`def:matroid-oracle`, `main.tex:736-742`)**: the matroid rank oracle
`O_r(A) = r(A)`. -/
noncomputable def matroidRankOracle {n : ℕ} (M : Matroid (Fin n)) (A : Finset (Fin n)) : ℕ :=
  matroidRank M A

/-! ### Indicator vector `χ` and Oracle Equivalences (Section 5.2) -/

/-- Indicator vector `χ(A) ∈ {0, 1}^n` of a subset `A ⊆ Fin n` (`main.tex:750-754`). -/
@[expose] def indicatorVec {n : ℕ} (A : Finset (Fin n)) : BitString n :=
  ofIdxSet A

theorem indicatorVec_eq_sum_singleBit {n : ℕ} (A : Finset (Fin n)) :
    indicatorVec A = ∑ e ∈ A, singleBit e := by
  induction A using Finset.induction_on with
  | empty =>
    funext j
    simp [indicatorVec, Bool.zero_eq_false]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih]
    funext j
    change ofIdxSet (insert a s) j = (singleBit a j ^^ ofIdxSet s j)
    by_cases hja : j = a
    · subst hja
      simp [ha]
    · simp [hja]

theorem idxSet_indicatorVec {n : ℕ} (A : Finset (Fin n)) : idxSet (indicatorVec A) = A :=
  idxSet_ofIdxSet A

theorem indicatorVec_idxSet {n : ℕ} (x : BitString n) : indicatorVec (idxSet x) = x :=
  ofIdxSet_idxSet x

theorem indicatorVec_injective {n : ℕ} : Function.Injective (indicatorVec (n := n)) :=
  fun _ _ h => by simpa [idxSet_indicatorVec] using congrArg idxSet h

/-- The integer inner product of indicator vectors equals intersection cardinality
(`main.tex:767-768`): `χ(A) · χ(B) = |A ∩ B|`. -/
theorem natDot_indicatorVec {n : ℕ} (A B : Finset (Fin n)) :
    natDot (indicatorVec A) (indicatorVec B) = (A ∩ B).card := by
  rw [natDot_eq_card_inter, idxSet_indicatorVec, idxSet_indicatorVec]

/-- The set of indicator vectors `{χ(B) : B ∈ ℬ(M)}` of the bases of `M`. -/
noncomputable def basesIndicatorSet {n : ℕ} (M : Matroid (Fin n)) : Finset (BitString n) :=
  (matroidBases M).image indicatorVec

/-- **Section 5.2 (`main.tex:765`)**: `r(A) = max { |A ∩ B| : B ∈ ℬ(M) }`. -/
theorem matroidRank_eq_max_inter {n : ℕ} {M : Matroid (Fin n)} (hE : M.E = Set.univ)
    (A : Finset (Fin n)) :
    matroidRank M A = (matroidBases M).sup fun B => (A ∩ B).card := by
  rw [matroidRank_eq_sup_indep hE]
  classical
  apply le_antisymm
  · refine Finset.sup_le fun X hX => ?_
    have ⟨hXA, hXind⟩ := Finset.mem_filter.mp hX
    have hXA' : X ⊆ A := Finset.mem_powerset.mp hXA
    obtain ⟨B, hB, hXB⟩ := hXind.exists_isBase_superset
    set Bfin : Finset (Fin n) := (Set.toFinite B).toFinset
    have hBcoe : (Bfin : Set (Fin n)) = B := Set.Finite.coe_toFinset _
    have hBmem : Bfin ∈ matroidBases M := mem_matroidBases.mpr (hBcoe.symm ▸ hB)
    have hXsub : X ⊆ A ∩ Bfin := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨hXA' hx,
        Finset.mem_coe.mp (hBcoe.symm ▸ hXB (Finset.mem_coe.mpr hx))⟩
    exact (Finset.card_le_card hXsub).trans
      (Finset.le_sup (f := fun B => (A ∩ B).card) hBmem)
  · refine Finset.sup_le fun B hB => ?_
    have hBase : M.IsBase (B : Set (Fin n)) := mem_matroidBases.mp hB
    have hind : M.Indep ((A ∩ B : Finset (Fin n)) : Set (Fin n)) :=
      hBase.indep.subset (by rw [Finset.coe_inter]; exact Set.inter_subset_right)
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_left, hind⟩)

/-- **Section 5.2 (`main.tex:775`)**: the matroid rank oracle `O_r(A)` coincides with the max inner
product oracle `O_max(χ(A))` for `S = {χ(B) : B ∈ ℬ(M)}`. -/
theorem matroidRankOracle_eq_maxInnerProdOracle {n : ℕ} {M : Matroid (Fin n)} (hE : M.E = Set.univ)
    (A : Finset (Fin n)) :
    matroidRankOracle M A = maxInnerProdOracle (basesIndicatorSet M) (indicatorVec A) := by
  rw [matroidRankOracle, matroidRank_eq_max_inter hE, basesIndicatorSet, maxInnerProdOracle_image]
  refine Finset.sup_congr rfl fun B _ => ?_
  exact (natDot_indicatorVec A B).symm

/-- **Section 5.2 (`main.tex:781-791`)**: the matroid independence oracle `O_i(A)` coincides with
the sub-set oracle `O_sub(χ(A))` for `S = {χ(B) : B ∈ ℬ(M)}`. -/
theorem matroidIndepOracle_eq_subSetOracle {n : ℕ} (M : Matroid (Fin n)) (A : Finset (Fin n)) :
    matroidIndepOracle M A = subSetOracle (basesIndicatorSet M) (indicatorVec A) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [matroidIndepOracle, decide_eq_true_eq, subSetOracle_eq_true, basesIndicatorSet,
    Finset.mem_image, mem_matroidBases, idxSet_indicatorVec]
  constructor
  · intro hA
    obtain ⟨B, hB, hAB⟩ := hA.exists_isBase_superset
    set Bfin : Finset (Fin n) := (Set.toFinite B).toFinset
    have hBcoe : (Bfin : Set (Fin n)) = B := Set.Finite.coe_toFinset _
    refine ⟨indicatorVec Bfin, ⟨Bfin, hBcoe.symm ▸ hB, rfl⟩, ?_⟩
    rw [idxSet_indicatorVec]
    intro x hx
    exact Finset.mem_coe.mp (hBcoe.symm ▸ hAB (Finset.mem_coe.mpr hx))
  · rintro ⟨s, ⟨B, hB, rfl⟩, hsub⟩
    rw [idxSet_indicatorVec] at hsub
    exact hB.indep.subset (Finset.coe_subset.mpr hsub)

/-! ### Characterization of 2-Bases Matroids as HSP Instances (Section 5.2) -/

/-- **Section 5.2 (`main.tex:793-798`)**: Every 2-bases matroid `M` on `Fin n` has `2 ≤ n` and two
distinct bases `B, B'` satisfying `|B| = |B'|`, `|(B \ B') ∪ (B' \ B)| = 2`, and
`IsHSPPair (χ(B)) (χ(B'))`. -/
theorem twoBaseMatroid_bases_isHSPPair {n : ℕ} {M : Matroid (Fin n)} (hM : IsTwoBaseMatroid M) :
    2 ≤ n ∧ ∃ B B' : Finset (Fin n),
      B ≠ B' ∧ matroidBases M = {B, B'} ∧
      B.card = B'.card ∧ ((B \ B') ∪ (B' \ B)).card = 2 ∧
      IsHSPPair (indicatorVec B) (indicatorVec B') := by
  obtain ⟨B, B', hne, hpair⟩ := Finset.card_eq_two.mp hM.2
  have hBase1 : M.IsBase (B : Set (Fin n)) := mem_matroidBases.mp (by rw [hpair]; simp)
  have hBase2 : M.IsBase (B' : Set (Fin n)) := mem_matroidBases.mp (by rw [hpair]; simp)
  have hcard_eq : B.card = B'.card := by
    have hnc := hBase1.ncard_eq_ncard_of_isBase hBase2
    simpa [Set.ncard_coe_finset] using hnc
  -- Show `(B \ B').card = 1` using the base exchange property.
  have hsdiff_pos : 0 < (B \ B').card := by
    by_contra h0
    have hsub : B ⊆ B' :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
    exact hne
      (Finset.coe_injective (hBase1.eq_of_subset_isBase hBase2 (Finset.coe_subset.mpr hsub)))
  have hsdiff_le_one : (B \ B').card ≤ 1 := by
    by_contra hgt
    obtain ⟨e, he⟩ := Finset.card_pos.mp hsdiff_pos
    have he_set : e ∈ (B : Set (Fin n)) \ (B' : Set (Fin n)) := by
      simpa using Finset.mem_sdiff.mp he
    obtain ⟨y, hy, hB3_set⟩ := hBase1.exchange hBase2 he_set
    set B3 : Finset (Fin n) := insert y (B.erase e)
    have hB3_coe : (B3 : Set (Fin n)) = insert y ((B : Set (Fin n)) \ {e}) := by
      ext z; simp [B3]
    have hB3_mem : B3 ∈ matroidBases M := mem_matroidBases.mpr (hB3_coe.symm ▸ hB3_set)
    have hB3_ne_B : B3 ≠ B := by
      intro heq
      have hyB : y ∈ B := heq ▸ Finset.mem_insert_self y _
      exact hy.2 (Finset.mem_coe.mpr hyB)
    have hB3_ne_B' : B3 ≠ B' := by
      have hcard_erase : 0 < ((B \ B').erase e).card := by
        rw [Finset.card_erase_of_mem he]; omega
      obtain ⟨e', he'⟩ := Finset.card_pos.mp hcard_erase
      have ⟨he'_ne, he'_sdiff⟩ := Finset.mem_erase.mp he'
      have ⟨he'B, he'B'⟩ := Finset.mem_sdiff.mp he'_sdiff
      intro heq
      have he'B3 : e' ∈ B3 := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he'_ne, he'B⟩)
      exact he'B' (heq ▸ he'B3)
    rw [hpair] at hB3_mem
    rcases Finset.mem_insert.mp hB3_mem with h1 | h2
    · exact hB3_ne_B h1
    · exact hB3_ne_B' (Finset.mem_singleton.mp h2)
  have hsdiff1 : (B \ B').card = 1 := by omega
  have hsdiff2 : (B' \ B).card = 1 := by
    have hnc := hBase1.ncard_sdiff_comm hBase2
    have h1 : (B \ B').card = ((B : Set (Fin n)) \ (B' : Set (Fin n))).ncard := by
      rw [← Finset.coe_sdiff, Set.ncard_coe_finset]
    have h2 : (B' \ B).card = ((B' : Set (Fin n)) \ (B : Set (Fin n))).ncard := by
      rw [← Finset.coe_sdiff, Set.ncard_coe_finset]
    omega
  have hdisj : Disjoint (B \ B') (B' \ B) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hsymm_card : ((B \ B') ∪ (B' \ B)).card = 2 := by
    rw [Finset.card_union_of_disjoint hdisj, hsdiff1, hsdiff2]
  have hidx_xor : idxSet (indicatorVec B + indicatorVec B') = (B \ B') ∪ (B' \ B) := by
    ext j
    simp only [mem_idxSet, Pi.add_apply, indicatorVec, Finset.mem_union, Finset.mem_sdiff]
    change (ofIdxSet B j ^^ ofIdxSet B' j) = true ↔ _
    by_cases h1 : j ∈ B <;> by_cases h2 : j ∈ B' <;> simp [h1, h2]
  have hhsp : IsHSPPair (indicatorVec B) (indicatorVec B') := by
    refine ⟨?_, ?_⟩
    · rw [← card_idxSet, ← card_idxSet, idxSet_indicatorVec, idxSet_indicatorVec, hcard_eq]
    · rw [← card_idxSet, hidx_xor, hsymm_card]
  exact ⟨hhsp.two_le_len, B, B', hne, hpair, hcard_eq, hsymm_card, hhsp⟩

/-- Conversely, every HSP pair `(s, s')` defines a genuine 2-bases matroid `M` on `Fin n` with
`M.E = Set.univ` and `ℬ(M) = {idxSet s, idxSet s'}`. -/
noncomputable def matroidOfHSPPair {n : ℕ} {s s' : BitString n} (h : IsHSPPair s s') :
    Matroid (Fin n) :=
  Matroid.ofIsBaseOfFinite (E := (Set.univ : Set (Fin n))) Set.finite_univ
    (fun X => X = (idxSet s : Set (Fin n)) ∨ X = (idxSet s' : Set (Fin n)))
    ⟨(idxSet s : Set (Fin n)), Or.inl rfl⟩
    (by
      obtain ⟨i, j, hij, hsi, hsj, hs'i, hs'j, hagree⟩ := h.exists_diff_indices
      have h1 : (idxSet s : Set (Fin n)) \ (idxSet s' : Set (Fin n)) = {i} := by
        ext l
        simp only [Set.mem_sdiff, Finset.mem_coe, mem_idxSet, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hls, hls'⟩
          by_contra hli
          by_cases hlj : l = j
          · subst hlj; simp [hsj] at hls
          · rw [hagree l hli hlj] at hls; exact hls' hls
        · rintro rfl; simp [hsi, hs'i]
      have h2 : (idxSet s' : Set (Fin n)) \ (idxSet s : Set (Fin n)) = {j} := by
        ext l
        simp only [Set.mem_sdiff, Finset.mem_coe, mem_idxSet, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hls', hls⟩
          by_contra hlj
          by_cases hli : l = i
          · subst hli; simp [hs'i] at hls'
          · rw [← hagree l hli hlj] at hls'; exact hls hls'
        · rintro rfl; simp [hsj, hs'j]
      intro B₁ B₂ hB₁ hB₂ e he
      rcases hB₁ with rfl | rfl <;> rcases hB₂ with rfl | rfl
      · simp at he
      · rw [h1] at he
        have hei : e = i := Set.mem_singleton_iff.mp he
        rw [hei]
        refine ⟨j, by rw [h2]; rfl, Or.inr ?_⟩
        ext l
        simp only [Set.mem_insert_iff, Set.mem_sdiff, Finset.mem_coe, mem_idxSet,
          Set.mem_singleton_iff]
        by_cases hlj : l = j
        · subst hlj; simp [hs'j]
        · by_cases hli : l = i
          · subst hli; simp [hij, hs'i]
          · simp [hlj, hli, hagree l hli hlj]
      · rw [h2] at he
        have hej : e = j := Set.mem_singleton_iff.mp he
        rw [hej]
        refine ⟨i, by rw [h1]; rfl, Or.inl ?_⟩
        ext l
        simp only [Set.mem_insert_iff, Set.mem_sdiff, Finset.mem_coe, mem_idxSet,
          Set.mem_singleton_iff]
        by_cases hli : l = i
        · subst hli; simp [hsi]
        · by_cases hlj : l = j
          · subst hlj; simp [hij.symm, hsj]
          · simp [hli, hlj, hagree l hli hlj]
      · simp at he)
    (fun _ _ => Set.subset_univ _)

theorem matroidBases_matroidOfHSPPair {n : ℕ} {s s' : BitString n} (h : IsHSPPair s s') :
    matroidBases (matroidOfHSPPair h) = {idxSet s, idxSet s'} := by
  ext B
  rw [mem_matroidBases, matroidOfHSPPair, Matroid.ofIsBaseOfFinite_isBase]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.coe_inj]

theorem isTwoBaseMatroid_matroidOfHSPPair {n : ℕ} {s s' : BitString n} (h : IsHSPPair s s') :
    IsTwoBaseMatroid (matroidOfHSPPair h) := by
  refine ⟨by rw [matroidOfHSPPair, Matroid.ofIsBaseOfFinite_E], ?_⟩
  rw [matroidBases_matroidOfHSPPair h]
  have hne : idxSet s ≠ idxSet s' := fun heq => h.ne (idxSet_injective heq)
  exact Finset.card_pair hne

theorem basesIndicatorSet_matroidOfHSPPair {n : ℕ} {s s' : BitString n} (h : IsHSPPair s s') :
    basesIndicatorSet (matroidOfHSPPair h) = {s, s'} := by
  rw [basesIndicatorSet, matroidBases_matroidOfHSPPair h, Finset.image_insert,
    Finset.image_singleton, indicatorVec_idxSet, indicatorVec_idxSet]

/-- Non-degenerate intended-domain witness: for every `n ≥ 2`, there exists a genuine 2-bases
matroid `M` on `Fin n`. -/
theorem exists_isTwoBaseMatroid {n : ℕ} (hn : 2 ≤ n) :
    ∃ M : Matroid (Fin n), IsTwoBaseMatroid M := by
  obtain ⟨s, s', h⟩ := exists_isHSPPair hn
  exact ⟨matroidOfHSPPair h, isTwoBaseMatroid_matroidOfHSPPair h⟩

/-! ### Headline Applications of Theorems 1, 2, and 3 to 2-Bases Matroids -/

/-- The quantum matroid rank oracle input `x ↦ O_r(idxSet x) ∈ ZMod (2 ^ answerBits n)`. -/
noncomputable def matroidRankOracleInput {n : ℕ} (M : Matroid (Fin n)) (x : BitString n) :
    ZMod (2 ^ answerBits n) :=
  (matroidRankOracle M (idxSet x) : ZMod (2 ^ answerBits n))

/-- The quantum matroid independence oracle input `q ↦ O_i(idxSet (equivFin⁻¹ q)) ∈ Bool`. -/
noncomputable def matroidIndepOracleInput {n : ℕ} (M : Matroid (Fin n)) (q : Fin (2 ^ n)) : Bool :=
  matroidIndepOracle M (idxSet ((BitString.equivFin n).symm q))

theorem matroidRankOracleInput_eq_maxOracleInput {n : ℕ} {M : Matroid (Fin n)}
    (hE : M.E = Set.univ) :
    matroidRankOracleInput M = maxOracleInput (basesIndicatorSet M) := by
  funext x
  rw [matroidRankOracleInput, maxOracleInput_apply, matroidRankOracle_eq_maxInnerProdOracle hE,
    indicatorVec_idxSet]

theorem matroidIndepOracleInput_eq_subSetOracleInput {n : ℕ} (M : Matroid (Fin n)) :
    matroidIndepOracleInput M = subSetOracleInput (basesIndicatorSet M) := by
  funext q
  rw [matroidIndepOracleInput, subSetOracleInput_apply, matroidIndepOracle_eq_subSetOracle M,
    indicatorVec_idxSet]

/-- Decode a candidate pair of matroid bases from Algorithm 2's measurement outcome. -/
@[expose] def decodeMatroidBases {n : ℕ} (ω : ℕ) (w : Fin ω → BitString n) :
    Option (Finset (Finset (Fin n))) :=
  (decodeHSP ω w).map (fun S => S.image idxSet)

/-- **Application of Theorem 1 (`ω = 7` queries) to 2-bases matroids (`main.tex:797-798`)**:
Algorithm 2 identifies the bases `ℬ(M)` of any 2-bases matroid `M` on `Fin n` in `7` queries to
the quantum matroid rank oracle `O_r`, with exact probability `3969 / 4096 > 0.95`. -/
theorem twoBaseMatroid_quantum_rank_oracle_seven {n : ℕ} {M : Matroid (Fin n)}
    (hM : IsTwoBaseMatroid M) :
    let ψ := runValue (addStep (V := ZMod (2 ^ answerBits n))) (alg2U n 7) (alg2Init n 7)
      (matroidRankOracleInput M) 7
    have hψ : ‖ψ‖ = 1 := by rw [norm_runValue, norm_alg2Init]
    measureOut ψ hψ (fun p => decodeMatroidBases 7 p.2.2) (some (matroidBases M)) =
      ENNReal.ofReal (3969 / 4096) ∧ (95 / 100 : ℝ) < 3969 / 4096 := by
  intro ψ hψ
  obtain ⟨_, B, B', _, hpair, _, _, hhsp⟩ := twoBaseMatroid_bases_isHSPPair hM
  have hS : basesIndicatorSet M = {indicatorVec B, indicatorVec B'} := by
    rw [basesIndicatorSet, hpair, Finset.image_insert, Finset.image_singleton]
  have horacle : matroidRankOracleInput M = maxOracleInput {indicatorVec B, indicatorVec B'} := by
    rw [matroidRankOracleInput_eq_maxOracleInput hM.1, hS]
  have hmap_eq : ∀ w : Fin 7 → BitString n,
      (decodeMatroidBases 7 w = some (matroidBases M)) ↔
        (decodeHSP 7 w = some {indicatorVec B, indicatorVec B'}) := by
    intro w
    rw [decodeMatroidBases]
    cases hdec : decodeHSP 7 w with
    | none => simp
    | some S =>
      simp only [Option.map_some, Option.some.injEq]
      constructor
      · intro hImg
        have h1 : S.image (indicatorVec ∘ idxSet) = {indicatorVec B, indicatorVec B'} := by
          rw [Finset.image_comp, hImg, hpair, Finset.image_insert, Finset.image_singleton]
        have hid : (indicatorVec ∘ idxSet : BitString n → BitString n) = id :=
          funext indicatorVec_idxSet
        rwa [hid, Finset.image_id] at h1
      · rintro rfl
        rw [Finset.image_insert, Finset.image_singleton, idxSet_indicatorVec, idxSet_indicatorVec,
          hpair]
  have hthm := theorem1_maxInnerProd_seven_queries hhsp
  refine ⟨?_, hthm.2.1⟩
  have hmeas_eq : measureOut ψ hψ (fun p => decodeMatroidBases 7 p.2.2) (some (matroidBases M)) =
      measureOut
        (runValue (addStep (V := ZMod (2 ^ answerBits n))) (alg2U n 7) (alg2Init n 7)
          (maxOracleInput {indicatorVec B, indicatorVec B'}) 7)
        (by rw [norm_runValue, norm_alg2Init])
        (fun p => decodeHSP 7 p.2.2) (some {indicatorVec B, indicatorVec B'}) := by
    rw [measureOut_eq_ofReal_measureProb, measureOut_eq_ofReal_measureProb]
    congr 1
    simp only [ψ, horacle]
    congr 1
    ext p
    simp [hmap_eq]
  rw [hmeas_eq]
  exact hthm.1

/-- **Application of Theorem 1 to 2-bases matroids (`main.tex:797-798`)**:
For any target probability `p < 1`, there is a constant `ω = O(1)` (independent of `n` and `M`)
such that Algorithm 2 identifies `ℬ(M)` for every 2-bases matroid `M` on `Fin n` in `ω` queries to
the quantum matroid rank oracle `O_r` with probability at least `p`. -/
theorem twoBaseMatroid_quantum_rank_oracle {p : ℝ} (hp : p < 1) :
    ∃ ω : ℕ, 1 ≤ ω ∧ ∀ {n : ℕ} {M : Matroid (Fin n)}, IsTwoBaseMatroid M →
      let ψ := runValue (addStep (V := ZMod (2 ^ answerBits n))) (alg2U n ω) (alg2Init n ω)
        (matroidRankOracleInput M) ω
      have hψ : ‖ψ‖ = 1 := by rw [norm_runValue, norm_alg2Init]
      ENNReal.ofReal p ≤
        measureOut ψ hψ (fun p => decodeMatroidBases ω p.2.2) (some (matroidBases M)) := by
  obtain ⟨ω, hω, hthm⟩ := theorem1_maxInnerProd hp
  refine ⟨ω, hω, fun {n M} hM => ?_⟩
  intro ψ hψ
  obtain ⟨_, B, B', _, hpair, _, _, hhsp⟩ := twoBaseMatroid_bases_isHSPPair hM
  have hS : basesIndicatorSet M = {indicatorVec B, indicatorVec B'} := by
    rw [basesIndicatorSet, hpair, Finset.image_insert, Finset.image_singleton]
  have horacle : matroidRankOracleInput M = maxOracleInput {indicatorVec B, indicatorVec B'} := by
    rw [matroidRankOracleInput_eq_maxOracleInput hM.1, hS]
  have hmap_eq : ∀ w : Fin ω → BitString n,
      (decodeMatroidBases ω w = some (matroidBases M)) ↔
        (decodeHSP ω w = some {indicatorVec B, indicatorVec B'}) := by
    intro w
    rw [decodeMatroidBases]
    cases hdec : decodeHSP ω w with
    | none => simp
    | some S =>
      simp only [Option.map_some, Option.some.injEq]
      constructor
      · intro hImg
        have h1 : S.image (indicatorVec ∘ idxSet) = {indicatorVec B, indicatorVec B'} := by
          rw [Finset.image_comp, hImg, hpair, Finset.image_insert, Finset.image_singleton]
        have hid : (indicatorVec ∘ idxSet : BitString n → BitString n) = id :=
          funext indicatorVec_idxSet
        rwa [hid, Finset.image_id] at h1
      · rintro rfl
        rw [Finset.image_insert, Finset.image_singleton, idxSet_indicatorVec, idxSet_indicatorVec,
          hpair]
  have hmeas_eq : measureOut ψ hψ (fun p => decodeMatroidBases ω p.2.2) (some (matroidBases M)) =
      measureOut
        (runValue (addStep (V := ZMod (2 ^ answerBits n))) (alg2U n ω) (alg2Init n ω)
          (maxOracleInput {indicatorVec B, indicatorVec B'}) ω)
        (by rw [norm_runValue, norm_alg2Init])
        (fun p => decodeHSP ω p.2.2) (some {indicatorVec B, indicatorVec B'}) := by
    rw [measureOut_eq_ofReal_measureProb, measureOut_eq_ofReal_measureProb]
    congr 1
    simp only [ψ, horacle]
    congr 1
    ext p
    simp [hmap_eq]
  rw [hmeas_eq]
  exact hthm hhsp

/-- **Application of Theorem 2 to 2-bases matroids (`main.tex:797-798`)**:
For any target probability `p < 1`, there exist constants `C > 0` and `B : ℕ` (independent of `n`
and `M`) such that for every `n ≥ 2` there is a query count `T = k + phase2Budget n B ≤ n/2 + C√n`
such that Algorithm 4 identifies `ℬ(M)` for every 2-bases matroid `M` on `Fin n` in `T` queries to
the quantum matroid independence oracle `O_i` with probability at least `p`. -/
theorem twoBaseMatroid_quantum_indep_oracle {p : ℝ} (hp : p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℕ, ∀ (n : ℕ), 2 ≤ n →
      ∃ k : ℕ,
        ((k + phase2Budget n B : ℕ) : ℝ) ≤ (n : ℝ) / 2 + C * Real.sqrt n ∧
        ∀ (M : Matroid (Fin n)), IsTwoBaseMatroid M →
          let ψ := run (alg4U n k B) (alg4Init n) (matroidIndepOracleInput M)
            (k + phase2Budget n B)
          have hψ : ‖ψ‖ = 1 := by rw [norm_run, norm_alg4Init]
          ENNReal.ofReal p ≤
            measureOut ψ hψ (fun p => (alg4Readout B p).image idxSet) (matroidBases M) := by
  obtain ⟨C, hC, B, hthm⟩ := theorem2_subset_hsp hp
  refine ⟨C, hC, B, fun n hn => ?_⟩
  obtain ⟨k, hk_le, hk_prob⟩ := hthm n hn
  refine ⟨k, hk_le, fun M hM => ?_⟩
  intro ψ hψ
  obtain ⟨_, B₁, B₂, _, hpair, _, _, hhsp⟩ := twoBaseMatroid_bases_isHSPPair hM
  have hS : basesIndicatorSet M = {indicatorVec B₁, indicatorVec B₂} := by
    rw [basesIndicatorSet, hpair, Finset.image_insert, Finset.image_singleton]
  have horacle :
      matroidIndepOracleInput M = subSetOracleInput {indicatorVec B₁, indicatorVec B₂} := by
    rw [matroidIndepOracleInput_eq_subSetOracleInput M, hS]
  have hread_eq : ∀ q : Fin (2 ^ n) × Bool × Alg4Work n,
      ((alg4Readout B q).image idxSet = matroidBases M) ↔
        (alg4Readout B q = {indicatorVec B₁, indicatorVec B₂}) := by
    intro q
    constructor
    · intro hImg
      have h1 : (alg4Readout B q).image (indicatorVec ∘ idxSet) =
          {indicatorVec B₁, indicatorVec B₂} := by
        rw [Finset.image_comp, hImg, hpair, Finset.image_insert, Finset.image_singleton]
      have hid : (indicatorVec ∘ idxSet : BitString n → BitString n) = id :=
        funext indicatorVec_idxSet
      rwa [hid, Finset.image_id] at h1
    · intro hEq
      rw [hEq, Finset.image_insert, Finset.image_singleton, idxSet_indicatorVec,
        idxSet_indicatorVec, hpair]
  have hmeas_eq :
      measureOut ψ hψ (fun p => (alg4Readout B p).image idxSet) (matroidBases M) =
      measureOut
        (run (alg4U n k B) (alg4Init n) (subSetOracleInput {indicatorVec B₁, indicatorVec B₂})
          (k + phase2Budget n B))
        (by rw [norm_run, norm_alg4Init])
        (alg4Readout B) {indicatorVec B₁, indicatorVec B₂} := by
    rw [measureOut_eq_ofReal_measureProb, measureOut_eq_ofReal_measureProb]
    congr 1
    simp only [ψ, horacle]
    congr 1
    ext q
    simp [hread_eq]
  rw [hmeas_eq]
  exact hk_prob (indicatorVec B₁) (indicatorVec B₂) hhsp

/-- The `Fin n`-valued rank oracle for a 2-bases matroid on `Fin n` (`n ≥ 1`). -/
noncomputable def matroidRankOracleFin {n : ℕ} (hn : 1 ≤ n) (M : Matroid (Fin n))
    (A : Finset (Fin n)) : Fin n :=
  ⟨min (matroidRankOracle M A) (n - 1), by omega⟩

/-- **Application of Theorem 3 to 2-bases matroids**:
For every `n ≥ 3`, any deterministic classical algorithm identifying `ℬ(M)` for every 2-bases
matroid `M` on `Fin n` requires:
1. at least `⌈log_n N⌉ ≥ (2 / 3) * (n / log₂ n)` queries to the matroid rank oracle `O_r`, and
2. at least `⌈log₂ N⌉ ≥ n` (`≥ n + 1` for `n ≥ 4`) queries to the independence oracle `O_i`. -/
theorem twoBaseMatroid_classical_lower_bounds {n : ℕ} (hn : 3 ≤ n) :
    (∀ (d : ℕ) (prog : OracleComp (fun _ : Finset (Fin n) => Fin n) (Finset (Finset (Fin n)))),
      prog.IsQueryBounded d →
      (∀ (M : Matroid (Fin n)), IsTwoBaseMatroid M →
        OracleComp.evalPure (matroidRankOracleFin (by omega) M) prog = matroidBases M) →
      ⌈Real.logb (n : ℝ) ((hspPairs n).card : ℝ)⌉₊ ≤ d ∧
        (2 / 3 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤ (d : ℝ)) ∧
    (∀ (t : DecisionTree (Finset (Fin n)) (Finset (Finset (Fin n)))),
      (∀ (M : Matroid (Fin n)), IsTwoBaseMatroid M →
        t.eval (matroidIndepOracle M) = matroidBases M) →
      ⌈Real.logb 2 ((hspPairs n).card : ℝ)⌉₊ ≤ t.depth ∧
        n ≤ t.depth ∧ (4 ≤ n → n + 1 ≤ t.depth)) := by
  have hthm := theorem3_classical_lower_bounds hn
  refine ⟨fun d prog hbound hsolve => ?_, fun t hsolve => ?_⟩
  · -- Translate `prog` from `Finset (Fin n)` queries to `BitString n` queries via `indicatorVec`.
    let liftProg : ∀ {β : Type}, OracleComp (fun _ : Finset (Fin n) => Fin n) β →
        OracleComp (fun _ : BitString n => Fin n) β :=
      fun p => p.rec (motive := fun _ => OracleComp (fun _ : BitString n => Fin n) _)
        (fun b => PFunctor.FreeM.pure b)
        (fun A _ ih => PFunctor.FreeM.liftBind (indicatorVec A) ih)
    have hlift_bound : ∀ {β : Type} {p : OracleComp (fun _ : Finset (Fin n) => Fin n) β} {m : ℕ},
        p.IsQueryBounded m → (liftProg p).IsQueryBounded m := by
      intro β p m hp
      induction hp with
      | pure b m => exact OracleComp.IsCostBounded.pure b m
      | liftBind A cont m _ ih =>
        exact OracleComp.IsCostBounded.liftBind (indicatorVec A) (fun a => liftProg (cont a)) m ih
    have hlift_eval : ∀ {β : Type} (p : OracleComp (fun _ : Finset (Fin n) => Fin n) β)
        (o : BitString n → Fin n),
        OracleComp.evalPure o (liftProg p) =
          OracleComp.evalPure (fun A => o (indicatorVec A)) p := by
      intro β p o
      induction p with
      | pure b => rfl
      | liftBind A cont ih => exact ih (o (indicatorVec A))
    let prog' : OracleComp (fun _ : BitString n => Fin n) (Finset (BitString n)) :=
      (fun Bs => Bs.image indicatorVec) <$> liftProg prog
    have hbound' : prog'.IsQueryBounded d :=
      (OracleComp.isCostBounded_map_iff _ (liftProg prog) d).mpr (hlift_bound hbound)
    have hmap_eval : ∀ (o : BitString n → Fin n)
        (p : OracleComp (fun _ : BitString n => Fin n) (Finset (Finset (Fin n)))),
        OracleComp.evalPure o ((fun Bs => Bs.image indicatorVec) <$> p) =
          (OracleComp.evalPure o p).image indicatorVec := by
      intro o p
      induction p with
      | pure b => rfl
      | liftBind x cont ih => exact ih (o x)
    refine hthm.1 d prog' hbound' fun S hS => ?_
    obtain ⟨s, s', h, rfl⟩ := mem_hspPairs.mp hS
    have hM : IsTwoBaseMatroid (matroidOfHSPPair h) := isTwoBaseMatroid_matroidOfHSPPair h
    have horacle_eq :
        (fun A => maxInnerProdOracleFin (by omega) ({s, s'} : Finset (BitString n))
          (indicatorVec A)) = matroidRankOracleFin (by omega) (matroidOfHSPPair h) := by
      funext A
      apply Fin.ext
      simp only [maxInnerProdOracleFin_val, matroidRankOracleFin,
        matroidRankOracle_eq_maxInnerProdOracle hM.1, basesIndicatorSet_matroidOfHSPPair h]
    change OracleComp.evalPure (maxInnerProdOracleFin (by omega) {s, s'})
      ((fun Bs => Bs.image indicatorVec) <$> liftProg prog) = {s, s'}
    rw [hmap_eval, hlift_eval, horacle_eq, hsolve (matroidOfHSPPair h) hM,
      matroidBases_matroidOfHSPPair h, Finset.image_insert, Finset.image_singleton,
      indicatorVec_idxSet, indicatorVec_idxSet]
  · -- Translate decision tree `t` via `DecisionTree.mapQueries` and `DecisionTree.map`.
    let t' : DecisionTree (BitString n) (Finset (BitString n)) :=
      (t.mapQueries indicatorVec).map fun Bs => Bs.image indicatorVec
    have hdepth : t'.depth = t.depth := by
      simp [t', DecisionTree.depth_map, DecisionTree.depth_mapQueries]
    have hres := hthm.2 t' fun S hS => ?_
    · rwa [hdepth] at hres
    · obtain ⟨s, s', h, rfl⟩ := mem_hspPairs.mp hS
      have hM : IsTwoBaseMatroid (matroidOfHSPPair h) := isTwoBaseMatroid_matroidOfHSPPair h
      have horacle_eq : (subSetOracle ({s, s'} : Finset (BitString n)) ∘ indicatorVec) =
          matroidIndepOracle (matroidOfHSPPair h) := by
        funext A
        simp only [Function.comp_apply, matroidIndepOracle_eq_subSetOracle (matroidOfHSPPair h),
          basesIndicatorSet_matroidOfHSPPair h]
      simp only [t', DecisionTree.eval_map, DecisionTree.eval_mapQueries, horacle_eq,
        hsolve (matroidOfHSPPair h) hM, matroidBases_matroidOfHSPPair h, Finset.image_insert,
        Finset.image_singleton, indicatorVec_idxSet]

end Papers.arxiv_2211_10667
