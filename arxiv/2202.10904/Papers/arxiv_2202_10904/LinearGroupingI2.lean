module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Levin, "The near exact bin covering
   problem", arXiv:2202.10904, https://arxiv.org/abs/2202.10904, DOI:
   https://doi.org/10.1007/s00453-024-01224-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10904.LinearGrouping
public import Papers.arxiv_2202_10904.NiceClassGrid
public import Papers.arxiv_2202_10904.ConfigLP_I2

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# L/M/S Classification and Linear Grouping for $I_2$ (`arXiv:2202.10904v1`, §5–5.1)

Formalizes the subproblem $I_2$ item subset, good-bin and near-exact rewards, certificate
half-coverage condition, the large/medium/small ($L/M/S$) classification of non-huge items,
rounded-down linear grouping on $\mathcal{H}' = L \cup \bigcup_\psi S(\psi, 2)$, distinct-size
and multiplicity vectors for the $I_2$ configuration LP, and the large-item trimming lemma.
All results are proved under standard Lean axioms.

## Main declarations

- `subproblemI2Set`, `nebcRewardOnU2`, `rewardI2`, `HasCertHalfI2`: canonical $I_2$ item subset,
  near-exact reward, good-bin reward, and half-certificate condition on $U_2$.
- `nonHugeList`, `largeList`, `medList`, `smallList`, `largeFinset`, `medFinset`, `smallFinset`:
  non-increasing $L/M/S$ classification of non-huge items with disjointness and monotonicity.
- `classListI2`, `groupedItemsI2`, `roundDownSizeI2`, `distinctSizesI2`, `sTypeI2`, `nuI2`:
  rounded-down linear grouping on $\mathcal{H}'$ with distinct-size count
  $\le \varepsilon^{-2} k^4$.
- `trimLargeItems`: large-item trimming preserving `B \ L` with total size in `[1, C)`.

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 5 (lines 296–310, $L/M/S$ partition and rounded-down instance) and Section 5.1
  (lines 322, 357, large-item trimming).
-/

public section

namespace Papers.arxiv_2202_10904

section SubproblemI2Base

/-- Subproblem $I_2$ item subset: all non-huge items together with `firstItems k s ψ (cert ψ).2`
for each huge-item class `ψ`. -/
noncomputable def subproblemI2Set (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (cert : CertificateVec k) :
    Finset (Fin n) := by
  classical
  exact nonHugeFinset k s ∪ Finset.univ.biUnion fun ψ ↦ firstItems k s ψ (cert ψ).2

theorem subproblemI2Set_def (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (cert : CertificateVec k) :
    subproblemI2Set k s cert =
      nonHugeFinset k s ∪ Finset.univ.biUnion fun ψ ↦ firstItems k s ψ (cert ψ).2 := by
  rfl

@[simp]
theorem mem_subproblemI2Set_iff {k n : ℕ} {s : Fin n → ℝ} {cert : CertificateVec k} {j : Fin n} :
    j ∈ subproblemI2Set k s cert ↔
      j ∈ nonHugeFinset k s ∨ ∃ ψ : Fin (hugeClassCount k), j ∈ firstItems k s ψ (cert ψ).2 := by
  classical
  simp [subproblemI2Set_def]

theorem nonHugeFinset_subset_subproblemI2Set (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (cert : CertificateVec k) :
    nonHugeFinset k s ⊆ subproblemI2Set k s cert := by
  rw [subproblemI2Set_def]
  exact Finset.subset_union_left

theorem firstItems_subset_subproblemI2Set (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (cert : CertificateVec k) (ψ : Fin (hugeClassCount k)) :
    firstItems k s ψ (cert ψ).2 ⊆ subproblemI2Set k s cert := by
  rw [subproblemI2Set_def]
  exact (Finset.subset_biUnion_of_mem (fun ψ ↦ firstItems k s ψ (cert ψ).2)
    (Finset.mem_univ ψ)).trans Finset.subset_union_right

/-- Near-exact reward (`1 ≤ binSize s B < 1 + Δ`) on a sub-partition `P : Finpartition U`. -/
noncomputable def nebcRewardOnU2 {n : ℕ} (Δ : ℝ) (s : Fin n → ℝ) {U : Finset (Fin n)}
    (P : Finpartition U) : ℕ := by
  classical
  exact (P.parts.filter fun B ↦ IsNearExactBin Δ s B).card

theorem nebcRewardOnU2_def {n : ℕ} (Δ : ℝ) (s : Fin n → ℝ) {U : Finset (Fin n)}
    (P : Finpartition U) :
    nebcRewardOnU2 Δ s P = (@Finset.filter (Finset (Fin n)) (fun B ↦ IsNearExactBin Δ s B)
      (Classical.decPred _) P.parts).card := by
  rfl

theorem nebcRewardOnU2_eq_card_filter {n : ℕ} (Δ : ℝ) (s : Fin n → ℝ) {U : Finset (Fin n)}
    (P : Finpartition U) [DecidablePred (fun B ↦ IsNearExactBin Δ s B)] :
    nebcRewardOnU2 Δ s P = (P.parts.filter fun B ↦ IsNearExactBin Δ s B).card := by
  classical
  rw [nebcRewardOnU2_def]
  congr 1; ext B; simp

/-- Number of good $I_2$ bins (`1 ≤ binSize s B < 1 + 3 / k`) in a partition `P` of `U`. -/
noncomputable def rewardI2 (k : ℕ) {n : ℕ} (s : Fin n → ℝ) {U : Finset (Fin n)}
    (P : Finpartition U) : ℕ := by
  classical
  exact (P.parts.filter fun B ↦ IsGoodBinI2 (1 / (k : ℝ)) s B).card

theorem rewardI2_def (k : ℕ) {n : ℕ} (s : Fin n → ℝ) {U : Finset (Fin n)}
    (P : Finpartition U) :
    rewardI2 k s P = (@Finset.filter (Finset (Fin n))
      (fun B ↦ IsGoodBinI2 (1 / (k : ℝ)) s B) (Classical.decPred _) P.parts).card := by
  rfl

theorem rewardI2_eq_card_filter (k : ℕ) {n : ℕ} (s : Fin n → ℝ) {U : Finset (Fin n)}
    (P : Finpartition U) [DecidablePred (fun B ↦ IsGoodBinI2 (1 / (k : ℝ)) s B)] :
    rewardI2 k s P = (P.parts.filter fun B ↦ IsGoodBinI2 (1 / (k : ℝ)) s B).card := by
  classical
  rw [rewardI2_def]
  congr 1; ext B; simp

theorem rewardI2_le_parts_card (k : ℕ) {n : ℕ} (s : Fin n → ℝ) {U : Finset (Fin n)}
    (P : Finpartition U) : rewardI2 k s P ≤ P.parts.card := by
  classical
  rw [rewardI2_eq_card_filter]
  exact Finset.card_filter_le _ _

/-- Certificate half-coverage condition for $I_2$: for every huge class `ψ`, the good $I_2$ bins
of `P` together contain at least `(cert ψ).2 / 2` items of class `ψ`. -/
def HasCertHalfI2 (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (cert : CertificateVec k)
    {U : Finset (Fin n)} (P : Finpartition U) : Prop := by
  classical
  exact ∀ ψ : Fin (hugeClassCount k),
    ((cert ψ).2 : ℝ) / 2 ≤
      ∑ B ∈ P.parts.filter (IsGoodBinI2 (1 / (k : ℝ)) s),
        ((B ∩ hugeClassFinset k s ψ).card : ℝ)

theorem hasCertHalfI2_def (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (cert : CertificateVec k)
    {U : Finset (Fin n)} (P : Finpartition U) :
    HasCertHalfI2 k s cert P =
      (∀ ψ : Fin (hugeClassCount k),
        ((cert ψ).2 : ℝ) / 2 ≤
          ∑ B ∈ @Finset.filter (Finset (Fin n)) (IsGoodBinI2 (1 / (k : ℝ)) s)
            (Classical.decPred _) P.parts,
            ((B ∩ hugeClassFinset k s ψ).card : ℝ)) := by
  rfl

theorem hasCertHalfI2_iff (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (cert : CertificateVec k)
    {U : Finset (Fin n)} (P : Finpartition U)
    [DecidablePred (IsGoodBinI2 (1 / (k : ℝ)) s)] :
    HasCertHalfI2 k s cert P ↔
      ∀ ψ : Fin (hugeClassCount k),
        ((cert ψ).2 : ℝ) / 2 ≤
          ∑ B ∈ P.parts.filter (IsGoodBinI2 (1 / (k : ℝ)) s),
            ((B ∩ hugeClassFinset k s ψ).card : ℝ) := by
  classical
  rw [hasCertHalfI2_def]
  refine forall_congr' fun ψ ↦ ?_
  have hf : @Finset.filter (Finset (Fin n)) (IsGoodBinI2 (1 / (k : ℝ)) s)
      (Classical.decPred _) P.parts = P.parts.filter (IsGoodBinI2 (1 / (k : ℝ)) s) := by
    ext B; simp
  rw [hf]

end SubproblemI2Base

section LMSClassification

private noncomputable def sortedNonIncreasing {n : ℕ} (S : Finset (Fin n)) (s : Fin n → ℝ) :
    List (Fin n) := by
  classical
  let key : Fin n → Lex (OrderDual ℝ × OrderDual (Fin n)) :=
    fun j ↦ toLex (OrderDual.toDual (s j), OrderDual.toDual j)
  exact ((S.image key).sort (· ≤ ·)).map fun x ↦ OrderDual.ofDual (ofLex x).2

private theorem length_sortedNonIncreasing {n : ℕ} (S : Finset (Fin n)) (s : Fin n → ℝ) :
    (sortedNonIncreasing S s).length = S.card := by
  classical
  let key : Fin n → Lex (OrderDual ℝ × OrderDual (Fin n)) :=
    fun j ↦ toLex (OrderDual.toDual (s j), OrderDual.toDual j)
  have hinj : Function.Injective key := fun a b h ↦ by
    simpa [key] using congrArg (fun x ↦ OrderDual.ofDual (ofLex x).2) h
  change (((S.image key).sort (· ≤ ·)).map
    (fun x ↦ OrderDual.ofDual (ofLex x).2)).length = S.card
  rw [List.length_map, Finset.length_sort, Finset.card_image_of_injective _ hinj]

private theorem mem_sortedNonIncreasing_iff {n : ℕ} (S : Finset (Fin n)) (s : Fin n → ℝ)
    {j : Fin n} :
    j ∈ sortedNonIncreasing S s ↔ j ∈ S := by
  classical
  dsimp only [sortedNonIncreasing]
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_image]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ by simpa using h ▸ ha,
    fun hj ↦ ⟨toLex (OrderDual.toDual (s j), OrderDual.toDual j), ⟨j, hj, rfl⟩, rfl⟩⟩

private theorem nodup_sortedNonIncreasing {n : ℕ} (S : Finset (Fin n)) (s : Fin n → ℝ) :
    (sortedNonIncreasing S s).Nodup := by
  classical
  dsimp only [sortedNonIncreasing]
  refine ((S.image _).sort_nodup (· ≤ ·)).map_on fun x hx y hy hxy ↦ ?_
  rw [Finset.mem_sort, Finset.mem_image] at hx hy
  rcases hx with ⟨a, _, rfl⟩; rcases hy with ⟨b, _, rfl⟩
  rw [show a = b by simpa using hxy]

private theorem antitone_sortedNonIncreasing {n : ℕ} (S : Finset (Fin n)) (s : Fin n → ℝ)
    {i j : ℕ} (hij : i ≤ j) (hj : j < (sortedNonIncreasing S s).length) :
    s (sortedNonIncreasing S s)[j] ≤ s (sortedNonIncreasing S s)[i] := by
  classical
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · dsimp only [sortedNonIncreasing] at hj ⊢
    let key : Fin n → Lex (OrderDual ℝ × OrderDual (Fin n)) :=
      fun a ↦ toLex (OrderDual.toDual (s a), OrderDual.toDual a)
    let proj : Lex (OrderDual ℝ × OrderDual (Fin n)) → Fin n :=
      fun x ↦ OrderDual.ofDual (ofLex x).2
    let L := (S.image key).sort (· ≤ ·)
    have hjL : j < L.length := by simpa [L] using hj
    have hiL : i < L.length := lt_trans hlt hjL
    have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort (S.image key) (· ≤ ·))
      i j hiL hjL hlt
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hiL))
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hjL))
    change s (L.map proj)[j] ≤ s (L.map proj)[i]
    rw [List.getElem_map, List.getElem_map, ← ha, ← hb]
    have hle' : key a ≤ key b := by simpa [ha, hb] using hle
    rcases Prod.Lex.le_iff.mp hle' with hlt' | ⟨heq', _⟩
    · exact OrderDual.ofDual_le_ofDual.mpr hlt'.le
    · exact OrderDual.ofDual_le_ofDual.mpr heq'.le

/-- Canonical non-increasing sorted list of non-huge items `nonHugeFinset k s`. -/
noncomputable def nonHugeList (k : ℕ) {n : ℕ} (s : Fin n → ℝ) : List (Fin n) :=
  sortedNonIncreasing (nonHugeFinset k s) s

theorem length_nonHugeList (k : ℕ) {n : ℕ} (s : Fin n → ℝ) :
    (nonHugeList k s).length = (nonHugeFinset k s).card :=
  length_sortedNonIncreasing _ _

theorem mem_nonHugeList_iff {k n : ℕ} {s : Fin n → ℝ} {j : Fin n} :
    j ∈ nonHugeList k s ↔ j ∈ nonHugeFinset k s :=
  mem_sortedNonIncreasing_iff _ _

theorem nodup_nonHugeList (k : ℕ) {n : ℕ} (s : Fin n → ℝ) :
    (nonHugeList k s).Nodup :=
  nodup_sortedNonIncreasing _ _

theorem antitone_nonHugeList_size {k n : ℕ} {s : Fin n → ℝ} {i j : ℕ}
    (hij : i ≤ j) (hj : j < (nonHugeList k s).length) :
    s (nonHugeList k s)[j] ≤ s (nonHugeList k s)[i] :=
  antitone_sortedNonIncreasing _ _ hij hj

theorem pairwise_nonHugeList_size (k : ℕ) {n : ℕ} (s : Fin n → ℝ) :
    (nonHugeList k s).Pairwise (fun a b ↦ s b ≤ s a) :=
  List.pairwise_iff_getElem.mpr fun _ _ _ hj hij ↦ antitone_nonHugeList_size hij.le hj

/-- Large non-huge items list `L`: first `(β + 1) * invEps` items of `nonHugeList k s`. -/
noncomputable def largeList (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) : List (Fin n) :=
  (nonHugeList k s).take ((β + 1) * invEps)

/-- Medium non-huge items list `M`: next `β` items of `nonHugeList k s`. -/
noncomputable def medList (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) : List (Fin n) :=
  ((nonHugeList k s).drop ((β + 1) * invEps)).take β

/-- Small non-huge items list `S`: remaining items of `nonHugeList k s`. -/
noncomputable def smallList (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) : List (Fin n) :=
  (nonHugeList k s).drop ((β + 1) * invEps + β)

theorem largeList_def (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) :
    largeList invEps k s β = (nonHugeList k s).take ((β + 1) * invEps) := by rfl

theorem medList_def (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) :
    medList invEps k s β = ((nonHugeList k s).drop ((β + 1) * invEps)).take β := by rfl

theorem smallList_def (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) :
    smallList invEps k s β = (nonHugeList k s).drop ((β + 1) * invEps + β) := by rfl

/-- Finset `L` of large non-huge items. -/
noncomputable def largeFinset (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) : Finset (Fin n) :=
  (largeList invEps k s β).toFinset

/-- Finset `M` of medium non-huge items. -/
noncomputable def medFinset (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) : Finset (Fin n) :=
  (medList invEps k s β).toFinset

/-- Finset `S` of small non-huge items. -/
noncomputable def smallFinset (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) : Finset (Fin n) :=
  (smallList invEps k s β).toFinset

theorem largeFinset_def (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) :
    largeFinset invEps k s β = (largeList invEps k s β).toFinset := by rfl

theorem medFinset_def (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) :
    medFinset invEps k s β = (medList invEps k s β).toFinset := by rfl

theorem smallFinset_def (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) :
    smallFinset invEps k s β = (smallList invEps k s β).toFinset := by rfl

theorem append_large_med_small (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) :
    largeList invEps k s β ++ medList invEps k s β ++ smallList invEps k s β =
      nonHugeList k s := by
  rw [largeList_def, medList_def, smallList_def, List.append_assoc]
  have hdrop : ((nonHugeList k s).drop ((β + 1) * invEps)).drop β =
      (nonHugeList k s).drop ((β + 1) * invEps + β) := by
    rw [List.drop_drop, Nat.add_comm]
  rw [← hdrop, List.take_append_drop, List.take_append_drop]

theorem nodup_largeList (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) :
    (largeList invEps k s β).Nodup := (nodup_nonHugeList k s).take

theorem nodup_medList (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) :
    (medList invEps k s β).Nodup := ((nodup_nonHugeList k s).drop).take

theorem nodup_smallList (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) :
    (smallList invEps k s β).Nodup := (nodup_nonHugeList k s).drop

theorem disjoint_largeFinset_medFinset (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) :
    Disjoint (largeFinset invEps k s β) (medFinset invEps k s β) := by
  have hnd := nodup_nonHugeList k s
  rw [← append_large_med_small invEps k s β, List.append_assoc, List.nodup_append] at hnd
  rw [largeFinset_def, medFinset_def, Finset.disjoint_left]
  exact fun j h1 h2 ↦ hnd.2.2 j (List.mem_toFinset.mp h1) j
    (List.mem_append_left _ (List.mem_toFinset.mp h2)) rfl

theorem disjoint_largeFinset_smallFinset (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) :
    Disjoint (largeFinset invEps k s β) (smallFinset invEps k s β) := by
  have hnd := nodup_nonHugeList k s
  rw [← append_large_med_small invEps k s β, List.append_assoc, List.nodup_append] at hnd
  rw [largeFinset_def, smallFinset_def, Finset.disjoint_left]
  exact fun j h1 h2 ↦ hnd.2.2 j (List.mem_toFinset.mp h1) j
    (List.mem_append_right _ (List.mem_toFinset.mp h2)) rfl

theorem disjoint_medFinset_smallFinset (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) :
    Disjoint (medFinset invEps k s β) (smallFinset invEps k s β) := by
  have hnd := nodup_nonHugeList k s
  rw [← append_large_med_small invEps k s β, List.append_assoc, List.nodup_append] at hnd
  have hnd2 := (List.nodup_append.mp hnd.2.1).2.2
  rw [medFinset_def, smallFinset_def, Finset.disjoint_left]
  exact fun j h1 h2 ↦ hnd2 j (List.mem_toFinset.mp h1) j (List.mem_toFinset.mp h2) rfl

theorem largeFinset_union_medFinset_union_smallFinset (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (β : ℕ) :
    largeFinset invEps k s β ∪ medFinset invEps k s β ∪ smallFinset invEps k s β =
      nonHugeFinset k s := by
  ext j
  rw [Finset.mem_union, Finset.mem_union, largeFinset_def, medFinset_def, smallFinset_def,
    List.mem_toFinset, List.mem_toFinset, List.mem_toFinset, ← mem_nonHugeList_iff,
    ← append_large_med_small invEps k s β]
  simp [or_assoc]

theorem largeFinset_subset_nonHugeFinset (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) :
    largeFinset invEps k s β ⊆ nonHugeFinset k s := by
  rw [← largeFinset_union_medFinset_union_smallFinset invEps k s β]
  exact Finset.subset_union_left.trans Finset.subset_union_left

theorem medFinset_subset_nonHugeFinset (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) :
    medFinset invEps k s β ⊆ nonHugeFinset k s := by
  rw [← largeFinset_union_medFinset_union_smallFinset invEps k s β]
  exact Finset.subset_union_right.trans Finset.subset_union_left

theorem smallFinset_subset_nonHugeFinset (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) :
    smallFinset invEps k s β ⊆ nonHugeFinset k s := by
  rw [← largeFinset_union_medFinset_union_smallFinset invEps k s β]
  exact Finset.subset_union_right

theorem card_largeFinset_le (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) :
    (largeFinset invEps k s β).card ≤ (β + 1) * invEps := by
  rw [largeFinset_def, List.toFinset_card_of_nodup (nodup_largeList invEps k s β), largeList_def]
  exact List.length_take_le _ _

theorem card_medFinset_le (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (β : ℕ) :
    (medFinset invEps k s β).card ≤ β := by
  rw [medFinset_def, List.toFinset_card_of_nodup (nodup_medList invEps k s β), medList_def]
  exact List.length_take_le _ _

theorem card_largeFinset_of_medFinset_nonempty {invEps k n : ℕ} {s : Fin n → ℝ} {β : ℕ}
    (hM : (medFinset invEps k s β).Nonempty) :
    (largeFinset invEps k s β).card = (β + 1) * invEps := by
  obtain ⟨m, hm⟩ := hM
  rw [medFinset_def, List.mem_toFinset, medList_def] at hm
  have hne : ((nonHugeList k s).drop ((β + 1) * invEps)).take β ≠ [] := List.ne_nil_of_mem hm
  have hlen : (β + 1) * invEps < (nonHugeList k s).length := by
    by_contra hge; rw [not_lt] at hge; simp [List.drop_eq_nil_of_le hge] at hne
  rw [largeFinset_def, List.toFinset_card_of_nodup (nodup_largeList invEps k s β),
    largeList_def, List.length_take, min_eq_left hlen.le]

theorem card_of_smallFinset_nonempty {invEps k n : ℕ} {s : Fin n → ℝ} {β : ℕ}
    (hS : (smallFinset invEps k s β).Nonempty) :
    (medFinset invEps k s β).card = β ∧ (largeFinset invEps k s β).card = (β + 1) * invEps := by
  obtain ⟨x, hx⟩ := hS
  rw [smallFinset_def, List.mem_toFinset, smallList_def] at hx
  have hne : (nonHugeList k s).drop ((β + 1) * invEps + β) ≠ [] := List.ne_nil_of_mem hx
  have hlen : (β + 1) * invEps + β < (nonHugeList k s).length := by
    by_contra hge; rw [not_lt] at hge; exact hne (List.drop_eq_nil_of_le hge)
  constructor
  · rw [medFinset_def, List.toFinset_card_of_nodup (nodup_medList invEps k s β),
      medList_def, List.length_take, List.length_drop, min_eq_left (by omega)]
  · rw [largeFinset_def, List.toFinset_card_of_nodup (nodup_largeList invEps k s β),
      largeList_def, List.length_take, min_eq_left (by omega)]

theorem size_le_of_mem_medFinset_largeFinset {invEps k n : ℕ} {s : Fin n → ℝ} {β : ℕ}
    {m l : Fin n} (hm : m ∈ medFinset invEps k s β) (hl : l ∈ largeFinset invEps k s β) :
    s m ≤ s l := by
  rw [largeFinset_def, List.mem_toFinset, largeList_def, List.mem_iff_getElem] at hl
  rw [medFinset_def, List.mem_toFinset, medList_def, List.mem_iff_getElem] at hm
  obtain ⟨i, hi, rfl⟩ := hl; obtain ⟨j, hj, rfl⟩ := hm
  rw [List.length_take] at hi; rw [List.length_take, List.length_drop] at hj
  rw [List.getElem_take, List.getElem_take, List.getElem_drop]
  exact antitone_nonHugeList_size (by omega) (by omega)

theorem size_le_of_mem_smallFinset_medFinset {invEps k n : ℕ} {s : Fin n → ℝ} {β : ℕ}
    {x m : Fin n} (hx : x ∈ smallFinset invEps k s β) (hm : m ∈ medFinset invEps k s β) :
    s x ≤ s m := by
  rw [medFinset_def, List.mem_toFinset, medList_def, List.mem_iff_getElem] at hm
  rw [smallFinset_def, List.mem_toFinset, smallList_def, List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hm; obtain ⟨j, hj, rfl⟩ := hx
  rw [List.length_take, List.length_drop] at hi; rw [List.length_drop] at hj
  rw [List.getElem_take, List.getElem_drop, List.getElem_drop]
  exact antitone_nonHugeList_size (by omega) (by omega)

theorem size_le_of_mem_smallFinset_largeFinset {invEps k n : ℕ} {s : Fin n → ℝ} {β : ℕ}
    {x l : Fin n} (hx : x ∈ smallFinset invEps k s β) (hl : l ∈ largeFinset invEps k s β) :
    s x ≤ s l := by
  rw [largeFinset_def, List.mem_toFinset, largeList_def, List.mem_iff_getElem] at hl
  rw [smallFinset_def, List.mem_toFinset, smallList_def, List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hl; obtain ⟨j, hj, rfl⟩ := hx
  rw [List.length_take] at hi; rw [List.length_drop] at hj
  rw [List.getElem_take, List.getElem_drop]
  exact antitone_nonHugeList_size (by omega) (by omega)

end LMSClassification

section LinearGroupingI2Defs

/-- Class-indexed list for $I_2$ linear grouping: `.inl ()` is `largeList`, `.inr ψ` is the
non-increasing sublist of `firstItems k s ψ (u ψ)`. -/
noncomputable def classListI2 (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) :
    Unit ⊕ Fin (hugeClassCount k) → List (Fin n)
  | .inl () => largeList invEps k s β
  | .inr ψ => by
    classical exact (hugeClassList k s ψ).filter fun j ↦ decide (j ∈ firstItems k s ψ (u ψ))

theorem classListI2_inl (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (u : Fin (hugeClassCount k) → ℕ)
    (β : ℕ) : classListI2 invEps k s u β (.inl ()) = largeList invEps k s β := by rfl

theorem classListI2_inr_sublist (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) (ψ : Fin (hugeClassCount k)) :
    (classListI2 invEps k s u β (.inr ψ)).Sublist (hugeClassList k s ψ) := by
  classical
  dsimp only [classListI2]
  exact List.filter_sublist

theorem nodup_classListI2 (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (u : Fin (hugeClassCount k) → ℕ)
    (β : ℕ) (c : Unit ⊕ Fin (hugeClassCount k)) : (classListI2 invEps k s u β c).Nodup := by
  cases c with
  | inl u0 => cases u0; rw [classListI2_inl]; exact nodup_largeList invEps k s β
  | inr ψ => exact nodup_hugeClassList.sublist (classListI2_inr_sublist invEps k s u β ψ)

theorem mem_classListI2_inl_iff {invEps k n : ℕ} {s : Fin n → ℝ}
    {u : Fin (hugeClassCount k) → ℕ} {β : ℕ} {j : Fin n} :
    j ∈ classListI2 invEps k s u β (.inl ()) ↔ j ∈ largeFinset invEps k s β := by
  rw [classListI2_inl, largeFinset_def, List.mem_toFinset]

theorem mem_classListI2_inr_iff {invEps k n : ℕ} {s : Fin n → ℝ}
    {u : Fin (hugeClassCount k) → ℕ} {β : ℕ} {ψ : Fin (hugeClassCount k)} {j : Fin n} :
    j ∈ classListI2 invEps k s u β (.inr ψ) ↔ j ∈ firstItems k s ψ (u ψ) := by
  classical
  dsimp only [classListI2]
  rw [List.mem_filter, mem_hugeClassList_iff]
  simp only [decide_eq_true_eq]
  exact ⟨(·.2), fun hj ↦ ⟨firstItems_subset hj, hj⟩⟩

@[simp]
theorem toFinset_classListI2_inl (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) :
    (classListI2 invEps k s u β (.inl ())).toFinset = largeFinset invEps k s β := by
  ext j; rw [List.mem_toFinset, mem_classListI2_inl_iff]

@[simp]
theorem toFinset_classListI2_inr (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) (ψ : Fin (hugeClassCount k)) :
    (classListI2 invEps k s u β (.inr ψ)).toFinset = firstItems k s ψ (u ψ) := by
  ext j; rw [List.mem_toFinset, mem_classListI2_inr_iff]

theorem length_classListI2_inr_of_le (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) {ψ : Fin (hugeClassCount k)}
    (hu : u ψ ≤ (hugeClassFinset k s ψ).card) :
    (classListI2 invEps k s u β (.inr ψ)).length = u ψ := by
  rw [← List.toFinset_card_of_nodup (nodup_classListI2 invEps k s u β (.inr ψ)),
    toFinset_classListI2_inr, card_firstItems_eq hu]

theorem pairwise_antitone_classListI2 (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) (c : Unit ⊕ Fin (hugeClassCount k)) :
    (classListI2 invEps k s u β c).Pairwise (fun a b ↦ s b ≤ s a) := by
  cases c with
  | inl u0 =>
    cases u0; rw [classListI2_inl, largeList_def]
    exact (pairwise_nonHugeList_size k s).sublist (List.take_sublist _ _)
  | inr ψ =>
    have hanti : (hugeClassList k s ψ).Pairwise (fun a b ↦ s b ≤ s a) :=
      List.pairwise_iff_getElem.mpr fun _ _ _ hj hij ↦ antitone_hugeClassList_size hij.le hj
    exact hanti.sublist (classListI2_inr_sublist invEps k s u β ψ)

/-- Set of items $\mathcal{H}' = L \cup \bigcup_\psi S(\psi, 2)$ grouped in $I_2$. -/
noncomputable def groupedItemsI2 (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) : Finset (Fin n) :=
  largeFinset invEps k s β ∪ Finset.univ.biUnion fun ψ ↦ firstItems k s ψ (u ψ)

theorem groupedItemsI2_def (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) :
    groupedItemsI2 invEps k s u β =
      largeFinset invEps k s β ∪ Finset.univ.biUnion fun ψ ↦ firstItems k s ψ (u ψ) := by rfl

@[simp]
theorem mem_groupedItemsI2_iff {invEps k n : ℕ} {s : Fin n → ℝ}
    {u : Fin (hugeClassCount k) → ℕ} {β : ℕ} {j : Fin n} :
    j ∈ groupedItemsI2 invEps k s u β ↔
      j ∈ largeFinset invEps k s β ∨ ∃ ψ : Fin (hugeClassCount k), j ∈ firstItems k s ψ (u ψ) := by
  simp [groupedItemsI2_def]

theorem groupedItemsI2_subset_subproblemI2Set (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (cert : CertificateVec k) (β : ℕ) :
    groupedItemsI2 invEps k s (fun ψ ↦ (cert ψ).2) β ⊆ subproblemI2Set k s cert := by
  intro j hj
  rcases mem_groupedItemsI2_iff.mp hj with hL | ⟨ψ, hψ⟩
  · exact nonHugeFinset_subset_subproblemI2Set k s cert
      (largeFinset_subset_nonHugeFinset invEps k s β hL)
  · exact firstItems_subset_subproblemI2Set k s cert ψ hψ

theorem disjoint_groupedItemsI2_med_small (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) :
    Disjoint (groupedItemsI2 invEps k s u β)
      (medFinset invEps k s β ∪ smallFinset invEps k s β) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rcases mem_groupedItemsI2_iff.mp hj1 with hL | ⟨ψ, hψ⟩
  · rcases Finset.mem_union.mp hj2 with hM | hS
    · exact Finset.disjoint_left.mp (disjoint_largeFinset_medFinset invEps k s β) hL hM
    · exact Finset.disjoint_left.mp (disjoint_largeFinset_smallFinset invEps k s β) hL hS
  · have hj_huge := (mem_hugeClassFinset_iff.mp (firstItems_subset hψ)).1
    have hj_nh : j ∈ nonHugeFinset k s := by
      rcases Finset.mem_union.mp hj2 with hM | hS
      · exact medFinset_subset_nonHugeFinset invEps k s β hM
      · exact smallFinset_subset_nonHugeFinset invEps k s β hS
    exact (mem_nonHugeFinset_iff.mp hj_nh) hj_huge

theorem groupedItemsI2_union_med_small (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (cert : CertificateVec k) (β : ℕ) :
    groupedItemsI2 invEps k s (fun ψ ↦ (cert ψ).2) β ∪
        medFinset invEps k s β ∪ smallFinset invEps k s β =
      subproblemI2Set k s cert := by
  ext j
  simp only [Finset.mem_union, mem_groupedItemsI2_iff, mem_subproblemI2Set_iff]
  rw [← largeFinset_union_medFinset_union_smallFinset invEps k s β]
  simp only [Finset.mem_union]; tauto

/-- Class map assigning `L` to `.inl ()`, `firstItems k s ψ (u ψ)` to `.inr ψ`, and items
outside `groupedItemsI2` to `none`. -/
noncomputable def classOfI2 (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) (j : Fin n) :
    Option (Unit ⊕ Fin (hugeClassCount k)) := by
  classical
  exact if j ∈ largeFinset invEps k s β then some (.inl ())
    else if isHuge (1 / (k : ℝ)) s j ∧
        j ∈ firstItems k s (hugeClassIdx k (s j)) (u (hugeClassIdx k (s j))) then
      some (.inr (hugeClassIdx k (s j)))
    else none

theorem classOfI2_eq_some_iff {invEps k n : ℕ} {s : Fin n → ℝ}
    {u : Fin (hugeClassCount k) → ℕ} {β : ℕ} {j : Fin n}
    {c : Unit ⊕ Fin (hugeClassCount k)} :
    classOfI2 invEps k s u β j = some c ↔ j ∈ classListI2 invEps k s u β c := by
  classical
  dsimp only [classOfI2]
  cases c with
  | inl u0 =>
    cases u0; rw [mem_classListI2_inl_iff]; split_ifs with hL hH
    · exact iff_of_true rfl hL
    · exact ⟨by simp, fun hj ↦ absurd hj hL⟩
    · exact ⟨by simp, fun hj ↦ absurd hj hL⟩
  | inr ψ =>
    rw [mem_classListI2_inr_iff]; split_ifs with hL hH
    · refine ⟨by simp, fun hj ↦ ?_⟩
      exact absurd (mem_hugeClassFinset_iff.mp (firstItems_subset hj)).1
        (mem_nonHugeFinset_iff.mp (largeFinset_subset_nonHugeFinset invEps k s β hL))
    · simp only [Option.some.injEq, Sum.inr.injEq]
      exact ⟨fun h ↦ h ▸ hH.2, fun hj ↦ (mem_hugeClassFinset_iff.mp (firstItems_subset hj)).2⟩
    · refine ⟨by simp, fun hj ↦ ?_⟩
      have hjc := mem_hugeClassFinset_iff.mp (firstItems_subset hj)
      exact absurd ⟨hjc.1, hjc.2.symm ▸ hj⟩ hH

theorem classOfI2_eq_none_iff {invEps k n : ℕ} {s : Fin n → ℝ}
    {u : Fin (hugeClassCount k) → ℕ} {β : ℕ} {j : Fin n} :
    classOfI2 invEps k s u β j = none ↔ j ∉ groupedItemsI2 invEps k s u β := by
  constructor
  · intro hnone hj
    rcases mem_groupedItemsI2_iff.mp hj with hL | ⟨ψ, hψ⟩
    · have hs' : classOfI2 invEps k s u β j = some (.inl ()) :=
        classOfI2_eq_some_iff.mpr (mem_classListI2_inl_iff.mpr hL)
      rw [hnone] at hs'; cases hs'
    · have hs' : classOfI2 invEps k s u β j = some (.inr ψ) :=
        classOfI2_eq_some_iff.mpr (mem_classListI2_inr_iff.mpr hψ)
      rw [hnone] at hs'; cases hs'
  · intro hjnot
    cases h : classOfI2 invEps k s u β j with
    | none => rfl
    | some c =>
      exfalso; apply hjnot; have hj := classOfI2_eq_some_iff.mp h
      cases c with
      | inl u0 =>
        cases u0; exact mem_groupedItemsI2_iff.mpr (Or.inl (mem_classListI2_inl_iff.mp hj))
      | inr ψ =>
        exact mem_groupedItemsI2_iff.mpr (Or.inr ⟨ψ, mem_classListI2_inr_iff.mp hj⟩)

/-- Rounded-down size function $s'_2$ for $I_2$: applies $K$-bucket linear grouping with
$K = \mathrm{invEps}^2 \cdot k$ to `largeList` and each `firstItems`, leaving `M ∪ S` unchanged.
-/
noncomputable def roundDownSizeI2 (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) (j : Fin n) : ℝ :=
  roundDownGrouped (linearGroupCount invEps k) s (classListI2 invEps k s u β)
    (classOfI2 invEps k s u β) j

theorem roundDownSizeI2_def (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) (j : Fin n) :
    roundDownSizeI2 invEps k s u β j =
      roundDownGrouped (linearGroupCount invEps k) s (classListI2 invEps k s u β)
        (classOfI2 invEps k s u β) j := by rfl

theorem roundDownSizeI2_le (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) (j : Fin n) :
    roundDownSizeI2 invEps k s u β j ≤ s j :=
  roundDownGrouped_le _ _ _ _ _

theorem roundDownSizeI2_eq_self_of_not_mem {invEps k n : ℕ} {s : Fin n → ℝ}
    {u : Fin (hugeClassCount k) → ℕ} {β : ℕ} {j : Fin n}
    (hj : j ∉ groupedItemsI2 invEps k s u β) :
    roundDownSizeI2 invEps k s u β j = s j := by
  rw [roundDownSizeI2_def, roundDownGrouped_def, classOfI2_eq_none_iff.mpr hj]

theorem roundDownSizeI2_eq_roundDownSizeList {invEps k n : ℕ} {s : Fin n → ℝ}
    {u : Fin (hugeClassCount k) → ℕ} {β : ℕ} {c : Unit ⊕ Fin (hugeClassCount k)} {j : Fin n}
    (hj : classOfI2 invEps k s u β j = some c) :
    roundDownSizeI2 invEps k s u β j =
      roundDownSizeList (linearGroupCount invEps k) s (classListI2 invEps k s u β c) j := by
  rw [roundDownSizeI2_def, roundDownGrouped_def, hj]

theorem roundDownSizeI2_eq_s_of_exists {invEps k n : ℕ} {s : Fin n → ℝ}
    {u : Fin (hugeClassCount k) → ℕ} {β : ℕ} (j : Fin n) :
    ∃ y : Fin n, roundDownSizeI2 invEps k s u β j = s y ∧
      (j ∈ largeFinset invEps k s β → y ∈ largeFinset invEps k s β) ∧
      (∀ ψ, j ∈ firstItems k s ψ (u ψ) → y ∈ firstItems k s ψ (u ψ)) := by
  rw [roundDownSizeI2_def, roundDownGrouped_def]
  cases hcls : classOfI2 invEps k s u β j with
  | none => exact ⟨j, rfl, id, fun _ ↦ id⟩
  | some c =>
    obtain ⟨y, hyL, hy_eq⟩ :=
      exists_mem_eq_roundDownSizeList (linearGroupCount invEps k) s (classOfI2_eq_some_iff.mp hcls)
    refine ⟨y, hy_eq, fun hjL ↦ ?_, fun ψ hjF ↦ ?_⟩
    · have hc : c = .inl () := Option.some.inj (hcls.symm.trans
        (classOfI2_eq_some_iff.mpr (mem_classListI2_inl_iff.mpr hjL)))
      subst hc; exact mem_classListI2_inl_iff.mp hyL
    · have hc : c = .inr ψ := Option.some.inj (hcls.symm.trans
        (classOfI2_eq_some_iff.mpr (mem_classListI2_inr_iff.mpr hjF)))
      subst hc; exact mem_classListI2_inr_iff.mp hyL

theorem roundDownSizeI2_pos {invEps k n : ℕ} {s : Fin n → ℝ} (hs : IsValidSizes s)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) (j : Fin n) :
    0 < roundDownSizeI2 invEps k s u β j := by
  obtain ⟨y, hy, _⟩ :=
    roundDownSizeI2_eq_s_of_exists (invEps := invEps) (k := k) (u := u) (β := β) j
  rw [hy]; exact (isValidSizes_iff.mp hs y).1

theorem roundDownSizeI2_lt_of_mem_large {invEps k n : ℕ} {s : Fin n → ℝ}
    {u : Fin (hugeClassCount k) → ℕ} {β : ℕ} {j : Fin n} (hj : j ∈ largeFinset invEps k s β) :
    roundDownSizeI2 invEps k s u β j < 1 / (k : ℝ) := by
  obtain ⟨y, hy, hyL, _⟩ :=
    roundDownSizeI2_eq_s_of_exists (invEps := invEps) (k := k) (u := u) (β := β) j
  rw [hy]
  simpa [mem_nonHugeFinset_iff, isHuge_iff] using
    largeFinset_subset_nonHugeFinset invEps k s β (hyL hj)

theorem le_roundDownSizeI2_of_mem_firstItems {invEps k n : ℕ} {s : Fin n → ℝ}
    {u : Fin (hugeClassCount k) → ℕ} {β : ℕ} {ψ : Fin (hugeClassCount k)} {j : Fin n}
    (hj : j ∈ firstItems k s ψ (u ψ)) :
    1 / (k : ℝ) ≤ roundDownSizeI2 invEps k s u β j := by
  obtain ⟨y, hy, _, hyF⟩ :=
    roundDownSizeI2_eq_s_of_exists (invEps := invEps) (k := k) (u := u) (β := β) j
  rw [hy]
  exact isHuge_iff.mp (mem_hugeClassFinset_iff.mp (firstItems_subset (hyF ψ hj))).1

theorem sub_roundDownSizeI2_lt_of_mem_firstItems {invEps k n : ℕ} (hk : 2 ≤ k)
    {s : Fin n → ℝ} (hs : IsValidSizes s) {u : Fin (hugeClassCount k) → ℕ} {β : ℕ}
    {ψ : Fin (hugeClassCount k)} {j : Fin n} (hj : j ∈ firstItems k s ψ (u ψ)) :
    s j - roundDownSizeI2 invEps k s u β j < 1 / (k : ℝ) ^ 3 := by
  obtain ⟨y, hy, _, hyF⟩ :=
    roundDownSizeI2_eq_s_of_exists (invEps := invEps) (k := k) (u := u) (β := β) j
  rw [hy]
  exact (abs_lt.mp (hugeClassFinset_size_diff_lt hk hs (firstItems_subset hj)
    (firstItems_subset (hyF ψ hj)))).2

theorem med_le_roundDownSizeI2_large {invEps k n : ℕ} {s : Fin n → ℝ}
    {u : Fin (hugeClassCount k) → ℕ} {β : ℕ} {m l : Fin n}
    (hm : m ∈ medFinset invEps k s β) (hl : l ∈ largeFinset invEps k s β) :
    s m ≤ roundDownSizeI2 invEps k s u β l := by
  obtain ⟨y, hy, hyL, _⟩ :=
    roundDownSizeI2_eq_s_of_exists (invEps := invEps) (k := k) (u := u) (β := β) l
  rw [hy]; exact size_le_of_mem_medFinset_largeFinset hm (hyL hl)

/-- Distinct rounded-down item sizes across $\mathcal{H}' = L \cup \bigcup_\psi S(\psi, 2)$. -/
noncomputable def distinctSizesI2 (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) : Finset ℝ :=
  (groupedItemsI2 invEps k s u β).image (roundDownSizeI2 invEps k s u β)

theorem distinctSizesI2_def (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) :
    distinctSizesI2 invEps k s u β =
      (groupedItemsI2 invEps k s u β).image (roundDownSizeI2 invEps k s u β) := by rfl

theorem card_distinctSizesI2_le_classes {invEps k n : ℕ} (he : 0 < invEps) (hk : 0 < k)
    (s : Fin n → ℝ) (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) :
    (distinctSizesI2 invEps k s u β).card ≤
      (hugeClassCount k + 1) * linearGroupCount invEps k := by
  rw [distinctSizesI2_def]
  have hcov : ∀ j ∈ groupedItemsI2 invEps k s u β,
      ∃ c ∈ (Finset.univ : Finset (Unit ⊕ Fin (hugeClassCount k))),
        classOfI2 invEps k s u β j = some c ∧ j ∈ classListI2 invEps k s u β c := by
    intro j hj
    rcases mem_groupedItemsI2_iff.mp hj with hL | ⟨ψ, hψ⟩
    · exact ⟨.inl (), Finset.mem_univ _, classOfI2_eq_some_iff.mpr (mem_classListI2_inl_iff.mpr hL),
        mem_classListI2_inl_iff.mpr hL⟩
    · exact ⟨.inr ψ, Finset.mem_univ _,
        classOfI2_eq_some_iff.mpr (mem_classListI2_inr_iff.mpr hψ),
        mem_classListI2_inr_iff.mpr hψ⟩
  have hcard : (Finset.univ : Finset (Unit ⊕ Fin (hugeClassCount k))).card =
      hugeClassCount k + 1 := by
    simp [Fintype.card_sum, Fintype.card_fin, add_comm]
  rw [← hcard]
  have himg : (groupedItemsI2 invEps k s u β).image (roundDownSizeI2 invEps k s u β) =
      (groupedItemsI2 invEps k s u β).image (roundDownGrouped (linearGroupCount invEps k) s
        (classListI2 invEps k s u β) (classOfI2 invEps k s u β)) := by
    congr 1
  rw [himg]
  exact card_image_roundDownGrouped_le (linearGroupCount_pos he hk) s
    (classListI2 invEps k s u β) (classOfI2 invEps k s u β) Finset.univ
    (groupedItemsI2 invEps k s u β) hcov

theorem card_distinctSizesI2_le {invEps k n : ℕ} (he : 0 < invEps) (hk : 2 ≤ k)
    (s : Fin n → ℝ) (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) :
    (distinctSizesI2 invEps k s u β).card ≤ invEps ^ 2 * k ^ 4 := by
  have h1 := card_distinctSizesI2_le_classes he (by omega) s u β
  have h2 := hugeClassCount_add_one_mul_linearGroupCount_le (invEps := invEps) hk
  rw [linearGroupCount_def] at h1 h2
  calc (distinctSizesI2 invEps k s u β).card
      ≤ (hugeClassCount k + 1) * (invEps ^ 2 * k) := h1
    _ ≤ k ^ 3 * (invEps ^ 2 * k) := h2
    _ = invEps ^ 2 * k ^ 4 := by ring

/-- Distinct rounded-down size vector `sType : Fin m → ℝ` for the $I_2$ configuration LP. -/
noncomputable def sTypeI2 (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) :
    Fin (distinctSizesI2 invEps k s u β).card → ℝ :=
  fun i ↦ ((distinctSizesI2 invEps k s u β).equivFin.symm i).1

theorem sTypeI2_def (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (u : Fin (hugeClassCount k) → ℕ)
    (β : ℕ) (i : Fin (distinctSizesI2 invEps k s u β).card) :
    sTypeI2 invEps k s u β i = ((distinctSizesI2 invEps k s u β).equivFin.symm i).1 := by rfl

/-- Multiplicity vector `ν : Fin m → ℕ` of items in $\mathcal{H}'$ of each rounded-down size. -/
noncomputable def nuI2 (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) :
    Fin (distinctSizesI2 invEps k s u β).card → ℕ :=
  fun i ↦ ((groupedItemsI2 invEps k s u β).filter
    fun j ↦ roundDownSizeI2 invEps k s u β j = sTypeI2 invEps k s u β i).card

theorem nuI2_def (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (u : Fin (hugeClassCount k) → ℕ)
    (β : ℕ) (i : Fin (distinctSizesI2 invEps k s u β).card) :
    nuI2 invEps k s u β i = ((groupedItemsI2 invEps k s u β).filter
      fun j ↦ roundDownSizeI2 invEps k s u β j = sTypeI2 invEps k s u β i).card := by rfl

theorem sTypeI2_injective (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) :
    Function.Injective (sTypeI2 invEps k s u β) := fun _ _ h ↦
  (distinctSizesI2 invEps k s u β).equivFin.symm.injective (Subtype.ext h)

theorem sTypeI2_pos {invEps k n : ℕ} (s : Fin n → ℝ) (hs : IsValidSizes s)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ)
    (i : Fin (distinctSizesI2 invEps k s u β).card) :
    0 < sTypeI2 invEps k s u β i := by
  have hmem : ((distinctSizesI2 invEps k s u β).equivFin.symm i).1 ∈
      (groupedItemsI2 invEps k s u β).image (roundDownSizeI2 invEps k s u β) :=
    distinctSizesI2_def invEps k s u β ▸ ((distinctSizesI2 invEps k s u β).equivFin.symm i).2
  rw [Finset.mem_image] at hmem
  obtain ⟨j, _, hj⟩ := hmem
  rw [sTypeI2_def, ← hj]; exact roundDownSizeI2_pos hs u β j

theorem exists_sTypeI2_eq {invEps k n : ℕ} {s : Fin n → ℝ}
    {u : Fin (hugeClassCount k) → ℕ} {β : ℕ} {j : Fin n}
    (hj : j ∈ groupedItemsI2 invEps k s u β) :
    ∃ i : Fin (distinctSizesI2 invEps k s u β).card,
      sTypeI2 invEps k s u β i = roundDownSizeI2 invEps k s u β j := by
  let x : distinctSizesI2 invEps k s u β :=
    ⟨roundDownSizeI2 invEps k s u β j, Finset.mem_image_of_mem _ hj⟩
  refine ⟨(distinctSizesI2 invEps k s u β).equivFin x, ?_⟩
  simp [sTypeI2_def, x]

theorem sum_nuI2_eq_card_groupedItemsI2 (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) :
    (∑ i : Fin (distinctSizesI2 invEps k s u β).card, nuI2 invEps k s u β i) =
      (groupedItemsI2 invEps k s u β).card := by
  simp only [nuI2_def]
  rw [← Finset.card_biUnion]
  · congr 1; ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, h⟩ ↦ h.1, fun hj ↦ let ⟨i, hi⟩ := exists_sTypeI2_eq hj; ⟨i, hj, hi.symm⟩⟩
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (sTypeI2_injective invEps k s u β (h1.2.symm.trans h2.2))

theorem sum_nuI2_le (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (u : Fin (hugeClassCount k) → ℕ) (β : ℕ) :
    (∑ i : Fin (distinctSizesI2 invEps k s u β).card, nuI2 invEps k s u β i) ≤ n := by
  rw [sum_nuI2_eq_card_groupedItemsI2]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

theorem card_filter_roundDownSizeI2_le_nuI2 {invEps k n : ℕ} {s : Fin n → ℝ}
    {u : Fin (hugeClassCount k) → ℕ} {β : ℕ} {B : Finset (Fin n)}
    (hB : B ⊆ groupedItemsI2 invEps k s u β)
    (i : Fin (distinctSizesI2 invEps k s u β).card) :
    (B.filter fun j ↦ roundDownSizeI2 invEps k s u β j = sTypeI2 invEps k s u β i).card ≤
      nuI2 invEps k s u β i := by
  rw [nuI2_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ hB)

theorem sum_card_filter_mul_sTypeI2_eq {invEps k n : ℕ} {s : Fin n → ℝ}
    {u : Fin (hugeClassCount k) → ℕ} {β : ℕ} {B : Finset (Fin n)}
    (hB : B ⊆ groupedItemsI2 invEps k s u β) :
    itemSum (sTypeI2 invEps k s u β) (fun i ↦
        (B.filter fun j ↦ roundDownSizeI2 invEps k s u β j = sTypeI2 invEps k s u β i).card) =
      binSize (roundDownSizeI2 invEps k s u β) B := by
  rw [itemSum_def, binSize_def]
  have hpart : B = (Finset.univ : Finset (Fin (distinctSizesI2 invEps k s u β).card)).biUnion
      fun i ↦ B.filter fun j ↦ roundDownSizeI2 invEps k s u β j = sTypeI2 invEps k s u β i := by
    ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun hj ↦ let ⟨i, hi⟩ := exists_sTypeI2_eq (hB hj); ⟨i, hj, hi.symm⟩, fun ⟨_, h⟩ ↦ h.1⟩
  have hdisj :
      Set.PairwiseDisjoint (Finset.univ : Finset (Fin (distinctSizesI2 invEps k s u β).card))
        fun i ↦ B.filter fun j ↦
          roundDownSizeI2 invEps k s u β j = sTypeI2 invEps k s u β i := by
    intro i₁ _ i₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (sTypeI2_injective invEps k s u β (h1.2.symm.trans h2.2))
  conv_rhs =>
    rw [hpart, Finset.sum_biUnion
      (fun i₁ _ i₂ _ h ↦ hdisj (Finset.mem_univ _) (Finset.mem_univ _) h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl (fun j hj ↦ (Finset.mem_filter.mp hj).2), Finset.sum_const,
    nsmul_eq_mul]

end LinearGroupingI2Defs

section TrimmingLemma

/-- Large-item trimming lemma (`GRBC_arxiv.tex` lines 322, 357): if items in `B ∩ L` have size
`< δ`, `B \ L` has total size `< C`, `1 ≤ binSize f B`, and `δ ≤ C - 1`, then deleting some
items of `B ∩ L` leaves a subset `B' ⊆ B` with `B' \ L = B \ L` and `1 ≤ binSize f B' < C`. -/
theorem trimLargeItems {n : ℕ} (f : Fin n → ℝ) (B L : Finset (Fin n)) (C δ : ℝ)
    (hL_lt : ∀ j ∈ B ∩ L, f j < δ)
    (hrest : ∑ j ∈ B \ L, f j < C)
    (h1 : 1 ≤ ∑ j ∈ B, f j)
    (hδC : δ ≤ C - 1) :
    ∃ B' ⊆ B, B' \ L = B \ L ∧ 1 ≤ ∑ j ∈ B', f j ∧ ∑ j ∈ B', f j < C := by
  classical
  suffices h : ∀ m : ℕ, ∀ A : Finset (Fin n), (A ∩ L).card = m →
      (∀ j ∈ A ∩ L, f j < δ) → ∑ j ∈ A \ L, f j < C → 1 ≤ ∑ j ∈ A, f j →
      ∃ B' ⊆ A, B' \ L = A \ L ∧ 1 ≤ ∑ j ∈ B', f j ∧ ∑ j ∈ B', f j < C from
    h (B ∩ L).card B rfl hL_lt hrest h1
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro A hm hAL hArest hA1
    by_cases hlt : ∑ j ∈ A, f j < C
    · exact ⟨A, Finset.Subset.rfl, rfl, hA1, hlt⟩
    · rw [not_lt] at hlt
      have hne : (A ∩ L).Nonempty := by
        by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
        have hsub : A \ L = A := by
          ext j; simp only [Finset.mem_sdiff]
          exact ⟨(·.1), fun hj ↦ ⟨hj, fun hjL ↦ by
            have : j ∈ A ∩ L := Finset.mem_inter.mpr ⟨hj, hjL⟩
            rw [hmt] at this; simp at this⟩⟩
        rw [← hsub] at hlt; linarith
      obtain ⟨x, hx⟩ := hne
      have hx_mem := Finset.mem_inter.mp hx
      have hAx1 : 1 ≤ ∑ j ∈ A.erase x, f j := by
        have hadd := Finset.add_sum_erase A f hx_mem.1; linarith [hAL x hx]
      have hAx_diff : A.erase x \ L = A \ L := by
        ext j; simp only [Finset.mem_sdiff, Finset.mem_erase]
        exact ⟨fun ⟨h, hL⟩ ↦ ⟨h.2, hL⟩, fun ⟨hA, hL⟩ ↦ ⟨⟨fun heq ↦ hL (heq ▸ hx_mem.2), hA⟩, hL⟩⟩
      have hcard : ((A.erase x) ∩ L).card < m := by
        rw [← hm, show (A.erase x) ∩ L = (A ∩ L).erase x by
          ext j; simp only [Finset.mem_inter, Finset.mem_erase]; tauto]
        exact Finset.card_erase_lt_of_mem hx
      obtain ⟨B', hB'sub, hB'diff, hB'1, hB'C⟩ := ih _ hcard (A.erase x) rfl
        (fun j hj ↦ hAL j (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_inter.mp hj).1).2,
          (Finset.mem_inter.mp hj).2⟩))
        (hAx_diff ▸ hArest) hAx1
      exact ⟨B', hB'sub.trans (Finset.erase_subset x A), hB'diff.trans hAx_diff, hB'1, hB'C⟩

end TrimmingLemma

end Papers.arxiv_2202_10904
