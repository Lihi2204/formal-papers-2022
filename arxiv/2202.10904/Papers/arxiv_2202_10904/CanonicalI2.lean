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

public import Papers.arxiv_2202_10904.LinearGroupingI2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Canonical $I_2$ Partition Reduction (`arXiv:2202.10904v1`, §5)

Formalizes `subpartitionOfColoring`, the canonical $I_2$ partition predicate
`IsCanonicalI2Partition`, `nonHugeGoodCountI2`, and the lossless canonical partition reduction
`exists_canonical_I2_partition`. All results are proved under standard Lean axioms.

## Main declarations

- `subpartitionOfColoring`: `Finpartition U` induced by nonempty color fibers on `U`.
- `IsCanonicalI2Partition`, `nonHugeGoodCountI2`: canonical $I_2$ partition predicate and
  count $\beta$ of good bins intersecting non-huge items.
- `exists_canonical_I2_partition`: lossless transformation of any $I_2$ solution satisfying
  `HasCertHalfI2` into a canonical $I_2$ partition.

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 5 (lines 297–302, canonical partition reduction).
-/

public section

namespace Papers.arxiv_2202_10904

section SubpartitionColoring

/-- Partition of a finset `U : Finset (Fin n)` into the nonempty fibers of a coloring
`c : Fin n → κ`. -/
noncomputable def subpartitionOfColoring {n : ℕ} {κ : Type*} (U : Finset (Fin n))
    (c : Fin n → κ) : Finpartition U := by
  classical exact Finpartition.ofSetSetoid (Setoid.ker c) U

theorem subpartitionOfColoring_def {n : ℕ} {κ : Type*} (U : Finset (Fin n)) (c : Fin n → κ) :
    subpartitionOfColoring U c =
      @Finpartition.ofSetSetoid (Fin n) _ (Setoid.ker c) U (Classical.decRel _) := by rfl

theorem mem_parts_subpartitionOfColoring_iff {n : ℕ} {κ : Type*} (U : Finset (Fin n))
    (c : Fin n → κ) (B : Finset (Fin n)) :
    B ∈ (subpartitionOfColoring U c).parts ↔
      B.Nonempty ∧ ∃ k : κ, ∀ j : Fin n, j ∈ B ↔ j ∈ U ∧ c j = k := by
  classical
  dsimp only [subpartitionOfColoring]
  constructor
  · intro hB
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr
      ((Finpartition.ofSetSetoid (Setoid.ker c) U).ne_bot hB)
    have hpart : B = (Finpartition.ofSetSetoid (Setoid.ker c) U).part j :=
      ((Finpartition.ofSetSetoid (Setoid.ker c) U).part_eq_of_mem hB hj).symm
    refine ⟨⟨j, hj⟩, c j, fun i ↦ ?_⟩
    rw [hpart, Finpartition.mem_part_ofSetSetoid_iff_rel]
    simp only [Setoid.ker_def, eq_comm]
    exact ⟨fun ⟨_, hiU, h⟩ ↦ ⟨hiU, h⟩,
      fun ⟨hiU, h⟩ ↦ ⟨(Finpartition.ofSetSetoid (Setoid.ker c) U).le hB hj, hiU, h⟩⟩
  · rintro ⟨⟨j, hj⟩, k, hk⟩
    obtain ⟨hjU, hcj⟩ := (hk j).mp hj
    have hpart_mem := (Finpartition.ofSetSetoid (Setoid.ker c) U).part_mem.mpr hjU
    have heq : B = (Finpartition.ofSetSetoid (Setoid.ker c) U).part j := by
      ext i; rw [hk i, Finpartition.mem_part_ofSetSetoid_iff_rel]
      simp only [Setoid.ker_def, hcj, eq_comm]
      exact ⟨fun ⟨hiU, h⟩ ↦ ⟨hjU, hiU, h⟩, fun ⟨_, hiU, h⟩ ↦ ⟨hiU, h⟩⟩
    rwa [heq]

end SubpartitionColoring

section CanonicalReduction

/-- Canonical $I_2$ partition predicate (`GRBC_arxiv.tex` lines 297–298): every good bin
containing a non-huge item has total size `< 1 + 1 / k`, and at most one non-good bin contains
a non-huge item. -/
def IsCanonicalI2Partition (k : ℕ) {n : ℕ} (s : Fin n → ℝ) {U : Finset (Fin n)}
    (P : Finpartition U) : Prop :=
  (∀ B ∈ P.parts, IsGoodBinI2 (1 / (k : ℝ)) s B →
      (B ∩ nonHugeFinset k s).Nonempty → binSize s B < 1 + 1 / (k : ℝ)) ∧
    (@Finset.filter (Finset (Fin n)) (fun B ↦
        ¬ IsGoodBinI2 (1 / (k : ℝ)) s B ∧ (B ∩ nonHugeFinset k s).Nonempty)
      (Classical.decPred _) P.parts).card ≤ 1

theorem isCanonicalI2Partition_def (k : ℕ) {n : ℕ} (s : Fin n → ℝ) {U : Finset (Fin n)}
    (P : Finpartition U) :
    IsCanonicalI2Partition k s P =
      ((∀ B ∈ P.parts, IsGoodBinI2 (1 / (k : ℝ)) s B →
          (B ∩ nonHugeFinset k s).Nonempty → binSize s B < 1 + 1 / (k : ℝ)) ∧
        (@Finset.filter (Finset (Fin n)) (fun B ↦
            ¬ IsGoodBinI2 (1 / (k : ℝ)) s B ∧ (B ∩ nonHugeFinset k s).Nonempty)
          (Classical.decPred _) P.parts).card ≤ 1) := by rfl

theorem isCanonicalI2Partition_iff (k : ℕ) {n : ℕ} (s : Fin n → ℝ) {U : Finset (Fin n)}
    (P : Finpartition U)
    [DecidablePred fun B ↦ ¬ IsGoodBinI2 (1 / (k : ℝ)) s B ∧ (B ∩ nonHugeFinset k s).Nonempty] :
    IsCanonicalI2Partition k s P ↔
      (∀ B ∈ P.parts, IsGoodBinI2 (1 / (k : ℝ)) s B →
          (B ∩ nonHugeFinset k s).Nonempty → binSize s B < 1 + 1 / (k : ℝ)) ∧
        (P.parts.filter fun B ↦
          ¬ IsGoodBinI2 (1 / (k : ℝ)) s B ∧ (B ∩ nonHugeFinset k s).Nonempty).card ≤ 1 := by
  classical
  rw [isCanonicalI2Partition_def]
  have hf : @Finset.filter (Finset (Fin n)) (fun B ↦
        ¬ IsGoodBinI2 (1 / (k : ℝ)) s B ∧ (B ∩ nonHugeFinset k s).Nonempty)
        (Classical.decPred _) P.parts =
      P.parts.filter fun B ↦
        ¬ IsGoodBinI2 (1 / (k : ℝ)) s B ∧ (B ∩ nonHugeFinset k s).Nonempty := by ext B; simp
  rw [hf]

/-- Number `β` of good bins of `P` intersecting `nonHugeFinset k s`. -/
noncomputable def nonHugeGoodCountI2 (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    {U : Finset (Fin n)} (P : Finpartition U) : ℕ :=
  (@Finset.filter (Finset (Fin n)) (fun B ↦
      IsGoodBinI2 (1 / (k : ℝ)) s B ∧ (B ∩ nonHugeFinset k s).Nonempty)
    (Classical.decPred _) P.parts).card

theorem nonHugeGoodCountI2_def (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    {U : Finset (Fin n)} (P : Finpartition U) :
    nonHugeGoodCountI2 k s P = (@Finset.filter (Finset (Fin n)) (fun B ↦
        IsGoodBinI2 (1 / (k : ℝ)) s B ∧ (B ∩ nonHugeFinset k s).Nonempty)
      (Classical.decPred _) P.parts).card := by rfl

theorem nonHugeGoodCountI2_eq_card_filter (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    {U : Finset (Fin n)} (P : Finpartition U)
    [DecidablePred fun B ↦ IsGoodBinI2 (1 / (k : ℝ)) s B ∧
      (B ∩ nonHugeFinset k s).Nonempty] :
    nonHugeGoodCountI2 k s P =
      (P.parts.filter fun B ↦
        IsGoodBinI2 (1 / (k : ℝ)) s B ∧ (B ∩ nonHugeFinset k s).Nonempty).card := by
  classical rw [nonHugeGoodCountI2_def]; congr 1; ext B; simp

theorem nonHugeGoodCountI2_le_rewardI2 (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    {U : Finset (Fin n)} (P : Finpartition U) :
    nonHugeGoodCountI2 k s P ≤ rewardI2 k s P := by
  classical
  rw [nonHugeGoodCountI2_eq_card_filter, rewardI2_eq_card_filter]
  exact Finset.card_le_card fun B hB ↦ by
    rw [Finset.mem_filter] at hB ⊢; exact ⟨hB.1, hB.2.1⟩

theorem nonHugeGoodCountI2_le_card (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    {U : Finset (Fin n)} (P : Finpartition U) :
    nonHugeGoodCountI2 k s P ≤ U.card := by
  classical
  rw [nonHugeGoodCountI2_eq_card_filter]
  refine (Finset.card_filter_le _ _).trans ?_
  calc P.parts.card = ∑ _B ∈ P.parts, 1 := by simp
    _ ≤ ∑ B ∈ P.parts, B.card := Finset.sum_le_sum fun B hB ↦
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hB))
    _ = U.card := P.sum_card_parts

private theorem exists_greedyNonHuge_finpartition {n : ℕ} (s : Fin n → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (A : Finset (Fin n)) (hA : ∀ j ∈ A, 0 < s j ∧ s j < δ) :
    ∃ Q : Finpartition A,
      (∀ B ∈ Q.parts, (1 ≤ binSize s B ∧ binSize s B < 1 + δ) ∨ binSize s B < 1) ∧
      (∀ B₁ ∈ Q.parts, ¬ (1 ≤ binSize s B₁ ∧ binSize s B₁ < 1 + δ) →
        ∀ B₂ ∈ Q.parts, ¬ (1 ≤ binSize s B₂ ∧ binSize s B₂ < 1 + δ) → B₁ = B₂) := by
  classical
  suffices h : ∀ m : ℕ, ∀ A : Finset (Fin n), A.card = m → (∀ j ∈ A, 0 < s j ∧ s j < δ) →
      ∃ Q : Finpartition A,
        (∀ B ∈ Q.parts, (1 ≤ binSize s B ∧ binSize s B < 1 + δ) ∨ binSize s B < 1) ∧
        (∀ B₁ ∈ Q.parts, ¬ (1 ≤ binSize s B₁ ∧ binSize s B₁ < 1 + δ) →
          ∀ B₂ ∈ Q.parts, ¬ (1 ≤ binSize s B₂ ∧ binSize s B₂ < 1 + δ) → B₁ = B₂) from
    h A.card A rfl hA
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro A hm hA_sz
    by_cases h1 : binSize s A < 1
    · let Q : Finpartition A := subpartitionOfColoring A fun _ : Fin n ↦ (0 : ℕ)
      have hQ_part : ∀ B ∈ Q.parts, B = A := fun B hB ↦ by
        obtain ⟨⟨a, ha⟩, _, hk⟩ := (mem_parts_subpartitionOfColoring_iff A _ B).mp hB
        have h0 := ((hk a).mp ha).2
        ext j; simpa [← h0] using hk j
      exact ⟨Q, fun B hB ↦ Or.inr ((hQ_part B hB).symm ▸ h1),
        fun B₁ h1' _ B₂ h2' _ ↦ (hQ_part B₁ h1').trans (hQ_part B₂ h2').symm⟩
    · rw [not_lt] at h1
      obtain ⟨B₀, hB0_sub, _, hB0_1, hB0_hi⟩ := trimLargeItems s A A (1 + δ) δ
        (fun j hj ↦ (hA_sz j (Finset.mem_inter.mp hj).1).2)
        (by rw [Finset.sdiff_self, Finset.sum_empty]; linarith)
        (by simpa only [binSize_def] using h1) (by linarith)
      have hB0_ne : B₀.Nonempty := by
        by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
        rw [hmt, Finset.sum_empty] at hB0_1; linarith
      have hcard_lt : (A \ B₀).card < m := by
        rw [← hm, Finset.card_sdiff_of_subset hB0_sub]
        have := Finset.card_pos.mpr hB0_ne; have := Finset.card_le_card hB0_sub; omega
      obtain ⟨Q', hQ'_all, hQ'_uniq⟩ := ih (A \ B₀).card hcard_lt (A \ B₀) rfl
        (fun j hj ↦ hA_sz j (Finset.mem_sdiff.mp hj).1)
      let col : Fin n → Unit ⊕ Finset (Fin n) := fun j ↦
        if j ∈ B₀ then Sum.inl () else Sum.inr (Q'.part j)
      let Q : Finpartition A := subpartitionOfColoring A col
      have hQ_mem : ∀ B ∈ Q.parts, B = B₀ ∨ B ∈ Q'.parts := fun B hB ↦ by
        obtain ⟨⟨a, haB⟩, k, hk⟩ := (mem_parts_subpartitionOfColoring_iff A col B).mp hB
        obtain ⟨haA, rfl⟩ := (hk a).mp haB
        by_cases ha0 : a ∈ B₀
        · refine Or.inl ?_; ext j; rw [hk j]; dsimp only [col]; rw [ite_eq_left ha0]
          by_cases hj0 : j ∈ B₀
          · simp [hj0, hB0_sub hj0]
          · simp [hj0]
        · refine Or.inr ?_
          have ha_sd : a ∈ A \ B₀ := Finset.mem_sdiff.mpr ⟨haA, ha0⟩
          have hBeq : B = Q'.part a := by
            ext j; rw [hk j]; dsimp only [col]; rw [ite_eq_right ha0]
            constructor
            · rintro ⟨hjA, h⟩; by_cases hj0 : j ∈ B₀
              · rw [ite_eq_left hj0] at h; cases h
              · rw [ite_eq_right hj0, Sum.inr.injEq] at h
                rw [← h]; exact Q'.mem_part (Finset.mem_sdiff.mpr ⟨hjA, hj0⟩)
            · intro hj
              have hj_sd := Finset.mem_sdiff.mp (Q'.le (Q'.part_mem.mpr ha_sd) hj)
              exact ⟨hj_sd.1, by rw [ite_eq_right hj_sd.2,
                Q'.part_eq_of_mem (Q'.part_mem.mpr ha_sd) hj]⟩
          rw [hBeq]; exact Q'.part_mem.mpr ha_sd
      have hB0_good : 1 ≤ binSize s B₀ ∧ binSize s B₀ < 1 + δ := by
        rw [binSize_def]; exact ⟨hB0_1, hB0_hi⟩
      refine ⟨Q, fun B hB ↦ (hQ_mem B hB).elim (fun h ↦ Or.inl (h ▸ hB0_good)) (hQ'_all B),
        fun B₁ hB1 hng1 B₂ hB2 hng2 ↦ ?_⟩
      rcases hQ_mem B₁ hB1 with rfl | h1Q'
      · exact absurd hB0_good hng1
      · rcases hQ_mem B₂ hB2 with rfl | h2Q'
        · exact absurd hB0_good hng2
        · exact hQ'_uniq B₁ h1Q' hng1 B₂ h2Q' hng2

/-- **Canonical $I_2$ partition reduction (`GRBC_arxiv.tex` lines 297–298)**: any partition `P` of
`subproblemI2Set k s cert` satisfying `HasCertHalfI2` transforms into a canonical partition
`P_can` of `subproblemI2Set k s cert` with `HasCertHalfI2 k s cert P_can` and
`rewardI2 k s P ≤ rewardI2 k s P_can`. -/
theorem exists_canonical_I2_partition {k n : ℕ} (hk : 1 ≤ k) {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec k) (P : Finpartition (subproblemI2Set k s cert))
    (hP : HasCertHalfI2 k s cert P) :
    ∃ P_can : Finpartition (subproblemI2Set k s cert),
      IsCanonicalI2Partition k s P_can ∧
      HasCertHalfI2 k s cert P_can ∧
      rewardI2 k s P ≤ rewardI2 k s P_can := by
  classical
  let δ : ℝ := 1 / (k : ℝ)
  let X := nonHugeFinset k s
  let U₂ := subproblemI2Set k s cert
  have hkpos_r : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hδpos : 0 < δ := by positivity
  have hX_lt : ∀ j ∈ X, 0 < s j ∧ s j < δ := fun j hj ↦ by
    have hnh := mem_nonHugeFinset_iff.mp hj
    rw [isHuge_iff, not_le] at hnh
    exact ⟨(isValidSizes_iff.mp hs j).1, hnh⟩
  have htrim_bin : ∀ B ∈ P.parts, IsGoodBinI2 δ s B →
      ∃ B' ⊆ B, B' \ X = B \ X ∧ IsGoodBinI2 δ s B' ∧
        ((B' ∩ X).Nonempty → binSize s B' < 1 + δ) := by
    intro B _ hBgood; rw [isGoodBinI2_iff] at hBgood
    by_cases hlt : binSize s B < 1 + δ
    · exact ⟨B, Finset.Subset.rfl, rfl, isGoodBinI2_iff.mpr hBgood, fun _ ↦ hlt⟩
    · rw [not_lt] at hlt
      by_cases hrest1 : 1 ≤ binSize s (B \ X)
      · refine ⟨B \ X, Finset.sdiff_subset, Finset.sdiff_idem B X, isGoodBinI2_iff.mpr ⟨hrest1,
          (binSize_mono (fun j ↦ (isValidSizes_iff.mp hs j).1.le)
            Finset.sdiff_subset).trans_lt hBgood.2⟩, fun ⟨j, hj⟩ ↦ ?_⟩
        exact absurd (Finset.mem_inter.mp hj).2 (Finset.mem_sdiff.mp (Finset.mem_inter.mp hj).1).2
      · rw [not_le] at hrest1
        obtain ⟨B', hB'sub, hB'diff, hB'1, hB'hi⟩ := trimLargeItems s B X (1 + δ) δ
          (fun j hj ↦ (hX_lt j (Finset.mem_inter.mp hj).2).2)
          (by rw [← binSize_def]; linarith)
          (by simpa only [binSize_def] using hBgood.1) (by linarith)
        rw [← binSize_def] at hB'1 hB'hi
        exact ⟨B', hB'sub, hB'diff, isGoodBinI2_iff.mpr ⟨hB'1, by linarith⟩, fun _ ↦ hB'hi⟩
  let keptB : Finset (Fin n) → Finset (Fin n) := fun B ↦
    if h : B ∈ P.parts ∧ IsGoodBinI2 δ s B then (htrim_bin B h.1 h.2).choose else B
  have hkeptB_spec : ∀ {B}, B ∈ P.parts → IsGoodBinI2 δ s B →
      keptB B ⊆ B ∧ keptB B \ X = B \ X ∧ IsGoodBinI2 δ s (keptB B) ∧
        ((keptB B ∩ X).Nonempty → binSize s (keptB B) < 1 + δ) := fun {B} hBP hBgood ↦ by
    dsimp only [keptB]; rw [dite_eq_left ⟨hBP, hBgood⟩]; exact (htrim_bin B hBP hBgood).choose_spec
  let poolX : Finset (Fin n) := U₂.filter fun j ↦
    j ∈ X ∧ ¬ (IsGoodBinI2 δ s (P.part j) ∧ j ∈ keptB (P.part j))
  obtain ⟨Q, hQ_all, hQ_uniq⟩ := exists_greedyNonHuge_finpartition s δ hδpos poolX fun j hj ↦
    hX_lt j (Finset.mem_filter.mp hj).2.1
  let col : Fin n → Finset (Fin n) ⊕ Finset (Fin n) ⊕ Fin n := fun j ↦
    if IsGoodBinI2 δ s (P.part j) ∧ j ∈ keptB (P.part j) then Sum.inl (P.part j)
    else if j ∈ poolX then Sum.inr (Sum.inl (Q.part j)) else Sum.inr (Sum.inr j)
  let P_can : Finpartition U₂ := subpartitionOfColoring U₂ col
  have hkept_fiber : ∀ {B}, B ∈ P.parts → IsGoodBinI2 δ s B →
      ∀ j, j ∈ keptB B ↔ j ∈ U₂ ∧ col j = Sum.inl B := fun {B} hBP hBgood j ↦ by
    obtain ⟨hsub, _, _, _⟩ := hkeptB_spec hBP hBgood
    constructor
    · intro hj; refine ⟨P.le hBP (hsub hj), ?_⟩
      dsimp only [col]; rw [P.part_eq_of_mem hBP (hsub hj), ite_eq_left ⟨hBgood, hj⟩]
    · rintro ⟨_, hcol⟩; dsimp only [col] at hcol
      by_cases hj1 : IsGoodBinI2 δ s (P.part j) ∧ j ∈ keptB (P.part j)
      · rw [ite_eq_left hj1, Sum.inl.injEq] at hcol; exact hcol ▸ hj1.2
      · rw [ite_eq_right hj1] at hcol; split_ifs at hcol
  have hkept_mem : ∀ B ∈ P.parts, IsGoodBinI2 δ s B → keptB B ∈ P_can.parts := fun B hBP hBgood ↦ by
    obtain ⟨_, _, hgood', _⟩ := hkeptB_spec hBP hBgood
    have hne : (keptB B).Nonempty := by
      by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
      have h1 := (isGoodBinI2_iff.mp hgood').1; rw [hmt, binSize_empty] at h1; linarith
    exact (mem_parts_subpartitionOfColoring_iff U₂ col _).mpr
      ⟨hne, Sum.inl B, hkept_fiber hBP hBgood⟩
  have hcan_parts : ∀ B' ∈ P_can.parts,
      (∃ B ∈ P.parts, IsGoodBinI2 δ s B ∧ B' = keptB B) ∨
      (B' ∈ Q.parts) ∨ (∃ j ∈ U₂, j ∉ X ∧ B' = {j}) := by
    intro B' hB'
    obtain ⟨⟨a, haB'⟩, _, hk_eq⟩ := (mem_parts_subpartitionOfColoring_iff U₂ col B').mp hB'
    obtain ⟨haU, rfl⟩ := (hk_eq a).mp haB'
    by_cases ha1 : IsGoodBinI2 δ s (P.part a) ∧ a ∈ keptB (P.part a)
    · refine Or.inl ⟨P.part a, P.part_mem.mpr haU, ha1.1, ?_⟩
      ext j; rw [hk_eq j, hkept_fiber (P.part_mem.mpr haU) ha1.1 j]
      dsimp only [col]; rw [ite_eq_left ha1]
    · by_cases ha2 : a ∈ poolX
      · refine Or.inr (Or.inl ?_)
        have heq : B' = Q.part a := by
          ext j; rw [hk_eq j]; dsimp only [col]; rw [ite_eq_right ha1, ite_eq_left ha2]
          constructor
          · rintro ⟨_, hcol⟩
            by_cases hj1 : IsGoodBinI2 δ s (P.part j) ∧ j ∈ keptB (P.part j)
            · rw [ite_eq_left hj1] at hcol; cases hcol
            · rw [ite_eq_right hj1] at hcol; by_cases hj2 : j ∈ poolX
              · rw [ite_eq_left hj2, Sum.inr.injEq, Sum.inl.injEq] at hcol
                exact hcol ▸ Q.mem_part hj2
              · rw [ite_eq_right hj2] at hcol; cases hcol
          · intro hj
            have hj_pool := Q.le (Q.part_mem.mpr ha2) hj
            have hj_mem := Finset.mem_filter.mp hj_pool
            exact ⟨hj_mem.1, by rw [ite_eq_right hj_mem.2.2, ite_eq_left hj_pool,
              Q.part_eq_of_mem (Q.part_mem.mpr ha2) hj]⟩
        exact heq ▸ Q.part_mem.mpr ha2
      · refine Or.inr (Or.inr ⟨a, haU, fun haX ↦ ha2 (Finset.mem_filter.mpr ⟨haU, haX, ha1⟩), ?_⟩)
        ext j; rw [hk_eq j, Finset.mem_singleton]; dsimp only [col]
        rw [ite_eq_right ha1, ite_eq_right ha2]
        constructor
        · rintro ⟨_, hcol⟩; split_ifs at hcol <;> simp_all
        · rintro rfl; exact ⟨haU, by rw [ite_eq_right ha1, ite_eq_right ha2]⟩
  have hQ_good : ∀ B ∈ Q.parts, (1 ≤ binSize s B ∧ binSize s B < 1 + δ) →
      IsGoodBinI2 δ s B := fun B _ hB ↦ isGoodBinI2_iff.mpr ⟨hB.1, by linarith [hB.2]⟩
  have hcan_prop : IsCanonicalI2Partition k s P_can := by
    rw [isCanonicalI2Partition_iff]
    refine ⟨fun B' hB' hB'good hB'ne ↦ ?_, Finset.card_le_one.mpr fun B₁ hB1 B₂ hB2 ↦ ?_⟩
    · rcases hcan_parts B' hB' with ⟨B, hBP, hBgood, rfl⟩ | hB'Q | ⟨j, _, hjX, rfl⟩
      · exact (hkeptB_spec hBP hBgood).2.2.2 hB'ne
      · rcases hQ_all B' hB'Q with hB'1 | hB'lt
        · exact hB'1.2
        · exfalso; linarith [(isGoodBinI2_iff.mp hB'good).1]
      · exfalso; obtain ⟨a, ha⟩ := hB'ne
        rw [Finset.mem_inter, Finset.mem_singleton] at ha; exact hjX (ha.1 ▸ ha.2)
    · rw [Finset.mem_filter] at hB1 hB2
      have hB_in_Q : ∀ B', B' ∈ P_can.parts → ¬ IsGoodBinI2 δ s B' → (B' ∩ X).Nonempty →
          B' ∈ Q.parts ∧ ¬ (1 ≤ binSize s B' ∧ binSize s B' < 1 + δ) := by
        intro B' hB'P hB'ng hB'ne
        rcases hcan_parts B' hB'P with ⟨B, hBP, hBgood, rfl⟩ | hB'Q | ⟨j, _, hjX, rfl⟩
        · exact absurd (hkeptB_spec hBP hBgood).2.2.1 hB'ng
        · exact ⟨hB'Q, fun h ↦ hB'ng (hQ_good B' hB'Q h)⟩
        · exfalso; obtain ⟨a, ha⟩ := hB'ne
          rw [Finset.mem_inter, Finset.mem_singleton] at ha; exact hjX (ha.1 ▸ ha.2)
      have h1 := hB_in_Q B₁ hB1.1 hB1.2.1 hB1.2.2; have h2 := hB_in_Q B₂ hB2.1 hB2.2.1 hB2.2.2
      exact hQ_uniq B₁ h1.1 h1.2 B₂ h2.1 h2.2
  have hkept_inj : Set.InjOn keptB (P.parts.filter (IsGoodBinI2 δ s) : Set (Finset (Fin n))) := by
    intro B₁ hB1 B₂ hB2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hB1 hB2
    obtain ⟨hsub1, _, hgood1, _⟩ := hkeptB_spec hB1.1 hB1.2
    obtain ⟨hsub2, _, _, _⟩ := hkeptB_spec hB2.1 hB2.2
    have hne : (keptB B₁).Nonempty := by
      by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
      have h1 := (isGoodBinI2_iff.mp hgood1).1; rw [hmt, binSize_empty] at h1; linarith
    obtain ⟨a, ha⟩ := hne
    exact (P.part_eq_of_mem hB1.1 (hsub1 ha)).symm.trans (P.part_eq_of_mem hB2.1 (hsub2 (heq ▸ ha)))
  have hkept_maps : Set.MapsTo keptB (P.parts.filter (IsGoodBinI2 δ s) : Set (Finset (Fin n)))
      (P_can.parts.filter (IsGoodBinI2 δ s) : Set (Finset (Fin n))) := fun B hB ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hB ⊢
    exact ⟨hkept_mem B hB.1 hB.2, (hkeptB_spec hB.1 hB.2).2.2.1⟩
  have hreward_le : rewardI2 k s P ≤ rewardI2 k s P_can := by
    rw [rewardI2_eq_card_filter, rewardI2_eq_card_filter]
    exact Finset.card_le_card_of_injOn keptB hkept_maps hkept_inj
  have hcert_can : HasCertHalfI2 k s cert P_can := by
    rw [hasCertHalfI2_iff]; intro ψ
    have hle := (hasCertHalfI2_iff k s cert P).mp hP ψ
    have hdisj_ψ : ∀ B ∈ P.parts, IsGoodBinI2 δ s B →
        keptB B ∩ hugeClassFinset k s ψ = B ∩ hugeClassFinset k s ψ := fun B hBP hBgood ↦ by
      have hdiff := (hkeptB_spec hBP hBgood).2.1
      have hj_notX : ∀ {j}, j ∈ hugeClassFinset k s ψ → j ∉ X := fun hj hjX ↦
        (mem_nonHugeFinset_iff.mp hjX) (mem_hugeClassFinset_iff.mp hj).1
      ext j; simp only [Finset.mem_inter]
      exact ⟨fun ⟨hjB', hjψ⟩ ↦ ⟨(Finset.mem_sdiff.mp (hdiff ▸
          Finset.mem_sdiff.mpr ⟨hjB', hj_notX hjψ⟩)).1, hjψ⟩,
        fun ⟨hjB, hjψ⟩ ↦ ⟨(Finset.mem_sdiff.mp (hdiff.symm ▸
          Finset.mem_sdiff.mpr ⟨hjB, hj_notX hjψ⟩)).1, hjψ⟩⟩
    have hsum_img : ∑ B ∈ P.parts.filter (IsGoodBinI2 δ s),
        ((B ∩ hugeClassFinset k s ψ).card : ℝ) =
        ∑ B' ∈ (P.parts.filter (IsGoodBinI2 δ s)).image keptB,
          ((B' ∩ hugeClassFinset k s ψ).card : ℝ) := by
      rw [Finset.sum_image (fun B₁ h1 B₂ h2 h ↦ hkept_inj h1 h2 h)]
      exact Finset.sum_congr rfl fun B hB ↦ by
        rw [Finset.mem_filter] at hB; rw [hdisj_ψ B hB.1 hB.2]
    have himg_sub : (P.parts.filter (IsGoodBinI2 δ s)).image keptB ⊆
        P_can.parts.filter (IsGoodBinI2 δ s) := fun B' hB' ↦ by
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
      exact Finset.mem_coe.mp (hkept_maps (Finset.mem_coe.mpr hB))
    exact hle.trans (hsum_img ▸ Finset.sum_le_sum_of_subset_of_nonneg himg_sub
      fun _ _ _ ↦ Nat.cast_nonneg _)
  exact ⟨P_can, hcan_prop, hcert_can, hreward_le⟩

end CanonicalReduction

end Papers.arxiv_2202_10904
