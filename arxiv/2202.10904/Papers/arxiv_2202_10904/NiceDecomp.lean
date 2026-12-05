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

public import Papers.arxiv_2202_10904.NiceSolutions
public import Papers.arxiv_2202_10904.NiceCerts
public import Papers.arxiv_2202_10904.LinearGroupingI1
public import Papers.arxiv_2202_10904.LinearGroupingI2

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subproblem Decomposition and Observation 1 (`arXiv:2202.10904v1`, §3.3)

Formalizes the disjointness of the certificate-induced subproblem item sets
`subproblemI1Set` and `subproblemI2Set`, the subproblem optimal values `opt1` and `opt2`, the
partition combiner `combineI1I2Partitions`, Observation 1 under strictly sub-unit sizes
(`observation1_strictUnitSizes`), and existence of an optimal nice solution
(`exists_optimal_nice_solution`).

## Main declarations

- `disjoint_subproblemI1Set_subproblemI2Set`: disjointness of $I_1$ and $I_2$ under `nice4`.
- `opt1`, `opt2`, `rewardI1_le_opt1`, `rewardI2_le_opt2`: subproblem optima `opt₁` and `opt₂`.
- `combineI1I2Partitions`, `nebcReward_combineI1I2Partitions_ge`,
  `nebcRewardOnU_combineI1I2Partitions_ge`: lossless recombination of $I_1$ and $I_2$ solutions.
- `observation1_strictUnitSizes`, `exists_optimal_nice_solution`: Section 3.3 Observation 1
  (`opt-nice = opt₁ + opt₂` when `s j < 1`).

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 3.3, Observation 1 (lines 211–216).

## Formalization Notes

- Observation 1 (lines 214–216) fails when `s j = 1` items are present (formalized in
  `Observation1Erratum.lean`). Reducing first to `IsStrictUnitSizes s` via
  `nebcOpt_eq_unitCard_add_strictOpt` restores the exact decomposition.
-/

public section

namespace Papers.arxiv_2202_10904

section SubproblemDecomp

theorem disjoint_subproblemI1Set_subproblemI2Set {k n : ℕ} {s : Fin n → ℝ}
    {cert : CertificateVec k}
    (hcert : ∀ ψ, (cert ψ).2 + (cert ψ).1 ≤ (hugeClassFinset k s ψ).card) :
    Disjoint (subproblemI1Set k s cert) (subproblemI2Set k s cert) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  obtain ⟨ψ₁, hψ1⟩ := mem_subproblemI1Set_iff.mp hj1
  have hjH1 : j ∈ hugeClassFinset k s ψ₁ := lastItems_subset hψ1
  rcases mem_subproblemI2Set_iff.mp hj2 with hjnh | ⟨ψ₂, hψ2⟩
  · exact Finset.disjoint_left.mp (disjoint_nonHugeFinset_hugeFinset k s) hjnh
      (hugeClassFinset_subset_hugeFinset k s ψ₁ hjH1)
  · have hjH2 : j ∈ hugeClassFinset k s ψ₂ := firstItems_subset hψ2
    have hψ_eq : ψ₁ = ψ₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hugeClassFinset_pairwiseDisjoint k s
        (Set.mem_univ _) (Set.mem_univ _) hne) hjH1 hjH2
    subst hψ_eq
    exact Finset.disjoint_left.mp (disjoint_firstItems_lastItems (hcert ψ₁)) hψ2 hψ1

/-- Optimal objective value `opt₁` for subproblem `I₁` with certificate `cert`. -/
noncomputable def opt1 (Δ : ℝ) (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (cert : CertificateVec k) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finpartition (subproblemI1Set k s cert))).filter
    (HasCertHalfI1 Δ k s cert)).sup (rewardI1 Δ k s)

theorem opt1_def (Δ : ℝ) (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (cert : CertificateVec k) :
    opt1 Δ k s cert =
      (@Finset.filter (Finpartition (subproblemI1Set k s cert))
        (HasCertHalfI1 Δ k s cert) (Classical.decPred _) Finset.univ).sup (rewardI1 Δ k s) := by
  rfl

theorem rewardI1_le_opt1 {Δ : ℝ} {k n : ℕ} {s : Fin n → ℝ} {cert : CertificateVec k}
    {P₁ : Finpartition (subproblemI1Set k s cert)} (h : HasCertHalfI1 Δ k s cert P₁) :
    rewardI1 Δ k s P₁ ≤ opt1 Δ k s cert := by
  classical
  rw [opt1_def]
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ P₁, h⟩)

/-- Optimal objective value `opt₂` for subproblem `I₂` with certificate `cert`. -/
noncomputable def opt2 (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (cert : CertificateVec k) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finpartition (subproblemI2Set k s cert))).filter
    (HasCertHalfI2 k s cert)).sup (rewardI2 k s)

theorem opt2_def (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (cert : CertificateVec k) :
    opt2 k s cert =
      (@Finset.filter (Finpartition (subproblemI2Set k s cert))
        (HasCertHalfI2 k s cert) (Classical.decPred _) Finset.univ).sup (rewardI2 k s) := by
  rfl

theorem rewardI2_le_opt2 {k n : ℕ} {s : Fin n → ℝ} {cert : CertificateVec k}
    {P₂ : Finpartition (subproblemI2Set k s cert)} (h : HasCertHalfI2 k s cert P₂) :
    rewardI2 k s P₂ ≤ opt2 k s cert := by
  classical
  rw [opt2_def]
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ P₂, h⟩)

/-- Combine partitions `P₁` of `subproblemI1Set k s cert` and `P₂` of `subproblemI2Set k s cert`
into a full partition of `Finset.univ`, placing unused items in singleton bins. -/
noncomputable def combineI1I2Partitions (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (cert : CertificateVec k)
    (hcert : ∀ ψ, (cert ψ).2 + (cert ψ).1 ≤ (hugeClassFinset k s ψ).card)
    (P₁ : Finpartition (subproblemI1Set k s cert))
    (P₂ : Finpartition (subproblemI2Set k s cert)) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  combineSubpartitions (disjoint_subproblemI1Set_subproblemI2Set hcert) P₁ P₂

theorem combineI1I2Partitions_def (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (cert : CertificateVec k)
    (hcert : ∀ ψ, (cert ψ).2 + (cert ψ).1 ≤ (hugeClassFinset k s ψ).card)
    (P₁ : Finpartition (subproblemI1Set k s cert))
    (P₂ : Finpartition (subproblemI2Set k s cert)) :
    combineI1I2Partitions k s cert hcert P₁ P₂ =
      combineSubpartitions (disjoint_subproblemI1Set_subproblemI2Set hcert) P₁ P₂ := by
  rfl

theorem nebcReward_combineI1I2Partitions_ge {Δ : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    {n : ℕ} {s : Fin n → ℝ} (cert : CertificateVec (invDeltaNat Δ))
    (hcert : ∀ ψ, (cert ψ).2 + (cert ψ).1 ≤ (hugeClassFinset (invDeltaNat Δ) s ψ).card)
    (P₁ : Finpartition (subproblemI1Set (invDeltaNat Δ) s cert))
    (P₂ : Finpartition (subproblemI2Set (invDeltaNat Δ) s cert)) :
    rewardI1 Δ (invDeltaNat Δ) s P₁ + rewardI2 (invDeltaNat Δ) s P₂ ≤
      nebcReward Δ s (combineI1I2Partitions (invDeltaNat Δ) s cert hcert P₁ P₂) := by
  classical
  let P := combineI1I2Partitions (invDeltaNat Δ) s cert hcert P₁ P₂
  have hδpos : 0 < 1 / ((invDeltaNat Δ : ℕ) : ℝ) :=
    afptasDelta_def Δ ▸ afptasDelta_pos hΔpos hΔle
  have hδ3 : 3 * (1 / ((invDeltaNat Δ : ℕ) : ℝ)) ≤ Δ := by
    have h4 := afptasDelta_def Δ ▸ afptasDelta_le_div_four hΔpos hΔle
    linarith
  let G₁ := P₁.parts.filter (IsGoodBinI1 Δ (1 / ((invDeltaNat Δ : ℕ) : ℝ)) s)
  let G₂ := P₂.parts.filter (IsGoodBinI2 (1 / ((invDeltaNat Δ : ℕ) : ℝ)) s)
  have hdj : Disjoint G₁ G₂ := by
    rw [Finset.disjoint_left]
    intro B hB1 hB2
    have hP1 := (Finset.mem_filter.mp hB1).1
    have hP2 := (Finset.mem_filter.mp hB2).1
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr (P₁.ne_bot hP1)
    exact Finset.disjoint_left.mp (disjoint_subproblemI1Set_subproblemI2Set hcert)
      (P₁.le hP1 hj) (P₂.le hP2 hj)
  have hsub : G₁ ∪ G₂ ⊆ P.parts.filter (IsNearExactBin Δ s) := by
    intro B hB
    rw [Finset.mem_filter]
    rcases Finset.mem_union.mp hB with hB1 | hB2
    · rw [Finset.mem_filter] at hB1
      exact ⟨mem_combineSubpartitions_left _ P₁ P₂ hB1.1,
        hB1.2.isNearExactBin hδpos.le⟩
    · rw [Finset.mem_filter] at hB2
      exact ⟨mem_combineSubpartitions_right _ P₁ P₂ hB2.1,
        hB2.2.isNearExactBin hδ3⟩
  rw [rewardI1_eq_card_filter, rewardI2_eq_card_filter, nebcReward_def, partitionReward_def]
  have hfilt : @Finset.filter (Finset (Fin n)) (IsNearExactBin Δ s) (Classical.decPred _) P.parts =
      P.parts.filter (IsNearExactBin Δ s) := by ext; simp
  change G₁.card + G₂.card ≤
    (@Finset.filter (Finset (Fin n)) (IsNearExactBin Δ s) (Classical.decPred _) P.parts).card
  rw [hfilt, ← Finset.card_union_of_disjoint hdj]
  exact Finset.card_le_card hsub

theorem nebcRewardOnU_combineI1I2Partitions_ge {Δ : ℝ} (k : ℕ)
    {n : ℕ} {s : Fin n → ℝ} (cert : CertificateVec k)
    (hcert : ∀ ψ, (cert ψ).2 + (cert ψ).1 ≤ (hugeClassFinset k s ψ).card)
    (P₁ : Finpartition (subproblemI1Set k s cert))
    (P₂ : Finpartition (subproblemI2Set k s cert)) :
    nebcRewardOnU1 Δ s P₁ + nebcRewardOnU2 Δ s P₂ ≤
      nebcReward Δ s (combineI1I2Partitions k s cert hcert P₁ P₂) := by
  classical
  let P := combineI1I2Partitions k s cert hcert P₁ P₂
  let G₁ := P₁.parts.filter (IsNearExactBin Δ s)
  let G₂ := P₂.parts.filter (IsNearExactBin Δ s)
  have hdj : Disjoint G₁ G₂ := by
    rw [Finset.disjoint_left]
    intro B hB1 hB2
    have hP1 := (Finset.mem_filter.mp hB1).1
    have hP2 := (Finset.mem_filter.mp hB2).1
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr (P₁.ne_bot hP1)
    exact Finset.disjoint_left.mp (disjoint_subproblemI1Set_subproblemI2Set hcert)
      (P₁.le hP1 hj) (P₂.le hP2 hj)
  have hsub : G₁ ∪ G₂ ⊆ P.parts.filter (IsNearExactBin Δ s) := by
    intro B hB
    rw [Finset.mem_filter]
    rcases Finset.mem_union.mp hB with hB1 | hB2
    · rw [Finset.mem_filter] at hB1
      exact ⟨mem_combineSubpartitions_left _ P₁ P₂ hB1.1, hB1.2⟩
    · rw [Finset.mem_filter] at hB2
      exact ⟨mem_combineSubpartitions_right _ P₁ P₂ hB2.1, hB2.2⟩
  rw [nebcRewardOnU1_eq_card_filter, nebcRewardOnU2_eq_card_filter,
    nebcReward_def, partitionReward_def]
  have hfilt : @Finset.filter (Finset (Fin n)) (IsNearExactBin Δ s) (Classical.decPred _) P.parts =
      P.parts.filter (IsNearExactBin Δ s) := by ext; simp
  change G₁.card + G₂.card ≤
    (@Finset.filter (Finset (Fin n)) (IsNearExactBin Δ s) (Classical.decPred _) P.parts).card
  rw [hfilt, ← Finset.card_union_of_disjoint hdj]
  exact Finset.card_le_card hsub

private noncomputable def completeSubpartition {n : ℕ} (U : Finset (Fin n))
    (T : Finset (Finset (Fin n))) (_hTne : ∀ B ∈ T, B.Nonempty) (hTsub : ∀ B ∈ T, B ⊆ U)
    (hTdisj : (T : Set (Finset (Fin n))).PairwiseDisjoint id) : Finpartition U := by
  classical
  let rem : Finset (Fin n) := U \ T.biUnion id
  let parts : Finset (Finset (Fin n)) := T ∪ rem.image (fun j ↦ ({j} : Finset (Fin n)))
  refine Finpartition.ofErase parts ?_ ?_
  · rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    dsimp only [Function.onFun, id_eq]
    rcases Finset.mem_union.mp hA with hAT | hAR <;>
      rcases Finset.mem_union.mp hB with hBT | hBR
    · exact hTdisj hAT hBT hne
    · rcases Finset.mem_image.mp hBR with ⟨j, hj, rfl⟩
      rw [Finset.disjoint_singleton_right]
      exact fun hjA ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_biUnion.mpr ⟨A, hAT, hjA⟩)
    · rcases Finset.mem_image.mp hAR with ⟨j, hj, rfl⟩
      rw [Finset.disjoint_singleton_left]
      exact fun hjB ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_biUnion.mpr ⟨B, hBT, hjB⟩)
    · rcases Finset.mem_image.mp hAR with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hBR with ⟨j₂, _, rfl⟩
      rw [Finset.disjoint_singleton]
      exact fun heq ↦ hne (by rw [heq])
  · ext j
    simp only [parts, Finset.mem_sup, id_eq, Finset.mem_union, Finset.mem_image, rem,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨B, hBT | ⟨x, ⟨hxU, _⟩, rfl⟩, hjB⟩
      · exact hTsub B hBT hjB
      · rw [Finset.mem_singleton.mp hjB]; exact hxU
    · intro hjU
      by_cases hjb : ∃ B ∈ T, j ∈ B
      · obtain ⟨B, hBT, hjB⟩ := hjb
        exact ⟨B, Or.inl hBT, hjB⟩
      · exact ⟨{j}, Or.inr ⟨j, ⟨hjU, by simpa [Finset.mem_biUnion] using hjb⟩, rfl⟩,
          Finset.mem_singleton_self j⟩

private theorem mem_parts_completeSubpartition_iff {n : ℕ} {U : Finset (Fin n)}
    {T : Finset (Finset (Fin n))} {hTne : ∀ B ∈ T, B.Nonempty} {hTsub : ∀ B ∈ T, B ⊆ U}
    {hTdisj : (T : Set (Finset (Fin n))).PairwiseDisjoint id} {B : Finset (Fin n)} :
    B ∈ (completeSubpartition U T hTne hTsub hTdisj).parts ↔
      B ∈ T ∨ ∃ j ∈ U \ T.biUnion id, B = {j} := by
  classical
  dsimp only [completeSubpartition]
  rw [Finpartition.ofErase_parts, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨_, hT | ⟨j, hj, rfl⟩⟩
    · exact Or.inl hT
    · exact Or.inr ⟨j, hj, rfl⟩
  · rintro (hT | ⟨j, hj, rfl⟩)
    · exact ⟨(hTne B hT).ne_empty, Or.inl hT⟩
    · exact ⟨Finset.singleton_ne_empty j, Or.inr ⟨j, hj, rfl⟩⟩

private theorem nice_to_subpartitions {Δ ε : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    {n : ℕ} {s : Fin n → ℝ} (hs : IsStrictUnitSizes s)
    {cert : CertificateVec (invDeltaNat Δ)}
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : IsNiceSolution Δ ε s cert P) :
    ∃ (P₁ : Finpartition (subproblemI1Set (invDeltaNat Δ) s cert))
      (P₂ : Finpartition (subproblemI2Set (invDeltaNat Δ) s cert)),
      HasCertHalfI1 Δ (invDeltaNat Δ) s cert P₁ ∧
      HasCertHalfI2 (invDeltaNat Δ) s cert P₂ ∧
      nebcReward Δ s P = rewardI1 Δ (invDeltaNat Δ) s P₁ + rewardI2 (invDeltaNat Δ) s P₂ := by
  classical
  have hδ : afptasDelta Δ = 1 / ((invDeltaNat Δ : ℕ) : ℝ) := afptasDelta_def Δ
  have hδpos : 0 < 1 / ((invDeltaNat Δ : ℕ) : ℝ) := hδ ▸ afptasDelta_pos hΔpos hΔle
  rcases isNiceSolution_iff.mp hP with
    ⟨T₁, T₂, hTdisj, hTunion, hT1_good, hT2_good, hT1_huge, hT1_last, hT2_first, _, hT1_cov,
      hT2_cov⟩
  have hT1_parts : T₁ ⊆ P.parts := fun B hB ↦
    (Finset.mem_filter.mp (hTunion ▸ Finset.mem_union_left _ hB)).1
  have hT2_parts : T₂ ⊆ P.parts := fun B hB ↦
    (Finset.mem_filter.mp (hTunion ▸ Finset.mem_union_right _ hB)).1
  have hT1_sub : ∀ B ∈ T₁, B ⊆ subproblemI1Set (invDeltaNat Δ) s cert := fun B hB j hj ↦ by
    have hjH : j ∈ hugeClassFinset (invDeltaNat Δ) s (hugeClassIdx (invDeltaNat Δ) (s j)) :=
      mem_hugeClassFinset_iff.mpr ⟨hδ ▸ hT1_huge B hB j hj, rfl⟩
    exact mem_subproblemI1Set_iff.mpr ⟨_, hT1_last _ B hB j hj hjH⟩
  have hT2_sub : ∀ B ∈ T₂, B ⊆ subproblemI2Set (invDeltaNat Δ) s cert := fun B hB j hj ↦ by
    rw [mem_subproblemI2Set_iff]
    by_cases hjh : isHuge (1 / ((invDeltaNat Δ : ℕ) : ℝ)) s j
    · have hjH : j ∈ hugeClassFinset (invDeltaNat Δ) s (hugeClassIdx (invDeltaNat Δ) (s j)) :=
        mem_hugeClassFinset_iff.mpr ⟨hjh, rfl⟩
      exact Or.inr ⟨_, hT2_first _ B hB j hj hjH⟩
    · exact Or.inl (mem_nonHugeFinset_iff.mpr hjh)
  let P₁ := completeSubpartition (subproblemI1Set (invDeltaNat Δ) s cert) T₁
    (fun B hB ↦ Finset.nonempty_iff_ne_empty.mpr (P.ne_bot (hT1_parts hB))) hT1_sub
    (fun A hA B hB hne ↦ P.disjoint (hT1_parts hA) (hT1_parts hB) hne)
  let P₂ := completeSubpartition (subproblemI2Set (invDeltaNat Δ) s cert) T₂
    (fun B hB ↦ Finset.nonempty_iff_ne_empty.mpr (P.ne_bot (hT2_parts hB))) hT2_sub
    (fun A hA B hB hne ↦ P.disjoint (hT2_parts hA) (hT2_parts hB) hne)
  have hG1 : P₁.parts.filter (IsGoodBinI1 Δ (1 / ((invDeltaNat Δ : ℕ) : ℝ)) s) = T₁ := by
    ext B
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hBP1, hgood⟩
      rcases mem_parts_completeSubpartition_iff.mp hBP1 with hT | ⟨j, _, rfl⟩
      · exact hT
      · exfalso
        rw [isGoodBinI1_iff, binSize_singleton] at hgood
        linarith [(isStrictUnitSizes_iff.mp hs j).2, hgood.1]
    · intro hB
      exact ⟨mem_parts_completeSubpartition_iff.mpr (Or.inl hB), hδ ▸ hT1_good B hB⟩
  have hG2 : P₂.parts.filter (IsGoodBinI2 (1 / ((invDeltaNat Δ : ℕ) : ℝ)) s) = T₂ := by
    ext B
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hBP2, hgood⟩
      rcases mem_parts_completeSubpartition_iff.mp hBP2 with hT | ⟨j, _, rfl⟩
      · exact hT
      · exfalso
        rw [isGoodBinI2_iff, binSize_singleton] at hgood
        linarith [(isStrictUnitSizes_iff.mp hs j).2, hgood.1]
    · intro hB
      exact ⟨mem_parts_completeSubpartition_iff.mpr (Or.inl hB), hδ ▸ hT2_good B hB⟩
  refine ⟨P₁, P₂, ?_, ?_, ?_⟩
  · rw [hasCertHalfI1_iff]; intro ψ; rw [hG1]
    simpa only [Nat.cast_sum] using hT1_cov ψ
  · rw [hasCertHalfI2_iff]; intro ψ; rw [hG2]
    simpa only [Nat.cast_sum] using hT2_cov ψ
  · rw [nebcReward_def, partitionReward_def, rewardI1_eq_card_filter, rewardI2_eq_card_filter,
      hG1, hG2]
    have hfilt : @Finset.filter (Finset (Fin n)) (IsNearExactBin Δ s) (Classical.decPred _)
        P.parts = P.parts.filter (IsNearExactBin Δ s) := by ext; simp
    rw [hfilt, ← hTunion, Finset.card_union_of_disjoint hTdisj]

private theorem subpartitions_to_nice {Δ ε : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    {n : ℕ} {s : Fin n → ℝ} (hs : IsStrictUnitSizes s)
    {cert : CertificateVec (invDeltaNat Δ)} (hvalid : IsValidCert Δ ε s cert)
    (P₁ : Finpartition (subproblemI1Set (invDeltaNat Δ) s cert))
    (hP1 : HasCertHalfI1 Δ (invDeltaNat Δ) s cert P₁)
    (P₂ : Finpartition (subproblemI2Set (invDeltaNat Δ) s cert))
    (hP2 : HasCertHalfI2 (invDeltaNat Δ) s cert P₂) :
    ∃ P : Finpartition (Finset.univ : Finset (Fin n)),
      IsNiceSolution Δ ε s cert P ∧
      nebcReward Δ s P = rewardI1 Δ (invDeltaNat Δ) s P₁ + rewardI2 (invDeltaNat Δ) s P₂ := by
  classical
  have hδ : afptasDelta Δ = 1 / ((invDeltaNat Δ : ℕ) : ℝ) := afptasDelta_def Δ
  have hδpos : 0 < 1 / ((invDeltaNat Δ : ℕ) : ℝ) := hδ ▸ afptasDelta_pos hΔpos hΔle
  have hδ3 : 3 * (1 / ((invDeltaNat Δ : ℕ) : ℝ)) ≤ Δ := by
    have h4 := hδ ▸ afptasDelta_le_div_four hΔpos hΔle
    linarith
  have hcert_le : ∀ ψ,
      (cert ψ).2 + (cert ψ).1 ≤ (hugeClassFinset (invDeltaNat Δ) s ψ).card :=
    fun ψ ↦ (isValidCert_iff.mp hvalid ψ).1
  let T₁ := P₁.parts.filter (IsGoodBinI1 Δ (1 / ((invDeltaNat Δ : ℕ) : ℝ)) s)
  let T₂ := P₂.parts.filter (IsGoodBinI2 (1 / ((invDeltaNat Δ : ℕ) : ℝ)) s)
  let P₁' := completeSubpartition (subproblemI1Set (invDeltaNat Δ) s cert) T₁
    (fun B hB ↦ Finset.nonempty_iff_ne_empty.mpr (P₁.ne_bot (Finset.mem_filter.mp hB).1))
    (fun B hB ↦ P₁.le (Finset.mem_filter.mp hB).1)
    (fun A hA B hB hne ↦ P₁.disjoint (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hne)
  let P₂' := completeSubpartition (subproblemI2Set (invDeltaNat Δ) s cert) T₂
    (fun B hB ↦ Finset.nonempty_iff_ne_empty.mpr (P₂.ne_bot (Finset.mem_filter.mp hB).1))
    (fun B hB ↦ P₂.le (Finset.mem_filter.mp hB).1)
    (fun A hA B hB hne ↦ P₂.disjoint (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hne)
  let P := combineI1I2Partitions (invDeltaNat Δ) s cert hcert_le P₁' P₂'
  have hdj : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro B hB1 hB2
    have hP1B := (Finset.mem_filter.mp hB1).1
    have hP2B := (Finset.mem_filter.mp hB2).1
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr (P₁.ne_bot hP1B)
    exact Finset.disjoint_left.mp (disjoint_subproblemI1Set_subproblemI2Set hcert_le)
      (P₁.le hP1B hj) (P₂.le hP2B hj)
  have hunion : T₁ ∪ T₂ = P.parts.filter (IsNearExactBin Δ s) := by
    ext B
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (hB1 | hB2)
      · exact ⟨mem_combineSubpartitions_left _ P₁' P₂'
          (mem_parts_completeSubpartition_iff.mpr (Or.inl hB1)),
          (Finset.mem_filter.mp hB1).2.isNearExactBin hδpos.le⟩
      · exact ⟨mem_combineSubpartitions_right _ P₁' P₂'
          (mem_parts_completeSubpartition_iff.mpr (Or.inl hB2)),
          (Finset.mem_filter.mp hB2).2.isNearExactBin hδ3⟩
    · rintro ⟨hBP, hBne⟩
      rcases mem_combineSubpartitions_cases _ P₁' P₂' hBP with h1 | h2 | ⟨j, _, _, rfl⟩
      · rcases mem_parts_completeSubpartition_iff.mp h1 with hT1 | ⟨j, _, rfl⟩
        · exact Or.inl hT1
        · exfalso; rw [isNearExactBin_iff, binSize_singleton] at hBne
          linarith [(isStrictUnitSizes_iff.mp hs j).2]
      · rcases mem_parts_completeSubpartition_iff.mp h2 with hT2 | ⟨j, _, rfl⟩
        · exact Or.inr hT2
        · exfalso; rw [isNearExactBin_iff, binSize_singleton] at hBne
          linarith [(isStrictUnitSizes_iff.mp hs j).2]
      · exfalso; rw [isNearExactBin_iff, binSize_singleton] at hBne
        linarith [(isStrictUnitSizes_iff.mp hs j).2]
  have hfilt : @Finset.filter (Finset (Fin n)) (IsNearExactBin Δ s) (Classical.decPred _)
      P.parts = P.parts.filter (IsNearExactBin Δ s) := by ext; simp
  have hnice : IsNiceSolution Δ ε s cert P := by
    rw [isNiceSolution_iff]
    refine ⟨T₁, T₂, hdj, ?_, ?_, ?_, ?_, ?_, ?_, hvalid, ?_, ?_⟩
    · rw [hfilt]; exact hunion
    · intro B hB; exact hδ ▸ (Finset.mem_filter.mp hB).2
    · intro B hB; exact hδ ▸ (Finset.mem_filter.mp hB).2
    · intro B hB j hj
      have hj1 : j ∈ subproblemI1Set (invDeltaNat Δ) s cert :=
        P₁.le (Finset.mem_filter.mp hB).1 hj
      obtain ⟨ψ, hψ⟩ := mem_subproblemI1Set_iff.mp hj1
      exact hδ ▸ (mem_hugeClassFinset_iff.mp (lastItems_subset hψ)).1
    · intro ψ B hB j hj hjH
      have hj1 : j ∈ subproblemI1Set (invDeltaNat Δ) s cert :=
        P₁.le (Finset.mem_filter.mp hB).1 hj
      obtain ⟨ψ', hψ'⟩ := mem_subproblemI1Set_iff.mp hj1
      have hψ_eq : ψ' = ψ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hugeClassFinset_pairwiseDisjoint (invDeltaNat Δ) s
          (Set.mem_univ _) (Set.mem_univ _) hne) (lastItems_subset hψ') hjH
      exact hψ_eq ▸ hψ'
    · intro ψ B hB j hj hjH
      have hj2 : j ∈ subproblemI2Set (invDeltaNat Δ) s cert :=
        P₂.le (Finset.mem_filter.mp hB).1 hj
      rcases mem_subproblemI2Set_iff.mp hj2 with hjnh | ⟨ψ', hψ'⟩
      · exfalso
        exact Finset.disjoint_left.mp (disjoint_nonHugeFinset_hugeFinset (invDeltaNat Δ) s) hjnh
          (hugeClassFinset_subset_hugeFinset (invDeltaNat Δ) s ψ hjH)
      · have hψ_eq : ψ' = ψ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hugeClassFinset_pairwiseDisjoint (invDeltaNat Δ) s
            (Set.mem_univ _) (Set.mem_univ _) hne) (firstItems_subset hψ') hjH
        exact hψ_eq ▸ hψ'
    · intro ψ
      have hc := (hasCertHalfI1_iff Δ (invDeltaNat Δ) s cert P₁).mp hP1 ψ
      simpa only [Nat.cast_sum] using hc
    · intro ψ
      have hc := (hasCertHalfI2_iff (invDeltaNat Δ) s cert P₂).mp hP2 ψ
      simpa only [Nat.cast_sum] using hc
  refine ⟨P, hnice, ?_⟩
  rw [nebcReward_def, partitionReward_def, rewardI1_eq_card_filter, rewardI2_eq_card_filter]
  rw [hfilt, ← hunion, Finset.card_union_of_disjoint hdj]

/-- **Observation 1 (`GRBC_arxiv.tex` lines 214–216)** under `IsStrictUnitSizes`: for any
certificate `cert` admitting a nice solution, the maximum nice reward over `cert` equals
`opt1 Δ k s cert + opt2 k s cert`. -/
theorem observation1_strictUnitSizes {Δ ε : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    {n : ℕ} {s : Fin n → ℝ} (hs : IsStrictUnitSizes s) (cert : CertificateVec (invDeltaNat Δ))
    (hcert_ex : ∃ P₀ : Finpartition (Finset.univ : Finset (Fin n)),
      IsNiceSolution Δ ε s cert P₀) :
    (@Finset.filter (Finpartition (Finset.univ : Finset (Fin n)))
      (IsNiceSolution Δ ε s cert) (Classical.decPred _) Finset.univ).sup (nebcReward Δ s) =
      opt1 Δ (invDeltaNat Δ) s cert + opt2 (invDeltaNat Δ) s cert := by
  classical
  obtain ⟨P₀, hP0⟩ := hcert_ex
  have hvalid : IsValidCert Δ ε s cert :=
    (isNiceSolution_iff.mp hP0).choose_spec.choose_spec.2.2.2.2.2.2.2.1
  obtain ⟨P₁₀, P₂₀, hP10, hP20, _⟩ := nice_to_subpartitions hΔpos hΔle hs hP0
  have hne1 : (@Finset.filter (Finpartition (subproblemI1Set (invDeltaNat Δ) s cert))
      (HasCertHalfI1 Δ (invDeltaNat Δ) s cert) (Classical.decPred _) Finset.univ).Nonempty :=
    ⟨P₁₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP10⟩⟩
  have hne2 : (@Finset.filter (Finpartition (subproblemI2Set (invDeltaNat Δ) s cert))
      (HasCertHalfI2 (invDeltaNat Δ) s cert) (Classical.decPred _) Finset.univ).Nonempty :=
    ⟨P₂₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP20⟩⟩
  obtain ⟨P₁_opt, hP1_mem, hP1_eq⟩ := Finset.exists_mem_eq_sup _ hne1 (rewardI1 Δ (invDeltaNat Δ) s)
  obtain ⟨P₂_opt, hP2_mem, hP2_eq⟩ := Finset.exists_mem_eq_sup _ hne2 (rewardI2 (invDeltaNat Δ) s)
  have hopt1_eq : opt1 Δ (invDeltaNat Δ) s cert = rewardI1 Δ (invDeltaNat Δ) s P₁_opt := by
    rw [opt1_def]
    convert hP1_eq
  have hopt2_eq : opt2 (invDeltaNat Δ) s cert = rewardI2 (invDeltaNat Δ) s P₂_opt := by
    rw [opt2_def]
    convert hP2_eq
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun P hP ↦ ?_
    rw [Finset.mem_filter] at hP
    obtain ⟨P₁, P₂, hP1, hP2, hrew⟩ := nice_to_subpartitions hΔpos hΔle hs hP.2
    rw [hrew]
    exact Nat.add_le_add (rewardI1_le_opt1 hP1) (rewardI2_le_opt2 hP2)
  · obtain ⟨P_opt, hP_nice, hP_rew⟩ := subpartitions_to_nice hΔpos hΔle hs hvalid
      P₁_opt (Finset.mem_filter.mp hP1_mem).2 P₂_opt (Finset.mem_filter.mp hP2_mem).2
    rw [hopt1_eq, hopt2_eq, ← hP_rew]
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_nice⟩)

/-- Existence of an optimal nice solution `(certOpt, Popt)` (`opt-nice`) satisfying Lemma 1 and
Observation 1 under `IsStrictUnitSizes s`. -/
theorem exists_optimal_nice_solution {Δ ε : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    (hεpos : 0 < ε) (hεle : ε ≤ 1 / 12) {n : ℕ} {s : Fin n → ℝ}
    (hs : IsStrictUnitSizes s) :
    ∃ (certOpt : CertificateVec (invDeltaNat Δ))
      (Popt : Finpartition (Finset.univ : Finset (Fin n))),
      IsNiceSolution Δ ε s certOpt Popt ∧
      (∀ cert P, IsNiceSolution Δ ε s cert P → nebcReward Δ s P ≤ nebcReward Δ s Popt) ∧
      (1 - 2 * ε) * (nebcOpt Δ s : ℝ) ≤ (nebcReward Δ s Popt : ℝ) ∧
      nebcReward Δ s Popt =
        opt1 Δ (invDeltaNat Δ) s certOpt + opt2 (invDeltaNat Δ) s certOpt := by
  classical
  obtain ⟨P_best, hP_best⟩ := exists_optimal_nebc Δ s
  obtain ⟨cert₀, P₀, hP0, hrew0⟩ :=
    exists_nice_solution hΔpos hΔle hεpos hεle hs.isValidSizes P_best
  let allNice := (validCertFinset Δ ε s ×ˢ
    (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n))))).filter
      fun p ↦ IsNiceSolution Δ ε s p.1 p.2
  have hcert0_valid : IsValidCert Δ ε s cert₀ :=
    (isNiceSolution_iff.mp hP0).choose_spec.choose_spec.2.2.2.2.2.2.2.1
  have hp0_mem : (cert₀, P₀) ∈ allNice := by
    rw [Finset.mem_filter, Finset.mem_product, mem_validCertFinset_iff hΔpos hΔle hεpos hεle]
    exact ⟨⟨hcert0_valid, Finset.mem_univ _⟩, hP0⟩
  obtain ⟨⟨certOpt, Popt⟩, hmem, hmax⟩ :=
    Finset.exists_max_image allNice (fun p ↦ nebcReward Δ s p.2)
    ⟨(cert₀, P₀), hp0_mem⟩
  have hniceOpt : IsNiceSolution Δ ε s certOpt Popt := (Finset.mem_filter.mp hmem).2
  have hall : ∀ cert P, IsNiceSolution Δ ε s cert P → nebcReward Δ s P ≤ nebcReward Δ s Popt := by
    intro cert P hP
    have hcv : IsValidCert Δ ε s cert :=
      (isNiceSolution_iff.mp hP).choose_spec.choose_spec.2.2.2.2.2.2.2.1
    have hmemP : (cert, P) ∈ allNice := by
      rw [Finset.mem_filter, Finset.mem_product, mem_validCertFinset_iff hΔpos hΔle hεpos hεle]
      exact ⟨⟨hcv, Finset.mem_univ _⟩, hP⟩
    exact hmax (cert, P) hmemP
  have hge_nebc : (1 - 2 * ε) * (nebcOpt Δ s : ℝ) ≤ (nebcReward Δ s Popt : ℝ) := by
    have hle : (nebcReward Δ s P₀ : ℝ) ≤ (nebcReward Δ s Popt : ℝ) := by
      exact_mod_cast hall cert₀ P₀ hP0
    linarith [hP_best ▸ hrew0]
  have hobs1 : nebcReward Δ s Popt =
      opt1 Δ (invDeltaNat Δ) s certOpt + opt2 (invDeltaNat Δ) s certOpt := by
    rw [← observation1_strictUnitSizes hΔpos hΔle hs certOpt ⟨Popt, hniceOpt⟩]
    refine le_antisymm ?_ ?_
    · exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hniceOpt⟩)
    · exact Finset.sup_le fun P hP ↦ hall certOpt P (Finset.mem_filter.mp hP).2
  exact ⟨certOpt, Popt, hniceOpt, hall, hge_nebc, hobs1⟩

end SubproblemDecomp

end Papers.arxiv_2202_10904
