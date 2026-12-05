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

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Grouping for Subproblem $I_1$ (`arXiv:2202.10904v1`, §4.1)

Formalizes the subproblem $I_1$ item subset `subproblemI1Set`, the $I_1$ objective `rewardI1`,
the certificate half-coverage predicate `HasCertHalfI1`, the class-wise linear grouping list
`classListI1` and rounded-up sizes `roundUpSizeI1`, and both parts of Lemma 3 (`lingroup1_sound`
and `lingroup1_roundup_ge`). All results are proved under standard Lean axioms.

## Main declarations

- `subproblemI1Set`, `rewardI1`, `HasCertHalfI1`, `nebcRewardOnU1`: canonical $I_1$ subset,
  good-bin reward, half-certificate constraint, and near-exact reward on $U_1$.
- `classListI1`, `roundUpSizeI1`: class-wise $I_1$ item list and linear-grouped rounded-up sizes.
- `lingroup1_sound`: Lemma 3 part 2 (good bins under `roundUpSizeI1` are near-exact under `s`).
- `lingroup1_roundup_ge`: Lemma 3 part 1 (`(1 - ε) * rewardI1 Δ k s P ≤ rewardI1 Δ k s' P'`).

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 4.1, lines 221–246.
-/

public section

namespace Papers.arxiv_2202_10904

section SubproblemI1Defs

/-- Canonical item subset $I_1$ induced by a certificate vector `cert`: the union over all huge
classes `ψ` of the last `(cert ψ).1` items `lastItems k s ψ (cert ψ).1`. -/
noncomputable def subproblemI1Set (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (cert : CertificateVec k) : Finset (Fin n) :=
  Finset.univ.biUnion fun ψ ↦ lastItems k s ψ (cert ψ).1

theorem subproblemI1Set_def (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (cert : CertificateVec k) :
    subproblemI1Set k s cert = Finset.univ.biUnion fun ψ ↦ lastItems k s ψ (cert ψ).1 := by
  rfl

@[simp]
theorem mem_subproblemI1Set_iff {k n : ℕ} {s : Fin n → ℝ} {cert : CertificateVec k}
    {j : Fin n} :
    j ∈ subproblemI1Set k s cert ↔ ∃ ψ, j ∈ lastItems k s ψ (cert ψ).1 := by
  rw [subproblemI1Set_def]
  simp

theorem subproblemI1Set_subset_hugeFinset (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (cert : CertificateVec k) :
    subproblemI1Set k s cert ⊆ hugeFinset k s := by
  intro j hj
  obtain ⟨ψ, hjψ⟩ := mem_subproblemI1Set_iff.mp hj
  exact hugeClassFinset_subset_hugeFinset k s ψ (lastItems_subset hjψ)

theorem mem_subproblemI1Set_mem_hugeClassFinset {k n : ℕ} {s : Fin n → ℝ}
    {cert : CertificateVec k} {j : Fin n} (hj : j ∈ subproblemI1Set k s cert) :
    isHuge (1 / (k : ℝ)) s j ∧
      j ∈ hugeClassFinset k s (hugeClassIdx k (s j)) ∧
      j ∈ lastItems k s (hugeClassIdx k (s j)) (cert (hugeClassIdx k (s j))).1 := by
  obtain ⟨ψ, hjψ⟩ := mem_subproblemI1Set_iff.mp hj
  have hjH : j ∈ hugeClassFinset k s ψ := lastItems_subset hjψ
  obtain ⟨hjHuge, hjIdx⟩ := mem_hugeClassFinset_iff.mp hjH
  rw [hjIdx]
  exact ⟨hjHuge, hjIdx ▸ hjH, hjψ⟩

/-- Number of good $I_1$ bins (`1 + 1 / k ≤ binSize s B < 1 + Δ`) in a partition `P` of `U`. -/
noncomputable def rewardI1 (Δ : ℝ) (k : ℕ) {n : ℕ} (s : Fin n → ℝ) {U : Finset (Fin n)}
    (P : Finpartition U) : ℕ := by
  classical
  exact (P.parts.filter fun B ↦ IsGoodBinI1 Δ (1 / (k : ℝ)) s B).card

theorem rewardI1_def (Δ : ℝ) (k : ℕ) {n : ℕ} (s : Fin n → ℝ) {U : Finset (Fin n)}
    (P : Finpartition U) :
    rewardI1 Δ k s P =
      (@Finset.filter (Finset (Fin n)) (fun B ↦ IsGoodBinI1 Δ (1 / (k : ℝ)) s B)
        (Classical.decPred _) P.parts).card := by
  rfl

theorem rewardI1_eq_card_filter (Δ : ℝ) (k : ℕ) {n : ℕ} (s : Fin n → ℝ) {U : Finset (Fin n)}
    (P : Finpartition U) [DecidablePred (fun B ↦ IsGoodBinI1 Δ (1 / (k : ℝ)) s B)] :
    rewardI1 Δ k s P = (P.parts.filter fun B ↦ IsGoodBinI1 Δ (1 / (k : ℝ)) s B).card := by
  classical
  rw [rewardI1_def]
  congr 1
  ext B
  simp

theorem rewardI1_le_parts_card (Δ : ℝ) (k : ℕ) {n : ℕ} (s : Fin n → ℝ) {U : Finset (Fin n)}
    (P : Finpartition U) :
    rewardI1 Δ k s P ≤ P.parts.card := by
  classical
  rw [rewardI1_eq_card_filter]
  exact Finset.card_filter_le _ _

/-- Certificate half-coverage condition for $I_1$: for every huge class `ψ`, the good bins of
`P` together contain at least `(cert ψ).1 / 2` items of class `ψ`. -/
def HasCertHalfI1 (Δ : ℝ) (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (cert : CertificateVec k)
    {U : Finset (Fin n)} (P : Finpartition U) : Prop := by
  classical
  exact ∀ ψ : Fin (hugeClassCount k),
    ((cert ψ).1 : ℝ) / 2 ≤
      ∑ B ∈ P.parts.filter (IsGoodBinI1 Δ (1 / (k : ℝ)) s),
        ((B ∩ hugeClassFinset k s ψ).card : ℝ)

theorem hasCertHalfI1_def (Δ : ℝ) (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (cert : CertificateVec k)
    {U : Finset (Fin n)} (P : Finpartition U) :
    HasCertHalfI1 Δ k s cert P =
      (∀ ψ : Fin (hugeClassCount k),
        ((cert ψ).1 : ℝ) / 2 ≤
          ∑ B ∈ @Finset.filter (Finset (Fin n)) (IsGoodBinI1 Δ (1 / (k : ℝ)) s)
            (Classical.decPred _) P.parts,
            ((B ∩ hugeClassFinset k s ψ).card : ℝ)) := by
  rfl

theorem hasCertHalfI1_iff (Δ : ℝ) (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (cert : CertificateVec k)
    {U : Finset (Fin n)} (P : Finpartition U)
    [DecidablePred (IsGoodBinI1 Δ (1 / (k : ℝ)) s)] :
    HasCertHalfI1 Δ k s cert P ↔
      ∀ ψ : Fin (hugeClassCount k),
        ((cert ψ).1 : ℝ) / 2 ≤
          ∑ B ∈ P.parts.filter (IsGoodBinI1 Δ (1 / (k : ℝ)) s),
            ((B ∩ hugeClassFinset k s ψ).card : ℝ) := by
  classical
  rw [hasCertHalfI1_def]
  refine forall_congr' fun ψ ↦ ?_
  have hf : @Finset.filter (Finset (Fin n)) (IsGoodBinI1 Δ (1 / (k : ℝ)) s)
      (Classical.decPred _) P.parts = P.parts.filter (IsGoodBinI1 Δ (1 / (k : ℝ)) s) := by
    ext B; simp
  rw [hf]

/-- Number of near-exact covered bins (`1 ≤ binSize s B < 1 + Δ`) in a partition `P` of `U`. -/
noncomputable def nebcRewardOnU1 (Δ : ℝ) {n : ℕ} (s : Fin n → ℝ) {U : Finset (Fin n)}
    (P : Finpartition U) : ℕ := by
  classical
  exact (P.parts.filter fun B ↦ IsNearExactBin Δ s B).card

theorem nebcRewardOnU1_def (Δ : ℝ) {n : ℕ} (s : Fin n → ℝ) {U : Finset (Fin n)}
    (P : Finpartition U) :
    nebcRewardOnU1 Δ s P =
      (@Finset.filter (Finset (Fin n)) (fun B ↦ IsNearExactBin Δ s B)
        (Classical.decPred _) P.parts).card := by
  rfl

theorem nebcRewardOnU1_eq_card_filter (Δ : ℝ) {n : ℕ} (s : Fin n → ℝ) {U : Finset (Fin n)}
    (P : Finpartition U) [DecidablePred (fun B ↦ IsNearExactBin Δ s B)] :
    nebcRewardOnU1 Δ s P = (P.parts.filter fun B ↦ IsNearExactBin Δ s B).card := by
  classical
  rw [nebcRewardOnU1_def]
  congr 1
  ext B
  simp

end SubproblemI1Defs

section LinearGroupingI1

/-- Ordered list of items of huge class `ψ` in $I_1$ (the suffix `lastItems k s ψ (v ψ)`
of `hugeClassList k s ψ`). -/
noncomputable def classListI1 (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (v : Fin (hugeClassCount k) → ℕ) (ψ : Fin (hugeClassCount k)) : List (Fin n) :=
  (hugeClassList k s ψ).filter fun j ↦ decide (j ∈ lastItems k s ψ (v ψ))

theorem classListI1_def (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (v : Fin (hugeClassCount k) → ℕ) (ψ : Fin (hugeClassCount k)) :
    classListI1 k s v ψ =
      (hugeClassList k s ψ).filter fun j ↦ decide (j ∈ lastItems k s ψ (v ψ)) := by
  rfl

theorem classListI1_sublist (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (v : Fin (hugeClassCount k) → ℕ) (ψ : Fin (hugeClassCount k)) :
    (classListI1 k s v ψ).Sublist (hugeClassList k s ψ) := by
  rw [classListI1_def]
  exact List.filter_sublist

theorem nodup_classListI1 (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (v : Fin (hugeClassCount k) → ℕ) (ψ : Fin (hugeClassCount k)) :
    (classListI1 k s v ψ).Nodup :=
  nodup_hugeClassList.sublist (classListI1_sublist k s v ψ)

theorem mem_classListI1_iff {k n : ℕ} {s : Fin n → ℝ} {v : Fin (hugeClassCount k) → ℕ}
    {ψ : Fin (hugeClassCount k)} {j : Fin n} :
    j ∈ classListI1 k s v ψ ↔ j ∈ lastItems k s ψ (v ψ) := by
  rw [classListI1_def, List.mem_filter, mem_hugeClassList_iff]
  simp only [decide_eq_true_eq]
  exact ⟨(·.2), fun hj ↦ ⟨lastItems_subset hj, hj⟩⟩

@[simp]
theorem toFinset_classListI1 (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (v : Fin (hugeClassCount k) → ℕ) (ψ : Fin (hugeClassCount k)) :
    (classListI1 k s v ψ).toFinset = lastItems k s ψ (v ψ) := by
  ext j
  rw [List.mem_toFinset, mem_classListI1_iff]

theorem length_classListI1_of_le {k n : ℕ} {s : Fin n → ℝ} {v : Fin (hugeClassCount k) → ℕ}
    {ψ : Fin (hugeClassCount k)} (hv : v ψ ≤ (hugeClassFinset k s ψ).card) :
    (classListI1 k s v ψ).length = v ψ := by
  rw [← List.toFinset_card_of_nodup (nodup_classListI1 k s v ψ), toFinset_classListI1,
    card_lastItems_eq hv]

theorem pairwise_antitone_classListI1 (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (v : Fin (hugeClassCount k) → ℕ) (ψ : Fin (hugeClassCount k)) :
    (classListI1 k s v ψ).Pairwise (fun a b ↦ s b ≤ s a) := by
  have hanti : (hugeClassList k s ψ).Pairwise (fun a b ↦ s b ≤ s a) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    exact antitone_hugeClassList_size hij.le hj
  exact hanti.sublist (classListI1_sublist k s v ψ)

/-- Rounded-up size of item `j` in $I_1$ under linear grouping with `K = linearGroupCount invEps k`
groups per huge class. -/
noncomputable def roundUpSizeI1 (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (v : Fin (hugeClassCount k) → ℕ) (j : Fin n) : ℝ := by
  classical
  exact roundUpGrouped (linearGroupCount invEps k) s (classListI1 k s v)
    (fun i ↦ if isHuge (1 / (k : ℝ)) s i then some (hugeClassIdx k (s i)) else none) j

theorem roundUpSizeI1_def (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (v : Fin (hugeClassCount k) → ℕ) (j : Fin n) :
    roundUpSizeI1 invEps k s v j =
      roundUpGrouped (linearGroupCount invEps k) s (classListI1 k s v)
        (fun i ↦ @ite _ (isHuge (1 / (k : ℝ)) s i) (Classical.propDecidable _)
          (some (hugeClassIdx k (s i))) none) j := by
  rfl

theorem le_roundUpSizeI1 (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (v : Fin (hugeClassCount k) → ℕ) (j : Fin n) :
    s j ≤ roundUpSizeI1 invEps k s v j := by
  rw [roundUpSizeI1_def]
  exact le_roundUpGrouped _ _ _ _ _

theorem roundUpSizeI1_eq_roundUpSizeList {invEps k n : ℕ} {s : Fin n → ℝ}
    {v : Fin (hugeClassCount k) → ℕ} {ψ : Fin (hugeClassCount k)} {j : Fin n}
    (hj : j ∈ hugeClassFinset k s ψ) :
    roundUpSizeI1 invEps k s v j =
      roundUpSizeList (linearGroupCount invEps k) s (classListI1 k s v ψ) j := by
  obtain ⟨hHuge, hIdx⟩ := mem_hugeClassFinset_iff.mp hj
  rw [roundUpSizeI1_def, roundUpGrouped_def, ite_eq_left hHuge, hIdx]

theorem exists_mem_class_eq_roundUpSizeI1 {invEps k n : ℕ} {s : Fin n → ℝ}
    {v : Fin (hugeClassCount k) → ℕ} {ψ : Fin (hugeClassCount k)} {j : Fin n}
    (hj : j ∈ lastItems k s ψ (v ψ)) :
    ∃ y ∈ lastItems k s ψ (v ψ), roundUpSizeI1 invEps k s v j = s y := by
  rw [roundUpSizeI1_eq_roundUpSizeList (lastItems_subset hj)]
  obtain ⟨y, hyL, hy_eq⟩ := exists_mem_eq_roundUpSizeList (linearGroupCount invEps k) s
    (mem_classListI1_iff.mpr hj)
  exact ⟨y, mem_classListI1_iff.mp hyL, hy_eq⟩

theorem roundUpSizeI1_bounds_of_mem {invEps k n : ℕ} {s : Fin n → ℝ}
    (hs : IsValidSizes s) {cert : CertificateVec k} {j : Fin n}
    (hj : j ∈ subproblemI1Set k s cert) :
    1 / (k : ℝ) ≤ roundUpSizeI1 invEps k s (fun ψ ↦ (cert ψ).1) j ∧
      roundUpSizeI1 invEps k s (fun ψ ↦ (cert ψ).1) j ≤ 1 := by
  obtain ⟨ψ, hjψ⟩ := mem_subproblemI1Set_iff.mp hj
  obtain ⟨y, hy, hy_eq⟩ := exists_mem_class_eq_roundUpSizeI1 (v := fun ψ ↦ (cert ψ).1) hjψ
  have hyH : y ∈ hugeClassFinset k s ψ := lastItems_subset hy
  rw [hy_eq]
  exact ⟨isHuge_iff.mp (mem_hugeClassFinset_iff.mp hyH).1, (isValidSizes_iff.mp hs y).2⟩

theorem roundUpSizeI1_sub_lt_of_mem {invEps k n : ℕ} (hk : 2 ≤ k) {s : Fin n → ℝ}
    (hs : IsValidSizes s) {cert : CertificateVec k} {j : Fin n}
    (hj : j ∈ subproblemI1Set k s cert) :
    roundUpSizeI1 invEps k s (fun ψ ↦ (cert ψ).1) j - s j < 1 / (k : ℝ) ^ 3 := by
  obtain ⟨ψ, hjψ⟩ := mem_subproblemI1Set_iff.mp hj
  obtain ⟨y, hy, hy_eq⟩ := exists_mem_class_eq_roundUpSizeI1 (v := fun ψ ↦ (cert ψ).1) hjψ
  rw [hy_eq]
  have hdiff := hugeClassFinset_size_diff_lt hk hs (lastItems_subset hy) (lastItems_subset hjψ)
  exact (abs_lt.mp hdiff).2

theorem card_image_roundUpSizeI1_le {invEps k n : ℕ} (he : 0 < invEps) (hk : 1 ≤ k)
    (s : Fin n → ℝ) (cert : CertificateVec k) :
    ((subproblemI1Set k s cert).image
        (roundUpSizeI1 invEps k s (fun ψ ↦ (cert ψ).1))).card ≤
      hugeClassCount k * linearGroupCount invEps k := by
  classical
  have hK : 0 < linearGroupCount invEps k := linearGroupCount_pos he (by omega)
  let v := fun ψ ↦ (cert ψ).1
  let cls : Fin n → Option (Fin (hugeClassCount k)) := fun i ↦
    @ite _ (isHuge (1 / (k : ℝ)) s i) (Classical.propDecidable _)
      (some (hugeClassIdx k (s i))) none
  have heq : (subproblemI1Set k s cert).image (roundUpSizeI1 invEps k s v) =
      (subproblemI1Set k s cert).image
        (roundUpGrouped (linearGroupCount invEps k) s (classListI1 k s v) cls) := by
    ext r; simp only [Finset.mem_image, roundUpSizeI1_def, v, cls]
  rw [heq]
  have hcov : ∀ x ∈ subproblemI1Set k s cert, ∃ ψ ∈ (Finset.univ : Finset (Fin (hugeClassCount k))),
      cls x = some ψ ∧ x ∈ classListI1 k s v ψ := by
    intro x hx
    obtain ⟨ψ, hxψ⟩ := mem_subproblemI1Set_iff.mp hx
    obtain ⟨hxH, hxIdx⟩ := mem_hugeClassFinset_iff.mp (lastItems_subset hxψ)
    refine ⟨ψ, Finset.mem_univ ψ, ?_, mem_classListI1_iff.mpr hxψ⟩
    dsimp only [cls]
    rw [ite_eq_left hxH, hxIdx]
  simpa using card_image_roundUpGrouped_le hK s (classListI1 k s v) cls Finset.univ
    (subproblemI1Set k s cert) hcov

end LinearGroupingI1

section Lemma3

private theorem two_mul_inv_k_sq_lt {k : ℕ} (hk : 4 ≤ k) :
    (2 * k : ℝ) * (1 / (k : ℝ) ^ 3) < 1 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (2 * k : ℝ) * (1 / (k : ℝ) ^ 3) = 2 / (k : ℝ) ^ 2 := by
    field_simp
  have h2 : 2 / (k : ℝ) ^ 2 < 1 / (k : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hkpos]
    nlinarith
  exact h1.symm ▸ h2

/-- **Lemma 3, Part 2 (`GRBC_arxiv.tex` lines 233, 236)**: every good bin `B ⊆ U₁` under the
rounded-up sizes `roundUpSizeI1` is near-exact under the original sizes `s`. -/
theorem lingroup1_bin_sound {invEps n : ℕ} {Δ : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    {s : Fin n → ℝ} (hs : IsValidSizes s) (cert : CertificateVec (invDeltaNat Δ))
    {B : Finset (Fin n)} (hBU : B ⊆ subproblemI1Set (invDeltaNat Δ) s cert)
    (hB : IsGoodBinI1 Δ (1 / (invDeltaNat Δ : ℝ))
      (roundUpSizeI1 invEps (invDeltaNat Δ) s (fun ψ ↦ (cert ψ).1)) B) :
    IsNearExactBin Δ s B := by
  let k := invDeltaNat Δ
  let v := fun ψ ↦ (cert ψ).1
  let s' := roundUpSizeI1 invEps k s v
  have hk4 : 4 ≤ k := four_le_invDeltaNat hΔpos hΔle
  have hB' : IsGoodBinI1 Δ (1 / (k : ℝ)) s' B := hB
  rw [isGoodBinI1_iff] at hB'
  rw [isNearExactBin_iff]
  have hs_le_s' : ∀ j, s j ≤ s' j := fun j ↦ le_roundUpSizeI1 invEps k s v j
  have hhi : binSize s B < 1 + Δ := by
    have hsum : binSize s B ≤ binSize s' B := by
      simp only [binSize_def]
      exact Finset.sum_le_sum fun j _ ↦ hs_le_s' j
    linarith [hB'.2]
  have hcard : B.card < 2 * k := by
    refine card_huge_lt_two_mul (by omega : 1 ≤ k) hΔle hB'.2 fun j hj ↦ ?_
    exact (roundUpSizeI1_bounds_of_mem hs (hBU hj)).1
  have hdiff : binSize s' B - binSize s B ≤ (B.card : ℝ) * (1 / (k : ℝ) ^ 3) := by
    simp only [binSize_def, ← Finset.sum_sub_distrib]
    calc ∑ j ∈ B, (s' j - s j)
        ≤ ∑ _j ∈ B, (1 / (k : ℝ) ^ 3) := Finset.sum_le_sum fun j hj ↦
          (roundUpSizeI1_sub_lt_of_mem (by omega) hs (hBU hj)).le
      _ = (B.card : ℝ) * (1 / (k : ℝ) ^ 3) := by simp
  have hk3_nonneg : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 3 := by positivity
  have hcard_mul : (B.card : ℝ) * (1 / (k : ℝ) ^ 3) ≤ (2 * k : ℝ) * (1 / (k : ℝ) ^ 3) := by
    refine mul_le_mul_of_nonneg_right ?_ hk3_nonneg
    exact_mod_cast hcard.le
  have h2k := two_mul_inv_k_sq_lt hk4
  exact ⟨by linarith [hB'.1], hhi⟩

/-- **Lemma 3, Part 2 (`GRBC_arxiv.tex` lines 233, 236)**: for any partition `P'` of `U₁`, the
near-exact reward under `s` is at least the good-bin reward under `roundUpSizeI1`. -/
theorem lingroup1_sound {invEps n : ℕ} {Δ : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    {s : Fin n → ℝ} (hs : IsValidSizes s) (cert : CertificateVec (invDeltaNat Δ))
    (P' : Finpartition (subproblemI1Set (invDeltaNat Δ) s cert)) :
    rewardI1 Δ (invDeltaNat Δ)
        (roundUpSizeI1 invEps (invDeltaNat Δ) s (fun ψ ↦ (cert ψ).1)) P' ≤
      nebcRewardOnU1 Δ s P' := by
  classical
  rw [rewardI1_eq_card_filter, nebcRewardOnU1_eq_card_filter]
  refine Finset.card_le_card fun B hB ↦ ?_
  rw [Finset.mem_filter] at hB ⊢
  exact ⟨hB.1, lingroup1_bin_sound hΔpos hΔle hs cert (P'.le hB.1) hB.2⟩

private lemma card_inter_hugeClassFinset_sum_eq {k n : ℕ} {s : Fin n → ℝ}
    {cert : CertificateVec k} {B : Finset (Fin n)} (hBU : B ⊆ subproblemI1Set k s cert) :
    ∑ ψ : Fin (hugeClassCount k), (B ∩ hugeClassFinset k s ψ).card = B.card := by
  have hpd : Set.PairwiseDisjoint (Set.univ : Set (Fin (hugeClassCount k)))
      (fun ψ ↦ B ∩ hugeClassFinset k s ψ) := by
    intro ψ₁ _ ψ₂ _ hne
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (hugeClassFinset_pairwiseDisjoint k s (Set.mem_univ ψ₁) (Set.mem_univ ψ₂) hne)
  rw [← Finset.card_biUnion (fun ψ₁ _ ψ₂ _ hne ↦ hpd (Set.mem_univ ψ₁) (Set.mem_univ ψ₂) hne)]
  congr 1
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
  constructor
  · rintro ⟨_, hjB, _⟩; exact hjB
  · intro hjB
    obtain ⟨ψ, hjψ⟩ := mem_subproblemI1Set_iff.mp (hBU hjB)
    exact ⟨ψ, hjB, lastItems_subset hjψ⟩

/-- **Lemma 3, Part 1 (`GRBC_arxiv.tex` lines 232–246)**: given any partition `P` of `U₁`
satisfying `HasCertHalfI1`, there is a partition `P'` of `U₁` whose good-bin count under
`roundUpSizeI1` is at least `(1 - 1 / invEps) * rewardI1 Δ k s P`. -/
theorem lingroup1_roundup_ge {invEps n : ℕ} {Δ : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    (he : 12 ≤ invEps) {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec (invDeltaNat Δ))
    (hcert : IsValidCert Δ (1 / (invEps : ℝ)) s cert)
    (P : Finpartition (subproblemI1Set (invDeltaNat Δ) s cert))
    (hP : HasCertHalfI1 Δ (invDeltaNat Δ) s cert P) :
    ∃ P' : Finpartition (subproblemI1Set (invDeltaNat Δ) s cert),
      (1 - 1 / (invEps : ℝ)) * (rewardI1 Δ (invDeltaNat Δ) s P : ℝ) ≤
        (rewardI1 Δ (invDeltaNat Δ)
          (roundUpSizeI1 invEps (invDeltaNat Δ) s (fun ψ ↦ (cert ψ).1)) P' : ℝ) := by
  classical
  let k := invDeltaNat Δ
  let δ := 1 / (k : ℝ)
  let ε := 1 / (invEps : ℝ)
  let v := fun ψ ↦ (cert ψ).1
  let s' := roundUpSizeI1 invEps k s v
  let U₁ := subproblemI1Set k s cert
  let K := linearGroupCount invEps k
  have hk4 : 4 ≤ k := four_le_invDeltaNat hΔpos hΔle
  have hkpos : 0 < k := by omega
  have hepos : 0 < invEps := by omega
  have hK : 0 < K := linearGroupCount_pos hepos hkpos
  have hδpos : 0 < δ := by positivity
  have hδ_le_Δ4 : δ ≤ Δ / 4 := by
    have h := afptasDelta_le_div_four hΔpos hΔle
    rwa [afptasDelta_def] at h
  have h4δ_le_Δ : 4 * δ ≤ Δ := by linarith
  have h2k_inv : (2 * k : ℝ) * (1 / (k : ℝ) ^ 3) < δ := two_mul_inv_k_sq_lt hk4
  have hv_le : ∀ ψ, v ψ ≤ (hugeClassFinset k s ψ).card := fun ψ ↦ by
    have h := (isValidCert_iff.mp hcert ψ).1
    dsimp only [v, k]
    omega
  have hL_len : ∀ ψ, (classListI1 k s v ψ).length = v ψ :=
    fun ψ ↦ length_classListI1_of_le (hv_le ψ)
  let G := P.parts.filter (IsGoodBinI1 Δ δ s)
  let keptBins := G.filter fun B ↦ binSize s B ≤ 1 + 3 * δ
  let freeBins := G.filter fun B ↦ 1 + 3 * δ < binSize s B
  have hG_disj : Disjoint keptBins freeBins := by
    rw [Finset.disjoint_left]
    intro B h1 h2
    rw [Finset.mem_filter] at h1 h2
    linarith [h1.2, h2.2]
  have hG_union : keptBins ∪ freeBins = G := by
    ext B
    simp only [keptBins, freeBins, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      by_cases hle : binSize s B ≤ 1 + 3 * δ
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, lt_of_not_ge hle⟩
  have hG_card : keptBins.card + freeBins.card = G.card := by
    rw [← Finset.card_union_of_disjoint hG_disj, hG_union]
  let freeItems : Finset (Fin n) := freeBins.biUnion id
  have hfree_sub : freeItems ⊆ U₁ := Finset.biUnion_subset.mpr fun B hB ↦
    P.le (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
  have hfree_part : ∀ x ∈ freeItems, P.part x ∈ freeBins := fun x hx ↦ by
    obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx
    have hBP : B ∈ P.parts := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
    rwa [P.part_eq_of_mem hBP hxB]
  let L_sub : Fin (hugeClassCount k) → List (Fin n) :=
    fun ψ ↦ (classListI1 k s v ψ).filter (fun j ↦ decide (j ∈ freeItems))
  let G_shift : Fin (hugeClassCount k) → ℕ :=
    fun ψ ↦ groupSize (classListI1 k s v ψ).length K ⟨0, hK⟩
  let replaceItem : Fin n → Option (Fin n) := fun x ↦
    let ψ := hugeClassIdx k (s x)
    if (classListI1 k s v ψ).length < K then
      if x ∈ freeItems then some x else none
    else
      shiftRightItem (L_sub ψ) (G_shift ψ) x
  let preimageItem : Fin n → Option (Fin n) := fun y ↦
    let ψ := hugeClassIdx k (s y)
    if (classListI1 k s v ψ).length < K then
      if y ∈ freeItems then some y else none
    else
      shiftLeftItem (L_sub ψ) (G_shift ψ) y
  have hLsub_nd : ∀ ψ, (L_sub ψ).Nodup := fun ψ ↦ (nodup_classListI1 k s v ψ).filter _
  have hLsub_mem : ∀ ψ x, x ∈ L_sub ψ ↔ x ∈ lastItems k s ψ (v ψ) ∧ x ∈ freeItems := by
    intro ψ x
    rw [List.mem_filter, mem_classListI1_iff]
    simp
  have hrep_iff : ∀ x y, preimageItem y = some x ↔ replaceItem x = some y := by
    intro x y
    constructor
    · intro hy
      dsimp only [preimageItem] at hy
      set ψ := hugeClassIdx k (s y)
      split_ifs at hy with hlen hxfree
      · obtain rfl := Option.some.inj hy
        dsimp only [replaceItem]
        rw [ite_eq_left hlen, ite_eq_left hxfree]
      · have hsr := (shiftLeftItem_eq_some_iff_shiftRightItem (hLsub_nd ψ) (G_shift ψ) x y).mp hy
        obtain ⟨j, _, rfl, _, _⟩ := (shiftRightItem_eq_some_iff (hLsub_nd ψ) (G_shift ψ) _ y).mp hsr
        have hxL := (hLsub_mem ψ (L_sub ψ)[j.1]).mp (List.getElem_mem j.2)
        have hxIdx : hugeClassIdx k (s (L_sub ψ)[j.1]) = ψ :=
          (mem_hugeClassFinset_iff.mp (lastItems_subset hxL.1)).2
        dsimp only [replaceItem]
        rw [hxIdx, ite_eq_right hlen]
        exact hsr
    · intro hx
      dsimp only [replaceItem] at hx
      set ψ := hugeClassIdx k (s x)
      split_ifs at hx with hlen hxfree
      · obtain rfl := Option.some.inj hx
        dsimp only [preimageItem]
        rw [ite_eq_left hlen, ite_eq_left hxfree]
      · have hy_sr := (shiftRightItem_eq_some_iff (hLsub_nd ψ) (G_shift ψ) x y).mp hx
        obtain ⟨_, i, _, rfl, _⟩ := hy_sr
        have hyL := (hLsub_mem ψ (L_sub ψ)[i.1]).mp (List.getElem_mem i.2)
        have hyIdx : hugeClassIdx k (s (L_sub ψ)[i.1]) = ψ :=
          (mem_hugeClassFinset_iff.mp (lastItems_subset hyL.1)).2
        dsimp only [preimageItem]
        rw [hyIdx, ite_eq_right hlen]
        exact (shiftLeftItem_eq_some_iff_shiftRightItem (hLsub_nd ψ) (G_shift ψ) x _).mpr hx
  have hrep_props : ∀ x y, x ∈ freeItems → replaceItem x = some y →
      y ∈ freeItems ∧ s' y ≤ s x ∧ s x - s' y < 1 / (k : ℝ) ^ 3 := by
    intro x y hxfree hrep
    have hxU : x ∈ U₁ := hfree_sub hxfree
    obtain ⟨_, hxH, hxLast⟩ := mem_subproblemI1Set_mem_hugeClassFinset hxU
    set ψ := hugeClassIdx k (s x)
    dsimp only [replaceItem] at hrep
    change (if (classListI1 k s v ψ).length < K then if x ∈ freeItems then some x else none
      else shiftRightItem (L_sub ψ) (G_shift ψ) x) = some y at hrep
    by_cases hlen : (classListI1 k s v ψ).length < K
    · rw [ite_eq_left hlen, ite_eq_left hxfree, Option.some.injEq] at hrep
      subst hrep
      have hs'x : s' x = s x := by
        dsimp only [s']
        rw [roundUpSizeI1_eq_roundUpSizeList hxH, roundUpSizeList_eq_self_of_lt s hlen]
      rw [hs'x, sub_self]
      exact ⟨hxfree, le_rfl, by positivity⟩
    · rw [ite_eq_right hlen] at hrep
      have hKL : K ≤ (classListI1 k s v ψ).length := not_lt.mp hlen
      obtain ⟨_, i, _, rfl, _⟩ := (shiftRightItem_eq_some_iff (hLsub_nd ψ) (G_shift ψ) x y).mp hrep
      have hyL := (hLsub_mem ψ (L_sub ψ)[i.1]).mp (List.getElem_mem i.2)
      have hyH : (L_sub ψ)[i.1] ∈ hugeClassFinset k s ψ := lastItems_subset hyL.1
      have hs'y_eq : s' (L_sub ψ)[i.1] =
          roundUpSizeList K s (classListI1 k s v ψ) (L_sub ψ)[i.1] :=
        roundUpSizeI1_eq_roundUpSizeList hyH
      have hs'y_le : s' (L_sub ψ)[i.1] ≤ s x := by
        rw [hs'y_eq]
        exact roundUpSizeList_le_of_shiftRightItem_antitone hK s (nodup_classListI1 k s v ψ)
          hKL (pairwise_antitone_classListI1 k s v ψ) (List.filter_sublist) le_rfl hrep
      have hdiff := hugeClassFinset_size_diff_lt (by omega : 2 ≤ k) hs hxH hyH
      have hsy_le_s'y : s (L_sub ψ)[i.1] ≤ s' (L_sub ψ)[i.1] :=
        le_roundUpSizeI1 invEps k s v (L_sub ψ)[i.1]
      exact ⟨hyL.2, hs'y_le, by linarith [(abs_lt.mp hdiff).2]⟩
  let fullFreeBins := freeBins.filter fun B ↦ ∀ x ∈ B, (replaceItem x).isSome
  let color : Fin n → Finset (Fin n) ⊕ Fin n := fun y ↦
    if P.part y ∈ keptBins then Sum.inl (P.part y)
    else match preimageItem y with
    | some x => if P.part x ∈ fullFreeBins then Sum.inl (P.part x) else Sum.inr y
    | none => Sum.inr y
  let P' : Finpartition U₁ := Finpartition.ofSetSetoid (Setoid.ker color) U₁
  have hP'_part_eq : ∀ a ∈ U₁, P'.part a = U₁.filter fun y ↦ color y = color a := fun a ha ↦ by
    ext y
    rw [Finpartition.mem_part_ofSetSetoid_iff_rel, Finset.mem_filter]
    exact ⟨fun ⟨_, hyU, hrel⟩ ↦ ⟨hyU, hrel.symm⟩, fun ⟨hyU, heq⟩ ↦ ⟨ha, hyU, heq.symm⟩⟩
  have hkept_good : ∀ B ∈ keptBins, B ∈ P'.parts ∧ IsGoodBinI1 Δ δ s' B := by
    intro B hB
    have hBG : B ∈ G := (Finset.mem_filter.mp hB).1
    have hBle : binSize s B ≤ 1 + 3 * δ := (Finset.mem_filter.mp hB).2
    have hBP : B ∈ P.parts := (Finset.mem_filter.mp hBG).1
    have hBgood : IsGoodBinI1 Δ δ s B := (Finset.mem_filter.mp hBG).2
    have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hBP)
    obtain ⟨a, haB⟩ := hBne
    have haU : a ∈ U₁ := P.le hBP haB
    have hBa : B = P'.part a := by
      rw [hP'_part_eq a haU]
      ext y
      rw [Finset.mem_filter]
      constructor
      · intro hyB
        refine ⟨P.le hBP hyB, ?_⟩
        dsimp only [color]
        rw [P.part_eq_of_mem hBP hyB, P.part_eq_of_mem hBP haB, ite_eq_left hB, ite_eq_left hB]
      · rintro ⟨hyU, hcol⟩
        dsimp only [color] at hcol
        rw [P.part_eq_of_mem hBP haB, ite_eq_left hB] at hcol
        by_cases hyk : P.part y ∈ keptBins
        · rw [ite_eq_left hyk, Sum.inl.injEq] at hcol
          rw [← hcol]
          exact P.mem_part hyU
        · rw [ite_eq_right hyk] at hcol
          cases hpre : preimageItem y with
          | none => rw [hpre] at hcol; simp at hcol
          | some x =>
            rw [hpre] at hcol
            dsimp only at hcol
            by_cases hxf : P.part x ∈ fullFreeBins
            · rw [ite_eq_left hxf, Sum.inl.injEq] at hcol
              have hxB : P.part x ∈ freeBins := (Finset.mem_filter.mp hxf).1
              rw [hcol] at hxB
              exact absurd hB (Finset.disjoint_left.mp hG_disj |>.mt (not_not.mpr hxB))
            · rw [ite_eq_right hxf] at hcol; simp at hcol
    have hBmem : B ∈ P'.parts := hBa ▸ (P'.part_mem.mpr haU)
    have hBU : B ⊆ U₁ := P.le hBP
    have hcard_lt : B.card < 2 * k := card_huge_lt_two_mul (by omega : 1 ≤ k) hΔle
      (isGoodBinI1_iff.mp hBgood).2 fun j hj ↦
        isHuge_iff.mp (mem_subproblemI1Set_mem_hugeClassFinset (hBU hj)).1
    have hdiff : binSize s' B - binSize s B ≤ (B.card : ℝ) * (1 / (k : ℝ) ^ 3) := by
      simp only [binSize_def, ← Finset.sum_sub_distrib]
      calc ∑ j ∈ B, (s' j - s j)
          ≤ ∑ _j ∈ B, (1 / (k : ℝ) ^ 3) := Finset.sum_le_sum fun j hj ↦
            (roundUpSizeI1_sub_lt_of_mem (by omega) hs (hBU hj)).le
        _ = (B.card : ℝ) * (1 / (k : ℝ) ^ 3) := by simp
    have hlo : 1 + δ ≤ binSize s' B := by
      have hsum : binSize s B ≤ binSize s' B := by
        simp only [binSize_def]; exact Finset.sum_le_sum fun j _ ↦ le_roundUpSizeI1 invEps k s v j
      linarith [(isGoodBinI1_iff.mp hBgood).1]
    have hcard_mul : (B.card : ℝ) * (1 / (k : ℝ) ^ 3) ≤ (2 * k : ℝ) * (1 / (k : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lt.le) (by positivity)
    have hhi : binSize s' B < 1 + Δ := by linarith
    exact ⟨hBmem, isGoodBinI1_iff.mpr ⟨hlo, hhi⟩⟩
  let shiftBin : Finset (Fin n) → Finset (Fin n) := fun B ↦
    U₁.filter fun y ↦ color y = Sum.inl B
  have hfull_good : ∀ B ∈ fullFreeBins, shiftBin B ∈ P'.parts ∧
      IsGoodBinI1 Δ δ s' (shiftBin B) ∧ (∀ y ∈ shiftBin B, y ∈ freeItems ∧
        ∃ x ∈ B, replaceItem x = some y) := by
    intro B hB
    have hBfree : B ∈ freeBins := (Finset.mem_filter.mp hB).1
    have hBall : ∀ x ∈ B, (replaceItem x).isSome := (Finset.mem_filter.mp hB).2
    have hBG : B ∈ G := (Finset.mem_filter.mp hBfree).1
    have hBgt : 1 + 3 * δ < binSize s B := (Finset.mem_filter.mp hBfree).2
    have hBP : B ∈ P.parts := (Finset.mem_filter.mp hBG).1
    have hBgood : IsGoodBinI1 Δ δ s B := (Finset.mem_filter.mp hBG).2
    have hB_free_sub : B ⊆ freeItems := Finset.subset_biUnion_of_mem id hBfree
    have hnot_kept : B ∉ keptBins := Finset.disjoint_right.mp hG_disj hBfree
    have hmem_shift : ∀ y, y ∈ shiftBin B ↔ ∃ x ∈ B, replaceItem x = some y := by
      intro y
      simp only [shiftBin, Finset.mem_filter]
      constructor
      · rintro ⟨_, hcol⟩
        dsimp only [color] at hcol
        by_cases hyk : P.part y ∈ keptBins
        · rw [ite_eq_left hyk, Sum.inl.injEq] at hcol
          exact absurd (hcol ▸ hyk) hnot_kept
        · rw [ite_eq_right hyk] at hcol
          cases hpre : preimageItem y with
          | none => rw [hpre] at hcol; simp at hcol
          | some x =>
            rw [hpre] at hcol
            dsimp only at hcol
            by_cases hxf : P.part x ∈ fullFreeBins
            · rw [ite_eq_left hxf, Sum.inl.injEq] at hcol
              have hx_rep := (hrep_iff x y).mp hpre
              have hxU : x ∈ U₁ := by
                by_contra hxU'
                have hpe := P.part_eq_empty.mpr hxU'
                rw [hcol] at hpe
                exact P.ne_bot hBP hpe
              have hxB : x ∈ B := hcol ▸ P.mem_part hxU
              exact ⟨x, hxB, hx_rep⟩
            · rw [ite_eq_right hxf] at hcol; simp at hcol
      · rintro ⟨x, hxB, hrep⟩
        have hy_prop := hrep_props x y (hB_free_sub hxB) hrep
        refine ⟨hfree_sub hy_prop.1, ?_⟩
        have hy_nk : P.part y ∉ keptBins := fun hyk ↦
          Finset.disjoint_left.mp hG_disj hyk (hfree_part y hy_prop.1)
        have hpre := (hrep_iff x y).mpr hrep
        dsimp only [color]
        rw [ite_eq_right hy_nk, hpre]
        dsimp only
        rw [P.part_eq_of_mem hBP hxB, ite_eq_left hB]
    have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hBP)
    obtain ⟨x₀, hx0B⟩ := hBne
    obtain ⟨y₀, hy0_rep⟩ := Option.isSome_iff_exists.mp (hBall x₀ hx0B)
    have hy0_shift : y₀ ∈ shiftBin B := (hmem_shift y₀).mpr ⟨x₀, hx0B, hy0_rep⟩
    have hy0U : y₀ ∈ U₁ := (Finset.mem_filter.mp hy0_shift).1
    have hcol_y0 : color y₀ = Sum.inl B := (Finset.mem_filter.mp hy0_shift).2
    have hPart_eq : shiftBin B = P'.part y₀ := by
      rw [hP'_part_eq y₀ hy0U, hcol_y0]
    have hmemP' : shiftBin B ∈ P'.parts := hPart_eq ▸ (P'.part_mem.mpr hy0U)
    let f : Fin n → Fin n := fun x ↦ (replaceItem x).getD x
    have hf_eq : ∀ x ∈ B, replaceItem x = some (f x) := fun x hxB ↦ by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hBall x hxB)
      dsimp only [f]
      rw [hy]
      rfl
    have hbij : binSize s' (shiftBin B) = ∑ x ∈ B, s' (f x) := by
      simp only [binSize_def]
      refine Finset.sum_nbij' (fun y ↦ (preimageItem y).getD y) f ?_ ?_ ?_ ?_ ?_
      · intro y hy
        obtain ⟨x, hxB, hrep⟩ := (hmem_shift y).mp hy
        rwa [(hrep_iff x y).mpr hrep]
      · intro x hxB
        exact (hmem_shift (f x)).mpr ⟨x, hxB, hf_eq x hxB⟩
      · intro y hy
        obtain ⟨x, hxB, hrep⟩ := (hmem_shift y).mp hy
        have hpre := (hrep_iff x y).mpr hrep
        rw [hpre, Option.getD_some]
        have hf := hf_eq x hxB
        rw [hrep, Option.some.injEq] at hf
        exact hf.symm
      · intro x hxB
        have hf := hf_eq x hxB
        rw [(hrep_iff x (f x)).mpr hf, Option.getD_some]
      · intro y hy
        obtain ⟨x, hxB, hrep⟩ := (hmem_shift y).mp hy
        have hpre := (hrep_iff x y).mpr hrep
        have hf := hf_eq x hxB
        rw [hpre, Option.getD_some]
        rw [hrep, Option.some.injEq] at hf
        rw [hf]
    have hhi : binSize s' (shiftBin B) < 1 + Δ := by
      rw [hbij]
      have hle : ∑ x ∈ B, s' (f x) ≤ binSize s B := by
        simp only [binSize_def]
        exact Finset.sum_le_sum fun x hxB ↦
          (hrep_props x (f x) (hB_free_sub hxB) (hf_eq x hxB)).2.1
      linarith [(isGoodBinI1_iff.mp hBgood).2]
    have hBU : B ⊆ U₁ := P.le hBP
    have hcard_lt : B.card < 2 * k := card_huge_lt_two_mul (by omega : 1 ≤ k) hΔle
      (isGoodBinI1_iff.mp hBgood).2 fun j hj ↦
        isHuge_iff.mp (mem_subproblemI1Set_mem_hugeClassFinset (hBU hj)).1
    have hdiff : binSize s B - binSize s' (shiftBin B) ≤ (B.card : ℝ) * (1 / (k : ℝ) ^ 3) := by
      rw [hbij]
      simp only [binSize_def, ← Finset.sum_sub_distrib]
      calc ∑ x ∈ B, (s x - s' (f x))
          ≤ ∑ _x ∈ B, (1 / (k : ℝ) ^ 3) := Finset.sum_le_sum fun x hxB ↦
            (hrep_props x (f x) (hB_free_sub hxB) (hf_eq x hxB)).2.2.le
        _ = (B.card : ℝ) * (1 / (k : ℝ) ^ 3) := by simp
    have hcard_mul : (B.card : ℝ) * (1 / (k : ℝ) ^ 3) ≤ (2 * k : ℝ) * (1 / (k : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lt.le) (by positivity)
    have hlo : 1 + δ ≤ binSize s' (shiftBin B) := by linarith
    refine ⟨hmemP', isGoodBinI1_iff.mpr ⟨hlo, hhi⟩, fun y hy ↦ ?_⟩
    obtain ⟨x, hxB, hrep⟩ := (hmem_shift y).mp hy
    exact ⟨(hrep_props x y (hB_free_sub hxB) hrep).1, x, hxB, hrep⟩
  let outBin : Finset (Fin n) → Finset (Fin n) := fun B ↦
    if B ∈ keptBins then B else shiftBin B
  have hmaps : Set.MapsTo outBin ((keptBins ∪ fullFreeBins : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))) (P'.parts.filter (IsGoodBinI1 Δ δ s') : Set (Finset (Fin n))) := by
    intro B hB
    rw [Finset.mem_coe, Finset.mem_filter]
    rw [Finset.mem_coe, Finset.mem_union] at hB
    rcases hB with hBk | hBf
    · dsimp only [outBin]
      rw [ite_eq_left hBk]
      exact hkept_good B hBk
    · have hBnk : B ∉ keptBins := Finset.disjoint_right.mp hG_disj
        (Finset.mem_filter.mp hBf).1
      dsimp only [outBin]
      rw [ite_eq_right hBnk]
      exact ⟨(hfull_good B hBf).1, (hfull_good B hBf).2.1⟩
  have hinj : Set.InjOn outBin ((keptBins ∪ fullFreeBins : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))) := by
    intro B₁ hB₁ B₂ hB₂ heq
    rw [Finset.mem_coe, Finset.mem_union] at hB₁ hB₂
    rcases hB₁ with hB1k | hB1f <;> rcases hB₂ with hB2k | hB2f
    · dsimp only [outBin] at heq
      rwa [ite_eq_left hB1k, ite_eq_left hB2k] at heq
    · exfalso
      have hB2nk : B₂ ∉ keptBins := Finset.disjoint_right.mp hG_disj
        (Finset.mem_filter.mp hB2f).1
      dsimp only [outBin] at heq
      rw [ite_eq_left hB1k, ite_eq_right hB2nk] at heq
      have hB1P : B₁ ∈ P.parts := (Finset.mem_filter.mp (Finset.mem_filter.mp hB1k).1).1
      obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hB1P)
      have hy2 : y ∈ shiftBin B₂ := heq ▸ hy
      have hyfree := ((hfull_good B₂ hB2f).2.2 y hy2).1
      have hpy := hfree_part y hyfree
      rw [P.part_eq_of_mem hB1P hy] at hpy
      exact Finset.disjoint_left.mp hG_disj hB1k hpy
    · exfalso
      have hB1nk : B₁ ∉ keptBins := Finset.disjoint_right.mp hG_disj
        (Finset.mem_filter.mp hB1f).1
      dsimp only [outBin] at heq
      rw [ite_eq_right hB1nk, ite_eq_left hB2k] at heq
      have hB2P : B₂ ∈ P.parts := (Finset.mem_filter.mp (Finset.mem_filter.mp hB2k).1).1
      obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hB2P)
      have hy1 : y ∈ shiftBin B₁ := heq.symm ▸ hy
      have hyfree := ((hfull_good B₁ hB1f).2.2 y hy1).1
      have hpy := hfree_part y hyfree
      rw [P.part_eq_of_mem hB2P hy] at hpy
      exact Finset.disjoint_left.mp hG_disj hB2k hpy
    · have hB1nk : B₁ ∉ keptBins := Finset.disjoint_right.mp hG_disj
        (Finset.mem_filter.mp hB1f).1
      have hB2nk : B₂ ∉ keptBins := Finset.disjoint_right.mp hG_disj
        (Finset.mem_filter.mp hB2f).1
      dsimp only [outBin] at heq
      rw [ite_eq_right hB1nk, ite_eq_right hB2nk] at heq
      have hne : (shiftBin B₁).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (P'.ne_bot (hfull_good B₁ hB1f).1)
      obtain ⟨y, hy1⟩ := hne
      have hy2 : y ∈ shiftBin B₂ := heq ▸ hy1
      obtain ⟨_, x₁, hx1B, hrep1⟩ := (hfull_good B₁ hB1f).2.2 y hy1
      obtain ⟨_, x₂, hx2B, hrep2⟩ := (hfull_good B₂ hB2f).2.2 y hy2
      have hpre1 := (hrep_iff x₁ y).mpr hrep1
      have hpre2 := (hrep_iff x₂ y).mpr hrep2
      obtain rfl : x₁ = x₂ := Option.some.inj (hpre1.symm.trans hpre2)
      have hB1P : B₁ ∈ P.parts :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hB1f).1).1).1
      have hB2P : B₂ ∈ P.parts :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hB2f).1).1).1
      exact (P.part_eq_of_mem hB1P hx1B).symm.trans (P.part_eq_of_mem hB2P hx2B)
  have hcard_out : (keptBins ∪ fullFreeBins).card ≤ rewardI1 Δ k s' P' := by
    rw [rewardI1_eq_card_filter]
    exact Finset.card_le_card_of_injOn outBin hmaps hinj
  have hkf_disj : Disjoint keptBins fullFreeBins :=
    Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hG_disj
  rw [Finset.card_union_of_disjoint hkf_disj] at hcard_out
  let lostBins := freeBins \ fullFreeBins
  have hlost_sub : fullFreeBins ⊆ freeBins := Finset.filter_subset _ _
  have hlost_eq : fullFreeBins.card + lostBins.card = freeBins.card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hlost_sub]
  have hlost_exists : ∀ B ∈ lostBins, ∃ x ∈ B, replaceItem x = none := by
    intro B hB
    obtain ⟨hBfree, hBnot⟩ := Finset.mem_sdiff.mp hB
    rw [Finset.mem_filter, not_and] at hBnot
    have hnot := hBnot hBfree
    push Not at hnot
    obtain ⟨x, hxB, hnone⟩ := hnot
    exact ⟨x, hxB, Option.not_isSome_iff_eq_none.mp hnone⟩
  let lostRepSet := freeItems.filter fun x ↦ replaceItem x = none
  have hlost_le : lostBins.card ≤ lostRepSet.card := by
    by_cases hn : 0 < n
    · let pickLost : Finset (Fin n) → Fin n := fun B ↦
        if h : B ∈ lostBins then (hlost_exists B h).choose else ⟨0, hn⟩
      refine Finset.card_le_card_of_injOn pickLost ?_ ?_
      · intro B hB
        rw [Finset.mem_coe] at hB
        have hspec := (hlost_exists B hB).choose_spec
        have hpick : pickLost B = (hlost_exists B hB).choose := dite_eq_left hB
        have hxB : pickLost B ∈ B := hpick ▸ hspec.1
        have hnone : replaceItem (pickLost B) = none := hpick ▸ hspec.2
        have hBfree : B ∈ freeBins := (Finset.mem_sdiff.mp hB).1
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨B, hBfree, hxB⟩, hnone⟩)
      · intro B₁ hB₁ B₂ hB₂ heq
        rw [Finset.mem_coe] at hB₁ hB₂
        have hpick1 : pickLost B₁ = (hlost_exists B₁ hB₁).choose := dite_eq_left hB₁
        have hpick2 : pickLost B₂ = (hlost_exists B₂ hB₂).choose := dite_eq_left hB₂
        have hx1 : pickLost B₁ ∈ B₁ := hpick1 ▸ (hlost_exists B₁ hB₁).choose_spec.1
        have hx2 : pickLost B₁ ∈ B₂ := heq ▸ hpick2 ▸ (hlost_exists B₂ hB₂).choose_spec.1
        have hB1P : B₁ ∈ P.parts :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hB₁).1).1).1
        have hB2P : B₂ ∈ P.parts :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hB₂).1).1).1
        exact (P.part_eq_of_mem hB1P hx1).symm.trans (P.part_eq_of_mem hB2P hx2)
    · have hn0 : n = 0 := by omega
      subst hn0
      have hemp : lostBins = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun B hB ↦ by
        have hBP : B ∈ P.parts :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hB).1).1).1
        obtain ⟨x, _⟩ := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hBP)
        exact Fin.elim0 x
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  have hlostRep_sub : lostRepSet ⊆ Finset.univ.biUnion fun ψ ↦
      if K ≤ v ψ then
        (L_sub ψ).toFinset.filter (fun x ↦ shiftRightItem (L_sub ψ) (G_shift ψ) x = none)
      else ∅ := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨_, hxH, hxLast⟩ := mem_subproblemI1Set_mem_hugeClassFinset (hfree_sub hx.1)
    set ψ := hugeClassIdx k (s x)
    have hnone := hx.2
    dsimp only [replaceItem] at hnone
    change (if (classListI1 k s v ψ).length < K then if x ∈ freeItems then some x else none
      else shiftRightItem (L_sub ψ) (G_shift ψ) x) = none at hnone
    have hge : K ≤ v ψ := by
      rw [← hL_len ψ]
      by_contra hlt
      rw [not_le] at hlt
      rw [ite_eq_left hlt, ite_eq_left hx.1] at hnone
      cases hnone
    have hge_len : K ≤ (classListI1 k s v ψ).length := (hL_len ψ).symm ▸ hge
    rw [ite_eq_right (not_lt.mpr hge_len)] at hnone
    rw [Finset.mem_biUnion]
    refine ⟨ψ, Finset.mem_univ ψ, ?_⟩
    rw [ite_eq_left hge, Finset.mem_filter, List.mem_toFinset]
    exact ⟨(hLsub_mem ψ x).mpr ⟨hxLast, hx.1⟩, hnone⟩
  have hlostRep_bound : (lostRepSet.card : ℝ) ≤
      ∑ ψ : Fin (hugeClassCount k), if K ≤ v ψ then
        (groupSize (v ψ) K ⟨0, hK⟩ : ℝ) else 0 := by
    have h1 : lostRepSet.card ≤ ∑ ψ : Fin (hugeClassCount k),
        if K ≤ v ψ then groupSize (v ψ) K ⟨0, hK⟩ else 0 := by
      refine (Finset.card_le_card hlostRep_sub).trans (Finset.card_biUnion_le.trans ?_)
      refine Finset.sum_le_sum fun ψ _ ↦ ?_
      split_ifs with hge
      · simpa [G_shift, hL_len ψ] using card_filter_shiftRightItem_none_le (L_sub ψ) (G_shift ψ)
      · simp
    exact_mod_cast h1
  have hopt_bound : (1 / (k : ℝ)) / 4 * (∑ ψ : Fin (hugeClassCount k), (v ψ : ℝ)) ≤
      (rewardI1 Δ k s P : ℝ) := by
    have hhalf : ∑ ψ : Fin (hugeClassCount k), ((v ψ : ℝ) / 2) ≤
        ∑ ψ : Fin (hugeClassCount k), ∑ B ∈ G, ((B ∩ hugeClassFinset k s ψ).card : ℝ) := by
      refine Finset.sum_le_sum fun ψ _ ↦ ?_
      exact (hasCertHalfI1_iff Δ k s cert P).mp hP ψ
    have hswap : (∑ ψ : Fin (hugeClassCount k),
        ∑ B ∈ G, ((B ∩ hugeClassFinset k s ψ).card : ℝ)) =
        ∑ B ∈ G, ∑ ψ : Fin (hugeClassCount k), ((B ∩ hugeClassFinset k s ψ).card : ℝ) :=
      Finset.sum_comm
    have hsumB : ∑ B ∈ G, ∑ ψ : Fin (hugeClassCount k), ((B ∩ hugeClassFinset k s ψ).card : ℝ) ≤
        (G.card : ℝ) * (2 * k : ℝ) := by
      calc ∑ B ∈ G, ∑ ψ : Fin (hugeClassCount k), ((B ∩ hugeClassFinset k s ψ).card : ℝ)
          = ∑ B ∈ G, (B.card : ℝ) := by
            refine Finset.sum_congr rfl fun B hB ↦ ?_
            have hBP : B ∈ P.parts := (Finset.mem_filter.mp hB).1
            exact_mod_cast card_inter_hugeClassFinset_sum_eq (P.le hBP)
        _ ≤ ∑ _B ∈ G, (2 * k : ℝ) := by
            refine Finset.sum_le_sum fun B hB ↦ ?_
            have hBP : B ∈ P.parts := (Finset.mem_filter.mp hB).1
            have hBgood : IsGoodBinI1 Δ δ s B := (Finset.mem_filter.mp hB).2
            have hlt : B.card < 2 * k := card_huge_lt_two_mul (by omega : 1 ≤ k) hΔle
              (isGoodBinI1_iff.mp hBgood).2 fun j hj ↦
                isHuge_iff.mp (mem_subproblemI1Set_mem_hugeClassFinset (P.le hBP hj)).1
            exact_mod_cast hlt.le
        _ = (G.card : ℝ) * (2 * k : ℝ) := by simp
    have hsum_v : (1 / 2 : ℝ) * ∑ ψ : Fin (hugeClassCount k), (v ψ : ℝ) =
        ∑ ψ : Fin (hugeClassCount k), ((v ψ : ℝ) / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcomb : (1 / 2 : ℝ) * ∑ ψ : Fin (hugeClassCount k), (v ψ : ℝ) ≤
        (G.card : ℝ) * (2 * k : ℝ) := by
      calc (1 / 2 : ℝ) * ∑ ψ : Fin (hugeClassCount k), (v ψ : ℝ)
          = ∑ ψ : Fin (hugeClassCount k), ((v ψ : ℝ) / 2) := hsum_v
        _ ≤ ∑ ψ : Fin (hugeClassCount k), ∑ B ∈ G, ((B ∩ hugeClassFinset k s ψ).card : ℝ) := hhalf
        _ = ∑ B ∈ G, ∑ ψ : Fin (hugeClassCount k), ((B ∩ hugeClassFinset k s ψ).card : ℝ) := hswap
        _ ≤ (G.card : ℝ) * (2 * k : ℝ) := hsumB
    have hk_r : (0 : ℝ) < k := by exact_mod_cast hkpos
    rw [rewardI1_eq_card_filter]
    have hdiv : (1 / (2 * (k : ℝ))) * ((1 / 2 : ℝ) * ∑ ψ : Fin (hugeClassCount k), (v ψ : ℝ)) ≤
        (1 / (2 * (k : ℝ))) * ((G.card : ℝ) * (2 * k : ℝ)) :=
      mul_le_mul_of_nonneg_left hcomb (by positivity)
    have hL : (1 / (2 * (k : ℝ))) * ((1 / 2 : ℝ) * ∑ ψ : Fin (hugeClassCount k), (v ψ : ℝ)) =
        (1 / (k : ℝ)) / 4 * ∑ ψ : Fin (hugeClassCount k), (v ψ : ℝ) := by ring
    have hR : (1 / (2 * (k : ℝ))) * ((G.card : ℝ) * (2 * k : ℝ)) = (G.card : ℝ) := by
      rw [mul_left_comm, mul_comm (1 / (2 * (k : ℝ))) (2 * (k : ℝ)),
        mul_one_div_cancel (by positivity), mul_one]
    exact hL ▸ hR ▸ hdiv
  have heps_sum := sum_groupSize_zero_le_eps_mul he hkpos Finset.univ v
    (Nat.cast_nonneg (rewardI1 Δ k s P)) hopt_bound
  have hlost_eps : (lostBins.card : ℝ) ≤ ε * (rewardI1 Δ k s P : ℝ) :=
    (show (lostBins.card : ℝ) ≤ (lostRepSet.card : ℝ) by exact_mod_cast hlost_le).trans
      (hlostRep_bound.trans heps_sum)
  have hG_nat : keptBins.card + fullFreeBins.card + lostBins.card = G.card := by omega
  have hG_real : (keptBins.card : ℝ) + (fullFreeBins.card : ℝ) + (lostBins.card : ℝ) =
      (rewardI1 Δ k s P : ℝ) := by
    rw [rewardI1_eq_card_filter]
    exact_mod_cast hG_nat
  have hcard_out_r : (keptBins.card : ℝ) + (fullFreeBins.card : ℝ) ≤
      (rewardI1 Δ k s' P' : ℝ) := by
    exact_mod_cast hcard_out
  refine ⟨P', ?_⟩
  change (1 - ε) * (rewardI1 Δ k s P : ℝ) ≤ (rewardI1 Δ k s' P' : ℝ)
  calc (1 - ε) * (rewardI1 Δ k s P : ℝ)
      = (rewardI1 Δ k s P : ℝ) - ε * (rewardI1 Δ k s P : ℝ) := by ring
    _ ≤ (rewardI1 Δ k s P : ℝ) - (lostBins.card : ℝ) := sub_le_sub_left hlost_eps _
    _ = (keptBins.card : ℝ) + (fullFreeBins.card : ℝ) := by
        rw [← hG_real]; ring
    _ ≤ (rewardI1 Δ k s' P' : ℝ) := hcard_out_r

end Lemma3

end Papers.arxiv_2202_10904
