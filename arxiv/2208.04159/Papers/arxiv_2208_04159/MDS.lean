module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningning Wang, Guodong Li, Sihuang Hu, Min
   Ye, "Constructing MSR codes with subpacketization $2^{n/3}$ for $k+1$ helper nodes",
   arXiv:2208.04159 (v1), https://arxiv.org/abs/2208.04159, DOI:
   https://doi.org/10.1109/TIT.2023.3238759. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04159.BlockReduction

import Papers.arxiv_2208_04159.CaseOne

/-!
# Erasure Classification, Cases 2–7 Invertibility, and MDS Property for MSR Codes

This module completes the MDS property proof for the explicit $(n, k)$-MSR array code
construction of Wang–Li–Hu–Ye (`arXiv:2208.04159v1`), proving erasure pattern classification,
Cases 2–7 invertibility of the canonical block matrix `canonBlockMat`, and MDS theorems for
`msrCode`, `msrCodeN`, `msrShortenedCode`, and `hybridCode`.

## Main declarations

* **Erasure pattern classification (`Definition \ref{erasurepattern}`)**:
  `Papers.arxiv_2208_04159.erasureGroupSet`,
  `Papers.arxiv_2208_04159.erasureGroupSet_def`,
  `Papers.arxiv_2208_04159.mem_erasureGroupSet_iff`,
  `Papers.arxiv_2208_04159.IsErasurePatternType`,
  `Papers.arxiv_2208_04159.isErasurePatternType_def`,
  `Papers.arxiv_2208_04159.isErasurePatternType_iff`,
  `Papers.arxiv_2208_04159.erasureGroupSet_preimage_msrNodePerm`,
  `Papers.arxiv_2208_04159.isErasurePatternType_msrCanonicalSet`,
  `Papers.arxiv_2208_04159.ncard_eq_canonCountZ_of_isErasurePatternType`,
  `Papers.arxiv_2208_04159.exists_isErasurePatternType_groupPerm_canonical`.
* **MSB block formulas and Cases 2–7 invertibility (`Section \ref{MDS}`)**:
  `Papers.arxiv_2208_04159.msrBlockVec_succ_three_mul_last_msb`,
  `Papers.arxiv_2208_04159.msrBlockVec_succ_three_mul_add_one_last_msb`,
  `Papers.arxiv_2208_04159.msrBlockVec_succ_three_mul_add_two_last_msb`,
  `Papers.arxiv_2208_04159.canonBlockMat_case2_step`,
  `Papers.arxiv_2208_04159.canonBlockMat_case3_step`,
  `Papers.arxiv_2208_04159.canonBlockMat_case4_step`,
  `Papers.arxiv_2208_04159.canonBlockMat_case5_step`,
  `Papers.arxiv_2208_04159.canonBlockMat_case6_step`,
  `Papers.arxiv_2208_04159.canonBlockMat_case7_step`,
  `Papers.arxiv_2208_04159.canonBlockMat_mulVec_eq_zero`,
  `Papers.arxiv_2208_04159.det_canonBlockMat_ne_zero`.
* **General MDS theorems (`Section \ref{MDS}` & `Section \ref{repair}`)**:
  `Papers.arxiv_2208_04159.isMDSArrayCode_msrCode`,
  `Papers.arxiv_2208_04159.isMDSArrayCode_msrCodeN`,
  `Papers.arxiv_2208_04159.isMDSArrayCode_msrShortenedCode`,
  `Papers.arxiv_2208_04159.isMDSArrayCode_hybridCode`.

## Source correspondence

`main.tex`:
* `Definition \ref{erasurepattern}` (lines 738–770):
  `Papers.arxiv_2208_04159.erasureGroupSet`,
  `Papers.arxiv_2208_04159.IsErasurePatternType`,
  `Papers.arxiv_2208_04159.isErasurePatternType_msrCanonicalSet`,
  `Papers.arxiv_2208_04159.ncard_eq_canonCountZ_of_isErasurePatternType`,
  `Papers.arxiv_2208_04159.exists_isErasurePatternType_groupPerm_canonical`.
* `Section \ref{MDS}` Cases 2–7 (lines 1422–1764):
  `Papers.arxiv_2208_04159.canonBlockMat_case2_step` through
  `Papers.arxiv_2208_04159.canonBlockMat_case7_step`,
  `Papers.arxiv_2208_04159.canonBlockMat_mulVec_eq_zero`,
  `Papers.arxiv_2208_04159.det_canonBlockMat_ne_zero`,
  `Papers.arxiv_2208_04159.isMDSArrayCode_msrCode`,
  `Papers.arxiv_2208_04159.isMDSArrayCode_msrCodeN`,
  `Papers.arxiv_2208_04159.isMDSArrayCode_msrShortenedCode`.
* `Section \ref{repair}` hybrid MDS observation (lines 1845–1995):
  `Papers.arxiv_2208_04159.isMDSArrayCode_hybridCode`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04159

open scoped Matrix
open TauCeti

/-! ### Erasure pattern classification (`Definition \ref{erasurepattern}`) -/

section ErasurePatternClassification

/-- The group subset `\mathcal{G}_{t+1}(\mathcal{F})` (`t : Fin 7`) of `Fin w` classifying
groups `i` according to which of the three nodes `3*i, 3*i+1, 3*i+2` lie in `Fset`. -/
def erasureGroupSet {w : ℕ} (Fset : Set (Fin (3 * w))) (t : Fin 7) : Set (Fin w) :=
  { i : Fin w |
    let p0 : Fin (3 * w) := ⟨3 * i.1, by omega⟩
    let p1 : Fin (3 * w) := ⟨3 * i.1 + 1, by omega⟩
    let p2 : Fin (3 * w) := ⟨3 * i.1 + 2, by omega⟩
    (t = 0 ∧ p0 ∈ Fset ∧ p1 ∈ Fset ∧ p2 ∈ Fset) ∨
    (t = 1 ∧ p0 ∈ Fset ∧ p1 ∈ Fset ∧ p2 ∉ Fset) ∨
    (t = 2 ∧ p0 ∈ Fset ∧ p1 ∉ Fset ∧ p2 ∈ Fset) ∨
    (t = 3 ∧ p0 ∉ Fset ∧ p1 ∈ Fset ∧ p2 ∈ Fset) ∨
    (t = 4 ∧ p0 ∈ Fset ∧ p1 ∉ Fset ∧ p2 ∉ Fset) ∨
    (t = 5 ∧ p0 ∉ Fset ∧ p1 ∈ Fset ∧ p2 ∉ Fset) ∨
    (t = 6 ∧ p0 ∉ Fset ∧ p1 ∉ Fset ∧ p2 ∈ Fset) }

/-- Unfolding identity for `erasureGroupSet`. -/
theorem erasureGroupSet_def {w : ℕ} (Fset : Set (Fin (3 * w))) (t : Fin 7) :
    erasureGroupSet Fset t =
      { i : Fin w |
        let p0 : Fin (3 * w) := ⟨3 * i.1, by omega⟩
        let p1 : Fin (3 * w) := ⟨3 * i.1 + 1, by omega⟩
        let p2 : Fin (3 * w) := ⟨3 * i.1 + 2, by omega⟩
        (t = 0 ∧ p0 ∈ Fset ∧ p1 ∈ Fset ∧ p2 ∈ Fset) ∨
        (t = 1 ∧ p0 ∈ Fset ∧ p1 ∈ Fset ∧ p2 ∉ Fset) ∨
        (t = 2 ∧ p0 ∈ Fset ∧ p1 ∉ Fset ∧ p2 ∈ Fset) ∨
        (t = 3 ∧ p0 ∉ Fset ∧ p1 ∈ Fset ∧ p2 ∈ Fset) ∨
        (t = 4 ∧ p0 ∈ Fset ∧ p1 ∉ Fset ∧ p2 ∉ Fset) ∨
        (t = 5 ∧ p0 ∉ Fset ∧ p1 ∈ Fset ∧ p2 ∉ Fset) ∨
        (t = 6 ∧ p0 ∉ Fset ∧ p1 ∉ Fset ∧ p2 ∈ Fset) } := rfl

/-- Membership characterization for `erasureGroupSet`. -/
@[simp, grind =]
theorem mem_erasureGroupSet_iff {w : ℕ} (Fset : Set (Fin (3 * w))) (t : Fin 7) (i : Fin w) :
    i ∈ erasureGroupSet Fset t ↔
      let p0 : Fin (3 * w) := ⟨3 * i.1, by omega⟩
      let p1 : Fin (3 * w) := ⟨3 * i.1 + 1, by omega⟩
      let p2 : Fin (3 * w) := ⟨3 * i.1 + 2, by omega⟩
      (t = 0 ∧ p0 ∈ Fset ∧ p1 ∈ Fset ∧ p2 ∈ Fset) ∨
      (t = 1 ∧ p0 ∈ Fset ∧ p1 ∈ Fset ∧ p2 ∉ Fset) ∨
      (t = 2 ∧ p0 ∈ Fset ∧ p1 ∉ Fset ∧ p2 ∈ Fset) ∨
      (t = 3 ∧ p0 ∉ Fset ∧ p1 ∈ Fset ∧ p2 ∈ Fset) ∨
      (t = 4 ∧ p0 ∈ Fset ∧ p1 ∉ Fset ∧ p2 ∉ Fset) ∨
      (t = 5 ∧ p0 ∉ Fset ∧ p1 ∈ Fset ∧ p2 ∉ Fset) ∨
      (t = 6 ∧ p0 ∉ Fset ∧ p1 ∉ Fset ∧ p2 ∈ Fset) := Iff.rfl

/-- An erasure set `Fset : Set (Fin (3 * w))` has pattern type `z : Fin 7 → ℕ` when
`|(erasureGroupSet Fset t)| = z t` for every `t : Fin 7`. -/
def IsErasurePatternType {w : ℕ} (Fset : Set (Fin (3 * w))) (z : Fin 7 → ℕ) : Prop :=
  ∀ t : Fin 7, (erasureGroupSet Fset t).ncard = z t

/-- Unfolding identity for `IsErasurePatternType`. -/
theorem isErasurePatternType_def {w : ℕ} (Fset : Set (Fin (3 * w))) (z : Fin 7 → ℕ) :
    IsErasurePatternType Fset z ↔ ∀ t : Fin 7, (erasureGroupSet Fset t).ncard = z t := Iff.rfl

/-- Equivalence characterization for `IsErasurePatternType`. -/
@[simp, grind =]
theorem isErasurePatternType_iff {w : ℕ} (Fset : Set (Fin (3 * w))) (z : Fin 7 → ℕ) :
    IsErasurePatternType Fset z ↔ ∀ t : Fin 7, (erasureGroupSet Fset t).ncard = z t := Iff.rfl

/-- Pulling back `Fset` along `msrNodePerm σ` pulls back `erasureGroupSet Fset t` along `σ`. -/
theorem erasureGroupSet_preimage_msrNodePerm {w : ℕ} (σ : Equiv.Perm (Fin w))
    (Fset : Set (Fin (3 * w))) (t : Fin 7) :
    erasureGroupSet ((msrNodePerm σ) ⁻¹' Fset) t = σ ⁻¹' erasureGroupSet Fset t := by
  ext i
  have h0 : msrNodePerm σ ⟨3 * i.1, by omega⟩ = ⟨3 * (σ i).1, by omega⟩ := by
    simpa using msrNodePerm_three_mul_add σ i (m := 0) (by decide)
  have h1 := msrNodePerm_three_mul_add σ i (m := 1) (by decide)
  have h2 := msrNodePerm_three_mul_add σ i (m := 2) (by decide)
  simp only [Set.mem_preimage, mem_erasureGroupSet_iff, h0, h1, h2]

private lemma ncard_fin_Ico {w a b : ℕ} (hb : b ≤ w) :
    ({i : Fin w | a ≤ i.1 ∧ i.1 < b} : Set (Fin w)).ncard = b - a := by
  classical
  let S : Finset (Fin w) := Finset.univ.filter fun i : Fin w ↦ a ≤ i.1 ∧ i.1 < b
  have hcoe : (S : Set (Fin w)) = {i : Fin w | a ≤ i.1 ∧ i.1 < b} := by ext i; simp [S]
  rw [← hcoe, Set.ncard_coe_finset]
  exact (Finset.card_bij (fun i _ ↦ i.1)
    (fun i hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩, rfl⟩).trans
    (Nat.card_Ico a b)

private def canonLo (z : Fin 7 → ℕ) : Fin 7 → ℕ :=
  ![0, z 0, z 0 + z 1, z 0 + z 1 + z 2, z 0 + z 1 + z 2 + z 3,
    z 0 + z 1 + z 2 + z 3 + z 4, z 0 + z 1 + z 2 + z 3 + z 4 + z 5]

private def canonHi (z : Fin 7 → ℕ) : Fin 7 → ℕ :=
  ![z 0, z 0 + z 1, z 0 + z 1 + z 2, z 0 + z 1 + z 2 + z 3,
    z 0 + z 1 + z 2 + z 3 + z 4, z 0 + z 1 + z 2 + z 3 + z 4 + z 5, canonSumZ z]

private lemma erasureGroupSet_msrCanonicalSet_eq {w : ℕ} (z : Fin 7 → ℕ) (t : Fin 7) :
    erasureGroupSet (msrCanonicalSet (w := w) z) t =
      {i : Fin w | canonLo z t ≤ i.1 ∧ i.1 < canonHi z t} := by
  ext i; rw [mem_erasureGroupSet_iff]; dsimp only
  have hd0 : (3 * i.1) / 3 = i.1 := by omega
  have hm0 : (3 * i.1) % 3 = 0 := by omega
  have hd1 : (3 * i.1 + 1) / 3 = i.1 := by omega
  have hm1 : (3 * i.1 + 1) % 3 = 1 := by omega
  have hd2 : (3 * i.1 + 2) / 3 = i.1 := by omega
  have hm2 : (3 * i.1 + 2) % 3 = 2 := by omega
  simp only [mem_msrCanonicalSet_iff, hd0, hm0, hd1, hm1, hd2, hm2, Set.mem_ofPred_eq]
  fin_cases t <;> simp [canonLo, canonHi, canonSumZ_def] <;> omega

/-- When `canonSumZ z ≤ w`, the canonical erasure pattern `msrCanonicalSet z` has type `z`. -/
theorem isErasurePatternType_msrCanonicalSet {w : ℕ} {z : Fin 7 → ℕ} (hz : canonSumZ z ≤ w) :
    IsErasurePatternType (msrCanonicalSet (w := w) z) z := by
  intro t; rw [canonSumZ_def] at hz; rw [erasureGroupSet_msrCanonicalSet_eq, ncard_fin_Ico]
  · fin_cases t <;> simp [canonLo, canonHi, canonSumZ_def]
  · fin_cases t <;> simp [canonHi, canonSumZ_def] <;> omega

/-- Any erasure set `Fset : Set (Fin (3 * w))` can be mapped by a group permutation
`σ : Equiv.Perm (Fin w)` to `msrCanonicalSet z` where `Fset` has erasure pattern type `z`,
`canonSumZ z ≤ w`, and `canonCountZ z = Fset.ncard`. -/
theorem exists_isErasurePatternType_groupPerm_canonical {w : ℕ} (Fset : Set (Fin (3 * w))) :
    ∃ (σ : Equiv.Perm (Fin w)) (z : Fin 7 → ℕ),
      canonSumZ z ≤ w ∧ canonCountZ z = Fset.ncard ∧
      IsErasurePatternType Fset z ∧ (msrNodePerm σ) ⁻¹' Fset = msrCanonicalSet z := by
  obtain ⟨σ, z, hz, hcard, hpre⟩ := exists_groupPerm_swap_canonical Fset
  have hz' : canonSumZ z ≤ w := by simpa [canonSumZ_def] using hz
  have hcan := isErasurePatternType_msrCanonicalSet (w := w) hz'
  refine ⟨σ, z, hz', by simpa [canonCountZ_def] using hcard, fun t ↦ ?_, hpre⟩
  rw [← hcan t, ← hpre, erasureGroupSet_preimage_msrNodePerm, ← Equiv.image_symm_eq_preimage,
    Set.ncard_image_of_injective _ σ.symm.injective]

/-- If `Fset` has erasure pattern type `z`, then `Fset.ncard = canonCountZ z`. -/
theorem ncard_eq_canonCountZ_of_isErasurePatternType {w : ℕ} {Fset : Set (Fin (3 * w))}
    {z : Fin 7 → ℕ} (hF : IsErasurePatternType Fset z) :
    Fset.ncard = canonCountZ z := by
  obtain ⟨_, z', _, hcard, hF', _⟩ := exists_isErasurePatternType_groupPerm_canonical Fset
  have hz : z' = z := funext fun t ↦ (hF' t).symm.trans (hF t)
  rw [← hcard, hz]

end ErasurePatternClassification

/-! ### MSB block formulas and Cases 2–7 invertibility (`Section \ref{MDS}`) -/

section CasesTwoThroughSeven

private lemma msrBitAt_msbSplit_last (v : ℕ) (a' : Fin (2 ^ v)) (b : Bool) :
    msrBitAt (v + 1) ((msrMsbSplitEquiv v).symm (a', b)) (Fin.last v) = b := by
  rw [msrMsbSplitEquiv_symm_eq, msrBitAt_msrInsertBitAt_self]

private lemma msrMsbSplit_partner_last_iff {v : ℕ} (x y : Bool) (a' b' : Fin (2 ^ v)) :
    (∀ j ≠ Fin.last v,
      msrBitAt (v + 1) ((msrMsbSplitEquiv v).symm (a', x)) j =
        msrBitAt (v + 1) ((msrMsbSplitEquiv v).symm (b', y)) j) ↔ a' = b' := by
  constructor
  · intro h; apply msrBitAt_ext; intro j
    have hs := h ((Fin.last v).succAbove j) (Fin.succAbove_ne (Fin.last v) j)
    simpa only [msrMsbSplitEquiv_symm_eq, msrBitAt_msrInsertBitAt_succAbove] using hs
  · rintro rfl j hj; obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp only [msrMsbSplitEquiv_symm_eq, msrBitAt_msrInsertBitAt_succAbove]

/-- MSB evaluation of `msrBlockVec (v + 1) r lam` at the first node `3 * v` of the last group. -/
theorem msrBlockVec_succ_three_mul_last_msb {F : Type*} [CommRing F] (v r : ℕ)
    (lam : Fin (6 * (v + 1)) → F) (b₁ b₂ : Bool) (a' b' : Fin (2 ^ v)) :
    msrBlockVec (v + 1) r lam ⟨3 * v, by omega⟩ ((msrMsbSplitEquiv v).symm (a', b₁))
        ((msrMsbSplitEquiv v).symm (b', b₂)) =
      if a' = b' then match b₁, b₂ with
        | false, false => vandermondeCol r (lam ⟨6 * v, by omega⟩)
        | false, true =>
            vandermondeCol r (lam ⟨6 * v, by omega⟩) - vandermondeCol r (lam ⟨6 * v + 1, by omega⟩)
        | true, false => 0
        | true, true => vandermondeCol r (lam ⟨6 * v + 1, by omega⟩)
      else 0 := by
  have h3v : (⟨3 * v, by omega⟩ : Fin (3 * (v + 1))) = ⟨3 * (Fin.last v).1, by omega⟩ := rfl
  have heq : ((msrMsbSplitEquiv v).symm (a', b₁) = (msrMsbSplitEquiv v).symm (b', b₂)) ↔
      (a' = b' ∧ b₁ = b₂) := by rw [(msrMsbSplitEquiv v).symm.injective.eq_iff, Prod.ext_iff]
  rw [h3v, msrBlockVec_three_mul]
  simp_rw [heq, Fin.val_last, msrBitAt_msbSplit_last, msrMsbSplit_partner_last_iff]
  cases b₁ <;> cases b₂ <;> by_cases hab : a' = b' <;> simp [hab]

/-- MSB evaluation of `msrBlockVec (v + 1) r lam` at the second node `3 * v + 1` of the last
group. -/
theorem msrBlockVec_succ_three_mul_add_one_last_msb {F : Type*} [CommRing F] (v r : ℕ)
    (lam : Fin (6 * (v + 1)) → F) (b₁ b₂ : Bool) (a' b' : Fin (2 ^ v)) :
    msrBlockVec (v + 1) r lam ⟨3 * v + 1, by omega⟩ ((msrMsbSplitEquiv v).symm (a', b₁))
        ((msrMsbSplitEquiv v).symm (b', b₂)) =
      if a' = b' then match b₁, b₂ with
        | false, false => vandermondeCol r (lam ⟨6 * v + 2, by omega⟩)
        | false, true => 0
        | true, false =>
            vandermondeCol r (lam ⟨6 * v + 3, by omega⟩) -
              vandermondeCol r (lam ⟨6 * v + 2, by omega⟩)
        | true, true => vandermondeCol r (lam ⟨6 * v + 3, by omega⟩)
      else 0 := by
  have h3v : (⟨3 * v + 1, by omega⟩ : Fin (3 * (v + 1))) =
      ⟨3 * (Fin.last v).1 + 1, by omega⟩ := rfl
  have heq : ((msrMsbSplitEquiv v).symm (a', b₁) = (msrMsbSplitEquiv v).symm (b', b₂)) ↔
      (a' = b' ∧ b₁ = b₂) := by rw [(msrMsbSplitEquiv v).symm.injective.eq_iff, Prod.ext_iff]
  rw [h3v, msrBlockVec_three_mul_add_one]
  simp_rw [heq, Fin.val_last, msrBitAt_msbSplit_last, msrMsbSplit_partner_last_iff]
  cases b₁ <;> cases b₂ <;> by_cases hab : a' = b' <;> simp [hab]

/-- MSB evaluation of `msrBlockVec (v + 1) r lam` at the third node `3 * v + 2` of the last
group. -/
theorem msrBlockVec_succ_three_mul_add_two_last_msb {F : Type*} [CommRing F] (v r : ℕ)
    (lam : Fin (6 * (v + 1)) → F) (b₁ b₂ : Bool) (a' b' : Fin (2 ^ v)) :
    msrBlockVec (v + 1) r lam ⟨3 * v + 2, by omega⟩ ((msrMsbSplitEquiv v).symm (a', b₁))
        ((msrMsbSplitEquiv v).symm (b', b₂)) =
      if a' = b' ∧ b₁ = b₂ then
        vandermondeCol r (if b₁ then lam ⟨6 * v + 5, by omega⟩ else lam ⟨6 * v + 4, by omega⟩)
      else 0 := by
  have h3v : (⟨3 * v + 2, by omega⟩ : Fin (3 * (v + 1))) =
      ⟨3 * (Fin.last v).1 + 2, by omega⟩ := rfl
  have heq : ((msrMsbSplitEquiv v).symm (a', b₁) = (msrMsbSplitEquiv v).symm (b', b₂)) ↔
      (a' = b' ∧ b₁ = b₂) := by rw [(msrMsbSplitEquiv v).symm.injective.eq_iff, Prod.ext_iff]
  rw [h3v, msrBlockVec_three_mul_add_two]
  simp_rw [heq, Fin.val_last, msrBitAt_msbSplit_last]
  cases b₁ <;> cases b₂ <;> by_cases hab : a' = b' <;> simp [hab]

private lemma msrBlockVec_cast_r {F : Type*} [CommRing F] {v w r₁ r₂ : ℕ}
    (hv : v = w) (hr : r₁ = r₂) (lam : Fin (6 * v) → F) (p : Fin (3 * v))
    (a b : Fin (2 ^ v)) (l : Fin r₁) :
    msrBlockVec v r₁ lam p a b l =
      msrBlockVec w r₂ (fun j ↦ lam ⟨j.1, by rw [hv]; exact j.2⟩)
        (finCongr (congrArg (3 * ·) hv) p) (finCongr (congrArg (2 ^ ·) hv) a)
        (finCongr (congrArg (2 ^ ·) hv) b) (finCongr hr l) := by subst hv; subst hr; rfl

private lemma msrActivePoints_last_group {F : Type*} {v : ℕ} {lam : Fin (6 * (v + 1)) → F}
    (hlam : Function.Injective lam) (p : Fin (3 * v)) {g : Fin (6 * (v + 1))} (hg : 6 * v ≤ g.1) :
    msrActivePoints v (fun j : Fin (6 * v) ↦ lam ⟨j.1, by omega⟩) p (lam g) :=
  msrActivePoints_of_forall_ne p fun j ↦ hlam.ne (Fin.ne_of_val_ne (by have := j.2; dsimp; omega))

private lemma msrBlockVec_last_diag_eq {F : Type*} [CommRing F] (v r : ℕ)
    (lam : Fin (6 * (v + 1)) → F) {m : ℕ} (hm : m < 3) (b₁ : Bool) (a' b' : Fin (2 ^ v)) :
    msrBlockVec (v + 1) r lam ⟨3 * v + m, by omega⟩ ((msrMsbSplitEquiv v).symm (a', b₁))
        ((msrMsbSplitEquiv v).symm (b', b₁)) =
      if a' = b' then vandermondeCol r (lam ⟨6 * v + 2 * m + b₁.toNat, by
        cases b₁ <;> simp <;> omega⟩) else 0 := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
  · simp only [add_zero]; rw [msrBlockVec_succ_three_mul_last_msb]; cases b₁ <;> simp
  · rw [msrBlockVec_succ_three_mul_add_one_last_msb]; cases b₁ <;> simp
  · rw [msrBlockVec_succ_three_mul_add_two_last_msb]; cases b₁ <;> by_cases hab : a' = b' <;>
      simp [hab]

private lemma msrBlockVec_last_off_eq_zero {F : Type*} [CommRing F] (v r : ℕ)
    (lam : Fin (6 * (v + 1)) → F) {m : ℕ} (b₁ : Bool)
    (hoff : (m = 0 ∧ b₁ = true) ∨ (m = 1 ∧ b₁ = false) ∨ m = 2)
    (hm : m < 3) (a' b' : Fin (2 ^ v)) :
    msrBlockVec (v + 1) r lam ⟨3 * v + m, by omega⟩ ((msrMsbSplitEquiv v).symm (a', b₁))
        ((msrMsbSplitEquiv v).symm (b', !b₁)) = 0 := by
  rcases hoff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
  · simp only [add_zero, Bool.not_true]; rw [msrBlockVec_succ_three_mul_last_msb]; simp
  · simp only [Bool.not_false]; rw [msrBlockVec_succ_three_mul_add_one_last_msb]; simp
  · rw [msrBlockVec_succ_three_mul_add_two_last_msb]; cases b₁ <;> simp

private lemma msrBlockVec_row_split {F : Type*} [CommRing F] {z : Fin 7 → ℕ} {v r' d : ℕ}
    (hsum : canonSumZ z = v + 1) (hcnt : canonCountZ z = r' + d)
    (lam : Fin (6 * canonSumZ z) → F) (y : Fin (canonCountZ z) × Fin (2 ^ canonSumZ z) → F)
    (p : Fin (canonCountZ z)) (a' : Fin (2 ^ v)) (b₁ : Bool) (l : Fin (r' + d)) :
    let eCnt := finCongr hcnt; let ePow := finCongr (congrArg (2 ^ ·) hsum)
    let lam0 : Fin (6 * (v + 1)) → F := fun j ↦ lam ⟨j.1, by rw [hsum]; exact j.2⟩
    (∑ b : Fin (2 ^ canonSumZ z), canonBlockMat z (canonCountZ z) lam
        (ePow.symm ((msrMsbSplitEquiv v).symm (a', b₁)), eCnt.symm l) (p, b) * y (p, b)) =
      ∑ b₂ : Bool, ∑ b' : Fin (2 ^ v),
        msrBlockVec (v + 1) (r' + d) lam0 (finCongr (congrArg (3 * ·) hsum) (canonNodeEmb z p))
          ((msrMsbSplitEquiv v).symm (a', b₁)) ((msrMsbSplitEquiv v).symm (b', b₂)) l *
        y (p, ePow.symm ((msrMsbSplitEquiv v).symm (b', b₂))) := by
  intro eCnt ePow lam0
  rw [← ePow.symm.sum_comp, ← (msrMsbSplitEquiv v).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  simp only [canonBlockMat_apply]
  have hcast := msrBlockVec_cast_r hsum hcnt lam (canonNodeEmb z p)
    (ePow.symm ((msrMsbSplitEquiv v).symm (a', b₁)))
    (ePow.symm ((msrMsbSplitEquiv v).symm (b', b₂))) (eCnt.symm l)
  simpa [ePow, eCnt] using
    congrArg (· * y (p, ePow.symm ((msrMsbSplitEquiv v).symm (b', b₂)))) hcast

private lemma canonBlockMat_row_eq_sum_msb {F : Type*} [CommRing F] {z : Fin 7 → ℕ} {v r' d : ℕ}
    (hsum : canonSumZ z = v + 1) (hcnt : canonCountZ z = r' + d)
    (lam : Fin (6 * canonSumZ z) → F) (y : Fin (canonCountZ z) × Fin (2 ^ canonSumZ z) → F)
    (a' : Fin (2 ^ v)) (b₁ : Bool) (l : Fin (r' + d)) :
    let eCnt := finCongr hcnt; let ePow := finCongr (congrArg (2 ^ ·) hsum)
    let lam0 : Fin (6 * (v + 1)) → F := fun j ↦ lam ⟨j.1, by rw [hsum]; exact j.2⟩
    (canonBlockMat z (canonCountZ z) lam *ᵥ y)
        (ePow.symm ((msrMsbSplitEquiv v).symm (a', b₁)), eCnt.symm l) =
      (∑ t : Fin r', ∑ b₂ : Bool, ∑ b' : Fin (2 ^ v),
        msrBlockVec (v + 1) (r' + d) lam0
          (finCongr (congrArg (3 * ·) hsum) (canonNodeEmb z (eCnt.symm (Fin.castAdd d t))))
          ((msrMsbSplitEquiv v).symm (a', b₁)) ((msrMsbSplitEquiv v).symm (b', b₂)) l *
        y (eCnt.symm (Fin.castAdd d t), ePow.symm ((msrMsbSplitEquiv v).symm (b', b₂)))) +
      ∑ j : Fin d, ∑ b₂ : Bool, ∑ b' : Fin (2 ^ v),
        msrBlockVec (v + 1) (r' + d) lam0
          (finCongr (congrArg (3 * ·) hsum) (canonNodeEmb z (eCnt.symm (Fin.natAdd r' j))))
          ((msrMsbSplitEquiv v).symm (a', b₁)) ((msrMsbSplitEquiv v).symm (b', b₂)) l *
        y (eCnt.symm (Fin.natAdd r' j), ePow.symm ((msrMsbSplitEquiv v).symm (b', b₂))) := by
  intro eCnt ePow lam0
  rw [Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type, ← eCnt.symm.sum_comp,
    Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun idx _ ↦
    msrBlockVec_row_split hsum hcnt lam y _ a' b₁ l

private lemma peel_slice_eq_zero {F : Type*} [CommRing F]
    {z' z : Fin 7 → ℕ} {d : ℕ} (hsum : canonSumZ z = canonSumZ z' + 1)
    (hcnt : canonCountZ z = canonCountZ z' + d)
    (hpref : ∀ t : Fin (canonCountZ z'),
      (canonNodeEmb z ((finCongr hcnt).symm (Fin.castAdd d t))).1 = (canonNodeEmb z' t).1)
    (m : Fin d → ℕ) (hm : ∀ j : Fin d, m j < 3)
    (htail : ∀ j : Fin d,
      (canonNodeEmb z ((finCongr hcnt).symm (Fin.natAdd (canonCountZ z') j))).1 =
        3 * canonSumZ z' + m j)
    {lam : Fin (6 * canonSumZ z) → F}
    {y : Fin (canonCountZ z) × Fin (2 ^ canonSumZ z) → F}
    (hy : canonBlockMat z (canonCountZ z) lam *ᵥ y = 0) (b₁ : Bool)
    (htri : ∀ j : Fin d,
      (∀ b' : Fin (2 ^ canonSumZ z'),
        y ((finCongr hcnt).symm (Fin.natAdd (canonCountZ z') j),
          (finCongr (congrArg (2 ^ ·) hsum)).symm ((msrMsbSplitEquiv (canonSumZ z')).symm
            (b', !b₁))) = 0) ∨
      ((m j = 0 ∧ b₁ = true) ∨ (m j = 1 ∧ b₁ = false) ∨ m j = 2))
    (hhyb : ∀ w : (Fin (canonCountZ z') ⊕ Fin d) × Fin (2 ^ canonSumZ z') → F,
      hybridSubmatrix (canonSumZ z') (canonCountZ z' + d) (canonCountZ z') d
        (fun j ↦ lam ⟨j.1, by rw [hsum]; omega⟩) (canonNodeEmb z')
        (fun j ↦ lam ⟨6 * canonSumZ z' + 2 * m j + b₁.toNat, by
          have := hm j; cases b₁ <;> rw [hsum] <;> simp <;> omega⟩)
        (fun _ ↦ 1) *ᵥ w = 0 → w = 0) :
    (∀ (t : Fin (canonCountZ z')) (b' : Fin (2 ^ canonSumZ z')),
      y ((finCongr hcnt).symm (Fin.castAdd d t),
        (finCongr (congrArg (2 ^ ·) hsum)).symm ((msrMsbSplitEquiv (canonSumZ z')).symm
          (b', b₁))) = 0) ∧
    (∀ (j : Fin d) (b' : Fin (2 ^ canonSumZ z')),
      y ((finCongr hcnt).symm (Fin.natAdd (canonCountZ z') j),
        (finCongr (congrArg (2 ^ ·) hsum)).symm ((msrMsbSplitEquiv (canonSumZ z')).symm
          (b', b₁))) = 0) := by
  let v := canonSumZ z'; let r' := canonCountZ z'
  let eCnt := finCongr hcnt; let ePow := finCongr (congrArg (2 ^ ·) hsum)
  let lam0 : Fin (6 * (v + 1)) → F := fun j ↦ lam ⟨j.1, by rw [hsum]; exact j.2⟩
  let lam' : Fin (6 * v) → F := fun j ↦ lam ⟨j.1, by rw [hsum]; omega⟩
  let μ : Fin d → F := fun j ↦ lam ⟨6 * v + 2 * m j + b₁.toNat, by
    have := hm j; cases b₁ <;> rw [hsum] <;> simp <;> omega⟩
  let ySlice : (Fin r' ⊕ Fin d) × Fin (2 ^ v) → F := fun (q, b') ↦ match q with
    | Sum.inl t => y (eCnt.symm (Fin.castAdd d t), ePow.symm ((msrMsbSplitEquiv v).symm (b', b₁)))
    | Sum.inr j => y (eCnt.symm (Fin.natAdd r' j), ePow.symm ((msrMsbSplitEquiv v).symm (b', b₁)))
  have hySlice : hybridSubmatrix v (r' + d) r' d lam' (canonNodeEmb z') μ (fun _ ↦ 1) *ᵥ
      ySlice = 0 := by
    ext ⟨a', l⟩
    have hrow := congrFun hy (ePow.symm ((msrMsbSplitEquiv v).symm (a', b₁)), eCnt.symm l)
    rw [canonBlockMat_row_eq_sum_msb hsum hcnt] at hrow; simp only [Pi.zero_apply] at hrow ⊢
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
      Finset.sum_comm (f := fun _ b' ↦ _), Finset.sum_comm (f := fun _ b' ↦ _), ← hrow]
    congr 1
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hu : finCongr (congrArg (3 * ·) hsum) (canonNodeEmb z (eCnt.symm (Fin.castAdd d t))) =
          ⟨(canonNodeEmb z' t).1, by omega⟩ := Fin.ext (hpref t)
      have hdiag : ∀ b₂ b', msrBlockVec (v + 1) (r' + d) lam0 ⟨(canonNodeEmb z' t).1, by omega⟩
          ((msrMsbSplitEquiv v).symm (a', b₁)) ((msrMsbSplitEquiv v).symm (b', b₂)) l =
          if b₁ = b₂ then msrBlockVec v (r' + d) lam' (canonNodeEmb z' t) a' b' l else 0 :=
        fun b₂ b' ↦ by
          have hd := congrFun (msrBlockVec_succ_msrMsbSplitEquiv v (r' + d) lam0
            (canonNodeEmb z' t) b₁ b₂ a' b') l
          rw [hd]; split_ifs <;> rfl
      rw [hu, Fintype.sum_eq_single b₁ fun b₂ hbb ↦ Finset.sum_eq_zero fun b' _ ↦ by
        rw [hdiag b₂ b', ite_eq_right hbb.symm, zero_mul]]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_; rw [hdiag b₁ b', ite_eq_left rfl]; rfl
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; have hmj := hm j
      have hp : finCongr (congrArg (3 * ·) hsum) (canonNodeEmb z (eCnt.symm (Fin.natAdd r' j))) =
          ⟨3 * v + m j, by omega⟩ := Fin.ext (htail j)
      rw [hp, Fintype.sum_eq_add b₁ (!b₁) (by cases b₁ <;> decide)
        (fun b₂ hb ↦ by cases b₁ <;> cases b₂ <;> simp at hb)]
      have hdiag : (∑ b' : Fin (2 ^ v), msrBlockVec (v + 1) (r' + d) lam0 ⟨3 * v + m j, by omega⟩
            ((msrMsbSplitEquiv v).symm (a', b₁)) ((msrMsbSplitEquiv v).symm (b', b₁)) l *
          y (eCnt.symm (Fin.natAdd r' j), ePow.symm ((msrMsbSplitEquiv v).symm (b', b₁)))) =
          ∑ b' : Fin (2 ^ v), hybridSubmatrix v (r' + d) r' d lam' (canonNodeEmb z') μ
            (fun _ ↦ 1) (a', l) (Sum.inr j, b') * ySlice (Sum.inr j, b') := by
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [congrFun (msrBlockVec_last_diag_eq v (r' + d) lam0 hmj b₁ a' b') l]
        by_cases hab : a' = b' <;> simp [hab, μ, lam0, ySlice]
      have hoff : (∑ b' : Fin (2 ^ v), msrBlockVec (v + 1) (r' + d) lam0 ⟨3 * v + m j, by omega⟩
            ((msrMsbSplitEquiv v).symm (a', b₁)) ((msrMsbSplitEquiv v).symm (b', !b₁)) l *
          y (eCnt.symm (Fin.natAdd r' j), ePow.symm ((msrMsbSplitEquiv v).symm (b', !b₁)))) =
          0 := Finset.sum_eq_zero fun b' _ ↦ by
        rcases htri j with hzero | hzero
        · rw [hzero b', mul_zero]
        · rw [congrFun (msrBlockVec_last_off_eq_zero v (r' + d) lam0 b₁ hzero hmj a' b') l,
            Pi.zero_apply, zero_mul]
      rw [hdiag, hoff, add_zero]
  have hy0 := hhyb ySlice hySlice
  exact ⟨fun t b' ↦ congrFun hy0 (Sum.inl t, b'), fun j b' ↦ congrFun hy0 (Sum.inr j, b')⟩

private lemma eq_zero_of_slices {d v r' : ℕ} {z : Fin 7 → ℕ} {F : Type*} [Zero F]
    (hsum : canonSumZ z = v + 1) (hcnt : canonCountZ z = r' + d)
    {y : Fin (canonCountZ z) × Fin (2 ^ canonSumZ z) → F}
    (h0 : ∀ (b₁ : Bool) (t : Fin r') (b' : Fin (2 ^ v)),
      y ((finCongr hcnt).symm (Fin.castAdd d t),
        (finCongr (congrArg (2 ^ ·) hsum)).symm ((msrMsbSplitEquiv v).symm (b', b₁))) = 0)
    (h1 : ∀ (b₁ : Bool) (j : Fin d) (b' : Fin (2 ^ v)),
      y ((finCongr hcnt).symm (Fin.natAdd r' j),
        (finCongr (congrArg (2 ^ ·) hsum)).symm ((msrMsbSplitEquiv v).symm (b', b₁))) = 0) :
    y = 0 := by
  let eCnt := finCongr hcnt; let ePow := finCongr (congrArg (2 ^ ·) hsum)
  ext ⟨p, a⟩; rw [← eCnt.symm_apply_apply p, ← ePow.symm_apply_apply a]
  obtain ⟨⟨b', b₁⟩, hb⟩ := (msrMsbSplitEquiv v).symm.surjective (ePow a)
  rw [← hb]; exact Fin.addCases (fun t ↦ h0 b₁ t b') (fun j ↦ h1 b₁ j b') (eCnt p)

private lemma msrBlockVec_succ_msb_cast {F : Type*} [CommRing F] (v r : ℕ)
    (lam0 : Fin (6 * (v + 1)) → F) (p : Fin (3 * v)) (b₁ b₂ : Bool) (a' b' : Fin (2 ^ v))
    (l : Fin r) :
    msrBlockVec (v + 1) r lam0 ⟨p.1, by omega⟩ ((msrMsbSplitEquiv v).symm (a', b₁))
        ((msrMsbSplitEquiv v).symm (b', b₂)) l =
      if b₁ = b₂ then msrBlockVec v r (fun j ↦ lam0 ⟨j.1, by omega⟩) p a' b' l else 0 := by
  have hd := congrFun (msrBlockVec_succ_msrMsbSplitEquiv v r lam0 p b₁ b₂ a' b') l
  rw [hd]; split_ifs <;> rfl

private def case2Side {F : Type*} {z : Fin 7 → ℕ} {v r' : ℕ}
    (hsum : canonSumZ z = v + 1) (hcnt : canonCountZ z = r' + 2)
    (y : Fin (canonCountZ z) × Fin (2 ^ canonSumZ z) → F) (b₂ : Bool) :
    (Fin r' ⊕ Fin 2) × Fin (2 ^ v) → F := fun (q, b') ↦ match q with
  | Sum.inl t => y ((finCongr hcnt).symm (Fin.castAdd 2 t),
      (finCongr (congrArg (2 ^ ·) hsum)).symm ((msrMsbSplitEquiv v).symm (b', b₂)))
  | Sum.inr j => y ((finCongr hcnt).symm (Fin.natAdd r' j),
      (finCongr (congrArg (2 ^ ·) hsum)).symm ((msrMsbSplitEquiv v).symm (b', b₂)))

private lemma canonBlockMat_case2_ySum {F : Type*} [CommRing F] {z : Fin 7 → ℕ} {z₁ z₂ : ℕ}
    (hsum : canonSumZ z = z₁ + z₂ + 1) (hcnt : canonCountZ z = 3 * z₁ + 2 * z₂ + 2)
    (hpref : ∀ t : Fin (3 * z₁ + 2 * z₂),
      (canonNodeEmb z ((finCongr hcnt).symm (Fin.castAdd 2 t))).1 =
        (canonNodeEmb ![z₁, z₂, 0, 0, 0, 0, 0] (finCongr (canonCountZ_case2 z₁ z₂) t)).1)
    (ht0 : (canonNodeEmb z ((finCongr hcnt).symm (Fin.natAdd (3 * z₁ + 2 * z₂) 0))).1 =
      3 * (z₁ + z₂))
    (ht1 : (canonNodeEmb z ((finCongr hcnt).symm (Fin.natAdd (3 * z₁ + 2 * z₂) 1))).1 =
      3 * (z₁ + z₂) + 1)
    {lam : Fin (6 * canonSumZ z) → F} {y : Fin (canonCountZ z) × Fin (2 ^ canonSumZ z) → F}
    (hy : canonBlockMat z (canonCountZ z) lam *ᵥ y = 0) :
    case2Q z₁ z₂ (fun j ↦ lam ⟨j.1, by rw [hsum]; exact j.2⟩) *ᵥ
      (fun qb ↦ case2Side hsum hcnt y false qb + case2Side hsum hcnt y true qb) = 0 := by
  let v := z₁ + z₂; let r' := 3 * z₁ + 2 * z₂
  let eCnt := finCongr hcnt; let ePow := finCongr (congrArg (2 ^ ·) hsum)
  let lam0 : Fin (6 * (v + 1)) → F := fun j ↦ lam ⟨j.1, by rw [hsum]; exact j.2⟩
  let u : Fin r' → Fin (3 * v) := fun t ↦
    finCongr (congrArg (3 * ·) (canonSumZ_case2 z₁ z₂))
      (canonNodeEmb ![z₁, z₂, 0, 0, 0, 0, 0] (finCongr (canonCountZ_case2 z₁ z₂) t))
  ext ⟨a', l⟩
  have hadd := congrArg₂ HAdd.hAdd
    (congrFun hy (ePow.symm ((msrMsbSplitEquiv v).symm (a', false)), eCnt.symm l))
    (congrFun hy (ePow.symm ((msrMsbSplitEquiv v).symm (a', true)), eCnt.symm l))
  simp only [Pi.zero_apply, add_zero] at hadd ⊢
  rw [canonBlockMat_row_eq_sum_msb hsum hcnt, canonBlockMat_row_eq_sum_msb hsum hcnt] at hadd
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Finset.sum_comm (f := fun _ b' ↦ _), Finset.sum_comm (f := fun _ b' ↦ _), ← hadd,
    add_add_add_comm]
  congr 1
  · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hu : finCongr (congrArg (3 * ·) hsum)
        (canonNodeEmb z ((finCongr hcnt).symm (Fin.castAdd 2 t))) = ⟨(u t).1, by omega⟩ :=
      Fin.ext (hpref t)
    rw [hu]
    simp only [Fintype.sum_bool, msrBlockVec_succ_msb_cast, Bool.false_eq_true,
      Bool.true_eq_false, ite_true, ite_false, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      ← Finset.sum_add_distrib, case2Q_apply_inl, ← mul_add]; rfl
  · have ht0' : finCongr (congrArg (3 * ·) hsum)
        (canonNodeEmb z ((finCongr hcnt).symm (Fin.natAdd (3 * z₁ + 2 * z₂) 0))) =
        ⟨3 * (z₁ + z₂), by omega⟩ := Fin.ext ht0
    have ht1' : finCongr (congrArg (3 * ·) hsum)
        (canonNodeEmb z ((finCongr hcnt).symm (Fin.natAdd (3 * z₁ + 2 * z₂) 1))) =
        ⟨3 * (z₁ + z₂) + 1, by omega⟩ := Fin.ext ht1
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, ht0', ht1']
    simp_rw [case2Q_apply_inr, Fintype.sum_bool, msrBlockVec_succ_three_mul_last_msb,
      msrBlockVec_succ_three_mul_add_one_last_msb, apply_ite (fun f : Fin (r' + 2) → F ↦ f l)]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.sub_apply,
      Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, zero_add, case2Side]
    ring

private lemma canonBlockMat_case2_step_aux {F : Type*} [CommRing F] [IsDomain F] {z₁ z₂ : ℕ}
    {z : Fin 7 → ℕ} (hz_upd : z = Function.update ![z₁, z₂, 0, 0, 0, 0, 0] 1 (z₂ + 1))
    {lam : Fin (6 * canonSumZ z) → F} (hlam : Function.Injective lam)
    (hprev : ∀ y' : Fin (canonCountZ ![z₁, z₂, 0, 0, 0, 0, 0]) ×
        Fin (2 ^ canonSumZ ![z₁, z₂, 0, 0, 0, 0, 0]) → F,
      canonBlockMat ![z₁, z₂, 0, 0, 0, 0, 0] (canonCountZ ![z₁, z₂, 0, 0, 0, 0, 0])
        (fun j ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.mul_le_mul_left 6 (by
          simp [hz_upd, canonSumZ_def, Function.update]))⟩) *ᵥ y' = 0 → y' = 0)
    {y : Fin (canonCountZ z) × Fin (2 ^ canonSumZ z) → F}
    (hy : canonBlockMat z (canonCountZ z) lam *ᵥ y = 0) : y = 0 := by
  subst hz_upd
  let z' : Fin 7 → ℕ := ![z₁, z₂, 0, 0, 0, 0, 0]
  have hsum : canonSumZ (Function.update z' 1 (z₂ + 1)) = canonSumZ z' + 1 := canonSumZ_update
  have hcnt : canonCountZ (Function.update z' 1 (z₂ + 1)) = canonCountZ z' + 2 := by
    simp [z', canonCountZ_def, Function.update]; omega
  have hemb := canonNodeEmb_update_two (z' := z') (i := 1)
    (fun k hk ↦ by fin_cases k <;> simp at hk <;> rfl) 0 1 (by decide) (by decide) hcnt
    (by rw [mem_msrCanonicalSet_iff]; right; left; simp [z', canonSumZ_case2, Function.update])
    (by rw [mem_msrCanonicalSet_iff]; right; left
        have hd : (3 * canonSumZ z' + 1) / 3 = canonSumZ z' := by omega
        have hm : (3 * canonSumZ z' + 1) % 3 = 1 := by omega
        simp [z', canonSumZ_case2, Function.update]; omega)
  let v := z₁ + z₂; let r' := 3 * z₁ + 2 * z₂
  have hv : canonSumZ z' = v := canonSumZ_case2 z₁ z₂
  have hr' : canonCountZ z' = r' := canonCountZ_case2 z₁ z₂
  have hsum' : canonSumZ (Function.update z' 1 (z₂ + 1)) = v + 1 :=
    hsum.trans (congrArg (· + 1) hv)
  have hcnt' : canonCountZ (Function.update z' 1 (z₂ + 1)) = r' + 2 :=
    hcnt.trans (congrArg (· + 2) hr')
  let eCnt := finCongr hcnt'; let ePow := finCongr (congrArg (2 ^ ·) hsum')
  let lam0 : Fin (6 * (v + 1)) → F := fun j ↦ lam ⟨j.1, by rw [hsum']; exact j.2⟩
  have hlam0 : Function.Injective lam0 :=
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (hlam h))
  let lam' : Fin (6 * v) → F := fun j ↦ lam0 ⟨j.1, by omega⟩
  let u : Fin r' → Fin (3 * v) := fun t ↦
    finCongr (congrArg (3 * ·) hv) (canonNodeEmb z' (finCongr hr' t))
  have hpref : ∀ t : Fin r', (canonNodeEmb _ (eCnt.symm (Fin.castAdd 2 t))).1 =
      (canonNodeEmb z' (finCongr hr' t)).1 := fun t ↦ by
    rw [show eCnt.symm (Fin.castAdd 2 t) = ⟨t.1, by rw [hcnt']; omega⟩ from Fin.ext rfl]
    exact hemb.1 (finCongr hr'.symm t)
  have ht0 : (canonNodeEmb _ (eCnt.symm (Fin.natAdd r' 0))).1 = 3 * v := by
    rw [show eCnt.symm (Fin.natAdd r' 0) = ⟨canonCountZ z', by rw [hcnt]; omega⟩ from
      Fin.ext (by simp [eCnt, hr'])]; exact hemb.2.1.trans (by simp [hv])
  have ht1 : (canonNodeEmb _ (eCnt.symm (Fin.natAdd r' 1))).1 = 3 * v + 1 := by
    rw [show eCnt.symm (Fin.natAdd r' 1) = ⟨canonCountZ z' + 1, by rw [hcnt]; omega⟩ from
      Fin.ext (by simp [eCnt, hr'])]; exact hemb.2.2.trans (by simp [hv])
  have hySum := canonBlockMat_case2_ySum hsum' hcnt' hpref ht0 ht1 hy
  have hySum0 := case2Q_mulVec_eq_zero_of_canonBlockMat hprev hlam0 _ hySum
  have hneg : ∀ qb, case2Side hsum' hcnt' y true qb = -case2Side hsum' hcnt' y false qb :=
    fun qb ↦ eq_neg_of_add_eq_zero_right (congrFun hySum0 qb)
  have hprev' : ∀ w : Fin r' × Fin (2 ^ v) → F, msrSubmatrix v r' r' lam' u *ᵥ w = 0 → w = 0 := by
    intro w hw
    let w₀ : Fin (canonCountZ z') × Fin (2 ^ canonSumZ z') → F :=
      fun (t, b) ↦ w (finCongr hr' t, finCongr (congrArg (2 ^ ·) hv) b)
    have hw₀ : canonBlockMat z' (canonCountZ z')
        (fun j ↦ lam0 ⟨j.1, Nat.lt_of_lt_of_le j.2 (by rw [hv]; omega)⟩) *ᵥ w₀ = 0 := by
      ext ⟨a', l⟩
      have ha := congrFun hw (finCongr (congrArg (2 ^ ·) hv) a', finCongr hr' l)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at ha ⊢
      let e := (finCongr hr').prodCongr (finCongr (congrArg (2 ^ ·) hv))
      have hcomp := e.sum_comp fun tb ↦
        msrSubmatrix v r' r' lam' u (finCongr (congrArg (2 ^ ·) hv) a', finCongr hr' l) tb * w tb
      rw [ha] at hcomp; rw [← hcomp]
      refine Finset.sum_congr rfl fun ⟨t, b⟩ _ ↦ ?_
      simp only [canonBlockMat_apply, msrSubmatrix_apply, w₀, e, Equiv.prodCongr_apply,
        Prod.map_apply, u]
      exact congrArg (· * _) (msrBlockVec_cast_r hv hr' _ (canonNodeEmb z' t) a' b l)
    have hw₀0 := hprev w₀ hw₀
    ext ⟨t, b⟩
    simpa [w₀] using congrFun hw₀0 (finCongr hr'.symm t, finCongr (congrArg (2 ^ ·) hv).symm b)
  have hlam₀ := fun t ↦ msrActivePoints_last_group hlam0 (u t) (g := ⟨6 * v + 1, by omega⟩)
    (by dsimp; omega)
  have hlam₁ := fun t ↦ msrActivePoints_last_group hlam0 (u t) (g := ⟨6 * v + 2, by omega⟩)
    (by dsimp; omega)
  have hfalse : hybridSubmatrix v (r' + 2) r' 2 lam' u
      ![lam0 ⟨6 * v + 1, by omega⟩, lam0 ⟨6 * v + 2, by omega⟩] ![1, 1] *ᵥ
      case2Side hsum' hcnt' y false = 0 := by
    ext ⟨a', l⟩
    have hrow := congrFun hy (ePow.symm ((msrMsbSplitEquiv v).symm (a', false)), eCnt.symm l)
    simp only [Pi.zero_apply] at hrow ⊢
    rw [canonBlockMat_row_eq_sum_msb hsum' hcnt'] at hrow
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
      Finset.sum_comm (f := fun _ b' ↦ _), Finset.sum_comm (f := fun _ b' ↦ _), ← hrow]
    congr 1
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hu : finCongr (congrArg (3 * ·) hsum')
          (canonNodeEmb _ ((finCongr hcnt').symm (Fin.castAdd 2 t))) = ⟨(u t).1, by omega⟩ :=
        Fin.ext (hpref t)
      rw [hu]
      simp only [Fintype.sum_bool, msrBlockVec_succ_msb_cast, Bool.false_eq_true, ite_true,
        ite_false, zero_mul, Finset.sum_const_zero, zero_add]; rfl
    · have ht0' : finCongr (congrArg (3 * ·) hsum')
          (canonNodeEmb _ (eCnt.symm (Fin.natAdd r' 0))) = ⟨3 * v, by omega⟩ := Fin.ext ht0
      have ht1' : finCongr (congrArg (3 * ·) hsum')
          (canonNodeEmb _ (eCnt.symm (Fin.natAdd r' 1))) = ⟨3 * v + 1, by omega⟩ := Fin.ext ht1
      rw [Fin.sum_univ_two, Fin.sum_univ_two, ht0', ht1']
      simp_rw [Fintype.sum_bool, msrBlockVec_succ_three_mul_last_msb,
        msrBlockVec_succ_three_mul_add_one_last_msb, hybridSubmatrix_apply_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, apply_ite (fun f : Fin (r' + 2) → F ↦ f l)]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.sub_apply,
        Pi.zero_apply, zero_add]
      have hneg0 :
          y (eCnt.symm (Fin.natAdd r' 0), ePow.symm ((msrMsbSplitEquiv v).symm (a', true))) =
          -y (eCnt.symm (Fin.natAdd r' 0), ePow.symm ((msrMsbSplitEquiv v).symm (a', false))) :=
        hneg (Sum.inr 0, a')
      rw [hneg0]; simp only [Matrix.cons_val_zero, one_mul, lam0, case2Side]; ring
  have hyFalse0 := hybridSubmatrix_mulVec_eq_zero_two hprev' one_ne_zero one_ne_zero
    (hlam0.ne (Fin.ne_of_val_ne (by simp))) hlam₀ hlam₁ (case2Side hsum' hcnt' y false) hfalse
  refine eq_zero_of_slices hsum' hcnt' (fun b₁ t b' ↦ ?_) (fun b₁ j b' ↦ ?_)
  · have h0 : case2Side hsum' hcnt' y false (Sum.inl t, b') = 0 := congrFun hyFalse0 (Sum.inl t, b')
    cases b₁ <;> [exact h0; exact (hneg (Sum.inl t, b')).trans (by rw [h0, neg_zero])]
  · have h0 : case2Side hsum' hcnt' y false (Sum.inr j, b') = 0 := congrFun hyFalse0 (Sum.inr j, b')
    cases b₁ <;> [exact h0; exact (hneg (Sum.inr j, b')).trans (by rw [h0, neg_zero])]

/-- Case 2 inductive step (`\vec{z} = ![z₁, z₂ + 1, 0, 0, 0, 0, 0]`) using `case2Q` for `y^{sum}`
and `hybridSubmatrix_mulVec_eq_zero_two` with `![lam (6v+1), lam (6v+2)]` for `y_false`. -/
theorem canonBlockMat_case2_step {F : Type*} [CommRing F] [IsDomain F] {z₁ z₂ : ℕ}
    {lam : Fin (6 * canonSumZ ![z₁, z₂ + 1, 0, 0, 0, 0, 0]) → F}
    (hlam : Function.Injective lam)
    (hprev : ∀ y' : Fin (canonCountZ ![z₁, z₂, 0, 0, 0, 0, 0]) ×
        Fin (2 ^ canonSumZ ![z₁, z₂, 0, 0, 0, 0, 0]) → F,
      canonBlockMat ![z₁, z₂, 0, 0, 0, 0, 0] (canonCountZ ![z₁, z₂, 0, 0, 0, 0, 0])
        (fun j ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2 (by simp [canonSumZ_def])⟩) *ᵥ y' = 0 →
        y' = 0)
    {y : Fin (canonCountZ ![z₁, z₂ + 1, 0, 0, 0, 0, 0]) ×
      Fin (2 ^ canonSumZ ![z₁, z₂ + 1, 0, 0, 0, 0, 0]) → F}
    (hy : canonBlockMat ![z₁, z₂ + 1, 0, 0, 0, 0, 0]
      (canonCountZ ![z₁, z₂ + 1, 0, 0, 0, 0, 0]) lam *ᵥ y = 0) : y = 0 :=
  canonBlockMat_case2_step_aux (by ext t; fin_cases t <;> rfl) hlam hprev hy

private lemma canonBlockMat_triangular_step {F : Type*} [CommRing F]
    {z' z : Fin 7 → ℕ} {d : ℕ} (hsum : canonSumZ z = canonSumZ z' + 1)
    (hcnt : canonCountZ z = canonCountZ z' + d)
    (hpref : ∀ t : Fin (canonCountZ z'),
      (canonNodeEmb z ((finCongr hcnt).symm (Fin.castAdd d t))).1 = (canonNodeEmb z' t).1)
    (m : Fin d → ℕ) (hm : ∀ j : Fin d, m j < 3)
    (htail : ∀ j : Fin d,
      (canonNodeEmb z ((finCongr hcnt).symm (Fin.natAdd (canonCountZ z') j))).1 =
        3 * canonSumZ z' + m j)
    (b_first : Bool)
    (hoff : ∀ j : Fin d, (m j = 0 ∧ b_first = true) ∨ (m j = 1 ∧ b_first = false) ∨ m j = 2)
    {lam : Fin (6 * canonSumZ z) → F}
    (hhyb : ∀ (b₁ : Bool) (w : (Fin (canonCountZ z') ⊕ Fin d) × Fin (2 ^ canonSumZ z') → F),
      hybridSubmatrix (canonSumZ z') (canonCountZ z' + d) (canonCountZ z') d
        (fun j ↦ lam ⟨j.1, by rw [hsum]; omega⟩) (canonNodeEmb z')
        (fun j ↦ lam ⟨6 * canonSumZ z' + 2 * m j + b₁.toNat, by
          have := hm j; cases b₁ <;> rw [hsum] <;> simp <;> omega⟩)
        (fun _ ↦ 1) *ᵥ w = 0 → w = 0)
    {y : Fin (canonCountZ z) × Fin (2 ^ canonSumZ z) → F}
    (hy : canonBlockMat z (canonCountZ z) lam *ᵥ y = 0) : y = 0 := by
  have hfirst := peel_slice_eq_zero hsum hcnt hpref m hm htail hy b_first
    (fun j ↦ Or.inr (hoff j)) (hhyb b_first)
  have hsecond := peel_slice_eq_zero hsum hcnt hpref m hm htail hy (!b_first)
    (fun j ↦ Or.inl (fun b' ↦ by simpa using hfirst.2 j b')) (hhyb (!b_first))
  refine eq_zero_of_slices hsum hcnt (fun b₁ t b' ↦ ?_) (fun b₁ j b' ↦ ?_)
  · by_cases hb : b₁ = b_first
    · subst hb; exact hfirst.1 t b'
    · rw [show b₁ = !b_first by cases b₁ <;> cases b_first <;> simp_all]; exact hsecond.1 t b'
  · by_cases hb : b₁ = b_first
    · subst hb; exact hfirst.2 j b'
    · rw [show b₁ = !b_first by cases b₁ <;> cases b_first <;> simp_all]; exact hsecond.2 j b'

private lemma canonBlockMat_two_node_step {F : Type*} [CommRing F] [IsDomain F]
    {z' z : Fin 7 → ℕ} {idx : Fin 7} (hz : z = Function.update z' idx (z' idx + 1))
    (hi : ∀ k : Fin 7, idx < k → z' k = 0) (m₀ m₁ : ℕ) (hm01 : m₀ < m₁) (hm1 : m₁ < 3)
    (hcnt : canonCountZ (Function.update z' idx (z' idx + 1)) = canonCountZ z' + 2)
    (hm_mem0 : (⟨3 * canonSumZ z' + m₀, by rw [canonSumZ_update]; omega⟩ :
        Fin (3 * canonSumZ (Function.update z' idx (z' idx + 1)))) ∈
        msrCanonicalSet (Function.update z' idx (z' idx + 1)))
    (hm_mem1 : (⟨3 * canonSumZ z' + m₁, by rw [canonSumZ_update]; omega⟩ :
        Fin (3 * canonSumZ (Function.update z' idx (z' idx + 1)))) ∈
        msrCanonicalSet (Function.update z' idx (z' idx + 1)))
    (b_first : Bool) (hoff0 : (m₀ = 0 ∧ b_first = true) ∨ (m₀ = 1 ∧ b_first = false) ∨ m₀ = 2)
    (hm1_eq : m₁ = 2)
    {lam : Fin (6 * canonSumZ z) → F} (hlam : Function.Injective lam)
    (hprev : ∀ y' : Fin (canonCountZ z') × Fin (2 ^ canonSumZ z') → F,
      canonBlockMat z' (canonCountZ z')
        (fun j ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2
          (Nat.mul_le_mul_left 6 (by rw [hz, canonSumZ_update]; omega))⟩) *ᵥ y' = 0 → y' = 0)
    {y : Fin (canonCountZ z) × Fin (2 ^ canonSumZ z) → F}
    (hy : canonBlockMat z (canonCountZ z) lam *ᵥ y = 0) : y = 0 := by
  subst hz
  have hsum : canonSumZ (Function.update z' idx (z' idx + 1)) = canonSumZ z' + 1 := canonSumZ_update
  have hemb := canonNodeEmb_update_two hi m₀ m₁ hm01 hm1 hcnt hm_mem0 hm_mem1
  let v := canonSumZ z'; let r' := canonCountZ z'; let eCnt := finCongr hcnt
  let lam0 : Fin (6 * (v + 1)) → F := fun j ↦ lam ⟨j.1, by rw [hsum]; exact j.2⟩
  have hlam0 : Function.Injective lam0 :=
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (hlam h))
  let m : Fin 2 → ℕ := ![m₀, m₁]
  have hm : ∀ j : Fin 2, m j < 3 := fun j ↦ by fin_cases j <;> simp [m] <;> omega
  refine canonBlockMat_triangular_step hsum hcnt ?_ m hm ?_ b_first ?_ ?_ hy
  · intro t; rw [show eCnt.symm (Fin.castAdd 2 t) = ⟨t.1, by rw [hcnt]; omega⟩ from Fin.ext rfl]
    exact hemb.1 t
  · rintro ⟨_ | _, hj⟩
    · rw [show eCnt.symm (Fin.natAdd r' ⟨0, hj⟩) = ⟨canonCountZ z', by rw [hcnt]; omega⟩ from
        Fin.ext (by simp [eCnt, r'])]; exact hemb.2.1
    · rw [show eCnt.symm (Fin.natAdd r' ⟨_ + 1, hj⟩) =
        ⟨canonCountZ z' + 1, by rw [hcnt]; omega⟩ from Fin.ext (by simp [eCnt, r']; omega)]
      convert hemb.2.2 using 2; simp [m]
  · intro j; fin_cases j <;> [exact hoff0; exact Or.inr (Or.inr hm1_eq)]
  · intro b₁
    let ρ₀ := lam0 ⟨6 * v + 2 * m 0 + b₁.toNat, by have := hm 0; cases b₁ <;> simp <;> omega⟩
    let ρ₁ := lam0 ⟨6 * v + 2 * m 1 + b₁.toNat, by have := hm 1; cases b₁ <;> simp <;> omega⟩
    have hρ_eq : (fun j : Fin 2 ↦ lam ⟨6 * v + 2 * m j + b₁.toNat, by
        have := hm j; cases b₁ <;> rw [hsum] <;> simp <;> omega⟩) = ![ρ₀, ρ₁] := by
      ext j; fin_cases j <;> rfl
    have hc_eq : (fun _ : Fin 2 ↦ (1 : F)) = ![1, 1] := by ext j; fin_cases j <;> rfl
    have hρ : ρ₀ ≠ ρ₁ := hlam0.ne (Fin.ne_of_val_ne (by
      simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one]; omega))
    rw [hρ_eq, hc_eq]
    exact hybridSubmatrix_mulVec_eq_zero_two hprev one_ne_zero one_ne_zero hρ
      (fun t ↦ msrActivePoints_last_group hlam0 (canonNodeEmb z' t)
        (g := ⟨6 * v + 2 * m 0 + b₁.toNat, by have := hm 0; cases b₁ <;> simp <;> omega⟩)
        (by dsimp; omega))
      (fun t ↦ msrActivePoints_last_group hlam0 (canonNodeEmb z' t)
        (g := ⟨6 * v + 2 * m 1 + b₁.toNat, by have := hm 1; cases b₁ <;> simp <;> omega⟩)
        (by dsimp; omega))

private lemma canonBlockMat_one_node_step {F : Type*} [CommRing F] [IsDomain F]
    {z' z : Fin 7 → ℕ} {idx : Fin 7} (hz : z = Function.update z' idx (z' idx + 1))
    (hi : ∀ k : Fin 7, idx < k → z' k = 0) (m₀ : ℕ) (hm0 : m₀ < 3)
    (hcnt : canonCountZ (Function.update z' idx (z' idx + 1)) = canonCountZ z' + 1)
    (hm_mem0 : (⟨3 * canonSumZ z' + m₀, by rw [canonSumZ_update]; omega⟩ :
        Fin (3 * canonSumZ (Function.update z' idx (z' idx + 1)))) ∈
        msrCanonicalSet (Function.update z' idx (z' idx + 1)))
    (b_first : Bool) (hoff0 : (m₀ = 0 ∧ b_first = true) ∨ (m₀ = 1 ∧ b_first = false) ∨ m₀ = 2)
    {lam : Fin (6 * canonSumZ z) → F} (hlam : Function.Injective lam)
    (hprev : ∀ y' : Fin (canonCountZ z') × Fin (2 ^ canonSumZ z') → F,
      canonBlockMat z' (canonCountZ z')
        (fun j ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2
          (Nat.mul_le_mul_left 6 (by rw [hz, canonSumZ_update]; omega))⟩) *ᵥ y' = 0 → y' = 0)
    {y : Fin (canonCountZ z) × Fin (2 ^ canonSumZ z) → F}
    (hy : canonBlockMat z (canonCountZ z) lam *ᵥ y = 0) : y = 0 := by
  subst hz
  have hsum : canonSumZ (Function.update z' idx (z' idx + 1)) = canonSumZ z' + 1 := canonSumZ_update
  have hemb := canonNodeEmb_update_one hi m₀ hm0 hcnt hm_mem0
  let v := canonSumZ z'; let r' := canonCountZ z'; let eCnt := finCongr hcnt
  let lam0 : Fin (6 * (v + 1)) → F := fun j ↦ lam ⟨j.1, by rw [hsum]; exact j.2⟩
  have hlam0 : Function.Injective lam0 :=
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (hlam h))
  let m : Fin 1 → ℕ := fun _ ↦ m₀
  have hm : ∀ j : Fin 1, m j < 3 := fun _ ↦ hm0
  refine canonBlockMat_triangular_step hsum hcnt ?_ m hm ?_ b_first (fun _ ↦ hoff0) ?_ hy
  · intro t; rw [show eCnt.symm (Fin.castAdd 1 t) = ⟨t.1, by rw [hcnt]; omega⟩ from Fin.ext rfl]
    exact hemb.1 t
  · rintro ⟨j, hj⟩
    rw [show eCnt.symm (Fin.natAdd r' ⟨j, hj⟩) = ⟨canonCountZ z', by rw [hcnt]; omega⟩ from
      Fin.ext (by simp [eCnt, r']; omega)]
    exact hemb.2
  · intro b₁
    exact hybridSubmatrix_mulVec_eq_zero_snoc_tail (s := 1) rfl hprev
      (fun a b h ↦ by fin_cases a; fin_cases b; rfl) (fun _ ↦ one_ne_zero)
      (fun t j ↦ msrActivePoints_last_group hlam0 (canonNodeEmb z' t)
        (g := ⟨6 * v + 2 * m j + b₁.toNat, by have := hm j; cases b₁ <;> simp <;> omega⟩)
        (by dsimp; omega))

/-- Case 3 inductive step (`\vec{z} = ![z₁, z₂, z₃ + 1, 0, 0, 0, 0]`) using
`hybridSubmatrix_mulVec_eq_zero_two`. -/
theorem canonBlockMat_case3_step {F : Type*} [CommRing F] [IsDomain F] {z₁ z₂ z₃ : ℕ}
    {lam : Fin (6 * canonSumZ ![z₁, z₂, z₃ + 1, 0, 0, 0, 0]) → F}
    (hlam : Function.Injective lam)
    (hprev : ∀ y' : Fin (canonCountZ ![z₁, z₂, z₃, 0, 0, 0, 0]) ×
        Fin (2 ^ canonSumZ ![z₁, z₂, z₃, 0, 0, 0, 0]) → F,
      canonBlockMat ![z₁, z₂, z₃, 0, 0, 0, 0] (canonCountZ ![z₁, z₂, z₃, 0, 0, 0, 0])
        (fun j ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2 (by simp [canonSumZ_def])⟩) *ᵥ y' = 0 →
        y' = 0)
    {y : Fin (canonCountZ ![z₁, z₂, z₃ + 1, 0, 0, 0, 0]) ×
      Fin (2 ^ canonSumZ ![z₁, z₂, z₃ + 1, 0, 0, 0, 0]) → F}
    (hy : canonBlockMat ![z₁, z₂, z₃ + 1, 0, 0, 0, 0]
      (canonCountZ ![z₁, z₂, z₃ + 1, 0, 0, 0, 0]) lam *ᵥ y = 0) : y = 0 := by
  let z' : Fin 7 → ℕ := ![z₁, z₂, z₃, 0, 0, 0, 0]
  refine canonBlockMat_two_node_step (z' := z') (idx := 2) (by ext t; fin_cases t <;> rfl)
    (fun k hk ↦ by fin_cases k <;> simp at hk <;> rfl) 0 2 (by decide) (by decide)
    (by simp [z', canonCountZ_def, Function.update]; omega)
    (by rw [mem_msrCanonicalSet_iff]; right; right; left; simp [z', canonSumZ_def])
    (by rw [mem_msrCanonicalSet_iff]; right; right; left
        have := (by omega : (3 * canonSumZ z' + 2) / 3 = canonSumZ z')
        simp [z', canonSumZ_def]; omega)
    true (Or.inl ⟨rfl, rfl⟩) rfl hlam hprev hy

/-- Case 4 inductive step (`\vec{z} = ![z₁, z₂, z₃, z₄ + 1, 0, 0, 0]`) using
`hybridSubmatrix_mulVec_eq_zero_two`. -/
theorem canonBlockMat_case4_step {F : Type*} [CommRing F] [IsDomain F] {z₁ z₂ z₃ z₄ : ℕ}
    {lam : Fin (6 * canonSumZ ![z₁, z₂, z₃, z₄ + 1, 0, 0, 0]) → F}
    (hlam : Function.Injective lam)
    (hprev : ∀ y' : Fin (canonCountZ ![z₁, z₂, z₃, z₄, 0, 0, 0]) ×
        Fin (2 ^ canonSumZ ![z₁, z₂, z₃, z₄, 0, 0, 0]) → F,
      canonBlockMat ![z₁, z₂, z₃, z₄, 0, 0, 0] (canonCountZ ![z₁, z₂, z₃, z₄, 0, 0, 0])
        (fun j ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2 (by simp [canonSumZ_def])⟩) *ᵥ y' = 0 →
        y' = 0)
    {y : Fin (canonCountZ ![z₁, z₂, z₃, z₄ + 1, 0, 0, 0]) ×
      Fin (2 ^ canonSumZ ![z₁, z₂, z₃, z₄ + 1, 0, 0, 0]) → F}
    (hy : canonBlockMat ![z₁, z₂, z₃, z₄ + 1, 0, 0, 0]
      (canonCountZ ![z₁, z₂, z₃, z₄ + 1, 0, 0, 0]) lam *ᵥ y = 0) : y = 0 := by
  let z' : Fin 7 → ℕ := ![z₁, z₂, z₃, z₄, 0, 0, 0]
  refine canonBlockMat_two_node_step (z' := z') (idx := 3) (by ext t; fin_cases t <;> rfl)
    (fun k hk ↦ by fin_cases k <;> simp at hk <;> rfl) 1 2 (by decide) (by decide)
    (by simp [z', canonCountZ_def, Function.update]; omega)
    (by rw [mem_msrCanonicalSet_iff]; right; right; right; left
        have := (by omega : (3 * canonSumZ z' + 1) / 3 = canonSumZ z')
        simp [z', canonSumZ_def]; omega)
    (by rw [mem_msrCanonicalSet_iff]; right; right; right; left
        have := (by omega : (3 * canonSumZ z' + 2) / 3 = canonSumZ z')
        simp [z', canonSumZ_def]; omega)
    false (Or.inr (Or.inl ⟨rfl, rfl⟩)) rfl hlam hprev hy

/-- Case 5 inductive step (`\vec{z} = ![z₁, z₂, z₃, z₄, z₅ + 1, 0, 0]`) via one-node peeling. -/
theorem canonBlockMat_case5_step {F : Type*} [CommRing F] [IsDomain F] {z₁ z₂ z₃ z₄ z₅ : ℕ}
    {lam : Fin (6 * canonSumZ ![z₁, z₂, z₃, z₄, z₅ + 1, 0, 0]) → F}
    (hlam : Function.Injective lam)
    (hprev : ∀ y' : Fin (canonCountZ ![z₁, z₂, z₃, z₄, z₅, 0, 0]) ×
        Fin (2 ^ canonSumZ ![z₁, z₂, z₃, z₄, z₅, 0, 0]) → F,
      canonBlockMat ![z₁, z₂, z₃, z₄, z₅, 0, 0] (canonCountZ ![z₁, z₂, z₃, z₄, z₅, 0, 0])
        (fun j ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2 (by simp [canonSumZ_def])⟩) *ᵥ y' = 0 →
        y' = 0)
    {y : Fin (canonCountZ ![z₁, z₂, z₃, z₄, z₅ + 1, 0, 0]) ×
      Fin (2 ^ canonSumZ ![z₁, z₂, z₃, z₄, z₅ + 1, 0, 0]) → F}
    (hy : canonBlockMat ![z₁, z₂, z₃, z₄, z₅ + 1, 0, 0]
      (canonCountZ ![z₁, z₂, z₃, z₄, z₅ + 1, 0, 0]) lam *ᵥ y = 0) : y = 0 := by
  let z' : Fin 7 → ℕ := ![z₁, z₂, z₃, z₄, z₅, 0, 0]
  refine canonBlockMat_one_node_step (z' := z') (idx := 4) (by ext t; fin_cases t <;> rfl)
    (fun k hk ↦ by fin_cases k <;> simp at hk <;> rfl) 0 (by decide)
    (by simp [z', canonCountZ_def, Function.update]; omega)
    (by rw [mem_msrCanonicalSet_iff]; right; right; right; right; left
        have := (by omega : (3 * canonSumZ z') / 3 = canonSumZ z'); simp [z', canonSumZ_def])
    true (Or.inl ⟨rfl, rfl⟩) hlam hprev hy

/-- Case 6 inductive step (`\vec{z} = ![z₁, z₂, z₃, z₄, z₅, z₆ + 1, 0]`) via one-node peeling. -/
theorem canonBlockMat_case6_step {F : Type*} [CommRing F] [IsDomain F]
    {z₁ z₂ z₃ z₄ z₅ z₆ : ℕ}
    {lam : Fin (6 * canonSumZ ![z₁, z₂, z₃, z₄, z₅, z₆ + 1, 0]) → F}
    (hlam : Function.Injective lam)
    (hprev : ∀ y' : Fin (canonCountZ ![z₁, z₂, z₃, z₄, z₅, z₆, 0]) ×
        Fin (2 ^ canonSumZ ![z₁, z₂, z₃, z₄, z₅, z₆, 0]) → F,
      canonBlockMat ![z₁, z₂, z₃, z₄, z₅, z₆, 0] (canonCountZ ![z₁, z₂, z₃, z₄, z₅, z₆, 0])
        (fun j ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2 (by simp [canonSumZ_def])⟩) *ᵥ y' = 0 →
        y' = 0)
    {y : Fin (canonCountZ ![z₁, z₂, z₃, z₄, z₅, z₆ + 1, 0]) ×
      Fin (2 ^ canonSumZ ![z₁, z₂, z₃, z₄, z₅, z₆ + 1, 0]) → F}
    (hy : canonBlockMat ![z₁, z₂, z₃, z₄, z₅, z₆ + 1, 0]
      (canonCountZ ![z₁, z₂, z₃, z₄, z₅, z₆ + 1, 0]) lam *ᵥ y = 0) : y = 0 := by
  let z' : Fin 7 → ℕ := ![z₁, z₂, z₃, z₄, z₅, z₆, 0]
  refine canonBlockMat_one_node_step (z' := z') (idx := 5) (by ext t; fin_cases t <;> rfl)
    (fun k hk ↦ by fin_cases k <;> simp at hk; rfl) 1 (by decide)
    (by simp [z', canonCountZ_def, Function.update]; omega)
    (by rw [mem_msrCanonicalSet_iff]; right; right; right; right; right; left
        have := (by omega : (3 * canonSumZ z' + 1) / 3 = canonSumZ z')
        simp [z', canonSumZ_def]; omega)
    false (Or.inr (Or.inl ⟨rfl, rfl⟩)) hlam hprev hy

/-- Case 7 inductive step (`\vec{z} = ![z₁, z₂, z₃, z₄, z₅, z₆, z₇ + 1]`) via one-node peeling. -/
theorem canonBlockMat_case7_step {F : Type*} [CommRing F] [IsDomain F]
    {z₁ z₂ z₃ z₄ z₅ z₆ z₇ : ℕ}
    {lam : Fin (6 * canonSumZ ![z₁, z₂, z₃, z₄, z₅, z₆, z₇ + 1]) → F}
    (hlam : Function.Injective lam)
    (hprev : ∀ y' : Fin (canonCountZ ![z₁, z₂, z₃, z₄, z₅, z₆, z₇]) ×
        Fin (2 ^ canonSumZ ![z₁, z₂, z₃, z₄, z₅, z₆, z₇]) → F,
      canonBlockMat ![z₁, z₂, z₃, z₄, z₅, z₆, z₇] (canonCountZ ![z₁, z₂, z₃, z₄, z₅, z₆, z₇])
        (fun j ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2 (by simp [canonSumZ_def])⟩) *ᵥ y' = 0 →
        y' = 0)
    {y : Fin (canonCountZ ![z₁, z₂, z₃, z₄, z₅, z₆, z₇ + 1]) ×
      Fin (2 ^ canonSumZ ![z₁, z₂, z₃, z₄, z₅, z₆, z₇ + 1]) → F}
    (hy : canonBlockMat ![z₁, z₂, z₃, z₄, z₅, z₆, z₇ + 1]
      (canonCountZ ![z₁, z₂, z₃, z₄, z₅, z₆, z₇ + 1]) lam *ᵥ y = 0) : y = 0 := by
  let z' : Fin 7 → ℕ := ![z₁, z₂, z₃, z₄, z₅, z₆, z₇]
  refine canonBlockMat_one_node_step (z' := z') (idx := 6) (by ext t; fin_cases t <;> rfl)
    (fun k hk ↦ by fin_cases k <;> simp at hk) 2 (by decide)
    (by simp [z', canonCountZ_def, Function.update]; omega)
    (by rw [mem_msrCanonicalSet_iff]; right; right; right; right; right; right
        have := (by omega : (3 * canonSumZ z' + 2) / 3 = canonSumZ z')
        simp [z', canonSumZ_def]; omega)
    false (Or.inr (Or.inr rfl)) hlam hprev hy

private lemma canonBlockMat_case1_base {F : Type*} [Field F] {z₁ : ℕ}
    {lam : Fin (6 * canonSumZ ![z₁, 0, 0, 0, 0, 0, 0]) → F}
    (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin (canonSumZ ![z₁, 0, 0, 0, 0, 0, 0]), msrGamma lam i false ≠ msrGamma lam i true)
    {y : Fin (canonCountZ ![z₁, 0, 0, 0, 0, 0, 0]) ×
      Fin (2 ^ canonSumZ ![z₁, 0, 0, 0, 0, 0, 0]) → F}
    (hy : canonBlockMat ![z₁, 0, 0, 0, 0, 0, 0]
      (canonCountZ ![z₁, 0, 0, 0, 0, 0, 0]) lam *ᵥ y = 0) : y = 0 := by
  have hγ' : ∀ i : Fin z₁,
      msrGamma (fun j : Fin (6 * z₁) ↦ lam ⟨j.1, by rw [canonSumZ_case1]; exact j.2⟩) i false ≠
        msrGamma (fun j : Fin (6 * z₁) ↦ lam ⟨j.1, by rw [canonSumZ_case1]; exact j.2⟩) i true := by
    intro i; have hi := hγ ⟨i.1, by rw [canonSumZ_case1]; exact i.2⟩
    simpa [msrGamma_def] using hi
  have hy' : canonBlockMat ![z₁, 0, 0, 0, 0, 0, 0] (3 * z₁) lam *ᵥ y = 0 := by
    ext ⟨a, l⟩; have h0 := congrFun hy (a, finCongr (canonCountZ_case1 z₁).symm l)
    simpa [Matrix.mulVec, dotProduct, canonBlockMat_apply, msrBlockVec_apply] using h0
  exact canonBlockMat_case1_mulVec_eq_zero hlam hγ' hy'

private lemma msrGamma_prefix_ne {F : Type*} [Field F] {v w : ℕ} (hle : v ≤ w)
    {lam : Fin (6 * w) → F} (hγ : ∀ i : Fin w, msrGamma lam i false ≠ msrGamma lam i true) :
    ∀ i : Fin v,
      msrGamma (fun j : Fin (6 * v) ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.mul_le_mul_left 6 hle)⟩)
        i false ≠
      msrGamma (fun j : Fin (6 * v) ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.mul_le_mul_left 6 hle)⟩)
        i true := fun i ↦ by
  have hi := hγ ⟨i.1, lt_of_lt_of_le i.2 hle⟩; simpa [msrGamma_def] using hi

private lemma peel_dim_induct {F : Type*} [Field F] (zOf : ℕ → Fin 7 → ℕ)
    (hle : ∀ k, canonSumZ (zOf k) ≤ canonSumZ (zOf (k + 1)))
    (hbase : ∀ {lam : Fin (6 * canonSumZ (zOf 0)) → F}, Function.Injective lam →
      (∀ i : Fin (canonSumZ (zOf 0)), msrGamma lam i false ≠ msrGamma lam i true) →
      ∀ {y : Fin (canonCountZ (zOf 0)) × Fin (2 ^ canonSumZ (zOf 0)) → F},
        canonBlockMat (zOf 0) (canonCountZ (zOf 0)) lam *ᵥ y = 0 → y = 0)
    (hstep : ∀ k {lam : Fin (6 * canonSumZ (zOf (k + 1))) → F}, Function.Injective lam →
      (∀ y' : Fin (canonCountZ (zOf k)) × Fin (2 ^ canonSumZ (zOf k)) → F,
        canonBlockMat (zOf k) (canonCountZ (zOf k))
          (fun j ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.mul_le_mul_left 6 (hle k))⟩) *ᵥ y' =
            0 → y' = 0) →
      ∀ {y : Fin (canonCountZ (zOf (k + 1))) × Fin (2 ^ canonSumZ (zOf (k + 1))) → F},
        canonBlockMat (zOf (k + 1)) (canonCountZ (zOf (k + 1))) lam *ᵥ y = 0 → y = 0)
    (k : ℕ) {lam : Fin (6 * canonSumZ (zOf k)) → F} (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin (canonSumZ (zOf k)), msrGamma lam i false ≠ msrGamma lam i true)
    {y : Fin (canonCountZ (zOf k)) × Fin (2 ^ canonSumZ (zOf k)) → F}
    (hy : canonBlockMat (zOf k) (canonCountZ (zOf k)) lam *ᵥ y = 0) : y = 0 := by
  induction k with
  | zero => exact hbase hlam hγ hy
  | succ k ih =>
    exact hstep k hlam (fun y' hy' ↦ ih (fun _ _ h ↦ Fin.ext (by
      simpa using congrArg Fin.val (hlam h))) (msrGamma_prefix_ne (hle k) hγ) hy') hy

private lemma canonBlockMat_mulVec_eq_zero_of_eq {F : Type*} [Field F] {z z' : Fin 7 → ℕ}
    (hz : z = z')
    (h : ∀ {lam : Fin (6 * canonSumZ z') → F}, Function.Injective lam →
      (∀ i : Fin (canonSumZ z'), msrGamma lam i false ≠ msrGamma lam i true) →
      ∀ {y : Fin (canonCountZ z') × Fin (2 ^ canonSumZ z') → F},
      canonBlockMat z' (canonCountZ z') lam *ᵥ y = 0 → y = 0)
    {lam : Fin (6 * canonSumZ z) → F} (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin (canonSumZ z), msrGamma lam i false ≠ msrGamma lam i true)
    {y : Fin (canonCountZ z) × Fin (2 ^ canonSumZ z) → F}
    (hy : canonBlockMat z (canonCountZ z) lam *ᵥ y = 0) : y = 0 := by subst hz; exact h hlam hγ hy

/-- Full invertibility across Cases 1–7: for every erasure type `z : Fin 7 → ℕ`,
`canonBlockMat z (canonCountZ z) lam` has trivial right kernel whenever `lam` is injective and
`γ_{6i+1} ≠ γ_{6i+2}` for all `i : Fin (canonSumZ z)`. -/
theorem canonBlockMat_mulVec_eq_zero {F : Type*} [Field F] {z : Fin 7 → ℕ}
    {lam : Fin (6 * canonSumZ z) → F} (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin (canonSumZ z), msrGamma lam i false ≠ msrGamma lam i true)
    {y : Fin (canonCountZ z) × Fin (2 ^ canonSumZ z) → F}
    (hy : canonBlockMat z (canonCountZ z) lam *ᵥ y = 0) : y = 0 := by
  let P : (Fin 7 → ℕ) → Prop := fun z' ↦ ∀ {lam : Fin (6 * canonSumZ z') → F},
    Function.Injective lam → (∀ i, msrGamma lam i false ≠ msrGamma lam i true) →
    ∀ {y : Fin (canonCountZ z') × Fin (2 ^ canonSumZ z') → F},
      canonBlockMat z' (canonCountZ z') lam *ᵥ y = 0 → y = 0
  have h2 : ∀ z₂ z₁, P ![z₁, z₂, 0, 0, 0, 0, 0] := fun z₂ z₁ ↦
    peel_dim_induct (fun k ↦ ![z₁, k, 0, 0, 0, 0, 0]) (fun k ↦ by simp [canonSumZ_def])
      canonBlockMat_case1_base (fun _ ↦ canonBlockMat_case2_step) z₂
  have h3 : ∀ z₃ z₂ z₁, P ![z₁, z₂, z₃, 0, 0, 0, 0] := fun z₃ z₂ z₁ ↦
    peel_dim_induct (fun k ↦ ![z₁, z₂, k, 0, 0, 0, 0]) (fun k ↦ by simp [canonSumZ_def])
      (h2 z₂ z₁) (fun _ ↦ canonBlockMat_case3_step) z₃
  have h4 : ∀ z₄ z₃ z₂ z₁, P ![z₁, z₂, z₃, z₄, 0, 0, 0] := fun z₄ z₃ z₂ z₁ ↦
    peel_dim_induct (fun k ↦ ![z₁, z₂, z₃, k, 0, 0, 0]) (fun k ↦ by simp [canonSumZ_def])
      (h3 z₃ z₂ z₁) (fun _ ↦ canonBlockMat_case4_step) z₄
  have h5 : ∀ z₅ z₄ z₃ z₂ z₁, P ![z₁, z₂, z₃, z₄, z₅, 0, 0] := fun z₅ z₄ z₃ z₂ z₁ ↦
    peel_dim_induct (fun k ↦ ![z₁, z₂, z₃, z₄, k, 0, 0]) (fun k ↦ by simp [canonSumZ_def])
      (h4 z₄ z₃ z₂ z₁) (fun _ ↦ canonBlockMat_case5_step) z₅
  have h6 : ∀ z₆ z₅ z₄ z₃ z₂ z₁, P ![z₁, z₂, z₃, z₄, z₅, z₆, 0] := fun z₆ z₅ z₄ z₃ z₂ z₁ ↦
    peel_dim_induct (fun k ↦ ![z₁, z₂, z₃, z₄, z₅, k, 0]) (fun k ↦ by simp [canonSumZ_def])
      (h5 z₅ z₄ z₃ z₂ z₁) (fun _ ↦ canonBlockMat_case6_step) z₆
  have h7 : ∀ z₇ z₆ z₅ z₄ z₃ z₂ z₁, P ![z₁, z₂, z₃, z₄, z₅, z₆, z₇] :=
      fun z₇ z₆ z₅ z₄ z₃ z₂ z₁ ↦
    peel_dim_induct (fun k ↦ ![z₁, z₂, z₃, z₄, z₅, z₆, k]) (fun k ↦ by simp [canonSumZ_def])
      (h6 z₆ z₅ z₄ z₃ z₂ z₁) (fun _ ↦ canonBlockMat_case7_step) z₇
  exact canonBlockMat_mulVec_eq_zero_of_eq (by ext t; fin_cases t <;> rfl)
    (fun {_} hlam' hγ' {_} hy' ↦ h7 (z 6) (z 5) (z 4) (z 3) (z 2) (z 1) (z 0) hlam' hγ' hy')
    hlam hγ hy

/-- Determinant nonvanishing of any square reindexing of `canonBlockMat z (canonCountZ z) lam`. -/
theorem det_canonBlockMat_ne_zero {F : Type*} [Field F] {z : Fin 7 → ℕ}
    {lam : Fin (6 * canonSumZ z) → F} (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin (canonSumZ z), msrGamma lam i false ≠ msrGamma lam i true) :
    ((canonBlockMat z (canonCountZ z) lam).reindex
      (Equiv.prodComm (Fin (2 ^ canonSumZ z)) (Fin (canonCountZ z)))
      (Equiv.refl _)).det ≠ 0 := by
  rw [← canonBlockMat_mulVecLin_injective_iff_det_ne_zero, injective_iff_map_eq_zero]
  exact fun y hy ↦ canonBlockMat_mulVec_eq_zero hlam hγ hy

end CasesTwoThroughSeven

/-! ### MDS theorems for `msrCode`, `msrCodeN`, `msrShortenedCode`, and `hybridCode` -/

section MDSProperty

/-- Main MDS theorem for `msrCode`: for any `r ≤ 3 * w`, injective `lam : Fin (6 * w) → F`,
and `γ_{6i+1} ≠ γ_{6i+2}`, the array code `msrCode w r lam` is a `(3 * w, 3 * w - r)` MDS array
code. -/
theorem isMDSArrayCode_msrCode {F : Type*} [Field F] {w r : ℕ} (hr : r ≤ 3 * w)
    {lam : Fin (6 * w) → F} (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin w, msrGamma lam i false ≠ msrGamma lam i true) :
    IsMDSArrayCode (msrCode w r lam) (3 * w - r) := by
  classical
  rw [msrCode_def, isMDSArrayCode_iff_arrayCheckedBy_submatrix_injective (k := 3 * w - r)]
  · intro Ffin hFfin
    have hFr : Ffin.card = r := by rw [Fintype.card_fin] at hFfin; omega
    obtain ⟨σ, z, hz, hcnt, hpre⟩ := exists_groupPerm_swap_canonical (Ffin : Set (Fin (3 * w)))
    have hcnt' : canonCountZ z = r := by
      simpa [canonCountZ_def, Set.ncard_coe_finset, hFr] using hcnt
    let Ffin' : Finset (Fin (3 * w)) := Finset.univ.filter (· ∈ msrCanonicalSet z)
    have hFfin' : ∀ p, p ∈ Ffin' ↔ p ∈ msrCanonicalSet z := fun p ↦ by simp [Ffin']
    have hsub_inj : Function.Injective ((msrParityMatrix w (canonCountZ z)
        (msrPermuteLam σ lam)).submatrix id
        (fun p : Ffin' × Fin (2 ^ w) ↦ (p.1.1, p.2))).mulVecLin := by
      rw [submatrix_msrParityMatrix_injective_iff_canonBlockMat hz
        (msrPermuteLam σ lam) Ffin' hFfin', injective_iff_map_eq_zero]
      intro y hy; refine canonBlockMat_mulVec_eq_zero ?_ ?_ hy
      · exact fun _ _ h ↦ Fin.ext (by
          simpa using congrArg Fin.val (msrPermuteLam_injective σ hlam h))
      · intro i; have hi := hγ (σ ⟨i.1, lt_of_lt_of_le i.2 hz⟩)
        rw [← msrGamma_msrPermuteLam σ lam ⟨i.1, lt_of_lt_of_le i.2 hz⟩ false,
          ← msrGamma_msrPermuteLam σ lam ⟨i.1, lt_of_lt_of_le i.2 hz⟩ true] at hi
        simpa [msrGamma_def] using hi
    let eF : Ffin' ≃ Ffin :=
      { toFun := fun p ↦ ⟨msrNodePerm σ p.1, by
          have hp : p.1 ∈ msrCanonicalSet z := (hFfin' p.1).mp p.2
          rwa [← hpre, Set.mem_preimage] at hp⟩
        invFun := fun q ↦ ⟨(msrNodePerm σ).symm q.1, (hFfin' _).mpr (by
          rw [← hpre, Set.mem_preimage, Equiv.apply_symm_apply]; exact q.2)⟩
        left_inv := fun p ↦ Subtype.ext ((msrNodePerm σ).symm_apply_apply p.1)
        right_inv := fun q ↦ Subtype.ext ((msrNodePerm σ).apply_symm_apply q.1) }
    rw [injective_iff_map_eq_zero] at hsub_inj ⊢; intro x hx
    let x' : Ffin' × Fin (2 ^ w) → F := fun (p, b) ↦ x (eF p, msrBitPermEquiv σ.symm b)
    have hx' : (msrParityMatrix w (canonCountZ z) (msrPermuteLam σ lam)).submatrix id
        (fun p : Ffin' × Fin (2 ^ w) ↦ (p.1.1, p.2)) *ᵥ x' = 0 := by
      ext ⟨a, k⟩; have hrow := congrFun hx (msrBitPermEquiv σ.symm a, finCongr hcnt' k)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
        msrParityMatrix_apply, Pi.zero_apply] at hrow ⊢
      let eCol := eF.prodCongr (msrBitPermEquiv σ.symm)
      have hcomp := eCol.sum_comp fun qb ↦
        msrBlockVec w r lam qb.1.1 (msrBitPermEquiv σ.symm a) qb.2 (finCongr hcnt' k) * x qb
      rw [hrow] at hcomp; rw [← hcomp]; refine Finset.sum_congr rfl fun ⟨p, b⟩ _ ↦ ?_
      have hperm := congrFun (msrBlockVec_permute r σ lam p.1 a b) (finCongr hcnt' k)
      have hcast : msrBlockVec w (canonCountZ z) (msrPermuteLam σ lam) p.1 a b k =
          msrBlockVec w r (msrPermuteLam σ lam) p.1 a b (finCongr hcnt' k) := by
        simp [msrBlockVec_apply]
      dsimp only [x', eCol, Equiv.prodCongr_apply, Prod.map_apply]; rw [hcast, hperm]; rfl
    have hx'0 := hsub_inj x' hx'; ext ⟨q, b⟩
    have hq := congrFun hx'0 (eF.symm q, msrBitPermEquiv σ b)
    simp only [x', eF.apply_symm_apply, Pi.zero_apply] at hq
    rwa [← msrBitPermEquiv_symm, Equiv.symm_apply_apply] at hq
  · rw [Fintype.card_fin]; omega
  · simp only [Fintype.card_prod, Fintype.card_fin]; rw [Nat.sub_sub_self hr, mul_comm]

/-- MDS property for `msrCodeN` when `3 ∣ n` and `k ≤ n`. -/
theorem isMDSArrayCode_msrCodeN {F : Type*} [Field F] {n k : ℕ} (hn : 3 ∣ n) (hk : k ≤ n)
    {lam : Fin (2 * n) → F} (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin (n / 3),
      msrGamma (lam ∘ finCongr (by have := Nat.mul_div_cancel' hn; omega)) i false ≠
        msrGamma (lam ∘ finCongr (by have := Nat.mul_div_cancel' hn; omega)) i true) :
    IsMDSArrayCode (msrCodeN hn (n - k) lam) k := by
  have hdiv : 3 * (n / 3) = n := Nat.mul_div_cancel' hn
  have hmds := isMDSArrayCode_msrCode (w := n / 3) (r := n - k) (by omega)
    (hlam.comp (finCongr _).injective) hγ
  rw [show 3 * (n / 3) - (n - k) = k by omega] at hmds
  rwa [msrCodeN_def, arrayReindex_def, isMDSArrayCode_map_arrayEquiv]

/-- MDS property for `msrShortenedCode` for arbitrary `n` and `k ≤ n`, via shortening and node
relabeling. -/
theorem isMDSArrayCode_msrShortenedCode {F : Type*} [Field F] {n k : ℕ} (hk : k ≤ n)
    {lam : Fin (6 * ((n + 2) / 3)) → F} (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin ((n + 2) / 3), msrGamma lam i false ≠ msrGamma lam i true) :
    IsMDSArrayCode (msrShortenedCode n (n - k) lam) k := by
  classical
  have hmds := isMDSArrayCode_msrCode (w := (n + 2) / 3) (r := n - k) (by omega) hlam hγ
  have hsh : IsMDSArrayCode
      (arrayShorten (msrCode ((n + 2) / 3) (n - k) lam) {j : Fin (3 * ((n + 2) / 3)) | j.1 < n})
      k := by
    refine hmds.arrayShorten ?_; rw [ncard_compl_lt_ceil_three]; omega
  rwa [msrShortenedCode_def, arrayReindex_def, isMDSArrayCode_map_arrayEquiv]

/-- MDS property for the hybrid parity-check code `hybridCode w r s lam μ coeff`, showing it is a
`(3 * w + s, 3 * w + s - r)` MDS array code whenever `lam` and `μ` are injective with disjoint
ranges, `γ_{6i+1} ≠ γ_{6i+2}`, and all `coeff j ≠ 0`. -/
theorem isMDSArrayCode_hybridCode {F : Type*} [Field F] {w r s : ℕ} (hr : r ≤ 3 * w + s)
    {lam : Fin (6 * w) → F} {μ coeff : Fin s → F}
    (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin w, msrGamma lam i false ≠ msrGamma lam i true)
    (hμ : Function.Injective μ) (hcoeff : ∀ j : Fin s, coeff j ≠ 0)
    (hdisj : Disjoint (Set.range μ) (Set.range lam)) :
    IsMDSArrayCode (hybridCode w r s lam μ coeff) (3 * w + s - r) := by
  classical
  rw [hybridCode_def,
    isMDSArrayCode_iff_arrayCheckedBy_submatrix_injective (k := 3 * w + s - r)]
  · intro Ffin hFfin
    have hFr : Ffin.card = r := by simp only [Fintype.card_sum, Fintype.card_fin] at hFfin; omega
    let FL : Finset (Fin (3 * w)) := Finset.univ.filter fun p ↦ Sum.inl p ∈ Ffin
    let FR : Finset (Fin s) := Finset.univ.filter fun j ↦ Sum.inr j ∈ Ffin
    let eL : Fin FL.card ≃ FL := (FL.orderIsoOfFin rfl).toEquiv
    let eR : Fin FR.card ≃ FR := (FR.orderIsoOfFin rfl).toEquiv
    let u : Fin FL.card → Fin (3 * w) := fun t ↦ (eL t).1
    let v : Fin FR.card → Fin s := fun j ↦ (eR j).1
    have hv_inj : Function.Injective v := Subtype.val_injective.comp eR.injective
    let eSplit : Fin FL.card ⊕ Fin FR.card ≃ Ffin :=
      { toFun := fun q ↦ match q with
          | Sum.inl t => ⟨Sum.inl (u t), (Finset.mem_filter.mp (eL t).2).2⟩
          | Sum.inr j => ⟨Sum.inr (v j), (Finset.mem_filter.mp (eR j).2).2⟩
        invFun := fun x ↦ match hx : x.1 with
          | Sum.inl p => Sum.inl (eL.symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [← hx]; exact x.2⟩⟩)
          | Sum.inr j => Sum.inr (eR.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [← hx]; exact x.2⟩⟩)
        left_inv := fun q ↦ by rcases q with t | j <;> simp [u, v]
        right_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with p | j
          · exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val (eL.apply_symm_apply _)))
          · exact Subtype.ext (congrArg Sum.inr (congrArg Subtype.val (eR.apply_symm_apply _))) }
    have hcard : FL.card + FR.card = r := by
      simpa [Fintype.card_sum, Fintype.card_coe, hFr] using Fintype.card_congr eSplit
    have hFL_le : FL.card ≤ 3 * w := by simpa using Finset.card_le_univ FL
    have hFL_inj : Function.Injective ((msrParityMatrix w FL.card lam).submatrix id
        (fun p : FL × Fin (2 ^ w) ↦ (p.1.1, p.2))).mulVecLin := by
      have hmds := isMDSArrayCode_msrCode hFL_le hlam hγ
      rw [msrCode_def, isMDSArrayCode_iff_arrayCheckedBy_submatrix_injective
        (k := 3 * w - FL.card)] at hmds
      · exact hmds FL (by rw [Fintype.card_fin]; omega)
      · rw [Fintype.card_fin]; omega
      · simp only [Fintype.card_prod, Fintype.card_fin]; rw [Nat.sub_sub_self hFL_le, mul_comm]
    have hprev : ∀ y₀ : Fin FL.card × Fin (2 ^ w) → F,
        msrSubmatrix w FL.card FL.card lam u *ᵥ y₀ = 0 → y₀ = 0 := by
      intro y₀ hy₀; let x₀ : FL × Fin (2 ^ w) → F := fun (p, b) ↦ y₀ (eL.symm p, b)
      have hx₀ : (msrParityMatrix w FL.card lam).submatrix id
          (fun p : FL × Fin (2 ^ w) ↦ (p.1.1, p.2)) *ᵥ x₀ = 0 := by
        ext ⟨a, l⟩; have hrow := congrFun hy₀ (a, l)
        simp only [Matrix.mulVec, dotProduct, msrSubmatrix_apply, Matrix.submatrix_apply, id_eq,
          msrParityMatrix_apply, Pi.zero_apply] at hrow ⊢
        have h1 := ((eL.prodCongr (Equiv.refl (Fin (2 ^ w)))).sum_comp
          fun pb ↦ msrBlockVec w FL.card lam pb.1.1 a pb.2 l * x₀ pb).symm
        have h2 : (∑ i : Fin FL.card × Fin (2 ^ w), msrBlockVec w FL.card lam
              ((eL.prodCongr (Equiv.refl (Fin (2 ^ w)))) i).1.1 a
              ((eL.prodCongr (Equiv.refl (Fin (2 ^ w)))) i).2 l *
              x₀ ((eL.prodCongr (Equiv.refl (Fin (2 ^ w)))) i)) =
            ∑ i, msrBlockVec w FL.card lam (u i.1) a i.2 l * y₀ i :=
          Finset.sum_congr rfl fun ⟨t, b⟩ _ ↦ by simp [x₀, u]
        exact h1.trans (h2.trans hrow)
      rw [injective_iff_map_eq_zero] at hFL_inj
      have hx₀0 := hFL_inj x₀ hx₀; ext ⟨t, b⟩; simpa [x₀] using congrFun hx₀0 (eL t, b)
    have hhyb := hybridSubmatrix_mulVec_eq_zero_snoc_tail (hh := hcard.symm) hprev
      (hμ.comp hv_inj) (fun j ↦ hcoeff (v j)) fun t j ↦
        msrActivePoints_of_forall_ne (u t) fun g hg ↦
          Set.disjoint_left.mp hdisj ⟨v j, rfl⟩ ⟨g, hg⟩
    rw [injective_iff_map_eq_zero]
    intro x hx
    let y : (Fin FL.card ⊕ Fin FR.card) × Fin (2 ^ w) → F := fun (q, b) ↦ x (eSplit q, b)
    have hy : hybridSubmatrix w r FL.card FR.card lam u (fun j ↦ μ (v j))
        (fun j ↦ coeff (v j)) *ᵥ y = 0 := by
      ext ⟨a, l⟩
      have hrow := congrFun hx (a, l)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
        Pi.zero_apply] at hrow ⊢
      have hcomp := (eSplit.prodCongr (Equiv.refl (Fin (2 ^ w)))).sum_comp fun pb ↦
        hybridParityMatrix w r s lam μ coeff (a, l) (pb.1.1, pb.2) * x pb
      rw [hrow] at hcomp; rw [← hcomp]
      refine Finset.sum_congr rfl fun ⟨q, b⟩ _ ↦ ?_; rcases q with t | j <;> simp [y, eSplit]
    have hy0 := hhyb y hy; ext ⟨q, b⟩; simpa [y] using congrFun hy0 (eSplit.symm q, b)
  · simp only [Fintype.card_sum, Fintype.card_fin]; exact Nat.sub_le _ _
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    rw [Nat.sub_sub_self hr, mul_comm]

end MDSProperty

end Papers.arxiv_2208_04159
