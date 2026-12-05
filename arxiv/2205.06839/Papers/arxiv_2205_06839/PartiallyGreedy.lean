module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, "On Weighted Greedy-type
   Bases", arXiv:2205.06839 (v1), https://arxiv.org/abs/2205.06839. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06839.C0Criteria
import Mathlib.Tactic.TFAE

/-!
# `ω`-Partially Greedy Bases and Sequence-Weight Sharpness

Basic implications between `ω`-greedy, `ω`-almost greedy, and `ω`-partially greedy bases,
quantitative and qualitative characterizations of `ω`-partially greedy bases (`ω`-PSLC,
`ω`-superconservativeness, and `ω`-conservativeness), reduction of `0 < inf s n` sequential
partial greediness to unweighted partial greediness, and sharpness via `s n = 2 ^ (-(n + 1))`
in Lean with standard axioms.

## Main declarations

- Basic implications: `IsOmegaGreedyWith.isOmegaAlmostGreedyWith`,
  `IsOmegaAlmostGreedyWith.isOmegaPartiallyGreedyWith`.
- Theorem 5.3:
  `IsOmegaPartiallyGreedyWith.isSuppressionQuasiGreedyWith_and_isOmegaPSLCWith`,
  `IsOmegaPartiallyGreedyWith.of_suppressionQuasiGreedy_and_omegaPSLC`.
- Theorem 5.5: `isOmegaPartiallyGreedy_tfae`.
- Theorem 5.6: `isPartiallyGreedy_of_isSeqPartiallyGreedy_pos_iInf`.
- Remark 5.8: `halfSeqWeight`, `halfSeqWeight_def`, `isSeqWeight_halfSeqWeight`,
  `iInf_halfSeqWeight_eq_zero`, `isOmegaConservativeWith_halfSeqWeight_one`,
  `isSeqPartiallyGreedy_halfSeqWeight_of_isQuasiGreedy`.

## Source correspondence

Corresponds to Section 5 (lines 566–648) of `main.tex`:
- Theorem 5.3 (`\label{m9}`, lines 588–598):
  `IsOmegaPartiallyGreedyWith.isSuppressionQuasiGreedyWith_and_isOmegaPSLCWith`,
  `IsOmegaPartiallyGreedyWith.of_suppressionQuasiGreedy_and_omegaPSLC`.
- Theorem 5.5 (`\label{m20}`, lines 610–618): `isOmegaPartiallyGreedy_tfae`.
- Theorem 5.6 (`\label{m-1}`, lines 622–632):
  `isPartiallyGreedy_of_isSeqPartiallyGreedy_pos_iInf`.
- Remark 5.8 (lines 645–647): `halfSeqWeight`, `halfSeqWeight_def`,
  `isSeqWeight_halfSeqWeight`, `iInf_halfSeqWeight_eq_zero`,
  `isOmegaConservativeWith_halfSeqWeight_one`,
  `isSeqPartiallyGreedy_halfSeqWeight_of_isQuasiGreedy`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Finset Function Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_06839

/-! ### Section 1: Basic implications among `ω`-greedy-type bases -/

section BasicImplications

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Every `C`-`ω`-greedy basis is `C`-`ω`-almost greedy. -/
theorem IsOmegaGreedyWith.isOmegaAlmostGreedyWith {b : SchauderBasis 𝕜 X}
    {ω : Set ℕ → ℝ≥0∞} {C : ℝ} (hg : IsOmegaGreedyWith b ω C) :
    IsOmegaAlmostGreedyWith b ω C := by
  have hg' := (isOmegaGreedyWith_iff b ω C).mp hg
  refine (isOmegaAlmostGreedyWith_iff b ω C).mpr ⟨hg'.1, fun x m A hA ↦ ?_⟩
  have hle : omegaSigmaError b ω A x ≤ omegaProjSigmaError b ω A x := by
    rw [omegaSigmaError_def, omegaProjSigmaError_def]
    refine le_csInf ⟨‖x - finsetProj b A x‖, A, by simp, rfl⟩ fun _ ⟨B, hw, hr⟩ ↦ ?_
    refine csInf_le ⟨0, fun _ ⟨_, _, _, hr'⟩ ↦ hr' ▸ norm_nonneg _⟩
      ⟨B, fun n ↦ b.coord n x, hw, ?_⟩
    rwa [← finsetProj_apply]
  exact (hg'.2 x m A hA).trans (mul_le_mul_of_nonneg_left hle (zero_le_one.trans hg'.1))

/-- Every `C`-`ω`-almost greedy basis is `C`-`ω`-partially greedy. -/
theorem IsOmegaAlmostGreedyWith.isOmegaPartiallyGreedyWith {b : SchauderBasis 𝕜 X}
    {ω : Set ℕ → ℝ≥0∞} {C : ℝ} (hag : IsOmegaAlmostGreedyWith b ω C) (hω : IsSetWeight ω) :
    IsOmegaPartiallyGreedyWith b ω C := by
  have hω' := (isSetWeight_iff ω).mp hω
  have hag' := (isOmegaAlmostGreedyWith_iff b ω C).mp hag
  refine (isOmegaPartiallyGreedyWith_iff b ω C).mpr ⟨hag'.1, fun x m A hA ↦ ?_⟩
  have hle : omegaProjSigmaError b ω A x ≤ omegaPartialSigmaError b ω A x := by
    rw [omegaProjSigmaError_def, omegaPartialSigmaError_def]
    refine le_csInf ⟨‖x‖, 0, by simp [hω'.1], by simp⟩ fun _ ⟨k, hw, hr⟩ ↦ ?_
    refine csInf_le ⟨0, fun _ ⟨_, _, hr'⟩ ↦ hr' ▸ norm_nonneg _⟩ ⟨Finset.range k, hw, ?_⟩
    rwa [← proj_eq_finsetProj_range]
  exact (hag'.2 x m A hA).trans (mul_le_mul_of_nonneg_left hle (zero_le_one.trans hag'.1))

end BasicImplications

/-! ### Section 2: Theorem 5.3 — Quantitative PSLC characterization -/

section Theorem53

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Theorem 5.3 (1)**: every `C`-`ω`-partially greedy basis is `C`-suppression
quasi-greedy and `C`-`ω`-PSLC. -/
theorem IsOmegaPartiallyGreedyWith.isSuppressionQuasiGreedyWith_and_isOmegaPSLCWith
    (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω) {C : ℝ}
    (hpg : IsOmegaPartiallyGreedyWith b ω C) :
    IsSuppressionQuasiGreedyWith b C ∧ IsOmegaPSLCWith b ω C := by
  classical
  have hω' := (isSetWeight_iff ω).mp hω
  have hpg' := (isOmegaPartiallyGreedyWith_iff b ω C).mp hpg
  refine ⟨(isSuppressionQuasiGreedyWith_iff b C).mpr ⟨hpg'.1, fun x m A hAg ↦ ?_⟩,
    (isOmegaPSLCWith_iff b ω C).mpr ⟨hpg'.1, fun x A B ε δ hx hw hAx hlt hBx hε hδ ↦ ?_⟩⟩
  · have hsig : omegaPartialSigmaError b ω A x ≤ ‖x‖ := by
      rw [omegaPartialSigmaError_def]
      exact csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩
        ⟨0, by simp [hω'.1], by simp⟩
    exact (hpg'.2 x m A hAg).trans (mul_le_mul_of_nonneg_left hsig (zero_le_one.trans hpg'.1))
  · let k : ℕ := if hAne : A.Nonempty then A.max' hAne + 1 else 0
    let D : Finset ℕ := Finset.range k \ A
    let G : Finset ℕ := D ∪ B
    let y : X := x + signedIndicatorVec b ε A + indicatorVec b D + signedIndicatorVec b δ B
    have hAk : A ⊆ Finset.range k := fun a ha ↦ by
      have hAne : A.Nonempty := ⟨a, ha⟩
      dsimp only [k]
      rw [dite_eq_left hAne, Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_max' A a ha)
    have hkx : ∀ i < k, b.coord i x = 0 := fun i hi ↦ by
      by_cases hAne : A.Nonempty
      · have hik : i ≤ A.max' hAne := by
          dsimp only [k] at hi
          rw [dite_eq_left hAne] at hi
          omega
        by_contra hne
        have hlt_x := hAx (A.max' hAne) (Finset.max'_mem A hAne) i ((mem_supp b).mpr hne)
        omega
      · dsimp only [k] at hi
        rw [dite_eq_right hAne] at hi
        omega
    have hkB : ∀ j ∈ B, k ≤ j := fun j hj ↦ by
      by_cases hAne : A.Nonempty
      · dsimp only [k]
        rw [dite_eq_left hAne]
        exact (GreedyBasis.finsetLt_iff A B).mp hlt (A.max' hAne) (Finset.max'_mem A hAne) j hj
      · dsimp only [k]
        rw [dite_eq_right hAne]
        exact Nat.zero_le j
    have hDB : Disjoint D B := Finset.disjoint_left.mpr fun n hnD hnB ↦
      Nat.not_le_of_lt (Finset.mem_range.mp (Finset.mem_sdiff.mp hnD).1) (hkB n hnB)
    have hAB : Disjoint A B := Finset.disjoint_left.mpr fun a ha hb ↦
      Nat.lt_irrefl a ((GreedyBasis.finsetLt_iff A B).mp hlt a ha a hb)
    have hAD : Disjoint A D := disjoint_sdiff_self_right
    have hBx_coord : ∀ n ∈ B, b.coord n x = 0 := fun n hnB ↦ by
      by_contra hne
      exact Set.disjoint_left.mp hBx (Finset.mem_coe.mpr hnB) ((mem_supp b).mpr hne)
    have hy_coord : ∀ n : ℕ,
        b.coord n y = b.coord n x + (if n ∈ A then ε n else 0) +
          (if n ∈ D then 1 else 0) + (if n ∈ B then δ n else 0) := by
      intro n
      dsimp only [y]
      rw [map_add, map_add, map_add, signedIndicatorVec_def, indicatorVec_def,
        signedIndicatorVec_def, map_sum, map_sum, map_sum]
      have hA : ∑ i ∈ A, b.coord n (ε i • b i) = if n ∈ A then ε n else 0 := by
        simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq]
      have hD : ∑ i ∈ D, b.coord n (b i) = if n ∈ D then (1 : 𝕜) else 0 := by
        split_ifs with hn
        · rw [Finset.sum_eq_single n]
          · simp [b.ortho]
          · intro i _ hne; simp [b.ortho, hne.symm]
          · intro hnot; exact False.elim (hnot hn)
        · exact Finset.sum_eq_zero fun i hi ↦ by
            simp [b.ortho, (ne_of_mem_of_not_mem hi hn).symm]
      have hB : ∑ i ∈ B, b.coord n (δ i • b i) = if n ∈ B then δ n else 0 := by
        simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq]
      rw [hA, hD, hB]
    have hGg : IsGreedySet b y G.card G := by
      refine (isGreedySet_iff b y G.card G).mpr ⟨rfl, fun n hnG j hjG ↦ ?_⟩
      have hny : ‖b.coord n y‖ = 1 := by
        rw [hy_coord n]
        rcases Finset.mem_union.mp hnG with hnD | hnB
        · have hnk : n < k := Finset.mem_range.mp (Finset.mem_sdiff.mp hnD).1
          have hnA : n ∉ A := (Finset.mem_sdiff.mp hnD).2
          have hnB : n ∉ B := Finset.disjoint_left.mp hDB hnD
          rw [hkx n hnk, ite_eq_right hnA, ite_eq_left hnD, ite_eq_right hnB]
          simp
        · have hnD : n ∉ D := Finset.disjoint_right.mp hDB hnB
          have hnA : n ∉ A := Finset.disjoint_right.mp hAB hnB
          rw [hBx_coord n hnB, ite_eq_right hnA, ite_eq_right hnD, ite_eq_left hnB,
            zero_add, zero_add, zero_add]
          exact (isSignSeq_iff δ).mp hδ n
      have hjD : j ∉ D := fun hj ↦ hjG (Finset.mem_union_left B hj)
      have hjB : j ∉ B := fun hj ↦ hjG (Finset.mem_union_right D hj)
      rw [hny, hy_coord j, ite_eq_right hjD, ite_eq_right hjB, add_zero, add_zero]
      by_cases hjA : j ∈ A
      · have hjk : j < k := Finset.mem_range.mp (hAk hjA)
        rw [hkx j hjk, zero_add, ite_eq_left hjA]
        exact ((isSignSeq_iff ε).mp hε j).le
      · rw [ite_eq_right hjA, add_zero]
        exact (coordSupNorm_le_iff hb).mp hx j
    have hprojD : finsetProj b D y = indicatorVec b D := by
      rw [finsetProj_apply, indicatorVec_def]
      refine Finset.sum_congr rfl fun n hnD ↦ ?_
      have hnk : n < k := Finset.mem_range.mp (Finset.mem_sdiff.mp hnD).1
      have hnA : n ∉ A := (Finset.mem_sdiff.mp hnD).2
      have hnB : n ∉ B := Finset.disjoint_left.mp hDB hnD
      rw [hy_coord n, hkx n hnk, ite_eq_right hnA, ite_eq_left hnD, ite_eq_right hnB]
      simp
    have hprojB : finsetProj b B y = signedIndicatorVec b δ B := by
      rw [finsetProj_apply, signedIndicatorVec_def]
      refine Finset.sum_congr rfl fun n hnB ↦ ?_
      have hnD : n ∉ D := Finset.disjoint_right.mp hDB hnB
      have hnA : n ∉ A := Finset.disjoint_right.mp hAB hnB
      rw [hy_coord n, hBx_coord n hnB, ite_eq_right hnA, ite_eq_right hnD, ite_eq_left hnB,
        zero_add, zero_add, zero_add]
    have hprojA : finsetProj b A y = signedIndicatorVec b ε A := by
      rw [finsetProj_apply, signedIndicatorVec_def]
      refine Finset.sum_congr rfl fun n hnA ↦ ?_
      have hnk : n < k := Finset.mem_range.mp (hAk hnA)
      have hnD : n ∉ D := Finset.disjoint_left.mp hAD hnA
      have hnB : n ∉ B := Finset.disjoint_left.mp hAB hnA
      rw [hy_coord n, hkx n hnk, ite_eq_left hnA, ite_eq_right hnD, ite_eq_right hnB,
        zero_add, add_zero, add_zero]
    have hyG : y - finsetProj b G y = x + signedIndicatorVec b ε A := by
      dsimp only [G]
      rw [finsetProj_union b hDB, hprojD, hprojB]
      dsimp only [y]
      abel
    have hyk : y - b.proj k y = x + signedIndicatorVec b δ B := by
      have hrange_eq : Finset.range k = A ∪ D := (Finset.union_sdiff_of_subset hAk).symm
      rw [proj_eq_finsetProj_range, hrange_eq, finsetProj_union b hAD, hprojA, hprojD]
      dsimp only [y]
      abel
    have hrange_sdiff : Finset.range k \ G = A := by
      ext n
      simp only [Finset.mem_sdiff, Finset.mem_union, D, G]
      constructor
      · rintro ⟨hnk, hnnot⟩
        by_contra hnA
        exact hnnot (Or.inl ⟨hnk, hnA⟩)
      · intro hnA
        exact ⟨hAk hnA, fun h ↦ by
          rcases h with ⟨_, hnA'⟩ | hnB
          · exact hnA' hnA
          · exact Finset.disjoint_left.mp hAB hnA hnB⟩
    have hG_sdiff : G \ Finset.range k = B := by
      ext n
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_range, D, G]
      constructor
      · rintro ⟨hnDB, hnk⟩
        rcases hnDB with ⟨hnk', _⟩ | hnB
        · exact False.elim (hnk hnk')
        · exact hnB
      · intro hnB
        exact ⟨Or.inr hnB, not_lt.mpr (hkB n hnB)⟩
    have hsig : omegaPartialSigmaError b ω G y ≤ ‖x + signedIndicatorVec b δ B‖ := by
      rw [omegaPartialSigmaError_def]
      refine csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨k, ?_, ?_⟩
      · rwa [hrange_sdiff, hG_sdiff]
      · rw [hyk]
    calc ‖x + signedIndicatorVec b ε A‖ = ‖y - finsetProj b G y‖ := by rw [hyG]
      _ ≤ C * omegaPartialSigmaError b ω G y := hpg'.2 y G.card G hGg
      _ ≤ C * ‖x + signedIndicatorVec b δ B‖ :=
          mul_le_mul_of_nonneg_left hsig (zero_le_one.trans hpg'.1)

/-- **Theorem 5.3 (2)**: if `b` is `C_ℓ`-suppression quasi-greedy and
`C_pl`-`ω`-PSLC, then `b` is `(C_ℓ * C_pl)`-`ω`-partially greedy. -/
theorem IsOmegaPartiallyGreedyWith.of_suppressionQuasiGreedy_and_omegaPSLC
    (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω) {C_ℓ C_pl : ℝ}
    (hq : IsSuppressionQuasiGreedyWith b C_ℓ) (hpslc : IsOmegaPSLCWith b ω C_pl) :
    IsOmegaPartiallyGreedyWith b ω (C_ℓ * C_pl) := by
  classical
  have hω' := (isSetWeight_iff ω).mp hω
  have hq' := (isSuppressionQuasiGreedyWith_iff b C_ℓ).mp hq
  have hpslc' := (isOmegaPSLCWith_iff b ω C_pl).mp hpslc
  have hprod1 : 1 ≤ C_ℓ * C_pl := one_le_mul_of_one_le_of_one_le hq'.1 hpslc'.1
  have hprod_pos : 0 < C_ℓ * C_pl := zero_lt_one.trans_le hprod1
  have hCpl0 : 0 ≤ C_pl := zero_le_one.trans hpslc'.1
  refine (isOmegaPartiallyGreedyWith_iff b ω (C_ℓ * C_pl)).mpr ⟨hprod1, fun x m A hAg ↦ ?_⟩
  have hAg' := (isGreedySet_iff b x m A).mp hAg
  rw [mul_comm (C_ℓ * C_pl), ← div_le_iff₀ hprod_pos, omegaPartialSigmaError_def]
  refine le_csInf ⟨‖x‖, 0, by simp [hω'.1], by simp⟩ fun _ ⟨k, hw, hr⟩ ↦ ?_
  rw [hr, div_le_iff₀ hprod_pos, mul_comm _ (C_ℓ * C_pl)]
  let R : Finset ℕ := Finset.range k
  change ω (↑(R \ A) : Set ℕ) ≤ ω (↑(A \ R) : Set ℕ) at hw
  by_cases hAR : (A \ R).Nonempty
  · have hAne : A.Nonempty := hAR.mono Finset.sdiff_subset
    let α : ℝ := A.inf' hAne (fun n ↦ ‖b.coord n x‖)
    have hα0 : 0 ≤ α := (Finset.le_inf'_iff hAne _).mpr fun n _ ↦ norm_nonneg _
    have hα_out : ∀ j ∉ A, ‖b.coord j x‖ ≤ α := fun j hjA ↦
      (Finset.le_inf'_iff hAne _).mpr fun n hnA ↦ hAg'.2 n hnA j hjA
    by_cases hα_eq : α = 0
    · have hsupp : supp b x ⊆ (A : Set ℕ) := fun j hj ↦ by
        rw [Finset.mem_coe]
        by_contra hjA
        have hle := hα_out j hjA
        rw [hα_eq] at hle
        exact (mem_supp b).mp hj (norm_le_zero_iff.mp hle)
      have hfix : finsetProj b A x = x := (supp_subset_iff_eq_finsetProj b x A).mp hsupp
      rw [hfix, sub_self, norm_zero]
      exact mul_nonneg hprod_pos.le (norm_nonneg _)
    · have hα : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα_eq)
      let u : X := x - b.proj k x
      let z : X := ((α⁻¹ : ℝ) : 𝕜) • (x - finsetProj b A x)
      let z' : X := z - finsetProj b (R \ A) z
      let ε : ℕ → 𝕜 := fun n ↦ scalarSign (b.coord n x)
      have hε : IsSignSeq ε := (isSignSeq_iff ε).mpr fun n ↦ norm_scalarSign _
      have hz_coord : ∀ n : ℕ,
          b.coord n z = if n ∈ A then 0 else ((α⁻¹ : ℝ) : 𝕜) * b.coord n x := by
        intro n
        dsimp only [z]
        rw [map_smul, map_sub, finsetProj_apply, map_sum, smul_eq_mul]
        have hsum : ∑ i ∈ A, b.coord n (b.coord i x • b i) =
            if n ∈ A then b.coord n x else 0 := by
          simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq]
        rw [hsum]
        split_ifs <;> ring
      have hz'_coord : ∀ n : ℕ,
          b.coord n z' = if n ∈ A ∪ R then 0 else ((α⁻¹ : ℝ) : 𝕜) * b.coord n x := by
        intro n
        dsimp only [z']
        rw [map_sub, finsetProj_apply, map_sum]
        have hsum : ∑ i ∈ R \ A, b.coord n (b.coord i z • b i) =
            if n ∈ R \ A then b.coord n z else 0 := by
          simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq]
        rw [hsum, hz_coord n]
        by_cases hnA : n ∈ A <;> by_cases hnR : n ∈ R <;> simp [hnA, hnR]
      have hz'_sup : coordSupNorm b z' ≤ 1 := by
        refine (coordSupNorm_le_iff hb).mpr fun n ↦ ?_
        rw [hz'_coord n]
        split_ifs with hnAR
        · simp
        · have hnA : n ∉ A := fun hnA ↦ hnAR (Finset.mem_union_left R hnA)
          rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hα)]
          calc α⁻¹ * ‖b.coord n x‖ ≤ α⁻¹ * α :=
                mul_le_mul_of_nonneg_left (hα_out n hnA) (inv_nonneg.mpr hα.le)
            _ = 1 := inv_mul_cancel₀ hα.ne'
      have hz'_Ax : ∀ a ∈ R \ A, ∀ n ∈ supp b z', a < n := by
        intro a ha n hn
        have hak : a < k := Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1
        have hnot : n ∉ A ∪ R := by
          intro hmem
          have h0 : b.coord n z' = 0 := by rw [hz'_coord n, ite_eq_left hmem]
          exact (mem_supp b).mp hn h0
        have hnk : k ≤ n := Nat.not_lt.mp (fun hlt ↦ hnot (Finset.mem_union_right A
          (Finset.mem_range.mpr hlt)))
        exact hak.trans_le hnk
      have hlt : GreedyBasis.FinsetLt (R \ A) (A \ R) :=
        (GreedyBasis.finsetLt_iff (R \ A) (A \ R)).mpr fun a ha c hc ↦ by
          have hak : a < k := Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1
          have hck : k ≤ c := Nat.not_lt.mp (fun hlt ↦ (Finset.mem_sdiff.mp hc).2
            (Finset.mem_range.mpr hlt))
          exact hak.trans_le hck
      have hz'_Bx : Disjoint (↑(A \ R) : Set ℕ) (supp b z') :=
        Set.disjoint_left.mpr fun n hnAR hn_supp ↦ by
          have hnA : n ∈ A := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hnAR)).1
          have h0 : b.coord n z' = 0 := by
            rw [hz'_coord n, ite_eq_left (Finset.mem_union_left R hnA)]
          exact (mem_supp b).mp hn_supp h0
      have hz_bound : ‖z‖ ≤ C_pl * ‖z' + signedIndicatorVec b ε (A \ R)‖ := by
        have hz_split : z = z' + ∑ n ∈ R \ A, b.coord n z • b n := by
          dsimp only [z']
          rw [← finsetProj_apply, sub_add_cancel]
        rw [hz_split]
        refine norm_add_sum_le_of_sup_signedIndicator b z' (R \ A) (fun n ↦ b.coord n z)
          (fun n hn ↦ ?_) fun δ hδ ↦ ?_
        · have hnA : n ∉ A := (Finset.mem_sdiff.mp hn).2
          rw [hz_coord n, ite_eq_right hnA, norm_mul, RCLike.norm_ofReal,
            abs_of_pos (inv_pos.mpr hα)]
          calc α⁻¹ * ‖b.coord n x‖ ≤ α⁻¹ * α :=
                mul_le_mul_of_nonneg_left (hα_out n hnA) (inv_nonneg.mpr hα.le)
            _ = 1 := inv_mul_cancel₀ hα.ne'
        · exact hpslc'.2 z' (R \ A) (A \ R) δ ε hz'_sup hw hz'_Ax hlt hz'_Bx hδ hε
      let w : X := ((α : ℝ) : 𝕜) • (z' + signedIndicatorVec b ε (A \ R))
      have hw_coord : ∀ n : ℕ, b.coord n w =
          if n ∈ R then 0 else if n ∈ A then ((α : ℝ) : 𝕜) * ε n else b.coord n x := by
        intro n
        dsimp only [w]
        rw [map_smul, map_add, signedIndicatorVec_def, map_sum, hz'_coord n, smul_eq_mul]
        have hsum : ∑ i ∈ A \ R, b.coord n (ε i • b i) = if n ∈ A \ R then ε n else 0 := by
          simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq]
        rw [hsum]
        by_cases hnR : n ∈ R
        · have hnAR : n ∈ A ∪ R := Finset.mem_union_right A hnR
          have hndiff : n ∉ A \ R := fun h ↦ (Finset.mem_sdiff.mp h).2 hnR
          rw [ite_eq_left hnR, ite_eq_left hnAR, ite_eq_right hndiff, add_zero, mul_zero]
        · rw [ite_eq_right hnR]
          by_cases hnA : n ∈ A
          · have hnAR : n ∈ A ∪ R := Finset.mem_union_left R hnA
            have hndiff : n ∈ A \ R := Finset.mem_sdiff.mpr ⟨hnA, hnR⟩
            rw [ite_eq_left hnA, ite_eq_left hnAR, ite_eq_left hndiff, zero_add]
          · have hnAR : n ∉ A ∪ R := by simp [hnA, hnR]
            have hndiff : n ∉ A \ R := fun h ↦ hnA (Finset.mem_sdiff.mp h).1
            rw [ite_eq_right hnA, ite_eq_right hnAR, ite_eq_right hndiff, add_zero,
              ← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hα.ne', RCLike.ofReal_one,
              one_mul]
      have hu_coord : ∀ n : ℕ, b.coord n u = if n ∈ R then 0 else b.coord n x := by
        intro n
        dsimp only [u]
        rw [proj_eq_finsetProj_range, map_sub, finsetProj_apply, map_sum]
        have hsum : ∑ i ∈ R, b.coord n (b.coord i x • b i) =
            if n ∈ R then b.coord n x else 0 := by
          simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq]
        rw [hsum]
        split_ifs <;> ring
      have hw_trunc : w = truncOp b hb α hα u := by
        have hlim₁ : Tendsto (fun N : ℕ ↦ b.proj N w) atTop (𝓝 w) := b.tendsto_proj w
        have hlim₂ : Tendsto (fun N : ℕ ↦ b.proj N (truncOp b hb α hα u)) atTop
            (𝓝 (truncOp b hb α hα u)) := b.tendsto_proj _
        have hproj_eq : ∀ N : ℕ, b.proj N w = b.proj N (truncOp b hb α hα u) := by
          intro N
          rw [SchauderBasis.proj_apply, SchauderBasis.proj_apply]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          congr 1
          rw [coord_truncOp b hb hα u n, hw_coord n, hu_coord n]
          by_cases hnR : n ∈ R
          · rw [ite_eq_left hnR, ite_eq_left hnR, truncScalar_zero α hα.le]
          · rw [ite_eq_right hnR, ite_eq_right hnR]
            by_cases hnA : n ∈ A
            · rw [ite_eq_left hnA]
              have hα_le : α ≤ ‖b.coord n x‖ := Finset.inf'_le (fun j ↦ ‖b.coord j x‖) hnA
              by_cases hlt_n : α < ‖b.coord n x‖
              · rw [truncScalar_of_lt_norm hlt_n]
              · have heq : ‖b.coord n x‖ = α := le_antisymm (le_of_not_gt hlt_n) hα_le
                rw [truncScalar_of_norm_le (le_of_not_gt hlt_n)]
                dsimp only [ε]
                conv_rhs => rw [← scalarSign_mul_norm (b.coord n x), heq, mul_comm]
            · rw [ite_eq_right hnA]
              rw [truncScalar_of_norm_le (hα_out n hnA)]
        simp_rw [hproj_eq] at hlim₁
        exact tendsto_nhds_unique hlim₁ hlim₂
      have htrunc : ‖w‖ ≤ C_ℓ * ‖u‖ := by
        rw [hw_trunc]
        exact norm_truncOp_le b hb hq hα u
      have hlhs : α * ‖z‖ = ‖x - finsetProj b A x‖ := by
        dsimp only [z]
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hα), ← mul_assoc,
          mul_inv_cancel₀ hα.ne', one_mul]
      have hrhs : α * ‖z' + signedIndicatorVec b ε (A \ R)‖ = ‖w‖ := by
        dsimp only [w]
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hα]
      calc ‖x - finsetProj b A x‖ = α * ‖z‖ := hlhs.symm
        _ ≤ α * (C_pl * ‖z' + signedIndicatorVec b ε (A \ R)‖) :=
            mul_le_mul_of_nonneg_left hz_bound hα.le
        _ = C_pl * ‖w‖ := by rw [← hrhs]; ring
        _ ≤ C_pl * (C_ℓ * ‖u‖) := mul_le_mul_of_nonneg_left htrunc hCpl0
        _ = (C_ℓ * C_pl) * ‖x - b.proj k x‖ := by dsimp only [u]; ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hAR
    have hw0 : ω (↑(R \ A) : Set ℕ) ≤ 0 := by
      simpa only [hAR, Finset.coe_empty, hω'.1] using hw
    have hRA : R \ A = ∅ := by
      by_contra hne
      have hne_set : (↑(R \ A) : Set ℕ).Nonempty :=
        Finset.coe_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      exact not_lt_of_ge hw0 (hω'.2 _ hne_set)
    have h_eq : A = R := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hAR)
      (Finset.sdiff_eq_empty_iff_subset.mp hRA)
    rw [h_eq, ← proj_eq_finsetProj_range]
    exact le_mul_of_one_le_left (norm_nonneg _) hprod1

end Theorem53

/-! ### Section 3: Theorem 5.5 — TFAE characterization of `ω`-partially greedy -/

section Theorem55

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Theorem 5.5**: for a semi-normalized Schauder basis of a Banach space and
any set weight `ω`, the following are equivalent:
1. `b` is `ω`-partially greedy;
2. `b` is quasi-greedy and `ω`-PSLC;
3. `b` is quasi-greedy and `ω`-superconservative;
4. `b` is quasi-greedy and `ω`-conservative. -/
theorem isOmegaPartiallyGreedy_tfae (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω) :
    List.TFAE [IsOmegaPartiallyGreedy b ω,
      IsQuasiGreedy b ∧ IsOmegaPSLC b ω,
      IsQuasiGreedy b ∧ IsOmegaSuperConservative b ω,
      IsQuasiGreedy b ∧ IsOmegaConservative b ω] := by
  classical
  have hsupp0 : supp b (0 : X) = ∅ := by ext n; simp [mem_supp]
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨C, hpg⟩ := (isOmegaPartiallyGreedy_iff b ω).mp h
    obtain ⟨hq, hpslc⟩ := hpg.isSuppressionQuasiGreedyWith_and_isOmegaPSLCWith b hb hω
    exact ⟨(isQuasiGreedy_iff b).mpr ⟨C, hq⟩, (isOmegaPSLC_iff b ω).mpr ⟨C, hpslc⟩⟩
  tfae_have 2 → 1 := fun ⟨hq, hpslc⟩ ↦ by
    obtain ⟨C_ℓ, hq'⟩ := (isQuasiGreedy_iff b).mp hq
    obtain ⟨C_pl, hpslc'⟩ := (isOmegaPSLC_iff b ω).mp hpslc
    exact (isOmegaPartiallyGreedy_iff b ω).mpr ⟨C_ℓ * C_pl,
      IsOmegaPartiallyGreedyWith.of_suppressionQuasiGreedy_and_omegaPSLC b hb hω hq' hpslc'⟩
  tfae_have 2 → 3 := fun ⟨hq, hpslc⟩ ↦ by
    obtain ⟨C, hC⟩ := (isOmegaPSLC_iff b ω).mp hpslc
    have hC' := (isOmegaPSLCWith_iff b ω C).mp hC
    refine ⟨hq, (isOmegaSuperConservative_iff b ω).mpr ⟨C,
      (isOmegaSuperConservativeWith_iff b ω C).mpr
        ⟨hC'.1, fun A B ε δ hlt hw hε hδ ↦ ?_⟩⟩⟩
    simpa only [zero_add] using hC'.2 0 A B ε δ (by simp) hw
      (by simp [hsupp0]) hlt (by rw [hsupp0]; exact Set.disjoint_empty _) hε hδ
  tfae_have 3 → 4 := fun ⟨hq, hsc⟩ ↦ by
    obtain ⟨C, hC⟩ := (isOmegaSuperConservative_iff b ω).mp hsc
    have hC' := (isOmegaSuperConservativeWith_iff b ω C).mp hC
    refine ⟨hq, (isOmegaConservative_iff b ω).mpr ⟨C,
      (isOmegaConservativeWith_iff b ω C).mpr ⟨hC'.1, fun A B hlt hw ↦ ?_⟩⟩⟩
    simpa only [signedIndicatorVec_const_one] using
      hC'.2 A B (fun _ ↦ 1) (fun _ ↦ 1) hlt hw isSignSeq_const_one isSignSeq_const_one
  tfae_have 4 → 3 := fun ⟨hq, hc⟩ ↦ by
    obtain ⟨C_ℓ, hq'⟩ := (isQuasiGreedy_iff b).mp hq
    have hq'' := (isSuppressionQuasiGreedyWith_iff b C_ℓ).mp hq'
    obtain ⟨C_c, hc'⟩ := (isOmegaConservative_iff b ω).mp hc
    have hc'' := (isOmegaConservativeWith_iff b ω C_c).mp hc'
    have hC1 : 1 ≤ 64 * C_ℓ ^ 2 * C_c := by
      have := hq''.1; have := hc''.1; nlinarith [sq_nonneg C_ℓ]
    refine ⟨hq, (isOmegaSuperConservative_iff b ω).mpr ⟨64 * C_ℓ ^ 2 * C_c,
      (isOmegaSuperConservativeWith_iff b ω (64 * C_ℓ ^ 2 * C_c)).mpr
        ⟨hC1, fun A B ε δ hlt hw hε hδ ↦ ?_⟩⟩⟩
    have h1 : ‖signedIndicatorVec b ε A‖ ≤ 8 * C_ℓ * ‖indicatorVec b A‖ := by
      simpa only [signedIndicatorVec_const_one] using
        norm_signedIndicator_le_eight_mul_quasiGreedy b hq' A hε isSignSeq_const_one
    have h2 : ‖indicatorVec b A‖ ≤ C_c * ‖indicatorVec b B‖ := hc''.2 A B hlt hw
    have h3 : ‖indicatorVec b B‖ ≤ 8 * C_ℓ * ‖signedIndicatorVec b δ B‖ := by
      simpa only [signedIndicatorVec_const_one] using
        norm_signedIndicator_le_eight_mul_quasiGreedy b hq' B isSignSeq_const_one hδ
    have hCl0 : 0 ≤ C_ℓ := zero_le_one.trans hq''.1
    have hCc0 : 0 ≤ C_c := zero_le_one.trans hc''.1
    calc ‖signedIndicatorVec b ε A‖
        ≤ 8 * C_ℓ * ‖indicatorVec b A‖ := h1
      _ ≤ 8 * C_ℓ * (C_c * ‖indicatorVec b B‖) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 8 * C_ℓ * (C_c * (8 * C_ℓ * ‖signedIndicatorVec b δ B‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hCc0) (by positivity)
      _ = 64 * C_ℓ ^ 2 * C_c * ‖signedIndicatorVec b δ B‖ := by ring
  tfae_have 3 → 2 := fun ⟨hq, hsc⟩ ↦ by
    obtain ⟨C_ℓ, hq'⟩ := (isQuasiGreedy_iff b).mp hq
    have hq'' := (isSuppressionQuasiGreedyWith_iff b C_ℓ).mp hq'
    obtain ⟨C_sc, hsc'⟩ := (isOmegaSuperConservative_iff b ω).mp hsc
    have hsc'' := (isOmegaSuperConservativeWith_iff b ω C_sc).mp hsc'
    let C_pl : ℝ := C_ℓ + C_sc * (1 + C_ℓ)
    have hCpl1 : 1 ≤ C_pl := by
      dsimp only [C_pl]
      have hnonneg : 0 ≤ C_sc * (1 + C_ℓ) :=
        mul_nonneg (zero_le_one.trans hsc''.1) (by linarith [hq''.1])
      linarith [hq''.1]
    refine ⟨hq, (isOmegaPSLC_iff b ω).mpr ⟨C_pl,
      (isOmegaPSLCWith_iff b ω C_pl).mpr
        ⟨hCpl1, fun x A B ε δ hx hw _ hlt hBx hε hδ ↦ ?_⟩⟩⟩
    let y : X := x + signedIndicatorVec b δ B
    have hBx_coord : ∀ n ∈ B, b.coord n x = 0 := fun n hnB ↦ by
      by_contra hne
      exact Set.disjoint_left.mp hBx (Finset.mem_coe.mpr hnB) ((mem_supp b).mpr hne)
    have hy_coord : ∀ n : ℕ, b.coord n y = b.coord n x + if n ∈ B then δ n else 0 := by
      intro n
      dsimp only [y]
      rw [map_add, signedIndicatorVec_def, map_sum]
      have hsum : ∑ i ∈ B, b.coord n (δ i • b i) = if n ∈ B then δ n else 0 := by
        simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq]
      rw [hsum]
    have hBg : IsGreedySet b y B.card B := by
      refine (isGreedySet_iff b y B.card B).mpr ⟨rfl, fun n hnB j hjB ↦ ?_⟩
      rw [hy_coord n, hBx_coord n hnB, ite_eq_left hnB, zero_add, (isSignSeq_iff δ).mp hδ n,
        hy_coord j, ite_eq_right hjB, add_zero]
      exact (coordSupNorm_le_iff hb).mp hx j
    have hy_sub : y - finsetProj b B y = x := by
      have hprojB : finsetProj b B y = signedIndicatorVec b δ B := by
        rw [finsetProj_apply, signedIndicatorVec_def]
        refine Finset.sum_congr rfl fun n hnB ↦ ?_
        rw [hy_coord n, hBx_coord n hnB, ite_eq_left hnB, zero_add]
      dsimp only [y]
      rw [hprojB, add_sub_cancel_right]
    have hx_le : ‖x‖ ≤ C_ℓ * ‖y‖ := by
      rw [← hy_sub]
      exact hq''.2 y B.card B hBg
    have hB_le : ‖signedIndicatorVec b δ B‖ ≤ (1 + C_ℓ) * ‖y‖ := by
      have heq : signedIndicatorVec b δ B = y - x := by dsimp only [y]; abel
      calc ‖signedIndicatorVec b δ B‖ = ‖y - x‖ := by rw [heq]
        _ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ ‖y‖ + C_ℓ * ‖y‖ := add_le_add le_rfl hx_le
        _ = (1 + C_ℓ) * ‖y‖ := by ring
    have hA_le : ‖signedIndicatorVec b ε A‖ ≤ C_sc * ((1 + C_ℓ) * ‖y‖) :=
      (hsc''.2 A B ε δ hlt hw hε hδ).trans
        (mul_le_mul_of_nonneg_left hB_le (zero_le_one.trans hsc''.1))
    calc ‖x + signedIndicatorVec b ε A‖ ≤ ‖x‖ + ‖signedIndicatorVec b ε A‖ := norm_add_le _ _
      _ ≤ C_ℓ * ‖y‖ + C_sc * ((1 + C_ℓ) * ‖y‖) := add_le_add hx_le hA_le
      _ = C_pl * ‖y‖ := by dsimp only [C_pl]; ring
  tfae_finish

end Theorem55

/-! ### Section 4: Theorem 5.6 and Remark 5.8 -/

section Remark58Weight

/-- The rapidly decaying sequential weight `s n = 2 ^ (-(n + 1))` from Remark 5.8. -/
def halfSeqWeight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

theorem halfSeqWeight_def (n : ℕ) : halfSeqWeight n = (1 / 2 : ℝ) ^ (n + 1) := (rfl)

theorem isSeqWeight_halfSeqWeight : IsSeqWeight halfSeqWeight :=
  (isSeqWeight_iff halfSeqWeight).mpr fun n ↦ by
    rw [halfSeqWeight_def]
    positivity

theorem iInf_halfSeqWeight_eq_zero : ⨅ n : ℕ, halfSeqWeight n = 0 := by
  have hnn : ∀ n : ℕ, 0 ≤ halfSeqWeight n := fun n ↦
    ((isSeqWeight_iff halfSeqWeight).mp isSeqWeight_halfSeqWeight n).le
  have hbb : BddBelow (Set.range halfSeqWeight) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hnn n⟩
  refine le_antisymm ?_ (Real.iInf_nonneg hnn)
  have htend : Tendsto halfSeqWeight atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact hpow.comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Eventually.of_forall fun n ↦ ciInf_le hbb n)

end Remark58Weight

section Theorem56AndRemark58

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Theorem 5.6**: if `b` is `ς`-partially greedy for a sequential weight `s`
with `0 < ⨅ n, s n`, then `b` is unweighted partially greedy. -/
theorem isPartiallyGreedy_of_isSeqPartiallyGreedy_pos_iInf (b : SchauderBasis 𝕜 X)
    [CompleteSpace X] (hb : b.IsSeminormalized) {s : ℕ → ℝ} (hs : IsSeqWeight s)
    (hpos : 0 < ⨅ n : ℕ, s n) (hpg : IsSeqPartiallyGreedy b s) :
    IsPartiallyGreedy b := by
  have h14 : IsOmegaPartiallyGreedy b (ofSeqWeight s) ↔
      (IsQuasiGreedy b ∧ IsOmegaConservative b (ofSeqWeight s)) :=
    (isOmegaPartiallyGreedy_tfae b hb (isSetWeight_ofSeqWeight hs)).out 1 4
  obtain ⟨hq, hcons⟩ := h14.mp ((isSeqPartiallyGreedy_iff b s).mp hpg)
  by_cases hbdd : BddAbove (Set.range s)
  · obtain ⟨c, hc, hlo⟩ := (zero_lt_iInf_iff_exists_pos_le hs).mp hpos
    obtain ⟨d, hd⟩ := hbdd
    have hhi : ∀ n : ℕ, s n ≤ d := fun n ↦ hd ⟨n, rfl⟩
    have hcons_unw : IsConservative b :=
      isConservative_of_isOmegaConservative_bdd b hb hs hc hlo hhi hcons
    exact (isPartiallyGreedy_iff_isQuasiGreedy_and_isConservative b hb).mpr ⟨hq, hcons_unw⟩
  · exact (isEquivalentToC0_of_isOmegaConservative_not_bddAbove
      b hb hq hs hbdd hcons).isPartiallyGreedy

private lemma sum_Ico_halfSeqWeight (m k : ℕ) :
    ∑ j ∈ Finset.Ico m (m + k), (1 / 2 : ℝ) ^ (j + 1) =
      (1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : m ≤ m + k := Nat.le_add_right m k
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top hle, ih]
    ring

private lemma sum_halfSeqWeight_lt_of_forall_add_one_le {a₀ : ℕ} {B : Finset ℕ}
    (hB : ∀ j ∈ B, a₀ + 1 ≤ j) :
    seqWeightSum halfSeqWeight B < halfSeqWeight a₀ := by
  rw [seqWeightSum_def, halfSeqWeight_def]
  simp only [halfSeqWeight_def]
  by_cases hBne : B.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hBne
    let M : ℕ := B.sup id + 1
    have hltM : a₀ + 1 < M := Nat.lt_succ_of_le ((hB j₀ hj₀).trans (Finset.le_sup (f := id) hj₀))
    have hsub : B ⊆ Finset.Ico (a₀ + 1) M := fun j hj ↦ Finset.mem_Ico.mpr
      ⟨hB j hj, Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩
    have hle : ∑ j ∈ B, (1 / 2 : ℝ) ^ (j + 1) ≤
        ∑ j ∈ Finset.Ico (a₀ + 1) M, (1 / 2 : ℝ) ^ (j + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hM_eq : (a₀ + 1) + (M - (a₀ + 1)) = M := Nat.add_sub_cancel' hltM.le
    have hsum_Ico : ∑ j ∈ Finset.Ico (a₀ + 1) M, (1 / 2 : ℝ) ^ (j + 1) =
        (1 / 2 : ℝ) ^ (a₀ + 1) - (1 / 2 : ℝ) ^ M := by
      conv_lhs => rw [← hM_eq]
      rw [sum_Ico_halfSeqWeight (a₀ + 1) (M - (a₀ + 1)), hM_eq]
    have hpos : 0 < (1 / 2 : ℝ) ^ M := by positivity
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hBne, Finset.sum_empty]
    positivity

/-- **Remark 5.8 (1)**: every Schauder basis is `1`-`ω_s`-conservative for
`s n = 2 ^ (-(n + 1))`. -/
theorem isOmegaConservativeWith_halfSeqWeight_one (b : SchauderBasis 𝕜 X) :
    IsOmegaConservativeWith b (ofSeqWeight halfSeqWeight) 1 := by
  refine (isOmegaConservativeWith_iff b (ofSeqWeight halfSeqWeight) 1).mpr
    ⟨le_rfl, fun A B hlt hw ↦ ?_⟩
  have hnn : ∀ n : ℕ, 0 ≤ halfSeqWeight n := fun n ↦
    ((isSeqWeight_iff halfSeqWeight).mp isSeqWeight_halfSeqWeight n).le
  by_cases hAne : A.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hAne
    have hB : ∀ j ∈ B, a₀ + 1 ≤ j := fun j hj ↦
      (GreedyBasis.finsetLt_iff A B).mp hlt a₀ ha₀ j hj
    have hlt_sum : seqWeightSum halfSeqWeight B < seqWeightSum halfSeqWeight A := by
      have ha₀_le : halfSeqWeight a₀ ≤ seqWeightSum halfSeqWeight A := by
        rw [seqWeightSum_def]
        exact Finset.single_le_sum (fun n _ ↦ hnn n) ha₀
      exact (sum_halfSeqWeight_lt_of_forall_add_one_le hB).trans_le ha₀_le
    have hw_real : seqWeightSum halfSeqWeight A ≤ seqWeightSum halfSeqWeight B := by
      rw [ofSeqWeight_coe_finset halfSeqWeight A (fun n _ ↦ hnn n),
        ofSeqWeight_coe_finset halfSeqWeight B (fun n _ ↦ hnn n),
        ENNReal.ofReal_le_ofReal_iff (seqWeightSum_nonneg isSeqWeight_halfSeqWeight B)] at hw
      exact hw
    exact False.elim (not_lt_of_ge hw_real hlt_sum)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, indicatorVec_empty, norm_zero]
    exact mul_nonneg zero_le_one (norm_nonneg _)

/-- **Remark 5.8 (2)**: every quasi-greedy semi-normalized Schauder basis of a Banach space is
`halfSeqWeight`-partially greedy, showing sharpness of `0 < ⨅ n, s n` in Theorem 5.6 / 5.7. -/
theorem isSeqPartiallyGreedy_halfSeqWeight_of_isQuasiGreedy (b : SchauderBasis 𝕜 X)
    [CompleteSpace X] (hb : b.IsSeminormalized) (hq : IsQuasiGreedy b) :
    IsSeqPartiallyGreedy b halfSeqWeight := by
  have h41 : (IsQuasiGreedy b ∧ IsOmegaConservative b (ofSeqWeight halfSeqWeight)) ↔
      IsOmegaPartiallyGreedy b (ofSeqWeight halfSeqWeight) :=
    (isOmegaPartiallyGreedy_tfae b hb (isSetWeight_ofSeqWeight isSeqWeight_halfSeqWeight)).out 4 1
  exact (isSeqPartiallyGreedy_iff b halfSeqWeight).mpr
    (h41.mp ⟨hq, (isOmegaConservative_iff b (ofSeqWeight halfSeqWeight)).mpr
      ⟨1, isOmegaConservativeWith_halfSeqWeight_one b⟩⟩)

end Theorem56AndRemark58

end Papers.arxiv_2205_06839
