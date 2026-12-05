module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Chen, Weijun Fang, Yueqi Chen, Shu-Tao
   Xia, Fang-Wei Fu, Xiangyu Chen, "Some Results on the Improved Bound and Construction of
   Optimal $(r,\delta)$ LRCs", arXiv:2202.03301 (v1), https://arxiv.org/abs/2202.03301. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_03301.SunflowerConstruction
public import Papers.arxiv_2202_03301.GeneralUpperBounds

import PaperLib.InformationTheory.Coding.ExtendedReedSolomon
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Counterexamples and Disproofs for Literal Discrepancies in `arXiv:2202.03301v1`

This module formalizes concrete, standard-Lean-axioms counterexamples and negated universal
theorems for every literal discrepancy in `main.tex`:

## Main declarations

* `Papers.arxiv_2202_03301.isMDS_puncture_of_isMDS`,
  `Papers.arxiv_2202_03301.hasDisjointMdsRepairGroups_of_isMDS_partition`: puncturing an MDS
  code of dimension `r ≥ 1` to any block of size `≥ r` preserves the MDS property and dimension,
  yielding disjoint `(r, δ)` MDS repair groups from any uniform partition of size `r + δ - 1`.
* `Papers.arxiv_2202_03301.erratum1_part1_witness`,
  `Papers.arxiv_2202_03301.erratum1_part1_disproof`: `[8, 2, 7]_7` extended Reed–Solomon
  counterexample to literal Theorem 1(i) (`main.tex`, lines 243–250).
* `Papers.arxiv_2202_03301.erratum1_part2_witness`,
  `Papers.arxiv_2202_03301.erratum1_part2_disproof`: `[20, 7, 8]_4` Sunflower LRC
  counterexample to literal Theorem 1(ii) (`main.tex`, lines 251–258).
* `Papers.arxiv_2202_03301.erratum1_part3_witness`,
  `Papers.arxiv_2202_03301.erratum1_part3_disproof`: `[12, 4, 9]_{11}` extended Reed–Solomon
  counterexample to literal Theorem 1(iii) (`main.tex`, lines 259–266).
* `Papers.arxiv_2202_03301.erratum2_q4_delta2`,
  `Papers.arxiv_2202_03301.erratum2_q3_delta2`,
  `Papers.arxiv_2202_03301.erratum2_q2_delta2`,
  `Papers.arxiv_2202_03301.erratum2_disproof`,
  `Papers.arxiv_2202_03301.erratum2_disproof_of_dvd`: counterexamples showing `maxOptimalDisjoint`
  length is `0 ≠ q + 1` for `(q, δ) ∈ {(4, 2), (3, 2), (2, 2)}`, refuting literal Corollary 1(i)
  (`main.tex`, lines 316–320) even when `(δ + 1) ∣ (q + 1)`.
* `Papers.arxiv_2202_03301.no_optimal_r_two_disjoint_of_ell_le_two`,
  `Papers.arxiv_2202_03301.erratum3_ell_one_subspace_counterexample`,
  `Papers.arxiv_2202_03301.erratum3_ell_one_line_counterexample`,
  `Papers.arxiv_2202_03301.erratum3_ell_two_subspace_counterexample`,
  `Papers.arxiv_2202_03301.erratum3_ell_two_line_counterexample`,
  `Papers.arxiv_2202_03301.erratum3_theorem2_disproof`,
  `Papers.arxiv_2202_03301.erratum3_theorem2_prime_disproof`: geometric counterexamples at
  `ℓ = 1` and `ℓ = 2` refuting sufficiency in literal Theorem 2 (, lines 393–397)
  and Theorem 2' (, lines 424–426) when `3 * (δ + 1) ≤ n` is omitted.

## Source correspondence

* `main.tex`:
  * Lines 243–266: Erratum 1(i)–(iii).
  * Lines 316–320: Erratum 2.
  * Lines 393–397 and 424–426: Erratum 3.

## Formalization notes

The corresponding amended statements are proved in
`Papers/arxiv_2202_03301/GeneralUpperBounds.lean`,
`Papers/arxiv_2202_03301/SubspaceCharacterization.lean`, and
`Papers/arxiv_2202_03301/SunflowerConstruction.lean` (see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2202_03301

open scoped LinearAlgebra.Projectivization

universe u v

/-! ### 1. MDS Puncturing and Partition Repair Groups -/

section MdsPuncture

private lemma le_hammingMinDist_of_code {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) {d : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) :
    d ≤ (C : Set (ι → F)).hammingMinDist :=
  (Set.le_hammingMinDist_iff_hammingNorm
    (fun (h : C.toAddSubgroup = ⊥) ↦ hC (by ext x; exact AddSubgroup.ext_iff.mp h x))).mpr hd

/-- Puncturing an `[n, r, n - r + 1]` MDS linear code (`1 ≤ r`) to any coordinate subset `S` of
cardinality at least `r` produces an `[S.card, r, S.card - r + 1]` MDS code of dimension `r`. -/
theorem isMDS_puncture_of_isMDS {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : TauCeti.LinearCode F ι} {r : ℕ} (hmds : TauCeti.IsMDS C)
    (hdim : Module.finrank F C = r) (hr : 1 ≤ r) {S : Finset ι} (hS : r ≤ S.card) :
    TauCeti.IsMDS (TauCeti.puncture C (S : Set ι)) ∧
      Module.finrank F (TauCeti.puncture C (S : Set ι)) = r := by
  classical
  have hS_le : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  have hr_le : r ≤ Fintype.card ι := hS.trans hS_le
  have hd_eq : (C : Set (ι → F)).hammingMinDist = Fintype.card ι - r + 1 := by
    rw [hmds.hammingMinDist_eq, hdim]
  have hzero_ext : ∀ x ∈ C, (∀ j : ↥(S : Set ι), x j.1 = 0) → x = 0 := by
    intro x hx hxj
    by_contra hx0
    have hnorm := Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0
    rw [hd_eq] at hnorm
    have hsub : Finset.univ.filter (fun i ↦ x i ≠ 0) ⊆ Sᶜ := by
      intro i hi
      rw [Finset.mem_compl]
      intro hiS
      exact (Finset.mem_filter.mp hi).2 (hxj ⟨i, Finset.mem_coe.mpr hiS⟩)
    have hle_compl : hammingNorm x ≤ Fintype.card ι - S.card := by
      calc hammingNorm x
          ≤ Sᶜ.card := Finset.card_le_card hsub
        _ = Fintype.card ι - S.card := Finset.card_compl S
    omega
  have hpunc_dim : Module.finrank F (TauCeti.puncture C (S : Set ι)) = r := by
    rw [TauCeti.finrank_puncture_eq C (S : Set ι) hzero_ext, hdim]
  have hpunc_ne : TauCeti.puncture C (S : Set ι) ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hpunc_dim
    omega
  have hfc : Fintype.card ↥(S : Set ι) = S.card := Fintype.card_coe S
  have hpunc_d_ge : Fintype.card ↥(S : Set ι) - r + 1 ≤
      (TauCeti.puncture C (S : Set ι) : Set (↥(S : Set ι) → F)).hammingMinDist := by
    refine le_hammingMinDist_of_code hpunc_ne fun y hy hy0 ↦ ?_
    obtain ⟨x, hxC, hxy⟩ := TauCeti.mem_puncture.mp hy
    have hx0 : x ≠ 0 := by
      intro h0
      apply hy0
      ext j
      rw [← hxy j, h0, Pi.zero_apply, Pi.zero_apply]
    have hnorm := Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hx0
    rw [hd_eq] at hnorm
    let suppY : Finset ↥(S : Set ι) := Finset.univ.filter fun j ↦ y j ≠ 0
    have hsub : Finset.univ.filter (fun i ↦ x i ≠ 0) ⊆
        Sᶜ ∪ suppY.image Subtype.val := by
      intro i hi
      rw [Finset.mem_filter] at hi
      by_cases hiS : i ∈ S
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i, hiS⟩, ?_, rfl⟩)
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hxy ⟨i, hiS⟩]
        exact hi.2
      · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hiS)
    have hle_union : hammingNorm x ≤ (Fintype.card ι - S.card) + hammingNorm y := by
      calc hammingNorm x
          ≤ (Sᶜ ∪ suppY.image Subtype.val).card := Finset.card_le_card hsub
        _ ≤ Sᶜ.card + (suppY.image Subtype.val).card := Finset.card_union_le _ _
        _ ≤ (Fintype.card ι - S.card) + suppY.card := by
            rw [Finset.card_compl S]
            exact Nat.add_le_add_left Finset.card_image_le _
        _ = (Fintype.card ι - S.card) + hammingNorm y := rfl
    rw [hfc]
    omega
  have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hpunc_ne
  rw [hpunc_dim] at hsing
  have hr_coe : r ≤ Fintype.card ↥(S : Set ι) := by rwa [hfc]
  refine ⟨(TauCeti.isMDS_iff_of_ne_bot hpunc_ne).mpr ?_, hpunc_dim⟩
  rw [hpunc_dim]
  omega

/-- Any partition of an `[n, r, n - r + 1]` MDS code (`1 ≤ r`, `1 ≤ δ`) into `ℓ` pairwise
disjoint blocks of size `r + δ - 1` yields disjoint `(r, δ)` MDS local repair groups. -/
theorem hasDisjointMdsRepairGroups_of_isMDS_partition {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] {C : TauCeti.LinearCode F ι} {r δ ℓ : ℕ} (hmds : TauCeti.IsMDS C)
    (hdim : Module.finrank F C = r) (hr : 1 ≤ r) (hδ : 1 ≤ δ) (S : Fin ℓ → Finset ι)
    (hcard : ∀ i, (S i).card = r + δ - 1) (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hcov : ∀ x : ι, ∃ i, x ∈ S i) :
    HasDisjointMdsRepairGroups C r δ := by
  rw [hasDisjointMdsRepairGroups_iff]
  exact ⟨ℓ, S, hcard, hdisj, hcov, fun i ↦
    isMDS_puncture_of_isMDS hmds hdim hr (by have := hcard i; omega)⟩

end MdsPuncture

/-! ### 2. Erratum 1: Literal Theorem 1 Disproofs -/

section Erratum1

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

private lemma reindex_ne_bot_ce {F ι κ : Type*} [Field F] {C : TauCeti.LinearCode F ι}
    (hC : C ≠ ⊥) (e : κ ≃ ι) : TauCeti.reindex C e ≠ ⊥ := fun hbot ↦ hC <| by
  have hre := congrArg (fun D ↦ TauCeti.reindex D e.symm) hbot
  rwa [TauCeti.reindex_reindex, Equiv.symm_trans_self, TauCeti.reindex_refl,
    TauCeti.reindex_bot] at hre

private lemma extendedRS_partition_exists {q r δ : ℕ} [Fact (Nat.Prime q)]
    (hr : 1 ≤ r) (hδ : 1 ≤ δ) (hr_le : r ≤ q + 1)
    (S : Fin 2 → Finset (Option (ZMod q)))
    (hcard : ∀ i, (S i).card = r + δ - 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hcov : ∀ x : Option (ZMod q), ∃ i, x ∈ S i)
    (F : Type u) [Field F] [DecidableEq F]
    (α : ZMod q → F) (hα : Function.Injective α)
    (ι : Type v) [Fintype ι] (e : ι ≃ Option (ZMod q)) :
    ∃ C : TauCeti.LinearCode F ι,
      C ≠ ⊥ ∧ Module.finrank F C = r ∧
      HasDisjointMdsRepairGroups C r δ ∧
      (C : Set (ι → F)).hammingMinDist = q + 1 - r + 1 ∧
      (q + 1 - r + 1 : ℕ) =
        TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) r δ := by
  have hle_opt : r ≤ Fintype.card (ZMod q) + 1 := by simpa [ZMod.card] using hr_le
  let C₀ : TauCeti.LinearCode F (Option (ZMod q)) := TauCeti.extendedReedSolomonCode α r
  have hC₀_mds : TauCeti.IsMDS C₀ := TauCeti.isMDS_extendedReedSolomonCode hα hr hle_opt
  have hC₀_dim : Module.finrank F C₀ = r := TauCeti.finrank_extendedReedSolomonCode hα hle_opt
  have hC₀_d : (C₀ : Set (Option (ZMod q) → F)).hammingMinDist = q + 1 - r + 1 := by
    rw [TauCeti.hammingMinDist_extendedReedSolomonCode hα hr hle_opt, Fintype.card_option,
      ZMod.card]
  have hC₀_disj : HasDisjointMdsRepairGroups C₀ r δ :=
    hasDisjointMdsRepairGroups_of_isMDS_partition hC₀_mds hC₀_dim hr hδ S hcard hdisj hcov
  let C : TauCeti.LinearCode F ι := TauCeti.reindex C₀ e
  have hC_ne : C ≠ ⊥ := reindex_ne_bot_ce hC₀_mds.ne_bot e
  have hC_dim : Module.finrank F C = r := by rw [TauCeti.finrank_reindex, hC₀_dim]
  have hC_d : (C : Set (ι → F)).hammingMinDist = q + 1 - r + 1 := by
    rw [TauCeti.hammingMinDist_reindex, hC₀_d]
  have hι_card : Fintype.card ι = q + 1 := by
    rw [Fintype.card_congr e, Fintype.card_option, ZMod.card]
  have hloc : (q + 1 - r + 1 : ℕ) =
      TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) r δ := by
    rw [TauCeti.localityBound_eq_nat_div _ _ hr δ, hC_dim, hι_card]
    have hdiv : (r + r - 1) / r = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hdiv]
    simp
  exact ⟨C, hC_ne, hC_dim, (hasDisjointMdsRepairGroups_reindex_iff e).mpr hC₀_disj, hC_d, hloc⟩

private def blockSeven : Fin 2 → Finset (Option (ZMod 7))
  | 0 => {none, some 0, some 1, some 2}
  | 1 => {some 3, some 4, some 5, some 6}

private lemma blockSeven_card : ∀ i, (blockSeven i).card = 2 + 3 - 1 := fun i ↦ by
  fin_cases i <;> decide

private lemma blockSeven_disj : ∀ i j, i ≠ j → Disjoint (blockSeven i) (blockSeven j) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide

private lemma blockSeven_cov : ∀ x : Option (ZMod 7), ∃ i, x ∈ blockSeven i := fun x ↦ by
  rcases x with _ | a
  · exact ⟨0, by decide⟩
  · fin_cases a <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩

/-- **Erratum 1(i) concrete witness**: the `[8, 2, 7]_7` extended Reed–Solomon code satisfies all
hypotheses of Theorem 1(i) (, `main.tex` lines 243–250), yet the literal formula
`u_lit = δ + 1 - (⌊(δ + 1)/(r + δ - 1)⌋ + 1)(δ - 1)` evaluates to `0`, giving literal upper bound
`0 < 8`. -/
theorem erratum1_part1_witness :
    ∃ C : TauCeti.LinearCode (ZMod 7) (Option (ZMod 7)),
      C ≠ ⊥ ∧ Module.finrank (ZMod 7) C = 2 ∧
      HasDisjointMdsRepairGroups C 2 3 ∧
      (C : Set (Option (ZMod 7) → ZMod 7)).hammingMinDist = 7 ∧
      (7 : ℕ) = TauCeti.localityBound (Fintype.card (Option (ZMod 7)))
        (Module.finrank (ZMod 7) C) 2 3 ∧
      let u_lit := 3 + 1 - ((3 + 1) / (2 + 3 - 1) + 1) * (3 - 1)
      let bound := (2 + 3 - 1) * Nat.floor (((Fintype.card (ZMod 7) : ℝ) ^ u_lit - 1) /
        (((Fintype.card (ZMod 7) : ℝ) - 1) * (Nat.choose (2 + 3 - 1) 3 : ℝ)))
      u_lit = 0 ∧ bound = 0 ∧ bound < Fintype.card (Option (ZMod 7)) := by
  obtain ⟨C, hne, hdim, hdisj, hd, hloc⟩ :=
    extendedRS_partition_exists (q := 7) (r := 2) (δ := 3) (by omega) (by omega) (by omega)
      blockSeven blockSeven_card blockSeven_disj blockSeven_cov (ZMod 7) id
      Function.injective_id (Option (ZMod 7)) (Equiv.refl _)
  have hbound : (2 + 3 - 1) * Nat.floor (((Fintype.card (ZMod 7) : ℝ) ^
      (3 + 1 - ((3 + 1) / (2 + 3 - 1) + 1) * (3 - 1)) - 1) /
      (((Fintype.card (ZMod 7) : ℝ) - 1) * (Nat.choose (2 + 3 - 1) 3 : ℝ))) = 0 := by
    rw [ZMod.card]
    norm_num
  refine ⟨C, hne, hdim, hdisj, by simpa using hd, hloc, rfl, hbound, ?_⟩
  rw [hbound]
  decide

/-- **Erratum 1(i) disproof**: the literal Theorem 1(i) statement (`main.tex` lines 243–250) with
`u = δ + 1 - (⌊(δ + 1)/(r + δ - 1)⌋ + 1)(δ - 1)` is false across all universes. -/
theorem erratum1_part1_disproof :
    ¬ (∀ {F : Type u} {ι : Type v} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
        {C : TauCeti.LinearCode F ι} {r δ : ℕ},
        1 ≤ r → 2 ≤ δ → C ≠ ⊥ → HasDisjointMdsRepairGroups C r δ →
        (C : Set (ι → F)).hammingMinDist =
          TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) r δ →
        (C : Set (ι → F)).hammingMinDist = 2 * δ + 1 →
        let u := δ + 1 - ((δ + 1) / (r + δ - 1) + 1) * (δ - 1)
        Fintype.card ι ≤ (r + δ - 1) * Nat.floor (((Fintype.card F : ℝ) ^ u - 1) /
          (((Fintype.card F : ℝ) - 1) * (Nat.choose (r + δ - 1) δ : ℝ)))) := by
  intro hall
  let F := ULift.{u} (ZMod 7)
  let ι := ULift.{v} (Option (ZMod 7))
  have hFq : Fintype.card F = 7 := by rw [Fintype.card_ulift, ZMod.card]
  obtain ⟨C, hne, -, hdisj, hd, hloc⟩ :=
    extendedRS_partition_exists (q := 7) (r := 2) (δ := 3) (by omega) (by omega) (by omega)
      blockSeven blockSeven_card blockSeven_disj blockSeven_cov F ULift.up
      (fun _ _ h ↦ ULift.up.inj h) ι Equiv.ulift
  have hle := hall (F := F) (ι := ι) (C := C) (r := 2) (δ := 3)
    (by omega) (by omega) hne hdisj (hd.trans (by simpa using hloc)) (by simpa using hd)
  dsimp only at hle
  rw [Fintype.card_ulift, Fintype.card_option, ZMod.card, hFq] at hle
  rw [show 3 + 1 - ((3 + 1) / (2 + 3 - 1) + 1) * (3 - 1) = 0 by decide] at hle
  simp only [Nat.cast_ofNat] at hle
  have hfl : Nat.floor (((7 : ℝ) ^ 0 - 1) / (((7 : ℝ) - 1) * (Nat.choose (2 + 3 - 1) 3 : ℝ))) =
      0 := by
    norm_num
  rw [hfl] at hle
  omega

/-- **Erratum 1(ii) concrete witness**: the `[20, 7, 8]_4` Sunflower LRC over `GaloisField 2 2`
satisfies all hypotheses of Theorem 1(ii) (, `main.tex` lines 251–258), yet the
literal formula `u_lit = δ + 2 - (⌊(δ + 2)/(r + δ - 1)⌋ + 1)(δ - 1)` evaluates to `1`, giving
literal upper bound `4 * ⌊(4^1 - 1) / (3 * 4)⌋ = 0 < 20`. -/
theorem erratum1_part2_witness :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (C : TauCeti.LinearCode F (Fin 20)),
      Fintype.card F = 4 ∧ C ≠ ⊥ ∧ Module.finrank F C = 7 ∧
      HasDisjointMdsRepairGroups C 2 3 ∧
      (C : Set (Fin 20 → F)).hammingMinDist = 8 ∧
      (8 : ℕ) = TauCeti.localityBound 20 (Module.finrank F C) 2 3 ∧
      let u_lit := 3 + 2 - ((3 + 2) / (2 + 3 - 1) + 1) * (3 - 1)
      let bound := (2 + 3 - 1) * Nat.floor (((Fintype.card F : ℝ) ^ u_lit - 1) /
        (((Fintype.card F : ℝ) - 1) * (Nat.choose (2 + 3 - 1) 3 : ℝ)))
      u_lit = 1 ∧ bound = 0 ∧ bound < 20 := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 2
  have _ : Fintype F := Fintype.ofFinite F
  have hFq : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card 2 2 (by decide)).trans (by norm_num)
  obtain ⟨C₀, hC₀, hdim, hdisj, hd, hopt⟩ :=
    theorem3_sunflower_construction (F := F) (δ := 3) (by omega) (by rw [hFq])
  let e : Fin 20 ≃ Fin ((3 + 1) * (Fintype.card F + 1)) := finCongr (by rw [hFq])
  let C : TauCeti.LinearCode F (Fin 20) := TauCeti.reindex C₀ e
  have hC_dim : Module.finrank F C = 7 := by
    rw [TauCeti.finrank_reindex, hdim, hFq]
  have hC_d : (C : Set (Fin 20 → F)).hammingMinDist = 8 := by
    rw [TauCeti.hammingMinDist_reindex, hd]
  have hC_opt : (8 : ℕ) = TauCeti.localityBound 20 (Module.finrank F C) 2 3 := by
    have h20 : (3 + 1) * (Fintype.card F + 1) = 20 := by rw [hFq]
    rw [TauCeti.finrank_reindex]
    simpa [h20] using hopt
  have hbound : (2 + 3 - 1) * Nat.floor (((Fintype.card F : ℝ) ^
      (3 + 2 - ((3 + 2) / (2 + 3 - 1) + 1) * (3 - 1)) - 1) /
      (((Fintype.card F : ℝ) - 1) * (Nat.choose (2 + 3 - 1) 3 : ℝ))) = 0 := by
    rw [hFq]
    have hch : Nat.choose (2 + 3 - 1) 3 = 4 := by decide
    rw [show 3 + 2 - ((3 + 2) / (2 + 3 - 1) + 1) * (3 - 1) = 1 by decide, hch]
    simp only [Nat.cast_ofNat]
    have hfl : Nat.floor (((4 : ℝ) ^ 1 - 1) / (((4 : ℝ) - 1) * (4 : ℝ))) = 0 :=
      Nat.floor_eq_zero.mpr (by norm_num)
    rw [hfl]
  refine ⟨F, inferInstance, inferInstance, inferInstance, C, hFq, reindex_ne_bot_ce hC₀ e,
    hC_dim, (hasDisjointMdsRepairGroups_reindex_iff e).mpr hdisj, hC_d, hC_opt, rfl, hbound, ?_⟩
  omega

/-- **Erratum 1(ii) disproof**: the literal Theorem 1(ii) statement (`main.tex` lines 251–258)
with `u = δ + 2 - (⌊(δ + 2)/(r + δ - 1)⌋ + 1)(δ - 1)` is false across all universes. -/
theorem erratum1_part2_disproof :
    ¬ (∀ {F : Type u} {ι : Type v} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
        {C : TauCeti.LinearCode F ι} {r δ : ℕ},
        1 ≤ r → 2 ≤ δ → C ≠ ⊥ → HasDisjointMdsRepairGroups C r δ →
        (C : Set (ι → F)).hammingMinDist =
          TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) r δ →
        (C : Set (ι → F)).hammingMinDist = 2 * δ + 2 →
        let u := δ + 2 - ((δ + 2) / (r + δ - 1) + 1) * (δ - 1)
        Fintype.card ι ≤ (r + δ - 1) * Nat.floor (((Fintype.card F : ℝ) ^ u - 1) /
          (((Fintype.card F : ℝ) - 1) * (Nat.choose (r + δ - 1) δ : ℝ)))) := by
  intro hall
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F₀ := GaloisField 2 2
  have _ : Fintype F₀ := Fintype.ofFinite F₀
  let F := ULift.{u} F₀
  have hFq : Fintype.card F = 4 := by
    rw [Fintype.card_ulift, ← Nat.card_eq_fintype_card]
    exact (GaloisField.card 2 2 (by decide)).trans (by norm_num)
  obtain ⟨C₀, hC₀, -, hdisj, hd, hopt⟩ :=
    theorem3_sunflower_construction (F := F) (δ := 3) (by omega) (by rw [hFq])
  let ι := ULift.{v} (Fin 20)
  let e : ι ≃ Fin ((3 + 1) * (Fintype.card F + 1)) := Equiv.ulift.trans (finCongr (by rw [hFq]))
  let C : TauCeti.LinearCode F ι := TauCeti.reindex C₀ e
  have hC_d : (C : Set (ι → F)).hammingMinDist = 8 := by
    rw [TauCeti.hammingMinDist_reindex, hd]
  have hι_card : Fintype.card ι = 20 := by rw [Fintype.card_ulift, Fintype.card_fin]
  have hC_opt : (C : Set (ι → F)).hammingMinDist =
      TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) 2 3 := by
    have h20 : (3 + 1) * (Fintype.card F + 1) = 20 := by rw [hFq]
    rw [hC_d, hι_card, TauCeti.finrank_reindex]
    simpa [h20] using hopt
  have hle := hall (F := F) (ι := ι) (C := C) (r := 2) (δ := 3) (by omega) (by omega)
    (reindex_ne_bot_ce hC₀ e) ((hasDisjointMdsRepairGroups_reindex_iff e).mpr hdisj) hC_opt hC_d
  dsimp only at hle
  rw [hι_card, hFq] at hle
  have hch : Nat.choose (2 + 3 - 1) 3 = 4 := by decide
  rw [show 3 + 2 - ((3 + 2) / (2 + 3 - 1) + 1) * (3 - 1) = 1 by decide, hch] at hle
  simp only [Nat.cast_ofNat] at hle
  have hfl : Nat.floor (((4 : ℝ) ^ 1 - 1) / (((4 : ℝ) - 1) * (4 : ℝ))) = 0 :=
    Nat.floor_eq_zero.mpr (by norm_num)
  rw [hfl] at hle
  omega

private def blockEleven : Fin 2 → Finset (Option (ZMod 11))
  | 0 => {none, some 0, some 1, some 2, some 3, some 4}
  | 1 => {some 5, some 6, some 7, some 8, some 9, some 10}

private lemma blockEleven_card : ∀ i, (blockEleven i).card = 4 + 3 - 1 := fun i ↦ by
  fin_cases i <;> decide

private lemma blockEleven_disj : ∀ i j, i ≠ j → Disjoint (blockEleven i) (blockEleven j) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide

private lemma blockEleven_cov : ∀ x : Option (ZMod 11), ∃ i, x ∈ blockEleven i := fun x ↦ by
  rcases x with _ | a
  · exact ⟨0, by decide⟩
  · fin_cases a <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩

/-- **Erratum 1(iii) concrete witness**: the `[12, 4, 9]_{11}` extended Reed–Solomon code
satisfies all hypotheses of Theorem 1(iii) (, `main.tex` lines 259–266), yet the
literal formula `u_lit = 2δ - (⌊(2δ)/(r + δ - 1)⌋ + 1)(δ - 1)` evaluates to `2`, giving literal
upper bound `6 * ⌊(11^2 - 1) / (10 * 20)⌋ = 0 < 12`. -/
theorem erratum1_part3_witness :
    ∃ C : TauCeti.LinearCode (ZMod 11) (Option (ZMod 11)),
      C ≠ ⊥ ∧ Module.finrank (ZMod 11) C = 4 ∧
      HasDisjointMdsRepairGroups C 4 3 ∧
      (C : Set (Option (ZMod 11) → ZMod 11)).hammingMinDist = 9 ∧
      (9 : ℕ) = TauCeti.localityBound (Fintype.card (Option (ZMod 11)))
        (Module.finrank (ZMod 11) C) 4 3 ∧
      let u_lit := 2 * 3 - ((2 * 3) / (4 + 3 - 1) + 1) * (3 - 1)
      let bound := (4 + 3 - 1) * Nat.floor (((Fintype.card (ZMod 11) : ℝ) ^ u_lit - 1) /
        (((Fintype.card (ZMod 11) : ℝ) - 1) * (Nat.choose (4 + 3 - 1) 3 : ℝ)))
      u_lit = 2 ∧ bound = 0 ∧ bound < Fintype.card (Option (ZMod 11)) := by
  obtain ⟨C, hne, hdim, hdisj, hd, hloc⟩ :=
    extendedRS_partition_exists (q := 11) (r := 4) (δ := 3) (by omega) (by omega) (by omega)
      blockEleven blockEleven_card blockEleven_disj blockEleven_cov (ZMod 11) id
      Function.injective_id (Option (ZMod 11)) (Equiv.refl _)
  have hbound : (4 + 3 - 1) * Nat.floor (((Fintype.card (ZMod 11) : ℝ) ^
      (2 * 3 - ((2 * 3) / (4 + 3 - 1) + 1) * (3 - 1)) - 1) /
      (((Fintype.card (ZMod 11) : ℝ) - 1) * (Nat.choose (4 + 3 - 1) 3 : ℝ))) = 0 := by
    rw [ZMod.card]
    have hch : Nat.choose (4 + 3 - 1) 3 = 20 := by decide
    rw [show 2 * 3 - ((2 * 3) / (4 + 3 - 1) + 1) * (3 - 1) = 2 by decide, hch]
    simp only [Nat.cast_ofNat]
    have hfl : Nat.floor (((11 : ℝ) ^ 2 - 1) / (((11 : ℝ) - 1) * (20 : ℝ))) = 0 :=
      Nat.floor_eq_zero.mpr (by norm_num)
    rw [hfl]
  refine ⟨C, hne, hdim, hdisj, by simpa using hd, hloc, rfl, hbound, ?_⟩
  rw [hbound]
  decide

/-- **Erratum 1(iii) disproof**: the literal Theorem 1(iii) statement (`main.tex` lines 259–266)
with `u = 2δ - (⌊(2δ)/(r + δ - 1)⌋ + 1)(δ - 1)` is false across all universes. -/
theorem erratum1_part3_disproof :
    ¬ (∀ {F : Type u} {ι : Type v} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
        {C : TauCeti.LinearCode F ι} {r δ : ℕ},
        1 ≤ r → 2 ≤ δ → C ≠ ⊥ → HasDisjointMdsRepairGroups C r δ →
        (C : Set (ι → F)).hammingMinDist =
          TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) r δ →
        (C : Set (ι → F)).hammingMinDist = 3 * δ →
        let u := 2 * δ - ((2 * δ) / (r + δ - 1) + 1) * (δ - 1)
        Fintype.card ι ≤ (r + δ - 1) * Nat.floor (((Fintype.card F : ℝ) ^ u - 1) /
          (((Fintype.card F : ℝ) - 1) * (Nat.choose (r + δ - 1) δ : ℝ)))) := by
  intro hall
  let F := ULift.{u} (ZMod 11)
  let ι := ULift.{v} (Option (ZMod 11))
  have hFq : Fintype.card F = 11 := by rw [Fintype.card_ulift, ZMod.card]
  obtain ⟨C, hne, -, hdisj, hd, hloc⟩ :=
    extendedRS_partition_exists (q := 11) (r := 4) (δ := 3) (by omega) (by omega) (by omega)
      blockEleven blockEleven_card blockEleven_disj blockEleven_cov F ULift.up
      (fun _ _ h ↦ ULift.up.inj h) ι Equiv.ulift
  have hle := hall (F := F) (ι := ι) (C := C) (r := 4) (δ := 3)
    (by omega) (by omega) hne hdisj (hd.trans (by simpa using hloc)) (by simpa using hd)
  dsimp only at hle
  rw [Fintype.card_ulift, Fintype.card_option, ZMod.card, hFq] at hle
  have hch : Nat.choose (4 + 3 - 1) 3 = 20 := by decide
  rw [show 2 * 3 - ((2 * 3) / (4 + 3 - 1) + 1) * (3 - 1) = 2 by decide, hch] at hle
  simp only [Nat.cast_ofNat] at hle
  have hfl : Nat.floor (((11 : ℝ) ^ 2 - 1) / (((11 : ℝ) - 1) * (20 : ℝ))) = 0 :=
    Nat.floor_eq_zero.mpr (by norm_num)
  rw [hfl] at hle
  omega

end Erratum1

/-! ### 3. Erratum 2: Literal Corollary 1(i) Tightness Disproofs -/

section Erratum2

private lemma maxOptimalDisjointLRCLength_eq_zero_of_lt {q δ : ℕ} (hδ : 2 ≤ δ)
    (hlt : (δ + 1) * ((q + 1) / (δ + 1)) < 2 * (δ + 1)) :
    maxOptimalDisjointLRCLength q (2 * δ + 1) 2 δ = 0 := by
  refine Nat.eq_zero_of_le_zero (maxOptimalDisjointLRCLength_le_of_forall_le fun n hn ↦ ?_)
  exfalso
  rw [isAchievableOptimalDisjointLRCLength_iff] at hn
  rcases hn with ⟨F, _, _, _, C, hFq, hC, hdisj, hd, hopt⟩
  have hup := (corollary1_part1_upper hδ hC hdisj
    (hd.trans (by simpa using hopt)) hd).1
  rw [Fintype.card_fin, hFq] at hup
  have hdvd : δ + 1 ∣ n := by
    simpa [show 2 + δ - 1 = δ + 1 by omega] using hdisj.dvd_card
  obtain ⟨ℓ, hnℓ⟩ := hdvd
  have hℓ_le : ℓ ≤ 1 := by
    nlinarith [show (δ + 1) * ℓ = n from hnℓ.symm]
  have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hC
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk_pos : 1 ≤ Module.finrank F C := Module.finrank_pos
  rw [hd, Fintype.card_fin] at hsing
  have hn_le : n ≤ δ + 1 := by
    rw [hnℓ]
    simpa using Nat.mul_le_mul_left (δ + 1) hℓ_le
  omega

/-- **Erratum 2 (`q = 4, δ = 2`)**: `maxOptimalDisjointLRCLength 4 5 2 2 = 0 ≠ 4 + 1`. -/
theorem erratum2_q4_delta2 : maxOptimalDisjointLRCLength 4 5 2 2 = 0 :=
  maxOptimalDisjointLRCLength_eq_zero_of_lt (q := 4) (δ := 2) (by omega) (by decide)

/-- **Erratum 2 (`q = 3, δ = 2`)**: `maxOptimalDisjointLRCLength 3 5 2 2 = 0 ≠ 3 + 1`. -/
theorem erratum2_q3_delta2 : maxOptimalDisjointLRCLength 3 5 2 2 = 0 :=
  maxOptimalDisjointLRCLength_eq_zero_of_lt (q := 3) (δ := 2) (by omega) (by decide)

/-- **Erratum 2 (`q = 2, δ = 2`)**: `maxOptimalDisjointLRCLength 2 5 2 2 = 0 ≠ 2 + 1`, showing that
`2 * (δ + 1) ≤ q + 1` is also necessary even when `(δ + 1) ∣ (q + 1)`. -/
theorem erratum2_q2_delta2 : maxOptimalDisjointLRCLength 2 5 2 2 = 0 :=
  maxOptimalDisjointLRCLength_eq_zero_of_lt (q := 2) (δ := 2) (by omega) (by decide)

/-- **Erratum 2 disproof**: literal Corollary 1(i) (, `main.tex` lines 316–320)
asserting `n_max(q, 2δ + 1, 2, δ) = q + 1` without `(δ + 1) ∣ (q + 1)` and `2(δ + 1) ≤ q + 1`
is false. -/
theorem erratum2_disproof :
    ¬ (∀ q δ, IsPrimePow q → 2 ≤ δ → maxOptimalDisjointLRCLength q (2 * δ + 1) 2 δ = q + 1) := by
  intro hall
  have hpp4 : IsPrimePow 4 :=
    (isPrimePow_nat_iff 4).mpr ⟨2, 2, Nat.prime_two, by omega, by norm_num⟩
  have heq := hall 4 2 hpp4 (by omega)
  rw [erratum2_q4_delta2] at heq
  omega

/-- **Erratum 2 disproof (even under divisibility)**: `n_max(q, 2δ + 1, 2, δ) = q + 1` remains
false even when `(δ + 1) ∣ (q + 1)` is assumed, without `2 * (δ + 1) ≤ q + 1` (`q = δ = 2`). -/
theorem erratum2_disproof_of_dvd :
    ¬ (∀ q δ, IsPrimePow q → 2 ≤ δ → (δ + 1) ∣ (q + 1) →
      maxOptimalDisjointLRCLength q (2 * δ + 1) 2 δ = q + 1) := by
  intro hall
  have heq := hall 2 2 Nat.prime_two.isPrimePow (by omega) (by decide)
  rw [erratum2_q2_delta2] at heq
  omega

end Erratum2

/-! ### 4. Erratum 3: Literal Theorem 2 / 2' Disproofs -/

section Erratum3

/-- No `q`-ary linear code of length `ℓ * (δ + 1)` with `ℓ ≤ 2` and `2 ≤ δ` can be nonzero,
have disjoint `(2, δ)` MDS repair groups, and attain minimum Hamming distance `2 * δ + 2`. -/
theorem no_optimal_r_two_disjoint_of_ell_le_two {F : Type*} [Field F] [DecidableEq F]
    {ℓ δ : ℕ} (hℓ : ℓ ≤ 2) (hδ : 2 ≤ δ)
    (C : TauCeti.LinearCode F (Fin (ℓ * (δ + 1)))) :
    ¬ (C ≠ ⊥ ∧ HasDisjointMdsRepairGroups C 2 δ ∧
      (C : Set (Fin (ℓ * (δ + 1)) → F)).hammingMinDist = 2 * δ + 2) := by
  rintro ⟨hC, hdisj, hd⟩
  rcases Nat.lt_or_eq_of_le hℓ with hℓ_lt | rfl
  · have hℓ1 : ℓ ≤ 1 := by omega
    have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hC
    have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
    have hk_pos : 1 ≤ Module.finrank F C := Module.finrank_pos
    have hmul : ℓ * (δ + 1) ≤ δ + 1 := by
      simpa using Nat.mul_le_mul_right (δ + 1) hℓ1
    rw [hd, Fintype.card_fin] at hsing
    omega
  · rcases hasDisjointMdsRepairGroups_iff.mp hdisj with ⟨ℓ', S, hcard, hpair, hcov, hmds⟩
    have hn_eq : Fintype.card (Fin (2 * (δ + 1))) = ℓ' * (2 + δ - 1) :=
      card_eq_mul_of_partition hcard hpair hcov
    rw [Fintype.card_fin, show 2 + δ - 1 = δ + 1 by omega] at hn_eq
    have hℓ'_pos : 0 < ℓ' := by
      by_contra h0
      have : ℓ' = 0 := by omega
      subst this
      simp at hn_eq
    have hdim0 : Module.finrank F (TauCeti.puncture C (S ⟨0, hℓ'_pos⟩ : Set _)) = 2 :=
      (hmds ⟨0, hℓ'_pos⟩).2
    have hle_fin : 2 ≤ Module.finrank F C :=
      le_of_eq_of_le hdim0.symm (TauCeti.finrank_puncture_le C (S ⟨0, hℓ'_pos⟩ : Set _))
    have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hC
    rw [hd, Fintype.card_fin] at hsing
    omega

private lemma pg2_two_distinct_lines {F : Type*} [Field F] [Fintype F] {δ : ℕ}
    (hq : δ + 1 ≤ Fintype.card F) :
    ∃ L : Fin 2 → ℙ F (Fin 3 → F),
      Function.Injective L ∧ ∀ i, lineInterCount L i ≤ Fintype.card F - δ := by
  classical
  let _ := Configuration.ofField.projectivePlane F
  let l₀ : ℙ F (Fin 3 → F) := Projectivization.mk F ![1, 0, 0] (by simp)
  let l₁ : ℙ F (Fin 3 → F) := Projectivization.mk F ![0, 1, 0] (by simp)
  let L : Fin 2 → ℙ F (Fin 3 → F) := ![l₀, l₁]
  have hl_ne : l₀ ≠ l₁ := by
    intro h
    rw [Projectivization.mk_eq_mk_iff'] at h
    obtain ⟨c, hc⟩ := h
    have hc1 := congrFun hc 1
    have hc0 := congrFun hc 0
    simp at hc0 hc1
  have hL_inj : Function.Injective L := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hl_ne
    · exact absurd hij.symm hl_ne
    · rfl
  let p₀ : ℙ F (Fin 3 → F) := Projectivization.mk F ![0, 0, 1] (by simp)
  have hp₀_mem : ∀ i : Fin 2, p₀ ∈ L i := fun i ↦ by
    rw [mem_line_iff_mem_projectivization, Submodule.mk_mem_projectivization_iff,
      mem_lineSubmodule_iff]
    have hl_dot : ∀ (v : Fin 3 → F) (hv : v ≠ 0),
        (![0, 0, 1] : Fin 3 → F) ⬝ᵥ v = 0 →
        (![0, 0, 1] : Fin 3 → F) ⬝ᵥ (Projectivization.mk F v hv).rep = 0 := by
      intro v hv hdot
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep (K := F) v hv
      rw [← hc, Units.smul_def, dotProduct_smul, hdot, smul_zero]
    fin_cases i
    · exact hl_dot ![1, 0, 0] (by simp) (by simp [dotProduct, Fin.sum_univ_three])
    · exact hl_dot ![0, 1, 0] (by simp) (by simp [dotProduct, Fin.sum_univ_three])
  refine ⟨L, hL_inj, fun i ↦ ?_⟩
  rw [lineInterCount_def]
  have hsub : {p : ℙ F (Fin 3 → F) | p ∈ L i ∧ ∃ j, j ≠ i ∧ p ∈ L j} ⊆ ({p₀} : Set _) := by
    rintro p ⟨hpLi, j, hji, hpLj⟩
    have heq := Configuration.Nondegenerate.eq_or_eq hpLi (hp₀_mem i) hpLj (hp₀_mem j)
    exact Set.mem_singleton_iff.mpr (heq.resolve_right fun hL ↦ hji.symm (hL_inj hL))
  have hle1 : ({p : ℙ F (Fin 3 → F) | p ∈ L i ∧ ∃ j, j ≠ i ∧ p ∈ L j}).ncard ≤ 1 := by
    simpa using Set.ncard_le_ncard hsub (Set.finite_singleton p₀)
  omega

/-- **Erratum 3 (`ℓ = 1`, subspace version)**: for any finite field `F` with `δ + 1 ≤ |F|` and
`2 ≤ δ`, a single `2`-subspace of `Fin 3 → F` satisfies the intersection condition at `ℓ = 1`,
while no optimal `(δ + 1, k, 2δ + 2; 2, δ)` LRC exists. -/
theorem erratum3_ell_one_subspace_counterexample {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {δ : ℕ} (hδ : 2 ≤ δ) (hq : δ + 1 ≤ Fintype.card F) :
    (∃ V : Fin 1 → {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2},
      Function.Injective V ∧ ∀ i, subspaceInterCount V i ≤ Fintype.card F - δ) ∧
    ¬ ∃ C : TauCeti.LinearCode F (Fin (1 * (δ + 1))),
      C ≠ ⊥ ∧ HasDisjointMdsRepairGroups C 2 δ ∧
      (C : Set (Fin (1 * (δ + 1)) → F)).hammingMinDist = 2 * δ + 2 ∧
      2 * δ + 2 = TauCeti.localityBound (1 * (δ + 1)) (Module.finrank F C) 2 δ := by
  let L : Fin 1 → ℙ F (Fin 3 → F) := fun _ ↦ Projectivization.mk F ![0, 0, 1] (by simp)
  let V : Fin 1 → {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2} :=
    fun i ↦ lineEquivTwoSubspace F (L i)
  refine ⟨⟨V, fun i j _ ↦ Subsingleton.elim i j, fun i ↦ ?_⟩, ?_⟩
  · rw [← lineInterCount_eq_subspaceInterCount, lineInterCount_def]
    have hempty : {p : ℙ F (Fin 3 → F) | p ∈ L i ∧ ∃ j : Fin 1, j ≠ i ∧ p ∈ L j} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, j, hji, _⟩
      exact hji (Subsingleton.elim j i)
    rw [hempty, Set.ncard_empty]
    exact (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hq)).le
  · rintro ⟨C, hC, hdisj, hd, -⟩
    exact no_optimal_r_two_disjoint_of_ell_le_two (by omega) hδ C ⟨hC, hdisj, hd⟩

/-- **Erratum 3 (`ℓ = 1`, projective-line version)**: geometric `PG(2, q)` witness at `ℓ = 1`. -/
theorem erratum3_ell_one_line_counterexample {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {δ : ℕ} (hδ : 2 ≤ δ) (hq : δ + 1 ≤ Fintype.card F) :
    (∃ L : Fin 1 → ℙ F (Fin 3 → F),
      Function.Injective L ∧ ∀ i, lineInterCount L i ≤ Fintype.card F - δ) ∧
    ¬ ∃ C : TauCeti.LinearCode F (Fin (1 * (δ + 1))),
      C ≠ ⊥ ∧ HasDisjointMdsRepairGroups C 2 δ ∧
      (C : Set (Fin (1 * (δ + 1)) → F)).hammingMinDist = 2 * δ + 2 ∧
      2 * δ + 2 = TauCeti.localityBound (1 * (δ + 1)) (Module.finrank F C) 2 δ := by
  let L : Fin 1 → ℙ F (Fin 3 → F) := fun _ ↦ Projectivization.mk F ![0, 0, 1] (by simp)
  refine ⟨⟨L, fun i j _ ↦ Subsingleton.elim i j, fun i ↦ ?_⟩, ?_⟩
  · rw [lineInterCount_def]
    have hempty : {p : ℙ F (Fin 3 → F) | p ∈ L i ∧ ∃ j : Fin 1, j ≠ i ∧ p ∈ L j} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, j, hji, _⟩
      exact hji (Subsingleton.elim j i)
    rw [hempty, Set.ncard_empty]
    exact (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hq)).le
  · rintro ⟨C, hC, hdisj, hd, -⟩
    exact no_optimal_r_two_disjoint_of_ell_le_two (by omega) hδ C ⟨hC, hdisj, hd⟩

/-- **Erratum 3 (`ℓ = 2`, subspace version)**: for any finite field `F` with `δ + 1 ≤ |F|` and
`2 ≤ δ`, two distinct `2`-subspaces of `Fin 3 → F` intersect in `1 ≤ q - δ` projective point,
while no optimal `(2(δ + 1), k, 2δ + 2; 2, δ)` LRC exists. -/
theorem erratum3_ell_two_subspace_counterexample {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {δ : ℕ} (hδ : 2 ≤ δ) (hq : δ + 1 ≤ Fintype.card F) :
    (∃ V : Fin 2 → {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2},
      Function.Injective V ∧ ∀ i, subspaceInterCount V i ≤ Fintype.card F - δ) ∧
    ¬ ∃ C : TauCeti.LinearCode F (Fin (2 * (δ + 1))),
      C ≠ ⊥ ∧ HasDisjointMdsRepairGroups C 2 δ ∧
      (C : Set (Fin (2 * (δ + 1)) → F)).hammingMinDist = 2 * δ + 2 ∧
      2 * δ + 2 = TauCeti.localityBound (2 * (δ + 1)) (Module.finrank F C) 2 δ := by
  obtain ⟨L, hL_inj, hL_inter⟩ := pg2_two_distinct_lines (F := F) hq
  refine ⟨⟨fun i ↦ lineEquivTwoSubspace F (L i),
      (lineEquivTwoSubspace F).injective.comp hL_inj, fun i ↦ ?_⟩, ?_⟩
  · rw [← lineInterCount_eq_subspaceInterCount]
    exact hL_inter i
  · rintro ⟨C, hC, hdisj, hd, -⟩
    exact no_optimal_r_two_disjoint_of_ell_le_two (by omega) hδ C ⟨hC, hdisj, hd⟩

/-- **Erratum 3 (`ℓ = 2`, projective-line version)**: geometric `PG(2, q)` witness at `ℓ = 2`. -/
theorem erratum3_ell_two_line_counterexample {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {δ : ℕ} (hδ : 2 ≤ δ) (hq : δ + 1 ≤ Fintype.card F) :
    (∃ L : Fin 2 → ℙ F (Fin 3 → F),
      Function.Injective L ∧ ∀ i, lineInterCount L i ≤ Fintype.card F - δ) ∧
    ¬ ∃ C : TauCeti.LinearCode F (Fin (2 * (δ + 1))),
      C ≠ ⊥ ∧ HasDisjointMdsRepairGroups C 2 δ ∧
      (C : Set (Fin (2 * (δ + 1)) → F)).hammingMinDist = 2 * δ + 2 ∧
      2 * δ + 2 = TauCeti.localityBound (2 * (δ + 1)) (Module.finrank F C) 2 δ := by
  refine ⟨pg2_two_distinct_lines (F := F) hq, ?_⟩
  rintro ⟨C, hC, hdisj, hd, -⟩
  exact no_optimal_r_two_disjoint_of_ell_le_two (by omega) hδ C ⟨hC, hdisj, hd⟩

/-- **Erratum 3 disproof (Theorem 2, )**: the literal characterization in
`main.tex` lines 393–397 omitting `3 * (δ + 1) ≤ n` is false (refuted at `q = 5, δ = 3, n = 8`).
-/
theorem erratum3_theorem2_disproof :
    ¬ (∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n δ : ℕ},
      2 ≤ δ → δ + 1 ≤ Fintype.card F → (δ + 1) ∣ n →
      ((∃ C : TauCeti.LinearCode F (Fin n),
        C ≠ ⊥ ∧ HasDisjointMdsRepairGroups C 2 δ ∧
        (C : Set (Fin n → F)).hammingMinDist = 2 * δ + 2 ∧
        2 * δ + 2 = TauCeti.localityBound n (Module.finrank F C) 2 δ) ↔
      ∃ V : Fin (n / (δ + 1)) →
          {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2},
        Function.Injective V ∧ ∀ i, subspaceInterCount V i ≤ Fintype.card F - δ)) := by
  intro hall
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let F := ULift.{u} (ZMod 5)
  have hFq : Fintype.card F = 5 := by rw [Fintype.card_ulift, ZMod.card]
  have hiff := hall (F := F) (n := 2 * (3 + 1)) (δ := 3)
    (by omega) (by rw [hFq]; omega) (dvd_mul_left _ _)
  obtain ⟨hV, hno⟩ := erratum3_ell_two_subspace_counterexample (F := F) (δ := 3)
    (by omega) (by rw [hFq]; omega)
  have hV' : ∃ V : Fin ((2 * (3 + 1)) / (3 + 1)) →
      {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2},
      Function.Injective V ∧ ∀ i, subspaceInterCount V i ≤ Fintype.card F - 3 := by
    simpa [Nat.mul_div_cancel _ (by omega : 0 < 3 + 1)] using hV
  exact hno (hiff.mpr hV')

/-- **Erratum 3 disproof (Theorem 2', )**: the literal projective-plane
characterization in `main.tex` lines 424–426 omitting `3 * (δ + 1) ≤ n` is false (refuted at
`q = 5, δ = 3, n = 8`). -/
theorem erratum3_theorem2_prime_disproof :
    ¬ (∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n δ : ℕ},
      2 ≤ δ → δ + 1 ≤ Fintype.card F → (δ + 1) ∣ n →
      ((∃ C : TauCeti.LinearCode F (Fin n),
        C ≠ ⊥ ∧ HasDisjointMdsRepairGroups C 2 δ ∧
        (C : Set (Fin n → F)).hammingMinDist = 2 * δ + 2 ∧
        2 * δ + 2 = TauCeti.localityBound n (Module.finrank F C) 2 δ) ↔
      ∃ L : Fin (n / (δ + 1)) → ℙ F (Fin 3 → F),
        Function.Injective L ∧ ∀ i, lineInterCount L i ≤ Fintype.card F - δ)) := by
  intro hall
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let F := ULift.{u} (ZMod 5)
  have hFq : Fintype.card F = 5 := by rw [Fintype.card_ulift, ZMod.card]
  have hiff := hall (F := F) (n := 2 * (3 + 1)) (δ := 3)
    (by omega) (by rw [hFq]; omega) (dvd_mul_left _ _)
  obtain ⟨hL, hno⟩ := erratum3_ell_two_line_counterexample (F := F) (δ := 3)
    (by omega) (by rw [hFq]; omega)
  have hL' : ∃ L : Fin ((2 * (3 + 1)) / (3 + 1)) → ℙ F (Fin 3 → F),
      Function.Injective L ∧ ∀ i, lineInterCount L i ≤ Fintype.card F - 3 := by
    simpa [Nat.mul_div_cancel _ (by omega : 0 < 3 + 1)] using hL
  exact hno (hiff.mpr hL')

end Erratum3

end Papers.arxiv_2202_03301
