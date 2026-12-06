module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Sam
Hopkins, "A note on Möbius functions of upho posets", arXiv:2202.12103,
https://arxiv.org/abs/2202.12103 (Electron. J. Combin., 2022, https://doi.org/10.37236/11084).
Original paper copyright (c) 2022 Sam Hopkins, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2202_12103.Defs
public import Papers.arxiv_2202_12103.MeetSemilattice
public import Papers.arxiv_2202_12103.PartitionLattice

import PaperLib.Combinatorics.Enumerative.Twelvefold
import PaperLib.Order.Partition.Coarsening
import PaperLib.Order.Partition.Mobius
import Mathlib.Algebra.BigOperators.Intervals
import Papers.arxiv_2202_12103.MainTheorem
import TauCeti.Order.Partition.Finpartition

/-!
# Set Partitions into `n` Blocks as an Upho Lattice Extending $\Pi_{n+1}$

This module formalizes the `n`-block set-partition poset `NBlockPartitionPoset n` from Sam Hopkins,
*A note on Möbius functions of upho posets* (`arXiv:2202.12103`), inside
`namespace Papers.arxiv_2202_12103` under standard Lean axioms:

- **Carrier and partial order**: `NBlockPartitionPoset n`, whose elements are partitions of
  `Finset.Icc 1 k` (`n ≤ k`) into `n` blocks, ordered by `π₁ ≤ π₂` iff every block of `π₁` is a
  subset of some block of `π₂`, with minimum element `⊥` on `Finset.Icc 1 n`.
- **Grading and Stirling rank counts**: `GradeMinOrder ℕ (NBlockPartitionPoset n)` with
  `grade ℕ π = π.size - n`, `IsFiniteTypeGraded`, `LocallyFiniteOrder`, and level counts
  `(rankLevelFinset (NBlockPartitionPoset n) d).card = Nat.stirlingSecond (n + d) n`.
- **Upper homogeneity and lattice structure**: explicit principal-filter order isomorphism
  `iciOrderIsoNBlockPartitionPoset π : Set.Ici π ≃o NBlockPartitionPoset n` yielding `IsUpho`,
  and explicit binary joins and meets yielding `Lattice (NBlockPartitionPoset n)`.
- **Generating functions and $\Pi_{n+1}$ extension**: explicit order isomorphism
  `finpartitionSuccOrderIsoAtomJoinNBlock n : Finpartition univ ≃o ↥(atomJoinSubposet ...)`,
  product formulas for `rankGenFun` and `charGenFun`, and identification of `charGenFun` with
  `charPoly` of $\Pi_{n+1}$.

## Source correspondence

- `upho_moebius.tex`:
  - Example 3 (, ll. 91–93): `NBlockPartitionPoset`,
    `instIsUphoNBlockPartitionPoset`, `coeff_sub_rankGenFun_nBlockPartitionPoset`,
    `rankGenFun_nBlockPartitionPoset_mul_prod`, `rankGenFun_nBlockPartitionPoset_eq_invOfUnit`,
    `rankGenFun_nBlockPartitionPoset_eq_inv`, `charGenFun_nBlockPartitionPoset_eq_prod`,
    `charGenFun_nBlockPartitionPoset_eq_charPoly_finpartition`.
  - Lattice property (l. 103): `instLatticeNBlockPartitionPoset`.
  - Remark 3 (, l. 137): `finpartitionSuccOrderIsoAtomJoinNBlock`.

## Formalization Notes

None.
-/

public section

open Finset PowerSeries

namespace Papers.arxiv_2202_12103

/-! ### 1. Carrier, partial order, and minimum element -/

section Carrier

/-- The poset of partitions of `{1, ..., k}` (`Finset.Icc 1 k`, for some `k ≥ n`) into `n`
nonempty blocks, ordered by blockwise inclusion. -/
structure NBlockPartitionPoset (n : ℕ) where
  /-- Upper endpoint `k` of the ground interval `Finset.Icc 1 k`. -/
  size : ℕ
  /-- The ground interval has size at least `n`. -/
  n_le_size : n ≤ size
  /-- Partition of `Finset.Icc 1 size` into `n` blocks. -/
  partition : Finpartition (Finset.Icc 1 size)
  /-- The partition has exactly `n` blocks. -/
  card_parts : #partition.parts = n

private lemma card_Icc_one (k : ℕ) : #(Finset.Icc 1 k) = k := by
  rw [Nat.card_Icc]
  omega

private lemma sdiff_Icc_one_card {k l : ℕ} (hkl : k ≤ l) :
    #(Finset.Icc 1 l \ Finset.Icc 1 k) = l - k := by
  rw [Finset.card_sdiff_of_subset (Finset.Icc_subset_Icc_right hkl), card_Icc_one, card_Icc_one]

/-- Two elements of `NBlockPartitionPoset n` are equal if and only if they have the same set of
blocks in `Finset (Finset ℕ)`. -/
@[ext]
theorem NBlockPartitionPoset.ext_parts {n : ℕ} {π₁ π₂ : NBlockPartitionPoset n}
    (h : π₁.partition.parts = π₂.partition.parts) : π₁ = π₂ := by
  have hIcc : Finset.Icc 1 π₁.size = Finset.Icc 1 π₂.size := by
    rw [← π₁.partition.sup_parts, h, π₂.partition.sup_parts]
  have hsize : π₁.size = π₂.size := by
    have hc := congrArg Finset.card hIcc
    rwa [card_Icc_one, card_Icc_one] at hc
  cases π₁ with
  | mk s₁ hs₁ P₁ hc₁ =>
    cases π₂ with
    | mk s₂ hs₂ P₂ hc₂ =>
      dsimp only at hsize h
      subst hsize
      have hP : P₁ = P₂ := Finpartition.ext h
      subst hP
      rfl

/-- Decidable equality on `NBlockPartitionPoset n` via equality of block finsets. -/
instance instDecidableEqNBlockPartitionPoset (n : ℕ) : DecidableEq (NBlockPartitionPoset n) :=
  fun π₁ π₂ ↦
    decidable_of_iff (π₁.partition.parts = π₂.partition.parts)
      ⟨NBlockPartitionPoset.ext_parts, fun h ↦ by rw [h]⟩

/-- Blockwise inclusion order on `NBlockPartitionPoset n`: `π₁ ≤ π₂` iff every block of `π₁` is a
subset of some block of `π₂`. -/
instance instLENBlockPartitionPoset (n : ℕ) : LE (NBlockPartitionPoset n) where
  le π₁ π₂ := ∀ B₁ ∈ π₁.partition.parts, ∃ B₂ ∈ π₂.partition.parts, B₁ ⊆ B₂

/-- Characterization of `≤` on `NBlockPartitionPoset n` directly in terms of blocks. -/
@[simp, grind =]
theorem nBlockPartitionPoset_le_iff {n : ℕ} {π₁ π₂ : NBlockPartitionPoset n} :
    π₁ ≤ π₂ ↔ ∀ B₁ ∈ π₁.partition.parts, ∃ B₂ ∈ π₂.partition.parts, B₁ ⊆ B₂ :=
  Iff.rfl

/-- Decidable order relation on `NBlockPartitionPoset n`. -/
instance instDecidableLENBlockPartitionPoset (n : ℕ) : DecidableLE (NBlockPartitionPoset n) :=
  fun π₁ π₂ ↦ inferInstanceAs (Decidable (∀ B₁ ∈ π₁.partition.parts, ∃ B₂ ∈ π₂.partition.parts,
    B₁ ⊆ B₂))

/-- When `n = 0`, every element of `NBlockPartitionPoset 0` has `size = 0`. -/
theorem NBlockPartitionPoset.size_eq_zero_of_zero (π : NBlockPartitionPoset 0) : π.size = 0 := by
  have hIcc : Finset.Icc 1 π.size = ∅ :=
    π.partition.parts_eq_empty_iff.mp (Finset.card_eq_zero.mp π.card_parts)
  have hc := congrArg Finset.card hIcc
  rwa [card_Icc_one, Finset.card_empty] at hc

/-- Monotonicity of `size` with respect to `≤` on `NBlockPartitionPoset n`. -/
theorem NBlockPartitionPoset.size_le_of_le {n : ℕ} {π₁ π₂ : NBlockPartitionPoset n}
    (h : π₁ ≤ π₂) : π₁.size ≤ π₂.size := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [π₁.size_eq_zero_of_zero]
    exact Nat.zero_le _
  · have hmem : π₁.size ∈ Finset.Icc 1 π₁.size :=
      Finset.mem_Icc.mpr ⟨by have := π₁.n_le_size; omega, le_rfl⟩
    obtain ⟨B₁, hB₁, hxB₁⟩ := π₁.partition.exists_mem hmem
    obtain ⟨B₂, hB₂, hsub⟩ := h B₁ hB₁
    exact (Finset.mem_Icc.mp (π₂.partition.subset hB₂ (hsub hxB₁))).2

/-- `NBlockPartitionPoset n` is a partial order under blockwise inclusion. -/
instance instPartialOrderNBlockPartitionPoset (n : ℕ) : PartialOrder (NBlockPartitionPoset n) where
  le_refl π B hB := ⟨B, hB, Subset.rfl⟩
  le_trans π₁ π₂ π₃ h₁₂ h₂₃ B₁ hB₁ := by
    obtain ⟨B₂, hB₂, hsub₁₂⟩ := h₁₂ B₁ hB₁
    obtain ⟨B₃, hB₃, hsub₂₃⟩ := h₂₃ B₂ hB₂
    exact ⟨B₃, hB₃, hsub₁₂.trans hsub₂₃⟩
  le_antisymm π₁ π₂ h₁₂ h₂₁ := by
    have hsize : π₁.size = π₂.size :=
      le_antisymm (NBlockPartitionPoset.size_le_of_le h₁₂)
        (NBlockPartitionPoset.size_le_of_le h₂₁)
    cases π₁ with
    | mk s₁ hs₁ P₁ hc₁ =>
      cases π₂ with
      | mk s₂ hs₂ P₂ hc₂ =>
        dsimp only at hsize
        subst hsize
        have hP : P₁ = P₂ := le_antisymm (show P₁ ≤ P₂ from h₁₂) (show P₂ ≤ P₁ from h₂₁)
        subst hP
        rfl

/-- On elements of equal `size`, `π₁ ≤ π₂` forces equality because both partitions have `n`
blocks. -/
theorem NBlockPartitionPoset.eq_of_le_of_size_eq {n : ℕ} {π₁ π₂ : NBlockPartitionPoset n}
    (h : π₁ ≤ π₂) (hsize : π₁.size = π₂.size) : π₁ = π₂ := by
  cases π₁ with
  | mk s₁ hs₁ P₁ hc₁ =>
    cases π₂ with
    | mk s₂ hs₂ P₂ hc₂ =>
      dsimp only at hsize
      subst hsize
      have hP : P₁ = P₂ := Finpartition.eq_of_le_of_card_parts_le (show P₁ ≤ P₂ from h) (by omega)
      subst hP
      rfl

/-- Strict inequality in `NBlockPartitionPoset n` implies strict inequality of `size`. -/
theorem NBlockPartitionPoset.size_lt_of_lt {n : ℕ} {π₁ π₂ : NBlockPartitionPoset n}
    (h : π₁ < π₂) : π₁.size < π₂.size :=
  lt_of_le_of_ne (NBlockPartitionPoset.size_le_of_le h.le) fun hsize ↦
    h.ne (NBlockPartitionPoset.eq_of_le_of_size_eq h.le hsize)

/-- Minimum element `⊥` of `NBlockPartitionPoset n`: the discrete partition of `Finset.Icc 1 n`
into `n` singleton blocks. -/
instance instOrderBotNBlockPartitionPoset (n : ℕ) : OrderBot (NBlockPartitionPoset n) where
  bot := ⟨n, le_rfl, ⊥, by rw [Finpartition.card_bot, card_Icc_one]⟩
  bot_le π B₁ hB₁ := by
    obtain ⟨a, ha, rfl⟩ := Finpartition.mem_bot_iff.mp hB₁
    have ha' : a ∈ Finset.Icc 1 π.size := Finset.Icc_subset_Icc_right π.n_le_size ha
    exact ⟨π.partition.part a, π.partition.part_mem.mpr ha',
      Finset.singleton_subset_iff.mpr (π.partition.mem_part_self.mpr ha')⟩

@[simp, grind =]
theorem NBlockPartitionPoset.bot_size (n : ℕ) : (⊥ : NBlockPartitionPoset n).size = n := rfl

@[simp, grind =]
theorem NBlockPartitionPoset.bot_partition (n : ℕ) :
    (⊥ : NBlockPartitionPoset n).partition = ⊥ := rfl

/-- When `n = 0`, `NBlockPartitionPoset 0` has a unique element `⊥`. -/
instance instUniqueNBlockPartitionPosetZero : Unique (NBlockPartitionPoset 0) where
  default := ⊥
  uniq π := NBlockPartitionPoset.ext_parts <| by
    rw [Finset.card_eq_zero.mp π.card_parts,
      Finset.card_eq_zero.mp (⊥ : NBlockPartitionPoset 0).card_parts]

/-- For `1 ≤ n`, `NBlockPartitionPoset n` is nontrivial. -/
theorem nontrivial_nBlockPartitionPoset {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (NBlockPartitionPoset n) := by
  have h1 : ({1} : Finset ℕ) ∈ (⊥ : Finpartition (Finset.Icc 1 (n + 1))).parts :=
    Finpartition.mem_bot_iff.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
  have hn1 : ({n + 1} : Finset ℕ) ∈ (⊥ : Finpartition (Finset.Icc 1 (n + 1))).parts :=
    Finpartition.mem_bot_iff.mpr ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
  have hne : ({1} : Finset ℕ) ≠ {n + 1} := fun hEq ↦ by
    have := Finset.singleton_injective hEq; omega
  let P := (⊥ : Finpartition (Finset.Icc 1 (n + 1))).mergeParts h1 hn1
  have hcard : #P.parts = n := by
    have hadd :=
      (⊥ : Finpartition (Finset.Icc 1 (n + 1))).card_parts_mergeParts_add_one h1 hn1 hne
    change #P.parts + 1 = _ at hadd
    rw [Finpartition.card_bot, card_Icc_one] at hadd
    omega
  refine ⟨⊥, ⟨n + 1, by omega, P, hcard⟩, fun hEq ↦ ?_⟩
  have hsize := congrArg NBlockPartitionPoset.size hEq
  dsimp only [NBlockPartitionPoset.bot_size] at hsize
  omega

end Carrier

/-! ### 2. `ℕ`-grading, finite type, and Stirling level counts -/

section Grading

private lemma covBy_size_nBlockPartitionPoset {n : ℕ} {π₁ π₂ : NBlockPartitionPoset n}
    (hcov : π₁ ⋖ π₂) : π₁.size + 1 = π₂.size := by
  have hlt : π₁.size < π₂.size := NBlockPartitionPoset.size_lt_of_lt hcov.lt
  by_contra hne
  have hklt : π₁.size + 1 < π₂.size := by omega
  have hn1 : 1 ≤ n := by
    rcases eq_or_ne n 0 with rfl | hn0
    · have := π₂.size_eq_zero_of_zero; omega
    · omega
  let k := π₁.size
  have hu : Finset.Icc 1 k ⊆ Finset.Icc 1 (k + 1) := Finset.Icc_subset_Icc_right (Nat.le_succ k)
  have hsdiff_eq : Finset.Icc 1 (k + 1) \ Finset.Icc 1 k = {k + 1} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
    omega
  let P_ext : Finpartition (Finset.Icc 1 (k + 1)) :=
    Finpartition.disjUnionCompl hu π₁.partition ⊥
  have hsing_mem : ({k + 1} : Finset ℕ) ∈ P_ext.parts := by
    rw [Finpartition.parts_disjUnionCompl]
    refine Finset.mem_union_right _ (Finpartition.mem_bot_iff.mpr ⟨k + 1, ?_, rfl⟩)
    rw [hsdiff_eq, Finset.mem_singleton]
  have hcard_ext : #P_ext.parts = n + 1 := by
    rw [Finpartition.card_parts_disjUnionCompl, π₁.card_parts, Finpartition.card_bot,
      hsdiff_eq, Finset.card_singleton]
  have hk1_mem₂ : k + 1 ∈ Finset.Icc 1 π₂.size := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let D := π₂.partition.part (k + 1)
  have hD_mem : D ∈ π₂.partition.parts := π₂.partition.part_mem.mpr hk1_mem₂
  have hk1_D : {k + 1} ⊆ D :=
    Finset.singleton_subset_iff.mpr (π₂.partition.mem_part_self.mpr hk1_mem₂)
  by_cases hex : ∃ B₀ ∈ π₁.partition.parts, B₀ ⊆ D
  · obtain ⟨B₀, hB₀, hB₀D⟩ := hex
    have hB₀_ext : B₀ ∈ P_ext.parts := by
      rw [Finpartition.parts_disjUnionCompl]; exact Finset.mem_union_left _ hB₀
    have hB₀_ne : B₀ ≠ {k + 1} := fun hEq ↦ by
      have := (Finset.mem_Icc.mp
        (π₁.partition.subset hB₀ (hEq ▸ Finset.mem_singleton_self (k + 1)))).2
      omega
    let M := P_ext.mergeParts hB₀_ext hsing_mem
    have hcardM : #M.parts = n := by
      have hadd := P_ext.card_parts_mergeParts_add_one hB₀_ext hsing_mem hB₀_ne
      change #M.parts + 1 = #P_ext.parts at hadd
      omega
    let π' : NBlockPartitionPoset n := ⟨k + 1, by have := π₁.n_le_size; omega, M, hcardM⟩
    have h₁ : π₁ < π' := lt_of_le_of_ne
      (fun B hB ↦ P_ext.le_mergeParts hB₀_ext hsing_mem
        (by rw [Finpartition.parts_disjUnionCompl]; exact Finset.mem_union_left _ hB))
      (fun hEq ↦ by have := congrArg NBlockPartitionPoset.size hEq; dsimp [π', k] at this; omega)
    have h₂ : π' < π₂ := lt_of_le_of_ne
      (fun K hK ↦ by
        rw [Finpartition.parts_mergeParts] at hK
        rcases Finset.mem_insert.mp hK with rfl | hK_er
        · exact ⟨D, hD_mem, Finset.union_subset hB₀D hk1_D⟩
        · have hK_ext : K ∈ P_ext.parts :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hK_er)
          rw [Finpartition.parts_disjUnionCompl] at hK_ext
          rcases Finset.mem_union.mp hK_ext with hK₁ | hK_bot
          · exact hcov.lt.le K hK₁
          · obtain ⟨x, hx, rfl⟩ := Finpartition.mem_bot_iff.mp hK_bot
            rw [hsdiff_eq, Finset.mem_singleton] at hx
            exact (Finset.ne_of_mem_erase hK_er (congrArg singleton hx)).elim)
      (fun hEq ↦ by have := congrArg NBlockPartitionPoset.size hEq; dsimp [π'] at this; omega)
    exact hcov.2 h₁ h₂
  · push Not at hex
    let parent (B : Finset ℕ) : Finset ℕ :=
      if hB : B ∈ π₁.partition.parts then
        π₂.partition.part (B.min' (π₁.partition.nonempty_of_mem_parts hB))
      else ∅
    have hparent_sub {B : Finset ℕ} (hB : B ∈ π₁.partition.parts) :
        parent B ∈ π₂.partition.parts ∧ B ⊆ parent B := by
      obtain ⟨C, hC, hBC⟩ := hcov.lt.le B hB
      have hEq : parent B = C := by
        simp only [parent, hB, ↓reduceDIte]
        exact π₂.partition.part_eq_of_mem hC (hBC (Finset.min'_mem B _))
      rw [hEq]
      exact ⟨hC, hBC⟩
    have hmaps : Set.MapsTo parent π₁.partition.parts (π₂.partition.parts.erase D) := by
      intro B hB
      obtain ⟨hpar_mem, hBpar⟩ := hparent_sub hB
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hEq ↦ hex B hB (hEq ▸ hBpar), hpar_mem⟩)
    have hcard_lt : #(π₂.partition.parts.erase D) < #π₁.partition.parts := by
      rw [Finset.card_erase_of_mem hD_mem, π₁.card_parts, π₂.card_parts]; omega
    obtain ⟨B₁, hB₁, B₂, hB₂, hB₁₂, hparEq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
    have hB₁_ext : B₁ ∈ P_ext.parts := by
      rw [Finpartition.parts_disjUnionCompl]; exact Finset.mem_union_left _ hB₁
    have hB₂_ext : B₂ ∈ P_ext.parts := by
      rw [Finpartition.parts_disjUnionCompl]; exact Finset.mem_union_left _ hB₂
    let M := P_ext.mergeParts hB₁_ext hB₂_ext
    have hcardM : #M.parts = n := by
      have hadd := P_ext.card_parts_mergeParts_add_one hB₁_ext hB₂_ext hB₁₂
      change #M.parts + 1 = #P_ext.parts at hadd
      omega
    let π' : NBlockPartitionPoset n := ⟨k + 1, by have := π₁.n_le_size; omega, M, hcardM⟩
    have h₁ : π₁ < π' := lt_of_le_of_ne
      (fun B hB ↦ P_ext.le_mergeParts hB₁_ext hB₂_ext
        (by rw [Finpartition.parts_disjUnionCompl]; exact Finset.mem_union_left _ hB))
      (fun hEq ↦ by have := congrArg NBlockPartitionPoset.size hEq; dsimp [π', k] at this; omega)
    have h₂ : π' < π₂ := lt_of_le_of_ne
      (fun K hK ↦ by
        rw [Finpartition.parts_mergeParts] at hK
        rcases Finset.mem_insert.mp hK with rfl | hK_er
        · obtain ⟨hpar_mem, hsub₁⟩ := hparent_sub hB₁
          obtain ⟨_, hsub₂⟩ := hparent_sub hB₂
          exact ⟨parent B₁, hpar_mem, Finset.union_subset hsub₁ (hparEq ▸ hsub₂)⟩
        · have hK_ext : K ∈ P_ext.parts :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hK_er)
          rw [Finpartition.parts_disjUnionCompl] at hK_ext
          rcases Finset.mem_union.mp hK_ext with hK₁ | hK_bot
          · exact hcov.lt.le K hK₁
          · obtain ⟨x, hx, rfl⟩ := Finpartition.mem_bot_iff.mp hK_bot
            rw [hsdiff_eq, Finset.mem_singleton] at hx
            exact hx ▸ ⟨D, hD_mem, hk1_D⟩)
      (fun hEq ↦ by have := congrArg NBlockPartitionPoset.size hEq; dsimp [π'] at this; omega)
    exact hcov.2 h₁ h₂

/-- `ℕ`-grading on `NBlockPartitionPoset n`, given by `grade ℕ π = π.size - n`. -/
instance instGradeOrderNBlockPartitionPoset (n : ℕ) :
    GradeOrder ℕ (NBlockPartitionPoset n) where
  grade π := π.size - n
  grade_strictMono π₁ π₂ hlt := by
    dsimp only
    have hsize := NBlockPartitionPoset.size_lt_of_lt hlt
    have hn := π₁.n_le_size
    omega
  covBy_grade π₁ π₂ hcov := by
    rw [Nat.covBy_iff_add_one_eq]
    have hcov_sz := covBy_size_nBlockPartitionPoset hcov
    have hn := π₁.n_le_size
    omega

/-- `GradeMinOrder ℕ` on `NBlockPartitionPoset n`. -/
instance instGradeMinOrderNBlockPartitionPoset (n : ℕ) :
    GradeMinOrder ℕ (NBlockPartitionPoset n) :=
  { instGradeOrderNBlockPartitionPoset n with
    isMin_grade := fun π hπ ↦ by
      have hbot : π = ⊥ := hπ.eq_bot
      change IsMin (π.size - n)
      rw [hbot, NBlockPartitionPoset.bot_size, Nat.sub_self]
      exact isMin_bot }

@[simp, grind =]
theorem grade_nBlockPartitionPoset {n : ℕ} (π : NBlockPartitionPoset n) :
    grade ℕ π = π.size - n := rfl

/-- An element `a : NBlockPartitionPoset n` is an atom if and only if `a.size = n + 1`. -/
theorem isAtom_nBlockPartitionPoset_iff {n : ℕ} {a : NBlockPartitionPoset n} :
    IsAtom a ↔ a.size = n + 1 := by
  constructor
  · intro ha
    have hcov : grade ℕ (⊥ : NBlockPartitionPoset n) ⋖ grade ℕ a := ha.bot_covBy.grade ℕ
    rw [grade_bot, Nat.bot_eq_zero, grade_nBlockPartitionPoset, Nat.covBy_iff_add_one_eq] at hcov
    have hn := a.n_le_size
    omega
  · intro hsize
    refine ⟨fun hbot ↦ ?_, fun b hba ↦ ?_⟩
    · rw [hbot, NBlockPartitionPoset.bot_size] at hsize; omega
    · have hlt : b.size < a.size := NBlockPartitionPoset.size_lt_of_lt hba
      have hb_eq : b.size = n := le_antisymm (by omega) b.n_le_size
      exact (NBlockPartitionPoset.eq_of_le_of_size_eq bot_le hb_eq.symm).symm

private def nBlockRankLevelEquiv (n d : ℕ) :
    {π : NBlockPartitionPoset n // grade ℕ π = d} ≃
      {P : Finpartition (Finset.Icc 1 (n + d)) // #P.parts = n} where
  toFun π :=
    ⟨π.1.partition.copy (by
        have hgr : π.1.size - n = d := π.2
        have hn := π.1.n_le_size
        rw [show π.1.size = n + d by omega]),
      by rw [Finpartition.copy_parts, π.1.card_parts]⟩
  invFun P :=
    ⟨⟨n + d, Nat.le_add_right n d, P.1, P.2⟩, by
      rw [grade_nBlockPartitionPoset, Nat.add_sub_cancel_left]⟩
  left_inv _ := Subtype.ext <| NBlockPartitionPoset.ext_parts <| by
    dsimp only; exact Finpartition.copy_parts _ _
  right_inv _ := Subtype.ext <| Finpartition.ext <| by
    dsimp only; exact Finpartition.copy_parts _ _

/-- `NBlockPartitionPoset n` has finite rank levels for every `n : ℕ`. -/
instance instIsFiniteTypeGradedNBlockPartitionPoset (n : ℕ) :
    IsFiniteTypeGraded (NBlockPartitionPoset n) where
  finite_rankLevel d := by
    rw [Order.rankLevel_def]
    have : Finite {π : NBlockPartitionPoset n // grade ℕ π = d} :=
      Finite.of_equiv _ (nBlockRankLevelEquiv n d).symm
    exact Set.toFinite {p : NBlockPartitionPoset n | grade ℕ p = d}

/-- `NBlockPartitionPoset n` is locally finite. -/
noncomputable instance instLocallyFiniteOrderNBlockPartitionPoset (n : ℕ) :
    LocallyFiniteOrder (NBlockPartitionPoset n) :=
  locallyFiniteOrderOfFiniteTypeGraded

/-- `NBlockPartitionPoset n` has finite principal order ideals. -/
noncomputable instance instLocallyFiniteOrderBotNBlockPartitionPoset (n : ℕ) :
    LocallyFiniteOrderBot (NBlockPartitionPoset n) :=
  locallyFiniteOrderBotOfFiniteTypeGraded

/-- The `d`-th rank level of `NBlockPartitionPoset n` has cardinality equal to the Stirling number
of the second kind `Nat.stirlingSecond (n + d) n`. -/
@[simp, grind =]
theorem card_rankLevelFinset_nBlockPartitionPoset (n d : ℕ) :
    (rankLevelFinset (NBlockPartitionPoset n) d).card = Nat.stirlingSecond (n + d) n := by
  let S := rankLevelFinset (NBlockPartitionPoset n) d
  have hcard : S.card = Fintype.card {π : NBlockPartitionPoset n // π ∈ S} :=
    (Fintype.card_coe S).symm
  have heq :
      Fintype.card {π : NBlockPartitionPoset n // π ∈ S} =
        Fintype.card {P : Finpartition (Finset.Icc 1 (n + d)) // #P.parts = n} :=
    Fintype.card_congr <|
      (Equiv.subtypeEquivRight fun _ ↦ mem_rankLevelFinset).trans (nBlockRankLevelEquiv n d)
  rw [hcard, heq, Fintype.card_subtype, Finpartition.card_filter_card_parts_eq, card_Icc_one]

/-- Over any semiring `R`, the coefficient of `X ^ d` in `rankGenFun R (NBlockPartitionPoset n)`
is `Nat.stirlingSecond (n + d) n`. -/
theorem coeff_rankGenFun_nBlockPartitionPoset (R : Type*) [Semiring R] (n d : ℕ) :
    PowerSeries.coeff d (rankGenFun R (NBlockPartitionPoset n)) =
      (Nat.stirlingSecond (n + d) n : R) := by
  rw [coeff_rankGenFun, card_rankLevelFinset_nBlockPartitionPoset]

/-- Over any semiring `R`, for `n ≤ k`, the coefficient of `X ^ (k - n)` in
`rankGenFun R (NBlockPartitionPoset n)` is `Nat.stirlingSecond k n`. -/
theorem coeff_sub_rankGenFun_nBlockPartitionPoset (R : Type*) [Semiring R] {n k : ℕ}
    (hkn : n ≤ k) :
    PowerSeries.coeff (k - n) (rankGenFun R (NBlockPartitionPoset n)) =
      (Nat.stirlingSecond k n : R) := by
  rw [coeff_rankGenFun_nBlockPartitionPoset, Nat.add_sub_of_le hkn]

end Grading

/-! ### 3. Upper homogeneity (`IsUpho`) -/

section Upho

private noncomputable def contractMap {n : ℕ} (π : NBlockPartitionPoset n) (x : ℕ) : ℕ :=
  if hx : x ∈ Finset.Icc 1 π.size then
    1 + (π.partition.blockEnumEquiv.symm ⟨π.partition.part x, π.partition.part_mem.mpr hx⟩).val
  else
    x - π.size + n

private lemma contractMap_of_mem {n : ℕ} (π : NBlockPartitionPoset n) {x : ℕ}
    (hx : x ∈ Finset.Icc 1 π.size) :
    contractMap π x =
      1 + (π.partition.blockEnumEquiv.symm
        ⟨π.partition.part x, π.partition.part_mem.mpr hx⟩).val := by
  simp only [contractMap, hx, ↓reduceDIte]

private lemma contractMap_of_notMem {n : ℕ} (π : NBlockPartitionPoset n) {x : ℕ}
    (hx : x ∉ Finset.Icc 1 π.size) : contractMap π x = x - π.size + n := by
  simp only [contractMap, hx, ↓reduceDIte]

private lemma contractMap_mem_Icc_of_mem {n : ℕ} (π : NBlockPartitionPoset n) {x : ℕ}
    (hx : x ∈ Finset.Icc 1 π.size) : contractMap π x ∈ Finset.Icc 1 n := by
  rw [contractMap_of_mem π hx]
  have hlt :=
    (π.partition.blockEnumEquiv.symm ⟨π.partition.part x, π.partition.part_mem.mpr hx⟩).isLt
  have hc := π.card_parts
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma contractMap_image_Icc {n : ℕ} (π : NBlockPartitionPoset n) (d : ℕ) :
    (Finset.Icc 1 (π.size + d)).image (contractMap π) = Finset.Icc 1 (n + d) := by
  apply Finset.Subset.antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    by_cases hx_le : x ∈ Finset.Icc 1 π.size
    · exact Finset.Icc_subset_Icc_right (Nat.le_add_right n d)
        (contractMap_mem_Icc_of_mem π hx_le)
    · rw [contractMap_of_notMem π hx_le]
      have hx' := Finset.mem_Icc.mp hx
      have hgt : π.size < x := by
        by_contra hle
        exact hx_le (Finset.mem_Icc.mpr ⟨hx'.1, le_of_not_gt hle⟩)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.mp hy
    by_cases hyn : y ≤ n
    · have hi_lt : y - 1 < #π.partition.parts := by have := π.card_parts; omega
      let i : Fin #π.partition.parts := ⟨y - 1, hi_lt⟩
      let B := π.partition.blockEnumEquiv i
      obtain ⟨x, hxB⟩ := π.partition.nonempty_of_mem_parts B.2
      have hx_mem : x ∈ Finset.Icc 1 π.size := π.partition.subset B.2 hxB
      refine Finset.mem_image.mpr
        ⟨x, Finset.Icc_subset_Icc_right (Nat.le_add_right π.size d) hx_mem, ?_⟩
      rw [contractMap_of_mem π hx_mem]
      have hpart :
          (⟨π.partition.part x, π.partition.part_mem.mpr hx_mem⟩ : π.partition.parts) = B :=
        Subtype.ext (π.partition.part_eq_of_mem B.2 hxB)
      rw [hpart, Equiv.symm_apply_apply]
      change 1 + (y - 1) = y
      omega
    · let x := y - n + π.size
      have hn_le := π.n_le_size
      have hx_mem : x ∈ Finset.Icc 1 (π.size + d) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hx_not : x ∉ Finset.Icc 1 π.size := fun hx_in ↦ by
        have := (Finset.mem_Icc.mp hx_in).2; omega
      refine Finset.mem_image.mpr ⟨x, hx_mem, ?_⟩
      rw [contractMap_of_notMem π hx_not]
      omega

private lemma contractMap_eq_iff_of_mem {n : ℕ} (π : NBlockPartitionPoset n) {x y : ℕ}
    (hx : x ∈ Finset.Icc 1 π.size) (hy : y ∈ Finset.Icc 1 π.size) :
    contractMap π y = contractMap π x ↔ y ∈ π.partition.part x := by
  rw [contractMap_of_mem π hy, contractMap_of_mem π hx]
  constructor
  · intro hEq
    have hfin :
        π.partition.blockEnumEquiv.symm ⟨π.partition.part y, π.partition.part_mem.mpr hy⟩ =
          π.partition.blockEnumEquiv.symm ⟨π.partition.part x, π.partition.part_mem.mpr hx⟩ :=
      Fin.ext (by omega)
    have hpart : π.partition.part y = π.partition.part x :=
      congrArg Subtype.val (π.partition.blockEnumEquiv.symm.injective hfin)
    rw [← hpart]
    exact π.partition.mem_part_self.mpr hy
  · intro hyx
    have hsub :
        (⟨π.partition.part y, π.partition.part_mem.mpr hy⟩ : π.partition.parts) =
          ⟨π.partition.part x, π.partition.part_mem.mpr hx⟩ :=
      Subtype.ext ((π.partition.mem_part_iff_part_eq_part hy hx).mp hyx)
    rw [hsub]

private lemma gt_size_of_mem_of_notMem {k d z : ℕ} (hbig : z ∈ Finset.Icc 1 (k + d))
    (hnot : z ∉ Finset.Icc 1 k) : k < z := by
  by_contra hle
  exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hbig).1, le_of_not_gt hle⟩)

private lemma comap_bot_contractMap_le_iff {n : ℕ} (π : NBlockPartitionPoset n) (d : ℕ)
    (Q : Finpartition (Finset.Icc 1 (π.size + d))) :
    (⊥ : Finpartition ((Finset.Icc 1 (π.size + d)).image (contractMap π))).comap
        (contractMap π) ≤ Q ↔
      ∀ B ∈ π.partition.parts, ∃ C ∈ Q.parts, B ⊆ C := by
  rw [Finpartition.le_iff_forall_part_subset]
  constructor
  · intro h B hB
    obtain ⟨x, hxB⟩ := π.partition.nonempty_of_mem_parts hB
    have hx_in : x ∈ Finset.Icc 1 π.size := π.partition.subset hB hxB
    have hx_big := Finset.Icc_subset_Icc_right (Nat.le_add_right π.size d) hx_in
    refine ⟨Q.part x, Q.part_mem.mpr hx_big, ?_⟩
    rw [← π.partition.part_eq_of_mem hB hxB]
    intro y hyB
    have hy_in : y ∈ Finset.Icc 1 π.size := π.partition.part_subset x hyB
    refine h x ?_
    rw [Finpartition.part_comap_bot hx_big, Finset.mem_filter]
    exact ⟨Finset.Icc_subset_Icc_right (Nat.le_add_right π.size d) hy_in,
      (contractMap_eq_iff_of_mem π hx_in hy_in).mpr hyB⟩
  · intro h x y hy
    by_cases hx_big : x ∈ Finset.Icc 1 (π.size + d)
    · rw [Finpartition.part_comap_bot hx_big, Finset.mem_filter] at hy
      obtain ⟨hy_big, hfyx⟩ := hy
      by_cases hx_in : x ∈ Finset.Icc 1 π.size
      · have hy_in : y ∈ Finset.Icc 1 π.size := by
          by_contra hy_not
          have := contractMap_of_notMem π hy_not
          have := (Finset.mem_Icc.mp (contractMap_mem_Icc_of_mem π hx_in)).2
          have := gt_size_of_mem_of_notMem hy_big hy_not
          omega
        obtain ⟨C, hC, hsub⟩ := h (π.partition.part x) (π.partition.part_mem.mpr hx_in)
        rw [Q.part_eq_of_mem hC (hsub (π.partition.mem_part_self.mpr hx_in))]
        exact hsub ((contractMap_eq_iff_of_mem π hx_in hy_in).mp hfyx)
      · have hfx := contractMap_of_notMem π hx_in
        have hx_gt := gt_size_of_mem_of_notMem hx_big hx_in
        have hy_not : y ∉ Finset.Icc 1 π.size := fun hy_in ↦ by
          have := (Finset.mem_Icc.mp (contractMap_mem_Icc_of_mem π hy_in)).2; omega
        have hfy := contractMap_of_notMem π hy_not
        have hy_gt := gt_size_of_mem_of_notMem hy_big hy_not
        have hyx_eq : y = x := by omega
        rw [hyx_eq]
        exact Q.mem_part_self.mpr hx_big
    · rw [((⊥ : Finpartition _).comap (contractMap π)).part_eq_empty.mpr hx_big] at hy
      exact absurd hy (Finset.notMem_empty y)

private lemma card_parts_comap {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Finset α}
    (f : α → β) (P : Finpartition (s.image f)) : #(P.comap f).parts = #P.parts := by
  rw [Finpartition.parts_comap, Finset.card_image_of_injOn]
  intro C₁ hC₁ C₂ hC₂ hEq
  have himg := congrArg (Finset.image f) hEq
  rwa [Finpartition.image_filter_mem_of_mem_parts hC₁,
    Finpartition.image_filter_mem_of_mem_parts hC₂] at himg

private noncomputable def expandAbove {n : ℕ} (π τ : NBlockPartitionPoset n) : Set.Ici π := by
  let d := τ.size - n
  have hτ_eq : τ.size = n + d := by have := τ.n_le_size; omega
  let P_img : Finpartition ((Finset.Icc 1 (π.size + d)).image (contractMap π)) :=
    τ.partition.copy (by rw [contractMap_image_Icc π d, hτ_eq])
  let Q : Finpartition (Finset.Icc 1 (π.size + d)) := P_img.comap (contractMap π)
  have hcardQ : #Q.parts = n := by
    rw [card_parts_comap, Finpartition.copy_parts, τ.card_parts]
  exact ⟨⟨π.size + d, π.n_le_size.trans (Nat.le_add_right π.size d), Q, hcardQ⟩,
    (comap_bot_contractMap_le_iff π d Q).mp (Finpartition.comap_mono bot_le)⟩

private lemma expandAbove_parts {n : ℕ} (π τ : NBlockPartitionPoset n) :
    (expandAbove π τ).1.partition.parts =
      τ.partition.parts.image fun C ↦
        {x ∈ Finset.Icc 1 (π.size + (τ.size - n)) | contractMap π x ∈ C} := by
  dsimp only [expandAbove]
  rw [Finpartition.parts_comap, Finpartition.copy_parts]

private noncomputable def contractAbove {n : ℕ} (π : NBlockPartitionPoset n)
    (σ : Set.Ici π) : NBlockPartitionPoset n := by
  let d := σ.1.size - π.size
  have hσ_eq : σ.1.size = π.size + d := by
    have := NBlockPartitionPoset.size_le_of_le σ.2; omega
  let Q : Finpartition (Finset.Icc 1 (π.size + d)) := σ.1.partition.copy (by rw [hσ_eq])
  have hQ :
      (⊥ : Finpartition ((Finset.Icc 1 (π.size + d)).image (contractMap π))).comap
        (contractMap π) ≤ Q := by
    rw [comap_bot_contractMap_le_iff]
    intro B hB
    obtain ⟨C, hC, hBC⟩ := σ.2 B hB
    exact ⟨C, by simpa [Q, Finpartition.copy_parts] using hC, hBC⟩
  let P_img := Q.pushforward (contractMap π) hQ
  let P : Finpartition (Finset.Icc 1 (n + d)) := P_img.copy (contractMap_image_Icc π d)
  have hcardP : #P.parts = n := by
    rw [Finpartition.copy_parts, ← card_parts_comap (contractMap π) P_img,
      Finpartition.comap_pushforward, Finpartition.copy_parts, σ.1.card_parts]
  exact ⟨n + d, Nat.le_add_right n d, P, hcardP⟩

private lemma contractAbove_parts {n : ℕ} (π : NBlockPartitionPoset n) (σ : Set.Ici π) :
    (contractAbove π σ).partition.parts =
      σ.1.partition.parts.image (Finset.image (contractMap π)) := by
  dsimp only [contractAbove]
  rw [Finpartition.copy_parts, Finpartition.parts_pushforward, Finpartition.copy_parts]

/-- Explicit order isomorphism between the principal order filter `Set.Ici π` and
`NBlockPartitionPoset n`, contracting the `n` blocks of `π` to `{1, ..., n}` and shifting
elements above `π.size` down by `π.size - n`. -/
noncomputable def iciOrderIsoNBlockPartitionPoset {n : ℕ} (π : NBlockPartitionPoset n) :
    Set.Ici π ≃o NBlockPartitionPoset n :=
  OrderIso.symm
    { toFun := expandAbove π
      invFun := contractAbove π
      left_inv := fun τ ↦ NBlockPartitionPoset.ext_parts <| by
        rw [contractAbove_parts, expandAbove_parts, Finset.image_image]
        let d := τ.size - n
        have hτ_eq : τ.size = n + d := by have := τ.n_le_size; omega
        let P_img : Finpartition ((Finset.Icc 1 (π.size + d)).image (contractMap π)) :=
          τ.partition.copy (by rw [contractMap_image_Icc π d, hτ_eq])
        refine (Finset.image_congr fun C hC ↦ ?_).trans Finset.image_id
        have hC' : C ∈ P_img.parts := by rwa [Finpartition.copy_parts]
        exact Finpartition.image_filter_mem_of_mem_parts hC'
      right_inv := fun σ ↦ Subtype.ext <| NBlockPartitionPoset.ext_parts <| by
        rw [expandAbove_parts, contractAbove_parts]
        have hsz : (contractAbove π σ).size - n = σ.1.size - π.size :=
          Nat.add_sub_cancel_left n (σ.1.size - π.size)
        rw [hsz]
        let d := σ.1.size - π.size
        have hσ_eq : σ.1.size = π.size + d := by
          have := NBlockPartitionPoset.size_le_of_le σ.2; omega
        let Q : Finpartition (Finset.Icc 1 (π.size + d)) := σ.1.partition.copy (by rw [hσ_eq])
        have hQ :
            (⊥ : Finpartition ((Finset.Icc 1 (π.size + d)).image (contractMap π))).comap
              (contractMap π) ≤ Q := by
          rw [comap_bot_contractMap_le_iff]
          intro B hB
          obtain ⟨C, hC, hBC⟩ := σ.2 B hB
          exact ⟨C, by simpa [Q, Finpartition.copy_parts] using hC, hBC⟩
        have hpush := congrArg Finpartition.parts
          (Finpartition.comap_pushforward (f := contractMap π) hQ)
        rw [Finpartition.parts_comap, Finpartition.parts_pushforward,
          Finpartition.copy_parts] at hpush
        exact hpush
      map_rel_iff' := fun {τ₁ τ₂} ↦ by
        change (expandAbove π τ₁ : NBlockPartitionPoset n) ≤ expandAbove π τ₂ ↔ τ₁ ≤ τ₂
        let d₁ := τ₁.size - n
        let d₂ := τ₂.size - n
        have hτ₁_eq : τ₁.size = n + d₁ := by have := τ₁.n_le_size; omega
        have hτ₂_eq : τ₂.size = n + d₂ := by have := τ₂.n_le_size; omega
        let P₁ : Finpartition ((Finset.Icc 1 (π.size + d₁)).image (contractMap π)) :=
          τ₁.partition.copy (by rw [contractMap_image_Icc π d₁, hτ₁_eq])
        let P₂ : Finpartition ((Finset.Icc 1 (π.size + d₂)).image (contractMap π)) :=
          τ₂.partition.copy (by rw [contractMap_image_Icc π d₂, hτ₂_eq])
        constructor
        · intro h C₁ hC₁
          have hC₁' : C₁ ∈ P₁.parts := by rwa [Finpartition.copy_parts]
          have hX₁ :
              {x ∈ Finset.Icc 1 (π.size + d₁) | contractMap π x ∈ C₁} ∈
                (expandAbove π τ₁).1.partition.parts := by
            rw [expandAbove_parts]
            exact Finset.mem_image_of_mem _ hC₁
          obtain ⟨X₂, hX₂, hsub⟩ := h _ hX₁
          rw [expandAbove_parts] at hX₂
          obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hX₂
          have hC₂' : C₂ ∈ P₂.parts := by rwa [Finpartition.copy_parts]
          refine ⟨C₂, hC₂, ?_⟩
          have himg := Finset.image_subset_image (f := contractMap π) hsub
          rwa [Finpartition.image_filter_mem_of_mem_parts hC₁',
            Finpartition.image_filter_mem_of_mem_parts hC₂'] at himg
        · intro h X₁ hX₁
          have hsize : τ₁.size ≤ τ₂.size := NBlockPartitionPoset.size_le_of_le h
          rw [expandAbove_parts] at hX₁ ⊢
          obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hX₁
          obtain ⟨C₂, hC₂, hC₁₂⟩ := h C₁ hC₁
          refine ⟨{x ∈ Finset.Icc 1 (π.size + d₂) | contractMap π x ∈ C₂},
            Finset.mem_image_of_mem _ hC₂, fun x hx ↦ ?_⟩
          obtain ⟨hx_in, hfx⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr
            ⟨Finset.Icc_subset_Icc_right (by omega) hx_in, hC₁₂ hfx⟩ }

/-- `NBlockPartitionPoset n` is upper homogeneous (`IsUpho`) for every `n : ℕ`. -/
instance instIsUphoNBlockPartitionPoset (n : ℕ) : IsUpho (NBlockPartitionPoset n) where
  nonempty_orderIso_Ici π := ⟨iciOrderIsoNBlockPartitionPoset π⟩

/-- For `1 ≤ n`, `NBlockPartitionPoset n` is infinite. -/
theorem infinite_nBlockPartitionPoset {n : ℕ} (hn : 1 ≤ n) :
    Infinite (NBlockPartitionPoset n) := by
  have : Nontrivial (NBlockPartitionPoset n) := nontrivial_nBlockPartitionPoset hn
  exact IsUpho.infinite

end Upho

/-! ### 4. Lattice structure on `NBlockPartitionPoset n` -/

section LatticeStructure

private lemma le_pad_of_le_restrict {n k : ℕ} (Q : Finpartition (Finset.Icc 1 k))
    (σ τ : NBlockPartitionPoset n) (hkτ : k ≤ τ.size) (hr : #Q.parts ≤ n)
    (hsz : σ.size = k + (n - #Q.parts))
    (hparts : σ.partition.parts =
      Q.parts ∪ (⊥ : Finpartition (Finset.Icc 1 σ.size \ Finset.Icc 1 k)).parts)
    (hQR : Q ≤ τ.partition.restrict (Finset.Icc_subset_Icc_right hkτ)) :
    σ ≤ τ := by
  let s := Finset.Icc 1 k
  have hsτ : s ⊆ Finset.Icc 1 τ.size := Finset.Icc_subset_Icc_right hkτ
  let R : Finpartition s := τ.partition.restrict hsτ
  have hcard_R_le : #R.parts ≤ #Q.parts := Finpartition.card_mono hQR
  let T_in := τ.partition.parts.filter fun D ↦ (D ∩ s).Nonempty
  let T_out := τ.partition.parts.filter fun D ↦ ¬ (D ∩ s).Nonempty
  have hT_sum : #T_in + #T_out = n := by
    have := Finset.card_filter_add_card_filter_not (s := τ.partition.parts)
      (p := fun D ↦ (D ∩ s).Nonempty)
    rwa [τ.card_parts] at this
  have hT_in_eq : #T_in = #R.parts := by
    refine Finset.card_bij (fun D _ ↦ D ∩ s) ?_ ?_ ?_
    · intro D hD
      rw [Finpartition.parts_restrict]
      exact Finset.mem_erase.mpr
        ⟨(Finset.mem_filter.mp hD).2.ne_empty,
          Finset.mem_image_of_mem _ (Finset.mem_filter.mp hD).1⟩
    · intro D₁ hD₁ D₂ hD₂ hEq
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hD₁).2
      exact τ.partition.eq_of_mem_parts (Finset.mem_filter.mp hD₁).1
        (Finset.mem_filter.mp hD₂).1 (Finset.mem_inter.mp hx).1
        (Finset.mem_inter.mp (hEq ▸ hx)).1
    · intro E hE
      rw [Finpartition.parts_restrict] at hE
      obtain ⟨hne, hE_img⟩ := Finset.mem_erase.mp hE
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hE_img
      exact ⟨D, Finset.mem_filter.mpr ⟨hD, Finset.nonempty_iff_ne_empty.mpr hne⟩, rfl⟩
  have hT_out_le : #T_out ≤ τ.size - k := by
    have hsub_union : T_out.biUnion id ⊆ Finset.Icc 1 τ.size \ s := by
      intro x hx
      obtain ⟨D, hD, hxD⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hD_mem, hD_disj⟩ := Finset.mem_filter.mp hD
      exact Finset.mem_sdiff.mpr ⟨τ.partition.subset hD_mem hxD,
        fun hxs ↦ hD_disj ⟨x, Finset.mem_inter.mpr ⟨hxD, hxs⟩⟩⟩
    have hdisj : (T_out : Set (Finset ℕ)).PairwiseDisjoint id :=
      τ.partition.disjoint.subset fun _ hD ↦ (Finset.mem_filter.mp hD).1
    have hle_sum : #T_out ≤ ∑ D ∈ T_out, #D := by
      calc
        #T_out = ∑ _D ∈ T_out, 1 := by simp
        _ ≤ ∑ D ∈ T_out, #D := Finset.sum_le_sum fun D hD ↦
            (τ.partition.nonempty_of_mem_parts (Finset.mem_filter.mp hD).1).card_pos
    calc
      #T_out ≤ #(T_out.biUnion id) := (Finset.card_biUnion hdisj).symm ▸ hle_sum
      _ ≤ #(Finset.Icc 1 τ.size \ s) := Finset.card_le_card hsub_union
      _ = τ.size - k := sdiff_Icc_one_card hkτ
  have hm_le : σ.size ≤ τ.size := by omega
  intro B hB
  rw [hparts] at hB
  rcases Finset.mem_union.mp hB with hBQ | hB_bot
  · obtain ⟨E, hE, hBE⟩ := hQR hBQ
    rw [Finpartition.parts_restrict] at hE
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hE).2
    exact ⟨D, hD, hBE.trans Finset.inter_subset_left⟩
  · obtain ⟨x, hx, rfl⟩ := Finpartition.mem_bot_iff.mp hB_bot
    have hx_in : x ∈ Finset.Icc 1 τ.size :=
      Finset.Icc_subset_Icc_right hm_le (Finset.mem_sdiff.mp hx).1
    exact ⟨τ.partition.part x, τ.partition.part_mem.mpr hx_in,
      Finset.singleton_subset_iff.mpr (τ.partition.mem_part_self.mpr hx_in)⟩

private lemma disjUnionCompl_bot_le_restrict {n k : ℕ} (π τ : NBlockPartitionPoset n)
    (hπk : π.size ≤ k) (hkτ : k ≤ τ.size) (hπτ : π ≤ τ) :
    Finpartition.disjUnionCompl (Finset.Icc_subset_Icc_right hπk) π.partition ⊥ ≤
      τ.partition.restrict (Finset.Icc_subset_Icc_right hkτ) := by
  let hu : Finset.Icc 1 π.size ⊆ Finset.Icc 1 k := Finset.Icc_subset_Icc_right hπk
  let R : Finpartition (Finset.Icc 1 k) :=
    τ.partition.restrict (Finset.Icc_subset_Icc_right hkτ)
  intro B hB
  rw [Finpartition.parts_disjUnionCompl] at hB
  rcases Finset.mem_union.mp hB with hBπ | hB_bot
  · obtain ⟨D, hD, hBD⟩ := hπτ B hBπ
    have hBs : B ⊆ Finset.Icc 1 k := (π.partition.subset hBπ).trans hu
    obtain ⟨x, hxB⟩ := π.partition.nonempty_of_mem_parts hBπ
    have hne : (D ∩ Finset.Icc 1 k).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hBD hxB, hBs hxB⟩⟩
    refine ⟨D ∩ Finset.Icc 1 k, ?_, Finset.subset_inter hBD hBs⟩
    rw [Finpartition.parts_restrict]
    exact Finset.mem_erase.mpr ⟨hne.ne_empty, Finset.mem_image_of_mem _ hD⟩
  · obtain ⟨x, hx, rfl⟩ := Finpartition.mem_bot_iff.mp hB_bot
    have hxk : x ∈ Finset.Icc 1 k := (Finset.mem_sdiff.mp hx).1
    exact ⟨R.part x, R.part_mem.mpr hxk,
      Finset.singleton_subset_iff.mpr (R.mem_part_self.mpr hxk)⟩

private noncomputable def finpartitionJoin {s : Finset ℕ} (P₁ P₂ : Finpartition s) :
    Finpartition s :=
  ((Finset.univ : Finset (Finpartition s)).filter fun R ↦ P₁ ≤ R ∧ P₂ ≤ R).inf'
    ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ ⊤, le_top, le_top⟩⟩ id

private lemma le_finpartitionJoin_left {s : Finset ℕ} (P₁ P₂ : Finpartition s) :
    P₁ ≤ finpartitionJoin P₁ P₂ :=
  Finset.le_inf' _ id fun _ hR ↦ (Finset.mem_filter.mp hR).2.1

private lemma le_finpartitionJoin_right {s : Finset ℕ} (P₁ P₂ : Finpartition s) :
    P₂ ≤ finpartitionJoin P₁ P₂ :=
  Finset.le_inf' _ id fun _ hR ↦ (Finset.mem_filter.mp hR).2.2

private lemma finpartitionJoin_le {s : Finset ℕ} {P₁ P₂ R : Finpartition s}
    (h₁ : P₁ ≤ R) (h₂ : P₂ ≤ R) : finpartitionJoin P₁ P₂ ≤ R :=
  Finset.inf'_le id (Finset.mem_filter.mpr ⟨Finset.mem_univ R, h₁, h₂⟩)

private noncomputable def joinCore {n : ℕ} (π₁ π₂ : NBlockPartitionPoset n) :
    Finpartition (Finset.Icc 1 (max π₁.size π₂.size)) :=
  finpartitionJoin
    (Finpartition.disjUnionCompl
      (Finset.Icc_subset_Icc_right (le_max_left π₁.size π₂.size)) π₁.partition ⊥)
    (Finpartition.disjUnionCompl
      (Finset.Icc_subset_Icc_right (le_max_right π₁.size π₂.size)) π₂.partition ⊥)

private lemma card_joinCore_le_n {n : ℕ} (π₁ π₂ : NBlockPartitionPoset n) :
    #(joinCore π₁ π₂).parts ≤ n := by
  let P₁' : Finpartition (Finset.Icc 1 (max π₁.size π₂.size)) :=
    Finpartition.disjUnionCompl (Finset.Icc_subset_Icc_right (le_max_left _ _)) π₁.partition ⊥
  let P₂' : Finpartition (Finset.Icc 1 (max π₁.size π₂.size)) :=
    Finpartition.disjUnionCompl (Finset.Icc_subset_Icc_right (le_max_right _ _)) π₂.partition ⊥
  rcases max_choice π₁.size π₂.size with hk₁ | hk₂
  · have hle := Finpartition.card_mono (le_finpartitionJoin_left P₁' P₂')
    rw [Finpartition.card_parts_disjUnionCompl, π₁.card_parts, Finpartition.card_bot,
      sdiff_Icc_one_card (le_max_left _ _)] at hle
    exact hle.trans (by omega)
  · have hle := Finpartition.card_mono (le_finpartitionJoin_right P₁' P₂')
    rw [Finpartition.card_parts_disjUnionCompl, π₂.card_parts, Finpartition.card_bot,
      sdiff_Icc_one_card (le_max_right _ _)] at hle
    exact hle.trans (by omega)

/-- Explicit binary join on `NBlockPartitionPoset n`, extending both partitions by singletons to
`max π₁.size π₂.size`, taking their partition join `Q`, and padding with `n - #Q.parts`
singletons. -/
noncomputable def NBlockPartitionPoset.join {n : ℕ} (π₁ π₂ : NBlockPartitionPoset n) :
    NBlockPartitionPoset n :=
  let k := max π₁.size π₂.size
  let Q := joinCore π₁ π₂
  have hr : #Q.parts ≤ n := card_joinCore_le_n π₁ π₂
  let m := k + (n - #Q.parts)
  have hkm : k ≤ m := Nat.le_add_right k _
  ⟨m, (π₁.n_le_size.trans (le_max_left _ _)).trans hkm,
    Finpartition.disjUnionCompl (Finset.Icc_subset_Icc_right hkm) Q ⊥,
    by rw [Finpartition.card_parts_disjUnionCompl, Finpartition.card_bot,
      sdiff_Icc_one_card hkm]; omega⟩

private lemma join_size_eq {n : ℕ} (π₁ π₂ : NBlockPartitionPoset n) :
    (NBlockPartitionPoset.join π₁ π₂).size =
      max π₁.size π₂.size + (n - #(joinCore π₁ π₂).parts) := rfl

private lemma join_parts_eq {n : ℕ} (π₁ π₂ : NBlockPartitionPoset n) :
    (NBlockPartitionPoset.join π₁ π₂).partition.parts =
      (joinCore π₁ π₂).parts ∪
        (⊥ : Finpartition
          (Finset.Icc 1 (NBlockPartitionPoset.join π₁ π₂).size \
            Finset.Icc 1 (max π₁.size π₂.size))).parts := by
  dsimp only [NBlockPartitionPoset.join]
  exact Finpartition.parts_disjUnionCompl _ _ _

/-- `NBlockPartitionPoset n` is a join-semilattice for every `n : ℕ`. -/
noncomputable instance instSemilatticeSupNBlockPartitionPoset (n : ℕ) :
    SemilatticeSup (NBlockPartitionPoset n) :=
  { instPartialOrderNBlockPartitionPoset n with
    sup := NBlockPartitionPoset.join
    le_sup_left := fun π₁ π₂ B hB ↦ by
      obtain ⟨C, hC, hBC⟩ := le_finpartitionJoin_left
        (Finpartition.disjUnionCompl (Finset.Icc_subset_Icc_right (le_max_left _ _))
          π₁.partition ⊥)
        (Finpartition.disjUnionCompl (Finset.Icc_subset_Icc_right (le_max_right _ _))
          π₂.partition ⊥)
        (by rw [Finpartition.parts_disjUnionCompl]; exact Finset.mem_union_left _ hB)
      exact ⟨C, by rw [join_parts_eq]; exact Finset.mem_union_left _ hC, hBC⟩
    le_sup_right := fun π₁ π₂ B hB ↦ by
      obtain ⟨C, hC, hBC⟩ := le_finpartitionJoin_right
        (Finpartition.disjUnionCompl (Finset.Icc_subset_Icc_right (le_max_left _ _))
          π₁.partition ⊥)
        (Finpartition.disjUnionCompl (Finset.Icc_subset_Icc_right (le_max_right _ _))
          π₂.partition ⊥)
        (by rw [Finpartition.parts_disjUnionCompl]; exact Finset.mem_union_left _ hB)
      exact ⟨C, by rw [join_parts_eq]; exact Finset.mem_union_left _ hC, hBC⟩
    sup_le := fun π₁ π₂ τ h₁τ h₂τ ↦ by
      have hkτ : max π₁.size π₂.size ≤ τ.size :=
        max_le (NBlockPartitionPoset.size_le_of_le h₁τ) (NBlockPartitionPoset.size_le_of_le h₂τ)
      have hjoin : joinCore π₁ π₂ ≤ τ.partition.restrict (Finset.Icc_subset_Icc_right hkτ) :=
        finpartitionJoin_le
          (disjUnionCompl_bot_le_restrict π₁ τ (le_max_left _ _) hkτ h₁τ)
          (disjUnionCompl_bot_le_restrict π₂ τ (le_max_right _ _) hkτ h₂τ)
      exact le_pad_of_le_restrict (joinCore π₁ π₂) (NBlockPartitionPoset.join π₁ π₂) τ hkτ
        (card_joinCore_le_n π₁ π₂) (join_size_eq π₁ π₂) (join_parts_eq π₁ π₂) hjoin }

/-- `NBlockPartitionPoset n` is a meet-semilattice for every `n : ℕ`. -/
noncomputable instance instSemilatticeInfNBlockPartitionPoset (n : ℕ) :
    SemilatticeInf (NBlockPartitionPoset n) :=
  { instPartialOrderNBlockPartitionPoset n with
    inf := fun a b ↦
      ((Finset.Icc ⊥ a).filter (· ≤ b)).sup'
        ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, bot_le⟩, bot_le⟩⟩ id
    inf_le_left := fun _ _ ↦
      Finset.sup'_le _ id fun _ hc ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2
    inf_le_right := fun _ _ ↦
      Finset.sup'_le _ id fun _ hc ↦ (Finset.mem_filter.mp hc).2
    le_inf := fun _ _ _ hab hac ↦
      Finset.le_sup' (f := id)
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨bot_le, hab⟩, hac⟩) }

/-- `NBlockPartitionPoset n` is a lattice for every `n : ℕ`. -/
noncomputable instance instLatticeNBlockPartitionPoset (n : ℕ) :
    Lattice (NBlockPartitionPoset n) where
  __ := instSemilatticeSupNBlockPartitionPoset n
  __ := instSemilatticeInfNBlockPartitionPoset n

end LatticeStructure

/-! ### 5. Extension of $\Pi_{n+1}$ and generating functions -/

section GeneratingFunctions

private def padFromIccSucc (n : ℕ) (P : Finpartition (Finset.Icc 1 (n + 1))) :
    NBlockPartitionPoset n :=
  if hb : P = ⊥ then
    ⊥
  else
    let m := (n + 1) + (n - #P.parts)
    have hlt : #P.parts < #(Finset.Icc 1 (n + 1)) :=
      Finpartition.bot_lt_iff_card_parts_lt.mp (bot_lt_iff_ne_bot.mpr hb)
    have hr : #P.parts ≤ n := by rw [card_Icc_one] at hlt; omega
    have hm : n + 1 ≤ m := Nat.le_add_right (n + 1) _
    ⟨m, by omega,
      Finpartition.disjUnionCompl (Finset.Icc_subset_Icc_right hm) P ⊥,
      by rw [Finpartition.card_parts_disjUnionCompl, Finpartition.card_bot,
        sdiff_Icc_one_card hm]; omega⟩

private lemma padFromIccSucc_bot (n : ℕ) : padFromIccSucc n ⊥ = ⊥ := by
  simp [padFromIccSucc]

private lemma padFromIccSucc_of_ne_bot {n : ℕ} {P : Finpartition (Finset.Icc 1 (n + 1))}
    (hbot : P ≠ ⊥) :
    (padFromIccSucc n P).size = (n + 1) + (n - #P.parts) ∧
      (padFromIccSucc n P).partition.parts =
        P.parts ∪
          (⊥ : Finpartition
            (Finset.Icc 1 ((n + 1) + (n - #P.parts)) \ Finset.Icc 1 (n + 1))).parts := by
  have hlt : #P.parts < #(Finset.Icc 1 (n + 1)) :=
    Finpartition.bot_lt_iff_card_parts_lt.mp (bot_lt_iff_ne_bot.mpr hbot)
  have hr : #P.parts ≤ n := by rw [card_Icc_one] at hlt; omega
  have hm : n + 1 ≤ (n + 1) + (n - #P.parts) := Nat.le_add_right (n + 1) _
  have hEq : padFromIccSucc n P =
      ⟨(n + 1) + (n - #P.parts), by omega,
        Finpartition.disjUnionCompl (Finset.Icc_subset_Icc_right hm) P ⊥,
        by rw [Finpartition.card_parts_disjUnionCompl, Finpartition.card_bot,
          sdiff_Icc_one_card hm]; omega⟩ := by
    simp only [padFromIccSucc, hbot, ↓reduceDIte]
  rw [hEq]
  dsimp only
  exact ⟨rfl, Finpartition.parts_disjUnionCompl _ _ _⟩

private lemma padFromIccSucc_le_iff (n : ℕ) (P₁ P₂ : Finpartition (Finset.Icc 1 (n + 1))) :
    padFromIccSucc n P₁ ≤ padFromIccSucc n P₂ ↔ P₁ ≤ P₂ := by
  by_cases h₁ : P₁ = ⊥
  · subst h₁
    rw [padFromIccSucc_bot]
    exact ⟨fun _ ↦ bot_le, fun _ ↦ bot_le⟩
  · by_cases h₂ : P₂ = ⊥
    · subst h₂
      rw [padFromIccSucc_bot]
      refine ⟨fun hle ↦ (h₁ ?_).elim, fun hle ↦ (h₁ (le_bot_iff.mp hle)).elim⟩
      have hsize := NBlockPartitionPoset.size_le_of_le hle
      rw [(padFromIccSucc_of_ne_bot h₁).1, NBlockPartitionPoset.bot_size] at hsize
      omega
    · obtain ⟨_, hparts₁⟩ := padFromIccSucc_of_ne_bot h₁
      obtain ⟨_, hparts₂⟩ := padFromIccSucc_of_ne_bot h₂
      constructor
      · intro hle B hB
        obtain ⟨C, hC₂, hBC⟩ := hle B (by rw [hparts₁]; exact Finset.mem_union_left _ hB)
        rw [hparts₂] at hC₂
        rcases Finset.mem_union.mp hC₂ with hCP₂ | hC_bot
        · exact ⟨C, hCP₂, hBC⟩
        · obtain ⟨y, hy, rfl⟩ := Finpartition.mem_bot_iff.mp hC_bot
          obtain ⟨x, hxB⟩ := P₁.nonempty_of_mem_parts hB
          have hx_in : x ∈ Finset.Icc 1 (n + 1) := P₁.subset hB hxB
          rw [Finset.mem_singleton.mp (hBC hxB)] at hx_in
          exact absurd hx_in (Finset.mem_sdiff.mp hy).2
      · intro hle B hB
        have hcard_le : #P₂.parts ≤ #P₁.parts := Finpartition.card_mono hle
        rw [hparts₁] at hB
        rcases Finset.mem_union.mp hB with hBP₁ | hB_bot
        · obtain ⟨C, hCP₂, hBC⟩ := hle hBP₁
          exact ⟨C, by rw [hparts₂]; exact Finset.mem_union_left _ hCP₂, hBC⟩
        · obtain ⟨x, hx, rfl⟩ := Finpartition.mem_bot_iff.mp hB_bot
          have hx' : x ∈ Finset.Icc 1 ((n + 1) + (n - #P₂.parts)) \ Finset.Icc 1 (n + 1) :=
            Finset.mem_sdiff.mpr
              ⟨Finset.Icc_subset_Icc_right (by omega) (Finset.mem_sdiff.mp hx).1,
                (Finset.mem_sdiff.mp hx).2⟩
          exact ⟨{x}, by
            rw [hparts₂]
            exact Finset.mem_union_right _ (Finpartition.mem_bot_iff.mpr ⟨x, hx', rfl⟩),
            Subset.rfl⟩

private lemma card_parts_pairPartition_Icc_succ {n x y : ℕ}
    (hxy : ({x, y} : Finset ℕ) ⊆ Finset.Icc 1 (n + 1)) (hne : x ≠ y) :
    #(Finpartition.pairPartition (Finset.Icc 1 (n + 1)) x y hxy).parts = n := by
  have hp :
      (Finpartition.pairPartition (Finset.Icc 1 (n + 1)) x y hxy).parts =
        insert ({x, y} : Finset ℕ)
          ((Finset.Icc 1 (n + 1) \ {x, y}).image fun k ↦ ({k} : Finset ℕ)) := by
    ext B
    rw [Finpartition.mem_parts_pairPartition, Finset.mem_insert, Finset.mem_image]
  have hnot :
      ({x, y} : Finset ℕ) ∉
        (Finset.Icc 1 (n + 1) \ {x, y}).image fun k ↦ ({k} : Finset ℕ) := by
    intro hmem
    obtain ⟨k, _, hkEq⟩ := Finset.mem_image.mp hmem
    have hc := congrArg Finset.card hkEq
    rw [Finset.card_singleton, Finset.card_pair hne] at hc
    omega
  rw [hp, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.card_sdiff_of_subset hxy, card_Icc_one, Finset.card_pair hne]
  have hcard_le : #({x, y} : Finset ℕ) ≤ #(Finset.Icc 1 (n + 1)) := Finset.card_le_card hxy
  rw [Finset.card_pair hne, card_Icc_one] at hcard_le
  omega

private lemma padFromIccSucc_mem_atomJoinSubposet (n : ℕ)
    (P : Finpartition (Finset.Icc 1 (n + 1))) :
    padFromIccSucc n P ∈ atomJoinSubposet (NBlockPartitionPoset n) := by
  classical
  by_cases hbot : P = ⊥
  · rw [hbot, padFromIccSucc_bot]
    exact bot_mem_atomJoinSubposet
  · let s₀ := Finset.Icc 1 (n + 1)
    have hlt_card : #P.parts < #s₀ :=
      Finpartition.bot_lt_iff_card_parts_lt.mp (bot_lt_iff_ne_bot.mpr hbot)
    have hr : #P.parts ≤ n := by rw [card_Icc_one] at hlt_card; omega
    let S₀ : Finset (Finpartition s₀) :=
      Finset.univ.filter fun A ↦ #A.parts = n ∧ A ≤ P
    have hS₀_atom : ∀ A ∈ S₀, IsAtom (padFromIccSucc n A) := by
      intro A hA
      have hcA : #A.parts = n := (Finset.mem_filter.mp hA).2.1
      have hAbot : A ≠ ⊥ := fun hEq ↦ by
        rw [hEq, Finpartition.card_bot, card_Icc_one] at hcA; omega
      rw [isAtom_nBlockPartitionPoset_iff, (padFromIccSucc_of_ne_bot hAbot).1, hcA,
        Nat.sub_self, add_zero]
    have hS₀_ne : S₀.Nonempty := by
      have hnot_all_one : ¬ ∀ B ∈ P.parts, #B = 1 := by
        rwa [← Finpartition.eq_bot_iff_forall_card_eq_one]
      push Not at hnot_all_one
      obtain ⟨B, hB, hBne1⟩ := hnot_all_one
      have hBgt1 : 1 < #B := by
        have hpos := (P.nonempty_of_mem_parts hB).card_pos; omega
      obtain ⟨x, hxB, y, hyB, hxy⟩ := Finset.one_lt_card.mp hBgt1
      have hxy_sub : ({x, y} : Finset ℕ) ⊆ s₀ := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact P.subset hB hxB
        · exact Finset.mem_singleton.mp hz' ▸ P.subset hB hyB
      let A := Finpartition.pairPartition s₀ x y hxy_sub
      have hAP : A ≤ P := by
        refine Finpartition.pairPartition_le ?_
        rw [P.part_eq_of_mem hB hxB]
        exact hyB
      exact ⟨A, Finset.mem_filter.mpr
        ⟨Finset.mem_univ A, card_parts_pairPartition_Icc_succ hxy_sub hxy, hAP⟩⟩
    let S : Finset (NBlockPartitionPoset n) := S₀.image (padFromIccSucc n)
    refine mem_atomJoinSubposet.mpr ⟨S, ?_, padFromIccSucc n P, ⟨?_, ?_⟩, le_rfl⟩
    · intro a ha
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
      exact hS₀_atom A hA
    · intro a ha
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
      exact (padFromIccSucc_le_iff n A P).mpr (Finset.mem_filter.mp hA).2.2
    · intro τ hτ
      obtain ⟨A₀, hA₀⟩ := hS₀_ne
      have ha₀_mem : padFromIccSucc n A₀ ∈ (S : Set (NBlockPartitionPoset n)) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hA₀)
      have ha₀_sz : (padFromIccSucc n A₀).size = n + 1 :=
        isAtom_nBlockPartitionPoset_iff.mp (hS₀_atom A₀ hA₀)
      have hkτ : n + 1 ≤ τ.size :=
        ha₀_sz ▸ NBlockPartitionPoset.size_le_of_le (hτ ha₀_mem)
      let hs₀τ : s₀ ⊆ Finset.Icc 1 τ.size := Finset.Icc_subset_Icc_right hkτ
      let R : Finpartition s₀ := τ.partition.restrict hs₀τ
      have hPR : P ≤ R := by
        rw [Finpartition.le_iff_forall_part_subset]
        intro x y hyx
        by_cases hxs : x ∈ s₀
        · by_cases hxy : y = x
          · rw [hxy]
            exact R.mem_part_self.mpr hxs
          · have hys : y ∈ s₀ := P.part_subset x hyx
            have hxy_sub : ({x, y} : Finset ℕ) ⊆ s₀ := fun z hz ↦ by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hxs
              · rwa [Finset.mem_singleton.mp hz']
            let A := Finpartition.pairPartition s₀ x y hxy_sub
            have hA_mem : A ∈ S₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ A,
                card_parts_pairPartition_Icc_succ hxy_sub (Ne.symm hxy),
                Finpartition.pairPartition_le hyx⟩
            have hAτ : padFromIccSucc n A ≤ τ :=
              hτ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hA_mem))
            have hAbot : A ≠ ⊥ := Finpartition.pairPartition_ne_bot (Ne.symm hxy)
            have hpair_in_pad :
                ({x, y} : Finset ℕ) ∈ (padFromIccSucc n A).partition.parts := by
              rw [(padFromIccSucc_of_ne_bot hAbot).2]
              exact Finset.mem_union_left _
                (Finpartition.mem_parts_pairPartition.mpr (Or.inl rfl))
            obtain ⟨D, hD, hpairD⟩ := hAτ {x, y} hpair_in_pad
            have hxD : x ∈ D := hpairD (Finset.mem_insert_self x {y})
            have hyD : y ∈ D := hpairD (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
            rw [Finpartition.part_restrict _ hs₀τ hxs, τ.partition.part_eq_of_mem hD hxD]
            exact Finset.mem_inter.mpr ⟨hyD, hys⟩
        · rw [P.part_eq_empty.mpr hxs] at hyx
          exact absurd hyx (Finset.notMem_empty y)
      obtain ⟨hszP, hpartsP⟩ := padFromIccSucc_of_ne_bot hbot
      exact le_pad_of_le_restrict P (padFromIccSucc n P) τ hkτ hr hszP
        (by rw [hpartsP, hszP]) hPR

private lemma exists_padFromIccSucc_of_mem_atomJoinSubposet {n : ℕ}
    {p : NBlockPartitionPoset n} (hp : p ∈ atomJoinSubposet (NBlockPartitionPoset n)) :
    ∃ P : Finpartition (Finset.Icc 1 (n + 1)), padFromIccSucc n P = p := by
  classical
  by_cases hp_bot : p = ⊥
  · exact ⟨⊥, hp_bot ▸ padFromIccSucc_bot n⟩
  · obtain ⟨S, hS, u, hu, hpu⟩ := mem_atomJoinSubposet.mp hp
    have hS_ne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      have hubot : u = ⊥ := by simpa [isLUB_empty_iff] using hu
      exact hp_bot (le_bot_iff.mp (hubot ▸ hpu))
    let s₀ := Finset.Icc 1 (n + 1)
    let Q_set : Finset (Finpartition s₀) :=
      Finset.univ.filter fun R ↦
        ∀ a : S, a.1.partition.copy (by rw [isAtom_nBlockPartitionPoset_iff.mp (hS a.1 a.2)]) ≤ R
    let Q : Finpartition s₀ :=
      Q_set.inf' ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ ⊤, fun _ ↦ le_top⟩⟩ id
    have ha_le_Q : ∀ a : S,
        a.1.partition.copy (by rw [isAtom_nBlockPartitionPoset_iff.mp (hS a.1 a.2)]) ≤ Q :=
      fun a ↦ Finset.le_inf' _ id fun R hR ↦ (Finset.mem_filter.mp hR).2 a
    obtain ⟨a₀, ha₀⟩ := hS_ne
    have hQ_ne_bot : Q ≠ ⊥ := fun hQbot ↦ by
      have hc := Finpartition.card_mono (hQbot ▸ ha_le_Q ⟨a₀, ha₀⟩)
      rw [Finpartition.card_bot, card_Icc_one, Finpartition.copy_parts, a₀.card_parts] at hc
      omega
    have hu_le_pad : u ≤ padFromIccSucc n Q := by
      refine hu.2 fun a ha ↦ ?_
      let A : Finpartition s₀ :=
        a.partition.copy (by rw [isAtom_nBlockPartitionPoset_iff.mp (hS a ha)])
      have hcA : #A.parts = n := by rw [Finpartition.copy_parts, a.card_parts]
      have hAbot : A ≠ ⊥ := fun hEq ↦ by
        rw [hEq, Finpartition.card_bot, card_Icc_one] at hcA; omega
      have hpadA : padFromIccSucc n A = a := NBlockPartitionPoset.ext_parts <| by
        rw [(padFromIccSucc_of_ne_bot hAbot).2]
        simp only [hcA, Nat.sub_self, add_zero, sdiff_self, Finset.bot_eq_empty,
          Finpartition.parts_bot, Finset.map_empty, Finset.union_empty]
        exact Finpartition.copy_parts _ _
      rw [← hpadA]
      exact (padFromIccSucc_le_iff n A Q).mpr (ha_le_Q ⟨a, ha⟩)
    have hpQ : p ≤ padFromIccSucc n Q := hpu.trans hu_le_pad
    have hp_sz_gt : n < p.size := by
      simpa [NBlockPartitionPoset.bot_size] using
        NBlockPartitionPoset.size_lt_of_lt (bot_lt_iff_ne_bot.mpr hp_bot)
    have hs₀p : s₀ ⊆ Finset.Icc 1 p.size := Finset.Icc_subset_Icc_right (by omega)
    obtain ⟨_, hpartsQ⟩ := padFromIccSucc_of_ne_bot hQ_ne_bot
    have hsing_above :
        ∀ x ∈ Finset.Icc 1 p.size \ s₀, p.partition.part x = {x} := by
      intro x hx
      obtain ⟨hx_in, hx_not⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨C, hC, hsub⟩ := hpQ (p.partition.part x) (p.partition.part_mem.mpr hx_in)
      have hxC : x ∈ C := hsub (p.partition.mem_part_self.mpr hx_in)
      rw [hpartsQ] at hC
      rcases Finset.mem_union.mp hC with hCQ | hC_bot
      · exact absurd (Q.subset hCQ hxC) hx_not
      · obtain ⟨y, _, rfl⟩ := Finpartition.mem_bot_iff.mp hC_bot
        have hxy : x = y := Finset.mem_singleton.mp hxC
        subst hxy
        exact Finset.Subset.antisymm hsub
          (Finset.singleton_subset_iff.mpr (p.partition.mem_part_self.mpr hx_in))
    let P₀ : Finpartition s₀ := p.partition.restrict hs₀p
    have hp_decomp : p.partition = Finpartition.disjUnionCompl hs₀p P₀ ⊥ := by
      refine Finpartition.ext_of_part fun x hx ↦ ?_
      by_cases hxs₀ : x ∈ s₀
      · rw [Finpartition.part_disjUnionCompl_of_mem hs₀p P₀ ⊥ hxs₀,
          Finpartition.part_restrict _ hs₀p hxs₀]
        refine Finset.Subset.antisymm (fun y hy ↦ Finset.mem_inter.mpr ⟨hy, ?_⟩)
          Finset.inter_subset_left
        by_contra hys₀
        have hy_sdiff : y ∈ Finset.Icc 1 p.size \ s₀ :=
          Finset.mem_sdiff.mpr ⟨p.partition.part_subset x hy, hys₀⟩
        have hpart_eq : p.partition.part y = p.partition.part x :=
          (p.partition.mem_part_iff_part_eq_part (p.partition.part_subset x hy) hx).mp hy
        have hsing := hsing_above y hy_sdiff
        rw [hpart_eq] at hsing
        exact hys₀ (Finset.mem_singleton.mp (hsing ▸ p.partition.mem_part_self.mpr hx) ▸ hxs₀)
      · have hx_sdiff : x ∈ Finset.Icc 1 p.size \ s₀ := Finset.mem_sdiff.mpr ⟨hx, hxs₀⟩
        rw [Finpartition.part_disjUnionCompl_of_notMem hs₀p P₀ ⊥ hx hxs₀,
          Finpartition.part_bot hx_sdiff, hsing_above x hx_sdiff]
    have hcard_p : n = #P₀.parts + (p.size - (n + 1)) := by
      have hc := p.card_parts
      rw [hp_decomp, Finpartition.card_parts_disjUnionCompl, Finpartition.card_bot,
        sdiff_Icc_one_card (by omega : n + 1 ≤ p.size)] at hc
      exact hc.symm
    have hP₀_le : #P₀.parts ≤ n := by omega
    have hP₀_ne_bot : P₀ ≠ ⊥ := fun hEq ↦ by
      rw [hEq, Finpartition.card_bot, card_Icc_one] at hP₀_le; omega
    have hp_sz_eq : p.size = (n + 1) + (n - #P₀.parts) := by omega
    refine ⟨P₀, NBlockPartitionPoset.ext_parts ?_⟩
    rw [(padFromIccSucc_of_ne_bot hP₀_ne_bot).2, hp_decomp, Finpartition.parts_disjUnionCompl,
      hp_sz_eq]

private noncomputable def finpartitionIccSuccOrderIsoAtomJoinNBlock (n : ℕ) :
    Finpartition (Finset.Icc 1 (n + 1)) ≃o ↥(atomJoinSubposet (NBlockPartitionPoset n)) where
  toFun P := ⟨padFromIccSucc n P, padFromIccSucc_mem_atomJoinSubposet n P⟩
  invFun x := (exists_padFromIccSucc_of_mem_atomJoinSubposet x.2).choose
  left_inv P := by
    have h := (exists_padFromIccSucc_of_mem_atomJoinSubposet
      (padFromIccSucc_mem_atomJoinSubposet n P)).choose_spec
    exact le_antisymm
      ((padFromIccSucc_le_iff n _ P).mp h.le)
      ((padFromIccSucc_le_iff n P _).mp h.ge)
  right_inv x := Subtype.ext (exists_padFromIccSucc_of_mem_atomJoinSubposet x.2).choose_spec
  map_rel_iff' := padFromIccSucc_le_iff n _ _

/-- Explicit order isomorphism between the finite set partition lattice $\Pi_{n+1}$
(`Finpartition (Finset.univ : Finset (Fin (n + 1)))`) and the atom-join subposet of the upho
lattice `NBlockPartitionPoset n`. -/
noncomputable def finpartitionSuccOrderIsoAtomJoinNBlock (n : ℕ) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) ≃o
      ↥(atomJoinSubposet (NBlockPartitionPoset n)) :=
  (Finpartition.orderIsoOfSetEquiv
    { toFun := fun i ↦
        ⟨i.1.val + 1, Finset.mem_Icc.mpr ⟨by omega, by have := i.1.isLt; omega⟩⟩
      invFun := fun x ↦
        ⟨(⟨x.1 - 1, by have := Finset.mem_Icc.mp x.2; omega⟩ : Fin (n + 1)),
          Finset.mem_univ _⟩
      left_inv := fun i ↦ Subtype.ext <| Fin.ext <| Nat.add_sub_cancel i.1.val 1
      right_inv := fun x ↦ Subtype.ext <| by
        dsimp only
        have := (Finset.mem_Icc.mp x.2).1
        omega }).trans (finpartitionIccSuccOrderIsoAtomJoinNBlock n)

/-- Over any ring `R`, the characteristic polynomial of `atomJoinSubposet (NBlockPartitionPoset n)`
equals the characteristic polynomial of $\Pi_{n+1}$. -/
theorem charPoly_atomJoinSubposet_nBlockPartitionPoset_eq_charPoly_finpartition
    (R : Type*) [Ring R] (n : ℕ) :
    charPoly R ↥(atomJoinSubposet (NBlockPartitionPoset n)) =
      charPoly R (Finpartition (Finset.univ : Finset (Fin (n + 1)))) :=
  (charPoly_eq_of_orderIso (finpartitionSuccOrderIsoAtomJoinNBlock n)).symm

/-- Over any ring `R`, the characteristic generating function of `NBlockPartitionPoset n` equals
the characteristic polynomial of $\Pi_{n+1}$ viewed in `R⟦X⟧`. -/
theorem charGenFun_nBlockPartitionPoset_eq_charPoly_finpartition
    (R : Type*) [Ring R] (n : ℕ) :
    charGenFun R (NBlockPartitionPoset n) =
      (charPoly R (Finpartition (Finset.univ : Finset (Fin (n + 1)))) : R⟦X⟧) := by
  rw [charGenFun_eq_charPoly_atomJoinSubposet,
    charPoly_atomJoinSubposet_nBlockPartitionPoset_eq_charPoly_finpartition]

/-- Direct recurrence identity for `rankGenFun R (NBlockPartitionPoset n)` from the Stirling
recurrence `Nat.stirlingSecond_succ_succ`:
`rankGenFun R (NBlockPartitionPoset n) * ∏ j ∈ Finset.Icc 1 n, (1 - (j : R) • X) = 1`. -/
theorem rankGenFun_nBlockPartitionPoset_mul_prod (R : Type*) [CommRing R] (n : ℕ) :
    rankGenFun R (NBlockPartitionPoset n) *
        ∏ j ∈ Finset.Icc 1 n, (1 - (j : R) • PowerSeries.X) = 1 := by
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty, mul_one]
    ext d
    rw [coeff_rankGenFun_nBlockPartitionPoset, zero_add, PowerSeries.coeff_one]
    cases d with
    | zero =>
      rw [Nat.stirlingSecond_zero, Nat.cast_one,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    | succ m =>
      rw [Nat.stirlingSecond_succ_zero, Nat.cast_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]
  | succ n ih =>
    have hstep :
        rankGenFun R (NBlockPartitionPoset (n + 1)) *
            (1 - ((n + 1 : ℕ) : R) • PowerSeries.X) =
          rankGenFun R (NBlockPartitionPoset n) := by
      let F := rankGenFun R (NBlockPartitionPoset (n + 1))
      have hmul :
          F * (1 - ((n + 1 : ℕ) : R) • PowerSeries.X) =
            F - ((n + 1 : ℕ) : R) • (F * PowerSeries.X) := by
        rw [mul_sub, mul_one, Algebra.mul_smul_comm]
      ext d
      rw [hmul, map_sub, LinearMap.map_smul, smul_eq_mul, coeff_rankGenFun_nBlockPartitionPoset]
      cases d with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          PowerSeries.constantCoeff_X, mul_zero, mul_zero, sub_zero,
          coeff_rankGenFun_nBlockPartitionPoset, add_zero, add_zero,
          Nat.stirlingSecond_self, Nat.stirlingSecond_self]
      | succ m =>
        rw [PowerSeries.coeff_succ_mul_X, coeff_rankGenFun_nBlockPartitionPoset,
          coeff_rankGenFun_nBlockPartitionPoset]
        have hidx₁ : (n + 1) + (m + 1) = (n + m + 1) + 1 := by omega
        have hidx₂ : (n + 1) + m = n + m + 1 := by omega
        rw [hidx₁, hidx₂, Nat.stirlingSecond_succ_succ (n + m + 1) n]
        push_cast
        ring
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ← mul_assoc, mul_right_comm, hstep, ih]

/-- Over any commutative ring `R`, the characteristic generating function of
`NBlockPartitionPoset n` factors as `∏ j ∈ Finset.Icc 1 n, (1 - (j : R) • PowerSeries.X)`. -/
theorem charGenFun_nBlockPartitionPoset_eq_prod (R : Type*) [CommRing R] (n : ℕ) :
    charGenFun R (NBlockPartitionPoset n) =
      ∏ j ∈ Finset.Icc 1 n, (1 - (j : R) • PowerSeries.X) := by
  have h1 := charGenFun_mul_rankGenFun R (P := NBlockPartitionPoset n)
  have h2 := rankGenFun_nBlockPartitionPoset_mul_prod R n
  calc
    charGenFun R (NBlockPartitionPoset n)
      = charGenFun R (NBlockPartitionPoset n) * 1 := (mul_one _).symm
    _ = charGenFun R (NBlockPartitionPoset n) *
          (rankGenFun R (NBlockPartitionPoset n) *
            ∏ j ∈ Finset.Icc 1 n, (1 - (j : R) • PowerSeries.X)) := by rw [h2]
    _ = (charGenFun R (NBlockPartitionPoset n) * rankGenFun R (NBlockPartitionPoset n)) *
          ∏ j ∈ Finset.Icc 1 n, (1 - (j : R) • PowerSeries.X) := (mul_assoc _ _ _).symm
    _ = ∏ j ∈ Finset.Icc 1 n, (1 - (j : R) • PowerSeries.X) := by rw [h1, one_mul]

/-- Over any commutative ring `R`, `rankGenFun R (NBlockPartitionPoset n)` is the formal
power-series inverse (`PowerSeries.invOfUnit`) of `∏ j ∈ Finset.Icc 1 n, (1 - (j : R) • X)`. -/
theorem rankGenFun_nBlockPartitionPoset_eq_invOfUnit (R : Type*) [CommRing R] (n : ℕ) :
    rankGenFun R (NBlockPartitionPoset n) =
      PowerSeries.invOfUnit (∏ j ∈ Finset.Icc 1 n, (1 - (j : R) • PowerSeries.X)) 1 := by
  rw [← charGenFun_nBlockPartitionPoset_eq_prod]
  have hconst : PowerSeries.constantCoeff (charGenFun R (NBlockPartitionPoset n)) = 1 :=
    constantCoeff_charGenFun_eq_one
  let u : (R⟦X⟧)ˣ :=
    ⟨charGenFun R (NBlockPartitionPoset n),
     PowerSeries.invOfUnit (charGenFun R (NBlockPartitionPoset n)) 1,
     PowerSeries.mul_invOfUnit _ 1 hconst,
     PowerSeries.invOfUnit_mul _ 1 hconst⟩
  exact (Units.inv_eq_of_mul_eq_one_left (u := u)
    (rankGenFun_mul_charGenFun R (P := NBlockPartitionPoset n))).symm

/-- Over any field `K`, `rankGenFun K (NBlockPartitionPoset n)` equals
`(∏ j ∈ Finset.Icc 1 n, (1 - (j : K) • PowerSeries.X))⁻¹`. -/
theorem rankGenFun_nBlockPartitionPoset_eq_inv (K : Type*) [Field K] (n : ℕ) :
    rankGenFun K (NBlockPartitionPoset n) =
      (∏ j ∈ Finset.Icc 1 n, (1 - (j : K) • PowerSeries.X))⁻¹ := by
  have hconst :
      PowerSeries.constantCoeff
        (∏ j ∈ Finset.Icc 1 n, (1 - (j : K) • PowerSeries.X : K⟦X⟧)) = 1 := by
    rw [← charGenFun_nBlockPartitionPoset_eq_prod]
    exact constantCoeff_charGenFun_eq_one
  rw [rankGenFun_nBlockPartitionPoset_eq_invOfUnit, PowerSeries.invOfUnit_eq' _ 1 hconst]

end GeneratingFunctions

/-! ### 6. Concrete witness at `n = 2` -/

section Witnesses

/-- Concrete witness on `NBlockPartitionPoset 2`: verifies nontriviality, infinitude, Stirling
level counts `(1, 3, 7)`, factored characteristic generating function
`(1 - X) * (1 - 2 • X)`, and existence of two distinct atoms of grade `1` (`size = 3`) whose join
has grade `2` (`size = 4`). -/
theorem exists_nBlockPartitionPoset_witness_two :
    Nontrivial (NBlockPartitionPoset 2) ∧
      Infinite (NBlockPartitionPoset 2) ∧
      (rankLevelFinset (NBlockPartitionPoset 2) 0).card = 1 ∧
      (rankLevelFinset (NBlockPartitionPoset 2) 1).card = 3 ∧
      (rankLevelFinset (NBlockPartitionPoset 2) 2).card = 7 ∧
      charGenFun ℤ (NBlockPartitionPoset 2) =
        (1 - PowerSeries.X) * (1 - (2 : ℤ) • PowerSeries.X) ∧
      ∃ a₁ a₂ : NBlockPartitionPoset 2,
        a₁ ≠ a₂ ∧ grade ℕ a₁ = 1 ∧ grade ℕ a₂ = 1 ∧ grade ℕ (a₁ ⊔ a₂) = 2 := by
  refine ⟨nontrivial_nBlockPartitionPoset (by omega),
    infinite_nBlockPartitionPoset (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_rankLevelFinset_nBlockPartitionPoset]; decide
  · rw [card_rankLevelFinset_nBlockPartitionPoset]; decide
  · rw [card_rankLevelFinset_nBlockPartitionPoset]; decide
  · rw [charGenFun_nBlockPartitionPoset_eq_prod ℤ 2,
      show Finset.Icc 1 2 = {1, 2} from by decide, Finset.prod_pair (by decide),
      Nat.cast_one, Nat.cast_ofNat, Algebra.smul_def, Algebra.smul_def, zsmul_eq_mul]
    simp
  · let s₀ : Finset ℕ := Finset.Icc 1 3
    have h12 : ({1, 2} : Finset ℕ) ⊆ s₀ := by decide
    have h23 : ({2, 3} : Finset ℕ) ⊆ s₀ := by decide
    let P₁ := Finpartition.pairPartition s₀ 1 2 h12
    let P₂ := Finpartition.pairPartition s₀ 2 3 h23
    have hc₁ : #P₁.parts = 2 := card_parts_pairPartition_Icc_succ (n := 2) h12 (by decide)
    have hc₂ : #P₂.parts = 2 := card_parts_pairPartition_Icc_succ (n := 2) h23 (by decide)
    let a₁ : NBlockPartitionPoset 2 := ⟨3, by omega, P₁, hc₁⟩
    let a₂ : NBlockPartitionPoset 2 := ⟨3, by omega, P₂, hc₂⟩
    have ha₁₂ : a₁ ≠ a₂ := fun hEq ↦ by
      have hp : P₁.parts = P₂.parts := congrArg (fun π ↦ π.partition.parts) hEq
      have hmem12 : ({1, 2} : Finset ℕ) ∈ P₂.parts :=
        hp ▸ Finpartition.mem_parts_pairPartition.mpr (Or.inl rfl)
      rcases Finpartition.mem_parts_pairPartition.mp hmem12 with hEq_pair | ⟨k, _, hk⟩
      · exact absurd (show (1 : ℕ) ∈ ({2, 3} : Finset ℕ) from hEq_pair ▸ by decide) (by decide)
      · have hc := congrArg Finset.card hk
        rw [Finset.card_singleton, Finset.card_pair (by decide)] at hc; omega
    refine ⟨a₁, a₂, ha₁₂, rfl, rfl, ?_⟩
    have hlt₁ : a₁ < a₁ ⊔ a₂ := lt_of_le_of_ne le_sup_left fun hEq ↦ by
      have ha₂₁ : a₂ ≤ a₁ := by rw [hEq]; exact le_sup_right
      exact ha₁₂ (NBlockPartitionPoset.eq_of_le_of_size_eq ha₂₁ rfl).symm
    have hgr_gt : 1 < grade ℕ (a₁ ⊔ a₂) :=
      (show grade ℕ a₁ = 1 from rfl) ▸ grade_strictMono hlt₁
    have hP₁_ne : P₁ ≠ ⊥ := Finpartition.pairPartition_ne_bot (by decide)
    have hP₂_ne : P₂ ≠ ⊥ := Finpartition.pairPartition_ne_bot (by decide)
    have ha₁_eq : a₁ = padFromIccSucc 2 P₁ := NBlockPartitionPoset.ext_parts <| by
      rw [(padFromIccSucc_of_ne_bot hP₁_ne).2, hc₁]; dsimp only [a₁]; simp
    have ha₂_eq : a₂ = padFromIccSucc 2 P₂ := NBlockPartitionPoset.ext_parts <| by
      rw [(padFromIccSucc_of_ne_bot hP₂_ne).2, hc₂]; dsimp only [a₂]; simp
    have htop_le : a₁ ⊔ a₂ ≤ padFromIccSucc 2 (⊤ : Finpartition (Finset.Icc 1 3)) :=
      sup_le (ha₁_eq ▸ (padFromIccSucc_le_iff 2 P₁ ⊤).mpr le_top)
        (ha₂_eq ▸ (padFromIccSucc_le_iff 2 P₂ ⊤).mpr le_top)
    have htop_ne : (⊤ : Finpartition (Finset.Icc 1 3)) ≠ ⊥ := fun hEq ↦ by
      have hc := congrArg (fun R : Finpartition (Finset.Icc 1 3) ↦ #R.parts) hEq
      rw [Finpartition.parts_top (by decide), Finset.card_singleton, Finpartition.card_bot,
        card_Icc_one] at hc; omega
    have hle := NBlockPartitionPoset.size_le_of_le htop_le
    rw [(padFromIccSucc_of_ne_bot htop_ne).1,
      Finpartition.parts_top (by decide), Finset.card_singleton] at hle
    rw [grade_nBlockPartitionPoset] at hgr_gt ⊢
    omega

end Witnesses

end Papers.arxiv_2202_12103
