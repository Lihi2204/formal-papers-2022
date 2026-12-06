module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Sam
Hopkins, "A note on Möbius functions of upho posets", arXiv:2202.12103,
https://arxiv.org/abs/2202.12103 (Electron. J. Combin., 2022, https://doi.org/10.37236/11084).
Original paper copyright (c) 2022 Sam Hopkins, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.GroupTheory.Index
public import Papers.arxiv_2202_12103.Defs
public import Papers.arxiv_2202_12103.MeetSemilattice
public import Papers.arxiv_2202_12103.SubspaceLattice
public import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Basic

import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.Finiteness.Cardinality
import Papers.arxiv_2202_12103.MainTheorem
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Existence
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Unique

/-!
# Prime-Power-Index Subgroups of $\mathbb{Z}^n$, Hermite Normal Form, and Subspace Extension

This module formalizes the prime-power-index subgroup lattice example and its connection to the
finite subspace lattice of $(\mathbb{Z}/p\mathbb{Z})^n$ in Sam Hopkins, *A note on Möbius functions
of upho posets* (`arXiv:2202.12103`), isolated inside `namespace Papers.arxiv_2202_12103` and
proved under standard Lean axioms:

- **Carrier, reverse-inclusion lattice, and grading**: `PrimePowerIndexSubgroup n p`, the poset of
  additive subgroups of `Fin n → ℤ` whose index is a power of a prime `p`, ordered by reverse
  inclusion (`H₁ ≤ H₂ ↔ H₂.toAddSubgroup ≤ H₁.toAddSubgroup`), equipped with `OrderBot`,
  `Lattice` (join given by subgroup intersection and meet given by subgroup sum), and
  `GradeMinOrder ℕ` (`H.toAddSubgroup.index = p ^ grade ℕ H`, with cover relations proved via
  Cauchy's theorem on finite `p`-group quotients).
- **Upper homogeneity (`IsUpho`)**: every principal filter `Set.Ici H` in
  `PrimePowerIndexSubgroup n p` is order-isomorphic to `PrimePowerIndexSubgroup n p` via a
  full-rank Hermite basis endomorphism of `Fin n → ℤ` with range `H.toAddSubgroup`.
- **Hermite normal form enumeration and rank generating function**: bijection between rank-`k`
  elements of `PrimePowerIndexSubgroup n p` and square `n × n` integer matrices in Hermite normal
  form whose diagonal product equals `p ^ k` (`hnfPrimePowFinset n p k`), explicit row-by-row
  enumeration over `Finset.Nat.antidiagonalTuple n k`, `IsFiniteTypeGraded`, and the product
  formula $F_P(x) = \prod_{j=0}^{n-1} (1 - p^j x)^{-1}$.
- **Characteristic generating function and subspace lattice extension**: deduction of
  $\chi_P(x) = \prod_{j=0}^{n-1} (1 - p^j x)$ from the multiplicative inverse theorem for upho
  posets, agreement with `charPoly R (Submodule (ZMod p) (Fin n → ZMod p))`, and explicit order
  isomorphism
  `Submodule (ZMod p) (Fin n → ZMod p) ≃o ↥(atomJoinSubposet (PrimePowerIndexSubgroup n p))`
  realizing `PrimePowerIndexSubgroup n p` as an upho lattice extension of the subspace lattice of
  $(\mathbb{Z}/p\mathbb{Z})^n$.

## Main declarations

- `Papers.arxiv_2202_12103.PrimePowerIndexSubgroup`,
  `Papers.arxiv_2202_12103.instLatticePrimePowerIndexSubgroup`,
  `Papers.arxiv_2202_12103.instGradeMinOrderPrimePowerIndexSubgroup`,
  `Papers.arxiv_2202_12103.instIsUphoPrimePowerIndexSubgroup`,
  `Papers.arxiv_2202_12103.iciOrderIsoPrimePowerIndexSubgroup`.
- `Papers.arxiv_2202_12103.hnfDiagFinset`, `Papers.arxiv_2202_12103.hnfPrimePowFinset`,
  `Papers.arxiv_2202_12103.instIsFiniteTypeGradedPrimePowerIndexSubgroup`,
  `Papers.arxiv_2202_12103.card_rankLevelFinset_primePowerIndexSubgroup_eq_card_hnf`,
  `Papers.arxiv_2202_12103.card_rankLevelFinset_primePowerIndexSubgroup`,
  `Papers.arxiv_2202_12103.rankGenFun_primePowerIndexSubgroup_mul_prod_eq_one`,
  `Papers.arxiv_2202_12103.rankGenFun_primePowerIndexSubgroup_eq_invOfUnit`,
  `Papers.arxiv_2202_12103.rankGenFun_primePowerIndexSubgroup_eq_inv`.
- `Papers.arxiv_2202_12103.charGenFun_primePowerIndexSubgroup`,
  `Papers.arxiv_2202_12103.charGenFun_primePowerIndexSubgroup_eq_charPoly_submodule_zmod`,
  `Papers.arxiv_2202_12103.submoduleZModOrderIsoAtomJoinPrimeSubgroup`.

## Source correspondence

- `upho_moebius.tex`:
  - Example 2 (, ll. 87–89): `PrimePowerIndexSubgroup`,
    `instIsUphoPrimePowerIndexSubgroup`,
    `card_rankLevelFinset_primePowerIndexSubgroup_eq_card_hnf`,
    `rankGenFun_primePowerIndexSubgroup_eq_invOfUnit`,
    `rankGenFun_primePowerIndexSubgroup_eq_inv`, `charGenFun_primePowerIndexSubgroup`,
    `charGenFun_primePowerIndexSubgroup_eq_charPoly_submodule_zmod`.
  - Lattice property of Example 2 (l. 103): `instLatticePrimePowerIndexSubgroup`.
  - Extension of the subspace lattice of $(\mathbb{Z}/p\mathbb{Z})^n$ to an upho lattice
    (, l. 137): `submoduleZModOrderIsoAtomJoinPrimeSubgroup`.

## Formalization Notes

None.
-/

public section

open Finset PowerSeries

namespace Papers.arxiv_2202_12103

/-! ### 1. Carrier, reverse-inclusion lattice, and `ℕ`-grading -/

section CarrierAndLattice

/-- Subgroups of `ℤ^n` (`Fin n → ℤ`) whose index is a power of `p`, ordered by reverse inclusion
(`H₁ ≤ H₂ ↔ H₂.toAddSubgroup ≤ H₁.toAddSubgroup`). -/
@[ext]
structure PrimePowerIndexSubgroup (n p : ℕ) where
  /-- The underlying additive subgroup of `Fin n → ℤ`. -/
  toAddSubgroup : AddSubgroup (Fin n → ℤ)
  /-- The index `[ℤ^n : H]` is a power of `p`. -/
  exists_index_eq_pow : ∃ k : ℕ, toAddSubgroup.index = p ^ k

/-- `toAddSubgroup` is injective on `PrimePowerIndexSubgroup n p`. -/
theorem PrimePowerIndexSubgroup.toAddSubgroup_injective {n p : ℕ} :
    Function.Injective (PrimePowerIndexSubgroup.toAddSubgroup (n := n) (p := p)) :=
  fun _ _ h ↦ PrimePowerIndexSubgroup.ext h

/-- Reverse-inclusion partial order on `PrimePowerIndexSubgroup n p`. -/
instance instPartialOrderPrimePowerIndexSubgroup (n p : ℕ) :
    PartialOrder (PrimePowerIndexSubgroup n p) where
  le H₁ H₂ := H₂.toAddSubgroup ≤ H₁.toAddSubgroup
  le_refl _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ := h₂₃.trans h₁₂
  le_antisymm _ _ h₁₂ h₂₁ := PrimePowerIndexSubgroup.ext (le_antisymm h₂₁ h₁₂)

/-- Reverse-inclusion characterization of `≤` on `PrimePowerIndexSubgroup n p`. -/
@[simp, grind =]
theorem PrimePowerIndexSubgroup.le_iff {n p : ℕ} {H₁ H₂ : PrimePowerIndexSubgroup n p} :
    H₁ ≤ H₂ ↔ H₂.toAddSubgroup ≤ H₁.toAddSubgroup := by
  rfl

/-- Reverse-inclusion characterization of `<` on `PrimePowerIndexSubgroup n p`. -/
@[simp, grind =]
theorem PrimePowerIndexSubgroup.lt_iff {n p : ℕ} {H₁ H₂ : PrimePowerIndexSubgroup n p} :
    H₁ < H₂ ↔ H₂.toAddSubgroup < H₁.toAddSubgroup :=
  lt_iff_le_not_ge.trans lt_iff_le_not_ge.symm

/-- Minimum element `⊥` of `PrimePowerIndexSubgroup n p`, corresponding to the full group
`⊤ : AddSubgroup (Fin n → ℤ)` of index `1 = p ^ 0`. -/
instance instOrderBotPrimePowerIndexSubgroup (n p : ℕ) :
    OrderBot (PrimePowerIndexSubgroup n p) where
  bot := ⟨⊤, 0, by simp⟩
  bot_le H := by
    change H.toAddSubgroup ≤ ⊤
    exact le_top

/-- The underlying subgroup of `⊥ : PrimePowerIndexSubgroup n p` is `⊤`. -/
@[simp, grind =]
theorem PrimePowerIndexSubgroup.toAddSubgroup_bot (n p : ℕ) :
    (⊥ : PrimePowerIndexSubgroup n p).toAddSubgroup = ⊤ := by
  rfl

private lemma exists_index_inf_eq_pow {n p : ℕ} [hp : Fact p.Prime]
    {A B : AddSubgroup (Fin n → ℤ)} (hA : ∃ a : ℕ, A.index = p ^ a)
    (hB : ∃ b : ℕ, B.index = p ^ b) :
    ∃ c : ℕ, (A ⊓ B).index = p ^ c := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hmul : A.relIndex B * B.index = (A ⊓ B).index := by
    simpa [AddSubgroup.relIndex_top_right] using AddSubgroup.relIndex_inf_mul_relIndex A B ⊤
  have hdvdA : A.relIndex B ∣ A.index := A.relIndex_dvd_index_of_normal B
  have hdvd : (A ⊓ B).index ∣ p ^ (a + b) := by
    rw [← hmul, pow_add, ← ha, ← hb]
    exact mul_dvd_mul_right hdvdA B.index
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  exact ⟨c, hc⟩

private lemma exists_index_sup_eq_pow {n p : ℕ} [hp : Fact p.Prime]
    {A B : AddSubgroup (Fin n → ℤ)} (hA : ∃ a : ℕ, A.index = p ^ a) :
    ∃ c : ℕ, (A ⊔ B).index = p ^ c := by
  obtain ⟨a, ha⟩ := hA
  have hdvd : (A ⊔ B).index ∣ p ^ a := by
    rw [← ha]
    exact AddSubgroup.index_dvd_of_le le_sup_left
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  exact ⟨c, hc⟩

/-- For prime `p`, `PrimePowerIndexSubgroup n p` is a lattice under reverse inclusion, with join
given by subgroup intersection (`⊓`) and meet given by subgroup sum (`⊔`). -/
instance instLatticePrimePowerIndexSubgroup (n p : ℕ) [Fact p.Prime] :
    Lattice (PrimePowerIndexSubgroup n p) :=
  { instPartialOrderPrimePowerIndexSubgroup n p with
    sup := fun H₁ H₂ ↦ ⟨H₁.toAddSubgroup ⊓ H₂.toAddSubgroup, by
      exact exists_index_inf_eq_pow H₁.exists_index_eq_pow H₂.exists_index_eq_pow⟩
    le_sup_left := fun a b ↦
      show a.toAddSubgroup ⊓ b.toAddSubgroup ≤ a.toAddSubgroup from inf_le_left
    le_sup_right := fun a b ↦
      show a.toAddSubgroup ⊓ b.toAddSubgroup ≤ b.toAddSubgroup from inf_le_right
    sup_le := fun a b c h₁ h₂ ↦
      show c.toAddSubgroup ≤ a.toAddSubgroup ⊓ b.toAddSubgroup from le_inf h₁ h₂
    inf := fun H₁ H₂ ↦ ⟨H₁.toAddSubgroup ⊔ H₂.toAddSubgroup, by
      exact exists_index_sup_eq_pow H₁.exists_index_eq_pow⟩
    inf_le_left := fun a b ↦
      show a.toAddSubgroup ≤ a.toAddSubgroup ⊔ b.toAddSubgroup from le_sup_left
    inf_le_right := fun a b ↦
      show b.toAddSubgroup ≤ a.toAddSubgroup ⊔ b.toAddSubgroup from le_sup_right
    le_inf := fun a b c h₁ h₂ ↦
      show b.toAddSubgroup ⊔ c.toAddSubgroup ≤ a.toAddSubgroup from sup_le h₁ h₂ }

/-- The underlying subgroup of `H₁ ⊔ H₂` is `H₁.toAddSubgroup ⊓ H₂.toAddSubgroup`. -/
@[simp, grind =]
theorem PrimePowerIndexSubgroup.toAddSubgroup_sup {n p : ℕ} [Fact p.Prime]
    (H₁ H₂ : PrimePowerIndexSubgroup n p) :
    (H₁ ⊔ H₂).toAddSubgroup = H₁.toAddSubgroup ⊓ H₂.toAddSubgroup := by
  rfl

/-- The underlying subgroup of `H₁ ⊓ H₂` is `H₁.toAddSubgroup ⊔ H₂.toAddSubgroup`. -/
@[simp, grind =]
theorem PrimePowerIndexSubgroup.toAddSubgroup_inf {n p : ℕ} [Fact p.Prime]
    (H₁ H₂ : PrimePowerIndexSubgroup n p) :
    (H₁ ⊓ H₂).toAddSubgroup = H₁.toAddSubgroup ⊔ H₂.toAddSubgroup := by
  rfl

end CarrierAndLattice

section Grading

/-- `ℕ`-grading on `PrimePowerIndexSubgroup n p` sending `H` of index `p ^ k` to `k`. -/
noncomputable instance instGradeOrderPrimePowerIndexSubgroup (n p : ℕ) [hp : Fact p.Prime] :
    GradeOrder ℕ (PrimePowerIndexSubgroup n p) where
  grade H := H.exists_index_eq_pow.choose
  grade_strictMono H₁ H₂ hlt := by
    let k₁ := H₁.exists_index_eq_pow.choose
    let k₂ := H₂.exists_index_eq_pow.choose
    have hk₁ : H₁.toAddSubgroup.index = p ^ k₁ := H₁.exists_index_eq_pow.choose_spec
    have hk₂ : H₂.toAddSubgroup.index = p ^ k₂ := H₂.exists_index_eq_pow.choose_spec
    have hBA : H₂.toAddSubgroup < H₁.toAddSubgroup := PrimePowerIndexSubgroup.lt_iff.mp hlt
    have hmul : H₂.toAddSubgroup.relIndex H₁.toAddSubgroup * H₁.toAddSubgroup.index =
        H₂.toAddSubgroup.index :=
      AddSubgroup.relIndex_mul_index hBA.le
    have hpos₂ : 0 < H₂.toAddSubgroup.index := by
      rw [hk₂]
      exact pow_pos hp.out.pos k₂
    have hrel_ne_zero : H₂.toAddSubgroup.relIndex H₁.toAddSubgroup ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul
      omega
    have hrel_ne_one : H₂.toAddSubgroup.relIndex H₁.toAddSubgroup ≠ 1 := by
      rw [ne_eq, AddSubgroup.relIndex_eq_one]
      exact hBA.not_ge
    have hpos₁ : 0 < H₁.toAddSubgroup.index := by
      rw [hk₁]
      exact pow_pos hp.out.pos k₁
    have hidx_lt : H₁.toAddSubgroup.index < H₂.toAddSubgroup.index := by
      rw [← hmul]
      exact lt_mul_of_one_lt_left hpos₁ (by omega)
    rw [hk₁, hk₂] at hidx_lt
    exact (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp hidx_lt
  covBy_grade H₁ H₂ hcov := by
    let k₁ := H₁.exists_index_eq_pow.choose
    let k₂ := H₂.exists_index_eq_pow.choose
    have hk₁ : H₁.toAddSubgroup.index = p ^ k₁ := H₁.exists_index_eq_pow.choose_spec
    have hk₂ : H₂.toAddSubgroup.index = p ^ k₂ := H₂.exists_index_eq_pow.choose_spec
    change k₁ ⋖ k₂
    rw [Nat.covBy_iff_add_one_eq]
    have hBA : H₂.toAddSubgroup < H₁.toAddSubgroup := PrimePowerIndexSubgroup.lt_iff.mp hcov.lt
    have hmul : H₂.toAddSubgroup.relIndex H₁.toAddSubgroup * p ^ k₁ = p ^ k₂ := by
      rw [← hk₁, ← hk₂]
      exact AddSubgroup.relIndex_mul_index hBA.le
    have hk_lt : k₁ < k₂ := by
      have hpos₂ : 0 < p ^ k₂ := pow_pos hp.out.pos k₂
      have hrel_ne_zero : H₂.toAddSubgroup.relIndex H₁.toAddSubgroup ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hmul
        omega
      have hrel_ne_one : H₂.toAddSubgroup.relIndex H₁.toAddSubgroup ≠ 1 := by
        rw [ne_eq, AddSubgroup.relIndex_eq_one]
        exact hBA.not_ge
      have hpos₁ : 0 < p ^ k₁ := pow_pos hp.out.pos k₁
      have hpow_lt : p ^ k₁ < p ^ k₂ := by
        rw [← hmul]
        exact lt_mul_of_one_lt_left hpos₁ (by omega)
      exact (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp hpow_lt
    by_contra hne
    have hk_diff : 2 ≤ k₂ - k₁ := by omega
    let A := H₁.toAddSubgroup
    let B := H₂.toAddSubgroup
    let N : AddSubgroup A := B.addSubgroupOf A
    have hN_idx : N.index = p ^ (k₂ - k₁) := by
      have hpow_eq : p ^ k₂ = p ^ (k₂ - k₁) * p ^ k₁ := by
        rw [← pow_add, Nat.sub_add_cancel hk_lt.le]
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos k₁) (hmul.trans hpow_eq)
    have hN_ne : N.index ≠ 0 := by
      rw [hN_idx]
      exact (pow_pos hp.out.pos _).ne'
    let _ : Fintype (A ⧸ N) := AddSubgroup.fintypeOfIndexNeZero hN_ne
    have hcardQ : Fintype.card (A ⧸ N) = p ^ (k₂ - k₁) := by
      rw [← Nat.card_eq_fintype_card, ← AddSubgroup.index_eq_card, hN_idx]
    have hdvdQ : p ∣ Fintype.card (A ⧸ N) := by
      rw [hcardQ]
      exact dvd_pow_self p (by omega)
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hdvdQ
    let S : AddSubgroup (A ⧸ N) := AddSubgroup.zmultiples x
    have hS_card : Nat.card S = p := by
      rw [Nat.card_zmultiples, hx]
    have hS_idx : S.index = p ^ (k₂ - k₁ - 1) := by
      have hcm := S.card_mul_index
      rw [hS_card, Nat.card_eq_fintype_card, hcardQ] at hcm
      have hpow_split : p ^ (k₂ - k₁) = p * p ^ (k₂ - k₁ - 1) := by
        conv_lhs => rw [show k₂ - k₁ = 1 + (k₂ - k₁ - 1) by omega, pow_add, pow_one]
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos (hcm.trans hpow_split)
    let M' : AddSubgroup A := S.comap (QuotientAddGroup.mk' N)
    have hM'_idx : M'.index = p ^ (k₂ - k₁ - 1) := by
      rw [S.index_comap_of_surjective (QuotientAddGroup.mk'_surjective N), hS_idx]
    let M : AddSubgroup (Fin n → ℤ) := M'.map A.subtype
    have hM_idx : M.index = p ^ (k₂ - 1) := by
      rw [AddSubgroup.index_map_subtype, hM'_idx, hk₁, ← pow_add,
        show k₂ - k₁ - 1 + k₁ = k₂ - 1 by omega]
    have hNM' : N ≤ M' := by
      intro y hy
      change QuotientAddGroup.mk' N y ∈ S
      rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff y).mpr hy]
      exact S.zero_mem
    have hBM : B ≤ M := by
      have hNmap : N.map A.subtype = B := by
        ext z
        constructor
        · rintro ⟨⟨_, _⟩, hwB, rfl⟩
          exact hwB
        · intro hz
          exact ⟨⟨z, hBA.le hz⟩, hz, rfl⟩
      rw [← hNmap]
      exact AddSubgroup.map_mono hNM'
    have hMA : M ≤ A := AddSubgroup.map_subtype_le M'
    let C : PrimePowerIndexSubgroup n p := ⟨M, k₂ - 1, hM_idx⟩
    have hH₁C : H₁ < C := by
      rw [PrimePowerIndexSubgroup.lt_iff]
      refine lt_of_le_of_ne hMA fun hEq ↦ ?_
      have hidx_eq : p ^ (k₂ - 1) = p ^ k₁ := by
        rw [← hM_idx, ← hk₁]
        exact congrArg AddSubgroup.index hEq
      have := Nat.pow_right_injective hp.out.one_lt hidx_eq
      omega
    have hCH₂ : C < H₂ := by
      rw [PrimePowerIndexSubgroup.lt_iff]
      refine lt_of_le_of_ne hBM fun hEq ↦ ?_
      have hidx_eq : p ^ k₂ = p ^ (k₂ - 1) := by
        rw [← hk₂, ← hM_idx]
        exact congrArg AddSubgroup.index hEq
      have := Nat.pow_right_injective hp.out.one_lt hidx_eq
      omega
    exact hcov.2 hH₁C hCH₂

/-- `GradeMinOrder ℕ` on `PrimePowerIndexSubgroup n p`. -/
noncomputable instance instGradeMinOrderPrimePowerIndexSubgroup (n p : ℕ) [hp : Fact p.Prime] :
    GradeMinOrder ℕ (PrimePowerIndexSubgroup n p) :=
  { instGradeOrderPrimePowerIndexSubgroup n p with
    isMin_grade := fun H hH ↦ by
      have hbot : H = ⊥ := eq_bot_iff.mpr (hH bot_le)
      subst hbot
      have hk0 : (⊥ : PrimePowerIndexSubgroup n p).toAddSubgroup.index =
          p ^ (grade ℕ (⊥ : PrimePowerIndexSubgroup n p)) :=
        (⊥ : PrimePowerIndexSubgroup n p).exists_index_eq_pow.choose_spec
      rw [PrimePowerIndexSubgroup.toAddSubgroup_bot, AddSubgroup.index_top] at hk0
      have h0 : grade ℕ (⊥ : PrimePowerIndexSubgroup n p) = 0 :=
        Nat.pow_right_injective hp.out.one_lt (by simpa using hk0.symm)
      change IsMin (grade ℕ (⊥ : PrimePowerIndexSubgroup n p))
      rw [h0]
      exact isMin_bot }

/-- The index of `H.toAddSubgroup` in `Fin n → ℤ` equals `p ^ grade ℕ H`. -/
@[simp, grind =]
theorem PrimePowerIndexSubgroup.index_toAddSubgroup {n p : ℕ} [Fact p.Prime]
    (H : PrimePowerIndexSubgroup n p) :
    H.toAddSubgroup.index = p ^ grade ℕ H := by
  exact H.exists_index_eq_pow.choose_spec

/-- For prime `p`, `H.toAddSubgroup.index = p ^ k` holds if and only if `grade ℕ H = k`. -/
theorem PrimePowerIndexSubgroup.index_toAddSubgroup_eq_pow_iff {n p : ℕ} [hp : Fact p.Prime]
    (H : PrimePowerIndexSubgroup n p) (k : ℕ) :
    H.toAddSubgroup.index = p ^ k ↔ grade ℕ H = k := by
  rw [H.index_toAddSubgroup]
  exact ⟨fun h ↦ Nat.pow_right_injective hp.out.one_lt h, fun h ↦ h ▸ rfl⟩

end Grading

/-! ### 2. Hermite normal form representation and upper homogeneity -/

section HermiteAndUpho

private lemma finrank_toIntSubmodule_eq {n : ℕ} {H : AddSubgroup (Fin n → ℤ)} (hH : H.index ≠ 0) :
    Module.finrank ℤ H.toIntSubmodule = n := by
  have : H.FiniteIndex := ⟨hH⟩
  have hfin : Finite ((Fin n → ℤ) ⧸ H.toIntSubmodule) :=
    AddSubgroup.finite_quotient_of_finiteIndex (H := H)
  rw [(Submodule.finiteQuotient_iff H.toIntSubmodule).mp hfin, Module.finrank_fin_fun]

private lemma exists_square_hnf_of_index_ne_zero {n : ℕ} {H : AddSubgroup (Fin n → ℤ)}
    (hH : H.index ≠ 0) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ,
      A.IsHermiteNormalForm ∧ LinearMap.range A.mulVecLin = H.toIntSubmodule := by
  obtain ⟨m, A, hA, hrange⟩ :=
    Matrix.exists_isHermiteNormalForm_range_mulVecLin_eq H.toIntSubmodule
  have hfinrank : Module.finrank ℤ H.toIntSubmodule = n := finrank_toIntSubmodule_eq hH
  have hm : m = n := by
    have hrank := hA.rank_eq
    rw [Matrix.rank, hrange, hfinrank] at hrank
    exact hrank.symm
  subst hm
  exact ⟨A, hA, hrange⟩

private lemma mulVecLin_injective_of_hnf {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsHermiteNormalForm) :
    Function.Injective A.mulVecLin :=
  (injective_iff_map_eq_zero A.mulVecLin).mpr fun _ hv ↦
    Matrix.eq_zero_of_mulVec_eq_zero hA.det_pos.ne' hv

private lemma index_range_mulVecLin_eq_prod_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsHermiteNormalForm) :
    ((LinearMap.range A.mulVecLin).toAddSubgroup.index : ℤ) = ∏ i : Fin n, A i i := by
  let L : Submodule ℤ (Fin n → ℤ) := LinearMap.range A.mulVecLin
  let e : (Fin n → ℤ) ≃ₗ[ℤ] L :=
    LinearEquiv.ofInjective A.mulVecLin (mulVecLin_injective_of_hnf hA)
  have hcard := Submodule.natAbs_det_equiv L e
  have hcomp : L.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : (Fin n → ℤ) →+ L) = A.mulVecLin := by
    ext x i
    rfl
  have hdet : LinearMap.det A.mulVecLin = A.det := LinearMap.det_toLin' A
  rw [hcomp, hdet] at hcard
  have hidx : L.toAddSubgroup.index = A.det.natAbs := by
    rw [AddSubgroup.index_eq_card]
    exact hcard.symm
  rw [hidx, Int.natAbs_of_nonneg hA.det_pos.le, hA.det_eq_prod_diag]

/-- Explicit order isomorphism `Set.Ici H ≃o PrimePowerIndexSubgroup n p` induced by the unique
square Hermite normal form basis of `H`. -/
noncomputable def iciOrderIsoPrimePowerIndexSubgroup {n p : ℕ} [hp : Fact p.Prime]
    (H : PrimePowerIndexSubgroup n p) :
    Set.Ici H ≃o PrimePowerIndexSubgroup n p := by
  have hH_ne : H.toAddSubgroup.index ≠ 0 := by
    rw [H.index_toAddSubgroup]
    exact (pow_pos hp.out.pos _).ne'
  have hex := exists_square_hnf_of_index_ne_zero hH_ne
  let A : Matrix (Fin n) (Fin n) ℤ := hex.choose
  have hA : A.IsHermiteNormalForm := hex.choose_spec.1
  have hrange_sub : LinearMap.range A.mulVecLin = H.toAddSubgroup.toIntSubmodule :=
    hex.choose_spec.2
  let f : (Fin n → ℤ) →+ (Fin n → ℤ) := A.mulVecLin.toAddMonoidHom
  have hf_inj : Function.Injective f := mulVecLin_injective_of_hnf hA
  have hf_range : f.range = H.toAddSubgroup := by
    ext x
    exact SetLike.ext_iff.mp hrange_sub x
  refine
    { toFun := fun M ↦
        ⟨M.1.toAddSubgroup.comap f, by
          have hMH : M.1.toAddSubgroup ≤ H.toAddSubgroup := M.2
          rw [AddSubgroup.index_comap, hf_range]
          have hdvd : M.1.toAddSubgroup.relIndex H.toAddSubgroup ∣ p ^ grade ℕ M.1 := by
            rw [← M.1.index_toAddSubgroup]
            exact AddSubgroup.relIndex_dvd_index_of_le hMH
          obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
          exact ⟨c, hc⟩⟩
      invFun := fun K ↦
        ⟨⟨K.toAddSubgroup.map f, by
            rw [K.toAddSubgroup.index_map_of_injective hf_inj, hf_range,
              K.index_toAddSubgroup, H.index_toAddSubgroup, ← pow_add]
            exact ⟨grade ℕ K + grade ℕ H, rfl⟩⟩,
          by
            change K.toAddSubgroup.map f ≤ H.toAddSubgroup
            rw [← hf_range]
            rintro x ⟨y, -, rfl⟩
            exact ⟨y, rfl⟩⟩
      left_inv := fun M ↦ by
        ext x
        change x ∈ (M.1.toAddSubgroup.comap f).map f ↔ x ∈ M.1.toAddSubgroup
        rw [AddSubgroup.map_comap_eq, hf_range, inf_eq_right.mpr M.2]
      right_inv := fun K ↦ by
        ext x
        change x ∈ (K.toAddSubgroup.map f).comap f ↔ x ∈ K.toAddSubgroup
        rw [AddSubgroup.comap_map_eq_self_of_injective hf_inj]
      map_rel_iff' := fun {M₁ M₂} ↦ by
        change M₂.1.toAddSubgroup.comap f ≤ M₁.1.toAddSubgroup.comap f ↔
          M₂.1.toAddSubgroup ≤ M₁.1.toAddSubgroup
        refine ⟨fun h ↦ ?_, fun h ↦ AddSubgroup.comap_mono h⟩
        have hmap := AddSubgroup.map_mono (f := f) h
        rwa [AddSubgroup.map_comap_eq, AddSubgroup.map_comap_eq, hf_range,
          inf_eq_right.mpr M₂.2, inf_eq_right.mpr M₁.2] at hmap }

/-- **Upper homogeneity of `PrimePowerIndexSubgroup n p`**: for any `n : ℕ` and prime `p`, the
poset of prime-power-index subgroups of `ℤ^n` ordered by reverse inclusion is upper homogeneous. -/
instance instIsUphoPrimePowerIndexSubgroup (n p : ℕ) [Fact p.Prime] :
    IsUpho (PrimePowerIndexSubgroup n p) where
  nonempty_orderIso_Ici H := ⟨iciOrderIsoPrimePowerIndexSubgroup H⟩

end HermiteAndUpho

/-! ### 3. Hermite normal form enumeration and rank generating function -/

section HNFCounting

private def hnfEntryFinset (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (i j : Fin n) : Finset ℤ :=
  if j < i then {0}
  else if j = i then {((p ^ e i : ℕ) : ℤ)}
  else (Finset.range (p ^ e i)).map ⟨Nat.cast, Nat.cast_injective⟩

private lemma mem_map_natCast_range {m : ℕ} {z : ℤ} :
    z ∈ (Finset.range m).map ⟨Nat.cast, Nat.cast_injective⟩ ↔ 0 ≤ z ∧ z < (m : ℤ) := by
  simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  refine ⟨?_, fun ⟨hz0, hzm⟩ ↦ ⟨z.toNat, ?_, Int.toNat_of_nonneg hz0⟩⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Nat.cast_nonneg a, Nat.cast_lt.mpr ha⟩
  · have hlt : (z.toNat : ℤ) < (m : ℤ) := by rwa [Int.toNat_of_nonneg hz0]
    exact Nat.cast_lt.mp hlt

/-- The finite set of `n × n` integer matrices in Hermite normal form with diagonal entries
`(p ^ e 0, ..., p ^ e (n - 1))`. -/
def hnfDiagFinset (n p : ℕ) (e : Fin n → ℕ) : Finset (Matrix (Fin n) (Fin n) ℤ) :=
  (Fintype.piFinset fun i : Fin n ↦
    Fintype.piFinset fun j : Fin n ↦ hnfEntryFinset p e i j).map ⟨Matrix.of, Matrix.of.injective⟩

/-- Definitional unfolding of `hnfDiagFinset`. -/
theorem hnfDiagFinset_def (n p : ℕ) (e : Fin n → ℕ) :
    hnfDiagFinset n p e =
      (Fintype.piFinset fun i : Fin n ↦
        Fintype.piFinset fun j : Fin n ↦
          if j < i then {0}
          else if j = i then {((p ^ e i : ℕ) : ℤ)}
          else (Finset.range (p ^ e i)).map ⟨Nat.cast, Nat.cast_injective⟩).map
        ⟨Matrix.of, Matrix.of.injective⟩ := by
  rfl

/-- Membership characterization for `hnfDiagFinset`: for `0 < p`, a matrix `A` lies in
`hnfDiagFinset n p e` if and only if `A` is in Hermite normal form with diagonal `p ^ e i`. -/
@[simp, grind =]
theorem mem_hnfDiagFinset {n p : ℕ} (hp : 0 < p) {e : Fin n → ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} :
    A ∈ hnfDiagFinset n p e ↔
      A.IsHermiteNormalForm ∧ ∀ i : Fin n, A i i = ((p ^ e i : ℕ) : ℤ) := by
  have hiff :
      A ∈ hnfDiagFinset n p e ↔ ∀ i j : Fin n, A i j ∈ hnfEntryFinset p e i j := by
    rw [hnfDiagFinset, Finset.mem_map]
    simp only [Fintype.mem_piFinset, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨g, hg, hEq⟩ i j ↦ by rw [← hEq]; exact hg i j,
      fun h ↦ ⟨Matrix.of.symm A, fun i j ↦ h i j, Matrix.of.apply_symm_apply A⟩⟩
  rw [hiff]
  constructor
  · intro hmem
    have hdiag : ∀ i : Fin n, A i i = ((p ^ e i : ℕ) : ℤ) := fun i ↦ by
      have hi := hmem i i
      dsimp only [hnfEntryFinset] at hi
      rw [ite_eq_right_iff.mpr fun h ↦ (lt_irrefl i h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Finset.mem_singleton] at hi
      exact hi
    refine ⟨Matrix.isHermiteNormalForm_iff.mpr ⟨id, {
      strictMono := strictMono_id
      pivot_pos := fun j ↦ by
        change 0 < A j j
        rw [hdiag j]
        exact Nat.cast_pos.mpr (pow_pos hp (e j))
      eq_zero_of_lt := fun j {i} hji ↦ by
        dsimp only [id_eq] at hji
        have hij := hmem i j
        dsimp only [hnfEntryFinset] at hij
        rw [ite_eq_left_iff.mpr fun h ↦ (h hji).elim, Finset.mem_singleton] at hij
        exact hij
      nonneg_of_lt := fun {j j'} hjj' ↦ by
        have hij := hmem j j'
        dsimp only [hnfEntryFinset] at hij
        rw [ite_eq_right_iff.mpr fun h ↦ (hjj'.not_gt h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hjj'.ne' h).elim, mem_map_natCast_range] at hij
        exact hij.1
      lt_pivot_of_lt := fun {j j'} hjj' ↦ by
        have hij := hmem j j'
        dsimp only [hnfEntryFinset] at hij
        rw [ite_eq_right_iff.mpr fun h ↦ (hjj'.not_gt h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hjj'.ne' h).elim, mem_map_natCast_range] at hij
        change A j j' < A j j
        rw [hdiag j]
        exact hij.2 }⟩, hdiag⟩
  · rintro ⟨hA, hdiag⟩ i j
    have hid := hA.isHermitePivotedBy_id
    dsimp only [hnfEntryFinset]
    split_ifs with hji hjeq
    · rw [Finset.mem_singleton]
      exact hid.eq_zero_of_lt j hji
    · subst hjeq
      rw [Finset.mem_singleton]
      exact hdiag j
    · have hij : i < j := lt_of_le_of_ne (not_lt.mp hji) (Ne.symm hjeq)
      rw [mem_map_natCast_range, ← hdiag i]
      exact ⟨hid.nonneg_of_lt hij, hid.lt_pivot_of_lt hij⟩

/-- Cardinality of `hnfDiagFinset n p e`: row `i` contributes `(p ^ (n - 1 - i)) ^ e i` independent
upper-triangular residue choices. -/
theorem card_hnfDiagFinset (n p : ℕ) (e : Fin n → ℕ) :
    (hnfDiagFinset n p e).card = ∏ i : Fin n, (p ^ (n - 1 - i.1)) ^ e i := by
  rw [hnfDiagFinset, Finset.card_map, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_piFinset]
  have hsub :
      ∏ j : Fin n, (hnfEntryFinset p e i j).card =
        ∏ j ∈ Finset.Ioi i, (hnfEntryFinset p e i j).card := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [Finset.mem_Ioi, not_lt] at hj
    rcases lt_or_eq_of_le hj with hji | rfl
    · simp [hnfEntryFinset, hji]
    · simp [hnfEntryFinset]
  have hIoi :
      ∀ j ∈ Finset.Ioi i, (hnfEntryFinset p e i j).card = p ^ e i := by
    intro j hj
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hnotlt : ¬ j < i := hij.not_gt
    have hne : j ≠ i := hij.ne'
    simp [hnfEntryFinset, hnotlt, hne]
  rw [hsub, Finset.prod_congr rfl hIoi, Finset.prod_const, Fin.card_Ioi, ← pow_mul, mul_comm,
    pow_mul]

/-- The finite set of `n × n` integer matrices in Hermite normal form whose diagonal product is
`p ^ k`. -/
def hnfPrimePowFinset (n p k : ℕ) : Finset (Matrix (Fin n) (Fin n) ℤ) :=
  (Finset.Nat.antidiagonalTuple n k).biUnion (hnfDiagFinset n p)

/-- Definitional unfolding of `hnfPrimePowFinset`. -/
theorem hnfPrimePowFinset_def (n p k : ℕ) :
    hnfPrimePowFinset n p k =
      (Finset.Nat.antidiagonalTuple n k).biUnion (hnfDiagFinset n p) := by
  rfl

/-- Membership characterization for `hnfPrimePowFinset`: for prime `p`, a square matrix `A` lies in
`hnfPrimePowFinset n p k` if and only if `A` is in Hermite normal form and
`∏ i, A i i = (p : ℤ) ^ k`. -/
@[simp, grind =]
theorem mem_hnfPrimePowFinset {n p k : ℕ} [hp : Fact p.Prime]
    {A : Matrix (Fin n) (Fin n) ℤ} :
    A ∈ hnfPrimePowFinset n p k ↔
      A.IsHermiteNormalForm ∧ ∏ i : Fin n, A i i = (p : ℤ) ^ k := by
  rw [hnfPrimePowFinset_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨e, he, hA⟩
    rw [Finset.Nat.mem_antidiagonalTuple] at he
    obtain ⟨hAhnf, hdiag⟩ := (mem_hnfDiagFinset hp.out.pos).mp hA
    refine ⟨hAhnf, ?_⟩
    calc
      ∏ i : Fin n, A i i = ∏ i : Fin n, ((p ^ e i : ℕ) : ℤ) :=
        Finset.prod_congr rfl fun i _ ↦ hdiag i
      _ = (((∏ i : Fin n, p ^ e i : ℕ) : ℤ)) := by norm_cast
      _ = ((p ^ (∑ i : Fin n, e i) : ℕ) : ℤ) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = (p : ℤ) ^ k := by rw [he, Nat.cast_pow]
  · rintro ⟨hAhnf, hprod⟩
    have hnat_prod : ∏ i : Fin n, (A i i).toNat = p ^ k := by
      have hcast : (((∏ i : Fin n, (A i i).toNat : ℕ) : ℤ)) = ((p ^ k : ℕ) : ℤ) := by
        rw [Nat.cast_prod, Nat.cast_pow, ← hprod]
        exact Finset.prod_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hAhnf.diag_pos i).le
      exact Int.ofNat.inj hcast
    have hex_e : ∀ i : Fin n, ∃ m : ℕ, (A i i).toNat = p ^ m := by
      intro i
      have hdvd : (A i i).toNat ∣ p ^ k := by
        rw [← hnat_prod]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
      exact ⟨m, hm⟩
    choose e he using hex_e
    have hsum : ∑ i : Fin n, e i = k := by
      have hpow_eq : p ^ (∑ i : Fin n, e i) = p ^ k := by
        rw [← Finset.prod_pow_eq_pow_sum, ← hnat_prod]
        exact Finset.prod_congr rfl fun i _ ↦ (he i).symm
      exact Nat.pow_right_injective hp.out.one_lt hpow_eq
    refine ⟨e, Finset.Nat.mem_antidiagonalTuple.mpr hsum,
      (mem_hnfDiagFinset hp.out.pos).mpr ⟨hAhnf, fun i ↦ ?_⟩⟩
    rw [← he i, Int.toNat_of_nonneg (hAhnf.diag_pos i).le]

/-- Cardinality of `hnfPrimePowFinset n p k` as a weighted sum over
`Finset.Nat.antidiagonalTuple`. -/
theorem card_hnfPrimePowFinset (n p k : ℕ) [hp : Fact p.Prime] :
    (hnfPrimePowFinset n p k).card =
      ∑ f ∈ Finset.Nat.antidiagonalTuple n k, ∏ j : Fin n, (p ^ j.1) ^ f j := by
  have hdisj :
      Set.PairwiseDisjoint (Finset.Nat.antidiagonalTuple n k : Set (Fin n → ℕ))
        (hnfDiagFinset n p) := by
    intro e₁ _ e₂ _ hne
    refine Finset.disjoint_left.mpr fun A h₁ h₂ ↦ hne ?_
    obtain ⟨-, hd₁⟩ := (mem_hnfDiagFinset hp.out.pos).mp h₁
    obtain ⟨-, hd₂⟩ := (mem_hnfDiagFinset hp.out.pos).mp h₂
    ext i
    have hcast : ((p ^ e₁ i : ℕ) : ℤ) = ((p ^ e₂ i : ℕ) : ℤ) := (hd₁ i).symm.trans (hd₂ i)
    exact Nat.pow_right_injective hp.out.one_lt (Int.ofNat.inj hcast)
  rw [hnfPrimePowFinset_def, Finset.card_biUnion hdisj]
  simp_rw [card_hnfDiagFinset]
  refine Finset.sum_bij (fun e _ ↦ e ∘ Fin.rev) ?_ ?_ ?_ ?_
  · intro e he
    rw [Finset.Nat.mem_antidiagonalTuple] at he ⊢
    simpa [Function.comp_apply] using (Equiv.sum_comp Fin.revPerm e).trans he
  · intro e₁ _ e₂ _ hEq
    ext i
    have hi := congrFun hEq i.rev
    simpa [Fin.rev_rev] using hi
  · intro f hf
    refine ⟨f ∘ Fin.rev, ?_, ?_⟩
    · rw [Finset.Nat.mem_antidiagonalTuple] at hf ⊢
      simpa [Function.comp_apply] using (Equiv.sum_comp Fin.revPerm f).trans hf
    · ext j
      simp [Fin.rev_rev]
  · intro e _
    refine (Equiv.prod_comp Fin.revPerm (fun i : Fin n ↦ (p ^ (n - 1 - i.1)) ^ e i)).symm.trans ?_
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hrev : n - 1 - (Fin.rev j).1 = j.1 := by
      rw [Fin.val_rev]
      omega
    change (p ^ (n - 1 - (Fin.rev j).1)) ^ e (Fin.rev j) = (p ^ j.1) ^ e (Fin.rev j)
    rw [hrev]

/-- `PrimePowerIndexSubgroup n p` has finite rank levels (`IsFiniteTypeGraded`). -/
instance instIsFiniteTypeGradedPrimePowerIndexSubgroup (n p : ℕ) [hp : Fact p.Prime] :
    IsFiniteTypeGraded (PrimePowerIndexSubgroup n p) where
  finite_rankLevel k := by
    let g : ↥(hnfPrimePowFinset n p k) → PrimePowerIndexSubgroup n p := fun A ↦
      ⟨(LinearMap.range A.1.mulVecLin).toAddSubgroup, k, by
        obtain ⟨hAhnf, hprod⟩ := mem_hnfPrimePowFinset.mp A.2
        have hidx := index_range_mulVecLin_eq_prod_diag hAhnf
        rw [hprod, ← Nat.cast_pow] at hidx
        exact Int.ofNat.inj hidx⟩
    have hsub : rankLevel (PrimePowerIndexSubgroup n p) k ⊆ Set.range g := by
      intro H hH
      have hk : H.toAddSubgroup.index = p ^ k := by
        rw [H.index_toAddSubgroup, mem_rankLevel.mp hH]
      have hne : H.toAddSubgroup.index ≠ 0 := by
        rw [hk]
        exact (pow_pos hp.out.pos k).ne'
      obtain ⟨A, hA, hrange⟩ := exists_square_hnf_of_index_ne_zero hne
      have hprod : ∏ i : Fin n, A i i = (p : ℤ) ^ k := by
        rw [← index_range_mulVecLin_eq_prod_diag hA, hrange]
        change (H.toAddSubgroup.index : ℤ) = (p : ℤ) ^ k
        rw [hk, Nat.cast_pow]
      refine ⟨⟨A, mem_hnfPrimePowFinset.mpr ⟨hA, hprod⟩⟩, ?_⟩
      ext x
      exact SetLike.ext_iff.mp hrange x
    exact (Set.finite_range g).subset hsub

/-- Noncomputable `LocallyFiniteOrder` instance on `PrimePowerIndexSubgroup n p`. -/
noncomputable instance instLocallyFiniteOrderPrimePowerIndexSubgroup (n p : ℕ) [Fact p.Prime] :
    LocallyFiniteOrder (PrimePowerIndexSubgroup n p) :=
  locallyFiniteOrderOfFiniteTypeGraded

/-- Bijection cardinality identity: the number of index-`p ^ k` subgroups of `ℤ^n` equals the
number of `n × n` integer matrices in Hermite normal form with diagonal product `p ^ k`. -/
theorem card_rankLevelFinset_primePowerIndexSubgroup_eq_card_hnf (n p k : ℕ) [hp : Fact p.Prime] :
    (rankLevelFinset (PrimePowerIndexSubgroup n p) k).card =
      (hnfPrimePowFinset n p k).card := by
  symm
  refine Finset.card_bij
    (fun A hA ↦
      ⟨(LinearMap.range A.mulVecLin).toAddSubgroup, k, by
        obtain ⟨hAhnf, hprod⟩ := mem_hnfPrimePowFinset.mp hA
        have hidx := index_range_mulVecLin_eq_prod_diag hAhnf
        rw [hprod, ← Nat.cast_pow] at hidx
        exact Int.ofNat.inj hidx⟩)
    ?_ ?_ ?_
  · intro A hA
    obtain ⟨hAhnf, hprod⟩ := mem_hnfPrimePowFinset.mp hA
    rw [mem_rankLevelFinset, ← PrimePowerIndexSubgroup.index_toAddSubgroup_eq_pow_iff]
    have hidx := index_range_mulVecLin_eq_prod_diag hAhnf
    rw [hprod, ← Nat.cast_pow] at hidx
    exact Int.ofNat.inj hidx
  · intro A₁ hA₁ A₂ hA₂ hEq
    obtain ⟨hAhnf₁, -⟩ := mem_hnfPrimePowFinset.mp hA₁
    obtain ⟨hAhnf₂, -⟩ := mem_hnfPrimePowFinset.mp hA₂
    have hsub : LinearMap.range A₁.mulVecLin = LinearMap.range A₂.mulVecLin := by
      ext x
      exact SetLike.ext_iff.mp (congrArg PrimePowerIndexSubgroup.toAddSubgroup hEq) x
    exact hAhnf₁.eq_of_range_mulVecLin_eq hAhnf₂ hsub
  · intro H hH
    have hk : H.toAddSubgroup.index = p ^ k := by
      rw [H.index_toAddSubgroup, mem_rankLevelFinset.mp hH]
    have hne : H.toAddSubgroup.index ≠ 0 := by
      rw [hk]
      exact (pow_pos hp.out.pos k).ne'
    obtain ⟨A, hA, hrange⟩ := exists_square_hnf_of_index_ne_zero hne
    have hprod : ∏ i : Fin n, A i i = (p : ℤ) ^ k := by
      rw [← index_range_mulVecLin_eq_prod_diag hA, hrange]
      change (H.toAddSubgroup.index : ℤ) = (p : ℤ) ^ k
      rw [hk, Nat.cast_pow]
    refine ⟨A, mem_hnfPrimePowFinset.mpr ⟨hA, hprod⟩, ?_⟩
    ext x
    exact SetLike.ext_iff.mp hrange x

/-- Exact formula for the number of index-`p ^ k` subgroups of `ℤ^n`. -/
theorem card_rankLevelFinset_primePowerIndexSubgroup (n p k : ℕ) [Fact p.Prime] :
    (rankLevelFinset (PrimePowerIndexSubgroup n p) k).card =
      ∑ f ∈ Finset.Nat.antidiagonalTuple n k, ∏ j : Fin n, (p ^ j.1) ^ f j := by
  rw [card_rankLevelFinset_primePowerIndexSubgroup_eq_card_hnf, card_hnfPrimePowFinset]

private noncomputable def geomSeries {R : Type*} [Semiring R] (c : R) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ c ^ m

private lemma coeff_prod_geomSeries {R : Type*} [CommSemiring R] (p n k : ℕ) :
    PowerSeries.coeff k (∏ j ∈ Finset.range n, geomSeries ((p ^ j : ℕ) : R)) =
      ((∑ f ∈ Finset.Nat.antidiagonalTuple n k, ∏ j : Fin n, (p ^ j.1) ^ f j : ℕ) : R) := by
  induction n generalizing k with
  | zero =>
    rw [Finset.prod_range_zero, PowerSeries.coeff_one]
    cases k with
    | zero =>
      rw [Finset.Nat.antidiagonalTuple_zero_zero, Finset.sum_singleton]
      simp
    | succ k =>
      rw [Finset.Nat.antidiagonalTuple_zero_succ, Finset.sum_empty, Nat.cast_zero]
      simp
  | succ n ih =>
    rw [Finset.prod_range_succ, PowerSeries.coeff_mul]
    have hterm :
        ∀ ab ∈ Finset.antidiagonal k,
          PowerSeries.coeff ab.1 (∏ j ∈ Finset.range n, geomSeries ((p ^ j : ℕ) : R)) *
              PowerSeries.coeff ab.2 (geomSeries ((p ^ n : ℕ) : R)) =
            (((∑ g ∈ Finset.Nat.antidiagonalTuple n ab.1,
                ∏ j : Fin n, (p ^ j.1) ^ g j) * (p ^ n) ^ ab.2 : ℕ) : R) := by
      intro ab _
      rw [ih ab.1, geomSeries, PowerSeries.coeff_mk]
      push_cast
      rfl
    rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum]
    congr 1
    have hsigma :
        ∑ ab ∈ Finset.antidiagonal k,
            (∑ g ∈ Finset.Nat.antidiagonalTuple n ab.1, ∏ j : Fin n, (p ^ j.1) ^ g j) *
              (p ^ n) ^ ab.2 =
          ∑ x ∈ (Finset.antidiagonal k).sigma (fun ab ↦ Finset.Nat.antidiagonalTuple n ab.1),
            (∏ j : Fin n, (p ^ j.1) ^ x.2 j) * (p ^ n) ^ x.1.2 := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun ab _ ↦ Finset.sum_mul _ _ _
    rw [hsigma]
    refine Finset.sum_bij'
      (fun (x : Σ _ : ℕ × ℕ, Fin n → ℕ) _ ↦ Fin.snoc x.2 x.1.2)
      (fun (f : Fin (n + 1) → ℕ) _ ↦
        ⟨(∑ j : Fin n, f j.castSucc, f (Fin.last n)), Fin.init f⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨a, b⟩, g⟩ hx
      rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hx
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, hx.2, hx.1]
    · intro f hf
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_castSucc] at hf
      rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple]
      exact ⟨hf, rfl⟩
    · rintro ⟨⟨a, b⟩, g⟩ hx
      rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hx
      rw [Sigma.ext_iff]
      dsimp only
      exact ⟨Prod.ext (by simp [Fin.snoc_castSucc, hx.2]) (by simp [Fin.snoc_last]),
        heq_of_eq (by ext j; simp [Fin.init, Fin.snoc_castSucc])⟩
    · intro f _
      exact Fin.snoc_init_self f
    · rintro ⟨⟨a, b⟩, g⟩ _
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma geomSeries_mul_one_sub_smul_X {R : Type*} [CommRing R] (c : R) :
    geomSeries c * (1 - c • PowerSeries.X) = 1 := by
  have hfix : 1 + PowerSeries.C c * (geomSeries c * PowerSeries.X) = geomSeries c := by
    ext m
    cases m <;> simp [geomSeries, pow_succ']
  calc
    geomSeries c * (1 - c • PowerSeries.X)
        = geomSeries c - PowerSeries.C c * (geomSeries c * PowerSeries.X) := by
          rw [Algebra.smul_def, algebraMap_eq]
          ring
    _ = (1 + PowerSeries.C c * (geomSeries c * PowerSeries.X)) -
          PowerSeries.C c * (geomSeries c * PowerSeries.X) := by
          conv_lhs => enter [1]; rw [← hfix]
    _ = 1 := add_sub_cancel_right _ _

/-- Rank generating function of `PrimePowerIndexSubgroup n p` as a product of geometric series
$\prod_{j=0}^{n-1} \sum_{m \ge 0} (p^j x)^m$. -/
theorem rankGenFun_primePowerIndexSubgroup_eq_prod_geom {R : Type*} [CommSemiring R]
    (n p : ℕ) [Fact p.Prime] :
    rankGenFun R (PrimePowerIndexSubgroup n p) =
      ∏ j ∈ Finset.range n, PowerSeries.mk (fun m ↦ (((p ^ j : ℕ) : R) ^ m)) := by
  ext k
  rw [coeff_rankGenFun, card_rankLevelFinset_primePowerIndexSubgroup]
  exact (coeff_prod_geomSeries (R := R) p n k).symm

/-- **Rank generating function product identity**:
$F_P(x) \cdot \prod_{j=0}^{n-1} (1 - p^j x) = 1$ in $R\llbracket X \rrbracket$ over any
commutative ring `R`. -/
theorem rankGenFun_primePowerIndexSubgroup_mul_prod_eq_one (R : Type*) [CommRing R]
    (n p : ℕ) [Fact p.Prime] :
    rankGenFun R (PrimePowerIndexSubgroup n p) *
        ∏ j ∈ Finset.range n, (1 - ((p ^ j : ℕ) : R) • PowerSeries.X) = 1 := by
  rw [rankGenFun_primePowerIndexSubgroup_eq_prod_geom]
  change (∏ j ∈ Finset.range n, geomSeries ((p ^ j : ℕ) : R)) *
      (∏ j ∈ Finset.range n, (1 - ((p ^ j : ℕ) : R) • PowerSeries.X)) = 1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ ↦ geomSeries_mul_one_sub_smul_X ((p ^ j : ℕ) : R)

private lemma constantCoeff_prod_one_sub_pow_smul_X (R : Type*) [CommRing R] (n p : ℕ) :
    PowerSeries.constantCoeff (R := R)
      (∏ j ∈ Finset.range n, (1 - ((p ^ j : ℕ) : R) • PowerSeries.X)) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun j _ ↦ by simp

/-- **Rank generating function (`invOfUnit` form)**: over any commutative ring `R`,
$F_P(x) = \bigl(\prod_{j=0}^{n-1} (1 - p^j x)\bigr)^{-1}$ in $R\llbracket X \rrbracket$. -/
theorem rankGenFun_primePowerIndexSubgroup_eq_invOfUnit (R : Type*) [CommRing R]
    (n p : ℕ) [Fact p.Prime] :
    rankGenFun R (PrimePowerIndexSubgroup n p) =
      PowerSeries.invOfUnit
        (∏ j ∈ Finset.range n, (1 - ((p ^ j : ℕ) : R) • PowerSeries.X)) 1 := by
  have hconst := constantCoeff_prod_one_sub_pow_smul_X R n p
  have hmul := congrArg
    (· * PowerSeries.invOfUnit
      (∏ j ∈ Finset.range n, (1 - ((p ^ j : ℕ) : R) • PowerSeries.X)) 1)
    (rankGenFun_primePowerIndexSubgroup_mul_prod_eq_one R n p)
  rw [mul_assoc, PowerSeries.mul_invOfUnit _ 1 hconst, mul_one, one_mul] at hmul
  exact hmul

/-- **Rank generating function (field inverse form)**: over any field `K`,
$F_P(x) = \bigl(\prod_{j=0}^{n-1} (1 - p^j x)\bigr)^{-1}$ in $K\llbracket X \rrbracket$. -/
theorem rankGenFun_primePowerIndexSubgroup_eq_inv (K : Type*) [Field K]
    (n p : ℕ) [Fact p.Prime] :
    rankGenFun K (PrimePowerIndexSubgroup n p) =
      (∏ j ∈ Finset.range n, (1 - ((p ^ j : ℕ) : K) • PowerSeries.X))⁻¹ := by
  have hconst := constantCoeff_prod_one_sub_pow_smul_X K n p
  rw [rankGenFun_primePowerIndexSubgroup_eq_invOfUnit, PowerSeries.invOfUnit_eq' _ 1 hconst]

end HNFCounting

/-! ### 4. Characteristic generating function and extension of the subspace lattice -/

section CharGenFunAndSubspaceExtension

/-- **Characteristic generating function of `PrimePowerIndexSubgroup n p`**: deduced from the
multiplicative inverse theorem (`charGenFun_mul_rankGenFun`),
$\chi_P(x) = \prod_{j=0}^{n-1} (1 - p^j x)$ in $R\llbracket X \rrbracket$. -/
theorem charGenFun_primePowerIndexSubgroup (R : Type*) [CommRing R] (n p : ℕ) [Fact p.Prime] :
    charGenFun R (PrimePowerIndexSubgroup n p) =
      ∏ j ∈ Finset.range n, (1 - ((p ^ j : ℕ) : R) • PowerSeries.X) := by
  let Q : R⟦X⟧ := ∏ j ∈ Finset.range n, (1 - ((p ^ j : ℕ) : R) • PowerSeries.X)
  calc
    charGenFun R (PrimePowerIndexSubgroup n p)
        = charGenFun R (PrimePowerIndexSubgroup n p) *
            (rankGenFun R (PrimePowerIndexSubgroup n p) * Q) := by
          rw [rankGenFun_primePowerIndexSubgroup_mul_prod_eq_one, mul_one]
    _ = (charGenFun R (PrimePowerIndexSubgroup n p) *
          rankGenFun R (PrimePowerIndexSubgroup n p)) * Q :=
          (mul_assoc _ _ _).symm
    _ = Q := by rw [charGenFun_mul_rankGenFun, one_mul]

private lemma coe_prod_range_polynomial {R : Type*} [CommRing R] (f : ℕ → Polynomial R) (n : ℕ) :
    ((∏ j ∈ Finset.range n, f j : Polynomial R) : R⟦X⟧) =
      ∏ j ∈ Finset.range n, (f j : R⟦X⟧) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, Finset.prod_range_succ, Polynomial.coe_mul, ih]

/-- **Agreement with the subspace lattice characteristic polynomial**: the characteristic
generating function of `PrimePowerIndexSubgroup n p` equals the characteristic polynomial of
`Submodule (ZMod p) (Fin n → ZMod p)` coerced to `R⟦X⟧`. -/
theorem charGenFun_primePowerIndexSubgroup_eq_charPoly_submodule_zmod (R : Type*) [CommRing R]
    (n p : ℕ) [Fact p.Prime] :
    charGenFun R (PrimePowerIndexSubgroup n p) =
      (charPoly R (Submodule (ZMod p) (Fin n → ZMod p)) : R⟦X⟧) := by
  rw [charGenFun_primePowerIndexSubgroup, charPoly_submodule_zmod, coe_prod_range_polynomial]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.smul_eq_C_mul, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Algebra.smul_def, algebraMap_eq]

/-- Coordinatewise reduction modulo `p` from `Fin n → ℤ` to `Fin n → ZMod p`. -/
def modPHom (n p : ℕ) : (Fin n → ℤ) →+ (Fin n → ZMod p) where
  toFun x i := (x i : ZMod p)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- Definitional evaluation of `modPHom`. -/
@[simp, grind =]
theorem modPHom_apply {n p : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    modPHom n p x i = (x i : ZMod p) := by
  rfl

private lemma modPHom_surjective (n p : ℕ) [NeZero p] : Function.Surjective (modPHom n p) := by
  intro w
  refine ⟨fun i ↦ (w i).val, ?_⟩
  ext i
  simp

private lemma index_ker_of_surjective {G H : Type*} [AddGroup G] [AddGroup H] (f : G →+ H)
    (hf : Function.Surjective f) :
    f.ker.index = Nat.card H := by
  rw [AddSubgroup.index_ker]
  have huniv : (f.range : Set H) = Set.univ := Set.eq_univ_of_forall hf
  change Nat.card (f.range : Set H) = Nat.card H
  rw [huniv, Nat.card_univ]

private def modPKerSubgroup (n p : ℕ) [hp : Fact p.Prime] : PrimePowerIndexSubgroup n p :=
  ⟨(modPHom n p).ker, n, by
    have : NeZero p := ⟨hp.out.ne_zero⟩
    rw [index_ker_of_surjective (modPHom n p) (modPHom_surjective n p),
      Nat.card_pi, Finset.prod_const, Finset.card_fin, Nat.card_zmod]⟩

/-- For `1 ≤ n` and prime `p`, `PrimePowerIndexSubgroup n p` is nontrivial (hence infinite by
`IsUpho.infinite`). -/
instance instNontrivialPrimePowerIndexSubgroup (n p : ℕ) [Fact (1 ≤ n)] [hp : Fact p.Prime] :
    Nontrivial (PrimePowerIndexSubgroup n p) := by
  refine ⟨⟨⊥, modPKerSubgroup n p, fun hEq ↦ ?_⟩⟩
  have hn : 1 ≤ n := Fact.out
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hidx := congrArg (fun H : PrimePowerIndexSubgroup n p ↦ H.toAddSubgroup.index) hEq
  have hker : (modPKerSubgroup n p).toAddSubgroup.index = p ^ n := by
    change (modPHom n p).ker.index = p ^ n
    rw [index_ker_of_surjective (modPHom n p) (modPHom_surjective n p),
      Nat.card_pi, Finset.prod_const, Finset.card_fin, Nat.card_zmod]
  rw [PrimePowerIndexSubgroup.toAddSubgroup_bot, AddSubgroup.index_top, hker] at hidx
  have hn0 : 0 = n := Nat.pow_right_injective hp.out.one_lt (by simpa using hidx)
  omega

private def addSubgroupZModToSubmodule {n p : ℕ} [NeZero p]
    (M : AddSubgroup (Fin n → ZMod p)) :
    Submodule (ZMod p) (Fin n → ZMod p) where
  carrier := M
  add_mem' ha hb := M.add_mem ha hb
  zero_mem' := M.zero_mem
  smul_mem' c x hx := by
    have hval : c • x = c.val • x := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [hval]
    exact M.nsmul_mem hx c.val

private lemma isAtom_primePowerIndexSubgroup_iff {n p : ℕ} [Fact p.Prime]
    {H : PrimePowerIndexSubgroup n p} :
    IsAtom H ↔ H.toAddSubgroup.index = p := by
  have h1 : (H.toAddSubgroup.index = p) ↔ grade ℕ H = 1 := by
    simpa only [pow_one] using PrimePowerIndexSubgroup.index_toAddSubgroup_eq_pow_iff H 1
  rw [h1]
  constructor
  · intro ha
    have hcov := ha.bot_covBy.grade ℕ
    rw [grade_bot, Nat.bot_eq_zero, Nat.covBy_iff_add_one_eq, zero_add] at hcov
    exact hcov.symm
  · intro hgr
    refine ⟨fun hbot ↦ ?_, fun B hBH ↦ ?_⟩
    · subst hbot
      rw [grade_bot, Nat.bot_eq_zero] at hgr
      exact one_ne_zero hgr.symm
    · have hlt : grade ℕ B < 1 := hgr ▸ grade_strictMono hBH
      have hB0 : grade ℕ B = 0 := by omega
      have hmem : B ∈ rankLevel (PrimePowerIndexSubgroup n p) 0 := mem_rankLevel.mpr hB0
      rwa [rankLevel_zero_eq_singleton_bot, Set.mem_singleton_iff] at hmem

private lemma ker_modPHom_le_of_index_eq_prime {n p : ℕ} [hp : Fact p.Prime]
    {A : AddSubgroup (Fin n → ℤ)} (hA : A.index = p) :
    (modPHom n p).ker ≤ A := by
  have hne : A.index ≠ 0 := hA ▸ hp.out.ne_zero
  let _ : Fintype ((Fin n → ℤ) ⧸ A) := AddSubgroup.fintypeOfIndexNeZero hne
  have hcard : Fintype.card ((Fin n → ℤ) ⧸ A) = p := by
    rw [← Nat.card_eq_fintype_card, ← AddSubgroup.index_eq_card, hA]
  intro x hx
  have hdvd : ∀ i : Fin n, (p : ℤ) ∣ x i := fun i ↦ by
    have hi : (x i : ZMod p) = 0 := congrFun hx i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) p).mp hi
  choose y hy using hdvd
  have hx_eq : x = p • y := by
    ext i
    simpa [Pi.smul_apply, nsmul_eq_mul] using hy i
  rw [hx_eq, ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, ← hcard,
    card_nsmul_eq_zero]

private lemma toAddSubgroup_finset_sup {n p : ℕ} [Fact p.Prime] {α : Type*}
    (s : Finset α) (g : α → PrimePowerIndexSubgroup n p) :
    (s.sup g).toAddSubgroup = ⨅ a ∈ s, (g a).toAddSubgroup := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, PrimePowerIndexSubgroup.toAddSubgroup_sup, ih, Finset.iInf_insert]

private def comapSubmodulePrimeSubgroup {n p : ℕ} [hp : Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) :
    PrimePowerIndexSubgroup n p :=
  ⟨W.toAddSubgroup.comap (modPHom n p), by
    have : NeZero p := ⟨hp.out.ne_zero⟩
    rw [W.toAddSubgroup.index_comap_of_surjective (modPHom_surjective n p)]
    have hdvd : W.toAddSubgroup.index ∣ p ^ n := by
      have hcard : Nat.card (Fin n → ZMod p) = p ^ n := by
        rw [Nat.card_pi, Finset.prod_const, Finset.card_fin, Nat.card_zmod]
      rw [← hcard]
      exact W.toAddSubgroup.index_dvd_card
    obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
    exact ⟨c, hc⟩⟩

private lemma index_ker_dual_comp_modPHom {n p : ℕ} [hp : Fact p.Prime]
    {φ : Module.Dual (ZMod p) (Fin n → ZMod p)} (hφ : φ ≠ 0) :
    (φ.toAddMonoidHom.comp (modPHom n p)).ker.index = p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hex : ∃ v : Fin n → ZMod p, φ v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hφ (LinearMap.ext hall)
  obtain ⟨v, hv⟩ := hex
  have hsurj : Function.Surjective (φ.toAddMonoidHom.comp (modPHom n p)) := by
    intro c
    obtain ⟨x, hx⟩ := modPHom_surjective n p ((c * (φ v)⁻¹) • v)
    refine ⟨x, ?_⟩
    simp [hx, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv]
  rw [index_ker_of_surjective _ hsurj, Nat.card_zmod]

private lemma mem_atomJoinSubposet_primePowerIndexSubgroup_iff {n p : ℕ} [hp : Fact p.Prime]
    {H : PrimePowerIndexSubgroup n p} :
    H ∈ atomJoinSubposet (PrimePowerIndexSubgroup n p) ↔
      (modPHom n p).ker ≤ H.toAddSubgroup := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  constructor
  · rintro ⟨S, hS, u, hu, hHu⟩
    have hub : modPKerSubgroup n p ∈ upperBounds (S : Set (PrimePowerIndexSubgroup n p)) := by
      intro a ha
      exact ker_modPHom_le_of_index_eq_prime (isAtom_primePowerIndexSubgroup_iff.mp (hS a ha))
    have hu_le : u ≤ modPKerSubgroup n p := hu.2 hub
    exact (hHu.trans hu_le : (modPKerSubgroup n p).toAddSubgroup ≤ H.toAddSubgroup)
  · intro hker
    classical
    have : Finite (Module.Dual (ZMod p) (Fin n → ZMod p)) := Module.finite_of_finite (ZMod p)
    let _ : Fintype (Module.Dual (ZMod p) (Fin n → ZMod p)) := Fintype.ofFinite _
    let W : Submodule (ZMod p) (Fin n → ZMod p) :=
      addSubgroupZModToSubmodule (H.toAddSubgroup.map (modPHom n p))
    have hHW : H = comapSubmodulePrimeSubgroup W := by
      ext x
      change x ∈ H.toAddSubgroup ↔ x ∈ (H.toAddSubgroup.map (modPHom n p)).comap (modPHom n p)
      rw [AddSubgroup.comap_map_eq, sup_eq_left.mpr hker]
    let Φ : Finset (Module.Dual (ZMod p) (Fin n → ZMod p)) :=
      Finset.univ.filter fun φ ↦ φ ∈ W.dualAnnihilator ∧ φ ≠ 0
    let atomOfDual : {φ // φ ∈ Φ} → PrimePowerIndexSubgroup n p := fun φ ↦
      ⟨(φ.1.toAddMonoidHom.comp (modPHom n p)).ker, 1, by
        rw [pow_one]
        exact index_ker_dual_comp_modPHom (Finset.mem_filter.mp φ.2).2.2⟩
    let S : Finset (PrimePowerIndexSubgroup n p) := Φ.attach.image atomOfDual
    have hSatoms : ∀ a ∈ S, IsAtom a := by
      intro a ha
      obtain ⟨φ, -, rfl⟩ := Finset.mem_image.mp ha
      rw [isAtom_primePowerIndexSubgroup_iff]
      exact index_ker_dual_comp_modPHom (Finset.mem_filter.mp φ.2).2.2
    have hsup_eq : S.sup id = H := by
      rw [hHW]
      ext x
      rw [toAddSubgroup_finset_sup]
      simp only [AddSubgroup.mem_iInf, id_eq]
      change (∀ i ∈ S, x ∈ i.toAddSubgroup) ↔ modPHom n p x ∈ W
      rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W (modPHom n p x)]
      constructor
      · intro hx φ hφW
        by_cases hφ0 : φ = 0
        · subst hφ0; rfl
        · let φ' : ↥Φ := ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ φ, hφW, hφ0⟩⟩
          exact hx (atomOfDual φ') (Finset.mem_image.mpr ⟨φ', Finset.mem_attach _ _, rfl⟩)
      · intro hx a ha
        obtain ⟨φ, -, rfl⟩ := Finset.mem_image.mp ha
        exact hx φ.1 (Finset.mem_filter.mp φ.2).2.1
    exact mem_atomJoinSubposet.mpr ⟨S, hSatoms, S.sup id, Finset.isLUB_sup_id, hsup_eq.symm.le⟩

/-- Order isomorphism between the dual subspace lattice `(Submodule (ZMod p) (Fin n → ZMod p))ᵒᵈ`
and `↥(atomJoinSubposet (PrimePowerIndexSubgroup n p))` via pullback modulo `p`. -/
noncomputable def dualSubmoduleZModOrderIsoAtomJoinPrimeSubgroup (n p : ℕ) [hp : Fact p.Prime] :
    (Submodule (ZMod p) (Fin n → ZMod p))ᵒᵈ ≃o
      ↥(atomJoinSubposet (PrimePowerIndexSubgroup n p)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine
    { toFun := fun W ↦
        ⟨comapSubmodulePrimeSubgroup (OrderDual.ofDual W),
          mem_atomJoinSubposet_primePowerIndexSubgroup_iff.mpr fun x hx ↦ by
            change modPHom n p x ∈ OrderDual.ofDual W
            rw [hx]
            exact (OrderDual.ofDual W).zero_mem⟩
      invFun := fun H ↦
        OrderDual.toDual (addSubgroupZModToSubmodule (H.1.toAddSubgroup.map (modPHom n p)))
      left_inv := fun W ↦ by
        apply OrderDual.ofDual.injective
        ext w
        change w ∈ ((OrderDual.ofDual W).toAddSubgroup.comap (modPHom n p)).map (modPHom n p) ↔
          w ∈ OrderDual.ofDual W
        rw [AddSubgroup.map_comap_eq_self_of_surjective (modPHom_surjective n p)]
        rfl
      right_inv := fun H ↦ by
        have hker : (modPHom n p).ker ≤ H.1.toAddSubgroup :=
          mem_atomJoinSubposet_primePowerIndexSubgroup_iff.mp H.2
        ext x
        change x ∈ (H.1.toAddSubgroup.map (modPHom n p)).comap (modPHom n p) ↔
          x ∈ H.1.toAddSubgroup
        rw [AddSubgroup.comap_map_eq, sup_eq_left.mpr hker]
      map_rel_iff' := fun {W₁ W₂} ↦ by
        change (OrderDual.ofDual W₂).toAddSubgroup.comap (modPHom n p) ≤
            (OrderDual.ofDual W₁).toAddSubgroup.comap (modPHom n p) ↔
          OrderDual.ofDual W₂ ≤ OrderDual.ofDual W₁
        refine ⟨fun h w hw ↦ ?_, fun h x hx ↦ h hx⟩
        obtain ⟨x, rfl⟩ := modPHom_surjective n p w
        exact h hw }

/-- **Extension of the subspace lattice**: the lattice of subspaces
`Submodule (ZMod p) (Fin n → ZMod p)` is order-isomorphic to the atom-join subposet
`↥(atomJoinSubposet (PrimePowerIndexSubgroup n p))` of the upho lattice
`PrimePowerIndexSubgroup n p`. -/
noncomputable def submoduleZModOrderIsoAtomJoinPrimeSubgroup (n p : ℕ) [Fact p.Prime] :
    Submodule (ZMod p) (Fin n → ZMod p) ≃o
      ↥(atomJoinSubposet (PrimePowerIndexSubgroup n p)) :=
  ((Subspace.orderIsoFiniteDimensional (K := ZMod p) (V := Fin n → ZMod p)).trans
    (Submodule.orderIsoMapComap ((Pi.basisFun (ZMod p) (Fin n)).toDualEquiv.symm)).dual).trans
    (dualSubmoduleZModOrderIsoAtomJoinPrimeSubgroup n p)

end CharGenFunAndSubspaceExtension

end Papers.arxiv_2202_12103
