module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Sam
Hopkins, "A note on Möbius functions of upho posets", arXiv:2202.12103,
https://arxiv.org/abs/2202.12103 (Electron. J. Combin., 2022, https://doi.org/10.37236/11084).
Original paper copyright (c) 2022 Sam Hopkins, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Order.Atoms
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2202_12103.Defs

import PaperLib.Combinatorics.Enumerative.CrossCut
import PaperLib.Order.MobiusInversion.Inversion
import Papers.arxiv_2202_12103.MainTheorem
import Papers.arxiv_2202_12103.Product
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Upho Meet-Semilattices, Atom-Join Subposets, and Meet Generating Functions

This module formalizes the meet-semilattice and lattice theory in Sam Hopkins, *A note on Möbius
functions of upho posets* (`arXiv:2202.12103`), isolated inside
`namespace Papers.arxiv_2202_12103` and proved under standard Lean axioms:

- **Atom-join subposet**: `atomJoinSubposet P`, the finite order-convex
  lower subposet of elements bounded above by joins of finite sets of atoms; inherited lattice,
  meet-semilattice, bounded-bottom, and `GradeMinOrder ℕ` instances; Möbius vanishing
  `mu_eq_zero_of_notMem_atomJoinSubposet` outside `atomJoinSubposet P` via Rota's cross-cut
  vanishing criterion (`IncidenceAlgebra.mu_bot_top_eq_zero_of_sup_atomFinset_lt_top`);
  polynomiality `charGenFun_eq_charPoly_atomJoinSubposet` and `rankGenFun` inversion against
  `charPoly R ↥(atomJoinSubposet P)`.
- **Meet generating function**: finite `m`-ary meet `finInf`, generating
  function `meetBotGenFun R P m hm` of tuples `(p₁, ..., p_m) ∈ P^m` with `p₁ ⊓ ⋯ ⊓ p_m = ⊥`,
  and the identity `meetBotGenFun R P m hm = (rankGenFun R P) ^ m * (rankGenFun R P)(x^m)⁻¹`
  proved by coefficient-wise truncated Möbius inversion.
- **Extension positivity criterion**: nonnegativity of the coefficients of
  `PowerSeries.invOfUnit (charPoly ℤ P' : ℤ⟦X⟧) 1` and
  `(PowerSeries.invOfUnit (charPoly ℤ P' : ℤ⟦X⟧) 1) ^ m * subst (X ^ m) (charPoly ℤ P' : ℤ⟦X⟧)`
  whenever a finite graded poset `P'` embeds as `atomJoinSubposet P` in an upho meet-semilattice
  (or lattice) `P`.

## Main declarations

- `Papers.arxiv_2202_12103.atomJoinSubposet`,
  `Papers.arxiv_2202_12103.finite_atomJoinSubposet`,
  `Papers.arxiv_2202_12103.mu_eq_zero_of_notMem_atomJoinSubposet`,
  `Papers.arxiv_2202_12103.charGenFun_eq_charPoly_atomJoinSubposet`,
  `Papers.arxiv_2202_12103.rankGenFun_mul_charPoly_atomJoinSubposet_eq_one`,
  `Papers.arxiv_2202_12103.rankGenFun_eq_invOfUnit_charPoly_atomJoinSubposet`,
  `Papers.arxiv_2202_12103.rankGenFun_eq_inv_charPoly_atomJoinSubposet`.
- `Papers.arxiv_2202_12103.finInf`, `Papers.arxiv_2202_12103.meetBotFinset`,
  `Papers.arxiv_2202_12103.meetBotGenFun`,
  `Papers.arxiv_2202_12103.meetBotGenFun_eq_pow_mul_subst_charGenFun`,
  `Papers.arxiv_2202_12103.meetBotGenFun_mul_subst_rankGenFun`,
  `Papers.arxiv_2202_12103.meetBotGenFun_eq_pow_mul_invOfUnit_subst`,
  `Papers.arxiv_2202_12103.meetBotGenFun_eq_pow_mul_inv_subst`.
- `Papers.arxiv_2202_12103.nonneg_coeff_invOfUnit_charPoly_of_upho_extension`,
  `Papers.arxiv_2202_12103.nonneg_coeff_pow_mul_subst_charPoly_of_upho_meet_extension`.

## Source correspondence

- `upho_moebius.tex`:
  - Remark 2 (, ll. 132–134): `atomJoinSubposet`,
    `finite_atomJoinSubposet`, `mu_eq_zero_of_notMem_atomJoinSubposet`,
    `charGenFun_eq_charPoly_atomJoinSubposet`, `rankGenFun_mul_charPoly_atomJoinSubposet_eq_one`,
    `rankGenFun_eq_invOfUnit_charPoly_atomJoinSubposet`,
    `rankGenFun_eq_inv_charPoly_atomJoinSubposet`.
  - Corollary 1 (, ll. 154–173): `finInf`, `meetBotFinset`, `meetBotGenFun`,
    `meetBotGenFun_eq_pow_mul_subst_charGenFun`, `meetBotGenFun_mul_subst_rankGenFun`,
    `meetBotGenFun_eq_pow_mul_invOfUnit_subst`, `meetBotGenFun_eq_pow_mul_inv_subst`.
  - Extension positivity remark (l. 175):
    `nonneg_coeff_invOfUnit_charPoly_of_upho_extension`,
    `nonneg_coeff_pow_mul_subst_charPoly_of_upho_meet_extension`.

## Formalization Notes

None.
-/

public section

open Finset PowerSeries

namespace Papers.arxiv_2202_12103

/-! ### 1. The atom-join subposet and its inherited structure -/

section AtomJoinSubposet

/-- The subposet of `P` consisting of elements bounded above by a least upper bound of a finite
set of atoms of `P`. -/
@[expose]
def atomJoinSubposet (P : Type*) [PartialOrder P] [OrderBot P] : Set P :=
  {p : P | ∃ S : Finset P, (∀ a ∈ S, IsAtom a) ∧ ∃ u : P, IsLUB (S : Set P) u ∧ p ≤ u}

/-- Definitional unfolding of `atomJoinSubposet`. -/
theorem atomJoinSubposet_def (P : Type*) [PartialOrder P] [OrderBot P] :
    atomJoinSubposet P =
      {p : P | ∃ S : Finset P, (∀ a ∈ S, IsAtom a) ∧ ∃ u : P, IsLUB (S : Set P) u ∧ p ≤ u} :=
  rfl

/-- Membership characterization for `atomJoinSubposet`. -/
@[simp, grind =]
theorem mem_atomJoinSubposet {P : Type*} [PartialOrder P] [OrderBot P] {p : P} :
    p ∈ atomJoinSubposet P ↔
      ∃ S : Finset P, (∀ a ∈ S, IsAtom a) ∧ ∃ u : P, IsLUB (S : Set P) u ∧ p ≤ u :=
  Iff.rfl

/-- `atomJoinSubposet P` is a lower set in `P`. -/
theorem isLowerSet_atomJoinSubposet {P : Type*} [PartialOrder P] [OrderBot P] :
    IsLowerSet (atomJoinSubposet P) := by
  rintro p q hqp ⟨S, hS, u, hu, hpu⟩
  exact ⟨S, hS, u, hu, hqp.trans hpu⟩

/-- The minimum element `⊥` belongs to `atomJoinSubposet P`, witnessed by the empty set of
atoms. -/
theorem bot_mem_atomJoinSubposet {P : Type*} [PartialOrder P] [OrderBot P] :
    (⊥ : P) ∈ atomJoinSubposet P := by
  refine ⟨∅, fun a ha ↦ absurd ha (Finset.notMem_empty a), ⊥, ?_, le_rfl⟩
  simp [isLUB_empty_iff]

/-- `atomJoinSubposet P` is order-convex (`OrdConnected`) in `P`. -/
theorem ordConnected_atomJoinSubposet {P : Type*} [PartialOrder P] [OrderBot P] :
    (atomJoinSubposet P).OrdConnected :=
  isLowerSet_atomJoinSubposet.ordConnected

private lemma grade_eq_one_of_isAtom {P : Type*} [PartialOrder P] [OrderBot P]
    [GradeMinOrder ℕ P] {a : P} (ha : IsAtom a) : grade ℕ a = 1 := by
  have hcov : grade ℕ (⊥ : P) ⋖ grade ℕ a := ha.bot_covBy.grade ℕ
  rw [grade_bot, Nat.bot_eq_zero, Nat.covBy_iff_add_one_eq] at hcov
  exact hcov.symm

/-- In a finite-type `ℕ`-graded partial order with minimum `⊥` and `GradeMinOrder`,
`atomJoinSubposet P` is finite. -/
theorem finite_atomJoinSubposet {P : Type*} [PartialOrder P] [OrderBot P]
    [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] :
    (atomJoinSubposet P).Finite := by
  classical
  let A : Finset P := rankLevelFinset P 1
  let U : Finset P :=
    (A.powerset.filter fun (S : Finset P) ↦ ∃ u : P, IsLUB (S : Set P) u).image
      fun (S : Finset P) ↦ if h : ∃ u : P, IsLUB (S : Set P) u then h.choose else ⊥
  have hsub : atomJoinSubposet P ⊆ ⋃ u ∈ U, Set.Iic u := by
    intro p hp
    obtain ⟨S, hS, u, hu, hpu⟩ := mem_atomJoinSubposet.mp hp
    have hSA : S ⊆ A := by
      intro a ha
      rw [mem_rankLevelFinset]
      exact grade_eq_one_of_isAtom (hS a ha)
    have hSmem : S ∈ A.powerset.filter fun (T : Finset P) ↦ ∃ v : P, IsLUB (T : Set P) v :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSA, ⟨u, hu⟩⟩
    have hu_mem : u ∈ U := by
      rw [Finset.mem_image]
      refine ⟨S, hSmem, ?_⟩
      split_ifs with hex
      · exact hex.choose_spec.unique hu
      · exact (hex ⟨u, hu⟩).elim
    exact Set.mem_biUnion hu_mem hpu
  exact (U.finite_toSet.biUnion fun u _ ↦ finite_Iic_of_isFiniteTypeGraded u).subset hsub

/-- Inherited `OrderBot` structure on `↥(atomJoinSubposet P)`. -/
scoped instance instOrderBotAtomJoinSubposet {P : Type*} [PartialOrder P] [OrderBot P] :
    OrderBot ↥(atomJoinSubposet P) where
  bot := ⟨⊥, bot_mem_atomJoinSubposet⟩
  bot_le x := bot_le (a := x.1)

/-- Coercion of `⊥` from `↥(atomJoinSubposet P)` to `P`. -/
@[simp, norm_cast]
theorem coe_bot_atomJoinSubposet {P : Type*} [PartialOrder P] [OrderBot P] :
    ((⊥ : ↥(atomJoinSubposet P)) : P) = ⊥ :=
  rfl

/-- Inherited `SemilatticeInf` structure on `↥(atomJoinSubposet P)` when `P` is a meet
semilattice. -/
scoped instance instSemilatticeInfAtomJoinSubposet {P : Type*} [SemilatticeInf P] [OrderBot P] :
    SemilatticeInf ↥(atomJoinSubposet P) where
  inf x y := ⟨x.1 ⊓ y.1, isLowerSet_atomJoinSubposet inf_le_left x.2⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ hxz hyz := le_inf hxz hyz

/-- Coercion of `⊓` from `↥(atomJoinSubposet P)` to `P`. -/
@[simp, norm_cast]
theorem coe_inf_atomJoinSubposet {P : Type*} [SemilatticeInf P] [OrderBot P]
    (x y : ↥(atomJoinSubposet P)) :
    ((x ⊓ y : ↥(atomJoinSubposet P)) : P) = (x : P) ⊓ (y : P) :=
  rfl

/-- Inherited `Lattice` structure on `↥(atomJoinSubposet P)` when `P` is a lattice. -/
scoped instance instLatticeAtomJoinSubposet {P : Type*} [Lattice P] [OrderBot P] :
    Lattice ↥(atomJoinSubposet P) :=
  { instSemilatticeInfAtomJoinSubposet with
    sup := fun x y ↦ ⟨x.1 ⊔ y.1, by
      classical
      obtain ⟨S₁, hS₁, u₁, hu₁, hxu₁⟩ := mem_atomJoinSubposet.mp x.2
      obtain ⟨S₂, hS₂, u₂, hu₂, hyu₂⟩ := mem_atomJoinSubposet.mp y.2
      refine ⟨S₁ ∪ S₂, fun a ha ↦ ?_, u₁ ⊔ u₂, ?_, sup_le_sup hxu₁ hyu₂⟩
      · rcases Finset.mem_union.mp ha with ha₁ | ha₂
        · exact hS₁ a ha₁
        · exact hS₂ a ha₂
      · rw [Finset.coe_union]
        exact hu₁.union hu₂⟩
    le_sup_left := fun _ _ ↦ le_sup_left
    le_sup_right := fun _ _ ↦ le_sup_right
    sup_le := fun _ _ _ hxz hyz ↦ sup_le hxz hyz }

/-- Coercion of `⊔` from `↥(atomJoinSubposet P)` to `P`. -/
@[simp, norm_cast]
theorem coe_sup_atomJoinSubposet {P : Type*} [Lattice P] [OrderBot P]
    (x y : ↥(atomJoinSubposet P)) :
    ((x ⊔ y : ↥(atomJoinSubposet P)) : P) = (x : P) ⊔ (y : P) :=
  rfl

/-- Inherited `GradeOrder ℕ` structure on `↥(atomJoinSubposet P)`. -/
scoped instance instGradeOrderAtomJoinSubposet {P : Type*} [PartialOrder P] [OrderBot P]
    [GradeOrder ℕ P] :
    GradeOrder ℕ ↥(atomJoinSubposet P) where
  grade x := grade ℕ (x : P)
  grade_strictMono _ _ h := grade_strictMono h
  covBy_grade x y h := by
    have hcov : (x : P) ⋖ (y : P) := by
      refine ⟨h.lt, fun c hxc hcy ↦ ?_⟩
      exact h.2 (c := ⟨c, isLowerSet_atomJoinSubposet hcy.le y.2⟩) hxc hcy
    exact hcov.grade ℕ

/-- The inherited `ℕ`-grade on `↥(atomJoinSubposet P)` agrees with the ambient grade in `P`. -/
@[simp, grind =]
theorem grade_atomJoinSubposet {P : Type*} [PartialOrder P] [OrderBot P] [GradeOrder ℕ P]
    (x : ↥(atomJoinSubposet P)) :
    grade ℕ x = grade ℕ (x : P) :=
  rfl

/-- Inherited `GradeMinOrder ℕ` structure on `↥(atomJoinSubposet P)`. -/
scoped instance instGradeMinOrderAtomJoinSubposet {P : Type*} [PartialOrder P] [OrderBot P]
    [GradeMinOrder ℕ P] :
    GradeMinOrder ℕ ↥(atomJoinSubposet P) :=
  { instGradeOrderAtomJoinSubposet with
    isMin_grade := fun x hx ↦ by
      have hxbot : (x : P) = ⊥ :=
        le_antisymm (Subtype.coe_le_coe.mpr (hx (bot_le : (⊥ : ↥(atomJoinSubposet P)) ≤ x)))
          bot_le
      change IsMin (grade ℕ (x : P))
      rw [hxbot, grade_bot]
      exact isMin_bot }

/-- Noncomputable `Fintype` instance on `↥(atomJoinSubposet P)` for finite-type `ℕ`-graded
partial orders with `GradeMinOrder`. -/
noncomputable scoped instance instFintypeAtomJoinSubposet {P : Type*} [PartialOrder P]
    [OrderBot P] [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] :
    Fintype ↥(atomJoinSubposet P) :=
  finite_atomJoinSubposet.fintype

/-- Noncomputable `LocallyFiniteOrder` instance on `↥(atomJoinSubposet P)` inherited from `P`. -/
noncomputable scoped instance instLocallyFiniteOrderAtomJoinSubposet {P : Type*} [PartialOrder P]
    [OrderBot P] [LocallyFiniteOrder P] :
    LocallyFiniteOrder ↥(atomJoinSubposet P) :=
  let _ : DecidablePred (· ∈ atomJoinSubposet P) := Classical.decPred _
  inferInstance

/-- `↥(atomJoinSubposet P)` is finite-type `ℕ`-graded. -/
scoped instance instIsFiniteTypeGradedAtomJoinSubposet {P : Type*} [PartialOrder P]
    [OrderBot P] [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] :
    IsFiniteTypeGraded ↥(atomJoinSubposet P) :=
  instIsFiniteTypeGradedOfFinite

end AtomJoinSubposet

/-! ### 2. Crosscut vanishing and polynomiality of the characteristic generating function -/

section RemarkLattice

private lemma mu_eq_of_locallyFiniteOrder {R α : Type*} [Ring R] [PartialOrder α]
    [DecidableEq α] (inst₁ inst₂ : LocallyFiniteOrder α) (a b : α) :
    @IncidenceAlgebra.mu R α _ _ _ inst₁ _ a b =
      @IncidenceAlgebra.mu R α _ _ _ inst₂ _ a b := by
  induction hn : (@Finset.Icc α _ inst₁ a b).card using Nat.strong_induction_on
      generalizing b with
  | ind n ih =>
    by_cases hab : a = b
    · subst hab
      rw [@IncidenceAlgebra.mu_self R α _ _ _ inst₁ _ a,
        @IncidenceAlgebra.mu_self R α _ _ _ inst₂ _ a]
    · rw [@IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne R α _ _ _ inst₁ _ a b hab,
        @IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne R α _ _ _ inst₂ _ a b hab]
      congr 1
      have hIco : @Finset.Ico α _ inst₁ a b = @Finset.Ico α _ inst₂ a b := by
        ext x
        simp only [Finset.mem_Ico]
      rw [← hIco]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hlt : (@Finset.Icc α _ inst₁ a x).card < n := by
        rw [← hn]
        let _ := inst₁
        have hx' := Finset.mem_Ico.mp hx
        exact Finset.card_lt_card
          (Finset.Icc_ssubset_Icc_right (hx'.1.trans hx'.2.le) le_rfl hx'.2)
      exact ih _ hlt x rfl

/-- **Möbius vanishing outside `atomJoinSubposet P`**: in a locally finite meet-semilattice `P`
with minimum `⊥`, every `p ∉ atomJoinSubposet P` satisfies `IncidenceAlgebra.mu R ⊥ p = 0`. -/
theorem mu_eq_zero_of_notMem_atomJoinSubposet (R : Type*) [Ring R]
    {P : Type*} [SemilatticeInf P] [OrderBot P] [LocallyFiniteOrder P] [DecidableEq P]
    {p : P} (hp : p ∉ atomJoinSubposet P) :
    IncidenceAlgebra.mu R (⊥ : P) p = 0 := by
  classical
  let _ : OrderBot (Set.Icc (⊥ : P) p) :=
    { bot := ⟨⊥, le_rfl, bot_le⟩
      bot_le := fun x ↦ x.2.1 }
  let _ : OrderTop (Set.Icc (⊥ : P) p) :=
    { top := ⟨p, bot_le, le_rfl⟩
      le_top := fun x ↦ x.2.2 }
  let _ : BoundedOrder (Set.Icc (⊥ : P) p) := { }
  let supSet (a b : Set.Icc (⊥ : P) p) : Finset P :=
    (Finset.Icc (⊥ : P) p).filter fun z ↦ a.1 ≤ z ∧ b.1 ≤ z
  have hsupSet_ne (a b : Set.Icc (⊥ : P) p) : (supSet a b).Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨bot_le, le_rfl⟩, a.2.2, b.2.2⟩⟩
  let _ : Lattice (Set.Icc (⊥ : P) p) :=
    { inf := fun a b ↦ ⟨a.1 ⊓ b.1, bot_le, inf_le_left.trans a.2.2⟩
      inf_le_left := fun _ _ ↦ inf_le_left
      inf_le_right := fun _ _ ↦ inf_le_right
      le_inf := fun _ _ _ hca hcb ↦ le_inf hca hcb
      sup := fun a b ↦
        ⟨(supSet a b).inf' (hsupSet_ne a b) id,
          bot_le,
          Finset.inf'_le id (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨bot_le, le_rfl⟩, a.2.2, b.2.2⟩)⟩
      le_sup_left := fun a b ↦ Finset.le_inf' (hsupSet_ne a b) id fun z hz ↦
        (Finset.mem_filter.mp hz).2.1
      le_sup_right := fun a b ↦ Finset.le_inf' (hsupSet_ne a b) id fun z hz ↦
        (Finset.mem_filter.mp hz).2.2
      sup_le := fun a b c hac hbc ↦ Finset.inf'_le id (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr c.2, hac, hbc⟩) }
  have hlt_top : (atomFinset (Set.Icc (⊥ : P) p)).sup id < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun hsup ↦ hp ?_
    let S : Finset P := (atomFinset (Set.Icc (⊥ : P) p)).image Subtype.val
    refine mem_atomJoinSubposet.mpr ⟨S, fun a ha ↦ ?_, p, ⟨?_, fun q hq ↦ ?_⟩, le_rfl⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      have hxa : IsAtom x := mem_atomFinset.mp hx
      refine ⟨fun hbot ↦ hxa.ne_bot (Subtype.ext hbot), fun b hbx ↦ ?_⟩
      have hb_mem : b ∈ Set.Icc (⊥ : P) p := ⟨bot_le, hbx.le.trans x.2.2⟩
      exact congrArg Subtype.val (hxa.2 ⟨b, hb_mem⟩ hbx)
    · intro a ha
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      exact x.2.2
    · let r : Set.Icc (⊥ : P) p := ⟨p ⊓ q, bot_le, inf_le_left⟩
      have hle_r : (atomFinset (Set.Icc (⊥ : P) p)).sup id ≤ r := by
        refine Finset.sup_le fun x hx ↦ ?_
        have hxS : x.1 ∈ S := Finset.mem_image.mpr ⟨x, hx, rfl⟩
        exact le_inf x.2.2 (hq hxS)
      rw [hsup] at hle_r
      have hpq : p ≤ p ⊓ q := hle_r
      exact hpq.trans inf_le_right
  have hzero : IncidenceAlgebra.mu R (⊥ : Set.Icc (⊥ : P) p) ⊤ = 0 :=
    IncidenceAlgebra.mu_bot_top_eq_zero_of_sup_atomFinset_lt_top hlt_top
  rw [IncidenceAlgebra.mu_subtype_Icc] at hzero
  exact hzero

/-- **Polynomiality of $\chi_P(x)$ on meet-semilattices**: for a locally finite, finite-type
`ℕ`-graded meet-semilattice `P` with minimum `⊥` and `GradeMinOrder`, the characteristic
generating function `charGenFun R P` equals the characteristic polynomial of the finite subposet
`atomJoinSubposet P`. -/
theorem charGenFun_eq_charPoly_atomJoinSubposet (R : Type*) [Ring R]
    {P : Type*} [SemilatticeInf P] [OrderBot P] [LocallyFiniteOrder P]
    [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] :
    charGenFun R P = (charPoly R ↥(atomJoinSubposet P) : R⟦X⟧) := by
  classical
  ext i
  rw [Polynomial.coeff_coe, coeff_charPoly, coeff_charGenFun]
  have hfilter :
      ∑ p ∈ rankLevelFinset P i, IncidenceAlgebra.mu R (⊥ : P) p =
        ∑ p ∈ (rankLevelFinset P i).filter (· ∈ atomJoinSubposet P),
          IncidenceAlgebra.mu R (⊥ : P) p := by
    rw [← Finset.sum_filter_add_sum_filter_not (rankLevelFinset P i) (· ∈ atomJoinSubposet P)]
    have hzero :
        ∑ p ∈ (rankLevelFinset P i).filter (· ∉ atomJoinSubposet P),
            IncidenceAlgebra.mu R (⊥ : P) p = 0 :=
      Finset.sum_eq_zero fun p hp ↦
        mu_eq_zero_of_notMem_atomJoinSubposet R (Finset.mem_filter.mp hp).2
    rw [hzero, add_zero]
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun x _ ↦ (x : P)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_rankLevelFinset, grade_atomJoinSubposet] at hx
    exact Finset.mem_filter.mpr ⟨mem_rankLevelFinset.mpr hx, x.2⟩
  · intro x₁ _ x₂ _ hEq
    exact Subtype.ext hEq
  · intro p hp
    obtain ⟨hp_gr, hp_mem⟩ := Finset.mem_filter.mp hp
    refine ⟨⟨p, hp_mem⟩, ?_, rfl⟩
    rw [mem_rankLevelFinset, grade_atomJoinSubposet]
    exact mem_rankLevelFinset.mp hp_gr
  · intro x _
    have hloc :
        @IncidenceAlgebra.mu R ↥(atomJoinSubposet P) _ _ _
            instLocallyFiniteOrderAtomJoinSubposet _ (⊥ : ↥(atomJoinSubposet P)) x =
          @IncidenceAlgebra.mu R ↥(atomJoinSubposet P) _ _ _
            (Subtype.instLocallyFiniteOrder (· ∈ atomJoinSubposet P)) _
            (⊥ : ↥(atomJoinSubposet P)) x :=
      mu_eq_of_locallyFiniteOrder _ _ _ _
    rw [hloc, IncidenceAlgebra.mu_subtype_of_ordConnected (𝕜 := R)
      (ordConnected_atomJoinSubposet (P := P)) (⊥ : ↥(atomJoinSubposet P)) x,
      coe_bot_atomJoinSubposet]

/-- Product identity for an upho meet-semilattice `P`:
$F_P(x) \cdot \chi_{P'}(x) = 1$ where $P' = \mathrm{atomJoinSubposet}(P)$. -/
theorem rankGenFun_mul_charPoly_atomJoinSubposet_eq_one (R : Type*) [Ring R]
    {P : Type*} [SemilatticeInf P] [OrderBot P] [LocallyFiniteOrder P]
    [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] [IsUpho P] :
    rankGenFun R P * (charPoly R ↥(atomJoinSubposet P) : R⟦X⟧) = 1 := by
  rw [← charGenFun_eq_charPoly_atomJoinSubposet]
  exact rankGenFun_mul_charGenFun R

/-- Reversed product identity for an upho meet-semilattice `P`:
$\chi_{P'}(x) \cdot F_P(x) = 1$ where $P' = \mathrm{atomJoinSubposet}(P)$. -/
theorem charPoly_atomJoinSubposet_mul_rankGenFun_eq_one (R : Type*) [Ring R]
    {P : Type*} [SemilatticeInf P] [OrderBot P] [LocallyFiniteOrder P]
    [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] [IsUpho P] :
    (charPoly R ↥(atomJoinSubposet P) : R⟦X⟧) * rankGenFun R P = 1 := by
  rw [← charGenFun_eq_charPoly_atomJoinSubposet]
  exact charGenFun_mul_rankGenFun R

/-- **Rationality of $F_P(x)$ (`invOfUnit` form over any ring)**: for a locally finite,
finite-type `ℕ`-graded upho meet-semilattice `P`, the rank generating function `rankGenFun R P` is
the formal power-series inverse (`PowerSeries.invOfUnit`) of the characteristic polynomial
`charPoly R ↥(atomJoinSubposet P)`. -/
theorem rankGenFun_eq_invOfUnit_charPoly_atomJoinSubposet (R : Type*) [Ring R]
    {P : Type*} [SemilatticeInf P] [OrderBot P] [LocallyFiniteOrder P]
    [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] [IsUpho P] :
    rankGenFun R P = PowerSeries.invOfUnit (charPoly R ↥(atomJoinSubposet P) : R⟦X⟧) 1 := by
  have hconst : PowerSeries.constantCoeff (charPoly R ↥(atomJoinSubposet P) : R⟦X⟧) = 1 := by
    rw [charGenFun_eq_charPoly_atomJoinSubposet (R := R) (P := P) |>.symm]
    exact constantCoeff_charGenFun_eq_one
  let u : (R⟦X⟧)ˣ :=
    ⟨(charPoly R ↥(atomJoinSubposet P) : R⟦X⟧),
     PowerSeries.invOfUnit (charPoly R ↥(atomJoinSubposet P) : R⟦X⟧) 1,
     PowerSeries.mul_invOfUnit _ 1 hconst,
     PowerSeries.invOfUnit_mul _ 1 hconst⟩
  exact (Units.inv_eq_of_mul_eq_one_left (u := u)
    (rankGenFun_mul_charPoly_atomJoinSubposet_eq_one R)).symm

/-- **Rationality of $F_P(x)$ (field inverse form)**: over any field `K`,
`rankGenFun K P = (charPoly K ↥(atomJoinSubposet P) : K⟦X⟧)⁻¹`. -/
theorem rankGenFun_eq_inv_charPoly_atomJoinSubposet (K : Type*) [Field K]
    {P : Type*} [SemilatticeInf P] [OrderBot P] [LocallyFiniteOrder P]
    [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] [IsUpho P] :
    rankGenFun K P = (charPoly K ↥(atomJoinSubposet P) : K⟦X⟧)⁻¹ := by
  have hconst : PowerSeries.constantCoeff (charPoly K ↥(atomJoinSubposet P) : K⟦X⟧) = 1 := by
    rw [← charGenFun_eq_charPoly_atomJoinSubposet (R := K) (P := P)]
    exact constantCoeff_charGenFun_eq_one
  rw [rankGenFun_eq_invOfUnit_charPoly_atomJoinSubposet, PowerSeries.invOfUnit_eq' _ 1 hconst]

end RemarkLattice

/-! ### 3. Meet-to-bottom generating function -/

section CorollaryMeet

/-- The finite meet `p 0 ⊓ p 1 ⊓ ⋯ ⊓ p (m - 1)` of a nonempty tuple `p : Fin m → P` (`1 ≤ m`) in
a meet-semilattice `P`. -/
@[expose]
def finInf {P : Type*} [SemilatticeInf P] {m : ℕ} (hm : 1 ≤ m) (p : Fin m → P) : P :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) p

/-- Definitional unfolding of `finInf`. -/
theorem finInf_def {P : Type*} [SemilatticeInf P] {m : ℕ} (hm : 1 ≤ m) (p : Fin m → P) :
    finInf hm p =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) p :=
  rfl

/-- `q ≤ finInf hm p` holds if and only if `q ≤ p i` for every index `i : Fin m`. -/
@[simp, grind =]
theorem le_finInf_iff {P : Type*} [SemilatticeInf P] {m : ℕ} (hm : 1 ≤ m) {p : Fin m → P}
    {q : P} :
    q ≤ finInf hm p ↔ ∀ i : Fin m, q ≤ p i := by
  rw [finInf_def, Finset.le_inf'_iff]
  simp

/-- Each component `p i` lies above `finInf hm p`. -/
theorem finInf_le {P : Type*} [SemilatticeInf P] {m : ℕ} (hm : 1 ≤ m) (p : Fin m → P)
    (i : Fin m) :
    finInf hm p ≤ p i :=
  Finset.inf'_le p (Finset.mem_univ i)

/-- The finite set of `m`-tuples `p : Fin m → P` whose meet is `⊥` and whose total grade is
`k`. -/
@[expose]
noncomputable def meetBotFinset (P : Type*) [SemilatticeInf P] [OrderBot P] [GradeOrder ℕ P]
    [IsFiniteTypeGraded P] (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : Finset (Fin m → P) := by
  classical
  exact (Fintype.piFinset fun _ : Fin m ↦
      (Finset.Iic k).biUnion (rankLevelFinset P)).filter
    fun p ↦ finInf hm p = ⊥ ∧ ∑ i : Fin m, grade ℕ (p i) = k

/-- Definitional unfolding of `meetBotFinset`. -/
theorem meetBotFinset_def (P : Type*) [SemilatticeInf P] [OrderBot P] [GradeOrder ℕ P]
    [IsFiniteTypeGraded P] (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    meetBotFinset P m hm k = by
      classical
      exact (Fintype.piFinset fun _ : Fin m ↦
          (Finset.Iic k).biUnion (rankLevelFinset P)).filter
        fun p ↦ finInf hm p = ⊥ ∧ ∑ i : Fin m, grade ℕ (p i) = k :=
  rfl

/-- Membership characterization for `meetBotFinset`. -/
@[simp, grind =]
theorem mem_meetBotFinset {P : Type*} [SemilatticeInf P] [OrderBot P] [GradeOrder ℕ P]
    [IsFiniteTypeGraded P] {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {p : Fin m → P} :
    p ∈ meetBotFinset P m hm k ↔ finInf hm p = ⊥ ∧ ∑ i : Fin m, grade ℕ (p i) = k := by
  classical
  rw [meetBotFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨_, hinf, hsum⟩
    exact ⟨hinf, hsum⟩
  · rintro ⟨hinf, hsum⟩
    refine ⟨fun i ↦ Finset.mem_biUnion.mpr ⟨grade ℕ (p i), Finset.mem_Iic.mpr ?_,
      mem_rankLevelFinset.mpr rfl⟩, hinf, hsum⟩
    rw [← hsum]
    exact Finset.single_le_sum (f := fun j : Fin m ↦ grade ℕ (p j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The generating function
$\sum_{(p_1,\ldots,p_m)\in P^m,\; p_1 \wedge \cdots \wedge p_m = \hat{0}}
  x^{\rho(p_1)+\cdots+\rho(p_m)} \in R\llbracket X \rrbracket$. -/
@[expose]
noncomputable def meetBotGenFun (R P : Type*) [Semiring R] [SemilatticeInf P] [OrderBot P]
    [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] (m : ℕ) (hm : 1 ≤ m) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ ((meetBotFinset P m hm k).card : R)

/-- Definitional unfolding of `meetBotGenFun`. -/
theorem meetBotGenFun_def (R P : Type*) [Semiring R] [SemilatticeInf P] [OrderBot P]
    [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] (m : ℕ) (hm : 1 ≤ m) :
    meetBotGenFun R P m hm = PowerSeries.mk fun k ↦ ((meetBotFinset P m hm k).card : R) :=
  rfl

/-- Coefficient evaluation for `meetBotGenFun`. -/
@[simp, grind =]
theorem coeff_meetBotGenFun (R P : Type*) [Semiring R] [SemilatticeInf P] [OrderBot P]
    [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    PowerSeries.coeff k (meetBotGenFun R P m hm) = ((meetBotFinset P m hm k).card : R) := by
  rw [meetBotGenFun_def, PowerSeries.coeff_mk]

/-- **Meet-to-bottom generating function identity (characteristic form)**: for any finite-type
`ℕ`-graded upho meet-semilattice `P` and `m ≥ 1`,
`meetBotGenFun R P m hm = (rankGenFun R P) ^ m * subst (X ^ m) (charGenFun R P)`. -/
theorem meetBotGenFun_eq_pow_mul_subst_charGenFun (R P : Type*) [CommRing R] [SemilatticeInf P]
    [OrderBot P] [LocallyFiniteOrder P] [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] [IsUpho P]
    (m : ℕ) (hm : 1 ≤ m) :
    meetBotGenFun R P m hm =
      (rankGenFun R P) ^ m * PowerSeries.subst (PowerSeries.X ^ m) (charGenFun R P) := by
  classical
  have hm_ne : m ≠ 0 := by omega
  ext k
  rw [coeff_meetBotGenFun]
  let B : Finset P := (Finset.Iic k).biUnion (rankLevelFinset P)
  have hm_inv :
      ((meetBotFinset P m hm k).card : R) =
        ∑ q ∈ B, IncidenceAlgebra.mu R (⊥ : P) q *
          (((rankLevelFinset (Fin m → P) k).filter fun p ↦ q ≤ finInf hm p).card : R) := by
    have hcard_eq :
        (meetBotFinset P m hm k).card =
          ((rankLevelFinset (Fin m → P) k).filter fun p ↦ finInf hm p = ⊥).card := by
      congr 1
      ext p
      rw [mem_meetBotFinset, Finset.mem_filter, mem_rankLevelFinset, grade_pi, and_comm]
    rw [hcard_eq, Finset.card_filter, Nat.cast_sum]
    simp_rw [Finset.card_filter, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero,
      Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_sum : ∑ i : Fin m, grade ℕ (p i) = k := by
      rw [mem_rankLevelFinset, grade_pi] at hp
      exact hp
    have hfinInf_le_k : grade ℕ (finInf hm p) ≤ k := by
      have i0 : Fin m := ⟨0, hm⟩
      have hle : grade ℕ (finInf hm p) ≤ grade ℕ (p i0) := grade_mono (finInf_le hm p i0)
      have hle2 : grade ℕ (p i0) ≤ k := by
        rw [← hp_sum]
        exact Finset.single_le_sum (f := fun j : Fin m ↦ grade ℕ (p j))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0)
      exact hle.trans hle2
    have hIcc : B.filter (· ≤ finInf hm p) = Finset.Icc (⊥ : P) (finInf hm p) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Iic, mem_rankLevelFinset,
        Finset.mem_Icc, bot_le, true_and, B]
      refine ⟨fun ⟨_, hqp⟩ ↦ hqp, fun hqp ↦ ⟨⟨grade ℕ q, ?_, rfl⟩, hqp⟩⟩
      exact (grade_mono hqp).trans hfinInf_le_k
    rw [← Finset.sum_filter, hIcc, IncidenceAlgebra.sum_Icc_mu_right]
    by_cases hbot : finInf hm p = ⊥
    · simp [hbot]
    · simp [hbot, Ne.symm hbot]
  have hupho_count :
      ∀ q : P,
        (((rankLevelFinset (Fin m → P) k).filter fun p ↦ q ≤ finInf hm p).card : R) =
          if m * grade ℕ q ≤ k then
            PowerSeries.coeff (k - m * grade ℕ q) ((rankGenFun R P) ^ m)
          else 0 := by
    intro q
    have hfilter_const :
        (rankLevelFinset (Fin m → P) k).filter (fun p ↦ q ≤ finInf hm p) =
          (rankLevelFinset (Fin m → P) k).filter (fun p ↦ (fun _ : Fin m ↦ q) ≤ p) := by
      ext p
      simp [Pi.le_def, le_finInf_iff]
    rw [hfilter_const]
    have hgr_const : grade ℕ (fun _ : Fin m ↦ q) = m * grade ℕ q := by
      simp [grade_pi, Finset.sum_const, smul_eq_mul]
    split_ifs with hle
    · have hk_eq : k = grade ℕ (fun _ : Fin m ↦ q) + (k - m * grade ℕ q) := by
        rw [hgr_const]
        omega
      conv_lhs => rw [hk_eq]
      rw [IsUpho.card_filter_le_rankLevelFinset_eq (P := Fin m → P)
        (fun _ : Fin m ↦ q) (k - m * grade ℕ q), ← coeff_rankGenFun, rankGenFun_pi]
    · have hemp :
          (rankLevelFinset (Fin m → P) k).filter (fun p ↦ (fun _ : Fin m ↦ q) ≤ p) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨hp_gr, hqp⟩ := Finset.mem_filter.mp hp
        rw [mem_rankLevelFinset] at hp_gr
        have hmono : grade ℕ (fun _ : Fin m ↦ q) ≤ grade ℕ p := grade_mono hqp
        rw [hgr_const, hp_gr] at hmono
        exact hle hmono
      rw [hemp, Finset.card_empty, Nat.cast_zero]
  have hrhs :
      PowerSeries.coeff k
          ((rankGenFun R P) ^ m * PowerSeries.subst (PowerSeries.X ^ m) (charGenFun R P)) =
        ∑ d ∈ (Finset.Iic k).filter (fun d ↦ m * d ≤ k),
          PowerSeries.coeff d (charGenFun R P) *
            PowerSeries.coeff (k - m * d) ((rankGenFun R P) ^ m) := by
    rw [PowerSeries.coeff_mul]
    simp_rw [PowerSeries.coeff_subst_X_pow (R := R) (S := R) hm_ne, Algebra.algebraMap_self_apply]
    have hkill :
        ∑ x ∈ Finset.antidiagonal k,
            PowerSeries.coeff x.1 ((rankGenFun R P) ^ m) *
              (if m ∣ x.2 then PowerSeries.coeff (x.2 / m) (charGenFun R P) else 0) =
          ∑ x ∈ (Finset.antidiagonal k).filter (fun x ↦ m ∣ x.2),
            PowerSeries.coeff x.1 ((rankGenFun R P) ^ m) *
              PowerSeries.coeff (x.2 / m) (charGenFun R P) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    rw [hkill]
    refine Finset.sum_bij (fun x _ ↦ x.2 / m) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx_anti, hx_dvd⟩ := Finset.mem_filter.mp hx
      have hx_sum := Finset.mem_antidiagonal.mp hx_anti
      have hmul_le : m * (x.2 / m) ≤ k := by
        rw [Nat.mul_div_cancel' hx_dvd]
        omega
      have hdiv_le : x.2 / m ≤ k := Nat.le_trans (Nat.le_mul_of_pos_left _ hm) hmul_le
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hdiv_le, hmul_le⟩
    · intro x₁ hx₁ x₂ hx₂ hEq
      obtain ⟨hx₁_anti, hx₁_dvd⟩ := Finset.mem_filter.mp hx₁
      obtain ⟨hx₂_anti, hx₂_dvd⟩ := Finset.mem_filter.mp hx₂
      have hx₁_sum := Finset.mem_antidiagonal.mp hx₁_anti
      have hx₂_sum := Finset.mem_antidiagonal.mp hx₂_anti
      have h2 : x₁.2 = x₂.2 := by
        calc
          x₁.2 = m * (x₁.2 / m) := (Nat.mul_div_cancel' hx₁_dvd).symm
          _ = m * (x₂.2 / m) := by rw [hEq]
          _ = x₂.2 := Nat.mul_div_cancel' hx₂_dvd
      exact Prod.ext (by omega) h2
    · intro d hd
      obtain ⟨_, hd_le⟩ := Finset.mem_filter.mp hd
      refine ⟨(k - m * d, m * d), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, ?_⟩, ?_⟩
      · omega
      · exact dvd_mul_right m d
      · exact Nat.mul_div_cancel_left d hm
    · intro x hx
      obtain ⟨hx_anti, hx_dvd⟩ := Finset.mem_filter.mp hx
      have hx_sum := Finset.mem_antidiagonal.mp hx_anti
      have hfst : x.1 = k - m * (x.2 / m) := by
        rw [Nat.mul_div_cancel' hx_dvd]
        omega
      rw [hfst, mul_comm]
  rw [hm_inv, hrhs]
  simp_rw [hupho_count]
  have hdisj : Set.PairwiseDisjoint (Finset.Iic k : Set ℕ) (rankLevelFinset P) := by
    intro d₁ _ d₂ _ hne
    refine Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ hne ?_
    exact (mem_rankLevelFinset.mp hq₁).symm.trans (mem_rankLevelFinset.mp hq₂)
  rw [Finset.sum_biUnion hdisj]
  have hlevel :
      ∀ d ∈ Finset.Iic k,
        ∑ q ∈ rankLevelFinset P d,
            IncidenceAlgebra.mu R (⊥ : P) q *
              (if m * grade ℕ q ≤ k then
                PowerSeries.coeff (k - m * grade ℕ q) ((rankGenFun R P) ^ m)
              else 0) =
          if m * d ≤ k then
            PowerSeries.coeff d (charGenFun R P) *
              PowerSeries.coeff (k - m * d) ((rankGenFun R P) ^ m)
          else 0 := by
    intro d _
    by_cases hmd : m * d ≤ k
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hmd).elim), coeff_charGenFun, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [mem_rankLevelFinset.mp hq, ite_eq_left_iff.mpr (fun h ↦ (h hmd).elim)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hmd h).elim)]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [mem_rankLevelFinset.mp hq, ite_eq_right_iff.mpr (fun h ↦ (hmd h).elim), mul_zero]
  rw [Finset.sum_congr rfl hlevel, Finset.sum_filter]

/-- **Meet-to-bottom generating function identity (product form)**:
`meetBotGenFun R P m hm * subst (X ^ m) (rankGenFun R P) = (rankGenFun R P) ^ m`. -/
theorem meetBotGenFun_mul_subst_rankGenFun (R P : Type*) [CommRing R] [SemilatticeInf P]
    [OrderBot P] [LocallyFiniteOrder P] [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] [IsUpho P]
    (m : ℕ) (hm : 1 ≤ m) :
    meetBotGenFun R P m hm * PowerSeries.subst (PowerSeries.X ^ m) (rankGenFun R P) =
      (rankGenFun R P) ^ m := by
  have hm_ne : m ≠ 0 := by omega
  have hsubst : PowerSeries.HasSubst (PowerSeries.X ^ m : R⟦X⟧) :=
    PowerSeries.HasSubst.X_pow hm_ne
  rw [meetBotGenFun_eq_pow_mul_subst_charGenFun, mul_assoc, ← PowerSeries.subst_mul hsubst,
    charGenFun_mul_rankGenFun, ← PowerSeries.coe_substAlgHom hsubst, map_one, mul_one]

/-- **Meet-to-bottom generating function identity (`invOfUnit` form over a commutative ring)**:
`meetBotGenFun R P m hm = (rankGenFun R P) ^ m * invOfUnit (subst (X ^ m) (rankGenFun R P)) 1`. -/
theorem meetBotGenFun_eq_pow_mul_invOfUnit_subst (R P : Type*) [CommRing R] [SemilatticeInf P]
    [OrderBot P] [LocallyFiniteOrder P] [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] [IsUpho P]
    (m : ℕ) (hm : 1 ≤ m) :
    meetBotGenFun R P m hm =
      (rankGenFun R P) ^ m *
        PowerSeries.invOfUnit (PowerSeries.subst (PowerSeries.X ^ m) (rankGenFun R P)) 1 := by
  have hm_ne : m ≠ 0 := by omega
  have hconst :
      PowerSeries.constantCoeff
        (PowerSeries.subst (PowerSeries.X ^ m : R⟦X⟧) (rankGenFun R P)) = 1 := by
    rw [PowerSeries.constantCoeff_subst_X_pow (R := R) (S := R) hm_ne,
      Algebra.algebraMap_self_apply, constantCoeff_rankGenFun_eq_one]
  have hmul := congrArg
    (· * PowerSeries.invOfUnit (PowerSeries.subst (PowerSeries.X ^ m) (rankGenFun R P)) 1)
    (meetBotGenFun_mul_subst_rankGenFun R P m hm)
  rw [mul_assoc, PowerSeries.mul_invOfUnit _ 1 hconst, mul_one] at hmul
  exact hmul

/-- **Meet-to-bottom generating function identity (field inverse form)**: over any field `K`,
`meetBotGenFun K P m hm = (rankGenFun K P) ^ m * (subst (X ^ m) (rankGenFun K P))⁻¹`. -/
theorem meetBotGenFun_eq_pow_mul_inv_subst (K P : Type*) [Field K] [SemilatticeInf P]
    [OrderBot P] [LocallyFiniteOrder P] [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] [IsUpho P]
    (m : ℕ) (hm : 1 ≤ m) :
    meetBotGenFun K P m hm =
      (rankGenFun K P) ^ m * (PowerSeries.subst (PowerSeries.X ^ m) (rankGenFun K P))⁻¹ := by
  have hm_ne : m ≠ 0 := by omega
  have hconst :
      PowerSeries.constantCoeff
        (PowerSeries.subst (PowerSeries.X ^ m : K⟦X⟧) (rankGenFun K P)) = 1 := by
    rw [PowerSeries.constantCoeff_subst_X_pow (R := K) (S := K) hm_ne,
      Algebra.algebraMap_self_apply, constantCoeff_rankGenFun_eq_one]
  rw [meetBotGenFun_eq_pow_mul_invOfUnit_subst, PowerSeries.invOfUnit_eq' _ 1 hconst]

end CorollaryMeet

/-! ### 4. Positivity obstructions for extending a finite graded poset -/

section PositivityRemark

/-- If a finite graded poset `P'` is order-isomorphic to `atomJoinSubposet P` for a finite-type
`ℕ`-graded upho meet-semilattice `P`, then every coefficient of
`invOfUnit (charPoly ℤ P' : ℤ⟦X⟧) 1` is nonnegative and equals `(rankLevelFinset P k).card`. -/
theorem nonneg_coeff_invOfUnit_charPoly_of_upho_extension {P' P : Type*}
    [PartialOrder P'] [OrderBot P'] [LocallyFiniteOrder P'] [Fintype P'] [GradeMinOrder ℕ P']
    [SemilatticeInf P] [OrderBot P] [LocallyFiniteOrder P] [GradeMinOrder ℕ P]
    [IsFiniteTypeGraded P] [IsUpho P]
    (e : P' ≃o ↥(atomJoinSubposet P)) (k : ℕ) :
    0 ≤ PowerSeries.coeff k (PowerSeries.invOfUnit (charPoly ℤ P' : ℤ⟦X⟧) 1) ∧
      PowerSeries.coeff k (PowerSeries.invOfUnit (charPoly ℤ P' : ℤ⟦X⟧) 1) =
        ((rankLevelFinset P k).card : ℤ) := by
  have hpoly : charPoly ℤ P' = charPoly ℤ ↥(atomJoinSubposet P) := charPoly_eq_of_orderIso e
  have hinv : PowerSeries.invOfUnit (charPoly ℤ P' : ℤ⟦X⟧) 1 = rankGenFun ℤ P := by
    rw [hpoly, ← rankGenFun_eq_invOfUnit_charPoly_atomJoinSubposet]
  rw [hinv, coeff_rankGenFun]
  exact ⟨Nat.cast_nonneg _, rfl⟩

/-- If a finite graded poset `P'` is order-isomorphic to `atomJoinSubposet P` for a finite-type
`ℕ`-graded upho meet-semilattice `P`, then for every `m ≥ 1`, every coefficient of
`(invOfUnit (charPoly ℤ P' : ℤ⟦X⟧) 1) ^ m * subst (X ^ m) (charPoly ℤ P' : ℤ⟦X⟧)`
is nonnegative. -/
theorem nonneg_coeff_pow_mul_subst_charPoly_of_upho_meet_extension {P' P : Type*}
    [PartialOrder P'] [OrderBot P'] [LocallyFiniteOrder P'] [Fintype P'] [GradeMinOrder ℕ P']
    [SemilatticeInf P] [OrderBot P] [LocallyFiniteOrder P] [GradeMinOrder ℕ P]
    [IsFiniteTypeGraded P] [IsUpho P]
    (e : P' ≃o ↥(atomJoinSubposet P)) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    0 ≤ PowerSeries.coeff k
      ((PowerSeries.invOfUnit (charPoly ℤ P' : ℤ⟦X⟧) 1) ^ m *
        PowerSeries.subst (PowerSeries.X ^ m) (charPoly ℤ P' : ℤ⟦X⟧)) := by
  have hpoly : (charPoly ℤ P' : ℤ⟦X⟧) = charGenFun ℤ P := by
    rw [charPoly_eq_of_orderIso e, ← charGenFun_eq_charPoly_atomJoinSubposet]
  have hinv : PowerSeries.invOfUnit (charPoly ℤ P' : ℤ⟦X⟧) 1 = rankGenFun ℤ P := by
    rw [charPoly_eq_of_orderIso e, ← rankGenFun_eq_invOfUnit_charPoly_atomJoinSubposet]
  rw [hinv, hpoly, ← meetBotGenFun_eq_pow_mul_subst_charGenFun ℤ P m hm, coeff_meetBotGenFun]
  exact Nat.cast_nonneg _

end PositivityRemark

end Papers.arxiv_2202_12103
