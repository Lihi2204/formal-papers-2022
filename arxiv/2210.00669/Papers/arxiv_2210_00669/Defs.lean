module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Ascoli, Justin Cheigh, Guilherme Zeus
   Dantas e Moura, Ryan Jeong, Andrew Keisling, Astrid Lilly, Steven J. Miller, Prakod
   Ngamlamai, Matthew Phang, "Sum and Difference Sets in Generalized Dihedral Groups",
   arXiv:2210.00669, https://arxiv.org/abs/2210.00669. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.GeneralizedDihedral
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Probability.Distributions.Uniform.Finite

import Mathlib.Data.Finset.Sym

/-!
# Shared Definitions for Sum and Difference Sets in Generalized Dihedral Groups

This module provides the shared definitions, notation wrappers, and structural API for the
formalization of *Sum and Difference Sets in Generalized Dihedral Groups* (`arXiv:2210.00669`),
built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers and proved under standard Lean
axioms.

## Main declarations

1. **Subset families**: `dihedralCardSubsets` ($\mathcal{S}_{2n, m}$) and `genDihCardSubsets`
   ($\mathcal{S}_{D, m}$), with membership, cardinality, and nonemptiness lemmas.
2. **2-torsion count**: `orderAtMostTwoCount` ($j$, the number of group elements of order at most
   $2$), together with its equivalence with $g^2 = 1$, invariance under group isomorphism, and
   explicit evaluation on cyclic groups.
3. **Analytic constants**: `cjConst`, `c1Const`, and `c2Const`, with positivity and algebraic
   identities.
4. **Collisions and non-redundant quadruples**: `IsCollision`, `IsRedundantQuad`,
   `nonredundantCollisions`, and `collisionHalfCount` ($X_A$), including parity characterization,
   symmetry, and evenness of the non-redundant collision count.
5. **Uniform finset expectation**: `expectationUniformFinset`, its bridge to the Bochner integral
   against `ProbabilityTheory.uniformOn`, and basic linearity and monotonicity lemmas.
-/

public section

namespace Papers.arxiv_2210_00669

open MeasureTheory ProbabilityTheory
open scoped Finset

/-! ### 1. Subset Families -/

section SubsetFamilies

/-- The family $\mathcal{S}_{2n, m}$ of `m`-element subsets of `DihedralGroup n`. -/
def dihedralCardSubsets (n : ℕ) [NeZero n] (m : ℕ) : Finset (Finset (DihedralGroup n)) :=
  (Finset.univ : Finset (DihedralGroup n)).powersetCard m

/-- Definitional unfolding of `dihedralCardSubsets`. -/
theorem dihedralCardSubsets_def (n : ℕ) [NeZero n] (m : ℕ) :
    dihedralCardSubsets n m = (Finset.univ : Finset (DihedralGroup n)).powersetCard m := by
  rfl

/-- Membership in `dihedralCardSubsets n m` characterizes `m`-element subsets of
`DihedralGroup n`. -/
@[simp, grind =]
theorem mem_dihedralCardSubsets_iff {n : ℕ} [NeZero n] {m : ℕ}
    {A : Finset (DihedralGroup n)} :
    A ∈ dihedralCardSubsets n m ↔ #A = m := by
  rw [dihedralCardSubsets_def]
  simp

/-- Cardinality of `dihedralCardSubsets n m`. -/
@[simp, grind =]
theorem card_dihedralCardSubsets (n : ℕ) [NeZero n] (m : ℕ) :
    #(dihedralCardSubsets n m) = (2 * n).choose m := by
  rw [dihedralCardSubsets_def]
  simp [DihedralGroup.card]

/-- `dihedralCardSubsets n m` is nonempty whenever `m ≤ 2 * n`. -/
theorem dihedralCardSubsets_nonempty_of_le {n m : ℕ} [NeZero n] (hm : m ≤ 2 * n) :
    (dihedralCardSubsets n m).Nonempty := by
  rw [← Finset.card_pos, card_dihedralCardSubsets]
  exact Nat.choose_pos hm

/-- The family $\mathcal{S}_{D, m}$ of `m`-element subsets of `GeneralizedDihedral G`. -/
def genDihCardSubsets (G : Type*) [CommGroup G] [Fintype G] (m : ℕ) :
    Finset (Finset (GeneralizedDihedral G)) :=
  (Finset.univ : Finset (GeneralizedDihedral G)).powersetCard m

/-- Definitional unfolding of `genDihCardSubsets`. -/
theorem genDihCardSubsets_def (G : Type*) [CommGroup G] [Fintype G] (m : ℕ) :
    genDihCardSubsets G m = (Finset.univ : Finset (GeneralizedDihedral G)).powersetCard m := by
  rfl

/-- Membership in `genDihCardSubsets G m` characterizes `m`-element subsets of
`GeneralizedDihedral G`. -/
@[simp, grind =]
theorem mem_genDihCardSubsets_iff {G : Type*} [CommGroup G] [Fintype G]
    {m : ℕ} {A : Finset (GeneralizedDihedral G)} :
    A ∈ genDihCardSubsets G m ↔ #A = m := by
  rw [genDihCardSubsets_def]
  simp

/-- Cardinality of `genDihCardSubsets G m`. -/
@[simp, grind =]
theorem card_genDihCardSubsets (G : Type*) [CommGroup G] [Fintype G] (m : ℕ) :
    #(genDihCardSubsets G m) = (2 * Fintype.card G).choose m := by
  rw [genDihCardSubsets_def]
  simp [mul_comm]

/-- `genDihCardSubsets G m` is nonempty whenever `m ≤ 2 * Fintype.card G`. -/
theorem genDihCardSubsets_nonempty_of_le {G : Type*} [CommGroup G] [Fintype G]
    {m : ℕ} (hm : m ≤ 2 * Fintype.card G) :
    (genDihCardSubsets G m).Nonempty := by
  rw [← Finset.card_pos, card_genDihCardSubsets]
  exact Nat.choose_pos hm

end SubsetFamilies

/-! ### 2. 2-Torsion Count -/

section TorsionCount

/-- The number of elements in a finite group `G` of order at most `2`. -/
noncomputable def orderAtMostTwoCount (G : Type*) [Group G] [Fintype G] : ℕ :=
  #(Finset.univ.filter fun g : G ↦ orderOf g ≤ 2)

/-- Definitional unfolding of `orderAtMostTwoCount`. -/
theorem orderAtMostTwoCount_def (G : Type*) [Group G] [Fintype G] :
    orderAtMostTwoCount G = #(Finset.univ.filter fun g : G ↦ orderOf g ≤ 2) := by
  rfl

/-- In a finite group, an element has order at most `2` if and only if its square is `1`. -/
theorem orderOf_le_two_iff_sq_eq_one {G : Type*} [Group G] [Finite G] (g : G) :
    orderOf g ≤ 2 ↔ g ^ 2 = 1 := by
  constructor
  · intro hle
    have hpos : 0 < orderOf g := orderOf_pos g
    have hcases : orderOf g = 1 ∨ orderOf g = 2 := by omega
    rcases hcases with h1 | h2
    · rw [orderOf_eq_one_iff.mp h1, one_pow]
    · rw [← h2, pow_orderOf_eq_one]
  · intro hsq
    exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hsq)

/-- `orderAtMostTwoCount G` equals the number of elements `g : G` satisfying `g ^ 2 = 1`. -/
theorem orderAtMostTwoCount_eq_card_sq_eq_one (G : Type*) [Group G] [Fintype G] :
    orderAtMostTwoCount G =
      #(@Finset.filter G (fun g : G ↦ g ^ 2 = 1) (Classical.decPred _) Finset.univ) := by
  classical
  rw [orderAtMostTwoCount_def]
  refine Finset.card_bij (fun g _ ↦ g) ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_filter] at hg ⊢
    exact ⟨Finset.mem_univ _, (orderOf_le_two_iff_sq_eq_one g).mp hg.2⟩
  · intro _ _ _ _ h
    exact h
  · intro g hg
    rw [Finset.mem_filter] at hg
    exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (orderOf_le_two_iff_sq_eq_one g).mpr hg.2⟩,
      rfl⟩

/-- `DecidableEq`-parameterized form of `orderAtMostTwoCount_eq_card_sq_eq_one`. -/
theorem orderAtMostTwoCount_eq_card_sq_eq_one_dec (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] :
    orderAtMostTwoCount G = #(Finset.univ.filter fun g : G ↦ g ^ 2 = 1) := by
  rw [orderAtMostTwoCount_def]
  congr 1
  ext g
  simp [orderOf_le_two_iff_sq_eq_one]

/-- Every finite group has at least one element of order at most `2` (namely `1`). -/
theorem one_le_orderAtMostTwoCount (G : Type*) [Group G] [Fintype G] :
    1 ≤ orderAtMostTwoCount G := by
  rw [orderAtMostTwoCount_def, Finset.one_le_card]
  exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, by simp⟩⟩

/-- Group isomorphisms preserve `orderAtMostTwoCount`. -/
theorem orderAtMostTwoCount_congr {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (e : G ≃* H) : orderAtMostTwoCount G = orderAtMostTwoCount H := by
  rw [orderAtMostTwoCount_def, orderAtMostTwoCount_def]
  refine Finset.card_bij (fun g _ ↦ e g) ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_filter] at hg ⊢
    exact ⟨Finset.mem_univ _, by simpa [MulEquiv.orderOf_eq] using hg.2⟩
  · intro a _ b _ hab
    exact e.injective hab
  · intro h hh
    rw [Finset.mem_filter] at hh
    refine ⟨e.symm h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply h⟩
    simpa [MulEquiv.orderOf_eq] using hh.2

/-- In `Multiplicative (ZMod n)` (for `n ≠ 0`), `orderAtMostTwoCount` equals `2` when `n` is
even and `1` when `n` is odd. -/
theorem orderAtMostTwoCount_zmod (n : ℕ) [NeZero n] :
    orderAtMostTwoCount (Multiplicative (ZMod n)) = if Even n then 2 else 1 := by
  classical
  rw [orderAtMostTwoCount_eq_card_sq_eq_one_dec]
  have hchar : (Finset.univ.filter fun g : Multiplicative (ZMod n) ↦ g ^ 2 = 1) =
      (Finset.univ.filter fun x : ZMod n ↦ x + x = 0).map Multiplicative.ofAdd.toEmbedding := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro hg
      refine ⟨Multiplicative.toAdd g, ?_, by simp⟩
      have h1 : Multiplicative.toAdd (g ^ 2) = Multiplicative.toAdd (1 : Multiplicative (ZMod n)) :=
        congrArg Multiplicative.toAdd hg
      simpa [sq] using h1
    · rintro ⟨x, hx, rfl⟩
      rw [sq, ← ofAdd_add, hx, ofAdd_zero]
  rw [hchar, Finset.card_map]
  split_ifs with hn
  · rcases hn with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      have hne : n ≠ 0 := NeZero.ne n
      omega
    have hset : (Finset.univ.filter fun x : ZMod n ↦ x + x = 0) = {0, (k : ZMod n)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      have hval := x.val_lt
      constructor
      · intro hx
        have h2 : ((2 * x.val : ℕ) : ZMod n) = 0 := by
          push_cast
          simpa [two_mul] using hx
        rw [ZMod.natCast_eq_zero_iff] at h2
        have hdvd : k ∣ x.val := by
          rcases h2 with ⟨q, hq⟩
          have hq' : 2 * x.val = 2 * (k * q) := by
            have hnq : n * q = (k + k) * q := congrArg (· * q) hk
            linarith
          exact ⟨q, Nat.mul_left_cancel (by decide : 0 < 2) hq'⟩
        rcases hdvd with ⟨q, hq⟩
        have hq_lt : q < 2 := by
          rw [hq] at hval
          nlinarith
        interval_cases q
        · left
          apply ZMod.val_injective
          simpa using hq
        · right
          apply ZMod.val_injective
          have hk_lt : k < n := by omega
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt]
          omega
      · rintro (rfl | rfl)
        · simp
        · norm_cast
          rw [ZMod.natCast_eq_zero_iff]
          exact ⟨1, by omega⟩
    have hne : (0 : ZMod n) ≠ (k : ZMod n) := by
      intro h0
      have := congrArg ZMod.val h0
      rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at this
      omega
    rw [hset, Finset.card_pair hne]
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hn
    have hset : (Finset.univ.filter fun x : ZMod n ↦ x + x = 0) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hx
        have h2 : ((2 * x.val : ℕ) : ZMod n) = 0 := by
          push_cast
          simpa [two_mul] using hx
        rw [ZMod.natCast_eq_zero_iff] at h2
        have hcop : Nat.Coprime n 2 := Nat.coprime_two_right.mpr hodd
        have hdvd : n ∣ x.val := hcop.dvd_of_dvd_mul_left h2
        have h0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd x.val_lt
        apply ZMod.val_injective
        simpa using h0
      · rintro rfl
        simp
    rw [hset, Finset.card_singleton]

end TorsionCount

/-! ### 3. Analytic Constants -/

section Constants

/-- The threshold constant $c_j = 1.3229 / \sqrt{111 + 5j}$ governing the small-subset regime. -/
noncomputable def cjConst (j : ℕ) : ℝ :=
  1.3229 / Real.sqrt (111 + 5 * (j : ℝ))

/-- Definitional unfolding of `cjConst`. -/
theorem cjConst_def (j : ℕ) : cjConst j = 1.3229 / Real.sqrt (111 + 5 * (j : ℝ)) := by
  rfl

/-- Positivity of `cjConst j`. -/
theorem cjConst_pos (j : ℕ) : 0 < cjConst j := by
  rw [cjConst_def]
  positivity

/-- Square of `cjConst j`. -/
theorem cjConst_sq (j : ℕ) : (cjConst j) ^ 2 = (1.3229 : ℝ) ^ 2 / (111 + 5 * (j : ℝ)) := by
  rw [cjConst_def, div_pow, Real.sq_sqrt (by positivity)]

/-- The Markov expectation constant $c_1 = 7 / 1152$. -/
noncomputable def c1Const : ℝ :=
  7 / 1152

/-- Definitional unfolding of `c1Const`. -/
theorem c1Const_def : c1Const = 7 / 1152 := by
  rfl

/-- Positivity of `c1Const`. -/
theorem c1Const_pos : 0 < c1Const := by
  rw [c1Const_def]
  norm_num

/-- The expectation-bound constant $c_2 = (111 + 5j) / 288$. -/
noncomputable def c2Const (j : ℕ) : ℝ :=
  (111 + 5 * (j : ℝ)) / 288

/-- Definitional unfolding of `c2Const`. -/
theorem c2Const_def (j : ℕ) : c2Const j = (111 + 5 * (j : ℝ)) / 288 := by
  rfl

/-- Positivity of `c2Const j`. -/
theorem c2Const_pos (j : ℕ) : 0 < c2Const j := by
  rw [c2Const_def]
  positivity

/-- Ratio `c1Const / c2Const j`. -/
theorem c1Const_div_c2Const (j : ℕ) :
    c1Const / c2Const j = 7 / (4 * (111 + 5 * (j : ℝ))) := by
  rw [c1Const_def, c2Const_def]
  have hpos : (0 : ℝ) < 111 + 5 * (j : ℝ) := by positivity
  field_simp [hpos.ne']
  norm_num

end Constants

/-! ### 4. Collisions and Non-Redundant Quadruples -/

section Collisions

/-- A quadruple `(a, b, c, d)` in a multiplicative structure is a *collision* if `a * b = c * d`. -/
def IsCollision {D : Type*} [Mul D] (a b c d : D) : Prop :=
  a * b = c * d

/-- Definitional unfolding of `IsCollision`. -/
theorem isCollision_def {D : Type*} [Mul D] (a b c d : D) :
    IsCollision a b c d = (a * b = c * d) := by
  rfl

/-- Characterization of `IsCollision`. -/
@[simp, grind =]
theorem isCollision_iff {D : Type*} [Mul D] (a b c d : D) :
    IsCollision a b c d ↔ a * b = c * d := by
  rfl

/-- A quadruple `(a, b, c, d)` in `GeneralizedDihedral G` is *redundant* if `(a, b) = (c, d)`,
or `(a, b) = (d, c)` with `a, b` both rotations, or all four entries are reflections. -/
def IsRedundantQuad {G : Type*} [CommGroup G] (a b c d : GeneralizedDihedral G) : Prop :=
  (a = c ∧ b = d) ∨
    (a = d ∧ b = c ∧
      (∃ g₁ g₂ : G, a = GeneralizedDihedral.rot g₁ ∧ b = GeneralizedDihedral.rot g₂)) ∨
    ((∃ g₁ : G, a = GeneralizedDihedral.refl g₁) ∧
      (∃ g₂ : G, b = GeneralizedDihedral.refl g₂) ∧
      (∃ g₃ : G, c = GeneralizedDihedral.refl g₃) ∧
      (∃ g₄ : G, d = GeneralizedDihedral.refl g₄))

/-- Definitional unfolding of `IsRedundantQuad`. -/
theorem isRedundantQuad_def {G : Type*} [CommGroup G] (a b c d : GeneralizedDihedral G) :
    IsRedundantQuad a b c d =
      ((a = c ∧ b = d) ∨
        (a = d ∧ b = c ∧
          (∃ g₁ g₂ : G, a = GeneralizedDihedral.rot g₁ ∧ b = GeneralizedDihedral.rot g₂)) ∨
        ((∃ g₁ : G, a = GeneralizedDihedral.refl g₁) ∧
          (∃ g₂ : G, b = GeneralizedDihedral.refl g₂) ∧
          (∃ g₃ : G, c = GeneralizedDihedral.refl g₃) ∧
          (∃ g₄ : G, d = GeneralizedDihedral.refl g₄))) := by
  rfl

/-- Characterization of `IsRedundantQuad`. -/
@[simp, grind =]
theorem isRedundantQuad_iff {G : Type*} [CommGroup G] (a b c d : GeneralizedDihedral G) :
    IsRedundantQuad a b c d ↔
      (a = c ∧ b = d) ∨
        (a = d ∧ b = c ∧
          (∃ g₁ g₂ : G, a = GeneralizedDihedral.rot g₁ ∧ b = GeneralizedDihedral.rot g₂)) ∨
        ((∃ g₁ : G, a = GeneralizedDihedral.refl g₁) ∧
          (∃ g₂ : G, b = GeneralizedDihedral.refl g₂) ∧
          (∃ g₃ : G, c = GeneralizedDihedral.refl g₃) ∧
          (∃ g₄ : G, d = GeneralizedDihedral.refl g₄)) := by
  rfl

private theorem is_rot_iff_right_eq_one {G : Type*} [CommGroup G] (x : GeneralizedDihedral G) :
    (∃ g : G, x = GeneralizedDihedral.rot g) ↔ x.right = 1 := by
  rcases GeneralizedDihedral.eq_rot_or_refl x with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · simp
  · constructor
    · rintro ⟨h, hh⟩
      exact absurd hh (GeneralizedDihedral.refl_ne_rot g h)
    · intro hr
      simp only [GeneralizedDihedral.right_refl] at hr
      exact absurd hr (by decide)

private theorem is_refl_iff_right_ne_one {G : Type*} [CommGroup G] (x : GeneralizedDihedral G) :
    (∃ g : G, x = GeneralizedDihedral.refl g) ↔ x.right ≠ 1 := by
  rcases GeneralizedDihedral.eq_rot_or_refl x with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · constructor
    · rintro ⟨h, hh⟩
      exact absurd hh (GeneralizedDihedral.rot_ne_refl g h)
    · simp
  · simp [show (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 by decide]

/-- Parity-based characterization of `IsRedundantQuad`. -/
theorem isRedundantQuad_iff_parity {G : Type*} [CommGroup G]
    (a b c d : GeneralizedDihedral G) :
    IsRedundantQuad a b c d ↔
      (a = c ∧ b = d) ∨
        (a = d ∧ b = c ∧ a.right = 1 ∧ b.right = 1) ∨
        (a.right ≠ 1 ∧ b.right ≠ 1 ∧ c.right ≠ 1 ∧ d.right ≠ 1) := by
  simp only [isRedundantQuad_iff, is_refl_iff_right_ne_one]
  constructor
  · rintro (h | ⟨had, hbc, g₁, g₂, ha, hb⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨had, hbc, (is_rot_iff_right_eq_one a).mp ⟨g₁, ha⟩,
        (is_rot_iff_right_eq_one b).mp ⟨g₂, hb⟩⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨had, hbc, ha, hb⟩ | h)
    · exact Or.inl h
    · obtain ⟨g₁, hg₁⟩ := (is_rot_iff_right_eq_one a).mpr ha
      obtain ⟨g₂, hg₂⟩ := (is_rot_iff_right_eq_one b).mpr hb
      exact Or.inr (Or.inl ⟨had, hbc, g₁, g₂, hg₁, hg₂⟩)
    · exact Or.inr (Or.inr h)

/-- `IsRedundantQuad` is symmetric under swapping the pair `(a, b)` with `(c, d)`. -/
theorem isRedundantQuad_swap_iff {G : Type*} [CommGroup G]
    (a b c d : GeneralizedDihedral G) :
    IsRedundantQuad c d a b ↔ IsRedundantQuad a b c d := by
  simp only [isRedundantQuad_iff_parity]
  constructor
  · rintro (⟨hca, hdb⟩ | ⟨hcb, hda, hc, hd⟩ | ⟨hc, hd, ha, hb⟩)
    · exact Or.inl ⟨hca.symm, hdb.symm⟩
    · exact Or.inr (Or.inl ⟨hda.symm, hcb.symm, hda ▸ hd, hcb ▸ hc⟩)
    · exact Or.inr (Or.inr ⟨ha, hb, hc, hd⟩)
  · rintro (⟨hac, hbd⟩ | ⟨had, hbc, ha, hb⟩ | ⟨ha, hb, hc, hd⟩)
    · exact Or.inl ⟨hac.symm, hbd.symm⟩
    · exact Or.inr (Or.inl ⟨hbc.symm, had.symm, hbc ▸ hb, had ▸ ha⟩)
    · exact Or.inr (Or.inr ⟨hc, hd, ha, hb⟩)

/-- The finset of non-redundant collisions `(a, b, c, d)` in `A^4`. -/
noncomputable def nonredundantCollisions {G : Type*} [CommGroup G]
    (A : Finset (GeneralizedDihedral G)) :
    Finset
      (GeneralizedDihedral G × GeneralizedDihedral G ×
        GeneralizedDihedral G × GeneralizedDihedral G) :=
  @Finset.filter _ (fun q ↦
    IsCollision q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ ¬ IsRedundantQuad q.1 q.2.1 q.2.2.1 q.2.2.2)
    (Classical.decPred _) (A ×ˢ A ×ˢ A ×ˢ A)

/-- Definitional unfolding of `nonredundantCollisions`. -/
theorem nonredundantCollisions_def {G : Type*} [CommGroup G]
    (A : Finset (GeneralizedDihedral G)) :
    nonredundantCollisions A =
      @Finset.filter _ (fun q ↦
        IsCollision q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ ¬ IsRedundantQuad q.1 q.2.1 q.2.2.1 q.2.2.2)
        (Classical.decPred _) (A ×ˢ A ×ˢ A ×ˢ A) := by
  rfl

/-- Membership characterization for `nonredundantCollisions A`. -/
@[simp, grind =]
theorem mem_nonredundantCollisions_iff {G : Type*} [CommGroup G]
    {A : Finset (GeneralizedDihedral G)}
    {q : GeneralizedDihedral G × GeneralizedDihedral G ×
      GeneralizedDihedral G × GeneralizedDihedral G} :
    q ∈ nonredundantCollisions A ↔
      q.1 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2.1 ∈ A ∧ q.2.2.2 ∈ A ∧
        IsCollision q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ ¬ IsRedundantQuad q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  rw [nonredundantCollisions_def]
  simp [and_assoc]

/-- The number of non-redundant collisions in `A` is always even, since `(a, b, c, d) ↦
(c, d, a, b)` is a fixed-point-free involution on `nonredundantCollisions A`. -/
theorem even_card_nonredundantCollisions {G : Type*} [CommGroup G]
    (A : Finset (GeneralizedDihedral G)) :
    Even #(nonredundantCollisions A) := by
  classical
  let swap :
      GeneralizedDihedral G × GeneralizedDihedral G ×
        GeneralizedDihedral G × GeneralizedDihedral G →
      GeneralizedDihedral G × GeneralizedDihedral G ×
        GeneralizedDihedral G × GeneralizedDihedral G :=
    fun q ↦ (q.2.2.1, q.2.2.2, q.1, q.2.1)
  let S := nonredundantCollisions A
  let pairs : Finset (Sym2 _) := S.image fun q ↦ s(q, swap q)
  have hcard : #S = ∑ e ∈ pairs, #(S.filter fun q ↦ s(q, swap q) = e) :=
    Finset.card_eq_sum_card_fiberwise fun q hq ↦ Finset.mem_image_of_mem _ hq
  have htwo : ∀ e ∈ pairs, #(S.filter fun q ↦ s(q, swap q) = e) = 2 := by
    intro e he
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp he
    have hq_mem := mem_nonredundantCollisions_iff.mp hqS
    have hne : q ≠ swap q := by
      intro heq
      have h1 : q.1 = q.2.2.1 := congrArg Prod.fst heq
      have h2 : q.2.1 = q.2.2.2 := congrArg (fun p ↦ p.2.1) heq
      exact hq_mem.2.2.2.2.2 (Or.inl ⟨h1, h2⟩)
    have hswapS : swap q ∈ S := by
      rw [mem_nonredundantCollisions_iff]
      dsimp only [swap]
      refine ⟨hq_mem.2.2.1, hq_mem.2.2.2.1, hq_mem.1, hq_mem.2.1, ?_, ?_⟩
      · exact hq_mem.2.2.2.2.1.symm
      · rw [isRedundantQuad_swap_iff]
        exact hq_mem.2.2.2.2.2
    have hfilt : (S.filter fun x ↦ s(x, swap x) = s(q, swap q)) = {q, swap q} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxS, hseq⟩
        have hmem : x ∈ s(q, swap q) := by
          rw [← hseq]
          exact Sym2.mem_mk_left x (swap x)
        exact Sym2.mem_iff.mp hmem
      · rintro (rfl | rfl)
        · exact ⟨hqS, rfl⟩
        · exact ⟨hswapS, Sym2.eq_swap⟩
    rw [hfilt, Finset.card_pair hne]
  rw [hcard, Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul]
  exact ⟨#pairs, by ring⟩

/-- Half the number of non-redundant collisions of `A`, denoted $X_A$ in the paper. -/
noncomputable def collisionHalfCount {G : Type*} [CommGroup G]
    (A : Finset (GeneralizedDihedral G)) : ℝ :=
  (#(nonredundantCollisions A) : ℝ) / 2

/-- Definitional unfolding of `collisionHalfCount`. -/
theorem collisionHalfCount_def {G : Type*} [CommGroup G]
    (A : Finset (GeneralizedDihedral G)) :
    collisionHalfCount A = (#(nonredundantCollisions A) : ℝ) / 2 := by
  rfl

/-- `2 * collisionHalfCount A` equals `#(nonredundantCollisions A)`. -/
theorem two_mul_collisionHalfCount {G : Type*} [CommGroup G]
    (A : Finset (GeneralizedDihedral G)) :
    2 * collisionHalfCount A = (#(nonredundantCollisions A) : ℝ) := by
  rw [collisionHalfCount_def]
  ring

/-- Nonnegativity of `collisionHalfCount A`. -/
theorem collisionHalfCount_nonneg {G : Type*} [CommGroup G]
    (A : Finset (GeneralizedDihedral G)) :
    0 ≤ collisionHalfCount A := by
  rw [collisionHalfCount_def]
  positivity

end Collisions

/-! ### 5. Uniform Finset Expectation -/

section UniformExpectation

/-- Uniform expectation of `f : α → ℝ` over a finite set `S : Finset α`. -/
noncomputable def expectationUniformFinset {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ :=
  (∑ a ∈ S, f a) / (#S : ℝ)

/-- Definitional unfolding of `expectationUniformFinset`. -/
theorem expectationUniformFinset_def {α : Type*} (S : Finset α) (f : α → ℝ) :
    expectationUniformFinset S f = (∑ a ∈ S, f a) / (#S : ℝ) := by
  rfl

/-- Bridge from `expectationUniformFinset S f` to the Bochner integral against
`ProbabilityTheory.uniformOn (S : Set α)`. -/
theorem expectationUniformFinset_eq_integral {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α) (f : α → ℝ) :
    expectationUniformFinset S f = ∫ a, f a ∂uniformOn (S : Set α) := by
  rw [Finset.integral_uniformOn_finset S f, smul_eq_mul, inv_mul_eq_div,
    expectationUniformFinset_def]

/-- Uniform expectation of a constant function over a nonempty `Finset`. -/
theorem expectationUniformFinset_const {α : Type*} {S : Finset α} (hS : S.Nonempty) (c : ℝ) :
    expectationUniformFinset S (fun _ ↦ c) = c := by
  have hne : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
  rw [expectationUniformFinset_def, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]

/-- Linearity of `expectationUniformFinset` under addition. -/
theorem expectationUniformFinset_add {α : Type*} (S : Finset α) (f g : α → ℝ) :
    expectationUniformFinset S (fun a ↦ f a + g a) =
      expectationUniformFinset S f + expectationUniformFinset S g := by
  rw [expectationUniformFinset_def, expectationUniformFinset_def, expectationUniformFinset_def,
    Finset.sum_add_distrib, add_div]

/-- Homogeneity of `expectationUniformFinset` under scalar multiplication. -/
theorem expectationUniformFinset_mul_left {α : Type*} (S : Finset α) (c : ℝ) (f : α → ℝ) :
    expectationUniformFinset S (fun a ↦ c * f a) = c * expectationUniformFinset S f := by
  rw [expectationUniformFinset_def, expectationUniformFinset_def, ← Finset.mul_sum, mul_div_assoc]

/-- Monotonicity of `expectationUniformFinset`. -/
theorem expectationUniformFinset_mono {α : Type*} {S : Finset α} {f g : α → ℝ}
    (h : ∀ a ∈ S, f a ≤ g a) :
    expectationUniformFinset S f ≤ expectationUniformFinset S g := by
  rw [expectationUniformFinset_def, expectationUniformFinset_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

end UniformExpectation

end Papers.arxiv_2210_00669

end
