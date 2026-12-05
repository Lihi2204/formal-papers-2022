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

public import PaperLib.Combinatorics.Additive.DihedralSumset
public import Papers.arxiv_2210_00669.Defs

import Mathlib.Tactic.Ring

/-!
# Direct Analysis of Sumsets and Difference Sets in Dihedral Groups

Formalization of Sections 1, 2, and Appendix A of *Sum and Difference Sets in Generalized
Dihedral Groups* (`arXiv:2210.00669`) on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers under standard Lean axioms.

## Main declarations

* **Section 1**: `almost_all_balanced_of_tendsto_card`, `dihedralRotSubset`,
  `dihedralFlipSubset`, `dihedral_mul_self_decomp`, `dihedral_div_self_decomp`,
  `MillerVissuetConjecture`, `HavilandCardConjecture`, `GenDihMSTDConjecture`,
  `GenDihCardMSTDConjecture`, `genDihMSTDConjecture_implies_millerVissuetConjecture`,
  `not_isDivDominant_dihedral_of_half_lt`.
* **Section 2.2**: `rotSubgroup_subset_of_half_lt`, `not_isDivDominant_genDih_of_half_lt`,
  `mul_self_eq_div_self_eq_univ_of_card_gt`, `genDih_divDominantCardCount_eq_zero_of_lt`.
* **Section 2.1 & Appendix A**: `dihedralCardSubsets_two_not_isDivDominant`,
  `divDominantCardCount_lt_mulDominantCardCount_two`, `one_rot_two_flips_isMulDominant_iff`,
  `dihedralCardSubsets_three_count_mstd_two_flips`, `eq_m3k2mstd_odd_counterexample`,
  `divDominantCardCount_lt_mulDominantCardCount_three`.
-/

public section

namespace Papers.arxiv_2210_00669

open Filter MeasureTheory ProbabilityTheory PaperLib
open scoped Finset Pointwise Topology

/-! ### 1. Section 1: Asymptotic Balancedness, Decompositions, and Open Conjectures -/

section Section1

/-- **Miller--Vissuet (2014) Almost-All-Balanced Theorem**: along any sequence of finite groups
`G n` with `Fintype.card (G n) → ∞`, both `P(A * A = univ ∧ A / A = univ) → 1` and
`P(A.IsMulDivBalanced) → 1` under the uniform measure on subsets of `G n`. -/
theorem almost_all_balanced_of_tendsto_card (G : ℕ → Type*)
    [∀ n, Group (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
    (hcard : Tendsto (fun n ↦ Fintype.card (G n)) atTop atTop) :
    Tendsto (fun n ↦
        (uniformOn (Set.univ : Set (Finset (G n)))).real
          {A : Finset (G n) | A * A = Finset.univ ∧ A / A = Finset.univ})
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦
        (uniformOn (Set.univ : Set (Finset (G n)))).real
          {A : Finset (G n) | A.IsMulDivBalanced})
        atTop (𝓝 1) :=
  ⟨Group.tendsto_uniform_mul_div_eq_univ G hcard,
    Group.tendsto_uniform_isMulDivBalanced_eq_one G hcard⟩

/-- The subset of rotation elements `r i` lying in `A ⊆ DihedralGroup n`. -/
noncomputable def dihedralRotSubset {n : ℕ} (A : Finset (DihedralGroup n)) :
    Finset (DihedralGroup n) :=
  @Finset.filter _ (fun x ↦ ∃ i : ZMod n, x = DihedralGroup.r i) (Classical.decPred _) A

/-- Definitional unfolding of `dihedralRotSubset`. -/
theorem dihedralRotSubset_def {n : ℕ} (A : Finset (DihedralGroup n)) :
    dihedralRotSubset A =
      @Finset.filter _ (fun x ↦ ∃ i : ZMod n, x = DihedralGroup.r i) (Classical.decPred _) A := by
  rfl

/-- Membership characterization for `dihedralRotSubset`. -/
@[simp, grind =]
theorem mem_dihedralRotSubset_iff {n : ℕ} {A : Finset (DihedralGroup n)}
    {x : DihedralGroup n} :
    x ∈ dihedralRotSubset A ↔ x ∈ A ∧ ∃ i : ZMod n, x = DihedralGroup.r i := by
  rw [dihedralRotSubset_def]; simp [Finset.mem_filter]

/-- The subset of flip elements `sr i` lying in `A ⊆ DihedralGroup n`. -/
noncomputable def dihedralFlipSubset {n : ℕ} (A : Finset (DihedralGroup n)) :
    Finset (DihedralGroup n) :=
  @Finset.filter _ (fun x ↦ ∃ i : ZMod n, x = DihedralGroup.sr i) (Classical.decPred _) A

/-- Definitional unfolding of `dihedralFlipSubset`. -/
theorem dihedralFlipSubset_def {n : ℕ} (A : Finset (DihedralGroup n)) :
    dihedralFlipSubset A =
      @Finset.filter _ (fun x ↦ ∃ i : ZMod n, x = DihedralGroup.sr i)
        (Classical.decPred _) A := by
  rfl

/-- Membership characterization for `dihedralFlipSubset`. -/
@[simp, grind =]
theorem mem_dihedralFlipSubset_iff {n : ℕ} {A : Finset (DihedralGroup n)}
    {x : DihedralGroup n} :
    x ∈ dihedralFlipSubset A ↔ x ∈ A ∧ ∃ i : ZMod n, x = DihedralGroup.sr i := by
  rw [dihedralFlipSubset_def]; simp [Finset.mem_filter]

/-- Every `A ⊆ DihedralGroup n` partitions as `dihedralRotSubset A ∪ dihedralFlipSubset A`. -/
theorem dihedralRotSubset_union_dihedralFlipSubset {n : ℕ} (A : Finset (DihedralGroup n)) :
    dihedralRotSubset A ∪ dihedralFlipSubset A = A := by
  ext x; cases x <;> simp

private lemma dihedral_flip_inv_eq {n : ℕ} {A : Finset (DihedralGroup n)} {x : DihedralGroup n}
    (hx : x ∈ dihedralFlipSubset A) : x⁻¹ = x := by
  obtain ⟨_, i, rfl⟩ := mem_dihedralFlipSubset_iff.mp hx; rfl

private lemma dihedral_flip_mul_rot {n : ℕ} (i j : ZMod n) :
    DihedralGroup.sr j * DihedralGroup.r i = (DihedralGroup.r i)⁻¹ * DihedralGroup.sr j := by
  rw [DihedralGroup.inv_r, DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr]; congr 1; abel

private lemma dihedral_flip_div_rot {n : ℕ} (i j : ZMod n) :
    DihedralGroup.sr j / DihedralGroup.r i = DihedralGroup.r i * DihedralGroup.sr j := by
  rw [div_eq_mul_inv, DihedralGroup.inv_r, DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr]
  congr 1; abel

/-- Product-set decomposition `A * A = (R * R) ∪ (F * F) ∪ (R * F) ∪ (R⁻¹ * F)`. -/
theorem dihedral_mul_self_decomp {n : ℕ} (A : Finset (DihedralGroup n)) :
    A * A = (dihedralRotSubset A * dihedralRotSubset A) ∪
        (dihedralFlipSubset A * dihedralFlipSubset A) ∪
        (dihedralRotSubset A * dihedralFlipSubset A) ∪
        ((dihedralRotSubset A)⁻¹ * dihedralFlipSubset A) := by
  ext z; simp only [Finset.mem_mul, Finset.mem_union, Finset.mem_inv']
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    cases a <;> cases b
    · exact Or.inl (Or.inl (Or.inl ⟨_, mem_dihedralRotSubset_iff.mpr ⟨ha, _, rfl⟩,
        _, mem_dihedralRotSubset_iff.mpr ⟨hb, _, rfl⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨_, mem_dihedralRotSubset_iff.mpr ⟨ha, _, rfl⟩,
        _, mem_dihedralFlipSubset_iff.mpr ⟨hb, _, rfl⟩, rfl⟩)
    · exact Or.inr ⟨_, mem_dihedralRotSubset_iff.mpr
          ⟨by rw [inv_inv]; exact hb, _, by rw [inv_inv]⟩,
        _, mem_dihedralFlipSubset_iff.mpr ⟨ha, _, rfl⟩, (dihedral_flip_mul_rot _ _).symm⟩
    · exact Or.inl (Or.inl (Or.inr ⟨_, mem_dihedralFlipSubset_iff.mpr ⟨ha, _, rfl⟩,
        _, mem_dihedralFlipSubset_iff.mpr ⟨hb, _, rfl⟩, rfl⟩))
  · rintro (((⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | ⟨a, ha, b, hb, rfl⟩) |
        ⟨a, ha, b, hb, rfl⟩)
    · exact ⟨a, (mem_dihedralRotSubset_iff.mp ha).1, b, (mem_dihedralRotSubset_iff.mp hb).1, rfl⟩
    · exact ⟨a, (mem_dihedralFlipSubset_iff.mp ha).1, b, (mem_dihedralFlipSubset_iff.mp hb).1, rfl⟩
    · exact ⟨a, (mem_dihedralRotSubset_iff.mp ha).1, b, (mem_dihedralFlipSubset_iff.mp hb).1, rfl⟩
    · obtain ⟨haA, i, hi⟩ := mem_dihedralRotSubset_iff.mp ha
      obtain ⟨hbA, j, rfl⟩ := mem_dihedralFlipSubset_iff.mp hb
      exact ⟨DihedralGroup.sr j, hbA, DihedralGroup.r i, hi ▸ haA,
        by rw [show a = (DihedralGroup.r i)⁻¹ by rw [← hi, inv_inv], dihedral_flip_mul_rot]⟩

/-- Quotient-set decomposition `A / A = (R / R) ∪ (F * F) ∪ (R * F)`. -/
theorem dihedral_div_self_decomp {n : ℕ} (A : Finset (DihedralGroup n)) :
    A / A = (dihedralRotSubset A / dihedralRotSubset A) ∪
        (dihedralFlipSubset A * dihedralFlipSubset A) ∪
        (dihedralRotSubset A * dihedralFlipSubset A) := by
  ext z; simp only [Finset.mem_div, Finset.mem_mul, Finset.mem_union]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    cases a <;> cases b
    · exact Or.inl (Or.inl ⟨_, mem_dihedralRotSubset_iff.mpr ⟨ha, _, rfl⟩,
        _, mem_dihedralRotSubset_iff.mpr ⟨hb, _, rfl⟩, rfl⟩)
    · exact Or.inr ⟨_, mem_dihedralRotSubset_iff.mpr ⟨ha, _, rfl⟩,
        _, mem_dihedralFlipSubset_iff.mpr ⟨hb, _, rfl⟩,
        by rw [div_eq_mul_inv, DihedralGroup.inv_sr]⟩
    · exact Or.inr ⟨_, mem_dihedralRotSubset_iff.mpr ⟨hb, _, rfl⟩,
        _, mem_dihedralFlipSubset_iff.mpr ⟨ha, _, rfl⟩, (dihedral_flip_div_rot _ _).symm⟩
    · exact Or.inl (Or.inr ⟨_, mem_dihedralFlipSubset_iff.mpr ⟨ha, _, rfl⟩,
        _, mem_dihedralFlipSubset_iff.mpr ⟨hb, _, rfl⟩,
        by rw [div_eq_mul_inv, DihedralGroup.inv_sr]⟩)
  · rintro ((⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | ⟨a, ha, b, hb, rfl⟩)
    · exact ⟨a, (mem_dihedralRotSubset_iff.mp ha).1, b, (mem_dihedralRotSubset_iff.mp hb).1, rfl⟩
    · exact ⟨a, (mem_dihedralFlipSubset_iff.mp ha).1, b, (mem_dihedralFlipSubset_iff.mp hb).1,
        by rw [div_eq_mul_inv, dihedral_flip_inv_eq hb]⟩
    · exact ⟨a, (mem_dihedralRotSubset_iff.mp ha).1, b, (mem_dihedralFlipSubset_iff.mp hb).1,
        by rw [div_eq_mul_inv, dihedral_flip_inv_eq hb]⟩

/-- **Miller--Vissuet Conjecture** for `DihedralGroup n` (`n ≥ 3`). -/
abbrev MillerVissuetConjecture : Prop := DihedralGroup.MillerVissuetConjecture

/-- **Haviland--Miller--Vissuet Cardinality Conjecture** for `S_{2n, m}`. -/
abbrev HavilandCardConjecture : Prop := DihedralGroup.HavilandCardConjecture

/-- **Generalized Dihedral MSTD Conjecture**. -/
abbrev GenDihMSTDConjecture.{u} : Prop := GeneralizedDihedral.MSTDConjecture.{u}

/-- **Cardinality-Stratified Generalized Dihedral MSTD Conjecture** for `S_{D, m}`. -/
abbrev GenDihCardMSTDConjecture.{u} : Prop := GeneralizedDihedral.CardMSTDConjecture.{u}

/-- Characterization of `HavilandCardConjecture` in terms of `dihedralCardSubsets`. -/
theorem havilandCardConjecture_iff_dihedralCardSubsets :
    HavilandCardConjecture ↔
      ∀ n m : ℕ, [NeZero n] → 3 ≤ n → m ≤ 2 * n →
        #((dihedralCardSubsets n m).filter Finset.IsDivDominant) ≤
          #((dihedralCardSubsets n m).filter Finset.IsMulDominant) := by
  rw [HavilandCardConjecture, DihedralGroup.havilandCardConjecture_iff]
  constructor
  · intro h n m _ hn hm
    simp only [dihedralCardSubsets_def]
    rw [← Group.divDominantCardCount_eq_card_filter, ← Group.mulDominantCardCount_eq_card_filter]
    exact h n m hn hm
  · intro h n m hn hm
    have hnz : NeZero n := ⟨by omega⟩
    rw [Group.divDominantCardCount_eq_card_filter, Group.mulDominantCardCount_eq_card_filter]
    simpa only [dihedralCardSubsets_def] using h n m hn hm

/-- Characterization of `GenDihCardMSTDConjecture` in terms of `genDihCardSubsets`. -/
theorem genDihCardMSTDConjecture_iff_genDihCardSubsets.{u} :
    GenDihCardMSTDConjecture.{u} ↔
      ∀ (G : Type u) [CommGroup G] [Fintype G] [DecidableEq G] (m : ℕ),
        m ≤ 2 * Fintype.card G →
          #((genDihCardSubsets G m).filter Finset.IsDivDominant) ≤
            #((genDihCardSubsets G m).filter Finset.IsMulDominant) := by
  rw [GenDihCardMSTDConjecture, GeneralizedDihedral.cardMSTDConjecture_iff]
  constructor
  · intro h G _ _ _ m hm
    simp only [genDihCardSubsets_def]
    rw [← Group.divDominantCardCount_eq_card_filter, ← Group.mulDominantCardCount_eq_card_filter]
    exact h G m hm
  · intro h G _ _ m hm
    classical
    rw [Group.divDominantCardCount_eq_card_filter, Group.mulDominantCardCount_eq_card_filter]
    simpa only [genDihCardSubsets_def] using h G m hm

/-- `GeneralizedDihedral.MSTDConjecture.{0}` implies `DihedralGroup.MillerVissuetConjecture`. -/
theorem genDihMSTDConjecture_implies_millerVissuetConjecture :
    GenDihMSTDConjecture.{0} → MillerVissuetConjecture := by
  rw [GenDihMSTDConjecture, GeneralizedDihedral.mstdConjecture_iff,
    MillerVissuetConjecture, DihedralGroup.millerVissuetConjecture_iff]
  intro hconj n hn
  have hnz : NeZero n := ⟨by omega⟩
  have hord : orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hlt := hconj (Multiplicative (ZMod n)) ⟨Multiplicative.ofAdd (1 : ZMod n), by omega⟩
  rwa [Group.divDominantCount_congr (GeneralizedDihedral.mulEquivDihedralGroup n),
    Group.mulDominantCount_congr (GeneralizedDihedral.mulEquivDihedralGroup n)] at hlt

/-- `GenDihCardMSTDConjecture.{0}` implies `HavilandCardConjecture`. -/
theorem genDihCardMSTDConjecture_implies_havilandCardConjecture :
    GenDihCardMSTDConjecture.{0} → HavilandCardConjecture :=
  GeneralizedDihedral.cardMSTDConjecture_implies_havilandCardConjecture

/-- Preliminary `> n/2` lemma for `DihedralGroup n`: if more than `n / 2` rotations or more than
`n / 2` flips belong to `A`, then `A` cannot be MDTS (`IsDivDominant`). -/
theorem not_isDivDominant_dihedral_of_half_lt {n : ℕ} [NeZero n]
    {A : Finset (DihedralGroup n)}
    (hA : n < 2 * #(Finset.univ.filter fun i : ZMod n ↦ DihedralGroup.r i ∈ A) ∨
      n < 2 * #(Finset.univ.filter fun i : ZMod n ↦ DihedralGroup.sr i ∈ A)) :
    ¬ A.IsDivDominant := by
  classical
  let e := (GeneralizedDihedral.mulEquivDihedralGroup n).symm
  let B := A.map e.toEmbedding
  have hrot : #(GeneralizedDihedral.rotPart B) =
      #(Finset.univ.filter fun i : ZMod n ↦ DihedralGroup.r i ∈ A) :=
    Finset.card_bij (fun g _ ↦ Multiplicative.toAdd g)
      (fun g hg ↦ by
        obtain ⟨x, hxA, hxe⟩ := Finset.mem_map.mp (GeneralizedDihedral.mem_rotPart_iff.mp hg)
        have hxf : x = DihedralGroup.r (Multiplicative.toAdd g) := by
          simpa [e] using congrArg (GeneralizedDihedral.mulEquivDihedralGroup n) hxe
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxf ▸ hxA⟩)
      (fun _ _ _ _ h ↦ Multiplicative.toAdd.injective h)
      (fun i hi ↦ ⟨Multiplicative.ofAdd i, GeneralizedDihedral.mem_rotPart_iff.mpr
        (Finset.mem_map.mpr ⟨DihedralGroup.r i, (Finset.mem_filter.mp hi).2, by simp [e]⟩),
        by simp⟩)
  have hrefl : #(GeneralizedDihedral.reflPart B) =
      #(Finset.univ.filter fun i : ZMod n ↦ DihedralGroup.sr i ∈ A) :=
    Finset.card_bij (fun g _ ↦ -Multiplicative.toAdd g)
      (fun g hg ↦ by
        obtain ⟨x, hxA, hxe⟩ := Finset.mem_map.mp (GeneralizedDihedral.mem_reflPart_iff.mp hg)
        have hxf : x = DihedralGroup.sr (-Multiplicative.toAdd g) := by
          simpa [e] using congrArg (GeneralizedDihedral.mulEquivDihedralGroup n) hxe
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxf ▸ hxA⟩)
      (fun _ _ _ _ h ↦ Multiplicative.toAdd.injective (neg_injective h))
      (fun i hi ↦ ⟨Multiplicative.ofAdd (-i), GeneralizedDihedral.mem_reflPart_iff.mpr
        (Finset.mem_map.mpr ⟨DihedralGroup.sr i, (Finset.mem_filter.mp hi).2, by simp [e]⟩),
        by simp⟩)
  have hcardG : Fintype.card (Multiplicative (ZMod n)) = n := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hnot : ¬ B.IsDivDominant := GeneralizedDihedral.not_isDivDominant_of_half_lt (by
    rw [hcardG, hrot, hrefl]; rcases hA with hR | hF <;> omega)
  rwa [Finset.isDivDominant_map_mulEquiv e A] at hnot

/-- Every `m`-element subset of `DihedralGroup n` with `n < m` is balanced and covers `univ`. -/
theorem dihedralCardSubsets_isMulDivBalanced_of_lt {n m : ℕ} [NeZero n] (hm : n < m)
    {A : Finset (DihedralGroup n)} (hA : A ∈ dihedralCardSubsets n m) :
    A * A = Finset.univ ∧ A / A = Finset.univ ∧ A.IsMulDivBalanced := by
  have hcard : Fintype.card (DihedralGroup n) < 2 * #A := by
    rw [DihedralGroup.card, mem_dihedralCardSubsets_iff.mp hA]; omega
  exact ⟨Finset.mul_self_eq_univ_of_card_lt_two_mul hcard,
    Finset.div_self_eq_univ_of_card_lt_two_mul hcard,
    Finset.isMulDivBalanced_of_card_lt_two_mul hcard⟩

/-- When `n < m`, `divDominantCardCount (DihedralGroup n) m ≤ mulDominantCardCount ...`. -/
theorem havilandCardConjecture_of_lt {n m : ℕ} [NeZero n] (hm : n < m) :
    Group.divDominantCardCount (DihedralGroup n) m ≤
      Group.mulDominantCardCount (DihedralGroup n) m := by
  rw [DihedralGroup.divDominantCardCount_eq_zero_of_lt hm]; exact Nat.zero_le _

end Section1

/-! ### 2. Section 2.2: Large Subsets of Generalized Dihedral Groups -/

section LargeSubsets

variable {G : Type*} [CommGroup G] [Fintype G]

/-- If `max |R| |F| > |G| / 2`, then both `A * A` and `A / A` contain `rotSubgroup`. -/
theorem rotSubgroup_subset_of_half_lt [DecidableEq G] {A : Finset (GeneralizedDihedral G)}
    (hA : Fintype.card G <
      2 * max #(GeneralizedDihedral.rotPart A) #(GeneralizedDihedral.reflPart A)) :
    (GeneralizedDihedral.rotSubgroup (G := G) : Set (GeneralizedDihedral G)) ⊆
        ((A * A : Finset _) : Set _) ∧
      (GeneralizedDihedral.rotSubgroup (G := G) : Set (GeneralizedDihedral G)) ⊆
        ((A / A : Finset _) : Set _) :=
  ⟨GeneralizedDihedral.rotSubgroup_subset_mul_self_of_half_lt hA,
    GeneralizedDihedral.rotSubgroup_subset_div_self_of_half_lt hA⟩

/-- If `max |R| |F| > |G| / 2`, then `A ⊆ GeneralizedDihedral G` cannot be MDTS. -/
theorem not_isDivDominant_genDih_of_half_lt [DecidableEq G] {A : Finset (GeneralizedDihedral G)}
    (hA : Fintype.card G <
      2 * max #(GeneralizedDihedral.rotPart A) #(GeneralizedDihedral.reflPart A)) :
    ¬ A.IsDivDominant :=
  GeneralizedDihedral.not_isDivDominant_of_half_lt hA

/-- If `|A| > |G|`, then `A * A = Finset.univ`, `A / A = Finset.univ`, and `A` is balanced. -/
theorem mul_self_eq_div_self_eq_univ_of_card_gt [DecidableEq G]
    {A : Finset (GeneralizedDihedral G)} (hA : Fintype.card G < #A) :
    A * A = Finset.univ ∧ A / A = Finset.univ ∧ A.IsMulDivBalanced :=
  ⟨GeneralizedDihedral.mul_self_eq_univ_of_half_lt_card hA,
    GeneralizedDihedral.div_self_eq_univ_of_half_lt_card hA,
    GeneralizedDihedral.isMulDivBalanced_of_half_lt_card hA⟩

/-- For `|G| < m`, no `m`-element subset of `GeneralizedDihedral G` is MDTS. -/
theorem genDih_divDominantCardCount_eq_zero_of_lt {m : ℕ} (hm : Fintype.card G < m) :
    Group.divDominantCardCount (GeneralizedDihedral G) m = 0 :=
  GeneralizedDihedral.divDominantCardCount_eq_zero_of_lt G hm

end LargeSubsets

/-! ### 3. Section 2.1 & Appendix A: Small Subsets (`m = 2, 3`) -/

section SmallSubsets

private def rotIdx {n : ℕ} [NeZero n] (A : Finset (DihedralGroup n)) : Finset (ZMod n) :=
  Finset.univ.filter fun i : ZMod n ↦ DihedralGroup.r i ∈ A

private def flipIdx {n : ℕ} [NeZero n] (A : Finset (DihedralGroup n)) : Finset (ZMod n) :=
  Finset.univ.filter fun i : ZMod n ↦ DihedralGroup.sr i ∈ A

private lemma r_inj {n : ℕ} : Function.Injective (DihedralGroup.r (n := n)) :=
  fun _ _ h ↦ by cases h; rfl

private lemma sr_inj {n : ℕ} : Function.Injective (DihedralGroup.sr (n := n)) :=
  fun _ _ h ↦ by cases h; rfl

private lemma r_ne_sr {n : ℕ} (i j : ZMod n) : DihedralGroup.r i ≠ DihedralGroup.sr j :=
  fun h ↦ by cases h

private lemma sr_ne_r {n : ℕ} (i j : ZMod n) : DihedralGroup.sr i ≠ DihedralGroup.r j :=
  fun h ↦ by cases h

private lemma zmod_val_natCast_lt {n a : ℕ} (ha : a < n) :
    ((a : ℕ) : ZMod n).val = a := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha]

private lemma eq_image_r_union_image_sr {n : ℕ} [NeZero n] (A : Finset (DihedralGroup n)) :
    (rotIdx A).image DihedralGroup.r ∪ (flipIdx A).image DihedralGroup.sr = A := by
  ext x; cases x <;> simp [rotIdx, flipIdx]

private lemma card_eq_card_rotIdx_add_card_flipIdx {n : ℕ} [NeZero n]
    (A : Finset (DihedralGroup n)) : #A = #(rotIdx A) + #(flipIdx A) := by
  have hdisj : Disjoint ((rotIdx A).image DihedralGroup.r) ((flipIdx A).image DihedralGroup.sr) :=
    Finset.disjoint_left.mpr (by simp)
  conv_lhs => rw [← eq_image_r_union_image_sr A]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ r_inj,
    Finset.card_image_of_injective _ sr_inj]

private lemma isMulDivBalanced_of_image_sr {n : ℕ} (F : Finset (ZMod n)) :
    (F.image DihedralGroup.sr).IsMulDivBalanced := by
  have hEq : F.image DihedralGroup.sr * F.image DihedralGroup.sr =
      F.image DihedralGroup.sr / F.image DihedralGroup.sr := by
    ext z; simp only [Finset.mem_mul, Finset.mem_div, Finset.mem_image]
    constructor <;> rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩ <;>
      exact ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, by rw [div_eq_mul_inv, DihedralGroup.inv_sr]⟩
  rw [Finset.isMulDivBalanced_iff, hEq]

private lemma isMulDivBalanced_of_image_r {n : ℕ} (R : Finset (ZMod n)) (hR : #R ≤ 2) :
    (R.image DihedralGroup.r).IsMulDivBalanced := by
  let φ : Multiplicative (ZMod n) →* DihedralGroup n :=
    { toFun := fun x ↦ DihedralGroup.r (Multiplicative.toAdd x)
      map_one' := rfl, map_mul' := fun _ _ ↦ (DihedralGroup.r_mul_r _ _).symm }
  have hφ : Function.Injective φ := fun _ _ h ↦ Multiplicative.toAdd.injective (r_inj h)
  let R' := R.map Multiplicative.ofAdd.toEmbedding
  have hbal := Finset.isMulDivBalanced_of_card_le_two (show #R' ≤ 2 by simpa [R'] using hR)
  have himg : R'.image φ = R.image DihedralGroup.r := by
    ext x; simp only [R', Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨Multiplicative.ofAdd a, ⟨a, ha, rfl⟩, rfl⟩
  rw [← himg, Finset.isMulDivBalanced_iff, ← Finset.image_mul φ, ← Finset.image_div φ,
    Finset.card_image_of_injective _ hφ, Finset.card_image_of_injective _ hφ]
  exact Finset.isMulDivBalanced_iff.mp hbal

private lemma div_subset_mul_one_rot_one_flip {n : ℕ} (i j : ZMod n) :
    ({DihedralGroup.r i, DihedralGroup.sr j} : Finset (DihedralGroup n)) /
        {DihedralGroup.r i, DihedralGroup.sr j} ⊆
      {DihedralGroup.r i, DihedralGroup.sr j} * {DihedralGroup.r i, DihedralGroup.sr j} := by
  intro z hz; simp only [Finset.mem_div, Finset.mem_insert, Finset.mem_singleton] at hz
  simp only [Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton]
  rcases hz with ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩
  · exact ⟨_, Or.inr rfl, _, Or.inr rfl, by
      rw [div_eq_mul_inv, DihedralGroup.inv_r, DihedralGroup.r_mul_r, add_neg_cancel,
        DihedralGroup.sr_mul_sr, sub_self]⟩
  · exact ⟨_, Or.inl rfl, _, Or.inr rfl, by rw [div_eq_mul_inv, DihedralGroup.inv_sr]⟩
  · exact ⟨_, Or.inl rfl, _, Or.inr rfl, by
      rw [div_eq_mul_inv, DihedralGroup.inv_r, DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr,
        sub_eq_add_neg]⟩
  · exact ⟨_, Or.inr rfl, _, Or.inr rfl, by rw [div_eq_mul_inv, DihedralGroup.inv_sr]⟩

/-- Every `2`-element subset of `DihedralGroup n` (`n ≥ 1`) is not MDTS (`¬ A.IsDivDominant`). -/
theorem dihedralCardSubsets_two_not_isDivDominant {n : ℕ} [NeZero n]
    {A : Finset (DihedralGroup n)} (hA : A ∈ dihedralCardSubsets n 2) :
    ¬ A.IsDivDominant := by
  have hsum : #(rotIdx A) + #(flipIdx A) = 2 := by
    rw [← card_eq_card_rotIdx_add_card_flipIdx A, mem_dihedralCardSubsets_iff.mp hA]
  rcases (by omega : #(flipIdx A) = 0 ∨ #(flipIdx A) = 1 ∨ #(flipIdx A) = 2) with hF0 | hF1 | hF2
  · have hA_eq : A = (rotIdx A).image DihedralGroup.r := by
      conv_lhs => rw [← eq_image_r_union_image_sr A]
      rw [Finset.card_eq_zero.mp hF0, Finset.image_empty, Finset.union_empty]
    exact fun hd ↦ hd.not_isMulDivBalanced
      (hA_eq ▸ isMulDivBalanced_of_image_r (rotIdx A) (by omega))
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : #(rotIdx A) = 1)
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hF1
    have hA_eq : A = {DihedralGroup.r i, DihedralGroup.sr j} := by
      conv_lhs => rw [← eq_image_r_union_image_sr A, hi, hj]; simp
    rw [hA_eq, Finset.isDivDominant_iff, not_lt]
    exact Finset.card_le_card (div_subset_mul_one_rot_one_flip i j)
  · have hA_eq : A = (flipIdx A).image DihedralGroup.sr := by
      conv_lhs => rw [← eq_image_r_union_image_sr A]
      rw [Finset.card_eq_zero.mp (by omega : #(rotIdx A) = 0), Finset.image_empty,
        Finset.empty_union]
    exact fun hd ↦ hd.not_isMulDivBalanced (hA_eq ▸ isMulDivBalanced_of_image_sr (flipIdx A))

/-- **Lemma `S2n2`**: for `3 ≤ n`, `DihedralGroup n` has strictly more MSTD subsets of size `2`
than MDTS subsets of size `2`. -/
theorem divDominantCardCount_lt_mulDominantCardCount_two {n : ℕ} (hn : 3 ≤ n) :
    Group.divDominantCardCount (DihedralGroup n) 2 <
      Group.mulDominantCardCount (DihedralGroup n) 2 := by
  have hnz : NeZero n := ⟨by omega⟩
  rw [Group.divDominantCardCount_eq_card_filter, Group.mulDominantCardCount_eq_card_filter]
  have hdiv0 :
      #(((Finset.univ : Finset (DihedralGroup n)).powersetCard 2).filter Finset.IsDivDominant) =
        0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun A hA ↦ dihedralCardSubsets_two_not_isDivDominant
      (by simpa [dihedralCardSubsets_def] using hA)
  rw [hdiv0, Finset.card_pos]
  let A : Finset (DihedralGroup n) := {DihedralGroup.r 1, DihedralGroup.sr 0}
  have htwo_ne : ((2 : ℕ) : ZMod n) ≠ 0 := fun h0 ↦ by
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_zero, zmod_val_natCast_lt (by omega)] at hv; omega
  have hmem_mul : DihedralGroup.r ((2 : ℕ) : ZMod n) ∈ A * A :=
    Finset.mem_mul.mpr ⟨DihedralGroup.r 1, Finset.mem_insert_self _ _, DihedralGroup.r 1,
      Finset.mem_insert_self _ _, by rw [DihedralGroup.r_mul_r]; norm_num⟩
  have hnotmem_div : DihedralGroup.r ((2 : ℕ) : ZMod n) ∉ A / A := by
    intro hmem; simp only [A, Finset.mem_div, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with ⟨a, rfl | rfl, b, rfl | rfl, hab⟩ <;>
      simp only [div_self', div_eq_mul_inv, DihedralGroup.inv_sr, DihedralGroup.inv_r,
        DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at hab
    · exact htwo_ne (r_inj hab).symm
    · exact sr_ne_r _ _ hab
    · exact sr_ne_r _ _ hab
    · exact htwo_ne (r_inj hab).symm
  exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ A, Finset.card_pair (r_ne_sr 1 0)⟩,
    Finset.isMulDominant_iff.mpr (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨div_subset_mul_one_rot_one_flip 1 0, fun heq ↦ hnotmem_div (heq ▸ hmem_mul)⟩))⟩⟩

private lemma two_rots_one_flip_not_isDivDominant {n : ℕ} [NeZero n] (i j k : ZMod n)
    (hij : i ≠ j) :
    ¬ ({DihedralGroup.r i, DihedralGroup.r j, DihedralGroup.sr k} :
        Finset (DihedralGroup n)).IsDivDominant := by
  let A : Finset (DihedralGroup n) := {DihedralGroup.r i, DihedralGroup.r j, DihedralGroup.sr k}
  have hrefl_le : #(flipIdx (A / A)) ≤ #(flipIdx (A * A)) := by
    refine Finset.card_le_card fun x hx ↦ ?_
    simp only [flipIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    simp only [A, Finset.mem_div, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨a, rfl | rfl | rfl, b, rfl | rfl | rfl, hab⟩ <;>
      simp only [div_self', div_eq_mul_inv, DihedralGroup.inv_r, DihedralGroup.inv_sr,
        DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at hab <;>
      try exact absurd hab (r_ne_sr _ _)
    · exact Finset.mem_mul.mpr ⟨DihedralGroup.r i, by simp [A], DihedralGroup.sr k, by simp [A],
        by simpa [DihedralGroup.r_mul_sr] using hab⟩
    · exact Finset.mem_mul.mpr ⟨DihedralGroup.r j, by simp [A], DihedralGroup.sr k, by simp [A],
        by simpa [DihedralGroup.r_mul_sr] using hab⟩
    · exact Finset.mem_mul.mpr ⟨DihedralGroup.r i, by simp [A], DihedralGroup.sr k, by simp [A],
        by rw [← hab, DihedralGroup.r_mul_sr, sub_eq_add_neg]⟩
    · exact Finset.mem_mul.mpr ⟨DihedralGroup.r j, by simp [A], DihedralGroup.sr k, by simp [A],
        by rw [← hab, DihedralGroup.r_mul_sr, sub_eq_add_neg]⟩
  have hrot_sub_div : rotIdx (A / A) ⊆ {0, i - j, j - i} := by
    intro x hx; simp only [rotIdx, Finset.mem_filter, Finset.mem_univ, true_and, A, Finset.mem_div,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨a, rfl | rfl | rfl, b, rfl | rfl | rfl, hab⟩ <;>
      simp only [div_self', div_eq_mul_inv, DihedralGroup.inv_r, DihedralGroup.inv_sr,
        DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at hab <;>
      try exact absurd hab (sr_ne_r _ _)
    all_goals simp [r_inj hab.symm, sub_eq_add_neg]
  have hmem_mul : ∀ x ∈ ({i + j, i + i, j + j} : Finset (ZMod n)), x ∈ rotIdx (A * A) := by
    intro x hx; simp only [rotIdx, Finset.mem_filter, Finset.mem_univ, true_and, A, Finset.mem_mul,
      Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact ⟨_, Or.inl rfl, _, Or.inr (Or.inl rfl), (DihedralGroup.r_mul_r i j).symm⟩
    · exact ⟨_, Or.inl rfl, _, Or.inl rfl, (DihedralGroup.r_mul_r i i).symm⟩
    · exact ⟨_, Or.inr (Or.inl rfl), _, Or.inr (Or.inl rfl), (DihedralGroup.r_mul_r j j).symm⟩
  have hne1 : i + j ≠ i + i := fun h ↦ hij (add_left_cancel h).symm
  have hne2 : i + j ≠ j + j := fun h ↦ hij (add_right_cancel h)
  have hrot_le : #(rotIdx (A / A)) ≤ #(rotIdx (A * A)) := by
    by_cases h2 : i + i = j + j
    · have hdiff : i - j = j - i := by
        calc i - j = (i + i) - i - j := by abel
          _ = (j + j) - i - j := by rw [h2]
          _ = j - i := by abel
      have hdiv_le := (Finset.card_le_card fun x hx ↦
        by simpa [hdiff] using hrot_sub_div hx).trans Finset.card_le_two
      have hmul_ge : 2 ≤ #(rotIdx (A * A)) := by
        rw [← Finset.card_pair hne1]
        exact Finset.card_le_card fun x hx ↦ hmem_mul x (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp)
      omega
    · have hdiv_le := (Finset.card_le_card hrot_sub_div).trans Finset.card_le_three
      have hcard3 : #({i + j, i + i, j + j} : Finset (ZMod n)) = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair h2]
      have hmul_ge := hcard3 ▸ Finset.card_le_card hmem_mul
      omega
  rw [Finset.isDivDominant_iff, not_lt, card_eq_card_rotIdx_add_card_flipIdx (A / A),
    card_eq_card_rotIdx_add_card_flipIdx (A * A)]
  omega

private lemma one_rot_two_flips_div_eq {n : ℕ} (i j k : ZMod n) :
    ({DihedralGroup.r i, DihedralGroup.sr j, DihedralGroup.sr k} : Finset (DihedralGroup n)) /
        {DihedralGroup.r i, DihedralGroup.sr j, DihedralGroup.sr k} =
      {DihedralGroup.r 0, DihedralGroup.r (k - j), DihedralGroup.r (j - k),
        DihedralGroup.sr (j - i), DihedralGroup.sr (k - i)} := by
  ext z; simp only [Finset.mem_div, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl | rfl | rfl, b, rfl | rfl | rfl, rfl⟩ <;>
      simp [div_eq_mul_inv, DihedralGroup.inv_r, DihedralGroup.inv_sr, sub_eq_add_neg]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, _, Or.inl rfl, by simp⟩
    · exact ⟨_, Or.inr (Or.inl rfl), _, Or.inr (Or.inr rfl),
        by rw [div_eq_mul_inv, DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr]⟩
    · exact ⟨_, Or.inr (Or.inr rfl), _, Or.inr (Or.inl rfl),
        by rw [div_eq_mul_inv, DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr]⟩
    · exact ⟨_, Or.inl rfl, _, Or.inr (Or.inl rfl),
        by rw [div_eq_mul_inv, DihedralGroup.inv_sr, DihedralGroup.r_mul_sr]⟩
    · exact ⟨_, Or.inl rfl, _, Or.inr (Or.inr rfl),
        by rw [div_eq_mul_inv, DihedralGroup.inv_sr, DihedralGroup.r_mul_sr]⟩

private lemma one_rot_two_flips_div_subset_mul {n : ℕ} (i j k : ZMod n) :
    ({DihedralGroup.r i, DihedralGroup.sr j, DihedralGroup.sr k} : Finset (DihedralGroup n)) /
        {DihedralGroup.r i, DihedralGroup.sr j, DihedralGroup.sr k} ⊆
      {DihedralGroup.r i, DihedralGroup.sr j, DihedralGroup.sr k} *
        {DihedralGroup.r i, DihedralGroup.sr j, DihedralGroup.sr k} := by
  intro z hz; rw [one_rot_two_flips_div_eq] at hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  simp only [Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton]
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, Or.inr (Or.inl rfl), _, Or.inr (Or.inl rfl), by simp⟩
  · exact ⟨_, Or.inr (Or.inl rfl), _, Or.inr (Or.inr rfl), DihedralGroup.sr_mul_sr _ _⟩
  · exact ⟨_, Or.inr (Or.inr rfl), _, Or.inr (Or.inl rfl), DihedralGroup.sr_mul_sr _ _⟩
  · exact ⟨_, Or.inl rfl, _, Or.inr (Or.inl rfl), DihedralGroup.r_mul_sr _ _⟩
  · exact ⟨_, Or.inl rfl, _, Or.inr (Or.inr rfl), DihedralGroup.r_mul_sr _ _⟩

/-- Exact characterization of when `{r i, sr j, sr k}` is MSTD (`IsMulDominant`). -/
theorem one_rot_two_flips_isMulDominant_iff {n : ℕ} (i j k : ZMod n) :
    ({DihedralGroup.r i, DihedralGroup.sr j, DihedralGroup.sr k} :
        Finset (DihedralGroup n)).IsMulDominant ↔
      i + i ≠ 0 ∧ ¬ (k - j = j - k ∧ i + i = k - j) := by
  let A : Finset (DihedralGroup n) := {DihedralGroup.r i, DihedralGroup.sr j, DihedralGroup.sr k}
  have hm_iff : A.IsMulDominant ↔ ¬ (A * A ⊆ A / A) := by
    rw [Finset.isMulDominant_iff]
    exact ⟨fun h hmul ↦ by have := Finset.card_le_card hmul; omega,
      fun hnot ↦ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨one_rot_two_flips_div_subset_mul i j k, fun heq ↦ hnot (heq ▸ Finset.Subset.rfl)⟩)⟩
  have hmul_sub_iff : A * A ⊆ A / A ↔ i + i = 0 ∨ (k - j = j - k ∧ i + i = k - j) := by
    constructor
    · intro hmul
      have h1 : DihedralGroup.sr (j + i) ∈ A / A := hmul (Finset.mem_mul.mpr
        ⟨DihedralGroup.sr j, by simp [A], DihedralGroup.r i, by simp [A],
          (DihedralGroup.sr_mul_r j i).symm⟩)
      have h2 : DihedralGroup.sr (k + i) ∈ A / A := hmul (Finset.mem_mul.mpr
        ⟨DihedralGroup.sr k, by simp [A], DihedralGroup.r i, by simp [A],
          (DihedralGroup.sr_mul_r k i).symm⟩)
      rw [one_rot_two_flips_div_eq] at h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h | h | h | h1j | h1k <;> try exact absurd h (sr_ne_r _ _)
      · left; have := sr_inj h1j; calc i + i = (j + i) - (j - i) := by abel
          _ = 0 := by rw [this, sub_self]
      · rcases h2 with h | h | h | h2j | h2k <;> try exact absurd h (sr_ne_r _ _)
        · right
          have hikj : i + i = k - j := by
            calc i + i = (j + i) - (j - i) := by abel
              _ = (k - i) - (j - i) := by rw [sr_inj h1k]
              _ = k - j := by abel
          have hijk : i + i = j - k := by
            calc i + i = (k + i) - (k - i) := by abel
              _ = (j - i) - (k - i) := by rw [sr_inj h2j]
              _ = j - k := by abel
          exact ⟨hikj.symm.trans hijk, hikj⟩
        · left; have := sr_inj h2k; calc i + i = (k + i) - (k - i) := by abel
            _ = 0 := by rw [this, sub_self]
    · rintro (hii | ⟨hkj, hikj⟩) x hx
      · have hi_sub : ∀ x : ZMod n, x + i = x - i := fun x ↦ by
          calc x + i = x + (i + i) - i := by abel
            _ = x - i := by rw [hii, add_zero]
        rw [one_rot_two_flips_div_eq]
        simp only [A, Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with ⟨a, rfl | rfl | rfl, b, rfl | rfl | rfl, rfl⟩ <;>
          simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
            DihedralGroup.sr_mul_sr, hii, hi_sub]
      · have hji : j + i = k - i := by calc j + i = j - i + (i + i) := by abel
          _ = k - i := by rw [hikj]; abel
        have hki : k + i = j - i := by calc k + i = k - i + (i + i) := by abel
          _ = j - i := by rw [hikj, hkj]; abel
        rw [one_rot_two_flips_div_eq]
        simp only [A, Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with ⟨a, rfl | rfl | rfl, b, rfl | rfl | rfl, rfl⟩ <;>
          simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
            DihedralGroup.sr_mul_sr, hikj, hji, hki]
  rw [hm_iff, hmul_sub_iff, not_or]

private lemma card_two_torsion_zmod {n : ℕ} [NeZero n] :
    #(Finset.univ.filter fun i : ZMod n ↦ i + i = 0) = if Even n then 2 else 1 := by
  classical
  have h1 : #(Finset.univ.filter fun i : ZMod n ↦ i + i = 0) =
      #(Finset.univ.filter fun g : Multiplicative (ZMod n) ↦ g ^ 2 = 1) :=
    Finset.card_bij (fun i _ ↦ Multiplicative.ofAdd i)
      (fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [sq, ← ofAdd_add, (Finset.mem_filter.mp hi).2, ofAdd_zero]⟩)
      (fun _ _ _ _ h ↦ Multiplicative.ofAdd.injective h)
      (fun g hg ↦ ⟨Multiplicative.toAdd g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [sq] using congrArg Multiplicative.toAdd (Finset.mem_filter.mp hg).2⟩, by simp⟩)
  rw [h1, ← orderAtMostTwoCount_eq_card_sq_eq_one_dec, orderAtMostTwoCount_zmod n]

private def badFlipPair {n : ℕ} (i : ZMod n) (P : Finset (ZMod n)) : Prop :=
  ∃ j k : ZMod n, P = {j, k} ∧ j ≠ k ∧ k - j = j - k ∧ i + i = k - j

private lemma not_badFlipPair_of_not_dvd_four {n : ℕ} [NeZero n] (hn4 : ¬ (4 ∣ n))
    (i : ZMod n) (P : Finset (ZMod n)) : ¬ badFlipPair i P := by
  rintro ⟨j, k, _, hjk, hsym, hikj⟩
  have hne0 : i + i ≠ 0 := fun h0 ↦ hjk (sub_eq_zero.mp (hikj.symm.trans h0)).symm
  have h4i : n ∣ 4 * i.val := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast
    calc (4 : ZMod n) * (i.val : ZMod n) = (i + i) + (i + i) := by
          rw [ZMod.natCast_zmod_val]; ring
      _ = (k - j) + (j - k) := by rw [hikj, hsym]
      _ = 0 := by ring
  have hn2i : ¬ n ∣ 2 * i.val := fun hdvd ↦ hne0 (by
    have h0 : ((2 * i.val : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0; simpa [two_mul] using h0)
  rcases h4i with ⟨t, ht⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨r, rfl⟩ : Odd m := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | h
      · exact absurd ⟨r, by ring⟩ hn4
      · exact h
    have h2 : 2 * i.val = (2 * r + 1) * t := by linarith
    rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact hn2i ⟨s, by nlinarith⟩
    · have : 2 * i.val = 2 * (2 * r * s + r + s) + 1 := by ring_nf at h2 ⊢; linarith
      omega
  · rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact hn2i ⟨s, by nlinarith⟩
    · have : 4 * i.val = 2 * (2 * m * s + m + s) + 1 := by ring_nf at ht ⊢; linarith
      omega

private lemma card_badFlipPair_dvd_four {n : ℕ} [NeZero n] (hn4 : 4 ∣ n) :
    #(@Finset.filter (ZMod n × Finset (ZMod n)) (fun p ↦ badFlipPair p.1 p.2)
        (Classical.decPred _) ((Finset.univ : Finset (ZMod n)) ×ˢ
          ((Finset.univ : Finset (ZMod n)).powersetCard 2))) = n := by
  classical
  rcases hn4 with ⟨q, hnq⟩
  have hq_pos : 0 < q := by have := NeZero.pos n; omega
  let d : ZMod n := ((2 * q : ℕ) : ZMod n)
  have hd_add : d + d = 0 := by
    dsimp [d]; norm_cast; rw [ZMod.natCast_eq_zero_iff]; exact ⟨1, by omega⟩
  have hd_val : d.val = 2 * q := zmod_val_natCast_lt (by omega)
  have huniq_half : ∀ x : ZMod n, x ≠ 0 → x + x = 0 → x = d := by
    intro x hx0 hxx
    obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp
      (by push_cast; simpa [two_mul] using hxx : ((2 * x.val : ℕ) : ZMod n) = 0)
    have hlt := x.val_lt
    have ht0 : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at ht
      exact hx0 (ZMod.val_injective n (show x.val = (0 : ZMod n).val by rw [ZMod.val_zero]; omega))
    have ht1 : t = 1 := by
      by_contra hne; have hmul := Nat.mul_le_mul_left n (show 2 ≤ t by omega); omega
    rw [ht1, mul_one] at ht
    exact ZMod.val_injective n (show x.val = d.val by omega)
  let I₂ : Finset (ZMod n) := {(q : ZMod n), ((3 * q : ℕ) : ZMod n)}
  have hI₂_mem : ∀ i : ZMod n, i ∈ I₂ ↔ i + i = d := by
    intro i; simp only [I₂, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · dsimp [d]; push_cast; ring
      · dsimp [d]; rw [← Nat.cast_add, show 3 * q + 3 * q = n + 2 * q by omega, Nat.cast_add,
          ZMod.natCast_self, zero_add]
    · intro hii
      have hcast : ((2 * i.val : ℕ) : ZMod n) = d := by
        push_cast; simpa [two_mul, ZMod.natCast_zmod_val] using hii
      have hmod : (2 * i.val) % n = 2 * q := by
        have hv := congrArg ZMod.val hcast; rw [ZMod.val_natCast, hd_val] at hv; exact hv
      have hlt := i.val_lt
      have hcases : i.val = q ∨ i.val = 3 * q := by
        by_cases hlt2 : 2 * i.val < n
        · rw [Nat.mod_eq_of_lt hlt2] at hmod; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
      rcases hcases with h | h
      · left; exact ZMod.val_injective n (by rw [h, zmod_val_natCast_lt (by omega)])
      · right; exact ZMod.val_injective n (by rw [h, zmod_val_natCast_lt (by omega)])
  have hI₂_card : #I₂ = 2 := Finset.card_pair fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [zmod_val_natCast_lt (by omega), zmod_val_natCast_lt (by omega)] at hv; omega
  let mkP : Fin (2 * q) → Finset (ZMod n) :=
    fun a ↦ {((a.1 : ℕ) : ZMod n), ((a.1 + 2 * q : ℕ) : ZMod n)}
  have hmkP_inj : Function.Injective mkP := fun a b hab ↦ by
    have hmem : ((a.1 : ℕ) : ZMod n) ∈ mkP b := hab ▸ Finset.mem_insert_self _ _
    simp only [mkP, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · have hv := congrArg ZMod.val h1
      rw [zmod_val_natCast_lt (by omega), zmod_val_natCast_lt (by omega)] at hv; exact Fin.ext hv
    · have hv := congrArg ZMod.val h2
      rw [zmod_val_natCast_lt (by omega), zmod_val_natCast_lt (by omega)] at hv; omega
  symm
  calc n = #(I₂ ×ˢ (Finset.univ : Finset (Fin (2 * q)))) := by
          rw [Finset.card_product, hI₂_card, Finset.card_univ, Fintype.card_fin]; omega
    _ = #(@Finset.filter (ZMod n × Finset (ZMod n)) (fun p ↦ badFlipPair p.1 p.2)
          (Classical.decPred _) ((Finset.univ : Finset (ZMod n)) ×ˢ
            ((Finset.univ : Finset (ZMod n)).powersetCard 2))) := by
      refine Finset.card_bij (fun p _ ↦ (p.1, mkP p.2)) ?_ ?_ ?_
      · rintro ⟨i, a⟩ hp
        have hiI := (Finset.mem_product.mp hp).1
        have hne : ((a.1 : ℕ) : ZMod n) ≠ ((a.1 + 2 * q : ℕ) : ZMod n) := fun h ↦ by
          have hv := congrArg ZMod.val h
          rw [zmod_val_natCast_lt (by omega), zmod_val_natCast_lt (by omega)] at hv; omega
        have hdiff : ((a.1 + 2 * q : ℕ) : ZMod n) - ((a.1 : ℕ) : ZMod n) = d := by
          dsimp [d]; push_cast; ring
        have hsym : ((a.1 + 2 * q : ℕ) : ZMod n) - ((a.1 : ℕ) : ZMod n) =
            ((a.1 : ℕ) : ZMod n) - ((a.1 + 2 * q : ℕ) : ZMod n) := by
          rw [hdiff]; calc d = d - (d + d) := by rw [hd_add, sub_zero]
            _ = -d := by ring
            _ = _ := by rw [← hdiff]; ring
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩⟩,
          _, _, rfl, hne, hsym, ((hI₂_mem i).mp hiI).trans hdiff.symm⟩
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (congrArg (Prod.fst : ZMod n × Finset (ZMod n) → ZMod n) heq)
          (hmkP_inj (congrArg (Prod.snd : ZMod n × Finset (ZMod n) → Finset (ZMod n)) heq))
      · rintro ⟨i, P⟩ hp
        obtain ⟨j, k, hPeq, hjk, hsym, hikj⟩ := (Finset.mem_filter.mp hp).2
        subst hPeq
        have hd_eq := huniq_half (k - j) (sub_ne_zero.mpr hjk.symm)
          (by calc (k - j) + (k - j) = (k - j) + (j - k) := by rw [hsym]
            _ = 0 := by ring)
        have hk_eq : k = j + d := eq_add_of_sub_eq' hd_eq
        have hj_eq : j = k + d := by calc j = j + (d + d) := by rw [hd_add, add_zero]
          _ = k + d := by rw [← add_assoc, ← hk_eq]
        have hiI : i ∈ I₂ := (hI₂_mem i).mpr (hikj.trans hd_eq)
        have hd2 : (2 : ZMod n) * (q : ZMod n) = d := by dsimp [d]; push_cast; rfl
        by_cases hjlt : j.val < 2 * q
        · refine ⟨(i, ⟨j.val, hjlt⟩), Finset.mem_product.mpr ⟨hiI, Finset.mem_univ _⟩,
            Prod.ext rfl ?_⟩
          dsimp [mkP]; push_cast; rw [ZMod.natCast_zmod_val, hd2, ← hk_eq]
        · have hj_lt := j.val_lt
          have hk_eq' : k = ((j.val - 2 * q : ℕ) : ZMod n) := by
            rw [hk_eq]; dsimp [d]
            have hadd : j + ((2 * q : ℕ) : ZMod n) = ((j.val + 2 * q : ℕ) : ZMod n) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val j]
              rw [Nat.cast_add]
            rw [hadd, show j.val + 2 * q = (j.val - 2 * q) + n by omega, Nat.cast_add,
              ZMod.natCast_self, add_zero]
          have hk_val : k.val = j.val - 2 * q := by rw [hk_eq', zmod_val_natCast_lt (by omega)]
          refine ⟨(i, ⟨k.val, by omega⟩), Finset.mem_product.mpr ⟨hiI, Finset.mem_univ _⟩,
            Prod.ext rfl ?_⟩
          dsimp [mkP]; push_cast; rw [ZMod.natCast_zmod_val, hd2, ← hj_eq, Finset.pair_comm]

/-- Exact count of `2`-flip MSTD subsets of size `3` in `DihedralGroup n` (`n ≥ 1`):
`(n^3 - 2n^2 + n)/2` for `Odd n`, `(n^3 - n^2)/2 - n(n - 1)` for `n % 4 = 2`, and
`(n^3 - n^2)/2 - n(n - 1) - n` for `n % 4 = 0`. -/
theorem dihedralCardSubsets_three_count_mstd_two_flips (n : ℕ) [NeZero n] :
    #((dihedralCardSubsets n 3).filter fun A ↦
        #(Finset.univ.filter fun i : ZMod n ↦ DihedralGroup.sr i ∈ A) = 2 ∧
          A.IsMulDominant) =
      if Odd n then (n ^ 3 - 2 * n ^ 2 + n) / 2
      else if n % 4 = 2 then (n ^ 3 - n ^ 2) / 2 - n * (n - 1)
      else (n ^ 3 - n ^ 2) / 2 - n * (n - 1) - n := by
  classical
  let T₂ := (Finset.univ : Finset (ZMod n)) ×ˢ ((Finset.univ : Finset (ZMod n)).powersetCard 2)
  let mkSet : ZMod n × Finset (ZMod n) → Finset (DihedralGroup n) :=
    fun p ↦ insert (DihedralGroup.r p.1) (p.2.image DihedralGroup.sr)
  have hmk_rot : ∀ p, rotIdx (mkSet p) = {p.1} := fun ⟨i, P⟩ ↦ by
    ext x; simp [mkSet, rotIdx, r_inj.eq_iff]
  have hmk_flip : ∀ p, flipIdx (mkSet p) = p.2 := fun ⟨i, P⟩ ↦ by
    ext x; simp [mkSet, flipIdx, sr_inj.eq_iff]
  have hbij :
      #((dihedralCardSubsets n 3).filter fun A ↦
          #(Finset.univ.filter fun i : ZMod n ↦ DihedralGroup.sr i ∈ A) = 2 ∧ A.IsMulDominant) =
        #(T₂.filter fun p ↦ (mkSet p).IsMulDominant) := by
    symm; refine Finset.card_bij (fun p _ ↦ mkSet p) ?_ ?_ ?_
    · intro ⟨i, P⟩ hp
      have hP2 := (Finset.mem_powersetCard.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2
      have hcard3 : #(mkSet (i, P)) = 3 := by
        dsimp [mkSet]
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ sr_inj, hP2]
      refine Finset.mem_filter.mpr ⟨mem_dihedralCardSubsets_iff.mpr hcard3, ?_,
        (Finset.mem_filter.mp hp).2⟩
      change #(flipIdx (mkSet (i, P))) = 2; rw [hmk_flip]; exact hP2
    · exact fun _ _ _ _ heq ↦ Prod.ext
        (Finset.singleton_injective (by simpa [hmk_rot] using congrArg rotIdx heq))
        (by simpa [hmk_flip] using congrArg flipIdx heq)
    · intro A hA; rw [Finset.mem_filter] at hA
      have hcardA := mem_dihedralCardSubsets_iff.mp hA.1
      have hflip2 : #(flipIdx A) = 2 := hA.2.1
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp
        (by have := card_eq_card_rotIdx_add_card_flipIdx A; omega : #(rotIdx A) = 1)
      have hA_eq : mkSet (i, flipIdx A) = A := by
        dsimp [mkSet]; conv_rhs => rw [← eq_image_r_union_image_sr A]
        rw [hi, Finset.image_singleton, Finset.singleton_union]
      refine ⟨(i, flipIdx A), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hflip2⟩⟩,
        by rw [hA_eq]; exact hA.2.2⟩, hA_eq⟩
  rw [hbij]
  let Bad₁ := T₂.filter fun p ↦ p.1 + p.1 = 0
  let Bad₂ := T₂.filter fun p ↦ badFlipPair p.1 p.2
  have hdisj : Disjoint Bad₁ Bad₂ := Finset.disjoint_left.mpr fun ⟨i, P⟩ h1 h2 ↦ by
    obtain ⟨j, k, _, hjk, _, hikj⟩ := (Finset.mem_filter.mp h2).2
    exact hjk (sub_eq_zero.mp (hikj.symm.trans (Finset.mem_filter.mp h1).2)).symm
  have hpart : T₂.filter (fun p ↦ (mkSet p).IsMulDominant) = T₂ \ (Bad₁ ∪ Bad₂) := by
    ext ⟨i, P⟩; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Bad₁, Bad₂]
    constructor
    · rintro ⟨hp, hm⟩; refine ⟨hp, ?_⟩
      obtain ⟨j, k, hjk, rfl⟩ := Finset.card_eq_two.mp
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
      have hmk_eq : mkSet (i, {j, k}) =
          {DihedralGroup.r i, DihedralGroup.sr j, DihedralGroup.sr k} := by
        simp [mkSet, Finset.image_insert, Finset.image_singleton]
      rw [hmk_eq, one_rot_two_flips_isMulDominant_iff] at hm
      rintro (⟨_, h0⟩ | ⟨_, j', k', hPeq, hjk', hsym, hikj⟩)
      · exact hm.1 h0
      · have hm1 : j' ∈ ({j, k} : Finset (ZMod n)) := hPeq ▸ Finset.mem_insert_self _ _
        have hm2 : k' ∈ ({j, k} : Finset (ZMod n)) :=
          hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
        · exact hjk' rfl
        · exact hm.2 ⟨hsym, hikj⟩
        · exact hm.2 ⟨hsym.symm, hikj.trans hsym⟩
        · exact hjk' rfl
    · rintro ⟨hp, hnot⟩; refine ⟨hp, ?_⟩
      obtain ⟨j, k, hjk, rfl⟩ := Finset.card_eq_two.mp
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
      have hmk_eq : mkSet (i, {j, k}) =
          {DihedralGroup.r i, DihedralGroup.sr j, DihedralGroup.sr k} := by
        simp [mkSet, Finset.image_insert, Finset.image_singleton]
      rw [hmk_eq, one_rot_two_flips_isMulDominant_iff]
      exact ⟨fun h0 ↦ hnot (Or.inl ⟨hp, h0⟩),
        fun ⟨hsym, hikj⟩ ↦ hnot (Or.inr ⟨hp, j, k, rfl, hjk, hsym, hikj⟩)⟩
  have hcard_T₂ : #T₂ = n * n.choose 2 := by
    dsimp [T₂]; rw [Finset.card_product, Finset.card_univ, ZMod.card, Finset.card_powersetCard,
      Finset.card_univ, ZMod.card]
  have hBad₁_eq : Bad₁ = (Finset.univ.filter fun i : ZMod n ↦ i + i = 0) ×ˢ
      ((Finset.univ : Finset (ZMod n)).powersetCard 2) := by
    ext ⟨i, P⟩; simp only [Bad₁, T₂, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and]; tauto
  have hcard_Bad₁ : #Bad₁ = (if Even n then 2 else 1) * n.choose 2 := by
    rw [hBad₁_eq, Finset.card_product, card_two_torsion_zmod, Finset.card_powersetCard,
      Finset.card_univ, ZMod.card]
  rcases (even_iff_two_dvd.mp (Nat.even_mul_pred_self n)) with ⟨t, ht⟩
  have hch2 : n.choose 2 = t := by
    rw [Nat.choose_two_right, ht, Nat.mul_div_cancel_left _ (by decide)]
  have hn_pos : 0 < n := NeZero.pos n
  have hhalf3 : (n ^ 3 - n ^ 2) / 2 = n * t := by
    have hpow : n ^ 3 - n ^ 2 = 2 * (n * t) := by
      zify [show n ^ 2 ≤ n ^ 3 by nlinarith]
      have htz : (n : ℤ) * ((n : ℤ) - 1) = 2 * (t : ℤ) := by
        zify [show 1 ≤ n by omega] at ht; exact ht
      linear_combination (n : ℤ) * htz
    rw [hpow, Nat.mul_div_cancel_left _ (by decide)]
  rw [hpart, Finset.card_sdiff_of_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.card_union_of_disjoint hdisj, hcard_T₂, hcard_Bad₁, hch2]
  by_cases hodd : Odd n
  · have hneven : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    have hBad₂ : #Bad₂ = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun p _ ↦ not_badFlipPair_of_not_dvd_four (by rcases hodd with ⟨m, rfl⟩; omega) p.1 p.2
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h, ite_eq_right_iff.mpr fun h ↦ absurd h hneven,
      hBad₂, one_mul, add_zero]
    rcases eq_or_ne n 1 with rfl | hn1
    · have ht0 : t = 0 := by omega
      subst ht0; norm_num
    · have hn3 : 3 ≤ n := by rcases hodd with ⟨m, rfl⟩; omega
      have hpow : n ^ 3 - 2 * n ^ 2 + n = 2 * ((n - 1) * t) := by
        zify [show 2 * n ^ 2 ≤ n ^ 3 by nlinarith, show 1 ≤ n by omega]
        have htz : (n : ℤ) * ((n : ℤ) - 1) = 2 * (t : ℤ) := by
          zify [show 1 ≤ n by omega] at ht; exact ht
        linear_combination ((n : ℤ) - 1) * htz
      rw [hpow, Nat.mul_div_cancel_left _ (by decide)]
      cases n with | zero => omega | succ k => simp [Nat.add_mul]
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd, ite_eq_left_iff.mpr fun h ↦ absurd heven h,
      hhalf3, ht]
    by_cases hmod : n % 4 = 2
    · have hBad₂ : #Bad₂ = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun p _ ↦ not_badFlipPair_of_not_dvd_four (by omega) p.1 p.2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h, hBad₂, add_zero]
    · have hn4 : 4 ∣ n := by rcases heven with ⟨m, rfl⟩; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod, card_badFlipPair_dvd_four hn4]; omega

/-- Counterexample to the odd-`n` formula in Appendix A (`eq:m3k2mstd`): at `n = 3`, the
exact `2`-flip MSTD count is `6`, whereas `(3 ^ 3 - 3 ^ 2) / 2 = 9`. -/
theorem eq_m3k2mstd_odd_counterexample :
    #((dihedralCardSubsets 3 3).filter fun A ↦
        #(Finset.univ.filter fun i : ZMod 3 ↦ DihedralGroup.sr i ∈ A) = 2 ∧
          A.IsMulDominant) = 6 ∧
      (6 : ℕ) ≠ (3 ^ 3 - 3 ^ 2) / 2 := by
  have h := dihedralCardSubsets_three_count_mstd_two_flips 3
  rw [ite_eq_left_iff.mpr fun h' ↦ absurd (by decide : Odd 3) h'] at h
  norm_num at h
  exact ⟨h, by decide⟩

/-- **Lemma `S2n3`**: for `3 ≤ n`, `DihedralGroup n` has strictly more MSTD subsets of size `3`
than MDTS subsets of size `3`. -/
theorem divDominantCardCount_lt_mulDominantCardCount_three {n : ℕ} (hn : 3 ≤ n) :
    Group.divDominantCardCount (DihedralGroup n) 3 <
      Group.mulDominantCardCount (DihedralGroup n) 3 := by
  have hnz : NeZero n := ⟨by omega⟩
  rw [Group.divDominantCardCount_eq_card_filter, Group.mulDominantCardCount_eq_card_filter]
  let threeRots := (dihedralCardSubsets n 3).filter fun A ↦ #(flipIdx A) = 0
  have hdiv_sub :
      ((Finset.univ : Finset (DihedralGroup n)).powersetCard 3).filter Finset.IsDivDominant ⊆
        threeRots := by
    intro A hA; rw [Finset.mem_filter] at hA
    have hA_mem : A ∈ dihedralCardSubsets n 3 := by simpa [dihedralCardSubsets_def] using hA.1
    have hsum : #(rotIdx A) + #(flipIdx A) = 3 := by
      rw [← card_eq_card_rotIdx_add_card_flipIdx A, mem_dihedralCardSubsets_iff.mp hA_mem]
    refine Finset.mem_filter.mpr ⟨hA_mem, ?_⟩
    by_contra hne0
    rcases (by omega : #(flipIdx A) = 1 ∨ #(flipIdx A) = 2 ∨ #(flipIdx A) = 3) with h1 | h2 | h3
    · obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp (by omega : #(rotIdx A) = 2)
      obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp h1
      have hA_eq : A = {DihedralGroup.r i, DihedralGroup.r j, DihedralGroup.sr k} := by
        conv_lhs => rw [← eq_image_r_union_image_sr A, hij_eq, hk_eq]
        rw [Finset.image_insert, Finset.image_singleton, Finset.image_singleton]
        ext x; simp
      exact two_rots_one_flip_not_isDivDominant i j k hij (hA_eq ▸ hA.2)
    · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp (by omega : #(rotIdx A) = 1)
      obtain ⟨j, k, _, hjk_eq⟩ := Finset.card_eq_two.mp h2
      have hA_eq : A = {DihedralGroup.r i, DihedralGroup.sr j, DihedralGroup.sr k} := by
        conv_lhs => rw [← eq_image_r_union_image_sr A, hi_eq, hjk_eq]
        rw [Finset.image_singleton, Finset.image_insert, Finset.image_singleton,
          Finset.singleton_union]
      exact (fun hd ↦ by
        rw [hA_eq, Finset.isDivDominant_iff] at hd
        exact not_le.mpr hd (Finset.card_le_card (one_rot_two_flips_div_subset_mul i j k))) hA.2
    · have hA_eq : A = (flipIdx A).image DihedralGroup.sr := by
        conv_lhs => rw [← eq_image_r_union_image_sr A]
        rw [Finset.card_eq_zero.mp (by omega : #(rotIdx A) = 0), Finset.image_empty,
          Finset.empty_union]
      exact hA.2.not_isMulDivBalanced (hA_eq ▸ isMulDivBalanced_of_image_sr (flipIdx A))
  have hrot_le : #threeRots ≤ n.choose 3 := by
    have hcard_le := Finset.card_le_card_of_injOn
      (rotIdx : Finset (DihedralGroup n) → Finset (ZMod n))
      (s := threeRots) (t := (Finset.univ : Finset (ZMod n)).powersetCard 3)
      (fun A hA ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hA
        have hsum := card_eq_card_rotIdx_add_card_flipIdx A
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by have := mem_dihedralCardSubsets_iff.mp hA.1; omega⟩)
      (fun A hA B hB heq ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hA hB
        have hA_eq : A = (rotIdx A).image DihedralGroup.r := by
          conv_lhs => rw [← eq_image_r_union_image_sr A]
          rw [Finset.card_eq_zero.mp hA.2, Finset.image_empty, Finset.union_empty]
        have hB_eq : B = (rotIdx B).image DihedralGroup.r := by
          conv_lhs => rw [← eq_image_r_union_image_sr B]
          rw [Finset.card_eq_zero.mp hB.2, Finset.image_empty, Finset.union_empty]
        rw [hA_eq, hB_eq, heq])
    simpa [ZMod.card] using hcard_le
  have hdiv_le :
      #(((Finset.univ : Finset (DihedralGroup n)).powersetCard 3).filter Finset.IsDivDominant) ≤
        n.choose 3 :=
    (Finset.card_le_card hdiv_sub).trans hrot_le
  let twoFlipMSTD := (dihedralCardSubsets n 3).filter fun A ↦
    #(Finset.univ.filter fun i : ZMod n ↦ DihedralGroup.sr i ∈ A) = 2 ∧ A.IsMulDominant
  have hmstd_ge : #twoFlipMSTD ≤
      #(((Finset.univ : Finset (DihedralGroup n)).powersetCard 3).filter Finset.IsMulDominant) :=
    Finset.card_le_card fun A hA ↦ by
      rw [Finset.mem_filter] at hA ⊢; exact ⟨by simpa [dihedralCardSubsets_def] using hA.1, hA.2.2⟩
  have hchoose3 : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 3
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at hdesc
    have hfact : Nat.factorial 3 = 6 := by decide
    rw [hfact] at hdesc; linarith
  have hlt_count : n.choose 3 < #twoFlipMSTD := by
    dsimp [twoFlipMSTD]; rw [dihedralCardSubsets_three_count_mstd_two_flips n]
    by_cases hodd : Odd n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h]
      rcases (even_iff_two_dvd.mp (Nat.even_mul_pred_self n)) with ⟨t, ht⟩
      have hdvd2 : 2 ∣ n ^ 3 - 2 * n ^ 2 + n := ⟨(n - 1) * t, by
        zify [show 2 * n ^ 2 ≤ n ^ 3 by nlinarith, show 1 ≤ n by omega]
        have htz : (n : ℤ) * ((n : ℤ) - 1) = 2 * (t : ℤ) := by
          zify [show 1 ≤ n by omega] at ht; exact ht
        linear_combination ((n : ℤ) - 1) * htz⟩
      have hcmp : n * (n - 1) * (n - 2) < 3 * (n ^ 3 - 2 * n ^ 2 + n) := by
        zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 2 * n ^ 2 ≤ n ^ 3 by nlinarith]
        nlinarith
      omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd]
      have heven : Even n := Nat.not_odd_iff_even.mp hodd
      have hdvd2 : 2 ∣ n ^ 3 - n ^ 2 := by
        rcases heven with ⟨m, rfl⟩
        refine ⟨m ^ 2 * (4 * m - 2), ?_⟩
        have hm2 : 2 ≤ m := by omega
        zify [show 2 ≤ 4 * m by omega, show (m + m) ^ 2 ≤ (m + m) ^ 3 by nlinarith]; ring
      by_cases hmod : n % 4 = 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h]
        have hcmp : n * (n - 1) * (n - 2) + 6 * (n * (n - 1)) < 3 * (n ^ 3 - n ^ 2) := by
          zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show n ^ 2 ≤ n ^ 3 by nlinarith]
          nlinarith
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod]
        have hn4 : 4 ≤ n := by rcases heven with ⟨m, rfl⟩; omega
        have hcmp : n * (n - 1) * (n - 2) + 6 * (n * (n - 1)) + 6 * n < 3 * (n ^ 3 - n ^ 2) := by
          zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 4 ≤ n by omega,
            show n ^ 2 ≤ n ^ 3 by nlinarith]
          nlinarith
        omega
  exact hdiv_le.trans_lt (hlt_count.trans_le hmstd_ge)

end SmallSubsets

end Papers.arxiv_2210_00669

end
