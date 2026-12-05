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

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2210_00669.Defs

import Mathlib.Tactic.Ring

/-!
# Cyclic Reduction for Missing Sums and Differences in Dihedral Groups

Formalization of Lemma `lem:missing_dihedral_to_cyclic` (Section 4 of `arXiv:2210.00669`),
reducing the probability that a rotation or flip is absent from $A * A$ or $A / A$ (for uniformly
random $A \in \mathcal{S}_{2n, m}$) to cyclic-group subset probabilities in $\mathbb{Z}_n$.

## Main declarations

* `uniformOn_finset_real_eq`: evaluation of `(uniformOn (s : Set α)).real {a | P a}` as a
  cardinality ratio.
* `prob_card_flips_dihedral`: hypergeometric flip-count probability $\binom{n}{k}\binom{n}{m-k}
  / \binom{2n}{m}$.
* `prob_rot_not_mem_mul_self_dihedral`, `prob_rot_not_mem_div_self_dihedral`,
  `prob_flip_not_mem_mul_self_dihedral`, `prob_flip_not_mem_mul_self_dihedral_sr`,
  `prob_flip_not_mem_div_self_dihedral`, and `prob_flip_not_mem_div_self_dihedral_sr`.
-/

public section

namespace Papers.arxiv_2210_00669

open MeasureTheory ProbabilityTheory
open scoped Finset Pointwise

/-! ### 0. Uniform Measure Ratio Helper -/

section Helpers

/-- Real measure of `{a | P a}` under `ProbabilityTheory.uniformOn (s : Set α)` as a cardinality
ratio. -/
theorem uniformOn_finset_real_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset α) (P : α → Prop) :
    (uniformOn (s : Set α)).real {a | P a} =
      (#(@Finset.filter α P (Classical.decPred _) s) : ℝ) / (#s : ℝ) := by
  classical
  have hinter : (s : Set α) ∩ {a | P a} = ((s.filter P : Finset α) : Set α) := by
    ext a
    simp
  rw [measureReal_def, ← uniformOn_inter_self s.finite_toSet, hinter, uniformOn_apply_finset]
  have hsub : s ∩ s.filter P = s.filter P := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  rw [hsub, ENNReal.toReal_div]
  simp

end Helpers

/-! ### 1. Cyclic Reduction (`lem:missing_dihedral_to_cyclic`) -/

section CyclicReduction

private noncomputable def dihRotIdx {n : ℕ} [NeZero n] (A : Finset (DihedralGroup n)) :
    Finset (ZMod n) :=
  Finset.univ.filter fun j : ZMod n ↦ DihedralGroup.r j ∈ A

private noncomputable def dihFlipMulIdx {n : ℕ} [NeZero n] (A : Finset (DihedralGroup n)) :
    Finset (ZMod n) :=
  Finset.univ.filter fun ℓ : ZMod n ↦ DihedralGroup.r ℓ * DihedralGroup.sr 0 ∈ A

private noncomputable def pairToDihedral {n : ℕ} (R F : Finset (ZMod n)) :
    Finset (DihedralGroup n) :=
  R.image DihedralGroup.r ∪ F.image (fun ℓ ↦ DihedralGroup.r ℓ * DihedralGroup.sr 0)

private lemma r_mul_sr_zero_eq {n : ℕ} (ℓ : ZMod n) :
    DihedralGroup.r ℓ * DihedralGroup.sr 0 = DihedralGroup.sr (-ℓ) := by
  rw [DihedralGroup.r_mul_sr, zero_sub]

private lemma r_mul_sr_zero_inj {n : ℕ} :
    Function.Injective (fun ℓ : ZMod n ↦ DihedralGroup.r ℓ * DihedralGroup.sr 0) := by
  intro a b h
  change DihedralGroup.r a * DihedralGroup.sr 0 = DihedralGroup.r b * DihedralGroup.sr 0 at h
  rw [r_mul_sr_zero_eq, r_mul_sr_zero_eq] at h
  exact neg_injective (DihedralGroup.sr.inj h)

private lemma r_ne_sr {n : ℕ} (a b : ZMod n) : DihedralGroup.r a ≠ DihedralGroup.sr b := by
  rintro ⟨⟩

private lemma sr_ne_r {n : ℕ} (a b : ZMod n) : DihedralGroup.sr a ≠ DihedralGroup.r b := by
  rintro ⟨⟩

private lemma card_dihFlipMulIdx_eq {n : ℕ} [NeZero n] (A : Finset (DihedralGroup n)) :
    #(dihFlipMulIdx A) = #(Finset.univ.filter fun i : ZMod n ↦ DihedralGroup.sr i ∈ A) := by
  refine Finset.card_bij (fun ℓ _ ↦ -ℓ) ?_ ?_ ?_
  · intro ℓ hℓ
    simp only [dihFlipMulIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢
    rwa [← r_mul_sr_zero_eq]
  · intro _ _ _ _ h
    exact neg_injective h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨-i, ?_, neg_neg i⟩
    simp only [dihFlipMulIdx, Finset.mem_filter, Finset.mem_univ, true_and, r_mul_sr_zero_eq,
      neg_neg]
    exact hi

private lemma card_pairToDihedral {n : ℕ} (R F : Finset (ZMod n)) :
    #(pairToDihedral R F) = #R + #F := by
  have hdisj : Disjoint (R.image DihedralGroup.r)
      (F.image (fun ℓ ↦ DihedralGroup.r ℓ * DihedralGroup.sr 0)) := by
    rw [Finset.disjoint_left]
    rintro x hx hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ℓ, _, hℓ⟩ := Finset.mem_image.mp hy
    rw [r_mul_sr_zero_eq] at hℓ
    exact r_ne_sr j (-ℓ) hℓ.symm
  rw [pairToDihedral, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ DihedralGroup.r.inj h),
    Finset.card_image_of_injective _ r_mul_sr_zero_inj]

private lemma dihRotIdx_pairToDihedral {n : ℕ} [NeZero n] (R F : Finset (ZMod n)) :
    dihRotIdx (pairToDihedral R F) = R := by
  ext j
  simp only [dihRotIdx, pairToDihedral, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨a, ha, hae⟩ | ⟨b, _, hbe⟩)
    · exact DihedralGroup.r.inj hae ▸ ha
    · rw [r_mul_sr_zero_eq] at hbe
      exact absurd hbe (sr_ne_r _ _)
  · intro hj
    exact Or.inl ⟨j, hj, rfl⟩

private lemma dihFlipMulIdx_pairToDihedral {n : ℕ} [NeZero n] (R F : Finset (ZMod n)) :
    dihFlipMulIdx (pairToDihedral R F) = F := by
  ext ℓ
  simp only [dihFlipMulIdx, pairToDihedral, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨a, _, hae⟩ | ⟨b, hb, hbe⟩)
    · rw [r_mul_sr_zero_eq] at hae
      exact absurd hae (r_ne_sr _ _)
    · exact r_mul_sr_zero_inj hbe ▸ hb
  · intro hℓ
    exact Or.inr ⟨ℓ, hℓ, rfl⟩

private lemma pairToDihedral_dihRotIdx_dihFlipMulIdx {n : ℕ} [NeZero n]
    (A : Finset (DihedralGroup n)) :
    pairToDihedral (dihRotIdx A) (dihFlipMulIdx A) = A := by
  ext x
  simp only [pairToDihedral, dihRotIdx, dihFlipMulIdx, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  cases x with
  | r j =>
      constructor
      · rintro (⟨a, ha, hae⟩ | ⟨b, _, hb⟩)
        · exact DihedralGroup.r.inj hae ▸ ha
        · rw [r_mul_sr_zero_eq] at hb
          exact absurd hb (sr_ne_r _ _)
      · intro hj
        exact Or.inl ⟨j, hj, rfl⟩
  | sr j =>
      constructor
      · rintro (⟨a, _, ha⟩ | ⟨b, hb, hb'⟩)
        · exact absurd ha (r_ne_sr _ _)
        · exact hb' ▸ hb
      · intro hj
        exact Or.inr ⟨-j, by simpa [r_mul_sr_zero_eq] using hj,
          by rw [r_mul_sr_zero_eq, neg_neg]⟩

private lemma card_dihRotIdx_add_dihFlipMulIdx {n : ℕ} [NeZero n]
    (A : Finset (DihedralGroup n)) :
    #(dihRotIdx A) + #(dihFlipMulIdx A) = #A := by
  calc #(dihRotIdx A) + #(dihFlipMulIdx A)
      = #(pairToDihedral (dihRotIdx A) (dihFlipMulIdx A)) :=
        (card_pairToDihedral _ _).symm
    _ = #A := by rw [pairToDihedral_dihRotIdx_dihFlipMulIdx]

private lemma card_dihedralCardSubsets_filter_flips {n m k : ℕ} [NeZero n]
    (P : Finset (ZMod n) → Finset (ZMod n) → Prop) [∀ R F, Decidable (P R F)] :
    #((dihedralCardSubsets n m).filter fun A ↦
        #(dihFlipMulIdx A) = k ∧ P (dihRotIdx A) (dihFlipMulIdx A)) =
      if k ≤ m then
        #((((Finset.univ : Finset (ZMod n)).powersetCard (m - k)) ×ˢ
            ((Finset.univ : Finset (ZMod n)).powersetCard k)).filter
            fun p ↦ P p.1 p.2)
      else 0 := by
  by_cases hkm : k ≤ m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkm h]
    refine Finset.card_bij (fun A _ ↦ (dihRotIdx A, dihFlipMulIdx A)) ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_filter, mem_dihedralCardSubsets_iff] at hA
      rcases hA with ⟨hcard, hflip, hP⟩
      have hsum := card_dihRotIdx_add_dihFlipMulIdx A
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.mem_powersetCard]
      refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, ⟨Finset.subset_univ _, hflip⟩⟩, hP⟩
      dsimp only
      omega
    · intro A₁ _ A₂ _ heq
      have h1 : dihRotIdx A₁ = dihRotIdx A₂ := congrArg Prod.fst heq
      have h2 : dihFlipMulIdx A₁ = dihFlipMulIdx A₂ := congrArg Prod.snd heq
      rw [← pairToDihedral_dihRotIdx_dihFlipMulIdx A₁,
        ← pairToDihedral_dihRotIdx_dihFlipMulIdx A₂, h1, h2]
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.mem_powersetCard] at hp
      rcases hp with ⟨⟨⟨_, hR⟩, ⟨_, hF⟩⟩, hP⟩
      refine ⟨pairToDihedral p.1 p.2, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_dihedralCardSubsets_iff, card_pairToDihedral,
          dihRotIdx_pairToDihedral, dihFlipMulIdx_pairToDihedral]
        exact ⟨by omega, hF, hP⟩
      · exact Prod.ext (dihRotIdx_pairToDihedral p.1 p.2) (dihFlipMulIdx_pairToDihedral p.1 p.2)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro A hA ⟨hflip, _⟩
    rw [mem_dihedralCardSubsets_iff] at hA
    have hsum := card_dihRotIdx_add_dihFlipMulIdx A
    omega

private lemma card_dihedralCardSubsets_filter_pred {n m : ℕ} [NeZero n]
    (P : Finset (ZMod n) → Finset (ZMod n) → Prop) [∀ R F, Decidable (P R F)] :
    #((dihedralCardSubsets n m).filter fun A ↦ P (dihRotIdx A) (dihFlipMulIdx A)) =
      ∑ k ∈ Finset.range (m + 1),
        #((((Finset.univ : Finset (ZMod n)).powersetCard (m - k)) ×ˢ
            ((Finset.univ : Finset (ZMod n)).powersetCard k)).filter
            fun p ↦ P p.1 p.2) := by
  have hpart :
      ((dihedralCardSubsets n m).filter fun A ↦ P (dihRotIdx A) (dihFlipMulIdx A)) =
        (Finset.range (m + 1)).biUnion fun k ↦
          (dihedralCardSubsets n m).filter fun A ↦
            #(dihFlipMulIdx A) = k ∧ P (dihRotIdx A) (dihFlipMulIdx A) := by
    ext A
    simp only [Finset.mem_filter, mem_dihedralCardSubsets_iff, Finset.mem_biUnion,
      Finset.mem_range]
    constructor
    · rintro ⟨hcard, hP⟩
      have hsum := card_dihRotIdx_add_dihFlipMulIdx A
      exact ⟨#(dihFlipMulIdx A), by omega, hcard, rfl, hP⟩
    · rintro ⟨k, _, hcard, _, hP⟩
      exact ⟨hcard, hP⟩
  have hdisj :
      Set.PairwiseDisjoint (Finset.range (m + 1) : Set ℕ) fun k ↦
        (dihedralCardSubsets n m).filter fun A ↦
          #(dihFlipMulIdx A) = k ∧ P (dihRotIdx A) (dihFlipMulIdx A) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro A hA₁ hA₂
    rw [Finset.mem_filter] at hA₁ hA₂
    exact hne (hA₁.2.1.symm.trans hA₂.2.1)
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [card_dihedralCardSubsets_filter_flips P, ite_eq_left_iff.mpr fun h ↦ absurd hkm h]

/-- Proportion of `m`-element subsets `A ∈ dihedralCardSubsets n m` having exactly `k` flips
(for `k ≤ m`). -/
theorem prob_card_flips_dihedral (n m k : ℕ) [NeZero n] (hk : k ≤ m) :
    (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
        {A : Finset (DihedralGroup n) |
          #(Finset.univ.filter fun i : ZMod n ↦ DihedralGroup.sr i ∈ A) = k} =
      ((n.choose k : ℝ) * (n.choose (m - k) : ℝ)) / ((2 * n).choose m : ℝ) := by
  classical
  rw [uniformOn_finset_real_eq, card_dihedralCardSubsets]
  have heq_set :
      (@Finset.filter (Finset (DihedralGroup n))
          (fun A ↦ #(Finset.univ.filter fun i : ZMod n ↦ DihedralGroup.sr i ∈ A) = k)
          (Classical.decPred _) (dihedralCardSubsets n m)) =
        ((dihedralCardSubsets n m).filter fun A ↦ #(dihFlipMulIdx A) = k ∧ True) := by
    ext A
    simp only [Finset.mem_filter, and_true, card_dihFlipMulIdx_eq]
  rw [heq_set, card_dihedralCardSubsets_filter_flips (fun _ _ ↦ True),
    ite_eq_left_iff.mpr fun h ↦ absurd hk h]
  simp only [Finset.filter_true, Finset.card_product, Finset.card_powersetCard,
    Finset.card_univ, ZMod.card]
  push_cast
  ring

private lemma r_mem_mul_self_iff {n : ℕ} [NeZero n] (A : Finset (DihedralGroup n)) (i : ZMod n) :
    DihedralGroup.r i ∈ A * A ↔
      i ∈ dihRotIdx A + dihRotIdx A ∨ i ∈ dihFlipMulIdx A - dihFlipMulIdx A := by
  simp only [Finset.mem_mul, Finset.mem_add, Finset.mem_sub, dihRotIdx, dihFlipMulIdx,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    cases a with
    | r j => cases b with
        | r ℓ =>
            rw [DihedralGroup.r_mul_r] at hab
            exact Or.inl ⟨j, ha, ℓ, hb, DihedralGroup.r.inj hab⟩
        | sr ℓ => rw [DihedralGroup.r_mul_sr] at hab; exact absurd hab (sr_ne_r _ _)
    | sr j => cases b with
        | r ℓ => rw [DihedralGroup.sr_mul_r] at hab; exact absurd hab (sr_ne_r _ _)
        | sr ℓ =>
            rw [DihedralGroup.sr_mul_sr] at hab
            refine Or.inr ⟨-j, by rwa [r_mul_sr_zero_eq, neg_neg],
              -ℓ, by rwa [r_mul_sr_zero_eq, neg_neg], ?_⟩
            have h' := DihedralGroup.r.inj hab; calc -j - -ℓ = ℓ - j := by abel
              _ = i := h'
  · rintro (⟨j, hj, ℓ, hℓ, hij⟩ | ⟨j, hj, ℓ, hℓ, hij⟩)
    · exact ⟨DihedralGroup.r j, hj, DihedralGroup.r ℓ, hℓ, by rw [DihedralGroup.r_mul_r, hij]⟩
    · refine ⟨DihedralGroup.r j * DihedralGroup.sr 0, hj,
        DihedralGroup.r ℓ * DihedralGroup.sr 0, hℓ, ?_⟩
      rw [r_mul_sr_zero_eq, r_mul_sr_zero_eq, DihedralGroup.sr_mul_sr]
      congr 1; calc -ℓ - -j = j - ℓ := by abel
        _ = i := hij

private lemma r_mem_div_self_iff {n : ℕ} [NeZero n] (A : Finset (DihedralGroup n)) (i : ZMod n) :
    DihedralGroup.r i ∈ A / A ↔
      i ∈ dihRotIdx A - dihRotIdx A ∨ i ∈ dihFlipMulIdx A - dihFlipMulIdx A := by
  simp only [Finset.mem_div, Finset.mem_sub, dihRotIdx, dihFlipMulIdx,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩; rw [div_eq_mul_inv] at hab
    cases a with
    | r j => cases b with
        | r ℓ =>
            rw [DihedralGroup.inv_r, DihedralGroup.r_mul_r] at hab
            exact Or.inl ⟨j, ha, ℓ, hb, by simpa [sub_eq_add_neg] using DihedralGroup.r.inj hab⟩
        | sr ℓ =>
            rw [DihedralGroup.inv_sr, DihedralGroup.r_mul_sr] at hab
            exact absurd hab (sr_ne_r _ _)
    | sr j => cases b with
        | r ℓ =>
            rw [DihedralGroup.inv_r, DihedralGroup.sr_mul_r] at hab
            exact absurd hab (sr_ne_r _ _)
        | sr ℓ =>
            rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr] at hab
            refine Or.inr ⟨-j, by rwa [r_mul_sr_zero_eq, neg_neg],
              -ℓ, by rwa [r_mul_sr_zero_eq, neg_neg], ?_⟩
            have h' := DihedralGroup.r.inj hab; calc -j - -ℓ = ℓ - j := by abel
              _ = i := h'
  · rintro (⟨j, hj, ℓ, hℓ, hij⟩ | ⟨j, hj, ℓ, hℓ, hij⟩)
    · exact ⟨DihedralGroup.r j, hj, DihedralGroup.r ℓ, hℓ,
        by rw [div_eq_mul_inv, DihedralGroup.inv_r, DihedralGroup.r_mul_r, ← sub_eq_add_neg, hij]⟩
    · refine ⟨DihedralGroup.r j * DihedralGroup.sr 0, hj,
        DihedralGroup.r ℓ * DihedralGroup.sr 0, hℓ, ?_⟩
      rw [div_eq_mul_inv, r_mul_sr_zero_eq, r_mul_sr_zero_eq, DihedralGroup.inv_sr,
        DihedralGroup.sr_mul_sr]
      congr 1; calc -ℓ - -j = j - ℓ := by abel
        _ = i := hij

private lemma r_mul_sr_zero_mem_mul_self_iff {n : ℕ} [NeZero n]
    (A : Finset (DihedralGroup n)) (i : ZMod n) :
    DihedralGroup.r i * DihedralGroup.sr 0 ∈ A * A ↔
      i ∈ dihRotIdx A + dihFlipMulIdx A ∨ i ∈ dihFlipMulIdx A - dihRotIdx A := by
  simp only [Finset.mem_mul, Finset.mem_add, Finset.mem_sub, dihRotIdx, dihFlipMulIdx,
    Finset.mem_filter, Finset.mem_univ, true_and, r_mul_sr_zero_eq]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    cases a with
    | r j => cases b with
        | r ℓ => rw [DihedralGroup.r_mul_r] at hab; exact absurd hab (r_ne_sr _ _)
        | sr ℓ =>
            rw [DihedralGroup.r_mul_sr] at hab
            refine Or.inl ⟨j, ha, -ℓ, by rwa [neg_neg], ?_⟩
            have h' := DihedralGroup.sr.inj hab
            calc j + -ℓ = -(ℓ - j) := by abel
              _ = -(-i) := congrArg Neg.neg h'
              _ = i := neg_neg i
    | sr j => cases b with
        | r ℓ =>
            rw [DihedralGroup.sr_mul_r] at hab
            refine Or.inr ⟨-j, by rwa [neg_neg], ℓ, hb, ?_⟩
            have h' := DihedralGroup.sr.inj hab
            calc -j - ℓ = -(j + ℓ) := by abel
              _ = -(-i) := congrArg Neg.neg h'
              _ = i := neg_neg i
        | sr ℓ => rw [DihedralGroup.sr_mul_sr] at hab; exact absurd hab (r_ne_sr _ _)
  · rintro (⟨j, hj, ℓ, hℓ, hij⟩ | ⟨j, hj, ℓ, hℓ, hij⟩)
    · refine ⟨DihedralGroup.r j, hj, DihedralGroup.sr (-ℓ), hℓ, ?_⟩
      rw [DihedralGroup.r_mul_sr]; congr 1; calc -ℓ - j = -(j + ℓ) := by abel
        _ = -i := congrArg Neg.neg hij
    · refine ⟨DihedralGroup.sr (-j), hj, DihedralGroup.r ℓ, hℓ, ?_⟩
      rw [DihedralGroup.sr_mul_r]; congr 1; calc -j + ℓ = -(j - ℓ) := by abel
        _ = -i := congrArg Neg.neg hij

private lemma r_mul_sr_zero_mem_div_self_iff {n : ℕ} [NeZero n]
    (A : Finset (DihedralGroup n)) (i : ZMod n) :
    DihedralGroup.r i * DihedralGroup.sr 0 ∈ A / A ↔ i ∈ dihRotIdx A + dihFlipMulIdx A := by
  simp only [Finset.mem_div, Finset.mem_add, dihRotIdx, dihFlipMulIdx,
    Finset.mem_filter, Finset.mem_univ, true_and, r_mul_sr_zero_eq]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩; rw [div_eq_mul_inv] at hab
    cases a with
    | r j => cases b with
        | r ℓ =>
            rw [DihedralGroup.inv_r, DihedralGroup.r_mul_r] at hab
            exact absurd hab (r_ne_sr _ _)
        | sr ℓ =>
            rw [DihedralGroup.inv_sr, DihedralGroup.r_mul_sr] at hab
            refine ⟨j, ha, -ℓ, by rwa [neg_neg], ?_⟩
            have h' := DihedralGroup.sr.inj hab
            calc j + -ℓ = -(ℓ - j) := by abel
              _ = -(-i) := congrArg Neg.neg h'
              _ = i := neg_neg i
    | sr j => cases b with
        | r ℓ =>
            rw [DihedralGroup.inv_r, DihedralGroup.sr_mul_r] at hab
            refine ⟨ℓ, hb, -j, by rwa [neg_neg], ?_⟩
            have h' := DihedralGroup.sr.inj hab
            calc ℓ + -j = -(j + -ℓ) := by abel
              _ = -(-i) := congrArg Neg.neg h'
              _ = i := neg_neg i
        | sr ℓ =>
            rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr] at hab
            exact absurd hab (r_ne_sr _ _)
  · rintro ⟨j, hj, ℓ, hℓ, hij⟩
    refine ⟨DihedralGroup.r j, hj, DihedralGroup.sr (-ℓ), hℓ, ?_⟩
    rw [div_eq_mul_inv, DihedralGroup.inv_sr, DihedralGroup.r_mul_sr]
    congr 1; calc -ℓ - j = -(j + ℓ) := by abel
      _ = -i := congrArg Neg.neg hij

private lemma dihedral_prod_prob_split (n m : ℕ) [NeZero n]
    (Q₁ Q₂ : Finset (ZMod n) → Prop) :
    (∑ k ∈ Finset.range (m + 1),
        (#(@Finset.filter _ (fun p ↦ Q₁ p.1 ∧ Q₂ p.2) (Classical.decPred _)
            (((Finset.univ : Finset (ZMod n)).powersetCard (m - k)) ×ˢ
              ((Finset.univ : Finset (ZMod n)).powersetCard k))) : ℝ)) /
        ((2 * n).choose m : ℝ) =
      ∑ k ∈ Finset.range (m + 1),
        (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
            {A | #(Finset.univ.filter fun i : ZMod n ↦ DihedralGroup.sr i ∈ A) = k} *
          (uniformOn (((Finset.univ : Finset (ZMod n)).powersetCard (m - k) :
              Finset (Finset (ZMod n))) : Set (Finset (ZMod n)))).real {S | Q₁ S} *
          (uniformOn (((Finset.univ : Finset (ZMod n)).powersetCard k :
              Finset (Finset (ZMod n))) : Set (Finset (ZMod n)))).real {S | Q₂ S} := by
  classical
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [prob_card_flips_dihedral n m k hkm, uniformOn_finset_real_eq, uniformOn_finset_real_eq]
  simp only [Finset.card_powersetCard, Finset.card_univ, ZMod.card]
  have hfilt :
      (@Finset.filter (Finset (ZMod n) × Finset (ZMod n)) (fun p ↦ Q₁ p.1 ∧ Q₂ p.2)
          (Classical.decPred _) (((Finset.univ : Finset (ZMod n)).powersetCard (m - k)) ×ˢ
            ((Finset.univ : Finset (ZMod n)).powersetCard k))) =
        ((Finset.univ : Finset (ZMod n)).powersetCard (m - k)).filter Q₁ ×ˢ
          ((Finset.univ : Finset (ZMod n)).powersetCard k).filter Q₂ := by
    ext p
    simp [Finset.mem_filter, Finset.mem_product, and_left_comm, and_assoc]
  have hcard_eq :
      #(@Finset.filter (Finset (ZMod n) × Finset (ZMod n)) (fun p ↦ Q₁ p.1 ∧ Q₂ p.2)
          (Classical.decPred _) (((Finset.univ : Finset (ZMod n)).powersetCard (m - k)) ×ˢ
            ((Finset.univ : Finset (ZMod n)).powersetCard k))) =
        #(((Finset.univ : Finset (ZMod n)).powersetCard (m - k)).filter Q₁) *
          #(((Finset.univ : Finset (ZMod n)).powersetCard k).filter Q₂) := by
    rw [hfilt, Finset.card_product]
  rw [hcard_eq]
  push_cast
  by_cases h1 : (n.choose (m - k) : ℝ) = 0
  · have hc1 : #(((Finset.univ : Finset (ZMod n)).powersetCard (m - k)).filter Q₁) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS
      exfalso
      have hpos : 0 < n.choose (m - k) := by
        rw [← ZMod.card n, ← Finset.card_univ, ← Finset.card_powersetCard (m - k)]
        exact Finset.card_pos.mpr ⟨S, hS⟩
      exact absurd h1 (Nat.cast_ne_zero.mpr hpos.ne')
    simp [h1, hc1]
  · by_cases h2 : (n.choose k : ℝ) = 0
    · have hc2 : #(((Finset.univ : Finset (ZMod n)).powersetCard k).filter Q₂) = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S hS
        exfalso
        have hpos : 0 < n.choose k := by
          rw [← ZMod.card n, ← Finset.card_univ, ← Finset.card_powersetCard k]
          exact Finset.card_pos.mpr ⟨S, hS⟩
        exact absurd h2 (Nat.cast_ne_zero.mpr hpos.ne')
      simp [h2, hc2]
    · field_simp [h1, h2]

private lemma dihedral_pair_prob_split (n m : ℕ) [NeZero n]
    (Q : Finset (ZMod n) → Finset (ZMod n) → Prop) :
    (∑ k ∈ Finset.range (m + 1),
        (#(@Finset.filter _ (fun p ↦ Q p.1 p.2) (Classical.decPred _)
            (((Finset.univ : Finset (ZMod n)).powersetCard (m - k)) ×ˢ
              ((Finset.univ : Finset (ZMod n)).powersetCard k))) : ℝ)) /
        ((2 * n).choose m : ℝ) =
      ∑ k ∈ Finset.range (m + 1),
        (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
            {A | #(Finset.univ.filter fun i : ZMod n ↦ DihedralGroup.sr i ∈ A) = k} *
          (uniformOn ((((Finset.univ : Finset (ZMod n)).powersetCard (m - k) ×ˢ
              (Finset.univ : Finset (ZMod n)).powersetCard k :
              Finset (Finset (ZMod n) × Finset (ZMod n))) :
              Set (Finset (ZMod n) × Finset (ZMod n))))).real {p | Q p.1 p.2} := by
  classical
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [prob_card_flips_dihedral n m k hkm, uniformOn_finset_real_eq]
  simp only [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, ZMod.card]
  push_cast
  by_cases h1 : (n.choose (m - k) : ℝ) * (n.choose k : ℝ) = 0
  · have hc0 :
        #(@Finset.filter (Finset (ZMod n) × Finset (ZMod n)) (fun p ↦ Q p.1 p.2)
            (Classical.decPred _)
            (((Finset.univ : Finset (ZMod n)).powersetCard (m - k)) ×ˢ
              ((Finset.univ : Finset (ZMod n)).powersetCard k))) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨S₁, S₂⟩ hmem
      exfalso
      rw [Finset.mem_product] at hmem
      have hpos1 : 0 < n.choose (m - k) := by
        rw [← ZMod.card n, ← Finset.card_univ, ← Finset.card_powersetCard (m - k)]
        exact Finset.card_pos.mpr ⟨S₁, hmem.1⟩
      have hpos2 : 0 < n.choose k := by
        rw [← ZMod.card n, ← Finset.card_univ, ← Finset.card_powersetCard k]
        exact Finset.card_pos.mpr ⟨S₂, hmem.2⟩
      exact absurd h1
        (mul_ne_zero (Nat.cast_ne_zero.mpr hpos1.ne') (Nat.cast_ne_zero.mpr hpos2.ne'))
    have hmul0 : (n.choose k : ℝ) * (n.choose (m - k) : ℝ) = 0 := by linarith
    simp [hmul0, hc0]
  · have h1a : (n.choose (m - k) : ℝ) ≠ 0 := left_ne_zero_of_mul h1
    have h1b : (n.choose k : ℝ) ≠ 0 := right_ne_zero_of_mul h1
    field_simp [h1a, h1b]

/-- **Lemma `lem:missing_dihedral_to_cyclic` (Eq. 699)**: probability that a rotation `r i`
is missing from `A * A` for a uniformly random `A ∈ dihedralCardSubsets n m`. -/
theorem prob_rot_not_mem_mul_self_dihedral (n m : ℕ) [NeZero n] (i : ZMod n) :
    (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
        {A | DihedralGroup.r i ∉ A * A} =
      ∑ k ∈ Finset.range (m + 1),
        (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
            {A | #(Finset.univ.filter fun j : ZMod n ↦ DihedralGroup.sr j ∈ A) = k} *
          (uniformOn (((Finset.univ : Finset (ZMod n)).powersetCard (m - k) :
              Finset (Finset (ZMod n))) : Set (Finset (ZMod n)))).real
            {S | i ∉ S + S} *
          (uniformOn (((Finset.univ : Finset (ZMod n)).powersetCard k :
              Finset (Finset (ZMod n))) : Set (Finset (ZMod n)))).real
            {S | i ∉ S - S} := by
  classical
  rw [uniformOn_finset_real_eq, card_dihedralCardSubsets]
  have heq :
      (@Finset.filter (Finset (DihedralGroup n))
          (fun A ↦ DihedralGroup.r i ∉ A * A) (Classical.decPred _)
          (dihedralCardSubsets n m)) =
        ((dihedralCardSubsets n m).filter fun A ↦
          i ∉ dihRotIdx A + dihRotIdx A ∧ i ∉ dihFlipMulIdx A - dihFlipMulIdx A) := by
    ext A
    simp only [Finset.mem_filter, r_mem_mul_self_iff, not_or]
  rw [heq, card_dihedralCardSubsets_filter_pred (fun R F ↦ i ∉ R + R ∧ i ∉ F - F),
    Nat.cast_sum]
  convert dihedral_prod_prob_split n m (fun S ↦ i ∉ S + S) (fun S ↦ i ∉ S - S)

/-- **Lemma `lem:missing_dihedral_to_cyclic` (Eq. 703)**: probability that a rotation `r i`
is missing from `A / A` for a uniformly random `A ∈ dihedralCardSubsets n m`. -/
theorem prob_rot_not_mem_div_self_dihedral (n m : ℕ) [NeZero n] (i : ZMod n) :
    (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
        {A | DihedralGroup.r i ∉ A / A} =
      ∑ k ∈ Finset.range (m + 1),
        (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
            {A | #(Finset.univ.filter fun j : ZMod n ↦ DihedralGroup.sr j ∈ A) = k} *
          (uniformOn (((Finset.univ : Finset (ZMod n)).powersetCard (m - k) :
              Finset (Finset (ZMod n))) : Set (Finset (ZMod n)))).real
            {S | i ∉ S - S} *
          (uniformOn (((Finset.univ : Finset (ZMod n)).powersetCard k :
              Finset (Finset (ZMod n))) : Set (Finset (ZMod n)))).real
            {S | i ∉ S - S} := by
  classical
  rw [uniformOn_finset_real_eq, card_dihedralCardSubsets]
  have heq :
      (@Finset.filter (Finset (DihedralGroup n))
          (fun A ↦ DihedralGroup.r i ∉ A / A) (Classical.decPred _)
          (dihedralCardSubsets n m)) =
        ((dihedralCardSubsets n m).filter fun A ↦
          i ∉ dihRotIdx A - dihRotIdx A ∧ i ∉ dihFlipMulIdx A - dihFlipMulIdx A) := by
    ext A
    simp only [Finset.mem_filter, r_mem_div_self_iff, not_or]
  rw [heq, card_dihedralCardSubsets_filter_pred (fun R F ↦ i ∉ R - R ∧ i ∉ F - F),
    Nat.cast_sum]
  convert dihedral_prod_prob_split n m (fun S ↦ i ∉ S - S) (fun S ↦ i ∉ S - S)

/-- **Lemma `lem:missing_dihedral_to_cyclic` (Eq. 707)**: probability that a flip
`r i * sr 0` (the paper's `r^i s`) is missing from `A * A`. -/
theorem prob_flip_not_mem_mul_self_dihedral (n m : ℕ) [NeZero n] (i : ZMod n) :
    (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
        {A | DihedralGroup.r i * DihedralGroup.sr 0 ∉ A * A} =
      ∑ k ∈ Finset.range (m + 1),
        (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
            {A | #(Finset.univ.filter fun j : ZMod n ↦ DihedralGroup.sr j ∈ A) = k} *
          (uniformOn ((((Finset.univ : Finset (ZMod n)).powersetCard (m - k) ×ˢ
              (Finset.univ : Finset (ZMod n)).powersetCard k :
              Finset (Finset (ZMod n) × Finset (ZMod n))) :
              Set (Finset (ZMod n) × Finset (ZMod n))))).real
            {p | i ∉ p.1 + p.2 ∧ i ∉ p.2 - p.1} := by
  classical
  rw [uniformOn_finset_real_eq, card_dihedralCardSubsets]
  have heq :
      (@Finset.filter (Finset (DihedralGroup n))
          (fun A ↦ DihedralGroup.r i * DihedralGroup.sr 0 ∉ A * A) (Classical.decPred _)
          (dihedralCardSubsets n m)) =
        ((dihedralCardSubsets n m).filter fun A ↦
          i ∉ dihRotIdx A + dihFlipMulIdx A ∧ i ∉ dihFlipMulIdx A - dihRotIdx A) := by
    ext A
    simp only [Finset.mem_filter, r_mul_sr_zero_mem_mul_self_iff, not_or]
  rw [heq, card_dihedralCardSubsets_filter_pred (fun R F ↦ i ∉ R + F ∧ i ∉ F - R),
    Nat.cast_sum]
  convert dihedral_pair_prob_split n m (fun S₁ S₂ ↦ i ∉ S₁ + S₂ ∧ i ∉ S₂ - S₁)

private lemma neg_finset_prob_eq {n r k : ℕ} [NeZero n] (i : ZMod n)
    (Q : ZMod n → Finset (ZMod n) → Finset (ZMod n) → Prop)
    (hQ : ∀ S₁ S₂ : Finset (ZMod n),
      Q (-i) S₁ S₂ ↔ Q i (S₁.image (fun x ↦ -x)) (S₂.image (fun x ↦ -x))) :
    (uniformOn ((((Finset.univ : Finset (ZMod n)).powersetCard r ×ˢ
        (Finset.univ : Finset (ZMod n)).powersetCard k :
        Finset (Finset (ZMod n) × Finset (ZMod n))) :
        Set (Finset (ZMod n) × Finset (ZMod n))))).real {p | Q (-i) p.1 p.2} =
      (uniformOn ((((Finset.univ : Finset (ZMod n)).powersetCard r ×ˢ
          (Finset.univ : Finset (ZMod n)).powersetCard k :
          Finset (Finset (ZMod n) × Finset (ZMod n))) :
          Set (Finset (ZMod n) × Finset (ZMod n))))).real {p | Q i p.1 p.2} := by
  classical
  rw [uniformOn_finset_real_eq, uniformOn_finset_real_eq]
  congr 1
  congr 1
  refine Finset.card_bij
    (fun p _ ↦ (p.1.image (fun x ↦ -x), p.2.image (fun x ↦ -x))) ?_ ?_ ?_
  · rintro ⟨S₁, S₂⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.mem_powersetCard] at hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.mem_powersetCard]
    refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, ⟨Finset.subset_univ _, ?_⟩⟩, (hQ S₁ S₂).mp hp.2⟩
    · rw [Finset.card_image_of_injective _ neg_injective, hp.1.1.2]
    · rw [Finset.card_image_of_injective _ neg_injective, hp.1.2.2]
  · rintro ⟨S₁, S₂⟩ _ ⟨T₁, T₂⟩ _ heq
    have h1 : S₁.image (fun x ↦ -x) = T₁.image (fun x ↦ -x) := congrArg Prod.fst heq
    have h2 : S₂.image (fun x ↦ -x) = T₂.image (fun x ↦ -x) := congrArg Prod.snd heq
    have hS1 : S₁ = T₁ := by
      ext x
      have hx : -x ∈ S₁.image (fun y ↦ -y) ↔ -x ∈ T₁.image (fun y ↦ -y) := by rw [h1]
      simpa using hx
    have hS2 : S₂ = T₂ := by
      ext x
      have hx : -x ∈ S₂.image (fun y ↦ -y) ↔ -x ∈ T₂.image (fun y ↦ -y) := by rw [h2]
      simpa using hx
    exact Prod.ext hS1 hS2
  · rintro ⟨T₁, T₂⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.mem_powersetCard] at hp
    dsimp only at hp
    refine ⟨(T₁.image (fun x ↦ -x), T₂.image (fun x ↦ -x)), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.mem_powersetCard]
      refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, ⟨Finset.subset_univ _, ?_⟩⟩, ?_⟩
      · rw [Finset.card_image_of_injective _ neg_injective, hp.1.1.2]
      · rw [Finset.card_image_of_injective _ neg_injective, hp.1.2.2]
      · rw [hQ]
        have h1 : (T₁.image (fun x ↦ -x)).image (fun x ↦ -x) = T₁ := by ext x; simp
        have h2 : (T₂.image (fun x ↦ -x)).image (fun x ↦ -x) = T₂ := by ext x; simp
        rw [h1, h2]
        exact hp.2
    · ext x <;> simp

/-- Corollary of `prob_flip_not_mem_mul_self_dihedral` for Mathlib's `DihedralGroup.sr i`. -/
theorem prob_flip_not_mem_mul_self_dihedral_sr (n m : ℕ) [NeZero n] (i : ZMod n) :
    (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
        {A | DihedralGroup.sr i ∉ A * A} =
      ∑ k ∈ Finset.range (m + 1),
        (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
            {A | #(Finset.univ.filter fun j : ZMod n ↦ DihedralGroup.sr j ∈ A) = k} *
          (uniformOn ((((Finset.univ : Finset (ZMod n)).powersetCard (m - k) ×ˢ
              (Finset.univ : Finset (ZMod n)).powersetCard k :
              Finset (Finset (ZMod n) × Finset (ZMod n))) :
              Set (Finset (ZMod n) × Finset (ZMod n))))).real
            {p | i ∉ p.1 + p.2 ∧ i ∉ p.2 - p.1} := by
  classical
  have hsr : DihedralGroup.sr i = DihedralGroup.r (-i) * DihedralGroup.sr 0 := by
    rw [r_mul_sr_zero_eq, neg_neg]
  rw [hsr, prob_flip_not_mem_mul_self_dihedral]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine neg_finset_prob_eq i (fun x S₁ S₂ ↦ x ∉ S₁ + S₂ ∧ x ∉ S₂ - S₁) ?_
  intro S₁ S₂
  have hadd : -i ∈ S₁ + S₂ ↔ i ∈ S₁.image (fun x ↦ -x) + S₂.image (fun x ↦ -x) := by
    simp only [Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      refine ⟨-a, ⟨a, ha, rfl⟩, -b, ⟨b, hb, rfl⟩, ?_⟩
      calc -a + -b = -(a + b) := by abel
        _ = -(-i) := congrArg Neg.neg hab
        _ = i := neg_neg i
    · rintro ⟨a, ⟨a', ha', rfl⟩, b, ⟨b', hb', rfl⟩, hab⟩
      exact ⟨a', ha', b', hb', by calc a' + b' = -(-a' + -b') := by abel
        _ = -i := congrArg Neg.neg hab⟩
  have hsub : -i ∈ S₂ - S₁ ↔ i ∈ S₂.image (fun x ↦ -x) - S₁.image (fun x ↦ -x) := by
    simp only [Finset.mem_sub, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      refine ⟨-a, ⟨a, ha, rfl⟩, -b, ⟨b, hb, rfl⟩, ?_⟩
      calc -a - -b = -(a - b) := by abel
        _ = -(-i) := congrArg Neg.neg hab
        _ = i := neg_neg i
    · rintro ⟨a, ⟨a', ha', rfl⟩, b, ⟨b', hb', rfl⟩, hab⟩
      exact ⟨a', ha', b', hb', by calc a' - b' = -(-a' - -b') := by abel
        _ = -i := congrArg Neg.neg hab⟩
  rw [hadd, hsub]

/-- **Lemma `lem:missing_dihedral_to_cyclic` (Eq. 711)**: probability that a flip
`r i * sr 0` (the paper's `r^i s`) is missing from `A / A`. -/
theorem prob_flip_not_mem_div_self_dihedral (n m : ℕ) [NeZero n] (i : ZMod n) :
    (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
        {A | DihedralGroup.r i * DihedralGroup.sr 0 ∉ A / A} =
      ∑ k ∈ Finset.range (m + 1),
        (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
            {A | #(Finset.univ.filter fun j : ZMod n ↦ DihedralGroup.sr j ∈ A) = k} *
          (uniformOn ((((Finset.univ : Finset (ZMod n)).powersetCard (m - k) ×ˢ
              (Finset.univ : Finset (ZMod n)).powersetCard k :
              Finset (Finset (ZMod n) × Finset (ZMod n))) :
              Set (Finset (ZMod n) × Finset (ZMod n))))).real
            {p | i ∉ p.1 + p.2} := by
  classical
  rw [uniformOn_finset_real_eq, card_dihedralCardSubsets]
  have heq :
      (@Finset.filter (Finset (DihedralGroup n))
          (fun A ↦ DihedralGroup.r i * DihedralGroup.sr 0 ∉ A / A) (Classical.decPred _)
          (dihedralCardSubsets n m)) =
        ((dihedralCardSubsets n m).filter fun A ↦ i ∉ dihRotIdx A + dihFlipMulIdx A) := by
    ext A
    simp only [Finset.mem_filter, r_mul_sr_zero_mem_div_self_iff]
  rw [heq, card_dihedralCardSubsets_filter_pred (fun R F ↦ i ∉ R + F), Nat.cast_sum]
  convert dihedral_pair_prob_split n m (fun S₁ S₂ ↦ i ∉ S₁ + S₂)

/-- Corollary of `prob_flip_not_mem_div_self_dihedral` for Mathlib's `DihedralGroup.sr i`. -/
theorem prob_flip_not_mem_div_self_dihedral_sr (n m : ℕ) [NeZero n] (i : ZMod n) :
    (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
        {A | DihedralGroup.sr i ∉ A / A} =
      ∑ k ∈ Finset.range (m + 1),
        (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
            {A | #(Finset.univ.filter fun j : ZMod n ↦ DihedralGroup.sr j ∈ A) = k} *
          (uniformOn ((((Finset.univ : Finset (ZMod n)).powersetCard (m - k) ×ˢ
              (Finset.univ : Finset (ZMod n)).powersetCard k :
              Finset (Finset (ZMod n) × Finset (ZMod n))) :
              Set (Finset (ZMod n) × Finset (ZMod n))))).real
            {p | i ∉ p.1 + p.2} := by
  classical
  have hsr : DihedralGroup.sr i = DihedralGroup.r (-i) * DihedralGroup.sr 0 := by
    rw [r_mul_sr_zero_eq, neg_neg]
  rw [hsr, prob_flip_not_mem_div_self_dihedral]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine neg_finset_prob_eq i (fun x S₁ S₂ ↦ x ∉ S₁ + S₂) ?_
  intro S₁ S₂
  simp only [Finset.mem_add, Finset.mem_image, not_iff_not]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨-a, ⟨a, ha, rfl⟩, -b, ⟨b, hb, rfl⟩, ?_⟩
    calc -a + -b = -(a + b) := by abel
      _ = -(-i) := congrArg Neg.neg hab
      _ = i := neg_neg i
  · rintro ⟨a, ⟨a', ha', rfl⟩, b, ⟨b', hb', rfl⟩, hab⟩
    exact ⟨a', ha', b', hb', by calc a' + b' = -(-a' + -b') := by abel
      _ = -i := congrArg Neg.neg hab⟩

end CyclicReduction

end Papers.arxiv_2210_00669

end
