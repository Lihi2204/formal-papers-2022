module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Il'inskaya, "Description of the class
   of probability measures on the group ${\mathbb Z}_2^3$ that have a trivial equivalence
   class", arXiv:2212.05325, https://arxiv.org/abs/2212.05325. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05325.Defs

import Papers.arxiv_2212_05325.WalshFourier

/-!
# Explicit Subgroups $\mathfrak{A}_1$ and $\mathfrak{A}_2$ of $\mathbb{Z}_2^3$

This module enumerates the $7$ subgroups $H_1, \ldots, H_7 \in \mathfrak{A}_1$ of order $2$ and
the $7$ subgroups $K_1, \ldots, K_7 \in \mathfrak{A}_2$ of order $4$ in $\mathbb{Z}_2^3$, equips
them with decidable membership instances, proves completeness (`mem_A1_iff`, `mem_A2_iff`) and
cardinality (`A1_card`, `A2_card`), and provides explicit coset complements.

## Main declarations

* `H₁`..`H₇`, `K₁`..`K₇`: explicit subgroups of order $2$ and $4$ in $\mathbb{Z}_2^3$.
* `mem_H₁_iff`..`mem_K₇_iff`, `H₁_mem_A1`..`K₇_mem_A2`, `cosetCompl_K₁`..`cosetCompl_K₇`:
  membership, family-membership, and coset-complement lemmas.
* `mem_A1_iff`, `mem_A2_iff`, `A1_card`, `A2_card`: complete classification of $\mathfrak{A}_1$
  and $\mathfrak{A}_2$.

## Source correspondence

* `main.tex`, Section 2 (`eq3`, lines 188–202).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05325

section Subgroups

private lemma x₀_eq_zero : x₀ = 0 := by decide

private def mkTwoSubgroup (g : Z2Cube) (hg : g + g = 0) : AddSubgroup Z2Cube where
  carrier := {x₀, g}
  zero_mem' := Or.inl x₀_eq_zero.symm
  add_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (by decide)
    · exact Or.inr (by simp [x₀_eq_zero])
    · exact Or.inr (by simp [x₀_eq_zero])
    · exact Or.inl (hg.trans x₀_eq_zero.symm)
  neg_mem' := by
    intro a ha
    rwa [z2Pow_neg_eq_self]

private def mkFourSubgroup (a b c : Z2Cube) (ha : a + a = 0) (hb : b + b = 0) (hc : c + c = 0)
    (hab : a + b = c) (hac : a + c = b) (hbc : b + c = a) : AddSubgroup Z2Cube where
  carrier := {x₀, a, b, c}
  zero_mem' := Or.inl x₀_eq_zero.symm
  add_mem' := by
    have hba : b + a = c := (add_comm b a).trans hab
    have hca : c + a = b := (add_comm c a).trans hac
    have hcb : c + b = a := (add_comm c b).trans hbc
    rintro u v (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl)
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl (by simp [x₀_eq_zero]))
    · exact Or.inr (Or.inr (Or.inl (by simp [x₀_eq_zero])))
    · exact Or.inr (Or.inr (Or.inr (by simp [x₀_eq_zero])))
    · exact Or.inr (Or.inl (by simp [x₀_eq_zero]))
    · exact Or.inl (ha.trans x₀_eq_zero.symm)
    · exact Or.inr (Or.inr (Or.inr hab))
    · exact Or.inr (Or.inr (Or.inl hac))
    · exact Or.inr (Or.inr (Or.inl (by simp [x₀_eq_zero])))
    · exact Or.inr (Or.inr (Or.inr hba))
    · exact Or.inl (hb.trans x₀_eq_zero.symm)
    · exact Or.inr (Or.inl hbc)
    · exact Or.inr (Or.inr (Or.inr (by simp [x₀_eq_zero])))
    · exact Or.inr (Or.inr (Or.inl hca))
    · exact Or.inr (Or.inl hcb)
    · exact Or.inl (hc.trans x₀_eq_zero.symm)
  neg_mem' := by
    intro u hu
    rwa [z2Pow_neg_eq_self]

/-- The subgroup $H_1 = \{x_0, x_1\} \in \mathfrak{A}_1$. -/
def H₁ : AddSubgroup Z2Cube := mkTwoSubgroup x₁ (by decide)

/-- The subgroup $H_2 = \{x_0, x_2\} \in \mathfrak{A}_1$. -/
def H₂ : AddSubgroup Z2Cube := mkTwoSubgroup x₂ (by decide)

/-- The subgroup $H_3 = \{x_0, x_3\} \in \mathfrak{A}_1$. -/
def H₃ : AddSubgroup Z2Cube := mkTwoSubgroup x₃ (by decide)

/-- The subgroup $H_4 = \{x_0, x_4\} \in \mathfrak{A}_1$. -/
def H₄ : AddSubgroup Z2Cube := mkTwoSubgroup x₄ (by decide)

/-- The subgroup $H_5 = \{x_0, x_5\} \in \mathfrak{A}_1$. -/
def H₅ : AddSubgroup Z2Cube := mkTwoSubgroup x₅ (by decide)

/-- The subgroup $H_6 = \{x_0, x_6\} \in \mathfrak{A}_1$. -/
def H₆ : AddSubgroup Z2Cube := mkTwoSubgroup x₆ (by decide)

/-- The subgroup $H_7 = \{x_0, x_7\} \in \mathfrak{A}_1$. -/
def H₇ : AddSubgroup Z2Cube := mkTwoSubgroup x₇ (by decide)

/-- The subgroup $K_1 = \{x_0, x_2, x_3, x_6\} \in \mathfrak{A}_2$. -/
def K₁ : AddSubgroup Z2Cube :=
  mkFourSubgroup x₂ x₃ x₆ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The subgroup $K_2 = \{x_0, x_1, x_3, x_5\} \in \mathfrak{A}_2$. -/
def K₂ : AddSubgroup Z2Cube :=
  mkFourSubgroup x₁ x₃ x₅ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The subgroup $K_3 = \{x_0, x_1, x_2, x_4\} \in \mathfrak{A}_2$. -/
def K₃ : AddSubgroup Z2Cube :=
  mkFourSubgroup x₁ x₂ x₄ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The subgroup $K_4 = \{x_0, x_1, x_6, x_7\} \in \mathfrak{A}_2$. -/
def K₄ : AddSubgroup Z2Cube :=
  mkFourSubgroup x₁ x₆ x₇ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The subgroup $K_5 = \{x_0, x_3, x_4, x_7\} \in \mathfrak{A}_2$. -/
def K₅ : AddSubgroup Z2Cube :=
  mkFourSubgroup x₃ x₄ x₇ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The subgroup $K_6 = \{x_0, x_2, x_5, x_7\} \in \mathfrak{A}_2$. -/
def K₆ : AddSubgroup Z2Cube :=
  mkFourSubgroup x₂ x₅ x₇ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The subgroup $K_7 = \{x_0, x_4, x_5, x_6\} \in \mathfrak{A}_2$. -/
def K₇ : AddSubgroup Z2Cube :=
  mkFourSubgroup x₄ x₅ x₆ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

@[simp] lemma mem_H₁_iff (x : Z2Cube) : x ∈ H₁ ↔ x = x₀ ∨ x = x₁ := Iff.rfl
@[simp] lemma mem_H₂_iff (x : Z2Cube) : x ∈ H₂ ↔ x = x₀ ∨ x = x₂ := Iff.rfl
@[simp] lemma mem_H₃_iff (x : Z2Cube) : x ∈ H₃ ↔ x = x₀ ∨ x = x₃ := Iff.rfl
@[simp] lemma mem_H₄_iff (x : Z2Cube) : x ∈ H₄ ↔ x = x₀ ∨ x = x₄ := Iff.rfl
@[simp] lemma mem_H₅_iff (x : Z2Cube) : x ∈ H₅ ↔ x = x₀ ∨ x = x₅ := Iff.rfl
@[simp] lemma mem_H₆_iff (x : Z2Cube) : x ∈ H₆ ↔ x = x₀ ∨ x = x₆ := Iff.rfl
@[simp] lemma mem_H₇_iff (x : Z2Cube) : x ∈ H₇ ↔ x = x₀ ∨ x = x₇ := Iff.rfl

@[simp] lemma mem_K₁_iff (x : Z2Cube) : x ∈ K₁ ↔ x = x₀ ∨ x = x₂ ∨ x = x₃ ∨ x = x₆ := Iff.rfl
@[simp] lemma mem_K₂_iff (x : Z2Cube) : x ∈ K₂ ↔ x = x₀ ∨ x = x₁ ∨ x = x₃ ∨ x = x₅ := Iff.rfl
@[simp] lemma mem_K₃_iff (x : Z2Cube) : x ∈ K₃ ↔ x = x₀ ∨ x = x₁ ∨ x = x₂ ∨ x = x₄ := Iff.rfl
@[simp] lemma mem_K₄_iff (x : Z2Cube) : x ∈ K₄ ↔ x = x₀ ∨ x = x₁ ∨ x = x₆ ∨ x = x₇ := Iff.rfl
@[simp] lemma mem_K₅_iff (x : Z2Cube) : x ∈ K₅ ↔ x = x₀ ∨ x = x₃ ∨ x = x₄ ∨ x = x₇ := Iff.rfl
@[simp] lemma mem_K₆_iff (x : Z2Cube) : x ∈ K₆ ↔ x = x₀ ∨ x = x₂ ∨ x = x₅ ∨ x = x₇ := Iff.rfl
@[simp] lemma mem_K₇_iff (x : Z2Cube) : x ∈ K₇ ↔ x = x₀ ∨ x = x₄ ∨ x = x₅ ∨ x = x₆ := Iff.rfl

instance instDecidableMemH₁ : DecidablePred (· ∈ H₁) :=
  fun x ↦ decidable_of_iff (x = x₀ ∨ x = x₁) (mem_H₁_iff x).symm

instance instDecidableMemH₂ : DecidablePred (· ∈ H₂) :=
  fun x ↦ decidable_of_iff (x = x₀ ∨ x = x₂) (mem_H₂_iff x).symm

instance instDecidableMemH₃ : DecidablePred (· ∈ H₃) :=
  fun x ↦ decidable_of_iff (x = x₀ ∨ x = x₃) (mem_H₃_iff x).symm

instance instDecidableMemH₄ : DecidablePred (· ∈ H₄) :=
  fun x ↦ decidable_of_iff (x = x₀ ∨ x = x₄) (mem_H₄_iff x).symm

instance instDecidableMemH₅ : DecidablePred (· ∈ H₅) :=
  fun x ↦ decidable_of_iff (x = x₀ ∨ x = x₅) (mem_H₅_iff x).symm

instance instDecidableMemH₆ : DecidablePred (· ∈ H₆) :=
  fun x ↦ decidable_of_iff (x = x₀ ∨ x = x₆) (mem_H₆_iff x).symm

instance instDecidableMemH₇ : DecidablePred (· ∈ H₇) :=
  fun x ↦ decidable_of_iff (x = x₀ ∨ x = x₇) (mem_H₇_iff x).symm

instance instDecidableMemK₁ : DecidablePred (· ∈ K₁) :=
  fun x ↦ decidable_of_iff (x = x₀ ∨ x = x₂ ∨ x = x₃ ∨ x = x₆) (mem_K₁_iff x).symm

instance instDecidableMemK₂ : DecidablePred (· ∈ K₂) :=
  fun x ↦ decidable_of_iff (x = x₀ ∨ x = x₁ ∨ x = x₃ ∨ x = x₅) (mem_K₂_iff x).symm

instance instDecidableMemK₃ : DecidablePred (· ∈ K₃) :=
  fun x ↦ decidable_of_iff (x = x₀ ∨ x = x₁ ∨ x = x₂ ∨ x = x₄) (mem_K₃_iff x).symm

instance instDecidableMemK₄ : DecidablePred (· ∈ K₄) :=
  fun x ↦ decidable_of_iff (x = x₀ ∨ x = x₁ ∨ x = x₆ ∨ x = x₇) (mem_K₄_iff x).symm

instance instDecidableMemK₅ : DecidablePred (· ∈ K₅) :=
  fun x ↦ decidable_of_iff (x = x₀ ∨ x = x₃ ∨ x = x₄ ∨ x = x₇) (mem_K₅_iff x).symm

instance instDecidableMemK₆ : DecidablePred (· ∈ K₆) :=
  fun x ↦ decidable_of_iff (x = x₀ ∨ x = x₂ ∨ x = x₅ ∨ x = x₇) (mem_K₆_iff x).symm

instance instDecidableMemK₇ : DecidablePred (· ∈ K₇) :=
  fun x ↦ decidable_of_iff (x = x₀ ∨ x = x₄ ∨ x = x₅ ∨ x = x₆) (mem_K₇_iff x).symm

private lemma subgroupCarrier_eq_of_mem_iff {K : AddSubgroup Z2Cube} {S : Finset Z2Cube}
    (hS : ∀ x : Z2Cube, x ∈ K ↔ x ∈ S) : subgroupCarrier K = S := by
  ext x
  simp [hS]

theorem subgroupCarrier_H₁ : subgroupCarrier H₁ = {x₀, x₁} :=
  subgroupCarrier_eq_of_mem_iff (by simp)

theorem subgroupCarrier_K₁ : subgroupCarrier K₁ = {x₀, x₂, x₃, x₆} :=
  subgroupCarrier_eq_of_mem_iff (by simp)

theorem subgroupCarrier_K₂ : subgroupCarrier K₂ = {x₀, x₁, x₃, x₅} :=
  subgroupCarrier_eq_of_mem_iff (by simp)

theorem subgroupCarrier_K₃ : subgroupCarrier K₃ = {x₀, x₁, x₂, x₄} :=
  subgroupCarrier_eq_of_mem_iff (by simp)

theorem subgroupCarrier_K₄ : subgroupCarrier K₄ = {x₀, x₁, x₆, x₇} :=
  subgroupCarrier_eq_of_mem_iff (by simp)

theorem subgroupCarrier_K₅ : subgroupCarrier K₅ = {x₀, x₃, x₄, x₇} :=
  subgroupCarrier_eq_of_mem_iff (by simp)

theorem subgroupCarrier_K₆ : subgroupCarrier K₆ = {x₀, x₂, x₅, x₇} :=
  subgroupCarrier_eq_of_mem_iff (by simp)

theorem subgroupCarrier_K₇ : subgroupCarrier K₇ = {x₀, x₄, x₅, x₆} :=
  subgroupCarrier_eq_of_mem_iff (by simp)

theorem H₁_mem_A1 : H₁ ∈ A1 := by
  simp only [mem_A1_iff_card, subgroupCarrier_H₁]; decide

theorem H₂_mem_A1 : H₂ ∈ A1 := by
  have hc : subgroupCarrier H₂ = {x₀, x₂} := subgroupCarrier_eq_of_mem_iff (by simp)
  simp only [mem_A1_iff_card, hc]; decide

theorem H₃_mem_A1 : H₃ ∈ A1 := by
  have hc : subgroupCarrier H₃ = {x₀, x₃} := subgroupCarrier_eq_of_mem_iff (by simp)
  simp only [mem_A1_iff_card, hc]; decide

theorem H₄_mem_A1 : H₄ ∈ A1 := by
  have hc : subgroupCarrier H₄ = {x₀, x₄} := subgroupCarrier_eq_of_mem_iff (by simp)
  simp only [mem_A1_iff_card, hc]; decide

theorem H₅_mem_A1 : H₅ ∈ A1 := by
  have hc : subgroupCarrier H₅ = {x₀, x₅} := subgroupCarrier_eq_of_mem_iff (by simp)
  simp only [mem_A1_iff_card, hc]; decide

theorem H₆_mem_A1 : H₆ ∈ A1 := by
  have hc : subgroupCarrier H₆ = {x₀, x₆} := subgroupCarrier_eq_of_mem_iff (by simp)
  simp only [mem_A1_iff_card, hc]; decide

theorem H₇_mem_A1 : H₇ ∈ A1 := by
  have hc : subgroupCarrier H₇ = {x₀, x₇} := subgroupCarrier_eq_of_mem_iff (by simp)
  simp only [mem_A1_iff_card, hc]; decide

theorem K₁_mem_A2 : K₁ ∈ A2 := by
  simp only [mem_A2_iff_card, subgroupCarrier_K₁]; decide

theorem K₂_mem_A2 : K₂ ∈ A2 := by
  simp only [mem_A2_iff_card, subgroupCarrier_K₂]; decide

theorem K₃_mem_A2 : K₃ ∈ A2 := by
  simp only [mem_A2_iff_card, subgroupCarrier_K₃]; decide

theorem K₄_mem_A2 : K₄ ∈ A2 := by
  simp only [mem_A2_iff_card, subgroupCarrier_K₄]; decide

theorem K₅_mem_A2 : K₅ ∈ A2 := by
  simp only [mem_A2_iff_card, subgroupCarrier_K₅]; decide

theorem K₆_mem_A2 : K₆ ∈ A2 := by
  simp only [mem_A2_iff_card, subgroupCarrier_K₆]; decide

theorem K₇_mem_A2 : K₇ ∈ A2 := by
  simp only [mem_A2_iff_card, subgroupCarrier_K₇]; decide

theorem disjoint_H1_K1 : Disjoint H₁ K₁ := by
  rw [AddSubgroup.disjoint_def]
  intro x hx1 hx2
  rw [mem_H₁_iff] at hx1
  rw [mem_K₁_iff] at hx2
  rcases hx1 with rfl | rfl
  · exact x₀_eq_zero
  · rcases hx2 with h | h | h | h <;> exact absurd h (by decide)

private lemma cosetCompl_eq_of_mem_iff {K : AddSubgroup Z2Cube} {S : Finset Z2Cube}
    (hS : ∀ x : Z2Cube, x ∉ K ↔ x ∈ S) : cosetCompl K = S := by
  ext x
  simp [hS]

theorem cosetCompl_K₁ : cosetCompl K₁ = {x₁, x₄, x₅, x₇} :=
  cosetCompl_eq_of_mem_iff fun x ↦ by
    rw [mem_K₁_iff]; fin_cases x <;> decide

theorem cosetCompl_K₂ : cosetCompl K₂ = {x₂, x₄, x₆, x₇} :=
  cosetCompl_eq_of_mem_iff fun x ↦ by
    rw [mem_K₂_iff]; fin_cases x <;> decide

theorem cosetCompl_K₃ : cosetCompl K₃ = {x₃, x₅, x₆, x₇} :=
  cosetCompl_eq_of_mem_iff fun x ↦ by
    rw [mem_K₃_iff]; fin_cases x <;> decide

theorem cosetCompl_K₄ : cosetCompl K₄ = {x₂, x₃, x₄, x₅} :=
  cosetCompl_eq_of_mem_iff fun x ↦ by
    rw [mem_K₄_iff]; fin_cases x <;> decide

theorem cosetCompl_K₅ : cosetCompl K₅ = {x₁, x₂, x₅, x₆} :=
  cosetCompl_eq_of_mem_iff fun x ↦ by
    rw [mem_K₅_iff]; fin_cases x <;> decide

theorem cosetCompl_K₆ : cosetCompl K₆ = {x₁, x₃, x₄, x₆} :=
  cosetCompl_eq_of_mem_iff fun x ↦ by
    rw [mem_K₆_iff]; fin_cases x <;> decide

theorem cosetCompl_K₇ : cosetCompl K₇ = {x₁, x₂, x₃, x₇} :=
  cosetCompl_eq_of_mem_iff fun x ↦ by
    rw [mem_K₇_iff]; fin_cases x <;> decide

/-- Exhaustive $8$-case disjunction over the elements $x_0, \ldots, x_7$ of $\mathbb{Z}_2^3$. -/
theorem z2Cube_cases (x : Z2Cube) :
    x = x₀ ∨ x = x₁ ∨ x = x₂ ∨ x = x₃ ∨ x = x₄ ∨ x = x₅ ∨ x = x₆ ∨ x = x₇ := by
  fin_cases x <;> decide

private lemma addSubgroup_eq_of_carrier_eq {H L : AddSubgroup Z2Cube}
    (h : subgroupCarrier H = subgroupCarrier L) : H = L := by
  ext x
  have hx : x ∈ subgroupCarrier H ↔ x ∈ subgroupCarrier L := by rw [h]
  simpa using hx

/-- Complete classification of $\mathfrak{A}_1$: the subgroups of order $2$ in $\mathbb{Z}_2^3$
are precisely $H_1, \ldots, H_7$. -/
theorem mem_A1_iff (H : AddSubgroup Z2Cube) :
    H ∈ A1 ↔ H = H₁ ∨ H = H₂ ∨ H = H₃ ∨ H = H₄ ∨ H = H₅ ∨ H = H₆ ∨ H = H₇ := by
  constructor
  · intro hH
    have hcard : (subgroupCarrier H).card = 2 := (mem_A1_iff_card H).mp hH
    obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hcard
    have h0 : x₀ ∈ subgroupCarrier H := by simp [x₀_eq_zero]
    rw [huv_eq, Finset.mem_insert, Finset.mem_singleton] at h0
    obtain ⟨g, hg0, hcarr⟩ : ∃ g : Z2Cube, g ≠ x₀ ∧ subgroupCarrier H = {x₀, g} := by
      rcases h0 with rfl | rfl
      · exact ⟨v, huv.symm, huv_eq⟩
      · exact ⟨u, huv, by rw [huv_eq, Finset.pair_comm]⟩
    have hH_eq : ∀ L : AddSubgroup Z2Cube, subgroupCarrier L = {x₀, g} → H = L :=
      fun L hL ↦ addSubgroup_eq_of_carrier_eq (hcarr.trans hL.symm)
    rcases z2Cube_cases g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hg0
    · exact Or.inl (hH_eq H₁ (subgroupCarrier_eq_of_mem_iff (by simp)))
    · exact Or.inr (Or.inl (hH_eq H₂ (subgroupCarrier_eq_of_mem_iff (by simp))))
    · exact Or.inr (Or.inr (Or.inl (hH_eq H₃ (subgroupCarrier_eq_of_mem_iff (by simp)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hH_eq H₄ (subgroupCarrier_eq_of_mem_iff (by simp))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (hH_eq H₅ (subgroupCarrier_eq_of_mem_iff (by simp)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (hH_eq H₆ (subgroupCarrier_eq_of_mem_iff (by simp))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (hH_eq H₇ (subgroupCarrier_eq_of_mem_iff (by simp))))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact H₁_mem_A1 | exact H₂_mem_A1 | exact H₃_mem_A1 | exact H₄_mem_A1
            | exact H₅_mem_A1 | exact H₆_mem_A1 | exact H₇_mem_A1

private def matchesFour (S : Finset Z2Cube) (u v : Z2Cube) : Bool :=
  [x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇].all fun x ↦
    decide (x ∈ S) == decide (x = x₀ ∨ x = u ∨ x = v ∨ x = u + v)

private lemma forall_mem_iff_of_matchesFour {K : AddSubgroup Z2Cube} {S : Finset Z2Cube}
    (hKS : ∀ x : Z2Cube, x ∈ K ↔ x ∈ S) {u v : Z2Cube} (hm : matchesFour S u v = true)
    (x : Z2Cube) :
    x ∈ K ↔ x = x₀ ∨ x = u ∨ x = v ∨ x = u + v := by
  rw [hKS]
  simp only [matchesFour, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_decide] at hm
  rcases hm with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  rcases z2Cube_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

private lemma z2Cube_four_subgroup_cases : ∀ u v : Z2Cube, u ≠ x₀ → v ≠ x₀ → u ≠ v →
    (∀ x : Z2Cube, x ∈ K₁ ↔ x = x₀ ∨ x = u ∨ x = v ∨ x = u + v) ∨
    (∀ x : Z2Cube, x ∈ K₂ ↔ x = x₀ ∨ x = u ∨ x = v ∨ x = u + v) ∨
    (∀ x : Z2Cube, x ∈ K₃ ↔ x = x₀ ∨ x = u ∨ x = v ∨ x = u + v) ∨
    (∀ x : Z2Cube, x ∈ K₄ ↔ x = x₀ ∨ x = u ∨ x = v ∨ x = u + v) ∨
    (∀ x : Z2Cube, x ∈ K₅ ↔ x = x₀ ∨ x = u ∨ x = v ∨ x = u + v) ∨
    (∀ x : Z2Cube, x ∈ K₆ ↔ x = x₀ ∨ x = u ∨ x = v ∨ x = u + v) ∨
    (∀ x : Z2Cube, x ∈ K₇ ↔ x = x₀ ∨ x = u ∨ x = v ∨ x = u + v) := by
  intro u v hu0 hv0 huv
  have hbool :
      (matchesFour {x₀, x₂, x₃, x₆} u v || matchesFour {x₀, x₁, x₃, x₅} u v ||
       matchesFour {x₀, x₁, x₂, x₄} u v || matchesFour {x₀, x₁, x₆, x₇} u v ||
       matchesFour {x₀, x₃, x₄, x₇} u v || matchesFour {x₀, x₂, x₅, x₇} u v ||
       matchesFour {x₀, x₄, x₅, x₆} u v) = true := by
    rcases z2Cube_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases z2Cube_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hu0
      | exact absurd rfl hv0
      | exact absurd rfl huv
      | rfl
  simp only [Bool.or_eq_true] at hbool
  rcases hbool with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
  · exact Or.inl (forall_mem_iff_of_matchesFour (by simp) h1)
  · exact Or.inr (Or.inl (forall_mem_iff_of_matchesFour (by simp) h2))
  · exact Or.inr (Or.inr (Or.inl (forall_mem_iff_of_matchesFour (by simp) h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (forall_mem_iff_of_matchesFour (by simp) h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (forall_mem_iff_of_matchesFour (by simp) h5)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (forall_mem_iff_of_matchesFour (by simp) h6))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (forall_mem_iff_of_matchesFour (by simp) h7))))))

/-- Complete classification of $\mathfrak{A}_2$: the subgroups of order $4$ in $\mathbb{Z}_2^3$
are precisely $K_1, \ldots, K_7$. -/
theorem mem_A2_iff (K : AddSubgroup Z2Cube) :
    K ∈ A2 ↔ K = K₁ ∨ K = K₂ ∨ K = K₃ ∨ K = K₄ ∨ K = K₅ ∨ K = K₆ ∨ K = K₇ := by
  constructor
  · intro hK
    have hcard : (subgroupCarrier K).card = 4 := (mem_A2_iff_card K).mp hK
    have h0 : x₀ ∈ subgroupCarrier K := by simp [x₀_eq_zero]
    have herase : ((subgroupCarrier K).erase x₀).card = 3 := by
      rw [Finset.card_erase_of_mem h0, hcard]
    obtain ⟨a, b, c, hab, hac, hbc, habc⟩ := Finset.card_eq_three.mp herase
    have ha_mem : a ∈ (subgroupCarrier K).erase x₀ := by simp [habc]
    have hb_mem : b ∈ (subgroupCarrier K).erase x₀ := by simp [habc]
    have hc_mem : c ∈ (subgroupCarrier K).erase x₀ := by simp [habc]
    have ha0 : a ≠ x₀ := (Finset.mem_erase.mp ha_mem).1
    have hb0 : b ≠ x₀ := (Finset.mem_erase.mp hb_mem).1
    have haK : a ∈ K := (mem_subgroupCarrier_iff K a).mp (Finset.mem_erase.mp ha_mem).2
    have hbK : b ∈ K := (mem_subgroupCarrier_iff K b).mp (Finset.mem_erase.mp hb_mem).2
    have hcarr : subgroupCarrier K = {x₀, a, b, c} := by rw [← Finset.insert_erase h0, habc]
    have habK : a + b ∈ subgroupCarrier K :=
      (mem_subgroupCarrier_iff K (a + b)).mpr (K.add_mem haK hbK)
    rw [hcarr] at habK
    have hab_c : a + b = c := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at habK
      rcases habK with h1 | h2 | h3 | h4
      · exfalso
        have heq : b = a := by
          calc b = a + (a + b) := by rw [← add_assoc, z2Pow_add_self, zero_add]
            _ = a + x₀ := by rw [h1]
            _ = a := by rw [x₀_eq_zero, add_zero]
        exact hab heq.symm
      · exfalso; apply hb0
        calc b = a + (a + b) := by rw [← add_assoc, z2Pow_add_self, zero_add]
          _ = a + a := by rw [h2]
          _ = x₀ := (z2Pow_add_self a).trans x₀_eq_zero.symm
      · exfalso; apply ha0
        calc a = (a + b) + b := by rw [add_assoc, z2Pow_add_self, add_zero]
          _ = b + b := by rw [h3]
          _ = x₀ := (z2Pow_add_self b).trans x₀_eq_zero.symm
      · exact h4
    have hcarr' : subgroupCarrier K = {x₀, a, b, a + b} := by rw [hcarr, hab_c]
    have hK_eq : ∀ L : AddSubgroup Z2Cube,
        (∀ x : Z2Cube, x ∈ L ↔ x = x₀ ∨ x = a ∨ x = b ∨ x = a + b) → K = L :=
      fun L hL ↦ addSubgroup_eq_of_carrier_eq
        (hcarr'.trans (subgroupCarrier_eq_of_mem_iff (fun x ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hL x)).symm)
    rcases z2Cube_four_subgroup_cases a b ha0 hb0 hab with h1 | h2 | h3 | h4 | h5 | h6 | h7
    · exact Or.inl (hK_eq K₁ h1)
    · exact Or.inr (Or.inl (hK_eq K₂ h2))
    · exact Or.inr (Or.inr (Or.inl (hK_eq K₃ h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hK_eq K₄ h4))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hK_eq K₅ h5)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hK_eq K₆ h6))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hK_eq K₇ h7))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact K₁_mem_A2
    · exact K₂_mem_A2
    · exact K₃_mem_A2
    · exact K₄_mem_A2
    · exact K₅_mem_A2
    · exact K₆_mem_A2
    · exact K₇_mem_A2

private lemma ne_of_mem_notMem {H L : AddSubgroup Z2Cube} (x : Z2Cube) (hxH : x ∈ H)
    (hxL : x ∉ L) : H ≠ L :=
  fun h ↦ hxL (h ▸ hxH)

private lemma card_seven_of_ne {α : Type*} [DecidableEq α] {a₁ a₂ a₃ a₄ a₅ a₆ a₇ : α}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄) (h15 : a₁ ≠ a₅) (h16 : a₁ ≠ a₆)
    (h17 : a₁ ≠ a₇) (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h25 : a₂ ≠ a₅) (h26 : a₂ ≠ a₆)
    (h27 : a₂ ≠ a₇) (h34 : a₃ ≠ a₄) (h35 : a₃ ≠ a₅) (h36 : a₃ ≠ a₆) (h37 : a₃ ≠ a₇)
    (h45 : a₄ ≠ a₅) (h46 : a₄ ≠ a₆) (h47 : a₄ ≠ a₇) (h56 : a₅ ≠ a₆) (h57 : a₅ ≠ a₇)
    (h67 : a₆ ≠ a₇) :
    ({a₁, a₂, a₃, a₄, a₅, a₆, a₇} : Finset α).card = 7 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] <;>
    tauto

private lemma mkTwoSubgroup_ne_of_ne {g₁ g₂ : Z2Cube} {hg₁ : g₁ + g₁ = 0} {hg₂ : g₂ + g₂ = 0}
    (h10 : g₁ ≠ x₀) (h12 : g₁ ≠ g₂) :
    mkTwoSubgroup g₁ hg₁ ≠ mkTwoSubgroup g₂ hg₂ := by
  intro h
  have hm : g₁ ∈ mkTwoSubgroup g₂ hg₂ := by
    rw [← h]
    exact Or.inr rfl
  rcases hm with hm | hm
  · exact h10 hm
  · exact h12 hm

private lemma not_mem_K_of_decide {a b c x : Z2Cube} {ha : a + a = 0} {hb : b + b = 0}
    {hc : c + c = 0} {hab : a + b = c} {hac : a + c = b} {hbc : b + c = a}
    (h : x ≠ x₀ ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c) :
    x ∉ mkFourSubgroup a b c ha hb hc hab hac hbc := by
  rintro (rfl | rfl | rfl | rfl)
  · exact h.1 rfl
  · exact h.2.1 rfl
  · exact h.2.2.1 rfl
  · exact h.2.2.2 rfl

/-- The family $\mathfrak{A}_1$ of order-$2$ subgroups of $\mathbb{Z}_2^3$ has cardinality $7$. -/
theorem A1_card : A1.card = 7 := by
  classical
  have hA1 : A1 = ({H₁, H₂, H₃, H₄, H₅, H₆, H₇} : Finset (AddSubgroup Z2Cube)) := by
    ext H
    rw [mem_A1_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [hA1]
  refine card_seven_of_ne ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    exact mkTwoSubgroup_ne_of_ne (by decide) (by decide)

/-- The family $\mathfrak{A}_2$ of order-$4$ subgroups of $\mathbb{Z}_2^3$ has cardinality $7$. -/
theorem A2_card : A2.card = 7 := by
  classical
  have hA2 : A2 = ({K₁, K₂, K₃, K₄, K₅, K₆, K₇} : Finset (AddSubgroup Z2Cube)) := by
    ext K
    rw [mem_A2_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [hA2]
  refine card_seven_of_ne ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ne_of_mem_notMem x₂ (Or.inr (Or.inl rfl)) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₃ (Or.inr (Or.inr (Or.inl rfl))) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₂ (Or.inr (Or.inl rfl)) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₂ (Or.inr (Or.inl rfl)) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₃ (Or.inr (Or.inr (Or.inl rfl))) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₂ (Or.inr (Or.inl rfl)) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₃ (Or.inr (Or.inr (Or.inl rfl))) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₃ (Or.inr (Or.inr (Or.inl rfl))) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₁ (Or.inr (Or.inl rfl)) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₁ (Or.inr (Or.inl rfl)) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₁ (Or.inr (Or.inl rfl)) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₂ (Or.inr (Or.inr (Or.inl rfl))) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₁ (Or.inr (Or.inl rfl)) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₁ (Or.inr (Or.inl rfl)) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₁ (Or.inr (Or.inl rfl)) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₁ (Or.inr (Or.inl rfl)) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₁ (Or.inr (Or.inl rfl)) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₁ (Or.inr (Or.inl rfl)) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₃ (Or.inr (Or.inl rfl)) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₃ (Or.inr (Or.inl rfl)) (not_mem_K_of_decide (by decide))
  · exact ne_of_mem_notMem x₂ (Or.inr (Or.inl rfl)) (not_mem_K_of_decide (by decide))

end Subgroups

end Papers.arxiv_2212_05325
