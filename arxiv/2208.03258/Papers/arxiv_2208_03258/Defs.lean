module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Roche-Newton, Audie Warren, "A
   convex set with a rich difference", arXiv:2208.03258, https://arxiv.org/abs/2208.03258.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ConvexFinset
public import PaperLib.Combinatorics.DifferenceSet.Defs
public import PaperLib.Combinatorics.DifferenceSet.DillonDihedral
public import Mathlib.Combinatorics.Additive.Energy

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Introductory Definitions and Energy–Difference Bounds for Convex Sets

This module formalizes the introductory definitions, additive-energy identities, and
Cauchy–Schwarz difference-set bounds from the Introduction of Oliver Roche-Newton and Audie
Warren, *A convex set with a rich difference* (`arXiv:2208.03258`).

## Main declarations

* `Papers.arxiv_2208_03258.exists_strictConvexOn_strictMono_of_isAddConvex`: characterization of
  additively convex finite subsets of `ℝ` as images of `{1, ..., |A|}` under a globally
  strictly convex and strictly increasing function `f : ℝ → ℝ`.
* `Papers.arxiv_2208_03258.sum_addDiffCount_eq_sq`: total mass identity
  `∑ x ∈ A - A, r_{A - A}(x) = |A| ^ 2`.
* `Papers.arxiv_2208_03258.sum_sq_addDiffCount_eq_addEnergy`: additive energy identity
  `∑ x ∈ A - A, r_{A - A}(x) ^ 2 = E[A]`.
* `Papers.arxiv_2208_03258.addEnergy_le_of_addDiffCount_le`: upper bound
  `E[A] ≤ 2 * |A| ^ (3 - c)` assuming `r_{A - A}(x) ≤ |A| ^ (1 - c)` for all `x ∈ A - A \ {0}`
  and `c ≤ 1`.
* `Papers.arxiv_2208_03258.card_sub_ge_of_addDiffCount_le`: Cauchy–Schwarz lower bound
  `(1 / 2) * |A| ^ (1 + c) ≤ |A - A|` under the same uniform difference multiplicity bound.

## Source correspondence

* `main.tex`, Introduction:
  * `exists_strictConvexOn_strictMono_of_isAddConvex`: characterization of convex subsets of `ℝ`
    as images `f({1, ..., n})` of strictly convex functions.
  * `sum_sq_addDiffCount_eq_addEnergy`: identity `E(A) = ∑_x r_{A - A}(x)^2`.
  * `addEnergy_le_of_addDiffCount_le`: implication `r_{A - A}(x) ≤ |A|^{1 - c} (x ≠ 0) ⟹
    E(A) ≪ |A|^{3 - c}`.
  * `card_sub_ge_of_addDiffCount_le`: implication `E(A) ≪ |A|^{3 - c} ⟹ |A - A| ≫ |A|^{1 + c}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise Combinatorics.Additive

namespace Papers.arxiv_2208_03258

/-- A finite subset `A ⊆ ℝ` is additively convex if and only if it is the image of
`{1, ..., |A|}` under a globally strictly convex and strictly increasing function `f : ℝ → ℝ`. -/
theorem exists_strictConvexOn_strictMono_of_isAddConvex {A : Finset ℝ} :
    A.IsAddConvex ↔
      ∃ f : ℝ → ℝ, StrictConvexOn ℝ Set.univ f ∧ StrictMono f ∧
        A = (Finset.Icc 1 A.card).image (fun k : ℕ ↦ f k) :=
  Finset.isAddConvex_iff_exists_strictConvexOn_strictMono

/-- Summing the difference representation count `r_{A - A}(x)` over all `x ∈ A - A` equals
`|A| ^ 2`. -/
theorem sum_addDiffCount_eq_sq {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    ∑ x ∈ A - A, Finset.addDiffCount A A x = A.card ^ 2 := by
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun p : G × G ↦ p.1 - p.2) (s := A ×ˢ A) (t := A - A)
    (fun p hp ↦ Finset.sub_mem_sub (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2)
  rw [Finset.card_product, ← sq] at hpart
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hpart.symm
  simp only [Finset.addDiffCount_def, sub_eq_add_neg]

private lemma addEnergy_image_neg_right {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) :
    Finset.addEnergy A (A.image (-·)) = Finset.addEnergy A A := by
  rw [Finset.addEnergy_eq_card_filter, Finset.addEnergy_eq_card_filter]
  refine Finset.card_bij (fun x _ ↦ ((x.1.1, -x.2.2), (x.2.1, -x.1.2))) ?_
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ h ↦ by
      simp only [Prod.mk.injEq, neg_inj] at h
      exact Prod.ext (Prod.ext h.1.1 h.2.2) (Prod.ext h.2.1 h.1.2)) ?_
  · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hx
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product,
      Finset.mem_image, Finset.mem_image] at hx
    rcases hx.1.1.2 with ⟨y₁, hy₁, rfl⟩
    rcases hx.1.2.2 with ⟨y₂, hy₂, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hx.1.1.1, by simpa using hy₂⟩,
        Finset.mem_product.mpr ⟨hx.1.2.1, by simpa using hy₁⟩⟩, ?_⟩
    dsimp at hx ⊢
    calc
      a₁ + - -y₂ = (a₁ + -y₁) + y₁ + y₂ := by abel
      _ = (a₂ + -y₂) + y₁ + y₂ := by rw [hx.2]
      _ = a₂ + - -y₁ := by abel
  · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hx
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product] at hx
    refine ⟨((a₁, -b₂), (a₂, -b₁)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hx.1.1.1, Finset.mem_image_of_mem _ hx.1.2.2⟩,
        Finset.mem_product.mpr ⟨hx.1.2.1, Finset.mem_image_of_mem _ hx.1.1.2⟩⟩, ?_⟩, by simp⟩
    dsimp at hx ⊢
    calc
      a₁ + -b₂ = (a₁ + b₁) - b₁ - b₂ := by abel
      _ = (a₂ + b₂) - b₁ - b₂ := by rw [hx.2]
      _ = a₂ + -b₁ := by abel

/-- The additive energy `E[A]` of a finite subset `A` of an additive commutative group equals
`∑ x ∈ A - A, r_{A - A}(x) ^ 2`. -/
theorem sum_sq_addDiffCount_eq_addEnergy {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) :
    ∑ x ∈ A - A, Finset.addDiffCount A A x ^ 2 = Finset.addEnergy A A := by
  have hneg : A.image (-·) = -A := by
    ext y
    rw [Finset.mem_image, Finset.mem_neg]
  rw [← addEnergy_image_neg_right, Finset.addEnergy_eq_sum_sq', sub_eq_add_neg A A, ← hneg]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg (· ^ 2) ?_
  rw [Finset.addDiffCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.1, -p.2)) ?_
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Prod.mk.inj h).1 (neg_injective (Prod.mk.inj h).2)) ?_
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hp.1.1, Finset.mem_image_of_mem _ hp.1.2⟩, hp.2⟩
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp
    rcases hp.1.2 with ⟨y, hy, rfl⟩
    exact ⟨(a, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.1, hy⟩, hp.2⟩, by simp⟩

/-- If every nonzero difference `x ∈ A - A` has at most `|A| ^ (1 - c)` representations in
`A ×ˢ A` with `c ≤ 1`, then the additive energy satisfies `E[A] ≤ 2 * |A| ^ (3 - c)`. -/
theorem addEnergy_le_of_addDiffCount_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) {c : ℝ} (hc : c ≤ 1)
    (hdiff : ∀ x ∈ A - A, x ≠ 0 → (Finset.addDiffCount A A x : ℝ) ≤ (A.card : ℝ) ^ (1 - c)) :
    (Finset.addEnergy A A : ℝ) ≤ 2 * (A.card : ℝ) ^ (3 - c) := by
  have ⟨a₀, ha₀⟩ := hA
  have h0mem : (0 : G) ∈ A - A := sub_self a₀ ▸ Finset.sub_mem_sub ha₀ ha₀
  have hNpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hN1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hA.card_pos
  have heq : (Finset.addEnergy A A : ℝ) = ∑ x ∈ A - A, (Finset.addDiffCount A A x : ℝ) ^ 2 := by
    exact_mod_cast (sum_sq_addDiffCount_eq_addEnergy A).symm
  rw [heq, ← Finset.add_sum_erase (A - A) (fun x ↦ (Finset.addDiffCount A A x : ℝ) ^ 2) h0mem]
  have hzero : (Finset.addDiffCount A A 0 : ℝ) ^ 2 ≤ (A.card : ℝ) ^ (3 - c) := by
    rw [Finset.addDiffCount_self_zero, ← Real.rpow_natCast (A.card : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num; linarith)
  have hnonzero :
      ∑ x ∈ (A - A).erase 0, (Finset.addDiffCount A A x : ℝ) ^ 2 ≤ (A.card : ℝ) ^ (3 - c) := by
    calc
      ∑ x ∈ (A - A).erase 0, (Finset.addDiffCount A A x : ℝ) ^ 2
        ≤ ∑ x ∈ (A - A).erase 0, (Finset.addDiffCount A A x : ℝ) * (A.card : ℝ) ^ (1 - c) := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_left
              (hdiff x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
              (Nat.cast_nonneg _)
      _ = (∑ x ∈ (A - A).erase 0, (Finset.addDiffCount A A x : ℝ)) * (A.card : ℝ) ^ (1 - c) :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ x ∈ A - A, (Finset.addDiffCount A A x : ℝ)) * (A.card : ℝ) ^ (1 - c) :=
            mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                fun _ _ _ ↦ Nat.cast_nonneg _)
              (Real.rpow_nonneg hNpos.le _)
      _ = (A.card : ℝ) ^ (3 - c) := by
            have hsum : (∑ x ∈ A - A, (Finset.addDiffCount A A x : ℝ)) = (A.card : ℝ) ^ 2 := by
              exact_mod_cast sum_addDiffCount_eq_sq A
            rw [hsum, ← Real.rpow_natCast (A.card : ℝ) 2, ← Real.rpow_add hNpos]
            congr 1; norm_num; ring
  linarith

/-- If every nonzero difference `x ∈ A - A` has at most `|A| ^ (1 - c)` representations in
`A ×ˢ A` with `c ≤ 1`, then the difference set satisfies
`(1 / 2) * |A| ^ (1 + c) ≤ |A - A|`. -/
theorem card_sub_ge_of_addDiffCount_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) {c : ℝ} (hc : c ≤ 1)
    (hdiff : ∀ x ∈ A - A, x ≠ 0 → (Finset.addDiffCount A A x : ℝ) ≤ (A.card : ℝ) ^ (1 - c)) :
    (1 / 2 : ℝ) * (A.card : ℝ) ^ (1 + c) ≤ ((A - A).card : ℝ) := by
  have hNpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (A - A) (fun x ↦ (Finset.addDiffCount A A x : ℝ)) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
  have hsum : (∑ x ∈ A - A, (Finset.addDiffCount A A x : ℝ)) = (A.card : ℝ) ^ 2 := by
    exact_mod_cast sum_addDiffCount_eq_sq A
  have hsq : (∑ x ∈ A - A, (Finset.addDiffCount A A x : ℝ) ^ 2) = (Finset.addEnergy A A : ℝ) := by
    exact_mod_cast sum_sq_addDiffCount_eq_addEnergy A
  rw [hsum, hsq, mul_comm (Finset.addEnergy A A : ℝ)] at hcs
  have henergy := addEnergy_le_of_addDiffCount_le hA hc hdiff
  have hmul : ((A.card : ℝ) ^ 2) ^ 2 ≤
      ((A - A).card : ℝ) * (2 * (A.card : ℝ) ^ (3 - c)) :=
    hcs.trans (mul_le_mul_of_nonneg_left henergy (Nat.cast_nonneg _))
  have hlhs : ((A.card : ℝ) ^ 2) ^ 2 =
      ((1 / 2 : ℝ) * (A.card : ℝ) ^ (1 + c)) * (2 * (A.card : ℝ) ^ (3 - c)) := by
    calc
      ((A.card : ℝ) ^ 2) ^ 2 = (A.card : ℝ) ^ (4 : ℝ) := by
        rw [show ((A.card : ℝ) ^ 2) ^ 2 = (A.card : ℝ) ^ (4 : ℕ) by ring,
          ← Real.rpow_natCast (A.card : ℝ) 4]
        norm_num
      _ = (A.card : ℝ) ^ ((1 + c) + (3 - c)) := by congr 1; ring
      _ = (A.card : ℝ) ^ (1 + c) * (A.card : ℝ) ^ (3 - c) := Real.rpow_add hNpos _ _
      _ = ((1 / 2 : ℝ) * (A.card : ℝ) ^ (1 + c)) * (2 * (A.card : ℝ) ^ (3 - c)) := by ring
  rw [hlhs] at hmul
  exact le_of_mul_le_mul_right hmul (by positivity)

end Papers.arxiv_2208_03258
