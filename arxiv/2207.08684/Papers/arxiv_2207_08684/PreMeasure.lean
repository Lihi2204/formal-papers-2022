module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, Max Zeuner, "Pre-measure
   spaces and pre-integration spaces in predicative Bishop-Cheng measure theory",
   arXiv:2207.08684v4, https://arxiv.org/abs/2207.08684, DOI:
   https://doi.org/10.46298/lmcs-20(4:2)2024. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2207_08684.ComplementedFamily

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Pre-Measure Spaces

This module formalizes the core definitions and lattice/order theory of Section 6 of Petrakis
and Zeuner, *Pre-measure spaces and pre-integration spaces in predicative Bishop-Cheng measure
theory*, defining pre-measure spaces with either `(PMS_2^*)` or `(PMS_2)`, the induced index order
`indexLE`, lattice laws, non-absorption, and the repaired order characterization + disproofs for
Corollary 6.4(ii).

## Main declarations

- `Papers.arxiv_2207_08684.BishopMeasure.iterBinOp`: finite 0-indexed iteration of a binary
  operation along `ℕ → α`
- `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpaceStar`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpace`,
  `Papers.arxiv_2207_08684.BishopMeasure.oneComplFamily`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpace.toStar`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpaceStar.indexLE`
- `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpaceStar.orOp_congr`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpaceStar.andOp_congr`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpaceStar.diffOp_congr`, lattice laws
  (`orOp_*`, `andOp_*`),
  and `Papers.arxiv_2207_08684.BishopMeasure.not_preMeasure_absorption`
- `Papers.arxiv_2207_08684.BishopMeasure.not_indexLE_imp_complSubsetLE`,
  `Papers.arxiv_2207_08684.BishopMeasure.not_complSubsetLE_imp_indexLE`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpaceStar.indexLE_iff_pos_le_and_neg_le_dom`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpaceStar` order characterizations
  (`indexLE_iff_complSubset_le_of_dom_equiv`, `indexLE_iff_complSubset_le_of_isTotal`),
  and non-vacuity witness `Papers.arxiv_2207_08684.BishopMeasure.fin4_partialPreMeasure_exists`

## Source correspondence

`PetrakisZeuner.tex` (Section 6, lines 1860–2017):
- Definition 6.2 (lines 1945–1980) and Remark 6.3 (lines 1982–1986): `iterBinOp`,
  `PreMeasureSpaceStar`, `PreMeasureSpace`, `oneComplFamily`, `PreMeasureSpace.toStar`,
  `PreMeasureSpaceStar.indexLE`.
- Corollary 6.4 (lines 1991–2017): `(i)` congruence and distributive lattice laws (`orOp_*`,
  `andOp_*`, `diffOp_congr`, `not_preMeasure_absorption`); `(ii)` (lines 1997–1998) disproofs
  `not_indexLE_imp_complSubsetLE` and `not_complSubsetLE_imp_indexLE`, plus repaired
  characterizations `indexLE_iff_pos_le_and_neg_le_dom`,
  `indexLE_iff_complSubset_le_of_dom_equiv`, `indexLE_iff_complSubset_le_of_isTotal`.

## Formalization Notes

In Corollary 6.4(ii) (`PetrakisZeuner.tex:1997-1998`), the bidirectional claim
`i ≤ j ↔ λ₀(i) ⊆ λ₀(j)` is false in both directions for general partial complemented subsets:
`i ∧ j = i` is equivalent to `λ₀¹(i) ⊆ λ₀¹(j)` and `λ₀⁰(i) ⊆ dom(λ₀(j))`
(`indexLE_iff_pos_le_and_neg_le_dom`), which agrees with `λ₀(i) ⊆ λ₀(j)` when `dom(λ₀(i))` and
`dom(λ₀(j))` are equivalent (in particular when both are total). Both directions are refuted on
a 4-element `Fin 2` pre-measure space.
-/

public section

namespace Papers.arxiv_2207_08684.BishopMeasure

open scoped Papers.arxiv_2207_08684.BishopMeasure

universe uᵢ u v v₁ v₂

/-! ### 1. Iterated Binary Operations and Pre-Measure Spaces -/

/-- Iterate a binary operation `op` over the 0-indexed prefix `0, ..., m` of `f`. -/
@[expose] def iterBinOp {α : Type*} (op : α → α → α) (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | n + 1 => op (iterBinOp op f n) (f (n + 1))

/-- Base equation `m = 0` for `iterBinOp`. -/
@[simp, grind =] lemma iterBinOp_zero {α : Type*} (op : α → α → α) (f : ℕ → α) :
    iterBinOp op f 0 = f 0 := rfl

/-- Recursive step `m + 1` for `iterBinOp`. -/
@[simp, grind =] lemma iterBinOp_succ {α : Type*} (op : α → α → α) (f : ℕ → α) (n : ℕ) :
    iterBinOp op f (n + 1) = op (iterBinOp op f n) (f (n + 1)) := rfl

/-- A pre-measure space `(X, I, μ)` over an inhabited setoid with inequality `X` satisfying
`(PMS_1)`, the predicative weak difference law `(PMS_2^*)`, `(PMS_3)`, and `(PMS_4)`. -/
structure PreMeasureSpaceStar.{uᵢ₀, u₀, v₀} (X : Type u₀) (I : Type uᵢ₀)
    [Setoid X] [Inequality X] [Setoid I] [Nonempty X] where
  /-- The underlying `I`-indexed family of complemented subsets of `X`. -/
  family : ComplementedFamily.{uᵢ₀, u₀, v₀} I X
  /-- Witness that `family` is a set of complemented subsets. -/
  isSet : family.IsComplementedSet
  /-- Disjunction operation `∨` on indices. -/
  orOp : I → I → I
  /-- Conjunction operation `∧` on indices. -/
  andOp : I → I → I
  /-- Difference operation `~` on indices. -/
  diffOp : I → I → I
  /-- The pre-measure `μ : I → ℝ`. -/
  mu : I → ℝ
  /-- Extensionality of `μ` with respect to index equivalence. -/
  mu_congr : ∀ {i j : I}, i ≈ j → mu i = mu j
  /-- Non-negativity of `μ`. -/
  mu_nonneg : ∀ i : I, 0 ≤ mu i
  /-- Union correspondence in `(PMS_1)`: `λ₀(i) ∨ λ₀(j) = λ₀(i ∨ j)`. -/
  pms1_or : ∀ i j : I,
    (cOr (family.complSubset i) (family.complSubset j)).Equiv (family.complSubset (orOp i j))
  /-- Intersection correspondence in `(PMS_1)`: `λ₀(i) ∧ λ₀(j) = λ₀(i ∧ j)`. -/
  pms1_and : ∀ i j : I,
    (cAnd (family.complSubset i) (family.complSubset j)).Equiv (family.complSubset (andOp i j))
  /-- Difference correspondence in `(PMS_1)`: `λ₀(i) - λ₀(j) = λ₀(i ~ j)`. -/
  pms1_diff : ∀ i j : I,
    (cDiff (family.complSubset i) (family.complSubset j)).Equiv (family.complSubset (diffOp i j))
  /-- Finite additivity `(PMS_1)`: `μ(i) + μ(j) = μ(i ∨ j) + μ(i ∧ j)`. -/
  pms1_add : ∀ i j : I, mu i + mu j = mu (orOp i j) + mu (andOp i j)
  /-- Weak difference measure law `(PMS_2^*)`: `μ(i) = μ(i ∧ j) + μ(i ~ j)`. -/
  pms2Star : ∀ i j : I, mu i = mu (andOp i j) + mu (diffOp i j)
  /-- Non-triviality `(PMS_3)`: there exists an index with strictly positive measure. -/
  pms3 : ∃ i : I, 0 < mu i
  /-- Continuity / countable intersection non-emptiness `(PMS_4)`. -/
  pms4 : ∀ (α : ℕ → I) (l : ℝ),
    Filter.Tendsto (fun m ↦ mu (iterBinOp andOp α m)) Filter.atTop (nhds l) →
    0 < l →
    ∃ x : X, ∀ n : ℕ, ∃ a : (family.posFamily.subset (α n)).Carrier,
      (family.posFamily.subset (α n)).toFun a ≈ x

namespace PreMeasureSpaceStar

section Helpers
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

/-- The complemented subset `λ₀(i)` associated to `i : I` in `M`. -/
@[expose] def complSubset (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (i : I) :
    ComplementedSubset.{u, v} X :=
  M.family.complSubset i

/-- Definitional unfolding of `PreMeasureSpaceStar.complSubset`. -/
lemma complSubset_def (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (i : I) :
    M.complSubset i = M.family.complSubset i := rfl

/-- Positive part of `M.complSubset i`. -/
@[simp] lemma complSubset_pos (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (i : I) :
    (M.complSubset i).pos = M.family.posFamily.subset i := rfl

/-- Negative part of `M.complSubset i`. -/
@[simp] lemma complSubset_neg (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (i : I) :
    (M.complSubset i).neg = M.family.negFamily.subset i := rfl

/-- Injectivity of `i ↦ M.complSubset i` up to `ComplementedSubset.Equiv` and `≈`. -/
lemma inj_equiv (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {i j : I}
    (h : (M.complSubset i).Equiv (M.complSubset j)) : i ≈ j :=
  M.isSet.inj_equiv h

/-- Equivalent indices yield equivalent complemented subsets in `M`. -/
lemma complSubset_equiv_of_equiv (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {i j : I}
    (h : i ≈ j) : (M.complSubset i).Equiv (M.complSubset j) :=
  M.family.complSubset_equiv_of_equiv h

/-- Equivalence of `M.complSubset i` and `M.complSubset j` coincides with `i ≈ j`. -/
lemma complSubset_equiv_iff (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (i j : I) :
    (M.complSubset i).Equiv (M.complSubset j) ↔ i ≈ j :=
  ⟨M.inj_equiv, M.complSubset_equiv_of_equiv⟩

/-- Compatibility of `M.complSubset` with `M.orOp`: `λ₀(i ∨ j) = λ₀(i) ∨ λ₀(j)`. -/
lemma complSubset_orOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (i j : I) :
    (M.complSubset (M.orOp i j)).Equiv (cOr (M.complSubset i) (M.complSubset j)) :=
  ComplementedSubset.equiv_symm (M.pms1_or i j)

/-- Compatibility of `M.complSubset` with `M.andOp`: `λ₀(i ∧ j) = λ₀(i) ∧ λ₀(j)`. -/
lemma complSubset_andOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (i j : I) :
    (M.complSubset (M.andOp i j)).Equiv (cAnd (M.complSubset i) (M.complSubset j)) :=
  ComplementedSubset.equiv_symm (M.pms1_and i j)

/-- Compatibility of `M.complSubset` with `M.diffOp`: `λ₀(i ~ j) = λ₀(i) - λ₀(j)`. -/
lemma complSubset_diffOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (i j : I) :
    (M.complSubset (M.diffOp i j)).Equiv (cDiff (M.complSubset i) (M.complSubset j)) :=
  ComplementedSubset.equiv_symm (M.pms1_diff i j)

/-- The index preorder `i ≤ j` defined by `M.andOp i j ≈ i`. -/
@[expose] def indexLE (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (i j : I) : Prop :=
  M.andOp i j ≈ i

/-- Definitional unfolding of `PreMeasureSpaceStar.indexLE`. -/
lemma indexLE_def (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (i j : I) :
    M.indexLE i j ↔ M.andOp i j ≈ i := Iff.rfl

end Helpers

end PreMeasureSpaceStar

/-- Wrap a single complemented subset `B` of `X` as a `PUnit`-indexed `ComplementedFamily`. -/
@[expose]
def oneComplFamily {X : Type u} [Setoid X] [Inequality X] (B : ComplementedSubset.{u, v} X) :
    @ComplementedFamily.{0, u, v} PUnit X (eqSetoid PUnit) _ _ :=
  @ComplementedFamily.mk PUnit X (eqSetoid PUnit) _ _
    (@SubsetFamily.constFamily PUnit X (eqSetoid PUnit) _ B.pos)
    (@SubsetFamily.constFamily PUnit X (eqSetoid PUnit) _ B.neg)
    (fun _ ↦ B.apart)

/-- Component evaluation of `oneComplFamily`. -/
@[simp] lemma oneComplFamily_complSubset {X : Type u} [Setoid X] [Inequality X]
    (B : ComplementedSubset.{u, v} X) (u : PUnit) :
    (@ComplementedFamily.complSubset PUnit X (eqSetoid PUnit) _ _ (oneComplFamily B) u) = B :=
  rfl

/-- Positive part evaluation of `oneComplFamily`. -/
@[simp] lemma oneComplFamily_pos {X : Type u} [Setoid X] [Inequality X]
    (B : ComplementedSubset.{u, v} X) (u : PUnit) :
    (@SubsetFamily.subset PUnit X (eqSetoid PUnit) _
      (@ComplementedFamily.posFamily PUnit X (eqSetoid PUnit) _ _ (oneComplFamily B)) u) =
      B.pos := rfl

/-- Negative part evaluation of `oneComplFamily`. -/
@[simp] lemma oneComplFamily_neg {X : Type u} [Setoid X] [Inequality X]
    (B : ComplementedSubset.{u, v} X) (u : PUnit) :
    (@SubsetFamily.subset PUnit X (eqSetoid PUnit) _
      (@ComplementedFamily.negFamily PUnit X (eqSetoid PUnit) _ _ (oneComplFamily B)) u) =
      B.neg := rfl

/-- A pre-measure space `(X, I, μ)` over an inhabited setoid with inequality `X` satisfying
`(PMS_1)`, the full `Fam(1, B X)`-quantified difference law `(PMS_2)`, `(PMS_3)`, and
`(PMS_4)`. -/
structure PreMeasureSpace.{uᵢ₀, u₀, v₀} (X : Type u₀) (I : Type uᵢ₀)
    [Setoid X] [Inequality X] [Setoid I] [Nonempty X] where
  /-- The underlying `I`-indexed family of complemented subsets of `X`. -/
  family : ComplementedFamily.{uᵢ₀, u₀, v₀} I X
  /-- Witness that `family` is a set of complemented subsets. -/
  isSet : family.IsComplementedSet
  /-- Disjunction operation `∨` on indices. -/
  orOp : I → I → I
  /-- Conjunction operation `∧` on indices. -/
  andOp : I → I → I
  /-- Difference operation `~` on indices. -/
  diffOp : I → I → I
  /-- The pre-measure `μ : I → ℝ`. -/
  mu : I → ℝ
  /-- Extensionality of `μ` with respect to index equivalence. -/
  mu_congr : ∀ {i j : I}, i ≈ j → mu i = mu j
  /-- Non-negativity of `μ`. -/
  mu_nonneg : ∀ i : I, 0 ≤ mu i
  /-- Union correspondence in `(PMS_1)`: `λ₀(i) ∨ λ₀(j) = λ₀(i ∨ j)`. -/
  pms1_or : ∀ i j : I,
    (cOr (family.complSubset i) (family.complSubset j)).Equiv (family.complSubset (orOp i j))
  /-- Intersection correspondence in `(PMS_1)`: `λ₀(i) ∧ λ₀(j) = λ₀(i ∧ j)`. -/
  pms1_and : ∀ i j : I,
    (cAnd (family.complSubset i) (family.complSubset j)).Equiv (family.complSubset (andOp i j))
  /-- Difference correspondence in `(PMS_1)`: `λ₀(i) - λ₀(j) = λ₀(i ~ j)`. -/
  pms1_diff : ∀ i j : I,
    (cDiff (family.complSubset i) (family.complSubset j)).Equiv (family.complSubset (diffOp i j))
  /-- Finite additivity `(PMS_1)`: `μ(i) + μ(j) = μ(i ∨ j) + μ(i ∧ j)`. -/
  pms1_add : ∀ i j : I, mu i + mu j = mu (orOp i j) + mu (andOp i j)
  /-- Full difference law `(PMS_2)` quantified over `PUnit`-families of complemented subsets. -/
  pms2 : ∀ (i : I) (A : @ComplementedFamily.{0, u₀, v₀} PUnit X (eqSetoid PUnit) _ _) (k : I),
    (cAnd (family.complSubset i)
      (@ComplementedFamily.complSubset PUnit X (eqSetoid PUnit) _ _ A PUnit.unit)).Equiv
        (family.complSubset k) →
    (cDiff (family.complSubset i)
      (@ComplementedFamily.complSubset PUnit X (eqSetoid PUnit) _ _ A PUnit.unit)).Equiv
        (family.complSubset (diffOp i k)) ∧
      mu i = mu k + mu (diffOp i k)
  /-- Non-triviality `(PMS_3)`: there exists an index with strictly positive measure. -/
  pms3 : ∃ i : I, 0 < mu i
  /-- Continuity / countable intersection non-emptiness `(PMS_4)`. -/
  pms4 : ∀ (α : ℕ → I) (l : ℝ),
    Filter.Tendsto (fun m ↦ mu (iterBinOp andOp α m)) Filter.atTop (nhds l) →
    0 < l →
    ∃ x : X, ∀ n : ℕ, ∃ a : (family.posFamily.subset (α n)).Carrier,
      (family.posFamily.subset (α n)).toFun a ≈ x

namespace PreMeasureSpace

section ToStar
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

/-- Forget `(PMS_2)` to `(PMS_2^*)`, viewing any `PreMeasureSpace` as a `PreMeasureSpaceStar`. -/
@[expose] def toStar (M : PreMeasureSpace.{uᵢ, u, v} X I) : PreMeasureSpaceStar.{uᵢ, u, v} X I where
  family := M.family
  isSet := M.isSet
  orOp := M.orOp
  andOp := M.andOp
  diffOp := M.diffOp
  mu := M.mu
  mu_congr := M.mu_congr
  mu_nonneg := M.mu_nonneg
  pms1_or := M.pms1_or
  pms1_and := M.pms1_and
  pms1_diff := M.pms1_diff
  pms1_add := M.pms1_add
  pms2Star i j := by
    obtain ⟨hdiff, hmu⟩ := M.pms2 i (oneComplFamily (M.family.complSubset j)) (M.andOp i j)
      (by simpa only [oneComplFamily_complSubset] using M.pms1_and i j)
    have hdiff_eq : (M.family.complSubset (M.diffOp i j)).Equiv
        (M.family.complSubset (M.diffOp i (M.andOp i j))) := by
      refine ComplementedSubset.equiv_trans (ComplementedSubset.equiv_symm (M.pms1_diff i j)) ?_
      simpa only [oneComplFamily_complSubset] using hdiff
    have hidx : M.diffOp i j ≈ M.diffOp i (M.andOp i j) := M.isSet.inj_equiv hdiff_eq
    rw [hmu, M.mu_congr hidx]
  pms3 := M.pms3
  pms4 := M.pms4

/-- Underlying family of `M.toStar`. -/
@[simp] lemma toStar_family (M : PreMeasureSpace.{uᵢ, u, v} X I) : M.toStar.family = M.family :=
  rfl

/-- Disjunction operation of `M.toStar`. -/
@[simp] lemma toStar_orOp (M : PreMeasureSpace.{uᵢ, u, v} X I) : M.toStar.orOp = M.orOp := rfl

/-- Conjunction operation of `M.toStar`. -/
@[simp] lemma toStar_andOp (M : PreMeasureSpace.{uᵢ, u, v} X I) : M.toStar.andOp = M.andOp := rfl

/-- Difference operation of `M.toStar`. -/
@[simp] lemma toStar_diffOp (M : PreMeasureSpace.{uᵢ, u, v} X I) : M.toStar.diffOp = M.diffOp :=
  rfl

/-- Pre-measure of `M.toStar`. -/
@[simp] lemma toStar_mu (M : PreMeasureSpace.{uᵢ, u, v} X I) : M.toStar.mu = M.mu := rfl

end ToStar

end PreMeasureSpace

/-! ### 2. Distributive Lattice Properties, Order Characterization, and Source Discrepancies -/

private lemma subsetLE_iff_inSub {X : Type u} [Setoid X]
    {S₁ : BishopSubset.{u, v₁} X} {S₂ : BishopSubset.{u, v₂} X} :
    SubsetLE S₁ S₂ ↔ ∀ x : X, (∃ a : S₁.Carrier, S₁.toFun a ≈ x) →
      ∃ b : S₂.Carrier, S₂.toFun b ≈ x := by
  rw [subsetLE_iff_forall_exists]
  constructor
  · intro h x ⟨a, hax⟩
    obtain ⟨b, hba⟩ := h a
    exact ⟨b, Setoid.trans hba hax⟩
  · intro h a
    exact h (S₁.toFun a) ⟨a, Setoid.refl _⟩

private lemma not_inPos_and_inNeg' {X : Type u} [Setoid X] [Inequality X]
    (A : ComplementedSubset.{u, v} X) (x : X) :
    ¬ ((∃ a : A.pos.Carrier, A.pos.toFun a ≈ x) ∧
       (∃ b : A.neg.Carrier, A.neg.toFun b ≈ x)) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  exact not_equiv_of_neq (A.apart a b) (Setoid.trans ha (Setoid.symm hb))

namespace PreMeasureSpaceStar

section LatticeAndOrder
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]
  (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)

/-- `M.orOp` respects index equivalence `≈`. -/
theorem orOp_congr {i₁ i₂ j₁ j₂ : I} (hi : i₁ ≈ i₂) (hj : j₁ ≈ j₂) :
    M.orOp i₁ j₁ ≈ M.orOp i₂ j₂ :=
  M.inj_equiv (ComplementedSubset.equiv_trans (M.complSubset_orOp i₁ j₁)
    (ComplementedSubset.equiv_trans
      (cOr_congr (M.complSubset_equiv_of_equiv hi) (M.complSubset_equiv_of_equiv hj))
      (M.pms1_or i₂ j₂)))

/-- `M.andOp` respects index equivalence `≈`. -/
theorem andOp_congr {i₁ i₂ j₁ j₂ : I} (hi : i₁ ≈ i₂) (hj : j₁ ≈ j₂) :
    M.andOp i₁ j₁ ≈ M.andOp i₂ j₂ :=
  M.inj_equiv (ComplementedSubset.equiv_trans (M.complSubset_andOp i₁ j₁)
    (ComplementedSubset.equiv_trans
      (cAnd_congr (M.complSubset_equiv_of_equiv hi) (M.complSubset_equiv_of_equiv hj))
      (M.pms1_and i₂ j₂)))

/-- `M.diffOp` respects index equivalence `≈`. -/
theorem diffOp_congr {i₁ i₂ j₁ j₂ : I} (hi : i₁ ≈ i₂) (hj : j₁ ≈ j₂) :
    M.diffOp i₁ j₁ ≈ M.diffOp i₂ j₂ :=
  M.inj_equiv (ComplementedSubset.equiv_trans (M.complSubset_diffOp i₁ j₁)
    (ComplementedSubset.equiv_trans
      (cDiff_congr (M.complSubset_equiv_of_equiv hi) (M.complSubset_equiv_of_equiv hj))
      (M.pms1_diff i₂ j₂)))

/-- Idempotence of `M.orOp`: `i ∨ i ≈ i`. -/
theorem orOp_idem (i : I) : M.orOp i i ≈ i :=
  M.inj_equiv (ComplementedSubset.equiv_trans (M.complSubset_orOp i i) (cOr_idem _))

/-- Idempotence of `M.andOp`: `i ∧ i ≈ i`. -/
theorem andOp_idem (i : I) : M.andOp i i ≈ i :=
  M.inj_equiv (ComplementedSubset.equiv_trans (M.complSubset_andOp i i) (cAnd_idem _))

/-- Commutativity of `M.orOp`: `i ∨ j ≈ j ∨ i`. -/
theorem orOp_comm (i j : I) : M.orOp i j ≈ M.orOp j i :=
  M.inj_equiv (ComplementedSubset.equiv_trans (M.complSubset_orOp i j)
    (ComplementedSubset.equiv_trans (cOr_comm _ _) (M.pms1_or j i)))

/-- Commutativity of `M.andOp`: `i ∧ j ≈ j ∧ i`. -/
theorem andOp_comm (i j : I) : M.andOp i j ≈ M.andOp j i :=
  M.inj_equiv (ComplementedSubset.equiv_trans (M.complSubset_andOp i j)
    (ComplementedSubset.equiv_trans (cAnd_comm _ _) (M.pms1_and j i)))

private lemma equiv_via_complSubset {i j : I} {B : ComplementedSubset.{u, v} X}
    (h1 : (M.complSubset i).Equiv B) (h2 : B.Equiv (M.complSubset j)) : i ≈ j :=
  M.inj_equiv (ComplementedSubset.equiv_trans h1 h2)

/-- Associativity of `M.orOp`: `(i ∨ j) ∨ k ≈ i ∨ (j ∨ k)`. -/
theorem orOp_assoc (i j k : I) : M.orOp (M.orOp i j) k ≈ M.orOp i (M.orOp j k) :=
  M.equiv_via_complSubset
    (ComplementedSubset.equiv_trans (M.complSubset_orOp (M.orOp i j) k)
      (ComplementedSubset.equiv_trans
        (cOr_congr (M.complSubset_orOp i j) (ComplementedSubset.equiv_refl _))
        (cOr_assoc _ _ _)))
    (ComplementedSubset.equiv_trans
      (cOr_congr (ComplementedSubset.equiv_refl _) (M.pms1_or j k))
      (M.pms1_or i (M.orOp j k)))

/-- Associativity of `M.andOp`: `(i ∧ j) ∧ k ≈ i ∧ (j ∧ k)`. -/
theorem andOp_assoc (i j k : I) : M.andOp (M.andOp i j) k ≈ M.andOp i (M.andOp j k) :=
  M.equiv_via_complSubset
    (ComplementedSubset.equiv_trans (M.complSubset_andOp (M.andOp i j) k)
      (ComplementedSubset.equiv_trans
        (cAnd_congr (M.complSubset_andOp i j) (ComplementedSubset.equiv_refl _))
        (cAnd_assoc _ _ _)))
    (ComplementedSubset.equiv_trans
      (cAnd_congr (ComplementedSubset.equiv_refl _) (M.pms1_and j k))
      (M.pms1_and i (M.andOp j k)))

/-- Left distributivity of `∧` over `∨`: `i ∧ (j ∨ k) ≈ (i ∧ j) ∨ (i ∧ k)`. -/
theorem andOp_orOp_distrib_left (i j k : I) :
    M.andOp i (M.orOp j k) ≈ M.orOp (M.andOp i j) (M.andOp i k) :=
  M.equiv_via_complSubset
    (ComplementedSubset.equiv_trans (M.complSubset_andOp i (M.orOp j k))
      (ComplementedSubset.equiv_trans
        (cAnd_congr (ComplementedSubset.equiv_refl _) (M.complSubset_orOp j k))
        (cAnd_cOr_distrib_left _ _ _)))
    (ComplementedSubset.equiv_trans
      (cOr_congr (M.pms1_and i j) (M.pms1_and i k))
      (M.pms1_or (M.andOp i j) (M.andOp i k)))

/-- Right distributivity of `∧` over `∨`: `(i ∨ j) ∧ k ≈ (i ∧ k) ∨ (j ∧ k)`. -/
theorem andOp_orOp_distrib_right (i j k : I) :
    M.andOp (M.orOp i j) k ≈ M.orOp (M.andOp i k) (M.andOp j k) :=
  Setoid.trans (M.andOp_comm _ _)
    (Setoid.trans (M.andOp_orOp_distrib_left k i j)
      (M.orOp_congr (M.andOp_comm k i) (M.andOp_comm k j)))

/-- Left distributivity of `∨` over `∧`: `i ∨ (j ∧ k) ≈ (i ∨ j) ∧ (i ∨ k)`. -/
theorem orOp_andOp_distrib_left (i j k : I) :
    M.orOp i (M.andOp j k) ≈ M.andOp (M.orOp i j) (M.orOp i k) :=
  M.equiv_via_complSubset
    (ComplementedSubset.equiv_trans (M.complSubset_orOp i (M.andOp j k))
      (ComplementedSubset.equiv_trans
        (cOr_congr (ComplementedSubset.equiv_refl _) (M.complSubset_andOp j k))
        (cOr_cAnd_distrib_left _ _ _)))
    (ComplementedSubset.equiv_trans
      (cAnd_congr (M.pms1_or i j) (M.pms1_or i k))
      (M.pms1_and (M.orOp i j) (M.orOp i k)))

/-- Right distributivity of `∨` over `∧`: `(i ∧ j) ∨ k ≈ (i ∨ k) ∧ (j ∨ k)`. -/
theorem orOp_andOp_distrib_right (i j k : I) :
    M.orOp (M.andOp i j) k ≈ M.andOp (M.orOp i k) (M.orOp j k) :=
  Setoid.trans (M.orOp_comm _ _)
    (Setoid.trans (M.orOp_andOp_distrib_left k i j)
      (M.andOp_congr (M.orOp_comm k i) (M.orOp_comm k j)))

/-- Congruence for `M.indexLE` with respect to index equivalence `≈`. -/
lemma indexLE_congr {i₁ i₂ j₁ j₂ : I} (hi : i₁ ≈ i₂) (hj : j₁ ≈ j₂) :
    M.indexLE i₁ j₁ ↔ M.indexLE i₂ j₂ := by
  simp only [indexLE_def]
  exact ⟨fun h ↦ Setoid.trans (M.andOp_congr (Setoid.symm hi) (Setoid.symm hj))
      (Setoid.trans h hi),
    fun h ↦ Setoid.trans (M.andOp_congr hi hj) (Setoid.trans h (Setoid.symm hi))⟩

/-- Reflexivity of `M.indexLE`. -/
lemma indexLE_refl (i : I) : M.indexLE i i := M.andOp_idem i

/-- Transitivity of `M.indexLE`. -/
lemma indexLE_trans {i j k : I} (hij : M.indexLE i j) (hjk : M.indexLE j k) :
    M.indexLE i k := by
  rw [indexLE_def] at hij hjk ⊢
  exact Setoid.trans (M.andOp_congr (Setoid.symm hij) (Setoid.refl k))
    (Setoid.trans (M.andOp_assoc i j k)
      (Setoid.trans (M.andOp_congr (Setoid.refl i) hjk) hij))

/-- Antisymmetry of `M.indexLE` up to `≈`. -/
lemma indexLE_antisymm {i j : I} (hij : M.indexLE i j) (hji : M.indexLE j i) : i ≈ j := by
  rw [indexLE_def] at hij hji
  exact Setoid.trans (Setoid.symm hij) (Setoid.trans (M.andOp_comm i j) hji)

/-- Exact repaired characterization of `M.indexLE i j`:
`i ∧ j ≈ i` iff `λ₀¹(i) ⊆ λ₀¹(j)` and `λ₀⁰(i) ⊆ dom(λ₀(j))`. -/
theorem indexLE_iff_pos_le_and_neg_le_dom (i j : I) :
    M.indexLE i j ↔
      SubsetLE (M.complSubset i).pos (M.complSubset j).pos ∧
        SubsetLE (M.complSubset i).neg (M.complSubset j).dom := by
  rw [indexLE_def, ← M.complSubset_equiv_iff (M.andOp i j) i]
  have hand_iff : (M.complSubset (M.andOp i j)).Equiv (M.complSubset i) ↔
      (cAnd (M.complSubset i) (M.complSubset j)).Equiv (M.complSubset i) :=
    ⟨fun h ↦ ComplementedSubset.equiv_trans (M.pms1_and i j) h,
     fun h ↦ ComplementedSubset.equiv_trans (M.complSubset_andOp i j) h⟩
  rw [hand_iff, ComplementedSubset.equiv_iff_subsetEquiv]
  set A := M.complSubset i
  set B := M.complSubset j
  constructor
  · rintro ⟨⟨_, hpos_sub⟩, ⟨_, hneg_sub⟩⟩
    refine ⟨subsetLE_iff_inSub.mpr fun x hx ↦ ?_, subsetLE_iff_inSub.mpr fun x hx ↦ ?_⟩
    · have hp := subsetLE_iff_inSub.mp hpos_sub x hx
      rw [cAnd_pos, exists_inter_equiv_iff] at hp; exact hp.2
    · have hq := subsetLE_iff_inSub.mp hneg_sub x hx
      rw [cAnd_neg, exists_union_equiv_iff, exists_union_equiv_iff,
        exists_inter_equiv_iff, exists_inter_equiv_iff, exists_inter_equiv_iff] at hq
      rw [ComplementedSubset.dom_def, exists_union_equiv_iff]
      rcases hq with (⟨ha_pos, _⟩ | ⟨_, hb_pos⟩) | ⟨_, hb_neg⟩
      · exact False.elim (not_inPos_and_inNeg' A x ⟨ha_pos, hx⟩)
      · exact Or.inl hb_pos
      · exact Or.inr hb_neg
  · rintro ⟨hpos, hneg_dom⟩
    have hpos' := subsetLE_iff_inSub.mp hpos
    have hneg' := subsetLE_iff_inSub.mp hneg_dom
    refine ⟨⟨subsetLE_iff_inSub.mpr fun x hx ↦ ?_, subsetLE_iff_inSub.mpr fun x hx ↦ ?_⟩,
      ⟨subsetLE_iff_inSub.mpr fun x hx ↦ ?_, subsetLE_iff_inSub.mpr fun x hx ↦ ?_⟩⟩
    · rw [cAnd_pos, exists_inter_equiv_iff] at hx; exact hx.1
    · rw [cAnd_pos, exists_inter_equiv_iff]; exact ⟨hx, hpos' x hx⟩
    · rw [cAnd_neg, exists_union_equiv_iff, exists_union_equiv_iff,
        exists_inter_equiv_iff, exists_inter_equiv_iff, exists_inter_equiv_iff] at hx
      rcases hx with (⟨ha_pos, hb_neg⟩ | ⟨ha_neg, _⟩) | ⟨ha_neg, _⟩
      · exact False.elim (not_inPos_and_inNeg' B x ⟨hpos' x ha_pos, hb_neg⟩)
      · exact ha_neg
      · exact ha_neg
    · rw [cAnd_neg, exists_union_equiv_iff, exists_union_equiv_iff,
        exists_inter_equiv_iff, exists_inter_equiv_iff, exists_inter_equiv_iff]
      have hdom : (∃ a : B.pos.Carrier, B.pos.toFun a ≈ x) ∨
          (∃ b : B.neg.Carrier, B.neg.toFun b ≈ x) := by
        simpa only [ComplementedSubset.dom_def, exists_union_equiv_iff] using hneg' x hx
      rcases hdom with hb_pos | hb_neg
      · exact Or.inl (Or.inr ⟨hx, hb_pos⟩)
      · exact Or.inr ⟨hx, hb_neg⟩

/-- Equal-domain repair of Corollary 6.4(ii): when `dom(λ₀(i))` and `dom(λ₀(j))` are
equivalent, `M.indexLE i j` coincides with `(M.complSubset i).LE (M.complSubset j)`. -/
theorem indexLE_iff_complSubset_le_of_dom_equiv {i j : I}
    (hdom : SubsetEquiv (M.complSubset i).dom (M.complSubset j).dom) :
    M.indexLE i j ↔ (M.complSubset i).LE (M.complSubset j) := by
  rw [M.indexLE_iff_pos_le_and_neg_le_dom, ComplementedSubset.le_def]
  set B := M.complSubset j
  constructor
  · rintro ⟨hpos, _⟩
    refine ⟨hpos, subsetLE_iff_inSub.mpr fun x hx ↦ ?_⟩
    have hxB : ∃ z : B.dom.Carrier, B.dom.toFun z ≈ x := by
      rw [ComplementedSubset.dom_def, exists_union_equiv_iff]; exact Or.inr hx
    have hxA := subsetLE_iff_inSub.mp hdom.2 x hxB
    rw [ComplementedSubset.dom_def, exists_union_equiv_iff] at hxA
    rcases hxA with ha_pos | ha_neg
    · exact False.elim (not_inPos_and_inNeg' B x ⟨subsetLE_iff_inSub.mp hpos x ha_pos, hx⟩)
    · exact ha_neg
  · rintro ⟨hpos, _⟩
    refine ⟨hpos, subsetLE_trans ?_ hdom.1⟩
    rw [ComplementedSubset.dom_def]; exact subsetLE_union_right

/-- Total-domain repair of Corollary 6.4(ii): when `λ₀(i)` and `λ₀(j)` are both total,
`M.indexLE i j` coincides with `(M.complSubset i).LE (M.complSubset j)`. -/
theorem indexLE_iff_complSubset_le_of_isTotal {i j : I}
    (hi : (M.complSubset i).IsTotal) (hj : (M.complSubset j).IsTotal) :
    M.indexLE i j ↔ (M.complSubset i).LE (M.complSubset j) :=
  M.indexLE_iff_complSubset_le_of_dom_equiv (subsetEquiv_trans (subsetEquiv_symm hi) hj)

end LatticeAndOrder

end PreMeasureSpaceStar

section Fin4Counterexample

private local instance instSetoidFin2Fin4 : Setoid (Fin 2) := eqSetoid (Fin 2)
private local instance instInequalityFin2Fin4 : Inequality (Fin 2) := neInequality (Fin 2)
private local instance instSetoidFin4Fin4 : Setoid (Fin 4) := eqSetoid (Fin 4)
private local instance instSetoidPUnitFin4 : Setoid PUnit := eqSetoid PUnit

private def fin4Val0 (i : Fin 4) : Bool := decide (i.1 < 2)
private def fin4Def1 (i : Fin 4) : Bool := decide (i.1 % 2 = 1)
private def fin4OfBits (v d : Bool) : Fin 4 :=
  ⟨(if v then 0 else 2) + (if d then 1 else 0), by cases v <;> cases d <;> decide⟩

private lemma fin4Val0_ofBits (v d : Bool) : fin4Val0 (fin4OfBits v d) = v := by
  cases v <;> cases d <;> rfl
private lemma fin4Def1_ofBits (v d : Bool) : fin4Def1 (fin4OfBits v d) = d := by
  cases v <;> cases d <;> rfl
private lemma fin4OfBits_val0_def1 (i : Fin 4) : fin4OfBits (fin4Val0 i) (fin4Def1 i) = i := by
  fin_cases i <;> rfl

private def fin4PosPred (i : Fin 4) (x : Fin 2) : Bool := (x == 0) && fin4Val0 i
private def fin4NegPred (i : Fin 4) (x : Fin 2) : Bool :=
  ((x == 0) && !(fin4Val0 i)) || ((x == 1) && fin4Def1 i)

private lemma fin4PosPred_zero (i : Fin 4) : fin4PosPred i 0 = fin4Val0 i := rfl
private lemma fin4PosPred_one (i : Fin 4) : fin4PosPred i 1 = false := rfl
private lemma fin4NegPred_zero (i : Fin 4) : fin4NegPred i 0 = !(fin4Val0 i) := by
  simp [fin4NegPred]
private lemma fin4NegPred_one (i : Fin 4) : fin4NegPred i 1 = fin4Def1 i := by
  simp [fin4NegPred]

private def fin4PosSubset (i : Fin 4) : BishopSubset.{0, 0} (Fin 2) :=
  BishopSubset.ofPred fun x ↦ fin4PosPred i x = true
private def fin4NegSubset (i : Fin 4) : BishopSubset.{0, 0} (Fin 2) :=
  BishopSubset.ofPred fun x ↦ fin4NegPred i x = true

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma in_fin4PosSubset (i : Fin 4) (x : Fin 2) :
    (∃ a : (fin4PosSubset i).Carrier, (fin4PosSubset i).toFun a ≈ x) ↔ fin4PosPred i x = true := by
  constructor
  · rintro ⟨a, ha⟩
    have ha' : (a : { y : Fin 2 // fin4PosPred i y = true }).1 = x := ha
    exact ha' ▸ (a : { y : Fin 2 // fin4PosPred i y = true }).2
  · intro h
    let a : (fin4PosSubset i).Carrier := show { y : Fin 2 // fin4PosPred i y = true } from ⟨x, h⟩
    exact ⟨a, rfl⟩

private lemma in_fin4NegSubset (i : Fin 4) (x : Fin 2) :
    (∃ b : (fin4NegSubset i).Carrier, (fin4NegSubset i).toFun b ≈ x) ↔ fin4NegPred i x = true := by
  constructor
  · rintro ⟨b, hb⟩
    have hb' : (b : { y : Fin 2 // fin4NegPred i y = true }).1 = x := hb
    exact hb' ▸ (b : { y : Fin 2 // fin4NegPred i y = true }).2
  · intro h
    let b : (fin4NegSubset i).Carrier := show { y : Fin 2 // fin4NegPred i y = true } from ⟨x, h⟩
    exact ⟨b, rfl⟩

private def fin4ComplFamily : ComplementedFamily.{0, 0, 0} (Fin 4) (Fin 2) where
  posFamily := {
    subset := fin4PosSubset
    trans := fun h ↦ (eqSetoid_r _ _).mp h ▸ SubsetEmbedding.id _
    trans_refl := fun _ a ↦ Setoid.refl a
  }
  negFamily := {
    subset := fin4NegSubset
    trans := fun h ↦ (eqSetoid_r _ _).mp h ▸ SubsetEmbedding.id _
    trans_refl := fun _ b ↦ Setoid.refl b
  }
  apart' i a b := by
    dsimp only [fin4PosSubset, fin4NegSubset] at a b
    rcases a with ⟨x, hx⟩
    rcases b with ⟨y, hy⟩
    rw [neInequality_neq_iff]
    intro h
    change x = y at h
    subst h
    change fin4PosPred i x = true at hx
    change fin4NegPred i x = true at hy
    revert hx hy
    fin_cases i <;> fin_cases x <;> decide

@[simp] private lemma fin4ComplFamily_pos (i : Fin 4) :
    fin4ComplFamily.posFamily.subset i = fin4PosSubset i := rfl

@[simp] private lemma fin4ComplFamily_neg (i : Fin 4) :
    fin4ComplFamily.negFamily.subset i = fin4NegSubset i := rfl

private lemma fin4ComplFamily_isSet : fin4ComplFamily.IsComplementedSet := by
  refine ⟨fun {i j} h ↦ ?_⟩
  rw [ComplementedSubset.equiv_iff_subsetEquiv] at h
  have hp : ∀ x, fin4PosPred i x = true ↔ fin4PosPred j x = true := fun x ↦ by
    have h1 := subsetLE_iff_inSub.mp h.1.1 x; have h2 := subsetLE_iff_inSub.mp h.1.2 x
    simp only [ComplementedFamily.complSubset_pos, fin4ComplFamily_pos, in_fin4PosSubset] at h1 h2
    exact ⟨h1, h2⟩
  have hn : ∀ x, fin4NegPred i x = true ↔ fin4NegPred j x = true := fun x ↦ by
    have h1 := subsetLE_iff_inSub.mp h.2.1 x; have h2 := subsetLE_iff_inSub.mp h.2.2 x
    simp only [ComplementedFamily.complSubset_neg, fin4ComplFamily_neg, in_fin4NegSubset] at h1 h2
    exact ⟨h1, h2⟩
  have hp0 := hp 0; have hn1 := hn 1
  simp only [fin4PosPred_zero] at hp0
  simp only [fin4NegPred_one] at hn1
  have hv : fin4Val0 i = fin4Val0 j := Bool.eq_iff_iff.mpr hp0
  have hd : fin4Def1 i = fin4Def1 j := Bool.eq_iff_iff.mpr hn1
  change i = j
  calc
    i = fin4OfBits (fin4Val0 i) (fin4Def1 i) := (fin4OfBits_val0_def1 i).symm
    _ = fin4OfBits (fin4Val0 j) (fin4Def1 j) := by rw [hv, hd]
    _ = j := fin4OfBits_val0_def1 j

private def fin4OrOp (i j : Fin 4) : Fin 4 :=
  fin4OfBits (fin4Val0 i || fin4Val0 j) (fin4Def1 i && fin4Def1 j)
private def fin4AndOp (i j : Fin 4) : Fin 4 :=
  fin4OfBits (fin4Val0 i && fin4Val0 j) (fin4Def1 i && fin4Def1 j)
private def fin4DiffOp (i j : Fin 4) : Fin 4 :=
  fin4OfBits (fin4Val0 i && !(fin4Val0 j)) (fin4Def1 i && fin4Def1 j)

private lemma fin4Compl_equiv_of_pointwise (A : ComplementedSubset.{0, 0} (Fin 2)) (k : Fin 4)
    (hpos : ∀ x : Fin 2, (∃ a : A.pos.Carrier, A.pos.toFun a ≈ x) ↔ fin4PosPred k x = true)
    (hneg : ∀ x : Fin 2, (∃ b : A.neg.Carrier, A.neg.toFun b ≈ x) ↔ fin4NegPred k x = true) :
    A.Equiv (fin4ComplFamily.complSubset k) := by
  rw [ComplementedSubset.equiv_iff_subsetEquiv]
  refine ⟨subsetEquiv_of_forall_iff fun x ↦ ?_, subsetEquiv_of_forall_iff fun x ↦ ?_⟩
  · simp only [ComplementedFamily.complSubset_pos, fin4ComplFamily_pos, in_fin4PosSubset]
    exact hpos x
  · simp only [ComplementedFamily.complSubset_neg, fin4ComplFamily_neg, in_fin4NegSubset]
    exact hneg x

private lemma fin4_pms1_or (i j : Fin 4) :
    (cOr (fin4ComplFamily.complSubset i) (fin4ComplFamily.complSubset j)).Equiv
      (fin4ComplFamily.complSubset (fin4OrOp i j)) := by
  refine fin4Compl_equiv_of_pointwise _ (fin4OrOp i j) (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [cOr_pos, exists_union_equiv_iff, exists_inter_equiv_iff,
      ComplementedFamily.complSubset_pos, ComplementedFamily.complSubset_neg,
      fin4ComplFamily_pos, fin4ComplFamily_neg, in_fin4PosSubset, in_fin4NegSubset]
    fin_cases x <;> fin_cases i <;> fin_cases j <;> decide
  · simp only [cOr_neg, exists_inter_equiv_iff, ComplementedFamily.complSubset_neg,
      fin4ComplFamily_neg, in_fin4NegSubset]
    fin_cases x <;> fin_cases i <;> fin_cases j <;> decide

private lemma fin4_pms1_and (i j : Fin 4) :
    (cAnd (fin4ComplFamily.complSubset i) (fin4ComplFamily.complSubset j)).Equiv
      (fin4ComplFamily.complSubset (fin4AndOp i j)) := by
  refine fin4Compl_equiv_of_pointwise _ (fin4AndOp i j) (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [cAnd_pos, exists_inter_equiv_iff, ComplementedFamily.complSubset_pos,
      fin4ComplFamily_pos, in_fin4PosSubset]
    fin_cases x <;> fin_cases i <;> fin_cases j <;> decide
  · simp only [cAnd_neg, exists_union_equiv_iff, exists_inter_equiv_iff,
      ComplementedFamily.complSubset_pos, ComplementedFamily.complSubset_neg,
      fin4ComplFamily_pos, fin4ComplFamily_neg, in_fin4PosSubset, in_fin4NegSubset]
    fin_cases x <;> fin_cases i <;> fin_cases j <;> decide

private lemma fin4_pms1_diff (i j : Fin 4) :
    (cDiff (fin4ComplFamily.complSubset i) (fin4ComplFamily.complSubset j)).Equiv
      (fin4ComplFamily.complSubset (fin4DiffOp i j)) := by
  refine fin4Compl_equiv_of_pointwise _ (fin4DiffOp i j) (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [cDiff_pos, exists_inter_equiv_iff,
      ComplementedFamily.complSubset_pos, ComplementedFamily.complSubset_neg,
      fin4ComplFamily_pos, fin4ComplFamily_neg, in_fin4PosSubset, in_fin4NegSubset]
    fin_cases x <;> fin_cases i <;> fin_cases j <;> decide
  · simp only [cDiff_neg, exists_union_equiv_iff, exists_inter_equiv_iff,
      ComplementedFamily.complSubset_pos, ComplementedFamily.complSubset_neg,
      fin4ComplFamily_pos, fin4ComplFamily_neg, in_fin4PosSubset, in_fin4NegSubset]
    fin_cases x <;> fin_cases i <;> fin_cases j <;> decide

private lemma fin4_pms2 (i : Fin 4)
    (A : @ComplementedFamily.{0, 0, 0} PUnit (Fin 2) (eqSetoid PUnit) _ _) (k : Fin 4)
    (hk : (cAnd (fin4ComplFamily.complSubset i)
      (@ComplementedFamily.complSubset PUnit (Fin 2) (eqSetoid PUnit) _ _ A PUnit.unit)).Equiv
        (fin4ComplFamily.complSubset k)) :
    (cDiff (fin4ComplFamily.complSubset i)
      (@ComplementedFamily.complSubset PUnit (Fin 2) (eqSetoid PUnit) _ _ A PUnit.unit)).Equiv
        (fin4ComplFamily.complSubset (fin4DiffOp i k)) ∧
    (if fin4Val0 i then (1 : ℝ) else 0) =
      (if fin4Val0 k then (1 : ℝ) else 0) +
        (if fin4Val0 (fin4DiffOp i k) then (1 : ℝ) else 0) := by
  classical
  set B : ComplementedSubset.{0, 0} (Fin 2) := A.complSubset PUnit.unit
  rw [ComplementedSubset.equiv_iff_subsetEquiv] at hk
  have hpos_iff : ∀ x : Fin 2,
      (fin4PosPred i x = true ∧ ∃ a : B.pos.Carrier, B.pos.toFun a ≈ x) ↔
        fin4PosPred k x = true := fun x ↦ by
    have h1 := subsetLE_iff_inSub.mp hk.1.1 x; have h2 := subsetLE_iff_inSub.mp hk.1.2 x
    simp only [cAnd_pos, exists_inter_equiv_iff, ComplementedFamily.complSubset_pos,
      fin4ComplFamily_pos, in_fin4PosSubset] at h1 h2
    exact ⟨h1, h2⟩
  have hneg_iff : ∀ x : Fin 2,
      ((fin4PosPred i x = true ∧ ∃ b : B.neg.Carrier, B.neg.toFun b ≈ x) ∨
       (fin4NegPred i x = true ∧ ∃ a : B.pos.Carrier, B.pos.toFun a ≈ x)) ∨
       (fin4NegPred i x = true ∧ ∃ b : B.neg.Carrier, B.neg.toFun b ≈ x) ↔
        fin4NegPred k x = true := fun x ↦ by
    have h1 := subsetLE_iff_inSub.mp hk.2.1 x; have h2 := subsetLE_iff_inSub.mp hk.2.2 x
    simp only [cAnd_neg, exists_union_equiv_iff, exists_inter_equiv_iff,
      ComplementedFamily.complSubset_pos, ComplementedFamily.complSubset_neg,
      fin4ComplFamily_pos, fin4ComplFamily_neg, in_fin4PosSubset, in_fin4NegSubset] at h1 h2
    exact ⟨h1, h2⟩
  clear hk
  have hB0 : (∃ a : B.pos.Carrier, B.pos.toFun a ≈ 0) ∨
      (∃ b : B.neg.Carrier, B.neg.toFun b ≈ 0) := by
    cases hvk : fin4Val0 k
    · have hk0 : fin4NegPred k 0 = true := by simp [fin4NegPred_zero, hvk]
      rcases (hneg_iff 0).mpr hk0 with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;>
        [exact Or.inr h; exact Or.inl h; exact Or.inr h]
    · have hk0 : fin4PosPred k 0 = true := by simp [fin4PosPred_zero, hvk]
      exact Or.inl ((hpos_iff 0).mpr hk0).2
  let b0 : Bool := decide (∃ a : B.pos.Carrier, B.pos.toFun a ≈ 0)
  have hb0_pos : (∃ a : B.pos.Carrier, B.pos.toFun a ≈ 0) ↔ b0 = true := by simp [b0]
  have hb0_neg : (∃ b : B.neg.Carrier, B.neg.toFun b ≈ 0) ↔ b0 = false :=
    ⟨fun hn ↦ Bool.eq_false_iff.mpr fun h ↦ not_inPos_and_inNeg' B 0 ⟨hb0_pos.mpr h, hn⟩,
     fun h ↦ hB0.resolve_left fun hp ↦ Bool.noConfusion (h.symm.trans (hb0_pos.mp hp))⟩
  let d1 : Bool := decide ((∃ a : B.pos.Carrier, B.pos.toFun a ≈ 1) ∨
    (∃ b : B.neg.Carrier, B.neg.toFun b ≈ 1))
  have hd1_iff : ((∃ a : B.pos.Carrier, B.pos.toFun a ≈ 1) ∨
      (∃ b : B.neg.Carrier, B.neg.toFun b ≈ 1)) ↔ d1 = true := by simp [d1]
  have hvk_eq : fin4Val0 k = (fin4Val0 i && b0) := by
    have hp0 := hpos_iff 0
    simp only [fin4PosPred_zero, hb0_pos] at hp0
    cases hvi : fin4Val0 i <;> cases hb0 : b0 <;> cases hvk : fin4Val0 k <;>
      simp_all
  have hdk_eq : fin4Def1 k = (fin4Def1 i && d1) := by
    have hn1 := hneg_iff 1
    simp only [fin4PosPred_one, fin4NegPred_one] at hn1
    have hd1' : ((fin4Def1 i = true ∧ ∃ a : B.pos.Carrier, B.pos.toFun a ≈ 1) ∨
        (fin4Def1 i = true ∧ ∃ b : B.neg.Carrier, B.neg.toFun b ≈ 1)) ↔
        (fin4Def1 i = true ∧ d1 = true) := by
      rw [← hd1_iff]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, Or.inl h1.2⟩) (fun h2 ↦ ⟨h2.1, Or.inr h2.2⟩),
        fun ⟨hi, hd⟩ ↦ hd.elim (fun ha ↦ Or.inl ⟨hi, ha⟩) (fun hb ↦ Or.inr ⟨hi, hb⟩)⟩
    have hn1' : ((fin4Def1 i = true ∧ ∃ a : B.pos.Carrier, B.pos.toFun a ≈ 1) ∨
        (fin4Def1 i = true ∧ ∃ b : B.neg.Carrier, B.neg.toFun b ≈ 1)) ↔
        fin4Def1 k = true := by
      simpa only [Bool.false_eq_true, false_and, false_or] using hn1
    rw [hd1'] at hn1'
    cases hdi : fin4Def1 i <;> cases hd1 : d1 <;> cases hdk : fin4Def1 k <;> simp_all
  refine ⟨fin4Compl_equiv_of_pointwise _ (fin4DiffOp i k) (fun x ↦ ?_) (fun x ↦ ?_), ?_⟩
  · simp only [cDiff_pos, exists_inter_equiv_iff, ComplementedFamily.complSubset_pos,
      fin4ComplFamily_pos, in_fin4PosSubset]
    rcases fin2_cases x with rfl | rfl
    · rw [fin4PosPred_zero, fin4PosPred_zero, hb0_neg, fin4DiffOp, fin4Val0_ofBits, hvk_eq]
      cases fin4Val0 i <;> cases b0 <;> simp
    · rw [fin4PosPred_one, fin4PosPred_one]
      simp only [Bool.false_eq_true, false_and]
  · simp only [cDiff_neg, exists_union_equiv_iff, exists_inter_equiv_iff,
      ComplementedFamily.complSubset_pos, ComplementedFamily.complSubset_neg,
      fin4ComplFamily_pos, fin4ComplFamily_neg, in_fin4PosSubset, in_fin4NegSubset]
    rcases fin2_cases x with rfl | rfl
    · rw [fin4PosPred_zero, fin4NegPred_zero, fin4NegPred_zero, hb0_pos, hb0_neg,
        fin4DiffOp, fin4Val0_ofBits, hvk_eq]
      cases fin4Val0 i <;> cases b0 <;> simp
    · rw [fin4PosPred_one, fin4NegPred_one, fin4NegPred_one]
      simp only [Bool.false_eq_true, false_and, false_or]
      have hd1'' : ((fin4Def1 i = true ∧ ∃ b : B.neg.Carrier, B.neg.toFun b ≈ 1) ∨
          (fin4Def1 i = true ∧ ∃ a : B.pos.Carrier, B.pos.toFun a ≈ 1)) ↔
          (fin4Def1 i = true ∧ d1 = true) := by
        rw [← hd1_iff]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, Or.inr h1.2⟩) (fun h2 ↦ ⟨h2.1, Or.inl h2.2⟩),
          fun ⟨hi, hd⟩ ↦ hd.elim (fun ha ↦ Or.inr ⟨hi, ha⟩) (fun hb ↦ Or.inl ⟨hi, hb⟩)⟩
      rw [hd1'', fin4DiffOp, fin4Def1_ofBits, hdk_eq]
      cases fin4Def1 i <;> cases d1 <;> simp
  · rw [fin4DiffOp, fin4Val0_ofBits, hvk_eq]
    cases fin4Val0 i <;> cases b0 <;> norm_num

private lemma fin4_val0_iterBinOp_andOp (α : ℕ → Fin 4) (m : ℕ) :
    fin4Val0 (iterBinOp fin4AndOp α m) = true ↔ ∀ k ≤ m, fin4Val0 (α k) = true := by
  induction m with
  | zero => simp only [iterBinOp_zero, Nat.le_zero, forall_eq]
  | succ m ih =>
    rw [iterBinOp_succ, fin4AndOp, fin4Val0_ofBits, Bool.and_eq_true, ih]
    exact ⟨fun ⟨hm, hm1⟩ k hk ↦ (Nat.le_succ_iff.mp hk).elim (hm k) (· ▸ hm1),
      fun h ↦ ⟨fun k hk ↦ h k (Nat.le_succ_of_le hk), h (m + 1) (Nat.le_refl _)⟩⟩

private noncomputable def fin4PreMeasure : PreMeasureSpace.{0, 0, 0} (Fin 2) (Fin 4) where
  family := fin4ComplFamily
  isSet := fin4ComplFamily_isSet
  orOp := fin4OrOp
  andOp := fin4AndOp
  diffOp := fin4DiffOp
  mu i := if fin4Val0 i then 1 else 0
  mu_congr h := by rw [(eqSetoid_r _ _).mp h]
  mu_nonneg i := by split_ifs <;> norm_num
  pms1_or := fin4_pms1_or
  pms1_and := fin4_pms1_and
  pms1_diff := fin4_pms1_diff
  pms1_add i j := by
    simp only [fin4OrOp, fin4AndOp, fin4Val0_ofBits]
    cases fin4Val0 i <;> cases fin4Val0 j <;> norm_num
  pms2 := fin4_pms2
  pms3 := ⟨0, by norm_num [fin4Val0]⟩
  pms4 α l hl hlpos := by
    have hall : ∀ n : ℕ, fin4Val0 (α n) = true := by
      intro n; by_contra hfalse
      have hn : fin4Val0 (α n) = false := Bool.eq_false_iff.mpr hfalse
      have hzero : ∀ m ≥ n,
          (if fin4Val0 (iterBinOp fin4AndOp α m) then (1 : ℝ) else 0) = 0 := by
        intro m hm
        have hnot : ¬ fin4Val0 (iterBinOp fin4AndOp α m) = true := by
          rw [fin4_val0_iterBinOp_andOp]
          exact fun hall' ↦ Bool.noConfusion (hn.symm.trans (hall' n hm))
        simp [Bool.eq_false_iff.mpr hnot]
      have hz := (tendsto_const_nhds (x := (0 : ℝ))).congr'
        (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ (hzero m hm).symm⟩)
      have hl0 : l = 0 := tendsto_nhds_unique hl hz; linarith
    refine ⟨0, fun n ↦ ?_⟩
    change ∃ a : (fin4PosSubset (α n)).Carrier, (fin4PosSubset (α n)).toFun a ≈ 0
    rw [in_fin4PosSubset, fin4PosPred_zero]
    exact hall n

private lemma fin4_not_absorption :
    ∃ (M : PreMeasureSpace.{0, 0, 0} (Fin 2) (Fin 4)) (i j : Fin 4),
      ¬ (M.orOp (M.andOp i j) i ≈ i) ∧ ¬ (M.andOp (M.orOp i j) i ≈ i) := by
  refine ⟨fin4PreMeasure, 1, 0, ?_, ?_⟩
  · change fin4OrOp (fin4AndOp 1 0) 1 ≠ 1; decide
  · change fin4AndOp (fin4OrOp 1 0) 1 ≠ 1; decide

private lemma fin4_not_indexLE_imp_complSubsetLE :
    ∃ (M : PreMeasureSpace.{0, 0, 0} (Fin 2) (Fin 4)) (i j : Fin 4),
      M.toStar.indexLE i j ∧ ¬ (M.family.complSubset i).LE (M.family.complSubset j) := by
  refine ⟨fin4PreMeasure, 0, 1, ?_, ?_⟩
  · rw [PreMeasureSpaceStar.indexLE_def, PreMeasureSpace.toStar_andOp]
    change fin4AndOp 0 1 = 0; decide
  · intro hle
    rw [ComplementedSubset.le_def, subsetLE_iff_inSub, subsetLE_iff_inSub] at hle
    simp only [fin4PreMeasure, ComplementedFamily.complSubset_neg,
      fin4ComplFamily_neg, in_fin4NegSubset] at hle
    exact Bool.noConfusion ((hle.2 1 (by decide)).symm.trans (by decide : fin4NegPred 0 1 = false))

private lemma fin4_not_complSubsetLE_imp_indexLE :
    ∃ (M : PreMeasureSpace.{0, 0, 0} (Fin 2) (Fin 4)) (i j : Fin 4),
      (M.family.complSubset i).LE (M.family.complSubset j) ∧ ¬ M.toStar.indexLE i j := by
  refine ⟨fin4PreMeasure, 1, 0, ?_, ?_⟩
  · rw [ComplementedSubset.le_def, subsetLE_iff_inSub, subsetLE_iff_inSub]
    simp only [fin4PreMeasure, ComplementedFamily.complSubset_pos,
      ComplementedFamily.complSubset_neg, fin4ComplFamily_pos, fin4ComplFamily_neg,
      in_fin4PosSubset, in_fin4NegSubset]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases fin2_cases x with rfl | rfl <;> revert hx <;> decide
    · rcases fin2_cases x with rfl | rfl <;> revert hx <;> decide
  · rw [PreMeasureSpaceStar.indexLE_def, PreMeasureSpace.toStar_andOp]
    change fin4AndOp 1 0 ≠ 1; decide

private lemma fin4_partialPreMeasure_witness :
    ∃ (M : PreMeasureSpace.{0, 0, 0} (Fin 2) (Fin 4)) (i j : Fin 4),
      0 < M.mu i ∧ M.mu j = 0 ∧ ¬ (M.family.complSubset i).IsTotal := by
  refine ⟨fin4PreMeasure, 0, 2, ?_, ?_, ?_⟩
  · change (0 : ℝ) < if fin4Val0 0 = true then 1 else 0; norm_num [fin4Val0]
  · change (if fin4Val0 2 = true then (1 : ℝ) else 0) = 0; norm_num [fin4Val0]
  · intro htot
    obtain ⟨e⟩ := htot.1
    have hcomm := (eqSetoid_r _ _).mp (e.comm (1 : Fin 2))
    rcases he1 : e.toFun (1 : Fin 2) with a | b
    · rw [he1] at hcomm
      have ha1 : a.1 = 1 := hcomm
      have ha2 : fin4PosPred 0 a.1 = true := a.2
      rw [ha1] at ha2
      exact absurd ha2 (by decide)
    · rw [he1] at hcomm
      have hb1 : b.1 = 1 := hcomm
      have hb2 : fin4NegPred 0 b.1 = true := b.2
      rw [hb1] at hb2
      exact absurd hb2 (by decide)

end Fin4Counterexample

/-- Non-absorption witness for a `PreMeasureSpace`: both `(i ∧ j) ∨ i ≈ i` and `(i ∨ j) ∧ i ≈ i`
fail in the 4-element `Fin 2` partial complemented pre-measure space. -/
theorem not_preMeasure_absorption :
    ∃ (M : @PreMeasureSpace.{0, 0, 0} (Fin 2) (Fin 4)
        (eqSetoid (Fin 2)) (neInequality (Fin 2)) (eqSetoid (Fin 4)) ⟨0⟩)
      (i j : Fin 4),
      ¬ (eqSetoid (Fin 4)).r
          (@PreMeasureSpace.orOp _ _ (eqSetoid (Fin 2)) (neInequality (Fin 2))
            (eqSetoid (Fin 4)) ⟨0⟩ M
            (@PreMeasureSpace.andOp _ _ (eqSetoid (Fin 2)) (neInequality (Fin 2))
              (eqSetoid (Fin 4)) ⟨0⟩ M i j) i) i ∧
      ¬ (eqSetoid (Fin 4)).r
          (@PreMeasureSpace.andOp _ _ (eqSetoid (Fin 2)) (neInequality (Fin 2))
            (eqSetoid (Fin 4)) ⟨0⟩ M
            (@PreMeasureSpace.orOp _ _ (eqSetoid (Fin 2)) (neInequality (Fin 2))
              (eqSetoid (Fin 4)) ⟨0⟩ M i j) i) i :=
  fin4_not_absorption

/-- Counterexample to the forward implication of Corollary 6.4(ii):
`M.toStar.indexLE i j` holds for `({0}, ∅)` and `({0}, {1})`, yet `({0}, ∅) ⊆ ({0}, {1})` fails. -/
theorem not_indexLE_imp_complSubsetLE :
    ∃ (M : @PreMeasureSpace.{0, 0, 0} (Fin 2) (Fin 4)
        (eqSetoid (Fin 2)) (neInequality (Fin 2)) (eqSetoid (Fin 4)) ⟨0⟩)
      (i j : Fin 4),
      @PreMeasureSpaceStar.indexLE (Fin 2) (Fin 4)
          (eqSetoid (Fin 2)) (neInequality (Fin 2)) (eqSetoid (Fin 4)) ⟨0⟩
          (@PreMeasureSpace.toStar (Fin 2) (Fin 4)
            (eqSetoid (Fin 2)) (neInequality (Fin 2)) (eqSetoid (Fin 4)) ⟨0⟩ M) i j ∧
      ¬ @ComplementedSubset.LE (Fin 2) (eqSetoid (Fin 2)) (neInequality (Fin 2))
          (@ComplementedFamily.complSubset (Fin 4) (Fin 2)
            (eqSetoid (Fin 4)) (eqSetoid (Fin 2)) (neInequality (Fin 2))
            (@PreMeasureSpace.family (Fin 2) (Fin 4)
              (eqSetoid (Fin 2)) (neInequality (Fin 2)) (eqSetoid (Fin 4)) ⟨0⟩ M) i)
          (@ComplementedFamily.complSubset (Fin 4) (Fin 2)
            (eqSetoid (Fin 4)) (eqSetoid (Fin 2)) (neInequality (Fin 2))
            (@PreMeasureSpace.family (Fin 2) (Fin 4)
              (eqSetoid (Fin 2)) (neInequality (Fin 2)) (eqSetoid (Fin 4)) ⟨0⟩ M) j) :=
  fin4_not_indexLE_imp_complSubsetLE

/-- Counterexample to the converse implication of Corollary 6.4(ii):
`({0}, {1}) ⊆ ({0}, ∅)` holds as complemented subsets, yet `M.toStar.indexLE 1 0` fails. -/
theorem not_complSubsetLE_imp_indexLE :
    ∃ (M : @PreMeasureSpace.{0, 0, 0} (Fin 2) (Fin 4)
        (eqSetoid (Fin 2)) (neInequality (Fin 2)) (eqSetoid (Fin 4)) ⟨0⟩)
      (i j : Fin 4),
      @ComplementedSubset.LE (Fin 2) (eqSetoid (Fin 2)) (neInequality (Fin 2))
          (@ComplementedFamily.complSubset (Fin 4) (Fin 2)
            (eqSetoid (Fin 4)) (eqSetoid (Fin 2)) (neInequality (Fin 2))
            (@PreMeasureSpace.family (Fin 2) (Fin 4)
              (eqSetoid (Fin 2)) (neInequality (Fin 2)) (eqSetoid (Fin 4)) ⟨0⟩ M) i)
          (@ComplementedFamily.complSubset (Fin 4) (Fin 2)
            (eqSetoid (Fin 4)) (eqSetoid (Fin 2)) (neInequality (Fin 2))
            (@PreMeasureSpace.family (Fin 2) (Fin 4)
              (eqSetoid (Fin 2)) (neInequality (Fin 2)) (eqSetoid (Fin 4)) ⟨0⟩ M) j) ∧
      ¬ @PreMeasureSpaceStar.indexLE (Fin 2) (Fin 4)
          (eqSetoid (Fin 2)) (neInequality (Fin 2)) (eqSetoid (Fin 4)) ⟨0⟩
          (@PreMeasureSpace.toStar (Fin 2) (Fin 4)
            (eqSetoid (Fin 2)) (neInequality (Fin 2)) (eqSetoid (Fin 4)) ⟨0⟩ M) i j :=
  fin4_not_complSubsetLE_imp_indexLE

/-- Non-vacuity witness for `PreMeasureSpace` on genuinely partial (non-total) complemented
subsets: `fin4PreMeasure` has measure `1` at `0`, measure `0` at `2`, and a non-total
complemented subset at index `0`. -/
theorem fin4_partialPreMeasure_exists :
    ∃ (M : @PreMeasureSpace.{0, 0, 0} (Fin 2) (Fin 4)
        (eqSetoid (Fin 2)) (neInequality (Fin 2)) (eqSetoid (Fin 4)) ⟨0⟩)
      (i j : Fin 4),
      0 < (@PreMeasureSpace.mu (Fin 2) (Fin 4)
          (eqSetoid (Fin 2)) (neInequality (Fin 2)) (eqSetoid (Fin 4)) ⟨0⟩ M i) ∧
      (@PreMeasureSpace.mu (Fin 2) (Fin 4)
          (eqSetoid (Fin 2)) (neInequality (Fin 2)) (eqSetoid (Fin 4)) ⟨0⟩ M j) = 0 ∧
      ¬ @ComplementedSubset.IsTotal (Fin 2) (eqSetoid (Fin 2)) (neInequality (Fin 2))
          (@ComplementedFamily.complSubset (Fin 4) (Fin 2)
            (eqSetoid (Fin 4)) (eqSetoid (Fin 2)) (neInequality (Fin 2))
            (@PreMeasureSpace.family (Fin 2) (Fin 4)
              (eqSetoid (Fin 2)) (neInequality (Fin 2)) (eqSetoid (Fin 4)) ⟨0⟩ M) i) :=
  fin4_partialPreMeasure_witness

end Papers.arxiv_2207_08684.BishopMeasure
