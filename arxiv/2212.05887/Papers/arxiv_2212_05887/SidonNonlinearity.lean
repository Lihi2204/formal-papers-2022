module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Péter Nagy, "Thin Sidon sets and the
   nonlinearity of vectorial Boolean functions", arXiv:2212.05887v2,
   https://arxiv.org/abs/2212.05887. Copyright © 2022 Gábor Péter Nagy, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.Sidon
public import PaperLib.FieldTheory.Finite.DifferentialUniformity
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.Algebra.CharP.Two
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Tactic.Linarith

/-!
# Thin Sidon Sets and the Nonlinearity of Vectorial Boolean Functions

Formalizes Sidon sets and $t$-thin Sidon sets in abelian groups together with the differential
uniformity, component nonlinearity, and vectorial nonlinearity of vectorial Boolean functions over
$\mathbb{F}_2$, proved under standard Lean axioms, reusing canonical
`Function.differentialUniformity`, `Function.IsAPN`, and `FiniteField.isAPN_cube` from
`PaperLib.FieldTheory.Finite.DifferentialUniformity`.

## Main declarations

* `Papers.arxiv_2212_05887.IsSidonSet`, `Papers.arxiv_2212_05887.IsCompleteSidonSet`,
  `Papers.arxiv_2212_05887.IsThinSidonSet`: Sidon, complete Sidon, and $t$-thin Sidon sets.
* `Papers.arxiv_2212_05887.exists_isSidonSet_not_unrestricted_two_thin`: counterexamples showing
  that the $t$-thin intersection bound requires `a ≠ 0`.
* `Papers.arxiv_2212_05887.card_sub_eq_le_of_isThinSidonSet`,
  `Papers.arxiv_2212_05887.card_le_sqrt_add_half_of_isThinSidonSet`,
  `Papers.arxiv_2212_05887.card_lt_sqrt_add_half_of_isThinSidonSet`,
  `Papers.arxiv_2212_05887.IsSidonSet.isThinSidonSet_two`,
  `Papers.arxiv_2212_05887.isSidonSet_iff_isThinSidonSet_one_of_odd_card`,
  `Papers.arxiv_2212_05887.isSidonSet_iff_isThinSidonSet_two_of_add_self_eq_zero`: counting
  bounds and $1$-thin / $2$-thin characterizations of Sidon sets.
* `Papers.arxiv_2212_05887.IsBooleanAffine`, `Papers.arxiv_2212_05887.booleanAffineSet`,
  `Papers.arxiv_2212_05887.componentNonlinearity`,
  `Papers.arxiv_2212_05887.vectorialNonlinearity`,
  `Papers.arxiv_2212_05887.functionGraph`: Boolean affine maps, nonlinearities, and function
  graphs (paired with canonical `Function.differentialUniformity` and `Function.IsAPN`).
* `Papers.arxiv_2212_05887.componentNonlinearity_le_vectorialNonlinearity`,
  `Papers.arxiv_2212_05887.isAPN_iff_isSidonSet_functionGraph`,
  `Papers.arxiv_2212_05887.isSidonSet_cube_functionGraph`,
  `Papers.arxiv_2212_05887.not_isCompleteSidonSet_functionGraph_iff`,
  `Papers.arxiv_2212_05887.isThinSidonSet_preimage_singleton`,
  `Papers.arxiv_2212_05887.isSidonSet_preimage_singleton_of_isAPN`,
  `Papers.arxiv_2212_05887.differentialUniformity_add_of_isBooleanAffine`,
  `Papers.arxiv_2212_05887.vectorialNonlinearity_ge_of_differentialUniformity`,
  `Papers.arxiv_2212_05887.vectorialNonlinearity_ge_of_isAPN`,
  `Papers.arxiv_2212_05887.vectorialNonlinearity_ge_of_sidon_card_le`,
  `Papers.arxiv_2212_05887.cubeAPNFin3`: APN graph & completeness criteria, level-set thinness,
  vectorial nonlinearity bounds, and the cubic APN witness on `Fin 3 → ZMod 2`.

## Source correspondence

Formalizes Sections 1, 2, and 4 of `arXiv:2212.05887v2` (`apn_sidon_dist5.tex`, lines 90–216,
236, and 288–331): Definitions (i)–(vi) and Definition 3 (`IsBooleanAffine`,
`componentNonlinearity`, `vectorialNonlinearity`, `Function.differentialUniformity`,
`Function.IsAPN`, `IsSidonSet`, `IsCompleteSidonSet`, `IsThinSidonSet`); Theorem 1 /
`thm:nonlinearity` (`vectorialNonlinearity_ge_of_differentialUniformity`,
`vectorialNonlinearity_ge_of_isAPN`); Carlet's criterion
(`not_isCompleteSidonSet_functionGraph_iff`); Lindström's cube graph `eq:cubeexample`
(`FiniteField.isAPN_cube`, `isSidonSet_cube_functionGraph`, `ncard_cube_functionGraph`); Lemma 4
(`card_sub_eq_le_of_isThinSidonSet`, `card_le_sqrt_add_half_of_isThinSidonSet`,
`card_lt_sqrt_add_half_of_isThinSidonSet`); Lemma 5 / `lm:tSidon`
(`IsSidonSet.isThinSidonSet_two`, `isSidonSet_iff_isThinSidonSet_one_of_odd_card`,
`isSidonSet_iff_isThinSidonSet_two_of_add_self_eq_zero`); Lemma 6
(`isAPN_iff_isSidonSet_functionGraph`); Section 3 spanning remark
(`span_eq_top_of_isCompleteSidonSet`); Lemma 9 / `lm:deltafthin`
(`isThinSidonSet_preimage_singleton`, `isSidonSet_preimage_singleton_of_isAPN`); Lemma 10 /
`lm:samedelta` (`differentialUniformity_add_of_isBooleanAffine`); Proposition 11 /
`pr:APNstrong` (`vectorialNonlinearity_ge_of_sidon_card_le`,
`four_le_vectorialNonlinearity_cubeAPNFin3`).

## Formalization Notes

* Definition 3(ii) (`apn_sidon_dist5.tex`, line 178) writes $|T \cap (T + a)| \le t$ for "any
  $a \in A$" without excluding $a = 0$, whereas Lemma 4(i) (line 187) and Lemma 5 (line 206)
  restrict to $a \in A \setminus \{0\}$. At $a = 0$, $|T \cap (T + 0)| = |T|$ would force
  $|T| \le t$, contradicting Lemma 5; see `exists_isSidonSet_not_unrestricted_two_thin`.
* Theorem 1 (`thm:nonlinearity`, `apn_sidon_dist5.tex`, lines 129–134) and Lemma 9
  (`lm:deltafthin`, lines 292–294) require `[Nontrivial V]` (`n ≥ 1`), matching the paper's
  standing observation $\delta_f \ge 2$ (`apn_sidon_dist5.tex`, line 107). At $n = 0$ (`|V| = 1`),
  $\delta_f = 0$ and $\mathrm{NL}_{\mathbf{v}}(f) = 0$, so `2^0 - √0 · 2^0 - 1/2 = 1/2 ≤ 0` fails
  (`not_vectorialNonlinearity_ge_of_differentialUniformity_fin0`), whereas
  `vectorialNonlinearity_ge_of_isAPN` needs no extra `[Nontrivial V]` binder because
  `Function.IsAPN f` already enforces `Nontrivial`.
-/

public section

namespace Papers.arxiv_2212_05887

open Finset Function
open scoped Pointwise

/-! ### Section 2: Sidon sets and $t$-thin Sidon sets in abelian groups -/

section SidonSets

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- A subset `S` of an additive commutative group `A` is a *Sidon set* if no four elements of
`S` with at least three distinct satisfy `x + y = z + w` (so `x + x = z + z` is permitted). -/
def IsSidonSet (S : Set A) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → ∀ ⦃w⦄, w ∈ S →
    3 ≤ ({x, y, z, w} : Set A).ncard → x + y ≠ z + w

/-- Definitional unfolding of `IsSidonSet`. -/
theorem isSidonSet_def (S : Set A) :
    IsSidonSet S = (∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → ∀ ⦃w⦄, w ∈ S →
      3 ≤ ({x, y, z, w} : Set A).ncard → x + y ≠ z + w) := by rfl

private lemma ncard_four_lt_three_iff {α : Type*} {x y z w : α} :
    ({x, y, z, w} : Set α).ncard < 3 ↔
      x = y ∧ z = w ∨ x = z ∧ y = w ∨ x = w ∧ y = z ∨
      x = y ∧ y = z ∨ x = y ∧ y = w ∨ x = z ∧ z = w ∨ y = z ∧ z = w := by
  classical
  let F : Finset α := {x, y, z, w}
  have hcoe : (F : Set α) = {x, y, z, w} := by simp [F]
  rw [← hcoe, Set.ncard_coe_finset]
  have le2 (a b : α) (h : F ⊆ {a, b}) : #F < 3 := by
    have h1 := Finset.card_le_card h
    have h2 : #({a, b} : Finset α) ≤ 2 := (Finset.card_insert_le a {b}).trans (by simp)
    omega
  refine ⟨fun hlt ↦ ?_, fun hor ↦ ?_⟩
  · by_contra hnot
    have not3 (a b c : α) (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
        (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
      have hsub : ({a, b, c} : Finset α) ⊆ F := fun u hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      have hc3 : #({a, b, c} : Finset α) = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
      exact (hc3 ▸ Finset.card_le_card hsub).not_gt hlt
    have hxF : x ∈ F := by simp [F]
    have hyF : y ∈ F := by simp [F]
    have hzF : z ∈ F := by simp [F]
    have hwF : w ∈ F := by simp [F]
    by_cases hxy : x = y
    · subst hxy; exact not3 x z w hxF hzF hwF (by tauto) (by tauto) (by tauto)
    · by_cases hxz : x = z
      · subst hxz; exact not3 x y w hxF hyF hwF hxy (by tauto) (by tauto)
      · by_cases hyz : y = z
        · subst hyz; exact not3 x y w hxF hyF hwF hxy (by tauto) (by tauto)
        · exact not3 x y z hxF hyF hzF hxy hxz hyz
  · have mksub (a b : α) (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
        (hz : z = a ∨ z = b) (hw : w = a ∨ w = b) : F ⊆ {a, b} := fun u hu ↦ by
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le2 x z (mksub x z (.inl rfl) (.inl rfl) (.inr rfl) (.inr rfl))
    · exact le2 x y (mksub x y (.inl rfl) (.inr rfl) (.inl rfl) (.inr rfl))
    · exact le2 x y (mksub x y (.inl rfl) (.inr rfl) (.inr rfl) (.inl rfl))
    · exact le2 x w (mksub x w (.inl rfl) (.inl rfl) (.inl rfl) (.inr rfl))
    · exact le2 x z (mksub x z (.inl rfl) (.inl rfl) (.inr rfl) (.inl rfl))
    · exact le2 x y (mksub x y (.inl rfl) (.inr rfl) (.inl rfl) (.inl rfl))
    · exact le2 x y (mksub x y (.inl rfl) (.inr rfl) (.inr rfl) (.inr rfl))

/-- Pairwise-sum characterization of `IsSidonSet`: whenever `x, y, z, w ∈ S` satisfy
`x + y = z + w`, either `{x, y} = {z, w}` as multisets or both pairs are equal-element doubles
`x = y ∧ z = w`. -/
@[grind =]
theorem isSidonSet_iff {S : Set A} :
    IsSidonSet S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → ∀ ⦃w⦄, w ∈ S →
      x + y = z + w → (x = z ∧ y = w) ∨ (x = w ∧ y = z) ∨ (x = y ∧ z = w) := by
  refine ⟨fun hS x hx y hy z hz w hw hsum ↦ ?_, fun hS x hx y hy z hz w hw hcard hsum ↦ ?_⟩
  · have hlt : ({x, y, z, w} : Set A).ncard < 3 := by
      by_contra hge; exact hS hx hy hz hw (not_lt.mp hge) hsum
    rcases ncard_four_lt_three_iff.mp hlt with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, add_left_cancel hsum⟩
    · exact Or.inr (Or.inl ⟨rfl, add_left_cancel (hsum.trans (add_comm z x))⟩)
    · exact Or.inl ⟨rfl, add_left_cancel hsum⟩
    · exact Or.inr (Or.inl ⟨add_right_cancel (hsum.trans (add_comm y y)), rfl⟩)
  · have hlt : ({x, y, z, w} : Set A).ncard < 3 := by
      rw [ncard_four_lt_three_iff]
      rcases hS hx hy hz hw hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
    omega

/-- Difference-form characterization of `IsSidonSet`: for any four elements of `S` of which at
least three are distinct, `x - z ≠ w - y`. -/
theorem isSidonSet_iff_sub_ne_sub {S : Set A} :
    IsSidonSet S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → ∀ ⦃w⦄, w ∈ S →
      3 ≤ ({x, y, z, w} : Set A).ncard → x - z ≠ w - y := by
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦
    forall₂_congr fun z _ ↦ forall₂_congr fun w _ ↦ imp_congr_right fun _ ↦ ?_
  rw [ne_eq, ne_eq, sub_eq_sub_iff_add_eq_add, add_comm w z]

/-- Decidability of `IsSidonSet` on coercions of finite sets in a group with decidable equality. -/
instance instDecidableIsSidonSet [DecidableEq A] {S : Finset A} :
    Decidable (IsSidonSet (S : Set A)) :=
  decidable_of_iff
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
      x + y = z + w → (x = z ∧ y = w) ∨ (x = w ∧ y = z) ∨ (x = y ∧ z = w))
    isSidonSet_iff.symm

/-- Subsets of Sidon sets are Sidon sets. -/
theorem IsSidonSet.mono {S T : Set A} (hST : S ⊆ T) (hT : IsSidonSet T) : IsSidonSet S :=
  fun _ hx _ hy _ hz _ hw hcard ↦ hT (hST hx) (hST hy) (hST hz) (hST hw) hcard

/-- The empty set is a Sidon set. -/
@[simp]
theorem isSidonSet_empty : IsSidonSet (∅ : Set A) := fun _ hx ↦ hx.elim

/-- Every singleton is a Sidon set. -/
@[simp]
theorem isSidonSet_singleton (a : A) : IsSidonSet ({a} : Set A) := by
  rw [isSidonSet_iff]; rintro x rfl y rfl z rfl w rfl _; exact Or.inl ⟨rfl, rfl⟩

/-- Every pair is a Sidon set in the group-theoretic sense. -/
@[simp]
theorem isSidonSet_pair (a b : A) : IsSidonSet ({a, b} : Set A) := by
  intro x hx y hy z hz w hw hcard
  have hsub : ({x, y, z, w} : Set A) ⊆ {a, b} := fun u hu ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hx hy hz hw ⊢
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  have hle : ({x, y, z, w} : Set A).ncard ≤ 2 :=
    (Set.ncard_le_ncard hsub (by simp)).trans ((Set.ncard_insert_le a {b}).trans (by simp))
  omega

/-- Every classical additive Sidon set (`Set.IsAddSidon`) is a Sidon set (`IsSidonSet`). -/
theorem isSidonSet_of_isAddSidon {S : Set A} (hS : Set.IsAddSidon S) : IsSidonSet S := by
  rw [isSidonSet_iff]
  intro x hx y hy z hz w hw hsum
  exact (hS hx hy hz hw hsum).elim Or.inl (Or.inr ∘ Or.inl)

/-- When doubling `x ↦ x + x` is injective on `A` (for instance when `A` has odd order),
`IsSidonSet S` coincides with the classical $B_2$ predicate `Set.IsAddSidon S`. -/
theorem isSidonSet_iff_isAddSidon (hdbl : ∀ x y : A, x + x = y + y → x = y) {S : Set A} :
    IsSidonSet S ↔ Set.IsAddSidon S := by
  refine ⟨fun hS x hx y hy z hz w hw hsum ↦ ?_, isSidonSet_of_isAddSidon⟩
  rcases isSidonSet_iff.mp hS hx hy hz hw hsum with h | h | ⟨rfl, rfl⟩
  · exact Or.inl h
  · exact Or.inr h
  · have hxz := hdbl x z hsum; exact Or.inl ⟨hxz, hxz⟩

/-- Sidon sets are preserved under right translation `x ↦ x + a`. -/
theorem IsSidonSet.image_add_right {S : Set A} (hS : IsSidonSet S) (a : A) :
    IsSidonSet ((· + a) '' S) := by
  rw [isSidonSet_iff]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hsum
  have hsum' : x + y = z + w := add_right_cancel (b := a + a) (by
    calc (x + y) + (a + a) = (x + a) + (y + a) := by abel
      _ = (z + a) + (w + a) := hsum
      _ = (z + w) + (a + a) := by abel)
  rcases isSidonSet_iff.mp hS hx hy hz hw hsum' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

/-- Right translation `(· + a) '' S` preserves `IsSidonSet` in both directions. -/
theorem isSidonSet_image_add_right {S : Set A} {a : A} :
    IsSidonSet ((· + a) '' S) ↔ IsSidonSet S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_add_right a⟩
  have heq : ((· + -a) '' ((· + a) '' S)) = S := by ext x; simp [add_assoc]
  exact heq ▸ h.image_add_right (-a)

/-- Left additive action `a +ᵥ S` preserves `IsSidonSet`. -/
theorem IsSidonSet.vadd_set {S : Set A} (hS : IsSidonSet S) (a : A) : IsSidonSet (a +ᵥ S) := by
  have heq : a +ᵥ S = (· + a) '' S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, add_comm y a⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, add_comm a y⟩
  exact heq ▸ hS.image_add_right a

/-- Left translation `a +ᵥ S` preserves `IsSidonSet` in both directions. -/
@[simp]
theorem isSidonSet_vadd_set {S : Set A} {a : A} : IsSidonSet (a +ᵥ S) ↔ IsSidonSet S :=
  ⟨fun h ↦ by simpa using h.vadd_set (-a), fun h ↦ h.vadd_set a⟩

/-- Additive equivalences preserve `IsSidonSet`. -/
theorem IsSidonSet.map_addEquiv {S : Set A} (hS : IsSidonSet S) (e : A ≃+ B) :
    IsSidonSet (e '' S) := by
  rw [isSidonSet_iff]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hsum
  have hsum' : x + y = z + w := e.injective (by simpa [map_add] using hsum)
  rcases isSidonSet_iff.mp hS hx hy hz hw hsum' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

/-- Image under an additive equivalence is a Sidon set if and only if the original set is. -/
@[simp]
theorem isSidonSet_image_addEquiv {S : Set A} (e : A ≃+ B) :
    IsSidonSet (e '' S) ↔ IsSidonSet S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_addEquiv e⟩
  have heq : e.symm '' (e '' S) = S := by ext x; simp
  exact heq ▸ h.map_addEquiv e.symm

/-- A Sidon set `S ⊆ A` is *complete* (or maximal) if adjoining any element `a ∉ S` destroys the
Sidon property. -/
def IsCompleteSidonSet (S : Set A) : Prop :=
  IsSidonSet S ∧ ∀ a ∉ S, ¬ IsSidonSet (insert a S)

/-- Definitional unfolding of `IsCompleteSidonSet`. -/
theorem isCompleteSidonSet_def (S : Set A) :
    IsCompleteSidonSet S = (IsSidonSet S ∧ ∀ a ∉ S, ¬ IsSidonSet (insert a S)) := by rfl

/-- Logical characterization of `IsCompleteSidonSet`. -/
@[grind =]
theorem isCompleteSidonSet_iff {S : Set A} :
    IsCompleteSidonSet S ↔ IsSidonSet S ∧ ∀ a ∉ S, ¬ IsSidonSet (insert a S) := Iff.rfl

/-- Right translation preserves completeness of Sidon sets. -/
theorem isCompleteSidonSet_image_add_right {S : Set A} {a : A} :
    IsCompleteSidonSet ((· + a) '' S) ↔ IsCompleteSidonSet S := by
  refine ⟨fun ⟨hS, hmax⟩ ↦ ⟨isSidonSet_image_add_right.mp hS, fun b hb hains ↦ ?_⟩,
    fun ⟨hS, hmax⟩ ↦ ⟨hS.image_add_right a, fun b hb hbins ↦ ?_⟩⟩
  · have hba : b + a ∉ (· + a) '' S := fun ⟨c, hc, hca⟩ ↦ hb (add_right_cancel hca ▸ hc)
    have himg : (· + a) '' insert b S = insert (b + a) ((· + a) '' S) := Set.image_insert_eq
    exact hmax (b + a) hba (himg ▸ hains.image_add_right a)
  · have hba : b + -a ∉ S := fun hc ↦ hb ⟨b + -a, hc, neg_add_cancel_right b a⟩
    have himg : (· + -a) '' insert b ((· + a) '' S) = insert (b + -a) S := by
      rw [Set.image_insert_eq]; congr 1; ext x; simp [add_assoc]
    exact hmax (b + -a) hba (himg ▸ hbins.image_add_right (-a))

/-- Additive equivalences preserve completeness of Sidon sets. -/
@[simp]
theorem isCompleteSidonSet_image_addEquiv {S : Set A} (e : A ≃+ B) :
    IsCompleteSidonSet (e '' S) ↔ IsCompleteSidonSet S := by
  refine ⟨fun ⟨hS, hmax⟩ ↦ ⟨(isSidonSet_image_addEquiv e).mp hS, fun b hb hbins ↦ ?_⟩,
    fun ⟨hS, hmax⟩ ↦ ⟨hS.map_addEquiv e, fun b hb hbins ↦ ?_⟩⟩
  · have heb : e b ∉ e '' S := fun ⟨c, hc, hce⟩ ↦ hb (e.injective hce ▸ hc)
    have himg : e '' insert b S = insert (e b) (e '' S) := Set.image_insert_eq
    exact hmax (e b) heb (himg ▸ hbins.map_addEquiv e)
  · have heb : e.symm b ∉ S := fun hc ↦ hb ⟨e.symm b, hc, e.apply_symm_apply b⟩
    have himg : e.symm '' insert b (e '' S) = insert (e.symm b) S := by
      rw [Set.image_insert_eq]; congr 1; ext x; simp
    exact hmax (e.symm b) heb (himg ▸ hbins.map_addEquiv e.symm)

/-- In an $\mathbb{F}_2$-vector space, every complete Sidon set spans the whole space: if `a` lay
outside `Submodule.span (ZMod 2) S`, then `insert a S` would remain Sidon. -/
theorem span_eq_top_of_isCompleteSidonSet {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {S : Set V} (hS : IsCompleteSidonSet S) :
    Submodule.span (ZMod 2) S = ⊤ := by
  rw [eq_top_iff]
  intro a _
  by_contra ha_span
  have haS : a ∉ S := fun ha ↦ ha_span (Submodule.subset_span ha)
  have hmem3 : ∀ {u v t : V}, u ∈ S → v ∈ S → t ∈ S → u + v + t ∈ Submodule.span (ZMod 2) S :=
    fun hu hv ht ↦ add_mem (add_mem (Submodule.subset_span hu) (Submodule.subset_span hv))
      (Submodule.subset_span ht)
  have eq0 : ∀ {u v : V}, u + v = 0 → u = v := fun {u v} huv ↦ by
    calc u = u + (v + v) := by rw [ZModModule.add_self, add_zero]
      _ = v := by rw [← add_assoc, huv, zero_add]
  apply hS.2 a haS
  rw [isSidonSet_iff]
  intro x hx y hy z hz w hw hsum
  simp only [Set.mem_insert_iff] at hx hy hz hw
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    rcases hz with hz | hz <;> rcases hw with hw | hw
  · exact Or.inl ⟨hx.trans hz.symm, hy.trans hw.symm⟩
  · rw [hx, hy, hz, ZModModule.add_self] at hsum; exact (haS ((eq0 hsum.symm) ▸ hw)).elim
  · rw [hx, hy, hw, ZModModule.add_self, add_comm z a] at hsum
    exact (haS ((eq0 hsum.symm) ▸ hz)).elim
  · rw [hx, hy, ZModModule.add_self] at hsum
    exact Or.inr (Or.inr ⟨hx.trans hy.symm, eq0 hsum.symm⟩)
  · rw [hx, hz, hw, ZModModule.add_self] at hsum; exact (haS ((eq0 hsum).symm ▸ hy)).elim
  · rw [hx, hz] at hsum; exact Or.inl ⟨hx.trans hz.symm, add_left_cancel hsum⟩
  · rw [hx, hw, add_comm z a] at hsum
    exact Or.inr (Or.inl ⟨hx.trans hw.symm, add_left_cancel hsum⟩)
  · have ha_eq : a = z + w + y := by rw [← hsum, hx, add_assoc, ZModModule.add_self, add_zero]
    exact (ha_span (ha_eq ▸ hmem3 hz hw hy)).elim
  · rw [hy, hz, hw, ZModModule.add_self, add_comm x a] at hsum
    exact (haS ((eq0 hsum).symm ▸ hx)).elim
  · rw [hy, hz, add_comm x a] at hsum
    exact Or.inr (Or.inl ⟨add_left_cancel hsum, hy.trans hz.symm⟩)
  · rw [hy, hw] at hsum; exact Or.inl ⟨add_right_cancel hsum, hy.trans hw.symm⟩
  · have ha_eq : a = z + w + x := by
      rw [← hsum, hy, add_comm (x + a) x, ← add_assoc, ZModModule.add_self, zero_add]
    exact (ha_span (ha_eq ▸ hmem3 hz hw hx)).elim
  · rw [hz, hw, ZModModule.add_self] at hsum; exact Or.inr (Or.inr ⟨eq0 hsum, hz.trans hw.symm⟩)
  · have ha_eq : a = x + y + w := by rw [hsum, hz, add_assoc, ZModModule.add_self, add_zero]
    exact (ha_span (ha_eq ▸ hmem3 hx hy hw)).elim
  · have ha_eq : a = x + y + z := by
      rw [hsum, hw, add_comm (z + a) z, ← add_assoc, ZModModule.add_self, zero_add]
    exact (ha_span (ha_eq ▸ hmem3 hx hy hz)).elim
  · exact isSidonSet_iff.mp hS.1 hx hy hz hw hsum

/-- For a positive integer `t`, a subset `T` of an additive commutative group `A` is a
*$t$-thin Sidon set* if `(T ∩ (T + a)).ncard ≤ t` for every nonzero shift `a ≠ 0` in `A`. -/
def IsThinSidonSet (t : ℕ) (T : Set A) : Prop :=
  0 < t ∧ ∀ a : A, a ≠ 0 → (T ∩ ((· + a) '' T)).ncard ≤ t

/-- Definitional unfolding of `IsThinSidonSet`. -/
theorem isThinSidonSet_def (t : ℕ) (T : Set A) :
    IsThinSidonSet t T = (0 < t ∧ ∀ a : A, a ≠ 0 → (T ∩ ((· + a) '' T)).ncard ≤ t) := by rfl

/-- Logical characterization of `IsThinSidonSet`. -/
@[grind =]
theorem isThinSidonSet_iff {t : ℕ} {T : Set A} :
    IsThinSidonSet t T ↔ 0 < t ∧ ∀ a : A, a ≠ 0 → (T ∩ ((· + a) '' T)).ncard ≤ t := Iff.rfl

/-- Finite-set characterization of `IsThinSidonSet` via `#(T.filter fun x ↦ x - a ∈ T) ≤ t`. -/
theorem isThinSidonSet_coe_iff_card_filter {t : ℕ} {T : Finset A} [DecidableEq A] :
    IsThinSidonSet t (T : Set A) ↔
      0 < t ∧ ∀ a : A, a ≠ 0 → #(T.filter fun x ↦ x - a ∈ T) ≤ t := by
  refine and_congr_right fun _ ↦ forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
  have heq : ((T : Set A) ∩ ((· + a) '' (T : Set A))) =
      ((T.filter fun x ↦ x - a ∈ T : Finset A) : Set A) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun ⟨hxT, y, hyT, h⟩ ↦ ⟨hxT, by simpa [← h] using hyT⟩,
      fun ⟨hxT, hxsub⟩ ↦ ⟨hxT, x - a, hxsub, sub_add_cancel x a⟩⟩
  rw [heq, Set.ncard_coe_finset]

/-- Finite-set characterization of `IsThinSidonSet` via `#(T ∩ T.map (· + a)) ≤ t`. -/
theorem isThinSidonSet_coe_iff_card_inter_map {t : ℕ} {T : Finset A} [DecidableEq A] :
    IsThinSidonSet t (T : Set A) ↔
      0 < t ∧ ∀ a : A, a ≠ 0 → #(T ∩ T.map ⟨(· + a), add_left_injective a⟩) ≤ t := by
  refine and_congr_right fun _ ↦ forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
  have heq : ((T : Set A) ∩ ((· + a) '' (T : Set A))) =
      (((T ∩ T.map ⟨(· + a), add_left_injective a⟩ : Finset A) : Set A)) := by
    ext x; simp [Set.mem_inter_iff]
  rw [heq, Set.ncard_coe_finset]

/-- Counterexample witnessing why `a ≠ 0` is required in `IsThinSidonSet`:
`{(0, 0), (1, 0), (0, 1)}` in `ZMod 2 × ZMod 2` and `{0, 1}` in `ZMod 3` fail at `a = 0`. -/
theorem exists_isSidonSet_not_unrestricted_two_thin :
    (∃ S : Finset (ZMod 2 × ZMod 2), IsSidonSet (S : Set (ZMod 2 × ZMod 2)) ∧
      ¬ ∀ a : ZMod 2 × ZMod 2, ((S : Set (ZMod 2 × ZMod 2)) ∩
        ((· + a) '' (S : Set (ZMod 2 × ZMod 2)))).ncard ≤ 2) ∧
    (∃ S : Finset (ZMod 3), Odd (Fintype.card (ZMod 3)) ∧ IsSidonSet (S : Set (ZMod 3)) ∧
      ¬ ∀ a : ZMod 3, ((S : Set (ZMod 3)) ∩ ((· + a) '' (S : Set (ZMod 3)))).ncard ≤ 1) := by
  refine ⟨⟨{(0, 0), (1, 0), (0, 1)}, by decide, fun hall ↦ ?_⟩,
    ⟨{0, 1}, by rw [ZMod.card]; decide, by decide, fun hall ↦ ?_⟩⟩
  · have h0 := hall 0
    have himg : ((· + (0 : ZMod 2 × ZMod 2)) ''
        (({(0, 0), (1, 0), (0, 1)} : Finset (ZMod 2 × ZMod 2)) : Set (ZMod 2 × ZMod 2))) =
        (({(0, 0), (1, 0), (0, 1)} : Finset (ZMod 2 × ZMod 2)) : Set (ZMod 2 × ZMod 2)) := by
      ext x; simp
    rw [himg, Set.inter_self, Set.ncard_coe_finset] at h0; revert h0; decide
  · have h0 := hall 0
    have himg : ((· + (0 : ZMod 3)) '' (({0, 1} : Finset (ZMod 3)) : Set (ZMod 3))) =
        (({0, 1} : Finset (ZMod 3)) : Set (ZMod 3)) := by ext x; simp
    rw [himg, Set.inter_self, Set.ncard_coe_finset] at h0; revert h0; decide

/-- For a finite $t$-thin Sidon set `T` in `A` and any `a ≠ 0`, `x - y = a` has at most `t`
solutions `(x, y) ∈ T × T`. -/
theorem card_sub_eq_le_of_isThinSidonSet [DecidableEq A] {t : ℕ} {T : Finset A}
    (hT : IsThinSidonSet t (T : Set A)) {a : A} (ha : a ≠ 0) :
    #((T ×ˢ T).filter fun p ↦ p.1 - p.2 = a) ≤ t := by
  have hbij : #((T ×ˢ T).filter fun p ↦ p.1 - p.2 = a) = #(T.filter fun x ↦ x - a ∈ T) := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      have hxa : x - a = y := by rw [sub_eq_iff_eq_add, add_comm]; exact sub_eq_iff_eq_add.mp hp.2
      exact ⟨hp.1.1, hxa ▸ hp.1.2⟩
    · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hfst
      simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      dsimp at hfst; subst hfst
      exact Prod.ext rfl
        (add_left_cancel ((sub_eq_iff_eq_add.mp hp₁.2).symm.trans (sub_eq_iff_eq_add.mp hp₂.2)))
    · intro x hx
      simp only [Finset.mem_filter] at hx
      exact ⟨(x, x - a), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx.1, hx.2⟩, sub_sub_cancel x a⟩, rfl⟩
  exact hbij ▸ (isThinSidonSet_coe_iff_card_filter.mp hT).2 a ha

/-- Double-counting bound `#T * (#T - 1) ≤ t * (Fintype.card A - 1)` for a $t$-thin Sidon set. -/
theorem card_mul_pred_le_of_isThinSidonSet [Fintype A] {t : ℕ} {T : Finset A}
    (hT : IsThinSidonSet t (T : Set A)) :
    #T * (#T - 1) ≤ t * (Fintype.card A - 1) := by
  classical
  let Sdiff : Finset A := Finset.univ.erase 0
  have hoff : #T.offDiag = #T * (#T - 1) := by
    rw [Finset.offDiag_card]; cases #T <;> simp [Nat.mul_succ]
  have hpart : #T.offDiag = ∑ a ∈ Sdiff, #((T ×ˢ T).filter fun p ↦ p.1 - p.2 = a) := by
    have hmap : T.offDiag = Sdiff.biUnion (fun a ↦ (T ×ˢ T).filter fun p ↦ p.1 - p.2 = a) := by
      ext ⟨x, y⟩
      simp only [Sdiff, Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
        and_true, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨hx, hy, hxy⟩ ↦ ⟨x - y, sub_ne_zero.mpr hxy, ⟨hx, hy⟩, rfl⟩,
        fun ⟨a, ha, ⟨hx, hy⟩, h⟩ ↦ ⟨hx, hy, sub_ne_zero.mp (h ▸ ha)⟩⟩
    rw [hmap, Finset.card_biUnion]
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun p hpa hpb ↦
      hab ((Finset.mem_filter.mp hpa).2.symm.trans (Finset.mem_filter.mp hpb).2)
  rw [← hoff, hpart]
  calc
    ∑ a ∈ Sdiff, #((T ×ˢ T).filter fun p ↦ p.1 - p.2 = a) ≤ ∑ _a ∈ Sdiff, t :=
      Finset.sum_le_sum fun a ha ↦ card_sub_eq_le_of_isThinSidonSet hT (Finset.mem_erase.mp ha).1
    _ = t * (Fintype.card A - 1) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : A)), Finset.card_univ]

/-- Strict real cardinality bound `(#T : ℝ) < √(t * |A|) + 1 / 2` for a $t$-thin Sidon set. -/
theorem card_lt_sqrt_add_half_of_isThinSidonSet [Fintype A] {t : ℕ} {T : Finset A}
    (hT : IsThinSidonSet t (T : Set A)) :
    (#T : ℝ) < Real.sqrt ((t : ℝ) * (Fintype.card A : ℝ)) + 1 / 2 := by
  have hnat := card_mul_pred_le_of_isThinSidonSet hT
  have hcard_pos : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨0⟩
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hT.1
  rcases eq_or_ne #T 0 with hT0 | hTpos
  · rw [hT0, Nat.cast_zero]; linarith [Real.sqrt_nonneg ((t : ℝ) * (Fintype.card A : ℝ))]
  · have hT1 : 1 ≤ #T := Nat.one_le_iff_ne_zero.mpr hTpos
    have hreal : (#T : ℝ) * ((#T : ℝ) - 1) ≤ (t : ℝ) * ((Fintype.card A : ℝ) - 1) := by
      simpa [Nat.cast_mul, Nat.cast_sub hT1, Nat.cast_sub hcard_pos] using
        (Nat.cast_le.mpr hnat : ((#T * (#T - 1) : ℕ) : ℝ) ≤ ((t * (Fintype.card A - 1) : ℕ) : ℝ))
    have hlt_sq : ((#T : ℝ) - 1 / 2) ^ 2 < (t : ℝ) * (Fintype.card A : ℝ) := by nlinarith
    by_cases hnonneg : 0 ≤ (#T : ℝ) - 1 / 2
    · have := Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
      rw [Real.sqrt_sq hnonneg] at this; linarith
    · linarith [Real.sqrt_nonneg ((t : ℝ) * (Fintype.card A : ℝ))]

/-- Non-strict real cardinality bound `(#T : ℝ) ≤ √(t * |A|) + 1 / 2` for a $t$-thin Sidon set. -/
theorem card_le_sqrt_add_half_of_isThinSidonSet [Fintype A] {t : ℕ} {T : Finset A}
    (hT : IsThinSidonSet t (T : Set A)) :
    (#T : ℝ) ≤ Real.sqrt ((t : ℝ) * (Fintype.card A : ℝ)) + 1 / 2 :=
  (card_lt_sqrt_add_half_of_isThinSidonSet hT).le

/-- `Set.ncard` version of `card_le_sqrt_add_half_of_isThinSidonSet`. -/
theorem ncard_le_sqrt_add_half_of_isThinSidonSet [Fintype A] {t : ℕ} {T : Set A}
    (hT : IsThinSidonSet t T) :
    (T.ncard : ℝ) ≤ Real.sqrt ((t : ℝ) * (Fintype.card A : ℝ)) + 1 / 2 := by
  let F := T.toFinite.toFinset
  have hcoe : (F : Set A) = T := T.toFinite.coe_toFinset
  rw [Set.ncard_eq_toFinset_card T T.toFinite]
  exact card_le_sqrt_add_half_of_isThinSidonSet (hcoe.symm ▸ hT)

/-- Every Sidon set in an additive commutative group is a $2$-thin Sidon set. For any `a ≠ 0`,
if `x` and `y` are distinct elements of `S ∩ (S + a)`, then `y = x - a`, so the intersection has
cardinality at most `2` even without assuming `A` is finite. -/
theorem IsSidonSet.isThinSidonSet_two {S : Set A} (hS : IsSidonSet S) : IsThinSidonSet 2 S := by
  refine ⟨by decide, fun a ha ↦ ?_⟩
  by_cases hne : (S ∩ ((· + a) '' S)).Nonempty
  · rcases hne with ⟨x, hxS, x', hx'S, hx_eq⟩
    dsimp only at hx_eq
    have hsub : S ∩ ((· + a) '' S) ⊆ {x, x'} := by
      rintro y ⟨hyS, y', hy'S, hy_eq⟩
      dsimp only at hy_eq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases hyx : y = x
      · exact Or.inl hyx
      · have hsum : x + y' = y + x' := by
          have h1 : x - x' = a := by rw [← hx_eq, add_sub_cancel_left]
          have h2 : y - y' = a := by rw [← hy_eq, add_sub_cancel_left]
          exact sub_eq_sub_iff_add_eq_add.mp (h1.trans h2.symm)
        rcases isSidonSet_iff.mp hS hxS hy'S hyS hx'S hsum with
          ⟨rfl, _⟩ | ⟨hxx', _⟩ | ⟨_, hyx'⟩
        · exact (hyx rfl).elim
        · exact (ha (add_left_cancel (by rw [hx_eq, hxx', add_zero]))).elim
        · exact Or.inr hyx'
    exact (Set.ncard_le_ncard hsub (by simp)).trans ((Set.ncard_insert_le x {x'}).trans (by simp))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; omega

/-- Immediate upper bound `(#S : ℝ) < √(2 * |A|) + 1 / 2` for any Sidon subset `S` of a finite
abelian group `A`. -/
theorem card_lt_sqrt_two_mul_add_half_of_isSidonSet [Fintype A] {S : Finset A}
    (hS : IsSidonSet (S : Set A)) :
    (#S : ℝ) < Real.sqrt (2 * (Fintype.card A : ℝ)) + 1 / 2 := by
  simpa using card_lt_sqrt_add_half_of_isThinSidonSet hS.isThinSidonSet_two

private lemma eq_zero_of_add_self_eq_zero_of_odd_card [Fintype A]
    (hodd : Odd (Fintype.card A)) {u : A} (hu : u + u = 0) : u = 0 := by
  rcases hodd with ⟨k, hk⟩
  have hcard : Fintype.card A • u = 0 := card_nsmul_eq_zero
  rw [hk, add_nsmul, one_nsmul, mul_nsmul, two_nsmul, hu, nsmul_zero, zero_add] at hcard
  exact hcard

/-- In a finite abelian group `A` of odd order, `S ⊆ A` is a Sidon set if and only if `S` is a
$1$-thin Sidon set. -/
theorem isSidonSet_iff_isThinSidonSet_one_of_odd_card [Fintype A]
    (hodd : Odd (Fintype.card A)) {S : Set A} :
    IsSidonSet S ↔ IsThinSidonSet 1 S := by
  refine ⟨fun hS ↦ ⟨by decide, fun a ha ↦ ?_⟩, fun hT ↦ ?_⟩
  · by_cases hne : (S ∩ ((· + a) '' S)).Nonempty
    · rcases hne with ⟨x, hxS, x', hx'S, hx_eq⟩
      dsimp only at hx_eq
      have hsub : S ∩ ((· + a) '' S) ⊆ {x} := by
        rintro y ⟨hyS, y', hy'S, hy_eq⟩
        dsimp only at hy_eq
        rw [Set.mem_singleton_iff]
        by_contra hyx
        have hsum : x + y' = y + x' := by
          have h1 : x - x' = a := by rw [← hx_eq, add_sub_cancel_left]
          have h2 : y - y' = a := by rw [← hy_eq, add_sub_cancel_left]
          exact sub_eq_sub_iff_add_eq_add.mp (h1.trans h2.symm)
        rcases isSidonSet_iff.mp hS hxS hy'S hyS hx'S hsum with
          ⟨rfl, _⟩ | ⟨hxx', _⟩ | ⟨hxy', hyx'⟩
        · exact hyx rfl
        · exact ha (add_left_cancel (by rw [hx_eq, hxx', add_zero]))
        · apply ha
          refine eq_zero_of_add_self_eq_zero_of_odd_card hodd (add_left_cancel (a := x + y) ?_)
          calc
            (x + y) + (a + a) = (x + a) + (y + a) := by abel
            _ = (y' + a) + (x' + a) := by rw [hxy', hyx']
            _ = (x + y) + 0 := by rw [hy_eq, hx_eq, add_comm y x, add_zero]
      exact (Set.ncard_le_ncard hsub (by simp)).trans (by simp)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; omega
  · rw [isSidonSet_iff]
    intro x hx y hy z hz w hw hsum
    by_cases hxz : x = z
    · subst hxz; exact Or.inl ⟨rfl, add_left_cancel hsum⟩
    · have ha : x - z ≠ 0 := sub_ne_zero.mpr hxz
      have hx_mem : x ∈ S ∩ ((· + (x - z)) '' S) := ⟨hx, z, hz, add_sub_cancel z x⟩
      have hw_mem : w ∈ S ∩ ((· + (x - z)) '' S) := ⟨hw, y, hy, by
        calc
          y + (x - z) = (x + y) - z := by abel
          _ = (z + w) - z := by rw [hsum]
          _ = w := add_sub_cancel_left z w⟩
      have hle1 : (S ∩ ((· + (x - z)) '' S)).ncard ≤ 1 := hT.2 (x - z) ha
      have hxw : x = w := by
        by_contra hne
        have hpair : ({x, w} : Set A) ⊆ S ∩ ((· + (x - z)) '' S) := fun u hu ↦ by
          rcases Set.mem_insert_iff.mp hu with rfl | hu'
          · exact hx_mem
          · exact (Set.mem_singleton_iff.mp hu') ▸ hw_mem
        have h2 : 2 ≤ (S ∩ ((· + (x - z)) '' S)).ncard :=
          Set.ncard_pair hne ▸ Set.ncard_le_ncard hpair
        omega
      subst hxw
      exact Or.inr (Or.inl ⟨rfl, add_left_cancel (hsum.trans (add_comm z x))⟩)

/-- Strengthened immediate upper bound `(#S : ℝ) < √|A| + 1 / 2` for a Sidon subset `S` of a
finite abelian group `A` of odd order. -/
theorem card_lt_sqrt_add_half_of_isSidonSet_of_odd_card [Fintype A]
    (hodd : Odd (Fintype.card A)) {S : Finset A} (hS : IsSidonSet (S : Set A)) :
    (#S : ℝ) < Real.sqrt (Fintype.card A) + 1 / 2 := by
  simpa using card_lt_sqrt_add_half_of_isThinSidonSet
    ((isSidonSet_iff_isThinSidonSet_one_of_odd_card hodd).mp hS)

/-- In an abelian group of exponent `2` (`∀ x : A, x + x = 0`), a finite subset `S ⊆ A` is a Sidon
set if and only if `S` is a $2$-thin Sidon set. -/
theorem isSidonSet_iff_isThinSidonSet_two_of_finite (h2 : ∀ x : A, x + x = 0)
    {S : Set A} (hfin : S.Finite) :
    IsSidonSet S ↔ IsThinSidonSet 2 S := by
  have eq0 : ∀ {u v : A}, u + v = 0 → u = v := fun {u v} huv ↦ by
    calc
      u = u + (v + v) := by rw [h2 v, add_zero]
      _ = (u + v) + v := (add_assoc u v v).symm
      _ = v := by rw [huv, zero_add]
  refine ⟨IsSidonSet.isThinSidonSet_two, fun hT ↦ ?_⟩
  rw [isSidonSet_iff]
  intro x hx y hy z hz w hw hsum
  by_cases hxy : x = y
  · subst hxy; rw [h2 x] at hsum; exact Or.inr (Or.inr ⟨rfl, eq0 hsum.symm⟩)
  · set a : A := x + y
    have ha : a ≠ 0 := fun ha0 ↦ hxy (eq0 ha0)
    let I : Set A := S ∩ ((· + a) '' S)
    have hIfin : I.Finite := hfin.subset Set.inter_subset_left
    have hxI : x ∈ I := ⟨hx, y, hy, by
      calc y + (x + y) = x + (y + y) := by abel
        _ = x := by rw [h2 y, add_zero]⟩
    have hyI : y ∈ I := ⟨hy, x, hx, by
      change x + (x + y) = y
      rw [← add_assoc, h2 x, zero_add]⟩
    have hzI : z ∈ I := ⟨hz, w, hw, by
      calc w + a = w + (z + w) := by rw [← hsum]
        _ = z + (w + w) := by abel
        _ = z := by rw [h2 w, add_zero]⟩
    have hxy_sub : ({x, y} : Set A) ⊆ I := fun u hu ↦ by
      rcases Set.mem_insert_iff.mp hu with rfl | hu'
      · exact hxI
      · exact (Set.mem_singleton_iff.mp hu') ▸ hyI
    have hI_eq : ({x, y} : Set A) = I :=
      Set.eq_of_subset_of_ncard_le hxy_sub (by rw [Set.ncard_pair hxy]; exact hT.2 a ha) hIfin
    rcases Set.mem_insert_iff.mp (hI_eq.symm ▸ hzI) with rfl | hzy
    · exact Or.inl ⟨rfl, add_left_cancel hsum⟩
    · rw [Set.mem_singleton_iff] at hzy; subst hzy
      exact Or.inr (Or.inl ⟨add_right_cancel (hsum.trans (add_comm z w)), rfl⟩)

/-- In a finite elementary abelian $2$-group (`[Finite A]` with `∀ x : A, x + x = 0`), a subset
`S ⊆ A` is a Sidon set if and only if `S` is a $2$-thin Sidon set. -/
theorem isSidonSet_iff_isThinSidonSet_two_of_add_self_eq_zero [Finite A]
    (h2 : ∀ x : A, x + x = 0) {S : Set A} :
    IsSidonSet S ↔ IsThinSidonSet 2 S :=
  isSidonSet_iff_isThinSidonSet_two_of_finite h2 S.toFinite

/-- Specialization of `isSidonSet_iff_isThinSidonSet_two_of_add_self_eq_zero` to a finite
$\mathbb{F}_2$-vector space `[Module (ZMod 2) A]`. -/
theorem isSidonSet_iff_isThinSidonSet_two [Finite A] [Module (ZMod 2) A] {S : Set A} :
    IsSidonSet S ↔ IsThinSidonSet 2 S :=
  isSidonSet_iff_isThinSidonSet_two_of_add_self_eq_zero ZModModule.add_self

end SidonSets

/-! ### Section 1 & Section 4: Vectorial Boolean functions, APN functions, and nonlinearity -/

section BooleanFunctions

private lemma zmod2_cases : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide

private lemma eq_of_add_eq_zero_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x y : V} (h : x + y = 0) : x = y := by
  calc
    x = x + (y + y) := by rw [ZModModule.add_self, add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

/-- A map `f : V → V'` between additive commutative groups is *Boolean affine* if
`f (x + y + z) = f x + f y + f z` for all `x, y, z : V`. -/
def IsBooleanAffine {V V' : Type*} [AddCommGroup V] [AddCommGroup V'] (f : V → V') : Prop :=
  ∀ x y z : V, f (x + y + z) = f x + f y + f z

/-- Definitional unfolding of `IsBooleanAffine`. -/
theorem isBooleanAffine_def {V V' : Type*} [AddCommGroup V] [AddCommGroup V'] (f : V → V') :
    IsBooleanAffine f = (∀ x y z : V, f (x + y + z) = f x + f y + f z) := by rfl

/-- Logical characterization of `IsBooleanAffine`. -/
@[grind =]
theorem isBooleanAffine_iff {V V' : Type*} [AddCommGroup V] [AddCommGroup V'] {f : V → V'} :
    IsBooleanAffine f ↔ ∀ x y z : V, f (x + y + z) = f x + f y + f z := Iff.rfl

/-- The set `Aff(V, V')` of Boolean affine maps `V → V'`. -/
def booleanAffineSet (V V' : Type*) [AddCommGroup V] [AddCommGroup V'] : Set (V → V') :=
  {f | IsBooleanAffine f}

/-- Definitional unfolding of `booleanAffineSet`. -/
theorem booleanAffineSet_def (V V' : Type*) [AddCommGroup V] [AddCommGroup V'] :
    booleanAffineSet V V' = {f : V → V' | IsBooleanAffine f} := by rfl

/-- Membership in `booleanAffineSet V V'` unfolds to `IsBooleanAffine`. -/
@[simp, grind =]
theorem mem_booleanAffineSet {V V' : Type*} [AddCommGroup V] [AddCommGroup V'] {f : V → V'} :
    f ∈ booleanAffineSet V V' ↔ IsBooleanAffine f := Iff.rfl

/-- The zero map is Boolean affine. -/
@[simp]
theorem isBooleanAffine_zero {V V' : Type*} [AddCommGroup V] [AddCommGroup V'] :
    IsBooleanAffine (0 : V → V') := fun _ _ _ ↦ by simp

/-- Every constant map into an $\mathbb{F}_2$-vector space is Boolean affine. -/
@[simp]
theorem isBooleanAffine_const {V V' : Type*} [AddCommGroup V] [AddCommGroup V']
    [Module (ZMod 2) V'] (c : V') : IsBooleanAffine (fun _ : V ↦ c) :=
  fun _ _ _ ↦ by rw [ZModModule.add_self, zero_add]

/-- Every $\mathbb{F}_2$-linear map is Boolean affine. -/
theorem isBooleanAffine_of_linearMap {V V' : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup V'] [Module (ZMod 2) V'] (L : V →ₗ[ZMod 2] V') :
    IsBooleanAffine L := fun x y z ↦ by rw [map_add, map_add]

/-- Pointwise sums of Boolean affine maps are Boolean affine. -/
theorem IsBooleanAffine.add {V V' : Type*} [AddCommGroup V] [AddCommGroup V']
    {f g : V → V'} (hf : IsBooleanAffine f) (hg : IsBooleanAffine g) : IsBooleanAffine (f + g) := by
  intro x y z; simp only [Pi.add_apply, hf x y z, hg x y z]; abel

/-- Compositions of Boolean affine maps are Boolean affine. -/
theorem IsBooleanAffine.comp {V V' V'' : Type*} [AddCommGroup V] [AddCommGroup V']
    [AddCommGroup V''] {g : V' → V''} {f : V → V'}
    (hg : IsBooleanAffine g) (hf : IsBooleanAffine f) : IsBooleanAffine (g ∘ f) :=
  fun x y z ↦ by simp only [Function.comp_apply, hf x y z, hg (f x) (f y) (f z)]

/-- Over $\mathbb{F}_2$-vector spaces, `f : V → V'` is Boolean affine iff `f x = L x + c` for a
linear map `L : V →ₗ[ZMod 2] V'` and a constant `c : V'`. -/
theorem isBooleanAffine_iff_exists_linearMap_add_const
    {V V' : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup V'] [Module (ZMod 2) V']
    {f : V → V'} :
    IsBooleanAffine f ↔ ∃ (L : V →ₗ[ZMod 2] V') (c : V'), ∀ x, f x = L x + c := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · refine ⟨{
      toFun := fun x ↦ f x + f 0
      map_add' := fun x y ↦ by
        have hxyz := hf x y 0; rw [add_zero] at hxyz
        calc f (x + y) + f 0 = (f x + f y + f 0) + f 0 := by rw [hxyz]
          _ = f x + f y + (f 0 + f 0) := by rw [add_assoc (f x + f y), ZModModule.add_self]
          _ = (f x + f 0) + (f y + f 0) := by abel
      map_smul' := fun r x ↦ by rcases zmod2_cases r with rfl | rfl <;> simp [ZModModule.add_self]
    }, f 0, fun x ↦ by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [add_assoc,
      ZModModule.add_self, add_zero]⟩
  · rintro ⟨L, c, hLc⟩ x y z; simp only [hLc, map_add]
    calc L x + L y + L z + c = L x + L y + L z + c + (c + c) := by
          rw [ZModModule.add_self, add_zero]
      _ = L x + c + (L y + c) + (L z + c) := by abel

/-- First-order difference identity for a Boolean affine map `α : V → V'`. -/
theorem IsBooleanAffine.add_apply_add_eq
    {V V' : Type*} [AddCommGroup V] [AddCommGroup V'] [Module (ZMod 2) V']
    {α : V → V'} (hα : IsBooleanAffine α) (x a : V) : α x + α (x + a) = α 0 + α a := by
  have hxa0 : α (x + a) = α x + α a + α 0 := by simpa [add_zero] using hα x a 0
  calc α x + α (x + a) = (α x + α x) + (α 0 + α a) := by rw [hxa0]; abel
    _ = α 0 + α a := by rw [ZModModule.add_self, zero_add]

/-- The *component nonlinearity* $\mathrm{NL}_1(f)$ of a map `f : V → V'`. -/
noncomputable def componentNonlinearity {V V' : Type*} [AddCommGroup V] [Fintype V]
    [AddCommGroup V'] [Module (ZMod 2) V'] (f : V → V') : ℕ :=
  sInf {d | ∃ ω : Module.Dual (ZMod 2) V', ω ≠ 0 ∧
    ∃ α ∈ booleanAffineSet V (ZMod 2), hammingDist (ω ∘ f) α = d}

/-- Definitional unfolding of `componentNonlinearity`. -/
theorem componentNonlinearity_def {V V' : Type*} [AddCommGroup V] [Fintype V]
    [AddCommGroup V'] [Module (ZMod 2) V'] (f : V → V') :
    componentNonlinearity f =
      sInf {d | ∃ ω : Module.Dual (ZMod 2) V', ω ≠ 0 ∧
        ∃ α ∈ booleanAffineSet V (ZMod 2), hammingDist (ω ∘ f) α = d} := by rfl

/-- The *vectorial nonlinearity* $\mathrm{NL}_{\mathbf{v}}(f)$ of a map `f : V → V'`. -/
noncomputable def vectorialNonlinearity {V V' : Type*} [AddCommGroup V] [Fintype V]
    [AddCommGroup V'] [DecidableEq V'] (f : V → V') : ℕ :=
  sInf {d | ∃ α ∈ booleanAffineSet V V', hammingDist f α = d}

/-- Definitional unfolding of `vectorialNonlinearity`. -/
theorem vectorialNonlinearity_def {V V' : Type*} [AddCommGroup V] [Fintype V]
    [AddCommGroup V'] [DecidableEq V'] (f : V → V') :
    vectorialNonlinearity f = sInf {d | ∃ α ∈ booleanAffineSet V V', hammingDist f α = d} := by rfl

/-- `vectorialNonlinearity f` is bounded above by `hammingDist f α` for `α` Boolean affine. -/
theorem vectorialNonlinearity_le_hammingDist {V V' : Type*} [AddCommGroup V] [Fintype V]
    [AddCommGroup V'] [DecidableEq V'] (f : V → V') {α : V → V'} (hα : IsBooleanAffine α) :
    vectorialNonlinearity f ≤ hammingDist f α := Nat.sInf_le ⟨α, hα, rfl⟩

/-- Attainment of vectorial nonlinearity: `∃ α ∈ booleanAffineSet V V'`,
`hammingDist f α = vectorialNonlinearity f`. -/
theorem exists_mem_booleanAffineSet_hammingDist_eq_vectorialNonlinearity
    {V V' : Type*} [AddCommGroup V] [Fintype V] [AddCommGroup V'] [DecidableEq V']
    (f : V → V') :
    ∃ α ∈ booleanAffineSet V V', hammingDist f α = vectorialNonlinearity f :=
  Nat.sInf_mem (⟨hammingDist f 0, 0, isBooleanAffine_zero, rfl⟩ :
    ({d | ∃ α ∈ booleanAffineSet V V', hammingDist f α = d} : Set ℕ).Nonempty)

/-- The vectorial nonlinearity of `f` vanishes if and only if `f` is Boolean affine. -/
@[simp]
theorem vectorialNonlinearity_eq_zero_iff {V V' : Type*} [AddCommGroup V] [Fintype V]
    [AddCommGroup V'] [DecidableEq V'] {f : V → V'} :
    vectorialNonlinearity f = 0 ↔ IsBooleanAffine f := by
  refine ⟨fun h0 ↦ ?_, fun hf ↦ ?_⟩
  · rcases exists_mem_booleanAffineSet_hammingDist_eq_vectorialNonlinearity f with ⟨α, hα, hdist⟩
    rw [h0, hammingDist_eq_zero] at hdist; exact hdist ▸ hα
  · exact Nat.eq_zero_of_le_zero ((vectorialNonlinearity_le_hammingDist f hf).trans
      (by rw [hammingDist_self]))

private lemma exists_dual_ne_zero {V' : Type*} [AddCommGroup V'] [Module (ZMod 2) V']
    [Nontrivial V'] : ∃ ω : Module.Dual (ZMod 2) V', ω ≠ 0 := by
  let b := Module.Basis.ofVectorSpace (ZMod 2) V'
  obtain ⟨v, hv⟩ := exists_ne (0 : V')
  have hrepr : b.repr v ≠ 0 := fun h0 ↦ hv (b.repr.injective (h0.trans (map_zero b.repr).symm))
  have hex : ∃ i, b.repr v i ≠ 0 := by
    by_contra hall; push Not at hall; exact hrepr (Finsupp.ext hall)
  rcases hex with ⟨i, hi⟩
  exact ⟨b.coord i, fun hcoord ↦ hi (DFunLike.congr_fun hcoord v)⟩

/-- Attainment of component nonlinearity when `V'` is nontrivial. -/
theorem exists_ne_zero_componentNonlinearity {V V' : Type*} [AddCommGroup V] [Fintype V]
    [AddCommGroup V'] [Module (ZMod 2) V'] [Nontrivial V'] (f : V → V') :
    ∃ ω : Module.Dual (ZMod 2) V', ω ≠ 0 ∧
      ∃ α ∈ booleanAffineSet V (ZMod 2), hammingDist (ω ∘ f) α = componentNonlinearity f := by
  rcases exists_dual_ne_zero (V' := V') with ⟨ω, hω⟩
  exact Nat.sInf_mem (⟨hammingDist (ω ∘ f) 0, ω, hω, 0, isBooleanAffine_zero, rfl⟩ :
    ({d | ∃ ω' : Module.Dual (ZMod 2) V', ω' ≠ 0 ∧
      ∃ α ∈ booleanAffineSet V (ZMod 2), hammingDist (ω' ∘ f) α = d} : Set ℕ).Nonempty)

/-- `componentNonlinearity f` is bounded above by `hammingDist (ω ∘ f) α` for `ω ≠ 0`. -/
theorem componentNonlinearity_le_hammingDist {V V' : Type*} [AddCommGroup V] [Fintype V]
    [AddCommGroup V'] [Module (ZMod 2) V'] (f : V → V')
    {ω : Module.Dual (ZMod 2) V'} (hω : ω ≠ 0) {α : V → ZMod 2} (hα : IsBooleanAffine α) :
    componentNonlinearity f ≤ hammingDist (ω ∘ f) α := Nat.sInf_le ⟨ω, hω, α, hα, rfl⟩

/-- The component nonlinearity is bounded above by the vectorial nonlinearity:
`componentNonlinearity f ≤ vectorialNonlinearity f`. -/
theorem componentNonlinearity_le_vectorialNonlinearity
    {V V' : Type*} [AddCommGroup V] [Fintype V]
    [AddCommGroup V'] [Module (ZMod 2) V'] [DecidableEq V'] [Nontrivial V'] (f : V → V') :
    componentNonlinearity f ≤ vectorialNonlinearity f := by
  rcases exists_mem_booleanAffineSet_hammingDist_eq_vectorialNonlinearity f with ⟨α, hα, hdist⟩
  rcases exists_dual_ne_zero (V' := V') with ⟨ω, hω⟩
  calc componentNonlinearity f ≤ hammingDist (ω ∘ f) (ω ∘ α) :=
      componentNonlinearity_le_hammingDist f hω ((isBooleanAffine_of_linearMap ω).comp hα)
    _ ≤ hammingDist f α := hammingDist_comp_le_hammingDist fun _ ↦ ω
    _ = vectorialNonlinearity f := hdist

/-- At most `Function.differentialUniformity f` inputs `x` satisfy `f x + f (x + a) = b` for
`a ≠ 0` over an $\mathbb{F}_2$-vector space codomain `V'`. -/
theorem card_filter_add_eq_le_differentialUniformity {V V' : Type*} [AddCommGroup V] [Fintype V]
    [AddCommGroup V'] [Module (ZMod 2) V'] [DecidableEq V'] (f : V → V')
    {a : V} (ha : a ≠ 0) (b : V') :
    #(Finset.univ.filter fun x : V ↦ f x + f (x + a) = b) ≤ Function.differentialUniformity f := by
  have hfilt : (Finset.univ.filter fun x : V ↦ f x + f (x + a) = b) =
      Finset.univ.filter fun x : V ↦ Function.addDeriv f a x = b := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Function.addDeriv_eq_add ZModModule.add_self, add_comm]
  rw [hfilt, ← Function.diffTableCount_eq_card_filter]
  exact Function.le_differentialUniformity f ha b

/-- `Set.ncard` version of `card_filter_add_eq_le_differentialUniformity`. -/
theorem ncard_add_eq_le_differentialUniformity {V V' : Type*} [AddCommGroup V] [Finite V]
    [AddCommGroup V'] [Module (ZMod 2) V'] (f : V → V') {a : V} (ha : a ≠ 0) (b : V') :
    {x : V | f x + f (x + a) = b}.ncard ≤ Function.differentialUniformity f := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hcoe : ((Finset.univ.filter fun x : V ↦ f x + f (x + a) = b : Finset V) : Set V) =
      {x : V | f x + f (x + a) = b} := by ext x; simp
  exact hcoe ▸ (Set.ncard_coe_finset _).symm ▸ card_filter_add_eq_le_differentialUniformity f ha b

/-- Every Boolean affine map `f : V → V'` on a nontrivial finite space attains
`Function.differentialUniformity f = Fintype.card V`. -/
theorem differentialUniformity_of_isBooleanAffine {V V' : Type*}
    [AddCommGroup V] [Fintype V] [Nontrivial V]
    [AddCommGroup V'] [Module (ZMod 2) V']
    {f : V → V'} (hf : IsBooleanAffine f) :
    Function.differentialUniformity f = Fintype.card V := by
  classical
  apply le_antisymm
  · simpa [Nat.card_eq_fintype_card] using Function.differentialUniformity_le_card f
  · obtain ⟨a, ha⟩ := exists_ne (0 : V)
    have hall : (Finset.univ.filter fun x : V ↦ f x + f (x + a) = f 0 + f a) = Finset.univ := by
      ext x; simp [hf.add_apply_add_eq x a]
    calc Fintype.card V = #(Finset.univ.filter fun x : V ↦ f x + f (x + a) = f 0 + f a) := by
          rw [hall, Finset.card_univ]
      _ ≤ Function.differentialUniformity f :=
          card_filter_add_eq_le_differentialUniformity f ha (f 0 + f a)

/-- If `f : (Fin n → ZMod 2) → (Fin n → ZMod 2)` is APN, then `1 ≤ n`. -/
theorem one_le_of_isAPN {n : ℕ} {f : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    (hf : Function.IsAPN f) : 1 ≤ n := by
  have hnt : Nontrivial (Fin n → ZMod 2) := hf.1
  by_contra hn; obtain rfl : n = 0 := by omega
  exact not_subsingleton (Fin 0 → ZMod 2) inferInstance

private lemma differentialUniformity_conj_le {V W : Type*} [AddCommGroup V] [Finite V]
    [AddCommGroup W] (e : V ≃+ W) (f : V → V) :
    Function.differentialUniformity (fun w ↦ e (f (e.symm w))) ≤
      Function.differentialUniformity f := by
  refine Function.differentialUniformity_le fun a ha b ↦ ?_
  have ha' : e.symm a ≠ 0 := fun h0 ↦ ha (by simpa using congrArg e h0)
  have hcard : Function.diffTableCount (fun w ↦ e (f (e.symm w))) a b =
      Function.diffTableCount f (e.symm a) (e.symm b) := by
    refine Nat.card_congr
      { toFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by
          simp only [Function.addDeriv_apply] at hw ⊢
          simpa [map_add, map_sub] using congrArg e.symm hw⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨e x, by
          simp only [Function.addDeriv_apply] at hx ⊢
          simpa [map_add, map_sub] using congrArg e hx⟩
        left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w)
        right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x) }
  exact hcard ▸ Function.le_differentialUniformity f ha' (e.symm b)

/-- Conjugating a map `f : V → V` by an additive equivalence preserves
`Function.differentialUniformity`. -/
theorem differentialUniformity_conj_addEquiv {V W : Type*} [AddCommGroup V] [Finite V]
    [AddCommGroup W] [Finite W] (e : V ≃+ W) (f : V → V) :
    Function.differentialUniformity (fun w ↦ e (f (e.symm w))) =
      Function.differentialUniformity f := by
  apply le_antisymm (differentialUniformity_conj_le e f)
  have hinv : (fun x ↦ e.symm ((fun w ↦ e (f (e.symm w))) (e x))) = f := by ext x; simp
  simpa [hinv] using differentialUniformity_conj_le e.symm (fun w ↦ e (f (e.symm w)))

/-- Conjugating by an additive equivalence `e : V ≃+ W` preserves `Function.IsAPN`. -/
theorem isAPN_conj_addEquiv {V W : Type*} [AddCommGroup V] [Finite V]
    [AddCommGroup W] [Finite W] (e : V ≃+ W) (f : V → V) :
    Function.IsAPN (fun w ↦ e (f (e.symm w))) ↔ Function.IsAPN f := by
  rw [Function.isAPN_iff, Function.isDiffUniform_iff, Function.isAPN_iff,
    Function.isDiffUniform_iff, differentialUniformity_conj_addEquiv,
    Equiv.nontrivial_congr e.toEquiv.symm]

/-! ### Function graphs, Lindström's cube example, and Carlet's completeness criterion -/

/-- The graph `{(x, f x) | x : X}` of a function `f : X → Y` as a subset of `X × Y`. -/
def functionGraph {X Y : Type*} (f : X → Y) : Set (X × Y) := {p | p.2 = f p.1}

/-- Definitional unfolding of `functionGraph`. -/
theorem functionGraph_def {X Y : Type*} (f : X → Y) :
    functionGraph f = {p : X × Y | p.2 = f p.1} := by rfl

/-- Membership in `functionGraph f` unfolds to `p.2 = f p.1`. -/
@[simp, grind =]
theorem mem_functionGraph_iff {X Y : Type*} {f : X → Y} {p : X × Y} :
    p ∈ functionGraph f ↔ p.2 = f p.1 := Iff.rfl

/-- `functionGraph f` equals `Set.range fun x ↦ (x, f x)`. -/
theorem functionGraph_eq_range {X Y : Type*} (f : X → Y) :
    functionGraph f = Set.range fun x ↦ (x, f x) := by
  ext ⟨x, y⟩; simp only [mem_functionGraph_iff, Set.mem_range, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨x, rfl, h.symm⟩, by rintro ⟨z, rfl, rfl⟩; rfl⟩

/-- The cardinality `(functionGraph f).ncard` on a finite domain `X` equals `Fintype.card X`. -/
@[simp]
theorem ncard_functionGraph {X Y : Type*} [Fintype X] (f : X → Y) :
    (functionGraph f).ncard = Fintype.card X := by
  rw [functionGraph_eq_range, Set.ncard_range_of_injective (fun _ _ h ↦ (Prod.mk.inj h).1),
    Nat.card_eq_fintype_card]

/-- Over a nontrivial finite $\mathbb{F}_2$-vector space `V`, `f : V → V` is APN iff
`functionGraph f` is a Sidon set in `V × V`. -/
theorem isAPN_iff_isSidonSet_functionGraph {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] [Nontrivial V] (f : V → V) :
    Function.IsAPN f ↔ IsSidonSet (functionGraph f) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hcount : ∀ a b : V, Function.diffTableCount f a b =
      #(Finset.univ.filter fun x : V ↦ f x + f (x + a) = b) := fun a b ↦ by
    rw [Function.diffTableCount_eq_card_filter]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Function.addDeriv_eq_add ZModModule.add_self, add_comm]
  rw [Function.isAPN_iff_forall_diffTableCount_le_two ZModModule.add_self ZModModule.add_self,
    isSidonSet_iff_isThinSidonSet_two, isThinSidonSet_iff]
  simp_rw [hcount]
  refine ⟨fun hapn ↦ ⟨by decide, fun ⟨a, b⟩ hab ↦ ?_⟩, fun ⟨_, hthin⟩ a ha b ↦ ?_⟩
  · by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := fun hb0 ↦ hab (Prod.ext rfl hb0)
      have hemp : functionGraph f ∩ ((· + ((0 : V), b)) '' functionGraph f) = ∅ := by
        ext ⟨x, y⟩
        simp only [Set.mem_inter_iff, mem_functionGraph_iff, Set.mem_image,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro hxy ⟨⟨x', y'⟩, hx'y', hsum⟩
        dsimp only at hxy hx'y' hsum
        have hx'x : x' = x := by have h1 := congrArg Prod.fst hsum; simpa using h1
        subst hx'x
        have hy'b : y' + b = y := congrArg Prod.snd hsum
        rw [hxy, hx'y'] at hy'b
        exact hb (by simpa [← add_assoc, ZModModule.add_self] using congrArg (f x' + ·) hy'b)
      rw [hemp, Set.ncard_empty]; omega
    · have hcard : (functionGraph f ∩ ((· + (a, b)) '' functionGraph f)).ncard ≤
          #(Finset.univ.filter fun x : V ↦ f x + f (x + a) = b) := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard_of_injOn Prod.fst ?_ ?_
          (Finset.finite_toSet (Finset.univ.filter fun x : V ↦ f x + f (x + a) = b))
        · rintro ⟨x, y⟩ ⟨hxy, ⟨x', y'⟩, hx'y', hsum⟩
          dsimp only at hxy hx'y' hsum
          have hx'a : x' + a = x := congrArg Prod.fst hsum
          have hy'b : y' + b = y := congrArg Prod.snd hsum
          have hx'_eq : x' = x + a := by rw [← hx'a, add_assoc, ZModModule.add_self, add_zero]
          have hfx' : y' = f x' := hx'y'
          rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨Finset.mem_univ x, ?_⟩
          calc f x + f (x + a) = y + f x' := by rw [← hxy, hx'_eq]
            _ = (f x' + b) + f x' := by rw [← hy'b, hfx']
            _ = b := by rw [add_comm (f x') b, add_assoc, ZModModule.add_self, add_zero]
        · rintro ⟨x₁, y₁⟩ ⟨h₁, _⟩ ⟨x₂, y₂⟩ ⟨h₂, _⟩ hfst
          dsimp only at h₁ h₂ hfst; subst hfst; exact Prod.ext rfl (h₁.trans h₂.symm)
      exact hcard.trans (hapn a ha b)
  · have hab : (a, b) ≠ (0, 0) := fun h0 ↦ ha (Prod.mk.inj h0).1
    have hle : #(Finset.univ.filter fun x : V ↦ f x + f (x + a) = b) ≤
        (functionGraph f ∩ ((· + (a, b)) '' functionGraph f)).ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn (fun x ↦ (x, f x)) ?_ (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
      intro x hx; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨rfl, (x + a, f (x + a)), rfl, Prod.ext ?_ ?_⟩
      · simp [add_assoc, ZModModule.add_self]
      · calc f (x + a) + b = f (x + a) + (f x + f (x + a)) := by rw [← hx]
          _ = f x := by rw [add_comm (f x), ← add_assoc, ZModModule.add_self, zero_add]
    exact hle.trans (hthin (a, b) hab)

/-- Field specialization of `isAPN_iff_isSidonSet_functionGraph`. -/
theorem isAPN_iff_isSidonSet_functionGraph_field {F : Type*} [Field F] [Finite F] [CharP F 2]
    (f : F → F) : Function.IsAPN f ↔ IsSidonSet (functionGraph f) := by
  have : Module (ZMod 2) F := (ZMod.algebra F 2).toModule
  exact isAPN_iff_isSidonSet_functionGraph f

/-- Lindström's cubic Sidon set `{(x, x ^ 3) | x ∈ F}` in `F × F` over a finite field of
characteristic `2`. -/
theorem isSidonSet_cube_functionGraph {F : Type*} [Field F] [Finite F] [CharP F 2] :
    IsSidonSet (functionGraph fun x : F ↦ x ^ 3) :=
  (isAPN_iff_isSidonSet_functionGraph_field _).mp FiniteField.isAPN_cube

/-- Lindström's cubic Sidon set `{(x, x ^ 3) | x ∈ F}` in `F × F` has cardinality `|F|`. -/
theorem ncard_cube_functionGraph {F : Type*} [Field F] [Fintype F] :
    (functionGraph fun x : F ↦ x ^ 3).ncard = Fintype.card F := ncard_functionGraph _

/-- Carlet's completeness criterion: for an APN function `f : V → V` over a finite
$\mathbb{F}_2$-vector space `V`, the graph `functionGraph f` is *not* a complete Sidon set in
`V × V` if and only if there exists another APN function `g : V → V` at Hamming distance `1`
from `f`. -/
theorem not_isCompleteSidonSet_functionGraph_iff
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    {f : V → V} (hf : Function.IsAPN f) :
    ¬ IsCompleteSidonSet (functionGraph f) ↔
      ∃ g : V → V, Function.IsAPN g ∧ hammingDist f g = 1 := by
  have hnt : Nontrivial V := hf.1
  have hf_sidon : IsSidonSet (functionGraph f) := (isAPN_iff_isSidonSet_functionGraph f).mp hf
  have hnot_compl : ¬ IsCompleteSidonSet (functionGraph f) ↔
      ∃ p ∉ functionGraph f, IsSidonSet (insert p (functionGraph f)) := by
    rw [isCompleteSidonSet_iff, not_and]
    refine ⟨fun h ↦ ?_, fun ⟨p, hp, hs⟩ _ hall ↦ hall p hp hs⟩
    have hex := h hf_sidon; push Not at hex; exact hex
  rw [hnot_compl]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x₀, y₀⟩, hp_not, hins_sidon⟩
    have hy₀ : y₀ ≠ f x₀ := by simpa [mem_functionGraph_iff] using hp_not
    let g : V → V := Function.update f x₀ y₀
    have hg_sub : functionGraph g ⊆ insert (x₀, y₀) (functionGraph f) := by
      rintro ⟨x, y⟩ hxy
      rw [mem_functionGraph_iff] at hxy; rw [Set.mem_insert_iff]
      by_cases hx : x = x₀
      · subst hx; simp only [g, Function.update_self] at hxy; exact Or.inl (Prod.ext rfl hxy)
      · simp only [g, Function.update_of_ne hx] at hxy; exact Or.inr hxy
    have hflt : (Finset.univ.filter fun x : V ↦ f x ≠ g x) = {x₀} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, g]
      by_cases hx : x = x₀ <;> simp [hx, hy₀.symm]
    exact ⟨g, (isAPN_iff_isSidonSet_functionGraph g).mpr (hins_sidon.mono hg_sub),
      by simp [hammingDist, hflt]⟩
  · rintro ⟨g, hg, hdist⟩
    have hg_thin := ((isAPN_iff_isSidonSet_functionGraph g).mp hg).isThinSidonSet_two
    have hf_thin := hf_sidon.isThinSidonSet_two
    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hdist
    have hx₀_mem : x₀ ∈ Finset.univ.filter (fun x : V ↦ f x ≠ g x) := by
      rw [hx₀]; exact Finset.mem_singleton_self x₀
    have hfg_ne : f x₀ ≠ g x₀ := (Finset.mem_filter.mp hx₀_mem).2
    have hfg_eq : ∀ x : V, x ≠ x₀ → g x = f x := fun x hx ↦ by
      by_contra hgne
      have hmem : x ∈ Finset.univ.filter (fun z : V ↦ f z ≠ g z) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, Ne.symm hgne⟩
      rw [hx₀, Finset.mem_singleton] at hmem; exact hx hmem
    let u : V × V := (x₀, g x₀)
    let v : V × V := (x₀, f x₀)
    let T : Set (V × V) := insert u (functionGraph f)
    refine ⟨u, by simpa [u, mem_functionGraph_iff] using hfg_ne.symm, ?_⟩
    rw [isSidonSet_iff_isThinSidonSet_two, isThinSidonSet_iff]
    refine ⟨by decide, fun ⟨a, b⟩ hab ↦ ?_⟩
    have hfst_x₀ : ∀ {p : V × V}, p ∈ T → p.1 = x₀ → p = u ∨ p = v := by
      rintro ⟨x, y⟩ hp hx; dsimp only at hx; subst hx
      rcases Set.mem_insert_iff.mp hp with hpu | hpf
      · exact Or.inl hpu
      · exact Or.inr (Prod.ext rfl hpf)
    have hmem_gf : ∀ {p : V × V}, p ∈ T → p ≠ u → p ∈ functionGraph f :=
      fun hp hpu ↦ (Set.mem_insert_iff.mp hp).resolve_left hpu
    have hmem_gg : ∀ {p : V × V}, p ∈ T → p ≠ v → p ∈ functionGraph g := by
      rintro ⟨x, y⟩ hp hpv
      rcases Set.mem_insert_iff.mp hp with hpu | hpf
      · rcases Prod.mk.inj hpu with ⟨rfl, rfl⟩; rfl
      · rw [mem_functionGraph_iff] at hpf ⊢
        by_cases hx : x = x₀
        · subst hx; exact (hpv (Prod.ext rfl hpf)).elim
        · rw [hfg_eq x hx, hpf]
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := fun hb0 ↦ hab (Prod.ext rfl hb0)
      have hsub : T ∩ ((· + ((0 : V), b)) '' T) ⊆ {u, v} := by
        rintro ⟨x, y⟩ ⟨hpT, ⟨x', y'⟩, hqT, hsum⟩
        have hx'x : x' = x := by
          have h1 := congrArg Prod.fst hsum
          simpa using h1
        subst hx'x
        have hy'b : y' + b = y := congrArg Prod.snd hsum
        by_cases hx0 : x' = x₀
        · rcases hfst_x₀ hpT hx0 with hp | hp <;> simp [hp]
        · have hp_f : y = f x' := hmem_gf hpT (fun h ↦ hx0 (congrArg Prod.fst h))
          have hq_f : y' = f x' := hmem_gf hqT (fun h ↦ hx0 (congrArg Prod.fst h))
          rw [hp_f, hq_f] at hy'b
          exact (hb (by
            simpa [← add_assoc, ZModModule.add_self] using congrArg (f x' + ·) hy'b)).elim
      exact (Set.ncard_le_ncard hsub (by simp)).trans ((Set.ncard_insert_le u {v}).trans (by simp))
    · have hnot_both : ¬ ((u ∈ T ∩ ((· + (a, b)) '' T) ∨
            u + (a, b) ∈ T ∩ ((· + (a, b)) '' T)) ∧
          (v ∈ T ∩ ((· + (a, b)) '' T) ∨
            v + (a, b) ∈ T ∩ ((· + (a, b)) '' T))) := by
        rintro ⟨hu_case, hv_case⟩
        have extract_fg : ∀ {w : V × V}, w.1 = x₀ →
            (w ∈ T ∩ ((· + (a, b)) '' T) ∨ w + (a, b) ∈ T ∩ ((· + (a, b)) '' T)) →
            w.2 + f (x₀ + a) = b := by
          intro w hwx hw_or
          rcases hw_or with ⟨_, q, hqT, hqw⟩ | ⟨hwabT, q, _, hqw⟩
          · dsimp only at hqw
            have hq1 : q.1 = x₀ + a := by
              have h1 : q.1 + a = x₀ := (congrArg Prod.fst hqw).trans hwx
              rw [← h1, add_assoc, ZModModule.add_self, add_zero]
            have hq_not_x0 : q.1 ≠ x₀ := fun h ↦ ha (by
              simpa [← add_assoc, ZModModule.add_self] using congrArg (x₀ + ·) (hq1.symm.trans h))
            have hq_f : q.2 = f (x₀ + a) :=
              hq1 ▸ hmem_gf hqT (fun h ↦ hq_not_x0 (congrArg Prod.fst h))
            have h2 : q.2 + b = w.2 := congrArg Prod.snd hqw
            calc w.2 + f (x₀ + a) = (f (x₀ + a) + b) + f (x₀ + a) := by rw [← h2, hq_f]
              _ = b := by rw [add_comm (f (x₀ + a)) b, add_assoc, ZModModule.add_self, add_zero]
          · have hwab1 : (w + (a, b)).1 = x₀ + a := by simp [hwx]
            have hwab_not_x0 : (w + (a, b)).1 ≠ x₀ := fun h ↦ ha (by
              simpa [← add_assoc, ZModModule.add_self] using congrArg (x₀ + ·) (hwab1.symm.trans h))
            have hwab_f : w.2 + b = f (x₀ + a) := by
              simpa [hwab1] using hmem_gf hwabT (fun h ↦ hwab_not_x0 (congrArg Prod.fst h))
            calc w.2 + f (x₀ + a) = w.2 + (w.2 + b) := by rw [hwab_f]
              _ = b := by rw [← add_assoc, ZModModule.add_self, zero_add]
        have h1 : g x₀ + f (x₀ + a) = f x₀ + f (x₀ + a) :=
          (extract_fg (w := u) rfl hu_case).trans (extract_fg (w := v) rfl hv_case).symm
        exact hfg_ne (add_right_cancel h1).symm
      by_cases hu_hit : u ∈ T ∩ ((· + (a, b)) '' T) ∨ u + (a, b) ∈ T ∩ ((· + (a, b)) '' T)
      · have hv_miss : v ∉ T ∩ ((· + (a, b)) '' T) ∧ v + (a, b) ∉ T ∩ ((· + (a, b)) '' T) := by
          by_contra h; push Not at h
          apply hnot_both ⟨hu_hit, ?_⟩
          by_cases hv1 : v ∈ T ∩ ((· + (a, b)) '' T)
          · exact Or.inl hv1
          · exact Or.inr (h hv1)
        refine (Set.ncard_le_ncard (t := functionGraph g ∩ ((· + (a, b)) '' functionGraph g))
          ?_).trans (hg_thin.2 (a, b) hab)
        rintro p ⟨hpT, q, hqT, hqp⟩; dsimp only at hqp
        exact ⟨hmem_gg hpT (fun h ↦ hv_miss.1 (h ▸ ⟨hpT, q, hqT, hqp⟩)), q,
          hmem_gg hqT (fun h ↦ hv_miss.2 (by rw [← h, hqp]; exact ⟨hpT, q, hqT, hqp⟩)), hqp⟩
      · push Not at hu_hit
        refine (Set.ncard_le_ncard (t := functionGraph f ∩ ((· + (a, b)) '' functionGraph f))
          ?_).trans (hf_thin.2 (a, b) hab)
        rintro p ⟨hpT, q, hqT, hqp⟩; dsimp only at hqp
        exact ⟨hmem_gf hpT (fun h ↦ hu_hit.1 (h ▸ ⟨hpT, q, hqT, hqp⟩)), q,
          hmem_gf hqT (fun h ↦ hu_hit.2 (by rw [← h, hqp]; exact ⟨hpT, q, hqT, hqp⟩)), hqp⟩

/-! ### Section 4: Level sets, differential uniformity invariance, and nonlinearity bounds -/

/-- Every level set `f ⁻¹' {b}` of a map `f : V → V'` on a nontrivial finite $\mathbb{F}_2$-vector
space `V` is a `(Function.differentialUniformity f)`-thin Sidon set. -/
theorem isThinSidonSet_preimage_singleton {V V' : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V] [Nontrivial V]
    [AddCommGroup V'] [Module (ZMod 2) V']
    (f : V → V') (b : V') :
    IsThinSidonSet (Function.differentialUniformity f) (f ⁻¹' {b}) := by
  refine ⟨lt_of_lt_of_le (by decide : 0 < 2)
    (Function.two_le_differentialUniformity ZModModule.add_self ZModModule.add_self f),
    fun a ha ↦ ?_⟩
  refine (Set.ncard_le_ncard (t := {x : V | f x + f (x + a) = 0}) ?_).trans
    (ncard_add_eq_le_differentialUniformity f ha 0)
  rintro x ⟨hxb, y, hyb, hyx⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hxb hyb
  have hy_eq : y = x + a := by
    dsimp only at hyx; rw [← hyx, add_assoc, ZModModule.add_self, add_zero]
  rw [Set.mem_ofPred_eq, hxb, ← hy_eq, hyb, ZModModule.add_self]

/-- Every level set `f ⁻¹' {b}` of an APN function `f : V → V` over a finite $\mathbb{F}_2$-vector
space `V` is a Sidon set. -/
theorem isSidonSet_preimage_singleton_of_isAPN {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V] {f : V → V}
    (hf : Function.IsAPN f) (b : V) :
    IsSidonSet (f ⁻¹' {b}) := by
  have hnt : Nontrivial V := hf.1
  have hthin := isThinSidonSet_preimage_singleton f b
  rw [hf.2] at hthin
  exact isSidonSet_iff_isThinSidonSet_two.mpr hthin

/-- Adding a Boolean affine map `α : V → V'` preserves differential uniformity:
`Function.differentialUniformity (f + α) = Function.differentialUniformity f`. -/
theorem differentialUniformity_add_of_isBooleanAffine {V V' : Type*}
    [AddCommGroup V] [Finite V]
    [AddCommGroup V'] [Module (ZMod 2) V']
    (f : V → V') {α : V → V'} (hα : IsBooleanAffine α) :
    Function.differentialUniformity (f + α) = Function.differentialUniformity f := by
  have hle : ∀ (g : V → V'),
      Function.differentialUniformity (g + α) ≤ Function.differentialUniformity g := by
    intro g
    refine Function.differentialUniformity_le fun a ha b ↦ ?_
    have hcard : Function.diffTableCount (g + α) a b =
        Function.diffTableCount g a (b + (α 0 + α a)) := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
      simp only [Function.addDeriv_eq_add ZModModule.add_self, Pi.add_apply]
      have hshift : g (x + a) + α (x + a) + (g x + α x) =
          (g (x + a) + g x) + (α 0 + α a) := by
        calc g (x + a) + α (x + a) + (g x + α x)
            = (g (x + a) + g x) + (α x + α (x + a)) := by abel
          _ = (g (x + a) + g x) + (α 0 + α a) := by rw [hα.add_apply_add_eq x a]
      rw [hshift]
      exact ⟨fun h ↦ by rw [← h, add_assoc, ZModModule.add_self, add_zero],
        fun h ↦ by rw [h, add_assoc, ZModModule.add_self, add_zero]⟩
    exact hcard ▸ Function.le_differentialUniformity g ha (b + (α 0 + α a))
  have hcancel : (f + α) + α = f := by ext x; simp [add_assoc, ZModModule.add_self]
  exact le_antisymm (hle f) (by simpa [hcancel] using hle (f + α))

/-- Nagy's vectorial nonlinearity lower bound in terms of differential uniformity:
`2 ^ n - √(Function.differentialUniformity f) * 2 ^ (n / 2) - 1 / 2 ≤ vectorialNonlinearity f`. -/
theorem vectorialNonlinearity_ge_of_differentialUniformity {V V' : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [Nontrivial V]
    [AddCommGroup V'] [Module (ZMod 2) V'] [DecidableEq V'] (f : V → V') :
    (2 : ℝ) ^ Module.finrank (ZMod 2) V -
      Real.sqrt (Function.differentialUniformity f) *
        (2 : ℝ) ^ ((Module.finrank (ZMod 2) V : ℝ) / 2) - 1 / 2 ≤
      (vectorialNonlinearity f : ℝ) := by
  let n : ℕ := Module.finrank (ZMod 2) V
  have hcardV : Fintype.card V = 2 ^ n := by
    simpa [n, ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
  rcases exists_mem_booleanAffineSet_hammingDist_eq_vectorialNonlinearity f with ⟨α, hα, hdist⟩
  let S : Finset V := Finset.univ.filter fun x : V ↦ f x = α x
  have hsum_card : #S + hammingDist f α = Fintype.card V := by
    simpa [S, hammingDist] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (fun x ↦ f x = α x)
  have hS_set : (S : Set V) = (f + α) ⁻¹' {0} := by
    ext x; simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_preimage, Set.mem_singleton_iff, Pi.add_apply]
    exact ⟨fun h ↦ by rw [h, ZModModule.add_self], eq_of_add_eq_zero_zmod2⟩
  have hS_thin : IsThinSidonSet (Function.differentialUniformity f) (S : Set V) := by
    rw [hS_set, ← differentialUniformity_add_of_isBooleanAffine f hα]
    exact isThinSidonSet_preimage_singleton (f + α) 0
  have hS_bound := card_le_sqrt_add_half_of_isThinSidonSet hS_thin
  have hsqrt_pow : Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) n,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  rw [hcardV, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_mul (Nat.cast_nonneg _),
    hsqrt_pow] at hS_bound
  have hsum_real : (#S : ℝ) + (vectorialNonlinearity f : ℝ) = (2 : ℝ) ^ n := by
    have h1 : ((#S + vectorialNonlinearity f : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
      rw [← hdist, hsum_card, hcardV]
    simpa [Nat.cast_add, Nat.cast_pow] using h1
  linarith

/-- Guard illustration at `n = 0` (`V = Fin 0 → ZMod 2`): `Function.differentialUniformity f = 0`
and `vectorialNonlinearity f = 0`, so `2^0 - √0 · 2^0 - 1/2 = 1/2 ≤ 0` fails without
`[Nontrivial V]`. -/
theorem not_vectorialNonlinearity_ge_of_differentialUniformity_fin0
    (f : (Fin 0 → ZMod 2) → (Fin 0 → ZMod 2)) :
    ¬ ((2 : ℝ) ^ Module.finrank (ZMod 2) (Fin 0 → ZMod 2) -
        Real.sqrt (Function.differentialUniformity f) *
          (2 : ℝ) ^ ((Module.finrank (ZMod 2) (Fin 0 → ZMod 2) : ℝ) / 2) - 1 / 2 ≤
        (vectorialNonlinearity f : ℝ)) := by
  have hdu : Function.differentialUniformity f = 0 :=
    Function.differentialUniformity_eq_zero_of_subsingleton f
  have haff : IsBooleanAffine f := fun _ _ _ ↦ Subsingleton.elim _ _
  have hnl : vectorialNonlinearity f = 0 := vectorialNonlinearity_eq_zero_iff.mpr haff
  rw [Module.finrank_fin_fun, hdu, hnl]
  norm_num

/-- Specialization of Nagy's vectorial nonlinearity bound to APN functions on `Fin n → ZMod 2`. -/
theorem vectorialNonlinearity_ge_of_isAPN {n : ℕ}
    (f : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (hf : Function.IsAPN f) :
    (2 : ℝ) ^ n - Real.sqrt 2 * (2 : ℝ) ^ ((n : ℝ) / 2) - 1 / 2 ≤
      (vectorialNonlinearity f : ℝ) := by
  have hnt : Nontrivial (Fin n → ZMod 2) := hf.1
  have hgen := vectorialNonlinearity_ge_of_differentialUniformity f
  rw [hf.2, Module.finrank_fin_fun, Nat.cast_ofNat] at hgen
  exact hgen

/-- Strengthened vectorial nonlinearity lower bound for APN functions on `Fin n → ZMod 2` when
every Sidon set in `Fin n → ZMod 2` has size at most `2 ^ (n / 2) + 2`. -/
theorem vectorialNonlinearity_ge_of_sidon_card_le {n : ℕ} (hn : 0 < n)
    (hSidon : ∀ S : Finset (Fin n → ZMod 2),
      IsSidonSet (S : Set (Fin n → ZMod 2)) → (#S : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) + 2)
    (f : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (hf : Function.IsAPN f) :
    (2 : ℝ) ^ n - (2 : ℝ) ^ ((n : ℝ) / 2) - 2 ≤ (vectorialNonlinearity f : ℝ) := by
  have hnt : Nontrivial (Fin n → ZMod 2) :=
    ⟨0, fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h ⟨0, hn⟩)⟩
  rcases exists_mem_booleanAffineSet_hammingDist_eq_vectorialNonlinearity f with ⟨α, hα, hdist⟩
  let S : Finset (Fin n → ZMod 2) := Finset.univ.filter fun x ↦ f x = α x
  have hsum_card : #S + hammingDist f α = Fintype.card (Fin n → ZMod 2) := by
    simpa [S, hammingDist] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → ZMod 2)))
        (fun x ↦ f x = α x)
  have hcard_dom : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp [ZMod.card]
  have hS_set : (S : Set (Fin n → ZMod 2)) = (f + α) ⁻¹' {0} := by
    ext x; simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_preimage, Set.mem_singleton_iff, Pi.add_apply]
    exact ⟨fun h ↦ by rw [h, ZModModule.add_self], eq_of_add_eq_zero_zmod2⟩
  have hfa_apn : Function.IsAPN (f + α) :=
    ⟨hf.1, (differentialUniformity_add_of_isBooleanAffine f hα).trans hf.2⟩
  have hS_le := hSidon S (hS_set ▸ isSidonSet_preimage_singleton_of_isAPN hfa_apn 0)
  have hsum_real : (#S : ℝ) + (vectorialNonlinearity f : ℝ) = (2 : ℝ) ^ n := by
    have h1 : ((#S + vectorialNonlinearity f : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
      rw [← hdist, hsum_card, hcard_dom]
    simpa [Nat.cast_add, Nat.cast_pow] using h1
  linarith

/-! ### Intended-domain witness: the cubic APN S-box on `Fin 3 → ZMod 2` -/

/-- $\mathbb{F}_2$-linear equivalence between `GaloisField 2 3` ($\mathbb{F}_8$) and
`Fin 3 → ZMod 2` ($\mathbb{F}_2^3$). -/
noncomputable def galFieldTwoThreeEquivVec : GaloisField 2 3 ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
  (Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 3)
    (GaloisField.finrank 2 (by decide : 3 ≠ 0))).equivFun

/-- Concrete cubic APN S-box on `Fin 3 → ZMod 2`, obtained by transporting `x ↦ x ^ 3` on
`GaloisField 2 3` along `galFieldTwoThreeEquivVec`. -/
noncomputable def cubeAPNFin3 (v : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 :=
  galFieldTwoThreeEquivVec (galFieldTwoThreeEquivVec.symm v ^ 3)

/-- Definitional unfolding of `cubeAPNFin3`. -/
theorem cubeAPNFin3_def (v : Fin 3 → ZMod 2) :
    cubeAPNFin3 v = galFieldTwoThreeEquivVec (galFieldTwoThreeEquivVec.symm v ^ 3) := by rfl

/-- `cubeAPNFin3` is an APN function on `Fin 3 → ZMod 2`. -/
theorem isAPN_cubeAPNFin3 : Function.IsAPN cubeAPNFin3 :=
  (isAPN_conj_addEquiv galFieldTwoThreeEquivVec.toAddEquiv
    (fun x : GaloisField 2 3 ↦ x ^ 3)).mpr FiniteField.isAPN_cube

/-- Every Sidon set in `Fin 3 → ZMod 2` has cardinality at most `4`, satisfying
`(#S : ℝ) ≤ 2 ^ (3 / 2) + 2`. -/
theorem card_le_four_and_sidon_bound_fin3 (S : Finset (Fin 3 → ZMod 2))
    (hS : IsSidonSet (S : Set (Fin 3 → ZMod 2))) :
    #S ≤ 4 ∧ (#S : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) + 2 := by
  have hlt := card_lt_sqrt_two_mul_add_half_of_isSidonSet hS
  have hcard8 : (Fintype.card (Fin 3 → ZMod 2) : ℝ) = 8 := by
    have hc : Fintype.card (Fin 3 → ZMod 2) = 8 := by simp [ZMod.card]
    exact_mod_cast hc
  have hsqrt16 : Real.sqrt (2 * (8 : ℝ)) = 4 := by
    rw [(by norm_num : (2 : ℝ) * 8 = 4 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  rw [hcard8, hsqrt16] at hlt
  have hle4 : #S ≤ 4 := by
    have h2S : 2 * #S < 9 := by exact_mod_cast (show (2 * (#S : ℝ)) < 9 by linarith)
    omega
  refine ⟨hle4, ?_⟩
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hS_real : (#S : ℝ) ≤ 4 := by exact_mod_cast hle4
  linarith

/-- Instantiation of `vectorialNonlinearity_ge_of_sidon_card_le` on `cubeAPNFin3`, establishing
both joint non-vacuity on `Fin 3 → ZMod 2` and `4 ≤ vectorialNonlinearity cubeAPNFin3`. -/
theorem four_le_vectorialNonlinearity_cubeAPNFin3 :
    4 ≤ vectorialNonlinearity cubeAPNFin3 := by
  have hbound := vectorialNonlinearity_ge_of_sidon_card_le (by decide : 0 < 3)
    (fun S hS ↦ (card_le_four_and_sidon_bound_fin3 S hS).2) cubeAPNFin3 isAPN_cubeAPNFin3
  have hrpow_lt : (2 : ℝ) ^ ((3 : ℝ) / 2) < 3 := by
    have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 < (3 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((3 : ℝ) / 2)]
  have h23 : (2 : ℝ) ^ (3 : ℕ) = 8 := by norm_num
  have hgt3 : (3 : ℝ) < (vectorialNonlinearity cubeAPNFin3 : ℝ) := by linarith
  have hnat : 3 < vectorialNonlinearity cubeAPNFin3 := by exact_mod_cast hgt3
  omega

end BooleanFunctions
end Papers.arxiv_2212_05887
