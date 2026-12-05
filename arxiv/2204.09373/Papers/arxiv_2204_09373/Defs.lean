module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarek Kędra, "On Lipschitz functions on
   groups equipped with conjugation-invariant norms", arXiv:2204.09373,
   https://arxiv.org/abs/2204.09373. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.BoundedCohomology.PartialQuasimorphism
public import PaperLib.GroupTheory.BoundedCohomology.Quasimorphism
public import PaperLib.GroupTheory.Commutator.CommutatorLength
public import PaperLib.GroupTheory.Geometric.ConjugationNorm.Basic
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import PaperLib.Order.Filter.BoundedUltralimit
public import TauCeti.Analysis.Normed.Group.ConjInvariant

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Definitions, Word Metrics, Linear Ultrafilters, and the Commutator Trick

Core definitions and supporting results from Sections 1 and 2 of Jarek Kędra,
*On Lipschitz functions on groups equipped with conjugation-invariant norms* (`arXiv:2204.09373`),
built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2204_09373.IsBiInvariantMetric`, `biInvariantNorm`,
  `biInvariantNorm_isConjInvariantNorm`, `biInvariantConjNorm`: bi-invariant metrics on groups
  and their associated conjugation-invariant norms.
* `Papers.arxiv_2204_09373.IsNormalGeneratingSet`, `IsBiInvariantWordMetric`,
  `wordDist_biInvariant_iff_normal`: characterization of bi-invariant word metrics by normal
  symmetric generating sets, word norm examples, commutator length, and maximal word norms.
* `Papers.arxiv_2204_09373.IsAntisymmetric`, `IsUndistorted`, `IsLipschitzOnGroup`,
  `IsNormLipschitz`, `isAntisymmetric_and_isSemiHomogeneous_iff_isPowerHomogeneous`:
  antisymmetry, undistorted elements, Lipschitz conditions, and integer homogeneity.
* `Papers.arxiv_2204_09373.IsLinearUltrafilter`, `exists_isLinearUltrafilter`: linear
  non-principal ultrafilters on `ℕ` containing every `kℕ` (`k > 0`) and their existence.
* `Papers.arxiv_2204_09373.commutator_trick_left`, `commutator_trick_right`,
  `commutator_trick_norm_le`: factorization `g ^ n * h ^ n = (g * h) ^ n * c.prod` into `n - 1`
  commutator conjugates and the norm bound `‖c.prod‖ ≤ 2 * (n - 1) * min ‖g‖ ‖h‖`.

## Source correspondence

Source: `2023-08-03-lqm-lipschitz.tex` (`arXiv:2204.09373`).

* Section 1 & Section 2 (`\paragraph{Norms.}`, `\paragraph{Lipschitz functions.}`,
  `\paragraph{Ultrafilters.}`): `IsBiInvariantMetric`, `biInvariantNorm`, `IsAntisymmetric`,
  `IsUndistorted`, `IsLipschitzOnGroup`, `IsNormLipschitz`, `IsLinearUltrafilter`,
  `exists_isLinearUltrafilter`.
* Remark (L144–149): `wordDist_biInvariant_iff_normal`.
* Remark (L151–161): `isAntisymmetric_and_isSemiHomogeneous_iff_isPowerHomogeneous`.
* Example  (L179–191): `isQuasimorphism_isPartialQuasimorphism_of_wordMetric`.
* Examples , ,  (L357–383):
  `isConjInvariantNorm_wordLength`, `isConjInvariantNorm_commutatorLength`,
  `maximal_wordNorm_dominates`.
* Lemma  /  (L522–535): `commutator_trick_left`,
  `commutator_trick_right`, `commutator_trick_norm_le`.

## Formalization Notes

* In Lemma  (`2023-08-03-lqm-lipschitz.tex:532`), the display writes
  `‖c_1 ⋯ c_n‖` where the factorization in  has `n - 1` factors
  `c_1 ⋯ c_{n-1}`; we formalize the bound for the product of the `n - 1` factors.
* In Example  (`2023-08-03-lqm-lipschitz.tex:179-185`), a quasimorphism is a
  partial quasimorphism relative to a word norm provided `f 1 = 0` (see
  `Group.not_isPartialQuasimorphism_const_one`).
-/

public section

open Filter Set
open scoped commutatorElement

namespace Papers.arxiv_2204_09373

/-! ### 1. Bi-invariant metrics and conjugation-invariant norms -/

section BiInvariantMetric

/-- A metric on a group `G` is bi-invariant if both left and right translations are isometries. -/
def IsBiInvariantMetric (G : Type*) [Group G] [MetricSpace G] : Prop :=
  (∀ k g h : G, dist (k * g) (k * h) = dist g h) ∧
    (∀ k g h : G, dist (g * k) (h * k) = dist g h)

/-- Definitional unfolding of `IsBiInvariantMetric`. -/
theorem isBiInvariantMetric_def (G : Type*) [Group G] [MetricSpace G] :
    IsBiInvariantMetric G =
      ((∀ k g h : G, dist (k * g) (k * h) = dist g h) ∧
        (∀ k g h : G, dist (g * k) (h * k) = dist g h)) := by
  rfl

variable {G : Type*} [Group G] [MetricSpace G]

/-- Characterization of `IsBiInvariantMetric`. -/
@[simp]
theorem isBiInvariantMetric_iff :
    IsBiInvariantMetric G ↔
      (∀ k g h : G, dist (k * g) (k * h) = dist g h) ∧
        (∀ k g h : G, dist (g * k) (h * k) = dist g h) := by
  rfl

/-- The norm `‖g‖ = d(g, 1)` associated to a metric on a group `G`. -/
def biInvariantNorm (g : G) : ℝ := dist g 1

/-- Definitional unfolding of `biInvariantNorm`. -/
theorem biInvariantNorm_def (g : G) : biInvariantNorm g = dist g 1 := by rfl

@[simp]
theorem biInvariantNorm_one : biInvariantNorm (1 : G) = 0 := by
  simp [biInvariantNorm_def]

theorem biInvariantNorm_nonneg (g : G) : 0 ≤ biInvariantNorm g := dist_nonneg

theorem biInvariantNorm_eq_zero_iff {g : G} : biInvariantNorm g = 0 ↔ g = 1 :=
  dist_eq_zero

theorem biInvariantNorm_pos_of_ne_one {g : G} (hg : g ≠ 1) : 0 < biInvariantNorm g :=
  dist_pos.mpr hg

theorem IsBiInvariantMetric.dist_mul_left (hbi : IsBiInvariantMetric G) (k g h : G) :
    dist (k * g) (k * h) = dist g h := hbi.1 k g h

theorem IsBiInvariantMetric.dist_mul_right (hbi : IsBiInvariantMetric G) (k g h : G) :
    dist (g * k) (h * k) = dist g h := hbi.2 k g h

theorem IsBiInvariantMetric.dist_eq_norm_mul_inv (hbi : IsBiInvariantMetric G) (g h : G) :
    dist g h = biInvariantNorm (g * h⁻¹) := by
  rw [biInvariantNorm_def, ← hbi.dist_mul_right h (g * h⁻¹) 1, inv_mul_cancel_right, one_mul]

theorem IsBiInvariantMetric.dist_eq_norm_inv_mul (hbi : IsBiInvariantMetric G) (g h : G) :
    dist g h = biInvariantNorm (g⁻¹ * h) := by
  rw [biInvariantNorm_def, dist_comm, ← hbi.dist_mul_left g (g⁻¹ * h) 1,
    mul_inv_cancel_left, mul_one]

theorem IsBiInvariantMetric.norm_inv (hbi : IsBiInvariantMetric G) (g : G) :
    biInvariantNorm g⁻¹ = biInvariantNorm g := by
  rw [biInvariantNorm_def, biInvariantNorm_def, ← hbi.dist_mul_left g g⁻¹ 1, mul_inv_cancel,
    mul_one, dist_comm]

theorem IsBiInvariantMetric.norm_mul_le (hbi : IsBiInvariantMetric G) (g h : G) :
    biInvariantNorm (g * h) ≤ biInvariantNorm g + biInvariantNorm h := by
  rw [biInvariantNorm_def]
  calc dist (g * h) 1 ≤ dist (g * h) g + dist g 1 := dist_triangle _ _ _
    _ = dist (g * h) (g * 1) + dist g 1 := by rw [mul_one]
    _ = dist h 1 + dist g 1 := by rw [hbi.dist_mul_left]
    _ = biInvariantNorm g + biInvariantNorm h := by
        rw [biInvariantNorm_def, biInvariantNorm_def, add_comm]

theorem IsBiInvariantMetric.norm_conj (hbi : IsBiInvariantMetric G) (h g : G) :
    biInvariantNorm (h * g * h⁻¹) = biInvariantNorm g := by
  rw [biInvariantNorm_def, biInvariantNorm_def, ← hbi.dist_mul_right h (h * g * h⁻¹) 1,
    inv_mul_cancel_right, one_mul, ← hbi.dist_mul_left h g 1, mul_one]

theorem IsBiInvariantMetric.norm_conj_inv (hbi : IsBiInvariantMetric G) (h g : G) :
    biInvariantNorm (h⁻¹ * g * h) = biInvariantNorm g := by
  simpa using hbi.norm_conj h⁻¹ g

theorem IsBiInvariantMetric.dist_inv_inv (hbi : IsBiInvariantMetric G) (g h : G) :
    dist g⁻¹ h⁻¹ = dist g h := by
  rw [hbi.dist_eq_norm_mul_inv, inv_inv, ← hbi.norm_inv, mul_inv_rev, inv_inv,
    ← hbi.dist_eq_norm_inv_mul, dist_comm]

/-- A bi-invariant metric induces a conjugation-invariant norm in the sense of
`Group.IsConjInvariantNorm`. -/
theorem IsBiInvariantMetric.isConjInvariantNorm (hbi : IsBiInvariantMetric G) :
    Group.IsConjInvariantNorm (biInvariantNorm (G := G)) :=
  ⟨biInvariantNorm_one, fun g ↦ (hbi.norm_inv g).symm, hbi.norm_mul_le,
    fun g h ↦ (hbi.norm_conj h g).symm, fun _ hg ↦ biInvariantNorm_pos_of_ne_one hg⟩

open PaperLib

/-- The bundled `GroupNorm.ConjInvariant G` induced by a bi-invariant metric on `G`. -/
def biInvariantConjNorm (hbi : IsBiInvariantMetric G) : GroupNorm.ConjInvariant G :=
  GroupNorm.ConjInvariant.ofIsConjInvariant
    (_root_.GroupNorm.ofLeftInvariantMetric fun g h k ↦ hbi.dist_mul_left k g h)
    (_root_.GroupNorm.isConjInvariant_ofLeftInvariantMetric
      (fun g h k ↦ hbi.dist_mul_left k g h)
      (fun g h k ↦ hbi.dist_mul_right k g h))

@[simp]
theorem biInvariantConjNorm_apply (hbi : IsBiInvariantMetric G) (g : G) :
    biInvariantConjNorm hbi g = biInvariantNorm g := by
  rw [biInvariantConjNorm, GroupNorm.ConjInvariant.ofIsConjInvariant_apply,
    _root_.GroupNorm.ofLeftInvariantMetric_apply, biInvariantNorm_def, dist_comm]

theorem IsBiInvariantMetric.norm_pow_le (hbi : IsBiInvariantMetric G) (g : G) (n : ℕ) :
    biInvariantNorm (g ^ n) ≤ (n : ℝ) * biInvariantNorm g :=
  hbi.isConjInvariantNorm.pow_le g n

theorem IsBiInvariantMetric.norm_zpow_le (hbi : IsBiInvariantMetric G) (g : G) (k : ℤ) :
    biInvariantNorm (g ^ k) ≤ (|k| : ℝ) * biInvariantNorm g :=
  hbi.isConjInvariantNorm.zpow_le g k

theorem abs_biInvariantNorm_sub_le (g h : G) :
    |biInvariantNorm g - biInvariantNorm h| ≤ dist g h := by
  rw [biInvariantNorm_def, biInvariantNorm_def]
  exact abs_dist_sub_le g h 1

end BiInvariantMetric

/-! ### 2. Normal generating sets and bi-invariant word metrics -/

section WordMetric

variable {G : Type*} [Group G]

/-- A subset `S ⊆ G` is a normal symmetric generating set if `S⁻¹ = S`, `Subgroup.closure S = ⊤`,
and `g⁻¹ * s * g ∈ S` for all `g : G` and `s ∈ S`. -/
def IsNormalGeneratingSet (S : Set G) : Prop :=
  Group.IsSymmetricGeneratingSet S ∧ ∀ g : G, ∀ s ∈ S, g⁻¹ * s * g ∈ S

/-- Definitional unfolding of `IsNormalGeneratingSet`. -/
theorem isNormalGeneratingSet_def (S : Set G) :
    IsNormalGeneratingSet S =
      (Group.IsSymmetricGeneratingSet S ∧ ∀ g : G, ∀ s ∈ S, g⁻¹ * s * g ∈ S) := by
  rfl

@[simp]
theorem isNormalGeneratingSet_iff {S : Set G} :
    IsNormalGeneratingSet S ↔
      Group.IsSymmetricGeneratingSet S ∧ ∀ g : G, ∀ s ∈ S, g⁻¹ * s * g ∈ S := by
  rfl

theorem IsNormalGeneratingSet.isSymmetricGeneratingSet {S : Set G}
    (hS : IsNormalGeneratingSet S) : Group.IsSymmetricGeneratingSet S := hS.1

theorem IsNormalGeneratingSet.conj_mem {S : Set G} (hS : IsNormalGeneratingSet S) (g : G)
    {s : G} (hs : s ∈ S) : g * s * g⁻¹ ∈ S := by
  simpa using hS.2 g⁻¹ s hs

theorem IsNormalGeneratingSet.conj_inv_mem {S : Set G} (hS : IsNormalGeneratingSet S) (g : G)
    {s : G} (hs : s ∈ S) : g⁻¹ * s * g ∈ S := hS.2 g s hs

private theorem mem_submonoid_closure_of_symm {S : Set G}
    (hS : Group.IsSymmetricGeneratingSet S) (x : G) : x ∈ Submonoid.closure S := by
  have hcl : Submonoid.closure S = (Subgroup.closure S).toSubmonoid := by
    rw [Subgroup.closure_toSubmonoid, hS.inv_eq, Set.union_self]
  rw [hcl, hS.closure_eq_top]
  trivial

private theorem list_prod_map_conj (a : G) :
    ∀ w : List G, (w.map fun s ↦ a * s * a⁻¹).prod = a * w.prod * a⁻¹
  | [] => by simp
  | s :: t => by
    rw [List.map_cons, List.prod_cons, List.prod_cons, list_prod_map_conj a t]
    group

theorem IsNormalGeneratingSet.wordLength_conj {S : Set G} (hS : IsNormalGeneratingSet S)
    (g x : G) : Group.wordLength S (g * x * g⁻¹) = Group.wordLength S x := by
  have hle : ∀ (a y : G), Group.wordLength S (a * y * a⁻¹) ≤ Group.wordLength S y := by
    intro a y
    have hy : y ∈ Submonoid.closure S := mem_submonoid_closure_of_symm hS.1 y
    rw [Group.wordLength_eq_setWordLength_of_symm hS.1.inv_eq,
      Group.wordLength_eq_setWordLength_of_symm hS.1.inv_eq]
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hy
    have hw' : Monoid.IsWordOver S (w.map fun s ↦ a * s * a⁻¹) (a * y * a⁻¹) := by
      refine ⟨fun b hb ↦ ?_, ?_⟩
      · rcases List.mem_map.mp hb with ⟨s, hs, rfl⟩
        exact hS.conj_mem a (hw.1 s hs)
      · rw [list_prod_map_conj, hw.2]
    exact (Monoid.setWordLength_le_length hw').trans (by simp [hlen])
  exact le_antisymm (hle g x) (by simpa [mul_assoc] using hle g⁻¹ (g * x * g⁻¹))

theorem IsNormalGeneratingSet.wordLength_conj_inv {S : Set G} (hS : IsNormalGeneratingSet S)
    (g x : G) : Group.wordLength S (g⁻¹ * x * g) = Group.wordLength S x := by
  simpa using hS.wordLength_conj g⁻¹ x

/-- Example : the word norm associated to a normal symmetric generating set
is a conjugation-invariant norm on `G`. -/
theorem isConjInvariantNorm_wordLength {S : Set G} (hS : IsNormalGeneratingSet S) :
    Group.IsConjInvariantNorm (fun g : G ↦ (Group.wordLength S g : ℝ)) := by
  refine ⟨by simp, fun g ↦ by simp, fun g h ↦ ?_, fun g h ↦ ?_, fun g hg ↦ ?_⟩
  · dsimp only
    exact_mod_cast Group.wordLength_mul_le hS.1.closure_eq_top g h
  · dsimp only
    exact_mod_cast (hS.wordLength_conj h g).symm
  · dsimp only
    have hne : Group.wordLength S g ≠ 0 := by
      intro h0
      exact hg ((Group.wordLength_eq_zero_iff (hS.1.closure_eq_top ▸ Subgroup.mem_top g)).mp h0)
    exact_mod_cast Nat.pos_of_ne_zero hne

/-- Remark (Section 1): a word metric `Group.wordDist S` for a symmetric generating set `S` is
bi-invariant (equivalently right-invariant, as it is always left-invariant) if and only if `S`
is normal (`g⁻¹ S g ⊆ S` for all `g`). -/
theorem wordDist_biInvariant_iff_normal {S : Set G} (hS : Group.IsSymmetricGeneratingSet S) :
    (∀ k g h : G, Group.wordDist S (g * k) (h * k) = Group.wordDist S g h) ↔
      IsNormalGeneratingSet S := by
  constructor
  · intro hright
    refine ⟨hS, fun g s hs ↦ ?_⟩
    by_cases hs1 : s = 1
    · simpa [hs1] using hs
    · have hlen1 : Group.wordLength S s = 1 := by
        have hle : Group.wordLength S s ≤ 1 := Group.wordLength_le_one_of_mem hs
        have hne : Group.wordLength S s ≠ 0 :=
          mt (Group.wordLength_eq_zero_iff (hS.closure_eq_top ▸ Subgroup.mem_top s)).mp hs1
        omega
      have hconj_eq : Group.wordLength S (g⁻¹ * s * g) = 1 := by
        have hd := hright g 1 s
        rw [Group.wordDist_def, Group.wordDist_def, one_mul, inv_one, one_mul] at hd
        have hd' : Group.wordLength S (g⁻¹ * (s * g)) = Group.wordLength S s := by
          exact_mod_cast hd
        rw [← mul_assoc] at hd'
        exact hd'.trans hlen1
      rw [Group.wordLength_eq_setWordLength_of_symm hS.inv_eq] at hconj_eq
      have hmem : g⁻¹ * s * g ∈ Submonoid.closure S :=
        mem_submonoid_closure_of_symm hS (g⁻¹ * s * g)
      obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hmem
      rw [hconj_eq] at hlen
      match w, hlen with
      | [a], _ =>
        have ha : a = g⁻¹ * s * g := by simpa using hw.2
        rw [← ha]
        exact hw.1 a List.mem_cons_self
  · intro hnorm k g h
    rw [Group.wordDist_def, Group.wordDist_def]
    have hmul : (g * k)⁻¹ * (h * k) = k⁻¹ * (g⁻¹ * h) * k := by group
    rw [hmul, hnorm.wordLength_conj_inv k (g⁻¹ * h)]

end WordMetric

section WordMetricBiInvariant

/-- A metric on `G` is a bi-invariant word metric with generating set `S` if `S` is a normal
symmetric generating set and `dist x y = Group.wordDist S x y` for all `x, y : G`. -/
def IsBiInvariantWordMetric (G : Type*) [Group G] [MetricSpace G] (S : Set G) : Prop :=
  IsNormalGeneratingSet S ∧ ∀ x y : G, dist x y = Group.wordDist S x y

/-- Definitional unfolding of `IsBiInvariantWordMetric`. -/
theorem isBiInvariantWordMetric_def (G : Type*) [Group G] [MetricSpace G] (S : Set G) :
    IsBiInvariantWordMetric G S =
      (IsNormalGeneratingSet S ∧ ∀ x y : G, dist x y = Group.wordDist S x y) := by
  rfl

variable {G : Type*} [Group G]

@[simp]
theorem isBiInvariantWordMetric_iff [MetricSpace G] {S : Set G} :
    IsBiInvariantWordMetric G S ↔
      IsNormalGeneratingSet S ∧ ∀ x y : G, dist x y = Group.wordDist S x y := by
  rfl

theorem IsBiInvariantWordMetric.isBiInvariantMetric [MetricSpace G] {S : Set G}
    (hW : IsBiInvariantWordMetric G S) : IsBiInvariantMetric G := by
  refine ⟨fun k g h ↦ ?_, fun k g h ↦ ?_⟩
  · rw [hW.2, hW.2, Group.wordDist_mul_left]
  · rw [hW.2, hW.2, (wordDist_biInvariant_iff_normal hW.1.1).mpr hW.1]

theorem IsBiInvariantWordMetric.norm_eq_wordLength [MetricSpace G] {S : Set G}
    (hW : IsBiInvariantWordMetric G S) (g : G) :
    biInvariantNorm g = (Group.wordLength S g : ℝ) := by
  rw [biInvariantNorm_def, dist_comm, hW.2, Group.wordDist_def, inv_one, one_mul]

theorem IsBiInvariantWordMetric.one_le_norm_of_ne_one [MetricSpace G] {S : Set G}
    (hW : IsBiInvariantWordMetric G S) {g : G} (hg : g ≠ 1) : 1 ≤ biInvariantNorm g := by
  rw [hW.norm_eq_wordLength]
  have hne : Group.wordLength S g ≠ 0 :=
    mt (Group.wordLength_eq_zero_iff (hW.1.1.closure_eq_top ▸ Subgroup.mem_top g)).mp hg
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne

theorem IsBiInvariantWordMetric.norm_le_one_of_mem [MetricSpace G] {S : Set G}
    (hW : IsBiInvariantWordMetric G S) {s : G} (hs : s ∈ S) : biInvariantNorm s ≤ 1 := by
  rw [hW.norm_eq_wordLength]
  exact_mod_cast Group.wordLength_le_one_of_mem hs

/-- Example : the commutator length on `[G, G]` is a conjugation-invariant norm
(invariant under conjugation by all elements of `G`). -/
theorem isConjInvariantNorm_commutatorLength :
    Group.IsConjInvariantNorm (fun g : _root_.commutator G ↦ (Group.commutatorLength g : ℝ)) := by
  refine ⟨by simp [Group.commutatorLength_one], fun g ↦ by simp [Group.commutatorLength_inv],
    fun g h ↦ ?_, fun g h ↦ ?_, fun g hg ↦ ?_⟩
  · dsimp only
    exact_mod_cast Group.commutatorLength_mul_le g h
  · dsimp only
    have hconj : h * g * h⁻¹ = Group.conjCommutator (h : G) g := by
      ext; simp [Group.coe_conjCommutator]
    rw [hconj, Group.commutatorLength_conj]
  · dsimp only
    have hne : Group.commutatorLength g ≠ 0 := mt Group.commutatorLength_eq_zero_iff.mp hg
    exact_mod_cast Nat.pos_of_ne_zero hne

omit [Group G] in
private theorem exists_upper_bound_on_finset (F : Finset G) (ν : G → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ F, ν c ≤ C := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun _ hc ↦ absurd hc (Finset.notMem_empty _)⟩
  | insert a s _ ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    refine ⟨max C (ν a), le_trans hC0 (le_max_left _ _), fun c hc ↦ ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hcs
    · exact le_max_right _ _
    · exact (hC c hcs).trans (le_max_left _ _)

/-- Example : if `S` is the union of finitely many conjugacy classes
generating `G`, then every conjugation-invariant norm `ν` on `G` is dominated by a constant
multiple of the word norm `‖·‖_S` (so the identity is Lipschitz from `‖·‖_S` to `ν`). -/
theorem maximal_wordNorm_dominates {F : Finset G} {S : Set G}
    (hSF : S = {s : G | ∃ c ∈ F, ∃ g : G, s = g * c * g⁻¹})
    (hS : IsNormalGeneratingSet S) {ν : G → ℝ} (hν : Group.IsConjInvariantNorm ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G, ν g ≤ C * (Group.wordLength S g : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := exists_upper_bound_on_finset F ν
  refine ⟨C, hC0, fun g ↦ ?_⟩
  have hg : g ∈ Submonoid.closure S := mem_submonoid_closure_of_symm hS.1 g
  rw [Group.wordLength_eq_setWordLength_of_symm hS.1.inv_eq]
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hg
  rw [← hlen, ← hw.2]
  have hbound : ∀ l : List G, (∀ s ∈ l, s ∈ S) → ν l.prod ≤ C * (l.length : ℝ) := by
    intro l
    induction l with
    | nil => intro _; simp [hν.map_one]
    | cons s t ih =>
      intro hl
      have hs : s ∈ S := hl s List.mem_cons_self
      rw [hSF] at hs
      rcases hs with ⟨c, hcF, a, rfl⟩
      have hνs : ν (a * c * a⁻¹) ≤ C := by
        rw [hν.map_conj]; exact hC c hcF
      have iht := ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
      simp only [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      calc ν (a * c * a⁻¹ * t.prod) ≤ ν (a * c * a⁻¹) + ν t.prod := hν.map_mul_le _ _
        _ ≤ C + C * (t.length : ℝ) := add_le_add hνs iht
        _ = C * ((t.length : ℝ) + 1) := by ring
  exact hbound w hw.1

end WordMetricBiInvariant

/-! ### 3. Antisymmetry, undistortedness, and Lipschitz predicates -/

section BasicPredicates

section GroupOnly

variable {G : Type*} [Group G]

/-- A function `f : G → ℝ` is antisymmetric if `f(g⁻¹) = -f(g)` for all `g : G`. -/
def IsAntisymmetric (f : G → ℝ) : Prop :=
  ∀ g : G, f g⁻¹ = -f g

/-- Definitional unfolding of `IsAntisymmetric`. -/
theorem isAntisymmetric_def (f : G → ℝ) :
    IsAntisymmetric f = ∀ g : G, f g⁻¹ = -f g := by rfl

@[simp]
theorem isAntisymmetric_iff {f : G → ℝ} :
    IsAntisymmetric f ↔ ∀ g : G, f g⁻¹ = -f g := by rfl

theorem IsAntisymmetric.map_one {f : G → ℝ} (hf : IsAntisymmetric f) : f 1 = 0 := by
  have h := hf 1
  rw [inv_one] at h
  linarith

/-- Remark (Section 1, L151–153): a function `f : G → ℝ` is antisymmetric and homogeneous
(`IsSemiHomogeneous`) if and only if `f (g ^ n) = n * f g` for all `g : G` and `n : ℤ`. -/
theorem isAntisymmetric_and_isSemiHomogeneous_iff_isPowerHomogeneous (f : G → ℝ) :
    (IsAntisymmetric f ∧ Group.IsSemiHomogeneous f) ↔ Group.IsPowerHomogeneous f := by
  constructor
  · rintro ⟨hanti, hhom⟩ g k
    cases k with
    | ofNat n =>
      simpa using hhom g n
    | negSucc n =>
      rw [zpow_negSucc, hanti, hhom g (n + 1)]
      push_cast
      ring
  · intro hpow
    exact ⟨fun g ↦ hpow.map_inv g, hpow.isSemiHomogeneous⟩

/-- An element `g : G` is undistorted with respect to `ν : G → ℝ` if there exists `C > 0` such
that `C * n ≤ ν (g ^ n)` for all `n : ℕ`. -/
def IsUndistorted (ν : G → ℝ) (g : G) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, C * (n : ℝ) ≤ ν (g ^ n)

/-- Definitional unfolding of `IsUndistorted`. -/
theorem isUndistorted_def (ν : G → ℝ) (g : G) :
    IsUndistorted ν g = ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, C * (n : ℝ) ≤ ν (g ^ n) := by rfl

@[simp]
theorem isUndistorted_iff {ν : G → ℝ} {g : G} :
    IsUndistorted ν g ↔ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, C * (n : ℝ) ≤ ν (g ^ n) := by rfl

end GroupOnly

section MetricOnly

variable {G : Type*} [MetricSpace G]

/-- A function `f : G → ℝ` on a metric group is Lipschitz if there exists `C > 0` such that
`|f g - f h| ≤ C * dist g h` for all `g, h : G`. -/
def IsLipschitzOnGroup (f : G → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ g h : G, |f g - f h| ≤ C * dist g h

/-- Definitional unfolding of `IsLipschitzOnGroup`. -/
theorem isLipschitzOnGroup_def (f : G → ℝ) :
    IsLipschitzOnGroup f = ∃ C : ℝ, 0 < C ∧ ∀ g h : G, |f g - f h| ≤ C * dist g h := by rfl

@[simp]
theorem isLipschitzOnGroup_iff {f : G → ℝ} :
    IsLipschitzOnGroup f ↔ ∃ C : ℝ, 0 < C ∧ ∀ g h : G, |f g - f h| ≤ C * dist g h := by rfl

/-- Equivalence between `IsLipschitzOnGroup` and Mathlib's `∃ K : NNReal, LipschitzWith K f`. -/
theorem isLipschitzOnGroup_iff_exists_lipschitzWith {f : G → ℝ} :
    IsLipschitzOnGroup f ↔ ∃ K : NNReal, LipschitzWith K f := by
  constructor
  · rintro ⟨C, hC, hf⟩
    refine ⟨(⟨C, hC.le⟩ : NNReal), LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Real.dist_eq]
    exact hf x y
  · rintro ⟨K, hK⟩
    refine ⟨(K : ℝ) + 1, by positivity, fun x y ↦ ?_⟩
    have h1 : |f x - f y| ≤ (K : ℝ) * dist x y := by
      simpa [Real.dist_eq] using hK.dist_le_mul x y
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

end MetricOnly

section TypeOnly

variable {G : Type*}

/-- A function `f : G → ℝ` is Lipschitz with respect to the norm `ν` if `∃ C > 0` with
`|f g| ≤ C * ν g` for all `g : G`. -/
def IsNormLipschitz (ν : G → ℝ) (f : G → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ g : G, |f g| ≤ C * ν g

/-- Definitional unfolding of `IsNormLipschitz`. -/
theorem isNormLipschitz_def (ν : G → ℝ) (f : G → ℝ) :
    IsNormLipschitz ν f = ∃ C : ℝ, 0 < C ∧ ∀ g : G, |f g| ≤ C * ν g := by rfl

@[simp]
theorem isNormLipschitz_iff {ν : G → ℝ} {f : G → ℝ} :
    IsNormLipschitz ν f ↔ ∃ C : ℝ, 0 < C ∧ ∀ g : G, |f g| ≤ C * ν g := by rfl

end TypeOnly

/-- Example : every quasimorphism satisfying `f 1 = 0` is a partial quasimorphism
relative to a bi-invariant word metric. -/
theorem isQuasimorphism_isPartialQuasimorphism_of_wordMetric {G : Type*} [Group G] [MetricSpace G]
    {S : Set G} (hW : IsBiInvariantWordMetric G S) {f : G → ℝ} (hf : Group.IsQuasimorphism f)
    (hf1 : f 1 = 0) :
    Group.IsPartialQuasimorphism (biInvariantNorm (G := G)) f := by
  obtain ⟨D, hD0, hD⟩ := Group.isQuasimorphism_iff.mp hf
  refine ⟨D + 1, by linarith, fun g h ↦ ?_⟩
  by_cases hg : g = 1
  · subst hg
    simp [hf1, min_eq_left (biInvariantNorm_nonneg h)]
  by_cases hh : h = 1
  · subst hh
    simp [hf1, min_eq_right (biInvariantNorm_nonneg g)]
  have h1 : (1 : ℝ) ≤ min (biInvariantNorm g) (biInvariantNorm h) :=
    le_min (hW.one_le_norm_of_ne_one hg) (hW.one_le_norm_of_ne_one hh)
  calc |f (g * h) - f g - f h| ≤ D := hD g h
    _ ≤ (D + 1) * 1 := by linarith
    _ ≤ (D + 1) * min (biInvariantNorm g) (biInvariantNorm h) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)

end BasicPredicates

/-! ### 4. Linear ultrafilters on `ℕ` -/

section LinearUltrafilter

/-- An ultrafilter `ω` on `ℕ` is linear if it is non-principal (`ω.IsFree`) and contains every
set of multiples `kℕ = {n : ℕ | k ∣ n}` for `k > 0`. -/
def IsLinearUltrafilter (ω : Ultrafilter ℕ) : Prop :=
  ω.IsFree ∧ ∀ k : ℕ, 0 < k → {n : ℕ | k ∣ n} ∈ (ω : Filter ℕ)

/-- Definitional unfolding of `IsLinearUltrafilter`. -/
theorem isLinearUltrafilter_def (ω : Ultrafilter ℕ) :
    IsLinearUltrafilter ω =
      (ω.IsFree ∧ ∀ k : ℕ, 0 < k → {n : ℕ | k ∣ n} ∈ (ω : Filter ℕ)) := by
  rfl

@[simp]
theorem isLinearUltrafilter_iff {ω : Ultrafilter ℕ} :
    IsLinearUltrafilter ω ↔ ω.IsFree ∧ ∀ k : ℕ, 0 < k → {n : ℕ | k ∣ n} ∈ (ω : Filter ℕ) := by
  rfl

private theorem exists_common_multiple_of_finset_divisors (t : Set (Set ℕ)) (ht_fin : t.Finite)
    (ht_sub : t ⊆ Set.range (fun k : {k : ℕ // 0 < k} ↦ {n : ℕ | k.1 ∣ n})) :
    ∃ M : ℕ, 0 < M ∧ ∀ s ∈ t, {n : ℕ | M ∣ n} ⊆ s := by
  classical
  have hfin : ∀ F : Finset (Set ℕ),
      (∀ s ∈ F, s ∈ Set.range (fun k : {k : ℕ // 0 < k} ↦ {n : ℕ | k.1 ∣ n})) →
      ∃ M : ℕ, 0 < M ∧ ∀ s ∈ F, {n : ℕ | M ∣ n} ⊆ s := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; exact ⟨1, Nat.one_pos, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | @insert a s _ ih =>
      intro hsub
      obtain ⟨M, hMpos, hMs⟩ := ih (fun b hb ↦ hsub b (Finset.mem_insert_of_mem hb))
      rcases hsub a (Finset.mem_insert_self a s) with ⟨⟨k, hkpos⟩, rfl⟩
      refine ⟨Nat.lcm k M, Nat.lcm_pos hkpos hMpos, fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · intro n hn; exact (Nat.dvd_lcm_left k M).trans hn
      · intro n hn; exact hMs b hbs ((Nat.dvd_lcm_right k M).trans hn)
  obtain ⟨M, hMpos, hMF⟩ := hfin ht_fin.toFinset (fun s hs ↦ ht_sub (ht_fin.mem_toFinset.mp hs))
  exact ⟨M, hMpos, fun s hs ↦ hMF s (ht_fin.mem_toFinset.mpr hs)⟩

/-- Section 2 (`\paragraph{Ultrafilters.}`, L408–418): linear non-principal ultrafilters on `ℕ`
exist (non-vacuity witness). -/
theorem exists_isLinearUltrafilter : ∃ ω : Ultrafilter ℕ, IsLinearUltrafilter ω := by
  let F : Filter ℕ :=
    Filter.generate (Set.range (fun k : {k : ℕ // 0 < k} ↦ {n : ℕ | k.1 ∣ n})) ⊓ Filter.atTop
  have hne : F.NeBot := by
    rw [Filter.inf_neBot_iff]
    intro U hU V hV
    rw [Filter.mem_generate_iff] at hU
    obtain ⟨t, ht_sub, ht_fin, ht_sInter⟩ := hU
    rw [Filter.mem_atTop_sets] at hV
    obtain ⟨N, hN⟩ := hV
    obtain ⟨M, hMpos, hMt⟩ := exists_common_multiple_of_finset_divisors t ht_fin ht_sub
    refine ⟨(N + 1) * M, ht_sInter (fun s hs ↦ hMt s hs ⟨N + 1, (mul_comm M (N + 1)).symm⟩),
      hN _ ?_⟩
    have h1 : N + 1 ≤ (N + 1) * M := Nat.le_mul_of_pos_right (N + 1) hMpos
    omega
  refine ⟨Ultrafilter.of F, ?_, ?_⟩
  · rw [Ultrafilter.isFree_nat_iff]
    exact (Ultrafilter.of_le F).trans inf_le_right
  · intro k hk
    have hmem : {n : ℕ | k ∣ n} ∈ F :=
      Filter.mem_inf_of_left
        (Filter.mem_generate_of_mem ⟨⟨k, hk⟩, rfl⟩)
    exact Ultrafilter.of_le F hmem

end LinearUltrafilter

/-! ### 5. The commutator trick (Lemma ) -/

section CommutatorTrick

variable {G : Type*} [Group G]

private theorem inv_commutator_is_conj_left (g y : G) :
    g⁻¹ * y⁻¹ * g * y = (g⁻¹ * y⁻¹) * ⁅g, y⁆ * (g⁻¹ * y⁻¹)⁻¹ := by
  rw [commutatorElement_def]
  group

private theorem list_prod_map_conj_inv (a : G) :
    ∀ w : List G, (w.map fun z ↦ a⁻¹ * z * a).prod = a⁻¹ * w.prod * a
  | [] => by simp
  | z :: t => by
    rw [List.map_cons, List.prod_cons, List.prod_cons, list_prod_map_conj_inv a t]
    group

/-- Lemma  (first factorization): for all `g, h : G` and `n : ℕ`,
`g ^ n * h ^ n = (g * h) ^ n * c.prod` for a list `c` of length `n - 1` whose entries are
conjugates of commutators `⁅g, xᵢ⁆`. -/
theorem commutator_trick_left (g h : G) :
    ∀ n : ℕ, ∃ c : List G, c.length = n - 1 ∧
      g ^ n * h ^ n = (g * h) ^ n * c.prod ∧
      ∀ z ∈ c, ∃ a x : G, z = a * ⁅g, x⁆ * a⁻¹
  | 0 => ⟨[], rfl, by simp, fun _ hz ↦ absurd hz List.not_mem_nil⟩
  | 1 => ⟨[], rfl, by simp, fun _ hz ↦ absurd hz List.not_mem_nil⟩
  | n + 2 => by
    obtain ⟨c, hlen, hprod, hconj⟩ := commutator_trick_left g h (n + 1)
    let c' : List G := c.map (fun z ↦ (g * h)⁻¹ * z * (g * h))
    let d : G := h⁻¹ * (g⁻¹ * (h ^ (n + 1))⁻¹ * g * h ^ (n + 1)) * h
    refine ⟨c' ++ [d], ?_, ?_, ?_⟩
    · simp [c', hlen]
    · have hmap : c'.prod = (g * h)⁻¹ * c.prod * (g * h) := list_prod_map_conj_inv (g * h) c
      rw [List.prod_append, List.prod_singleton, hmap]
      have hstep : g ^ (n + 2) * h ^ (n + 2) =
          (g ^ (n + 1) * h ^ (n + 1)) * ((h ^ (n + 1))⁻¹ * g * h ^ (n + 1) * h) := by
        rw [pow_succ g (n + 1), pow_succ h (n + 1)]
        group
      rw [hstep, hprod, pow_succ (g * h) (n + 1)]
      dsimp only [d]
      group
    · intro z hz
      rcases List.mem_append.mp hz with hz' | hzd
      · rcases List.mem_map.mp hz' with ⟨w, hw, rfl⟩
        obtain ⟨a, x, rfl⟩ := hconj w hw
        refine ⟨(g * h)⁻¹ * a, x, ?_⟩
        group
      · rw [List.mem_singleton.mp hzd]
        refine ⟨h⁻¹ * (g⁻¹ * (h ^ (n + 1))⁻¹), h ^ (n + 1), ?_⟩
        dsimp only [d]
        rw [inv_commutator_is_conj_left g (h ^ (n + 1))]
        group

/-- Lemma  (second factorization): for all `g, h : G` and `n : ℕ`,
`g ^ n * h ^ n = (g * h) ^ n * c.prod` for a list `c` of length `n - 1` whose entries are
conjugates of commutators `⁅h, xᵢ⁆`. -/
theorem commutator_trick_right (g h : G) :
    ∀ n : ℕ, ∃ c : List G, c.length = n - 1 ∧
      g ^ n * h ^ n = (g * h) ^ n * c.prod ∧
      ∀ z ∈ c, ∃ a x : G, z = a * ⁅h, x⁆ * a⁻¹
  | 0 => ⟨[], rfl, by simp, fun _ hz ↦ absurd hz List.not_mem_nil⟩
  | 1 => ⟨[], rfl, by simp, fun _ hz ↦ absurd hz List.not_mem_nil⟩
  | n + 2 => by
    obtain ⟨c, hlen, hprod, hconj⟩ := commutator_trick_right g h (n + 1)
    let d : G := ((g * h) ^ (n + 1))⁻¹ * (h⁻¹ * g ^ (n + 1) * h * (g ^ (n + 1))⁻¹) *
      (g * h) ^ (n + 1)
    refine ⟨d :: c, ?_, ?_, ?_⟩
    · simp [hlen]
    · rw [List.prod_cons]
      have hstep : g ^ (n + 2) * h ^ (n + 2) =
          (g * h) * (h⁻¹ * g ^ (n + 1) * h * (g ^ (n + 1))⁻¹) * (g ^ (n + 1) * h ^ (n + 1)) := by
        rw [pow_succ' g (n + 1), pow_succ' h (n + 1)]
        group
      rw [hstep, hprod, pow_succ' (g * h) (n + 1)]
      dsimp only [d]
      group
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hzc
      · refine ⟨((g * h) ^ (n + 1))⁻¹ * (h⁻¹ * g ^ (n + 1)), (g ^ (n + 1))⁻¹, ?_⟩
        dsimp only [d]
        rw [commutatorElement_def]
        group
      · exact hconj z hzc

/-- Lemma  (norm bound): for any conjugation-invariant norm `ν` on `G`,
`ν (((g * h) ^ n)⁻¹ * (g ^ n * h ^ n)) ≤ 2 * (n - 1 : ℕ) * min (ν g) (ν h)`. -/
theorem commutator_trick_norm_le {ν : G → ℝ} (hν : Group.IsConjInvariantNorm ν)
    (g h : G) (n : ℕ) :
    ν (((g * h) ^ n)⁻¹ * (g ^ n * h ^ n)) ≤ 2 * ((n - 1 : ℕ) : ℝ) * min (ν g) (ν h) := by
  have hlist : ∀ (u : G) (c : List G), (∀ z ∈ c, ∃ a x : G, z = a * ⁅u, x⁆ * a⁻¹) →
      ν c.prod ≤ 2 * (c.length : ℝ) * ν u := by
    intro u c hc
    induction c with
    | nil => simp [hν.map_one]
    | cons z t ih =>
      obtain ⟨a, x, rfl⟩ := hc z List.mem_cons_self
      have hcomm : ν (a * ⁅u, x⁆ * a⁻¹) ≤ 2 * ν u := by
        rw [hν.map_conj, commutatorElement_def]
        have hassoc : u * x * u⁻¹ * x⁻¹ = u * (x * u⁻¹ * x⁻¹) := by group
        calc ν (u * x * u⁻¹ * x⁻¹) = ν (u * (x * u⁻¹ * x⁻¹)) := by rw [hassoc]
          _ ≤ ν u + ν (x * u⁻¹ * x⁻¹) := hν.map_mul_le _ _
          _ = ν u + ν u⁻¹ := by rw [hν.map_conj]
          _ = ν u + ν u := by rw [hν.map_inv]
          _ = 2 * ν u := by ring
      have iht := ih (fun w hw ↦ hc w (List.mem_cons_of_mem _ hw))
      simp only [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      calc ν (a * ⁅u, x⁆ * a⁻¹ * t.prod)
          ≤ ν (a * ⁅u, x⁆ * a⁻¹) + ν t.prod := hν.map_mul_le _ _
        _ ≤ 2 * ν u + 2 * (t.length : ℝ) * ν u := add_le_add hcomm iht
        _ = 2 * ((t.length : ℝ) + 1) * ν u := by ring
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · obtain ⟨c, hlen, hprod, hconj⟩ := commutator_trick_left g h n
    have heq : ((g * h) ^ n)⁻¹ * (g ^ n * h ^ n) = c.prod := by
      rw [hprod, inv_mul_cancel_left]
    rw [heq, ← hlen]
    exact hlist g c hconj
  · obtain ⟨c, hlen, hprod, hconj⟩ := commutator_trick_right g h n
    have heq : ((g * h) ^ n)⁻¹ * (g ^ n * h ^ n) = c.prod := by
      rw [hprod, inv_mul_cancel_left]
    rw [heq, ← hlen]
    exact hlist h c hconj

/-- Distance form of Lemma  for a bi-invariant metric on `G`:
`dist (g ^ n * h ^ n) ((g * h) ^ n) ≤ 2 * (n - 1 : ℕ) * min ‖g‖ ‖h‖`. -/
theorem commutator_trick_dist_le [MetricSpace G] (hbi : IsBiInvariantMetric G)
    (g h : G) (n : ℕ) :
    dist (g ^ n * h ^ n) ((g * h) ^ n) ≤
      2 * ((n - 1 : ℕ) : ℝ) * min (biInvariantNorm g) (biInvariantNorm h) := by
  rw [dist_comm, hbi.dist_eq_norm_inv_mul]
  exact commutator_trick_norm_le hbi.isConjInvariantNorm g h n

end CommutatorTrick

/-! ### 6. Standard bi-invariant word metric on `Multiplicative ℤ` -/

section IntWordMetric

/-- `Group.intSymmetricGenSet` is a normal symmetric generating set of `Multiplicative ℤ`. -/
theorem isNormalGeneratingSet_intSymmetricGenSet :
    IsNormalGeneratingSet Group.intSymmetricGenSet := by
  refine ⟨Group.isSymmetricGeneratingSet_intSymmetricGenSet, fun g s hs ↦ ?_⟩
  have hcomm : g⁻¹ * s * g = s := by
    rw [mul_comm g⁻¹ s, mul_assoc, inv_mul_cancel, mul_one]
  rwa [hcomm]

/-- On `Multiplicative ℤ`, the word length with respect to `{±1}` equals `|toAdd x|`. -/
theorem wordLength_intSymmetricGenSet (x : Multiplicative ℤ) :
    Group.wordLength Group.intSymmetricGenSet x = (Multiplicative.toAdd x).natAbs := by
  have hle : ∀ n : ℕ,
      Group.wordLength Group.intSymmetricGenSet (Multiplicative.ofAdd (n : ℤ)) ≤ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hmul : Multiplicative.ofAdd ((n + 1 : ℕ) : ℤ) =
          Multiplicative.ofAdd (n : ℤ) * Multiplicative.ofAdd (1 : ℤ) := by
        rw [← ofAdd_add]; push_cast; rfl
      rw [hmul]
      have h1 : Group.wordLength Group.intSymmetricGenSet (Multiplicative.ofAdd (1 : ℤ)) ≤ 1 :=
        Group.wordLength_le_one_of_mem (Group.mem_intSymmetricGenSet.mpr (Or.inl rfl))
      exact (Group.wordLength_mul_le
        Group.isSymmetricGeneratingSet_intSymmetricGenSet.closure_eq_top _ _).trans
        (Nat.add_le_add ih h1)
  have hupper : Group.wordLength Group.intSymmetricGenSet x ≤ (Multiplicative.toAdd x).natAbs := by
    set k : ℤ := Multiplicative.toAdd x
    have hx : x = Multiplicative.ofAdd k := rfl
    rw [hx]
    cases k with
    | ofNat n => simpa using hle n
    | negSucc n =>
      have hinv : Multiplicative.ofAdd (Int.negSucc n) =
          (Multiplicative.ofAdd ((n + 1 : ℕ) : ℤ))⁻¹ := by
        rw [← ofAdd_neg]; rfl
      rw [hinv, Group.wordLength_inv]
      simpa using hle (n + 1)
  have hlower : (Multiplicative.toAdd x).natAbs ≤ Group.wordLength Group.intSymmetricGenSet x := by
    rw [Group.wordLength_eq_setWordLength_of_symm
      Group.isSymmetricGeneratingSet_intSymmetricGenSet.inv_eq]
    have hx : x ∈ Submonoid.closure Group.intSymmetricGenSet :=
      mem_submonoid_closure_of_symm Group.isSymmetricGeneratingSet_intSymmetricGenSet x
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hx
    have hprod : w.prod = x := hw.2
    rw [← hlen, ← hprod]
    have hw1 := hw.1
    clear hlen hprod hw hx
    induction w with
    | nil => simp
    | cons s t ih =>
      have hs := Group.mem_intSymmetricGenSet.mp (hw1 s List.mem_cons_self)
      have iht := ih (fun a ha ↦ hw1 a (List.mem_cons_of_mem _ ha))
      simp only [List.prod_cons, List.length_cons, toAdd_mul]
      rcases hs with rfl | rfl <;> simp only [toAdd_ofAdd] <;> omega
  exact le_antisymm hupper hlower

/-- Distance formula on `Multiplicative ℤ` equipped with its canonical metric. -/
theorem dist_multiplicative_int (x y : Multiplicative ℤ) :
    dist x y = |((Multiplicative.toAdd x : ℤ) : ℝ) - ((Multiplicative.toAdd y : ℤ) : ℝ)| := by
  change dist (Multiplicative.toAdd x) (Multiplicative.toAdd y) = _
  rw [Int.dist_eq]

/-- Norm formula on `Multiplicative ℤ` equipped with its canonical metric. -/
theorem biInvariantNorm_multiplicative_int (x : Multiplicative ℤ) :
    biInvariantNorm x = |((Multiplicative.toAdd x : ℤ) : ℝ)| := by
  rw [biInvariantNorm_def, dist_multiplicative_int]
  simp

/-- The canonical `MetricSpace (Multiplicative ℤ)` is a bi-invariant word metric with generating
set `Group.intSymmetricGenSet`. -/
theorem isBiInvariantWordMetric_multiplicative_int :
    IsBiInvariantWordMetric (Multiplicative ℤ) Group.intSymmetricGenSet := by
  refine ⟨isNormalGeneratingSet_intSymmetricGenSet, fun x y ↦ ?_⟩
  rw [dist_multiplicative_int, Group.wordDist_def, wordLength_intSymmetricGenSet,
    toAdd_mul, toAdd_inv]
  have habs : ((Multiplicative.toAdd x : ℤ) : ℝ) - ((Multiplicative.toAdd y : ℤ) : ℝ) =
      -((-Multiplicative.toAdd x + Multiplicative.toAdd y : ℤ) : ℝ) := by
    push_cast; ring
  rw [habs, abs_neg, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

end IntWordMetric

end Papers.arxiv_2204_09373
