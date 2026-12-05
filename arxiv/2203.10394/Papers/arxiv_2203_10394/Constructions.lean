module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Achigar, "Abstract entropy and
   expansiveness", arXiv:2203.10394, https://arxiv.org/abs/2203.10394, DOI:
   https://doi.org/10.1016/j.bulsci.2026.103933. Original paper copyright (c) 2027 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10394.AbstractEntropy
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Products, Direct Limits, Coproducts, and $f$-Products of Entropy Spaces

Formalization of Mauricio Achigar's *Abstract entropy and expansiveness* (`arXiv:2203.10394`),
Section 2.6: finite product entropy spaces, direct limits,
coproducts, and binary/$f$-products, all in `namespace Papers.arxiv_2203_10394`.

Errata witnesses:
1. : `exists_directLimit_eqQuot_meet_illDefined` shows literal-equality
   quotients need strict meet preservation on non-antisymmetric preorders; `DirectLimit` uses
   cover-equivalence quotienting and `StrictDirectLimit` recovers the literal quotient under
   `IsStrictMeetFamily`.
2. : `exists_coprodCover_not_closed_under_meet_without_idem` shows
   `HasIdemCoverOne` is needed for pointwise meet closure on non-antisymmetric unital preorders.
-/

public section

open Filter Function
open scoped ENNReal Topology

namespace Papers.arxiv_2203_10394

/-! ### Finite Products of Entropy Spaces -/

section FiniteProducts

private lemma iterMeet_map_eq {A B : Type*} [CoverMeet A] [CoverMeet B] (p : A → B)
    (hp : ∀ x y, p (x ⊓ᶜ y) = p x ⊓ᶜ p y) (f : ℕ → A) (n m : ℕ) :
    p (iterMeet f n m) = iterMeet (fun k ↦ p (f k)) n m := by
  by_cases h : n ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show n + (d + 1) = (n + d) + 1 by omega, iterMeet_succ_right f (by omega),
        iterMeet_succ_right _ (by omega), hp, ih (Nat.le_add_right n d)]
  · rw [iterMeet_of_le f (le_of_not_ge h), iterMeet_of_le _ (le_of_not_ge h)]

/-- Product cover space $\prod_{i \in I} \mathscr{C}_i$. -/
@[ext] structure ProdCover {I : Type*} (C : I → Type*) where
  /-- Coordinate family of covers. -/
  val : ∀ i : I, C i

namespace ProdCover
variable {I : Type*} {C : I → Type*}
instance [∀ i, LE (C i)] : LE (ProdCover C) where le α β := ∀ i : I, α.val i ≤ β.val i
@[simp, grind =] theorem le_iff [∀ i, LE (C i)] {α β : ProdCover C} :
    α ≤ β ↔ ∀ i : I, α.val i ≤ β.val i := Iff.rfl
instance [∀ i, Preorder (C i)] : Preorder (ProdCover C) where
  le := (· ≤ ·); le_refl _ _ := le_rfl; le_trans _ _ _ h₁ h₂ i := (h₁ i).trans (h₂ i)
instance [∀ i, PartialOrder (C i)] : PartialOrder (ProdCover C) where
  le_antisymm _ _ h₁ h₂ := ProdCover.ext (funext fun i ↦ le_antisymm (h₁ i) (h₂ i))
@[grind =] theorem coverEquiv_iff [∀ i, LE (C i)] {α β : ProdCover C} :
    α ≈ᶜ β ↔ ∀ i : I, α.val i ≈ᶜ β.val i :=
  ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
instance [∀ i, CoverMeet (C i)] : CoverMeet (ProdCover C) where
  coverMeet α β := ⟨fun i ↦ α.val i ⊓ᶜ β.val i⟩
@[simp, grind =] theorem meet_val [∀ i, CoverMeet (C i)] (α β : ProdCover C) (i : I) :
    (α ⊓ᶜ β).val i = α.val i ⊓ᶜ β.val i := rfl
instance [∀ i, CoverOne (C i)] : CoverOne (ProdCover C) where coverOne := ⟨fun _ ↦ 𝟙ᶜ⟩
@[simp, grind =] theorem one_val [∀ i, CoverOne (C i)] (i : I) :
    (𝟙ᶜ : ProdCover C).val i = 𝟙ᶜ := rfl
section CoverInstances
variable [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)]
instance [∀ i, IsCoverSpace (C i)] : IsCoverSpace (ProdCover C) where
  nonempty := ⟨⟨fun i ↦ Classical.choice (IsCoverSpace.nonempty (C := C i))⟩⟩
  meet_assoc _ _ _ := ProdCover.ext (funext fun _ ↦ IsCoverSpace.meet_assoc _ _ _)
  meet_le_left _ _ _ := IsCoverSpace.meet_le_left _ _
  meet_le_right _ _ _ := IsCoverSpace.meet_le_right _ _
  meet_mono ha hb i := IsCoverSpace.meet_mono (ha i) (hb i)
instance [∀ i, IsCommCoverSpace (C i)] : IsCommCoverSpace (ProdCover C) where
  meet_comm _ _ := coverEquiv_iff.mpr fun _ ↦ IsCommCoverSpace.meet_comm _ _
instance [∀ i, IsMeetCoverSpace (C i)] : IsMeetCoverSpace (ProdCover C) where
  le_meet h₁ h₂ i := IsMeetCoverSpace.le_meet (h₁ i) (h₂ i)
instance [∀ i, CoverOne (C i)] [∀ i, IsUnitalCoverSpace (C i)] :
    IsUnitalCoverSpace (ProdCover C) where
  one_meet _ := coverEquiv_iff.mpr fun _ ↦ IsUnitalCoverSpace.one_meet _
  meet_one _ := coverEquiv_iff.mpr fun _ ↦ IsUnitalCoverSpace.meet_one _
end CoverInstances
instance [∀ i, CoverMeet (C i)] [∀ i, CoverOne (C i)] [∀ i, HasIdemCoverOne (C i)] :
    HasIdemCoverOne (ProdCover C) where
  one_meet_one := ProdCover.ext (funext fun i ↦ HasIdemCoverOne.one_meet_one (C := C i))
/-- Canonical projection `ProdCover C → C i`. -/
def proj (i : I) (α : ProdCover C) : C i := α.val i
theorem proj_def (i : I) : proj (C := C) i = fun α ↦ α.val i := by rfl
@[simp, grind =] theorem proj_apply (i : I) (α : ProdCover C) : proj i α = α.val i := by rfl
/-- Induced product map `∏ᵢ λᵢ`. -/
def map (lam : ∀ i : I, C i → C i) (α : ProdCover C) : ProdCover C := ⟨fun i ↦ lam i (α.val i)⟩
theorem map_def (lam : ∀ i : I, C i → C i) : map lam = fun α ↦ ⟨fun i ↦ lam i (α.val i)⟩ := by rfl
@[simp, grind =] theorem map_val (lam : ∀ i : I, C i → C i) (α : ProdCover C) (i : I) :
    (map lam α).val i = lam i (α.val i) := by rfl
/-- Induced product permutation from a family of permutations. -/
def mapEquiv (e : ∀ i : I, Equiv.Perm (C i)) : Equiv.Perm (ProdCover C) where
  toFun := map fun i ↦ e i; invFun := map fun i ↦ (e i).symm
  left_inv α := ProdCover.ext (funext fun i ↦ (e i).symm_apply_apply (α.val i))
  right_inv α := ProdCover.ext (funext fun i ↦ (e i).apply_symm_apply (α.val i))
@[simp] theorem mapEquiv_apply (e : ∀ i : I, Equiv.Perm (C i)) (α : ProdCover C) :
    mapEquiv e α = map (fun i ↦ e i) α := by rfl
@[simp] theorem mapEquiv_symm_apply (e : ∀ i : I, Equiv.Perm (C i)) (α : ProdCover C) :
    (mapEquiv e).symm α = map (fun i ↦ (e i).symm) α := by rfl
@[simp] theorem map_iterate_val (lam : ∀ i : I, C i → C i) (α : ProdCover C) (k : ℕ) (i : I) :
    ((map lam)^[k] α).val i = (lam i)^[k] (α.val i) :=
  Function.Semiconj.iterate_right (f := fun β : ProdCover C ↦ β.val i) (fun _ ↦ rfl) k α
theorem iterMeet_val [∀ i, CoverMeet (C i)] (f : ℕ → ProdCover C) (n m : ℕ) (i : I) :
    (iterMeet f n m).val i = iterMeet (fun k ↦ (f k).val i) n m :=
  iterMeet_map_eq (fun α : ProdCover C ↦ α.val i) (fun _ _ ↦ rfl) f n m
@[simp] theorem dynCover_map_val [∀ i, CoverMeet (C i)] (lam : ∀ i : I, C i → C i)
    (α : ProdCover C) (n m : ℕ) (i : I) :
    (dynCover (map lam) α n m).val i = dynCover (lam i) (α.val i) n m := by
  rw [dynCover_def, dynCover_def, iterMeet_val]; congr 1; funext k; exact map_iterate_val lam α k i
end ProdCover

/-- Product entropy $h((\alpha_i)) = \sum_{i \in I} h_i(\alpha_i)$. -/
noncomputable def prodEntropy {I : Type*} [Fintype I] {C : I → Type*} (h : ∀ i : I, C i → ℝ≥0∞)
    (α : ProdCover C) : ℝ≥0∞ := ∑ i : I, h i (α.val i)
theorem prodEntropy_def {I : Type*} [Fintype I] {C : I → Type*} (h : ∀ i : I, C i → ℝ≥0∞) :
    prodEntropy h = fun α ↦ ∑ i : I, h i (α.val i) := by rfl
@[simp, grind =] theorem prodEntropy_apply {I : Type*} [Fintype I] {C : I → Type*}
    (h : ∀ i : I, C i → ℝ≥0∞) (α : ProdCover C) :
    prodEntropy h α = ∑ i : I, h i (α.val i) := by rfl

section ProdEntropyProps
variable {I : Type*} {C : I → Type*}
instance isEntropyFn_prodEntropy [Fintype I] [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)]
    (h : ∀ i : I, C i → ℝ≥0∞) [∀ i, IsEntropyFn (h i)] : IsEntropyFn (prodEntropy h) where
  anti hab := Finset.sum_le_sum fun i _ ↦ IsEntropyFn.anti (hab i)
  meet_add_le α β := by
    simp only [prodEntropy_apply, ProdCover.meet_val, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ IsEntropyFn.meet_add_le (α.val i) (β.val i)
theorem isUnitalEntropyFn_prodEntropy [Fintype I] [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)]
    [∀ i, CoverOne (C i)] {h : ∀ i : I, C i → ℝ≥0∞} (hh : ∀ i, IsUnitalEntropyFn (h i)) :
    IsUnitalEntropyFn (prodEntropy h) :=
  have _ : ∀ i, IsEntropyFn (h i) := fun i ↦ (hh i).1
  ⟨inferInstance, by simp [prodEntropy_apply, fun i ↦ (hh i).2]⟩
theorem isFiniteEntropy_prodEntropy [Fintype I] {h : ∀ i : I, C i → ℝ≥0∞}
    (hfin : ∀ i, IsFiniteEntropy (h i)) : IsFiniteEntropy (prodEntropy h) := fun α ↦
  ENNReal.sum_lt_top.mpr fun i _ ↦ hfin i (α.val i)
/-- Canonical projections `ProdCover.proj i` are lower morphisms. -/
theorem ProdCover.isLowerMorphism_proj [Fintype I] [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)]
    (h : ∀ i : I, C i → ℝ≥0∞) (i : I) :
    IsLowerMorphism (prodEntropy h) (h i) (ProdCover.proj i) :=
  ⟨fun _ _ hab ↦ hab i, fun _ _ ↦ coverEquiv_rfl, fun α ↦
    Finset.single_le_sum (f := fun j ↦ h j (α.val j)) (fun _ _ ↦ bot_le) (Finset.mem_univ i)⟩
/-- Preservation of monotonicity, unitality, and all 8 morphism classes by `ProdCover.map`. -/
theorem ProdCover.monotone_map [∀ i, Preorder (C i)] {lam : ∀ i : I, C i → C i}
    (hlam : ∀ i, Monotone (lam i)) : Monotone (ProdCover.map lam) := fun _ _ hab i ↦ hlam i (hab i)
theorem ProdCover.isUnitalCoverMap_map [∀ i, CoverOne (C i)] {lam : ∀ i : I, C i → C i}
    (hlam : ∀ i, IsUnitalCoverMap (lam i)) : IsUnitalCoverMap (ProdCover.map lam) :=
  ProdCover.ext (funext fun i ↦ hlam i)
theorem ProdCover.isCoverMorphism_map [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)]
    {lam : ∀ i : I, C i → C i} (hlam : ∀ i, IsCoverMorphism (lam i)) :
    IsCoverMorphism (ProdCover.map lam) :=
  ⟨monotone_map fun i ↦ (hlam i).1, fun _ _ ↦ coverEquiv_iff.mpr fun i ↦ (hlam i).2 _ _⟩
section ProdMapClasses
variable [Fintype I] [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)] {h : ∀ i : I, C i → ℝ≥0∞}
  {lam : ∀ i : I, C i → C i}
theorem ProdCover.isLowerMap_map (hlam : ∀ i, IsLowerMap (h i) (h i) (lam i)) :
    IsLowerMap (prodEntropy h) (prodEntropy h) (ProdCover.map lam) :=
  ⟨monotone_map fun i ↦ (hlam i).1, fun _ _ i ↦ (hlam i).2.1 _ _,
    fun _ ↦ Finset.sum_le_sum fun i _ ↦ (hlam i).2.2 _⟩
theorem ProdCover.isLowerMorphism_map (hlam : ∀ i, IsLowerMorphism (h i) (h i) (lam i)) :
    IsLowerMorphism (prodEntropy h) (prodEntropy h) (ProdCover.map lam) :=
  let hc := isCoverMorphism_map fun i ↦ (hlam i).toIsCoverMorphism
  ⟨hc.1, hc.2, fun _ ↦ Finset.sum_le_sum fun i _ ↦ (hlam i).2.2 _⟩
theorem ProdCover.isUpperMap_map (hlam : ∀ i, IsUpperMap (h i) (h i) (lam i)) :
    IsUpperMap (prodEntropy h) (prodEntropy h) (ProdCover.map lam) :=
  ⟨monotone_map fun i ↦ (hlam i).1, fun _ _ i ↦ (hlam i).2.1 _ _,
    fun _ ↦ Finset.sum_le_sum fun i _ ↦ (hlam i).2.2 _⟩
theorem ProdCover.isUpperMorphism_map (hlam : ∀ i, IsUpperMorphism (h i) (h i) (lam i)) :
    IsUpperMorphism (prodEntropy h) (prodEntropy h) (ProdCover.map lam) :=
  let hc := isCoverMorphism_map fun i ↦ (hlam i).toIsCoverMorphism
  ⟨hc.1, hc.2, fun _ ↦ Finset.sum_le_sum fun i _ ↦ (hlam i).2.2 _⟩
theorem ProdCover.isEntropyHom_map (hlam : ∀ i, IsEntropyHom (h i) (h i) (lam i)) :
    IsEntropyHom (prodEntropy h) (prodEntropy h) (ProdCover.map lam) :=
  let hc := isCoverMorphism_map fun i ↦ (hlam i).toIsCoverMorphism
  ⟨hc.1, hc.2, fun _ ↦ Finset.sum_congr rfl fun i _ ↦ (hlam i).2.2 _⟩
theorem ProdCover.isEntropyIso_mapEquiv {e : ∀ i : I, Equiv.Perm (C i)}
    (he : ∀ i, IsEntropyIso (h i) (h i) (e i)) :
    IsEntropyIso (prodEntropy h) (prodEntropy h) (ProdCover.mapEquiv e) :=
  ⟨isEntropyHom_map fun i ↦ (he i).1, isEntropyHom_map fun i ↦ (he i).2⟩
end ProdMapClasses

private lemma finset_sum_iSup_le_iSup_prodCover {J : Type*} {D : J → Type*} [∀ j, Nonempty (D j)]
    (s : Finset J) (g : ∀ j : J, D j → ℝ≥0∞) :
    ∑ j ∈ s, (⨆ α : D j, g j α) ≤ ⨆ α : ProdCover D, ∑ j ∈ s, g j (α.val j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    have _ : Nonempty (ProdCover D) := ⟨⟨fun _ ↦ Classical.choice inferInstance⟩⟩
    rw [Finset.sum_insert hjs]; refine (add_le_add_right ih _).trans ?_
    rw [ENNReal.iSup_add]; refine iSup_le fun x ↦ ?_
    rw [ENNReal.add_iSup]; refine iSup_le fun α ↦ ?_
    let β : ProdCover D := ⟨Function.update α.val j x⟩
    have hsum : ∑ k ∈ insert j s, g k (β.val k) = g j x + ∑ k ∈ s, g k (α.val k) := by
      rw [Finset.sum_insert hjs]; congr 1; · simp [β]
      · exact Finset.sum_congr rfl fun k hk ↦ by
          simp [β, Function.update_of_ne (show k ≠ j from fun h ↦ hjs (h ▸ hk))]
    exact hsum ▸ le_iSup (fun γ : ProdCover D ↦ ∑ k ∈ insert j s, g k (γ.val k)) β

/-- Relative entropy upper bound on a finite product. -/
theorem relEntropy_prodCover_map_le [Fintype I] [∀ i, CoverMeet (C i)]
    (h : ∀ i : I, C i → ℝ≥0∞) (lam : ∀ i : I, C i → C i) (α : ProdCover C) :
    relEntropy (prodEntropy h) (ProdCover.map lam) α ≤
      ∑ i : I, relEntropy (h i) (lam i) (α.val i) := by
  simp only [relEntropy_def, prodEntropy_apply, ProdCover.dynCover_map_val, ENNReal.sum_div]
  exact limsup_finset_sum_le Filter.atTop Finset.univ _
/-- Relative entropy additivity on a finite product of lower maps. -/
theorem relEntropy_prodCover_map_eq [Fintype I] [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)]
    [∀ i, IsCoverSpace (C i)] {h : ∀ i : I, C i → ℝ≥0∞} [∀ i, IsEntropyFn (h i)]
    {lam : ∀ i : I, C i → C i} (hlam : ∀ i, IsLowerMap (h i) (h i) (lam i)) (α : ProdCover C) :
    relEntropy (prodEntropy h) (ProdCover.map lam) α =
      ∑ i : I, relEntropy (h i) (lam i) (α.val i) := by
  classical
  have ht : ∀ s : Finset I, Tendsto (fun n ↦ ∑ i ∈ s,
      h i (dynCover (lam i) (α.val i) 0 (n - 1)) / (n : ℝ≥0∞)) atTop
      (𝓝 (∑ i ∈ s, relEntropy (h i) (lam i) (α.val i))) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hjs ih =>
      simp only [Finset.sum_insert hjs]
      exact (tendsto_relEntropy_of_isLowerMap (hlam j) (α.val j)).add ih
  rw [relEntropy_def, show (fun n : ℕ ↦ prodEntropy h (dynCover (ProdCover.map lam) α 0 (n - 1)) /
      (n : ℝ≥0∞)) = fun n : ℕ ↦ ∑ i : I, h i (dynCover (lam i) (α.val i) 0 (n - 1)) / (n : ℝ≥0∞)
    from funext fun n ↦ by simp [prodEntropy_apply, ProdCover.dynCover_map_val, ENNReal.sum_div],
    (ht Finset.univ).limsup_eq]
/-- Product entropy upper bound. -/
theorem abstractEntropy_prodCover_map_le [Fintype I] [∀ i, CoverMeet (C i)]
    (h : ∀ i : I, C i → ℝ≥0∞) (lam : ∀ i : I, C i → C i) :
    abstractEntropy (prodEntropy h) (ProdCover.map lam) ≤
      ∑ i : I, abstractEntropy (h i) (lam i) := by
  rw [abstractEntropy_def]; exact iSup_le fun α ↦ (relEntropy_prodCover_map_le h lam α).trans
    (Finset.sum_le_sum fun i _ ↦ relEntropy_le_abstractEntropy (h i) (lam i) (α.val i))
/-- Product entropy equality for lower maps. -/
theorem abstractEntropy_prodCover_map_eq [Fintype I] [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)]
    [∀ i, IsCoverSpace (C i)] {h : ∀ i : I, C i → ℝ≥0∞} [∀ i, IsEntropyFn (h i)]
    {lam : ∀ i : I, C i → C i} (hlam : ∀ i, IsLowerMap (h i) (h i) (lam i)) :
    abstractEntropy (prodEntropy h) (ProdCover.map lam) =
      ∑ i : I, abstractEntropy (h i) (lam i) := by
  refine le_antisymm (abstractEntropy_prodCover_map_le h lam) ?_
  have _ : ∀ i, Nonempty (C i) := fun i ↦ IsCoverSpace.nonempty (C := C i)
  refine (le_of_eq (by simp only [abstractEntropy_def])).trans
    ((finset_sum_iSup_le_iSup_prodCover Finset.univ fun i α ↦ relEntropy (h i) (lam i) α).trans ?_)
  rw [abstractEntropy_def]
  exact le_of_eq (iSup_congr fun α ↦ (relEntropy_prodCover_map_eq hlam α).symm)
end ProdEntropyProps
end FiniteProducts

/-! ### Direct Limits of Entropy Spaces -/

section DirectLimits
section DirectFamilyDefs
variable {I : Type*} [Preorder I] {C : I → Type*}
/-- A coherent family of transition maps. -/
@[expose] def IsCoherentFamily (φ : ∀ ⦃i j : I⦄, i ≤ j → C i → C j) : Prop :=
  ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (α : C i), φ hjk (φ hij α) = φ (hij.trans hjk) α
/-- Every transition map `φ hij` in a directed family is monotone. -/
@[expose] def IsMonotoneFamily [∀ i, Preorder (C i)] (φ : ∀ ⦃i j : I⦄, i ≤ j → C i → C j) : Prop :=
  ∀ ⦃i j : I⦄ (hij : i ≤ j), Monotone (φ hij)
/-- Every transition map `φ hij` in a directed family is a cover morphism. -/
@[expose] def IsCoverMorphismFamily [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)]
    (φ : ∀ ⦃i j : I⦄, i ≤ j → C i → C j) : Prop :=
  ∀ ⦃i j : I⦄ (hij : i ≤ j), IsCoverMorphism (φ hij)
/-- Every transition map `φ hij` is monotone and strictly preserves binary meets. -/
@[expose] def IsStrictMeetFamily [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)]
    (φ : ∀ ⦃i j : I⦄, i ≤ j → C i → C j) : Prop :=
  (∀ ⦃i j : I⦄ (hij : i ≤ j), Monotone (φ hij)) ∧
  (∀ ⦃i j : I⦄ (hij : i ≤ j) (α β : C i), φ hij (α ⊓ᶜ β) = φ hij α ⊓ᶜ φ hij β)
/-- Compatibility of a family of endomaps `lam` with transition maps `φ`. -/
def IsCompatibleFamily (φ : ∀ ⦃i j : I⦄, i ≤ j → C i → C j) (lam : ∀ i : I, C i → C i) : Prop :=
  ∀ ⦃i j : I⦄ (hij : i ≤ j) (α : C i), φ hij (lam i α) = lam j (φ hij α)
@[grind =] theorem isCompatibleFamily_iff {φ : ∀ ⦃i j : I⦄, i ≤ j → C i → C j}
    {lam : ∀ i : I, C i → C i} : IsCompatibleFamily φ lam ↔
      ∀ ⦃i j : I⦄ (hij : i ≤ j) (α : C i), φ hij (lam i α) = lam j (φ hij α) := by rfl
theorem IsCompatibleFamily.symm_perm {φ : ∀ ⦃i j : I⦄, i ≤ j → C i → C j}
    {e : ∀ i : I, Equiv.Perm (C i)} (hcomp : IsCompatibleFamily φ fun i ↦ e i) :
    IsCompatibleFamily φ fun i ↦ (e i).symm := fun _ _ hij α ↦ (e _).injective (by
  have h := hcomp hij ((e _).symm α); simp only [Equiv.apply_symm_apply] at h ⊢; exact h.symm)
end DirectFamilyDefs
/-- A coherent family of cover morphisms indexed by a preordered set `I`. -/
structure DirectedCoverFamily (I : Type*) [Preorder I] (C : I → Type*)
    [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)] where
  /-- Transition maps along the preorder `I`. -/
  map : ∀ ⦃i j : I⦄, i ≤ j → C i → C j
  /-- Functorial composition law for transition maps. -/
  coherent : IsCoherentFamily map
  /-- Cover-morphism property of each transition map. -/
  coverMorphism : IsCoverMorphismFamily map
/-- A coherent family of monotone maps strictly preserving binary meets. -/
structure StrictDirectedCoverFamily (I : Type*) [Preorder I] (C : I → Type*)
    [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)] where
  /-- Transition maps along the preorder `I`. -/
  map : ∀ ⦃i j : I⦄, i ≤ j → C i → C j
  /-- Functorial composition law for transition maps. -/
  coherent : IsCoherentFamily map
  /-- Monotonicity and strict meet preservation of each transition map. -/
  strictMeet : IsStrictMeetFamily map
section DirectFamilyHelpers
variable {I : Type*} [Preorder I] {C : I → Type*} [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)]
theorem DirectedCoverFamily.mono (D : DirectedCoverFamily I C) : IsMonotoneFamily D.map :=
  fun _ _ hij ↦ (D.coverMorphism hij).1
/-- View a `StrictDirectedCoverFamily` as a `DirectedCoverFamily`. -/
def StrictDirectedCoverFamily.toDirectedCoverFamily (D : StrictDirectedCoverFamily I C) :
    DirectedCoverFamily I C :=
  ⟨D.map, D.coherent, fun _ _ hij ↦
    ⟨D.strictMeet.1 hij, fun α β ↦ (D.strictMeet.2 hij α β) ▸ coverEquiv_rfl⟩⟩
end DirectFamilyHelpers
section CoherentHelpers
variable {I : Type*} [Preorder I] {C : I → Type*} {φ : ∀ ⦃i j : I⦄, i ≤ j → C i → C j}
private lemma coherent_le [∀ i, Preorder (C i)] (hcoh : IsCoherentFamily φ)
    (hmono : IsMonotoneFamily φ) {i j k m : I} {hik : i ≤ k} {hjk : j ≤ k} (hkm : k ≤ m)
    {α : C i} {β : C j} (h : φ hik α ≤ φ hjk β) : φ (hik.trans hkm) α ≤ φ (hjk.trans hkm) β := by
  rw [← hcoh hik hkm, ← hcoh hjk hkm]; exact hmono hkm h
private lemma coherent_equiv [∀ i, Preorder (C i)] (hcoh : IsCoherentFamily φ)
    (hmono : IsMonotoneFamily φ) {i j k m : I} {hik : i ≤ k} {hjk : j ≤ k} (hkm : k ≤ m)
    {α : C i} {β : C j} (h : φ hik α ≈ᶜ φ hjk β) : φ (hik.trans hkm) α ≈ᶜ φ (hjk.trans hkm) β :=
  ⟨coherent_le hcoh hmono hkm h.1, coherent_le hcoh hmono hkm h.2⟩
private lemma coherent_eq (hcoh : IsCoherentFamily φ) {i j k m : I} {hik : i ≤ k} {hjk : j ≤ k}
    (hkm : k ≤ m) {α : C i} {β : C j} (h : φ hik α = φ hjk β) :
    φ (hik.trans hkm) α = φ (hjk.trans hkm) β := by rw [← hcoh hik hkm, h, hcoh hjk hkm]
end CoherentHelpers

/-- Cover-equivalence relation on `Σ i, C i` defining `DirectLimit D`. -/
def directLimitRel {I : Type*} [Preorder I] {C : I → Type*} [∀ i, LE (C i)]
    (φ : ∀ ⦃i j : I⦄, i ≤ j → C i → C j) (x y : Σ i : I, C i) : Prop :=
  ∃ (k : I) (hik : x.1 ≤ k) (hjk : y.1 ≤ k), φ hik x.2 ≈ᶜ φ hjk y.2
theorem directLimitRel_iff {I : Type*} [Preorder I] {C : I → Type*} [∀ i, LE (C i)]
    {φ : ∀ ⦃i j : I⦄, i ≤ j → C i → C j} {x y : Σ i : I, C i} :
    directLimitRel φ x y ↔
      ∃ (k : I) (hik : x.1 ≤ k) (hjk : y.1 ≤ k), φ hik x.2 ≈ᶜ φ hjk y.2 := by rfl
/-- Direct limit cover space $\varinjlim_i \mathscr{C}_i$ modulo cover equivalence. -/
@[ext] structure DirectLimit {I : Type*} [Preorder I] {C : I → Type*}
    [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)] (D : DirectedCoverFamily I C) where
  /-- Underlying equivalence class in `Quot (directLimitRel D.map)`. -/
  toQuot : Quot (directLimitRel D.map)

namespace DirectLimit
variable {I : Type*} [Preorder I] {C : I → Type*} [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)]
/-- Canonical map `C i → DirectLimit D`. -/
def of (D : DirectedCoverFamily I C) (i : I) (α : C i) : DirectLimit D :=
  ⟨Quot.mk (directLimitRel D.map) ⟨i, α⟩⟩
theorem of_def (D : DirectedCoverFamily I C) (i : I) (α : C i) :
    of D i α = ⟨Quot.mk (directLimitRel D.map) ⟨i, α⟩⟩ := by rfl
/-- Induction principle for `DirectLimit D`. -/
@[elab_as_elim] protected theorem ind {D : DirectedCoverFamily I C}
    {motive : DirectLimit D → Prop} (h : ∀ (i : I) (α : C i), motive (of D i α)) :
    ∀ x : DirectLimit D, motive x | ⟨q⟩ => Quot.inductionOn q fun ⟨i, α⟩ ↦ h i α
instance {D : DirectedCoverFamily I C} : LE (DirectLimit D) where
  le x y := ∃ (i j : I) (α : C i) (β : C j), x = of D i α ∧ y = of D j β ∧
    ∃ (k : I) (hik : i ≤ k) (hjk : j ≤ k), D.map hik α ≤ D.map hjk β
noncomputable instance [IsDirected I (· ≤ ·)] {D : DirectedCoverFamily I C} :
    CoverMeet (DirectLimit D) where
  coverMeet x y := by
    classical let p := x.toQuot.out; let q := y.toQuot.out
    have hdir := IsDirected.directed (r := (· ≤ ·)) p.1 q.1
    exact of D (Classical.choose hdir)
      (D.map (Classical.choose_spec hdir).1 p.2 ⊓ᶜ D.map (Classical.choose_spec hdir).2 q.2)
/-- Induced direct-limit map $\varinjlim_i \lambda_i$. -/
noncomputable def map (D : DirectedCoverFamily I C) (lam : ∀ i : I, C i → C i)
    (x : DirectLimit D) : DirectLimit D :=
  of D x.toQuot.out.1 (lam x.toQuot.out.1 x.toQuot.out.2)
section OrderProps
variable [IsDirected I (· ≤ ·)] {D : DirectedCoverFamily I C}
theorem of_eq_of_iff {i j : I} {α : C i} {β : C j} :
    of D i α = of D j β ↔ ∃ (k : I) (hik : i ≤ k) (hjk : j ≤ k), D.map hik α ≈ᶜ D.map hjk β :=
  have heq : Equivalence (directLimitRel D.map) :=
    ⟨fun x ↦ ⟨x.1, le_rfl, le_rfl, coverEquiv_rfl⟩, fun ⟨k, hik, hjk, h⟩ ↦ ⟨k, hjk, hik, h.symm⟩,
     fun ⟨k₁, hik₁, _, h₁⟩ ⟨k₂, _, hlk₂, h₂⟩ ↦
       let ⟨k, hk₁, hk₂⟩ := IsDirected.directed (r := (· ≤ ·)) k₁ k₂
       ⟨k, hik₁.trans hk₁, hlk₂.trans hk₂,
        (coherent_equiv D.coherent D.mono hk₁ h₁).trans (coherent_equiv D.coherent D.mono hk₂ h₂)⟩⟩
  ⟨fun h ↦ by
     rw [of_def, of_def] at h; exact heq.eqvGen_iff.mp (Quot.eq.mp (congrArg DirectLimit.toQuot h)),
   fun h ↦ by rw [of_def, of_def]; exact congrArg DirectLimit.mk (Quot.sound h)⟩
theorem of_map_eq {i j : I} (hij : i ≤ j) (α : C i) : of D j (D.map hij α) = of D i α :=
  of_eq_of_iff.mpr ⟨j, le_rfl, hij, by rw [D.coherent hij le_rfl α]⟩
theorem out_rel (i : I) (α : C i) : directLimitRel D.map (of D i α).toQuot.out ⟨i, α⟩ :=
  of_eq_of_iff.mp (by rw [of_def]; exact DirectLimit.ext (Quot.out_eq _))
/-- Simultaneous induction reducing any pair of elements in `DirectLimit D` to a common index. -/
protected theorem ind_pair {motive : DirectLimit D → DirectLimit D → Prop}
    (h : ∀ (k : I) (α β : C k), motive (of D k α) (of D k β)) (x y : DirectLimit D) :
    motive x y := by
  induction x using DirectLimit.ind with | _ i α =>
  induction y using DirectLimit.ind with | _ j β =>
  obtain ⟨k, hik, hjk⟩ := IsDirected.directed (r := (· ≤ ·)) i j
  rw [← of_map_eq hik α, ← of_map_eq hjk β]; exact h k _ _
theorem of_le_of_iff {i j : I} {α : C i} {β : C j} :
    of D i α ≤ of D j β ↔ ∃ (k : I) (hik : i ≤ k) (hjk : j ≤ k), D.map hik α ≤ D.map hjk β := by
  refine ⟨?_, fun h ↦ ⟨i, j, α, β, rfl, rfl, h⟩⟩
  rintro ⟨_, _, _, _, hi', hj', k, _, _, hle⟩
  obtain ⟨m₁, him₁, _, h₁⟩ := of_eq_of_iff.mp hi'; obtain ⟨m₂, hjm₂, _, h₂⟩ := of_eq_of_iff.mp hj'
  obtain ⟨m₁₂, hm₁, hm₂⟩ := IsDirected.directed (r := (· ≤ ·)) m₁ m₂
  obtain ⟨m, hm₁₂, hkm⟩ := IsDirected.directed (r := (· ≤ ·)) m₁₂ k
  exact ⟨m, him₁.trans (hm₁.trans hm₁₂), hjm₂.trans (hm₂.trans hm₁₂),
    ((coherent_le D.coherent D.mono (hm₁.trans hm₁₂) h₁.1).trans
      (coherent_le D.coherent D.mono hkm hle)).trans
      (coherent_le D.coherent D.mono (hm₂.trans hm₁₂) h₂.2)⟩
instance : PartialOrder (DirectLimit D) where
  le := (· ≤ ·)
  le_refl := DirectLimit.ind fun i _ ↦ of_le_of_iff.mpr ⟨i, le_rfl, le_rfl, le_rfl⟩
  le_trans x y z := by
    induction x, y using DirectLimit.ind_pair with | _ _ _ _ =>
    induction z using DirectLimit.ind with | _ _ _ =>
    intro hxy hyz
    obtain ⟨k₁, hik₁, _, h₁⟩ := of_le_of_iff.mp hxy; obtain ⟨k₂, _, hlk₂, h₂⟩ := of_le_of_iff.mp hyz
    obtain ⟨k, hk₁, hk₂⟩ := IsDirected.directed (r := (· ≤ ·)) k₁ k₂
    exact of_le_of_iff.mpr ⟨k, hik₁.trans hk₁, hlk₂.trans hk₂,
      (coherent_le D.coherent D.mono hk₁ h₁).trans (coherent_le D.coherent D.mono hk₂ h₂)⟩
  le_antisymm := DirectLimit.ind_pair fun _ _ _ hxy hyx ↦ by
    obtain ⟨k₁, hk₁, _, h₁⟩ := of_le_of_iff.mp hxy; obtain ⟨k₂, _, _, h₂⟩ := of_le_of_iff.mp hyx
    obtain ⟨m, hm₁, hm₂⟩ := IsDirected.directed (r := (· ≤ ·)) k₁ k₂
    exact of_eq_of_iff.mpr ⟨m, hk₁.trans hm₁, hk₁.trans hm₁,
      coherent_le D.coherent D.mono hm₁ h₁, coherent_le D.coherent D.mono hm₂ h₂⟩
theorem of_mono (i : I) : Monotone (of D i) := fun _ _ hab ↦
  of_le_of_iff.mpr ⟨i, le_rfl, le_rfl, D.mono le_rfl hab⟩
@[simp] theorem map_of {lam : ∀ i : I, C i → C i} (hlam : ∀ i, Monotone (lam i))
    (hcomp : IsCompatibleFamily D.map lam) (i : I) (α : C i) :
    map D lam (of D i α) = of D i (lam i α) := by
  obtain ⟨k, hpk, hik, hp⟩ := out_rel (D := D) i α
  exact of_eq_of_iff.mpr ⟨k, hpk, hik, by rw [hcomp, hcomp]; exact ⟨hlam k hp.1, hlam k hp.2⟩⟩
/-- Induced direct-limit permutation from a compatible family of bi-monotone permutations. -/
noncomputable def mapEquiv (e : ∀ i : I, Equiv.Perm (C i)) (hbi : ∀ i, IsBiMonotone (e i))
    (hcomp : IsCompatibleFamily D.map fun i ↦ e i) : Equiv.Perm (DirectLimit D) where
  toFun := map D fun i ↦ e i; invFun := map D fun i ↦ (e i).symm
  left_inv := DirectLimit.ind fun _ _ ↦ by
    rw [map_of (fun j ↦ (hbi j).1) hcomp, map_of (fun j ↦ (hbi j).2) hcomp.symm_perm,
      Equiv.symm_apply_apply]
  right_inv := DirectLimit.ind fun _ _ ↦ by
    rw [map_of (fun j ↦ (hbi j).2) hcomp.symm_perm, map_of (fun j ↦ (hbi j).1) hcomp,
      Equiv.apply_symm_apply]
@[simp] theorem mapEquiv_apply (e : ∀ i : I, Equiv.Perm (C i)) (hbi : ∀ i, IsBiMonotone (e i))
    (hcomp : IsCompatibleFamily D.map fun i ↦ e i) (x : DirectLimit D) :
    mapEquiv e hbi hcomp x = map D (fun i ↦ e i) x := by rfl
@[simp] theorem mapEquiv_symm_apply (e : ∀ i : I, Equiv.Perm (C i)) (hbi : ∀ i, IsBiMonotone (e i))
    (hcomp : IsCompatibleFamily D.map fun i ↦ e i) (x : DirectLimit D) :
    (mapEquiv e hbi hcomp).symm x = map D (fun i ↦ (e i).symm) x := by rfl
theorem monotone_map {lam : ∀ i : I, C i → C i} (hlam : ∀ i, Monotone (lam i))
    (hcomp : IsCompatibleFamily D.map lam) : Monotone (map D lam) :=
  DirectLimit.ind_pair fun _ _ _ hle ↦ by
    obtain ⟨m, hkm, _, hm⟩ := of_le_of_iff.mp hle
    rw [map_of hlam hcomp, map_of hlam hcomp]
    exact of_le_of_iff.mpr ⟨m, hkm, hkm, by rw [hcomp, hcomp]; exact hlam m hm⟩
end OrderProps
section CoverSpaceProps
variable [IsDirected I (· ≤ ·)] [∀ i, IsCoverSpace (C i)] {D : DirectedCoverFamily I C}
theorem of_meet_of {i j k : I} (hik : i ≤ k) (hjk : j ≤ k) (α : C i) (β : C j) :
    of D i α ⊓ᶜ of D j β = of D k (D.map hik α ⊓ᶜ D.map hjk β) := by
  classical change of D _ (D.map _ _ ⊓ᶜ D.map _ _) = of D k (D.map hik α ⊓ᶜ D.map hjk β)
  let p := (of D i α).toQuot.out; let q := (of D j β).toQuot.out
  have hdir := IsDirected.directed (r := (· ≤ ·)) p.1 q.1
  let k' := Classical.choose hdir; have hk' : p.1 ≤ k' ∧ q.1 ≤ k' := Classical.choose_spec hdir
  obtain ⟨m₁, _, _, hp⟩ := out_rel (D := D) i α; obtain ⟨m₂, _, _, hq⟩ := out_rel (D := D) j β
  obtain ⟨m₁₂, hm₁, hm₂⟩ := IsDirected.directed (r := (· ≤ ·)) m₁ m₂
  obtain ⟨m₃, hk'm₃, hkm₃⟩ := IsDirected.directed (r := (· ≤ ·)) k' k
  obtain ⟨m, hm₁₂, hm₃⟩ := IsDirected.directed (r := (· ≤ ·)) m₁₂ m₃
  have hmap {a b c d : I} (hac : a ≤ c) (hbc : b ≤ c) (hcd : c ≤ d) (u : C a) (v : C b) :
      D.map hcd (D.map hac u ⊓ᶜ D.map hbc v) ≈ᶜ
        D.map (hac.trans hcd) u ⊓ᶜ D.map (hbc.trans hcd) v := by
    rw [← D.coherent hac hcd, ← D.coherent hbc hcd]
    exact (D.coverMorphism hcd).2 _ _
  exact of_eq_of_iff.mpr ⟨m, hk'm₃.trans hm₃, hkm₃.trans hm₃,
    ((hmap hk'.1 hk'.2 (hk'm₃.trans hm₃) p.2 q.2).trans (IsCoverSpace.coverEquiv_meet
      (coherent_equiv D.coherent D.mono (hm₁.trans hm₁₂) hp)
      (coherent_equiv D.coherent D.mono (hm₂.trans hm₁₂) hq))).trans
      (hmap hik hjk (hkm₃.trans hm₃) α β).symm⟩
@[simp] theorem of_meet (i : I) (α β : C i) : of D i α ⊓ᶜ of D i β = of D i (α ⊓ᶜ β) := by
  rw [of_meet_of le_rfl le_rfl]
  have hm := (D.coverMorphism (le_rfl : i ≤ i)).2 α β
  exact (of_eq_of_iff.mpr ⟨i, le_rfl, le_rfl, D.mono le_rfl hm.2, D.mono le_rfl hm.1⟩).trans
    (of_map_eq le_rfl (α ⊓ᶜ β))
instance [Nonempty I] : IsCoverSpace (DirectLimit D) where
  nonempty :=
    let i := Classical.arbitrary I; ⟨of D i (Classical.choice (IsCoverSpace.nonempty (C := C i)))⟩
  meet_assoc x y z := by
    induction x, y using DirectLimit.ind_pair with | _ i α β =>
    induction z using DirectLimit.ind with | _ l γ =>
    obtain ⟨k, hik, hlk⟩ := IsDirected.directed (r := (· ≤ ·)) i l
    rw [← of_map_eq hik α, ← of_map_eq hik β, ← of_map_eq hlk γ,
      of_meet, of_meet, of_meet, of_meet, IsCoverSpace.meet_assoc]
  meet_le_left := DirectLimit.ind_pair fun k _ _ ↦ by
    rw [of_meet]; exact of_mono k (IsCoverSpace.meet_le_left _ _)
  meet_le_right := DirectLimit.ind_pair fun k _ _ ↦ by
    rw [of_meet]; exact of_mono k (IsCoverSpace.meet_le_right _ _)
  meet_mono {x x' y y'} := by
    induction x, x' using DirectLimit.ind_pair with | _ _ α₁ α₂ =>
    induction y, y' using DirectLimit.ind_pair with | _ _ β₁ β₂ =>
    intro hx hy
    obtain ⟨k₁, hi₁, _, hα⟩ := of_le_of_iff.mp hx; obtain ⟨k₂, hj₁, _, hβ⟩ := of_le_of_iff.mp hy
    obtain ⟨k, hk₁, hk₂⟩ := IsDirected.directed (r := (· ≤ ·)) k₁ k₂
    rw [← of_map_eq (hi₁.trans hk₁) α₁, ← of_map_eq (hi₁.trans hk₁) α₂,
      ← of_map_eq (hj₁.trans hk₂) β₁, ← of_map_eq (hj₁.trans hk₂) β₂, of_meet, of_meet]
    exact of_mono k (IsCoverSpace.meet_mono
      (coherent_le D.coherent D.mono hk₁ hα) (coherent_le D.coherent D.mono hk₂ hβ))
instance [∀ i, IsCommCoverSpace (C i)] : IsCommCoverSpace (DirectLimit D) where
  meet_comm := DirectLimit.ind_pair fun k _ _ ↦ by
    rw [of_meet, of_meet]; exact ⟨of_mono k (IsCommCoverSpace.meet_comm _ _).1,
      of_mono k (IsCommCoverSpace.meet_comm _ _).2⟩
instance [∀ i, IsMeetCoverSpace (C i)] : IsMeetCoverSpace (DirectLimit D) where
  le_meet {z x y} := by
    induction x, y using DirectLimit.ind_pair with | _ _ α β =>
    induction z using DirectLimit.ind with | _ _ γ =>
    intro hzx hzy
    obtain ⟨k₁, hl₁, hi₁, h₁⟩ := of_le_of_iff.mp hzx; obtain ⟨k₂, _, hj₂, h₂⟩ := of_le_of_iff.mp hzy
    obtain ⟨k, hk₁, hk₂⟩ := IsDirected.directed (r := (· ≤ ·)) k₁ k₂
    rw [← of_map_eq (hl₁.trans hk₁) γ, ← of_map_eq (hi₁.trans hk₁) α,
      ← of_map_eq (hj₂.trans hk₂) β, of_meet]
    exact of_mono k (IsMeetCoverSpace.le_meet
      (coherent_le D.coherent D.mono hk₁ h₁) (coherent_le D.coherent D.mono hk₂ h₂))
theorem isCoverMorphism_map {lam : ∀ i : I, C i → C i} (hlam : ∀ i, IsCoverMorphism (lam i))
    (hcomp : IsCompatibleFamily D.map lam) : IsCoverMorphism (map D lam) :=
  let hm : ∀ i, Monotone (lam i) := fun i ↦ (hlam i).1
  ⟨monotone_map hm hcomp, DirectLimit.ind_pair fun k _ _ ↦ by
    rw [of_meet, map_of hm hcomp, map_of hm hcomp, map_of hm hcomp, of_meet]
    exact ⟨of_mono k ((hlam k).2 _ _).1, of_mono k ((hlam k).2 _ _).2⟩⟩
end CoverSpaceProps
end DirectLimit

/-- Entropy function $h([\alpha_i]) = h_i(\alpha_i)$ on `DirectLimit D`. -/
noncomputable def directLimitEntropy {I : Type*} [Preorder I] {C : I → Type*}
    [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)] (D : DirectedCoverFamily I C)
    (h : ∀ i : I, C i → ℝ≥0∞) (x : DirectLimit D) : ℝ≥0∞ :=
  h x.toQuot.out.1 x.toQuot.out.2
section DirectLimitEntropyProps
variable {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)] {C : I → Type*}
  [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)] {D : DirectedCoverFamily I C}
  {h : ∀ i : I, C i → ℝ≥0∞} [∀ i, IsEntropyFn (h i)]
@[simp] theorem directLimitEntropy_of
    (hh : ∀ ⦃i j : I⦄ (hij : i ≤ j) (α : C i), h j (D.map hij α) = h i α) (i : I) (α : C i) :
    directLimitEntropy D h (DirectLimit.of D i α) = h i α := by
  obtain ⟨k, hpk, hik, hp⟩ := DirectLimit.out_rel (D := D) i α
  change h _ _ = h i α; rw [← hh hpk, IsEntropyFn.eq_of_coverEquiv (h := h k) hp, hh hik]
section DirectLimitMorphisms
variable [∀ i, IsCoverSpace (C i)]
  (hh : ∀ ⦃i j : I⦄ (hij : i ≤ j) (α : C i), h j (D.map hij α) = h i α)
include hh
/-- `directLimitEntropy D h` is an entropy function. -/
theorem isEntropyFn_directLimitEntropy : IsEntropyFn (directLimitEntropy D h) where
  anti {x y} := by
    induction x, y using DirectLimit.ind_pair with | _ _ _ _ =>
    intro hle; obtain ⟨k, hik, hjk, hk⟩ := DirectLimit.of_le_of_iff.mp hle
    rw [directLimitEntropy_of hh, directLimitEntropy_of hh, ← hh hik, ← hh hjk]
    exact IsEntropyFn.anti hk
  meet_add_le := DirectLimit.ind_pair fun _ _ _ ↦ by
    rw [DirectLimit.of_meet, directLimitEntropy_of hh, directLimitEntropy_of hh,
      directLimitEntropy_of hh]; exact IsEntropyFn.meet_add_le _ _
/-- Canonical maps `DirectLimit.of D i` are entropy homomorphisms. -/
theorem DirectLimit.isEntropyHom_of (i : I) :
    IsEntropyHom (h i) (directLimitEntropy D h) (DirectLimit.of D i) :=
  ⟨of_mono (D := D) i, fun α β ↦ (of_meet (D := D) i α β).symm ▸ coverEquiv_rfl,
   fun α ↦ directLimitEntropy_of hh i α⟩
/-- Preservation of lower/upper maps, lower/upper morphisms, homomorphisms, and isomorphisms by
`DirectLimit.map`. -/
theorem DirectLimit.isLowerMap_map {lam : ∀ i : I, C i → C i}
    (hlam : ∀ i, IsLowerMap (h i) (h i) (lam i)) (hcomp : IsCompatibleFamily D.map lam) :
    IsLowerMap (directLimitEntropy D h) (directLimitEntropy D h) (DirectLimit.map D lam) :=
  let hm : ∀ i, Monotone (lam i) := fun i ↦ (hlam i).1
  ⟨monotone_map hm hcomp, DirectLimit.ind_pair fun k _ _ ↦ by
     rw [of_meet, map_of hm hcomp, map_of hm hcomp, map_of hm hcomp, of_meet]
     exact of_mono k ((hlam k).2.1 _ _),
   DirectLimit.ind fun i α ↦ by
     rw [map_of hm hcomp, directLimitEntropy_of hh, directLimitEntropy_of hh]; exact (hlam i).2.2 α⟩
theorem DirectLimit.isLowerMorphism_map {lam : ∀ i : I, C i → C i}
    (hlam : ∀ i, IsLowerMorphism (h i) (h i) (lam i)) (hcomp : IsCompatibleFamily D.map lam) :
    IsLowerMorphism (directLimitEntropy D h) (directLimitEntropy D h) (DirectLimit.map D lam) :=
  let hc := isCoverMorphism_map (fun i ↦ (hlam i).toIsCoverMorphism) hcomp
  ⟨hc.1, hc.2, (isLowerMap_map hh (fun i ↦ (hlam i).toIsLowerMap) hcomp).2.2⟩
theorem DirectLimit.isUpperMap_map {lam : ∀ i : I, C i → C i}
    (hlam : ∀ i, IsUpperMap (h i) (h i) (lam i)) (hcomp : IsCompatibleFamily D.map lam) :
    IsUpperMap (directLimitEntropy D h) (directLimitEntropy D h) (DirectLimit.map D lam) :=
  let hm : ∀ i, Monotone (lam i) := fun i ↦ (hlam i).1
  ⟨monotone_map hm hcomp, DirectLimit.ind_pair fun k _ _ ↦ by
     rw [of_meet, map_of hm hcomp, map_of hm hcomp, map_of hm hcomp, of_meet]
     exact of_mono k ((hlam k).2.1 _ _),
   DirectLimit.ind fun i α ↦ by
     rw [map_of hm hcomp, directLimitEntropy_of hh, directLimitEntropy_of hh]; exact (hlam i).2.2 α⟩
theorem DirectLimit.isUpperMorphism_map {lam : ∀ i : I, C i → C i}
    (hlam : ∀ i, IsUpperMorphism (h i) (h i) (lam i)) (hcomp : IsCompatibleFamily D.map lam) :
    IsUpperMorphism (directLimitEntropy D h) (directLimitEntropy D h) (DirectLimit.map D lam) :=
  let hc := isCoverMorphism_map (fun i ↦ (hlam i).toIsCoverMorphism) hcomp
  ⟨hc.1, hc.2, (isUpperMap_map hh (fun i ↦ (hlam i).toIsUpperMap) hcomp).2.2⟩
theorem DirectLimit.isEntropyHom_map {lam : ∀ i : I, C i → C i}
    (hlam : ∀ i, IsEntropyHom (h i) (h i) (lam i)) (hcomp : IsCompatibleFamily D.map lam) :
    IsEntropyHom (directLimitEntropy D h) (directLimitEntropy D h) (DirectLimit.map D lam) :=
  isEntropyHom_iff_isLowerMap_and_isUpperMap.mpr
    ⟨isLowerMap_map hh (fun i ↦ (hlam i).toIsLowerMorphism.toIsLowerMap) hcomp,
     isUpperMap_map hh (fun i ↦ (hlam i).toIsUpperMorphism.toIsUpperMap) hcomp⟩
theorem DirectLimit.isEntropyIso_mapEquiv {e : ∀ i : I, Equiv.Perm (C i)}
    (he : ∀ i, IsEntropyIso (h i) (h i) (e i)) (hcomp : IsCompatibleFamily D.map fun i ↦ e i) :
    IsEntropyIso (directLimitEntropy D h) (directLimitEntropy D h)
      (DirectLimit.mapEquiv e (fun i ↦ ⟨(he i).1.1, (he i).2.1⟩) hcomp) :=
  ⟨isEntropyHom_map hh (fun i ↦ (he i).1) hcomp,
   isEntropyHom_map hh (fun i ↦ (he i).2) hcomp.symm_perm⟩
/-- Each canonical map `DirectLimit.of D i` is a connection from `lam i` to `DirectLimit.map`. -/
theorem DirectLimit.isConnection_of {lam : ∀ i : I, C i → C i} (hlam : ∀ i, Monotone (lam i))
    (hcomp : IsCompatibleFamily D.map lam) (i : I) :
    IsConnection (h i) (directLimitEntropy D h) (lam i) (DirectLimit.map D lam)
      (DirectLimit.of D i) :=
  ⟨isEntropyHom_of hh i, fun α ↦ (map_of hlam hcomp i α).symm ▸ coverEquiv_rfl⟩
end DirectLimitMorphisms

/-- Supremum formula for the entropy of an induced direct-limit map. -/
theorem abstractEntropy_directLimit_map [Nonempty I] [∀ i, IsCoverSpace (C i)]
    (hh : ∀ ⦃i j : I⦄ (hij : i ≤ j) (α : C i), h j (D.map hij α) = h i α)
    {lam : ∀ i : I, C i → C i} (hlam : ∀ i, Monotone (lam i))
    (hcomp : IsCompatibleFamily D.map lam) :
    abstractEntropy (directLimitEntropy D h) (DirectLimit.map D lam) =
      ⨆ i : I, abstractEntropy (h i) (lam i) := by
  have _ : IsEntropyFn (directLimitEntropy D h) := isEntropyFn_directLimitEntropy hh
  have hrel (i : I) (α : C i) := (relEntropy_eq_of_isConnection
    (DirectLimit.isConnection_of hh hlam hcomp i) (DirectLimit.monotone_map hlam hcomp) α).symm
  rw [abstractEntropy_def]
  refine le_antisymm (iSup_le (DirectLimit.ind fun i α ↦ by
    rw [hrel i α]; exact (relEntropy_le_abstractEntropy (h i) (lam i) α).trans
      (le_iSup (fun j : I ↦ abstractEntropy (h j) (lam j)) i))) (iSup_le fun i ↦ ?_)
  rw [abstractEntropy_def]
  exact iSup_le fun α ↦ (hrel i α).symm.le.trans
    (le_iSup (relEntropy (directLimitEntropy D h) (DirectLimit.map D lam)) (DirectLimit.of D i α))
/-- Directed-limit convergence for entropies. -/
theorem tendsto_abstractEntropy_directLimit [Nonempty I] [∀ i, IsCoverSpace (C i)]
    (hh : ∀ ⦃i j : I⦄ (hij : i ≤ j) (α : C i), h j (D.map hij α) = h i α)
    {lam : ∀ i : I, C i → C i} (hlam : ∀ i, Monotone (lam i))
    (hcomp : IsCompatibleFamily D.map lam) :
    Filter.Tendsto (fun i : I ↦ abstractEntropy (h i) (lam i)) Filter.atTop
      (𝓝 (abstractEntropy (directLimitEntropy D h) (DirectLimit.map D lam))) := by
  rw [abstractEntropy_directLimit_map hh hlam hcomp, tendsto_order]
  have hmono : Monotone fun i : I ↦ abstractEntropy (h i) (lam i) := fun _ j hij ↦
    abstractEntropy_le_of_isUpperConnection
      ⟨⟨(D.coverMorphism hij).1, fun α β ↦ ((D.coverMorphism hij).2 α β).2, fun α ↦ (hh hij α).ge⟩,
       fun α ↦ (hcomp hij α).ge⟩ (hlam j)
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ Filter.Eventually.of_forall fun i ↦
    (le_iSup (fun j : I ↦ abstractEntropy (h j) (lam j)) i).trans_lt hb⟩
  obtain ⟨j₀, hj₀⟩ := lt_iSup_iff.mp ha
  filter_upwards [Filter.eventually_ge_atTop j₀] with j hj using hj₀.trans_le (hmono hj)
end DirectLimitEntropyProps

/-- Literal-equality relation on `Σ i, C i` from . -/
def strictDirectLimitRel {I : Type*} [Preorder I] {C : I → Type*}
    (φ : ∀ ⦃i j : I⦄, i ≤ j → C i → C j) (x y : Σ i : I, C i) : Prop :=
  ∃ (k : I) (hik : x.1 ≤ k) (hjk : y.1 ≤ k), φ hik x.2 = φ hjk y.2
theorem strictDirectLimitRel_iff {I : Type*} [Preorder I] {C : I → Type*}
    {φ : ∀ ⦃i j : I⦄, i ≤ j → C i → C j} {x y : Σ i : I, C i} :
    strictDirectLimitRel φ x y ↔
      ∃ (k : I) (hik : x.1 ≤ k) (hjk : y.1 ≤ k), φ hik x.2 = φ hjk y.2 := by rfl
/-- Strict-equality direct limit under strict meet preservation. -/
@[ext] structure StrictDirectLimit {I : Type*} [Preorder I] {C : I → Type*}
    [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)] (D : StrictDirectedCoverFamily I C) where
  /-- Underlying equivalence class in `Quot (strictDirectLimitRel D.map)`. -/
  toQuot : Quot (strictDirectLimitRel D.map)

namespace StrictDirectLimit
variable {I : Type*} [Preorder I] {C : I → Type*} [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)]
/-- Canonical map `C i → StrictDirectLimit D`. -/
def of (D : StrictDirectedCoverFamily I C) (i : I) (α : C i) : StrictDirectLimit D :=
  ⟨Quot.mk (strictDirectLimitRel D.map) ⟨i, α⟩⟩
theorem of_def (D : StrictDirectedCoverFamily I C) (i : I) (α : C i) :
    of D i α = ⟨Quot.mk (strictDirectLimitRel D.map) ⟨i, α⟩⟩ := by rfl
/-- Induction principle for `StrictDirectLimit D`. -/
@[elab_as_elim] protected theorem ind {D : StrictDirectedCoverFamily I C}
    {motive : StrictDirectLimit D → Prop} (h : ∀ (i : I) (α : C i), motive (of D i α)) :
    ∀ x : StrictDirectLimit D, motive x | ⟨q⟩ => Quot.inductionOn q fun ⟨i, α⟩ ↦ h i α
/-- Canonical quotient homomorphism `StrictDirectLimit D → DirectLimit D.toDirectedCoverFamily`. -/
def toDirectLimit (D : StrictDirectedCoverFamily I C) (x : StrictDirectLimit D) :
    DirectLimit D.toDirectedCoverFamily :=
  ⟨Quot.lift (fun p ↦ Quot.mk (directLimitRel D.map) p)
    (fun _ _ ⟨k, hik, hjk, h⟩ ↦ Quot.sound ⟨k, hik, hjk, h ▸ coverEquiv_rfl⟩) x.toQuot⟩
@[simp] theorem toDirectLimit_of (D : StrictDirectedCoverFamily I C) (i : I) (α : C i) :
    toDirectLimit D (of D i α) = DirectLimit.of D.toDirectedCoverFamily i α := by rfl
theorem surjective_toDirectLimit (D : StrictDirectedCoverFamily I C) :
    Function.Surjective (toDirectLimit D) := DirectLimit.ind fun i α ↦ ⟨of D i α, rfl⟩
noncomputable instance [IsDirected I (· ≤ ·)] {D : StrictDirectedCoverFamily I C} :
    CoverMeet (StrictDirectLimit D) where
  coverMeet x y := by
    classical let p := x.toQuot.out; let q := y.toQuot.out
    have hdir := IsDirected.directed (r := (· ≤ ·)) p.1 q.1
    exact of D (Classical.choose hdir)
      (D.map (Classical.choose_spec hdir).1 p.2 ⊓ᶜ D.map (Classical.choose_spec hdir).2 q.2)
/-- Induced map on `StrictDirectLimit D` from a compatible family `lam`. -/
noncomputable def map (D : StrictDirectedCoverFamily I C) (lam : ∀ i : I, C i → C i)
    (x : StrictDirectLimit D) : StrictDirectLimit D :=
  of D x.toQuot.out.1 (lam x.toQuot.out.1 x.toQuot.out.2)
section StrictProps
variable [IsDirected I (· ≤ ·)] {D : StrictDirectedCoverFamily I C}
theorem of_eq_of_iff {i j : I} {α : C i} {β : C j} :
    of D i α = of D j β ↔ ∃ (k : I) (hik : i ≤ k) (hjk : j ≤ k), D.map hik α = D.map hjk β :=
  have heq : Equivalence (strictDirectLimitRel D.map) :=
    ⟨fun x ↦ ⟨x.1, le_rfl, le_rfl, rfl⟩, fun ⟨k, hik, hjk, h⟩ ↦ ⟨k, hjk, hik, h.symm⟩,
     fun ⟨k₁, hik₁, _, h₁⟩ ⟨k₂, _, hlk₂, h₂⟩ ↦
       let ⟨k, hk₁, hk₂⟩ := IsDirected.directed (r := (· ≤ ·)) k₁ k₂
       ⟨k, hik₁.trans hk₁, hlk₂.trans hk₂,
        (coherent_eq D.coherent hk₁ h₁).trans (coherent_eq D.coherent hk₂ h₂)⟩⟩
  ⟨fun h ↦ by
     rw [of_def, of_def] at h
     exact heq.eqvGen_iff.mp (Quot.eq.mp (congrArg StrictDirectLimit.toQuot h)),
   fun h ↦ by rw [of_def, of_def]; exact congrArg StrictDirectLimit.mk (Quot.sound h)⟩
theorem of_map_eq {i j : I} (hij : i ≤ j) (α : C i) : of D j (D.map hij α) = of D i α :=
  of_eq_of_iff.mpr ⟨j, le_rfl, hij, D.coherent hij le_rfl α⟩
theorem out_rel (i : I) (α : C i) : strictDirectLimitRel D.map (of D i α).toQuot.out ⟨i, α⟩ :=
  of_eq_of_iff.mp (by rw [of_def]; exact StrictDirectLimit.ext (Quot.out_eq _))
@[simp] theorem map_of {lam : ∀ i : I, C i → C i} (hcomp : IsCompatibleFamily D.map lam)
    (i : I) (α : C i) : map D lam (of D i α) = of D i (lam i α) := by
  obtain ⟨k, hpk, hik, hp⟩ := out_rel (D := D) i α
  exact of_eq_of_iff.mpr ⟨k, hpk, hik, by rw [hcomp, hcomp, hp]⟩
/-- Induced permutation on `StrictDirectLimit D`. -/
noncomputable def mapEquiv (e : ∀ i : I, Equiv.Perm (C i))
    (hcomp : IsCompatibleFamily D.map fun i ↦ e i) : Equiv.Perm (StrictDirectLimit D) where
  toFun := map D fun i ↦ e i; invFun := map D fun i ↦ (e i).symm
  left_inv := StrictDirectLimit.ind fun _ _ ↦ by
    rw [map_of hcomp, map_of hcomp.symm_perm, Equiv.symm_apply_apply]
  right_inv := StrictDirectLimit.ind fun _ _ ↦ by
    rw [map_of hcomp.symm_perm, map_of hcomp, Equiv.apply_symm_apply]
instance : Preorder (StrictDirectLimit D) := Preorder.lift (toDirectLimit D)
theorem le_iff {x y : StrictDirectLimit D} :
    x ≤ y ↔ toDirectLimit D x ≤ toDirectLimit D y := by rfl
theorem of_le_of_iff {i j : I} {α : C i} {β : C j} :
    of D i α ≤ of D j β ↔ ∃ (k : I) (hik : i ≤ k) (hjk : j ≤ k), D.map hik α ≤ D.map hjk β := by
  rw [le_iff, toDirectLimit_of, toDirectLimit_of, DirectLimit.of_le_of_iff]; rfl
theorem of_mono (i : I) : Monotone (of D i) :=
  fun _ _ h ↦ le_iff.mpr (by rw [toDirectLimit_of, toDirectLimit_of]; exact DirectLimit.of_mono i h)
theorem of_meet_of {i j k : I} (hik : i ≤ k) (hjk : j ≤ k) (α : C i) (β : C j) :
    of D i α ⊓ᶜ of D j β = of D k (D.map hik α ⊓ᶜ D.map hjk β) := by
  classical change of D _ (D.map _ _ ⊓ᶜ D.map _ _) = of D k (D.map hik α ⊓ᶜ D.map hjk β)
  let p := (of D i α).toQuot.out; let q := (of D j β).toQuot.out
  have hdir := IsDirected.directed (r := (· ≤ ·)) p.1 q.1
  let k' := Classical.choose hdir; have hk' : p.1 ≤ k' ∧ q.1 ≤ k' := Classical.choose_spec hdir
  obtain ⟨m₁, _, _, hp⟩ := out_rel (D := D) i α; obtain ⟨m₂, _, _, hq⟩ := out_rel (D := D) j β
  obtain ⟨m₁₂, hm₁, hm₂⟩ := IsDirected.directed (r := (· ≤ ·)) m₁ m₂
  obtain ⟨m₃, hk'm₃, hkm₃⟩ := IsDirected.directed (r := (· ≤ ·)) k' k
  obtain ⟨m, hm₁₂, hm₃⟩ := IsDirected.directed (r := (· ≤ ·)) m₁₂ m₃
  refine of_eq_of_iff.mpr ⟨m, hk'm₃.trans hm₃, hkm₃.trans hm₃, ?_⟩
  rw [D.strictMeet.2, D.strictMeet.2, D.coherent hk'.1, D.coherent hk'.2,
    D.coherent hik, D.coherent hjk,
    coherent_eq D.coherent (hm₁.trans hm₁₂) hp, coherent_eq D.coherent (hm₂.trans hm₁₂) hq]
@[simp] theorem of_meet (i : I) (α β : C i) : of D i α ⊓ᶜ of D i β = of D i (α ⊓ᶜ β) := by
  rw [of_meet_of le_rfl le_rfl, ← D.strictMeet.2, of_map_eq]
@[simp] theorem toDirectLimit_meet [∀ i, IsCoverSpace (C i)] (x y : StrictDirectLimit D) :
    toDirectLimit D (x ⊓ᶜ y) = toDirectLimit D x ⊓ᶜ toDirectLimit D y := by
  induction x using StrictDirectLimit.ind with | _ i α =>
  induction y using StrictDirectLimit.ind with | _ j β =>
  obtain ⟨k, hik, hjk⟩ := IsDirected.directed (r := (· ≤ ·)) i j
  rw [of_meet_of hik hjk, toDirectLimit_of, toDirectLimit_of, toDirectLimit_of,
    DirectLimit.of_meet_of hik hjk]; rfl
instance [Nonempty I] [∀ i, IsCoverSpace (C i)] : IsCoverSpace (StrictDirectLimit D) where
  nonempty :=
    let i := Classical.arbitrary I; ⟨of D i (Classical.choice (IsCoverSpace.nonempty (C := C i)))⟩
  meet_assoc x y z := by
    induction x using StrictDirectLimit.ind with | _ i α =>
    induction y using StrictDirectLimit.ind with | _ j β =>
    induction z using StrictDirectLimit.ind with | _ l γ =>
    obtain ⟨k₁, hik₁, hjk₁⟩ := IsDirected.directed (r := (· ≤ ·)) i j
    obtain ⟨k, hk₁, hlk⟩ := IsDirected.directed (r := (· ≤ ·)) k₁ l
    rw [← of_map_eq (hik₁.trans hk₁) α, ← of_map_eq (hjk₁.trans hk₁) β, ← of_map_eq hlk γ,
      of_meet, of_meet, of_meet, of_meet, IsCoverSpace.meet_assoc]
  meet_le_left _ _ := by rw [le_iff, toDirectLimit_meet]; exact IsCoverSpace.meet_le_left _ _
  meet_le_right _ _ := by rw [le_iff, toDirectLimit_meet]; exact IsCoverSpace.meet_le_right _ _
  meet_mono hx hy := by
    rw [le_iff, toDirectLimit_meet, toDirectLimit_meet]
    exact IsCoverSpace.meet_mono (le_iff.mp hx) (le_iff.mp hy)
end StrictProps
end StrictDirectLimit

section StrictDirectLimitEntropyProps
variable {I : Type*} [Preorder I] {C : I → Type*} [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)]
/-- Entropy function on `StrictDirectLimit D`. -/
noncomputable def strictDirectLimitEntropy (D : StrictDirectedCoverFamily I C)
    (h : ∀ i : I, C i → ℝ≥0∞) (x : StrictDirectLimit D) : ℝ≥0∞ :=
  directLimitEntropy D.toDirectedCoverFamily h (StrictDirectLimit.toDirectLimit D x)
theorem strictDirectLimitEntropy_eq (D : StrictDirectedCoverFamily I C)
    (h : ∀ i : I, C i → ℝ≥0∞) (x : StrictDirectLimit D) : strictDirectLimitEntropy D h x =
      directLimitEntropy D.toDirectedCoverFamily h (StrictDirectLimit.toDirectLimit D x) := by rfl
variable [IsDirected I (· ≤ ·)] {D : StrictDirectedCoverFamily I C} {h : ∀ i : I, C i → ℝ≥0∞}
@[simp] theorem strictDirectLimitEntropy_of [∀ i, IsEntropyFn (h i)]
    (hh : ∀ ⦃i j : I⦄ (hij : i ≤ j) (α : C i), h j (D.map hij α) = h i α) (i : I) (α : C i) :
    strictDirectLimitEntropy D h (StrictDirectLimit.of D i α) = h i α := by
  rw [strictDirectLimitEntropy_eq, StrictDirectLimit.toDirectLimit_of,
    directLimitEntropy_of (D := D.toDirectedCoverFamily) hh]
theorem isEntropyFn_strictDirectLimitEntropy [∀ i, IsCoverSpace (C i)] [∀ i, IsEntropyFn (h i)]
    (hh : ∀ ⦃i j : I⦄ (hij : i ≤ j) (α : C i), h j (D.map hij α) = h i α) :
    IsEntropyFn (strictDirectLimitEntropy D h) := by
  have _ : IsEntropyFn (directLimitEntropy D.toDirectedCoverFamily h) :=
    isEntropyFn_directLimitEntropy (D := D.toDirectedCoverFamily) hh
  exact ⟨fun hle ↦ IsEntropyFn.anti (h := directLimitEntropy D.toDirectedCoverFamily h)
      (StrictDirectLimit.le_iff.mp hle), fun _ _ ↦ by
    simp only [strictDirectLimitEntropy_eq, StrictDirectLimit.toDirectLimit_meet]
    exact IsEntropyFn.meet_add_le _ _⟩
/-- `StrictDirectLimit.toDirectLimit D` is a surjective connection to `DirectLimit`. -/
theorem StrictDirectLimit.isConnection_toDirectLimit [∀ i, IsCoverSpace (C i)]
    {lam : ∀ i : I, C i → C i} (hlam : ∀ i, Monotone (lam i))
    (hcomp : IsCompatibleFamily D.map lam) :
    IsConnection (strictDirectLimitEntropy D h) (directLimitEntropy D.toDirectedCoverFamily h)
      (StrictDirectLimit.map D lam) (DirectLimit.map D.toDirectedCoverFamily lam)
      (StrictDirectLimit.toDirectLimit D) :=
  ⟨⟨fun _ _ h ↦ le_iff.mp h, fun x y ↦ (toDirectLimit_meet x y) ▸ coverEquiv_rfl,
    fun x ↦ (strictDirectLimitEntropy_eq D h x).symm⟩, StrictDirectLimit.ind fun _ _ ↦ by
    rw [map_of hcomp, toDirectLimit_of, toDirectLimit_of,
      DirectLimit.map_of (D := D.toDirectedCoverFamily) hlam hcomp]⟩
/-- Supremum formula for `StrictDirectLimit`. -/
theorem abstractEntropy_strictDirectLimit_map [Nonempty I] [∀ i, IsCoverSpace (C i)]
    [∀ i, IsEntropyFn (h i)] (hh : ∀ ⦃i j : I⦄ (hij : i ≤ j) (α : C i), h j (D.map hij α) = h i α)
    {lam : ∀ i : I, C i → C i} (hlam : ∀ i, Monotone (lam i))
    (hcomp : IsCompatibleFamily D.map lam) :
    abstractEntropy (strictDirectLimitEntropy D h) (StrictDirectLimit.map D lam) =
      ⨆ i : I, abstractEntropy (h i) (lam i) := by
  have _ : IsEntropyFn (directLimitEntropy D.toDirectedCoverFamily h) :=
    isEntropyFn_directLimitEntropy (D := D.toDirectedCoverFamily) hh
  have _ : IsEntropyFn (strictDirectLimitEntropy D h) := isEntropyFn_strictDirectLimitEntropy hh
  rw [abstractEntropy_eq_of_isConnection
    (isCofinalMap_of_surjective (StrictDirectLimit.surjective_toDirectLimit D))
    (StrictDirectLimit.isConnection_toDirectLimit hlam hcomp)
    (DirectLimit.monotone_map (D := D.toDirectedCoverFamily) hlam hcomp)]
  exact abstractEntropy_directLimit_map (D := D.toDirectedCoverFamily) hh hlam hcomp
/-- Erratum witness for : on non-antisymmetric preorders, literal-equality
direct-limit meets can depend on the choice of upper bound `k ≥ i, j`. -/
theorem exists_directLimit_eqQuot_meet_illDefined :
    ∃ (I : Type) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
      (C : I → Type) (_ : ∀ i, Preorder (C i)) (_ : ∀ i, CoverMeet (C i))
      (_ : ∀ i, IsCoverSpace (C i)) (h : ∀ i, C i → ℝ≥0∞) (_ : ∀ i, IsEntropyFn (h i))
      (φ : ∀ ⦃i j : I⦄, i ≤ j → C i → C j),
      IsCoherentFamily φ ∧ (∀ ⦃i j : I⦄ (hij : i ≤ j), IsEntropyHom (h i) (h j) (φ hij)) ∧
      (∀ (i : I) (α : C i), φ le_rfl α = α) ∧
      ∃ (i j k₁ k₂ : I) (hik₁ : i ≤ k₁) (hjk₁ : j ≤ k₁) (hik₂ : i ≤ k₂) (hjk₂ : j ≤ k₂)
        (α : C i) (β : C j),
        ¬ strictDirectLimitRel φ ⟨k₁, φ hik₁ α ⊓ᶜ φ hjk₁ β⟩ ⟨k₂, φ hik₂ α ⊓ᶜ φ hjk₂ β⟩ := by
  let _instP : Preorder Bool :=
    { le := fun _ _ ↦ True, lt := fun _ _ ↦ False, le_refl := fun _ ↦ trivial,
      le_trans := fun _ _ _ _ _ ↦ trivial, lt_iff_le_not_ge := fun _ _ ↦ by simp }
  let _instM : CoverMeet Bool := ⟨fun _ _ ↦ false⟩; let h0 : Bool → ℝ≥0∞ := fun _ ↦ 0
  let φ : ∀ ⦃i j : Fin 2⦄, i ≤ j → Bool → Bool := fun i j _ b ↦ if i = j then b else true
  refine ⟨Fin 2, inferInstance, ⟨0⟩, ⟨fun a b ↦ ⟨1, Fin.le_last a, Fin.le_last b⟩⟩,
    fun _ ↦ Bool, fun _ ↦ _instP, fun _ ↦ _instM,
    fun _ ↦ ⟨⟨true⟩, fun _ _ _ ↦ rfl, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩,
    fun _ ↦ h0, fun _ ↦ ⟨fun _ ↦ le_rfl, fun _ _ ↦ by simp [h0]⟩, φ,
    fun i j k hij hjk b ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [φ] at hij hjk ⊢,
    fun _ _ _ ↦ ⟨fun _ _ _ ↦ trivial, fun _ _ ↦ ⟨trivial, trivial⟩, fun _ ↦ rfl⟩,
    fun _ _ ↦ by simp [φ], 0, 0, 0, 1, le_rfl, le_rfl, Fin.zero_le 1, Fin.zero_le 1, false, false,
    fun ⟨m, _, h1m, heq⟩ ↦ ?_⟩
  fin_cases m; · exact absurd h1m (by decide)
  · simp [φ, _instM] at heq
end StrictDirectLimitEntropyProps
end DirectLimits

/-! ### Coproducts of Unital Entropy Spaces -/

section Coproducts

/-- Coproduct cover space $\bigoplus_{i \in I} \mathscr{C}_i$. -/
@[ext] structure CoprodCover {I : Type*} (C : I → Type*) [∀ i, CoverOne (C i)] where
  /-- Coordinate family of covers. -/
  val : ∀ i : I, C i
  /-- Finiteness of the non-unit support `{i | val i ≠ 𝟙ᶜ}`. -/
  finite_support : {i : I | val i ≠ 𝟙ᶜ}.Finite

namespace CoprodCover
variable {I : Type*} {C : I → Type*} [∀ i, CoverOne (C i)]
instance [∀ i, LE (C i)] : LE (CoprodCover C) where le α β := ∀ i : I, α.val i ≤ β.val i
@[simp, grind =] theorem le_iff [∀ i, LE (C i)] {α β : CoprodCover C} :
    α ≤ β ↔ ∀ i : I, α.val i ≤ β.val i := Iff.rfl
instance [∀ i, Preorder (C i)] : Preorder (CoprodCover C) where
  le := (· ≤ ·); le_refl _ _ := le_rfl; le_trans _ _ _ h₁ h₂ i := (h₁ i).trans (h₂ i)
instance [∀ i, PartialOrder (C i)] : PartialOrder (CoprodCover C) where
  le_antisymm _ _ h₁ h₂ := CoprodCover.ext (funext fun i ↦ le_antisymm (h₁ i) (h₂ i))
@[grind =] theorem coverEquiv_iff [∀ i, LE (C i)] {α β : CoprodCover C} :
    α ≈ᶜ β ↔ ∀ i : I, α.val i ≈ᶜ β.val i :=
  ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
instance : CoverOne (CoprodCover C) where coverOne := ⟨fun _ ↦ 𝟙ᶜ, by simp⟩
@[simp, grind =] theorem one_val (i : I) : (𝟙ᶜ : CoprodCover C).val i = 𝟙ᶜ := rfl
section CoverInstances
variable [∀ i, CoverMeet (C i)] [∀ i, HasIdemCoverOne (C i)]
instance : CoverMeet (CoprodCover C) where
  coverMeet α β := ⟨fun i ↦ α.val i ⊓ᶜ β.val i,
    (α.finite_support.union β.finite_support).subset fun i hi ↦ by
      by_contra h; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
      exact hi (by rw [h.1, h.2, HasIdemCoverOne.one_meet_one])⟩
@[simp, grind =] theorem meet_val (α β : CoprodCover C) (i : I) :
    (α ⊓ᶜ β).val i = α.val i ⊓ᶜ β.val i := rfl
instance : HasIdemCoverOne (CoprodCover C) where
  one_meet_one := CoprodCover.ext (funext fun i ↦ HasIdemCoverOne.one_meet_one (C := C i))
section OrderInstances
variable [∀ i, Preorder (C i)]
instance [∀ i, IsCoverSpace (C i)] : IsCoverSpace (CoprodCover C) where
  nonempty := ⟨𝟙ᶜ⟩
  meet_assoc _ _ _ := CoprodCover.ext (funext fun _ ↦ IsCoverSpace.meet_assoc _ _ _)
  meet_le_left _ _ _ := IsCoverSpace.meet_le_left _ _
  meet_le_right _ _ _ := IsCoverSpace.meet_le_right _ _
  meet_mono ha hb i := IsCoverSpace.meet_mono (ha i) (hb i)
instance [∀ i, IsCommCoverSpace (C i)] : IsCommCoverSpace (CoprodCover C) where
  meet_comm _ _ := coverEquiv_iff.mpr fun _ ↦ IsCommCoverSpace.meet_comm _ _
instance [∀ i, IsMeetCoverSpace (C i)] : IsMeetCoverSpace (CoprodCover C) where
  le_meet h₁ h₂ i := IsMeetCoverSpace.le_meet (h₁ i) (h₂ i)
instance [∀ i, IsUnitalCoverSpace (C i)] : IsUnitalCoverSpace (CoprodCover C) where
  one_meet _ := coverEquiv_iff.mpr fun _ ↦ IsUnitalCoverSpace.one_meet _
  meet_one _ := coverEquiv_iff.mpr fun _ ↦ IsUnitalCoverSpace.meet_one _
end OrderInstances
end CoverInstances
/-- Canonical inclusion `C i → CoprodCover C`. -/
noncomputable def single (i : I) (α : C i) : CoprodCover C := by
  classical exact ⟨fun j ↦ if h : j = i then h ▸ α else 𝟙ᶜ,
    (Set.finite_singleton i).subset fun j hj ↦ by
      by_contra hne; exact hj (by simp [Set.mem_singleton_iff.not.mp hne])⟩
@[simp] theorem single_val_self (i : I) (α : C i) : (single i α).val i = α := by
  classical simp [single]
theorem single_val_ne {i j : I} (h : j ≠ i) (α : C i) : (single i α).val j = 𝟙ᶜ := by
  classical simp [single, h]
/-- Induced coproduct map $\bigoplus_i \lambda_i$ for unital maps. -/
def map (lam : ∀ i : I, C i → C i) (hlam : ∀ i, IsUnitalCoverMap (lam i))
    (α : CoprodCover C) : CoprodCover C :=
  ⟨fun i ↦ lam i (α.val i), α.finite_support.subset fun i hi h1 ↦ hi (by rw [h1, hlam i])⟩
@[simp, grind =] theorem map_val (lam : ∀ i : I, C i → C i) (hlam : ∀ i, IsUnitalCoverMap (lam i))
    (α : CoprodCover C) (i : I) : (map lam hlam α).val i = lam i (α.val i) := by rfl
/-- Induced coproduct permutation from a family of unital permutations. -/
def mapEquiv (e : ∀ i : I, Equiv.Perm (C i)) (he : ∀ i, IsUnitalCoverMap (e i)) :
    Equiv.Perm (CoprodCover C) where
  toFun := map (fun i ↦ e i) he
  invFun := map (fun i ↦ (e i).symm) fun i ↦ (e i).injective (by simp [show e i 𝟙ᶜ = 𝟙ᶜ from he i])
  left_inv α := CoprodCover.ext (funext fun i ↦ (e i).symm_apply_apply (α.val i))
  right_inv α := CoprodCover.ext (funext fun i ↦ (e i).apply_symm_apply (α.val i))
@[simp] theorem mapEquiv_apply (e : ∀ i : I, Equiv.Perm (C i)) (he : ∀ i, IsUnitalCoverMap (e i))
    (α : CoprodCover C) : mapEquiv e he α = map (fun i ↦ e i) he α := by rfl
end CoprodCover

/-- Coproduct entropy $h((\alpha_i)) = \sum_{i \in I} h_i(\alpha_i)$. -/
noncomputable def coprodEntropy {I : Type*} {C : I → Type*} [∀ i, CoverOne (C i)]
    (h : ∀ i : I, C i → ℝ≥0∞) (α : CoprodCover C) : ℝ≥0∞ := ∑' i : I, h i (α.val i)
theorem coprodEntropy_def {I : Type*} {C : I → Type*} [∀ i, CoverOne (C i)]
    (h : ∀ i : I, C i → ℝ≥0∞) : coprodEntropy h = fun α ↦ ∑' i : I, h i (α.val i) := by rfl
@[simp, grind =] theorem coprodEntropy_apply {I : Type*} {C : I → Type*} [∀ i, CoverOne (C i)]
    (h : ∀ i : I, C i → ℝ≥0∞) (α : CoprodCover C) :
    coprodEntropy h α = ∑' i : I, h i (α.val i) := by rfl

section CoprodEntropyProps
variable {I : Type*} {C : I → Type*} [∀ i, CoverOne (C i)]
/-- On a unital entropy family, `coprodEntropy h α` equals any finite sum covering the support. -/
theorem coprodEntropy_eq_finset_sum {h : ∀ i : I, C i → ℝ≥0∞} (h0 : ∀ i, h i 𝟙ᶜ = 0)
    (α : CoprodCover C) {F : Finset I} (hF : ∀ i, α.val i ≠ 𝟙ᶜ → i ∈ F) :
    coprodEntropy h α = ∑ i ∈ F, h i (α.val i) := by
  rw [coprodEntropy_apply]
  exact tsum_eq_sum fun i hi ↦ by rw [by_contra fun hne ↦ hi (hF i hne), h0 i]
theorem isFiniteEntropy_coprodEntropy {h : ∀ i : I, C i → ℝ≥0∞} (h0 : ∀ i, h i 𝟙ᶜ = 0)
    (hfin : ∀ i, IsFiniteEntropy (h i)) : IsFiniteEntropy (coprodEntropy h) := fun α ↦ by
  rw [coprodEntropy_eq_finset_sum h0 α (F := α.finite_support.toFinset) fun i hi ↦
    α.finite_support.mem_toFinset.mpr hi]
  exact ENNReal.sum_lt_top.mpr fun i _ ↦ hfin i (α.val i)
/-- Preservation of monotonicity, unitality, and all 8 morphism classes by `CoprodCover.map`. -/
theorem CoprodCover.monotone_map [∀ i, Preorder (C i)] {lam : ∀ i : I, C i → C i}
    (hu : ∀ i, IsUnitalCoverMap (lam i)) (hlam : ∀ i, Monotone (lam i)) :
    Monotone (CoprodCover.map lam hu) := fun _ _ hab i ↦ hlam i (hab i)
theorem CoprodCover.isUnitalCoverMap_map {lam : ∀ i : I, C i → C i}
    (hu : ∀ i, IsUnitalCoverMap (lam i)) : IsUnitalCoverMap (CoprodCover.map lam hu) :=
  CoprodCover.ext (funext fun i ↦ hu i)

private noncomputable def coprodTransition (C : I → Type*) [∀ i, CoverOne (C i)]
    ⦃E F : Finset I⦄ (_ : E ≤ F) (α : ProdCover (fun i : E ↦ C i.1)) :
    ProdCover (fun i : F ↦ C i.1) := by
  classical exact ⟨fun j ↦ if hj : j.1 ∈ E then α.val ⟨j.1, hj⟩ else 𝟙ᶜ⟩
private noncomputable def coprodExtend {C : I → Type*} [∀ i, CoverOne (C i)]
    (F : Finset I) (α : ProdCover (fun i : F ↦ C i.1)) : CoprodCover C := by
  classical exact ⟨fun i ↦ if hi : i ∈ F then α.val ⟨i, hi⟩ else 𝟙ᶜ,
    F.finite_toSet.subset fun i hi ↦ by
      by_contra hni; rw [Finset.mem_coe] at hni; exact hi (by simp [hni])⟩
private lemma coprodExtend_transition {C : I → Type*} [∀ i, CoverOne (C i)]
    {E F : Finset I} (hEF : E ≤ F) (α : ProdCover (fun i : E ↦ C i.1)) :
    coprodExtend F (coprodTransition C hEF α) = coprodExtend E α := by
  classical ext i; simp only [coprodExtend, coprodTransition]
  by_cases hiE : i ∈ E; · simp [hiE, hEF hiE]
  · by_cases hiF : i ∈ F <;> simp [hiE, hiF]
private lemma coprodEntropy_extend {h : ∀ i : I, C i → ℝ≥0∞} (h0 : ∀ i, h i 𝟙ᶜ = 0)
    (F : Finset I) (α : ProdCover (fun i : F ↦ C i.1)) :
    coprodEntropy h (coprodExtend F α) = prodEntropy (fun i : F ↦ h i.1) α := by
  classical rw [coprodEntropy_eq_finset_sum h0 _ (F := F) fun i hi ↦ by
    by_contra hni; exact hi (by simp [coprodExtend, hni]), prodEntropy_apply,
    ← Finset.sum_coe_sort F fun i ↦ h i ((coprodExtend F α).val i)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [coprodExtend, i.2]

section CoprodMeetProps
variable [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)] [∀ i, HasIdemCoverOne (C i)]
instance isEntropyFn_coprodEntropy (h : ∀ i : I, C i → ℝ≥0∞) [∀ i, IsEntropyFn (h i)] :
    IsEntropyFn (coprodEntropy h) where
  anti hab := tsum_le_tsum fun i ↦ IsEntropyFn.anti (hab i)
  meet_add_le α β :=
    (tsum_le_tsum fun i ↦ IsEntropyFn.meet_add_le (α.val i) (β.val i)).trans_eq tsum_add
theorem isUnitalEntropyFn_coprodEntropy {h : ∀ i : I, C i → ℝ≥0∞}
    (hh : ∀ i, IsUnitalEntropyFn (h i)) : IsUnitalEntropyFn (coprodEntropy h) :=
  have _ : ∀ i, IsEntropyFn (h i) := fun i ↦ (hh i).1
  ⟨inferInstance, by simp [coprodEntropy_apply, fun i ↦ (hh i).2]⟩
/-- Canonical inclusion `CoprodCover.single i` is an entropy homomorphism. -/
theorem CoprodCover.isEntropyHom_single {h : ∀ i : I, C i → ℝ≥0∞} (h0 : ∀ i, h i 𝟙ᶜ = 0) (i : I) :
    IsEntropyHom (h i) (coprodEntropy h) (CoprodCover.single i) := by
  refine ⟨fun α β hab j ↦ ?_, fun α β ↦ ?_, fun α ↦ ?_⟩
  · by_cases hj : j = i; · subst hj; simpa using hab
    · rw [single_val_ne hj, single_val_ne hj]
  · refine (show single i (α ⊓ᶜ β) = single i α ⊓ᶜ single i β by
      ext j; by_cases hj : j = i; · subst hj; simp
      · simp [single_val_ne hj, HasIdemCoverOne.one_meet_one]) ▸ coverEquiv_rfl
  · rw [coprodEntropy_eq_finset_sum h0 _ (F := {i}) fun j hj ↦ by
      by_contra hne; exact hj (single_val_ne (Finset.mem_singleton.not.mp hne) α),
      Finset.sum_singleton, single_val_self]
section CoprodMapClasses
variable {h : ∀ i : I, C i → ℝ≥0∞} {lam : ∀ i : I, C i → C i} (hu : ∀ i, IsUnitalCoverMap (lam i))
theorem CoprodCover.isCoverMorphism_map (hlam : ∀ i, IsCoverMorphism (lam i)) :
    IsCoverMorphism (CoprodCover.map lam hu) :=
  ⟨monotone_map hu fun i ↦ (hlam i).1, fun _ _ ↦ coverEquiv_iff.mpr fun i ↦ (hlam i).2 _ _⟩
theorem CoprodCover.isLowerMap_map (hlam : ∀ i, IsLowerMap (h i) (h i) (lam i)) :
    IsLowerMap (coprodEntropy h) (coprodEntropy h) (CoprodCover.map lam hu) :=
  ⟨monotone_map hu fun i ↦ (hlam i).1, fun _ _ i ↦ (hlam i).2.1 _ _,
    fun _ ↦ tsum_le_tsum fun i ↦ (hlam i).2.2 _⟩
theorem CoprodCover.isLowerMorphism_map (hlam : ∀ i, IsLowerMorphism (h i) (h i) (lam i)) :
    IsLowerMorphism (coprodEntropy h) (coprodEntropy h) (CoprodCover.map lam hu) :=
  let hc := isCoverMorphism_map hu fun i ↦ (hlam i).toIsCoverMorphism
  ⟨hc.1, hc.2, fun _ ↦ tsum_le_tsum fun i ↦ (hlam i).2.2 _⟩
theorem CoprodCover.isUpperMap_map (hlam : ∀ i, IsUpperMap (h i) (h i) (lam i)) :
    IsUpperMap (coprodEntropy h) (coprodEntropy h) (CoprodCover.map lam hu) :=
  ⟨monotone_map hu fun i ↦ (hlam i).1, fun _ _ i ↦ (hlam i).2.1 _ _,
    fun _ ↦ tsum_le_tsum fun i ↦ (hlam i).2.2 _⟩
theorem CoprodCover.isUpperMorphism_map (hlam : ∀ i, IsUpperMorphism (h i) (h i) (lam i)) :
    IsUpperMorphism (coprodEntropy h) (coprodEntropy h) (CoprodCover.map lam hu) :=
  let hc := isCoverMorphism_map hu fun i ↦ (hlam i).toIsCoverMorphism
  ⟨hc.1, hc.2, fun _ ↦ tsum_le_tsum fun i ↦ (hlam i).2.2 _⟩
theorem CoprodCover.isEntropyHom_map (hlam : ∀ i, IsEntropyHom (h i) (h i) (lam i)) :
    IsEntropyHom (coprodEntropy h) (coprodEntropy h) (CoprodCover.map lam hu) :=
  let hc := isCoverMorphism_map hu fun i ↦ (hlam i).toIsCoverMorphism
  ⟨hc.1, hc.2, fun _ ↦ by
    simp only [coprodEntropy_apply, map_val]; congr 1; funext i; exact (hlam i).2.2 _⟩
theorem CoprodCover.isEntropyIso_mapEquiv {e : ∀ i : I, Equiv.Perm (C i)}
    (heu : ∀ i, IsUnitalCoverMap (e i)) (he : ∀ i, IsEntropyIso (h i) (h i) (e i)) :
    IsEntropyIso (coprodEntropy h) (coprodEntropy h) (CoprodCover.mapEquiv e heu) :=
  ⟨isEntropyHom_map heu fun i ↦ (he i).1,
   isEntropyHom_map (fun i ↦ (e i).injective (by simp [show e i 𝟙ᶜ = 𝟙ᶜ from heu i]))
     fun i ↦ (he i).2⟩
end CoprodMapClasses

private lemma abstractEntropy_coprodCover_eq_iSup_finset [∀ i, IsCoverSpace (C i)]
    {h : ∀ i : I, C i → ℝ≥0∞} (hh : ∀ i, IsUnitalEntropyFn (h i)) {lam : ∀ i : I, C i → C i}
    (hu : ∀ i, IsUnitalCoverMap (lam i)) (hmono : ∀ i, Monotone (lam i)) :
    abstractEntropy (coprodEntropy h) (CoprodCover.map lam hu) = ⨆ F : Finset I,
      abstractEntropy (prodEntropy fun i : F ↦ h i.1) (ProdCover.map fun i : F ↦ lam i.1) := by
  classical
  have _ : ∀ i, IsEntropyFn (h i) := fun i ↦ (hh i).1
  have h0 : ∀ i, h i 𝟙ᶜ = 0 := fun i ↦ (hh i).2
  have hsupp (γ : CoprodCover C) {i : I} (hi : i ∉ γ.finite_support.toFinset) : γ.val i = 𝟙ᶜ :=
    by_contra fun hne ↦ hi (γ.finite_support.mem_toFinset.mpr hne)
  let φ := coprodTransition C
  have hcoh : IsCoherentFamily φ := fun E F _ hEF _ α ↦ by
    ext j; simp only [φ, coprodTransition]; by_cases hjE : j.1 ∈ E; · simp [hjE, hEF hjE]
    · by_cases hjF : j.1 ∈ F <;> simp [hjE, hjF]
  have hstrict : IsStrictMeetFamily φ :=
    ⟨fun _ _ _ _ _ hab j ↦ by
       simp only [φ, coprodTransition]; split_ifs with hj <;> [exact hab ⟨j.1, hj⟩; rfl],
     fun _ _ _ _ _ ↦ by
       ext j; simp only [φ, coprodTransition, ProdCover.meet_val]
       split_ifs <;> [rfl; exact (HasIdemCoverOne.one_meet_one (C := C j.1)).symm]⟩
  let D : StrictDirectedCoverFamily (Finset I) (fun F ↦ ProdCover fun i : F ↦ C i.1) :=
    ⟨φ, hcoh, hstrict⟩
  let hP (F : Finset I) := prodEntropy (fun i : F ↦ h i.1)
  let lamP (F : Finset I) := ProdCover.map (fun i : F ↦ lam i.1)
  have hhφ : ∀ ⦃E F : Finset I⦄ (hEF : E ≤ F) (α : ProdCover fun i : E ↦ C i.1),
      hP F (D.map hEF α) = hP E α := fun _ _ hEF _ ↦ by
    dsimp only [hP, D, φ]
    rw [← coprodEntropy_extend h0, coprodExtend_transition hEF, coprodEntropy_extend h0]
  have hcomp : IsCompatibleFamily D.map lamP := fun _ _ _ _ ↦ by
    ext j; simp only [D, φ, lamP, coprodTransition, ProdCover.map_val]
    split_ifs <;> [rfl; exact (hu j.1).symm]
  let toF (x : StrictDirectLimit D) : CoprodCover C := Quot.lift (fun p ↦ coprodExtend p.1 p.2)
    (fun _ _ ⟨_, hEK, hFK, h⟩ ↦ by
      dsimp only [D, φ] at h
      rw [← coprodExtend_transition hEK, ← coprodExtend_transition hFK, h]) x.toQuot
  have toF_of (F : Finset I) (α : ProdCover fun i : F ↦ C i.1) :
      toF (StrictDirectLimit.of D F α) = coprodExtend F α := by rw [StrictDirectLimit.of_def]
  let e : StrictDirectLimit D ≃ CoprodCover C :=
    { toFun := toF
      invFun := fun γ ↦ StrictDirectLimit.of D γ.finite_support.toFinset ⟨fun i ↦ γ.val i.1⟩
      left_inv := StrictDirectLimit.ind fun F α ↦ by
        rw [toF_of]; let γ := coprodExtend F α
        have hsub : γ.finite_support.toFinset ≤ F := fun i hi ↦ by
          by_contra hni
          exact (γ.finite_support.mem_toFinset.mp hi) (by simp [γ, coprodExtend, hni])
        refine StrictDirectLimit.of_eq_of_iff.mpr ⟨F, hsub, le_rfl, ?_⟩
        ext j; simp only [D, φ, coprodTransition, j.2, ↓reduceDIte]; split_ifs with hj
        · simp [coprodExtend, j.2]
        · have h1 := hsupp γ hj; simp only [γ, coprodExtend, j.2, ↓reduceDIte] at h1; exact h1.symm
      right_inv := fun γ ↦ by
        rw [toF_of]; ext i; simp only [coprodExtend]
        split_ifs with hi <;> [rfl; exact (hsupp γ hi).symm] }
  have he_of (F : Finset I) (α : ProdCover fun i : F ↦ C i.1) :
      e (StrictDirectLimit.of D F α) = coprodExtend F α := toF_of F α
  have hbi : IsBiMonotone e := by
    refine ⟨fun x y ↦ ?_, fun γ₁ γ₂ hγ ↦ ?_⟩
    · induction x using StrictDirectLimit.ind with | _ _ _ =>
      induction y using StrictDirectLimit.ind with | _ _ _ =>
      intro hxy; obtain ⟨_, hEK, hFK, hle⟩ := StrictDirectLimit.of_le_of_iff.mp hxy
      rw [he_of, he_of, ← coprodExtend_transition hEK, ← coprodExtend_transition hFK]
      intro i; simp only [coprodExtend]; split_ifs with hi <;> [exact hle ⟨i, hi⟩; rfl]
    · refine StrictDirectLimit.of_le_of_iff.mpr ⟨_, Finset.subset_union_left,
        Finset.subset_union_right, fun j ↦ ?_⟩
      have hv (γ : CoprodCover C) (hEK : γ.finite_support.toFinset ≤ _) :
          (D.map hEK ⟨fun i ↦ γ.val i.1⟩).val j = γ.val j.1 := by
        simp only [D, φ, coprodTransition]; split_ifs with hj <;> [rfl; exact (hsupp γ hj).symm]
      rw [hv γ₁ Finset.subset_union_left, hv γ₂ Finset.subset_union_right]; exact hγ j.1
  have hconn : IsConnection (strictDirectLimitEntropy D hP) (coprodEntropy h)
      (StrictDirectLimit.map D lamP) (CoprodCover.map lam hu) e := by
    refine ⟨⟨hbi.1, fun x y ↦ ?_, StrictDirectLimit.ind fun _ _ ↦ by
      rw [he_of, strictDirectLimitEntropy_of hhφ, coprodEntropy_extend h0]⟩,
      StrictDirectLimit.ind fun F α ↦ ?_⟩
    · induction x using StrictDirectLimit.ind with | _ E α =>
      induction y using StrictDirectLimit.ind with | _ F β =>
      rw [StrictDirectLimit.of_meet_of (k := E ∪ F) Finset.subset_union_left
        Finset.subset_union_right, he_of, he_of, he_of]
      refine (show coprodExtend (E ∪ F)
          (D.map Finset.subset_union_left α ⊓ᶜ D.map Finset.subset_union_right β) =
          coprodExtend E α ⊓ᶜ coprodExtend F β by
        rw [← coprodExtend_transition (F := E ∪ F) Finset.subset_union_left α,
          ← coprodExtend_transition (F := E ∪ F) Finset.subset_union_right β]
        ext i; simp only [coprodExtend, CoprodCover.meet_val, ProdCover.meet_val]
        split_ifs <;> [rfl; exact (HasIdemCoverOne.one_meet_one (C := C i)).symm]) ▸ coverEquiv_rfl
    · rw [StrictDirectLimit.map_of hcomp, he_of, he_of]
      refine (show coprodExtend F (lamP F α) = CoprodCover.map lam hu (coprodExtend F α) by
        ext i; simp only [coprodExtend, CoprodCover.map_val, lamP, ProdCover.map_val]
        split_ifs <;> [rfl; exact (hu i).symm]) ▸ coverEquiv_rfl
  rw [← abstractEntropy_eq_of_areConjugate
    ⟨e, (isConnection_iff_isConjugation_of_biMonotone hbi).mp hconn⟩
    (CoprodCover.monotone_map hu hmono)]
  exact abstractEntropy_strictDirectLimit_map hhφ
    (fun F ↦ ProdCover.monotone_map fun i ↦ hmono i.1) hcomp
/-- Coproduct entropy upper bound. -/
theorem abstractEntropy_coprodCover_map_le [∀ i, IsCoverSpace (C i)] {h : ∀ i : I, C i → ℝ≥0∞}
    (hh : ∀ i, IsUnitalEntropyFn (h i)) {lam : ∀ i : I, C i → C i}
    (hu : ∀ i, IsUnitalCoverMap (lam i)) (hmono : ∀ i, Monotone (lam i)) :
    abstractEntropy (coprodEntropy h) (CoprodCover.map lam hu) ≤
      ∑' i : I, abstractEntropy (h i) (lam i) := by
  rw [abstractEntropy_coprodCover_eq_iSup_finset hh hu hmono, tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ (abstractEntropy_prodCover_map_le _ _).trans ?_
  rw [Finset.sum_coe_sort F fun i ↦ abstractEntropy (h i) (lam i)]
  exact le_iSup (fun s : Finset I ↦ ∑ i ∈ s, abstractEntropy (h i) (lam i)) F
/-- Coproduct entropy equality for unital lower maps. -/
theorem abstractEntropy_coprodCover_map_eq [∀ i, IsCoverSpace (C i)] {h : ∀ i : I, C i → ℝ≥0∞}
    (hh : ∀ i, IsUnitalEntropyFn (h i)) {lam : ∀ i : I, C i → C i}
    (hu : ∀ i, IsUnitalCoverMap (lam i)) (hlam : ∀ i, IsLowerMap (h i) (h i) (lam i)) :
    abstractEntropy (coprodEntropy h) (CoprodCover.map lam hu) =
      ∑' i : I, abstractEntropy (h i) (lam i) := by
  have _ : ∀ i, IsEntropyFn (h i) := fun i ↦ (hh i).1
  rw [abstractEntropy_coprodCover_eq_iSup_finset hh hu (fun i ↦ (hlam i).1), tsum_eq_iSup_sum]
  congr 1; funext F
  rw [abstractEntropy_prodCover_map_eq (fun i : F ↦ hlam i.1),
    Finset.sum_coe_sort F fun i ↦ abstractEntropy (h i) (lam i)]
end CoprodMeetProps
/-- Erratum witness for : without `HasIdemCoverOne`, finite-support tuples
in a product of unital entropy spaces need not be closed under coordinatewise meet. -/
theorem exists_coprodCover_not_closed_under_meet_without_idem :
    ∃ (C : ℕ → Type) (_ : ∀ n, Preorder (C n)) (_ : ∀ n, CoverMeet (C n))
      (_ : ∀ n, CoverOne (C n)) (_ : ∀ n, IsCoverSpace (C n)) (_ : ∀ n, IsUnitalCoverSpace (C n))
      (h : ∀ n, C n → ℝ≥0∞) (_ : ∀ n, IsUnitalEntropyFn (h n)) (α : ∀ n, C n),
      {n : ℕ | α n ≠ 𝟙ᶜ}.Finite ∧ ¬ {n : ℕ | α n ⊓ᶜ α n ≠ 𝟙ᶜ}.Finite := by
  let _instP : Preorder Bool :=
    { le := fun _ _ ↦ True, lt := fun _ _ ↦ False, le_refl := fun _ ↦ trivial,
      le_trans := fun _ _ _ _ _ ↦ trivial, lt_iff_le_not_ge := fun _ _ ↦ by simp }
  let _instM : CoverMeet Bool := ⟨fun _ _ ↦ false⟩
  let _instO : CoverOne Bool := ⟨true⟩; let h0 : Bool → ℝ≥0∞ := fun _ ↦ 0
  refine ⟨fun _ ↦ Bool, fun _ ↦ _instP, fun _ ↦ _instM, fun _ ↦ _instO,
    fun _ ↦ ⟨⟨true⟩, fun _ _ _ ↦ rfl, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩,
    fun _ ↦ ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ ⟨trivial, trivial⟩⟩,
    fun _ ↦ h0, fun _ ↦ ⟨⟨fun _ ↦ le_rfl, fun _ _ ↦ by simp [h0]⟩, rfl⟩,
    fun _ ↦ true, by simp [_instO], ?_⟩
  rw [show {n : ℕ | ((true : Bool) ⊓ᶜ true) ≠ (𝟙ᶜ : Bool)} = Set.univ by
    ext n; simp [_instM, _instO]]
  exact Set.infinite_univ
end CoprodEntropyProps
end Coproducts

/-! ### Binary Products and $f$-Products -/

section BinaryProductsAndFProducts
/-- Monotone, subadditive coupling $f : [0,\infty]^2 \to [0,\infty]$. -/
def IsEntropyCoupling (f : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  (∀ ⦃a₁ a₂ b₁ b₂ : ℝ≥0∞⦄, a₁ ≤ b₁ → a₂ ≤ b₂ → f a₁ a₂ ≤ f b₁ b₂) ∧
  (∀ a₁ a₂ b₁ b₂ : ℝ≥0∞, f (a₁ + b₁) (a₂ + b₂) ≤ f a₁ a₂ + f b₁ b₂)
@[simp, grind =] theorem isEntropyCoupling_iff {f : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} :
    IsEntropyCoupling f ↔
      (∀ ⦃a₁ a₂ b₁ b₂ : ℝ≥0∞⦄, a₁ ≤ b₁ → a₂ ≤ b₂ → f a₁ a₂ ≤ f b₁ b₂) ∧
      (∀ a₁ a₂ b₁ b₂ : ℝ≥0∞, f (a₁ + b₁) (a₂ + b₂) ≤ f a₁ a₂ + f b₁ b₂) := by rfl
theorem isEntropyCoupling_add : IsEntropyCoupling (· + ·) :=
  ⟨fun _ _ _ _ ha hb ↦ add_le_add ha hb, fun _ _ _ _ ↦ by rw [add_add_add_comm]⟩
theorem isEntropyCoupling_max : IsEntropyCoupling max :=
  ⟨fun _ _ _ _ ha hb ↦ max_le_max ha hb, fun _ _ _ _ ↦
    max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_le_add (le_max_right _ _) (le_max_right _ _))⟩
/-- `extLogSumExp` is a monotone, subadditive coupling. -/
theorem isEntropyCoupling_extLogSumExp : IsEntropyCoupling extLogSumExp :=
  ⟨fun _ _ _ _ ha hb ↦ extLogSumExp_monotone ha hb, extLogSumExp_subadditive⟩
/-- Binary product cover space $\mathscr{C}_1 \times \mathscr{C}_2$. -/
@[ext] structure BinProdCover (C₁ C₂ : Type*) where
  /-- First coordinate cover. -/
  fst : C₁
  /-- Second coordinate cover. -/
  snd : C₂

namespace BinProdCover
variable {C₁ C₂ : Type*}
instance [LE C₁] [LE C₂] : LE (BinProdCover C₁ C₂) where le p q := p.fst ≤ q.fst ∧ p.snd ≤ q.snd
@[simp, grind =] theorem le_iff [LE C₁] [LE C₂] {p q : BinProdCover C₁ C₂} :
    p ≤ q ↔ p.fst ≤ q.fst ∧ p.snd ≤ q.snd := Iff.rfl
instance [Preorder C₁] [Preorder C₂] : Preorder (BinProdCover C₁ C₂) where
  le := (· ≤ ·); le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
instance [PartialOrder C₁] [PartialOrder C₂] : PartialOrder (BinProdCover C₁ C₂) where
  le_antisymm _ _ h₁ h₂ := BinProdCover.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2)
@[grind =] theorem coverEquiv_iff [LE C₁] [LE C₂] {p q : BinProdCover C₁ C₂} :
    p ≈ᶜ q ↔ p.fst ≈ᶜ q.fst ∧ p.snd ≈ᶜ q.snd :=
  ⟨fun h ↦ ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩, fun h ↦ ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩⟩
instance [CoverMeet C₁] [CoverMeet C₂] : CoverMeet (BinProdCover C₁ C₂) where
  coverMeet p q := ⟨p.fst ⊓ᶜ q.fst, p.snd ⊓ᶜ q.snd⟩
@[simp, grind =] theorem meet_fst [CoverMeet C₁] [CoverMeet C₂] (p q : BinProdCover C₁ C₂) :
    (p ⊓ᶜ q).fst = p.fst ⊓ᶜ q.fst := rfl
@[simp, grind =] theorem meet_snd [CoverMeet C₁] [CoverMeet C₂] (p q : BinProdCover C₁ C₂) :
    (p ⊓ᶜ q).snd = p.snd ⊓ᶜ q.snd := rfl
instance [CoverOne C₁] [CoverOne C₂] : CoverOne (BinProdCover C₁ C₂) where coverOne := ⟨𝟙ᶜ, 𝟙ᶜ⟩
@[simp, grind =] theorem one_fst [CoverOne C₁] [CoverOne C₂] :
    (𝟙ᶜ : BinProdCover C₁ C₂).fst = 𝟙ᶜ := rfl
@[simp, grind =] theorem one_snd [CoverOne C₁] [CoverOne C₂] :
    (𝟙ᶜ : BinProdCover C₁ C₂).snd = 𝟙ᶜ := rfl
section CoverInstances
variable [Preorder C₁] [CoverMeet C₁] [Preorder C₂] [CoverMeet C₂]
instance [IsCoverSpace C₁] [IsCoverSpace C₂] : IsCoverSpace (BinProdCover C₁ C₂) where
  nonempty := ⟨⟨Classical.choice (IsCoverSpace.nonempty (C := C₁)),
    Classical.choice (IsCoverSpace.nonempty (C := C₂))⟩⟩
  meet_assoc _ _ _ :=
    BinProdCover.ext (IsCoverSpace.meet_assoc _ _ _) (IsCoverSpace.meet_assoc _ _ _)
  meet_le_left _ _ := ⟨IsCoverSpace.meet_le_left _ _, IsCoverSpace.meet_le_left _ _⟩
  meet_le_right _ _ := ⟨IsCoverSpace.meet_le_right _ _, IsCoverSpace.meet_le_right _ _⟩
  meet_mono ha hb := ⟨IsCoverSpace.meet_mono ha.1 hb.1, IsCoverSpace.meet_mono ha.2 hb.2⟩
instance [IsCommCoverSpace C₁] [IsCommCoverSpace C₂] : IsCommCoverSpace (BinProdCover C₁ C₂) where
  meet_comm _ _ :=
    coverEquiv_iff.mpr ⟨IsCommCoverSpace.meet_comm _ _, IsCommCoverSpace.meet_comm _ _⟩
instance [IsMeetCoverSpace C₁] [IsMeetCoverSpace C₂] : IsMeetCoverSpace (BinProdCover C₁ C₂) where
  le_meet h₁ h₂ := ⟨IsMeetCoverSpace.le_meet h₁.1 h₂.1, IsMeetCoverSpace.le_meet h₁.2 h₂.2⟩
instance [CoverOne C₁] [IsUnitalCoverSpace C₁] [CoverOne C₂] [IsUnitalCoverSpace C₂] :
    IsUnitalCoverSpace (BinProdCover C₁ C₂) where
  one_meet _ := coverEquiv_iff.mpr ⟨IsUnitalCoverSpace.one_meet _, IsUnitalCoverSpace.one_meet _⟩
  meet_one _ := coverEquiv_iff.mpr ⟨IsUnitalCoverSpace.meet_one _, IsUnitalCoverSpace.meet_one _⟩
end CoverInstances
instance [CoverMeet C₁] [CoverOne C₁] [HasIdemCoverOne C₁] [CoverMeet C₂] [CoverOne C₂]
    [HasIdemCoverOne C₂] : HasIdemCoverOne (BinProdCover C₁ C₂) where
  one_meet_one := BinProdCover.ext HasIdemCoverOne.one_meet_one HasIdemCoverOne.one_meet_one
/-- Induced binary product map $\lambda_1 \times \lambda_2$. -/
def map (lam₁ : C₁ → C₁) (lam₂ : C₂ → C₂) (p : BinProdCover C₁ C₂) : BinProdCover C₁ C₂ :=
  ⟨lam₁ p.fst, lam₂ p.snd⟩
theorem map_def (lam₁ : C₁ → C₁) (lam₂ : C₂ → C₂) :
    map lam₁ lam₂ = fun p ↦ ⟨lam₁ p.fst, lam₂ p.snd⟩ := by rfl
@[simp, grind =] theorem map_fst (lam₁ : C₁ → C₁) (lam₂ : C₂ → C₂) (p : BinProdCover C₁ C₂) :
    (map lam₁ lam₂ p).fst = lam₁ p.fst := by rfl
@[simp, grind =] theorem map_snd (lam₁ : C₁ → C₁) (lam₂ : C₂ → C₂) (p : BinProdCover C₁ C₂) :
    (map lam₁ lam₂ p).snd = lam₂ p.snd := by rfl
/-- Induced binary product permutation from two permutations. -/
def mapEquiv (e₁ : Equiv.Perm C₁) (e₂ : Equiv.Perm C₂) : Equiv.Perm (BinProdCover C₁ C₂) where
  toFun := map e₁ e₂; invFun := map e₁.symm e₂.symm
  left_inv p := BinProdCover.ext (e₁.symm_apply_apply p.fst) (e₂.symm_apply_apply p.snd)
  right_inv p := BinProdCover.ext (e₁.apply_symm_apply p.fst) (e₂.apply_symm_apply p.snd)
@[simp] theorem mapEquiv_apply (e₁ : Equiv.Perm C₁) (e₂ : Equiv.Perm C₂) (p : BinProdCover C₁ C₂) :
    mapEquiv e₁ e₂ p = map e₁ e₂ p := by rfl
@[simp] theorem mapEquiv_symm_apply (e₁ : Equiv.Perm C₁) (e₂ : Equiv.Perm C₂)
    (p : BinProdCover C₁ C₂) : (mapEquiv e₁ e₂).symm p = map e₁.symm e₂.symm p := by rfl
@[simp] theorem map_iterate_fst (lam₁ : C₁ → C₁) (lam₂ : C₂ → C₂) (p : BinProdCover C₁ C₂) (k : ℕ) :
    ((map lam₁ lam₂)^[k] p).fst = lam₁^[k] p.fst :=
  Function.Semiconj.iterate_right (f := BinProdCover.fst) (fun _ ↦ rfl) k p
@[simp] theorem map_iterate_snd (lam₁ : C₁ → C₁) (lam₂ : C₂ → C₂) (p : BinProdCover C₁ C₂) (k : ℕ) :
    ((map lam₁ lam₂)^[k] p).snd = lam₂^[k] p.snd :=
  Function.Semiconj.iterate_right (f := BinProdCover.snd) (fun _ ↦ rfl) k p
section MeetHelpers
variable [CoverMeet C₁] [CoverMeet C₂]
theorem iterMeet_fst (g : ℕ → BinProdCover C₁ C₂) (n m : ℕ) :
    (iterMeet g n m).fst = iterMeet (fun k ↦ (g k).fst) n m :=
  iterMeet_map_eq BinProdCover.fst (fun _ _ ↦ rfl) g n m
theorem iterMeet_snd (g : ℕ → BinProdCover C₁ C₂) (n m : ℕ) :
    (iterMeet g n m).snd = iterMeet (fun k ↦ (g k).snd) n m :=
  iterMeet_map_eq BinProdCover.snd (fun _ _ ↦ rfl) g n m
@[simp] theorem dynCover_map_fst (lam₁ : C₁ → C₁) (lam₂ : C₂ → C₂) (p : BinProdCover C₁ C₂)
    (n m : ℕ) : (dynCover (map lam₁ lam₂) p n m).fst = dynCover lam₁ p.fst n m := by
  rw [dynCover_def, dynCover_def, iterMeet_fst]; congr 1; funext k; exact map_iterate_fst _ _ _ k
@[simp] theorem dynCover_map_snd (lam₁ : C₁ → C₁) (lam₂ : C₂ → C₂) (p : BinProdCover C₁ C₂)
    (n m : ℕ) : (dynCover (map lam₁ lam₂) p n m).snd = dynCover lam₂ p.snd n m := by
  rw [dynCover_def, dynCover_def, iterMeet_snd]; congr 1; funext k; exact map_iterate_snd _ _ _ k
end MeetHelpers
end BinProdCover

/-- $f$-product entropy function $h_f(\alpha_1, \alpha_2) = f(h_1(\alpha_1), h_2(\alpha_2))$. -/
def fProdEntropy {C₁ C₂ : Type*} (f : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (h₁ : C₁ → ℝ≥0∞) (h₂ : C₂ → ℝ≥0∞)
    (p : BinProdCover C₁ C₂) : ℝ≥0∞ := f (h₁ p.fst) (h₂ p.snd)
theorem fProdEntropy_def {C₁ C₂ : Type*} (f : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (h₁ : C₁ → ℝ≥0∞)
    (h₂ : C₂ → ℝ≥0∞) : fProdEntropy f h₁ h₂ = fun p ↦ f (h₁ p.fst) (h₂ p.snd) := by rfl
@[simp, grind =] theorem fProdEntropy_apply {C₁ C₂ : Type*} (f : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞)
    (h₁ : C₁ → ℝ≥0∞) (h₂ : C₂ → ℝ≥0∞) (p : BinProdCover C₁ C₂) :
    fProdEntropy f h₁ h₂ p = f (h₁ p.fst) (h₂ p.snd) := by rfl

section FProdProps
variable {C₁ C₂ : Type*}
/-- Preservation of monotonicity, unitality, and all 8 morphism classes by `BinProdCover.map`. -/
theorem BinProdCover.monotone_map [Preorder C₁] [Preorder C₂] {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂}
    (h₁ : Monotone lam₁) (h₂ : Monotone lam₂) : Monotone (BinProdCover.map lam₁ lam₂) :=
  fun _ _ hpq ↦ ⟨h₁ hpq.1, h₂ hpq.2⟩
theorem BinProdCover.isUnitalCoverMap_map [CoverOne C₁] [CoverOne C₂] {lam₁ : C₁ → C₁}
    {lam₂ : C₂ → C₂} (h₁ : IsUnitalCoverMap lam₁) (h₂ : IsUnitalCoverMap lam₂) :
    IsUnitalCoverMap (BinProdCover.map lam₁ lam₂) := BinProdCover.ext h₁ h₂
section FProdMapClasses
variable [Preorder C₁] [CoverMeet C₁] [Preorder C₂] [CoverMeet C₂] {f : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
  {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂}
/-- The $f$-product of entropy functions with a coupling `f` is an entropy function. -/
theorem isEntropyFn_fProdEntropy (hf : IsEntropyCoupling f) [IsEntropyFn h₁] [IsEntropyFn h₂] :
    IsEntropyFn (fProdEntropy f h₁ h₂) where
  anti hpq := hf.1 (IsEntropyFn.anti hpq.1) (IsEntropyFn.anti hpq.2)
  meet_add_le p q :=
    (hf.1 (IsEntropyFn.meet_add_le p.fst q.fst) (IsEntropyFn.meet_add_le p.snd q.snd)).trans
      (hf.2 _ _ _ _)
theorem BinProdCover.isCoverMorphism_map (h₁ : IsCoverMorphism lam₁) (h₂ : IsCoverMorphism lam₂) :
    IsCoverMorphism (BinProdCover.map lam₁ lam₂) :=
  ⟨monotone_map h₁.1 h₂.1, fun p q ↦ coverEquiv_iff.mpr ⟨h₁.2 p.fst q.fst, h₂.2 p.snd q.snd⟩⟩
theorem BinProdCover.isLowerMap_map (hf : IsEntropyCoupling f) (hl₁ : IsLowerMap h₁ h₁ lam₁)
    (hl₂ : IsLowerMap h₂ h₂ lam₂) :
    IsLowerMap (fProdEntropy f h₁ h₂) (fProdEntropy f h₁ h₂) (BinProdCover.map lam₁ lam₂) :=
  ⟨monotone_map hl₁.1 hl₂.1, fun _ _ ↦ ⟨hl₁.2.1 _ _, hl₂.2.1 _ _⟩,
   fun _ ↦ hf.1 (hl₁.2.2 _) (hl₂.2.2 _)⟩
theorem BinProdCover.isLowerMorphism_map (hf : IsEntropyCoupling f)
    (hl₁ : IsLowerMorphism h₁ h₁ lam₁) (hl₂ : IsLowerMorphism h₂ h₂ lam₂) :
    IsLowerMorphism (fProdEntropy f h₁ h₂) (fProdEntropy f h₁ h₂) (BinProdCover.map lam₁ lam₂) :=
  let hc := isCoverMorphism_map hl₁.toIsCoverMorphism hl₂.toIsCoverMorphism
  ⟨hc.1, hc.2, fun _ ↦ hf.1 (hl₁.2.2 _) (hl₂.2.2 _)⟩
theorem BinProdCover.isUpperMap_map (hf : IsEntropyCoupling f) (hl₁ : IsUpperMap h₁ h₁ lam₁)
    (hl₂ : IsUpperMap h₂ h₂ lam₂) :
    IsUpperMap (fProdEntropy f h₁ h₂) (fProdEntropy f h₁ h₂) (BinProdCover.map lam₁ lam₂) :=
  ⟨monotone_map hl₁.1 hl₂.1, fun _ _ ↦ ⟨hl₁.2.1 _ _, hl₂.2.1 _ _⟩,
   fun _ ↦ hf.1 (hl₁.2.2 _) (hl₂.2.2 _)⟩
theorem BinProdCover.isUpperMorphism_map (hf : IsEntropyCoupling f)
    (hl₁ : IsUpperMorphism h₁ h₁ lam₁) (hl₂ : IsUpperMorphism h₂ h₂ lam₂) :
    IsUpperMorphism (fProdEntropy f h₁ h₂) (fProdEntropy f h₁ h₂) (BinProdCover.map lam₁ lam₂) :=
  let hc := isCoverMorphism_map hl₁.toIsCoverMorphism hl₂.toIsCoverMorphism
  ⟨hc.1, hc.2, fun _ ↦ hf.1 (hl₁.2.2 _) (hl₂.2.2 _)⟩
theorem BinProdCover.isEntropyHom_map (hl₁ : IsEntropyHom h₁ h₁ lam₁)
    (hl₂ : IsEntropyHom h₂ h₂ lam₂) :
    IsEntropyHom (fProdEntropy f h₁ h₂) (fProdEntropy f h₁ h₂) (BinProdCover.map lam₁ lam₂) :=
  let hc := isCoverMorphism_map hl₁.toIsCoverMorphism hl₂.toIsCoverMorphism
  ⟨hc.1, hc.2, fun _ ↦ by simp only [fProdEntropy_apply, map_fst, map_snd, hl₁.2.2, hl₂.2.2]⟩
theorem BinProdCover.isEntropyIso_mapEquiv {e₁ : Equiv.Perm C₁} {e₂ : Equiv.Perm C₂}
    (he₁ : IsEntropyIso h₁ h₁ e₁) (he₂ : IsEntropyIso h₂ h₂ e₂) :
    IsEntropyIso (fProdEntropy f h₁ h₂) (fProdEntropy f h₁ h₂) (BinProdCover.mapEquiv e₁ e₂) :=
  ⟨isEntropyHom_map he₁.1 he₂.1, isEntropyHom_map he₁.2 he₂.2⟩

/-- Relative entropy of a log-sum-exp product of lower maps. -/
theorem relEntropy_extLogSumExp_map [IsCoverSpace C₁] [IsCoverSpace C₂] [IsEntropyFn h₁]
    [IsEntropyFn h₂] (hl₁ : IsLowerMap h₁ h₁ lam₁) (hl₂ : IsLowerMap h₂ h₂ lam₂)
    (p : BinProdCover C₁ C₂) :
    relEntropy (fProdEntropy extLogSumExp h₁ h₂) (BinProdCover.map lam₁ lam₂) p =
      max (relEntropy h₁ lam₁ p.fst) (relEntropy h₂ lam₂ p.snd) := by
  have ht := tendsto_div_extLogSumExp (tendsto_relEntropy_of_isLowerMap hl₁ p.fst)
    (tendsto_relEntropy_of_isLowerMap hl₂ p.snd)
  rw [relEntropy_def, show (fun n : ℕ ↦ fProdEntropy extLogSumExp h₁ h₂
      (dynCover (BinProdCover.map lam₁ lam₂) p 0 (n - 1)) / (n : ℝ≥0∞)) =
      fun n : ℕ ↦ extLogSumExp (h₁ (dynCover lam₁ p.fst 0 (n - 1)))
        (h₂ (dynCover lam₂ p.snd 0 (n - 1))) / (n : ℝ≥0∞) from
    funext fun n ↦ by simp [fProdEntropy_apply, BinProdCover.dynCover_map_fst,
      BinProdCover.dynCover_map_snd], ht.limsup_eq]
/-- Total entropy of a log-sum-exp product of lower maps. -/
theorem abstractEntropy_extLogSumExp_map [IsCoverSpace C₁] [IsCoverSpace C₂] [IsEntropyFn h₁]
    [IsEntropyFn h₂] (hl₁ : IsLowerMap h₁ h₁ lam₁) (hl₂ : IsLowerMap h₂ h₂ lam₂) :
    abstractEntropy (fProdEntropy extLogSumExp h₁ h₂) (BinProdCover.map lam₁ lam₂) =
      max (abstractEntropy h₁ lam₁) (abstractEntropy h₂ lam₂) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [abstractEntropy_def]
    exact iSup_le fun p ↦ (relEntropy_extLogSumExp_map hl₁ hl₂ p).le.trans
      (max_le_max (relEntropy_le_abstractEntropy _ _ _) (relEntropy_le_abstractEntropy _ _ _))
  · obtain ⟨β₀⟩ := IsCoverSpace.nonempty (C := C₂); rw [abstractEntropy_def]
    exact iSup_le fun α ↦ (le_max_left _ _).trans
      ((relEntropy_extLogSumExp_map hl₁ hl₂ ⟨α, β₀⟩).symm.le.trans
        (relEntropy_le_abstractEntropy _ _ _))
  · obtain ⟨α₀⟩ := IsCoverSpace.nonempty (C := C₁); rw [abstractEntropy_def]
    exact iSup_le fun β ↦ (le_max_right _ _).trans
      ((relEntropy_extLogSumExp_map hl₁ hl₂ ⟨α₀, β⟩).symm.le.trans
        (relEntropy_le_abstractEntropy _ _ _))
end FProdMapClasses

/-- Binary additive product entropy upper bound (universe-polymorphic). -/
theorem abstractEntropy_binProdCover_add_map_le [CoverMeet C₁] [CoverMeet C₂]
    (h₁ : C₁ → ℝ≥0∞) (h₂ : C₂ → ℝ≥0∞) (lam₁ : C₁ → C₁) (lam₂ : C₂ → C₂) :
    abstractEntropy (fProdEntropy (· + ·) h₁ h₂) (BinProdCover.map lam₁ lam₂) ≤
      abstractEntropy h₁ lam₁ + abstractEntropy h₂ lam₂ := by
  rw [abstractEntropy_def]; refine iSup_le fun p ↦ ?_
  refine (?_ : _ ≤ relEntropy h₁ lam₁ p.fst + relEntropy h₂ lam₂ p.snd).trans
    (add_le_add (relEntropy_le_abstractEntropy _ _ _) (relEntropy_le_abstractEntropy _ _ _))
  simp only [relEntropy_def, fProdEntropy_apply, BinProdCover.dynCover_map_fst,
    BinProdCover.dynCover_map_snd, ENNReal.add_div]
  exact limsup_add_le Filter.atTop _ _
/-- Binary additive product entropy equality for lower maps (universe-polymorphic). -/
theorem abstractEntropy_binProdCover_add_map_eq [Preorder C₁] [CoverMeet C₁] [IsCoverSpace C₁]
    [Preorder C₂] [CoverMeet C₂] [IsCoverSpace C₂] {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞}
    [IsEntropyFn h₁] [IsEntropyFn h₂] {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂}
    (hl₁ : IsLowerMap h₁ h₁ lam₁) (hl₂ : IsLowerMap h₂ h₂ lam₂) :
    abstractEntropy (fProdEntropy (· + ·) h₁ h₂) (BinProdCover.map lam₁ lam₂) =
      abstractEntropy h₁ lam₁ + abstractEntropy h₂ lam₂ := by
  refine le_antisymm (abstractEntropy_binProdCover_add_map_le h₁ h₂ lam₁ lam₂) ?_
  have _ : Nonempty C₁ := IsCoverSpace.nonempty; have _ : Nonempty C₂ := IsCoverSpace.nonempty
  rw [abstractEntropy_def, abstractEntropy_def, ENNReal.iSup_add]
  refine iSup_le fun α ↦ ?_; rw [ENNReal.add_iSup]; refine iSup_le fun β ↦ ?_
  have ht := (tendsto_relEntropy_of_isLowerMap hl₁ α).add (tendsto_relEntropy_of_isLowerMap hl₂ β)
  have hrel : relEntropy (fProdEntropy (· + ·) h₁ h₂) (BinProdCover.map lam₁ lam₂) ⟨α, β⟩ =
      relEntropy h₁ lam₁ α + relEntropy h₂ lam₂ β := by
    rw [relEntropy_def, show (fun n : ℕ ↦ fProdEntropy (· + ·) h₁ h₂
        (dynCover (BinProdCover.map lam₁ lam₂) ⟨α, β⟩ 0 (n - 1)) / (n : ℝ≥0∞)) =
        fun n : ℕ ↦ h₁ (dynCover lam₁ α 0 (n - 1)) / (n : ℝ≥0∞) +
          h₂ (dynCover lam₂ β 0 (n - 1)) / (n : ℝ≥0∞) from
      funext fun n ↦ by simp [fProdEntropy_apply, BinProdCover.dynCover_map_fst,
        BinProdCover.dynCover_map_snd, ENNReal.add_div], ht.limsup_eq]
  exact hrel.symm.le.trans (relEntropy_le_abstractEntropy _ _ _)

section BoolFin2Equivs
variable {C : Bool → Type*}
/-- Equivalence `BinProdCover (C true) (C false) ≃ ProdCover C` for any `Bool`-indexed family. -/
def BinProdCover.equivProdCoverBool : BinProdCover (C true) (C false) ≃ ProdCover C :=
  ⟨fun p ↦ ⟨fun | true => p.fst | false => p.snd⟩, fun α ↦ ⟨α.val true, α.val false⟩,
   fun _ ↦ rfl, fun _ ↦ ProdCover.ext (funext fun b ↦ by cases b <;> rfl)⟩
@[simp] theorem BinProdCover.equivProdCoverBool_apply_true (p : BinProdCover (C true) (C false)) :
    (equivProdCoverBool p).val true = p.fst := by rfl
@[simp] theorem BinProdCover.equivProdCoverBool_apply_false (p : BinProdCover (C true) (C false)) :
    (equivProdCoverBool p).val false = p.snd := by rfl
theorem BinProdCover.isEntropyIso_equivProdCoverBool [∀ b, Preorder (C b)] [∀ b, CoverMeet (C b)]
    (h : ∀ b : Bool, C b → ℝ≥0∞) :
    IsEntropyIso (fProdEntropy (· + ·) (h true) (h false)) (prodEntropy h)
      (BinProdCover.equivProdCoverBool (C := C)) :=
  ⟨⟨fun _ _ hpq b ↦ by cases b <;> [exact hpq.2; exact hpq.1],
    fun _ _ ↦ ProdCover.coverEquiv_iff.mpr fun b ↦ by cases b <;> exact coverEquiv_rfl,
    fun _ ↦ by rw [prodEntropy_apply, Fintype.sum_bool]; rfl⟩,
   ⟨fun _ _ hab ↦ ⟨hab true, hab false⟩, fun _ _ ↦ coverEquiv_rfl,
    fun _ ↦ by rw [prodEntropy_apply, Fintype.sum_bool]; rfl⟩⟩
/-- Equivalence `BinProdCover (C true) (C false) ≃ CoprodCover C` for any `Bool`-indexed family. -/
def BinProdCover.equivCoprodBool [∀ b, CoverOne (C b)] :
    BinProdCover (C true) (C false) ≃ CoprodCover C :=
  ⟨fun p ↦ ⟨fun | true => p.fst | false => p.snd, Set.toFinite _⟩,
   fun α ↦ ⟨α.val true, α.val false⟩, fun _ ↦ rfl,
   fun _ ↦ CoprodCover.ext (funext fun b ↦ by cases b <;> rfl)⟩
@[simp] theorem BinProdCover.equivCoprodBool_apply_true [∀ b, CoverOne (C b)]
    (p : BinProdCover (C true) (C false)) : (equivCoprodBool p).val true = p.fst := by rfl
@[simp] theorem BinProdCover.equivCoprodBool_apply_false [∀ b, CoverOne (C b)]
    (p : BinProdCover (C true) (C false)) : (equivCoprodBool p).val false = p.snd := by rfl
theorem BinProdCover.isEntropyIso_equivCoprodBool [∀ b, Preorder (C b)] [∀ b, CoverMeet (C b)]
    [∀ b, CoverOne (C b)] [∀ b, HasIdemCoverOne (C b)] (h : ∀ b : Bool, C b → ℝ≥0∞) :
    IsEntropyIso (fProdEntropy (· + ·) (h true) (h false)) (coprodEntropy h)
      (BinProdCover.equivCoprodBool (C := C)) :=
  ⟨⟨fun _ _ hpq b ↦ by cases b <;> [exact hpq.2; exact hpq.1],
    fun _ _ ↦ CoprodCover.coverEquiv_iff.mpr fun b ↦ by cases b <;> exact coverEquiv_rfl,
    fun _ ↦ by rw [coprodEntropy_apply, tsum_fintype, Fintype.sum_bool]; rfl⟩,
   ⟨fun _ _ hab ↦ ⟨hab true, hab false⟩, fun _ _ ↦ coverEquiv_rfl,
    fun _ ↦ by rw [coprodEntropy_apply, tsum_fintype, Fintype.sum_bool]; rfl⟩⟩
end BoolFin2Equivs
/-- Equivalence `BinProdCover (C 0) (C 1) ≃ ProdCover C` for any `Fin 2`-indexed family. -/
def BinProdCover.equivProdCoverFin2 {C : Fin 2 → Type*} : BinProdCover (C 0) (C 1) ≃ ProdCover C :=
  ⟨fun p ↦ ⟨fun | ⟨0, _⟩ => p.fst | ⟨1, _⟩ => p.snd⟩, fun α ↦ ⟨α.val 0, α.val 1⟩,
   fun _ ↦ rfl, fun _ ↦ ProdCover.ext (funext fun i ↦ by fin_cases i <;> rfl)⟩
@[simp] theorem BinProdCover.equivProdCoverFin2_apply_zero {C : Fin 2 → Type*}
    (p : BinProdCover (C 0) (C 1)) : (equivProdCoverFin2 p).val 0 = p.fst := by rfl
@[simp] theorem BinProdCover.equivProdCoverFin2_apply_one {C : Fin 2 → Type*}
    (p : BinProdCover (C 0) (C 1)) : (equivProdCoverFin2 p).val 1 = p.snd := by rfl
theorem BinProdCover.isEntropyIso_equivProdCoverFin2 {C : Fin 2 → Type*} [∀ i, Preorder (C i)]
    [∀ i, CoverMeet (C i)] (h : ∀ i : Fin 2, C i → ℝ≥0∞) :
    IsEntropyIso (fProdEntropy (· + ·) (h 0) (h 1)) (prodEntropy h)
      (BinProdCover.equivProdCoverFin2 (C := C)) :=
  ⟨⟨fun _ _ hpq i ↦ by fin_cases i <;> [exact hpq.1; exact hpq.2],
    fun _ _ ↦ ProdCover.coverEquiv_iff.mpr fun i ↦ by fin_cases i <;> exact coverEquiv_rfl,
    fun _ ↦ by rw [prodEntropy_apply, Fin.sum_univ_two]; rfl⟩,
   ⟨fun _ _ hab ↦ ⟨hab 0, hab 1⟩, fun _ _ ↦ coverEquiv_rfl,
    fun _ ↦ by rw [prodEntropy_apply, Fin.sum_univ_two]; rfl⟩⟩
end FProdProps
end BinaryProductsAndFProducts

end Papers.arxiv_2203_10394
