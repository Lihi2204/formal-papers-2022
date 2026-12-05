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

public import Papers.arxiv_2203_10394.AbstractExpansiveness
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Torsion

import Mathlib.Data.ZMod.Defs
import Mathlib.Order.Filter.ENNReal

/-!
# Algebraic Entropies and Expansiveness

Formalization of Mauricio Achigar's *Abstract entropy and expansiveness* (`arXiv:2203.10394`),
Section 4.5: Weiss' algebraic entropy, Peters' algebraic entropy,
adjoint algebraic entropy, backward Weiss' algebraic entropy (including a witness that the
backward action is a lower map but not a cover morphism), and algebraic expansivity with the
right Bernoulli shift example. All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2203_10394`:

- Endomorphism iterates: `endPow`, `endPow_zero`, `endPow_succ`, `endPow_one`, `endPow_apply`,
  `endPow_succ_right`, `endPow_injective`, `endPow_eq_addMonoidEnd_pow`.
- Weiss' algebraic entropy: `FinAddSubgroup`, `weissCoverH`, `isUnitalEntropyFn_weissCoverH`,
  `isFiniteEntropy_weissCoverH`, `weissMap`, `isLowerMorphism_weissMap`,
  `isUnitalCoverMap_weissMap`, `weissAlgEntropy`, `toAddSubgroup_dynCover_weissMap`,
  `toAddSubgroup_dynCover_weissMap_sub_one`, `weissCoverH_dynCover_subadditive`,
  `tendsto_relEntropy_weissMap`, `relEntropy_weissMap_eq_iInf`, `weissAlgEntropy_id`,
  `weissAlgEntropy_pow`.
- Peters' algebraic entropy: `ZeroMemFinset`, `not_isMeetCoverSpace_zeroMemFinset_int`,
  `petersCoverH`, `isUnitalEntropyFn_petersCoverH`, `isFiniteEntropy_petersCoverH`, `petersMap`,
  `isLowerMorphism_petersMap`, `isUnitalCoverMap_petersMap`, `petersAlgEntropy`,
  `petersCoverH_dynCover_subadditive`, `tendsto_relEntropy_petersMap`,
  `relEntropy_petersMap_eq_iInf`, `petersAlgEntropy_pow_of_pos`, `petersAlgEntropy_id`,
  `petersAlgEntropy_pow`.
- Adjoint algebraic entropy: `FinIndexAddSubgroup`, `adjointCoverH`,
  `isUnitalEntropyFn_adjointCoverH`, `isFiniteEntropy_adjointCoverH`, `adjointMap`,
  `isLowerMorphism_adjointMap`, `isUnitalCoverMap_adjointMap`, `adjointAlgEntropy`,
  `toAddSubgroup_dynCover_adjointMap`, `adjointCoverH_dynCover_subadditive`,
  `tendsto_relEntropy_adjointMap`, `relEntropy_adjointMap_eq_iInf`, `adjointAlgEntropy_id`,
  `adjointAlgEntropy_pow`.
- Backward Weiss' algebraic entropy: `backwardWeissMap`, `isLowerMap_backwardWeissMap`,
  `isUnitalCoverMap_backwardWeissMap`, `exists_injective_backwardWeissMap_not_isCoverMorphism`,
  `backwardWeissAlgEntropy`, `toAddSubgroup_dynCover_backwardWeissMap`,
  `weissCoverH_dynCover_backward_subadditive`, `tendsto_relEntropy_backwardWeissMap`,
  `relEntropy_backwardWeissMap_eq_iInf`, `backwardWeissAlgEntropy_id`,
  `backwardWeissAlgEntropy_pow`.
- Algebraic expansivity and Bernoulli shift: `IsAlgPosGenerator`, `IsAlgPosExpansive`,
  `isAlgPosGenerator_iff`, `isAlgPosGenerator_of_iSup_eq_top`,
  `isAlgPosGenerator_iff_iSup_eq_top_of_isAddTorsion`,
  `isAlgPosExpansive_iff_exists_iSup_eq_top_of_isAddTorsion`,
  `weissAlgEntropy_eq_relEntropy_of_isAlgPosGenerator`,
  `weissAlgEntropy_lt_top_of_isAlgPosExpansive`, `algBernoulliShift`, `coordZeroFinSubgroup`,
  `algBernoulliShift_injective`, `isAlgPosGenerator_algBernoulliShift`,
  `isAlgPosExpansive_algBernoulliShift`, `weissAlgEntropy_algBernoulliShift`,
  `backwardWeissAlgEntropy_algBernoulliShift`.

## Source correspondence

Corresponds to `main.tex`, Section 4.5: , , and
. For Peters' algebraic entropy, finite subsets are restricted to
those containing `0` (`ZeroMemFinset`), following the standard convention so that `E, F ⊆ E + F`
satisfies `[c1]` and `{0}` acts as the cover unit.

## Formalization Notes

None.
-/

public section

open Filter Function
open scoped ENNReal Topology

namespace Papers.arxiv_2203_10394

/-! ### Iterated Group Endomorphisms -/

section EndPow

variable {G : Type*} [AddCommGroup G]

/-- The `k`-th iterate $\varphi^k : G \to+ G$ of an additive group endomorphism. -/
def endPow (φ : G →+ G) : ℕ → (G →+ G)
  | 0 => AddMonoidHom.id G
  | k + 1 => φ.comp (endPow φ k)

/-- Zero-th endomorphism iterate is the identity. -/
@[simp] theorem endPow_zero (φ : G →+ G) : endPow φ 0 = AddMonoidHom.id G := by rfl
/-- Recursive step for `endPow`. -/
@[simp] theorem endPow_succ (φ : G →+ G) (k : ℕ) :
    endPow φ (k + 1) = φ.comp (endPow φ k) := by rfl
/-- First endomorphism iterate is `φ`. -/
theorem endPow_one (φ : G →+ G) : endPow φ 1 = φ := by
  rw [endPow_succ, endPow_zero, AddMonoidHom.comp_id]
/-- Evaluation of `endPow φ k` coincides with function iteration `φ^[k]`. -/
@[simp] theorem endPow_apply (φ : G →+ G) (k : ℕ) (x : G) : endPow φ k x = φ^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [endPow_succ, AddMonoidHom.comp_apply, ih, Function.iterate_succ_apply']
/-- Right-composition form of the successor step for `endPow`. -/
theorem endPow_succ_right (φ : G →+ G) (k : ℕ) : endPow φ (k + 1) = (endPow φ k).comp φ := by
  ext x; rw [endPow_apply, AddMonoidHom.comp_apply, endPow_apply, Function.iterate_succ_apply]
/-- Iterates of an injective endomorphism remain injective. -/
theorem endPow_injective {φ : G →+ G} (hφ : Function.Injective φ) (k : ℕ) :
    Function.Injective (endPow φ k) := by
  have hfun : (⇑(endPow φ k) : G → G) = φ^[k] := funext (endPow_apply φ k)
  rw [hfun]; exact hφ.iterate k
/-- Pointwise agreement of `endPow` with powers in `AddMonoid.End G`. -/
theorem endPow_eq_addMonoidEnd_pow (φ : AddMonoid.End G) (k : ℕ) (x : G) :
    endPow (φ : G →+ G) k x = (φ ^ k) x := by
  rw [AddMonoid.End.coe_pow]; exact endPow_apply (φ : G →+ G) k x

end EndPow

/-! ### Weiss' Algebraic Entropy -/

section WeissAlgebraicEntropy

/-- A finite subgroup of an abelian group, forming the cover space for Weiss' algebraic entropy. -/
@[ext] structure FinAddSubgroup (G : Type*) [AddCommGroup G] where
  /-- The underlying additive subgroup. -/
  toAddSubgroup : AddSubgroup G
  /-- Finiteness of the subgroup. -/
  finite : Finite toAddSubgroup

private lemma addSubgroup_sup_surj {G : Type*} [AddCommGroup G] (E F : AddSubgroup G) :
    Function.Surjective (fun p : E × F ↦
      (⟨p.1.1 + p.2.1, AddSubgroup.mem_sup.mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩ :
        (E ⊔ F : AddSubgroup G))) := by
  rintro ⟨x, hx⟩; obtain ⟨e, he, f, hf, rfl⟩ := AddSubgroup.mem_sup.mp hx
  exact ⟨(⟨e, he⟩, ⟨f, hf⟩), rfl⟩

private lemma natCard_sup_addSubgroup_le {G : Type*} [AddCommGroup G] {E F : AddSubgroup G}
    (hE : Finite E) (hF : Finite F) :
    Nat.card (E ⊔ F : AddSubgroup G) ≤ Nat.card E * Nat.card F := by
  rw [← Nat.card_prod]; exact Nat.card_le_card_of_surjective _ (addSubgroup_sup_surj E F)

namespace FinAddSubgroup

variable {G : Type*} [AddCommGroup G]

/-- Reversed inclusion partial order on finite subgroups. -/
instance instPartialOrder : PartialOrder (FinAddSubgroup G) where
  le E F := F.toAddSubgroup ≤ E.toAddSubgroup
  le_refl _ := le_rfl
  le_trans _ _ _ hEF hFK := hFK.trans hEF
  le_antisymm _ _ hEF hFE := FinAddSubgroup.ext (le_antisymm hFE hEF)

/-- Characterization of refinement on `FinAddSubgroup G`. -/
@[simp, grind =] theorem le_iff {E F : FinAddSubgroup G} :
    E ≤ F ↔ F.toAddSubgroup ≤ E.toAddSubgroup := Iff.rfl

/-- Cover meet on finite subgroups given by subgroup sum `E + F = E ⊔ F`. -/
instance instCoverMeet : CoverMeet (FinAddSubgroup G) where
  coverMeet E F := ⟨E.toAddSubgroup ⊔ F.toAddSubgroup, by
    have := E.finite; have := F.finite
    exact Finite.of_surjective _ (addSubgroup_sup_surj E.toAddSubgroup F.toAddSubgroup)⟩

/-- Underlying subgroup of a cover meet in `FinAddSubgroup G`. -/
@[simp, grind =] theorem toAddSubgroup_coverMeet (E F : FinAddSubgroup G) :
    (E ⊓ᶜ F).toAddSubgroup = E.toAddSubgroup ⊔ F.toAddSubgroup := by rfl

/-- Cover unit on finite subgroups given by the trivial subgroup `⊥`. -/
instance instCoverOne : CoverOne (FinAddSubgroup G) where coverOne := ⟨⊥, inferInstance⟩

/-- Underlying subgroup of the cover unit in `FinAddSubgroup G`. -/
@[simp, grind =] theorem toAddSubgroup_coverOne :
    (𝟙ᶜ : FinAddSubgroup G).toAddSubgroup = ⊥ := by rfl

/-- `FinAddSubgroup G` is a cover space. -/
instance instIsCoverSpace : IsCoverSpace (FinAddSubgroup G) where
  nonempty := ⟨𝟙ᶜ⟩
  meet_assoc _ _ _ := FinAddSubgroup.ext (by simp only [toAddSubgroup_coverMeet, sup_assoc])
  meet_le_left _ _ := le_iff.mpr (by rw [toAddSubgroup_coverMeet]; exact le_sup_left)
  meet_le_right _ _ := le_iff.mpr (by rw [toAddSubgroup_coverMeet]; exact le_sup_right)
  meet_mono hE hF := le_iff.mpr (by
    rw [toAddSubgroup_coverMeet, toAddSubgroup_coverMeet]
    exact sup_le_sup (le_iff.mp hE) (le_iff.mp hF))

/-- `FinAddSubgroup G` is a meet cover space. -/
instance instIsMeetCoverSpace : IsMeetCoverSpace (FinAddSubgroup G) where
  le_meet hE hF := le_iff.mpr (by
    rw [toAddSubgroup_coverMeet]; exact sup_le (le_iff.mp hE) (le_iff.mp hF))

/-- `FinAddSubgroup G` is a unital cover space. -/
instance instIsUnitalCoverSpace : IsUnitalCoverSpace (FinAddSubgroup G) where
  one_meet E := coverEquiv_iff_eq.mpr (FinAddSubgroup.ext (by
    rw [toAddSubgroup_coverMeet, toAddSubgroup_coverOne, bot_sup_eq]))
  meet_one E := coverEquiv_iff_eq.mpr (FinAddSubgroup.ext (by
    rw [toAddSubgroup_coverMeet, toAddSubgroup_coverOne, sup_bot_eq]))

/-- Underlying subgroup of an iterated meet in `FinAddSubgroup G`. -/
theorem toAddSubgroup_iterMeet (f : ℕ → FinAddSubgroup G) (m : ℕ) :
    (iterMeet f 0 m).toAddSubgroup = ⨆ k ≤ m, (f k).toAddSubgroup := by
  induction m with
  | zero =>
    rw [iterMeet_self]
    exact le_antisymm (le_iSup₂_of_le 0 le_rfl le_rfl)
      (iSup₂_le fun k hk ↦ by rw [Nat.le_zero.mp hk])
  | succ m ih =>
    rw [iterMeet_succ_right f (Nat.zero_le m), toAddSubgroup_coverMeet, ih]
    refine le_antisymm
      (sup_le (iSup₂_le fun k hk ↦ le_iSup₂_of_le k (Nat.le_succ_of_le hk) le_rfl)
        (le_iSup₂_of_le (m + 1) le_rfl le_rfl)) (iSup₂_le fun k hk ↦ ?_)
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact le_sup_of_le_left (le_iSup₂_of_le k (Nat.lt_succ_iff.mp hlt) le_rfl)
    · exact le_sup_right

end FinAddSubgroup

variable {G : Type*} [AddCommGroup G]

/-- Entropy function $h_G(F) = \log |F|$ on finite subgroups of `G`. -/
noncomputable def weissCoverH (F : FinAddSubgroup G) : ℝ≥0∞ :=
  extLog (Nat.card F.toAddSubgroup : ℕ∞)

/-- Definitional unfolding of `weissCoverH`. -/
theorem weissCoverH_def (F : FinAddSubgroup G) :
    weissCoverH F = extLog (Nat.card F.toAddSubgroup : ℕ∞) := by rfl

/-- `weissCoverH` vanishes on the trivial subgroup `𝟙ᶜ`. -/
@[simp] theorem weissCoverH_coverOne : weissCoverH (𝟙ᶜ : FinAddSubgroup G) = 0 := by
  rw [weissCoverH_def, FinAddSubgroup.toAddSubgroup_coverOne,
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩, Nat.cast_one, extLog_one]

/-- `weissCoverH` is an entropy function on `FinAddSubgroup G`. -/
instance isEntropyFn_weissCoverH : IsEntropyFn (weissCoverH (G := G)) where
  anti {E F} hEF := by
    have := E.finite
    exact extLog_le_extLog (Nat.cast_le.mpr (Nat.card_le_card_of_injective
      (AddSubgroup.inclusion hEF) (AddSubgroup.inclusion_injective hEF)))
  meet_add_le E F := by
    refine (extLog_le_extLog (Nat.cast_le.mpr
      (natCard_sup_addSubgroup_le E.finite F.finite))).trans ?_
    rw [Nat.cast_mul]; exact extLog_mul_le _ _

/-- `weissCoverH` is a unital entropy function on `FinAddSubgroup G`. -/
theorem isUnitalEntropyFn_weissCoverH : IsUnitalEntropyFn (weissCoverH (G := G)) :=
  ⟨inferInstance, weissCoverH_coverOne⟩
/-- `weissCoverH` is a finite entropy function on `FinAddSubgroup G`. -/
theorem isFiniteEntropy_weissCoverH : IsFiniteEntropy (weissCoverH (G := G)) :=
  fun _ ↦ extLog_lt_top_iff.mpr (ENat.natCast_lt_top _)

/-- Forward image action $\lambda_\varphi(F) = \varphi(F)$ of an endomorphism on finite
subgroups. -/
def weissMap (φ : G →+ G) (F : FinAddSubgroup G) : FinAddSubgroup G :=
  ⟨F.toAddSubgroup.map φ, by
    have := F.finite
    refine Finite.of_surjective (fun x : F.toAddSubgroup ↦
      (⟨φ x.1, AddSubgroup.mem_map_of_mem φ x.2⟩ : F.toAddSubgroup.map φ)) ?_
    rintro ⟨y, hy⟩; obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.mp hy; exact ⟨⟨x, hx⟩, rfl⟩⟩

/-- Underlying subgroup of `weissMap φ F`. -/
@[simp, grind =] theorem toAddSubgroup_weissMap (φ : G →+ G) (F : FinAddSubgroup G) :
    (weissMap φ F).toAddSubgroup = F.toAddSubgroup.map φ := by rfl
/-- `weissMap` sends the identity endomorphism to `id`. -/
theorem weissMap_id : weissMap (AddMonoidHom.id G) = id := by
  funext F; exact FinAddSubgroup.ext (AddSubgroup.map_id F.toAddSubgroup)
/-- `weissMap` is covariant with respect to endomorphism composition. -/
theorem weissMap_comp (φ ψ : G →+ G) : weissMap (φ.comp ψ) = weissMap φ ∘ weissMap ψ := by
  funext F; exact FinAddSubgroup.ext (AddSubgroup.map_map F.toAddSubgroup φ ψ).symm
/-- `weissMap` intertwines endomorphism iterates with function iteration. -/
theorem weissMap_endPow (φ : G →+ G) (m : ℕ) : weissMap (endPow φ m) = (weissMap φ)^[m] := by
  induction m with
  | zero => exact weissMap_id
  | succ m ih => rw [endPow_succ, weissMap_comp, ih, Function.iterate_succ']

/-- `weissMap φ` is a lower morphism. -/
theorem isLowerMorphism_weissMap (φ : G →+ G) :
    IsLowerMorphism weissCoverH weissCoverH (weissMap φ) := by
  refine ⟨fun _ _ hEF ↦ AddSubgroup.map_mono hEF, fun E F ↦
    coverEquiv_iff_eq.mpr (FinAddSubgroup.ext (AddSubgroup.map_sup _ _ φ)), fun F ↦ ?_⟩
  have := F.finite
  refine extLog_le_extLog (Nat.cast_le.mpr (Nat.card_le_card_of_surjective
    (fun x : F.toAddSubgroup ↦
      (⟨φ x.1, AddSubgroup.mem_map_of_mem φ x.2⟩ : F.toAddSubgroup.map φ)) ?_))
  rintro ⟨y, hy⟩; obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.mp hy; exact ⟨⟨x, hx⟩, rfl⟩

/-- `weissMap φ` preserves the cover unit `𝟙ᶜ`. -/
theorem isUnitalCoverMap_weissMap (φ : G →+ G) : IsUnitalCoverMap (weissMap φ) :=
  FinAddSubgroup.ext (AddSubgroup.map_bot φ)

/-- Weiss' algebraic entropy $h(\varphi) = h_G(\lambda_\varphi)$ of an endomorphism of an abelian
group. -/
noncomputable def weissAlgEntropy (φ : G →+ G) : ℝ≥0∞ :=
  abstractEntropy weissCoverH (weissMap φ)
/-- Definitional unfolding of `weissAlgEntropy`. -/
theorem weissAlgEntropy_def (φ : G →+ G) :
    weissAlgEntropy φ = abstractEntropy weissCoverH (weissMap φ) := by rfl

/-- Explicit dynamical cover formula for `weissMap`: the `m`-step dynamical cover is the sum
$\sum_{k=0}^m \varphi^k F$. -/
theorem toAddSubgroup_dynCover_weissMap (φ : G →+ G) (F : FinAddSubgroup G) (m : ℕ) :
    (dynCover (weissMap φ) F 0 m).toAddSubgroup = ⨆ k ≤ m, F.toAddSubgroup.map (endPow φ k) := by
  rw [dynCover_def, FinAddSubgroup.toAddSubgroup_iterMeet]
  refine iSup_congr fun k ↦ iSup_congr fun _ ↦ ?_
  rw [← weissMap_endPow φ k, toAddSubgroup_weissMap]

/-- Explicit `n`-step Weiss dynamical cover formula $\sum_{k=0}^{n-1} \varphi^k F$ for `1 ≤ n`. -/
theorem toAddSubgroup_dynCover_weissMap_sub_one (φ : G →+ G) (F : FinAddSubgroup G)
    {n : ℕ} (hn : 1 ≤ n) :
    (dynCover (weissMap φ) F 0 (n - 1)).toAddSubgroup =
      ⨆ k < n, F.toAddSubgroup.map (endPow φ k) := by
  rw [toAddSubgroup_dynCover_weissMap]
  refine iSup_congr fun k ↦ ?_
  have hiff : k ≤ n - 1 ↔ k < n := by omega
  simp only [hiff]

/-- Subadditivity of Weiss dynamical cover entropies. -/
theorem weissCoverH_dynCover_subadditive (φ : G →+ G) (F : FinAddSubgroup G)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    weissCoverH (dynCover (weissMap φ) F 0 (m + n - 1)) ≤
      weissCoverH (dynCover (weissMap φ) F 0 (m - 1)) +
        weissCoverH (dynCover (weissMap φ) F 0 (n - 1)) :=
  entropy_dynCover_subadditive (isLowerMorphism_weissMap φ).toIsLowerMap F hm hn

/-- Fekete convergence of relative Weiss algebraic entropy. -/
theorem tendsto_relEntropy_weissMap (φ : G →+ G) (F : FinAddSubgroup G) :
    Filter.Tendsto
      (fun n : ℕ ↦ weissCoverH (dynCover (weissMap φ) F 0 (n - 1)) / (n : ℝ≥0∞))
      Filter.atTop (𝓝 (relEntropy weissCoverH (weissMap φ) F)) :=
  tendsto_relEntropy_of_isLowerMap (isLowerMorphism_weissMap φ).toIsLowerMap F

/-- Infimum characterization of relative Weiss algebraic entropy. -/
theorem relEntropy_weissMap_eq_iInf (φ : G →+ G) (F : FinAddSubgroup G) :
    relEntropy weissCoverH (weissMap φ) F =
      ⨅ n : {n : ℕ // 1 ≤ n},
        weissCoverH (dynCover (weissMap φ) F 0 (n.1 - 1)) / (n.1 : ℝ≥0∞) :=
  relEntropy_eq_iInf_of_isLowerMap (isLowerMorphism_weissMap φ).toIsLowerMap F

/-- The identity endomorphism has zero Weiss algebraic entropy. -/
theorem weissAlgEntropy_id : weissAlgEntropy (AddMonoidHom.id G) = 0 := by
  rw [weissAlgEntropy_def, weissMap_id]
  exact abstractEntropy_id_eq_zero_of_isMeet isFiniteEntropy_weissCoverH

/-- Logarithmic law for Weiss' algebraic entropy. -/
theorem weissAlgEntropy_pow (φ : G →+ G) (m : ℕ) :
    weissAlgEntropy (endPow φ m) = (m : ℝ≥0∞) * weissAlgEntropy φ := by
  rw [weissAlgEntropy_def, weissMap_endPow, weissAlgEntropy_def]
  exact abstractEntropy_iterate_of_isMeet_of_isFinite isFiniteEntropy_weissCoverH
    (isLowerMorphism_weissMap φ).toIsLowerMap m

end WeissAlgebraicEntropy

/-! ### Peters' Algebraic Entropy -/

section PetersAlgebraicEntropy

/-- A finite subset of an abelian group containing `0`, forming the cover space for Peters'
algebraic entropy. -/
@[ext] structure ZeroMemFinset (G : Type*) [AddCommGroup G] where
  /-- The underlying finite subset. -/
  toFinset : Finset G
  /-- Membership of the identity element `0`. -/
  zero_mem : (0 : G) ∈ toFinset

namespace ZeroMemFinset

variable {G : Type*} [AddCommGroup G]

/-- Reversed inclusion partial order on `ZeroMemFinset G`: `E ≤ F ↔ F.toFinset ⊆ E.toFinset`. -/
instance instPartialOrder : PartialOrder (ZeroMemFinset G) where
  le E F := F.toFinset ⊆ E.toFinset
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ hEF hFK := hFK.trans hEF
  le_antisymm _ _ hEF hFE := ZeroMemFinset.ext (Finset.Subset.antisymm hFE hEF)

/-- Characterization of refinement on `ZeroMemFinset G`. -/
@[simp, grind =] theorem le_iff {E F : ZeroMemFinset G} :
    E ≤ F ↔ F.toFinset ⊆ E.toFinset := Iff.rfl

/-- Cover meet on `ZeroMemFinset G` given by pointwise sum `E + F`. -/
noncomputable instance instCoverMeet : CoverMeet (ZeroMemFinset G) where
  coverMeet E F := by
    classical
    exact ⟨Finset.image₂ (· + ·) E.toFinset F.toFinset,
      Finset.mem_image₂.mpr ⟨0, E.zero_mem, 0, F.zero_mem, add_zero 0⟩⟩

/-- Membership characterization for the cover meet in `ZeroMemFinset G`. -/
@[simp, grind =] theorem mem_toFinset_coverMeet {E F : ZeroMemFinset G} {x : G} :
    x ∈ (E ⊓ᶜ F).toFinset ↔ ∃ a ∈ E.toFinset, ∃ b ∈ F.toFinset, a + b = x := by
  classical
  change x ∈ Finset.image₂ (· + ·) E.toFinset F.toFinset ↔ _
  exact Finset.mem_image₂

/-- Cardinality bound for pointwise sum on `ZeroMemFinset G`. -/
theorem card_coverMeet_le (E F : ZeroMemFinset G) :
    (E ⊓ᶜ F).toFinset.card ≤ E.toFinset.card * F.toFinset.card := by
  classical
  change (Finset.image₂ (· + ·) E.toFinset F.toFinset).card ≤ _
  exact Finset.card_image₂_le _ _ _

/-- Cover unit on `ZeroMemFinset G` given by `{0}`. -/
instance instCoverOne : CoverOne (ZeroMemFinset G) where
  coverOne := ⟨{0}, Finset.mem_singleton_self 0⟩
/-- Underlying finset of the cover unit in `ZeroMemFinset G`. -/
@[simp, grind =] theorem toFinset_coverOne : (𝟙ᶜ : ZeroMemFinset G).toFinset = {0} := by rfl

/-- `ZeroMemFinset G` is a cover space. -/
instance instIsCoverSpace : IsCoverSpace (ZeroMemFinset G) where
  nonempty := ⟨𝟙ᶜ⟩
  meet_assoc E F K := by
    ext x; simp only [mem_toFinset_coverMeet]; constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      exact ⟨a, ha, b + c, ⟨b, hb, c, hc, rfl⟩, (add_assoc a b c).symm⟩
    · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c, hc, add_assoc a b c⟩
  meet_le_left E F x hx := mem_toFinset_coverMeet.mpr ⟨x, hx, 0, F.zero_mem, add_zero x⟩
  meet_le_right E F y hy := mem_toFinset_coverMeet.mpr ⟨0, E.zero_mem, y, hy, zero_add y⟩
  meet_mono hE hF x hx := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_toFinset_coverMeet.mp hx
    exact mem_toFinset_coverMeet.mpr ⟨a, hE ha, b, hF hb, rfl⟩

/-- `ZeroMemFinset G` is a commutative cover space. -/
instance instIsCommCoverSpace : IsCommCoverSpace (ZeroMemFinset G) where
  meet_comm E F := coverEquiv_iff_eq.mpr <| by
    ext x; simp only [mem_toFinset_coverMeet]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, (add_comm a b).symm.trans h⟩,
      fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, (add_comm b a).symm.trans h⟩⟩

/-- `ZeroMemFinset G` is a unital cover space. -/
instance instIsUnitalCoverSpace : IsUnitalCoverSpace (ZeroMemFinset G) where
  one_meet F := coverEquiv_iff_eq.mpr <| by ext x; simp [mem_toFinset_coverMeet]
  meet_one E := coverEquiv_iff_eq.mpr <| by ext x; simp [mem_toFinset_coverMeet]

end ZeroMemFinset

/-- Unlike `FinAddSubgroup`, the Peters cover space `ZeroMemFinset` is not a meet cover space in
general (witnessed on `ℤ` by `{0, 1}`). -/
theorem not_isMeetCoverSpace_zeroMemFinset_int : ¬ IsMeetCoverSpace (ZeroMemFinset ℤ) := by
  intro hmeet
  let E : ZeroMemFinset ℤ := ⟨{0, 1}, by simp⟩
  have hle : E ≤ E ⊓ᶜ E := @IsMeetCoverSpace.le_meet _ _ _ hmeet E E E le_rfl le_rfl
  have hmem : (2 : ℤ) ∈ E.toFinset :=
    hle (ZeroMemFinset.mem_toFinset_coverMeet.mpr ⟨1, by simp [E], 1, by simp [E], rfl⟩)
  simp [E] at hmem

variable {G : Type*} [AddCommGroup G]

/-- Entropy function $h_G(F) = \log |F|$ on finite `0`-containing subsets of `G`. -/
noncomputable def petersCoverH (F : ZeroMemFinset G) : ℝ≥0∞ := extLog (F.toFinset.card : ℕ∞)
/-- Definitional unfolding of `petersCoverH`. -/
theorem petersCoverH_def (F : ZeroMemFinset G) :
    petersCoverH F = extLog (F.toFinset.card : ℕ∞) := by rfl
/-- `petersCoverH` vanishes on the cover unit `{0}`. -/
@[simp] theorem petersCoverH_coverOne : petersCoverH (𝟙ᶜ : ZeroMemFinset G) = 0 := by
  simp [petersCoverH_def]

/-- `petersCoverH` is an entropy function on `ZeroMemFinset G`. -/
instance isEntropyFn_petersCoverH : IsEntropyFn (petersCoverH (G := G)) where
  anti hEF := extLog_le_extLog (Nat.cast_le.mpr (Finset.card_le_card hEF))
  meet_add_le E F := by
    refine (extLog_le_extLog (Nat.cast_le.mpr (ZeroMemFinset.card_coverMeet_le E F))).trans ?_
    rw [Nat.cast_mul]; exact extLog_mul_le _ _

/-- `petersCoverH` is a unital entropy function on `ZeroMemFinset G`. -/
theorem isUnitalEntropyFn_petersCoverH : IsUnitalEntropyFn (petersCoverH (G := G)) :=
  ⟨inferInstance, petersCoverH_coverOne⟩
/-- `petersCoverH` is a finite entropy function on `ZeroMemFinset G`. -/
theorem isFiniteEntropy_petersCoverH : IsFiniteEntropy (petersCoverH (G := G)) :=
  fun _ ↦ extLog_lt_top_iff.mpr (ENat.natCast_lt_top _)

/-- Forward image action $\lambda_\varphi(F) = \varphi(F)$ of an endomorphism on finite
`0`-containing subsets. -/
noncomputable def petersMap (φ : G →+ G) (F : ZeroMemFinset G) : ZeroMemFinset G := by
  classical
  exact ⟨F.toFinset.image φ, Finset.mem_image.mpr ⟨0, F.zero_mem, map_zero φ⟩⟩

/-- Membership characterization for `petersMap φ F`. -/
@[simp, grind =] theorem mem_toFinset_petersMap (φ : G →+ G) (F : ZeroMemFinset G) {y : G} :
    y ∈ (petersMap φ F).toFinset ↔ ∃ x ∈ F.toFinset, φ x = y := by
  classical
  change y ∈ F.toFinset.image φ ↔ _; exact Finset.mem_image

/-- `petersMap` sends the identity endomorphism to `id`. -/
theorem petersMap_id : petersMap (AddMonoidHom.id G) = id := by funext F; ext x; simp
/-- `petersMap` is covariant with respect to endomorphism composition. -/
theorem petersMap_comp (φ ψ : G →+ G) : petersMap (φ.comp ψ) = petersMap φ ∘ petersMap ψ := by
  funext F; ext y
  simp only [Function.comp_apply, mem_toFinset_petersMap, AddMonoidHom.comp_apply]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨ψ x, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩
/-- `petersMap` intertwines endomorphism iterates with function iteration. -/
theorem petersMap_endPow (φ : G →+ G) (m : ℕ) : petersMap (endPow φ m) = (petersMap φ)^[m] := by
  induction m with
  | zero => exact petersMap_id
  | succ m ih => rw [endPow_succ, petersMap_comp, ih, Function.iterate_succ']

/-- `petersMap φ` strictly preserves the cover meet on `ZeroMemFinset G`. -/
theorem petersMap_coverMeet (φ : G →+ G) (E F : ZeroMemFinset G) :
    petersMap φ (E ⊓ᶜ F) = petersMap φ E ⊓ᶜ petersMap φ F := by
  ext y; simp only [mem_toFinset_petersMap, ZeroMemFinset.mem_toFinset_coverMeet]; constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨φ a, ⟨a, ha, rfl⟩, φ b, ⟨b, hb, rfl⟩, (map_add φ a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add φ a b⟩

/-- `petersMap φ` is a lower morphism. -/
theorem isLowerMorphism_petersMap (φ : G →+ G) :
    IsLowerMorphism petersCoverH petersCoverH (petersMap φ) := by
  refine ⟨fun E F hEF y hy ↦ ?_,
    fun E F ↦ coverEquiv_iff_eq.mpr (petersMap_coverMeet φ E F), fun F ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (mem_toFinset_petersMap φ F).mp hy
    exact (mem_toFinset_petersMap φ E).mpr ⟨x, hEF hx, rfl⟩
  · classical
    refine extLog_le_extLog (Nat.cast_le.mpr ?_)
    change (F.toFinset.image φ).card ≤ F.toFinset.card; exact Finset.card_image_le

/-- `petersMap φ` preserves the cover unit `{0}`. -/
theorem isUnitalCoverMap_petersMap (φ : G →+ G) : IsUnitalCoverMap (petersMap φ) := by
  ext y; simp [eq_comm]

/-- Peters' algebraic entropy $h_P(\varphi) = h_G(\lambda_\varphi)$ of an endomorphism of an
abelian group. -/
noncomputable def petersAlgEntropy (φ : G →+ G) : ℝ≥0∞ :=
  abstractEntropy petersCoverH (petersMap φ)
/-- Definitional unfolding of `petersAlgEntropy`. -/
theorem petersAlgEntropy_def (φ : G →+ G) :
    petersAlgEntropy φ = abstractEntropy petersCoverH (petersMap φ) := by rfl

/-- Subadditivity of Peters dynamical cover entropies. -/
theorem petersCoverH_dynCover_subadditive (φ : G →+ G) (F : ZeroMemFinset G)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    petersCoverH (dynCover (petersMap φ) F 0 (m + n - 1)) ≤
      petersCoverH (dynCover (petersMap φ) F 0 (m - 1)) +
        petersCoverH (dynCover (petersMap φ) F 0 (n - 1)) :=
  entropy_dynCover_subadditive (isLowerMorphism_petersMap φ).toIsLowerMap F hm hn

/-- Fekete convergence of relative Peters algebraic entropy. -/
theorem tendsto_relEntropy_petersMap (φ : G →+ G) (F : ZeroMemFinset G) :
    Filter.Tendsto
      (fun n : ℕ ↦ petersCoverH (dynCover (petersMap φ) F 0 (n - 1)) / (n : ℝ≥0∞))
      Filter.atTop (𝓝 (relEntropy petersCoverH (petersMap φ) F)) :=
  tendsto_relEntropy_of_isLowerMap (isLowerMorphism_petersMap φ).toIsLowerMap F

/-- Infimum characterization of relative Peters algebraic entropy. -/
theorem relEntropy_petersMap_eq_iInf (φ : G →+ G) (F : ZeroMemFinset G) :
    relEntropy petersCoverH (petersMap φ) F =
      ⨅ n : {n : ℕ // 1 ≤ n},
        petersCoverH (dynCover (petersMap φ) F 0 (n.1 - 1)) / (n.1 : ℝ≥0∞) :=
  relEntropy_eq_iInf_of_isLowerMap (isLowerMorphism_petersMap φ).toIsLowerMap F

/-- Logarithmic law for positive powers in Peters' algebraic entropy. -/
theorem petersAlgEntropy_pow_of_pos (φ : G →+ G) {m : ℕ} (hm : 1 ≤ m) :
    petersAlgEntropy (endPow φ m) = (m : ℝ≥0∞) * petersAlgEntropy φ := by
  rw [petersAlgEntropy_def, petersMap_endPow, petersAlgEntropy_def]
  exact abstractEntropy_iterate_of_pos (isLowerMorphism_petersMap φ).toIsLowerMap hm

private lemma peters_dynCover_id_card_le (F : ZeroMemFinset G) (k : ℕ) :
    (dynCover id F 0 k).toFinset.card ≤ (k + 2) ^ F.toFinset.card := by
  classical
  have hmem : ∀ j : ℕ, ∀ x ∈ (dynCover id F 0 j).toFinset,
      ∃ c : F.toFinset → ℕ, (∑ a : F.toFinset, c a) = j + 1 ∧
        ∑ a : F.toFinset, c a • a.1 = x := fun j ↦ by
    induction j with
    | zero =>
      intro x hx; rw [dynCover_zero_zero] at hx
      exact ⟨fun a ↦ if a = ⟨x, hx⟩ then 1 else 0, by simp, by simp⟩
    | succ j ih =>
      intro x hx
      rw [dynCover_succ_right id F (Nat.zero_le j), Function.iterate_id, id_eq] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := ZeroMemFinset.mem_toFinset_coverMeet.mp hx
      obtain ⟨c, hsum, hval⟩ := ih y hy
      let z' : F.toFinset := ⟨z, hz⟩
      refine ⟨fun a ↦ c a + if a = z' then 1 else 0,
        by rw [Finset.sum_add_distrib, hsum]; simp, ?_⟩
      simp only [add_smul, Finset.sum_add_distrib, hval]; congr 1; simp [z']
  let Φ : (F.toFinset → Fin (k + 2)) → G := fun c ↦ ∑ a : F.toFinset, (c a : ℕ) • a.1
  have hsub : (dynCover id F 0 k).toFinset ⊆ Finset.univ.image Φ := fun x hx ↦ by
    obtain ⟨c, hsum, hval⟩ := hmem k x hx
    have hlt : ∀ a : F.toFinset, c a < k + 2 := fun a ↦ by
      have hle : c a ≤ ∑ b : F.toFinset, c b :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      omega
    exact Finset.mem_image.mpr ⟨fun a ↦ ⟨c a, hlt a⟩, Finset.mem_univ _, hval⟩
  calc (dynCover id F 0 k).toFinset.card
      ≤ (Finset.univ.image Φ).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (F.toFinset → Fin (k + 2))).card := Finset.card_image_le
    _ = (k + 2) ^ F.toFinset.card := by simp

private lemma limsup_extLog_add_one_div_nat_eq_zero :
    Filter.limsup (fun n : ℕ ↦ extLog ((n + 1 : ℕ) : ℕ∞) / (n : ℝ≥0∞)) Filter.atTop = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
  rw [zero_add]
  rcases eq_or_ne ε ⊤ with rfl | hε_top; · exact le_top
  let δ : ℝ := ε.toReal / 2
  have hδ_pos : 0 < δ := half_pos (ENNReal.toReal_pos hε.ne' hε_top)
  obtain ⟨N, hN⟩ := exists_nat_gt ((δ + |Real.log δ|) / δ)
  refine Filter.limsup_le_of_le (by isBoundedDefault)
    (Filter.eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right N 1).trans hn)
  have hC_le : δ + |Real.log δ| ≤ (n : ℝ) * δ :=
    ((div_lt_iff₀ hδ_pos).mp (hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hn)))).le
  have hlog : Real.log ((n + 1 : ℕ) : ℝ) ≤ ε.toReal * (n : ℝ) := by
    have h1 : Real.log (δ * ((n + 1 : ℕ) : ℝ)) ≤ δ * ((n + 1 : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (mul_pos hδ_pos (Nat.cast_pos.mpr (Nat.succ_pos n)))
    have h2 : Real.log (δ * ((n + 1 : ℕ) : ℝ)) = Real.log δ + Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_mul hδ_pos.ne' (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have h3 : -Real.log δ ≤ |Real.log δ| := neg_le_abs _
    have h4 : 2 * δ = ε.toReal := by dsimp [δ]; ring
    push_cast at h1 h2 ⊢; nlinarith
  rw [extLog_coe_nat, div_eq_mul_inv, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos hn_pos, ← ENNReal.ofReal_mul (Real.log_natCast_nonneg _),
    ← div_eq_mul_inv, ← ENNReal.ofReal_toReal hε_top]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hn_pos).mpr hlog)

/-- Even though `ZeroMemFinset G` is not a meet cover space in general, polynomial growth of
iterated sumsets ensures that the identity endomorphism has zero Peters algebraic entropy. -/
theorem petersAlgEntropy_id : petersAlgEntropy (AddMonoidHom.id G) = 0 := by
  rw [petersAlgEntropy_def, petersMap_id, abstractEntropy_def]
  refine le_antisymm (iSup_le fun F ↦ ?_) bot_le
  rw [relEntropy_def]
  have hle : Filter.limsup
      (fun n : ℕ ↦ petersCoverH (dynCover id F 0 (n - 1)) / (n : ℝ≥0∞)) Filter.atTop ≤
      Filter.limsup
        (fun n : ℕ ↦ (F.toFinset.card : ℝ≥0∞) * (extLog ((n + 1 : ℕ) : ℕ∞) / (n : ℝ≥0∞)))
        Filter.atTop := by
    refine Filter.limsup_le_limsup (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hcard : (dynCover id F 0 (n - 1)).toFinset.card ≤ (n + 1) ^ F.toFinset.card := by
      simpa [show n - 1 + 2 = n + 1 by omega] using peters_dynCover_id_card_le F (n - 1)
    have hH : petersCoverH (dynCover id F 0 (n - 1)) ≤
        (F.toFinset.card : ℝ≥0∞) * extLog ((n + 1 : ℕ) : ℕ∞) := by
      rw [petersCoverH_def, ← extLog_pow]; exact extLog_le_extLog (by exact_mod_cast hcard)
    exact (ENNReal.div_le_div_right hH _).trans_eq (mul_div_assoc _ _ _)
  refine hle.trans ?_
  rw [ENNReal.limsup_const_mul_of_ne_top (ENNReal.natCast_ne_top _),
    limsup_extLog_add_one_div_nat_eq_zero, mul_zero]

/-- Logarithmic law for all `m : ℕ` in Peters' algebraic entropy under standard `ℝ≥0∞`
multiplication (; under `extMul` where `0 · ⊤ = ⊤`, the `m = 0` case
additionally requires `petersAlgEntropy φ < ⊤`). -/
theorem petersAlgEntropy_pow (φ : G →+ G) (m : ℕ) :
    petersAlgEntropy (endPow φ m) = (m : ℝ≥0∞) * petersAlgEntropy φ := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [endPow_zero, Nat.cast_zero, zero_mul]; exact petersAlgEntropy_id
  · exact petersAlgEntropy_pow_of_pos φ (Nat.pos_of_ne_zero hm)

end PetersAlgebraicEntropy

/-! ### Adjoint Algebraic Entropy -/

section AdjointAlgebraicEntropy

/-- A finite-index subgroup of an abelian group, forming the cover space for adjoint algebraic
entropy. -/
@[ext] structure FinIndexAddSubgroup (G : Type*) [AddCommGroup G] where
  /-- The underlying additive subgroup. -/
  toAddSubgroup : AddSubgroup G
  /-- Finiteness of the index `[G : toAddSubgroup]`. -/
  finiteIndex : toAddSubgroup.FiniteIndex

namespace FinIndexAddSubgroup

variable {G : Type*} [AddCommGroup G]

/-- Inclusion partial order on finite-index subgroups. -/
instance instPartialOrder : PartialOrder (FinIndexAddSubgroup G) where
  le E F := E.toAddSubgroup ≤ F.toAddSubgroup
  le_refl _ := le_rfl
  le_trans _ _ _ hEF hFK := hEF.trans hFK
  le_antisymm _ _ hEF hFE := FinIndexAddSubgroup.ext (le_antisymm hEF hFE)

/-- Characterization of refinement on `FinIndexAddSubgroup G`. -/
@[simp, grind =] theorem le_iff {E F : FinIndexAddSubgroup G} :
    E ≤ F ↔ E.toAddSubgroup ≤ F.toAddSubgroup := Iff.rfl

/-- Cover meet on finite-index subgroups given by intersection `E ⊓ F`. -/
instance instCoverMeet : CoverMeet (FinIndexAddSubgroup G) where
  coverMeet E F := ⟨E.toAddSubgroup ⊓ F.toAddSubgroup, by
    have := E.finiteIndex; have := F.finiteIndex; infer_instance⟩
/-- Underlying subgroup of a cover meet in `FinIndexAddSubgroup G`. -/
@[simp, grind =] theorem toAddSubgroup_coverMeet (E F : FinIndexAddSubgroup G) :
    (E ⊓ᶜ F).toAddSubgroup = E.toAddSubgroup ⊓ F.toAddSubgroup := by rfl

/-- Cover unit on finite-index subgroups given by the whole group `⊤`. -/
instance instCoverOne : CoverOne (FinIndexAddSubgroup G) where coverOne := ⟨⊤, inferInstance⟩
/-- Underlying subgroup of the cover unit in `FinIndexAddSubgroup G`. -/
@[simp, grind =] theorem toAddSubgroup_coverOne :
    (𝟙ᶜ : FinIndexAddSubgroup G).toAddSubgroup = ⊤ := by rfl

/-- `FinIndexAddSubgroup G` is a cover space. -/
instance instIsCoverSpace : IsCoverSpace (FinIndexAddSubgroup G) where
  nonempty := ⟨𝟙ᶜ⟩
  meet_assoc _ _ _ := FinIndexAddSubgroup.ext (by simp only [toAddSubgroup_coverMeet, inf_assoc])
  meet_le_left _ _ := le_iff.mpr (by rw [toAddSubgroup_coverMeet]; exact inf_le_left)
  meet_le_right _ _ := le_iff.mpr (by rw [toAddSubgroup_coverMeet]; exact inf_le_right)
  meet_mono hE hF := le_iff.mpr (by
    rw [toAddSubgroup_coverMeet, toAddSubgroup_coverMeet]
    exact inf_le_inf (le_iff.mp hE) (le_iff.mp hF))

/-- `FinIndexAddSubgroup G` is a meet cover space. -/
instance instIsMeetCoverSpace : IsMeetCoverSpace (FinIndexAddSubgroup G) where
  le_meet hE hF := le_iff.mpr (by
    rw [toAddSubgroup_coverMeet]; exact le_inf (le_iff.mp hE) (le_iff.mp hF))

/-- `FinIndexAddSubgroup G` is a unital cover space. -/
instance instIsUnitalCoverSpace : IsUnitalCoverSpace (FinIndexAddSubgroup G) where
  one_meet E := coverEquiv_iff_eq.mpr (FinIndexAddSubgroup.ext (by
    rw [toAddSubgroup_coverMeet, toAddSubgroup_coverOne, top_inf_eq]))
  meet_one E := coverEquiv_iff_eq.mpr (FinIndexAddSubgroup.ext (by
    rw [toAddSubgroup_coverMeet, toAddSubgroup_coverOne, inf_top_eq]))

/-- Underlying subgroup of an iterated meet in `FinIndexAddSubgroup G`. -/
theorem toAddSubgroup_iterMeet (f : ℕ → FinIndexAddSubgroup G) (m : ℕ) :
    (iterMeet f 0 m).toAddSubgroup = ⨅ k ≤ m, (f k).toAddSubgroup := by
  induction m with
  | zero =>
    rw [iterMeet_self]
    exact le_antisymm (le_iInf₂ fun k hk ↦ by rw [Nat.le_zero.mp hk])
      (iInf₂_le_of_le 0 le_rfl le_rfl)
  | succ m ih =>
    rw [iterMeet_succ_right f (Nat.zero_le m), toAddSubgroup_coverMeet, ih]
    refine le_antisymm (le_iInf₂ fun k hk ↦ ?_)
      (le_inf (le_iInf₂ fun k hk ↦ iInf₂_le_of_le k (Nat.le_succ_of_le hk) le_rfl)
        (iInf₂_le_of_le (m + 1) le_rfl le_rfl))
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact inf_le_of_left_le (iInf₂_le_of_le k (Nat.lt_succ_iff.mp hlt) le_rfl)
    · exact inf_le_right

end FinIndexAddSubgroup

variable {G : Type*} [AddCommGroup G]

/-- Entropy function $h_G(H) = \log [G : H]$ on finite-index subgroups of `G`. -/
noncomputable def adjointCoverH (H : FinIndexAddSubgroup G) : ℝ≥0∞ :=
  extLog (H.toAddSubgroup.index : ℕ∞)
/-- Definitional unfolding of `adjointCoverH`. -/
theorem adjointCoverH_def (H : FinIndexAddSubgroup G) :
    adjointCoverH H = extLog (H.toAddSubgroup.index : ℕ∞) := by rfl
/-- `adjointCoverH` vanishes on the cover unit `⊤`. -/
@[simp] theorem adjointCoverH_coverOne : adjointCoverH (𝟙ᶜ : FinIndexAddSubgroup G) = 0 := by
  rw [adjointCoverH_def, FinIndexAddSubgroup.toAddSubgroup_coverOne, AddSubgroup.index_top,
    Nat.cast_one, extLog_one]

/-- `adjointCoverH` is an entropy function on `FinIndexAddSubgroup G`. -/
instance isEntropyFn_adjointCoverH : IsEntropyFn (adjointCoverH (G := G)) where
  anti {E F} hEF := by
    have := E.finiteIndex
    exact extLog_le_extLog (Nat.cast_le.mpr (AddSubgroup.index_antitone hEF))
  meet_add_le E F := by
    refine (extLog_le_extLog (Nat.cast_le.mpr
      (AddSubgroup.index_inf_le (H := E.toAddSubgroup) (K := F.toAddSubgroup)))).trans ?_
    rw [Nat.cast_mul]; exact extLog_mul_le _ _

/-- `adjointCoverH` is a unital entropy function on `FinIndexAddSubgroup G`. -/
theorem isUnitalEntropyFn_adjointCoverH : IsUnitalEntropyFn (adjointCoverH (G := G)) :=
  ⟨inferInstance, adjointCoverH_coverOne⟩
/-- `adjointCoverH` is a finite entropy function on `FinIndexAddSubgroup G`. -/
theorem isFiniteEntropy_adjointCoverH : IsFiniteEntropy (adjointCoverH (G := G)) :=
  fun _ ↦ extLog_lt_top_iff.mpr (ENat.natCast_lt_top _)

/-- Preimage action $\lambda_\varphi(H) = \varphi^{-1}(H)$ of an endomorphism on finite-index
subgroups. -/
def adjointMap (φ : G →+ G) (H : FinIndexAddSubgroup G) : FinIndexAddSubgroup G :=
  ⟨H.toAddSubgroup.comap φ, by have := H.finiteIndex; infer_instance⟩
/-- Underlying subgroup of `adjointMap φ H`. -/
@[simp, grind =] theorem toAddSubgroup_adjointMap (φ : G →+ G) (H : FinIndexAddSubgroup G) :
    (adjointMap φ H).toAddSubgroup = H.toAddSubgroup.comap φ := by rfl
/-- `adjointMap` sends the identity endomorphism to `id`. -/
theorem adjointMap_id : adjointMap (AddMonoidHom.id G) = id := by
  funext H; exact FinIndexAddSubgroup.ext (AddSubgroup.comap_id H.toAddSubgroup)
/-- `adjointMap` is contravariant with respect to endomorphism composition. -/
theorem adjointMap_comp (φ ψ : G →+ G) : adjointMap (φ.comp ψ) = adjointMap ψ ∘ adjointMap φ := by
  funext H; exact FinIndexAddSubgroup.ext (AddSubgroup.comap_comap H.toAddSubgroup φ ψ).symm
/-- `adjointMap` intertwines endomorphism iterates with function iteration. -/
theorem adjointMap_endPow (φ : G →+ G) (m : ℕ) :
    adjointMap (endPow φ m) = (adjointMap φ)^[m] := by
  induction m with
  | zero => exact adjointMap_id
  | succ m ih => rw [endPow_succ_right, adjointMap_comp, ih, Function.iterate_succ']

/-- `adjointMap φ` is a lower morphism. -/
theorem isLowerMorphism_adjointMap (φ : G →+ G) :
    IsLowerMorphism adjointCoverH adjointCoverH (adjointMap φ) := by
  refine ⟨fun _ _ hEF ↦ AddSubgroup.comap_mono hEF, fun E F ↦
    coverEquiv_iff_eq.mpr (FinIndexAddSubgroup.ext (AddSubgroup.comap_inf _ _ φ)), fun H ↦ ?_⟩
  have := H.finiteIndex
  refine extLog_le_extLog (Nat.cast_le.mpr ?_)
  rw [toAddSubgroup_adjointMap, AddSubgroup.index_comap]
  have htop : H.toAddSubgroup.relIndex ⊤ ≠ 0 := by
    rw [AddSubgroup.relIndex_top_right]; exact H.toAddSubgroup.index_ne_zero
  exact (AddSubgroup.relIndex_le_of_le_right le_top htop).trans_eq
    (AddSubgroup.relIndex_top_right H.toAddSubgroup)

/-- `adjointMap φ` preserves the cover unit `⊤`. -/
theorem isUnitalCoverMap_adjointMap (φ : G →+ G) : IsUnitalCoverMap (adjointMap φ) :=
  FinIndexAddSubgroup.ext (AddSubgroup.comap_top φ)

/-- Adjoint algebraic entropy $\mathrm{ent}^\star(\varphi) = h_G(\lambda_\varphi)$ of an
endomorphism of an abelian group. -/
noncomputable def adjointAlgEntropy (φ : G →+ G) : ℝ≥0∞ :=
  abstractEntropy adjointCoverH (adjointMap φ)
/-- Definitional unfolding of `adjointAlgEntropy`. -/
theorem adjointAlgEntropy_def (φ : G →+ G) :
    adjointAlgEntropy φ = abstractEntropy adjointCoverH (adjointMap φ) := by rfl

/-- Explicit dynamical cover formula for `adjointMap`: the `m`-step dynamical cover is
$\bigcap_{k=0}^m \varphi^{-k}(H)$. -/
theorem toAddSubgroup_dynCover_adjointMap (φ : G →+ G) (H : FinIndexAddSubgroup G) (m : ℕ) :
    (dynCover (adjointMap φ) H 0 m).toAddSubgroup =
      ⨅ k ≤ m, H.toAddSubgroup.comap (endPow φ k) := by
  rw [dynCover_def, FinIndexAddSubgroup.toAddSubgroup_iterMeet]
  refine iInf_congr fun k ↦ iInf_congr fun _ ↦ ?_
  rw [← adjointMap_endPow φ k, toAddSubgroup_adjointMap]

/-- Subadditivity of adjoint dynamical cover entropies. -/
theorem adjointCoverH_dynCover_subadditive (φ : G →+ G) (H : FinIndexAddSubgroup G)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    adjointCoverH (dynCover (adjointMap φ) H 0 (m + n - 1)) ≤
      adjointCoverH (dynCover (adjointMap φ) H 0 (m - 1)) +
        adjointCoverH (dynCover (adjointMap φ) H 0 (n - 1)) :=
  entropy_dynCover_subadditive (isLowerMorphism_adjointMap φ).toIsLowerMap H hm hn

/-- Fekete convergence of relative adjoint algebraic entropy. -/
theorem tendsto_relEntropy_adjointMap (φ : G →+ G) (H : FinIndexAddSubgroup G) :
    Filter.Tendsto
      (fun n : ℕ ↦ adjointCoverH (dynCover (adjointMap φ) H 0 (n - 1)) / (n : ℝ≥0∞))
      Filter.atTop (𝓝 (relEntropy adjointCoverH (adjointMap φ) H)) :=
  tendsto_relEntropy_of_isLowerMap (isLowerMorphism_adjointMap φ).toIsLowerMap H

/-- Infimum characterization of relative adjoint algebraic entropy. -/
theorem relEntropy_adjointMap_eq_iInf (φ : G →+ G) (H : FinIndexAddSubgroup G) :
    relEntropy adjointCoverH (adjointMap φ) H =
      ⨅ n : {n : ℕ // 1 ≤ n},
        adjointCoverH (dynCover (adjointMap φ) H 0 (n.1 - 1)) / (n.1 : ℝ≥0∞) :=
  relEntropy_eq_iInf_of_isLowerMap (isLowerMorphism_adjointMap φ).toIsLowerMap H

/-- The identity endomorphism has zero adjoint algebraic entropy. -/
theorem adjointAlgEntropy_id : adjointAlgEntropy (AddMonoidHom.id G) = 0 := by
  rw [adjointAlgEntropy_def, adjointMap_id]
  exact abstractEntropy_id_eq_zero_of_isMeet isFiniteEntropy_adjointCoverH

/-- Logarithmic law for adjoint algebraic entropy. -/
theorem adjointAlgEntropy_pow (φ : G →+ G) (m : ℕ) :
    adjointAlgEntropy (endPow φ m) = (m : ℝ≥0∞) * adjointAlgEntropy φ := by
  rw [adjointAlgEntropy_def, adjointMap_endPow, adjointAlgEntropy_def]
  exact abstractEntropy_iterate_of_isMeet_of_isFinite isFiniteEntropy_adjointCoverH
    (isLowerMorphism_adjointMap φ).toIsLowerMap m

end AdjointAlgebraicEntropy

/-! ### Backward Weiss' Algebraic Entropy -/

section BackwardWeissAlgebraicEntropy

variable {G : Type*} [AddCommGroup G]

/-- Preimage action $\lambda_\varphi(F) = \varphi^{-1}(F)$ of an injective endomorphism on finite
subgroups. -/
def backwardWeissMap (φ : G →+ G) (hφ : Function.Injective φ) (F : FinAddSubgroup G) :
    FinAddSubgroup G :=
  ⟨F.toAddSubgroup.comap φ, by
    have := F.finite
    exact Finite.of_injective (fun x : F.toAddSubgroup.comap φ ↦ (⟨φ x.1, x.2⟩ : F.toAddSubgroup))
      fun _ _ hxy ↦ Subtype.ext (hφ (congrArg Subtype.val hxy))⟩

/-- Underlying subgroup of `backwardWeissMap φ hφ F`. -/
@[simp, grind =] theorem toAddSubgroup_backwardWeissMap (φ : G →+ G) (hφ : Function.Injective φ)
    (F : FinAddSubgroup G) :
    (backwardWeissMap φ hφ F).toAddSubgroup = F.toAddSubgroup.comap φ := by rfl
/-- `backwardWeissMap` sends the identity endomorphism to `id`. -/
theorem backwardWeissMap_id :
    backwardWeissMap (AddMonoidHom.id G) Function.injective_id = id := by
  funext F; exact FinAddSubgroup.ext (AddSubgroup.comap_id F.toAddSubgroup)
/-- `backwardWeissMap` intertwines endomorphism iterates with function iteration. -/
theorem backwardWeissMap_endPow (φ : G →+ G) (hφ : Function.Injective φ) (m : ℕ) :
    backwardWeissMap (endPow φ m) (endPow_injective hφ m) = (backwardWeissMap φ hφ)^[m] := by
  induction m with
  | zero => exact backwardWeissMap_id
  | succ m ih =>
    funext F; rw [Function.iterate_succ_apply', ← ih]
    exact FinAddSubgroup.ext (by
      rw [toAddSubgroup_backwardWeissMap, toAddSubgroup_backwardWeissMap,
        toAddSubgroup_backwardWeissMap, endPow_succ_right, AddSubgroup.comap_comap])

/-- `backwardWeissMap φ hφ` is a lower map on `FinAddSubgroup G`. -/
theorem isLowerMap_backwardWeissMap (φ : G →+ G) (hφ : Function.Injective φ) :
    IsLowerMap weissCoverH weissCoverH (backwardWeissMap φ hφ) := by
  refine ⟨fun _ _ hEF ↦ AddSubgroup.comap_mono hEF, fun E F ↦
    sup_le (AddSubgroup.comap_mono le_sup_left) (AddSubgroup.comap_mono le_sup_right), fun F ↦ ?_⟩
  have := F.finite
  exact extLog_le_extLog (Nat.cast_le.mpr (Nat.card_le_card_of_injective
    (fun x : F.toAddSubgroup.comap φ ↦ (⟨φ x.1, x.2⟩ : F.toAddSubgroup))
    fun _ _ hxy ↦ Subtype.ext (hφ (congrArg Subtype.val hxy))))

/-- `backwardWeissMap φ hφ` preserves the cover unit `⊥`. -/
theorem isUnitalCoverMap_backwardWeissMap (φ : G →+ G) (hφ : Function.Injective φ) :
    IsUnitalCoverMap (backwardWeissMap φ hφ) := by
  apply FinAddSubgroup.ext; ext x
  simp only [toAddSubgroup_backwardWeissMap, FinAddSubgroup.toAddSubgroup_coverOne,
    AddSubgroup.mem_comap, AddSubgroup.mem_bot]
  exact ⟨fun hx ↦ hφ (hx.trans (map_zero φ).symm), fun hx ↦ hx ▸ map_zero φ⟩

/-- Non-morphism witness for backward Weiss' algebraic entropy: on `ℕ →₀ ZMod 2`, the injective
endomorphism sending `e 0 ↦ e 0 + e 1` and `e (n + 1) ↦ e (n + 2)` fails to preserve cover meets
on `⟨e 0⟩` and `⟨e 1⟩`. -/
theorem exists_injective_backwardWeissMap_not_isCoverMorphism :
    ∃ (G : Type) (_ : AddCommGroup G) (φ : G →+ G) (hφ : Function.Injective φ),
      ¬ IsCoverMorphism (backwardWeissMap φ hφ) := by
  let φ : (ℕ →₀ ZMod 2) →+ (ℕ →₀ ZMod 2) :=
    (Finsupp.singleAddHom (0 : ℕ)).comp (Finsupp.applyAddHom (0 : ℕ)) +
      Finsupp.mapDomain.addMonoidHom Nat.succ
  have hφ_zero (f : ℕ →₀ ZMod 2) : φ f 0 = f 0 := by
    simp only [φ, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, Finsupp.applyAddHom_apply,
      Finsupp.singleAddHom_apply, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.add_apply,
      Finsupp.single_eq_same]
    rw [Finsupp.mapDomain_of_notMem_range (f := Nat.succ) f 0 (by simp), add_zero]
  have hφ_succ (f : ℕ →₀ ZMod 2) (n : ℕ) : φ f (n + 1) = f n := by
    simp only [φ, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, Finsupp.applyAddHom_apply,
      Finsupp.singleAddHom_apply, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.add_apply,
      Finsupp.mapDomain_apply_of_injective Nat.succ_injective]
    rw [Finsupp.single_eq_of_ne (Nat.succ_ne_zero n), zero_add]
  have hφ : Function.Injective φ := fun f g hfg ↦ by
    ext n; simpa only [hφ_succ] using DFunLike.congr_fun hfg (n + 1)
  let mkCoord (k : ℕ) : FinAddSubgroup (ℕ →₀ ZMod 2) :=
    ⟨(Finsupp.singleAddHom k : ZMod 2 →+ (ℕ →₀ ZMod 2)).range,
      Finite.of_surjective
        (fun a : ZMod 2 ↦ (⟨Finsupp.single k a, ⟨a, rfl⟩⟩ : (Finsupp.singleAddHom k).range))
        fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
  let E : FinAddSubgroup (ℕ →₀ ZMod 2) := mkCoord 0
  let F : FinAddSubgroup (ℕ →₀ ZMod 2) := mkCoord 1
  refine ⟨ℕ →₀ ZMod 2, inferInstance, φ, hφ, fun hmorph ↦ ?_⟩
  have hle : (backwardWeissMap φ hφ (E ⊓ᶜ F)).toAddSubgroup ≤
      (backwardWeissMap φ hφ E ⊓ᶜ backwardWeissMap φ hφ F).toAddSubgroup := (hmorph.2 E F).2
  have hE_bot : (backwardWeissMap φ hφ E).toAddSubgroup = ⊥ := by
    ext f; simp only [toAddSubgroup_backwardWeissMap, AddSubgroup.mem_comap, AddSubgroup.mem_bot]
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hf ↦ ⟨0, by simp [hf]⟩⟩
    ext n; have h1 := DFunLike.congr_fun ha (n + 1); rw [hφ_succ] at h1
    simpa [Finsupp.single_apply] using h1.symm
  have hF_bot : (backwardWeissMap φ hφ F).toAddSubgroup = ⊥ := by
    ext f; simp only [toAddSubgroup_backwardWeissMap, AddSubgroup.mem_comap, AddSubgroup.mem_bot]
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hf ↦ ⟨0, by simp [hf]⟩⟩
    have ha0 : f 0 = 0 := by
      have h0 := DFunLike.congr_fun ha 0; rw [hφ_zero] at h0
      simpa [Finsupp.single_apply] using h0.symm
    ext n; cases n with
    | zero => exact ha0
    | succ n =>
      have h2 := DFunLike.congr_fun ha (n + 2); rw [hφ_succ] at h2
      simpa [Finsupp.single_apply] using h2.symm
  let e0 : ℕ →₀ ZMod 2 := Finsupp.single 0 1
  have he0_mem : e0 ∈ (backwardWeissMap φ hφ (E ⊓ᶜ F)).toAddSubgroup := by
    rw [toAddSubgroup_backwardWeissMap, AddSubgroup.mem_comap,
      FinAddSubgroup.toAddSubgroup_coverMeet]
    have hφe0 : φ e0 = Finsupp.single 0 1 + Finsupp.single 1 1 := by
      ext k; rw [Finsupp.add_apply]; cases k with
      | zero => rw [hφ_zero]; simp [e0]
      | succ k => rw [hφ_succ]; cases k <;> simp [e0]
    rw [hφe0]; exact AddSubgroup.add_mem_sup ⟨1, rfl⟩ ⟨1, rfl⟩
  have he0_bot : e0 ∈ (⊥ : AddSubgroup (ℕ →₀ ZMod 2)) := by
    have hmem := hle he0_mem
    rwa [FinAddSubgroup.toAddSubgroup_coverMeet, hE_bot, hF_bot, bot_sup_eq] at hmem
  have h01 := DFunLike.congr_fun (AddSubgroup.mem_bot.mp he0_bot) 0
  rw [show e0 0 = 1 from Finsupp.single_eq_same, Finsupp.zero_apply] at h01
  exact one_ne_zero h01

/-- Backward Weiss' algebraic entropy of an injective endomorphism. -/
noncomputable def backwardWeissAlgEntropy (φ : G →+ G) (hφ : Function.Injective φ) : ℝ≥0∞ :=
  abstractEntropy weissCoverH (backwardWeissMap φ hφ)
/-- Definitional unfolding of `backwardWeissAlgEntropy`. -/
theorem backwardWeissAlgEntropy_def (φ : G →+ G) (hφ : Function.Injective φ) :
    backwardWeissAlgEntropy φ hφ = abstractEntropy weissCoverH (backwardWeissMap φ hφ) := by rfl

/-- Explicit dynamical cover formula for `backwardWeissMap`: the `m`-step dynamical cover is
$\sum_{k=0}^m \varphi^{-k}(F)$. -/
theorem toAddSubgroup_dynCover_backwardWeissMap (φ : G →+ G) (hφ : Function.Injective φ)
    (F : FinAddSubgroup G) (m : ℕ) :
    (dynCover (backwardWeissMap φ hφ) F 0 m).toAddSubgroup =
      ⨆ k ≤ m, F.toAddSubgroup.comap (endPow φ k) := by
  rw [dynCover_def, FinAddSubgroup.toAddSubgroup_iterMeet]
  refine iSup_congr fun k ↦ iSup_congr fun _ ↦ ?_
  rw [← backwardWeissMap_endPow φ hφ k, toAddSubgroup_backwardWeissMap]

/-- Subadditivity of backward Weiss dynamical cover entropies. -/
theorem weissCoverH_dynCover_backward_subadditive (φ : G →+ G) (hφ : Function.Injective φ)
    (F : FinAddSubgroup G) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    weissCoverH (dynCover (backwardWeissMap φ hφ) F 0 (m + n - 1)) ≤
      weissCoverH (dynCover (backwardWeissMap φ hφ) F 0 (m - 1)) +
        weissCoverH (dynCover (backwardWeissMap φ hφ) F 0 (n - 1)) :=
  entropy_dynCover_subadditive (isLowerMap_backwardWeissMap φ hφ) F hm hn

/-- Fekete convergence of relative backward Weiss algebraic entropy. -/
theorem tendsto_relEntropy_backwardWeissMap (φ : G →+ G) (hφ : Function.Injective φ)
    (F : FinAddSubgroup G) :
    Filter.Tendsto
      (fun n : ℕ ↦ weissCoverH (dynCover (backwardWeissMap φ hφ) F 0 (n - 1)) / (n : ℝ≥0∞))
      Filter.atTop (𝓝 (relEntropy weissCoverH (backwardWeissMap φ hφ) F)) :=
  tendsto_relEntropy_of_isLowerMap (isLowerMap_backwardWeissMap φ hφ) F

/-- Infimum characterization of relative backward Weiss algebraic entropy. -/
theorem relEntropy_backwardWeissMap_eq_iInf (φ : G →+ G) (hφ : Function.Injective φ)
    (F : FinAddSubgroup G) :
    relEntropy weissCoverH (backwardWeissMap φ hφ) F =
      ⨅ n : {n : ℕ // 1 ≤ n},
        weissCoverH (dynCover (backwardWeissMap φ hφ) F 0 (n.1 - 1)) / (n.1 : ℝ≥0∞) :=
  relEntropy_eq_iInf_of_isLowerMap (isLowerMap_backwardWeissMap φ hφ) F

/-- The identity endomorphism has zero backward Weiss algebraic entropy. -/
theorem backwardWeissAlgEntropy_id :
    backwardWeissAlgEntropy (AddMonoidHom.id G) Function.injective_id = 0 := by
  rw [backwardWeissAlgEntropy_def, backwardWeissMap_id]
  exact abstractEntropy_id_eq_zero_of_isMeet isFiniteEntropy_weissCoverH

/-- Logarithmic law for backward Weiss' algebraic entropy. -/
theorem backwardWeissAlgEntropy_pow (φ : G →+ G) (hφ : Function.Injective φ) (m : ℕ) :
    backwardWeissAlgEntropy (endPow φ m) (endPow_injective hφ m) =
      (m : ℝ≥0∞) * backwardWeissAlgEntropy φ hφ := by
  rw [backwardWeissAlgEntropy_def, backwardWeissMap_endPow, backwardWeissAlgEntropy_def]
  exact abstractEntropy_iterate_of_isMeet_of_isFinite isFiniteEntropy_weissCoverH
    (isLowerMap_backwardWeissMap φ hφ) m

end BackwardWeissAlgebraicEntropy

/-! ### Algebraic Expansivity and the Bernoulli Shift -/

section AlgebraicExpansivity

variable {G : Type*} [AddCommGroup G]

/-- Positive generator for Weiss' algebraic entropy. -/
def IsAlgPosGenerator (φ : G →+ G) (F : FinAddSubgroup G) : Prop := IsPosGenerator (weissMap φ) F
/-- Positively expansive group endomorphism in the sense of Weiss' algebraic entropy. -/
def IsAlgPosExpansive (φ : G →+ G) : Prop := IsPosExpansive (weissMap φ)

/-- Definitional unfolding of `IsAlgPosGenerator`. -/
theorem isAlgPosGenerator_def (φ : G →+ G) (F : FinAddSubgroup G) :
    IsAlgPosGenerator φ F = IsPosGenerator (weissMap φ) F := by rfl
/-- Definitional unfolding of `IsAlgPosExpansive`. -/
theorem isAlgPosExpansive_def (φ : G →+ G) :
    IsAlgPosExpansive φ = IsPosExpansive (weissMap φ) := by rfl
/-- Characterization of `IsAlgPosExpansive` via existence of a positive generator. -/
theorem isAlgPosExpansive_iff {φ : G →+ G} :
    IsAlgPosExpansive φ ↔ ∃ F : FinAddSubgroup G, IsAlgPosGenerator φ F := by
  rw [isAlgPosExpansive_def, isPosExpansive_iff]; rfl

/-- Explicit subgroup characterization of algebraic positive generators. -/
theorem isAlgPosGenerator_iff (φ : G →+ G) (F : FinAddSubgroup G) :
    IsAlgPosGenerator φ F ↔
      ∀ E : FinAddSubgroup G, ∃ m : ℕ,
        E.toAddSubgroup ≤ ⨆ k ≤ m, F.toAddSubgroup.map (endPow φ k) := by
  simp only [isAlgPosGenerator_def, isPosGenerator_iff, FinAddSubgroup.le_iff,
    toAddSubgroup_dynCover_weissMap]

/-- If the forward iterates of `F` generate the whole group `G`, then `F` is an algebraic positive
generator for `φ` (without assuming `G` is torsion). -/
theorem isAlgPosGenerator_of_iSup_eq_top (φ : G →+ G) (F : FinAddSubgroup G)
    (htop : (⨆ k : ℕ, F.toAddSubgroup.map (endPow φ k)) = ⊤) : IsAlgPosGenerator φ F := by
  classical
  let S : ℕ → AddSubgroup G := fun m ↦ (dynCover (weissMap φ) F 0 m).toAddSubgroup
  have hS_mono : Monotone S := fun m₁ _ hm ↦
    FinAddSubgroup.le_iff.mp (dynCover_le_dynCover (weissMap φ) F le_rfl hm (Nat.zero_le m₁))
  have hS_top : (⨆ m : ℕ, S m) = ⊤ := top_unique <| by
    rw [← htop]
    refine iSup_le fun k ↦ le_trans ?_ (le_iSup S k)
    have hle : dynCover (weissMap φ) F 0 k ≤ (weissMap φ)^[k] F :=
      dynCover_le_of_mem (weissMap φ) F (Nat.zero_le k) le_rfl
    rw [← weissMap_endPow] at hle; exact FinAddSubgroup.le_iff.mp hle
  rw [isAlgPosGenerator_def, isPosGenerator_iff]
  intro E
  have : Finite E.toAddSubgroup := E.finite
  have : Fintype E.toAddSubgroup := Fintype.ofFinite E.toAddSubgroup
  have hex : ∀ x : E.toAddSubgroup, ∃ m : ℕ, x.1 ∈ S m := fun x ↦
    (AddSubgroup.mem_iSup_of_directed hS_mono.directed_le).mp (by rw [hS_top]; trivial)
  choose idx hidx using hex
  refine ⟨Finset.univ.sup idx, FinAddSubgroup.le_iff.mpr fun x hx ↦ ?_⟩
  exact hS_mono (Finset.le_sup (f := idx) (Finset.mem_univ ⟨x, hx⟩)) (hidx ⟨x, hx⟩)

/-- Torsion characterization of algebraic positive generators: on a
torsion abelian group, `F` is a positive generator iff $\sum_{k=0}^\infty \varphi^k F = G$. -/
theorem isAlgPosGenerator_iff_iSup_eq_top_of_isAddTorsion (hG : IsAddTorsion G)
    (φ : G →+ G) (F : FinAddSubgroup G) :
    IsAlgPosGenerator φ F ↔ (⨆ k : ℕ, F.toAddSubgroup.map (endPow φ k)) = ⊤ := by
  refine ⟨fun hgen ↦ top_unique fun g _ ↦ ?_, isAlgPosGenerator_of_iSup_eq_top φ F⟩
  let E : FinAddSubgroup G :=
    ⟨AddSubgroup.zmultiples g, Finite.of_equiv (Fin (addOrderOf g)) (finEquivZMultiples (hG g))⟩
  obtain ⟨m, hm⟩ := (isAlgPosGenerator_iff φ F).mp hgen E
  have hle : (⨆ k ≤ m, F.toAddSubgroup.map (endPow φ k)) ≤
      ⨆ k : ℕ, F.toAddSubgroup.map (endPow φ k) :=
    iSup₂_le fun k _ ↦ le_iSup (fun j : ℕ ↦ F.toAddSubgroup.map (endPow φ j)) k
  exact hle (hm (AddSubgroup.mem_zmultiples g))

/-- Torsion characterization of algebraically positively expansive endomorphisms. -/
theorem isAlgPosExpansive_iff_exists_iSup_eq_top_of_isAddTorsion (hG : IsAddTorsion G)
    (φ : G →+ G) :
    IsAlgPosExpansive φ ↔
      ∃ F : FinAddSubgroup G, (⨆ k : ℕ, F.toAddSubgroup.map (endPow φ k)) = ⊤ := by
  rw [isAlgPosExpansive_iff]
  exact exists_congr fun F ↦ isAlgPosGenerator_iff_iSup_eq_top_of_isAddTorsion hG φ F

/-- Weiss' algebraic entropy equals the relative entropy of any algebraic positive generator. -/
theorem weissAlgEntropy_eq_relEntropy_of_isAlgPosGenerator {φ : G →+ G} {F : FinAddSubgroup G}
    (hF : IsAlgPosGenerator φ F) :
    weissAlgEntropy φ = relEntropy weissCoverH (weissMap φ) F :=
  abstractEntropy_eq_relEntropy_of_isPosGenerator
    (isLowerMorphism_weissMap φ).toIsCoverMorphism hF

/-- Every algebraically positively expansive endomorphism has finite Weiss algebraic entropy. -/
theorem weissAlgEntropy_lt_top_of_isAlgPosExpansive {φ : G →+ G} (hexp : IsAlgPosExpansive φ) :
    weissAlgEntropy φ < ⊤ :=
  abstractEntropy_lt_top_of_isPosExpansive isFiniteEntropy_weissCoverH
    (isLowerMorphism_weissMap φ) hexp

/-! #### The Right Bernoulli Shift -/

section BernoulliShift

variable (H : Type*) [AddCommGroup H]

/-- The right Bernoulli shift $\sigma : H^{\oplus \mathbb{N}} \to H^{\oplus \mathbb{N}}$, sending
`(h₀, h₁, ...)` to `(0, h₀, h₁, ...)`. -/
noncomputable def algBernoulliShift : (ℕ →₀ H) →+ (ℕ →₀ H) :=
  Finsupp.mapDomain.addMonoidHom Nat.succ

/-- Definitional unfolding of `algBernoulliShift`. -/
theorem algBernoulliShift_def :
    algBernoulliShift H = Finsupp.mapDomain.addMonoidHom Nat.succ := by rfl
/-- Evaluation of `algBernoulliShift H`. -/
@[simp] theorem algBernoulliShift_apply (f : ℕ →₀ H) :
    algBernoulliShift H f = Finsupp.mapDomain Nat.succ f := by rfl
/-- Action of `algBernoulliShift H` on a single-coordinate element. -/
theorem algBernoulliShift_single (k : ℕ) (h : H) :
    algBernoulliShift H (Finsupp.single k h) = Finsupp.single (k + 1) h := by simp

/-- Iterates of `algBernoulliShift H` shift coordinates by `k`. -/
theorem algBernoulliShift_endPow_apply (k : ℕ) (f : ℕ →₀ H) :
    endPow (algBernoulliShift H) k f = Finsupp.mapDomain (· + k) f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [endPow_succ, AddMonoidHom.comp_apply, ih, algBernoulliShift_apply,
      ← Finsupp.mapDomain_comp]; rfl

/-- The right Bernoulli shift is injective. -/
theorem algBernoulliShift_injective : Function.Injective (algBernoulliShift H) :=
  Finsupp.mapDomain_injective Nat.succ_injective

/-- The coordinate-zero finite subgroup $H \oplus 0 \oplus \cdots$ of $H^{\oplus \mathbb{N}}$
for a finite abelian group `H`. -/
noncomputable def coordZeroFinSubgroup [Finite H] : FinAddSubgroup (ℕ →₀ H) :=
  ⟨(Finsupp.singleAddHom (0 : ℕ) : H →+ (ℕ →₀ H)).range,
    Finite.of_surjective
      (fun h : H ↦ (⟨Finsupp.single 0 h, ⟨h, rfl⟩⟩ : (Finsupp.singleAddHom (0 : ℕ)).range))
      fun ⟨_, h, hh⟩ ↦ ⟨h, Subtype.ext hh⟩⟩

/-- Underlying subgroup of `coordZeroFinSubgroup H`. -/
@[simp] theorem toAddSubgroup_coordZeroFinSubgroup [Finite H] :
    (coordZeroFinSubgroup H).toAddSubgroup =
      (Finsupp.singleAddHom (0 : ℕ) : H →+ (ℕ →₀ H)).range := by rfl

private lemma coordZeroFinSubgroup_map_endPow [Finite H] (k : ℕ) :
    (coordZeroFinSubgroup H).toAddSubgroup.map (endPow (algBernoulliShift H) k) =
      (Finsupp.singleAddHom k : H →+ (ℕ →₀ H)).range := by
  ext f
  simp only [AddSubgroup.mem_map, toAddSubgroup_coordZeroFinSubgroup, AddMonoidHom.mem_range,
    Finsupp.singleAddHom_apply]
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨h, by rw [algBernoulliShift_endPow_apply, Finsupp.mapDomain_single, zero_add]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨Finsupp.single 0 h, ⟨h, rfl⟩, by
      rw [algBernoulliShift_endPow_apply, Finsupp.mapDomain_single, zero_add]⟩

/-- The coordinate-zero subgroup is an algebraic positive generator for the right Bernoulli
shift. -/
theorem isAlgPosGenerator_algBernoulliShift [Finite H] :
    IsAlgPosGenerator (algBernoulliShift H) (coordZeroFinSubgroup H) := by
  refine isAlgPosGenerator_of_iSup_eq_top (algBernoulliShift H) (coordZeroFinSubgroup H)
    (top_unique fun f _ ↦ ?_)
  rw [← Finsupp.sum_single f, Finsupp.sum]
  refine sum_mem fun k _ ↦ ?_
  have hle : (coordZeroFinSubgroup H).toAddSubgroup.map (endPow (algBernoulliShift H) k) ≤
      ⨆ j : ℕ, (coordZeroFinSubgroup H).toAddSubgroup.map (endPow (algBernoulliShift H) j) :=
    le_iSup (fun j : ℕ ↦ (coordZeroFinSubgroup H).toAddSubgroup.map
      (endPow (algBernoulliShift H) j)) k
  exact hle (by rw [coordZeroFinSubgroup_map_endPow]; exact ⟨f k, rfl⟩)

/-- The right Bernoulli shift on a finite abelian group is algebraically positively expansive. -/
theorem isAlgPosExpansive_algBernoulliShift [Finite H] :
    IsAlgPosExpansive (algBernoulliShift H) :=
  isAlgPosExpansive_iff.mpr ⟨coordZeroFinSubgroup H, isAlgPosGenerator_algBernoulliShift H⟩

/-- Weiss' algebraic entropy of the right Bernoulli shift on a finite abelian group `H` equals
$\log |H|$. -/
theorem weissAlgEntropy_algBernoulliShift [Finite H] :
    weissAlgEntropy (algBernoulliShift H) = extLog (Nat.card H : ℕ∞) := by
  classical
  rw [weissAlgEntropy_eq_relEntropy_of_isAlgPosGenerator (isAlgPosGenerator_algBernoulliShift H),
    relEntropy_def]
  have hcard : ∀ n : ℕ, 1 ≤ n →
      Nat.card (dynCover (weissMap (algBernoulliShift H)) (coordZeroFinSubgroup H) 0
        (n - 1)).toAddSubgroup = (Nat.card H) ^ n := fun n hn ↦ by
    let D : AddSubgroup (ℕ →₀ H) :=
      (dynCover (weissMap (algBernoulliShift H)) (coordZeroFinSubgroup H) 0 (n - 1)).toAddSubgroup
    have hD_eq : D = ⨆ k < n, (Finsupp.singleAddHom k : H →+ (ℕ →₀ H)).range := by
      dsimp [D]
      rw [toAddSubgroup_dynCover_weissMap_sub_one
        (algBernoulliShift H) (coordZeroFinSubgroup H) hn]
      exact iSup_congr fun k ↦ iSup_congr fun _ ↦ coordZeroFinSubgroup_map_endPow H k
    have hvanish : ∀ f ∈ D, ∀ j : ℕ, n ≤ j → f j = 0 := by
      rw [hD_eq]
      let V : AddSubgroup (ℕ →₀ H) :=
        { carrier := {f : ℕ →₀ H | ∀ j : ℕ, n ≤ j → f j = 0}
          zero_mem' := fun _ _ ↦ rfl
          add_mem' := fun ha hb j hj ↦ by simp [ha j hj, hb j hj]
          neg_mem' := fun ha j hj ↦ by simp [ha j hj] }
      have hle : (⨆ k < n, (Finsupp.singleAddHom k : H →+ (ℕ →₀ H)).range) ≤ V :=
        iSup₂_le fun k hk _ ⟨h, hh⟩ j hj ↦ by rw [← hh]; simp [show k ≠ j by omega]
      exact fun f hf ↦ hle hf
    let e : (Fin n → H) ≃ D :=
      { toFun := fun v ↦
          ⟨∑ i : Fin n, Finsupp.single i.1 (v i), by
            rw [hD_eq]
            refine sum_mem fun i _ ↦ ?_
            have hle : (Finsupp.singleAddHom i.1 : H →+ (ℕ →₀ H)).range ≤
                ⨆ k < n, (Finsupp.singleAddHom k : H →+ (ℕ →₀ H)).range :=
              le_iSup₂_of_le i.1 i.2 le_rfl
            exact hle ⟨v i, rfl⟩⟩
        invFun := fun f i ↦ f.1 i.1
        left_inv := fun v ↦ by
          funext j
          change (Finsupp.applyAddHom j.1) (∑ i : Fin n, Finsupp.single i.1 (v i)) = v j
          rw [map_sum, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [show i.1 ≠ j.1 from fun h ↦ hij (Fin.ext h)]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        right_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| by
          ext j
          change (Finsupp.applyAddHom j) (∑ i : Fin n, Finsupp.single i.1 (f i.1)) = f j
          rw [map_sum]
          by_cases hj : j < n
          · rw [Finset.sum_eq_single ⟨j, hj⟩]
            · simp
            · intro i _ hij; simp [show i.1 ≠ j from fun h ↦ hij (Fin.ext h)]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · rw [hvanish f hf j (Nat.le_of_not_lt hj)]
            exact Finset.sum_eq_zero fun i _ ↦ by simp [show i.1 ≠ j by omega] }
    rw [← Nat.card_congr e, Nat.card_fun, Nat.card_fin]
  have hcon : (fun n : ℕ ↦
      weissCoverH (dynCover (weissMap (algBernoulliShift H)) (coordZeroFinSubgroup H) 0 (n - 1)) /
        (n : ℝ≥0∞)) =ᶠ[Filter.atTop] fun _ ↦ extLog (Nat.card H : ℕ∞) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      dsimp only
      rw [weissCoverH_def, hcard n hn, Nat.cast_pow, extLog_pow, mul_comm,
        ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (by omega))
          (ENNReal.natCast_ne_top n)]⟩
  rw [Filter.limsup_congr hcon, Filter.limsup_const]

/-- Backward Weiss' algebraic entropy of the right Bernoulli shift vanishes for every abelian
group `H`, contrasting with the forward entropy `log |H|`. -/
theorem backwardWeissAlgEntropy_algBernoulliShift :
    backwardWeissAlgEntropy (algBernoulliShift H) (algBernoulliShift_injective H) = 0 := by
  classical
  rw [backwardWeissAlgEntropy_def, abstractEntropy_def]
  refine le_antisymm (iSup_le fun F ↦ ?_) bot_le
  have : Finite F.toAddSubgroup := F.finite
  have : Fintype F.toAddSubgroup := Fintype.ofFinite F.toAddSubgroup
  let N : ℕ := (Finset.univ.sup fun f : F.toAddSubgroup ↦ f.1.support.sup id) + 1
  have hvanish : ∀ f ∈ F.toAddSubgroup, ∀ j : ℕ, N ≤ j → f j = 0 := fun f hf j hj ↦ by
    by_contra hne
    have h1 : j ≤ f.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
    have h2 : f.support.sup id ≤ Finset.univ.sup fun g : F.toAddSubgroup ↦ g.1.support.sup id :=
      Finset.le_sup (f := fun g : F.toAddSubgroup ↦ g.1.support.sup id) (Finset.mem_univ ⟨f, hf⟩)
    omega
  have hcomap_bot : ∀ k : ℕ, N ≤ k →
      F.toAddSubgroup.comap (endPow (algBernoulliShift H) k) = ⊥ := fun k hk ↦ by
    ext g; simp only [AddSubgroup.mem_comap, AddSubgroup.mem_bot]
    refine ⟨fun hg ↦ ?_, fun hg ↦ by rw [hg, map_zero]; exact zero_mem F.toAddSubgroup⟩
    ext i
    have hshift : endPow (algBernoulliShift H) k g (i + k) = g i := by
      rw [algBernoulliShift_endPow_apply,
        Finsupp.mapDomain_apply_of_injective (add_left_injective k)]
    rw [← hshift]; exact hvanish _ hg (i + k) (by omega)
  let B : FinAddSubgroup (ℕ →₀ H) :=
    dynCover (backwardWeissMap (algBernoulliShift H) (algBernoulliShift_injective H)) F 0 N
  have hle_B : ∀ n : ℕ, B ≤
      dynCover (backwardWeissMap (algBernoulliShift H) (algBernoulliShift_injective H)) F 0
        (n - 1) := fun n ↦ by
    rw [FinAddSubgroup.le_iff, toAddSubgroup_dynCover_backwardWeissMap,
      toAddSubgroup_dynCover_backwardWeissMap]
    refine iSup₂_le fun k _ ↦ ?_
    by_cases hk : k ≤ N
    · exact le_iSup₂_of_le k hk le_rfl
    · rw [hcomap_bot k (Nat.le_of_not_ge hk)]; exact bot_le
  have htend : Filter.Tendsto (fun n : ℕ ↦ weissCoverH B / (n : ℝ≥0∞)) Filter.atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
        (Or.inr (isFiniteEntropy_weissCoverH B).ne)
  rw [relEntropy_def]
  exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦
    ENNReal.div_le_div_right (IsEntropyFn.anti (hle_B n)) _)).trans htend.limsup_eq.le

end BernoulliShift

end AlgebraicExpansivity

end Papers.arxiv_2203_10394
