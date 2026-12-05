module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen and Marjan Sheibani,
   "Pseudo core invertibility in Banach *-algebras and its applications", arXiv:2209.10124,
   https://arxiv.org/abs/2209.10124. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import Mathlib.Algebra.Star.StarAlgHom
public import Papers.arxiv_2209_10124.Defs

import Mathlib.Tactic.NoncommRing

/-!
# Star-Projection Corner Calculus and Equivalence Transfer

Lean 4 formalization under standard Lean axioms of exact corner transfer on
`StarProjectionCorner hp` (`p A p`) for Drazin, core, and pseudo-core inverses, together with
`StarRingEquiv` invariance lemmas used in Lemma 2.5 and Sections 3–4 of Huanyin Chen and Marjan
Sheibani, *Pseudo core invertibility in Banach \*-algebras and its applications*
(`arXiv:2209.10124v1`, `main.tex`).

## Main declarations

- `Papers.arxiv_2209_10124.isDrazinInvertible_corner_iff`,
  `Papers.arxiv_2209_10124.posDrazinIndex_corner`,
  `Papers.arxiv_2209_10124.val_drazinInverse_corner`: exact corner invariance for Drazin inverses.
- `Papers.arxiv_2209_10124.isPseudoCoreInvertible_corner_iff`,
  `Papers.arxiv_2209_10124.val_pseudoCoreInverse_corner`,
  `Papers.arxiv_2209_10124.isCoreInvertible_corner_iff`,
  `Papers.arxiv_2209_10124.val_coreInverse_corner`: exact corner invariance for pseudo-core and
  core inverses.
- `Papers.arxiv_2209_10124.isPseudoCoreInvertible_starRingEquiv_iff`,
  `Papers.arxiv_2209_10124.map_pseudoCoreInverse_starRingEquiv`,
  `Papers.arxiv_2209_10124.posDrazinIndex_starRingEquiv`,
  `Papers.arxiv_2209_10124.isCoreInvertible_starRingEquiv_iff`: `StarRingEquiv` invariance.

## Source correspondence

- Infrastructure supporting Lemma 2.5 and Sections 3–4 of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_10124

open StarRing StarProjectionCorner

section CornerTransfer

variable {A : Type*} [Ring A] [StarRing A] {p : A}

private lemma isDrazinInverseOf_corner_iff_of_one_le (hp : IsStarProjection p)
    (a d : StarProjectionCorner hp) {k : ℕ} (hk : 1 ≤ k) :
    IsDrazinInverseOf a d k ↔ IsDrazinInverseOf a.val d.val k := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun h ↦ ⟨?_, ?_, val_injective ?_⟩⟩
  · simpa only [Commute, SemiconjBy, val_mul] using congrArg val h.1.eq
  · simpa only [val_mul] using congrArg val h.2.1
  · have hpow := congrArg val h.2.2
    rwa [val_mul, val_mul, val_pow a hk] at hpow
  · exact val_injective (by simpa only [val_mul] using h.1.eq)
  · exact val_injective (by simpa only [val_mul] using h.2.1)
  · rw [val_mul, val_mul, val_pow a hk]
    exact h.2.2

private lemma val_drazin_mem_corner_of_one_le (hp : IsStarProjection p)
    (a : StarProjectionCorner hp) {z : A} {k : ℕ} (hz : IsDrazinInverseOf a.val z k) :
    z ∈ Subsemigroup.corner p := by
  have hz_eq1 : z = a.val * z ^ 2 := by
    simpa using eq_pow_mul_pow_succ_of_commute_of_mul_self hz.1 hz.2.1 1
  have hz_eq2 : z = z ^ 2 * a.val := by
    simpa using eq_pow_succ_mul_pow_of_commute_of_mul_self hz.1 hz.2.1 1
  refine (Subsemigroup.mem_corner_iff hp.isIdempotentElem).mpr ⟨?_, ?_⟩
  · calc p * z = p * (a.val * z ^ 2) := by conv_lhs => rw [hz_eq1]
      _ = (p * a.val) * z ^ 2 := (mul_assoc _ _ _).symm
      _ = a.val * z ^ 2 := by rw [a.mul_val]
      _ = z := hz_eq1.symm
  · calc z * p = (z ^ 2 * a.val) * p := by conv_lhs => rw [hz_eq2]
      _ = z ^ 2 * (a.val * p) := mul_assoc _ _ _
      _ = z ^ 2 * a.val := by rw [a.val_mul_proj]
      _ = z := hz_eq2.symm

/-- Corner transfer for `IsDrazinInvertible`. -/
theorem isDrazinInvertible_corner_iff (hp : IsStarProjection p)
    (a : StarProjectionCorner hp) :
    IsDrazinInvertible a ↔ IsDrazinInvertible a.val := by
  refine ⟨fun ⟨d, k, hd⟩ ↦ ⟨d.val, max k 1, ?_⟩, fun ⟨z, k, hz⟩ ↦ ?_⟩
  · exact (isDrazinInverseOf_corner_iff_of_one_le hp a d (le_max_right k 1)).mp
      (hd.mono (le_max_left k 1))
  · have hz' := hz.mono (le_max_left k 1)
    have hmem := val_drazin_mem_corner_of_one_le hp a hz'
    let zc : StarProjectionCorner hp := ⟨⟨z, hmem⟩⟩
    have hzc : zc.val = z := val_mk _
    exact ⟨zc, max k 1,
      (isDrazinInverseOf_corner_iff_of_one_le hp a zc (le_max_right k 1)).mpr (hzc ▸ hz')⟩

/-- Corner transfer for `posDrazinIndex`. -/
theorem posDrazinIndex_corner (hp : IsStarProjection p) (a : StarProjectionCorner hp) :
    posDrazinIndex a = posDrazinIndex a.val := by
  by_cases ha : IsDrazinInvertible a
  · have ha1 : IsDrazinInvertible a.val := (isDrazinInvertible_corner_iff hp a).mp ha
    obtain ⟨hm, d, hd⟩ := ha.one_le_and_exists_posDrazinIndex
    obtain ⟨hm1, z, hz⟩ := ha1.one_le_and_exists_posDrazinIndex
    have hd1 : IsDrazinInverseOf a.val d.val (posDrazinIndex a) :=
      (isDrazinInverseOf_corner_iff_of_one_le hp a d hm).mp hd
    have hmem := val_drazin_mem_corner_of_one_le hp a hz
    let zc : StarProjectionCorner hp := ⟨⟨z, hmem⟩⟩
    have hzc : zc.val = z := val_mk _
    have hz_c : IsDrazinInverseOf a zc (posDrazinIndex a.val) :=
      (isDrazinInverseOf_corner_iff_of_one_le hp a zc hm1).mpr (hzc ▸ hz)
    exact le_antisymm (hz_c.posDrazinIndex_le hm1) (hd1.posDrazinIndex_le hm)
  · have ha1 : ¬ IsDrazinInvertible a.val := mt (isDrazinInvertible_corner_iff hp a).mpr ha
    have hnex : ¬ ∃ k : ℕ, 1 ≤ k ∧ ∃ x : StarProjectionCorner hp, IsDrazinInverseOf a x k :=
      fun ⟨k, _, x, hx⟩ ↦ ha ⟨x, k, hx⟩
    have hnex1 : ¬ ∃ k : ℕ, 1 ≤ k ∧ ∃ x : A, IsDrazinInverseOf a.val x k :=
      fun ⟨k, _, x, hx⟩ ↦ ha1 ⟨x, k, hx⟩
    simp only [posDrazinIndex_def, hnex, hnex1, ↓reduceDIte]

/-- Corner transfer for `drazinInverse`. -/
@[simp]
theorem val_drazinInverse_corner (hp : IsStarProjection p) (a : StarProjectionCorner hp) :
    (drazinInverse a).val = drazinInverse a.val := by
  by_cases ha : IsDrazinInvertible a
  · have hspec := ha.isDrazinInverseOf_posDrazinIndex
    have h1 := (isDrazinInverseOf_corner_iff_of_one_le hp a
      (drazinInverse a) ha.one_le_posDrazinIndex).mp hspec
    exact h1.eq_drazinInverse
  · have ha1 : ¬ IsDrazinInvertible a.val := mt (isDrazinInvertible_corner_iff hp a).mpr ha
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible ha,
      drazinInverse_eq_zero_of_not_isDrazinInvertible ha1, val_zero]

private lemma isPseudoCoreInverseOf_corner_iff (hp : IsStarProjection p)
    (a y : StarProjectionCorner hp) {m : ℕ} :
    IsPseudoCoreInverseOf a y m ↔ IsPseudoCoreInverseOf a.val y.val m := by
  refine ⟨fun ⟨hm, hI, hII, hIII⟩ ↦ ⟨hm, ?_, ?_, ?_⟩, fun ⟨hm, hI, hII, hIII⟩ ↦ ⟨hm, ?_, ?_, ?_⟩⟩
  · have h := congrArg val hI
    rwa [val_mul, val_pow a (Nat.succ_pos m), val_pow a hm] at h
  · have h := congrArg val hII
    rwa [val_mul, val_pow y (by decide : 1 ≤ 2)] at h
  · simpa only [val_star, val_mul] using congrArg val hIII
  · refine val_injective ?_
    rwa [val_mul, val_pow a (Nat.succ_pos m), val_pow a hm]
  · refine val_injective ?_
    rwa [val_mul, val_pow y (by decide : 1 ≤ 2)]
  · exact val_injective (by simpa only [val_star, val_mul] using hIII)

private lemma val_pseudoCore_mem_corner (hp : IsStarProjection p)
    (a : StarProjectionCorner hp) {z : A} {m : ℕ}
    (hz : IsPseudoCoreInverseOf a.val z m) : z ∈ Subsemigroup.corner p := by
  have hzaz : z * a.val * z = z := mul_self_eq_of_pow_mul_and_mul_sq hz.2.1 hz.2.2.1
  have hz_sq : z = a.val * z ^ 2 := hz.2.2.1.symm
  refine (Subsemigroup.mem_corner_iff hp.isIdempotentElem).mpr ⟨?_, ?_⟩
  · calc p * z = p * (a.val * z ^ 2) := by rw [← hz_sq]
      _ = (p * a.val) * z ^ 2 := (mul_assoc _ _ _).symm
      _ = a.val * z ^ 2 := by rw [a.mul_val]
      _ = z := hz.2.2.1
  · have hsa : star a.val * p = star a.val := by
      have hs := congrArg star a.mul_val
      simpa only [star_mul, hp.isSelfAdjoint.star_eq] using hs
    calc z * p = (z * a.val * z) * p := by rw [hzaz]
      _ = z * (a.val * z) * p := by noncomm_ring
      _ = z * star (a.val * z) * p := by rw [hz.2.2.2]
      _ = z * star z * (star a.val * p) := by rw [star_mul]; noncomm_ring
      _ = z * star z * star a.val := by rw [hsa]
      _ = z * star (a.val * z) := by rw [star_mul]; noncomm_ring
      _ = z * (a.val * z) := by rw [hz.2.2.2]
      _ = z := by rw [← mul_assoc, hzaz]

/-- Corner transfer for `IsPseudoCoreInvertible`. -/
theorem isPseudoCoreInvertible_corner_iff (hp : IsStarProjection p)
    (a : StarProjectionCorner hp) :
    IsPseudoCoreInvertible a ↔ IsPseudoCoreInvertible a.val := by
  refine ⟨fun ⟨y, m, hy⟩ ↦ ⟨y.val, m, (isPseudoCoreInverseOf_corner_iff hp a y).mp hy⟩,
    fun ⟨z, m, hz⟩ ↦ ?_⟩
  have hmem := val_pseudoCore_mem_corner hp a hz
  let zc : StarProjectionCorner hp := ⟨⟨z, hmem⟩⟩
  have hzc : zc.val = z := val_mk _
  exact ⟨zc, m, (isPseudoCoreInverseOf_corner_iff hp a zc).mpr (hzc ▸ hz)⟩

/-- Corner transfer for `pseudoCoreInverse`. -/
@[simp]
theorem val_pseudoCoreInverse_corner (hp : IsStarProjection p) (a : StarProjectionCorner hp) :
    (pseudoCoreInverse a).val = pseudoCoreInverse a.val := by
  by_cases ha : IsPseudoCoreInvertible a
  · have h := ha.isPseudoCoreInverseOf_pseudoCoreInverse
    exact ((isPseudoCoreInverseOf_corner_iff hp a _).mp h).eq_pseudoCoreInverse
  · have ha1 : ¬ IsPseudoCoreInvertible a.val :=
      mt (isPseudoCoreInvertible_corner_iff hp a).mpr ha
    rw [pseudoCoreInverse_eq_zero_of_not_isPseudoCoreInvertible ha,
      pseudoCoreInverse_eq_zero_of_not_isPseudoCoreInvertible ha1, val_zero]

/-- Corner transfer for `IsCoreInvertible`. -/
theorem isCoreInvertible_corner_iff (hp : IsStarProjection p)
    (a : StarProjectionCorner hp) :
    IsCoreInvertible a ↔ IsCoreInvertible a.val := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y.val, ?_⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  · exact isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mpr <|
      (isPseudoCoreInverseOf_corner_iff hp a y).mp <|
      isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mp hy
  · have hz1 := isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mp hz
    have hmem := val_pseudoCore_mem_corner hp a hz1
    let zc : StarProjectionCorner hp := ⟨⟨z, hmem⟩⟩
    have hzc : zc.val = z := val_mk _
    exact ⟨zc, isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mpr <|
      (isPseudoCoreInverseOf_corner_iff hp a zc).mpr (hzc ▸ hz1)⟩

/-- Corner transfer for `coreInverse`. -/
@[simp]
theorem val_coreInverse_corner (hp : IsStarProjection p) (a : StarProjectionCorner hp) :
    (coreInverse a).val = coreInverse a.val := by
  by_cases ha : IsCoreInvertible a
  · have ha1 := (isCoreInvertible_corner_iff hp a).mp ha
    have hpc := ha.coreInverse_eq_pseudoCoreInverse
    have hpc1 := ha1.coreInverse_eq_pseudoCoreInverse
    rw [hpc, val_pseudoCoreInverse_corner hp a, ← hpc1]
  · have ha1 : ¬ IsCoreInvertible a.val :=
      mt (isCoreInvertible_corner_iff hp a).mpr ha
    rw [coreInverse_eq_zero_of_not_isCoreInvertible ha,
      coreInverse_eq_zero_of_not_isCoreInvertible ha1, val_zero]

end CornerTransfer

section StarRingEquivTransfer

variable {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]

private lemma isDrazinInverseOf_map_iff (e : A ≃⋆+* B) {a d : A} {k : ℕ} :
    IsDrazinInverseOf (e a) (e d) k ↔ IsDrazinInverseOf a d k :=
  isDrazinInverseOf_map_iff_of_injective e.injective

private lemma isPseudoCoreInverseOf_map_iff (e : A ≃⋆+* B) {a x : A} {m : ℕ} :
    IsPseudoCoreInverseOf (e a) (e x) m ↔ IsPseudoCoreInverseOf a x m := by
  refine ⟨fun ⟨hm, hI, hII, hIII⟩ ↦ ⟨hm, ?_, ?_, ?_⟩, fun ⟨hm, hI, hII, hIII⟩ ↦ ⟨hm, ?_, ?_, ?_⟩⟩
  · simpa only [map_mul, map_pow, StarRingEquiv.symm_apply_apply] using congrArg e.symm hI
  · simpa only [map_mul, map_pow, StarRingEquiv.symm_apply_apply] using congrArg e.symm hII
  · simpa only [map_mul, map_star, StarRingEquiv.symm_apply_apply] using congrArg e.symm hIII
  · simpa only [map_mul, map_pow] using congrArg e hI
  · simpa only [map_mul, map_pow] using congrArg e hII
  · simpa only [map_mul, map_star] using congrArg e hIII

/-- Any `StarRingEquiv` preserves and reflects `IsPseudoCoreInvertible`. -/
theorem isPseudoCoreInvertible_starRingEquiv_iff (e : A ≃⋆+* B) {a : A} :
    IsPseudoCoreInvertible (e a) ↔ IsPseudoCoreInvertible a := by
  refine ⟨fun ⟨y, m, hy⟩ ↦ ⟨e.symm y, m, (isPseudoCoreInverseOf_map_iff e).mp ?_⟩,
    fun ⟨x, m, hx⟩ ↦ ⟨e x, m, (isPseudoCoreInverseOf_map_iff e).mpr hx⟩⟩
  simpa only [e.apply_symm_apply] using hy

/-- Any `StarRingEquiv` preserves `pseudoCoreInverse`. -/
@[scoped simp]
theorem map_pseudoCoreInverse_starRingEquiv (e : A ≃⋆+* B) (a : A) :
    e (pseudoCoreInverse a) = pseudoCoreInverse (e a) := by
  by_cases ha : IsPseudoCoreInvertible a
  · exact ((isPseudoCoreInverseOf_map_iff e).mpr
      ha.isPseudoCoreInverseOf_pseudoCoreInverse).eq_pseudoCoreInverse
  · have hea : ¬ IsPseudoCoreInvertible (e a) :=
      mt (isPseudoCoreInvertible_starRingEquiv_iff e).mp ha
    rw [pseudoCoreInverse_eq_zero_of_not_isPseudoCoreInvertible ha, map_zero,
      pseudoCoreInverse_eq_zero_of_not_isPseudoCoreInvertible hea]

/-- Any `StarRingEquiv` preserves `posDrazinIndex`. -/
@[scoped simp]
theorem posDrazinIndex_starRingEquiv (e : A ≃⋆+* B) (a : A) :
    posDrazinIndex (e a) = posDrazinIndex a := by
  by_cases ha : IsDrazinInvertible a
  · have hea : IsDrazinInvertible (e a) := ha.map e.toRingEquiv
    obtain ⟨hm, d, hd⟩ := ha.one_le_and_exists_posDrazinIndex
    obtain ⟨hm', y, hy⟩ := hea.one_le_and_exists_posDrazinIndex
    have hd' : IsDrazinInverseOf (e a) (e d) (posDrazinIndex a) :=
      (isDrazinInverseOf_map_iff e).mpr hd
    have hy' : IsDrazinInverseOf a (e.symm y) (posDrazinIndex (e a)) :=
      (isDrazinInverseOf_map_iff e).mp (by simpa only [e.apply_symm_apply] using hy)
    exact le_antisymm (hd'.posDrazinIndex_le hm) (hy'.posDrazinIndex_le hm')
  · have hea : ¬ IsDrazinInvertible (e a) := fun h ↦
      ha ((e.toRingEquiv.isDrazinInvertible_iff).mp h)
    have hnex1 : ¬ ∃ k : ℕ, 1 ≤ k ∧ ∃ x : B, IsDrazinInverseOf (e a) x k :=
      fun ⟨k, _, x, hx⟩ ↦ hea ⟨x, k, hx⟩
    have hnex2 : ¬ ∃ k : ℕ, 1 ≤ k ∧ ∃ x : A, IsDrazinInverseOf a x k :=
      fun ⟨k, _, x, hx⟩ ↦ ha ⟨x, k, hx⟩
    simp only [posDrazinIndex_def, hnex1, hnex2, ↓reduceDIte]

/-- Any `StarRingEquiv` preserves and reflects `IsCoreInvertible`. -/
theorem isCoreInvertible_starRingEquiv_iff (e : A ≃⋆+* B) {a : A} :
    IsCoreInvertible (e a) ↔ IsCoreInvertible a := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨e x, ?_⟩⟩
  · rw [isCoreInverseOf_iff_isPseudoCoreInverseOf_one, ← isPseudoCoreInverseOf_map_iff e,
      e.apply_symm_apply]
    exact isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mp hy
  · rw [isCoreInverseOf_iff_isPseudoCoreInverseOf_one, isPseudoCoreInverseOf_map_iff e]
    exact isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mp hx

end StarRingEquivTransfer

end Papers.arxiv_2209_10124
