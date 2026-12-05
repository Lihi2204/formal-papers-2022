module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Wang, "Levi-type Schur-Sergeev duality
   for general linear super groups", arXiv:2206.15213, https://arxiv.org/abs/2206.15213, DOI:
   https://doi.org/10.1142/s0219498823502328. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Init
public import Papers.arxiv_2206_15213.EnhancedSchur
public import Papers.arxiv_2206_15213.WeakDoubleHecke

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

/-!
# Levi-Type Schur--Sergeev Duality for General Linear Supergroups

Formalization of the mutual commutation of the enhanced Schur superalgebra $S'(m|n, r)$ and the
weak degenerate double Hecke algebra $\underline{\mathcal{H}}_r$, faithfulness of the level-$l$
action of $S(m|n, l)$ on $\underline{V}_l^{\otimes r}$, and both centralizer isomorphisms of
Levi-type Schur--Sergeev duality for even and odd enhanced vectors, under standard Lean axioms.

## Main declarations

- `enhTensorRepLevel`, `stdSchurLevelRep`, `enhTensorRep_commute_enhXOp`,
  `enhTensorRep_commute_weakDDHeckeRep`, `enhTensorRepLevel_commute_weakDDHeckeLevelRep`:
  level-restricted enhanced Schur representations and commutation with
  $\Xi_l(\underline{\mathcal{H}}_r^l)$ and $\Xi(\underline{\mathcal{H}}_r)$.
- `stdSchur_action_nondegenerate_enhSubspaceL`, `stdSchurLevelRep_injective`: non-degeneracy and
  faithfulness of the $S(m|n, l)$-action on $\underline{V}_l^{\otimes r}$.
- `enhancedSchurEquivWeakDDHeckeCentralizer`: first centralizer $R$-algebra isomorphism
  $S'(m|n, r) \simeq_R \mathrm{End}_{D(m|n, r)}(\underline{V}^{\otimes r})$ whenever `2` is
  invertible in `R`.
- `centralizer_enhTensorRepLevel_eq_weakDDHeckeLevelImage`,
  `centralizer_enhTensorRep_eq_weakDDHeckeImage`,
  `centralizerEnhTensorRepEquivWeakDDHeckeImage`, `leviSchurSergeevDuality`: levelwise and global
  second centralizer theorem $\mathrm{End}_{S'(m|n, r)}(\underline{V}^{\otimes r}) = D(m|n, r)$
  for $r \le m + n$, and combined Levi-type Schur--Sergeev duality.
- `exists_nontrivial_leviSchurSergeevDuality`: intended-domain non-vacuity and parity-distinction
  witness on $\mathbb{Q}^{1|1}$ in degree $2$.

## Source correspondence

- Lemma  part `(2)` in `main.tex` (`arXiv:2206.15213`):
  `enhTensorRepLevel_commute_weakDDHeckeLevelRep`, `enhTensorRep_commute_weakDDHeckeRep`.
- Proposition  in `main.tex` (`arXiv:2206.15213`):
  `stdSchur_action_nondegenerate_enhSubspaceL`, `stdSchurLevelRep_injective`.
- Theorem  in `main.tex` (`arXiv:2206.15213`):
  `enhancedSchurEquivWeakDDHeckeCentralizer`,
  `centralizer_enhTensorRepLevel_eq_weakDDHeckeLevelImage`,
  `centralizer_enhTensorRep_eq_weakDDHeckeImage`, `centralizerEnhTensorRepEquivWeakDDHeckeImage`,
  `leviSchurSergeevDuality`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2206_15213

public section

open SchurSuperalgebra

section CommutationAndLevelReps

variable (R : Type*) [CommRing R]

private theorem enhSubspaceI_le_enhSubspaceL (m n r : ℕ) {I : Finset (Fin r)} {l : ℕ}
    (hI : I.card = l) : enhSubspaceI R m n r I ≤ enhSubspaceL R m n r l := by
  rw [enhSubspaceL_eq_iSup_enhSubspaceI]
  exact le_iSup (fun J : {J : Finset (Fin r) // J.card = l} ↦ enhSubspaceI R m n r J.1) ⟨I, hI⟩

/-- On the prefix subspace `enhSubspaceI R m n r (prefixFinset r l)`, `enhTensorRep φ` agrees with
the level-`l` component `φ ⟨l, _⟩` acting on `V^{\otimes l}` via `enhSubspacePrefixEquiv`. -/
theorem enhTensorRep_apply_prefix (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (φ : EnhancedSchurSuperalgebra R m n r) (x : TensorPower R l (StdIdx m n → R)) :
    enhTensorRep R m n vOdd r φ (enhSubspacePrefixEquiv R m n hl x) =
      enhSubspacePrefixEquiv R m n hl
        (tensorRep R (stdIsOdd m n) l (φ ⟨l, Nat.lt_succ_of_le hl⟩) x) := by
  let lf : Fin (r + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
  have hxL : (enhSubspacePrefixEquiv R m n hl x : TensorPower R r (EnhIdx m n → R)) ∈
      enhSubspaceL R m n r l :=
    enhSubspaceI_le_enhSubspaceL R m n r (card_prefixFinset hl)
      (enhSubspacePrefixEquiv R m n hl x).2
  conv_lhs => rw [eq_sum_embedLevel R m n r φ, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_eq_single lf]
  · exact enhTensorRep_embedLevel_apply_prefix R m n vOdd hl (φ lf) x
  · intro k _ hkl
    have hne : l ≠ k.1 := fun h ↦ hkl (Fin.ext h.symm)
    exact enhTensorRep_embedLevel_eq_zero_of_mem_enhSubspaceL_ne R m n vOdd
      (Nat.lt_succ_iff.mp k.2) hne (φ k) hxL
  · intro hnot; exact absurd (Finset.mem_univ lf) hnot

/-- Every element of `EnhancedSchurSuperalgebra R m n r` preserves `enhSubspaceL R m n r l`. -/
theorem enhTensorRep_mapsTo_enhSubspaceL (m n : ℕ) (vOdd : Bool) {r : ℕ} (l : ℕ)
    (φ : EnhancedSchurSuperalgebra R m n r) {x : TensorPower R r (EnhIdx m n → R)}
    (hx : x ∈ enhSubspaceL R m n r l) :
    enhTensorRep R m n vOdd r φ x ∈ enhSubspaceL R m n r l := by
  rw [enhSubspaceL_def] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, hj, rfl⟩
    exact enhSubspaceI_le_enhSubspaceL R m n r hj
      (enhTensorRep_mem_enhSubspaceI R m n vOdd φ (enhSupport m n j)
        (enhTensorBasis_mem_enhSubspaceI R m n r rfl))
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro _ _ _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro c _ _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu

/-- Restriction of `enhTensorRep` to the invariant subspace `enhSubspaceL R m n r l`. -/
noncomputable def enhTensorRepLevel (m n : ℕ) (vOdd : Bool) (r l : ℕ) :
    EnhancedSchurSuperalgebra R m n r →ₐ[R] Module.End R (enhSubspaceL R m n r l) where
  toFun φ := (enhTensorRep R m n vOdd r φ).restrict
    (fun _ hx ↦ enhTensorRep_mapsTo_enhSubspaceL R m n vOdd l φ hx)
  map_one' := by
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    rw [LinearMap.coe_restrict_apply, map_one]; rfl
  map_mul' φ ψ := by
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    rw [LinearMap.coe_restrict_apply, map_mul]; rfl
  map_zero' := by
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    rw [LinearMap.coe_restrict_apply, map_zero]; rfl
  map_add' φ ψ := by
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    rw [LinearMap.coe_restrict_apply, map_add]; rfl
  commutes' c := by
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    rw [LinearMap.coe_restrict_apply, (enhTensorRep R m n vOdd r).commutes]; rfl

/-- Coercion of `enhTensorRepLevel` applied to `x ∈ enhSubspaceL R m n r l`. -/
@[simp] theorem coe_enhTensorRepLevel_apply (m n : ℕ) (vOdd : Bool) (r l : ℕ)
    (φ : EnhancedSchurSuperalgebra R m n r) (x : enhSubspaceL R m n r l) :
    (enhTensorRepLevel R m n vOdd r l φ x : TensorPower R r (EnhIdx m n → R)) =
      enhTensorRep R m n vOdd r φ x.1 := by rfl

/-- The unital level-`l` representation of `S(m|n, l)` on `enhSubspaceL R m n r l` induced by
`embedLevel`. -/
noncomputable def stdSchurLevelRep (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r) :
    SchurSuperalgebra R (stdIsOdd m n) l →ₐ[R] Module.End R (enhSubspaceL R m n r l) where
  toFun φ := enhTensorRepLevel R m n vOdd r l (embedLevel R m n r l hl φ)
  map_one' := by
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    rw [coe_enhTensorRepLevel_apply, enhTensorRep_embedLevel_one,
      enhSubspaceLProj_eq_self_of_mem R m n r l hx]; rfl
  map_mul' φ ψ := by rw [map_mul, map_mul]
  map_zero' := by rw [map_zero, map_zero]
  map_add' φ ψ := by rw [map_add, map_add]
  commutes' c := by
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, LinearMap.smul_apply,
      Submodule.coe_smul, coe_enhTensorRepLevel_apply, enhTensorRep_embedLevel_one,
      enhSubspaceLProj_eq_self_of_mem R m n r l hx]; rfl

/-- Coercion of `stdSchurLevelRep` applied to `x ∈ enhSubspaceL R m n r l`. -/
@[simp] theorem coe_stdSchurLevelRep_apply (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (φ : SchurSuperalgebra R (stdIsOdd m n) l) (x : enhSubspaceL R m n r l) :
    (stdSchurLevelRep R m n vOdd hl φ x : TensorPower R r (EnhIdx m n → R)) =
      enhTensorRep R m n vOdd r (embedLevel R m n r l hl φ) x.1 := by rfl

/-- The range of `enhTensorRepLevel` coincides with the range of `stdSchurLevelRep`. -/
theorem enhTensorRepLevel_range_eq_stdSchurLevelRep_range (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (hl : l ≤ r) :
    (enhTensorRepLevel R m n vOdd r l).range = (stdSchurLevelRep R m n vOdd hl).range := by
  ext f
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨φ ⟨l, Nat.lt_succ_of_le hl⟩, ?_⟩
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_stdSchurLevelRep_apply,
      coe_enhTensorRepLevel_apply]
    conv_rhs => rw [eq_sum_embedLevel R m n r φ, map_sum, LinearMap.sum_apply]
    symm
    rw [Finset.sum_eq_single (⟨l, Nat.lt_succ_of_le hl⟩ : Fin (r + 1))]
    · intro k _ hkl
      exact enhTensorRep_embedLevel_eq_zero_of_mem_enhSubspaceL_ne R m n vOdd
        (Nat.lt_succ_iff.mp k.2) (fun h ↦ hkl (Fin.ext h.symm)) (φ k) hx
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rintro ⟨ψ, rfl⟩
    exact ⟨embedLevel R m n r l hl ψ, rfl⟩

/-- Every element of `EnhancedSchurSuperalgebra R m n r` commutes with `enhXOp`. -/
theorem enhTensorRep_commute_enhXOp (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (φ : EnhancedSchurSuperalgebra R m n r) (σ : Equiv.Perm (Fin l)) :
    enhTensorRep R m n vOdd r φ * enhXOp R m n vOdd hl σ =
      enhXOp R m n vOdd hl σ * enhTensorRep R m n vOdd r φ := by
  apply (enhTensorBasis R m n r).ext; intro j
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  by_cases hj : enhSupport m n j = prefixFinset r l
  · let y : enhSubspaceI R m n r (prefixFinset r l) :=
      ⟨enhTensorBasis R m n r j, enhTensorBasis_mem_enhSubspaceI R m n r hj⟩
    let x : TensorPower R l (StdIdx m n → R) := (enhSubspacePrefixEquiv R m n hl).symm y
    have hxy : (enhSubspacePrefixEquiv R m n hl x : TensorPower R r (EnhIdx m n → R)) =
        enhTensorBasis R m n r j := by
      dsimp only [x]; rw [LinearEquiv.apply_symm_apply]
    rw [← hxy, enhXOp_apply_enhSubspacePrefixEquiv, enhTensorRep_apply_prefix,
      enhTensorRep_apply_prefix, enhXOp_apply_enhSubspacePrefixEquiv]
    congr 1; congr 1
    simpa [mul_apply_eq_comp] using
      (LinearMap.congr_fun
        (tensorRep_commute_permOp R (stdIsOdd m n) (φ ⟨l, Nat.lt_succ_of_le hl⟩) σ) x).symm
  · rw [enhXOp_apply_enhTensorBasis_of_ne R m n vOdd hl σ hj, map_zero]
    have hmem : enhTensorRep R m n vOdd r φ (enhTensorBasis R m n r j) ∈
        enhSubspaceI R m n r (enhSupport m n j) :=
      enhTensorRep_mem_enhSubspaceI R m n vOdd φ (enhSupport m n j)
        (enhTensorBasis_mem_enhSubspaceI R m n r rfl)
    have hvan : ∀ z ∈ enhSubspaceI R m n r (enhSupport m n j), enhXOp R m n vOdd hl σ z = 0 := by
      intro z hz
      rw [enhSubspaceI_def] at hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨k, hk, rfl⟩
        exact enhXOp_apply_enhTensorBasis_of_ne R m n vOdd hl σ (by rwa [show enhSupport m n k =
          enhSupport m n j from hk])
      · exact map_zero _
      · intro _ _ _ _ hu hv; rw [map_add, hu, hv, add_zero]
      · intro _ _ _ hu; rw [map_smul, hu, smul_zero]
    exact (hvan _ hmem).symm

/-- Every element of `EnhancedSchurSuperalgebra R m n r` commutes with the action of
`WeakDDHecke R r` on `\underline{V}^{\otimes r}`. -/
theorem enhTensorRep_commute_weakDDHeckeRep (m n : ℕ) (vOdd : Bool) {r : ℕ}
    (φ : EnhancedSchurSuperalgebra R m n r) (h : (WeakDDHecke R r)ᵐᵒᵖ) :
    enhTensorRep R m n vOdd r φ * weakDDHeckeRep R m n vOdd r h =
      weakDDHeckeRep R m n vOdd r h * enhTensorRep R m n vOdd r φ := by
  obtain ⟨u, rfl⟩ := MulOpposite.op_surjective h
  induction u using weakDDHecke_induction with
  | halg c =>
    rw [show weakDDHeckeRep R m n vOdd r (MulOpposite.op (algebraMap R (WeakDDHecke R r) c)) =
      algebraMap R _ c from (weakDDHeckeRep R m n vOdd r).commutes c]
    exact (Algebra.commutes c _).symm
  | hs i =>
    rw [weakDDHeckeRep_op_S]
    exact (enhTensorRep_commute_permOp R m n vOdd φ (adjSwap r i)).symm
  | hx l σ =>
    rw [weakDDHeckeRep_op_X]
    exact enhTensorRep_commute_enhXOp R m n vOdd (Nat.le_of_lt_succ l.2) φ σ
  | hmul u v hu hv =>
    rw [MulOpposite.op_mul, map_mul, ← mul_assoc, hv, mul_assoc, hu, ← mul_assoc]
  | hadd u v hu hv =>
    rw [MulOpposite.op_add, map_add, mul_add, add_mul, hu, hv]

/-- Every element of `enhTensorRep` lies in the centralizer of `weakDDHeckeImage`. -/
theorem enhTensorRep_mem_centralizer_weakDDHeckeImage (m n : ℕ) (vOdd : Bool) {r : ℕ}
    (φ : EnhancedSchurSuperalgebra R m n r) :
    enhTensorRep R m n vOdd r φ ∈
      Subalgebra.centralizer R
        (weakDDHeckeImage R m n vOdd r :
          Set (Module.End R (TensorPower R r (EnhIdx m n → R)))) := by
  rw [Subalgebra.mem_centralizer_iff, weakDDHeckeImage_def]
  rintro _ ⟨h, rfl⟩
  exact (enhTensorRep_commute_weakDDHeckeRep R m n vOdd φ h).symm

/-- Every element of `weakDDHeckeRep` lies in the centralizer of the image of `enhTensorRep`. -/
theorem weakDDHeckeRep_mem_centralizer_enhTensorRep (m n : ℕ) (vOdd : Bool) {r : ℕ}
    (h : (WeakDDHecke R r)ᵐᵒᵖ) :
    weakDDHeckeRep R m n vOdd r h ∈
      Subalgebra.centralizer R
        ((enhTensorRep R m n vOdd r).range :
          Set (Module.End R (TensorPower R r (EnhIdx m n → R)))) := by
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ ⟨φ, rfl⟩
  exact enhTensorRep_commute_weakDDHeckeRep R m n vOdd φ h

/-- `weakDDHeckeImage` is contained in the centralizer of the image of `enhTensorRep`. -/
theorem weakDDHeckeImage_le_centralizer_enhTensorRep (m n : ℕ) (vOdd : Bool) (r : ℕ) :
    weakDDHeckeImage R m n vOdd r ≤
      Subalgebra.centralizer R
        ((enhTensorRep R m n vOdd r).range :
          Set (Module.End R (TensorPower R r (EnhIdx m n → R)))) := by
  rw [weakDDHeckeImage_def]
  rintro _ ⟨h, rfl⟩
  exact weakDDHeckeRep_mem_centralizer_enhTensorRep R m n vOdd h

/-- For every `l ≤ r`, every `φ ∈ S'(m|n, r)` commutes with every element of
`\Xi_l(\underline{\mathcal{H}}_r^l)` in `\mathrm{End}_R(\underline{V}_l^{\otimes r})`. -/
theorem enhTensorRepLevel_commute_weakDDHeckeLevelRep (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (hl : l ≤ r) (φ : EnhancedSchurSuperalgebra R m n r) (h : (WeakDDHeckeLevel R r l)ᵐᵒᵖ) :
    enhTensorRepLevel R m n vOdd r l φ * weakDDHeckeLevelRep R m n vOdd hl h =
      weakDDHeckeLevelRep R m n vOdd hl h * enhTensorRepLevel R m n vOdd r l φ := by
  obtain ⟨u, rfl⟩ := MulOpposite.op_surjective h
  induction u using weakDDHeckeLevel_induction with
  | halg c =>
    rw [show weakDDHeckeLevelRep R m n vOdd hl
        (MulOpposite.op (algebraMap R (WeakDDHeckeLevel R r l) c)) = algebraMap R _ c from
      (weakDDHeckeLevelRep R m n vOdd hl).commutes c]
    exact (Algebra.commutes c _).symm
  | hs i =>
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    rw [mul_apply_eq_comp, mul_apply_eq_comp, coe_enhTensorRepLevel_apply,
      weakDDHeckeLevelRep_op_S]
    simpa [mul_apply_eq_comp] using
      (LinearMap.congr_fun (enhTensorRep_commute_permOp R m n vOdd φ (adjSwap r i)) x).symm
  | hx σ =>
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    rw [mul_apply_eq_comp, mul_apply_eq_comp, coe_enhTensorRepLevel_apply,
      weakDDHeckeLevelRep_op_X]
    simpa [mul_apply_eq_comp] using
      LinearMap.congr_fun (enhTensorRep_commute_enhXOp R m n vOdd hl φ σ) x
  | hmul u v hu hv =>
    rw [MulOpposite.op_mul, map_mul, ← mul_assoc, hv, mul_assoc, hu, ← mul_assoc]
  | hadd u v hu hv =>
    rw [MulOpposite.op_add, map_add, mul_add, add_mul, hu, hv]

/-- `weakDDHeckeLevelImage` is contained in the centralizer of `enhTensorRepLevel`'s range. -/
theorem weakDDHeckeLevelImage_le_centralizer_enhTensorRepLevel (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (hl : l ≤ r) :
    weakDDHeckeLevelImage R m n vOdd hl ≤
      Subalgebra.centralizer R
        ((enhTensorRepLevel R m n vOdd r l).range :
          Set (Module.End R (enhSubspaceL R m n r l))) := by
  rw [weakDDHeckeLevelImage_def]
  rintro _ ⟨h, rfl⟩
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ ⟨φ, rfl⟩
  exact enhTensorRepLevel_commute_weakDDHeckeLevelRep R m n vOdd hl φ h

end CommutationAndLevelReps

section Faithfulness

variable (R : Type*) [CommRing R]

/-- Non-degeneracy of the `S(m|n, l)`-action on `\underline{V}_l^{\otimes r}`: if every element
of `S(m|n, l)` annihilates `w ∈ \underline{V}_l^{\otimes r}`, then `w = 0`. -/
theorem stdSchur_action_nondegenerate_enhSubspaceL (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    {w : TensorPower R r (EnhIdx m n → R)} (hw : w ∈ enhSubspaceL R m n r l)
    (hzero : ∀ φ : SchurSuperalgebra R (stdIsOdd m n) l,
      enhTensorRep R m n vOdd r (embedLevel R m n r l hl φ) w = 0) :
    w = 0 := by
  have h1 := hzero 1
  rw [enhTensorRep_embedLevel_one, enhSubspaceLProj_eq_self_of_mem R m n r l hw] at h1
  exact h1

/-- Faithfulness of the level-`l` representation `stdSchurLevelRep` of `S(m|n, l)` on
`\underline{V}_l^{\otimes r}`. -/
theorem stdSchurLevelRep_injective (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r) :
    Function.Injective (stdSchurLevelRep R m n vOdd hl) := by
  intro φ ψ hφψ
  apply stdTensorRep_injective R m n l
  apply LinearMap.ext; intro x
  apply (enhSubspacePrefixEquiv R m n hl).injective
  apply Subtype.ext
  have hxL : (enhSubspacePrefixEquiv R m n hl x : TensorPower R r (EnhIdx m n → R)) ∈
      enhSubspaceL R m n r l :=
    enhSubspaceI_le_enhSubspaceL R m n r (card_prefixFinset hl)
      (enhSubspacePrefixEquiv R m n hl x).2
  have hact := congr_arg Subtype.val (LinearMap.congr_fun hφψ ⟨_, hxL⟩)
  rw [coe_stdSchurLevelRep_apply, coe_stdSchurLevelRep_apply,
    enhTensorRep_embedLevel_apply_prefix, enhTensorRep_embedLevel_apply_prefix] at hact
  exact hact

end Faithfulness

section FirstCentralizer

variable (R : Type*) [CommRing R]

private theorem centralizer_weakDDHeckeImage_mapsTo_enhSubspaceI (m n : ℕ) (vOdd : Bool) {r : ℕ}
    {f : Module.End R (TensorPower R r (EnhIdx m n → R))}
    (hf : f ∈ Subalgebra.centralizer R
      (weakDDHeckeImage R m n vOdd r : Set (Module.End R (TensorPower R r (EnhIdx m n → R)))))
    (I : Finset (Fin r)) {x : TensorPower R r (EnhIdx m n → R)}
    (hx : x ∈ enhSubspaceI R m n r I) :
    f x ∈ enhSubspaceI R m n r I := by
  rw [Subalgebra.mem_centralizer_iff] at hf
  have hcomm : enhSubspaceIProj R m n r I * f = f * enhSubspaceIProj R m n r I :=
    hf _ (enhSubspaceIProj_mem_weakDDHeckeImage R m n vOdd I)
  have hfx : f x = enhSubspaceIProj R m n r I (f x) := by
    have h1 := LinearMap.congr_fun hcomm x
    simp only [mul_apply_eq_comp] at h1
    rw [h1, enhSubspaceIProj_eq_self_of_mem R m n r hx]
  rw [hfx]
  exact enhSubspaceIProj_mem R m n r I (f x)

/-- First centralizer isomorphism of Levi-type Schur--Sergeev duality: whenever `2` is invertible
in `R`, `enhTensorRep` induces an `R`-algebra isomorphism
`S'(m|n, r) ≃ₐ[R] End_{D(m|n, r)}(\underline{V}^{\otimes r})`, uniformly for both parities of the
enhanced vector. -/
noncomputable def enhancedSchurEquivWeakDDHeckeCentralizer [Invertible (2 : R)]
    (m n : ℕ) (vOdd : Bool) (r : ℕ) :
    EnhancedSchurSuperalgebra R m n r ≃ₐ[R]
      Subalgebra.centralizer R
        (weakDDHeckeImage R m n vOdd r : Set (Module.End R (TensorPower R r (EnhIdx m n → R)))) :=
  AlgEquiv.ofBijective
    ((enhTensorRep R m n vOdd r).codRestrict _
      (enhTensorRep_mem_centralizer_weakDDHeckeImage R m n vOdd))
    ⟨fun φ ψ h ↦ enhTensorRep_injective R m n vOdd r (congr_arg Subtype.val h), by
      rintro ⟨ϕ, hϕ⟩
      have hϕ_comm : ∀ g ∈ weakDDHeckeImage R m n vOdd r, g * ϕ = ϕ * g := by
        have h := hϕ; rw [Subalgebra.mem_centralizer_iff] at h; exact h
      have hcomm_perm : ∀ w : Equiv.Perm (Fin r),
          permOp R (enhIsOdd m n vOdd) w * ϕ = ϕ * permOp R (enhIsOdd m n vOdd) w :=
        fun w ↦ hϕ_comm _ (permOp_mem_weakDDHeckeImage R m n vOdd w)
      have hlevel : ∀ l : Fin (r + 1),
          ∃ ψ : SchurSuperalgebra R (stdIsOdd m n) l.1,
            ∀ x : TensorPower R l.1 (StdIdx m n → R),
              ϕ (enhSubspacePrefixEquiv R m n (Nat.le_of_lt_succ l.2) x) =
                enhSubspacePrefixEquiv R m n (Nat.le_of_lt_succ l.2)
                  (tensorRep R (stdIsOdd m n) l.1 ψ x) := by
        intro l
        have hl : l.1 ≤ r := Nat.le_of_lt_succ l.2
        let e := enhSubspacePrefixEquiv R m n hl
        let ϕres : Module.End R (enhSubspaceI R m n r (prefixFinset r l.1)) :=
          ϕ.restrict (fun _ hx ↦ centralizer_weakDDHeckeImage_mapsTo_enhSubspaceI R m n vOdd hϕ
            (prefixFinset r l.1) hx)
        let ϕ' : Module.End R (TensorPower R l.1 (StdIdx m n → R)) :=
          e.symm.toLinearMap.comp (ϕres.comp e.toLinearMap)
        have hϕ'_mem : ϕ' ∈ Subalgebra.centralizer R
            (symGroupImage R (stdIsOdd m n) l.1 :
              Set (Module.End R (TensorPower R l.1 (StdIdx m n → R)))) := by
          rw [mem_centralizer_symGroupImage_iff]
          intro σ
          apply LinearMap.ext; intro x
          apply e.injective; apply Subtype.ext
          have hcomm_x : enhXOp R m n vOdd hl σ * ϕ = ϕ * enhXOp R m n vOdd hl σ :=
            hϕ_comm _ (enhXOp_mem_weakDDHeckeImage R m n vOdd hl σ)
          have h1 := LinearMap.congr_fun hcomm_x (e x : TensorPower R r (EnhIdx m n → R))
          simp only [mul_apply_eq_comp] at h1
          have he_apply : ∀ z : TensorPower R l.1 (StdIdx m n → R),
              (e (ϕ' z) : TensorPower R r (EnhIdx m n → R)) = ϕ (e z) := by
            intro z
            change (e (e.symm (ϕres (e z))) : TensorPower R r (EnhIdx m n → R)) = _
            rw [LinearEquiv.apply_symm_apply]; rfl
          change (e (permOp R (stdIsOdd m n) σ (ϕ' x)) : TensorPower R r (EnhIdx m n → R)) =
            (e (ϕ' (permOp R (stdIsOdd m n) σ x)) : TensorPower R r (EnhIdx m n → R))
          rw [← enhXOp_apply_enhSubspacePrefixEquiv R m n vOdd hl σ (ϕ' x), he_apply, h1,
            enhXOp_apply_enhSubspacePrefixEquiv R m n vOdd hl σ x, ← he_apply]
        let ψ := (stdSchurEquivSymGroupCentralizer R m n l.1).symm ⟨ϕ', hϕ'_mem⟩
        refine ⟨ψ, fun x ↦ ?_⟩
        have hψ : tensorRep R (stdIsOdd m n) l.1 ψ = ϕ' := by
          have h := congr_arg Subtype.val
            ((stdSchurEquivSymGroupCentralizer R m n l.1).apply_symm_apply ⟨ϕ', hϕ'_mem⟩)
          rw [stdSchurEquivSymGroupCentralizer_apply] at h
          exact h
        rw [hψ]
        change ϕ (e x) = (e (e.symm (ϕres (e x))) : TensorPower R r (EnhIdx m n → R))
        rw [LinearEquiv.apply_symm_apply]; rfl
      choose ψ hψ using hlevel
      let ξ : EnhancedSchurSuperalgebra R m n r := ψ
      refine ⟨ξ, Subtype.ext ?_⟩
      change enhTensorRep R m n vOdd r ξ = ϕ
      apply (enhTensorBasis R m n r).ext; intro j
      let I := enhSupport m n j
      have hl : I.card ≤ r := card_enhSupport_le m n j
      let lf : Fin (r + 1) := ⟨I.card, Nat.lt_succ_of_le hl⟩
      obtain ⟨w, hw⟩ := exists_perm_preimage_eq_prefixFinset I rfl
      have hw_mem : permOp R (enhIsOdd m n vOdd) w (enhTensorBasis R m n r j) ∈
          enhSubspaceI R m n r (prefixFinset r I.card) :=
        permOp_mapsTo_enhSubspaceI_prefix R m n vOdd hw
          (enhTensorBasis_mem_enhSubspaceI R m n r rfl)
      let x : TensorPower R I.card (StdIdx m n → R) :=
        (enhSubspacePrefixEquiv R m n hl).symm ⟨_, hw_mem⟩
      have hx : (enhSubspacePrefixEquiv R m n hl x : TensorPower R r (EnhIdx m n → R)) =
          permOp R (enhIsOdd m n vOdd) w (enhTensorBasis R m n r j) := by
        dsimp only [x]; rw [LinearEquiv.apply_symm_apply]
      have hagree : enhTensorRep R m n vOdd r ξ (permOp R (enhIsOdd m n vOdd) w
          (enhTensorBasis R m n r j)) =
          ϕ (permOp R (enhIsOdd m n vOdd) w (enhTensorBasis R m n r j)) := by
        rw [← hx, enhTensorRep_apply_prefix, hψ lf x]
      have hL : enhTensorRep R m n vOdd r ξ (enhTensorBasis R m n r j) =
          permOp R (enhIsOdd m n vOdd) w⁻¹
            (enhTensorRep R m n vOdd r ξ
              (permOp R (enhIsOdd m n vOdd) w (enhTensorBasis R m n r j))) := by
        have h1 := LinearMap.congr_fun (enhTensorRep_commute_permOp R m n vOdd ξ w)
          (enhTensorBasis R m n r j)
        simp only [mul_apply_eq_comp] at h1
        rw [← h1]
        have h2 := LinearMap.congr_fun (permOp_inv_mul R (enhIsOdd m n vOdd) w)
          (enhTensorRep R m n vOdd r ξ (enhTensorBasis R m n r j))
        rw [mul_apply_eq_comp, one_apply_eq_self] at h2
        exact h2.symm
      have hR : ϕ (enhTensorBasis R m n r j) =
          permOp R (enhIsOdd m n vOdd) w⁻¹
            (ϕ (permOp R (enhIsOdd m n vOdd) w (enhTensorBasis R m n r j))) := by
        have h1 := LinearMap.congr_fun (hcomm_perm w) (enhTensorBasis R m n r j)
        simp only [mul_apply_eq_comp] at h1
        rw [← h1]
        have h2 := LinearMap.congr_fun (permOp_inv_mul R (enhIsOdd m n vOdd) w)
          (ϕ (enhTensorBasis R m n r j))
        rw [mul_apply_eq_comp, one_apply_eq_self] at h2
        exact h2.symm
      rw [hL, hR, hagree]⟩

/-- Underlying endomorphism of `enhancedSchurEquivWeakDDHeckeCentralizer`. -/
@[simp] theorem enhancedSchurEquivWeakDDHeckeCentralizer_apply [Invertible (2 : R)]
    (m n : ℕ) (vOdd : Bool) (r : ℕ) (φ : EnhancedSchurSuperalgebra R m n r) :
    ((enhancedSchurEquivWeakDDHeckeCentralizer R m n vOdd r φ :
      Subalgebra.centralizer R
        (weakDDHeckeImage R m n vOdd r : Set (Module.End R (TensorPower R r (EnhIdx m n → R))))) :
      Module.End R (TensorPower R r (EnhIdx m n → R))) = enhTensorRep R m n vOdd r φ := by rfl

end FirstCentralizer

section SecondCentralizer

variable (R : Type*) [CommRing R]

/-- Every element commuting with `enhTensorRep.range` preserves every level subspace
`enhSubspaceL R m n r l`. -/
theorem centralizer_enhTensorRep_mapsTo_enhSubspaceL (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (hl : l ≤ r) {ψ : Module.End R (TensorPower R r (EnhIdx m n → R))}
    (hψ : ψ ∈ Subalgebra.centralizer R
      ((enhTensorRep R m n vOdd r).range :
        Set (Module.End R (TensorPower R r (EnhIdx m n → R)))))
    {x : TensorPower R r (EnhIdx m n → R)} (hx : x ∈ enhSubspaceL R m n r l) :
    ψ x ∈ enhSubspaceL R m n r l := by
  rw [Subalgebra.mem_centralizer_iff] at hψ
  have hcomm : enhSubspaceLProj R m n r l * ψ = ψ * enhSubspaceLProj R m n r l := by
    rw [← enhTensorRep_embedLevel_one R m n vOdd hl]
    exact hψ _ ⟨embedLevel R m n r l hl 1, rfl⟩
  have h1 := LinearMap.congr_fun hcomm x
  simp only [mul_apply_eq_comp] at h1
  rw [enhSubspaceLProj_eq_self_of_mem R m n r l hx] at h1
  rw [← h1]
  exact enhSubspaceLProj_mem R m n r l (ψ x)

/-- Every element commuting with `enhTensorRep.range` decomposes as the sum of the zero-extensions
of its level restrictions. -/
theorem eq_sum_extLevelEnd_restrict_of_mem_centralizer_enhTensorRep (m n : ℕ) (vOdd : Bool)
    {r : ℕ} {ψ : Module.End R (TensorPower R r (EnhIdx m n → R))}
    (hψ : ψ ∈ Subalgebra.centralizer R
      ((enhTensorRep R m n vOdd r).range :
        Set (Module.End R (TensorPower R r (EnhIdx m n → R))))) :
    ψ = ∑ l : Fin (r + 1),
      extLevelEnd R m n r l.1
        (ψ.restrict (fun _ hx ↦ centralizer_enhTensorRep_mapsTo_enhSubspaceL R m n vOdd
          (Nat.le_of_lt_succ l.2) hψ hx)) := by
  apply (enhTensorBasis R m n r).ext; intro j
  rw [LinearMap.sum_apply]
  let k : Fin (r + 1) := ⟨(enhSupport m n j).card, Nat.lt_succ_of_le (card_enhSupport_le m n j)⟩
  have hmem : enhTensorBasis R m n r j ∈ enhSubspaceL R m n r k.1 :=
    enhTensorBasis_mem_enhSubspaceL R m n r k.1 rfl
  rw [Finset.sum_eq_single k]
  · rw [extLevelEnd_apply_of_mem R m n r k.1 _ hmem, LinearMap.coe_restrict_apply]
  · intro l _ hlk
    exact extLevelEnd_apply_of_mem_ne R m n r (fun h ↦ hlk (Fin.ext h.symm)) _ hmem
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

private theorem extLevelEnd_mem_centralizer_of_level (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    {f : Module.End R (enhSubspaceL R m n r l)}
    (hf : f ∈ Subalgebra.centralizer R
      ((enhTensorRepLevel R m n vOdd r l).range :
        Set (Module.End R (enhSubspaceL R m n r l)))) :
    extLevelEnd R m n r l f ∈
      Subalgebra.centralizer R
        ((enhTensorRep R m n vOdd r).range :
          Set (Module.End R (TensorPower R r (EnhIdx m n → R)))) := by
  rw [Subalgebra.mem_centralizer_iff] at hf ⊢
  rintro _ ⟨φ, rfl⟩
  have hfl : enhTensorRepLevel R m n vOdd r l φ * f = f * enhTensorRepLevel R m n vOdd r l φ :=
    hf _ ⟨φ, rfl⟩
  apply (enhTensorBasis R m n r).ext; intro j
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mul_apply_eq_comp]
  by_cases hj : (enhSupport m n j).card = l
  · have hmem : enhTensorBasis R m n r j ∈ enhSubspaceL R m n r l :=
      enhTensorBasis_mem_enhSubspaceL R m n r l hj
    have hmem' : enhTensorRep R m n vOdd r φ (enhTensorBasis R m n r j) ∈
        enhSubspaceL R m n r l :=
      enhTensorRep_mapsTo_enhSubspaceL R m n vOdd l φ hmem
    rw [extLevelEnd_apply_of_mem R m n r l f hmem, extLevelEnd_apply_of_mem R m n r l f hmem']
    exact congr_arg Subtype.val (LinearMap.congr_fun hfl ⟨enhTensorBasis R m n r j, hmem⟩)
  · have hmem : enhTensorBasis R m n r j ∈ enhSubspaceL R m n r (enhSupport m n j).card :=
      enhTensorBasis_mem_enhSubspaceL R m n r _ rfl
    have hmem' : enhTensorRep R m n vOdd r φ (enhTensorBasis R m n r j) ∈
        enhSubspaceL R m n r (enhSupport m n j).card :=
      enhTensorRep_mapsTo_enhSubspaceL R m n vOdd _ φ hmem
    rw [extLevelEnd_apply_of_mem_ne R m n r hj f hmem, map_zero,
      extLevelEnd_apply_of_mem_ne R m n r hj f hmem']

private theorem prefix_supported_restrict_mem_weakDDHeckeLevelImage (m n : ℕ) (vOdd : Bool)
    {r l : ℕ} (hl : l ≤ r) (hr : r ≤ m + n)
    {θ : Module.End R (TensorPower R r (EnhIdx m n → R))}
    (hθ_comm : θ ∈ Subalgebra.centralizer R
      ((enhTensorRep R m n vOdd r).range :
        Set (Module.End R (TensorPower R r (EnhIdx m n → R)))))
    (hθ_left : enhSubspaceIProj R m n r (prefixFinset r l) * θ = θ)
    (hθ_right : θ * enhSubspaceIProj R m n r (prefixFinset r l) = θ) :
    θ.restrict (fun _ hx ↦ centralizer_enhTensorRep_mapsTo_enhSubspaceL R m n vOdd hl hθ_comm hx) ∈
      weakDDHeckeLevelImage R m n vOdd hl := by
  let e := enhSubspacePrefixEquiv R m n hl
  have hθ_maps : ∀ x : TensorPower R r (EnhIdx m n → R),
      θ x ∈ enhSubspaceI R m n r (prefixFinset r l) := by
    intro x
    rw [← LinearMap.congr_fun hθ_left x, mul_apply_eq_comp]
    exact enhSubspaceIProj_mem R m n r (prefixFinset r l) (θ x)
  let θres : Module.End R (enhSubspaceI R m n r (prefixFinset r l)) :=
    θ.restrict (fun x _ ↦ hθ_maps x)
  let θ' : Module.End R (TensorPower R l (StdIdx m n → R)) :=
    e.symm.toLinearMap.comp (θres.comp e.toLinearMap)
  have hθ'_apply : ∀ x : TensorPower R l (StdIdx m n → R),
      (e (θ' x) : TensorPower R r (EnhIdx m n → R)) = θ (e x) := by
    intro x
    change (e (e.symm (θres (e x))) : TensorPower R r (EnhIdx m n → R)) = _
    rw [LinearEquiv.apply_symm_apply]; rfl
  have hθ'_mem : θ' ∈ Subalgebra.centralizer R
      ((tensorRep R (stdIsOdd m n) l).range :
        Set (Module.End R (TensorPower R l (StdIdx m n → R)))) := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨φ, rfl⟩
    apply LinearMap.ext; intro x
    apply e.injective; apply Subtype.ext
    have hcomm_φ : enhTensorRep R m n vOdd r (embedLevel R m n r l hl φ) * θ =
        θ * enhTensorRep R m n vOdd r (embedLevel R m n r l hl φ) := by
      have h := hθ_comm; rw [Subalgebra.mem_centralizer_iff] at h
      exact h _ ⟨embedLevel R m n r l hl φ, rfl⟩
    have h1 := LinearMap.congr_fun hcomm_φ (e x : TensorPower R r (EnhIdx m n → R))
    simp only [mul_apply_eq_comp] at h1
    change (e (tensorRep R (stdIsOdd m n) l φ (θ' x)) : TensorPower R r (EnhIdx m n → R)) =
      (e (θ' (tensorRep R (stdIsOdd m n) l φ x)) : TensorPower R r (EnhIdx m n → R))
    rw [← enhTensorRep_embedLevel_apply_prefix R m n vOdd hl φ (θ' x), hθ'_apply, h1,
      enhTensorRep_embedLevel_apply_prefix R m n vOdd hl φ x, ← hθ'_apply]
  let z : (MonoidAlgebra R (Equiv.Perm (Fin l)))ᵐᵒᵖ :=
    (stdSymGroupEquivSchurCentralizer R m n l (le_trans hl hr)).symm ⟨θ', hθ'_mem⟩
  have hz_eq : symGroupRep R (stdIsOdd m n) l z = θ' := by
    have h := congr_arg Subtype.val
      ((stdSymGroupEquivSchurCentralizer R m n l (le_trans hl hr)).apply_symm_apply ⟨θ', hθ'_mem⟩)
    rw [stdSymGroupEquivSchurCentralizer_apply] at h
    exact h
  obtain ⟨u, hu⟩ := MulOpposite.op_surjective z
  rw [← hu] at hz_eq
  have hlift : ∀ v : MonoidAlgebra R (Equiv.Perm (Fin l)),
      ∃ g : Module.End R (enhSubspaceL R m n r l),
        g ∈ weakDDHeckeLevelImage R m n vOdd hl ∧
        (∀ x : TensorPower R l (StdIdx m n → R),
          (g ⟨e x, enhSubspaceI_le_enhSubspaceL R m n r (card_prefixFinset hl) (e x).2⟩ :
            TensorPower R r (EnhIdx m n → R)) =
            e (symGroupRep R (stdIsOdd m n) l (MulOpposite.op v) x)) ∧
        (∀ (j : Fin r → EnhIdx m n) (hj : (enhSupport m n j).card = l),
          enhSupport m n j ≠ prefixFinset r l →
          (g ⟨enhTensorBasis R m n r j, enhTensorBasis_mem_enhSubspaceL R m n r l hj⟩ :
            TensorPower R r (EnhIdx m n → R)) = 0) := by
    intro v
    induction v using MonoidAlgebra.induction_linear with
    | zero =>
      refine ⟨0, zero_mem _, fun x ↦ by simp, fun _ _ _ ↦ by simp⟩
    | add v₁ v₂ hv₁ hv₂ =>
      obtain ⟨g₁, hg₁, h1p, h1n⟩ := hv₁
      obtain ⟨g₂, hg₂, h2p, h2n⟩ := hv₂
      refine ⟨g₁ + g₂, add_mem hg₁ hg₂, fun x ↦ ?_, fun j hj hne ↦ ?_⟩
      · simp [MulOpposite.op_add, map_add, h1p x, h2p x]
      · simp [h1n j hj hne, h2n j hj hne]
    | single σ c =>
      refine ⟨c • (enhXOp R m n vOdd hl σ).restrict
          (fun _ _ ↦ enhXOp_mapsTo_enhSubspaceL R m n vOdd hl σ _),
        Subalgebra.smul_mem _ (enhXOp_restrict_mem_weakDDHeckeLevelImage R m n vOdd hl σ) c,
        fun x ↦ ?_, fun j hj hne ↦ ?_⟩
      · simp only [LinearMap.smul_apply, Submodule.coe_smul, LinearMap.coe_restrict_apply,
          symGroupRep_op_single, map_smul, e]
        rw [enhXOp_apply_enhSubspacePrefixEquiv]
      · simp [enhXOp_apply_enhTensorBasis_of_ne R m n vOdd hl σ hne]
  obtain ⟨g, hg_mem, hg_pref, hg_other⟩ := hlift u
  have hEq : θ.restrict
      (fun _ hx ↦ centralizer_enhTensorRep_mapsTo_enhSubspaceL R m n vOdd hl hθ_comm hx) = g := by
    have hspan : ∀ y ∈ enhSubspaceL R m n r l, θ y = extLevelEnd R m n r l g y := by
      intro y hy
      rw [enhSubspaceL_def] at hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, hj, rfl⟩
        have hmemL : enhTensorBasis R m n r j ∈ enhSubspaceL R m n r l :=
          enhTensorBasis_mem_enhSubspaceL R m n r l hj
        rw [extLevelEnd_apply_of_mem R m n r l g hmemL]
        by_cases hjp : enhSupport m n j = prefixFinset r l
        · let x : TensorPower R l (StdIdx m n → R) :=
            e.symm ⟨enhTensorBasis R m n r j, enhTensorBasis_mem_enhSubspaceI R m n r hjp⟩
          have hx : (e x : TensorPower R r (EnhIdx m n → R)) = enhTensorBasis R m n r j := by
            dsimp only [x]; rw [LinearEquiv.apply_symm_apply]
          have hsub : (⟨enhTensorBasis R m n r j, hmemL⟩ : enhSubspaceL R m n r l) =
            ⟨e x, enhSubspaceI_le_enhSubspaceL R m n r (card_prefixFinset hl) (e x).2⟩ :=
            Subtype.ext hx.symm
          rw [hsub, hg_pref x, hz_eq, hθ'_apply x, hx]
        · rw [hg_other j hj hjp, ← LinearMap.congr_fun hθ_right (enhTensorBasis R m n r j),
            mul_apply_eq_comp, enhSubspaceIProj_enhTensorBasis,
            ite_eq_right_iff.mpr (fun h ↦ (hjp h).elim), map_zero]
      · rw [map_zero, map_zero]
      · intro _ _ _ _ ih₁ ih₂; rw [map_add, map_add, ih₁, ih₂]
      · intro _ _ _ ih₁; rw [map_smul, map_smul, ih₁]
    apply LinearMap.ext; rintro ⟨y, hy⟩; apply Subtype.ext
    rw [LinearMap.coe_restrict_apply, hspan y hy, extLevelEnd_apply_of_mem R m n r l g hy]
  rw [hEq]; exact hg_mem

/-- Levelwise second centralizer theorem: when `l ≤ r ≤ m + n`, the centralizer of
`S'(m|n, r)` on `\underline{V}_l^{\otimes r}` equals `D(m|n, r)_l`. -/
theorem centralizer_enhTensorRepLevel_eq_weakDDHeckeLevelImage (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (hl : l ≤ r) (hr : r ≤ m + n) :
    Subalgebra.centralizer R
      ((enhTensorRepLevel R m n vOdd r l).range :
        Set (Module.End R (enhSubspaceL R m n r l))) =
      weakDDHeckeLevelImage R m n vOdd hl := by
  apply le_antisymm _ (weakDDHeckeLevelImage_le_centralizer_enhTensorRepLevel R m n vOdd hl)
  intro f hf
  let ψ : Module.End R (TensorPower R r (EnhIdx m n → R)) := extLevelEnd R m n r l f
  have hψ_comm : ψ ∈ Subalgebra.centralizer R
      ((enhTensorRep R m n vOdd r).range :
        Set (Module.End R (TensorPower R r (EnhIdx m n → R)))) :=
    extLevelEnd_mem_centralizer_of_level R m n vOdd hf
  have hproj_comm : ∀ K : Finset (Fin r),
      enhSubspaceIProj R m n r K ∈
        Subalgebra.centralizer R
          ((enhTensorRep R m n vOdd r).range :
            Set (Module.End R (TensorPower R r (EnhIdx m n → R)))) :=
    fun K ↦ weakDDHeckeImage_le_centralizer_enhTensorRep R m n vOdd r
      (enhSubspaceIProj_mem_weakDDHeckeImage R m n vOdd K)
  have hperm_comm : ∀ w : Equiv.Perm (Fin r),
      permOp R (enhIsOdd m n vOdd) w ∈
        Subalgebra.centralizer R
          ((enhTensorRep R m n vOdd r).range :
            Set (Module.End R (TensorPower R r (EnhIdx m n → R)))) :=
    fun w ↦ weakDDHeckeImage_le_centralizer_enhTensorRep R m n vOdd r
      (permOp_mem_weakDDHeckeImage R m n vOdd w)
  have hblock : ∀ I J : {K : Finset (Fin r) // K.card = l},
      let ψIJ := enhSubspaceIProj R m n r J.1 * ψ * enhSubspaceIProj R m n r I.1
      ψIJ.restrict (fun _ hx ↦ centralizer_enhTensorRep_mapsTo_enhSubspaceL R m n vOdd hl
        (mul_mem (mul_mem (hproj_comm J.1) hψ_comm) (hproj_comm I.1)) hx) ∈
        weakDDHeckeLevelImage R m n vOdd hl := by
    intro I J
    dsimp only
    obtain ⟨wI, hwI⟩ := exists_perm_preimage_eq_prefixFinset I.1 I.2
    obtain ⟨wJ, hwJ⟩ := exists_perm_preimage_eq_prefixFinset J.1 J.2
    let ψIJ := enhSubspaceIProj R m n r J.1 * ψ * enhSubspaceIProj R m n r I.1
    have hψIJ_comm : ψIJ ∈ Subalgebra.centralizer R
        ((enhTensorRep R m n vOdd r).range :
          Set (Module.End R (TensorPower R r (EnhIdx m n → R)))) :=
      mul_mem (mul_mem (hproj_comm J.1) hψ_comm) (hproj_comm I.1)
    let θ := permOp R (enhIsOdd m n vOdd) wJ * ψIJ * permOp R (enhIsOdd m n vOdd) wI⁻¹
    have hθ_comm : θ ∈ Subalgebra.centralizer R
        ((enhTensorRep R m n vOdd r).range :
          Set (Module.End R (TensorPower R r (EnhIdx m n → R)))) :=
      mul_mem (mul_mem (hperm_comm wJ) hψIJ_comm) (hperm_comm wI⁻¹)
    have hθ_left : enhSubspaceIProj R m n r (prefixFinset r l) * θ = θ := by
      apply LinearMap.ext; intro x
      rw [mul_apply_eq_comp]
      have hmemJ : ψIJ (permOp R (enhIsOdd m n vOdd) wI⁻¹ x) ∈ enhSubspaceI R m n r J.1 := by
        change enhSubspaceIProj R m n r J.1 (ψ (enhSubspaceIProj R m n r I.1 _)) ∈ _
        exact enhSubspaceIProj_mem R m n r J.1 _
      have hmemP : θ x ∈ enhSubspaceI R m n r (prefixFinset r l) :=
        permOp_mapsTo_enhSubspaceI_prefix R m n vOdd hwJ hmemJ
      exact enhSubspaceIProj_eq_self_of_mem R m n r hmemP
    have hθ_right : θ * enhSubspaceIProj R m n r (prefixFinset r l) = θ := by
      apply (enhTensorBasis R m n r).ext; intro j
      rw [mul_apply_eq_comp, enhSubspaceIProj_enhTensorBasis]
      by_cases hj : enhSupport m n j = prefixFinset r l
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim), map_zero]
        symm
        change permOp R (enhIsOdd m n vOdd) wJ
          (enhSubspaceIProj R m n r J.1 (ψ (enhSubspaceIProj R m n r I.1
            (permOp R (enhIsOdd m n vOdd) wI⁻¹ (enhTensorBasis R m n r j))))) = 0
        have hnotI : enhSupport m n (j ∘ ⇑(wI⁻¹)) ≠ I.1 := by
          intro heq
          apply hj
          have h1 := (enhSupport_comp_perm_eq_prefix_iff m n hwI (j ∘ ⇑(wI⁻¹))).mpr heq
          have hcomp : (j ∘ ⇑(wI⁻¹)) ∘ ⇑wI = j := by
            funext p; simp [Function.comp_apply]
          rwa [hcomp] at h1
        rw [enhTensorBasis_eq_tensorBasis, permOp_apply_basis, ← enhTensorBasis_eq_tensorBasis,
          map_smul, enhSubspaceIProj_enhTensorBasis, ite_eq_right_iff.mpr (fun h ↦ (hnotI h).elim),
          smul_zero, map_zero, map_zero, map_zero]
    have hθ_mem := prefix_supported_restrict_mem_weakDDHeckeLevelImage R m n vOdd hl hr hθ_comm
      hθ_left hθ_right
    have hconj : ψIJ.restrict (fun _ hx ↦ centralizer_enhTensorRep_mapsTo_enhSubspaceL R m n vOdd hl
        hψIJ_comm hx) =
        (permOp R (enhIsOdd m n vOdd) wJ⁻¹).restrict
            (fun _ hx ↦ permOp_mapsTo_enhSubspaceL R m n vOdd wJ⁻¹ hx) *
          θ.restrict (fun _ hx ↦ centralizer_enhTensorRep_mapsTo_enhSubspaceL R m n vOdd hl
            hθ_comm hx) *
          (permOp R (enhIsOdd m n vOdd) wI).restrict
            (fun _ hx ↦ permOp_mapsTo_enhSubspaceL R m n vOdd wI hx) := by
      apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
      have h1 : permOp R (enhIsOdd m n vOdd) wJ⁻¹ * θ * permOp R (enhIsOdd m n vOdd) wI = ψIJ := by
        dsimp only [θ]
        calc permOp R (enhIsOdd m n vOdd) wJ⁻¹ *
              (permOp R (enhIsOdd m n vOdd) wJ * ψIJ * permOp R (enhIsOdd m n vOdd) wI⁻¹) *
              permOp R (enhIsOdd m n vOdd) wI
          _ = (permOp R (enhIsOdd m n vOdd) wJ⁻¹ * permOp R (enhIsOdd m n vOdd) wJ) * ψIJ *
                (permOp R (enhIsOdd m n vOdd) wI⁻¹ * permOp R (enhIsOdd m n vOdd) wI) := by
            simp only [mul_assoc]
          _ = ψIJ := by rw [permOp_inv_mul, permOp_inv_mul, one_mul, mul_one]
      exact (LinearMap.congr_fun h1 x).symm
    rw [hconj]
    exact mul_mem (mul_mem (permOp_restrict_mem_weakDDHeckeLevelImage R m n vOdd hl wJ⁻¹) hθ_mem)
      (permOp_restrict_mem_weakDDHeckeLevelImage R m n vOdd hl wI)
  have hf_eq : f = ∑ I : {K : Finset (Fin r) // K.card = l},
      ∑ J : {K : Finset (Fin r) // K.card = l},
        (enhSubspaceIProj R m n r J.1 * ψ * enhSubspaceIProj R m n r I.1).restrict
          (fun _ hx ↦ centralizer_enhTensorRep_mapsTo_enhSubspaceL R m n vOdd hl
            (mul_mem (mul_mem (hproj_comm J.1) hψ_comm) (hproj_comm I.1)) hx) := by
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    have hsum_proj : ∀ y ∈ enhSubspaceL R m n r l,
        (∑ K : {K : Finset (Fin r) // K.card = l}, enhSubspaceIProj R m n r K.1 y) = y := by
      intro y hy
      have hsub : (∑ K : {K : Finset (Fin r) // K.card = l}, enhSubspaceIProj R m n r K.1 y) =
          (∑ K ∈ Finset.univ.filter (fun K : Finset (Fin r) ↦ K.card = l),
            enhSubspaceIProj R m n r K y) :=
        (Finset.sum_subtype (Finset.univ.filter (fun K : Finset (Fin r) ↦ K.card = l))
          (fun K ↦ by simp) (fun K ↦ enhSubspaceIProj R m n r K y)).symm
      rw [hsub, ← LinearMap.sum_apply, ← enhSubspaceLProj_eq_sum_enhSubspaceIProj,
        enhSubspaceLProj_eq_self_of_mem R m n r l hy]
    have hfx : (f ⟨x, hx⟩ : TensorPower R r (EnhIdx m n → R)) = ψ x :=
      (extLevelEnd_apply_of_mem R m n r l f hx).symm
    rw [hfx]
    simp only [LinearMap.sum_apply, Submodule.coe_sum, LinearMap.coe_restrict_apply,
      mul_apply_eq_comp]
    trans ∑ I : {K : Finset (Fin r) // K.card = l},
        ψ (enhSubspaceIProj R m n r I.1 x)
    · rw [← map_sum, hsum_proj x hx]
    · refine Finset.sum_congr rfl fun I _ ↦ ?_
      have hmemI : enhSubspaceIProj R m n r I.1 x ∈ enhSubspaceL R m n r l :=
        enhSubspaceI_le_enhSubspaceL R m n r I.2 (enhSubspaceIProj_mem R m n r I.1 x)
      exact (hsum_proj (ψ (enhSubspaceIProj R m n r I.1 x))
        (centralizer_enhTensorRep_mapsTo_enhSubspaceL R m n vOdd hl hψ_comm hmemI)).symm
  rw [hf_eq]
  exact Subalgebra.sum_mem _ fun I _ ↦ Subalgebra.sum_mem _ fun J _ ↦ hblock I J

/-- Second centralizer theorem of Levi-type Schur--Sergeev duality: when `r ≤ m + n`, the
centralizer of `S'(m|n, r)` in `End_R(\underline{V}^{\otimes r})` equals `D(m|n, r)`, uniformly
for both parities of the enhanced vector and over any commutative ring `R`. -/
theorem centralizer_enhTensorRep_eq_weakDDHeckeImage (m n : ℕ) (vOdd : Bool) (r : ℕ)
    (hr : r ≤ m + n) :
    Subalgebra.centralizer R
      ((enhTensorRep R m n vOdd r).range :
        Set (Module.End R (TensorPower R r (EnhIdx m n → R)))) =
      weakDDHeckeImage R m n vOdd r := by
  apply le_antisymm _ (weakDDHeckeImage_le_centralizer_enhTensorRep R m n vOdd r)
  intro ψ hψ
  rw [eq_sum_extLevelEnd_restrict_of_mem_centralizer_enhTensorRep R m n vOdd hψ]
  refine Subalgebra.sum_mem _ fun l _ ↦ ?_
  have hl : l.1 ≤ r := Nat.le_of_lt_succ l.2
  have hres_mem : ψ.restrict (fun _ hx ↦ centralizer_enhTensorRep_mapsTo_enhSubspaceL R m n vOdd hl
      hψ hx) ∈
      Subalgebra.centralizer R
        ((enhTensorRepLevel R m n vOdd r l.1).range :
          Set (Module.End R (enhSubspaceL R m n r l.1))) := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨φ, rfl⟩
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    have hcomm : enhTensorRep R m n vOdd r φ * ψ = ψ * enhTensorRep R m n vOdd r φ := by
      have h := hψ; rw [Subalgebra.mem_centralizer_iff] at h
      exact h _ ⟨φ, rfl⟩
    exact LinearMap.congr_fun hcomm x
  rw [centralizer_enhTensorRepLevel_eq_weakDDHeckeLevelImage R m n vOdd hl hr] at hres_mem
  exact extLevelEnd_mem_weakDDHeckeImage R m n vOdd hl hres_mem

/-- Second centralizer `R`-algebra isomorphism of Levi-type Schur--Sergeev duality: when
`r ≤ m + n`, `End_{S'(m|n, r)}(\underline{V}^{\otimes r}) ≃ₐ[R] D(m|n, r)`. -/
noncomputable def centralizerEnhTensorRepEquivWeakDDHeckeImage (m n : ℕ) (vOdd : Bool) (r : ℕ)
    (hr : r ≤ m + n) :
    Subalgebra.centralizer R
      ((enhTensorRep R m n vOdd r).range :
        Set (Module.End R (TensorPower R r (EnhIdx m n → R)))) ≃ₐ[R]
      weakDDHeckeImage R m n vOdd r :=
  Subalgebra.equivOfEq _ _ (centralizer_enhTensorRep_eq_weakDDHeckeImage R m n vOdd r hr)

/-- Underlying endomorphism of `centralizerEnhTensorRepEquivWeakDDHeckeImage`. -/
@[simp] theorem centralizerEnhTensorRepEquivWeakDDHeckeImage_apply (m n : ℕ) (vOdd : Bool) (r : ℕ)
    (hr : r ≤ m + n)
    (ψ : Subalgebra.centralizer R
      ((enhTensorRep R m n vOdd r).range :
        Set (Module.End R (TensorPower R r (EnhIdx m n → R))))) :
    ((centralizerEnhTensorRepEquivWeakDDHeckeImage R m n vOdd r hr ψ :
      weakDDHeckeImage R m n vOdd r) :
      Module.End R (TensorPower R r (EnhIdx m n → R))) = ψ.1 := by rfl

/-- Combined Levi-type Schur--Sergeev duality for the enhanced supergroup
`G̃ = GL(m|n) × G_m` on `\underline{V}^{\otimes r}` (both even and odd enhanced vector parities):
when `2` is invertible in `R` and `r ≤ m + n`, `S'(m|n, r)` and `D(m|n, r)` are mutual
centralizers in `End_R(\underline{V}^{\otimes r})`. -/
theorem leviSchurSergeevDuality [Invertible (2 : R)] (m n : ℕ) (vOdd : Bool) (r : ℕ)
    (hr : r ≤ m + n) :
    Nonempty (EnhancedSchurSuperalgebra R m n r ≃ₐ[R]
      Subalgebra.centralizer R
        (weakDDHeckeImage R m n vOdd r : Set (Module.End R (TensorPower R r (EnhIdx m n → R))))) ∧
    Nonempty (Subalgebra.centralizer R
      ((enhTensorRep R m n vOdd r).range :
        Set (Module.End R (TensorPower R r (EnhIdx m n → R)))) ≃ₐ[R]
      weakDDHeckeImage R m n vOdd r) :=
  ⟨⟨enhancedSchurEquivWeakDDHeckeCentralizer R m n vOdd r⟩,
   ⟨centralizerEnhTensorRepEquivWeakDDHeckeImage R m n vOdd r hr⟩⟩

end SecondCentralizer

section NonVacuity

/-- Intended-domain non-vacuity and parity-distinction witness on `\mathbb{Q}^{1|1}` in degree `2`:
both centralizer isomorphisms of Levi-type Schur--Sergeev duality hold for both parities of the
enhanced vector `v`, the adjacent transposition `s_0` acts on `v ⊗ v` as `+1` when `vOdd = false`
and `-1` when `vOdd = true`, and the odd basis element `\xi_{(0),(1),1}` acts nontrivially. -/
theorem exists_nontrivial_leviSchurSergeevDuality :
    let vv : TensorPower ℚ 2 (EnhIdx 1 1 → ℚ) := enhTensorBasis ℚ 1 1 2 (fun _ ↦ enhVecIdx 1 1)
    (∀ vOdd : Bool,
      Nonempty (EnhancedSchurSuperalgebra ℚ 1 1 2 ≃ₐ[ℚ]
        Subalgebra.centralizer ℚ
          (weakDDHeckeImage ℚ 1 1 vOdd 2 : Set (Module.End ℚ (TensorPower ℚ 2 (EnhIdx 1 1 → ℚ))))) ∧
      Nonempty (Subalgebra.centralizer ℚ
        ((enhTensorRep ℚ 1 1 vOdd 2).range :
          Set (Module.End ℚ (TensorPower ℚ 2 (EnhIdx 1 1 → ℚ)))) ≃ₐ[ℚ]
        weakDDHeckeImage ℚ 1 1 vOdd 2)) ∧
    weakDDHeckeRep ℚ 1 1 false 2 (MulOpposite.op (weakDDHeckeS ℚ 2 ⟨0, by decide⟩)) vv = vv ∧
    weakDDHeckeRep ℚ 1 1 true 2 (MulOpposite.op (weakDDHeckeS ℚ 2 ⟨0, by decide⟩)) vv = -vv ∧
    enhTensorRep ℚ 1 1 true 2 (xiEnh ℚ 1 1 2 1 (by decide) (fun _ ↦ 0) (fun _ ↦ 1)) ≠ 0 := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  refine ⟨fun vOdd ↦ leviSchurSergeevDuality ℚ 1 1 vOdd 2 (by decide), ?_, ?_, ?_⟩
  · rw [weakDDHeckeRep_op_S, enhTensorBasis_eq_tensorBasis]
    have h := permOp_swap_adj_apply_basis ℚ (enhIsOdd 1 1 false) (k := 0) (r := 2) (by decide)
      (fun _ : Fin 2 ↦ enhVecIdx 1 1)
    simpa [adjSwap_def, Function.comp_def, enhTensorBasis_eq_tensorBasis] using h
  · rw [weakDDHeckeRep_op_S, enhTensorBasis_eq_tensorBasis]
    have h := permOp_swap_adj_apply_basis ℚ (enhIsOdd 1 1 true) (k := 0) (r := 2) (by decide)
      (fun _ : Fin 2 ↦ enhVecIdx 1 1)
    simpa [adjSwap_def, Function.comp_def, enhTensorBasis_eq_tensorBasis] using h
  · intro hzero
    have hxi : xiEnh ℚ 1 1 2 1 (by decide) (fun _ ↦ 0) (fun _ ↦ 1) = 0 :=
      enhTensorRep_injective ℚ 1 1 true 2 (by rw [hzero, map_zero])
    have hosf : IsOddSquareFree (stdIsOdd 1 1) (fun _ : Fin 1 ↦ (0 : StdIdx 1 1))
        (fun _ : Fin 1 ↦ (1 : StdIdx 1 1)) := by
      rw [isOddSquareFree_iff]
      intro a b hab _ _
      exact absurd (Subsingleton.elim a b) hab
    have hval := congr_arg
      (fun φ ↦ enhancedSchurDualEquiv ℚ 1 1 2 φ
        (enhCoalgebraChi ℚ 1 1 2 ⟨1, by decide⟩ (fun _ ↦ 0) (fun _ ↦ 1))) hxi
    rw [enhancedSchurDualEquiv_xiEnh_enhCoalgebraChi_self ℚ 1 1 2 1 (by decide) hosf,
      map_zero, LinearMap.zero_apply] at hval
    exact one_ne_zero hval

end NonVacuity

end

end Papers.arxiv_2206_15213
