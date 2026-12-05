module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudra Narayan Padhan, Ibrahem Yakzan Hasan,
   Sushree Sangeeta Pradhan, "On the dimension of non-abelian tensor square of Lie
   superalgebras", arXiv:2209.09514 (v1), https://arxiv.org/abs/2209.09514v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_09514.HeisenbergTensor

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Non-Abelian Tensor Squares of Odd-Center Heisenberg Lie Superalgebras

This module computes the non-abelian tensor squares `H_m ⊗ H_m` (under the canonical mutual
adjoint actions) for all odd-center Heisenberg Lie superalgebras `H_m`, from Section 4 of Padhan,
Hasan, and Pradhan, *On the dimension of non-abelian tensor square of Lie superalgebras*
(`arXiv:2209.09514v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_09514.oddHeisenbergTensorSquareEquivAbelianization`,
  `Papers.arxiv_2209_09514.oddHeisenbergTensorSquareEquivAbelianModel`,
  `Papers.arxiv_2209_09514.hasSuperdim_oddHeisenbergTensorSquare_of_two_le`: when `2 ≤ m`,
  `H_m ⊗ H_m ≃ (H_m / H_m²) ⊗ (H_m / H_m²) ≃ A(2 * m ^ 2 | 2 * m ^ 2)` of total dimension
  `4 * m ^ 2`.
- `Papers.arxiv_2209_09514.oddHeisenbergOneTensorEquiv`,
  `Papers.arxiv_2209_09514.hasSuperdim_oddHeisenbergOneTensorSquare`,
  `Papers.arxiv_2209_09514.oddHeisenbergOneTensorSquare_zmod2`: explicit Lie superalgebra
  isomorphism `H_1 ⊗ H_1 ≃ A(2 | 3)` when `(2 : F) ≠ 0`, together with the sharpness witness
  `H_1 ⊗ H_1 ≃ A(3 | 3)` over `ZMod 2`.

## Source correspondence

- Section 4, Proposition 4.5 (`\label{prop45}`, lines 586–588) of
  `main.tex` (`arXiv:2209.09514v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_09514

/-! ### Internal helpers -/

section InternalHelpers

private lemma oddX_x {R : Type*} [CommRing R] {m : ℕ} (j : Fin m) :
    (oddX R j).x = Pi.single j 1 := rfl
private lemma oddX_y {R : Type*} [CommRing R] {m : ℕ} (j : Fin m) :
    (oddX R j).y = 0 := rfl
private lemma oddX_z {R : Type*} [CommRing R] {m : ℕ} (j : Fin m) :
    (oddX R j).z = 0 := rfl
private lemma oddY_x {R : Type*} [CommRing R] {m : ℕ} (j : Fin m) :
    (oddY R j).x = 0 := rfl
private lemma oddY_y {R : Type*} [CommRing R] {m : ℕ} (j : Fin m) :
    (oddY R j).y = Pi.single j 1 := rfl
private lemma oddY_z {R : Type*} [CommRing R] {m : ℕ} (j : Fin m) :
    (oddY R j).z = 0 := rfl
private lemma oddZ_x {R : Type*} [CommRing R] {m : ℕ} :
    (oddZ R : OddHeisenberg R m).x = 0 := rfl
private lemma oddZ_y {R : Type*} [CommRing R] {m : ℕ} :
    (oddZ R : OddHeisenberg R m).y = 0 := rfl
private lemma oddZ_z {R : Type*} [CommRing R] {m : ℕ} :
    (oddZ R : OddHeisenberg R m).z = 1 := rfl

private lemma one_add_one_zmod2 : (1 : ZMod 2) + 1 = 0 := by decide
private lemma neg_one_zmod2 : (-1 : ZMod 2) = 1 := by decide

private lemma hasSuperdim_of_equiv_local {F L M : Type*} [Field F] [AddCommGroup L] [Module F L]
    [AddCommGroup M] [Module F M] {ℒ : ZMod 2 → Submodule F L} {ℳ : ZMod 2 → Submodule F M}
    [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ] [LieSuperalgebra F ℒ]
    [LieSuperalgebra F ℳ] (e : Equiv ℒ ℳ) {a b : ℕ} (h : HasSuperdim F ℳ a b) :
    HasSuperdim F ℒ a b := by
  rwa [hasSuperdim_def, (e.pieceLinearEquiv 0).finrank_eq, (e.pieceLinearEquiv 1).finrank_eq]

private lemma finrank_of_equiv_abelianModel {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ] {a b : ℕ}
    (e : Equiv ℒ (abelianModelGrading F a b)) : Module.finrank F L = a + b :=
  e.toLinearEquiv.finrank_eq.trans (hasSuperdim_abelianModel F a b).finrank_eq

private lemma exists_ne_fin {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : ∃ j : Fin k, j ≠ i := by
  by_cases hi : i.1 = 0
  · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv : (1 : ℕ) = i.1 := congrArg Fin.val h; omega⟩
  · exact ⟨⟨0, by omega⟩, fun h ↦ hi (congrArg Fin.val h).symm⟩

private lemma tmul_bracket_eq_zero_of_comm {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {i j k : ZMod 2} {a b u : L} (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) (hu : u ∈ ℒ k)
    (hau : LieSuperalgebra.bracket ℒ a u = 0) (hbu : LieSuperalgebra.bracket ℒ b u = 0) :
    tmul (adjointAction ℒ) (adjointAction ℒ) (LieSuperalgebra.bracket ℒ a b) u = 0 ∧
    tmul (adjointAction ℒ) (adjointAction ℒ) u (LieSuperalgebra.bracket ℒ a b) = 0 := by
  constructor
  · rw [tmul_bracket_left_of_mem _ _ u ha hb, adjointAction_apply, adjointAction_apply, hau, hbu,
      map_zero, map_zero, smul_zero, sub_self]
  · rw [tmul_bracket_right_of_mem _ _ hu ha hb, adjointAction_apply, adjointAction_apply, hau, hbu,
      map_zero, LinearMap.zero_apply, LinearMap.zero_apply, smul_zero, smul_zero, sub_self]

end InternalHelpers

/-! ### Odd-Center Heisenberg Lie Superalgebras `H_m` (Proposition 4.5) -/

section OddHeisenbergSection

/-- In `H_m ⊗ H_m`, the pure central tensor `z ⊗ z` vanishes whenever `1 ≤ m`. -/
theorem tmul_oddZ_oddZ {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    tmul (adjointAction (oddHeisenbergGrading R m)) (adjointAction (oddHeisenbergGrading R m))
      (oddZ R) (oddZ R) = 0 := by
  let i0 : Fin m := ⟨0, hm⟩
  have hz : LieSuperalgebra.bracket (oddHeisenbergGrading R m) (oddX R i0) (oddY R i0) = oddZ R :=
    by rw [odd_bracket_x_y, ite_eq_left rfl]
  have h := (tmul_bracket_eq_zero_of_comm (oddHeisenbergGrading R m) (oddX_mem_zero R i0)
    (oddY_mem_one R i0) (oddZ_mem_one R) (odd_bracket_z_right (R := R) _)
    (odd_bracket_z_right (R := R) _)).1
  rwa [hz] at h

private lemma tmul_oddZ_both_of_two_le_gen {R : Type*} [CommRing R] {m : ℕ} (hm : 2 ≤ m)
    (i : Fin m) :
    (tmul (adjointAction (oddHeisenbergGrading R m)) (adjointAction (oddHeisenbergGrading R m))
      (oddZ R) (oddX R i) = 0 ∧
     tmul (adjointAction (oddHeisenbergGrading R m)) (adjointAction (oddHeisenbergGrading R m))
      (oddX R i) (oddZ R) = 0) ∧
    (tmul (adjointAction (oddHeisenbergGrading R m)) (adjointAction (oddHeisenbergGrading R m))
      (oddZ R) (oddY R i) = 0 ∧
     tmul (adjointAction (oddHeisenbergGrading R m)) (adjointAction (oddHeisenbergGrading R m))
      (oddY R i) (oddZ R) = 0) := by
  obtain ⟨i', hi'⟩ := exists_ne_fin hm i
  have hz : LieSuperalgebra.bracket (oddHeisenbergGrading R m) (oddX R i') (oddY R i') = oddZ R :=
    by rw [odd_bracket_x_y, ite_eq_left rfl]
  rw [← hz]
  exact ⟨tmul_bracket_eq_zero_of_comm (oddHeisenbergGrading R m) (oddX_mem_zero R i')
      (oddY_mem_one R i') (oddX_mem_zero R i) (odd_bracket_x_x (R := R) i' i)
      (by rw [odd_bracket_y_x]; simp [hi'.symm]),
    tmul_bracket_eq_zero_of_comm (oddHeisenbergGrading R m) (oddX_mem_zero R i')
      (oddY_mem_one R i') (oddY_mem_one R i) (by rw [odd_bracket_x_y]; simp [hi'])
      (odd_bracket_y_y (R := R) i' i)⟩

/-- When `2 ≤ m`, `z ⊗ u = 0` and `u ⊗ z = 0` in `H_m ⊗ H_m` for every `u : OddHeisenberg R m`. -/
theorem tmul_oddZ_both_of_two_le {R : Type*} [CommRing R] {m : ℕ} (hm : 2 ≤ m)
    (u : OddHeisenberg R m) :
    tmul (adjointAction (oddHeisenbergGrading R m)) (adjointAction (oddHeisenbergGrading R m))
      (oddZ R) u = 0 ∧
    tmul (adjointAction (oddHeisenbergGrading R m)) (adjointAction (oddHeisenbergGrading R m))
      u (oddZ R) = 0 := by
  have hzz := tmul_oddZ_oddZ (R := R) (by omega : 1 ≤ m)
  rw [odd_decomp R u]
  exact ⟨by simp only [map_add, map_sum, map_smul, hzz,
      fun i ↦ ((tmul_oddZ_both_of_two_le_gen (R := R) hm i).1).1,
      fun i ↦ ((tmul_oddZ_both_of_two_le_gen (R := R) hm i).2).1,
      smul_zero, Finset.sum_const_zero, add_zero],
    by simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, hzz,
      fun i ↦ ((tmul_oddZ_both_of_two_le_gen (R := R) hm i).1).2,
      fun i ↦ ((tmul_oddZ_both_of_two_le_gen (R := R) hm i).2).2,
      smul_zero, Finset.sum_const_zero, add_zero]⟩

/-- For `2 ≤ m`, `H_m ⊗ H_m ≃ (H_m / H_m²) ⊗ (H_m / H_m²)` over any field `F`. -/
noncomputable def oddHeisenbergTensorSquareEquivAbelianization (F : Type*) [Field F] {m : ℕ}
    (hm : 2 ≤ m) :
    Equiv (nonabelianTensorGrading (adjointAction (oddHeisenbergGrading F m))
        (adjointAction (oddHeisenbergGrading F m)))
      (nonabelianTensorGrading (adjointAction (abelianizationGrading (oddHeisenbergGrading F m)))
        (adjointAction (abelianizationGrading (oddHeisenbergGrading F m)))) :=
  tensorSquareEquivAbelianizationOfKillDerived (oddHeisenbergGrading F m)
    (fun w hw v ↦ by
      rw [derivedSubmodule_oddHeisenberg (by omega : 1 ≤ m), Submodule.mem_span_singleton] at hw
      rcases hw with ⟨r, rfl⟩
      rw [map_smul, LinearMap.smul_apply, (tmul_oddZ_both_of_two_le hm v).1, smul_zero])
    (fun u w hw ↦ by
      rw [derivedSubmodule_oddHeisenberg (by omega : 1 ≤ m), Submodule.mem_span_singleton] at hw
      rcases hw with ⟨r, rfl⟩
      rw [map_smul, (tmul_oddZ_both_of_two_le hm u).2, smul_zero])

@[simp, grind =]
theorem oddHeisenbergTensorSquareEquivAbelianization_tmul (F : Type*) [Field F] {m : ℕ}
    (hm : 2 ≤ m) (u v : OddHeisenberg F m) :
    oddHeisenbergTensorSquareEquivAbelianization F hm
      (tmul (adjointAction (oddHeisenbergGrading F m))
        (adjointAction (oddHeisenbergGrading F m)) u v) =
    tmul (adjointAction (abelianizationGrading (oddHeisenbergGrading F m)))
      (adjointAction (abelianizationGrading (oddHeisenbergGrading F m)))
      (mkAbelianization (oddHeisenbergGrading F m) u)
      (mkAbelianization (oddHeisenbergGrading F m) v) :=
  tensorSquareEquivAbelianizationOfKillDerived_tmul _ _ _ u v

/-- Explicit Lie superalgebra isomorphism `H_m ⊗ H_m ≃ A(2 * m ^ 2 | 2 * m ^ 2)` whenever `2 ≤ m`.
-/
noncomputable def oddHeisenbergTensorSquareEquivAbelianModel (F : Type*) [Field F] {m : ℕ}
    (hm : 2 ≤ m) :
    Equiv (nonabelianTensorGrading (adjointAction (oddHeisenbergGrading F m))
      (adjointAction (oddHeisenbergGrading F m)))
      (abelianModelGrading F (2 * m ^ 2) (2 * m ^ 2)) :=
  let eAb := abelianizationOddEquiv F (by omega : 1 ≤ m)
  have hact : ∀ q₁ q₂,
      eAb (adjointAction (abelianizationGrading (oddHeisenbergGrading F m)) q₁ q₂) =
        adjointAction (abelianModelGrading F m m) (eAb q₁) (eAb q₂) := eAb.map_bracket
  ((oddHeisenbergTensorSquareEquivAbelianization F hm).trans
    (nonabelianTensorEquiv eAb eAb hact hact)).trans
    (abelianModelTensorSquareEquivOfEq F (by ring) (by ring))

/-- When `2 ≤ m`, `H_m ⊗ H_m` is abelian. -/
theorem isAbelian_oddHeisenbergTensorSquare_of_two_le (F : Type*) [Field F] {m : ℕ} (hm : 2 ≤ m) :
    IsAbelian (nonabelianTensorGrading (adjointAction (oddHeisenbergGrading F m))
      (adjointAction (oddHeisenbergGrading F m))) :=
  (oddHeisenbergTensorSquareEquivAbelianModel F hm).isAbelian_iff.mpr
    (isAbelian_abelianModel F (2 * m ^ 2) (2 * m ^ 2))

/-- When `2 ≤ m`, `H_m ⊗ H_m` has superdimension `(2 * m ^ 2 | 2 * m ^ 2)`. -/
theorem hasSuperdim_oddHeisenbergTensorSquare_of_two_le (F : Type*) [Field F] {m : ℕ}
    (hm : 2 ≤ m) :
    HasSuperdim F (nonabelianTensorGrading (adjointAction (oddHeisenbergGrading F m))
      (adjointAction (oddHeisenbergGrading F m))) (2 * m ^ 2) (2 * m ^ 2) :=
  hasSuperdim_of_equiv_local (oddHeisenbergTensorSquareEquivAbelianModel F hm)
    (hasSuperdim_abelianModel F (2 * m ^ 2) (2 * m ^ 2))

/-- When `2 ≤ m`, `dim (H_m ⊗ H_m) = 4 * m ^ 2`. -/
theorem finrank_oddHeisenbergTensorSquare_of_two_le (F : Type*) [Field F] {m : ℕ} (hm : 2 ≤ m) :
    Module.finrank F (NonabelianTensor (adjointAction (oddHeisenbergGrading F m))
      (adjointAction (oddHeisenbergGrading F m))) = 4 * m ^ 2 := by
  rw [finrank_of_equiv_abelianModel (oddHeisenbergTensorSquareEquivAbelianModel F hm)]; ring

private lemma oddOne_tmul_rels (R : Type*) [CommRing R] :
    let ad := adjointAction (oddHeisenbergGrading R 1)
    tmul ad ad (oddZ R) (oddX R 0) = -tmul ad ad (oddX R 0) (oddZ R) ∧
    tmul ad ad (oddZ R) (oddY R 0) = -tmul ad ad (oddY R 0) (oddZ R) ∧
    (2 : R) • tmul ad ad (oddY R 0) (oddZ R) = 0 := by
  set ad := adjointAction (oddHeisenbergGrading R 1)
  have hz : LieSuperalgebra.bracket (oddHeisenbergGrading R 1) (oddX R (0 : Fin 1))
      (oddY R (0 : Fin 1)) = oddZ R := by rw [odd_bracket_x_y, ite_eq_left rfl]
  refine ⟨?_, ?_, ?_⟩
  · have h := tmul_bracket_left_of_mem ad ad (oddX R 0) (oddX_mem_zero R (0 : Fin 1))
      (oddY_mem_one R (0 : Fin 1))
    rw [hz] at h; rw [h]
    simp only [ad, adjointAction_apply, odd_bracket_y_x, odd_bracket_x_x, ↓reduceIte,
      map_neg, map_zero, smul_zero, sub_zero]
  · have h := tmul_bracket_left_of_mem ad ad (oddY R 0) (oddX_mem_zero R (0 : Fin 1))
      (oddY_mem_one R (0 : Fin 1))
    rw [hz] at h; rw [h]
    simp only [ad, adjointAction_apply, odd_bracket_y_y, odd_bracket_x_y, ↓reduceIte,
      Superalgebra.koszulSign_zero_left, one_smul, map_zero, zero_sub]
  · have h := tmul_bracket_left_of_mem ad ad (oddX R 0) (oddY_mem_one R (0 : Fin 1))
      (oddY_mem_one R (0 : Fin 1))
    rw [odd_bracket_y_y, map_zero, LinearMap.zero_apply, adjointAction_apply, odd_bracket_y_x,
      ite_eq_left rfl, Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul, map_neg,
      sub_neg_eq_add, ← neg_add] at h
    rw [two_smul]; exact neg_eq_zero.mp h.symm

private noncomputable def oddOnePairing (F : Type*) [Field F] :
    OddHeisenberg F 1 →ₗ[F] OddHeisenberg F 1 →ₗ[F] AbelianModel F 2 3 :=
  LinearMap.mk₂ F
    (fun u v ↦ (![u.x 0 * v.x 0, u.y 0 * v.y 0],
                ![u.x 0 * v.y 0, u.y 0 * v.x 0, u.x 0 * v.z - u.z * v.x 0]))
    (fun _ _ _ ↦ by ext k <;> (fin_cases k <;> simp <;> ring))
    (fun _ _ _ ↦ by ext k <;> (fin_cases k <;> simp <;> ring))
    (fun _ _ _ ↦ by ext k <;> (fin_cases k <;> simp <;> ring))
    (fun _ _ _ ↦ by ext k <;> (fin_cases k <;> simp <;> ring))

private lemma isLieSuperpairing_oddOne (F : Type*) [Field F] :
    IsLieSuperpairing (adjointAction (oddHeisenbergGrading F 1))
      (adjointAction (oddHeisenbergGrading F 1))
      (abelianModelGrading F 2 3) (oddOnePairing F) := by
  let ℒ := oddHeisenbergGrading F 1
  have hmem : ∀ k (w : OddHeisenberg F 1),
      w ∈ ℒ k → (k = 0 ∧ w.y = 0 ∧ w.z = 0) ∨ (k = 1 ∧ w.x = 0) := fun k w hw ↦ by
    rcases Superalgebra.eq_zero_or_eq_one k with rfl | rfl
    · exact Or.inl ⟨rfl, mem_oddHeisenbergGrading_zero.mp hw⟩
    · exact Or.inr ⟨rfl, mem_oddHeisenbergGrading_one.mp hw⟩
  refine ⟨?_, ?_, ?_, fun _ _ _ _ _ _ _ _ ↦ by
    rw [abelianModel_bracket_apply, smul_zero, neg_zero]
    exact Prod.ext
      (funext fun k ↦ by
        fin_cases k <;> simp [oddOnePairing, adjointAction_apply, odd_bracket_apply])
      (funext fun k ↦ by
        fin_cases k <;> simp [oddOnePairing, adjointAction_apply, odd_bracket_apply])⟩
  · intro i j u v hu hv
    rcases hmem i u hu with ⟨rfl, hu0, huz⟩ | ⟨rfl, hu1⟩ <;>
      rcases hmem j v hv with ⟨rfl, hv0, hvz⟩ | ⟨rfl, hv1⟩
    · rw [zero_add]; exact (Superalgebra.mem_prodGrading_zero_iff F _ _).mpr
        (funext fun k ↦ by fin_cases k <;> simp [oddOnePairing, hu0, huz, hv0, hvz])
    · rw [zero_add]; exact (Superalgebra.mem_prodGrading_one_iff F _ _).mpr
        (funext fun k ↦ by fin_cases k <;> simp [oddOnePairing, hu0, hv1])
    · rw [add_zero]; exact (Superalgebra.mem_prodGrading_one_iff F _ _).mpr
        (funext fun k ↦ by fin_cases k <;> simp [oddOnePairing, hu1, hv0])
    · rw [one_add_one_zmod2]; exact (Superalgebra.mem_prodGrading_zero_iff F _ _).mpr
        (funext fun k ↦ by fin_cases k <;> simp [oddOnePairing, hu1, hv1])
  · intro i i' u u' v hu hu'; rw [Units.smul_def]
    rcases hmem i u hu with ⟨rfl, hu0, huz⟩ | ⟨rfl, hu1⟩ <;>
      rcases hmem i' u' hu' with ⟨rfl, hu'0, hu'z⟩ | ⟨rfl, hu'1⟩ <;>
      exact Prod.ext
        (funext fun k ↦ by
          fin_cases k <;> simp [oddOnePairing, adjointAction_apply, odd_bracket_apply, *])
        (funext fun k ↦ by
          fin_cases k <;>
            simp [oddOnePairing, adjointAction_apply, odd_bracket_apply, *, mul_comm,
              mul_left_comm])
  · intro i j j' u v v' hu hv hv'; rw [Units.smul_def, Units.smul_def]
    rcases hmem i u hu with ⟨rfl, hu0, huz⟩ | ⟨rfl, hu1⟩
    · rw [zero_add]
      rcases hmem j v hv with ⟨rfl, hv0, hvz⟩ | ⟨rfl, hv1⟩ <;>
        rcases hmem j' v' hv' with ⟨rfl, hv'0, hv'z⟩ | ⟨rfl, hv'1⟩ <;>
        exact Prod.ext
          (funext fun k ↦ by
            fin_cases k <;> simp [oddOnePairing, adjointAction_apply, odd_bracket_apply, *])
          (funext fun k ↦ by
            fin_cases k <;>
              simp [oddOnePairing, adjointAction_apply, odd_bracket_apply, *, mul_comm,
                mul_left_comm])
    · rcases hmem j v hv with ⟨rfl, hv0, hvz⟩ | ⟨rfl, hv1⟩
      · rw [add_zero]; rcases hmem j' v' hv' with ⟨rfl, hv'0, hv'z⟩ | ⟨rfl, hv'1⟩ <;>
          exact Prod.ext
            (funext fun k ↦ by
              fin_cases k <;> simp [oddOnePairing, adjointAction_apply, odd_bracket_apply, *])
            (funext fun k ↦ by
              fin_cases k <;>
                simp [oddOnePairing, adjointAction_apply, odd_bracket_apply, *, mul_comm,
                  mul_left_comm])
      · rw [one_add_one_zmod2]; rcases hmem j' v' hv' with ⟨rfl, hv'0, hv'z⟩ | ⟨rfl, hv'1⟩ <;>
          exact Prod.ext
            (funext fun k ↦ by
              fin_cases k <;> simp [oddOnePairing, adjointAction_apply, odd_bracket_apply, *])
            (funext fun k ↦ by
              fin_cases k <;>
                simp [oddOnePairing, adjointAction_apply, odd_bracket_apply, *, mul_comm])

/-- Explicit Lie superalgebra isomorphism `H_1 ⊗ H_1 ≃ A(2 | 3)` over any field `F` of
characteristic different from `2`. -/
noncomputable def oddHeisenbergOneTensorEquiv {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    Equiv (nonabelianTensorGrading (adjointAction (oddHeisenbergGrading F 1))
      (adjointAction (oddHeisenbergGrading F 1))) (abelianModelGrading F 2 3) :=
  let ℒ := oddHeisenbergGrading F 1
  let ad := adjointAction ℒ
  let fwd := nonabelianTensorLift (isLieSuperpairing_oddOne F)
  let X : OddHeisenberg F 1 := oddX F 0
  let Y : OddHeisenberg F 1 := oddY F 0
  let Z : OddHeisenberg F 1 := oddZ F
  let bwd : AbelianModel F 2 3 →ₗ[F] NonabelianTensor ad ad :=
    { toFun := fun w ↦ w.1 0 • tmul ad ad X X + w.1 1 • tmul ad ad Y Y +
        w.2 0 • tmul ad ad X Y + w.2 1 • tmul ad ad Y X + w.2 2 • tmul ad ad X Z
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul]; abel
      map_smul' := fun _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
  ⟨LinearEquiv.ofLinearMap fwd.toLinearMap bwd
    (LinearMap.ext fun w ↦ by
      change fwd (bwd w) = w
      dsimp only [fwd, bwd, ad, ℒ, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [map_add, map_smul, nonabelianTensorLift_tmul]
      exact Prod.ext
        (funext fun k ↦ by
          fin_cases k <;> simp [oddOnePairing, X, Y, Z, oddX_x, oddX_y, oddX_z,
            oddY_x, oddY_y, oddY_z, oddZ_x, oddZ_y, oddZ_z])
        (funext fun k ↦ by
          fin_cases k <;> simp [oddOnePairing, X, Y, Z, oddX_x, oddX_y, oddX_z,
            oddY_x, oddY_y, oddY_z, oddZ_x, oddZ_y, oddZ_z]))
    (nonabelianTensor_linearMap_ext fun u v ↦ by
      have hdecomp : ∀ a : OddHeisenberg F 1, a = a.x 0 • X + a.y 0 • Y + a.z • Z :=
        fun a ↦ by simpa [X, Y, Z, Fin.sum_univ_one] using odd_decomp F a
      have hrels := oddOne_tmul_rels F
      have hyz0 : tmul ad ad Y Z = 0 := by
        simpa [ad, ℒ, Y, Z, smul_smul, inv_mul_cancel₀ h2] using
          congrArg ((2 : F)⁻¹ • ·) hrels.2.2
      have hzy0 : tmul ad ad Z Y = 0 := by rw [hrels.2.1, hyz0, neg_zero]
      change bwd (fwd (tmul ad ad u v)) = tmul ad ad u v; dsimp only [fwd]
      rw [nonabelianTensorLift_tmul]
      change (u.x 0 * v.x 0) • tmul ad ad X X + (u.y 0 * v.y 0) • tmul ad ad Y Y +
        (u.x 0 * v.y 0) • tmul ad ad X Y + (u.y 0 * v.x 0) • tmul ad ad Y X +
        (u.x 0 * v.z - u.z * v.x 0) • tmul ad ad X Z = tmul ad ad u v
      conv_rhs => rw [hdecomp u, hdecomp v]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_add,
        smul_smul, tmul_oddZ_oddZ (R := F) (by omega : 1 ≤ 1), hrels.1, hyz0, hzy0,
        smul_neg, smul_zero, add_zero, sub_smul, X, Y, Z, ad, ℒ,
        mul_comm (v.x 0), mul_comm (v.y 0), mul_comm v.z]; abel),
   fwd.isHomogeneous_zero, fwd.map_bracket⟩

@[simp, grind =]
theorem oddHeisenbergOneTensorEquiv_tmul {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (u v : OddHeisenberg F 1) :
    oddHeisenbergOneTensorEquiv h2
      (tmul (adjointAction (oddHeisenbergGrading F 1))
        (adjointAction (oddHeisenbergGrading F 1)) u v) =
    (![u.x 0 * v.x 0, u.y 0 * v.y 0],
     ![u.x 0 * v.y 0, u.y 0 * v.x 0, u.x 0 * v.z - u.z * v.x 0]) := by
  dsimp only [oddHeisenbergOneTensorEquiv]
  exact nonabelianTensorLift_tmul (isLieSuperpairing_oddOne F) u v

/-- When `(2 : F) ≠ 0`, `H_1 ⊗ H_1` is abelian. -/
theorem isAbelian_oddHeisenbergOneTensorSquare {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    IsAbelian (nonabelianTensorGrading (adjointAction (oddHeisenbergGrading F 1))
      (adjointAction (oddHeisenbergGrading F 1))) :=
  (oddHeisenbergOneTensorEquiv h2).isAbelian_iff.mpr (isAbelian_abelianModel F 2 3)

/-- When `(2 : F) ≠ 0`, `H_1 ⊗ H_1` has superdimension `(2 | 3)`. -/
theorem hasSuperdim_oddHeisenbergOneTensorSquare {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    HasSuperdim F (nonabelianTensorGrading (adjointAction (oddHeisenbergGrading F 1))
      (adjointAction (oddHeisenbergGrading F 1))) 2 3 :=
  hasSuperdim_of_equiv_local (oddHeisenbergOneTensorEquiv h2) (hasSuperdim_abelianModel F 2 3)

/-- When `(2 : F) ≠ 0`, `dim (H_1 ⊗ H_1) = 5`. -/
theorem finrank_oddHeisenbergOneTensorSquare {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    Module.finrank F (NonabelianTensor (adjointAction (oddHeisenbergGrading F 1))
      (adjointAction (oddHeisenbergGrading F 1))) = 5 :=
  finrank_of_equiv_abelianModel (oddHeisenbergOneTensorEquiv h2)

/-- Characteristic-`2` sharpness witness: over `ZMod 2`, `H_1 ⊗ H_1 ≃ A(3 | 3)` (rather than
`A(2 | 3)`), because `y ⊗ z = z ⊗ y` is not killed by `2` in characteristic `2`. -/
noncomputable def oddHeisenbergOneTensorEquivZMod2 :
    Equiv (nonabelianTensorGrading (adjointAction (oddHeisenbergGrading (ZMod 2) 1))
      (adjointAction (oddHeisenbergGrading (ZMod 2) 1))) (abelianModelGrading (ZMod 2) 3 3) :=
  let ℒ := oddHeisenbergGrading (ZMod 2) 1
  let ad := adjointAction ℒ
  let f : OddHeisenberg (ZMod 2) 1 →ₗ[ZMod 2] OddHeisenberg (ZMod 2) 1 →ₗ[ZMod 2]
      AbelianModel (ZMod 2) 3 3 :=
    LinearMap.mk₂ (ZMod 2)
      (fun u v ↦ (![u.x 0 * v.x 0, u.y 0 * v.y 0, u.y 0 * v.z + u.z * v.y 0],
                  ![u.x 0 * v.y 0, u.y 0 * v.x 0, u.x 0 * v.z + u.z * v.x 0]))
      (fun _ _ _ ↦ by ext k <;> (fin_cases k <;> simp <;> ring))
      (fun _ _ _ ↦ by ext k <;> (fin_cases k <;> simp <;> ring))
      (fun _ _ _ ↦ by ext k <;> (fin_cases k <;> simp <;> ring))
      (fun _ _ _ ↦ by ext k <;> (fin_cases k <;> simp <;> ring))
  have hf : IsLieSuperpairing ad ad (abelianModelGrading (ZMod 2) 3 3) f := by
    have hneg : ∀ w : AbelianModel (ZMod 2) 3 3, -w = w := fun w ↦ by
      rw [← neg_one_smul (ZMod 2) w, neg_one_zmod2, one_smul]
    have hks : ∀ (p q : ZMod 2) (w : AbelianModel (ZMod 2) 3 3),
        Superalgebra.koszulSign p q • w = w := fun p q w ↦ by
      rcases Int.units_eq_one_or (Superalgebra.koszulSign p q) with h | h <;> rw [h]
      · exact one_smul _ w
      · rw [Units.neg_smul, one_smul, hneg]
    have h2z : (2 : ZMod 2) = 0 := rfl
    refine ⟨?_, ?_, ?_, fun _ _ _ _ _ _ _ _ ↦ by
      rw [abelianModel_bracket_apply, smul_zero, neg_zero]
      exact Prod.ext (funext fun k ↦ by fin_cases k <;> simp [f, ad, ℒ, odd_bracket_apply])
        (funext fun k ↦ by fin_cases k <;> simp [f, ad, ℒ, odd_bracket_apply])⟩
    · intro i j u v hu hv
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
        rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
      · obtain ⟨hu0, huz⟩ := mem_oddHeisenbergGrading_zero.mp hu
        obtain ⟨hv0, hvz⟩ := mem_oddHeisenbergGrading_zero.mp hv
        rw [zero_add]; exact (Superalgebra.mem_prodGrading_zero_iff (ZMod 2) _ _).mpr
          (funext fun k ↦ by fin_cases k <;> simp [f, hu0, huz, hv0, hvz])
      · obtain ⟨hu0, huz⟩ := mem_oddHeisenbergGrading_zero.mp hu
        rw [zero_add]; exact (Superalgebra.mem_prodGrading_one_iff (ZMod 2) _ _).mpr
          (funext fun k ↦ by fin_cases k <;> simp [f, hu0, huz, mem_oddHeisenbergGrading_one.mp hv])
      · obtain ⟨hv0, hvz⟩ := mem_oddHeisenbergGrading_zero.mp hv
        rw [add_zero]; exact (Superalgebra.mem_prodGrading_one_iff (ZMod 2) _ _).mpr
          (funext fun k ↦ by fin_cases k <;> simp [f, mem_oddHeisenbergGrading_one.mp hu, hv0, hvz])
      · rw [one_add_one_zmod2]; exact (Superalgebra.mem_prodGrading_zero_iff (ZMod 2) _ _).mpr
          (funext fun k ↦ by fin_cases k <;> simp [f, mem_oddHeisenbergGrading_one.mp hu,
            mem_oddHeisenbergGrading_one.mp hv])
    · intro i i' u u' v _ _; rw [hks, sub_eq_add_neg, hneg]
      refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
      · fin_cases k
        · simp [f, ad, ℒ, odd_bracket_apply]
        · simp [f, ad, ℒ, odd_bracket_apply]
        · suffices (u.x 0 * u'.y 0 - u'.x 0 * u.y 0) * v.y 0 =
              u.y 0 * (u'.x 0 * v.y 0 - v.x 0 * u'.y 0) +
                u'.y 0 * (u.x 0 * v.y 0 - v.x 0 * u.y 0) by
            simpa [f, ad, ℒ, odd_bracket_apply] using this
          calc _ = u.y 0 * (u'.x 0 * v.y 0 - v.x 0 * u'.y 0) +
              u'.y 0 * (u.x 0 * v.y 0 - v.x 0 * u.y 0) +
              (2 : ZMod 2) * (v.x 0 * u.y 0 * u'.y 0 - u'.x 0 * u.y 0 * v.y 0) := by ring
            _ = _ := by rw [h2z, zero_mul, add_zero]
      · fin_cases k
        · simp [f, ad, ℒ, odd_bracket_apply]
        · simp [f, ad, ℒ, odd_bracket_apply]
        · suffices (u.x 0 * u'.y 0 - u'.x 0 * u.y 0) * v.x 0 =
              u.x 0 * (u'.x 0 * v.y 0 - v.x 0 * u'.y 0) +
                u'.x 0 * (u.x 0 * v.y 0 - v.x 0 * u.y 0) by
            simpa [f, ad, ℒ, odd_bracket_apply] using this
          calc _ = u.x 0 * (u'.x 0 * v.y 0 - v.x 0 * u'.y 0) +
              u'.x 0 * (u.x 0 * v.y 0 - v.x 0 * u.y 0) -
              (2 : ZMod 2) * (u.x 0 * u'.x 0 * v.y 0 - u.x 0 * v.x 0 * u'.y 0) := by ring
            _ = _ := by rw [h2z, zero_mul, sub_zero]
    · intro i j j' u v v' _ _ _; rw [hks, hks, sub_eq_add_neg, hneg]
      refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
      · fin_cases k
        · simp [f, ad, ℒ, odd_bracket_apply]
        · simp [f, ad, ℒ, odd_bracket_apply]
        · suffices u.y 0 * (v.x 0 * v'.y 0 - v'.x 0 * v.y 0) =
              (v'.x 0 * u.y 0 - u.x 0 * v'.y 0) * v.y 0 +
                (v.x 0 * u.y 0 - u.x 0 * v.y 0) * v'.y 0 by
            simpa [f, ad, ℒ, odd_bracket_apply] using this
          calc _ = (v'.x 0 * u.y 0 - u.x 0 * v'.y 0) * v.y 0 +
              (v.x 0 * u.y 0 - u.x 0 * v.y 0) * v'.y 0 +
              (2 : ZMod 2) * (u.x 0 * v.y 0 * v'.y 0 - v'.x 0 * u.y 0 * v.y 0) := by ring
            _ = _ := by rw [h2z, zero_mul, add_zero]
      · fin_cases k
        · simp [f, ad, ℒ, odd_bracket_apply]
        · simp [f, ad, ℒ, odd_bracket_apply]
        · suffices u.x 0 * (v.x 0 * v'.y 0 - v'.x 0 * v.y 0) =
              (v'.x 0 * u.y 0 - u.x 0 * v'.y 0) * v.x 0 +
                (v.x 0 * u.y 0 - u.x 0 * v.y 0) * v'.x 0 by
            simpa [f, ad, ℒ, odd_bracket_apply] using this
          calc _ = (v'.x 0 * u.y 0 - u.x 0 * v'.y 0) * v.x 0 +
              (v.x 0 * u.y 0 - u.x 0 * v.y 0) * v'.x 0 +
              (2 : ZMod 2) * (u.x 0 * v.x 0 * v'.y 0 - v'.x 0 * u.y 0 * v.x 0) := by ring
            _ = _ := by rw [h2z, zero_mul, add_zero]
  let fwd := nonabelianTensorLift hf
  let X : OddHeisenberg (ZMod 2) 1 := oddX (ZMod 2) 0
  let Y : OddHeisenberg (ZMod 2) 1 := oddY (ZMod 2) 0
  let Z : OddHeisenberg (ZMod 2) 1 := oddZ (ZMod 2)
  let bwd : AbelianModel (ZMod 2) 3 3 →ₗ[ZMod 2] NonabelianTensor ad ad :=
    { toFun := fun w ↦ w.1 0 • tmul ad ad X X + w.1 1 • tmul ad ad Y Y + w.1 2 • tmul ad ad Y Z +
        w.2 0 • tmul ad ad X Y + w.2 1 • tmul ad ad Y X + w.2 2 • tmul ad ad X Z
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul]; abel
      map_smul' := fun _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
  ⟨LinearEquiv.ofLinearMap fwd.toLinearMap bwd
    (LinearMap.ext fun w ↦ by
      change fwd (bwd w) = w; dsimp only [fwd, bwd, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [map_add, map_smul, nonabelianTensorLift_tmul]
      exact Prod.ext
        (funext fun k ↦ by
          fin_cases k <;> simp [f, X, Y, Z, oddX_x, oddX_y, oddX_z,
            oddY_x, oddY_y, oddY_z, oddZ_x, oddZ_y, oddZ_z])
        (funext fun k ↦ by
          fin_cases k <;> simp [f, X, Y, Z, oddX_x, oddX_y, oddX_z,
            oddY_x, oddY_y, oddY_z, oddZ_x, oddZ_y, oddZ_z]))
    (nonabelianTensor_linearMap_ext fun u v ↦ by
      have hnegT : ∀ w : NonabelianTensor ad ad, -w = w := fun w ↦ by
        rw [← neg_one_smul (ZMod 2) w, neg_one_zmod2, one_smul]
      have hdecomp : ∀ a : OddHeisenberg (ZMod 2) 1, a = a.x 0 • X + a.y 0 • Y + a.z • Z :=
        fun a ↦ by simpa [X, Y, Z, Fin.sum_univ_one] using odd_decomp (ZMod 2) a
      have hrels := oddOne_tmul_rels (ZMod 2)
      change bwd (fwd (tmul ad ad u v)) = tmul ad ad u v; dsimp only [fwd]
      rw [nonabelianTensorLift_tmul]
      change (u.x 0 * v.x 0) • tmul ad ad X X + (u.y 0 * v.y 0) • tmul ad ad Y Y +
        (u.y 0 * v.z + u.z * v.y 0) • tmul ad ad Y Z + (u.x 0 * v.y 0) • tmul ad ad X Y +
        (u.y 0 * v.x 0) • tmul ad ad Y X + (u.x 0 * v.z + u.z * v.x 0) • tmul ad ad X Z = _
      conv_rhs => rw [hdecomp u, hdecomp v]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_add,
        smul_smul, tmul_oddZ_oddZ (R := ZMod 2) (by omega : 1 ≤ 1), hrels.1, hrels.2.1, hnegT,
        smul_zero, add_zero, add_smul, X, Y, Z, ad, ℒ,
        mul_comm (v.x 0), mul_comm (v.y 0), mul_comm v.z]
      abel),
   fwd.isHomogeneous_zero, fwd.map_bracket⟩

/-- Sharpness of `(2 : F) ≠ 0` in `oddHeisenbergOneTensorEquiv`: over `ZMod 2`, `H_1 ⊗ H_1` has
total dimension `6` and is not isomorphic to `A(2 | 3)`. -/
theorem oddHeisenbergOneTensorSquare_zmod2 :
    Module.finrank (ZMod 2) (NonabelianTensor (adjointAction (oddHeisenbergGrading (ZMod 2) 1))
      (adjointAction (oddHeisenbergGrading (ZMod 2) 1))) = 6 ∧
    ¬ Nonempty (Equiv (nonabelianTensorGrading (adjointAction (oddHeisenbergGrading (ZMod 2) 1))
      (adjointAction (oddHeisenbergGrading (ZMod 2) 1))) (abelianModelGrading (ZMod 2) 2 3)) := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hfin := finrank_of_equiv_abelianModel oddHeisenbergOneTensorEquivZMod2
  exact ⟨hfin, fun ⟨e⟩ ↦ by have h5 := finrank_of_equiv_abelianModel e; omega⟩

end OddHeisenbergSection

end Papers.arxiv_2209_09514
