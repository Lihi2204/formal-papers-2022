module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Dale, Alicia Herrero, Juan Antonio
   Morales-Lladosa, "Essential Fierz identities for a fermionic field", arXiv:2206.00639 (v1),
   https://arxiv.org/abs/2206.00639, DOI: https://doi.org/10.1088/1402-4896/ace1b3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00639.MinkowskiSpace
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.LinearAlgebra.ExteriorAlgebra.HodgeStar.Algebra
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Observer Frames, 3+1 Decomposition, Invariants, and Characteristic Polynomial

This module builds proper Lorentz transformations mapping the standard inertial observer
`minkowskiBasis 0` to any unit timelike observer `u` (`observerLorentz`), establishes Lorentz
equivariance of the exterior-power metric, Hodge star, interior product, electric/magnetic parts,
and observer cross product, expresses the invariants `A`, `B`, traces, and characteristic
polynomial of a 2-form `S` in 3+1 form, and proves the 3+1 interior-product and BAC-CAB
observer cross-product identities using standard Lean axioms.

## Main declarations

- `linearIndependent_frame_of_det_ne_zero`, `observerLorentz`, `observerBasis`,
  `observerLorentz_basis_zero`, `minkowskiBilin_observerLorentz`, `det_observerLorentz`.
- `observerLorentz_exteriorPower_bilin`, `observerLorentz_hodgeStarTwo`,
  `interiorProd_map_observerLorentz`, `electricPart_map_observerLorentz`,
  `magneticPart_map_observerLorentz`, `observerCross_map_observerLorentz`.
- `hodgeStarTwo_basis_zero_one`, `hodgeStarTwo_basis_zero_two`, `hodgeStarTwo_basis_zero_three`,
  `twoForm_eq_basis_zero_sum`, `hodgeStarTwo_eq_basis_zero_sum`.
- `invariantA_eq_electric_sub_magnetic`, `invariantB_eq_two_dot_electric_magnetic`,
  `trSq_eq_trace_twoFormOp_sq`, `trMulHodgeStar_eq_trace_twoFormOp_comp`,
  `charpoly_twoFormOp`, `aeval_twoFormOp_charpoly_eq_zero`.
- `interiorProd_threeOne`, `interiorProd_hodgeStarTwo_threeOne`,
  `observerCross_dot_observerCross`, `observerCross_cross_right`, `observerCross_cross_left`.

## Source correspondence

- `main.tex`:
  - Section 2(iv)–(vi): `\label{trSS}`, `\label{AB}`.
  - Section 3: `\label{eleS}`–`\label{eneS-dual}` (3+1 interior-product decompositions).
-/

public section

namespace Papers.arxiv_2206_00639

open scoped Matrix Polynomial
open LinearMap (BilinForm)
open exteriorPower

/-! ## Pure Lorentz Boosts and Observer Frames -/

private noncomputable def pureBoostMap (w : MinkowskiVec) : MinkowskiVec →ₗ[ℝ] MinkowskiVec where
  toFun x :=
    (w.1 * x.1 + ∑ i : Fin 3, w.2 i * x.2 i,
      fun i ↦ x.1 * w.2 i + x.2 i + ((∑ j : Fin 3, w.2 j * x.2 j) / (w.1 + 1)) * w.2 i)
  map_add' x y := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    · rename_i k
      simp only [Prod.snd_add, Pi.add_apply, Prod.fst_add, mul_add, Finset.sum_add_distrib,
        add_div, add_mul]
      ring
  map_smul' c x := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hs : (∑ i : Fin 3, w.2 i * (c * x.2 i)) = c * ∑ i : Fin 3, w.2 i * x.2 i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      rw [hs]; ring
    · rename_i k
      simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hs : (∑ j : Fin 3, w.2 j * (c * x.2 j)) = c * ∑ j : Fin 3, w.2 j * x.2 j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [hs, mul_div_assoc]; ring

private lemma pureBoostMap_apply_basis_zero (w : MinkowskiVec) :
    pureBoostMap w (minkowskiBasis 0) = w := by
  ext <;> simp [pureBoostMap, minkowskiBasis_zero]

private lemma minkowskiBilin_pureBoostMap_adj (w x y : MinkowskiVec) :
    minkowskiBilin (pureBoostMap w x) y = minkowskiBilin x (pureBoostMap (w.1, -w.2) y) := by
  simp only [minkowskiBilin_apply, pureBoostMap, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.neg_apply, Fin.sum_univ_three]
  ring

private lemma pureBoostMap_comp_inv {w : MinkowskiVec} (hw : IsTimelikeUnit w) (hwpos : 0 < w.1)
    (x : MinkowskiVec) :
    pureBoostMap (w.1, -w.2) (pureBoostMap w x) = x := by
  have hd : w.1 + 1 ≠ 0 := by linarith
  have hwsq := hw.time_sq_eq
  rw [Fin.sum_univ_three] at hwsq
  have hw0 : w.1 ^ 2 - 1 - (w.2 0 ^ 2 + w.2 1 ^ 2 + w.2 2 ^ 2) = 0 := by linarith
  ext
  · simp only [pureBoostMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, Fin.sum_univ_three]
    field_simp
    linear_combination
      ((w.1 + 1) * x.1 + (w.2 0 * x.2 0 + w.2 1 * x.2 1 + w.2 2 * x.2 2)) * hw0
  · rename_i k
    simp only [pureBoostMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, Fin.sum_univ_three]
    field_simp
    linear_combination
      -(((w.1 + 1) * x.1 + (w.2 0 * x.2 0 + w.2 1 * x.2 1 + w.2 2 * x.2 2)) * w.2 k) * hw0

private lemma minkowskiBilin_pureBoostMap {w : MinkowskiVec} (hw : IsTimelikeUnit w)
    (hwpos : 0 < w.1) (x y : MinkowskiVec) :
    minkowskiBilin (pureBoostMap w x) (pureBoostMap w y) = minkowskiBilin x y := by
  rw [minkowskiBilin_pureBoostMap_adj, pureBoostMap_comp_inv hw hwpos]

/-- A 4-tuple of vectors in `MinkowskiVec` with nonzero determinant against `minkowskiBasis` is
linearly independent. -/
theorem linearIndependent_frame_of_det_ne_zero {v : Fin 4 → MinkowskiVec}
    (hv : minkowskiBasis.det v ≠ 0) : LinearIndependent ℝ v :=
  (minkowskiBasis.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hv)).1

private lemma minkowskiBasis_repr_one (v : MinkowskiVec) : minkowskiBasis.repr v 1 = v.2 0 :=
  minkowskiBasis_repr_succ 0 v

private lemma minkowskiBasis_repr_two (v : MinkowskiVec) : minkowskiBasis.repr v 2 = v.2 1 :=
  minkowskiBasis_repr_succ 1 v

private lemma minkowskiBasis_repr_three (v : MinkowskiVec) : minkowskiBasis.repr v 3 = v.2 2 :=
  minkowskiBasis_repr_succ 2 v

private lemma exists_spatial_frame {w : Fin 3 → ℝ} (hw : w ≠ 0) :
    ∃ p₁ p₂ : Fin 3 → ℝ, (∑ i : Fin 3, w i * p₁ i = 0) ∧
      (∑ i : Fin 3, w i * p₂ i = 0) ∧ (Matrix.of ![w, p₁, p₂]).det ≠ 0 := by
  have hne : ∃ k : Fin 3, w k ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  obtain ⟨k, hk⟩ := hne
  have hsq : 0 < w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    fin_cases k <;> dsimp at hk <;>
      linarith [sq_pos_iff.mpr hk, sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  fin_cases k
  · refine ⟨![-w 1, w 0, 0], ![-w 2, 0, w 0], by simp [Fin.sum_univ_three]; ring,
      by simp [Fin.sum_univ_three]; ring, ?_⟩
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact show w 0 * w 0 * w 0 - w 0 * 0 * 0 - w 1 * -w 1 * w 0 + w 1 * 0 * -w 2 +
      w 2 * -w 1 * 0 - w 2 * w 0 * -w 2 ≠ 0 by
        rw [show w 0 * w 0 * w 0 - w 0 * 0 * 0 - w 1 * -w 1 * w 0 + w 1 * 0 * -w 2 +
          w 2 * -w 1 * 0 - w 2 * w 0 * -w 2 = w 0 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) by ring]
        exact mul_ne_zero hk hsq.ne'
  · refine ⟨![w 1, -w 0, 0], ![0, -w 2, w 1], by simp [Fin.sum_univ_three]; ring,
      by simp [Fin.sum_univ_three]; ring, ?_⟩
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact show w 0 * -w 0 * w 1 - w 0 * 0 * -w 2 - w 1 * w 1 * w 1 + w 1 * 0 * 0 +
      w 2 * w 1 * -w 2 - w 2 * -w 0 * 0 ≠ 0 by
        rw [show w 0 * -w 0 * w 1 - w 0 * 0 * -w 2 - w 1 * w 1 * w 1 + w 1 * 0 * 0 +
          w 2 * w 1 * -w 2 - w 2 * -w 0 * 0 = -w 1 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) by ring]
        exact mul_ne_zero (neg_ne_zero.mpr hk) hsq.ne'
  · refine ⟨![w 2, 0, -w 0], ![0, w 2, -w 1], by simp [Fin.sum_univ_three]; ring,
      by simp [Fin.sum_univ_three]; ring, ?_⟩
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact show w 0 * 0 * -w 1 - w 0 * -w 0 * w 2 - w 1 * w 2 * -w 1 + w 1 * -w 0 * 0 +
      w 2 * w 2 * w 2 - w 2 * 0 * 0 ≠ 0 by
        rw [show w 0 * 0 * -w 1 - w 0 * -w 0 * w 2 - w 1 * w 2 * -w 1 + w 1 * -w 0 * 0 +
          w 2 * w 2 * w 2 - w 2 * 0 * 0 = w 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) by ring]
        exact mul_ne_zero hk hsq.ne'

private lemma det_pureBoostMap {w : MinkowskiVec} (hw : IsTimelikeUnit w) (hwpos : 0 < w.1) :
    LinearMap.det (pureBoostMap w) = 1 := by
  by_cases hw2 : w.2 = 0
  · have hw1 : w.1 = 1 := by
      have hsq := hw.time_sq_eq
      simp only [hw2, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, add_zero] at hsq
      nlinarith
    have hid : pureBoostMap w = LinearMap.id := by
      refine LinearMap.ext fun x ↦ ?_
      ext <;> simp [pureBoostMap, hw1, hw2]
    rw [hid, LinearMap.det_id]
  · obtain ⟨p₁, p₂, hp₁, hp₂, hdet3⟩ := exists_spatial_frame hw2
    let v : Fin 4 → MinkowskiVec :=
      ![minkowskiBasis 0, ((0 : ℝ), w.2), ((0 : ℝ), p₁), ((0 : ℝ), p₂)]
    have hdet4 : minkowskiBasis.det v = (Matrix.of ![w.2, p₁, p₂]).det := by
      rw [Module.Basis.det_apply, Matrix.det_fin_four, Matrix.det_fin_three]
      simp only [Module.Basis.toMatrix_apply, v, minkowskiBasis_repr_zero,
        minkowskiBasis_repr_one, minkowskiBasis_repr_two, minkowskiBasis_repr_three,
        minkowskiBasis_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.isValue]
      ring
    have hvne : minkowskiBasis.det v ≠ 0 := by rw [hdet4]; exact hdet3
    let b : Module.Basis (Fin 4) ℝ MinkowskiVec :=
      basisOfLinearIndependentOfCardEqFinrank (linearIndependent_frame_of_det_ne_zero hvne)
        (by rw [Fintype.card_fin, finrank_minkowskiVec])
    have hb0 : b 0 = minkowskiBasis 0 := by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
    have hb1 : b 1 = ((0 : ℝ), w.2) := by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
    have hb2 : b 2 = ((0 : ℝ), p₁) := by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
    have hb3 : b 3 = ((0 : ℝ), p₂) := by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
    have h0 : pureBoostMap w (b 0) = w.1 • b 0 + b 1 := by
      rw [hb0, pureBoostMap_apply_basis_zero, hb1, minkowskiBasis_zero]; ext <;> simp
    have h1 : pureBoostMap w (b 1) = (w.1 ^ 2 - 1) • b 0 + w.1 • b 1 := by
      have hwsq : ∑ i : Fin 3, w.2 i * w.2 i = w.1 ^ 2 - 1 := by
        have h := hw.time_sq_eq
        have hsum : (∑ i : Fin 3, w.2 i * w.2 i) = ∑ i : Fin 3, w.2 i ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (sq (w.2 i)).symm
        linarith
      have hd : w.1 + 1 ≠ 0 := by linarith
      rw [hb1, hb0, minkowskiBasis_zero]
      ext
      · simp [pureBoostMap, hwsq]
      · simp only [pureBoostMap, LinearMap.coe_mk, AddHom.coe_mk, zero_mul, zero_add,
          Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          mul_zero, hwsq]
        field_simp; ring
    have h2 : pureBoostMap w (b 2) = b 2 := by rw [hb2]; ext <;> simp [pureBoostMap, hp₁]
    have h3 : pureBoostMap w (b 3) = b 3 := by rw [hb3]; ext <;> simp [pureBoostMap, hp₂]
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_four]
    simp only [LinearMap.toMatrix_apply, h0, h1, h2, h3, map_add, map_smul, Finsupp.coe_add,
      Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one,
      add_zero, zero_add, sub_zero]
    ring

private noncomputable def pureBoostEquiv {w : MinkowskiVec} (hw : IsTimelikeUnit w)
    (hwpos : 0 < w.1) : MinkowskiVec ≃ₗ[ℝ] MinkowskiVec where
  toLinearMap := pureBoostMap w
  invFun := pureBoostMap (w.1, -w.2)
  left_inv x := pureBoostMap_comp_inv hw hwpos x
  right_inv x := by
    have hwn : IsTimelikeUnit (w.1, -w.2) := by
      rw [isTimelikeUnit_def, minkowskiBilin_apply] at hw ⊢; simpa using hw
    simpa [neg_neg] using pureBoostMap_comp_inv hwn hwpos x

private lemma pureBoostEquiv_apply {w : MinkowskiVec} (hw : IsTimelikeUnit w) (hwpos : 0 < w.1)
    (x : MinkowskiVec) : pureBoostEquiv hw hwpos x = pureBoostMap w x := rfl

private def negVecEquiv : MinkowskiVec ≃ₗ[ℝ] MinkowskiVec where
  toFun := Neg.neg
  map_add' := neg_add
  map_smul' r x := by simp
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg

private lemma negVecEquiv_apply (x : MinkowskiVec) : negVecEquiv x = -x := rfl

/-- Proper Lorentz equivalence mapping `minkowskiBasis 0` to a unit timelike observer `u`. -/
noncomputable def observerLorentz {u : MinkowskiVec} (hu : IsTimelikeUnit u) :
    MinkowskiVec ≃ₗ[ℝ] MinkowskiVec :=
  if h : 0 < u.1 then pureBoostEquiv hu h
  else (pureBoostEquiv (isTimelikeUnit_neg hu)
    (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hu.time_ne_zero))).trans negVecEquiv

theorem observerLorentz_basis_zero {u : MinkowskiVec} (hu : IsTimelikeUnit u) :
    observerLorentz hu (minkowskiBasis 0) = u := by
  by_cases h : 0 < u.1
  · simp [observerLorentz, h, pureBoostEquiv_apply, pureBoostMap_apply_basis_zero]
  · simp [observerLorentz, h, pureBoostEquiv_apply, negVecEquiv_apply,
      pureBoostMap_apply_basis_zero]

theorem minkowskiBilin_observerLorentz {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (x y : MinkowskiVec) :
    minkowskiBilin (observerLorentz hu x) (observerLorentz hu y) = minkowskiBilin x y := by
  by_cases h : 0 < u.1
  · simp only [observerLorentz, h, ↓reduceDIte, pureBoostEquiv_apply]
    exact minkowskiBilin_pureBoostMap hu h x y
  · simp only [observerLorentz, h, ↓reduceDIte, LinearEquiv.trans_apply, pureBoostEquiv_apply,
      negVecEquiv_apply]
    have hneg : minkowskiBilin (-pureBoostMap (-u) x) (-pureBoostMap (-u) y) =
        minkowskiBilin (pureBoostMap (-u) x) (pureBoostMap (-u) y) := by
      simp only [minkowskiBilin_apply, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, neg_mul, mul_neg,
        neg_neg]
    rw [hneg]
    exact minkowskiBilin_pureBoostMap (isTimelikeUnit_neg hu)
      (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hu.time_ne_zero)) x y

theorem det_observerLorentz {u : MinkowskiVec} (hu : IsTimelikeUnit u) :
    LinearMap.det (observerLorentz hu : MinkowskiVec →ₗ[ℝ] MinkowskiVec) = 1 := by
  by_cases h : 0 < u.1
  · have heq : (observerLorentz hu : MinkowskiVec →ₗ[ℝ] MinkowskiVec) = pureBoostMap u := by
      ext x <;> simp [observerLorentz, h, pureBoostEquiv_apply]
    rw [heq]; exact det_pureBoostMap hu h
  · have heq : (observerLorentz hu : MinkowskiVec →ₗ[ℝ] MinkowskiVec) =
        (-LinearMap.id).comp (pureBoostMap (-u)) := by
      ext x <;> simp [observerLorentz, h, pureBoostEquiv_apply, negVecEquiv_apply]
    rw [heq, LinearMap.det_comp, show (-LinearMap.id : MinkowskiVec →ₗ[ℝ] MinkowskiVec) =
      (-1 : ℝ) • LinearMap.id by ext x <;> simp, LinearMap.det_smul, LinearMap.det_id,
      finrank_minkowskiVec, det_pureBoostMap (isTimelikeUnit_neg hu)
      (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hu.time_ne_zero))]
    norm_num

/-- Orthonormal frame `{e_0, e_1, e_2, e_3}` adapted to a unit timelike observer `u`, with
`observerBasis hu 0 = u`. -/
noncomputable def observerBasis {u : MinkowskiVec} (hu : IsTimelikeUnit u) :
    Module.Basis (Fin 4) ℝ MinkowskiVec :=
  minkowskiBasis.map (observerLorentz hu)

theorem observerBasis_def {u : MinkowskiVec} (hu : IsTimelikeUnit u) :
    observerBasis hu = minkowskiBasis.map (observerLorentz hu) := by rfl

theorem observerBasis_apply {u : MinkowskiVec} (hu : IsTimelikeUnit u) (i : Fin 4) :
    observerBasis hu i = observerLorentz hu (minkowskiBasis i) := by
  simp only [observerBasis_def, Module.Basis.map_apply]

@[simp]
theorem observerBasis_zero {u : MinkowskiVec} (hu : IsTimelikeUnit u) :
    observerBasis hu 0 = u := by
  simp [observerBasis, observerLorentz_basis_zero]

theorem minkowskiBilin_observerBasis {u : MinkowskiVec} (hu : IsTimelikeUnit u) (i j : Fin 4) :
    minkowskiBilin (observerBasis hu i) (observerBasis hu j) =
      if i = j then (if i = 0 then -1 else 1) else 0 := by
  simp only [observerBasis, Module.Basis.map_apply, minkowskiBilin_observerLorentz,
    minkowskiBilin_basis]

/-! ## Equivariance under Observer Lorentz Transformations -/

theorem observerLorentz_exteriorPower_bilin {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (k : ℕ) (x y : ⋀[ℝ]^k MinkowskiVec) :
    minkowskiBilin.exteriorPower k
        (exteriorPower.map k (observerLorentz hu : MinkowskiVec →ₗ[ℝ] MinkowskiVec) x)
        (exteriorPower.map k (observerLorentz hu : MinkowskiVec →ₗ[ℝ] MinkowskiVec) y) =
      minkowskiBilin.exteriorPower k x y := by
  let L : MinkowskiVec →ₗ[ℝ] MinkowskiVec := observerLorentz hu
  let T : ⋀[ℝ]^k MinkowskiVec →ₗ[ℝ] ⋀[ℝ]^k MinkowskiVec := exteriorPower.map k L
  suffices h : (minkowskiBilin.exteriorPower k).compl₁₂ T T = minkowskiBilin.exteriorPower k from
    LinearMap.congr_fun₂ h x y
  refine LinearMap.ext_on (exteriorPower.ιMulti_span ℝ k MinkowskiVec) ?_
  rintro _ ⟨v, rfl⟩
  refine LinearMap.ext_on (exteriorPower.ιMulti_span ℝ k MinkowskiVec) ?_
  rintro _ ⟨w, rfl⟩
  simp only [LinearMap.compl₁₂_apply, T, exteriorPower.map_apply_ιMulti,
    LinearMap.BilinForm.exteriorPower_ιMulti_ιMulti]
  congr 1; ext i j
  exact minkowskiBilin_observerLorentz hu (v i) (w j)

theorem observerLorentz_hodgeStarTwo {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) :
    hodgeStarTwo (exteriorPower.map 2 (observerLorentz hu : MinkowskiVec →ₗ[ℝ] MinkowskiVec) S) =
      exteriorPower.map 2 (observerLorentz hu : MinkowskiVec →ₗ[ℝ] MinkowskiVec)
        (hodgeStarTwo S) := by
  let L : MinkowskiVec →ₗ[ℝ] MinkowskiVec := observerLorentz hu
  let T : ⋀[ℝ]^2 MinkowskiVec →ₗ[ℝ] ⋀[ℝ]^2 MinkowskiVec := exteriorPower.map 2 L
  apply (minkowskiBilin.bijective_exteriorPower 2 bijective_minkowskiBilin).injective
  refine LinearMap.ext fun Y ↦ ?_
  let Y' : ⋀[ℝ]^2 MinkowskiVec :=
    exteriorPower.map 2 ((observerLorentz hu).symm : MinkowskiVec →ₗ[ℝ] MinkowskiVec) Y
  have hYY' : T Y' = Y := by
    change exteriorPower.map 2 L
      (exteriorPower.map 2 ((observerLorentz hu).symm : MinkowskiVec →ₗ[ℝ] MinkowskiVec) Y) = Y
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
    have hcomp : L.comp ((observerLorentz hu).symm : MinkowskiVec →ₗ[ℝ] MinkowskiVec) =
        LinearMap.id := by ext v <;> simp [L]
    rw [hcomp, exteriorPower.map_id, LinearMap.id_apply]
  rw [← hYY']
  have hs : exteriorPower.hodgeStar minkowskiBilin bijective_minkowskiBilin minkowskiVol
      (by rw [finrank_minkowskiVec]) = hodgeStarTwo := by rw [hodgeStarTwo_def]
  rw [← hs, exteriorPower_hodgeStar_apply, observerLorentz_exteriorPower_bilin hu 2,
    exteriorPower_hodgeStar_apply]
  let z : ⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec :=
    LinearEquiv.ofEq (⋀[ℝ]^4 MinkowskiVec) (⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec)
      (congrArg (⋀[ℝ]^· MinkowskiVec) finrank_minkowskiVec.symm)
      (exteriorPower.wedge ℝ MinkowskiVec 2 2 S Y')
  have hz1 :
      (S : ExteriorAlgebra ℝ MinkowskiVec) * Y' = (z : ExteriorAlgebra ℝ MinkowskiVec) := by
    have hinv : LinearEquiv.ofEq (⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec)
        (⋀[ℝ]^4 MinkowskiVec) (congrArg (⋀[ℝ]^· MinkowskiVec) finrank_minkowskiVec) z =
        exteriorPower.wedge ℝ MinkowskiVec 2 2 S Y' :=
      (LinearEquiv.ofEq _ _ _).apply_symm_apply _
    have heq : ∀ {a b : ℕ} (hab : a = b) (w : ⋀[ℝ]^a MinkowskiVec),
        (LinearEquiv.ofEq (⋀[ℝ]^a MinkowskiVec) (⋀[ℝ]^b MinkowskiVec)
          (congrArg (⋀[ℝ]^· MinkowskiVec) hab) w : ExteriorAlgebra ℝ MinkowskiVec) = w := by
      rintro a b rfl w; rfl
    rw [← exteriorPower.coe_wedge, ← hinv, heq finrank_minkowskiVec z]
  have hz2 : (T S : ExteriorAlgebra ℝ MinkowskiVec) * (T Y' : ExteriorAlgebra ℝ MinkowskiVec) =
      (z : ExteriorAlgebra ℝ MinkowskiVec) := by
    have htop : exteriorPower.map (Module.finrank ℝ MinkowskiVec) L z = z := by
      rw [LinearMap.map_exteriorPower_finrank_eq_det_smul L, det_observerLorentz hu, one_smul,
        LinearMap.id_apply]
    calc
      (T S : ExteriorAlgebra ℝ MinkowskiVec) * (T Y' : ExteriorAlgebra ℝ MinkowskiVec)
        = _root_.ExteriorAlgebra.map L (S : ExteriorAlgebra ℝ MinkowskiVec) *
            _root_.ExteriorAlgebra.map L (Y' : ExteriorAlgebra ℝ MinkowskiVec) := by
            simp [T, exteriorPower.coe_map]
      _ = _root_.ExteriorAlgebra.map L ((S : ExteriorAlgebra ℝ MinkowskiVec) * Y') :=
            (map_mul (_root_.ExteriorAlgebra.map L) _ _).symm
      _ = (exteriorPower.map (Module.finrank ℝ MinkowskiVec) L z :
            ExteriorAlgebra ℝ MinkowskiVec) := by rw [hz1, exteriorPower.coe_map]
      _ = (z : ExteriorAlgebra ℝ MinkowskiVec) := by rw [htop]
  rw [wedgePairing_apply_eq_of_coe_mul_eq minkowskiVol (by rw [finrank_minkowskiVec]) _ _ z hz2,
    wedgePairing_apply_eq_of_coe_mul_eq minkowskiVol (by rw [finrank_minkowskiVec]) _ _ z hz1]

theorem interiorProd_map_observerLorentz {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (x : MinkowskiVec) (S : ⋀[ℝ]^2 MinkowskiVec) :
    interiorProd (observerLorentz hu x)
        (exteriorPower.map 2 (observerLorentz hu : MinkowskiVec →ₗ[ℝ] MinkowskiVec) S) =
      observerLorentz hu (interiorProd x S) := by
  let L : MinkowskiVec →ₗ[ℝ] MinkowskiVec := observerLorentz hu
  apply bijective_minkowskiBilin.1
  refine LinearMap.ext fun y ↦ ?_
  let w : MinkowskiVec := (observerLorentz hu).symm y
  have hy : y = observerLorentz hu w := ((observerLorentz hu).apply_symm_apply y).symm
  rw [hy]
  nth_rw 1 [minkowskiBilin_comm]
  rw [minkowskiBilin_interiorProd]
  have hwedge : wedgeOne (L x) (L w) = exteriorPower.map 2 L (wedgeOne x w) := by
    rw [wedgeOne_apply, wedgeOne_apply, exteriorPower.map_apply_ιMulti]
    congr 1; funext i; fin_cases i <;> rfl
  change minkowskiBilin.exteriorPower 2 (wedgeOne (L x) (L w)) (exteriorPower.map 2 L S) =
    minkowskiBilin (L (interiorProd x S)) (L w)
  rw [hwedge, observerLorentz_exteriorPower_bilin hu 2, ← minkowskiBilin_interiorProd,
    minkowskiBilin_comm w, ← minkowskiBilin_observerLorentz hu (interiorProd x S) w]
  rfl

theorem electricPart_map_observerLorentz {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) :
    electricPart u
        (exteriorPower.map 2 (observerLorentz hu : MinkowskiVec →ₗ[ℝ] MinkowskiVec) S) =
      observerLorentz hu (electricPart (minkowskiBasis 0) S) := by
  rw [electricPart_def, electricPart_def, map_neg]
  nth_rw 1 [← observerLorentz_basis_zero hu]
  rw [interiorProd_map_observerLorentz hu]

theorem magneticPart_map_observerLorentz {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) :
    magneticPart u
        (exteriorPower.map 2 (observerLorentz hu : MinkowskiVec →ₗ[ℝ] MinkowskiVec) S) =
      observerLorentz hu (magneticPart (minkowskiBasis 0) S) := by
  rw [magneticPart_def, magneticPart_def, map_neg, observerLorentz_hodgeStarTwo hu]
  nth_rw 1 [← observerLorentz_basis_zero hu]
  rw [interiorProd_map_observerLorentz hu]

theorem observerCross_map_observerLorentz {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (x y : MinkowskiVec) :
    observerCross u (observerLorentz hu x) (observerLorentz hu y) =
      observerLorentz hu (observerCross (minkowskiBasis 0) x y) := by
  apply bijective_minkowskiBilin.1
  refine LinearMap.ext fun z ↦ ?_
  let w : MinkowskiVec := (observerLorentz hu).symm z
  have hz : z = observerLorentz hu w := ((observerLorentz hu).apply_symm_apply z).symm
  have hcomp : ![observerLorentz hu w, u, observerLorentz hu x, observerLorentz hu y] =
      (observerLorentz hu : MinkowskiVec →ₗ[ℝ] MinkowskiVec) ∘
        ![w, minkowskiBasis 0, x, y] := by
    funext i; fin_cases i <;> simp [observerLorentz_basis_zero]
  rw [hz, minkowskiBilin_observerCross_eq_vol, hcomp, Module.Basis.det_comp,
    det_observerLorentz hu, one_mul, ← minkowskiBilin_observerCross_eq_vol,
    ← minkowskiBilin_observerLorentz hu (observerCross (minkowskiBasis 0) x y) w]

/-! ## Hodge Star on Standard Basis Bivectors and Coordinate Matrix -/

private lemma ext_exteriorPower_minkowskiBilin {x y : ⋀[ℝ]^2 MinkowskiVec}
    (h : ∀ p q : Fin 4,
      minkowskiBilin.exteriorPower 2 x (wedgeOne (minkowskiBasis p) (minkowskiBasis q)) =
      minkowskiBilin.exteriorPower 2 y (wedgeOne (minkowskiBasis p) (minkowskiBasis q))) :
    x = y := by
  apply (minkowskiBilin.bijective_exteriorPower 2 bijective_minkowskiBilin).injective
  refine LinearMap.ext_on (exteriorPower.ιMulti_span ℝ 2 MinkowskiVec) ?_
  rintro _ ⟨v, rfl⟩
  have hv : exteriorPower.ιMulti ℝ 2 v = wedgeOne (v 0) (v 1) := by
    rw [wedgeOne_apply]; congr 1; funext i; fin_cases i <;> rfl
  rw [hv, ← minkowskiBasis.sum_repr (v 0), ← minkowskiBasis.sum_repr (v 1)]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.smul_sum, LinearMap.sum_apply,
    LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [h q p]

private lemma hodgeStarTwo_wedge_basis (i j a b : Fin 4) (c : ℝ)
    (hmatch : ∀ p q : Fin 4,
      -minkowskiBasis.det ![minkowskiBasis i, minkowskiBasis j, minkowskiBasis p,
        minkowskiBasis q] =
        c * (minkowskiBilin (minkowskiBasis a) (minkowskiBasis p) *
          minkowskiBilin (minkowskiBasis b) (minkowskiBasis q) -
          minkowskiBilin (minkowskiBasis a) (minkowskiBasis q) *
          minkowskiBilin (minkowskiBasis b) (minkowskiBasis p))) :
    hodgeStarTwo (wedgeOne (minkowskiBasis i) (minkowskiBasis j)) =
      c • wedgeOne (minkowskiBasis a) (minkowskiBasis b) := by
  refine ext_exteriorPower_minkowskiBilin fun p q ↦ ?_
  have hs : exteriorPower.hodgeStar minkowskiBilin bijective_minkowskiBilin minkowskiVol
      (by rw [finrank_minkowskiVec]) = hodgeStarTwo := by rw [hodgeStarTwo_def]
  rw [← hs, exteriorPower_hodgeStar_apply]
  let z : ⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec :=
    LinearEquiv.ofEq (⋀[ℝ]^4 MinkowskiVec) (⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec)
      (congrArg (⋀[ℝ]^· MinkowskiVec) finrank_minkowskiVec.symm)
      (exteriorPower.ιMulti ℝ 4 ![minkowskiBasis i, minkowskiBasis j, minkowskiBasis p,
        minkowskiBasis q])
  have hz : (wedgeOne (minkowskiBasis i) (minkowskiBasis j) : ExteriorAlgebra ℝ MinkowskiVec) *
      (wedgeOne (minkowskiBasis p) (minkowskiBasis q) : ExteriorAlgebra ℝ MinkowskiVec) =
      (z : ExteriorAlgebra ℝ MinkowskiVec) := by
    have hw := exteriorPower.wedge_ιMulti (R := ℝ) (M := MinkowskiVec)
      ![minkowskiBasis i, minkowskiBasis j] ![minkowskiBasis p, minkowskiBasis q]
    have hval := congrArg Subtype.val hw
    simp only [exteriorPower.coe_wedge, exteriorPower.ιMulti_apply_coe] at hval
    have happ : Fin.append ![minkowskiBasis i, minkowskiBasis j]
        ![minkowskiBasis p, minkowskiBasis q] =
        ![minkowskiBasis i, minkowskiBasis j, minkowskiBasis p, minkowskiBasis q] := by
      funext r; fin_cases r <;> rfl
    rw [happ] at hval
    rw [wedgeOne_apply, wedgeOne_apply, exteriorPower.ιMulti_apply_coe,
      exteriorPower.ιMulti_apply_coe, hval]
    simp only [z, exteriorPower.ofEq_ιMulti finrank_minkowskiVec.symm,
      exteriorPower.ιMulti_apply_coe, TauCeti.ExteriorAlgebra.ιMulti_comp_cast]
  rw [wedgePairing_apply_eq_of_coe_mul_eq minkowskiVol (by rw [finrank_minkowskiVec]) _ _ z hz,
    minkowskiVol_ofEq_ιMulti]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, wedgeOne_apply,
    LinearMap.BilinForm.exteriorPower_ιMulti_ιMulti, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact hmatch p q

private def deltaZ (x r : Fin 4) : ℤ := if x = r then 1 else 0

private lemma int_cast_deltaZ (x r : Fin 4) :
    (deltaZ x r : ℝ) = if x = r then 1 else 0 := by
  rw [deltaZ]; split_ifs <;> norm_num

private def minkowskiSignZ (a p : Fin 4) : ℤ :=
  if a = p then (if a = 0 then -1 else 1) else 0

private lemma int_cast_minkowskiSignZ (a p : Fin 4) :
    (minkowskiSignZ a p : ℝ) = if a = p then (if a = 0 then -1 else 1) else 0 := by
  rw [minkowskiSignZ]; split_ifs <;> norm_num

private def basisDet4 (i j p q : Fin 4) : ℤ :=
  let m (r s : Fin 4) : ℤ := deltaZ (![i, j, p, q] s) r
  m 0 0 * (m 1 1 * (m 2 2 * m 3 3 - m 2 3 * m 3 2) - m 1 2 * (m 2 1 * m 3 3 - m 2 3 * m 3 1)
    + m 1 3 * (m 2 1 * m 3 2 - m 2 2 * m 3 1))
  - m 0 1 * (m 1 0 * (m 2 2 * m 3 3 - m 2 3 * m 3 2) - m 1 2 * (m 2 0 * m 3 3 - m 2 3 * m 3 0)
    + m 1 3 * (m 2 0 * m 3 2 - m 2 2 * m 3 0))
  + m 0 2 * (m 1 0 * (m 2 1 * m 3 3 - m 2 3 * m 3 1) - m 1 1 * (m 2 0 * m 3 3 - m 2 3 * m 3 0)
    + m 1 3 * (m 2 0 * m 3 1 - m 2 1 * m 3 0))
  - m 0 3 * (m 1 0 * (m 2 1 * m 3 2 - m 2 2 * m 3 1) - m 1 1 * (m 2 0 * m 3 2 - m 2 2 * m 3 0)
    + m 1 2 * (m 2 0 * m 3 1 - m 2 1 * m 3 0))

private lemma hodgeStarTwo_wedge_basis_int (i j a b : Fin 4) (c : ℤ)
    (h : ∀ p q : Fin 4, -basisDet4 i j p q =
      c * (minkowskiSignZ a p * minkowskiSignZ b q - minkowskiSignZ a q * minkowskiSignZ b p)) :
    hodgeStarTwo (wedgeOne (minkowskiBasis i) (minkowskiBasis j)) =
      (c : ℝ) • wedgeOne (minkowskiBasis a) (minkowskiBasis b) := by
  refine hodgeStarTwo_wedge_basis i j a b (c : ℝ) fun p q ↦ ?_
  have hR := congrArg (Int.cast (R := ℝ)) (h p q)
  simp only [basisDet4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Int.cast_neg, Int.cast_sub,
    Int.cast_add, Int.cast_mul, int_cast_deltaZ, int_cast_minkowskiSignZ] at hR
  simpa only [Module.Basis.det_apply, Matrix.det_fin_four, Module.Basis.toMatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Module.Basis.repr_self, Finsupp.single_apply,
    minkowskiBilin_basis] using hR

theorem hodgeStarTwo_basis_zero_one :
    hodgeStarTwo (wedgeOne (minkowskiBasis 0) (minkowskiBasis 1)) =
      -wedgeOne (minkowskiBasis 2) (minkowskiBasis 3) := by
  rw [← neg_one_smul ℝ]
  exact (hodgeStarTwo_wedge_basis_int 0 1 2 3 (-1) (by decide)).trans
    (congrArg (· • _) (by norm_num))

theorem hodgeStarTwo_basis_zero_two :
    hodgeStarTwo (wedgeOne (minkowskiBasis 0) (minkowskiBasis 2)) =
      wedgeOne (minkowskiBasis 1) (minkowskiBasis 3) := by
  have h := hodgeStarTwo_wedge_basis_int 0 2 1 3 1 (by decide)
  rwa [show ((1 : ℤ) : ℝ) = 1 by norm_num, one_smul] at h

theorem hodgeStarTwo_basis_zero_three :
    hodgeStarTwo (wedgeOne (minkowskiBasis 0) (minkowskiBasis 3)) =
      -wedgeOne (minkowskiBasis 1) (minkowskiBasis 2) := by
  rw [← neg_one_smul ℝ]
  exact (hodgeStarTwo_wedge_basis_int 0 3 1 2 (-1) (by decide)).trans
    (congrArg (· • _) (by norm_num))

private lemma vector_eq_basis_zero_sum {v : MinkowskiVec}
    (hv : minkowskiBilin (minkowskiBasis 0) v = 0) :
    v = v.2 0 • minkowskiBasis 1 + v.2 1 • minkowskiBasis 2 + v.2 2 • minkowskiBasis 3 := by
  have hv0 : v.1 = 0 := by
    simp only [minkowskiBilin_apply, minkowskiBasis_zero, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, one_mul, neg_eq_zero] at hv
    exact hv
  ext
  · simp [hv0, minkowskiBasis_one, minkowskiBasis_two, minkowskiBasis_three]
  · rename_i k
    fin_cases k <;> simp [minkowskiBasis_one, minkowskiBasis_two, minkowskiBasis_three]

/-- Coordinate expansion of a 2-form `S` in the standard basis bivectors using the electric and
magnetic parts relative to `minkowskiBasis 0`. -/
theorem twoForm_eq_basis_zero_sum (S : ⋀[ℝ]^2 MinkowskiVec) :
    S = (electricPart (minkowskiBasis 0) S).2 0 •
          wedgeOne (minkowskiBasis 0) (minkowskiBasis 1) +
        (electricPart (minkowskiBasis 0) S).2 1 •
          wedgeOne (minkowskiBasis 0) (minkowskiBasis 2) +
        (electricPart (minkowskiBasis 0) S).2 2 •
          wedgeOne (minkowskiBasis 0) (minkowskiBasis 3) +
        (magneticPart (minkowskiBasis 0) S).2 0 •
          wedgeOne (minkowskiBasis 2) (minkowskiBasis 3) -
        (magneticPart (minkowskiBasis 0) S).2 1 •
          wedgeOne (minkowskiBasis 1) (minkowskiBasis 3) +
        (magneticPart (minkowskiBasis 0) S).2 2 •
          wedgeOne (minkowskiBasis 1) (minkowskiBasis 2) := by
  have hdec := twoForm_eq_wedge_sub_hodgeStar_wedge isTimelikeUnit_basis_zero S
  have he := vector_eq_basis_zero_sum (minkowskiBilin_electricPart (u := minkowskiBasis 0) S)
  have hh := vector_eq_basis_zero_sum (minkowskiBilin_magneticPart (u := minkowskiBasis 0) S)
  nth_rw 1 [he, hh] at hdec
  simp only [map_add, map_smul, hodgeStarTwo_basis_zero_one, hodgeStarTwo_basis_zero_two,
    hodgeStarTwo_basis_zero_three, smul_neg] at hdec
  nth_rw 1 [hdec]
  module

/-- Coordinate expansion of `*S` in the standard basis bivectors using the electric and magnetic
parts relative to `minkowskiBasis 0`. -/
theorem hodgeStarTwo_eq_basis_zero_sum (S : ⋀[ℝ]^2 MinkowskiVec) :
    hodgeStarTwo S =
      (magneticPart (minkowskiBasis 0) S).2 0 •
        wedgeOne (minkowskiBasis 0) (minkowskiBasis 1) +
      (magneticPart (minkowskiBasis 0) S).2 1 •
        wedgeOne (minkowskiBasis 0) (minkowskiBasis 2) +
      (magneticPart (minkowskiBasis 0) S).2 2 •
        wedgeOne (minkowskiBasis 0) (minkowskiBasis 3) -
      (electricPart (minkowskiBasis 0) S).2 0 •
        wedgeOne (minkowskiBasis 2) (minkowskiBasis 3) +
      (electricPart (minkowskiBasis 0) S).2 1 •
        wedgeOne (minkowskiBasis 1) (minkowskiBasis 3) -
      (electricPart (minkowskiBasis 0) S).2 2 •
        wedgeOne (minkowskiBasis 1) (minkowskiBasis 2) := by
  have h := twoForm_eq_basis_zero_sum (hodgeStarTwo S)
  simp only [electricPart_hodgeStarTwo, magneticPart_hodgeStarTwo, Prod.snd_neg,
    Pi.neg_apply] at h
  rw [h]
  module

private lemma twoFormOp_basis_zero_matrix (S : ⋀[ℝ]^2 MinkowskiVec) :
    LinearMap.toMatrix minkowskiBasis minkowskiBasis (twoFormOp S) =
      let e := electricPart (minkowskiBasis 0) S
      let h := magneticPart (minkowskiBasis 0) S
      Matrix.of
        ![![0, -(e.2 0), -(e.2 1), -(e.2 2)],
          ![-(e.2 0), 0, -(h.2 2), h.2 1],
          ![-(e.2 1), h.2 2, 0, -(h.2 0)],
          ![-(e.2 2), -(h.2 1), h.2 0, 0]] := by
  dsimp only
  ext i j
  rw [LinearMap.toMatrix_apply, twoFormOp_apply]
  nth_rw 1 [twoForm_eq_basis_zero_sum S]
  simp only [map_add, map_sub, map_smul, interiorProd_wedgeOne, minkowskiBilin_basis,
    Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiBasis_repr_one, minkowskiBasis_repr_two, minkowskiBasis_repr_three,
      minkowskiBasis_zero, minkowskiBasis_one, minkowskiBasis_two,
      minkowskiBasis_three]

/-! ## 3+1 Invariants, Traces, Characteristic Polynomial, and Observer Identities -/

private lemma minkowskiBilin_wedgeOne_hodgeStarTwo_wedgeOne_eq_zero (u a b : MinkowskiVec) :
    minkowskiBilin.exteriorPower 2 (wedgeOne u a) (hodgeStarTwo (wedgeOne u b)) = 0 := by
  have hsym := (isSymm_minkowskiBilin.exteriorPower 2).eq (wedgeOne u a)
    (hodgeStarTwo (wedgeOne u b))
  simp only [RingHom.id_apply] at hsym
  have hs : exteriorPower.hodgeStar minkowskiBilin bijective_minkowskiBilin minkowskiVol
      (by rw [finrank_minkowskiVec]) = hodgeStarTwo := by rw [hodgeStarTwo_def]
  rw [hsym, ← hs, exteriorPower_hodgeStar_apply]
  let z : ⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec :=
    LinearEquiv.ofEq (⋀[ℝ]^4 MinkowskiVec) (⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec)
      (congrArg (⋀[ℝ]^· MinkowskiVec) finrank_minkowskiVec.symm)
      (exteriorPower.ιMulti ℝ 4 ![u, b, u, a])
  have hz0 : z = 0 := by
    simp only [z]
    rw [AlternatingMap.map_eq_zero_of_eq _ ![u, b, u, a] (i := 0) (j := 2) rfl (by decide),
      map_zero]
  have hzmul : (wedgeOne u b : ExteriorAlgebra ℝ MinkowskiVec) *
      (wedgeOne u a : ExteriorAlgebra ℝ MinkowskiVec) = (z : ExteriorAlgebra ℝ MinkowskiVec) := by
    have hw := exteriorPower.wedge_ιMulti (R := ℝ) (M := MinkowskiVec) ![u, b] ![u, a]
    have hval := congrArg Subtype.val hw
    simp only [exteriorPower.coe_wedge, exteriorPower.ιMulti_apply_coe] at hval
    have happ : Fin.append ![u, b] ![u, a] = ![u, b, u, a] := by
      funext i; fin_cases i <;> rfl
    rw [happ] at hval
    rw [wedgeOne_apply, wedgeOne_apply, exteriorPower.ιMulti_apply_coe,
      exteriorPower.ιMulti_apply_coe, hval, hz0, ZeroMemClass.coe_zero,
      show ExteriorAlgebra.ιMulti ℝ 4 ![u, b, u, a] = 0 from
        AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 2) rfl (by decide)]
  rw [wedgePairing_apply_eq_of_coe_mul_eq minkowskiVol (by rw [finrank_minkowskiVec]) _ _ z hzmul,
    hz0, map_zero]

/-- First quadratic algebraic invariant in 3+1 form: `A = e^2 - h^2`. -/
theorem invariantA_eq_electric_sub_magnetic {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) :
    invariantA S =
      minkowskiBilin (electricPart u S) (electricPart u S) -
        minkowskiBilin (magneticPart u S) (magneticPart u S) := by
  let e := electricPart u S
  let h := magneticPart u S
  have heu : minkowskiBilin u e = 0 := minkowskiBilin_electricPart S
  have hhu : minkowskiBilin u h = 0 := minkowskiBilin_magneticPart S
  have hdec : S = wedgeOne u e - hodgeStarTwo (wedgeOne u h) :=
    twoForm_eq_wedge_sub_hodgeStar_wedge hu S
  have hee : minkowskiBilin.exteriorPower 2 (wedgeOne u e) (wedgeOne u e) =
      -minkowskiBilin e e := by
    rw [wedgeOne_apply, LinearMap.BilinForm.exteriorPower_ιMulti_ιMulti, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      (isTimelikeUnit_def u).mp hu, heu, minkowskiBilin_comm e u]
    ring
  have hhh : minkowskiBilin.exteriorPower 2 (hodgeStarTwo (wedgeOne u h))
      (hodgeStarTwo (wedgeOne u h)) = minkowskiBilin h h := by
    rw [minkowskiBilin_exteriorPower_hodgeStarTwo, wedgeOne_apply,
      LinearMap.BilinForm.exteriorPower_ιMulti_ιMulti, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      (isTimelikeUnit_def u).mp hu, hhu, minkowskiBilin_comm h u]
    ring
  have hcross := minkowskiBilin_wedgeOne_hodgeStarTwo_wedgeOne_eq_zero u e h
  have hsym := (isSymm_minkowskiBilin.exteriorPower 2).eq (hodgeStarTwo (wedgeOne u h))
    (wedgeOne u e)
  simp only [RingHom.id_apply, hcross] at hsym
  rw [invariantA_eq]
  nth_rw 1 2 [hdec]
  simp only [map_sub, LinearMap.sub_apply, hee, hhh, hcross, hsym]
  ring

/-- Second quadratic algebraic invariant in 3+1 form: `B = 2 (e · h)`. -/
theorem invariantB_eq_two_dot_electric_magnetic {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) :
    invariantB S = 2 * minkowskiBilin (electricPart u S) (magneticPart u S) := by
  let e := electricPart u S
  let h := magneticPart u S
  have heu : minkowskiBilin u e = 0 := minkowskiBilin_electricPart S
  have hhu : minkowskiBilin u h = 0 := minkowskiBilin_magneticPart S
  have hdec : S = wedgeOne u e - hodgeStarTwo (wedgeOne u h) :=
    twoForm_eq_wedge_sub_hodgeStar_wedge hu S
  have hdual : hodgeStarTwo S = wedgeOne u h + hodgeStarTwo (wedgeOne u e) :=
    hodgeStar_twoForm_eq_wedge_add hu S
  have heh : minkowskiBilin.exteriorPower 2 (wedgeOne u e) (wedgeOne u h) =
      -minkowskiBilin e h := by
    rw [wedgeOne_apply, wedgeOne_apply, LinearMap.BilinForm.exteriorPower_ιMulti_ιMulti,
      Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      (isTimelikeUnit_def u).mp hu, hhu]
    ring
  have hself1 := minkowskiBilin_wedgeOne_hodgeStarTwo_wedgeOne_eq_zero u e e
  have hself2 := minkowskiBilin_wedgeOne_hodgeStarTwo_wedgeOne_eq_zero u h h
  have hsym1 := (isSymm_minkowskiBilin.exteriorPower 2).eq (hodgeStarTwo (wedgeOne u h))
    (wedgeOne u h)
  simp only [RingHom.id_apply, hself2] at hsym1
  have hsym2 := (isSymm_minkowskiBilin.exteriorPower 2).eq (wedgeOne u h) (wedgeOne u e)
  simp only [RingHom.id_apply] at hsym2
  rw [invariantB_eq]
  nth_rw 1 [hdec]
  rw [hdual]
  simp only [map_sub, map_add, LinearMap.sub_apply,
    minkowskiBilin_exteriorPower_hodgeStarTwo, hself1, hsym1, heh, hsym2]
  ring

private lemma electricPart_basis_zero_fst (S : ⋀[ℝ]^2 MinkowskiVec) :
    (electricPart (minkowskiBasis 0) S).1 = 0 := by
  have h := minkowskiBilin_electricPart (u := minkowskiBasis 0) S
  simpa [minkowskiBasis_zero] using h

private lemma magneticPart_basis_zero_fst (S : ⋀[ℝ]^2 MinkowskiVec) :
    (magneticPart (minkowskiBasis 0) S).1 = 0 := by
  have h := minkowskiBilin_magneticPart (u := minkowskiBasis 0) S
  simpa [minkowskiBasis_zero] using h

/-- Trace identity `tr(S^2) = tr((twoFormOp S)^2)`. -/
theorem trSq_eq_trace_twoFormOp_sq (S : ⋀[ℝ]^2 MinkowskiVec) :
    trSq S = LinearMap.trace ℝ MinkowskiVec ((twoFormOp S).comp (twoFormOp S)) := by
  have hA := invariantA_eq_electric_sub_magnetic isTimelikeUnit_basis_zero S
  have htr : trSq S = 2 * invariantA S := by rw [invariantA_def]; ring
  have he0 := electricPart_basis_zero_fst S
  have hh0 := magneticPart_basis_zero_fst S
  rw [htr, hA, minkowskiBilin_apply, minkowskiBilin_apply, he0, hh0,
    LinearMap.trace_eq_matrix_trace ℝ minkowskiBasis, LinearMap.toMatrix_comp _ minkowskiBasis,
    twoFormOp_basis_zero_matrix]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, Matrix.mul_apply,
    Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Trace identity `tr(S × *S) = tr(twoFormOp S ∘ twoFormOp (*S))`. -/
theorem trMulHodgeStar_eq_trace_twoFormOp_comp (S : ⋀[ℝ]^2 MinkowskiVec) :
    trMulHodgeStar S =
      LinearMap.trace ℝ MinkowskiVec ((twoFormOp S).comp (twoFormOp (hodgeStarTwo S))) := by
  have hB := invariantB_eq_two_dot_electric_magnetic isTimelikeUnit_basis_zero S
  have htr : trMulHodgeStar S = 2 * invariantB S := by rw [invariantB_def]; ring
  have he0 := electricPart_basis_zero_fst S
  have hh0 := magneticPart_basis_zero_fst S
  rw [htr, hB, minkowskiBilin_apply, he0, hh0,
    LinearMap.trace_eq_matrix_trace ℝ minkowskiBasis, LinearMap.toMatrix_comp _ minkowskiBasis,
    twoFormOp_basis_zero_matrix, twoFormOp_basis_zero_matrix]
  simp only [electricPart_hodgeStarTwo, magneticPart_hodgeStarTwo, Prod.snd_neg, Pi.neg_apply,
    neg_neg, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, Matrix.mul_apply,
    Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **Characteristic polynomial of a 2-form operator**:
`(twoFormOp S).charpoly = X^4 - A X^2 - B^2 / 4`. -/
theorem charpoly_twoFormOp (S : ⋀[ℝ]^2 MinkowskiVec) :
    (twoFormOp S).charpoly =
      Polynomial.X ^ 4 - Polynomial.C (invariantA S) * Polynomial.X ^ 2 -
        Polynomial.C (invariantB S ^ 2 / 4) := by
  have he0 := electricPart_basis_zero_fst S
  have hh0 := magneticPart_basis_zero_fst S
  have hA : invariantA S =
      ((electricPart (minkowskiBasis 0) S).2 0 ^ 2 +
        (electricPart (minkowskiBasis 0) S).2 1 ^ 2 +
        (electricPart (minkowskiBasis 0) S).2 2 ^ 2) -
      ((magneticPart (minkowskiBasis 0) S).2 0 ^ 2 +
        (magneticPart (minkowskiBasis 0) S).2 1 ^ 2 +
        (magneticPart (minkowskiBasis 0) S).2 2 ^ 2) := by
    rw [invariantA_eq_electric_sub_magnetic isTimelikeUnit_basis_zero S, minkowskiBilin_apply,
      minkowskiBilin_apply, he0, hh0, Fin.sum_univ_three, Fin.sum_univ_three]
    ring
  have hB : invariantB S ^ 2 / 4 =
      ((electricPart (minkowskiBasis 0) S).2 0 * (magneticPart (minkowskiBasis 0) S).2 0 +
        (electricPart (minkowskiBasis 0) S).2 1 * (magneticPart (minkowskiBasis 0) S).2 1 +
        (electricPart (minkowskiBasis 0) S).2 2 *
          (magneticPart (minkowskiBasis 0) S).2 2) ^ 2 := by
    rw [invariantB_eq_two_dot_electric_magnetic isTimelikeUnit_basis_zero S, minkowskiBilin_apply,
      he0, hh0, Fin.sum_univ_three]
    ring
  rw [← LinearMap.charpoly_toMatrix (twoFormOp S) minkowskiBasis, Matrix.charpoly,
    twoFormOp_basis_zero_matrix, Matrix.det_fin_four, hA, hB]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq, ↓reduceIte, map_zero,
    map_neg, map_sub, map_add, map_mul, map_pow]
  ring

/-- Cayley–Hamilton identity for a 2-form operator:
`(twoFormOp S)^4 - A (twoFormOp S)^2 - (B^2 / 4) I = 0`. -/
theorem aeval_twoFormOp_charpoly_eq_zero (S : ⋀[ℝ]^2 MinkowskiVec) :
    Polynomial.aeval (twoFormOp S)
      (Polynomial.X ^ 4 - Polynomial.C (invariantA S) * Polynomial.X ^ 2 -
        Polynomial.C (invariantB S ^ 2 / 4)) = 0 := by
  rw [← charpoly_twoFormOp]
  exact LinearMap.aeval_self_charpoly (twoFormOp S)

private lemma observerTime_map_observerLorentz {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (x : MinkowskiVec) :
    observerTime u (observerLorentz hu x) = x.1 := by
  calc
    observerTime u (observerLorentz hu x)
      = -minkowskiBilin (observerLorentz hu x) u := observerTime_def _ _
    _ = -minkowskiBilin (observerLorentz hu x) (observerLorentz hu (minkowskiBasis 0)) := by
          congr 2; exact (observerLorentz_basis_zero hu).symm
    _ = x.1 := by
          rw [minkowskiBilin_observerLorentz hu, ← observerTime_def, observerTime_basis_zero]

private lemma observerSpace_map_observerLorentz {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (x : MinkowskiVec) :
    observerSpace u (observerLorentz hu x) = observerLorentz hu ((0 : ℝ), x.2) := by
  rw [observerSpace_def, observerTime_map_observerLorentz hu]
  have hsub : observerLorentz hu x - x.1 • u =
      observerLorentz hu x - x.1 • observerLorentz hu (minkowskiBasis 0) := by
    congr 2; exact (observerLorentz_basis_zero hu).symm
  rw [hsub, ← map_smul, ← map_sub]
  congr 1
  rw [← observerTime_basis_zero x, ← observerSpace_def, observerSpace_basis_zero]

private lemma observerCross_basis_zero_all (p q : MinkowskiVec) :
    observerCross (minkowskiBasis 0) p q = ((0 : ℝ), p.2 ⨯₃ q.2) := by
  have hp : p = p.1 • minkowskiBasis 0 + ((0 : ℝ), p.2) := by
    rw [minkowskiBasis_zero]; ext <;> simp
  have hq : q = q.1 • minkowskiBasis 0 + ((0 : ℝ), q.2) := by
    rw [minkowskiBasis_zero]; ext <;> simp
  have hleft : ∀ y : MinkowskiVec, observerCross (minkowskiBasis 0) (minkowskiBasis 0) y = 0 := by
    intro y; rw [observerCross_def]
    have h0 : exteriorPower.ιMulti ℝ 3 ![minkowskiBasis 0, minkowskiBasis 0, y] = 0 :=
      AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 1) rfl (by decide)
    rw [h0, map_zero, map_zero, neg_zero]
  have hright : observerCross (minkowskiBasis 0) ((0 : ℝ), p.2) (minkowskiBasis 0) = 0 := by
    rw [observerCross_anticomm, hleft, neg_zero]
  nth_rw 1 [hp, hq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hleft, smul_zero,
    zero_add, hright, add_zero, observerCross_basis_zero]

/-- **3+1 decomposition of the interior product**:
`i(x) S = -(x⃗ · e) u - x^0 e - x⃗ ×_u h`. -/
theorem interiorProd_threeOne {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) (x : MinkowskiVec) :
    interiorProd x S =
      -(minkowskiBilin (observerSpace u x) (electricPart u S)) • u -
        observerTime u x • electricPart u S -
        observerCross u (observerSpace u x) (magneticPart u S) := by
  let L : MinkowskiVec →ₗ[ℝ] MinkowskiVec := observerLorentz hu
  let x' : MinkowskiVec := (observerLorentz hu).symm x
  let S' : ⋀[ℝ]^2 MinkowskiVec :=
    exteriorPower.map 2 ((observerLorentz hu).symm : MinkowskiVec →ₗ[ℝ] MinkowskiVec) S
  have hx : x = observerLorentz hu x' := ((observerLorentz hu).apply_symm_apply x).symm
  have hS : S = exteriorPower.map 2 L S' := by
    change S = exteriorPower.map 2 L
      (exteriorPower.map 2 ((observerLorentz hu).symm : MinkowskiVec →ₗ[ℝ] MinkowskiVec) S)
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
    have hcomp : L.comp ((observerLorentz hu).symm : MinkowskiVec →ₗ[ℝ] MinkowskiVec) =
        LinearMap.id := by ext v <;> simp [L]
    rw [hcomp, exteriorPower.map_id, LinearMap.id_apply]
  have hrhs : -(minkowskiBilin (observerSpace u x) (electricPart u S)) • u -
      observerTime u x • electricPart u S -
      observerCross u (observerSpace u x) (magneticPart u S) =
      observerLorentz hu (-(minkowskiBilin ((0 : ℝ), x'.2) (electricPart (minkowskiBasis 0) S')) •
        minkowskiBasis 0 - x'.1 • electricPart (minkowskiBasis 0) S' -
        observerCross (minkowskiBasis 0) ((0 : ℝ), x'.2)
          (magneticPart (minkowskiBasis 0) S')) := by
    rw [hx, hS, observerSpace_map_observerLorentz hu, observerTime_map_observerLorentz hu,
      electricPart_map_observerLorentz hu, magneticPart_map_observerLorentz hu,
      observerCross_map_observerLorentz hu, minkowskiBilin_observerLorentz hu]
    have hu0 : -(minkowskiBilin ((0 : ℝ), x'.2) (electricPart (minkowskiBasis 0) S')) • u =
        observerLorentz hu (-(minkowskiBilin ((0 : ℝ), x'.2)
          (electricPart (minkowskiBasis 0) S')) • minkowskiBasis 0) := by
      rw [map_smul, observerLorentz_basis_zero hu]
    have hx1 : x'.1 • observerLorentz hu (electricPart (minkowskiBasis 0) S') =
        observerLorentz hu (x'.1 • electricPart (minkowskiBasis 0) S') :=
      (map_smul (observerLorentz hu) _ _).symm
    rw [hu0, hx1, ← map_sub, ← map_sub]
  rw [hrhs, hx, hS, interiorProd_map_observerLorentz hu]
  congr 1
  have he0 := electricPart_basis_zero_fst S'
  rw [← twoFormOp_apply, observerCross_basis_zero_all]
  apply minkowskiBasis.repr.injective
  refine Finsupp.ext fun i ↦ ?_
  rw [← LinearMap.toMatrix_mulVec_repr minkowskiBasis minkowskiBasis (twoFormOp S') x',
    twoFormOp_basis_zero_matrix]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply, Fin.isValue, map_sub,
    map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Module.Basis.repr_self, Finsupp.single_apply, minkowskiBilin_apply, Fin.sum_univ_three,
    zero_mul, neg_zero, zero_add, minkowskiBasis_repr_zero, minkowskiBasis_repr_one,
    minkowskiBasis_repr_two, minkowskiBasis_repr_three, cross_apply]
  fin_cases i <;>
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  · simp only [minkowskiBasis_repr_zero, he0, ↓reduceIte]; ring
  · simp only [minkowskiBasis_repr_one, Matrix.cons_val_zero, Fin.reduceEq, ↓reduceIte]; ring
  · simp only [minkowskiBasis_repr_two, Matrix.cons_val_one, Matrix.cons_val_zero,
      Fin.reduceEq, ↓reduceIte]; ring
  · simp only [minkowskiBasis_repr_three, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.reduceEq, ↓reduceIte]; ring

/-- **3+1 decomposition of the dual interior product**:
`i(x) *S = -(x⃗ · h) u - x^0 h + x⃗ ×_u e`. -/
theorem interiorProd_hodgeStarTwo_threeOne {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) (x : MinkowskiVec) :
    interiorProd x (hodgeStarTwo S) =
      -(minkowskiBilin (observerSpace u x) (magneticPart u S)) • u -
        observerTime u x • magneticPart u S +
        observerCross u (observerSpace u x) (electricPart u S) := by
  have h := interiorProd_threeOne hu (hodgeStarTwo S) x
  simpa [electricPart_hodgeStarTwo, magneticPart_hodgeStarTwo, sub_neg_eq_add] using h

/-- **Lagrange / Binet–Cauchy identity** for the observer cross product:
`g(x ×_u y, a ×_u b) = g(x⃗, a⃗) g(y⃗, b⃗) - g(x⃗, b⃗) g(y⃗, a⃗)`. -/
theorem observerCross_dot_observerCross {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (x y a b : MinkowskiVec) :
    minkowskiBilin (observerCross u x y) (observerCross u a b) =
      minkowskiBilin (observerSpace u x) (observerSpace u a) *
          minkowskiBilin (observerSpace u y) (observerSpace u b) -
        minkowskiBilin (observerSpace u x) (observerSpace u b) *
          minkowskiBilin (observerSpace u y) (observerSpace u a) := by
  let L := observerLorentz hu
  let x' := L.symm x
  let y' := L.symm y
  let a' := L.symm a
  let b' := L.symm b
  have hx : x = L x' := (L.apply_symm_apply x).symm
  have hy : y = L y' := (L.apply_symm_apply y).symm
  have ha : a = L a' := (L.apply_symm_apply a).symm
  have hb : b = L b' := (L.apply_symm_apply b).symm
  rw [hx, hy, ha, hb, observerCross_map_observerLorentz hu, observerCross_map_observerLorentz hu,
    minkowskiBilin_observerLorentz hu, observerSpace_map_observerLorentz hu,
    observerSpace_map_observerLorentz hu, observerSpace_map_observerLorentz hu,
    observerSpace_map_observerLorentz hu, minkowskiBilin_observerLorentz hu,
    minkowskiBilin_observerLorentz hu, minkowskiBilin_observerLorentz hu,
    minkowskiBilin_observerLorentz hu, observerCross_basis_zero_all x' y',
    observerCross_basis_zero_all a' b']
  simp only [minkowskiBilin_apply, zero_mul, neg_zero, zero_add]
  simpa [dotProduct, Fin.sum_univ_three] using cross_dot_cross x'.2 y'.2 a'.2 b'.2

/-- **BAC-CAB identity (right-associated)** for the observer cross product:
`x ×_u (y ×_u z) = g(x⃗, z⃗) y⃗ - g(x⃗, y⃗) z⃗`. -/
theorem observerCross_cross_right {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (x y z : MinkowskiVec) :
    observerCross u x (observerCross u y z) =
      minkowskiBilin (observerSpace u x) (observerSpace u z) • observerSpace u y -
        minkowskiBilin (observerSpace u x) (observerSpace u y) • observerSpace u z := by
  let L := observerLorentz hu
  let x' := L.symm x
  let y' := L.symm y
  let z' := L.symm z
  have hx : x = L x' := (L.apply_symm_apply x).symm
  have hy : y = L y' := (L.apply_symm_apply y).symm
  have hz : z = L z' := (L.apply_symm_apply z).symm
  rw [hx, hy, hz, observerCross_map_observerLorentz hu, observerCross_map_observerLorentz hu,
    observerSpace_map_observerLorentz hu, observerSpace_map_observerLorentz hu,
    observerSpace_map_observerLorentz hu, minkowskiBilin_observerLorentz hu,
    minkowskiBilin_observerLorentz hu, observerCross_basis_zero_all y' z',
    observerCross_basis_zero_all x' ((0 : ℝ), y'.2 ⨯₃ z'.2),
    ← map_smul, ← map_smul, ← map_sub]
  congr 1
  have hcc := cross_cross_eq_smul_sub_smul' x'.2 y'.2 z'.2
  ext
  · simp
  · simp only [Prod.snd_sub, Prod.smul_snd, minkowskiBilin_apply, zero_mul, neg_zero, zero_add,
      hcc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three]
    ring

/-- **BAC-CAB identity (left-associated)** for the observer cross product:
`(x ×_u y) ×_u z = g(x⃗, z⃗) y⃗ - g(y⃗, z⃗) x⃗`. -/
theorem observerCross_cross_left {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (x y z : MinkowskiVec) :
    observerCross u (observerCross u x y) z =
      minkowskiBilin (observerSpace u x) (observerSpace u z) • observerSpace u y -
        minkowskiBilin (observerSpace u y) (observerSpace u z) • observerSpace u x := by
  rw [observerCross_anticomm, observerCross_cross_right hu z x y,
    minkowskiBilin_comm (observerSpace u z) (observerSpace u y),
    minkowskiBilin_comm (observerSpace u z) (observerSpace u x)]
  module

end Papers.arxiv_2206_00639
