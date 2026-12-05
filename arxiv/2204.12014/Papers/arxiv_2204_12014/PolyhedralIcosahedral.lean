module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Bender, Debraj Chakrabarti,
   "Polarization identities", arXiv:2204.12014, https://arxiv.org/abs/2204.12014, DOI:
   https://doi.org/10.1016/j.laa.2023.02.006. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12014.PolyhedralOrbitCounting

import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Classification of Binary Icosahedral Subgroups of `Sp(1)`

This module establishes the `(2, 3, 5)` binary icosahedral case of Proposition 5.2 in Section
5.1.3 of Chase Bender and Debraj Chakrabarti,
*Polarization identities* (`arXiv:2204.12014`), using the pole-counting and `Iso⁺(V)`
machinery from `PolyhedralOrbitCounting`.

## Main declarations

* `Papers.arxiv_2204_12014.classify_icosahedral`

## Source correspondence

* `polarization.tex` (`arXiv:2204.12014`):
  - Proposition 5.2 (`\label{prop-quaternions}`, lines 1380–1445) and table (lines 1400–1414).

## Formalization Notes

None.
-/

public section

open scoped Matrix Quaternion RealInnerProductSpace

namespace Papers.arxiv_2204_12014

section IcosahedralClassification

private lemma mem_orbit_finset_iff {K : Subgroup (Equiv.Perm Sphere2)} {p : Sphere2}
    [Fintype (MulAction.orbit K p)] {x : Sphere2} :
    x ∈ (MulAction.orbit K p).toFinset ↔ x ∈ MulAction.orbit K p :=
  Set.mem_toFinset

private lemma inner_lt_one_and_gt_neg_one {p q : Sphere2} (hqp : q ≠ p) (hqn : q ≠ negS p) :
    -1 < ⟪p.1, q.1⟫ ∧ ⟪p.1, q.1⟫ < 1 := by
  have h1 : 0 < ‖p.1 - q.1‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hqp (Subtype.ext h.symm))))
  have h2 : 0 < ‖p.1 + q.1‖ ^ 2 := sq_pos_of_pos <| norm_pos_iff.mpr fun h ↦
    hqn (Subtype.ext (by rw [coe_negS]; exact eq_neg_of_add_eq_zero_right h))
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, p.2, q.2,
    real_inner_comm q.1 p.1] at h1
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, p.2, q.2,
    real_inner_comm q.1 p.1] at h2
  have hcomm := real_inner_comm p.1 q.1
  exact ⟨by linarith, by linarith⟩

private lemma inner_cross_right_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)⟫ = 0 := by
  rw [inner_fin3]; simp [cross_apply]; ring

private lemma inner_actU_eq_of_fix {g : unitary ℍ[ℝ]} {p : Sphere2} (hfix : actU g p = p)
    (q : Sphere2) :
    ⟪q.1, (actU g q).1⟫ =
      ⟪p.1, q.1⟫ ^ 2 + (1 - ⟪p.1, q.1⟫ ^ 2) * ((rotComplex p (g : ℍ[ℝ])) ^ 2).re := by
  rw [coe_actU, rotateVec_eq_of_actU_eq hfix q.1, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, q.2, one_pow, inner_cross_right_zero p.1 q.1,
    real_inner_comm q.1 p.1]
  ring

private lemma rotComplex_pow_of_fix {g : unitary ℍ[ℝ]} {p : Sphere2} (hfix : actU g p = p) :
    ∀ n : ℕ, actU (g ^ n) p = p ∧
      rotComplex p ((g ^ n : unitary ℍ[ℝ]) : ℍ[ℝ]) = (rotComplex p (g : ℍ[ℝ])) ^ n
  | 0 => ⟨actU_one p, by
      rw [pow_zero, OneMemClass.coe_one, pow_zero, rotComplex_def]
      apply Complex.ext <;> simp⟩
  | n + 1 => by
    obtain ⟨hact, hrot⟩ := rotComplex_pow_of_fix hfix n
    refine ⟨by rw [pow_succ, actU_mul, hfix, hact], ?_⟩
    rw [pow_succ, rotComplex_mul hact hfix, hrot, pow_succ]

private lemma fifth_root_re_sum_and_ne {ζ : ℂ} (hns : Complex.normSq ζ = 1)
    (h5 : ζ ^ 5 = 1) (hne1 : ζ ≠ 1) :
    ζ.re + (ζ ^ 2).re = -1 / 2 ∧ ζ.re ≠ (ζ ^ 2).re := by
  have hsum0 : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne1)
    rw [mul_zero]
    calc (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = ζ ^ 5 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr h5
  have hconj : ζ * star ζ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hns]; simp
  have h4 : ζ ^ 4 = star ζ := by
    calc ζ ^ 4 = ζ ^ 4 * (ζ * star ζ) := by rw [hconj, mul_one]
      _ = ζ ^ 5 * star ζ := by ring
      _ = star ζ := by rw [h5, one_mul]
  have h3 : ζ ^ 3 = star (ζ ^ 2) := by
    calc ζ ^ 3 = ζ ^ 3 * (ζ * star ζ) * (ζ * star ζ) := by rw [hconj, mul_one, mul_one]
      _ = ζ ^ 5 * (star ζ * star ζ) := by ring
      _ = star (ζ ^ 2) := by rw [h5, one_mul, sq, star_mul]
  have hre0 := congrArg Complex.re hsum0
  rw [h4, h3] at hre0
  simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_re,
    Complex.zero_re] at hre0
  have hsum : ζ.re + (ζ ^ 2).re = -1 / 2 := by linarith
  refine ⟨hsum, fun heq ↦ ?_⟩
  have hsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by rw [Complex.normSq_apply] at hns; linarith
  have h2re : (ζ ^ 2).re = ζ.re ^ 2 - ζ.im ^ 2 := by simp [sq, Complex.mul_re]
  nlinarith

private lemma isPrimitiveRoot_five_of_pow_five {ζ : ℂ} (h5 : ζ ^ 5 = 1) (hne1 : ζ ≠ 1) :
    IsPrimitiveRoot ζ 5 := by
  refine ⟨h5, fun l hl ↦ ?_⟩
  have hmod : ζ ^ (l % 5) = 1 := by
    have hdiv := Nat.div_add_mod l 5
    have hl' : ζ ^ (5 * (l / 5) + l % 5) = 1 := hdiv.symm ▸ hl
    rwa [pow_add, pow_mul, h5, one_pow, one_mul] at hl'
  have hlt : l % 5 < 5 := Nat.mod_lt l (by decide)
  have h0 : l % 5 = 0 := by
    by_contra hne0
    interval_cases h : l % 5
    · exact hne0 rfl
    · exact hne1 (by simpa [h] using hmod)
    · have h2 : ζ ^ 2 = 1 := by simpa [h] using hmod
      exact hne1 <| by
        calc ζ = ζ ^ 5 := by rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, pow_add, pow_mul, h2]; simp
          _ = 1 := h5
    · have h3 : ζ ^ 3 = 1 := by simpa [h] using hmod
      exact hne1 <| by
        calc ζ = ζ ^ 6 := by rw [show (6 : ℕ) = 5 + 1 by rfl, pow_add, h5, one_mul, pow_one]
          _ = (ζ ^ 3) ^ 2 := by ring
          _ = 1 := by rw [h3, one_pow]
    · have h4 : ζ ^ 4 = 1 := by simpa [h] using hmod
      exact hne1 <| by
        calc ζ = ζ ^ 4 * ζ := by rw [h4, one_mul]
          _ = ζ ^ 5 := by ring
          _ = 1 := h5
  exact Nat.dvd_of_mod_eq_zero h0

/-! ### Explicit 12 icosahedron vertices for `Quaternion.binaryIcosahedralSubgroup` -/

private noncomputable def icoPhi : ℝ := (1 + Real.sqrt 5) / 2
private lemma icoPhi_sq : icoPhi ^ 2 = icoPhi + 1 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); dsimp [icoPhi]; nlinarith
private lemma icoPhi_pos : 0 < icoPhi := by
  dsimp [icoPhi]; linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 5 by norm_num)]
private lemma icoPhi_sq_add_one_eq : icoPhi ^ 2 + 1 = Real.sqrt 5 * icoPhi := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); dsimp [icoPhi]; nlinarith

private noncomputable def icoA : ℝ := 1 / Real.sqrt (icoPhi ^ 2 + 1)
private noncomputable def icoB : ℝ := icoPhi * icoA
private lemma icoA_pos : 0 < icoA :=
  div_pos one_pos (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg icoPhi]))
private lemma icoB_pos : 0 < icoB := mul_pos icoPhi_pos icoA_pos
private lemma icoA_sq : icoA ^ 2 = 1 / (icoPhi ^ 2 + 1) := by
  dsimp [icoA]; rw [div_pow, one_pow, Real.sq_sqrt (by nlinarith [sq_nonneg icoPhi])]
private lemma icoA_sq_add_icoB_sq : icoA ^ 2 + icoB ^ 2 = 1 := by
  have hpos : icoPhi ^ 2 + 1 ≠ 0 := by nlinarith [sq_nonneg icoPhi]
  dsimp [icoB]; rw [mul_pow, icoA_sq]; field_simp [hpos]; ring
private lemma icoA_mul_icoB : icoA * icoB = 1 / Real.sqrt 5 := by
  have h5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hφ : icoPhi ≠ 0 := icoPhi_pos.ne'
  calc icoA * icoB = icoPhi * icoA ^ 2 := by dsimp [icoB]; ring
    _ = icoPhi * (1 / (Real.sqrt 5 * icoPhi)) := by rw [icoA_sq, icoPhi_sq_add_one_eq]
    _ = 1 / Real.sqrt 5 := by field_simp [h5, hφ]
private lemma icoB_sq_sub_icoA_sq : icoB ^ 2 - icoA ^ 2 = 1 / Real.sqrt 5 := by
  calc icoB ^ 2 - icoA ^ 2 = (icoPhi ^ 2 - 1) * icoA ^ 2 := by dsimp [icoB]; ring
    _ = icoA * icoB := by rw [icoPhi_sq]; dsimp [icoB]; ring
    _ = 1 / Real.sqrt 5 := icoA_mul_icoB

private noncomputable def icoV0 : Sphere2 := unitVec icoB icoA 0 (by linarith [icoA_sq_add_icoB_sq])
private noncomputable def icoV1 : Sphere2 :=
  unitVec icoB (-icoA) 0 (by linarith [icoA_sq_add_icoB_sq])
private noncomputable def icoV2 : Sphere2 :=
  unitVec 0 icoB (-icoA) (by linarith [icoA_sq_add_icoB_sq])
private noncomputable def icoV3 : Sphere2 := unitVec icoA 0 icoB (by linarith [icoA_sq_add_icoB_sq])
private noncomputable def icoV4 : Sphere2 :=
  unitVec icoA 0 (-icoB) (by linarith [icoA_sq_add_icoB_sq])
private noncomputable def icoV5 : Sphere2 := unitVec 0 icoB icoA (by linarith [icoA_sq_add_icoB_sq])

private noncomputable def icoFun : Fin 12 → Sphere2 :=
  ![icoV0, icoV1, icoV2, icoV3, icoV4, icoV5,
    negS icoV0, negS icoV1, negS icoV2, negS icoV3, negS icoV4, negS icoV5]

private lemma icoFun_injective : Function.Injective icoFun := by
  classical
  let idx (v : Sphere2) : Fin 12 :=
    if v.1 2 = 0 then
      if 0 < v.1 0 then (if 0 < v.1 1 then 0 else 1) else (if 0 < v.1 1 then 7 else 6)
    else if v.1 0 = 0 then
      if 0 < v.1 1 then (if 0 < v.1 2 then 5 else 2) else (if 0 < v.1 2 then 8 else 11)
    else
      if 0 < v.1 0 then (if 0 < v.1 2 then 3 else 4) else (if 0 < v.1 2 then 10 else 9)
  have hleft : Function.LeftInverse idx icoFun := fun i ↦ by
    have ha := icoA_pos; have hb := icoB_pos
    have han : ¬ (0 < -icoA) := not_lt.mpr (by linarith)
    have hbn : ¬ (0 < -icoB) := not_lt.mpr (by linarith)
    fin_cases i <;> simp [idx, icoFun, icoV0, icoV1, icoV2, icoV3, icoV4, icoV5,
      ha, hb, han, hbn, ha.ne', hb.ne']
  exact hleft.injective

private noncomputable def icoFinset : Finset Sphere2 := Finset.univ.map ⟨icoFun, icoFun_injective⟩
private lemma icoFinset_card : icoFinset.card = 12 := by simp [icoFinset]
private lemma icoFun_mem_icoFinset (i : Fin 12) : icoFun i ∈ icoFinset :=
  Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

private lemma negS_mem_icoFinset {v : Sphere2} (hv : v ∈ icoFinset) : negS v ∈ icoFinset := by
  rcases Finset.mem_map.mp hv with ⟨i, -, rfl⟩
  fin_cases i <;> first
    | exact icoFun_mem_icoFinset 6 | exact icoFun_mem_icoFinset 7 | exact icoFun_mem_icoFinset 8
    | exact icoFun_mem_icoFinset 9 | exact icoFun_mem_icoFinset 10 | exact icoFun_mem_icoFinset 11
    | exact (negS_invol icoV0).symm ▸ icoFun_mem_icoFinset 0
    | exact (negS_invol icoV1).symm ▸ icoFun_mem_icoFinset 1
    | exact (negS_invol icoV2).symm ▸ icoFun_mem_icoFinset 2
    | exact (negS_invol icoV3).symm ▸ icoFun_mem_icoFinset 3
    | exact (negS_invol icoV4).symm ▸ icoFun_mem_icoFinset 4
    | exact (negS_invol icoV5).symm ▸ icoFun_mem_icoFinset 5

private lemma permOfU_mem_icoFinset_of_half {g : unitary ℍ[ℝ]}
    (h0 : actU g icoV0 ∈ icoFinset) (h1 : actU g icoV1 ∈ icoFinset)
    (h2 : actU g icoV2 ∈ icoFinset) (h3 : actU g icoV3 ∈ icoFinset)
    (h4 : actU g icoV4 ∈ icoFinset) (h5 : actU g icoV5 ∈ icoFinset) :
    ∀ v ∈ icoFinset, permOfU g v ∈ icoFinset := by
  intro v hv; rw [permOfU_apply]; rcases Finset.mem_map.mp hv with ⟨i, -, rfl⟩
  fin_cases i
  exacts [h0, h1, h2, h3, h4, h5,
    (actU_negS g icoV0).symm ▸ negS_mem_icoFinset h0,
    (actU_negS g icoV1).symm ▸ negS_mem_icoFinset h1,
    (actU_negS g icoV2).symm ▸ negS_mem_icoFinset h2,
    (actU_negS g icoV3).symm ▸ negS_mem_icoFinset h3,
    (actU_negS g icoV4).symm ▸ negS_mem_icoFinset h4,
    (actU_negS g icoV5).symm ▸ negS_mem_icoFinset h5]

private lemma actU_paperOmega_icoV0 : actU paperOmega icoV0 = icoV3 := by
  rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, icoV0, icoV3] <;> ring
private lemma actU_paperOmega_icoV1 : actU paperOmega icoV1 = negS icoV4 := by
  rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, icoV1, icoV4] <;> ring
private lemma actU_paperOmega_icoV2 : actU paperOmega icoV2 = icoV1 := by
  rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, icoV2, icoV1] <;> ring
private lemma actU_paperOmega_icoV3 : actU paperOmega icoV3 = icoV5 := by
  rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, icoV3, icoV5] <;> ring
private lemma actU_paperOmega_icoV4 : actU paperOmega icoV4 = negS icoV2 := by
  rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, icoV4, icoV2] <;> ring
private lemma actU_paperOmega_icoV5 : actU paperOmega icoV5 = icoV0 := by
  rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, icoV5, icoV0] <;> ring

private lemma actU_unitI_icoV0 : actU Quaternion.unitI icoV0 = icoV1 := by
  rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, icoV0, icoV1]
private lemma actU_unitI_icoV1 : actU Quaternion.unitI icoV1 = icoV0 := by
  rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, icoV1, icoV0]
private lemma actU_unitI_icoV2 : actU Quaternion.unitI icoV2 = negS icoV2 := by
  rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, icoV2]
private lemma actU_unitI_icoV3 : actU Quaternion.unitI icoV3 = icoV4 := by
  rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, icoV3, icoV4]
private lemma actU_unitI_icoV4 : actU Quaternion.unitI icoV4 = icoV3 := by
  rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, icoV4, icoV3]
private lemma actU_unitI_icoV5 : actU Quaternion.unitI icoV5 = negS icoV5 := by
  rw [actU_eq_iff]; ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, icoV5]

private lemma icoA_mul_sq_sqrt5 : icoA * Real.sqrt 5 ^ 2 = 5 * icoA := by
  rw [Real.sq_sqrt (by norm_num)]; ring

private lemma actU_icoGen_icoV0 : actU Quaternion.icosahedralGen icoV0 = icoV0 := by
  rw [actU_eq_iff]
  ext <;> simp only [Quaternion.coe_icosahedralGen, Quaternion.ofVec_def, Quaternion.mkVec_def,
    icoV0, coe_unitVec, icoB, icoPhi, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

private lemma actU_icoGen_icoV1 : actU Quaternion.icosahedralGen icoV1 = icoV2 := by
  rw [actU_eq_iff]
  ext <;> simp only [Quaternion.coe_icosahedralGen, Quaternion.ofVec_def, Quaternion.mkVec_def,
    icoV1, icoV2, coe_unitVec, icoB, icoPhi, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;> ring_nf <;> linarith [icoA_mul_sq_sqrt5]

private lemma actU_icoGen_icoV2 : actU Quaternion.icosahedralGen icoV2 = icoV3 := by
  rw [actU_eq_iff]
  ext <;> simp only [Quaternion.coe_icosahedralGen, Quaternion.ofVec_def, Quaternion.mkVec_def,
    icoV2, icoV3, coe_unitVec, icoB, icoPhi, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;> ring

private lemma actU_icoGen_icoV3 : actU Quaternion.icosahedralGen icoV3 = icoV4 := by
  rw [actU_eq_iff]
  ext <;> simp only [Quaternion.coe_icosahedralGen, Quaternion.ofVec_def, Quaternion.mkVec_def,
    icoV3, icoV4, coe_unitVec, icoB, icoPhi, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;> ring_nf; linarith [icoA_mul_sq_sqrt5]

private lemma actU_icoGen_icoV4 : actU Quaternion.icosahedralGen icoV4 = icoV5 := by
  rw [actU_eq_iff]
  ext <;> simp only [Quaternion.coe_icosahedralGen, Quaternion.ofVec_def, Quaternion.mkVec_def,
    icoV4, icoV5, coe_unitVec, icoB, icoPhi, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;> ring

private lemma actU_icoGen_icoV5 : actU Quaternion.icosahedralGen icoV5 = icoV1 := by
  rw [actU_eq_iff]
  ext <;> simp only [Quaternion.coe_icosahedralGen, Quaternion.ofVec_def, Quaternion.mkVec_def,
    icoV5, icoV1, coe_unitVec, icoB, icoPhi, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;> ring_nf <;> linarith [icoA_mul_sq_sqrt5]

private lemma binaryIcosahedral_map_permOfU_le_isoPlus :
    Quaternion.binaryIcosahedralSubgroup.map permOfU ≤ isoPlus icoFinset := by
  have hω : permOfU paperOmega ∈ isoPlus icoFinset :=
    mem_isoPlus_iff.mpr ⟨⟨paperOmega, rfl⟩, permOfU_mem_icoFinset_of_half
      (by rw [actU_paperOmega_icoV0]; exact icoFun_mem_icoFinset 3)
      (by rw [actU_paperOmega_icoV1]; exact icoFun_mem_icoFinset 10)
      (by rw [actU_paperOmega_icoV2]; exact icoFun_mem_icoFinset 1)
      (by rw [actU_paperOmega_icoV3]; exact icoFun_mem_icoFinset 5)
      (by rw [actU_paperOmega_icoV4]; exact icoFun_mem_icoFinset 8)
      (by rw [actU_paperOmega_icoV5]; exact icoFun_mem_icoFinset 0)⟩
  have hI : permOfU Quaternion.unitI ∈ isoPlus icoFinset :=
    mem_isoPlus_iff.mpr ⟨⟨Quaternion.unitI, rfl⟩, permOfU_mem_icoFinset_of_half
      (by rw [actU_unitI_icoV0]; exact icoFun_mem_icoFinset 1)
      (by rw [actU_unitI_icoV1]; exact icoFun_mem_icoFinset 0)
      (by rw [actU_unitI_icoV2]; exact icoFun_mem_icoFinset 8)
      (by rw [actU_unitI_icoV3]; exact icoFun_mem_icoFinset 4)
      (by rw [actU_unitI_icoV4]; exact icoFun_mem_icoFinset 3)
      (by rw [actU_unitI_icoV5]; exact icoFun_mem_icoFinset 11)⟩
  have hg : permOfU Quaternion.icosahedralGen ∈ isoPlus icoFinset :=
    mem_isoPlus_iff.mpr ⟨⟨Quaternion.icosahedralGen, rfl⟩, permOfU_mem_icoFinset_of_half
      (by rw [actU_icoGen_icoV0]; exact icoFun_mem_icoFinset 0)
      (by rw [actU_icoGen_icoV1]; exact icoFun_mem_icoFinset 2)
      (by rw [actU_icoGen_icoV2]; exact icoFun_mem_icoFinset 3)
      (by rw [actU_icoGen_icoV3]; exact icoFun_mem_icoFinset 4)
      (by rw [actU_icoGen_icoV4]; exact icoFun_mem_icoFinset 5)
      (by rw [actU_icoGen_icoV5]; exact icoFun_mem_icoFinset 1)⟩
  have hT : Quaternion.binaryTetrahedralSubgroup.map permOfU ≤ isoPlus icoFinset := by
    rw [← paperBinaryTetrahedral_eq_binaryTetrahedralSubgroup, paperBinaryTetrahedral_def,
      MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨x, (rfl | rfl), rfl⟩
    exacts [hω, hI]
  rintro _ ⟨q, hq, rfl⟩
  rcases Quaternion.mem_binaryIcosahedralSubgroup_iff.mp hq with ⟨t, ht, k, rfl⟩
  rw [map_mul, map_pow]
  exact mul_mem (hT (Subgroup.mem_map_of_mem permOfU ht)) (pow_mem hg (k : ℕ))

private lemma binaryIcosahedral_trans :
    ∀ x ∈ icoFinset, ∃ k ∈ Quaternion.binaryIcosahedralSubgroup.map permOfU, k icoV0 = x := by
  have hω_mem : paperOmega ∈ Quaternion.binaryIcosahedralSubgroup :=
    Quaternion.binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup <| by
      rw [← paperBinaryTetrahedral_eq_binaryTetrahedralSubgroup, paperBinaryTetrahedral_def]
      exact Subgroup.subset_closure (Set.mem_insert _ _)
  have hI_mem : Quaternion.unitI ∈ Quaternion.binaryIcosahedralSubgroup :=
    Quaternion.binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup <| by
      rw [← paperBinaryTetrahedral_eq_binaryTetrahedralSubgroup, paperBinaryTetrahedral_def]
      exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hg_mem : Quaternion.icosahedralGen ∈ Quaternion.binaryIcosahedralSubgroup :=
    Quaternion.icosahedralGen_mem_binaryIcosahedralSubgroup
  let negEl : unitary ℍ[ℝ] := paperOmega * Quaternion.unitI * paperOmega⁻¹
  have hneg_mem : negEl ∈ Quaternion.binaryIcosahedralSubgroup :=
    mul_mem (mul_mem hω_mem hI_mem) (inv_mem hω_mem)
  have hneg_act : actU negEl icoV0 = negS icoV0 := by
    have hω_inv : actU paperOmega⁻¹ icoV0 = icoV5 := by
      calc actU paperOmega⁻¹ icoV0 = actU paperOmega⁻¹ (actU paperOmega icoV5) := by
            rw [actU_paperOmega_icoV5]
        _ = icoV5 := by rw [← actU_mul, inv_mul_cancel, actU_one]
    dsimp [negEl]
    rw [actU_mul, actU_mul, hω_inv, actU_unitI_icoV5, actU_negS, actU_paperOmega_icoV5]
  have hpos : ∀ i : Fin 6, ∃ g ∈ Quaternion.binaryIcosahedralSubgroup,
      actU g icoV0 = icoFun ⟨i.1, by omega⟩ := fun i ↦ by
    fin_cases i
    · exact ⟨1, one_mem _, actU_one icoV0⟩
    · exact ⟨Quaternion.unitI, hI_mem, actU_unitI_icoV0⟩
    · exact ⟨Quaternion.icosahedralGen * Quaternion.unitI, mul_mem hg_mem hI_mem,
        by rw [actU_mul, actU_unitI_icoV0, actU_icoGen_icoV1]; rfl⟩
    · exact ⟨paperOmega, hω_mem, actU_paperOmega_icoV0⟩
    · exact ⟨Quaternion.unitI * paperOmega, mul_mem hI_mem hω_mem,
        by rw [actU_mul, actU_paperOmega_icoV0, actU_unitI_icoV3]; rfl⟩
    · exact ⟨paperOmega * paperOmega, mul_mem hω_mem hω_mem,
        by rw [actU_mul, actU_paperOmega_icoV0, actU_paperOmega_icoV3]; rfl⟩
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨i, -, rfl⟩
  by_cases hi : i.1 < 6
  · obtain ⟨g, hg, hgx⟩ := hpos ⟨i.1, hi⟩
    exact ⟨permOfU g, Subgroup.mem_map_of_mem permOfU hg, by simpa [permOfU_apply] using hgx⟩
  · obtain ⟨g, hg, hgx⟩ := hpos ⟨i.1 - 6, by omega⟩
    refine ⟨permOfU (g * negEl), Subgroup.mem_map_of_mem permOfU (mul_mem hg hneg_mem), ?_⟩
    rw [permOfU_apply, actU_mul, hneg_act, actU_negS, hgx]
    fin_cases i <;> dsimp only at hi ⊢ <;> first | (exfalso; omega) | rfl

private lemma inner_icoV0_icoV1 : ⟪icoV0.1, icoV1.1⟫ = 1 / Real.sqrt 5 := by
  rw [icoV0, icoV1, inner_unitVec]; linarith [icoB_sq_sub_icoA_sq]

private lemma isoPlus_icoFinset_finite_and_card_le :
    Finite (isoPlus icoFinset) ∧ Nat.card (isoPlus icoFinset) ≤ 60 := by
  classical
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5_gt1 : 1 < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), h5_pos]
  have hinv_pos : 0 < 1 / Real.sqrt 5 := div_pos one_pos h5_pos
  have hinv_lt1 : 1 / Real.sqrt 5 < 1 := (div_lt_one h5_pos).mpr h5_gt1
  obtain ⟨hfin, hle⟩ := card_isoPlus_le icoFinset binaryIcosahedral_map_permOfU_le_isoPlus
    icoV0 icoV1 (icoFun_mem_icoFinset 0) (icoFun_mem_icoFinset 1)
    (by linarith [inner_icoV0_icoV1, hinv_pos]) (by linarith [inner_icoV0_icoV1, hinv_lt1])
    binaryIcosahedral_trans
  refine ⟨hfin, ?_⟩
  have hN_card : (icoFinset.filter (fun y ↦ ⟪icoV0.1, y.1⟫ = 1 / Real.sqrt 5)).card = 5 := by
    have hin1 := inner_icoV0_icoV1
    have h25 : ⟪icoV0.1, icoV2.1⟫ = 1 / Real.sqrt 5 ∧ ⟪icoV0.1, icoV3.1⟫ = 1 / Real.sqrt 5 ∧
        ⟪icoV0.1, icoV4.1⟫ = 1 / Real.sqrt 5 ∧ ⟪icoV0.1, icoV5.1⟫ = 1 / Real.sqrt 5 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (
        dsimp only [icoV0, icoV2, icoV3, icoV4, icoV5]
        rw [inner_unitVec]; linarith [icoA_mul_icoB])
    have hfilt : (Finset.univ : Finset (Fin 12)).filter
        (fun i ↦ ⟪icoV0.1, (icoFun i).1⟫ = 1 / Real.sqrt 5) = {1, 2, 3, 4, 5} := by
      ext i
      have h0ne : ¬ ((1 : ℝ) = (Real.sqrt 5)⁻¹) := by rw [← one_div]; exact hinv_lt1.ne'
      have h6ne : ¬ ((-1 : ℝ) = (Real.sqrt 5)⁻¹) := by rw [← one_div]; linarith
      have hnne : ¬ (-(Real.sqrt 5)⁻¹ = (Real.sqrt 5)⁻¹) := by rw [← one_div]; linarith
      fin_cases i <;> simp [icoFun, icoV0.2, hin1, h25.1, h25.2.1, h25.2.2.1, h25.2.2.2,
        inner_neg_right, h0ne, h6ne, hnne]
    rw [show icoFinset.filter (fun y ↦ ⟪icoV0.1, y.1⟫ = 1 / Real.sqrt 5) =
        ((Finset.univ : Finset (Fin 12)).filter
          (fun i ↦ ⟪icoV0.1, (icoFun i).1⟫ = 1 / Real.sqrt 5)).map
          ⟨icoFun, icoFun_injective⟩ from by
      ext y; simp only [icoFinset, Finset.mem_filter, Finset.mem_map, Finset.mem_univ,
        Function.Embedding.coeFn_mk, true_and]
      exact ⟨fun ⟨⟨a, ha⟩, hy⟩ ↦ ⟨a, ha ▸ hy, ha⟩, fun ⟨a, ha, hy⟩ ↦ ⟨⟨a, hy⟩, hy ▸ ha⟩⟩,
      Finset.card_map, hfilt]
    decide
  rw [inner_icoV0_icoV1, icoFinset_card, hN_card] at hle; exact hle

/-! ### Orbit geometry for a 12-point orbit with order-5 stabilizers -/

private lemma icosahedral_orbit_structure (G : Subgroup (unitary ℍ[ℝ])) [Finite G]
    (hnoncomm : ¬ IsMulCommutative G) {p : Sphere2}
    (horb_fin : Finite (MulAction.orbit (G.map permOfU) p))
    (horb : Nat.card (MulAction.orbit (G.map permOfU) p) = 12)
    (hstab : Nat.card (MulAction.stabilizer (G.map permOfU) p) = 5) :
    ∃ (q : Sphere2) (gσ : unitary ℍ[ℝ]),
      gσ ∈ G ∧ actU gσ p = p ∧ permOfU (gσ ^ 5) = 1 ∧ ⟪p.1, q.1⟫ = 1 / Real.sqrt 5 ∧
      ∀ y ∈ MulAction.orbit (G.map permOfU) p,
        y = p ∨ y = negS p ∨
        (∃ k : Fin 5, y = actU (gσ ^ (k : ℕ)) q) ∨
        (∃ k : Fin 5, y = negS (actU (gσ ^ (k : ℕ)) q)) := by
  classical
  let K := G.map permOfU
  have _ : Finite K :=
    Finite.of_surjective (permOfU.subgroupMap G) (permOfU.subgroupMap_surjective G)
  have _ : Finite (MulAction.stabilizer K p) := Subgroup.instFiniteSubtypeMem _
  let _ : Fintype (MulAction.orbit K p) := Fintype.ofFinite _
  let O_fin : Finset Sphere2 := (MulAction.orbit K p).toFinset
  have hO_card : O_fin.card = 12 := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact horb
  have hp_mem : p ∈ O_fin := mem_orbit_finset_iff.mpr (MulAction.mem_orbit_self p)
  have hO_inv : ∀ k ∈ K, ∀ x ∈ O_fin, k x ∈ O_fin := fun k hk x hx ↦ by
    rw [mem_orbit_finset_iff] at hx ⊢; rcases hx with ⟨k₀, hk₀⟩
    exact ⟨⟨k, hk⟩ * k₀, by change k (k₀.1 p) = k x; rw [← hk₀]; rfl⟩
  have hO_sum : ∑ x ∈ O_fin, x.1 = 0 := sum_orbit_eq_zero_of_invariant G hnoncomm O_fin hO_inv
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨σ, hσ_ord⟩ :=
    exists_prime_orderOf_dvd_card' (G := MulAction.stabilizer K p) 5 (by dsimp [K]; rw [hstab])
  have hσ_pow5 : σ ^ 5 = 1 := by rw [← hσ_ord, pow_orderOf_eq_one]
  have hσ5_id : σ.1.1 ^ 5 = 1 := by
    simpa using congrArg (fun k : MulAction.stabilizer K p ↦ k.1.1) hσ_pow5
  have hσ_pow_mod : ∀ n : ℕ, σ.1.1 ^ n = σ.1.1 ^ (n % 5) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, hσ5_id, one_pow, one_mul]
  rcases σ.1.2 with ⟨gσ, hgσ, hgσ_eq⟩
  have hgσ_fix : actU gσ p = p := by
    have hp' := σ.2; change σ.1.1 p = p at hp'; rwa [← hgσ_eq, permOfU_apply] at hp'
  have hσ_pow_act : ∀ n : ℕ, ∀ x : Sphere2, (σ.1.1 ^ n) x = actU (gσ ^ n) x := fun n x ↦ by
    rw [← hgσ_eq, ← map_pow, permOfU_apply]
  have hσ_pow_ne1 : ∀ n : ℕ, 1 ≤ n → n < 5 → σ.1.1 ^ n ≠ 1 := fun n h1 h5 hEq ↦ by
    have hpow : σ ^ n = 1 := Subtype.ext (Subtype.ext hEq)
    have hdvd : 5 ∣ n := hσ_ord ▸ orderOf_dvd_of_pow_eq_one hpow
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hσ_pow_fix : ∀ n : ℕ, 1 ≤ n → n < 5 →
      ∀ x : Sphere2, (σ.1.1 ^ n) x = x ↔ x = p ∨ x = negS p := fun n h1 h5 x ↦ by
    have hgne : permOfU (gσ ^ n) ≠ 1 := by
      rw [map_pow, hgσ_eq]; exact hσ_pow_ne1 n h1 h5
    obtain ⟨u, hu⟩ := exists_axis_fixedBy_iff (gσ ^ n) hgne
    have hpu : p = u ∨ p = negS u := (hu p).mp (rotComplex_pow_of_fix hgσ_fix n).1
    have hset : ∀ v, v = u ∨ v = negS u ↔ v = p ∨ v = negS p := fun v ↦ by
      rcases hpu with rfl | rfl
      · rfl
      · simp [negS_invol, or_comm]
    rw [hσ_pow_act n x, hu x, hset x]
  have hσ_pow_inj : ∀ x : Sphere2, x ≠ p → x ≠ negS p →
      Function.Injective (fun k : Fin 5 ↦ (σ.1.1 ^ (k : ℕ)) x) := fun x hxp hxn a b hab ↦ by
    by_contra hne
    have hstep : ∀ {i j : Fin 5}, i.1 < j.1 →
        (σ.1.1 ^ (i : ℕ)) x = (σ.1.1 ^ (j : ℕ)) x → False := by
      intro i j hij hEq
      have hfix : (σ.1.1 ^ (j.1 - i.1)) x = x := by
        apply (σ.1.1 ^ (i : ℕ)).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le]; exact hEq.symm
      rcases (hσ_pow_fix (j.1 - i.1) (by omega) (by omega) x).mp hfix with h | h
      · exact hxp h
      · exact hxn h
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hstep hlt hab
    · exact hstep hgt hab.symm
  have hnp_mem : negS p ∈ O_fin := by
    by_contra hnp
    let T : Finset Sphere2 := O_fin.erase p
    have hT_card : T.card = 11 := by rw [Finset.card_erase_of_mem hp_mem, hO_card]
    have hT_pres : ∀ n : ℕ, ∀ x : T, (σ.1.1 ^ n) x.1 ∈ T := fun n x ↦ by
      refine Finset.mem_erase.mpr ⟨fun hp_eq ↦ ?_,
        hO_inv _ (pow_mem σ.1.2 n) x.1 (Finset.erase_subset _ _ x.2)⟩
      have hx_eq : x.1 = p := (σ.1.1 ^ n).injective <| by
        rw [hp_eq, hσ_pow_act n p, (rotComplex_pow_of_fix hgσ_fix n).1]
      exact (Finset.mem_erase.mp x.2).1 hx_eq
    let _ : MulAction (Multiplicative (ZMod 5)) T :=
      { smul := fun g x ↦ ⟨(σ.1.1 ^ (Multiplicative.toAdd g).val) x.1, hT_pres _ x⟩
        one_smul := fun x ↦ Subtype.ext <| by
          change (σ.1.1 ^ (0 : ZMod 5).val) x.1 = x.1; simp
        mul_smul := fun g₁ g₂ x ↦ Subtype.ext <| by
          change (σ.1.1 ^ ((Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂).val)) x.1 =
            (σ.1.1 ^ (Multiplicative.toAdd g₁).val) ((σ.1.1 ^ (Multiplicative.toAdd g₂).val) x.1)
          rw [ZMod.val_add, ← hσ_pow_mod, pow_add, Equiv.Perm.mul_apply] }
    have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (G := Multiplicative (ZMod 5)) (X := T)
    have hfix1 : Fintype.card (MulAction.fixedBy T (1 : Multiplicative (ZMod 5))) = 11 := by
      let e : MulAction.fixedBy T (1 : Multiplicative (ZMod 5)) ≃ T :=
        { toFun := fun x ↦ x.1, invFun := fun x ↦ ⟨x, MulAction.mem_fixedBy.mpr (one_smul _ x)⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr e, Fintype.card_coe, hT_card]
    have hfix_ne : ∀ g : Multiplicative (ZMod 5), g ≠ 1 →
        Fintype.card (MulAction.fixedBy T g) = 0 := fun g hg ↦ by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun x ↦ ?_⟩
      have hv_ne : (Multiplicative.toAdd g).val ≠ 0 := fun h0 ↦ hg <| by
        apply Multiplicative.toAdd.injective; simpa using (ZMod.val_eq_zero _).mp h0
      have hfx : (σ.1.1 ^ (Multiplicative.toAdd g).val) x.1.1 = x.1.1 :=
        congrArg (fun y : T ↦ y.1) x.2
      rcases (hσ_pow_fix (Multiplicative.toAdd g).val (by omega)
          (ZMod.val_lt _) x.1.1).mp hfx with h | h
      · exact (Finset.mem_erase.mp x.1.2).1 h
      · exact hnp (h ▸ Finset.erase_subset _ _ x.1.2)
    have hsplit : ∑ g : Multiplicative (ZMod 5), Fintype.card (MulAction.fixedBy T g) = 11 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Multiplicative (ZMod 5))),
        hfix1, Finset.sum_eq_zero fun g hg ↦ hfix_ne g (Finset.ne_of_mem_erase hg), add_zero]
    rw [hsplit, Fintype.card_congr Multiplicative.toAdd, ZMod.card] at hburn; omega
  have hO_neg : ∀ x ∈ O_fin, negS x ∈ O_fin := fun x hx ↦ by
    rcases mem_orbit_finset_iff.mp hx with ⟨⟨k, g, hg, rfl⟩, hgp⟩
    have hmem := hO_inv (permOfU g) (Subgroup.mem_map_of_mem permOfU hg) (negS p) hnp_mem
    rwa [permOfU_apply, actU_negS, ← permOfU_apply, show permOfU g p = x from hgp] at hmem
  let S : Finset Sphere2 := (O_fin.erase p).erase (negS p)
  have hS_card : S.card = 10 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨negS_ne_self p, hnp_mem⟩),
      Finset.card_erase_of_mem hp_mem, hO_card]
  have hσ_orbit_sub : ∀ x ∈ S,
      Finset.univ.image (fun k : Fin 5 ↦ (σ.1.1 ^ (k : ℕ)) x) ⊆ S := fun x hx y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨k, -, rfl⟩
    have hxO : x ∈ O_fin := Finset.erase_subset _ _ (Finset.erase_subset _ _ hx)
    have hxp : x ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hxn : x ≠ negS p := (Finset.mem_erase.mp hx).1
    refine Finset.mem_erase.mpr ⟨fun h ↦ hxn ?_,
      Finset.mem_erase.mpr ⟨fun h ↦ hxp ?_, hO_inv _ (pow_mem σ.1.2 k) x hxO⟩⟩
    · exact (σ.1.1 ^ (k : ℕ)).injective <| by
        rw [h, hσ_pow_act, actU_negS, (rotComplex_pow_of_fix hgσ_fix k).1]
    · exact (σ.1.1 ^ (k : ℕ)).injective <| by
        rw [h, hσ_pow_act, (rotComplex_pow_of_fix hgσ_fix k).1]
  obtain ⟨q₀, hq₀S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hq₀O : q₀ ∈ O_fin := Finset.erase_subset _ _ (Finset.erase_subset _ _ hq₀S)
  have hq₀p : q₀ ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hq₀S).2).1
  have hq₀n : q₀ ≠ negS p := (Finset.mem_erase.mp hq₀S).1
  let A : Finset Sphere2 := Finset.univ.image (fun k : Fin 5 ↦ (σ.1.1 ^ (k : ℕ)) q₀)
  have hA_sub : A ⊆ S := hσ_orbit_sub q₀ hq₀S
  have hA_card : A.card = 5 := by
    rw [Finset.card_image_of_injective _ (hσ_pow_inj q₀ hq₀p hq₀n), Finset.card_fin]
  obtain ⟨r₀, hr₀⟩ : (S \ A).Nonempty := Finset.nonempty_of_ne_empty fun hemp ↦ by
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
  have hr₀S : r₀ ∈ S := (Finset.mem_sdiff.mp hr₀).1
  have hr₀nA : r₀ ∉ A := (Finset.mem_sdiff.mp hr₀).2
  have hr₀p : r₀ ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr₀S).2).1
  have hr₀n : r₀ ≠ negS p := (Finset.mem_erase.mp hr₀S).1
  let B : Finset Sphere2 := Finset.univ.image (fun k : Fin 5 ↦ (σ.1.1 ^ (k : ℕ)) r₀)
  have hB_sub : B ⊆ S := hσ_orbit_sub r₀ hr₀S
  have hB_card : B.card = 5 := by
    rw [Finset.card_image_of_injective _ (hσ_pow_inj r₀ hr₀p hr₀n), Finset.card_fin]
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hyA hyB
    rcases Finset.mem_image.mp hyA with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hyB with ⟨j, -, hij⟩
    refine hr₀nA (Finset.mem_image.mpr
      ⟨⟨(i.1 + (5 - j.1)) % 5, Nat.mod_lt _ (by decide)⟩, Finset.mem_univ _, ?_⟩)
    calc (σ.1.1 ^ ((i.1 + (5 - j.1)) % 5)) q₀ = (σ.1.1 ^ (5 - j.1 + i.1)) q₀ := by
          rw [← hσ_pow_mod, Nat.add_comm]
      _ = (σ.1.1 ^ (5 - j.1)) ((σ.1.1 ^ (i : ℕ)) q₀) := by rw [pow_add, Equiv.Perm.mul_apply]
      _ = (σ.1.1 ^ (5 - j.1)) ((σ.1.1 ^ (j : ℕ)) r₀) := by rw [hij]
      _ = (σ.1.1 ^ (5 - j.1 + j.1)) r₀ := by rw [← Equiv.Perm.mul_apply, ← pow_add]
      _ = r₀ := by rw [Nat.sub_add_cancel j.2.le, hσ5_id, Equiv.Perm.one_apply]
  have hS_eq : A ∪ B = S :=
    Finset.eq_of_subset_of_card_le (Finset.union_subset hA_sub hB_sub)
      (by rw [Finset.card_union_of_disjoint hAB_disj, hA_card, hB_card, hS_card])
  set α : ℝ := ⟪p.1, q₀.1⟫
  set β : ℝ := ⟪p.1, r₀.1⟫
  have hpin_A : ∀ y ∈ A, ⟪p.1, y.1⟫ = α := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨k, -, rfl⟩
    rw [hσ_pow_act, ← (rotComplex_pow_of_fix hgσ_fix k).1]; exact inner_actU (gσ ^ (k : ℕ)) p q₀
  have hpin_B : ∀ y ∈ B, ⟪p.1, y.1⟫ = β := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨k, -, rfl⟩
    rw [hσ_pow_act, ← (rotComplex_pow_of_fix hgσ_fix k).1]; exact inner_actU (gσ ^ (k : ℕ)) p r₀
  have hβ_eq : β = -α := by
    have hO_ins : O_fin = insert p (insert (negS p) (A ∪ B)) := by
      rw [hS_eq, Finset.insert_erase (Finset.mem_erase.mpr ⟨negS_ne_self p, hnp_mem⟩),
        Finset.insert_erase hp_mem]
    have hp_nin : p ∉ insert (negS p) (A ∪ B) := by
      rw [hS_eq, Finset.mem_insert, not_or]
      exact ⟨(negS_ne_self p).symm, fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl⟩
    have hnp_nin : negS p ∉ A ∪ B := by
      rw [hS_eq]; exact fun h ↦ (Finset.mem_erase.mp h).1 rfl
    have hs := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ⟪p.1, v⟫) hO_sum
    rw [inner_zero_right, inner_sum, hO_ins, Finset.sum_insert hp_nin, Finset.sum_insert hnp_nin,
      Finset.sum_union hAB_disj, real_inner_self_eq_norm_sq, p.2, one_pow, coe_negS,
      inner_neg_right, real_inner_self_eq_norm_sq, p.2, one_pow,
      Finset.sum_congr rfl hpin_A, Finset.sum_congr rfl hpin_B,
      Finset.sum_const, Finset.sum_const, hA_card, hB_card, nsmul_eq_mul, nsmul_eq_mul] at hs
    push_cast at hs; linarith only [hs]
  have hα_bounds := inner_lt_one_and_gt_neg_one hq₀p hq₀n
  have h1α : 0 < 1 - α ^ 2 := by nlinarith only [hα_bounds.1, hα_bounds.2]
  have hpin_S : ∀ y ∈ S, ⟪p.1, y.1⟫ = α ∨ ⟪p.1, y.1⟫ = -α := fun y hy ↦ by
    rw [← hS_eq, Finset.mem_union] at hy
    rcases hy with hyA | hyB
    · exact Or.inl (hpin_A y hyA)
    · exact Or.inr ((hpin_B y hyB).trans hβ_eq)
  have hqin_O : ∀ y ∈ O_fin, y ≠ q₀ → y ≠ negS q₀ → ⟪q₀.1, y.1⟫ = α ∨ ⟪q₀.1, y.1⟫ = -α := by
    intro y hy hyq hynq
    rcases mem_orbit_finset_iff.mp hq₀O with ⟨⟨kq, gq, hgq, rfl⟩, hgp⟩
    have hq_eq : actU gq p = q₀ := by rw [← permOfU_apply]; exact hgp
    let y' := actU gq⁻¹ y
    have hy'O : y' ∈ O_fin := by
      have hm := hO_inv (permOfU gq)⁻¹ (inv_mem (Subgroup.mem_map_of_mem permOfU hgq)) y hy
      rwa [← map_inv, permOfU_apply] at hm
    have hy'p : y' ≠ p := fun h ↦ hyq <| by
      calc y = actU gq y' := by dsimp [y']; rw [← actU_mul, mul_inv_cancel, actU_one]
        _ = q₀ := by rw [h, hq_eq]
    have hy'n : y' ≠ negS p := fun h ↦ hynq <| by
      calc y = actU gq y' := by dsimp [y']; rw [← actU_mul, mul_inv_cancel, actU_one]
        _ = negS q₀ := by rw [h, actU_negS, hq_eq]
    have hinner_eq : ⟪q₀.1, y.1⟫ = ⟪p.1, y'.1⟫ := by
      calc ⟪q₀.1, y.1⟫ = ⟪(actU gq p).1, (actU gq y').1⟫ := by
            rw [hq_eq]; dsimp [y']; rw [← actU_mul, mul_inv_cancel, actU_one]
        _ = ⟪p.1, y'.1⟫ := inner_actU gq p y'
    rw [hinner_eq]
    exact hpin_S y' (Finset.mem_erase.mpr ⟨hy'n, Finset.mem_erase.mpr ⟨hy'p, hy'O⟩⟩)
  let ζ := (rotComplex p (gσ : ℍ[ℝ])) ^ 2
  have hζ_ns : Complex.normSq ζ = 1 := by rw [map_pow, normSq_rotComplex hgσ_fix, one_pow]
  have hrot1 : rotComplex p (1 : ℍ[ℝ]) = 1 := by rw [rotComplex_def]; apply Complex.ext <;> simp
  have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ hσ_pow_ne1 1 (by omega) (by omega) <| by
    rw [pow_one, ← hgσ_eq]
    exact ((rotComplex_sq_eq_iff hgσ_fix (actU_one p)).mp (by
      rw [OneMemClass.coe_one, hrot1, one_pow]; exact h1)).trans (map_one permOfU)
  have hζ_pow5 : ζ ^ 5 = 1 := by
    have h5 := (rotComplex_sq_eq_iff (rotComplex_pow_of_fix hgσ_fix 5).1 (actU_one p)).mpr
      (by rw [map_pow, hgσ_eq, hσ5_id, map_one])
    rw [(rotComplex_pow_of_fix hgσ_fix 5).2, OneMemClass.coe_one, hrot1, one_pow] at h5
    simpa [ζ, ← pow_mul, mul_comm] using h5
  obtain ⟨hζ_sum, hζ_ne⟩ := fifth_root_re_sum_and_ne hζ_ns hζ_pow5 hζ_ne1
  have hy1_mem : σ.1.1 q₀ ∈ A := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
  have hy2_mem : (σ.1.1 ^ 2) q₀ ∈ A := Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
  have hpow_ne_neg : ∀ k : Fin 5, k ≠ 0 → (σ.1.1 ^ (k : ℕ)) q₀ ≠ negS q₀ := fun k hk heq ↦ by
    have h2 : (σ.1.1 ^ ((2 * k.1) % 5)) q₀ = q₀ := by
      rw [← hσ_pow_mod, two_mul, pow_add, Equiv.Perm.mul_apply, heq, hσ_pow_act, actU_negS,
        ← hσ_pow_act, heq, negS_invol]
    have h0 : (⟨(2 * k.1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = 0 :=
      hσ_pow_inj q₀ hq₀p hq₀n (by simpa using h2)
    have hval : (2 * k.1) % 5 = 0 := congrArg Fin.val h0
    exact hk (Fin.ext (by omega))
  have hd1_or : ⟪q₀.1, (σ.1.1 q₀).1⟫ = α ∨ ⟪q₀.1, (σ.1.1 q₀).1⟫ = -α :=
    hqin_O _ (Finset.erase_subset _ _ (Finset.erase_subset _ _ (hA_sub hy1_mem)))
      (by simpa using (hσ_pow_inj q₀ hq₀p hq₀n).ne (by decide : (1 : Fin 5) ≠ 0))
      (by simpa using hpow_ne_neg 1 (by decide))
  have hd2_or : ⟪q₀.1, ((σ.1.1 ^ 2) q₀).1⟫ = α ∨ ⟪q₀.1, ((σ.1.1 ^ 2) q₀).1⟫ = -α :=
    hqin_O _ (Finset.erase_subset _ _ (Finset.erase_subset _ _ (hA_sub hy2_mem)))
      (by simpa using (hσ_pow_inj q₀ hq₀p hq₀n).ne (by decide : (2 : Fin 5) ≠ 0))
      (hpow_ne_neg 2 (by decide))
  have hd1_eq : ⟪q₀.1, (σ.1.1 q₀).1⟫ = α ^ 2 + (1 - α ^ 2) * ζ.re := by
    rw [← hgσ_eq, permOfU_apply]; exact inner_actU_eq_of_fix hgσ_fix q₀
  have hd2_eq : ⟪q₀.1, ((σ.1.1 ^ 2) q₀).1⟫ = α ^ 2 + (1 - α ^ 2) * (ζ ^ 2).re := by
    rw [hσ_pow_act 2 q₀, inner_actU_eq_of_fix (rotComplex_pow_of_fix hgσ_fix 2).1 q₀,
      (rotComplex_pow_of_fix hgσ_fix 2).2]
  have hd_ne : ⟪q₀.1, (σ.1.1 q₀).1⟫ ≠ ⟪q₀.1, ((σ.1.1 ^ 2) q₀).1⟫ := fun h ↦ by
    rw [hd1_eq, hd2_eq] at h
    have hmul : (1 - α ^ 2) * (ζ.re - (ζ ^ 2).re) = 0 := by linarith only [h]
    exact hζ_ne (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h1α.ne'))
  have hd_sum0 : ⟪q₀.1, (σ.1.1 q₀).1⟫ + ⟪q₀.1, ((σ.1.1 ^ 2) q₀).1⟫ = 0 := by
    rcases hd1_or with h1 | h1 <;> rcases hd2_or with h2 | h2
    · exact absurd (h1.trans h2.symm) hd_ne
    · linarith only [h1, h2]
    · linarith only [h1, h2]
    · exact absurd (h1.trans h2.symm) hd_ne
  have hα_sq : α ^ 2 = 1 / 5 := by
    rw [hd1_eq, hd2_eq] at hd_sum0; nlinarith only [hd_sum0, hζ_sum]
  have hB_negA : ∀ y ∈ B, negS y ∈ A := fun y hyB ↦ by
    have hyS : y ∈ S := hB_sub hyB
    have hnyS : negS y ∈ S :=
      Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hyS).2).1
          (by simpa [negS_invol] using congrArg negS h),
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hyS).1
          (by simpa [negS_invol] using congrArg negS h),
          hO_neg _ (Finset.erase_subset _ _ (Finset.erase_subset _ _ hyS))⟩⟩
    rcases Finset.mem_union.mp (hS_eq.symm ▸ hnyS) with hA | hB
    · exact hA
    · exfalso
      have h1 : ⟪p.1, (negS y).1⟫ = α := by
        rw [coe_negS, inner_neg_right, hpin_B y hyB, hβ_eq, neg_neg]
      have h2 : ⟪p.1, (negS y).1⟫ = -α := (hpin_B _ hB).trans hβ_eq
      nlinarith only [hα_sq, h1, h2]
  let q : Sphere2 := if 0 ≤ α then q₀ else negS q₀
  have hqp_in : ⟪p.1, q.1⟫ = 1 / Real.sqrt 5 := by
    have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hinv_pos : 0 < 1 / Real.sqrt 5 := div_pos one_pos h5_pos
    have hrhs_sq : (1 / Real.sqrt 5) ^ 2 = 1 / 5 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    by_cases hα0 : 0 ≤ α
    · simp only [q, hα0, ↓reduceIte]; nlinarith only [hα_sq, hrhs_sq, hα0, hinv_pos]
    · simp only [q, hα0, ↓reduceIte, coe_negS, inner_neg_right]
      have hα_neg : α < 0 := not_le.mp hα0
      nlinarith only [hα_sq, hrhs_sq, hα_neg, hinv_pos]
  refine ⟨q, gσ, hgσ, hgσ_fix, by rw [map_pow, hgσ_eq, hσ5_id], hqp_in, fun y hy ↦ ?_⟩
  have hyO : y ∈ O_fin := mem_orbit_finset_iff.mpr hy
  by_cases hyp : y = p
  · exact Or.inl hyp
  · by_cases hyn : y = negS p
    · exact Or.inr (Or.inl hyn)
    · have hyS : y ∈ A ∪ B := hS_eq.symm ▸
        Finset.mem_erase.mpr ⟨hyn, Finset.mem_erase.mpr ⟨hyp, hyO⟩⟩
      rw [Finset.mem_union] at hyS
      by_cases hα0 : 0 ≤ α
      · simp only [q, hα0, ↓reduceIte]
        rcases hyS with hyA | hyB
        · rcases Finset.mem_image.mp hyA with ⟨k, -, rfl⟩
          exact Or.inr (Or.inr (Or.inl ⟨k, hσ_pow_act k q₀⟩))
        · rcases Finset.mem_image.mp (hB_negA y hyB) with ⟨k, -, hk⟩
          exact Or.inr (Or.inr (Or.inr ⟨k, by rw [← hσ_pow_act, hk, negS_invol]⟩))
      · simp only [q, hα0, ↓reduceIte]
        rcases hyS with hyA | hyB
        · rcases Finset.mem_image.mp hyA with ⟨k, -, rfl⟩
          exact Or.inr (Or.inr (Or.inr ⟨k, by rw [hσ_pow_act, actU_negS, negS_invol]⟩))
        · rcases Finset.mem_image.mp (hB_negA y hyB) with ⟨k, -, hk⟩
          exact Or.inr (Or.inr (Or.inl ⟨k, by rw [actU_negS, ← hσ_pow_act, hk, negS_invol]⟩))

/-- Binary icosahedral classification: every finite nonabelian subgroup `G ≤ unitary ℍ[ℝ]`
whose `SO(3)` image `K = G.map permOfU` has order `60` and admits a `12`-element pole orbit with
`5`-element stabilizers on `S²` is conjugate in `unitary ℍ[ℝ]` to `paperBinaryIcosahedral`. -/
theorem classify_icosahedral (G : Subgroup (unitary ℍ[ℝ])) [Finite G]
    (hnoncomm : ¬ IsMulCommutative G) {p : Sphere2}
    (hK : Nat.card (G.map permOfU) = 60)
    (horb_fin : Finite (MulAction.orbit (G.map permOfU) p))
    (horb : Nat.card (MulAction.orbit (G.map permOfU) p) = 12)
    (hstab : Nat.card (MulAction.stabilizer (G.map permOfU) p) = 5) :
    ∃ c : unitary ℍ[ℝ], G.map (MulAut.conj c).toMonoidHom = paperBinaryIcosahedral := by
  classical
  have hnegG : (-1 : unitary ℍ[ℝ]) ∈ G := neg_one_mem_of_even_range G ⟨30, hK⟩
  let K := G.map permOfU
  let _ : Fintype (MulAction.orbit K p) := Fintype.ofFinite _
  let O_fin : Finset Sphere2 := (MulAction.orbit K p).toFinset
  have hO_card : O_fin.card = 12 := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact horb
  obtain ⟨q, gσ, -, hgσ_fix, hgσ_pow5, hqp_in, hO_decomp⟩ :=
    icosahedral_orbit_structure G hnoncomm horb_fin horb hstab
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_pos : 0 < 1 / Real.sqrt 5 := div_pos one_pos h5_pos
  have hinv_lt1 : 1 / Real.sqrt 5 < 1 := (div_lt_one h5_pos).mpr <| by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), h5_pos]
  obtain ⟨c₁, hc0, hc1⟩ := exists_conj_pair p q icoV0 icoV1
    (hqp_in.trans inner_icoV0_icoV1.symm)
    (by linarith [hqp_in, hinv_pos]) (by linarith [hqp_in, hinv_lt1])
  set G' := G.map (MulAut.conj c₁).toMonoidHom
  set K' := G'.map permOfU
  have hnegG' : (-1 : unitary ℍ[ℝ]) ∈ G' := ⟨-1, hnegG, by simp [MulAut.conj_apply]⟩
  have hK'_card : Nat.card K' = 60 := by
    have heq : K' = K.map (MulAut.conj (permOfU c₁)).toMonoidHom := by
      ext x; simp only [K', K, G', Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨permOfU g, ⟨g, hg, rfl⟩, by rw [map_mul, map_mul, map_inv]⟩
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨c₁ * g * c₁⁻¹, ⟨g, hg, rfl⟩, by rw [map_mul, map_mul, map_inv]⟩
    rw [heq, Nat.card_congr (K.equivMapOfInjective (MulAut.conj (permOfU c₁)).toMonoidHom
      (MulAut.conj (permOfU c₁)).injective).toEquiv.symm, hK]
  let gσ' := c₁ * gσ * c₁⁻¹
  have hgσ'_fix : actU gσ' icoV0 = icoV0 := by
    rw [← hc0, actU_mul, actU_mul, ← actU_mul c₁⁻¹ c₁ p, inv_mul_cancel, actU_one, hgσ_fix]
  have hgσ'_pow5 : permOfU (gσ' ^ 5) = 1 := by
    have hconj5 : gσ' ^ 5 = c₁ * gσ ^ 5 * c₁⁻¹ := by dsimp [gσ']; simp [pow_succ, mul_assoc]
    rw [hconj5, map_mul, map_mul, map_inv, hgσ_pow5, mul_one, mul_inv_cancel]
  let ζ₀ := (rotComplex icoV0 (Quaternion.icosahedralGen : ℍ[ℝ])) ^ 2
  let ζ' := (rotComplex icoV0 (gσ' : ℍ[ℝ])) ^ 2
  have hrot1' : rotComplex icoV0 (1 : ℍ[ℝ]) = 1 := by
    rw [rotComplex_def]; apply Complex.ext <;> simp
  have hζ0_pow5 : ζ₀ ^ 5 = 1 := by
    have h5 := (rotComplex_sq_eq_iff (rotComplex_pow_of_fix actU_icoGen_icoV0 5).1
      (actU_one icoV0)).mpr (by rw [Quaternion.icosahedralGen_pow_five])
    rw [(rotComplex_pow_of_fix actU_icoGen_icoV0 5).2, OneMemClass.coe_one, hrot1', one_pow] at h5
    simpa [ζ₀, ← pow_mul, mul_comm] using h5
  have hζ0_ne1 : ζ₀ ≠ 1 := fun h1 ↦ by
    have hp1 : permOfU Quaternion.icosahedralGen = 1 :=
      ((rotComplex_sq_eq_iff actU_icoGen_icoV0 (actU_one icoV0)).mp (by
        rw [OneMemClass.coe_one, hrot1', one_pow]; exact h1)).trans (map_one permOfU)
    have h12 : icoV2 = icoV1 := by
      calc icoV2 = actU Quaternion.icosahedralGen icoV1 := actU_icoGen_icoV1.symm
        _ = permOfU Quaternion.icosahedralGen icoV1 := (permOfU_apply _ _).symm
        _ = icoV1 := by rw [hp1, Equiv.Perm.one_apply]
    exact icoFun_injective.ne (by decide : (2 : Fin 12) ≠ 1) h12
  have hζ'_pow5 : ζ' ^ 5 = 1 := by
    have h5 := (rotComplex_sq_eq_iff (rotComplex_pow_of_fix hgσ'_fix 5).1
      (actU_one icoV0)).mpr (by rw [hgσ'_pow5, map_one])
    rw [(rotComplex_pow_of_fix hgσ'_fix 5).2, OneMemClass.coe_one, hrot1', one_pow] at h5
    simpa [ζ', ← pow_mul, mul_comm] using h5
  obtain ⟨m, -, hm⟩ := (isPrimitiveRoot_five_of_pow_five hζ0_pow5 hζ0_ne1).eq_pow_of_pow_eq_one
    hζ'_pow5
  have hgσ'_perm : permOfU gσ' = permOfU (Quaternion.icosahedralGen ^ m) := by
    refine (rotComplex_sq_eq_iff hgσ'_fix (rotComplex_pow_of_fix actU_icoGen_icoV0 m).1).mp ?_
    rw [(rotComplex_pow_of_fix actU_icoGen_icoV0 m).2]
    change ζ' = (rotComplex icoV0 (Quaternion.icosahedralGen : ℍ[ℝ]) ^ m) ^ 2
    rw [← pow_mul, mul_comm, pow_mul]; exact hm.symm
  have hO'_sub : ∀ k' ∈ K', k' icoV0 ∈ icoFinset := by
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have hg_mem : actU g p ∈ MulAction.orbit K p :=
      ⟨⟨permOfU g, Subgroup.mem_map_of_mem permOfU hg⟩, permOfU_apply g p⟩
    have hact : actU (c₁ * g * c₁⁻¹) icoV0 = actU c₁ (actU g p) := by
      rw [← hc0, actU_mul, actU_mul, ← actU_mul c₁⁻¹ c₁ p, inv_mul_cancel, actU_one]
    have hconj_pow : ∀ k : ℕ, actU c₁ (actU (gσ ^ k) q) =
        actU (Quaternion.icosahedralGen ^ (m * k)) icoV1 := fun k ↦ by
      have hcg : c₁ * gσ ^ k * c₁⁻¹ = gσ' ^ k := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, ← ih]; dsimp [gσ']; group
      rw [← hc1,
        show actU c₁ (actU (gσ ^ k) q) = actU (c₁ * gσ ^ k * c₁⁻¹) (actU c₁ q) by
          rw [actU_mul, actU_mul, ← actU_mul c₁⁻¹ c₁ q, inv_mul_cancel, actU_one],
        hcg, ← permOfU_apply, map_pow, hgσ'_perm, ← map_pow, ← pow_mul, permOfU_apply]
    have hpow_mem : ∀ n : ℕ, actU (Quaternion.icosahedralGen ^ n) icoV1 ∈ icoFinset := fun n ↦ by
      rw [← permOfU_apply]
      exact (mem_isoPlus_iff.mp (binaryIcosahedral_map_permOfU_le_isoPlus
        (Subgroup.mem_map_of_mem permOfU
          (pow_mem Quaternion.icosahedralGen_mem_binaryIcosahedralSubgroup n)))).2
        icoV1 (icoFun_mem_icoFinset 1)
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; rw [permOfU_apply, hact]
    rcases hO_decomp (actU g p) hg_mem with h | h | ⟨k, h⟩ | ⟨k, h⟩
    · rw [h, hc0]; exact icoFun_mem_icoFinset 0
    · rw [h, actU_negS, hc0]; exact icoFun_mem_icoFinset 6
    · rw [h, hconj_pow k]; exact hpow_mem (m * k)
    · rw [h, actU_negS, hconj_pow k]; exact negS_mem_icoFinset (hpow_mem (m * k))
  have hK'_le : K' ≤ isoPlus icoFinset := by
    intro k hk; rw [mem_isoPlus_iff]
    refine ⟨by rcases hk with ⟨g, -, rfl⟩; exact ⟨g, rfl⟩, fun v hv ↦ ?_⟩
    have htr : ∃ h ∈ K', h icoV0 = v := by
      have hO'_card : (icoFinset.filter (fun x ↦ ∃ k' ∈ K', k' icoV0 = x)).card = 12 := by
        have hsub :
            O_fin.image (permOfU c₁) ⊆ icoFinset.filter (fun x ↦ ∃ k' ∈ K', k' icoV0 = x) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          rcases mem_orbit_finset_iff.mp hy with ⟨⟨k₀, hk₀⟩, rfl⟩
          rcases hk₀ with ⟨g₀, hg₀, rfl⟩
          have hk' : permOfU (c₁ * g₀ * c₁⁻¹) ∈ K' := ⟨c₁ * g₀ * c₁⁻¹, ⟨g₀, hg₀, rfl⟩, rfl⟩
          have heq : permOfU (c₁ * g₀ * c₁⁻¹) icoV0 = permOfU c₁ (permOfU g₀ p) := by
            rw [permOfU_apply, permOfU_apply, permOfU_apply, ← hc0, actU_mul, actU_mul,
              ← actU_mul c₁⁻¹ c₁ p, inv_mul_cancel, actU_one]
          have hx_eq : permOfU c₁ ((⟨permOfU g₀, Subgroup.mem_map_of_mem permOfU hg₀⟩ : K) • p) =
              permOfU (c₁ * g₀ * c₁⁻¹) icoV0 := heq.symm
          rw [hx_eq]; exact Finset.mem_filter.mpr ⟨hO'_sub _ hk', _, hk', rfl⟩
        have hle1 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective O_fin (permOfU c₁).injective, hO_card] at hle1
        have hle2 : (icoFinset.filter (fun x ↦ ∃ k' ∈ K', k' icoV0 = x)).card ≤ 12 :=
          (Finset.card_filter_le _ _).trans icoFinset_card.le
        omega
      have heq_f : icoFinset.filter (fun x ↦ ∃ k' ∈ K', k' icoV0 = x) = icoFinset :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hO'_card, icoFinset_card])
      have hv' : v ∈ icoFinset.filter (fun x ↦ ∃ k' ∈ K', k' icoV0 = x) := by rwa [heq_f]
      exact (Finset.mem_filter.mp hv').2
    rcases htr with ⟨h, hhK', rfl⟩; exact hO'_sub (k * h) (K'.mul_mem hk hhK')
  obtain ⟨hiso_fin, hiso_le⟩ := isoPlus_icoFinset_finite_and_card_le
  have _ := hiso_fin
  have hKico_card : Nat.card (Quaternion.binaryIcosahedralSubgroup.map permOfU) = 60 := by
    have h120 := natCard_eq_two_mul_map_permOfU Quaternion.binaryIcosahedralSubgroup
      Quaternion.neg_one_mem_binaryIcosahedralSubgroup
    rw [Quaternion.natCard_binaryIcosahedralSubgroup] at h120; omega
  have hG'_eq : G' = Quaternion.binaryIcosahedralSubgroup :=
    eq_of_map_permOfU_eq hnegG' Quaternion.neg_one_mem_binaryIcosahedralSubgroup <|
      (Subgroup.eq_of_le_of_card_ge hK'_le (by rw [hK'_card]; exact hiso_le)).trans
        (Subgroup.eq_of_le_of_card_ge binaryIcosahedral_map_permOfU_le_isoPlus
          (by rw [hKico_card]; exact hiso_le)).symm
  obtain ⟨c₂, hc₂⟩ := paperBinaryIcosahedral_eq_conj_binaryIcosahedralSubgroup
  refine ⟨c₂ * c₁, ?_⟩
  rw [hc₂, ← hG'_eq]; ext x
  simp only [G', Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨c₁ * g * c₁⁻¹, ⟨g, hg, rfl⟩, by group⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨g, hg, by group⟩

end IcosahedralClassification

end Papers.arxiv_2204_12014
