module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Smeenk, "Geometry of the discrete time
   Euler top and related 3-dimensional birational maps", arXiv:2206.12003 (v1),
   https://arxiv.org/abs/2206.12003. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12003.SquareRootMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperboloid–Cylinder Identifications for the Half-Step Involutions

This module identifies the real hyperboloid–cylinder involutions `ι_{(ν / 2, ±δ)}` at the
half-step shift `ν_i = ν / 2` with the explicit algebraic maps `invHalfA (±δ)` (in Case (a)) and
`invHalfB (±δ)` (in Case (b), using the repaired pencil parameter `lamHalfB`).

All results are proved under standard Lean axioms.

## Source correspondence

Formalizes the geometric hyperboloid–cylinder identifications of Section 4.3 (`\label{Sec:sqrt}`)
of `Masterarbeit.tex` (`arXiv:2206.12003v1`), matching `hypCylInvolution` (Case (a)) and
`hypCylInvolution1` (Case (b)) to `invHalfA` and `invHalfB` for both signs `±√(A B C D)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_12003

open Matrix

/-! ### Algebraic factoring helpers for Case (a) (`ν_i = ν / 2`) -/

private theorem lamHalfA_AB_sum {r0 r1 r2 d0 d1 d2 x0 x1 : ℝ}
    (hr0p : r0 ≠ 0) (hr1p : r1 ≠ 0) (hr2p : r2 ≠ 0) (hr01 : r0 - r1 ≠ 0)
    (hr0 : r0 ^ 2 = 1 - d1 * d2 * x0 ^ 2) (hr1 : r1 ^ 2 = 1 - d0 * d2 * x1 ^ 2) :
    r1 ^ 2 * (r2 + r1) / (r2 * r0 * (r0 - r1)) * (d1 * d2) * x0 ^ 2 +
      -(r1 * (r0 + r2) / (r2 * (r0 - r1))) * (d0 * d2) * x1 ^ 2 =
      -(r1 * (r0 + r1 + r2 + r0 * r1 * r2) / (r2 * r0)) := by
  rw [mul_assoc _ (d1 * d2), show d1 * d2 * x0 ^ 2 = 1 - r0 ^ 2 by linarith,
    mul_assoc _ (d0 * d2), show d0 * d2 * x1 ^ 2 = 1 - r1 ^ 2 by linarith]
  field_simp [hr0p, hr1p, hr2p, hr01]; ring

private theorem lamHalfA_dirVec_eq {A B C S r0 r1 r2 d0 d1 : ℝ} {x : Fin 3 → ℝ}
    (hr0p : r0 ≠ 0) (hr2p : r2 ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (hC : C = -(r1 ^ 2 / r2 ^ 2) * (d0 * d1))
    (hSA : S / A = d0 * r1 * (r0 + r2) / r2 ^ 2)
    (hSB : S / B = -d1 * r1 ^ 2 * (r2 + r1) / (r2 ^ 2 * r0))
    (hAB : A * x 0 ^ 2 + B * x 1 ^ 2 = -(r1 * (r0 + r1 + r2 + r0 * r1 * r2) / (r2 * r0))) :
    dirVec A B C S x = (A * B * r1 / (r2 ^ 2 * r0)) •
      ![-d0 * r0 * (d1 * r1 * x 0 * x 2 + (r0 + r2) * x 1),
        -d1 * r1 * (d0 * r0 * x 1 * x 2 + (r2 + r1) * x 0),
        r2 * (r0 + r1 + r2 + r0 * r1 * r2)] := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, dirVec_zero, Pi.smul_apply, smul_eq_mul, cons_val_zero]
    rw [← mul_div_cancel₀ S hA, hSA, hC]; field_simp [hr0p, hr2p]; ring
  · simp only [Fin.mk_one, Fin.isValue, dirVec_one, Pi.smul_apply, smul_eq_mul, cons_val_one,
      cons_val_zero]
    rw [← mul_div_cancel₀ S hB, hSB, hC]; field_simp [hr0p, hr2p]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, dirVec_two, Pi.smul_apply, smul_eq_mul, cons_val]
    rw [hAB]; field_simp [hr0p, hr2p]

private theorem lamHalfA_cross_dp_u {r0 r1 r2 d0 d1 d2 x0 x1 x2 : ℝ}
    (hr0 : r0 ^ 2 = 1 - d1 * d2 * x0 ^ 2) (hr1 : r1 ^ 2 = 1 - d0 * d2 * x1 ^ 2)
    (hr2 : r2 ^ 2 = 1 - d0 * d1 * x2 ^ 2) :
    crossProduct
      ![-d0 * r0 * (d1 * r1 * x0 * x2 + (r0 + r2) * x1),
        -d1 * r1 * (d0 * r0 * x1 * x2 + (r2 + r1) * x0),
        r2 * (r0 + r1 + r2 + r0 * r1 * r2)]
      ![r0 * ((1 - r1 * r2) * x0 + d0 * x1 * x2),
        r1 * ((1 - r0 * r2) * x1 + d1 * x0 * x2),
        -r2 * ((1 + r0 * r1) * x2 + d2 * x0 * x1)] = 0 := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cross_apply, cons_val_zero, cons_val_one, cons_val,
      Pi.zero_apply]
    linear_combination r1 * r2 * (r0 * (1 + r0 * r1) * x1 * hr2 + (r2 + r1) * x1 * hr0 +
      d1 * r0 * x0 * x2 * hr1)
  · simp only [Fin.mk_one, Fin.isValue, cross_apply, cons_val_zero, cons_val_one, cons_val,
      Pi.zero_apply]
    linear_combination r0 * r2 * (-r1 * (1 + r0 * r1) * x0 * hr2 - (r2 + r0) * x0 * hr1 -
      d0 * r1 * x1 * x2 * hr0)
  · simp only [Fin.reduceFinMk, Fin.isValue, cross_apply, cons_val_zero, cons_val_one, cons_val,
      Pi.zero_apply]
    linear_combination r0 * r1 * (d0 * r2 * x1 ^ 2 * hr0 - d1 * r2 * x0 ^ 2 * hr1 +
      (d0 * r0 * x1 ^ 2 - d1 * r1 * x0 ^ 2) * hr2)

private theorem hypCylInvolution_lamHalfA_core {δ x : Fin 3 → ℝ}
    (h02 : 0 < δ 0 * δ 2) (h12 : δ 1 * δ 2 < 0) (h01 : δ 0 * δ 1 < 0)
    (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF2 : 1 < conservedF2 δ x) (hF3 : 1 < conservedF3 δ x) (hD : 0 < detDenom δ x) :
    let F1 := conservedF1 δ x; let F2 := conservedF2 δ x; let F3 := conservedF3 δ x
    let lam := lamHalfA F1 F3
    let S := (δ 0 * δ 1 * δ 2) * F1 * (1 + Real.sqrt F1) * (1 + Real.sqrt F2) / (Real.sqrt F3 - 1)
    hypCylInvolution (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) S
      (-F2 * δ 1 * δ 2) (δ 0 * δ 1) x = invHalfA δ x := by
  intro F1 F2 F3 lam S
  have ⟨hd0, hd2, hF1_pos, hF2_pos, _, hprod⟩ := conserved_facts_of_pair_signs h12 h01 h1
  have hδ0 : δ 0 ≠ 0 := left_ne_zero_of_mul h02.ne'
  have hδ1 : δ 1 ≠ 0 := left_ne_zero_of_mul h12.ne
  have hδ2 : δ 2 ≠ 0 := right_ne_zero_of_mul h12.ne
  set r0 := Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2)
  set r1 := Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2)
  set r2 := Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)
  have hr0_def : Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) = r0 := rfl
  have hr1_def : Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2) = r1 := rfl
  have hr2_def : Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2) = r2 := rfl
  have hr0p : 0 < r0 := Real.sqrt_pos.2 hd0
  have hr1p : 0 < r1 := Real.sqrt_pos.2 h1
  have hr2p : 0 < r2 := Real.sqrt_pos.2 hd2
  have hr0 : r0 ^ 2 = 1 - δ 1 * δ 2 * x 0 ^ 2 := Real.sq_sqrt hd0.le
  have hr1 : r1 ^ 2 = 1 - δ 0 * δ 2 * x 1 ^ 2 := Real.sq_sqrt h1.le
  have hr2 : r2 ^ 2 = 1 - δ 0 * δ 1 * x 2 ^ 2 := Real.sq_sqrt hd2.le
  have hF1_eq : F1 = r1 ^ 2 / r2 ^ 2 := by simp only [F1, conservedF1_apply]; rw [hr1, hr2]; ring
  have hF2_eq : F2 = r2 ^ 2 / r0 ^ 2 := by simp only [F2, conservedF2_apply]; rw [hr2, hr0]
  have hF3_eq : F3 = r0 ^ 2 / r1 ^ 2 := by simp only [F3, conservedF3_apply]; rw [hr0, hr1]; ring
  have hsF1 : Real.sqrt F1 = r1 / r2 := by
    rw [hF1_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hr1p.le, Real.sqrt_sq hr2p.le]
  have hsF2 : Real.sqrt F2 = r2 / r0 := by
    rw [hF2_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hr2p.le, Real.sqrt_sq hr0p.le]
  have hsF3 : Real.sqrt F3 = r0 / r1 := by
    rw [hF3_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hr0p.le, Real.sqrt_sq hr1p.le]
  have hr0_gt : r1 < r0 := by
    have : 1 < r0 ^ 2 / r1 ^ 2 := hF3_eq ▸ hF3
    rw [one_lt_div (sq_pos_of_pos hr1p)] at this; nlinarith only [this, hr0p, hr1p]
  have hr01_pos : 0 < r0 - r1 := by linarith
  have h1r : 1 - r0 / r1 = -(r0 - r1) / r1 := by field_simp [hr1p.ne']; ring
  have ⟨_, hB_c, _, hD_c⟩ := pencil_lamHalfA_coeffs (δ := δ) hF1_pos hF2_pos hF3 hprod
  have hA_val : pencilA δ lam = r1 ^ 2 * (r2 + r1) / (r2 * r0 * (r0 - r1)) * (δ 1 * δ 2) := by
    rw [pencilA_apply, show lam = lamHalfA F1 F3 from rfl, lamHalfA_apply, hsF1, hsF3, h1r]
    field_simp [hr0p.ne', hr1p.ne', hr2p.ne', hr01_pos.ne']
  have hB_val : pencilB δ F3 lam = -(r1 * (r0 + r2) / (r2 * (r0 - r1))) * (δ 0 * δ 2) := by
    rw [show pencilB δ F3 lam = pencilB δ F3 (lamHalfA F1 F3) from rfl, hB_c, hsF2, hsF3, h1r]
    field_simp [hr0p.ne', hr1p.ne', hr2p.ne', hr01_pos.ne']
  have hC_val : pencilC δ F1 = -(r1 ^ 2 / r2 ^ 2) * (δ 0 * δ 1) := by
    rw [pencilC_apply, hF1_eq]; ring
  have hS_val : S = (δ 0 * δ 1 * δ 2) * r1 ^ 3 * (r2 + r1) * (r0 + r2) /
      (r2 ^ 3 * r0 * (r0 - r1)) := by
    dsimp only [S]; rw [hsF1, hsF2, hsF3, hF1_eq]
    field_simp [hr0p.ne', hr1p.ne', hr2p.ne', hr01_pos.ne']
  have hA_neg : pencilA δ lam < 0 := by
    rw [hA_val]; exact mul_neg_of_pos_of_neg (by positivity) h12
  have hB_neg : pencilB δ F3 lam < 0 := by
    rw [hB_val]; exact mul_neg_of_neg_of_pos (neg_lt_zero.2 (by positivity)) h02
  have hD_pos : 0 < pencilD F1 F3 lam := by
    rw [show pencilD F1 F3 lam = pencilD F1 F3 (lamHalfA F1 F3) from rfl, hD_c, hsF1, hsF2]
    positivity
  have hyC : invHalfA δ x ∈ cylinder2 δ F2 := by
    have ⟨_, hF2', _⟩ := conservedF_invHalfA hd0 h1 hd2 hD.ne'
    have ⟨h0', _, _⟩ := sqrtDET_radicals_pos hd0 h1 hd2 hD
    have h0_inv : 1 - δ 1 * δ 2 * invHalfA δ x 0 ^ 2 ≠ 0 := by
      simpa [invHalfA_zero, sqrtDET_zero] using h0'.ne'
    dsimp only [F2]; rw [← hF2']; exact mem_cylinder2_of_conserved h0_inv
  have hyx2 : invHalfA δ x 2 ≠ x 2 := by
    have hmul := x2_mul_add_pos_of_caseA h02 h12 h1 hF2
    intro heq
    have hneg : x 2 * invHalfA δ x 2 < 0 := by
      rw [invHalfA_two, hr0_def, hr1_def]
      rw [show x 2 * -((x 2 + δ 2 * x 0 * x 1) / (r0 * r1)) =
        -(x 2 * (x 2 + δ 2 * x 0 * x 1)) / (r0 * r1) by ring]
      exact div_neg_of_neg_of_pos (by linarith) (mul_pos hr0p hr1p)
    rw [heq] at hneg; exact not_lt.2 (mul_self_nonneg (x 2)) hneg
  refine caseA_hyp_eq h12 h01 h1 hF2 hA_neg hB_neg hD_pos hyC hyx2 ?_
  have hSA : S / pencilA δ lam = δ 0 * r1 * (r0 + r2) / r2 ^ 2 := by
    rw [hS_val, hA_val]
    field_simp [hr0p.ne', hr1p.ne', hr2p.ne', hr01_pos.ne', hδ1, hδ2]
  have hSB : S / pencilB δ F3 lam = -δ 1 * r1 ^ 2 * (r2 + r1) / (r2 ^ 2 * r0) := by
    rw [hS_val, hB_val]
    field_simp [hr0p.ne', hr1p.ne', hr2p.ne', hr01_pos.ne', hδ0, hδ2]
  have hAB_sum : pencilA δ lam * x 0 ^ 2 + pencilB δ F3 lam * x 1 ^ 2 =
      -(r1 * (r0 + r1 + r2 + r0 * r1 * r2) / (r2 * r0)) := by
    rw [hA_val, hB_val]
    exact lamHalfA_AB_sum hr0p.ne' hr1p.ne' hr2p.ne' hr01_pos.ne' hr0 hr1
  have hdir_eq := lamHalfA_dirVec_eq hr0p.ne' hr2p.ne' hA_neg.ne hB_neg.ne hC_val hSA hSB hAB_sum
  have hu_eq : invHalfA δ x - x = (1 / (r0 * r1 * r2)) •
      ![r0 * ((1 - r1 * r2) * x 0 + δ 0 * x 1 * x 2),
        r1 * ((1 - r0 * r2) * x 1 + δ 1 * x 0 * x 2),
        -r2 * ((1 + r0 * r1) * x 2 + δ 2 * x 0 * x 1)] := by
    ext i; fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.sub_apply,
          invHalfA_zero, invHalfA_one, invHalfA_two, hr0_def, hr1_def, hr2_def, Pi.smul_apply,
          smul_eq_mul, cons_val_zero, cons_val_one, cons_val]
        field_simp [hr0p.ne', hr1p.ne', hr2p.ne']; ring
  rw [hdir_eq, hu_eq, map_smul, map_smul, LinearMap.smul_apply,
    lamHalfA_cross_dp_u hr0 hr1 hr2, smul_zero, smul_zero]

/-- On Case (a) points, the hyperboloid–cylinder involution at `ν_i = ν / 2` with `+√(A B C D)`
simplifies to `invHalfA δ`. -/
theorem hypCylInvolution_lamHalfA_pos {δ x : Fin 3 → ℝ}
    (hδ : HasStandardSigns δ) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF2 : 1 < conservedF2 δ x) (hF3 : 1 < conservedF3 δ x) :
    let lam := lamHalfA (conservedF1 δ x) (conservedF3 δ x)
    let A := pencilA δ lam; let B := pencilB δ (conservedF3 δ x) lam
    let C := pencilC δ (conservedF1 δ x); let D := pencilD (conservedF1 δ x) (conservedF3 δ x) lam
    hypCylInvolution A B C (Real.sqrt (A * B * C * D))
      (-conservedF2 δ x * δ 1 * δ 2) (δ 0 * δ 1) x = invHalfA δ x := by
  intro lam A B C D
  have ⟨h02, h12, h01, _⟩ := pair_signs_of_standardSigns hδ
  have ⟨_, _, hF1_pos, hF2_pos, _, hprod⟩ := conserved_facts_of_pair_signs h12 h01 h1
  rw [sqrt_prod_lamHalfA hδ hF1_pos hF2_pos hF3 hprod]
  exact hypCylInvolution_lamHalfA_core h02 h12 h01 h1 hF2 hF3 (detDenom_pos_of_standardSigns hδ h1)

/-- On Case (a) points, the hyperboloid–cylinder involution at `ν_i = ν / 2` with `-√(A B C D)`
simplifies to `invHalfA (-δ)`. -/
theorem hypCylInvolution_lamHalfA_neg {δ x : Fin 3 → ℝ}
    (hδ : HasStandardSigns δ) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF2 : 1 < conservedF2 δ x) (hF3 : 1 < conservedF3 δ x) :
    let lam := lamHalfA (conservedF1 δ x) (conservedF3 δ x)
    let A := pencilA δ lam; let B := pencilB δ (conservedF3 δ x) lam
    let C := pencilC δ (conservedF1 δ x); let D := pencilD (conservedF1 δ x) (conservedF3 δ x) lam
    hypCylInvolution A B C (-Real.sqrt (A * B * C * D))
      (-conservedF2 δ x * δ 1 * δ 2) (δ 0 * δ 1) x = invHalfA (-δ) x := by
  intro lam A B C D
  have ⟨h02, h12, h01, _⟩ := pair_signs_of_standardSigns hδ
  have ⟨_, _, hF1_pos, hF2_pos, _, hprod⟩ := conserved_facts_of_pair_signs h12 h01 h1
  rw [sqrt_prod_lamHalfA hδ hF1_pos hF2_pos hF3 hprod]
  have hcore := hypCylInvolution_lamHalfA_core (δ := -δ) (x := x)
    (by simpa using h02) (by simpa using h12) (by simpa using h01) (by simpa using h1)
    (by simpa [conservedF2_neg_delta] using hF2) (by simpa [conservedF3_neg_delta] using hF3)
    (detDenom_neg_pos_of_standardSigns hδ h1)
  have hA' : pencilA (-δ) lam = A := by simp [A, pencilA_apply]
  have hB' : pencilB (-δ) (conservedF3 δ x) lam = B := by simp [B, pencilB_apply]
  have hC' : pencilC (-δ) (conservedF1 δ x) = C := by simp [C, pencilC_apply]
  simpa only [conservedF1_neg_delta, conservedF2_neg_delta, conservedF3_neg_delta,
    show lamHalfA (conservedF1 δ x) (conservedF3 δ x) = lam from rfl, hA', hB', hC',
    Pi.neg_apply, neg_mul_neg, neg_mul, mul_neg, neg_neg, neg_div] using hcore

/-! ### Algebraic factoring helpers for Case (b) (`ν_i = ν / 2`) -/

private theorem lamHalfB_BC_sum {r0 r1 r2 d0 d1 d2 x1 x2 : ℝ}
    (hr1p : r1 ≠ 0) (hr2p : r2 ≠ 0) (hr01 : r0 + r1 ≠ 0)
    (hr1 : r1 ^ 2 = 1 - d0 * d2 * x1 ^ 2) (hr2 : r2 ^ 2 = 1 - d0 * d1 * x2 ^ 2) :
    r1 * (r0 + r2) / (r2 * (r0 + r1)) * (d0 * d2) * x1 ^ 2 +
      -(r1 ^ 2 / r2 ^ 2) * (d0 * d1) * x2 ^ 2 =
      r1 * (r2 - r1) * (r0 + r1 + r2 + r0 * r1 * r2) / (r2 ^ 2 * (r0 + r1)) := by
  rw [mul_assoc _ (d0 * d2), show d0 * d2 * x1 ^ 2 = 1 - r1 ^ 2 by linarith,
    mul_assoc _ (d0 * d1), show d0 * d1 * x2 ^ 2 = 1 - r2 ^ 2 by linarith]
  field_simp [hr1p, hr2p, hr01]; ring

private theorem lamHalfB_dirVec1_eq {A B C S r0 r1 r2 d1 d2 : ℝ} {x : Fin 3 → ℝ}
    (hr0p : r0 ≠ 0) (hr2p : r2 ≠ 0) (hr01 : r0 + r1 ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hA : A = r1 ^ 2 * (r2 - r1) / (r2 * r0 * (r0 + r1)) * (d1 * d2))
    (hSB : S / B = d1 * r1 ^ 2 * (r2 - r1) / (r2 ^ 2 * r0))
    (hSC : S / C = -d2 * r1 * (r2 - r1) * (r0 + r2) / (r2 * r0 * (r0 + r1)))
    (hBC : B * x 1 ^ 2 + C * x 2 ^ 2 =
      r1 * (r2 - r1) * (r0 + r1 + r2 + r0 * r1 * r2) / (r2 ^ 2 * (r0 + r1))) :
    dirVec1 A B C S x = (B * C * r1 * (r2 - r1) / (r2 ^ 2 * r0 * (r0 + r1))) •
      ![-r0 * (r0 + r1 + r2 + r0 * r1 * r2),
        d1 * r1 * (d2 * r2 * x 0 * x 1 - (r0 + r1) * x 2),
        d2 * r2 * (d1 * r1 * x 0 * x 2 - (r0 + r2) * x 1)] := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, dirVec1_zero, Pi.smul_apply, smul_eq_mul, cons_val_zero]
    rw [hBC]; field_simp [hr0p, hr2p, hr01]
  · simp only [Fin.mk_one, Fin.isValue, dirVec1_one, Pi.smul_apply, smul_eq_mul, cons_val_one,
      cons_val_zero]
    rw [← mul_div_cancel₀ S hB, hSB, hA]; field_simp [hr0p, hr2p, hr01]
  · simp only [Fin.reduceFinMk, Fin.isValue, dirVec1_two, Pi.smul_apply, smul_eq_mul, cons_val]
    rw [← mul_div_cancel₀ S hC, hSC, hA]; field_simp [hr0p, hr2p, hr01]; ring

private theorem lamHalfB_cross_dp_u {r0 r1 r2 d0 d1 d2 x0 x1 x2 : ℝ}
    (hr0 : r0 ^ 2 = 1 - d1 * d2 * x0 ^ 2) (hr1 : r1 ^ 2 = 1 - d0 * d2 * x1 ^ 2)
    (hr2 : r2 ^ 2 = 1 - d0 * d1 * x2 ^ 2) :
    crossProduct
      ![-r0 * (r0 + r1 + r2 + r0 * r1 * r2),
        d1 * r1 * (d2 * r2 * x0 * x1 - (r0 + r1) * x2),
        d2 * r2 * (d1 * r1 * x0 * x2 - (r0 + r2) * x1)]
      ![-r0 * ((1 + r1 * r2) * x0 - d0 * x1 * x2),
        r1 * ((1 - r0 * r2) * x1 - d1 * x0 * x2),
        r2 * ((1 - r0 * r1) * x2 - d2 * x0 * x1)] = 0 := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cross_apply, cons_val_zero, cons_val_one, cons_val,
      Pi.zero_apply]
    linear_combination r1 * r2 * (-d2 * r0 * x1 ^ 2 * hr2 + d1 * r0 * x2 ^ 2 * hr1 +
      (d1 * r1 * x2 ^ 2 - d2 * r2 * x1 ^ 2) * hr0)
  · simp only [Fin.mk_one, Fin.isValue, cross_apply, cons_val_zero, cons_val_one, cons_val,
      Pi.zero_apply]
    linear_combination r0 * r2 * (-r1 * (1 + r1 * r2) * x2 * hr0 - (r0 + r2) * x2 * hr1 +
      d2 * r1 * x0 * x1 * hr2)
  · simp only [Fin.reduceFinMk, Fin.isValue, cross_apply, cons_val_zero, cons_val_one, cons_val,
      Pi.zero_apply]
    linear_combination r0 * r1 * (r2 * (1 + r1 * r2) * x1 * hr0 + (r0 + r1) * x1 * hr2 -
      d1 * r2 * x0 * x2 * hr1)

private theorem hypCylInvolution1_lamHalfB_core {δ x : Fin 3 → ℝ}
    (h02 : 0 < δ 0 * δ 2) (h12 : δ 1 * δ 2 < 0) (h01 : δ 0 * δ 1 < 0)
    (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF1 : conservedF1 δ x < 1) (hF2 : conservedF2 δ x < 1) (hD : 0 < detDenom (-δ) x) :
    let F1 := conservedF1 δ x; let F2 := conservedF2 δ x; let F3 := conservedF3 δ x
    let lam := lamHalfB F1 F3
    let S := (δ 0 * δ 1 * δ 2) * F1 * (1 - Real.sqrt F1) * (1 + Real.sqrt F2) / (1 + Real.sqrt F3)
    hypCylInvolution1 (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) S
      (-F2 * δ 1 * δ 2) (δ 0 * δ 1) x = invHalfB δ x := by
  intro F1 F2 F3 lam S
  have ⟨hd0, hd2, hF1_pos, hF2_pos, _, hprod⟩ := conserved_facts_of_pair_signs h12 h01 h1
  have hδ0 : δ 0 ≠ 0 := left_ne_zero_of_mul h02.ne'
  have hδ1 : δ 1 ≠ 0 := left_ne_zero_of_mul h12.ne
  have hδ2 : δ 2 ≠ 0 := right_ne_zero_of_mul h12.ne
  set r0 := Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2)
  set r1 := Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2)
  set r2 := Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)
  have hr0_def : Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) = r0 := rfl
  have hr1_def : Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2) = r1 := rfl
  have hr2_def : Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2) = r2 := rfl
  have hr0p : 0 < r0 := Real.sqrt_pos.2 hd0
  have hr1p : 0 < r1 := Real.sqrt_pos.2 h1
  have hr2p : 0 < r2 := Real.sqrt_pos.2 hd2
  have hr0 : r0 ^ 2 = 1 - δ 1 * δ 2 * x 0 ^ 2 := Real.sq_sqrt hd0.le
  have hr1 : r1 ^ 2 = 1 - δ 0 * δ 2 * x 1 ^ 2 := Real.sq_sqrt h1.le
  have hr2 : r2 ^ 2 = 1 - δ 0 * δ 1 * x 2 ^ 2 := Real.sq_sqrt hd2.le
  have hF1_eq : F1 = r1 ^ 2 / r2 ^ 2 := by simp only [F1, conservedF1_apply]; rw [hr1, hr2]; ring
  have hF2_eq : F2 = r2 ^ 2 / r0 ^ 2 := by simp only [F2, conservedF2_apply]; rw [hr2, hr0]
  have hF3_eq : F3 = r0 ^ 2 / r1 ^ 2 := by simp only [F3, conservedF3_apply]; rw [hr0, hr1]; ring
  have hsF1 : Real.sqrt F1 = r1 / r2 := by
    rw [hF1_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hr1p.le, Real.sqrt_sq hr2p.le]
  have hsF2 : Real.sqrt F2 = r2 / r0 := by
    rw [hF2_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hr2p.le, Real.sqrt_sq hr0p.le]
  have hsF3 : Real.sqrt F3 = r0 / r1 := by
    rw [hF3_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hr0p.le, Real.sqrt_sq hr1p.le]
  have hr1_lt : r1 < r2 := by
    have : r1 ^ 2 / r2 ^ 2 < 1 := hF1_eq ▸ hF1
    rw [div_lt_one (sq_pos_of_pos hr2p)] at this; nlinarith only [this, hr1p, hr2p]
  have hr2_lt : r2 < r0 := by
    have : r2 ^ 2 / r0 ^ 2 < 1 := hF2_eq ▸ hF2
    rw [div_lt_one (sq_pos_of_pos hr0p)] at this; nlinarith only [this, hr2p, hr0p]
  have hr01_pos : 0 < r0 + r1 := by linarith
  have hr21_pos : 0 < r2 - r1 := by linarith
  have hF3_gt : 1 < F3 := by
    rw [hF3_eq, one_lt_div (sq_pos_of_pos hr1p)]; nlinarith only [hr1_lt, hr2_lt, hr1p, hr0p]
  have ⟨_, hB_c, _, hD_c⟩ := pencil_lamHalfB_coeffs (δ := δ) hF1_pos hF2_pos hF3_gt hprod
  have hA_val : pencilA δ lam = r1 ^ 2 * (r2 - r1) / (r2 * r0 * (r0 + r1)) * (δ 1 * δ 2) := by
    rw [pencilA_apply, show lam = lamHalfB F1 F3 from rfl, lamHalfB_apply, hsF1, hsF3]
    field_simp [hr0p.ne', hr1p.ne', hr2p.ne', hr01_pos.ne']; ring
  have hB_val : pencilB δ F3 lam = r1 * (r0 + r2) / (r2 * (r0 + r1)) * (δ 0 * δ 2) := by
    rw [show pencilB δ F3 lam = pencilB δ F3 (lamHalfB F1 F3) from rfl, hB_c, hsF2, hsF3]
    field_simp [hr0p.ne', hr1p.ne', hr2p.ne', hr01_pos.ne']; ring
  have hC_val : pencilC δ F1 = -(r1 ^ 2 / r2 ^ 2) * (δ 0 * δ 1) := by
    rw [pencilC_apply, hF1_eq]; ring
  have hS_val : S = (δ 0 * δ 1 * δ 2) * r1 ^ 3 * (r2 - r1) * (r0 + r2) /
      (r2 ^ 3 * r0 * (r0 + r1)) := by
    dsimp only [S]; rw [hsF1, hsF2, hsF3, hF1_eq]
    field_simp [hr0p.ne', hr1p.ne', hr2p.ne', hr01_pos.ne']; ring
  have hA_neg : pencilA δ lam < 0 := by
    rw [hA_val]; exact mul_neg_of_pos_of_neg (by positivity) h12
  have hB_pos : 0 < pencilB δ F3 lam := by
    rw [hB_val]; exact mul_pos (by positivity) h02
  have hC_pos : 0 < pencilC δ F1 := by
    rw [hC_val]; exact mul_pos_of_neg_of_neg (neg_lt_zero.2 (by positivity)) h01
  have hD_neg : pencilD F1 F3 lam < 0 := by
    rw [show pencilD F1 F3 lam = pencilD F1 F3 (lamHalfB F1 F3) from rfl, hD_c, hsF1, hsF2]
    have h1' : 0 < 1 - r1 / r2 := by rw [sub_pos, div_lt_one hr2p]; exact hr1_lt
    have : 0 < (r1 / r2) * (1 - r1 / r2) * (1 + r2 / r0) := by positivity
    linarith only [this]
  have hyC : invHalfB δ x ∈ cylinder2 δ F2 := by
    have ⟨_, hF2', _⟩ := conservedF_invHalfB hd0 h1 hd2 hD.ne'
    have ⟨h0', _, _⟩ := sqrtDET_radicals_pos (δ := -δ) (by simpa using hd0) (by simpa using h1)
      (by simpa using hd2) hD
    have h0_inv : 1 - δ 1 * δ 2 * invHalfB δ x 0 ^ 2 ≠ 0 := by
      rw [invHalfB_eq_reflect_sqrtDET]; simpa [neg_sq] using h0'.ne'
    dsimp only [F2]; rw [← hF2']; exact mem_cylinder2_of_conserved h0_inv
  have hyx0 : invHalfB δ x 0 ≠ x 0 := by
    have hmul := x0_mul_add_pos_of_caseB (δ := -δ) (x := x)
      (by simpa using h02) (by simpa using h12) (by simpa using h01) (by simpa using h1)
      (by simpa [conservedF2_neg_delta] using hF2)
    have hmul' : 0 < x 0 * (x 0 - δ 0 * x 1 * x 2) := by
      simpa [Pi.neg_apply, neg_mul, sub_eq_add_neg] using hmul
    intro heq
    have hneg : x 0 * invHalfB δ x 0 < 0 := by
      rw [invHalfB_zero, hr1_def, hr2_def]
      rw [show x 0 * -((x 0 - δ 0 * x 1 * x 2) / (r1 * r2)) =
        -(x 0 * (x 0 - δ 0 * x 1 * x 2)) / (r1 * r2) by ring]
      exact div_neg_of_neg_of_pos (by linarith only [hmul']) (mul_pos hr1p hr2p)
    rw [heq] at hneg; exact not_lt.2 (mul_self_nonneg (x 0)) hneg
  refine caseB_hyp1_eq h12 h01 h1 hF2 hA_neg hB_pos hD_neg hyC hyx0 ?_
  have hSB : S / pencilB δ F3 lam = δ 1 * r1 ^ 2 * (r2 - r1) / (r2 ^ 2 * r0) := by
    rw [hS_val, hB_val]
    field_simp [hr0p.ne', hr1p.ne', hr2p.ne', hr01_pos.ne', hδ0, hδ2]
  have hSC : S / pencilC δ F1 = -δ 2 * r1 * (r2 - r1) * (r0 + r2) / (r2 * r0 * (r0 + r1)) := by
    rw [hS_val, hC_val]
    field_simp [hr0p.ne', hr1p.ne', hr2p.ne', hr01_pos.ne', hδ0, hδ1]
  have hBC_sum : pencilB δ F3 lam * x 1 ^ 2 + pencilC δ F1 * x 2 ^ 2 =
      r1 * (r2 - r1) * (r0 + r1 + r2 + r0 * r1 * r2) / (r2 ^ 2 * (r0 + r1)) := by
    rw [hB_val, hC_val]
    exact lamHalfB_BC_sum hr1p.ne' hr2p.ne' hr01_pos.ne' hr1 hr2
  have hdir_eq := lamHalfB_dirVec1_eq hr0p.ne' hr2p.ne' hr01_pos.ne' hB_pos.ne' hC_pos.ne'
    hA_val hSB hSC hBC_sum
  have hu_eq : invHalfB δ x - x = (1 / (r0 * r1 * r2)) •
      ![-r0 * ((1 + r1 * r2) * x 0 - δ 0 * x 1 * x 2),
        r1 * ((1 - r0 * r2) * x 1 - δ 1 * x 0 * x 2),
        r2 * ((1 - r0 * r1) * x 2 - δ 2 * x 0 * x 1)] := by
    ext i; fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.sub_apply,
          invHalfB_zero, invHalfB_one, invHalfB_two, hr0_def, hr1_def, hr2_def, Pi.smul_apply,
          smul_eq_mul, cons_val_zero, cons_val_one, cons_val]
        field_simp [hr0p.ne', hr1p.ne', hr2p.ne']; ring
  rw [hdir_eq, hu_eq, map_smul, map_smul, LinearMap.smul_apply,
    lamHalfB_cross_dp_u hr0 hr1 hr2, smul_zero, smul_zero]

/-- On Case (b) points, the hyperboloid–cylinder involution (cyclic form) at `ν_i = ν / 2` with
`+√(A B C D)` simplifies to `invHalfB δ`. -/
theorem hypCylInvolution1_lamHalfB_pos {δ x : Fin 3 → ℝ}
    (hδ : HasStandardSigns δ) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF1 : conservedF1 δ x < 1) (hF2 : conservedF2 δ x < 1) :
    let lam := lamHalfB (conservedF1 δ x) (conservedF3 δ x)
    let A := pencilA δ lam; let B := pencilB δ (conservedF3 δ x) lam
    let C := pencilC δ (conservedF1 δ x); let D := pencilD (conservedF1 δ x) (conservedF3 δ x) lam
    hypCylInvolution1 A B C (Real.sqrt (A * B * C * D))
      (-conservedF2 δ x * δ 1 * δ 2) (δ 0 * δ 1) x = invHalfB δ x := by
  intro lam A B C D
  have ⟨h02, h12, h01, _⟩ := pair_signs_of_standardSigns hδ
  have ⟨_, _, hF1_pos, hF2_pos, _, hprod⟩ := conserved_facts_of_pair_signs h12 h01 h1
  have hF3_gt := one_lt_F3_of_caseB hF1_pos hF1 hF2_pos hF2 hprod
  rw [sqrt_prod_lamHalfB hδ hF1_pos hF1 hF2_pos hF3_gt hprod]
  exact hypCylInvolution1_lamHalfB_core h02 h12 h01 h1 hF1 hF2
    (detDenom_neg_pos_of_standardSigns hδ h1)

/-- On Case (b) points, the hyperboloid–cylinder involution (cyclic form) at `ν_i = ν / 2` with
`-√(A B C D)` simplifies to `invHalfB (-δ)`. -/
theorem hypCylInvolution1_lamHalfB_neg {δ x : Fin 3 → ℝ}
    (hδ : HasStandardSigns δ) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF1 : conservedF1 δ x < 1) (hF2 : conservedF2 δ x < 1) :
    let lam := lamHalfB (conservedF1 δ x) (conservedF3 δ x)
    let A := pencilA δ lam; let B := pencilB δ (conservedF3 δ x) lam
    let C := pencilC δ (conservedF1 δ x); let D := pencilD (conservedF1 δ x) (conservedF3 δ x) lam
    hypCylInvolution1 A B C (-Real.sqrt (A * B * C * D))
      (-conservedF2 δ x * δ 1 * δ 2) (δ 0 * δ 1) x = invHalfB (-δ) x := by
  intro lam A B C D
  have ⟨h02, h12, h01, _⟩ := pair_signs_of_standardSigns hδ
  have ⟨_, _, hF1_pos, hF2_pos, _, hprod⟩ := conserved_facts_of_pair_signs h12 h01 h1
  have hF3_gt := one_lt_F3_of_caseB hF1_pos hF1 hF2_pos hF2 hprod
  rw [sqrt_prod_lamHalfB hδ hF1_pos hF1 hF2_pos hF3_gt hprod]
  have hcore := hypCylInvolution1_lamHalfB_core (δ := -δ) (x := x)
    (by simpa using h02) (by simpa using h12) (by simpa using h01) (by simpa using h1)
    (by simpa [conservedF1_neg_delta] using hF1) (by simpa [conservedF2_neg_delta] using hF2)
    (by simpa only [neg_neg] using detDenom_pos_of_standardSigns hδ h1)
  have hA' : pencilA (-δ) lam = A := by simp [A, pencilA_apply]
  have hB' : pencilB (-δ) (conservedF3 δ x) lam = B := by simp [B, pencilB_apply]
  have hC' : pencilC (-δ) (conservedF1 δ x) = C := by simp [C, pencilC_apply]
  simpa only [conservedF1_neg_delta, conservedF2_neg_delta, conservedF3_neg_delta,
    show lamHalfB (conservedF1 δ x) (conservedF3 δ x) = lam from rfl, hA', hB', hC',
    Pi.neg_apply, neg_mul_neg, neg_mul, mul_neg, neg_neg, neg_div] using hcore

end Papers.arxiv_2206_12003
