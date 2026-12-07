module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, D. Mbouna, "Proof of two
   conjectures on Askey-Wilson polynomials", arXiv:2202.02637v3, https://arxiv.org/abs/2202.02637,
   DOI: https://doi.org/10.1090/proc/16250. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.IsmailTheorem

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp

/-!
# Even-Order Structure Relation Converse for Askey–Wilson Families (`arXiv:2202.02637v3`)

This module proves the converse direction of the structure relation (equation (3) of
`main.tex:150–154`) for **even** derivative orders `k = 2 * s` (`s ≥ 1`) over any field `K` of
characteristic zero with `r ≠ 0` and `(r ^ 2) ^ m ≠ 1` (`m ≥ 1`).

Specifically, if `(p_n)` is an Askey–Wilson family orthogonal with respect to `L₁` and
`(D_q^{2s} p_{n+2s})` is orthogonal with respect to `L₂`, then there exists a nonzero polynomial
`π : K[X]` of degree at most `4 * s = 2 * k` (explicitly `awEvenShiftWeight r A s`, independent
of `n`) such that
`π * D_q^{2s} p_{n+2s} = ∑ j : Fin (4 * s + 1), C (c j) * p (n + j.1)` with `c 0 ≠ 0` for all `n`.

## Main declarations

* `Papers.arxiv_2202_02637.structureRelation_converse_even_of_isAskeyWilsonFamily`:
  full even-order (`k = 2 * s`, `s ≥ 1`) structure-relation converse given `IsAskeyWilsonFamily`,
  via private Christoffel–Geronimus shift-weight polynomials `awShiftWeight` and
  `awEvenShiftWeight`.
-/

public section

namespace Papers.arxiv_2202_02637

open Polynomial PaperLib.Polynomial
open scoped Polynomial

section EigenFunctional

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private lemma sq_ne_one_of_pow_sr {r : K} (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) :
    r ^ 2 ≠ 1 := by
  simpa only [pow_one] using hr_pow 1 le_rfl

omit [CharZero K] in
private lemma awShift_add_sr {r : K} (hr0 : r ≠ 0) (A : AWQuintic K) (s t : ℤ) :
    (A.shift r s).shift r t = A.shift r (s + t) := by
  ext <;> simp only [AWQuintic.shift_def]
  · rw [← mul_assoc, ← zpow_add₀ hr0, add_comm t s]
  · rw [← mul_assoc, ← zpow_add₀ hr0, show 2 * t + 2 * s = 2 * (s + t) by ring]
  · rw [← mul_assoc, ← zpow_add₀ hr0, show 3 * t + 3 * s = 3 * (s + t) by ring]
  · rw [← mul_assoc, ← zpow_add₀ hr0, show 4 * t + 4 * s = 4 * (s + t) by ring]

omit [CharZero K] in
private lemma awShift_nonres_sr {r : K} {A : AWQuintic K}
    (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) (k m : ℕ) :
    (A.shift r k).a0 ≠ (A.shift r k).a4 * (r ^ 2) ^ m := by
  simp only [AWQuintic.shift_def]
  intro h
  apply hA (m + 2 * k)
  have h1 : r ^ (4 * (k : ℤ)) = (r ^ 2) ^ (2 * k) := by
    rw [show (4 * (k : ℤ)) = ((2 * (2 * k) : ℕ) : ℤ) by omega, zpow_natCast, pow_mul]
  rw [h, h1]
  have hpow : (r ^ 2) ^ (m + 2 * k) = (r ^ 2) ^ (2 * k) * (r ^ 2) ^ m := by
    rw [← pow_add, add_comm]
  rw [hpow]
  ring

private noncomputable def awEigenMoment (r : K) (A : AWQuintic K) : ℕ → K
  | 0 => 1
  | n + 1 => -∑ k : Fin (n + 1), (awEigenPoly r A (n + 1)).coeff k.1 * awEigenMoment r A k.1

/-- Canonical normalized linear functional sending `1 ↦ 1` and `awEigenPoly r A (n + 1) ↦ 0`. -/
private noncomputable def awEigenFunctional (r : K) (A : AWQuintic K) : K[X] →ₗ[K] K :=
  momentFunctional (awEigenMoment r A)

private lemma awEigenFunctional_one (r : K) (A : AWQuintic K) :
    awEigenFunctional r A 1 = 1 := by
  simp [awEigenFunctional, momentFunctional_one, awEigenMoment]

private lemma awEigenPoly_coeff_succ (r : K) (A : AWQuintic K) (n : ℕ) :
    (awEigenPoly r A (n + 1)).coeff (n + 1) = 1 := by
  have h := (monic_awEigenPoly r A (n + 1)).leadingCoeff
  rwa [leadingCoeff, natDegree_awEigenPoly] at h

private lemma awEigenFunctional_awEigenPoly_succ (r : K) (A : AWQuintic K) (n : ℕ) :
    awEigenFunctional r A (awEigenPoly r A (n + 1)) = 0 := by
  have hdeg : (awEigenPoly r A (n + 1)).natDegree = n + 1 := natDegree_awEigenPoly r A (n + 1)
  have hcoeff : (awEigenPoly r A (n + 1)).coeff (n + 1) = 1 := awEigenPoly_coeff_succ r A n
  conv_lhs => rw [as_sum_range_C_mul_X_pow (awEigenPoly r A (n + 1)), hdeg]
  rw [Finset.sum_range_succ, map_add, map_sum]
  simp only [← smul_eq_C_mul, map_smul, awEigenFunctional, momentFunctional_X_pow, smul_eq_mul]
  rw [hcoeff, one_mul, awEigenMoment, ← Fin.sum_univ_eq_sum_range]
  exact add_neg_cancel _

private lemma awEigenPoly_deg_induct {P : K[X] → Prop} (r : K) (A : AWQuintic K)
    (h0 : ∀ c : K, P (C c))
    (hstep : ∀ (d : ℕ) (p p' : K[X]) (c : K), p.natDegree ≤ d + 1 → p'.natDegree ≤ d →
      P p' → p = p' + C c * awEigenPoly r A (d + 1) → P p) (q : K[X]) : P q := by
  suffices h : ∀ (d : ℕ) (p : K[X]), p.natDegree ≤ d → P p from h q.natDegree q le_rfl
  intro d
  induction d with
  | zero =>
      intro p hp
      rw [eq_C_of_natDegree_le_zero hp]
      exact h0 _
  | succ d ih =>
      intro p hp
      let c : K := p.coeff (d + 1)
      let p' : K[X] := p - C c * awEigenPoly r A (d + 1)
      have hp'_deg : p'.natDegree ≤ d := by
        by_cases hp0 : p' = 0
        · simp [hp0]
        · refine Nat.lt_succ_iff.mp (lt_of_le_of_ne ((natDegree_sub_le _ _).trans (max_le hp
            ((natDegree_C_mul_le _ _).trans (natDegree_awEigenPoly r A (d + 1)).le))) ?_)
          intro hEq
          have hlc := leadingCoeff_ne_zero.mpr hp0
          rw [leadingCoeff, hEq] at hlc
          apply hlc
          simp [p', c, awEigenPoly_coeff_succ r A d]
      exact hstep d p p' c hp hp'_deg (ih p' hp'_deg) (by simp [p'])

private lemma awEigenFunctional_awDiffOp {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K}
    (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) (y : K[X]) :
    awEigenFunctional r A (awDiffOp r A y) = 0 := by
  refine awEigenPoly_deg_induct (P := fun z ↦ awEigenFunctional r A (awDiffOp r A z) = 0)
    r A (fun c ↦ ?_) (fun d p p' c _ _ ih hp_eq ↦ ?_) y
  · have hc1 : (C c : K[X]) = c • (1 : K[X]) := by rw [smul_eq_C_mul, mul_one]
    rw [hc1, LinearMap.map_smul, LinearMap.map_smul,
      show (1 : K[X]) = awEigenPoly r A 0 by simp, awDiffOp_awEigenPoly hr0 hr_pow hA 0,
      AWQuintic.eigenval_zero, map_zero, zero_mul, map_zero, smul_zero]
  · have hsm : C c * awEigenPoly r A (d + 1) = c • awEigenPoly r A (d + 1) := by
      rw [smul_eq_C_mul]
    have hsm2 : C (A.eigenval r (d + 1)) * awEigenPoly r A (d + 1) =
        A.eigenval r (d + 1) • awEigenPoly r A (d + 1) := by rw [smul_eq_C_mul]
    rw [hp_eq, map_add, map_add, ih, zero_add, hsm, LinearMap.map_smul, LinearMap.map_smul,
      awDiffOp_awEigenPoly hr0 hr_pow hA (d + 1), hsm2, LinearMap.map_smul,
      awEigenFunctional_awEigenPoly_succ, smul_zero, smul_zero]

private lemma awEigenFunctional_eq_smul_of_orthogonal {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hP : IsOrthogonalFamily L P) {r : K} {A : AWQuintic K} {u : ℕ → K}
    (hu : ∀ n, u n ≠ 0) (hPu : ∀ n, P n = C (u n) * awEigenPoly r A n) :
    L = L 1 • awEigenFunctional r A := by
  apply LinearMap.ext
  intro q
  simp only [LinearMap.smul_apply, smul_eq_mul]
  refine awEigenPoly_deg_induct
    (P := fun z ↦ L z = L 1 * awEigenFunctional r A z)
    r A (fun c ↦ ?_) (fun d p p' c _ _ ih hp_eq ↦ ?_) q
  · have hc1 : (C c : K[X]) = c • (1 : K[X]) := by rw [smul_eq_C_mul, mul_one]
    rw [hc1, LinearMap.map_smul, LinearMap.map_smul, awEigenFunctional_one,
      smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  · have hL_succ : L (awEigenPoly r A (d + 1)) = 0 := by
      have h0 : awEigenPoly r A (d + 1) = (u (d + 1))⁻¹ • P (d + 1) := by
        rw [smul_eq_C_mul, hPu (d + 1), ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ (hu (d + 1)), map_one, one_mul]
      have hP0_eq : P 0 = C (u 0) := by simpa using hPu 0
      have h1_mul := hP.apply_mul_eq_zero (Nat.zero_ne_add_one d)
      rw [hP0_eq, ← smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul] at h1_mul
      have hLP : L (P (d + 1)) = 0 := (mul_eq_zero.mp h1_mul).resolve_left (hu 0)
      rw [h0, LinearMap.map_smul, hLP, smul_zero]
    have hsm : C c * awEigenPoly r A (d + 1) = c • awEigenPoly r A (d + 1) := by
      rw [smul_eq_C_mul]
    rw [hp_eq, map_add, map_add, ih, hsm, LinearMap.map_smul]
    simp [hL_succ, awEigenFunctional_awEigenPoly_succ]

private lemma awEigenFunctional_map {L : Type*} [Field L] [CharZero L] (φ : K →+* L)
    {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K}
    (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) (p : K[X]) :
    φ (awEigenFunctional r A p) = awEigenFunctional (φ r) (A.map φ) (p.map φ) := by
  refine awEigenPoly_deg_induct
    (P := fun z ↦ φ (awEigenFunctional r A z) = awEigenFunctional (φ r) (A.map φ) (z.map φ))
    r A (fun c ↦ ?_) (fun d q q' c _ _ ih hq_eq ↦ ?_) p
  · have hcL : (C c : K[X]) = c • (1 : K[X]) := by rw [smul_eq_C_mul, mul_one]
    have hcR : (C (φ c) : L[X]) = (φ c) • (1 : L[X]) := by rw [smul_eq_C_mul, mul_one]
    rw [Polynomial.map_C]
    conv_lhs => rw [hcL, LinearMap.map_smul, awEigenFunctional_one, smul_eq_mul, mul_one]
    conv_rhs => rw [hcR, LinearMap.map_smul, awEigenFunctional_one, smul_eq_mul, mul_one]
  · have hsmL : C c * awEigenPoly r A (d + 1) = c • awEigenPoly r A (d + 1) := by
      rw [smul_eq_C_mul]
    have hsmR : C (φ c) * (awEigenPoly r A (d + 1)).map φ =
        φ c • (awEigenPoly r A (d + 1)).map φ := by rw [smul_eq_C_mul]
    rw [hq_eq, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_add, map_add,
      map_add, ih]
    conv_lhs => rw [hsmL, LinearMap.map_smul, smul_eq_mul, awEigenFunctional_awEigenPoly_succ,
      mul_zero, map_zero, add_zero]
    conv_rhs => rw [hsmR, LinearMap.map_smul, smul_eq_mul, map_awEigenPoly φ hr0 hr_pow hA (d + 1),
      awEigenFunctional_awEigenPoly_succ, mul_zero, add_zero]

private lemma awEigenFunctional_rev_inv {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1)
    (A : AWQuintic K) (p : K[X]) :
    awEigenFunctional r⁻¹ A.rev p = awEigenFunctional r A p := by
  refine awEigenPoly_deg_induct
    (P := fun z ↦ awEigenFunctional r⁻¹ A.rev z = awEigenFunctional r A z)
    r A (fun c ↦ ?_) (fun d q q' c _ _ ih hq_eq ↦ ?_) p
  · have hc1 : (C c : K[X]) = c • (1 : K[X]) := by rw [smul_eq_C_mul, mul_one]
    rw [hc1, LinearMap.map_smul, LinearMap.map_smul,
      awEigenFunctional_one, awEigenFunctional_one]
  · have hsm : C c * awEigenPoly r A (d + 1) = c • awEigenPoly r A (d + 1) := by
      rw [smul_eq_C_mul]
    rw [hq_eq, map_add, map_add, ih, hsm, LinearMap.map_smul, LinearMap.map_smul,
      awEigenFunctional_awEigenPoly_succ, ← awEigenPoly_rev_inv hr0 hr2 A (d + 1),
      awEigenFunctional_awEigenPoly_succ]

private lemma awEigenFunctional_smul (r : K) {c : K} (hc : c ≠ 0) (A : AWQuintic K) (p : K[X]) :
    awEigenFunctional r (c • A) p = awEigenFunctional r A p := by
  refine awEigenPoly_deg_induct
    (P := fun z ↦ awEigenFunctional r (c • A) z = awEigenFunctional r A z)
    r A (fun c₀ ↦ ?_) (fun d q q' c₀ _ _ ih hq_eq ↦ ?_) p
  · have hc1 : (C c₀ : K[X]) = c₀ • (1 : K[X]) := by rw [smul_eq_C_mul, mul_one]
    rw [hc1, LinearMap.map_smul, LinearMap.map_smul,
      awEigenFunctional_one, awEigenFunctional_one]
  · have hsm : C c₀ * awEigenPoly r A (d + 1) = c₀ • awEigenPoly r A (d + 1) := by
      rw [smul_eq_C_mul]
    rw [hq_eq, map_add, map_add, ih, hsm, LinearMap.map_smul, LinearMap.map_smul,
      awEigenFunctional_awEigenPoly_succ, ← awEigenPoly_smul r hc A (d + 1),
      awEigenFunctional_awEigenPoly_succ]

end EigenFunctional

section ShiftWeight

variable {K : Type*} [Field K]

/-- The degree-`≤ 4` Christoffel–Geronimus weight-ratio polynomial attached to `A : AWQuintic K`,
equal to `a0^2 ∏_{u ∈ {a,b,c,d}} (1 - 2 u X + u^2)` when `A = AWQuintic.ofRoots a0 a b c d`. -/
private noncomputable def awShiftWeight (A : AWQuintic K) : K[X] :=
  C (16 * A.a0 * A.a4) * X ^ 4 - C (8 * (A.a0 * A.a3 + A.a1 * A.a4)) * X ^ 3 +
    C (4 * (A.a0 * A.a2 - 4 * A.a0 * A.a4 + A.a1 * A.a3 + A.a2 * A.a4)) * X ^ 2 -
    C (2 * (A.a0 * A.a1 - 3 * A.a0 * A.a3 + A.a1 * A.a2 - 3 * A.a1 * A.a4 +
      A.a2 * A.a3 + A.a3 * A.a4)) * X +
    C (A.a0 ^ 2 - 2 * A.a0 * A.a2 + 2 * A.a0 * A.a4 + A.a1 ^ 2 - 2 * A.a1 * A.a3 +
      A.a2 ^ 2 - 2 * A.a2 * A.a4 + A.a3 ^ 2 + A.a4 ^ 2)

/-- Iterated `2`-step Askey–Wilson shift-weight polynomial `∏_{i < s} awShiftWeight (shift A (2i))`
of degree at most `4 * s`. -/
private noncomputable def awEvenShiftWeight (r : K) (A : AWQuintic K) (s : ℕ) : K[X] :=
  ∏ i ∈ Finset.range s, awShiftWeight (A.shift r (2 * (i : ℤ)))

private lemma natDegree_awShiftWeight_le (A : AWQuintic K) :
    (awShiftWeight A).natDegree ≤ 4 := by
  unfold awShiftWeight
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C _).le.trans (by omega)))
  refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (by simp)))
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (by simp)))
  refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (by simp)))
  exact (natDegree_C_mul_le _ _).trans (by simp)

private lemma natDegree_awEvenShiftWeight_le (r : K) (A : AWQuintic K) (s : ℕ) :
    (awEvenShiftWeight r A s).natDegree ≤ 4 * s := by
  induction s with
  | zero => simp [awEvenShiftWeight]
  | succ s ih =>
      rw [awEvenShiftWeight, Finset.prod_range_succ, ← awEvenShiftWeight]
      refine (natDegree_mul_le).trans ?_
      have := natDegree_awShiftWeight_le (A.shift r (2 * (s : ℤ)))
      omega

private lemma awShiftWeight_rev (A : AWQuintic K) :
    awShiftWeight A.rev = awShiftWeight A := by
  ext i
  simp only [awShiftWeight, AWQuintic.rev, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
    coeff_X, coeff_C]
  split_ifs <;> ring

private lemma awShiftWeight_smul (c : K) (A : AWQuintic K) :
    awShiftWeight (c • A) = C (c ^ 2) * awShiftWeight A := by
  simp only [awShiftWeight, AWQuintic.smul_a0, AWQuintic.smul_a1, AWQuintic.smul_a2,
    AWQuintic.smul_a3, AWQuintic.smul_a4]
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
  ring

private lemma map_awShiftWeight {L : Type*} [Field L] (φ : K →+* L) (A : AWQuintic K) :
    (awShiftWeight A).map φ = awShiftWeight (A.map φ) := by
  simp only [awShiftWeight, AWQuintic.map, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_ofNat, map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma awShiftWeight_ofRoots (a b c d : K) :
    awShiftWeight (AWQuintic.ofRoots 1 a b c d) =
      (1 - C (2 * a) * X + C (a ^ 2)) * (1 - C (2 * b) * X + C (b ^ 2)) *
        (1 - C (2 * c) * X + C (c ^ 2)) * (1 - C (2 * d) * X + C (d ^ 2)) := by
  simp only [awShiftWeight, AWQuintic.ofRoots_def, one_mul, map_add, map_sub, map_mul, map_pow,
    map_ofNat, map_one]
  ring

end ShiftWeight

section WeightRelation

variable {K : Type*} [Field K] [CharZero K]

private lemma awEigenFunctional_awBasis {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {a b c d : K} (_ha : a ≠ 0)
    (hA : ∀ m : ℕ, (AWQuintic.ofRoots 1 a b c d).a0 ≠
      (AWQuintic.ofRoots 1 a b c d).a4 * (r ^ 2) ^ m) (m : ℕ) :
    let A := AWQuintic.ofRoots 1 a b c d; let q := r ^ 2
    awEigenFunctional r A (awBasis a q m) =
      QAnalogue.qPochhammer (a * b) q m * QAnalogue.qPochhammer (a * c) q m *
        QAnalogue.qPochhammer (a * d) q m / QAnalogue.qPochhammer (a * b * c * d) q m := by
  intro A q
  have hr2 : r ^ 2 ≠ 1 := sq_ne_one_of_pow_sr hr_pow
  induction m with
  | zero => simp [awEigenFunctional_one]
  | succ m ih =>
      have hdiff := awEigenFunctional_awDiffOp hr0 hr_pow hA (awBasis a q (m + 1))
      rw [awDiffOp_awBasis hr0 hr2 1 a b c d (Nat.succ_pos m), map_sub, ← smul_eq_C_mul,
        ← smul_eq_C_mul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul, sub_eq_zero]
        at hdiff
      simp only [Nat.succ_sub_one] at hdiff
      have hqm : q ^ (m + 1) ≠ 1 := hr_pow (m + 1) (Nat.succ_pos m)
      have hpref : 4 * q / (1 - q) ^ 2 * (1 - q⁻¹ ^ (m + 1)) ≠ 0 := by
        refine mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr0))
          (pow_ne_zero 2 (sub_ne_zero.mpr hr2.symm))) ?_
        intro h0
        apply hqm
        have : q⁻¹ ^ (m + 1) = 1 := (sub_eq_zero.mp h0).symm
        rw [inv_pow, inv_eq_one] at this
        exact this
      have hres : 1 - a * b * c * d * q ^ m ≠ 0 := by
        simpa [A, AWQuintic.ofRoots_def, q, sub_eq_zero, mul_assoc] using hA m
      have hres' : 1 - a * b * q ^ m * c * d ≠ 0 := by convert hres using 1; ring
      have heig : A.eigenval r (m + 1) =
          4 * q / (1 - q) ^ 2 * (1 - q⁻¹ ^ (m + 1)) * (1 - a * b * c * d * q ^ m) := by
        simp [A, AWQuintic.eigenval_def, AWQuintic.ofRoots_def, q, mul_assoc]
      have hqp_nz : QAnalogue.qPochhammer (a * b * c * d) q m ≠ 0 := by
        rw [QAnalogue.qPochhammer_def]
        refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
        have hj := hA j
        simpa [A, AWQuintic.ofRoots_def, q, sub_eq_zero, mul_assoc] using hj
      rw [heig] at hdiff
      have hdiff' : 4 * q / (1 - q) ^ 2 * (1 - q⁻¹ ^ (m + 1)) *
          ((1 - a * b * c * d * q ^ m) * awEigenFunctional r A (awBasis a q (m + 1))) =
          4 * q / (1 - q) ^ 2 * (1 - q⁻¹ ^ (m + 1)) *
          ((1 - a * b * q ^ m) * (1 - a * c * q ^ m) * (1 - a * d * q ^ m) *
            awEigenFunctional r A (awBasis a q m)) := by
        dsimp only [A, q] at hdiff ⊢
        rw [show m.succ = m + 1 from rfl] at hdiff
        linear_combination hdiff
      have hcancel := mul_left_cancel₀ hpref hdiff'
      rw [QAnalogue.qPochhammer_succ_right (a * b) q m,
        QAnalogue.qPochhammer_succ_right (a * c) q m,
        QAnalogue.qPochhammer_succ_right (a * d) q m,
        QAnalogue.qPochhammer_succ_right (a * b * c * d) q m]
      rw [ih] at hcancel
      apply mul_left_cancel₀ hres
      rw [hcancel]
      field_simp [hres', hqp_nz]

private lemma awEigenFunctional_mul_quad_ofRoots {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) (a b c d : K)
    (hA : ∀ m : ℕ, (AWQuintic.ofRoots 1 a b c d).a0 ≠
      (AWQuintic.ofRoots 1 a b c d).a4 * (r ^ 2) ^ m) (f : K[X]) :
    let q := r ^ 2
    let A := AWQuintic.ofRoots 1 a b c d
    let A' := AWQuintic.ofRoots 1 (q * a) b c d
    awEigenFunctional r A ((1 - C (2 * a) * X + C (a ^ 2)) * f) =
      ((1 - a * b) * (1 - a * c) * (1 - a * d) / (1 - a * b * c * d)) *
        awEigenFunctional r A' f := by
  intro q A A'
  by_cases ha : a = 0
  · subst ha
    have hA' : A' = A := by simp [A', A]
    simp only [mul_zero, map_zero, zero_mul, sub_zero, add_zero, one_mul, zero_pow two_ne_zero,
      div_one, hA']
  · have hqa : q * a ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr0) ha
    have hq0 : q ≠ 0 := pow_ne_zero 2 hr0
    have hA' : ∀ m : ℕ, A'.a0 ≠ A'.a4 * q ^ m := fun m ↦ by
      have hm := hA (m + 1)
      simp only [A', AWQuintic.ofRoots_def, one_mul, q] at hm ⊢
      convert hm using 1
      ring
    suffices h : ∀ (d₀ : ℕ) (p : K[X]), p.natDegree ≤ d₀ →
        awEigenFunctional r A ((1 - C (2 * a) * X + C (a ^ 2)) * p) =
          ((1 - a * b) * (1 - a * c) * (1 - a * d) / (1 - a * b * c * d)) *
            awEigenFunctional r A' p
      from h f.natDegree f le_rfl
    intro d₀
    induction d₀ with
    | zero =>
        intro p hp
        rw [eq_C_of_natDegree_le_zero hp]
        have hbasis1 : (1 - C (2 * a) * X + C (a ^ 2)) * 1 = awBasis a q 1 := by
          simp [mul_one, awBasis_one]
        have h1 : (1 : K[X]) = awBasis (q * a) q 0 := (awBasis_zero _ _).symm
        have hsmL : (1 - C (2 * a) * X + C (a ^ 2)) * C (p.coeff 0) =
            p.coeff 0 • ((1 - C (2 * a) * X + C (a ^ 2)) * 1) := by
          rw [smul_eq_C_mul]; ring
        have hsmR : C (p.coeff 0) = p.coeff 0 • (1 : K[X]) := by
          rw [smul_eq_C_mul, mul_one]
        rw [hsmL, LinearMap.map_smul, hbasis1, awEigenFunctional_awBasis hr0 hr_pow ha hA 1]
        conv_rhs =>
          rw [hsmR, LinearMap.map_smul, h1, awEigenFunctional_awBasis hr0 hr_pow hqa hA' 0]
        simp [mul_comm]
    | succ d₀ ih =>
        intro p hp
        let B := awBasis (q * a) q (d₀ + 1)
        have hB_deg : B.natDegree = d₀ + 1 := natDegree_awBasis hqa hq0 (d₀ + 1)
        have hB_lc : B.leadingCoeff ≠ 0 := by
          dsimp only [B]
          rw [leadingCoeff_awBasis hqa hq0 (d₀ + 1)]
          exact mul_ne_zero (pow_ne_zero _ (by simp [hqa])) (pow_ne_zero _ hq0)
        let u : K := p.coeff (d₀ + 1) / B.leadingCoeff
        let p' : K[X] := p - C u * B
        have hp'_deg : p'.natDegree ≤ d₀ := by
          by_cases hp0 : p' = 0
          · simp [hp0]
          · refine Nat.lt_succ_iff.mp (lt_of_le_of_ne ((natDegree_sub_le _ _).trans (max_le hp
              ((natDegree_C_mul_le _ _).trans hB_deg.le))) ?_)
            intro hEq
            have hlc := leadingCoeff_ne_zero.mpr hp0
            rw [leadingCoeff, hEq] at hlc
            apply hlc
            have hBc : B.coeff (d₀ + 1) = B.leadingCoeff := by rw [leadingCoeff, hB_deg]
            simp only [p', coeff_sub, coeff_C_mul, hBc, u, div_mul_cancel₀ _ hB_lc, sub_self]
        have hp_eq : p = p' + C u * B := by simp [p']
        have hB_base : awEigenFunctional r A ((1 - C (2 * a) * X + C (a ^ 2)) * B) =
            ((1 - a * b) * (1 - a * c) * (1 - a * d) / (1 - a * b * c * d)) *
              awEigenFunctional r A' B := by
          have hmul : (1 - C (2 * a) * X + C (a ^ 2)) * B = awBasis a q (d₀ + 2) := by
            simpa [B, mul_comm a q] using (awBasis_succ_left a q (d₀ + 1)).symm
          rw [hmul, awEigenFunctional_awBasis hr0 hr_pow ha hA (d₀ + 2),
            awEigenFunctional_awBasis hr0 hr_pow hqa hA' (d₀ + 1)]
          dsimp only [q]
          rw [QAnalogue.qPochhammer_succ_left (a * b) (r ^ 2) (d₀ + 1),
            QAnalogue.qPochhammer_succ_left (a * c) (r ^ 2) (d₀ + 1),
            QAnalogue.qPochhammer_succ_left (a * d) (r ^ 2) (d₀ + 1),
            QAnalogue.qPochhammer_succ_left (a * b * c * d) (r ^ 2) (d₀ + 1)]
          have h10 : 1 - a * b * c * d ≠ 0 := by
            have := hA 0
            simpa [A, AWQuintic.ofRoots_def, sub_eq_zero, mul_assoc] using this
          have h20 : QAnalogue.qPochhammer (r ^ 2 * a * b * c * d) (r ^ 2) (d₀ + 1) ≠ 0 := by
            rw [QAnalogue.qPochhammer_def]
            refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
            have := hA' j
            simpa [A', AWQuintic.ofRoots_def, q, sub_eq_zero, mul_assoc] using this
          rw [show a * b * c * d * r ^ 2 = r ^ 2 * a * b * c * d by ring,
            show a * b * r ^ 2 = r ^ 2 * a * b by ring,
            show a * c * r ^ 2 = r ^ 2 * a * c by ring,
            show a * d * r ^ 2 = r ^ 2 * a * d by ring]
          field_simp [h10, h20]
        have hsmL : (1 - C (2 * a) * X + C (a ^ 2)) * (C u * B) =
            u • ((1 - C (2 * a) * X + C (a ^ 2)) * B) := by
          rw [smul_eq_C_mul]; ring
        have hsmR : C u * B = u • B := by rw [smul_eq_C_mul]
        rw [hp_eq, mul_add, map_add, map_add, ih p' hp'_deg, hsmL, hsmR,
          LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, hB_base]
        ring

omit [CharZero K] in
private lemma awQuintic_ofRoots_perm (a b c d : K) :
    AWQuintic.ofRoots 1 a b c d = AWQuintic.ofRoots 1 b c d a := by
  ext <;> simp only [AWQuintic.ofRoots_def, one_mul] <;> ring

omit [CharZero K] in
private def awShiftWeightRatio (r : K) (A : AWQuintic K) : K :=
  let q := r ^ 2
  A.phiPoly 1 * A.phiPoly q /
    ((A.a0 - A.a4) * (A.a0 - A.a4 * q) * (A.a0 - A.a4 * q ^ 2) * (A.a0 - A.a4 * q ^ 3))

private lemma awEigenFunctional_mul_awShiftWeight_ofRoots {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) (a b c d : K)
    (hA : ∀ m : ℕ, (AWQuintic.ofRoots 1 a b c d).a0 ≠
      (AWQuintic.ofRoots 1 a b c d).a4 * (r ^ 2) ^ m) (f : K[X]) :
    let A := AWQuintic.ofRoots 1 a b c d
    awEigenFunctional r A (awShiftWeight A * f) =
      awShiftWeightRatio r A * awEigenFunctional r (A.shift r 2) f := by
  intro A
  let q := r ^ 2
  have hA1 : ∀ m : ℕ, (AWQuintic.ofRoots 1 (q * a) b c d).a0 ≠
      (AWQuintic.ofRoots 1 (q * a) b c d).a4 * q ^ m := fun m ↦ by
    have := hA (m + 1)
    simpa [A, AWQuintic.ofRoots_def, q, pow_succ', mul_assoc, mul_left_comm, mul_comm] using this
  have hA1p : ∀ m : ℕ, (AWQuintic.ofRoots 1 b c d (q * a)).a0 ≠
      (AWQuintic.ofRoots 1 b c d (q * a)).a4 * q ^ m := by
    rw [← awQuintic_ofRoots_perm]; exact hA1
  have hA2 : ∀ m : ℕ, (AWQuintic.ofRoots 1 (q * b) c d (q * a)).a0 ≠
      (AWQuintic.ofRoots 1 (q * b) c d (q * a)).a4 * q ^ m := fun m ↦ by
    have := hA (m + 2)
    simp only [AWQuintic.ofRoots_def, one_mul, q] at this ⊢
    convert this using 1; ring
  have hA2p : ∀ m : ℕ, (AWQuintic.ofRoots 1 c d (q * a) (q * b)).a0 ≠
      (AWQuintic.ofRoots 1 c d (q * a) (q * b)).a4 * q ^ m := by
    rw [← awQuintic_ofRoots_perm]; exact hA2
  have hA3 : ∀ m : ℕ, (AWQuintic.ofRoots 1 (q * c) d (q * a) (q * b)).a0 ≠
      (AWQuintic.ofRoots 1 (q * c) d (q * a) (q * b)).a4 * q ^ m := fun m ↦ by
    have := hA (m + 3)
    simp only [AWQuintic.ofRoots_def, one_mul, q] at this ⊢
    convert this using 1; ring
  have hA3p : ∀ m : ℕ, (AWQuintic.ofRoots 1 d (q * a) (q * b) (q * c)).a0 ≠
      (AWQuintic.ofRoots 1 d (q * a) (q * b) (q * c)).a4 * q ^ m := by
    rw [← awQuintic_ofRoots_perm]; exact hA3
  let p_a := (1 : K[X]) - C (2 * a) * X + C (a ^ 2)
  let p_b := (1 : K[X]) - C (2 * b) * X + C (b ^ 2)
  let p_c := (1 : K[X]) - C (2 * c) * X + C (c ^ 2)
  let p_d := (1 : K[X]) - C (2 * d) * X + C (d ^ 2)
  have hw : awShiftWeight A = p_a * (p_b * (p_c * p_d)) := by
    rw [awShiftWeight_ofRoots]; ring
  rw [hw, mul_assoc]
  have s1 := awEigenFunctional_mul_quad_ofRoots hr0 hr_pow a b c d hA (p_b * (p_c * (p_d * f)))
  have s2 := awEigenFunctional_mul_quad_ofRoots hr0 hr_pow b c d (q * a) hA1p (p_c * (p_d * f))
  have s3 := awEigenFunctional_mul_quad_ofRoots hr0 hr_pow c d (q * a) (q * b) hA2p (p_d * f)
  have s4 := awEigenFunctional_mul_quad_ofRoots hr0 hr_pow d (q * a) (q * b) (q * c) hA3p f
  dsimp only at s1 s2 s3 s4
  rw [← awQuintic_ofRoots_perm (q * a) b c d] at s2
  rw [← awQuintic_ofRoots_perm (q * b) c d (q * a)] at s3
  rw [← awQuintic_ofRoots_perm (q * c) d (q * a) (q * b)] at s4
  have hshift_eq : AWQuintic.ofRoots 1 (q * d) (q * a) (q * b) (q * c) = A.shift r 2 := by
    ext <;> simp [A, AWQuintic.ofRoots_def, AWQuintic.shift_def, q] <;> ring
  rw [hshift_eq] at s4
  dsimp only [p_a, p_b, p_c, p_d] at s1 s2 s3 s4 ⊢
  rw [mul_assoc (1 - C (2 * b) * X + C (b ^ 2)), mul_assoc (1 - C (2 * c) * X + C (c ^ 2))]
  rw [s1, s2, s3, s4]
  simp only [← mul_assoc]
  rw [awShiftWeightRatio, AWQuintic.phiPoly_ofRoots, AWQuintic.phiPoly_ofRoots]
  have ha0_eq : A.a0 = 1 := rfl
  have ha4_eq : A.a4 = a * b * c * d := by simp [A, AWQuintic.ofRoots_def]
  rw [ha0_eq, ha4_eq]
  rw [show 1 - b * c * d * q * a = 1 - a * b * c * d * q by ring,
    show 1 - c * d * q * a * q * b = 1 - a * b * c * d * q ^ 2 by ring,
    show 1 - d * q * a * q * b * q * c = 1 - a * b * c * d * q ^ 3 by ring,
    show 1 - b * q * a = 1 - a * b * q by ring,
    show 1 - c * q * a = 1 - a * c * q by ring,
    show 1 - c * q * b = 1 - b * c * q by ring,
    show 1 - d * q * a = 1 - a * d * q by ring,
    show 1 - d * q * b = 1 - b * d * q by ring,
    show 1 - d * q * c = 1 - c * d * q by ring]
  congr 1
  simp only [one_pow, one_mul, div_eq_mul_inv, mul_inv]
  ac_rfl

omit [CharZero K] in
private lemma phiPoly_smul_sr (c : K) (A : AWQuintic K) (t : K) :
    (c • A).phiPoly t = c ^ 3 * A.phiPoly t := by
  simp only [AWQuintic.phiPoly_def, AWQuintic.smul_a0, AWQuintic.smul_a1, AWQuintic.smul_a2,
    AWQuintic.smul_a3, AWQuintic.smul_a4]
  ring

private lemma awEigenFunctional_mul_awShiftWeight_of_a0_ne_zero {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K} (ha0 : A.a0 ≠ 0)
    (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) (f : K[X]) :
    awEigenFunctional r A (awShiftWeight A * f) =
      awShiftWeightRatio r A * awEigenFunctional r (A.shift r 2) f := by
  let q := r ^ 2
  let L := AlgebraicClosure K
  let φ : K →+* L := algebraMap K L
  apply φ.injective
  have hφr0 : φ r ≠ 0 := fun h ↦ hr0 (φ.injective (h.trans (map_zero φ).symm))
  have hφr_pow : ∀ m : ℕ, 1 ≤ m → (φ r ^ 2) ^ m ≠ 1 := fun m hm h ↦ by
    apply hr_pow m hm
    apply φ.injective
    simpa [map_pow, map_one] using h
  have hφA : ∀ m : ℕ, (A.map φ).a0 ≠ (A.map φ).a4 * (φ r ^ 2) ^ m := fun m h ↦ by
    apply hA m
    apply φ.injective
    simpa [AWQuintic.map, map_mul, map_pow] using h
  have hφA_shift : ∀ m : ℕ, (A.shift r 2).a0 ≠ (A.shift r 2).a4 * (r ^ 2) ^ m :=
    awShift_nonres_sr hA 2
  have hφa0 : (A.map φ).a0 ≠ 0 := fun h ↦ ha0 (φ.injective (h.trans (map_zero φ).symm))
  obtain ⟨a, b, c, d, hfac⟩ := awQuintic_ofRoots_of_isAlgClosed (A.map φ) hφa0
  let A₀ : AWQuintic L := AWQuintic.ofRoots 1 a b c d
  have hsmul : A.map φ = (A.map φ).a0 • A₀ := by
    rw [hfac]
    ext <;> simp [A₀, AWQuintic.ofRoots_def]
  have hA₀ : ∀ m : ℕ, A₀.a0 ≠ A₀.a4 * (φ r ^ 2) ^ m := fun m h ↦ by
    apply hφA m
    rw [hsmul]
    simp only [AWQuintic.smul_a0, AWQuintic.smul_a4, h, mul_assoc]
  have hw_smul : awShiftWeight (A.map φ) = C ((A.map φ).a0 ^ 2) * awShiftWeight A₀ := by
    conv_lhs => rw [hsmul]
    rw [awShiftWeight_smul]
  rw [awEigenFunctional_map φ hr0 hr_pow hA, Polynomial.map_mul, map_awShiftWeight]
  conv_rhs => rw [map_mul, awEigenFunctional_map φ hr0 hr_pow hφA_shift]
  have hmap_shift : (A.shift r 2).map φ = (A.map φ).shift (φ r) 2 := by
    ext <;> simp [AWQuintic.map, AWQuintic.shift_def]
  rw [hmap_shift, hw_smul, mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul]
  rw [hsmul, awEigenFunctional_smul (φ r) hφa0 A₀]
  have hshift_smul : ((A.map φ).a0 • A₀).shift (φ r) 2 =
      (A.map φ).a0 • (A₀.shift (φ r) 2) := by
    ext <;> simp [AWQuintic.shift_def, mul_left_comm]
  rw [hshift_smul, awEigenFunctional_smul (φ r) hφa0 (A₀.shift (φ r) 2)]
  rw [awEigenFunctional_mul_awShiftWeight_ofRoots hφr0 hφr_pow a b c d hA₀ (f.map φ)]
  have hphi_map : ∀ t : K, (A.map φ).phiPoly (φ t) = φ (A.phiPoly t) := fun t ↦ by
    simp only [AWQuintic.phiPoly_def, AWQuintic.map, map_sub, map_add, map_mul, map_pow,
      map_ofNat]
  have hφd0 : A₀.a0 - A₀.a4 ≠ 0 := sub_ne_zero.mpr (by simpa using hA₀ 0)
  have hφd1 : A₀.a0 - A₀.a4 * (φ r ^ 2) ≠ 0 := sub_ne_zero.mpr (by simpa using hA₀ 1)
  have hφd2 : A₀.a0 - A₀.a4 * (φ r ^ 2) ^ 2 ≠ 0 := sub_ne_zero.mpr (by simpa using hA₀ 2)
  have hφd3 : A₀.a0 - A₀.a4 * (φ r ^ 2) ^ 3 ≠ 0 := sub_ne_zero.mpr (by simpa using hA₀ 3)
  have h1 := phiPoly_smul_sr (A.map φ).a0 A₀ 1
  have h2 := phiPoly_smul_sr (A.map φ).a0 A₀ (φ q)
  rw [← hsmul, ← map_one φ, hphi_map 1, map_one] at h1
  rw [← hsmul, hphi_map q, show φ q = φ r ^ 2 by simp [q]] at h2
  have hφ_ratio : φ (awShiftWeightRatio r A) =
      (A.map φ).a0 ^ 2 * awShiftWeightRatio (φ r) A₀ := by
    simp only [awShiftWeightRatio]
    rw [map_div₀, map_mul, h1, h2]
    have ha0_eq : (A.map φ).a0 = φ A.a0 := rfl
    have ha4_eq : (A.map φ).a4 = φ A.a4 := rfl
    have hsmul_a0 : (A.map φ).a0 = (A.map φ).a0 * A₀.a0 := by simp [A₀, AWQuintic.ofRoots_def]
    have hsmul_a4 : (A.map φ).a4 = (A.map φ).a0 * A₀.a4 := by
      have := congrArg AWQuintic.a4 hsmul
      simpa using this
    simp only [map_mul, map_sub, map_pow, ← ha0_eq, ← ha4_eq,
      show φ (r ^ 2) = φ r ^ 2 by simp]
    rw [hsmul_a4]
    conv_lhs => rw [hsmul_a0]
    have hA₀_one : A₀.a0 = 1 := rfl
    rw [hA₀_one] at hφd0 hφd1 hφd2 hφd3 ⊢
    field_simp [hφa0, hφd0, hφd1, hφd2, hφd3]
  rw [← hsmul, hφ_ratio]
  ring

omit [CharZero K] in
private lemma phiPoly_rev_one (A : AWQuintic K) : A.rev.phiPoly 1 = A.phiPoly 1 := by
  simp only [AWQuintic.phiPoly_def, AWQuintic.rev]
  ring

omit [CharZero K] in
private lemma phiPoly_rev_inv_sq {r : K} (hr0 : r ≠ 0) (A : AWQuintic K) :
    A.rev.phiPoly (r⁻¹ ^ 2) = (r ^ 2)⁻¹ ^ 6 * A.phiPoly (r ^ 2) := by
  simp only [AWQuintic.phiPoly_def, AWQuintic.rev]
  field_simp [hr0]
  ring

private lemma awEigenFunctional_mul_awShiftWeight {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K}
    (hA04 : A.a0 ≠ 0 ∨ A.a4 ≠ 0) (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) (f : K[X]) :
    awEigenFunctional r A (awShiftWeight A * f) =
      awShiftWeightRatio r A * awEigenFunctional r (A.shift r 2) f := by
  rcases hA04 with ha0 | ha4
  · exact awEigenFunctional_mul_awShiftWeight_of_a0_ne_zero hr0 hr_pow ha0 hA f
  · have hr2 : r ^ 2 ≠ 1 := sq_ne_one_of_pow_sr hr_pow
    have hr_inv0 : r⁻¹ ≠ 0 := inv_ne_zero hr0
    have hr_inv_pow : ∀ m : ℕ, 1 ≤ m → (r⁻¹ ^ 2) ^ m ≠ 1 := fun m hm h ↦ by
      apply hr_pow m hm
      rw [inv_pow, inv_pow, inv_eq_one] at h
      exact h
    have hB_nonres : ∀ m : ℕ, A.rev.a0 ≠ A.rev.a4 * (r⁻¹ ^ 2) ^ m := fun m h ↦ by
      apply hA m
      simp only [AWQuintic.rev, inv_pow] at h
      have h1 : A.a0 = A.a4 * (r ^ 2) ^ m := by
        have := congrArg (· * (r ^ 2) ^ m) h
        field_simp [pow_ne_zero 2 hr0] at this ⊢
        exact this.symm
      exact h1
    have hB_a0 : A.rev.a0 ≠ 0 := ha4
    have hrev := awEigenFunctional_mul_awShiftWeight_of_a0_ne_zero hr_inv0 hr_inv_pow hB_a0
      hB_nonres f
    rw [awShiftWeight_rev, awEigenFunctional_rev_inv hr0 hr2 A] at hrev
    have hr8 : r ^ 8 ≠ 0 := pow_ne_zero 8 hr0
    have hshift_rev : (A.shift r 2).rev = (r ^ 8) • (A.rev.shift r⁻¹ 2) := by
      ext <;> simp only [AWQuintic.rev, AWQuintic.shift_def, AWQuintic.smul_a0,
        AWQuintic.smul_a1, AWQuintic.smul_a2, AWQuintic.smul_a3, AWQuintic.smul_a4]
      · norm_num
      · norm_num; field_simp [hr0]
      · norm_num; field_simp [hr0]
      · norm_num; field_simp [hr0]
      · norm_num; field_simp [hr0]
    have hfunc_shift : awEigenFunctional r⁻¹ (A.rev.shift r⁻¹ 2) f =
        awEigenFunctional r (A.shift r 2) f := by
      rw [← awEigenFunctional_smul r⁻¹ hr8 (A.rev.shift r⁻¹ 2) f, ← hshift_rev,
        awEigenFunctional_rev_inv hr0 hr2]
    rw [hfunc_shift] at hrev
    rw [hrev]
    congr 1
    simp only [awShiftWeightRatio]
    rw [phiPoly_rev_one, phiPoly_rev_inv_sq hr0]
    have hd0 : A.a0 - A.a4 ≠ 0 := sub_ne_zero.mpr (by simpa using hA 0)
    have hd1 : A.a0 - A.a4 * (r ^ 2) ≠ 0 := sub_ne_zero.mpr (by simpa using hA 1)
    have hd2 : A.a0 - A.a4 * (r ^ 2) ^ 2 ≠ 0 := sub_ne_zero.mpr (by simpa using hA 2)
    have hd3 : A.a0 - A.a4 * (r ^ 2) ^ 3 ≠ 0 := sub_ne_zero.mpr (by simpa using hA 3)
    have hBd0 : A.rev.a0 - A.rev.a4 ≠ 0 := sub_ne_zero.mpr (by simpa using hB_nonres 0)
    have hBd1 : A.rev.a0 - A.rev.a4 * r⁻¹ ^ 2 ≠ 0 :=
      sub_ne_zero.mpr (by simpa using hB_nonres 1)
    have hBd2 : A.rev.a0 - A.rev.a4 * (r⁻¹ ^ 2) ^ 2 ≠ 0 :=
      sub_ne_zero.mpr (by simpa using hB_nonres 2)
    have hBd3 : A.rev.a0 - A.rev.a4 * (r⁻¹ ^ 2) ^ 3 ≠ 0 :=
      sub_ne_zero.mpr (by simpa using hB_nonres 3)
    have hdenL : (A.rev.a0 - A.rev.a4) * (A.rev.a0 - A.rev.a4 * r⁻¹ ^ 2) *
        (A.rev.a0 - A.rev.a4 * (r⁻¹ ^ 2) ^ 2) * (A.rev.a0 - A.rev.a4 * (r⁻¹ ^ 2) ^ 3) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hBd0 hBd1) hBd2) hBd3
    have hdenR : (A.a0 - A.a4) * (A.a0 - A.a4 * r ^ 2) * (A.a0 - A.a4 * (r ^ 2) ^ 2) *
        (A.a0 - A.a4 * (r ^ 2) ^ 3) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hd0 hd1) hd2) hd3
    rw [div_eq_div_iff hdenL hdenR]
    simp only [AWQuintic.rev]
    field_simp [hr0]
    ring

private lemma awEigenFunctional_mul_awEvenShiftWeight {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K}
    (hA04 : A.a0 ≠ 0 ∨ A.a4 ≠ 0) (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m)
    (hphi : ∀ t : ℕ, A.phiPoly ((r ^ 2) ^ t) ≠ 0) (s : ℕ) :
    ∃ κ : K, κ ≠ 0 ∧ ∀ f : K[X],
      awEigenFunctional r A (awEvenShiftWeight r A s * f) =
        κ * awEigenFunctional r (A.shift r (2 * (s : ℤ))) f := by
  induction s with
  | zero =>
      refine ⟨1, one_ne_zero, fun f ↦ ?_⟩
      simp [awEvenShiftWeight, AWQuintic.shift_def]
  | succ s ih =>
      obtain ⟨κ, hκ, hih⟩ := ih
      let As := A.shift r (2 * (s : ℤ))
      have hAs04 : As.a0 ≠ 0 ∨ As.a4 ≠ 0 := by
        rcases hA04 with ha0 | ha4
        · exact Or.inl ha0
        · exact Or.inr (mul_ne_zero (zpow_ne_zero _ hr0) ha4)
      have hAs_nonres : ∀ m : ℕ, As.a0 ≠ As.a4 * (r ^ 2) ^ m :=
        awShift_nonres_sr hA (2 * s)
      have hphi_s1 : As.phiPoly 1 ≠ 0 := by
        have h1 := AWQuintic.phiPoly_shift r A (2 * (s : ℤ))
        have h2 : (r ^ 2) ^ (2 * (s : ℤ)) = (r ^ 2) ^ (2 * s) := by
          rw [show (2 * (s : ℤ)) = ((2 * s : ℕ) : ℤ) by omega, zpow_natCast]
        dsimp only [As]
        rw [h1, h2]
        exact hphi (2 * s)
      have hphi_sq : As.phiPoly (r ^ 2) ≠ 0 := by
        have h1 := AWQuintic.phiPoly_shift r A (2 * (s : ℤ) + 1)
        have h2 : As.shift r 1 = A.shift r (2 * (s : ℤ) + 1) := awShift_add_sr hr0 A _ 1
        have h3 := AWQuintic.phiPoly_shift r As 1
        have h4 : (r ^ 2) ^ (2 * (s : ℤ) + 1) = (r ^ 2) ^ (2 * s + 1) := by
          rw [show (2 * (s : ℤ) + 1) = ((2 * s + 1 : ℕ) : ℤ) by omega, zpow_natCast]
        rw [zpow_one] at h3
        rw [← h3, h2, h1, h4]
        exact hphi (2 * s + 1)
      have hc_step : awShiftWeightRatio r As ≠ 0 := by
        refine div_ne_zero (mul_ne_zero hphi_s1 hphi_sq) ?_
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
        · exact sub_ne_zero.mpr (by simpa using hAs_nonres 0)
        · exact sub_ne_zero.mpr (by simpa using hAs_nonres 1)
        · exact sub_ne_zero.mpr (by simpa using hAs_nonres 2)
        · exact sub_ne_zero.mpr (by simpa using hAs_nonres 3)
      refine ⟨κ * awShiftWeightRatio r As, mul_ne_zero hκ hc_step, fun f ↦ ?_⟩
      have hmul_w : awEvenShiftWeight r A (s + 1) =
          awEvenShiftWeight r A s * awShiftWeight As := by
        rw [awEvenShiftWeight, Finset.prod_range_succ, ← awEvenShiftWeight]
      have hshift_eq : As.shift r 2 = A.shift r (2 * ((s + 1 : ℕ) : ℤ)) := by
        rw [awShift_add_sr hr0 A (2 * (s : ℤ)) 2,
          show (2 * (s : ℤ) + 2) = 2 * ((s + 1 : ℕ) : ℤ) by omega]
      rw [hmul_w, mul_assoc, hih,
        awEigenFunctional_mul_awShiftWeight hr0 hr_pow hAs04 hAs_nonres f, hshift_eq]
      ring

omit [CharZero K] in
private lemma apply_mul_eq_zero_of_natDegree_lt_sr {L : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    (hp : IsOrthogonalFamily L p) :
    ∀ {n : ℕ} {q : K[X]}, (q = 0 ∨ q.natDegree < n) → L (q * p n) = 0 := by
  suffices h : ∀ (d : ℕ) {n : ℕ} {q : K[X]}, d ≤ n → (q = 0 ∨ q.natDegree < d) → L (q * p n) = 0
    from fun {n q} hq ↦ h n le_rfl hq
  intro d
  induction d with
  | zero =>
      intro n q _ hq
      rcases hq with rfl | hlt
      · simp
      · omega
  | succ d ih =>
      intro n q hdn hq
      rcases hq with rfl | hlt
      · simp
      · by_cases hlt' : q.natDegree < d
        · exact ih (by omega) (Or.inr hlt')
        · have hdeg : q.natDegree = d := by omega
          let c : K := q.leadingCoeff / (p d).leadingCoeff
          let q' : K[X] := q - C c * p d
          have hq'_lt : q' = 0 ∨ q'.natDegree < d := by
            by_cases h0 : q' = 0
            · exact Or.inl h0
            · refine Or.inr (lt_of_le_of_ne ((natDegree_sub_le _ _).trans (max_le hdeg.le
                ((natDegree_C_mul_le _ _).trans (hp.natDegree_eq d).le))) ?_)
              intro heq
              have hlc := leadingCoeff_ne_zero.mpr h0
              rw [leadingCoeff, heq] at hlc
              apply hlc
              have hpd : (p d).coeff d = (p d).leadingCoeff := by
                rw [leadingCoeff, hp.natDegree_eq d]
              have hqd : q.coeff d = q.leadingCoeff := by rw [leadingCoeff, hdeg]
              rw [coeff_sub, coeff_C_mul, hqd, hpd]
              dsimp only [c]
              rw [div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr (hp.ne_zero d)), sub_self]
          have hdecomp : q * p n = q' * p n + C c * (p d * p n) := by dsimp only [q']; ring
          rw [hdecomp, map_add, ih (by omega) hq'_lt, zero_add, ← smul_eq_C_mul, map_smul,
            hp.apply_mul_eq_zero (by omega : d ≠ n), smul_zero]

private lemma awRecC_ne_zero_of_isOrthogonalFamily {L : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    (hp : IsOrthogonalFamily L p) {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K}
    (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) {u : ℕ → K} (hu : ∀ n, u n ≠ 0)
    (hp_eq : ∀ n, p n = C (u n) * awEigenPoly r A n) (n : ℕ) (hn : 1 ≤ n) :
    awRecC r A n ≠ 0 := by
  let Q := awEigenPoly r A
  have hQ_orth : IsOrthogonalFamily L Q := by
    refine ⟨fun m ↦ ⟨natDegree_awEigenPoly r A m, (monic_awEigenPoly r A m).ne_zero⟩, ?_, ?_⟩
    · intro i j hij
      have hi : Q i = C (u i)⁻¹ * p i := by
        rw [hp_eq i, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hu i), map_one, one_mul]
      have hj : Q j = C (u j)⁻¹ * p j := by
        rw [hp_eq j, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hu j), map_one, one_mul]
      rw [hi, hj, mul_mul_mul_comm, ← map_mul, ← smul_eq_C_mul, map_smul,
        hp.apply_mul_eq_zero hij, smul_zero]
    · intro i
      have hi : Q i = C (u i)⁻¹ * p i := by
        rw [hp_eq i, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hu i), map_one, one_mul]
      rw [hi, mul_pow, ← map_pow, ← smul_eq_C_mul, map_smul, smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hu i))) (hp.apply_sq_ne_zero i)
  have hrec := awEigenPoly_threeTerm hr0 hr_pow hA hn
  have hL_mul := congrArg (fun q ↦ L (Q (n - 1) * q)) hrec
  rw [mul_add, mul_add, map_add, map_add,
    hQ_orth.apply_mul_eq_zero (by omega : n - 1 ≠ n + 1), zero_add,
    show Q (n - 1) * (C (awRecB r A n) * Q n) = C (awRecB r A n) * (Q (n - 1) * Q n) by ring,
    ← smul_eq_C_mul, map_smul, hQ_orth.apply_mul_eq_zero (by omega : n - 1 ≠ n), smul_zero,
    zero_add, show Q (n - 1) * (C (awRecC r A n) * Q (n - 1)) =
      C (awRecC r A n) * (Q (n - 1) ^ 2) by ring, ← smul_eq_C_mul, map_smul, smul_eq_mul]
    at hL_mul
  have hdiff : (X * Q (n - 1) - Q n) = 0 ∨ (X * Q (n - 1) - Q n).natDegree < n := by
    by_cases h0 : X * Q (n - 1) - Q n = 0
    · exact Or.inl h0
    · refine Or.inr (lt_of_le_of_ne ?_ ?_)
      · refine (natDegree_sub_le _ _).trans (max_le ?_ (natDegree_awEigenPoly r A n).le)
        refine (natDegree_mul_le).trans ?_
        rw [natDegree_X, natDegree_awEigenPoly]
        omega
      · intro heq
        have hlc := leadingCoeff_ne_zero.mpr h0
        rw [leadingCoeff, heq] at hlc
        apply hlc
        have h1 : (X * Q (n - 1)).coeff n = 1 := by
          have hn1 : n = (n - 1) + 1 := by omega
          conv_lhs => arg 2; rw [hn1]
          rw [mul_comm, coeff_mul_X]
          have hmon := (monic_awEigenPoly r A (n - 1)).leadingCoeff
          rwa [leadingCoeff, natDegree_awEigenPoly] at hmon
        have h2 : (Q n).coeff n = 1 := by
          have hmon := (monic_awEigenPoly r A n).leadingCoeff
          rwa [leadingCoeff, natDegree_awEigenPoly] at hmon
        rw [coeff_sub, h1, h2, sub_self]
  have hL_eq : L (Q (n - 1) * (X * Q n)) = L (Q n ^ 2) := by
    have hdecomp : Q (n - 1) * (X * Q n) = (X * Q (n - 1) - Q n) * Q n + Q n ^ 2 := by ring
    rw [hdecomp, map_add, apply_mul_eq_zero_of_natDegree_lt_sr hQ_orth hdiff, zero_add]
  rw [hL_eq] at hL_mul
  intro hc0
  rw [hc0, zero_mul] at hL_mul
  exact hQ_orth.apply_sq_ne_zero n hL_mul

private lemma phiPoly_pow_ne_zero_of_isOrthogonalFamily {L : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    (hp : IsOrthogonalFamily L p) {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K}
    (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) {u : ℕ → K} (hu : ∀ n, u n ≠ 0)
    (hp_eq : ∀ n, p n = C (u n) * awEigenPoly r A n) (t : ℕ) :
    A.phiPoly ((r ^ 2) ^ t) ≠ 0 := by
  have hC := awRecC_ne_zero_of_isOrthogonalFamily hp hr0 hr_pow hA hu hp_eq (t + 1) (by omega)
  cases t with
  | zero =>
      rw [awRecC_one] at hC
      intro h0
      rw [pow_zero] at h0
      apply hC
      simp only [h0, mul_zero, zero_div]
  | succ t =>
      rw [awRecC_succ_succ] at hC
      intro h0
      rw [pow_succ'] at h0
      apply hC
      simp [h0]

private lemma awDeriv_C_mul_iter_sr (r c : K) (p : K[X]) (m : ℕ) :
    (awDeriv r)^[m] (C c * p) = C c * (awDeriv r)^[m] p := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih]

omit [CharZero K] in
private lemma fourier_eq_sum_of_isOrthogonalFamily {L : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    (hp : IsOrthogonalFamily L p) :
    ∀ (N : ℕ) (f : K[X]), f.natDegree ≤ N →
      f = ∑ m ∈ Finset.range (N + 1), C (L (f * p m) / L (p m ^ 2)) * p m := by
  intro N
  induction N with
  | zero =>
      intro f hf
      rw [Finset.sum_range_one, eq_C_of_natDegree_le_zero hf]
      set c0 : K := (p 0).coeff 0
      have h0 : p 0 = C c0 := eq_C_of_natDegree_le_zero (hp.natDegree_eq 0).le
      have hc0 : c0 ≠ 0 := fun h ↦ hp.ne_zero 0 (by rw [h0, h, map_zero])
      have hL1 : L 1 ≠ 0 := by
        have hsq := hp.apply_sq_ne_zero 0
        rw [h0, ← map_pow, ← mul_one (C (c0 ^ 2)), ← smul_eq_C_mul, map_smul, smul_eq_mul] at hsq
        exact right_ne_zero_of_mul hsq
      have hnum : L (C (f.coeff 0) * p 0) = f.coeff 0 * c0 * L 1 := by
        rw [h0, ← map_mul, ← mul_one (C (f.coeff 0 * c0)), ← smul_eq_C_mul, map_smul, smul_eq_mul]
      have hden : L (p 0 ^ 2) = c0 ^ 2 * L 1 := by
        rw [h0, ← map_pow, ← mul_one (C (c0 ^ 2)), ← smul_eq_C_mul, map_smul, smul_eq_mul]
      rw [hnum, hden]
      conv_rhs => rw [h0, ← map_mul]
      congr 1
      field_simp [hc0, hL1]
  | succ N ih =>
      intro f hf
      let a_top : K := L (f * p (N + 1)) / L (p (N + 1) ^ 2)
      let f' : K[X] := f - C a_top * p (N + 1)
      have hf'_deg : f'.natDegree ≤ N := by
        have hP_deg : (p (N + 1)).natDegree = N + 1 := hp.natDegree_eq (N + 1)
        have hP_ne : p (N + 1) ≠ 0 := hp.ne_zero (N + 1)
        have hP_plc : (p (N + 1)).coeff (N + 1) ≠ 0 := by
          have h := leadingCoeff_ne_zero.mpr hP_ne
          rwa [leadingCoeff, hP_deg] at h
        by_cases hf0 : f' = 0
        · simp [hf0]
        · refine Nat.lt_succ_iff.mp (lt_of_le_of_ne ((natDegree_sub_le _ _).trans (max_le hf
            ((natDegree_C_mul_le _ _).trans hP_deg.le))) ?_)
          intro hEq
          have hP_sum : p (N + 1) = C ((p (N + 1)).coeff (N + 1)) * X ^ (N + 1) +
              ∑ i ∈ Finset.range (N + 1), C ((p (N + 1)).coeff i) * X ^ i := by
            conv_lhs => rw [as_sum_range_C_mul_X_pow (p (N + 1)), hP_deg]
            rw [Finset.sum_range_succ, add_comm]
          have hf_sum : f = C (f.coeff (N + 1)) * X ^ (N + 1) +
              ∑ i ∈ Finset.range (N + 1), C (f.coeff i) * X ^ i := by
            conv_lhs => rw [as_sum_range_C_mul_X_pow f]
            have hsub : f.natDegree + 1 ≤ N + 2 := by omega
            have hex : ∑ i ∈ Finset.range (N + 2), C (f.coeff i) * X ^ i =
                ∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff i) * X ^ i := by
              symm
              refine Finset.sum_subset (Finset.range_mono hsub) fun i _ hi2 ↦ ?_
              simp only [Finset.mem_range, not_lt] at hi2
              rw [coeff_eq_zero_of_natDegree_lt hi2, map_zero, zero_mul]
            rw [← hex, Finset.sum_range_succ, add_comm]
          let s2 : K[X] := ∑ i ∈ Finset.range (N + 1), C ((p (N + 1)).coeff i) * X ^ i
          have hP_sum' : p (N + 1) = C ((p (N + 1)).coeff (N + 1)) * X ^ (N + 1) + s2 := hP_sum
          have hX : X ^ (N + 1) = C ((p (N + 1)).coeff (N + 1))⁻¹ * (p (N + 1) - s2) := by
            conv_rhs => arg 2; arg 1; rw [hP_sum']
            rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hP_plc,
              map_one, one_mul]
          let s1 : K[X] := ∑ i ∈ Finset.range (N + 1), C (f.coeff i) * X ^ i
          let tail : K[X] := s1 - C (f.coeff (N + 1) / (p (N + 1)).coeff (N + 1)) * s2
          have hf2 : f = C (f.coeff (N + 1) / (p (N + 1)).coeff (N + 1)) * p (N + 1) + tail := by
            conv_lhs => rw [hf_sum, hX]
            have hc_eq : C (f.coeff (N + 1) / (p (N + 1)).coeff (N + 1)) =
                C (f.coeff (N + 1)) * C ((p (N + 1)).coeff (N + 1))⁻¹ := by
              rw [div_eq_mul_inv, map_mul]
            dsimp only [tail, s1, s2]
            rw [hc_eq]
            ring
          have hs1_deg : s1.natDegree ≤ N :=
            natDegree_sum_le_of_forall_le (Finset.range (N + 1)) (fun i ↦ C (f.coeff i) * X ^ i)
              fun i hi ↦ (natDegree_C_mul_le _ _).trans (by
                simp only [Finset.mem_range] at hi; exact (natDegree_X_pow_le i).trans (by omega))
          have hs2_deg : s2.natDegree ≤ N :=
            natDegree_sum_le_of_forall_le (Finset.range (N + 1))
              (fun i ↦ C ((p (N + 1)).coeff i) * X ^ i) fun i hi ↦
              (natDegree_C_mul_le _ _).trans (by
                simp only [Finset.mem_range] at hi; exact (natDegree_X_pow_le i).trans (by omega))
          have htail_lt : tail = 0 ∨ tail.natDegree < N + 1 := by
            by_cases hz : tail = 0
            · exact Or.inl hz
            · refine Or.inr ((natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_))
              · omega
              · exact (natDegree_C_mul_le _ _).trans_lt (by omega)
          have hmul_L : L (f * p (N + 1)) =
              (f.coeff (N + 1) / (p (N + 1)).coeff (N + 1)) * L (p (N + 1) ^ 2) := by
            conv_lhs => rw [hf2, add_mul, map_add]
            rw [apply_mul_eq_zero_of_natDegree_lt_sr hp htail_lt, add_zero, mul_assoc, ← sq,
              ← smul_eq_C_mul, map_smul, smul_eq_mul]
          have hcoeff : f.coeff (N + 1) = a_top * (p (N + 1)).coeff (N + 1) := by
            dsimp only [a_top]
            rw [hmul_L, mul_div_cancel_right₀ _ (hp.apply_sq_ne_zero (N + 1)),
              div_mul_cancel₀ _ hP_plc]
          have hlc := leadingCoeff_ne_zero.mpr hf0
          rw [leadingCoeff, hEq] at hlc
          apply hlc
          simp [f', hcoeff]
      have hf'_orth : ∀ m ∈ Finset.range (N + 1), L (f' * p m) = L (f * p m) := fun m hm ↦ by
        simp only [Finset.mem_range] at hm
        have hne : N + 1 ≠ m := by omega
        dsimp only [f']
        rw [sub_mul, map_sub, mul_assoc, ← smul_eq_C_mul, map_smul, hp.apply_mul_eq_zero hne,
          smul_zero, sub_zero]
      have ih' := ih f' hf'_deg
      have hsum_eq : ∑ m ∈ Finset.range (N + 1), C (L (f' * p m) / L (p m ^ 2)) * p m =
          ∑ m ∈ Finset.range (N + 1), C (L (f * p m) / L (p m ^ 2)) * p m :=
        Finset.sum_congr rfl fun m hm ↦ by rw [hf'_orth m hm]
      rw [hsum_eq] at ih'
      have hf_eq : f = f' + C a_top * p (N + 1) := by simp [f']
      conv_lhs => rw [hf_eq, ih']
      rw [← Finset.sum_range_succ]

/-- **Even-Order Structure Relation Converse (given `IsAskeyWilsonFamily`)**:
If `(p_n)` is an Askey–Wilson family orthogonal with respect to `L₁`, and
`(D_q^{2s} p_{n+2s})` (`s ≥ 1`) is orthogonal with respect to `L₂`, then there exists a nonzero
polynomial `π : K[X]` of degree at most `4 * s` (not depending on `n`) satisfying the `m = 2 * s`
structure relation `π * D_q^{2s} p_{n+2s} = ∑_{j=0}^{4s} c_{n,j} p_{n+j}` with `c_{n,0} ≠ 0`. -/
theorem structureRelation_converse_even_of_isAskeyWilsonFamily {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {L₁ L₂ : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    (hp : IsOrthogonalFamily L₁ p) (hAW : IsAskeyWilsonFamily r p) {s : ℕ} (_hs : 1 ≤ s)
    (hpk : IsOrthogonalFamily L₂ (fun n ↦ (awDeriv r)^[2 * s] (p (n + 2 * s)))) :
    ∃ π : K[X], π ≠ 0 ∧ π.natDegree ≤ 4 * s ∧ ∀ n : ℕ,
      ∃ c : Fin (2 * (2 * s) + 1) → K, c ⟨0, by omega⟩ ≠ 0 ∧
        π * (awDeriv r)^[2 * s] (p (n + 2 * s)) =
          ∑ j : Fin (2 * (2 * s) + 1), C (c j) * p (n + j.1) := by
  rcases hAW with ⟨A, hA04, hA_nonres, hpu⟩
  choose u hu hpu_eq using hpu
  have hphi := phiPoly_pow_ne_zero_of_isOrthogonalFamily hp hr0 hr_pow hA_nonres hu hpu_eq
  obtain ⟨κ, hκ, hweight⟩ :=
    awEigenFunctional_mul_awEvenShiftWeight hr0 hr_pow hA04 hA_nonres hphi s
  let π := awEvenShiftWeight r A s
  have hπ_deg : π.natDegree ≤ 4 * s := natDegree_awEvenShiftWeight_le r A s
  have hL₁_eq : L₁ = L₁ 1 • awEigenFunctional r A :=
    awEigenFunctional_eq_smul_of_orthogonal hp hu hpu_eq
  have hL₁_one : L₁ 1 ≠ 0 := by
    have h0 := hp.apply_sq_ne_zero 0
    have hp0 : p 0 = C (u 0) := by simpa using hpu_eq 0
    rw [hp0, sq, ← map_mul, ← mul_one (C (u 0 * u 0)), ← smul_eq_C_mul, map_smul,
      smul_eq_mul] at h0
    exact right_ne_zero_of_mul h0
  let B := A.shift r (2 * (s : ℤ))
  have hγF : ∀ n, awGammaFact r n ≠ 0 := fun n ↦
    awGammaFact_ne_zero hr0 (sq_ne_one_of_pow_sr hr_pow)
      fun m hm _ ↦ pow_mul r 2 m ▸ hr_pow m hm
  let Q := awEigenPoly r B
  have hderiv_eq : ∀ n : ℕ, ∃ v : K, v ≠ 0 ∧
      (awDeriv r)^[2 * s] (p (n + 2 * s)) = C v * Q n := by
    intro n
    have h1 := awDeriv_iterate_awEigenPoly hr0 hr_pow hA_nonres n (2 * s)
    refine ⟨u (n + 2 * s) * (awGammaFact r (n + 2 * s) / awGammaFact r n),
      mul_ne_zero (hu (n + 2 * s)) (div_ne_zero (hγF (n + 2 * s)) (hγF n)), ?_⟩
    rw [hpu_eq (n + 2 * s), awDeriv_C_mul_iter_sr, h1, ← mul_assoc, ← map_mul]
    rfl
  have hQ_orth : IsOrthogonalFamily L₂ Q := by
    refine ⟨fun n ↦ ⟨natDegree_awEigenPoly r B n, (monic_awEigenPoly r B n).ne_zero⟩, ?_, ?_⟩
    · intro i j hij
      obtain ⟨vi, hvi, hQi⟩ := hderiv_eq i
      obtain ⟨vj, hvj, hQj⟩ := hderiv_eq j
      have hQi' : Q i = C vi⁻¹ * (awDeriv r)^[2 * s] (p (i + 2 * s)) := by
        rw [hQi, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hvi, map_one, one_mul]
      have hQj' : Q j = C vj⁻¹ * (awDeriv r)^[2 * s] (p (j + 2 * s)) := by
        rw [hQj, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hvj, map_one, one_mul]
      rw [hQi', hQj', mul_mul_mul_comm, ← map_mul, ← smul_eq_C_mul, map_smul,
        hpk.apply_mul_eq_zero hij, smul_zero]
    · intro i
      obtain ⟨vi, hvi, hQi⟩ := hderiv_eq i
      have hQi' : Q i = C vi⁻¹ * (awDeriv r)^[2 * s] (p (i + 2 * s)) := by
        rw [hQi, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hvi, map_one, one_mul]
      rw [hQi', mul_pow, ← map_pow, ← smul_eq_C_mul, map_smul, smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hvi)) (hpk.apply_sq_ne_zero i)
  have hL₂_eq : L₂ = L₂ 1 • awEigenFunctional r B := by
    apply LinearMap.ext
    intro q
    simp only [LinearMap.smul_apply, smul_eq_mul]
    refine awEigenPoly_deg_induct (P := fun z ↦ L₂ z = L₂ 1 * awEigenFunctional r B z)
      r B (fun c ↦ ?_) (fun d f f' c _ _ ih hf_eq ↦ ?_) q
    · have hc1 : (C c : K[X]) = c • (1 : K[X]) := by rw [smul_eq_C_mul, mul_one]
      rw [hc1, LinearMap.map_smul, LinearMap.map_smul, awEigenFunctional_one,
        smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
    · have hL₂_succ : L₂ (awEigenPoly r B (d + 1)) = 0 := by
        simpa [Q] using hQ_orth.apply_mul_eq_zero (Nat.zero_ne_add_one d)
      have hsm : C c * awEigenPoly r B (d + 1) = c • awEigenPoly r B (d + 1) := by
        rw [smul_eq_C_mul]
      rw [hf_eq, map_add, map_add, ih, hsm, LinearMap.map_smul]
      simp [hL₂_succ, awEigenFunctional_awEigenPoly_succ]
  have hL₂_one : L₂ 1 ≠ 0 := by
    have h0 := hQ_orth.apply_sq_ne_zero 0
    simpa [Q] using h0
  have hL₁_π : ∀ f : K[X], L₁ (π * f) = (L₁ 1 * κ * (L₂ 1)⁻¹) * L₂ f := fun f ↦ by
    have hL₁f : L₁ (π * f) = L₁ 1 * awEigenFunctional r A (π * f) := by
      conv_lhs => rw [hL₁_eq]
      rfl
    have hL₂f : L₂ f = L₂ 1 * awEigenFunctional r B f := by
      conv_lhs => rw [hL₂_eq]
      rfl
    rw [hL₁f, hweight f, hL₂f]
    dsimp only [B]
    field_simp [hL₂_one]
  have hπ_ne : π ≠ 0 := by
    intro h0
    have h1 := hL₁_π 1
    simp only [h0, zero_mul, map_zero] at h1
    have hne : (L₁ 1 * κ * (L₂ 1)⁻¹) * L₂ 1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hL₁_one hκ) (inv_ne_zero hL₂_one)) hL₂_one
    exact hne h1.symm
  refine ⟨π, hπ_ne, hπ_deg, fun n ↦ ?_⟩
  let qn := (awDeriv r)^[2 * s] (p (n + 2 * s))
  have hqn_deg : qn.natDegree = n := by
    obtain ⟨v, hv, hqv⟩ := hderiv_eq n
    dsimp only [qn]
    rw [hqv, natDegree_C_mul hv, natDegree_awEigenPoly]
  have hprod_deg : (π * qn).natDegree ≤ n + 4 * s := by
    refine (natDegree_mul_le).trans ?_
    omega
  have hexp := fourier_eq_sum_of_isOrthogonalFamily hp (n + 4 * s) (π * qn) hprod_deg
  let d : ℕ → K := fun m ↦ L₁ ((π * qn) * p m) / L₁ (p m ^ 2)
  have hd_lt : ∀ m < n, d m = 0 := fun m hm ↦ by
    dsimp only [d, qn]
    obtain ⟨v, hv, hqv⟩ := hderiv_eq n
    have h1 : L₁ ((π * (awDeriv r)^[2 * s] (p (n + 2 * s))) * p m) =
        L₁ (π * (p m * (awDeriv r)^[2 * s] (p (n + 2 * s)))) := by ring_nf
    rw [h1, hL₁_π (p m * (awDeriv r)^[2 * s] (p (n + 2 * s))), hqv,
      show p m * (C v * Q n) = (C v * p m) * Q n by ring]
    have hpm_lt : C v * p m = 0 ∨ (C v * p m).natDegree < n := by
      by_cases hv0 : C v * p m = 0
      · exact Or.inl hv0
      · exact Or.inr ((natDegree_C_mul_le _ _).trans_lt (by rw [hp.natDegree_eq m]; exact hm))
    rw [apply_mul_eq_zero_of_natDegree_lt_sr hQ_orth hpm_lt, mul_zero, zero_div]
  have hd_eq : d n ≠ 0 := by
    dsimp only [d, qn]
    obtain ⟨v, hv, hqv⟩ := hderiv_eq n
    have h1 : L₁ ((π * (awDeriv r)^[2 * s] (p (n + 2 * s))) * p n) =
        L₁ (π * (p n * (awDeriv r)^[2 * s] (p (n + 2 * s)))) := by ring_nf
    rw [h1, hL₁_π (p n * (awDeriv r)^[2 * s] (p (n + 2 * s))), hqv,
      show p n * (C v * Q n) = (C v * p n) * Q n by ring]
    have hcv_deg : (C v * p n).natDegree = n := by
      rw [natDegree_C_mul hv, hp.natDegree_eq n]
    have hcv_lc : (C v * p n).leadingCoeff = v * (p n).leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C]
    have hdecomp : C v * p n = C (v * (p n).leadingCoeff) * Q n +
        (C v * p n - C (v * (p n).leadingCoeff) * Q n) := by ring
    have hrem_lt : (C v * p n - C (v * (p n).leadingCoeff) * Q n) = 0 ∨
        (C v * p n - C (v * (p n).leadingCoeff) * Q n).natDegree < n := by
      by_cases h0 : C v * p n - C (v * (p n).leadingCoeff) * Q n = 0
      · exact Or.inl h0
      · refine Or.inr (lt_of_le_of_ne ((natDegree_sub_le _ _).trans (max_le hcv_deg.le
          ((natDegree_C_mul_le _ _).trans (natDegree_awEigenPoly r B n).le))) ?_)
        intro hEq
        have hlc := leadingCoeff_ne_zero.mpr h0
        rw [leadingCoeff, hEq] at hlc
        apply hlc
        have hqn1 : (Q n).coeff n = 1 := by
          have := (monic_awEigenPoly r B n).leadingCoeff
          rwa [leadingCoeff, natDegree_awEigenPoly] at this
        have hcvn : (C v * p n).coeff n = v * (p n).leadingCoeff := by
          rw [← hcv_lc, leadingCoeff, hcv_deg]
        rw [coeff_sub, hcvn, map_mul, mul_assoc, coeff_C_mul, coeff_C_mul, hqn1, mul_one, sub_self]
    have hL₂_val : L₂ ((C v * p n) * Q n) = v * (p n).leadingCoeff * L₂ (Q n ^ 2) := by
      rw [hdecomp, add_mul, map_add, apply_mul_eq_zero_of_natDegree_lt_sr hQ_orth hrem_lt,
        add_zero, mul_assoc, ← sq, ← smul_eq_C_mul, map_smul, smul_eq_mul]
    rw [hL₂_val]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hL₁_one hκ) (inv_ne_zero hL₂_one))
      (mul_ne_zero (mul_ne_zero hv (leadingCoeff_ne_zero.mpr (hp.ne_zero n)))
        (hQ_orth.apply_sq_ne_zero n))) (hp.apply_sq_ne_zero n)
  refine ⟨fun j ↦ d (n + j.1), hd_eq, ?_⟩
  rw [hexp]
  have hsplit : n + 4 * s + 1 = n + (2 * (2 * s) + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hzero_head : ∑ m ∈ Finset.range n, C (d m) * p m = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [hd_lt m (Finset.mem_range.mp hm), map_zero, zero_mul]
  rw [hzero_head, zero_add, ← Fin.sum_univ_eq_sum_range]

end WeightRelation

end Papers.arxiv_2202_02637
