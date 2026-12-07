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

public import Papers.arxiv_2202_02637.HahnOperator

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Hahn Second-Order Operator, Cubic Relation, and Eigenpolynomials (`arXiv:2202.02637v3`)

Develops the second-order Hahn difference operator `hahnDiffOp q ω f g`, its eigenvalue
difference formula `hahnEigenval_sub`, parameter-shift intertwining `hahnDeriv_hahnDiffOp`,
the cubic operator identity `hahnDiffOp_cubic_zero`, and the cubic eigenpolynomial relation
`hahnDiffOp_cubic_eigenpoly` uniformly for all `q ≠ 0` (including `q = 1`).
-/

public section

namespace Papers.arxiv_2202_02637

open Polynomial
open scoped Polynomial

section HahnSecondOrder

variable {K : Type*} [Field K]

/-- Second-order Hahn difference operator
`L(p) := τ_{q,ω}⁻¹ (f * D_{q,ω}^2 p + g * D_{q,ω} p)`. -/
noncomputable def hahnDiffOp (q ω : K) (f g : K[X]) : K[X] →ₗ[K] K[X] where
  toFun p := hahnInvShift q ω (f * (hahnDeriv q ω)^[2] p + g * hahnDeriv q ω p)
  map_add' p₁ p₂ := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, map_add, mul_add,
      hahnInvShift_add]
    ring
  map_smul' c p := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, RingHom.id_apply,
      smul_eq_C_mul, hahnDeriv_C_mul]
    rw [show f * (C c * hahnDeriv q ω (hahnDeriv q ω p)) + g * (C c * hahnDeriv q ω p) =
        C c * (f * hahnDeriv q ω (hahnDeriv q ω p) + g * hahnDeriv q ω p) by ring,
      hahnInvShift_mul, hahnInvShift_C]

theorem hahnDiffOp_apply (q ω : K) (f g p : K[X]) :
    hahnDiffOp q ω f g p =
      hahnInvShift q ω (f * (hahnDeriv q ω)^[2] p + g * hahnDeriv q ω p) := by
  rw [hahnDiffOp]; rfl

theorem hahnDiffOp_C_mul (q ω c : K) (f g p : K[X]) :
    hahnDiffOp q ω f g (C c * p) = C c * hahnDiffOp q ω f g p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

@[simp] theorem hahnDiffOp_C (q ω a : K) (f g : K[X]) :
    hahnDiffOp q ω f g (C a) = 0 := by
  simp [hahnDiffOp_apply, Function.iterate_succ_apply']

theorem hahnShift_hahnDiffOp {q : K} (hq0 : q ≠ 0) (ω : K) (f g p : K[X]) :
    hahnShift q ω (hahnDiffOp q ω f g p) =
      f * (hahnDeriv q ω)^[2] p + g * hahnDeriv q ω p :=
  hahnShift_invShift hq0 ω _

theorem hahnDiffOp_one_zero (f g p : K[X]) :
    hahnDiffOp (1 : K) 0 f g p = f * p.derivative.derivative + g * p.derivative := by
  rw [hahnDiffOp_apply, Function.iterate_succ_apply', Function.iterate_one, hahnDeriv_one_zero,
    hahnDeriv_one_zero]
  exact hahnInvShift_one_zero _

/-- Diagonal eigenvalue of `hahnDiffOp q ω f g` on degree `n` when `f.coeff 2 = a2` and
`g.coeff 1 = b1`. -/
def hahnEigenval (q a2 b1 : K) (n : ℕ) : K :=
  (q ^ n)⁻¹ * qInt q n * (a2 * qInt q (n - 1) + b1)

theorem hahnEigenval_def (q a2 b1 : K) (n : ℕ) :
    hahnEigenval q a2 b1 n = (q ^ n)⁻¹ * qInt q n * (a2 * qInt q (n - 1) + b1) := by rfl

@[simp] theorem hahnEigenval_zero (q a2 b1 : K) : hahnEigenval q a2 b1 0 = 0 := by
  simp [hahnEigenval, qInt_zero]

@[simp] theorem hahnEigenval_one (q a2 b1 : K) : hahnEigenval q a2 b1 1 = q⁻¹ * b1 := by
  simp [hahnEigenval, qInt_one, qInt_zero]

private lemma hahnDeriv_sq_eq_zero_of_natDegree_lt_two (q ω : K) {p : K[X]}
    (hp : p.natDegree < 2) : (hahnDeriv q ω)^[2] p = 0 := by
  rcases le_or_gt p.natDegree 0 with h0 | h1
  · have hD : hahnDeriv q ω p = 0 := by
      by_cases hc : p = 0
      · simp [hc]
      · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp (Nat.le_zero.mp h0); simp
    simp [Function.iterate_succ_apply', hD]
  · have hdeg1 : (hahnDeriv q ω p).natDegree = 0 :=
      Nat.le_zero.mp ((natDegree_hahnDeriv_le q ω p).trans (by omega))
    have hc := eq_C_of_natDegree_eq_zero hdeg1
    rw [Function.iterate_succ_apply', Function.iterate_one, hc, hahnDeriv_C]

private lemma hahnDeriv_eq_zero_of_natDegree_eq_zero (q ω : K) {p : K[X]}
    (hp : p.natDegree = 0) : hahnDeriv q ω p = 0 := by
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hp; simp

theorem natDegree_hahnDiffOp_le {q : K} (hq0 : q ≠ 0) (ω : K) {f g : K[X]}
    (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 1) (p : K[X]) :
    (hahnDiffOp q ω f g p).natDegree ≤ p.natDegree := by
  rw [hahnDiffOp_apply, hahnInvShift_natDegree hq0]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · by_cases hp2 : p.natDegree < 2
    · simp [hahnDeriv_sq_eq_zero_of_natDegree_lt_two q ω hp2]
    · have hd1 : (hahnDeriv q ω p).natDegree ≤ p.natDegree - 1 := natDegree_hahnDeriv_le q ω p
      have hd2 : ((hahnDeriv q ω)^[2] p).natDegree ≤ p.natDegree - 2 := by
        rw [Function.iterate_succ_apply', Function.iterate_one]
        exact (natDegree_hahnDeriv_le q ω _).trans (by omega)
      exact (natDegree_mul_le).trans (by omega)
  · by_cases hp1 : p.natDegree = 0
    · simp [hahnDeriv_eq_zero_of_natDegree_eq_zero q ω hp1]
    · exact (natDegree_mul_le).trans (by have := natDegree_hahnDeriv_le q ω p; omega)

private lemma coeff_hahnInvShift_eq_of_natDegree_le {q : K} (_hq0 : q ≠ 0) (ω : K)
    {u : K[X]} {n : ℕ} (hu : u.natDegree ≤ n) :
    (hahnInvShift q ω u).coeff n = (q ^ n)⁻¹ * u.coeff n := by
  have hu_sum : u = ∑ i ∈ Finset.range (n + 1), C (u.coeff i) * X ^ i :=
    as_sum_range_C_mul_X_pow' u (Nat.lt_succ_of_le hu)
  have hcomp : hahnInvShift q ω u =
      ∑ i ∈ Finset.range (n + 1), C (u.coeff i) * (C q⁻¹ * X - C (q⁻¹ * ω)) ^ i := by
    conv_lhs => rw [hu_sum, hahnInvShift_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hahnInvShift_mul, hahnInvShift_C, hahnInvShift_pow, hahnInvShift_X]
  rw [hcomp, finsetSum_coeff]
  rw [Finset.sum_eq_single n]
  · have hlin : C q⁻¹ * X - C (q⁻¹ * ω) = C q⁻¹ * (X - C ω) := by
      simp only [map_mul]; ring
    have hpow : ((X - C ω) ^ n).coeff n = 1 := by
      have hmon : ((X - C ω) ^ n).Monic := (monic_X_sub_C ω).pow n
      have hdeg : ((X - C ω) ^ n).natDegree = n := by simp
      simpa [hdeg] using hmon.coeff_natDegree
    rw [hlin, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul, hpow, mul_one,
      inv_pow, mul_comm]
  · intro i hi hne
    have hin : i < n := by rw [Finset.mem_range] at hi; omega
    have hdeg_lt : (C (u.coeff i) * (C q⁻¹ * X - C (q⁻¹ * ω)) ^ i).natDegree < n := by
      refine lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans ?_) hin
      refine (natDegree_pow_le).trans ?_
      have hlin_deg : (C q⁻¹ * X - C (q⁻¹ * ω)).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans
          (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by rw [natDegree_C]; omega))
      exact (Nat.mul_le_mul_left i hlin_deg).trans (Nat.le_of_eq (mul_one i))
    exact coeff_eq_zero_of_natDegree_lt hdeg_lt
  · intro hn_mem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn_mem

private lemma hahnDeriv_coeff_top {q ω : K} {p : K[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    (hahnDeriv q ω p).coeff (n - 1) = qInt q n * p.coeff n := by
  rcases n with _ | n
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp (Nat.le_zero.mp hp)
    simp [qInt_zero]
  · rw [Nat.add_sub_cancel]
    have hp_sum : p = ∑ i ∈ Finset.range (n + 2), C (p.coeff i) * X ^ i :=
      as_sum_range_C_mul_X_pow' p (by omega)
    conv_lhs => rw [hp_sum]
    simp only [map_sum, hahnDeriv_C_mul, finsetSum_coeff]
    rw [Finset.sum_eq_single (n + 1)]
    · have htop := (coeff_hahnDeriv_X_pow_pred q ω (n + 1) (by omega)).2
      rw [Nat.add_sub_cancel] at htop
      rw [coeff_C_mul, htop, mul_comm]
    · intro i hi hne
      have hin : i ≤ n := by rw [Finset.mem_range] at hi; omega
      rcases i with _ | i
      · simp
      · have hdeg := (coeff_hahnDeriv_X_pow_pred q ω (i + 1) (by omega)).1
        rw [Nat.add_sub_cancel] at hdeg
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega)), mul_zero]
    · intro hn_mem; exact absurd (Finset.mem_range.mpr (by omega)) hn_mem

private lemma eq_lin_of_natDegree_le_one {g : K[X]} (hg : g.natDegree ≤ 1) :
    g = C (g.coeff 1) * X + C (g.coeff 0) := by
  have hs := as_sum_range_C_mul_X_pow' g (by omega : g.natDegree < 2)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hs
  simp only [pow_zero, pow_one, mul_one] at hs
  linear_combination hs

theorem coeff_hahnDiffOp_eq {q : K} (hq0 : q ≠ 0) (ω : K) {f g : K[X]}
    (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 1) {p : K[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    (hahnDiffOp q ω f g p).coeff n = hahnEigenval q (f.coeff 2) (g.coeff 1) n * p.coeff n := by
  have hnum_deg : (f * (hahnDeriv q ω)^[2] p + g * hahnDeriv q ω p).natDegree ≤ n := by
    have h1 := (natDegree_hahnDiffOp_le hq0 ω hf hg p).trans hp
    rwa [hahnDiffOp_apply, hahnInvShift_natDegree hq0] at h1
  rw [hahnDiffOp_apply, coeff_hahnInvShift_eq_of_natDegree_le hq0 ω hnum_deg, coeff_add]
  rcases n with _ | n
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp (Nat.le_zero.mp hp)
    simp [hahnEigenval_zero, Function.iterate_succ_apply']
  · have hf_eq : f = C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
      have hs := as_sum_range_C_mul_X_pow' f (by omega : f.natDegree < 3)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs
      simp only [pow_zero, pow_one, mul_one] at hs
      linear_combination hs
    have hg_eq : g = C (g.coeff 1) * X + C (g.coeff 0) := eq_lin_of_natDegree_le_one hg
    have hDp_deg : (hahnDeriv q ω p).natDegree ≤ n := by
      have := natDegree_hahnDeriv_le q ω p; omega
    have hDp_c : (hahnDeriv q ω p).coeff n = qInt q (n + 1) * p.coeff (n + 1) := by
      simpa using hahnDeriv_coeff_top hp
    have hgc : (g * hahnDeriv q ω p).coeff (n + 1) =
        g.coeff 1 * (qInt q (n + 1) * p.coeff (n + 1)) := by
      conv_lhs => rw [hg_eq, add_mul, mul_assoc]
      rw [coeff_add, coeff_C_mul, coeff_X_mul, hDp_c,
        coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt (by omega)), add_zero]
    have hfc : (f * (hahnDeriv q ω)^[2] p).coeff (n + 1) =
        f.coeff 2 * qInt q (n + 1) * qInt q n * p.coeff (n + 1) := by
      rcases n with _ | n
      · have hD2 : (hahnDeriv q ω)^[2] p = 0 :=
          hahnDeriv_sq_eq_zero_of_natDegree_lt_two q ω (by omega)
        simp [hD2, qInt_zero]
      · have hD2_deg : ((hahnDeriv q ω)^[2] p).natDegree ≤ n := by
          rw [Function.iterate_succ_apply', Function.iterate_one]
          exact (natDegree_hahnDeriv_le q ω _).trans (by omega)
        have hD2_c : ((hahnDeriv q ω)^[2] p).coeff n =
            qInt q (n + 1) * (qInt q (n + 2) * p.coeff (n + 2)) := by
          rw [Function.iterate_succ_apply', Function.iterate_one]
          have h := hahnDeriv_coeff_top (q := q) (ω := ω) hDp_deg
          simpa [hDp_c] using h
        conv_lhs => rw [hf_eq, add_mul, add_mul]
        have hlo1 : (C (f.coeff 1) * X * (hahnDeriv q ω)^[2] p).natDegree < n + 2 :=
          (natDegree_mul_le).trans_lt (by
            have h1 : (C (f.coeff 1) * X).natDegree ≤ 1 :=
              (natDegree_C_mul_le _ _).trans (by simp)
            omega)
        have hlo0 : (C (f.coeff 0) * (hahnDeriv q ω)^[2] p).natDegree < n + 2 :=
          (natDegree_C_mul_le _ _).trans_lt (by omega)
        rw [coeff_add, coeff_add, coeff_eq_zero_of_natDegree_lt hlo1,
          coeff_eq_zero_of_natDegree_lt hlo0, add_zero, add_zero, mul_assoc, coeff_C_mul,
          show X ^ 2 * (hahnDeriv q ω)^[2] p = (hahnDeriv q ω)^[2] p * X ^ 2 by ring,
          coeff_mul_X_pow', ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
          show n + 1 + 1 - 2 = n by omega, hD2_c]
        ring
    rw [hfc, hgc, hahnEigenval, Nat.add_sub_cancel]
    ring

theorem hahnEigenval_sub (q a2 b1 : K) {j k : ℕ} (hjk : j ≤ k) :
    hahnEigenval q a2 b1 k - hahnEigenval q a2 b1 j =
      (q ^ k)⁻¹ * qInt q (k - j) * (a2 * qInt q (j + k - 1) + b1) := by
  by_cases hq0 : q = 0
  · rcases eq_or_lt_of_le hjk with rfl | hlt
    · simp [qInt_zero]
    · rcases j with _ | j <;>
        simp [hahnEigenval, hq0, qInt_zero, zero_pow (by omega : k ≠ 0)]
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · simp [qInt_zero]
  rcases j with _ | j
  · rcases k with _ | k
    · omega
    · simp [hahnEigenval, qInt_zero]
  have hqkj : q ^ k ≠ 0 := pow_ne_zero k hq0
  have h1' : qInt q k = qInt q (k - (j + 1)) + q ^ (k - (j + 1)) * qInt q (j + 1) := by
    have ha := qInt_add_sub q (j + 1) (k - (j + 1))
    rw [show j + 1 + (k - (j + 1)) = k by omega] at ha
    linear_combination ha
  have h3' : qInt q (k - 1) = qInt q j + q ^ j * qInt q (k - (j + 1)) := by
    have ha := qInt_add q j (k - (j + 1))
    rw [show j + (k - (j + 1)) = k - 1 by omega] at ha
    exact ha
  have h4 : qInt q (j + 1 + k - 1) = qInt q (k - 1) + q ^ (k - 1) * qInt q (j + 1) := by
    have ha := qInt_add q (k - 1) (j + 1)
    rw [show k - 1 + (j + 1) = j + 1 + k - 1 by omega] at ha
    exact ha
  have hpow1 : q ^ k = q ^ (j + 1) * q ^ (k - (j + 1)) := by
    rw [← pow_add, show j + 1 + (k - (j + 1)) = k by omega]
  have hpow2 : q ^ (k - (j + 1)) * q ^ j = q ^ (k - 1) := by
    rw [← pow_add, show k - (j + 1) + j = k - 1 by omega]
  simp only [hahnEigenval, Nat.add_sub_cancel]
  field_simp [hq0, hqkj, pow_ne_zero (j + 1) hq0]
  rw [hpow1, h4, h1', h3', ← hpow2]
  ring

end HahnSecondOrder

section HahnShiftAndCubic

variable {K : Type*} [Field K]

/-- One-step parameter shift on `(f, g)` for `hahnDiffOp q ω`:
`(f, g) ↦ (τ_{q,ω} f, D_{q,ω} f + g)`. -/
noncomputable def hahnStepFG (q ω : K) (fg : K[X] × K[X]) : K[X] × K[X] :=
  (hahnShift q ω fg.1, hahnDeriv q ω fg.1 + fg.2)

theorem hahnStepFG_def (q ω : K) (fg : K[X] × K[X]) :
    hahnStepFG q ω fg = (hahnShift q ω fg.1, hahnDeriv q ω fg.1 + fg.2) := by rfl

/-- Inverse one-step parameter shift on `(f, g)` when `q ≠ 0`:
`(f', g') ↦ (τ_{q,ω}⁻¹ f', g' - D_{q,ω}(τ_{q,ω}⁻¹ f'))`. -/
noncomputable def hahnStepFGInv (q ω : K) (fg : K[X] × K[X]) : K[X] × K[X] :=
  (hahnInvShift q ω fg.1, fg.2 - hahnDeriv q ω (hahnInvShift q ω fg.1))

theorem hahnStepFGInv_def (q ω : K) (fg : K[X] × K[X]) :
    hahnStepFGInv q ω fg =
      (hahnInvShift q ω fg.1, fg.2 - hahnDeriv q ω (hahnInvShift q ω fg.1)) := by rfl

theorem hahnStepFG_inv {q : K} (hq0 : q ≠ 0) (ω : K) (fg : K[X] × K[X]) :
    hahnStepFG q ω (hahnStepFGInv q ω fg) = fg := by
  rcases fg with ⟨f', g'⟩
  simp [hahnStepFG, hahnStepFGInv, hahnShift_invShift hq0]

theorem hahnStepFGInv_step {q : K} (hq0 : q ≠ 0) (ω : K) (fg : K[X] × K[X]) :
    hahnStepFGInv q ω (hahnStepFG q ω fg) = fg := by
  rcases fg with ⟨f, g⟩
  simp [hahnStepFG, hahnStepFGInv, hahnInvShift_shift hq0]

theorem hahnStepFG_natDegree {q : K} (hq0 : q ≠ 0) (ω : K) {f g : K[X]}
    (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 1) :
    (hahnStepFG q ω (f, g)).1.natDegree ≤ 2 ∧ (hahnStepFG q ω (f, g)).2.natDegree ≤ 1 := by
  dsimp only [hahnStepFG]
  refine ⟨by rw [hahnShift_natDegree hq0]; exact hf, ?_⟩
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_hahnDeriv_le q ω f).trans (by omega)) hg)

theorem hahnStepFGInv_natDegree {q : K} (hq0 : q ≠ 0) (ω : K) {f g : K[X]}
    (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 1) :
    (hahnStepFGInv q ω (f, g)).1.natDegree ≤ 2 ∧ (hahnStepFGInv q ω (f, g)).2.natDegree ≤ 1 := by
  dsimp only [hahnStepFGInv]
  refine ⟨by rw [hahnInvShift_natDegree hq0]; exact hf, ?_⟩
  exact (natDegree_sub_le _ _).trans
    (max_le hg ((natDegree_hahnDeriv_le q ω _).trans (by
      rw [hahnInvShift_natDegree hq0]; omega)))

theorem hahnStepFG_coeffs {q : K} (ω : K) {f g : K[X]} (hf : f.natDegree ≤ 2) :
    (hahnStepFG q ω (f, g)).1.coeff 2 = q ^ 2 * f.coeff 2 ∧
      (hahnStepFG q ω (f, g)).2.coeff 1 = (1 + q) * f.coeff 2 + g.coeff 1 := by
  have hf_eq : f = C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
    have hs := as_sum_range_C_mul_X_pow' f (by omega : f.natDegree < 3)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs
    simp only [pow_zero, pow_one, mul_one] at hs
    linear_combination hs
  have hsh : hahnShift q ω f =
      C (q ^ 2 * f.coeff 2) * X ^ 2 + C (q * (2 * ω * f.coeff 2 + f.coeff 1)) * X +
        C (ω ^ 2 * f.coeff 2 + ω * f.coeff 1 + f.coeff 0) := by
    conv_lhs => rw [hf_eq]
    simp only [hahnShift_add, hahnShift_mul, hahnShift_C, hahnShift_X, pow_two]
    simp only [map_add, map_mul, map_ofNat]
    ring
  have hDf : hahnDeriv q ω f =
      C ((1 + q) * f.coeff 2) * X + C (ω * f.coeff 2 + f.coeff 1) := by
    conv_lhs => rw [hf_eq]
    simp only [map_add, hahnDeriv_C_mul, hahnDeriv_X, hahnDeriv_C, mul_one, add_zero,
      hahnDeriv_X_pow, Finset.sum_range_succ, Finset.sum_range_zero,
      pow_zero, one_mul, mul_one, pow_one, Nat.sub_self, zero_add]
    simp only [map_add, map_mul, map_one]
    ring
  refine ⟨?_, ?_⟩
  · rw [hahnStepFG, hsh, coeff_add, coeff_add, coeff_C_mul, coeff_X_pow_self, coeff_C_mul,
      coeff_X, coeff_C]
    simp
  · rw [hahnStepFG, hDf, coeff_add, coeff_add, coeff_C_mul_X, coeff_C]
    simp

theorem hahnStepFG_iterate_coeffs {q : K} (hq0 : q ≠ 0) (ω : K) :
    ∀ (s : ℕ) {f g : K[X]}, f.natDegree ≤ 2 → g.natDegree ≤ 1 →
      ((hahnStepFG q ω)^[s] (f, g)).1.natDegree ≤ 2 ∧
      ((hahnStepFG q ω)^[s] (f, g)).2.natDegree ≤ 1 ∧
      ((hahnStepFG q ω)^[s] (f, g)).1.coeff 2 = q ^ (2 * s) * f.coeff 2 ∧
      ((hahnStepFG q ω)^[s] (f, g)).2.coeff 1 = qInt q (2 * s) * f.coeff 2 + g.coeff 1
  | 0, f, g, hf, hg => ⟨hf, hg, by simp, by simp [qInt_zero]⟩
  | s + 1, f, g, hf, hg => by
      obtain ⟨hf_s, hg_s, hc2_s, hc1_s⟩ := hahnStepFG_iterate_coeffs hq0 ω s hf hg
      rw [Function.iterate_succ_apply']
      obtain ⟨hf1, hg1⟩ := hahnStepFG_natDegree hq0 ω hf_s hg_s
      obtain ⟨hc2, hc1⟩ := hahnStepFG_coeffs ω (g := ((hahnStepFG q ω)^[s] (f, g)).2) hf_s
      refine ⟨hf1, hg1, ?_, ?_⟩
      · rw [hc2, hc2_s, ← mul_assoc, ← pow_add, show 2 + 2 * s = 2 * (s + 1) by ring]
      · rw [hc1, hc2_s, hc1_s, show 2 * (s + 1) = 2 * s + 2 by ring, qInt_add, qInt_succ,
          qInt_one, pow_one]
        ring

/-- Parameter-shift intertwining for `hahnDiffOp q ω`:
`D_{q,ω} (L_{f,g}(p)) = q⁻¹ * L_{τ f, D f + g}(D_{q,ω} p) + q⁻¹ g₁ * D_{q,ω} p`. -/
theorem hahnDeriv_hahnDiffOp {q : K} (hq0 : q ≠ 0) (ω : K) {f g : K[X]}
    (hg : g.natDegree ≤ 1) (p : K[X]) :
    hahnDeriv q ω (hahnDiffOp q ω f g p) =
      C q⁻¹ * hahnDiffOp q ω (hahnShift q ω f) (hahnDeriv q ω f + g) (hahnDeriv q ω p) +
        C (q⁻¹ * g.coeff 1) * hahnDeriv q ω p := by
  have hg_eq : g = C (g.coeff 1) * X + C (g.coeff 0) := eq_lin_of_natDegree_le_one hg
  have hDg : hahnDeriv q ω g = C (g.coeff 1) := by
    rw [hg_eq]
    simp [hahnDeriv_C_mul]
  have hτg : hahnShift q ω g = g + C (g.coeff 1) * (C (q - 1) * X + C ω) := by
    conv_lhs => rw [hg_eq]
    simp only [hahnShift_add, hahnShift_mul, hahnShift_C, hahnShift_X]
    rw [map_sub (C : K →+* K[X]) q 1, map_one (C : K →+* K[X])]
    linear_combination hg_eq.symm
  have h1 := hahnDeriv_hahnShift q ω (hahnDiffOp q ω f g p)
  rw [hahnShift_hahnDiffOp hq0] at h1
  have h2 : hahnDeriv q ω (f * (hahnDeriv q ω)^[2] p + g * hahnDeriv q ω p) =
      hahnShift q ω f * (hahnDeriv q ω)^[2] (hahnDeriv q ω p) +
        (hahnDeriv q ω f + g) * hahnDeriv q ω (hahnDeriv q ω p) +
        C (g.coeff 1) * hahnShift q ω (hahnDeriv q ω p) := by
    rw [map_add, hahnDeriv_mul, hahnDeriv_mul, hDg, hτg,
      ← Function.iterate_succ_apply' (hahnDeriv q ω) 2 p,
      ← Function.iterate_succ_apply (hahnDeriv q ω) 2 p,
      Function.iterate_succ_apply' (hahnDeriv q ω) 1 p, Function.iterate_one]
    have hmul := mul_hahnDeriv_eq q ω (hahnDeriv q ω p)
    linear_combination C (g.coeff 1) * hmul
  rw [h2] at h1
  have h3 : hahnInvShift q ω (hahnShift q ω f * (hahnDeriv q ω)^[2] (hahnDeriv q ω p) +
      (hahnDeriv q ω f + g) * hahnDeriv q ω (hahnDeriv q ω p) +
      C (g.coeff 1) * hahnShift q ω (hahnDeriv q ω p)) =
      C q * hahnDeriv q ω (hahnDiffOp q ω f g p) := by
    rw [h1, hahnInvShift_mul, hahnInvShift_C, hahnInvShift_shift hq0]
  have h4 := congrArg (C q⁻¹ * ·) h3
  rw [← mul_assoc (C q⁻¹) (C q), ← map_mul, inv_mul_cancel₀ hq0,
    map_one (C : K →+* K[X]), one_mul] at h4
  rw [← h4]
  simp only [hahnInvShift_add, hahnInvShift_mul, hahnInvShift_C, hahnInvShift_shift hq0,
    mul_add, ← mul_assoc, ← map_mul, hahnDiffOp_apply]

theorem hahnDeriv_iterate_hahnDiffOp {q : K} (hq0 : q ≠ 0) (ω : K) :
    ∀ (s : ℕ) {f g : K[X]}, f.natDegree ≤ 2 → g.natDegree ≤ 1 → ∀ p : K[X],
      (hahnDeriv q ω)^[s] (hahnDiffOp q ω f g p) =
        C ((q ^ s)⁻¹) *
          hahnDiffOp q ω ((hahnStepFG q ω)^[s] (f, g)).1 ((hahnStepFG q ω)^[s] (f, g)).2
            ((hahnDeriv q ω)^[s] p) +
          C (hahnEigenval q (f.coeff 2) (g.coeff 1) s) * (hahnDeriv q ω)^[s] p
  | 0, f, g, _, _, p => by simp [hahnEigenval_zero]
  | s + 1, f, g, hf, hg, p => by
      obtain ⟨hf_s, hg_s, hc2_s, hc1_s⟩ := hahnStepFG_iterate_coeffs hq0 ω s hf hg
      rw [Function.iterate_succ_apply', hahnDeriv_iterate_hahnDiffOp hq0 ω s hf hg p,
        map_add, hahnDeriv_C_mul, hahnDeriv_C_mul, hahnDeriv_hahnDiffOp hq0 ω hg_s,
        Function.iterate_succ_apply' (hahnStepFG q ω) s (f, g),
        Function.iterate_succ_apply' (hahnDeriv q ω) s p]
      have hev : (q ^ s)⁻¹ * (q⁻¹ * ((hahnStepFG q ω)^[s] (f, g)).2.coeff 1) +
          hahnEigenval q (f.coeff 2) (g.coeff 1) s =
          hahnEigenval q (f.coeff 2) (g.coeff 1) (s + 1) := by
        rw [hc1_s]
        rcases s with _ | s
        · simp [hahnEigenval, qInt_zero, qInt_one]
        · simp only [hahnEigenval, Nat.add_sub_cancel]
          have hqs : q ^ (s + 1) ≠ 0 := pow_ne_zero (s + 1) hq0
          have hq_s : qInt q (s + 1) = 1 + q * qInt q s := qInt_succ' q s
          have hq_s1 : qInt q (s + 2) = qInt q (s + 1) + q ^ (s + 1) := qInt_succ q (s + 1)
          have hq_2s : qInt q (2 * (s + 1)) =
              qInt q (s + 1) + q ^ (s + 1) * qInt q (s + 1) := by
            rw [show 2 * (s + 1) = (s + 1) + (s + 1) by ring, qInt_add]
          rw [pow_succ q (s + 1), mul_inv]
          field_simp [hq0, hqs]
          linear_combination f.coeff 2 * (hq_2s - qInt q (s + 1) * hq_s -
            qInt q (s + 1) * hq_s1) - g.coeff 1 * (qInt_succ' q (s + 1))
      rw [mul_add, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul, add_assoc, ← add_mul,
        ← map_add, hev]
      have hq_eq : (q ^ s)⁻¹ * q⁻¹ = (q ^ (s + 1))⁻¹ := by
        rw [pow_succ, mul_inv]
      dsimp only [hahnStepFG]
      rw [hq_eq]

private lemma eq_of_eval_cofinite [Infinite K] (S : Finset K) {p : K[X]}
    (hp : ∀ x : K, x ∉ S → p.eval x = 0) : p = 0 := by
  classical
  by_contra hp0
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (p.roots.toFinset ∪ S)
  rw [Finset.mem_union, not_or, Multiset.mem_toFinset, mem_roots hp0] at hx
  exact hx.1 (hp x hx.2)

private lemma eval_hahnShift (q ω : K) (u : K[X]) (x : K) :
    (hahnShift q ω u).eval x = u.eval (q * x + ω) := by
  have hpow : ∀ m : ℕ, (hahnShift q ω (X ^ m)).eval x = (q * x + ω) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, hahnShift_mul, eval_mul, ih, hahnShift_X, eval_add, eval_mul, eval_C,
          eval_X, pow_succ]
        simp only [eval_C]
  induction u using Polynomial.induction_on' with
  | add f g hf hg => simp [hahnShift_add, hf, hg]
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, hahnShift_mul, hahnShift_C, eval_mul, eval_mul, eval_C,
        eval_C, hpow n, eval_pow, eval_X]

private lemma eval_hahnInvShift {q : K} (hq0 : q ≠ 0) (ω : K) (u : K[X]) (x : K) :
    (hahnInvShift q ω u).eval x = u.eval ((x - ω) / q) := by
  have h := eval_hahnShift q ω (hahnInvShift q ω u) ((x - ω) / q)
  rw [hahnShift_invShift hq0] at h
  have hqx : q * ((x - ω) / q) + ω = x := by field_simp [hq0]; ring
  rw [hqx] at h
  exact h.symm

private lemma eval_hahnDeriv_of_ne {q ω : K} (u : K[X]) {t : K}
    (ht : (q - 1) * t + ω ≠ 0) :
    (hahnDeriv q ω u).eval t = (u.eval (q * t + ω) - u.eval t) / ((q - 1) * t + ω) := by
  have h := congrArg (eval t) (mul_hahnDeriv_eq q ω u)
  simp only [eval_mul, eval_add, eval_C, eval_X, eval_sub, eval_hahnShift] at h
  exact eq_div_of_mul_eq ht (by linear_combination h)

private lemma hahnCubic_k1_eq_zero (q ζ τ ω a2 a1 a0 b1 b0 : K) (hq0 : q ≠ 0) (hζ : ζ ≠ 0)
    (hω : ω = ζ - (q - 1) * τ) :
    let t0_r := q * τ + ω
    let x_r := q ^ 2 * τ + (q + 1) * ω
    let t1_r := q ^ 3 * τ + (q ^ 2 + q + 1) * ω
    let f0 := a2 * t0_r ^ 2 + a1 * t0_r + a0
    let fx := a2 * x_r ^ 2 + a1 * x_r + a0
    let g0 := b1 * t0_r + b0
    let gx := b1 * x_r + b0
    let A1 := f0 / (q ^ 3 * ζ ^ 2)
    let Ax := -f0 * (1 + q) / (q ^ 3 * ζ ^ 2) + g0 / (q * ζ)
    let B1 := -fx * (1 + q) / (q ^ 5 * ζ ^ 2) + gx / (q ^ 2 * ζ)
    let c1 := (1 - q⁻¹) * ω
    let κ := (1 + q) * a2 / q ^ 2 - (1 - q⁻¹) * b1
    let c4 := (1 - q) * b0 + (q + 1) / q * a1 - 2 * (q + 1) * ω / q ^ 2 * a2 +
      (q - 2) / q * ω * b1
    A1 * (B1 * t1_r) + Ax * (A1 * t1_r) -
      (q + q⁻¹) * (A1 * t1_r * B1 + Ax * x_r * A1) +
      (x_r - c1) * (A1 * B1 + Ax * A1) - κ * (A1 * t1_r + x_r * A1) - c4 * A1 = 0 := by
  intro t0_r x_r t1_r f0 fx g0 gx A1 Ax B1 c1 κ c4
  have hclr : q ^ 10 * ζ ^ 4 * (A1 * (B1 * t1_r) + Ax * (A1 * t1_r) -
      (q + q⁻¹) * (A1 * t1_r * B1 + Ax * x_r * A1) +
      (x_r - c1) * (A1 * B1 + Ax * A1) - κ * (A1 * t1_r + x_r * A1) - c4 * A1) = 0 := by
    dsimp only [A1, Ax, B1, c1, κ, c4]
    field_simp [hq0, hζ]
    dsimp only [f0, fx, g0, gx, t1_r, t0_r, x_r]
    rw [hω]; ring
  exact (mul_eq_zero.mp hclr).resolve_left
    (mul_ne_zero (pow_ne_zero 10 hq0) (pow_ne_zero 4 hζ))

private lemma hahnCubic_k0_eq_zero (q ζ τ ω a2 a1 a0 b1 b0 : K) (hq0 : q ≠ 0) (hζ : ζ ≠ 0)
    (hω : ω = ζ - (q - 1) * τ) :
    let t0_r := q * τ + ω
    let x_r := q ^ 2 * τ + (q + 1) * ω
    let f0 := a2 * t0_r ^ 2 + a1 * t0_r + a0
    let fm1 := a2 * τ ^ 2 + a1 * τ + a0
    let g0 := b1 * t0_r + b0
    let gm1 := b1 * τ + b0
    let Ax := -f0 * (1 + q) / (q ^ 3 * ζ ^ 2) + g0 / (q * ζ)
    let A0 := f0 / (q ^ 2 * ζ ^ 2) - g0 / (q * ζ)
    let C0 := -fm1 * (1 + q) / (q * ζ ^ 2) + gm1 / ζ
    let c1 := (1 - q⁻¹) * ω
    let κ := (1 + q) * a2 / q ^ 2 - (1 - q⁻¹) * b1
    let c4 := (1 - q) * b0 + (q + 1) / q * a1 - 2 * (q + 1) * ω / q ^ 2 * a2 +
      (q - 2) / q * ω * b1
    Ax * (A0 * t0_r) + A0 * (C0 * t0_r) -
      (q + q⁻¹) * (Ax * x_r * A0 + A0 * t0_r * C0) +
      (x_r - c1) * (Ax * A0 + A0 * C0) - κ * (A0 * t0_r + x_r * A0) - c4 * A0 = 0 := by
  intro t0_r x_r f0 fm1 g0 gm1 Ax A0 C0 c1 κ c4
  have hclr : q ^ 8 * ζ ^ 4 * (Ax * (A0 * t0_r) + A0 * (C0 * t0_r) -
      (q + q⁻¹) * (Ax * x_r * A0 + A0 * t0_r * C0) +
      (x_r - c1) * (Ax * A0 + A0 * C0) - κ * (A0 * t0_r + x_r * A0) - c4 * A0) = 0 := by
    dsimp only [A0, Ax, C0, c1, κ, c4]
    field_simp [hq0, hζ]
    dsimp only [f0, fm1, g0, gm1, t0_r, x_r]
    rw [hω]; ring
  exact (mul_eq_zero.mp hclr).resolve_left
    (mul_ne_zero (pow_ne_zero 8 hq0) (pow_ne_zero 4 hζ))

private lemma hahnCubic_kx_eq_zero (q ζ τ ω a2 a1 a0 b1 b0 : K) (hq0 : q ≠ 0) (hζ : ζ ≠ 0)
    (hω : ω = ζ - (q - 1) * τ) :
    let t0_r := q * τ + ω
    let x_r := q ^ 2 * τ + (q + 1) * ω
    let t1_r := q ^ 3 * τ + (q ^ 2 + q + 1) * ω
    let f0 := a2 * t0_r ^ 2 + a1 * t0_r + a0
    let fx := a2 * x_r ^ 2 + a1 * x_r + a0
    let fm1 := a2 * τ ^ 2 + a1 * τ + a0
    let g0 := b1 * t0_r + b0
    let gx := b1 * x_r + b0
    let A1 := f0 / (q ^ 3 * ζ ^ 2)
    let Ax := -f0 * (1 + q) / (q ^ 3 * ζ ^ 2) + g0 / (q * ζ)
    let A0 := f0 / (q ^ 2 * ζ ^ 2) - g0 / (q * ζ)
    let Bx := fx / (q ^ 4 * ζ ^ 2) - gx / (q ^ 2 * ζ)
    let Cx := fm1 / (q * ζ ^ 2)
    let c1 := (1 - q⁻¹) * ω
    let κ := (1 + q) * a2 / q ^ 2 - (1 - q⁻¹) * b1
    let c4 := (1 - q) * b0 + (q + 1) / q * a1 - 2 * (q + 1) * ω / q ^ 2 * a2 +
      (q - 2) / q * ω * b1
    let c5 := (b1 / q) ^ 2 - κ * (b1 / q)
    let c6 := (b1 / q - κ) * (b0 - b1 * ω / q)
    A1 * (Bx * x_r) + Ax * (Ax * x_r) + A0 * (Cx * x_r) -
      (q + q⁻¹) * (A1 * t1_r * Bx + Ax * x_r * Ax + A0 * t0_r * Cx) +
      (x_r - c1) * (A1 * Bx + Ax * Ax + A0 * Cx) - κ * (2 * x_r * Ax) -
      c4 * Ax - c5 * x_r - c6 = 0 := by
  intro t0_r x_r t1_r f0 fx fm1 g0 gx A1 Ax A0 Bx Cx c1 κ c4 c5 c6
  have hclr : q ^ 10 * ζ ^ 4 * (A1 * (Bx * x_r) + Ax * (Ax * x_r) + A0 * (Cx * x_r) -
      (q + q⁻¹) * (A1 * t1_r * Bx + Ax * x_r * Ax + A0 * t0_r * Cx) +
      (x_r - c1) * (A1 * Bx + Ax * Ax + A0 * Cx) - κ * (2 * x_r * Ax) -
      c4 * Ax - c5 * x_r - c6) = 0 := by
    dsimp only [A1, Ax, A0, Bx, Cx, c1, κ, c4, c5, c6]
    field_simp [hq0, hζ]
    dsimp only [f0, fx, fm1, g0, gx, t1_r, t0_r, x_r]
    rw [hω]; ring
  exact (mul_eq_zero.mp hclr).resolve_left
    (mul_ne_zero (pow_ne_zero 10 hq0) (pow_ne_zero 4 hζ))

private lemma hahnCubic_lin_comb (A1 Ax A0 B2 B1 Bx Cx C0 Cm1 t2 t1 x t0 tm1
    y2 y1 yx y0 ym1 c1 κ c4 c5 c6 qq : K) :
    (A1 * (B2 * (t2 * y2) + B1 * (t1 * y1) + Bx * (x * yx)) +
        Ax * (A1 * (t1 * y1) + Ax * (x * yx) + A0 * (t0 * y0)) +
        A0 * (Cx * (x * yx) + C0 * (t0 * y0) + Cm1 * (tm1 * ym1))) -
      qq * (A1 * (t1 * (B2 * y2 + B1 * y1 + Bx * yx)) +
        Ax * (x * (A1 * y1 + Ax * yx + A0 * y0)) +
        A0 * (t0 * (Cx * yx + C0 * y0 + Cm1 * ym1))) +
      (x - c1) * (A1 * (B2 * y2 + B1 * y1 + Bx * yx) +
        Ax * (A1 * y1 + Ax * yx + A0 * y0) +
        A0 * (Cx * yx + C0 * y0 + Cm1 * ym1)) -
      κ * (A1 * (t1 * y1) + Ax * (x * yx) + A0 * (t0 * y0) + x * (A1 * y1 + Ax * yx + A0 * y0)) -
      c4 * (A1 * y1 + Ax * yx + A0 * y0) - c5 * (x * yx) - c6 * yx =
      (A1 * B2 * (t2 - qq * t1 + x - c1)) * y2 +
        (A1 * (B1 * t1) + Ax * (A1 * t1) - qq * (A1 * t1 * B1 + Ax * x * A1) +
          (x - c1) * (A1 * B1 + Ax * A1) - κ * (A1 * t1 + x * A1) - c4 * A1) * y1 +
        (A1 * (Bx * x) + Ax * (Ax * x) + A0 * (Cx * x) -
          qq * (A1 * t1 * Bx + Ax * x * Ax + A0 * t0 * Cx) +
          (x - c1) * (A1 * Bx + Ax * Ax + A0 * Cx) - κ * (2 * x * Ax) -
          c4 * Ax - c5 * x - c6) * yx +
        (Ax * (A0 * t0) + A0 * (C0 * t0) - qq * (Ax * x * A0 + A0 * t0 * C0) +
          (x - c1) * (Ax * A0 + A0 * C0) - κ * (A0 * t0 + x * A0) - c4 * A0) * y0 +
        (A0 * Cm1 * (tm1 - qq * t0 + x - c1)) * ym1 := by
  ring

/-- **Cubic Relation for `hahnDiffOp q ω f g`**:
For any `f, g : K[X]` with `deg f ≤ 2`, `deg g ≤ 1` over a field `K` of characteristic zero
(`q ≠ 0`), writing `a₂ = f.coeff 2`, `a₁ = f.coeff 1`, `b₁ = g.coeff 1`, `b₀ = g.coeff 0`,
`L := hahnDiffOp q ω f g`, `c₁ = (1 - q⁻¹) * ω`, `κ = (1 + q) * a₂ / q² - (1 - q⁻¹) * b₁`,
`λ₁ = b₁ / q`, `c₅ = λ₁² - κ λ₁`, `c₆ = (λ₁ - κ)(b₀ - b₁ ω / q)`, and
`c₄ = (1 - q) b₀ + (q + 1)/q * a₁ - 2(q + 1)ω/q² * a₂ + (q - 2)/q * ω * b₁`,
the operator identity
`L(L(X y)) - (q + q⁻¹) L(X L y) + (X - c₁) L(L y)`
`- κ (L(X y) + X L y) - c₄ L y - c₅ (X y) - c₆ y = 0`
holds identically for all `y : K[X]`. -/
theorem hahnDiffOp_cubic_zero [CharZero K] {q : K} (hq0 : q ≠ 0) (ω : K) {f g : K[X]}
    (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 1) (y : K[X]) :
    let a2 := f.coeff 2; let a1 := f.coeff 1; let b1 := g.coeff 1; let b0 := g.coeff 0
    let L := hahnDiffOp q ω f g
    let c1 := (1 - q⁻¹) * ω
    let κ := (1 + q) * a2 / q ^ 2 - (1 - q⁻¹) * b1
    let lam1 := b1 / q
    let c5 := lam1 ^ 2 - κ * lam1
    let c6 := (lam1 - κ) * (b0 - b1 * ω / q)
    let c4 := (1 - q) * b0 + (q + 1) / q * a1 - 2 * (q + 1) * ω / q ^ 2 * a2 +
      (q - 2) / q * ω * b1
    L (L (X * y)) - C (q + q⁻¹) * L (X * L y) + (X - C c1) * L (L y) -
      C κ * (L (X * y) + X * L y) - C c4 * L y - C c5 * (X * y) - C c6 * y = 0 := by
  dsimp only
  have hf_eq : f = C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
    have hs := as_sum_range_C_mul_X_pow' f (by omega : f.natDegree < 3)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs
    simp only [pow_zero, pow_one, mul_one] at hs
    linear_combination hs
  have hg_eq : g = C (g.coeff 1) * X + C (g.coeff 0) := eq_lin_of_natDegree_le_one hg
  by_cases h10 : q = 1 ∧ ω = 0
  · rcases h10 with ⟨rfl, rfl⟩
    simp only [hahnDiffOp_one_zero]
    set a2 := f.coeff 2; set a1 := f.coeff 1
    set b1 := g.coeff 1; set b0 := g.coeff 0
    have hf' : f.derivative = C (2 * a2) * X + C a1 := by
      conv_lhs => rw [hf_eq]
      simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_X_pow, derivative_X, mul_one, Nat.cast_ofNat]
      simp only [map_mul, map_ofNat]; ring
    have hf'' : f.derivative.derivative = C (2 * a2) := by
      rw [hf', derivative_add, derivative_C_mul, derivative_X, derivative_C, mul_one, add_zero]
    have hg' : g.derivative = C b1 := by
      conv_lhs => rw [hg_eq]
      simp
    have hmul_X : ∀ u : K[X], (X * u).derivative = u + X * u.derivative := fun u ↦ by
      rw [derivative_mul, derivative_X, one_mul]
    have hD1_X : (X * y).derivative = y + X * y.derivative := hmul_X y
    have hD2_X :
        (X * y).derivative.derivative = 2 * y.derivative + X * y.derivative.derivative := by
      rw [hD1_X, derivative_add, hmul_X]; ring
    have hDL : ∀ u : K[X], (f * u.derivative.derivative + g * u.derivative).derivative =
        f * u.derivative.derivative.derivative + (f.derivative + g) * u.derivative.derivative +
          g.derivative * u.derivative := fun u ↦ by
      simp only [derivative_add, derivative_mul]; ring
    have hD2L : ∀ u : K[X],
        (f * u.derivative.derivative + g * u.derivative).derivative.derivative =
          f * u.derivative.derivative.derivative.derivative +
            (2 * f.derivative + g) * u.derivative.derivative.derivative +
            (f.derivative.derivative + 2 * g.derivative) * u.derivative.derivative := fun u ↦ by
      rw [hDL u]
      simp only [derivative_add, derivative_mul, hg', derivative_C, zero_mul, zero_add]
      ring
    have hDXL : (X * (f * y.derivative.derivative + g * y.derivative)).derivative =
        f * y.derivative.derivative + g * y.derivative +
          X * (f * y.derivative.derivative.derivative +
            (f.derivative + g) * y.derivative.derivative + g.derivative * y.derivative) := by
      rw [hmul_X, hDL y]
    have hD2XL : (X * (f * y.derivative.derivative + g * y.derivative)).derivative.derivative =
        2 * (f * y.derivative.derivative.derivative + (f.derivative + g) * y.derivative.derivative +
          g.derivative * y.derivative) +
        X * (f * y.derivative.derivative.derivative.derivative +
          (2 * f.derivative + g) * y.derivative.derivative.derivative +
          (f.derivative.derivative + 2 * g.derivative) * y.derivative.derivative) := by
      rw [hmul_X, derivative_add, hmul_X, show (f * y.derivative.derivative +
          g * y.derivative).derivative.derivative = _ from hD2L y, hDL y]
      ring
    have hD3_X : (X * y).derivative.derivative.derivative =
        3 * y.derivative.derivative + X * y.derivative.derivative.derivative := by
      rw [hD2_X, derivative_add, derivative_mul, derivative_ofNat, zero_mul, zero_add,
        hmul_X]; ring
    have hD4_X : (X * y).derivative.derivative.derivative.derivative =
        4 * y.derivative.derivative.derivative +
          X * y.derivative.derivative.derivative.derivative := by
      rw [hD3_X, derivative_add, derivative_mul, derivative_ofNat, zero_mul, zero_add,
        hmul_X]; ring
    rw [hD2L (X * y), hDL (X * y), hD4_X, hD3_X, hD2_X, hD1_X, hD2XL, hDXL, hD2L y, hDL y]
    rw [hf'', hf', hg', hf_eq, hg_eq]
    simp only [inv_one, sub_self, zero_mul, map_zero, sub_zero, one_add_one_eq_two, div_one,
      mul_zero, add_zero, one_pow]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero]
    ring
  · classical
    have hinf : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    have hqω : q ≠ 1 ∨ ω ≠ 0 := not_and_or.mp h10
    let pz : K → K → K[X] := fun a b ↦ C ((q - 1) * a) * X + C ((q - 1) * b + ω)
    have hpz_ne : ∀ {a b : K}, a ≠ 0 → pz a b ≠ 0 := by
      intro a b ha h0
      rcases hqω with hq1 | hω0
      · have hc := congrArg (·.coeff 1) h0
        simp only [pz, coeff_add, coeff_C_mul_X, coeff_C, one_ne_zero, ↓reduceIte, add_zero,
          coeff_zero] at hc
        exact mul_ne_zero (sub_ne_zero.mpr hq1) ha hc
      · by_cases hq1 : q = 1
        · have hc := congrArg (·.coeff 0) h0
          simp only [pz, hq1, sub_self, zero_mul, map_zero, zero_add, coeff_C, ↓reduceIte,
            coeff_zero] at hc
          exact hω0 hc
        · have hc := congrArg (·.coeff 1) h0
          simp only [pz, coeff_add, coeff_C_mul_X, coeff_C, one_ne_zero, ↓reduceIte, add_zero,
            coeff_zero] at hc
          exact mul_ne_zero (sub_ne_zero.mpr hq1) ha hc
    let bad : Finset K :=
      (pz (q⁻¹ ^ 2) (-(q⁻¹ ^ 2 * ω + q⁻¹ * ω))).roots.toFinset ∪
      (pz q⁻¹ (-(q⁻¹ * ω))).roots.toFinset ∪
      (pz 1 0).roots.toFinset ∪
      (pz q ω).roots.toFinset
    refine @eq_of_eval_cofinite K _ hinf bad _ fun x hx ↦ ?_
    simp only [bad, Finset.mem_union, not_or, Multiset.mem_toFinset] at hx
    rcases hx with ⟨⟨⟨hm1, hm0⟩, h0⟩, hp1⟩
    have hz_ne : ∀ {a b : K}, a ≠ 0 → x ∉ (pz a b).roots → (q - 1) * (a * x + b) + ω ≠ 0 := by
      intro a b ha hxr hev
      apply hxr
      rw [mem_roots (hpz_ne ha), IsRoot]
      simp only [pz, eval_add, eval_mul, eval_C, eval_X]
      linear_combination hev
    let t_m1 : K := ((x - ω) / q - ω) / q
    let t_0 : K := (x - ω) / q
    let t_1 : K := q * x + ω
    let t_2 : K := q * t_1 + ω
    have hzm1 : (q - 1) * t_m1 + ω ≠ 0 := by
      have ht : t_m1 = q⁻¹ ^ 2 * x + -(q⁻¹ ^ 2 * ω + q⁻¹ * ω) := by
        simp only [t_m1, div_eq_inv_mul]; ring
      rw [ht]; exact hz_ne (pow_ne_zero 2 (inv_ne_zero hq0)) hm1
    have hz0 : (q - 1) * t_0 + ω ≠ 0 := by
      have ht : t_0 = q⁻¹ * x + -(q⁻¹ * ω) := by simp only [t_0, div_eq_inv_mul]; ring
      rw [ht]; exact hz_ne (inv_ne_zero hq0) hm0
    have hzx : (q - 1) * x + ω ≠ 0 := by
      have hz := hz_ne one_ne_zero h0; simpa using hz
    have hz1 : (q - 1) * t_1 + ω ≠ 0 := hz_ne hq0 hp1
    have hL_eval : ∀ (u : K[X]) {s : K},
        (q - 1) * ((s - ω) / q) + ω ≠ 0 → (q - 1) * s + ω ≠ 0 →
        (hahnDiffOp q ω f g u).eval s =
          f.eval ((s - ω) / q) *
            (((u.eval (q * s + ω) - u.eval s) / ((q - 1) * s + ω) -
              (u.eval s - u.eval ((s - ω) / q)) / ((q - 1) * ((s - ω) / q) + ω)) /
              ((q - 1) * ((s - ω) / q) + ω)) +
          g.eval ((s - ω) / q) *
            ((u.eval s - u.eval ((s - ω) / q)) / ((q - 1) * ((s - ω) / q) + ω)) := by
      intro u s hzs1 hzs2
      have hqs : q * ((s - ω) / q) + ω = s := by field_simp [hq0]; ring
      rw [hahnDiffOp_apply, eval_hahnInvShift hq0, eval_add, eval_mul, eval_mul,
        Function.iterate_succ_apply', Function.iterate_one, eval_hahnDeriv_of_ne _ hzs1, hqs,
        eval_hahnDeriv_of_ne _ hzs2, eval_hahnDeriv_of_ne _ hzs1, hqs]
    have ht1_sub : (t_1 - ω) / q = x := by dsimp [t_1]; field_simp [hq0]; ring
    have ht1_mul : q * t_1 + ω = t_2 := rfl
    have ht0_mul : q * t_0 + ω = x := by dsimp [t_0]; field_simp [hq0]; ring
    have htm1_eq : (t_0 - ω) / q = t_m1 := rfl
    have hLx : ∀ (u : K[X]), (hahnDiffOp q ω f g u).eval x =
        f.eval t_0 * (((u.eval t_1 - u.eval x) / ((q - 1) * x + ω) -
          (u.eval x - u.eval t_0) / ((q - 1) * t_0 + ω)) / ((q - 1) * t_0 + ω)) +
        g.eval t_0 * ((u.eval x - u.eval t_0) / ((q - 1) * t_0 + ω)) := fun u ↦
      hL_eval u hz0 hzx
    have hLt1 : ∀ (u : K[X]), (hahnDiffOp q ω f g u).eval t_1 =
        f.eval x * (((u.eval t_2 - u.eval t_1) / ((q - 1) * t_1 + ω) -
          (u.eval t_1 - u.eval x) / ((q - 1) * x + ω)) / ((q - 1) * x + ω)) +
        g.eval x * ((u.eval t_1 - u.eval x) / ((q - 1) * x + ω)) := fun u ↦ by
      have h := hL_eval u (ht1_sub ▸ hzx) hz1
      simpa only [ht1_sub, ht1_mul] using h
    have hLt0 : ∀ (u : K[X]), (hahnDiffOp q ω f g u).eval t_0 =
        f.eval t_m1 * (((u.eval x - u.eval t_0) / ((q - 1) * t_0 + ω) -
          (u.eval t_0 - u.eval t_m1) / ((q - 1) * t_m1 + ω)) / ((q - 1) * t_m1 + ω)) +
        g.eval t_m1 * ((u.eval t_0 - u.eval t_m1) / ((q - 1) * t_m1 + ω)) := fun u ↦ by
      have h := hL_eval u (htm1_eq ▸ hzm1) hz0
      simpa only [htm1_eq, ht0_mul] using h
    set z_m1 := (q - 1) * t_m1 + ω
    have hz0_eq : (q - 1) * t_0 + ω = q * z_m1 := by
      dsimp only [z_m1, t_0, t_m1]; field_simp [hq0]; ring
    have hzx_eq : (q - 1) * x + ω = q ^ 2 * z_m1 := by
      dsimp only [z_m1, t_m1]; field_simp [hq0]; ring
    have hz1_eq : (q - 1) * t_1 + ω = q ^ 3 * z_m1 := by
      dsimp only [z_m1, t_1, t_m1]; field_simp [hq0]; ring
    have hzm1_nz : z_m1 ≠ 0 := hzm1
    have hzw : ω = z_m1 - (q - 1) * t_m1 := by dsimp only [z_m1]; ring
    have hf_ev : ∀ s, f.eval s = f.coeff 2 * s ^ 2 + f.coeff 1 * s + f.coeff 0 := fun s ↦ by
      conv_lhs => rw [hf_eq]
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    have hg_ev : ∀ s, g.eval s = g.coeff 1 * s + g.coeff 0 := fun s ↦ by
      conv_lhs => rw [hg_eq]
      simp only [eval_add, eval_mul, eval_C, eval_X]
    have ht0_r : t_0 = q * t_m1 + ω := by dsimp [t_0, t_m1]; field_simp [hq0]; ring
    have hx_r : x = q ^ 2 * t_m1 + (q + 1) * ω := by
      rw [← ht0_mul, ht0_r]; ring
    have ht1_r : t_1 = q ^ 3 * t_m1 + (q ^ 2 + q + 1) * ω := by
      dsimp [t_1]; rw [hx_r]; ring
    have ht2_r : t_2 = q ^ 4 * t_m1 + (q ^ 3 + q ^ 2 + q + 1) * ω := by
      dsimp [t_2]; rw [ht1_r]; ring
    let a2 := f.coeff 2; let a1 := f.coeff 1; let a0 := f.coeff 0
    let b1 := g.coeff 1; let b0 := g.coeff 0
    let t0_r := q * t_m1 + ω
    let x_r := q ^ 2 * t_m1 + (q + 1) * ω
    let t1_r := q ^ 3 * t_m1 + (q ^ 2 + q + 1) * ω
    let t2_r := q ^ 4 * t_m1 + (q ^ 3 + q ^ 2 + q + 1) * ω
    let f0 := a2 * t0_r ^ 2 + a1 * t0_r + a0
    let fx := a2 * x_r ^ 2 + a1 * x_r + a0
    let fm1 := a2 * t_m1 ^ 2 + a1 * t_m1 + a0
    let g0 := b1 * t0_r + b0
    let gx := b1 * x_r + b0
    let gm1 := b1 * t_m1 + b0
    let Lx_val : K → K → K → K := fun u1 ux u0 ↦
      f0 * (((u1 - ux) / (q ^ 2 * z_m1) - (ux - u0) / (q * z_m1)) / (q * z_m1)) +
        g0 * ((ux - u0) / (q * z_m1))
    let Lt1_val : K → K → K → K := fun u2 u1 ux ↦
      fx * (((u2 - u1) / (q ^ 3 * z_m1) - (u1 - ux) / (q ^ 2 * z_m1)) / (q ^ 2 * z_m1)) +
        gx * ((u1 - ux) / (q ^ 2 * z_m1))
    let Lt0_val : K → K → K → K := fun ux u0 um1 ↦
      fm1 * (((ux - u0) / (q * z_m1) - (u0 - um1) / z_m1) / z_m1) +
        gm1 * ((u0 - um1) / z_m1)
    let y2 := y.eval t_2; let y1 := y.eval t_1; let yx := y.eval x
    let y0 := y.eval t_0; let ym1 := y.eval t_m1
    let Lyt1 := Lt1_val y2 y1 yx
    let Lyx := Lx_val y1 yx y0
    let Lyt0 := Lt0_val yx y0 ym1
    let LXyt1 := Lt1_val (t2_r * y2) (t1_r * y1) (x_r * yx)
    let LXyx := Lx_val (t1_r * y1) (x_r * yx) (t0_r * y0)
    let LXyt0 := Lt0_val (x_r * yx) (t0_r * y0) (t_m1 * ym1)
    let L2Xy := Lx_val LXyt1 LXyx LXyt0
    let LX_Ly := Lx_val (t1_r * Lyt1) (x_r * Lyx) (t0_r * Lyt0)
    let L2y := Lx_val Lyt1 Lyx Lyt0
    have hLx_eq : ∀ u : K[X], (hahnDiffOp q ω f g u).eval x =
        Lx_val (u.eval t_1) (u.eval x) (u.eval t_0) := fun u ↦ by
      rw [hLx u, hz0_eq, hzx_eq, hf_ev t_0, hg_ev t_0, ht0_r]
    have hLt1_eq : ∀ u : K[X], (hahnDiffOp q ω f g u).eval t_1 =
        Lt1_val (u.eval t_2) (u.eval t_1) (u.eval x) := fun u ↦ by
      rw [hLt1 u, hzx_eq, hz1_eq, hf_ev x, hg_ev x, hx_r]
    have hLt0_eq : ∀ u : K[X], (hahnDiffOp q ω f g u).eval t_0 =
        Lt0_val (u.eval x) (u.eval t_0) (u.eval t_m1) := fun u ↦ by
      rw [hLt0 u, hz0_eq, hf_ev t_m1, hg_ev t_m1]
    have hmul_eval : ∀ s, (X * y).eval s = s * y.eval s := fun s ↦ by simp
    have hLx_Xy : (hahnDiffOp q ω f g (X * y)).eval x = LXyx := by
      dsimp only [LXyx, t1_r, x_r, t0_r, y1, yx, y0]
      rw [hLx_eq, hmul_eval t_1, hmul_eval x, hmul_eval t_0, ht1_r, hx_r, ht0_r]
    have hLt1_Xy : (hahnDiffOp q ω f g (X * y)).eval t_1 = LXyt1 := by
      dsimp only [LXyt1, t2_r, t1_r, x_r, y2, y1, yx]
      rw [hLt1_eq, hmul_eval t_2, hmul_eval t_1, hmul_eval x, ht2_r, ht1_r, hx_r]
    have hLt0_Xy : (hahnDiffOp q ω f g (X * y)).eval t_0 = LXyt0 := by
      dsimp only [LXyt0, x_r, t0_r, yx, y0, ym1]
      rw [hLt0_eq, hmul_eval x, hmul_eval t_0, hmul_eval t_m1, hx_r, ht0_r]
    have hL2_Xy : (hahnDiffOp q ω f g (hahnDiffOp q ω f g (X * y))).eval x = L2Xy := by
      rw [hLx_eq, hLt1_Xy, hLx_Xy, hLt0_Xy]
    have hLy_x : (hahnDiffOp q ω f g y).eval x = Lyx := hLx_eq y
    have hLy_t1 : (hahnDiffOp q ω f g y).eval t_1 = Lyt1 := hLt1_eq y
    have hLy_t0 : (hahnDiffOp q ω f g y).eval t_0 = Lyt0 := hLt0_eq y
    have hL_XLy : (hahnDiffOp q ω f g (X * hahnDiffOp q ω f g y)).eval x = LX_Ly := by
      rw [hLx_eq]
      simp only [eval_mul, eval_X, hLy_t1, hLy_x, hLy_t0]
      dsimp only [LX_Ly, t1_r, x_r, t0_r]
      rw [ht1_r, hx_r, ht0_r]
    have hL2_y : (hahnDiffOp q ω f g (hahnDiffOp q ω f g y)).eval x = L2y := by
      rw [hLx_eq, hLy_t1, hLy_x, hLy_t0]
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X]
    rw [hL2_Xy, hL_XLy, hL2_y, hLx_Xy, hLy_x, hx_r]
    let A1 : K := f0 / (q ^ 3 * z_m1 ^ 2)
    let Ax : K := -f0 * (1 + q) / (q ^ 3 * z_m1 ^ 2) + g0 / (q * z_m1)
    let A0 : K := f0 / (q ^ 2 * z_m1 ^ 2) - g0 / (q * z_m1)
    let B2 : K := fx / (q ^ 5 * z_m1 ^ 2)
    let B1 : K := -fx * (1 + q) / (q ^ 5 * z_m1 ^ 2) + gx / (q ^ 2 * z_m1)
    let Bx : K := fx / (q ^ 4 * z_m1 ^ 2) - gx / (q ^ 2 * z_m1)
    let Cx : K := fm1 / (q * z_m1 ^ 2)
    let C0 : K := -fm1 * (1 + q) / (q * z_m1 ^ 2) + gm1 / z_m1
    let Cm1 : K := fm1 / z_m1 ^ 2 - gm1 / z_m1
    have hLx_lin : ∀ u1 ux u0 : K, Lx_val u1 ux u0 = A1 * u1 + Ax * ux + A0 * u0 := by
      intro u1 ux u0; dsimp only [Lx_val, A1, Ax, A0]; field_simp [hq0, hzm1_nz]; ring
    have hLt1_lin : ∀ u2 u1 ux : K, Lt1_val u2 u1 ux = B2 * u2 + B1 * u1 + Bx * ux := by
      intro u2 u1 ux; dsimp only [Lt1_val, B2, B1, Bx]; field_simp [hq0, hzm1_nz]; ring
    have hLt0_lin : ∀ ux u0 um1 : K, Lt0_val ux u0 um1 = Cx * ux + C0 * u0 + Cm1 * um1 := by
      intro ux u0 um1; dsimp only [Lt0_val, Cx, C0, Cm1]; field_simp [hq0, hzm1_nz]; ring
    have hLyt1 : Lyt1 = B2 * y2 + B1 * y1 + Bx * yx := hLt1_lin y2 y1 yx
    have hLyx : Lyx = A1 * y1 + Ax * yx + A0 * y0 := hLx_lin y1 yx y0
    have hLyt0 : Lyt0 = Cx * yx + C0 * y0 + Cm1 * ym1 := hLt0_lin yx y0 ym1
    have hLXyt1 : LXyt1 = B2 * (t2_r * y2) + B1 * (t1_r * y1) + Bx * (x_r * yx) :=
      hLt1_lin (t2_r * y2) (t1_r * y1) (x_r * yx)
    have hLXyx : LXyx = A1 * (t1_r * y1) + Ax * (x_r * yx) + A0 * (t0_r * y0) :=
      hLx_lin (t1_r * y1) (x_r * yx) (t0_r * y0)
    have hLXyt0 : LXyt0 = Cx * (x_r * yx) + C0 * (t0_r * y0) + Cm1 * (t_m1 * ym1) :=
      hLt0_lin (x_r * yx) (t0_r * y0) (t_m1 * ym1)
    have hL2Xy : L2Xy = A1 * LXyt1 + Ax * LXyx + A0 * LXyt0 := hLx_lin LXyt1 LXyx LXyt0
    have hLX_Ly : LX_Ly = A1 * (t1_r * Lyt1) + Ax * (x_r * Lyx) + A0 * (t0_r * Lyt0) :=
      hLx_lin (t1_r * Lyt1) (x_r * Lyx) (t0_r * Lyt0)
    have hL2y : L2y = A1 * Lyt1 + Ax * Lyx + A0 * Lyt0 := hLx_lin Lyt1 Lyx Lyt0
    let c1 : K := (1 - q⁻¹) * ω
    let κ : K := (1 + q) * a2 / q ^ 2 - (1 - q⁻¹) * b1
    let c4 : K := (1 - q) * b0 + (q + 1) / q * a1 - 2 * (q + 1) * ω / q ^ 2 * a2 +
      (q - 2) / q * ω * b1
    let c5 : K := (b1 / q) ^ 2 - κ * (b1 / q)
    let c6 : K := (b1 / q - κ) * (b0 - b1 * ω / q)
    let k2 : K := A1 * B2 * (t2_r - (q + q⁻¹) * t1_r + x_r - c1)
    let km1 : K := A0 * Cm1 * (t_m1 - (q + q⁻¹) * t0_r + x_r - c1)
    let k1 : K := A1 * (B1 * t1_r) + Ax * (A1 * t1_r) -
      (q + q⁻¹) * (A1 * t1_r * B1 + Ax * x_r * A1) +
      (x_r - c1) * (A1 * B1 + Ax * A1) - κ * (A1 * t1_r + x_r * A1) - c4 * A1
    let k0 : K := Ax * (A0 * t0_r) + A0 * (C0 * t0_r) -
      (q + q⁻¹) * (Ax * x_r * A0 + A0 * t0_r * C0) +
      (x_r - c1) * (Ax * A0 + A0 * C0) - κ * (A0 * t0_r + x_r * A0) - c4 * A0
    let kx : K := A1 * (Bx * x_r) + Ax * (Ax * x_r) + A0 * (Cx * x_r) -
      (q + q⁻¹) * (A1 * t1_r * Bx + Ax * x_r * Ax + A0 * t0_r * Cx) +
      (x_r - c1) * (A1 * Bx + Ax * Ax + A0 * Cx) - κ * (2 * x_r * Ax) -
      c4 * Ax - c5 * x_r - c6
    have hk2 : k2 = 0 := by
      have h0 : t2_r - (q + q⁻¹) * t1_r + x_r - c1 = 0 := by
        dsimp only [t2_r, t1_r, x_r, c1]; field_simp [hq0]; ring
      dsimp only [k2]; rw [h0, mul_zero]
    have hkm1 : km1 = 0 := by
      have h0 : t_m1 - (q + q⁻¹) * t0_r + x_r - c1 = 0 := by
        dsimp only [t0_r, x_r, c1]; field_simp [hq0]; ring
      dsimp only [km1]; rw [h0, mul_zero]
    have hk1 : k1 = 0 :=
      hahnCubic_k1_eq_zero q z_m1 t_m1 ω a2 a1 a0 b1 b0 hq0 hzm1_nz hzw
    have hk0 : k0 = 0 :=
      hahnCubic_k0_eq_zero q z_m1 t_m1 ω a2 a1 a0 b1 b0 hq0 hzm1_nz hzw
    have hkx : kx = 0 :=
      hahnCubic_kx_eq_zero q z_m1 t_m1 ω a2 a1 a0 b1 b0 hq0 hzm1_nz hzw
    have hlin : L2Xy - (q + q⁻¹) * LX_Ly + (x_r - c1) * L2y - κ * (LXyx + x_r * Lyx) -
        c4 * Lyx - c5 * (x_r * yx) - c6 * yx =
        k2 * y2 + k1 * y1 + kx * yx + k0 * y0 + km1 * ym1 := by
      rw [hL2Xy, hLX_Ly, hL2y, hLXyt1, hLXyx, hLXyt0, hLyt1, hLyx, hLyt0]
      exact hahnCubic_lin_comb A1 Ax A0 B2 B1 Bx Cx C0 Cm1 t2_r t1_r x_r t0_r t_m1
        y2 y1 yx y0 ym1 c1 κ c4 c5 c6 (q + q⁻¹)
    have hlin' : L2Xy - (q + q⁻¹) * LX_Ly + (x_r - c1) * L2y - κ * (LXyx + x_r * Lyx) -
        c4 * Lyx - c5 * (x_r * yx) - c6 * yx = 0 := by
      rw [hlin, hk2, hk1, hkx, hk0, hkm1]; simp only [zero_mul, add_zero]
    convert hlin' <;> exact hx_r.symm

/-- Factored cubic relation on any eigenpolynomial `hahnDiffOp q ω f g y = C (λ_n) * y`
for `n ≥ 1`. -/
theorem hahnDiffOp_cubic_eigenpoly [CharZero K] {q : K} (hq0 : q ≠ 0) (ω : K) {f g : K[X]}
    (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 1) {n : ℕ} (hn : 1 ≤ n) {y : K[X]}
    (hy : hahnDiffOp q ω f g y = C (hahnEigenval q (f.coeff 2) (g.coeff 1) n) * y) :
    let a2 := f.coeff 2; let a1 := f.coeff 1; let b1 := g.coeff 1; let b0 := g.coeff 0
    let c1 := (1 - q⁻¹) * ω
    let κ := (1 + q) * a2 / q ^ 2 - (1 - q⁻¹) * b1
    let lam1 := b1 / q
    let c6 := (lam1 - κ) * (b0 - b1 * ω / q)
    let c4 := (1 - q) * b0 + (q + 1) / q * a1 - 2 * (q + 1) * ω / q ^ 2 * a2 +
      (q - 2) / q * ω * b1
    let lam := hahnEigenval q a2 b1
    let Lp := fun (k : ℕ) (p : K[X]) ↦ hahnDiffOp q ω f g p - C (lam k) * p
    Lp (n + 1) (Lp (n - 1) (X * y)) = C (c1 * (lam n) ^ 2 + c4 * lam n + c6) * y := by
  dsimp only
  set a2 := f.coeff 2; set a1 := f.coeff 1; set b1 := g.coeff 1; set b0 := g.coeff 0
  set L := hahnDiffOp q ω f g
  set lam := hahnEigenval q a2 b1
  set c1 := (1 - q⁻¹) * ω
  set κ := (1 + q) * a2 / q ^ 2 - (1 - q⁻¹) * b1
  set lam1 := b1 / q
  set c5 := lam1 ^ 2 - κ * lam1
  set c6 := (lam1 - κ) * (b0 - b1 * ω / q)
  set c4 := (1 - q) * b0 + (q + 1) / q * a1 - 2 * (q + 1) * ω / q ^ 2 * a2 +
    (q - 2) / q * ω * b1
  have hsum : lam (n + 1) + lam (n - 1) = (q + q⁻¹) * lam n + κ := by
    rcases n with _ | _ | m
    · omega
    · simp only [lam, Nat.sub_self, hahnEigenval_zero, add_zero, hahnEigenval_one, hahnEigenval,
        qInt_succ, qInt_zero, zero_add, mul_one, pow_zero, pow_one]
      dsimp only [κ]; field_simp [hq0]; ring
    · simp only [lam, Nat.add_sub_cancel, hahnEigenval]
      rw [show m + 1 + 1 + 1 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
      have hqm : q ^ m ≠ 0 := pow_ne_zero m hq0
      have hq1 : qInt q (m + 1) = 1 + q * qInt q m := qInt_succ' q m
      have hq2 : qInt q (m + 2) = 1 + q * qInt q (m + 1) := qInt_succ' q (m + 1)
      have hq3 : qInt q (m + 3) = 1 + q * qInt q (m + 2) := qInt_succ' q (m + 2)
      have hqm_rel : q ^ m = 1 + (q - 1) * qInt q m := by
        linear_combination (mul_sub_one_qInt q m).symm
      rw [hq3, hq2, hq1, pow_add q m 3, pow_add q m 2, pow_add q m 1]
      dsimp only [κ]
      field_simp [hq0, hqm]
      rw [hqm_rel]; ring
  have hprod : lam (n + 1) * lam (n - 1) = (lam n) ^ 2 - κ * lam n - c5 := by
    rcases n with _ | _ | m
    · omega
    · simp only [Nat.zero_add, lam, Nat.sub_self, hahnEigenval_zero, mul_zero, hahnEigenval_one]
      dsimp only [c5, lam1]; ring
    · simp only [lam, Nat.add_sub_cancel, hahnEigenval]
      rw [show m + 1 + 1 + 1 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
      have hqm : q ^ m ≠ 0 := pow_ne_zero m hq0
      have hq1 : qInt q (m + 1) = 1 + q * qInt q m := qInt_succ' q m
      have hq2 : qInt q (m + 2) = 1 + q * qInt q (m + 1) := qInt_succ' q (m + 1)
      have hq3 : qInt q (m + 3) = 1 + q * qInt q (m + 2) := qInt_succ' q (m + 2)
      have hqm_rel : q ^ m = 1 + (q - 1) * qInt q m := by
        linear_combination (mul_sub_one_qInt q m).symm
      rw [hq3, hq2, hq1, pow_add q m 3, pow_add q m 2, pow_add q m 1]
      dsimp only [c5, lam1, κ]
      field_simp [hq0, hqm]
      rw [hqm_rel]; ring
  have hcub := hahnDiffOp_cubic_zero hq0 ω hf hg y
  dsimp only at hcub
  have hLy : L y = C (lam n) * y := hy
  have hL2y : L (L y) = C ((lam n) ^ 2) * y := by
    rw [hLy, hahnDiffOp_C_mul, hLy, ← mul_assoc, ← map_mul, ← sq]
  have hXLy : L (X * L y) = C (lam n) * L (X * y) := by
    rw [hLy, show X * (C (lam n) * y) = C (lam n) * (X * y) by ring, hahnDiffOp_C_mul]
  rw [hL2y, hXLy, hLy] at hcub
  have hgoal : (L (L (X * y) - C (lam (n - 1)) * (X * y)) -
      C (lam (n + 1)) * (L (X * y) - C (lam (n - 1)) * (X * y))) -
      C (c1 * lam n ^ 2 + c4 * lam n + c6) * y =
      (L (L (X * y)) - C (q + q⁻¹) * (C (lam n) * L (X * y)) + (X - C c1) * (C (lam n ^ 2) * y) -
        C κ * (L (X * y) + X * (C (lam n) * y)) - C c4 * (C (lam n) * y) - C c5 * (X * y) -
        C c6 * y) +
      C ((q + q⁻¹) * lam n + κ - (lam (n + 1) + lam (n - 1))) * L (X * y) +
      C (lam (n + 1) * lam (n - 1) - lam n ^ 2 + κ * lam n + c5) * (X * y) := by
    rw [map_sub, hahnDiffOp_C_mul]
    simp only [map_sub, map_add, map_mul, map_pow]; ring
  exact sub_eq_zero.mp (by
    rw [hgoal, hcub, hsum, hprod,
      show (q + q⁻¹) * lam n + κ - ((q + q⁻¹) * lam n + κ) = 0 by ring,
      show lam n ^ 2 - κ * lam n - c5 - lam n ^ 2 + κ * lam n + c5 = 0 by ring]
    simp only [map_zero, zero_mul, add_zero])

end HahnShiftAndCubic

end Papers.arxiv_2202_02637
