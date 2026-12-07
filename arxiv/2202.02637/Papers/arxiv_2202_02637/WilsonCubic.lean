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

public import Papers.arxiv_2202_02637.WilsonOperator

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Wilson Second-Order Operator, Cubic Relation, and Eigenpolynomials (`arXiv:2202.02637v3`)

Develops the second-order Wilson quadratic-lattice difference operator `wilsonDiffOp c f g`,
its eigenvalue difference formula `wilsonEigenval_sub`, parameter-shift intertwining
`wilsonDeriv_wilsonDiffOp`, the uniform cubic operator identity `wilsonDiffOp_cubic_zero`,
and the cubic eigenpolynomial relation `wilsonDiffOp_cubic_eigenpoly` for all `c : K`
(including `c = 0` for the classical derivative and `c ≠ 0` for the continuous dual Hahn /
Wilson / Racah operators).
-/

public section

namespace Papers.arxiv_2202_02637

open Polynomial
open scoped Polynomial

section WilsonSecondOrder

variable {K : Type*} [Field K]

/-- Second-order Wilson quadratic-lattice difference operator
`L(p) := f * D_c^2 p + g * S_c (D_c p)`. -/
noncomputable def wilsonDiffOp (c : K) (f g : K[X]) : K[X] →ₗ[K] K[X] where
  toFun p := f * (wilsonDeriv c)^[2] p + g * wilsonAvg c (wilsonDeriv c p)
  map_add' p₁ p₂ := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, map_add, mul_add]
    ring
  map_smul' a p := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, RingHom.id_apply,
      smul_eq_C_mul, wilsonDeriv_C_mul, wilsonAvg_C_mul]
    ring

theorem wilsonDiffOp_apply (c : K) (f g p : K[X]) :
    wilsonDiffOp c f g p = f * (wilsonDeriv c)^[2] p + g * wilsonAvg c (wilsonDeriv c p) := by
  rw [wilsonDiffOp]; rfl

theorem wilsonDiffOp_C_mul (c a : K) (f g p : K[X]) :
    wilsonDiffOp c f g (C a * p) = C a * wilsonDiffOp c f g p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

@[simp] theorem wilsonDiffOp_C (c a : K) (f g : K[X]) :
    wilsonDiffOp c f g (C a) = 0 := by
  simp [wilsonDiffOp_apply, Function.iterate_succ_apply']

theorem wilsonDiffOp_zero_eq (f g p : K[X]) :
    wilsonDiffOp (0 : K) f g p = f * p.derivative.derivative + g * p.derivative := by
  simp [wilsonDiffOp_apply, Function.iterate_succ_apply', wilsonDeriv_zero_eq_derivative,
    wilsonAvg_zero_eq_id]

/-- Diagonal eigenvalue of `wilsonDiffOp c f g` on degree `n` when `f.coeff 2 = a2` and
`g.coeff 1 = b1`. -/
def wilsonEigenval (a2 b1 : K) (n : ℕ) : K :=
  (n : K) * (a2 * ((n : K) - 1) + b1)

theorem wilsonEigenval_def (a2 b1 : K) (n : ℕ) :
    wilsonEigenval a2 b1 n = (n : K) * (a2 * ((n : K) - 1) + b1) := by rfl

@[simp] theorem wilsonEigenval_zero (a2 b1 : K) : wilsonEigenval a2 b1 0 = 0 := by
  simp [wilsonEigenval]

@[simp] theorem wilsonEigenval_one (a2 b1 : K) : wilsonEigenval a2 b1 1 = b1 := by
  simp [wilsonEigenval]

private lemma wilsonDeriv_sq_eq_zero_of_natDegree_lt_two (c : K) {p : K[X]}
    (hp : p.natDegree < 2) : (wilsonDeriv c)^[2] p = 0 := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  have hd : (wilsonDeriv c p).natDegree = 0 := by
    have := natDegree_wilsonDeriv_le c p; omega
  obtain ⟨a, ha⟩ := natDegree_eq_zero.mp hd
  rw [← ha, wilsonDeriv_C]

theorem natDegree_wilsonDiffOp_le (c : K) {f g : K[X]} (hf : f.natDegree ≤ 2)
    (hg : g.natDegree ≤ 1) (p : K[X]) :
    (wilsonDiffOp c f g p).natDegree ≤ p.natDegree := by
  rw [wilsonDiffOp_apply]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · by_cases hp2 : p.natDegree < 2
    · simp [wilsonDeriv_sq_eq_zero_of_natDegree_lt_two c hp2]
    · have h1 := natDegree_wilsonDeriv_le c p
      have h2 := natDegree_wilsonDeriv_le c (wilsonDeriv c p)
      rw [Function.iterate_succ_apply', Function.iterate_one]
      exact natDegree_mul_le.trans (by omega)
  · by_cases hp1 : p.natDegree = 0
    · obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp hp1; simp
    · have h1 := natDegree_wilsonDeriv_le c p
      have h2 := natDegree_wilsonAvg_le c (wilsonDeriv c p)
      exact natDegree_mul_le.trans (by omega)

private lemma quad_as_sum {f : K[X]} (hf : f.natDegree ≤ 2) :
    f = C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  have hs := as_sum_range_C_mul_X_pow' f (by omega : f.natDegree < 3)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs
  simp only [pow_zero, pow_one, mul_one] at hs
  linear_combination hs

private lemma lin_as_sum {g : K[X]} (hg : g.natDegree ≤ 1) :
    g = C (g.coeff 1) * X + C (g.coeff 0) := by
  have hs := as_sum_range_C_mul_X_pow' g (by omega : g.natDegree < 2)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hs
  simp only [pow_zero, pow_one, mul_one] at hs
  linear_combination hs

theorem coeff_wilsonDiffOp_eq [CharZero K] (c : K) {f g : K[X]} (hf : f.natDegree ≤ 2)
    (hg : g.natDegree ≤ 1) {p : K[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    (wilsonDiffOp c f g p).coeff n = wilsonEigenval (f.coeff 2) (g.coeff 1) n * p.coeff n := by
  rw [wilsonDiffOp_apply, coeff_add, wilsonEigenval_def]
  rcases n with _ | n
  · have hp0 : p.natDegree = 0 := by omega
    obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp hp0
    simp [Function.iterate_succ_apply']
  · have hD1_deg : (wilsonDeriv c p).natDegree ≤ n := by
      have := natDegree_wilsonDeriv_le c p; omega
    have hSD_deg : (wilsonAvg c (wilsonDeriv c p)).natDegree ≤ n :=
      (natDegree_wilsonAvg_le c _).trans hD1_deg
    have hSD_top : (wilsonAvg c (wilsonDeriv c p)).coeff n = (n + 1 : K) * p.coeff (n + 1) := by
      rw [coeff_wilsonAvg_top c hD1_deg]
      simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
        coeff_wilsonDeriv_top c hp
    have hD2_deg : ((wilsonDeriv c)^[2] p).natDegree ≤ n - 1 := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
      have := natDegree_wilsonDeriv_le c (wilsonDeriv c p); omega
    have hD2_top : ((wilsonDeriv c)^[2] p).coeff (n - 1) =
        (n : K) * ((n + 1 : K) * p.coeff (n + 1)) := by
      rw [Function.iterate_succ_apply', Function.iterate_one,
        coeff_wilsonDeriv_top c hD1_deg]
      simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
        congrArg ((n : K) * ·) (coeff_wilsonDeriv_top c hp)
    have hlin : (g * wilsonAvg c (wilsonDeriv c p)).coeff (n + 1) =
        g.coeff 1 * ((n + 1 : K) * p.coeff (n + 1)) := by
      conv_lhs => rw [lin_as_sum hg]
      rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt
          (by omega : (wilsonAvg c (wilsonDeriv c p)).natDegree < n + 1),
        mul_zero, add_zero, hSD_top]
    have hquad : (f * (wilsonDeriv c)^[2] p).coeff (n + 1) =
        f.coeff 2 * ((n : K) * ((n + 1 : K) * p.coeff (n + 1))) := by
      rcases n with _ | n
      · have hp2 : p.natDegree < 2 := by omega
        simp [wilsonDeriv_sq_eq_zero_of_natDegree_lt_two c hp2]
      · rw [show n + 1 - 1 = n by omega] at hD2_top
        conv_lhs => rw [quad_as_sum hf]
        rw [add_mul, add_mul, coeff_add, coeff_add, mul_assoc, mul_assoc,
          coeff_C_mul, coeff_X_pow_mul, coeff_C_mul, coeff_X_mul, coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt (by omega : ((wilsonDeriv c)^[2] p).natDegree < n + 1),
          coeff_eq_zero_of_natDegree_lt (by omega : ((wilsonDeriv c)^[2] p).natDegree < n + 2),
          mul_zero, mul_zero, add_zero, add_zero, hD2_top]
    rw [hquad, hlin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; ring

theorem wilsonEigenval_sub (a2 b1 : K) {j k : ℕ} (_hjk : j ≤ k) :
    wilsonEigenval a2 b1 k - wilsonEigenval a2 b1 j =
      ((k : K) - (j : K)) * (a2 * ((j : K) + (k : K) - 1) + b1) := by
  simp only [wilsonEigenval_def]; ring

end WilsonSecondOrder

section WilsonShiftAndCubic

variable {K : Type*} [Field K]

/-- One-step parameter shift on `(f, g)` for `wilsonDiffOp c`:
`(f, g) ↦ (S_c f + (c/2) S_c g + c X D_c g, D_c f + S_c g + (c/2) D_c g)`. -/
noncomputable def wilsonStepFG (c : K) (fg : K[X] × K[X]) : K[X] × K[X] :=
  (wilsonAvg c fg.1 + C (c / 2) * wilsonAvg c fg.2 + C c * X * wilsonDeriv c fg.2,
    wilsonDeriv c fg.1 + wilsonAvg c fg.2 + C (c / 2) * wilsonDeriv c fg.2)

theorem wilsonStepFG_def (c : K) (fg : K[X] × K[X]) :
    wilsonStepFG c fg =
      (wilsonAvg c fg.1 + C (c / 2) * wilsonAvg c fg.2 + C c * X * wilsonDeriv c fg.2,
        wilsonDeriv c fg.1 + wilsonAvg c fg.2 + C (c / 2) * wilsonDeriv c fg.2) := by rfl

/-- Exact inverse one-step parameter shift on `(f', g')` for `wilsonDiffOp c`:
`(f', g') ↦ (S_c f' - (c/2) S_c g' - c X D_c g', -D_c f' + S_c g' + (c/2) D_c g')`. -/
noncomputable def wilsonStepFGInv (c : K) (fg : K[X] × K[X]) : K[X] × K[X] :=
  (wilsonAvg c fg.1 - C (c / 2) * wilsonAvg c fg.2 - C c * X * wilsonDeriv c fg.2,
    -wilsonDeriv c fg.1 + wilsonAvg c fg.2 + C (c / 2) * wilsonDeriv c fg.2)

theorem wilsonStepFGInv_def (c : K) (fg : K[X] × K[X]) :
    wilsonStepFGInv c fg =
      (wilsonAvg c fg.1 - C (c / 2) * wilsonAvg c fg.2 - C c * X * wilsonDeriv c fg.2,
        -wilsonDeriv c fg.1 + wilsonAvg c fg.2 + C (c / 2) * wilsonDeriv c fg.2) := by rfl

private lemma wilsonDeriv_X_mul [CharZero K] (c : K) (p : K[X]) :
    wilsonDeriv c (X * p) = wilsonAvg c p + (X + C (c / 4)) * wilsonDeriv c p := by
  rw [wilsonDeriv_mul, wilsonDeriv_X, wilsonAvg_X, one_mul]

private lemma wilsonAvg_X_mul [CharZero K] (c : K) (p : K[X]) :
    wilsonAvg c (X * p) = (X + C (c / 4)) * wilsonAvg c p + C c * X * wilsonDeriv c p := by
  rw [wilsonAvg_mul, wilsonDeriv_X, wilsonAvg_X, mul_one]

theorem wilsonStepFG_inv [CharZero K] (c : K) (fg : K[X] × K[X]) :
    wilsonStepFG c (wilsonStepFGInv c fg) = fg := by
  rcases fg with ⟨f, g⟩
  simp only [wilsonStepFG, wilsonStepFGInv]
  have hc2 : C (c / 2) = C (1 / 2) * C c := by rw [← map_mul]; congr 1; ring
  have hc4 : C (c / 4) = C (1 / 2) * C (1 / 2) * C c := by
    rw [← map_mul, ← map_mul]; congr 1; ring
  have h12 : C (1 / 2 : K) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  ext1
  · simp only [map_add, map_sub, map_neg, mul_assoc, wilsonAvg_C_mul, wilsonDeriv_C_mul,
      wilsonAvg_X_mul, wilsonAvg_wilsonAvg, wilsonDeriv_wilsonAvg,
      Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [hc2, hc4]; ring_nf
    rw [show C (1 / 2 : K) * C c ^ 2 * X * (wilsonDeriv c) ((wilsonDeriv c) g) * 2 =
        (C (1 / 2 : K) * 2) * (C c ^ 2 * X * (wilsonDeriv c) ((wilsonDeriv c) g)) by ring,
      h12, one_mul]
    ring
  · simp only [map_add, map_sub, map_neg, mul_assoc, wilsonAvg_C_mul, wilsonDeriv_C_mul,
      wilsonDeriv_X_mul, wilsonAvg_wilsonAvg, wilsonDeriv_wilsonAvg,
      Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [hc2, hc4]; ring_nf
    rw [show C (1 / 2 : K) * C c * (wilsonAvg c) ((wilsonDeriv c) g) * 2 =
        (C (1 / 2 : K) * 2) * (C c * (wilsonAvg c) ((wilsonDeriv c) g)) by ring,
      h12, one_mul]
    ring

theorem wilsonStepFGInv_step [CharZero K] (c : K) (fg : K[X] × K[X]) :
    wilsonStepFGInv c (wilsonStepFG c fg) = fg := by
  rcases fg with ⟨f, g⟩
  simp only [wilsonStepFG, wilsonStepFGInv]
  have hc2 : C (c / 2) = C (1 / 2) * C c := by rw [← map_mul]; congr 1; ring
  have hc4 : C (c / 4) = C (1 / 2) * C (1 / 2) * C c := by
    rw [← map_mul, ← map_mul]; congr 1; ring
  have h12 : C (1 / 2 : K) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  ext1
  · simp only [map_add, mul_assoc, wilsonAvg_C_mul, wilsonDeriv_C_mul,
      wilsonAvg_X_mul, wilsonAvg_wilsonAvg, wilsonDeriv_wilsonAvg,
      Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [hc2, hc4]; ring_nf
    rw [show C (1 / 2 : K) * C c ^ 2 * X * (wilsonDeriv c) ((wilsonDeriv c) g) * 2 =
        (C (1 / 2 : K) * 2) * (C c ^ 2 * X * (wilsonDeriv c) ((wilsonDeriv c) g)) by ring,
      h12, one_mul]
    ring
  · simp only [map_add, mul_assoc, wilsonAvg_C_mul, wilsonDeriv_C_mul,
      wilsonDeriv_X_mul, wilsonAvg_wilsonAvg, wilsonDeriv_wilsonAvg,
      Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [hc2, hc4]; ring_nf
    rw [show C (1 / 2 : K) * C c * (wilsonAvg c) ((wilsonDeriv c) g) * 2 =
        (C (1 / 2 : K) * 2) * (C c * (wilsonAvg c) ((wilsonDeriv c) g)) by ring,
      h12, one_mul]
    ring

theorem wilsonStepFG_natDegree (c : K) {f g : K[X]} (hf : f.natDegree ≤ 2)
    (hg : g.natDegree ≤ 1) :
    (wilsonStepFG c (f, g)).1.natDegree ≤ 2 ∧ (wilsonStepFG c (f, g)).2.natDegree ≤ 1 := by
  rw [wilsonStepFG]; dsimp only
  have hDf := natDegree_wilsonDeriv_le c f
  have hSf := natDegree_wilsonAvg_le c f
  have hDg : (wilsonDeriv c g).natDegree = 0 := by
    have := natDegree_wilsonDeriv_le c g; omega
  have hSg := natDegree_wilsonAvg_le c g
  refine ⟨(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    (by omega) ((natDegree_C_mul_le _ _).trans (by omega)))) ?_),
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      (by omega) (by omega))) ((natDegree_C_mul_le _ _).trans (by omega)))⟩
  exact natDegree_mul_le.trans (by
    have hcx : (C c * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
    omega)

theorem wilsonStepFGInv_natDegree (c : K) {f g : K[X]} (hf : f.natDegree ≤ 2)
    (hg : g.natDegree ≤ 1) :
    (wilsonStepFGInv c (f, g)).1.natDegree ≤ 2 ∧ (wilsonStepFGInv c (f, g)).2.natDegree ≤ 1 := by
  rw [wilsonStepFGInv]; dsimp only
  have hDf := natDegree_wilsonDeriv_le c f
  have hSf := natDegree_wilsonAvg_le c f
  have hDg : (wilsonDeriv c g).natDegree = 0 := by
    have := natDegree_wilsonDeriv_le c g; omega
  have hSg := natDegree_wilsonAvg_le c g
  refine ⟨(natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
    (by omega) ((natDegree_C_mul_le _ _).trans (by omega)))) ?_),
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      (by rw [natDegree_neg]; omega) (by omega))) ((natDegree_C_mul_le _ _).trans (by omega)))⟩
  exact natDegree_mul_le.trans (by
    have hcx : (C c * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
    omega)

theorem wilsonStepFG_coeffs [CharZero K] (c : K) {f g : K[X]} (hf : f.natDegree ≤ 2)
    (hg : g.natDegree ≤ 1) :
    (wilsonStepFG c (f, g)).1.coeff 2 = f.coeff 2 ∧
      (wilsonStepFG c (f, g)).2.coeff 1 = 2 * f.coeff 2 + g.coeff 1 := by
  rw [wilsonStepFG]; dsimp only
  have hSg := natDegree_wilsonAvg_le c g
  have hDg : (wilsonDeriv c g).natDegree = 0 := by
    have := natDegree_wilsonDeriv_le c g; omega
  have hcxDg : (C c * X * wilsonDeriv c g).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by
      have hcx : (C c * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
      omega)
  constructor
  · have hc2 : (C (c / 2) * wilsonAvg c g).coeff 2 = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt (by omega))
    have hc3 : (C c * X * wilsonDeriv c g).coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_add, coeff_add, coeff_wilsonAvg_top c hf, hc2, hc3, add_zero, add_zero]
  · have hc3 : (C (c / 2) * wilsonDeriv c g).coeff 1 = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt (by omega))
    rw [coeff_add, coeff_add, coeff_wilsonAvg_top c hg, hc3, add_zero]
    have hd2 : (wilsonDeriv c f).coeff 1 = 2 * f.coeff 2 := by
      simpa using coeff_wilsonDeriv_top c hf (n := 2)
    rw [hd2]

theorem wilsonStepFG_iterate_coeffs [CharZero K] (c : K) :
    ∀ (s : ℕ) {f g : K[X]}, f.natDegree ≤ 2 → g.natDegree ≤ 1 →
      ((wilsonStepFG c)^[s] (f, g)).1.natDegree ≤ 2 ∧
      ((wilsonStepFG c)^[s] (f, g)).2.natDegree ≤ 1 ∧
      ((wilsonStepFG c)^[s] (f, g)).1.coeff 2 = f.coeff 2 ∧
      ((wilsonStepFG c)^[s] (f, g)).2.coeff 1 = (2 * s : K) * f.coeff 2 + g.coeff 1
  | 0, f, g, hf, hg => ⟨hf, hg, rfl, by simp⟩
  | s + 1, f, g, hf, hg => by
      have ih := wilsonStepFG_iterate_coeffs c s hf hg
      rw [Function.iterate_succ_apply']
      have hdeg := wilsonStepFG_natDegree c ih.1 ih.2.1
      have hcf := wilsonStepFG_coeffs c ih.1 ih.2.1
      refine ⟨hdeg.1, hdeg.2, by rw [hcf.1, ih.2.2.1], ?_⟩
      rw [hcf.2, ih.2.2.1, ih.2.2.2]
      push_cast; ring

/-- Parameter-shift intertwining for `wilsonDiffOp c`:
`D_c (L_{f,g}(p)) = L_{wilsonStepFG c (f, g)}(D_c p) + C (g.coeff 1) * D_c p`. -/
theorem wilsonDeriv_wilsonDiffOp [CharZero K] (c : K) {f g : K[X]} (hg : g.natDegree ≤ 1)
    (p : K[X]) :
    wilsonDeriv c (wilsonDiffOp c f g p) =
      wilsonDiffOp c (wilsonStepFG c (f, g)).1 (wilsonStepFG c (f, g)).2 (wilsonDeriv c p) +
        C (g.coeff 1) * wilsonDeriv c p := by
  have hDg_eq : wilsonDeriv c g = C (g.coeff 1) := by
    conv_lhs => rw [lin_as_sum hg]
    rw [map_add, wilsonDeriv_C_mul, wilsonDeriv_X, wilsonDeriv_C, mul_one, add_zero]
  rw [wilsonDiffOp_apply, wilsonDiffOp_apply, wilsonStepFG]; dsimp only
  rw [map_add, wilsonDeriv_mul, wilsonDeriv_mul, wilsonAvg_wilsonAvg, wilsonDeriv_wilsonAvg, hDg_eq]
  rw [show wilsonDeriv c ((wilsonDeriv c)^[2] p) = (wilsonDeriv c)^[2] (wilsonDeriv c p) by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]]
  rw [show wilsonAvg c ((wilsonDeriv c)^[2] p) =
    wilsonAvg c (wilsonDeriv c (wilsonDeriv c p)) by rfl]
  ring

private lemma wilsonEigenval_shift_add (a2 b1 : K) (s n : ℕ) :
    wilsonEigenval a2 ((2 * s : K) * a2 + b1) n + wilsonEigenval a2 b1 s =
      wilsonEigenval a2 b1 (n + s) := by
  simp only [wilsonEigenval_def]; push_cast; ring

theorem wilsonDeriv_iterate_wilsonDiffOp [CharZero K] (c : K) :
    ∀ (s : ℕ) {f g : K[X]}, f.natDegree ≤ 2 → g.natDegree ≤ 1 → ∀ p : K[X],
      (wilsonDeriv c)^[s] (wilsonDiffOp c f g p) =
        wilsonDiffOp c ((wilsonStepFG c)^[s] (f, g)).1 ((wilsonStepFG c)^[s] (f, g)).2
            ((wilsonDeriv c)^[s] p) +
          C (wilsonEigenval (f.coeff 2) (g.coeff 1) s) * (wilsonDeriv c)^[s] p
  | 0, f, g, _, _, p => by simp
  | s + 1, f, g, hf, hg, p => by
      have ih := wilsonDeriv_iterate_wilsonDiffOp c s hf hg p
      have hdeg := wilsonStepFG_iterate_coeffs c s hf hg
      rw [Function.iterate_succ_apply', ih, map_add, wilsonDeriv_C_mul,
        wilsonDeriv_wilsonDiffOp c hdeg.2.1, ← Function.iterate_succ_apply' (wilsonStepFG c) s,
        ← Function.iterate_succ_apply' (wilsonDeriv c) s]
      have hev : C (((wilsonStepFG c)^[s] (f, g)).2.coeff 1 +
          wilsonEigenval (f.coeff 2) (g.coeff 1) s) =
          C (wilsonEigenval (f.coeff 2) (g.coeff 1) (s + 1)) := by
        congr 1
        rw [hdeg.2.2.2]
        simpa [add_comm] using wilsonEigenval_shift_add (f.coeff 2) (g.coeff 1) s 1
      rw [add_assoc (wilsonDiffOp c _ _ _), ← add_mul, ← map_add, hev]

theorem wilsonStepFG_iterate_exact [CharZero K] (c : K) :
    ∀ (s : ℕ) {f g : K[X]}, f.natDegree ≤ 2 → g.natDegree ≤ 1 →
      ((wilsonStepFG c)^[s] (f, g)).1 =
        C (f.coeff 2) * X ^ 2 +
          C (f.coeff 1 + (3 : K) / 2 * c * (s : K) * (g.coeff 1 + (s : K) * f.coeff 2)) * X +
          C (f.coeff 0 + c * (s : K) / 2 * g.coeff 0 + c * (s : K) ^ 2 / 4 * f.coeff 1 +
            c ^ 2 * (s : K) ^ 3 / 8 * g.coeff 1 + c ^ 2 * (s : K) ^ 4 / 16 * f.coeff 2) ∧
      ((wilsonStepFG c)^[s] (f, g)).2 =
        C (g.coeff 1 + 2 * (s : K) * f.coeff 2) * X +
          C (g.coeff 0 + (s : K) * f.coeff 1 +
            c * (s : K) ^ 2 / 4 * (3 * g.coeff 1 + 2 * (s : K) * f.coeff 2))
  | 0, f, g, hf, hg => by
      simp only [Function.iterate_zero_apply, Nat.cast_zero, mul_zero, zero_mul,
        zero_pow two_ne_zero, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0),
        zero_div, add_zero]
      exact ⟨quad_as_sum hf, lin_as_sum hg⟩
  | s + 1, f, g, hf, hg => by
      have ih := wilsonStepFG_iterate_exact c s hf hg
      rw [Function.iterate_succ_apply', wilsonStepFG_def, ih.1, ih.2]
      dsimp only
      have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
      have hSx2 : wilsonAvg c (X ^ 2) = X ^ 2 + C (3 / 2 * c) * X + C (c ^ 2 / 16) := by
        rw [wilsonAvg_X_pow, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.cast_one, Nat.choose_zero_right, Nat.choose_self, map_one, one_mul,
          mul_zero, Nat.sub_zero, pow_zero, pow_one, mul_one, Nat.sub_self,
          Nat.div_self zero_lt_two]
        apply Polynomial.funext; intro x
        simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
        ring
      have hDx2 : wilsonDeriv c (X ^ 2) = C 2 * X + C (c / 2) := by
        rw [wilsonDeriv_X_pow, Finset.sum_range_one]
        simp only [mul_zero, Nat.sub_zero, pow_zero, mul_one]
        rw [show Nat.choose 2 1 = 2 by decide]
        apply Polynomial.funext; intro x
        simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
        push_cast; ring
      have hSq : ∀ a2 a1 a0 : K, wilsonAvg c (C a2 * X ^ 2 + C a1 * X + C a0) =
          C a2 * (X ^ 2 + C (3 / 2 * c) * X + C (c ^ 2 / 16)) + C a1 * (X + C (c / 4)) + C a0 :=
        fun a2 a1 a0 ↦ by simp only [map_add, wilsonAvg_C_mul, hSx2, wilsonAvg_X, wilsonAvg_C]
      have hDq : ∀ a2 a1 a0 : K, wilsonDeriv c (C a2 * X ^ 2 + C a1 * X + C a0) =
          C a2 * (C 2 * X + C (c / 2)) + C a1 := fun a2 a1 a0 ↦ by
        simp only [map_add, wilsonDeriv_C_mul, hDx2, wilsonDeriv_X, wilsonDeriv_C,
          mul_one, add_zero]
      have hSl : ∀ b1 b0 : K, wilsonAvg c (C b1 * X + C b0) = C b1 * (X + C (c / 4)) + C b0 :=
        fun b1 b0 ↦ by simp only [map_add, wilsonAvg_C_mul, wilsonAvg_X, wilsonAvg_C]
      have hDl : ∀ b1 b0 : K, wilsonDeriv c (C b1 * X + C b0) = C b1 := fun b1 b0 ↦ by
        simp only [map_add, wilsonDeriv_C_mul, wilsonDeriv_X, wilsonDeriv_C, mul_one, add_zero]
      rw [hSq, hDq, hSl, hDl]
      constructor <;> (
        apply Polynomial.funext; intro x
        simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
        push_cast; ring)

private lemma wilsonCubic_lin_comb (A1 Ax A0 B2 B1 Bx Cx C0 Cm1 t2 t1 x t0 tm1
    y2 y1 yx y0 ym1 c1 κ c4 c5 c6 : K) :
    (A1 * (B2 * (t2 * y2) + B1 * (t1 * y1) + Bx * (x * yx)) +
        Ax * (A1 * (t1 * y1) + Ax * (x * yx) + A0 * (t0 * y0)) +
        A0 * (Cx * (x * yx) + C0 * (t0 * y0) + Cm1 * (tm1 * ym1))) -
      2 * (A1 * (t1 * (B2 * y2 + B1 * y1 + Bx * yx)) +
        Ax * (x * (A1 * y1 + Ax * yx + A0 * y0)) +
        A0 * (t0 * (Cx * yx + C0 * y0 + Cm1 * ym1))) +
      (x - c1) * (A1 * (B2 * y2 + B1 * y1 + Bx * yx) +
        Ax * (A1 * y1 + Ax * yx + A0 * y0) +
        A0 * (Cx * yx + C0 * y0 + Cm1 * ym1)) -
      κ * (A1 * (t1 * y1) + Ax * (x * yx) + A0 * (t0 * y0) + x * (A1 * y1 + Ax * yx + A0 * y0)) -
      c4 * (A1 * y1 + Ax * yx + A0 * y0) - c5 * (x * yx) - c6 * yx =
      (A1 * B2 * (t2 - 2 * t1 + x - c1)) * y2 +
        (A1 * (B1 * t1) + Ax * (A1 * t1) - 2 * (A1 * t1 * B1 + Ax * x * A1) +
          (x - c1) * (A1 * B1 + Ax * A1) - κ * (A1 * t1 + x * A1) - c4 * A1) * y1 +
        (A1 * (Bx * x) + Ax * (Ax * x) + A0 * (Cx * x) -
          2 * (A1 * t1 * Bx + Ax * x * Ax + A0 * t0 * Cx) +
          (x - c1) * (A1 * Bx + Ax * Ax + A0 * Cx) - κ * (2 * x * Ax) -
          c4 * Ax - c5 * x - c6) * yx +
        (Ax * (A0 * t0) + A0 * (C0 * t0) - 2 * (Ax * x * A0 + A0 * t0 * C0) +
          (x - c1) * (Ax * A0 + A0 * C0) - κ * (A0 * t0 + x * A0) - c4 * A0) * y0 +
        (A0 * Cm1 * (tm1 - 2 * t0 + x - c1)) * ym1 := by
  ring

private lemma eq_zero_of_eval_sq_cofinite {L : Type*} [Field L] [Infinite L] (S : Finset L)
    {p : L[X]} (hp : ∀ s : L, s ∉ S → p.eval (s ^ 2) = 0) : p = 0 := by
  classical
  by_contra hp0
  let q : L[X] := p.comp (X ^ 2)
  have hq0 : q ≠ 0 := by
    intro h
    have hd : q.natDegree = p.natDegree * 2 := by
      rw [← natDegree_X_pow (R := L) 2]; exact natDegree_comp
    rw [h, natDegree_zero] at hd
    have hp_deg0 : p.natDegree = 0 := by omega
    obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp hp_deg0
    have ha : a ≠ 0 := fun ha0 ↦ hp0 (by rw [ha0, map_zero])
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset S
    have := hp s hs
    simp [ha] at this
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (q.roots.toFinset ∪ S)
  rw [Finset.mem_union, not_or, Multiset.mem_toFinset, mem_roots hq0] at hs
  exact hs.1 (by simpa [q, eval_comp] using hp s hs.2)

private lemma eval_wilsonDeriv_sq {L : Type*} [Field L] [CharZero L] (δ : L) (hδ : δ ≠ 0)
    (p : L[X]) {s : L} (hs : s ≠ 0) :
    (wilsonDeriv (δ ^ 2) p).eval (s ^ 2) =
      (p.eval ((s + δ / 2) ^ 2) - p.eval ((s - δ / 2) ^ 2)) / (2 * δ * s) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
      simp only [map_add, eval_add, hf, hg]; ring
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, wilsonDeriv_C_mul, wilsonDeriv_X_pow]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      have h2ds : 2 * δ * s ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hδ) hs
      apply eq_div_of_mul_eq h2ds
      let u : L := s ^ 2 + δ ^ 2 / 4
      let v : L := δ * s
      have hp1 : (s + δ / 2) ^ 2 = u + v := by dsimp [u, v]; ring
      have hp2 : (s - δ / 2) ^ 2 = u - v := by dsimp [u, v]; ring
      rw [hp1, hp2]
      have hbin1 : (u + v) ^ n = ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : L) * u ^ (n - k) * v ^ k := by
        rw [add_comm u v, add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hbin2 : (u - v) ^ n = ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : L) * u ^ (n - k) * (-v) ^ k := by
        rw [sub_eq_add_neg, add_comm u (-v), add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hsub : (u + v) ^ n - (u - v) ^ n = ∑ k ∈ Finset.range (n + 1),
          if k % 2 = 1 then 2 * (Nat.choose n k : L) * u ^ (n - k) * v ^ k else 0 := by
        rw [hbin1, hbin2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
        · have hmod : (2 * j) % 2 ≠ 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod), pow_mul v 2 j, pow_mul (-v) 2 j,
            neg_sq, sub_self]
        · have hmod : (2 * j + 1) % 2 = 1 := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h), neg_pow, Odd.neg_one_pow ⟨j, rfl⟩]
          ring
      have hsum_odd : (∑ k ∈ Finset.range (n + 1),
            if k % 2 = 1 then 2 * (Nat.choose n k : L) * u ^ (n - k) * v ^ k else 0) =
          ∑ j ∈ Finset.range ((n + 1) / 2),
            2 * (Nat.choose n (2 * j + 1) : L) * u ^ (n - 1 - 2 * j) * v ^ (2 * j + 1) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun k _ ↦ k / 2) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk; rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_filter] at hk₁ hk₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          refine ⟨2 * j + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
            by omega⟩
        · intro k hk; rw [Finset.mem_filter] at hk
          have hk_eq : 2 * (k / 2) + 1 = k := by omega
          rw [hk_eq, show n - k = n - 1 - 2 * (k / 2) by omega]
      rw [← mul_sub, hsub, hsum_odd, Finset.mul_sum, eval_finsetSum]
      simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [u, v]
      rw [show δ ^ 2 * s ^ 2 = (δ * s) ^ 2 by ring, ← pow_mul, mul_comm 2 j, pow_succ]
      ring

private lemma eval_wilsonAvg_sq {L : Type*} [Field L] [CharZero L] (δ : L) (p : L[X]) (s : L) :
    (wilsonAvg (δ ^ 2) p).eval (s ^ 2) =
      (p.eval ((s + δ / 2) ^ 2) + p.eval ((s - δ / 2) ^ 2)) / 2 := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
      simp only [map_add, eval_add, hf, hg]; ring
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, wilsonAvg_C_mul, wilsonAvg_X_pow]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      apply eq_div_of_mul_eq (two_ne_zero : (2 : L) ≠ 0)
      let u : L := s ^ 2 + δ ^ 2 / 4
      let v : L := δ * s
      have hp1 : (s + δ / 2) ^ 2 = u + v := by dsimp [u, v]; ring
      have hp2 : (s - δ / 2) ^ 2 = u - v := by dsimp [u, v]; ring
      rw [hp1, hp2]
      have hbin1 : (u + v) ^ n = ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : L) * u ^ (n - k) * v ^ k := by
        rw [add_comm u v, add_pow]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hbin2 : (u - v) ^ n = ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : L) * u ^ (n - k) * (-v) ^ k := by
        rw [sub_eq_add_neg, add_comm u (-v), add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hadd : (u + v) ^ n + (u - v) ^ n = ∑ k ∈ Finset.range (n + 1),
          if k % 2 = 0 then 2 * (Nat.choose n k : L) * u ^ (n - k) * v ^ k else 0 := by
        rw [hbin1, hbin2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
        · have hmod : (2 * j) % 2 = 0 := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h), pow_mul v 2 j, pow_mul (-v) 2 j,
            neg_sq]; ring
        · have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod), neg_pow, Odd.neg_one_pow ⟨j, rfl⟩]; ring
      have hsum_even : (∑ k ∈ Finset.range (n + 1),
            if k % 2 = 0 then 2 * (Nat.choose n k : L) * u ^ (n - k) * v ^ k else 0) =
          ∑ j ∈ Finset.range (n / 2 + 1),
            2 * (Nat.choose n (2 * j) : L) * u ^ (n - 2 * j) * v ^ (2 * j) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun k _ ↦ k / 2) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk; rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_filter] at hk₁ hk₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          refine ⟨2 * j, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        · intro k hk; rw [Finset.mem_filter] at hk
          have hk_eq : 2 * (k / 2) = k := by omega
          rw [hk_eq]
      rw [← mul_add, hadd, hsum_even, Finset.mul_sum, eval_finsetSum]
      simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [u, v]
      rw [show δ ^ 2 * s ^ 2 = (δ * s) ^ 2 by ring, ← pow_mul, mul_comm 2 j]
      ring

private lemma wilson_algebraicClosure_lift (c : K) {p q : K[X]}
    (h : ∀ δ : AlgebraicClosure K, δ ≠ 0 →
      δ ^ 2 = algebraMap K (AlgebraicClosure K) c →
      p.map (algebraMap K (AlgebraicClosure K)) = q.map (algebraMap K (AlgebraicClosure K)))
    (h0 : c = 0 → p = q) : p = q := by
  by_cases hc : c = 0
  · exact h0 hc
  · let φ := algebraMap K (AlgebraicClosure K)
    obtain ⟨δ, hδsq⟩ := IsAlgClosed.isSquare (φ c)
    have hδ : δ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hδsq
      exact hc (φ.injective (hδsq.trans (map_zero φ).symm))
    exact map_injective φ φ.injective (h δ hδ (by simpa [sq] using hδsq.symm))

private lemma map_wilsonDiffOp {L : Type*} [Field L] (φ : K →+* L) (c : K) (f g p : K[X]) :
    (wilsonDiffOp c f g p).map φ = wilsonDiffOp (φ c) (f.map φ) (g.map φ) (p.map φ) := by
  simp only [wilsonDiffOp_apply, Function.iterate_succ_apply', Function.iterate_zero_apply,
    Polynomial.map_add, Polynomial.map_mul, map_wilsonDeriv, map_wilsonAvg]

private lemma eval_wilsonDiffOp_sq {L : Type*} [Field L] [CharZero L] (δ : L) (hδ : δ ≠ 0)
    (f g p : L[X]) {s : L} (hs0 : s ≠ 0) (hs1 : s + δ / 2 ≠ 0) (hsm1 : s - δ / 2 ≠ 0) :
    let c := δ ^ 2
    let A1 := (f.eval (s ^ 2) + δ * s * g.eval (s ^ 2)) / (4 * c * s * (s + δ / 2))
    let A0 := (f.eval (s ^ 2) - δ * s * g.eval (s ^ 2)) / (4 * c * s * (s - δ / 2))
    let Ax := -(A1 + A0)
    (wilsonDiffOp c f g p).eval (s ^ 2) =
      A1 * p.eval ((s + δ) ^ 2) + Ax * p.eval (s ^ 2) + A0 * p.eval ((s - δ) ^ 2) := by
  dsimp only
  rw [wilsonDiffOp_apply, eval_add, eval_mul, eval_mul,
    Function.iterate_succ_apply', Function.iterate_one,
    eval_wilsonDeriv_sq δ hδ (wilsonDeriv (δ ^ 2) p) hs0,
    eval_wilsonAvg_sq δ (wilsonDeriv (δ ^ 2) p) s,
    eval_wilsonDeriv_sq δ hδ p hs1, eval_wilsonDeriv_sq δ hδ p hsm1]
  have h4 : (4 : L) ≠ 0 := by norm_num
  have hc0 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ
  have hp_eq : (s + δ / 2 + δ / 2) ^ 2 = (s + δ) ^ 2 := by ring
  have hm_eq : (s + δ / 2 - δ / 2) ^ 2 = s ^ 2 := by ring
  have hm2_eq : (s - δ / 2 + δ / 2) ^ 2 = s ^ 2 := by ring
  have hmm_eq : (s - δ / 2 - δ / 2) ^ 2 = (s - δ) ^ 2 := by ring
  rw [hp_eq, hm_eq, hm2_eq, hmm_eq]
  field_simp [h4, two_ne_zero, hδ, hc0, hs0, hs1, hsm1]
  ring

private lemma wilsonCubic_k1_aux [CharZero K] (ε s a2 a1 a0 b1 b0 : K) (hε : ε ≠ 0)
    (hs0 : s ≠ 0) (hsm1 : s - ε ≠ 0) (hs1 : s + ε ≠ 0)
    (hs2 : s + 2 * ε ≠ 0) (hs3 : s + 3 * ε ≠ 0) :
    let δ := 2 * ε
    let c := δ ^ 2
    let t1 := (s + δ) ^ 2
    let x := s ^ 2
    let fx := a2 * x ^ 2 + a1 * x + a0
    let ft1 := a2 * t1 ^ 2 + a1 * t1 + a0
    let gx := b1 * x + b0
    let gt1 := b1 * t1 + b0
    let A1 := (fx + δ * s * gx) / (4 * c * s * (s + ε))
    let A0 := (fx - δ * s * gx) / (4 * c * s * (s - ε))
    let Ax := -(A1 + A0)
    let B2 := (ft1 + δ * (s + δ) * gt1) / (4 * c * (s + 2 * ε) * (s + 3 * ε))
    let Bx := (ft1 - δ * (s + δ) * gt1) / (4 * c * (s + 2 * ε) * (s + ε))
    let B1 := -(B2 + Bx)
    let c1 := 2 * c
    let κ := 2 * a2
    let c4 := 2 * a1 - c * b1
    (x - t1 - c1) * B1 + (t1 - x - c1) * Ax - κ * (t1 + x) - c4 = 0 := by
  intro δ c t1 x fx ft1 gx gt1 A1 A0 Ax B2 Bx B1 c1 κ c4
  have h16 : (16 : K) ≠ 0 := by norm_num
  have h4 : (4 : K) ≠ 0 := by norm_num
  let D : K := 16 * ε ^ 2 * s * (s - ε) * (s + ε) * (s + 2 * ε) * (s + 3 * ε)
  have hD : D ≠ 0 := by
    dsimp only [D]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero h16 (pow_ne_zero 2 hε)) hs0) hsm1) hs1) hs2) hs3
  have hA1m : (4 * (2 * ε) ^ 2 * s * (s + ε)) * A1 = fx + 2 * ε * s * gx := by
    dsimp only [A1, δ, c]
    rw [mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2
      (mul_ne_zero two_ne_zero hε))) hs0) hs1)]
  have hA0m : (4 * (2 * ε) ^ 2 * s * (s - ε)) * A0 = fx - 2 * ε * s * gx := by
    dsimp only [A0, δ, c]
    rw [mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2
      (mul_ne_zero two_ne_zero hε))) hs0) hsm1)]
  have hB2m : (4 * (2 * ε) ^ 2 * (s + 2 * ε) * (s + 3 * ε)) * B2 =
      ft1 + 2 * ε * (s + 2 * ε) * gt1 := by
    dsimp only [B2, δ, c]
    rw [mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2
      (mul_ne_zero two_ne_zero hε))) hs2) hs3)]
  have hBxm : (4 * (2 * ε) ^ 2 * (s + 2 * ε) * (s + ε)) * Bx =
      ft1 - 2 * ε * (s + 2 * ε) * gt1 := by
    dsimp only [Bx, δ, c]
    rw [mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2
      (mul_ne_zero two_ne_zero hε))) hs2) hs1)]
  have hA1 : D * A1 = ((s - ε) * (s + 2 * ε) * (s + 3 * ε)) *
      ((4 * (2 * ε) ^ 2 * s * (s + ε)) * A1) := by dsimp only [D]; ring
  have hA0 : D * A0 = ((s + ε) * (s + 2 * ε) * (s + 3 * ε)) *
      ((4 * (2 * ε) ^ 2 * s * (s - ε)) * A0) := by dsimp only [D]; ring
  have hB2 : D * B2 = (s * (s - ε) * (s + ε)) *
      ((4 * (2 * ε) ^ 2 * (s + 2 * ε) * (s + 3 * ε)) * B2) := by dsimp only [D]; ring
  have hBx : D * Bx = (s * (s - ε) * (s + 3 * ε)) *
      ((4 * (2 * ε) ^ 2 * (s + 2 * ε) * (s + ε)) * Bx) := by dsimp only [D]; ring
  apply mul_left_cancel₀ hD
  rw [mul_zero]
  have hsplit : D * ((x - t1 - c1) * B1 + (t1 - x - c1) * Ax - κ * (t1 + x) - c4) =
      -(x - t1 - c1) * (D * B2 + D * Bx) - (t1 - x - c1) * (D * A1 + D * A0) -
        D * (κ * (t1 + x) + c4) := by
    dsimp only [B1, Ax]; ring
  rw [hsplit, hA1, hA0, hB2, hBx, hA1m, hA0m, hB2m, hBxm]
  dsimp only [fx, ft1, gx, gt1, t1, x, c1, κ, c4, δ, c, D]
  ring

private lemma wilsonCubic_k1_eq_zero [CharZero K] (δ s a2 a1 a0 b1 b0 : K) (hδ : δ ≠ 0)
    (hs0 : s ≠ 0) (hsm1 : s - δ / 2 ≠ 0) (hs1 : s + δ / 2 ≠ 0)
    (hs2 : s + δ ≠ 0) (hs3 : s + 3 * δ / 2 ≠ 0) :
    let c := δ ^ 2
    let t1 := (s + δ) ^ 2
    let x := s ^ 2
    let fx := a2 * x ^ 2 + a1 * x + a0
    let ft1 := a2 * t1 ^ 2 + a1 * t1 + a0
    let gx := b1 * x + b0
    let gt1 := b1 * t1 + b0
    let A1 := (fx + δ * s * gx) / (4 * c * s * (s + δ / 2))
    let A0 := (fx - δ * s * gx) / (4 * c * s * (s - δ / 2))
    let Ax := -(A1 + A0)
    let B2 := (ft1 + δ * (s + δ) * gt1) / (4 * c * (s + δ) * (s + 3 * δ / 2))
    let Bx := (ft1 - δ * (s + δ) * gt1) / (4 * c * (s + δ) * (s + δ / 2))
    let B1 := -(B2 + Bx)
    let c1 := 2 * c
    let κ := 2 * a2
    let c4 := 2 * a1 - c * b1
    A1 * (B1 * t1) + Ax * (A1 * t1) - 2 * (A1 * t1 * B1 + Ax * x * A1) +
      (x - c1) * (A1 * B1 + Ax * A1) - κ * (A1 * t1 + x * A1) - c4 * A1 = 0 := by
  intro c t1 x fx ft1 gx gt1 A1 A0 Ax B2 Bx B1 c1 κ c4
  have hfac : ∀ u v w p q r m z : K,
      u * (w * p) + v * (u * p) - 2 * (u * p * w + v * q * u) +
        (q - r) * (u * w + v * u) - m * (u * p + q * u) - z * u =
      u * ((q - p - r) * w + (p - q - r) * v - m * (p + q) - z) :=
    fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hfac]
  have haux := wilsonCubic_k1_aux (δ / 2) s a2 a1 a0 b1 b0 (div_ne_zero hδ two_ne_zero)
    hs0 hsm1 hs1 (by rw [show 2 * (δ / 2) = δ by ring]; exact hs2)
    (by rw [show 3 * (δ / 2) = 3 * δ / 2 by ring]; exact hs3)
  have h2d : 2 * (δ / 2) = δ := by ring
  have h3d : 3 * (δ / 2) = 3 * δ / 2 := by ring
  dsimp only at haux
  rw [h2d, h3d] at haux
  dsimp only [B1, B2, Bx, Ax, A1, A0, fx, ft1, gx, gt1, t1, x, c1, κ, c4, c]
  rw [haux, mul_zero]

private lemma wilsonCubic_k0_eq_zero [CharZero K] (δ s a2 a1 a0 b1 b0 : K) (hδ : δ ≠ 0)
    (hs0 : s ≠ 0) (hsm1 : s - δ / 2 ≠ 0) (hs1 : s + δ / 2 ≠ 0)
    (hsm2 : s - δ ≠ 0) (hsm3 : s - 3 * δ / 2 ≠ 0) :
    let c := δ ^ 2
    let t0 := (s - δ) ^ 2
    let x := s ^ 2
    let fx := a2 * x ^ 2 + a1 * x + a0
    let ft0 := a2 * t0 ^ 2 + a1 * t0 + a0
    let gx := b1 * x + b0
    let gt0 := b1 * t0 + b0
    let A1 := (fx + δ * s * gx) / (4 * c * s * (s + δ / 2))
    let A0 := (fx - δ * s * gx) / (4 * c * s * (s - δ / 2))
    let Ax := -(A1 + A0)
    let Cx := (ft0 + δ * (s - δ) * gt0) / (4 * c * (s - δ) * (s - δ / 2))
    let Cm1 := (ft0 - δ * (s - δ) * gt0) / (4 * c * (s - δ) * (s - 3 * δ / 2))
    let C0 := -(Cx + Cm1)
    let c1 := 2 * c
    let κ := 2 * a2
    let c4 := 2 * a1 - c * b1
    Ax * (A0 * t0) + A0 * (C0 * t0) - 2 * (Ax * x * A0 + A0 * t0 * C0) +
      (x - c1) * (Ax * A0 + A0 * C0) - κ * (A0 * t0 + x * A0) - c4 * A0 = 0 := by
  intro c t0 x fx ft0 gx gt0 A1 A0 Ax Cx Cm1 C0 c1 κ c4
  have hfac : ∀ u v w p q r m z : K,
      v * (u * p) + u * (w * p) - 2 * (v * q * u + u * p * w) +
        (q - r) * (v * u + u * w) - m * (u * p + q * u) - z * u =
      u * ((q - p - r) * w + (p - q - r) * v - m * (p + q) - z) :=
    fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hfac]
  have haux := wilsonCubic_k1_aux (-(δ / 2)) s a2 a1 a0 b1 b0
    (neg_ne_zero.mpr (div_ne_zero hδ two_ne_zero)) hs0
    (by rw [sub_neg_eq_add]; exact hs1) (by rw [← sub_eq_add_neg]; exact hsm1)
    (by rw [show s + 2 * -(δ / 2) = s - δ by ring]; exact hsm2)
    (by rw [show s + 3 * -(δ / 2) = s - 3 * δ / 2 by ring]; exact hsm3)
  dsimp only at haux
  have hc_eq : (2 * -(δ / 2)) ^ 2 = δ ^ 2 := by ring
  have ht0_eq : s + 2 * -(δ / 2) = s - δ := by ring
  have hsm3_eq : s + 3 * -(δ / 2) = s - 3 * δ / 2 := by ring
  have h2d : 2 * -(δ / 2) = -δ := by ring
  have hsm1_eq : s + -(δ / 2) = s - δ / 2 := by ring
  have hs1_eq : s - -(δ / 2) = s + δ / 2 := by ring
  rw [hc_eq, ht0_eq, hsm3_eq, h2d, hsm1_eq, hs1_eq] at haux
  have hsym' : (ft0 + -δ * (s - δ) * gt0) / (4 * δ ^ 2 * (s - δ) * (s - 3 * δ / 2)) +
      (ft0 - -δ * (s - δ) * gt0) / (4 * δ ^ 2 * (s - δ) * (s - δ / 2)) =
      (ft0 + δ * (s - δ) * gt0) / (4 * c * (s - δ) * (s - δ / 2)) +
      (ft0 - δ * (s - δ) * gt0) / (4 * c * (s - δ) * (s - 3 * δ / 2)) := by
    dsimp only [c]; ring
  have hAx_sym : (fx + -δ * s * gx) / (4 * δ ^ 2 * s * (s - δ / 2)) +
      (fx - -δ * s * gx) / (4 * δ ^ 2 * s * (s + δ / 2)) = A1 + A0 := by
    dsimp only [A1, A0, c]; ring
  dsimp only [C0, Cx, Cm1, Ax, fx, ft0, gx, gt0, t0, x, c1, κ, c4, c] at haux ⊢
  rw [hsym', hAx_sym] at haux
  rw [haux, mul_zero]

private lemma wilsonCubic_kx_aux [CharZero K] (ε s a2 a1 a0 b1 b0 : K) (hε : ε ≠ 0)
    (hs0 : s ≠ 0) (hsm1 : s - ε ≠ 0) (hs1 : s + ε ≠ 0)
    (hsm2 : s - 2 * ε ≠ 0) (hs2 : s + 2 * ε ≠ 0) :
    let δ := 2 * ε; let c := δ ^ 2
    let t1 := (s + δ) ^ 2; let t0 := (s - δ) ^ 2; let x := s ^ 2
    let fx := a2 * x ^ 2 + a1 * x + a0
    let ft1 := a2 * t1 ^ 2 + a1 * t1 + a0
    let ft0 := a2 * t0 ^ 2 + a1 * t0 + a0
    let gx := b1 * x + b0; let gt1 := b1 * t1 + b0; let gt0 := b1 * t0 + b0
    let A1 := (fx + δ * s * gx) / (4 * c * s * (s + ε))
    let A0 := (fx - δ * s * gx) / (4 * c * s * (s - ε))
    let Ax := -(A1 + A0)
    let Bx := (ft1 - δ * (s + δ) * gt1) / (4 * c * (s + 2 * ε) * (s + ε))
    let Cx := (ft0 + δ * (s - δ) * gt0) / (4 * c * (s - 2 * ε) * (s - ε))
    A1 * (Bx * x) + Ax * (Ax * x) + A0 * (Cx * x) -
      2 * (A1 * t1 * Bx + Ax * x * Ax + A0 * t0 * Cx) +
      (x - 2 * c) * (A1 * Bx + Ax * Ax + A0 * Cx) - (2 * a2) * (2 * x * Ax) -
      (2 * a1 - c * b1) * Ax - (b1 * (b1 - 2 * a2)) * x - ((b1 - 2 * a2) * b0) = 0 := by
  intro δ c t1 t0 x fx ft1 ft0 gx gt1 gt0 A1 A0 Ax Bx Cx
  have hfac : ∀ a1 ax a0 bx cx t1 x t0 c1 κ c4 c5 c6 : K,
      a1 * (bx * x) + ax * (ax * x) + a0 * (cx * x) -
        2 * (a1 * t1 * bx + ax * x * ax + a0 * t0 * cx) +
        (x - c1) * (a1 * bx + ax * ax + a0 * cx) - κ * (2 * x * ax) -
        c4 * ax - c5 * x - c6 =
      a1 * bx * (2 * x - 2 * t1 - c1) + a0 * cx * (2 * x - 2 * t0 - c1) +
        ax * ax * (2 * x - 2 * x - c1) - (2 * κ * x + c4) * ax - c5 * x - c6 :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by ring
  rw [hfac]
  have hx1 : 2 * x - 2 * t1 - 2 * c = -8 * ε * (s + 2 * ε) := by dsimp only [x, t1, c, δ]; ring
  have hx0 : 2 * x - 2 * t0 - 2 * c = 8 * ε * (s - 2 * ε) := by dsimp only [x, t0, c, δ]; ring
  have hxx : 2 * x - 2 * x - 2 * c = -8 * ε ^ 2 := by dsimp only [x, c, δ]; ring
  have h32 : (32 : K) ≠ 0 := by norm_num
  have h4 : (4 : K) ≠ 0 := by norm_num
  let D : K := 32 * ε ^ 3 * s * (s + ε) ^ 2 * (s - ε) ^ 2
  have hD : D ≠ 0 := by
    dsimp only [D]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h32 (pow_ne_zero 3 hε)) hs0)
      (pow_ne_zero 2 hs1)) (pow_ne_zero 2 hsm1)
  have hA1m : (4 * (2 * ε) ^ 2 * s * (s + ε)) * A1 = fx + 2 * ε * s * gx := by
    dsimp only [A1, δ, c]
    rw [mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2
      (mul_ne_zero two_ne_zero hε))) hs0) hs1)]
  have hA0m : (4 * (2 * ε) ^ 2 * s * (s - ε)) * A0 = fx - 2 * ε * s * gx := by
    dsimp only [A0, δ, c]
    rw [mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2
      (mul_ne_zero two_ne_zero hε))) hs0) hsm1)]
  have hBxm : (4 * (2 * ε) ^ 2 * (s + 2 * ε) * (s + ε)) * Bx =
      ft1 - 2 * ε * (s + 2 * ε) * gt1 := by
    dsimp only [Bx, δ, c]
    rw [mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2
      (mul_ne_zero two_ne_zero hε))) hs2) hs1)]
  have hCxm : (4 * (2 * ε) ^ 2 * (s - 2 * ε) * (s - ε)) * Cx =
      ft0 + 2 * ε * (s - 2 * ε) * gt0 := by
    dsimp only [Cx, δ, c]
    rw [mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2
      (mul_ne_zero two_ne_zero hε))) hsm2) hsm1)]
  have hAxm : (8 * ε ^ 2 * (s + ε) * (s - ε)) * Ax = -(fx - 2 * ε ^ 2 * gx) := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hs0)
    have h1 : 2 * s * ((8 * ε ^ 2 * (s + ε) * (s - ε)) * Ax) =
        -(s - ε) * ((4 * (2 * ε) ^ 2 * s * (s + ε)) * A1) -
          (s + ε) * ((4 * (2 * ε) ^ 2 * s * (s - ε)) * A0) := by
      dsimp only [Ax]; ring
    rw [h1, hA1m, hA0m]; ring
  have hDAB : D * (A1 * Bx * (2 * x - 2 * t1 - 2 * c)) =
      -(s - ε) ^ 2 * ((4 * (2 * ε) ^ 2 * s * (s + ε)) * A1) *
        ((4 * (2 * ε) ^ 2 * (s + 2 * ε) * (s + ε)) * Bx) := by
    rw [hx1]; dsimp only [D]; ring
  have hDAC : D * (A0 * Cx * (2 * x - 2 * t0 - 2 * c)) =
      (s + ε) ^ 2 * ((4 * (2 * ε) ^ 2 * s * (s - ε)) * A0) *
        ((4 * (2 * ε) ^ 2 * (s - 2 * ε) * (s - ε)) * Cx) := by
    rw [hx0]; dsimp only [D]; ring
  have hDAx2 : D * (Ax * Ax * (2 * x - 2 * x - 2 * c)) =
      -4 * ε * s * ((8 * ε ^ 2 * (s + ε) * (s - ε)) * Ax) ^ 2 := by
    rw [hxx]; dsimp only [D]; ring
  have hDAx1 : D * ((2 * (2 * a2) * x + (2 * a1 - c * b1)) * Ax) =
      4 * ε * s * (s + ε) * (s - ε) * (2 * (2 * a2) * x + (2 * a1 - c * b1)) *
        ((8 * ε ^ 2 * (s + ε) * (s - ε)) * Ax) := by
    dsimp only [D]; ring
  apply mul_left_cancel₀ hD
  rw [mul_zero]
  have hdist : D * (A1 * Bx * (2 * x - 2 * t1 - 2 * c) + A0 * Cx * (2 * x - 2 * t0 - 2 * c) +
      Ax * Ax * (2 * x - 2 * x - 2 * c) - (2 * (2 * a2) * x + (2 * a1 - c * b1)) * Ax -
      (b1 * (b1 - 2 * a2)) * x - ((b1 - 2 * a2) * b0)) =
      D * (A1 * Bx * (2 * x - 2 * t1 - 2 * c)) + D * (A0 * Cx * (2 * x - 2 * t0 - 2 * c)) +
        D * (Ax * Ax * (2 * x - 2 * x - 2 * c)) -
        D * ((2 * (2 * a2) * x + (2 * a1 - c * b1)) * Ax) -
        D * ((b1 * (b1 - 2 * a2)) * x + ((b1 - 2 * a2) * b0)) := by ring
  rw [hdist, hDAB, hDAC, hDAx2, hDAx1, hA1m, hA0m, hBxm, hCxm, hAxm]
  dsimp only [fx, ft1, ft0, gx, gt1, gt0, t1, t0, x, c, δ, D]
  ring

private lemma wilsonCubic_kx_eq_zero [CharZero K] (δ s a2 a1 a0 b1 b0 : K) (hδ : δ ≠ 0)
    (hs0 : s ≠ 0) (hsm1 : s - δ / 2 ≠ 0) (hs1 : s + δ / 2 ≠ 0)
    (hsm2 : s - δ ≠ 0) (hs2 : s + δ ≠ 0) :
    let c := δ ^ 2; let t1 := (s + δ) ^ 2; let t0 := (s - δ) ^ 2; let x := s ^ 2
    let fx := a2 * x ^ 2 + a1 * x + a0
    let ft1 := a2 * t1 ^ 2 + a1 * t1 + a0
    let ft0 := a2 * t0 ^ 2 + a1 * t0 + a0
    let gx := b1 * x + b0; let gt1 := b1 * t1 + b0; let gt0 := b1 * t0 + b0
    let A1 := (fx + δ * s * gx) / (4 * c * s * (s + δ / 2))
    let A0 := (fx - δ * s * gx) / (4 * c * s * (s - δ / 2))
    let Ax := -(A1 + A0)
    let Bx := (ft1 - δ * (s + δ) * gt1) / (4 * c * (s + δ) * (s + δ / 2))
    let Cx := (ft0 + δ * (s - δ) * gt0) / (4 * c * (s - δ) * (s - δ / 2))
    A1 * (Bx * x) + Ax * (Ax * x) + A0 * (Cx * x) -
      2 * (A1 * t1 * Bx + Ax * x * Ax + A0 * t0 * Cx) +
      (x - 2 * c) * (A1 * Bx + Ax * Ax + A0 * Cx) - (2 * a2) * (2 * x * Ax) -
      (2 * a1 - c * b1) * Ax - (b1 * (b1 - 2 * a2)) * x - ((b1 - 2 * a2) * b0) = 0 := by
  have haux := wilsonCubic_kx_aux (δ / 2) s a2 a1 a0 b1 b0 (div_ne_zero hδ two_ne_zero)
    hs0 hsm1 hs1 (by rw [show 2 * (δ / 2) = δ by ring]; exact hsm2)
    (by rw [show 2 * (δ / 2) = δ by ring]; exact hs2)
  have h2d : 2 * (δ / 2) = δ := by ring
  dsimp only at haux ⊢
  rwa [h2d] at haux

/-- **Uniform Cubic Relation for `wilsonDiffOp c f g`**:
For any `c : K` (including `c = 0`), `f, g : K[X]` with `deg f ≤ 2`, `deg g ≤ 1` over a field `K`
of characteristic zero, writing `a₂ = f.coeff 2`, `a₁ = f.coeff 1`, `b₁ = g.coeff 1`,
`b₀ = g.coeff 0`, `L := wilsonDiffOp c f g`, `c₁ = 2 * c`, `κ = 2 * a₂`,
`c₄ = 2 * a₁ - c * b₁`, `c₅ = b₁ * (b₁ - 2 * a₂)`, `c₆ = (b₁ - 2 * a₂) * b₀`,
the operator identity
`L(L(X y)) - 2 L(X L y) + (X - c₁) L(L y) - κ (L(X y) + X L y) - c₄ L y - c₅ (X y) - c₆ y = 0`
holds identically for all `y : K[X]`. -/
theorem wilsonDiffOp_cubic_zero [CharZero K] (c : K) {f g : K[X]} (hf : f.natDegree ≤ 2)
    (hg : g.natDegree ≤ 1) (y : K[X]) :
    let a2 := f.coeff 2; let a1 := f.coeff 1; let b1 := g.coeff 1; let b0 := g.coeff 0
    let L := wilsonDiffOp c f g
    let c1 := 2 * c
    let κ := 2 * a2
    let c4 := 2 * a1 - c * b1
    let c5 := b1 * (b1 - 2 * a2)
    let c6 := (b1 - 2 * a2) * b0
    L (L (X * y)) - C 2 * L (X * L y) + (X - C c1) * L (L y) -
      C κ * (L (X * y) + X * L y) - C c4 * L y - C c5 * (X * y) - C c6 * y = 0 := by
  dsimp only
  apply wilson_algebraicClosure_lift c
  · intro δ hδ hδsq
    let L := AlgebraicClosure K
    let φ := algebraMap K L
    have : CharZero L := charZero_of_injective_algebraMap φ.injective
    have : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
    have hcoeff_f : ∀ i, (f.map φ).coeff i = φ (f.coeff i) := fun i ↦ coeff_map φ i
    have hcoeff_g : ∀ i, (g.map φ).coeff i = φ (g.coeff i) := fun i ↦ coeff_map φ i
    have hfm : (f.map φ).natDegree ≤ 2 := (natDegree_map_le).trans hf
    have hgm : (g.map φ).natDegree ≤ 1 := (natDegree_map_le).trans hg
    have hf_ev : ∀ s, (f.map φ).eval s =
        φ (f.coeff 2) * s ^ 2 + φ (f.coeff 1) * s + φ (f.coeff 0) := fun s ↦ by
      rw [← hcoeff_f 2, ← hcoeff_f 1, ← hcoeff_f 0]
      conv_lhs => rw [quad_as_sum hfm]
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    have hg_ev : ∀ s, (g.map φ).eval s = φ (g.coeff 1) * s + φ (g.coeff 0) := fun s ↦ by
      rw [← hcoeff_g 1, ← hcoeff_g 0]
      conv_lhs => rw [lin_as_sum hgm]
      simp only [eval_add, eval_mul, eval_C, eval_X]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, map_C, map_X,
      map_wilsonDiffOp, Polynomial.map_zero, map_ofNat, ← hδsq]
    classical
    let S : Finset L := {0, δ / 2, -(δ / 2), δ, -δ, 3 * δ / 2, -(3 * δ / 2)}
    refine eq_zero_of_eval_sq_cofinite S fun s hs ↦ ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    rcases hs with ⟨hs0, hs_p1, hs_m1, hs_p2, hs_m2, hs_p3, hs_m3⟩
    have hs1 : s + δ / 2 ≠ 0 := fun h ↦ hs_m1 (by linear_combination h)
    have hsm1 : s - δ / 2 ≠ 0 := sub_ne_zero.mpr hs_p1
    have hs2 : s + δ ≠ 0 := fun h ↦ hs_m2 (by linear_combination h)
    have hsm2 : s - δ ≠ 0 := sub_ne_zero.mpr hs_p2
    have hs3 : s + 3 * δ / 2 ≠ 0 := fun h ↦ hs_m3 (by linear_combination h)
    have hsm3 : s - 3 * δ / 2 ≠ 0 := sub_ne_zero.mpr hs_p3
    let a2 := φ (f.coeff 2); let a1 := φ (f.coeff 1); let a0 := φ (f.coeff 0)
    let b1 := φ (g.coeff 1); let b0 := φ (g.coeff 0)
    let t2 := (s + 2 * δ) ^ 2
    let t1 := (s + δ) ^ 2
    let t0 := (s - δ) ^ 2
    let tm1 := (s - 2 * δ) ^ 2
    let fx := a2 * (s ^ 2) ^ 2 + a1 * s ^ 2 + a0
    let ft1 := a2 * t1 ^ 2 + a1 * t1 + a0
    let ft0 := a2 * t0 ^ 2 + a1 * t0 + a0
    let gx := b1 * s ^ 2 + b0
    let gt1 := b1 * t1 + b0
    let gt0 := b1 * t0 + b0
    let A1 := (fx + δ * s * gx) / (4 * δ ^ 2 * s * (s + δ / 2))
    let A0 := (fx - δ * s * gx) / (4 * δ ^ 2 * s * (s - δ / 2))
    let Ax := -(A1 + A0)
    let B2 := (ft1 + δ * (s + δ) * gt1) / (4 * δ ^ 2 * (s + δ) * (s + 3 * δ / 2))
    let Bx := (ft1 - δ * (s + δ) * gt1) / (4 * δ ^ 2 * (s + δ) * (s + δ / 2))
    let B1 := -(B2 + Bx)
    let Cx := (ft0 + δ * (s - δ) * gt0) / (4 * δ ^ 2 * (s - δ) * (s - δ / 2))
    let Cm1 := (ft0 - δ * (s - δ) * gt0) / (4 * δ ^ 2 * (s - δ) * (s - 3 * δ / 2))
    let C0 := -(Cx + Cm1)
    have hLx_ev : ∀ u : L[X], (wilsonDiffOp (δ ^ 2) (f.map φ) (g.map φ) u).eval (s ^ 2) =
        A1 * u.eval t1 + Ax * u.eval (s ^ 2) + A0 * u.eval t0 := fun u ↦ by
      have h := eval_wilsonDiffOp_sq δ hδ (f.map φ) (g.map φ) u hs0 hs1 hsm1
      dsimp only at h
      rw [hf_ev, hg_ev] at h
      exact h
    have hLt1_ev : ∀ u : L[X], (wilsonDiffOp (δ ^ 2) (f.map φ) (g.map φ) u).eval t1 =
        B2 * u.eval t2 + B1 * u.eval t1 + Bx * u.eval (s ^ 2) := fun u ↦ by
      have h := eval_wilsonDiffOp_sq δ hδ (f.map φ) (g.map φ) u hs2
        (by rw [show s + δ + δ / 2 = s + 3 * δ / 2 by ring]; exact hs3)
        (by rw [show s + δ - δ / 2 = s + δ / 2 by ring]; exact hs1)
      have hp1 : (s + δ + δ) ^ 2 = t2 := by dsimp [t2]; ring
      have hm1 : (s + δ - δ) ^ 2 = s ^ 2 := by ring
      have hs3' : s + δ + δ / 2 = s + 3 * δ / 2 := by ring
      have hs1' : s + δ - δ / 2 = s + δ / 2 := by ring
      dsimp only [B2, B1, Bx, ft1, gt1, t1] at h ⊢
      rw [hp1, hm1, hs3', hs1', hf_ev, hg_ev] at h
      exact h
    have hLt0_ev : ∀ u : L[X], (wilsonDiffOp (δ ^ 2) (f.map φ) (g.map φ) u).eval t0 =
        Cx * u.eval (s ^ 2) + C0 * u.eval t0 + Cm1 * u.eval tm1 := fun u ↦ by
      have h := eval_wilsonDiffOp_sq δ hδ (f.map φ) (g.map φ) u hsm2
        (by rw [show s - δ + δ / 2 = s - δ / 2 by ring]; exact hsm1)
        (by rw [show s - δ - δ / 2 = s - 3 * δ / 2 by ring]; exact hsm3)
      have hp1 : (s - δ + δ) ^ 2 = s ^ 2 := by ring
      have hm1 : (s - δ - δ) ^ 2 = tm1 := by dsimp [tm1]; ring
      have hs1' : s - δ + δ / 2 = s - δ / 2 := by ring
      have hs3' : s - δ - δ / 2 = s - 3 * δ / 2 := by ring
      dsimp only [Cx, C0, Cm1, ft0, gt0, t0] at h ⊢
      rw [hp1, hm1, hs1', hs3', hf_ev, hg_ev] at h
      exact h
    let y2 := (y.map φ).eval t2; let y1 := (y.map φ).eval t1; let yx := (y.map φ).eval (s ^ 2)
    let y0 := (y.map φ).eval t0; let ym1 := (y.map φ).eval tm1
    have hmul_ev : ∀ r, (X * y.map φ).eval r = r * (y.map φ).eval r := fun r ↦ by simp
    have hLy_x : (wilsonDiffOp (δ ^ 2) (f.map φ) (g.map φ) (y.map φ)).eval (s ^ 2) =
        A1 * y1 + Ax * yx + A0 * y0 := hLx_ev (y.map φ)
    have hLy_t1 : (wilsonDiffOp (δ ^ 2) (f.map φ) (g.map φ) (y.map φ)).eval t1 =
        B2 * y2 + B1 * y1 + Bx * yx := hLt1_ev (y.map φ)
    have hLy_t0 : (wilsonDiffOp (δ ^ 2) (f.map φ) (g.map φ) (y.map φ)).eval t0 =
        Cx * yx + C0 * y0 + Cm1 * ym1 := hLt0_ev (y.map φ)
    have hLXy_x : (wilsonDiffOp (δ ^ 2) (f.map φ) (g.map φ) (X * y.map φ)).eval (s ^ 2) =
        A1 * (t1 * y1) + Ax * (s ^ 2 * yx) + A0 * (t0 * y0) := by
      rw [hLx_ev, hmul_ev, hmul_ev, hmul_ev]
    have hLXy_t1 : (wilsonDiffOp (δ ^ 2) (f.map φ) (g.map φ) (X * y.map φ)).eval t1 =
        B2 * (t2 * y2) + B1 * (t1 * y1) + Bx * (s ^ 2 * yx) := by
      rw [hLt1_ev, hmul_ev, hmul_ev, hmul_ev]
    have hLXy_t0 : (wilsonDiffOp (δ ^ 2) (f.map φ) (g.map φ) (X * y.map φ)).eval t0 =
        Cx * (s ^ 2 * yx) + C0 * (t0 * y0) + Cm1 * (tm1 * ym1) := by
      rw [hLt0_ev, hmul_ev, hmul_ev, hmul_ev]
    have hL2Xy : (wilsonDiffOp (δ ^ 2) (f.map φ) (g.map φ)
        (wilsonDiffOp (δ ^ 2) (f.map φ) (g.map φ) (X * y.map φ))).eval (s ^ 2) =
        A1 * (B2 * (t2 * y2) + B1 * (t1 * y1) + Bx * (s ^ 2 * yx)) +
          Ax * (A1 * (t1 * y1) + Ax * (s ^ 2 * yx) + A0 * (t0 * y0)) +
          A0 * (Cx * (s ^ 2 * yx) + C0 * (t0 * y0) + Cm1 * (tm1 * ym1)) := by
      rw [hLx_ev, hLXy_t1, hLXy_x, hLXy_t0]
    have hLXLy : (wilsonDiffOp (δ ^ 2) (f.map φ) (g.map φ)
        (X * wilsonDiffOp (δ ^ 2) (f.map φ) (g.map φ) (y.map φ))).eval (s ^ 2) =
        A1 * (t1 * (B2 * y2 + B1 * y1 + Bx * yx)) +
          Ax * (s ^ 2 * (A1 * y1 + Ax * yx + A0 * y0)) +
          A0 * (t0 * (Cx * yx + C0 * y0 + Cm1 * ym1)) := by
      rw [hLx_ev]; simp only [eval_mul, eval_X, hLy_t1, hLy_x, hLy_t0]
    have hL2y : (wilsonDiffOp (δ ^ 2) (f.map φ) (g.map φ)
        (wilsonDiffOp (δ ^ 2) (f.map φ) (g.map φ) (y.map φ))).eval (s ^ 2) =
        A1 * (B2 * y2 + B1 * y1 + Bx * yx) + Ax * (A1 * y1 + Ax * yx + A0 * y0) +
          A0 * (Cx * yx + C0 * y0 + Cm1 * ym1) := by
      rw [hLx_ev, hLy_t1, hLy_x, hLy_t0]
    let c1 := 2 * δ ^ 2; let κ := 2 * a2; let c4 := 2 * a1 - δ ^ 2 * b1
    let c5 := b1 * (b1 - 2 * a2); let c6 := (b1 - 2 * a2) * b0
    have h2_ev : ((2 : K[X]).map (algebraMap K L)).eval (s ^ 2) = (2 : L) := by
      rw [← map_ofNat (C : K →+* K[X]) 2, map_C, eval_C, map_ofNat]
    have h2_map : algebraMap K L 2 = (2 : L) := map_ofNat (algebraMap K L) 2
    simp only [map_sub, map_mul]
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X]
    rw [h2_ev, h2_map, ← hδsq, hL2Xy, hLXLy, hL2y, hLXy_x, hLy_x,
      show φ (f.coeff 2) = a2 from rfl, show φ (f.coeff 1) = a1 from rfl,
      show φ (g.coeff 1) = b1 from rfl, show φ (g.coeff 0) = b0 from rfl,
      show (y.map φ).eval (s ^ 2) = yx from rfl,
      show (2 : L) * δ ^ 2 = c1 from rfl, show 2 * a2 = κ from rfl,
      show 2 * a1 - δ ^ 2 * b1 = c4 from rfl, show b1 * (b1 - 2 * a2) = c5 from rfl,
      show (b1 - 2 * a2) * b0 = c6 from rfl]
    rw [wilsonCubic_lin_comb A1 Ax A0 B2 B1 Bx Cx C0 Cm1 t2 t1 (s ^ 2) t0 tm1
      y2 y1 yx y0 ym1 c1 κ c4 c5 c6]
    have hk2 : t2 - 2 * t1 + s ^ 2 - c1 = 0 := by dsimp [t2, t1, c1]; ring
    have hkm1 : tm1 - 2 * t0 + s ^ 2 - c1 = 0 := by dsimp [tm1, t0, c1]; ring
    have hk1 := wilsonCubic_k1_eq_zero δ s a2 a1 a0 b1 b0 hδ hs0 hsm1 hs1 hs2 hs3
    have hk0 := wilsonCubic_k0_eq_zero δ s a2 a1 a0 b1 b0 hδ hs0 hsm1 hs1 hsm2 hsm3
    have hkx := wilsonCubic_kx_eq_zero δ s a2 a1 a0 b1 b0 hδ hs0 hsm1 hs1 hsm2 hs2
    dsimp only [t1, t0, fx, ft1, ft0, gx, gt1, gt0, A1, A0, Ax, B2, B1, Bx, Cx, C0, Cm1,
      c1, κ, c4, c5, c6] at hk1 hk0 hkx ⊢
    rw [hk2, hkm1, mul_zero, zero_mul, hk1, zero_mul, hkx, zero_mul, hk0, zero_mul, mul_zero,
      zero_mul]
    ring
  · rintro rfl
    simp only [wilsonDiffOp_zero_eq, mul_zero, zero_mul, sub_zero, map_zero]
    set a2 := f.coeff 2; set a1 := f.coeff 1; set b1 := g.coeff 1; set b0 := g.coeff 0
    have hf' : f.derivative = C (2 * a2) * X + C a1 := by
      conv_lhs => rw [quad_as_sum hf]
      simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_X_pow, derivative_X, mul_one, Nat.cast_ofNat, map_mul, map_ofNat]
      ring
    have hf'' : f.derivative.derivative = C (2 * a2) := by
      rw [hf', derivative_add, derivative_C_mul, derivative_X, derivative_C, mul_one, add_zero]
    have hg' : g.derivative = C b1 := by
      conv_lhs => rw [lin_as_sum hg]; simp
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
      simp only [derivative_add, derivative_mul, hg', derivative_C, zero_mul, zero_add]; ring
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
          g * y.derivative).derivative.derivative = _ from hD2L y, hDL y]; ring
    have hD3_X : (X * y).derivative.derivative.derivative =
        3 * y.derivative.derivative + X * y.derivative.derivative.derivative := by
      rw [hD2_X, derivative_add, derivative_mul, derivative_ofNat, zero_mul, zero_add, hmul_X]; ring
    have hD4_X : (X * y).derivative.derivative.derivative.derivative =
        4 * y.derivative.derivative.derivative +
          X * y.derivative.derivative.derivative.derivative := by
      rw [hD3_X, derivative_add, derivative_mul, derivative_ofNat, zero_mul, zero_add, hmul_X]; ring
    rw [hD2L (X * y), hDL (X * y), hD4_X, hD3_X, hD2_X, hD1_X, hD2XL, hDXL, hD2L y, hDL y]
    rw [hf'', hf', hg', quad_as_sum hf, lin_as_sum hg]
    simp only [map_sub, map_mul, map_ofNat]
    ring

/-- Factored cubic relation on any eigenpolynomial `wilsonDiffOp c f g y = C (λ_n) * y`
for `n ≥ 1`. -/
theorem wilsonDiffOp_cubic_eigenpoly [CharZero K] (c : K) {f g : K[X]} (hf : f.natDegree ≤ 2)
    (hg : g.natDegree ≤ 1) {n : ℕ} (hn : 1 ≤ n) {y : K[X]}
    (hy : wilsonDiffOp c f g y = C (wilsonEigenval (f.coeff 2) (g.coeff 1) n) * y) :
    let a2 := f.coeff 2; let a1 := f.coeff 1; let b1 := g.coeff 1; let b0 := g.coeff 0
    let c1 := 2 * c
    let c4 := 2 * a1 - c * b1
    let c6 := (b1 - 2 * a2) * b0
    let lam := wilsonEigenval a2 b1
    let Lp := fun (k : ℕ) (p : K[X]) ↦ wilsonDiffOp c f g p - C (lam k) * p
    Lp (n + 1) (Lp (n - 1) (X * y)) = C (c1 * (lam n) ^ 2 + c4 * lam n + c6) * y := by
  dsimp only
  set a2 := f.coeff 2; set a1 := f.coeff 1; set b1 := g.coeff 1; set b0 := g.coeff 0
  set L := wilsonDiffOp c f g
  set lam := wilsonEigenval a2 b1
  set c1 := 2 * c
  set κ := 2 * a2
  set c4 := 2 * a1 - c * b1
  set c5 := b1 * (b1 - 2 * a2)
  set c6 := (b1 - 2 * a2) * b0
  have hsum : lam (n + 1) + lam (n - 1) = 2 * lam n + κ := by
    simp only [lam, wilsonEigenval_def, κ, Nat.cast_add, Nat.cast_sub hn, Nat.cast_one]; ring
  have hprod : lam (n + 1) * lam (n - 1) = (lam n) ^ 2 - κ * lam n - c5 := by
    simp only [lam, wilsonEigenval_def, κ, c5, Nat.cast_add, Nat.cast_sub hn, Nat.cast_one]; ring
  have hcub := wilsonDiffOp_cubic_zero c hf hg y
  dsimp only at hcub
  have hLy : L y = C (lam n) * y := hy
  have hL2y : L (L y) = C ((lam n) ^ 2) * y := by
    rw [hLy, wilsonDiffOp_C_mul, hLy, ← mul_assoc, ← map_mul, ← sq]
  have hXLy : L (X * L y) = C (lam n) * L (X * y) := by
    rw [hLy, show X * (C (lam n) * y) = C (lam n) * (X * y) by ring, wilsonDiffOp_C_mul]
  rw [hL2y, hXLy, hLy] at hcub
  have hgoal : (L (L (X * y) - C (lam (n - 1)) * (X * y)) -
      C (lam (n + 1)) * (L (X * y) - C (lam (n - 1)) * (X * y))) -
      C (c1 * lam n ^ 2 + c4 * lam n + c6) * y =
      (L (L (X * y)) - C 2 * (C (lam n) * L (X * y)) + (X - C c1) * (C (lam n ^ 2) * y) -
        C κ * (L (X * y) + X * (C (lam n) * y)) - C c4 * (C (lam n) * y) - C c5 * (X * y) -
        C c6 * y) +
      C (2 * lam n + κ - (lam (n + 1) + lam (n - 1))) * L (X * y) +
      C (lam (n + 1) * lam (n - 1) - lam n ^ 2 + κ * lam n + c5) * (X * y) := by
    rw [map_sub, wilsonDiffOp_C_mul]
    have hA : C (c1 * lam n ^ 2 + c4 * lam n + c6) =
        C c1 * C (lam n ^ 2) + C c4 * C (lam n) + C c6 := by simp
    have hB : C (2 * lam n + κ - (lam (n + 1) + lam (n - 1))) =
        C 2 * C (lam n) + C κ - (C (lam (n + 1)) + C (lam (n - 1))) := by simp
    have hC' : C (lam (n + 1) * lam (n - 1) - lam n ^ 2 + κ * lam n + c5) =
        C (lam (n + 1)) * C (lam (n - 1)) - C (lam n ^ 2) + C κ * C (lam n) + C c5 := by simp
    rw [hA, hB, hC']
    ring
  exact sub_eq_zero.mp (by
    rw [hgoal, hcub, hsum, hprod,
      show 2 * lam n + κ - (2 * lam n + κ) = 0 by ring,
      show lam n ^ 2 - κ * lam n - c5 - lam n ^ 2 + κ * lam n + c5 = 0 by ring]
    simp only [map_zero, zero_mul, add_zero])

end WilsonShiftAndCubic

end Papers.arxiv_2202_02637
