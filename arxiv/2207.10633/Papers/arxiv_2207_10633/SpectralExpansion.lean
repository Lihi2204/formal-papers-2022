module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Higuchi, Mohamed Sabri, Etsuo
   Segawa, "Toward fixed point and pulsation quantum search on graphs driven by quantum walks
   with in- and out-flows: a trial to the complete graph", arXiv:2207.10633 (v1),
   https://arxiv.org/abs/2207.10633. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_10633.SpectralRoots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lagrange Spectral Projections and Error Decomposition of $\bs{\alpha}_\infty - \bs{\alpha}_t$

Formalizes Step 3 (`main01.tex:345-363`) of Higuchi–Sabri–Segawa (`arXiv:2207.10633v1`) on
exact Lagrange spectral projections of $T(\epsilon)$ for all $0 < \epsilon^2 \le 1/2$ ($N \ge 4$):

- `projZero ε`, `projPlus ε`, `projMinus ε`: exact Lagrange eigenprojections satisfying
  `proj_sum_eq_one`, `TMatC_mul_proj`, `projPlus_mul_TMatC_pow`, and the spectral power formula
  `TMatC_pow_eq` ($T(\epsilon)^t = \lambda_{-1}^t P_{-1} + \lambda_{1,+}^t P_{1,+} +
  \lambda_{1,-}^t P_{1,-}$).
- `projPlus_entry_norm_le`: uniform entrywise bound `‖projPlus ε i j‖ ≤ 200` across all
  `0 < ε ≤ 1/√2` via the singular cancellation `(T₀ + I)(T₀ - I) = 0`.
- `alphaInf_sub_alphaVec_spectral`: exact real spectral error formula
  $(\bs{\alpha}_\infty - \bs{\alpha}_t)_i = \lambda_{-1}^t \mathrm{Re}((P_{-1}
  \bs{\alpha}_\infty)_i) + 2 \mathrm{Re}(\lambda_{1,+}^t (P_{1,+}\bs{\alpha}_\infty)_i)$.
-/

namespace Papers.arxiv_2207_10633

public section

open scoped Matrix

@[elab_as_elim]
private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### 1. Exact Lagrange Eigenprojections and Power Formula -/

/-- Lagrange spectral projection $P_{-1}(\epsilon)$ onto the `eigZero ε` eigenspace. -/
noncomputable def projZero (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (((eigZero ε : ℂ) - eigPlus ε) * ((eigZero ε : ℂ) - eigMinus ε))⁻¹ •
    ((TMatC ε - eigPlus ε • 1) * (TMatC ε - eigMinus ε • 1))

/-- Lagrange spectral projection $P_{1,+}(\epsilon)$ onto the `eigPlus ε` eigenspace. -/
noncomputable def projPlus (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((eigPlus ε - (eigZero ε : ℂ)) * (eigPlus ε - eigMinus ε))⁻¹ •
    ((TMatC ε - (eigZero ε : ℂ) • 1) * (TMatC ε - eigMinus ε • 1))

/-- Lagrange spectral projection $P_{1,-}(\epsilon)$ onto the `eigMinus ε` eigenspace. -/
noncomputable def projMinus (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((eigMinus ε - (eigZero ε : ℂ)) * (eigMinus ε - eigPlus ε))⁻¹ •
    ((TMatC ε - (eigZero ε : ℂ) • 1) * (TMatC ε - eigPlus ε • 1))

private lemma eig_diffs_ne_zero {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    (eigZero ε : ℂ) - eigPlus ε ≠ 0 ∧
      (eigZero ε : ℂ) - eigMinus ε ≠ 0 ∧
      eigPlus ε - (eigZero ε : ℂ) ≠ 0 ∧
      eigMinus ε - (eigZero ε : ℂ) ≠ 0 ∧
      eigPlus ε - eigMinus ε ≠ 0 ∧
      eigMinus ε - eigPlus ε ≠ 0 := by
  have him : 0 < Real.sqrt (eigDisc ε) :=
    Real.sqrt_pos.mpr (by linarith [(eigDisc_bounds hε0 hε1).1])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg Complex.im (sub_eq_zero.mp h)
    simp only [Complex.ofReal_im, eigPlus_im] at this
    linarith
  · intro h
    have := congrArg Complex.im (sub_eq_zero.mp h)
    simp only [Complex.ofReal_im, eigMinus_eq_star, Complex.star_def, Complex.conj_im,
      eigPlus_im] at this
    linarith
  · intro h
    have := congrArg Complex.im (sub_eq_zero.mp h)
    simp only [eigPlus_im, Complex.ofReal_im] at this
    linarith
  · intro h
    have := congrArg Complex.im (sub_eq_zero.mp h)
    simp only [eigMinus_eq_star, Complex.star_def, Complex.conj_im, eigPlus_im,
      Complex.ofReal_im] at this
    linarith
  · intro h
    have := congrArg Complex.im (sub_eq_zero.mp h)
    simp only [eigMinus_eq_star, Complex.star_def, Complex.conj_im, eigPlus_im] at this
    linarith
  · intro h
    have := congrArg Complex.im (sub_eq_zero.mp h)
    simp only [eigMinus_eq_star, Complex.star_def, Complex.conj_im, eigPlus_im] at this
    linarith

/-- Lower bounds on the Lagrange denominators for `0 < ε` and `ε ^ 2 ≤ 1/2`. -/
theorem lagrange_denom_bounds {ε : ℝ} (hεpos : 0 < ε) (hε1 : ε ^ 2 ≤ 1 / 2) :
    1 ≤ ‖((eigZero ε : ℂ) - eigPlus ε) * ((eigZero ε : ℂ) - eigMinus ε)‖ ∧
      ε / 2 ≤ ‖(eigPlus ε - (eigZero ε : ℂ)) * (eigPlus ε - eigMinus ε)‖ := by
  have hε0 : 0 < ε ^ 2 := sq_pos_of_pos hεpos
  have hz := eigZero_bounds hε0 hε1
  have hs := eigSum_bounds hε0 hε1
  have hd := eigDisc_bounds hε0 hε1
  have hre_diff : 9 / 8 ≤ eigSum ε / 2 - eigZero ε := by linarith
  have hnorm_p0 : 9 / 8 ≤ ‖eigPlus ε - (eigZero ε : ℂ)‖ := by
    have hre : (eigPlus ε - (eigZero ε : ℂ)).re = eigSum ε / 2 - eigZero ε := by
      simp [eigPlus_re]
    have hle := Complex.abs_re_le_norm (eigPlus ε - (eigZero ε : ℂ))
    rw [hre, abs_of_nonneg (by linarith)] at hle
    linarith
  have hnorm_0p : 9 / 8 ≤ ‖(eigZero ε : ℂ) - eigPlus ε‖ := by
    simpa [norm_sub_rev] using hnorm_p0
  have hnorm_0m : 9 / 8 ≤ ‖(eigZero ε : ℂ) - eigMinus ε‖ := by
    have hst : star ((eigZero ε : ℂ) - eigPlus ε) = (eigZero ε : ℂ) - eigMinus ε := by
      simp [eigMinus_eq_star]
    rw [← hst, norm_star]
    exact hnorm_0p
  have him_diff : ε / Real.sqrt 2 ≤ 2 * Real.sqrt (eigDisc ε) := by
    have h1 : (ε / Real.sqrt 2) ^ 2 ≤ (2 * Real.sqrt (eigDisc ε)) ^ 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqd : Real.sqrt (eigDisc ε) ^ 2 = eigDisc ε := Real.sq_sqrt (by linarith)
      have hlhs : (ε / Real.sqrt 2) ^ 2 = ε ^ 2 / 2 := by rw [div_pow, hsq2]
      have hrhs : (2 * Real.sqrt (eigDisc ε)) ^ 2 = 4 * eigDisc ε := by
        rw [mul_pow, hsqd]
        ring
      linarith
    have hprod : 0 ≤ (2 * Real.sqrt (eigDisc ε) - ε / Real.sqrt 2) *
        (2 * Real.sqrt (eigDisc ε) + ε / Real.sqrt 2) := by
      linarith [show (2 * Real.sqrt (eigDisc ε) - ε / Real.sqrt 2) *
          (2 * Real.sqrt (eigDisc ε) + ε / Real.sqrt 2) =
          (2 * Real.sqrt (eigDisc ε)) ^ 2 - (ε / Real.sqrt 2) ^ 2 by ring]
    have hsum_pos : 0 < 2 * Real.sqrt (eigDisc ε) + ε / Real.sqrt 2 := by positivity
    nlinarith
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hpm_lb : ε / 2 ≤ ‖eigPlus ε - eigMinus ε‖ := by
    have him : (eigPlus ε - eigMinus ε).im = 2 * Real.sqrt (eigDisc ε) := by
      simp only [Complex.sub_im, eigMinus_eq_star, Complex.star_def, Complex.conj_im,
        eigPlus_im]
      ring
    have hle := Complex.abs_im_le_norm (eigPlus ε - eigMinus ε)
    rw [him, abs_of_nonneg (by positivity)] at hle
    have hhalf : ε / 2 ≤ ε / Real.sqrt 2 :=
      div_le_div_of_nonneg_left hεpos.le (Real.sqrt_pos.mpr (by norm_num)) hsqrt2_le
    linarith
  constructor
  · rw [norm_mul]
    exact le_trans (by norm_num) (mul_le_mul hnorm_0p hnorm_0m (by norm_num) (norm_nonneg _))
  · rw [norm_mul]
    have hp : (9 / 8 : ℝ) * (ε / 2) ≤
        ‖eigPlus ε - (eigZero ε : ℂ)‖ * ‖eigPlus ε - eigMinus ε‖ :=
      mul_le_mul hnorm_p0 hpm_lb (by positivity) (norm_nonneg _)
    linarith

/-- Partition of unity `projZero ε + projPlus ε + projMinus ε = 1`. -/
theorem proj_sum_eq_one {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    projZero ε + projPlus ε + projMinus ε = 1 := by
  obtain ⟨h0p, h0m, hp0, hm0, hpm, hmp⟩ := eig_diffs_ne_zero hε0 hε1
  set a : ℂ := (eigZero ε : ℂ)
  set b : ℂ := eigPlus ε
  set c : ℂ := eigMinus ε
  have hscalar : ∀ x : ℂ,
      ((a - b) * (a - c))⁻¹ * ((x - b) * (x - c)) +
        ((b - a) * (b - c))⁻¹ * ((x - a) * (x - c)) +
        ((c - a) * (c - b))⁻¹ * ((x - a) * (x - b)) = 1 := by
    intro x
    have hd1 : (a - b) * (a - c) ≠ 0 := mul_ne_zero h0p h0m
    have hd2 : (b - a) * (b - c) ≠ 0 := mul_ne_zero hp0 hpm
    have hd3 : (c - a) * (c - b) ≠ 0 := mul_ne_zero hm0 hmp
    field_simp [hd1, hd2, hd3]
    ring
  have hc0 := hscalar 0
  have hc1 := hscalar 1
  have hc2 := hscalar 2
  set d0 : ℂ := ((a - b) * (a - c))⁻¹
  set d1 : ℂ := ((b - a) * (b - c))⁻¹
  set d2 : ℂ := ((c - a) * (c - b))⁻¹
  have hcoeff2 : d0 + d1 + d2 = 0 := by linear_combination (hc2 - 2 * hc1 + hc0) / 2
  have hcoeff1 : -(d0 * (b + c) + d1 * (a + c) + d2 * (a + b)) = 0 := by
    linear_combination (4 * hc1 - hc2 - 3 * hc0) / 2
  have hcoeff0 : d0 * (b * c) + d1 * (a * c) + d2 * (a * b) = 1 := by
    simpa [d0, d1, d2] using hc0
  have hexp : projZero ε + projPlus ε + projMinus ε =
      (d0 + d1 + d2) • TMatC ε ^ 2 +
        (-(d0 * (b + c) + d1 * (a + c) + d2 * (a + b))) • TMatC ε +
        (d0 * (b * c) + d1 * (a * c) + d2 * (a * b)) • 1 := by
    ext i j
    simp only [projZero, projPlus, projMinus, a, b, c, d0, d1, d2, sq, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        ↓reduceIte] <;>
      ring
  rw [hexp, hcoeff2, hcoeff1, hcoeff0, zero_smul, zero_smul, one_smul, zero_add, zero_add]

private lemma mat_sub_scalar_comm (M : Matrix (Fin 3) (Fin 3) ℂ) (x y : ℂ) :
    (M - x • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * (M - y • 1) = (M - y • 1) * (M - x • 1) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      ↓reduceIte] <;>
    ring

/-- Eigenvalue equations `TMatC ε * P_k = λ_k • P_k`. -/
theorem TMatC_mul_proj {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    TMatC ε * projZero ε = (eigZero ε : ℂ) • projZero ε ∧
      TMatC ε * projPlus ε = eigPlus ε • projPlus ε ∧
      TMatC ε * projMinus ε = eigMinus ε • projMinus ε := by
  have hfac := TMatC_factor hε0 hε1
  set A := TMatC ε - (eigZero ε : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  set B := TMatC ε - eigPlus ε • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  set C := TMatC ε - eigMinus ε • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  have hAB : A * B = B * A := mat_sub_scalar_comm (TMatC ε) _ _
  have hAC : A * C = C * A := mat_sub_scalar_comm (TMatC ε) _ _
  have hBC : B * C = C * B := mat_sub_scalar_comm (TMatC ε) _ _
  have hBAC : B * (A * C) = 0 := by rw [← mul_assoc, ← hAB, hfac]
  have hCAB : C * (A * B) = 0 := by
    calc
      C * (A * B) = C * A * B := (mul_assoc C A B).symm
      _ = A * C * B := by rw [← hAC]
      _ = A * (C * B) := mul_assoc A C B
      _ = A * (B * C) := by rw [hBC]
      _ = A * B * C := (mul_assoc A B C).symm
      _ = 0 := hfac
  refine ⟨?_, ?_, ?_⟩
  · have hsub : A * projZero ε = 0 := by
      rw [projZero, Matrix.mul_smul, ← mul_assoc]
      exact smul_eq_zero_of_right _ hfac
    have hexp : A * projZero ε = TMatC ε * projZero ε - (eigZero ε : ℂ) • projZero ε := by
      simp only [A, sub_mul, Matrix.smul_mul, one_mul]
    exact sub_eq_zero.mp (hexp ▸ hsub)
  · have hsub : B * projPlus ε = 0 := by
      rw [projPlus, Matrix.mul_smul]
      exact smul_eq_zero_of_right _ hBAC
    have hexp : B * projPlus ε = TMatC ε * projPlus ε - eigPlus ε • projPlus ε := by
      simp only [B, sub_mul, Matrix.smul_mul, one_mul]
    exact sub_eq_zero.mp (hexp ▸ hsub)
  · have hsub : C * projMinus ε = 0 := by
      rw [projMinus, Matrix.mul_smul]
      exact smul_eq_zero_of_right _ hCAB
    have hexp : C * projMinus ε = TMatC ε * projMinus ε - eigMinus ε • projMinus ε := by
      simp only [C, sub_mul, Matrix.smul_mul, one_mul]
    exact sub_eq_zero.mp (hexp ▸ hsub)

/-- Left eigenvalue equation `projPlus ε * TMatC ε = eigPlus ε • projPlus ε`. -/
theorem projPlus_mul_TMatC {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    projPlus ε * TMatC ε = eigPlus ε • projPlus ε := by
  have hcomm1 : (TMatC ε - eigMinus ε • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * TMatC ε =
      TMatC ε * (TMatC ε - eigMinus ε • 1) := by
    simpa using mat_sub_scalar_comm (TMatC ε) (eigMinus ε) 0
  have hcomm2 : (TMatC ε - (eigZero ε : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * TMatC ε =
      TMatC ε * (TMatC ε - (eigZero ε : ℂ) • 1) := by
    simpa using mat_sub_scalar_comm (TMatC ε) (eigZero ε : ℂ) 0
  have hcomm : (TMatC ε - (eigZero ε : ℂ) • 1) * (TMatC ε - eigMinus ε • 1) * TMatC ε =
      TMatC ε * ((TMatC ε - (eigZero ε : ℂ) • 1) * (TMatC ε - eigMinus ε • 1)) := by
    rw [mul_assoc, hcomm1, ← mul_assoc, hcomm2, mul_assoc]
  calc
    projPlus ε * TMatC ε
      = ((eigPlus ε - (eigZero ε : ℂ)) * (eigPlus ε - eigMinus ε))⁻¹ •
          (((TMatC ε - (eigZero ε : ℂ) • 1) * (TMatC ε - eigMinus ε • 1)) * TMatC ε) := by
        rw [projPlus, Matrix.smul_mul]
    _ = TMatC ε * projPlus ε := by
        rw [hcomm, projPlus, Matrix.mul_smul]
    _ = eigPlus ε • projPlus ε := (TMatC_mul_proj hε0 hε1).2.1

/-- Left power identity `projPlus ε * TMatC ε ^ t = (eigPlus ε ^ t) • projPlus ε`. -/
theorem projPlus_mul_TMatC_pow {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) (t : ℕ) :
    projPlus ε * (TMatC ε ^ t) = (eigPlus ε ^ t) • projPlus ε := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← mul_assoc, ih, Matrix.smul_mul, projPlus_mul_TMatC hε0 hε1,
      smul_smul, pow_succ]

/-- Spectral power decomposition
$T(\epsilon)^t = \lambda_{-1}(\epsilon)^t P_{-1}(\epsilon) +
\lambda_{1,+}(\epsilon)^t P_{1,+}(\epsilon) + \lambda_{1,-}(\epsilon)^t P_{1,-}(\epsilon)$ for
$0 < \epsilon^2 \le 1/2$. -/
theorem TMatC_pow_eq {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) (t : ℕ) :
    TMatC ε ^ t =
      ((eigZero ε : ℂ) ^ t) • projZero ε +
        (eigPlus ε ^ t) • projPlus ε +
        (eigMinus ε ^ t) • projMinus ε := by
  obtain ⟨h0, hp, hm⟩ := TMatC_mul_proj hε0 hε1
  induction t with
  | zero =>
    simpa using (proj_sum_eq_one hε0 hε1).symm
  | succ t ih =>
    rw [pow_succ', ih, mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      h0, hp, hm, smul_smul, smul_smul, smul_smul, ← pow_succ, ← pow_succ, ← pow_succ]

/-- Entrywise conjugation symmetry `(projMinus ε) i j = star ((projPlus ε) i j)`. -/
theorem projMinus_apply_eq_star (ε : ℝ) (i j : Fin 3) :
    projMinus ε i j = star (projPlus ε i j) := by
  have hT : ∀ r s, star (TMatC ε r s) = TMatC ε r s := fun r s ↦ by
    rw [TMatC_apply]
    exact Complex.conj_ofReal _
  have hz : star (eigZero ε : ℂ) = (eigZero ε : ℂ) := Complex.conj_ofReal _
  have hpm : star (eigPlus ε) = eigMinus ε := (eigMinus_eq_star ε).symm
  have hmp : star (eigMinus ε) = eigPlus ε := by rw [eigMinus_eq_star, star_star]
  simp only [projMinus, projPlus, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply, star_mul', star_inv₀, star_add,
    star_sub, hz, hpm, hmp, hT]
  have h1 : ∀ k : Fin 3, star ((1 : Matrix (Fin 3) (Fin 3) ℂ) k j) =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) k j := fun k ↦ by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have h2 : ∀ k : Fin 3, star ((1 : Matrix (Fin 3) (Fin 3) ℂ) i k) =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) i k := fun k ↦ by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  simp only [Matrix.one_apply] at h1 h2
  simp only [h1, h2]

/-! ### 2. Complexified State Vectors, Conjugation, and Real Error Decomposition -/

/-- Complexification of a real 3-vector `v : Fin 3 → ℝ`. -/
def vecC (v : Fin 3 → ℝ) : Fin 3 → ℂ :=
  fun i ↦ (v i : ℂ)

@[simp]
theorem vecC_apply (v : Fin 3 → ℝ) (i : Fin 3) : vecC v i = (v i : ℂ) := by rfl

theorem star_projMinus_mulVec_vecC (ε : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    (projMinus ε *ᵥ vecC v) i = star ((projPlus ε *ᵥ vecC v) i) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, projMinus_apply_eq_star,
    vecC_apply, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]

/-- Exact complex spectral formula for `vecC (alphaInf N - alphaVec N t)`. -/
theorem vecC_alphaInf_sub_alphaVec {N : ℕ} (hN : 2 ≤ N) (t : ℕ) :
    vecC (alphaInf N - alphaVec N t) = (TMatC (eps N) ^ t) *ᵥ vecC (alphaInf N) := by
  have hstep : ∀ v : Fin 3 → ℝ, vecC (TMat (eps N) *ᵥ v) = TMatC (eps N) *ᵥ vecC v := by
    intro v
    ext j
    simp [vecC_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, TMatC_apply]
  have hmap_pow : ∀ k : ℕ,
      vecC ((TMat (eps N) ^ k) *ᵥ alphaInf N) = (TMatC (eps N) ^ k) *ᵥ vecC (alphaInf N) := by
    intro k
    induction k with
    | zero =>
      ext j
      rw [pow_zero, Matrix.one_mulVec, pow_zero, Matrix.one_mulVec]
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, hstep, ih, pow_succ', ← Matrix.mulVec_mulVec]
  rw [alphaInf_sub_alphaVec hN t, hmap_pow t]

/-- Exact spectral formula for $\bs{\alpha}_\infty - \bs{\alpha}_t$:
for every $N \ge 4$, $t \in \mathbb{N}$, and coordinate $i \in \{0, 1, 2\}$,
$(\bs{\alpha}_\infty - \bs{\alpha}_t)_i = \lambda_{-1}^t \mathrm{Re}((P_{-1}
\bs{\alpha}_\infty)_i) + 2 \mathrm{Re}(\lambda_{1,+}^t (P_{1,+}\bs{\alpha}_\infty)_i)$. -/
theorem alphaInf_sub_alphaVec_spectral {N : ℕ} (hN : 4 ≤ N) (t : ℕ) (i : Fin 3) :
    (alphaInf N - alphaVec N t) i =
      (eigZero (eps N)) ^ t * ((projZero (eps N) *ᵥ vecC (alphaInf N)) i).re +
        2 * ((eigPlus (eps N) ^ t) * (projPlus (eps N) *ᵥ vecC (alphaInf N)) i).re := by
  have hε0 : 0 < (eps N) ^ 2 := by rw [eps_sq (by omega)]; positivity
  have hε1 : (eps N) ^ 2 ≤ 1 / 2 := by
    rw [eps_sq (by omega), div_le_iff₀ (by positivity)]
    have : (4 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hdiff := congrFun (vecC_alphaInf_sub_alphaVec (by omega : 2 ≤ N) t) i
  rw [vecC_apply, TMatC_pow_eq hε0 hε1 t] at hdiff
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hdiff
  have hconj : eigMinus (eps N) ^ t * (projMinus (eps N) *ᵥ vecC (alphaInf N)) i =
      star (eigPlus (eps N) ^ t * (projPlus (eps N) *ᵥ vecC (alphaInf N)) i) := by
    rw [eigMinus_eq_star, ← star_pow, star_projMinus_mulVec_vecC, star_mul', mul_comm]
  rw [hconj] at hdiff
  have hre := congrArg Complex.re hdiff
  simp only [Complex.ofReal_re, Complex.add_re, Complex.star_def, Complex.conj_re,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hre
  linarith

/-! ### 3. Uniform Projection Bounds -/

/-- Entrywise bound `‖(TMatC ε - TZero.map ofReal) i j‖ ≤ 2 * ε` for `0 ≤ ε ≤ 1`. -/
theorem TMatC_sub_TZero_bound {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (i j : Fin 3) :
    ‖(TMatC ε - TZero.map Complex.ofReal) i j‖ ≤ 2 * ε := by
  have hw_le : Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2)) ≤ 2 * ε := by
    have hle : 2 * ε ^ 2 * (1 - ε ^ 2) ≤ (2 * ε) ^ 2 := by nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩
  have he2 : ε ^ 2 ≤ 2 * ε := by nlinarith
  have he22 : 2 * ε ^ 2 ≤ 2 * ε := by nlinarith
  have hnn : 0 ≤ 2 * ε := by positivity
  simp only [Matrix.sub_apply, TMatC_apply, Matrix.map_apply, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  induction i using fin3_cases <;> induction j using fin3_cases
  · have h : TMat ε 0 0 - TZero 0 0 = 0 := by simp [TMat_00, TZero_def]
    rw [h, abs_zero]; exact hnn
  · have h : TMat ε 0 1 - TZero 0 1 = ε ^ 2 := by simp [TMat_01, TZero_def]
    rw [h, abs_of_nonneg (sq_nonneg ε)]; exact he2
  · have h : TMat ε 0 2 - TZero 0 2 = Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2)) := by
      simp [TMat_02, TZero_def]
    rw [h, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hw_le
  · have h : TMat ε 1 0 - TZero 1 0 = ε ^ 2 := by simp [TMat_10, TZero_def]
    rw [h, abs_of_nonneg (sq_nonneg ε)]; exact he2
  · have h : TMat ε 1 1 - TZero 1 1 = 0 := by simp [TMat_11, TZero_def]
    rw [h, abs_zero]; exact hnn
  · have h : TMat ε 1 2 - TZero 1 2 = 0 := by simp [TMat_12, TZero_def]
    rw [h, abs_zero]; exact hnn
  · have h : TMat ε 2 0 - TZero 2 0 = 0 := by simp [TMat_20, TZero_def]
    rw [h, abs_zero]; exact hnn
  · have h : TMat ε 2 1 - TZero 2 1 = Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2)) := by
      simp [TMat_21, TZero_def]
    rw [h, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hw_le
  · have h : TMat ε 2 2 - TZero 2 2 = -(2 * ε ^ 2) := by
      simp [TMat_22, TZero_def]
    rw [h, abs_neg, abs_of_nonneg (by positivity)]; exact he22

private lemma TZero_annihilates : (TZero + 1) * (TZero - 1) = 0 := by
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [TZero_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- Uniform entrywise bound `‖projPlus ε i j‖ ≤ 200` across all `0 < ε` and `ε ^ 2 ≤ 1/2`. -/
theorem projPlus_entry_norm_le {ε : ℝ} (hεpos : 0 < ε) (hε1 : ε ^ 2 ≤ 1 / 2) (i j : Fin 3) :
    ‖projPlus ε i j‖ ≤ 200 := by
  have hε0 : 0 < ε ^ 2 := sq_pos_of_pos hεpos
  have hε_le1 : ε ≤ 1 := by nlinarith
  set T₀ : Matrix (Fin 3) (Fin 3) ℂ := TZero.map Complex.ofReal
  set Δ : Matrix (Fin 3) (Fin 3) ℂ := TMatC ε - T₀
  have hΔ : ∀ r s, ‖Δ r s‖ ≤ 2 * ε := TMatC_sub_TZero_bound hεpos.le hε_le1
  have hT₀_norm : ∀ r s, ‖T₀ r s‖ ≤ 1 := by
    intro r s
    induction r using fin3_cases <;> induction s using fin3_cases <;>
      simp [T₀, TZero_def]
  have hT₀_ann : (T₀ + 1) * (T₀ - 1) = 0 := by
    have hmap : (((TZero + 1) * (TZero - 1)).map Complex.ofReal) = 0 := by
      rw [TZero_annihilates]; ext r s; simp
    ext r s
    have hrs := congrFun (congrFun hmap r) s
    simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply,
      Matrix.sub_apply, Matrix.one_apply, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_sub, Matrix.zero_apply] at hrs ⊢
    simpa [T₀, apply_ite Complex.ofReal] using hrs
  set δ0 : ℂ := -1 - (eigZero ε : ℂ)
  set δm : ℂ := 1 - eigMinus ε
  have h6_le2 : ε ^ 6 ≤ ε ^ 2 := by
    have : ε ^ 6 = ε ^ 2 * (ε ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (ε ^ 2)]
  have hδ0_le : ‖δ0‖ ≤ ε := by
    obtain ⟨hlo, hhi⟩ := (eigZero_spec hε0 hε1).2
    have habs : |-1 - eigZero ε| ≤ ε := by
      rw [abs_le]
      have h1 : ε ^ 2 / 2 ≤ ε := by nlinarith
      have h6 : 0 ≤ ε ^ 6 / 4 := by positivity
      constructor <;> linarith
    simpa [δ0, ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] using habs
  have hδm_le : ‖δm‖ ≤ 3 * ε := by
    have hre : |1 - (eigMinus ε).re| ≤ 2 * ε := by
      obtain ⟨hs1, hs2, _, _⟩ := eigSum_bounds hε0 hε1
      have h1 : 0 ≤ 1 - eigSum ε / 2 := by linarith
      have h2 : 1 - eigSum ε / 2 ≤ 2 * ε := by nlinarith
      have hm_re : (eigMinus ε).re = eigSum ε / 2 := by simp [eigMinus_eq_star, eigPlus_re]
      rw [hm_re, abs_of_nonneg h1]; exact h2
    have him : |(eigMinus ε).im| ≤ ε := by
      have hm_im : (eigMinus ε).im = -Real.sqrt (eigDisc ε) := by
        simp [eigMinus_eq_star, eigPlus_im]
      rw [hm_im, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (sqrt_eigDisc_bounds hεpos hε1).2
    have htri := Complex.norm_le_abs_re_add_abs_im ((1 : ℂ) - eigMinus ε)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
      abs_neg] at htri
    change ‖δm‖ ≤ 3 * ε
    linarith
  set A1 : Matrix (Fin 3) (Fin 3) ℂ := T₀ + 1
  set A2 : Matrix (Fin 3) (Fin 3) ℂ := T₀ - 1
  set B1 : Matrix (Fin 3) (Fin 3) ℂ := Δ + δ0 • 1
  set B2 : Matrix (Fin 3) (Fin 3) ℂ := Δ + δm • 1
  have hsplit1 : TMatC ε - (eigZero ε : ℂ) • 1 = A1 + B1 := by
    simp only [A1, B1, Δ, δ0, sub_smul, neg_smul, one_smul]; abel
  have hsplit2 : TMatC ε - eigMinus ε • 1 = A2 + B2 := by
    simp only [A2, B2, Δ, δm, sub_smul, one_smul]; abel
  have hA1 : ∀ r s, ‖A1 r s‖ ≤ 2 := fun r s ↦ by
    dsimp only [A1]
    rw [Matrix.add_apply]
    have h1 : ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) r s‖ ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    linarith [norm_add_le (T₀ r s) ((1 : Matrix (Fin 3) (Fin 3) ℂ) r s), hT₀_norm r s]
  have hA2 : ∀ r s, ‖A2 r s‖ ≤ 2 := fun r s ↦ by
    dsimp only [A2]
    rw [Matrix.sub_apply]
    have h1 : ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) r s‖ ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    linarith [norm_sub_le (T₀ r s) ((1 : Matrix (Fin 3) (Fin 3) ℂ) r s), hT₀_norm r s]
  have hB1 : ∀ r s, ‖B1 r s‖ ≤ 3 * ε := fun r s ↦ by
    dsimp only [B1]
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : ‖δ0 * (1 : Matrix (Fin 3) (Fin 3) ℂ) r s‖ ≤ ε := by
      rw [Matrix.one_apply]; split_ifs
      · simpa using hδ0_le
      · simp [hεpos.le]
    linarith [norm_add_le (Δ r s) (δ0 * (1 : Matrix (Fin 3) (Fin 3) ℂ) r s), hΔ r s]
  have hB2 : ∀ r s, ‖B2 r s‖ ≤ 5 * ε := fun r s ↦ by
    dsimp only [B2]
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : ‖δm * (1 : Matrix (Fin 3) (Fin 3) ℂ) r s‖ ≤ 3 * ε := by
      rw [Matrix.one_apply]; split_ifs
      · simpa using hδm_le
      · simp only [mul_zero, norm_zero]
        positivity
    linarith [norm_add_le (Δ r s) (δm * (1 : Matrix (Fin 3) (Fin 3) ℂ) r s), hΔ r s]
  have hmul_bound : ∀ (M N : Matrix (Fin 3) (Fin 3) ℂ) (cM cN : ℝ),
      0 ≤ cM → 0 ≤ cN → (∀ r s, ‖M r s‖ ≤ cM) → (∀ r s, ‖N r s‖ ≤ cN) →
      ∀ r s, ‖(M * N) r s‖ ≤ 3 * cM * cN := by
    intro M N cM cN hcM _ hM hN r s
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    have ht0 : ‖M r 0 * N 0 s‖ ≤ cM * cN := by
      rw [norm_mul]; exact mul_le_mul (hM r 0) (hN 0 s) (norm_nonneg _) hcM
    have ht1 : ‖M r 1 * N 1 s‖ ≤ cM * cN := by
      rw [norm_mul]; exact mul_le_mul (hM r 1) (hN 1 s) (norm_nonneg _) hcM
    have ht2 : ‖M r 2 * N 2 s‖ ≤ cM * cN := by
      rw [norm_mul]; exact mul_le_mul (hM r 2) (hN 2 s) (norm_nonneg _) hcM
    have htri1 := norm_add_le (M r 0 * N 0 s + M r 1 * N 1 s) (M r 2 * N 2 s)
    have htri2 := norm_add_le (M r 0 * N 0 s) (M r 1 * N 1 s)
    linarith
  have hA1A2 : A1 * A2 = 0 := hT₀_ann
  have hnum_eq : (TMatC ε - (eigZero ε : ℂ) • 1) * (TMatC ε - eigMinus ε • 1) =
      A1 * B2 + B1 * A2 + B1 * B2 := by
    rw [hsplit1, hsplit2, add_mul A1 B1 (A2 + B2), mul_add A1 A2 B2, mul_add B1 A2 B2,
      hA1A2, zero_add, add_assoc]
  have ht1 := hmul_bound A1 B2 2 (5 * ε) (by norm_num) (by positivity) hA1 hB2 i j
  have ht2 := hmul_bound B1 A2 (3 * ε) 2 (by positivity) (by norm_num) hB1 hA2 i j
  have ht3 := hmul_bound B1 B2 (3 * ε) (5 * ε) (by positivity) (by positivity) hB1 hB2 i j
  have hnum_le : ‖((TMatC ε - (eigZero ε : ℂ) • 1) * (TMatC ε - eigMinus ε • 1)) i j‖ ≤
      100 * ε := by
    rw [hnum_eq, Matrix.add_apply, Matrix.add_apply]
    have htri1 := norm_add_le ((A1 * B2) i j + (B1 * A2) i j) ((B1 * B2) i j)
    have htri2 := norm_add_le ((A1 * B2) i j) ((B1 * A2) i j)
    have h45 : 3 * (3 * ε) * (5 * ε) ≤ 45 * ε := by nlinarith
    linarith
  have hden := (lagrange_denom_bounds hεpos hε1).2
  have hden_pos : 0 < ‖(eigPlus ε - (eigZero ε : ℂ)) * (eigPlus ε - eigMinus ε)‖ := by linarith
  rw [projPlus, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_eq_div,
    div_le_iff₀ hden_pos]
  nlinarith

/-! ### 4. Spectral Projections of $\bs{\alpha}_\infty$ -/

/-- Spectral component $\bs{v}_0(N) = P_{-1}(\epsilon_N)\bs{\alpha}_\infty$ along `eigZero`. -/
noncomputable def vZeroVec (N : ℕ) : Fin 3 → ℂ :=
  projZero (eps N) *ᵥ vecC (alphaInf N)

theorem vZeroVec_def (N : ℕ) : vZeroVec N = projZero (eps N) *ᵥ vecC (alphaInf N) := by rfl

/-- Spectral component $\bs{v}_+(N) = P_{1,+}(\epsilon_N)\bs{\alpha}_\infty$ along `eigPlus`. -/
noncomputable def vPlusVec (N : ℕ) : Fin 3 → ℂ :=
  projPlus (eps N) *ᵥ vecC (alphaInf N)

theorem vPlusVec_def (N : ℕ) : vPlusVec N = projPlus (eps N) *ᵥ vecC (alphaInf N) := by rfl

/-- Leading-order approximation $P_{1,+}(0)\bs{\alpha}_\infty =
[\frac{1}{2}\sqrt{N-1},\; -\frac{1}{2}\sqrt{N-1},\; i\sqrt{(N-1)/2}]^\top$ to `vPlusVec N`. -/
noncomputable def vPlusLead (N : ℕ) : Fin 3 → ℂ
  | 0 => ((Real.sqrt ((N : ℝ) - 1) / 2 : ℝ) : ℂ)
  | 1 => ((-(Real.sqrt ((N : ℝ) - 1) / 2) : ℝ) : ℂ)
  | 2 => Complex.I * ((Real.sqrt (((N : ℝ) - 1) / 2) : ℝ) : ℂ)

@[simp]
theorem vPlusLead_zero (N : ℕ) :
    vPlusLead N 0 = ((Real.sqrt ((N : ℝ) - 1) / 2 : ℝ) : ℂ) := by rfl

@[simp]
theorem vPlusLead_one (N : ℕ) :
    vPlusLead N 1 = ((-(Real.sqrt ((N : ℝ) - 1) / 2) : ℝ) : ℂ) := by rfl

@[simp]
theorem vPlusLead_two (N : ℕ) :
    vPlusLead N 2 = Complex.I * ((Real.sqrt (((N : ℝ) - 1) / 2) : ℝ) : ℂ) := by rfl

/-- Real Lagrange denominator $(\lambda_{-1} - \lambda_{1,+})(\lambda_{-1} - \lambda_{1,-}) =
\lambda_{-1}^2 - s(\epsilon)\lambda_{-1} + q(\epsilon)$ of `projZero ε`. -/
noncomputable def projZeroDenom (ε : ℝ) : ℝ :=
  eigZero ε ^ 2 - eigSum ε * eigZero ε + eigProd ε

theorem projZeroDenom_def (ε : ℝ) :
    projZeroDenom ε = eigZero ε ^ 2 - eigSum ε * eigZero ε + eigProd ε := by rfl

/-- Tight bounds $4 - 6\epsilon^2 \le D_0(\epsilon) \le 4$ for $0 < \epsilon^2 \le 1/2$. -/
theorem projZeroDenom_bounds {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    4 - 6 * ε ^ 2 ≤ projZeroDenom ε ∧ projZeroDenom ε ≤ 4 ∧ 1 ≤ projZeroDenom ε := by
  obtain ⟨_, hz_lo, hz_hi⟩ := eigZero_spec hε0 hε1
  have hz_b := eigZero_bounds hε0 hε1
  obtain ⟨hs_lo, _, _, hs_hi⟩ := eigSum_bounds hε0 hε1
  obtain ⟨hq_lo, hq_hi⟩ := eigProd_bounds hε0 hε1
  rw [projZeroDenom_def]
  have h1 : (1 - ε ^ 2 / 2) ^ 2 ≤ eigZero ε ^ 2 := by
    have : 1 - ε ^ 2 / 2 ≤ -eigZero ε := by linarith
    have : 0 ≤ 1 - ε ^ 2 / 2 := by linarith
    nlinarith
  have h2 : eigZero ε ^ 2 ≤ 1 := by nlinarith
  have h3 : (2 - (5 / 2) * ε ^ 2) * (1 - ε ^ 2 / 2) ≤ -eigSum ε * eigZero ε := by
    have ha : 0 ≤ 2 - (5 / 2) * ε ^ 2 := by linarith
    have hb : 1 - ε ^ 2 / 2 ≤ -eigZero ε := by linarith
    have hc : 0 ≤ -eigZero ε := by linarith
    have := mul_le_mul hs_lo hb (by linarith) (by linarith)
    linarith
  have h4 : -eigSum ε * eigZero ε ≤ 2 := by
    have ha : 0 ≤ eigSum ε := by linarith
    have hb : -eigZero ε ≤ 1 := by linarith
    have := mul_le_mul hs_hi hb (by linarith) (by norm_num)
    linarith
  have hq_le1 : eigProd ε ≤ 1 := by nlinarith [sq_nonneg (ε ^ 2)]
  have hlo : 4 - 6 * ε ^ 2 ≤ eigZero ε ^ 2 - eigSum ε * eigZero ε + eigProd ε := by
    nlinarith [sq_nonneg (ε ^ 2)]
  exact ⟨hlo, by linarith, by linarith⟩

private lemma projZero_denom_eq_ofReal {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    ((eigZero ε : ℂ) - eigPlus ε) * ((eigZero ε : ℂ) - eigMinus ε) =
      (projZeroDenom ε : ℂ) := by
  have hd_nn : 0 ≤ eigDisc ε := by linarith [(eigDisc_bounds hε0 hε1).1]
  have hm_re : (eigMinus ε).re = eigSum ε / 2 := by
    rw [eigMinus_eq_star, Complex.star_def, Complex.conj_re, eigPlus_re]
  have hm_im : (eigMinus ε).im = -Real.sqrt (eigDisc ε) := by
    rw [eigMinus_eq_star, Complex.star_def, Complex.conj_im, eigPlus_im]
  have hadd : eigPlus ε + eigMinus ε = (eigSum ε : ℂ) :=
    Complex.ext (by simp [eigPlus_re, hm_re]) (by simp [eigPlus_im, hm_im])
  have hmul : eigPlus ε * eigMinus ε = (eigProd ε : ℂ) := by
    refine Complex.ext ?_ (by simp [eigPlus_re, eigPlus_im, hm_re, hm_im]; ring)
    have hsq : Real.sqrt (eigDisc ε) * Real.sqrt (eigDisc ε) = eigDisc ε :=
      Real.mul_self_sqrt hd_nn
    simp only [Complex.mul_re, eigPlus_re, eigPlus_im, hm_re, hm_im, Complex.ofReal_re]
    nlinarith [hsq, eigDisc_def ε]
  have hring : ((eigZero ε : ℂ) - eigPlus ε) * ((eigZero ε : ℂ) - eigMinus ε) =
      (eigZero ε : ℂ) ^ 2 - (eigPlus ε + eigMinus ε) * (eigZero ε : ℂ) +
        eigPlus ε * eigMinus ε := by ring
  rw [hring, hadd, hmul, projZeroDenom_def]
  push_cast
  ring

private lemma TMat_mulVec_alphaInf {N : ℕ} (_hN : 2 ≤ N) :
    TMat (eps N) *ᵥ alphaInf N =
      ![(1 - (eps N) ^ 2) * Real.sqrt ((N : ℝ) - 1),
        -(1 - (eps N) ^ 2) * Real.sqrt ((N : ℝ) - 1),
        -Real.sqrt (2 * (eps N) ^ 2 * (1 - (eps N) ^ 2)) * Real.sqrt ((N : ℝ) - 1)] := by
  ext i
  induction i using fin3_cases
  · rw [TMat_mulVec_zero, alphaInf_one, alphaInf_two, Matrix.cons_val_zero]; ring
  · rw [TMat_mulVec_one, alphaInf_zero, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · rw [TMat_mulVec_two, alphaInf_one, alphaInf_two, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]; ring

private lemma TMat_sq_mulVec_alphaInf {N : ℕ} (hN : 2 ≤ N) :
    (TMat (eps N) ^ 2) *ᵥ alphaInf N =
      ![(1 - 4 * (eps N) ^ 2 + 3 * (eps N) ^ 4) * Real.sqrt ((N : ℝ) - 1),
        -(1 - 2 * (eps N) ^ 2 + (eps N) ^ 4) * Real.sqrt ((N : ℝ) - 1),
        -Real.sqrt (2 * (eps N) ^ 2 * (1 - (eps N) ^ 2)) * (2 - 3 * (eps N) ^ 2) *
          Real.sqrt ((N : ℝ) - 1)] := by
  have hε0 : 0 ≤ (eps N) ^ 2 := sq_nonneg _
  have hε1 : (eps N) ^ 2 ≤ 1 := eps_sq_le_one hN
  have hw2 : Real.sqrt (2 * (eps N) ^ 2 * (1 - (eps N) ^ 2)) ^ 2 =
      2 * (eps N) ^ 2 * (1 - (eps N) ^ 2) :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hε0) (by linarith))
  rw [sq, ← Matrix.mulVec_mulVec, TMat_mulVec_alphaInf hN]
  ext i
  induction i using fin3_cases
  · rw [TMat_mulVec_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    linear_combination -Real.sqrt ((N : ℝ) - 1) * hw2
  · rw [TMat_mulVec_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [TMat_mulVec_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring

private lemma eps_mul_sqrt_pred {N : ℕ} (hN : 2 ≤ N) :
    eps N * Real.sqrt ((N : ℝ) - 1) = Real.sqrt (2 - (eps N) ^ 2) := by
  have hpos : 0 ≤ eps N := (eps_pos (by omega)).le
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  calc
    eps N * Real.sqrt ((N : ℝ) - 1)
      = Real.sqrt ((eps N) ^ 2) * Real.sqrt ((N : ℝ) - 1) := by rw [Real.sqrt_sq hpos]
    _ = Real.sqrt ((eps N) ^ 2 * ((N : ℝ) - 1)) := (Real.sqrt_mul (sq_nonneg _) _).symm
    _ = Real.sqrt (2 - (eps N) ^ 2) := by
        congr 1
        rw [eps_sq (by omega)]
        field_simp

private lemma vZeroVec_sum_err_aux {ε D : ℝ} (hεpos : 0 < ε) (hε1 : ε ^ 2 ≤ 1 / 2)
    (hd_lo : 4 - 6 * ε ^ 2 ≤ D) (hd_hi : D ≤ 4) :
    |-2 * ε * (1 - ε ^ 2) * Real.sqrt (2 - ε ^ 2) / D - -(ε / Real.sqrt 2)| ≤ 12 * ε ^ 3 := by
  have hd_pos : 0 < D := by linarith
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hden_mul : 0 < D * Real.sqrt 2 := mul_pos hd_pos hsq2_pos
  have hfrac : -2 * ε * (1 - ε ^ 2) * Real.sqrt (2 - ε ^ 2) / D - -(ε / Real.sqrt 2) =
      ε * (D - 2 * (1 - ε ^ 2) * (Real.sqrt (2 - ε ^ 2) * Real.sqrt 2)) /
        (D * Real.sqrt 2) := by
    have hd_ne : D ≠ 0 := hd_pos.ne'
    have hs2_ne : Real.sqrt 2 ≠ 0 := hsq2_pos.ne'
    field_simp
    ring
  rw [hfrac, abs_div, abs_mul, abs_of_pos hεpos, abs_of_pos hden_mul, div_le_iff₀ hden_mul]
  have hprod_sq : Real.sqrt (2 - ε ^ 2) * Real.sqrt 2 = Real.sqrt (4 - 2 * ε ^ 2) := by
    rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
  rw [hprod_sq]
  have hs4_lo : 2 - ε ^ 2 ≤ Real.sqrt (4 - 2 * ε ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (ε ^ 2)])
  have hs4_hi : Real.sqrt (4 - 2 * ε ^ 2) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hterm_lo : 4 - 6 * ε ^ 2 ≤ 2 * (1 - ε ^ 2) * Real.sqrt (4 - 2 * ε ^ 2) := by
    have := mul_le_mul_of_nonneg_left hs4_lo (show 0 ≤ 2 * (1 - ε ^ 2) by linarith)
    nlinarith [sq_nonneg (ε ^ 2)]
  have hterm_hi : 2 * (1 - ε ^ 2) * Real.sqrt (4 - 2 * ε ^ 2) ≤ 4 - 4 * ε ^ 2 := by
    have := mul_le_mul_of_nonneg_left hs4_hi (show 0 ≤ 2 * (1 - ε ^ 2) by linarith)
    linarith
  have hdiff_abs : |D - 2 * (1 - ε ^ 2) * Real.sqrt (4 - 2 * ε ^ 2)| ≤ 6 * ε ^ 2 := by
    rw [abs_le]; constructor <;> linarith
  have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hden_ge1 : 1 ≤ D * Real.sqrt 2 := by nlinarith
  calc
    ε * |D - 2 * (1 - ε ^ 2) * Real.sqrt (4 - 2 * ε ^ 2)|
      ≤ ε * (6 * ε ^ 2) := mul_le_mul_of_nonneg_left hdiff_abs hεpos.le
    _ = 6 * ε ^ 3 := by ring
    _ ≤ 12 * ε ^ 3 * 1 := by linarith [pow_pos hεpos 3]
    _ ≤ 12 * ε ^ 3 * (D * Real.sqrt 2) :=
        mul_le_mul_of_nonneg_left hden_ge1 (by positivity)

/-- Positivity and upper-bound invariants $0 < \epsilon_N$, $0 < \epsilon_N^2 \le 1/2$ for all
$N \ge 4$. -/
theorem eps_bounds_of_four_le {N : ℕ} (hN : 4 ≤ N) :
    0 < eps N ∧ 0 < (eps N) ^ 2 ∧ (eps N) ^ 2 ≤ 1 / 2 := by
  have hpos : 0 < eps N := eps_pos (by omega)
  refine ⟨hpos, sq_pos_of_pos hpos, ?_⟩
  rw [eps_sq (by omega), div_le_iff₀ (by positivity)]
  have : (4 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

/-- Real-valuedness, $O(\epsilon_N)$ entrywise bound, and exact $0+1$ sum expansion of
`vZeroVec N` for all $N \ge 4$. -/
theorem vZeroVec_bounds {N : ℕ} (hN : 4 ≤ N) :
    (∀ i : Fin 3, (vZeroVec N i).im = 0) ∧
      (∀ i : Fin 3, ‖vZeroVec N i‖ ≤ 6 * eps N) ∧
      |(vZeroVec N 0).re + (vZeroVec N 1).re - (-(eps N / Real.sqrt 2))| ≤
        12 * (eps N) ^ 3 := by
  set ε : ℝ := eps N
  obtain ⟨hεpos, hε0, hε1⟩ := eps_bounds_of_four_le hN
  obtain ⟨hd_lo, hd_hi, hd_one⟩ := projZeroDenom_bounds hε0 hε1
  have hd_pos : 0 < projZeroDenom ε := by linarith
  set sN : ℝ := Real.sqrt ((N : ℝ) - 1)
  have hsN_nn : 0 ≤ sN := Real.sqrt_nonneg _
  have hε_sN : ε * sN = Real.sqrt (2 - ε ^ 2) := eps_mul_sqrt_pred (by omega)
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hs2_le : Real.sqrt (2 - ε ^ 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
  have hε_sN_le2 : ε * sN ≤ 2 := by linarith
  set u : Fin 3 → ℝ :=
    (TMat ε ^ 2 - eigSum ε • TMat ε + eigProd ε • 1) *ᵥ alphaInf N
  have hv0_eq : ∀ i : Fin 3, vZeroVec N i = ((u i / projZeroDenom ε : ℝ) : ℂ) := by
    intro i
    rw [vZeroVec_def, projZero, TMatC_quad_factor hε0 hε1, projZero_denom_eq_ofReal hε0 hε1]
    have hstep : ∀ v : Fin 3 → ℝ, TMatC ε *ᵥ vecC v = vecC (TMat ε *ᵥ v) := fun v ↦ by
      ext j; simp [vecC_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, TMatC_apply]
    have hm1 : TMatC ε *ᵥ vecC (alphaInf N) = vecC (TMat ε *ᵥ alphaInf N) := hstep _
    have hm2 : (TMatC ε ^ 2) *ᵥ vecC (alphaInf N) = vecC ((TMat ε ^ 2) *ᵥ alphaInf N) := by
      rw [sq, ← Matrix.mulVec_mulVec, hm1, hstep, sq, ← Matrix.mulVec_mulVec]
    have hstep1 : (TMatC ε ^ 2 - (eigSum ε : ℂ) • TMatC ε + (eigProd ε : ℂ) • 1) *ᵥ
        vecC (alphaInf N) = vecC u := by
      ext j
      simp only [u, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hm1, hm2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        vecC_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
    rw [Matrix.smul_mulVec, hstep1, Pi.smul_apply, vecC_apply, smul_eq_mul,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    ring
  have hu_vals :
      u 0 = ((eigZero ε + 1) * (eigZero ε - 1 + ε ^ 2)) * sN ∧
      u 0 + u 1 = -2 * ε ^ 2 * (1 - ε ^ 2) * sN ∧
      u 2 = -Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2)) * (2 - 3 * ε ^ 2 - eigSum ε) * sN := by
    have hm1 := TMat_mulVec_alphaInf (N := N) (by omega)
    have hm2 := TMat_sq_mulVec_alphaInf (N := N) (by omega)
    have hp_all : ∀ j : Fin 3, u j = ((TMat ε ^ 2) *ᵥ alphaInf N) j -
        eigSum ε * (TMat ε *ᵥ alphaInf N) j + eigProd ε * alphaInf N j := fun j ↦ by
      simp [u, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
    have hp0 := hp_all 0
    have hp1 := hp_all 1
    have hp2 := hp_all 2
    dsimp only [ε] at hp0 hp1 hp2
    rw [hm1, hm2] at hp0 hp1 hp2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, alphaInf_zero, alphaInf_one, alphaInf_two] at hp0 hp1 hp2
    dsimp only [ε, sN]
    refine ⟨?_, ?_, ?_⟩
    · rw [hp0, eigSum_def, eigProd_def]; ring
    · rw [hp0, hp1]; ring
    · rw [hp2]; ring
  obtain ⟨hu0_eq, husum_eq, hu2_eq⟩ := hu_vals
  obtain ⟨_, hz_lo, hz_hi⟩ := eigZero_spec hε0 hε1
  have hz_b := eigZero_bounds hε0 hε1
  have hu0_abs : |u 0| ≤ 2 * ε := by
    have h1 : 0 ≤ eigZero ε + 1 := by linarith
    have h2 : eigZero ε + 1 ≤ ε ^ 2 / 2 := by linarith
    have h3 : |eigZero ε - 1 + ε ^ 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have hprod : |(eigZero ε + 1) * (eigZero ε - 1 + ε ^ 2)| ≤ ε ^ 2 := by
      rw [abs_mul, abs_of_nonneg h1]; nlinarith
    rw [hu0_eq, abs_mul, abs_of_nonneg hsN_nn]
    calc
      |(eigZero ε + 1) * (eigZero ε - 1 + ε ^ 2)| * sN ≤ ε ^ 2 * sN :=
        mul_le_mul_of_nonneg_right hprod hsN_nn
      _ = ε * (ε * sN) := by ring
      _ ≤ ε * 2 := mul_le_mul_of_nonneg_left hε_sN_le2 hεpos.le
      _ = 2 * ε := by ring
  have husum_abs : |u 0 + u 1| ≤ 4 * ε := by
    have h1 : 0 ≤ 1 - ε ^ 2 := by linarith
    have h2 : 1 - ε ^ 2 ≤ 1 := by linarith
    rw [husum_eq]
    have heq : -2 * ε ^ 2 * (1 - ε ^ 2) * sN = -(2 * ε * (1 - ε ^ 2) * (ε * sN)) := by ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith
  have hu1_abs : |u 1| ≤ 6 * ε := by
    have : u 1 = (u 0 + u 1) - u 0 := by ring
    rw [this]
    linarith [abs_sub (u 0 + u 1) (u 0)]
  have hu2_abs : |u 2| ≤ 4 * ε := by
    obtain ⟨hs1, hs2, _, _⟩ := eigSum_bounds hε0 hε1
    have h6 : ε ^ 6 ≤ ε ^ 2 := by
      have : ε ^ 6 = ε ^ 2 * (ε ^ 2) ^ 2 := by ring
      nlinarith [sq_nonneg (ε ^ 2)]
    have hmid : |2 - 3 * ε ^ 2 - eigSum ε| ≤ ε ^ 2 := by
      rw [abs_le]; constructor <;> linarith
    have hw_le : Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2)) ≤ 2 * ε := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩; nlinarith
    rw [hu2_eq, neg_mul, neg_mul, abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hsN_nn]
    calc
      Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2)) * |2 - 3 * ε ^ 2 - eigSum ε| * sN
        ≤ (2 * ε) * ε ^ 2 * sN :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hw_le hmid (abs_nonneg _) (by positivity)) hsN_nn
      _ = 2 * ε ^ 2 * (ε * sN) := by ring
      _ ≤ 2 * ε ^ 2 * 2 := mul_le_mul_of_nonneg_left hε_sN_le2 (by positivity)
      _ ≤ 4 * ε := by nlinarith
  refine ⟨fun i ↦ by rw [hv0_eq]; simp, fun i ↦ ?_, ?_⟩
  · rw [hv0_eq, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hd_pos,
      div_le_iff₀ hd_pos]
    have hui : |u i| ≤ 6 * ε := by induction i using fin3_cases <;> linarith
    exact hui.trans (le_mul_of_one_le_right (by positivity) hd_one)
  · rw [hv0_eq 0, hv0_eq 1, Complex.ofReal_re, Complex.ofReal_re, ← add_div, husum_eq]
    have hnum_rw : -2 * ε ^ 2 * (1 - ε ^ 2) * sN = -2 * ε * (1 - ε ^ 2) * (ε * sN) := by ring
    rw [hnum_rw, hε_sN]
    exact vZeroVec_sum_err_aux hεpos hε1 hd_lo hd_hi

private lemma vPlusVec_t0_t1_eq {N : ℕ} (hN : 4 ≤ N) (i : Fin 3) :
    alphaInf N i = (vZeroVec N i).re + 2 * (vPlusVec N i).re ∧
      (TMat (eps N) *ᵥ alphaInf N) i =
        eigZero (eps N) * (vZeroVec N i).re + eigSum (eps N) * (vPlusVec N i).re -
          2 * Real.sqrt (eigDisc (eps N)) * (vPlusVec N i).im := by
  constructor
  · have h := alphaInf_sub_alphaVec_spectral hN 0 i
    simpa [alphaVec_zero_time, vZeroVec_def, vPlusVec_def] using h
  · have h := alphaInf_sub_alphaVec_spectral hN 1 i
    have hlhs : (alphaInf N - alphaVec N 1) i = (TMat (eps N) *ᵥ alphaInf N) i := by
      have := congrFun (alphaInf_sub_alphaVec (N := N) (by omega) 1) i
      simpa [pow_one] using this
    rw [hlhs, pow_one, pow_one, ← vZeroVec_def, ← vPlusVec_def] at h
    have hre_mul : (eigPlus (eps N) * vPlusVec N i).re =
        (eigSum (eps N) / 2) * (vPlusVec N i).re -
          Real.sqrt (eigDisc (eps N)) * (vPlusVec N i).im := by
      rw [Complex.mul_re, eigPlus_re, eigPlus_im]
    rw [hre_mul] at h
    linarith

private lemma two_sqrt_eigDisc_ge {ε : ℝ} (hεpos : 0 < ε) (hε1 : ε ^ 2 ≤ 1 / 2) :
    (2 / 3) * ε ≤ 2 * Real.sqrt (eigDisc ε) := by
  have hε0 : 0 < ε ^ 2 := sq_pos_of_pos hεpos
  have him := (eigDisc_bounds hε0 hε1).1
  have hsq : ((2 / 3) * ε) ^ 2 ≤ 4 * eigDisc ε := by nlinarith
  have hrhs : (2 * Real.sqrt (eigDisc ε)) ^ 2 = 4 * eigDisc ε := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    ring
  nlinarith [Real.sqrt_nonneg (eigDisc ε)]

private lemma vPlusVec_entry_approx {N : ℕ} (hN : 4 ≤ N) (i : Fin 3) :
    ‖vPlusVec N i - vPlusLead N i‖ ≤ 35 := by
  set ε : ℝ := eps N
  obtain ⟨hεpos, hε0, hε1⟩ := eps_bounds_of_four_le hN
  have hε_le1 : ε ≤ 1 := by nlinarith
  have hv0_re_abs : ∀ j : Fin 3, |(vZeroVec N j).re| ≤ 6 * ε := fun j ↦
    (Complex.abs_re_le_norm _).trans ((vZeroVec_bounds hN).2.1 j)
  have hd_lb2 := two_sqrt_eigDisc_ge hεpos hε1
  have hd_pos : 0 < 2 * Real.sqrt (eigDisc ε) := by linarith
  have hz_abs : |eigZero ε| ≤ 1 := by
    have hz_b := eigZero_bounds hε0 hε1
    rw [abs_le]; constructor <;> linarith
  obtain ⟨hs_lo, hs_hi, _, hs_le2⟩ := eigSum_bounds hε0 hε1
  have hs_nn : 0 ≤ eigSum ε := by linarith
  have h6_le2 : ε ^ 6 ≤ ε ^ 2 := by
    have : ε ^ 6 = ε ^ 2 * (ε ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (ε ^ 2)]
  set sN : ℝ := Real.sqrt ((N : ℝ) - 1)
  have hsN_nn : 0 ≤ sN := Real.sqrt_nonneg _
  have hε_sN_le2 : ε * sN ≤ 2 := by
    rw [show ε = eps N by rfl, eps_mul_sqrt_pred (by omega)]
    have : Real.sqrt (2 - (eps N) ^ 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
    have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  have hm1 := TMat_mulVec_alphaInf (N := N) (by omega)
  induction i using fin3_cases
  · have htri := Complex.norm_le_abs_re_add_abs_im (vPlusVec N 0 - vPlusLead N 0)
    obtain ⟨ht0, ht1⟩ := vPlusVec_t0_t1_eq hN 0
    rw [alphaInf_zero] at ht0
    have hre0 : |(vPlusVec N 0).re - sN / 2| ≤ 3 * ε := by
      have : (vPlusVec N 0).re - sN / 2 = -((vZeroVec N 0).re / 2) := by
        dsimp only [sN]; linarith
      rw [this, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hv0_re_abs 0]
    have ht1_val : (TMat ε *ᵥ alphaInf N) 0 = (1 - ε ^ 2) * sN := by
      dsimp only [ε, sN]; rw [hm1]; rfl
    rw [ht1_val] at ht1
    have h2im : 2 * Real.sqrt (eigDisc ε) * (vPlusVec N 0).im =
        eigZero ε * (vZeroVec N 0).re + eigSum ε * ((vPlusVec N 0).re - sN / 2) +
          (eigSum ε / 2 - (1 - ε ^ 2)) * sN := by linarith
    have ht_a : |eigZero ε * (vZeroVec N 0).re| ≤ 6 * ε := by
      rw [abs_mul]; exact (mul_le_mul hz_abs (hv0_re_abs 0) (abs_nonneg _) (by norm_num)).trans
        (by linarith)
    have ht_b : |eigSum ε * ((vPlusVec N 0).re - sN / 2)| ≤ 6 * ε := by
      rw [abs_mul, abs_of_nonneg hs_nn]
      exact (mul_le_mul hs_le2 hre0 (abs_nonneg _) (by norm_num)).trans (by linarith)
    have ht_c : |(eigSum ε / 2 - (1 - ε ^ 2)) * sN| ≤ ε := by
      have hdiff : |eigSum ε / 2 - (1 - ε ^ 2)| ≤ (1 / 2) * ε ^ 2 := by
        rw [abs_le]; constructor <;> linarith
      rw [abs_mul, abs_of_nonneg hsN_nn]
      calc
        |eigSum ε / 2 - (1 - ε ^ 2)| * sN ≤ ((1 / 2) * ε ^ 2) * sN :=
          mul_le_mul_of_nonneg_right hdiff hsN_nn
        _ = (1 / 2) * ε * (ε * sN) := by ring
        _ ≤ (1 / 2) * ε * 2 := mul_le_mul_of_nonneg_left hε_sN_le2 (by positivity)
        _ = ε := by ring
    have hnum : 2 * Real.sqrt (eigDisc ε) * |(vPlusVec N 0).im| ≤ 13 * ε := by
      rw [← abs_of_pos hd_pos, ← abs_mul, h2im]
      linarith [abs_add_le
        (eigZero ε * (vZeroVec N 0).re + eigSum ε * ((vPlusVec N 0).re - sN / 2))
        ((eigSum ε / 2 - (1 - ε ^ 2)) * sN),
        abs_add_le (eigZero ε * (vZeroVec N 0).re) (eigSum ε * ((vPlusVec N 0).re - sN / 2))]
    have him0 : |(vPlusVec N 0).im| ≤ 20 := by
      have h2 := (mul_le_mul_of_nonneg_right hd_lb2 (abs_nonneg _)).trans hnum
      exact le_of_mul_le_mul_left (by linarith : (2 / 3 * ε) * |(vPlusVec N 0).im| ≤
        (2 / 3 * ε) * 20) (by positivity)
    simp only [vPlusLead_zero, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, sub_zero] at htri ⊢
    dsimp only [sN] at hre0
    linarith
  · have htri := Complex.norm_le_abs_re_add_abs_im (vPlusVec N 1 - vPlusLead N 1)
    obtain ⟨ht0, ht1⟩ := vPlusVec_t0_t1_eq hN 1
    rw [alphaInf_one] at ht0
    have hre1 : |(vPlusVec N 1).re - (-(sN / 2))| ≤ 3 * ε := by
      have : (vPlusVec N 1).re - (-(sN / 2)) = -((vZeroVec N 1).re / 2) := by
        dsimp only [sN]; linarith
      rw [this, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hv0_re_abs 1]
    have ht1_val : (TMat ε *ᵥ alphaInf N) 1 = -(1 - ε ^ 2) * sN := by
      dsimp only [ε, sN]; rw [hm1]; rfl
    rw [ht1_val] at ht1
    have h2im : 2 * Real.sqrt (eigDisc ε) * (vPlusVec N 1).im =
        eigZero ε * (vZeroVec N 1).re + eigSum ε * ((vPlusVec N 1).re - (-(sN / 2))) -
          (eigSum ε / 2 - (1 - ε ^ 2)) * sN := by linarith
    have ht_a : |eigZero ε * (vZeroVec N 1).re| ≤ 6 * ε := by
      rw [abs_mul]; exact (mul_le_mul hz_abs (hv0_re_abs 1) (abs_nonneg _) (by norm_num)).trans
        (by linarith)
    have ht_b : |eigSum ε * ((vPlusVec N 1).re - (-(sN / 2)))| ≤ 6 * ε := by
      rw [abs_mul, abs_of_nonneg hs_nn]
      exact (mul_le_mul hs_le2 hre1 (abs_nonneg _) (by norm_num)).trans (by linarith)
    have ht_c : |(eigSum ε / 2 - (1 - ε ^ 2)) * sN| ≤ ε := by
      have hdiff : |eigSum ε / 2 - (1 - ε ^ 2)| ≤ (1 / 2) * ε ^ 2 := by
        rw [abs_le]; constructor <;> linarith
      rw [abs_mul, abs_of_nonneg hsN_nn]
      calc
        |eigSum ε / 2 - (1 - ε ^ 2)| * sN ≤ ((1 / 2) * ε ^ 2) * sN :=
          mul_le_mul_of_nonneg_right hdiff hsN_nn
        _ = (1 / 2) * ε * (ε * sN) := by ring
        _ ≤ (1 / 2) * ε * 2 := mul_le_mul_of_nonneg_left hε_sN_le2 (by positivity)
        _ = ε := by ring
    have hnum : 2 * Real.sqrt (eigDisc ε) * |(vPlusVec N 1).im| ≤ 13 * ε := by
      rw [← abs_of_pos hd_pos, ← abs_mul, h2im]
      linarith [abs_sub
        (eigZero ε * (vZeroVec N 1).re + eigSum ε * ((vPlusVec N 1).re - (-(sN / 2))))
        ((eigSum ε / 2 - (1 - ε ^ 2)) * sN),
        abs_add_le (eigZero ε * (vZeroVec N 1).re)
          (eigSum ε * ((vPlusVec N 1).re - (-(sN / 2))))]
    have him1 : |(vPlusVec N 1).im| ≤ 20 := by
      have h2 := (mul_le_mul_of_nonneg_right hd_lb2 (abs_nonneg _)).trans hnum
      exact le_of_mul_le_mul_left (by linarith : (2 / 3 * ε) * |(vPlusVec N 1).im| ≤
        (2 / 3 * ε) * 20) (by positivity)
    simp only [vPlusLead_one, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, sub_zero] at htri ⊢
    dsimp only [sN] at hre1
    linarith
  · have htri := Complex.norm_le_abs_re_add_abs_im (vPlusVec N 2 - vPlusLead N 2)
    obtain ⟨ht0, ht1⟩ := vPlusVec_t0_t1_eq hN 2
    rw [alphaInf_two] at ht0
    have hre2 : |(vPlusVec N 2).re| ≤ 3 * ε := by
      have : (vPlusVec N 2).re = -((vZeroVec N 2).re / 2) := by linarith
      rw [this, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hv0_re_abs 2]
    have ht1_val : (TMat ε *ᵥ alphaInf N) 2 =
        -Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2)) * sN := by
      dsimp only [ε, sN]; rw [hm1]; rfl
    rw [ht1_val] at ht1
    set sN2 : ℝ := Real.sqrt (((N : ℝ) - 1) / 2)
    have hsN2_nn : 0 ≤ sN2 := Real.sqrt_nonneg _
    have hsN2_eq : Real.sqrt 2 * sN2 = sN := by
      dsimp only [sN2, sN]
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1; ring
    have hε_sN2_le : ε * sN2 ≤ 2 := by
      have : sN2 ≤ sN := by
        rw [← hsN2_eq]
        have : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        nlinarith
      exact (mul_le_mul_of_nonneg_left this hεpos.le).trans hε_sN_le2
    have h2im : 2 * Real.sqrt (eigDisc ε) * ((vPlusVec N 2).im - sN2) =
        eigZero ε * (vZeroVec N 2).re + eigSum ε * (vPlusVec N 2).re +
          (Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2)) * sN - 2 * Real.sqrt (eigDisc ε) * sN2) := by
      linarith
    have ht_a : |eigZero ε * (vZeroVec N 2).re| ≤ 6 * ε := by
      rw [abs_mul]; exact (mul_le_mul hz_abs (hv0_re_abs 2) (abs_nonneg _) (by norm_num)).trans
        (by linarith)
    have ht_b : |eigSum ε * (vPlusVec N 2).re| ≤ 6 * ε := by
      rw [abs_mul, abs_of_nonneg hs_nn]
      exact (mul_le_mul hs_le2 hre2 (abs_nonneg _) (by norm_num)).trans (by linarith)
    have hd_bounds := sqrt_eigDisc_bounds hεpos hε1
    have ht_c : |Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2)) * sN -
        2 * Real.sqrt (eigDisc ε) * sN2| ≤ 8 * ε := by
      have hw_rw : Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2)) * sN =
          2 * (ε * Real.sqrt (1 - ε ^ 2)) * sN2 := by
        have h1 : 2 * ε ^ 2 * (1 - ε ^ 2) = 2 * (ε ^ 2 * (1 - ε ^ 2)) := by ring
        rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_mul (sq_nonneg ε),
          Real.sqrt_sq hεpos.le, ← hsN2_eq]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        linear_combination (ε * Real.sqrt (1 - ε ^ 2) * sN2) * hsq2
      rw [hw_rw]
      have h1m_lo : 1 - ε ^ 2 ≤ Real.sqrt (1 - ε ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (ε ^ 2)])
      have h1m_hi : Real.sqrt (1 - ε ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
      have hdiff_d : |ε * Real.sqrt (1 - ε ^ 2) - Real.sqrt (eigDisc ε)| ≤ 2 * ε ^ 3 := by
        rw [abs_le]
        constructor
        · linarith [hd_bounds.2, mul_le_mul_of_nonneg_left h1m_lo hεpos.le,
            pow_pos hεpos 3]
        · linarith [hd_bounds.1, mul_le_mul_of_nonneg_left h1m_hi hεpos.le]
      have hrew : 2 * (ε * Real.sqrt (1 - ε ^ 2)) * sN2 - 2 * Real.sqrt (eigDisc ε) * sN2 =
          2 * (ε * Real.sqrt (1 - ε ^ 2) - Real.sqrt (eigDisc ε)) * sN2 := by ring
      rw [hrew, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg hsN2_nn]
      calc
        2 * |ε * Real.sqrt (1 - ε ^ 2) - Real.sqrt (eigDisc ε)| * sN2
          ≤ 2 * (2 * ε ^ 3) * sN2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_d (by norm_num)) hsN2_nn
        _ = 4 * ε ^ 2 * (ε * sN2) := by ring
        _ ≤ 4 * ε ^ 2 * 2 := mul_le_mul_of_nonneg_left hε_sN2_le (by positivity)
        _ ≤ 8 * ε := by nlinarith
    have hnum : 2 * Real.sqrt (eigDisc ε) * |(vPlusVec N 2).im - sN2| ≤ 20 * ε := by
      rw [← abs_of_pos hd_pos, ← abs_mul, h2im]
      linarith [abs_add_le
        (eigZero ε * (vZeroVec N 2).re + eigSum ε * (vPlusVec N 2).re)
        (Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2)) * sN - 2 * Real.sqrt (eigDisc ε) * sN2),
        abs_add_le (eigZero ε * (vZeroVec N 2).re) (eigSum ε * (vPlusVec N 2).re)]
    have him2 : |(vPlusVec N 2).im - sN2| ≤ 30 := by
      have h2 := (mul_le_mul_of_nonneg_right hd_lb2 (abs_nonneg _)).trans hnum
      exact le_of_mul_le_mul_left (by linarith : (2 / 3 * ε) * |(vPlusVec N 2).im - sN2| ≤
        (2 / 3 * ε) * 30) (by positivity)
    simp only [vPlusLead_two, Complex.sub_re, Complex.I_mul_re, Complex.ofReal_im,
      neg_zero, sub_zero, Complex.sub_im, Complex.I_mul_im, Complex.ofReal_re] at htri ⊢
    dsimp only [sN2] at him2
    linarith

/-- Leading approximation `‖vPlusVec N i - vPlusLead N i‖ ≤ 35` and exact $0+1$ sum expansion
of `vPlusVec N` for all $N \ge 4$. -/
theorem vPlusVec_bounds {N : ℕ} (hN : 4 ≤ N) :
    (∀ i : Fin 3, ‖vPlusVec N i - vPlusLead N i‖ ≤ 35) ∧
      |(vPlusVec N 0 + vPlusVec N 1).re - eps N / (2 * Real.sqrt 2)| ≤
        6 * (eps N) ^ 3 ∧
      |(vPlusVec N 0 + vPlusVec N 1).im - 1 / Real.sqrt 2| ≤
        80 * (eps N) ^ 2 := by
  set ε : ℝ := eps N
  obtain ⟨hεpos, hε0, hε1⟩ := eps_bounds_of_four_le hN
  obtain ⟨_, hv0_norm, hv0_sum⟩ := vZeroVec_bounds hN
  have hv0_re_abs : ∀ j : Fin 3, |(vZeroVec N j).re| ≤ 6 * ε := fun j ↦
    (Complex.abs_re_le_norm _).trans (hv0_norm j)
  obtain ⟨ht0_0, ht1_0⟩ := vPlusVec_t0_t1_eq hN 0
  obtain ⟨ht0_1, ht1_1⟩ := vPlusVec_t0_t1_eq hN 1
  have h01_t0 : 0 = ((vZeroVec N 0).re + (vZeroVec N 1).re) +
      2 * ((vPlusVec N 0).re + (vPlusVec N 1).re) := by
    rw [alphaInf_zero] at ht0_0
    rw [alphaInf_one] at ht0_1
    linarith
  refine ⟨vPlusVec_entry_approx hN, ?_, ?_⟩
  · have hsum_re : (vPlusVec N 0 + vPlusVec N 1).re =
        -(((vZeroVec N 0).re + (vZeroVec N 1).re) / 2) := by
      simp only [Complex.add_re]; linarith
    have heq : (vPlusVec N 0 + vPlusVec N 1).re - ε / (2 * Real.sqrt 2) =
        -(((vZeroVec N 0).re + (vZeroVec N 1).re - (-(ε / Real.sqrt 2))) / 2) := by
      rw [hsum_re]; ring
    rw [heq, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hv0_sum]
  · have hm1 := TMat_mulVec_alphaInf (N := N) (by omega)
    have h_t1_sum : (TMat (eps N) *ᵥ alphaInf N) 0 + (TMat (eps N) *ᵥ alphaInf N) 1 = 0 := by
      rw [hm1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    set S0 : ℝ := (vZeroVec N 0).re + (vZeroVec N 1).re
    have h2im_sum : 2 * Real.sqrt (eigDisc ε) * (vPlusVec N 0 + vPlusVec N 1).im =
        (eigZero ε - eigSum ε / 2) * S0 := by
      simp only [Complex.add_im]
      dsimp only [ε, S0] at *
      linear_combination ht1_0 + ht1_1 - h_t1_sum - (eigSum (eps N) / 2) * h01_t0
    obtain ⟨_, hz_lo, hz_hi⟩ := eigZero_spec hε0 hε1
    obtain ⟨hs_lo, hs_hi, _, _⟩ := eigSum_bounds hε0 hε1
    have h6_le2 : ε ^ 6 ≤ ε ^ 2 := by
      have : ε ^ 6 = ε ^ 2 * (ε ^ 2) ^ 2 := by ring
      nlinarith [sq_nonneg (ε ^ 2)]
    have hcoeff_diff : |(eigZero ε - eigSum ε / 2) - (-2)| ≤ 2 * ε ^ 2 := by
      rw [abs_le]; constructor <;> linarith
    have hS0_abs : |S0| ≤ 12 * ε := by
      dsimp only [S0]
      linarith [abs_add_le (vZeroVec N 0).re (vZeroVec N 1).re, hv0_re_abs 0, hv0_re_abs 1]
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hd_bounds := sqrt_eigDisc_bounds hεpos hε1
    have hd_lb2 := two_sqrt_eigDisc_ge hεpos hε1
    have hd_pos : 0 < 2 * Real.sqrt (eigDisc ε) := by linarith
    have hnum_err : 2 * Real.sqrt (eigDisc ε) *
        |(vPlusVec N 0 + vPlusVec N 1).im - 1 / Real.sqrt 2| ≤ 52 * ε ^ 3 := by
      rw [← abs_of_pos hd_pos, ← abs_mul]
      have hrew : 2 * Real.sqrt (eigDisc ε) *
          ((vPlusVec N 0 + vPlusVec N 1).im - 1 / Real.sqrt 2) =
          ((eigZero ε - eigSum ε / 2) - (-2)) * S0 +
            (-2) * (S0 - (-(ε / Real.sqrt 2))) -
            2 * (Real.sqrt (eigDisc ε) - ε) / Real.sqrt 2 := by
        have hs2_ne : Real.sqrt 2 ≠ 0 := hsq2_pos.ne'
        have hmul_sub : 2 * Real.sqrt (eigDisc ε) *
            ((vPlusVec N 0 + vPlusVec N 1).im - 1 / Real.sqrt 2) =
            2 * Real.sqrt (eigDisc ε) * (vPlusVec N 0 + vPlusVec N 1).im -
              2 * Real.sqrt (eigDisc ε) / Real.sqrt 2 := by ring
        rw [hmul_sub, h2im_sum]
        field_simp
        ring
      have hp1 : |((eigZero ε - eigSum ε / 2) - (-2)) * S0| ≤ 24 * ε ^ 3 := by
        rw [abs_mul]
        calc
          |(eigZero ε - eigSum ε / 2) - (-2)| * |S0| ≤ (2 * ε ^ 2) * (12 * ε) :=
            mul_le_mul hcoeff_diff hS0_abs (abs_nonneg _) (by positivity)
          _ = 24 * ε ^ 3 := by ring
      have hp2 : |(-2) * (S0 - (-(ε / Real.sqrt 2)))| ≤ 24 * ε ^ 3 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [hv0_sum]
      have hd_err : |Real.sqrt (eigDisc ε) - ε| ≤ 2 * ε ^ 3 := by
        rw [abs_le]; constructor <;> linarith [hd_bounds.1, hd_bounds.2, pow_pos hεpos 3]
      have hp3 : |2 * (Real.sqrt (eigDisc ε) - ε) / Real.sqrt 2| ≤ 4 * ε ^ 3 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hsq2_pos,
          div_le_iff₀ hsq2_pos]
        nlinarith
      rw [hrew]
      linarith [abs_sub
        (((eigZero ε - eigSum ε / 2) - (-2)) * S0 + (-2) * (S0 - (-(ε / Real.sqrt 2))))
        (2 * (Real.sqrt (eigDisc ε) - ε) / Real.sqrt 2),
        abs_add_le (((eigZero ε - eigSum ε / 2) - (-2)) * S0)
          ((-2) * (S0 - (-(ε / Real.sqrt 2))))]
    have h2 := (mul_le_mul_of_nonneg_right hd_lb2 (abs_nonneg _)).trans hnum_err
    have h3 : ((2 / 3) * ε) * |(vPlusVec N 0 + vPlusVec N 1).im - 1 / Real.sqrt 2| ≤
        ((2 / 3) * ε) * (80 * ε ^ 2) := by
      nlinarith [pow_pos hεpos 3]
    exact le_of_mul_le_mul_left h3 (by positivity)

end

end Papers.arxiv_2207_10633
