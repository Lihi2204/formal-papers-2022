/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Haichuan Ding, Shaodan Ma,
   Kam-Weng Tam, "Analysis of HARQ-IR over Time-Correlated Rayleigh Fading Channels",
   arXiv:2209.14767 (v1), https://arxiv.org/abs/2209.14767. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14767.ChannelModel
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Orthogonal Polynomial Fitting, KKT Optimality, and Minimal MSE

Formalizes Section III-B (`\ref{eqn_dirac_def}`–`\ref{eqn:eta_exp}`), Appendix B
(`\ref{app:proof_inver_A}`, Eq. `\ref{eqn:quad_form}`), Property 1 and Appendix C (`\ref{pro:irr}`,
`\ref{app:proof_irre_to_pn}`), and Section III-C-2
(`\ref{eqn:mse_det}`–`\ref{eqn:impro_orth_polys}`)
of *Analysis of HARQ-IR over Time-Correlated Rayleigh Fading Channels* (`arXiv:2209.14767v1`,
`gamma_based_approximation.tex`).

## Main declarations

* `HasPositivePolyWeight`, `IsOrthoPolyBasisOn`, `isOrthoPolyBasisOn_withDensity`:
  admissible weights on `(0, ∞)` and orthogonal polynomial bases.
* `gramMatrixA`, `rhsB`, `normD`, `quadFitObj`, `mseObj`, `vec_b_rew1`, `mseObj_eq_quadFitObj_add`:
  Gram matrix `A`, moment vector `b`, normalization `d`, and `L²(φ)` MSE decomposition.
* `quadForm_gramMatrixA_eq`, `gramMatrixA_posDef`, `gramMatrixA_det_pos`, `gramMatrixA_invertible`:
  positive definiteness and invertibility of `A` (Appendix B).
* `kktMultiplier`, `kktOptimalEta`, `kktOptimalEta_satisfies_kkt`, `eq_kktOptimalEta_of_kkt`,
  `quadFitObj_kktOptimalEta_le`, `mseObj_kktOptimalEta_le`, `optimalPoly_unique_and_minMSE_eq`:
  KKT optimality and Property 1 (basis and measure independence).
* `gramMatrixA_eq_diagonal`, `normD_eq_basisZero`, `kktMultiplier_eq_zero`, `kktOptimalEta_eq`,
  `normSq_eq_double_sum`, `monicRecAlpha_eq_double_sum`, `monicRecBeta_succ_eq_double_sum`,
  `coeff_succ_orthPoly_eq`, `minMSE`, `minMSE_eq`, `minMSE_antitone`, `mseReduction`,
  `mseReduction_eq`: diagonalization under `dμ = φ dx`, recurrence formulas, and minimal MSE.

## Formalization notes

* Eq. `\ref{eqn:def_mtr_A}` (`gamma_based_approximation.tex:225`) prints `(-∞, ∞)` in entry
  `(0, 0)` while remaining entries and Eqs. `\ref{eqn:lag_fun}`, `\ref{eqn:quad_form}` use `(0, ∞)`;
  `gramMatrixA` uses `Set.Ioi (0 : ℝ)` uniformly (`φ` is supported on `[0, ∞)`).
* Eq. `\ref{eqn:vec_b_rew1}` (`gamma_based_approximation.tex:316`) misprints `C_{0,k}` for
  `C_{1,k}` in the second entry (cf. `\ref{eqn:eta_exp}`); `vec_b_rew1` uses `(P n.1).coeff k`.
* Eq. `\ref{eqn:det_varsigma}` (`gamma_based_approximation.tex:330`) misprints
  `(C_{0,0} M(0) D_0 - 1) / D_0` for `2 (bᵀ A⁻¹ d - 1) / (dᵀ A⁻¹ d) = 2 (C_{0,0} M(0) - D_0)`;
  both equal `0` when `C_{0,0} = M(0) = D_0 = 1` (`kktMultiplier_eq_zero`).
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2209_14767

/-! ### 1. Positive Polynomial Weights and Orthogonal Polynomial Bases -/

section WeightsAndBases

/-- Admissible weight `φ` on `(0, ∞)`: nonnegative, normalized to mass `1`, finite moments,
and strictly positive on squared nonzero polynomials. -/
def HasPositivePolyWeight (φ : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ φ x) ∧ (∫ x in Set.Ioi (0 : ℝ), φ x = 1) ∧
  (∀ k : ℕ, IntegrableOn (fun x ↦ x ^ k * φ x) (Set.Ioi 0)) ∧
  (∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ x in Set.Ioi (0 : ℝ), (Q.eval x) ^ 2 * φ x)

/-- Definitional unfolding of `HasPositivePolyWeight`. -/
theorem hasPositivePolyWeight_def (φ : ℝ → ℝ) : HasPositivePolyWeight φ =
    ((∀ x, 0 ≤ φ x) ∧ (∫ x in Set.Ioi (0 : ℝ), φ x = 1) ∧
      (∀ k : ℕ, IntegrableOn (fun x ↦ x ^ k * φ x) (Set.Ioi 0)) ∧
      (∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ x in Set.Ioi (0 : ℝ), (Q.eval x) ^ 2 * φ x)) := by rfl

/-- Logical equivalence unfolding `HasPositivePolyWeight`. -/
@[simp, grind =]
theorem hasPositivePolyWeight_iff (φ : ℝ → ℝ) : HasPositivePolyWeight φ ↔
    (∀ x, 0 ≤ φ x) ∧ (∫ x in Set.Ioi (0 : ℝ), φ x = 1) ∧
      (∀ k : ℕ, IntegrableOn (fun x ↦ x ^ k * φ x) (Set.Ioi 0)) ∧
      (∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ x in Set.Ioi (0 : ℝ), (Q.eval x) ^ 2 * φ x) := by rfl

namespace HasPositivePolyWeight
variable {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ)
include hφ

/-- Pointwise nonnegativity of an admissible polynomial weight. -/
theorem nonneg (x : ℝ) : 0 ≤ φ x := (hasPositivePolyWeight_iff φ |>.mp hφ).1 x
/-- Unit mass normalization `∫ x in Ioi 0, φ x = 1`. -/
theorem integral_eq_one : ∫ x in Set.Ioi (0 : ℝ), φ x = 1 :=
  (hasPositivePolyWeight_iff φ |>.mp hφ).2.1
/-- Integrability of `x ^ k * φ x` on `Set.Ioi 0` for every `k : ℕ`. -/
theorem integrableOn_pow_mul (k : ℕ) : IntegrableOn (fun x ↦ x ^ k * φ x) (Set.Ioi 0) :=
  (hasPositivePolyWeight_iff φ |>.mp hφ).2.2.1 k
/-- Strict positivity of `∫ x in Ioi 0, (Q.eval x) ^ 2 * φ x` for nonzero `Q : ℝ[X]`. -/
theorem integral_sq_mul_pos {Q : ℝ[X]} (hQ : Q ≠ 0) :
    0 < ∫ x in Set.Ioi (0 : ℝ), (Q.eval x) ^ 2 * φ x :=
  (hasPositivePolyWeight_iff φ |>.mp hφ).2.2.2 Q hQ

/-- Integrability of `φ x * Q.eval x` on `Set.Ioi 0` for every polynomial `Q`. -/
theorem integrableOn_mul_eval (Q : ℝ[X]) :
    IntegrableOn (fun x ↦ φ x * Q.eval x) (Set.Ioi 0) := by
  rw [show (fun x ↦ φ x * Q.eval x) = fun x ↦ ∑ k ∈ Finset.range (Q.natDegree + 1),
      Q.coeff k * (x ^ k * φ x) by
    ext x; rw [Q.eval_eq_sum_range, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hφ.integrableOn_pow_mul k).const_mul _

/-- Integrability of `φ x * Q.eval x * R.eval x` on `Set.Ioi 0` for any `Q, R`. -/
theorem integrableOn_mul_eval_mul_eval (Q R : ℝ[X]) :
    IntegrableOn (fun x ↦ φ x * Q.eval x * R.eval x) (Set.Ioi 0) := by
  rw [show (fun x ↦ φ x * Q.eval x * R.eval x) = fun x ↦ φ x * (Q * R).eval x by
    ext x; simp only [eval_mul]; ring]
  exact hφ.integrableOn_mul_eval (Q * R)

/-- Strict positivity of `∫ x in Ioi 0, φ x * (Q.eval x) ^ 2` for nonzero `Q : ℝ[X]`. -/
theorem integral_mul_eval_sq_pos {Q : ℝ[X]} (hQ : Q ≠ 0) :
    0 < ∫ x in Set.Ioi (0 : ℝ), φ x * (Q.eval x) ^ 2 := by
  rw [show (fun x ↦ φ x * (Q.eval x) ^ 2) = fun x ↦ (Q.eval x) ^ 2 * φ x by ext x; ring]
  exact hφ.integral_sq_mul_pos hQ

end HasPositivePolyWeight

/-- Monic orthogonal polynomial basis `P 0, …, P N` on `(ℝ, μ)` with squared norms `D > 0`. -/
def IsOrthoPolyBasisOn (μ : Measure ℝ) (N : ℕ) (P : ℕ → ℝ[X]) (D : ℕ → ℝ) : Prop :=
  (∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n) ∧
  (∀ m ≤ N, ∀ n ≤ N, Integrable (fun x ↦ (P m).eval x * (P n).eval x) μ) ∧
  (∀ n ≤ N, 0 < D n) ∧
  (∀ m ≤ N, ∀ n ≤ N, ∫ x, (P m).eval x * (P n).eval x ∂μ = if m = n then D n else 0)

/-- Definitional unfolding of `IsOrthoPolyBasisOn`. -/
theorem isOrthoPolyBasisOn_def (μ : Measure ℝ) (N : ℕ) (P : ℕ → ℝ[X]) (D : ℕ → ℝ) :
    IsOrthoPolyBasisOn μ N P D =
      ((∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n) ∧
        (∀ m ≤ N, ∀ n ≤ N, Integrable (fun x ↦ (P m).eval x * (P n).eval x) μ) ∧
        (∀ n ≤ N, 0 < D n) ∧ (∀ m ≤ N, ∀ n ≤ N,
          ∫ x, (P m).eval x * (P n).eval x ∂μ = if m = n then D n else 0)) := by rfl

/-- Logical equivalence unfolding `IsOrthoPolyBasisOn`. -/
@[simp, grind =]
theorem isOrthoPolyBasisOn_iff (μ : Measure ℝ) (N : ℕ) (P : ℕ → ℝ[X]) (D : ℕ → ℝ) :
    IsOrthoPolyBasisOn μ N P D ↔
      (∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n) ∧
        (∀ m ≤ N, ∀ n ≤ N, Integrable (fun x ↦ (P m).eval x * (P n).eval x) μ) ∧
        (∀ n ≤ N, 0 < D n) ∧ (∀ m ≤ N, ∀ n ≤ N,
          ∫ x, (P m).eval x * (P n).eval x ∂μ = if m = n then D n else 0) := by rfl

/-- Bridge from `Polynomial.IsMonicOrthogonalOn (Set.Ioi 0) φ P D` to `IsOrthoPolyBasisOn`
for the weighted density measure on `(0, ∞)`. -/
theorem isOrthoPolyBasisOn_withDensity {φ : ℝ → ℝ} {P : ℕ → ℝ[X]} {D : ℕ → ℝ} (N : ℕ)
    (hφ_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ φ x)
    (hO : Polynomial.IsMonicOrthogonalOn (Set.Ioi 0) φ P D) :
    IsOrthoPolyBasisOn
      (volume.withDensity (fun x ↦ ENNReal.ofReal (if 0 < x then φ x else 0))) N P D := by
  let w : ℝ → ℝ := fun x ↦ if 0 < x then φ x else 0
  let ρ : ℝ → ENNReal := fun x ↦ ENNReal.ofReal (w x)
  have hw_int : Integrable w volume := by
    rw [show w = (Set.Ioi (0 : ℝ)).indicator φ by ext x; simp [w, Set.indicator, Set.mem_Ioi]]
    refine (integrable_indicator_iff measurableSet_Ioi).mpr ?_
    have h0 := hO.integrable 0 0; rw [hO.poly_zero_eq_one] at h0
    simpa only [eval_one, one_mul] using h0
  have hρ_ae : AEMeasurable ρ volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hw_int.aestronglyMeasurable.aemeasurable
  have hρ_top : ∀ᵐ x ∂volume, ρ x < ⊤ := Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hsmul : ∀ m n, (fun x ↦ (ρ x).toReal • ((P m).eval x * (P n).eval x)) =
      (Set.Ioi (0 : ℝ)).indicator (fun x ↦ (P m).eval x * (P n).eval x * φ x) := fun m n ↦ by
    ext x; rw [smul_eq_mul]
    by_cases hx : 0 < x <;> simp [ρ, w, hx, hφ_nn x, Set.indicator, Set.mem_Ioi, mul_comm]
  refine ⟨fun n _ ↦ ⟨hO.monic n, hO.natDegree n⟩, fun m _ n _ ↦ ?_, fun n _ ↦ hO.normSq_pos n,
    fun m _ n _ ↦ ?_⟩
  · rw [integrable_withDensity_iff_integrable_smul₀' hρ_ae hρ_top, hsmul,
      integrable_indicator_iff measurableSet_Ioi]; exact hO.integrable m n
  · rw [integral_withDensity_eq_integral_toReal_smul₀ hρ_ae hρ_top, hsmul,
      MeasureTheory.integral_indicator measurableSet_Ioi]; exact hO.ortho m n

private lemma sum_smul_poly_eq_zero_iff {P : ℕ → ℝ[X]} {N : ℕ}
    (hP : ∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n) (u : Fin (N + 1) → ℝ) :
    (∑ i : Fin (N + 1), u i • P i.1 = 0) ↔ u = 0 := by
  refine ⟨fun hsum ↦ ?_, fun hu ↦ by simp [hu]⟩; by_contra hu
  let S := Finset.univ.filter fun i : Fin (N + 1) ↦ u i ≠ 0
  have hne : S.Nonempty :=
    let ⟨i, hi⟩ := Function.ne_iff.mp hu; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let k := S.max' hne
  have huk : u k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  have hcoeff := congrArg (fun Q : ℝ[X] ↦ Q.coeff k.1) hsum
  simp only [finsetSum_coeff, smul_eq_C_mul, coeff_C_mul, coeff_zero] at hcoeff
  have hsingle : ∑ i : Fin (N + 1), u i * (P i.1).coeff k.1 = u k * (P k.1).coeff k.1 := by
    refine Finset.sum_eq_single k (fun i _ hik ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ k) hk)
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · rw [coeff_eq_zero_of_natDegree_lt
        (by rw [(hP i.1 (Nat.le_of_lt_succ i.2)).2]; exact hlt), mul_zero]
    · have hi0 : u i = 0 := by
        by_contra hiu; exact absurd (Finset.le_max' S i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiu⟩)) (not_le.mpr hgt)
      rw [hi0, zero_mul]
  have hPk1 : (P k.1).coeff k.1 = 1 := by
    have hlc := (hP k.1 (Nat.le_of_lt_succ k.2)).1.coeff_natDegree
    rwa [(hP k.1 (Nat.le_of_lt_succ k.2)).2] at hlc
  rw [hsingle, hPk1, mul_one] at hcoeff; exact huk hcoeff

private lemma exists_coords_of_natDegree_le {P : ℕ → ℝ[X]} {N : ℕ}
    (hP : ∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n) (Q : ℝ[X]) (hQ : Q.natDegree ≤ N) :
    ∃ c : Fin (N + 1) → ℝ, Q = ∑ i : Fin (N + 1), c i • P i.1 := by
  suffices h : ∀ d ≤ N, ∀ R : ℝ[X], R.natDegree ≤ d →
      ∃ c : ℕ → ℝ, R = ∑ j ∈ Finset.range (d + 1), c j • P j by
    obtain ⟨c, hc⟩ := h N le_rfl Q hQ
    exact ⟨fun i ↦ c i.1, by rw [hc, ← Fin.sum_univ_eq_sum_range (fun j ↦ c j • P j)]⟩
  intro d; induction d with
  | zero =>
    intro _ R hR
    have hP0 := eq_one_of_monic_natDegree_zero (hP 0 (Nat.zero_le _)).1 (hP 0 (Nat.zero_le _)).2
    exact ⟨fun _ ↦ R.coeff 0, by rw [Finset.sum_range_one, hP0, smul_eq_C_mul, mul_one,
      ← eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hR)]⟩
  | succ d ih =>
    intro hdN R hR; let a := R.coeff (d + 1); let R' := R - a • P (d + 1)
    have hR' : R'.natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]; intro k hk
      simp only [R', coeff_sub, smul_eq_C_mul, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hlt
      · have hP1 : (P (d + 1)).coeff (d + 1) = 1 := by
          have hlc := (hP (d + 1) hdN).1.coeff_natDegree; rwa [(hP (d + 1) hdN).2] at hlc
        simp [a, hP1]
      · simp [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR hlt),
          coeff_eq_zero_of_natDegree_lt (by rw [(hP (d + 1) hdN).2]; exact hlt)]
    obtain ⟨c', hc'⟩ := ih (Nat.le_of_succ_le hdN) R' hR'
    refine ⟨fun j ↦ if j = d + 1 then a else c' j, ?_⟩
    rw [Finset.sum_range_succ]; simp only [↓reduceIte]
    have hsub : ∑ j ∈ Finset.range (d + 1), (if j = d + 1 then a else c' j) • P j = R' := by
      rw [hc']
      exact Finset.sum_congr rfl fun j hj ↦ by simp [Nat.ne_of_lt (Finset.mem_range.mp hj)]
    rw [hsub]; simp [R']

end WeightsAndBases

/-! ### 2. Fitting Matrix `A`, Vectors `b`, `d`, and Objectives -/

section MatrixAndObjectives

/-- Gram matrix `A_{i,j} = ∫_0^∞ φ(x) P_i(x) P_j(x) dx` of dimension `(N + 1) × (N + 1)`. -/
def gramMatrixA (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ ∫ x in Set.Ioi (0 : ℝ), φ x * (P i.1).eval x * (P j.1).eval x

/-- Definitional unfolding of `gramMatrixA`. -/
theorem gramMatrixA_def (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (N : ℕ) : gramMatrixA φ P N =
    Matrix.of fun i j ↦
      ∫ x in Set.Ioi (0 : ℝ), φ x * (P i.1).eval x * (P j.1).eval x := by rfl

/-- Entrywise evaluation of `gramMatrixA`. -/
@[simp, grind =]
theorem gramMatrixA_apply (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (N : ℕ) (i j : Fin (N + 1)) :
    gramMatrixA φ P N i j =
      ∫ x in Set.Ioi (0 : ℝ), φ x * (P i.1).eval x * (P j.1).eval x := by rfl

/-- `gramMatrixA φ P N` is symmetric. -/
theorem gramMatrixA_isSymm (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (N : ℕ) : (gramMatrixA φ P N).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, gramMatrixA_apply]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- `gramMatrixA φ P N` is Hermitian over `ℝ`. -/
theorem gramMatrixA_isHermitian (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (N : ℕ) :
    (gramMatrixA φ P N).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (gramMatrixA_isSymm φ P N)

/-- Moment-projection vector `b_i = ∑_{k ≤ deg P_i} C_{i,k} M(k)`. -/
def rhsB (M : ℕ → ℝ) (P : ℕ → ℝ[X]) (N : ℕ) : Fin (N + 1) → ℝ :=
  fun i ↦ ∑ k ∈ Finset.range ((P i.1).natDegree + 1), (P i.1).coeff k * M k

/-- Definitional unfolding of `rhsB`. -/
theorem rhsB_def (M : ℕ → ℝ) (P : ℕ → ℝ[X]) (N : ℕ) : rhsB M P N =
    fun i ↦ ∑ k ∈ Finset.range ((P i.1).natDegree + 1), (P i.1).coeff k * M k := by rfl

/-- Coordinate evaluation of `rhsB`. -/
@[simp, grind =]
theorem rhsB_apply (M : ℕ → ℝ) (P : ℕ → ℝ[X]) (N : ℕ) (i : Fin (N + 1)) :
    rhsB M P N i = ∑ k ∈ Finset.range ((P i.1).natDegree + 1), (P i.1).coeff k * M k := by rfl

/-- Coefficient expansion of `rhsB M P N n` up to `n` when `(P n.1).natDegree ≤ n.1`. -/
theorem vec_b_rew1 {M : ℕ → ℝ} {P : ℕ → ℝ[X]} {N : ℕ} (n : Fin (N + 1))
    (hdeg : (P n.1).natDegree ≤ n.1) :
    rhsB M P N n = ∑ k ∈ Finset.range (n.1 + 1), (P n.1).coeff k * M k := by
  rw [rhsB_apply]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun k _ hkn ↦ ?_
  rw [Finset.mem_range, not_lt] at hkn; rw [coeff_eq_zero_of_natDegree_lt hkn, zero_mul]

/-- Integral representation `rhsB M P N i = ∫_0^∞ f(x) P_i(x) dx` when `f` has moments `M`. -/
theorem rhsB_eq_integral {f : ℝ → ℝ} {M : ℕ → ℝ} {P : ℕ → ℝ[X]} {N : ℕ} (i : Fin (N + 1))
    (hf_int : ∀ k ≤ (P i.1).natDegree, IntegrableOn (fun x ↦ x ^ k * f x) (Set.Ioi 0))
    (hM_eq : ∀ k ≤ (P i.1).natDegree, M k = ∫ x in Set.Ioi (0 : ℝ), x ^ k * f x) :
    rhsB M P N i = ∫ x in Set.Ioi (0 : ℝ), f x * (P i.1).eval x := by
  rw [show (fun x ↦ f x * (P i.1).eval x) = fun x ↦
      ∑ k ∈ Finset.range ((P i.1).natDegree + 1), (P i.1).coeff k * (x ^ k * f x) by
    ext x; rw [(P i.1).eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    MeasureTheory.integral_finsetSum _ fun k hk ↦
      (hf_int k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).const_mul _, rhsB_apply]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [MeasureTheory.integral_const_mul, hM_eq k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Normalization vector `d_i = ∫_0^∞ φ(x) P_i(x) dx`. -/
def normD (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (N : ℕ) : Fin (N + 1) → ℝ :=
  fun i ↦ ∫ x in Set.Ioi (0 : ℝ), φ x * (P i.1).eval x

/-- Definitional unfolding of `normD`. -/
theorem normD_def (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (N : ℕ) :
    normD φ P N = fun i ↦ ∫ x in Set.Ioi (0 : ℝ), φ x * (P i.1).eval x := by rfl

/-- Coordinate evaluation of `normD`. -/
@[simp, grind =]
theorem normD_apply (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (N : ℕ) (i : Fin (N + 1)) :
    normD φ P N i = ∫ x in Set.Ioi (0 : ℝ), φ x * (P i.1).eval x := by rfl

/-- Under unit normalization `∫_0^∞ φ(x) dx = 1` and `P_0 = 1`, `d_0 = 1`. -/
theorem normD_zero_eq_one {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]} (N : ℕ)
    (hP0 : (P 0).Monic ∧ (P 0).natDegree = 0) : normD φ P N 0 = 1 := by
  simp [normD_apply, eq_one_of_monic_natDegree_zero hP0.1 hP0.2, hφ.integral_eq_one]

/-- Nonvanishing `normD φ P N ≠ 0` whenever `HasPositivePolyWeight φ` and `P_0 = 1`. -/
theorem normD_ne_zero {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]} (N : ℕ)
    (hP0 : (P 0).Monic ∧ (P 0).natDegree = 0) : normD φ P N ≠ 0 := fun h0 ↦
  one_ne_zero (by have h := congrFun h0 0; rwa [normD_zero_eq_one hφ N hP0] at h)

/-- Normalization integral identity `∫_0^∞ φ(x) (∑ η_i P_i(x)) dx = η ⬝ᵥ normD φ P N`. -/
theorem integral_mul_sum_eval_eq_dot_normD {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ)
    (P : ℕ → ℝ[X]) (N : ℕ) (η : Fin (N + 1) → ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), φ x * (∑ i : Fin (N + 1), η i * (P i.1).eval x) =
      η ⬝ᵥ normD φ P N := by
  rw [show (fun x ↦ φ x * ∑ i : Fin (N + 1), η i * (P i.1).eval x) =
      fun x ↦ ∑ i : Fin (N + 1), η i * (φ x * (P i.1).eval x) by
    ext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    MeasureTheory.integral_finsetSum _ fun i _ ↦ (hφ.integrableOn_mul_eval (P i.1)).const_mul _]
  simp only [dotProduct, normD_apply, MeasureTheory.integral_const_mul]

/-- Quadratic fitting objective `ηᵀ A η - 2 ηᵀ b`. -/
def quadFitObj (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (M : ℕ → ℝ) (N : ℕ) (η : Fin (N + 1) → ℝ) : ℝ :=
  η ⬝ᵥ (gramMatrixA φ P N *ᵥ η) - 2 * (η ⬝ᵥ rhsB M P N)

/-- Definitional unfolding of `quadFitObj`. -/
theorem quadFitObj_def (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (M : ℕ → ℝ) (N : ℕ)
    (η : Fin (N + 1) → ℝ) :
    quadFitObj φ P M N η = η ⬝ᵥ (gramMatrixA φ P N *ᵥ η) - 2 * (η ⬝ᵥ rhsB M P N) := by rfl

/-- Mean square error objective `∫_0^∞ φ(x) (∑_{i=0}^N η_i P_i(x) - ψ(x))² dx`. -/
def mseObj (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (ψ : ℝ → ℝ) (N : ℕ) (η : Fin (N + 1) → ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), φ x * (∑ i : Fin (N + 1), η i * (P i.1).eval x - ψ x) ^ 2

/-- Definitional unfolding of `mseObj`. -/
theorem mseObj_def (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (ψ : ℝ → ℝ) (N : ℕ) (η : Fin (N + 1) → ℝ) :
    mseObj φ P ψ N η = ∫ x in Set.Ioi (0 : ℝ),
      φ x * (∑ i : Fin (N + 1), η i * (P i.1).eval x - ψ x) ^ 2 := by rfl

/-- Nonnegativity of `mseObj` whenever `φ` is nonnegative. -/
theorem mseObj_nonneg {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) (P : ℕ → ℝ[X])
    (ψ : ℝ → ℝ) (N : ℕ) (η : Fin (N + 1) → ℝ) : 0 ≤ mseObj φ P ψ N η :=
  MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun x _ ↦
    mul_nonneg (hφ.nonneg x) (sq_nonneg _)

/-- Quadratic-form identity `uᵀ A u = ∫_0^∞ φ(x) (∑_{i=0}^N u_i P_i(x))² dx`. -/
theorem quadForm_gramMatrixA_eq {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) (P : ℕ → ℝ[X])
    (N : ℕ) (u : Fin (N + 1) → ℝ) : u ⬝ᵥ (gramMatrixA φ P N *ᵥ u) =
      ∫ x in Set.Ioi (0 : ℝ), φ x * (∑ i : Fin (N + 1), u i * (P i.1).eval x) ^ 2 := by
  rw [show (fun x ↦ φ x * (∑ i : Fin (N + 1), u i * (P i.1).eval x) ^ 2) =
      fun x ↦ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (u i * u j) * (φ x * (P i.1).eval x * (P j.1).eval x) by
    ext x; simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    MeasureTheory.integral_finsetSum _ fun i _ ↦ MeasureTheory.integrable_finsetSum _ fun j _ ↦
      (hφ.integrableOn_mul_eval_mul_eval (P i.1) (P j.1)).const_mul _]
  simp_rw [MeasureTheory.integral_finsetSum _ fun j _ ↦
    (hφ.integrableOn_mul_eval_mul_eval (P _) (P _)).const_mul _, MeasureTheory.integral_const_mul]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, gramMatrixA_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact MSE decomposition `mseObj φ P ψ N η = quadFitObj φ P M N η + ∫_0^∞ φ(x) ψ(x)² dx`. -/
theorem mseObj_eq_quadFitObj_add {φ ψ : ℝ → ℝ} {P : ℕ → ℝ[X]} {M : ℕ → ℝ} {N : ℕ}
    (hφ : HasPositivePolyWeight φ)
    (hM_int : ∀ k : ℕ, IntegrableOn (fun x ↦ x ^ k * (φ x * ψ x)) (Set.Ioi 0))
    (hM_eq : ∀ k : ℕ, M k = ∫ x in Set.Ioi (0 : ℝ), x ^ k * (φ x * ψ x))
    (hψ2 : IntegrableOn (fun x ↦ φ x * ψ x ^ 2) (Set.Ioi 0)) (η : Fin (N + 1) → ℝ) :
    mseObj φ P ψ N η = quadFitObj φ P M N η + ∫ x in Set.Ioi (0 : ℝ), φ x * ψ x ^ 2 := by
  let Q : ℝ[X] := ∑ i : Fin (N + 1), η i • P i.1
  have hQ_eval : ∀ x, Q.eval x = ∑ i : Fin (N + 1), η i * (P i.1).eval x := fun x ↦ by
    simp [Q, eval_finsetSum, smul_eq_C_mul]
  have h1 : IntegrableOn (fun x ↦ φ x * (Q.eval x) ^ 2) (Set.Ioi 0) := by
    rw [show (fun x ↦ φ x * (Q.eval x) ^ 2) = fun x ↦ φ x * Q.eval x * Q.eval x by ext x; ring]
    exact hφ.integrableOn_mul_eval_mul_eval Q Q
  have h2_each : ∀ i : Fin (N + 1),
      IntegrableOn (fun x ↦ η i * (φ x * ψ x * (P i.1).eval x)) (Set.Ioi 0) := fun i ↦ by
    have hfi : IntegrableOn (fun x ↦ φ x * ψ x * (P i.1).eval x) (Set.Ioi 0) := by
      rw [show (fun x ↦ φ x * ψ x * (P i.1).eval x) = fun x ↦
          ∑ k ∈ Finset.range ((P i.1).natDegree + 1), (P i.1).coeff k * (x ^ k * (φ x * ψ x)) by
        ext x; rw [(P i.1).eval_eq_sum_range, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hM_int k).const_mul _
    exact hfi.const_mul (η i)
  have hsum_eval : (fun x ↦ φ x * ψ x * Q.eval x) =
      fun x ↦ ∑ i : Fin (N + 1), η i * (φ x * ψ x * (P i.1).eval x) := by
    ext x; rw [hQ_eval x, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : IntegrableOn (fun x ↦ 2 * (φ x * ψ x * Q.eval x)) (Set.Ioi 0) := by
    rw [show (fun x ↦ 2 * (φ x * ψ x * Q.eval x)) = fun x ↦ 2 * ∑ i : Fin (N + 1),
      η i * (φ x * ψ x * (P i.1).eval x) by ext x; rw [congrFun hsum_eval x]]
    exact (MeasureTheory.integrable_finsetSum _ fun i _ ↦ h2_each i).const_mul 2
  have h12 : IntegrableOn (fun x ↦ φ x * (Q.eval x) ^ 2 - 2 * (φ x * ψ x * Q.eval x))
      (Set.Ioi 0) := h1.sub h2
  rw [mseObj_def, show (fun x ↦ φ x * (∑ i : Fin (N + 1), η i * (P i.1).eval x - ψ x) ^ 2) =
      fun x ↦ (φ x * (Q.eval x) ^ 2 - 2 * (φ x * ψ x * Q.eval x)) + φ x * ψ x ^ 2 by
    ext x; rw [← hQ_eval x]; ring,
    MeasureTheory.integral_add h12 hψ2, MeasureTheory.integral_sub h1 h2,
    MeasureTheory.integral_const_mul]
  have hint_Q2 : ∫ x in Set.Ioi (0 : ℝ), φ x * (Q.eval x) ^ 2 =
      η ⬝ᵥ (gramMatrixA φ P N *ᵥ η) := by
    simp_rw [hQ_eval]; exact (quadForm_gramMatrixA_eq hφ P N η).symm
  have hint_Qpsi : ∫ x in Set.Ioi (0 : ℝ), φ x * ψ x * Q.eval x = η ⬝ᵥ rhsB M P N := by
    rw [hsum_eval, MeasureTheory.integral_finsetSum _ fun i _ ↦ h2_each i]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [MeasureTheory.integral_const_mul,
        rhsB_eq_integral i (fun k _ ↦ hM_int k) (fun k _ ↦ hM_eq k)]
  rw [hint_Q2, hint_Qpsi, quadFitObj_def]

end MatrixAndObjectives

/-! ### 3. Positive Definiteness and Invertibility of `A` (Appendix B) -/

section MatrixInvertibility

/-- `gramMatrixA φ P N` is positive definite when `φ` is admissible and `P 0, …, P N` are
monic of degree `n`. -/
theorem gramMatrixA_posDef {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]} {N : ℕ}
    (hP : ∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n) : (gramMatrixA φ P N).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (gramMatrixA_isHermitian φ P N) fun u hu ↦ ?_
  let Q : ℝ[X] := ∑ i : Fin (N + 1), u i • P i.1
  have hQ : Q ≠ 0 := fun h0 ↦ hu ((sum_smul_poly_eq_zero_iff hP u).mp h0)
  have hQ_eval : ∀ x, Q.eval x = ∑ i : Fin (N + 1), u i * (P i.1).eval x := fun x ↦ by
    simp [Q, eval_finsetSum, smul_eq_C_mul]
  change 0 < u ⬝ᵥ (gramMatrixA φ P N *ᵥ u)
  rw [quadForm_gramMatrixA_eq hφ P N u]; simp_rw [← hQ_eval]; exact hφ.integral_mul_eval_sq_pos hQ

/-- Strict positivity of `det (gramMatrixA φ P N)`. -/
theorem gramMatrixA_det_pos {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]} {N : ℕ}
    (hP : ∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n) : 0 < (gramMatrixA φ P N).det :=
  (gramMatrixA_posDef hφ hP).det_pos

/-- Invertibility (`IsUnit`) of `gramMatrixA φ P N`. -/
theorem gramMatrixA_invertible {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]}
    {N : ℕ} (hP : ∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n) :
    IsUnit (gramMatrixA φ P N) := (gramMatrixA_posDef hφ hP).isUnit

/-- Right inverse identity `A * A⁻¹ = 1` for `gramMatrixA φ P N`. -/
theorem gramMatrixA_mul_inv {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]} {N : ℕ}
    (hP : ∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n) :
    gramMatrixA φ P N * (gramMatrixA φ P N)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ (gramMatrixA_det_pos hφ hP).ne')

/-- Left inverse identity `A⁻¹ * A = 1` for `gramMatrixA φ P N`. -/
theorem gramMatrixA_inv_mul {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]} {N : ℕ}
    (hP : ∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n) :
    (gramMatrixA φ P N)⁻¹ * gramMatrixA φ P N = 1 :=
  Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ (gramMatrixA_det_pos hφ hP).ne')

/-- The inverse `(gramMatrixA φ P N)⁻¹` is positive definite. -/
theorem gramMatrixA_inv_posDef {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]}
    {N : ℕ} (hP : ∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n) :
    (gramMatrixA φ P N)⁻¹.PosDef := (gramMatrixA_posDef hφ hP).inv

end MatrixInvertibility

/-! ### 4. KKT Optimality and Basis Invariance (Property 1) -/

section KKTOptimality

/-- Optimal Lagrange multiplier `ς = 2 (bᵀ A⁻¹ d - 1) / (dᵀ A⁻¹ d)`. -/
def kktMultiplier (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (M : ℕ → ℝ) (N : ℕ) : ℝ :=
  let A := gramMatrixA φ P N
  2 * (rhsB M P N ⬝ᵥ (A⁻¹ *ᵥ normD φ P N) - 1) / (normD φ P N ⬝ᵥ (A⁻¹ *ᵥ normD φ P N))

/-- Definitional unfolding of `kktMultiplier`. -/
theorem kktMultiplier_def (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (M : ℕ → ℝ) (N : ℕ) :
    kktMultiplier φ P M N =
      2 * (rhsB M P N ⬝ᵥ ((gramMatrixA φ P N)⁻¹ *ᵥ normD φ P N) - 1) /
        (normD φ P N ⬝ᵥ ((gramMatrixA φ P N)⁻¹ *ᵥ normD φ P N)) := by rfl

/-- Optimal polynomial coefficient vector `η = A⁻¹ (b - (ς / 2) d)`. -/
def kktOptimalEta (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (M : ℕ → ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  (gramMatrixA φ P N)⁻¹ *ᵥ (rhsB M P N - (kktMultiplier φ P M N / 2) • normD φ P N)

/-- Definitional unfolding of `kktOptimalEta`. -/
theorem kktOptimalEta_def (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (M : ℕ → ℝ) (N : ℕ) :
    kktOptimalEta φ P M N = (gramMatrixA φ P N)⁻¹ *ᵥ
      (rhsB M P N - (kktMultiplier φ P M N / 2) • normD φ P N) := by rfl

/-- Coordinate evaluation of `kktOptimalEta`. -/
@[simp, grind =]
theorem kktOptimalEta_apply (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (M : ℕ → ℝ) (N : ℕ)
    (i : Fin (N + 1)) : kktOptimalEta φ P M N i = ((gramMatrixA φ P N)⁻¹ *ᵥ
      (rhsB M P N - (kktMultiplier φ P M N / 2) • normD φ P N)) i := by rfl

private lemma normD_dot_invA_normD_pos {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ)
    {P : ℕ → ℝ[X]} {N : ℕ} (hP : ∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n) :
    0 < normD φ P N ⬝ᵥ ((gramMatrixA φ P N)⁻¹ *ᵥ normD φ P N) :=
  (gramMatrixA_inv_posDef hφ hP).dotProduct_mulVec_pos (normD_ne_zero hφ N (hP 0 (Nat.zero_le _)))

private lemma symm_mulVec_dot {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (u v : n → ℝ) : u ⬝ᵥ (M *ᵥ v) = (M *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq]

/-- `(kktOptimalEta, kktMultiplier)` satisfies the KKT stationarity and normalization equations. -/
theorem kktOptimalEta_satisfies_kkt {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]}
    (M : ℕ → ℝ) {N : ℕ} (hP : ∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n) :
    let A := gramMatrixA φ P N; let η := kktOptimalEta φ P M N
    (2 : ℝ) • (A *ᵥ η) - (2 : ℝ) • rhsB M P N + kktMultiplier φ P M N • normD φ P N = 0 ∧
      η ⬝ᵥ normD φ P N = 1 := by
  dsimp only; set A := gramMatrixA φ P N; set b := rhsB M P N; set d := normD φ P N
  set η := kktOptimalEta φ P M N; set ς := kktMultiplier φ P M N
  have hAη : A *ᵥ η = b - (ς / 2) • d := by
    change A *ᵥ (A⁻¹ *ᵥ (b - (ς / 2) • d)) = b - (ς / 2) • d
    rw [Matrix.mulVec_mulVec, gramMatrixA_mul_inv hφ hP, Matrix.one_mulVec]
  refine ⟨?_, ?_⟩
  · rw [hAη]; ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]; ring
  · change (A⁻¹ *ᵥ (b - (ς / 2) • d)) ⬝ᵥ d = 1
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      ← symm_mulVec_dot (show A.IsSymm from gramMatrixA_isSymm φ P N).inv b d,
      dotProduct_comm (A⁻¹ *ᵥ d) d]
    have hς : ς = 2 * (b ⬝ᵥ (A⁻¹ *ᵥ d) - 1) / (d ⬝ᵥ (A⁻¹ *ᵥ d)) := kktMultiplier_def φ P M N
    have hd_ne : d ⬝ᵥ (A⁻¹ *ᵥ d) ≠ 0 := (normD_dot_invA_normD_pos hφ hP).ne'
    rw [hς, show (2 * (b ⬝ᵥ (A⁻¹ *ᵥ d) - 1) / (d ⬝ᵥ (A⁻¹ *ᵥ d))) / 2 * (d ⬝ᵥ (A⁻¹ *ᵥ d)) =
        b ⬝ᵥ (A⁻¹ *ᵥ d) - 1 by rw [div_div, mul_comm _ 2, ← div_div, div_mul_cancel₀ _ hd_ne]; ring]
    ring

/-- Uniqueness of the KKT solution `(kktOptimalEta, kktMultiplier)`. -/
theorem eq_kktOptimalEta_of_kkt {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]}
    {M : ℕ → ℝ} {N : ℕ} (hP : ∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n)
    {η : Fin (N + 1) → ℝ} {ς : ℝ}
    (hstat : (2 : ℝ) • (gramMatrixA φ P N *ᵥ η) - (2 : ℝ) • rhsB M P N + ς • normD φ P N = 0)
    (hnorm : η ⬝ᵥ normD φ P N = 1) :
    η = kktOptimalEta φ P M N ∧ ς = kktMultiplier φ P M N := by
  set A := gramMatrixA φ P N; set b := rhsB M P N; set d := normD φ P N
  have hAη : A *ᵥ η = b - (ς / 2) • d := by
    ext i; have hi := congrFun hstat i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
  have hη : η = A⁻¹ *ᵥ (b - (ς / 2) • d) := by
    rw [← Matrix.one_mulVec η, ← gramMatrixA_inv_mul hφ hP, ← Matrix.mulVec_mulVec, hAη]
  have hdot1 : 1 = b ⬝ᵥ (A⁻¹ *ᵥ d) - (ς / 2) * (d ⬝ᵥ (A⁻¹ *ᵥ d)) := by
    rw [← hnorm, hη, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, smul_dotProduct,
      smul_eq_mul, ← symm_mulVec_dot (show A.IsSymm from gramMatrixA_isSymm φ P N).inv b d,
      dotProduct_comm (A⁻¹ *ᵥ d) d]
  have hς_eq : ς = kktMultiplier φ P M N := by
    rw [kktMultiplier_def, eq_div_iff (normD_dot_invA_normD_pos hφ hP).ne']; linarith
  exact ⟨by rw [kktOptimalEta_def, ← hς_eq]; exact hη, hς_eq⟩

private lemma quadFitObj_eq_add_quadForm {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ)
    {P : ℕ → ℝ[X]} (M : ℕ → ℝ) {N : ℕ}
    (hP : ∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n)
    {η : Fin (N + 1) → ℝ} (hnorm : η ⬝ᵥ normD φ P N = 1) :
    let ηStar := kktOptimalEta φ P M N
    quadFitObj φ P M N η =
      quadFitObj φ P M N ηStar + (η - ηStar) ⬝ᵥ (gramMatrixA φ P N *ᵥ (η - ηStar)) := by
  dsimp only; set A := gramMatrixA φ P N; set b := rhsB M P N; set d := normD φ P N
  set ηStar := kktOptimalEta φ P M N; set ς := kktMultiplier φ P M N; set δ := η - ηStar
  have hAηStar : A *ᵥ ηStar = b - (ς / 2) • d := by
    change A *ᵥ (A⁻¹ *ᵥ (b - (ς / 2) • d)) = b - (ς / 2) • d
    rw [Matrix.mulVec_mulVec, gramMatrixA_mul_inv hφ hP, Matrix.one_mulVec]
  have hηStar_norm : ηStar ⬝ᵥ d = 1 := (kktOptimalEta_satisfies_kkt hφ M hP).2
  have hδd : δ ⬝ᵥ d = 0 := by simp [δ, sub_dotProduct, hnorm, hηStar_norm]
  have hlin : δ ⬝ᵥ (A *ᵥ ηStar) - δ ⬝ᵥ b = 0 := by
    rw [hAηStar, dotProduct_sub, dotProduct_smul, smul_eq_mul, hδd]; ring
  have hsymm := symm_mulVec_dot (gramMatrixA_isSymm φ P N) ηStar δ
  rw [show η = ηStar + δ by simp [δ], quadFitObj_def, quadFitObj_def, Matrix.mulVec_add,
    add_dotProduct, dotProduct_add, dotProduct_add, add_dotProduct, hsymm,
    dotProduct_comm (A *ᵥ ηStar) δ]; linarith

/-- Optimality of `kktOptimalEta` for `quadFitObj` on `{η | η ⬝ᵥ d = 1}`. -/
theorem quadFitObj_kktOptimalEta_le {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]}
    (M : ℕ → ℝ) {N : ℕ} (hP : ∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n)
    {η : Fin (N + 1) → ℝ} (hnorm : η ⬝ᵥ normD φ P N = 1) :
    quadFitObj φ P M N (kktOptimalEta φ P M N) ≤ quadFitObj φ P M N η := by
  rw [quadFitObj_eq_add_quadForm hφ M hP hnorm]
  have hnn : 0 ≤ (η - kktOptimalEta φ P M N) ⬝ᵥ
      (gramMatrixA φ P N *ᵥ (η - kktOptimalEta φ P M N)) :=
    (gramMatrixA_posDef hφ hP).posSemidef.dotProduct_mulVec_nonneg (η - kktOptimalEta φ P M N)
  linarith

/-- Strict optimality of `kktOptimalEta` for `quadFitObj` when `η ≠ kktOptimalEta`. -/
theorem quadFitObj_kktOptimalEta_lt {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]}
    (M : ℕ → ℝ) {N : ℕ} (hP : ∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n)
    {η : Fin (N + 1) → ℝ} (hnorm : η ⬝ᵥ normD φ P N = 1)
    (hne : η ≠ kktOptimalEta φ P M N) :
    quadFitObj φ P M N (kktOptimalEta φ P M N) < quadFitObj φ P M N η := by
  rw [quadFitObj_eq_add_quadForm hφ M hP hnorm]
  have hpos : 0 < (η - kktOptimalEta φ P M N) ⬝ᵥ
      (gramMatrixA φ P N *ᵥ (η - kktOptimalEta φ P M N)) :=
    (gramMatrixA_posDef hφ hP).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- Optimality of `kktOptimalEta` for `mseObj` on `{η | η ⬝ᵥ d = 1}`. -/
theorem mseObj_kktOptimalEta_le {φ ψ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]}
    {M : ℕ → ℝ} {N : ℕ} (hP : ∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n)
    (hM_int : ∀ k : ℕ, IntegrableOn (fun x ↦ x ^ k * (φ x * ψ x)) (Set.Ioi 0))
    (hM_eq : ∀ k : ℕ, M k = ∫ x in Set.Ioi (0 : ℝ), x ^ k * (φ x * ψ x))
    (hψ2 : IntegrableOn (fun x ↦ φ x * ψ x ^ 2) (Set.Ioi 0))
    {η : Fin (N + 1) → ℝ} (hnorm : η ⬝ᵥ normD φ P N = 1) :
    mseObj φ P ψ N (kktOptimalEta φ P M N) ≤ mseObj φ P ψ N η := by
  rw [mseObj_eq_quadFitObj_add hφ hM_int hM_eq hψ2,
    mseObj_eq_quadFitObj_add hφ hM_int hM_eq hψ2]
  gcongr; exact quadFitObj_kktOptimalEta_le hφ M hP hnorm

/-- Strict optimality of `kktOptimalEta` for `mseObj` when `η ≠ kktOptimalEta`. -/
theorem mseObj_kktOptimalEta_lt {φ ψ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]}
    {M : ℕ → ℝ} {N : ℕ} (hP : ∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n)
    (hM_int : ∀ k : ℕ, IntegrableOn (fun x ↦ x ^ k * (φ x * ψ x)) (Set.Ioi 0))
    (hM_eq : ∀ k : ℕ, M k = ∫ x in Set.Ioi (0 : ℝ), x ^ k * (φ x * ψ x))
    (hψ2 : IntegrableOn (fun x ↦ φ x * ψ x ^ 2) (Set.Ioi 0))
    {η : Fin (N + 1) → ℝ} (hnorm : η ⬝ᵥ normD φ P N = 1)
    (hne : η ≠ kktOptimalEta φ P M N) :
    mseObj φ P ψ N (kktOptimalEta φ P M N) < mseObj φ P ψ N η := by
  rw [mseObj_eq_quadFitObj_add hφ hM_int hM_eq hψ2,
    mseObj_eq_quadFitObj_add hφ hM_int hM_eq hψ2]
  gcongr; exact quadFitObj_kktOptimalEta_lt hφ M hP hnorm hne

private lemma quadFitObj_eq_of_poly_eq {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ)
    {P₁ P₂ : ℕ → ℝ[X]} (M : ℕ → ℝ) {N : ℕ}
    (hP₁ : ∀ n ≤ N, (P₁ n).Monic ∧ (P₁ n).natDegree = n)
    (hP₂ : ∀ n ≤ N, (P₂ n).Monic ∧ (P₂ n).natDegree = n) {η₁ η₂ : Fin (N + 1) → ℝ}
    (hQ : ∑ i : Fin (N + 1), η₁ i • P₁ i.1 = ∑ i : Fin (N + 1), η₂ i • P₂ i.1) :
    η₁ ⬝ᵥ normD φ P₁ N = η₂ ⬝ᵥ normD φ P₂ N ∧
      quadFitObj φ P₁ M N η₁ = quadFitObj φ P₂ M N η₂ := by
  have hQ_eval : ∀ x, ∑ i : Fin (N + 1), η₁ i * (P₁ i.1).eval x =
      ∑ i : Fin (N + 1), η₂ i * (P₂ i.1).eval x := fun x ↦ by
    simpa [eval_finsetSum, smul_eq_C_mul] using congrArg (Polynomial.eval x) hQ
  have hd_eq : η₁ ⬝ᵥ normD φ P₁ N = η₂ ⬝ᵥ normD φ P₂ N := by
    rw [← integral_mul_sum_eval_eq_dot_normD hφ P₁ N η₁,
      ← integral_mul_sum_eval_eq_dot_normD hφ P₂ N η₂]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [hQ_eval x])
  have hquad_eq : η₁ ⬝ᵥ (gramMatrixA φ P₁ N *ᵥ η₁) = η₂ ⬝ᵥ (gramMatrixA φ P₂ N *ᵥ η₂) := by
    rw [quadForm_gramMatrixA_eq hφ P₁ N η₁, quadForm_gramMatrixA_eq hφ P₂ N η₂]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [hQ_eval x])
  have hb_eq : ∀ (P : ℕ → ℝ[X]), (∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n) →
      ∀ (η : Fin (N + 1) → ℝ), η ⬝ᵥ rhsB M P N =
        ∑ k ∈ Finset.range (N + 1), (∑ i : Fin (N + 1), η i • P i.1).coeff k * M k := by
    intro P hP η
    have hb : ∀ i : Fin (N + 1),
        rhsB M P N i = ∑ k ∈ Finset.range (N + 1), (P i.1).coeff k * M k := fun i ↦ by
      rw [vec_b_rew1 i (hP i.1 (Nat.le_of_lt_succ i.2)).2.le]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ i.2)))
        fun k _ hkn ↦ ?_
      rw [Finset.mem_range, not_lt] at hkn
      rw [coeff_eq_zero_of_natDegree_lt (by rw [(hP i.1 (Nat.le_of_lt_succ i.2)).2]; exact hkn),
        zero_mul]
    calc ∑ i : Fin (N + 1), η i * rhsB M P N i
        = ∑ i : Fin (N + 1), ∑ k ∈ Finset.range (N + 1), η i * ((P i.1).coeff k * M k) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hb i, Finset.mul_sum]
      _ = ∑ k ∈ Finset.range (N + 1), ∑ i : Fin (N + 1), η i * ((P i.1).coeff k * M k) :=
            Finset.sum_comm
      _ = ∑ k ∈ Finset.range (N + 1), (∑ i : Fin (N + 1), η i • P i.1).coeff k * M k :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [finsetSum_coeff, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_C_mul, coeff_C_mul]; ring
  exact ⟨hd_eq, by rw [quadFitObj_def, quadFitObj_def, hquad_eq,
    hb_eq P₁ hP₁ η₁, hb_eq P₂ hP₂ η₂, hQ]⟩

/-- Property 1 for any two monic degree-graded polynomial bases `P₁, P₂` up to degree `N`. -/
theorem optimalPoly_unique_and_minQuadFit_eq_of_monic_natDegree {φ : ℝ → ℝ}
    (hφ : HasPositivePolyWeight φ) {N : ℕ} {P₁ P₂ : ℕ → ℝ[X]} (M : ℕ → ℝ)
    (hP₁ : ∀ n ≤ N, (P₁ n).Monic ∧ (P₁ n).natDegree = n)
    (hP₂ : ∀ n ≤ N, (P₂ n).Monic ∧ (P₂ n).natDegree = n) :
    let η₁ := kktOptimalEta φ P₁ M N; let η₂ := kktOptimalEta φ P₂ M N
    ∑ i : Fin (N + 1), η₁ i • P₁ i.1 = ∑ i : Fin (N + 1), η₂ i • P₂ i.1 ∧
      quadFitObj φ P₁ M N η₁ = quadFitObj φ P₂ M N η₂ := by
  dsimp only; set η₁ := kktOptimalEta φ P₁ M N; set η₂ := kktOptimalEta φ P₂ M N
  have hdeg_le : ∀ (P : ℕ → ℝ[X]), (∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n) →
      ∀ (η : Fin (N + 1) → ℝ), (∑ i : Fin (N + 1), η i • P i.1).natDegree ≤ N := fun P hP η ↦
    natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (natDegree_smul_le _ _).trans
      (by rw [(hP i.1 (Nat.le_of_lt_succ i.2)).2]; exact Nat.le_of_lt_succ i.2)
  obtain ⟨η₃, hQ₂_eq⟩ := exists_coords_of_natDegree_le hP₁ _ (hdeg_le P₂ hP₂ η₂)
  obtain ⟨η₄, hQ₁_eq⟩ := exists_coords_of_natDegree_le hP₂ _ (hdeg_le P₁ hP₁ η₁)
  have hbr₂ := quadFitObj_eq_of_poly_eq hφ M hP₁ hP₂ hQ₂_eq.symm
  have hbr₁ := quadFitObj_eq_of_poly_eq hφ M hP₁ hP₂ hQ₁_eq
  have hn₃ : η₃ ⬝ᵥ normD φ P₁ N = 1 := hbr₂.1.trans (kktOptimalEta_satisfies_kkt hφ M hP₂).2
  have hn₄ : η₄ ⬝ᵥ normD φ P₂ N = 1 := hbr₁.1.symm.trans (kktOptimalEta_satisfies_kkt hφ M hP₁).2
  have heq : quadFitObj φ P₁ M N η₁ = quadFitObj φ P₂ M N η₂ := le_antisymm
    ((quadFitObj_kktOptimalEta_le hφ M hP₁ hn₃).trans_eq hbr₂.2)
    ((quadFitObj_kktOptimalEta_le hφ M hP₂ hn₄).trans_eq hbr₁.2.symm)
  have hη_eq : η₃ = η₁ := by
    by_contra hne; linarith [quadFitObj_kktOptimalEta_lt hφ M hP₁ hn₃ hne, hbr₂.2, heq]
  exact ⟨by rw [hQ₂_eq, hη_eq], heq⟩

/-- Property 1 (quadratic objective form): the optimal fitting polynomial and minimal `quadFitObj`
are independent of the orthogonalizing measure `μ` and basis `(P, D)`. -/
theorem optimalPoly_unique_and_minQuadFit_eq {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ)
    {μ₁ μ₂ : Measure ℝ} {N : ℕ} {P₁ P₂ : ℕ → ℝ[X]} {D₁ D₂ : ℕ → ℝ} (M : ℕ → ℝ)
    (hB₁ : IsOrthoPolyBasisOn μ₁ N P₁ D₁) (hB₂ : IsOrthoPolyBasisOn μ₂ N P₂ D₂) :
    let η₁ := kktOptimalEta φ P₁ M N; let η₂ := kktOptimalEta φ P₂ M N
    ∑ i : Fin (N + 1), η₁ i • P₁ i.1 = ∑ i : Fin (N + 1), η₂ i • P₂ i.1 ∧
      quadFitObj φ P₁ M N η₁ = quadFitObj φ P₂ M N η₂ :=
  optimalPoly_unique_and_minQuadFit_eq_of_monic_natDegree hφ M
    (isOrthoPolyBasisOn_iff .. |>.mp hB₁).1 (isOrthoPolyBasisOn_iff .. |>.mp hB₂).1

/-- Property 1 (full MSE and polynomial uniqueness): the optimal polynomial, minimal `quadFitObj`,
and minimal `mseObj` are all independent of the orthogonalizing measure `μ` and basis `(P, D)`. -/
theorem optimalPoly_unique_and_minMSE_eq {φ ψ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ)
    {μ₁ μ₂ : Measure ℝ} {N : ℕ} {P₁ P₂ : ℕ → ℝ[X]} {D₁ D₂ : ℕ → ℝ} {M : ℕ → ℝ}
    (hB₁ : IsOrthoPolyBasisOn μ₁ N P₁ D₁) (hB₂ : IsOrthoPolyBasisOn μ₂ N P₂ D₂)
    (hM_int : ∀ k : ℕ, IntegrableOn (fun x ↦ x ^ k * (φ x * ψ x)) (Set.Ioi 0))
    (hM_eq : ∀ k : ℕ, M k = ∫ x in Set.Ioi (0 : ℝ), x ^ k * (φ x * ψ x))
    (hψ2 : IntegrableOn (fun x ↦ φ x * ψ x ^ 2) (Set.Ioi 0)) :
    let η₁ := kktOptimalEta φ P₁ M N; let η₂ := kktOptimalEta φ P₂ M N
    ∑ i : Fin (N + 1), η₁ i • P₁ i.1 = ∑ i : Fin (N + 1), η₂ i • P₂ i.1 ∧
      quadFitObj φ P₁ M N η₁ = quadFitObj φ P₂ M N η₂ ∧
      mseObj φ P₁ ψ N η₁ = mseObj φ P₂ ψ N η₂ := by
  obtain ⟨hpoly, hquad⟩ := optimalPoly_unique_and_minQuadFit_eq hφ M hB₁ hB₂
  exact ⟨hpoly, hquad, by rw [mseObj_eq_quadFitObj_add hφ hM_int hM_eq hψ2,
    mseObj_eq_quadFitObj_add hφ hM_int hM_eq hψ2, hquad]⟩

end KKTOptimality

/-! ### 5. Diagonalization under `dμ = φ dx`, Explicit Formulas, and Minimal MSE -/

section DiagonalizationAndMinMSE

/-- Under `IsMonicOrthogonalOn (Set.Ioi 0) φ P D` and `HasPositivePolyWeight φ`, `D 0 = 1`. -/
theorem normSq_zero_eq_one {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]}
    {D : ℕ → ℝ} (hO : Polynomial.IsMonicOrthogonalOn (Set.Ioi 0) φ P D) : D 0 = 1 := by
  have h0 := hO.integral_sq_eq 0; rw [hO.poly_zero_eq_one] at h0
  simpa [hφ.integral_eq_one] using h0.symm

/-- Diagonalization of `gramMatrixA` under `IsMonicOrthogonalOn (Set.Ioi 0) φ P D`. -/
theorem gramMatrixA_eq_diagonal {φ : ℝ → ℝ} {P : ℕ → ℝ[X]} {D : ℕ → ℝ} (N : ℕ)
    (hO : Polynomial.IsMonicOrthogonalOn (Set.Ioi 0) φ P D) :
    gramMatrixA φ P N = Matrix.diagonal (fun i : Fin (N + 1) ↦ D i.1) := by
  ext i j; rw [gramMatrixA_apply, Matrix.diagonal_apply]
  rw [show (fun x ↦ φ x * (P i.1).eval x * (P j.1).eval x) =
      fun x ↦ (P i.1).eval x * (P j.1).eval x * φ x by ext x; ring, hO.ortho i.1 j.1]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Fin.val_ne_of_ne hij]

/-- Diagonal form of `(gramMatrixA φ P N)⁻¹` under `IsMonicOrthogonalOn (Set.Ioi 0) φ P D`. -/
theorem gramMatrixA_inv_eq_diagonal {φ : ℝ → ℝ} {P : ℕ → ℝ[X]} {D : ℕ → ℝ} (N : ℕ)
    (hO : Polynomial.IsMonicOrthogonalOn (Set.Ioi 0) φ P D) :
    (gramMatrixA φ P N)⁻¹ = Matrix.diagonal (fun i : Fin (N + 1) ↦ (D i.1)⁻¹) := by
  rw [gramMatrixA_eq_diagonal N hO]; refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]; ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hO.normSq_ne_zero i.1)]
  · simp [hij]

/-- Reduction of `normD` to `Pi.single 0 1` under `dμ = φ dx`. -/
theorem normD_eq_basisZero {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]}
    {D : ℕ → ℝ} (N : ℕ) (hO : Polynomial.IsMonicOrthogonalOn (Set.Ioi 0) φ P D) :
    normD φ P N = Pi.single (0 : Fin (N + 1)) (1 : ℝ) := by
  ext i; rw [normD_apply, Pi.single_apply]
  by_cases hi : i = 0
  · subst hi; simp [hO.poly_zero_eq_one, hφ.integral_eq_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, show (fun x ↦ φ x * (P i.1).eval x) =
      fun x ↦ (P 0).eval x * (P i.1).eval x * φ x by
      ext x; rw [hO.poly_zero_eq_one, eval_one, one_mul, mul_comm]]
    exact hO.integral_mul_eq_zero (m := 0) (n := i.1) (fun h ↦ hi (Fin.ext h.symm))

/-- Exact orthogonal simplification of the KKT Lagrange multiplier when `dμ = φ dx`:
`kktMultiplier φ P M N = 2 * ((P 0).coeff 0 * M 0 - 1)` (cf. Eq. `\ref{eqn:det_varsigma}`,
which equals `2 * (C_{0,0} * M(0) - D_0)` since `D_0 = 1`). -/
theorem kktMultiplier_eq_two_mul_sub {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]}
    {D : ℕ → ℝ} {M : ℕ → ℝ} (N : ℕ)
    (hO : Polynomial.IsMonicOrthogonalOn (Set.Ioi 0) φ P D) :
    kktMultiplier φ P M N = 2 * ((P 0).coeff 0 * M 0 - 1) := by
  rw [kktMultiplier_def, gramMatrixA_inv_eq_diagonal N hO, normD_eq_basisZero hφ N hO]
  have hvec : (Matrix.diagonal fun i : Fin (N + 1) ↦ (D i.1)⁻¹) *ᵥ
      Pi.single (0 : Fin (N + 1)) (1 : ℝ) = Pi.single (0 : Fin (N + 1)) (1 : ℝ) := by
    ext i; rw [Matrix.mulVec_diagonal]
    by_cases hi : i = 0
    · subst hi; simp [normSq_zero_eq_one hφ hO]
    · simp [hi]
  rw [hvec, dotProduct_single, dotProduct_single, mul_one, mul_one, Pi.single_eq_same,
    div_one, rhsB_apply]
  simp [hO.poly_zero_eq_one]

/-- Vanishing of the KKT Lagrange multiplier `kktMultiplier = 0` when `dμ = φ dx` and `M 0 = 1`. -/
theorem kktMultiplier_eq_zero {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]}
    {D : ℕ → ℝ} {M : ℕ → ℝ} (N : ℕ)
    (hO : Polynomial.IsMonicOrthogonalOn (Set.Ioi 0) φ P D) (hM0 : M 0 = 1) :
    kktMultiplier φ P M N = 0 := by
  rw [kktMultiplier_eq_two_mul_sub hφ N hO, hO.poly_zero_eq_one,
    show (1 : ℝ[X]).coeff 0 = 1 by simp, hM0]
  ring

/-- Explicit optimal coefficient formula `η_i = (∑_{k ≤ i} C_{i,k} M(k)) / D_i` when
`dμ = φ dx` and `M 0 = 1`. -/
theorem kktOptimalEta_eq {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]}
    {D : ℕ → ℝ} {M : ℕ → ℝ} (N : ℕ)
    (hO : Polynomial.IsMonicOrthogonalOn (Set.Ioi 0) φ P D) (hM0 : M 0 = 1) (i : Fin (N + 1)) :
    kktOptimalEta φ P M N i =
      (∑ k ∈ Finset.range (i.1 + 1), (P i.1).coeff k * M k) / D i.1 := by
  rw [kktOptimalEta_apply, kktMultiplier_eq_zero hφ N hO hM0, zero_div, zero_smul, sub_zero,
    gramMatrixA_inv_eq_diagonal N hO, Matrix.mulVec_diagonal,
    vec_b_rew1 i (hO.natDegree i.1).le, div_eq_inv_mul]

private lemma integral_pow_mul_sq_eq_double_sum {φ : ℝ → ℝ} {P : ℕ → ℝ[X]} {D : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Set.Ioi 0) φ P D) (m n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ m * ((P n).eval x) ^ 2 * φ x =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (P n).coeff i * (P n).coeff j * ∫ x in Set.Ioi (0 : ℝ), x ^ (i + j + m) * φ x := by
  rw [show (fun x ↦ x ^ m * ((P n).eval x) ^ 2 * φ x) =
      fun x ↦ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        ((P n).coeff i * (P n).coeff j) * (x ^ (i + j + m) * φ x) by
    ext x; have he : (P n).eval x = ∑ k ∈ Finset.range (n + 1), (P n).coeff k * x ^ k := by
      rw [(P n).eval_eq_sum_range, hO.natDegree n]
    simp only [sq, he, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [pow_add, pow_add]; ring,
    MeasureTheory.integral_finsetSum _ fun _ _ ↦ MeasureTheory.integrable_finsetSum _ fun _ _ ↦
      (hO.integrableOn_pow_mul_weight _).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦
    (hO.integrableOn_pow_mul_weight (i + j + m)).const_mul _]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [MeasureTheory.integral_const_mul, mul_assoc]

/-- Explicit moment formula for `D n`: `D_n = ∑_{i=0}^n ∑_{j=0}^n C_{n,i} C_{n,j} ν_{i+j}`. -/
theorem normSq_eq_double_sum {φ : ℝ → ℝ} {P : ℕ → ℝ[X]} {D : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Set.Ioi 0) φ P D) (n : ℕ) :
    D n = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      (P n).coeff i * (P n).coeff j * ∫ x in Set.Ioi (0 : ℝ), x ^ (i + j) * φ x := by
  have h := integral_pow_mul_sq_eq_double_sum hO 0 n
  simp only [pow_zero, one_mul, add_zero] at h; rw [← hO.integral_sq_eq n, h]

/-- Explicit moment formula for the diagonal recurrence coefficient `α_n`. -/
theorem monicRecAlpha_eq_double_sum {φ : ℝ → ℝ} {P : ℕ → ℝ[X]} {D : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Set.Ioi 0) φ P D) (n : ℕ) :
    Polynomial.monicRecAlpha (Set.Ioi 0) φ P D n =
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (P n).coeff i * (P n).coeff j * ∫ x in Set.Ioi (0 : ℝ), x ^ (i + j + 1) * φ x) /
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (P n).coeff i * (P n).coeff j * ∫ x in Set.Ioi (0 : ℝ), x ^ (i + j) * φ x) := by
  rw [Polynomial.monicRecAlpha_def, ← normSq_eq_double_sum hO n]
  simpa only [pow_one] using congrArg (· / D n) (integral_pow_mul_sq_eq_double_sum hO 1 n)

/-- Explicit moment formula for the off-diagonal recurrence coefficient `β_{n+1}`. -/
theorem monicRecBeta_succ_eq_double_sum {φ : ℝ → ℝ} {P : ℕ → ℝ[X]} {D : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Set.Ioi 0) φ P D) (n : ℕ) :
    Polynomial.monicRecBeta D (n + 1) =
      (∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
        (P (n + 1)).coeff i * (P (n + 1)).coeff j *
          ∫ x in Set.Ioi (0 : ℝ), x ^ (i + j) * φ x) /
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (P n).coeff i * (P n).coeff j * ∫ x in Set.Ioi (0 : ℝ), x ^ (i + j) * φ x) := by
  rw [Polynomial.monicRecBeta_succ, normSq_eq_double_sum hO (n + 1), normSq_eq_double_sum hO n]

/-- Coefficient three-term recurrence relation for monic orthogonal polynomials. -/
theorem coeff_succ_orthPoly_eq {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn s w P h) (n k : ℕ) : (P (n + 1)).coeff k =
      if k ≤ n + 1 then (if k = 0 then 0 else (P n).coeff (k - 1)) -
        Polynomial.monicRecAlpha s w P h n * (P n).coeff k -
        Polynomial.monicRecBeta h n * (P (n - 1)).coeff k else 0 := by
  by_cases hk : k ≤ n + 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    have hrec := congrArg (fun Q : ℝ[X] ↦ Q.coeff k) (hO.three_term_recurrence n)
    simp only [coeff_add, coeff_C_mul] at hrec
    have hX : (X * P n).coeff k = if k = 0 then 0 else (P n).coeff (k - 1) := by
      cases k <;> simp [coeff_X_mul]
    rw [hX] at hrec; linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    exact coeff_eq_zero_of_natDegree_lt (by rw [hO.natDegree (n + 1)]; omega)

/-- Minimal MSE attained at degree `N` by the KKT optimal polynomial coefficients. -/
def minMSE (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (ψ : ℝ → ℝ) (M : ℕ → ℝ) (N : ℕ) : ℝ :=
  mseObj φ P ψ N (kktOptimalEta φ P M N)

/-- Definitional unfolding of `minMSE`. -/
theorem minMSE_def (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (ψ : ℝ → ℝ) (M : ℕ → ℝ) (N : ℕ) :
    minMSE φ P ψ M N = mseObj φ P ψ N (kktOptimalEta φ P M N) := by rfl

/-- Nonnegativity of `minMSE`. -/
theorem minMSE_nonneg {φ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) (P : ℕ → ℝ[X])
    (ψ : ℝ → ℝ) (M : ℕ → ℝ) (N : ℕ) : 0 ≤ minMSE φ P ψ M N :=
  mseObj_nonneg hφ P ψ N (kktOptimalEta φ P M N)

/-- Matrix form of `minMSE` for an arbitrary monic degree-graded polynomial basis. -/
theorem minMSE_eq_matrix {φ ψ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]}
    {M : ℕ → ℝ} {N : ℕ} (hP : ∀ n ≤ N, (P n).Monic ∧ (P n).natDegree = n)
    (hM_int : ∀ k : ℕ, IntegrableOn (fun x ↦ x ^ k * (φ x * ψ x)) (Set.Ioi 0))
    (hM_eq : ∀ k : ℕ, M k = ∫ x in Set.Ioi (0 : ℝ), x ^ k * (φ x * ψ x))
    (hψ2 : IntegrableOn (fun x ↦ φ x * ψ x ^ 2) (Set.Ioi 0)) :
    let A := gramMatrixA φ P N; let b := rhsB M P N; let d := normD φ P N
    let ς := kktMultiplier φ P M N
    minMSE φ P ψ M N = (∫ x in Set.Ioi (0 : ℝ), φ x * ψ x ^ 2) -
      (b - (ς / 2) • d) ⬝ᵥ (A⁻¹ *ᵥ (b + (ς / 2) • d)) := by
  dsimp only; set A := gramMatrixA φ P N; set b := rhsB M P N; set d := normD φ P N
  set ς := kktMultiplier φ P M N; set η := kktOptimalEta φ P M N
  have hAη : A *ᵥ η = b - (ς / 2) • d := by
    change A *ᵥ (A⁻¹ *ᵥ (b - (ς / 2) • d)) = b - (ς / 2) • d
    rw [Matrix.mulVec_mulVec, gramMatrixA_mul_inv hφ hP, Matrix.one_mulVec]
  have hquad : quadFitObj φ P M N η = -(η ⬝ᵥ (b + (ς / 2) • d)) := by
    rw [quadFitObj_def, hAη, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  have hη_dot : η ⬝ᵥ (b + (ς / 2) • d) = (b - (ς / 2) • d) ⬝ᵥ (A⁻¹ *ᵥ (b + (ς / 2) • d)) :=
    (symm_mulVec_dot (show A.IsSymm from gramMatrixA_isSymm φ P N).inv
      (b - (ς / 2) • d) (b + (ς / 2) • d)).symm
  rw [minMSE_def, mseObj_eq_quadFitObj_add hφ hM_int hM_eq hψ2, hquad, hη_dot, add_comm,
    ← sub_eq_add_neg]

/-- Explicit orthogonal-series expansion of `minMSE` when `dμ = φ dx` and `M 0 = 1`. -/
theorem minMSE_eq {φ ψ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]}
    {D M : ℕ → ℝ} (N : ℕ) (hO : Polynomial.IsMonicOrthogonalOn (Set.Ioi 0) φ P D)
    (hM0 : M 0 = 1)
    (hM_int : ∀ k : ℕ, IntegrableOn (fun x ↦ x ^ k * (φ x * ψ x)) (Set.Ioi 0))
    (hM_eq : ∀ k : ℕ, M k = ∫ x in Set.Ioi (0 : ℝ), x ^ k * (φ x * ψ x))
    (hψ2 : IntegrableOn (fun x ↦ φ x * ψ x ^ 2) (Set.Ioi 0)) :
    minMSE φ P ψ M N = (∫ x in Set.Ioi (0 : ℝ), φ x * ψ x ^ 2) -
      ∑ n ∈ Finset.range (N + 1),
        (D n)⁻¹ * (∑ k ∈ Finset.range (n + 1), (P n).coeff k * M k) ^ 2 := by
  rw [minMSE_eq_matrix hφ (fun n _ ↦ ⟨hO.monic n, hO.natDegree n⟩) hM_int hM_eq hψ2,
    kktMultiplier_eq_zero hφ N hO hM0, zero_div, zero_smul, sub_zero, add_zero,
    gramMatrixA_inv_eq_diagonal N hO]
  congr 1
  rw [show (Matrix.diagonal fun i : Fin (N + 1) ↦ (D i.1)⁻¹) *ᵥ rhsB M P N =
      fun i ↦ (D i.1)⁻¹ * rhsB M P N i by ext i; rw [Matrix.mulVec_diagonal],
    ← Fin.sum_univ_eq_sum_range fun n ↦
      (D n)⁻¹ * (∑ k ∈ Finset.range (n + 1), (P n).coeff k * M k) ^ 2]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [vec_b_rew1 i (hO.natDegree i.1).le]; ring

/-- The minimal MSE `N ↦ minMSE φ P ψ M N` is antitone (non-increasing) in degree `N`. -/
theorem minMSE_antitone {φ ψ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]}
    {M : ℕ → ℝ} (hP : ∀ n : ℕ, (P n).Monic ∧ (P n).natDegree = n)
    (hM_int : ∀ k : ℕ, IntegrableOn (fun x ↦ x ^ k * (φ x * ψ x)) (Set.Ioi 0))
    (hM_eq : ∀ k : ℕ, M k = ∫ x in Set.Ioi (0 : ℝ), x ^ k * (φ x * ψ x))
    (hψ2 : IntegrableOn (fun x ↦ φ x * ψ x ^ 2) (Set.Ioi 0)) :
    Antitone (fun N ↦ minMSE φ P ψ M N) := by
  refine antitone_nat_of_succ_le fun N ↦ ?_
  let η : Fin (N + 1) → ℝ := kktOptimalEta φ P M N; let η' : Fin (N + 2) → ℝ := Fin.snoc η 0
  have hη_norm : η ⬝ᵥ normD φ P N = 1 :=
    (kktOptimalEta_satisfies_kkt hφ M (fun n _ ↦ hP n)).2
  have hnorm : η' ⬝ᵥ normD φ P (N + 1) = 1 := by
    rw [← hη_norm]; simp only [dotProduct, Fin.sum_univ_castSucc, η', Fin.snoc_castSucc,
      Fin.snoc_last, zero_mul, add_zero]; rfl
  have hmse_eq : mseObj φ P ψ (N + 1) η' = mseObj φ P ψ N η := by
    simp only [mseObj_def]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hsum : ∑ i : Fin (N + 2), η' i * (P i.1).eval x =
        ∑ i : Fin (N + 1), η i * (P i.1).eval x := by
      simp only [Fin.sum_univ_castSucc, η', Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
      rfl
    dsimp only; rw [hsum]
  calc minMSE φ P ψ M (N + 1) ≤ mseObj φ P ψ (N + 1) η' :=
        mseObj_kktOptimalEta_le hφ (fun n _ ↦ hP n) hM_int hM_eq hψ2 hnorm
    _ = minMSE φ P ψ M N := hmse_eq

/-- MSE reduction `Δ_N = minMSE 0 - minMSE N` relative to degree `0`. -/
def mseReduction (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (ψ : ℝ → ℝ) (M : ℕ → ℝ) (N : ℕ) : ℝ :=
  minMSE φ P ψ M 0 - minMSE φ P ψ M N

/-- Definitional unfolding of `mseReduction`. -/
theorem mseReduction_def (φ : ℝ → ℝ) (P : ℕ → ℝ[X]) (ψ : ℝ → ℝ) (M : ℕ → ℝ) (N : ℕ) :
    mseReduction φ P ψ M N = minMSE φ P ψ M 0 - minMSE φ P ψ M N := by rfl

/-- Explicit orthogonal-series expansion of `mseReduction` when `dμ = φ dx` and `M 0 = 1`. -/
theorem mseReduction_eq {φ ψ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ) {P : ℕ → ℝ[X]}
    {D M : ℕ → ℝ} (N : ℕ) (hO : Polynomial.IsMonicOrthogonalOn (Set.Ioi 0) φ P D)
    (hM0 : M 0 = 1)
    (hM_int : ∀ k : ℕ, IntegrableOn (fun x ↦ x ^ k * (φ x * ψ x)) (Set.Ioi 0))
    (hM_eq : ∀ k : ℕ, M k = ∫ x in Set.Ioi (0 : ℝ), x ^ k * (φ x * ψ x))
    (hψ2 : IntegrableOn (fun x ↦ φ x * ψ x ^ 2) (Set.Ioi 0)) :
    mseReduction φ P ψ M N = ∑ n ∈ Finset.Ico 1 (N + 1),
      (D n)⁻¹ * (∑ k ∈ Finset.range (n + 1), (P n).coeff k * M k) ^ 2 := by
  have hsplit : ∑ n ∈ Finset.range (N + 1),
        (D n)⁻¹ * (∑ k ∈ Finset.range (n + 1), (P n).coeff k * M k) ^ 2 =
      (D 0)⁻¹ * (∑ k ∈ Finset.range 1, (P 0).coeff k * M k) ^ 2 +
        ∑ n ∈ Finset.Ico 1 (N + 1),
          (D n)⁻¹ * (∑ k ∈ Finset.range (n + 1), (P n).coeff k * M k) ^ 2 := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N)]
  rw [mseReduction_def, minMSE_eq hφ 0 hO hM0 hM_int hM_eq hψ2,
    minMSE_eq hφ N hO hM0 hM_int hM_eq hψ2, Finset.range_one, Finset.sum_singleton, hsplit]; ring

/-- Whenever `M k` matches `∫_0^∞ x^k φ(x) dx` for all `k ≤ N`, `mseReduction φ P ψ M N = 0`. -/
theorem mseReduction_eq_zero_of_moment_eq {φ ψ : ℝ → ℝ} (hφ : HasPositivePolyWeight φ)
    {P : ℕ → ℝ[X]} {D M : ℕ → ℝ} (N : ℕ)
    (hO : Polynomial.IsMonicOrthogonalOn (Set.Ioi 0) φ P D)
    (hM_match : ∀ k ≤ N, M k = ∫ x in Set.Ioi (0 : ℝ), x ^ k * φ x)
    (hM_int : ∀ k : ℕ, IntegrableOn (fun x ↦ x ^ k * (φ x * ψ x)) (Set.Ioi 0))
    (hM_eq : ∀ k : ℕ, M k = ∫ x in Set.Ioi (0 : ℝ), x ^ k * (φ x * ψ x))
    (hψ2 : IntegrableOn (fun x ↦ φ x * ψ x ^ 2) (Set.Ioi 0)) :
    mseReduction φ P ψ M N = 0 := by
  have hM0 : M 0 = 1 := by rw [hM_match 0 (Nat.zero_le N)]; simpa using hφ.integral_eq_one
  rw [mseReduction_eq hφ N hO hM0 hM_int hM_eq hψ2]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hn_ge : 1 ≤ n := (Finset.mem_Ico.mp hn).1
  have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hn).2
  have hsum : ∑ k ∈ Finset.range (n + 1), (P n).coeff k * M k = 0 := by
    have hint0 := hO.integral_mul_eq_zero (Nat.ne_of_lt hn_ge)
    rw [show (fun x ↦ (P 0).eval x * (P n).eval x * φ x) =
        fun x ↦ ∑ k ∈ Finset.range (n + 1), (P n).coeff k * (x ^ k * φ x) by
      ext x; rw [hO.poly_zero_eq_one, eval_one, one_mul, (P n).eval_eq_sum_range, hO.natDegree n,
        Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      MeasureTheory.integral_finsetSum _ fun k _ ↦ (hφ.integrableOn_pow_mul k).const_mul _] at hint0
    rw [← hint0]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [MeasureTheory.integral_const_mul,
        hM_match k (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hn_le)]
  rw [hsum]; ring

end DiagonalizationAndMinMSE

end Papers.arxiv_2209_14767

end
