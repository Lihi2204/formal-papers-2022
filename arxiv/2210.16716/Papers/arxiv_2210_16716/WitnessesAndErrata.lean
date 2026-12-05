module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2210_16716.DualAnalysis
public import Papers.arxiv_2210_16716.DualSubgradients
public import Papers.arxiv_2210_16716.DualSubspace
public import Papers.arxiv_2210_16716.EdgesAndP1
public import Papers.arxiv_2210_16716.PrimalSolution
public import Papers.arxiv_2210_16716.SystemModel
public import Papers.arxiv_2210_16716.Vertices

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Chen, Haocheng Hua, Jie Xu,
   "Transmit Optimization for Multi-functional MIMO Systems Integrating Sensing, Communication,
   and Powering", arXiv:2210.16716 (v1), https://arxiv.org/abs/2210.16716. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Intended-Domain Non-Vacuity Witnesses and Source Discrepancy Counterexamples

Formalizes intended-domain non-vacuity and rank-deficient composite-channel witnesses together with
exact counterexamples for source-paper errata in Yilong Chen, Haocheng Hua, and Jie Xu, *"Transmit
Optimization for Multi-functional MIMO Systems Integrating Sensing, Communication, and Powering"*
(`arXiv:2210.16716v1`):

1. **Intended-Domain Non-Vacuity and Rank-Deficient Composite Witnesses**:
   `exists_intended_domain_slater_witness` exhibits a strictly Slater-feasible MIMO system,
   `exists_pareto_optimal_dual_pos_witness` exhibits a strictly positive-dual Pareto-optimal
   solution with full-rank composite matrix `D* ≻ 0` and unique primal covariance
   `S_opt = dualOptCovZeroExt`, and `exists_rank_deficient_composite_witness` exhibits a
   rank-deficient composite dual matrix `D` (`0 < compositeNullity`) where `dualOptCovZeroExt`
   is infeasible for `(P1)` while `S_opt = 1` is globally optimal with zero duality gap
   (Section IV-A).
2. **Source Discrepancy Counterexamples (`README.md`)**: `sqrtPEmaxCov` and
   `erratum_emax_sqrtP_counterexample` (`ISACSWIPT.tex`, line 157), and
   `sourcePaperSubgradFourthEntry` and `erratum_subgradient_fourth_coord_counterexample`
   (`ISACSWIPT.tex`, lines 294, 299, 304).

## Main declarations

- `Papers.arxiv_2210_16716.exists_intended_domain_slater_witness`,
  `Papers.arxiv_2210_16716.exists_pareto_optimal_dual_pos_witness`,
  `Papers.arxiv_2210_16716.exists_rank_deficient_composite_witness`,
  `Papers.arxiv_2210_16716.sqrtPEmaxCov`,
  `Papers.arxiv_2210_16716.erratum_emax_sqrtP_counterexample`,
  `Papers.arxiv_2210_16716.sourcePaperSubgradFourthEntry`,
  `Papers.arxiv_2210_16716.erratum_subgradient_fourth_coord_counterexample`.

## Source correspondence

Anchored to `ISACSWIPT.tex` (`arXiv:2210.16716v1`):
- Section III-C & IV-A–C (Pareto sufficiency and Remark 1 full-rank composite `D* ≻ 0`):
  `exists_pareto_optimal_dual_pos_witness`.
- Section IV-A, lines 331–333 (Rank-deficient composite `D`):
  `exists_rank_deficient_composite_witness`.
- Section III-A, line 157 (`S_EH = √P v_max v_max^H`): `sqrtPEmaxCov`,
  `erratum_emax_sqrtP_counterexample`.
- Section IV-B, lines 294, 299, 304 (Fourth subgradient coordinate):
  `sourcePaperSubgradFourthEntry`, `erratum_subgradient_fourth_coord_counterexample`.

## Formalization Notes

1. **Section III-A (`ISACSWIPT.tex`, line 157)**: `S_EH = √P v_max v_max^H` has trace `√P` rather
   than `P`, violating `tr(S) ≤ P` when `0 < P < 1` and yielding strictly sub-maximal harvested
   energy when `P > 1` (`erratum_emax_sqrtP_counterexample`).
2. **Section IV-B (`ISACSWIPT.tex`, lines 294, 299, 304)**: the `± j (...)` factor in the fourth
   (`z_2`) subgradient coordinate makes the entry purely real, violating the subgradient
   inequalities for `g(λ, ν, Z)`, `-λ_min(D)`, and `-λ_min(Z)` under imaginary perturbations
   `Δz_2` (`erratum_subgradient_fourth_coord_counterexample`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2210_16716

/-! ### Shared Helpers for `M = 2, N_S = 3, θ = 0` Benchmark Witnesses -/

section ConcreteWitnessHelpers

private lemma targetResponse_gram_three_two_zero :
    (targetResponse 3 2 0)ᴴ * targetResponse 3 2 0 = Matrix.of ![![(3 : ℂ), 3], ![3, 3]] := by
  rw [conjTranspose_targetResponse_mul_self]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.vecMulVec_apply, transmitSteering_apply, steeringVec_apply]

private lemma targetResponseDeriv_mul_targetResponse_three_two_zero :
    (targetResponseDeriv 3 2 0)ᴴ * targetResponse 3 2 0 =
      Matrix.of ![![Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ),
        Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)],
        ![-Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ),
        -Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)]] := by
  rw [conjTranspose_targetResponseDeriv_mul_targetResponse]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.vecMulVec_apply, transmitSteering_apply, steeringVecDeriv_apply,
      steeringVec_apply, steeringPhaseCoeff_def, Complex.ofReal_div] <;> ring

private lemma targetResponse_mul_targetResponseDeriv_three_two_zero :
    (targetResponse 3 2 0)ᴴ * targetResponseDeriv 3 2 0 =
      Matrix.of ![![-Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ),
        Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)],
        ![-Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ),
        Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)]] := by
  have hconj : ((targetResponseDeriv 3 2 0)ᴴ * targetResponse 3 2 0)ᴴ =
      (targetResponse 3 2 0)ᴴ * targetResponseDeriv 3 2 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← hconj, targetResponseDeriv_mul_targetResponse_three_two_zero]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

private lemma targetResponseDeriv_gram_three_two_zero :
    (targetResponseDeriv 3 2 0)ᴴ * targetResponseDeriv 3 2 0 =
      Matrix.of ![![(((11 / 4) * Real.pi ^ 2 : ℝ) : ℂ), (((5 / 4) * Real.pi ^ 2 : ℝ) : ℂ)],
        ![(((5 / 4) * Real.pi ^ 2 : ℝ) : ℂ), (((11 / 4) * Real.pi ^ 2 : ℝ) : ℂ)]] := by
  rw [conjTranspose_targetResponseDeriv_mul_self]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.vecMulVec_apply, transmitSteering_apply, steeringVecDeriv_apply,
      steeringVec_apply, steeringPhaseCoeff_def, Complex.ofReal_div] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private lemma schurCrbMatrix_three_two_zero_one (invGammaS1 : ℝ) :
    schurCrbMatrix (NS := 3) 0 invGammaS1 (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![(((11 / 2) * Real.pi ^ 2 - invGammaS1 : ℝ) : ℂ), (6 : ℂ)] := by
  ext i j; rw [schurCrbMatrix_apply]; fin_cases i <;> fin_cases j
  · simp only [Matrix.mul_one, targetResponseDeriv_gram_three_two_zero,
      Matrix.diagonal_apply_eq, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.add_re, Complex.ofReal_re]; push_cast; ring
  · simp [targetResponseDeriv_mul_targetResponse_three_two_zero, Matrix.trace, Fin.sum_univ_two]
  · simp [targetResponseDeriv_mul_targetResponse_three_two_zero, Matrix.trace, Fin.sum_univ_two]
  · simp [targetResponse_gram_three_two_zero, Matrix.trace, Fin.sum_univ_two]; norm_num

private lemma isHermitian_diagonal_fin_two (a b : ℝ) :
    (Matrix.diagonal ![(a : ℂ), (b : ℂ)]).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

private lemma posSemidef_diagonal_fin_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Matrix.diagonal ![(a : ℂ), (b : ℂ)]).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp [ha, hb]

private lemma star_mul_real_mul (r : ℝ) (z : ℂ) :
    star z * ((r : ℂ) * z) = ((r * Complex.normSq z : ℝ) : ℂ) := by
  have hc : star z * z = (Complex.normSq z : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.normSq_eq_norm_sq]
  calc star z * ((r : ℂ) * z) = (r : ℂ) * (star z * z) := by ring
    _ = ((r * Complex.normSq z : ℝ) : ℂ) := by rw [hc, Complex.ofReal_mul]

private lemma posDef_diagonal_fin_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![(a : ℂ), (b : ℂ)]).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_diagonal_fin_two a b, fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ (Matrix.diagonal ![(a : ℂ), (b : ℂ)] *ᵥ x) =
      ((a * Complex.normSq (x 0) + b * Complex.normSq (x 1) : ℝ) : ℂ) := by
    have hmul : star x ⬝ᵥ (Matrix.diagonal ![(a : ℂ), (b : ℂ)] *ᵥ x) =
        star (x 0) * ((a : ℂ) * x 0) + star (x 1) * ((b : ℂ) * x 1) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hmul, star_mul_real_mul, star_mul_real_mul, Complex.ofReal_add]
  rw [hquad, RCLike.pos_iff, RCLike.re_eq_complex_re, RCLike.im_eq_complex_im,
    Complex.ofReal_re, Complex.ofReal_im]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  fin_cases i₀
  · change x 0 ≠ 0 at hi₀
    exact ⟨add_pos_of_pos_of_nonneg (mul_pos ha (Complex.normSq_pos.mpr hi₀))
      (mul_nonneg hb.le (Complex.normSq_nonneg (x 1))), rfl⟩
  · change x 1 ≠ 0 at hi₀
    exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg ha.le (Complex.normSq_nonneg (x 0)))
      (mul_pos hb (Complex.normSq_pos.mpr hi₀)), rfl⟩

private lemma posSemidef_fin_two_of_herm_re {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (htr : 0 ≤ A.trace.re) (hdet : 0 ≤ A.det.re) : A.PosSemidef := by
  have him00 : (A 0 0).im = 0 := Complex.conj_eq_iff_im.mp (hA.apply 0 0)
  have him11 : (A 1 1).im = 0 := Complex.conj_eq_iff_im.mp (hA.apply 1 1)
  have htr_im : A.trace.im = 0 := by simp [Matrix.trace_fin_two, him00, him11]
  have hdet_im : A.det.im = 0 := by
    have h01 : A 0 1 = star (A 1 0) := (hA.apply 0 1).symm
    have hprod : A 0 1 * A 1 0 = ((Complex.normSq (A 1 0) : ℝ) : ℂ) := by
      rw [h01, mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        Complex.normSq_eq_norm_sq]
    rw [Matrix.det_fin_two, hprod]; simp [him00, him11]
  have htr_eq : A.trace = ((A.trace.re : ℝ) : ℂ) := Complex.ext rfl (by simp [htr_im])
  have hdet_eq : A.det = ((A.det.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hdet_im])
  rw [hA.posSemidef_iff_trace_nonneg_and_det_nonneg, htr_eq, hdet_eq]
  exact ⟨RCLike.ofReal_nonneg.mpr htr, RCLike.ofReal_nonneg.mpr hdet⟩

private lemma re_trace_diagonal_fin_two_mul (a b : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.diagonal ![(a : ℂ), (b : ℂ)] * S).trace.re = a * (S 0 0).re + b * (S 1 1).re := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

private lemma range_mulVecLin_eq_top_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) : LinearMap.range A.mulVecLin = ⊤ := by
  rw [eq_top_iff]; intro y _; refine ⟨A⁻¹ *ᵥ y, ?_⟩
  change A *ᵥ (A⁻¹ *ᵥ y) = y
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]

private lemma minEigenvalue_le_re_dotProduct {n : ℕ} [Nonempty (Fin n)]
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    {u : Fin n → ℂ} (hu : star u ⬝ᵥ u = 1) :
    hA.minEigenvalue ≤ (star u ⬝ᵥ (A *ᵥ u)).re := by
  let x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 u
  have hnorm_sq : ‖x‖ ^ 2 = 1 := by
    have hre : (star u ⬝ᵥ u).re = 1 := by rw [hu, Complex.one_re]
    rw [EuclideanSpace.norm_sq_eq]
    simpa [x, dotProduct, Complex.normSq_apply, Complex.sq_norm] using hre
  have hinner : inner ℂ x (A.toEuclideanLin x) = star u ⬝ᵥ (A *ᵥ u) := by
    rw [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hray := hA.minEigenvalue_mul_norm_sq_le_re_inner x
  rw [hnorm_sq, mul_one, hinner, RCLike.re_to_complex] at hray
  exact hray

private lemma le_minEigenvalue_of_sub_smul_posSemidef {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (c : ℝ)
    (hsub : (A - (c : ℂ) • 1).PosSemidef) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    c ≤ hA.minEigenvalue := by
  intro _
  obtain ⟨q, hq_norm, _, hq_eig⟩ := exists_unit_eigenvector_minEigenvalue hn hA
  have hnn := hsub.re_dotProduct_nonneg q
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    hq_norm, smul_eq_mul, mul_one, RCLike.re_eq_complex_re, Complex.sub_re, hq_eig,
    Complex.ofReal_re] at hnn
  linarith

private lemma minEigenvalue_diagonal_fin_two_of_ge {a b : ℝ} (hab : b ≤ a) :
    (isHermitian_diagonal_fin_two a b).minEigenvalue = b := by
  refine le_antisymm ?_ ?_
  · let q₁ : Fin 2 → ℂ := ![0, 1]
    have hq₁ : star q₁ ⬝ᵥ q₁ = 1 := by simp [q₁, dotProduct, Fin.sum_univ_two]
    have hray := minEigenvalue_le_re_dotProduct (isHermitian_diagonal_fin_two a b) hq₁
    have hval : (star q₁ ⬝ᵥ (Matrix.diagonal ![(a : ℂ), (b : ℂ)] *ᵥ q₁)).re = b := by
      simp [q₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    exact hray.trans_eq hval
  · refine le_minEigenvalue_of_sub_smul_posSemidef two_pos (isHermitian_diagonal_fin_two a b) b ?_
    have hsub : Matrix.diagonal ![(a : ℂ), (b : ℂ)] - (b : ℂ) • 1 =
        Matrix.diagonal ![((a - b : ℝ) : ℂ), 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hsub]; exact posSemidef_diagonal_fin_two (sub_nonneg.mpr hab) le_rfl

private lemma p1DualFunc_eq_of_isMaxOn {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ)
    (lam nu : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℂ)
    {S_star : Matrix (Fin M) (Fin M) ℂ} (hS : S_star.PosSemidef)
    (hmax : IsMaxOn (fun S ↦ p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
      GammaEH GammaS S lam nu Z) {S | S.PosSemidef} S_star) :
    p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS lam nu Z =
      p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
        S_star lam nu Z := by
  refine le_antisymm ?_
    (le_csSup ⟨_, fun y ⟨S, hSp, hEq⟩ ↦ by rw [← hEq]; exact hmax hSp⟩ ⟨S_star, hS, rfl⟩)
  refine csSup_le ⟨_, ⟨S_star, hS, rfl⟩⟩ ?_
  rintro _ ⟨S, hSp, rfl⟩; exact hmax hSp

private lemma isMaxOn_lagrangian_two_two_diag
    (H_EH : Matrix (Fin 1) (Fin 2) ℂ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    (sigmaSSq P GammaEH GammaS lam nu : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℂ)
    {d₀ d₁ : ℝ} (hd₁ : 0 < d₁)
    (hD_eq : compositeMatrix 3 H_EH theta lam nu Z = Matrix.diagonal ![(d₀ : ℂ), (d₁ : ℂ)])
    (hlog_lb : 4 / Real.log 2 ≤ d₀) (hlog_ub : d₁ * Real.log 2 < 4) :
    let H_ID : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
    let x₁ : ℝ := 1 / (d₁ * Real.log 2) - 1 / 4
    let S_star : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, (x₁ : ℂ)]
    IsMaxOn (fun S ↦ p1Lagrangian 3 H_ID H_EH theta alpha L sigmaSSq 1 P
      GammaEH GammaS S lam nu Z) {S | S.PosSemidef} S_star := by
  intro H_ID x₁ S_star S hS; set L2 : ℝ := Real.log 2
  have hL2_pos : 0 < L2 := Real.log_pos one_lt_two
  have hd₁_ne : d₁ ≠ 0 := hd₁.ne'; have hL2_ne : L2 ≠ 0 := hL2_pos.ne'
  have hx₁_pos : 0 < x₁ := by
    dsimp only [x₁]
    have hgt : (1 : ℝ) / 4 < 1 / (d₁ * L2) :=
      one_div_lt_one_div_of_lt (mul_pos hd₁ hL2_pos) hlog_ub; linarith
  have hS_star_psd : S_star.PosSemidef := posSemidef_diagonal_fin_two le_rfl hx₁_pos.le
  change p1Lagrangian 3 H_ID H_EH theta alpha L sigmaSSq 1 P GammaEH GammaS S lam nu Z ≤
    p1Lagrangian 3 H_ID H_EH theta alpha L sigmaSSq 1 P GammaEH GammaS S_star lam nu Z
  have htan := achievableRate_le_add_trace_sub H_ID zero_lt_one hS_star_psd hS; dsimp only at htan
  have h14x₁ : 1 + 4 * x₁ = 4 / (d₁ * L2) := by
    dsimp only [x₁]; field_simp [hd₁_ne, hL2_ne]; ring
  have hHID_diag : H_ID = Matrix.diagonal ![(2 : ℂ), (2 : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H_ID]
  have hHID_herm : H_IDᴴ = H_ID := by
    rw [hHID_diag]; exact (isHermitian_diagonal_fin_two 2 2).eq
  have hY_eq : idNoisePlusSignal H_ID 1 S_star =
      Matrix.diagonal ![(1 : ℂ), ((4 / (d₁ * L2) : ℝ) : ℂ)] := by
    rw [idNoisePlusSignal_def, hHID_herm, hHID_diag]; ext i j; fin_cases i <;> fin_cases j
    · simp [S_star]
    · simp [S_star]
    · simp [S_star]
    · have h4 : (Matrix.diagonal ![(2 : ℂ), (2 : ℂ)] * S_star *
          Matrix.diagonal ![(2 : ℂ), (2 : ℂ)]) 1 1 = ((4 * x₁ : ℝ) : ℂ) := by
        simp only [S_star, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.zero_ne_one, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, mul_zero, zero_mul, zero_add]
        push_cast; ring
      change (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 +
        ((1 / (1 : ℝ) : ℝ) : ℂ) * (Matrix.diagonal ![(2 : ℂ), (2 : ℂ)] * S_star *
          Matrix.diagonal ![(2 : ℂ), (2 : ℂ)]) 1 1 =
        Matrix.diagonal ![(1 : ℂ), ((4 / (d₁ * L2) : ℝ) : ℂ)] 1 1
      rw [h4]; simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_div_one, Complex.ofReal_one, one_mul]
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, h14x₁]
  have hYinv_eq : (idNoisePlusSignal H_ID 1 S_star)⁻¹ =
      Matrix.diagonal ![(1 : ℂ), ((d₁ * L2 / 4 : ℝ) : ℂ)] := by
    refine Matrix.inv_eq_right_inv ?_; rw [hY_eq]; ext i j; fin_cases i <;> fin_cases j
    · simp
    · simp
    · simp
    · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_diagonal, Matrix.diagonal_apply_eq,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq]
      rw [← Complex.ofReal_mul]; congr 1; field_simp [hd₁_ne, hL2_ne]
  have hgrad_tr : (((1 / (1 : ℝ) : ℝ) : ℂ) •
      (H_IDᴴ * (idNoisePlusSignal H_ID 1 S_star)⁻¹ * H_ID * (S - S_star))).trace.re /
      Real.log 2 = (4 / L2) * (S 0 0).re + d₁ * ((S 1 1).re - x₁) := by
    change (((1 / (1 : ℝ) : ℝ) : ℂ) •
      (H_IDᴴ * (idNoisePlusSignal H_ID 1 S_star)⁻¹ * H_ID * (S - S_star))).trace.re / L2 = _
    rw [hYinv_eq, hHID_herm, hHID_diag]
    have hprod : ((1 / (1 : ℝ) : ℝ) : ℂ) • (Matrix.diagonal ![(2 : ℂ), (2 : ℂ)] *
        Matrix.diagonal ![(1 : ℂ), ((d₁ * L2 / 4 : ℝ) : ℂ)] *
        Matrix.diagonal ![(2 : ℂ), (2 : ℂ)]) =
        Matrix.diagonal ![((4 : ℝ) : ℂ), ((d₁ * L2 : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j
      · simp; norm_num
      · simp
      · simp
      · simp only [Fin.mk_one, Fin.isValue, one_div_one, Complex.ofReal_one, one_smul,
          Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; push_cast; ring
    have hassoc : (Matrix.diagonal ![(2 : ℂ), (2 : ℂ)] *
        Matrix.diagonal ![(1 : ℂ), ((d₁ * L2 / 4 : ℝ) : ℂ)] *
        Matrix.diagonal ![(2 : ℂ), (2 : ℂ)] * (S - S_star)) =
        (Matrix.diagonal ![(2 : ℂ), (2 : ℂ)] *
        Matrix.diagonal ![(1 : ℂ), ((d₁ * L2 / 4 : ℝ) : ℂ)] *
        Matrix.diagonal ![(2 : ℂ), (2 : ℂ)]) * (S - S_star) := rfl
    rw [hassoc, ← Matrix.smul_mul, hprod, re_trace_diagonal_fin_two_mul]
    simp only [S_star, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.sub_re, Complex.ofReal_re, sub_zero]
    field_simp [hL2_ne]
  have hD_tr_S : (compositeMatrix 3 H_EH theta lam nu Z * S).trace.re =
      d₀ * (S 0 0).re + d₁ * (S 1 1).re := by rw [hD_eq, re_trace_diagonal_fin_two_mul]
  have hD_tr_star : (compositeMatrix 3 H_EH theta lam nu Z * S_star).trace.re = d₁ * x₁ := by
    rw [hD_eq, re_trace_diagonal_fin_two_mul]; simp [S_star]
  have hS00_nn : 0 ≤ (S 0 0).re := (RCLike.nonneg_iff.mp (hS.diag_nonneg (i := 0))).1
  have h00_le : (4 / L2) * (S 0 0).re ≤ d₀ * (S 0 0).re :=
    mul_le_mul_of_nonneg_right hlog_lb hS00_nn
  rw [hgrad_tr] at htan; rw [p1Lagrangian_def, p1Lagrangian_def]; linarith

end ConcreteWitnessHelpers

/-! ### Intended-Domain Non-Vacuity and Rank-Deficient Composite Witnesses -/

section NonVacuityAndRankDeficient

/-- Intended-domain Slater non-vacuity witness for Problem `(P1)`: constructs an explicit
non-degenerate MIMO ISAC-SWIPT system (`M = 2, N_S = 3, N_ID = 1, N_EH = 1, θ = 0, P = 3`) with a
strictly positive-definite covariance `S₀ = I_2` satisfying strict energy harvesting and power
margins, strictly positive-definite Schur-complement CRB matrix, and membership in both
`p1Feasible` and `p1SchurFeasible`. -/
theorem exists_intended_domain_slater_witness :
    ∃ (H_ID : Matrix (Fin 1) (Fin 2) ℂ) (H_EH : Matrix (Fin 1) (Fin 2) ℂ)
      (theta : ℝ) (alpha : ℂ) (L : ℕ)
      (sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℂ),
      0 < L ∧ Real.cos theta ≠ 0 ∧ alpha ≠ 0 ∧ 0 < sigmaSSq ∧ 0 < sigmaIDSq ∧ 0 < GammaS ∧
      H_ID ≠ 0 ∧ H_EH ≠ 0 ∧ S₀.PosDef ∧
      GammaEH < harvestedEnergy H_EH S₀ ∧ (S₀.trace).re < P ∧
      (schurCrbMatrix (NS := 3) theta
        (sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS)) S₀).PosDef ∧
      S₀ ∈ p1Feasible 3 H_EH theta alpha L sigmaSSq P GammaEH GammaS ∧
      S₀ ∈ p1SchurFeasible 3 H_EH theta alpha L sigmaSSq P GammaEH GammaS := by
  let H_ID : Matrix (Fin 1) (Fin 2) ℂ :=
    Matrix.of fun (_ : Fin 1) j ↦ if j = 0 then (1 : ℂ) else 0
  let H_EH : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℂ)
  let S₀ : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hHID_ne : H_ID ≠ 0 := fun h0 ↦ by
    have hent := congrFun (congrFun h0 0) 0; simp [H_ID] at hent
  have hHEH_ne : H_EH ≠ 0 := fun h0 ↦ by
    have hent := congrFun (congrFun h0 0) 0; simp [H_EH] at hent
  have hE : (1 : ℝ) < harvestedEnergy H_EH S₀ := by
    have heq : harvestedEnergy H_EH S₀ = 2 := by
      rw [harvestedEnergy_def]
      simp [H_EH, S₀, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [heq]; norm_num
  have htr : (S₀.trace).re < (3 : ℝ) := by
    have htr_eq : (S₀.trace).re = 2 := by simp [S₀, Matrix.trace]
    rw [htr_eq]; norm_num
  have hill : 0 < (((targetResponse 3 2 0)ᴴ * targetResponse 3 2 0 * S₀).trace).re := by
    have heq : (((targetResponse 3 2 0)ᴴ * targetResponse 3 2 0 * S₀).trace).re = 6 := by
      dsimp only [S₀]; rw [Matrix.mul_one, targetResponse_gram_three_two_zero]
      simp [Matrix.trace, Fin.sum_univ_two]; norm_num
    rw [heq]; norm_num
  have hschur_pd : (schurCrbMatrix (NS := 3) 0
      ((1 : ℝ) / (2 * Complex.normSq (1 : ℂ) * ((1 : ℕ) : ℝ) * (1 : ℝ))) S₀).PosDef := by
    have hinv : (1 : ℝ) / (2 * Complex.normSq (1 : ℂ) * ((1 : ℕ) : ℝ) * (1 : ℝ)) = 1 / 2 := by
      norm_num
    rw [hinv]; change (schurCrbMatrix (NS := 3) 0 (1 / 2) 1).PosDef
    rw [schurCrbMatrix_three_two_zero_one]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    exact posDef_diagonal_fin_two (by nlinarith) (by norm_num)
  have hschur_mem : S₀ ∈ p1SchurFeasible 3 H_EH 0 1 1 1 3 1 1 :=
    ⟨Matrix.PosDef.one.posSemidef, hE.le, hschur_pd.posSemidef, htr.le⟩
  have hfeas_mem : S₀ ∈ p1Feasible 3 H_EH 0 1 1 1 3 1 1 :=
    (p1Feasible_iff_p1SchurFeasible 3 (by omega) Nat.one_pos H_EH
      (by simp) one_ne_zero zero_lt_one zero_lt_one hill).mpr hschur_mem
  exact ⟨H_ID, H_EH, 0, 1, 1, 1, 1, 3, 1, 1, S₀, Nat.one_pos, by simp, one_ne_zero, zero_lt_one,
    zero_lt_one, zero_lt_one, hHID_ne, hHEH_ne, Matrix.PosDef.one, hE, htr, hschur_pd,
    hfeas_mem, hschur_mem⟩

/-- Positive-dual Pareto-optimal and full-rank composite-channel witness: constructs an explicit
`M = 2, N_S = 3, N_ID = 2, N_EH = 1, θ = 0` system with strictly positive dual variables
`0 < λ*`, `0 < ν*`, `0 < Re(z_1*)`, strictly positive-definite composite matrix `D* ≻ 0`, unique
primal-optimal covariance `S_opt = dualOptCovZeroExt = I_2` (Remark 1), zero duality gap, and a
Pareto-optimal triple on `creRegion`. -/
theorem exists_pareto_optimal_dual_pos_witness :
    ∃ (H_ID : Matrix (Fin 2) (Fin 2) ℂ) (H_EH : Matrix (Fin 1) (Fin 2) ℂ)
      (theta : ℝ) (alpha : ℂ) (L : ℕ)
      (sigmaSSq sigmaIDSq P GammaEH GammaS lam_star nu_star : ℝ)
      (Z_star : Matrix (Fin 2) (Fin 2) ℂ) (hZ : Z_star.IsHermitian)
      (S_opt : Matrix (Fin 2) (Fin 2) ℂ),
      0 < L ∧ Real.cos theta ≠ 0 ∧ alpha ≠ 0 ∧ 0 < sigmaSSq ∧ 0 < sigmaIDSq ∧ 0 < GammaS ∧
      H_ID ≠ 0 ∧ H_EH ≠ 0 ∧
      0 < lam_star ∧ 0 < nu_star ∧ Z_star.PosSemidef ∧ 0 < (Z_star 0 0).re ∧
      let D_star := compositeMatrix 3 H_EH theta lam_star nu_star Z_star
      let hDh := isHermitian_compositeMatrix 3 H_EH theta lam_star nu_star hZ
      D_star.PosDef ∧
      (lam_star, nu_star, Z_star) ∈ p1DualDomain 3 H_ID H_EH theta ∧
      S_opt ∈ p1Feasible 3 H_EH theta alpha L sigmaSSq P GammaEH GammaS ∧
      S_opt ∈ p1SchurFeasible 3 H_EH theta alpha L sigmaSSq P GammaEH GammaS ∧
      S_opt = dualOptCovZeroExt H_ID sigmaIDSq hDh ∧
      achievableRate H_ID sigmaIDSq S_opt =
        p1DualFunc 3 H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
          lam_star nu_star Z_star ∧
      p1OptVal 3 H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS =
        achievableRate H_ID sigmaIDSq S_opt ∧
      IsParetoOptimal (creRegion 3 H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P)
        (GammaS, p1OptVal 3 H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS,
          GammaEH) := by
  let H_ID : Matrix (Fin 2) (Fin 2) ℂ := 1
  let H_EH : Matrix (Fin 1) (Fin 2) ℂ :=
    Matrix.of fun (_ : Fin 1) j ↦ if j = 0 then (1 : ℂ) else -1
  set L2 : ℝ := Real.log 2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hL2_pos : 0 < L2 := Real.log_pos one_lt_two
  let GammaS : ℝ := 1 / (11 * Real.pi ^ 2)
  let lam_star : ℝ := 1
  let z₁ : ℝ := 4 / (5 * Real.pi ^ 2)
  let nu_star : ℝ := 16 / 5 + 1 / (2 * L2)
  let Z_star : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(z₁ : ℂ), 0]
  let S_opt : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hGammaS_pos : 0 < GammaS := by dsimp only [GammaS]; positivity
  have hHID_ne : H_ID ≠ 0 := one_ne_zero
  have hHEH_ne : H_EH ≠ 0 := fun h0 ↦ by
    have hent := congrFun (congrFun h0 0) 0; simp [H_EH] at hent
  have hlam_pos : 0 < lam_star := zero_lt_one
  have hnu_pos : 0 < nu_star := by dsimp only [nu_star]; positivity
  have hz₁_pos : 0 < z₁ := by dsimp only [z₁]; positivity
  have hZ_psd : Z_star.PosSemidef := posSemidef_diagonal_fin_two hz₁_pos.le le_rfl
  have hZ : Z_star.IsHermitian := hZ_psd.isHermitian
  have hZ00_pos : 0 < (Z_star 0 0).re := by simp [Z_star, hz₁_pos]
  let D_star := compositeMatrix 3 H_EH 0 lam_star nu_star Z_star
  let hDh := isHermitian_compositeMatrix 3 H_EH 0 lam_star nu_star hZ
  have hD_eq : D_star =
      Matrix.diagonal ![((1 / (2 * L2) : ℝ) : ℂ), ((1 / (2 * L2) : ℝ) : ℂ)] := by
    change (nu_star : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (lam_star : ℂ) • (H_EHᴴ * H_EH) -
      Z_star 0 0 • ((targetResponseDeriv 3 2 0)ᴴ * targetResponseDeriv 3 2 0) -
      Z_star 0 1 • ((targetResponseDeriv 3 2 0)ᴴ * targetResponse 3 2 0) -
      star (Z_star 0 1) • ((targetResponse 3 2 0)ᴴ * targetResponseDeriv 3 2 0) -
      Z_star 1 1 • ((targetResponse 3 2 0)ᴴ * targetResponse 3 2 0) =
      Matrix.diagonal ![((1 / (2 * L2) : ℝ) : ℂ), ((1 / (2 * L2) : ℝ) : ℂ)]
    rw [targetResponseDeriv_gram_three_two_zero]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lam_star, nu_star, z₁, Z_star, H_EH, Matrix.mul_apply, Matrix.conjTranspose_apply] <;>
      field_simp [hpi_pos.ne', hL2_pos.ne'] <;> ring
  have hD_pd : D_star.PosDef := by
    rw [hD_eq]; exact posDef_diagonal_fin_two (by positivity) (by positivity)
  have hdual_mem : (lam_star, nu_star, Z_star) ∈ p1DualDomain 3 H_ID H_EH 0 :=
    ⟨hlam_pos.le, hnu_pos.le, hZ_psd, hD_pd.posSemidef,
      by rw [range_mulVecLin_eq_top_of_posDef hD_pd]; exact le_top⟩
  have hE_opt : harvestedEnergy H_EH S_opt = 2 := by
    rw [harvestedEnergy_def]
    simp [H_EH, S_opt, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply]
    norm_num
  have htr_opt : (S_opt.trace).re = 2 := by simp [S_opt, Matrix.trace]
  have hinv_val : (1 : ℝ) / (2 * Complex.normSq (1 : ℂ) * ((1 : ℕ) : ℝ) * GammaS) =
      (11 / 2) * Real.pi ^ 2 := by
    dsimp only [GammaS]; simp only [Complex.normSq_one, Nat.cast_one]; field_simp [hpi_pos.ne']
  have hschur_opt_eq : schurCrbMatrix (NS := 3) 0
      ((1 : ℝ) / (2 * Complex.normSq (1 : ℂ) * ((1 : ℕ) : ℝ) * GammaS)) S_opt =
      Matrix.diagonal ![0, (6 : ℂ)] := by
    rw [hinv_val]
    change schurCrbMatrix (NS := 3) 0 ((11 / 2) * Real.pi ^ 2) 1 = Matrix.diagonal ![0, (6 : ℂ)]
    rw [schurCrbMatrix_three_two_zero_one]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hschur_opt_mem : S_opt ∈ p1SchurFeasible 3 H_EH 0 1 1 1 2 2 GammaS := by
    refine ⟨Matrix.PosDef.one.posSemidef, hE_opt.ge, ?_, htr_opt.le⟩
    rw [hschur_opt_eq]; exact posSemidef_diagonal_fin_two le_rfl (by norm_num)
  have hill_opt : 0 < (((targetResponse 3 2 0)ᴴ * targetResponse 3 2 0 * S_opt).trace).re := by
    have heq : (((targetResponse 3 2 0)ᴴ * targetResponse 3 2 0 * S_opt).trace).re = 6 := by
      dsimp only [S_opt]; rw [Matrix.mul_one, targetResponse_gram_three_two_zero]
      simp [Matrix.trace, Fin.sum_univ_two]; norm_num
    rw [heq]; norm_num
  have hfeas_opt_mem : S_opt ∈ p1Feasible 3 H_EH 0 1 1 1 2 2 GammaS := by
    dsimp only [S_opt]
    exact (p1Feasible_iff_p1SchurFeasible 3 (by omega) Nat.one_pos H_EH
      (by simp) one_ne_zero zero_lt_one hGammaS_pos hill_opt).mpr hschur_opt_mem
  have hL_max : IsMaxOn (fun S ↦ p1Lagrangian 3 H_ID H_EH 0 1 1 1 1 2 2 GammaS
      S lam_star nu_star Z_star) {S | S.PosSemidef} S_opt := by
    intro S hS
    change p1Lagrangian 3 H_ID H_EH 0 1 1 1 1 2 2 GammaS S lam_star nu_star Z_star ≤
      p1Lagrangian 3 H_ID H_EH 0 1 1 1 1 2 2 GammaS S_opt lam_star nu_star Z_star
    have htan : achievableRate H_ID 1 S ≤ achievableRate H_ID 1 S_opt +
        (((1 / (1 : ℝ) : ℝ) : ℂ) •
          (H_IDᴴ * (idNoisePlusSignal H_ID 1 S_opt)⁻¹ * H_ID * (S - S_opt))).trace.re /
          Real.log 2 :=
      achievableRate_le_add_trace_sub H_ID zero_lt_one Matrix.PosDef.one.posSemidef hS
    have hY_eq : idNoisePlusSignal H_ID 1 S_opt = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [idNoisePlusSignal_def]
      ext i j; fin_cases i <;> fin_cases j <;> simp [H_ID, S_opt] <;> norm_num
    have hYinv_eq : (idNoisePlusSignal H_ID 1 S_opt)⁻¹ =
        ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hY_eq, smul_mul_smul, Matrix.mul_one]
      have h2 : ((2 : ℂ) * ((1 / 2 : ℝ) : ℂ)) = 1 := by push_cast; ring
      rw [h2, one_smul]
    have hgrad_eq : (((1 / (1 : ℝ) : ℝ) : ℂ) •
        (H_IDᴴ * (idNoisePlusSignal H_ID 1 S_opt)⁻¹ * H_ID * (S - S_opt))).trace.re /
        Real.log 2 = (D_star * S).trace.re - (D_star * S_opt).trace.re := by
      change (((1 / (1 : ℝ) : ℝ) : ℂ) •
        (H_IDᴴ * (idNoisePlusSignal H_ID 1 S_opt)⁻¹ * H_ID * (S - S_opt))).trace.re / L2 = _
      rw [hYinv_eq]
      have hHID1 : H_IDᴴ = 1 := by simp [H_ID]
      rw [hHID1, Matrix.one_mul, Matrix.mul_one]
      have hsmul_eq : ((1 / (1 : ℝ) : ℝ) : ℂ) •
          (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) * (S - S_opt)) =
          ((1 / 2 : ℝ) : ℂ) • (S - S_opt) := by
        simp [smul_smul]
      rw [hsmul_eq, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        Matrix.trace_sub, Complex.sub_re]
      have hD_smul : D_star = ((1 / (2 * L2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [hD_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hD_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul]
      field_simp [hL2_pos.ne']
    rw [hgrad_eq] at htan
    rw [p1Lagrangian_def, p1Lagrangian_def]
    change achievableRate H_ID 1 S - (D_star * S).trace.re - lam_star * 2 + nu_star * 2 -
        (Z_star 0 0).re * (1 / (2 * Complex.normSq 1 * ((1 : ℕ) : ℝ) * GammaS)) ≤
      achievableRate H_ID 1 S_opt - (D_star * S_opt).trace.re - lam_star * 2 + nu_star * 2 -
        (Z_star 0 0).re * (1 / (2 * Complex.normSq 1 * ((1 : ℕ) : ℝ) * GammaS))
    linarith
  have hL_opt_eq : p1Lagrangian 3 H_ID H_EH 0 1 1 1 1 2 2 GammaS S_opt lam_star nu_star Z_star =
      achievableRate H_ID 1 S_opt := by
    rw [p1Lagrangian_eq_rate_add_constraints 3 H_ID H_EH 0 1 1 1 1 2 2 GammaS
      (S := S_opt) Matrix.PosDef.one.isHermitian hZ]
    have hcomp_zero : Matrix.hermTraceInner Z_star
        (schurCrbMatrix (NS := 3) 0
          ((1 : ℝ) / (2 * Complex.normSq (1 : ℂ) * ((1 : ℕ) : ℝ) * GammaS)) S_opt) = 0 := by
      rw [Matrix.hermTraceInner_def, hschur_opt_eq]
      have hmul0 : Z_star * Matrix.diagonal ![0, (6 : ℂ)] = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Z_star, Matrix.mul_apply]
      rw [hmul0, Matrix.trace_zero, Complex.zero_re]
    rw [hE_opt, htr_opt, hcomp_zero]
    simp only [sub_self, mul_zero, add_zero]
  have hdual_val : achievableRate H_ID 1 S_opt =
      p1DualFunc 3 H_ID H_EH 0 1 1 1 1 2 2 GammaS lam_star nu_star Z_star :=
    hL_opt_eq.symm.trans (p1DualFunc_eq_of_isMaxOn 3 H_ID H_EH 0 1 1 1 1 2 2 GammaS
      lam_star nu_star Z_star (S_star := S_opt) Matrix.PosDef.one.posSemidef hL_max).symm
  have hmax_schur : IsMaxOn (achievableRate H_ID 1)
      (p1SchurFeasible 3 H_EH 0 1 1 1 2 2 GammaS) S_opt := by
    intro S hS; change achievableRate H_ID 1 S ≤ achievableRate H_ID 1 S_opt
    have h1 := rate_le_p1Lagrangian_of_mem_p1SchurFeasible 3 H_ID H_EH 0 1 1 1 1 2 2 GammaS
      hS hlam_pos.le hnu_pos.le hZ_psd
    have h2 : p1Lagrangian 3 H_ID H_EH 0 1 1 1 1 2 2 GammaS S lam_star nu_star Z_star ≤
        p1Lagrangian 3 H_ID H_EH 0 1 1 1 1 2 2 GammaS S_opt lam_star nu_star Z_star :=
      hL_max hS.1
    linarith
  have hmax_feas : IsMaxOn (achievableRate H_ID 1)
      (p1Feasible 3 H_EH 0 1 1 1 2 2 GammaS) S_opt := by
    intro S hS
    exact hmax_schur ((p1Feasible_iff_p1SchurFeasible 3 (by omega) Nat.one_pos H_EH
      (by simp) one_ne_zero zero_lt_one hGammaS_pos hS.2.2.1).mp hS)
  have hopt_val : p1OptVal 3 H_ID H_EH 0 1 1 1 1 2 2 GammaS = achievableRate H_ID 1 S_opt :=
    (p1_optimal_achieves_boundary 3 H_ID H_EH 0 1 1 1 1 2 2 GammaS hfeas_opt_mem hmax_feas).1
  have hschur_opt_val :
      p1SchurOptVal 3 H_ID H_EH 0 1 1 1 1 2 2 GammaS = achievableRate H_ID 1 S_opt := by
    rw [p1SchurOptVal_def]
    refine le_antisymm ?_
      (le_csSup ⟨_, by rintro _ ⟨S, hS, rfl⟩; exact hmax_schur hS⟩ ⟨S_opt, hschur_opt_mem, rfl⟩)
    refine csSup_le ⟨_, ⟨S_opt, hschur_opt_mem, rfl⟩⟩ ?_
    rintro _ ⟨S, hS, rfl⟩; exact hmax_schur hS
  have huniq : S_opt = dualOptCovZeroExt H_ID 1 hDh :=
    unique_optimal_eq_dualOptCovZeroExt_of_posDef 3 H_ID H_EH 0 1 1 zero_lt_one hdual_mem
      (hdual_val.symm.trans hschur_opt_val.symm) hD_pd hschur_opt_mem hmax_schur
  have hbdd : BddAbove ((fun S ↦ p1Lagrangian 3 H_ID H_EH 0 1 1 1 1 2 2 GammaS
      S lam_star nu_star Z_star) '' {S | S.PosSemidef}) :=
    ⟨_, by rintro _ ⟨S, hS, rfl⟩; exact hL_max hS⟩
  have hpareto : IsParetoOptimal (creRegion 3 H_ID H_EH 0 1 1 1 1 2)
      (GammaS, p1OptVal 3 H_ID H_EH 0 1 1 1 1 2 2 GammaS, 2) := by
    rw [hopt_val]
    exact isParetoOptimal_of_p1_dual_pos 3 (by omega) Nat.one_pos H_ID H_EH (by simp) one_ne_zero
      zero_lt_one hGammaS_pos hfeas_opt_mem hlam_pos hnu_pos.le hZ_psd hZ00_pos hbdd hdual_val
  exact ⟨H_ID, H_EH, 0, 1, 1, 1, 1, 2, 2, GammaS, lam_star, nu_star, Z_star, hZ, S_opt,
    Nat.one_pos, by simp, one_ne_zero, zero_lt_one, zero_lt_one, hGammaS_pos,
    hHID_ne, hHEH_ne, hlam_pos, hnu_pos, hZ_psd, hZ00_pos, hD_pd, hdual_mem,
    hfeas_opt_mem, hschur_opt_mem, huniq, hdual_val, hopt_val, hpareto⟩

/-- Rank-deficient composite-channel witness: constructs an explicit
`M = 2, N_S = 3, N_ID = 1, N_EH = 1, θ = 0` system with `H_ID = H_EH` orthogonal to `A(0)` where
the optimal dual composite matrix `D` is positive semidefinite and rank-deficient
(`0 < compositeNullity`), the zero-extended dual maximizer `dualOptCovZeroExt` violates the
Schur-complement CRB constraint, and the full-rank covariance `S_opt = I_2` attains the global
maximum of Problem `(P1)` with zero duality gap. -/
theorem exists_rank_deficient_composite_witness :
    ∃ (H_ID : Matrix (Fin 1) (Fin 2) ℂ) (H_EH : Matrix (Fin 1) (Fin 2) ℂ)
      (theta : ℝ) (alpha : ℂ) (L : ℕ)
      (sigmaSSq sigmaIDSq P GammaEH GammaS lam_star nu_star : ℝ)
      (Z_star : Matrix (Fin 2) (Fin 2) ℂ) (hZ : Z_star.IsHermitian)
      (S_opt : Matrix (Fin 2) (Fin 2) ℂ),
      0 < L ∧ Real.cos theta ≠ 0 ∧ alpha ≠ 0 ∧ 0 < sigmaSSq ∧ 0 < sigmaIDSq ∧ 0 < GammaS ∧
      let hDh := isHermitian_compositeMatrix 3 H_EH theta lam_star nu_star hZ
      (lam_star, nu_star, Z_star) ∈ p1DualDomain 3 H_ID H_EH theta ∧
      0 < compositeNullity hDh ∧
      dualOptCovZeroExt H_ID sigmaIDSq hDh ∉
        p1SchurFeasible 3 H_EH theta alpha L sigmaSSq P GammaEH GammaS ∧
      S_opt ∈ p1Feasible 3 H_EH theta alpha L sigmaSSq P GammaEH GammaS ∧
      S_opt ∈ p1SchurFeasible 3 H_EH theta alpha L sigmaSSq P GammaEH GammaS ∧
      IsMaxOn (achievableRate H_ID sigmaIDSq)
        (p1SchurFeasible 3 H_EH theta alpha L sigmaSSq P GammaEH GammaS) S_opt ∧
      achievableRate H_ID sigmaIDSq S_opt =
        p1DualFunc 3 H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
          lam_star nu_star Z_star := by
  let H_ID : Matrix (Fin 1) (Fin 2) ℂ :=
    Matrix.of fun (_ : Fin 1) j ↦ if j = 0 then (1 : ℂ) else -1
  let H_EH : Matrix (Fin 1) (Fin 2) ℂ := H_ID; set L2 : ℝ := Real.log 2
  have hpi_pos : 0 < Real.pi := Real.pi_pos; have hL2_pos : 0 < L2 := Real.log_pos one_lt_two
  let GammaS : ℝ := 1 / (11 * Real.pi ^ 2); let z₁ : ℝ := 4 / (15 * Real.pi ^ 2 * L2)
  let nu_star : ℝ := 4 * Real.pi ^ 2 * z₁
  let Z_star : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(z₁ : ℂ), 0]
  let S_opt : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hz₁_pos : 0 < z₁ := by dsimp only [z₁]; positivity
  have hnu_nn : 0 ≤ nu_star := by dsimp only [nu_star]; positivity
  have hGammaS_pos : 0 < GammaS := by dsimp only [GammaS]; positivity
  have hZ_psd : Z_star.PosSemidef := posSemidef_diagonal_fin_two hz₁_pos.le le_rfl
  have hZ : Z_star.IsHermitian := hZ_psd.isHermitian
  let D := compositeMatrix 3 H_EH 0 0 nu_star Z_star
  let hDh := isHermitian_compositeMatrix 3 H_EH 0 0 nu_star hZ
  let E_minus : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), -1], ![-1, 1]]
  have hE_minus_vec : E_minus = Matrix.vecMulVec (![1, -1] : Fin 2 → ℂ) (star ![1, -1]) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E_minus, Matrix.vecMulVec_apply]
  have hD_eq : D = ((1 / (3 * L2) : ℝ) : ℂ) • E_minus := by
    change (nu_star : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (0 : ℂ) • (H_EHᴴ * H_EH) -
      Z_star 0 0 • ((targetResponseDeriv 3 2 0)ᴴ * targetResponseDeriv 3 2 0) -
      Z_star 0 1 • ((targetResponseDeriv 3 2 0)ᴴ * targetResponse 3 2 0) -
      star (Z_star 0 1) • ((targetResponse 3 2 0)ᴴ * targetResponseDeriv 3 2 0) -
      Z_star 1 1 • ((targetResponse 3 2 0)ᴴ * targetResponse 3 2 0) =
      ((1 / (3 * L2) : ℝ) : ℂ) • E_minus
    rw [targetResponseDeriv_gram_three_two_zero]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [nu_star, z₁, Z_star, E_minus] <;> field_simp [hpi_pos.ne', hL2_pos.ne'] <;> ring
  have hD_psd : D.PosSemidef := by
    rw [hD_eq, hE_minus_vec]
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul
      (RCLike.ofReal_nonneg.mpr (div_nonneg zero_le_one (mul_nonneg (by norm_num) hL2_pos.le)))
  have hHID_gram : H_IDᴴ * H_ID = E_minus := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H_ID, E_minus, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hrange : LinearMap.range H_IDᴴ.mulVecLin ≤ LinearMap.range D.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    refine ⟨((3 * L2 / 2 : ℝ) : ℂ) • (H_IDᴴ *ᵥ y), ?_⟩
    change D *ᵥ (((3 * L2 / 2 : ℝ) : ℂ) • (H_IDᴴ *ᵥ y)) = H_IDᴴ *ᵥ y
    ext i; fin_cases i <;>
      simp [hD_eq, E_minus, H_ID, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] <;>
      field_simp [hL2_pos.ne'] <;> ring
  have hdual_mem : (0, nu_star, Z_star) ∈ p1DualDomain 3 H_ID H_EH 0 :=
    ⟨le_rfl, hnu_nn, hZ_psd, hD_psd, hrange⟩
  have hD_det : D.det = 0 := by
    rw [hD_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]; simp [E_minus]
  have hsum : compositeRank hDh + compositeNullity hDh = 2 := by
    have htr := congrArg Matrix.trace (compositeQNonnull_outer_add_compositeQNull_outer hDh)
    rw [Matrix.trace_add, Matrix.trace_mul_comm (compositeQNonnull hDh),
      Matrix.trace_mul_comm (compositeQNull hDh), conjTranspose_compositeQNonnull_mul_self,
      conjTranspose_compositeQNull_mul_self] at htr
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.one_apply_eq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at htr
    exact_mod_cast htr
  have hnull_pos : 0 < compositeNullity hDh := by
    by_contra h0
    have hrank2 : compositeRank hDh = 2 := by omega
    let f : Fin 2 → Fin 2 := fun j ↦ (posEigEquiv hDh ⟨j.1, by omega⟩).1
    have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
      Fin.ext (Fin.mk.inj ((posEigEquiv hDh).injective (Subtype.ext h)))
    have hpos_all : ∀ i : Fin 2, 0 < hDh.eigenvalues i := by
      intro i; obtain ⟨j, rfl⟩ := Finite.surjective_of_injective hf_inj i
      exact (Finset.mem_filter.mp (posEigEquiv hDh ⟨j.1, by omega⟩).2).2
    have hprod := hDh.det_eq_prod_eigenvalues
    change D.det = ∏ i : Fin 2, (hDh.eigenvalues i : ℂ) at hprod
    rw [hD_det, Fin.prod_univ_two] at hprod
    rcases mul_eq_zero.mp hprod.symm with h0' | h1'
    · exact (hpos_all 0).ne' (Complex.ofReal_eq_zero.mp h0')
    · exact (hpos_all 1).ne' (Complex.ofReal_eq_zero.mp h1')
  have hrank_eq : compositeRank hDh = 1 := by
    have hrank_ne0 : compositeRank hDh ≠ 0 := by
      intro hr0
      have hspec := eq_compositeQNonnull_mul_sigma_mul_conjTranspose hD_psd
      change D = compositeQNonnull hDh * compositeSigmaNonnull hDh *
        (compositeQNonnull hDh)ᴴ at hspec
      have hD00 : D 0 0 = 0 := by
        rw [hspec]; simp only [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ ↦ absurd k.isLt (by omega)
      have hD00_pos : D 0 0 ≠ 0 := by rw [hD_eq]; simp [E_minus, hL2_pos.ne']
      exact hD00_pos hD00
    omega
  let k₀ : Fin (compositeRank hDh) := ⟨0, by omega⟩
  have hk_all : ∀ k : Fin (compositeRank hDh), k = k₀ := fun k ↦ Fin.ext (by omega)
  let Q1 := compositeQNonnull hDh
  have hQ1_orth : Q1ᴴ * Q1 = 1 := conjTranspose_compositeQNonnull_mul_self hDh
  let σ_D : ℝ := hDh.eigenvalues (posEigEquiv hDh k₀).1
  have hσD_pos : 0 < σ_D := (Finset.mem_filter.mp (posEigEquiv hDh k₀).2).2
  have hD_rank1 : D = (σ_D : ℂ) • (Q1 * Q1ᴴ) := by
    have hspec := eq_compositeQNonnull_mul_sigma_mul_conjTranspose hD_psd
    change D = Q1 * compositeSigmaNonnull hDh * Q1ᴴ at hspec
    have hSigma_eq : compositeSigmaNonnull hDh = (σ_D : ℂ) • 1 := by
      ext i j; rw [hk_all i, hk_all j]; simp [compositeSigmaNonnull_apply, σ_D]
    rw [hspec, hSigma_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hσD_val : σ_D = 2 / (3 * L2) := by
    have htr1 : D.trace = ((2 / (3 * L2) : ℝ) : ℂ) := by
      rw [hD_eq, Matrix.trace_smul, smul_eq_mul]
      have hEtr : E_minus.trace = ((2 : ℝ) : ℂ) := by
        simp [E_minus, Matrix.trace, Fin.sum_univ_two]; norm_num
      rw [hEtr, ← Complex.ofReal_mul]; congr 1; ring
    have htr2 : D.trace = (σ_D : ℂ) := by
      rw [hD_rank1, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm Q1 Q1ᴴ, hQ1_orth]
      have h1tr : (1 : Matrix (Fin (compositeRank hDh)) (Fin (compositeRank hDh)) ℂ).trace = 1 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.one_apply_eq, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, hrank_eq, Nat.cast_one, nsmul_eq_mul, mul_one]
      rw [h1tr, mul_one]
    have heq := congrArg Complex.re (htr1.symm.trans htr2)
    rw [Complex.ofReal_re, Complex.ofReal_re] at heq; exact heq.symm
  have hQ1Q1_eq : Q1 * Q1ᴴ = ((1 / 2 : ℝ) : ℂ) • E_minus := by
    have h1 : (σ_D : ℂ) • (Q1 * Q1ᴴ) = ((1 / (3 * L2) : ℝ) : ℂ) • E_minus :=
      hD_rank1.symm.trans hD_eq
    calc Q1 * Q1ᴴ = ((1 / σ_D : ℝ) : ℂ) • ((σ_D : ℂ) • (Q1 * Q1ᴴ)) := by
          rw [smul_smul, ← Complex.ofReal_mul, one_div_mul_cancel hσD_pos.ne',
            Complex.ofReal_one, one_smul]
      _ = ((1 / σ_D : ℝ) : ℂ) • (((1 / (3 * L2) : ℝ) : ℂ) • E_minus) := by rw [h1]
      _ = ((1 / 2 : ℝ) : ℂ) • E_minus := by
          rw [smul_smul, ← Complex.ofReal_mul]; congr 2; rw [hσD_val]; field_simp [hL2_pos.ne']
  let Sigma_inv := compositeSigmaNonnullInvSqrt hDh
  have hSigma_inv_eq : Sigma_inv = ((1 / Real.sqrt σ_D : ℝ) : ℂ) • 1 := by
    ext i j; rw [hk_all i, hk_all j]; simp [Sigma_inv, compositeSigmaNonnullInvSqrt_apply, σ_D]
  have hSigma_inv_herm : Sigma_invᴴ = Sigma_inv := by
    rw [hSigma_inv_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      RCLike.star_def, Complex.conj_ofReal]
  let H_bar : Matrix (Fin 1) (Fin (compositeRank hDh)) ℂ := H_ID * Q1 * Sigma_inv
  have hHbar_gram : H_barᴴ * H_bar = ((3 * L2 : ℝ) : ℂ) • 1 := by
    have hQHQ : Q1ᴴ * (H_IDᴴ * H_ID) * Q1 = ((2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := by
      rw [hHID_gram]
      have hE_from_Q : E_minus = ((2 : ℝ) : ℂ) • (Q1 * Q1ᴴ) := by
        rw [hQ1Q1_eq, smul_smul, ← Complex.ofReal_mul]; norm_num
      rw [hE_from_Q, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc Q1ᴴ Q1, hQ1_orth,
        Matrix.one_mul, hQ1_orth]
    calc H_barᴴ * H_bar
        = Sigma_invᴴ * (Q1ᴴ * (H_IDᴴ * H_ID) * Q1) * Sigma_inv := by
          dsimp only [H_bar]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Sigma_inv * (((2 : ℝ) : ℂ) • 1) * Sigma_inv := by rw [hSigma_inv_herm, hQHQ]
      _ = ((2 / σ_D : ℝ) : ℂ) • 1 := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSigma_inv_eq, smul_mul_smul,
            smul_smul, Matrix.mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          refine congrArg (fun r : ℝ ↦ (r : ℂ) • (1 : Matrix _ _ ℂ)) ?_
          field_simp [(Real.sqrt_pos.mpr hσD_pos).ne']; exact (Real.sq_sqrt hσD_pos.le).symm
      _ = ((3 * L2 : ℝ) : ℂ) • 1 := by
          refine congrArg (fun r : ℝ ↦ (r : ℂ) • (1 : Matrix _ _ ℂ)) ?_
          rw [hσD_val]; field_simp [hL2_pos.ne']
  let U_p := (exists_unitary_rect_svd H_bar).choose
  let V_p := (exists_unitary_rect_svd H_bar).choose_spec.choose
  have hsvd_bar := (exists_unitary_rect_svd H_bar).choose_spec.choose_spec
  let σ_p : Fin (compositeRank hDh) → ℝ :=
    fun k ↦ (Matrix.toEuclideanLin H_bar).singularValues (k : ℕ)
  let D_p : Matrix (Fin 1) (Fin (compositeRank hDh)) ℂ :=
    Matrix.of fun (j : Fin 1) (i : Fin (compositeRank hDh)) ↦
      if (j : ℕ) = (i : ℕ) then (σ_p i : ℂ) else 0
  change H_bar = (U_p : Matrix (Fin 1) (Fin 1) ℂ) * D_p *
    (V_p : Matrix (Fin (compositeRank hDh)) (Fin (compositeRank hDh)) ℂ)ᴴ at hsvd_bar
  have hUp_left : (U_p : Matrix (Fin 1) (Fin 1) ℂ)ᴴ * (U_p : Matrix (Fin 1) (Fin 1) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U_p.property
  have hVp_right : (V_p : Matrix (Fin (compositeRank hDh)) (Fin (compositeRank hDh)) ℂ) *
      (V_p : Matrix (Fin (compositeRank hDh)) (Fin (compositeRank hDh)) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V_p.property
  have hDp_gram : D_pᴴ * D_p = ((σ_p k₀ ^ 2 : ℝ) : ℂ) • 1 := by
    ext i j; rw [hk_all i, hk_all j]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, D_p, Matrix.of_apply,
      Fin.sum_univ_one, Fin.val_zero, k₀, ↓reduceIte, RCLike.star_def, Complex.conj_ofReal,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; push_cast; ring
  have hσp_sq : σ_p k₀ ^ 2 = 3 * L2 := by
    have h1 : H_barᴴ * H_bar = ((σ_p k₀ ^ 2 : ℝ) : ℂ) • 1 := by
      calc H_barᴴ * H_bar
          = (V_p : Matrix _ _ ℂ) * D_pᴴ * ((U_p : Matrix _ _ ℂ)ᴴ * (U_p : Matrix _ _ ℂ)) *
              D_p * (V_p : Matrix _ _ ℂ)ᴴ := by
            rw [hsvd_bar]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
        _ = (V_p : Matrix _ _ ℂ) * (D_pᴴ * D_p) * (V_p : Matrix _ _ ℂ)ᴴ := by
            rw [hUp_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = ((σ_p k₀ ^ 2 : ℝ) : ℂ) • 1 := by
            rw [hDp_gram, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVp_right]
    have hent := congrArg Complex.re (congrFun (congrFun (hHbar_gram.symm.trans h1) k₀) k₀)
    have hent0 : ((((3 * L2 : ℝ) : ℂ) •
        (1 : Matrix (Fin (compositeRank hDh)) (Fin (compositeRank hDh)) ℂ)) k₀ k₀).re =
        ((((σ_p k₀ ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin (compositeRank hDh)) (Fin (compositeRank hDh)) ℂ)) k₀ k₀).re := hent
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.ofReal_re] at hent0; exact hent0.symm
  have hσp_pos : 0 < σ_p k₀ := by
    have hnn : 0 ≤ σ_p k₀ := (Matrix.toEuclideanLin H_bar).singularValues_nonneg k₀
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0] at hσp_sq; linarith
    · exact hpos
  have hS11_opt : dualSubspaceOptCov H_ID 1 hDh = 1 := by
    let p_tilde : Fin (compositeRank hDh) → ℝ := fun k ↦
      if 0 < σ_p k then max 0 (1 / Real.log 2 - 1 / σ_p k ^ 2) else 0
    change Sigma_inv * ((V_p : Matrix _ _ ℂ) *
      Matrix.diagonal (fun k ↦ (p_tilde k : ℂ)) * (V_p : Matrix _ _ ℂ)ᴴ) * Sigma_inv = 1
    have hdiag_p : Matrix.diagonal (fun k ↦ (p_tilde k : ℂ)) = (σ_D : ℂ) • 1 := by
      ext i j; rw [hk_all i, hk_all j]
      simp only [p_tilde, Matrix.diagonal_apply_eq, hσp_pos, ↓reduceIte, hσp_sq,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have hmax : max 0 (1 / Real.log 2 - 1 / (3 * L2)) = σ_D := by
        change max 0 (1 / L2 - 1 / (3 * L2)) = σ_D; rw [hσD_val, max_eq_right]
        · field_simp [hL2_pos.ne']; ring
        · have h1 : 1 / (3 * L2) ≤ 1 / L2 := one_div_le_one_div_of_le hL2_pos (by linarith)
          linarith
      rw [hmax]
    rw [hdiag_p, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVp_right, hSigma_inv_eq]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul, ← Complex.ofReal_mul]
    have hcancel : 1 / Real.sqrt σ_D * (σ_D * (1 / Real.sqrt σ_D)) = 1 := by
      field_simp [(Real.sqrt_pos.mpr hσD_pos).ne']; exact (Real.sq_sqrt hσD_pos.le).symm
    rw [hcancel, Complex.ofReal_one, one_smul]
  have hS_star_eq : dualOptCovZeroExt H_ID 1 hDh = ((1 / 2 : ℝ) : ℂ) • E_minus := by
    change Q1 * dualSubspaceOptCov H_ID 1 hDh * Q1ᴴ = ((1 / 2 : ℝ) : ℂ) • E_minus
    rw [hS11_opt, Matrix.mul_one, hQ1Q1_eq]
  have hinv_val : (1 : ℝ) / (2 * Complex.normSq (1 : ℂ) * ((1 : ℕ) : ℝ) * GammaS) =
      (11 / 2) * Real.pi ^ 2 := by
    dsimp only [GammaS]; simp only [Complex.normSq_one, Nat.cast_one]; field_simp [hpi_pos.ne']
  have hS_star_not_feas : dualOptCovZeroExt H_ID 1 hDh ∉
      p1SchurFeasible 3 H_EH 0 1 1 1 2 0 GammaS := by
    rintro ⟨_, _, hLMI, _⟩
    have hdiag0 := (RCLike.nonneg_iff.mp (hLMI.diag_nonneg (i := 0))).1
    rw [schurCrbMatrix_apply] at hdiag0; simp only [↓reduceIte] at hdiag0; rw [hS_star_eq] at hdiag0
    have htr_val : (((targetResponseDeriv 3 2 0)ᴴ * targetResponseDeriv 3 2 0 *
        (((1 / 2 : ℝ) : ℂ) • E_minus)).trace).re = (3 / 2) * Real.pi ^ 2 := by
      rw [targetResponseDeriv_gram_three_two_zero, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.re_ofReal_mul]
      have htrE : (Matrix.of ![![(((11 / 4) * Real.pi ^ 2 : ℝ) : ℂ),
            (((5 / 4) * Real.pi ^ 2 : ℝ) : ℂ)],
          ![(((5 / 4) * Real.pi ^ 2 : ℝ) : ℂ),
            (((11 / 4) * Real.pi ^ 2 : ℝ) : ℂ)]] * E_minus).trace.re = 3 * Real.pi ^ 2 := by
        simp only [E_minus, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im]; ring
      rw [htrE]; ring
    rw [htr_val, hinv_val, RCLike.re_eq_complex_re, Complex.ofReal_re] at hdiag0
    have hpi_sq : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi_pos; linarith
  have hill_opt : 0 < (((targetResponse 3 2 0)ᴴ * targetResponse 3 2 0 * S_opt).trace).re := by
    have heq : (((targetResponse 3 2 0)ᴴ * targetResponse 3 2 0 * S_opt).trace).re = 6 := by
      dsimp only [S_opt]; rw [Matrix.mul_one, targetResponse_gram_three_two_zero]
      simp [Matrix.trace, Fin.sum_univ_two]; norm_num
    rw [heq]; norm_num
  have hschur_opt_eq : schurCrbMatrix (NS := 3) 0
      ((1 : ℝ) / (2 * Complex.normSq (1 : ℂ) * ((1 : ℕ) : ℝ) * GammaS)) S_opt =
      Matrix.diagonal ![0, (6 : ℂ)] := by
    rw [hinv_val]
    change schurCrbMatrix (NS := 3) 0 ((11 / 2) * Real.pi ^ 2) 1 = Matrix.diagonal ![0, (6 : ℂ)]
    rw [schurCrbMatrix_three_two_zero_one]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have htr1 : (S_opt.trace).re = 2 := by simp [S_opt, Matrix.trace]
  have hschur_opt_mem : S_opt ∈ p1SchurFeasible 3 H_EH 0 1 1 1 2 0 GammaS := by
    refine ⟨Matrix.PosDef.one.posSemidef, harvestedEnergy_nonneg H_EH Matrix.PosDef.one.posSemidef,
      ?_, by rw [htr1]⟩
    rw [hschur_opt_eq]; exact posSemidef_diagonal_fin_two le_rfl (by norm_num)
  have hfeas_opt_mem : S_opt ∈ p1Feasible 3 H_EH 0 1 1 1 2 0 GammaS := by
    dsimp only [S_opt]
    exact (p1Feasible_iff_p1SchurFeasible 3 (by omega) Nat.one_pos H_EH
      (by simp) one_ne_zero zero_lt_one hGammaS_pos hill_opt).mpr hschur_opt_mem
  have hL_opt_eq : p1Lagrangian 3 H_ID H_EH 0 1 1 1 1 2 0 GammaS S_opt 0 nu_star Z_star =
      achievableRate H_ID 1 S_opt := by
    rw [p1Lagrangian_eq_rate_add_constraints 3 H_ID H_EH 0 1 1 1 1 2 0 GammaS
      Matrix.PosDef.one.isHermitian hZ]
    have hcomp_zero : Matrix.hermTraceInner Z_star
        (schurCrbMatrix (NS := 3) 0
          ((1 : ℝ) / (2 * Complex.normSq (1 : ℂ) * ((1 : ℕ) : ℝ) * GammaS)) S_opt) = 0 := by
      rw [Matrix.hermTraceInner_def, hschur_opt_eq]
      have hmul0 : Z_star * Matrix.diagonal ![0, (6 : ℂ)] = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Z_star, Matrix.mul_apply]
      rw [hmul0, Matrix.trace_zero, Complex.zero_re]
    rw [htr1, hcomp_zero]; simp [S_opt]
  obtain ⟨hdual_max, hdual_uniq⟩ := isMaxOn_p1Lagrangian_dualOptCovZeroExt 3 H_ID H_EH 0 1 1 1
    zero_lt_one 2 0 GammaS hZ hD_psd hrange
  have hL_opt_star : p1Lagrangian 3 H_ID H_EH 0 1 1 1 1 2 0 GammaS S_opt 0 nu_star Z_star =
      p1Lagrangian 3 H_ID H_EH 0 1 1 1 1 2 0 GammaS
        (dualOptCovZeroExt H_ID 1 hDh) 0 nu_star Z_star := by
    refine (hdual_uniq Matrix.PosDef.one.posSemidef).mpr ?_
    change Q1ᴴ * 1 * Q1 = dualSubspaceOptCov H_ID 1 hDh; rw [Matrix.mul_one, hQ1_orth, hS11_opt]
  have hL_max : IsMaxOn (fun S ↦ p1Lagrangian 3 H_ID H_EH 0 1 1 1 1 2 0 GammaS
      S 0 nu_star Z_star) {S | S.PosSemidef} S_opt := by
    intro S hS; change p1Lagrangian 3 H_ID H_EH 0 1 1 1 1 2 0 GammaS S 0 nu_star Z_star ≤
      p1Lagrangian 3 H_ID H_EH 0 1 1 1 1 2 0 GammaS S_opt 0 nu_star Z_star
    rw [hL_opt_star]; exact hdual_max hS
  have hdual_val : achievableRate H_ID 1 S_opt =
      p1DualFunc 3 H_ID H_EH 0 1 1 1 1 2 0 GammaS 0 nu_star Z_star :=
    hL_opt_eq.symm.trans (p1DualFunc_eq_of_isMaxOn 3 H_ID H_EH 0 1 1 1 1 2 0 GammaS
      0 nu_star Z_star Matrix.PosDef.one.posSemidef hL_max).symm
  have hmax_opt : IsMaxOn (achievableRate H_ID 1)
      (p1SchurFeasible 3 H_EH 0 1 1 1 2 0 GammaS) S_opt := by
    intro S hS; change achievableRate H_ID 1 S ≤ achievableRate H_ID 1 S_opt
    have h1 := rate_le_p1Lagrangian_of_mem_p1SchurFeasible 3 H_ID H_EH 0 1 1 1 1 2 0 GammaS
      hS le_rfl hnu_nn hZ_psd
    have h2 : p1Lagrangian 3 H_ID H_EH 0 1 1 1 1 2 0 GammaS S 0 nu_star Z_star ≤
        p1Lagrangian 3 H_ID H_EH 0 1 1 1 1 2 0 GammaS S_opt 0 nu_star Z_star := hL_max hS.1
    linarith
  exact ⟨H_ID, H_EH, 0, 1, 1, 1, 1, 2, 0, GammaS, 0, nu_star, Z_star, hZ, S_opt,
    Nat.one_pos, by simp, one_ne_zero, zero_lt_one, zero_lt_one, hGammaS_pos,
    hdual_mem, hnull_pos, hS_star_not_feas, hfeas_opt_mem, hschur_opt_mem, hmax_opt, hdual_val⟩

end NonVacuityAndRankDeficient

/-! ### Source Discrepancy Counterexamples (`README.md`) -/

section SourceErrata

/-- Rank-one transmit covariance scaled by `√P`: `√P v_max v_max^H`. -/
noncomputable def sqrtPEmaxCov {NEH M : ℕ} (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (P : ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  ((Real.sqrt P : ℝ) : ℂ) •
    Matrix.vecMulVec (dominantRightSingularVec H_EH) (star (dominantRightSingularVec H_EH))

lemma sqrtPEmaxCov_def {NEH M : ℕ} (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (P : ℝ) :
    sqrtPEmaxCov H_EH P = ((Real.sqrt P : ℝ) : ℂ) •
      Matrix.vecMulVec (dominantRightSingularVec H_EH) (star (dominantRightSingularVec H_EH)) :=
  rfl

/-- Counterexample refuting `√P` power scaling for the E-max transmit covariance: for `M = 2`,
`N_EH = 1`, and `H_EH = [1, 0]`, `sqrtPEmaxCov H_EH P` violates the trace budget `tr(S) ≤ P` at
`P = 1/4` (having trace `1/2 > 1/4`) and is feasible yet strictly suboptimal at `P = 4` (having
trace `2 ≤ 4` and strictly smaller harvested energy than `emaxCov H_EH 4`). -/
theorem erratum_emax_sqrtP_counterexample :
    let H_EH : Matrix (Fin 1) (Fin 2) ℂ :=
      Matrix.of fun (_ : Fin 1) j ↦ if j = 0 then (1 : ℂ) else 0
    ((sqrtPEmaxCov H_EH (1 / 4)).PosSemidef ∧
      (1 / 4 : ℝ) < ((sqrtPEmaxCov H_EH (1 / 4)).trace).re) ∧
    ((sqrtPEmaxCov H_EH 4).PosSemidef ∧
      ((sqrtPEmaxCov H_EH 4).trace).re ≤ 4 ∧
      harvestedEnergy H_EH (sqrtPEmaxCov H_EH 4) < harvestedEnergy H_EH (emaxCov H_EH 4)) := by
  intro H_EH
  have htr_sqrt : ∀ P : ℝ, ((sqrtPEmaxCov H_EH P).trace).re = Real.sqrt P := by
    intro P
    rw [sqrtPEmaxCov_def, Matrix.trace_smul, smul_eq_mul, Matrix.trace_vecMulVec, dotProduct_comm,
      star_dotProduct_dominantRightSingularVec two_pos H_EH, mul_one, Complex.ofReal_re]
  have hsqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hsqrt_four : Real.sqrt (4 : ℝ) = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hpsd_sqrt : ∀ P : ℝ, (sqrtPEmaxCov H_EH P).PosSemidef := fun P ↦ by
    rw [sqrtPEmaxCov_def]
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul
      (RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg _))
  refine ⟨⟨hpsd_sqrt (1 / 4), ?_⟩, ⟨hpsd_sqrt 4, ?_, ?_⟩⟩
  · rw [htr_sqrt (1 / 4), hsqrt_quarter]; norm_num
  · rw [htr_sqrt 4, hsqrt_four]; norm_num
  · have hemax_rel : emaxCov H_EH 4 = (2 : ℝ) • sqrtPEmaxCov H_EH 4 := by
      rw [sqrtPEmaxCov_def, hsqrt_four]
      change ((4 : ℝ) : ℂ) • Matrix.vecMulVec (dominantRightSingularVec H_EH)
          (star (dominantRightSingularVec H_EH)) =
        (2 : ℝ) • (((2 : ℝ) : ℂ) • Matrix.vecMulVec (dominantRightSingularVec H_EH)
          (star (dominantRightSingularVec H_EH)))
      ext i j; simp [Complex.real_smul]; ring
    have henergy_rel : harvestedEnergy H_EH (emaxCov H_EH 4) =
        2 * harvestedEnergy H_EH (sqrtPEmaxCov H_EH 4) := by rw [hemax_rel, harvestedEnergy_smul]
    let S_test : Matrix (Fin 2) (Fin 2) ℂ :=
      ((4 : ℝ) : ℂ) • Matrix.vecMulVec (![1, 0] : Fin 2 → ℂ) (star ![1, 0])
    have hStest_psd : S_test.PosSemidef :=
      (Matrix.posSemidef_vecMulVec_self_star _).smul (RCLike.ofReal_nonneg.mpr (by norm_num))
    have hStest_tr : (S_test.trace).re ≤ 4 := by
      have htr : (S_test.trace).re = 4 := by
        simp only [S_test, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.smul_apply,
          Matrix.vecMulVec_apply, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, smul_eq_mul, star_one, star_zero, mul_one, mul_zero,
          Complex.ofReal_re, add_zero]
      linarith
    have hStest_energy : harvestedEnergy H_EH S_test = 4 := by
      rw [harvestedEnergy_def]
      simp only [H_EH, S_test, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul,
        star_one, star_zero, mul_one, mul_zero, add_zero]
      norm_num
    have hmax := isMaxOn_harvestedEnergy_emaxCov H_EH 4 ⟨hStest_psd, hStest_tr⟩
    change harvestedEnergy H_EH S_test ≤ harvestedEnergy H_EH (emaxCov H_EH 4) at hmax
    linarith

/-- Unconjugated real-collapsed fourth subgradient coordinate `(w + w^†) + j (w - w^†) =
2 (Re w - Im w)`, which is purely real rather than the complex conjugate `2 w^†`. -/
noncomputable def sourcePaperSubgradFourthEntry (w : ℂ) : ℂ :=
  (w + star w) + Complex.I * (w - star w)

lemma sourcePaperSubgradFourthEntry_def (w : ℂ) :
    sourcePaperSubgradFourthEntry w = (w + star w) + Complex.I * (w - star w) := rfl

private lemma re_imag_pert_mul_sourcePaperSubgradFourthEntry (δ : ℝ) (w : ℂ) :
    (star (-Complex.I * (δ : ℂ)) * sourcePaperSubgradFourthEntry w).re = 0 := by
  have him : (sourcePaperSubgradFourthEntry w).im = 0 := by
    rw [sourcePaperSubgradFourthEntry_def]; simp
  set r := sourcePaperSubgradFourthEntry w
  have hr_eq : r = ((r.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
  have hstar : star (-Complex.I * (δ : ℂ)) = Complex.I * (δ : ℂ) := by simp
  rw [hstar, hr_eq]
  have hmul : Complex.I * (δ : ℂ) * ((r.re : ℝ) : ℂ) = (((δ * r.re : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [hmul, Complex.re_ofReal_mul, Complex.I_re, mul_zero]

private lemma compositeMatrix_erratum_diag (delta : ℝ) :
    let H_EH : Matrix (Fin 1) (Fin 2) ℂ :=
      Matrix.of fun (_ : Fin 1) j ↦ if j = 0 then (1 : ℂ) else -2
    let Z : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![(4 : ℂ), -Complex.I * (delta : ℂ)],
        ![Complex.I * (delta : ℂ), ((Real.pi ^ 2 : ℝ) : ℂ)]]
    compositeMatrix 3 H_EH 0 (4 * Real.pi ^ 2) (30 * Real.pi ^ 2 + 2) Z =
      Matrix.diagonal ![((12 * Real.pi ^ 2 + 2 - 3 * Real.pi * delta : ℝ) : ℂ),
        ((2 + 3 * Real.pi * delta : ℝ) : ℂ)] := by
  intro H_EH Z
  change ((30 * Real.pi ^ 2 + 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    ((4 * Real.pi ^ 2 : ℝ) : ℂ) • (H_EHᴴ * H_EH) -
    Z 0 0 • ((targetResponseDeriv 3 2 0)ᴴ * targetResponseDeriv 3 2 0) -
    Z 0 1 • ((targetResponseDeriv 3 2 0)ᴴ * targetResponse 3 2 0) -
    star (Z 0 1) • ((targetResponse 3 2 0)ᴴ * targetResponseDeriv 3 2 0) -
    Z 1 1 • ((targetResponse 3 2 0)ᴴ * targetResponse 3 2 0) =
    Matrix.diagonal ![((12 * Real.pi ^ 2 + 2 - 3 * Real.pi * delta : ℝ) : ℂ),
      ((2 + 3 * Real.pi * delta : ℝ) : ℂ)]
  rw [targetResponseDeriv_gram_three_two_zero,
    targetResponseDeriv_mul_targetResponse_three_two_zero,
    targetResponse_mul_targetResponseDeriv_three_two_zero,
    targetResponse_gram_three_two_zero]
  have hI1 : -Complex.I * (delta : ℂ) * (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) =
      ((3 * Real.pi / 2 * delta : ℝ) : ℂ) := by
    calc -Complex.I * (delta : ℂ) * (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ))
        = (-Complex.I * Complex.I) * ((delta : ℂ) * ((3 * Real.pi / 2 : ℝ) : ℂ)) := by ring
      _ = ((3 * Real.pi / 2 * delta : ℝ) : ℂ) := by
          rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul, ← Complex.ofReal_mul]; congr 1; ring
  have hI2 : Complex.I * (delta : ℂ) * (-Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) =
      ((3 * Real.pi / 2 * delta : ℝ) : ℂ) := by rw [← hI1]; ring
  have hI3 : -Complex.I * (delta : ℂ) * (-Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) =
      -((3 * Real.pi / 2 * delta : ℝ) : ℂ) := by
    calc -Complex.I * (delta : ℂ) * (-Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ))
        = (Complex.I * Complex.I) * ((delta : ℂ) * ((3 * Real.pi / 2 : ℝ) : ℂ)) := by ring
      _ = -((3 * Real.pi / 2 * delta : ℝ) : ℂ) := by
          rw [Complex.I_mul_I, neg_one_mul, ← Complex.ofReal_mul]; congr 2; ring
  have hI4 : Complex.I * (delta : ℂ) * (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) =
      -((3 * Real.pi / 2 * delta : ℝ) : ℂ) := by rw [← hI3]; ring
  have hstar2 : (starRingEnd ℂ) (2 : ℂ) = 2 := star_ofNat 2
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Z, H_EH, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq, smul_eq_mul,
      Fin.sum_univ_one, Fin.mk_zero, ↓reduceIte, mul_one, star_one, star_mul', RCLike.star_def,
      map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]; rw [hI1, hI2]; push_cast; ring
  · simp [Z, H_EH, Matrix.mul_apply, Matrix.conjTranspose_apply]; ring
  · simp [Z, H_EH, Matrix.mul_apply, Matrix.conjTranspose_apply]; ring
  · simp only [Z, H_EH, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq, smul_eq_mul,
      Fin.sum_univ_one, Fin.mk_one, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, mul_one,
      star_neg, star_mul', RCLike.star_def, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    rw [hI3, hI4, hstar2]; push_cast; ring

/-- Counterexample refuting the real-collapsed fourth subgradient coordinate
`sourcePaperSubgradFourthEntry`: constructs an explicit MIMO ISAC-SWIPT system
(`M = 2, N_S = 3, N_ID = 2, N_EH = 1, θ = 0`) and valid dual/eigenvalue points `(λ₀, ν₀, Z₀)`,
`(λ₀, ν₀, Z)`, and `(Z₀', Z')` such that `(w + w^†) + j (w - w^†)` strictly violates all three
subgradient inequalities for `p1DualFunc`, `-hD.minEigenvalue`, and `-hZ.minEigenvalue`. -/
theorem erratum_subgradient_fourth_coord_counterexample :
    ∃ (H_ID : Matrix (Fin 2) (Fin 2) ℂ) (H_EH : Matrix (Fin 1) (Fin 2) ℂ)
      (theta : ℝ) (alpha : ℂ) (L : ℕ)
      (sigmaSSq sigmaIDSq P GammaEH GammaS lam₀ nu₀ : ℝ)
      (Z₀ Z : Matrix (Fin 2) (Fin 2) ℂ) (hZ₀ : Z₀.IsHermitian) (hZ : Z.IsHermitian)
      (S_star : Matrix (Fin 2) (Fin 2) ℂ) (q₁ : Fin 2 → ℂ)
      (Z₀' Z' : Matrix (Fin 2) (Fin 2) ℂ) (hZ₀' : Z₀'.IsHermitian) (hZ' : Z'.IsHermitian)
      (q₂ : Fin 2 → ℂ),
      0 < L ∧ Real.cos theta ≠ 0 ∧ alpha ≠ 0 ∧ 0 < sigmaSSq ∧ 0 < sigmaIDSq ∧ 0 < GammaS ∧
      (lam₀, nu₀, Z₀) ∈ p1DualDomain 3 H_ID H_EH theta ∧
      (lam₀, nu₀, Z) ∈ p1DualDomain 3 H_ID H_EH theta ∧
      S_star.PosSemidef ∧
      IsMaxOn (fun S ↦ p1Lagrangian 3 H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
        GammaEH GammaS S lam₀ nu₀ Z₀) {S | S.PosSemidef} S_star ∧
      star q₁ ⬝ᵥ q₁ = 1 ∧
      (star q₁ ⬝ᵥ (compositeMatrix 3 H_EH theta lam₀ nu₀ Z₀ *ᵥ q₁)).re =
        (isHermitian_compositeMatrix 3 H_EH theta lam₀ nu₀ hZ₀).minEigenvalue ∧
      Z₀'.PosSemidef ∧ Z'.PosSemidef ∧
      star q₂ ⬝ᵥ q₂ = 1 ∧
      (star q₂ ⬝ᵥ (Z₀' *ᵥ q₂)).re = hZ₀'.minEigenvalue ∧
      let A := targetResponse 3 2 theta
      let Adot := targetResponseDeriv 3 2 theta
      let invGammaS1 := sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS)
      let g := p1DualFunc 3 H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
      let hD₀ := isHermitian_compositeMatrix 3 H_EH theta lam₀ nu₀ hZ₀
      let hD := isHermitian_compositeMatrix 3 H_EH theta lam₀ nu₀ hZ
      let g4_dual := sourcePaperSubgradFourthEntry ((Adotᴴ * A * S_star).trace)
      let g4_D := sourcePaperSubgradFourthEntry (star q₁ ⬝ᵥ ((Adotᴴ * A) *ᵥ q₁))
      let g4_Z := -(star (q₂ 0) * q₂ 1 + star (q₂ 1) * q₂ 0) -
        Complex.I * (star (q₂ 0) * q₂ 1 - star (q₂ 1) * q₂ 0)
      g lam₀ nu₀ Z <
        g lam₀ nu₀ Z₀ +
          (lam₀ - lam₀) * (((H_EHᴴ * H_EH * S_star).trace).re - GammaEH) +
          (nu₀ - nu₀) * (P - (S_star.trace).re) +
          ((Z 0 0).re - (Z₀ 0 0).re) * (((Adotᴴ * Adot * S_star).trace).re - invGammaS1) +
          (star (Z 0 1 - Z₀ 0 1) * g4_dual).re +
          ((Z 1 1).re - (Z₀ 1 1).re) * (((Aᴴ * A * S_star).trace).re) ∧
      -hD.minEigenvalue <
        -hD₀.minEigenvalue +
          (lam₀ - lam₀) * (star q₁ ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ q₁)).re +
          (nu₀ - nu₀) * (-1) +
          ((Z 0 0).re - (Z₀ 0 0).re) * (star q₁ ⬝ᵥ ((Adotᴴ * Adot) *ᵥ q₁)).re +
          (star (Z 0 1 - Z₀ 0 1) * g4_D).re +
          ((Z 1 1).re - (Z₀ 1 1).re) * (star q₁ ⬝ᵥ ((Aᴴ * A) *ᵥ q₁)).re ∧
      -hZ'.minEigenvalue <
        -hZ₀'.minEigenvalue +
          (lam₀ - lam₀) * 0 + (nu₀ - nu₀) * 0 +
          ((Z' 0 0).re - (Z₀' 0 0).re) * (-Complex.normSq (q₂ 0)) +
          (star (Z' 0 1 - Z₀' 0 1) * g4_Z).re +
          ((Z' 1 1).re - (Z₀' 1 1).re) * (-Complex.normSq (q₂ 1)) := by
  let H_ID : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
  let H_EH : Matrix (Fin 1) (Fin 2) ℂ :=
    Matrix.of fun (_ : Fin 1) j ↦ if j = 0 then (1 : ℂ) else -2
  let lam₀ : ℝ := 4 * Real.pi ^ 2; let nu₀ : ℝ := 30 * Real.pi ^ 2 + 2
  let Z₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![(4 : ℂ), -Complex.I * ((0 : ℝ) : ℂ)],
      ![Complex.I * ((0 : ℝ) : ℂ), ((Real.pi ^ 2 : ℝ) : ℂ)]]
  let Z : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![(4 : ℂ), -Complex.I * ((1 / (3 * Real.pi) : ℝ) : ℂ)],
      ![Complex.I * ((1 / (3 * Real.pi) : ℝ) : ℂ), ((Real.pi ^ 2 : ℝ) : ℂ)]]
  have hpi : 3 < Real.pi := Real.pi_gt_three; have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hZ₀_eq_diag : Z₀ = Matrix.diagonal ![(4 : ℂ), ((Real.pi ^ 2 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z₀]
  have hZ₀_pd : Z₀.PosDef := by
    rw [hZ₀_eq_diag]; exact posDef_diagonal_fin_two (by norm_num) (by positivity)
  have hZ₀_herm : Z₀.IsHermitian := hZ₀_pd.isHermitian
  have hZ_herm : Z.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z, Matrix.conjTranspose_apply]
  have hZ_psd : Z.PosSemidef := by
    refine posSemidef_fin_two_of_herm_re hZ_herm ?_ ?_
    · have htr_eq : Z.trace = ((4 + Real.pi ^ 2 : ℝ) : ℂ) := by
        simp only [Z, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; push_cast; ring
      rw [htr_eq, Complex.ofReal_re]; positivity
    · rw [Matrix.det_fin_two]
      have hdet_eq : Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0 =
          ((4 * Real.pi ^ 2 - (1 / (3 * Real.pi)) ^ 2 : ℝ) : ℂ) := by
        simp only [Z, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        have hI : (-Complex.I * ((1 / (3 * Real.pi) : ℝ) : ℂ)) *
            (Complex.I * ((1 / (3 * Real.pi) : ℝ) : ℂ)) = ((1 / (3 * Real.pi) : ℝ) : ℂ) ^ 2 := by
          calc (-Complex.I * ((1 / (3 * Real.pi) : ℝ) : ℂ)) *
                (Complex.I * ((1 / (3 * Real.pi) : ℝ) : ℂ))
              = (-Complex.I * Complex.I) * ((1 / (3 * Real.pi) : ℝ) : ℂ) ^ 2 := by ring
            _ = ((1 / (3 * Real.pi) : ℝ) : ℂ) ^ 2 := by
                rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]
        rw [hI]; push_cast; ring
      rw [hdet_eq, Complex.ofReal_re]
      have h1 : (1 / (3 * Real.pi)) ^ 2 < 1 := by
        have hlt1 : 1 / (3 * Real.pi) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        nlinarith [div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ 3 * Real.pi)]
      nlinarith
  let D₀ := compositeMatrix 3 H_EH 0 lam₀ nu₀ Z₀; let D := compositeMatrix 3 H_EH 0 lam₀ nu₀ Z
  have hD₀_eq : D₀ = Matrix.diagonal ![((12 * Real.pi ^ 2 + 2 : ℝ) : ℂ), ((2 : ℝ) : ℂ)] := by
    have h := compositeMatrix_erratum_diag 0; dsimp only at h
    change compositeMatrix 3 H_EH 0 (4 * Real.pi ^ 2) (30 * Real.pi ^ 2 + 2) Z₀ = _
    rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hD_eq : D = Matrix.diagonal ![((12 * Real.pi ^ 2 + 1 : ℝ) : ℂ), ((3 : ℝ) : ℂ)] := by
    have h := compositeMatrix_erratum_diag (1 / (3 * Real.pi)); dsimp only at h
    change compositeMatrix 3 H_EH 0 (4 * Real.pi ^ 2) (30 * Real.pi ^ 2 + 2) Z = _
    have hv0 : 12 * Real.pi ^ 2 + 2 - 3 * Real.pi * (1 / (3 * Real.pi)) =
        12 * Real.pi ^ 2 + 1 := by field_simp [hpi_pos.ne']; ring
    have hv1 : 2 + 3 * Real.pi * (1 / (3 * Real.pi)) = 3 := by field_simp [hpi_pos.ne']; ring
    rw [h, hv0, hv1]
  have hD₀_pd : D₀.PosDef := by
    rw [hD₀_eq]; exact posDef_diagonal_fin_two (by positivity) (by norm_num)
  have hD_pd : D.PosDef := by
    rw [hD_eq]; exact posDef_diagonal_fin_two (by positivity) (by norm_num)
  have hdual₀ : (lam₀, nu₀, Z₀) ∈ p1DualDomain 3 H_ID H_EH 0 :=
    ⟨by dsimp only [lam₀]; positivity, by dsimp only [nu₀]; positivity, hZ₀_pd.posSemidef,
      hD₀_pd.posSemidef, by rw [range_mulVecLin_eq_top_of_posDef hD₀_pd]; exact le_top⟩
  have hdual : (lam₀, nu₀, Z) ∈ p1DualDomain 3 H_ID H_EH 0 :=
    ⟨by dsimp only [lam₀]; positivity, by dsimp only [nu₀]; positivity, hZ_psd,
      hD_pd.posSemidef, by rw [range_mulVecLin_eq_top_of_posDef hD_pd]; exact le_top⟩
  have h2_lt_e1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h3log2_lt4 : 3 * Real.log 2 < 4 := by
    have hpow : (2 : ℝ) ^ 3 < Real.exp 4 := by
      have h16 : (16 : ℝ) < Real.exp 1 ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ < Real.exp 1 ^ 4 := pow_lt_pow_left₀ h2_lt_e1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h16; linarith
    have hlog := Real.log_lt_log (by norm_num) hpow
    rwa [Real.log_pow, Nat.cast_ofNat, Real.log_exp] at hlog
  have h4div_le8 : 4 / Real.log 2 ≤ 8 := by rw [div_le_iff₀ hlog2_pos]; linarith
  let x₁ : ℝ := 1 / (2 * Real.log 2) - 1 / 4; let x₁' : ℝ := 1 / (3 * Real.log 2) - 1 / 4
  have hx₁'_pos : 0 < x₁' := by
    dsimp only [x₁']
    have hgt : (1 : ℝ) / 4 < 1 / (3 * Real.log 2) :=
      one_div_lt_one_div_of_lt (by positivity) h3log2_lt4; linarith
  let S_star : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, (x₁ : ℂ)]
  let S_prime : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, (x₁' : ℂ)]
  have hS_star_psd : S_star.PosSemidef := by
    refine posSemidef_diagonal_fin_two le_rfl ?_; dsimp only [x₁]
    have hgt : (1 : ℝ) / 4 < 1 / (2 * Real.log 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith); linarith
  have hS_prime_psd : S_prime.PosSemidef := posSemidef_diagonal_fin_two le_rfl hx₁'_pos.le
  have hmax_S_star := isMaxOn_lagrangian_two_two_diag H_EH 0 1 1 1 2 0 1 lam₀ nu₀ Z₀
    two_pos hD₀_eq (by nlinarith) (by linarith)
  have hmax_S_prime := isMaxOn_lagrangian_two_two_diag H_EH 0 1 1 1 2 0 1 lam₀ nu₀ Z
    (by norm_num) hD_eq (by nlinarith) h3log2_lt4
  have hg₀_eq := p1DualFunc_eq_of_isMaxOn 3 H_ID H_EH 0 1 1 1 1 2 0 1 lam₀ nu₀ Z₀
    hS_star_psd hmax_S_star
  have hg_eq := p1DualFunc_eq_of_isMaxOn 3 H_ID H_EH 0 1 1 1 1 2 0 1 lam₀ nu₀ Z
    hS_prime_psd hmax_S_prime
  have hg_lt : p1DualFunc 3 H_ID H_EH 0 1 1 1 1 2 0 1 lam₀ nu₀ Z <
      p1DualFunc 3 H_ID H_EH 0 1 1 1 1 2 0 1 lam₀ nu₀ Z₀ := by
    rw [hg_eq, hg₀_eq]
    have hle : p1Lagrangian 3 H_ID H_EH 0 1 1 1 1 2 0 1 S_prime lam₀ nu₀ Z₀ ≤
        p1Lagrangian 3 H_ID H_EH 0 1 1 1 1 2 0 1 S_star lam₀ nu₀ Z₀ := hmax_S_star hS_prime_psd
    have hlt : p1Lagrangian 3 H_ID H_EH 0 1 1 1 1 2 0 1 S_prime lam₀ nu₀ Z <
        p1Lagrangian 3 H_ID H_EH 0 1 1 1 1 2 0 1 S_prime lam₀ nu₀ Z₀ := by
      rw [p1Lagrangian_def, p1Lagrangian_def]
      have hD_tr1 : (D * S_prime).trace.re = 3 * x₁' := by
        rw [hD_eq, re_trace_diagonal_fin_two_mul]; simp [S_prime]
      have hD₀_tr1 : (D₀ * S_prime).trace.re = 2 * x₁' := by
        rw [hD₀_eq, re_trace_diagonal_fin_two_mul]; simp [S_prime]
      have hZ00_eq : (Z 0 0).re = (Z₀ 0 0).re := by simp [Z, Z₀]
      change achievableRate H_ID 1 S_prime - (D * S_prime).trace.re - lam₀ * 0 + nu₀ * 2 -
          (Z 0 0).re * (1 / (2 * Complex.normSq 1 * ((1 : ℕ) : ℝ) * 1)) <
        achievableRate H_ID 1 S_prime - (D₀ * S_prime).trace.re - lam₀ * 0 + nu₀ * 2 -
          (Z₀ 0 0).re * (1 / (2 * Complex.normSq 1 * ((1 : ℕ) : ℝ) * 1))
      rw [hD_tr1, hD₀_tr1, hZ00_eq]; linarith
    exact hlt.trans_le hle
  let q₁ : Fin 2 → ℂ := ![0, 1]
  have hq₁_norm : star q₁ ⬝ᵥ q₁ = 1 := by simp [q₁, dotProduct, Fin.sum_univ_two]
  have hD₀_min : (isHermitian_compositeMatrix 3 H_EH 0 lam₀ nu₀ hZ₀_herm).minEigenvalue = 2 := by
    have h1 := minEigenvalue_diagonal_fin_two_of_ge (a := 12 * Real.pi ^ 2 + 2) (b := 2)
      (by nlinarith)
    exact (Matrix.IsHermitian.minEigenvalue_congr hD₀_eq _ _).trans h1
  have hq₁_eig : (star q₁ ⬝ᵥ (compositeMatrix 3 H_EH 0 lam₀ nu₀ Z₀ *ᵥ q₁)).re =
      (isHermitian_compositeMatrix 3 H_EH 0 lam₀ nu₀ hZ₀_herm).minEigenvalue := by
    rw [hD₀_min]; change (star q₁ ⬝ᵥ (D₀ *ᵥ q₁)).re = 2
    rw [hD₀_eq]; simp [q₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hD_min : (isHermitian_compositeMatrix 3 H_EH 0 lam₀ nu₀ hZ_herm).minEigenvalue = 3 := by
    have h1 := minEigenvalue_diagonal_fin_two_of_ge (a := 12 * Real.pi ^ 2 + 1) (b := 3)
      (by nlinarith)
    exact (Matrix.IsHermitian.minEigenvalue_congr hD_eq _ _).trans h1
  let Z₀' : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), Complex.I], ![-Complex.I, 1]]
  let Z' : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hZ₀'_herm : Z₀'.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z₀', Matrix.conjTranspose_apply]
  have hZ'_herm : Z'.IsHermitian := Matrix.isHermitian_one
  have hZ₀'_psd : Z₀'.PosSemidef := by
    refine posSemidef_fin_two_of_herm_re hZ₀'_herm ?_ ?_
    · simp [Z₀', Matrix.trace_fin_two]
    · simp [Z₀', Matrix.det_fin_two, Complex.I_mul_I]
  let q₂ : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)]
  have hsq2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; exact (Real.sq_sqrt zero_le_two).symm
  have ht1 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
      Complex.I * ((1 / 2 : ℝ) : ℂ) := by
    calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ))
        = Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by ring
      _ = Complex.I * ((1 / 2 : ℝ) : ℂ) := by rw [hsq2]
  have ht2 : -Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
      -Complex.I * ((1 / 2 : ℝ) : ℂ) := by
    calc -Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)
        = -Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by ring
      _ = -Complex.I * ((1 / 2 : ℝ) : ℂ) := by rw [hsq2]
  have hstar_q21 : (starRingEnd ℂ) (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
      -Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by simp [Complex.conj_I]
  have hq₂_norm : star q₂ ⬝ᵥ q₂ = 1 := by
    simp only [q₂, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.star_def, Complex.conj_ofReal]
    rw [hstar_q21]
    calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
          (-Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ))
        = ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
          (-Complex.I * Complex.I) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by ring
      _ = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul, hsq2]; norm_num
  have hZ₀'q₂ : Z₀' *ᵥ q₂ = 0 := by
    ext i; fin_cases i
    · simp only [Z₀', q₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]
      calc (1 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
            Complex.I * (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ))
          = ((1 / Real.sqrt 2 : ℝ) : ℂ) +
            (Complex.I * Complex.I) * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by ring
        _ = 0 := by rw [Complex.I_mul_I]; ring
    · simp [Z₀', q₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hZ₀'_min : hZ₀'_herm.minEigenvalue = 0 := by
    refine le_antisymm ?_ ?_
    · have hray := minEigenvalue_le_re_dotProduct hZ₀'_herm hq₂_norm
      rw [hZ₀'q₂, dotProduct_zero, Complex.zero_re] at hray; exact hray
    · refine le_minEigenvalue_of_sub_smul_posSemidef two_pos hZ₀'_herm 0 ?_; simpa using hZ₀'_psd
  have hq₂_eig : (star q₂ ⬝ᵥ (Z₀' *ᵥ q₂)).re = hZ₀'_herm.minEigenvalue := by
    rw [hZ₀'q₂, dotProduct_zero, Complex.zero_re, hZ₀'_min]
  have hZ'_min : hZ'_herm.minEigenvalue = 1 :=
    Matrix.IsHermitian.minEigenvalue_one
  have hZdiff : Z 0 1 - Z₀ 0 1 = -Complex.I * ((1 / (3 * Real.pi) : ℝ) : ℂ) := by simp [Z, Z₀]
  have hZ00_eq : (Z 0 0).re - (Z₀ 0 0).re = 0 := by simp [Z, Z₀]
  have hZ11_eq : (Z 1 1).re - (Z₀ 1 1).re = 0 := by simp [Z, Z₀]
  refine ⟨H_ID, H_EH, 0, 1, 1, 1, 1, 2, 0, 1, lam₀, nu₀,
    Z₀, Z, hZ₀_herm, hZ_herm, S_star, q₁, Z₀', Z', hZ₀'_herm, hZ'_herm, q₂,
    Nat.one_pos, by simp, one_ne_zero, zero_lt_one, zero_lt_one, zero_lt_one,
    hdual₀, hdual, hS_star_psd, hmax_S_star, hq₁_norm, hq₁_eig,
    hZ₀'_psd, Matrix.PosDef.one.posSemidef, hq₂_norm, hq₂_eig, ?_, ?_, ?_⟩
  · have hre_dual := hZdiff ▸ re_imag_pert_mul_sourcePaperSubgradFourthEntry (1 / (3 * Real.pi))
      (((targetResponseDeriv 3 2 0)ᴴ * targetResponse 3 2 0 * S_star).trace)
    rw [sub_self, zero_mul, sub_self, zero_mul, hZ00_eq, zero_mul, hre_dual, hZ11_eq, zero_mul]
    linarith [hg_lt]
  · have hre_D := hZdiff ▸ re_imag_pert_mul_sourcePaperSubgradFourthEntry (1 / (3 * Real.pi))
      (star q₁ ⬝ᵥ (((targetResponseDeriv 3 2 0)ᴴ * targetResponse 3 2 0) *ᵥ q₁))
    rw [sub_self, zero_mul, sub_self, zero_mul, hZ00_eq, zero_mul, hre_D, hZ11_eq, zero_mul,
      hD_min, hD₀_min]; norm_num
  · have hg4_Z_val : -(star (q₂ 0) * q₂ 1 + star (q₂ 1) * q₂ 0) -
        Complex.I * (star (q₂ 0) * q₂ 1 - star (q₂ 1) * q₂ 0) = 1 := by
      simp only [q₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        RCLike.star_def, Complex.conj_ofReal]
      rw [hstar_q21, ht1, ht2]; ring_nf; simp [Complex.I_sq]
    have hre_Z : (star (Z' 0 1 - Z₀' 0 1) *
        (-(star (q₂ 0) * q₂ 1 + star (q₂ 1) * q₂ 0) -
          Complex.I * (star (q₂ 0) * q₂ 1 - star (q₂ 1) * q₂ 0))).re = 0 := by
      rw [hg4_Z_val, mul_one]; simp [Z', Z₀']
    have hZ'00 : (Z' 0 0).re - (Z₀' 0 0).re = 0 := by simp [Z', Z₀']
    have hZ'11 : (Z' 1 1).re - (Z₀' 1 1).re = 0 := by simp [Z', Z₀']
    rw [sub_self, zero_mul, sub_self, zero_mul, hZ'00, zero_mul, hre_Z, hZ'11, zero_mul,
      hZ'_min, hZ₀'_min]; norm_num

end SourceErrata

end Papers.arxiv_2210_16716
