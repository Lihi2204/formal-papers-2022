module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong Tian, Zhengchuan Chen, Min Wang,
   Yunjian Jia, Wanli Wen, "Reconfigurable Intelligent Surface-Aided Spectrum Sharing Coexisting
   with Multiple Primary Networks", arXiv:2203.00508 (v1), https://arxiv.org/abs/2203.00508.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_00508.SystemModel
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases

/-!
# Alternating Optimization Subproblems P1–P4

Formalizes the Section III alternating optimization (AO) subproblem equivalences of Tian et al.
(`arXiv:2203.00508v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Active beamforming subproblem P1 and SOCP reformulation P3**: objectives `p1Objective` and
`p3Objective`, phase-aligned feasible
   set `p3BeamFeasibleSet`, common-phase invariance `p1_phase_invariance`, global optimality
   equivalence `p1_optimal_iff_p3_optimal`, and convexity/concavity of P3
   (`convex_p3BeamFeasibleSet`, `concaveOn_p3Objective`).
2. **RIS reflection subproblem P2 and epigraph reformulation P4**: non-concavity witness
`p2Objective_not_concaveOn`,
   objectives `p2Objective` and `p4Objective`, epigraph domain `p4Domain`, forward equivalence
   `p2_optimal_to_p4_optimal`, active epigraph bound `p4_optimal_active_epigraph`, backward
   equivalence `p4_optimal_to_p2_optimal`, and counterexample witness
   `p4_optimal_active_epigraph_erratum_witness` for vanishing signal numerator.

## Main declarations

* `Papers.arxiv_2203_00508.p1Objective`, `Papers.arxiv_2203_00508.p3Objective`,
  `Papers.arxiv_2203_00508.p3BeamFeasibleSet`, `Papers.arxiv_2203_00508.p1_phase_invariance`,
  `Papers.arxiv_2203_00508.p3_optimal_nonneg_and_p1_optimal`,
  `Papers.arxiv_2203_00508.p1_optimal_iff_p3_optimal`,
  `Papers.arxiv_2203_00508.convex_p0BeamFeasibleSet`,
  `Papers.arxiv_2203_00508.convex_p3BeamFeasibleSet`,
  `Papers.arxiv_2203_00508.concaveOn_p3Objective`
* `Papers.arxiv_2203_00508.p2Objective`, `Papers.arxiv_2203_00508.p2Objective_not_concaveOn`,
  `Papers.arxiv_2203_00508.p4Objective`, `Papers.arxiv_2203_00508.p4Domain`,
  `Papers.arxiv_2203_00508.p2_optimal_to_p4_optimal`,
  `Papers.arxiv_2203_00508.p4_optimal_active_epigraph`,
  `Papers.arxiv_2203_00508.p4_optimal_to_p2_optimal`,
  `Papers.arxiv_2203_00508.p4_optimal_active_epigraph_erratum_witness`

## Source correspondence

* `RISSS_arx_tz.tex` lines 169–242: non-concavity of P2, subproblems P1, P2, P3, P4,
  P4', and the `IEEEproof` of P2 ↔ P4 equivalence (lines 217–242). Section III-B's
  perspective convexity, Wirtinger/Fréchet derivatives, and GLD Algorithm 1 continue in
  `Papers.arxiv_2203_00508.GldAlgorithm`.

## Formalization notes

* Uses the corrected `augReflectingVec` convention from `SystemModel.lean` (`RISSS_arx_tz.tex`
  line 153).
* In `RISSS_arx_tz.tex` lines 232–233 (`IEEEproof` of P2 ↔ P4 equivalence), the backward step
  asserts that every optimal solution `(\hat{\bm{\theta}}_2, t_2)` of P4 satisfies
  `t_2 = \hat{\bm{\theta}}_2^H (\sum_{j=1}^J P_j \tilde{\mathbf{\Phi}}_{j,b}) \hat{\bm{\theta}}_2`.
  When the optimal numerator vanishes (`\hat{\bm{\theta}}_2^H \hat{\mathbf{H}}_s \mathbf{v}_s = 0`),
  the P4 objective is identically `0` for all `t_2 > 0`, so `t_2` need not equal the lower bound
  (`p4_optimal_active_epigraph_erratum_witness`), although `\hat{\bm{\theta}}_2` still maximizes P2
  (`p4_optimal_to_p2_optimal`). `p4_optimal_active_epigraph` states the active epigraph equality
  under the explicit nonzero-numerator hypothesis
  `\hat{\bm{\theta}}_2^H \hat{\mathbf{H}}_s \mathbf{v}_s \neq 0`.
-/

namespace Papers.arxiv_2203_00508

open scoped BigOperators Matrix ComplexOrder

public section

/-! ### 1. Active Beamforming Subproblem P1 and SOCP Reformulation P3 -/

/-- Objective of the active beamforming subproblem P1. -/
noncomputable def p1Objective {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (θ_hat : EuclideanSpace ℂ (Fin (N + 1)))
    (v_s : EuclideanSpace ℂ (Fin M)) : ℝ :=
  liftedSir H_hat_s Φ_tot θ_hat v_s

/-- Definitional unfolding of `p1Objective`. -/
theorem p1Objective_def {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (θ_hat : EuclideanSpace ℂ (Fin (N + 1)))
    (v_s : EuclideanSpace ℂ (Fin M)) :
    p1Objective H_hat_s Φ_tot θ_hat v_s =
      ‖star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 / hermitianQuadForm Φ_tot θ_hat := by
  exact liftedSir_def H_hat_s Φ_tot θ_hat v_s

/-- Objective of the phase-aligned SOCP reformulation P3. -/
noncomputable def p3Objective {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (θ_hat : EuclideanSpace ℂ (Fin (N + 1)))
    (v_s : EuclideanSpace ℂ (Fin M)) : ℝ :=
  (star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_s)).re / hermitianQuadForm Φ_tot θ_hat

/-- Definitional unfolding of `p3Objective`. -/
theorem p3Objective_def {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (θ_hat : EuclideanSpace ℂ (Fin (N + 1)))
    (v_s : EuclideanSpace ℂ (Fin M)) :
    p3Objective H_hat_s Φ_tot θ_hat v_s =
      (star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_s)).re / hermitianQuadForm Φ_tot θ_hat := by
  exact rfl

/-- Feasible beamforming set of P3, restricting `p0BeamFeasibleSet` to
vectors whose effective channel inner product has zero imaginary part. -/
def p3BeamFeasibleSet {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (P_max : ℝ) (θ_hat : EuclideanSpace ℂ (Fin (N + 1))) : Set (EuclideanSpace ℂ (Fin M)) :=
  {v_s | v_s ∈ p0BeamFeasibleSet H_hat_sj Γ_bar P_max θ_hat ∧
    (star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_s)).im = 0}

/-- Definitional unfolding of `p3BeamFeasibleSet`. -/
theorem p3BeamFeasibleSet_def {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (P_max : ℝ) (θ_hat : EuclideanSpace ℂ (Fin (N + 1))) :
    p3BeamFeasibleSet H_hat_s H_hat_sj Γ_bar P_max θ_hat =
      {v_s | v_s ∈ p0BeamFeasibleSet H_hat_sj Γ_bar P_max θ_hat ∧
        (star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_s)).im = 0} := by
  exact rfl

/-- Membership characterization of `p3BeamFeasibleSet`. -/
@[simp]
theorem mem_p3BeamFeasibleSet_iff {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (P_max : ℝ) (θ_hat : EuclideanSpace ℂ (Fin (N + 1)))
    (v_s : EuclideanSpace ℂ (Fin M)) :
    v_s ∈ p3BeamFeasibleSet H_hat_s H_hat_sj Γ_bar P_max θ_hat ↔
      v_s ∈ p0BeamFeasibleSet H_hat_sj Γ_bar P_max θ_hat ∧
        (star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_s)).im = 0 := by
  exact Iff.rfl

private theorem dotProduct_mulVec_smul {N M : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (θ_hat : EuclideanSpace ℂ (Fin (N + 1)))
    (c : ℂ) (w : Fin M → ℂ) :
    star θ_hat ⬝ᵥ (A *ᵥ (c • w)) = c * (star θ_hat ⬝ᵥ (A *ᵥ w)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem dotProduct_mulVec_neg {N M : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (θ_hat : EuclideanSpace ℂ (Fin (N + 1)))
    (w : Fin M → ℂ) :
    star θ_hat ⬝ᵥ (A *ᵥ (-w)) = -(star θ_hat ⬝ᵥ (A *ᵥ w)) := by
  rw [← neg_one_smul ℂ w, dotProduct_mulVec_smul, neg_one_mul]

private theorem dotProduct_mulVec_add {N M : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (θ_hat : EuclideanSpace ℂ (Fin (N + 1)))
    (w₁ w₂ : Fin M → ℂ) :
    star θ_hat ⬝ᵥ (A *ᵥ (w₁ + w₂)) =
      star θ_hat ⬝ᵥ (A *ᵥ w₁) + star θ_hat ⬝ᵥ (A *ᵥ w₂) := by
  simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem dotProduct_mulVec_real_smul {N M : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (θ_hat : EuclideanSpace ℂ (Fin (N + 1)))
    (a : ℝ) (w : Fin M → ℂ) :
    star θ_hat ⬝ᵥ (A *ᵥ (a • w)) = (a : ℂ) * (star θ_hat ⬝ᵥ (A *ᵥ w)) := by
  have h : (a • w : Fin M → ℂ) = (a : ℂ) • w := by
    ext i
    simp [Complex.real_smul]
  rw [h, dotProduct_mulVec_smul]

private theorem norm_exp_I_mul_real (φ : ℝ) :
    ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I φ

private theorem phase_align_inner {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (θ_hat : EuclideanSpace ℂ (Fin (N + 1)))
    (v_s : EuclideanSpace ℂ (Fin M)) :
    let φ : ℝ := -Complex.arg (star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_s))
    star θ_hat ⬝ᵥ (H_hat_s *ᵥ (Complex.exp (Complex.I * (φ : ℂ)) • v_s)) =
      (‖star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_s)‖ : ℂ) := by
  intro φ
  set z : ℂ := star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_s)
  rw [dotProduct_mulVec_smul]
  have hz : (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z :=
    Complex.norm_mul_exp_arg_mul_I z
  have hφ : Complex.I * (φ : ℂ) = -((Complex.arg z : ℂ) * Complex.I) := by
    simp only [φ, Complex.ofReal_neg]
    ring
  calc
    Complex.exp (Complex.I * (φ : ℂ)) * z
      = Complex.exp (-((Complex.arg z : ℂ) * Complex.I)) *
          ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by
        rw [hφ, hz]
    _ = (‖z‖ : ℂ) * (Complex.exp (-((Complex.arg z : ℂ) * Complex.I)) *
          Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by ring
    _ = (‖z‖ : ℂ) * Complex.exp 0 := by
        rw [← Complex.exp_add, neg_add_cancel]
    _ = (‖z‖ : ℂ) := by simp

/-- Common-phase invariance of subproblem P1: multiplying `v_s` by
`Complex.exp (Complex.I * φ)` preserves both `p1Objective` and `p0BeamFeasibleSet` membership. -/
theorem p1_phase_invariance {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (Γ_bar : Fin J → ℝ) (P_max : ℝ)
    (θ_hat : EuclideanSpace ℂ (Fin (N + 1)))
    (v_s : EuclideanSpace ℂ (Fin M)) (φ : ℝ) :
    p1Objective H_hat_s Φ_tot θ_hat (Complex.exp (Complex.I * (φ : ℂ)) • v_s) =
      p1Objective H_hat_s Φ_tot θ_hat v_s ∧
    (Complex.exp (Complex.I * (φ : ℂ)) • v_s ∈ p0BeamFeasibleSet H_hat_sj Γ_bar P_max θ_hat ↔
      v_s ∈ p0BeamFeasibleSet H_hat_sj Γ_bar P_max θ_hat) := by
  have hunit : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := norm_exp_I_mul_real φ
  constructor
  · simp only [p1Objective_def, WithLp.ofLp_smul, dotProduct_mulVec_smul, norm_mul, hunit, one_mul]
  · change ((∀ j : Fin J,
        ‖star θ_hat ⬝ᵥ
          (H_hat_sj j *ᵥ (Complex.exp (Complex.I * (φ : ℂ)) • v_s))‖ ^ 2 ≤ Γ_bar j) ∧
      ‖Complex.exp (Complex.I * (φ : ℂ)) • v_s‖ ^ 2 ≤ P_max) ↔
      ((∀ j : Fin J, ‖star θ_hat ⬝ᵥ (H_hat_sj j *ᵥ v_s)‖ ^ 2 ≤ Γ_bar j) ∧ ‖v_s‖ ^ 2 ≤ P_max)
    simp only [dotProduct_mulVec_smul, norm_mul, norm_smul, hunit, one_mul]

/-- Any global maximizer `v_star` of P3 over `p3BeamFeasibleSet` has nonnegative real inner product
`(star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_star)).re ≥ 0` and globally maximizes P1 over `p0BeamFeasibleSet`. -/
theorem p3_optimal_nonneg_and_p1_optimal {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (Γ_bar : Fin J → ℝ) (P_max : ℝ)
    (θ_hat : EuclideanSpace ℂ (Fin (N + 1)))
    (hden : 0 < hermitianQuadForm Φ_tot θ_hat)
    {v_star : EuclideanSpace ℂ (Fin M)}
    (hv_star : v_star ∈ p3BeamFeasibleSet H_hat_s H_hat_sj Γ_bar P_max θ_hat)
    (hopt : ∀ v ∈ p3BeamFeasibleSet H_hat_s H_hat_sj Γ_bar P_max θ_hat,
      p3Objective H_hat_s Φ_tot θ_hat v ≤ p3Objective H_hat_s Φ_tot θ_hat v_star) :
    0 ≤ (star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_star)).re ∧
      ∀ v ∈ p0BeamFeasibleSet H_hat_sj Γ_bar P_max θ_hat,
        p1Objective H_hat_s Φ_tot θ_hat v ≤ p1Objective H_hat_s Φ_tot θ_hat v_star := by
  have hneg_mem : -v_star ∈ p3BeamFeasibleSet H_hat_s H_hat_sj Γ_bar P_max θ_hat := by
    have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) • v_star = -v_star := by
      rw [mul_comm, Complex.exp_pi_mul_I, neg_one_smul]
    refine ⟨?_, ?_⟩
    · rw [← hpi]
      exact ((p1_phase_invariance H_hat_s H_hat_sj Φ_tot Γ_bar P_max θ_hat v_star Real.pi).2).mpr
        hv_star.1
    · rw [WithLp.ofLp_neg, dotProduct_mulVec_neg, Complex.neg_im, hv_star.2, neg_zero]
  have hnonneg : 0 ≤ (star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_star)).re := by
    have hle := hopt (-v_star) hneg_mem
    simp only [p3Objective_def, WithLp.ofLp_neg, dotProduct_mulVec_neg, Complex.neg_re] at hle
    have hnum : -(star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_star)).re ≤
        (star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_star)).re :=
      (div_le_div_iff_of_pos_right hden).mp hle
    linarith
  refine ⟨hnonneg, fun v hv ↦ ?_⟩
  set φ : ℝ := -Complex.arg (star θ_hat ⬝ᵥ (H_hat_s *ᵥ v))
  set v' : EuclideanSpace ℂ (Fin M) := Complex.exp (Complex.I * (φ : ℂ)) • v
  have hv'_inner : star θ_hat ⬝ᵥ (H_hat_s *ᵥ v') =
      (‖star θ_hat ⬝ᵥ (H_hat_s *ᵥ v)‖ : ℂ) :=
    phase_align_inner H_hat_s θ_hat v
  have hv'_mem : v' ∈ p3BeamFeasibleSet H_hat_s H_hat_sj Γ_bar P_max θ_hat := by
    refine ⟨((p1_phase_invariance H_hat_s H_hat_sj Φ_tot Γ_bar P_max θ_hat v φ).2).mpr hv, ?_⟩
    rw [hv'_inner, Complex.ofReal_im]
  have hle3 : p3Objective H_hat_s Φ_tot θ_hat v' ≤ p3Objective H_hat_s Φ_tot θ_hat v_star :=
    hopt v' hv'_mem
  simp only [p3Objective_def, hv'_inner, Complex.ofReal_re] at hle3
  have hnorm_le : ‖star θ_hat ⬝ᵥ (H_hat_s *ᵥ v)‖ ≤
      (star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_star)).re :=
    (div_le_div_iff_of_pos_right hden).mp hle3
  have hstar_norm : ‖star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_star)‖ =
      (star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_star)).re := by
    have heq : star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_star) =
        ((star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_star)).re : ℂ) :=
      Complex.ext rfl hv_star.2
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hnonneg, Complex.ofReal_re]
  simp only [p1Objective_def]
  refine div_le_div_of_nonneg_right ?_ hden.le
  rw [hstar_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

/-- Global optimality equivalence between P1 and P3:
when `0 < hermitianQuadForm Φ_tot θ_hat`, a feasible `v_star` maximizes P1 over `p0BeamFeasibleSet`
if and only if some phase rotation `Complex.exp (Complex.I * φ) • v_star` maximizes P3 over
`p3BeamFeasibleSet`. -/
theorem p1_optimal_iff_p3_optimal {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (Γ_bar : Fin J → ℝ) (P_max : ℝ)
    (θ_hat : EuclideanSpace ℂ (Fin (N + 1)))
    (hden : 0 < hermitianQuadForm Φ_tot θ_hat)
    {v_star : EuclideanSpace ℂ (Fin M)}
    (hv_star : v_star ∈ p0BeamFeasibleSet H_hat_sj Γ_bar P_max θ_hat) :
    (∀ v ∈ p0BeamFeasibleSet H_hat_sj Γ_bar P_max θ_hat,
      p1Objective H_hat_s Φ_tot θ_hat v ≤ p1Objective H_hat_s Φ_tot θ_hat v_star) ↔
    ∃ φ : ℝ,
      Complex.exp (Complex.I * (φ : ℂ)) • v_star ∈
          p3BeamFeasibleSet H_hat_s H_hat_sj Γ_bar P_max θ_hat ∧
        ∀ v ∈ p3BeamFeasibleSet H_hat_s H_hat_sj Γ_bar P_max θ_hat,
          p3Objective H_hat_s Φ_tot θ_hat v ≤
            p3Objective H_hat_s Φ_tot θ_hat (Complex.exp (Complex.I * (φ : ℂ)) • v_star) := by
  constructor
  · intro hopt1
    let φ_star : ℝ := -Complex.arg (star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_star))
    have halign :
        star θ_hat ⬝ᵥ (H_hat_s *ᵥ (Complex.exp (Complex.I * (φ_star : ℂ)) • v_star).ofLp) =
          (‖star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_star)‖ : ℂ) := by
      rw [WithLp.ofLp_smul]
      exact phase_align_inner H_hat_s θ_hat v_star
    refine ⟨φ_star, ?_, ?_⟩
    · refine ⟨((p1_phase_invariance H_hat_s H_hat_sj Φ_tot Γ_bar P_max θ_hat v_star φ_star).2).mpr
        hv_star, ?_⟩
      rw [halign, Complex.ofReal_im]
    · intro v hv
      have hle1 := hopt1 v hv.1
      simp only [p1Objective_def] at hle1
      have hsq : ‖star θ_hat ⬝ᵥ (H_hat_s *ᵥ v)‖ ^ 2 ≤
          ‖star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_star)‖ ^ 2 :=
        (div_le_div_iff_of_pos_right hden).mp hle1
      have hnorm : ‖star θ_hat ⬝ᵥ (H_hat_s *ᵥ v)‖ ≤
          ‖star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_star)‖ := by
        nlinarith [norm_nonneg (star θ_hat ⬝ᵥ (H_hat_s *ᵥ v)),
          norm_nonneg (star θ_hat ⬝ᵥ (H_hat_s *ᵥ v_star))]
      have hre_le : (star θ_hat ⬝ᵥ (H_hat_s *ᵥ v)).re ≤
          ‖star θ_hat ⬝ᵥ (H_hat_s *ᵥ v)‖ :=
        Complex.re_le_norm _
      simp only [p3Objective_def]
      rw [halign, Complex.ofReal_re]
      exact div_le_div_of_nonneg_right (hre_le.trans hnorm) hden.le
  · rintro ⟨φ, hmem3, hopt3⟩ v hv
    have hopt_rot := (p3_optimal_nonneg_and_p1_optimal H_hat_s H_hat_sj Φ_tot Γ_bar P_max
      θ_hat hden hmem3 hopt3).2 v hv
    rw [(p1_phase_invariance H_hat_s H_hat_sj Φ_tot Γ_bar P_max θ_hat v_star φ).1] at hopt_rot
    exact hopt_rot

private theorem convex_comb_sq_le {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  have hsq : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
      a * b * (x - y) ^ 2 + (1 - (a + b)) * (a * x ^ 2 + b * y ^ 2) := by
    ring
  rw [hab, sub_self, zero_mul, add_zero] at hid
  linarith

/-- With `\hat{\bm{\theta}}` fixed, the active beamforming feasible set of P1/P3 is convex. -/
theorem convex_p0BeamFeasibleSet {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (P_max : ℝ) (θ_hat : EuclideanSpace ℂ (Fin (N + 1))) :
    Convex ℝ (p0BeamFeasibleSet H_hat_sj Γ_bar P_max θ_hat) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  refine ⟨fun j ↦ ?_, ?_⟩
  · set w₁ : ℂ := star θ_hat ⬝ᵥ (H_hat_sj j *ᵥ v₁)
    set w₂ : ℂ := star θ_hat ⬝ᵥ (H_hat_sj j *ᵥ v₂)
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, dotProduct_mulVec_add,
      dotProduct_mulVec_real_smul, dotProduct_mulVec_real_smul]
    change ‖(a : ℂ) * w₁ + (b : ℂ) * w₂‖ ^ 2 ≤ Γ_bar j
    have hnorm : ‖(a : ℂ) * w₁ + (b : ℂ) * w₂‖ ≤ a * ‖w₁‖ + b * ‖w₂‖ := by
      calc
        ‖(a : ℂ) * w₁ + (b : ℂ) * w₂‖ ≤ ‖(a : ℂ) * w₁‖ + ‖(b : ℂ) * w₂‖ := norm_add_le _ _
        _ = a * ‖w₁‖ + b * ‖w₂‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    calc
      ‖(a : ℂ) * w₁ + (b : ℂ) * w₂‖ ^ 2 ≤ (a * ‖w₁‖ + b * ‖w₂‖) ^ 2 := by gcongr
      _ ≤ a * ‖w₁‖ ^ 2 + b * ‖w₂‖ ^ 2 := convex_comb_sq_le ha hb hab
      _ ≤ a * Γ_bar j + b * Γ_bar j := by
        gcongr
        · exact hv₁.1 j
        · exact hv₂.1 j
      _ = Γ_bar j := by linear_combination Γ_bar j * hab
  · have hnorm : ‖a • v₁ + b • v₂‖ ≤ a * ‖v₁‖ + b * ‖v₂‖ := by
      calc
        ‖a • v₁ + b • v₂‖ ≤ ‖a • v₁‖ + ‖b • v₂‖ := norm_add_le _ _
        _ = a * ‖v₁‖ + b * ‖v₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    calc
      ‖a • v₁ + b • v₂‖ ^ 2 ≤ (a * ‖v₁‖ + b * ‖v₂‖) ^ 2 := by gcongr
      _ ≤ a * ‖v₁‖ ^ 2 + b * ‖v₂‖ ^ 2 := convex_comb_sq_le ha hb hab
      _ ≤ a * P_max + b * P_max := by
        gcongr
        · exact hv₁.2
        · exact hv₂.2
      _ = P_max := by linear_combination P_max * hab

/-- The feasible set `p3BeamFeasibleSet` of the SOCP reformulation P3 is
convex. -/
theorem convex_p3BeamFeasibleSet {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (P_max : ℝ) (θ_hat : EuclideanSpace ℂ (Fin (N + 1))) :
    Convex ℝ (p3BeamFeasibleSet H_hat_s H_hat_sj Γ_bar P_max θ_hat) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  refine ⟨convex_p0BeamFeasibleSet H_hat_sj Γ_bar P_max θ_hat hv₁.1 hv₂.1 ha hb hab, ?_⟩
  rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, dotProduct_mulVec_add,
    dotProduct_mulVec_real_smul, dotProduct_mulVec_real_smul, Complex.add_im,
    Complex.im_ofReal_mul, Complex.im_ofReal_mul, hv₁.2, hv₂.2]
  ring

/-- The objective `p3Objective` of P3 is linear (hence concave) in `v_s`. -/
theorem concaveOn_p3Objective {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (θ_hat : EuclideanSpace ℂ (Fin (N + 1))) :
    ConcaveOn ℝ Set.univ (p3Objective H_hat_s Φ_tot θ_hat) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b _ _ _ ↦ ?_⟩
  simp only [p3Objective_def, WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_mulVec_add,
    dotProduct_mulVec_real_smul, Complex.add_re, Complex.re_ofReal_mul, smul_eq_mul]
  exact le_of_eq (by ring)

/-! ### 2. RIS Reflection Subproblem P2 and Epigraph Reformulation P4 -/

/-- Objective of the RIS reflecting coefficient subproblem P2. -/
noncomputable def p2Objective {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (θ_hat : EuclideanSpace ℂ (Fin (N + 1))) : ℝ :=
  liftedSir H_hat_s Φ_tot θ_hat v_s

/-- Definitional unfolding of `p2Objective`. -/
theorem p2Objective_def {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (θ_hat : EuclideanSpace ℂ (Fin (N + 1))) :
    p2Objective H_hat_s Φ_tot v_s θ_hat = liftedSir H_hat_s Φ_tot θ_hat v_s := by
  exact rfl

/-- Non-concavity witness for P2: even with `Φ_tot.PosDef`, `v_s ≠ 0`, and
`Γ_bar > 0`, the fractional quadratic objective `p2Objective` need not be concave on
`p0ThetaFeasibleSet`. -/
theorem p2Objective_not_concaveOn :
    ∃ (H_hat_s : Matrix (Fin 2) (Fin 1) ℂ)
      (H_hat_sj : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ)
      (Φ_tot : Matrix (Fin 2) (Fin 2) ℂ)
      (Γ_bar : Fin 1 → ℝ)
      (v_s : EuclideanSpace ℂ (Fin 1)),
      Φ_tot.PosDef ∧ v_s ≠ 0 ∧ (∀ j, 0 < Γ_bar j) ∧
      ¬ ConcaveOn ℝ (p0ThetaFeasibleSet H_hat_sj Γ_bar v_s)
        (p2Objective H_hat_s Φ_tot v_s) := by
  let H_hat_s : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![1]]
  let H_hat_sj : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ := fun _ ↦ 0
  let Φ_tot : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Γ_bar : Fin 1 → ℝ := fun _ ↦ 1
  let v_s : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
  have hv_ne : v_s ≠ 0 := by
    intro h
    have h0 : v_s 0 = 0 := by rw [h]; simp
    simp [v_s] at h0
  refine ⟨H_hat_s, H_hat_sj, Φ_tot, Γ_bar, v_s, Matrix.PosDef.one, hv_ne,
    fun _ ↦ zero_lt_one, ?_⟩
  intro hconc
  let θ₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1]
  let θ₂ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hθ₁ : θ₁ ∈ p0ThetaFeasibleSet H_hat_sj Γ_bar v_s := by
    refine ⟨fun j ↦ ?_, fun n ↦ ?_, ?_⟩
    · simp [H_hat_sj, Γ_bar, dotProduct]
    · fin_cases n
      simp only [θ₁]
      norm_num
    · rfl
  have hθ₂ : θ₂ ∈ p0ThetaFeasibleSet H_hat_sj Γ_bar v_s := by
    refine ⟨fun j ↦ ?_, fun n ↦ ?_, ?_⟩
    · simp [H_hat_sj, Γ_bar, dotProduct]
    · fin_cases n
      simp [θ₂]
    · rfl
  have hineq := hconc.2 hθ₁ hθ₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heval : ∀ x : ℝ,
      p2Objective H_hat_s Φ_tot v_s (WithLp.toLp 2 ![(x : ℂ), 1]) = 1 / (x ^ 2 + 1) := by
    intro x
    have hnum : star (WithLp.toLp 2 ![(x : ℂ), 1]) ⬝ᵥ (H_hat_s *ᵥ v_s) = 1 := by
      simp [H_hat_s, v_s, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hden : hermitianQuadForm Φ_tot (WithLp.toLp 2 ![(x : ℂ), 1]) = x ^ 2 + 1 := by
      simp [hermitianQuadForm_def, Φ_tot, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [p2Objective_def, liftedSir_def, hnum, hden, norm_one, one_pow]
  have hmid : (1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂ = WithLp.toLp 2 ![((3 / 4 : ℝ) : ℂ), 1] := by
    ext i
    fin_cases i <;> simp [θ₁, θ₂, Complex.real_smul] <;> norm_num
  have h1 : p2Objective H_hat_s Φ_tot v_s θ₁ = 4 / 5 := by
    have hθ₁_eq : θ₁ = WithLp.toLp 2 ![((1 / 2 : ℝ) : ℂ), 1] := by
      ext i
      fin_cases i <;> simp [θ₁]
    rw [hθ₁_eq, heval (1 / 2)]
    norm_num
  have h2 : p2Objective H_hat_s Φ_tot v_s θ₂ = 1 / 2 := by
    have hθ₂_eq : θ₂ = WithLp.toLp 2 ![((1 : ℝ) : ℂ), 1] := by
      ext i
      fin_cases i <;> simp [θ₂]
    rw [hθ₂_eq, heval 1]
    norm_num
  have h3 : p2Objective H_hat_s Φ_tot v_s ((1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂) = 16 / 25 := by
    rw [hmid, heval (3 / 4)]
    norm_num
  simp only [smul_eq_mul, h1, h2, h3] at hineq
  norm_num at hineq

/-- Objective
`q(\hat{\bm{\theta}}, t) = -\|(\hat{\mathbf{H}}_s \mathbf{v}_s)^H \hat{\bm{\theta}}\|^2 / t`
of P4. -/
noncomputable def p4Objective {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (p : EuclideanSpace ℂ (Fin (N + 1)) × ℝ) : ℝ :=
  -(‖star p.1 ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 / p.2)

/-- Definitional unfolding of `p4Objective`. -/
theorem p4Objective_def {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M)) :
    p4Objective H_hat_s v_s =
      fun p : EuclideanSpace ℂ (Fin (N + 1)) × ℝ ↦ -(‖star p.1 ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 / p.2) := by
  exact rfl

/-- Pointwise evaluation of `p4Objective`. -/
@[simp]
theorem p4Objective_apply {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (p : EuclideanSpace ℂ (Fin (N + 1)) × ℝ) :
    p4Objective H_hat_s v_s p = -(‖star p.1 ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 / p.2) := by
  exact rfl

/-- Feasible epigraph domain `\mathcal{D}` of P4. -/
def p4Domain {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) : Set (EuclideanSpace ℂ (Fin (N + 1)) × ℝ) :=
  {p | p.1 ∈ p0ThetaFeasibleSet H_hat_sj Γ_bar v_s ∧ 0 < p.2 ∧ hermitianQuadForm Φ_tot p.1 ≤ p.2}

/-- Definitional unfolding of `p4Domain`. -/
theorem p4Domain_def {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) :
    p4Domain H_hat_sj Φ_tot Γ_bar v_s =
      {p | p.1 ∈ p0ThetaFeasibleSet H_hat_sj Γ_bar v_s ∧
        0 < p.2 ∧ hermitianQuadForm Φ_tot p.1 ≤ p.2} := by
  exact rfl

/-- Membership characterization of `p4Domain`. -/
@[simp]
theorem mem_p4Domain_iff {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (p : EuclideanSpace ℂ (Fin (N + 1)) × ℝ) :
    p ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s ↔
      p.1 ∈ p0ThetaFeasibleSet H_hat_sj Γ_bar v_s ∧
        0 < p.2 ∧ hermitianQuadForm Φ_tot p.1 ≤ p.2 := by
  exact Iff.rfl

/-- Forward equivalence between P2 and P4: if
`\hat{\bm{\theta}}_0` maximizes `p2Objective` over `p0ThetaFeasibleSet`, then
`(\hat{\bm{\theta}}_0, \hat{\bm{\theta}}_0^H \mathbf{\Phi}_{\mathrm{tot}} \hat{\bm{\theta}}_0)`
minimizes `p4Objective` over `p4Domain`. -/
theorem p2_optimal_to_p4_optimal {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (hden : ∀ θ ∈ p0ThetaFeasibleSet H_hat_sj Γ_bar v_s, 0 < hermitianQuadForm Φ_tot θ)
    {θ₀ : EuclideanSpace ℂ (Fin (N + 1))}
    (hθ₀ : θ₀ ∈ p0ThetaFeasibleSet H_hat_sj Γ_bar v_s)
    (hopt : ∀ θ ∈ p0ThetaFeasibleSet H_hat_sj Γ_bar v_s,
      p2Objective H_hat_s Φ_tot v_s θ ≤ p2Objective H_hat_s Φ_tot v_s θ₀) :
    (θ₀, hermitianQuadForm Φ_tot θ₀) ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s ∧
      ∀ p ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s,
        p4Objective H_hat_s v_s (θ₀, hermitianQuadForm Φ_tot θ₀) ≤ p4Objective H_hat_s v_s p := by
  refine ⟨⟨hθ₀, hden θ₀ hθ₀, le_rfl⟩, fun p hp ↦ ?_⟩
  have hle2 := hopt p.1 hp.1
  rw [p2Objective_def, liftedSir_def, p2Objective_def, liftedSir_def] at hle2
  have hdiv : ‖star p.1 ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 / p.2 ≤
      ‖star p.1 ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 / hermitianQuadForm Φ_tot p.1 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (hden p.1 hp.1) hp.2.2
  simp only [p4Objective_apply]
  linarith

/-- Active epigraph constraint at any nonzero-gain minimizer of P4: if
`(\hat{\bm{\theta}}_2, t_2)` minimizes `p4Objective` over `p4Domain` and
`\hat{\bm{\theta}}_2^H \hat{\mathbf{H}}_s \mathbf{v}_s \neq 0`, then `t_2` attains equality in
`\hat{\bm{\theta}}_2^H \mathbf{\Phi}_{\mathrm{tot}} \hat{\bm{\theta}}_2 \leq t_2`. -/
theorem p4_optimal_active_epigraph {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    {θ₂ : EuclideanSpace ℂ (Fin (N + 1))} {t₂ : ℝ}
    (hp₂ : (θ₂, t₂) ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s)
    (hden₂ : 0 < hermitianQuadForm Φ_tot θ₂)
    (hnum₂ : star θ₂ ⬝ᵥ (H_hat_s *ᵥ v_s) ≠ 0)
    (hopt : ∀ p ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s,
      p4Objective H_hat_s v_s (θ₂, t₂) ≤ p4Objective H_hat_s v_s p) :
    t₂ = hermitianQuadForm Φ_tot θ₂ := by
  by_contra hne
  have hlt : hermitianQuadForm Φ_tot θ₂ < t₂ := lt_of_le_of_ne hp₂.2.2 (Ne.symm hne)
  have hnum_pos : 0 < ‖star θ₂ ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 :=
    sq_pos_iff.mpr (norm_ne_zero_iff.mpr hnum₂)
  have hmem : (θ₂, hermitianQuadForm Φ_tot θ₂) ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s :=
    ⟨hp₂.1, hden₂, le_rfl⟩
  have hle := hopt (θ₂, hermitianQuadForm Φ_tot θ₂) hmem
  simp only [p4Objective_apply] at hle
  have hstrict : ‖star θ₂ ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 / t₂ <
      ‖star θ₂ ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 / hermitianQuadForm Φ_tot θ₂ :=
    div_lt_div_of_pos_left hnum_pos hden₂ hlt
  linarith

/-- Backward equivalence between P4 and P2: if
`(\hat{\bm{\theta}}_2, t_2)` minimizes `p4Objective` over `p4Domain`, then `\hat{\bm{\theta}}_2`
maximizes `p2Objective` over `p0ThetaFeasibleSet`. -/
theorem p4_optimal_to_p2_optimal {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (hden : ∀ θ ∈ p0ThetaFeasibleSet H_hat_sj Γ_bar v_s, 0 < hermitianQuadForm Φ_tot θ)
    {θ₂ : EuclideanSpace ℂ (Fin (N + 1))} {t₂ : ℝ}
    (hp₂ : (θ₂, t₂) ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s)
    (hopt : ∀ p ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s,
      p4Objective H_hat_s v_s (θ₂, t₂) ≤ p4Objective H_hat_s v_s p) :
    θ₂ ∈ p0ThetaFeasibleSet H_hat_sj Γ_bar v_s ∧
      ∀ θ ∈ p0ThetaFeasibleSet H_hat_sj Γ_bar v_s,
        p2Objective H_hat_s Φ_tot v_s θ ≤ p2Objective H_hat_s Φ_tot v_s θ₂ := by
  refine ⟨hp₂.1, fun θ hθ ↦ ?_⟩
  have hle4 := hopt (θ, hermitianQuadForm Φ_tot θ) ⟨hθ, hden θ hθ, le_rfl⟩
  simp only [p4Objective_apply] at hle4
  have hdiv : ‖star θ₂ ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 / t₂ ≤
      ‖star θ₂ ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 / hermitianQuadForm Φ_tot θ₂ :=
    div_le_div_of_nonneg_left (sq_nonneg _) (hden θ₂ hp₂.1) hp₂.2.2
  rw [p2Objective_def, liftedSir_def, p2Objective_def, liftedSir_def]
  linarith

/-- Counterexample witness for the active-epigraph claim in the backward P4 → P2 proof: with
`Φ_tot.PosDef`, nonzero channel `H_hat_s`, nonzero beamformer `v_s`,
and `Γ_bar > 0`, when `star θ₂ ⬝ᵥ (H_hat_s *ᵥ v_s) = 0`, the point `(θ₂, 2)` is globally optimal
in `p4Domain` yet `2 ≠ 1 = hermitianQuadForm Φ_tot θ₂`. -/
theorem p4_optimal_active_epigraph_erratum_witness :
    ∃ (H_hat_s : Matrix (Fin 2) (Fin 2) ℂ)
      (H_hat_sj : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (Φ_tot : Matrix (Fin 2) (Fin 2) ℂ)
      (Γ_bar : Fin 1 → ℝ)
      (v_s : EuclideanSpace ℂ (Fin 2))
      (θ₂ : EuclideanSpace ℂ (Fin 2)),
      Φ_tot.PosDef ∧
      H_hat_s ≠ 0 ∧
      v_s ≠ 0 ∧
      (∀ j, 0 < Γ_bar j) ∧
      star θ₂ ⬝ᵥ (H_hat_s *ᵥ v_s) = 0 ∧
      (θ₂, (2 : ℝ)) ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s ∧
      (∀ p ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s,
        p4Objective H_hat_s v_s (θ₂, (2 : ℝ)) ≤ p4Objective H_hat_s v_s p) ∧
      hermitianQuadForm Φ_tot θ₂ = 1 ∧
      (2 : ℝ) ≠ hermitianQuadForm Φ_tot θ₂ := by
  let H_hat_s : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0]]
  let H_hat_sj : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.of ![![0, 1], ![0, 0]]
  let Φ_tot : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Γ_bar : Fin 1 → ℝ := fun _ ↦ 1
  let v_s : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let θ₂ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hH_ne : H_hat_s ≠ 0 := by
    intro h
    have h00 : H_hat_s 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := congrArg (· 0 0) h
    simp [H_hat_s] at h00
  have hv_ne : v_s ≠ 0 := by
    intro h
    have h1 : v_s 1 = 0 := by rw [h]; simp
    simp [v_s] at h1
  have hHv_zero : H_hat_s *ᵥ v_s = 0 := by
    ext i
    fin_cases i <;> simp [H_hat_s, v_s, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hquad : hermitianQuadForm Φ_tot θ₂ = 1 := by
    simp [hermitianQuadForm_def, Φ_tot, θ₂, dotProduct, Fin.sum_univ_two]
  have hmem : (θ₂, (2 : ℝ)) ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s := by
    refine ⟨⟨fun j ↦ ?_, fun n ↦ ?_, ?_⟩, by norm_num, ?_⟩
    · simp [H_hat_sj, v_s, θ₂, Γ_bar, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    · fin_cases n
      simp [θ₂]
    · rfl
    · rw [hquad]
      norm_num
  refine ⟨H_hat_s, H_hat_sj, Φ_tot, Γ_bar, v_s, θ₂, Matrix.PosDef.one, hH_ne, hv_ne,
    fun _ ↦ zero_lt_one, ?_, hmem, ?_, hquad, ?_⟩
  · simp [hHv_zero]
  · intro p _
    simp [p4Objective_apply, hHv_zero]
  · rw [hquad]
    norm_num

end

end Papers.arxiv_2203_00508
