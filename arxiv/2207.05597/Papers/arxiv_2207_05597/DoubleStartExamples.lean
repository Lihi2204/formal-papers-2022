module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Song, Yong Xia, Jinyang Zheng, "On
   globally solving nonconvex trust region subproblem via projected gradient method",
   arXiv:2207.05597, https://arxiv.org/abs/2207.05597. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05597.Optimality

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Double-Start Projected Gradient Counterexamples (Examples 2.1 and 2.2)

Two `ℝ²` benchmark instances from Section 2.2 illustrating the limitations of double-start `(PG)`
for `(TRS)`:
1. **Example 2.1**: an "easy case" instance where `x_B* = (-5/13, -12/13)` is a
   saddle point (attracting a positive-measure basin of random initializations with sublinear
   convergence), while the global minimizer `x₀*` near `(0.687, -0.726)` has strictly lower
   objective value.
2. **Example 2.2**: a parameterized family `(TRS)_τ` (`τ ≥ 0`) where `x̄`
   remains globally optimal for small `τ > 0` while a local non-global minimizer `x̃(τ)`
   satisfies `x̃(τ) → x̃` and `q_τ(x̃(τ)) - q_τ(x̄) → 0` as `τ → 0⁺`.

## Main declarations

- **Example 2.1**: `example1H`, `example1c`, `example1Saddle`, `example1_isEasyCase`,
  `example1_saddle_isTrsSaddle`, `example1_exists_globalMin_lt_saddle`.
- **Example 2.2**: `example2H`, `example2c`, `example2Obj`, `example2Bar`, `example2Tilde0`,
  `example2_tau_zero_globalMins`, `example2_small_tau_gap_tendsto_zero`.

## Source correspondence

- `TRS_Solving_0711.tex` (`arXiv:2207.05597v1`):
  - Example 2.1 (lines 249–257): `example1H`, `example1c`, `example1Saddle`, `example1_isEasyCase`,
    `example1_saddle_isTrsSaddle`, `example1_exists_globalMin_lt_saddle`.
  - Example 2.2 (lines 280–295): `example2H`, `example2c`, `example2Obj`, `example2Bar`,
    `example2Tilde0`, `example2_tau_zero_globalMins`, `example2_small_tau_gap_tendsto_zero`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Set
open scoped Topology

namespace Papers.arxiv_2207_05597

/-! ### Example 2.1: Saddle Point in the Easy Case -/

section Example1

/-- Hessian `H = diag(-13, 13)` of Example 2.1. -/
@[expose] def example1H : Matrix (Fin 2) (Fin 2) ℝ := !![-13, 0; 0, 13]

/-- Linear term `c = (-250/169, 3456/169)ᵀ` of Example 2.1. -/
@[expose] noncomputable def example1c : Fin 2 → ℝ := ![-250 / 169, 3456 / 169]

/-- The saddle point `x_B* = (-5/13, -12/13)` of Example 2.1. -/
@[expose] noncomputable def example1Saddle : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-5 / 13, -12 / 13]

lemma example1H_isHermitian : example1H.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [example1H]

lemma minEig_example1H : minEig example1H = -13 := by
  have hge : -minEig example1H ≤ 13 := by
    rw [← shifted_posSemidef_iff_ge_neg_minEig example1H_isHermitian 13]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (shifted_isHermitian example1H_isHermitian 13) fun x ↦ ?_
    simp [star_trivial, example1H, mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 1)]
  have hle : 13 ≤ -minEig example1H := by
    by_contra hlt
    push Not at hlt
    have hpd := (shifted_posDef_iff_gt_neg_minEig example1H_isHermitian 13).mpr hlt
    have hpos := hpd.dotProduct_mulVec_pos (x := ![1, 0]) (fun h ↦ by simpa using congrFun h 0)
    simp [star_trivial, example1H, mulVec, dotProduct, Fin.sum_univ_two] at hpos
  linarith

/-- **Example 2.1, part 1**: the easy case holds for `(example1H, example1c)`. -/
theorem example1_isEasyCase : IsEasyCase example1H example1c := by
  rintro ⟨u, hu⟩
  have h0 := congrFun hu 0
  rw [minEig_example1H] at h0
  simp [example1H, example1c, mulVec, dotProduct, Fin.sum_univ_two] at h0
  norm_num at h0

/-- **Example 2.1, part 2**: `x_B* = (-5/13, -12/13)` is a saddle point
(stationary point that is not a local minimizer on `B_2`). -/
theorem example1_saddle_isTrsSaddle : IsTrsSaddle example1H example1c example1Saddle := by
  have hnorm : ‖example1Saddle‖ = 1 := by
    have hsq : ‖example1Saddle‖ ^ 2 = 1 := by
      rw [norm_euclidean_sq]
      simp [example1Saddle, dotProduct, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg example1Saddle]
  have hKKT : IsTrsKKT example1H example1c example1Saddle (119 / 13) := by
    rw [isTrsKKT_iff]
    refine ⟨by norm_num, ?_, hnorm.le, by simp [hnorm]⟩
    ext i
    fin_cases i <;>
      · simp [example1H, example1c, example1Saddle, mulVec, dotProduct, Fin.sum_univ_two]
        norm_num
  refine ⟨⟨119 / 13, hKKT⟩, ?_⟩
  intro hloc
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hloc
  obtain ⟨ε, hε, hmin⟩ := hloc
  let t := min (1 / 100) (ε / 4)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le : t ≤ 1 / 100 := min_le_left _ _
  let denom := 1 + t ^ 2
  have hden_pos : 0 < denom := by positivity
  let y : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![((-5 / 13) * (1 - t ^ 2) + (24 / 13) * t) / denom,
      ((-12 / 13) * (1 - t ^ 2) - (10 / 13) * t) / denom]
  have hy_norm : ‖y‖ = 1 := by
    have hsq : ‖y‖ ^ 2 = 1 := by
      rw [norm_euclidean_sq]
      simp only [y, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp [denom]
      field_simp [hden_pos.ne']
      ring
    nlinarith [norm_nonneg y]
  have hy_ball : y ∈ unitBall (Fin 2) := by simp [hy_norm]
  have hdist : dist y example1Saddle < ε := by
    rw [dist_eq_norm]
    have hsq : ‖y - example1Saddle‖ ^ 2 ≤ (2 * t) ^ 2 := by
      rw [norm_euclidean_sq]
      simp only [y, example1Saddle, WithLp.ofLp_sub, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp [denom]
      have hid : (((-5 / 13) * (1 - t ^ 2) + (24 / 13) * t) / (1 + t ^ 2) - -5 / 13) *
            (((-5 / 13) * (1 - t ^ 2) + (24 / 13) * t) / (1 + t ^ 2) - -5 / 13) +
          (((-12 / 13) * (1 - t ^ 2) - (10 / 13) * t) / (1 + t ^ 2) - -12 / 13) *
            (((-12 / 13) * (1 - t ^ 2) - (10 / 13) * t) / (1 + t ^ 2) - -12 / 13) =
          4 * t ^ 2 / (1 + t ^ 2) := by
        field_simp [hden_pos.ne']
        ring
      rw [hid, div_le_iff₀ hden_pos]
      nlinarith [sq_nonneg t]
    have hnorm_le : ‖y - example1Saddle‖ ≤ 2 * t := by
      nlinarith [norm_nonneg (y - example1Saddle)]
    have ht_eps : t ≤ ε / 4 := min_le_right _ _
    linarith
  have hsub := trsObj_sub_eq_of_kkt example1H_isHermitian hKKT y
  rw [hy_norm] at hsub
  have hneg : trsObj example1H example1c y - trsObj example1H example1c example1Saddle < 0 := by
    rw [hsub]
    simp only [y, example1H, example1Saddle, WithLp.ofLp_toLp, dotProduct, mulVec,
      Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      one_ne_zero, smul_eq_mul, zero_add]
    dsimp [denom]
    have hid2 : 1 / 2 *
        ((((-5 / 13) * (1 - t ^ 2) + (24 / 13) * t) / (1 + t ^ 2) - -5 / 13) *
            ((-13 + 119 / 13 * 1) *
              (((-5 / 13) * (1 - t ^ 2) + (24 / 13) * t) / (1 + t ^ 2) - -5 / 13) +
              119 / 13 * 0 *
                (((-12 / 13) * (1 - t ^ 2) - (10 / 13) * t) / (1 + t ^ 2) - -12 / 13)) +
          (((-12 / 13) * (1 - t ^ 2) - (10 / 13) * t) / (1 + t ^ 2) - -12 / 13) *
            (119 / 13 * 0 *
                (((-5 / 13) * (1 - t ^ 2) + (24 / 13) * t) / (1 + t ^ 2) - -5 / 13) +
              (13 + 119 / 13 * 1) *
                (((-12 / 13) * (1 - t ^ 2) - (10 / 13) * t) / (1 + t ^ 2) - -12 / 13))) +
        119 / 13 / 2 * (1 - 1 ^ 2) =
        t ^ 3 * (-162240 + 160888 * t) / (2 * 13 ^ 3 * (1 + t ^ 2) ^ 2) := by
      field_simp [hden_pos.ne']
      ring
    rw [hid2]
    apply div_neg_of_neg_of_pos
    · have h1 : -162240 + 160888 * t < 0 := by linarith
      exact mul_neg_of_pos_of_neg (pow_pos ht_pos 3) h1
    · positivity
  linarith [hmin hdist hy_ball]

/-- **Example 2.1, part 3**: existence of a global minimizer `x₀*` near
`(0.687, -0.726)` with strictly lower objective value than the saddle point `x_B*`. -/
theorem example1_exists_globalMin_lt_saddle :
    ∃ x₀ : EuclideanSpace ℝ (Fin 2),
      IsTrsGlobalMin example1H example1c x₀ ∧
      684 / 1000 < x₀.ofLp 0 ∧ x₀.ofLp 0 < 689 / 1000 ∧
      -727 / 1000 < x₀.ofLp 1 ∧ x₀.ofLp 1 < -726 / 1000 ∧
      trsObj example1H example1c x₀ < trsObj example1H example1c example1Saddle := by
  let φ : ℝ → ℝ := fun lam ↦
    (250 / 169) ^ 2 / (lam - 13) ^ 2 + (3456 / 169) ^ 2 / (lam + 13) ^ 2 - 1
  have hcont : ContinuousOn φ (Icc (1515 / 100) (1516 / 100)) := by
    have h1 : ContinuousOn (fun lam : ℝ ↦ (250 / 169) ^ 2 / (lam - 13) ^ 2)
        (Icc (1515 / 100) (1516 / 100)) :=
      continuousOn_const.div (by fun_prop) fun l hl ↦ pow_ne_zero 2 (by linarith [hl.1])
    have h2 : ContinuousOn (fun lam : ℝ ↦ (3456 / 169) ^ 2 / (lam + 13) ^ 2)
        (Icc (1515 / 100) (1516 / 100)) :=
      continuousOn_const.div (by fun_prop) fun l hl ↦ pow_ne_zero 2 (by linarith [hl.1])
    exact (h1.add h2).sub continuousOn_const
  have hleft : 0 < φ (1515 / 100) := by dsimp [φ]; norm_num
  have hright : φ (1516 / 100) < 0 := by dsimp [φ]; norm_num
  obtain ⟨lam, hlam_mem, hlam_zero⟩ :=
    intermediate_value_Icc' (by norm_num) hcont ⟨hright.le, hleft.le⟩
  have hsub_pos : 0 < lam - 13 := by linarith [hlam_mem.1]
  have hadd_pos : 0 < lam + 13 := by linarith [hlam_mem.1]
  let x₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![(250 / 169) / (lam - 13), -(3456 / 169) / (lam + 13)]
  have hx₀_norm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [norm_euclidean_sq]
      simp only [x₀, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hφ : φ lam = 0 := hlam_zero
      dsimp [φ] at hφ
      have hid : ((250 / 169) / (lam - 13)) * ((250 / 169) / (lam - 13)) +
          (-(3456 / 169) / (lam + 13)) * (-(3456 / 169) / (lam + 13)) =
          (250 / 169) ^ 2 / (lam - 13) ^ 2 + (3456 / 169) ^ 2 / (lam + 13) ^ 2 := by
        field_simp [hsub_pos.ne', hadd_pos.ne']
      linarith
    nlinarith [norm_nonneg x₀]
  have hKKT : IsTrsKKT example1H example1c x₀ lam := by
    rw [isTrsKKT_iff]
    refine ⟨by linarith [hlam_mem.1], ?_, hx₀_norm.le, by simp [hx₀_norm]⟩
    ext i
    fin_cases i
    · simp [example1H, example1c, x₀, mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [hsub_pos.ne']
      ring
    · simp [example1H, example1c, x₀, mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [hadd_pos.ne']
      ring
  have hgmin : IsTrsGlobalMin example1H example1c x₀ :=
    isTrsGlobalMin_of_kkt_ge_neg_minEig example1H_isHermitian hKKT
      (by rw [minEig_example1H]; linarith [hlam_mem.1])
  refine ⟨x₀, hgmin, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [x₀, Matrix.cons_val_zero]
    rw [lt_div_iff₀ hsub_pos]; linarith [hlam_mem.2]
  · simp only [x₀, Matrix.cons_val_zero]
    rw [div_lt_iff₀ hsub_pos]; linarith [hlam_mem.1]
  · simp only [x₀, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [lt_div_iff₀ hadd_pos]; linarith [hlam_mem.1]
  · simp only [x₀, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [div_lt_iff₀ hadd_pos]; linarith [hlam_mem.2]
  · have hdiff := trsObj_sub_eq_of_kkt example1H_isHermitian hKKT example1Saddle
    have hsaddle_norm : ‖example1Saddle‖ = 1 := by
      have hsq : ‖example1Saddle‖ ^ 2 = 1 := by
        rw [norm_euclidean_sq]; simp [example1Saddle, dotProduct, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg example1Saddle]
    rw [hsaddle_norm] at hdiff
    have hpd := (shifted_posDef_iff_gt_neg_minEig example1H_isHermitian lam).mpr
      (by rw [minEig_example1H]; linarith [hlam_mem.1])
    have hne : example1Saddle.ofLp - x₀.ofLp ≠ 0 := by
      intro heq
      have h0 := congrFun heq 0
      simp only [example1Saddle, x₀, WithLp.ofLp_toLp, Pi.sub_apply, Pi.zero_apply,
        Matrix.cons_val_zero] at h0
      have hpos0 : 0 < (250 / 169) / (lam - 13) := div_pos (by norm_num) hsub_pos
      linarith
    have hpos := hpd.dotProduct_mulVec_pos hne
    rw [star_trivial] at hpos
    linarith

end Example1

/-! ### Example 2.2: Vanishing Local-Global Objective Gap -/

section Example2

/-- Hessian `H_τ = diag(13, -13 + 2τ)` of Example 2.2. -/
@[expose] def example2H (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![13, 0; 0, -13 + 2 * τ]

/-- Linear term `c_τ = (4, -2τ √165 / 13)ᵀ` of Example 2.2. -/
@[expose] noncomputable def example2c (τ : ℝ) : Fin 2 → ℝ :=
  ![4, -2 * τ * (Real.sqrt 165 / 13)]

/-- Objective `q_τ(x)` of Example 2.2. -/
@[expose] noncomputable def example2Obj (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (13 / 2) * (x.ofLp 0) ^ 2 - (13 / 2) * (x.ofLp 1) ^ 2 + 4 * (x.ofLp 0) +
    τ * (x.ofLp 1 - Real.sqrt 165 / 13) ^ 2

/-- Global minimizer `x̄ = (-2/13, √165/13)` of `(TRS)_τ` for all `τ ≥ 0`. -/
@[expose] noncomputable def example2Bar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-2 / 13, Real.sqrt 165 / 13]

/-- Second global minimizer `x̃ = (-2/13, -√165/13)` of `(TRS)_0`. -/
@[expose] noncomputable def example2Tilde0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-2 / 13, -Real.sqrt 165 / 13]

lemma example2Obj_eq_trsObj_add (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example2Obj τ x = trsObj (example2H τ) (example2c τ) x + τ * (165 / 169) := by
  rw [trsObj_def]
  simp only [example2Obj, example2H, example2c, dotProduct, mulVec, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply]
  have hsq : Real.sqrt 165 ^ 2 = 165 := Real.sq_sqrt (by norm_num)
  have h2 : τ * (x.ofLp 1 - Real.sqrt 165 / 13) ^ 2 =
      τ * (x.ofLp 1 * x.ofLp 1) - 2 * τ * (Real.sqrt 165 / 13) * x.ofLp 1 +
        τ * (Real.sqrt 165 ^ 2 / 169) := by ring
  rw [h2, hsq]
  ring

lemma example2H_isHermitian (τ : ℝ) : (example2H τ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [example2H]

lemma minEig_example2H_of_le {τ : ℝ} (hτ : τ ≤ 13) : minEig (example2H τ) = -13 + 2 * τ := by
  have hge : -minEig (example2H τ) ≤ 13 - 2 * τ := by
    rw [← shifted_posSemidef_iff_ge_neg_minEig (example2H_isHermitian τ) (13 - 2 * τ)]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (shifted_isHermitian (example2H_isHermitian τ) (13 - 2 * τ)) fun x ↦ ?_
    simp [star_trivial, example2H, mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0)]
  have hle : 13 - 2 * τ ≤ -minEig (example2H τ) := by
    by_contra hlt
    push Not at hlt
    have hpd := (shifted_posDef_iff_gt_neg_minEig (example2H_isHermitian τ) (13 - 2 * τ)).mpr hlt
    have hpos := hpd.dotProduct_mulVec_pos (x := ![0, 1]) (fun h ↦ by simpa using congrFun h 1)
    simp [star_trivial, example2H, mulVec, dotProduct, Fin.sum_univ_two] at hpos
  linarith

lemma example2Bar_norm : ‖example2Bar‖ = 1 := by
  have hsq : ‖example2Bar‖ ^ 2 = 1 := by
    rw [norm_euclidean_sq]
    simp only [example2Bar, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hs : Real.sqrt 165 ^ 2 = 165 := Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith [norm_nonneg example2Bar]

lemma example2Tilde0_norm : ‖example2Tilde0‖ = 1 := by
  have hsq : ‖example2Tilde0‖ ^ 2 = 1 := by
    rw [norm_euclidean_sq]
    simp only [example2Tilde0, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hs : Real.sqrt 165 ^ 2 = 165 := Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith [norm_nonneg example2Tilde0]

/-- **Example 2.2, part 1**: at `τ = 0`, both `x̄` and `x̃` are global minimizers
of `(TRS)_0`. -/
theorem example2_tau_zero_globalMins :
    IsTrsGlobalMin (example2H 0) (example2c 0) example2Bar ∧
      IsTrsGlobalMin (example2H 0) (example2c 0) example2Tilde0 := by
  refine ⟨?_, ?_⟩
  · refine isTrsGlobalMin_of_kkt_ge_neg_minEig (example2H_isHermitian 0) ?_
      (by rw [minEig_example2H_of_le (by norm_num)])
    rw [isTrsKKT_iff]
    refine ⟨by norm_num, ?_, example2Bar_norm.le, by simp [example2Bar_norm]⟩
    ext i
    fin_cases i
    · simp [example2H, example2c, example2Bar, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · simp [example2H, example2c, example2Bar, mulVec, dotProduct, Fin.sum_univ_two]
  · refine isTrsGlobalMin_of_kkt_ge_neg_minEig (example2H_isHermitian 0) ?_
      (by rw [minEig_example2H_of_le (by norm_num)])
    rw [isTrsKKT_iff]
    refine ⟨by norm_num, ?_, example2Tilde0_norm.le, by simp [example2Tilde0_norm]⟩
    ext i
    fin_cases i
    · simp [example2H, example2c, example2Tilde0, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · simp [example2H, example2c, example2Tilde0, mulVec, dotProduct, Fin.sum_univ_two]

private lemma example2_local_quad_nonneg {a b lam x0 x1 d0 d1 : ℝ}
    (ha : 21 ≤ a) (hb3 : b < 3) (hlam : 8 ≤ lam)
    (hx0 : |x0| ≤ 1 / 5) (hx1_sq : 24 / 25 ≤ x1 ^ 2)
    (hd_ball : 2 * (x0 * d0 + x1 * d1) + (d0 ^ 2 + d1 ^ 2) ≤ 0)
    (hd_small : d0 ^ 2 + d1 ^ 2 < 1 / 16) :
    0 ≤ (1 / 2) * (a * d0 ^ 2 - b * d1 ^ 2) +
      (lam / 2) * (-(2 * (x0 * d0 + x1 * d1) + (d0 ^ 2 + d1 ^ 2))) := by
  have hd_ball' : 2 * (x0 * d0) + 2 * (x1 * d1) + (d0 ^ 2 + d1 ^ 2) ≤ 0 := by
    linarith only [hd_ball]
  have hcompl_nonneg : 0 ≤ (lam / 2) * (-(2 * (x0 * d0 + x1 * d1) + (d0 ^ 2 + d1 ^ 2))) :=
    mul_nonneg (by linarith only [hlam]) (by linarith only [hd_ball])
  by_cases hd_cone : d1 ^ 2 ≤ 4 * d0 ^ 2
  · nlinarith only [ha, hb3, hd_cone, sq_nonneg d0, hcompl_nonneg]
  · push Not at hd_cone
    have hx1_ge : 4 / 5 ≤ |x1| := by
      have : (4 / 5 : ℝ) ^ 2 ≤ |x1| ^ 2 := by rw [sq_abs]; linarith only [hx1_sq]
      nlinarith only [this, abs_nonneg x1]
    have hd1_lt : |d1| < 1 / 4 := by
      have : |d1| ^ 2 < (1 / 4 : ℝ) ^ 2 := by rw [sq_abs]; linarith only [hd_small, sq_nonneg d0]
      nlinarith only [this, abs_nonneg d1]
    have hd0_lt : |d0| < 1 / 2 * |d1| := by
      have : |d0| ^ 2 < (1 / 2 * |d1|) ^ 2 := by
        rw [sq_abs d0, mul_pow, sq_abs d1]; linarith only [hd_cone]
      nlinarith only [this, abs_nonneg d0, abs_nonneg d1]
    have hd1_pos : 0 < |d1| := by
      nlinarith only [hd_cone, sq_nonneg d0, sq_abs d1, abs_nonneg d1]
    have hr1 : 2 * (|x0| * |d0|) ≤ (1 / 5) * |d1| := by
      nlinarith only [hx0, hd0_lt, abs_nonneg x0, abs_nonneg d0, abs_nonneg d1]
    have hr2 : d0 ^ 2 + d1 ^ 2 ≤ (5 / 16) * |d1| := by
      have hsq : d1 ^ 2 = |d1| * |d1| := by rw [← sq, sq_abs]
      nlinarith only [hd_cone, hd1_lt, hsq, abs_nonneg d1]
    rcases le_total 0 (x1 * d1) with hpos_xd | hneg_xd
    · have h1 : 2 * |x1 * d1| ≤ 2 * |x0 * d0| + (d0 ^ 2 + d1 ^ 2) := by
        have h0_le : -(2 * (x0 * d0)) ≤ 2 * |x0 * d0| := by linarith [neg_le_abs (x0 * d0)]
        rw [abs_of_nonneg hpos_xd]
        linarith only [hd_ball', h0_le, sq_nonneg d0, sq_nonneg d1]
      exfalso
      rw [abs_mul, abs_mul] at h1
      have hl : (8 / 5) * |d1| ≤ 2 * (|x1| * |d1|) := by nlinarith only [hx1_ge, abs_nonneg d1]
      linarith only [h1, hl, hr1, hr2, hd1_pos]
    · have h1_neg : 2 * |x1 * d1| = -2 * (x1 * d1) := by
        rw [abs_of_nonpos hneg_xd]; ring
      have hx1d1_lb : (8 / 5) * |d1| ≤ -2 * (x1 * d1) := by
        rw [← h1_neg, abs_mul]; nlinarith only [hx1_ge, abs_nonneg d1]
      have hx0d0_ub : 2 * (x0 * d0) ≤ (1 / 5) * |d1| := by
        have h1 : x0 * d0 ≤ |x0 * d0| := le_abs_self _
        rw [abs_mul] at h1
        linarith only [h1, hr1]
      have hslack : 0 ≤ -(2 * (x0 * d0 + x1 * d1) + (d0 ^ 2 + d1 ^ 2)) := by
        linarith only [hd_ball]
      have hslack_lb : |d1| ≤ -(2 * (x0 * d0 + x1 * d1) + (d0 ^ 2 + d1 ^ 2)) := by
        linarith only [hx1d1_lb, hx0d0_ub, hr2, hd1_pos]
      have hquad_lb : -(3 / 8) * |d1| ≤ (1 / 2) * (a * d0 ^ 2 - b * d1 ^ 2) := by
        have hsq : d1 ^ 2 = |d1| * |d1| := by rw [← sq, sq_abs]
        nlinarith only [ha, hb3, hd1_lt, hsq, sq_nonneg d0, abs_nonneg d1]
      have hcompl_lb : 4 * |d1| ≤
          (lam / 2) * (-(2 * (x0 * d0 + x1 * d1) + (d0 ^ 2 + d1 ^ 2))) := by
        nlinarith only [hlam, hslack, hslack_lb]
      linarith only [hquad_lb, hcompl_lb, hd1_pos]

private noncomputable def example2XTildeOf (δ : ℝ → ℝ) (τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-4 / (26 - 2 * τ - δ τ), -(2 * τ * (Real.sqrt 165 / 13)) / δ τ]

private lemma example2_delta_exists :
    ∃ δ : ℝ → ℝ, ∀ τ ∈ Ioo (0 : ℝ) 1,
      δ τ ∈ Icc (τ / 2) (3 * τ) ∧
      (-4 / (26 - 2 * τ - δ τ)) ^ 2 + (-(2 * τ * (Real.sqrt 165 / 13)) / δ τ) ^ 2 = 1 := by
  have hs_sq : Real.sqrt 165 ^ 2 = 165 := Real.sq_sqrt (by norm_num)
  have h_exists : ∀ τ : ℝ, ∃ δ : ℝ,
      (τ ∈ Ioo (0 : ℝ) 1 →
        δ ∈ Icc (τ / 2) (3 * τ) ∧
        (-4 / (26 - 2 * τ - δ)) ^ 2 + (-(2 * τ * (Real.sqrt 165 / 13)) / δ) ^ 2 = 1) := by
    intro τ
    by_cases hτ : τ ∈ Ioo (0 : ℝ) 1
    · rcases hτ with ⟨hτ0, hτ1⟩
      let ψ : ℝ → ℝ := fun δ ↦
        (-4 / (26 - 2 * τ - δ)) ^ 2 + (-(2 * τ * (Real.sqrt 165 / 13)) / δ) ^ 2 - 1
      have hcont : ContinuousOn ψ (Icc (τ / 2) (3 * τ)) := by
        refine (((continuousOn_const.div (continuous_const.sub continuous_id).continuousOn ?_).pow
          2).add ((continuousOn_const.div continuous_id.continuousOn ?_).pow 2)).sub
          continuousOn_const
        · intro d hd; simp only [Pi.sub_apply, id_eq]; linarith [hd.2]
        · intro d hd; simp only [id_eq]; linarith [hd.1]
      have hleft : 0 < ψ (τ / 2) := by
        dsimp [ψ]
        have hd : τ / 2 ≠ 0 := by linarith
        have h1 : (-(2 * τ * (Real.sqrt 165 / 13)) / (τ / 2)) ^ 2 = 16 * 165 / 169 := by
          field_simp [hd]; nlinarith
        have h2 : 0 ≤ (-4 / (26 - 2 * τ - τ / 2)) ^ 2 := sq_nonneg _
        linarith
      have hright : ψ (3 * τ) < 0 := by
        dsimp [ψ]
        have hd : 3 * τ ≠ 0 := by linarith
        have h1 : (-(2 * τ * (Real.sqrt 165 / 13)) / (3 * τ)) ^ 2 = 220 / 507 := by
          field_simp [hd]; nlinarith
        have hden : 21 ≤ 26 - 2 * τ - 3 * τ := by linarith
        have h2 : (-4 / (26 - 2 * τ - 3 * τ)) ^ 2 ≤ 16 / 441 := by
          have hsq4 : (-4 / (26 - 2 * τ - 3 * τ)) ^ 2 = (4 / (26 - 2 * τ - 3 * τ)) ^ 2 := by ring
          have hle4 : 4 / (26 - 2 * τ - 3 * τ) ≤ 4 / 21 := by
            gcongr
          rw [hsq4]
          nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (by linarith : 0 ≤ 26 - 2 * τ - 3 * τ)]
        linarith
      obtain ⟨δ, hδ_mem, hδ_zero⟩ :=
        intermediate_value_Icc' (by linarith) hcont ⟨hright.le, hleft.le⟩
      exact ⟨δ, fun _ ↦ ⟨hδ_mem, by dsimp [ψ] at hδ_zero; linarith⟩⟩
    · exact ⟨1, fun h ↦ (hτ h).elim⟩
  choose δ hδ_spec using h_exists
  exact ⟨δ, hδ_spec⟩

private lemma example2_xTilde_kkt {δ : ℝ → ℝ}
    (hδ_spec : ∀ τ ∈ Ioo (0 : ℝ) 1,
      δ τ ∈ Icc (τ / 2) (3 * τ) ∧
      (-4 / (26 - 2 * τ - δ τ)) ^ 2 + (-(2 * τ * (Real.sqrt 165 / 13)) / δ τ) ^ 2 = 1)
    {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ‖example2XTildeOf δ τ‖ = 1 ∧
      IsTrsKKT (example2H τ) (example2c τ) (example2XTildeOf δ τ) (13 - 2 * τ - δ τ) := by
  obtain ⟨hδ_mem, hδ_eq⟩ := hδ_spec τ hτ
  have hδ_pos : 0 < δ τ := by linarith [hδ_mem.1, hτ.1]
  have hden_pos : 0 < 26 - 2 * τ - δ τ := by linarith [hδ_mem.2, hτ.2]
  have hnorm : ‖example2XTildeOf δ τ‖ = 1 := by
    have hsq : ‖example2XTildeOf δ τ‖ ^ 2 = 1 := by
      rw [norm_euclidean_sq]
      simp only [example2XTildeOf, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith [show (-4 / (26 - 2 * τ - δ τ)) * (-4 / (26 - 2 * τ - δ τ)) +
        (-(2 * τ * (Real.sqrt 165 / 13)) / δ τ) * (-(2 * τ * (Real.sqrt 165 / 13)) / δ τ) =
        (-4 / (26 - 2 * τ - δ τ)) ^ 2 + (-(2 * τ * (Real.sqrt 165 / 13)) / δ τ) ^ 2 by ring]
    nlinarith [norm_nonneg (example2XTildeOf δ τ)]
  refine ⟨hnorm, ?_⟩
  rw [isTrsKKT_iff]
  refine ⟨by linarith [hδ_mem.2, hτ.2], ?_, hnorm.le, by simp [hnorm]⟩
  ext i
  fin_cases i
  · simp [example2H, example2c, example2XTildeOf, mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hden_pos.ne']
    ring
  · simp [example2H, example2c, example2XTildeOf, mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hδ_pos.ne']
    ring

private lemma example2_xTilde_tendsto {δ : ℝ → ℝ}
    (hδ_spec : ∀ τ ∈ Ioo (0 : ℝ) 1,
      δ τ ∈ Icc (τ / 2) (3 * τ) ∧
      (-4 / (26 - 2 * τ - δ τ)) ^ 2 + (-(2 * τ * (Real.sqrt 165 / 13)) / δ τ) ^ 2 = 1) :
    Tendsto (example2XTildeOf δ) (𝓝[>] 0) (𝓝 example2Tilde0) ∧
      Tendsto (fun τ ↦ example2Obj τ (example2XTildeOf δ τ) - example2Obj τ example2Bar)
        (𝓝[>] 0) (𝓝 0) := by
  have hs_sq : Real.sqrt 165 ^ 2 = 165 := Real.sq_sqrt (by norm_num)
  have hδ_tendsto : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
    have h3t : Tendsto (fun τ : ℝ ↦ 3 * τ) (𝓝 0) (𝓝 (3 * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ))
      (h := fun τ ↦ 3 * τ) tendsto_const_nhds
      (by simpa using h3t.mono_left nhdsWithin_le_nhds) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
      linarith [(hδ_spec τ hτ).1.1, hτ.1]
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
      exact (hδ_spec τ hτ).1.2
  have hx0_tendsto : Tendsto (fun τ ↦ (example2XTildeOf δ τ).ofLp 0) (𝓝[>] 0) (𝓝 (-2 / 13)) := by
    simp only [example2XTildeOf, Matrix.cons_val_zero]
    have hden_tendsto : Tendsto (fun τ ↦ 26 - 2 * τ - δ τ) (𝓝[>] 0) (𝓝 26) := by
      have h1 : Tendsto (fun τ : ℝ ↦ 26 - 2 * τ) (𝓝[>] 0) (𝓝 26) := by
        have : Tendsto (fun τ : ℝ ↦ 26 - 2 * τ) (𝓝 0) (𝓝 (26 - 2 * 0)) :=
          tendsto_const_nhds.sub (tendsto_id.const_mul 2)
        simpa using this.mono_left nhdsWithin_le_nhds
      simpa using h1.sub hδ_tendsto
    have hdiv : Tendsto (fun τ ↦ (-4 : ℝ) / (26 - 2 * τ - δ τ)) (𝓝[>] 0) (𝓝 (-4 / 26)) :=
      tendsto_const_nhds.div hden_tendsto (by norm_num)
    convert hdiv using 2
    norm_num
  have hx1_tendsto :
      Tendsto (fun τ ↦ (example2XTildeOf δ τ).ofLp 1) (𝓝[>] 0) (𝓝 (-Real.sqrt 165 / 13)) := by
    simp only [example2XTildeOf, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hquot_tendsto : Tendsto (fun τ ↦ τ / δ τ) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have hbound : ∀ᶠ τ in 𝓝[>] 0, |(τ / δ τ) - 1 / 2| ≤ 10 * τ := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
        obtain ⟨hδ_mem, hδ_eq⟩ := hδ_spec τ hτ
        have hδ_pos : 0 < δ τ := by linarith [hδ_mem.1, hτ.1]
        have hden_pos : 0 < 26 - 2 * τ - δ τ := by linarith [hδ_mem.2, hτ.2]
        have hx1_sq : (-(2 * τ * (Real.sqrt 165 / 13)) / δ τ) ^ 2 =
            4 * (165 / 169) * (τ / δ τ) ^ 2 := by
          field_simp [hδ_pos.ne']; nlinarith
        have hratio_ge : 1 / 3 ≤ τ / δ τ := by
          rw [div_le_div_iff₀ (by norm_num) hδ_pos]; linarith [hδ_mem.2]
        have h_exact : (τ / δ τ) ^ 2 =
            (1 - (-4 / (26 - 2 * τ - δ τ)) ^ 2) * (169 / (4 * 165)) := by
          linarith
        have hpos_sum : 5 / 6 ≤ τ / δ τ + 1 / 2 := by linarith
        have hprod : ((τ / δ τ) - 1 / 2) * ((τ / δ τ) + 1 / 2) =
            (4 / 169 - (-4 / (26 - 2 * τ - δ τ)) ^ 2) * (169 / (4 * 165)) := by
          linarith
        have h4_diff : |4 / 169 - (-4 / (26 - 2 * τ - δ τ)) ^ 2| ≤ 10 * τ := by
          have hnum : 4 / 169 - (-4 / (26 - 2 * τ - δ τ)) ^ 2 =
              4 * ((26 - 2 * τ - δ τ) ^ 2 - 26 ^ 2) / (169 * (26 - 2 * τ - δ τ) ^ 2) := by
            field_simp [hden_pos.ne']; ring
          have hden_big_pos : 0 < 169 * (26 - 2 * τ - δ τ) ^ 2 :=
            mul_pos (by norm_num) (sq_pos_of_pos hden_pos)
          rw [hnum, abs_div, abs_of_pos hden_big_pos, div_le_iff₀ hden_big_pos]
          have htop : |4 * ((26 - 2 * τ - δ τ) ^ 2 - 26 ^ 2)| ≤ 4 * 52 * (5 * τ) := by
            have hfac : 4 * ((26 - 2 * τ - δ τ) ^ 2 - 26 ^ 2) =
                -(4 * (52 - 2 * τ - δ τ) * (2 * τ + δ τ)) := by ring
            rw [hfac, abs_neg, abs_of_pos (by nlinarith [hδ_mem.1, hδ_mem.2, hτ.1, hτ.2])]
            nlinarith [hδ_mem.1, hδ_mem.2, hτ.1, hτ.2]
          have hbot : 169 * 21 ^ 2 ≤ 169 * (26 - 2 * τ - δ τ) ^ 2 := by
            nlinarith [hδ_mem.2, hτ.2]
          nlinarith [hτ.1]
        rw [abs_le]
        constructor <;> nlinarith [abs_le.mp h4_diff]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun τ ↦ 1 / 2 - 10 * τ) (h := fun τ ↦ 1 / 2 + 10 * τ) ?_ ?_ ?_ ?_
      · have : Tendsto (fun τ : ℝ ↦ 1 / 2 - 10 * τ) (𝓝 0) (𝓝 (1 / 2 - 10 * 0)) :=
          tendsto_const_nhds.sub (tendsto_id.const_mul 10)
        simpa using this.mono_left nhdsWithin_le_nhds
      · have : Tendsto (fun τ : ℝ ↦ 1 / 2 + 10 * τ) (𝓝 0) (𝓝 (1 / 2 + 10 * 0)) :=
          tendsto_const_nhds.add (tendsto_id.const_mul 10)
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [hbound] with τ hτ; linarith [(abs_le.mp hτ).1]
      · filter_upwards [hbound] with τ hτ; linarith [(abs_le.mp hτ).2]
    have heq_fun : (fun τ ↦ -(2 * τ * (Real.sqrt 165 / 13)) / δ τ) =
        fun τ ↦ -(2 * (Real.sqrt 165 / 13)) * (τ / δ τ) := by
      ext τ; ring
    rw [heq_fun]
    have hmul := hquot_tendsto.const_mul (-(2 * (Real.sqrt 165 / 13)))
    convert hmul using 2
    ring
  have hx_tendsto : Tendsto (example2XTildeOf δ) (𝓝[>] 0) (𝓝 example2Tilde0) := by
    have hpi : Tendsto (fun τ ↦ (example2XTildeOf δ τ).ofLp) (𝓝[>] 0) (𝓝 example2Tilde0.ofLp) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · simpa [example2Tilde0] using hx0_tendsto
      · simpa [example2Tilde0] using hx1_tendsto
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.tendsto _).comp hpi
  refine ⟨hx_tendsto, ?_⟩
  have hbar_const : ∀ τ : ℝ, example2Obj τ example2Bar =
      (13 / 2) * (-2 / 13) ^ 2 - (13 / 2) * (-Real.sqrt 165 / 13) ^ 2 + 4 * (-2 / 13) := by
    intro τ
    simp only [example2Obj, example2Bar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero]
    ring
  have h1' := (((((hx0_tendsto.pow 2).const_mul (13 / 2)).sub
    ((hx1_tendsto.pow 2).const_mul (13 / 2))).add
    (hx0_tendsto.const_mul 4)).add
    ((tendsto_id.mono_left nhdsWithin_le_nhds).mul
      ((hx1_tendsto.sub_const (Real.sqrt 165 / 13)).pow 2))).sub_const
      ((13 / 2) * (-2 / 13) ^ 2 - (13 / 2) * (-Real.sqrt 165 / 13) ^ 2 + 4 * (-2 / 13))
  have hlim0 :
      (13 / 2) * (-2 / 13) ^ 2 - (13 / 2) * (-Real.sqrt 165 / 13) ^ 2 + 4 * (-2 / 13) +
        0 * (-Real.sqrt 165 / 13 - Real.sqrt 165 / 13) ^ 2 -
        ((13 / 2) * (-2 / 13) ^ 2 - (13 / 2) * (-Real.sqrt 165 / 13) ^ 2 + 4 * (-2 / 13)) = 0 := by
    ring
  rw [hlim0] at h1'
  have h1 : Tendsto (fun τ ↦ example2Obj τ (example2XTildeOf δ τ) - example2Obj τ example2Bar)
      (𝓝[>] 0) (𝓝 0) := by
    refine h1'.congr (fun τ ↦ ?_)
    dsimp only [id_eq]
    rw [hbar_const τ]
    dsimp only [example2Obj]
  exact h1

private lemma example2_xTilde_isLocalMinOn {δ : ℝ → ℝ}
    (hδ_spec : ∀ τ ∈ Ioo (0 : ℝ) 1,
      δ τ ∈ Icc (τ / 2) (3 * τ) ∧
      (-4 / (26 - 2 * τ - δ τ)) ^ 2 + (-(2 * τ * (Real.sqrt 165 / 13)) / δ τ) ^ 2 = 1)
    {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    IsLocalMinOn (example2Obj τ) (unitBall (Fin 2)) (example2XTildeOf δ τ) := by
  obtain ⟨hδ_mem, _⟩ := hδ_spec τ hτ
  have hδ_pos : 0 < δ τ := by linarith [hδ_mem.1, hτ.1]
  have hden_pos : 0 < 26 - 2 * τ - δ τ := by linarith [hδ_mem.2, hτ.2]
  obtain ⟨hx_norm, hKKT⟩ := example2_xTilde_kkt hδ_spec hτ
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨1 / 4, by norm_num, fun y hy_dist hy_ball ↦ ?_⟩
  simp only [mem_unitBall_iff] at hy_ball
  rw [example2Obj_eq_trsObj_add, example2Obj_eq_trsObj_add]
  have hsub := trsObj_sub_eq_of_kkt (example2H_isHermitian τ) hKKT y
  let d0 := y.ofLp 0 - (example2XTildeOf δ τ).ofLp 0
  let d1 := y.ofLp 1 - (example2XTildeOf δ τ).ofLp 1
  have hquad_eq : dotProduct (y.ofLp - (example2XTildeOf δ τ).ofLp)
      ((example2H τ + (13 - 2 * τ - δ τ) • 1).mulVec (y.ofLp - (example2XTildeOf δ τ).ofLp)) =
      (26 - 2 * τ - δ τ) * d0 ^ 2 - δ τ * d1 ^ 2 := by
    simp [example2H, d0, d1, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hx0_abs : |(example2XTildeOf δ τ).ofLp 0| ≤ 1 / 5 := by
    simp only [example2XTildeOf, Matrix.cons_val_zero, abs_div, abs_neg]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hden_pos,
      div_le_div_iff₀ hden_pos (by norm_num)]
    linarith [hδ_mem.2, hτ.2]
  have hx_sum1 : (example2XTildeOf δ τ).ofLp 0 ^ 2 + (example2XTildeOf δ τ).ofLp 1 ^ 2 = 1 := by
    have h1 : ‖example2XTildeOf δ τ‖ ^ 2 = 1 := by rw [hx_norm, one_pow]
    rw [norm_euclidean_sq] at h1
    simpa [dotProduct, Fin.sum_univ_two, pow_two] using h1
  have hx1_sq : 24 / 25 ≤ (example2XTildeOf δ τ).ofLp 1 ^ 2 := by
    have h0_sq : (example2XTildeOf δ τ).ofLp 0 ^ 2 ≤ 1 / 25 := by
      nlinarith [sq_abs ((example2XTildeOf δ τ).ofLp 0), abs_nonneg ((example2XTildeOf δ τ).ofLp 0)]
    linarith only [hx_sum1, h0_sq]
  have h1_sub_y : 1 - ‖y‖ ^ 2 =
      -(2 * ((example2XTildeOf δ τ).ofLp 0 * d0 + (example2XTildeOf δ τ).ofLp 1 * d1) +
        (d0 ^ 2 + d1 ^ 2)) := by
    rw [norm_euclidean_sq]
    simp only [d0, d1, dotProduct, Fin.sum_univ_two, pow_two]
    linarith only [hx_sum1]
  have hdot_le : 2 * ((example2XTildeOf δ τ).ofLp 0 * d0 + (example2XTildeOf δ τ).ofLp 1 * d1) +
      (d0 ^ 2 + d1 ^ 2) ≤ 0 := by
    have h1 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    linarith only [h1_sub_y, h1]
  have hd_small : d0 ^ 2 + d1 ^ 2 < 1 / 16 := by
    rw [dist_eq_norm] at hy_dist
    have h1 : ‖y - example2XTildeOf δ τ‖ ^ 2 < (1 / 4) ^ 2 := by
      nlinarith [norm_nonneg (y - example2XTildeOf δ τ)]
    rw [norm_euclidean_sq] at h1
    simp only [d0, d1, WithLp.ofLp_sub, Pi.sub_apply, dotProduct, Fin.sum_univ_two, pow_two]
      at h1 ⊢
    linarith
  have hquad_nonneg := example2_local_quad_nonneg (a := 26 - 2 * τ - δ τ) (b := δ τ)
    (lam := 13 - 2 * τ - δ τ) (by linarith [hδ_mem.2, hτ.2])
    (by linarith [hδ_mem.2, hτ.2]) (by linarith [hδ_mem.2, hτ.2])
    hx0_abs hx1_sq hdot_le hd_small
  rw [hquad_eq, h1_sub_y] at hsub
  linarith only [hsub, hquad_nonneg]

/-- **Example 2.2, part 2**: for `τ ∈ (0, 1)`, `x̄` remains globally optimal
while `(TRS)_τ` possesses a local non-global minimizer `x̃(τ)` converging to `x̃` with vanishing
objective gap `q_τ(x̃(τ)) - q_τ(x̄) → 0` as `τ → 0⁺`. -/
theorem example2_small_tau_gap_tendsto_zero :
    ∃ xTilde : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ τ ∈ Ioo (0 : ℝ) 1,
        IsTrsGlobalMin (example2H τ) (example2c τ) example2Bar ∧
        xTilde τ ∈ unitBall (Fin 2) ∧
        IsLocalMinOn (example2Obj τ) (unitBall (Fin 2)) (xTilde τ) ∧
        ¬ IsTrsGlobalMin (example2H τ) (example2c τ) (xTilde τ)) ∧
      Tendsto xTilde (𝓝[>] 0) (𝓝 example2Tilde0) ∧
      Tendsto (fun τ ↦ example2Obj τ (xTilde τ) - example2Obj τ example2Bar)
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ, hδ_spec⟩ := example2_delta_exists
  obtain ⟨hx_tendsto, hgap_tendsto⟩ := example2_xTilde_tendsto hδ_spec
  refine ⟨example2XTildeOf δ, ?_, hx_tendsto, hgap_tendsto⟩
  intro τ hτ
  obtain ⟨hδ_mem, _⟩ := hδ_spec τ hτ
  have hδ_pos : 0 < δ τ := by linarith [hδ_mem.1, hτ.1]
  obtain ⟨hx_norm, hKKT⟩ := example2_xTilde_kkt hδ_spec hτ
  refine ⟨?_, (mem_unitBall_iff (Fin 2) _).mpr hx_norm.le,
    example2_xTilde_isLocalMinOn hδ_spec hτ, ?_⟩
  · refine ⟨by simp [example2Bar_norm], fun y hy ↦ ?_⟩
    have h0 := example2_tau_zero_globalMins.1.2 y hy
    have hbar_val : example2Obj τ example2Bar = example2Obj 0 example2Bar := by
      simp [example2Obj, example2Bar]
    have hy_ge : example2Obj 0 y ≤ example2Obj τ y := by
      simp only [example2Obj, zero_mul, add_zero, le_add_iff_nonneg_right]
      exact mul_nonneg hτ.1.le (sq_nonneg _)
    rw [example2Obj_eq_trsObj_add, example2Obj_eq_trsObj_add] at hbar_val hy_ge
    linarith
  · intro hgmin
    obtain ⟨lam₀, ⟨hKKT₀, hge⟩, _⟩ :=
      (isTrsGlobalMin_iff_existsUnique_kkt (example2H_isHermitian τ) (example2c τ)
        (example2XTildeOf δ τ)).mp hgmin
    have heq : 13 - 2 * τ - δ τ = lam₀ := hKKT.unique_lam hKKT₀
    rw [minEig_example2H_of_le (by linarith [hτ.2])] at hge
    linarith only [heq, hge, hδ_pos]

end Example2

end Papers.arxiv_2207_05597
