module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Mach, Lothar Reichel, and Marc Van
   Barel, "Adaptive cross approximation for Tikhonov regularization in general form",
   arXiv:2204.05740 (v1), https://arxiv.org/abs/2204.05740 (2022-04-12). Original paper copyright
   (c) 2022 Thomas Mach, Lothar Reichel, and Marc Van Barel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2204_05740.ModifiedDiscrepancy
public import Papers.arxiv_2204_05740.RegularizationMatrices
public import Papers.arxiv_2204_05740.StoppingCriterion
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Concrete Non-Vacuity and Sharpness Witnesses for ACA General-Form Tikhonov

Concrete positive and negative benchmark witnesses for the formalization of Thomas Mach, Lothar
Reichel, and Marc Van Barel, *Adaptive cross approximation for Tikhonov regularization in general
form*, `arXiv:2204.05740v1`: atomless 2D electrostatic Coulomb Galerkin stiffness symmetry and
entry positivity, greedy rank-`2` ACA exactness and zero-pivot / step-count sharpness,
joint-kernel conditions and full-space non-uniqueness after rank-`1` ACA approximation, Morozov
discrepancy zero-noise convergence to the `L`-minimal-norm solution, skinny QR subspace reduction,
modified discrepancy solvability with both nonsingular and singular `R_L`, and the minimal ACA
stopping step `k*`. All results are proved under standard Lean axioms.

## Main declarations

- **Greedy ACA benchmark and sharpness witnesses**:
  `Papers.arxiv_2204_05740.aca_greedy_rankTwo_fin_three`,
  `Papers.arxiv_2204_05740.aca_greedy_rankTwo_fin_three_one_step_ne`,
  `Papers.arxiv_2204_05740.aca_zeroPivot_fin_three_ne`.
- **Coulomb Galerkin stiffness witness**:
  `Papers.arxiv_2204_05740.coulomb_galerkin_stiffness_symm_witness`.
- **Joint-kernel and full-space non-uniqueness witnesses**:
  `Papers.arxiv_2204_05740.hasJointTrivialKernel_greedyRankTwo_acaRegFirst_fin_three`,
  `Papers.arxiv_2204_05740.fullSpace_acaTikhonov_nonunique_witness`.
- **Discrepancy convergence, skinny QR, and singular `R_L` separation witnesses**:
  `Papers.arxiv_2204_05740.discrepancy_convergence_L1_fin_three_witness`,
  `Papers.arxiv_2204_05740.aca_skinny_qr_tikhonov_fin_three_witness`,
  `Papers.arxiv_2204_05740.aca_general_form_L1_pipeline_fin_three_witness`,
  `Papers.arxiv_2204_05740.aca_singular_rl_fin_three_witness`.
- **ACA stopping criterion pipeline witness**:
  `Papers.arxiv_2204_05740.aca_stopping_criterion_pipeline_witness`.

## Source correspondence

- `paper15.tex`:
  - Section 1 (`\eqref{discrp}`, `\eqref{potential}`, lines 214–266):
    `Papers.arxiv_2204_05740.coulomb_galerkin_stiffness_symm_witness`,
    `Papers.arxiv_2204_05740.discrepancy_convergence_L1_fin_three_witness`.
  - Section 2 (lines 289–380):
    `Papers.arxiv_2204_05740.aca_greedy_rankTwo_fin_three`,
    `Papers.arxiv_2204_05740.aca_greedy_rankTwo_fin_three_one_step_ne`,
    `Papers.arxiv_2204_05740.aca_zeroPivot_fin_three_ne`.
  - Section 3.1 (`\eqref{QRfact}`–`\eqref{reduced}`, lines 387–481, esp. line 430):
    `Papers.arxiv_2204_05740.fullSpace_acaTikhonov_nonunique_witness`,
    `Papers.arxiv_2204_05740.aca_skinny_qr_tikhonov_fin_three_witness`.
  - Section 3.2 (`\eqref{discr2}`, lines 496–520) and Section 4 (`\eqref{L1}`, lines 569–585):
    `Papers.arxiv_2204_05740.hasJointTrivialKernel_greedyRankTwo_acaRegFirst_fin_three`,
    `Papers.arxiv_2204_05740.aca_general_form_L1_pipeline_fin_three_witness`,
    `Papers.arxiv_2204_05740.aca_singular_rl_fin_three_witness`.
  - Section 3.3 (`\eqref{Sk}`, lines 522–566):
    `Papers.arxiv_2204_05740.aca_stopping_criterion_pipeline_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_05740

open Matrix
open PaperLib.Matrix (vecL2NormSq vecL2NormSq_def)
open scoped InnerProductSpace Matrix

/-! ### 1. Shared benchmark helpers -/

section Helpers

private lemma transpose_mul_self_of_isUnitaryCols {m ι : Type*} [Fintype m] [DecidableEq ι]
    {Q : Matrix m ι ℝ} (hQ : Q.IsUnitaryCols) : Qᵀ * Q = 1 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQ

private lemma norm_sq_eq_vecL2NormSq {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) :
    ‖u‖ ^ 2 = vecL2NormSq u.ofLp := by
  rw [EuclideanSpace.norm_sq_eq, vecL2NormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma norm_toEuclideanLin_of_isUnitaryCols {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq ι] {Q : Matrix m ι ℝ} (hQ : Q.IsUnitaryCols) (z : EuclideanSpace ℝ ι) :
    ‖Q.toEuclideanLin z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_vecL2NormSq, show (Q.toEuclideanLin z).ofLp = Q *ᵥ z.ofLp from rfl,
    ← dotProduct_transpose_mul_self_mulVec, transpose_mul_self_of_isUnitaryCols hQ, one_mulVec,
    EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

private def benchA : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![4, 3, 2], ![2, 4, 6]]

private def benchPivots : ℕ → Fin 3 × Fin 3 := fun t ↦ if t = 0 then (0, 0) else (1, 2)

private lemma acaRowVec_greedy_zero : acaRowVec benchA benchPivots 0 = ![2, 1, 0] := by
  ext j; rw [acaRowVec_eq]; fin_cases j <;> simp [benchA, benchPivots]

private lemma acaPivotVal_greedy_zero : acaPivotVal benchA benchPivots 0 = 2 := by
  rw [acaPivotVal_def]; change acaRowVec benchA benchPivots 0 0 = 2
  rw [acaRowVec_greedy_zero]; simp

private lemma acaColVec_greedy_zero : acaColVec benchA benchPivots 0 = ![1, 2, 1] := by
  ext i; rw [acaColVec_eq, acaPivotVal_greedy_zero, Fin.sum_univ_zero, sub_zero]
  fin_cases i <;> norm_num [benchA, benchPivots]

private lemma acaRowVec_greedy_one : acaRowVec benchA benchPivots 1 = ![0, 1, 2] := by
  ext j; rw [acaRowVec_eq, Fin.sum_univ_one]
  simp only [Fin.val_zero, benchPivots, ite_false, one_ne_zero]
  rw [acaColVec_greedy_zero, acaRowVec_greedy_zero]; fin_cases j <;> norm_num [benchA]

private lemma acaPivotVal_greedy_one : acaPivotVal benchA benchPivots 1 = 2 := by
  rw [acaPivotVal_def]; change acaRowVec benchA benchPivots 1 2 = 2
  rw [acaRowVec_greedy_one]; simp

private lemma benchA_xHat_eq :
    benchA.toEuclideanLin (WithLp.toLp 2 ![0, 1, 2]) = WithLp.toLp 2 ![1, 7, 16] := by
  apply WithLp.ofLp_injective 2; ext i
  fin_cases i <;> norm_num [benchA, toEuclideanLin, toLpLin_apply]

private lemma acaRegFirst_ones_eq_zero : acaRegFirst 3 *ᵥ ![1, 1, 1] = 0 :=
  acaRegFirst_mulVec_eq_zero_iff.mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl

private lemma four_le_norm_benchA_sub_gHat {z : EuclideanSpace ℝ (Fin 3)}
    (hz : acaRegFirst 3 *ᵥ z.ofLp = 0) :
    4 ≤ ‖benchA.toEuclideanLin z - WithLp.toLp 2 ![1, 7, 16]‖ := by
  have hconst := acaRegFirst_mulVec_eq_zero_iff.mp hz
  set c : ℝ := z.ofLp 0
  have hz1 : z.ofLp 1 = c := hconst 1 0
  have hz2 : z.ofLp 2 = c := hconst 2 0
  refine (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, WithLp.ofLp_sub, Pi.sub_apply,
    toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, benchA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hz1, hz2]
  nlinarith [sq_nonneg (39 * c - 43)]

end Helpers

/-! ### 2. Concrete `Fin 3 × Fin 3` nonsymmetric greedy ACA witnesses -/

section GreedyAcaWitnesses

/-- **Positive benchmark witness**: on the nonsymmetric rank-`2` matrix
`A = [[2, 1, 0], [4, 3, 2], [2, 4, 6]]`, two steps of greedy ACA starting from row `0` select
maximal-magnitude pivots `(0, 0)` and `(1, 2)` with nonzero pivot values `(2, 2)`, recover
`A.rank = 2`, and achieve `acaApprox A pivots 2 = A` and `acaRem A pivots 2 = 0`. -/
theorem aca_greedy_rankTwo_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![4, 3, 2], ![2, 4, 6]]
    let pivots : ℕ → Fin 3 × Fin 3 := fun t ↦ if t = 0 then (0, 0) else (1, 2)
    ¬ A.IsSymm ∧
      IsMaxAbsPivot (acaRowVec A pivots 0) (pivots 0).2 ∧
      IsMaxAbsPivot (acaColVec A pivots 0) (pivots 1).1 ∧
      IsMaxAbsPivot (acaRowVec A pivots 1) (pivots 1).2 ∧
      (∀ t < 2, acaPivotVal A pivots t ≠ 0) ∧
      A.rank = 2 ∧ acaApprox A pivots 2 = A ∧ acaRem A pivots 2 = 0 := by
  intro A pivots; change ¬ benchA.IsSymm ∧ _
  have hnsym : ¬ benchA.IsSymm := fun h ↦ by have h01 := h.apply 0 1; simp [benchA] at h01
  have hmax_r0 : IsMaxAbsPivot (acaRowVec benchA benchPivots 0) (benchPivots 0).2 := by
    rw [isMaxAbsPivot_iff]; intro j
    change |acaRowVec benchA benchPivots 0 j| ≤ |acaRowVec benchA benchPivots 0 0|
    rw [acaRowVec_greedy_zero]; fin_cases j <;> simp
  have hmax_c0 : IsMaxAbsPivot (acaColVec benchA benchPivots 0) (benchPivots 1).1 := by
    rw [isMaxAbsPivot_iff]; intro i
    change |acaColVec benchA benchPivots 0 i| ≤ |acaColVec benchA benchPivots 0 1|
    rw [acaColVec_greedy_zero]; fin_cases i <;> simp
  have hmax_r1 : IsMaxAbsPivot (acaRowVec benchA benchPivots 1) (benchPivots 1).2 := by
    rw [isMaxAbsPivot_iff]; intro j
    change |acaRowVec benchA benchPivots 1 j| ≤ |acaRowVec benchA benchPivots 1 2|
    rw [acaRowVec_greedy_one]; fin_cases j <;> simp
  have hpiv : ∀ t < 2, acaPivotVal benchA benchPivots t ≠ 0 := fun t ht ↦ by
    interval_cases t <;> [rw [acaPivotVal_greedy_zero]; rw [acaPivotVal_greedy_one]] <;> norm_num
  have hrank_ge : 2 ≤ benchA.rank := by
    have hcore := isUnit_submatrix_of_acaPivotVal_ne_zero benchA benchPivots 2 hpiv
    calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ = (benchA.submatrix (fun s : Fin 2 ↦ (benchPivots s).1)
            (fun s : Fin 2 ↦ (benchPivots s).2)).rank := (rank_of_isUnit _ hcore).symm
      _ ≤ benchA.rank := rank_submatrix_le benchA _ _
  have happ_eq : acaApprox benchA benchPivots 2 = benchA := by
    ext i j; rw [acaApprox_apply, Fin.sum_univ_two]
    have hc1 : acaColVec benchA benchPivots 1 = ![0, 1, 3] := by
      ext r; rw [acaColVec_eq, Fin.sum_univ_one]
      change (acaPivotVal benchA benchPivots 1)⁻¹ *
        (benchA r 2 - acaColVec benchA benchPivots 0 r * acaRowVec benchA benchPivots 0 2) = _
      rw [acaPivotVal_greedy_one, acaColVec_greedy_zero, acaRowVec_greedy_zero]
      fin_cases r <;> norm_num [benchA]
    change acaColVec benchA benchPivots 0 i * acaRowVec benchA benchPivots 0 j +
      acaColVec benchA benchPivots 1 i * acaRowVec benchA benchPivots 1 j = benchA i j
    rw [acaColVec_greedy_zero, acaRowVec_greedy_zero, hc1, acaRowVec_greedy_one]
    fin_cases i <;> fin_cases j <;> norm_num [benchA]
  have hrank : benchA.rank = 2 :=
    le_antisymm (happ_eq ▸ rank_acaApprox_le benchA benchPivots 2) hrank_ge
  exact ⟨hnsym, hmax_r0, hmax_c0, hmax_r1, hpiv, hrank, happ_eq,
    acaRem_eq_zero_of_rank_eq benchA benchPivots 2 hpiv hrank⟩

/-- **Negative step-count witness**: one step of greedy ACA on the rank-`2` matrix
`[[2, 1, 0], [4, 3, 2], [2, 4, 6]]` leaves a nonzero remainder (`acaApprox A pivots 1 ≠ A` and
`acaRem A pivots 1 ≠ 0`). -/
theorem aca_greedy_rankTwo_fin_three_one_step_ne :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![4, 3, 2], ![2, 4, 6]]
    let pivots : ℕ → Fin 3 × Fin 3 := fun t ↦ if t = 0 then (0, 0) else (1, 2)
    acaApprox A pivots 1 ≠ A ∧ acaRem A pivots 1 ≠ 0 := by
  intro A pivots
  have happ : acaApprox benchA benchPivots 1 ≠ benchA := fun h ↦ by
    have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 2 2) h
    rw [acaApprox_apply, Fin.sum_univ_one] at h22
    change acaColVec benchA benchPivots 0 2 * acaRowVec benchA benchPivots 0 2 = benchA 2 2 at h22
    rw [acaColVec_greedy_zero, acaRowVec_greedy_zero] at h22; simp [benchA] at h22
  exact ⟨happ, fun hrem ↦ happ (by rw [acaRem_def, sub_eq_zero] at hrem; exact hrem.symm)⟩

/-- **Negative pivot-nonvanishing witness**: choosing a zero pivot `(0, 2)` at step `0` on
`A = [[2, 1, 0], [4, 3, 2], [2, 4, 6]]` causes 2-step ACA to fail to recover `A`, showing that the
nonzero-pivot hypothesis in `Papers.arxiv_2204_05740.acaApprox_eq_self_of_rank_eq` is
necessary. -/
theorem aca_zeroPivot_fin_three_ne :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![4, 3, 2], ![2, 4, 6]]
    let pivotsBad : ℕ → Fin 3 × Fin 3 := fun t ↦ if t = 0 then (0, 2) else (1, 1)
    acaPivotVal A pivotsBad 0 = 0 ∧ acaApprox A pivotsBad 2 ≠ A := by
  intro A pivotsBad
  have hr0 : ∀ j : Fin 3, acaRowVec A pivotsBad 0 j = A 0 j := fun j ↦ by
    rw [acaRowVec_eq]; simp [pivotsBad]
  have hp0 : acaPivotVal A pivotsBad 0 = 0 := by rw [acaPivotVal_def, hr0]; simp [A, pivotsBad]
  have hc0 : ∀ i : Fin 3, acaColVec A pivotsBad 0 i = 0 := fun i ↦ by rw [acaColVec_eq, hp0]; simp
  have hr1 : acaRowVec A pivotsBad 1 0 = 4 := by
    rw [acaRowVec_eq, Fin.sum_univ_one]; simp [A, pivotsBad, hc0]
  have hp1 : acaPivotVal A pivotsBad 1 = 3 := by
    rw [acaPivotVal_def, acaRowVec_eq, Fin.sum_univ_one]; simp [A, pivotsBad, hc0]
  have hc1_0 : acaColVec A pivotsBad 1 0 = 1 / 3 := by
    rw [acaColVec_eq, hp1, Fin.sum_univ_one]; simp [A, pivotsBad, hc0]
  refine ⟨hp0, fun h ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
  rw [acaApprox_apply, Fin.sum_univ_two] at h00
  simp only [Fin.val_zero, Fin.val_one, hc0, zero_mul, zero_add, hc1_0, hr1] at h00
  norm_num [A] at h00

end GreedyAcaWitnesses

/-! ### 3. Electrostatic Coulomb Galerkin stiffness witness -/

section CoulombWitness

open MeasureTheory

private noncomputable def e2ToProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma e2ToProd_apply (x : EuclideanSpace ℝ (Fin 2)) : e2ToProd x = (x 0, x 1) := by
  simp [e2ToProd]

private lemma measurePreserving_e2ToProd :
    MeasurePreserving e2ToProd (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma integrableOn_and_integral_abs_sub_rpow_Icc {a b c : ℝ} (hab : a ≤ b)
    (hc : c ∈ Set.Icc a b) :
    IntegrableOn (fun y : ℝ ↦ |c - y| ^ (-1 / 2 : ℝ)) (Set.Icc a b) volume ∧
      ∫ y in Set.Icc a b, |c - y| ^ (-1 / 2 : ℝ) ≤ 4 * (b - a) ^ (1 / 2 : ℝ) := by
  have hac : a ≤ c := hc.1
  have hcb : c ≤ b := hc.2
  have hL : IntervalIntegrable (fun y : ℝ ↦ |c - y| ^ (-1 / 2 : ℝ)) volume a c := by
    have h0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) volume 0 (c - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h1 : IntervalIntegrable (fun y : ℝ ↦ (c - y) ^ (-1 / 2 : ℝ)) volume a c := by
      simpa only [sub_zero, sub_sub_cancel] using (h0.comp_sub_left c).symm
    exact h1.congr fun y hy ↦ by
      rw [Set.uIoc_of_le hac] at hy; rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
  have hR : IntervalIntegrable (fun y : ℝ ↦ |c - y| ^ (-1 / 2 : ℝ)) volume c b := by
    have h0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) volume 0 (b - c) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h1 : IntervalIntegrable (fun y : ℝ ↦ (y - c) ^ (-1 / 2 : ℝ)) volume c b := by
      simpa only [zero_add, sub_add_cancel] using h0.comp_sub_right c
    exact h1.congr fun y hy ↦ by
      rw [Set.uIoc_of_le hcb] at hy; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1.le)]
  refine ⟨(integrableOn_Icc_iff_integrableOn_Ioc).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hL.trans hR)), ?_⟩
  have hv1 : ∫ y in a..c, |c - y| ^ (-1 / 2 : ℝ) = 2 * (c - a) ^ (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_congr (g := fun y : ℝ ↦ (c - y) ^ (-1 / 2 : ℝ)) fun y hy ↦ by
      rw [Set.uIcc_of_le hac] at hy; rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]]
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) c,
      sub_self, integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num)]
    norm_num; ring
  have hv2 : ∫ y in c..b, |c - y| ^ (-1 / 2 : ℝ) = 2 * (b - c) ^ (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_congr (g := fun y : ℝ ↦ (y - c) ^ (-1 / 2 : ℝ)) fun y hy ↦ by
      rw [Set.uIcc_of_le hcb] at hy; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]]
    rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) c,
      sub_self, integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num)]
    norm_num; ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_add_adjacent_intervals hL hR, hv1, hv2]
  have h1 : (c - a) ^ (1 / 2 : ℝ) ≤ (b - a) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (sub_nonneg.mpr hac) (by linarith) (by norm_num)
  have h2 : (b - c) ^ (1 / 2 : ℝ) ≤ (b - a) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (sub_nonneg.mpr hcb) (by linarith) (by norm_num)
  linarith

private lemma integrable_prod_rpow_box :
    let ρ : Measure (ℝ × ℝ) :=
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 3)).prod
        ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
    Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      |p.1.1 - p.2.1| ^ (-1 / 2 : ℝ) * |p.1.2 - p.2.2| ^ (-1 / 2 : ℝ)) (ρ.prod ρ) := by
  intro ρ
  let ρ₀ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 3)
  let ρ₁ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    |p.1.1 - p.2.1| ^ (-1 / 2 : ℝ) * |p.1.2 - p.2.2| ^ (-1 / 2 : ℝ)
  have hF_aesm : AEStronglyMeasurable F (ρ.prod ρ) :=
    (((continuous_abs.comp (continuous_fst.fst.sub continuous_snd.fst)).measurable.pow_const _).mul
      ((continuous_abs.comp
        (continuous_fst.snd.sub continuous_snd.snd)).measurable.pow_const _)).aestronglyMeasurable
  have hmem : ∀ᵐ x ∂ρ, x ∈ Set.Icc (0 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rw [show ρ = (volume : Measure (ℝ × ℝ)).restrict (Set.Icc (0 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 1) from
      Measure.prod_restrict _ _]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  rw [integrable_prod_iff hF_aesm]
  refine ⟨hmem.mono fun x hx ↦
    (integrableOn_and_integral_abs_sub_rpow_Icc (by norm_num) hx.1).1.integrable.mul_prod
      (integrableOn_and_integral_abs_sub_rpow_Icc (by norm_num) hx.2).1.integrable, ?_⟩
  let C : ℝ := (4 * (3 - 0 : ℝ) ^ (1 / 2 : ℝ)) * (4 * (1 - 0 : ℝ) ^ (1 / 2 : ℝ))
  refine (integrable_const C).mono' hF_aesm.norm.integral_prod_right' (hmem.mono fun x hx ↦ ?_)
  have hnn : ∀ y, ‖F (x, y)‖ = |x.1 - y.1| ^ (-1 / 2 : ℝ) * |x.2 - y.2| ^ (-1 / 2 : ℝ) :=
    fun y ↦ Real.norm_of_nonneg (by positivity)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp_rw [hnn]
  rw [integral_prod_mul (fun y₁ ↦ |x.1 - y₁| ^ (-1 / 2 : ℝ)) (fun y₂ ↦ |x.2 - y₂| ^ (-1 / 2 : ℝ))]
  exact mul_le_mul (integrableOn_and_integral_abs_sub_rpow_Icc (by norm_num) hx.1).2
    (integrableOn_and_integral_abs_sub_rpow_Icc (by norm_num) hx.2).2
    (integral_nonneg fun _ ↦ by positivity) (by positivity)

/-- **Coulomb Galerkin stiffness symmetry and nontriviality witness**: on `EuclideanSpace ℝ (Fin 2)`
with atomless Lebesgue measure restricted to `S₀ = [0, 1] × [0, 1]` and `S₁ = [2, 3] × [0, 1]`,
permittivity `ε₀ = 1`, and indicator basis `v 0 = 1_{S₀}`, `v 1 = 1_{S₁}`, the singular diagonal
has measure `0`, all integrands are integrable, the stiffness matrix is symmetric, and both entry
`(0, 1)` and entry `(0, 0)` are strictly positive. -/
theorem coulomb_galerkin_stiffness_symm_witness :
    let S₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
    let S₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (2 : ℝ) 3 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
    let ν : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)) :=
      MeasureTheory.volume.restrict (S₀ ∪ S₁)
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := ![S₀.indicator 1, S₁.indicator 1]
    MeasureTheory.NullSingletonClass ν ∧
    (ν.prod ν) {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | p.1 = p.2} = 0 ∧
    (∀ i j, MeasureTheory.Integrable
      (Function.uncurry fun x y ↦ coulombKernel 1 x y * v j x * v i y) (ν.prod ν)) ∧
    (kernelGalerkinStiffness ν (coulombKernel 1) v).IsSymm ∧
    0 < kernelGalerkinStiffness ν (coulombKernel 1) v 0 1 ∧
    0 < kernelGalerkinStiffness ν (coulombKernel 1) v 0 0 := by
  intro S₀ S₁ ν v; classical
  let S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := ![S₀, S₁]
  have hv_eq : ∀ k : Fin 2, v k = (S k).indicator 1 := fun k ↦ by fin_cases k <;> rfl
  have hS_meas : ∀ k : Fin 2, MeasurableSet (S k) := fun k ↦ by
    fin_cases k <;> exact ((isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous)).measurableSet
  have hnull : NullSingletonClass ν :=
    ⟨fun x ↦ nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton x))⟩
  have hcoord_zero : (ν.prod ν) {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      p.1 0 = p.2 0 ∨ p.1 1 = p.2 1} = 0 := by
    refine nonpos_iff_eq_zero.mp
      (((Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self) _).trans_eq ?_)
    have hmeas_coord : MeasurableSet
        {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
          p.1 0 = p.2 0 ∨ p.1 1 = p.2 1} :=
      ((isClosed_eq ((EuclideanSpace.proj 0).continuous.comp continuous_fst)
          ((EuclideanSpace.proj 0).continuous.comp continuous_snd)).union
        (isClosed_eq ((EuclideanSpace.proj 1).continuous.comp continuous_fst)
          ((EuclideanSpace.proj 1).continuous.comp continuous_snd))).measurableSet
    rw [Measure.prod_apply hmeas_coord]
    have hslice : ∀ x : EuclideanSpace ℝ (Fin 2),
        (volume : Measure (EuclideanSpace ℝ (Fin 2))) {y | x 0 = y 0 ∨ x 1 = y 1} = 0 :=
      fun x ↦ by
      rw [show {y : EuclideanSpace ℝ (Fin 2) | x 0 = y 0 ∨ x 1 = y 1} =
          e2ToProd ⁻¹' (({x 0} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {x 1})) from by
          ext y; simp [e2ToProd_apply, eq_comm],
        measurePreserving_e2ToProd.measure_preimage
          (((measurableSet_singleton (x 0)).prod MeasurableSet.univ).union
            (MeasurableSet.univ.prod (measurableSet_singleton (x 1)))).nullMeasurableSet]
      refine nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans_eq ?_)
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod,
        Measure.prod_prod, measure_singleton, measure_singleton, zero_mul, mul_zero, add_zero]
    simp_rw [Set.preimage_ofPred_eq, hslice, lintegral_zero]
  have hdiag : (ν.prod ν) {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      p.1 = p.2} = 0 :=
    measure_mono_null (fun _ hp ↦ Or.inl (congrArg (fun x ↦ x.ofLp 0) hp)) hcoord_zero
  have hint_maj : Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (4 * Real.pi)⁻¹ * (|p.1 0 - p.2 0| ^ (-1 / 2 : ℝ) * |p.1 1 - p.2 1| ^ (-1 / 2 : ℝ)))
      (ν.prod ν) := by
    let R : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 1
    have hsub_R : S₀ ∪ S₁ ⊆ e2ToProd ⁻¹' R := by
      rintro x (⟨⟨h0, h1⟩, hy⟩ | ⟨⟨h0, h1⟩, hy⟩) <;>
        (simp only [Set.mem_preimage, e2ToProd_apply, R, Set.mem_prod, Set.mem_Icc];
          exact ⟨⟨by linarith, by linarith⟩, hy⟩)
    have hR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
    have hprod_mp := (measurePreserving_e2ToProd.restrict_preimage hR).prod
      (measurePreserving_e2ToProd.restrict_preimage hR)
    have hρ : (volume : Measure (ℝ × ℝ)).restrict R =
        ((volume : Measure ℝ).restrict (Set.Icc 0 3)).prod
          ((volume : Measure ℝ).restrict (Set.Icc 0 1)) :=
      (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (Set.Icc 0 3) (Set.Icc 0 1)).symm
    have hcomp_int : Integrable
        ((fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
          |q.1.1 - q.2.1| ^ (-1 / 2 : ℝ) * |q.1.2 - q.2.2| ^ (-1 / 2 : ℝ)) ∘
          Prod.map e2ToProd e2ToProd)
        ((volume.restrict (e2ToProd ⁻¹' R)).prod (volume.restrict (e2ToProd ⁻¹' R))) := by
      rw [hprod_mp.integrable_comp_emb (e2ToProd.prodCongr e2ToProd).measurableEmbedding, hρ]
      exact integrable_prod_rpow_box
    exact (hcomp_int.mono_measure (Measure.prod_mono
      (Measure.restrict_mono hsub_R le_rfl) (Measure.restrict_mono hsub_R le_rfl))).const_mul _
  have hv_nn : ∀ k z, 0 ≤ v k z := fun k z ↦ by
    rw [hv_eq]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hv_le : ∀ k z, |v k z| ≤ 1 := fun k z ↦ by
    rw [hv_eq, Set.indicator_apply]; split_ifs <;> norm_num
  have hint : ∀ i j, Integrable
      (Function.uncurry fun x y ↦ coulombKernel 1 x y * v j x * v i y) (ν.prod ν) := by
    intro i j
    have hc_meas : Measurable
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ coulombKernel 1 p.1 p.2) :=
      by simp_rw [coulombKernel_def]; exact
        (measurable_const.mul (continuous_fst.sub continuous_snd).norm.measurable).inv
    have hfn : (Function.uncurry fun x y ↦ coulombKernel 1 x y * v j x * v i y) =
        (fun p ↦ coulombKernel 1 p.1 p.2) *
          (((S j).indicator (fun _ ↦ (1 : ℝ))) ∘ Prod.fst) *
          (((S i).indicator (fun _ ↦ (1 : ℝ))) ∘ Prod.snd) := by
      ext ⟨x, y⟩; simp only [hv_eq, Function.uncurry_apply_pair, Pi.mul_apply, Function.comp_apply]
      rfl
    have haesm : AEStronglyMeasurable
        (Function.uncurry fun x y ↦ coulombKernel 1 x y * v j x * v i y) (ν.prod ν) := by
      rw [hfn]
      exact ((hc_meas.mul (((measurable_const (a := (1 : ℝ))).indicator (hS_meas j)).comp
        measurable_fst)).mul (((measurable_const (a := (1 : ℝ))).indicator (hS_meas i)).comp
          measurable_snd)).aestronglyMeasurable
    have hne_ae : ∀ᵐ p ∂(ν.prod ν), p.1 0 ≠ p.2 0 ∧ p.1 1 ≠ p.2 1 :=
      ae_iff.mpr (by simpa only [not_and_or, not_not] using hcoord_zero)
    refine hint_maj.mono' haesm (hne_ae.mono ?_)
    rintro ⟨x, y⟩ ⟨hx0, hx1⟩
    have h0 : 0 < |x 0 - y 0| := abs_pos.mpr (sub_ne_zero.mpr hx0)
    have h1 : 0 < |x 1 - y 1| := abs_pos.mpr (sub_ne_zero.mpr hx1)
    have hle0 : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    have hle1 : |x 1 - y 1| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
    have hsqrt_le : |x 0 - y 0| ^ (1 / 2 : ℝ) * |x 1 - y 1| ^ (1 / 2 : ℝ) ≤ ‖x - y‖ := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul h0.le]
      exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by nlinarith⟩
    have hinv_le : ‖x - y‖⁻¹ ≤ |x 0 - y 0| ^ (-1 / 2 : ℝ) * |x 1 - y 1| ^ (-1 / 2 : ℝ) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h0.le,
        Real.rpow_neg h1.le, ← mul_inv]
      exact inv_anti₀ (by positivity) hsqrt_le
    have hc_nn : 0 ≤ coulombKernel 1 x y := by rw [coulombKernel_def, mul_one]; positivity
    calc ‖coulombKernel 1 x y * v j x * v i y‖
        = coulombKernel 1 x y * |v j x| * |v i y| := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hc_nn]
      _ ≤ coulombKernel 1 x y * 1 * 1 := by gcongr; exacts [hv_le j x, hv_le i y]
      _ = (4 * Real.pi)⁻¹ * ‖x - y‖⁻¹ := by
          rw [mul_one, mul_one, coulombKernel_def, mul_one, mul_inv]
      _ ≤ (4 * Real.pi)⁻¹ * (|x 0 - y 0| ^ (-1 / 2 : ℝ) * |x 1 - y 1| ^ (-1 / 2 : ℝ)) := by
          gcongr
  have hsymm : (kernelGalerkinStiffness ν (coulombKernel 1) v).IsSymm :=
    isSymm_kernelGalerkinStiffness_coulomb ν 1 hint
  have hsub_u : ∀ k : Fin 2, S k ⊆ S₀ ∪ S₁ := fun k ↦ by
    fin_cases k <;> [exact Set.subset_union_left; exact Set.subset_union_right]
  have hν_S : ∀ k : Fin 2, ν (S k) = 1 := fun k ↦ by
    have hvol : ∀ a : ℝ, (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        {x | x 0 ∈ Set.Icc a (a + 1) ∧ x 1 ∈ Set.Icc (0 : ℝ) 1} = 1 := fun a ↦ by
      rw [show {x : EuclideanSpace ℝ (Fin 2) |
            x 0 ∈ Set.Icc a (a + 1) ∧ x 1 ∈ Set.Icc (0 : ℝ) 1} =
          e2ToProd ⁻¹' (Set.Icc a (a + 1) ×ˢ Set.Icc (0 : ℝ) 1) from by
          ext y; simp [e2ToProd_apply]; tauto,
        measurePreserving_e2ToProd.measure_preimage
          (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
        show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]; norm_num
    rw [Measure.restrict_apply (hS_meas k), Set.inter_eq_left.mpr (hsub_u k)]
    fin_cases k
    · simpa [S, S₀] using hvol 0
    · simpa [S, S₁, show (2 : ℝ) + 1 = 3 by norm_num] using hvol 2
  have hpos_entry : ∀ i j : Fin 2, 0 < kernelGalerkinStiffness ν (coulombKernel 1) v i j := by
    intro i j
    have hTU_meas : (ν.prod ν) (S j ×ˢ S i) = 1 := by
      rw [Measure.prod_prod, hν_S j, hν_S i, one_mul]
    have hmem_box : ∀ x ∈ S₀ ∪ S₁, x 0 ∈ Set.Icc (0 : ℝ) 3 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 := by
      rintro x (hx | hx) <;> exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩
    have hne_ae : ∀ᵐ p ∂(ν.prod ν), p.1 ≠ p.2 :=
      ae_iff.mpr (by simpa only [ne_eq, not_not] using hdiag)
    have hlow_ae : (fun _ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          (16 * Real.pi)⁻¹) ≤ᵐ[(ν.prod ν).restrict (S j ×ˢ S i)]
        (Function.uncurry fun x y ↦ coulombKernel 1 x y * v j x * v i y) := by
      refine ((ae_restrict_of_ae hne_ae).and
        (ae_restrict_mem ((hS_meas j).prod (hS_meas i)))).mono ?_
      rintro ⟨x, y⟩ ⟨hne, hxU, hyT⟩
      have hxB := hmem_box x (hsub_u j hxU)
      have hyB := hmem_box y (hsub_u i hyT)
      have hnorm_le : ‖x - y‖ ≤ 4 := by
        refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hsq0 : (x.ofLp 0 - y.ofLp 0) ^ 2 ≤ 9 := by
          nlinarith [hxB.1.1, hxB.1.2, hyB.1.1, hyB.1.2]
        have hsq1 : (x.ofLp 1 - y.ofLp 1) ^ 2 ≤ 1 := by
          nlinarith [hxB.2.1, hxB.2.2, hyB.2.1, hyB.2.2]
        simpa [Real.norm_eq_abs, sq_abs] using (add_le_add hsq0 hsq1).trans (by norm_num)
      have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      dsimp only [Function.uncurry]
      simp only [hv_eq, Set.indicator_of_mem hxU, Set.indicator_of_mem hyT, Pi.one_apply, mul_one,
        coulombKernel_def]
      exact inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
    have hf_nn : 0 ≤ᵐ[ν.prod ν]
        (Function.uncurry fun x y ↦ coulombKernel 1 x y * v j x * v i y) :=
      Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ mul_nonneg (mul_nonneg
        (by rw [coulombKernel_def, mul_one]; positivity) (hv_nn j x)) (hv_nn i y)
    have : IsFiniteMeasure ((ν.prod ν).restrict (S j ×ˢ S i)) :=
      ⟨by rw [Measure.restrict_apply_univ, hTU_meas]; exact ENNReal.one_lt_top⟩
    have hset_int : (16 * Real.pi)⁻¹ ≤
        ∫ p in S j ×ˢ S i, Function.uncurry (fun x y ↦ coulombKernel 1 x y * v j x * v i y) p
          ∂(ν.prod ν) := by
      calc (16 * Real.pi)⁻¹
          = ((ν.prod ν).real (S j ×ˢ S i)) • (16 * Real.pi)⁻¹ := by
              rw [measureReal_def, hTU_meas, ENNReal.toReal_one, one_smul]
        _ = ∫ _ in S j ×ˢ S i, (16 * Real.pi)⁻¹ ∂(ν.prod ν) := (setIntegral_const _).symm
        _ ≤ ∫ p in S j ×ˢ S i,
              Function.uncurry (fun x y ↦ coulombKernel 1 x y * v j x * v i y) p ∂(ν.prod ν) :=
              integral_mono_ae (integrable_const _) (hint i j).integrableOn hlow_ae
    rw [kernelGalerkinStiffness_apply]
    exact lt_of_lt_of_le (by positivity) (hset_int.trans
      ((setIntegral_le_integral (hint i j) hf_nn).trans_eq (integral_prod _ (hint i j))))
  exact ⟨hnull, hdiag, hint, hsymm, hpos_entry 0 1, hpos_entry 0 0⟩

end CoulombWitness

/-! ### 4. Joint-kernel and full-space non-uniqueness witnesses -/

section JointKernelWitnesses

/-- **Concrete `Fin 3` joint-kernel witness**: for the nonsymmetric rank-`2` matrix
`A = [[2, 1, 0], [4, 3, 2], [2, 4, 6]]` and the rank-`2` first-order finite-difference operator
`L_1 = acaRegFirst 3`, both `A` and `L_1` have nontrivial null spaces, yet
`HasJointTrivialKernel A (acaRegFirst 3)` holds (`ker(A) ∩ ker(L_1) = {0}`). -/
theorem hasJointTrivialKernel_greedyRankTwo_acaRegFirst_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![4, 3, 2], ![2, 4, 6]]
    A.rank = 2 ∧
      (acaRegFirst 3).rank = 2 ∧
      (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ A *ᵥ v = 0) ∧
      (∃ w : Fin 3 → ℝ, w ≠ 0 ∧ acaRegFirst 3 *ᵥ w = 0) ∧
      HasJointTrivialKernel A (acaRegFirst 3) := by
  intro A
  have hkerA : ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ benchA *ᵥ v = 0 :=
    ⟨![1, -2, 1], fun h ↦ by simpa using congr_fun h 0, by
      ext i; fin_cases i <;> norm_num [benchA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
  have hkerL : ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ acaRegFirst 3 *ᵥ w = 0 :=
    ⟨![1, 1, 1], fun h ↦ by simpa using congr_fun h 0, acaRegFirst_ones_eq_zero⟩
  have hjoint : HasJointTrivialKernel benchA (acaRegFirst 3) := by
    rw [hasJointTrivialKernel_iff]; intro x hxA hxL
    have hc := acaRegFirst_mulVec_eq_zero_iff.mp hxL
    have hr0 := congr_fun hxA 0
    simp only [benchA, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hc 1 0, hc 2 0,
      Pi.zero_apply] at hr0
    have hx0 : x 0 = 0 := by linarith
    ext j; fin_cases j <;> simp [hx0, hc 1 0, hc 2 0]
  exact ⟨aca_greedy_rankTwo_fin_three.2.2.2.2.2.1, rank_acaRegFirst 3, hkerA, hkerL, hjoint⟩

/-- **Full-space ACA Tikhonov non-uniqueness sharpness witness**: on
`A = [[1, -1, 0], [1, 0, 1], [0, 1, 1]]` with `L_1 = acaRegFirst 3`, the full system satisfies
`HasJointTrivialKernel A L_1`, yet after one ACA step with pivot `(0, 0)`, the constant vector
`![1, 1, 1] ≠ 0` lies in both `ker(acaApprox A pivots 1)` and `ker(L_1)`, so the full-space
Tikhonov problem with `acaApprox A pivots 1` fails to admit a unique global minimizer for every
`g` and every `μ > 0`. -/
theorem fullSpace_acaTikhonov_nonunique_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, -1, 0], ![1, 0, 1], ![0, 1, 1]]
    let pivots : ℕ → Fin 3 × Fin 3 := fun _ ↦ (0, 0)
    HasJointTrivialKernel A (acaRegFirst 3) ∧
    ¬ HasJointTrivialKernel (acaApprox A pivots 1) (acaRegFirst 3) ∧
    (∀ (g : EuclideanSpace ℝ (Fin 3)) (μ : ℝ), 0 < μ →
      ¬ (∃! x,
        IsMinOn (acaTikhonovObj (acaApprox A pivots 1) (acaRegFirst 3) g μ) Set.univ x)) := by
  intro A pivots
  have hkerA : HasJointTrivialKernel A (acaRegFirst 3) := by
    rw [hasJointTrivialKernel_iff]; intro x hxA hxL
    have hc := acaRegFirst_mulVec_eq_zero_iff.mp hxL
    have hr1 := congr_fun hxA 1
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hc 1 0, hc 2 0,
      Pi.zero_apply] at hr1
    have hx0 : x 0 = 0 := by linarith
    ext j; fin_cases j <;> simp [hx0, hc 1 0, hc 2 0]
  have hr0 : acaRowVec A pivots 0 = ![1, -1, 0] := by
    ext j; rw [acaRowVec_eq]; fin_cases j <;> simp [A, pivots]
  have hp0 : acaPivotVal A pivots 0 = 1 := by
    rw [acaPivotVal_def]; change acaRowVec A pivots 0 0 = 1; rw [hr0]; simp
  have hc0 : acaColVec A pivots 0 = ![1, 1, 0] := by
    ext i; rw [acaColVec_eq, hp0, Fin.sum_univ_zero, sub_zero]; fin_cases i <;> simp [A, pivots]
  have hnotker : ¬ HasJointTrivialKernel (acaApprox A pivots 1) (acaRegFirst 3) := by
    rw [hasJointTrivialKernel_iff]; intro hker
    have hM1v : acaApprox A pivots 1 *ᵥ ![1, 1, 1] = 0 := by
      ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, acaApprox_apply,
        Fin.sum_univ_one, Fin.val_zero, hc0, hr0, Pi.zero_apply]
      fin_cases i <;> norm_num
    have h0 := congr_fun (hker ![1, 1, 1] hM1v acaRegFirst_ones_eq_zero) 0; norm_num at h0
  exact ⟨hkerA, hnotker, fun g μ hμ hex ↦ hnotker
    ((existsUnique_isMinOn_acaTikhonovObj_iff (acaApprox A pivots 1) (acaRegFirst 3) g hμ).mp hex)⟩

end JointKernelWitnesses

/-! ### 5. Discrepancy convergence, skinny QR, and singular `R_L` separation witnesses -/

section PipelineWitnesses

/-- **Morozov discrepancy solvability and zero-noise convergence witness**: on
`A = [[2, 1, 0], [4, 3, 2], [2, 4, 6]]` with first-order finite-difference regularization
`L_1 = acaRegFirst 3`, exact `L_1`-minimal-norm solution `xHat = ![0, 1, 2]`, right-hand side
`gHat = A xHat = ![1, 7, 16]`, discrepancy multiplier `η = 2`, and noisy observations
`g_δ k = gHat + ![δ k, 0, 0]` with `δ k = 1 / (k + 10)`, there exists a unique positive
regularization parameter `μ k > 0` for each `k` solving the discrepancy equation
`‖A (acaTikhonovSol A L_1 (g_δ k) (μ k)) - g_δ k‖ = 2 * δ k`, and the resulting Tikhonov
solutions converge to `xHat` as `k → ∞`. -/
theorem discrepancy_convergence_L1_fin_three_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![4, 3, 2], ![2, 4, 6]]
    let L := acaRegFirst 3
    let xHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 2]
    let gHat : EuclideanSpace ℝ (Fin 3) := A.toEuclideanLin xHat
    let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 10)
    let g_δ : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ gHat + WithLp.toLp 2 ![δ k, 0, 0]
    xHat ≠ 0 ∧ gHat ≠ 0 ∧ L.toEuclideanLin xHat ≠ 0 ∧
    IsLMinimalNormSol A L gHat xHat ∧
    ∃ μ : ℕ → ℝ,
      (∀ k, 0 < μ k ∧
        ‖A.toEuclideanLin (acaTikhonovSol A L (g_δ k) (μ k)) - g_δ k‖ = 2 * δ k) ∧
      Filter.Tendsto (fun k ↦ acaTikhonovSol A L (g_δ k) (μ k)) Filter.atTop (nhds xHat) := by
  intro A L xHat gHat δ g_δ
  have hgHat_val : gHat = WithLp.toLp 2 ![1, 7, 16] := benchA_xHat_eq
  have hx_ne : xHat ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 1) h; simp [xHat] at h1
  have hg_ne : gHat ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 0) (hgHat_val ▸ h); simp at h0
  have hLx_ne : L.toEuclideanLin xHat ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h
    change (acaRegFirst 3 *ᵥ xHat.ofLp) 0 = 0 at h0; rw [acaRegFirst_mulVec_apply] at h0
    simp [xHat] at h0
  have hmin : IsLMinimalNormSol A L gHat xHat := by
    rw [isLMinimalNormSol_iff]; refine ⟨rfl, fun x hx ↦ ?_⟩
    have hr0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 0) (hx.trans hgHat_val)
    have hr1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 1) (hx.trans hgHat_val)
    simp only [A, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hr0 hr1
    have hx1 : x.ofLp 1 = 1 - 2 * x.ofLp 0 := by linarith
    have hx2 : x.ofLp 2 = 2 + x.ofLp 0 := by linarith
    have hLsq : ∀ u : EuclideanSpace ℝ (Fin 3), ‖L.toEuclideanLin u‖ ^ 2 =
        (1 / 2 * (u.ofLp 0 - u.ofLp 1)) ^ 2 + (1 / 2 * (u.ofLp 1 - u.ofLp 2)) ^ 2 := fun u ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      change (acaRegFirst 3 *ᵥ u.ofLp) 0 ^ 2 + (acaRegFirst 3 *ᵥ u.ofLp) 1 ^ 2 = _
      rw [acaRegFirst_mulVec_apply, acaRegFirst_mulVec_apply]; rfl
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hLsq xHat, hLsq x, hx1, hx2]
    simp only [xHat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [sq_nonneg (x.ofLp 0)]
  have hker := hasJointTrivialKernel_greedyRankTwo_acaRegFirst_fin_three.2.2.2.2
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  have hnoise : ∀ k, ‖g_δ k - gHat‖ ≤ δ k := fun k ↦ by
    rw [show g_δ k - gHat = WithLp.toLp 2 ![δ k, 0, 0] from by dsimp [g_δ]; abel]
    refine (sq_le_sq₀ (norm_nonneg _) (hδ_pos k).le).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  have hhigh : ∀ k (z : EuclideanSpace ℝ (Fin 3)), L.toEuclideanLin z = 0 →
      2 * δ k < ‖A.toEuclideanLin z - g_δ k‖ := fun k z hz ↦ by
    have h4 : 4 ≤ ‖A.toEuclideanLin z - gHat‖ :=
      hgHat_val ▸ four_le_norm_benchA_sub_gHat (congrArg WithLp.ofLp hz)
    have htri := norm_add_le (A.toEuclideanLin z - g_δ k) (g_δ k - gHat)
    rw [show (A.toEuclideanLin z - g_δ k) + (g_δ k - gHat) = A.toEuclideanLin z - gHat by abel]
      at htri
    have hδ_le : δ k ≤ 1 / 10 := by
      dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [hnoise k]
  have hex : ∀ k, ∃! μ : ℝ,
      0 < μ ∧ ‖A.toEuclideanLin (acaTikhonovSol A L (g_δ k) μ) - g_δ k‖ = 2 * δ k := fun k ↦
    existsUnique_discrepancy_of_noisy_consistent hker rfl (hnoise k) (hδ_pos k) (by norm_num)
      (hhigh k)
  let μ : ℕ → ℝ := fun k ↦ Classical.choose (hex k).exists
  have hμ_spec : ∀ k, 0 < μ k ∧
      ‖A.toEuclideanLin (acaTikhonovSol A L (g_δ k) (μ k)) - g_δ k‖ = 2 * δ k :=
    fun k ↦ Classical.choose_spec (hex k).exists
  have hδ_zero : Filter.Tendsto δ Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  refine ⟨hx_ne, hg_ne, hLx_ne, hmin, μ, hμ_spec,
    tendsto_acaTikhonovSol_of_discrepancy hker hmin (by norm_num)
      (Filter.Eventually.of_forall hδ_pos) hδ_zero (Filter.Eventually.of_forall hnoise)
      (Filter.Eventually.of_forall fun k ↦ (hμ_spec k).1)
      (Filter.Eventually.of_forall fun k ↦ (hμ_spec k).2)⟩

/-- **End-to-end `Fin 3 × Fin 3` witness**: on the nonsymmetric rank-`2` matrix
`A = [[2, 1, 0], [4, 3, 2], [2, 4, 6]]` with greedy pivots `(0, 0)` and `(1, 2)`, the `2`-step ACA
skeleton approximation admits skinny QR factors `Q_c, R_c, Q_r, R_r` with nonsingular `R_c, R_r`,
full-rank identity regularization QR factor `R_L`, a unique subspace Tikhonov minimizer given by
`acaReducedSubspaceSol`, and a `2`-dimensional column-space projector `acaColProj Q_c` onto
`LinearMap.range (acaApprox A pivots 2).toEuclideanLin`. -/
theorem aca_skinny_qr_tikhonov_fin_three_witness (g : EuclideanSpace ℝ (Fin 3))
    {μ : ℝ} (hμ : 0 < μ) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![4, 3, 2], ![2, 4, 6]]
    let pivots : ℕ → Fin 3 × Fin 3 := fun t ↦ if t = 0 then (0, 0) else (1, 2)
    let M₂ := acaApprox A pivots 2
    ∃ (Q_c Q_r Q_L : Matrix (Fin 3) (Fin 2) ℝ) (R_c R_r R_L : Matrix (Fin 2) (Fin 2) ℝ),
      Q_c.IsUnitaryCols ∧ Q_r.IsUnitaryCols ∧ Q_L.IsUnitaryCols ∧
      IsUnit R_c ∧ IsUnit R_r ∧ IsUnit R_L ∧
      M₂ = Q_c * R_c * R_rᵀ * Q_rᵀ ∧
      (1 : Matrix (Fin 3) (Fin 3) ℝ) * Q_r = Q_L * R_L ∧
      (∃! x : EuclideanSpace ℝ (Fin 3),
        x ∈ Set.range Q_r.toEuclideanLin ∧
          IsMinOn (acaTikhonovObj M₂ (1 : Matrix (Fin 3) (Fin 3) ℝ) g μ)
            (Set.range Q_r.toEuclideanLin) x) ∧
      LinearMap.range (acaColProj Q_c).toEuclideanLin = LinearMap.range M₂.toEuclideanLin ∧
      Module.finrank ℝ (LinearMap.range (acaColProj Q_c).toEuclideanLin) = 2 := by
  intro A pivots M₂
  obtain ⟨_, _, _, _, hpiv, hA_rank, hM₂_eq, _⟩ := aca_greedy_rankTwo_fin_three
  obtain ⟨Q_c, R_c, Q_r, R_r, hQc, hQr, _, _, _, _, _, _, hMk, hUnits⟩ :=
    exists_acaApprox_skinny_qr (by decide : 2 ≤ 3) (by decide : 2 ≤ 3) A pivots
  obtain ⟨hRc, hRr⟩ := hUnits hpiv
  have hLQ : (1 : Matrix (Fin 3) (Fin 3) ℝ) * Q_r = Q_r * (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.one_mul, Matrix.mul_one]
  have hrange := range_acaColProj_toEuclideanLin_eq hMk hQc hQr hRc hRr
  have hfinrank : Module.finrank ℝ (LinearMap.range (acaColProj Q_c).toEuclideanLin) = 2 := by
    rw [hrange, ← rank_eq_finrank_range_toEuclideanLin, hM₂_eq]; exact hA_rank
  exact ⟨Q_c, Q_r, Q_r, R_c, R_r, 1, hQc, hQr, hQr, hRc, hRr, isUnit_one, hMk, hLQ,
    existsUnique_mem_range_isMinOn_acaTikhonovObj hMk hLQ hQc hQr hQr isUnit_one g hμ,
    hrange, hfinrank⟩

/-- **End-to-end general-form `L_1` ACA–QR–discrepancy pipeline witness on `Fin 3 × Fin 3`**:
on the nonsymmetric rank-`2` matrix `A = [[2, 1, 0], [4, 3, 2], [2, 4, 6]]` with greedy pivots
`(0, 0)` and `(1, 2)` and first-order finite-difference regularization `acaRegFirst 3` (`L_1`),
the `1`-step low-rank ACA approximation `M₁ = acaApprox A pivots 1` (`M₁ ≠ A`, `acaRem ≠ 0`)
admits skinny QR factorizations `M₁ = Q_c * R_c * R_rᵀ * Q_rᵀ` and `L_1 * Q_r = Q_L * R_L` with
all three upper-triangular factors `R_c, R_r, R_L` nonsingular, a unique subspace general-form
Tikhonov minimizer for every `μ > 0`, exact column-projector range
`\mathcal{R}(Q_c Q_cᵀ) = \mathcal{R}(M₁)`, and a unique modified-discrepancy parameter `μ > 0`
solving `‖M₁ (acaReducedSubspaceSol Q_r R_c R_r R_L Q_c g μ) - (acaColProj Q_c) g‖ = 1` for
`g = ![2, 4, 2]`. -/
theorem aca_general_form_L1_pipeline_fin_three_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![4, 3, 2], ![2, 4, 6]]
    let pivots : ℕ → Fin 3 × Fin 3 := fun t ↦ if t = 0 then (0, 0) else (1, 2)
    let M₁ : Matrix (Fin 3) (Fin 3) ℝ := acaApprox A pivots 1
    let g : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 4, 2]
    ∃ (Q_c Q_r : Matrix (Fin 3) (Fin 1) ℝ) (Q_L : Matrix (Fin 2) (Fin 1) ℝ)
      (R_c R_r R_L : Matrix (Fin 1) (Fin 1) ℝ),
      (¬ A.IsSymm ∧ A.rank = 2 ∧ (acaRegFirst 3).rank = 2 ∧
        HasJointTrivialKernel A (acaRegFirst 3)) ∧
      (M₁ ≠ A ∧ acaRem A pivots 1 ≠ 0) ∧
      (Q_c.IsUnitaryCols ∧ Q_r.IsUnitaryCols ∧ Q_L.IsUnitaryCols ∧
        R_c.IsUpperTriangular ∧ R_r.IsUpperTriangular ∧ R_L.IsUpperTriangular) ∧
      (IsUnit R_c ∧ IsUnit R_r ∧ IsUnit R_L) ∧
      (M₁ = Q_c * R_c * R_rᵀ * Q_rᵀ ∧ acaRegFirst 3 * Q_r = Q_L * R_L) ∧
      HasJointTrivialKernel (M₁ * Q_r) (acaRegFirst 3 * Q_r) ∧
      (∀ μ > 0, ∃! x : EuclideanSpace ℝ (Fin 3),
        x ∈ Set.range Q_r.toEuclideanLin ∧
          IsMinOn (acaTikhonovObj M₁ (acaRegFirst 3) g μ) (Set.range Q_r.toEuclideanLin) x) ∧
      LinearMap.range (acaColProj Q_c).toEuclideanLin = LinearMap.range M₁.toEuclideanLin ∧
      (∃! μ : ℝ, 0 < μ ∧
        ‖M₁.toEuclideanLin (acaReducedSubspaceSol Q_r R_c R_r R_L Q_c g μ) -
          (acaColProj Q_c).toEuclideanLin g‖ = 1) := by
  intro A pivots M₁ g
  obtain ⟨hnsym, _, _, _, hpiv2, hrankA, _, _⟩ := aca_greedy_rankTwo_fin_three
  obtain ⟨_, hrankL, _, _, hjointAL⟩ := hasJointTrivialKernel_greedyRankTwo_acaRegFirst_fin_three
  obtain ⟨Q_c, R_c, Q_r, R_r, hQc, hQr, hRc_tri, hRr_tri, _, _, hWc, hWr, hMk, hUnits⟩ :=
    exists_acaApprox_skinny_qr (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) A pivots
  obtain ⟨hRc, hRr⟩ := hUnits fun t ht ↦ hpiv2 t (by omega)
  obtain ⟨Q_L, R_L, hQL, hRL_tri, _, hLQ, _⟩ :=
    exists_thin_qr_factorization (by decide : 1 ≤ 2) (acaRegFirst 3 * Q_r)
  have hRL : IsUnit R_L := by
    rw [isUnit_iff_isUnit_det, det_fin_one, isUnit_iff_ne_zero]; intro hRL0
    have hRL_mat : R_L = 0 := by ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0, hRL0]
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0) (show
      acaRegFirst 3 * acaRowMatrix A pivots 1 = 0 by
      rw [hWr, ← Matrix.mul_assoc, hLQ, hRL_mat, Matrix.mul_zero, Matrix.zero_mul])
    have hcol : (fun j : Fin 3 ↦ acaRowMatrix benchA benchPivots 1 j 0) = ![2, 1, 0] := by
      ext j; rw [acaRowMatrix_apply]; exact congrFun acaRowVec_greedy_zero j
    have hval : (acaRegFirst 3 * acaRowMatrix benchA benchPivots 1) 0 0 =
        (acaRegFirst 3 *ᵥ ![2, 1, 0]) 0 := by
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, ← hcol]
    rw [show (acaRegFirst 3 * acaRowMatrix A pivots 1) 0 0 =
        (acaRegFirst 3 * acaRowMatrix benchA benchPivots 1) 0 0 from rfl, hval,
      acaRegFirst_mulVec_apply] at h00
    norm_num at h00
  have hhigh : (1 : ℝ) * 1 < ‖Q_cᵀ.toEuclideanLin g‖ := by
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    have hg_eq : g = Q_c.toEuclideanLin (R_c.toEuclideanLin u) := by
      rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← hWc]
      apply WithLp.ofLp_injective 2; ext i
      rw [toLpLin_apply, WithLp.ofLp_toLp]
      change g.ofLp i = (acaColMatrix A pivots 1 *ᵥ u.ofLp) i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, acaColMatrix_apply]
      change g.ofLp i = acaColVec benchA benchPivots 0 i * u.ofLp 0
      rw [acaColVec_greedy_zero]; fin_cases i <;> (simp only [g, u]; norm_num)
    have hQcg : Q_cᵀ.toEuclideanLin g = R_c.toEuclideanLin u := by
      rw [hg_eq, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        transpose_mul_self_of_isUnitaryCols hQc, toLpLin_one, LinearMap.id_apply]
    rw [hQcg, ← norm_toEuclideanLin_of_isUnitaryCols hQc (R_c.toEuclideanLin u), ← hg_eq, mul_one]
    refine (sq_lt_sq₀ zero_le_one (norm_nonneg g)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [g]; norm_num
  have hdiscr := existsUnique_modifiedDiscrepancy_acaReducedSubspaceSol
    (η := 1) (δ := 1) hMk hQc hQr hRc hRr hRL (by norm_num) hhigh
  rw [mul_one] at hdiscr
  exact ⟨Q_c, Q_r, Q_L, R_c, R_r, R_L, ⟨hnsym, hrankA, hrankL, hjointAL⟩,
    aca_greedy_rankTwo_fin_three_one_step_ne,
    ⟨hQc, hQr, hQL, hRc_tri, hRr_tri, hRL_tri⟩, ⟨hRc, hRr, hRL⟩, ⟨hMk, hLQ⟩,
    hasJointTrivialKernel_subspace_of_isUnit_rl hMk hLQ hQc hQr hQL hRL,
    fun μ hμ ↦ existsUnique_mem_range_isMinOn_acaTikhonovObj hMk hLQ hQc hQr hQL hRL g hμ,
    range_acaColProj_toEuclideanLin_eq hMk hQc hQr hRc hRr, hdiscr⟩

/-- **Separation witness at `k = 2` (`HasJointTrivialKernel` with singular `R_L`)**: on the same
`(A, pivots, acaRegFirst 3)` benchmark at step `k = 2`, skinny QR factorizations
`M₂ = Q_c * R_c * R_rᵀ * Q_rᵀ` and `acaRegFirst 3 * Q_r = Q_L * R_L` with nonsingular `R_c, R_r`
exist, and for *every* such factorization both
`HasJointTrivialKernel (M₂ * Q_r) (acaRegFirst 3 * Q_r)` and
`HasJointTrivialKernel (R_c * R_rᵀ) R_L` hold, `¬ IsUnit R_L` because the constant null-vector
`![1, 1, 1]` of `acaRegFirst 3` lies in `range Q_r`, and the subspace modified discrepancy equation
remains uniquely solvable for `g = ![1, 7, 16]` and target level `1`. -/
theorem aca_singular_rl_fin_three_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![4, 3, 2], ![2, 4, 6]]
    let pivots : ℕ → Fin 3 × Fin 3 := fun t ↦ if t = 0 then (0, 0) else (1, 2)
    let M₂ : Matrix (Fin 3) (Fin 3) ℝ := acaApprox A pivots 2
    (∃ (Q_c Q_r : Matrix (Fin 3) (Fin 2) ℝ) (Q_L : Matrix (Fin 2) (Fin 2) ℝ)
      (R_c R_r R_L : Matrix (Fin 2) (Fin 2) ℝ),
      Q_c.IsUnitaryCols ∧ Q_r.IsUnitaryCols ∧ Q_L.IsUnitaryCols ∧
      R_c.IsUpperTriangular ∧ R_r.IsUpperTriangular ∧ R_L.IsUpperTriangular ∧
      IsUnit R_c ∧ IsUnit R_r ∧
      M₂ = Q_c * R_c * R_rᵀ * Q_rᵀ ∧ acaRegFirst 3 * Q_r = Q_L * R_L) ∧
    (∀ (Q_c Q_r : Matrix (Fin 3) (Fin 2) ℝ) (Q_L : Matrix (Fin 2) (Fin 2) ℝ)
      (R_c R_r R_L : Matrix (Fin 2) (Fin 2) ℝ),
      Q_c.IsUnitaryCols → Q_r.IsUnitaryCols → Q_L.IsUnitaryCols →
      IsUnit R_c → IsUnit R_r →
      M₂ = Q_c * R_c * R_rᵀ * Q_rᵀ →
      acaRegFirst 3 * Q_r = Q_L * R_L →
      HasJointTrivialKernel (M₂ * Q_r) (acaRegFirst 3 * Q_r) ∧
        HasJointTrivialKernel (R_c * R_rᵀ) R_L ∧
        ¬ IsUnit R_L ∧
        (∃! μ : ℝ, 0 < μ ∧
          ‖M₂.toEuclideanLin (Q_r.toEuclideanLin
              (acaTikhonovSol (M₂ * Q_r) (acaRegFirst 3 * Q_r) (WithLp.toLp 2 ![1, 7, 16]) μ)) -
            (acaColProj Q_c).toEuclideanLin (WithLp.toLp 2 ![1, 7, 16])‖ = 1)) := by
  intro A pivots M₂
  obtain ⟨_, _, _, _, hpiv2, _, hM₂_eq_A, _⟩ := aca_greedy_rankTwo_fin_three
  refine ⟨?_, ?_⟩
  · obtain ⟨Q_c, R_c, Q_r, R_r, hQc, hQr, hRc_tri, hRr_tri, _, _, _, _, hMk, hUnits⟩ :=
      exists_acaApprox_skinny_qr (by decide : 2 ≤ 3) (by decide : 2 ≤ 3) A pivots
    obtain ⟨hRc, hRr⟩ := hUnits hpiv2
    obtain ⟨Q_L, R_L, hQL, hRL_tri, _, hLQ, _⟩ :=
      exists_thin_qr_factorization (by decide : 2 ≤ 2) (acaRegFirst 3 * Q_r)
    exact ⟨Q_c, Q_r, Q_L, R_c, R_r, R_L, hQc, hQr, hQL, hRc_tri, hRr_tri, hRL_tri,
      hRc, hRr, hMk, hLQ⟩
  · intro Q_c Q_r Q_L R_c R_r R_L hQc hQr hQL hRc hRr hMk hLQ
    have hker_sub :=
      (hasJointTrivialKernel_subspace_of_isUnit_qr (acaRegFirst 3) hMk hQc hQr hRc hRr).2.2
    have hker_comp :=
      (hasJointTrivialKernel_subspace_iff_compressed hMk hLQ hQc hQr hQL).mp hker_sub
    have hnotUnit : ¬ IsUnit R_L := fun hRL ↦ by
      let y : Fin 2 → ℝ := (R_r * R_cᵀ * Q_cᵀ) *ᵥ ![-1 / 2, 1 / 2, 0]
      have hM₂T : M₂ᵀ = Q_r * (R_r * R_cᵀ * Q_cᵀ) := by
        rw [hMk]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      have hQry : Q_r *ᵥ y = ![1, 1, 1] := by
        rw [show Q_r *ᵥ y = Aᵀ *ᵥ ![-1 / 2, 1 / 2, 0] from by
          dsimp [y]; rw [mulVec_mulVec, ← hM₂T, show M₂ = A from hM₂_eq_A]]
        ext j; fin_cases j <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hy_ne : y ≠ 0 := fun hy0 ↦ by
        have h0 : (Q_r *ᵥ y) 0 = 0 := by rw [hy0, mulVec_zero, Pi.zero_apply]
        rw [hQry] at h0; norm_num at h0
      have hLQy : (acaRegFirst 3 * Q_r) *ᵥ y = 0 := by
        rw [← mulVec_mulVec, hQry]; exact acaRegFirst_ones_eq_zero
      rw [hLQ, ← mulVec_mulVec] at hLQy
      have hRLy := hQL.mulVec_injective (hLQy.trans (mulVec_zero Q_L).symm)
      have hdet := (isUnit_iff_isUnit_det _).mp hRL
      exact hy_ne (by calc y = (R_L⁻¹ * R_L) *ᵥ y := by rw [nonsing_inv_mul _ hdet, one_mulVec]
        _ = R_L⁻¹ *ᵥ (R_L *ᵥ y) := (mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hRLy, mulVec_zero])
    let g : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 7, 16]
    have hhigh_sub : ∀ z : EuclideanSpace ℝ (Fin 2), R_L.toEuclideanLin z = 0 →
        1 * 1 < ‖(R_c * R_rᵀ).toEuclideanLin z - Q_cᵀ.toEuclideanLin g‖ := fun z hz ↦ by
      have hLz : acaRegFirst 3 *ᵥ (Q_r.toEuclideanLin z).ofLp = 0 := by
        have hz' : R_L *ᵥ z.ofLp = 0 := congrArg WithLp.ofLp hz
        change acaRegFirst 3 *ᵥ (Q_r *ᵥ z.ofLp) = 0
        rw [Matrix.mulVec_mulVec, hLQ, ← Matrix.mulVec_mulVec, hz', Matrix.mulVec_zero]
      have hg_range : g ∈ LinearMap.range M₂.toEuclideanLin :=
        ⟨WithLp.toLp 2 ![0, 1, 2], by rw [show M₂ = benchA from hM₂_eq_A]; exact benchA_xHat_eq⟩
      have hQg := acaColProj_toEuclideanLin_eq_self_of_mem_range hMk hQc hQr hRc hRr hg_range
      rw [← norm_subspace_sub_acaColProj_eq hMk hQc hQr g z, hQg, show M₂ = benchA from hM₂_eq_A]
      linarith [four_le_norm_benchA_sub_gHat hLz]
    have hdiscr_sub := existsUnique_modifiedDiscrepancy_acaSubspaceSol
      hMk hLQ hQc hQr hQL hRc hRr (η := 1) (δ := 1) (by norm_num) hhigh_sub
    rw [mul_one] at hdiscr_sub
    exact ⟨hker_sub, hker_comp, hnotUnit, hdiscr_sub⟩

end PipelineWitnesses

/-! ### 6. ACA stopping criterion pipeline witness -/

section StoppingCriterionWitness

/-- **ACA stopping criterion pipeline witness**: on the rank-`2` matrix
`A = [[2, 1, 0], [4, 3, 2], [2, 4, 6]]` with greedy pivots `(0, 0)` and `(1, 2)`, right-hand side
`g = ![2, 4, 2]`, standard-form regularization `acaRegZero 3`, `δ = 3`, `η₂ = 1`, and
`η₁ = S_1(univ) * ‖xSol 1 30‖ / 3`, we have `0 < η₁`, the stopping criterion fails at `k = 0` and
succeeds at `k = 1` with `μ = 30`, so the minimal stopping step is `k* = 1`, and the true
discrepancy satisfies `‖A (xSol 1 30) - g‖ ≤ (η₁ + 1) * 3`. -/
theorem aca_stopping_criterion_pipeline_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![4, 3, 2], ![2, 4, 6]]
    let pivots : ℕ → Fin 3 × Fin 3 := fun t ↦ if t = 0 then (0, 0) else (1, 2)
    let g : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 4, 2]
    let xSol : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun k μ ↦ acaTikhonovSol (acaApprox A pivots k) (acaRegZero 3) g μ
    let η₁ : ℝ := acaRemSampledErrorEst A pivots 1 Finset.univ * ‖xSol 1 30‖ / 3
    0 < η₁ ∧
    ∃ h : ∃ k, IsAcaStoppingAt A pivots Finset.univ xSol g η₁ 1 3 k,
      acaMinStoppingStep A pivots Finset.univ xSol g η₁ 1 3 h = 1 ∧
      ‖A.toEuclideanLin (xSol 1 30) - g‖ ≤ (η₁ + 1) * 3 := by
  intro A pivots g xSol η₁
  let x₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2 / 5, 1 / 5, 0]
  have hM1_apply : ∀ i j : Fin 3,
      acaApprox A pivots 1 i j = (![1, 2, 1] : Fin 3 → ℝ) i * (![2, 1, 0] : Fin 3 → ℝ) j := by
    intro i j; rw [acaApprox_apply, Fin.sum_univ_one]
    change acaColVec benchA benchPivots 0 i * acaRowVec benchA benchPivots 0 j = _
    rw [acaColVec_greedy_zero, acaRowVec_greedy_zero]
  have hx1_eq : xSol 1 30 = x₁ := by
    symm; have hker := hasJointTrivialKernel_acaRegZero (acaApprox A pivots 1)
    rw [← isMinOn_acaTikhonovObj_iff_eq_sol hker (by norm_num : (0 : ℝ) < 30) g x₁,
      isMinOn_acaTikhonovObj_iff_normal_eq _ _ g (by norm_num : (0 : ℝ) ≤ 30) x₁]
    apply WithLp.ofLp_injective 2; ext i
    simp only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, acaTikhonovNormal_def,
      acaRegZero_def, transpose_one, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, hM1_apply, x₁, g]
    fin_cases i <;> norm_num
  have hx1_norm_pos : 0 < ‖xSol 1 30‖ := by
    rw [hx1_eq, norm_pos_iff]; intro h0
    have h00 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 0) h0
    simp only [x₁, WithLp.ofLp_zero, Pi.zero_apply] at h00; norm_num at h00
  have hS1_pos : 0 < acaRemSampledErrorEst A pivots 1 Finset.univ := by
    rw [acaRemSampledErrorEst_univ_eq_frobeniusNorm]
    exact (@norm_pos_iff (Matrix (Fin 3) (Fin 3) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toNormedAddGroup _).mpr
        aca_greedy_rankTwo_fin_three_one_step_ne.2
  have hη1_pos : 0 < η₁ := div_pos (mul_pos hS1_pos hx1_norm_pos) (by norm_num)
  have hS_eq : acaRemSampledErrorEst A pivots 1 Finset.univ * ‖xSol 1 30‖ = η₁ * 3 := by
    dsimp [η₁]; exact (div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)).symm
  have hM_le : ‖(acaApprox A pivots 1).toEuclideanLin (xSol 1 30) - g‖ ≤ 1 * 3 := by
    rw [hx1_eq, one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, toEuclideanLin, toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, hM1_apply, x₁, g, Real.norm_eq_abs, sq_abs]; norm_num
  have hstop1 : IsAcaStoppingAt A pivots Finset.univ xSol g η₁ 1 3 1 := by
    rw [isAcaStoppingAt_iff]; exact ⟨30, by norm_num, hS_eq, hM_le⟩
  have hnot0 : ¬ IsAcaStoppingAt A pivots Finset.univ xSol g η₁ 1 3 0 := by
    rw [isAcaStoppingAt_iff]; rintro ⟨μ, _, hS0, _⟩
    have hx0 : xSol 0 μ = 0 := by
      dsimp [xSol]; rw [acaApprox_zero, acaTikhonovSol_def, transpose_zero, Matrix.mul_zero,
        map_zero, LinearMap.zero_apply]
    rw [hx0, norm_zero, mul_zero] at hS0; linarith
  have hex : ∃ k, IsAcaStoppingAt A pivots Finset.univ xSol g η₁ 1 3 k := ⟨1, hstop1⟩
  have hk_eq : acaMinStoppingStep A pivots Finset.univ xSol g η₁ 1 3 hex = 1 := by
    have hle := acaMinStoppingStep_le A pivots Finset.univ xSol g η₁ 1 3 hex hstop1
    have hne0 : acaMinStoppingStep A pivots Finset.univ xSol g η₁ 1 3 hex ≠ 0 := fun h0 ↦
      hnot0 (h0 ▸ isAcaStoppingAt_acaMinStoppingStep A pivots Finset.univ xSol g η₁ 1 3 hex)
    omega
  exact ⟨hη1_pos, hex, hk_eq, norm_acaStopping_residual_univ_le hS_eq hM_le⟩

end StoppingCriterionWitness

end Papers.arxiv_2204_05740
