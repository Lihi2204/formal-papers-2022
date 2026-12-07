module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Nazari, Gonzalo Seco-Granados,
   Pontus Johannisson, Henk Wymeersch, "MmWave 6D Radio Localization with a Snapshot Observation
   from a Single BS", arXiv:2204.05189 (v2), https://arxiv.org/abs/2204.05189. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05189.GeometryModel
public import Papers.arxiv_2204_05189.LikelihoodAndManifold
public import Papers.arxiv_2204_05189.HalfLineDistance
public import Papers.arxiv_2204_05189.JacobianDerivatives
public import Papers.arxiv_2204_05189.RotationEstimate
public import Papers.arxiv_2204_05189.FisherInformation
public import Papers.arxiv_2204_05189.PositionAndClockEstimate

/-!
# Intended-Domain Witnesses and Compiled-Source Discrepancy Counterexamples

Provides concrete non-degenerate intended-domain witnesses built directly from the indoor Table I
simulation configuration of `main.tex`
(, lines 949–999) and compiling counterexamples on genuine
canonical carriers for all five discrepancies documented in `Papers/arxiv_2204_05189/README.md`
(`## Formalization Notes`, `arXiv:2204.05189v2`), proved in Lean with standard Lean axioms.

## Main declarations

* `witnessPBS`, `witnessRBS`, `witnessPUE`, `witnessRUE₁`, `witnessRUE₂`, `witnessPIP`,
  `witnessC`, `witnessB`, `locVecOf`, `witnessLocVec`: Table I indoor configuration (`M = 2`).
* `table1_nondegenerate_and_endToEnd_recovery`: proves non-degeneracy (`witnessPUE ≠ witnessPBS`,
  non-identity `SO(3)` rotations, antiparallel LoS guard, non-collinear IPs) and instantiates
  `endToEnd_noiseless_6d_recovery_and_ml_optimal` on Table I.
* `table1_jacobian_regular_and_hasFDerivAt_chanMap`: verifies all `Set.Ioo (-1) 1` and
  `Complex.slitPlane` regularity guards on `witnessLocVec` and inhabits `hasFDerivAt_chanMap`.
* `table1_ccrb_witness`: constructs a concrete 26-point probability space `(TangentIdx 2 × Bool)`,
  score operator `S`, and unbiased estimator `T` around `witnessLocVec` witnessing
  `constraintJacobian * ccrbTangentBasis = 0`, `ccrbMatrix_le_mseMatrix`, strictly positive
  `oeb = √3`, `peb = √3`, `ipeb = √3`, `seb = 1`, and all four RMSE lower bounds.
* `erratum1_lemma1_antiparallel`, `erratum2_appendixB_delta2Check`,
  `erratum3_appendixB_strictInequality`, `erratum4_step2_rho0_neg`, `erratum5_step3_bias_sign`:
  compiling counterexamples for the five compiled `arXiv:2204.05189v2` discrepancies.

## Source correspondence

* `main.tex`: Table I (`lines 949-999`), Lemma 1 (`lines 448-462`),
  Step 2 (`line 782`), Step 3 (`lines 807, 817`), and Appendix B (`lines 1570, 1580, 1582`).
-/

@[expose] public section

namespace Papers.arxiv_2204_05189

open MeasureTheory
open scoped Real Matrix MatrixOrder InnerProductSpace Matrix.Norms.Frobenius ENNReal

noncomputable section

/-! ### 1. Non-Degenerate Intended-Domain Table I Configuration -/

section TableIWitness

/-- Table I BS position `[4, 0, 4]ᵀ` (`main.tex:972`). -/
def witnessPBS : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![4, 0, 4]

/-- Table I BS orientation `R_x(-π/2) ∈ SO(3)` (`main.tex:973`). -/
def witnessRBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Dynamics.rotMatX (-Real.pi / 2), Dynamics.rotMatX_mem_specialOrthogonalGroup (-Real.pi / 2)⟩

/-- Table I UE position `[5, 4, 1]ᵀ` (`main.tex:974`). -/
def witnessPUE : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![5, 4, 1]

/-- Table I default UE orientation `R₁ = R_z(π/6) R_y(-π/4) R_x(-π/36)` (`main.tex:986`). -/
def witnessRUE₁ : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  eulerRotation (Real.pi / 6) (-Real.pi / 4) (-Real.pi / 36)

/-- Table I default UE orientation `R₂ = R_x(π/2)` (`main.tex:986`). -/
def witnessRUE₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Dynamics.rotMatX (Real.pi / 2), Dynamics.rotMatX_mem_specialOrthogonalGroup (Real.pi / 2)⟩

/-- Table I default NLoS incidence points `[[8, 2, 1]ᵀ, [0, 6, 2]ᵀ]` (`main.tex:998`). -/
def witnessPIP : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![8, 2, 1], WithLp.toLp 2 ![0, 6, 2]]

/-- Table I propagation speed `c = 3 × 10⁸` m/s (`main.tex:958`). -/
def witnessC : ℝ := 3 * (10 : ℝ) ^ 8

/-- Table I clock offset `b = 100 ns = 10⁻⁷` s (`main.tex:978`). -/
def witnessB : ℝ := (1 : ℝ) * (10 : ℝ) ^ (-7 : ℤ)

/-- Pack `(R, pUE, pIP, b)` into the localization coordinate space `LocIdx M → ℝ` (column-major
for `R`). -/
def locVecOf {M : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ) (pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) : LocIdx M → ℝ
  | Sum.inl (j, i) => R i j
  | Sum.inr (Sum.inl i) => pUE i
  | Sum.inr (Sum.inr (Sum.inl (n, i))) => pIP n i
  | Sum.inr (Sum.inr (Sum.inr ())) => b

@[simp]
theorem locR_locVecOf {M : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ) (pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) :
    locR (locVecOf R pUE pIP b) = R := by
  ext i j
  simp [locR_apply, locVecOf]

@[simp]
theorem locPUE_locVecOf {M : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ) (pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) :
    locPUE (locVecOf R pUE pIP b) = pUE := by
  ext i
  simp [locPUE_apply, locVecOf]

@[simp]
theorem locPIP_locVecOf {M : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ) (pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) :
    locPIP (locVecOf R pUE pIP b) = pIP := by
  ext n i
  simp [locPIP_apply, locVecOf]

/-- Evaluation of `locB` on `locVecOf`. -/
theorem locB_locVecOf {M : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ) (pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) :
    locB (locVecOf R pUE pIP b) = b := rfl

/-- Full Table I localization state vector `ξ₀` (`RUE₂`, `witnessPUE`, `witnessPIP`, `witnessB`). -/
def witnessLocVec : LocIdx 2 → ℝ :=
  locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ) witnessPUE witnessPIP witnessB

theorem witnessLocVec_def :
    witnessLocVec =
      locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ) witnessPUE witnessPIP witnessB := rfl

private lemma witnessRBS_coe_eq (i j : Fin 3) :
    (witnessRBS : Matrix (Fin 3) (Fin 3) ℝ) i j =
      match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1
      | 2, 0 => 0 | 2, 1 => -1 | 2, 2 => 0 := by
  have hneg : (-Real.pi / 2 : ℝ) = -(Real.pi / 2) := by ring
  change Dynamics.rotMatX (-Real.pi / 2) i j = _
  rw [Dynamics.rotMatX_apply, hneg, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma witnessRUE₂_coe_eq (i j : Fin 3) :
    (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ) i j =
      match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => -1
      | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 0 := by
  change Dynamics.rotMatX (Real.pi / 2) i j = _
  rw [Dynamics.rotMatX_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma actSO3_witnessRUE₂_inv_coord (v : EuclideanSpace ℝ (Fin 3)) :
    actSO3 witnessRUE₂⁻¹ v 0 = v 0 ∧
    actSO3 witnessRUE₂⁻¹ v 1 = v 2 ∧
    actSO3 witnessRUE₂⁻¹ v 2 = -v 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [actSO3_apply, coe_inv_eq_transpose, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply, witnessRUE₂_coe_eq]
    ring
  · rw [actSO3_apply, coe_inv_eq_transpose, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply, witnessRUE₂_coe_eq]
    ring
  · rw [actSO3_apply, coe_inv_eq_transpose, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply, witnessRUE₂_coe_eq]
    ring

theorem witnessC_pos : 0 < witnessC := by norm_num [witnessC]

theorem witnessPUE_ne_witnessPBS : witnessPUE ≠ witnessPBS := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  norm_num [witnessPUE, witnessPBS] at h0

theorem witnessRBS_ne_one : witnessRBS ≠ 1 := by
  intro h
  have h12 := congrArg (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
    (R : Matrix (Fin 3) (Fin 3) ℝ) 1 2) h
  rw [witnessRBS_coe_eq] at h12
  norm_num at h12

theorem witnessRUE₂_ne_one : witnessRUE₂ ≠ 1 := by
  intro h
  have h12 := congrArg (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
    (R : Matrix (Fin 3) (Fin 3) ℝ) 1 2) h
  rw [witnessRUE₂_coe_eq] at h12
  norm_num at h12

theorem witnessRUE₁_ne_one : witnessRUE₁ ≠ 1 := by
  intro h
  have h22 := congrArg (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
    (R : Matrix (Fin 3) (Fin 3) ℝ) 2 2) h
  rw [show witnessRUE₁ = eulerRotation (Real.pi / 6) (-Real.pi / 4) (-Real.pi / 36) from rfl,
    eulerRotation_coe, Matrix.mul_apply, Fin.sum_univ_three] at h22
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Dynamics.rotMatZ_apply,
    Dynamics.rotMatY_apply, Dynamics.rotMatX_apply] at h22
  norm_num at h22
  rw [show (-Real.pi / 4 : ℝ) = -(Real.pi / 4) by ring,
    show (-Real.pi / 36 : ℝ) = -(Real.pi / 36) by ring,
    Real.cos_neg, Real.cos_neg, Real.cos_pi_div_four] at h22
  have hsqrt : Real.sqrt 2 / 2 < 1 := by
    have h2lt : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hcos_pos : 0 < Real.cos (Real.pi / 36) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_le : Real.cos (Real.pi / 36) ≤ 1 := Real.cos_le_one _
  nlinarith

theorem table1_los_guard :
    arrivalDir witnessPBS witnessPUE witnessRUE₂ witnessPIP 0 ≠
      actSO3 witnessRBS (departureDir witnessPBS witnessPUE witnessRBS witnessPIP 0) := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  rw [arrivalDir_zero, departureDir_zero, actSO3_actSO3_inv,
    (actSO3_witnessRUE₂_inv_coord _).1, unitNormalize_def, unitNormalize_def] at h0
  have hnorm : ‖witnessPBS - witnessPUE‖ = ‖witnessPUE - witnessPBS‖ :=
    norm_sub_rev witnessPBS witnessPUE
  have hp : ‖witnessPUE - witnessPBS‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr
    witnessPUE_ne_witnessPBS)
  rw [hnorm] at h0
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, witnessPBS, witnessPUE] at h0
  norm_num at h0
  have hinv0 : ‖witnessPUE - witnessPBS‖⁻¹ = 0 := by
    change -‖witnessPUE - witnessPBS‖⁻¹ = ‖witnessPUE - witnessPBS‖⁻¹ at h0
    linarith
  exact inv_ne_zero hp hinv0

theorem table1_noncollinear (m : Fin 2) :
    crossVec (witnessPUE - witnessPBS) (witnessPIP m - witnessPBS) ≠ 0 := by
  intro h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  fin_cases m
  · simp [crossVec_apply, crossProduct, witnessPUE, witnessPBS, witnessPIP] at h2
    norm_num at h2
  · simp [crossVec_apply, crossProduct, witnessPUE, witnessPBS, witnessPIP] at h2
    norm_num at h2

/-- **Non-degenerate intended-domain witness on Table I (`main.tex:949-999`)**: verifies all
non-degeneracy assumptions (distinct BS/UE, non-identity `SO(3)` rotations, antiparallel LoS
guard, non-collinear NLoS IPs) and instantiates `endToEnd_noiseless_6d_recovery_and_ml_optimal` on
Table I. -/
theorem table1_nondegenerate_and_endToEnd_recovery :
    witnessPUE ≠ witnessPBS ∧
    witnessRBS ≠ 1 ∧
    witnessRUE₁ ≠ 1 ∧
    witnessRUE₂ ≠ 1 ∧
    (arrivalDir witnessPBS witnessPUE witnessRUE₂ witnessPIP 0 ≠
      actSO3 witnessRBS (departureDir witnessPBS witnessPUE witnessRBS witnessPIP 0)) ∧
    (∀ m : Fin 2, crossVec (witnessPUE - witnessPBS) (witnessPIP m - witnessPBS) ≠ 0) ∧
    (∃! ψ₀ : ℝ, ψ₀ ∈ Set.Ico 0 (2 * Real.pi) ∧
      IsLeast {r : ℝ | ∃ ψ ∈ Set.Ico 0 (2 * Real.pi),
        r = rotationSearchObjective witnessPBS witnessRBS
          (arrivalDir witnessPBS witnessPUE witnessRUE₂ witnessPIP 0)
          (departureDir witnessPBS witnessPUE witnessRBS witnessPIP 0)
          (norm_arrivalDir witnessPUE_ne_witnessPBS.symm)
          (norm_departureDir witnessPUE_ne_witnessPBS) table1_los_guard
          (fun m : Fin 2 ↦ arrivalDir witnessPBS witnessPUE witnessRUE₂ witnessPIP m.succ)
          (fun m : Fin 2 ↦ departureDir witnessPBS witnessPUE witnessRBS witnessPIP m.succ) ψ}
        (rotationSearchObjective witnessPBS witnessRBS
          (arrivalDir witnessPBS witnessPUE witnessRUE₂ witnessPIP 0)
          (departureDir witnessPBS witnessPUE witnessRBS witnessPIP 0)
          (norm_arrivalDir witnessPUE_ne_witnessPBS.symm)
          (norm_departureDir witnessPUE_ne_witnessPBS) table1_los_guard
          (fun m : Fin 2 ↦ arrivalDir witnessPBS witnessPUE witnessRUE₂ witnessPIP m.succ)
          (fun m : Fin 2 ↦
            departureDir witnessPBS witnessPUE witnessRBS witnessPIP m.succ) ψ₀)) := by
  refine ⟨witnessPUE_ne_witnessPBS, witnessRBS_ne_one, witnessRUE₁_ne_one, witnessRUE₂_ne_one,
    table1_los_guard, table1_noncollinear, ?_⟩
  have hmain := endToEnd_noiseless_6d_recovery_and_ml_optimal (M := 2) (by decide) witnessC_pos
    witnessB witnessPUE_ne_witnessPBS table1_los_guard table1_noncollinear
    (kappaAaz := fun _ ↦ 1) (kappaAel := fun _ ↦ 1) (kappaDaz := fun _ ↦ 1)
    (kappaDel := fun _ ↦ 1) (sigmaSq := fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
    (fun _ ↦ zero_lt_one)
  exact hmain.1

private lemma inner_matCol_eq_of_unit_Ioo {u v : EuclideanSpace ℝ (Fin 3)}
    {r : ℝ} (hr0 : r ≠ 0) (hr : ⟪u, v⟫_ℝ = r)
    (hv : ⟪u, v⟫_ℝ ^ 2 < ‖v‖ ^ 2) :
    ⟪u, unitNormalize v⟫_ℝ ∈ Set.Ioo (-1) 1 := by
  have hv_ne : v ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hr; exact hr0 hr.symm
  have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  rw [unitNormalize_def, inner_smul_right]
  have hsq : (‖v‖⁻¹ * ⟪u, v⟫_ℝ) ^ 2 < 1 := by
    rw [mul_pow, inv_pow, inv_mul_lt_iff₀ (sq_pos_of_pos hvn_pos), mul_one]
    exact hv
  have habs : |‖v‖⁻¹ * ⟪u, v⟫_ℝ| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]; exact hsq
  exact abs_lt.mp habs

/-- **Jacobian regularity & `HasFDerivAt` witness on Table I**: all `Set.Ioo (-1) 1` and
`Complex.slitPlane` conditions hold simultaneously on `witnessLocVec`, so `hasFDerivAt_chanMap`
is inhabited on the Table I configuration. -/
theorem table1_jacobian_regular_and_hasFDerivAt_chanMap :
    HasFDerivAt (chanMap witnessC witnessPBS witnessRBS)
      ((localizationJacobian witnessC witnessPBS witnessRBS
        witnessLocVec).mulVecLin.toContinuousLinearMap) witnessLocVec := by
  rw [witnessLocVec_def]
  have hpBS : locPUE (locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
      witnessPUE witnessPIP witnessB) ≠ witnessPBS := by
    rw [locPUE_locVecOf]; exact witnessPUE_ne_witnessPBS
  have hpIP_UE : ∀ n : Fin 2,
      locPIP (locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
        witnessPUE witnessPIP witnessB) n ≠
      locPUE (locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
        witnessPUE witnessPIP witnessB) := by
    intro n; rw [locPIP_locVecOf, locPUE_locVecOf]
    exact (ne_of_crossVec_sub_ne_zero (table1_noncollinear n)).2.2
  have hpIP_BS : ∀ n : Fin 2,
      locPIP (locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
        witnessPUE witnessPIP witnessB) n ≠ witnessPBS := by
    intro n; rw [locPIP_locVecOf]
    exact (ne_of_crossVec_sub_ne_zero (table1_noncollinear n)).2.1
  have hAoaEl : ∀ m : Fin 3,
      ⟪matCol (locR (locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
        witnessPUE witnessPIP witnessB)) 2,
        auxUnitA witnessPBS (locPUE (locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
          witnessPUE witnessPIP witnessB))
          (locPIP (locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
            witnessPUE witnessPIP witnessB)) m⟫_ℝ ∈ Set.Ioo (-1) 1 := by
    intro m; rw [locR_locVecOf, locPUE_locVecOf, locPIP_locVecOf]
    fin_cases m
    · change ⟪matCol (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ) 2,
          auxUnitA witnessPBS witnessPUE witnessPIP 0⟫_ℝ ∈ Set.Ioo (-1) 1
      rw [auxUnitA_zero]
      have hd : ⟪matCol (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ) 2,
          witnessPBS - witnessPUE⟫_ℝ = 4 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          witnessRUE₂_coe_eq, witnessPBS, witnessPUE]
      have hnv : ‖witnessPBS - witnessPUE‖ ^ 2 = 26 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, witnessPBS, witnessPUE]; norm_num
      exact inner_matCol_eq_of_unit_Ioo (by norm_num) hd (by rw [hd, hnv]; norm_num)
    · change ⟪matCol (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ) 2,
          auxUnitA witnessPBS witnessPUE witnessPIP (0 : Fin 2).succ⟫_ℝ ∈ Set.Ioo (-1) 1
      rw [auxUnitA_succ]
      have hd : ⟪matCol (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ) 2,
          witnessPIP 0 - witnessPUE⟫_ℝ = 2 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          witnessRUE₂_coe_eq, witnessPIP, witnessPUE]; norm_num
      have hnv : ‖witnessPIP 0 - witnessPUE‖ ^ 2 = 13 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, witnessPIP, witnessPUE]; norm_num
      exact inner_matCol_eq_of_unit_Ioo (by norm_num) hd (by rw [hd, hnv]; norm_num)
    · change ⟪matCol (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ) 2,
          auxUnitA witnessPBS witnessPUE witnessPIP (1 : Fin 2).succ⟫_ℝ ∈ Set.Ioo (-1) 1
      rw [auxUnitA_succ]
      have hd : ⟪matCol (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ) 2,
          witnessPIP 1 - witnessPUE⟫_ℝ = -2 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          witnessRUE₂_coe_eq, witnessPIP, witnessPUE]; norm_num
      have hnv : ‖witnessPIP 1 - witnessPUE‖ ^ 2 = 30 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, witnessPIP, witnessPUE]; norm_num
      exact inner_matCol_eq_of_unit_Ioo (by norm_num) hd (by rw [hd, hnv]; norm_num)
  have hAoaAz : ∀ m : Fin 3,
      (⟪matCol (locR (locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
        witnessPUE witnessPIP witnessB)) 0,
        auxUnitA witnessPBS (locPUE (locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
          witnessPUE witnessPIP witnessB))
          (locPIP (locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
            witnessPUE witnessPIP witnessB)) m⟫_ℝ : ℂ) +
      (⟪matCol (locR (locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
        witnessPUE witnessPIP witnessB)) 1,
        auxUnitA witnessPBS (locPUE (locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
          witnessPUE witnessPIP witnessB))
          (locPIP (locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
            witnessPUE witnessPIP witnessB)) m⟫_ℝ : ℂ) * Complex.I ∈ Complex.slitPlane := by
    intro m; rw [locR_locVecOf, locPUE_locVecOf, locPIP_locVecOf,
      ofReal_add_ofReal_mul_I_mem_slitPlane_iff]
    fin_cases m
    · right
      change ⟪matCol (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ) 1,
        auxUnitA witnessPBS witnessPUE witnessPIP 0⟫_ℝ ≠ 0
      rw [auxUnitA_zero, unitNormalize_def, inner_smul_right]
      have hv_ne : witnessPBS - witnessPUE ≠ 0 := sub_ne_zero.mpr witnessPUE_ne_witnessPBS.symm
      have hd : ⟪matCol (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ) 1,
          witnessPBS - witnessPUE⟫_ℝ = 3 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          witnessRUE₂_coe_eq, witnessPBS, witnessPUE]; norm_num
      rw [hd]; exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hv_ne)) (by norm_num)
    · left
      change 0 < ⟪matCol (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ) 0,
        auxUnitA witnessPBS witnessPUE witnessPIP (0 : Fin 2).succ⟫_ℝ
      rw [auxUnitA_succ, unitNormalize_def, inner_smul_right]
      have hv_pos : 0 < ‖witnessPIP 0 - witnessPUE‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_crossVec_sub_ne_zero
          (table1_noncollinear 0)).2.2)
      have hd : ⟪matCol (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ) 0,
          witnessPIP 0 - witnessPUE⟫_ℝ = 3 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          witnessRUE₂_coe_eq, witnessPIP, witnessPUE]; norm_num
      rw [hd]; positivity
    · right
      change ⟪matCol (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ) 1,
        auxUnitA witnessPBS witnessPUE witnessPIP (1 : Fin 2).succ⟫_ℝ ≠ 0
      rw [auxUnitA_succ, unitNormalize_def, inner_smul_right]
      have hv_ne : witnessPIP 1 - witnessPUE ≠ 0 :=
        sub_ne_zero.mpr (ne_of_crossVec_sub_ne_zero (table1_noncollinear 1)).2.2
      have hd : ⟪matCol (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ) 1,
          witnessPIP 1 - witnessPUE⟫_ℝ = 1 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          witnessRUE₂_coe_eq, witnessPIP, witnessPUE]; norm_num
      rw [hd, mul_one]; exact inv_ne_zero (norm_ne_zero_iff.mpr hv_ne)
  have hAodEl : ∀ m : Fin 3,
      ⟪matCol (witnessRBS : Matrix (Fin 3) (Fin 3) ℝ) 2,
        auxUnitD witnessPBS (locPUE (locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
          witnessPUE witnessPIP witnessB))
          (locPIP (locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
            witnessPUE witnessPIP witnessB)) m⟫_ℝ ∈ Set.Ioo (-1) 1 := by
    intro m; rw [locPUE_locVecOf, locPIP_locVecOf]
    fin_cases m
    · change ⟪matCol (witnessRBS : Matrix (Fin 3) (Fin 3) ℝ) 2,
          auxUnitD witnessPBS witnessPUE witnessPIP 0⟫_ℝ ∈ Set.Ioo (-1) 1
      rw [auxUnitD_zero]
      have hd : ⟪matCol (witnessRBS : Matrix (Fin 3) (Fin 3) ℝ) 2,
          witnessPUE - witnessPBS⟫_ℝ = 4 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          witnessRBS_coe_eq, witnessPUE, witnessPBS]
      have hnv : ‖witnessPUE - witnessPBS‖ ^ 2 = 26 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, witnessPUE, witnessPBS]; norm_num
      exact inner_matCol_eq_of_unit_Ioo (by norm_num) hd (by rw [hd, hnv]; norm_num)
    · change ⟪matCol (witnessRBS : Matrix (Fin 3) (Fin 3) ℝ) 2,
          auxUnitD witnessPBS witnessPUE witnessPIP (0 : Fin 2).succ⟫_ℝ ∈ Set.Ioo (-1) 1
      rw [auxUnitD_succ]
      have hd : ⟪matCol (witnessRBS : Matrix (Fin 3) (Fin 3) ℝ) 2,
          witnessPIP 0 - witnessPBS⟫_ℝ = 2 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          witnessRBS_coe_eq, witnessPIP, witnessPBS]
      have hnv : ‖witnessPIP 0 - witnessPBS‖ ^ 2 = 29 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, witnessPIP, witnessPBS]; norm_num
      exact inner_matCol_eq_of_unit_Ioo (by norm_num) hd (by rw [hd, hnv]; norm_num)
    · change ⟪matCol (witnessRBS : Matrix (Fin 3) (Fin 3) ℝ) 2,
          auxUnitD witnessPBS witnessPUE witnessPIP (1 : Fin 2).succ⟫_ℝ ∈ Set.Ioo (-1) 1
      rw [auxUnitD_succ]
      have hd : ⟪matCol (witnessRBS : Matrix (Fin 3) (Fin 3) ℝ) 2,
          witnessPIP 1 - witnessPBS⟫_ℝ = 6 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          witnessRBS_coe_eq, witnessPIP, witnessPBS]
      have hnv : ‖witnessPIP 1 - witnessPBS‖ ^ 2 = 56 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, witnessPIP, witnessPBS]; norm_num
      exact inner_matCol_eq_of_unit_Ioo (by norm_num) hd (by rw [hd, hnv]; norm_num)
  have hAodAz : ∀ m : Fin 3,
      (⟪matCol (witnessRBS : Matrix (Fin 3) (Fin 3) ℝ) 0,
        auxUnitD witnessPBS (locPUE (locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
          witnessPUE witnessPIP witnessB))
          (locPIP (locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
            witnessPUE witnessPIP witnessB)) m⟫_ℝ : ℂ) +
      (⟪matCol (witnessRBS : Matrix (Fin 3) (Fin 3) ℝ) 1,
        auxUnitD witnessPBS (locPUE (locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
          witnessPUE witnessPIP witnessB))
          (locPIP (locVecOf (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
            witnessPUE witnessPIP witnessB)) m⟫_ℝ : ℂ) * Complex.I ∈ Complex.slitPlane := by
    intro m; rw [locPUE_locVecOf, locPIP_locVecOf, ofReal_add_ofReal_mul_I_mem_slitPlane_iff]
    fin_cases m
    · left
      change 0 < ⟪matCol (witnessRBS : Matrix (Fin 3) (Fin 3) ℝ) 0,
        auxUnitD witnessPBS witnessPUE witnessPIP 0⟫_ℝ
      rw [auxUnitD_zero, unitNormalize_def, inner_smul_right]
      have hv_pos : 0 < ‖witnessPUE - witnessPBS‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr witnessPUE_ne_witnessPBS)
      have hd : ⟪matCol (witnessRBS : Matrix (Fin 3) (Fin 3) ℝ) 0,
          witnessPUE - witnessPBS⟫_ℝ = 1 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          witnessRBS_coe_eq, witnessPUE, witnessPBS]; norm_num
      rw [hd]; positivity
    · left
      change 0 < ⟪matCol (witnessRBS : Matrix (Fin 3) (Fin 3) ℝ) 0,
        auxUnitD witnessPBS witnessPUE witnessPIP (0 : Fin 2).succ⟫_ℝ
      rw [auxUnitD_succ, unitNormalize_def, inner_smul_right]
      have hv_pos : 0 < ‖witnessPIP 0 - witnessPBS‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_crossVec_sub_ne_zero
          (table1_noncollinear 0)).2.1)
      have hd : ⟪matCol (witnessRBS : Matrix (Fin 3) (Fin 3) ℝ) 0,
          witnessPIP 0 - witnessPBS⟫_ℝ = 4 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          witnessRBS_coe_eq, witnessPIP, witnessPBS]; norm_num
      rw [hd]; positivity
    · right
      change ⟪matCol (witnessRBS : Matrix (Fin 3) (Fin 3) ℝ) 1,
        auxUnitD witnessPBS witnessPUE witnessPIP (1 : Fin 2).succ⟫_ℝ ≠ 0
      rw [auxUnitD_succ, unitNormalize_def, inner_smul_right]
      have hv_ne : witnessPIP 1 - witnessPBS ≠ 0 :=
        sub_ne_zero.mpr (ne_of_crossVec_sub_ne_zero (table1_noncollinear 1)).2.1
      have hd : ⟪matCol (witnessRBS : Matrix (Fin 3) (Fin 3) ℝ) 1,
          witnessPIP 1 - witnessPBS⟫_ℝ = 2 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          witnessRBS_coe_eq, witnessPIP, witnessPBS]; norm_num
      rw [hd]; exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hv_ne)) (by norm_num)
  exact hasFDerivAt_chanMap witnessC witnessPBS witnessRBS _ hpBS hpIP_UE hpIP_BS
    hAoaEl hAoaAz hAodEl hAodAz

end TableIWitness

/-! ### 2. Table I CCRB / Stoica–Ng / RMSE Non-Vacuity Witness -/

section TableICCRBWitness

/-- Uniform probability measure on the 26-point sample space `Fin 13 × Bool`. -/
noncomputable def unifTangentMeasure : Measure (Fin 13 × Bool) :=
  ((26 : ℝ≥0∞)⁻¹) • Measure.count

/-- `unifTangentMeasure` is a probability measure on the 26-point sample space. -/
theorem isProbabilityMeasure_unifTangentMeasure :
    IsProbabilityMeasure unifTangentMeasure := by
  refine ⟨?_⟩
  rw [unifTangentMeasure, smul_apply, Measure.count_univ, smul_eq_mul]
  have hcard : Fintype.card (Fin 13 × Bool) = 26 := by simp
  simp only [ENat.card_eq_coe_fintype_card, hcard, Nat.cast_ofNat, ENat.toENNReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private lemma integral_unifTangentMeasure (f : Fin 13 × Bool → ℝ) :
    ∫ x, f x ∂unifTangentMeasure = (26 : ℝ)⁻¹ * ∑ x : Fin 13 × Bool, f x := by
  have : IsProbabilityMeasure unifTangentMeasure := isProbabilityMeasure_unifTangentMeasure
  rw [integral_fintype Integrable.of_finite]
  have hsing : ∀ x : Fin 13 × Bool,
      unifTangentMeasure.real {x} • f x = (26 : ℝ)⁻¹ * f x := fun x ↦ by
    simp [unifTangentMeasure, Measure.real, smul_apply]
  simp_rw [hsing, ← Finset.mul_sum]

/-- Orthogonal Rademacher coordinate random variable on `Fin 13 × Bool` indexed by
`a : TangentIdx 2`. -/
noncomputable def coordRV (a : TangentIdx 2) (x : Fin 13 × Bool) : ℝ :=
  if x.1 = tangentIdxEquiv 2 a then Real.sqrt 13 * (if x.2 then 1 else -1) else 0

private lemma integral_coordRV (a : TangentIdx 2) :
    ∫ x, coordRV a x ∂unifTangentMeasure = 0 := by
  rw [integral_unifTangentMeasure, Fintype.sum_prod_type]
  have hzero : ∀ i : Fin 13, coordRV a (i, true) + coordRV a (i, false) = 0 := fun i ↦ by
    by_cases hi : i = tangentIdxEquiv 2 a <;> simp [coordRV, hi]
  simp only [Fintype.sum_bool, hzero, Finset.sum_const_zero, mul_zero]

private lemma integral_coordRV_mul (a b : TangentIdx 2) :
    ∫ x, coordRV a x * coordRV b x ∂unifTangentMeasure = if a = b then 1 else 0 := by
  rw [integral_unifTangentMeasure, Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst hab
    have hinner : ∀ i : Fin 13,
        coordRV a (i, true) * coordRV a (i, true) +
          coordRV a (i, false) * coordRV a (i, false) =
          if i = tangentIdxEquiv 2 a then 26 else 0 := fun i ↦ by
      by_cases hi : i = tangentIdxEquiv 2 a
      · simp only [coordRV, hi, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg,
          neg_mul, neg_neg]
        rw [← two_mul, Real.mul_self_sqrt (by norm_num)]
        norm_num
      · simp [coordRV, hi]
    simp only [Fintype.sum_bool, hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  · have hzero : ∀ x : Fin 13 × Bool, coordRV a x * coordRV b x = 0 := fun ⟨i, c⟩ ↦ by
      by_cases h1 : i = tangentIdxEquiv 2 a <;> by_cases h2 : i = tangentIdxEquiv 2 b
      · exact absurd (h1.symm.trans h2) ((tangentIdxEquiv 2).injective.ne hab)
      · simp only [coordRV, eq_true h1, eq_false h2, ↓reduceIte, mul_zero]
      · simp only [coordRV, eq_false h1, eq_true h2, ↓reduceIte, zero_mul]
      · simp only [coordRV, eq_false h1, eq_false h2, ↓reduceIte, zero_mul]
    simp [hzero, hab]

/-- Linear score operator on `Fin 13 × Bool` satisfying `Mᵀ J_ξ M = I`. -/
noncomputable def tangentScoreOp (Mmat : Matrix (LocIdx 2) (TangentIdx 2) ℝ) :
    (LocIdx 2 → ℝ) →L[ℝ] Lp ℝ 2 unifTangentMeasure :=
  have : IsProbabilityMeasure unifTangentMeasure := isProbabilityMeasure_unifTangentMeasure
  ∑ a : TangentIdx 2,
    ((ContinuousLinearMap.proj (R := ℝ) a).comp
      ((Matrix.mulVecLin Mmatᵀ).toContinuousLinearMap)).smulRight
      ((MemLp.of_discrete (p := 2)).toLp (coordRV a))

private lemma ae_eq_tangentScoreOp (Mmat : Matrix (LocIdx 2) (TangentIdx 2) ℝ)
    (v : LocIdx 2 → ℝ) :
    ∀ᵐ x ∂unifTangentMeasure,
      (tangentScoreOp Mmat v) x = ∑ a : TangentIdx 2, (Mmatᵀ *ᵥ v) a * coordRV a x := by
  have : IsProbabilityMeasure unifTangentMeasure := isProbabilityMeasure_unifTangentMeasure
  let g : TangentIdx 2 → Lp ℝ 2 unifTangentMeasure :=
    fun a ↦ (MemLp.of_discrete (p := 2)).toLp (coordRV a)
  have hae : ∀ a : TangentIdx 2, ∀ᵐ x ∂unifTangentMeasure, g a x = coordRV a x := fun a ↦
    (MemLp.of_discrete (p := 2) (μ := unifTangentMeasure) (f := coordRV a)).coeFn_toLp
  have hae_all : ∀ᵐ x ∂unifTangentMeasure, ∀ a : TangentIdx 2, g a x = coordRV a x :=
    ae_all_iff.mpr hae
  have hsum : ∀ s : Finset (TangentIdx 2), ∀ᵐ x ∂unifTangentMeasure,
      (∑ a ∈ s, ((Mmatᵀ *ᵥ v) a) • g a) x = ∑ a ∈ s, (Mmatᵀ *ᵥ v) a * g a x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 unifTangentMeasure] with x hx
        simp
    | @insert a s ha ih =>
        filter_upwards [ih, Lp.coeFn_add (((Mmatᵀ *ᵥ v) a) • g a)
          (∑ b ∈ s, ((Mmatᵀ *ᵥ v) b) • g b), Lp.coeFn_smul ((Mmatᵀ *ᵥ v) a) (g a)] with x
          hih hadd hsm
        rw [Finset.sum_insert ha, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hih,
          Finset.sum_insert ha]
  have hfold : tangentScoreOp Mmat v = ∑ a : TangentIdx 2, ((Mmatᵀ *ᵥ v) a) • g a := by
    simp [tangentScoreOp, sum_apply, ← Matrix.mulVec_transpose, g]
  rw [hfold]
  filter_upwards [hsum Finset.univ, hae_all] with x hx hs
  rw [hx]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hs a]

/-- **Positive CCRB / Stoica–Ng / RMSE non-vacuity witness on Table I (`main.tex:879-908`)**:
verifies `so3Constraint = 0`, `Mᵀ M = 1`, `G M = 0`, positive definiteness of `Mᵀ J_ξ M`, exact
unbiasedness and cross-covariance of `T` around `witnessLocVec`, Stoica–Ng CCRB matrix inequality
`ccrbMatrix_le_mseMatrix`, strictly positive `OEB = √3`, `PEB = √3`, `IPEB = √3`, `SEB = 1`, and
all four RMSE lower bounds. -/
theorem table1_ccrb_witness :
    let R := (witnessRUE₂ : Matrix (Fin 3) (Fin 3) ℝ)
    let Mmat := ccrbTangentBasis (M := 2) R
    let S := tangentScoreOp Mmat
    let J_xi := InformationTheory.fisherMatrix S
    let C := ccrbMatrix Mmat J_xi
    let T : Fin 13 × Bool → (LocIdx 2 → ℝ) :=
      fun x ↦ witnessLocVec + Mmat *ᵥ (fun a ↦ coordRV a x)
    IsProbabilityMeasure unifTangentMeasure ∧
    so3Constraint R = 0 ∧
    Mmatᵀ * Mmat = 1 ∧
    constraintJacobian (M := 2) R * Mmat = 0 ∧
    Mmatᵀ * J_xi * Mmat = 1 ∧
    (Mmatᵀ * J_xi * Mmat).PosDef ∧
    (∀ a : LocIdx 2, MemLp (fun x ↦ T x a) 2 unifTangentMeasure) ∧
    (∀ a : LocIdx 2, ∫ y, T y a ∂unifTangentMeasure = witnessLocVec a) ∧
    (∀ (v : TangentIdx 2 → ℝ) (w : LocIdx 2 → ℝ),
      w ⬝ᵥ (Mmat *ᵥ v) =
        ∫ x, (w ⬝ᵥ (T x - witnessLocVec)) * (S (Mmat *ᵥ v)) x ∂unifTangentMeasure) ∧
    C ≤ mseMatrix unifTangentMeasure T witnessLocVec ∧
    oeb C = Real.sqrt 3 ∧ 0 < oeb C ∧
    peb C = Real.sqrt 3 ∧ 0 < peb C ∧
    ipeb C = Real.sqrt 3 ∧ 0 < ipeb C ∧
    seb C = 1 ∧ 0 < seb C ∧
    oeb C ^ 2 ≤ ∫ x, ‖locR (T x) - locR witnessLocVec‖ ^ 2 ∂unifTangentMeasure ∧
    peb C ^ 2 ≤ ∫ x, ‖locPUE (T x) - locPUE witnessLocVec‖ ^ 2 ∂unifTangentMeasure ∧
    ipeb C ^ 2 ≤ ∫ x, (∑ m : Fin 2, ‖locPIP (T x) m - locPIP witnessLocVec m‖ ^ 2) / (2 : ℝ)
      ∂unifTangentMeasure ∧
    seb C ^ 2 ≤ ∫ x, (locB (T x) - locB witnessLocVec) ^ 2 ∂unifTangentMeasure := by
  intro R Mmat S J_xi C T
  have hprob : IsProbabilityMeasure unifTangentMeasure := isProbabilityMeasure_unifTangentMeasure
  have hR_so3 : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := witnessRUE₂.2
  have hR_orth : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR_so3).1
  have hcon : so3Constraint R = 0 := so3Constraint_eq_zero_of_mem_SO3 hR_so3
  have hMtM : Mmatᵀ * Mmat = 1 := ccrbTangentBasis_transpose_mul_self hR_orth
  have hGM : constraintJacobian (M := 2) R * Mmat = 0 :=
    constraintJacobian_mul_ccrbTangentBasis hR_orth
  have hae_Mmul : ∀ v : TangentIdx 2 → ℝ, ∀ᵐ x ∂unifTangentMeasure,
      (S (Mmat *ᵥ v)) x = ∑ a : TangentIdx 2, v a * coordRV a x := by
    intro v
    filter_upwards [ae_eq_tangentScoreOp Mmat (Mmat *ᵥ v)] with x hx
    rw [hx, Matrix.mulVec_mulVec, hMtM, Matrix.one_mulVec]
  have hMJM : Mmatᵀ * J_xi * Mmat = 1 := by
    have hcomp := InformationTheory.fisherMatrix_comp_mulVecLin S Mmat
    ext a b
    have hij := congrArg (fun M : Matrix (TangentIdx 2) (TangentIdx 2) ℝ ↦ M a b) hcomp.symm
    dsimp [J_xi]
    rw [hij, InformationTheory.fisherMatrix_apply, L2.inner_def]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply]
    have hae_ab : ∀ᵐ x ∂unifTangentMeasure,
        ⟪(S (Mmat *ᵥ Pi.single a (1 : ℝ))) x,
          (S (Mmat *ᵥ Pi.single b (1 : ℝ))) x⟫_ℝ = coordRV a x * coordRV b x := by
      filter_upwards [hae_Mmul (Pi.single a 1), hae_Mmul (Pi.single b 1)] with x hxa hxb
      rw [hxa, hxb, RCLike.inner_apply, conj_trivial, mul_comm]
      simp [Pi.single_apply]
    rw [integral_congr_ae hae_ab, integral_coordRV_mul, Matrix.one_apply]
  have hPosDef : (Mmatᵀ * J_xi * Mmat).PosDef := by
    rw [hMJM]; exact Matrix.PosDef.one
  have hT_lp : ∀ a : LocIdx 2, MemLp (fun x ↦ T x a) 2 unifTangentMeasure := fun _ ↦
    MemLp.of_discrete
  have hmean : ∀ a : LocIdx 2, ∫ y, T y a ∂unifTangentMeasure = witnessLocVec a := by
    intro a
    have hfun : (fun y : Fin 13 × Bool ↦ T y a) =
        fun y ↦ witnessLocVec a + ∑ k : TangentIdx 2, Mmat a k * coordRV k y := by
      ext y; simp [T, Matrix.mulVec, dotProduct]
    rw [hfun, integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
    have hzero : (∑ k : TangentIdx 2, ∫ y, Mmat a k * coordRV k y ∂unifTangentMeasure) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_const_mul, integral_coordRV, mul_zero]
    rw [hzero, add_zero]
  have hcov : ∀ (v : TangentIdx 2 → ℝ) (w : LocIdx 2 → ℝ),
      w ⬝ᵥ (Mmat *ᵥ v) =
        ∫ x, (w ⬝ᵥ (T x - witnessLocVec)) * (S (Mmat *ᵥ v)) x ∂unifTangentMeasure := by
    intro v w
    have hae : ∀ᵐ x ∂unifTangentMeasure,
        (w ⬝ᵥ (T x - witnessLocVec)) * (S (Mmat *ᵥ v)) x =
          (∑ k : TangentIdx 2, (Mmatᵀ *ᵥ w) k * coordRV k x) *
            (∑ a : TangentIdx 2, v a * coordRV a x) := by
      filter_upwards [hae_Mmul v] with x hxv
      have hdot : w ⬝ᵥ (T x - witnessLocVec) =
          ∑ k : TangentIdx 2, (Mmatᵀ *ᵥ w) k * coordRV k x := by
        have hsub : T x - witnessLocVec = Mmat *ᵥ (fun a ↦ coordRV a x) := by
          ext i; simp [T]
        rw [hsub, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        rfl
      rw [hdot, hxv]
    rw [integral_congr_ae hae]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
    have hinner_sum : ∀ k : TangentIdx 2,
        (∫ x, ∑ a : TangentIdx 2,
          ((Mmatᵀ *ᵥ w) k * coordRV k x) * (v a * coordRV a x) ∂unifTangentMeasure) =
          (Mmatᵀ *ᵥ w) k * v k := fun k ↦ by
      rw [integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
      have hterm : ∀ a : TangentIdx 2,
          (∫ x, ((Mmatᵀ *ᵥ w) k * coordRV k x) * (v a * coordRV a x) ∂unifTangentMeasure) =
            (Mmatᵀ *ᵥ w) k * v a * (if k = a then 1 else 0) := fun a ↦ by
        have hrew : (fun x ↦ ((Mmatᵀ *ᵥ w) k * coordRV k x) * (v a * coordRV a x)) =
            fun x ↦ ((Mmatᵀ *ᵥ w) k * v a) * (coordRV k x * coordRV a x) := by
          ext x; ring
        rw [hrew, integral_const_mul, integral_coordRV_mul]
      simp_rw [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [hinner_sum]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rfl
  have hC_eq : C = Mmat * Mmatᵀ := by
    dsimp only [C]
    rw [ccrbMatrix_def, hMJM, inv_one, Matrix.mul_one]
  have hblk : Mmat * Mmatᵀ =
      Matrix.fromBlocks ((1 / 2 : ℝ) • (M0Matrix R * (M0Matrix R)ᵀ)) 0 0 1 := by
    have hsq : ((1 / Real.sqrt 2) • M0Matrix R) * ((1 / Real.sqrt 2) • M0Matrix R)ᵀ =
        (1 / 2 : ℝ) • (M0Matrix R * (M0Matrix R)ᵀ) := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    dsimp only [Mmat]
    rw [ccrbTangentBasis_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.transpose_zero,
      Matrix.transpose_one, Matrix.one_mul, hsq]
  have hC_oeb_sum :
      ∑ j : Fin 3, ∑ i : Fin 3, C (Sum.inl (j, i)) (Sum.inl (j, i)) = 3 := by
    rw [hC_eq, hblk]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, ← sq, ← Finset.mul_sum]
    have hsum6 : (∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, M0Matrix R (j, i) k ^ 2) = 6 := by
      simp only [Fin.sum_univ_three, M0Matrix_apply, R, witnessRUE₂_coe_eq]
      norm_num
    rw [hsum6]; norm_num
  have hC_peb_sum : ∑ i : Fin 3, C (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) = 3 := by
    rw [hC_eq, hblk]
    simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  have hC_ipeb_sum :
      (∑ m : Fin 2, ∑ i : Fin 3,
        C (Sum.inr (Sum.inr (Sum.inl (m, i)))) (Sum.inr (Sum.inr (Sum.inl (m, i))))) /
          ((2 : ℕ) : ℝ) = 3 := by
    rw [hC_eq, hblk]
    simp [Matrix.fromBlocks_apply₂₂]
  have hC_seb :
      C (Sum.inr (Sum.inr (Sum.inr ()))) (Sum.inr (Sum.inr (Sum.inr ()))) = 1 := by
    rw [hC_eq, hblk]
    simp [Matrix.fromBlocks_apply₂₂]
  have hoeb_eq : oeb C = Real.sqrt 3 := by rw [oeb_def, hC_oeb_sum]
  have hpeb_eq : peb C = Real.sqrt 3 := by rw [peb_def, hC_peb_sum]
  have hipeb_eq : ipeb C = Real.sqrt 3 := by rw [ipeb_def, hC_ipeb_sum]
  have hseb_eq : seb C = 1 := by rw [seb_def, hC_seb, Real.sqrt_one]
  refine ⟨hprob, hcon, hMtM, hGM, hMJM, hPosDef, hT_lp, hmean, hcov,
    ccrbMatrix_le_mseMatrix hPosDef hT_lp hcov,
    hoeb_eq, hoeb_eq ▸ Real.sqrt_pos.mpr (by norm_num),
    hpeb_eq, hpeb_eq ▸ Real.sqrt_pos.mpr (by norm_num),
    hipeb_eq, hipeb_eq ▸ Real.sqrt_pos.mpr (by norm_num),
    hseb_eq, hseb_eq ▸ zero_lt_one,
    oeb_sq_le_integral hPosDef hT_lp hcov,
    peb_sq_le_integral hPosDef hT_lp hcov,
    ipeb_sq_le_integral (M := 2) (by decide) hPosDef hT_lp hcov,
    seb_sq_le_integral hPosDef hT_lp hcov⟩

end TableICCRBWitness

/-! ### 3. Counterexamples for `README.md` (`## Formalization Notes`, `arXiv:2204.05189v2`) -/

section ErrataCounterexamples

/-- **Erratum 1 (Lemma 1, , Eq. (19) ,
`main.tex:448–462`)**: when `pBS = 0`, `pUE = [0, 0, 1]ᵀ`, `RBS = I`, and `RUE = R_x(π)`, the
standing assumptions `pUE ≠ pBS` and `RBS, RUE ∈ SO(3)` and the LoS relation
`RBS d_{D,0} = -RUE d_{A,0}` hold, yet `d_{A,0} = RBS d_{D,0}` with `‖d_{A,0}‖ = 1`, yielding the
`0/0` singularity `1 - d_{A,0}ᵀ R_{BS} d_{D,0} = 0` and `d = -d_{A,0} × (R_{BS} d_{D,0}) = 0` via
`baseLoSMatrix_antiparallel_singularity` (whose directional limits depend on the unit orthonormal
approach arc; see `tendsto_baseLoSMatrix_of_unit_orth`). -/
theorem erratum1_lemma1_antiparallel :
    let pBS : EuclideanSpace ℝ (Fin 3) := 0
    let pUE : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    let RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ := 1
    let RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      ⟨Dynamics.rotMatX Real.pi, Dynamics.rotMatX_mem_specialOrthogonalGroup Real.pi⟩
    let pIP : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![1, 0, 0]
    let dA0 := arrivalDir pBS pUE RUE pIP 0
    let dD0 := departureDir pBS pUE RBS pIP 0
    pUE ≠ pBS ∧
    actSO3 RBS dD0 = -actSO3 RUE dA0 ∧
    dA0 = actSO3 RBS dD0 ∧
    ‖dA0‖ = 1 ∧
    1 - ⟪dA0, actSO3 RBS dD0⟫_ℝ = 0 ∧
    crossVec (-dA0) (actSO3 RBS dD0) = 0 := by
  intro pBS pUE RBS RUE pIP dA0 dD0
  have hp : pUE ≠ pBS := by
    intro h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    norm_num [pUE, pBS] at h2
  have hlos : actSO3 RBS dD0 = -actSO3 RUE dA0 :=
    los_direction_condition pBS pUE RBS RUE pIP
  have hnorm : ‖pUE - pBS‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, pUE, pBS]
  have hdD0 : actSO3 RBS dD0 = pUE := by
    dsimp only [dD0]
    rw [departureDir_zero, actSO3_actSO3_inv, unitNormalize_def, hnorm]
    ext i; simp [pBS]
  have hRUE_coe : ∀ i j : Fin 3, (RUE : Matrix (Fin 3) (Fin 3) ℝ) i j =
      match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => -1 := fun i j ↦ by
    change Dynamics.rotMatX Real.pi i j = _
    rw [Dynamics.rotMatX_apply, Real.cos_pi, Real.sin_pi]
    fin_cases i <;> fin_cases j <;> norm_num
  have hdA0_eq : dA0 = actSO3 RBS dD0 := by
    rw [hdD0]
    dsimp only [dA0]
    rw [arrivalDir_zero, unitNormalize_def, norm_sub_rev, hnorm, inv_one, one_smul]
    ext i
    rw [actSO3_apply, coe_inv_eq_transpose, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply, hRUE_coe, pBS, pUE]
    fin_cases i <;> norm_num
  have hdA0_norm : ‖dA0‖ = 1 := norm_arrivalDir hp.symm
  obtain ⟨hden, hcross⟩ := baseLoSMatrix_antiparallel_singularity hdA0_norm
  refine ⟨hp, hlos, hdA0_eq, hdA0_norm, ?_, ?_⟩
  · rwa [← hdA0_eq]
  · rwa [← hdA0_eq]

/-- **Erratum 2 (Appendix B, `main.tex:1582`)**: the literal `δ̌₂ = (p₁₂ᵀ P_⊥(d₁) p₁₂)^{1/2}`
uses `P_⊥(d₁)` instead of `P_⊥(d₂)`. On the Case-3 configuration
`p₁ = [1, 2, 0]ᵀ, d₁ = [1, 0, 0]ᵀ, p₂ = [0, 0, 0]ᵀ, d₂ = [0, 1, 0]ᵀ`, `δ̌₂` evaluates to `2` instead
of the exact minimum half-line distance `1`. -/
theorem erratum2_appendixB_delta2Check :
    let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 0]
    let d₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let p₂ : EuclideanSpace ℝ (Fin 3) := 0
    let d₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    ‖d₁‖ = 1 ∧ ‖d₂‖ = 1 ∧ crossVec d₁ d₂ ≠ 0 ∧
    unconstrainedT1 p₁ p₂ d₁ d₂ = -1 ∧ unconstrainedT2 p₁ p₂ d₁ d₂ = 2 ∧
    boundaryT1Check p₁ p₂ d₁ = -1 ∧ dualLambda2Check p₁ p₂ d₁ d₂ = -2 ∧
    boundaryT2Check p₁ p₂ d₂ = 2 ∧ dualLambda1Check p₁ p₂ d₁ d₂ = 1 ∧
    Real.sqrt (errataCheckDelta2Wrong p₁ p₂ d₁) = 2 ∧
    halfLineDist p₁ p₂ d₁ d₂ = 1 ∧
    Real.sqrt (errataCheckDelta2Wrong p₁ p₂ d₁) ≠ halfLineDist p₁ p₂ d₁ d₂ := by
  intro p₁ d₁ p₂ d₂
  have hd1 : ‖d₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, d₁]
  have hd2 : ‖d₂‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, d₂]
  have hcr : crossVec d₁ d₂ ≠ 0 := by
    intro h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp [crossVec_apply, crossProduct, d₁, d₂] at h2
  have hdot : ⟪d₁, d₂⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, d₁, d₂]
  have hdp1 : ⟪d₁, p₁ - p₂⟫_ℝ = 1 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, d₁, p₁, p₂]
  have hdp2 : ⟪d₂, p₁ - p₂⟫_ℝ = 2 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, d₂, p₁, p₂]
  have ho1 : orthoProj d₁ (p₁ - p₂) = WithLp.toLp 2 ![0, 2, 0] := by
    rw [orthoProj_def, hdp1]; ext i; fin_cases i <;> simp [d₁, p₁, p₂]
  have ho2 : orthoProj d₂ (p₁ - p₂) = WithLp.toLp 2 ![1, 0, 0] := by
    rw [orthoProj_def, hdp2]; ext i; fin_cases i <;> simp [d₂, p₁, p₂]
  have ht1 : unconstrainedT1 p₁ p₂ d₁ d₂ = -1 := by
    rw [unconstrainedT1_def, hdot, orthoProj_def, inner_sub_right, inner_smul_right, hdot, hdp1,
      hdp2]
    norm_num
  have ht2 : unconstrainedT2 p₁ p₂ d₁ d₂ = 2 := by
    have hdot' : ⟪d₂, d₁⟫_ℝ = 0 := by rw [real_inner_comm, hdot]
    rw [unconstrainedT2_def, hdot, orthoProj_def, inner_sub_right, inner_smul_right, hdot', hdp2]
    norm_num
  have hbt1 : boundaryT1Check p₁ p₂ d₁ = -1 := by rw [boundaryT1Check_def, hdp1]
  have hl2 : dualLambda2Check p₁ p₂ d₁ d₂ = -2 := by
    rw [dualLambda2Check_def, ho1]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, d₂]
  have hbt2 : boundaryT2Check p₁ p₂ d₂ = 2 := by rw [boundaryT2Check_def, hdp2]
  have hl1 : dualLambda1Check p₁ p₂ d₁ d₂ = 1 := by
    rw [dualLambda1Check_def, ho2, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three, d₁]
  have hwrong : Real.sqrt (errataCheckDelta2Wrong p₁ p₂ d₁) = 2 := by
    rw [errataCheckDelta2Wrong_def, ho1]
    have hin : ⟪p₁ - p₂, WithLp.toLp 2 ![0, 2, 0]⟫_ℝ = 4 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, p₁, p₂]
      norm_num
    rw [hin, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdist : halfLineDist p₁ p₂ d₁ d₂ = 1 := by
    rw [halfLineDist_def, halfLineDistSq_def]
    have h1n : ¬(crossVec d₁ d₂ ≠ 0 ∧ 0 ≤ unconstrainedT1 p₁ p₂ d₁ d₂ ∧
        0 ≤ unconstrainedT2 p₁ p₂ d₁ d₂) := by rw [ht1]; norm_num
    have h2n : ¬(0 ≤ boundaryT1Check p₁ p₂ d₁ ∧ 0 ≤ dualLambda2Check p₁ p₂ d₁ d₂) := by
      rw [hbt1]; norm_num
    have h3y : 0 ≤ boundaryT2Check p₁ p₂ d₂ ∧ 0 ≤ dualLambda1Check p₁ p₂ d₁ d₂ := by
      rw [hbt2, hl1]; norm_num
    simp only [eq_false h1n, eq_false h2n, eq_true h3y, ↓reduceIte]
    rw [boundaryDelta2CheckSq_def, ho2]
    have hin : ⟪p₁ - p₂, WithLp.toLp 2 ![1, 0, 0]⟫_ℝ = 1 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, p₁, p₂]
    rw [hin, Real.sqrt_one]
  refine ⟨hd1, hd2, hcr, ht1, ht2, hbt1, hl2, hbt2, hl1, hwrong, hdist, ?_⟩
  rw [hwrong, hdist]; norm_num

/-- **Erratum 3 (Appendix B, `main.tex:1570, 1580`)**: replacing non-strict `≥ 0` KKT guards
by strict `> 0` (`t* > 0`, `[ť₁, λ̌₂] > 0`, `[ť₂, λ̌₁] > 0`) misses optimal boundary solutions
such as `t₁^* = 2, t₂^* = 0` (`λ̌₁ = -2`) for
`p₁ = [2, 0, 1]ᵀ, d₁ = [-1, 0, 0]ᵀ, p₂ = [0, 0, 0]ᵀ, d₂ = [0, 1, 0]ᵀ`, falling back to
`‖p₁ - p₂‖ = √5 ≠ 1 = halfLineDist p₁ p₂ d₁ d₂`. -/
theorem erratum3_appendixB_strictInequality :
    let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 1]
    let d₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 0]
    let p₂ : EuclideanSpace ℝ (Fin 3) := 0
    let d₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    ‖d₁‖ = 1 ∧ ‖d₂‖ = 1 ∧ crossVec d₁ d₂ ≠ 0 ∧
    unconstrainedT1 p₁ p₂ d₁ d₂ = 2 ∧ unconstrainedT2 p₁ p₂ d₁ d₂ = 0 ∧
    boundaryT1Check p₁ p₂ d₁ = 2 ∧ dualLambda2Check p₁ p₂ d₁ d₂ = 0 ∧
    boundaryT2Check p₁ p₂ d₂ = 0 ∧ dualLambda1Check p₁ p₂ d₁ d₂ = -2 ∧
    ¬(0 < unconstrainedT1 p₁ p₂ d₁ d₂ ∧ 0 < unconstrainedT2 p₁ p₂ d₁ d₂) ∧
    ¬(0 < boundaryT1Check p₁ p₂ d₁ ∧ 0 < dualLambda2Check p₁ p₂ d₁ d₂) ∧
    ¬(0 < boundaryT2Check p₁ p₂ d₂ ∧ 0 < dualLambda1Check p₁ p₂ d₁ d₂) ∧
    ‖p₁ - p₂‖ = Real.sqrt 5 ∧
    halfLineDist p₁ p₂ d₁ d₂ = 1 ∧
    ‖p₁ - p₂‖ ≠ halfLineDist p₁ p₂ d₁ d₂ := by
  intro p₁ d₁ p₂ d₂
  have hd1 : ‖d₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, d₁]
  have hd2 : ‖d₂‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, d₂]
  have hcr : crossVec d₁ d₂ ≠ 0 := by
    intro h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp [crossVec_apply, crossProduct, d₁, d₂] at h2
  have hdot : ⟪d₁, d₂⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, d₁, d₂]
  have hdp1 : ⟪d₁, p₁ - p₂⟫_ℝ = -2 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, d₁, p₁, p₂]
  have hdp2 : ⟪d₂, p₁ - p₂⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, d₂, p₁, p₂]
  have ho1 : orthoProj d₁ (p₁ - p₂) = WithLp.toLp 2 ![0, 0, 1] := by
    rw [orthoProj_def, hdp1]; ext i; fin_cases i <;> simp [d₁, p₁, p₂]
  have ho2 : orthoProj d₂ (p₁ - p₂) = WithLp.toLp 2 ![2, 0, 1] := by
    rw [orthoProj_def, hdp2]; ext i; fin_cases i <;> simp [d₂, p₁, p₂]
  have ht1 : unconstrainedT1 p₁ p₂ d₁ d₂ = 2 := by
    rw [unconstrainedT1_def, hdot, orthoProj_def, inner_sub_right, inner_smul_right, hdot, hdp1,
      hdp2]
    norm_num
  have ht2 : unconstrainedT2 p₁ p₂ d₁ d₂ = 0 := by
    have hdot' : ⟪d₂, d₁⟫_ℝ = 0 := by rw [real_inner_comm, hdot]
    rw [unconstrainedT2_def, hdot, orthoProj_def, inner_sub_right, inner_smul_right, hdot', hdp2]
    norm_num
  have hbt1 : boundaryT1Check p₁ p₂ d₁ = 2 := by rw [boundaryT1Check_def, hdp1]; norm_num
  have hl2 : dualLambda2Check p₁ p₂ d₁ d₂ = 0 := by
    rw [dualLambda2Check_def, ho1]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, d₂]
  have hbt2 : boundaryT2Check p₁ p₂ d₂ = 0 := by rw [boundaryT2Check_def, hdp2]
  have hl1 : dualLambda1Check p₁ p₂ d₁ d₂ = -2 := by
    rw [dualLambda1Check_def, ho2, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three, d₁]
  have hnorm12 : ‖p₁ - p₂‖ = Real.sqrt 5 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, p₁, p₂]; norm_num
  have hdist : halfLineDist p₁ p₂ d₁ d₂ = 1 := by
    rw [halfLineDist_def, halfLineDistSq_def]
    have h1y : crossVec d₁ d₂ ≠ 0 ∧ 0 ≤ unconstrainedT1 p₁ p₂ d₁ d₂ ∧
        0 ≤ unconstrainedT2 p₁ p₂ d₁ d₂ := ⟨hcr, by rw [ht1]; norm_num, by rw [ht2]⟩
    simp only [eq_true h1y, ↓reduceIte]
    have hcr_vec : crossVec d₁ d₂ = WithLp.toLp 2 ![0, 0, -1] := by
      ext i; fin_cases i <;> simp [crossVec_apply, crossProduct, d₁, d₂]
    have hn_eq : normalUnitDir d₁ d₂ = WithLp.toLp 2 ![0, 0, -1] := by
      rw [normalUnitDir_def, hcr_vec]
      have hn1 : ‖WithLp.toLp 2 (![0, 0, -1] : Fin 3 → ℝ)‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
      rw [hn1, inv_one, one_smul]
    rw [hn_eq]
    have hin : ⟪WithLp.toLp 2 (![0, 0, -1] : Fin 3 → ℝ), p₁ - p₂⟫_ℝ = -1 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, p₁, p₂]
    rw [hin]; norm_num
  have hne : ‖p₁ - p₂‖ ≠ halfLineDist p₁ p₂ d₁ d₂ := by
    rw [hnorm12, hdist]
    intro heq
    have hsq := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt (by norm_num), one_pow] at hsq
    norm_num at hsq
  refine ⟨hd1, hd2, hcr, ht1, ht2, hbt1, hl2, hbt2, hl1, ?_, ?_, ?_, hnorm12, hdist, hne⟩
  · rw [ht2]; norm_num
  · rw [hl2]; norm_num
  · rw [hbt2]; norm_num

/-- **Erratum 4 (Step 2, `main.tex:782`)**: although `β_m ≥ 0` holds unconditionally by the
triangle inequality (`betaCoeff_nonneg`), measurement noise making `τ_m < τ₀` yields `βᵀ Δ < 0` and
hence `ρ̂₀ < 0` on a genuine non-collinear `M = 1` configuration. -/
theorem erratum4_step2_rho0_neg :
    let pBS : EuclideanSpace ℝ (Fin 3) := 0
    let pUE : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ := 1
    let RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ := 1
    let pIP : Fin 1 → EuclideanSpace ℝ (Fin 3) := ![WithLp.toLp 2 ![0, 1, 0]]
    let dD0 := departureDir pBS pUE RBS pIP 0
    let dD := fun j : Fin 1 ↦ departureDir pBS pUE RBS pIP j.succ
    let dA := fun j : Fin 1 ↦ arrivalDir pBS pUE RUE pIP j.succ
    let c : ℝ := 3 * (10 : ℝ) ^ 8
    let tau : Fin 2 → ℝ := ![2 / c, 1 / c]
    pUE ≠ pBS ∧ pIP 0 ≠ pBS ∧ pIP 0 ≠ pUE ∧
    crossVec (pUE - pBS) (pIP 0 - pBS) ≠ 0 ∧
    arrivalDir pBS pUE RUE pIP 0 ≠ actSO3 RBS dD0 ∧
    0 < betaCoeff pBS RBS dD0 dD dA RUE 0 ∧
    tdoaDiff c tau 0 = -1 ∧
    rho0Estimate pBS RBS dD0 dD dA RUE c tau < 0 := by
  intro pBS pUE RBS RUE pIP dD0 dD dA c tau
  have hc_ne : c ≠ 0 := by norm_num [c]
  have hp : pUE ≠ pBS := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    norm_num [pUE, pBS] at h0
  have hcr : crossVec (pUE - pBS) (pIP 0 - pBS) ≠ 0 := by
    intro h; have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp [crossVec_apply, crossProduct, pUE, pBS, pIP] at h2
  obtain ⟨_, hIP_BS, hIP_UE⟩ := ne_of_crossVec_sub_ne_zero hcr
  have hlos_guard : arrivalDir pBS pUE RUE pIP 0 ≠ actSO3 RBS dD0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    have hn : ‖pUE - pBS‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, pUE, pBS]
    have hn' : ‖pBS - pUE‖ = 1 := by rw [norm_sub_rev, hn]
    simp only [dD0, arrivalDir_zero, departureDir_zero, unitNormalize_def, hn, hn',
      inv_one, one_smul, pBS, pUE, RUE, RBS] at h0
    norm_num at h0
  have hbeta_pos : 0 < betaCoeff pBS RBS dD0 dD dA RUE 0 :=
    (noiseless_scaledIPEstimate_eq hp (fun m ↦ by fin_cases m; exact hcr) 0).2
  have htdoa : tdoaDiff c tau 0 = -1 := by
    rw [tdoaDiff_def]
    change c * (tau 1 - tau 0) = -1
    simp only [tau, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hc_ne]
    norm_num
  have hsum_sq : (∑ m : Fin 1, betaCoeff pBS RBS dD0 dD dA RUE m ^ 2) ≠ 0 := by
    simp [hbeta_pos.ne']
  have hnum_neg : (∑ m : Fin 1, betaCoeff pBS RBS dD0 dD dA RUE m * tdoaDiff c tau m) < 0 := by
    simp [htdoa, hbeta_pos]
  exact ⟨hp, hIP_BS, hIP_UE, hcr, hlos_guard, hbeta_pos, htdoa,
    rho0Estimate_neg_of_sum_neg pBS RBS dD0 dD dA RUE c tau hsum_sq hnum_neg⟩

/-- **Erratum 5 (Step 3, `main.tex:807` vs `817`)**: on a genuine `M = 1` configuration with clock
bias `b = 1` and noiseless `τ = toa c pBS pUE pIP b`, `biasEstimate` evaluates to `1`, which does
not minimize the literal `+ b' 1_{M+1}` objective `∑ m, (τ_m - τ̂_m + b')²` (whose unique global
minimizer is `-1`), whereas it uniquely minimizes `∑ m, (τ_m - τ̂_m - b')²`. -/
theorem erratum5_step3_bias_sign :
    let pBS : EuclideanSpace ℝ (Fin 3) := 0
    let pUE : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let pIP : Fin 1 → EuclideanSpace ℝ (Fin 3) := ![WithLp.toLp 2 ![0, 1, 0]]
    let c : ℝ := 3 * (10 : ℝ) ^ 8
    let b : ℝ := 1
    let tau := toa c pBS pUE pIP b
    let bHat := biasEstimate c pBS pUE pIP tau
    bHat = 1 ∧
    (∑ m : Fin 2, (tau m - estNoBiasToa c pBS pUE pIP m + (-1 : ℝ)) ^ 2) <
      (∑ m : Fin 2, (tau m - estNoBiasToa c pBS pUE pIP m + bHat) ^ 2) ∧
    IsLeast
      {r : ℝ | ∃ b' : ℝ, r = ∑ m : Fin 2, (tau m - estNoBiasToa c pBS pUE pIP m - b') ^ 2}
      (∑ m : Fin 2, (tau m - estNoBiasToa c pBS pUE pIP m - bHat) ^ 2) := by
  intro pBS pUE pIP c b tau bHat
  have hb : bHat = 1 := noiseless_step3_recovery c pBS pUE pIP b
  have hterm : ∀ m : Fin 2, tau m - estNoBiasToa c pBS pUE pIP m = 1 := fun m ↦ by
    dsimp only [tau, b]
    rw [estNoBiasToa_def, toa_def, toa_def]
    ring
  have hlt : (∑ m : Fin 2, (tau m - estNoBiasToa c pBS pUE pIP m + (-1 : ℝ)) ^ 2) <
      (∑ m : Fin 2, (tau m - estNoBiasToa c pBS pUE pIP m + bHat) ^ 2) := by
    simp_rw [hterm, hb]
    norm_num
  exact ⟨hb, hlt, (isLeast_biasEstimate c pBS pUE pIP tau).1⟩

end ErrataCounterexamples

end

end Papers.arxiv_2204_05189
