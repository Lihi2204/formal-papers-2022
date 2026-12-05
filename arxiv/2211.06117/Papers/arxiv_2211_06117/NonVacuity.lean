module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, and Bruno Clerckx,
"Closed-Form Global Optimization of Beyond Diagonal Reconfigurable Intelligent Surfaces",
arXiv:2211.06117 (v1), https://arxiv.org/abs/2211.06117. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2211_06117.MultiUserMiso
public import Papers.arxiv_2211_06117.Errata

/-!
# Joint Non-Vacuity Witnesses (`arXiv:2211.06117v1`)

This module establishes joint non-vacuity of the main hypotheses and theorem bundles across
`Papers/arxiv_2211_06117/` on explicit non-degenerate complex (non-real) matrix and vector
realizations:

* `nonvacuity_siso_fin_two`: non-real equal-norm `Fin 2` channels attaining `rank = 2` via
  `rank_risDiffMatrix_eq_two_iff_ne_zero`.
* `nonvacuity_siso_fin_three`: non-real equal-norm `Fin 3` channels with `det ≠ 0` attaining
  `rank = 3` via `rank_risDiffMatrix_eq_of_det_ne_zero`.
* `nonvacuity_siso_fin_four`: non-real equal-norm `Fin 4` channels with `ℝ`-linearly independent
  real/imaginary components attaining `rank = 4`, `(2, 2)` eigenvalue inertia, positive
  determinant, and positive global optimal SISO received power.
* `nonvacuity_groupConnected_strict_hierarchy`: explicit complex `Fin 2 × Fin 2` realization
  strictly separating single-connected, group-connected, and fully-connected received powers,
  along with a nontrivial `Fin 2 × Fin 3` group-connected scattering feasibility witness.
* `nonvacuity_transmissive`: explicit `((Fin 2 × Fin 2) × Fin 2)` sector-sparse transmissive
  channel realization witnessing `IsTransmissiveChannelRI ∧ IsTransmissiveChannelIT` and strict
  gain over single-connected RIS.
* `nonvacuity_suMimo_alg2`: explicit non-real `Fin 2 × Fin 2` SU-MIMO realization satisfying
  `0 < alg2PowerSeq 0` and finite fractional-increase termination.
* `nonvacuity_muMiso_alg2`: explicit multi-user MISO realization with strictly positive user weights
  `0 < α k`, positive `muMisoAlg2PowerSeq 0`, and strictly positive no-direct optimal weighted sum
  power.
-/

public section

namespace Papers.arxiv_2211_06117

open Complex Matrix
open scoped Matrix.Norms.L2Operator

section NonVacuityWitnesses

/-- Non-real equal-norm `Fin 2` witness jointly satisfying the hypotheses of
`rank_risDiffMatrix_eq_two_iff_ne_zero` and `sisoReceivedPower_fullyConnectedOptimalScattering`. -/
theorem nonvacuity_siso_fin_two :
    ∃ hRI hIT : Fin 2 → ℂ,
      (∀ i, (hRI i).im ≠ 0) ∧ (∀ i, (hIT i).im ≠ 0) ∧
        ‖WithLp.toLp 2 hRI‖ = ‖WithLp.toLp 2 hIT‖ ∧
        risDiffMatrix hRI hIT ≠ 0 ∧ (risDiffMatrix hRI hIT).rank = 2 ∧
        IsFullyConnectedScattering (fullyConnectedOptimalScattering (1 + Complex.I) hRI hIT) ∧
        0 < sisoReceivedPower 1 (1 + Complex.I) hRI hIT
          (fullyConnectedOptimalScattering (1 + Complex.I) hRI hIT) := by
  let hRI : Fin 2 → ℂ := ![2 + Complex.I, 1 + Complex.I]
  let hIT : Fin 2 → ℂ := ![1 + Complex.I, 1 + 2 * Complex.I]
  have hnorm : ‖WithLp.toLp 2 hRI‖ = ‖WithLp.toLp 2 hIT‖ := by
    have hsq1 : ‖WithLp.toLp 2 hRI‖ ^ 2 = 7 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [hRI, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sq_norm,
        Complex.normSq_apply]
      norm_num
    have hsq2 : ‖WithLp.toLp 2 hIT‖ ^ 2 = 7 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [hIT, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sq_norm,
        Complex.normSq_apply]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq1.trans hsq2.symm)
  have hne : risDiffMatrix hRI hIT ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    norm_num [risDiffMatrix_apply, risSymmRI_apply, risSymmIT_apply, hRI, hIT] at h00
  have hrank : (risDiffMatrix hRI hIT).rank = 2 :=
    (rank_risDiffMatrix_eq_two_iff_ne_zero hnorm).mpr hne
  refine ⟨hRI, hIT, fun i ↦ ?_, fun i ↦ ?_, hnorm, hne, hrank,
    isFullyConnectedScattering_fullyConnectedOptimalScattering _ _ _, ?_⟩
  · fin_cases i <;> simp [hRI]
  · fin_cases i <;> simp [hIT]
  · rw [sisoReceivedPower_fullyConnectedOptimalScattering, one_mul]
    have hRT_pos : 0 < ‖1 + Complex.I‖ := norm_pos_iff.mpr (by
      intro h0
      have him := congrArg Complex.im h0
      simp at him)
    positivity

/-- Non-real equal-norm `Fin 3` witness jointly satisfying `det ≠ 0`, `rank = 3`, and positive
optimal SISO received power. -/
theorem nonvacuity_siso_fin_three :
    ∃ hRI hIT : Fin 3 → ℂ,
      (∀ i, (hRI i).im ≠ 0) ∧ (∀ i, (hIT i).im ≠ 0) ∧
        ‖WithLp.toLp 2 hRI‖ = ‖WithLp.toLp 2 hIT‖ ∧
        (risDiffMatrix hRI hIT).det ≠ 0 ∧ (risDiffMatrix hRI hIT).rank = 3 ∧
        IsFullyConnectedScattering (fullyConnectedOptimalScattering (1 + Complex.I) hRI hIT) ∧
        0 < sisoReceivedPower 1 (1 + Complex.I) hRI hIT
          (fullyConnectedOptimalScattering (1 + Complex.I) hRI hIT) := by
  let hRI : Fin 3 → ℂ := ![3 + Complex.I, 1 + 2 * Complex.I, 1 + Complex.I]
  let hIT : Fin 3 → ℂ := ![1 + 2 * Complex.I, 1 + Complex.I, 3 + Complex.I]
  have hnorm : ‖WithLp.toLp 2 hRI‖ = ‖WithLp.toLp 2 hIT‖ := by
    have hsq1 : ‖WithLp.toLp 2 hRI‖ ^ 2 = 17 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [hRI, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sq_norm,
        Complex.normSq_apply]
      norm_num
    have hsq2 : ‖WithLp.toLp 2 hIT‖ ^ 2 = 17 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [hIT, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sq_norm,
        Complex.normSq_apply]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq1.trans hsq2.symm)
  have hdet : (risDiffMatrix hRI hIT).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    norm_num [risDiffMatrix_apply, risSymmRI_apply, risSymmIT_apply, hRI, hIT]
  have hrank : (risDiffMatrix hRI hIT).rank = 3 := rank_risDiffMatrix_eq_of_det_ne_zero hdet
  refine ⟨hRI, hIT, fun i ↦ ?_, fun i ↦ ?_, hnorm, hdet, hrank,
    isFullyConnectedScattering_fullyConnectedOptimalScattering _ _ _, ?_⟩
  · fin_cases i <;> simp [hRI]
  · fin_cases i <;> simp [hIT]
  · rw [sisoReceivedPower_fullyConnectedOptimalScattering, one_mul]
    have hRT_pos : 0 < ‖1 + Complex.I‖ := norm_pos_iff.mpr (by
      intro h0
      have him := congrArg Complex.im h0
      simp at him)
    positivity

/-- Non-real equal-norm `Fin 4` witness jointly satisfying `ℝ`-linear independence of the four
real/imaginary channel component vectors, full rank `4`, `(2, 2)` eigenvalue inertia, strictly
positive determinant, and strictly positive global optimal SISO received power. -/
theorem nonvacuity_siso_fin_four :
    ∃ hRI hIT : Fin 4 → ℂ,
      (∀ i, (hRI i).im ≠ 0) ∧ (∀ i, (hIT i).im ≠ 0) ∧
        ‖WithLp.toLp 2 hRI‖ = ‖WithLp.toLp 2 hIT‖ ∧
        LinearIndependent ℝ
          ![fun i ↦ (hRI i).re, fun i ↦ (hRI i).im,
            fun i ↦ (hIT i).re, fun i ↦ (hIT i).im] ∧
        (risDiffMatrix hRI hIT).rank = 4 ∧
        0 < (risDiffMatrix hRI hIT).det ∧
        (0 < risEigenvalues hRI hIT 1 ∧ risEigenvalues hRI hIT 1 ≤ risEigenvalues hRI hIT 0 ∧
          risEigenvalues hRI hIT 3 ≤ risEigenvalues hRI hIT 2 ∧
          risEigenvalues hRI hIT 2 < 0) ∧
        IsFullyConnectedScattering (fullyConnectedOptimalScattering (1 + Complex.I) hRI hIT) ∧
        0 < sisoReceivedPower 1 (1 + Complex.I) hRI hIT
          (fullyConnectedOptimalScattering (1 + Complex.I) hRI hIT) := by
  let hRI : Fin 4 → ℂ :=
    ![2 + Complex.I, 1 + 2 * Complex.I, 1 + Complex.I, 1 + Complex.I]
  let hIT : Fin 4 → ℂ :=
    ![1 + Complex.I, 1 + Complex.I, 2 + Complex.I, 1 + 2 * Complex.I]
  have hnorm : ‖WithLp.toLp 2 hRI‖ = ‖WithLp.toLp 2 hIT‖ := by
    have hsq1 : ‖WithLp.toLp 2 hRI‖ ^ 2 = 14 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
      simp only [hRI, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sq_norm,
        Complex.normSq_apply]
      norm_num
    have hsq2 : ‖WithLp.toLp 2 hIT‖ ^ 2 = 14 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
      simp only [hIT, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sq_norm,
        Complex.normSq_apply]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq1.trans hsq2.symm)
  have hli : LinearIndependent ℝ
      ![fun i ↦ (hRI i).re, fun i ↦ (hRI i).im,
        fun i ↦ (hIT i).re, fun i ↦ (hIT i).im] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 * 2 + c 1 + c 2 + c 3 = 0 := by
      simpa [Fin.sum_univ_four, hRI, hIT] using congrFun hc 0
    have h1 : c 0 + c 1 * 2 + c 2 + c 3 = 0 := by
      simpa [Fin.sum_univ_four, hRI, hIT] using congrFun hc 1
    have h2 : c 0 + c 1 + c 2 * 2 + c 3 = 0 := by
      simpa [Fin.sum_univ_four, hRI, hIT] using congrFun hc 2
    have h3 : c 0 + c 1 + c 2 + c 3 * 2 = 0 := by
      simpa [Fin.sum_univ_four, hRI, hIT] using congrFun hc 3
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    have hc3 : c 3 = 0 := by linarith
    fin_cases i <;> assumption
  have hrank : (risDiffMatrix hRI hIT).rank = 4 :=
    rank_risDiffMatrix_eq_four_of_linearIndependent hli
  have hdet : 0 < (risDiffMatrix hRI hIT).det :=
    det_risDiffMatrix_pos_of_linearIndependent hli
  have hinertia := risEigenvalues_two_pos_two_neg_of_linearIndependent (by decide) hli
  refine ⟨hRI, hIT, fun i ↦ ?_, fun i ↦ ?_, hnorm, hli, hrank, hdet, hinertia,
    isFullyConnectedScattering_fullyConnectedOptimalScattering _ _ _, ?_⟩
  · fin_cases i <;> simp [hRI]
  · fin_cases i <;> simp [hIT]
  · rw [sisoReceivedPower_fullyConnectedOptimalScattering, one_mul]
    have hRT_pos : 0 < ‖1 + Complex.I‖ := norm_pos_iff.mpr (by
      intro h0
      have him := congrArg Complex.im h0
      simp at him)
    positivity

/-- Explicit complex `Fin 2 × Fin 2` realization strictly separating the single-connected,
group-connected, and fully-connected SISO received powers, together with a nontrivial
`Fin 2 × Fin 3` group-connected scattering feasibility witness. -/
theorem nonvacuity_groupConnected_strict_hierarchy :
    (∃ (hRT : ℂ) (hRI hIT : Fin 2 × Fin 2 → ℂ),
      IsSingleConnectedScattering (singleConnectedOptimalScattering hRT hRI hIT) ∧
        IsGroupConnectedScattering (groupConnectedOptimalScattering hRT hRI hIT) ∧
        IsFullyConnectedScattering (fullyConnectedOptimalScattering hRT hRI hIT) ∧
        sisoReceivedPower 1 hRT hRI hIT (singleConnectedOptimalScattering hRT hRI hIT) <
          sisoReceivedPower 1 hRT hRI hIT (groupConnectedOptimalScattering hRT hRI hIT) ∧
        sisoReceivedPower 1 hRT hRI hIT (groupConnectedOptimalScattering hRT hRI hIT) <
          sisoReceivedPower 1 hRT hRI hIT (fullyConnectedOptimalScattering hRT hRI hIT)) ∧
      (∃ (hRT : ℂ) (hRI hIT : Fin 2 × Fin 3 → ℂ),
        IsGroupConnectedScattering (groupConnectedOptimalScattering hRT hRI hIT) ∧
          0 < sisoReceivedPower 1 hRT hRI hIT (groupConnectedOptimalScattering hRT hRI hIT)) := by
  refine ⟨?_, ?_⟩
  · let hRT : ℂ := 1 + Complex.I
    let hRI : Fin 2 × Fin 2 → ℂ := fun p ↦
      if p.2 = 0 then (if p.1 = 0 then 2 + Complex.I else 1 + Complex.I)
      else (if p.1 = 0 then 4 + 2 * Complex.I else 2 + 2 * Complex.I)
    let hIT : Fin 2 × Fin 2 → ℂ := fun p ↦
      if p.1 = 0 then 1 + Complex.I else 2 + Complex.I
    have hr00 : hRI (0, 0) = 2 + Complex.I := by simp [hRI]
    have hr10 : hRI (1, 0) = 1 + Complex.I := by simp [hRI]
    have hr01 : hRI (0, 1) = 4 + 2 * Complex.I := by simp [hRI]
    have hr11 : hRI (1, 1) = 2 + 2 * Complex.I := by simp [hRI]
    have ht00 : hIT (0, 0) = 1 + Complex.I := by simp [hIT]
    have ht10 : hIT (1, 0) = 2 + Complex.I := by simp [hIT]
    have ht01 : hIT (0, 1) = 1 + Complex.I := by simp [hIT]
    have ht11 : hIT (1, 1) = 2 + Complex.I := by simp [hIT]
    have hgc_eq : groupConnectedChannelGain hRI hIT = 21 := by
      rw [groupConnectedChannelGain_def, Fin.sum_univ_two]
      have hr0 : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ hRI (i, 0))‖ = Real.sqrt 7 := by
        rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        change Real.sqrt (‖hRI (0, 0)‖ ^ 2 + ‖hRI (1, 0)‖ ^ 2) = Real.sqrt 7
        rw [hr00, hr10]
        simp only [Complex.sq_norm, Complex.normSq_apply]
        norm_num
      have hr1 : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ hRI (i, 1))‖ = 2 * Real.sqrt 7 := by
        rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        change Real.sqrt (‖hRI (0, 1)‖ ^ 2 + ‖hRI (1, 1)‖ ^ 2) = 2 * Real.sqrt 7
        simp only [hr01, hr11, Complex.sq_norm, Complex.normSq_apply]
        have h28 : (4 + 2 * Complex.I).re * (4 + 2 * Complex.I).re +
            (4 + 2 * Complex.I).im * (4 + 2 * Complex.I).im +
            ((2 + 2 * Complex.I).re * (2 + 2 * Complex.I).re +
              (2 + 2 * Complex.I).im * (2 + 2 * Complex.I).im) = 2 ^ 2 * 7 := by
          norm_num
        rw [h28, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      have ht0 : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ hIT (i, 0))‖ = Real.sqrt 7 := by
        rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        change Real.sqrt (‖hIT (0, 0)‖ ^ 2 + ‖hIT (1, 0)‖ ^ 2) = Real.sqrt 7
        rw [ht00, ht10]
        simp only [Complex.sq_norm, Complex.normSq_apply]
        norm_num
      rw [hr0, hr1, ht0]
      have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
      nlinarith [h7]
    have hsc_lt_gc :
        (∑ p : Fin 2 × Fin 2, ‖hRI p * hIT p‖) < groupConnectedChannelGain hRI hIT := by
      have hsc_eq : ∑ p : Fin 2 × Fin 2, ‖hRI p * hIT p‖ = 6 * Real.sqrt 10 := by
        have hn1 : ‖(2 + Complex.I) * (1 + Complex.I)‖ = Real.sqrt 10 := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
          norm_num [Complex.normSq_apply]
        have hn2 : ‖(1 + Complex.I) * (2 + Complex.I)‖ = Real.sqrt 10 := by
          rw [mul_comm, hn1]
        have hn3 : ‖(4 + 2 * Complex.I) * (1 + Complex.I)‖ = 2 * Real.sqrt 10 := by
          have hfac : (4 + 2 * Complex.I) * (1 + Complex.I) =
              ((2 : ℝ) : ℂ) * ((2 + Complex.I) * (1 + Complex.I)) := by push_cast; ring
          rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hn1]
        have hn4 : ‖(2 + 2 * Complex.I) * (2 + Complex.I)‖ = 2 * Real.sqrt 10 := by
          have hfac : (2 + 2 * Complex.I) * (2 + Complex.I) =
              ((2 : ℝ) : ℂ) * ((1 + Complex.I) * (2 + Complex.I)) := by push_cast; ring
          rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hn2]
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
        change ‖hRI (0, 0) * hIT (0, 0)‖ + ‖hRI (0, 1) * hIT (0, 1)‖ +
            (‖hRI (1, 0) * hIT (1, 0)‖ + ‖hRI (1, 1) * hIT (1, 1)‖) = 6 * Real.sqrt 10
        simp only [hr00, ht00, hr01, ht01, hr10, ht10, hr11, ht11, hn1, hn2, hn3, hn4]
        ring
      rw [hsc_eq, hgc_eq]
      have hsq : (6 * Real.sqrt 10) ^ 2 < (21 : ℝ) ^ 2 := by
        calc (6 * Real.sqrt 10) ^ 2 = 36 * (Real.sqrt 10) ^ 2 := by ring
          _ = 36 * 10 := by rw [Real.sq_sqrt (by norm_num)]
          _ < 21 ^ 2 := by norm_num
      nlinarith [Real.sqrt_nonneg 10]
    have hgc_lt_fc :
        groupConnectedChannelGain hRI hIT < ‖WithLp.toLp 2 hRI‖ * ‖WithLp.toLp 2 hIT‖ := by
      have hfc_sq : (‖WithLp.toLp 2 hRI‖ * ‖WithLp.toLp 2 hIT‖) ^ 2 = 490 := by
        rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
        change (‖hRI (0, 0)‖ ^ 2 + ‖hRI (0, 1)‖ ^ 2 + (‖hRI (1, 0)‖ ^ 2 + ‖hRI (1, 1)‖ ^ 2)) *
            (‖hIT (0, 0)‖ ^ 2 + ‖hIT (0, 1)‖ ^ 2 + (‖hIT (1, 0)‖ ^ 2 + ‖hIT (1, 1)‖ ^ 2)) = 490
        simp only [hr00, hr01, hr10, hr11, ht00, ht01, ht10, ht11, Complex.sq_norm,
          Complex.normSq_apply]
        norm_num
      rw [hgc_eq]
      have hsq : (21 : ℝ) ^ 2 < (‖WithLp.toLp 2 hRI‖ * ‖WithLp.toLp 2 hIT‖) ^ 2 := by
        rw [hfc_sq]; norm_num
      nlinarith [mul_nonneg (norm_nonneg (WithLp.toLp 2 hRI)) (norm_nonneg (WithLp.toLp 2 hIT))]
    refine ⟨hRT, hRI, hIT,
      isSingleConnectedScattering_singleConnectedOptimalScattering _ _ _,
      isGroupConnectedScattering_groupConnectedOptimalScattering _ _ _,
      isFullyConnectedScattering_fullyConnectedOptimalScattering _ _ _, ?_, ?_⟩
    · rw [sisoReceivedPower_singleConnectedOptimalScattering,
        sisoReceivedPower_groupConnectedOptimalScattering, one_mul, one_mul]
      exact pow_lt_pow_left₀ (add_lt_add_right hsc_lt_gc _)
        (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (by norm_num)
    · rw [sisoReceivedPower_groupConnectedOptimalScattering,
        sisoReceivedPower_fullyConnectedOptimalScattering, one_mul, one_mul]
      exact pow_lt_pow_left₀ (add_lt_add_right hgc_lt_fc _)
        (add_nonneg (norm_nonneg _) (groupConnectedChannelGain_nonneg _ _)) (by norm_num)
  · let hRT : ℂ := 1 + Complex.I
    let hRI : Fin 2 × Fin 3 → ℂ := fun p ↦ (p.1.val + 1 : ℂ) + (p.2.val + 1 : ℂ) * Complex.I
    let hIT : Fin 2 × Fin 3 → ℂ := fun p ↦ (p.2.val + 1 : ℂ) + (p.1.val + 1 : ℂ) * Complex.I
    refine ⟨hRT, hRI, hIT,
      isGroupConnectedScattering_groupConnectedOptimalScattering _ _ _, ?_⟩
    rw [sisoReceivedPower_groupConnectedOptimalScattering, one_mul]
    have hRT_pos : 0 < ‖hRT‖ := norm_pos_iff.mpr (by
      intro h0
      have him := congrArg Complex.im h0
      simp [hRT] at him)
    have hgc_nn : 0 ≤ groupConnectedChannelGain hRI hIT := groupConnectedChannelGain_nonneg hRI hIT
    positivity

/-- Explicit `((Fin 2 × Fin 2) × Fin 2)` sector-sparse transmissive channel witness jointly
satisfying `IsTransmissiveChannelRI`, `IsTransmissiveChannelIT`,
`IsCellWiseGroupConnectedScattering`, and strict gain over any single-connected RIS. -/
theorem nonvacuity_transmissive :
    ∃ (hRT : ℂ) (hRI hIT : (Fin 2 × Fin 2) × Fin 2 → ℂ),
      IsTransmissiveChannelRI hRI ∧ IsTransmissiveChannelIT hIT ∧
        IsCellWiseGroupConnectedScattering (transmissiveOptimalScattering hRT hRI hIT) ∧
        IsSingleConnectedScattering
          (1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ) ∧
        sisoReceivedPower 1 hRT hRI hIT 1 <
          sisoReceivedPower 1 hRT hRI hIT (transmissiveOptimalScattering hRT hRI hIT) := by
  let hRT : ℂ := 1 + Complex.I
  let hRI : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun p ↦ if p.1.2 = 0 then 0 else 1 + Complex.I
  let hIT : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun p ↦ if p.1.2 = 1 then 0 else 1 + 2 * Complex.I
  have hRI_t : IsTransmissiveChannelRI hRI :=
    (isTransmissiveChannelRI_iff hRI).mpr fun k i ↦ by simp [hRI]
  have hIT_t : IsTransmissiveChannelIT hIT :=
    (isTransmissiveChannelIT_iff hIT).mpr fun k i ↦ by simp [hIT]
  have hsc1 :
      IsSingleConnectedScattering
        (1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ) := by
    rw [← diagonal_one, isSingleConnectedScattering_diagonal_iff]
    intro _; simp
  refine ⟨hRT, hRI, hIT, hRI_t, hIT_t,
    isCellWiseGroupConnectedScattering_transmissiveOptimalScattering hRT hRI hIT, hsc1, ?_⟩
  rw [sisoReceivedPower_transmissiveSingleConnected 1 hRT hRI_t hIT_t hsc1,
    sisoReceivedPower_transmissiveOptimalScattering 1 hRT hRI_t hIT_t, one_mul, one_mul]
  have hgain_pos : 0 < groupConnectedChannelGain
      (transmissiveEffectiveRI hRI) (transmissiveEffectiveIT hIT) := by
    rw [groupConnectedChannelGain_def, Fin.sum_univ_two]
    have ht0 :
        0 < ‖WithLp.toLp 2 (fun i : Fin 2 ↦ transmissiveEffectiveRI hRI (i, 0))‖ *
            ‖WithLp.toLp 2 (fun i : Fin 2 ↦ transmissiveEffectiveIT hIT (i, 0))‖ := by
      have h1 : transmissiveEffectiveRI hRI ((0 : Fin 2), 0) ≠ 0 := by
        simp only [transmissiveEffectiveRI_apply, hRI]
        norm_num
        intro h0; have := congrArg Complex.re h0; norm_num at this
      have h2 : transmissiveEffectiveIT hIT ((0 : Fin 2), 0) ≠ 0 := by
        simp only [transmissiveEffectiveIT_apply, hIT]
        norm_num
        intro h0; have := congrArg Complex.re h0; norm_num at this
      have hn1 : 0 < ‖WithLp.toLp 2 (fun i : Fin 2 ↦ transmissiveEffectiveRI hRI (i, 0))‖ :=
        norm_pos_iff.mpr fun h ↦ h1 (congrFun (congrArg WithLp.ofLp h) 0)
      have hn2 : 0 < ‖WithLp.toLp 2 (fun i : Fin 2 ↦ transmissiveEffectiveIT hIT (i, 0))‖ :=
        norm_pos_iff.mpr fun h ↦ h2 (congrFun (congrArg WithLp.ofLp h) 0)
      exact mul_pos hn1 hn2
    have ht1 :
        0 ≤ ‖WithLp.toLp 2 (fun i : Fin 2 ↦ transmissiveEffectiveRI hRI (i, 1))‖ *
            ‖WithLp.toLp 2 (fun i : Fin 2 ↦ transmissiveEffectiveIT hIT (i, 1))‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  exact pow_lt_pow_left₀ (lt_add_of_pos_right _ hgain_pos) (norm_nonneg _) (by norm_num)

/-- Explicit non-real SU-MIMO realization jointly witnessing non-degeneracy of no-direct optimal
beamforming/scattering and strictly positive Algorithm 2 initialization power
`0 < alg2PowerSeq 1 HRT HRI HIT 0` (thus satisfying the hypothesis of
`exists_alg2_fractional_eps_termination`). -/
theorem nonvacuity_suMimo_alg2 :
    ∃ (HRT : Matrix (Fin 2) (Fin 2) ℂ) (HRI : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ)
        (HIT : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ),
      0 < ‖HRI‖ ∧ 0 < ‖HIT‖ ∧
        0 < mimoReceivedPower 1 (mimoChannel 0 HRI HIT (mimoNoDirectOptimalScattering HRI HIT))
          (star (mimoDominantLeftSV HRI)) (mimoDominantRightSV HIT) ∧
        0 < alg2PowerSeq 1 HRT HRI HIT 0 ∧
        (∀ k, IsGroupConnectedScattering (alg2ThetaSeq 1 HRT HRI HIT k)) ∧
        (∃ L : ℝ, Filter.Tendsto (alg2PowerSeq 1 HRT HRI HIT) Filter.atTop (nhds L)) ∧
        (∃ k : ℕ, (alg2PowerSeq 1 HRT HRI HIT (k + 1) - alg2PowerSeq 1 HRT HRI HIT k) /
          alg2PowerSeq 1 HRT HRI HIT k < (1 / 10 : ℝ)) := by
  let HRT : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then 1 + Complex.I else 0
  let HRI : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun i p ↦ if i = p.1 ∧ p.2 = 0 then 1 + Complex.I else 0
  let HIT : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
    Matrix.of fun p j ↦ if p.1 = j ∧ p.2 = 0 then 1 + 2 * Complex.I else 0
  have hHRT_ne : HRT ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h0
    simp only [HRT, Matrix.of_apply, ↓reduceIte, Matrix.zero_apply] at h00
    have := congrArg Complex.re h00; norm_num at this
  have hHRI_ne : HRI ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ ↦ M 0 (0, 0)) h0
    simp only [HRI, Matrix.of_apply, and_self, ↓reduceIte, Matrix.zero_apply] at h00
    have := congrArg Complex.re h00; norm_num at this
  have hHIT_ne : HIT ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ ↦ M (0, 0) 0) h0
    simp only [HIT, Matrix.of_apply, and_self, ↓reduceIte, Matrix.zero_apply] at h00
    have := congrArg Complex.re h00; norm_num at this
  have hHRT_pos : 0 < ‖HRT‖ := norm_pos_iff.mpr hHRT_ne
  have hHRI_pos : 0 < ‖HRI‖ := norm_pos_iff.mpr hHRI_ne
  have hHIT_pos : 0 < ‖HIT‖ := norm_pos_iff.mpr hHIT_ne
  have hpos0 : 0 < alg2PowerSeq 1 HRT HRI HIT 0 := by
    have hlb : 0 < alg2DirectLowerBound 1 HRT HRI HIT := by
      rw [alg2DirectLowerBound_def, one_mul]
      have hgc : 0 ≤ groupConnectedChannelGain
          (alg2EffectiveRI HRI (star (mimoDominantLeftSV HRT)))
          (alg2EffectiveIT HIT (mimoDominantRightSV HRT)) :=
        groupConnectedChannelGain_nonneg _ _
      positivity
    exact lt_of_lt_of_le (lt_of_lt_of_le hlb (le_max_left _ _))
      (max_lowerBound_le_alg2PowerSeq_zero zero_le_one HRT HRI HIT)
  obtain ⟨L, htend, _, _⟩ := tendsto_alg2PowerSeq zero_le_one HRT HRI HIT
  have ⟨_, hfrac⟩ := exists_alg2_fractional_eps_termination zero_le_one HRT HRI HIT hpos0
    (by norm_num : (0 : ℝ) < 1 / 10)
  refine ⟨HRT, HRI, HIT, hHRI_pos, hHIT_pos, ?_, hpos0,
    fun k ↦ alg2ThetaSeq_isGroupConnected 1 HRT HRI HIT k, ⟨L, htend⟩, hfrac⟩
  rw [mimoNoDirectReceivedPower_optimal, one_mul]
  positivity

/-- Explicit multi-user MISO realization with strictly positive user weights `0 < α k`, jointly
witnessing strictly positive no-direct optimal weighted sum power, `0 < muMisoAlg2PowerSeq 0`,
and finite fractional-increase termination. -/
theorem nonvacuity_muMiso_alg2 :
    ∃ (α : Fin 2 → ℝ) (hRT : Fin 2 → Fin 2 → ℂ) (hRI : Fin 2 → Fin 2 × Fin 2 → ℂ)
        (HIT : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ),
      (∀ k, 0 < α k) ∧
        0 < muMisoWeightedSumPower 1 α
          (muMisoUserChannel 0 hRI HIT (muMisoNoDirectOptimalScattering α hRI HIT))
          (fun j ↦ if j = (0 : Fin 2) then mimoDominantRightSV HIT else 0) ∧
        0 < muMisoAlg2PowerSeq 1 α hRT hRI HIT 0 ∧
        (∃ L : ℝ, Filter.Tendsto (muMisoAlg2PowerSeq 1 α hRT hRI HIT) Filter.atTop (nhds L)) ∧
        (∃ k : ℕ,
          (muMisoAlg2PowerSeq 1 α hRT hRI HIT (k + 1) -
              muMisoAlg2PowerSeq 1 α hRT hRI HIT k) /
            muMisoAlg2PowerSeq 1 α hRT hRI HIT k < (1 / 10 : ℝ)) := by
  let α : Fin 2 → ℝ := ![1, 2]
  have hα_pos : ∀ k, 0 < α k := fun k ↦ by fin_cases k <;> norm_num [α]
  have hα : ∀ k, 0 ≤ α k := fun k ↦ (hα_pos k).le
  let hRT : Fin 2 → Fin 2 → ℂ := fun k t ↦ if k = t then 1 + Complex.I else 0
  let hRI : Fin 2 → Fin 2 × Fin 2 → ℂ := fun k p ↦ if k = p.1 ∧ p.2 = 0 then 1 + Complex.I else 0
  let HIT : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
    Matrix.of fun p t ↦ if p.1 = t ∧ p.2 = 0 then 1 + 2 * Complex.I else 0
  have hGRT_ne : muMisoWeightedDirectMatrix α hRT ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h0
    simp only [muMisoWeightedDirectMatrix_apply, α, Matrix.cons_val_zero, Real.sqrt_one,
      Complex.ofReal_one, one_mul, hRT, ↓reduceIte, Matrix.zero_apply] at h00
    have := congrArg Complex.re h00; norm_num at this
  have hGRI_ne : muMisoWeightedRIMatrix α hRI ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ ↦ M 0 (0, 0)) h0
    simp only [muMisoWeightedRIMatrix_apply, α, Matrix.cons_val_zero, Real.sqrt_one,
      Complex.ofReal_one, one_mul, hRI, and_self, ↓reduceIte, Matrix.zero_apply] at h00
    have := congrArg Complex.re h00; norm_num at this
  have hHIT_ne : HIT ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ ↦ M (0, 0) 0) h0
    simp only [HIT, Matrix.of_apply, and_self, ↓reduceIte, Matrix.zero_apply] at h00
    have := congrArg Complex.re h00; norm_num at this
  have hGRT_pos : 0 < ‖muMisoWeightedDirectMatrix α hRT‖ := norm_pos_iff.mpr hGRT_ne
  have hGRI_pos : 0 < ‖muMisoWeightedRIMatrix α hRI‖ := norm_pos_iff.mpr hGRI_ne
  have hHIT_pos : 0 < ‖HIT‖ := norm_pos_iff.mpr hHIT_ne
  have hnd :
      muMisoWeightedSumPower 1 α
          (muMisoUserChannel 0 hRI HIT (muMisoNoDirectOptimalScattering α hRI HIT))
          (fun j ↦ if j = (0 : Fin 2) then mimoDominantRightSV HIT else 0) =
        1 * ‖muMisoWeightedRIMatrix α hRI‖ ^ 2 * ‖HIT‖ ^ 2 :=
    (muMisoNoDirectWeightedSumPower_optimal 1 hα hRI HIT 0).2
  have hpos0 : 0 < muMisoAlg2PowerSeq 1 α hRT hRI HIT 0 := by
    rw [muMisoAlg2PowerSeq_def]
    have hlb : 0 < alg2DirectLowerBound 1 (muMisoWeightedDirectMatrix α hRT)
        (muMisoWeightedRIMatrix α hRI) HIT := by
      rw [alg2DirectLowerBound_def, one_mul]
      have hgc : 0 ≤ groupConnectedChannelGain
          (alg2EffectiveRI (muMisoWeightedRIMatrix α hRI)
            (star (mimoDominantLeftSV (muMisoWeightedDirectMatrix α hRT))))
          (alg2EffectiveIT HIT (mimoDominantRightSV (muMisoWeightedDirectMatrix α hRT))) :=
        groupConnectedChannelGain_nonneg _ _
      positivity
    exact lt_of_lt_of_le (lt_of_lt_of_le hlb (le_max_left _ _))
      (max_lowerBound_le_alg2PowerSeq_zero zero_le_one (muMisoWeightedDirectMatrix α hRT)
        (muMisoWeightedRIMatrix α hRI) HIT)
  obtain ⟨_, _, _, L, htend, _⟩ := tendsto_muMisoAlg2PowerSeq zero_le_one hα hRT hRI HIT
  obtain ⟨_, _, hfrac⟩ := exists_muMisoAlg2_fractional_eps_termination zero_le_one hα hRT hRI HIT
    hpos0 (by norm_num : (0 : ℝ) < 1 / 10)
  refine ⟨α, hRT, hRI, HIT, hα_pos, ?_, hpos0, ⟨L, htend⟩, hfrac⟩
  rw [hnd, one_mul]
  positivity

end NonVacuityWitnesses

end Papers.arxiv_2211_06117
