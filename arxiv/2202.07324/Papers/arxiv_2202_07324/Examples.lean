module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard V Craster, Bryn Davies, "Asymptotic
   characterisation of localised defect modes: Su-Schrieffer-Heeger and related models",
   arXiv:2202.07324v2, https://arxiv.org/abs/2202.07324. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07324.BoundedDefect
public import Papers.arxiv_2202_07324.BoundedDefectEnvelope
public import Papers.arxiv_2202_07324.PiecewiseMedia
public import Papers.arxiv_2202_07324.SemiInfiniteDefect

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# End-to-End Instantiations on Local, Dislocated SSH, Interface SSH, and Rainbow Media

Connects the concrete piecewise-constant wave-speed profiles from Sections 2.5, 2.6, 3.4, and 4
of Richard V. Craster and Bryn Davies, *Asymptotic characterisation of localised defect modes:
Su-Schrieffer-Heeger and related models* (`arXiv:2202.07324v2`) directly to the general bounded
and semi-infinite defect theorems (`BoundedDefect`, `BoundedDefectEnvelope`, and
`SemiInfiniteDefect`), and verifies joint non-vacuity on explicit physical parameter sets and
closed-form localized Helmholtz eigenmodes.

## Main declarations

* `Papers.arxiv_2202_07324.isBoundedDefectMedium_localDefectMedium`,
  `Papers.arxiv_2202_07324.localDefectMedium_defect_symm`,
  `Papers.arxiv_2202_07324.localDefectMedium_rightDefectMatrix_symm`,
  `Papers.arxiv_2202_07324.localDefectMedium_localised_mode_iff`,
  `Papers.arxiv_2202_07324.localDefectMedium_HFH_envelope`: instantiation of bounded defect
  theory (`Theorem 1`, `Corollary 1`, `Theorem 2`) on `localDefectMedium r R`.
* `Papers.arxiv_2202_07324.isBoundedDefectMedium_sshDislocatedMedium`,
  `Papers.arxiv_2202_07324.sshDislocatedMedium_defect_symm`,
  `Papers.arxiv_2202_07324.sshDislocatedMedium_rightDefectMatrix_symm`,
  `Papers.arxiv_2202_07324.sshDislocatedMedium_localised_mode_iff`,
  `Papers.arxiv_2202_07324.sshDislocatedMedium_HFH_envelope`: instantiation of bounded defect
  theory (`Theorem 1`, `Corollary 1`, `Theorem 2`) on `sshDislocatedMedium r d a l`.
* `Papers.arxiv_2202_07324.isSemiInfiniteDefectMedium_sshInterfaceMedium`,
  `Papers.arxiv_2202_07324.sshInterfaceMedium_localised_mode_iff`,
  `Papers.arxiv_2202_07324.sshInterfaceMedium_HFH_envelope_half`: instantiation of
  semi-infinite interface theory (`Theorem 3`, `Corollary 2`, `Theorem 4`, `Lemmas 5–6`) on
  `sshInterfaceMedium r a eps`.
* `Papers.arxiv_2202_07324.rainbowLocalDoubleDefectMedium`,
  `Papers.arxiv_2202_07324.helmholtzTransferMatrix_rainbowLocalDoubleDefectMedium`: two-defect
  rainbow filtering medium.
* `Papers.arxiv_2202_07324.exists_nonvacuous_defect_media`,
  `Papers.arxiv_2202_07324.exists_nonvacuous_localDefect_localized_mode`,
  `Papers.arxiv_2202_07324.exists_nonvacuous_sshInterface_localized_mode`: concrete non-vacuity
  witnesses on intended physical parameter regimes and genuine normalized localized eigenmodes.

## Source correspondence

Formalizes the end-to-end application of Sections 2.3–2.4 and 3.2–3.3 to the physical models in
`SSH_HFH-arXiv.tex` (`arXiv:2202.07324v2`), Sections 2.5
(, lines 375–459), 2.6 (, lines 462–576), 3.4
(, lines 740–765), and 4 (, lines 767–781).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2202_07324

/-! ### 1. Local Perturbation Medium -/

section LocalDefectExample

/-- The locally perturbed medium `localDefectMedium r R` (`\eqref{eq:c_defect}`) is a bounded
defect medium on `(x₀, x₁) = (0, 2)` with periodic symmetric background
`(localPeriodicMedium r, 2)`. -/
theorem isBoundedDefectMedium_localDefectMedium {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    IsBoundedDefectMedium (localDefectMedium r R) (localPeriodicMedium r) 0 2 2 := by
  refine ⟨isPeriodicSymmetricMedium_localPeriodicMedium hr, by norm_num,
    isInvSqLocIntegrable_localDefectMedium r R, Eventually.of_forall fun x ↦ ?_,
    fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · simp only [localDefectMedium_apply, localPeriodicMedium_apply]
    split_ifs
    · exact inv_ne_zero hR.ne'
    · exact one_ne_zero
    · exact inv_ne_zero hr.ne'
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ ?_)
    rw [boundedDefectMesh_of_nonpos hn.le, zero_add]
    have hn_le : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    have hlt : (n : ℝ) * 2 + t < 1 / 2 := by linarith [ht.2]
    rw [localDefectMedium_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith),
      localPeriodicMedium_add_two_int]
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ ?_)
    rw [boundedDefectMesh_of_pos hn]
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hgt : 3 / 2 < 2 + ((n : ℝ) - 1) * 2 + t := by linarith [ht.1]
    rw [localDefectMedium_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith),
      show 2 + ((n : ℝ) - 1) * 2 + t = (n : ℝ) * 2 + t by ring,
      localPeriodicMedium_add_two_int]

/-- Almost-everywhere reflection symmetry of `localDefectMedium r R` across `(0, 2)`. -/
theorem localDefectMedium_defect_symm {r R : ℝ} (hr : 0 < r) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (2 - 0)),
      (localDefectMedium r R (0 + t))⁻¹ ^ 2 = (localDefectMedium r R (2 - t))⁻¹ ^ 2 := by
  rw [sub_zero]
  have hne1 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 2), t ≠ 1 / 2 :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))
  have hne2 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 2), t ≠ 3 / 2 :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))
  have hsym_per := (isPeriodicSymmetricMedium_localPeriodicMedium hr).2.2.2.2
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hne1, hne2, hsym_per] with t ht h1 h2 hper
  have hiff : (1 / 2 ≤ t ∧ t < 3 / 2) ↔ (1 / 2 ≤ 2 - t ∧ 2 - t < 3 / 2) := by
    refine ⟨fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith [lt_of_le_of_ne ha h1.symm]⟩,
      fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith [lt_of_le_of_ne ha (fun h ↦ h2 (by linarith))]⟩⟩
  simp only [localDefectMedium_apply, zero_add]
  by_cases hm : 1 / 2 ≤ t ∧ t < 3 / 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mp hm) h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (fun h' ↦ hm (hiff.mpr h'))), hper]

/-- Reflection symmetry `S D^R S = D^L` and diagonal equality `D^L_{11} = D^L_{22}` on `(0, 2)` for
`localDefectMedium r R`. -/
theorem localDefectMedium_rightDefectMatrix_symm {r R : ℝ} (hr : 0 < r) (ω : ℝ) :
    helmholtzSymmetryMat * rightDefectMatrix (localDefectMedium r R) ω 0 2 *
        helmholtzSymmetryMat = leftDefectMatrix (localDefectMedium r R) ω 0 2 ∧
      (leftDefectMatrix (localDefectMedium r R) ω 0 2) 0 0 =
        (leftDefectMatrix (localDefectMedium r R) ω 0 2) 1 1 :=
  helmholtzSymmetryMat_mul_rightDefectMatrix_mul_helmholtzSymmetryMat
    (isInvSqLocIntegrable_localDefectMedium r R) ω (by norm_num)
    (localDefectMedium_defect_symm hr)

/-- Exact dispersion characterization (Theorem 1) for localized modes of `localDefectMedium r R`
at nonzero frequency `ω ∉ blochSpectrum (localPeriodicMedium r) 2`. -/
theorem localDefectMedium_localised_mode_iff {r R ω : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hω0 : ω ≠ 0)
    (hω : ω ∉ blochSpectrum (localPeriodicMedium r) 2)
    {lam1 lam2 : ℝ} {v1 v2 : Fin 2 → ℝ}
    (h1 : |lam1| < 1) (h2 : 1 < |lam2|) (hprod : lam1 * lam2 = 1)
    (hv1 : localPointDefectTransferMat r ω *ᵥ v1 = lam1 • v1)
    (hv2 : localPointDefectTransferMat r ω *ᵥ v2 = lam2 • v2)
    (hbasis : v1 0 * v2 1 - v1 1 * v2 0 ≠ 0) :
    (∃ u v : ℝ → ℂ, IsHelmholtzLocalizedSol (localDefectMedium r R) (ω : ℂ) u v) ↔
      let DL := localPointDefectTransferMat R ω
      (-v1 1) * (DL 0 0 * v1 0 + DL 0 1 * (-v1 1)) +
        v1 0 * (DL 1 0 * v1 0 + DL 1 1 * (-v1 1)) = 0 := by
  have hmed := isBoundedDefectMedium_localDefectMedium hr hR
  have hT_eq : helmholtzTransferMatrix (localPeriodicMedium r) ω 0 2 =
      localPointDefectTransferMat r ω :=
    helmholtzTransferMatrix_localPeriodicMedium_cell hr hω0
  have hDL_eq : leftDefectMatrix (localDefectMedium r R) ω 0 2 =
      localPointDefectTransferMat R ω :=
    helmholtzTransferMatrix_localDefectMedium_cell hR hω0
  have hv1' : helmholtzTransferMatrix (localPeriodicMedium r) ω 0 2 *ᵥ v1 = lam1 • v1 := by
    rwa [hT_eq]
  have hv2' : helmholtzTransferMatrix (localPeriodicMedium r) ω 0 2 *ᵥ v2 = lam2 • v2 := by
    rwa [hT_eq]
  refine ⟨fun ⟨u, v, hloc⟩ ↦ ?_, fun hdisp ↦ ?_⟩
  · obtain ⟨_, _, hnec⟩ := thm_localised_necessity hmed hloc
    obtain ⟨_, _, hdisp⟩ := hnec lam1 lam2 v1 v2 h1 h2 hprod hv1' hv2' hbasis
    simpa only [Complex.ofReal_re, hDL_eq] using hdisp
  · obtain ⟨u, v, hloc, _, _⟩ :=
      thm_localised_sufficiency hmed hω h1 hv1' (fun h0 ↦ hbasis (by simp [h0]))
        (by simpa only [Complex.ofReal_re, hDL_eq] using hdisp)
    exact ⟨u, v, hloc⟩

/-- High-frequency homogenisation exponential-envelope bound (Theorem 2) specialized to the
locally perturbed medium `localDefectMedium r R` near a non-degenerate anti-periodic band edge
`ω₀` of `(localPeriodicMedium r, 2)`. -/
theorem localDefectMedium_HFH_envelope {r ω₀ τ_min τ_max M : ℝ}
    (hr : 0 < r) (hω₀ : ω₀ ≠ 0)
    (hT₀_diag : (localPointDefectTransferMat r ω₀) 0 0 = -1)
    (hT₀_edge : (localPointDefectTransferMat r ω₀) 0 1 ≠ 0 ∨
      (localPointDefectTransferMat r ω₀) 1 0 ≠ 0)
    (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ_max) (hM : 0 ≤ M) :
    ∃ ε₀ > 0, ∃ C > 0,
      ∀ {R ε : ℝ} {ω : ℂ} {u v : ℝ → ℂ} {P₀L PL PR : Matrix (Fin 2) (Fin 2) ℝ},
        0 < R → 0 < ε → ε ≤ ε₀ → ω.re ≠ 0 →
        IsHelmholtzLocalizedSol (localDefectMedium r R) ω u v →
        IsGreatest (range fun n : ℤ ↦ ‖u (boundedDefectMesh 0 2 2 n)‖) 1 →
        ε • P₀L = localPointDefectTransferMat R ω₀ - localPointDefectTransferMat r ω₀ →
        τ_min ≤ P₀L 0 0 → P₀L 0 0 ≤ τ_max → (∀ i j, |P₀L i j| ≤ M) →
        ε • PL = localPointDefectTransferMat R ω.re - localPointDefectTransferMat r ω.re →
        ε • PR = helmholtzSymmetryMat * rightDefectMatrix (localDefectMedium r R) ω.re 0 2 *
          helmholtzSymmetryMat - localPointDefectTransferMat r ω.re →
        (∀ i j, |(localPointDefectTransferMat r ω.re) i j -
          (localPointDefectTransferMat r ω₀) i j| ≤ M * ε) →
        (∀ i j, |PL i j - P₀L i j| ≤ M * ε) →
        PR = PL ∧
          (∀ n : ℤ,
            |‖u (boundedDefectMesh 0 2 2 n)‖ -
              Real.exp (-((localPointDefectTransferMat R ω₀) 0 0 -
                (localPointDefectTransferMat r ω₀) 0 0) * |(n : ℝ) - 1 / 2|)| ≤ C * ε) ∧
          ((localPointDefectTransferMat r ω₀) 0 1 ≠ 0 → ∀ n : ℤ,
            ‖u (boundedDefectMesh 0 2 2 n) -
              u 0 * ((-1 : ℂ) ^ n) *
                ((Real.exp (-((localPointDefectTransferMat R ω₀) 0 0 -
                  (localPointDefectTransferMat r ω₀) 0 0) *
                  |(n : ℝ) - 1 / 2|) : ℝ) : ℂ)‖ ≤ C * ε) := by
  have hT₀ : helmholtzTransferMatrix (localPeriodicMedium r) ω₀ 0 2 =
      localPointDefectTransferMat r ω₀ :=
    helmholtzTransferMatrix_localPeriodicMedium_cell hr hω₀
  obtain ⟨ε₀, hε₀, C, hC, hthm⟩ := thm_HFH_envelope
    (hT₀.symm ▸ hT₀_diag) (hT₀.symm ▸ hT₀_edge) hτ_min hτ_le hM
  refine ⟨ε₀, hε₀, C, hC, ?_⟩
  intro R ε ω u v P₀L PL PR hR hε hε_le hω hloc hnorm hP₀L hτ_lb hτ_ub hP₀_bd
    hPL hPR hT_lip hPL_lip
  have hT : helmholtzTransferMatrix (localPeriodicMedium r) ω.re 0 2 =
      localPointDefectTransferMat r ω.re :=
    helmholtzTransferMatrix_localPeriodicMedium_cell hr hω
  have hD₀L : leftDefectMatrix (localDefectMedium r R) ω₀ 0 2 =
      localPointDefectTransferMat R ω₀ :=
    helmholtzTransferMatrix_localDefectMedium_cell hR hω₀
  have hDL : leftDefectMatrix (localDefectMedium r R) ω.re 0 2 =
      localPointDefectTransferMat R ω.re :=
    helmholtzTransferMatrix_localDefectMedium_cell hR hω
  simpa only [hD₀L, hT₀] using hthm hε hε_le
    (isBoundedDefectMedium_localDefectMedium hr hR)
    (localDefectMedium_defect_symm hr) hloc hnorm
    (by rwa [hD₀L, hT₀]) hτ_lb hτ_ub hP₀_bd
    (by rwa [hDL, hT]) (by rwa [hT])
    (fun i j ↦ by simpa only [hT, hT₀] using hT_lip i j) hPL_lip

end LocalDefectExample

/-! ### 2. Dislocated Su–Schrieffer–Heeger Medium -/

section SSHDislocatedExample

/-- The dislocated Su–Schrieffer–Heeger medium `sshDislocatedMedium r d a l`
(`\eqref{eq:c_SSH_dislocated}`) is a bounded defect medium on `(x₀, x₁) = (0, 1 + l)` with
periodic symmetric background `(sshPeriodicMedium r d a, 1)`. -/
theorem isBoundedDefectMedium_sshDislocatedMedium {r d a l : ℝ}
    (hr : 0 < r) (ha : 0 < a) (had : a < d) (hd : d < 1 - a) (hl : 0 < l) :
    IsBoundedDefectMedium (sshDislocatedMedium r d a l) (sshPeriodicMedium r d a) 0 (1 + l) 1 := by
  refine ⟨isPeriodicSymmetricMedium_sshPeriodicMedium hr, by linarith,
    isInvSqLocIntegrable_sshDislocatedMedium r d a l, Eventually.of_forall fun x ↦ ?_,
    fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · simp only [sshDislocatedMedium_apply, sshPeriodicMedium_apply, sshUnitCellSpeed_apply]
    split_ifs
    · exact inv_ne_zero hr.ne'
    · exact one_ne_zero
    · exact one_ne_zero
    · exact inv_ne_zero hr.ne'
    · exact one_ne_zero
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ ?_)
    rw [boundedDefectMesh_of_nonpos hn.le, zero_add]
    have hn_le : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    have hlt : (n : ℝ) * 1 + t < (1 - d + a) / 2 := by linarith [ht.2]
    rw [sshDislocatedMedium_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      mul_one, sshPeriodicMedium_add_int]
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ ?_)
    rw [boundedDefectMesh_of_pos hn]
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [sshDislocatedMedium_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith [ht.1]),
      ite_eq_right_iff.mpr (fun h ↦ by linarith [ht.1]),
      show 1 + l + ((n : ℝ) - 1) * 1 + t - l = (n : ℝ) + t by ring, sshPeriodicMedium_add_int]

/-- Almost-everywhere reflection symmetry of `sshDislocatedMedium r d a l` across `(0, 1 + l)`. -/
theorem sshDislocatedMedium_defect_symm {r d a l : ℝ}
    (ha : 0 < a) (had : a < d) (hd : d < 1 - a) (hl : 0 < l) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (1 + l - 0)),
      (sshDislocatedMedium r d a l (0 + t))⁻¹ ^ 2 =
        (sshDislocatedMedium r d a l (1 + l - t))⁻¹ ^ 2 := by
  rw [sub_zero]
  have hne1 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (1 + l)), t ≠ (1 - d - a) / 2 :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))
  have hne2 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (1 + l)), t ≠ (1 - d + a) / 2 :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))
  have hne3 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (1 + l)), t ≠ (1 + d - a) / 2 + l :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))
  have hne4 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (1 + l)), t ≠ (1 + d + a) / 2 + l :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hne1, hne2, hne3, hne4] with
    t ht h1 h2 h3 h4
  have hsym : sshDislocatedMedium r d a l t = sshDislocatedMedium r d a l (1 + l - t) := by
    simp only [sshDislocatedMedium_apply]
    by_cases ha1 : t < (1 - d + a) / 2
    · have hb1 : ¬ (1 + l - t < (1 - d + a) / 2) := by linarith
      have hb2 : ¬ (1 + l - t < (1 + d - a) / 2 + l) := by
        linarith [lt_of_le_of_ne (le_of_not_gt (fun h ↦ by linarith)) h2]
      have hfl_t : ⌊t⌋ = 0 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith [ht.1], by norm_num; linarith⟩
      have hfl_s : ⌊1 - t⌋ = 0 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith [ht.1]⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha1 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hb1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hb2),
        show 1 + l - t - l = 1 - t by ring]
      simp only [sshPeriodicMedium_apply, hfl_t, hfl_s, Int.cast_zero, sub_zero]
      exact (sshUnitCellSpeed_one_sub (r := r) h1 h2
        (fun h ↦ by linarith) (fun h ↦ by linarith)).symm
    · by_cases ha2 : t < (1 + d - a) / 2 + l
      · have hb1 : ¬ (1 + l - t < (1 - d + a) / 2) := by linarith
        have hb2 : 1 + l - t < (1 + d - a) / 2 + l := by
          linarith [lt_of_le_of_ne (le_of_not_gt ha1) (Ne.symm h2)]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha1),
          ite_eq_left_iff.mpr (fun h ↦ absurd ha2 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hb1),
          ite_eq_left_iff.mpr (fun h ↦ absurd hb2 h)]
      · have htl : (1 + d - a) / 2 + l < t :=
          lt_of_le_of_ne (le_of_not_gt ha2) (Ne.symm h3)
        have hb1 : 1 + l - t < (1 - d + a) / 2 := by linarith
        have hfl_t : ⌊t - l⌋ = 0 :=
          Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith [ht.2]⟩
        have hfl_s : ⌊1 - (t - l)⌋ = 0 :=
          Int.floor_eq_iff.mpr ⟨by norm_num; linarith [ht.2], by norm_num; linarith⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h ha2),
          ite_eq_left_iff.mpr (fun h ↦ absurd hb1 h),
          show 1 + l - t = 1 - (t - l) by ring]
        simp only [sshPeriodicMedium_apply, hfl_t, hfl_s, Int.cast_zero, sub_zero]
        exact (sshUnitCellSpeed_one_sub (r := r) (d := d) (a := a) (t := t - l)
          (fun h ↦ by linarith) (fun h ↦ by linarith)
          (fun h ↦ h3 (by linarith)) (fun h ↦ h4 (by linarith))).symm
  simp only [zero_add, hsym]

/-- Reflection symmetry `S D^R S = D^L` and diagonal equality `D^L_{11} = D^L_{22}` on `(0, 1 + l)`
for `sshDislocatedMedium r d a l`. -/
theorem sshDislocatedMedium_rightDefectMatrix_symm {r d a l : ℝ}
    (ha : 0 < a) (had : a < d) (hd : d < 1 - a) (hl : 0 < l) (ω : ℝ) :
    helmholtzSymmetryMat * rightDefectMatrix (sshDislocatedMedium r d a l) ω 0 (1 + l) *
        helmholtzSymmetryMat = leftDefectMatrix (sshDislocatedMedium r d a l) ω 0 (1 + l) ∧
      (leftDefectMatrix (sshDislocatedMedium r d a l) ω 0 (1 + l)) 0 0 =
        (leftDefectMatrix (sshDislocatedMedium r d a l) ω 0 (1 + l)) 1 1 :=
  helmholtzSymmetryMat_mul_rightDefectMatrix_mul_helmholtzSymmetryMat
    (isInvSqLocIntegrable_sshDislocatedMedium r d a l) ω (by linarith)
    (sshDislocatedMedium_defect_symm ha had hd hl)

/-- Exact dispersion characterization (Theorem 1) for localized modes of
`sshDislocatedMedium r d a l` at nonzero frequency
`ω ∉ blochSpectrum (sshPeriodicMedium r d a) 1`. -/
theorem sshDislocatedMedium_localised_mode_iff {r d a l ω : ℝ}
    (hr : 0 < r) (ha : 0 < a) (had : a < d) (hd : d < 1 - a) (hl : 0 < l) (hω0 : ω ≠ 0)
    (hω : ω ∉ blochSpectrum (sshPeriodicMedium r d a) 1)
    {lam1 lam2 : ℝ} {v1 v2 : Fin 2 → ℝ}
    (h1 : |lam1| < 1) (h2 : 1 < |lam2|) (hprod : lam1 * lam2 = 1)
    (hv1 : sshTransferMat r d a ω *ᵥ v1 = lam1 • v1)
    (hv2 : sshTransferMat r d a ω *ᵥ v2 = lam2 • v2)
    (hbasis : v1 0 * v2 1 - v1 1 * v2 0 ≠ 0) :
    (∃ u v : ℝ → ℂ, IsHelmholtzLocalizedSol (sshDislocatedMedium r d a l) (ω : ℂ) u v) ↔
      let DL := piecewiseConstTransferMat 1 ((1 - d - a) / 2) ω *
        piecewiseConstTransferMat r a ω * piecewiseConstTransferMat 1 (d - a + l) ω *
        piecewiseConstTransferMat r a ω * piecewiseConstTransferMat 1 ((1 - d - a) / 2) ω
      (-v1 1) * (DL 0 0 * v1 0 + DL 0 1 * (-v1 1)) +
        v1 0 * (DL 1 0 * v1 0 + DL 1 1 * (-v1 1)) = 0 := by
  have hmed := isBoundedDefectMedium_sshDislocatedMedium hr ha had hd hl
  have hT_eq : helmholtzTransferMatrix (sshPeriodicMedium r d a) ω 0 1 = sshTransferMat r d a ω :=
    helmholtzTransferMatrix_sshPeriodicMedium_cell hr ha had hd hω0
  have hDL_eq : leftDefectMatrix (sshDislocatedMedium r d a l) ω 0 (1 + l) =
      piecewiseConstTransferMat 1 ((1 - d - a) / 2) ω *
        piecewiseConstTransferMat r a ω * piecewiseConstTransferMat 1 (d - a + l) ω *
        piecewiseConstTransferMat r a ω * piecewiseConstTransferMat 1 ((1 - d - a) / 2) ω :=
    helmholtzTransferMatrix_sshDislocatedMedium_defect hr ha had hd hl.le hω0
  have hv1' : helmholtzTransferMatrix (sshPeriodicMedium r d a) ω 0 1 *ᵥ v1 = lam1 • v1 := by
    rwa [hT_eq]
  have hv2' : helmholtzTransferMatrix (sshPeriodicMedium r d a) ω 0 1 *ᵥ v2 = lam2 • v2 := by
    rwa [hT_eq]
  refine ⟨fun ⟨u, v, hloc⟩ ↦ ?_, fun hdisp ↦ ?_⟩
  · obtain ⟨_, _, hnec⟩ := thm_localised_necessity hmed hloc
    obtain ⟨_, _, hdisp⟩ := hnec lam1 lam2 v1 v2 h1 h2 hprod hv1' hv2' hbasis
    simpa only [Complex.ofReal_re, hDL_eq] using hdisp
  · obtain ⟨u, v, hloc, _, _⟩ :=
      thm_localised_sufficiency hmed hω h1 hv1' (fun h0 ↦ hbasis (by simp [h0]))
        (by simpa only [Complex.ofReal_re, hDL_eq] using hdisp)
    exact ⟨u, v, hloc⟩

/-- High-frequency homogenisation exponential-envelope bound (Theorem 2) specialized to the
dislocated Su–Schrieffer–Heeger medium `sshDislocatedMedium r d a l` near a non-degenerate
anti-periodic band edge `ω₀` of `(sshPeriodicMedium r d a, 1)`. -/
theorem sshDislocatedMedium_HFH_envelope {r d a ω₀ τ_min τ_max M : ℝ}
    (hr : 0 < r) (ha : 0 < a) (had : a < d) (hd : d < 1 - a) (hω₀ : ω₀ ≠ 0)
    (hT₀_diag : (sshTransferMat r d a ω₀) 0 0 = -1)
    (hT₀_edge : (sshTransferMat r d a ω₀) 0 1 ≠ 0 ∨ (sshTransferMat r d a ω₀) 1 0 ≠ 0)
    (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ_max) (hM : 0 ≤ M) :
    ∃ ε₀ > 0, ∃ C > 0,
      ∀ {l ε : ℝ} {ω : ℂ} {u v : ℝ → ℂ} {P₀L PL PR : Matrix (Fin 2) (Fin 2) ℝ},
        0 < l → 0 < ε → ε ≤ ε₀ → ω.re ≠ 0 →
        IsHelmholtzLocalizedSol (sshDislocatedMedium r d a l) ω u v →
        IsGreatest (range fun n : ℤ ↦ ‖u (boundedDefectMesh 0 (1 + l) 1 n)‖) 1 →
        ε • P₀L = leftDefectMatrix (sshDislocatedMedium r d a l) ω₀ 0 (1 + l) -
          sshTransferMat r d a ω₀ →
        τ_min ≤ P₀L 0 0 → P₀L 0 0 ≤ τ_max → (∀ i j, |P₀L i j| ≤ M) →
        ε • PL = leftDefectMatrix (sshDislocatedMedium r d a l) ω.re 0 (1 + l) -
          sshTransferMat r d a ω.re →
        ε • PR = helmholtzSymmetryMat *
          rightDefectMatrix (sshDislocatedMedium r d a l) ω.re 0 (1 + l) *
          helmholtzSymmetryMat - sshTransferMat r d a ω.re →
        (∀ i j, |(sshTransferMat r d a ω.re) i j -
          (sshTransferMat r d a ω₀) i j| ≤ M * ε) →
        (∀ i j, |PL i j - P₀L i j| ≤ M * ε) →
        PR = PL ∧
          (∀ n : ℤ,
            |‖u (boundedDefectMesh 0 (1 + l) 1 n)‖ -
              Real.exp (-((leftDefectMatrix (sshDislocatedMedium r d a l) ω₀ 0 (1 + l)) 0 0 -
                (sshTransferMat r d a ω₀) 0 0) * |(n : ℝ) - 1 / 2|)| ≤ C * ε) ∧
          ((sshTransferMat r d a ω₀) 0 1 ≠ 0 → ∀ n : ℤ,
            ‖u (boundedDefectMesh 0 (1 + l) 1 n) -
              u 0 * ((-1 : ℂ) ^ n) *
                ((Real.exp (-((leftDefectMatrix (sshDislocatedMedium r d a l) ω₀ 0 (1 + l)) 0 0 -
                  (sshTransferMat r d a ω₀) 0 0) *
                  |(n : ℝ) - 1 / 2|) : ℝ) : ℂ)‖ ≤ C * ε) := by
  have hT₀ : helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₀ 0 1 = sshTransferMat r d a ω₀ :=
    helmholtzTransferMatrix_sshPeriodicMedium_cell hr ha had hd hω₀
  obtain ⟨ε₀, hε₀, C, hC, hthm⟩ := thm_HFH_envelope
    (hT₀.symm ▸ hT₀_diag) (hT₀.symm ▸ hT₀_edge) hτ_min hτ_le hM
  refine ⟨ε₀, hε₀, C, hC, ?_⟩
  intro l ε ω u v P₀L PL PR hl hε hε_le hω hloc hnorm hP₀L hτ_lb hτ_ub hP₀_bd
    hPL hPR hT_lip hPL_lip
  have hT : helmholtzTransferMatrix (sshPeriodicMedium r d a) ω.re 0 1 =
      sshTransferMat r d a ω.re :=
    helmholtzTransferMatrix_sshPeriodicMedium_cell hr ha had hd hω
  simpa only [hT₀] using hthm hε hε_le
    (isBoundedDefectMedium_sshDislocatedMedium hr ha had hd hl)
    (sshDislocatedMedium_defect_symm ha had hd hl) hloc hnorm
    (by rwa [hT₀]) hτ_lb hτ_ub hP₀_bd
    (by rwa [hT]) (by rwa [hT])
    (fun i j ↦ by simpa only [hT, hT₀] using hT_lip i j) hPL_lip

end SSHDislocatedExample

/-! ### 3. Semi-Infinite Su–Schrieffer–Heeger Interface Medium -/

section SSHInterfaceExample

/-- The semi-infinite Su–Schrieffer–Heeger interface medium `sshInterfaceMedium r a eps`
(`\eqref{eq:c_SSH_interface}`) joins `(sshPeriodicMedium r (1/2 - eps) a, 1)` on `x < 0` and
`(sshPeriodicMedium r (1/2 + eps) a, 1)` on `x ≥ 0`. -/
theorem isSemiInfiniteDefectMedium_sshInterfaceMedium {r a eps : ℝ} (hr : 0 < r) :
    IsSemiInfiniteDefectMedium (sshInterfaceMedium r a eps)
      (sshPeriodicMedium r (1 / 2 - eps) a) (sshPeriodicMedium r (1 / 2 + eps) a) 0 1 := by
  refine ⟨isPeriodicSymmetricMedium_sshPeriodicMedium hr,
    isPeriodicSymmetricMedium_sshPeriodicMedium hr,
    isInvSqLocIntegrable_sshInterfaceMedium r a eps, Eventually.of_forall fun x ↦ ?_,
    fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · simp only [sshInterfaceMedium_apply, sshPeriodicMedium_apply, sshUnitCellSpeed_apply]
    split_ifs
    · exact inv_ne_zero hr.ne'
    · exact one_ne_zero
    · exact inv_ne_zero hr.ne'
    · exact one_ne_zero
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ ?_)
    rw [semiInfiniteMesh_def, zero_add]
    have hn_le : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    have hlt : (n : ℝ) * 1 + t < 0 := by linarith [ht.2]
    rw [sshInterfaceMedium_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      mul_one, sshPeriodicMedium_add_int]
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ ?_)
    rw [semiInfiniteMesh_def, zero_add]
    have hn_ge : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hge : 0 ≤ (n : ℝ) * 1 + t := by linarith [ht.1]
    rw [sshInterfaceMedium_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hge)),
      mul_one, sshPeriodicMedium_add_int]

/-- Exact dispersion characterization (Theorem 3) for localized interface modes of
`sshInterfaceMedium r a eps` at nonzero frequency `ω` outside both Bloch spectra. -/
theorem sshInterfaceMedium_localised_mode_iff {r a eps ω : ℝ}
    (hr : 0 < r) (ha : 0 < a) (heps : |eps| < 1 / 2 - a) (hω0 : ω ≠ 0)
    (hωA : ω ∉ blochSpectrum (sshPeriodicMedium r (1 / 2 - eps) a) 1)
    {lam1A lam2A : ℝ} {v1A v2A : Fin 2 → ℝ} (h1A : |lam1A| < 1) (h2A : 1 < |lam2A|)
    (hv1A : sshInterfaceTA r a eps ω *ᵥ v1A = lam1A • v1A)
    (hv2A : sshInterfaceTA r a eps ω *ᵥ v2A = lam2A • v2A)
    (hdetA : v1A 0 * v2A 1 - v1A 1 * v2A 0 ≠ 0)
    {lam1B lam2B : ℝ} {v1B v2B : Fin 2 → ℝ} (h1B : |lam1B| < 1) (h2B : 1 < |lam2B|)
    (hv1B : sshInterfaceTB r a eps ω *ᵥ v1B = lam1B • v1B)
    (hv2B : sshInterfaceTB r a eps ω *ᵥ v2B = lam2B • v2B)
    (hdetB : v1B 0 * v2B 1 - v1B 1 * v2B 0 ≠ 0) :
    (∃ u v : ℝ → ℂ, IsHelmholtzLocalizedSol (sshInterfaceMedium r a eps) (ω : ℂ) u v) ↔
      v1A 1 * v1B 0 + v1A 0 * v1B 1 = 0 := by
  obtain ⟨hneg, hpos⟩ := abs_lt.mp heps
  obtain ⟨cA, hcA⟩ : ∃ f, f = sshPeriodicMedium r (1 / 2 - eps) a := ⟨_, rfl⟩
  obtain ⟨cB, hcB⟩ : ∃ f, f = sshPeriodicMedium r (1 / 2 + eps) a := ⟨_, rfl⟩
  have hωA' : ω ∉ blochSpectrum cA 1 := hcA.symm ▸ hωA
  have hmed : IsSemiInfiniteDefectMedium (sshInterfaceMedium r a eps) cA cB 0 1 := by
    rw [hcA, hcB]; exact isSemiInfiniteDefectMedium_sshInterfaceMedium hr
  have hTA_eq : helmholtzTransferMatrix cA ω 0 1 = sshInterfaceTA r a eps ω := by
    rw [hcA, helmholtzTransferMatrix_sshPeriodicMedium_cell hr ha (by linarith) (by linarith) hω0,
      sshInterfaceTA_eq_sshTransferMat]
  have hTB_eq : helmholtzTransferMatrix cB ω 0 1 = sshInterfaceTB r a eps ω := by
    rw [hcB, helmholtzTransferMatrix_sshPeriodicMedium_cell hr ha (by linarith) (by linarith) hω0,
      sshInterfaceTB_eq_sshTransferMat]
  have hv1A' : helmholtzTransferMatrix cA (ω : ℂ).re 0 1 *ᵥ v1A = lam1A • v1A := by
    rw [Complex.ofReal_re, hTA_eq]; exact hv1A
  have hv2A' : helmholtzTransferMatrix cA (ω : ℂ).re 0 1 *ᵥ v2A = lam2A • v2A := by
    rw [Complex.ofReal_re, hTA_eq]; exact hv2A
  have hv1B' : helmholtzTransferMatrix cB (ω : ℂ).re 0 1 *ᵥ v1B = lam1B • v1B := by
    rw [Complex.ofReal_re, hTB_eq]; exact hv1B
  have hv2B' : helmholtzTransferMatrix cB (ω : ℂ).re 0 1 *ᵥ v2B = lam2B • v2B := by
    rw [Complex.ofReal_re, hTB_eq]; exact hv2B
  refine ⟨fun ⟨u, v, hloc⟩ ↦ ?_, fun hdisp ↦ ?_⟩
  · exact (thm_localised_half_necessity hmed hloc h1A h2A hv1A' hv2A' hdetA
      h1B h2B hv1B' hv2B' hdetB).2
  · obtain ⟨u, v, hsol, hu0, hv0⟩ :=
      exists_isHelmholtzSol_ivp hmed.2.2.1 (ω : ℂ) 0 (v1B 0 : ℂ) (v1B 1 : ℂ)
    have hv1A_ne : v1A ≠ 0 := fun h0 ↦ hdetA (by simp [h0])
    have hv1B_ne : v1B ≠ 0 := fun h0 ↦ hdetB (by simp [h0])
    exact ⟨u, v, thm_localised_half_sufficiency hmed hωA' h1A hv1A_ne
      (by simpa only [Complex.ofReal_re] using hv1A') h1B
      (by simpa only [Complex.ofReal_re] using hv1B') hv1B_ne hdisp hsol hu0 hv0⟩

/-- High-frequency homogenisation exponential-envelope bound (Theorem 4 + Lemma 6) specialized to
`sshInterfaceMedium r a eps`: Lemma 6 (`sshInterface_P_diag_eq_zero`) discharges `P 0 0 = 0`
automatically, yielding `0 < P 0 1 * P 1 0`, the uniform `O(ε²)` envelope bound, and the signed
`(-1)^n` standing-wave bound in the anti-periodic band gap
`(sshInterfaceTA r a eps ω.re) 0 0 < 0`. -/
theorem sshInterfaceMedium_HFH_envelope_half {r a eps : ℝ}
    {P : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℂ} {u v : ℝ → ℂ}
    (hr : 0 < r) (ha : 0 < a) (heps0 : 0 < eps) (heps : eps < 1 / 2 - a) (hω0 : ω.re ≠ 0)
    (hloc : IsHelmholtzLocalizedSol (sshInterfaceMedium r a eps) ω u v)
    (hnorm : IsGreatest (range fun n : ℤ ↦ ‖u (semiInfiniteMesh 0 1 n)‖) 1)
    (hP : eps • P = sshInterfaceTB r a eps ω.re - sshInterfaceTA r a eps ω.re) :
    0 < P 0 1 * P 1 0 ∧
      (∀ n : ℤ,
        |‖u (semiInfiniteMesh 0 1 n)‖ -
          Real.exp (-(1 / 2) * Real.sqrt
            (((sshInterfaceTB r a eps ω.re) 0 1 - (sshInterfaceTA r a eps ω.re) 0 1) *
              ((sshInterfaceTB r a eps ω.re) 1 0 - (sshInterfaceTA r a eps ω.re) 1 0)) *
            |(n : ℝ)|)| ≤ ((P 0 1 * P 1 0) / 12) * eps ^ 2) ∧
      ((sshInterfaceTA r a eps ω.re) 0 0 < 0 → ∀ n : ℤ,
        ‖u (semiInfiniteMesh 0 1 n) -
          u 0 * ((-1 : ℂ) ^ n) *
            ((Real.exp (-(1 / 2) * Real.sqrt
              (((sshInterfaceTB r a eps ω.re) 0 1 - (sshInterfaceTA r a eps ω.re) 0 1) *
                ((sshInterfaceTB r a eps ω.re) 1 0 - (sshInterfaceTA r a eps ω.re) 1 0)) *
              |(n : ℝ)|) : ℝ) : ℂ)‖ ≤ ((P 0 1 * P 1 0) / 12) * eps ^ 2) := by
  have hmed := isSemiInfiniteDefectMedium_sshInterfaceMedium (a := a) (eps := eps) hr
  have hTA : helmholtzTransferMatrix (sshPeriodicMedium r (1 / 2 - eps) a) ω.re 0 1 =
      sshInterfaceTA r a eps ω.re := by
    rw [helmholtzTransferMatrix_sshPeriodicMedium_cell hr ha (by linarith) (by linarith) hω0,
      sshInterfaceTA_eq_sshTransferMat]
  have hTB : helmholtzTransferMatrix (sshPeriodicMedium r (1 / 2 + eps) a) ω.re 0 1 =
      sshInterfaceTB r a eps ω.re := by
    rw [helmholtzTransferMatrix_sshPeriodicMedium_cell hr ha (by linarith) (by linarith) hω0,
      sshInterfaceTB_eq_sshTransferMat]
  have hdiag : P 0 0 = 0 := (sshInterface_P_diag_eq_zero heps0.ne' hP).1
  simpa only [hTA, hTB] using
    thm_HFH_envelope_half hmed hloc hnorm heps0 (by rwa [hTA, hTB]) hdiag

end SSHInterfaceExample

/-! ### 4. Two-Defect Rainbow Filtering Medium -/

section RainbowExample

/-- Double-defect local perturbation medium inserting defects `R₁⁻¹` on
`[1/2, 3/2)` and `R₂⁻¹` on `[2 (N + 1) + 1/2, 2 (N + 1) + 3/2)` separated by `N` unit cells of
`localPeriodicMedium r`. -/
@[expose] noncomputable def rainbowLocalDoubleDefectMedium (r R₁ R₂ : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  if 1 / 2 ≤ x ∧ x < 3 / 2 then R₁⁻¹
  else if 2 * ((N + 1 : ℕ) : ℝ) + 1 / 2 ≤ x ∧ x < 2 * ((N + 1 : ℕ) : ℝ) + 3 / 2 then R₂⁻¹
  else localPeriodicMedium r x

theorem isInvSqLocIntegrable_rainbowLocalDoubleDefectMedium (r R₁ R₂ : ℝ) (N : ℕ) :
    IsInvSqLocIntegrable (rainbowLocalDoubleDefectMedium r R₁ R₂ N) := by
  intro a b _
  have hm_fl : Measurable fun x : ℝ ↦ x - 2 * (⌊(x + 1 / 2) / 2⌋ : ℝ) :=
    measurable_id.sub (measurable_const.mul (measurable_from_top.comp
      (Int.floor_mono.measurable.comp ((measurable_id.add measurable_const).div_const 2))))
  have hm_per : Measurable (localPeriodicMedium r) :=
    Measurable.ite (measurableSet_lt hm_fl measurable_const) measurable_const measurable_const
  have hm : Measurable (rainbowLocalDoubleDefectMedium r R₁ R₂ N) :=
    Measurable.ite (measurableSet_Ici.inter measurableSet_Iio) measurable_const
      (Measurable.ite (measurableSet_Ici.inter measurableSet_Iio) measurable_const hm_per)
  let M : ℝ := max (max (r ^ 2) (R₁ ^ 2)) (max (R₂ ^ 2) 1)
  have hint : IntegrableOn (fun x ↦ (rainbowLocalDoubleDefectMedium r R₁ R₂ N x)⁻¹ ^ 2)
      (Icc a b) volume := by
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M)).mono'
      (hm.inv.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [rainbowLocalDoubleDefectMedium, localPeriodicMedium_apply]
    split_ifs <;> simp [M, le_max_of_le_left, le_max_of_le_right]
  exact ⟨hint.aestronglyMeasurable, hint⟩

/-- Exact composite transfer matrix `D₂ * T^N * D₁` across `[0, 2 (N + 2)]` for
`rainbowLocalDoubleDefectMedium r R₁ R₂ N`. -/
theorem helmholtzTransferMatrix_rainbowLocalDoubleDefectMedium {r R₁ R₂ ω : ℝ}
    (hr : 0 < r) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hω : ω ≠ 0) (N : ℕ) :
    helmholtzTransferMatrix (rainbowLocalDoubleDefectMedium r R₁ R₂ N) ω 0
        (2 * ((N + 2 : ℕ) : ℝ)) =
      rainbowDoubleDefectTransferMat (localPointDefectTransferMat r ω)
        (localPointDefectTransferMat R₁ ω) (localPointDefectTransferMat R₂ ω) N := by
  have hc := isInvSqLocIntegrable_rainbowLocalDoubleDefectMedium r R₁ R₂ N
  have hmed := isPeriodicSymmetricMedium_localPeriodicMedium hr
  have hcomp := helmholtzTransferMatrix_doubleDefect (ω := ω) hc hmed N (x₀ := 0) (fun k hk ↦ by
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦ ?_)
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ k + 1)
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    have hgt1 : 3 / 2 < 0 + ((k + 1 : ℕ) : ℝ) * 2 + t := by push_cast; linarith [ht.1]
    have hlt2 : 0 + ((k + 1 : ℕ) : ℝ) * 2 + t < 2 * ((N + 1 : ℕ) : ℝ) + 1 / 2 := by
      push_cast at *; linarith [ht.2]
    have heq : rainbowLocalDoubleDefectMedium r R₁ R₂ N (0 + ((k + 1 : ℕ) : ℝ) * 2 + t) =
        localPeriodicMedium r t := by
      simp only [rainbowLocalDoubleDefectMedium, show ¬ (0 + ((k + 1 : ℕ) : ℝ) * 2 + t < 3 / 2)
        by linarith, and_false, ↓reduceIte, show ¬ (2 * ((N + 1 : ℕ) : ℝ) + 1 / 2 ≤
        0 + ((k + 1 : ℕ) : ℝ) * 2 + t) by linarith, false_and]
      rw [show 0 + ((k + 1 : ℕ) : ℝ) * 2 + t = ((k + 1 : ℕ) : ℤ) * 2 + t by push_cast; ring,
        localPeriodicMedium_add_two_int]
    rw [heq])
  have hT : helmholtzTransferMatrix (localPeriodicMedium r) ω 0 2 =
      localPointDefectTransferMat r ω :=
    helmholtzTransferMatrix_localPeriodicMedium_cell hr hω
  have hD₁ : helmholtzTransferMatrix (rainbowLocalDoubleDefectMedium r R₁ R₂ N) ω 0 (0 + 2) =
      localPointDefectTransferMat R₁ ω := by
    rw [zero_add, ← helmholtzTransferMatrix_localDefectMedium_cell (r := r) hR₁ hω]
    refine helmholtzTransferMatrix_congr_ae hc (isInvSqLocIntegrable_localDefectMedium r R₁)
      ω 0 2 ?_
    rw [min_eq_left (by norm_num), max_eq_right (by norm_num)]
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦ ?_)
    have hlt : ¬ (2 * ((N + 1 : ℕ) : ℝ) + 1 / 2 ≤ t ∧
        t < 2 * ((N + 1 : ℕ) : ℝ) + 3 / 2) := by
      intro ⟨h1, _⟩; push_cast at h1; linarith [ht.2, show (0 : ℝ) ≤ N by positivity]
    simp only [rainbowLocalDoubleDefectMedium, localDefectMedium_apply, hlt, ↓reduceIte]
  have hD₂ : helmholtzTransferMatrix (rainbowLocalDoubleDefectMedium r R₁ R₂ N) ω
      (0 + ((N + 1 : ℕ) : ℝ) * 2) (0 + ((N + 2 : ℕ) : ℝ) * 2) =
      localPointDefectTransferMat R₂ ω := by
    have hsh := helmholtzTransferMatrix_shift hc (isInvSqLocIntegrable_localDefectMedium r R₂) ω
      (a := 0) (b := 2) (2 * ((N + 1 : ℕ) : ℝ)) (by norm_num) (by
        refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦ ?_)
        have hgt : 3 / 2 < t + 2 * ((N + 1 : ℕ) : ℝ) := by
          push_cast; linarith [ht.1, show (0 : ℝ) ≤ N by positivity]
        have hiff : (2 * ((N + 1 : ℕ) : ℝ) + 1 / 2 ≤ t + 2 * ((N + 1 : ℕ) : ℝ) ∧
            t + 2 * ((N + 1 : ℕ) : ℝ) < 2 * ((N + 1 : ℕ) : ℝ) + 3 / 2) ↔
            (1 / 2 ≤ t ∧ t < 3 / 2) := by
          constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        have hper :
            localPeriodicMedium r (t + 2 * ((N + 1 : ℕ) : ℝ)) = localPeriodicMedium r t := by
          rw [show t + 2 * ((N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℤ) * 2 + t by push_cast; ring,
            localPeriodicMedium_add_two_int]
        have heq : rainbowLocalDoubleDefectMedium r R₁ R₂ N (t + 2 * ((N + 1 : ℕ) : ℝ)) =
            localDefectMedium r R₂ t := by
          simp only [rainbowLocalDoubleDefectMedium, localDefectMedium_apply,
            show ¬ (t + 2 * ((N + 1 : ℕ) : ℝ) < 3 / 2) by linarith, and_false, ↓reduceIte, hper]
          by_cases hm : 1 / 2 ≤ t ∧ t < 3 / 2
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hm) h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (fun h' ↦ hm (hiff.mp h'))),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
        rw [heq])
    rw [zero_add, show 2 + 2 * ((N + 1 : ℕ) : ℝ) = 2 * ((N + 2 : ℕ) : ℝ) by push_cast; ring,
      helmholtzTransferMatrix_localDefectMedium_cell hR₂ hω] at hsh
    rw [show 0 + ((N + 1 : ℕ) : ℝ) * 2 = 2 * ((N + 1 : ℕ) : ℝ) by ring,
      show 0 + ((N + 2 : ℕ) : ℝ) * 2 = 2 * ((N + 2 : ℕ) : ℝ) by ring]
    exact hsh
  rw [hT, hD₁, hD₂, show 0 + ((N + 2 : ℕ) : ℝ) * 2 = 2 * ((N + 2 : ℕ) : ℝ) by ring] at hcomp
  exact hcomp.symm

end RainbowExample

/-! ### 5. Joint Non-Vacuity on Physical Parameter Regimes -/

section NonVacuity

/-- Concrete intended-domain non-vacuity witness showing that `IsBoundedDefectMedium`,
`IsSemiInfiniteDefectMedium`, and `rainbowLocalDoubleDefectMedium` are jointly inhabited on
non-degenerate physical parameters (`r = 10`, `R = 11`, `d = 1/4`, `a = 1/10`, `l = 1/10`,
`ε = 1/20`, `N = 10`). -/
theorem exists_nonvacuous_defect_media :
    IsBoundedDefectMedium (localDefectMedium 10 11) (localPeriodicMedium 10) 0 2 2 ∧
      IsBoundedDefectMedium (sshDislocatedMedium 10 (1 / 4) (1 / 10) (1 / 10))
        (sshPeriodicMedium 10 (1 / 4) (1 / 10)) 0 (1 + 1 / 10) 1 ∧
      IsSemiInfiniteDefectMedium (sshInterfaceMedium 10 (1 / 10) (1 / 20))
        (sshPeriodicMedium 10 (1 / 2 - 1 / 20) (1 / 10))
        (sshPeriodicMedium 10 (1 / 2 + 1 / 20) (1 / 10)) 0 1 ∧
      IsInvSqLocIntegrable (rainbowLocalDoubleDefectMedium 10 11 7 10) :=
  ⟨isBoundedDefectMedium_localDefectMedium (by norm_num) (by norm_num),
    isBoundedDefectMedium_sshDislocatedMedium (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    isSemiInfiniteDefectMedium_sshInterfaceMedium (by norm_num),
    isInvSqLocIntegrable_rainbowLocalDoubleDefectMedium 10 11 7 10⟩

private lemma isHelmholtzLocalizedSol_smul {c : ℝ → ℝ} {ω : ℂ} {u v : ℝ → ℂ} {α : ℂ}
    (hα : α ≠ 0) (hloc : IsHelmholtzLocalizedSol c ω u v) :
    IsHelmholtzLocalizedSol c ω (fun t ↦ α * u t) (fun t ↦ α * v t) := by
  refine ⟨fun a b hab ↦ (hloc.1 a b hab).smul α, ?_,
    by simpa only [mul_zero] using hloc.2.2.1.const_mul α,
    by simpa only [mul_zero] using hloc.2.2.2.1.const_mul α,
    by simpa only [mul_zero] using hloc.2.2.2.2.1.const_mul α,
    by simpa only [mul_zero] using hloc.2.2.2.2.2.const_mul α⟩
  obtain ⟨x, hx⟩ := hloc.2.1
  exact ⟨x, hx.imp (mul_ne_zero hα) (mul_ne_zero hα)⟩

private lemma finTwo_ext_ex {α : Type*} {x y : Fin 2 → α} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i; fin_cases i <;> assumption

/-- Concrete normalized localized eigenmode of `localDefectMedium 5 2` at `ω = π / 2`:
`T = [[-13/5, -24/(5π)], [-6π/5, -13/5]]` has decaying eigenvalue `λ₁ = -1/5`, `D^L` swaps phase
across `[0, 2]`, and the normalized solution satisfies `max_n ‖u(x_n)‖ = 1` and `u(2) = -u(0)`
(witnessing the anti-periodic `(-1)^n` standing wave). -/
theorem exists_nonvacuous_localDefect_localized_mode :
    ∃ u v : ℝ → ℂ,
      IsHelmholtzLocalizedSol (localDefectMedium 5 2) ((Real.pi / 2 : ℝ) : ℂ) u v ∧
        IsGreatest (range fun n : ℤ ↦ ‖u (boundedDefectMesh 0 2 2 n)‖) 1 ∧
        u 2 = -u 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  set ω : ℝ := Real.pi / 2
  have hω0 : ω ≠ 0 := div_ne_zero hpi two_ne_zero
  have h5ω : 5 * ω = Real.pi / 2 + (1 : ℕ) * (2 * Real.pi) := by simp [ω]; ring
  have h2ω : 2 * ω = Real.pi := by simp [ω]; ring
  have hsin5 : Real.sin (5 * ω) = 1 := by
    rw [h5ω, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hcos5 : Real.cos (5 * ω) = 0 := by
    rw [h5ω, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
  have hsin2 : Real.sin (2 * ω) = 0 := by rw [h2ω, Real.sin_pi]
  have hcos2 : Real.cos (2 * ω) = -1 := by rw [h2ω, Real.cos_pi]
  obtain ⟨hT00, hT01, hT10, hT11⟩ :=
    localDefect_transferMatrix_entries (r := 5) (by norm_num) hω0
  dsimp only [ω] at hT00 hT01 hT10 hT11
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, hcos5, hsin5] at hT00 hT01 hT10 hT11
  obtain ⟨hD00, hD01, hD10, hD11⟩ :=
    localDefect_transferMatrix_entries (r := 2) (by norm_num) hω0
  dsimp only [ω] at hD00 hD01 hD10 hD11
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, hcos2, hsin2] at hD00 hD01 hD10 hD11
  set T := localPointDefectTransferMat 5 ω
  set DL := localPointDefectTransferMat 2 ω
  have eT00 : T 0 0 = -13 / 5 := by linear_combination hT00
  have eT11 : T 1 1 = -13 / 5 := by linear_combination hT11
  have eT01 : T 0 1 = -24 / (5 * Real.pi) := by field_simp [hpi] at hT01 ⊢; linarith
  have eT10 : T 1 0 = -6 * Real.pi / 5 := by field_simp [hpi] at hT10 ⊢; linarith
  have eD00 : DL 0 0 = 0 := by linear_combination hD00
  have eD11 : DL 1 1 = 0 := by linear_combination hD11
  have eD01 : DL 0 1 = -2 / Real.pi := by field_simp [hpi] at hD01 ⊢; linarith
  have eD10 : DL 1 0 = Real.pi / 2 := by field_simp [hpi] at hD10 ⊢; linarith
  have hnot_bloch : ω ∉ blochSpectrum (localPeriodicMedium 5) 2 := by
    rw [mem_blochSpectrum_iff_abs_trace_le_two (isInvSqLocIntegrable_localPeriodicMedium 5),
      helmholtzTransferMatrix_localPeriodicMedium_cell (by norm_num) hω0, Matrix.trace_fin_two]
    change ¬ |T 0 0 + T 1 1| ≤ 2
    rw [eT00, eT11]; norm_num
  set v1 : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else -Real.pi
  set v2 : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else Real.pi
  have hv1 : T *ᵥ v1 = (-1 / 5 : ℝ) • v1 := by
    apply finTwo_ext_ex
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v1, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul, eT00, eT01]; field_simp [hpi]; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v1, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul, eT10, eT11]; ring
  have hv2 : T *ᵥ v2 = (-5 : ℝ) • v2 := by
    apply finTwo_ext_ex
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v2, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul, eT00, eT01]; field_simp [hpi]; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v2, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul, eT10, eT11]; ring
  have hbasis : v1 0 * v2 1 - v1 1 * v2 0 ≠ 0 := by
    simp only [v1, v2, ↓reduceIte, Fin.reduceEq]; linarith [Real.pi_pos]
  obtain ⟨u₀, v₀, hloc₀⟩ := (localDefectMedium_localised_mode_iff (R := 2)
    (by norm_num) (by norm_num) hω0 hnot_bloch (by norm_num) (by norm_num) (by norm_num)
    hv1 hv2 hbasis).mpr (by
      change (-v1 1) * (DL 0 0 * v1 0 + DL 0 1 * (-v1 1)) +
        v1 0 * (DL 1 0 * v1 0 + DL 1 1 * (-v1 1)) = 0
      simp only [v1, ↓reduceIte, Fin.reduceEq, eD00, eD01, eD10, eD11]
      field_simp [hpi]; ring)
  have hmed := isBoundedDefectMedium_localDefectMedium (r := 5) (R := 2) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, _, _, _, hu₀_ne, ⟨α, _, hu₀_all, hsec⟩, _, hgreat₀⟩ :=
    symmetricBoundedDefect_modal_identities hmed (localDefectMedium_defect_symm (by norm_num)) hloc₀
  have hT_cell : helmholtzTransferMatrix (localPeriodicMedium 5) ω 0 2 = T :=
    helmholtzTransferMatrix_localPeriodicMedium_cell (by norm_num) hω0
  have hDL_cell : leftDefectMatrix (localDefectMedium 5 2) ω 0 2 = DL :=
    helmholtzTransferMatrix_localDefectMedium_cell (by norm_num) hω0
  have hα_neg1 : α = -1 := by
    rw [Complex.ofReal_re, hT_cell, hDL_cell] at hsec
    obtain ⟨hsec0, _⟩ := hsec (by rw [eT00]; norm_num)
    rw [eT00, eT01, eD00, eD01,
      show (-13 / 5 : ℝ) ^ 2 - 1 = (12 / 5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12 / 5)] at hsec0
    field_simp [hpi] at hsec0; linarith
  have hu₀_sign : u₀ 2 = -u₀ 0 := by
    have h1 := hu₀_all 1
    rw [boundedDefectMesh_of_pos zero_lt_one, hα_neg1] at h1
    simpa using h1
  set c_inv : ℂ := ((‖u₀ 0‖ : ℂ))⁻¹
  have hnorm_pos : 0 < ‖u₀ 0‖ := norm_pos_iff.mpr hu₀_ne
  have hc_ne : c_inv ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')
  refine ⟨fun t ↦ c_inv * u₀ t, fun t ↦ c_inv * v₀ t,
    isHelmholtzLocalizedSol_smul hc_ne hloc₀, ?_, by dsimp only; rw [hu₀_sign]; ring⟩
  have hc_norm : ‖c_inv‖ = ‖u₀ 0‖⁻¹ := by
    simp [c_inv, Complex.norm_real]
  refine ⟨⟨0, by simp [boundedDefectMesh_of_nonpos, hc_norm, inv_mul_cancel₀ hnorm_pos.ne']⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [norm_mul, hc_norm, inv_mul_le_iff₀ hnorm_pos, mul_one]
  exact hgreat₀.2 ⟨n, rfl⟩

/-- Concrete normalized localized interface eigenmode of `sshInterfaceMedium 2 (1 / 10) (1 / 5)` at
`ω = 5 π / 2` (`(T_A)_{1,1} = -17 / 8 < -1`, `λ₁ = -1 / 4`), instantiating
`sshInterfaceMedium_HFH_envelope_half` end-to-end with `0 < P 0 1 * P 1 0` and uniform signed
`(-1)^n` envelope error `≤ (P 0 1 * P 1 0 / 12) * (1 / 5) ^ 2`. -/
theorem exists_nonvacuous_sshInterface_localized_mode :
    let ω₀ : ℝ := 5 * Real.pi / 2
    let P : Matrix (Fin 2) (Fin 2) ℝ :=
      (5 : ℝ) • (sshInterfaceTB 2 (1 / 10) (1 / 5) ω₀ - sshInterfaceTA 2 (1 / 10) (1 / 5) ω₀)
    ∃ u v : ℝ → ℂ,
      IsHelmholtzLocalizedSol (sshInterfaceMedium 2 (1 / 10) (1 / 5)) (ω₀ : ℂ) u v ∧
        IsGreatest (range fun n : ℤ ↦ ‖u (semiInfiniteMesh 0 1 n)‖) 1 ∧
        0 < P 0 1 * P 1 0 ∧
        ∀ n : ℤ,
          ‖u (semiInfiniteMesh 0 1 n) -
            u 0 * ((-1 : ℂ) ^ n) *
              ((Real.exp (-(1 / 2) * Real.sqrt
                (((sshInterfaceTB 2 (1 / 10) (1 / 5) ω₀) 0 1 -
                    (sshInterfaceTA 2 (1 / 10) (1 / 5) ω₀) 0 1) *
                  ((sshInterfaceTB 2 (1 / 10) (1 / 5) ω₀) 1 0 -
                    (sshInterfaceTA 2 (1 / 10) (1 / 5) ω₀) 1 0)) *
                |(n : ℝ)|) : ℝ) : ℂ)‖ ≤ ((P 0 1 * P 1 0) / 12) * (1 / 5 : ℝ) ^ 2 := by
  intro ω₀ P
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hω0 : ω₀ ≠ 0 := by dsimp only [ω₀]; positivity
  have ha_outA : 1 * ((1 / 2 + (1 / 5 : ℝ) - 1 / 10) / 2) * ω₀ = Real.pi - Real.pi / 4 := by
    dsimp only [ω₀]; ring
  have ha_r : (2 : ℝ) * (1 / 10) * ω₀ = Real.pi / 2 := by dsimp only [ω₀]; ring
  have ha_midA : 1 * (1 / 2 - (1 / 5 : ℝ) - 1 / 10) * ω₀ = Real.pi / 2 := by dsimp only [ω₀]; ring
  have ha_outB : 1 * ((1 / 2 - (1 / 5 : ℝ) - 1 / 10) / 2) * ω₀ = Real.pi / 4 := by
    dsimp only [ω₀]; ring
  have ha_midB : 1 * (1 / 2 + (1 / 5 : ℝ) - 1 / 10) * ω₀ = Real.pi - -(Real.pi / 2) := by
    dsimp only [ω₀]; ring
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  set TA := sshInterfaceTA 2 (1 / 10) (1 / 5) ω₀
  set TB := sshInterfaceTB 2 (1 / 10) (1 / 5) ω₀
  have hTA00 : TA 0 0 = -17 / 8 := by
    dsimp only [TA]
    simp only [sshInterfaceTA_def, Matrix.mul_apply, Fin.sum_univ_two,
      piecewiseConstTransferMat_apply_zero_zero, piecewiseConstTransferMat_apply_zero_one,
      piecewiseConstTransferMat_apply_one_zero, piecewiseConstTransferMat_apply_one_one,
      ha_outA, ha_r, ha_midA, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four,
      Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two]
    field_simp [hω0]; ring_nf; rw [hsq2]; ring
  have hTA11 : TA 1 1 = -17 / 8 :=
    (lem_Tequal_sshInterface 2 (1 / 10) (1 / 5) ω₀).1.symm.trans hTA00
  have hTA01 : TA 0 1 = 3 / (4 * Real.pi) := by
    dsimp only [TA]
    simp only [sshInterfaceTA_def, Matrix.mul_apply, Fin.sum_univ_two,
      piecewiseConstTransferMat_apply_zero_zero, piecewiseConstTransferMat_apply_zero_one,
      piecewiseConstTransferMat_apply_one_zero, piecewiseConstTransferMat_apply_one_one,
      ha_outA, ha_r, ha_midA, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four,
      Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two]
    dsimp only [ω₀]; field_simp [hpi]; ring_nf; rw [hsq2]; ring
  have hTA10 : TA 1 0 = 75 * Real.pi / 16 := by
    dsimp only [TA]
    simp only [sshInterfaceTA_def, Matrix.mul_apply, Fin.sum_univ_two,
      piecewiseConstTransferMat_apply_zero_zero, piecewiseConstTransferMat_apply_zero_one,
      piecewiseConstTransferMat_apply_one_zero, piecewiseConstTransferMat_apply_one_one,
      ha_outA, ha_r, ha_midA, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four,
      Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two]
    dsimp only [ω₀]; field_simp [hpi]; ring_nf; rw [hsq2]; ring
  have hTB00 : TB 0 0 = -17 / 8 := (lem_Pzero_sshInterface 2 (1 / 10) (1 / 5) ω₀).1.trans hTA00
  have hTB11 : TB 1 1 = -17 / 8 :=
    (lem_Tequal_sshInterface 2 (1 / 10) (1 / 5) ω₀).2.symm.trans hTB00
  have hTB01 : TB 0 1 = -3 / (4 * Real.pi) := by
    dsimp only [TB]
    simp only [sshInterfaceTB_def, Matrix.mul_apply, Fin.sum_univ_two,
      piecewiseConstTransferMat_apply_zero_zero, piecewiseConstTransferMat_apply_zero_one,
      piecewiseConstTransferMat_apply_one_zero, piecewiseConstTransferMat_apply_one_one,
      ha_outB, ha_r, ha_midB, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two]
    dsimp only [ω₀]; field_simp [hpi]; ring_nf; rw [hsq2]; ring
  have hTB10 : TB 1 0 = -75 * Real.pi / 16 := by
    dsimp only [TB]
    simp only [sshInterfaceTB_def, Matrix.mul_apply, Fin.sum_univ_two,
      piecewiseConstTransferMat_apply_zero_zero, piecewiseConstTransferMat_apply_zero_one,
      piecewiseConstTransferMat_apply_one_zero, piecewiseConstTransferMat_apply_one_one,
      ha_outB, ha_r, ha_midB, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two]
    dsimp only [ω₀]; field_simp [hpi]; ring_nf; rw [hsq2]; ring
  have hnotA : ω₀ ∉ blochSpectrum (sshPeriodicMedium 2 (1 / 2 - 1 / 5) (1 / 10)) 1 := by
    rw [mem_blochSpectrum_iff_abs_trace_le_two
        (isInvSqLocIntegrable_sshPeriodicMedium 2 (1 / 2 - 1 / 5) (1 / 10)),
      helmholtzTransferMatrix_sshPeriodicMedium_cell (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hω0,
      ← sshInterfaceTA_eq_sshTransferMat, Matrix.trace_fin_two]
    change ¬ |TA 0 0 + TA 1 1| ≤ 2
    rw [hTA00, hTA11]; norm_num
  set v1A : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 5 * Real.pi
  set v2A : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else -5 * Real.pi
  have hv1A : TA *ᵥ v1A = (-1 / 4 : ℝ) • v1A := by
    apply finTwo_ext_ex
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v1A, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul, hTA00, hTA01]; field_simp [hpi]; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v1A, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul, hTA10, hTA11]; ring
  have hv2A : TA *ᵥ v2A = (-4 : ℝ) • v2A := by
    apply finTwo_ext_ex
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v2A, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul, hTA00, hTA01]; field_simp [hpi]; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v2A, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul, hTA10, hTA11]; ring
  have hv1B : TB *ᵥ v2A = (-1 / 4 : ℝ) • v2A := by
    apply finTwo_ext_ex
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v2A, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul, hTB00, hTB01]; field_simp [hpi]; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v2A, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul, hTB10, hTB11]; ring
  have hv2B : TB *ᵥ v1A = (-4 : ℝ) • v1A := by
    apply finTwo_ext_ex
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v1A, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul, hTB00, hTB01]; field_simp [hpi]; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v1A, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul, hTB10, hTB11]; ring
  have hdetA : v1A 0 * v2A 1 - v1A 1 * v2A 0 ≠ 0 := by
    simp only [v1A, v2A, ↓reduceIte, Fin.reduceEq]; linarith [Real.pi_pos]
  have hdetB : v2A 0 * v1A 1 - v2A 1 * v1A 0 ≠ 0 := by
    simp only [v1A, v2A, ↓reduceIte, Fin.reduceEq]; linarith [Real.pi_pos]
  obtain ⟨u₀, v₀, hloc₀⟩ := (sshInterfaceMedium_localised_mode_iff
    (by norm_num) (by norm_num) (by norm_num) hω0 hnotA (by norm_num) (by norm_num)
    hv1A hv2A hdetA (by norm_num) (by norm_num) hv1B hv2B hdetB).mpr
      (by simp only [v1A, v2A, ↓reduceIte, Fin.reduceEq]; ring)
  have hmed := isSemiInfiniteDefectMedium_sshInterfaceMedium
    (r := 2) (a := 1 / 10) (eps := 1 / 5) (by norm_num)
  have hdiag_eq : (helmholtzTransferMatrix (sshPeriodicMedium 2 (1 / 2 + 1 / 5) (1 / 10))
      ((ω₀ : ℂ).re) 0 1) 0 0 =
      (helmholtzTransferMatrix (sshPeriodicMedium 2 (1 / 2 - 1 / 5) (1 / 10))
        ((ω₀ : ℂ).re) 0 1) 0 0 := by
    rw [Complex.ofReal_re,
      helmholtzTransferMatrix_sshPeriodicMedium_cell (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hω0,
      helmholtzTransferMatrix_sshPeriodicMedium_cell (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hω0,
      ← sshInterfaceTA_eq_sshTransferMat, ← sshInterfaceTB_eq_sshTransferMat]
    exact (lem_Pzero_sshInterface 2 (1 / 10) (1 / 5) ω₀).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hu₀_ne, _, _, hgreat₀⟩ :=
    semiInfiniteDefect_equalDiag_modal_identities hmed hloc₀ hdiag_eq
  set c_inv : ℂ := ((‖u₀ 0‖ : ℂ))⁻¹
  have hnorm_pos : 0 < ‖u₀ 0‖ := norm_pos_iff.mpr hu₀_ne
  have hc_ne : c_inv ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')
  set u : ℝ → ℂ := fun t ↦ c_inv * u₀ t
  set v : ℝ → ℂ := fun t ↦ c_inv * v₀ t
  have hloc : IsHelmholtzLocalizedSol (sshInterfaceMedium 2 (1 / 10) (1 / 5)) (ω₀ : ℂ) u v :=
    isHelmholtzLocalizedSol_smul hc_ne hloc₀
  have hc_norm : ‖c_inv‖ = ‖u₀ 0‖⁻¹ := by
    simp [c_inv, Complex.norm_real]
  have hnorm : IsGreatest (range fun n : ℤ ↦ ‖u (semiInfiniteMesh 0 1 n)‖) 1 := by
    refine ⟨⟨0, by simp [u, semiInfiniteMesh_zero, hc_norm, inv_mul_cancel₀ hnorm_pos.ne']⟩, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only [u]
    rw [norm_mul, hc_norm, inv_mul_le_iff₀ hnorm_pos, mul_one]
    exact hgreat₀.2 ⟨n, rfl⟩
  have hP : (1 / 5 : ℝ) • P = TB - TA := by
    dsimp only [P, TA, TB]; rw [smul_smul]; norm_num
  obtain ⟨hP_pos, _, hsign_bd⟩ := sshInterfaceMedium_HFH_envelope_half
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [Complex.ofReal_re] using hω0) hloc hnorm
    (by simpa only [Complex.ofReal_re] using hP)
  have hTA_neg : (sshInterfaceTA 2 (1 / 10) (1 / 5) ((ω₀ : ℂ).re)) 0 0 < 0 := by
    rw [Complex.ofReal_re]; change TA 0 0 < 0; rw [hTA00]; norm_num
  refine ⟨u, v, hloc, hnorm, hP_pos, ?_⟩
  simpa only [Complex.ofReal_re] using hsign_bd hTA_neg

end NonVacuity

end Papers.arxiv_2202_07324
