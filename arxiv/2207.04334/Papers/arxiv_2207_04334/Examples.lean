module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Kousoulidis and Fulvio Forni,
   "Polyhedral Estimation of L_1 and L_infty Incremental Gains of Nonlinear Systems",
   arXiv:2207.04334 (v1), https://arxiv.org/abs/2207.04334v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2207_04334.PolyhedralGainConditions
public import Papers.arxiv_2207_04334.CompartmentalCertificates

import Papers.arxiv_2207_04334.MotorExamples
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Section 5.2 Examples: Compartmental System and Small-Gain Robustness

Formalizes Section 5.2 (lines 1598–1731) of Kousoulidis and Forni (`arXiv:2207.04334v1`) inside
`Papers.arxiv_2207_04334` (see `MotorExamples.lean` for Section 5.1):
- Five-compartment pipe system with integral action (Eqs. (50)–(51)), 2-vertex polyhedral
  relaxation for `σ ∈ [0.5, 1]`, Table 1 `ℒ₁` (`≤ 2.47`, `≥ 1.47`) and `ℒ_∞` (`≤ 5.64`, `≥ 3.54`)
  certificates, and direct closed-loop incremental `ℒ₁` small-gain robustness for leak rates in
  `[0.6, 1.4]`.

## Source correspondence

`paper.tex` (`arXiv:2207.04334v1`), Section 5.2, lines 1598–1731.

## Formalization Notes

See `README.md` (`## Formalization Notes`) for details on the trilinear/bilinear box vertex
parameterizations, numerical certificate bounds (`5.23`, `4.43`, `0.18`, `5.64`), worst-case
`K_s` vertex lower bound (`11809 / 68750 > 0.17`), and direct closed-loop `ℒ₁` small-gain leak
robustness theorem.
-/

public section

namespace Papers.arxiv_2207_04334

open Filter Matrix MeasureTheory Set
open scoped ENNReal Matrix NNReal Pointwise Topology

noncomputable section

/-! ### 5. Section 5.2: Compartmental System and Small-Gain Robustness -/

section CompartmentalSystem

/-- Open-loop 6-state matrix of the 5-compartment pipe with integral action (Eq. (51)). -/
@[expose] def compartmentalA (σ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![-σ,  1,  0,  0,  0, 0;
      σ, -2,  1,  0,  0, 0;
      0,  1, -2,  1,  0, 0;
      0,  0,  1, -2,  1, 0;
      0,  0,  0,  1, -2, 0;
      0,  0,  0,  0, -1, 0]

/-- Disturbance input matrix of the 5-compartment pipe (Eq. (51)). -/
@[expose] def compartmentalBw : Matrix (Fin 6) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0;
     0, 1, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 0, 0, 1;
     0, 0, 0, 0, 0]

/-- Control input matrix of the 5-compartment pipe (Eq. (51)). -/
@[expose] def compartmentalBu : Matrix (Fin 6) (Fin 1) ℝ := !![1; 0; 0; 0; 0; 0]

/-- Performance output matrix `\delta z = \delta x_5` of Eq. (51). -/
@[expose] def compartmentalCz : Matrix (Fin 1) (Fin 6) ℝ := !![0, 0, 0, 0, 1, 0]

/-- Measured PI output matrix `\delta y = [-\delta x_1, -\delta x_5, \delta q]^T`
(Eq. (50)). -/
@[expose] def compartmentalCy : Matrix (Fin 3) (Fin 6) ℝ :=
  !![-1, 0, 0, 0,  0, 0;
      0, 0, 0, 0, -1, 0;
      0, 0, 0, 0,  0, 1]

/-- Exact 2-vertex polyhedral relaxation for `\sigma \in [0.5, 1]` (line 1671). -/
@[expose] def compartmentalVertices : Fin 2 → Matrix (Fin 6) (Fin 6) ℝ :=
  ![compartmentalA (1 / 2), compartmentalA 1]

/-- Every `compartmentalA σ` with `σ ∈ [0.5, 1]` lies in the convex hull of `compartmentalVertices`.
-/
theorem compartmentalA_mem_convexHull {σ : ℝ} (hσ : σ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    compartmentalA σ ∈ convexHull ℝ (Set.range compartmentalVertices) := by
  rw [convexHull_range_eq_exists_affineCombination]
  let w : Fin 2 → ℝ := ![2 * (1 - σ), 2 * (σ - 1 / 2)]
  refine ⟨Finset.univ, w, fun i _ ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> simp [w] <;> linarith [hσ.1, hσ.2]
  · simp only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · have hw1 : ∑ i : Fin 2, w i = 1 := by
      simp only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, w, compartmentalVertices, compartmentalA] <;> ring

/-- Table 1 `ℒ₁`-optimal proportional-integral controller `K = [2.51, 1.28, 0.27]`. -/
@[expose] def compartmentalKLone : Matrix (Fin 1) (Fin 3) ℝ := !![251 / 100, 128 / 100, 27 / 100]

/-- Table 1 `ℒ_∞`-optimal proportional-integral controller `K = [9.10, 6.45, 0.23]`. -/
@[expose] def compartmentalKLinfty : Matrix (Fin 1) (Fin 3) ℝ := !![910 / 100, 645 / 100, 23 / 100]

/-- Closed-loop state matrix `A(σ) + B_u K C_y` for the compartmental PI controller `K`. -/
@[expose] def compartmentalClosedLoopA (K : Matrix (Fin 1) (Fin 3) ℝ) (σ : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  compartmentalA σ + compartmentalBu * K * compartmentalCy

/-- For any PI gain `K` and `σ ∈ [0.5, 1]`, `compartmentalClosedLoopA K σ` lies in the convex
hull of the two endpoint matrices `compartmentalClosedLoopA K (1 / 2)` and
`compartmentalClosedLoopA K 1`. -/
theorem compartmentalClosedLoopA_mem_convexHull (K : Matrix (Fin 1) (Fin 3) ℝ) {σ : ℝ}
    (hσ : σ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    compartmentalClosedLoopA K σ ∈
      convexHull ℝ (Set.range
        ![compartmentalClosedLoopA K (1 / 2), compartmentalClosedLoopA K 1]) := by
  let L : Matrix (Fin 6) (Fin 6) ℝ →ᵃ[ℝ] Matrix (Fin 6) (Fin 6) ℝ :=
    { toFun := fun M ↦ M + compartmentalBu * K * compartmentalCy
      linear := LinearMap.id
      map_vadd' := fun M v ↦ by simp [add_assoc, add_left_comm] }
  have himg : Set.range ![compartmentalClosedLoopA K (1 / 2), compartmentalClosedLoopA K 1] =
      L '' Set.range compartmentalVertices := by
    ext M; simp only [Set.mem_range, Set.mem_image, L, AffineMap.coe_mk]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨compartmentalVertices i, ⟨i, rfl⟩, ?_⟩,
      fun ⟨_, ⟨i, rfl⟩, hM⟩ ↦ ⟨i, ?_⟩⟩
    · fin_cases i <;> simpa [compartmentalVertices, compartmentalClosedLoopA] using hi
    · fin_cases i <;> simpa [compartmentalVertices, compartmentalClosedLoopA] using hM
  rw [himg, ← AffineMap.image_convexHull]
  exact ⟨compartmentalA σ, compartmentalA_mem_convexHull hσ, rfl⟩

private lemma compCert_eq :
    klOneCertA = ![compartmentalClosedLoopA compartmentalKLone (1 / 2),
      compartmentalClosedLoopA compartmentalKLone 1] ∧
    klInftyCertA = ![compartmentalClosedLoopA compartmentalKLinfty (1 / 2),
      compartmentalClosedLoopA compartmentalKLinfty 1] ∧
    compCertB = compartmentalBw ∧ compCertC = compartmentalCz := by
  have hcl (K : Matrix (Fin 1) (Fin 3) ℝ) (σ : ℝ) :
      compartmentalClosedLoopA K σ =
        !![-σ - K 0 0, 1, 0, 0, -K 0 1, K 0 2;
            σ, -2, 1, 0, 0, 0;
            0, 1, -2, 1, 0, 0;
            0, 0, 1, -2, 1, 0;
            0, 0, 0, 1, -2, 0;
            0, 0, 0, 0, -1, 0] := by
    ext r c
    rw [compartmentalClosedLoopA, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
    simp_rw [Matrix.mul_apply, Fin.sum_univ_one]
    fin_cases r <;> fin_cases c <;>
      simp [compartmentalA, compartmentalBu, compartmentalCy]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i r c; fin_cases i
    · change klOneCertA 0 r c = compartmentalClosedLoopA compartmentalKLone (1 / 2) r c
      rw [klOneCertA_apply 0, hcl]
      fin_cases r <;> fin_cases c <;> simp [compartmentalKLone]; norm_num
    · change klOneCertA 1 r c = compartmentalClosedLoopA compartmentalKLone 1 r c
      rw [klOneCertA_apply 1, hcl]
      fin_cases r <;> fin_cases c <;> simp [compartmentalKLone]; norm_num
  · ext i r c; fin_cases i
    · change klInftyCertA 0 r c = compartmentalClosedLoopA compartmentalKLinfty (1 / 2) r c
      rw [klInftyCertA_apply 0, hcl]
      fin_cases r <;> fin_cases c <;> simp [compartmentalKLinfty]; norm_num
    · change klInftyCertA 1 r c = compartmentalClosedLoopA compartmentalKLinfty 1 r c
      rw [klInftyCertA_apply 1, hcl]
      fin_cases r <;> fin_cases c <;> simp [compartmentalKLinfty]; norm_num
  · rw [compCertB_eq, compartmentalBw]
  · rw [compCertC_eq, compartmentalCz]

/-- Table 1 `ℒ₁` controller polyhedral upper bound `≤ 2.47` across `σ ∈ [0.5, 1]`
(lines 1678–1714). -/
theorem compartmentalKLone_loneIncrGainRel_le {f : (Fin 6 → ℝ) → (Fin 6 → ℝ)}
    (hf : HasDiffPolyhedralRelaxation f
      ![compartmentalClosedLoopA compartmentalKLone (1 / 2),
        compartmentalClosedLoopA compartmentalKLone 1]) :
    loneIncrGainRel (openStateSpaceRel f compartmentalBw compartmentalCz) ≤
      ENNReal.ofReal (247 / 100) := by
  obtain ⟨hA1, _, hB, hC⟩ := compCert_eq
  rw [← hB, ← hC]
  exact (loneIncrGainRel_le_of_isLoneGainFeasible (by rwa [hA1]) klOne_zero_mem_interior
    klOne_isLoneGainFeasible).trans (ENNReal.ofReal_le_ofReal klOne_gain_le)

/-- Table 1 `ℒ_∞` controller polyhedral upper bound `≤ 5.64` across `σ ∈ [0.5, 1]`
(cf. `5.06` in lines 1678–1714). -/
theorem compartmentalKLinfty_linftyIncrGainRel_le {f : (Fin 6 → ℝ) → (Fin 6 → ℝ)}
    (hf : HasDiffPolyhedralRelaxation f
      ![compartmentalClosedLoopA compartmentalKLinfty (1 / 2),
        compartmentalClosedLoopA compartmentalKLinfty 1]) :
    linftyIncrGainRel (openStateSpaceRel f compartmentalBw compartmentalCz) ≤
      ENNReal.ofReal (564 / 100) := by
  obtain ⟨_, hAinf, hB, hC⟩ := compCert_eq
  rw [← hB, ← hC]
  exact (linftyIncrGainRel_le_of_isLinftyGainFeasible (by rwa [hAinf])
    klInfty_isLinftyGainFeasible).trans (ENNReal.ofReal_le_ofReal klInfty_gain_le)

/-- Table 1 `ℒ₁` controller vertex (`σ = 0.5`) certified lower bound `≥ 1.47`. -/
theorem compartmentalKLone_sigma_half_loneIncrGainRel_ge :
    ENNReal.ofReal (147 / 100) ≤
      loneIncrGainRel (openStateSpaceRel
        (fun x ↦ compartmentalClosedLoopA compartmentalKLone (1 / 2) *ᵥ x)
        compartmentalBw compartmentalCz) := by
  obtain ⟨hA1, _, hB, hC⟩ := compCert_eq
  have hA0 : compartmentalClosedLoopA compartmentalKLone (1 / 2) = klOneCertA 0 := by
    simpa using congrArg (fun M ↦ M 0) hA1.symm
  let rates : Fin 7 → ℝ := fun k ↦ (klOneLBRZ k : ℝ) / klOneLBDrZ k
  let c : Fin 7 → ℝ := fun k ↦ (klOneLBUZ k : ℝ) / klOneLBDuZ k
  let vs : Fin 7 → Fin 6 → ℝ := fun k ↦ c k • vecOfInt (klOneLBDvZ k) (klOneLBVZ k)
  let us : Fin 7 → Fin 5 → ℝ := fun k ↦ c k • ![0, 0, 0, 0, 1]
  have hr_pos : ∀ k : Fin 7, 0 < rates k := klOneLB_rates_pos
  have hmodes : ∀ k : Fin 7, compartmentalClosedLoopA compartmentalKLone (1 / 2) *ᵥ vs k +
      rates k • vs k + compartmentalBw *ᵥ us k = 0 := fun k ↦ by
    have hk := klOneLB_mode_eq k
    rw [← hA0, hB, show vecOfInt 1 ![0, 0, 0, 0, 1] = ![0, 0, 0, 0, 1] from by
      ext i; fin_cases i <;> simp [vecOfInt_apply]] at hk
    dsimp only [vs, us]
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_comm (rates k) (c k), ← smul_add, ← smul_add,
      hk, smul_zero]
  have hsum0 : ∑ k : Fin 7, vs k = 0 := by
    simpa [vs, c] using klOneLB_sum_zero
  let x := expSum rates vs
  let w := expSum rates us
  let z := fun t ↦ compartmentalCz *ᵥ x t
  have htraj : IsOpenStateSpaceTraj
      (fun v ↦ compartmentalClosedLoopA compartmentalKLone (1 / 2) *ᵥ v)
      compartmentalBw compartmentalCz x w z :=
    isOpenStateSpaceTraj_expSum _ _ _ rates vs us hmodes hsum0
  have htraj0 : IsOpenStateSpaceTraj
      (fun v ↦ compartmentalClosedLoopA compartmentalKLone (1 / 2) *ᵥ v)
      compartmentalBw compartmentalCz 0 0 0 :=
    ⟨fun _ _ ↦ (hasDerivWithinAt_const _ _ 0).congr_deriv (by simp), rfl, fun _ _ ↦ by simp⟩
  have hw_cont : Continuous w := continuous_pi fun i ↦ by
    have hw_fun : (fun t ↦ w t i) = fun t ↦ ∑ k : Fin 7, Real.exp (-rates k * t) * us k i :=
      funext fun t ↦ expSum_apply rates us t i
    rw [hw_fun]
    exact continuous_finsetSum Finset.univ fun k _ ↦
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
  have hw_eq4 : ∀ t, vecL1Norm (w t) = |∑ k : Fin 7, c k * Real.exp (-rates k * t)| := fun t ↦ by
    have hi : ∀ i : Fin 5, i ≠ 4 → w t i = 0 := fun i hi ↦ by
      fin_cases i <;> simp_all [w, expSum_apply, us]
    rw [vecL1Norm_def, Finset.sum_eq_single (4 : Fin 5) (fun i _ hne ↦ by simp [hi i hne])
      (by simp)]
    congr 1
    dsimp only [w]
    rw [expSum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [us, mul_comm]
  have hw_ub : l1SignalNorm w ≤ ENNReal.ofReal (1001 / 1000) := by
    rw [l1SignalNorm_def]
    calc (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (vecL1Norm (w t)))
        ≤ ∫⁻ t in Set.Ici (0 : ℝ),
            ∑ k : Fin 7, ENNReal.ofReal (|c k| * Real.exp (-rates k * t)) := by
          refine lintegral_mono fun t ↦ ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _)
            (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hw_eq4 t]
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ = ∑ k : Fin 7, ∫⁻ t in Set.Ici (0 : ℝ),
            ENNReal.ofReal (|c k| * Real.exp (-rates k * t)) :=
          lintegral_finsetSum' Finset.univ fun k _ ↦
            (ENNReal.measurable_ofReal.comp
              (continuous_const.mul
                (Real.continuous_exp.comp
                  (continuous_const.mul continuous_id))).measurable).aemeasurable
      _ = ∑ k : Fin 7, ENNReal.ofReal (|c k| / rates k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hint_k : IntegrableOn (fun t ↦ |c k| * Real.exp (-rates k * t)) (Set.Ici 0) :=
            (integrableOn_exp_mul_Ici (neg_lt_zero.mpr (hr_pos k))).const_mul _
          rw [← ofReal_integral_eq_lintegral_ofReal hint_k
            (ae_of_all _ fun t ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le),
            integral_const_mul, integral_exp_mul_Ici_zero (neg_lt_zero.mpr (hr_pos k))]
          congr 1; field_simp [(hr_pos k).ne']
      _ = ENNReal.ofReal (∑ k : Fin 7, |c k| / rates k) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ div_nonneg (abs_nonneg _) (hr_pos k).le).symm
      _ ≤ ENNReal.ofReal (1001 / 1000) := ENNReal.ofReal_le_ofReal klOneLB_w_ub
  have hw_sig : IsL1VecSignal (w - 0) := by
    refine ⟨(hw_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self).sub
      aestronglyMeasurable_zero, ?_⟩
    simpa using hw_ub.trans_lt ENNReal.ofReal_lt_top
  have hw0_pos : 1 ≤ vecL1Norm (w 0) := by
    rw [hw_eq4 0]
    have hsum : ∑ k : Fin 7, c k * Real.exp (-rates k * 0) = ∑ k : Fin 7, c k := by
      simp
    rw [hsum]
    exact klOneLB_u_sum_ge.trans (le_abs_self _)
  have hw_pos : 0 < l1SignalNorm (w - 0) := by
    have hcont_n : Continuous (fun t ↦ vecL1Norm (w t)) :=
      continuous_finsetSum Finset.univ fun i _ ↦
        continuous_abs.comp ((continuous_apply i).comp hw_cont)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_n.continuousAt (1 / 2) (by norm_num)
    have hmin : ∫⁻ _ in Set.Ioc (0 : ℝ) (δ / 2), ENNReal.ofReal (1 / 2) ≤
        l1SignalNorm (w - 0) := by
      have hsub : Set.Ioc (0 : ℝ) (δ / 2) ⊆ Set.Ici (0 : ℝ) := fun _ ht ↦ ht.1.le
      refine (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_).trans
        (lintegral_mono_set hsub)
      have hdist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2]
      have hlt := (abs_lt.mp (by simpa [Real.dist_eq] using hδ hdist)).1
      rw [Pi.sub_apply, Pi.zero_apply, sub_zero]
      linarith
    have hvol : 0 < ∫⁻ _ in Set.Ioc (0 : ℝ) (δ / 2), ENNReal.ofReal (1 / 2) := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      exact ENNReal.mul_pos (by norm_num) (ENNReal.ofReal_pos.mpr (half_pos hδ_pos)).ne'
    exact lt_of_lt_of_le hvol hmin
  have hz_eq : ∀ t, z t 0 = ∑ k : Fin 7, Real.exp (-rates k * t) * (c k * vecOfInt (klOneLBDvZ k)
      (klOneLBVZ k) 4) := fun t ↦ by
    simp [z, x, expSum_apply, compartmentalCz, dotProduct, vs, Fin.sum_univ_six, mul_comm,
      mul_left_comm]
  let coeff : Fin 7 → ℝ := fun k ↦ c k * vecOfInt (klOneLBDvZ k) (klOneLBVZ k) 4
  have hz_int : IntegrableOn (fun t ↦ |z t 0|) (Set.Ici 0) := by
    have h0 : IntegrableOn (fun t ↦ z t 0) (Set.Ici 0) := by
      rw [show (fun t ↦ z t 0) = fun t ↦ ∑ k : Fin 7, coeff k * Real.exp (-rates k * t) from
        funext fun t ↦ by simp [hz_eq t, coeff, mul_comm]]
      exact integrable_finsetSum _ fun k _ ↦
        (integrableOn_exp_mul_Ici (neg_lt_zero.mpr (hr_pos k))).const_mul (coeff k)
    exact h0.abs
  have hE : ∀ k : Fin 7, (klOneLBELoZ k : ℝ) / 1000000 ≤ Real.exp (-(8 * rates k)) ∧
      Real.exp (-(8 * rates k)) ≤ (klOneLBEHiZ k : ℝ) / 1000000 := fun k ↦ by
    constructor
    · fin_cases k
      · rw [klOneLB_eLo_zero (by decide)]; exact (Real.exp_pos _).le
      · rw [klOneLB_eLo_zero (by decide)]; exact (Real.exp_pos _).le
      · rw [klOneLB_eLo_zero (by decide)]; exact (Real.exp_pos _).le
      · rw [klOneLB_eLo_zero (by decide)]; exact (Real.exp_pos _).le
      · rw [klOneLB_eLo_zero (by decide)]; exact (Real.exp_pos _).le
      · rw [klOneLB_eLo_zero (by decide)]; exact (Real.exp_pos _).le
      · change (klOneLBELoZ 6 : ℝ) / 1000000 ≤ Real.exp (-(8 * rates 6))
        rw [klOneLB_eLo_6, show rates 6 = 8 / 775 from klOneLB_rates_6_eq]
        exact (le_trans (by norm_num)
          (pow_one_sub_le_exp_neg 100 (by norm_num) (by norm_num) :
            _ ≤ Real.exp (-(8 * (8 / 775) : ℝ)))).trans_eq (by ring_nf)
    · exact (exp_neg_le_inv_sum_pow (mul_nonneg (by norm_num) (hr_pos k).le) 10).trans
        (klOneLB_eHi_bound k)
  have hz_lb : (147 / 100 : ℝ) * (1001 / 1000) ≤ (l1SignalNorm (z - 0)).toReal := by
    have hnorm : ∀ t, vecL1Norm (z t) = |z t 0| := fun t ↦ by simp [vecL1Norm_def]
    have hl1_eq : l1SignalNorm (z - 0) = ENNReal.ofReal (∫ t in Set.Ici (0 : ℝ), |z t 0|) := by
      rw [sub_zero, l1SignalNorm_def]
      simp_rw [hnorm]
      exact (ofReal_integral_eq_lintegral_ofReal hz_int (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
    rw [hl1_eq, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun _ _ ↦ abs_nonneg _)]
    have hIoi : (∫ t in Set.Ici (0 : ℝ), |z t 0|) =
        (∫ t in Set.Ioc (0 : ℝ) 8, |z t 0|) + ∫ t in Set.Ioi (8 : ℝ), |z t 0| := by
      rw [← setIntegral_congr_set Ioi_ae_eq_Ici,
        ← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 8)]
      exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hz_int.mono_set fun _ h ↦ h.1.le)
        (hz_int.mono_set fun _ h ↦ le_trans (by norm_num) (le_of_lt h))
    have hint_z0 : IntegrableOn (fun t ↦ z t 0) (Set.Ici 0) := by
      rw [show (fun t ↦ z t 0) = fun t ↦ ∑ k : Fin 7, coeff k * Real.exp (-rates k * t) from
        funext fun t ↦ by simp [hz_eq t, coeff, mul_comm]]
      exact integrable_finsetSum _ fun k _ ↦
        (integrableOn_exp_mul_Ici (neg_lt_zero.mpr (hr_pos k))).const_mul (coeff k)
    have h1 : (∫ t in Set.Ioc (0 : ℝ) 8, z t 0) ≤ ∫ t in Set.Ioc (0 : ℝ) 8, |z t 0| :=
      setIntegral_mono_on (hint_z0.mono_set fun _ h ↦ h.1.le) (hz_int.mono_set fun _ h ↦ h.1.le)
        measurableSet_Ioc fun t _ ↦ le_abs_self _
    have h2 : (∫ t in Set.Ioi (8 : ℝ), -z t 0) ≤ ∫ t in Set.Ioi (8 : ℝ), |z t 0| :=
      setIntegral_mono_on
        (hint_z0.neg.mono_set fun _ h ↦ le_trans (by norm_num) (le_of_lt h))
        (hz_int.mono_set fun _ h ↦ le_trans (by norm_num) (le_of_lt h))
        measurableSet_Ioi fun t _ ↦ neg_le_abs _
    have h_mode_int : ∀ k : Fin 7,
        (∫ t in Set.Ioc (0 : ℝ) 8, Real.exp (-rates k * t)) -
          ∫ t in Set.Ioi (8 : ℝ), Real.exp (-rates k * t) =
            (1 - 2 * Real.exp (-(8 * rates k))) / rates k := fun k ↦ by
      have hk_ne : rates k ≠ 0 := (hr_pos k).ne'
      have h_ioc : (∫ t in Set.Ioc (0 : ℝ) 8, Real.exp (-rates k * t)) =
          (1 - Real.exp (-(8 * rates k))) / rates k := by
        rw [← intervalIntegral.integral_of_le (by norm_num)]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 8)
          (f := fun t ↦ -Real.exp (-rates k * t) / rates k)
          (f' := fun t ↦ Real.exp (-rates k * t))
          (fun t _ ↦ by
            have := ((hasDerivAt_id t).const_mul (-rates k)).exp
            simpa [hk_ne, mul_comm] using (this.neg.div_const (rates k)).congr_deriv
              (by simp only [id_eq]; field_simp [hk_ne]))
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
        rw [hftc]; simp; field_simp [hk_ne]; ring
      have h_all : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-rates k * t)) =
          (∫ t in Set.Ioc (0 : ℝ) 8, Real.exp (-rates k * t)) +
            ∫ t in Set.Ioi (8 : ℝ), Real.exp (-rates k * t) := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 8)]
        exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          ((integrableOn_exp_mul_Ici (neg_lt_zero.mpr (hr_pos k))).mono_set fun _ h ↦ h.1.le)
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hr_pos k)) 8)
      have h_ici : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-rates k * t)) = 1 / rates k := by
        rw [setIntegral_congr_set Ioi_ae_eq_Ici,
          integral_exp_mul_Ici_zero (neg_lt_zero.mpr (hr_pos k))]
        field_simp [hk_ne]
      rw [show ∫ t in Set.Ioi (8 : ℝ), Real.exp (-rates k * t) =
          1 / rates k - (1 - Real.exp (-(8 * rates k))) / rates k by linarith, h_ioc]
      ring
    have h_diff_eq : (∫ t in Set.Ioc (0 : ℝ) 8, z t 0) + ∫ t in Set.Ioi (8 : ℝ), -z t 0 =
        ∑ k : Fin 7, (coeff k / rates k) * (1 - 2 * Real.exp (-(8 * rates k))) := by
      simp_rw [hz_eq]
      rw [integral_finsetSum Finset.univ fun k _ ↦ ((integrableOn_exp_mul_Ici (neg_lt_zero.mpr
          (hr_pos k))).mono_set fun _ (h : _ ∈ Set.Ioc (0 : ℝ) 8) ↦ h.1.le).mul_const _,
        integral_neg, integral_finsetSum Finset.univ fun k _ ↦ ((integrableOn_exp_mul_Ioi
          (neg_lt_zero.mpr (hr_pos k)) 8).mul_const _)]
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_mul_const, integral_mul_const, ← sub_mul, h_mode_int k]
      ring
    have h_ge := klOneLB_l1_ge (fun k ↦ Real.exp (-(8 * rates k))) hE
    dsimp only [coeff, c, rates] at h_diff_eq
    rw [hIoi]
    linarith [h1, h2, h_diff_eq]
  have hq : ENNReal.ofReal (147 / 100) ≤ l1SignalNorm (z - 0) / l1SignalNorm (w - 0) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hw_pos.ne') (Or.inl hw_sig.2.ne)]
    calc ENNReal.ofReal (147 / 100) * l1SignalNorm (w - 0)
        ≤ ENNReal.ofReal (147 / 100) * ENNReal.ofReal (1001 / 1000) := by
          gcongr; simpa using hw_ub
      _ = ENNReal.ofReal ((147 / 100) * (1001 / 1000)) := (ENNReal.ofReal_mul (by norm_num)).symm
      _ ≤ ENNReal.ofReal (l1SignalNorm (z - 0)).toReal := ENNReal.ofReal_le_ofReal hz_lb
      _ ≤ l1SignalNorm (z - 0) := ENNReal.ofReal_toReal_le
  exact hq.trans (le_sSup ⟨w, z, 0, 0, ⟨x, htraj⟩, ⟨0, htraj0⟩, hw_sig, hw_pos, rfl⟩)

/-- Table 1 `ℒ_∞` controller vertex (`σ = 0.5`) certified lower bound `≥ 3.54`. -/
theorem compartmentalKLinfty_sigma_half_linftyIncrGainRel_ge :
    ENNReal.ofReal (354 / 100) ≤
      linftyIncrGainRel (openStateSpaceRel
        (fun x ↦ compartmentalClosedLoopA compartmentalKLinfty (1 / 2) *ᵥ x)
        compartmentalBw compartmentalCz) := by
  obtain ⟨_, hAinf, hB, hC⟩ := compCert_eq
  have hA0 : compartmentalClosedLoopA compartmentalKLinfty (1 / 2) = klInftyCertA 0 := by
    simpa using congrArg (fun M ↦ M 0) hAinf.symm
  let A₀ := compartmentalClosedLoopA compartmentalKLinfty (1 / 2)
  let r : Fin 6 → ℝ := fun k ↦ (klInfLBRZ k : ℝ) / klInfLBDrZ k
  let d : Fin 6 → Fin 6 → ℝ := fun k ↦ vecOfInt (klInfLBDdZ k) (klInfLBDZ k)
  let vss : Fin 6 → ℝ := vecOfInt klInfLBDvssZ klInfLBVssZ
  let vr : Fin 6 → ℝ := vecOfInt klInfLBDvrZ klInfLBVrZ
  let a1 : Fin 6 → ℝ := fun k ↦ (klInfLBA1Z k : ℝ) / klInfLBDa1Z
  let a2 : Fin 6 → ℝ := fun k ↦ (klInfLBA2Z k : ℝ) / klInfLBDa2Z
  let cr : ℝ := -2 - ∑ k : Fin 6, a2 k
  let ones : Fin 5 → ℝ := ![1, 1, 1, 1, 1]
  let c2 : Fin 6 → ℝ := fun k ↦ a2 k + a1 k * Real.exp (-r k * 1200)
  have hones : vecOfInt 1 ![(1 : ℤ), 1, 1, 1, 1] = ones := by
    ext i; fin_cases i <;> simp [vecOfInt_apply, ones]
  have hd_eq : ∀ k : Fin 6, A₀ *ᵥ d k + r k • d k + compartmentalBw *ᵥ ones = 0 := fun k ↦ by
    simpa [A₀, hA0, hB, hones] using klInfLB_d_eq k
  have hvss_eq : A₀ *ᵥ vss + compartmentalBw *ᵥ ones = 0 := by
    simpa [A₀, hA0, hB, hones] using klInfLB_vss_eq
  have hvr_eq : A₀ *ᵥ vr + (50 : ℝ) • vr + compartmentalBw *ᵥ ones = 0 := by
    simpa [A₀, hA0, hB, hones] using klInfLB_vr_eq
  let x1 : ℝ → Fin 6 → ℝ := fun t ↦ -vss + expSum r (fun k ↦ a1 k • d k) t
  let w1 : ℝ → Fin 5 → ℝ := fun t ↦ (-1 + ∑ k : Fin 6, Real.exp (-r k * t) * a1 k) • ones
  let x2 : ℝ → Fin 6 → ℝ := fun t ↦
    vss + (cr * Real.exp (-50 * (t - 1200))) • vr + expSum r (fun k ↦ c2 k • d k) (t - 1200)
  let w2 : ℝ → Fin 5 → ℝ := fun t ↦
    (1 + cr * Real.exp (-50 * (t - 1200)) + ∑ k : Fin 6, Real.exp (-r k * (t - 1200)) * c2 k) •
      ones
  let x : ℝ → Fin 6 → ℝ := fun t ↦ if t ≤ 1200 then x1 t else x2 t
  let w : ℝ → Fin 5 → ℝ := fun t ↦ if t ≤ 1200 then w1 t else w2 t
  let z : ℝ → Fin 1 → ℝ := fun t ↦ compartmentalCz *ᵥ x t
  have hx1_deriv : ∀ t, HasDerivAt x1 (A₀ *ᵥ x1 t + compartmentalBw *ᵥ w1 t) t := fun t ↦ by
    have hd := (hasDerivAt_expSum r (fun k ↦ a1 k • d k) t).const_add (-vss)
    refine hd.congr_deriv ?_
    ext i
    have hsum_k : (∑ k : Fin 6, Real.exp (-r k * t) * (-(r k * (a1 k * d k i)))) =
        (A₀ *ᵥ expSum r (fun k ↦ a1 k • d k) t) i +
          (∑ k : Fin 6, Real.exp (-r k * t) * a1 k) * (compartmentalBw *ᵥ ones) i := by
      have h0 : ∀ k, (A₀ *ᵥ d k) i + r k * d k i + (compartmentalBw *ᵥ ones) i = 0 :=
        fun k ↦ congr_fun (hd_eq k) i
      simp only [expSum_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      calc ∑ k : Fin 6, Real.exp (-r k * t) * -(r k * (a1 k * d k i))
          = ∑ k : Fin 6, Real.exp (-r k * t) * a1 k * (-(r k * d k i)) := by
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k : Fin 6, Real.exp (-r k * t) * a1 k *
              ((A₀ *ᵥ d k) i + (compartmentalBw *ᵥ ones) i) := by
            refine Finset.sum_congr rfl fun k _ ↦ by
              rw [show -(r k * d k i) = (A₀ *ᵥ d k) i + (compartmentalBw *ᵥ ones) i by
                linarith [h0 k]]
        _ = (∑ j : Fin 6, A₀ i j * ∑ k : Fin 6, Real.exp (-r k * t) * (a1 k * d k j)) +
              (∑ k : Fin 6, Real.exp (-r k * t) * a1 k) * (compartmentalBw *ᵥ ones) i := by
            simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
              Finset.sum_mul]
            congr 1
            · exact Finset.sum_comm.trans
                (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring)
            · exact Finset.sum_comm.trans
                (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring)
    have hv : (A₀ *ᵥ (-vss)) i + (-1 : ℝ) * (compartmentalBw *ᵥ ones) i = 0 := by
      have := congr_fun hvss_eq i; simp [Matrix.mulVec_neg] at this ⊢; linarith
    simp only [x1, w1, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, neg_mul, mul_neg, Finset.sum_neg_distrib] at hsum_k ⊢
    linarith [hsum_k, hv]
  have hx2_deriv : ∀ t, HasDerivAt x2 (A₀ *ᵥ x2 t + compartmentalBw *ᵥ w2 t) t := fun t ↦ by
    have hu : HasDerivAt (fun s : ℝ ↦ s - 1200) 1 t := (hasDerivAt_id t).sub_const 1200
    have hd_e : HasDerivAt (fun s : ℝ ↦ (cr * Real.exp (-50 * (s - 1200))) • vr)
        ((-50 * cr * Real.exp (-50 * (t - 1200))) • vr) t := by
      have h1 := ((hu.const_mul (-50 : ℝ)).exp.const_mul cr).smul_const vr
      simpa [mul_assoc, mul_comm, mul_left_comm] using h1
    have hd_s : HasDerivAt (fun s ↦ expSum r (fun k ↦ c2 k • d k) (s - 1200))
        (fun i ↦ ∑ k : Fin 6, Real.exp (-r k * (t - 1200)) * (-(r k * (c2 k * d k i)))) t := by
      have hcomp := (hasDerivAt_expSum r (fun k ↦ c2 k • d k) (t - 1200)).scomp t hu
      simpa [Function.comp_def, Pi.smul_apply, smul_eq_mul, mul_assoc] using hcomp
    refine ((hd_e.const_add vss).add hd_s).congr_deriv ?_
    ext i
    have hv : (A₀ *ᵥ vss) i + (compartmentalBw *ᵥ ones) i = 0 := congr_fun hvss_eq i
    have hr_i : (A₀ *ᵥ vr) i + 50 * vr i + (compartmentalBw *ᵥ ones) i = 0 := congr_fun hvr_eq i
    have hd_i : ∀ k, (A₀ *ᵥ d k) i + r k * d k i + (compartmentalBw *ᵥ ones) i = 0 :=
      fun k ↦ congr_fun (hd_eq k) i
    simp only [x2, w2, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have hs1 : (∑ k : Fin 6, Real.exp (-r k * (t - 1200)) * -(r k * (c2 k * d k i))) =
        (∑ j : Fin 6, A₀ i j * ∑ k : Fin 6, Real.exp (-r k * (t - 1200)) * (c2 k * d k j)) +
          (∑ k : Fin 6, Real.exp (-r k * (t - 1200)) * c2 k) * (compartmentalBw *ᵥ ones) i := by
      calc ∑ k : Fin 6, Real.exp (-r k * (t - 1200)) * -(r k * (c2 k * d k i))
          = ∑ k : Fin 6, Real.exp (-r k * (t - 1200)) * c2 k *
              ((A₀ *ᵥ d k) i + (compartmentalBw *ᵥ ones) i) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [show (A₀ *ᵥ d k) i + (compartmentalBw *ᵥ ones) i = -(r k * d k i) by
              linarith [hd_i k]]
            ring
        _ = (∑ j : Fin 6, A₀ i j * ∑ k : Fin 6, Real.exp (-r k * (t - 1200)) * (c2 k * d k j)) +
              (∑ k : Fin 6, Real.exp (-r k * (t - 1200)) * c2 k) *
                (compartmentalBw *ᵥ ones) i := by
            simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
              Finset.sum_mul]
            congr 1
            · exact Finset.sum_comm.trans
                (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring)
            · exact Finset.sum_comm.trans
                (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring)
    have hcr : -50 * cr * Real.exp (-50 * (t - 1200)) * vr i =
        cr * Real.exp (-50 * (t - 1200)) *
          (∑ x : Fin 6, A₀ i x * vr x + ∑ x : Fin 5, compartmentalBw i x * ones x) := by
      simp only [Matrix.mulVec, dotProduct] at hr_i
      rw [show (∑ x : Fin 6, A₀ i x * vr x + ∑ x : Fin 5, compartmentalBw i x * ones x) =
        -(50 * vr i) by linarith [hr_i]]
      ring
    simp only [Matrix.mulVec, dotProduct, expSum_apply, Pi.smul_apply, smul_eq_mul] at hv hs1 ⊢
    linarith [hv, hs1, hcr]
  have hx_eq_1200 : x1 1200 = x2 1200 := by
    have h_a2 := klInfLB_a2_eq
    ext i
    have hi := congr_fun h_a2 i
    simp only [x1, x2, expSum_apply, sub_self, mul_zero, Real.exp_zero, one_mul,
      Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul,
      cr, c2, a2, a1, r, d, vss, vr] at hi ⊢
    simp only [sub_mul, mul_sub, add_mul, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_mul] at hi ⊢
    have hcomm : (∑ k : Fin 6, Real.exp (-(↑(klInfLBRZ k) / ↑(klInfLBDrZ k)) * 1200) *
          (↑(klInfLBA1Z k) / ↑klInfLBDa1Z * vecOfInt (klInfLBDdZ k) (klInfLBDZ k) i)) =
        ∑ k : Fin 6, ↑(klInfLBA1Z k) / ↑klInfLBDa1Z *
          Real.exp (-(↑(klInfLBRZ k) / ↑(klInfLBDrZ k)) * 1200) *
          vecOfInt (klInfLBDdZ k) (klInfLBDZ k) i :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    linarith [hi, hcomm]
  have hw_eq_1200 : w1 1200 = w2 1200 := by
    simp only [w1, w2, sub_self, mul_zero, Real.exp_zero, one_mul, mul_one, cr, c2]
    congr 1
    simp only [Finset.sum_add_distrib]
    have hcomm : (∑ k : Fin 6, Real.exp (-r k * 1200) * a1 k) =
        ∑ k : Fin 6, a1 k * Real.exp (-r k * 1200) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    linarith [hcomm]
  have htraj : IsOpenStateSpaceTraj (fun v ↦ A₀ *ᵥ v) compartmentalBw compartmentalCz x w z := by
    refine ⟨fun t ht ↦ ?_, ?_, fun _ _ ↦ rfl⟩
    · rcases lt_trichotomy t 1200 with hlt | rfl | hgt
      · have h_ev_x : x =ᶠ[𝓝 t] x1 :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by simp [x, hs.le]
        have h_eq_x : x t = x1 t := by simp [x, hlt.le]
        have h_eq_w : w t = w1 t := by simp [w, hlt.le]
        rw [h_eq_x, h_eq_w]
        exact ((hx1_deriv t).congr_of_eventuallyEq h_ev_x).hasDerivWithinAt
      · have h_left : HasDerivWithinAt x (A₀ *ᵥ x1 1200 + compartmentalBw *ᵥ w1 1200)
            (Set.Iic 1200) 1200 :=
          (hx1_deriv 1200).hasDerivWithinAt.congr
            (fun s (hs : s ≤ 1200) ↦ by simp [x, hs]) (by simp [x])
        have h_right : HasDerivWithinAt x (A₀ *ᵥ x2 1200 + compartmentalBw *ᵥ w2 1200)
            (Set.Ici 1200) 1200 :=
          (hx2_deriv 1200).hasDerivWithinAt.congr (fun s hs ↦ by
            rcases eq_or_lt_of_le hs with rfl | hgt'
            · simp [x, hx_eq_1200]
            · simp [x, not_le.mpr hgt']) (by simp [x, hx_eq_1200])
        rw [← hx_eq_1200, ← hw_eq_1200] at h_right
        have h_univ := h_left.union h_right
        rw [Set.Iic_union_Ici] at h_univ
        have h_at := hasDerivWithinAt_univ.mp h_univ
        simpa [x, w] using h_at.hasDerivWithinAt
      · have h_ev_x : x =ᶠ[𝓝 t] x2 :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by simp [x, not_le.mpr hs]
        have h_eq_x : x t = x2 t := by simp [x, not_le.mpr hgt]
        have h_eq_w : w t = w2 t := by simp [w, not_le.mpr hgt]
        rw [h_eq_x, h_eq_w]
        exact ((hx2_deriv t).congr_of_eventuallyEq h_ev_x).hasDerivWithinAt
    · simp only [x, show (0 : ℝ) ≤ 1200 by norm_num, ↓reduceIte, x1]
      ext i
      have hi := congr_fun klInfLB_a1_eq i
      simp only [expSum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
        Pi.neg_apply, Pi.zero_apply, mul_zero, Real.exp_zero, one_mul] at hi ⊢
      linarith
  have htraj0 : IsOpenStateSpaceTraj (fun v ↦ A₀ *ᵥ v) compartmentalBw compartmentalCz 0 0 0 :=
    ⟨fun _ _ ↦ (hasDerivWithinAt_const _ _ 0).congr_deriv (by simp), rfl, fun _ _ ↦ by simp⟩
  have hr_pos : ∀ k : Fin 6, 0 < r k := klInfLB_rates_pos
  have hnorm_smul_ones : ∀ s : ℝ, ‖s • ones‖ = |s| := fun s ↦ by
    rw [norm_smul, Real.norm_eq_abs, show ‖ones‖ = 1 from by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> simp [ones]
      · simpa [ones] using norm_le_pi_norm ones 0, mul_one]
  have hw_le : linftySignalNorm (w - 0) ≤ ENNReal.ofReal (1003 / 1000) := by
    rw [sub_zero, linftySignalNorm_le_ofReal_iff _ (by norm_num)]
    intro t ht
    by_cases ht1 : t ≤ 1200
    · simp only [w, ht1, ↓reduceIte, w1, hnorm_smul_ones]
      have ha1 := klInfLB_a1_abs_sum_le
      have hsum : |∑ k : Fin 6, Real.exp (-r k * t) * a1 k| ≤ 1 / 1000 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun k _ ↦ ?_) ha1)
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr_pos k).le) ht))
      have htri : |-1 + ∑ k : Fin 6, Real.exp (-r k * t) * a1 k| ≤
          |-1| + |∑ k : Fin 6, Real.exp (-r k * t) * a1 k| := abs_add_le _ _
      rw [abs_neg, abs_one] at htri
      linarith
    · have ht2 : 0 ≤ t - 1200 := by linarith
      simp only [w, ht1, ↓reduceIte, w2, hnorm_smul_ones]
      let u := t - 1200
      have he_r : ∀ k, Real.exp (-r k * u) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr_pos k).le) ht2)⟩
      have he_50 : Real.exp (-50 * u) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
      have he_T : ∀ k, Real.exp (-r k * 1200) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr_pos k).le) (by norm_num))⟩
      have hrearr : 1 + cr * Real.exp (-50 * u) + ∑ k : Fin 6, Real.exp (-r k * u) * c2 k =
          (1 - 2 * Real.exp (-50 * u)) +
            (∑ k : Fin 6, a2 k * (Real.exp (-r k * u) - Real.exp (-50 * u))) +
            (∑ k : Fin 6, a1 k * Real.exp (-r k * 1200) * Real.exp (-r k * u)) := by
        simp only [cr, c2, sub_mul, mul_add, Finset.sum_add_distrib]
        have h2_sum : (∑ k : Fin 6, Real.exp (-r k * u) * a2 k) -
              (∑ k : Fin 6, a2 k) * Real.exp (-50 * u) =
            ∑ k : Fin 6, a2 k * (Real.exp (-r k * u) - Real.exp (-50 * u)) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        have h3_sum : (∑ k : Fin 6, Real.exp (-r k * u) * (a1 k * Real.exp (-r k * 1200))) =
            ∑ k : Fin 6, a1 k * Real.exp (-r k * 1200) * Real.exp (-r k * u) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
        linarith [h2_sum, h3_sum]
      rw [hrearr]
      have h1 : |1 - 2 * Real.exp (-50 * u)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [he_50.2], by linarith [he_50.1]⟩
      have h2 : |∑ k : Fin 6, a2 k * (Real.exp (-r k * u) - Real.exp (-50 * u))| ≤ 2 / 1000 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun k _ ↦ ?_)
          klInfLB_a2_abs_sum_le)
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (abs_le.mpr ⟨by linarith [(he_r k).1, he_50.2], by linarith [(he_r k).2, he_50.1]⟩)
      have h3 : |∑ k : Fin 6, a1 k * Real.exp (-r k * 1200) * Real.exp (-r k * u)| ≤ 1 / 1000 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun k _ ↦ ?_)
          klInfLB_a1_abs_sum_le)
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
          (he_r k).2).trans (mul_le_of_le_one_right (abs_nonneg _) (he_T k).2)
      exact (abs_add_three _ _ _).trans (by linarith)
  have hw_inf : IsLinftyVecSignal (w - 0) := hw_le.trans_lt ENNReal.ofReal_lt_top
  have hw_pos : 0 < linftySignalNorm (w - 0) := by
    have h0 : (999 / 1000 : ℝ) ≤ ‖(w - 0) 0‖ := by
      simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, w, show (0 : ℝ) ≤ 1200 by norm_num,
        ↓reduceIte, w1, mul_zero, Real.exp_zero, one_mul]
      rw [hnorm_smul_ones]
      have hsum : |∑ k : Fin 6, a1 k| ≤ 1 / 1000 :=
        (Finset.abs_sum_le_sum_abs _ _).trans klInfLB_a1_abs_sum_le
      linarith [(abs_le.mp hsum).2, neg_le_abs (-1 + ∑ k : Fin 6, a1 k)]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num))
      ((ENNReal.ofReal_le_ofReal h0).trans
        (le_iSup (fun s : Set.Ici (0 : ℝ) ↦ ENNReal.ofReal ‖(w - 0) s‖) ⟨0, le_rfl⟩))
  have hET : ∀ k : Fin 6, 0 ≤ Real.exp (-r k * 1200) ∧
      Real.exp (-r k * 1200) ≤ (klInfLBETHiZ k : ℝ) / 1000000 := fun k ↦ by
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [show (-r k * 1200) = -(r k * 1200) by ring]
    exact (exp_neg_le_inv_sum_pow (x := r k * 1200) (mul_nonneg (hr_pos k).le (by norm_num))
      10).trans (by simpa [mul_comm (1200 : ℝ)] using klInfLB_eTHi_bound k)
  have hEtau : ∀ k : Fin 6, (klInfLBEtauLoZ k : ℝ) / 1000000 ≤ Real.exp (-r k * 12) ∧
      Real.exp (-r k * 12) ≤ (klInfLBEtauHiZ k : ℝ) / 1000000 := fun k ↦ by
    constructor
    · fin_cases k
      · rw [klInfLB_etauLo_lt4 (by decide) (by decide)]; exact (Real.exp_pos _).le
      · rw [klInfLB_etauLo_lt4 (by decide) (by decide)]; exact (Real.exp_pos _).le
      · rw [klInfLB_etauLo_lt4 (by decide) (by decide)]; exact (Real.exp_pos _).le
      · rw [klInfLB_etauLo_lt4 (by decide) (by decide)]; exact (Real.exp_pos _).le
      · change (klInfLBEtauLoZ 4 : ℝ) / 1000000 ≤ Real.exp (-r 4 * 12)
        have hr4 : r 4 = 25 / 59 := klInfLB_r4_eq
        rw [klInfLB_etauLo_4, show (-r 4 * 12) = -(25 / 59 * 12 : ℝ) by rw [hr4]; ring]
        exact le_trans (by norm_num) (pow_one_sub_le_exp_neg 20 (by norm_num) (by norm_num))
      · change (klInfLBEtauLoZ 5 : ℝ) / 1000000 ≤ Real.exp (-r 5 * 12)
        have hr5 : r 5 = 1 / 424 := klInfLB_r5_eq
        rw [klInfLB_etauLo_5, show (-r 5 * 12) = -(1 / 424 * 12 : ℝ) by rw [hr5]; ring]
        exact le_trans (by norm_num) (pow_one_sub_le_exp_neg 100 (by norm_num) (by norm_num))
    · rw [show (-r k * 12) = -(r k * 12) by ring]
      exact (exp_neg_le_inv_sum_pow (x := r k * 12) (mul_nonneg (hr_pos k).le (by norm_num))
        10).trans (by simpa [mul_comm (12 : ℝ)] using klInfLB_etauHi_bound k)
  have hEr : 0 ≤ Real.exp (-50 * 12) ∧ Real.exp (-50 * 12) ≤ 1 / 1000000 := by
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [show (-50 * 12 : ℝ) = -(50 * 12) by norm_num]
    exact (exp_neg_le_inv_sum_pow (x := 50 * 12) (by norm_num) 3).trans (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have hz_ge : (360 / 100 : ℝ) ≤ ‖(z - 0) 1212‖ := by
    have hz1212 : z 1212 0 = vss 4 + (-2 - ∑ k : Fin 6, a2 k) * Real.exp (-50 * 12) * vr 4 +
        ∑ k : Fin 6, ((a2 k + a1 k * Real.exp (-r k * 1200)) * d k 4) * Real.exp (-r k * 12) := by
      have hcz : z 1212 0 = x2 1212 4 := by
        simp [z, x, show ¬(1212 : ℝ) ≤ 1200 by norm_num, compartmentalCz, dotProduct,
          Fin.sum_univ_six]
      rw [hcz]
      simp only [x2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, expSum_apply, cr, c2]
      norm_num
      congr 1
      ext k
      ring
    have h_val : (360 / 100 : ℝ) ≤ (z - 0) 1212 0 := by
      simpa using (klInfLB_z_ge _ _ _ hET hEtau hEr).trans_eq hz1212.symm
    exact h_val.trans ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
      (norm_le_pi_norm ((z - 0) 1212) 0)))
  have hz_norm : ENNReal.ofReal (360 / 100) ≤ linftySignalNorm (z - 0) :=
    (ENNReal.ofReal_le_ofReal hz_ge).trans
      (le_iSup (fun s : Set.Ici (0 : ℝ) ↦ ENNReal.ofReal ‖(z - 0) s‖) ⟨1212, by norm_num⟩)
  have hq : ENNReal.ofReal (354 / 100) ≤ linftySignalNorm (z - 0) / linftySignalNorm (w - 0) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hw_pos.ne') (Or.inl hw_inf.ne)]
    calc ENNReal.ofReal (354 / 100) * linftySignalNorm (w - 0)
        ≤ ENNReal.ofReal (354 / 100) * ENNReal.ofReal (1003 / 1000) := by gcongr
      _ = ENNReal.ofReal ((354 / 100) * (1003 / 1000)) := (ENNReal.ofReal_mul (by norm_num)).symm
      _ ≤ ENNReal.ofReal (360 / 100) := ENNReal.ofReal_le_ofReal (by norm_num)
      _ ≤ linftySignalNorm (z - 0) := hz_norm
  exact hq.trans (le_sSup ⟨w, z, 0, 0, ⟨x, htraj⟩, ⟨0, htraj0⟩, hw_inf, hw_pos, rfl⟩)

private lemma aestronglyMeasurable_vecL1Norm_local {ι : Type*} [Fintype ι] {w : ℝ → ι → ℝ}
    {μ : Measure ℝ} (hw : AEStronglyMeasurable w μ) :
    AEStronglyMeasurable (fun t ↦ vecL1Norm (w t)) μ := by
  rw [show (fun t ↦ vecL1Norm (w t)) = ∑ i : ι, fun t ↦ |w t i| from by ext t; simp [vecL1Norm_def]]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
    (continuous_abs.comp (continuous_apply i)).comp_aestronglyMeasurable hw

/-- Desoer–Vidyasagar incremental `ℒ₁` small-gain theorem (lines 1723–1730): if
`loneIncrGainRel R ≤ ENNReal.ofReal γ`, `R` preserves zero-`ℒ₁`-norm input differences,
`d₁ - d₂` is measurable on `[0, ∞)`, and the feedback difference satisfies
`|w₁(t) - w₂(t)|₁ ≤ |d₁(t) - d₂(t)|₁ + δ_leak * |z₁(t) - z₂(t)|₁` for `t ≥ 0` with
`γ * δ_leak < 1`, then the closed-loop incremental `ℒ₁` gain from `d` to `z` is at most
`γ / (1 - γ * δ_leak)`. -/
theorem incremental_lone_small_gain_stability
    {n_w n_z : Type*} [Fintype n_w] [Fintype n_z]
    {R : (ℝ → n_w → ℝ) → (ℝ → n_z → ℝ) → Prop} {γ δ_leak : ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ_leak) (hsg : γ * δ_leak < 1)
    (hR : loneIncrGainRel R ≤ ENNReal.ofReal γ)
    (hzero : ∀ w₁ z₁ w₂ z₂, R w₁ z₁ → R w₂ z₂ →
      l1SignalNorm (w₁ - w₂) = 0 → l1SignalNorm (z₁ - z₂) = 0)
    {w₁ d₁ w₂ d₂ : ℝ → n_w → ℝ} {z₁ z₂ : ℝ → n_z → ℝ}
    (hr₁ : R w₁ z₁) (hr₂ : R w₂ z₂)
    (hw_L1 : IsL1VecSignal (w₁ - w₂))
    (hd_meas : AEStronglyMeasurable (d₁ - d₂) (volume.restrict (Set.Ici 0)))
    (hleak : ∀ t ≥ 0,
      vecL1Norm (w₁ t - w₂ t) ≤ vecL1Norm (d₁ t - d₂ t) + δ_leak * vecL1Norm (z₁ t - z₂ t)) :
    l1SignalNorm (z₁ - z₂) ≤
      ENNReal.ofReal (γ / (1 - γ * δ_leak)) * l1SignalNorm (d₁ - d₂) := by
  have hz_le : l1SignalNorm (z₁ - z₂) ≤ ENNReal.ofReal γ * l1SignalNorm (w₁ - w₂) := by
    rcases eq_or_ne (l1SignalNorm (w₁ - w₂)) 0 with hw0 | hw_ne
    · rw [hw0, mul_zero]; exact le_of_eq (hzero w₁ z₁ w₂ z₂ hr₁ hr₂ hw0)
    · exact (loneIncrGainRel_le_ofReal_iff R γ).mp hR w₁ z₁ w₂ z₂ hr₁ hr₂ hw_L1
        (pos_iff_ne_zero.mpr hw_ne)
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simp only [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero] at hz_le
    simp [hz_le]
  by_cases hD_top : l1SignalNorm (d₁ - d₂) = ⊤
  · have hpos : 0 < γ / (1 - γ * δ_leak) := div_pos hγ_pos (sub_pos.mpr hsg)
    rw [hD_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']
    exact le_top
  have hw_le : l1SignalNorm (w₁ - w₂) ≤
      l1SignalNorm (d₁ - d₂) + ENNReal.ofReal δ_leak * l1SignalNorm (z₁ - z₂) := by
    have hd_aem : AEMeasurable (fun t ↦ ENNReal.ofReal (vecL1Norm ((d₁ - d₂) t)))
        (volume.restrict (Set.Ici 0)) :=
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (aestronglyMeasurable_vecL1Norm_local hd_meas).aemeasurable)
    calc l1SignalNorm (w₁ - w₂)
        ≤ ∫⁻ t in Set.Ici (0 : ℝ),
            (ENNReal.ofReal (vecL1Norm ((d₁ - d₂) t)) +
              ENNReal.ofReal δ_leak * ENNReal.ofReal (vecL1Norm ((z₁ - z₂) t))) := by
          rw [l1SignalNorm_def]
          refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ici
            (ae_of_all _ fun t ht ↦ ?_)
          rw [← ENNReal.ofReal_mul hδ,
            ← ENNReal.ofReal_add (vecL1Norm_nonneg _)
              (mul_nonneg hδ (vecL1Norm_nonneg _))]
          exact ENNReal.ofReal_le_ofReal (hleak t ht)
      _ = l1SignalNorm (d₁ - d₂) + ENNReal.ofReal δ_leak * l1SignalNorm (z₁ - z₂) := by
          rw [MeasureTheory.lintegral_add_left' hd_aem,
            MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rfl
  have hz_fin : l1SignalNorm (z₁ - z₂) ≠ ⊤ :=
    (hz_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw_L1.2)).ne
  set D : ℝ := (l1SignalNorm (d₁ - d₂)).toReal
  set W : ℝ := (l1SignalNorm (w₁ - w₂)).toReal
  set Z : ℝ := (l1SignalNorm (z₁ - z₂)).toReal
  have hD_eq : l1SignalNorm (d₁ - d₂) = ENNReal.ofReal D := (ENNReal.ofReal_toReal hD_top).symm
  have hW_eq : l1SignalNorm (w₁ - w₂) = ENNReal.ofReal W := (ENNReal.ofReal_toReal hw_L1.2.ne).symm
  have hZ_eq : l1SignalNorm (z₁ - z₂) = ENNReal.ofReal Z := (ENNReal.ofReal_toReal hz_fin).symm
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hz_real : Z ≤ γ * W := by
    rw [hZ_eq, hW_eq, ← ENNReal.ofReal_mul hγ_pos.le,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hγ_pos.le hW0)] at hz_le
    exact hz_le
  have hw_real : W ≤ D + δ_leak * Z := by
    rw [hW_eq, hD_eq, hZ_eq, ← ENNReal.ofReal_mul hδ,
      ← ENNReal.ofReal_add hD0 (mul_nonneg hδ hZ0),
      ENNReal.ofReal_le_ofReal_iff (add_nonneg hD0 (mul_nonneg hδ hZ0))] at hw_le
    exact hw_le
  have hden : 0 < 1 - γ * δ_leak := sub_pos.mpr hsg
  have hW_bound : (1 - γ * δ_leak) * W ≤ D := by nlinarith
  have hZ_bound : Z ≤ (γ / (1 - γ * δ_leak)) * D := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    nlinarith
  rw [hZ_eq, hD_eq, ← ENNReal.ofReal_mul (div_nonneg hγ_pos.le hden.le)]
  exact ENNReal.ofReal_le_ofReal hZ_bound

/-- Desoer–Vidyasagar incremental `ℒ_∞` small-gain theorem (lines 1723–1730): if
`linftyIncrGainRel R ≤ ENNReal.ofReal γ`, `R` preserves zero-`ℒ_∞`-norm input differences,
and the feedback difference satisfies
`‖w₁(t) - w₂(t)‖ ≤ ‖d₁(t) - d₂(t)‖ + δ_leak * ‖z₁(t) - z₂(t)‖` for `t ≥ 0` with
`γ * δ_leak < 1`, then the closed-loop incremental `ℒ_∞` gain from `d` to `z` is at most
`γ / (1 - γ * δ_leak)`. -/
theorem incremental_linfty_small_gain_stability
    {n_w n_z : Type*} [Fintype n_w] [Fintype n_z]
    {R : (ℝ → n_w → ℝ) → (ℝ → n_z → ℝ) → Prop} {γ δ_leak : ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ_leak) (hsg : γ * δ_leak < 1)
    (hR : linftyIncrGainRel R ≤ ENNReal.ofReal γ)
    (hzero : ∀ w₁ z₁ w₂ z₂, R w₁ z₁ → R w₂ z₂ →
      linftySignalNorm (w₁ - w₂) = 0 → linftySignalNorm (z₁ - z₂) = 0)
    {w₁ d₁ w₂ d₂ : ℝ → n_w → ℝ} {z₁ z₂ : ℝ → n_z → ℝ}
    (hr₁ : R w₁ z₁) (hr₂ : R w₂ z₂)
    (hw_inf : IsLinftyVecSignal (w₁ - w₂))
    (hleak : ∀ t ≥ 0, ‖w₁ t - w₂ t‖ ≤ ‖d₁ t - d₂ t‖ + δ_leak * ‖z₁ t - z₂ t‖) :
    linftySignalNorm (z₁ - z₂) ≤
      ENNReal.ofReal (γ / (1 - γ * δ_leak)) * linftySignalNorm (d₁ - d₂) := by
  have hz_le : linftySignalNorm (z₁ - z₂) ≤ ENNReal.ofReal γ * linftySignalNorm (w₁ - w₂) := by
    rcases eq_or_ne (linftySignalNorm (w₁ - w₂)) 0 with hw0 | hw_ne
    · rw [hw0, mul_zero]; exact le_of_eq (hzero w₁ z₁ w₂ z₂ hr₁ hr₂ hw0)
    · exact (linftyIncrGainRel_le_ofReal_iff R γ).mp hR w₁ z₁ w₂ z₂ hr₁ hr₂ hw_inf
        (pos_iff_ne_zero.mpr hw_ne)
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simp only [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero] at hz_le
    simp [hz_le]
  by_cases hD_top : linftySignalNorm (d₁ - d₂) = ⊤
  · have hpos : 0 < γ / (1 - γ * δ_leak) := div_pos hγ_pos (sub_pos.mpr hsg)
    rw [hD_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']
    exact le_top
  have hw_le : linftySignalNorm (w₁ - w₂) ≤
      linftySignalNorm (d₁ - d₂) + ENNReal.ofReal δ_leak * linftySignalNorm (z₁ - z₂) := by
    rw [linftySignalNorm_def]
    refine iSup_le fun t ↦ ?_
    calc ENNReal.ofReal ‖(w₁ - w₂) t‖
        ≤ ENNReal.ofReal (‖(d₁ - d₂) t‖ + δ_leak * ‖(z₁ - z₂) t‖) :=
          ENNReal.ofReal_le_ofReal (hleak t t.2)
      _ = ENNReal.ofReal ‖(d₁ - d₂) t‖ + ENNReal.ofReal δ_leak * ENNReal.ofReal ‖(z₁ - z₂) t‖ := by
          rw [ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _)),
            ENNReal.ofReal_mul hδ]
      _ ≤ linftySignalNorm (d₁ - d₂) + ENNReal.ofReal δ_leak * linftySignalNorm (z₁ - z₂) :=
          add_le_add
            (le_iSup (fun s : Set.Ici (0 : ℝ) ↦ ENNReal.ofReal ‖(d₁ - d₂) s‖) t)
            (mul_le_mul_right
              (le_iSup (fun s : Set.Ici (0 : ℝ) ↦ ENNReal.ofReal ‖(z₁ - z₂) s‖) t) _)
  have hz_fin : linftySignalNorm (z₁ - z₂) ≠ ⊤ :=
    (hz_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw_inf)).ne
  set D : ℝ := (linftySignalNorm (d₁ - d₂)).toReal
  set W : ℝ := (linftySignalNorm (w₁ - w₂)).toReal
  set Z : ℝ := (linftySignalNorm (z₁ - z₂)).toReal
  have hD_eq : linftySignalNorm (d₁ - d₂) = ENNReal.ofReal D :=
    (ENNReal.ofReal_toReal hD_top).symm
  have hW_eq : linftySignalNorm (w₁ - w₂) = ENNReal.ofReal W :=
    (ENNReal.ofReal_toReal hw_inf.ne).symm
  have hZ_eq : linftySignalNorm (z₁ - z₂) = ENNReal.ofReal Z :=
    (ENNReal.ofReal_toReal hz_fin).symm
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hz_real : Z ≤ γ * W := by
    rw [hZ_eq, hW_eq, ← ENNReal.ofReal_mul hγ_pos.le,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hγ_pos.le hW0)] at hz_le
    exact hz_le
  have hw_real : W ≤ D + δ_leak * Z := by
    rw [hW_eq, hD_eq, hZ_eq, ← ENNReal.ofReal_mul hδ,
      ← ENNReal.ofReal_add hD0 (mul_nonneg hδ hZ0),
      ENNReal.ofReal_le_ofReal_iff (add_nonneg hD0 (mul_nonneg hδ hZ0))] at hw_le
    exact hw_le
  have hden : 0 < 1 - γ * δ_leak := sub_pos.mpr hsg
  have hW_bound : (1 - γ * δ_leak) * W ≤ D := by nlinarith
  have hZ_bound : Z ≤ (γ / (1 - γ * δ_leak)) * D := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    nlinarith
  rw [hZ_eq, hD_eq, ← ENNReal.ofReal_mul (div_nonneg hγ_pos.le hden.le)]
  exact ENNReal.ofReal_le_ofReal hZ_bound

/-- Free-initial-state trajectory predicate for Eq. (6):
`ẋ(t) = f(x(t)) + B w(t)` and `z(t) = C x(t)` on `[0, ∞)`, allowing arbitrary `x(0)`. -/
@[expose] def IsStateSpaceTraj {n n_w n_z : Type*} [Fintype n] [Fintype n_w]
    (f : (n → ℝ) → (n → ℝ)) (B : Matrix n n_w ℝ) (C : Matrix n_z n ℝ)
    (x : ℝ → n → ℝ) (w : ℝ → n_w → ℝ) (z : ℝ → n_z → ℝ) : Prop :=
  (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t) + B *ᵥ w t) (Set.Ici 0) t) ∧
    ∀ t ∈ Set.Ici (0 : ℝ), z t = C *ᵥ x t

theorem IsStateSpaceTraj.continuousOn_state {n n_w n_z : Type*} [Fintype n] [Fintype n_w]
    {f : (n → ℝ) → (n → ℝ)} {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ}
    {x : ℝ → n → ℝ} {w : ℝ → n_w → ℝ} {z : ℝ → n_z → ℝ}
    (htraj : IsStateSpaceTraj f B C x w z) : ContinuousOn x (Set.Ici 0) :=
  fun t ht ↦ (htraj.1 t ht).continuousWithinAt

theorem IsStateSpaceTraj.continuousOn_output {n n_w n_z : Type*} [Fintype n] [Fintype n_w]
    {f : (n → ℝ) → (n → ℝ)} {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ}
    {x : ℝ → n → ℝ} {w : ℝ → n_w → ℝ} {z : ℝ → n_z → ℝ}
    (htraj : IsStateSpaceTraj f B C x w z) : ContinuousOn z (Set.Ici 0) := by
  have hmul : Continuous fun v : n → ℝ ↦ C *ᵥ v := continuous_pi fun i ↦
    continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
  exact (hmul.comp_continuousOn htraj.continuousOn_state).congr fun t ht ↦ htraj.2 t ht

theorem IsOpenStateSpaceTraj.toIsStateSpaceTraj {n n_w n_z : Type*} [Fintype n] [Fintype n_w]
    {f : (n → ℝ) → (n → ℝ)} {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ}
    {x : ℝ → n → ℝ} {w : ℝ → n_w → ℝ} {z : ℝ → n_z → ℝ}
    (htraj : IsOpenStateSpaceTraj f B C x w z) : IsStateSpaceTraj f B C x w z :=
  ⟨htraj.1, htraj.2.2⟩

/-- Certified polyhedral V-representation matrix for the Table 1 `ℒ₁` compartmental controller. -/
@[expose] noncomputable def compartmentalKLoneV : Matrix (Fin 6) (Fin 9 ⊕ Fin 9) ℝ :=
  hStack (matOfInt klOneDV klOneVhZ) (-matOfInt klOneDV klOneVhZ)

/-- Output scaling constant `η_z > 0` for the certified Table 1 `ℒ₁` polyhedral storage function. -/
@[expose] noncomputable def compartmentalKLoneEtaZ : ℝ := (klOneEzZ : ℝ) / klOneDEz

theorem compartmentalKLoneV_zero_mem_interior :
    (0 : Fin 6 → ℝ) ∈ interior (vRepSet compartmentalKLoneV) :=
  klOne_zero_mem_interior

theorem compartmentalKLoneEtaZ_pos : 0 < compartmentalKLoneEtaZ :=
  klOne_isLoneGainFeasible.eta_z_pos

/-- Direct closed-loop incremental `ℒ₁` small-gain leak-robustness theorem (lines 1723–1730):
for any vector field `f` admitting the 2-vertex polyhedral relaxation
`![compartmentalClosedLoopA compartmentalKLone (1 / 2),
  compartmentalClosedLoopA compartmentalKLone 1]`
(covering all `σ ∈ [0.5, 1]`), arbitrary-initial-state trajectories under leak feedback plus
external disturbances `d₁, d₂` satisfying
`vecL1Norm (w₁ t - w₂ t) ≤ vecL1Norm (d₁ t - d₂ t) + (4 / 10) * |(z₁ t - z₂ t) 0|`
obey the closed-loop incremental `ℒ₁` input–output gain bound `≤ γ / (1 - 0.4 γ)` with `γ = 2.47`
together with uniform polyhedral storage boundedness for all `t ≥ 0` (without assuming a priori
`IsL1VecSignal (w₁ - w₂)`). -/
theorem compartmental_leak_small_gain_stability
    {f : (Fin 6 → ℝ) → (Fin 6 → ℝ)}
    (hf : HasDiffPolyhedralRelaxation f
      ![compartmentalClosedLoopA compartmentalKLone (1 / 2),
        compartmentalClosedLoopA compartmentalKLone 1])
    {x₁ x₂ : ℝ → Fin 6 → ℝ} {w₁ d₁ w₂ d₂ : ℝ → Fin 5 → ℝ} {z₁ z₂ : ℝ → Fin 1 → ℝ}
    (htraj₁ : IsStateSpaceTraj f compartmentalBw compartmentalCz x₁ w₁ z₁)
    (htraj₂ : IsStateSpaceTraj f compartmentalBw compartmentalCz x₂ w₂ z₂)
    (hd_meas : AEStronglyMeasurable (d₁ - d₂) (volume.restrict (Set.Ici 0)))
    (hleak : ∀ t ≥ 0,
      vecL1Norm (w₁ t - w₂ t) ≤ vecL1Norm (d₁ t - d₂ t) + (4 / 10 : ℝ) * |(z₁ t - z₂ t) 0|) :
    l1SignalNorm (z₁ - z₂) ≤
      ENNReal.ofReal (vRepGauge compartmentalKLoneV (x₁ 0 - x₂ 0) /
          (compartmentalKLoneEtaZ * (1 - (247 / 100) * (4 / 10)))) +
        ENNReal.ofReal ((247 / 100) / (1 - (247 / 100) * (4 / 10))) * l1SignalNorm (d₁ - d₂) ∧
      ∀ t ≥ 0,
        ENNReal.ofReal (vRepGauge compartmentalKLoneV (x₁ t - x₂ t) / compartmentalKLoneEtaZ) ≤
          ENNReal.ofReal (vRepGauge compartmentalKLoneV (x₁ 0 - x₂ 0) / compartmentalKLoneEtaZ) +
            ENNReal.ofReal (247 / 100) * l1SignalNorm (d₁ - d₂) := by
  by_cases hD_top : l1SignalNorm (d₁ - d₂) = ⊤
  · have hg1 : 0 < (247 / 100 : ℝ) / (1 - (247 / 100) * (4 / 10)) := by norm_num
    have hg2 : 0 < (247 / 100 : ℝ) := by norm_num
    refine ⟨?_, fun t _ ↦ ?_⟩
    · rw [hD_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hg1).ne', add_top]
      exact le_top
    · rw [hD_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hg2).ne', add_top]
      exact le_top
  have hd_L1 : IsL1VecSignal (d₁ - d₂) := ⟨hd_meas, lt_top_iff_ne_top.mpr hD_top⟩
  obtain ⟨hA1, _, hB, hC⟩ := compCert_eq
  let V := compartmentalKLoneV
  let η_w : ℝ := (klOneEwZ : ℝ) / klOneDEw
  let η_z : ℝ := compartmentalKLoneEtaZ
  have hV : (0 : Fin 6 → ℝ) ∈ interior (vRepSet V) := compartmentalKLoneV_zero_mem_interior
  have hFeas := klOne_isLoneGainFeasible
  have hpos : 0 < η_z := compartmentalKLoneEtaZ_pos
  have hf' : HasDiffPolyhedralRelaxation f klOneCertA := by rwa [hA1]
  let ψ : (Fin 6 → ℝ) → ℝ := fun v ↦ vRepGauge V v / η_z
  have hcont : ContinuousOn (fun t ↦ ψ (x₁ t - x₂ t)) (Set.Ici 0) :=
    ((continuous_vRepGauge hV).comp_continuousOn
      (htraj₁.continuousOn_state.sub htraj₂.continuousOn_state)).div_const η_z
  have hz_cont : ContinuousOn (fun t ↦ vecL1Norm (z₁ t - z₂ t)) (Set.Ici 0) := by
    have hcont_z : ContinuousOn (fun t ↦ z₁ t - z₂ t) (Set.Ici 0) :=
      htraj₁.continuousOn_output.sub htraj₂.continuousOn_output
    rw [show (fun t ↦ vecL1Norm (z₁ t - z₂ t)) = fun t ↦ |(z₁ t - z₂ t) 0| from
      funext fun t ↦ by simp [vecL1Norm_def]]
    exact continuous_abs.comp_continuousOn ((continuous_apply 0).comp_continuousOn hcont_z)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), ∃ d : ℝ,
      HasDerivWithinAt (fun s ↦ ψ (x₁ s - x₂ s)) d (Set.Ioi t) t ∧
      d ≤ -(1 - (247 / 100 : ℝ) * (4 / 10)) * vecL1Norm (z₁ t - z₂ t) +
        (247 / 100 : ℝ) * vecL1Norm (d₁ t - d₂ t) := fun t ht ↦ by
    have hx_deriv : HasDerivWithinAt (fun s ↦ x₁ s - x₂ s)
        (f (x₁ t) - f (x₂ t) + compCertB *ᵥ (w₁ t - w₂ t)) (Set.Ici 0) t :=
      ((htraj₁.1 t ht.le).sub (htraj₂.1 t ht.le)).congr_deriv (by
        rw [hB, Matrix.mulVec_sub]; abel)
    refine ⟨_, (hasDerivWithinAt_vRepGauge_Ici_zero hV ht.le hx_deriv).div_const η_z, ?_⟩
    have hdiss := div_le_div_of_nonneg_right
      (vRepDirDeriv_dissipation_of_isLoneGainFeasible hf' hV hFeas (x₁ t) (x₂ t) (w₁ t) (w₂ t))
      hpos.le
    have hdiss_rw : (-((klOneEzZ : ℝ) / klOneDEz) * vecL1Norm (compCertC *ᵥ (x₁ t - x₂ t)) +
          ((klOneEwZ : ℝ) / klOneDEw) * vecL1Norm (w₁ t - w₂ t)) / η_z =
        -vecL1Norm (z₁ t - z₂ t) + (η_w / η_z) * vecL1Norm (w₁ t - w₂ t) := by
      have hηz_eq : (klOneEzZ : ℝ) / klOneDEz = η_z := rfl
      have hηw_eq : (klOneEwZ : ℝ) / klOneDEw = η_w := rfl
      rw [hηz_eq, hηw_eq, Matrix.mulVec_sub, hC, htraj₁.2 t ht.le, htraj₂.2 t ht.le]
      field_simp [hpos.ne']
    have hw_le : (η_w / η_z) * vecL1Norm (w₁ t - w₂ t) ≤
        (247 / 100 : ℝ) * (vecL1Norm (d₁ t - d₂ t) + (4 / 10 : ℝ) * vecL1Norm (z₁ t - z₂ t)) := by
      refine mul_le_mul klOne_gain_le ?_ (vecL1Norm_nonneg _) (by norm_num)
      simpa [vecL1Norm_def] using hleak t ht.le
    linarith [hdiss, hdiss_rw, hw_le]
  have htrunc_all : ∀ T ≥ 0,
      ψ (x₁ T - x₂ T) - ψ (x₁ 0 - x₂ 0) ≤
        -(1 - (247 / 100 : ℝ) * (4 / 10)) * truncatedL1SignalNorm (z₁ - z₂) T +
          (247 / 100 : ℝ) * truncatedL1SignalNorm (d₁ - d₂) T := fun T hT ↦ by
    choose d hd using show ∀ t : ℝ, ∃ d : ℝ, t ∈ Set.Ioi (0 : ℝ) →
        HasDerivWithinAt (fun s ↦ ψ (x₁ s - x₂ s)) d (Set.Ioi t) t ∧
        d ≤ -(1 - (247 / 100 : ℝ) * (4 / 10)) * vecL1Norm (z₁ t - z₂ t) +
          (247 / 100 : ℝ) * vecL1Norm (d₁ t - d₂ t) from fun t ↦
      if ht : t ∈ Set.Ioi (0 : ℝ) then let ⟨d, hd⟩ := hderiv t ht; ⟨d, fun _ ↦ hd⟩
      else ⟨0, fun h ↦ absurd h ht⟩
    have hz_int : IntervalIntegrable (fun t ↦ vecL1Norm (z₁ t - z₂ t)) volume 0 T :=
      (hz_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
    have hd_int : IntervalIntegrable (fun t ↦ vecL1Norm (d₁ t - d₂ t)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hd_L1.integrableOn_vecL1Norm.mono_set fun s (hs : s ∈ Set.Ioc 0 T) ↦ hs.1.le)
    have hsub := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT
      (hcont.mono Set.Icc_subset_Ici_self) (fun t ht ↦ (hd t ht.1).1)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
        ((hz_int.const_mul (-(1 - (247 / 100 : ℝ) * (4 / 10)))).add
          (hd_int.const_mul (247 / 100 : ℝ))))
      fun t ht ↦ (hd t ht.1).2
    have hint_eq : (∫ t in (0 : ℝ)..T,
          -(1 - (247 / 100 : ℝ) * (4 / 10)) * vecL1Norm (z₁ t - z₂ t) +
            (247 / 100 : ℝ) * vecL1Norm (d₁ t - d₂ t)) =
        -(1 - (247 / 100 : ℝ) * (4 / 10)) * truncatedL1SignalNorm (z₁ - z₂) T +
          (247 / 100 : ℝ) * truncatedL1SignalNorm (d₁ - d₂) T := by
      rw [intervalIntegral.integral_add (hz_int.const_mul _) (hd_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp only [truncatedL1SignalNorm_def, Pi.sub_apply]
    exact hsub.trans_eq hint_eq
  have hD_eq : ENNReal.ofReal (l1SignalNorm (d₁ - d₂)).toReal = l1SignalNorm (d₁ - d₂) :=
    ENNReal.ofReal_toReal hD_top
  have hD0 : 0 ≤ (l1SignalNorm (d₁ - d₂)).toReal := ENNReal.toReal_nonneg
  have hψ0_nonneg : 0 ≤ ψ (x₁ 0 - x₂ 0) := div_nonneg (vRepGauge_nonneg V _) hpos.le
  constructor
  · have htrunc_z : ∀ T ≥ 0,
        truncatedL1SignalNorm (z₁ - z₂) T ≤
          ψ (x₁ 0 - x₂ 0) / (1 - (247 / 100 : ℝ) * (4 / 10)) +
            ((247 / 100 : ℝ) / (1 - (247 / 100) * (4 / 10))) *
              (l1SignalNorm (d₁ - d₂)).toReal := fun T hT ↦ by
      have h1 := htrunc_all T hT
      have h2 : 0 ≤ ψ (x₁ T - x₂ T) := div_nonneg (vRepGauge_nonneg V _) hpos.le
      have h3 : truncatedL1SignalNorm (d₁ - d₂) T ≤ (l1SignalNorm (d₁ - d₂)).toReal :=
        truncatedL1SignalNorm_le_toReal_l1SignalNorm hd_L1 hT
      have h4 : (1 - (247 / 100 : ℝ) * (4 / 10)) * truncatedL1SignalNorm (z₁ - z₂) T ≤
          ψ (x₁ 0 - x₂ 0) + (247 / 100 : ℝ) * (l1SignalNorm (d₁ - d₂)).toReal := by linarith
      have hden : (0 : ℝ) < 1 - (247 / 100 : ℝ) * (4 / 10) := by norm_num
      have h5 : truncatedL1SignalNorm (z₁ - z₂) T ≤
          (ψ (x₁ 0 - x₂ 0) + (247 / 100 : ℝ) * (l1SignalNorm (d₁ - d₂)).toReal) /
            (1 - (247 / 100 : ℝ) * (4 / 10)) := (le_div_iff₀' hden).mpr h4
      linarith [show (ψ (x₁ 0 - x₂ 0) + (247 / 100 : ℝ) * (l1SignalNorm (d₁ - d₂)).toReal) /
          (1 - (247 / 100 : ℝ) * (4 / 10)) =
          ψ (x₁ 0 - x₂ 0) / (1 - (247 / 100 : ℝ) * (4 / 10)) +
            ((247 / 100 : ℝ) / (1 - (247 / 100) * (4 / 10))) *
              (l1SignalNorm (d₁ - d₂)).toReal by ring]
    have hz_bound := l1SignalNorm_le_of_forall_truncated_le (z₁ - z₂)
      (fun T hT ↦ (hz_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT) htrunc_z
    refine hz_bound.trans_eq ?_
    rw [ENNReal.ofReal_add (div_nonneg hψ0_nonneg (by norm_num))
        (mul_nonneg (by norm_num) hD0),
      ENNReal.ofReal_mul (by norm_num), hD_eq, div_div]
  · intro t ht
    have h1 := htrunc_all t ht
    have h2 : 0 ≤ truncatedL1SignalNorm (z₁ - z₂) t := by
      rw [truncatedL1SignalNorm_def]
      exact intervalIntegral.integral_nonneg ht fun s _ ↦ vecL1Norm_nonneg _
    have h3 : truncatedL1SignalNorm (d₁ - d₂) t ≤ (l1SignalNorm (d₁ - d₂)).toReal :=
      truncatedL1SignalNorm_le_toReal_l1SignalNorm hd_L1 ht
    have hψ_le :
        ψ (x₁ t - x₂ t) ≤ ψ (x₁ 0 - x₂ 0) + (247 / 100 : ℝ) * (l1SignalNorm (d₁ - d₂)).toReal := by
      nlinarith
    calc ENNReal.ofReal (vRepGauge V (x₁ t - x₂ t) / η_z)
        ≤ ENNReal.ofReal (ψ (x₁ 0 - x₂ 0) + (247 / 100 : ℝ) * (l1SignalNorm (d₁ - d₂)).toReal) :=
          ENNReal.ofReal_le_ofReal hψ_le
      _ = ENNReal.ofReal (ψ (x₁ 0 - x₂ 0)) +
            ENNReal.ofReal (247 / 100) * l1SignalNorm (d₁ - d₂) := by
          rw [ENNReal.ofReal_add hψ0_nonneg (mul_nonneg (by norm_num) hD0),
            ENNReal.ofReal_mul (by norm_num), hD_eq]

/-- Specialization of `compartmental_leak_small_gain_stability` to any leak-rate perturbation
`r : ℝ → ℝ` with `r t ∈ [0.6, 1.4]` and external disturbances `d₁, d₂`
(`wᵢ t = dᵢ t + ![0, 0, 0, 0, (1 - r t) * zᵢ t 0]`), allowing arbitrary initial states. -/
theorem compartmental_leak_rate_small_gain_stability
    {f : (Fin 6 → ℝ) → (Fin 6 → ℝ)}
    (hf : HasDiffPolyhedralRelaxation f
      ![compartmentalClosedLoopA compartmentalKLone (1 / 2),
        compartmentalClosedLoopA compartmentalKLone 1])
    {r : ℝ → ℝ} (hr : ∀ t ≥ 0, r t ∈ Set.Icc (6 / 10 : ℝ) (14 / 10))
    {x₁ x₂ : ℝ → Fin 6 → ℝ} {d₁ d₂ : ℝ → Fin 5 → ℝ} {z₁ z₂ : ℝ → Fin 1 → ℝ}
    (htraj₁ : IsStateSpaceTraj f compartmentalBw compartmentalCz x₁
      (fun t ↦ d₁ t + ![0, 0, 0, 0, (1 - r t) * (z₁ t 0)]) z₁)
    (htraj₂ : IsStateSpaceTraj f compartmentalBw compartmentalCz x₂
      (fun t ↦ d₂ t + ![0, 0, 0, 0, (1 - r t) * (z₂ t 0)]) z₂)
    (hd_meas : AEStronglyMeasurable (d₁ - d₂) (volume.restrict (Set.Ici 0))) :
    l1SignalNorm (z₁ - z₂) ≤
      ENNReal.ofReal (vRepGauge compartmentalKLoneV (x₁ 0 - x₂ 0) /
          (compartmentalKLoneEtaZ * (1 - (247 / 100) * (4 / 10)))) +
        ENNReal.ofReal ((247 / 100) / (1 - (247 / 100) * (4 / 10))) * l1SignalNorm (d₁ - d₂) ∧
      ∀ t ≥ 0,
        ENNReal.ofReal (vRepGauge compartmentalKLoneV (x₁ t - x₂ t) / compartmentalKLoneEtaZ) ≤
          ENNReal.ofReal (vRepGauge compartmentalKLoneV (x₁ 0 - x₂ 0) / compartmentalKLoneEtaZ) +
            ENNReal.ofReal (247 / 100) * l1SignalNorm (d₁ - d₂) := by
  refine compartmental_leak_small_gain_stability hf htraj₁ htraj₂ hd_meas fun t ht ↦ ?_
  have h1r : |1 - r t| ≤ (4 / 10 : ℝ) :=
    abs_le.mpr ⟨by linarith [(hr t ht).2], by linarith [(hr t ht).1]⟩
  have hsub : (d₁ t + ![0, 0, 0, 0, (1 - r t) * (z₁ t 0)]) -
      (d₂ t + ![0, 0, 0, 0, (1 - r t) * (z₂ t 0)]) =
      (d₁ t - d₂ t) + ![0, 0, 0, 0, (1 - r t) * (z₁ t 0 - z₂ t 0)] := by
    rw [add_sub_add_comm]
    congr 1
    ext i; fin_cases i <;> simp [mul_sub]
  have hleak_norm : vecL1Norm (![0, 0, 0, 0, (1 - r t) * (z₁ t 0 - z₂ t 0)] : Fin 5 → ℝ) =
      |1 - r t| * |(z₁ t - z₂ t) 0| := by
    simp [vecL1Norm_def, Fin.sum_univ_five, abs_mul]
  calc vecL1Norm ((d₁ t + ![0, 0, 0, 0, (1 - r t) * (z₁ t 0)]) -
        (d₂ t + ![0, 0, 0, 0, (1 - r t) * (z₂ t 0)]))
      = vecL1Norm ((d₁ t - d₂ t) + ![0, 0, 0, 0, (1 - r t) * (z₁ t 0 - z₂ t 0)]) := by
        rw [hsub]
    _ ≤ vecL1Norm (d₁ t - d₂ t) +
          vecL1Norm (![0, 0, 0, 0, (1 - r t) * (z₁ t 0 - z₂ t 0)] : Fin 5 → ℝ) :=
        vecL1Norm_add_le _ _
    _ ≤ vecL1Norm (d₁ t - d₂ t) + (4 / 10 : ℝ) * |(z₁ t - z₂ t) 0| := by
        rw [hleak_norm]
        exact add_le_add_right (mul_le_mul_of_nonneg_right h1r (abs_nonneg _)) _

/-- Open-trajectory (`x₁ 0 = x₂ 0 = 0`) specialization of
`compartmental_leak_rate_small_gain_stability`: pure closed-loop incremental `ℒ₁` gain bound
`l1SignalNorm (z₁ - z₂) ≤ ENNReal.ofReal (γ / (1 - 0.4 * γ)) * l1SignalNorm (d₁ - d₂)`
with `γ = 247 / 100`. -/
theorem compartmental_leak_rate_open_traj_lone_gain
    {f : (Fin 6 → ℝ) → (Fin 6 → ℝ)}
    (hf : HasDiffPolyhedralRelaxation f
      ![compartmentalClosedLoopA compartmentalKLone (1 / 2),
        compartmentalClosedLoopA compartmentalKLone 1])
    {r : ℝ → ℝ} (hr : ∀ t ≥ 0, r t ∈ Set.Icc (6 / 10 : ℝ) (14 / 10))
    {x₁ x₂ : ℝ → Fin 6 → ℝ} {d₁ d₂ : ℝ → Fin 5 → ℝ} {z₁ z₂ : ℝ → Fin 1 → ℝ}
    (htraj₁ : IsOpenStateSpaceTraj f compartmentalBw compartmentalCz x₁
      (fun t ↦ d₁ t + ![0, 0, 0, 0, (1 - r t) * (z₁ t 0)]) z₁)
    (htraj₂ : IsOpenStateSpaceTraj f compartmentalBw compartmentalCz x₂
      (fun t ↦ d₂ t + ![0, 0, 0, 0, (1 - r t) * (z₂ t 0)]) z₂)
    (hd_meas : AEStronglyMeasurable (d₁ - d₂) (volume.restrict (Set.Ici 0))) :
    l1SignalNorm (z₁ - z₂) ≤
      ENNReal.ofReal ((247 / 100) / (1 - (247 / 100) * (4 / 10))) * l1SignalNorm (d₁ - d₂) := by
  have h := (compartmental_leak_rate_small_gain_stability hf hr htraj₁.toIsStateSpaceTraj
    htraj₂.toIsStateSpaceTraj hd_meas).1
  simpa [htraj₁.2.1, htraj₂.2.1] using h

end CompartmentalSystem

end
end Papers.arxiv_2207_04334
