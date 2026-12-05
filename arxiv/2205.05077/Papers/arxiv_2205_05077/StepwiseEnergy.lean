module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Ngondiep, "Unconditional Stability Of
   A Two-Step Fourth-Order Modified Explicit Euler/Crank-Nicolson Approach For Solving
   Time-Variable Fractional Mobile-Immobile Advection-Dispersion Equation", arXiv:2205.05077,
   https://arxiv.org/abs/2205.05077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2205_05077.EnergyHelpers

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step-Wise Energy Estimates and Discrete Gronwall Recurrence

Formalizes the step-wise dispersion-energy inequalities at the initial step (`m = 1`),
odd half-steps (`2 * n + 1`), and Crank–Nicolson full steps (`2 * n + 2`), together with
the two-step recurrence (`maxStepEnergy_two_mul_step_le`) and discrete Gronwall lemma
(`gronwall_two_step`) from Section 3 of Eric Ngondiep (`arXiv:2205.05077v1`).

## Main declarations

- `maxStepEnergy_two_mul_step_le`, `gronwall_two_step`.

## Source correspondence

- `A_two_step_explicit_Euler_Crank_Nicolson_mobile_immobile_model.tex`:
  - Section 3 (`\label{52}`–`\label{79}`, Theorem `\ref{t}` proof): step-wise energy
    bounds and discrete Gronwall recurrence.
-/

public section

namespace Papers.arxiv_2205_05077

noncomputable section

open MeasureTheory NumericalAnalysis
open scoped ContDiff Topology

/-! ### 2. Step-Wise Energy Estimates and Discrete Gronwall Recurrence -/

section StepwiseEnergy

private lemma factor_step1_eq (h c α k s1 s2 s3 s4 s5 s6 : ℝ)
    (heq : c * (2 * (s1 - s2)) + 2 * α * (k * -s3) + s4 = 2 * ((1 - 2 * α) / 2 * k * s5) + 2 * s6) :
    c * (2 * (h * s1 - h * s2)) + 2 * α * (k * -(h * s3)) + h * s4 =
      2 * ((1 - 2 * α) / 2 * k * (h * s5)) + 2 * (h * s6) :=
  calc c * (2 * (h * s1 - h * s2)) + 2 * α * (k * -(h * s3)) + h * s4
      = h * (c * (2 * (s1 - s2)) + 2 * α * (k * -s3) + s4) := by ring
    _ = h * (2 * ((1 - 2 * α) / 2 * k * s5) + 2 * s6) := congrArg (h * ·) heq
    _ = 2 * ((1 - 2 * α) / 2 * k * (h * s5)) + 2 * (h * s6) := by ring

private lemma factor_step2_eq (h c α k s1 s2 s3 s4 s5 s6 s7 : ℝ)
    (heq : c * (2 * (s1 - s2)) + ((1 + 4 * α) / 2) * (k * -s3) +
        (1 / 2 : ℝ) * s4 + (1 / 2 : ℝ) * s5 =
        2 * ((1 - 4 * α) / 2 / 2 * k * s6) + 2 * s7) :
    c * (2 * (h * s1 - h * s2)) + ((1 + 4 * α) / 2) * (k * -(h * s3)) +
        (1 / 2 : ℝ) * (h * s4) + (1 / 2 : ℝ) * (h * s5) =
      2 * ((1 - 4 * α) / 2 / 2 * k * (h * s6)) + 2 * (h * s7) :=
  calc c * (2 * (h * s1 - h * s2)) + ((1 + 4 * α) / 2) * (k * -(h * s3)) +
          (1 / 2 : ℝ) * (h * s4) + (1 / 2 : ℝ) * (h * s5)
      = h * (c * (2 * (s1 - s2)) + ((1 + 4 * α) / 2) * (k * -s3) +
          (1 / 2 : ℝ) * s4 + (1 / 2 : ℝ) * s5) := by ring
    _ = h * (2 * ((1 - 4 * α) / 2 / 2 * k * s6) + 2 * s7) := congrArg (h * ·) heq
    _ = 2 * ((1 - 4 * α) / 2 / 2 * k * (h * s6)) + 2 * (h * s7) := by ring

private lemma stepEnergy_one_le {L₀ L T T_ext α βbar : ℝ} {M N : ℕ}
    {βt : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {u₀ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {U : ℕ → Fin (M + 1) → ℝ}
    (hL : L₀ < L) (hT : 0 < T) (hExt : T + α * gridStepT T N ≤ T_ext) (hM : 4 ≤ M) (hN : 0 < N)
    (hα : 0 < α) (hβ2 : βbar < 2)
    (hβt : ∀ t ∈ Set.Icc 0 T_ext, 0 < βt t ∧ βt t ≤ βbar)
    (hsol : IsMobileImmobilePdeSolOn L₀ L T_ext (fun _ t ↦ βt t) f u₀ g₁ g₂ u)
    (hU : IsTwoStepEulerCNSol L₀ L T M N α (fun _ t ↦ βt t) f u₀ g₁ g₂ U)
    (hbc2 : HasExactTwoLayerBC L₀ L T M N u U) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    stepEnergy h k α (gridError L₀ L T M N u U) 1 ≤
      gridNorm h (step0Residual L₀ L T M N α (fun _ t ↦ βt t) f u) ^ 2 := by
  intro h k
  set e := gridError L₀ L T M N u U
  set r₀ := step0Residual L₀ L T M N α (fun _ t ↦ βt t) f u
  have hh : 0 < h := gridStepX_pos hL (by omega)
  have hk : 0 < k := gridStepT_pos hT hN
  have hExt_le : T ≤ T_ext := by linarith [mul_pos hα hk]
  have hbc1 : HasHomogeneousTwoLayerBC (e 1) :=
    hasHomogeneousTwoLayerBC_gridError hL.le hT.le hExt_le hM hN hsol hU hbc2 (by omega : 1 ≤ 2 * N)
  set tα := gridNodeTShift k α 0
  have htα_cc : tα ∈ Set.Icc 0 T_ext :=
    Set.Ioc_subset_Icc_self (gridNodeTShift_mem_Ioc hT hN hα (Nat.zero_le _) hExt)
  have hβ0_le : βt tα ≤ βbar := (hβt tα htα_cc).2
  let d : ℕ → ℝ := fun _ ↦ 2 * α * thetaWeightInitAlpha k α (βt tα)
  have hd : ∀ j ∈ Finset.Icc 2 (M - 2), 0 ≤ d j := fun _ _ ↦ by
    dsimp [d]; rw [thetaWeightInitAlpha_def]
    exact mul_nonneg (by positivity) (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hk _).le
      (Real.Gamma_pos_of_pos (by linarith)).le)
      (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hα _).le))
  have heq := gridNormSq_add_mul_le_of_implicit_advDiff hh.le d hd
    (gridError_step0_eq hL.le hT hM hN hsol hU)
  rw [mul_assoc, gridInner_neg_discreteAdvDiffOp_self h hbc1, ← dispEnergy_def] at heq
  have hdisp_nn : 0 ≤ α * (k * dispEnergy h (e 1)) :=
    mul_nonneg hα.le (mul_nonneg hk.le (dispEnergy_nonneg hh.le hbc1))
  have hyoung : gridNorm h r₀ * gridNorm h (e 1) ≤
      (1 / 2 : ℝ) * gridNormSq h (e 1) + (1 / 2 : ℝ) * gridNorm h r₀ ^ 2 := by
    have hsq : 0 ≤ (gridNorm h (e 1) - gridNorm h r₀) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_gridNorm hh.le (e 1)] at hsq
    linarith
  have hstep_eq : stepEnergy h k α e 1 = gridNormSq h (e 1) + α * (k * dispEnergy h (e 1)) :=
    stepEnergy_odd h k α e 0
  rw [hstep_eq]; linarith

private lemma stepEnergy_two_mul_succ_le {L₀ L T T_ext α βbar : ℝ} {M N n : ℕ}
    {βt : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {u₀ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {U : ℕ → Fin (M + 1) → ℝ}
    (hL : L₀ < L) (hT : 0 < T) (hExt : T + α * gridStepT T N ≤ T_ext) (hM : 4 ≤ M) (hN : 0 < N)
    (hn1 : 1 ≤ n) (hnN : n < N) (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2)
    (hβ23 : βbar < 2 / 3) (hk0 : gridStepT T N ≤ stabilityK0 βbar)
    (hβt : ∀ t ∈ Set.Icc 0 T_ext, 0 < βt t ∧ βt t ≤ βbar)
    (hsol : IsMobileImmobilePdeSolOn L₀ L T_ext (fun _ t ↦ βt t) f u₀ g₁ g₂ u)
    (hU : IsTwoStepEulerCNSol L₀ L T M N α (fun _ t ↦ βt t) f u₀ g₁ g₂ U)
    (hbc2 : HasExactTwoLayerBC L₀ L T M N u U) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    let e := gridError L₀ L T M N u U
    stepEnergy h k α e (2 * n + 1) ≤
      (1 + (400 / 9 : ℝ) * k) * maxStepEnergy h k α e (2 * n) +
        100 * (L - L₀) ^ 2 *
          (gridNorm h (step1Residual L₀ L T M N α (fun _ t ↦ βt t) f u n) ^ 2 / k) := by
  intro h k e
  set r₁ := step1Residual L₀ L T M N α (fun _ t ↦ βt t) f u n
  have hh : 0 < h := gridStepX_pos hL (by omega)
  have hk : 0 < k := gridStepT_pos hT hN
  have hα0 : 0 < α := by linarith
  have hExt_le : T ≤ T_ext := by linarith [mul_pos hα0 hk]
  have hbc : ∀ m ≤ 2 * n + 1, HasHomogeneousTwoLayerBC (e m) := fun m hm ↦
    hasHomogeneousTwoLayerBC_gridError hL.le hT.le hExt_le hM hN hsol hU hbc2 (by omega)
  have he0 : e 0 = 0 := gridError_zero hL.le (by omega) hsol hU
  set βn := βt (gridNodeTShift k α (2 * n))
  have htn_cc : gridNodeTShift k α (2 * n) ∈ Set.Icc 0 T_ext :=
    Set.Ioc_subset_Icc_self (gridNodeTShift_mem_Ioc hT hN hα0 (by omega) hExt)
  have hβn0 : 0 < βn := (hβt _ htn_cc).1
  have hβn_le : βn ≤ βbar := (hβt _ htn_cc).2
  have hβn23 : βn < 2 / 3 := lt_of_le_of_lt hβn_le hβ23
  let w := thetaHatStep1 k α βn n
  have hw_pos : ∀ m ≤ 2 * n, 0 < w m :=
    fun m hm ↦ thetaHatStep1_pos hk hβn0 hβn23 hαlo hαhi hn1 hm
  have hw_mono : ∀ m < 2 * n, w m ≤ w (m + 1) :=
    fun m hm ↦ thetaHatStep1_mono hk hβn0 hβn23 hαlo hαhi hn1 hm
  have hw_top : w (2 * n) ≤ 1 / 5 := by
    dsimp [w]; rw [thetaHatStep1_last, show 2 * n - 1 = 2 * (n - 1) + 1 by omega]
    exact thetaWeightFull_last_le_one_fifth hk hk0 hα0 hαhi hβn0 hβn_le hβ23 (n - 1)
  have hw_top_pos : 0 < w (2 * n) := hw_pos (2 * n) le_rfl
  have hcap_split : ∀ j : ℕ,
      (k / 2) * discreteCaputoFull k α βn (fun m ↦ valAt (e m) j) (n - 1) =
        (k / 2) * ∑ m ∈ Finset.range (2 * n + 1),
          w m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)) -
          w (2 * n) * (valAt (e (2 * n + 1)) j - valAt (e (2 * n)) j) := fun j ↦ by
    have hidx : 2 * (n - 1) + 2 = 2 * n := by omega
    rw [discreteCaputoFull_def, hidx, Finset.sum_range_succ, mul_add]
    have hcongr : ∑ m ∈ Finset.range (2 * n), thetaWeightFull k α βn (n - 1) m *
          ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)) =
        ∑ m ∈ Finset.range (2 * n), w m *
          ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)) :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [(thetaHatStep1_of_lt k α βn (Finset.mem_range.mp hm)).symm]
    rw [hcongr]
    have hk2 : k / 2 ≠ 0 := (half_pos hk).ne'
    field_simp [hk2]; ring
  have hid : (1 - w (2 * n)) * (2 * gridInner h (e (2 * n + 1) - e (2 * n)) (e (2 * n + 1))) +
      2 * α * (k * dispEnergy h (e (2 * n + 1))) +
      h * ∑ j ∈ Finset.Icc 2 (M - 2), valAt (e (2 * n + 1)) j *
        (k * ∑ m ∈ Finset.range (2 * n + 1),
          w m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2))) =
      2 * ((1 - 2 * α) / 2 * k * gridInner h (discreteAdvDiffOp h (e (2 * n))) (e (2 * n + 1))) +
        2 * gridInner h r₁ (e (2 * n + 1)) := by
    rw [dispEnergy_def, ← gridInner_neg_discreteAdvDiffOp_self h (hbc (2 * n + 1) le_rfl),
      gridInner_neg_left, gridInner_sub_left]
    simp only [gridInner_def]
    have hpt := gridError_step1_eq (u := u) hM hn1 hnN hU
    have hsum_eq : ∑ j ∈ Finset.Icc 2 (M - 2),
        ((1 - w (2 * n)) * (2 * (valAt (e (2 * n + 1)) j * valAt (e (2 * n + 1)) j -
            valAt (e (2 * n)) j * valAt (e (2 * n + 1)) j)) +
          2 * α * (k * -(valAt (discreteAdvDiffOp h (e (2 * n + 1))) j * valAt (e (2 * n + 1)) j)) +
          valAt (e (2 * n + 1)) j * (k * ∑ m ∈ Finset.range (2 * n + 1),
            w m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)))) =
        ∑ j ∈ Finset.Icc 2 (M - 2),
          (2 * ((1 - 2 * α) / 2 * k * (valAt (discreteAdvDiffOp h (e (2 * n))) j *
              valAt (e (2 * n + 1)) j)) +
            2 * (valAt r₁ j * valAt (e (2 * n + 1)) j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have h1 := hpt j hj.1 hj.2
      dsimp only [e, r₁] at h1 ⊢
      have hc := hcap_split j
      dsimp only [e] at hc
      have h1' : valAt (e (2 * n + 1)) j - valAt (e (2 * n)) j -
            α * k * valAt (discreteAdvDiffOp h (e (2 * n + 1))) j +
            ((k / 2) * ∑ m ∈ Finset.range (2 * n + 1),
                w m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)) -
              w (2 * n) * (valAt (e (2 * n + 1)) j - valAt (e (2 * n)) j)) =
          (1 / 2 - α) * k * valAt (discreteAdvDiffOp h (e (2 * n))) j + valAt r₁ j := by
        calc valAt (e (2 * n + 1)) j - valAt (e (2 * n)) j -
              α * k * valAt (discreteAdvDiffOp h (e (2 * n + 1))) j +
              ((k / 2) * ∑ m ∈ Finset.range (2 * n + 1),
                  w m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)) -
                w (2 * n) * (valAt (e (2 * n + 1)) j - valAt (e (2 * n)) j))
            = (valAt (e (2 * n + 1)) j - α * k * valAt (discreteAdvDiffOp h (e (2 * n + 1))) j) -
                valAt (e (2 * n)) j +
                (k / 2) * discreteCaputoFull k α βn (fun m ↦ valAt (e m) j) (n - 1) := by
                dsimp only [e]; rw [hc]; ring
          _ = _ := by dsimp only [e, r₁]; rw [h1]; ring
      calc (1 - w (2 * n)) * (2 * (valAt (e (2 * n + 1)) j * valAt (e (2 * n + 1)) j -
              valAt (e (2 * n)) j * valAt (e (2 * n + 1)) j)) +
            2 * α * (k * -(valAt (discreteAdvDiffOp h (e (2 * n + 1))) j *
              valAt (e (2 * n + 1)) j)) +
            valAt (e (2 * n + 1)) j * (k * ∑ m ∈ Finset.range (2 * n + 1),
              w m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)))
          = 2 * valAt (e (2 * n + 1)) j *
              (valAt (e (2 * n + 1)) j - valAt (e (2 * n)) j -
                α * k * valAt (discreteAdvDiffOp h (e (2 * n + 1))) j +
                ((k / 2) * ∑ m ∈ Finset.range (2 * n + 1),
                    w m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)) -
                  w (2 * n) * (valAt (e (2 * n + 1)) j - valAt (e (2 * n)) j))) := by ring
        _ = 2 * valAt (e (2 * n + 1)) j *
              ((1 / 2 - α) * k * valAt (discreteAdvDiffOp h (e (2 * n))) j + valAt r₁ j) := by
            rw [h1']
        _ = _ := by ring
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum] at hsum_eq
    exact factor_step1_eq h (1 - w (2 * n)) α k _ _ _ _ _ _ hsum_eq
  have hcoerc := gridInner_weightedDiff_ge (M := M) (K := 2 * n) hh.le hk w e he0
    fun j _ ↦ half_sum_thetaHatStep1_sq_le hk hβn0 hβn23 hαlo hαhi (fun m ↦ valAt (e m) j) hn1
  have hsub := gridNormSq_sub_self h (e (2 * n + 1)) (e (2 * n))
  have hdiff_nn : 0 ≤ (1 - w (2 * n)) * gridNormSq h (e (2 * n + 1) - e (2 * n)) :=
    mul_nonneg (by linarith) (gridNormSq_nonneg hh.le _)
  have h2sub : (1 - w (2 * n)) * (2 * gridInner h (e (2 * n + 1) - e (2 * n)) (e (2 * n + 1))) =
      (1 - w (2 * n)) * gridNormSq h (e (2 * n + 1)) +
        (1 - w (2 * n)) * gridNormSq h (e (2 * n + 1) - e (2 * n)) -
        (1 - w (2 * n)) * gridNormSq h (e (2 * n)) := by rw [hsub]; ring
  rw [h2sub] at hid
  have hlhs_ge : gridNormSq h (e (2 * n + 1)) + 2 * α * (k * dispEnergy h (e (2 * n + 1))) ≤
      (1 - w (2 * n)) * gridNormSq h (e (2 * n)) +
        ∑ m ∈ Finset.range (2 * n), (w (m + 1) - w m) * gridNormSq h (e (m + 1)) +
        (2 * ((1 - 2 * α) / 2 * k *
          gridInner h (discreteAdvDiffOp h (e (2 * n))) (e (2 * n + 1))) +
          2 * gridInner h r₁ (e (2 * n + 1))) := by
    have hsplit_norm : (1 - w (2 * n)) * gridNormSq h (e (2 * n + 1)) +
        w (2 * n) * gridNormSq h (e (2 * n + 1)) = gridNormSq h (e (2 * n + 1)) := by ring
    linarith only [hid, hcoerc, hdiff_nn, hsplit_norm]
  have hback := sum_weighted_normSq_le_maxStepEnergy (M := M) (K := 2 * n) hh.le hk.le hα0.le
    (c₀ := 1 - w (2 * n)) (cK := 5 / 8) (by linarith) hw_mono
    (fun m hm ↦ hbc m (by omega)) (stepEnergy_even h k α e n)
  have hback' : (1 - w (2 * n)) * gridNormSq h (e (2 * n)) +
      ∑ m ∈ Finset.range (2 * n), (w (m + 1) - w m) * gridNormSq h (e (m + 1)) ≤
      maxStepEnergy h k α e (2 * n) - (1 / 2 : ℝ) * (k * dispEnergy h (e (2 * n))) := by
    have hw0_pos : 0 < w 0 := hw_pos 0 (Nat.zero_le _)
    have hphi_nn : 0 ≤ maxStepEnergy h k α e (2 * n) :=
      (stepEnergy_nonneg hh.le hk.le hα0.le (hbc 0 (Nat.zero_le _))).trans
        (le_maxStepEnergy h k α e (Nat.zero_le _))
    have hc_le : 1 - w (2 * n) + (w (2 * n) - w 0) ≤ 1 := by linarith only [hw0_pos]
    have hdisp_nn : 0 ≤ k * dispEnergy h (e (2 * n)) :=
      mul_nonneg hk.le (dispEnergy_nonneg hh.le (hbc (2 * n) (by omega)))
    have hhalf : (1 / 2 : ℝ) ≤ (1 - w (2 * n)) * (5 / 8) := by linarith only [hw_top]
    have hc_mul : (1 - w (2 * n) + (w (2 * n) - w 0)) * maxStepEnergy h k α e (2 * n) ≤
        maxStepEnergy h k α e (2 * n) :=
      (mul_le_mul_of_nonneg_right hc_le hphi_nn).trans_eq (one_mul _)
    have hhalf_mul : (1 / 2 : ℝ) * (k * dispEnergy h (e (2 * n))) ≤
        (1 - w (2 * n)) * (5 / 8) * (k * dispEnergy h (e (2 * n))) :=
      mul_le_mul_of_nonneg_right hhalf hdisp_nn
    linarith only [hback, hc_mul, hhalf_mul]
  have hrhs := mixed_advDiff_cross_le (hL := hL) (hM := by omega) hk
    (ε := 1 / 100) (c_signed := 1 - 2 * α) (by norm_num)
    (vp := e (2 * n)) (vc := e (2 * n + 1)) (res := r₁)
    (hbc (2 * n) (by omega)) (hbc (2 * n + 1) le_rfl)
  have h12α : |1 - 2 * α| = 1 - 2 * α := abs_of_pos (by linarith)
  have h2ε : 2 * (1 / 100 : ℝ) ≤ α / 10 := by linarith
  have hdisp_vc_nn : 0 ≤ k * dispEnergy h (e (2 * n + 1)) :=
    mul_nonneg hk.le (dispEnergy_nonneg hh.le (hbc (2 * n + 1) le_rfl))
  have hy_d := young_step1 (x := Real.sqrt (k * dispEnergy h (e (2 * n))))
    (y := Real.sqrt (k * dispEnergy h (e (2 * n + 1)))) hαlo hαhi
  rw [Real.sq_sqrt (mul_nonneg hk.le (dispEnergy_nonneg hh.le (hbc (2 * n) (by omega)))),
    Real.sq_sqrt hdisp_vc_nn] at hy_d
  have hc_adv : (4 / 3 * (1 - 2 * α)) ^ 2 / (4 * (1 / 100 : ℝ)) ≤ 400 / 9 := by
    have hsq1 : (1 - 2 * α) ^ 2 ≤ 1 := by nlinarith only [hαlo, hαhi]
    have hid_adv : (4 / 3 * (1 - 2 * α)) ^ 2 / (4 * (1 / 100 : ℝ)) =
        400 / 9 * (1 - 2 * α) ^ 2 := by ring
    linarith only [hid_adv, hsq1]
  have he2n_le : gridNormSq h (e (2 * n)) ≤ maxStepEnergy h k α e (2 * n) :=
    (gridNormSq_le_stepEnergy hh.le hk.le hα0.le (hbc (2 * n) (by omega))).trans
      (le_maxStepEnergy h k α e le_rfl)
  have hk2n_nn : 0 ≤ k * gridNormSq h (e (2 * n)) :=
    mul_nonneg hk.le (gridNormSq_nonneg hh.le _)
  have hc_res : (L - L₀) ^ 2 / (1 / 100 : ℝ) = 100 * (L - L₀) ^ 2 := by ring
  have h2ε_mul : 2 * (1 / 100 : ℝ) * (k * dispEnergy h (e (2 * n + 1))) ≤
      (α / 10) * (k * dispEnergy h (e (2 * n + 1))) :=
    mul_le_mul_of_nonneg_right h2ε hdisp_vc_nn
  have hc_adv_mul : (4 / 3 * (1 - 2 * α)) ^ 2 / (4 * (1 / 100 : ℝ)) *
        (k * gridNormSq h (e (2 * n))) ≤
      (400 / 9 : ℝ) * (k * gridNormSq h (e (2 * n))) :=
    mul_le_mul_of_nonneg_right hc_adv hk2n_nn
  have he2n_mul : (400 / 9 : ℝ) * (k * gridNormSq h (e (2 * n))) ≤
      (400 / 9 : ℝ) * k * maxStepEnergy h k α e (2 * n) := by
    rw [mul_assoc (400 / 9 : ℝ) k _]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he2n_le hk.le) (by positivity)
  rw [stepEnergy_odd h k α e n]
  rw [h12α, hc_res] at hrhs
  linarith only [hlhs_ge, hback', hrhs, hy_d, h2ε_mul, hc_adv_mul, he2n_mul]

private lemma stepEnergy_two_mul_add_two_le {L₀ L T T_ext α βbar : ℝ} {M N n : ℕ}
    {βt : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {u₀ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {U : ℕ → Fin (M + 1) → ℝ}
    (hL : L₀ < L) (hT : 0 < T) (hExt : T + α * gridStepT T N ≤ T_ext) (hM : 4 ≤ M) (hN : 0 < N)
    (hnN : n < N) (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2)
    (hβ23 : βbar < 2 / 3) (hk0 : gridStepT T N ≤ stabilityK0 βbar)
    (hβt : ∀ t ∈ Set.Icc 0 T_ext, 0 < βt t ∧ βt t ≤ βbar)
    (hsol : IsMobileImmobilePdeSolOn L₀ L T_ext (fun _ t ↦ βt t) f u₀ g₁ g₂ u)
    (hU : IsTwoStepEulerCNSol L₀ L T M N α (fun _ t ↦ βt t) f u₀ g₁ g₂ U)
    (hbc2 : HasExactTwoLayerBC L₀ L T M N u U) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    let e := gridError L₀ L T M N u U
    stepEnergy h k α e (2 * n + 2) ≤
      (1 + (32 / 9 : ℝ) * k) * maxStepEnergy h k α e (2 * n + 1) +
        32 * (L - L₀) ^ 2 *
          (gridNorm h (step2Residual L₀ L T M N α (fun _ t ↦ βt t) f u n) ^ 2 / k) := by
  intro h k e
  set r₂ := step2Residual L₀ L T M N α (fun _ t ↦ βt t) f u n
  have hh : 0 < h := gridStepX_pos hL (by omega)
  have hk : 0 < k := gridStepT_pos hT hN
  have hα0 : 0 < α := by linarith
  have hExt_le : T ≤ T_ext := by linarith [mul_pos hα0 hk]
  have hbc : ∀ m ≤ 2 * n + 2, HasHomogeneousTwoLayerBC (e m) := fun m hm ↦
    hasHomogeneousTwoLayerBC_gridError hL.le hT.le hExt_le hM hN hsol hU hbc2 (by omega)
  have he0 : e 0 = 0 := gridError_zero hL.le (by omega) hsol hU
  set β₁ := βt (gridNodeTShift k α (2 * n + 2))
  set β₂ := βt (gridNodeTShift k α (2 * n + 1))
  have ht₁_cc : gridNodeTShift k α (2 * n + 2) ∈ Set.Icc 0 T_ext :=
    Set.Ioc_subset_Icc_self (gridNodeTShift_mem_Ioc hT hN hα0 (by omega) hExt)
  have ht₂_cc : gridNodeTShift k α (2 * n + 1) ∈ Set.Icc 0 T_ext :=
    Set.Ioc_subset_Icc_self (gridNodeTShift_mem_Ioc hT hN hα0 (by omega) hExt)
  have hβ₁0 : 0 < β₁ := (hβt _ ht₁_cc).1
  have hβ₁_le : β₁ ≤ βbar := (hβt _ ht₁_cc).2
  have hβ₁23 : β₁ < 2 / 3 := lt_of_le_of_lt hβ₁_le hβ23
  have hβ₂0 : 0 < β₂ := (hβt _ ht₂_cc).1
  have hβ₂_le : β₂ ≤ βbar := (hβt _ ht₂_cc).2
  have hβ₂23 : β₂ < 2 / 3 := lt_of_le_of_lt hβ₂_le hβ23
  let w₁ := thetaWeightFull k α β₁ n
  let w₂ := thetaHatStep2 k α β₂ n
  have hw₁_pos : ∀ m ≤ 2 * n + 1, 0 < w₁ m :=
    fun m hm ↦ thetaWeightFull_pos hk hβ₁0 hβ₁23 hαlo hαhi hm
  have hw₂_pos : ∀ m ≤ 2 * n + 1, 0 < w₂ m :=
    fun m hm ↦ thetaHatStep2_pos hk hβ₂0 hβ₂23 hαlo hαhi hm
  have hw₁_mono : ∀ m < 2 * n + 1, w₁ m ≤ w₁ (m + 1) :=
    fun m hm ↦ (thetaWeightFull_strictMono hk hβ₁0 hβ₁23 hαlo hαhi hm).le
  have hw₂_mono : ∀ m < 2 * n + 1, w₂ m ≤ w₂ (m + 1) :=
    fun m hm ↦ thetaHatStep2_mono hk hβ₂0 hβ₂23 hαlo hαhi hm
  have hw₁_top : w₁ (2 * n + 1) ≤ 1 / 5 :=
    thetaWeightFull_last_le_one_fifth hk hk0 hα0 hαhi hβ₁0 hβ₁_le hβ23 n
  have hw₂_top : w₂ (2 * n + 1) ≤ 1 / 5 := by
    dsimp [w₂]; rw [thetaHatStep2_last]
    exact thetaWeightHalfRepaired_last_le_one_fifth hk hk0 hα0 hαhi hβ₂0 hβ₂_le hβ23 n
  have hw₁_top_pos : 0 < w₁ (2 * n + 1) := hw₁_pos (2 * n + 1) le_rfl
  have hw₂_top_pos : 0 < w₂ (2 * n + 1) := hw₂_pos (2 * n + 1) le_rfl
  have hcap2_split : ∀ j : ℕ,
      (k / 4) * discreteCaputoHalfRepaired k α β₂ (fun m ↦ valAt (e m) j) n =
        (k / 4) * ∑ m ∈ Finset.range (2 * n + 2),
          w₂ m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)) -
          (w₂ (2 * n + 1) / 2) * (valAt (e (2 * n + 2)) j - valAt (e (2 * n + 1)) j) := fun j ↦ by
    have hsum2 : ∑ m ∈ Finset.range (2 * n + 2),
          w₂ m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)) =
        ∑ m ∈ Finset.range (2 * n + 1),
            w₂ m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)) +
          w₂ (2 * n + 1) *
            ((valAt (e (2 * n + 2)) j - valAt (e (2 * n + 1)) j) / (k / 2)) :=
      Finset.sum_range_succ _ (2 * n + 1)
    rw [discreteCaputoHalfRepaired_def, hsum2, mul_add]
    have hcongr : ∑ m ∈ Finset.range (2 * n + 1), thetaWeightHalfRepaired k α β₂ n m *
          ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)) =
        ∑ m ∈ Finset.range (2 * n + 1), w₂ m *
          ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)) :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [(thetaHatStep2_of_le k α β₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).symm]
    rw [hcongr]
    have hk2 : k / 2 ≠ 0 := (half_pos hk).ne'
    have hmul_sum : (k / 4) * (w₂ (2 * n + 1) *
        ((valAt (e (2 * n + 2)) j - valAt (e (2 * n + 1)) j) / (k / 2))) =
        (w₂ (2 * n + 1) / 2) * (valAt (e (2 * n + 2)) j - valAt (e (2 * n + 1)) j) := by
      field_simp [hk2]; ring
    rw [hmul_sum, add_sub_cancel_right]
  have hid : (1 - w₂ (2 * n + 1) / 2) *
        (2 * gridInner h (e (2 * n + 2) - e (2 * n + 1)) (e (2 * n + 2))) +
      ((1 + 4 * α) / 2) * (k * dispEnergy h (e (2 * n + 2))) +
      (1 / 2 : ℝ) * (h * ∑ j ∈ Finset.Icc 2 (M - 2), valAt (e (2 * n + 2)) j *
        (k * ∑ m ∈ Finset.range (2 * n + 2),
          w₁ m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)))) +
      (1 / 2 : ℝ) * (h * ∑ j ∈ Finset.Icc 2 (M - 2), valAt (e (2 * n + 2)) j *
        (k * ∑ m ∈ Finset.range (2 * n + 2),
          w₂ m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)))) =
      2 * ((1 - 4 * α) / 2 / 2 * k *
        gridInner h (discreteAdvDiffOp h (e (2 * n + 1))) (e (2 * n + 2))) +
        2 * gridInner h r₂ (e (2 * n + 2)) := by
    rw [dispEnergy_def, ← gridInner_neg_discreteAdvDiffOp_self h (hbc (2 * n + 2) le_rfl),
      gridInner_neg_left, gridInner_sub_left]
    simp only [gridInner_def]
    have hpt := gridError_step2_eq (u := u) hM hnN hU
    have hsum_eq : ∑ j ∈ Finset.Icc 2 (M - 2),
        ((1 - w₂ (2 * n + 1) / 2) * (2 * (valAt (e (2 * n + 2)) j * valAt (e (2 * n + 2)) j -
            valAt (e (2 * n + 1)) j * valAt (e (2 * n + 2)) j)) +
          ((1 + 4 * α) / 2) *
            (k * -(valAt (discreteAdvDiffOp h (e (2 * n + 2))) j * valAt (e (2 * n + 2)) j)) +
          (1 / 2 : ℝ) * (valAt (e (2 * n + 2)) j * (k * ∑ m ∈ Finset.range (2 * n + 2),
            w₁ m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)))) +
          (1 / 2 : ℝ) * (valAt (e (2 * n + 2)) j * (k * ∑ m ∈ Finset.range (2 * n + 2),
            w₂ m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2))))) =
        ∑ j ∈ Finset.Icc 2 (M - 2),
          (2 * ((1 - 4 * α) / 2 / 2 * k * (valAt (discreteAdvDiffOp h (e (2 * n + 1))) j *
              valAt (e (2 * n + 2)) j)) +
            2 * (valAt r₂ j * valAt (e (2 * n + 2)) j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have h1 := hpt j hj.1 hj.2
      dsimp only [e, r₂] at h1 ⊢
      have hc := hcap2_split j
      dsimp only [e] at hc
      have h1' : valAt (e (2 * n + 2)) j -
            ((1 + 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (e (2 * n + 2))) j +
            (k / 4) * ∑ m ∈ Finset.range (2 * n + 2),
              w₁ m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)) +
            ((k / 4) * ∑ m ∈ Finset.range (2 * n + 2),
                w₂ m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)) -
              (w₂ (2 * n + 1) / 2) * (valAt (e (2 * n + 2)) j - valAt (e (2 * n + 1)) j)) =
          valAt (e (2 * n + 1)) j +
            ((1 - 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (e (2 * n + 1))) j +
            valAt r₂ j := by
        calc valAt (e (2 * n + 2)) j -
              ((1 + 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (e (2 * n + 2))) j +
              (k / 4) * ∑ m ∈ Finset.range (2 * n + 2),
                w₁ m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)) +
              ((k / 4) * ∑ m ∈ Finset.range (2 * n + 2),
                  w₂ m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)) -
                (w₂ (2 * n + 1) / 2) * (valAt (e (2 * n + 2)) j - valAt (e (2 * n + 1)) j))
            = valAt (e (2 * n + 2)) j -
                ((1 + 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (e (2 * n + 2))) j +
                (k / 4) * (discreteCaputoFull k α β₁ (fun m ↦ valAt (e m) j) n +
                  discreteCaputoHalfRepaired k α β₂ (fun m ↦ valAt (e m) j) n) := by
                have hdcf := discreteCaputoFull_def k α β₁ (fun m ↦ valAt (e m) j) n
                dsimp only [e] at hdcf
                dsimp only [e, w₁]
                rw [← hdcf, ← hc]; ring
          _ = _ := by dsimp only [e, r₂]; exact h1
      calc (1 - w₂ (2 * n + 1) / 2) * (2 * (valAt (e (2 * n + 2)) j * valAt (e (2 * n + 2)) j -
              valAt (e (2 * n + 1)) j * valAt (e (2 * n + 2)) j)) +
            ((1 + 4 * α) / 2) * (k * -(valAt (discreteAdvDiffOp h (e (2 * n + 2))) j *
              valAt (e (2 * n + 2)) j)) +
            (1 / 2 : ℝ) * (valAt (e (2 * n + 2)) j * (k * ∑ m ∈ Finset.range (2 * n + 2),
              w₁ m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)))) +
            (1 / 2 : ℝ) * (valAt (e (2 * n + 2)) j * (k * ∑ m ∈ Finset.range (2 * n + 2),
              w₂ m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2))))
          = 2 * valAt (e (2 * n + 2)) j *
              (valAt (e (2 * n + 2)) j -
                ((1 + 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (e (2 * n + 2))) j +
                (k / 4) * ∑ m ∈ Finset.range (2 * n + 2),
                  w₁ m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)) +
                ((k / 4) * ∑ m ∈ Finset.range (2 * n + 2),
                    w₂ m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2)) -
                  (w₂ (2 * n + 1) / 2) * (valAt (e (2 * n + 2)) j - valAt (e (2 * n + 1)) j)) -
                valAt (e (2 * n + 1)) j) := by ring
        _ = 2 * valAt (e (2 * n + 2)) j *
              (((1 - 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (e (2 * n + 1))) j +
                valAt r₂ j) := by rw [h1']; ring
        _ = _ := by ring
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum] at hsum_eq
    exact factor_step2_eq h (1 - w₂ (2 * n + 1) / 2) α k _ _ _ _ _ _ _ hsum_eq
  have hcoerc1 := gridInner_weightedDiff_ge (M := M) (K := 2 * n + 1) hh.le hk w₁ e he0
    fun j _ ↦ by
      simpa only [discreteCaputoFull_def] using
        half_discreteCaputoFull_sq_le hk hβ₁0 hβ₁23 hαlo hαhi (fun m ↦ valAt (e m) j) n
  have hcoerc2 := gridInner_weightedDiff_ge (M := M) (K := 2 * n + 1) hh.le hk w₂ e he0
    fun j _ ↦ half_sum_thetaHatStep2_sq_le hk hβ₂0 hβ₂23 hαlo hαhi (fun m ↦ valAt (e m) j) n
  have hsub := gridNormSq_sub_self h (e (2 * n + 2)) (e (2 * n + 1))
  have hdiff_nn : 0 ≤ (1 - w₂ (2 * n + 1) / 2) * gridNormSq h (e (2 * n + 2) - e (2 * n + 1)) :=
    mul_nonneg (by linarith) (gridNormSq_nonneg hh.le _)
  have h2sub : (1 - w₂ (2 * n + 1) / 2) *
        (2 * gridInner h (e (2 * n + 2) - e (2 * n + 1)) (e (2 * n + 2))) =
      (1 - w₂ (2 * n + 1) / 2) * gridNormSq h (e (2 * n + 2)) +
        (1 - w₂ (2 * n + 1) / 2) * gridNormSq h (e (2 * n + 2) - e (2 * n + 1)) -
        (1 - w₂ (2 * n + 1) / 2) * gridNormSq h (e (2 * n + 1)) := by rw [hsub]; ring
  rw [h2sub] at hid
  have hlhs_ge : (1 + w₁ (2 * n + 1) / 2) * gridNormSq h (e (2 * n + 2)) +
      ((1 + 4 * α) / 2) * (k * dispEnergy h (e (2 * n + 2))) ≤
      (1 - w₂ (2 * n + 1) / 2) * gridNormSq h (e (2 * n + 1)) +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range (2 * n + 1),
          (w₁ (m + 1) - w₁ m) * gridNormSq h (e (m + 1)) +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range (2 * n + 1),
          (w₂ (m + 1) - w₂ m) * gridNormSq h (e (m + 1)) +
        (2 * ((1 - 4 * α) / 2 / 2 * k *
          gridInner h (discreteAdvDiffOp h (e (2 * n + 1))) (e (2 * n + 2))) +
          2 * gridInner h r₂ (e (2 * n + 2))) := by
    have hsplit_norm : (1 - w₂ (2 * n + 1) / 2) * gridNormSq h (e (2 * n + 2)) +
        (1 / 2 : ℝ) * (w₁ (2 * n + 1) * gridNormSq h (e (2 * n + 2))) +
        (1 / 2 : ℝ) * (w₂ (2 * n + 1) * gridNormSq h (e (2 * n + 2))) =
        (1 + w₁ (2 * n + 1) / 2) * gridNormSq h (e (2 * n + 2)) := by ring
    have hc1 := mul_le_mul_of_nonneg_left hcoerc1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hc2 := mul_le_mul_of_nonneg_left hcoerc2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith only [hid, hc1, hc2, hdiff_nn, hsplit_norm]
  let wavg : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) * (w₁ m + w₂ m)
  have hwavg_mono : ∀ m < 2 * n + 1, wavg m ≤ wavg (m + 1) := fun m hm ↦ by
    dsimp [wavg]; linarith [hw₁_mono m hm, hw₂_mono m hm]
  have hsum_wavg : ∑ m ∈ Finset.range (2 * n + 1),
        (wavg (m + 1) - wavg m) * gridNormSq h (e (m + 1)) =
      (1 / 2 : ℝ) * ∑ m ∈ Finset.range (2 * n + 1),
          (w₁ (m + 1) - w₁ m) * gridNormSq h (e (m + 1)) +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range (2 * n + 1),
          (w₂ (m + 1) - w₂ m) * gridNormSq h (e (m + 1)) := by
    calc ∑ m ∈ Finset.range (2 * n + 1),
          (wavg (m + 1) - wavg m) * gridNormSq h (e (m + 1))
        = ∑ m ∈ Finset.range (2 * n + 1),
            ((1 / 2 : ℝ) * ((w₁ (m + 1) - w₁ m) * gridNormSq h (e (m + 1))) +
              (1 / 2 : ℝ) * ((w₂ (m + 1) - w₂ m) * gridNormSq h (e (m + 1)))) :=
          Finset.sum_congr rfl fun m _ ↦ by dsimp [wavg]; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hback := sum_weighted_normSq_le_maxStepEnergy (M := M) (K := 2 * n + 1) hh.le hk.le hα0.le
    (c₀ := 1 - w₂ (2 * n + 1) / 2) (cK := α) (by linarith) hwavg_mono
    (fun m hm ↦ hbc m (by omega)) (stepEnergy_odd h k α e n)
  have hback' : (1 - w₂ (2 * n + 1) / 2) * gridNormSq h (e (2 * n + 1)) +
      (1 / 2 : ℝ) * ∑ m ∈ Finset.range (2 * n + 1),
        (w₁ (m + 1) - w₁ m) * gridNormSq h (e (m + 1)) +
      (1 / 2 : ℝ) * ∑ m ∈ Finset.range (2 * n + 1),
        (w₂ (m + 1) - w₂ m) * gridNormSq h (e (m + 1)) ≤
      (1 + w₁ (2 * n + 1) / 2) * maxStepEnergy h k α e (2 * n + 1) -
        (9 / 10 : ℝ) * α * (k * dispEnergy h (e (2 * n + 1))) := by
    have hwavg0 : 0 < wavg 0 := by
      dsimp [wavg]; linarith only [hw₁_pos 0 (Nat.zero_le _), hw₂_pos 0 (Nat.zero_le _)]
    have hphi_nn : 0 ≤ maxStepEnergy h k α e (2 * n + 1) :=
      (stepEnergy_nonneg hh.le hk.le hα0.le (hbc 0 (Nat.zero_le _))).trans
        (le_maxStepEnergy h k α e (Nat.zero_le _))
    have hc_le : 1 - w₂ (2 * n + 1) / 2 + (wavg (2 * n + 1) - wavg 0) ≤
        1 + w₁ (2 * n + 1) / 2 := by
      dsimp [wavg] at hwavg0 ⊢; linarith only [hwavg0]
    have hcoerc_disp : (9 / 10 : ℝ) * α * (k * dispEnergy h (e (2 * n + 1))) ≤
        (1 - w₂ (2 * n + 1) / 2) * α * (k * dispEnergy h (e (2 * n + 1))) := by
      have hcoeff : (9 / 10 : ℝ) * α ≤ (1 - w₂ (2 * n + 1) / 2) * α :=
        mul_le_mul_of_nonneg_right (by linarith only [hw₂_top]) hα0.le
      exact mul_le_mul_of_nonneg_right hcoeff
        (mul_nonneg hk.le (dispEnergy_nonneg hh.le (hbc (2 * n + 1) (by omega))))
    have hc_mul : (1 - w₂ (2 * n + 1) / 2 + (wavg (2 * n + 1) - wavg 0)) *
          maxStepEnergy h k α e (2 * n + 1) ≤
        (1 + w₁ (2 * n + 1) / 2) * maxStepEnergy h k α e (2 * n + 1) :=
      mul_le_mul_of_nonneg_right hc_le hphi_nn
    linarith only [hback, hsum_wavg, hc_mul, hcoerc_disp]
  have hrhs := mixed_advDiff_cross_le (hL := hL) (hM := by omega) hk
    (ε := 1 / 32) (c_signed := (1 - 4 * α) / 2) (by norm_num)
    (vp := e (2 * n + 1)) (vc := e (2 * n + 2)) (res := r₂)
    (hbc (2 * n + 1) (by omega)) (hbc (2 * n + 2) le_rfl)
  have hdisp_vc_nn : 0 ≤ k * dispEnergy h (e (2 * n + 2)) :=
    mul_nonneg hk.le (dispEnergy_nonneg hh.le (hbc (2 * n + 2) le_rfl))
  have hy_d := young_step2 (x := Real.sqrt (k * dispEnergy h (e (2 * n + 1))))
    (y := Real.sqrt (k * dispEnergy h (e (2 * n + 2)))) hαlo
  rw [Real.sq_sqrt (mul_nonneg hk.le (dispEnergy_nonneg hh.le (hbc (2 * n + 1) (by omega)))),
    Real.sq_sqrt hdisp_vc_nn] at hy_d
  have h14α_abs : |(1 - 4 * α) / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc_adv : (4 / 3 * |(1 - 4 * α) / 2|) ^ 2 / (4 * (1 / 32 : ℝ)) ≤ 32 / 9 := by
    have hsq : |(1 - 4 * α) / 2| ^ 2 ≤ 1 / 4 := by
      rw [sq_abs]
      have h14 := abs_le.mp h14α_abs
      nlinarith
    have hid_adv : (4 / 3 * |(1 - 4 * α) / 2|) ^ 2 / (4 * (1 / 32 : ℝ)) =
        128 / 9 * |(1 - 4 * α) / 2| ^ 2 := by ring
    linarith [hid_adv, hsq]
  have hc_res : (L - L₀) ^ 2 / (1 / 32 : ℝ) = 32 * (L - L₀) ^ 2 := by ring
  have he2n1_le : gridNormSq h (e (2 * n + 1)) ≤ maxStepEnergy h k α e (2 * n + 1) :=
    (gridNormSq_le_stepEnergy hh.le hk.le hα0.le (hbc (2 * n + 1) (by omega))).trans
      (le_maxStepEnergy h k α e le_rfl)
  have hk2n1_nn : 0 ≤ k * gridNormSq h (e (2 * n + 1)) :=
    mul_nonneg hk.le (gridNormSq_nonneg hh.le _)
  have h58_le : (1 + w₁ (2 * n + 1) / 2) * (5 / 8 : ℝ) + 2 * (1 / 32 : ℝ) + (2 * α - 1 / 4) ≤
      (1 + 4 * α) / 2 := by linarith only [hw₁_top]
  have hdisp_mul : ((1 + w₁ (2 * n + 1) / 2) * (5 / 8 : ℝ) + 2 * (1 / 32 : ℝ) + (2 * α - 1 / 4)) *
        (k * dispEnergy h (e (2 * n + 2))) ≤
      ((1 + 4 * α) / 2) * (k * dispEnergy h (e (2 * n + 2))) :=
    mul_le_mul_of_nonneg_right h58_le hdisp_vc_nn
  have hc_adv_mul : (4 / 3 * |(1 - 4 * α) / 2|) ^ 2 / (4 * (1 / 32 : ℝ)) *
        (k * gridNormSq h (e (2 * n + 1))) ≤
      (32 / 9 : ℝ) * (k * gridNormSq h (e (2 * n + 1))) :=
    mul_le_mul_of_nonneg_right hc_adv hk2n1_nn
  have he2n1_mul : (32 / 9 : ℝ) * (k * gridNormSq h (e (2 * n + 1))) ≤
      (32 / 9 : ℝ) * k * maxStepEnergy h k α e (2 * n + 1) := by
    rw [mul_assoc (32 / 9 : ℝ) k _]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he2n1_le hk.le) (by positivity)
  have hcomb : (1 + w₁ (2 * n + 1) / 2) * stepEnergy h k α e (2 * n + 2) ≤
      (1 + w₁ (2 * n + 1) / 2) * maxStepEnergy h k α e (2 * n + 1) +
        (32 / 9 : ℝ) * k * maxStepEnergy h k α e (2 * n + 1) +
        32 * (L - L₀) ^ 2 * (gridNorm h r₂ ^ 2 / k) := by
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, stepEnergy_even h k α e (n + 1),
      show 2 * (n + 1) = 2 * n + 2 by omega, mul_add,
      ← mul_assoc (1 + w₁ (2 * n + 1) / 2) (5 / 8 : ℝ)]
    rw [hc_res] at hrhs
    linarith only [hlhs_ge, hback', hrhs, hy_d, hdisp_mul, hc_adv_mul, he2n1_mul]
  have hden_pos : 0 < 1 + w₁ (2 * n + 1) / 2 := by linarith only [hw₁_top_pos]
  have hden_ge : 1 ≤ 1 + w₁ (2 * n + 1) / 2 := by linarith only [hw₁_top_pos]
  have hrhs2_nn : 0 ≤ (32 / 9 : ℝ) * k * maxStepEnergy h k α e (2 * n + 1) +
      32 * (L - L₀) ^ 2 * (gridNorm h r₂ ^ 2 / k) :=
    add_nonneg (mul_nonneg (by positivity) ((stepEnergy_nonneg hh.le hk.le hα0.le
        (hbc 0 (Nat.zero_le _))).trans (le_maxStepEnergy h k α e (Nat.zero_le _))))
      (mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) hk.le))
  have hrhs_scale : (32 / 9 : ℝ) * k * maxStepEnergy h k α e (2 * n + 1) +
        32 * (L - L₀) ^ 2 * (gridNorm h r₂ ^ 2 / k) ≤
      (1 + w₁ (2 * n + 1) / 2) * ((32 / 9 : ℝ) * k * maxStepEnergy h k α e (2 * n + 1) +
        32 * (L - L₀) ^ 2 * (gridNorm h r₂ ^ 2 / k)) :=
    le_mul_of_one_le_left hrhs2_nn hden_ge
  have hcomb2 : (1 + w₁ (2 * n + 1) / 2) * stepEnergy h k α e (2 * n + 2) ≤
      (1 + w₁ (2 * n + 1) / 2) * ((1 + (32 / 9 : ℝ) * k) * maxStepEnergy h k α e (2 * n + 1) +
        32 * (L - L₀) ^ 2 * (gridNorm h r₂ ^ 2 / k)) := by
    have hrw : (1 + w₁ (2 * n + 1) / 2) * ((1 + (32 / 9 : ℝ) * k) * maxStepEnergy h k α e
          (2 * n + 1) + 32 * (L - L₀) ^ 2 * (gridNorm h r₂ ^ 2 / k)) =
        (1 + w₁ (2 * n + 1) / 2) * maxStepEnergy h k α e (2 * n + 1) +
          (1 + w₁ (2 * n + 1) / 2) * ((32 / 9 : ℝ) * k * maxStepEnergy h k α e (2 * n + 1) +
            32 * (L - L₀) ^ 2 * (gridNorm h r₂ ^ 2 / k)) := by ring
    linarith only [hcomb, hrhs_scale, hrw]
  exact le_of_mul_le_mul_left hcomb2 hden_pos

private lemma residualSq_div_k_le {L₀ L T T_ext βbar B : ℝ} {M N : ℕ}
    {res : Fin (M + 1) → ℝ} (hk : 0 < gridStepT T N)
    (hres : gridNorm (gridStepX L₀ L M) res ≤
      Real.sqrt (L - L₀) * errorResConst T_ext B *
        (gridStepT T N * (gridStepT T N + gridStepT T N ^ (2 - βbar) +
          gridStepT T N ^ 2 + gridStepX L₀ L M ^ 4))) (hL : L₀ < L) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    let R := k + k ^ (2 - βbar) + k ^ 2 + h ^ 4
    gridNorm h res ^ 2 / k ≤ (L - L₀) * errorResConst T_ext B ^ 2 * (k * R ^ 2) := by
  intro h k R
  have hnn : 0 ≤ gridNorm h res := gridNorm_nonneg h res
  have hsq : gridNorm h res ^ 2 ≤
      (Real.sqrt (L - L₀) * errorResConst T_ext B * (k * R)) ^ 2 :=
    sq_le_sq' (by linarith) hres
  rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hL.le), mul_pow] at hsq
  calc gridNorm h res ^ 2 / k ≤
        ((L - L₀) * errorResConst T_ext B ^ 2 * (k ^ 2 * R ^ 2)) / k :=
      div_le_div_of_nonneg_right hsq hk.le
    _ = _ := by field_simp [hk.ne']

theorem maxStepEnergy_two_mul_step_le {L₀ L T T_ext α βbar B : ℝ} {M N n : ℕ}
    {βt : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {u₀ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {U : ℕ → Fin (M + 1) → ℝ}
    (hL : L₀ < L) (hT : 0 < T) (hM : 4 ≤ M) (hN : 0 < N) (hnN : n < N)
    (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) (hβ23 : βbar < 2 / 3)
    (hβt : ∀ t ∈ Set.Icc 0 T_ext, 0 < βt t ∧ βt t ≤ βbar)
    (hExt : T + α * gridStepT T N < T_ext) (hk0 : gridStepT T N ≤ stabilityK0 βbar)
    (hu : IsBoundedContDiff63On L₀ L T_ext u B)
    (hsol : IsMobileImmobilePdeSolOn L₀ L T_ext (fun _ t ↦ βt t) f u₀ g₁ g₂ u)
    (hU : IsTwoStepEulerCNSol L₀ L T M N α (fun _ t ↦ βt t) f u₀ g₁ g₂ U)
    (hbc2 : HasExactTwoLayerBC L₀ L T M N u U) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    let e := gridError L₀ L T M N u U
    let R := k + k ^ (2 - βbar) + k ^ 2 + h ^ 4
    maxStepEnergy h k α e (2 * (n + 1)) ≤ (1 + 207 * k) * maxStepEnergy h k α e (2 * n) +
      (5 + 488 * (L - L₀) ^ 2) * (L - L₀) * errorResConst T_ext B ^ 2 * (k * R ^ 2) := by
  intro h k e R
  have hh : 0 < h := gridStepX_pos hL (by omega)
  have hk : 0 < k := gridStepT_pos hT hN
  have hk1 : k ≤ 1 := (hk0.trans_eq (stabilityK0_def βbar)).trans (min_le_left _ _)
  have hα0 : 0 < α := by linarith
  have hExt_le : T ≤ T_ext := by linarith [mul_pos hα0 hk]
  have hβ1 : βbar < 1 := hβ23.trans (by norm_num)
  have hβ : ∀ x ∈ Set.Icc L₀ L, ∀ t ∈ Set.Icc 0 T_ext, 0 < βt t ∧ βt t ≤ βbar :=
    fun _ _ t ht ↦ hβt t ht
  have hbc : ∀ m ≤ 2 * (n + 1), HasHomogeneousTwoLayerBC (e m) := fun m hm ↦
    hasHomogeneousTwoLayerBC_gridError hL.le hT.le hExt_le hM hN hsol hU hbc2 (by omega)
  have he0 : e 0 = 0 := gridError_zero hL.le (by omega) hsol hU
  have hr2 := residualSq_div_k_le hk
    (gridNorm_step2Residual_le hL hT hM hN hnN hαlo hαhi hβ1 hβ hk1 hExt hu hsol) hL
  have hs2 := stepEnergy_two_mul_add_two_le hL hT hExt.le hM hN hnN hαlo hαhi hβ23 hk0
    hβt hsol hU hbc2
  have hphi2 : maxStepEnergy h k α e (2 * n + 2) ≤
      (1 + (32 / 9 : ℝ) * k) * maxStepEnergy h k α e (2 * n + 1) +
        32 * (L - L₀) ^ 2 * ((L - L₀) * errorResConst T_ext B ^ 2 * (k * R ^ 2)) := by
    rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, maxStepEnergy_succ_eq]
    have hphi_nn : 0 ≤ maxStepEnergy h k α e (2 * n + 1) :=
      (stepEnergy_nonneg hh.le hk.le hα0.le (hbc 0 (Nat.zero_le _))).trans
        (le_maxStepEnergy h k α e (Nat.zero_le _))
    have hkphi : 0 ≤ (32 / 9 : ℝ) * k * maxStepEnergy h k α e (2 * n + 1) :=
      mul_nonneg (by positivity) hphi_nn
    have hres_nn : 0 ≤ 32 * (L - L₀) ^ 2 *
        ((L - L₀) * errorResConst T_ext B ^ 2 * (k * R ^ 2)) :=
      mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (sub_nonneg.mpr hL.le) (sq_nonneg _))
        (mul_nonneg hk.le (sq_nonneg _)))
    exact max_le (by linarith only [hkphi, hres_nn]) (hs2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hr2
        (mul_nonneg (by norm_num) (sq_nonneg (L - L₀)) : 0 ≤ 32 * (L - L₀) ^ 2))))
  rw [show 2 * (n + 1) = 2 * n + 2 by omega]
  have hkR_nn : 0 ≤ (L - L₀) * errorResConst T_ext B ^ 2 * (k * R ^ 2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hL.le) (sq_nonneg _)) (mul_nonneg hk.le (sq_nonneg _))
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have hr0_sq : gridNorm h (step0Residual L₀ L T M N α (fun _ t ↦ βt t) f u) ^ 2 ≤
        (L - L₀) * errorResConst T_ext B ^ 2 * (k * R ^ 2) := by
      have hr0 := gridNorm_step0Residual_le hL hT hM hN hαlo hαhi hβ1 hβ hk1 hExt.le hu hsol
      have hr0' := residualSq_div_k_le hk hr0 hL
      have hmul := mul_le_mul_of_nonneg_left hr0' hk.le
      rw [mul_div_cancel₀ _ hk.ne'] at hmul
      have hmul' : gridNorm h (step0Residual L₀ L T M N α (fun _ t ↦ βt t) f u) ^ 2 ≤
          (L - L₀) * errorResConst T_ext B ^ 2 * ((k * k) * R ^ 2) :=
        hmul.trans_eq (by ring)
      exact hmul'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hk.le hk1) (sq_nonneg R))
        (mul_nonneg (sub_nonneg.mpr hL.le) (sq_nonneg _) :
          0 ≤ (L - L₀) * errorResConst T_ext B ^ 2))
    have hs1 := (stepEnergy_one_le hL hT hExt.le hM hN hα0 (hβ23.trans (by norm_num)) hβt hsol hU
      hbc2).trans hr0_sq
    have hphi1 : maxStepEnergy h k α e 1 ≤
        (L - L₀) * errorResConst T_ext B ^ 2 * (k * R ^ 2) := by
      rw [show (1 : ℕ) = 0 + 1 by omega, maxStepEnergy_succ_eq, maxStepEnergy_zero h k α he0]
      exact max_le hkR_nn hs1
    rw [mul_zero, maxStepEnergy_zero h k α he0, mul_zero, zero_add]
    have hm1 : (1 + (32 / 9 : ℝ) * k) * maxStepEnergy h k α e 1 ≤
        5 * ((L - L₀) * errorResConst T_ext B ^ 2 * (k * R ^ 2)) :=
      (mul_le_mul_of_nonneg_left hphi1 (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hk1]) hkR_nn)
    have hscale : (5 + 32 * (L - L₀) ^ 2) *
          ((L - L₀) * errorResConst T_ext B ^ 2 * (k * R ^ 2)) ≤
        (5 + 488 * (L - L₀) ^ 2) * ((L - L₀) * errorResConst T_ext B ^ 2 * (k * R ^ 2)) :=
      mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (L - L₀)]) hkR_nn
    linarith only [hphi2, hm1, hscale]
  · have hr1 := residualSq_div_k_le hk
      (gridNorm_step1Residual_le hL hT hM hN hn1 hnN hαlo hαhi hβ1 hβ hk1 hExt.le hu hsol) hL
    have hs1 := stepEnergy_two_mul_succ_le hL hT hExt.le hM hN hn1 hnN hαlo hαhi hβ23 hk0
      hβt hsol hU hbc2
    have hphi2n_nn : 0 ≤ maxStepEnergy h k α e (2 * n) :=
      (stepEnergy_nonneg hh.le hk.le hα0.le (hbc 0 (Nat.zero_le _))).trans
        (le_maxStepEnergy h k α e (Nat.zero_le _))
    have hphi1 : maxStepEnergy h k α e (2 * n + 1) ≤
        (1 + (400 / 9 : ℝ) * k) * maxStepEnergy h k α e (2 * n) +
          100 * (L - L₀) ^ 2 * ((L - L₀) * errorResConst T_ext B ^ 2 * (k * R ^ 2)) := by
      rw [maxStepEnergy_succ_eq]
      have hkphi : 0 ≤ (400 / 9 : ℝ) * k * maxStepEnergy h k α e (2 * n) :=
        mul_nonneg (by positivity) hphi2n_nn
      have hres1_nn : 0 ≤ 100 * (L - L₀) ^ 2 *
          ((L - L₀) * errorResConst T_ext B ^ 2 * (k * R ^ 2)) :=
        mul_nonneg (by positivity) hkR_nn
      exact max_le (by linarith only [hkphi, hres1_nn])
        (hs1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr1
          (mul_nonneg (by norm_num) (sq_nonneg _) : 0 ≤ 100 * (L - L₀) ^ 2))))
    have hc1 : (1 + (32 / 9 : ℝ) * k) * (1 + (400 / 9 : ℝ) * k) ≤ 1 + 207 * k := by
      have hid_c1 : (1 + (32 / 9 : ℝ) * k) * (1 + (400 / 9 : ℝ) * k) =
          1 + (432 / 9 : ℝ) * k + (12800 / 81 : ℝ) * (k * k) := by ring
      linarith only [hid_c1, hk.le, mul_le_of_le_one_right hk.le hk1]
    have hc2 : (1 + (32 / 9 : ℝ) * k) * (100 * (L - L₀) ^ 2) + 32 * (L - L₀) ^ 2 ≤
        (5 + 488 * (L - L₀) ^ 2) := by
      have hLL : 0 ≤ (L - L₀) ^ 2 := sq_nonneg _
      have hmul : (32 / 9 : ℝ) * k * (100 * (L - L₀) ^ 2) ≤
          (32 / 9 : ℝ) * (100 * (L - L₀) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hk1]) (mul_nonneg (by norm_num) hLL)
      have hid_c2 : (1 + (32 / 9 : ℝ) * k) * (100 * (L - L₀) ^ 2) + 32 * (L - L₀) ^ 2 =
          132 * (L - L₀) ^ 2 + (32 / 9 : ℝ) * k * (100 * (L - L₀) ^ 2) := by ring
      linarith only [hid_c2, hmul, hLL]
    calc maxStepEnergy h k α e (2 * n + 2) ≤
          (1 + (32 / 9 : ℝ) * k) * ((1 + (400 / 9 : ℝ) * k) * maxStepEnergy h k α e (2 * n) +
            100 * (L - L₀) ^ 2 * ((L - L₀) * errorResConst T_ext B ^ 2 * (k * R ^ 2))) +
            32 * (L - L₀) ^ 2 * ((L - L₀) * errorResConst T_ext B ^ 2 * (k * R ^ 2)) :=
        hphi2.trans (add_le_add (mul_le_mul_of_nonneg_left hphi1 (by positivity)) le_rfl)
      _ = (1 + (32 / 9 : ℝ) * k) * (1 + (400 / 9 : ℝ) * k) * maxStepEnergy h k α e (2 * n) +
            ((1 + (32 / 9 : ℝ) * k) * (100 * (L - L₀) ^ 2) + 32 * (L - L₀) ^ 2) *
              ((L - L₀) * errorResConst T_ext B ^ 2 * (k * R ^ 2)) := by ring
      _ ≤ (1 + 207 * k) * maxStepEnergy h k α e (2 * n) +
            (5 + 488 * (L - L₀) ^ 2) *
              ((L - L₀) * errorResConst T_ext B ^ 2 * (k * R ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_right hc1 hphi2n_nn)
          (mul_le_mul_of_nonneg_right hc2 hkR_nn)
      _ = _ := by ring

theorem gronwall_two_step {k S : ℝ} (hk : 0 ≤ k) (hS : 0 ≤ S) (Φ : ℕ → ℝ) (hΦ0 : Φ 0 = 0)
    (N : ℕ) (hstep : ∀ n < N, Φ (n + 1) ≤ (1 + 207 * k) * Φ n + S) :
    ∀ n ≤ N, Φ n ≤ Real.exp (207 * (n : ℝ) * k) * ((n : ℝ) * S) := by
  intro n hn
  induction n with
  | zero => simp [hΦ0]
  | succ n ih =>
    have hprev := ih (Nat.le_of_succ_le hn)
    have hstep_n := hstep n hn
    have hexp : 1 + 207 * k ≤ Real.exp (207 * k) := by
      linarith [Real.add_one_le_exp (207 * k)]
    have h1_le_exp : 1 ≤ Real.exp (207 * ((n + 1 : ℕ) : ℝ) * k) :=
      Real.one_le_exp (by positivity)
    have hmul_exp : (1 + 207 * k) * Real.exp (207 * (n : ℝ) * k) ≤
        Real.exp (207 * ((n + 1 : ℕ) : ℝ) * k) := by
      calc (1 + 207 * k) * Real.exp (207 * (n : ℝ) * k)
            ≤ Real.exp (207 * k) * Real.exp (207 * (n : ℝ) * k) :=
              mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = Real.exp (207 * k + 207 * (n : ℝ) * k) := (Real.exp_add _ _).symm
        _ = Real.exp (207 * ((n + 1 : ℕ) : ℝ) * k) := by push_cast; ring_nf
    have hΦ_le : Φ (n + 1) ≤ Real.exp (207 * ((n + 1 : ℕ) : ℝ) * k) * ((n : ℝ) * S) + S := by
      have h1 : (1 + 207 * k) * Φ n ≤
          (1 + 207 * k) * (Real.exp (207 * (n : ℝ) * k) * ((n : ℝ) * S)) :=
        mul_le_mul_of_nonneg_left hprev (by positivity)
      have h2 : (1 + 207 * k) * (Real.exp (207 * (n : ℝ) * k) * ((n : ℝ) * S)) ≤
          Real.exp (207 * ((n + 1 : ℕ) : ℝ) * k) * ((n : ℝ) * S) := by
        calc (1 + 207 * k) * (Real.exp (207 * (n : ℝ) * k) * ((n : ℝ) * S))
              = ((1 + 207 * k) * Real.exp (207 * (n : ℝ) * k)) * ((n : ℝ) * S) := by ring
          _ ≤ Real.exp (207 * ((n + 1 : ℕ) : ℝ) * k) * ((n : ℝ) * S) :=
              mul_le_mul_of_nonneg_right hmul_exp (by positivity)
      linarith
    have hS_le : S ≤ Real.exp (207 * ((n + 1 : ℕ) : ℝ) * k) * S :=
      le_mul_of_one_le_left hS h1_le_exp
    calc Φ (n + 1) ≤ Real.exp (207 * ((n + 1 : ℕ) : ℝ) * k) * ((n : ℝ) * S) +
          Real.exp (207 * ((n + 1 : ℕ) : ℝ) * k) * S := by linarith
      _ = Real.exp (207 * ((n + 1 : ℕ) : ℝ) * k) * (((n + 1 : ℕ) : ℝ) * S) := by
          push_cast; ring

end StepwiseEnergy


end

end Papers.arxiv_2205_05077
