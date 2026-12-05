module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02950.ArchPrecession
public import Papers.arxiv_2203_02950.MinimumTimeAsymptotics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Modified Angular Momentum, Exact Arch-Splitting, and Perturbed Torque Integral Bounds

Formalizes the scaled angular momentum `angMom`, modified angular momentum `modAngMom`, the
fundamental-theorem integral identities along `fullEjectionRTBP` and `fullEjectionHill`, the
exact $n$-arch splitting of the torque integral along `unpertEjection`, and uniform `[0, 2π]`
perturbation, tail, and co-rotating second-difference angle-Lipschitz bounds needed for Lemma 7
and interior-collision exclusion under standard Lean axioms.

## Main declarations

- `angMom`, `modAngMom`, `modAngMom_eq_angMom_add`, `modAngMom_unpertEjection`.
- `modAngMom_fullEjectionRTBP_eq_integral`, `modAngMom_fullEjectionHill_eq_integral`.
- `integral_rtbpTorqueW_unpertEjection_mul_pi_div`,
  `integral_hillTorqueW_unpertEjection_mul_pi_div`.
- `abs_integral_rtbpTorqueW_fullEjection_sub_unpert_le`,
  `abs_integral_hillTorqueW_fullEjection_sub_unpert_le`,
  `abs_integral_rtbpTorqueW_fullEjection_tail_le`,
  `abs_integral_hillTorqueW_fullEjection_tail_le`,
  `abs_integral_rtbpTorqueW_fullEjection_sub_unpert_angle_le`,
  `abs_integral_hillTorqueW_fullEjection_sub_unpert_angle_le`,
  `abs_integral_rtbpTorqueW_fullEjection_tail_angle_le`,
  `abs_integral_hillTorqueW_fullEjection_tail_angle_le`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Section 7 (`main.tex:1636–1695`) & Appendix A (`main.tex:1950–1988`): torque-integral
  representation of `modAngMom`, $n$-arch splitting, and uniform perturbation/tail estimates.
- Section 8 (`main.tex:1715–1741`): Hill limit ($\mu = 1$) counterparts.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_02950

open Filter Set Topology

noncomputable section

/-! ### 1. Angular momentum and modified angular momentum -/

/-- Scaled synodic angular momentum `u * v' - v * u'` on `Fin 4 → ℝ`. -/
@[expose] def angMom (z : Fin 4 → ℝ) : ℝ := z 0 * z 3 - z 1 * z 2

theorem angMom_def (z : Fin 4 → ℝ) : angMom z = z 0 * z 3 - z 1 * z 2 := rfl

@[simp, grind =] theorem angMom_neg (z : Fin 4 → ℝ) : angMom (-z) = angMom z := by
  simp only [angMom_def, Pi.neg_apply]; ring

@[simp] theorem angMom_phaseRot (θ : ℝ) (z : Fin 4 → ℝ) : angMom (phaseRot θ z) = angMom z := by
  rw [angMom_def, angMom_def, phaseRot_apply_zero, phaseRot_apply_one, phaseRot_apply_two,
    phaseRot_apply_three]
  linear_combination (z 0 * z 3 - z 1 * z 2) * Real.cos_sq_add_sin_sq θ

@[simp] theorem angMom_scaledReflX (z : Fin 4 → ℝ) : angMom (scaledReflX z) = angMom z :=
  scaledReflX_angMom z

@[simp] theorem angMom_scaledReflY (z : Fin 4 → ℝ) : angMom (scaledReflY z) = angMom z :=
  scaledReflY_angMom z

@[simp] theorem angMom_scaledSwap (z : Fin 4 → ℝ) : angMom (scaledSwap z) = angMom z :=
  scaledSwap_angMom z

@[simp] theorem angMom_zero_pos {z : Fin 4 → ℝ} (hz0 : z 0 = 0) (hz1 : z 1 = 0) :
    angMom z = 0 := by
  rw [angMom_def, hz0, hz1]; ring

/-- Modified synodic angular momentum `u * v' - v * u' + 2 * ξ^3 * (u^2 + v^2)^2`. -/
@[expose] def modAngMom (ξ : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  z 0 * z 3 - z 1 * z 2 + 2 * ξ ^ 3 * (z 0 ^ 2 + z 1 ^ 2) ^ 2

theorem modAngMom_def (ξ : ℝ) (z : Fin 4 → ℝ) :
    modAngMom ξ z = z 0 * z 3 - z 1 * z 2 + 2 * ξ ^ 3 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 := rfl

theorem modAngMom_eq_angMom_add (ξ : ℝ) (z : Fin 4 → ℝ) :
    modAngMom ξ z = angMom z + 2 * ξ ^ 3 * scaledSqDist z ^ 2 := by
  rw [modAngMom_def, angMom_def, scaledSqDist_def]

@[simp, grind =] theorem modAngMom_neg (ξ : ℝ) (z : Fin 4 → ℝ) :
    modAngMom ξ (-z) = modAngMom ξ z := by
  rw [modAngMom_eq_angMom_add, modAngMom_eq_angMom_add, angMom_neg, scaledSqDist_neg]

@[simp] theorem modAngMom_phaseRot (θ ξ : ℝ) (z : Fin 4 → ℝ) :
    modAngMom ξ (phaseRot θ z) = modAngMom ξ z := by
  rw [modAngMom_eq_angMom_add, modAngMom_eq_angMom_add, angMom_phaseRot, scaledSqDist_phaseRot]

@[simp] theorem modAngMom_zero_pos (ξ : ℝ) {z : Fin 4 → ℝ} (hz0 : z 0 = 0) (hz1 : z 1 = 0) :
    modAngMom ξ z = 0 := by
  rw [modAngMom_def, hz0, hz1]; ring

@[simp] theorem modAngMom_unpertEjection (n : ℕ) (ξ θ₀ T : ℝ) :
    modAngMom ξ (unpertEjection n ξ θ₀ T) = 0 :=
  unpertEjection_modifiedAngularMomentum_zero n ξ θ₀ T

theorem modAngMom_fullEjectionRTBP_zero (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) :
    modAngMom ξ (fullEjectionRTBP μ n ξ θ₀ 0) = 0 := by
  rw [fullEjectionRTBP_zero_time]; exact modAngMom_zero_pos ξ rfl rfl

theorem modAngMom_fullEjectionHill_zero (n : ℕ) (ξ θ₀ : ℝ) :
    modAngMom ξ (fullEjectionHill n ξ θ₀ 0) = 0 := by
  rw [fullEjectionHill_zero_time]; exact modAngMom_zero_pos ξ rfl rfl

theorem abs_modAngMom_sub_angMom_eq (ξ : ℝ) (z : Fin 4 → ℝ) :
    |modAngMom ξ z - angMom z| = 2 * |ξ| ^ 3 * scaledSqDist z ^ 2 := by
  have hnn : 0 ≤ scaledSqDist z ^ 2 := sq_nonneg _
  rw [modAngMom_eq_angMom_add, add_sub_cancel_left, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_of_nonneg hnn]

/-! ### 2. Continuity and Fundamental Theorem of Calculus along full ejection trajectories -/

private lemma continuousOn_disk_lip {B : ℝ} {W : ℝ → ℝ → ℝ} {U : ℝ → (Fin 4 → ℝ)}
    {S : Set ℝ} (hU : ContinuousOn U S) (hD : ∀ T ∈ S, U T 0 ^ 2 + U T 1 ^ 2 ≤ 4)
    (hB : 0 ≤ B) (hlip : ∀ {u₁ v₁ u₂ v₂ : ℝ}, u₁ ^ 2 + v₁ ^ 2 ≤ 4 → u₂ ^ 2 + v₂ ^ 2 ≤ 4 →
      |W u₁ v₁ - W u₂ v₂| ≤ B * (|u₁ - u₂| + |v₁ - v₂|)) :
    ContinuousOn (fun T ↦ W (U T 0) (U T 1)) S := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousOn_iff.mp hU t ht (ε / (2 * (B + 1))) (by positivity)
  refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
  have hpi : ‖U s - U t‖ < ε / (2 * (B + 1)) := by
    simpa [dist_eq_norm] using hcont s hs hst
  have h0 : |U s 0 - U t 0| < ε / (2 * (B + 1)) :=
    (norm_le_pi_norm (U s - U t) 0).trans_lt hpi
  have h1 : |U s 1 - U t 1| < ε / (2 * (B + 1)) :=
    (norm_le_pi_norm (U s - U t) 1).trans_lt hpi
  rw [Real.dist_eq]
  calc |W (U s 0) (U s 1) - W (U t 0) (U t 1)|
      ≤ B * (|U s 0 - U t 0| + |U s 1 - U t 1|) := hlip (hD s hs) (hD t ht)
    _ ≤ (B + 1) * (|U s 0 - U t 0| + |U s 1 - U t 1|) := by
        nlinarith [abs_nonneg (U s 0 - U t 0), abs_nonneg (U s 1 - U t 1)]
    _ < (B + 1) * (ε / (2 * (B + 1)) + ε / (2 * (B + 1))) :=
        mul_lt_mul_of_pos_left (add_lt_add h0 h1) (by linarith)
    _ = ε := by field_simp; ring

private lemma continuousOn_rtbpTorqueW_comp {μ ξ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    (hξ : |ξ| ≤ 1 / 5) {S : Set ℝ} {U : ℝ → (Fin 4 → ℝ)} (hU : ContinuousOn U S)
    (hD : ∀ T ∈ S, U T 0 ^ 2 + U T 1 ^ 2 ≤ 4) :
    ContinuousOn (fun T ↦ rtbpTorqueW μ n ξ (U T 0) (U T 1)) S :=
  continuousOn_disk_lip hU hD (by positivity) fun hu₁ hu₂ ↦
    abs_rtbpTorqueW_sub_rtbpTorqueW_le hμ hn hu₁ hu₂ hξ

private lemma continuousOn_hillTorqueW_comp (ξ : ℝ) {S : Set ℝ} {U : ℝ → (Fin 4 → ℝ)}
    (hU : ContinuousOn U S) (hD : ∀ T ∈ S, U T 0 ^ 2 + U T 1 ^ 2 ≤ 4) :
    ContinuousOn (fun T ↦ hillTorqueW ξ (U T 0) (U T 1)) S :=
  continuousOn_disk_lip hU hD (by positivity) fun hu₁ hu₂ ↦
    abs_hillTorqueW_sub_hillTorqueW_le hu₁ hu₂

/-- Exact FTC identity for `modAngMom` along `fullEjectionRTBP` on `[0, 2π]`. -/
theorem modAngMom_fullEjectionRTBP_eq_integral {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Icc 0 (2 * Real.pi)) :
    modAngMom ξ (fullEjectionRTBP μ n ξ θ₀ T) =
      μ * ∫ s in (0 : ℝ)..T,
        rtbpTorqueW μ n ξ (fullEjectionRTBP μ n ξ θ₀ s 0) (fullEjectionRTBP μ n ξ θ₀ s 1) := by
  have hξ5 : |ξ| ≤ 1 / 5 := hξ.trans pertXiMax_le_inv_five
  have hsol := isScaledRTBPSolutionOn_fullEjectionRTBP hμ hn hξ θ₀
  have hsub : Icc 0 T ⊆ Icc 0 (2 * Real.pi) := fun s hs ↦ ⟨hs.1, hs.2.trans hT.2⟩
  have hf_cont : ContinuousOn (fun s ↦ modAngMom ξ (fullEjectionRTBP μ n ξ θ₀ s)) (Icc 0 T) := by
    have hc := continuousOn_pi.mp (hsol.continuousOn.mono hsub)
    simp_rw [modAngMom_def]
    exact (((hc 0).mul (hc 3)).sub ((hc 1).mul (hc 2))).add
      (continuousOn_const.mul (((hc 0).pow 2).add ((hc 1).pow 2) |>.pow 2))
  have hf_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt (fun r ↦ modAngMom ξ (fullEjectionRTBP μ n ξ θ₀ r))
        (μ * rtbpTorqueW μ n ξ (fullEjectionRTBP μ n ξ θ₀ s 0)
          (fullEjectionRTBP μ n ξ θ₀ s 1)) s := fun s hs ↦ by
    have hs2 : s ∈ Ioo 0 (2 * Real.pi) := ⟨hs.1, hs.2.trans_le hT.2⟩
    have hd := hsol.hasDerivWithinAt_modifiedAngularMomentum hμ (Ioo_subset_Icc_self hs2)
    have hnhds : Icc 0 (2 * Real.pi) ∈ 𝓝 s :=
      Filter.mem_of_superset (Ioo_mem_nhds hs2.1 hs2.2) Ioo_subset_Icc_self
    simpa only [modAngMom_def] using hd.hasDerivAt hnhds
  have hw_cont : ContinuousOn (fun s ↦ μ * rtbpTorqueW μ n ξ (fullEjectionRTBP μ n ξ θ₀ s 0)
      (fullEjectionRTBP μ n ξ θ₀ s 1)) (Icc 0 T) :=
    continuousOn_const.mul <| continuousOn_rtbpTorqueW_comp hμ hn hξ5
      (hsol.continuousOn.mono hsub) fun s hs ↦
        (fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ₀ (hsub hs)).trans (by norm_num)
  have hint := hw_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hT.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.1 hf_cont hf_deriv hint
  rw [modAngMom_fullEjectionRTBP_zero, sub_zero, intervalIntegral.integral_const_mul] at hftc
  exact hftc.symm

/-- Exact FTC identity for `modAngMom` along `fullEjectionHill` on `[0, 2π]`. -/
theorem modAngMom_fullEjectionHill_eq_integral {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Icc 0 (2 * Real.pi)) :
    modAngMom ξ (fullEjectionHill n ξ θ₀ T) =
      ∫ s in (0 : ℝ)..T,
        hillTorqueW ξ (fullEjectionHill n ξ θ₀ s 0) (fullEjectionHill n ξ θ₀ s 1) := by
  have hsol := isScaledHillSolutionOn_fullEjectionHill hn hξ θ₀
  have hsub : Icc 0 T ⊆ Icc 0 (2 * Real.pi) := fun s hs ↦ ⟨hs.1, hs.2.trans hT.2⟩
  have hf_cont : ContinuousOn (fun s ↦ modAngMom ξ (fullEjectionHill n ξ θ₀ s)) (Icc 0 T) := by
    have hc := continuousOn_pi.mp (hsol.continuousOn.mono hsub)
    simp_rw [modAngMom_def]
    exact (((hc 0).mul (hc 3)).sub ((hc 1).mul (hc 2))).add
      (continuousOn_const.mul (((hc 0).pow 2).add ((hc 1).pow 2) |>.pow 2))
  have hf_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt (fun r ↦ modAngMom ξ (fullEjectionHill n ξ θ₀ r))
        (hillTorqueW ξ (fullEjectionHill n ξ θ₀ s 0)
          (fullEjectionHill n ξ θ₀ s 1)) s := fun s hs ↦ by
    have hs2 : s ∈ Ioo 0 (2 * Real.pi) := ⟨hs.1, hs.2.trans_le hT.2⟩
    have hd := hsol.hasDerivWithinAt_modifiedAngularMomentum (Ioo_subset_Icc_self hs2)
    have hnhds : Icc 0 (2 * Real.pi) ∈ 𝓝 s :=
      Filter.mem_of_superset (Ioo_mem_nhds hs2.1 hs2.2) Ioo_subset_Icc_self
    simpa only [modAngMom_def] using hd.hasDerivAt hnhds
  have hw_cont : ContinuousOn (fun s ↦ hillTorqueW ξ (fullEjectionHill n ξ θ₀ s 0)
      (fullEjectionHill n ξ θ₀ s 1)) (Icc 0 T) :=
    continuousOn_hillTorqueW_comp ξ (hsol.continuousOn.mono hsub) fun s hs ↦
      (fullEjectionHill_norm_sq_le_two hn hξ θ₀ (hsub hs)).trans (by norm_num)
  have hint := hw_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hT.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.1 hf_cont hf_deriv hint
  rw [modAngMom_fullEjectionHill_zero, sub_zero] at hftc
  exact hftc.symm

/-! ### 3. Exact arch-splitting of the torque integral along `unpertEjection` -/

private lemma ejectionRotHalf_add_nat_mul_pi_div {n : ℕ} (hn : 1 ≤ n) (ξ σ : ℝ) (j : ℕ) :
    ejectionRotHalf n ξ ((σ + (j : ℝ) * Real.pi) / (n : ℝ)) =
      (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3 +
        (σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_of_ne_zero (by omega) |>.ne'
  have harg : (n : ℝ) * ((σ + (j : ℝ) * Real.pi) / (n : ℝ)) = σ + (j : ℝ) * Real.pi := by
    field_simp [hn0]
  have hcos : Real.cos (σ + (j : ℝ) * Real.pi) = (-1 : ℝ) ^ j * Real.cos σ := by
    rw [Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring
  have hsin : Real.sin (σ + (j : ℝ) * Real.pi) = (-1 : ℝ) ^ j * Real.sin σ := by
    rw [Real.sin_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring
  have h12 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [ejectionRotHalf_def, harg, hcos, hsin]
  calc (((σ + (j : ℝ) * Real.pi) / (n : ℝ) -
        (-1 : ℝ) ^ j * Real.cos σ * ((-1 : ℝ) ^ j * Real.sin σ) / (n : ℝ)) * ξ ^ 3)
      = (((σ + (j : ℝ) * Real.pi) / (n : ℝ) -
          ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * (Real.cos σ * Real.sin σ) / (n : ℝ)) * ξ ^ 3) := by ring
    _ = ((σ + (j : ℝ) * Real.pi - Real.cos σ * Real.sin σ) / (n : ℝ)) * ξ ^ 3 := by
        rw [h12, one_mul]; ring
    _ = (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3 +
          (σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3 := by ring

private lemma torqueW_unpertEjection_shift_aux {W : ℝ → ℝ → ℝ} (hW_neg : ∀ u v, W (-u) (-v) = W u v)
    {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ σ : ℝ) (j : ℕ) :
    let φ := (θ₀ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3) -
      (σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3
    W (unpertEjection n ξ θ₀ ((σ + (j : ℝ) * Real.pi) / (n : ℝ)) 0)
      (unpertEjection n ξ θ₀ ((σ + (j : ℝ) * Real.pi) / (n : ℝ)) 1) =
      W (Real.sin σ * Real.cos φ) (Real.sin σ * Real.sin φ) := by
  intro φ
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_of_ne_zero (by omega) |>.ne'
  have harg : (n : ℝ) * ((σ + (j : ℝ) * Real.pi) / (n : ℝ)) = σ + (j : ℝ) * Real.pi := by
    field_simp [hn0]
  have hsin : Real.sin (σ + (j : ℝ) * Real.pi) = (-1 : ℝ) ^ j * Real.sin σ := by
    rw [Real.sin_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring
  have hrot : θ₀ - ejectionRotHalf n ξ ((σ + (j : ℝ) * Real.pi) / (n : ℝ)) = φ := by
    rw [ejectionRotHalf_add_nat_mul_pi_div hn ξ σ j]; dsimp [φ]; ring
  rw [unpertEjection_apply_zero, unpertEjection_apply_one, harg, hrot, hsin]
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hpow : (-1 : ℝ) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hpow, one_mul]; congr 1 <;> ring
  · have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow]; norm_num
    rw [hpow]
    have h0 : Real.cos φ * (-1 * Real.sin σ) = -(Real.sin σ * Real.cos φ) := by ring
    have h1 : Real.sin φ * (-1 * Real.sin σ) = -(Real.sin σ * Real.sin φ) := by ring
    rw [h0, h1, hW_neg]

private lemma intervalIntegral_unpertEjection_arch {W : ℝ → ℝ → ℝ}
    (hW_neg : ∀ u v, W (-u) (-v) = W u v) {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ : ℝ) (j : ℕ) :
    ∫ T in ((j : ℝ) * Real.pi / (n : ℝ))..(((j + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)),
        W (unpertEjection n ξ θ₀ T 0) (unpertEjection n ξ θ₀ T 1) =
      (1 / (n : ℝ)) * ∫ σ in (0 : ℝ)..Real.pi,
        W (Real.sin σ * Real.cos ((θ₀ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3) -
            (σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3))
          (Real.sin σ * Real.sin ((θ₀ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3) -
            (σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hcomp := intervalIntegral.integral_comp_mul_add
    (f := fun T ↦ W (unpertEjection n ξ θ₀ T 0) (unpertEjection n ξ θ₀ T 1))
    (a := (0 : ℝ)) (b := Real.pi) (inv_ne_zero hn_ne) ((j : ℝ) * Real.pi / (n : ℝ))
  have ha : (n : ℝ)⁻¹ * 0 + (j : ℝ) * Real.pi / (n : ℝ) = (j : ℝ) * Real.pi / (n : ℝ) := by ring
  have hb : (n : ℝ)⁻¹ * Real.pi + (j : ℝ) * Real.pi / (n : ℝ) =
      (((j + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) := by push_cast; ring
  have hinv_inv : ((n : ℝ)⁻¹)⁻¹ = (n : ℝ) := inv_inv _
  rw [ha, hb, hinv_inv, smul_eq_mul] at hcomp
  have hcongr : ∫ σ in (0 : ℝ)..Real.pi,
      W (unpertEjection n ξ θ₀ ((n : ℝ)⁻¹ * σ + (j : ℝ) * Real.pi / (n : ℝ)) 0)
        (unpertEjection n ξ θ₀ ((n : ℝ)⁻¹ * σ + (j : ℝ) * Real.pi / (n : ℝ)) 1) =
      ∫ σ in (0 : ℝ)..Real.pi,
        W (Real.sin σ * Real.cos ((θ₀ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3) -
            (σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3))
          (Real.sin σ * Real.sin ((θ₀ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3) -
            (σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3)) := by
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    have heq_arg : (n : ℝ)⁻¹ * σ + (j : ℝ) * Real.pi / (n : ℝ) =
        (σ + (j : ℝ) * Real.pi) / (n : ℝ) := by ring
    rw [heq_arg]
    exact torqueW_unpertEjection_shift_aux hW_neg hn ξ θ₀ σ j
  rw [← hcongr, hcomp]
  field_simp [hn_ne]

private lemma intervalIntegral_unpertEjection_mul_pi_div {W : ℝ → ℝ → ℝ}
    (hW_neg : ∀ u v, W (-u) (-v) = W u v) {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ : ℝ)
    (hint : ∀ a b : ℝ, IntervalIntegrable
      (fun T ↦ W (unpertEjection n ξ θ₀ T 0) (unpertEjection n ξ θ₀ T 1))
      MeasureTheory.volume a b)
    (m : ℕ) :
    ∫ T in (0 : ℝ)..((m : ℝ) * Real.pi / (n : ℝ)),
        W (unpertEjection n ξ θ₀ T 0) (unpertEjection n ξ θ₀ T 1) =
      (1 / (n : ℝ)) * ∑ j ∈ Finset.range m, ∫ σ in (0 : ℝ)..Real.pi,
        W (Real.sin σ * Real.cos ((θ₀ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3) -
            (σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3))
          (Real.sin σ * Real.sin ((θ₀ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3) -
            (σ - Real.cos σ * Real.sin σ) / (n : ℝ) * ξ ^ 3)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih,
      ← intervalIntegral_unpertEjection_arch hW_neg hn ξ θ₀ m]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hint 0 ((m : ℝ) * Real.pi / (n : ℝ)))
      (hint ((m : ℝ) * Real.pi / (n : ℝ)) (((m + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)))).symm

/-- Exact `m`-arch splitting of `rtbpTorqueW` along `unpertEjection` (`0 ≤ m`, `1 ≤ n`). -/
theorem integral_rtbpTorqueW_unpertEjection_mul_pi_div {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1)
    (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5) (θ₀ : ℝ) (m : ℕ) :
    ∫ T in (0 : ℝ)..((m : ℝ) * Real.pi / (n : ℝ)),
        rtbpTorqueW μ n ξ (unpertEjection n ξ θ₀ T 0) (unpertEjection n ξ θ₀ T 1) =
      (1 / (n : ℝ)) * ∑ j ∈ Finset.range m,
        rtbpArchIntegral μ n ξ (θ₀ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun T ↦ rtbpTorqueW μ n ξ (unpertEjection n ξ θ₀ T 0) (unpertEjection n ξ θ₀ T 1))
      MeasureTheory.volume a b := fun a b ↦
    ((continuousOn_rtbpTorqueW_comp hμ hn hξ
      (continuous_unpertEjection n ξ θ₀).continuousOn
      fun T _ ↦ (unpertEjection_norm_sq_le_one n ξ θ₀ T).trans (by norm_num)).mono
      (Set.subset_univ (uIcc a b))).intervalIntegrable
  simpa only [rtbpArchIntegral_def] using
    intervalIntegral_unpertEjection_mul_pi_div (rtbpTorqueW_neg μ n ξ) hn ξ θ₀ hint m

/-- Exact `m`-arch splitting of `hillTorqueW` along `unpertEjection` (`0 ≤ m`, `1 ≤ n`). -/
theorem integral_hillTorqueW_unpertEjection_mul_pi_div {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ : ℝ) (m : ℕ) :
    ∫ T in (0 : ℝ)..((m : ℝ) * Real.pi / (n : ℝ)),
        hillTorqueW ξ (unpertEjection n ξ θ₀ T 0) (unpertEjection n ξ θ₀ T 1) =
      (1 / (n : ℝ)) * ∑ j ∈ Finset.range m,
        hillArchIntegral n ξ (θ₀ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun T ↦ hillTorqueW ξ (unpertEjection n ξ θ₀ T 0) (unpertEjection n ξ θ₀ T 1))
      MeasureTheory.volume a b := fun a b ↦
    ((continuousOn_hillTorqueW_comp ξ
      (continuous_unpertEjection n ξ θ₀).continuousOn
      fun T _ ↦ (unpertEjection_norm_sq_le_one n ξ θ₀ T).trans (by norm_num)).mono
      (Set.subset_univ (uIcc a b))).intervalIntegrable
  simpa only [hillArchIntegral_def] using
    intervalIntegral_unpertEjection_mul_pi_div (hillTorqueW_neg ξ) hn ξ θ₀ hint m

/-! ### 4. Perturbed torque error, tail bounds, and co-rotating angle-Lipschitz bounds -/

private lemma abs_intervalIntegral_le_of_bound {a b M : ℝ} {f : ℝ → ℝ} (_hM : 0 ≤ M)
    (hbd : ∀ s ∈ uIcc a b, |f s| ≤ M) :
    |∫ s in a..b, f s| ≤ M * |b - a| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := a) (b := b)
    (C := M) fun s hs ↦ by simpa [Real.norm_eq_abs] using hbd s (uIoc_subset_uIcc hs)
  simpa [Real.norm_eq_abs] using h

private lemma m_pi_div_n_mem_Icc {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) :
    (m : ℝ) * Real.pi / (n : ℝ) ∈ Icc 0 (2 * Real.pi) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hm_le : (m : ℝ) ≤ n := by exact_mod_cast hm
  refine ⟨by positivity, ?_⟩
  calc (m : ℝ) * Real.pi / (n : ℝ) ≤ (n : ℝ) * Real.pi / (n : ℝ) := by
        gcongr
    _ = Real.pi := by field_simp [hn_pos.ne']
    _ ≤ 2 * Real.pi := by linarith [Real.pi_pos]

private lemma abs_integral_pert_sub_unpert_core {W : ℝ → ℝ → ℝ} {n m : ℕ} {α ξ : ℝ}
    {U U₀ : ℝ → (Fin 4 → ℝ)}
    (hn : 1 ≤ n) (_hm : m ≤ n) (hα₀ : 0 ≤ α)
    (hW_int : IntervalIntegrable (fun s ↦ W (U s 0) (U s 1))
      MeasureTheory.volume 0 ((m : ℝ) * Real.pi / (n : ℝ)))
    (hW₀_int : IntervalIntegrable (fun s ↦ W (U₀ s 0) (U₀ s 1))
      MeasureTheory.volume 0 ((m : ℝ) * Real.pi / (n : ℝ)))
    (hpt : ∀ s ∈ Icc 0 ((m : ℝ) * Real.pi / (n : ℝ)),
      |W (U s 0) (U s 1) - W (U₀ s 0) (U₀ s 1)| ≤ 3000000000000000 * α * |ξ| ^ 12 / (n : ℝ)) :
    |(∫ s in (0 : ℝ)..((m : ℝ) * Real.pi / (n : ℝ)), W (U s 0) (U s 1)) -
        (∫ s in (0 : ℝ)..((m : ℝ) * Real.pi / (n : ℝ)), W (U₀ s 0) (U₀ s 1))| ≤
      12000000000000000 * ((m : ℝ) / (n : ℝ)) * α * |ξ| ^ 12 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hb0 : 0 ≤ (m : ℝ) * Real.pi / (n : ℝ) := by positivity
  rw [← intervalIntegral.integral_sub hW_int hW₀_int]
  have hbd := abs_intervalIntegral_le_of_bound (M := 3000000000000000 * α * |ξ| ^ 12 / (n : ℝ))
    (by positivity) fun s hs ↦ hpt s (by rwa [uIcc_of_le hb0] at hs)
  rw [sub_zero, abs_of_nonneg hb0] at hbd
  have hlen : (m : ℝ) * Real.pi / (n : ℝ) ≤ 4 * ((m : ℝ) / (n : ℝ)) := by
    calc (m : ℝ) * Real.pi / (n : ℝ) = Real.pi * ((m : ℝ) / (n : ℝ)) := by ring
      _ ≤ 4 * ((m : ℝ) / (n : ℝ)) := by gcongr; exact Real.pi_lt_four.le
  calc |∫ s in (0 : ℝ)..((m : ℝ) * Real.pi / (n : ℝ)), (W (U s 0) (U s 1) - W (U₀ s 0) (U₀ s 1))|
      ≤ (3000000000000000 * α * |ξ| ^ 12 / (n : ℝ)) * ((m : ℝ) * Real.pi / (n : ℝ)) := hbd
    _ ≤ (3000000000000000 * α * |ξ| ^ 12 / (n : ℝ)) * (4 * ((m : ℝ) / (n : ℝ))) := by gcongr
    _ = 12000000000000000 * ((m : ℝ) / (n : ℝ)) * α * |ξ| ^ 12 / (n : ℝ) := by ring

/-- Uniform `m`-arch perturbation difference bound between `fullEjectionRTBP` and `unpertEjection`.
Note: valid for all `m ≤ n` (`0 ≤ m`). -/
theorem abs_integral_rtbpTorqueW_fullEjection_sub_unpert_le {μ : ℝ} {n m : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hm : m ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    |(∫ s in (0 : ℝ)..((m : ℝ) * Real.pi / (n : ℝ)),
          rtbpTorqueW μ n ξ (fullEjectionRTBP μ n ξ θ₀ s 0) (fullEjectionRTBP μ n ξ θ₀ s 1)) -
        (∫ s in (0 : ℝ)..((m : ℝ) * Real.pi / (n : ℝ)),
          rtbpTorqueW μ n ξ (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1))| ≤
      12000000000000000 * ((m : ℝ) / (n : ℝ)) * μ * |ξ| ^ 12 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hξ5 : |ξ| ≤ 1 / 5 := hξ.trans pertXiMax_le_inv_five
  have hm_mem := m_pi_div_n_mem_Icc hn hm
  have hsub : Icc 0 ((m : ℝ) * Real.pi / (n : ℝ)) ⊆ Icc 0 (2 * Real.pi) := fun s hs ↦
    ⟨hs.1, hs.2.trans hm_mem.2⟩
  have hW_int : IntervalIntegrable (fun s ↦ rtbpTorqueW μ n ξ
      (fullEjectionRTBP μ n ξ θ₀ s 0) (fullEjectionRTBP μ n ξ θ₀ s 1))
      MeasureTheory.volume 0 ((m : ℝ) * Real.pi / (n : ℝ)) :=
    (continuousOn_rtbpTorqueW_comp hμ hn hξ5
      ((continuousOn_fullEjectionRTBP μ n ξ θ₀).mono hsub)
      fun s hs ↦ (fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ₀ (hsub hs)).trans (by norm_num))
      |>.intervalIntegrable_of_Icc hm_mem.1
  have hW₀_int : IntervalIntegrable (fun s ↦ rtbpTorqueW μ n ξ
      (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1))
      MeasureTheory.volume 0 ((m : ℝ) * Real.pi / (n : ℝ)) :=
    (continuousOn_rtbpTorqueW_comp hμ hn hξ5 (continuous_unpertEjection n ξ θ₀).continuousOn
      fun s _ ↦ (unpertEjection_norm_sq_le_one n ξ θ₀ s).trans (by norm_num))
      |>.intervalIntegrable_of_Icc hm_mem.1
  refine abs_integral_pert_sub_unpert_core hn hm hμ.1.le hW_int hW₀_int fun s hs ↦ ?_
  have hs2 := hsub hs
  have hd1 := (fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ₀ hs2).trans (by norm_num : (2 : ℝ) ≤ 4)
  have hd0 := (unpertEjection_norm_sq_le_one n ξ θ₀ s).trans (by norm_num : (1 : ℝ) ≤ 4)
  have hlip := abs_rtbpTorqueW_sub_rtbpTorqueW_le hμ hn hd1 hd0 hξ5
  have hw := (weightedStateNorm_le_weightedSupNorm n
    (continuousOn_pertFixedPointRTBP μ n ξ θ₀) hs2).trans
    (weightedSupNorm_pertFixedPointRTBP_le hμ hn hξ θ₀)
  have hpos := abs_pos_sum_le_weightedStateNorm hn (pertFixedPointRTBP μ n ξ θ₀ s)
  have hdiff : |fullEjectionRTBP μ n ξ θ₀ s 0 - unpertEjection n ξ θ₀ s 0| +
      |fullEjectionRTBP μ n ξ θ₀ s 1 - unpertEjection n ξ θ₀ s 1| ≤
      2 * pertM1 * μ * |ξ| ^ 6 / (n : ℝ) := by
    rw [fullEjectionRTBP_def, Pi.add_apply, add_sub_cancel_left, Pi.add_apply, add_sub_cancel_left]
    have h6 : ξ ^ 6 = |ξ| ^ 6 := by
      rw [show ξ ^ 6 = (ξ ^ 2) ^ 3 by ring, show |ξ| ^ 6 = (|ξ| ^ 2) ^ 3 by ring, sq_abs]
    rw [h6] at hw
    exact hpos.trans (div_le_div_of_nonneg_right hw hn_pos.le)
  calc |rtbpTorqueW μ n ξ (fullEjectionRTBP μ n ξ θ₀ s 0) (fullEjectionRTBP μ n ξ θ₀ s 1) -
        rtbpTorqueW μ n ξ (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1)|
      ≤ 1250000 * |ξ| ^ 6 * (|fullEjectionRTBP μ n ξ θ₀ s 0 - unpertEjection n ξ θ₀ s 0| +
          |fullEjectionRTBP μ n ξ θ₀ s 1 - unpertEjection n ξ θ₀ s 1|) := hlip
    _ ≤ 1250000 * |ξ| ^ 6 * (2 * pertM1 * μ * |ξ| ^ 6 / (n : ℝ)) := by gcongr
    _ = 3000000000000000 * μ * |ξ| ^ 12 / (n : ℝ) := by rw [pertM1_def]; ring

/-- Uniform `m`-arch perturbation difference bound between `fullEjectionHill` and `unpertEjection`.
Note: valid for all `m ≤ n` (`0 ≤ m`). -/
theorem abs_integral_hillTorqueW_fullEjection_sub_unpert_le {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    |(∫ s in (0 : ℝ)..((m : ℝ) * Real.pi / (n : ℝ)),
          hillTorqueW ξ (fullEjectionHill n ξ θ₀ s 0) (fullEjectionHill n ξ θ₀ s 1)) -
        (∫ s in (0 : ℝ)..((m : ℝ) * Real.pi / (n : ℝ)),
          hillTorqueW ξ (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1))| ≤
      12000000000000000 * ((m : ℝ) / (n : ℝ)) * |ξ| ^ 12 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hm_mem := m_pi_div_n_mem_Icc hn hm
  have hsub : Icc 0 ((m : ℝ) * Real.pi / (n : ℝ)) ⊆ Icc 0 (2 * Real.pi) := fun s hs ↦
    ⟨hs.1, hs.2.trans hm_mem.2⟩
  have hW_int : IntervalIntegrable (fun s ↦ hillTorqueW ξ
      (fullEjectionHill n ξ θ₀ s 0) (fullEjectionHill n ξ θ₀ s 1))
      MeasureTheory.volume 0 ((m : ℝ) * Real.pi / (n : ℝ)) :=
    (continuousOn_hillTorqueW_comp ξ ((continuousOn_fullEjectionHill n ξ θ₀).mono hsub)
      fun s hs ↦ (fullEjectionHill_norm_sq_le_two hn hξ θ₀ (hsub hs)).trans (by norm_num))
      |>.intervalIntegrable_of_Icc hm_mem.1
  have hW₀_int : IntervalIntegrable (fun s ↦ hillTorqueW ξ
      (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1))
      MeasureTheory.volume 0 ((m : ℝ) * Real.pi / (n : ℝ)) :=
    (continuousOn_hillTorqueW_comp ξ (continuous_unpertEjection n ξ θ₀).continuousOn
      fun s _ ↦ (unpertEjection_norm_sq_le_one n ξ θ₀ s).trans (by norm_num))
      |>.intervalIntegrable_of_Icc hm_mem.1
  simpa only [mul_one] using
    abs_integral_pert_sub_unpert_core hn hm zero_le_one hW_int hW₀_int fun s hs ↦ by
      have hs2 := hsub hs
      have hd1 := (fullEjectionHill_norm_sq_le_two hn hξ θ₀ hs2).trans (by norm_num : (2 : ℝ) ≤ 4)
      have hd0 := (unpertEjection_norm_sq_le_one n ξ θ₀ s).trans (by norm_num : (1 : ℝ) ≤ 4)
      have hlip := abs_hillTorqueW_sub_hillTorqueW_le (ξ := ξ) hd1 hd0
      have hw := (weightedStateNorm_le_weightedSupNorm n
        (continuousOn_pertFixedPointHill n ξ θ₀) hs2).trans
        (weightedSupNorm_pertFixedPointHill_le hn hξ θ₀)
      have hpos := abs_pos_sum_le_weightedStateNorm hn (pertFixedPointHill n ξ θ₀ s)
      have hdiff : |fullEjectionHill n ξ θ₀ s 0 - unpertEjection n ξ θ₀ s 0| +
          |fullEjectionHill n ξ θ₀ s 1 - unpertEjection n ξ θ₀ s 1| ≤
          2 * pertM1 * |ξ| ^ 6 / (n : ℝ) := by
        rw [fullEjectionHill_def, Pi.add_apply, add_sub_cancel_left, Pi.add_apply,
          add_sub_cancel_left]
        have h6 : ξ ^ 6 = |ξ| ^ 6 := by
          rw [show ξ ^ 6 = (ξ ^ 2) ^ 3 by ring, show |ξ| ^ 6 = (|ξ| ^ 2) ^ 3 by ring, sq_abs]
        rw [h6] at hw
        exact hpos.trans (div_le_div_of_nonneg_right hw hn_pos.le)
      calc |hillTorqueW ξ (fullEjectionHill n ξ θ₀ s 0) (fullEjectionHill n ξ θ₀ s 1) -
            hillTorqueW ξ (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1)|
          ≤ 1250000 * |ξ| ^ 6 * (|fullEjectionHill n ξ θ₀ s 0 - unpertEjection n ξ θ₀ s 0| +
              |fullEjectionHill n ξ θ₀ s 1 - unpertEjection n ξ θ₀ s 1|) := hlip
        _ ≤ 1250000 * |ξ| ^ 6 * (2 * pertM1 * |ξ| ^ 6 / (n : ℝ)) := by gcongr
        _ = 3000000000000000 * 1 * |ξ| ^ 12 / (n : ℝ) := by rw [pertM1_def]; ring

private lemma abs_disk_norm_sum_le_two {u v : ℝ} (h : u ^ 2 + v ^ 2 ≤ 2) : |u| + |v| ≤ 2 := by
  have h2 : (|u| + |v|) ^ 2 ≤ 4 := by
    have hu : |u| ^ 2 = u ^ 2 := sq_abs u
    have hv : |v| ^ 2 = v ^ 2 := sq_abs v
    nlinarith [sq_nonneg (|u| - |v|)]
  nlinarith [abs_nonneg u, abs_nonneg v]

/-- Tail torque-integral bound along `fullEjectionRTBP` on `[a .. T] ⊆ [0, 2π]`. -/
theorem abs_integral_rtbpTorqueW_fullEjection_tail_le {μ : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ a T : ℝ)
    (ha : a ∈ Icc 0 (2 * Real.pi)) (hT : T ∈ Icc 0 (2 * Real.pi)) :
    |∫ s in a..T,
        rtbpTorqueW μ n ξ (fullEjectionRTBP μ n ξ θ₀ s 0) (fullEjectionRTBP μ n ξ θ₀ s 1)| ≤
      2500000 * |ξ| ^ 6 * |T - a| := by
  have hξ5 : |ξ| ≤ 1 / 5 := hξ.trans pertXiMax_le_inv_five
  refine abs_intervalIntegral_le_of_bound (by positivity) fun s hs ↦ ?_
  have hs2 : s ∈ Icc 0 (2 * Real.pi) :=
    uIcc_subset_Icc ha hT hs
  have hd := fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ₀ hs2
  have hlip := abs_rtbpTorqueW_sub_rtbpTorqueW_le (u₂ := 0) (v₂ := 0) hμ hn
    (hd.trans (by norm_num)) (by norm_num) hξ5
  rw [rtbpTorqueW_zero_coords, sub_zero, sub_zero, sub_zero] at hlip
  exact hlip.trans
    ((mul_le_mul_of_nonneg_left (abs_disk_norm_sum_le_two hd)
      (by positivity : 0 ≤ 1250000 * |ξ| ^ 6)).trans_eq (by ring))

/-- Tail torque-integral bound along `fullEjectionHill` on `[a .. T] ⊆ [0, 2π]`. -/
theorem abs_integral_hillTorqueW_fullEjection_tail_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ a T : ℝ)
    (ha : a ∈ Icc 0 (2 * Real.pi)) (hT : T ∈ Icc 0 (2 * Real.pi)) :
    |∫ s in a..T,
        hillTorqueW ξ (fullEjectionHill n ξ θ₀ s 0) (fullEjectionHill n ξ θ₀ s 1)| ≤
      2500000 * |ξ| ^ 6 * |T - a| := by
  refine abs_intervalIntegral_le_of_bound (by positivity) fun s hs ↦ ?_
  have hs2 : s ∈ Icc 0 (2 * Real.pi) := uIcc_subset_Icc ha hT hs
  have hd := fullEjectionHill_norm_sq_le_two hn hξ θ₀ hs2
  have hlip := abs_hillTorqueW_sub_hillTorqueW_le (ξ := ξ) (u₂ := 0) (v₂ := 0)
    (hd.trans (by norm_num)) (by norm_num)
  rw [hillTorqueW_zero_coords, sub_zero, sub_zero, sub_zero] at hlip
  exact hlip.trans
    ((mul_le_mul_of_nonneg_left (abs_disk_norm_sum_le_two hd)
      (by positivity : 0 ≤ 1250000 * |ξ| ^ 6)).trans_eq (by ring))

private lemma torqueW_second_diff_corot_pointwise {W : ℝ → ℝ → ℝ} {n : ℕ} {α ξ θ₁ θ₂ s : ℝ}
    {U U₀ W_cor : ℝ → ℝ → (Fin 4 → ℝ)}
    (hn : 1 ≤ n) (_hα₀ : 0 ≤ α)
    (hlip : ∀ {u₁ v₁ u₂ v₂ : ℝ}, u₁ ^ 2 + v₁ ^ 2 ≤ 4 → u₂ ^ 2 + v₂ ^ 2 ≤ 4 →
      |W u₁ v₁ - W u₂ v₂| ≤ 1250000 * |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|))
    (hsd : ∀ {u₁ v₁ u₂ v₂ hu hv : ℝ},
      u₁ ^ 2 + v₁ ^ 2 ≤ 4 → (u₁ + hu) ^ 2 + (v₁ + hv) ^ 2 ≤ 4 →
      u₂ ^ 2 + v₂ ^ 2 ≤ 4 → (u₂ + hu) ^ 2 + (v₂ + hv) ^ 2 ≤ 4 →
      |(W (u₁ + hu) (v₁ + hv) - W u₁ v₁) - (W (u₂ + hu) (v₂ + hv) - W u₂ v₂)| ≤
        80000000 * |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) * (|hu| + |hv|))
    (hU₀_eq : ∀ θ, U₀ θ s = unpertEjection n ξ θ s)
    (hU_eq : ∀ θ, U θ s = U₀ θ s + phaseRot θ (W_cor θ s))
    (h10 : U₀ θ₁ s 0 ^ 2 + U₀ θ₁ s 1 ^ 2 ≤ 4)
    (h11 : U θ₁ s 0 ^ 2 + U θ₁ s 1 ^ 2 ≤ 4)
    (h20 : U₀ θ₂ s 0 ^ 2 + U₀ θ₂ s 1 ^ 2 ≤ 4)
    (h21 : U θ₂ s 0 ^ 2 + U θ₂ s 1 ^ 2 ≤ 4)
    (h21_cross : (U₀ θ₂ s 0 + phaseRot θ₁ (W_cor θ₁ s) 0) ^ 2 +
      (U₀ θ₂ s 1 + phaseRot θ₁ (W_cor θ₁ s) 1) ^ 2 ≤ 4)
    (hW1 : weightedStateNorm n (W_cor θ₁ s) ≤ 4 * pertM1 * α * |ξ| ^ 6)
    (hH1 : |phaseRot θ₁ (W_cor θ₁ s) 0| + |phaseRot θ₁ (W_cor θ₁ s) 1| ≤
      2 * pertM1 * α * |ξ| ^ 6 / (n : ℝ))
    (hW_lip : weightedStateNorm n (W_cor θ₁ s - W_cor θ₂ s) ≤
      pertCorotAngleLip * α * |ξ| ^ 6 * |θ₁ - θ₂|) :
    |(W (U θ₁ s 0) (U θ₁ s 1) - W (U₀ θ₁ s 0) (U₀ θ₁ s 1)) -
        (W (U θ₂ s 0) (U θ₂ s 1) - W (U₀ θ₂ s 0) (U₀ θ₂ s 1))| ≤
      1000000000000000000 * α * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂| := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  let h0 : ℝ := phaseRot θ₁ (W_cor θ₁ s) 0
  let h1 : ℝ := phaseRot θ₁ (W_cor θ₁ s) 1
  have h11' : (U₀ θ₁ s 0 + h0) ^ 2 + (U₀ θ₁ s 1 + h1) ^ 2 ≤ 4 := by
    simpa only [hU_eq θ₁, Pi.add_apply, h0, h1] using h11
  have hb1 := hsd h10 h11' h20 h21_cross
  have hb2 := hlip (u₁ := U₀ θ₂ s 0 + h0) (v₁ := U₀ θ₂ s 1 + h1)
    (u₂ := U θ₂ s 0) (v₂ := U θ₂ s 1) h21_cross h21
  have hz01 : |U₀ θ₁ s 0 - U₀ θ₂ s 0| + |U₀ θ₁ s 1 - U₀ θ₂ s 1| ≤ 4 * |θ₁ - θ₂| := by
    rw [hU₀_eq θ₁, hU₀_eq θ₂, unpertEjection_eq_phaseRot n ξ θ₁ s,
      unpertEjection_eq_phaseRot n ξ θ₂ s]
    have hpr := phaseRot_sub_angle_pos_le θ₁ θ₂ (unpertEjection n ξ 0 s)
    have h0' := abs_unpertEjection_zero_le_one n ξ 0 s
    have h1' := abs_unpertEjection_one_le_one n ξ 0 s
    exact hpr.trans (by nlinarith [abs_nonneg (θ₁ - θ₂)])
  have hsplit_d : phaseRot θ₁ (W_cor θ₁ s) - phaseRot θ₂ (W_cor θ₂ s) =
      (phaseRot θ₁ (W_cor θ₁ s) - phaseRot θ₂ (W_cor θ₁ s)) +
        phaseRot θ₂ (W_cor θ₁ s - W_cor θ₂ s) := by
    rw [phaseRot_sub_vec]; abel
  have hd_le : |h0 - phaseRot θ₂ (W_cor θ₂ s) 0| + |h1 - phaseRot θ₂ (W_cor θ₂ s) 1| ≤
      (2 * pertCorotAngleLip + 8 * pertM1) * α * |ξ| ^ 6 / (n : ℝ) * |θ₁ - θ₂| := by
    have h0_eq : h0 - phaseRot θ₂ (W_cor θ₂ s) 0 =
        (phaseRot θ₁ (W_cor θ₁ s) - phaseRot θ₂ (W_cor θ₁ s)) 0 +
          phaseRot θ₂ (W_cor θ₁ s - W_cor θ₂ s) 0 := by
      simpa only [h0, Pi.sub_apply, Pi.add_apply] using congr_fun hsplit_d 0
    have h1_eq : h1 - phaseRot θ₂ (W_cor θ₂ s) 1 =
        (phaseRot θ₁ (W_cor θ₁ s) - phaseRot θ₂ (W_cor θ₁ s)) 1 +
          phaseRot θ₂ (W_cor θ₁ s - W_cor θ₂ s) 1 := by
      simpa only [h1, Pi.sub_apply, Pi.add_apply] using congr_fun hsplit_d 1
    have hpart1 : |(phaseRot θ₁ (W_cor θ₁ s) - phaseRot θ₂ (W_cor θ₁ s)) 0| +
        |(phaseRot θ₁ (W_cor θ₁ s) - phaseRot θ₂ (W_cor θ₁ s)) 1| ≤
        8 * pertM1 * α * |ξ| ^ 6 / (n : ℝ) * |θ₁ - θ₂| := by
      have hpr := phaseRot_sub_angle_pos_le θ₁ θ₂ (W_cor θ₁ s)
      have hpos1 := (abs_pos_sum_le_weightedStateNorm hn (W_cor θ₁ s)).trans
        (div_le_div_of_nonneg_right hW1 hn_pos.le)
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpos1 (by norm_num : (0 : ℝ) ≤ 2))
        (abs_nonneg (θ₁ - θ₂))
      exact hpr.trans (hm.trans_eq (by ring))
    have hpart2 : |phaseRot θ₂ (W_cor θ₁ s - W_cor θ₂ s) 0| +
        |phaseRot θ₂ (W_cor θ₁ s - W_cor θ₂ s) 1| ≤
        2 * pertCorotAngleLip * α * |ξ| ^ 6 / (n : ℝ) * |θ₁ - θ₂| := by
      have hpr2 := weightedStateNorm_phaseRot_le n θ₂ (W_cor θ₁ s - W_cor θ₂ s)
      have hpos2 := (abs_pos_sum_le_weightedStateNorm hn
        (phaseRot θ₂ (W_cor θ₁ s - W_cor θ₂ s))).trans
        (div_le_div_of_nonneg_right
          (hpr2.trans (mul_le_mul_of_nonneg_left hW_lip (by norm_num))) hn_pos.le)
      exact hpos2.trans_eq (by ring)
    have htri0 := abs_add_le ((phaseRot θ₁ (W_cor θ₁ s) - phaseRot θ₂ (W_cor θ₁ s)) 0)
      (phaseRot θ₂ (W_cor θ₁ s - W_cor θ₂ s) 0)
    have htri1 := abs_add_le ((phaseRot θ₁ (W_cor θ₁ s) - phaseRot θ₂ (W_cor θ₁ s)) 1)
      (phaseRot θ₂ (W_cor θ₁ s - W_cor θ₂ s) 1)
    rw [← h0_eq] at htri0; rw [← h1_eq] at htri1
    calc |h0 - phaseRot θ₂ (W_cor θ₂ s) 0| + |h1 - phaseRot θ₂ (W_cor θ₂ s) 1|
        ≤ (|(phaseRot θ₁ (W_cor θ₁ s) - phaseRot θ₂ (W_cor θ₁ s)) 0| +
            |(phaseRot θ₁ (W_cor θ₁ s) - phaseRot θ₂ (W_cor θ₁ s)) 1|) +
          (|phaseRot θ₂ (W_cor θ₁ s - W_cor θ₂ s) 0| +
            |phaseRot θ₂ (W_cor θ₁ s - W_cor θ₂ s) 1|) := by linarith [htri0, htri1]
      _ ≤ 8 * pertM1 * α * |ξ| ^ 6 / (n : ℝ) * |θ₁ - θ₂| +
          2 * pertCorotAngleLip * α * |ξ| ^ 6 / (n : ℝ) * |θ₁ - θ₂| :=
          add_le_add hpart1 hpart2
      _ = (2 * pertCorotAngleLip + 8 * pertM1) * α * |ξ| ^ 6 / (n : ℝ) * |θ₁ - θ₂| := by ring
  have hd_eq : |(U₀ θ₂ s 0 + h0) - U θ₂ s 0| + |(U₀ θ₂ s 1 + h1) - U θ₂ s 1| =
      |h0 - phaseRot θ₂ (W_cor θ₂ s) 0| + |h1 - phaseRot θ₂ (W_cor θ₂ s) 1| := by
    rw [hU_eq θ₂, Pi.add_apply, Pi.add_apply]; congr 1 <;> congr 1 <;> ring
  rw [hd_eq] at hb2
  have hb1' : |(W (U₀ θ₁ s 0 + h0) (U₀ θ₁ s 1 + h1) - W (U₀ θ₁ s 0) (U₀ θ₁ s 1)) -
      (W (U₀ θ₂ s 0 + h0) (U₀ θ₂ s 1 + h1) - W (U₀ θ₂ s 0) (U₀ θ₂ s 1))| ≤
      768000000000000000 * α * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂| := by
    have h6nn : 0 ≤ 80000000 * |ξ| ^ 6 := by positivity
    have hhn : 0 ≤ |h0| + |h1| := by positivity
    have hleft : 80000000 * |ξ| ^ 6 * (|U₀ θ₁ s 0 - U₀ θ₂ s 0| + |U₀ θ₁ s 1 - U₀ θ₂ s 1|) ≤
        80000000 * |ξ| ^ 6 * (4 * |θ₁ - θ₂|) := mul_le_mul_of_nonneg_left hz01 h6nn
    have hp := mul_le_mul hleft hH1 hhn (mul_nonneg h6nn (by positivity))
    exact hb1.trans (hp.trans_eq (by rw [pertM1_def]; ring))
  have hb2' : |W (U₀ θ₂ s 0 + h0) (U₀ θ₂ s 1 + h1) - W (U θ₂ s 0) (U θ₂ s 1)| ≤
      45000000000000000 * α * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂| := by
    have hm := mul_le_mul_of_nonneg_left hd_le (by positivity : 0 ≤ 1250000 * |ξ| ^ 6)
    have hnum : 1250000 * (2 * pertCorotAngleLip + 8 * pertM1) ≤ 45000000000000000 := by
      rw [pertCorotAngleLip_def, pertM1_def]; norm_num
    have hnonneg : 0 ≤ α * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂| := by positivity
    calc |W (U₀ θ₂ s 0 + h0) (U₀ θ₂ s 1 + h1) - W (U θ₂ s 0) (U θ₂ s 1)|
        ≤ 1250000 * |ξ| ^ 6 *
            ((2 * pertCorotAngleLip + 8 * pertM1) * α * |ξ| ^ 6 / (n : ℝ) * |θ₁ - θ₂|) :=
          hb2.trans hm
      _ = (1250000 * (2 * pertCorotAngleLip + 8 * pertM1)) *
            (α * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂|) := by ring
      _ ≤ 45000000000000000 * (α * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂|) :=
          mul_le_mul_of_nonneg_right hnum hnonneg
      _ = 45000000000000000 * α * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂| := by ring
  have htri := abs_add_le
    ((W (U₀ θ₁ s 0 + h0) (U₀ θ₁ s 1 + h1) - W (U₀ θ₁ s 0) (U₀ θ₁ s 1)) -
      (W (U₀ θ₂ s 0 + h0) (U₀ θ₂ s 1 + h1) - W (U₀ θ₂ s 0) (U₀ θ₂ s 1)))
    (W (U₀ θ₂ s 0 + h0) (U₀ θ₂ s 1 + h1) - W (U θ₂ s 0) (U θ₂ s 1))
  have heq : (W (U₀ θ₁ s 0 + h0) (U₀ θ₁ s 1 + h1) - W (U₀ θ₁ s 0) (U₀ θ₁ s 1)) -
      (W (U₀ θ₂ s 0 + h0) (U₀ θ₂ s 1 + h1) - W (U₀ θ₂ s 0) (U₀ θ₂ s 1)) +
      (W (U₀ θ₂ s 0 + h0) (U₀ θ₂ s 1 + h1) - W (U θ₂ s 0) (U θ₂ s 1)) =
      (W (U θ₁ s 0) (U θ₁ s 1) - W (U₀ θ₁ s 0) (U₀ θ₁ s 1)) -
        (W (U θ₂ s 0) (U θ₂ s 1) - W (U₀ θ₂ s 0) (U₀ θ₂ s 1)) := by
    simp only [hU_eq θ₁, Pi.add_apply, h0, h1]; ring
  rw [heq] at htri
  calc |(W (U θ₁ s 0) (U θ₁ s 1) - W (U₀ θ₁ s 0) (U₀ θ₁ s 1)) -
          (W (U θ₂ s 0) (U θ₂ s 1) - W (U₀ θ₂ s 0) (U₀ θ₂ s 1))|
      ≤ 768000000000000000 * α * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂| +
          45000000000000000 * α * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂| :=
        htri.trans (add_le_add hb1' hb2')
    _ = 813000000000000000 * (α * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂|) := by ring
    _ ≤ 1000000000000000000 * (α * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂|) := by
        gcongr; norm_num
    _ = 1000000000000000000 * α * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂| := by ring

private lemma abs_pow_six_eq_sp (ξ : ℝ) : ξ ^ 6 = |ξ| ^ 6 := by
  rw [show ξ ^ 6 = (ξ ^ 2) ^ 3 by ring, show |ξ| ^ 6 = (|ξ| ^ 2) ^ 3 by ring, sq_abs]

private lemma continuousOn_phaseRot_neg_comp (θ : ℝ) {U : ℝ → (Fin 4 → ℝ)}
    (hU : ContinuousOn U (Icc 0 (2 * Real.pi))) :
    ContinuousOn (fun s ↦ phaseRot (-θ) (U s)) (Icc 0 (2 * Real.pi)) := by
  have hc := continuousOn_pi.mp hU; rw [continuousOn_pi]; intro i; fin_cases i
  · change ContinuousOn (fun s ↦ phaseRot (-θ) (U s) 0) _
    simp only [phaseRot_apply_zero]
    exact ((hc 0).mul continuousOn_const).sub ((hc 1).mul continuousOn_const)
  · change ContinuousOn (fun s ↦ phaseRot (-θ) (U s) 1) _
    simp only [phaseRot_apply_one]
    exact ((hc 0).mul continuousOn_const).add ((hc 1).mul continuousOn_const)
  · change ContinuousOn (fun s ↦ phaseRot (-θ) (U s) 2) _
    simp only [phaseRot_apply_two]
    exact ((hc 2).mul continuousOn_const).sub ((hc 3).mul continuousOn_const)
  · change ContinuousOn (fun s ↦ phaseRot (-θ) (U s) 3) _
    simp only [phaseRot_apply_three]
    exact ((hc 2).mul continuousOn_const).add ((hc 3).mul continuousOn_const)

private lemma continuousOn_corotPertFixedPointRTBP (μ : ℝ) (n : ℕ) (ξ θ : ℝ) :
    ContinuousOn (corotPertFixedPointRTBP μ n ξ θ) (Icc 0 (2 * Real.pi)) := by
  rw [funext (corotPertFixedPointRTBP_def μ n ξ θ)]
  exact continuousOn_phaseRot_neg_comp θ (continuousOn_pertFixedPointRTBP μ n ξ θ)

private lemma continuousOn_corotPertFixedPointHill (n : ℕ) (ξ θ : ℝ) :
    ContinuousOn (corotPertFixedPointHill n ξ θ) (Icc 0 (2 * Real.pi)) := by
  rw [funext (corotPertFixedPointHill_def n ξ θ)]
  exact continuousOn_phaseRot_neg_comp θ (continuousOn_pertFixedPointHill n ξ θ)

/-- Co-rotating `θ₀`-Lipschitz bound on the `[0, π]` perturbation torque difference (RTBP). -/
theorem abs_integral_rtbpTorqueW_fullEjection_sub_unpert_angle_le {μ : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₁ θ₂ : ℝ) :
    |(∫ s in (0 : ℝ)..Real.pi,
          (rtbpTorqueW μ n ξ (fullEjectionRTBP μ n ξ θ₁ s 0) (fullEjectionRTBP μ n ξ θ₁ s 1) -
            rtbpTorqueW μ n ξ (unpertEjection n ξ θ₁ s 0) (unpertEjection n ξ θ₁ s 1))) -
        (∫ s in (0 : ℝ)..Real.pi,
          (rtbpTorqueW μ n ξ (fullEjectionRTBP μ n ξ θ₂ s 0) (fullEjectionRTBP μ n ξ θ₂ s 1) -
            rtbpTorqueW μ n ξ (unpertEjection n ξ θ₂ s 0) (unpertEjection n ξ θ₂ s 1)))| ≤
      4000000000000000000 * μ * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂| := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hξ5 : |ξ| ≤ 1 / 5 := hξ.trans pertXiMax_le_inv_five
  have hpi_le : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hsub : Icc 0 Real.pi ⊆ Icc 0 (2 * Real.pi) := fun s hs ↦ ⟨hs.1, hs.2.trans hpi_le⟩
  have hint_full : ∀ θ, IntervalIntegrable (fun s ↦ rtbpTorqueW μ n ξ
      (fullEjectionRTBP μ n ξ θ s 0) (fullEjectionRTBP μ n ξ θ s 1))
      MeasureTheory.volume 0 Real.pi := fun θ ↦
    (continuousOn_rtbpTorqueW_comp hμ hn hξ5
      ((continuousOn_fullEjectionRTBP μ n ξ θ).mono hsub)
      fun s hs ↦ (fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ (hsub hs)).trans (by norm_num))
      |>.intervalIntegrable_of_Icc Real.pi_pos.le
  have hint_unp : ∀ θ, IntervalIntegrable (fun s ↦ rtbpTorqueW μ n ξ
      (unpertEjection n ξ θ s 0) (unpertEjection n ξ θ s 1))
      MeasureTheory.volume 0 Real.pi := fun θ ↦
    (continuousOn_rtbpTorqueW_comp hμ hn hξ5 (continuous_unpertEjection n ξ θ).continuousOn
      fun s _ ↦ (unpertEjection_norm_sq_le_one n ξ θ s).trans (by norm_num))
      |>.intervalIntegrable_of_Icc Real.pi_pos.le
  rw [← intervalIntegral.integral_sub ((hint_full θ₁).sub (hint_unp θ₁))
      ((hint_full θ₂).sub (hint_unp θ₂))]
  have hbd := abs_intervalIntegral_le_of_bound
    (M := 1000000000000000000 * μ * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂|)
    (by have := hμ.1.le; positivity)
    fun s hs ↦ by
      rw [uIcc_of_le Real.pi_pos.le] at hs
      have hs2 := hsub hs
      have hU_eq : ∀ θ, fullEjectionRTBP μ n ξ θ s =
          unpertEjection n ξ θ s + phaseRot θ (corotPertFixedPointRTBP μ n ξ θ s) := fun θ ↦ by
        rw [fullEjectionRTBP_def, corotPertFixedPointRTBP_def, phaseRot_cancel_neg]
      have hW_sup : weightedStateNorm n (pertFixedPointRTBP μ n ξ θ₁ s) ≤
          2 * pertM1 * μ * |ξ| ^ 6 := by
        have h := (weightedStateNorm_le_weightedSupNorm n
          (continuousOn_pertFixedPointRTBP μ n ξ θ₁) hs2).trans
          (weightedSupNorm_pertFixedPointRTBP_le hμ hn hξ θ₁)
        rwa [abs_pow_six_eq_sp] at h
      have hW_half : weightedStateNorm n (pertFixedPointRTBP μ n ξ θ₁ s) ≤ 1 / 2 := by
        have h6 : |ξ| ^ 6 ≤ pertXiMax ^ 6 := pow_le_pow_left₀ (abs_nonneg ξ) hξ 6
        have hM1 : 0 ≤ pertM1 := pertM1_pos.le
        have hμ0 : 0 ≤ μ := hμ.1.le
        have hμ1 : μ ≤ 1 := hμ.2.le
        calc weightedStateNorm n (pertFixedPointRTBP μ n ξ θ₁ s)
            ≤ 2 * pertM1 * μ * |ξ| ^ 6 := hW_sup
          _ ≤ 2 * pertM1 * 1 * pertXiMax ^ 6 := by gcongr
          _ = 2 * pertM1 * pertXiMax ^ 6 := by ring
          _ ≤ 1 / 2 := two_mul_pertM1_mul_pertXiMax_pow_six_le_half
      have hW1 : weightedStateNorm n (corotPertFixedPointRTBP μ n ξ θ₁ s) ≤
          4 * pertM1 * μ * |ξ| ^ 6 := by
        rw [corotPertFixedPointRTBP_def]
        exact (weightedStateNorm_phaseRot_le n (-θ₁) _).trans
          ((mul_le_mul_of_nonneg_left hW_sup (by norm_num)).trans_eq (by ring))
      have hH1 : |phaseRot θ₁ (corotPertFixedPointRTBP μ n ξ θ₁ s) 0| +
          |phaseRot θ₁ (corotPertFixedPointRTBP μ n ξ θ₁ s) 1| ≤
          2 * pertM1 * μ * |ξ| ^ 6 / (n : ℝ) := by
        rw [corotPertFixedPointRTBP_def, phaseRot_cancel_neg]
        exact (abs_pos_sum_le_weightedStateNorm hn _).trans
          (div_le_div_of_nonneg_right hW_sup hn_pos.le)
      have hW_lip := (weightedStateNorm_le_weightedSupNorm n
        ((continuousOn_corotPertFixedPointRTBP μ n ξ θ₁).sub
          (continuousOn_corotPertFixedPointRTBP μ n ξ θ₂)) hs2).trans
        (weightedSupNorm_pertFixedPointRTBP_corot_sub_angle_le hμ hn hξ θ₁ θ₂)
      have hcross : (unpertEjection n ξ θ₂ s 0 +
            phaseRot θ₁ (corotPertFixedPointRTBP μ n ξ θ₁ s) 0) ^ 2 +
          (unpertEjection n ξ θ₂ s 1 +
            phaseRot θ₁ (corotPertFixedPointRTBP μ n ξ θ₁ s) 1) ^ 2 ≤ 4 := by
        rw [corotPertFixedPointRTBP_def, phaseRot_cancel_neg]
        exact unpertEjection_add_norm_sq_le_four hn ξ θ₂ s hW_half le_rfl
      exact torqueW_second_diff_corot_pointwise hn hμ.1.le
        (fun hd₁ hd₂ ↦ abs_rtbpTorqueW_sub_rtbpTorqueW_le hμ hn hd₁ hd₂ hξ5)
        (fun h10 h11 h20 h21 ↦ abs_rtbpTorqueW_second_diff_le hμ hn hξ5 h10 h11 h20 h21)
        (fun _ ↦ rfl) hU_eq
        ((unpertEjection_norm_sq_le_one n ξ θ₁ s).trans (by norm_num))
        ((fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ₁ hs2).trans (by norm_num))
        ((unpertEjection_norm_sq_le_one n ξ θ₂ s).trans (by norm_num))
        ((fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ₂ hs2).trans (by norm_num))
        hcross hW1 hH1 hW_lip
  rw [sub_zero, abs_of_pos Real.pi_pos] at hbd
  calc |(∫ s in (0 : ℝ)..Real.pi, _)| ≤
        (1000000000000000000 * μ * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂|) * Real.pi := hbd
    _ ≤ (1000000000000000000 * μ * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂|) * 4 :=
        mul_le_mul_of_nonneg_left Real.pi_lt_four.le (by have := hμ.1.le; positivity)
    _ = 4000000000000000000 * μ * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂| := by ring

/-- Co-rotating `θ₀`-Lipschitz bound on the `[0, π]` perturbation torque difference (Hill). -/
theorem abs_integral_hillTorqueW_fullEjection_sub_unpert_angle_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₁ θ₂ : ℝ) :
    |(∫ s in (0 : ℝ)..Real.pi,
          (hillTorqueW ξ (fullEjectionHill n ξ θ₁ s 0) (fullEjectionHill n ξ θ₁ s 1) -
            hillTorqueW ξ (unpertEjection n ξ θ₁ s 0) (unpertEjection n ξ θ₁ s 1))) -
        (∫ s in (0 : ℝ)..Real.pi,
          (hillTorqueW ξ (fullEjectionHill n ξ θ₂ s 0) (fullEjectionHill n ξ θ₂ s 1) -
            hillTorqueW ξ (unpertEjection n ξ θ₂ s 0) (unpertEjection n ξ θ₂ s 1)))| ≤
      4000000000000000000 * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂| := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hpi_le : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hsub : Icc 0 Real.pi ⊆ Icc 0 (2 * Real.pi) := fun s hs ↦ ⟨hs.1, hs.2.trans hpi_le⟩
  have hint_full : ∀ θ, IntervalIntegrable (fun s ↦ hillTorqueW ξ
      (fullEjectionHill n ξ θ s 0) (fullEjectionHill n ξ θ s 1))
      MeasureTheory.volume 0 Real.pi := fun θ ↦
    (continuousOn_hillTorqueW_comp ξ ((continuousOn_fullEjectionHill n ξ θ).mono hsub)
      fun s hs ↦ (fullEjectionHill_norm_sq_le_two hn hξ θ (hsub hs)).trans (by norm_num))
      |>.intervalIntegrable_of_Icc Real.pi_pos.le
  have hint_unp : ∀ θ, IntervalIntegrable (fun s ↦ hillTorqueW ξ
      (unpertEjection n ξ θ s 0) (unpertEjection n ξ θ s 1))
      MeasureTheory.volume 0 Real.pi := fun θ ↦
    (continuousOn_hillTorqueW_comp ξ (continuous_unpertEjection n ξ θ).continuousOn
      fun s _ ↦ (unpertEjection_norm_sq_le_one n ξ θ s).trans (by norm_num))
      |>.intervalIntegrable_of_Icc Real.pi_pos.le
  rw [← intervalIntegral.integral_sub ((hint_full θ₁).sub (hint_unp θ₁))
      ((hint_full θ₂).sub (hint_unp θ₂))]
  have hbd := abs_intervalIntegral_le_of_bound
    (M := 1000000000000000000 * 1 * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂|) (by positivity)
    fun s hs ↦ by
      rw [uIcc_of_le Real.pi_pos.le] at hs
      have hs2 := hsub hs
      have hU_eq : ∀ θ, fullEjectionHill n ξ θ s =
          unpertEjection n ξ θ s + phaseRot θ (corotPertFixedPointHill n ξ θ s) := fun θ ↦ by
        rw [fullEjectionHill_def, corotPertFixedPointHill_def, phaseRot_cancel_neg]
      have hW_sup : weightedStateNorm n (pertFixedPointHill n ξ θ₁ s) ≤ 2 * pertM1 * |ξ| ^ 6 := by
        have h := (weightedStateNorm_le_weightedSupNorm n
          (continuousOn_pertFixedPointHill n ξ θ₁) hs2).trans
          (weightedSupNorm_pertFixedPointHill_le hn hξ θ₁)
        rwa [abs_pow_six_eq_sp] at h
      have hW_half : weightedStateNorm n (pertFixedPointHill n ξ θ₁ s) ≤ 1 / 2 := by
        have h6 : |ξ| ^ 6 ≤ pertXiMax ^ 6 := pow_le_pow_left₀ (abs_nonneg ξ) hξ 6
        have hM1 : 0 ≤ pertM1 := pertM1_pos.le
        calc weightedStateNorm n (pertFixedPointHill n ξ θ₁ s)
            ≤ 2 * pertM1 * |ξ| ^ 6 := hW_sup
          _ ≤ 2 * pertM1 * pertXiMax ^ 6 := by gcongr
          _ ≤ 1 / 2 := two_mul_pertM1_mul_pertXiMax_pow_six_le_half
      have hW1 : weightedStateNorm n (corotPertFixedPointHill n ξ θ₁ s) ≤
          4 * pertM1 * 1 * |ξ| ^ 6 := by
        rw [corotPertFixedPointHill_def]
        exact (weightedStateNorm_phaseRot_le n (-θ₁) _).trans
          ((mul_le_mul_of_nonneg_left hW_sup (by norm_num)).trans_eq (by ring))
      have hH1 : |phaseRot θ₁ (corotPertFixedPointHill n ξ θ₁ s) 0| +
          |phaseRot θ₁ (corotPertFixedPointHill n ξ θ₁ s) 1| ≤
          2 * pertM1 * 1 * |ξ| ^ 6 / (n : ℝ) := by
        rw [corotPertFixedPointHill_def, phaseRot_cancel_neg]
        exact ((abs_pos_sum_le_weightedStateNorm hn _).trans
          (div_le_div_of_nonneg_right hW_sup hn_pos.le)).trans_eq (by ring)
      have hW_lip : weightedStateNorm n
          (corotPertFixedPointHill n ξ θ₁ s - corotPertFixedPointHill n ξ θ₂ s) ≤
          pertCorotAngleLip * 1 * |ξ| ^ 6 * |θ₁ - θ₂| := by
        have h := (weightedStateNorm_le_weightedSupNorm n
          ((continuousOn_corotPertFixedPointHill n ξ θ₁).sub
            (continuousOn_corotPertFixedPointHill n ξ θ₂)) hs2).trans
          (weightedSupNorm_pertFixedPointHill_corot_sub_angle_le hn hξ θ₁ θ₂)
        exact h.trans_eq (by ring)
      have hcross : (unpertEjection n ξ θ₂ s 0 +
            phaseRot θ₁ (corotPertFixedPointHill n ξ θ₁ s) 0) ^ 2 +
          (unpertEjection n ξ θ₂ s 1 +
            phaseRot θ₁ (corotPertFixedPointHill n ξ θ₁ s) 1) ^ 2 ≤ 4 := by
        rw [corotPertFixedPointHill_def, phaseRot_cancel_neg]
        exact unpertEjection_add_norm_sq_le_four hn ξ θ₂ s hW_half le_rfl
      exact torqueW_second_diff_corot_pointwise hn zero_le_one
        (fun hd₁ hd₂ ↦ abs_hillTorqueW_sub_hillTorqueW_le hd₁ hd₂)
        (fun h10 h11 h20 h21 ↦ abs_hillTorqueW_second_diff_le h10 h11 h20 h21)
        (fun _ ↦ rfl) hU_eq
        ((unpertEjection_norm_sq_le_one n ξ θ₁ s).trans (by norm_num))
        ((fullEjectionHill_norm_sq_le_two hn hξ θ₁ hs2).trans (by norm_num))
        ((unpertEjection_norm_sq_le_one n ξ θ₂ s).trans (by norm_num))
        ((fullEjectionHill_norm_sq_le_two hn hξ θ₂ hs2).trans (by norm_num))
        hcross hW1 hH1 hW_lip
  rw [sub_zero, abs_of_pos Real.pi_pos] at hbd
  calc |(∫ s in (0 : ℝ)..Real.pi, _)| ≤
        (1000000000000000000 * 1 * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂|) * Real.pi := hbd
    _ ≤ (1000000000000000000 * 1 * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂|) * 4 :=
        mul_le_mul_of_nonneg_left Real.pi_lt_four.le (by positivity)
    _ = 4000000000000000000 * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂| := by ring

private lemma full_corot_pos_diff_le_eight {n : ℕ} (hn : 1 ≤ n) {α ξ θ₁ θ₂ s : ℝ}
    {W₁ W₂ : Fin 4 → ℝ} (_hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hξ : |ξ| ≤ pertXiMax)
    (hW1 : weightedStateNorm n W₁ ≤ 1)
    (hW_lip : weightedStateNorm n (W₁ - W₂) ≤ pertCorotAngleLip * α * |ξ| ^ 6 * |θ₁ - θ₂|) :
    |phaseRot θ₁ (unpertEjection n ξ 0 s + W₁) 0 -
        phaseRot θ₂ (unpertEjection n ξ 0 s + W₂) 0| +
      |phaseRot θ₁ (unpertEjection n ξ 0 s + W₁) 1 -
        phaseRot θ₂ (unpertEjection n ξ 0 s + W₂) 1| ≤
      8 * |θ₁ - θ₂| := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set z₀ := unpertEjection n ξ 0 s
  have hsplit : phaseRot θ₁ (z₀ + W₁) - phaseRot θ₂ (z₀ + W₂) =
      (phaseRot θ₁ (z₀ + W₁) - phaseRot θ₂ (z₀ + W₁)) + phaseRot θ₂ (W₁ - W₂) := by
    rw [show z₀ + W₂ = (z₀ + W₁) - (W₁ - W₂) by abel, phaseRot_sub_vec]; abel
  have hw1_pos : |W₁ 0| + |W₁ 1| ≤ 1 :=
    (abs_pos_sum_le_weightedStateNorm hn W₁).trans
      ((div_le_self (weightedStateNorm_nonneg n W₁) hn1).trans hW1)
  have hz_sum : |(z₀ + W₁) 0| + |(z₀ + W₁) 1| ≤ 3 := by
    simp only [Pi.add_apply]
    linarith [abs_add_le (z₀ 0) (W₁ 0), abs_add_le (z₀ 1) (W₁ 1),
      abs_unpertEjection_zero_le_one n ξ 0 s, abs_unpertEjection_one_le_one n ξ 0 s]
  have hp1 : |(phaseRot θ₁ (z₀ + W₁) - phaseRot θ₂ (z₀ + W₁)) 0| +
      |(phaseRot θ₁ (z₀ + W₁) - phaseRot θ₂ (z₀ + W₁)) 1| ≤ 6 * |θ₁ - θ₂| := by
    simpa only [Pi.sub_apply] using (phaseRot_sub_angle_pos_le θ₁ θ₂ (z₀ + W₁)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_sum (by norm_num))
        (abs_nonneg _)).trans_eq (by ring))
  simp only [Pi.sub_apply] at hp1
  have hp2 : |phaseRot θ₂ (W₁ - W₂) 0| + |phaseRot θ₂ (W₁ - W₂) 1| ≤
      2 * pertCorotAngleLip * α * |ξ| ^ 6 * |θ₁ - θ₂| := by
    have h := (abs_pos_sum_le_weightedStateNorm hn (phaseRot θ₂ (W₁ - W₂))).trans
      ((div_le_self (weightedStateNorm_nonneg _ _) hn1).trans
        ((weightedStateNorm_phaseRot_le n θ₂ _).trans
          (mul_le_mul_of_nonneg_left hW_lip (by norm_num))))
    exact h.trans_eq (by ring)
  have hsmall : 2 * pertCorotAngleLip * α * |ξ| ^ 6 ≤ 2 := by
    have h6 : |ξ| ^ 6 ≤ (1 / 200 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq pertXiMax_def) 6
    have h1 : 2 * pertCorotAngleLip * α ≤ 2 * pertCorotAngleLip := by
      rw [pertCorotAngleLip_def]; nlinarith
    have hm := mul_le_mul h1 h6 (by positivity) (by rw [pertCorotAngleLip_def]; norm_num)
    exact hm.trans (by norm_num [pertCorotAngleLip_def])
  have h0 := congr_fun hsplit 0; have h1 := congr_fun hsplit 1
  simp only [Pi.sub_apply, Pi.add_apply] at h0 h1 ⊢; rw [h0, h1]
  have htri0 := abs_add_le (phaseRot θ₁ (z₀ + W₁) 0 - phaseRot θ₂ (z₀ + W₁) 0)
    (phaseRot θ₂ (W₁ - W₂) 0)
  have htri1 := abs_add_le (phaseRot θ₁ (z₀ + W₁) 1 - phaseRot θ₂ (z₀ + W₁) 1)
    (phaseRot θ₂ (W₁ - W₂) 1)
  have h2small : 2 * pertCorotAngleLip * α * |ξ| ^ 6 * |θ₁ - θ₂| ≤ 2 * |θ₁ - θ₂| :=
    mul_le_mul_of_nonneg_right hsmall (abs_nonneg _)
  linarith

/-- Tail-difference `θ₀`-Lipschitz bound along `fullEjectionRTBP` (`a, T₁, T₂ ∈ [0, 2π]`). -/
theorem abs_integral_rtbpTorqueW_fullEjection_tail_angle_le {μ : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₁ θ₂ a T₁ T₂ : ℝ)
    (ha : a ∈ Icc 0 (2 * Real.pi)) (hT₁ : T₁ ∈ Icc 0 (2 * Real.pi))
    (hT₂ : T₂ ∈ Icc 0 (2 * Real.pi)) :
    |(∫ s in a..T₁,
          rtbpTorqueW μ n ξ (fullEjectionRTBP μ n ξ θ₁ s 0) (fullEjectionRTBP μ n ξ θ₁ s 1)) -
        (∫ s in a..T₂,
          rtbpTorqueW μ n ξ (fullEjectionRTBP μ n ξ θ₂ s 0) (fullEjectionRTBP μ n ξ θ₂ s 1))| ≤
      2500000 * |ξ| ^ 6 * |T₁ - T₂| + 10000000 * |ξ| ^ 6 * |T₂ - a| * |θ₁ - θ₂| := by
  have hξ5 : |ξ| ≤ 1 / 5 := hξ.trans pertXiMax_le_inv_five
  have hcont : ∀ θ, ContinuousOn (fun s ↦ rtbpTorqueW μ n ξ
      (fullEjectionRTBP μ n ξ θ s 0) (fullEjectionRTBP μ n ξ θ s 1)) (Icc 0 (2 * Real.pi)) :=
    fun θ ↦ continuousOn_rtbpTorqueW_comp hμ hn hξ5 (continuousOn_fullEjectionRTBP μ n ξ θ)
      fun s hs ↦ (fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ hs).trans (by norm_num)
  have hint_sub : ∀ {θ x y : ℝ}, x ∈ Icc 0 (2 * Real.pi) → y ∈ Icc 0 (2 * Real.pi) →
      IntervalIntegrable (fun s ↦ rtbpTorqueW μ n ξ
        (fullEjectionRTBP μ n ξ θ s 0) (fullEjectionRTBP μ n ξ θ s 1))
        MeasureTheory.volume x y := fun {θ x y} hx hy ↦
    ((hcont θ).mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have hsplit : (∫ s in a..T₁, rtbpTorqueW μ n ξ
        (fullEjectionRTBP μ n ξ θ₁ s 0) (fullEjectionRTBP μ n ξ θ₁ s 1)) -
      (∫ s in a..T₂, rtbpTorqueW μ n ξ
        (fullEjectionRTBP μ n ξ θ₂ s 0) (fullEjectionRTBP μ n ξ θ₂ s 1)) =
      ((∫ s in a..T₂, rtbpTorqueW μ n ξ
          (fullEjectionRTBP μ n ξ θ₁ s 0) (fullEjectionRTBP μ n ξ θ₁ s 1)) -
        (∫ s in a..T₂, rtbpTorqueW μ n ξ
          (fullEjectionRTBP μ n ξ θ₂ s 0) (fullEjectionRTBP μ n ξ θ₂ s 1))) +
      (∫ s in T₂..T₁, rtbpTorqueW μ n ξ
          (fullEjectionRTBP μ n ξ θ₁ s 0) (fullEjectionRTBP μ n ξ θ₁ s 1)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_sub ha hT₂) (hint_sub hT₂ hT₁)]
    ring
  have h1 : |(∫ s in a..T₂, rtbpTorqueW μ n ξ
        (fullEjectionRTBP μ n ξ θ₁ s 0) (fullEjectionRTBP μ n ξ θ₁ s 1)) -
      (∫ s in a..T₂, rtbpTorqueW μ n ξ
        (fullEjectionRTBP μ n ξ θ₂ s 0) (fullEjectionRTBP μ n ξ θ₂ s 1))| ≤
      10000000 * |ξ| ^ 6 * |T₂ - a| * |θ₁ - θ₂| := by
    rw [← intervalIntegral.integral_sub (hint_sub ha hT₂) (hint_sub ha hT₂)]
    refine (abs_intervalIntegral_le_of_bound (M := 10000000 * |ξ| ^ 6 * |θ₁ - θ₂|)
      (by positivity) fun s hs ↦ ?_).trans_eq (by ring)
    have hs2 : s ∈ Icc 0 (2 * Real.pi) := uIcc_subset_Icc ha hT₂ hs
    have hd1 := (fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ₁ hs2).trans (by norm_num : (2 : ℝ) ≤ 4)
    have hd2 := (fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ₂ hs2).trans (by norm_num : (2 : ℝ) ≤ 4)
    have hW1 : weightedStateNorm n (corotPertFixedPointRTBP μ n ξ θ₁ s) ≤ 1 := by
      rw [corotPertFixedPointRTBP_def]
      have h := (weightedStateNorm_le_weightedSupNorm n
        (continuousOn_pertFixedPointRTBP μ n ξ θ₁) hs2).trans
        (weightedSupNorm_pertFixedPointRTBP_le hμ hn hξ θ₁)
      rw [abs_pow_six_eq_sp] at h
      have h6 : |ξ| ^ 6 ≤ pertXiMax ^ 6 := pow_le_pow_left₀ (abs_nonneg ξ) hξ 6
      have hM1 : 0 ≤ pertM1 := pertM1_pos.le
      have hμ0 : 0 ≤ μ := hμ.1.le
      have hμ1 : μ ≤ 1 := hμ.2.le
      have h' : weightedStateNorm n (pertFixedPointRTBP μ n ξ θ₁ s) ≤ 1 / 2 := by
        calc weightedStateNorm n (pertFixedPointRTBP μ n ξ θ₁ s)
            ≤ 2 * pertM1 * μ * |ξ| ^ 6 := h
          _ ≤ 2 * pertM1 * 1 * pertXiMax ^ 6 := by gcongr
          _ = 2 * pertM1 * pertXiMax ^ 6 := by ring
          _ ≤ 1 / 2 := two_mul_pertM1_mul_pertXiMax_pow_six_le_half
      exact (weightedStateNorm_phaseRot_le n (-θ₁) _).trans (by linarith)
    have hW_lip := (weightedStateNorm_le_weightedSupNorm n
      ((continuousOn_corotPertFixedPointRTBP μ n ξ θ₁).sub
        (continuousOn_corotPertFixedPointRTBP μ n ξ θ₂)) hs2).trans
      (weightedSupNorm_pertFixedPointRTBP_corot_sub_angle_le hμ hn hξ θ₁ θ₂)
    have hdiff := full_corot_pos_diff_le_eight hn (s := s) hμ.1.le hμ.2.le hξ hW1 hW_lip
    have hdec : ∀ θ, fullEjectionRTBP μ n ξ θ s =
        phaseRot θ (unpertEjection n ξ 0 s + corotPertFixedPointRTBP μ n ξ θ s) := fun θ ↦ by
      rw [fullEjectionRTBP_def, unpertEjection_eq_phaseRot n ξ θ s, corotPertFixedPointRTBP_def,
        phaseRot_add_vec, phaseRot_cancel_neg]
    rw [← hdec θ₁, ← hdec θ₂] at hdiff
    exact (abs_rtbpTorqueW_sub_rtbpTorqueW_le hμ hn hd1 hd2 hξ5).trans
      ((mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 1250000 * |ξ| ^ 6)).trans_eq
        (by ring))
  have h2 := abs_integral_rtbpTorqueW_fullEjection_tail_le hμ hn hξ θ₁ T₂ T₁ hT₂ hT₁
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- Tail-difference `θ₀`-Lipschitz bound along `fullEjectionHill` (`a, T₁, T₂ ∈ [0, 2π]`). -/
theorem abs_integral_hillTorqueW_fullEjection_tail_angle_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₁ θ₂ a T₁ T₂ : ℝ)
    (ha : a ∈ Icc 0 (2 * Real.pi)) (hT₁ : T₁ ∈ Icc 0 (2 * Real.pi))
    (hT₂ : T₂ ∈ Icc 0 (2 * Real.pi)) :
    |(∫ s in a..T₁,
          hillTorqueW ξ (fullEjectionHill n ξ θ₁ s 0) (fullEjectionHill n ξ θ₁ s 1)) -
        (∫ s in a..T₂,
          hillTorqueW ξ (fullEjectionHill n ξ θ₂ s 0) (fullEjectionHill n ξ θ₂ s 1))| ≤
      2500000 * |ξ| ^ 6 * |T₁ - T₂| + 10000000 * |ξ| ^ 6 * |T₂ - a| * |θ₁ - θ₂| := by
  have hcont : ∀ θ, ContinuousOn (fun s ↦ hillTorqueW ξ
      (fullEjectionHill n ξ θ s 0) (fullEjectionHill n ξ θ s 1)) (Icc 0 (2 * Real.pi)) :=
    fun θ ↦ continuousOn_hillTorqueW_comp ξ (continuousOn_fullEjectionHill n ξ θ)
      fun s hs ↦ (fullEjectionHill_norm_sq_le_two hn hξ θ hs).trans (by norm_num)
  have hint_sub : ∀ {θ x y : ℝ}, x ∈ Icc 0 (2 * Real.pi) → y ∈ Icc 0 (2 * Real.pi) →
      IntervalIntegrable (fun s ↦ hillTorqueW ξ
        (fullEjectionHill n ξ θ s 0) (fullEjectionHill n ξ θ s 1))
        MeasureTheory.volume x y := fun {θ x y} hx hy ↦
    ((hcont θ).mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have hsplit : (∫ s in a..T₁, hillTorqueW ξ
        (fullEjectionHill n ξ θ₁ s 0) (fullEjectionHill n ξ θ₁ s 1)) -
      (∫ s in a..T₂, hillTorqueW ξ
        (fullEjectionHill n ξ θ₂ s 0) (fullEjectionHill n ξ θ₂ s 1)) =
      ((∫ s in a..T₂, hillTorqueW ξ
          (fullEjectionHill n ξ θ₁ s 0) (fullEjectionHill n ξ θ₁ s 1)) -
        (∫ s in a..T₂, hillTorqueW ξ
          (fullEjectionHill n ξ θ₂ s 0) (fullEjectionHill n ξ θ₂ s 1))) +
      (∫ s in T₂..T₁, hillTorqueW ξ
          (fullEjectionHill n ξ θ₁ s 0) (fullEjectionHill n ξ θ₁ s 1)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_sub ha hT₂) (hint_sub hT₂ hT₁)]
    ring
  have h1 : |(∫ s in a..T₂, hillTorqueW ξ
        (fullEjectionHill n ξ θ₁ s 0) (fullEjectionHill n ξ θ₁ s 1)) -
      (∫ s in a..T₂, hillTorqueW ξ
        (fullEjectionHill n ξ θ₂ s 0) (fullEjectionHill n ξ θ₂ s 1))| ≤
      10000000 * |ξ| ^ 6 * |T₂ - a| * |θ₁ - θ₂| := by
    rw [← intervalIntegral.integral_sub (hint_sub ha hT₂) (hint_sub ha hT₂)]
    refine (abs_intervalIntegral_le_of_bound (M := 10000000 * |ξ| ^ 6 * |θ₁ - θ₂|)
      (by positivity) fun s hs ↦ ?_).trans_eq (by ring)
    have hs2 : s ∈ Icc 0 (2 * Real.pi) := uIcc_subset_Icc ha hT₂ hs
    have hd1 := (fullEjectionHill_norm_sq_le_two hn hξ θ₁ hs2).trans (by norm_num : (2 : ℝ) ≤ 4)
    have hd2 := (fullEjectionHill_norm_sq_le_two hn hξ θ₂ hs2).trans (by norm_num : (2 : ℝ) ≤ 4)
    have hW1 : weightedStateNorm n (corotPertFixedPointHill n ξ θ₁ s) ≤ 1 := by
      rw [corotPertFixedPointHill_def]
      have h := (weightedStateNorm_le_weightedSupNorm n
        (continuousOn_pertFixedPointHill n ξ θ₁) hs2).trans
        (weightedSupNorm_pertFixedPointHill_le hn hξ θ₁)
      rw [abs_pow_six_eq_sp] at h
      have h6 : |ξ| ^ 6 ≤ pertXiMax ^ 6 := pow_le_pow_left₀ (abs_nonneg ξ) hξ 6
      have hM1 : 0 ≤ pertM1 := pertM1_pos.le
      have h' : weightedStateNorm n (pertFixedPointHill n ξ θ₁ s) ≤ 1 / 2 := by
        calc weightedStateNorm n (pertFixedPointHill n ξ θ₁ s)
            ≤ 2 * pertM1 * |ξ| ^ 6 := h
          _ ≤ 2 * pertM1 * pertXiMax ^ 6 := by gcongr
          _ ≤ 1 / 2 := two_mul_pertM1_mul_pertXiMax_pow_six_le_half
      exact (weightedStateNorm_phaseRot_le n (-θ₁) _).trans (by linarith)
    have hW_lip : weightedStateNorm n
        (corotPertFixedPointHill n ξ θ₁ s - corotPertFixedPointHill n ξ θ₂ s) ≤
        pertCorotAngleLip * 1 * |ξ| ^ 6 * |θ₁ - θ₂| := by
      have h := (weightedStateNorm_le_weightedSupNorm n
        ((continuousOn_corotPertFixedPointHill n ξ θ₁).sub
          (continuousOn_corotPertFixedPointHill n ξ θ₂)) hs2).trans
        (weightedSupNorm_pertFixedPointHill_corot_sub_angle_le hn hξ θ₁ θ₂)
      exact h.trans_eq (by ring)
    have hdiff := full_corot_pos_diff_le_eight hn (s := s) zero_le_one le_rfl hξ hW1 hW_lip
    have hdec : ∀ θ, fullEjectionHill n ξ θ s =
        phaseRot θ (unpertEjection n ξ 0 s + corotPertFixedPointHill n ξ θ s) := fun θ ↦ by
      rw [fullEjectionHill_def, unpertEjection_eq_phaseRot n ξ θ s, corotPertFixedPointHill_def,
        phaseRot_add_vec, phaseRot_cancel_neg]
    rw [← hdec θ₁, ← hdec θ₂] at hdiff
    exact (abs_hillTorqueW_sub_hillTorqueW_le hd1 hd2).trans
      ((mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 1250000 * |ξ| ^ 6)).trans_eq
        (by ring))
  have h2 := abs_integral_hillTorqueW_fullEjection_tail_le hn hξ θ₁ T₂ T₁ hT₂ hT₁
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

end

end Papers.arxiv_2203_02950
