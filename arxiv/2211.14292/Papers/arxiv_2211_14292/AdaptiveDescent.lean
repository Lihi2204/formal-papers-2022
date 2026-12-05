/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyun Li, Ping Li, "Analysis of Error
   Feedback in Federated Non-Convex Optimization with Biased Compression", arXiv:2211.14292
   (v1), https://arxiv.org/abs/2211.14292. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14292.Convergence

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Filtration Measurability and Per-Round Descent Bounds for Fed-EF-AMS

Filtration measurability, square-integrability, telescoping inverse-square-root denominator
integrability, and the per-round expected smoothness descent decomposition (Terms I–IV of
Appendix `\ref{app sec:AMS}`) for Fed-EF-AMS from Xiaoyun Li and Ping Li (*Analysis of Error
Feedback in Federated Non-Convex Optimization with Biased Compression*, `arXiv:2211.14292v1`).

## Main declarations

- **Filtration & $L^2$ regularity**: `fedEfAmsVirtual_sm_and_memLp`,
  `invSqrtDiff_integrable_and_sums`.
- **Per-round expected descent bound**: `fedEfAms_round_le`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2211.14292v1`):
- `\label{app sec:AMS}` (Terms I–IV per-round decomposition): `fedEfAmsVirtual_sm_and_memLp`,
  `invSqrtDiff_integrable_and_sums`, `fedEfAms_round_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Optimization ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2211_14292

/-! ### Filtration measurability and $L^2$ helpers for Fed-EF-AMS -/

section MeasurabilityAndLp

private lemma stronglyMeasurable_toLp_iff {d : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (φ : Ω → EuclideanSpace ℝ (Fin d)) :
    StronglyMeasurable[m₀] φ ↔ ∀ j : Fin d, Measurable[m₀] (fun ω ↦ φ ω j) := by
  rw [stronglyMeasurable_iff_measurable]
  constructor
  · intro hφ j
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hφ
  · intro hcoord
    have heq : φ = fun ω ↦ WithLp.toLp 2 (fun j ↦ φ ω j) := by
      ext ω j
      rfl
    rw [heq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr hcoord)

private lemma measurable_coord {d : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {φ : Ω → EuclideanSpace ℝ (Fin d)} (hφ : StronglyMeasurable[m₀] φ) (j : Fin d) :
    Measurable[m₀] (fun ω ↦ φ ω j) :=
  (stronglyMeasurable_toLp_iff φ).mp hφ j

private lemma norm_le_sum_abs_coords {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ j : Fin d, |v j| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ j : Fin d, |v j|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ j : Fin d, v j ^ 2
        = ∑ j : Fin d, |v j| ^ 2 := Finset.sum_congr rfl fun j _ ↦ (sq_abs (v j)).symm
      _ ≤ (∑ j : Fin d, |v j|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg (v j)
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma memLp_two_of_norm_sub_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {f g : Ω → E} {h : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable f P) (hg : MemLp g 2 P) (hh : MemLp h 2 P)
    (hle : ∀ ω, ‖f ω - g ω‖ ≤ h ω) :
    MemLp f 2 P := by
  refine MemLp.of_le (hg.norm.add hh.norm) hf_meas (ae_of_all P fun ω ↦ ?_)
  have htri : ‖f ω‖ ≤ ‖g ω‖ + ‖f ω - g ω‖ := by
    calc ‖f ω‖
        = ‖g ω + (f ω - g ω)‖ := by rw [add_sub_cancel]
      _ ≤ ‖g ω‖ + ‖f ω - g ω‖ := norm_add_le _ _
  exact (htri.trans (add_le_add le_rfl ((hle ω).trans (le_abs_self (h ω))))).trans
    (le_abs_self (‖g ω‖ + ‖h ω‖))

private lemma memLp_coordDiv_sqrt {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {z v : Ω → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hε : 0 < ε) (hv : ∀ ω j, 0 ≤ v ω j)
    (hsm : AEStronglyMeasurable
      (fun ω ↦ WithLp.toLp 2 fun j ↦ z ω j / Real.sqrt (v ω j + ε)) P)
    (hz : MemLp z 2 P) :
    MemLp (fun ω ↦ WithLp.toLp 2 fun j ↦ z ω j / Real.sqrt (v ω j + ε)) 2 P := by
  have hrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  refine memLp_two_of_norm_le_linear hsm hz.norm 0 (Real.sqrt ε)⁻¹ fun ω ↦ ?_
  rw [zero_add, Real.norm_of_nonneg (norm_nonneg _)]
  have hsq : ‖WithLp.toLp 2 (fun j ↦ z ω j / Real.sqrt (v ω j + ε))‖ ^ 2 ≤
      ((Real.sqrt ε)⁻¹ * ‖z ω‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hrt_le : Real.sqrt ε ≤ Real.sqrt (v ω j + ε) := Real.sqrt_le_sqrt (by linarith [hv ω j])
    dsimp only
    rw [div_eq_mul_inv, mul_comm, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_anti₀ hrt_pos hrt_le) 2)
      (sq_nonneg _)
  exact le_of_sq_le_sq hsq (by positivity)

private lemma memLp_invSqrtDiff_mul {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {v₀ v₁ z : Ω → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hε : 0 < ε) (hv₀ : ∀ ω j, 0 ≤ v₀ ω j) (hmono : ∀ ω j, v₀ ω j ≤ v₁ ω j)
    (hv₀_sm : StronglyMeasurable v₀) (hv₁_sm : StronglyMeasurable v₁)
    (hz_sm : StronglyMeasurable z) (hz_lp : MemLp z 2 P) :
    MemLp (fun ω ↦ (WithLp.toLp 2 fun j ↦
      ((Real.sqrt (v₀ ω j + ε))⁻¹ - (Real.sqrt (v₁ ω j + ε))⁻¹) * z ω j :
        EuclideanSpace ℝ (Fin d))) 2 P := by
  have hrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsm : StronglyMeasurable (fun ω ↦ (WithLp.toLp 2 fun j ↦
      ((Real.sqrt (v₀ ω j + ε))⁻¹ - (Real.sqrt (v₁ ω j + ε))⁻¹) * z ω j :
        EuclideanSpace ℝ (Fin d))) := by
    rw [stronglyMeasurable_toLp_iff]
    intro j
    exact ((Real.continuous_sqrt.measurable.comp ((measurable_coord hv₀_sm j).add_const ε)).inv.sub
      (Real.continuous_sqrt.measurable.comp
        ((measurable_coord hv₁_sm j).add_const ε)).inv).mul (measurable_coord hz_sm j)
  refine MemLp.of_le (hz_lp.const_smul (Real.sqrt ε)⁻¹)
    hsm.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrt_pos.le)]
  have hsq : ‖(WithLp.toLp 2 fun j ↦
      ((Real.sqrt (v₀ ω j + ε))⁻¹ - (Real.sqrt (v₁ ω j + ε))⁻¹) * z ω j :
        EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤
      ((Real.sqrt ε)⁻¹ * ‖z ω‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h0 := hv₀ ω j
    have hle := hmono ω j
    have hnn : 0 ≤ (Real.sqrt (v₀ ω j + ε))⁻¹ - (Real.sqrt (v₁ ω j + ε))⁻¹ :=
      sub_nonneg.mpr (inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith)))
    have hub : (Real.sqrt (v₀ ω j + ε))⁻¹ - (Real.sqrt (v₁ ω j + ε))⁻¹ ≤ (Real.sqrt ε)⁻¹ := by
      have h1 : (Real.sqrt (v₀ ω j + ε))⁻¹ ≤ (Real.sqrt ε)⁻¹ :=
        inv_anti₀ hrt_pos (Real.sqrt_le_sqrt (by linarith))
      have h2 : 0 ≤ (Real.sqrt (v₁ ω j + ε))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
      linarith
    dsimp only
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hub 2) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (by positivity)

private lemma fedEfAmsSeq_sm_and_memLp {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} {η η_l β₁ β₂ ε σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l σ σ_g)
    (hT : 1 ≤ T) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) :
    let st := fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε
    ∀ t ≤ T,
      StronglyMeasurable[ℱ (t * K)] (fun ω ↦ (st t ω).theta) ∧
      (∀ i : Fin n, StronglyMeasurable[ℱ (t * K)] (fun ω ↦ (st t ω).err i)) ∧
      StronglyMeasurable[ℱ (t * K)] (fun ω ↦ (st t ω).mom) ∧
      StronglyMeasurable[ℱ (t * K)] (fun ω ↦ (st t ω).sec) ∧
      StronglyMeasurable[ℱ (t * K)] (fun ω ↦ (st t ω).vHat) ∧
      MemLp (fun ω ↦ (st t ω).theta) 2 P ∧
      (∀ i : Fin n, MemLp (fun ω ↦ (st t ω).err i) 2 P) ∧
      MemLp (fun ω ↦ (st t ω).mom) 2 P := by
  intro st t ht
  induction t with
  | zero =>
    refine ⟨?_, fun _ ↦ ?_, ?_, ?_, ?_, ?_, fun _ ↦ ?_, ?_⟩
    · simpa [st, fedEfAmsSeq_zero] using (hvar.2.2.1 0 hT).1
    · exact stronglyMeasurable_const
    · exact stronglyMeasurable_const
    · exact stronglyMeasurable_const
    · exact stronglyMeasurable_const
    · simpa [st, fedEfAmsSeq_zero] using (hvar.2.2.1 0 hT).2
    · simp [st, fedEfAmsSeq_zero]
    · simp [st, fedEfAmsSeq_zero]
  | succ t ih =>
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    obtain ⟨hsm_th, hsm_err, hsm_mom, hsm_sec, hsm_vHat, hlp_th, hlp_err, hlp_mom⟩ :=
      ih ht_lt.le
    have hle_K : t * K ≤ (t + 1) * K := by rw [Nat.succ_mul]; exact Nat.le_add_right _ _
    have hΔ_sm : ∀ i : Fin n, StronglyMeasurable[ℱ ((t + 1) * K)]
        (localDelta (fun ω' ↦ (st t ω').theta) g t η_l K i) := fun i ↦ by
      change StronglyMeasurable[ℱ ((t + 1) * K)]
        (fun ω ↦ η_l • ∑ k ∈ Finset.range K, localGrad (fun ω' ↦ (st t ω').theta) g t η_l i k ω)
      refine (Finset.stronglyMeasurable_fun_sum (Finset.range K) fun k hk ↦ ?_).const_smul η_l
      have hle_k : t * K + k + 1 ≤ (t + 1) * K := by
        rw [Nat.succ_mul]
        have := Finset.mem_range.mp hk
        omega
      exact (hvar.2.2.2.1 t ht_lt i k (Finset.mem_range.mp hk)).1.mono (ℱ.mono hle_k)
    have hΔ_lp : ∀ i : Fin n, MemLp
        (localDelta (fun ω' ↦ (st t ω').theta) g t η_l K i) 2 P :=
      fun i ↦ memLp_localDelta hvar ht_lt i
    have hΔtilde_sm : ∀ i : Fin n, StronglyMeasurable[ℱ ((t + 1) * K)] (fun ω ↦
        C (localDelta (fun ω' ↦ (st t ω').theta) g t η_l K i ω + (st t ω).err i)) := fun i ↦
      (hC_meas.comp
        ((hΔ_sm i).add ((hsm_err i).mono (ℱ.mono hle_K))).measurable).stronglyMeasurable
    have hΔtilde_lp : ∀ i : Fin n, MemLp (fun ω ↦
        C (localDelta (fun ω' ↦ (st t ω').theta) g t η_l K i ω + (st t ω).err i)) 2 P :=
      fun i ↦ memLp_comp_deviate_of_memLp hC_meas hC ((hΔ_lp i).add (hlp_err i))
    have havg_sm : StronglyMeasurable[ℱ ((t + 1) * K)] (fun ω ↦
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          C (localDelta (fun ω' ↦ (st t ω').theta) g t η_l K i ω + (st t ω).err i)) :=
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hΔtilde_sm i).const_smul
        (n : ℝ)⁻¹
    have havg_lp : MemLp (fun ω ↦
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          C (localDelta (fun ω' ↦ (st t ω').theta) g t η_l K i ω + (st t ω).err i)) 2 P := by
      change MemLp ((n : ℝ)⁻¹ • fun ω ↦ ∑ i : Fin n,
        C (localDelta (fun ω' ↦ (st t ω').theta) g t η_l K i ω + (st t ω).err i)) 2 P
      exact (memLp_finsetSum_conv Finset.univ fun i _ ↦ hΔtilde_lp i).const_smul (n : ℝ)⁻¹
    have hmNext_sm : StronglyMeasurable[ℱ ((t + 1) * K)] (fun ω ↦ (st (t + 1) ω).mom) :=
      ((hsm_mom.mono (ℱ.mono hle_K)).const_smul β₁).add (havg_sm.const_smul (1 - β₁))
    have hmNext_lp : MemLp (fun ω ↦ (st (t + 1) ω).mom) 2 P :=
      (hlp_mom.const_smul β₁).add (havg_lp.const_smul (1 - β₁))
    have hvNext_sm : StronglyMeasurable[ℱ ((t + 1) * K)] (fun ω ↦ (st (t + 1) ω).sec) := by
      rw [stronglyMeasurable_toLp_iff]
      intro j
      exact ((measurable_coord (hsm_sec.mono (ℱ.mono hle_K)) j).const_mul β₂).add
        (((measurable_coord havg_sm j).pow_const 2).const_mul (1 - β₂))
    have hvHatNext_sm : StronglyMeasurable[ℱ ((t + 1) * K)] (fun ω ↦ (st (t + 1) ω).vHat) := by
      rw [stronglyMeasurable_toLp_iff]
      intro j
      exact (measurable_coord hvNext_sm j).max (measurable_coord (hsm_vHat.mono (ℱ.mono hle_K)) j)
    have hθNext_sm : StronglyMeasurable[ℱ ((t + 1) * K)] (fun ω ↦ (st (t + 1) ω).theta) := by
      rw [stronglyMeasurable_toLp_iff]
      intro j
      exact (measurable_coord (hsm_th.mono (ℱ.mono hle_K)) j).sub
        (((measurable_coord hmNext_sm j).div
          (Real.continuous_sqrt.measurable.comp
            ((measurable_coord hvHatNext_sm j).add_const ε))).const_mul η)
    have hθNext_lp : MemLp (fun ω ↦ (st (t + 1) ω).theta) 2 P := by
      have hdiff_eq : (fun ω ↦ (st (t + 1) ω).theta - (st t ω).theta) = fun ω ↦
          WithLp.toLp 2 fun j ↦
            (-η * (st (t + 1) ω).mom j) / Real.sqrt ((st (t + 1) ω).vHat j + ε) := by
        ext ω j
        simp [st, fedEfAmsSeq_succ]
        ring
      have hdiff_lp : MemLp (fun ω ↦ (st (t + 1) ω).theta - (st t ω).theta) 2 P := by
        have hm : AEStronglyMeasurable (fun ω ↦ (WithLp.toLp 2 fun j ↦
            (-η * (st (t + 1) ω).mom j) / Real.sqrt ((st (t + 1) ω).vHat j + ε) :
              EuclideanSpace ℝ (Fin d))) P := by
          rw [← hdiff_eq]
          exact ((hθNext_sm.sub (hsm_th.mono (ℱ.mono hle_K))).mono
            (ℱ.le _)).aestronglyMeasurable (μ := P)
        rw [hdiff_eq]
        exact memLp_coordDiv_sqrt hε
          (fun ω j ↦ (fedEfAms_sec_nonneg_and_vHat_mono θ₀ C g K η η_l β₁ β₂ ε hβ₂0 hβ₂1
            (t + 1) ω j).2.1)
          hm (hmNext_lp.const_smul (-η))
      have hadd : (fun ω ↦ (st (t + 1) ω).theta) =
          (fun ω ↦ (st (t + 1) ω).theta - (st t ω).theta) + fun ω ↦ (st t ω).theta := by
        ext ω; simp
      rw [hadd]
      exact hdiff_lp.add hlp_th
    have herrNext_sm : ∀ i : Fin n, StronglyMeasurable[ℱ ((t + 1) * K)]
        (fun ω ↦ (st (t + 1) ω).err i) := fun i ↦
      (((hsm_err i).mono (ℱ.mono hle_K)).add (hΔ_sm i)).sub (hΔtilde_sm i)
    have herrNext_lp : ∀ i : Fin n, MemLp (fun ω ↦ (st (t + 1) ω).err i) 2 P := fun i ↦
      ((hlp_err i).add (hΔ_lp i)).sub (hΔtilde_lp i)
    exact ⟨hθNext_sm, herrNext_sm, hmNext_sm, hvNext_sm, hvHatNext_sm,
      hθNext_lp, herrNext_lp, hmNext_lp⟩

private lemma uncompressedMom_sm {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ m}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} {η η_l β₁ β₂ ε σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l σ σ_g) :
    let θSeq := fun s ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω).theta
    ∀ t ≤ T, StronglyMeasurable[ℱ (t * K)] (uncompressedMom θSeq g K η_l β₁ t) := by
  intro θSeq t ht
  induction t with
  | zero => exact stronglyMeasurable_const
  | succ t ih =>
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    have hle_K : t * K ≤ (t + 1) * K := by rw [Nat.succ_mul]; exact Nat.le_add_right _ _
    have havg_sm : StronglyMeasurable[ℱ ((t + 1) * K)] (avgDelta (θSeq t) g t η_l K) := by
      change StronglyMeasurable[ℱ ((t + 1) * K)] (fun ω ↦
        (n : ℝ)⁻¹ • ∑ i : Fin n, η_l • ∑ k ∈ Finset.range K, localGrad (θSeq t) g t η_l i k ω)
      refine (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (Finset.stronglyMeasurable_fun_sum (Finset.range K) fun k hk ↦ ?_).const_smul
          η_l).const_smul (n : ℝ)⁻¹
      have hle_k : t * K + k + 1 ≤ (t + 1) * K := by
        rw [Nat.succ_mul]
        have := Finset.mem_range.mp hk
        omega
      exact (hvar.2.2.2.1 t ht_lt i k (Finset.mem_range.mp hk)).1.mono (ℱ.mono hle_k)
    exact (((ih ht_lt.le).mono (ℱ.mono hle_K)).const_smul β₁).add (havg_sm.const_smul (1 - β₁))

private lemma errorMom_sm {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} {η η_l β₁ β₂ ε σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l σ σ_g)
    (hT : 1 ≤ T) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) :
    let errSeq := fun s ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω).err
    ∀ t ≤ T, StronglyMeasurable[ℱ (t * K)] (errorMom errSeq β₁ t) := by
  intro errSeq t ht
  induction t with
  | zero => exact stronglyMeasurable_const
  | succ t ih =>
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    have hle_K : t * K ≤ (t + 1) * K := by rw [Nat.succ_mul]; exact Nat.le_add_right _ _
    have herr_sm := (fedEfAmsSeq_sm_and_memLp θ₀ hC_meas hC g hvar hT hβ₂0 hβ₂1 hε
      (t + 1) ht).2.1
    have havg_sm : StronglyMeasurable[ℱ ((t + 1) * K)]
        (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, errSeq (t + 1) ω i) :=
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ herr_sm i).const_smul (n : ℝ)⁻¹
    exact (((ih ht_lt.le).mono (ℱ.mono hle_K)).const_smul β₁).add (havg_sm.const_smul (1 - β₁))

/-- Filtration strong measurability and $L^2$ integrability of `fedEfAmsVirtual`. -/
theorem fedEfAmsVirtual_sm_and_memLp {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} {η η_l β₁ β₂ ε σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l σ σ_g)
    (hT : 1 ≤ T) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) :
    ∀ t ≤ T,
      StronglyMeasurable[ℱ (t * K)] (fedEfAmsVirtual θ₀ C g K η η_l β₁ β₂ ε t) ∧
      MemLp (fedEfAmsVirtual θ₀ C g K η η_l β₁ β₂ ε t) 2 P := by
  intro t ht
  let st := fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε
  let θSeq := fun s ω ↦ (st s ω).theta
  let errSeq := fun s ω ↦ (st s ω).err
  let m' := uncompressedMom θSeq g K η_l β₁
  let E := errorMom errSeq β₁
  obtain ⟨hsm_th, _, _, _, hsm_vHat, hlp_th, _, _⟩ :=
    fedEfAmsSeq_sm_and_memLp θ₀ hC_meas hC g hvar hT hβ₂0 hβ₂1 hε t ht
  have hm'_sm := uncompressedMom_sm θ₀ C g hvar t ht
  have hE_sm := errorMom_sm θ₀ hC_meas hC g hvar hT hβ₂0 hβ₂1 hε t ht
  have hm'_lp : MemLp (m' t) 2 P := memLp_uncompressedMom hvar ht
  have hE_lp : MemLp (E t) 2 P :=
    memLp_errorMom hC_meas hC hvar errSeq (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) ht
  have hx_sm : StronglyMeasurable[ℱ (t * K)] (fedEfAmsVirtual θ₀ C g K η η_l β₁ β₂ ε t) := by
    rw [stronglyMeasurable_toLp_iff]
    intro j
    simp_rw [fedEfAmsVirtual_apply]
    exact (measurable_coord hsm_th j).sub
      ((((measurable_coord hE_sm j).add
          ((measurable_coord hm'_sm j).const_mul (β₁ / (1 - β₁)))).div
        (Real.continuous_sqrt.measurable.comp
          ((measurable_coord hsm_vHat j).add_const ε))).const_mul η)
  have hx_lp : MemLp (fedEfAmsVirtual θ₀ C g K η η_l β₁ β₂ ε t) 2 P := by
    let z : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ E t ω + (β₁ / (1 - β₁)) • m' t ω
    have hz_lp : MemLp z 2 P := by
      change MemLp (E t + (β₁ / (1 - β₁)) • m' t) 2 P
      exact hE_lp.add (hm'_lp.const_smul (β₁ / (1 - β₁)))
    have hdiff_eq : (fun ω ↦ fedEfAmsVirtual θ₀ C g K η η_l β₁ β₂ ε t ω - (st t ω).theta) =
        fun ω ↦ WithLp.toLp 2 fun j ↦ (-η * z ω j) / Real.sqrt ((st t ω).vHat j + ε) := by
      ext ω j
      simp [fedEfAmsVirtual_apply, z, st]
      ring
    have hdiff_lp :
        MemLp (fun ω ↦ fedEfAmsVirtual θ₀ C g K η η_l β₁ β₂ ε t ω - (st t ω).theta) 2 P := by
      have hm : AEStronglyMeasurable (fun ω ↦ (WithLp.toLp 2 fun j ↦
          (-η * z ω j) / Real.sqrt ((st t ω).vHat j + ε) :
            EuclideanSpace ℝ (Fin d))) P := by
        rw [← hdiff_eq]
        exact ((hx_sm.sub hsm_th).mono (ℱ.le _)).aestronglyMeasurable (μ := P)
      rw [hdiff_eq]
      exact memLp_coordDiv_sqrt hε
        (fun ω j ↦ (fedEfAms_sec_nonneg_and_vHat_mono θ₀ C g K η η_l β₁ β₂ ε hβ₂0 hβ₂1 t ω j).2.1)
        hm (hz_lp.const_smul (-η))
    have hadd : fedEfAmsVirtual θ₀ C g K η η_l β₁ β₂ ε t =
        (fun ω ↦ fedEfAmsVirtual θ₀ C g K η η_l β₁ β₂ ε t ω - (st t ω).theta) +
          fun ω ↦ (st t ω).theta := by
      ext ω; simp
    rw [hadd]
    exact hdiff_lp.add hlp_th
  exact ⟨hx_sm, hx_lp⟩

private lemma ae_norm_clientAvgGrad_le {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g G : ℝ}
    (hK : 1 ≤ K) (hn : 1 ≤ n)
    (hsmooth : IsSmoothClients L f gradF)
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (hgrad : HasBoundedGradients g θ T K η_l G)
    {t : ℕ} (ht : t < T) :
    ∀ᵐ ω ∂P, ‖clientAvgGrad gradF (θ t ω)‖ ≤ G := by
  have hG : 0 ≤ G := hgrad.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hth_sm, hth_lp⟩ := hvar.2.2.1 t ht
  have hi_ae : ∀ i : Fin n, ∀ᵐ ω ∂P, ‖gradF i (θ t ω)‖ ≤ G := by
    intro i
    let Y : Ω → EuclideanSpace ℝ (Fin d) := localGrad (θ t) g t η_l i 0
    have hY_lp : MemLp Y 2 P := (hvar.2.2.2.1 t ht i 0 hK).2.1
    have hgf_sm : StronglyMeasurable[ℱ (t * K)] (fun ω ↦ gradF i (θ t ω)) :=
      (hsmooth.2 i).continuous_grad.comp_stronglyMeasurable hth_sm
    have hgf_lp : MemLp (fun ω ↦ gradF i (θ t ω)) 2 P :=
      memLp_gradF_of_memLp hsmooth (hth_sm.mono (ℱ.le _)).aestronglyMeasurable hth_lp i
    let u : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      if G < ‖gradF i (θ t ω)‖ then gradF i (θ t ω) else 0
    have hu_sm : StronglyMeasurable[ℱ (t * K)] u :=
      StronglyMeasurable.ite (measurableSet_lt measurable_const hgf_sm.norm.measurable)
        hgf_sm stronglyMeasurable_const
    have hu_lp : MemLp u 2 P := by
      refine MemLp.of_le hgf_lp (hu_sm.mono (ℱ.le _)).aestronglyMeasurable
        (ae_of_all P fun ω ↦ ?_)
      by_cases hgt : G < ‖gradF i (θ t ω)‖ <;> simp [u, hgt]
    have hce : P[fun ω ↦ Y ω - gradF i (θ t ω) | ℱ (t * K)] =ᵐ[P] 0 := by
      refine (condExp_sub (hY_lp.integrable one_le_two) (hgf_lp.integrable one_le_two)
        (ℱ (t * K))).trans ?_
      have hY_ce : P[Y | ℱ (t * K)] =ᵐ[P] fun ω ↦ gradF i (θ t ω) := by
        simpa [Y, localTheta_zero] using (hvar.2.2.2.1 t ht i 0 hK).2.2.1
      filter_upwards [hY_ce, ae_of_all P (congrFun (condExp_of_stronglyMeasurable (ℱ.le _)
        hgf_sm (hgf_lp.integrable one_le_two)))] with ω h1 h2
      simp [h1, h2]
    have horth := integral_inner_condExp_zero (ℱ.le (t * K)) hu_sm hu_lp
      (hY_lp.sub hgf_lp) hce
    dsimp only [Pi.sub_apply] at horth
    have hint1 : Integrable (fun ω ↦ ⟪u ω, Y ω⟫) P := integrable_inner_of_memLp hu_lp hY_lp
    have hint2 : Integrable (fun ω ↦ ⟪u ω, gradF i (θ t ω)⟫) P :=
      integrable_inner_of_memLp hu_lp hgf_lp
    have heq0 : ∫ ω, (⟪u ω, gradF i (θ t ω)⟫ - ⟪u ω, Y ω⟫) ∂P = 0 := by
      have hpt : (fun ω ↦ ⟪u ω, Y ω - gradF i (θ t ω)⟫) =
          fun ω ↦ -(⟪u ω, gradF i (θ t ω)⟫ - ⟪u ω, Y ω⟫) := by
        ext ω
        rw [inner_sub_right]
        ring
      rw [hpt, integral_neg, neg_eq_zero] at horth
      exact horth
    have hnn : ∀ ω, 0 ≤ ⟪u ω, gradF i (θ t ω)⟫ - ⟪u ω, Y ω⟫ := by
      intro ω
      dsimp only [u]
      split_ifs with hgt
      · rw [real_inner_self_eq_norm_sq]
        have hcs : ⟪gradF i (θ t ω), Y ω⟫ ≤ ‖gradF i (θ t ω)‖ * ‖Y ω‖ := real_inner_le_norm _ _
        have hmul : ‖gradF i (θ t ω)‖ * ‖Y ω‖ ≤ ‖gradF i (θ t ω)‖ * G :=
          mul_le_mul_of_nonneg_left (hgrad.2 t ht i 0 hK ω) (norm_nonneg _)
        nlinarith
      · simp
    have hae0 : (fun ω ↦ ⟪u ω, gradF i (θ t ω)⟫ - ⟪u ω, Y ω⟫) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all P hnn) (hint2.sub hint1)).mp heq0
    filter_upwards [hae0] with ω hω
    by_contra! hgt
    have hsub0 : ⟪gradF i (θ t ω), gradF i (θ t ω)⟫ - ⟪gradF i (θ t ω), Y ω⟫ = 0 := by
      simpa [u, hgt] using hω
    rw [real_inner_self_eq_norm_sq] at hsub0
    have hcs : ⟪gradF i (θ t ω), Y ω⟫ ≤ ‖gradF i (θ t ω)‖ * ‖Y ω‖ := real_inner_le_norm _ _
    have hmul : ‖gradF i (θ t ω)‖ * ‖Y ω‖ ≤ ‖gradF i (θ t ω)‖ * G :=
      mul_le_mul_of_nonneg_left (hgrad.2 t ht i 0 hK ω) (norm_nonneg _)
    nlinarith
  filter_upwards [ae_all_iff.mpr hi_ae] with ω hω
  rw [clientAvgGrad_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have hsum : ‖∑ i : Fin n, gradF i (θ t ω)‖ ≤ (n : ℝ) * G := by
    calc ‖∑ i : Fin n, gradF i (θ t ω)‖
        ≤ ∑ i : Fin n, ‖gradF i (θ t ω)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, G := Finset.sum_le_sum fun i _ ↦ hω i
      _ = (n : ℝ) * G := by simp
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, gradF i (θ t ω)‖
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * G) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    _ = G := by field_simp [hn_pos.ne']

end MeasurabilityAndLp

/-! ### Per-round decomposition for Fed-EF-AMS (Terms I–IV) -/

section PerRoundAmsBounds

/-- Integrability and summed $\ell_1$ / squared-$\ell_2$ expectation bounds for `invSqrtDiff`. -/
theorem invSqrtDiff_integrable_and_sums {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} {η η_l β₁ β₂ ε σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l σ σ_g)
    (hT : 1 ≤ T) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) :
    let D := fun ω s ↦ invSqrtDiff (fun r ↦ fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε r ω) ε s
    (∀ t < T, Integrable (fun ω ↦ ∑ j : Fin d, |D ω (t + 1) j|) P) ∧
    (∀ t < T, Integrable (fun ω ↦ ‖D ω (t + 1)‖ ^ 2) P) ∧
    (∑ t ∈ Finset.range T, ∫ ω, ∑ j : Fin d, |D ω (t + 1) j| ∂P ≤ (d : ℝ) / Real.sqrt ε) ∧
    (∑ t ∈ Finset.range T, ∫ ω, ‖D ω (t + 1)‖ ^ 2 ∂P ≤ (d : ℝ) / ε) := by
  intro D
  have hD_sm : ∀ t < T, StronglyMeasurable[ℱ ((t + 1) * K)] (fun ω ↦ D ω (t + 1)) := by
    intro t ht
    have h1 := (fedEfAmsSeq_sm_and_memLp θ₀ hC_meas hC g hvar hT hβ₂0 hβ₂1 hε t ht.le).2.2.2.2.1
    have h2 := (fedEfAmsSeq_sm_and_memLp θ₀ hC_meas hC g hvar hT hβ₂0 hβ₂1 hε (t + 1) ht).2.2.2.2.1
    have hle_K : t * K ≤ (t + 1) * K := by rw [Nat.succ_mul]; exact Nat.le_add_right _ _
    rw [stronglyMeasurable_toLp_iff]
    intro j
    have hvPrev : ∀ ω, (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε (t + 1) ω).vHatPrev j =
        (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).vHat j := fun _ ↦ rfl
    simp_rw [D, invSqrtDiff_succ_apply, hvPrev]
    exact (Real.continuous_sqrt.measurable.comp
      ((measurable_coord (h1.mono (ℱ.mono hle_K)) j).add_const ε)).inv.sub
      (Real.continuous_sqrt.measurable.comp ((measurable_coord h2 j).add_const ε)).inv
  have hl1_int : ∀ t < T, Integrable (fun ω ↦ ∑ j : Fin d, |D ω (t + 1) j|) P := by
    intro t ht
    have hmeas : AEStronglyMeasurable (fun ω ↦ ∑ j : Fin d, |D ω (t + 1) j|) P :=
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        continuous_abs.comp_stronglyMeasurable
          ((measurable_coord (hD_sm t ht) j).stronglyMeasurable)).mono
        (ℱ.le _) |>.aestronglyMeasurable
    refine Integrable.of_bound hmeas ((d : ℝ) / Real.sqrt ε) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    exact (Finset.single_le_sum (f := fun s ↦ ∑ j : Fin d, |D ω (s + 1) j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr ht)).trans
      (invSqrtDiff_l1_sum_le θ₀ C g K η η_l β₁ β₂ ε hβ₂0 hβ₂1 hε T ω)
  have hsq_int : ∀ t < T, Integrable (fun ω ↦ ‖D ω (t + 1)‖ ^ 2) P := by
    intro t ht
    have hmeas : AEStronglyMeasurable (fun ω ↦ ‖D ω (t + 1)‖ ^ 2) P :=
      ((hD_sm t ht).norm.pow 2).mono (ℱ.le _) |>.aestronglyMeasurable
    refine Integrable.of_bound hmeas ((d : ℝ) / ε) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun s ↦ ‖D ω (s + 1)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr ht)).trans
      (invSqrtDiff_norm_sq_sum_le θ₀ C g K η η_l β₁ β₂ ε hβ₂0 hβ₂1 hε T ω)
  have hl1_sum : ∑ t ∈ Finset.range T, ∫ ω, ∑ j : Fin d, |D ω (t + 1) j| ∂P ≤
      (d : ℝ) / Real.sqrt ε := by
    rw [← integral_finsetSum (Finset.range T) fun t ht ↦ hl1_int t (Finset.mem_range.mp ht)]
    have hint_s :=
      integrable_finsetSum (Finset.range T) fun t ht ↦ hl1_int t (Finset.mem_range.mp ht)
    exact (integral_mono hint_s (integrable_const _)
      (fun ω ↦ invSqrtDiff_l1_sum_le θ₀ C g K η η_l β₁ β₂ ε hβ₂0 hβ₂1 hε T ω)).trans_eq
      (by simp)
  have hsq_sum : ∑ t ∈ Finset.range T, ∫ ω, ‖D ω (t + 1)‖ ^ 2 ∂P ≤ (d : ℝ) / ε := by
    rw [← integral_finsetSum (Finset.range T) fun t ht ↦ hsq_int t (Finset.mem_range.mp ht)]
    have hint_s :=
      integrable_finsetSum (Finset.range T) fun t ht ↦ hsq_int t (Finset.mem_range.mp ht)
    exact (integral_mono hint_s (integrable_const _)
      (fun ω ↦ invSqrtDiff_norm_sq_sum_le θ₀ C g K η η_l β₁ β₂ ε hβ₂0 hβ₂1 hε T ω)).trans_eq
      (by simp)
  exact ⟨hl1_int, hsq_int, hl1_sum, hsq_sum⟩

/-- Per-round expected objective descent bound (Terms I–IV) for `fedEfAmsVirtual`. -/
theorem fedEfAms_round_le {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K) (hn : 1 ≤ n) {η η_l β₁ β₂ ε σ σ_g G : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l σ σ_g)
    (hgrad : HasBoundedGradients g
      (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l G)
    (hη_pos : 0 < η) (hη_l_pos : 0 < η_l)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε)
    (hqC : q_C ≤ q) (hq1 : q < 1)
    (hstep1 : 8 * (K : ℝ) * L * η_l ≤ 1)
    (hstep2 : 4 * (1 + q ^ 2) ^ (3 / 2 : ℝ) * (K : ℝ) * G * η_l ≤ (1 - q ^ 2) * Real.sqrt ε)
    {t : ℕ} (ht : t < T) :
    let st := fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε
    let θSeq := fun s ω ↦ (st s ω).theta
    let x := fedEfAmsVirtual θ₀ C g K η η_l β₁ β₂ ε
    let m' := uncompressedMom θSeq g K η_l β₁
    let E := errorMom (fun r ω' ↦ (st r ω').err) β₁
    let D := fun ω s ↦ invSqrtDiff (fun r ↦ st r ω) ε s
    let C₁ : ℝ := β₁ / (1 - β₁) + 2 * q / (1 - q ^ 2);
    ∫ ω, clientAvgObj f (x (t + 1) ω) ∂P - ∫ ω, clientAvgObj f (x t ω) ∂P ≤
      -(η * η_l * (K : ℝ) / (8 * Real.sqrt ε)) *
          ∫ ω, ‖clientAvgGrad gradF (θSeq t ω)‖ ^ 2 ∂P +
        (5 * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / (2 * Real.sqrt ε)) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (η ^ 2 * L * (3 * η_l ^ 2 * (K : ℝ) ^ 2 + 180 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) / ε) *
          ∫ ω, ‖clientAvgGrad gradF (θSeq t ω)‖ ^ 2 ∂P +
        (6 * η ^ 2 * η_l ^ 2 * (K : ℝ) * L / ((n : ℝ) * ε)) * σ ^ 2 +
        (30 * η ^ 2 * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 3 / ε) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (η ^ 2 * L / ε) *
          ((β₁ / (1 - β₁)) ^ 2 * ∫ ω, ‖m' t ω‖ ^ 2 ∂P + ∫ ω, ‖E t ω‖ ^ 2 ∂P) +
        (η * η_l * (C₁ + 1) * (K : ℝ) * G ^ 2 +
          η ^ 2 * η_l ^ 2 * (C₁ ^ 2 + C₁) * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
          ∫ ω, ∑ j : Fin d, |D ω (t + 1) j| ∂P +
        (η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2) * ∫ ω, ‖D ω (t + 1)‖ ^ 2 ∂P := by
  intro st θSeq x m' E D C₁
  have hL : 0 ≤ L := hsmooth.1
  have hG : 0 ≤ G := hgrad.1
  have hq0 : 0 ≤ q := hC.nonneg.trans hqC
  have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith)
  have h1β : 0 < 1 - β₁ := sub_pos.mpr hβ₁1
  have hrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  obtain ⟨hsm_th, _, _, _, hsm_vHat, hlp_th, _, _⟩ :=
    fedEfAmsSeq_sm_and_memLp θ₀ hC_meas hC g hvar hT hβ₂0 hβ₂1 hε t ht.le
  have hsm_vHat1 :=
    (fedEfAmsSeq_sm_and_memLp θ₀ hC_meas hC g hvar hT hβ₂0 hβ₂1 hε (t + 1) ht).2.2.2.2.1
  obtain ⟨hx_sm, hx_lp⟩ :=
    fedEfAmsVirtual_sm_and_memLp θ₀ hC_meas hC g hvar hT hβ₂0 hβ₂1 hε t ht.le
  have hx1_lp := (fedEfAmsVirtual_sm_and_memLp θ₀ hC_meas hC g hvar hT hβ₂0 hβ₂1 hε (t + 1) ht).2
  have hle_K : t * K ≤ (t + 1) * K := by rw [Nat.succ_mul]; exact Nat.le_add_right _ _
  have hΔ_lp : MemLp (avgDelta (θSeq t) g t η_l K) 2 P := memLp_avgDelta hvar ht
  have hΔ_sm : StronglyMeasurable[ℱ ((t + 1) * K)] (avgDelta (θSeq t) g t η_l K) := by
    change StronglyMeasurable[ℱ ((t + 1) * K)] (fun ω ↦
      (n : ℝ)⁻¹ • ∑ i : Fin n, η_l • ∑ k ∈ Finset.range K, localGrad (θSeq t) g t η_l i k ω)
    refine (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (Finset.stronglyMeasurable_fun_sum (Finset.range K) fun k hk ↦ ?_).const_smul
        η_l).const_smul (n : ℝ)⁻¹
    have hle_k : t * K + k + 1 ≤ (t + 1) * K := by
      rw [Nat.succ_mul]; have := Finset.mem_range.mp hk; omega
    exact (hvar.2.2.2.1 t ht i k (Finset.mem_range.mp hk)).1.mono (ℱ.mono hle_k)
  let u₁ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    WithLp.toLp 2 fun j ↦ avgDelta (θSeq t) g t η_l K ω j / Real.sqrt ((st (t + 1) ω).vHat j + ε)
  let u₁Prev : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    WithLp.toLp 2 fun j ↦ avgDelta (θSeq t) g t η_l K ω j / Real.sqrt ((st t ω).vHat j + ε)
  let dProd : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    WithLp.toLp 2 fun j ↦ D ω (t + 1) j * avgDelta (θSeq t) g t η_l K ω j
  let z : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (β₁ / (1 - β₁)) • m' t ω + E t ω
  let u₂ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    WithLp.toLp 2 fun j ↦ D ω (t + 1) j * z ω j
  have hu₁Prev_lp : MemLp u₁Prev 2 P := by
    have hsm : StronglyMeasurable[ℱ ((t + 1) * K)] u₁Prev := by
      rw [stronglyMeasurable_toLp_iff]; intro j
      exact (measurable_coord hΔ_sm j).div
        (Real.continuous_sqrt.measurable.comp
          ((measurable_coord (hsm_vHat.mono (ℱ.mono hle_K)) j).add_const ε))
    exact memLp_coordDiv_sqrt hε
      (fun ω j ↦ (fedEfAms_sec_nonneg_and_vHat_mono θ₀ C g K η η_l β₁ β₂ ε hβ₂0 hβ₂1 t ω j).2.1)
      (hsm.mono (ℱ.le _)).aestronglyMeasurable hΔ_lp
  have hdProd_lp : MemLp dProd 2 P := by
    have hpt : dProd = fun ω ↦ WithLp.toLp 2 fun j ↦
        ((Real.sqrt ((st t ω).vHat j + ε))⁻¹ -
          (Real.sqrt ((st (t + 1) ω).vHat j + ε))⁻¹) * avgDelta (θSeq t) g t η_l K ω j := by
      ext ω j; have hvPrev : (st (t + 1) ω).vHatPrev j = (st t ω).vHat j := rfl
      simp [dProd, D, invSqrtDiff_succ_apply, hvPrev]
    rw [hpt]
    exact memLp_invSqrtDiff_mul hε
      (fun ω j ↦ (fedEfAms_sec_nonneg_and_vHat_mono θ₀ C g K η η_l β₁ β₂ ε hβ₂0 hβ₂1 t ω j).2.1)
      (fun ω j ↦ (fedEfAms_sec_nonneg_and_vHat_mono θ₀ C g K η η_l β₁ β₂ ε hβ₂0 hβ₂1 t ω j).2.2)
      (hsm_vHat.mono (ℱ.le _)) (hsm_vHat1.mono (ℱ.le _)) (hΔ_sm.mono (ℱ.le _)) hΔ_lp
  have hu₁_split : ∀ ω, u₁ ω = u₁Prev ω - dProd ω := fun ω ↦ by
    ext j; have hvPrev : (st (t + 1) ω).vHatPrev j = (st t ω).vHat j := rfl
    simp only [u₁, u₁Prev, dProd, D, invSqrtDiff_succ_apply, hvPrev, PiLp.sub_apply]; ring
  have hu₁_lp : MemLp u₁ 2 P := by
    have hpt : u₁ = u₁Prev - dProd := funext hu₁_split
    rw [hpt]; exact hu₁Prev_lp.sub hdProd_lp
  have hm'_sm := uncompressedMom_sm θ₀ C g hvar t ht.le
  have hE_sm := errorMom_sm θ₀ hC_meas hC g hvar hT hβ₂0 hβ₂1 hε t ht.le
  have hm'_lp : MemLp (m' t) 2 P := memLp_uncompressedMom hvar ht.le
  have hE_lp : MemLp (E t) 2 P :=
    memLp_errorMom hC_meas hC hvar (fun r ω' ↦ (st r ω').err)
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) ht.le
  have hz_sm : StronglyMeasurable[ℱ (t * K)] z := (hm'_sm.const_smul (β₁ / (1 - β₁))).add hE_sm
  have hz_lp : MemLp z 2 P := (hm'_lp.const_smul (β₁ / (1 - β₁))).add hE_lp
  have hu₂_lp : MemLp u₂ 2 P := by
    have hpt : u₂ = fun ω ↦ WithLp.toLp 2 fun j ↦
        ((Real.sqrt ((st t ω).vHat j + ε))⁻¹ -
          (Real.sqrt ((st (t + 1) ω).vHat j + ε))⁻¹) * z ω j := by
      ext ω j; have hvPrev : (st (t + 1) ω).vHatPrev j = (st t ω).vHat j := rfl
      simp [u₂, D, invSqrtDiff_succ_apply, hvPrev]
    rw [hpt]
    exact memLp_invSqrtDiff_mul hε
      (fun ω j ↦ (fedEfAms_sec_nonneg_and_vHat_mono θ₀ C g K η η_l β₁ β₂ ε hβ₂0 hβ₂1 t ω j).2.1)
      (fun ω j ↦ (fedEfAms_sec_nonneg_and_vHat_mono θ₀ C g K η η_l β₁ β₂ ε hβ₂0 hβ₂1 t ω j).2.2)
      (hsm_vHat.mono (ℱ.le _)) (hsm_vHat1.mono (ℱ.le _)) (hz_sm.mono (ℱ.le _)) hz_lp
  obtain ⟨hl1_int, hsq_int, _, _⟩ :=
    invSqrtDiff_integrable_and_sums θ₀ hC_meas hC g hvar hT hβ₂0 hβ₂1 hε
  have hg_lp : MemLp (fun ω ↦ clientAvgGrad gradF (θSeq t ω)) 2 P :=
    memLp_clientAvgGrad_of_memLp hsmooth (hsm_th.mono (ℱ.le _)).aestronglyMeasurable hlp_th
  have hgx_lp : MemLp (fun ω ↦ clientAvgGrad gradF (x t ω)) 2 P :=
    memLp_clientAvgGrad_of_memLp hsmooth (hx_sm.mono (ℱ.le _)).aestronglyMeasurable hx_lp
  have hΔ_sq_int : Integrable (fun ω ↦ ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2) P :=
    integrable_norm_sq_of_memLp_conv hΔ_lp
  -- Term I: -η E[⟪∇f(θ_t), u₁⟫]
  have htermI : -η * ∫ ω, ⟪clientAvgGrad gradF (θSeq t ω), u₁ ω⟫ ∂P ≤
      -(η * η_l * (K : ℝ) / (8 * Real.sqrt ε)) *
          ∫ ω, ‖clientAvgGrad gradF (θSeq t ω)‖ ^ 2 ∂P +
        (5 * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / (2 * Real.sqrt ε)) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (η * η_l * (K : ℝ) * G ^ 2) * ∫ ω, ∑ j : Fin d, |D ω (t + 1) j| ∂P := by
    have hint_prev := integrable_inner_of_memLp hg_lp hu₁Prev_lp
    have hint_dProd := integrable_inner_of_memLp hg_lp hdProd_lp
    have hint_split : ∫ ω, ⟪clientAvgGrad gradF (θSeq t ω), u₁ ω⟫ ∂P =
        ∫ ω, ⟪clientAvgGrad gradF (θSeq t ω), u₁Prev ω⟫ ∂P -
          ∫ ω, ⟪clientAvgGrad gradF (θSeq t ω), dProd ω⟫ ∂P := by
      have hpt : (fun ω ↦ ⟪clientAvgGrad gradF (θSeq t ω), u₁ ω⟫) = fun ω ↦
          ⟪clientAvgGrad gradF (θSeq t ω), u₁Prev ω⟫ -
            ⟪clientAvgGrad gradF (θSeq t ω), dProd ω⟫ := by
        ext ω; rw [hu₁_split ω, inner_sub_right]
      rw [hpt, integral_sub hint_prev hint_dProd]
    have hdProd_le : ∫ ω, ⟪clientAvgGrad gradF (θSeq t ω), dProd ω⟫ ∂P ≤
        (η_l * (K : ℝ) * G ^ 2) * ∫ ω, ∑ j : Fin d, |D ω (t + 1) j| ∂P := by
      have hae : (fun ω ↦ ⟪clientAvgGrad gradF (θSeq t ω), dProd ω⟫) ≤ᵐ[P]
          fun ω ↦ (η_l * (K : ℝ) * G ^ 2) * ∑ j : Fin d, |D ω (t + 1) j| := by
        filter_upwards [ae_norm_clientAvgGrad_le hK hn hsmooth hvar hgrad ht] with ω hω
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hg_j : |clientAvgGrad gradF (θSeq t ω) j| ≤ G :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (clientAvgGrad gradF (θSeq t ω)) j).trans hω
        have hΔ_j : |avgDelta (θSeq t) g t η_l K ω j| ≤ η_l * (K : ℝ) * G :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (avgDelta (θSeq t) g t η_l K ω) j).trans
            (avgDelta_norm_le (θSeq t) g t K η_l G hη_l_pos.le hG (hgrad.2 t ht) ω)
        simp only [dProd, RCLike.inner_apply, conj_trivial]
        calc (D ω (t + 1) j * avgDelta (θSeq t) g t η_l K ω j) * clientAvgGrad gradF (θSeq t ω) j
            ≤ |(D ω (t + 1) j * avgDelta (θSeq t) g t η_l K ω j) *
                clientAvgGrad gradF (θSeq t ω) j| := le_abs_self _
          _ = |clientAvgGrad gradF (θSeq t ω) j| * |D ω (t + 1) j| *
                |avgDelta (θSeq t) g t η_l K ω j| := by rw [abs_mul, abs_mul]; ring
          _ ≤ G * |D ω (t + 1) j| * (η_l * (K : ℝ) * G) := by gcongr
          _ = η_l * (K : ℝ) * G ^ 2 * |D ω (t + 1) j| := by ring
      exact (integral_mono_ae hint_dProd ((hl1_int t ht).const_mul _) hae).trans_eq
        (integral_const_mul _ _)
    let w : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      WithLp.toLp 2 fun j ↦ (Real.sqrt (Real.sqrt ((st t ω).vHat j + ε)))⁻¹
    have hw_sm : StronglyMeasurable[ℱ (t * K)] w := by
      rw [stronglyMeasurable_toLp_iff]; intro j
      exact (Real.continuous_sqrt.measurable.comp
        (Real.continuous_sqrt.measurable.comp ((measurable_coord hsm_vHat j).add_const ε))).inv
    have hw_bd : ∀ ω (j : Fin d), 0 ≤ w ω j ∧ w ω j ≤ (Real.sqrt (Real.sqrt ε))⁻¹ := fun ω j ↦
      ⟨inv_nonneg.mpr (Real.sqrt_nonneg _), inv_anti₀ (Real.sqrt_pos.mpr hrt_pos)
        (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by
          linarith [(fedEfAms_sec_nonneg_and_vHat_mono θ₀ C g K η η_l β₁ β₂ ε hβ₂0 hβ₂1
            t ω j).2.1])))⟩
    have hweighted :=
      inner_weighted_grad_avgDelta_le hsmooth hvar hη_l_pos.le hstep1 ht w hw_sm hw_bd
    have hw_sq : ∀ ω (j : Fin d), (w ω j) ^ 2 = (Real.sqrt ((st t ω).vHat j + ε))⁻¹ := fun ω j ↦ by
      simp only [w, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hM_sq : ((Real.sqrt (Real.sqrt ε))⁻¹) ^ 2 = (Real.sqrt ε)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hrt_pos.le]
    simp_rw [hw_sq, hM_sq] at hweighted
    have hvHat_ub : ∀ ω (j : Fin d), (st t ω).vHat j + ε ≤ (64 / 49 : ℝ) * ε := by
      intro ω j
      have hv_le := fedEfAms_vHat_le θ₀ hC hqC hq1 g hgrad hη_l_pos.le hβ₂0 hβ₂1 ht.le ω j
      have hsq2 := pow_le_pow_left₀ (by positivity) hstep2 2
      have hrpow : ((1 + q ^ 2) ^ (3 / 2 : ℝ)) ^ 2 = (1 + q ^ 2) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hv_eps4 : 4 * η_l ^ 2 * (1 + q ^ 2) ^ 3 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q ^ 2) ^ 2 ≤
          ε / 4 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos h1q2) (by norm_num)]
        have hpow_eq : (4 * (1 + q ^ 2) ^ (3 / 2 : ℝ) * (K : ℝ) * G * η_l) ^ 2 =
            16 * η_l ^ 2 * (1 + q ^ 2) ^ 3 * (K : ℝ) ^ 2 * G ^ 2 := by
          calc (4 * (1 + q ^ 2) ^ (3 / 2 : ℝ) * (K : ℝ) * G * η_l) ^ 2
              = 16 * η_l ^ 2 * ((1 + q ^ 2) ^ (3 / 2 : ℝ)) ^ 2 * (K : ℝ) ^ 2 * G ^ 2 := by ring
            _ = 16 * η_l ^ 2 * (1 + q ^ 2) ^ 3 * (K : ℝ) ^ 2 * G ^ 2 := by rw [hrpow]
        have hrhs_eq : ((1 - q ^ 2) * Real.sqrt ε) ^ 2 = (1 - q ^ 2) ^ 2 * ε := by
          rw [mul_pow, Real.sq_sqrt hε.le]
        linarith
      linarith
    let termA : Ω → ℝ := fun ω ↦ (η_l * (K : ℝ)) *
      ∑ j : Fin d, (Real.sqrt ((st t ω).vHat j + ε))⁻¹ * (clientAvgGrad gradF (θSeq t ω) j) ^ 2
    let termB : Ω → ℝ := fun ω ↦
      ∑ j : Fin d, (Real.sqrt ((st t ω).vHat j + ε))⁻¹ * clientAvgGrad gradF (θSeq t ω) j *
        (-avgDelta (θSeq t) g t η_l K ω j + (η_l * (K : ℝ)) * clientAvgGrad gradF (θSeq t ω) j)
    have hint_g2 := integrable_norm_sq_of_memLp_conv hg_lp
    have hint_A : Integrable termA P := by
      have hsm : StronglyMeasurable[ℱ ((t + 1) * K)] termA := by
        have hg_sm : StronglyMeasurable[ℱ (t * K)] (fun ω ↦ clientAvgGrad gradF (θSeq t ω)) :=
          (hasLipschitzGrad_clientAvg hsmooth).continuous_grad.comp_stronglyMeasurable hsm_th
        refine (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_).const_smul
          (η_l * (K : ℝ))
        exact ((Real.continuous_sqrt.measurable.comp
          ((measurable_coord (hsm_vHat.mono (ℱ.mono hle_K)) j).add_const ε)).inv.mul
          ((measurable_coord (hg_sm.mono (ℱ.mono hle_K)) j).pow_const 2)).stronglyMeasurable
      refine Integrable.mono' (hint_g2.const_mul (η_l * (K : ℝ) * (Real.sqrt ε)⁻¹))
        (hsm.mono (ℱ.le _)).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (sq_nonneg _)))]
      have hsum_le : (∑ j : Fin d, (Real.sqrt ((st t ω).vHat j + ε))⁻¹ *
          (clientAvgGrad gradF (θSeq t ω) j) ^ 2) ≤
          (Real.sqrt ε)⁻¹ * ‖clientAvgGrad gradF (θSeq t ω)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (inv_anti₀ hrt_pos
          (Real.sqrt_le_sqrt (by linarith [(fedEfAms_sec_nonneg_and_vHat_mono θ₀ C g K η η_l
            β₁ β₂ ε hβ₂0 hβ₂1 t ω j).2.1]))) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
    have hint_B : Integrable termB P := by
      have hpt : termB = fun ω ↦ -⟪clientAvgGrad gradF (θSeq t ω), u₁Prev ω⟫ + termA ω := by
        ext ω
        simp only [termB, termA, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, u₁Prev,
          Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [hpt]; exact hint_prev.neg.add hint_A
    have hprev_neg : -∫ ω, ⟪clientAvgGrad gradF (θSeq t ω), u₁Prev ω⟫ ∂P =
        -∫ ω, termA ω ∂P + ∫ ω, termB ω ∂P := by
      have hpt : (fun ω ↦ -⟪clientAvgGrad gradF (θSeq t ω), u₁Prev ω⟫) =
          fun ω ↦ -termA ω + termB ω := by
        ext ω
        simp only [termA, termB, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, u₁Prev,
          Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [← integral_neg, hpt]
      exact (integral_add hint_A.neg hint_B).trans
        (congrArg (· + ∫ ω, termB ω ∂P) (integral_neg termA))
    have hA_lb : (7 * η_l * (K : ℝ) / (8 * Real.sqrt ε)) *
        ∫ ω, ‖clientAvgGrad gradF (θSeq t ω)‖ ^ 2 ∂P ≤ ∫ ω, termA ω ∂P := by
      refine (integral_mono (hint_g2.const_mul _) hint_A fun ω ↦ ?_).trans_eq'
        (integral_const_mul _ _)
      have hgrad_lb : (7 / (8 * Real.sqrt ε)) * ‖clientAvgGrad gradF (θSeq t ω)‖ ^ 2 ≤
          ∑ j : Fin d, (Real.sqrt ((st t ω).vHat j + ε))⁻¹ *
            (clientAvgGrad gradF (θSeq t ω) j) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hv_nn := (fedEfAms_sec_nonneg_and_vHat_mono θ₀ C g K η η_l β₁ β₂ ε hβ₂0 hβ₂1
          t ω j).2.1
        have hrt_ub : Real.sqrt ((st t ω).vHat j + ε) ≤ (8 / 7 : ℝ) * Real.sqrt ε := by
          calc Real.sqrt ((st t ω).vHat j + ε)
              ≤ Real.sqrt ((64 / 49 : ℝ) * ε) := Real.sqrt_le_sqrt (hvHat_ub ω j)
            _ = Real.sqrt ((8 / 7 : ℝ) ^ 2) * Real.sqrt ε := by
                rw [← Real.sqrt_mul (by norm_num)]; norm_num
            _ = (8 / 7 : ℝ) * Real.sqrt ε := by rw [Real.sqrt_sq (by norm_num)]
        have heq : (7 : ℝ) / (8 * Real.sqrt ε) = ((8 / 7 : ℝ) * Real.sqrt ε)⁻¹ := by
          field_simp [hrt_pos.ne']
        exact mul_le_mul_of_nonneg_right
          (heq ▸ inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) hrt_ub) (sq_nonneg _)
      exact le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_left hgrad_lb (by positivity : 0 ≤ η_l * (K : ℝ)))
    have hcomb_prev : -∫ ω, ⟪clientAvgGrad gradF (θSeq t ω), u₁Prev ω⟫ ∂P ≤
        -(η_l * (K : ℝ) / (8 * Real.sqrt ε)) *
          ∫ ω, ‖clientAvgGrad gradF (θSeq t ω)‖ ^ 2 ∂P +
        (5 * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / (2 * Real.sqrt ε)) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
      let G2 := ∫ ω, ‖clientAvgGrad gradF (θSeq t ω)‖ ^ 2 ∂P
      have hG2_nn : 0 ≤ G2 := integral_nonneg fun _ ↦ sq_nonneg _
      have hweighted' : ∫ ω, termB ω ∂P ≤ (Real.sqrt ε)⁻¹ *
          ((47 * η_l * (K : ℝ) / 64) * G2 +
            (5 * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / 2) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) :=
        hweighted
      have hcoef : -(7 * η_l * (K : ℝ) / (8 * Real.sqrt ε)) * G2 +
          (Real.sqrt ε)⁻¹ * ((47 * η_l * (K : ℝ) / 64) * G2) ≤
          -(η_l * (K : ℝ) / (8 * Real.sqrt ε)) * G2 := by
        have hdiff : -(η_l * (K : ℝ) / (8 * Real.sqrt ε)) * G2 -
            (-(7 * η_l * (K : ℝ) / (8 * Real.sqrt ε)) * G2 +
              (Real.sqrt ε)⁻¹ * ((47 * η_l * (K : ℝ) / 64) * G2)) =
            (η_l * (K : ℝ) / (64 * Real.sqrt ε)) * G2 := by
          field_simp [hrt_pos.ne']; ring
        have hpos : 0 ≤ (η_l * (K : ℝ) / (64 * Real.sqrt ε)) * G2 := by positivity
        linarith
      have hsig_eq : (Real.sqrt ε)⁻¹ *
          ((5 * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / 2) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) =
          (5 * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / (2 * Real.sqrt ε)) *
            (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
        field_simp [hrt_pos.ne']
      rw [hprev_neg]
      have hA_neg : -∫ ω, termA ω ∂P ≤ -(7 * η_l * (K : ℝ) / (8 * Real.sqrt ε)) * G2 := by
        simpa [neg_mul] using neg_le_neg hA_lb
      calc -∫ ω, termA ω ∂P + ∫ ω, termB ω ∂P
          ≤ -(7 * η_l * (K : ℝ) / (8 * Real.sqrt ε)) * G2 +
              (Real.sqrt ε)⁻¹ * ((47 * η_l * (K : ℝ) / 64) * G2 +
                (5 * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / 2) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) :=
            add_le_add hA_neg hweighted'
        _ = (-(7 * η_l * (K : ℝ) / (8 * Real.sqrt ε)) * G2 +
              (Real.sqrt ε)⁻¹ * ((47 * η_l * (K : ℝ) / 64) * G2)) +
              (Real.sqrt ε)⁻¹ * ((5 * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / 2) *
                (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) := by ring
        _ ≤ -(η_l * (K : ℝ) / (8 * Real.sqrt ε)) * G2 +
              (5 * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / (2 * Real.sqrt ε)) *
                (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
            rw [hsig_eq]; exact add_le_add hcoef le_rfl
    have hneg_u₁ : -∫ ω, ⟪clientAvgGrad gradF (θSeq t ω), u₁ ω⟫ ∂P =
        -∫ ω, ⟪clientAvgGrad gradF (θSeq t ω), u₁Prev ω⟫ ∂P +
          ∫ ω, ⟪clientAvgGrad gradF (θSeq t ω), dProd ω⟫ ∂P := by
      rw [hint_split]; ring
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hcomb_prev hdProd_le) hη_pos.le
    have hlhs_eq : -η * ∫ ω, ⟪clientAvgGrad gradF (θSeq t ω), u₁ ω⟫ ∂P =
        η * (-∫ ω, ⟪clientAvgGrad gradF (θSeq t ω), u₁ ω⟫ ∂P) := by ring
    rw [hlhs_eq, hneg_u₁]
    exact hmul.trans_eq (by ring)
  -- Pointwise bounds for Terms II, III, IV
  have hz_bd : ∀ ω, ‖z ω‖ ≤ C₁ * η_l * (K : ℝ) * G := by
    intro ω
    have hm_bd := uncompressedMom_norm_le hgrad hη_l_pos.le hβ₁0 hβ₁1.le ht.le ω
    have hE_sq := fedEfAms_errorMom_norm_sq_le θ₀ hC hqC hq1 g hgrad
      hη_l_pos.le hβ₁0 hβ₁1.le ht.le ω
    have hE_bd : ‖E t ω‖ ≤ 2 * η_l * q * (K : ℝ) * G / (1 - q ^ 2) :=
      le_of_sq_le_sq (hE_sq.trans_eq (by field_simp [h1q2.ne']; ring)) (by positivity)
    calc ‖z ω‖
        ≤ ‖(β₁ / (1 - β₁)) • m' t ω‖ + ‖E t ω‖ := norm_add_le _ _
      _ = (β₁ / (1 - β₁)) * ‖m' t ω‖ + ‖E t ω‖ := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hβ₁0 h1β.le)]
      _ ≤ (β₁ / (1 - β₁)) * (η_l * (K : ℝ) * G) + 2 * η_l * q * (K : ℝ) * G / (1 - q ^ 2) := by
          gcongr
      _ = C₁ * η_l * (K : ℝ) * G := by dsimp only [C₁]; ring
  have hdiff_xt_sq : ∀ ω, ‖x t ω - θSeq t ω‖ ^ 2 ≤ (η ^ 2 / ε) * ‖z ω‖ ^ 2 := by
    intro ω
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hv_nn := (fedEfAms_sec_nonneg_and_vHat_mono θ₀ C g K η η_l β₁ β₂ ε hβ₂0 hβ₂1 t ω j).2.1
    have hrt_le : Real.sqrt ε ≤ Real.sqrt ((st t ω).vHat j + ε) := Real.sqrt_le_sqrt (by linarith)
    have hsub_j : x t ω j - θSeq t ω j = -η * (z ω j / Real.sqrt ((st t ω).vHat j + ε)) := by
      dsimp only [x, θSeq, z, m', E, st]
      rw [fedEfAmsVirtual_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [PiLp.sub_apply, hsub_j]
    have hsq1 : (-η * (z ω j / Real.sqrt ((st t ω).vHat j + ε))) ^ 2 ≤
        (η / Real.sqrt ε) ^ 2 * z ω j ^ 2 := by
      rw [← sq_abs (-η * (z ω j / Real.sqrt ((st t ω).vHat j + ε))), ← sq_abs (z ω j), ← mul_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_mul, abs_neg, abs_div, abs_of_pos (lt_of_lt_of_le hrt_pos hrt_le), abs_of_pos hη_pos]
      have hdiv := div_le_div_of_nonneg_left (abs_nonneg (z ω j)) hrt_pos hrt_le
      calc η * (|z ω j| / Real.sqrt ((st t ω).vHat j + ε))
          ≤ η * (|z ω j| / Real.sqrt ε) := mul_le_mul_of_nonneg_left hdiv hη_pos.le
        _ = (η / Real.sqrt ε) * |z ω j| := by ring
    exact hsq1.trans_eq (by rw [div_pow, Real.sq_sqrt hε.le])
  have hdiff_xt_bd : ∀ ω, ‖x t ω - θSeq t ω‖ ≤ η * η_l * C₁ * (K : ℝ) * G / Real.sqrt ε := by
    intro ω
    have h1 : ‖x t ω - θSeq t ω‖ ^ 2 ≤ (η * η_l * C₁ * (K : ℝ) * G / Real.sqrt ε) ^ 2 :=
      ((hdiff_xt_sq ω).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hz_bd ω) 2) (by positivity))).trans_eq
        (by rw [div_pow, Real.sq_sqrt hε.le]; ring)
    exact le_of_sq_le_sq h1 (by positivity)
  have hu₂_l1 : ∀ ω, ‖u₂ ω‖ ≤ (C₁ * η_l * (K : ℝ) * G) * ∑ j : Fin d, |D ω (t + 1) j| := by
    intro ω
    refine (norm_le_sum_abs_coords (u₂ ω)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hzj : |z ω j| ≤ C₁ * η_l * (K : ℝ) * G :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (z ω) j).trans (hz_bd ω)
    simp only [u₂, abs_mul]
    calc |D ω (t + 1) j| * |z ω j|
        ≤ |D ω (t + 1) j| * (C₁ * η_l * (K : ℝ) * G) :=
            mul_le_mul_of_nonneg_left hzj (abs_nonneg _)
      _ = (C₁ * η_l * (K : ℝ) * G) * |D ω (t + 1) j| := by ring
  have hu₂_sq : ∀ ω, ‖u₂ ω‖ ^ 2 ≤
      (η_l ^ 2 * C₁ ^ 2 * (K : ℝ) ^ 2 * G ^ 2) * ‖D ω (t + 1)‖ ^ 2 := fun ω ↦
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_coordMul_le_norm_mul (D ω (t + 1)) (z ω)).trans
      (mul_le_mul_of_nonneg_left (hz_bd ω) (norm_nonneg _))) 2).trans_eq (by ring)
  have hu₁Prev_sq : ∀ ω, ‖u₁Prev ω‖ ^ 2 ≤ ε⁻¹ * ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2 := by
    intro ω
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hv_nn := (fedEfAms_sec_nonneg_and_vHat_mono θ₀ C g K η η_l β₁ β₂ ε hβ₂0 hβ₂1 t ω j).2.1
    simp only [u₁Prev]
    rw [div_pow, Real.sq_sqrt (by linarith), div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (by linarith)) (sq_nonneg _)
  have hu₁_sq : ∀ ω, ‖u₁ ω‖ ^ 2 ≤ ε⁻¹ * ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2 := by
    intro ω
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hv_nn :=
      (fedEfAms_sec_nonneg_and_vHat_mono θ₀ C g K η η_l β₁ β₂ ε hβ₂0 hβ₂1 (t + 1) ω j).2.1
    simp only [u₁]
    rw [div_pow, Real.sq_sqrt (by linarith), div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (by linarith)) (sq_nonneg _)
  -- Term II
  have htermII : η * ∫ ω, ⟪clientAvgGrad gradF (x t ω), u₂ ω⟫ ∂P ≤
      (η * η_l * C₁ * (K : ℝ) * G ^ 2 +
        η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
        ∫ ω, ∑ j : Fin d, |D ω (t + 1) j| ∂P := by
    have hint := integrable_inner_of_memLp hgx_lp hu₂_lp
    have hae : (fun ω ↦ ⟪clientAvgGrad gradF (x t ω), u₂ ω⟫) ≤ᵐ[P] fun ω ↦
        (η_l * C₁ * (K : ℝ) * G ^ 2 +
          η * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
          ∑ j : Fin d, |D ω (t + 1) j| := by
      filter_upwards [ae_norm_clientAvgGrad_le hK hn hsmooth hvar hgrad ht] with ω hω
      have htri : ‖clientAvgGrad gradF (x t ω)‖ ≤
          G + η * η_l * C₁ * L * (K : ℝ) * G / Real.sqrt ε := by
        calc ‖clientAvgGrad gradF (x t ω)‖
            ≤ ‖clientAvgGrad gradF (θSeq t ω)‖ +
                ‖clientAvgGrad gradF (x t ω) - clientAvgGrad gradF (θSeq t ω)‖ := by
                simpa using norm_add_le (clientAvgGrad gradF (θSeq t ω))
                  (clientAvgGrad gradF (x t ω) - clientAvgGrad gradF (θSeq t ω))
          _ ≤ G + L * ‖x t ω - θSeq t ω‖ :=
              add_le_add hω ((hasLipschitzGrad_clientAvg hsmooth).2.2 _ _)
          _ ≤ G + L * (η * η_l * C₁ * (K : ℝ) * G / Real.sqrt ε) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left (hdiff_xt_bd ω) hL)
          _ = G + η * η_l * C₁ * L * (K : ℝ) * G / Real.sqrt ε := by ring
      calc ⟪clientAvgGrad gradF (x t ω), u₂ ω⟫
          ≤ ‖clientAvgGrad gradF (x t ω)‖ * ‖u₂ ω‖ := real_inner_le_norm _ _
        _ ≤ (G + η * η_l * C₁ * L * (K : ℝ) * G / Real.sqrt ε) *
              ((C₁ * η_l * (K : ℝ) * G) * ∑ j : Fin d, |D ω (t + 1) j|) :=
            mul_le_mul htri (hu₂_l1 ω) (norm_nonneg _) (by positivity)
        _ = (η_l * C₁ * (K : ℝ) * G ^ 2 +
              η * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
              ∑ j : Fin d, |D ω (t + 1) j| := by ring
    exact (mul_le_mul_of_nonneg_left ((integral_mono_ae hint ((hl1_int t ht).const_mul _)
      hae).trans_eq (integral_const_mul _ _)) hη_pos.le).trans_eq (by ring)
  -- Term III
  have hx_diff_eq : ∀ ω, x (t + 1) ω - x t ω = (-η) • u₁ ω + η • u₂ ω := fun ω ↦ by
    ext j
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u₁, u₂, x, θSeq, st,
      z]
    rw [fedEfAmsVirtual_succ θ₀ C g K η η_l β₁ β₂ ε hβ₁1.ne t ω j]
    ring
  have htermIII : (L / 2) * ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ 2 ∂P ≤
      (η ^ 2 * L / ε) * ∫ ω, ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2 ∂P +
        (η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2) *
          ∫ ω, ‖D ω (t + 1)‖ ^ 2 ∂P := by
    have hint_lhs := integrable_norm_sq_of_memLp_conv (hx1_lp.sub hx_lp)
    have hint1 := hΔ_sq_int.const_mul (η ^ 2 * L / ε)
    have hint2 := (hsq_int t ht).const_mul (η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2)
    have hmono := integral_mono (hint_lhs.const_mul (L / 2)) (hint1.add hint2) fun ω ↦ by
      have h2sq : ‖x (t + 1) ω - x t ω‖ ^ 2 ≤ 2 * η ^ 2 * ‖u₁ ω‖ ^ 2 + 2 * η ^ 2 * ‖u₂ ω‖ ^ 2 := by
        rw [hx_diff_eq ω]
        have h := norm_add_sq_le_two_conv ((-η) • u₁ ω) (η • u₂ ω)
        rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg hη_pos.le, mul_pow, mul_pow]
          at h
        linarith
      change (L / 2) * ‖x (t + 1) ω - x t ω‖ ^ 2 ≤
        (η ^ 2 * L / ε) * ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2 +
          (η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2) * ‖D ω (t + 1)‖ ^ 2
      calc (L / 2) * ‖x (t + 1) ω - x t ω‖ ^ 2
          ≤ (L / 2) * (2 * η ^ 2 * ‖u₁ ω‖ ^ 2 + 2 * η ^ 2 * ‖u₂ ω‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h2sq (by positivity)
        _ = (η ^ 2 * L) * ‖u₁ ω‖ ^ 2 + (η ^ 2 * L) * ‖u₂ ω‖ ^ 2 := by ring
        _ ≤ (η ^ 2 * L) * (ε⁻¹ * ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2) +
              (η ^ 2 * L) * ((η_l ^ 2 * C₁ ^ 2 * (K : ℝ) ^ 2 * G ^ 2) * ‖D ω (t + 1)‖ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left (hu₁_sq ω) (by positivity))
              (mul_le_mul_of_nonneg_left (hu₂_sq ω) (by positivity))
        _ = (η ^ 2 * L / ε) * ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2 +
              (η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2) * ‖D ω (t + 1)‖ ^ 2 := by ring
    have hadd_eq : ∫ ω, ((η ^ 2 * L / ε) * ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2 +
        (η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2) * ‖D ω (t + 1)‖ ^ 2) ∂P =
        (η ^ 2 * L / ε) * ∫ ω, ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2 ∂P +
          (η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2) *
            ∫ ω, ‖D ω (t + 1)‖ ^ 2 ∂P := by
      rw [integral_add (f := fun ω ↦ (η ^ 2 * L / ε) * ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2)
          (g := fun ω ↦ (η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2) *
            ‖D ω (t + 1)‖ ^ 2) hint1 hint2,
        integral_const_mul, integral_const_mul]
    rw [integral_const_mul] at hmono
    exact hmono.trans_eq hadd_eq
  -- Term IV
  have htermIV : η * ∫ ω, ⟪clientAvgGrad gradF (θSeq t ω) - clientAvgGrad gradF (x t ω), u₁ ω⟫ ∂P ≤
      (η ^ 2 * L / (2 * ε)) * ∫ ω, ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2 ∂P +
        (η ^ 2 * L / ε) *
          ((β₁ / (1 - β₁)) ^ 2 * ∫ ω, ‖m' t ω‖ ^ 2 ∂P + ∫ ω, ‖E t ω‖ ^ 2 ∂P) +
        (η ^ 2 * η_l ^ 2 * C₁ * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
          ∫ ω, ∑ j : Fin d, |D ω (t + 1) j| ∂P := by
    have hint_lhs := integrable_inner_of_memLp (hg_lp.sub hgx_lp) hu₁_lp
    have hm'_sq_int := integrable_norm_sq_of_memLp_conv hm'_lp
    have hE_sq_int := integrable_norm_sq_of_memLp_conv hE_lp
    have hint1 := hΔ_sq_int.const_mul (η ^ 2 * L / (2 * ε))
    have hint2a := hm'_sq_int.const_mul ((η ^ 2 * L / ε) * (β₁ / (1 - β₁)) ^ 2)
    have hint2b := hE_sq_int.const_mul (η ^ 2 * L / ε)
    have hint3 := (hl1_int t ht).const_mul
      (η ^ 2 * η_l ^ 2 * C₁ * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε)
    have hmono := integral_mono (hint_lhs.const_mul η)
        (show Integrable (fun ω ↦
          ((η ^ 2 * L / (2 * ε)) * ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2 +
            ((η ^ 2 * L / ε) * (β₁ / (1 - β₁)) ^ 2 * ‖m' t ω‖ ^ 2 +
              (η ^ 2 * L / ε) * ‖E t ω‖ ^ 2)) +
          (η ^ 2 * η_l ^ 2 * C₁ * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
            ∑ j : Fin d, |D ω (t + 1) j|) P from
          (hint1.add (hint2a.add hint2b)).add hint3)
        fun ω ↦ by
      change η * ⟪clientAvgGrad gradF (θSeq t ω) - clientAvgGrad gradF (x t ω), u₁ ω⟫ ≤
        ((η ^ 2 * L / (2 * ε)) * ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2 +
          ((η ^ 2 * L / ε) * (β₁ / (1 - β₁)) ^ 2 * ‖m' t ω‖ ^ 2 +
            (η ^ 2 * L / ε) * ‖E t ω‖ ^ 2)) +
          (η ^ 2 * η_l ^ 2 * C₁ * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
            ∑ j : Fin d, |D ω (t + 1) j|
      rw [hu₁_split ω, inner_sub_right, mul_sub]
      have hlip : ‖clientAvgGrad gradF (θSeq t ω) - clientAvgGrad gradF (x t ω)‖ ≤
          L * ‖x t ω - θSeq t ω‖ := by
        rw [norm_sub_rev (x t ω) (θSeq t ω)]
        exact (hasLipschitzGrad_clientAvg hsmooth).2.2 _ _
      have hpart1 : η * ⟪clientAvgGrad gradF (θSeq t ω) - clientAvgGrad gradF (x t ω), u₁Prev ω⟫ ≤
          (η ^ 2 * L / (2 * ε)) * ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2 +
            ((η ^ 2 * L / ε) * (β₁ / (1 - β₁)) ^ 2 * ‖m' t ω‖ ^ 2 +
              (η ^ 2 * L / ε) * ‖E t ω‖ ^ 2) := by
        have hcs : ⟪clientAvgGrad gradF (θSeq t ω) - clientAvgGrad gradF (x t ω), u₁Prev ω⟫ ≤
            (L * ‖x t ω - θSeq t ω‖) * ‖u₁Prev ω‖ :=
          (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))
        have hyoung : η * ((L * ‖x t ω - θSeq t ω‖) * ‖u₁Prev ω‖) ≤
            (η ^ 2 * L / 2) * ‖u₁Prev ω‖ ^ 2 + (L / 2) * ‖x t ω - θSeq t ω‖ ^ 2 := by
          have hsq : 0 ≤ (L / 2) * (η * ‖u₁Prev ω‖ - ‖x t ω - θSeq t ω‖) ^ 2 := by positivity
          have hid : (η ^ 2 * L / 2) * ‖u₁Prev ω‖ ^ 2 + (L / 2) * ‖x t ω - θSeq t ω‖ ^ 2 -
              η * ((L * ‖x t ω - θSeq t ω‖) * ‖u₁Prev ω‖) =
              (L / 2) * (η * ‖u₁Prev ω‖ - ‖x t ω - θSeq t ω‖) ^ 2 := by ring
          linarith
        have hz2 : ‖z ω‖ ^ 2 ≤ 2 * (β₁ / (1 - β₁)) ^ 2 * ‖m' t ω‖ ^ 2 + 2 * ‖E t ω‖ ^ 2 :=
          (norm_add_sq_le_two_conv ((β₁ / (1 - β₁)) • m' t ω) (E t ω)).trans_eq
            (by rw [norm_smul, Real.norm_of_nonneg (div_nonneg hβ₁0 h1β.le), mul_pow]; ring)
        have hx2 : (L / 2) * ‖x t ω - θSeq t ω‖ ^ 2 ≤
            (η ^ 2 * L / ε) * (β₁ / (1 - β₁)) ^ 2 * ‖m' t ω‖ ^ 2 +
              (η ^ 2 * L / ε) * ‖E t ω‖ ^ 2 :=
          ((mul_le_mul_of_nonneg_left (hdiff_xt_sq ω) (by positivity)).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz2 (by positivity))
              (by positivity))).trans_eq (by ring)
        calc η * ⟪clientAvgGrad gradF (θSeq t ω) - clientAvgGrad gradF (x t ω), u₁Prev ω⟫
            ≤ η * ((L * ‖x t ω - θSeq t ω‖) * ‖u₁Prev ω‖) :=
                mul_le_mul_of_nonneg_left hcs hη_pos.le
          _ ≤ (η ^ 2 * L / 2) * ‖u₁Prev ω‖ ^ 2 + (L / 2) * ‖x t ω - θSeq t ω‖ ^ 2 := hyoung
          _ ≤ (η ^ 2 * L / 2) * (ε⁻¹ * ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2) +
                ((η ^ 2 * L / ε) * (β₁ / (1 - β₁)) ^ 2 * ‖m' t ω‖ ^ 2 +
                  (η ^ 2 * L / ε) * ‖E t ω‖ ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left (hu₁Prev_sq ω) (by positivity)) hx2
          _ = (η ^ 2 * L / (2 * ε)) * ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2 +
                ((η ^ 2 * L / ε) * (β₁ / (1 - β₁)) ^ 2 * ‖m' t ω‖ ^ 2 +
                  (η ^ 2 * L / ε) * ‖E t ω‖ ^ 2) := by ring
      have hdProd_l1 : ‖dProd ω‖ ≤ (η_l * (K : ℝ) * G) * ∑ j : Fin d, |D ω (t + 1) j| := by
        refine (norm_le_sum_abs_coords (dProd ω)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hΔ_j : |avgDelta (θSeq t) g t η_l K ω j| ≤ η_l * (K : ℝ) * G :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (avgDelta (θSeq t) g t η_l K ω) j).trans
            (avgDelta_norm_le (θSeq t) g t K η_l G hη_l_pos.le hG (hgrad.2 t ht) ω)
        simp only [dProd, abs_mul]
        calc |D ω (t + 1) j| * |avgDelta (θSeq t) g t η_l K ω j|
            ≤ |D ω (t + 1) j| * (η_l * (K : ℝ) * G) :=
                mul_le_mul_of_nonneg_left hΔ_j (abs_nonneg _)
          _ = (η_l * (K : ℝ) * G) * |D ω (t + 1) j| := by ring
      have hpart2 : -(η * ⟪clientAvgGrad gradF (θSeq t ω) - clientAvgGrad gradF (x t ω), dProd ω⟫) ≤
          (η ^ 2 * η_l ^ 2 * C₁ * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
            ∑ j : Fin d, |D ω (t + 1) j| := by
        have hneg_cs : -⟪clientAvgGrad gradF (θSeq t ω) - clientAvgGrad gradF (x t ω), dProd ω⟫ ≤
            (L * ‖x t ω - θSeq t ω‖) * ‖dProd ω‖ := by
          rw [← inner_neg_left]
          refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          rw [norm_neg]
          exact hlip
        calc -(η * ⟪clientAvgGrad gradF (θSeq t ω) - clientAvgGrad gradF (x t ω), dProd ω⟫)
            = η * (-⟪clientAvgGrad gradF (θSeq t ω) - clientAvgGrad gradF (x t ω), dProd ω⟫) := by
                ring
          _ ≤ η * ((L * ‖x t ω - θSeq t ω‖) * ‖dProd ω‖) :=
              mul_le_mul_of_nonneg_left hneg_cs hη_pos.le
          _ ≤ η * ((L * (η * η_l * C₁ * (K : ℝ) * G / Real.sqrt ε)) *
                ((η_l * (K : ℝ) * G) * ∑ j : Fin d, |D ω (t + 1) j|)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul
                (mul_le_mul_of_nonneg_left (hdiff_xt_bd ω) hL) hdProd_l1 (norm_nonneg _)
                (by positivity)) hη_pos.le
          _ = (η ^ 2 * η_l ^ 2 * C₁ * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
                ∑ j : Fin d, |D ω (t + 1) j| := by ring
      rw [sub_eq_add_neg]
      exact add_le_add hpart1 hpart2
    have hadd_eq : ∫ ω, (((η ^ 2 * L / (2 * ε)) * ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2 +
        ((η ^ 2 * L / ε) * (β₁ / (1 - β₁)) ^ 2 * ‖m' t ω‖ ^ 2 +
          (η ^ 2 * L / ε) * ‖E t ω‖ ^ 2)) +
        (η ^ 2 * η_l ^ 2 * C₁ * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
          ∑ j : Fin d, |D ω (t + 1) j|) ∂P =
        (η ^ 2 * L / (2 * ε)) * ∫ ω, ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2 ∂P +
          (η ^ 2 * L / ε) *
            ((β₁ / (1 - β₁)) ^ 2 * ∫ ω, ‖m' t ω‖ ^ 2 ∂P + ∫ ω, ‖E t ω‖ ^ 2 ∂P) +
          (η ^ 2 * η_l ^ 2 * C₁ * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
            ∫ ω, ∑ j : Fin d, |D ω (t + 1) j| ∂P := by
      rw [integral_add
          (f := fun ω ↦ (η ^ 2 * L / (2 * ε)) * ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2 +
            ((η ^ 2 * L / ε) * (β₁ / (1 - β₁)) ^ 2 * ‖m' t ω‖ ^ 2 +
              (η ^ 2 * L / ε) * ‖E t ω‖ ^ 2))
          (g := fun ω ↦ (η ^ 2 * η_l ^ 2 * C₁ * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
            ∑ j : Fin d, |D ω (t + 1) j|)
          (hint1.add (hint2a.add hint2b)) hint3,
        integral_add
          (f := fun ω ↦ (η ^ 2 * L / (2 * ε)) * ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2)
          (g := fun ω ↦ (η ^ 2 * L / ε) * (β₁ / (1 - β₁)) ^ 2 * ‖m' t ω‖ ^ 2 +
            (η ^ 2 * L / ε) * ‖E t ω‖ ^ 2)
          hint1 (hint2a.add hint2b),
        integral_add
          (f := fun ω ↦ (η ^ 2 * L / ε) * (β₁ / (1 - β₁)) ^ 2 * ‖m' t ω‖ ^ 2)
          (g := fun ω ↦ (η ^ 2 * L / ε) * ‖E t ω‖ ^ 2)
          hint2a hint2b,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      ring
    rw [integral_const_mul] at hmono
    exact hmono.trans_eq hadd_eq
  -- Combine smooth descent step with Terms I–IV
  have hdesc := smooth_descent_step_le hsmooth hx_lp hx1_lp
  have hinner_split : ∫ ω, ⟪clientAvgGrad gradF (x t ω), x (t + 1) ω - x t ω⟫ ∂P =
      -η * ∫ ω, ⟪clientAvgGrad gradF (θSeq t ω), u₁ ω⟫ ∂P +
        η * ∫ ω, ⟪clientAvgGrad gradF (x t ω), u₂ ω⟫ ∂P +
        η * ∫ ω, ⟪clientAvgGrad gradF (θSeq t ω) - clientAvgGrad gradF (x t ω), u₁ ω⟫ ∂P := by
    have hi1 : Integrable (fun ω ↦ (-η) * ⟪clientAvgGrad gradF (θSeq t ω), u₁ ω⟫) P :=
      (integrable_inner_of_memLp hg_lp hu₁_lp).const_mul (-η)
    have hi2 : Integrable (fun ω ↦ η * ⟪clientAvgGrad gradF (x t ω), u₂ ω⟫) P :=
      (integrable_inner_of_memLp hgx_lp hu₂_lp).const_mul η
    have hi3 : Integrable
        (fun ω ↦ η * ⟪clientAvgGrad gradF (θSeq t ω) - clientAvgGrad gradF (x t ω), u₁ ω⟫) P :=
      (integrable_inner_of_memLp (hg_lp.sub hgx_lp) hu₁_lp).const_mul η
    have hpt : (fun ω ↦ ⟪clientAvgGrad gradF (x t ω), x (t + 1) ω - x t ω⟫) =
        fun ω ↦ (-η) * ⟪clientAvgGrad gradF (θSeq t ω), u₁ ω⟫ +
          (η * ⟪clientAvgGrad gradF (x t ω), u₂ ω⟫ +
            η * ⟪clientAvgGrad gradF (θSeq t ω) - clientAvgGrad gradF (x t ω), u₁ ω⟫) := by
      ext ω
      rw [hx_diff_eq ω, inner_add_right, inner_smul_right, inner_smul_right, inner_sub_left]
      ring
    rw [hpt,
      integral_add (f := fun ω ↦ (-η) * ⟪clientAvgGrad gradF (θSeq t ω), u₁ ω⟫)
        (g := fun ω ↦ η * ⟪clientAvgGrad gradF (x t ω), u₂ ω⟫ +
          η * ⟪clientAvgGrad gradF (θSeq t ω) - clientAvgGrad gradF (x t ω), u₁ ω⟫)
        hi1 (hi2.add hi3),
      integral_add (f := fun ω ↦ η * ⟪clientAvgGrad gradF (x t ω), u₂ ω⟫)
        (g := fun ω ↦ η * ⟪clientAvgGrad gradF (θSeq t ω) - clientAvgGrad gradF (x t ω), u₁ ω⟫)
        hi2 hi3,
      integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hΔ_bd := avgDelta_norm_sq_bound hsmooth hvar hη_l_pos.le hstep1 ht
  have hΔ_mul : (3 * η ^ 2 * L / (2 * ε)) * ∫ ω, ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2 ∂P ≤
      (η ^ 2 * L * (3 * η_l ^ 2 * (K : ℝ) ^ 2 + 180 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) / ε) *
        ∫ ω, ‖clientAvgGrad gradF (θSeq t ω)‖ ^ 2 ∂P +
      (6 * η ^ 2 * η_l ^ 2 * (K : ℝ) * L / ((n : ℝ) * ε)) * σ ^ 2 +
      (30 * η ^ 2 * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 3 / ε) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) :=
    (mul_le_mul_of_nonneg_left hΔ_bd (by positivity : 0 ≤ 3 * η ^ 2 * L / (2 * ε))).trans_eq
      (by ring)
  have hdesc' : ∫ ω, clientAvgObj f (x (t + 1) ω) ∂P - ∫ ω, clientAvgObj f (x t ω) ∂P ≤
      ∫ ω, ⟪clientAvgGrad gradF (x t ω), x (t + 1) ω - x t ω⟫ ∂P +
        (L / 2) * ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ 2 ∂P := hdesc
  have hsum4 : ∫ ω, clientAvgObj f (x (t + 1) ω) ∂P - ∫ ω, clientAvgObj f (x t ω) ∂P ≤
      -(η * η_l * (K : ℝ) / (8 * Real.sqrt ε)) *
          ∫ ω, ‖clientAvgGrad gradF (θSeq t ω)‖ ^ 2 ∂P +
        (5 * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / (2 * Real.sqrt ε)) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (3 * η ^ 2 * L / (2 * ε)) * ∫ ω, ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2 ∂P +
        (η ^ 2 * L / ε) *
          ((β₁ / (1 - β₁)) ^ 2 * ∫ ω, ‖m' t ω‖ ^ 2 ∂P + ∫ ω, ‖E t ω‖ ^ 2 ∂P) +
        (η * η_l * (C₁ + 1) * (K : ℝ) * G ^ 2 +
          η ^ 2 * η_l ^ 2 * (C₁ ^ 2 + C₁) * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
          ∫ ω, ∑ j : Fin d, |D ω (t + 1) j| ∂P +
        (η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2) * ∫ ω, ‖D ω (t + 1)‖ ^ 2 ∂P := by
    have hcomb := hdesc'.trans (add_le_add
      (hinner_split.le.trans (add_le_add (add_le_add htermI htermII) htermIV)) htermIII)
    exact hcomb.trans_eq (by ring)
  let A₁ := -(η * η_l * (K : ℝ) / (8 * Real.sqrt ε)) *
      ∫ ω, ‖clientAvgGrad gradF (θSeq t ω)‖ ^ 2 ∂P
  let A₂ := (5 * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / (2 * Real.sqrt ε)) *
      (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)
  let B₁ := (η ^ 2 * L * (3 * η_l ^ 2 * (K : ℝ) ^ 2 + 180 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) / ε) *
      ∫ ω, ‖clientAvgGrad gradF (θSeq t ω)‖ ^ 2 ∂P
  let B₂ := (6 * η ^ 2 * η_l ^ 2 * (K : ℝ) * L / ((n : ℝ) * ε)) * σ ^ 2
  let B₃ := (30 * η ^ 2 * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 3 / ε) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)
  let C_mE := (η ^ 2 * L / ε) *
      ((β₁ / (1 - β₁)) ^ 2 * ∫ ω, ‖m' t ω‖ ^ 2 ∂P + ∫ ω, ‖E t ω‖ ^ 2 ∂P)
  let D₁ := (η * η_l * (C₁ + 1) * (K : ℝ) * G ^ 2 +
      η ^ 2 * η_l ^ 2 * (C₁ ^ 2 + C₁) * L * (K : ℝ) ^ 2 * G ^ 2 / Real.sqrt ε) *
      ∫ ω, ∑ j : Fin d, |D ω (t + 1) j| ∂P
  let D₂ := (η ^ 2 * η_l ^ 2 * C₁ ^ 2 * L * (K : ℝ) ^ 2 * G ^ 2) * ∫ ω, ‖D ω (t + 1)‖ ^ 2 ∂P
  have hstep_mid :
      A₁ + A₂ + (3 * η ^ 2 * L / (2 * ε)) * ∫ ω, ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2 ∂P +
        C_mE + D₁ + D₂ ≤ A₁ + A₂ + B₁ + B₂ + B₃ + C_mE + D₁ + D₂ := by
    have h1 :
        A₁ + A₂ + (3 * η ^ 2 * L / (2 * ε)) * ∫ ω, ‖avgDelta (θSeq t) g t η_l K ω‖ ^ 2 ∂P ≤
          A₁ + A₂ + (B₁ + B₂ + B₃) := add_le_add le_rfl hΔ_mul
    have h2 : A₁ + A₂ + (B₁ + B₂ + B₃) + C_mE + D₁ + D₂ =
        A₁ + A₂ + B₁ + B₂ + B₃ + C_mE + D₁ + D₂ := by
      abel
    exact (add_le_add (add_le_add (add_le_add h1 le_rfl) le_rfl) le_rfl).trans_eq h2
  exact hsum4.trans hstep_mid

end PerRoundAmsBounds

end Papers.arxiv_2211_14292
