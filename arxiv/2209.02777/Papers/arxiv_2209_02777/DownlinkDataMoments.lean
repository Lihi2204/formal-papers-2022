module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Anand, Chandra R. Murthy, Ribhu
   Chopra, "Impact of Mobility on Downlink Cell-Free Massive MIMO Systems", arXiv:2209.02777
   (v1), https://arxiv.org/abs/2209.02777. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02777.DownlinkTrainingMoments

/-!
# Downlink Data Transmit Power and Effective Channel Pseudo-Variance

This module formalizes Section II-C (lines 575–606) of Anand–Murthy–Chopra (`arXiv:2209.02777v1`),
establishing the closed-form expected transmit power of MR-precoded downlink data vectors
`x_m[n]` per access point (`𝔼[‖x_m[n]‖^2] = E_d ∑_k L η_{mk} γ_{mk} ≤ E_d`, Equation `(10)`) and
the exact centered variance `ς_{kk'} = 𝔼[|d_{kk'}[n] - 𝔼[d_{kk'}[n]]|^2]` (Equation `(16)`) and
pseudo-variance `ϱ_{kk'}[n] = 𝔼[(d_{kk'}[n] - 𝔼[d_{kk'}[n]])^2]` (Equation `(17)`) of the
time-varying effective downlink channel `d_{kk'}[n]`.

## Main declarations

- **Effective channel centered variance & pseudo-variance (Section II-C, Equations `(16)`–`(17)`)**:
  `CellFreeNetwork.integral_normSq_effChannelAt_sub_mean`,
  `CellFreeNetwork.effChannelPseudoVar`, `CellFreeNetwork.effChannelPseudoVar_def`,
  `CellFreeNetwork.integral_effChannelAt_sub_mean_sq`.
- **Downlink data transmit power per AP (Section II-C, Equation `(10)`)**:
  `CellFreeNetwork.integral_dlDataTxVec_normSq`,
  `CellFreeNetwork.integral_dlDataTxVec_normSq_le`.

## Source correspondence

- `main.tex`:
  - Section II-C (Equation `(10)`, lines 577–580): `𝔼[‖x_m[n]‖^2] = E_d ∑_k L η_{mk} γ_{mk} ≤ E_d`
    under the power constraint `∑_k η_{mk} γ_{mk} ≤ 1 / L`.
  - Section II-C (Equations `(15)`–`(17)`, lines 600–606): mean `μ_{kk'}[n]`, variance `ς_{kk'}`,
    and pseudo-variance `ϱ_{kk'}[n]` of `d_{kk'}[n]`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2209_02777

namespace CellFreeNetwork

/-! ### 1. Effective Downlink Channel Variance & Pseudo-Variance (Equations `(16)`–`(17)`) -/

/-- Effective downlink channel pseudo-variance `ϱ_{kk'}[n]` (Section II-C, Equation `(17)`):
`ϱ_{kk'}[n] = ρ_k^2[n] (∑_m L η_{mk'} γ_{mk'}^2 (β_{mk} / β_{mk'})^2) (φ_{k'}ᴴ φ_k)^2`. -/
noncomputable def effChannelPseudoVar {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) (n : ℕ) : ℂ :=
  ((net.jakesCorr k n) ^ 2 : ℝ) *
    ((∑ m : Fin M, (L : ℝ) * net.powerControl m k' * (net.estVarUp m k') ^ 2 *
      (net.largeScaleFading m k / net.largeScaleFading m k') ^ 2 : ℝ) : ℂ) *
    pilotInner (net.pilotUp k') (net.pilotUp k) ^ 2

theorem effChannelPseudoVar_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) (n : ℕ) :
    net.effChannelPseudoVar k k' n =
      ((net.jakesCorr k n) ^ 2 : ℝ) *
        ((∑ m : Fin M, (L : ℝ) * net.powerControl m k' * (net.estVarUp m k') ^ 2 *
          (net.largeScaleFading m k / net.largeScaleFading m k') ^ 2 : ℝ) : ℂ) *
        pilotInner (net.pilotUp k') (net.pilotUp k) ^ 2 := rfl

private lemma integral_effChannel_sq {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) :
    ∫ ω, net.effChannel k k' ω ^ 2 ∂(cellFreeMeasure M L K τUp τDp τDd) =
      (∫ ω, net.effChannel k k' ω ∂(cellFreeMeasure M L K τUp τDp τDd)) ^ 2 +
        ((∑ m : Fin M, (L : ℝ) * net.powerControl m k' * (net.estVarUp m k') ^ 2 *
          (net.largeScaleFading m k / net.largeScaleFading m k') ^ 2 : ℝ) : ℂ) *
          pilotInner (net.pilotUp k') (net.pilotUp k) ^ 2 := by
  have hl_poly : ∀ (m : Fin M), ∀ l ∈ (Finset.univ : Finset (Fin L)),
      IsPoly2Mode
        (fun ω ↦ net.channelVecZero m k ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)) :=
    fun m l _ ↦ IsPoly2Mode.quad (net.isLinearMode_channelVecZero m k l).choose_spec
      (net.isLinearMode_channelEstUp m k' l).choose_spec
  have hsq_eq : (fun ω ↦ net.effChannel k k' ω ^ 2) =
      fun ω ↦ ∑ m₁ : Fin M, ∑ m₂ : Fin M,
        (((Real.sqrt (net.powerControl m₁ k') * Real.sqrt (net.powerControl m₂ k') : ℝ) : ℂ) *
          ∑ l₁ : Fin L, ∑ l₂ : Fin L,
            (net.channelVecZero m₁ k ω l₁ * starRingEnd ℂ (net.channelEstUp m₁ k' ω l₁)) *
              (net.channelVecZero m₂ k ω l₂ * starRingEnd ℂ (net.channelEstUp m₂ k' ω l₂))) := by
    ext ω
    rw [sq, effChannel_def, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    push_cast
    rfl
  rw [hsq_eq, integral_finsetSum Finset.univ fun m₁ _ ↦
    integrable_finsetSum Finset.univ fun m₂ _ ↦
      (integrable_finsetSum Finset.univ fun l₁ _ ↦
        integrable_finsetSum Finset.univ fun l₂ _ ↦
          (hl_poly m₁ l₁ (Finset.mem_univ _)).integrable_mul
            (hl_poly m₂ l₂ (Finset.mem_univ _))).const_mul _]
  simp_rw [integral_finsetSum Finset.univ fun m₂ _ ↦
    (integrable_finsetSum Finset.univ fun l₁ _ ↦
      integrable_finsetSum Finset.univ fun l₂ _ ↦
        (hl_poly _ l₁ (Finset.mem_univ _)).integrable_mul
          (hl_poly m₂ l₂ (Finset.mem_univ _))).const_mul _,
    integral_const_mul,
    integral_finsetSum Finset.univ fun l₁ _ ↦
      integrable_finsetSum Finset.univ fun l₂ _ ↦
        (hl_poly _ l₁ (Finset.mem_univ _)).integrable_mul
          (hl_poly _ l₂ (Finset.mem_univ _)),
    integral_finsetSum Finset.univ fun l₂ _ ↦
      (hl_poly _ _ (Finset.mem_univ _)).integrable_mul
        (hl_poly _ l₂ (Finset.mem_univ _))]
  have hq : ∀ (m₁ m₂ : Fin M) (l₁ l₂ : Fin L),
      ∫ ω, (net.channelVecZero m₁ k ω l₁ * starRingEnd ℂ (net.channelEstUp m₁ k' ω l₁)) *
          (net.channelVecZero m₂ k ω l₂ * starRingEnd ℂ (net.channelEstUp m₂ k' ω l₂))
        ∂(cellFreeMeasure M L K τUp τDp τDd) =
      (((Real.sqrt (τUp * net.snrUp) * net.mmseCoeffUp m₁ k' * net.largeScaleFading m₁ k : ℝ) : ℂ) *
        pilotInner (net.pilotUp k') (net.pilotUp k)) *
      (((Real.sqrt (τUp * net.snrUp) * net.mmseCoeffUp m₂ k' * net.largeScaleFading m₂ k : ℝ) : ℂ) *
        pilotInner (net.pilotUp k') (net.pilotUp k)) +
      if m₁ = m₂ ∧ l₁ = l₂ then
        (((net.estVarUp m₁ k' *
          (net.largeScaleFading m₁ k / net.largeScaleFading m₁ k')) ^ 2 : ℝ) : ℂ) *
          pilotInner (net.pilotUp k') (net.pilotUp k) ^ 2
      else 0 := fun m₁ m₂ l₁ l₂ ↦ by
    rw [(net.isLinearMode_channelVecZero m₁ k l₁).choose_spec.integral_quad_mul_quad
      (net.isLinearMode_channelEstUp m₁ k' l₁).choose_spec
      (net.isLinearMode_channelVecZero m₂ k l₂).choose_spec
      (net.isLinearMode_channelEstUp m₂ k' l₂).choose_spec]
    simp_rw [cfInner_def, net.integral_channelVecZero_mul_conj_channelEstUp, and_self, ite_true]
    have hβ₁ : net.largeScaleFading m₁ k' ≠ 0 := (net.largeScaleFading_pos m₁ k').ne'
    have hγ₁ : Real.sqrt (τUp * net.snrUp) * net.mmseCoeffUp m₁ k' * net.largeScaleFading m₁ k =
        net.estVarUp m₁ k' * (net.largeScaleFading m₁ k / net.largeScaleFading m₁ k') := by
      rw [estVarUp_def, ulEstVar_def, mmseCoeffUp_def]
      field_simp [hβ₁]
    by_cases h12 : m₁ = m₂ ∧ l₁ = l₂
    · obtain ⟨rfl, rfl⟩ := h12
      simp only [and_self, ite_true, hγ₁]
      push_cast; ring
    · have h21 : ¬ (m₂ = m₁ ∧ l₂ = l₁) := fun ⟨hm, hl⟩ ↦ h12 ⟨hm.symm, hl.symm⟩
      simp [h12, h21]
  simp_rw [hq, Finset.sum_add_distrib]
  have hmean_term : ∀ m : Fin M,
      ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
        ((L : ℝ) : ℂ) *
        (((Real.sqrt (τUp * net.snrUp) * net.mmseCoeffUp m k' * net.largeScaleFading m k : ℝ) : ℂ) *
          pilotInner (net.pilotUp k') (net.pilotUp k)) =
      (((L : ℝ) * Real.sqrt (net.powerControl m k') * net.estVarUp m k' *
        (net.largeScaleFading m k / net.largeScaleFading m k') : ℝ) : ℂ) *
        pilotInner (net.pilotUp k') (net.pilotUp k) := fun m ↦ by
    have hβ : net.largeScaleFading m k' ≠ 0 := (net.largeScaleFading_pos m k').ne'
    have hγ : Real.sqrt (τUp * net.snrUp) * net.mmseCoeffUp m k' * net.largeScaleFading m k =
        net.estVarUp m k' * (net.largeScaleFading m k')⁻¹ * net.largeScaleFading m k := by
      rw [estVarUp_def, ulEstVar_def, mmseCoeffUp_def]
      field_simp [hβ]
    push_cast [div_eq_mul_inv]
    have hr := congrArg (fun x : ℝ ↦ (x : ℂ)) hγ
    push_cast at hr
    calc ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) * (L : ℂ) *
          ((((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ) * (net.mmseCoeffUp m k' : ℂ) *
            (net.largeScaleFading m k : ℂ)) *
            pilotInner (net.pilotUp k') (net.pilotUp k))
        = ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) * (L : ℂ) *
            (((net.estVarUp m k' : ℂ) * (net.largeScaleFading m k' : ℂ)⁻¹ *
              (net.largeScaleFading m k : ℂ)) *
              pilotInner (net.pilotUp k') (net.pilotUp k)) := by rw [hr]
      _ = _ := by ring
  have hsum_l : ∀ m₁ m₂ : Fin M,
      (∑ l₁ : Fin L, ∑ l₂ : Fin L,
        if m₁ = m₂ ∧ l₁ = l₂ then
          (((net.estVarUp m₁ k' *
            (net.largeScaleFading m₁ k / net.largeScaleFading m₁ k')) ^ 2 : ℝ) : ℂ) *
            pilotInner (net.pilotUp k') (net.pilotUp k) ^ 2
        else 0) =
      if m₂ = m₁ then
        ((L : ℝ) : ℂ) *
          (((net.estVarUp m₁ k' *
            (net.largeScaleFading m₁ k / net.largeScaleFading m₁ k')) ^ 2 : ℝ) : ℂ) *
          pilotInner (net.pilotUp k') (net.pilotUp k) ^ 2
      else 0 := fun m₁ m₂ ↦ by
    by_cases hm : m₂ = m₁
    · subst hm
      simp only [true_and, ite_true]
      have hl1 : ∀ l₁ : Fin L,
          (∑ l₂ : Fin L, if l₁ = l₂ then
            (((net.estVarUp m₂ k' *
              (net.largeScaleFading m₂ k / net.largeScaleFading m₂ k')) ^ 2 : ℝ) : ℂ) *
              pilotInner (net.pilotUp k') (net.pilotUp k) ^ 2 else 0) =
          (((net.estVarUp m₂ k' *
            (net.largeScaleFading m₂ k / net.largeScaleFading m₂ k')) ^ 2 : ℝ) : ℂ) *
            pilotInner (net.pilotUp k') (net.pilotUp k) ^ 2 := fun l₁ ↦ by
        simp [Finset.sum_ite_eq]
      simp_rw [hl1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      push_cast; ring
    · rw [ite_eq_right hm]
      refine Finset.sum_eq_zero fun l₁ _ ↦ Finset.sum_eq_zero fun l₂ _ ↦ ?_
      have hne : ¬ (m₁ = m₂ ∧ l₁ = l₂) := fun ⟨h, _⟩ ↦ hm h.symm
      simp [hne]
  simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_l, mul_add,
    Finset.sum_add_distrib]
  congr 1
  · rw [net.integral_effChannel k k', sq]
    have hpush :
        (((∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k') * net.estVarUp m k' *
          (net.largeScaleFading m k / net.largeScaleFading m k') : ℝ) : ℂ) *
          pilotInner (net.pilotUp k') (net.pilotUp k)) *
        (((∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k') * net.estVarUp m k' *
          (net.largeScaleFading m k / net.largeScaleFading m k') : ℝ) : ℂ) *
          pilotInner (net.pilotUp k') (net.pilotUp k)) =
        ∑ m₁ : Fin M, ∑ m₂ : Fin M,
          ((((L : ℝ) * Real.sqrt (net.powerControl m₁ k') * net.estVarUp m₁ k' *
            (net.largeScaleFading m₁ k / net.largeScaleFading m₁ k') : ℝ) : ℂ) *
            pilotInner (net.pilotUp k') (net.pilotUp k)) *
          ((((L : ℝ) * Real.sqrt (net.powerControl m₂ k') * net.estVarUp m₂ k' *
            (net.largeScaleFading m₂ k / net.largeScaleFading m₂ k') : ℝ) : ℂ) *
            pilotInner (net.pilotUp k') (net.pilotUp k)) := by
      rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul_sum]
    rw [hpush]
    refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
    have hm1 := hmean_term m₁
    have hm2 := hmean_term m₂
    rw [← hm1, ← hm2]
    push_cast
    ring
  · rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hsq_pc :
        ((Real.sqrt (net.powerControl m₁ k') * Real.sqrt (net.powerControl m₁ k') : ℝ) : ℂ) =
          (net.powerControl m₁ k' : ℂ) := by
      rw [Real.mul_self_sqrt (net.powerControl_nonneg m₁ k')]
    rw [hsq_pc]
    push_cast
    ring

private lemma integral_agingInnovEff_sq {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) (n : ℕ) :
    ∫ ω, net.agingInnovEff k k' n ω ^ 2 ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  have hl_poly : ∀ (m : Fin M), ∀ l ∈ (Finset.univ : Finset (Fin L)),
      IsPoly2Mode (fun ω ↦ net.innovVec m k n ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)) :=
    fun m l _ ↦ IsPoly2Mode.quad (net.isLinearMode_innovVec m k n l).choose_spec
      (net.isLinearMode_channelEstUp m k' l).choose_spec
  have hsq_eq : (fun ω ↦ net.agingInnovEff k k' n ω ^ 2) =
      fun ω ↦ ∑ m₁ : Fin M, ∑ m₂ : Fin M,
        (((Real.sqrt (net.powerControl m₁ k') * Real.sqrt (net.powerControl m₂ k') : ℝ) : ℂ) *
          ∑ l₁ : Fin L, ∑ l₂ : Fin L,
            (net.innovVec m₁ k n ω l₁ * starRingEnd ℂ (net.channelEstUp m₁ k' ω l₁)) *
              (net.innovVec m₂ k n ω l₂ * starRingEnd ℂ (net.channelEstUp m₂ k' ω l₂))) := by
    ext ω
    rw [sq, agingInnovEff_def, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    push_cast
    rfl
  rw [hsq_eq, integral_finsetSum Finset.univ fun m₁ _ ↦
    integrable_finsetSum Finset.univ fun m₂ _ ↦
      (integrable_finsetSum Finset.univ fun l₁ _ ↦
        integrable_finsetSum Finset.univ fun l₂ _ ↦
          (hl_poly m₁ l₁ (Finset.mem_univ _)).integrable_mul
            (hl_poly m₂ l₂ (Finset.mem_univ _))).const_mul _]
  refine Finset.sum_eq_zero fun m₁ _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun m₂ _ ↦
    (integrable_finsetSum Finset.univ fun l₁ _ ↦
      integrable_finsetSum Finset.univ fun l₂ _ ↦
        (hl_poly m₁ l₁ (Finset.mem_univ _)).integrable_mul
          (hl_poly m₂ l₂ (Finset.mem_univ _))).const_mul _]
  refine Finset.sum_eq_zero fun m₂ _ ↦ ?_
  rw [integral_const_mul]
  refine mul_eq_zero_of_right _ ?_
  rw [integral_finsetSum Finset.univ fun l₁ _ ↦
    integrable_finsetSum Finset.univ fun l₂ _ ↦
      (hl_poly m₁ l₁ (Finset.mem_univ _)).integrable_mul
        (hl_poly m₂ l₂ (Finset.mem_univ _))]
  refine Finset.sum_eq_zero fun l₁ _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun l₂ _ ↦
    (hl_poly m₁ l₁ (Finset.mem_univ _)).integrable_mul
      (hl_poly m₂ l₂ (Finset.mem_univ _))]
  refine Finset.sum_eq_zero fun l₂ _ ↦ ?_
  rw [(net.isLinearMode_innovVec m₁ k n l₁).choose_spec.integral_quad_mul_quad
    (net.isLinearMode_channelEstUp m₁ k' l₁).choose_spec
    (net.isLinearMode_innovVec m₂ k n l₂).choose_spec
    (net.isLinearMode_channelEstUp m₂ k' l₂).choose_spec]
  simp [cfInner_def, net.integral_innovVec_mul_conj_channelEstUp]

private lemma integral_effChannel_mul_agingInnovEff {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) (n : ℕ) :
    ∫ ω, net.effChannel k k' ω * net.agingInnovEff k k' n ω
      ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  have hl_e : ∀ (m : Fin M), ∀ l ∈ (Finset.univ : Finset (Fin L)),
      IsPoly2Mode
        (fun ω ↦ net.channelVecZero m k ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)) :=
    fun m l _ ↦ IsPoly2Mode.quad (net.isLinearMode_channelVecZero m k l).choose_spec
      (net.isLinearMode_channelEstUp m k' l).choose_spec
  have hl_a : ∀ (m : Fin M), ∀ l ∈ (Finset.univ : Finset (Fin L)),
      IsPoly2Mode (fun ω ↦ net.innovVec m k n ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)) :=
    fun m l _ ↦ IsPoly2Mode.quad (net.isLinearMode_innovVec m k n l).choose_spec
      (net.isLinearMode_channelEstUp m k' l).choose_spec
  have hprod_eq : (fun ω ↦ net.effChannel k k' ω * net.agingInnovEff k k' n ω) =
      fun ω ↦ ∑ m₁ : Fin M, ∑ m₂ : Fin M,
        (((Real.sqrt (net.powerControl m₁ k') * Real.sqrt (net.powerControl m₂ k') : ℝ) : ℂ) *
          ∑ l₁ : Fin L, ∑ l₂ : Fin L,
            (net.channelVecZero m₁ k ω l₁ * starRingEnd ℂ (net.channelEstUp m₁ k' ω l₁)) *
              (net.innovVec m₂ k n ω l₂ * starRingEnd ℂ (net.channelEstUp m₂ k' ω l₂))) := by
    ext ω
    rw [effChannel_def, agingInnovEff_def, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    push_cast
    rfl
  rw [hprod_eq, integral_finsetSum Finset.univ fun m₁ _ ↦
    integrable_finsetSum Finset.univ fun m₂ _ ↦
      (integrable_finsetSum Finset.univ fun l₁ _ ↦
        integrable_finsetSum Finset.univ fun l₂ _ ↦
          (hl_e m₁ l₁ (Finset.mem_univ _)).integrable_mul
            (hl_a m₂ l₂ (Finset.mem_univ _))).const_mul _]
  refine Finset.sum_eq_zero fun m₁ _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun m₂ _ ↦
    (integrable_finsetSum Finset.univ fun l₁ _ ↦
      integrable_finsetSum Finset.univ fun l₂ _ ↦
        (hl_e m₁ l₁ (Finset.mem_univ _)).integrable_mul
          (hl_a m₂ l₂ (Finset.mem_univ _))).const_mul _]
  refine Finset.sum_eq_zero fun m₂ _ ↦ ?_
  rw [integral_const_mul]
  refine mul_eq_zero_of_right _ ?_
  rw [integral_finsetSum Finset.univ fun l₁ _ ↦
    integrable_finsetSum Finset.univ fun l₂ _ ↦
      (hl_e m₁ l₁ (Finset.mem_univ _)).integrable_mul
        (hl_a m₂ l₂ (Finset.mem_univ _))]
  refine Finset.sum_eq_zero fun l₁ _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun l₂ _ ↦
    (hl_e m₁ l₁ (Finset.mem_univ _)).integrable_mul
      (hl_a m₂ l₂ (Finset.mem_univ _))]
  refine Finset.sum_eq_zero fun l₂ _ ↦ ?_
  rw [(net.isLinearMode_channelVecZero m₁ k l₁).choose_spec.integral_quad_mul_quad
    (net.isLinearMode_channelEstUp m₁ k' l₁).choose_spec
    (net.isLinearMode_innovVec m₂ k n l₂).choose_spec
    (net.isLinearMode_channelEstUp m₂ k' l₂).choose_spec]
  simp [cfInner_def, net.integral_innovVec_mul_conj_channelEstUp]

/-- Section II-C (Equation `(16)` of `arXiv:2209.02777v1`): exact centered variance of the
time-varying effective downlink channel `d_{kk'}[n]` for `n < τUp + τDp + τDd`:
`𝔼[|d_{kk'}[n] - 𝔼[d_{kk'}[n]]|^2] = ς_{kk'}`. -/
theorem integral_normSq_effChannelAt_sub_mean {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) {n : ℕ}
    (hn : n < τUp + τDp + τDd) :
    ∫ ω, Complex.normSq (net.effChannelAt k k' n ω -
        ∫ ω', net.effChannelAt k k' n ω' ∂(cellFreeMeasure M L K τUp τDp τDd))
      ∂(cellFreeMeasure M L K τUp τDp τDd) = net.effChannelVar k k' := by
  apply Complex.ofReal_injective
  rw [← cfInner_self_eq_integral_normSq]
  set μn : ℂ := ∫ ω', net.effChannelAt k k' n ω' ∂(cellFreeMeasure M L K τUp τDp τDd)
  have hpoly : IsPoly2Mode (net.effChannelAt k k' n) := net.isPoly2Mode_effChannelAt k k' n
  have h1 : (fun ω ↦ net.effChannelAt k k' n ω - μn) =
      fun ω ↦ net.effChannelAt k k' n ω - (μn * (1 : ℂ)) := by ext ω; ring
  have h1S : IsPoly2Mode (fun _ : CellFreeSampleSpace M L K τUp τDp τDd ↦ (1 : ℂ)) :=
    IsPoly2Mode.const 1
  rw [h1, cfInner_sub_left hpoly (isPoly2Mode_const_mul μn h1S)
      (isPoly2Mode_sub hpoly (isPoly2Mode_const_mul μn h1S)),
    cfInner_sub_right hpoly hpoly (isPoly2Mode_const_mul μn h1S),
    cfInner_sub_right (isPoly2Mode_const_mul μn h1S) hpoly (isPoly2Mode_const_mul μn h1S),
    cfInner_const_mul_left, cfInner_const_mul_left, cfInner_const_mul_right,
    cfInner_const_mul_right, cfInner_self_eq_integral_normSq]
  have hc1 : cfInner (net.effChannelAt k k' n) (fun _ ↦ (1 : ℂ)) = μn := by
    rw [cfInner_def]; simp [μn]
  have h1c : cfInner (fun _ ↦ (1 : ℂ)) (net.effChannelAt k k' n) = starRingEnd ℂ μn := by
    rw [cfInner_conj_symm, hc1]
  have h11 : cfInner (fun _ : CellFreeSampleSpace M L K τUp τDp τDd ↦ (1 : ℂ)) (fun _ ↦ 1) = 1 := by
    rw [cfInner_def]; simp
  rw [hc1, h1c, h11, net.integral_normSq_effChannelAt k k' hn]
  have hμn_sq : μn * starRingEnd ℂ μn =
      (((net.jakesCorr k n) ^ 2 *
        Complex.normSq
          (∫ ω, net.effChannel k k' ω ∂(cellFreeMeasure M L K τUp τDp τDd)) : ℝ) : ℂ) := by
    rw [Complex.mul_conj]
    have hmean : μn = (net.jakesCorr k n : ℂ) *
        ∫ ω, net.effChannel k k' ω ∂(cellFreeMeasure M L K τUp τDp τDd) :=
      net.integral_effChannelAt k k' n
    rw [hmean, Complex.normSq_mul, Complex.normSq_ofReal, ← sq]
  have hμn_sq' : starRingEnd ℂ μn * μn = μn * starRingEnd ℂ μn := mul_comm _ _
  rw [hμn_sq', mul_one, sub_self, sub_zero, hμn_sq]
  push_cast
  ring

/-- Section II-C (Equation `(17)` of `arXiv:2209.02777v1`): exact pseudo-variance of the
time-varying effective downlink channel `d_{kk'}[n]`:
`𝔼[(d_{kk'}[n] - 𝔼[d_{kk'}[n]])^2] = ϱ_{kk'}[n]`. -/
theorem integral_effChannelAt_sub_mean_sq {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) (n : ℕ) :
    ∫ ω, (net.effChannelAt k k' n ω -
        ∫ ω', net.effChannelAt k k' n ω' ∂(cellFreeMeasure M L K τUp τDp τDd)) ^ 2
      ∂(cellFreeMeasure M L K τUp τDp τDd) = net.effChannelPseudoVar k k' n := by
  let P := cellFreeMeasure M L K τUp τDp τDd
  let μ0 : ℂ := ∫ ω, net.effChannel k k' ω ∂P
  have hmean : ∫ ω', net.effChannelAt k k' n ω' ∂P = (net.jakesCorr k n : ℂ) * μ0 :=
    net.integral_effChannelAt k k' n
  have hsub : (fun ω ↦ (net.effChannelAt k k' n ω - ∫ ω', net.effChannelAt k k' n ω' ∂P) ^ 2) =
      fun ω ↦
      ((net.jakesCorr k n) ^ 2 : ℂ) * (net.effChannel k k' ω ^ 2 - 2 * μ0 * net.effChannel k k' ω +
        μ0 ^ 2) +
      (2 * (net.jakesCorr k n : ℂ) * (net.jakesInnov k n : ℂ)) *
        (net.effChannel k k' ω * net.agingInnovEff k k' n ω - μ0 * net.agingInnovEff k k' n ω) +
      ((net.jakesInnov k n) ^ 2 : ℂ) * net.agingInnovEff k k' n ω ^ 2 := by
    ext ω
    rw [hmean, net.effChannelAt_eq_decomp k k' n ω]
    ring
  have he2 : Integrable (fun ω ↦ net.effChannel k k' ω ^ 2) P := by
    simpa only [sq] using (net.isPoly2Mode_effChannel k k').integrable_mul
      (net.isPoly2Mode_effChannel k k')
  have ha2 : Integrable (fun ω ↦ net.agingInnovEff k k' n ω ^ 2) P := by
    simpa only [sq] using (net.isPoly2Mode_agingInnovEff k k' n).integrable_mul
      (net.isPoly2Mode_agingInnovEff k k' n)
  have hea : Integrable (fun ω ↦ net.effChannel k k' ω * net.agingInnovEff k k' n ω) P :=
    (net.isPoly2Mode_effChannel k k').integrable_mul (net.isPoly2Mode_agingInnovEff k k' n)
  have he1 := (net.isPoly2Mode_effChannel k k').integrable
  have ha1 := (net.isPoly2Mode_agingInnovEff k k' n).integrable
  have hI1 : Integrable (fun ω ↦ net.effChannel k k' ω ^ 2 - 2 * μ0 * net.effChannel k k' ω +
      μ0 ^ 2) P := (he2.sub (he1.const_mul (2 * μ0))).add (integrable_const (μ0 ^ 2))
  have hI2 : Integrable (fun ω ↦ net.effChannel k k' ω * net.agingInnovEff k k' n ω -
      μ0 * net.agingInnovEff k k' n ω) P := hea.sub (ha1.const_mul μ0)
  have h12_add : ∫ ω, (((net.jakesCorr k n) ^ 2 : ℂ) *
        (net.effChannel k k' ω ^ 2 - 2 * μ0 * net.effChannel k k' ω + μ0 ^ 2) +
      (2 * (net.jakesCorr k n : ℂ) * (net.jakesInnov k n : ℂ)) *
        (net.effChannel k k' ω * net.agingInnovEff k k' n ω - μ0 * net.agingInnovEff k k' n ω)) +
      ((net.jakesInnov k n) ^ 2 : ℂ) * net.agingInnovEff k k' n ω ^ 2 ∂P =
      (∫ ω, ((net.jakesCorr k n) ^ 2 : ℂ) *
        (net.effChannel k k' ω ^ 2 - 2 * μ0 * net.effChannel k k' ω + μ0 ^ 2) ∂P +
      ∫ ω, (2 * (net.jakesCorr k n : ℂ) * (net.jakesInnov k n : ℂ)) *
        (net.effChannel k k' ω * net.agingInnovEff k k' n ω - μ0 * net.agingInnovEff k k' n ω) ∂P) +
      ∫ ω, ((net.jakesInnov k n) ^ 2 : ℂ) * net.agingInnovEff k k' n ω ^ 2 ∂P :=
    (integral_add ((hI1.const_mul _).add (hI2.const_mul _)) (ha2.const_mul _)).trans
      (congrArg (· + _) (integral_add (hI1.const_mul _) (hI2.const_mul _)))
  have hI1_eval : ∫ ω, (net.effChannel k k' ω ^ 2 - 2 * μ0 * net.effChannel k k' ω + μ0 ^ 2) ∂P =
      (∫ ω, net.effChannel k k' ω ^ 2 ∂P) - 2 * μ0 * μ0 + μ0 ^ 2 := by
    have ha := integral_add (he2.sub (he1.const_mul (2 * μ0))) (integrable_const (μ0 ^ 2))
    dsimp only [Pi.sub_apply] at ha
    rw [ha, integral_sub he2 (he1.const_mul (2 * μ0)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  have hI2_eval : ∫ ω, (net.effChannel k k' ω * net.agingInnovEff k k' n ω -
      μ0 * net.agingInnovEff k k' n ω) ∂P =
      (∫ ω, net.effChannel k k' ω * net.agingInnovEff k k' n ω ∂P) -
        μ0 * ∫ ω, net.agingInnovEff k k' n ω ∂P := by
    rw [integral_sub hea (ha1.const_mul μ0), integral_const_mul]
  rw [hsub]
  change ∫ ω, (((net.jakesCorr k n) ^ 2 : ℂ) *
        (net.effChannel k k' ω ^ 2 - 2 * μ0 * net.effChannel k k' ω + μ0 ^ 2) +
      (2 * (net.jakesCorr k n : ℂ) * (net.jakesInnov k n : ℂ)) *
        (net.effChannel k k' ω * net.agingInnovEff k k' n ω - μ0 * net.agingInnovEff k k' n ω)) +
      ((net.jakesInnov k n) ^ 2 : ℂ) * net.agingInnovEff k k' n ω ^ 2 ∂P = _
  rw [h12_add, integral_const_mul, integral_const_mul, integral_const_mul, hI1_eval, hI2_eval,
    net.integral_effChannel_sq k k', net.integral_effChannel_mul_agingInnovEff k k' n,
    net.integral_agingInnovEff k k' n, net.integral_agingInnovEff_sq k k' n]
  change ((net.jakesCorr k n : ℂ) ^ 2) *
      ((μ0 ^ 2 +
        ((∑ m : Fin M, (L : ℝ) * net.powerControl m k' * (net.estVarUp m k') ^ 2 *
          (net.largeScaleFading m k / net.largeScaleFading m k') ^ 2 : ℝ) : ℂ) *
          pilotInner (net.pilotUp k') (net.pilotUp k) ^ 2) -
        2 * μ0 * μ0 + μ0 ^ 2) +
    2 * (net.jakesCorr k n : ℂ) * (net.jakesInnov k n : ℂ) * (0 - μ0 * 0) +
    (net.jakesInnov k n : ℂ) ^ 2 * 0 = _
  rw [effChannelPseudoVar_def]
  push_cast
  ring

/-! ### 2. Downlink Data Transmit Power per Access Point (Section II-C) -/

/-- Section II-C (line 579 of `arXiv:2209.02777v1`): expected total transmit power of the
MR-precoded downlink data vector `x_m[n]` at AP `m` during symbol `n < τUp + τDp + τDd`:
`𝔼[∑_l |x_{m, l}[n]|^2] = E_d ∑_k L η_{mk} γ_{mk}`. -/
theorem integral_dlDataTxVec_normSq {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) {n : ℕ}
    (hn : n < τUp + τDp + τDd) :
    ∫ ω, ∑ l : Fin L, Complex.normSq (net.dlDataTxVec m n ω l)
      ∂(cellFreeMeasure M L K τUp τDp τDd) =
      net.snrData * ∑ k : Fin K, (L : ℝ) * net.powerControl m k * net.estVarUp m k := by
  let P := cellFreeMeasure M L K τUp τDp τDd
  have hlin_q : ∀ k : Fin K,
      ∃ c, IsLinearMode (fun ω ↦ net.dataSym k n ω) c := fun k ↦ by
    have hq : (fun ω ↦ net.dataSym k n ω) = stdMode (CellFreeNoiseIdx.dataSym k ⟨n, hn⟩) := by
      ext ω; rw [dataSym_def, dite_eq_left hn]
    rw [hq]
    exact ⟨_, isLinearMode_stdMode (CellFreeNoiseIdx.dataSym k ⟨n, hn⟩)⟩
  have hpoly_tx : ∀ l : Fin L, IsPoly2Mode (fun ω ↦ net.dlDataTxVec m n ω l) := fun l ↦ by
    have htx : (fun ω ↦ net.dlDataTxVec m n ω l) =
        fun ω ↦ ((Real.sqrt net.snrData : ℝ) : ℂ) *
          ∑ k : Fin K, ((Real.sqrt (net.powerControl m k) : ℝ) : ℂ) *
            (net.dataSym k n ω * starRingEnd ℂ (net.channelEstUp m k ω l)) := by
      ext ω; rw [dlDataTxVec_apply]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    rw [htx]
    exact isPoly2Mode_const_mul _ (isPoly2Mode_sum Finset.univ fun k _ ↦
      isPoly2Mode_const_mul _ (IsPoly2Mode.quad (hlin_q k).choose_spec
        (net.isLinearMode_channelEstUp m k l).choose_spec))
  have hl_int : ∀ l ∈ (Finset.univ : Finset (Fin L)),
      Integrable (fun ω ↦ Complex.normSq (net.dlDataTxVec m n ω l)) P := fun l _ ↦ by
    have hre : (fun ω ↦ Complex.normSq (net.dlDataTxVec m n ω l)) =
        fun ω ↦ (net.dlDataTxVec m n ω l * starRingEnd ℂ (net.dlDataTxVec m n ω l)).re := by
      ext ω; rw [Complex.mul_conj, Complex.ofReal_re]
    rw [hre]
    exact ((hpoly_tx l).integrable_mul (hpoly_tx l).conj).re
  rw [integral_finsetSum Finset.univ hl_int]
  apply Complex.ofReal_injective
  push_cast
  have hl_val : ∀ l : Fin L,
      ((∫ ω, Complex.normSq (net.dlDataTxVec m n ω l) ∂P : ℝ) : ℂ) =
      ((net.snrData * ∑ k : Fin K, net.powerControl m k * net.estVarUp m k : ℝ) : ℂ) := fun l ↦ by
    rw [← cfInner_self_eq_integral_normSq]
    have htx : (fun ω ↦ net.dlDataTxVec m n ω l) =
        fun ω ↦ ((Real.sqrt net.snrData : ℝ) : ℂ) *
          ∑ k : Fin K, ((Real.sqrt (net.powerControl m k) : ℝ) : ℂ) *
            (net.dataSym k n ω * starRingEnd ℂ (net.channelEstUp m k ω l)) := by
      ext ω; rw [dlDataTxVec_apply]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    have hk_poly : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        IsPoly2Mode (fun ω ↦ ((Real.sqrt (net.powerControl m k) : ℝ) : ℂ) *
          (net.dataSym k n ω * starRingEnd ℂ (net.channelEstUp m k ω l))) := fun k _ ↦
      isPoly2Mode_const_mul _ (IsPoly2Mode.quad (hlin_q k).choose_spec
        (net.isLinearMode_channelEstUp m k l).choose_spec)
    rw [htx, cfInner_const_mul_left, cfInner_const_mul_right, Complex.conj_ofReal,
      cfInner_sum_left Finset.univ hk_poly (isPoly2Mode_sum Finset.univ hk_poly)]
    simp_rw [cfInner_sum_right Finset.univ (hk_poly _ (Finset.mem_univ _)) hk_poly,
      cfInner_const_mul_left, cfInner_const_mul_right, Complex.conj_ofReal]
    have hq_est_zero : ∀ k₁ k₂ : Fin K,
        cfInner (fun ω ↦ net.dataSym k₁ n ω) (fun ω ↦ net.channelEstUp m k₂ ω l) = 0 :=
      fun k₁ k₂ ↦ by
        let idx₁ : CellFreeNoiseIdx M L K τUp τDp τDd := CellFreeNoiseIdx.dataSym k₁ ⟨n, hn⟩
        have hq1 : (fun ω ↦ net.dataSym k₁ n ω) = stdMode idx₁ := by
          ext ω; rw [dataSym_def, dite_eq_left hn]
        have hsum_eq : (fun ω ↦ net.channelEstUp m k₂ ω l) =
            fun ω ↦ (net.mmseCoeffUp m k₂ : ℂ) *
              (((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ) *
                (∑ j : Fin K, pilotInner (net.pilotUp j) (net.pilotUp k₂) *
                  net.channelVecZero m j ω l) +
                ∑ t : Fin τUp, net.pilotUp k₂ t * net.ulNoiseMatrix m ω l t) := by
          ext ω
          rw [channelEstUp_apply, ulPilotProcessed_apply,
            congrFun (net.ulReceivePilot_mulVec_pilotUp m k₂ ω) l]
          congr 1; congr 1
          · rw [← mul_one (net.channelVecZero m k₂ ω l)]
            conv_lhs => lhs; rhs; rw [← net.pilotUp_norm_sq k₂]
            rw [← mul_add, Finset.add_sum_erase Finset.univ
              (fun j ↦ net.channelVecZero m j ω l * pilotInner (net.pilotUp j) (net.pilotUp k₂))
              (Finset.mem_univ k₂)]
            congr 1
            exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          · simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
        have hcz := IsPoly2Mode.linear (isLinearMode_stdMode idx₁)
        have hcj : ∀ j ∈ (Finset.univ : Finset (Fin K)),
            IsPoly2Mode (fun ω ↦ pilotInner (net.pilotUp j) (net.pilotUp k₂) *
              net.channelVecZero m j ω l) := fun j _ ↦
          isPoly2Mode_const_mul _ (IsPoly2Mode.linear
            (net.isLinearMode_channelVecZero m j l).choose_spec)
        have hct : ∀ t ∈ (Finset.univ : Finset (Fin τUp)),
            IsPoly2Mode (fun ω ↦ net.pilotUp k₂ t * net.ulNoiseMatrix m ω l t) := fun t _ ↦
          isPoly2Mode_const_mul _ (IsPoly2Mode.linear
            (net.isLinearMode_ulNoiseMatrix m l t).choose_spec)
        rw [hq1, hsum_eq, cfInner_const_mul_right,
          cfInner_add_right hcz (isPoly2Mode_const_mul _ (isPoly2Mode_sum Finset.univ hcj))
            (isPoly2Mode_sum Finset.univ hct),
          cfInner_const_mul_right, cfInner_sum_right Finset.univ hcz hcj,
          cfInner_sum_right Finset.univ hcz hct]
        have hs1 : (∑ j : Fin K, cfInner (stdMode idx₁)
            (fun ω ↦ pilotInner (net.pilotUp j) (net.pilotUp k₂) *
              net.channelVecZero m j ω l)) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [cfInner_const_mul_right, cfInner_def]
          have hz : (fun ω ↦ stdMode idx₁ ω *
              starRingEnd ℂ (net.channelVecZero m j ω l)) =
              fun ω ↦ ((Real.sqrt (net.largeScaleFading m j) : ℝ) : ℂ) *
                (stdMode idx₁ ω *
                  starRingEnd ℂ (stdMode (CellFreeNoiseIdx.initChannel m j l) ω)) := by
            ext ω
            simp only [channelVecZero_apply, smallScaleChannel_apply, map_mul, Complex.conj_ofReal]
            ring
          rw [hz, integral_const_mul, integral_stdMode_mul_conj]
          simp [idx₁]
        have hs2 : (∑ t : Fin τUp, cfInner (stdMode idx₁)
            (fun ω ↦ net.pilotUp k₂ t * net.ulNoiseMatrix m ω l t)) = 0 := by
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          rw [cfInner_const_mul_right, cfInner_def]
          simp [idx₁, ulNoiseMatrix_apply, integral_stdMode_mul_conj]
        rw [hs1, hs2, mul_zero, add_zero, mul_zero]
    have hq_qq : ∀ k₁ k₂ : Fin K,
        cfInner (fun ω ↦ net.dataSym k₁ n ω) (fun ω ↦ net.dataSym k₂ n ω) =
          if k₂ = k₁ then 1 else 0 := fun k₁ k₂ ↦ by
      rw [cfInner_def]
      have h1 : (fun ω ↦ net.dataSym k₁ n ω * starRingEnd ℂ (net.dataSym k₂ n ω)) =
          fun ω ↦ stdMode (CellFreeNoiseIdx.dataSym k₁ ⟨n, hn⟩) ω *
            starRingEnd ℂ (stdMode (CellFreeNoiseIdx.dataSym k₂ ⟨n, hn⟩) ω) := by
        ext ω; simp [dataSym_def, hn]
      rw [h1, integral_stdMode_mul_conj]
      by_cases hk : k₂ = k₁
      · subst hk; simp
      · have hne : (CellFreeNoiseIdx.dataSym k₁ ⟨n, hn⟩ :
            CellFreeNoiseIdx M L K τUp τDp τDd) ≠ CellFreeNoiseIdx.dataSym k₂ ⟨n, hn⟩ :=
          fun h ↦ hk (CellFreeNoiseIdx.dataSym.inj h).1.symm
        simp [hk, hne]
    have hterm : ∀ k₁ k₂ : Fin K,
        cfInner
          (fun ω ↦ net.dataSym k₁ n ω * starRingEnd ℂ (net.channelEstUp m k₁ ω l))
          (fun ω ↦ net.dataSym k₂ n ω * starRingEnd ℂ (net.channelEstUp m k₂ ω l)) =
        if k₂ = k₁ then (net.estVarUp m k₁ : ℂ) else 0 := fun k₁ k₂ ↦ by
      rw [(hlin_q k₁).choose_spec.cfInner_quad_quad
        (net.isLinearMode_channelEstUp m k₁ l).choose_spec
        (hlin_q k₂).choose_spec
        (net.isLinearMode_channelEstUp m k₂ l).choose_spec,
        hq_est_zero k₁ k₁, zero_mul, zero_add, hq_qq k₁ k₂]
      by_cases hk : k₂ = k₁
      · subst hk
        rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, cfInner_def,
          net.integral_channelEstUp_mul_conj_self, ite_eq_left ⟨rfl, rfl⟩, Complex.conj_ofReal]
      · simp [hk]
    simp_rw [hterm]
    have hsq_Ed : ((Real.sqrt net.snrData : ℝ) : ℂ) * ((Real.sqrt net.snrData : ℝ) : ℂ) =
        (net.snrData : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt net.snrData_pos.le]
    rw [← mul_assoc ((Real.sqrt net.snrData : ℝ) : ℂ), hsq_Ed]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← mul_assoc ((Real.sqrt (net.powerControl m k₁) : ℝ) : ℂ),
      ← Complex.ofReal_mul, Real.mul_self_sqrt (net.powerControl_nonneg m k₁)]
  simp_rw [hl_val, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Section II-C (line 579 of `arXiv:2209.02777v1`): under the per-AP power constraint
`∑_k η_{mk} γ_{mk} ≤ 1 / L`, the expected MR-precoded downlink data power of AP `m` satisfies
`𝔼[‖x_m[n]‖^2] ≤ E_d`. -/
theorem integral_dlDataTxVec_normSq_le {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) {n : ℕ}
    (hn : n < τUp + τDp + τDd) :
    ∫ ω, ∑ l : Fin L, Complex.normSq (net.dlDataTxVec m n ω l)
      ∂(cellFreeMeasure M L K τUp τDp τDd) ≤ net.snrData := by
  rw [net.integral_dlDataTxVec_normSq m hn]
  have hsum_eq : (∑ k : Fin K, (L : ℝ) * net.powerControl m k * net.estVarUp m k) =
      (L : ℝ) * ∑ k : Fin K, net.powerControl m k * net.estVarUp m k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_eq]
  by_cases hL : L = 0
  · subst hL; simp [net.snrData_pos.le]
  · have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    have hpc : ∑ k : Fin K, net.powerControl m k * net.estVarUp m k ≤ 1 / (L : ℝ) := by
      simpa [estVarUp_def] using net.powerControl_le m
    have hle1 : (L : ℝ) * ∑ k : Fin K, net.powerControl m k * net.estVarUp m k ≤ 1 := by
      calc (L : ℝ) * ∑ k : Fin K, net.powerControl m k * net.estVarUp m k
          ≤ (L : ℝ) * (1 / (L : ℝ)) := mul_le_mul_of_nonneg_left hpc hL_pos.le
        _ = 1 := mul_one_div_cancel hL_pos.ne'
    calc net.snrData * ((L : ℝ) * ∑ k : Fin K, net.powerControl m k * net.estVarUp m k)
        ≤ net.snrData * 1 := mul_le_mul_of_nonneg_left hle1 net.snrData_pos.le
      _ = net.snrData := mul_one _

end CellFreeNetwork

end Papers.arxiv_2209_02777
