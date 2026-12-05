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

public import Papers.arxiv_2209_02777.CellularNetwork

/-!
# Downlink Training, Estimation, and Interference Moments in Cellular Massive MIMO

This module proves the first- and second-moment identities for the effective channels, downlink
pilot observation, downlink MMSE channel estimate, estimation error, and aged effective channels
in multi-cell massive MIMO under pilot reuse one from Section IV and Appendix B of
Anand–Murthy–Chopra (`arXiv:2209.02777v1`).

## Main declarations

- **Effective channel & variance identities**:
  `CellularNetwork.integral_cellularEffChannel`,
  `CellularNetwork.toCellFreeNetwork_effChannelVar`.
- **Downlink pilot & MMSE moments (Appendix B)**:
  `CellularNetwork.integral_cellularDlPilotProcessed`,
  `CellularNetwork.integral_cellularEffChannelEst`,
  `CellularNetwork.integral_cellularEffChannelErr`,
  `CellularNetwork.integral_normSq_cellularEffChannelEst`,
  `CellularNetwork.integral_cellularEffChannelErr_mul_conj_effChannelEst`,
  `CellularNetwork.integral_normSq_cellularEffChannelErr`.
- **Aged downlink data & innovation second moments (Appendix B)**:
  `CellularNetwork.integral_normSq_cellularEffChannelAt`,
  `CellularNetwork.integral_normSq_cellularAgingInnovEff`.

## Source correspondence

- `main.tex`:
  - Section IV & Appendix B: closed-form cellular downlink pilot, estimation,
    inter-cell / intra-cell interference, and channel-aging innovation moments.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal Nat Real

namespace Papers.arxiv_2209_02777

namespace CellularNetwork

/-! ### 1. Effective Channel Mean and Single-Cell Variance Correspondence -/

/-- Mean of the effective cellular downlink channel `d_{lki'}^{l'}` under pilot reuse one:
`𝔼[d_{lki'}^{l'}] = M_c √(η_{l'k}) γ_{l'k}^{l'} (β_{lk}^{l'} / β_{l'k}^{l'})` if `i' = k`, and `0`
otherwise. -/
theorem integral_cellularEffChannel {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd)
    (l l' : Fin Lc) (k i' : Fin Kc) :
    ∫ ω, cnet.cellularEffChannel l k l' i' ω ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) =
      if i' = k then
        (((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
          (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k) : ℝ) : ℂ)
      else 0 := by
  let cf := cnet.toCellFreeNetwork
  let u := finProdFinEquiv (l, k)
  let u' := finProdFinEquiv (l', i')
  have hfun : cnet.cellularEffChannel l k l' i' = cf.effChannel u u' :=
    funext fun ω ↦ (cnet.toCellFreeNetwork_effChannel l k l' i' ω).symm
  rw [cellularMeasure_def, hfun, cf.integral_effChannel u u']
  have hp : pilotInner (cf.pilotUp u') (cf.pilotUp u) = if i' = k then 1 else 0 := by
    simp only [cf, u, u', toCellFreeNetwork_pilotUp, cnet.pilotUp_orthonormal i' k]
  by_cases hik : i' = k
  · subst hik
    rw [ite_eq_left rfl, hp, ite_eq_left rfl, mul_one]
    congr 1
    have hterm : ∀ j : Fin Lc,
        (Mc : ℝ) * Real.sqrt (cf.powerControl j u') * cf.estVarUp j u' *
          (cf.largeScaleFading j u / cf.largeScaleFading j u') =
          if j = l' then
            (Mc : ℝ) * Real.sqrt (cnet.powerControl l' i') * cnet.estVarUp l' l' i' *
              (cnet.largeScaleFading l' l i' / cnet.largeScaleFading l' l' i')
          else 0 := fun j ↦ by
      by_cases hjl : j = l'
      · subst hjl
        rw [ite_eq_left rfl, cnet.toCellFreeNetwork_estVarUp]
        simp only [cf, u, u', toCellFreeNetwork_powerControl, toCellFreeNetwork_largeScaleFading,
          ite_true]
      · simp only [cf, u, u', toCellFreeNetwork_powerControl, hjl, ite_false, Real.sqrt_zero,
          mul_zero, zero_mul]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [ite_eq_right hik, hp, ite_eq_right hik, mul_zero]

/-- Single-cell specialization of `effChannelVar`:
`cf.effChannelVar (l, k) (l', i') = M_c η_{l'i'} γ_{l'i'}^{l'} β_{lk}^{l'}`. -/
theorem toCellFreeNetwork_effChannelVar {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l l' : Fin Lc) (k i' : Fin Kc) :
    cnet.toCellFreeNetwork.effChannelVar (finProdFinEquiv (l, k)) (finProdFinEquiv (l', i')) =
      (Mc : ℝ) * cnet.powerControl l' i' * cnet.estVarUp l' l' i' *
        cnet.largeScaleFading l' l k := by
  rw [CellFreeNetwork.effChannelVar_def]
  have hterm : ∀ j : Fin Lc,
      (Mc : ℝ) * cnet.toCellFreeNetwork.powerControl j (finProdFinEquiv (l', i')) *
        cnet.toCellFreeNetwork.estVarUp j (finProdFinEquiv (l', i')) *
        cnet.toCellFreeNetwork.largeScaleFading j (finProdFinEquiv (l, k)) =
        if j = l' then
          (Mc : ℝ) * cnet.powerControl l' i' * cnet.estVarUp l' l' i' *
            cnet.largeScaleFading l' l k
        else 0 := fun j ↦ by
    by_cases hjl : j = l'
    · subst hjl
      rw [ite_eq_left rfl, cnet.toCellFreeNetwork_estVarUp]
      simp only [toCellFreeNetwork_powerControl, toCellFreeNetwork_largeScaleFading, ite_true]
    · rw [ite_eq_right hjl]
      simp only [toCellFreeNetwork_powerControl, hjl, ite_false, mul_zero, zero_mul]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma cfInner_toCellFree_effChannel_mul_conj {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l l₁ l₂ : Fin Lc) (k : Fin Kc) :
    let cf := cnet.toCellFreeNetwork
    let u := finProdFinEquiv (l, k)
    let u₁ := finProdFinEquiv (l₁, k)
    let u₂ := finProdFinEquiv (l₂, k)
    cfInner (cf.effChannel u u₁) (cf.effChannel u u₂) =
      (∫ ω, cf.effChannel u u₁ ω ∂(cellFreeMeasure Lc Mc (Lc * Kc) τUp τDp τDd)) *
        starRingEnd ℂ
          (∫ ω, cf.effChannel u u₂ ω ∂(cellFreeMeasure Lc Mc (Lc * Kc) τUp τDp τDd)) +
      if l₁ = l₂ then ((cf.effChannelVar u u₁ : ℝ) : ℂ) else 0 := by
  intro cf u u₁ u₂
  by_cases h12 : l₁ = l₂
  · subst h12
    rw [ite_eq_left rfl, cfInner_self_eq_integral_normSq, cf.integral_normSq_effChannel u u₁,
      add_comm]
    push_cast
    rw [Complex.mul_conj]
  · rw [ite_eq_right h12, add_zero, cfInner_def, cf.integral_effChannel_mul_conj u u₁ u₂]
    have hzero : (∑ j : Fin Lc, ((Mc : ℝ) * Real.sqrt (cf.powerControl j u₁) *
        Real.sqrt (cf.powerControl j u₂) * cf.largeScaleFading j u : ℂ) *
        starRingEnd ℂ (cf.mmseCoeffUp j u₁ * cf.mmseCoeffUp j u₂ *
          (((τUp * cf.snrUp : ℝ) : ℂ) *
            (∑ j' : Fin (Lc * Kc), (cf.largeScaleFading j j' : ℂ) *
              pilotInner (cf.pilotUp j') (cf.pilotUp u₁) *
              pilotInner (cf.pilotUp u₂) (cf.pilotUp j')) +
            pilotInner (cf.pilotUp u₂) (cf.pilotUp u₁)))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hpc : Real.sqrt (cf.powerControl j u₁) * Real.sqrt (cf.powerControl j u₂) = 0 := by
        by_cases hj1 : j = l₁
        · subst hj1
          have hj2 : j ≠ l₂ := h12
          simp [cf, u₂, hj2]
        · simp [cf, u₁, hj1]
      have hpc' : ((Mc : ℝ) * Real.sqrt (cf.powerControl j u₁) *
          Real.sqrt (cf.powerControl j u₂) * cf.largeScaleFading j u : ℂ) = 0 := by
        have hr : (Mc : ℝ) * Real.sqrt (cf.powerControl j u₁) *
            Real.sqrt (cf.powerControl j u₂) * cf.largeScaleFading j u = 0 := by
          calc (Mc : ℝ) * Real.sqrt (cf.powerControl j u₁) *
                Real.sqrt (cf.powerControl j u₂) * cf.largeScaleFading j u
              = (Mc : ℝ) * (Real.sqrt (cf.powerControl j u₁) *
                  Real.sqrt (cf.powerControl j u₂)) * cf.largeScaleFading j u := by ring
            _ = 0 := by rw [hpc, mul_zero, zero_mul]
        exact_mod_cast hr
      rw [hpc', zero_mul]
    rw [hzero, add_zero]

/-! ### 2. Downlink Pilot Observation and MMSE Estimation Moments (Appendix B) -/

private lemma toCellFreeNetwork_dlPilotProcessed_sum {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    let cf := cnet.toCellFreeNetwork
    let u := finProdFinEquiv (l, k)
    cf.dlPilotProcessed u =
      fun ω ↦
        ((Real.sqrt (τDp * cnet.snrDp) : ℝ) : ℂ) *
          (∑ l' : Fin Lc, cf.effChannel u (finProdFinEquiv (l', k)) ω) +
        ∑ t : Fin τDp, cf.pilotDp u t * cf.dlNoiseVec u ω t := by
  intro cf u
  rw [cf.dlPilotProcessed_eq_sum u]
  ext ω
  congr 2
  rw [sum_fin_mul_eq_double_sum]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  have hterm : ∀ i' : Fin Kc,
      pilotInner (cf.pilotDp (finProdFinEquiv (l', i'))) (cf.pilotDp u) *
        cf.effChannel u (finProdFinEquiv (l', i')) ω =
        if i' = k then cf.effChannel u (finProdFinEquiv (l', k)) ω else 0 := fun i' ↦ by
    have hp : pilotInner (cf.pilotDp (finProdFinEquiv (l', i'))) (cf.pilotDp u) =
        if i' = k then 1 else 0 := by
      simpa [cf, u] using cnet.pilotDp_orthonormal i' k
    rw [hp]
    split_ifs with hik
    · subst hik; rw [one_mul]
    · rw [zero_mul]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma isPoly2Mode_cellularDlPilotProcessed {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    IsPoly2Mode (cnet.cellularDlPilotProcessed l k) := by
  have hfun : cnet.cellularDlPilotProcessed l k =
      cnet.toCellFreeNetwork.dlPilotProcessed (finProdFinEquiv (l, k)) :=
    funext fun ω ↦ (cnet.toCellFreeNetwork_dlPilotProcessed l k ω).symm
  rw [hfun]
  exact cnet.toCellFreeNetwork.isPoly2Mode_dlPilotProcessed _

private lemma isPoly2Mode_cellularEffChannelEst {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    IsPoly2Mode (cnet.cellularEffChannelEst l k) := by
  have heq : cnet.cellularEffChannelEst l k =
      fun ω ↦ (((Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k : ℝ) : ℂ) +
        ((Real.sqrt (τDp * cnet.snrDp) *
          ((Mc : ℝ) * cnet.powerControl l k * cnet.estVarUp l l k * cnet.largeScaleFading l l k) /
          (1 + τDp * cnet.snrDp * ∑ l' : Fin Lc,
            (Mc : ℝ) * cnet.powerControl l' k * cnet.estVarUp l' l' k *
              cnet.largeScaleFading l' l k) : ℝ) : ℂ) *
          (cnet.cellularDlPilotProcessed l k ω -
            ((Real.sqrt (τDp * cnet.snrDp) * ∑ l' : Fin Lc,
              (Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
                (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k) : ℝ) : ℂ)) :=
    funext (cnet.cellularEffChannelEst_def l k)
  rw [heq]
  exact IsPoly2Mode.add (IsPoly2Mode.const _)
    (isPoly2Mode_const_mul _
      (isPoly2Mode_sub (cnet.isPoly2Mode_cellularDlPilotProcessed l k) (IsPoly2Mode.const _)))

private lemma isPoly2Mode_cellularEffChannel_self {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    IsPoly2Mode (cnet.cellularEffChannel l k l k) := by
  have hfun : cnet.cellularEffChannel l k l k =
      cnet.toCellFreeNetwork.effChannel (finProdFinEquiv (l, k)) (finProdFinEquiv (l, k)) :=
    funext fun ω ↦ (cnet.toCellFreeNetwork_effChannel l k l k ω).symm
  rw [hfun]
  exact cnet.toCellFreeNetwork.isPoly2Mode_effChannel _ _

/-- Mean of the correlated downlink pilot observation `\breve{y}_{dp, lk}` in multi-cell
mMIMO under pilot reuse one (Appendix B):
`𝔼[\breve{y}_{dp, lk}] = √(τ_dp E_dp) ∑_{l'} M_c √(η_{l'k}) γ_{l'k}^{l'}`
`· (β_{lk}^{l'} / β_{l'k}^{l'})`. -/
@[simp]
theorem integral_cellularDlPilotProcessed {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    ∫ ω, cnet.cellularDlPilotProcessed l k ω ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) =
      ((Real.sqrt (τDp * cnet.snrDp) * ∑ l' : Fin Lc,
        (Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
          (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k) : ℝ) : ℂ) := by
  let cf := cnet.toCellFreeNetwork
  let u := finProdFinEquiv (l, k)
  have hfun : cnet.cellularDlPilotProcessed l k = cf.dlPilotProcessed u :=
    funext fun ω ↦ (cnet.toCellFreeNetwork_dlPilotProcessed l k ω).symm
  rw [cellularMeasure_def, hfun, cnet.toCellFreeNetwork_dlPilotProcessed_sum l k]
  have hsig_int : Integrable (fun ω ↦ ∑ l' : Fin Lc, cf.effChannel u (finProdFinEquiv (l', k)) ω)
      (cellFreeMeasure Lc Mc (Lc * Kc) τUp τDp τDd) :=
    (isPoly2Mode_sum Finset.univ fun l' _ ↦
      cf.isPoly2Mode_effChannel u (finProdFinEquiv (l', k))).integrable
  have hnoi_int : Integrable (fun ω ↦ ∑ t : Fin τDp, cf.pilotDp u t * cf.dlNoiseVec u ω t)
      (cellFreeMeasure Lc Mc (Lc * Kc) τUp τDp τDd) :=
    (isPoly2Mode_sum Finset.univ fun t _ ↦
      isPoly2Mode_const_mul _ (cf.isPoly2Mode_dlNoiseVec u t)).integrable
  rw [integral_add (hsig_int.const_mul _) hnoi_int, integral_const_mul,
    integral_finsetSum Finset.univ fun l' _ ↦
      (cf.isPoly2Mode_effChannel u (finProdFinEquiv (l', k))).integrable,
    integral_finsetSum Finset.univ fun t _ ↦
      (isPoly2Mode_const_mul _ (cf.isPoly2Mode_dlNoiseVec u t)).integrable]
  simp_rw [integral_const_mul, cf.integral_dlNoiseVec, mul_zero, Finset.sum_const_zero, add_zero]
  have hterm : ∀ l' : Fin Lc,
      ∫ ω, cf.effChannel u (finProdFinEquiv (l', k)) ω
        ∂(cellFreeMeasure Lc Mc (Lc * Kc) τUp τDp τDd) =
        (((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
          (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k) : ℝ) : ℂ) :=
    fun l' ↦ by
      have h1 : cf.effChannel u (finProdFinEquiv (l', k)) = cnet.cellularEffChannel l k l' k :=
        funext fun ω ↦ cnet.toCellFreeNetwork_effChannel l k l' k ω
      rw [h1, ← cellularMeasure_def, cnet.integral_cellularEffChannel l l' k k, ite_eq_left rfl]
  simp_rw [hterm]
  push_cast
  rfl

/-- Unbiasedness of the multi-cell downlink MMSE channel estimate `d̂_{lkk}^l` (Appendix B):
`𝔼[d̂_{lkk}^l] = M_c √(η_{lk}) γ_{lk}^l`. -/
@[simp]
theorem integral_cellularEffChannelEst {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    ∫ ω, cnet.cellularEffChannelEst l k ω ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) =
      (((Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k : ℝ) : ℂ) := by
  have hpoly := cnet.isPoly2Mode_cellularDlPilotProcessed l k
  have heq : cnet.cellularEffChannelEst l k =
      fun ω ↦ (((Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k : ℝ) : ℂ) +
        ((Real.sqrt (τDp * cnet.snrDp) *
          ((Mc : ℝ) * cnet.powerControl l k * cnet.estVarUp l l k * cnet.largeScaleFading l l k) /
          (1 + τDp * cnet.snrDp * ∑ l' : Fin Lc,
            (Mc : ℝ) * cnet.powerControl l' k * cnet.estVarUp l' l' k *
              cnet.largeScaleFading l' l k) : ℝ) : ℂ) *
          (cnet.cellularDlPilotProcessed l k ω -
            ((Real.sqrt (τDp * cnet.snrDp) * ∑ l' : Fin Lc,
              (Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
                (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k) : ℝ) : ℂ)) :=
    funext (cnet.cellularEffChannelEst_def l k)
  have hsub_int : Integrable (fun ω ↦ cnet.cellularDlPilotProcessed l k ω -
      ((Real.sqrt (τDp * cnet.snrDp) * ∑ l' : Fin Lc,
        (Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
          (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k) : ℝ) : ℂ))
      (cellFreeMeasure Lc Mc (Lc * Kc) τUp τDp τDd) :=
    hpoly.integrable.sub (integrable_const _)
  rw [heq, cellularMeasure_def,
    integral_add (integrable_const _) (hsub_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_sub hpoly.integrable (integrable_const _), integral_const, probReal_univ,
    one_smul, ← cellularMeasure_def, cnet.integral_cellularDlPilotProcessed l k,
    sub_self, mul_zero, add_zero]

/-- Downlink channel estimation error `d̃_{lkk}^l` has zero mean: `𝔼[d̃_{lkk}^l] = 0`. -/
@[simp]
theorem integral_cellularEffChannelErr {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    ∫ ω, cnet.cellularEffChannelErr l k ω ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) = 0 := by
  have h1 : cnet.cellularEffChannelErr l k =
      fun ω ↦ cnet.cellularEffChannel l k l k ω - cnet.cellularEffChannelEst l k ω :=
    funext (cnet.cellularEffChannelErr_def l k)
  rw [h1, cellularMeasure_def,
    integral_sub (cnet.isPoly2Mode_cellularEffChannel_self l k).integrable
      (cnet.isPoly2Mode_cellularEffChannelEst l k).integrable,
    ← cellularMeasure_def, cnet.integral_cellularEffChannel l l k k, ite_eq_left rfl,
    div_self (cnet.largeScaleFading_pos l l k).ne', mul_one,
    cnet.integral_cellularEffChannelEst l k, sub_self]

private def cellMeanDes {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) : ℝ :=
  (Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k

private def cellSigVar {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) : ℝ :=
  (Mc : ℝ) * cnet.powerControl l k * cnet.estVarUp l l k * cnet.largeScaleFading l l k

private def cellPilotScale {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) : ℝ :=
  Real.sqrt (τDp * cnet.snrDp)

private def cellPilotMean {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) : ℝ :=
  cnet.cellPilotScale * ∑ l' : Fin Lc,
    (Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
      (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)

private def cellPilotDen {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) : ℝ :=
  1 + τDp * cnet.snrDp * ∑ l' : Fin Lc,
    (Mc : ℝ) * cnet.powerControl l' k * cnet.estVarUp l' l' k * cnet.largeScaleFading l' l k

private def cellPilotGain {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) : ℝ :=
  cnet.cellPilotScale * cnet.cellSigVar l k / cnet.cellPilotDen l k

private lemma cellPilotScale_sq {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) :
    cnet.cellPilotScale * cnet.cellPilotScale = τDp * cnet.snrDp :=
  Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg τDp) cnet.snrDp_pos.le)

private lemma dlPilotDenominator_pos {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    0 < cnet.cellPilotDen l k := by
  have hsum : 0 ≤ ∑ l' : Fin Lc, (Mc : ℝ) * cnet.powerControl l' k * cnet.estVarUp l' l' k *
      cnet.largeScaleFading l' l k :=
    Finset.sum_nonneg fun l' _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg Mc) (cnet.powerControl_nonneg l' k))
        (cnet.estVarUp_nonneg l' l' k)) (cnet.largeScaleFading_pos l' l k).le
  have hprod : 0 ≤ (τDp : ℝ) * cnet.snrDp * ∑ l' : Fin Lc,
      (Mc : ℝ) * cnet.powerControl l' k * cnet.estVarUp l' l' k *
        cnet.largeScaleFading l' l k :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg τDp) cnet.snrDp_pos.le) hsum
  dsimp [cellPilotDen]
  linarith

private lemma cellularEffChannelEst_eq_affine {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    cnet.cellularEffChannelEst l k =
      fun ω ↦ (((cnet.cellMeanDes l k -
        cnet.cellPilotGain l k * cnet.cellPilotMean l k : ℝ) : ℂ) * (1 : ℂ)) +
        (cnet.cellPilotGain l k : ℂ) *
          cnet.toCellFreeNetwork.dlPilotProcessed (finProdFinEquiv (l, k)) ω := by
  ext ω
  rw [cellularEffChannelEst_def, ← cnet.toCellFreeNetwork_dlPilotProcessed l k ω]
  change (cnet.cellMeanDes l k : ℂ) + (cnet.cellPilotGain l k : ℂ) *
    (cnet.toCellFreeNetwork.dlPilotProcessed (finProdFinEquiv (l, k)) ω -
      (cnet.cellPilotMean l k : ℂ)) = _
  push_cast
  ring

private lemma cellular_dlPilotProcessed_moments {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    cfInner (fun _ : CellFreeSampleSpace Lc Mc (Lc * Kc) τUp τDp τDd ↦ (1 : ℂ))
        (cnet.toCellFreeNetwork.dlPilotProcessed (finProdFinEquiv (l, k))) =
        (cnet.cellPilotMean l k : ℂ) ∧
      cfInner (cnet.toCellFreeNetwork.effChannel (finProdFinEquiv (l, k))
          (finProdFinEquiv (l, k)))
        (cnet.toCellFreeNetwork.dlPilotProcessed (finProdFinEquiv (l, k))) =
        ((cnet.cellPilotScale * cnet.cellSigVar l k +
          cnet.cellMeanDes l k * cnet.cellPilotMean l k : ℝ) : ℂ) ∧
      cfInner (cnet.toCellFreeNetwork.dlPilotProcessed (finProdFinEquiv (l, k)))
        (cnet.toCellFreeNetwork.dlPilotProcessed (finProdFinEquiv (l, k))) =
        (((cnet.cellPilotMean l k) ^ 2 + cnet.cellPilotDen l k : ℝ) : ℂ) := by
  let cf := cnet.toCellFreeNetwork
  let u := finProdFinEquiv (l, k)
  let μCell : Fin Lc → ℝ := fun l' ↦
    (Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
      (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)
  have hmY_eq : cnet.cellPilotMean l k = cnet.cellPilotScale * ∑ l' : Fin Lc, μCell l' := rfl
  have hm0_eq : μCell l = cnet.cellMeanDes l k := by
    simp only [μCell, cellMeanDes, div_self (cnet.largeScaleFading_pos l l k).ne', mul_one]
  have hs0_eq : cf.effChannelVar u u = cnet.cellSigVar l k :=
    cnet.toCellFreeNetwork_effChannelVar l l k k
  have hd0_eq : cnet.cellPilotDen l k =
      1 + cnet.cellPilotScale * cnet.cellPilotScale *
        ∑ l' : Fin Lc, cf.effChannelVar u (finProdFinEquiv (l', k)) := by
    simp only [cellPilotDen, cf, u, cnet.cellPilotScale_sq, cnet.toCellFreeNetwork_effChannelVar]
  have heff_mean : ∀ l' : Fin Lc,
      ∫ ω, cf.effChannel u (finProdFinEquiv (l', k)) ω
        ∂(cellFreeMeasure Lc Mc (Lc * Kc) τUp τDp τDd) = (μCell l' : ℂ) := fun l' ↦ by
    have hfun : cf.effChannel u (finProdFinEquiv (l', k)) = cnet.cellularEffChannel l k l' k :=
      funext fun ω ↦ cnet.toCellFreeNetwork_effChannel l k l' k ω
    rw [hfun, ← cellularMeasure_def, cnet.integral_cellularEffChannel l l' k k, ite_eq_left rfl]
  have h1 : cfInner (fun _ : CellFreeSampleSpace Lc Mc (Lc * Kc) τUp τDp τDd ↦ (1 : ℂ))
      (cf.dlPilotProcessed u) = (cnet.cellPilotMean l k : ℂ) := by
    have hfun : cf.dlPilotProcessed u = cnet.cellularDlPilotProcessed l k :=
      funext fun ω ↦ cnet.toCellFreeNetwork_dlPilotProcessed l k ω
    rw [cfInner_def]
    simp only [one_mul, integral_conj, hfun, ← cellularMeasure_def,
      cnet.integral_cellularDlPilotProcessed l k, Complex.conj_ofReal]
    rfl
  have hsig : ∀ l' ∈ (Finset.univ : Finset (Fin Lc)),
      IsPoly2Mode (cf.effChannel u (finProdFinEquiv (l', k))) := fun l' _ ↦
    cf.isPoly2Mode_effChannel u (finProdFinEquiv (l', k))
  have hnoi : ∀ t ∈ (Finset.univ : Finset (Fin τDp)),
      IsPoly2Mode (fun ω ↦ cf.pilotDp u t * cf.dlNoiseVec u ω t) := fun t _ ↦
    isPoly2Mode_const_mul _ (cf.isPoly2Mode_dlNoiseVec u t)
  have hS : IsPoly2Mode (fun ω ↦ ∑ l' : Fin Lc, cf.effChannel u (finProdFinEquiv (l', k)) ω) :=
    isPoly2Mode_sum Finset.univ hsig
  have hN : IsPoly2Mode (fun ω ↦ ∑ t : Fin τDp, cf.pilotDp u t * cf.dlNoiseVec u ω t) :=
    isPoly2Mode_sum Finset.univ hnoi
  have h2 : cfInner (cf.effChannel u u) (cf.dlPilotProcessed u) =
      ((cnet.cellPilotScale * cnet.cellSigVar l k +
        cnet.cellMeanDes l k * cnet.cellPilotMean l k : ℝ) : ℂ) := by
    change cfInner (cf.effChannel u u) (cnet.toCellFreeNetwork.dlPilotProcessed u) = _
    rw [cnet.toCellFreeNetwork_dlPilotProcessed_sum l k,
      cfInner_add_right (cf.isPoly2Mode_effChannel u u) (isPoly2Mode_const_mul _ hS) hN,
      cfInner_const_mul_right, cfInner_sum_right Finset.univ (cf.isPoly2Mode_effChannel u u) hsig,
      cfInner_sum_right Finset.univ (cf.isPoly2Mode_effChannel u u) hnoi, Complex.conj_ofReal]
    have hn0 : (∑ t : Fin τDp, cfInner (cf.effChannel u u)
        (fun ω ↦ cf.pilotDp u t * cf.dlNoiseVec u ω t)) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [cfInner_const_mul_right, cfInner_def, cf.integral_effChannel_mul_conj_dlNoiseVec,
        mul_zero]
    rw [hn0, add_zero]
    have hinner : ∀ l' : Fin Lc,
        cfInner (cf.effChannel u u) (cf.effChannel u (finProdFinEquiv (l', k))) =
          (cnet.cellMeanDes l k : ℂ) * (μCell l' : ℂ) +
            if l = l' then (cnet.cellSigVar l k : ℂ) else 0 := fun l' ↦ by
      rw [cnet.cfInner_toCellFree_effChannel_mul_conj l l l' k, heff_mean l, heff_mean l',
        Complex.conj_ofReal, hm0_eq, hs0_eq]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum]
    push_cast
    rw [hmY_eq]
    dsimp [cellPilotScale]
    push_cast
    ring
  have h3 : cfInner (cf.dlPilotProcessed u) (cf.dlPilotProcessed u) =
      (((cnet.cellPilotMean l k) ^ 2 + cnet.cellPilotDen l k : ℝ) : ℂ) := by
    change cfInner (cnet.toCellFreeNetwork.dlPilotProcessed u)
        (cnet.toCellFreeNetwork.dlPilotProcessed u) = _
    rw [cnet.toCellFreeNetwork_dlPilotProcessed_sum l k,
      cfInner_add_left (isPoly2Mode_const_mul _ hS) hN
        (IsPoly2Mode.add (isPoly2Mode_const_mul _ hS) hN),
      cfInner_add_right (isPoly2Mode_const_mul _ hS) (isPoly2Mode_const_mul _ hS) hN,
      cfInner_add_right hN (isPoly2Mode_const_mul _ hS) hN]
    have hcross : cfInner
        (fun ω ↦ ((Real.sqrt (τDp * cnet.snrDp) : ℝ) : ℂ) *
          ∑ l' : Fin Lc, cf.effChannel u (finProdFinEquiv (l', k)) ω)
        (fun ω ↦ ∑ t : Fin τDp, cf.pilotDp u t * cf.dlNoiseVec u ω t) = 0 := by
      rw [cfInner_const_mul_left, cfInner_sum_left Finset.univ hsig hN]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l' _ ↦ ?_)
      rw [cfInner_sum_right Finset.univ (cf.isPoly2Mode_effChannel u (finProdFinEquiv (l', k)))
        hnoi]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [cfInner_const_mul_right, cfInner_def, cf.integral_effChannel_mul_conj_dlNoiseVec,
        mul_zero]
    have hcross' : cfInner
        (fun ω ↦ ∑ t : Fin τDp, cf.pilotDp u t * cf.dlNoiseVec u ω t)
        (fun ω ↦ ((Real.sqrt (τDp * cnet.snrDp) : ℝ) : ℂ) *
          ∑ l' : Fin Lc, cf.effChannel u (finProdFinEquiv (l', k)) ω) = 0 := by
      rw [cfInner_conj_symm, hcross, map_zero]
    have hNN : cfInner
        (fun ω ↦ ∑ t : Fin τDp, cf.pilotDp u t * cf.dlNoiseVec u ω t)
        (fun ω ↦ ∑ t' : Fin τDp, cf.pilotDp u t' * cf.dlNoiseVec u ω t') = 1 := by
      rw [cfInner_sum_left Finset.univ hnoi hN]
      simp_rw [cfInner_sum_right Finset.univ (hnoi _ (Finset.mem_univ _)) hnoi,
        cfInner_const_mul_left, cfInner_const_mul_right, cfInner_def,
        cf.integral_dlNoiseVec_mul_conj]
      simp only [true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
      simp_rw [mul_comm (cf.pilotDp u _)]
      rw [← pilotInner_def, cf.pilotDp_norm_sq u]
    have hSS : cfInner
        (fun ω ↦ ∑ l₁ : Fin Lc, cf.effChannel u (finProdFinEquiv (l₁, k)) ω)
        (fun ω ↦ ∑ l₂ : Fin Lc, cf.effChannel u (finProdFinEquiv (l₂, k)) ω) =
        (((∑ l' : Fin Lc, μCell l') ^ 2 +
          ∑ l' : Fin Lc, cf.effChannelVar u (finProdFinEquiv (l', k)) : ℝ) : ℂ) := by
      rw [cfInner_sum_left Finset.univ hsig hS]
      have hpair : ∀ l₁ l₂ : Fin Lc,
          cfInner (cf.effChannel u (finProdFinEquiv (l₁, k)))
            (cf.effChannel u (finProdFinEquiv (l₂, k))) =
            (μCell l₁ : ℂ) * (μCell l₂ : ℂ) +
              if l₁ = l₂ then ((cf.effChannelVar u (finProdFinEquiv (l₁, k)) : ℝ) : ℂ) else 0 :=
        fun l₁ l₂ ↦ by
          rw [cnet.cfInner_toCellFree_effChannel_mul_conj l l₁ l₂ k, heff_mean l₁, heff_mean l₂,
            Complex.conj_ofReal]
      simp_rw [cfInner_sum_right Finset.univ (hsig _ (Finset.mem_univ _)) hsig, hpair,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum,
        ← Finset.sum_mul]
      push_cast
      ring
    rw [hcross, hcross', add_zero, zero_add, hNN, cfInner_const_mul_left, cfInner_const_mul_right,
      Complex.conj_ofReal, hSS, hd0_eq, hmY_eq]
    dsimp [cellPilotScale]
    push_cast
    ring
  exact ⟨h1, h2, h3⟩

/-- Second moment of the cellular downlink MMSE channel estimate `d̂_{lkk}^l` (Appendix B):
`𝔼[|d̂_{lkk}^l|^2] = (M_c √(η_{lk}) γ_{lk}^l)^2 + κ_{lk}`. -/
theorem integral_normSq_cellularEffChannelEst {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    ∫ ω, Complex.normSq (cnet.cellularEffChannelEst l k ω)
        ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) =
      ((Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k) ^ 2 +
        cnet.cellularGainEstVar l k := by
  apply Complex.ofReal_injective
  rw [cellularMeasure_def, ← cfInner_self_eq_integral_normSq,
    cnet.cellularEffChannelEst_eq_affine l k]
  have hS := cnet.toCellFreeNetwork.isPoly2Mode_dlPilotProcessed (finProdFinEquiv (l, k))
  have h1S : IsPoly2Mode (fun _ : CellFreeSampleSpace Lc Mc (Lc * Kc) τUp τDp τDd ↦ (1 : ℂ)) :=
    IsPoly2Mode.const 1
  rw [cfInner_add_left (isPoly2Mode_const_mul _ h1S) (isPoly2Mode_const_mul _ hS)
      (IsPoly2Mode.add (isPoly2Mode_const_mul _ h1S) (isPoly2Mode_const_mul _ hS)),
    cfInner_add_right (isPoly2Mode_const_mul _ h1S) (isPoly2Mode_const_mul _ h1S)
      (isPoly2Mode_const_mul _ hS),
    cfInner_add_right (isPoly2Mode_const_mul _ hS) (isPoly2Mode_const_mul _ h1S)
      (isPoly2Mode_const_mul _ hS)]
  simp only [cfInner_const_mul_left, cfInner_const_mul_right, Complex.conj_ofReal]
  obtain ⟨hcY, _, hYY⟩ := cnet.cellular_dlPilotProcessed_moments l k
  have hcc : cfInner (fun _ : CellFreeSampleSpace Lc Mc (Lc * Kc) τUp τDp τDd ↦ (1 : ℂ))
      (fun _ ↦ 1) = 1 := by
    rw [cfInner_def]; simp
  have hYc : cfInner (cnet.toCellFreeNetwork.dlPilotProcessed (finProdFinEquiv (l, k)))
      (fun _ : CellFreeSampleSpace Lc Mc (Lc * Kc) τUp τDp τDd ↦ (1 : ℂ)) =
      (cnet.cellPilotMean l k : ℂ) := by
    rw [cfInner_conj_symm, hcY, Complex.conj_ofReal]
  rw [hcc, hcY, hYc, hYY]
  have halg : (cnet.cellMeanDes l k - cnet.cellPilotGain l k * cnet.cellPilotMean l k) *
        ((cnet.cellMeanDes l k - cnet.cellPilotGain l k * cnet.cellPilotMean l k) * 1) +
        cnet.cellPilotGain l k *
          ((cnet.cellMeanDes l k - cnet.cellPilotGain l k * cnet.cellPilotMean l k) *
            cnet.cellPilotMean l k) +
        ((cnet.cellMeanDes l k - cnet.cellPilotGain l k * cnet.cellPilotMean l k) *
          (cnet.cellPilotGain l k * cnet.cellPilotMean l k) +
          cnet.cellPilotGain l k *
            (cnet.cellPilotGain l k * ((cnet.cellPilotMean l k) ^ 2 + cnet.cellPilotDen l k))) =
      (cnet.cellMeanDes l k) ^ 2 + cnet.cellularGainEstVar l k := by
    have hd0_ne := (cnet.dlPilotDenominator_pos l k).ne'
    have hc_sq : cnet.cellPilotGain l k * (cnet.cellPilotGain l k * cnet.cellPilotDen l k) =
        cnet.cellularGainEstVar l k := by
      rw [cellularGainEstVar_def]
      change (cnet.cellPilotScale * cnet.cellSigVar l k / cnet.cellPilotDen l k) *
          ((cnet.cellPilotScale * cnet.cellSigVar l k / cnet.cellPilotDen l k) *
            cnet.cellPilotDen l k) =
        τDp * cnet.snrDp * (cnet.cellSigVar l k) ^ 2 / cnet.cellPilotDen l k
      rw [← cnet.cellPilotScale_sq]
      field_simp [hd0_ne]
    linear_combination hc_sq
  exact_mod_cast halg

private lemma integral_cellularEffChannel_self_mul_conj_effChannelEst {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    ∫ ω, cnet.cellularEffChannel l k l k ω * starRingEnd ℂ (cnet.cellularEffChannelEst l k ω)
        ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) =
      ((((Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k) ^ 2 +
        cnet.cellularGainEstVar l k : ℝ) : ℂ) := by
  have hfun : cnet.cellularEffChannel l k l k =
      cnet.toCellFreeNetwork.effChannel (finProdFinEquiv (l, k)) (finProdFinEquiv (l, k)) :=
    funext fun ω ↦ (cnet.toCellFreeNetwork_effChannel l k l k ω).symm
  rw [cellularMeasure_def, hfun, cnet.cellularEffChannelEst_eq_affine l k]
  change cfInner
      (cnet.toCellFreeNetwork.effChannel (finProdFinEquiv (l, k)) (finProdFinEquiv (l, k)))
      (fun ω ↦ (((cnet.cellMeanDes l k -
        cnet.cellPilotGain l k * cnet.cellPilotMean l k : ℝ) : ℂ) * (1 : ℂ)) +
        (cnet.cellPilotGain l k : ℂ) *
          cnet.toCellFreeNetwork.dlPilotProcessed (finProdFinEquiv (l, k)) ω) = _
  have h1S : IsPoly2Mode (fun _ : CellFreeSampleSpace Lc Mc (Lc * Kc) τUp τDp τDd ↦ (1 : ℂ)) :=
    IsPoly2Mode.const 1
  rw [cfInner_add_right
      (cnet.toCellFreeNetwork.isPoly2Mode_effChannel (finProdFinEquiv (l, k))
        (finProdFinEquiv (l, k)))
      (isPoly2Mode_const_mul _ h1S)
      (isPoly2Mode_const_mul _
        (cnet.toCellFreeNetwork.isPoly2Mode_dlPilotProcessed (finProdFinEquiv (l, k)))),
    cfInner_const_mul_right, cfInner_const_mul_right, Complex.conj_ofReal]
  obtain ⟨_, hdY, _⟩ := cnet.cellular_dlPilotProcessed_moments l k
  have hd1 : cfInner
      (cnet.toCellFreeNetwork.effChannel (finProdFinEquiv (l, k)) (finProdFinEquiv (l, k)))
      (fun _ : CellFreeSampleSpace Lc Mc (Lc * Kc) τUp τDp τDd ↦ (1 : ℂ)) =
      (cnet.cellMeanDes l k : ℂ) := by
    rw [cfInner_def, ← hfun]
    simp only [map_one, mul_one, ← cellularMeasure_def, cnet.integral_cellularEffChannel l l k k,
      ite_true, div_self (cnet.largeScaleFading_pos l l k).ne']
    rfl
  rw [hd1, hdY]
  have halg : (cnet.cellMeanDes l k - cnet.cellPilotGain l k * cnet.cellPilotMean l k) *
        cnet.cellMeanDes l k +
        cnet.cellPilotGain l k *
          (cnet.cellPilotScale * cnet.cellSigVar l k +
            cnet.cellMeanDes l k * cnet.cellPilotMean l k) =
      (cnet.cellMeanDes l k) ^ 2 + cnet.cellularGainEstVar l k := by
    have hd0_ne := (cnet.dlPilotDenominator_pos l k).ne'
    have hc_prod : cnet.cellPilotGain l k * cnet.cellPilotScale * cnet.cellSigVar l k =
        cnet.cellularGainEstVar l k := by
      rw [cellularGainEstVar_def]
      change (cnet.cellPilotScale * cnet.cellSigVar l k / cnet.cellPilotDen l k) *
          cnet.cellPilotScale * cnet.cellSigVar l k =
        τDp * cnet.snrDp * (cnet.cellSigVar l k) ^ 2 / cnet.cellPilotDen l k
      rw [← cnet.cellPilotScale_sq]
      field_simp [hd0_ne]
    linear_combination hc_prod
  rw [Complex.conj_ofReal]
  exact_mod_cast halg

/-- Downlink MMSE orthogonality principle in cellular mMIMO: `𝔼[d̃_{lkk}^l (d̂_{lkk}^l)^*] = 0`. -/
theorem integral_cellularEffChannelErr_mul_conj_effChannelEst {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    ∫ ω, cnet.cellularEffChannelErr l k ω * starRingEnd ℂ (cnet.cellularEffChannelEst l k ω)
        ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) = 0 := by
  have hsplit : (fun ω ↦ cnet.cellularEffChannelErr l k ω *
      starRingEnd ℂ (cnet.cellularEffChannelEst l k ω)) =
      fun ω ↦ cnet.cellularEffChannel l k l k ω *
        starRingEnd ℂ (cnet.cellularEffChannelEst l k ω) -
        cnet.cellularEffChannelEst l k ω * starRingEnd ℂ (cnet.cellularEffChannelEst l k ω) := by
    ext ω; rw [cellularEffChannelErr_def]; ring
  have hpoly_est := cnet.isPoly2Mode_cellularEffChannelEst l k
  have hpoly_d := cnet.isPoly2Mode_cellularEffChannel_self l k
  have hself_norm : ∫ ω, cnet.cellularEffChannelEst l k ω *
      starRingEnd ℂ (cnet.cellularEffChannelEst l k ω)
      ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) =
      ((((Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k) ^ 2 +
        cnet.cellularGainEstVar l k : ℝ) : ℂ) := by
    have h1 : (fun ω ↦ cnet.cellularEffChannelEst l k ω *
        starRingEnd ℂ (cnet.cellularEffChannelEst l k ω)) =
        fun ω ↦ ((Complex.normSq (cnet.cellularEffChannelEst l k ω) : ℝ) : ℂ) := by
      ext ω; exact Complex.mul_conj _
    rw [h1, cellularMeasure_def, integral_complex_ofReal, ← cellularMeasure_def,
      cnet.integral_normSq_cellularEffChannelEst l k]
  rw [hsplit, cellularMeasure_def,
    integral_sub (hpoly_d.integrable_mul hpoly_est.conj) (hpoly_est.integrable_mul hpoly_est.conj),
    ← cellularMeasure_def, cnet.integral_cellularEffChannel_self_mul_conj_effChannelEst l k,
    hself_norm, sub_self]

/-- Second moment / variance of the cellular downlink estimation error `d̃_{lkk}^l` (Appendix B):
`𝔼[|d̃_{lkk}^l|^2] = M_c η_{lk} γ_{lk}^l β_{lk}^l - κ_{lk}`. -/
theorem integral_normSq_cellularEffChannelErr {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    ∫ ω, Complex.normSq (cnet.cellularEffChannelErr l k ω)
        ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) =
      (Mc : ℝ) * cnet.powerControl l k * cnet.estVarUp l l k * cnet.largeScaleFading l l k -
        cnet.cellularGainEstVar l k := by
  let cf := cnet.toCellFreeNetwork
  let u := finProdFinEquiv (l, k)
  have hpoly_est := cnet.isPoly2Mode_cellularEffChannelEst l k
  have hpoly_d := cnet.isPoly2Mode_cellularEffChannel_self l k
  have hsplit : cnet.cellularEffChannelErr l k =
      fun ω ↦ cnet.cellularEffChannel l k l k ω - cnet.cellularEffChannelEst l k ω :=
    funext (cnet.cellularEffChannelErr_def l k)
  have hpoly_err : IsPoly2Mode (cnet.cellularEffChannelErr l k) := by
    rw [hsplit]; exact isPoly2Mode_sub hpoly_d hpoly_est
  apply Complex.ofReal_injective
  rw [cellularMeasure_def, ← cfInner_self_eq_integral_normSq]
  have horth : cfInner (cnet.cellularEffChannelEst l k) (cnet.cellularEffChannelErr l k) = 0 := by
    rw [cfInner_conj_symm, cfInner_def, ← cellularMeasure_def,
      cnet.integral_cellularEffChannelErr_mul_conj_effChannelEst l k, map_zero]
  have hd_nsq : cfInner (cnet.cellularEffChannel l k l k) (cnet.cellularEffChannel l k l k) =
      (((Mc : ℝ) * cnet.powerControl l k * cnet.estVarUp l l k * cnet.largeScaleFading l l k +
        ((Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k) ^ 2 : ℝ) : ℂ) := by
    have hfun : cnet.cellularEffChannel l k l k = cf.effChannel u u :=
      funext fun ω ↦ (cnet.toCellFreeNetwork_effChannel l k l k ω).symm
    rw [hfun, cfInner_self_eq_integral_normSq, cf.integral_normSq_effChannel u u,
      cnet.toCellFreeNetwork_effChannelVar l l k k, ← hfun, ← cellularMeasure_def,
      cnet.integral_cellularEffChannel l l k k, ite_eq_left rfl,
      div_self (cnet.largeScaleFading_pos l l k).ne', mul_one, Complex.normSq_ofReal, ← sq]
  conv_lhs => arg 1; rw [hsplit]
  rw [cfInner_sub_left hpoly_d hpoly_est hpoly_err, horth, sub_zero]
  conv_lhs => arg 2; rw [hsplit]
  rw [cfInner_sub_right hpoly_d hpoly_d hpoly_est, hd_nsq,
    cfInner_def (cnet.cellularEffChannel l k l k), ← cellularMeasure_def,
    cnet.integral_cellularEffChannel_self_mul_conj_effChannelEst l k]
  push_cast
  ring

/-! ### 3. Aged Downlink Data and Channel-Aging Innovation Moments (Appendix B) -/

/-- Second moment of the aged cellular effective downlink channel `d_{lki'}^{l'}[n]` (Appendix B):
`𝔼[|d_{lki'}^{l'}[n]|^2] = M_c η_{l'i'} γ_{l'i'}^{l'} β_{lk}^{l'} + δ_{i', k} ρ_{lk}^2[n]`
`· (M_c √(η_{l'k}) γ_{l'k}^{l'} (β_{lk}^{l'} / β_{l'k}^{l'}))^2`. -/
theorem integral_normSq_cellularEffChannelAt {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l l' : Fin Lc) (k i' : Fin Kc)
    {n : ℕ} (hn : n < τUp + τDp + τDd) :
    ∫ ω, Complex.normSq (cnet.cellularEffChannelAt l k l' i' n ω)
        ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) =
      (Mc : ℝ) * cnet.powerControl l' i' * cnet.estVarUp l' l' i' * cnet.largeScaleFading l' l k +
        (if i' = k then
          (cnet.jakesCorr l k n) ^ 2 *
            ((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
              (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)) ^ 2
        else 0) := by
  let cf := cnet.toCellFreeNetwork
  let u := finProdFinEquiv (l, k)
  let u' := finProdFinEquiv (l', i')
  have hfun : cnet.cellularEffChannelAt l k l' i' n = cf.effChannelAt u u' n :=
    funext fun ω ↦ (cnet.toCellFreeNetwork_effChannelAt l k l' i' n ω).symm
  rw [cellularMeasure_def, hfun, cf.integral_normSq_effChannelAt u u' hn,
    cnet.toCellFreeNetwork_effChannelVar l l' k i', cnet.toCellFreeNetwork_jakesCorr]
  have hmean : Complex.normSq (∫ ω, cf.effChannel u u' ω
      ∂(cellFreeMeasure Lc Mc (Lc * Kc) τUp τDp τDd)) =
      if i' = k then
        ((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
          (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)) ^ 2
      else 0 := by
    have hfun0 : cf.effChannel u u' = cnet.cellularEffChannel l k l' i' :=
      funext fun ω ↦ cnet.toCellFreeNetwork_effChannel l k l' i' ω
    rw [hfun0, ← cellularMeasure_def, cnet.integral_cellularEffChannel l l' k i']
    split_ifs with hik
    · rw [Complex.normSq_ofReal, ← sq]
    · exact Complex.normSq_zero
  rw [hmean]
  split_ifs <;> ring

/-- Second moment of the effective cellular channel-aging innovation `z_{lki'}^{l'}[n]`
(Appendix B):
`𝔼[|z_{lki'}^{l'}[n]|^2] = M_c η_{l'i'} γ_{l'i'}^{l'} β_{lk}^{l'}`. -/
theorem integral_normSq_cellularAgingInnovEff {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l l' : Fin Lc) (k i' : Fin Kc)
    {n : ℕ} (hn : n < τUp + τDp + τDd) :
    ∫ ω, Complex.normSq (cnet.cellularAgingInnovEff l k l' i' n ω)
        ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) =
      (Mc : ℝ) * cnet.powerControl l' i' * cnet.estVarUp l' l' i' *
        cnet.largeScaleFading l' l k := by
  let cf := cnet.toCellFreeNetwork
  let u := finProdFinEquiv (l, k)
  let u' := finProdFinEquiv (l', i')
  have hfun : cnet.cellularAgingInnovEff l k l' i' n = cf.agingInnovEff u u' n :=
    funext fun ω ↦ (cnet.toCellFreeNetwork_agingInnovEff l k l' i' n ω).symm
  rw [cellularMeasure_def, hfun, cf.integral_normSq_agingInnovEff u u' hn,
    cnet.toCellFreeNetwork_effChannelVar l l' k i']

end CellularNetwork

end Papers.arxiv_2209_02777
end
