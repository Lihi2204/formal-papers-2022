/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fábio Natali, Giovana Alves, "Monotonicity
   of the period map for the equation $-\varphi''+\varphi-\varphi^{k}=0$", arXiv:2212.07561,
   https://arxiv.org/abs/2212.07561, DOI: https://doi.org/10.1007/s00605-024-01969-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07561.VariationalConverse
public import PaperLib.Analysis.ODE.Hill.FloquetInertia

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Floquet Spectral Inertia and Lemma `\label{condzero}`

Formalization of Section 3 (`\label{specprop}` and `\label{condzero}`) of Giovana Alves and
Fábio Natali, *Monotonicity of the period map for the equation $-\varphi''+\varphi-\varphi^{k}=0$*
(`arXiv:2212.07561`), built under standard Lean axioms on top of
`PaperLib.Analysis.ODE.Hill.FloquetInertia` and
`Papers.«arxiv-2212.07561».VariationalConverse`.

## Main declarations

* **Floquet spectral characterization** (`\label{specprop}`): `specprop_of_two_zeros_pos_shift`,
  `specprop_of_two_zeros_neg_shift`, `specprop_pos`, `specprop_signChanging`.
* **Kernel span helper**: `ker_eq_span_deriv_of_finrank_one`.
* **Sign-changing family** (`\label{condzero}`): `condzero`, `condzero_of_isPowerWaveSol`.

## Source correspondence

* `monot-per-map3-ip.tex`, Section 3 (lines 307–313, 417–428):
  Lemma `\label{specprop}` and Lemma `\label{condzero}`.
-/

public section

namespace Papers.arxiv_2212_07561

open _root_.ODE AddCircle HillOperator Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Real Topology

/-! ### 1. Potential Continuity/Periodicity and Floquet-Shift Congruence Helpers -/

private lemma periodic_deriv_of_periodic {f : ℝ → ℝ} {L : ℝ} (hper : Function.Periodic f L) :
    Function.Periodic (deriv f) L := fun x ↦ by
  rw [← deriv_comp_add_const f L x, show (fun t ↦ f (t + L)) = f from funext hper]

private lemma normalizedFloquetSol_deriv_zero_aux {L : ℝ} {Q p : ℝ → ℝ}
    (hL : 0 < L) (hQ : Continuous Q) (hperQ : Function.Periodic Q L)
    (hp : IsHillSol Q p) (hperp : Function.Periodic p L)
    (hp_ne : p ≠ 0) (hp0 : p 0 = 0) :
    let yBar := normalizedFloquetSol hQ hp hp_ne hp0
    yBar 0 = -(deriv p 0)⁻¹ ∧ deriv yBar 0 = 0 := by
  intro yBar
  have hyBar : IsHillSol Q yBar := normalizedFloquetSol_isHillSol hQ hp hp_ne hp0
  have hW : hillWronskian p yBar 0 ≠ 0 := by
    rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero
  have hdp0 : deriv p 0 ≠ 0 := deriv_zero_ne_zero_of_isHillSol hQ hp hp_ne hp0
  have hy0 : yBar 0 = -(deriv p 0)⁻¹ := by
    have hW0 := hillWronskian_normalizedFloquetSol hQ hp hp_ne hp0 0
    rw [hillWronskian_apply] at hW0
    change p 0 * deriv yBar 0 - deriv p 0 * yBar 0 = 1 at hW0
    rw [hp0, zero_mul, zero_sub] at hW0
    have hmul : deriv p 0 * (-yBar 0) = 1 := by linarith
    linarith [eq_inv_of_mul_eq_one_right hmul]
  have hdy0 : deriv yBar 0 = 0 := by
    set θ := floquetShift hL hQ hperQ hp hperp hp_ne hyBar hW
    have hspec : (fun x ↦ yBar (x + L)) = fun x ↦ yBar x + θ * p x :=
      funext (floquetShift_spec hL hQ hperQ hp hperp hp_ne hyBar hW)
    have hd := congrFun (congrArg deriv hspec) 0
    have hyBar_diff : Differentiable ℝ yBar :=
      (isHillSol_iff Q yBar |>.mp hyBar).1.differentiable (by decide)
    have hp_diff : Differentiable ℝ p :=
      (isHillSol_iff Q p |>.mp hp).1.differentiable (by decide)
    have hdL : deriv (fun x ↦ yBar (x + L)) 0 = deriv yBar L := by
      rw [deriv_comp_add_const, zero_add]
    have hdR : deriv (fun x ↦ yBar x + θ * p x) 0 = deriv yBar 0 + θ * deriv p 0 :=
      ((hyBar_diff 0).hasDerivAt.add ((hp_diff 0).hasDerivAt.const_mul θ)).deriv
    rw [hdL, hdR] at hd
    have hθ := (normalizedFloquetSol_period_eq hL hQ hperQ hp hperp hp_ne hp0).2
    change θ = deriv yBar L / deriv p 0 at hθ
    rw [hθ, div_mul_cancel₀ _ hdp0] at hd
    linarith
  exact ⟨hy0, hdy0⟩

/-- Invariance of `HillOperator.normalizedFloquetSol` under replacing the potential `Q` with an
equal potential `Q'`. -/
theorem normalizedFloquetSol_congr_pot {L : ℝ} {Q₁ Q₂ p : ℝ → ℝ}
    (hL : 0 < L) (hQeq : Q₁ = Q₂)
    (hQ₁ : Continuous Q₁) (hperQ₁ : Function.Periodic Q₁ L) (hp₁ : IsHillSol Q₁ p)
    (hQ₂ : Continuous Q₂) (hperQ₂ : Function.Periodic Q₂ L) (hp₂ : IsHillSol Q₂ p)
    (hperp : Function.Periodic p L) (hp_ne : p ≠ 0) (hp0 : p 0 = 0) :
    normalizedFloquetSol hQ₁ hp₁ hp_ne hp0 = normalizedFloquetSol hQ₂ hp₂ hp_ne hp0 := by
  subst hQeq
  have hinit₁ := normalizedFloquetSol_deriv_zero_aux hL hQ₁ hperQ₁ hp₁ hperp hp_ne hp0
  have hinit₂ := normalizedFloquetSol_deriv_zero_aux hL hQ₂ hperQ₂ hp₂ hperp hp_ne hp0
  exact (normalizedFloquetSol_isHillSol hQ₁ hp₁ hp_ne hp0).eq_of_init_eq hQ₁
    (normalizedFloquetSol_isHillSol hQ₂ hp₂ hp_ne hp0)
    (hinit₁.1.trans hinit₂.1.symm) (hinit₁.2.trans hinit₂.2.symm)

/-- Invariance of `HillOperator.floquetShift` of the normalized Floquet companion solution under
replacing the potential `Q` with an equal potential `Q'`. -/
theorem floquetShift_congr_pot {L : ℝ} {Q₁ Q₂ p : ℝ → ℝ}
    (hL : 0 < L) (hQeq : Q₁ = Q₂)
    (hQ₁ : Continuous Q₁) (hperQ₁ : Function.Periodic Q₁ L) (hp₁ : IsHillSol Q₁ p)
    (hQ₂ : Continuous Q₂) (hperQ₂ : Function.Periodic Q₂ L) (hp₂ : IsHillSol Q₂ p)
    (hperp : Function.Periodic p L) (hp_ne : p ≠ 0) (hp0 : p 0 = 0) :
    floquetShift hL hQ₁ hperQ₁ hp₁ hperp hp_ne
        (normalizedFloquetSol_isHillSol hQ₁ hp₁ hp_ne hp0)
        (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) =
      floquetShift hL hQ₂ hperQ₂ hp₂ hperp hp_ne
        (normalizedFloquetSol_isHillSol hQ₂ hp₂ hp_ne hp0)
        (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) := by
  subst hQeq
  have hy_eq := normalizedFloquetSol_congr_pot hL rfl hQ₁ hperQ₁ hp₁ hQ₂ hperQ₂ hp₂
    hperp hp_ne hp0
  refine floquetShift_unique hL hQ₁ hperQ₁ hp₁ hperp hp_ne
    (normalizedFloquetSol_isHillSol hQ₁ hp₁ hp_ne hp0)
    (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) fun x ↦ ?_
  rw [congrFun hy_eq (x + L), congrFun hy_eq x]
  exact floquetShift_spec hL hQ₂ hperQ₂ hp₂ hperp hp_ne
    (normalizedFloquetSol_isHillSol hQ₂ hp₂ hp_ne hp0)
    (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) x

/-- Continuity of `linearizedPotential k (posPeriodicProfile k B)`. -/
theorem continuous_linearizedPotential_pos {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy k) 0) :
    Continuous (linearizedPotential k (posPeriodicProfile k B)) := by
  rw [linearizedPotential_def]
  exact continuous_const.sub (continuous_const.mul
    ((isPowerWaveSol_posPeriodicProfile hk hB).contDiff.continuous.rpow_const
      fun x ↦ Or.inl (posPeriodicProfile_pos hk hB x).ne'))

/-- Periodicity of `linearizedPotential k (posPeriodicProfile k B)` with period
`posPeriodMap k B`. -/
theorem periodic_linearizedPotential_pos {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy k) 0) :
    Function.Periodic (linearizedPotential k (posPeriodicProfile k B)) (posPeriodMap k B) :=
  fun x ↦ by
    simp only [linearizedPotential_apply]
    rw [(isLeastPosPeriod_posPeriodicProfile hk hB).periodic x]

/-- Continuity of `linearizedPotential (k : ℝ) (signChangingPeriodicProfile k B)`. -/
theorem continuous_linearizedPotential_signChanging {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k)
    {B : ℝ} (hB : 0 < B) :
    Continuous (linearizedPotential (k : ℝ) (signChangingPeriodicProfile k B)) := by
  rw [← linearizedPotentialNat_eq_linearizedPotential (Nat.one_le_of_lt hk1),
    linearizedPotentialNat_def]
  exact continuous_const.sub (continuous_const.mul
    ((isPowerWaveSol_signChangingPeriodicProfile hk1 hkodd hB).contDiff.continuous.pow (k - 1)))

/-- Periodicity of `linearizedPotential (k : ℝ) (signChangingPeriodicProfile k B)` with period
`signChangingPeriodMap k B`. -/
theorem periodic_linearizedPotential_signChanging {k : ℕ} (hk1 : 1 < k) {B : ℝ} (hB : 0 < B) :
    Function.Periodic (linearizedPotential (k : ℝ) (signChangingPeriodicProfile k B))
      (signChangingPeriodMap k B) := fun x ↦ by
  simp only [linearizedPotential_apply]
  rw [(isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).periodic x]

/-! ### 2. Lemma `\label{specprop}`: Spectral Inertia and Simplicity Dichotomy -/

/-- General two-zero Hill spectral characterization for positive Floquet shift (`θ > 0`):
`n(L_Q) = 2`, `z(L_Q) = 1`, `λ₀ < λ₁ < λ₂ = 0 < λ₃`, and all `n ≥ 3` satisfy `λ₃ ≤ λₙ`. -/
theorem specprop_of_two_zeros_pos_shift {L a : ℝ} [hL : Fact (0 < L)] {Q_r p : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L)
    (hp : IsHillSol Q_r p) (hperp : Function.Periodic p L)
    (hp0 : p 0 = 0) (hdp0 : 0 < deriv p 0) (ha0 : 0 < a) (haL : a < L)
    (hzeros : {x ∈ Set.Ico 0 L | p x = 0} = {0, a})
    (hθ : let hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hdp0;
      0 < floquetShift hL.out hQr hpQr hp hperp hp_ne
        (normalizedFloquetSol_isHillSol hQr hp hp_ne hp0)
        (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero)) :
    let Q := AddCircle.liftContinuous L hQr hpQr
    hillNegIndex L Q = 2 ∧
      hillNullity L Q = 1 ∧
      Module.finrank ℝ (LinearMap.ker (hillOp L Q).toLinearMap) = 1 ∧
      hillEigenvalue L Q 0 < hillEigenvalue L Q 1 ∧
      hillEigenvalue L Q 1 < 0 ∧
      hillEigenvalue L Q 2 = 0 ∧
      0 < hillEigenvalue L Q 3 ∧
      (∀ n : ℕ, 3 ≤ n → hillEigenvalue L Q 3 ≤ hillEigenvalue L Q n) := by
  intro Q
  obtain ⟨hneg, hnull⟩ :=
    floquetInertia_of_pos_shift hQr hpQr hp hperp hp0 hdp0 ha0 haL hzeros hθ
  change hillNegIndex L Q = 2 at hneg
  change hillNullity L Q = 1 at hnull
  refine ⟨hneg, hnull, ?_, hillEigenvalue_zero_lt_one L Q, ?_, ?_, ?_, fun _ hn ↦ ?_⟩
  · rw [finrank_ker_hillOp_eq_hillNullity, hnull]
  · exact (hillEigenvalue_lt_zero_iff L Q 1).mpr (by rw [hneg]; omega)
  · exact (hillEigenvalue_eq_zero_iff L Q 2).mpr ⟨by rw [hneg], by rw [hneg, hnull]; omega⟩
  · exact (hillEigenvalue_pos_iff L Q 3).mpr (by rw [hneg, hnull])
  · exact monotone_hillEigenvalue L Q hn

/-- General two-zero Hill spectral characterization for negative Floquet shift (`θ < 0`):
`n(L_Q) = 1`, `z(L_Q) = 1`, `λ₀ < λ₁ = 0 < λ₂`, and all `n ≥ 2` satisfy `λ₂ ≤ λₙ`. -/
theorem specprop_of_two_zeros_neg_shift {L a : ℝ} [hL : Fact (0 < L)] {Q_r p : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L)
    (hp : IsHillSol Q_r p) (hperp : Function.Periodic p L)
    (hp0 : p 0 = 0) (hdp0 : 0 < deriv p 0) (ha0 : 0 < a) (haL : a < L)
    (hzeros : {x ∈ Set.Ico 0 L | p x = 0} = {0, a})
    (hθ : let hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hdp0;
      floquetShift hL.out hQr hpQr hp hperp hp_ne
        (normalizedFloquetSol_isHillSol hQr hp hp_ne hp0)
        (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) < 0) :
    let Q := AddCircle.liftContinuous L hQr hpQr
    hillNegIndex L Q = 1 ∧
      hillNullity L Q = 1 ∧
      Module.finrank ℝ (LinearMap.ker (hillOp L Q).toLinearMap) = 1 ∧
      hillEigenvalue L Q 0 < 0 ∧
      hillEigenvalue L Q 1 = 0 ∧
      0 < hillEigenvalue L Q 2 ∧
      (∀ n : ℕ, 2 ≤ n → hillEigenvalue L Q 2 ≤ hillEigenvalue L Q n) := by
  intro Q
  obtain ⟨hneg, hnull⟩ :=
    floquetInertia_of_neg_shift hQr hpQr hp hperp hp0 hdp0 ha0 haL hzeros hθ
  change hillNegIndex L Q = 1 at hneg
  change hillNullity L Q = 1 at hnull
  refine ⟨hneg, hnull, ?_, ?_, ?_, ?_, fun _ hn ↦ ?_⟩
  · rw [finrank_ker_hillOp_eq_hillNullity, hnull]
  · exact (hillEigenvalue_lt_zero_iff L Q 0).mpr (by rw [hneg]; omega)
  · exact (hillEigenvalue_eq_zero_iff L Q 1).mpr ⟨by rw [hneg], by rw [hneg, hnull]; omega⟩
  · exact (hillEigenvalue_pos_iff L Q 2).mpr (by rw [hneg, hnull])
  · exact monotone_hillEigenvalue L Q hn

/-- Lemma `\label{specprop}` specialized to the positive periodic family
(`1 < k`, `B ∈ (powerWaveMinEnergy k, 0)`). -/
theorem specprop_pos {k B : ℝ} (hk : 1 < k) (hB : B ∈ Set.Ioo (powerWaveMinEnergy k) 0) :
    let φ := posPeriodicProfile k B
    let L := posPeriodMap k B
    let hL : Fact (0 < L) := ⟨(isLeastPosPeriod_posPeriodicProfile hk hB).pos⟩
    let hQ : Continuous (linearizedPotential k φ) :=
      continuous_linearizedPotential_pos hk hB
    let hperQ : Function.Periodic (linearizedPotential k φ) L :=
      periodic_linearizedPotential_pos hk hB
    let Q := AddCircle.liftContinuous L hQ hperQ
    let hspec := isHillSol_deriv_posPeriodicProfile hk hB
    let hp : IsHillSol (linearizedPotential k φ) (deriv φ) := by
      rw [linearizedPotential_def]; exact hspec.1
    let θ := floquetShift hL.out hQ hperQ hp hspec.2.1 hspec.2.2.1
      (normalizedFloquetSol_isHillSol hQ hp hspec.2.2.1 hspec.2.2.2.1)
      (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero)
    (0 < θ →
      hillNegIndex L Q = 2 ∧ hillNullity L Q = 1 ∧
        Module.finrank ℝ (LinearMap.ker (linearizedHillOp L k φ hQ hperQ).toLinearMap) = 1 ∧
        hillEigenvalue L Q 0 < hillEigenvalue L Q 1 ∧ hillEigenvalue L Q 1 < 0 ∧
        hillEigenvalue L Q 2 = 0 ∧ 0 < hillEigenvalue L Q 3 ∧
        (∀ n : ℕ, 3 ≤ n → hillEigenvalue L Q 3 ≤ hillEigenvalue L Q n)) ∧
    (θ < 0 →
      hillNegIndex L Q = 1 ∧ hillNullity L Q = 1 ∧
        Module.finrank ℝ (LinearMap.ker (linearizedHillOp L k φ hQ hperQ).toLinearMap) = 1 ∧
        hillEigenvalue L Q 0 < 0 ∧ hillEigenvalue L Q 1 = 0 ∧
        0 < hillEigenvalue L Q 2 ∧
        (∀ n : ℕ, 2 ≤ n → hillEigenvalue L Q 2 ≤ hillEigenvalue L Q n)) := by
  intro φ L hL hQ hperQ Q hspec hp θ
  have ha0 : 0 < L / 2 := by linarith [hL.out]
  have haL : L / 2 < L := by linarith [hL.out]
  have hzeros : {x ∈ Set.Ico 0 L | deriv φ x = 0} = {0, L / 2} :=
    (deriv_posPeriodicProfile_eq_zero_iff hk hB).1
  refine ⟨fun hθ ↦ ?_, fun hθ ↦ ?_⟩
  · have h := specprop_of_two_zeros_pos_shift hQ hperQ hp hspec.2.1 hspec.2.2.2.1 hspec.2.2.2.2
      ha0 haL hzeros hθ
    dsimp only at h
    rwa [linearizedHillOp_def]
  · have h := specprop_of_two_zeros_neg_shift hQ hperQ hp hspec.2.1 hspec.2.2.2.1 hspec.2.2.2.2
      ha0 haL hzeros hθ
    dsimp only at h
    rwa [linearizedHillOp_def]

/-- Lemma `\label{specprop}` specialized to the sign-changing periodic family
(`k : ℕ`, `1 < k`, `Odd k`, `0 < B`). -/
theorem specprop_signChanging {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k) {B : ℝ} (hB : 0 < B) :
    let φ := signChangingPeriodicProfile k B
    let L := signChangingPeriodMap k B
    let hL : Fact (0 < L) := ⟨(isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).pos⟩
    let hQ : Continuous (linearizedPotential (k : ℝ) φ) :=
      continuous_linearizedPotential_signChanging hk1 hkodd hB
    let hperQ : Function.Periodic (linearizedPotential (k : ℝ) φ) L :=
      periodic_linearizedPotential_signChanging hk1 hB
    let Q := AddCircle.liftContinuous L hQ hperQ
    let hspec := isHillSol_deriv_signChangingPeriodicProfile hk1 hkodd hB
    let hp : IsHillSol (linearizedPotential (k : ℝ) φ) (deriv φ) := by
      rw [← linearizedPotentialNat_eq_linearizedPotential (Nat.one_le_of_lt hk1),
        linearizedPotentialNat_def]
      exact hspec.1
    let θ := floquetShift hL.out hQ hperQ hp hspec.2.1 hspec.2.2.1
      (normalizedFloquetSol_isHillSol hQ hp hspec.2.2.1 hspec.2.2.2.1)
      (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero)
    (0 < θ →
      hillNegIndex L Q = 2 ∧ hillNullity L Q = 1 ∧
        Module.finrank ℝ (LinearMap.ker (linearizedHillOp L (k : ℝ) φ hQ hperQ).toLinearMap) = 1 ∧
        hillEigenvalue L Q 0 < hillEigenvalue L Q 1 ∧ hillEigenvalue L Q 1 < 0 ∧
        hillEigenvalue L Q 2 = 0 ∧ 0 < hillEigenvalue L Q 3 ∧
        (∀ n : ℕ, 3 ≤ n → hillEigenvalue L Q 3 ≤ hillEigenvalue L Q n)) ∧
    (θ < 0 →
      hillNegIndex L Q = 1 ∧ hillNullity L Q = 1 ∧
        Module.finrank ℝ (LinearMap.ker (linearizedHillOp L (k : ℝ) φ hQ hperQ).toLinearMap) = 1 ∧
        hillEigenvalue L Q 0 < 0 ∧ hillEigenvalue L Q 1 = 0 ∧
        0 < hillEigenvalue L Q 2 ∧
        (∀ n : ℕ, 2 ≤ n → hillEigenvalue L Q 2 ≤ hillEigenvalue L Q n)) := by
  intro φ L hL hQ hperQ Q hspec hp θ
  let pNeg : ℝ → ℝ := -deriv φ
  have hpNeg_sol : IsHillSol (linearizedPotential (k : ℝ) φ) pNeg := hp.neg
  have hpNeg_per : Function.Periodic pNeg L := fun x ↦ by
    change -deriv φ (x + L) = -deriv φ x
    rw [hspec.2.1 x]
  have hpNeg_0 : pNeg 0 = 0 := by
    change -deriv φ 0 = 0
    rw [hspec.2.2.2.1, neg_zero]
  have hdpNeg_0 : 0 < deriv pNeg 0 := by
    have hneg_d : deriv pNeg 0 = -deriv (deriv φ) 0 := by
      change deriv (fun t ↦ -deriv φ t) 0 = -deriv (deriv φ) 0
      exact deriv.neg
    rw [hneg_d]
    linarith [hspec.2.2.2.2]
  have ha0 : 0 < L / 2 := by linarith [hL.out]
  have haL : L / 2 < L := by linarith [hL.out]
  have hzeros : {x ∈ Set.Ico 0 L | pNeg x = 0} = {0, L / 2} := by
    have heq : {x ∈ Set.Ico 0 L | pNeg x = 0} = {x ∈ Set.Ico 0 L | deriv φ x = 0} := by
      ext x; simp [pNeg]
    rw [heq]
    exact (deriv_signChangingPeriodicProfile_eq_zero_iff hk1 hB).1
  have hθ_eq := floquetShift_neg_eq hL.out hQ hperQ hp hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
  refine ⟨fun hθ ↦ ?_, fun hθ ↦ ?_⟩
  · have hθ' : 0 < floquetShift hL.out hQ hperQ hpNeg_sol hpNeg_per
        (neg_ne_zero.mpr hspec.2.2.1)
        (normalizedFloquetSol_isHillSol hQ hpNeg_sol (neg_ne_zero.mpr hspec.2.2.1) hpNeg_0)
        (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) := by
      simpa [pNeg, θ] using hθ_eq ▸ hθ
    have h := specprop_of_two_zeros_pos_shift hQ hperQ hpNeg_sol hpNeg_per hpNeg_0 hdpNeg_0
      ha0 haL hzeros hθ'
    dsimp only at h
    rwa [linearizedHillOp_def]
  · have hθ' : floquetShift hL.out hQ hperQ hpNeg_sol hpNeg_per
        (neg_ne_zero.mpr hspec.2.2.1)
        (normalizedFloquetSol_isHillSol hQ hpNeg_sol (neg_ne_zero.mpr hspec.2.2.1) hpNeg_0)
        (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) < 0 := by
      simpa [pNeg, θ] using hθ_eq ▸ hθ
    have h := specprop_of_two_zeros_neg_shift hQ hperQ hpNeg_sol hpNeg_per hpNeg_0 hdpNeg_0
      ha0 haL hzeros hθ'
    dsimp only at h
    rwa [linearizedHillOp_def]

/-! ### 2. Parity Helpers, Kernel Span Characterization, and Lemma `\label{condzero}` -/

private lemma integral_eq_zero_of_periodic_odd {L : ℝ} {f : ℝ → ℝ}
    (hper : Function.Periodic f L) (hodd : ∀ x : ℝ, f (-x) = -f x) :
    ∫ s in (0 : ℝ)..L, f s = 0 := by
  have h1 : ∫ s in (0 : ℝ)..L, f s = ∫ s in (-L)..(0 : ℝ), f s := by
    have hsub := intervalIntegral.integral_comp_sub_right f L (a := 0) (b := L)
    simp only [zero_sub, sub_self] at hsub
    have hper' : ∫ s in (0 : ℝ)..L, f (s - L) = ∫ s in (0 : ℝ)..L, f s := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hp := hper (s - L)
      rw [sub_add_cancel] at hp
      exact hp.symm
    linarith
  have h2 : ∫ s in (-L)..(0 : ℝ), f s = -∫ s in (0 : ℝ)..L, f s := by
    have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := L) f
    rw [neg_zero] at hcomp
    rw [hcomp.symm]
    have hodd' : ∫ s in (0 : ℝ)..L, f (-s) = ∫ s in (0 : ℝ)..L, -f s :=
      intervalIntegral.integral_congr fun s _ ↦ hodd s
    rw [hodd', intervalIntegral.integral_neg]
  linarith

private lemma even_hillEigenfunction_zero_of_even {L : ℝ} [hL : Fact (0 < L)] {Q_r : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L) (heven : ∀ x : ℝ, Q_r (-x) = Q_r x) :
    let Q := AddCircle.liftContinuous L hQr hpQr
    ∀ x : ℝ, (hillEigenfunction L Q 0).toContinuousMap L (by decide) ((-x : ℝ) : AddCircle L) =
      (hillEigenfunction L Q 0).toContinuousMap L (by decide) (x : AddCircle L) := by
  intro Q
  let e₀ := hillEigenfunction L Q 0
  let e₀_fn : ℝ → ℝ := fun x ↦ e₀.toContinuousMap L (by decide) (x : AddCircle L)
  have he₀_sol : IsHillSol (fun x ↦ Q_r x - hillEigenvalue L Q 0) e₀_fn :=
    isHillSol_hillEigenfunction_lift L hQr hpQr 0
  have he₀_neg_sol : IsHillSol (fun x ↦ Q_r x - hillEigenvalue L Q 0) (fun x ↦ e₀_fn (-x)) := by
    have hev : ∀ x : ℝ, (Q_r (-x) - hillEigenvalue L Q 0) = Q_r x - hillEigenvalue L Q 0 :=
      fun x ↦ by rw [heven x]
    convert he₀_sol.neg_arg hev using 1
  let v₀ : ℝ → ℝ := fun x ↦ e₀_fn (-x)
  have hv₀_cd : ContDiff ℝ 2 v₀ := (isHillSol_iff _ _ |>.mp he₀_neg_sol).1
  have hv₀_per : Function.Periodic v₀ L := fun x ↦ by
    dsimp only [v₀, e₀_fn]
    have hcoe : ((-(x + L) : ℝ) : AddCircle L) = ((-x : ℝ) : AddCircle L) - (L : AddCircle L) := by
      have h1 : -(x + L) = -x - L := by ring
      rw [h1, AddCircle.coe_sub]
    rw [hcoe, AddCircle.coe_period, sub_zero]
  let v₂ : AddCircle.PeriodicH L 2 := AddCircle.PeriodicH.ofContDiffTwo L hv₀_cd hv₀_per
  have hv₀_d2_cont : Continuous (iteratedDeriv 2 v₀) := by
    have h := (hv₀_cd.continuous_iteratedDeriv 2 (by norm_num))
    exact h
  have hv₀_d2_per : Function.Periodic (iteratedDeriv 2 v₀) L := by
    have hd1 : Function.Periodic (deriv v₀) L := periodic_deriv_of_periodic hv₀_per
    have hd2 : Function.Periodic (deriv (deriv v₀)) L := periodic_deriv_of_periodic hd1
    intro t
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact hd2 t
  have hv₂_eig : hillOp L Q v₂ = hillEigenvalue L Q 0 • v₂.val := by
    rw [hillOp_apply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (-v₂.deriv 2) (AddCircle.mulContL2 L Q v₂.val),
      Lp.coeFn_neg (v₂.deriv 2), AddCircle.coeFn_mulContL2 L Q v₂.val,
      AddCircle.coeFn_liftRealL2 L hv₀_d2_cont hv₀_d2_per,
      AddCircle.coeFn_liftRealL2 L hv₀_cd.continuous hv₀_per,
      Lp.coeFn_smul (hillEigenvalue L Q 0) v₂.val] with z hz1 hz2 hz3 hz4 hz5 hz6
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hv_d2 := AddCircle.PeriodicH.deriv_two_ofContDiffTwo L hv₀_cd hv₀_per
    have hv_val := AddCircle.PeriodicH.val_ofContDiffTwo L hv₀_cd hv₀_per
    rw [hz1, Pi.add_apply, hz2, Pi.neg_apply, hz3, hz6, Pi.smul_apply, smul_eq_mul,
      hv_d2, hv_val, hz4, hz5, AddCircle.liftContinuous_coe, AddCircle.liftContinuous_coe,
      AddCircle.liftContinuous_coe]
    have heq := (isHillSol_iff _ _ |>.mp he₀_neg_sol).2 y
    linarith
  have hv₂_orth : ∀ n : ℕ, 1 ≤ n → ⟪v₂.val, (hillEigenfunction L Q n).val⟫_ℝ = 0 := by
    intro n hn
    have hcomm := inner_hillOp_comm L Q v₂ (hillEigenfunction L Q n)
    rw [hv₂_eig, hillOp_hillEigenfunction, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real] at hcomm
    have hlt : hillEigenvalue L Q 0 < hillEigenvalue L Q n :=
      lt_of_lt_of_le (hillEigenvalue_zero_lt_one L Q) (monotone_hillEigenvalue L Q hn)
    have hdiff : (hillEigenvalue L Q 0 - hillEigenvalue L Q n) *
        ⟪v₂.val, (hillEigenfunction L Q n).val⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hlt.ne)
  let c : ℝ := ⟪v₂.val, e₀.val⟫_ℝ
  have hz_val : (v₂ - c • e₀).val = 0 := by
    apply (hillEigenbasis L Q).repr.injective
    ext n
    rw [map_zero]
    change ((hillEigenbasis L Q).repr (v₂ - c • e₀).val) n = 0
    rw [HilbertBasis.repr_apply_apply, AddCircle.PeriodicH.val_sub, AddCircle.PeriodicH.val_smul,
      hillEigenbasis_apply, real_inner_comm, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hnorm : ‖e₀.val‖ = 1 := (orthonormal_hillEigenfunction L Q).1 0
      rw [real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one, sub_self]
    · have horth0 : ⟪e₀.val, (hillEigenfunction L Q n).val⟫_ℝ = 0 :=
        (orthonormal_hillEigenfunction L Q).2 (Nat.ne_of_lt hn)
      rw [hv₂_orth n hn, horth0, mul_zero, sub_zero]
  have hv₂_eq : v₂ = c • e₀ := sub_eq_zero.mp (AddCircle.PeriodicH.val_injective hz_val)
  have hpt : ∀ x : ℝ, e₀_fn (-x) = c * e₀_fn x := fun x ↦ by
    have h1 := congrArg (fun u : AddCircle.PeriodicH L 2 ↦
      u.toContinuousMap L (by decide) (x : AddCircle L)) hv₂_eq
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul,
      AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo] at h1
    exact h1
  have hc1 : c = 1 := by
    have h0 := hpt 0
    rw [neg_zero] at h0
    have hne : e₀_fn 0 ≠ 0 := hillEigenfunction_zero_ne_zero L Q 0
    exact (mul_left_cancel₀ hne (by linarith)).symm
  intro x
  simpa [e₀_fn, hc1] using hpt x

/-- Any `PeriodicH L 2` kernel element in a `1`-dimensional kernel of `hillOp` containing
`deriv φ` is a scalar multiple of `deriv φ`. -/
theorem ker_eq_span_deriv_of_finrank_one {L : ℝ} [hL : Fact (0 < L)]
    {Q_r φ : ℝ → ℝ} (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L)
    (hp : IsHillSol Q_r (deriv φ)) (hperp : Function.Periodic (deriv φ) L)
    (hp_ne : deriv φ ≠ 0)
    (hfin : Module.finrank ℝ
      (LinearMap.ker (hillOp L (AddCircle.liftContinuous L hQr hpQr)).toLinearMap) = 1)
    (p : AddCircle.PeriodicH L 2)
    (hp_ker : hillOp L (AddCircle.liftContinuous L hQr hpQr) p = 0) :
    ∃ c : ℝ, ∀ x : ℝ, p.toContinuousMap L (by decide) (x : AddCircle L) = c * deriv φ x := by
  let Q := AddCircle.liftContinuous L hQr hpQr
  let T := (hillOp L Q).toLinearMap
  let p₀ : AddCircle.PeriodicH L 2 :=
    AddCircle.PeriodicH.ofContDiffTwo L (isHillSol_iff _ _ |>.mp hp).1 hperp
  have hp₀_ker : p₀ ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker]
    change hillOp L Q p₀ = 0
    rw [hillOp_eq_zero_iff_isHillSol L hQr hpQr]
    simpa [p₀, AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo] using hp
  have hp₀_ne : (⟨p₀, hp₀_ker⟩ : LinearMap.ker T) ≠ 0 := by
    intro hzero
    have h0 : p₀ = 0 := congrArg Subtype.val hzero
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hp_ne
    have hval := congrArg (fun u : AddCircle.PeriodicH L 2 ↦
      u.toContinuousMap L (by decide) (x₀ : AddCircle L)) h0
    rw [AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo, map_zero, ContinuousMap.zero_apply]
      at hval
    exact hx₀ hval
  have hspan := (finrank_eq_one_iff_of_ne_zero' ⟨p₀, hp₀_ker⟩ hp₀_ne).mp hfin
  obtain ⟨c, hc⟩ := hspan ⟨p, hp_ker⟩
  refine ⟨c, fun x ↦ ?_⟩
  have hpeq : p = c • p₀ := congrArg Subtype.val hc.symm
  rw [hpeq, map_smul, ContinuousMap.smul_apply, smul_eq_mul,
    AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo]

/-- **Lemma `\label{condzero}`**: for odd integer `k > 1` and energy `B > 0`, the linearized Hill
operator around the sign-changing periodic solution `φ = signChangingPeriodicProfile k B` has
Morse index `n(ℒ) = 2`, simple zero eigenvalue `z(ℒ) = 1` with `ker(ℒ) = span {φ'}`, positive
Floquet shift `0 < θ`, and `∂L/∂B < 0`. -/
theorem condzero {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k) {B : ℝ} (hB : 0 < B) :
    let φ := signChangingPeriodicProfile k B
    let L := signChangingPeriodMap k B
    let hL : Fact (0 < L) := ⟨(isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).pos⟩
    let hQ : Continuous (linearizedPotential (k : ℝ) φ) :=
      continuous_linearizedPotential_signChanging hk1 hkodd hB
    let hperQ : Function.Periodic (linearizedPotential (k : ℝ) φ) L :=
      periodic_linearizedPotential_signChanging hk1 hB
    let Q := AddCircle.liftContinuous L hQ hperQ
    let hspec := isHillSol_deriv_signChangingPeriodicProfile hk1 hkodd hB
    let hp : IsHillSol (linearizedPotential (k : ℝ) φ) (deriv φ) := by
      rw [← linearizedPotentialNat_eq_linearizedPotential (Nat.one_le_of_lt hk1),
        linearizedPotentialNat_def]
      exact hspec.1
    let θ := floquetShift hL.out hQ hperQ hp hspec.2.1 hspec.2.2.1
      (normalizedFloquetSol_isHillSol hQ hp hspec.2.2.1 hspec.2.2.2.1)
      (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero)
    hillNegIndex L Q = 2 ∧
      hillNullity L Q = 1 ∧
      Module.finrank ℝ (LinearMap.ker (linearizedHillOp L (k : ℝ) φ hQ hperQ).toLinearMap) = 1 ∧
      (∀ p : AddCircle.PeriodicH L 2, linearizedHillOp L (k : ℝ) φ hQ hperQ p = 0 →
        ∃ c : ℝ, ∀ x : ℝ, p.toContinuousMap L (by decide) (x : AddCircle L) = c * deriv φ x) ∧
      0 < θ ∧
      HasDerivAt (signChangingPeriodMap k) (-θ) B ∧
      deriv (signChangingPeriodMap k) B < 0 := by
  intro φ L hL hQ hperQ Q hspec hp θ
  let ψ : ℝ → ℝ := fun x ↦ φ (x - L / 4)
  have hψ_sol : IsPowerWaveSol (k : ℝ) ψ :=
    (isPowerWaveSol_signChangingPeriodicProfile hk1 hkodd hB).sub_const (L / 4)
  have hψ_per : Function.Periodic ψ L := fun x ↦ by
    simp only [ψ, φ, L]
    convert (isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).periodic (x - L / 4) using 2
    ring
  have hψ_odd : ∀ x : ℝ, ψ (-x) = -ψ x := signChangingPeriodicProfile_sub_quarter_odd hk1 hB
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hcs := signChangingPeriodicProfile_changes_sign hk1 hB
    have hval : ψ (L / 4) = φ 0 := by simp [ψ, φ]
    rw [h0, Pi.zero_apply] at hval
    linarith [hcs.1, hcs.2.1]
  have hQψ_cont : Continuous (linearizedPotential (k : ℝ) ψ) := by
    rw [← linearizedPotentialNat_eq_linearizedPotential (Nat.one_le_of_lt hk1),
      linearizedPotentialNat_def]
    exact continuous_const.sub (continuous_const.mul (hψ_sol.contDiff.continuous.pow (k - 1)))
  have hQψ_per : Function.Periodic (linearizedPotential (k : ℝ) ψ) L := fun x ↦ by
    simp only [linearizedPotential_apply, hψ_per x]
  have hQψ_even : ∀ x : ℝ, linearizedPotential (k : ℝ) ψ (-x) = linearizedPotential (k : ℝ) ψ x :=
    fun x ↦ by
      rw [← linearizedPotentialNat_eq_linearizedPotential (Nat.one_le_of_lt hk1)]
      have hev : Even (k - 1) := Nat.Odd.sub_odd hkodd odd_one
      simp only [linearizedPotentialNat_apply, hψ_odd x, hev.neg_pow]
  let Q_ψ := AddCircle.liftContinuous L hQψ_cont hQψ_per
  let e₀ := hillEigenfunction L Q_ψ 0
  let e₀_fn : ℝ → ℝ := fun x ↦ e₀.toContinuousMap L (by decide) (x : AddCircle L)
  have he₀_even : ∀ x : ℝ, e₀_fn (-x) = e₀_fn x :=
    even_hillEigenfunction_zero_of_even hQψ_cont hQψ_per hQψ_even
  let ψH1 : AddCircle.PeriodicH L 1 :=
    AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2)
      (AddCircle.PeriodicH.ofContDiffTwo L hψ_sol.contDiff hψ_per)
  have hψ_orth : ⟪ψH1.val, e₀.val⟫_ℝ = 0 := by
    have hψ_val : ψH1.val = AddCircle.liftRealL2 L hψ_sol.contDiff.continuous hψ_per := by
      dsimp [ψH1]; rw [AddCircle.PeriodicH.val_toLower, AddCircle.PeriodicH.val_ofContDiffTwo]
    have he₀_cont : Continuous e₀_fn :=
      (e₀.toContinuousMap L (by decide)).continuous.comp (AddCircle.continuous_mk' L)
    have he₀_per : Function.Periodic e₀_fn L :=
      AddCircle.PeriodicH.periodic_toContinuousMap_coe L e₀ (by decide)
    have he₀_val : e₀.val = AddCircle.liftRealL2 L he₀_cont he₀_per :=
      (AddCircle.PeriodicH.liftRealL2_toContinuousMap L (by decide) e₀).symm
    rw [hψ_val, he₀_val, AddCircle.inner_liftRealL2]
    refine integral_eq_zero_of_periodic_odd (fun x ↦ by simp [hψ_per x, he₀_per x])
      (fun x ↦ by simp [hψ_odd x, he₀_even x])
  have hform_neg : hillForm L Q_ψ ψH1 ψH1 < 0 := by
    rw [← linearizedHillForm_apply L (k : ℝ) ψ hQψ_cont hQψ_per ψH1 ψH1]
    exact (linearizedHillForm_self_neg_of_odd L hk1 hkodd hψ_sol hψ_per hψ_ne hQψ_cont hQψ_per).2
  have hlam1_neg : hillEigenvalue L Q_ψ 1 < 0 := by
    have hle := hillEigenvalue_le_hillForm_of_orthogonal L Q_ψ 1 ψH1 fun j hj ↦ by
      have hj0 : j = 0 := by omega
      subst hj0
      exact hψ_orth
    have hprod_neg : hillEigenvalue L Q_ψ 1 * ‖ψH1.val‖ ^ 2 < 0 := lt_of_le_of_lt hle hform_neg
    exact (mul_neg_iff.mp hprod_neg).elim
      (fun h ↦ absurd h.2 (not_lt_of_ge (sq_nonneg _))) (fun h ↦ h.1)
  have h2_le_Qψ : 2 ≤ hillNegIndex L Q_ψ := by
    have h1lt := (hillEigenvalue_lt_zero_iff L Q_ψ 1).mp hlam1_neg
    omega
  have hQψ_eq_tr : Q_ψ = AddCircle.liftContinuous L
      (hQ.comp (continuous_id.sub continuous_const))
      (fun x ↦ (congrArg (linearizedPotential (k : ℝ) φ)
        (add_sub_right_comm x L (L / 4))).trans (hperQ (x - L / 4))) := by
    ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    simp only [Q_ψ, AddCircle.liftContinuous_coe, linearizedPotential_apply, ψ, Function.comp_def,
      Pi.sub_apply, id_eq]
  have h2_le_Q : 2 ≤ hillNegIndex L Q := by
    rwa [← HillOperator.hillNegIndex_translate (L := L) hQ hperQ (L / 4), ← hQψ_eq_tr]
  let pNeg : ℝ → ℝ := -deriv φ
  have hpNeg_sol : IsHillSol (linearizedPotential (k : ℝ) φ) pNeg := hp.neg
  have hpNeg_per : Function.Periodic pNeg L := fun x ↦ by
    change -deriv φ (x + L) = -deriv φ x
    rw [hspec.2.1 x]
  have hpNeg_0 : pNeg 0 = 0 := by
    change -deriv φ 0 = 0
    rw [hspec.2.2.2.1, neg_zero]
  have hdpNeg_0 : 0 < deriv pNeg 0 := by
    have hneg_d : deriv pNeg 0 = -deriv (deriv φ) 0 := by
      change deriv (fun t ↦ -deriv φ t) 0 = -deriv (deriv φ) 0
      exact deriv.neg
    rw [hneg_d]
    linarith [hspec.2.2.2.2]
  have ha0 : 0 < L / 2 := by linarith [hL.out]
  have haL : L / 2 < L := by linarith [hL.out]
  have hzeros : {x ∈ Set.Ico 0 L | pNeg x = 0} = {0, L / 2} := by
    have heq : {x ∈ Set.Ico 0 L | pNeg x = 0} = {x ∈ Set.Ico 0 L | deriv φ x = 0} := by
      ext x; simp [pNeg]
    rw [heq]
    exact (deriv_signChangingPeriodicProfile_eq_zero_iff hk1 hB).1
  have hθ_eq := floquetShift_neg_eq hL.out hQ hperQ hp hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
  have hθ_pos : 0 < θ := by
    rcases lt_trichotomy θ 0 with hlt | heq | hgt
    · have hθ' : floquetShift hL.out hQ hperQ hpNeg_sol hpNeg_per
          (neg_ne_zero.mpr hspec.2.2.1)
          (normalizedFloquetSol_isHillSol hQ hpNeg_sol (neg_ne_zero.mpr hspec.2.2.1) hpNeg_0)
          (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) < 0 := by
        simpa [pNeg, θ] using hθ_eq ▸ hlt
      have hidx := (floquetInertia_of_neg_shift hQ hperQ hpNeg_sol hpNeg_per
        hpNeg_0 hdpNeg_0 ha0 haL hzeros hθ').1
      change hillNegIndex L Q = 1 at hidx
      omega
    · have hθ' : floquetShift hL.out hQ hperQ hpNeg_sol hpNeg_per
          (neg_ne_zero.mpr hspec.2.2.1)
          (normalizedFloquetSol_isHillSol hQ hpNeg_sol (neg_ne_zero.mpr hspec.2.2.1) hpNeg_0)
          (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) = 0 := by
        simpa [pNeg, θ] using hθ_eq ▸ heq
      have hidx := (floquetInertia_of_zero_shift hQ hperQ hpNeg_sol hpNeg_per
        hpNeg_0 hdpNeg_0 ha0 haL hzeros hθ').1
      change hillNegIndex L Q = 1 at hidx
      omega
    · exact hgt
  obtain ⟨hneg, hnull, hfin, _⟩ := (specprop_signChanging hk1 hkodd hB).1 hθ_pos
  have hker := ker_eq_span_deriv_of_finrank_one hQ hperQ hp hspec.2.1 hspec.2.2.1
    (by rw [linearizedHillOp_def] at hfin; exact hfin)
  have hQ'_cont : Continuous (fun x ↦ 1 - (k : ℝ) * φ x ^ (k - 1)) :=
    continuous_const.sub (continuous_const.mul
      ((isPowerWaveSol_signChangingPeriodicProfile hk1 hkodd hB).contDiff.continuous.pow (k - 1)))
  have hQ'_per : Function.Periodic (fun x ↦ 1 - (k : ℝ) * φ x ^ (k - 1)) L := fun x ↦ by
    dsimp only [φ, L]
    rw [(isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).periodic x]
  have hQ_eq' : linearizedPotential (k : ℝ) φ = fun x ↦ 1 - (k : ℝ) * φ x ^ (k - 1) :=
    (linearizedPotentialNat_eq_linearizedPotential (Nat.one_le_of_lt hk1) φ).symm.trans
      (linearizedPotentialNat_def k φ)
  have hθ_congr : θ = floquetShift hL.out hQ'_cont hQ'_per hspec.1 hspec.2.1 hspec.2.2.1
      (normalizedFloquetSol_isHillSol hQ'_cont hspec.1 hspec.2.2.1 hspec.2.2.2.1)
      (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) :=
    floquetShift_congr_pot hL.out hQ_eq' hQ hperQ hp hQ'_cont hQ'_per hspec.1
      hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
  have hderiv_at : HasDerivAt (signChangingPeriodMap k) (-θ) B := by
    rw [hθ_congr]
    exact hasDerivAt_signChangingPeriodMap hk1 hkodd hB
  have hderiv_neg : deriv (signChangingPeriodMap k) B < 0 := by
    have heq := deriv_signChangingPeriodMap_eq_neg_floquetShift hk1 hkodd hB
    dsimp only at heq
    rw [heq, ← hθ_congr]
    exact neg_lt_zero.mpr hθ_pos
  exact ⟨hneg, hnull, hfin,
    fun p hp_k ↦ hker p (by rw [← linearizedHillOp_def]; exact hp_k),
    hθ_pos, hderiv_at, hderiv_neg⟩

/-- General solution-classification form of Lemma `\label{condzero}` for any odd integer `k > 1`
and any non-constant zero-mean (equivalently sign-changing) `P`-periodic solution `φ` of
`-φ'' + φ - φ^k = 0`. -/
theorem condzero_of_isPowerWaveSol {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k) {P : ℝ}
    {φ : ℝ → ℝ} (hsol : IsPowerWaveSol (k : ℝ) φ) (hP : 0 < P) (hper : Function.Periodic φ P)
    (hzm : (∃ x₁ x₂ : ℝ, φ x₁ ≠ φ x₂) ∧ ∫ x in (0 : ℝ)..P, φ x = 0) :
    let B := powerWaveEnergy (k : ℝ) (φ 0) (deriv φ 0)
    let L := signChangingPeriodMap k B
    0 < B ∧
      IsLeastPosPeriod L φ ∧
      ∃ (_hL : Fact (0 < L))
        (hQ : Continuous (linearizedPotential (k : ℝ) φ))
        (hperQ : Function.Periodic (linearizedPotential (k : ℝ) φ) L),
        hillNegIndex L (AddCircle.liftContinuous L hQ hperQ) = 2 ∧
          hillNullity L (AddCircle.liftContinuous L hQ hperQ) = 1 ∧
          Module.finrank ℝ
            (LinearMap.ker (linearizedHillOp L (k : ℝ) φ hQ hperQ).toLinearMap) = 1 ∧
          deriv (signChangingPeriodMap k) B < 0 := by
  intro B L
  have hcl := signChangingPeriodic_classification hk1 hkodd hsol hP hper
  have hB : 0 < B := hcl.2.1.mp hzm
  obtain ⟨hleast, ⟨x₀, hx₀⟩, _⟩ := hcl.2.2 hB
  have hL : Fact (0 < L) := ⟨hleast.pos⟩
  have hQ : Continuous (linearizedPotential (k : ℝ) φ) := by
    rw [← linearizedPotentialNat_eq_linearizedPotential (Nat.one_le_of_lt hk1),
      linearizedPotentialNat_def]
    exact continuous_const.sub (continuous_const.mul (hsol.contDiff.continuous.pow (k - 1)))
  have hperQ : Function.Periodic (linearizedPotential (k : ℝ) φ) L := fun x ↦ by
    simp only [linearizedPotential_apply]
    rw [hleast.periodic x]
  refine ⟨hB, hleast, hL, hQ, hperQ, ?_⟩
  let φ₀ := signChangingPeriodicProfile k B
  have hQ₀ : Continuous (linearizedPotential (k : ℝ) φ₀) := by
    dsimp only [φ₀]
    exact continuous_linearizedPotential_signChanging hk1 hkodd hB
  have hperQ₀ : Function.Periodic (linearizedPotential (k : ℝ) φ₀) L := by
    dsimp only [φ₀, L]
    exact periodic_linearizedPotential_signChanging hk1 hB
  have hQ_eq : AddCircle.liftContinuous L hQ hperQ =
      AddCircle.liftContinuous L (hQ₀.comp (continuous_id.sub continuous_const))
        (fun x ↦ (congrArg (linearizedPotential (k : ℝ) φ₀)
          (add_sub_right_comm x L (-x₀))).trans (hperQ₀ (x - (-x₀)))) := by
    ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    simp only [AddCircle.liftContinuous_coe, linearizedPotential_apply, Function.comp_def,
      Pi.sub_apply, id_eq, sub_neg_eq_add]
    dsimp only [φ₀, B]
    rw [hx₀ x]
  have hcz := condzero hk1 hkodd hB
  have hidx_eq : hillNegIndex L (AddCircle.liftContinuous L hQ hperQ) =
      hillNegIndex L (AddCircle.liftContinuous L hQ₀ hperQ₀) := by
    rw [hQ_eq]; exact HillOperator.hillNegIndex_translate hQ₀ hperQ₀ (-x₀)
  have hnull_eq : hillNullity L (AddCircle.liftContinuous L hQ hperQ) =
      hillNullity L (AddCircle.liftContinuous L hQ₀ hperQ₀) := by
    rw [hQ_eq]; exact HillOperator.hillNullity_translate hQ₀ hperQ₀ (-x₀)
  refine ⟨hidx_eq.trans hcz.1, hnull_eq.trans hcz.2.1, ?_, hcz.2.2.2.2.2.2⟩
  rw [linearizedHillOp_def, finrank_ker_hillOp_eq_hillNullity, hnull_eq]
  exact hcz.2.1

end Papers.arxiv_2212_07561
