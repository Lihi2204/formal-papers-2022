/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arzu Ahmadova, Nazim I. Mahmudov,
   "Mean-field type discrete stochastic linear quadratic optimal control problems",
   arXiv:2210.01804 (v1), https://arxiv.org/abs/2210.01804. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01804.Adjoint

/-!
# Coupled Riccati Decoupling of the Backward Adjoint Process and Method Equivalence

Riccati decoupling representation of the backward stochastic adjoint process along the optimal
mean-field trajectory and equivalence between the Hamiltonian derivative method and the coupled
Riccati expectation-decomposition synthesis (`arXiv:2210.01804v1`, proof of `\label{lqp}` and
Remark 3):

- Backward induction proof (`adjointProcess_stdOptimal_ae_eq`) that along
  `stdOptimalFeedbackControl`, the adjoint process satisfies
  $$p_k =^{\mathrm{a.e.}} -P_k (\widehat{x}_k - \mathbf{E}\widehat{x}_k) -
  \Pi_k \mathbf{E}\widehat{x}_k.$$
- Method-equivalence theorem (`remark3_hamiltonian_riccati_equivalence`) linking global optimality,
  Hamiltonian stationarity, and coupled Riccati state-and-mean feedback synthesis.

## Main declarations

- `Papers.arxiv_2210_01804.adjointProcess_stdOptimal_ae_eq`,
  `Papers.arxiv_2210_01804.remark3_hamiltonian_riccati_equivalence`.

## Source correspondence

- Proof of `\label{lqp}` (`main.tex:256-275`): Riccati decoupling ansatz
  `adjointProcess_stdOptimal_ae_eq`.
- Remark 3 (`main.tex:277-279`): `remark3_hamiltonian_riccati_equivalence`, proving equivalence
  between the Hamiltonian derivative method and the expectation-decomposition Riccati method.

## Formalization Notes

In `main.tex:257-273`, omitting the minus sign in $p_k = -P_k (x_k - \mathbf{E}x_k) - \Pi_k
\mathbf{E}x_k$ flipped the Schur-complement sign in `\eqref{ricc}` from `-` to `+` and collapsed
$(P_k, \Pi_k)$ into a single matrix. `adjointProcess_stdOptimal_ae_eq` proves the exact two-matrix
decoupling identity with the `-` signs intact.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2210_01804

private lemma integral_toEuclideanLin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) {f : Ω → EuclideanSpace ℝ (Fin n)} (hf : Integrable f P) :
    ∫ ω, M.toEuclideanLin (f ω) ∂P = M.toEuclideanLin (∫ ω, f ω ∂P) :=
  M.toEuclideanLin.toContinuousLinearMap.integral_comp_comm hf

private lemma integral_fluct_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {z : Ω → EuclideanSpace ℝ (Fin m)}
    (hz : Integrable z P) :
    ∫ ω, (z ω - ∫ ω', z ω' ∂P) ∂P = 0 := by
  rw [integral_sub hz (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

private lemma condExp_smul_scalarNoise_zero_of_l2 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ}
    {N n : ℕ} {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w) {k : ℕ} (hk : k < N)
    {z : Ω → EuclideanSpace ℝ (Fin n)} (hz : InFilteredL2 P ℱ k z) :
    P[fun ω ↦ w (k + 1) ω • z ω | ℱ k] =ᵐ[P] 0 := by
  let evalj (j : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  have hwz_int := (inFilteredL2_smul_scalarNoise hw hk hz).integrable
  have hw2 : MemLp (w (k + 1)) 2 P := (hw.2.1 k hk).mono_exponent (by norm_num)
  have hw_int : Integrable (w (k + 1)) P := hw2.integrable one_le_two
  have hcoord : ∀ j : Fin n,
      (fun ω ↦ (P[fun ω' ↦ w (k + 1) ω' • z ω' | ℱ k] ω) j) =ᵐ[P] 0 := by
    intro j
    have hcomp := (evalj j).comp_condExp_comm hwz_int (m := ℱ k)
    have hzj_meas : StronglyMeasurable[ℱ k] (fun ω ↦ z ω j) :=
      (evalj j).continuous.comp_stronglyMeasurable hz.1
    have hmul_int : Integrable (fun ω ↦ z ω j * w (k + 1) ω) P :=
      (hz.2.continuousLinearMap_comp (evalj j)).integrable_mul hw2
    have hpull := condExp_mul_of_stronglyMeasurable_left hzj_meas hmul_int hw_int
    have hswap : (fun ω ↦ evalj j (w (k + 1) ω • z ω)) = fun ω ↦ z ω j * w (k + 1) ω := by
      ext ω
      change w (k + 1) ω * z ω j = z ω j * w (k + 1) ω
      ring
    filter_upwards [hcomp, hpull, hw.2.2.1 k hk] with ω h₁ h₂ h₃
    change (evalj j ∘ P[fun ω' ↦ w (k + 1) ω' • z ω' | ℱ k]) ω = 0
    rw [h₁]
    change P[fun ω' ↦ evalj j (w (k + 1) ω' • z ω') | ℱ k] ω = 0
    rw [hswap]
    change P[(fun ω' ↦ z ω' j) * w (k + 1) | ℱ k] ω = 0
    rw [h₂, Pi.mul_apply, h₃, Pi.zero_apply, mul_zero]
  have hall := ae_all_iff.mpr hcoord
  filter_upwards [hall] with ω hω
  apply WithLp.ofLp_injective 2
  ext j
  exact hω j

private lemma condExp_sq_scalarNoise_smul_of_l2 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ}
    {N n : ℕ} {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w) {k : ℕ} (hk : k < N)
    {z : Ω → EuclideanSpace ℝ (Fin n)} (hz : InFilteredL2 P ℱ k z) :
    P[fun ω ↦ (w (k + 1) ω) ^ 2 • z ω | ℱ k] =ᵐ[P] fun ω ↦ h • z ω := by
  let evalj (j : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  have hw2 : MemLp (w (k + 1)) 2 P := (hw.2.1 k hk).mono_exponent (by norm_num)
  have hw_sq_int : Integrable (fun ω ↦ (w (k + 1) ω) ^ 2) P := hw2.integrable_sq
  have hw2z_int : Integrable (fun ω ↦ (w (k + 1) ω) ^ 2 • z ω) P := by
    have hcoord_int : ∀ j : Fin n, Integrable (fun ω ↦ z ω j * (w (k + 1) ω) ^ 2) P := fun j ↦
      integrable_mul_of_condExp_const (ℱ.le k)
        ((evalj j).continuous.comp_stronglyMeasurable hz.1)
        ((hz.2.continuousLinearMap_comp (evalj j)).integrable one_le_two)
        (fun _ ↦ sq_nonneg _) hw_sq_int (hw.2.2.2 k hk)
    have hpi : Integrable (fun ω ↦ ((w (k + 1) ω) ^ 2 • z ω).ofLp) P := by
      rw [integrable_pi_iff]
      intro j
      refine (hcoord_int j).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      change z ω j * (w (k + 1) ω) ^ 2 = (w (k + 1) ω) ^ 2 * z ω j
      ring
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.integrable_comp_iff.mpr hpi
  have hcoord : ∀ j : Fin n,
      (fun ω ↦ (P[fun ω' ↦ (w (k + 1) ω') ^ 2 • z ω' | ℱ k] ω) j) =ᵐ[P]
        fun ω ↦ h * z ω j := by
    intro j
    have hcomp := (evalj j).comp_condExp_comm hw2z_int (m := ℱ k)
    have hzj_meas : StronglyMeasurable[ℱ k] (fun ω ↦ z ω j) :=
      (evalj j).continuous.comp_stronglyMeasurable hz.1
    have hmul_int : Integrable (fun ω ↦ z ω j * (w (k + 1) ω) ^ 2) P :=
      integrable_mul_of_condExp_const (ℱ.le k) hzj_meas
        ((hz.2.continuousLinearMap_comp (evalj j)).integrable one_le_two)
        (fun _ ↦ sq_nonneg _) hw_sq_int (hw.2.2.2 k hk)
    have hpull := condExp_mul_of_stronglyMeasurable_left hzj_meas hmul_int hw_sq_int
    have hswap : (fun ω ↦ evalj j ((w (k + 1) ω) ^ 2 • z ω)) =
        fun ω ↦ z ω j * (w (k + 1) ω) ^ 2 := by
      ext ω
      change (w (k + 1) ω) ^ 2 * z ω j = z ω j * (w (k + 1) ω) ^ 2
      ring
    filter_upwards [hcomp, hpull, hw.2.2.2 k hk] with ω h₁ h₂ h₃
    change (evalj j ∘ P[fun ω' ↦ (w (k + 1) ω') ^ 2 • z ω' | ℱ k]) ω = h * z ω j
    rw [h₁]
    change P[fun ω' ↦ evalj j ((w (k + 1) ω') ^ 2 • z ω') | ℱ k] ω = h * z ω j
    rw [hswap]
    change P[(fun ω' ↦ z ω' j) * (fun ω' ↦ (w (k + 1) ω') ^ 2) | ℱ k] ω = h * z ω j
    rw [h₂, Pi.mul_apply, h₃, mul_comm]
  have hall := ae_all_iff.mpr hcoord
  filter_upwards [hall] with ω hω
  apply WithLp.ofLp_injective 2
  ext j
  exact hω j

private lemma twoWeightRiccatiStep_feedback_form {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin r) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ)
    {P PiMat : Matrix (Fin n) (Fin n) ℝ}
    (hPsymm : P.IsSymm) (hPisymm : PiMat.IsSymm) :
    twoWeightRiccatiStep M B L D S U h P PiMat =
      let K := twoWeightGain M B L D U h P PiMat
      S + Mᵀ * PiMat * (M + B * K) + h • (Lᵀ * P * (L + D * K)) := by
  rw [twoWeightRiccatiStep_def, twoWeightGain_def]
  have hHT : (twoWeightCross M B L D h P PiMat)ᵀ = Mᵀ * PiMat * B + h • (Lᵀ * P * D) := by
    rw [twoWeightCross_def]
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hPsymm.eq, hPisymm.eq, Matrix.mul_assoc]
  rw [hHT]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_add,
    Matrix.add_mul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply,
    Matrix.mul_assoc, smul_eq_mul]
  ring

/-- Exact decoupling representation of the backward stochastic adjoint process along the optimal
mean-field trajectory $\widehat{x}$:
$$p_k =^{\mathrm{a.e.}} -P_k (\widehat{x}_k - \mathbf{E}\widehat{x}_k) -
\Pi_k \mathbf{E}\widehat{x}_k.$$ -/
theorem adjointProcess_stdOptimal_ae_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} (hh : 0 ≤ h)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    let uhat := stdOptimalFeedbackControl P A Abar B C Cbar D Q Qbar QN R h w ξ
    let xhat := stateTrajectory P A Abar B C Cbar D w ξ uhat
    ∀ k ≤ N,
      adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ uhat k =ᵐ[P]
        fun ω ↦
          -((fluctRiccati A B C D Q QN R h k).toEuclideanLin
              (xhat k ω - ∫ ω', xhat k ω' ∂P)) -
          (stdMeanRiccati A Abar B C Cbar D Q Qbar QN R h k).toEuclideanLin
            (∫ ω', xhat k ω' ∂P) := by
  dsimp only
  let uhat := stdOptimalFeedbackControl P A Abar B C Cbar D Q Qbar QN R h w ξ
  let xhat := stateTrajectory P A Abar B C Cbar D w ξ uhat
  have huhat : IsAdmissibleControl P ℱ N r uhat :=
    isAdmissibleControl_stdOptimalFeedbackControl A Abar B C Cbar D Q Qbar QN R hw ξ
  suffices haux : ∀ m ≤ N,
      adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ uhat (N - m) =ᵐ[P]
        fun ω ↦
          -((fluctRiccati A B C D Q QN R h (N - m)).toEuclideanLin
              (xhat (N - m) ω - ∫ ω', xhat (N - m) ω' ∂P)) -
          (stdMeanRiccati A Abar B C Cbar D Q Qbar QN R h (N - m)).toEuclideanLin
            (∫ ω', xhat (N - m) ω' ∂P) by
    intro k hk
    have hm_le : N - k ≤ N := Nat.sub_le N k
    have hk_eq : N - (N - k) = k := by omega
    simpa [hk_eq] using haux (N - k) hm_le
  intro m hm
  induction m with
  | zero =>
    rw [Nat.sub_zero]
    filter_upwards with ω
    dsimp only [xhat]
    rw [adjointProcess_terminal, fluctRiccati_terminal, stdMeanRiccati_terminal]
    simp [map_sub]
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hm
    let k := N - (m + 1)
    have hk_lt : k < N := by
      dsimp only [k]
      omega
    let idx : Fin N := ⟨k, hk_lt⟩
    have hsucc_eq : N - m = k + 1 := by
      dsimp only [k]
      omega
    have ih_next : adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ uhat (k + 1) =ᵐ[P]
        fun ω ↦
          -((fluctRiccati A B C D Q QN R h (k + 1)).toEuclideanLin
              (xhat (k + 1) ω - ∫ ω', xhat (k + 1) ω' ∂P)) -
          (stdMeanRiccati A Abar B C Cbar D Q Qbar QN R h (k + 1)).toEuclideanLin
            (∫ ω', xhat (k + 1) ω' ∂P) := by
      simpa [hsucc_eq] using ih hm_lt.le
    let Pnext := fluctRiccati A B C D Q QN R h (k + 1)
    let Pinext := stdMeanRiccati A Abar B C Cbar D Q Qbar QN R h (k + 1)
    let Kk := fluctGain A B C D Q QN R h idx
    let Kbark := stdMeanGain A Abar B C Cbar D Q Qbar QN R h idx
    let exk := ∫ ω', xhat k ω' ∂P
    let xtilde : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ xhat k ω - exk
    have hxhat_k : InFilteredL2 P ℱ k (xhat k) :=
      inFilteredL2_stateTrajectory P ℱ A Abar B C Cbar D hw ξ huhat hk_lt.le
    have hxtilde : InFilteredL2 P ℱ k xtilde := hxhat_k.sub (inFilteredL2_const P ℱ k exk)
    have huhat_idx_eq : ∀ ω, uhat idx ω =
        Kk.toEuclideanLin (xtilde ω) + Kbark.toEuclideanLin exk := by
      intro ω
      dsimp only [uhat, xtilde, exk, xhat, Kk, Kbark]
      rw [stdOptimalFeedbackControl_def, stateTrajectory_optimalFeedbackControl,
        optimalFeedbackControl_def, stdMeanGain_def]
    have heuk : ∫ ω', uhat idx ω' ∂P = Kbark.toEuclideanLin exk := by
      have hpt : uhat idx = fun ω ↦ Kk.toEuclideanLin (xtilde ω) + Kbark.toEuclideanLin exk :=
        funext huhat_idx_eq
      rw [hpt, integral_add (hxtilde.toEuclideanLin Kk).integrable (integrable_const _),
        integral_toEuclideanLin Kk hxtilde.integrable,
        integral_fluct_eq_zero hxhat_k.integrable, map_zero, zero_add, integral_const,
        probReal_univ, one_smul]
    have hex_succ : ∫ ω', xhat (k + 1) ω' ∂P =
        (A idx + Abar idx + B idx * Kbark).toEuclideanLin exk := by
      dsimp only [xhat]
      rw [integral_stateTrajectory_succ A Abar B C Cbar D hw ξ huhat hk_lt]
      change (A idx + Abar idx).toEuclideanLin exk +
          (B idx).toEuclideanLin (∫ ω, uhat idx ω ∂P) =
        (A idx + Abar idx + B idx * Kbark).toEuclideanLin exk
      rw [heuk]
      simp [Matrix.toEuclideanLin, LinearMap.add_apply, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply, map_add, add_assoc]
    let Yopt : Ω → EuclideanSpace ℝ (Fin n) :=
      fun ω ↦ (A idx + B idx * Kk).toEuclideanLin (xtilde ω)
    let Zopt : Ω → EuclideanSpace ℝ (Fin n) :=
      fun ω ↦ (C idx + D idx * Kk).toEuclideanLin (xtilde ω) +
        (C idx + Cbar idx + D idx * Kbark).toEuclideanLin exk
    have hYopt : InFilteredL2 P ℱ k Yopt := hxtilde.toEuclideanLin (A idx + B idx * Kk)
    have hZopt : InFilteredL2 P ℱ k Zopt :=
      (hxtilde.toEuclideanLin (C idx + D idx * Kk)).add
        (inFilteredL2_const P ℱ k ((C idx + Cbar idx + D idx * Kbark).toEuclideanLin exk))
    have hxfluct_succ : ∀ ω, xhat (k + 1) ω - ∫ ω', xhat (k + 1) ω' ∂P =
        Yopt ω + w (k + 1) ω • Zopt ω := by
      intro ω
      dsimp only [xhat]
      rw [stateTrajectory_succ_of_lt P A Abar B C Cbar D w ξ uhat hk_lt ω]
      change (A idx).toEuclideanLin (xhat k ω) + (Abar idx).toEuclideanLin exk +
          (B idx).toEuclideanLin (uhat idx ω) +
          w (k + 1) ω • ((C idx).toEuclideanLin (xhat k ω) + (Cbar idx).toEuclideanLin exk +
            (D idx).toEuclideanLin (uhat idx ω)) -
          ∫ ω', xhat (k + 1) ω' ∂P = Yopt ω + w (k + 1) ω • Zopt ω
      rw [huhat_idx_eq ω, hex_succ]
      dsimp only [Yopt, Zopt, xtilde]
      simp only [Matrix.toEuclideanLin, map_add, map_sub, LinearMap.add_apply,
        Matrix.toLpLin_mul_same, LinearMap.comp_apply, smul_add, smul_sub]
      abel
    let q_rhs : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      -(Pnext.toEuclideanLin (Yopt ω)) -
        Pinext.toEuclideanLin ((A idx + Abar idx + B idx * Kbark).toEuclideanLin exk) -
        w (k + 1) ω • (Pnext.toEuclideanLin (Zopt ω))
    have hpnext_ae_qrhs :
        adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ uhat (k + 1) =ᵐ[P] q_rhs := by
      filter_upwards [ih_next] with ω hω
      rw [hω, hxfluct_succ ω, hex_succ]
      dsimp only [q_rhs, Pnext, Pinext]
      simp only [map_add, map_smul]
      abel
    let det_drift : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      -(Pnext.toEuclideanLin (Yopt ω)) -
        Pinext.toEuclideanLin ((A idx + Abar idx + B idx * Kbark).toEuclideanLin exk)
    have hdet_l2 : InFilteredL2 P ℱ k det_drift := by
      have h0 := ((inFilteredL2_const P ℱ k (0 : EuclideanSpace ℝ (Fin n))).sub
        (hYopt.toEuclideanLin Pnext)).sub
        (inFilteredL2_const P ℱ k
          (Pinext.toEuclideanLin ((A idx + Abar idx + B idx * Kbark).toEuclideanLin exk)))
      have heq : det_drift = fun ω ↦
          ((0 : EuclideanSpace ℝ (Fin n)) - Pnext.toEuclideanLin (Yopt ω)) -
            Pinext.toEuclideanLin ((A idx + Abar idx + B idx * Kbark).toEuclideanLin exk) := by
        funext ω
        simp [det_drift]
      rw [heq]
      exact h0
    have hPZ_l2 : InFilteredL2 P ℱ k (fun ω ↦ Pnext.toEuclideanLin (Zopt ω)) :=
      hZopt.toEuclideanLin Pnext
    have hcond_p : P[adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ uhat (k + 1) | ℱ k] =ᵐ[P]
        det_drift := by
      have h1 := condExp_congr_ae (m := ℱ k) hpnext_ae_qrhs
      have hq_eq : q_rhs = det_drift -
          fun ω ↦ w (k + 1) ω • (Pnext.toEuclideanLin (Zopt ω)) := rfl
      rw [hq_eq] at h1
      have hsub := condExp_sub hdet_l2.integrable
        (inFilteredL2_smul_scalarNoise hw hk_lt hPZ_l2).integrable (ℱ k)
      have hdet_self : P[det_drift | ℱ k] = det_drift :=
        condExp_of_stronglyMeasurable (ℱ.le k) hdet_l2.1 hdet_l2.integrable
      have hnoise0 := condExp_smul_scalarNoise_zero_of_l2 hw hk_lt hPZ_l2
      filter_upwards [h1, hsub, hnoise0] with ω ha hb hc
      rw [ha, hb, Pi.sub_apply, hdet_self, hc, Pi.zero_apply, sub_zero]
    have hexp_p : ∫ ω',
          adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ uhat (k + 1) ω' ∂P =
        -(Pinext.toEuclideanLin ((A idx + Abar idx + B idx * Kbark).toEuclideanLin exk)) := by
      rw [← integral_condExp (ℱ.le k), integral_congr_ae hcond_p]
      have hY_zero : ∫ ω, Pnext.toEuclideanLin (Yopt ω) ∂P = 0 := by
        rw [integral_toEuclideanLin Pnext hYopt.integrable]
        dsimp only [Yopt]
        rw [integral_toEuclideanLin (A idx + B idx * Kk) hxtilde.integrable,
          integral_fluct_eq_zero hxhat_k.integrable, map_zero, map_zero]
      have hneg_int : Integrable (fun ω ↦ -(Pnext.toEuclideanLin (Yopt ω))) P :=
        (hYopt.toEuclideanLin Pnext).integrable.neg
      have hpt_det : det_drift = fun ω ↦ -(Pnext.toEuclideanLin (Yopt ω)) +
          (-(Pinext.toEuclideanLin ((A idx + Abar idx + B idx * Kbark).toEuclideanLin exk))) := by
        ext ω j
        simp [det_drift, sub_eq_add_neg]
      rw [hpt_det]
      dsimp only
      rw [integral_add hneg_int (integrable_const _),
        integral_neg, hY_zero, neg_zero, zero_add, integral_const, probReal_univ, one_smul]
    have hwp_ae : (fun ω ↦ w (k + 1) ω •
          adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ uhat (k + 1) ω) =ᵐ[P]
        ((fun ω ↦ w (k + 1) ω • det_drift ω) -
          fun ω ↦ (w (k + 1) ω) ^ 2 • (Pnext.toEuclideanLin (Zopt ω))) := by
      filter_upwards [hpnext_ae_qrhs] with ω hω
      rw [hω]
      dsimp only [q_rhs, det_drift]
      change w (k + 1) ω • (det_drift ω - w (k + 1) ω • Pnext.toEuclideanLin (Zopt ω)) =
        w (k + 1) ω • det_drift ω - (w (k + 1) ω) ^ 2 • Pnext.toEuclideanLin (Zopt ω)
      rw [smul_sub, smul_smul, sq]
    have hcond_wp : P[fun ω ↦ w (k + 1) ω •
          adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ uhat (k + 1) ω | ℱ k] =ᵐ[P]
        fun ω ↦ -(h • Pnext.toEuclideanLin (Zopt ω)) := by
      have h1 := condExp_congr_ae (m := ℱ k) hwp_ae
      have hw_det_int := (inFilteredL2_smul_scalarNoise hw hk_lt hdet_l2).integrable
      have hw2_PZ_int :
          Integrable (fun ω ↦ (w (k + 1) ω) ^ 2 • Pnext.toEuclideanLin (Zopt ω)) P := by
        have hpnext_l2 := inFilteredL2_adjointProcess hh A Abar B C Cbar D Q Qbar QN 0 hw ξ huhat
          (Nat.succ_le_of_lt hk_lt)
        have htot_int := (inFilteredL2_condExp_smul_scalarNoise hh hw hk_lt hpnext_l2.2).2
        have hdiff_ae : (fun ω ↦ (w (k + 1) ω) ^ 2 • Pnext.toEuclideanLin (Zopt ω)) =ᵐ[P]
            fun ω ↦ w (k + 1) ω • det_drift ω -
              w (k + 1) ω •
                adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ uhat (k + 1) ω := by
          filter_upwards [hwp_ae] with ω hω
          rw [hω, Pi.sub_apply, sub_sub_cancel]
        exact (hw_det_int.sub htot_int).congr hdiff_ae.symm
      have hsub := condExp_sub hw_det_int hw2_PZ_int (ℱ k)
      have hn1 := condExp_smul_scalarNoise_zero_of_l2 hw hk_lt hdet_l2
      have hn2 := condExp_sq_scalarNoise_smul_of_l2 hw hk_lt hPZ_l2
      filter_upwards [h1, hsub, hn1, hn2] with ω ha hb hc hd
      rw [ha, hb, Pi.sub_apply, hc, Pi.zero_apply, hd, zero_sub]
    have hexp_wp : ∫ ω', w (k + 1) ω' •
          adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ uhat (k + 1) ω' ∂P =
        -(h • Pnext.toEuclideanLin
          ((C idx + Cbar idx + D idx * Kbark).toEuclideanLin exk)) := by
      rw [← integral_condExp (ℱ.le k), integral_congr_ae hcond_wp]
      have hZ_mean : ∫ ω, Pnext.toEuclideanLin (Zopt ω) ∂P =
          Pnext.toEuclideanLin ((C idx + Cbar idx + D idx * Kbark).toEuclideanLin exk) := by
        rw [integral_toEuclideanLin Pnext hZopt.integrable]
        dsimp only [Zopt]
        rw [integral_add (hxtilde.toEuclideanLin (C idx + D idx * Kk)).integrable
            (integrable_const _),
          integral_toEuclideanLin (C idx + D idx * Kk) hxtilde.integrable,
          integral_fluct_eq_zero hxhat_k.integrable, map_zero, zero_add, integral_const,
          probReal_univ, one_smul]
      have hpt : (fun ω ↦ -(h • Pnext.toEuclideanLin (Zopt ω))) =
          fun ω ↦ (-h) • Pnext.toEuclideanLin (Zopt ω) := by
        ext ω j
        simp
      rw [hpt, integral_smul, hZ_mean, neg_smul]
    have hPnext_symm : Pnext.IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (posSemidef_fluctRiccati A B C D hJ hh (k + 1)).isHermitian
    have hPinext_symm : Pinext.IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp
        (posSemidef_stdMeanRiccati A Abar B C Cbar D hJ hh (k + 1)).isHermitian
    have hPk_fb : fluctRiccati A B C D Q QN R h k =
        Q idx + (A idx)ᵀ * Pnext * (A idx + B idx * Kk) +
          h • ((C idx)ᵀ * Pnext * (C idx + D idx * Kk)) := by
      rw [fluctRiccati_step A B C D Q QN R h hk_lt,
        twoWeightRiccatiStep_feedback_form (A idx) (B idx) (C idx) (D idx) (Q idx) (R idx) h
          hPnext_symm hPnext_symm]
      rfl
    have hPik_fb : stdMeanRiccati A Abar B C Cbar D Q Qbar QN R h k =
        (Q idx + Qbar idx) +
          (A idx + Abar idx)ᵀ * Pinext * (A idx + Abar idx + B idx * Kbark) +
          h • ((C idx + Cbar idx)ᵀ * Pnext * (C idx + Cbar idx + D idx * Kbark)) := by
      have hPinext_symm' :
          (meanRiccati A Abar B C Cbar D Q Qbar QN 0 R (fun _ ↦ 0) h (k + 1)).IsSymm :=
        hPinext_symm
      rw [stdMeanRiccati_def, meanRiccati_step A Abar B C Cbar D Q Qbar QN 0 R (fun _ ↦ 0) h hk_lt]
      dsimp only
      rw [twoWeightRiccatiStep_feedback_form (A idx + Abar idx) (B idx) (C idx + Cbar idx) (D idx)
          (Q idx + Qbar idx) (R idx + 0) h hPnext_symm hPinext_symm']
      rfl
    filter_upwards [hcond_p, hcond_wp] with ω hcp_ω hcwp_ω
    rw [adjointProcess_step P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ uhat hk_lt ω]
    change (A idx)ᵀ.toEuclideanLin
          (P[adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ uhat (k + 1) | ℱ k] ω) +
        (Abar idx)ᵀ.toEuclideanLin
          (∫ ω', adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ uhat (k + 1) ω' ∂P) +
        (C idx)ᵀ.toEuclideanLin
          (P[fun ω' ↦ w (k + 1) ω' •
            adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ uhat (k + 1) ω' | ℱ k] ω) +
        (Cbar idx)ᵀ.toEuclideanLin
          (∫ ω', w (k + 1) ω' •
            adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ uhat (k + 1) ω' ∂P) -
        (Q idx).toEuclideanLin (xhat k ω) -
        (Qbar idx).toEuclideanLin exk =
      -((fluctRiccati A B C D Q QN R h k).toEuclideanLin (xtilde ω)) -
        (stdMeanRiccati A Abar B C Cbar D Q Qbar QN R h k).toEuclideanLin exk
    have hx_split : xhat k ω = xtilde ω + exk := (sub_add_cancel (xhat k ω) exk).symm
    rw [hcp_ω, hexp_p, hcwp_ω, hexp_wp, hx_split, hPk_fb, hPik_fb]
    dsimp only [det_drift, Yopt, Zopt]
    simp only [Matrix.transpose_add, Matrix.toEuclideanLin, map_add, map_neg, map_sub, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      smul_add]
    abel

/-- Equivalence between the Hamiltonian adjoint stationarity characterization and the coupled
Riccati state-and-mean feedback synthesis: for any admissible control $u$, the following are
equivalent:
1. $u$ is an optimal control for Problem `(MF-LQ)` (`IsOptimalControl`),
2. $u$ satisfies the backward-adjoint Hamiltonian stationarity condition
   (`IsHamiltonianStationary`),
3. $u_k =^{\mathrm{a.e.}} \widehat{u}_k$ (`stdOptimalFeedbackControl`) for every
   $k \in \mathrm{Fin}\ N$. -/
theorem remark3_hamiltonian_riccati_equivalence {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} (hh : 0 ≤ h)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n))
    {u : Fin N → Ω → EuclideanSpace ℝ (Fin r)} (hu : IsAdmissibleControl P ℱ N r u) :
    (IsOptimalControl P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u ↔
      IsHamiltonianStationary P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u) ∧
    (IsHamiltonianStationary P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u ↔
      ∀ k : Fin N, u k =ᵐ[P]
        stdOptimalFeedbackControl P A Abar B C Cbar D Q Qbar QN R h w ξ k) := by
  have h1 := isOptimalControl_iff_isHamiltonianStationary hh A Abar B C Cbar D hJ hw ξ hu
  have h2 := isOptimalControl_iff_ae_eq_stdOptimalFeedbackControl hh A Abar B C Cbar D hJ hw ξ u
  refine ⟨h1, ?_⟩
  rw [← h1, h2]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hu, h⟩⟩

end Papers.arxiv_2210_01804
