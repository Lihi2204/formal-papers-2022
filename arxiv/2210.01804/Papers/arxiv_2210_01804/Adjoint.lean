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

public import Papers.arxiv_2210_01804.Optimality

/-!
# Backward Stochastic Adjoint Equation, Hamiltonian Stationarity, and Method Equivalence

Discrete-time mean-field Pontryagin adjoint equation, Hamiltonian stationarity characterization of
optimal controls, and equivalence between the Hamiltonian derivative method and the coupled Riccati
expectation-decomposition synthesis (`arXiv:2210.01804v1`, proof of `\label{lqp}` and Remark 3):

- Conditional AM-GM $L^2$ regularity (`inFilteredL2_condExp_smul_scalarNoise`) showing that
  $g \mapsto \mathbf{E}[w_{k+1} g \mid \mathfrak{F}_k]$ maps $L^2(\Omega, \mathbb{R}^n)$ into
  $L^2(\Omega, \mathfrak{F}_k, \mathbb{R}^n)$.
- Backward stochastic adjoint process `adjointProcess` ($p_k$) and Hamiltonian control gradient
  `hamiltonianGrad`, together with the stationarity predicate `IsHamiltonianStationary`.
- Exact adjoint duality and first-variation expansion (`costFunctional_sub_eq_hamiltonianGrad_add`),
  proving that under `AssumptionJ` an admissible control $u$ is optimal for Problem `(MF-LQ)` if and
  only if it satisfies `IsHamiltonianStationary` (`isOptimalControl_iff_isHamiltonianStationary`).

## Main declarations

- `Papers.arxiv_2210_01804.inFilteredL2_condExp_smul_scalarNoise`.
- `Papers.arxiv_2210_01804.adjointProcess`,
  `Papers.arxiv_2210_01804.inFilteredL2_adjointProcess`,
  `Papers.arxiv_2210_01804.isPredictable_adjointProcess`.
- `Papers.arxiv_2210_01804.hamiltonianGrad`,
  `Papers.arxiv_2210_01804.IsHamiltonianStationary`,
  `Papers.arxiv_2210_01804.costFunctional_sub_eq_hamiltonianGrad_add`,
  `Papers.arxiv_2210_01804.isOptimalControl_iff_isHamiltonianStationary`,
  `Papers.arxiv_2210_01804.isHamiltonianStationary_stdOptimalFeedbackControl`.

## Source correspondence

- Proof of `\label{lqp}` (`main.tex:162-276`): backward adjoint recursion `adjointProcess`
  (`main.tex:171-179, 234-238`) and Hamiltonian stationarity condition `hamiltonianGrad` and
  `IsHamiltonianStationary` (`main.tex:165-168`).
- Remark 3 (`main.tex:277-279`): `isOptimalControl_iff_isHamiltonianStationary`.

## Formalization Notes

In `main.tex:172-178`, the adjoint terminal index is written $N + 1$ instead of $N$ and diffusion
matrices are denoted $B_k^j, \overline{B}_k^j$ before reverting to $C_N, \overline{C}_N$ on lines
`236-238`; in `main.tex:257-273`, dropping the minus sign in $p_k = -P_k (x_k - \mathbf{E}x_k) -
\Pi_k \mathbf{E}x_k$ introduced the `+` sign in `\eqref{ricc}`. `adjointProcess` uses the terminal
horizon $N$, diffusion coefficients $C_k, \overline{C}_k$, and exact mean-field decoupling sign.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2210_01804

private lemma integral_add₃ {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} {f₁ f₂ f₃ : Ω → E}
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P) :
    ∫ ω, f₁ ω + f₂ ω + f₃ ω ∂P = (∫ ω, f₁ ω ∂P) + (∫ ω, f₂ ω ∂P) + ∫ ω, f₃ ω ∂P := by
  have h₁₂ : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂]

private lemma integral_add₄ {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} {f₁ f₂ f₃ f₄ : Ω → E}
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P)
    (h₄ : Integrable f₄ P) :
    ∫ ω, f₁ ω + f₂ ω + f₃ ω + f₄ ω ∂P =
      (∫ ω, f₁ ω ∂P) + (∫ ω, f₂ ω ∂P) + (∫ ω, f₃ ω ∂P) + ∫ ω, f₄ ω ∂P := by
  have h₁₂₃ : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) P := (h₁.add h₂).add h₃
  rw [integral_add h₁₂₃ h₄, integral_add₃ h₁ h₂ h₃]

/-! ### Conditional $L^2$ regularity of noise-weighted conditional expectations -/

private lemma sq_clamp_le_mul (M : ℝ) (hM : 0 ≤ M) (y : ℝ) :
    (max (-M) (min M y)) ^ 2 ≤ max (-M) (min M y) * y := by
  by_cases hy1 : M ≤ y
  · have hmin : min M y = M := min_eq_left hy1
    have hmax : max (-M) M = M := max_eq_right (by linarith)
    rw [hmin, hmax]
    nlinarith
  · push Not at hy1
    by_cases hy2 : y ≤ -M
    · have hmin : min M y = y := min_eq_right hy1.le
      have hmax : max (-M) y = -M := max_eq_left hy2
      rw [hmin, hmax]
      nlinarith
    · push Not at hy2
      have hmin : min M y = y := min_eq_right hy1.le
      have hmax : max (-M) y = y := max_eq_right hy2.le
      rw [hmin, hmax, sq]

private lemma memLp_two_condExp_mul_scalarNoise {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} (hh : 0 ≤ h)
    {N : ℕ} {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w) {k : ℕ} (hk : k < N)
    {g : Ω → ℝ} (hg : MemLp g 2 P) :
    MemLp (P[fun ω ↦ w (k + 1) ω * g ω | ℱ k]) 2 P := by
  rcases hw with ⟨_, hw_lp4, _, hw_var⟩
  have hw2 : MemLp (w (k + 1)) 2 P := (hw_lp4 k hk).mono_exponent (by norm_num)
  have hwg_int : Integrable (fun ω ↦ w (k + 1) ω * g ω) P := hw2.integrable_mul hg
  set Y : Ω → ℝ := P[fun ω ↦ w (k + 1) ω * g ω | ℱ k]
  have hY_meas : StronglyMeasurable[ℱ k] Y := stronglyMeasurable_condExp
  have hY_ae : AEStronglyMeasurable Y P := (hY_meas.mono (ℱ.le k)).aestronglyMeasurable
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · have hw_sq_int : Integrable (fun ω ↦ (w (k + 1) ω) ^ 2) P := hw2.integrable_sq
    have hint0 : ∫ ω, (w (k + 1) ω) ^ 2 ∂P = 0 := by
      rw [← integral_condExp (ℱ.le k), integral_congr_ae (hw_var k hk)]
      simp
    have hw_sq_ae : (fun ω ↦ (w (k + 1) ω) ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _) hw_sq_int).mp hint0
    have hwg_ae : (fun ω ↦ w (k + 1) ω * g ω) =ᵐ[P] 0 := by
      filter_upwards [hw_sq_ae] with ω hω
      have hw0 : w (k + 1) ω = 0 := sq_eq_zero_iff.mp hω
      simp [hw0]
    have hY_zero : Y =ᵐ[P] 0 :=
      (condExp_congr_ae hwg_ae).trans (by simp)
    exact (memLp_const (0 : ℝ)).ae_eq hY_zero.symm
  · refine (memLp_two_iff_integrable_sq hY_ae).mpr ?_
    refine ⟨hY_ae.pow 2, ?_⟩
    let trunc : ℕ → Ω → ℝ := fun M ω ↦ max (-(M : ℝ)) (min (M : ℝ) (Y ω))
    have htrunc_meas : ∀ M, StronglyMeasurable[ℱ k] (trunc M) := fun M ↦
      continuous_max.comp_stronglyMeasurable
        (stronglyMeasurable_const.prodMk
          (continuous_min.comp_stronglyMeasurable (stronglyMeasurable_const.prodMk hY_meas)))
    have htrunc_bdd : ∀ M, ∀ᵐ ω ∂P, ‖trunc M ω‖ ≤ (M : ℝ) := fun M ↦
      Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        refine ⟨le_max_left _ _,
          max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
    have htrunc_sq_bound : ∀ M : ℕ,
        ∫⁻ ω, ENNReal.ofReal ((trunc M ω) ^ 2) ∂P ≤
          ENNReal.ofReal (h * ∫ ω, (g ω) ^ 2 ∂P) := by
      intro M
      have ht_sq_meas : StronglyMeasurable[ℱ k] (fun ω ↦ (trunc M ω) ^ 2) :=
        (continuous_pow 2).comp_stronglyMeasurable (htrunc_meas M)
      have ht_sq_int : Integrable (fun ω ↦ (trunc M ω) ^ 2) P :=
        (integrable_const ((M : ℝ) ^ 2)).mono'
          ((ht_sq_meas.mono (ℱ.le k)).aestronglyMeasurable)
          (by
            filter_upwards [htrunc_bdd M] with ω hω
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs]
            exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
      rw [← ofReal_integral_eq_lintegral_ofReal ht_sq_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have htY_int : Integrable (fun ω ↦ trunc M ω * Y ω) P :=
        integrable_condExp.bdd_mul ((htrunc_meas M).mono (ℱ.le k)).aestronglyMeasurable
          (htrunc_bdd M)
      have htwg_int : Integrable (fun ω ↦ trunc M ω * (w (k + 1) ω * g ω)) P :=
        hwg_int.bdd_mul ((htrunc_meas M).mono (ℱ.le k)).aestronglyMeasurable (htrunc_bdd M)
      have hpull_wg := condExp_mul_of_stronglyMeasurable_left (htrunc_meas M) htwg_int hwg_int
      have hint_tY : ∫ ω, trunc M ω * Y ω ∂P =
          ∫ ω, trunc M ω * (w (k + 1) ω * g ω) ∂P := by
        have hcond_eq : P[fun ω ↦ trunc M ω * (w (k + 1) ω * g ω) | ℱ k] =ᵐ[P]
            fun ω ↦ trunc M ω * Y ω := hpull_wg
        rw [← integral_congr_ae hcond_eq, integral_condExp (ℱ.le k)]
      have hle_tY : ∫ ω, (trunc M ω) ^ 2 ∂P ≤ ∫ ω, trunc M ω * Y ω ∂P :=
        integral_mono ht_sq_int htY_int fun ω ↦ sq_clamp_le_mul M (Nat.cast_nonneg M) (Y ω)
      have hw_sq_int : Integrable (fun ω ↦ (w (k + 1) ω) ^ 2) P := hw2.integrable_sq
      have htw_sq_int : Integrable (fun ω ↦ (trunc M ω) ^ 2 * (w (k + 1) ω) ^ 2) P :=
        integrable_mul_of_condExp_const (ℱ.le k) ht_sq_meas ht_sq_int (fun _ ↦ sq_nonneg _)
          hw_sq_int (hw_var k hk)
      have hint_tw_sq : ∫ ω, (trunc M ω) ^ 2 * (w (k + 1) ω) ^ 2 ∂P =
          h * ∫ ω, (trunc M ω) ^ 2 ∂P := by
        have hpull_w2 := condExp_mul_of_stronglyMeasurable_left ht_sq_meas htw_sq_int hw_sq_int
        have hcond_w2 : P[fun ω ↦ (trunc M ω) ^ 2 * (w (k + 1) ω) ^ 2 | ℱ k] =ᵐ[P]
            fun ω ↦ h * (trunc M ω) ^ 2 := by
          filter_upwards [hpull_w2, hw_var k hk] with ω h₁ h₂
          change P[(fun ω' ↦ (trunc M ω') ^ 2) * (fun ω' ↦ (w (k + 1) ω') ^ 2) | ℱ k] ω =
            h * (trunc M ω) ^ 2
          rw [h₁, Pi.mul_apply, h₂, mul_comm]
        rw [← integral_condExp (ℱ.le k), integral_congr_ae hcond_w2, integral_const_mul]
      have hg_sq_int : Integrable (fun ω ↦ (g ω) ^ 2) P := hg.integrable_sq
      have hamgm : 2 * h * (∫ ω, trunc M ω * (w (k + 1) ω * g ω) ∂P) ≤
          (∫ ω, (trunc M ω) ^ 2 * (w (k + 1) ω) ^ 2 ∂P) +
            h ^ 2 * ∫ ω, (g ω) ^ 2 ∂P := by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add htw_sq_int
          (hg_sq_int.const_mul (h ^ 2))]
        refine integral_mono (htwg_int.const_mul (2 * h))
          (htw_sq_int.add (hg_sq_int.const_mul (h ^ 2))) fun ω ↦ ?_
        dsimp only
        have hsq : 0 ≤ (trunc M ω * w (k + 1) ω - h * g ω) ^ 2 := sq_nonneg _
        nlinarith
      rw [hint_tw_sq] at hamgm
      have h2h : 2 * h * (∫ ω, (trunc M ω) ^ 2 ∂P) ≤
          h * (∫ ω, (trunc M ω) ^ 2 ∂P) + h ^ 2 * ∫ ω, (g ω) ^ 2 ∂P := by
        have hmul := mul_le_mul_of_nonneg_left (hle_tY.trans_eq hint_tY)
          (by positivity : 0 ≤ 2 * h)
        linarith
      have hh_sub : h * (∫ ω, (trunc M ω) ^ 2 ∂P) ≤ h * (h * ∫ ω, (g ω) ^ 2 ∂P) := by
        nlinarith
      exact le_of_mul_le_mul_left hh_sub hh_pos
    have habs_trunc : ∀ M ω, |trunc M ω| = min (M : ℝ) |Y ω| := by
      intro M ω
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      dsimp only [trunc]
      rcases le_total 0 (Y ω) with hy | hy
      · rw [abs_of_nonneg hy]
        rcases le_total (Y ω) (M : ℝ) with hyM | hMy
        · rw [min_eq_right hyM, max_eq_right (by linarith), abs_of_nonneg hy]
        · rw [min_eq_left hMy, max_eq_right (by linarith), abs_of_nonneg hM0]
      · rw [abs_of_nonpos hy]
        rcases le_total (-(M : ℝ)) (Y ω) with hMy | hyM
        · rw [min_eq_right (by linarith), max_eq_right hMy, abs_of_nonpos hy,
            min_eq_right (by linarith)]
        · rw [min_eq_right (by linarith), max_eq_left hyM, abs_neg, abs_of_nonneg hM0,
            min_eq_left (by linarith)]
    have hmono : Monotone (fun M ω ↦ ENNReal.ofReal ((trunc M ω) ^ 2)) := by
      intro M₁ M₂ hM ω
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← sq_abs (trunc M₁ ω), ← sq_abs (trunc M₂ ω), habs_trunc, habs_trunc]
      exact pow_le_pow_left₀ (by positivity)
        (min_le_min_right |Y ω| (Nat.cast_le.mpr hM)) 2
    have hsup : ∀ ω, (⨆ M : ℕ, ENNReal.ofReal ((trunc M ω) ^ 2)) =
        ENNReal.ofReal ((Y ω) ^ 2) := by
      intro ω
      apply le_antisymm
      · refine iSup_le fun M ↦ ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs (trunc M ω), ← sq_abs (Y ω), habs_trunc]
        exact pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2
      · obtain ⟨M, hM⟩ := exists_nat_ge |Y ω|
        have hYM : |trunc M ω| = |Y ω| := by
          rw [habs_trunc, min_eq_right hM]
        have hsq : (trunc M ω) ^ 2 = (Y ω) ^ 2 := by
          rw [← sq_abs (trunc M ω), ← sq_abs (Y ω), hYM]
        exact le_iSup_of_le M (by rw [hsq])
    change (∫⁻ ω, ‖(Y ω) ^ 2‖ₑ ∂P) < ∞
    have hlint : (∫⁻ ω, ‖(Y ω) ^ 2‖ₑ ∂P) = ∫⁻ ω, ENNReal.ofReal ((Y ω) ^ 2) ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsup_eq : (∫⁻ ω, ENNReal.ofReal ((Y ω) ^ 2) ∂P) =
        ∫⁻ ω, (⨆ M : ℕ, ENNReal.ofReal ((trunc M ω) ^ 2)) ∂P :=
      lintegral_congr fun ω ↦ (hsup ω).symm
    have haemeas : ∀ M : ℕ, AEMeasurable (fun ω ↦ ENNReal.ofReal ((trunc M ω) ^ 2)) P :=
      fun M ↦ (((continuous_pow 2).comp_stronglyMeasurable (htrunc_meas M)).mono
        (ℱ.le k)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hae_mono : ∀ᵐ ω ∂P, Monotone (fun M : ℕ ↦ ENNReal.ofReal ((trunc M ω) ^ 2)) :=
      Filter.Eventually.of_forall fun ω M₁ M₂ hM ↦ hmono hM ω
    rw [hlint, hsup_eq, lintegral_iSup' haemeas hae_mono]
    exact lt_of_le_of_lt (iSup_le htrunc_sq_bound) ENNReal.ofReal_lt_top

/-- If $p \in L^2(\Omega, \mathbb{R}^n)$ and $w$ satisfies `IsScalarNoiseSequence` with $h \ge 0$,
then $\mathbf{E}[w_{k+1} p \mid \mathfrak{F}_k]$ belongs to $L^2(\Omega, \mathfrak{F}_k,
\mathbb{R}^n)$. -/
theorem inFilteredL2_condExp_smul_scalarNoise {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} (hh : 0 ≤ h)
    {N n : ℕ} {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w) {k : ℕ} (hk : k < N)
    {p : Ω → EuclideanSpace ℝ (Fin n)} (hp : MemLp p 2 P) :
    InFilteredL2 P ℱ k (P[fun ω ↦ w (k + 1) ω • p ω | ℱ k]) ∧
      Integrable (fun ω ↦ w (k + 1) ω • p ω) P := by
  rcases hw with ⟨hw_meas, hw_lp4, hw_mean, hw_var⟩
  have hw2 : MemLp (w (k + 1)) 2 P := (hw_lp4 k hk).mono_exponent (by norm_num)
  let evalj (j : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  have hwp_int : Integrable (fun ω ↦ w (k + 1) ω • p ω) P := by
    have hcoord : ∀ j : Fin n, Integrable (fun ω ↦ w (k + 1) ω * p ω j) P := fun j ↦
      hw2.integrable_mul (hp.continuousLinearMap_comp (evalj j))
    have hpi : Integrable (fun ω ↦ (w (k + 1) ω • p ω).ofLp) P :=
      integrable_pi_iff.mpr hcoord
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.integrable_comp_iff.mpr hpi
  refine ⟨⟨stronglyMeasurable_condExp, ?_⟩, hwp_int⟩
  have hpi_lp2 : MemLp (fun ω ↦ (P[fun ω' ↦ w (k + 1) ω' • p ω' | ℱ k] ω).ofLp) 2 P := by
    rw [memLp_pi_iff]
    intro j
    have hcomp := (evalj j).comp_condExp_comm hwp_int (m := ℱ k)
    have hlpj := memLp_two_condExp_mul_scalarNoise hh ⟨hw_meas, hw_lp4, hw_mean, hw_var⟩ hk
      (hp.continuousLinearMap_comp (evalj j))
    refine hlpj.ae_eq ?_
    filter_upwards [hcomp.symm] with ω hω
    exact hω
  exact hpi_lp2.continuousLinearMap_comp (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap

/-! ### Backward stochastic adjoint process and Hamiltonian stationarity -/

/-- Auxiliary backward recursion for `adjointProcess` indexed by steps from the terminal horizon
$N$. -/
noncomputable def adjointFromTerminal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) {N n : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (w : ℕ → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin n)
  | 0 =>
    let exN := ∫ ω', x N ω' ∂P
    fun ω ↦ -(QN.toEuclideanLin (x N ω)) - QbarN.toEuclideanLin exN
  | m + 1 =>
    let pnext := adjointFromTerminal P ℱ A Abar C Cbar Q Qbar QN QbarN w x m
    if hm : N - (m + 1) < N then
      let k := N - (m + 1)
      let idx : Fin N := ⟨k, hm⟩
      let exk := ∫ ω', x k ω' ∂P
      let cond_p := P[pnext | ℱ k]
      let exp_p := ∫ ω', pnext ω' ∂P
      let cond_wp := P[fun ω' ↦ w (k + 1) ω' • pnext ω' | ℱ k]
      let exp_wp := ∫ ω', w (k + 1) ω' • pnext ω' ∂P
      fun ω ↦
        (A idx)ᵀ.toEuclideanLin (cond_p ω) +
        (Abar idx)ᵀ.toEuclideanLin exp_p +
        (C idx)ᵀ.toEuclideanLin (cond_wp ω) +
        (Cbar idx)ᵀ.toEuclideanLin exp_wp -
        (Q idx).toEuclideanLin (x k ω) -
        (Qbar idx).toEuclideanLin exk
    else
      pnext

/-- Backward stochastic adjoint process $p_0, \ldots, p_N$ associated with an admissible control
$u$:
$$p_N = -Q_N x_N - \overline{Q}_N \mathbf{E}x_N,$$
$$p_k = A_k^{\intercal} \mathbf{E}[p_{k+1} \mid \mathfrak{F}_k] +
\overline{A}_k^{\intercal} \mathbf{E}[p_{k+1}] +
C_k^{\intercal} \mathbf{E}[w_{k+1} p_{k+1} \mid \mathfrak{F}_k] +
\overline{C}_k^{\intercal} \mathbf{E}[w_{k+1} p_{k+1}] - Q_k x_k - \overline{Q}_k \mathbf{E}x_k.$$
-/
noncomputable def adjointProcess {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → Ω → EuclideanSpace ℝ (Fin r)) (k : ℕ) :
    Ω → EuclideanSpace ℝ (Fin n) :=
  let x := stateTrajectory P A Abar B C Cbar D w ξ u
  adjointFromTerminal P ℱ A Abar C Cbar Q Qbar QN QbarN w x (N - k)

@[simp]
theorem adjointProcess_terminal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → Ω → EuclideanSpace ℝ (Fin r)) (ω : Ω) :
    adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN QbarN w ξ u N ω =
      -(QN.toEuclideanLin (stateTrajectory P A Abar B C Cbar D w ξ u N ω)) -
        QbarN.toEuclideanLin (∫ ω', stateTrajectory P A Abar B C Cbar D w ξ u N ω' ∂P) := by
  simp [adjointProcess, adjointFromTerminal]

theorem adjointProcess_step {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → Ω → EuclideanSpace ℝ (Fin r)) {k : ℕ} (hk : k < N) (ω : Ω) :
    adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN QbarN w ξ u k ω =
      (A ⟨k, hk⟩)ᵀ.toEuclideanLin
        (P[adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN QbarN w ξ u (k + 1) | ℱ k] ω) +
      (Abar ⟨k, hk⟩)ᵀ.toEuclideanLin
        (∫ ω', adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN QbarN w ξ u (k + 1) ω' ∂P) +
      (C ⟨k, hk⟩)ᵀ.toEuclideanLin
        (P[fun ω' ↦ w (k + 1) ω' •
          adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN QbarN w ξ u (k + 1) ω' | ℱ k] ω) +
      (Cbar ⟨k, hk⟩)ᵀ.toEuclideanLin
        (∫ ω', w (k + 1) ω' •
          adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN QbarN w ξ u (k + 1) ω' ∂P) -
      (Q ⟨k, hk⟩).toEuclideanLin (stateTrajectory P A Abar B C Cbar D w ξ u k ω) -
      (Qbar ⟨k, hk⟩).toEuclideanLin
        (∫ ω', stateTrajectory P A Abar B C Cbar D w ξ u k ω' ∂P) := by
  have hsub : N - k = (N - (k + 1)) + 1 := by omega
  have hidx : N - ((N - (k + 1)) + 1) = k := by omega
  rw [adjointProcess, hsub]
  simp only [adjointFromTerminal, hidx, hk, ↓reduceDIte]
  rfl

/-- Every stage $p_k$ ($k \le N$) of `adjointProcess` belongs to
$L^2(\Omega, \mathfrak{F}_k, \mathbb{R}^n)$. -/
theorem inFilteredL2_adjointProcess {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} (hh : 0 ≤ h)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n))
    {u : Fin N → Ω → EuclideanSpace ℝ (Fin r)} (hu : IsAdmissibleControl P ℱ N r u)
    {k : ℕ} (hk : k ≤ N) :
    InFilteredL2 P ℱ k (adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN QbarN w ξ u k) := by
  let x := stateTrajectory P A Abar B C Cbar D w ξ u
  suffices haux : ∀ m ≤ N,
      InFilteredL2 P ℱ (N - m)
        (adjointFromTerminal P ℱ A Abar C Cbar Q Qbar QN QbarN w x m) by
    have hm_le : N - k ≤ N := Nat.sub_le N k
    have hk_eq : N - (N - k) = k := by omega
    simpa [adjointProcess, hk_eq] using haux (N - k) hm_le
  intro m hm
  induction m with
  | zero =>
    rw [Nat.sub_zero]
    have hxN := inFilteredL2_stateTrajectory P ℱ A Abar B C Cbar D hw ξ hu le_rfl
    have h1 := (inFilteredL2_const P ℱ N (0 : EuclideanSpace ℝ (Fin n))).sub
      (hxN.toEuclideanLin QN)
    have h2 := h1.sub
      (inFilteredL2_const P ℱ N (QbarN.toEuclideanLin (∫ ω', x N ω' ∂P)))
    have heq0 : adjointFromTerminal P ℱ A Abar C Cbar Q Qbar QN QbarN w x 0 =
        fun ω ↦ ((0 : EuclideanSpace ℝ (Fin n)) - QN.toEuclideanLin (x N ω)) -
          QbarN.toEuclideanLin (∫ ω', x N ω' ∂P) := by
      funext ω
      simp [adjointFromTerminal]
    rw [heq0]
    exact h2
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hm
    have hk_lt : N - (m + 1) < N := by omega
    have ih_prev := ih hm_lt.le
    let idx : Fin N := ⟨N - (m + 1), hk_lt⟩
    let pnext := adjointFromTerminal P ℱ A Abar C Cbar Q Qbar QN QbarN w x m
    have hp_cond : InFilteredL2 P ℱ idx.1 (P[pnext | ℱ idx.1]) :=
      ⟨stronglyMeasurable_condExp, MemLp.condExp one_le_two ih_prev.2⟩
    have hwp_cond : InFilteredL2 P ℱ idx.1
        (P[fun ω' ↦ w (idx.1 + 1) ω' • pnext ω' | ℱ idx.1]) :=
      (inFilteredL2_condExp_smul_scalarNoise hh hw hk_lt ih_prev.2).1
    have hxk := inFilteredL2_stateTrajectory P ℱ A Abar B C Cbar D hw ξ hu hk_lt.le
    let ep := ∫ ω', pnext ω' ∂P
    let ewp := ∫ ω', w (idx.1 + 1) ω' • pnext ω' ∂P
    let exk := ∫ ω', x idx.1 ω' ∂P
    simp only [adjointFromTerminal, hk_lt, ↓reduceDIte]
    exact ((((((hp_cond.toEuclideanLin (A idx)ᵀ).add
      (inFilteredL2_const P ℱ idx.1 ((Abar idx)ᵀ.toEuclideanLin ep))).add
      (hwp_cond.toEuclideanLin (C idx)ᵀ)).add
      (inFilteredL2_const P ℱ idx.1 ((Cbar idx)ᵀ.toEuclideanLin ewp))).sub
      (hxk.toEuclideanLin (Q idx))).sub
      (inFilteredL2_const P ℱ idx.1 ((Qbar idx).toEuclideanLin exk)))

/-- The backward adjoint process $p = \{p_k\}_{k=0}^N$ is $\mathbb{F}$-predictable. -/
theorem isPredictable_adjointProcess {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} (hh : 0 ≤ h)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n))
    {u : Fin N → Ω → EuclideanSpace ℝ (Fin r)} (hu : IsAdmissibleControl P ℱ N r u) :
    IsPredictable ℱ N (adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN QbarN w ξ u) :=
  fun _ hk ↦ (inFilteredL2_adjointProcess hh A Abar B C Cbar D Q Qbar QN QbarN hw ξ hu hk).1

/-- Hamiltonian control gradient $\frac{\partial H_k}{\partial u_k}$ (in column-vector form) for
`costFunctional`:
$$B_k^{\intercal} \mathbf{E}[p_{k+1} \mid \mathfrak{F}_k] +
D_k^{\intercal} \mathbf{E}[w_{k+1} p_{k+1} \mid \mathfrak{F}_k] - R_k u_k.$$ -/
noncomputable def hamiltonianGrad {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → Ω → EuclideanSpace ℝ (Fin r))
    (k : Fin N) (ω : Ω) : EuclideanSpace ℝ (Fin r) :=
  let pnext := adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ u (k.1 + 1)
  (B k)ᵀ.toEuclideanLin (P[pnext | ℱ k.1] ω) +
    (D k)ᵀ.toEuclideanLin (P[fun ω' ↦ w (k.1 + 1) ω' • pnext ω' | ℱ k.1] ω) -
    (R k).toEuclideanLin (u k ω)

theorem hamiltonianGrad_def {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → Ω → EuclideanSpace ℝ (Fin r))
    (k : Fin N) (ω : Ω) :
    hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k ω =
      (B k)ᵀ.toEuclideanLin
        (P[adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ u (k.1 + 1) | ℱ k.1] ω) +
        (D k)ᵀ.toEuclideanLin
          (P[fun ω' ↦ w (k.1 + 1) ω' •
            adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ u (k.1 + 1) ω' | ℱ k.1] ω) -
        (R k).toEuclideanLin (u k ω) :=
  rfl

/-- Every stage of `hamiltonianGrad` belongs to $L^2(\Omega, \mathfrak{F}_k, \mathbb{R}^r)$. -/
theorem inFilteredL2_hamiltonianGrad {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} (hh : 0 ≤ h)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n))
    {u : Fin N → Ω → EuclideanSpace ℝ (Fin r)} (hu : IsAdmissibleControl P ℱ N r u)
    (k : Fin N) :
    InFilteredL2 P ℱ k.1 (hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k) := by
  have hpnext := inFilteredL2_adjointProcess hh A Abar B C Cbar D Q Qbar QN 0 hw ξ hu
    (Nat.succ_le_of_lt k.2)
  have hp_cond : InFilteredL2 P ℱ k.1
      (P[adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ u (k.1 + 1) | ℱ k.1]) :=
    ⟨stronglyMeasurable_condExp, MemLp.condExp one_le_two hpnext.2⟩
  have hwp_cond := (inFilteredL2_condExp_smul_scalarNoise hh hw k.2 hpnext.2).1
  exact ((hp_cond.toEuclideanLin (B k)ᵀ).add (hwp_cond.toEuclideanLin (D k)ᵀ)).sub
    ((hu k).toEuclideanLin (R k))

/-- First-order Hamiltonian stationarity predicate: $\frac{\partial H_k}{\partial u_k} = 0$
$P$-almost everywhere for every $k \in \mathrm{Fin}\ N$. -/
def IsHamiltonianStationary {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → Ω → EuclideanSpace ℝ (Fin r)) : Prop :=
  ∀ k : Fin N, hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k =ᵐ[P] 0

@[simp]
theorem isHamiltonianStationary_iff {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → Ω → EuclideanSpace ℝ (Fin r)) :
    IsHamiltonianStationary P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u ↔
      ∀ k : Fin N, hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k =ᵐ[P] 0 :=
  Iff.rfl

/-! ### Adjoint duality, first-variation identity, and optimality equivalence -/

private lemma integral_inner_condExp_l2 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {k d : ℕ}
    {z p : Ω → EuclideanSpace ℝ (Fin d)}
    (hz : InFilteredL2 P ℱ k z) (hp : MemLp p 2 P) :
    ∫ ω, ⟪z ω, p ω⟫_ℝ ∂P = ∫ ω, ⟪z ω, P[p | ℱ k] ω⟫_ℝ ∂P := by
  let evali (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
  have heq1 : (fun ω ↦ ⟪z ω, p ω⟫_ℝ) = fun ω ↦ ∑ i : Fin d, z ω i * p ω i := by
    ext ω
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have heq2 : (fun ω ↦ ⟪z ω, P[p | ℱ k] ω⟫_ℝ) =
      fun ω ↦ ∑ i : Fin d, z ω i * P[p | ℱ k] ω i := by
    ext ω
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hint1 : ∀ i : Fin d, Integrable (fun ω ↦ z ω i * p ω i) P := fun i ↦
    (hz.2.continuousLinearMap_comp (evali i)).integrable_mul
      (hp.continuousLinearMap_comp (evali i))
  have hp_cond : MemLp (P[p | ℱ k]) 2 P := MemLp.condExp one_le_two hp
  have hint2 : ∀ i : Fin d, Integrable (fun ω ↦ z ω i * P[p | ℱ k] ω i) P := fun i ↦
    (hz.2.continuousLinearMap_comp (evali i)).integrable_mul
      (hp_cond.continuousLinearMap_comp (evali i))
  rw [heq1, heq2, integral_finsetSum Finset.univ (fun i _ ↦ hint1 i),
    integral_finsetSum Finset.univ (fun i _ ↦ hint2 i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hzi_meas : StronglyMeasurable[ℱ k] (fun ω ↦ z ω i) :=
    (evali i).continuous.comp_stronglyMeasurable hz.1
  have hp_int : Integrable p P := hp.integrable one_le_two
  have hpi_int : Integrable (fun ω ↦ p ω i) P :=
    (hp.continuousLinearMap_comp (evali i)).integrable one_le_two
  have hpull := condExp_mul_of_stronglyMeasurable_left hzi_meas (hint1 i) hpi_int
  have hcomp := (evali i).comp_condExp_comm hp_int (m := ℱ k)
  have hae : P[fun ω ↦ z ω i * p ω i | ℱ k] =ᵐ[P] fun ω ↦ z ω i * P[p | ℱ k] ω i := by
    filter_upwards [hpull, hcomp] with ω h₁ h₂
    change P[(fun ω' ↦ z ω' i) * (fun ω' ↦ p ω' i) | ℱ k] ω = z ω i * (evali i (P[p | ℱ k] ω))
    rw [h₁, Pi.mul_apply]
    congr 1
    exact h₂.symm
  rw [← integral_condExp (ℱ.le k), integral_congr_ae hae]

private lemma integral_inner_smul_noise_condExp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} (hh : 0 ≤ h)
    {N d : ℕ} {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    {k : ℕ} (hk : k < N)
    {z p : Ω → EuclideanSpace ℝ (Fin d)}
    (hz : InFilteredL2 P ℱ k z) (hp : MemLp p 2 P) :
    ∫ ω, ⟪w (k + 1) ω • z ω, p ω⟫_ℝ ∂P =
      ∫ ω, ⟪z ω, P[fun ω' ↦ w (k + 1) ω' • p ω' | ℱ k] ω⟫_ℝ ∂P := by
  let evali (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
  have hwz : InFilteredL2 P ℱ (k + 1) (fun ω ↦ w (k + 1) ω • z ω) :=
    inFilteredL2_smul_scalarNoise hw hk hz
  obtain ⟨hwp_cond, hwp_int⟩ := inFilteredL2_condExp_smul_scalarNoise hh hw hk hp
  have hw2 : MemLp (w (k + 1)) 2 P := (hw.2.1 k hk).mono_exponent (by norm_num)
  have heq1 : (fun ω ↦ ⟪w (k + 1) ω • z ω, p ω⟫_ℝ) =
      fun ω ↦ ∑ i : Fin d, z ω i * (w (k + 1) ω * p ω i) := by
    ext ω
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have heq2 : (fun ω ↦ ⟪z ω, P[fun ω' ↦ w (k + 1) ω' • p ω' | ℱ k] ω⟫_ℝ) =
      fun ω ↦ ∑ i : Fin d, z ω i * (P[fun ω' ↦ w (k + 1) ω' • p ω' | ℱ k] ω) i := by
    ext ω
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hint1 : ∀ i : Fin d, Integrable (fun ω ↦ z ω i * (w (k + 1) ω * p ω i)) P := by
    intro i
    have hmul : (fun ω ↦ z ω i * (w (k + 1) ω * p ω i)) =
        fun ω ↦ (w (k + 1) ω • z ω) i * p ω i := by
      ext ω
      change z ω i * (w (k + 1) ω * p ω i) = (w (k + 1) ω * z ω i) * p ω i
      ring
    rw [hmul]
    exact (hwz.2.continuousLinearMap_comp (evali i)).integrable_mul
      (hp.continuousLinearMap_comp (evali i))
  have hint2 : ∀ i : Fin d,
      Integrable (fun ω ↦ z ω i * (P[fun ω' ↦ w (k + 1) ω' • p ω' | ℱ k] ω) i) P := fun i ↦
    (hz.2.continuousLinearMap_comp (evali i)).integrable_mul
      (hwp_cond.2.continuousLinearMap_comp (evali i))
  rw [heq1, heq2, integral_finsetSum Finset.univ (fun i _ ↦ hint1 i),
    integral_finsetSum Finset.univ (fun i _ ↦ hint2 i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hzi_meas : StronglyMeasurable[ℱ k] (fun ω ↦ z ω i) :=
    (evali i).continuous.comp_stronglyMeasurable hz.1
  have hwpi_int : Integrable (fun ω ↦ w (k + 1) ω * p ω i) P :=
    hw2.integrable_mul (hp.continuousLinearMap_comp (evali i))
  have hpull := condExp_mul_of_stronglyMeasurable_left hzi_meas (hint1 i) hwpi_int
  have hcomp := (evali i).comp_condExp_comm hwp_int (m := ℱ k)
  have hae : P[fun ω ↦ z ω i * (w (k + 1) ω * p ω i) | ℱ k] =ᵐ[P]
      fun ω ↦ z ω i * (P[fun ω' ↦ w (k + 1) ω' • p ω' | ℱ k] ω) i := by
    filter_upwards [hpull, hcomp] with ω h₁ h₂
    change P[(fun ω' ↦ z ω' i) * (fun ω' ↦ w (k + 1) ω' * p ω' i) | ℱ k] ω =
      z ω i * (evali i (P[fun ω' ↦ w (k + 1) ω' • p ω' | ℱ k] ω))
    rw [h₁, Pi.mul_apply]
    congr 1
    exact h₂.symm
  rw [← integral_condExp (ℱ.le k), integral_congr_ae hae]

private lemma stateTrajectory_sub_eq_zero_init {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    {u v : Fin N → Ω → EuclideanSpace ℝ (Fin r)}
    (hx_int : ∀ k ≤ N, Integrable (stateTrajectory P A Abar B C Cbar D w ξ u k) P)
    (hy_int : ∀ k ≤ N, Integrable (stateTrajectory P A Abar B C Cbar D w ξ v k) P) :
    ∀ k ≤ N,
      (fun ω ↦ stateTrajectory P A Abar B C Cbar D w ξ v k ω -
        stateTrajectory P A Abar B C Cbar D w ξ u k ω) =
        stateTrajectory P A Abar B C Cbar D w 0 (fun idx ω ↦ v idx ω - u idx ω) k := by
  intro k hk
  induction k with
  | zero =>
    ext ω j
    simp
  | succ k ih =>
    have hk_lt : k < N := Nat.lt_of_succ_le hk
    have ih_k := ih hk_lt.le
    have hex_sub : ∫ ω', stateTrajectory P A Abar B C Cbar D w 0
          (fun idx ω'' ↦ v idx ω'' - u idx ω'') k ω' ∂P =
        (∫ ω', stateTrajectory P A Abar B C Cbar D w ξ v k ω' ∂P) -
          (∫ ω', stateTrajectory P A Abar B C Cbar D w ξ u k ω' ∂P) := by
      rw [← ih_k, integral_sub (hy_int k hk_lt.le) (hx_int k hk_lt.le)]
    funext ω
    have ih_ω := congr_fun ih_k ω
    rw [stateTrajectory_succ_of_lt P A Abar B C Cbar D w ξ v hk_lt ω,
      stateTrajectory_succ_of_lt P A Abar B C Cbar D w ξ u hk_lt ω,
      stateTrajectory_succ_of_lt P A Abar B C Cbar D w 0 (fun idx ω' ↦ v idx ω' - u idx ω')
        hk_lt ω, ← ih_ω, hex_sub]
    simp only [map_sub, smul_add, smul_sub]
    abel

private lemma inner_toEuclideanLin_left_transpose {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Exact adjoint first-variation and convexity identity for `costFunctional`: for any admissible
controls $u, v$,
$$J(v) - J(u) = -2 \sum_{k : \mathrm{Fin}\ N} \mathbf{E}\left\langle
\frac{\partial H_k}{\partial u_k}(u),\, v_k - u_k\right\rangle + J_{\xi=0}(v - u).$$ -/
theorem costFunctional_sub_eq_hamiltonianGrad_add {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    {u v : Fin N → Ω → EuclideanSpace ℝ (Fin r)}
    (hu : IsAdmissibleControl P ℱ N r u) (hv : IsAdmissibleControl P ℱ N r v) :
    let du : Fin N → Ω → EuclideanSpace ℝ (Fin r) := fun k ω ↦ v k ω - u k ω
    costFunctional P A Abar B C Cbar D Q Qbar QN R w ξ v -
      costFunctional P A Abar B C Cbar D Q Qbar QN R w ξ u =
    -2 * (∑ k : Fin N,
        ∫ ω, ⟪hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k ω, du k ω⟫_ℝ ∂P) +
      costFunctional P A Abar B C Cbar D Q Qbar QN R w 0 du := by
  let du : Fin N → Ω → EuclideanSpace ℝ (Fin r) := fun k ω ↦ v k ω - u k ω
  have hdu : IsAdmissibleControl P ℱ N r du := fun k ↦ (hv k).sub (hu k)
  let x := stateTrajectory P A Abar B C Cbar D w ξ u
  let y := stateTrajectory P A Abar B C Cbar D w ξ v
  let dx := stateTrajectory P A Abar B C Cbar D w 0 du
  let p := adjointProcess P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ u
  have hx_l2 : ∀ k ≤ N, InFilteredL2 P ℱ k (x k) :=
    fun k hk ↦ inFilteredL2_stateTrajectory P ℱ A Abar B C Cbar D hw ξ hu hk
  have hy_l2 : ∀ k ≤ N, InFilteredL2 P ℱ k (y k) :=
    fun k hk ↦ inFilteredL2_stateTrajectory P ℱ A Abar B C Cbar D hw ξ hv hk
  have hdx_l2 : ∀ k ≤ N, InFilteredL2 P ℱ k (dx k) :=
    fun k hk ↦ inFilteredL2_stateTrajectory P ℱ A Abar B C Cbar D hw 0 hdu hk
  have hp_l2 : ∀ k ≤ N, InFilteredL2 P ℱ k (p k) :=
    fun k hk ↦ inFilteredL2_adjointProcess hh A Abar B C Cbar D Q Qbar QN 0 hw ξ hu hk
  have hy_eq : ∀ k ≤ N, y k = fun ω ↦ x k ω + dx k ω := by
    intro k hk
    have hsub := stateTrajectory_sub_eq_zero_init A Abar B C Cbar D w ξ
      (fun m hm ↦ (hx_l2 m hm).integrable) (fun m hm ↦ (hy_l2 m hm).integrable) k hk
    funext ω
    have hpt := congr_fun hsub ω
    dsimp only [y, x, dx, du] at hpt ⊢
    rw [← hpt]
    abel
  -- Adjoint single-step duality
  let pairVal : ℕ → ℝ := fun k ↦ ∫ ω, ⟪dx k ω, p k ω⟫_ℝ ∂P
  have hpair_zero : pairVal 0 = 0 := by
    dsimp only [pairVal, dx]
    simp
  have hpair_N : pairVal N = -∫ ω, ⟪dx N ω, QN.toEuclideanLin (x N ω)⟫_ℝ ∂P := by
    have hpt : (fun ω ↦ ⟪dx N ω, p N ω⟫_ℝ) =
        fun ω ↦ -⟪dx N ω, QN.toEuclideanLin (x N ω)⟫_ℝ := by
      ext ω
      dsimp only [p, x]
      rw [adjointProcess_terminal]
      simp [inner_neg_right]
    dsimp only [pairVal]
    rw [hpt, integral_neg]
  have hpair_step : ∀ k : Fin N,
      pairVal (k.1 + 1) - pairVal k.1 =
        (∫ ω, ⟪dx k.1 ω, (Q k).toEuclideanLin (x k.1 ω) +
            (Qbar k).toEuclideanLin (∫ ω', x k.1 ω' ∂P)⟫_ℝ ∂P) +
        (∫ ω, ⟪du k ω,
            hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k ω +
              (R k).toEuclideanLin (u k ω)⟫_ℝ ∂P) := by
    intro k
    have hdxk := hdx_l2 k.1 k.2.le
    have hduk := hdu k
    have hpnext := hp_l2 (k.1 + 1) (Nat.succ_le_of_lt k.2)
    obtain ⟨hwp_cond, hwp_int⟩ := inFilteredL2_condExp_smul_scalarNoise hh hw k.2 hpnext.2
    let edx_k := ∫ ω', dx k.1 ω' ∂P
    let drift : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      (A k).toEuclideanLin (dx k.1 ω) + (Abar k).toEuclideanLin edx_k +
        (B k).toEuclideanLin (du k ω)
    let diff : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      (C k).toEuclideanLin (dx k.1 ω) + (Cbar k).toEuclideanLin edx_k +
        (D k).toEuclideanLin (du k ω)
    have hdrift : InFilteredL2 P ℱ k.1 drift :=
      ((hdxk.toEuclideanLin (A k)).add (inFilteredL2_const P ℱ k.1 _)).add
        (hduk.toEuclideanLin (B k))
    have hdiff : InFilteredL2 P ℱ k.1 diff :=
      ((hdxk.toEuclideanLin (C k)).add (inFilteredL2_const P ℱ k.1 _)).add
        (hduk.toEuclideanLin (D k))
    have hwdiff : InFilteredL2 P ℱ (k.1 + 1) (fun ω ↦ w (k.1 + 1) ω • diff ω) :=
      inFilteredL2_smul_scalarNoise hw k.2 hdiff
    have hdx_succ_eq : (fun ω ↦ ⟪dx (k.1 + 1) ω, p (k.1 + 1) ω⟫_ℝ) =
        fun ω ↦ ⟪drift ω, p (k.1 + 1) ω⟫_ℝ + ⟪w (k.1 + 1) ω • diff ω, p (k.1 + 1) ω⟫_ℝ := by
      ext ω
      dsimp only [dx]
      rw [stateTrajectory_succ_of_lt P A Abar B C Cbar D w 0 du k.2 ω, inner_add_left]
    have hint_dp : Integrable (fun ω ↦ ⟪drift ω, p (k.1 + 1) ω⟫_ℝ) P :=
      hdrift.2.integrable_inner hpnext.2
    have hint_wdp : Integrable (fun ω ↦ ⟪w (k.1 + 1) ω • diff ω, p (k.1 + 1) ω⟫_ℝ) P :=
      hwdiff.2.integrable_inner hpnext.2
    have h1 : pairVal (k.1 + 1) =
        (∫ ω, ⟪drift ω, P[p (k.1 + 1) | ℱ k.1] ω⟫_ℝ ∂P) +
        (∫ ω, ⟪diff ω, P[fun ω' ↦ w (k.1 + 1) ω' • p (k.1 + 1) ω' | ℱ k.1] ω⟫_ℝ ∂P) := by
      dsimp only [pairVal]
      rw [hdx_succ_eq, integral_add hint_dp hint_wdp,
        integral_inner_condExp_l2 hdrift hpnext.2,
        integral_inner_smul_noise_condExp hh hw k.2 hdiff hpnext.2]
    let cp := P[p (k.1 + 1) | ℱ k.1]
    let ep := ∫ ω', p (k.1 + 1) ω' ∂P
    let cwp := P[fun ω' ↦ w (k.1 + 1) ω' • p (k.1 + 1) ω' | ℱ k.1]
    let ewp := ∫ ω', w (k.1 + 1) ω' • p (k.1 + 1) ω' ∂P
    have hcp : InFilteredL2 P ℱ k.1 cp :=
      ⟨stronglyMeasurable_condExp, MemLp.condExp one_le_two hpnext.2⟩
    have hep_eq : ∫ ω, cp ω ∂P = ep := integral_condExp (ℱ.le k.1)
    have hewp_eq : ∫ ω, cwp ω ∂P = ewp := integral_condExp (ℱ.le k.1)
    -- Expand drift pairing
    have hdr_split : (fun ω ↦ ⟪drift ω, cp ω⟫_ℝ) =
        fun ω ↦ (⟪dx k.1 ω, (A k)ᵀ.toEuclideanLin (cp ω)⟫_ℝ +
          ⟪(Abar k).toEuclideanLin edx_k, cp ω⟫_ℝ) +
          ⟪du k ω, (B k)ᵀ.toEuclideanLin (cp ω)⟫_ℝ := by
      ext ω
      dsimp only [drift]
      rw [inner_add_left, inner_add_left, inner_toEuclideanLin_left_transpose (A k),
        inner_toEuclideanLin_left_transpose (B k)]
    have hdr_int : ∫ ω, ⟪drift ω, cp ω⟫_ℝ ∂P =
        (∫ ω, ⟪dx k.1 ω, (A k)ᵀ.toEuclideanLin (cp ω)⟫_ℝ ∂P) +
        (∫ ω, ⟪dx k.1 ω, (Abar k)ᵀ.toEuclideanLin ep⟫_ℝ ∂P) +
        (∫ ω, ⟪du k ω, (B k)ᵀ.toEuclideanLin (cp ω)⟫_ℝ ∂P) := by
      have hi1 := hdxk.2.integrable_inner (𝕜 := ℝ) (hcp.toEuclideanLin (A k)ᵀ).2
      have hi2 := (memLp_const ((Abar k).toEuclideanLin edx_k)).integrable_inner (𝕜 := ℝ) hcp.2
      have hi3 := hduk.2.integrable_inner (𝕜 := ℝ) (hcp.toEuclideanLin (B k)ᵀ).2
      rw [hdr_split, integral_add₃ hi1 hi2 hi3]
      have hmid : ∫ ω, ⟪(Abar k).toEuclideanLin edx_k, cp ω⟫_ℝ ∂P =
          ∫ ω, ⟪dx k.1 ω, (Abar k)ᵀ.toEuclideanLin ep⟫_ℝ ∂P := by
        rw [integral_inner (hcp.integrable) ((Abar k).toEuclideanLin edx_k), hep_eq,
          inner_toEuclideanLin_left_transpose,
          ← integral_inner_left hdxk.integrable ((Abar k)ᵀ.toEuclideanLin ep)]
      rw [hmid]
    -- Expand diff pairing
    have hdf_split : (fun ω ↦ ⟪diff ω, cwp ω⟫_ℝ) =
        fun ω ↦ (⟪dx k.1 ω, (C k)ᵀ.toEuclideanLin (cwp ω)⟫_ℝ +
          ⟪(Cbar k).toEuclideanLin edx_k, cwp ω⟫_ℝ) +
          ⟪du k ω, (D k)ᵀ.toEuclideanLin (cwp ω)⟫_ℝ := by
      ext ω
      dsimp only [diff]
      rw [inner_add_left, inner_add_left, inner_toEuclideanLin_left_transpose (C k),
        inner_toEuclideanLin_left_transpose (D k)]
    have hdf_int : ∫ ω, ⟪diff ω, cwp ω⟫_ℝ ∂P =
        (∫ ω, ⟪dx k.1 ω, (C k)ᵀ.toEuclideanLin (cwp ω)⟫_ℝ ∂P) +
        (∫ ω, ⟪dx k.1 ω, (Cbar k)ᵀ.toEuclideanLin ewp⟫_ℝ ∂P) +
        (∫ ω, ⟪du k ω, (D k)ᵀ.toEuclideanLin (cwp ω)⟫_ℝ ∂P) := by
      have hi1 := hdxk.2.integrable_inner (𝕜 := ℝ) (hwp_cond.toEuclideanLin (C k)ᵀ).2
      have hi2 := (memLp_const ((Cbar k).toEuclideanLin edx_k)).integrable_inner (𝕜 := ℝ) hwp_cond.2
      have hi3 := hduk.2.integrable_inner (𝕜 := ℝ) (hwp_cond.toEuclideanLin (D k)ᵀ).2
      rw [hdf_split, integral_add₃ hi1 hi2 hi3]
      have hmid : ∫ ω, ⟪(Cbar k).toEuclideanLin edx_k, cwp ω⟫_ℝ ∂P =
          ∫ ω, ⟪dx k.1 ω, (Cbar k)ᵀ.toEuclideanLin ewp⟫_ℝ ∂P := by
        rw [integral_inner (hwp_cond.integrable) ((Cbar k).toEuclideanLin edx_k), hewp_eq,
          inner_toEuclideanLin_left_transpose,
          ← integral_inner_left hdxk.integrable ((Cbar k)ᵀ.toEuclideanLin ewp)]
      rw [hmid]
    -- Expand pairVal k.1
    have hpk_int : pairVal k.1 =
        (∫ ω, ⟪dx k.1 ω, (A k)ᵀ.toEuclideanLin (cp ω)⟫_ℝ ∂P) +
        (∫ ω, ⟪dx k.1 ω, (Abar k)ᵀ.toEuclideanLin ep⟫_ℝ ∂P) +
        (∫ ω, ⟪dx k.1 ω, (C k)ᵀ.toEuclideanLin (cwp ω)⟫_ℝ ∂P) +
        (∫ ω, ⟪dx k.1 ω, (Cbar k)ᵀ.toEuclideanLin ewp⟫_ℝ ∂P) -
        (∫ ω, ⟪dx k.1 ω, (Q k).toEuclideanLin (x k.1 ω) +
          (Qbar k).toEuclideanLin (∫ ω', x k.1 ω' ∂P)⟫_ℝ ∂P) := by
      have hpt_pk : (fun ω ↦ ⟪dx k.1 ω, p k.1 ω⟫_ℝ) =
          fun ω ↦ (((⟪dx k.1 ω, (A k)ᵀ.toEuclideanLin (cp ω)⟫_ℝ +
            ⟪dx k.1 ω, (Abar k)ᵀ.toEuclideanLin ep⟫_ℝ) +
            ⟪dx k.1 ω, (C k)ᵀ.toEuclideanLin (cwp ω)⟫_ℝ) +
            ⟪dx k.1 ω, (Cbar k)ᵀ.toEuclideanLin ewp⟫_ℝ) -
            ⟪dx k.1 ω, (Q k).toEuclideanLin (x k.1 ω) +
              (Qbar k).toEuclideanLin (∫ ω', x k.1 ω' ∂P)⟫_ℝ := by
        ext ω
        dsimp only [p]
        rw [adjointProcess_step P ℱ A Abar B C Cbar D Q Qbar QN 0 w ξ u k.2 ω]
        simp only [inner_sub_right, inner_add_right]
        ring
      have hiA := hdxk.2.integrable_inner (𝕜 := ℝ) (hcp.toEuclideanLin (A k)ᵀ).2
      have hiAb := hdxk.2.integrable_inner (𝕜 := ℝ) (memLp_const ((Abar k)ᵀ.toEuclideanLin ep))
      have hiC := hdxk.2.integrable_inner (𝕜 := ℝ) (hwp_cond.toEuclideanLin (C k)ᵀ).2
      have hiCb := hdxk.2.integrable_inner (𝕜 := ℝ) (memLp_const ((Cbar k)ᵀ.toEuclideanLin ewp))
      have hiQ : Integrable (fun ω ↦ ⟪dx k.1 ω, (Q k).toEuclideanLin (x k.1 ω) +
          (Qbar k).toEuclideanLin (∫ ω', x k.1 ω' ∂P)⟫_ℝ) P :=
        hdxk.2.integrable_inner (𝕜 := ℝ)
          (((hx_l2 k.1 k.2.le).toEuclideanLin (Q k)).add
            (inFilteredL2_const P ℱ k.1 ((Qbar k).toEuclideanLin (∫ ω', x k.1 ω' ∂P)))).2
      have hi_sum : Integrable (fun ω ↦ (((⟪dx k.1 ω, (A k)ᵀ.toEuclideanLin (cp ω)⟫_ℝ +
          ⟪dx k.1 ω, (Abar k)ᵀ.toEuclideanLin ep⟫_ℝ) +
          ⟪dx k.1 ω, (C k)ᵀ.toEuclideanLin (cwp ω)⟫_ℝ) +
          ⟪dx k.1 ω, (Cbar k)ᵀ.toEuclideanLin ewp⟫_ℝ)) P :=
        ((hiA.add hiAb).add hiC).add hiCb
      dsimp only [pairVal]
      rw [hpt_pk, integral_sub hi_sum hiQ, integral_add₄ hiA hiAb hiC hiCb]
    have hgrad_u : ∫ ω, ⟪du k ω,
          hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k ω +
            (R k).toEuclideanLin (u k ω)⟫_ℝ ∂P =
        (∫ ω, ⟪du k ω, (B k)ᵀ.toEuclideanLin (cp ω)⟫_ℝ ∂P) +
        (∫ ω, ⟪du k ω, (D k)ᵀ.toEuclideanLin (cwp ω)⟫_ℝ ∂P) := by
      have hpt_g : (fun ω ↦ ⟪du k ω,
            hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k ω +
              (R k).toEuclideanLin (u k ω)⟫_ℝ) =
          fun ω ↦ ⟪du k ω, (B k)ᵀ.toEuclideanLin (cp ω)⟫_ℝ +
            ⟪du k ω, (D k)ᵀ.toEuclideanLin (cwp ω)⟫_ℝ := by
        ext ω
        rw [hamiltonianGrad_def, sub_add_cancel, inner_add_right]
      rw [hpt_g, integral_add (hduk.2.integrable_inner (hcp.toEuclideanLin (B k)ᵀ).2)
        (hduk.2.integrable_inner (hwp_cond.toEuclideanLin (D k)ᵀ).2)]
    rw [h1, hdr_int, hdf_int, hpk_int, hgrad_u]
    ring
  -- Telescope pairVal from 0 to N
  have htel_pair : pairVal N = pairVal 0 +
      ∑ k : Fin N, ((∫ ω, ⟪dx k.1 ω, (Q k).toEuclideanLin (x k.1 ω) +
          (Qbar k).toEuclideanLin (∫ ω', x k.1 ω' ∂P)⟫_ℝ ∂P) +
        (∫ ω, ⟪du k ω,
          hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k ω +
            (R k).toEuclideanLin (u k ω)⟫_ℝ ∂P)) := by
    let resid : Fin N → ℝ := fun k ↦
      (∫ ω, ⟪dx k.1 ω, (Q k).toEuclideanLin (x k.1 ω) +
          (Qbar k).toEuclideanLin (∫ ω', x k.1 ω' ∂P)⟫_ℝ ∂P) +
        (∫ ω, ⟪du k ω,
          hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k ω +
            (R k).toEuclideanLin (u k ω)⟫_ℝ ∂P)
    have haux : ∀ m ≤ N,
        pairVal m = pairVal 0 +
          ∑ i ∈ Finset.range m, (if hi : i < N then resid ⟨i, hi⟩ else 0) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hm_lt : m < N := Nat.lt_of_succ_le hm
        rw [Finset.sum_range_succ]
        simp only [hm_lt, ↓reduceDIte]
        linarith [ih hm_lt.le, hpair_step ⟨m, hm_lt⟩]
    have hN := haux N le_rfl
    have hsum_eq : (∑ i ∈ Finset.range N, (if hi : i < N then resid ⟨i, hi⟩ else 0)) =
        ∑ k : Fin N, resid k := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if hi : i < N then resid ⟨i, hi⟩ else 0)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [k.2]
    linarith [hN, hsum_eq]
  -- Expand J(v) - J(u) - J_0(du) into 2 * bilinear cross terms
  have hQN_symm : QN.IsSymm := Matrix.isHermitian_iff_isSymm.mp hJ.1.isHermitian
  have hterm_diff : (∫ ω, symmQuadForm QN (y N ω) ∂P) -
        (∫ ω, symmQuadForm QN (x N ω) ∂P) -
        (∫ ω, symmQuadForm QN (dx N ω) ∂P) =
      2 * ∫ ω, ⟪dx N ω, QN.toEuclideanLin (x N ω)⟫_ℝ ∂P := by
    have hpt : (fun ω ↦ symmQuadForm QN (y N ω)) =
        fun ω ↦ (symmQuadForm QN (x N ω) +
          2 * ⟪dx N ω, QN.toEuclideanLin (x N ω)⟫_ℝ) + symmQuadForm QN (dx N ω) := by
      ext ω
      rw [hy_eq N le_rfl, symmQuadForm_add hQN_symm, symmBilinForm_comm hQN_symm,
        symmBilinForm_eq_inner]
    have hi1 := integrable_symmQuadForm QN (hx_l2 N le_rfl).2
    have hi2 := ((hdx_l2 N le_rfl).2.integrable_inner
      ((hx_l2 N le_rfl).toEuclideanLin QN).2).const_mul (2 : ℝ)
    have hi3 := integrable_symmQuadForm QN (hdx_l2 N le_rfl).2
    rw [hpt, integral_add₃ hi1 hi2 hi3, integral_const_mul]
    ring
  have hstage_diff : ∀ k : Fin N,
      (∫ ω, (symmQuadForm (Q k) (y k.1 ω) +
          symmQuadForm (Qbar k) (∫ ω', y k.1 ω' ∂P) +
          symmQuadForm (R k) (v k ω)) ∂P) -
      (∫ ω, (symmQuadForm (Q k) (x k.1 ω) +
          symmQuadForm (Qbar k) (∫ ω', x k.1 ω' ∂P) +
          symmQuadForm (R k) (u k ω)) ∂P) -
      (∫ ω, (symmQuadForm (Q k) (dx k.1 ω) +
          symmQuadForm (Qbar k) (∫ ω', dx k.1 ω' ∂P) +
          symmQuadForm (R k) (du k ω)) ∂P) =
      2 * (∫ ω, ⟪dx k.1 ω, (Q k).toEuclideanLin (x k.1 ω) +
          (Qbar k).toEuclideanLin (∫ ω', x k.1 ω' ∂P)⟫_ℝ ∂P) +
      2 * (∫ ω, ⟪du k ω, (R k).toEuclideanLin (u k ω)⟫_ℝ ∂P) := by
    intro k
    have hQk_symm : (Q k).IsSymm := Matrix.isHermitian_iff_isSymm.mp (hJ.2.2.1 k).isHermitian
    have hQbk_symm : (Qbar k).IsSymm := hJ.isSymm_Qbar k
    have hRk_symm : (R k).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (hJ.2.2.2.2.1 k).isHermitian
    have hey_eq : ∫ ω', y k.1 ω' ∂P =
        (∫ ω', x k.1 ω' ∂P) + (∫ ω', dx k.1 ω' ∂P) := by
      rw [hy_eq k.1 k.2.le,
        integral_add (hx_l2 k.1 k.2.le).integrable (hdx_l2 k.1 k.2.le).integrable]
    have hv_eq : v k = fun ω ↦ u k ω + du k ω := by
      funext ω
      exact (add_sub_cancel (u k ω) (v k ω)).symm
    have hQy : (∫ ω, symmQuadForm (Q k) (y k.1 ω) ∂P) =
        (∫ ω, symmQuadForm (Q k) (x k.1 ω) ∂P) +
        2 * (∫ ω, ⟪dx k.1 ω, (Q k).toEuclideanLin (x k.1 ω)⟫_ℝ ∂P) +
        (∫ ω, symmQuadForm (Q k) (dx k.1 ω) ∂P) := by
      have hpt : (fun ω ↦ symmQuadForm (Q k) (y k.1 ω)) =
          fun ω ↦ (symmQuadForm (Q k) (x k.1 ω) +
            2 * ⟪dx k.1 ω, (Q k).toEuclideanLin (x k.1 ω)⟫_ℝ) +
            symmQuadForm (Q k) (dx k.1 ω) := by
        ext ω
        rw [hy_eq k.1 k.2.le, symmQuadForm_add hQk_symm, symmBilinForm_comm hQk_symm,
          symmBilinForm_eq_inner]
      have hi1 := integrable_symmQuadForm (Q k) (hx_l2 k.1 k.2.le).2
      have hi2 := ((hdx_l2 k.1 k.2.le).2.integrable_inner
        ((hx_l2 k.1 k.2.le).toEuclideanLin (Q k)).2).const_mul (2 : ℝ)
      have hi3 := integrable_symmQuadForm (Q k) (hdx_l2 k.1 k.2.le).2
      rw [hpt, integral_add₃ hi1 hi2 hi3, integral_const_mul]
    have hRv : (∫ ω, symmQuadForm (R k) (v k ω) ∂P) =
        (∫ ω, symmQuadForm (R k) (u k ω) ∂P) +
        2 * (∫ ω, ⟪du k ω, (R k).toEuclideanLin (u k ω)⟫_ℝ ∂P) +
        (∫ ω, symmQuadForm (R k) (du k ω) ∂P) := by
      have hpt : (fun ω ↦ symmQuadForm (R k) (v k ω)) =
          fun ω ↦ (symmQuadForm (R k) (u k ω) +
            2 * ⟪du k ω, (R k).toEuclideanLin (u k ω)⟫_ℝ) +
            symmQuadForm (R k) (du k ω) := by
        ext ω
        rw [hv_eq, symmQuadForm_add hRk_symm, symmBilinForm_comm hRk_symm, symmBilinForm_eq_inner]
      have hi1 := integrable_symmQuadForm (R k) (hu k).2
      have hi2 := ((hdu k).2.integrable_inner ((hu k).toEuclideanLin (R k)).2).const_mul (2 : ℝ)
      have hi3 := integrable_symmQuadForm (R k) (hdu k).2
      rw [hpt, integral_add₃ hi1 hi2 hi3, integral_const_mul]
    have hQby : symmQuadForm (Qbar k) (∫ ω', y k.1 ω' ∂P) =
        symmQuadForm (Qbar k) (∫ ω', x k.1 ω' ∂P) +
        2 * (∫ ω, ⟪dx k.1 ω, (Qbar k).toEuclideanLin (∫ ω', x k.1 ω' ∂P)⟫_ℝ ∂P) +
        symmQuadForm (Qbar k) (∫ ω', dx k.1 ω' ∂P) := by
      rw [hey_eq, symmQuadForm_add hQbk_symm, symmBilinForm_comm hQbk_symm, symmBilinForm_eq_inner,
        integral_inner_left (hdx_l2 k.1 k.2.le).integrable]
    rw [integral_add₃ (integrable_symmQuadForm (Q k) (hy_l2 k.1 k.2.le).2) (integrable_const _)
        (integrable_symmQuadForm (R k) (hv k).2),
      integral_add₃ (integrable_symmQuadForm (Q k) (hx_l2 k.1 k.2.le).2) (integrable_const _)
        (integrable_symmQuadForm (R k) (hu k).2),
      integral_add₃ (integrable_symmQuadForm (Q k) (hdx_l2 k.1 k.2.le).2) (integrable_const _)
        (integrable_symmQuadForm (R k) (hdu k).2)]
    simp only [integral_const, probReal_univ, one_smul]
    have hQ_comb : (∫ ω, ⟪dx k.1 ω, (Q k).toEuclideanLin (x k.1 ω) +
          (Qbar k).toEuclideanLin (∫ ω', x k.1 ω' ∂P)⟫_ℝ ∂P) =
        (∫ ω, ⟪dx k.1 ω, (Q k).toEuclideanLin (x k.1 ω)⟫_ℝ ∂P) +
        (∫ ω, ⟪dx k.1 ω, (Qbar k).toEuclideanLin (∫ ω', x k.1 ω' ∂P)⟫_ℝ ∂P) := by
      have hpt : (fun ω ↦ ⟪dx k.1 ω, (Q k).toEuclideanLin (x k.1 ω) +
            (Qbar k).toEuclideanLin (∫ ω', x k.1 ω' ∂P)⟫_ℝ) =
          fun ω ↦ ⟪dx k.1 ω, (Q k).toEuclideanLin (x k.1 ω)⟫_ℝ +
            ⟪dx k.1 ω, (Qbar k).toEuclideanLin (∫ ω', x k.1 ω' ∂P)⟫_ℝ := by
        ext ω
        exact inner_add_right _ _ _
      rw [hpt, integral_add ((hdx_l2 k.1 k.2.le).2.integrable_inner
          ((hx_l2 k.1 k.2.le).toEuclideanLin (Q k)).2)
        ((hdx_l2 k.1 k.2.le).2.integrable_inner (memLp_const _))]
    rw [hQy, hRv, hQby, hQ_comb]
    ring
  -- Sum over Fin N and combine with htel_pair
  have hint_st_y : ∀ k : Fin N, Integrable (fun ω ↦
      symmQuadForm (Q k) (y k.1 ω) + symmQuadForm (Qbar k) (∫ ω', y k.1 ω' ∂P) +
        symmQuadForm (R k) (v k ω)) P := fun k ↦
    ((integrable_symmQuadForm (Q k) (hy_l2 k.1 k.2.le).2).add (integrable_const _)).add
      (integrable_symmQuadForm (R k) (hv k).2)
  have hint_st_x : ∀ k : Fin N, Integrable (fun ω ↦
      symmQuadForm (Q k) (x k.1 ω) + symmQuadForm (Qbar k) (∫ ω', x k.1 ω' ∂P) +
        symmQuadForm (R k) (u k ω)) P := fun k ↦
    ((integrable_symmQuadForm (Q k) (hx_l2 k.1 k.2.le).2).add (integrable_const _)).add
      (integrable_symmQuadForm (R k) (hu k).2)
  have hint_st_dx : ∀ k : Fin N, Integrable (fun ω ↦
      symmQuadForm (Q k) (dx k.1 ω) + symmQuadForm (Qbar k) (∫ ω', dx k.1 ω' ∂P) +
        symmQuadForm (R k) (du k ω)) P := fun k ↦
    ((integrable_symmQuadForm (Q k) (hdx_l2 k.1 k.2.le).2).add (integrable_const _)).add
      (integrable_symmQuadForm (R k) (hdu k).2)
  dsimp only
  rw [costFunctional_def P A Abar B C Cbar D Q Qbar QN R w ξ v,
    costFunctional_def P A Abar B C Cbar D Q Qbar QN R w ξ u,
    costFunctional_def P A Abar B C Cbar D Q Qbar QN R w 0 du,
    integral_finsetSum Finset.univ (fun k _ ↦ hint_st_y k),
    integral_finsetSum Finset.univ (fun k _ ↦ hint_st_x k),
    integral_finsetSum Finset.univ (fun k _ ↦ hint_st_dx k)]
  have hsum_diff : (∑ k : Fin N, ∫ ω, (symmQuadForm (Q k) (y k.1 ω) +
        symmQuadForm (Qbar k) (∫ ω', y k.1 ω' ∂P) + symmQuadForm (R k) (v k ω)) ∂P) -
      (∑ k : Fin N, ∫ ω, (symmQuadForm (Q k) (x k.1 ω) +
        symmQuadForm (Qbar k) (∫ ω', x k.1 ω' ∂P) + symmQuadForm (R k) (u k ω)) ∂P) -
      (∑ k : Fin N, ∫ ω, (symmQuadForm (Q k) (dx k.1 ω) +
        symmQuadForm (Qbar k) (∫ ω', dx k.1 ω' ∂P) + symmQuadForm (R k) (du k ω)) ∂P) =
      2 * (∑ k : Fin N, ∫ ω, ⟪dx k.1 ω, (Q k).toEuclideanLin (x k.1 ω) +
          (Qbar k).toEuclideanLin (∫ ω', x k.1 ω' ∂P)⟫_ℝ ∂P) +
      2 * (∑ k : Fin N, ∫ ω, ⟪du k ω, (R k).toEuclideanLin (u k ω)⟫_ℝ ∂P) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact hstage_diff k
  have hgrad_split : ∀ k : Fin N,
      ∫ ω, ⟪du k ω,
          hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k ω +
            (R k).toEuclideanLin (u k ω)⟫_ℝ ∂P =
      (∫ ω, ⟪hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k ω, du k ω⟫_ℝ ∂P) +
      (∫ ω, ⟪du k ω, (R k).toEuclideanLin (u k ω)⟫_ℝ ∂P) := by
    intro k
    have hg_l2 := inFilteredL2_hamiltonianGrad hh A Abar B C Cbar D Q Qbar QN R hw ξ hu k
    have hpt : (fun ω ↦ ⟪du k ω,
          hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k ω +
            (R k).toEuclideanLin (u k ω)⟫_ℝ) =
        fun ω ↦ ⟪hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k ω, du k ω⟫_ℝ +
          ⟪du k ω, (R k).toEuclideanLin (u k ω)⟫_ℝ := by
      ext ω
      rw [inner_add_right, real_inner_comm]
    rw [hpt, integral_add (hg_l2.2.integrable_inner (hdu k).2)
      ((hdu k).2.integrable_inner ((hu k).toEuclideanLin (R k)).2)]
  have htel_sum : -(∫ ω, ⟪dx N ω, QN.toEuclideanLin (x N ω)⟫_ℝ ∂P) =
      (∑ k : Fin N, ∫ ω, ⟪dx k.1 ω, (Q k).toEuclideanLin (x k.1 ω) +
          (Qbar k).toEuclideanLin (∫ ω', x k.1 ω' ∂P)⟫_ℝ ∂P) +
      (∑ k : Fin N, ∫ ω, ⟪hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k ω,
          du k ω⟫_ℝ ∂P) +
      (∑ k : Fin N, ∫ ω, ⟪du k ω, (R k).toEuclideanLin (u k ω)⟫_ℝ ∂P) := by
    rw [hpair_N, hpair_zero, zero_add] at htel_pair
    rw [htel_pair, Finset.sum_add_distrib]
    have hgs : (∑ k : Fin N, ∫ ω, ⟪du k ω,
          hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k ω +
            (R k).toEuclideanLin (u k ω)⟫_ℝ ∂P) =
        (∑ k : Fin N, ∫ ω, ⟪hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k ω,
            du k ω⟫_ℝ ∂P) +
        (∑ k : Fin N, ∫ ω, ⟪du k ω, (R k).toEuclideanLin (u k ω)⟫_ℝ ∂P) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hgrad_split k
    rw [hgs, add_assoc]
  linarith [hterm_diff, hsum_diff, htel_sum]

private lemma costFunctional_zero_init_nonneg {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    {du : Fin N → Ω → EuclideanSpace ℝ (Fin r)} (hdu : IsAdmissibleControl P ℱ N r du) :
    0 ≤ costFunctional P A Abar B C Cbar D Q Qbar QN R w 0 du := by
  rw [costFunctional_eq_stdMeanRiccati_add_sq hh A Abar B C Cbar D hJ hw 0 hdu,
    symmQuadForm_zero, zero_add]
  refine Finset.sum_nonneg fun k _ ↦ add_nonneg (integral_nonneg fun ω ↦ ?_) ?_
  · exact symmQuadForm_nonneg (posDef_fluctHessian A B C D hJ hh k).posSemidef _
  · exact symmQuadForm_nonneg (posDef_stdMeanHessian A Abar B C Cbar D hJ hh k).posSemidef _

private lemma stateTrajectory_zero_init_smul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ) (c : ℝ)
    (du : Fin N → Ω → EuclideanSpace ℝ (Fin r)) :
    ∀ k ≤ N,
      stateTrajectory P A Abar B C Cbar D w 0 (fun idx ω ↦ c • du idx ω) k =
        fun ω ↦ c • stateTrajectory P A Abar B C Cbar D w 0 du k ω := by
  intro k hk
  induction k with
  | zero =>
    ext ω j
    simp
  | succ k ih =>
    have hk_lt : k < N := Nat.lt_of_succ_le hk
    have ih_k := ih hk_lt.le
    have hex_smul : (∫ ω', c • stateTrajectory P A Abar B C Cbar D w 0 du k ω' ∂P) =
        c • ∫ ω', stateTrajectory P A Abar B C Cbar D w 0 du k ω' ∂P :=
      integral_smul c (stateTrajectory P A Abar B C Cbar D w 0 du k)
    funext ω
    rw [stateTrajectory_succ_of_lt P A Abar B C Cbar D w 0 (fun idx ω' ↦ c • du idx ω') hk_lt ω,
      stateTrajectory_succ_of_lt P A Abar B C Cbar D w 0 du hk_lt ω, ih_k]
    dsimp only
    rw [hex_smul]
    simp only [map_smul, smul_add, smul_comm c (w (k + 1) ω)]

private lemma costFunctional_zero_init_smul {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ) (c : ℝ)
    (du : Fin N → Ω → EuclideanSpace ℝ (Fin r)) :
    costFunctional P A Abar B C Cbar D Q Qbar QN R w 0 (fun idx ω ↦ c • du idx ω) =
      c ^ 2 * costFunctional P A Abar B C Cbar D Q Qbar QN R w 0 du := by
  have hx_smul := stateTrajectory_zero_init_smul (P := P) A Abar B C Cbar D w c du
  rw [costFunctional_def, costFunctional_def]
  have hterm : (∫ ω, symmQuadForm QN
        (stateTrajectory P A Abar B C Cbar D w 0 (fun idx ω' ↦ c • du idx ω') N ω) ∂P) =
      c ^ 2 * ∫ ω, symmQuadForm QN (stateTrajectory P A Abar B C Cbar D w 0 du N ω) ∂P := by
    rw [hx_smul N le_rfl]
    simp_rw [symmQuadForm_smul]
    exact integral_const_mul (c ^ 2) _
  have hrun : (∫ ω, (∑ k : Fin N,
        (symmQuadForm (Q k)
          (stateTrajectory P A Abar B C Cbar D w 0 (fun idx ω' ↦ c • du idx ω') k.1 ω) +
         symmQuadForm (Qbar k)
          (∫ ω', stateTrajectory P A Abar B C Cbar D w 0
            (fun idx ω'' ↦ c • du idx ω'') k.1 ω' ∂P) +
         symmQuadForm (R k) (c • du k ω))) ∂P) =
      c ^ 2 * ∫ ω, (∑ k : Fin N,
        (symmQuadForm (Q k) (stateTrajectory P A Abar B C Cbar D w 0 du k.1 ω) +
         symmQuadForm (Qbar k) (∫ ω', stateTrajectory P A Abar B C Cbar D w 0 du k.1 ω' ∂P) +
         symmQuadForm (R k) (du k ω))) ∂P := by
    have hpt : (fun ω ↦ ∑ k : Fin N,
          (symmQuadForm (Q k)
            (stateTrajectory P A Abar B C Cbar D w 0 (fun idx ω' ↦ c • du idx ω') k.1 ω) +
           symmQuadForm (Qbar k)
            (∫ ω', stateTrajectory P A Abar B C Cbar D w 0
              (fun idx ω'' ↦ c • du idx ω'') k.1 ω' ∂P) +
           symmQuadForm (R k) (c • du k ω))) =
        fun ω ↦ c ^ 2 * ∑ k : Fin N,
          (symmQuadForm (Q k) (stateTrajectory P A Abar B C Cbar D w 0 du k.1 ω) +
           symmQuadForm (Qbar k) (∫ ω', stateTrajectory P A Abar B C Cbar D w 0 du k.1 ω' ∂P) +
           symmQuadForm (R k) (du k ω)) := by
      ext ω
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hx_smul k.1 k.2.le, integral_smul c _, symmQuadForm_smul, symmQuadForm_smul,
        symmQuadForm_smul]
      ring
    rw [hpt, integral_const_mul]
  rw [hterm, hrun]
  ring

/-- Necessary and sufficient Hamiltonian maximum-principle characterization of optimal controls:
under `AssumptionJ` and $h \ge 0$, an admissible control $u$ is optimal for Problem `(MF-LQ)` if
and only if `IsHamiltonianStationary` holds. -/
theorem isOptimalControl_iff_isHamiltonianStationary {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    IsOptimalControl P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u ↔
      IsHamiltonianStationary P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u := by
  constructor
  · intro hopt
    let G := hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u
    have hG : IsAdmissibleControl P ℱ N r G :=
      fun k ↦ inFilteredL2_hamiltonianGrad hh A Abar B C Cbar D Q Qbar QN R hw ξ hu k
    let S : ℝ := ∑ k : Fin N, ∫ ω, ‖G k ω‖ ^ 2 ∂P
    have hS_nn : 0 ≤ S :=
      Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hJ0_nn : 0 ≤ costFunctional P A Abar B C Cbar D Q Qbar QN R w 0 G :=
      costFunctional_zero_init_nonneg hh A Abar B C Cbar D hJ hw hG
    have hS_zero : S = 0 := by
      by_contra hS_ne
      have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS_ne)
      let J0 := costFunctional P A Abar B C Cbar D Q Qbar QN R w 0 G
      let eps : ℝ := S / (J0 + 1)
      have hdenom_pos : 0 < J0 + 1 := by linarith
      have heps_pos : 0 < eps := div_pos hS_pos hdenom_pos
      let v : Fin N → Ω → EuclideanSpace ℝ (Fin r) := fun k ω ↦ u k ω + eps • G k ω
      have hv : IsAdmissibleControl P ℱ N r v := by
        intro k
        have hGk := hG k
        have hepsG : InFilteredL2 P ℱ k.1 (fun ω ↦ eps • G k ω) :=
          ⟨hGk.1.const_smul eps, hGk.2.const_smul eps⟩
        exact (hu k).add hepsG
      have hge : 0 ≤ costFunctional P A Abar B C Cbar D Q Qbar QN R w ξ v -
          costFunctional P A Abar B C Cbar D Q Qbar QN R w ξ u :=
        sub_nonneg.mpr (hopt.2 v hv)
      have hexp := costFunctional_sub_eq_hamiltonianGrad_add hh A Abar B C Cbar D hJ hw ξ hu hv
      dsimp only at hexp
      have hdu_eq : (fun k ω ↦ v k ω - u k ω) = fun k ω ↦ eps • G k ω := by
        ext k ω j
        dsimp only [v]
        simp
      have hdu_pt : ∀ k ω, v k ω - u k ω = eps • G k ω := fun k ω ↦
        add_sub_cancel_left (u k ω) (eps • G k ω)
      rw [hdu_eq, costFunctional_zero_init_smul P A Abar B C Cbar D Q Qbar QN R w eps G] at hexp
      simp only [hdu_pt] at hexp
      have hinner_S : (∑ k : Fin N,
          ∫ ω, ⟪hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k ω,
            eps • G k ω⟫_ℝ ∂P) = eps * S := by
        dsimp only [S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpt : (fun ω ↦ ⟪hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k ω,
              eps • G k ω⟫_ℝ) = fun ω ↦ eps * ‖G k ω‖ ^ 2 := by
          ext ω
          dsimp only [G]
          rw [inner_smul_right, real_inner_self_eq_norm_sq]
        rw [hpt, integral_const_mul]
      rw [hinner_S] at hexp
      have hstrict : -2 * (eps * S) + eps ^ 2 * J0 < 0 := by
        have hlt1 : eps * J0 < eps * (J0 + 1) := by nlinarith
        have heps_mul : eps * (J0 + 1) = S := div_mul_cancel₀ S hdenom_pos.ne'
        nlinarith
      linarith
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).mp hS_zero
    intro k
    have hk_zero := hall_zero k (Finset.mem_univ k)
    have hGk_int : Integrable (fun ω ↦ ‖G k ω‖ ^ 2) P :=
      (hG k).2.integrable_norm_pow two_ne_zero
    have hae_norm := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hGk_int).mp hk_zero
    filter_upwards [hae_norm] with ω hω
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
  · intro hstat
    refine ⟨hu, fun v hv ↦ ?_⟩
    have hexp := costFunctional_sub_eq_hamiltonianGrad_add hh A Abar B C Cbar D hJ hw ξ hu hv
    dsimp only at hexp
    have hdu : IsAdmissibleControl P ℱ N r (fun k ω ↦ v k ω - u k ω) :=
      fun k ↦ (hv k).sub (hu k)
    have hsum_zero : (∑ k : Fin N,
        ∫ ω, ⟪hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k ω,
          v k ω - u k ω⟫_ℝ ∂P) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hae : (fun ω ↦ ⟪hamiltonianGrad P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u k ω,
            v k ω - u k ω⟫_ℝ) =ᵐ[P] 0 := by
        filter_upwards [hstat k] with ω hω
        rw [hω, Pi.zero_apply, inner_zero_left]
        rfl
      rw [integral_congr_ae hae]
      simp
    have hnn := costFunctional_zero_init_nonneg hh A Abar B C Cbar D hJ hw hdu
    linarith [hexp, hsum_zero, hnn]

/-- `stdOptimalFeedbackControl` satisfies the Hamiltonian stationarity condition almost
everywhere. -/
theorem isHamiltonianStationary_stdOptimalFeedbackControl {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    IsHamiltonianStationary P ℱ A Abar B C Cbar D Q Qbar QN R w ξ
      (stdOptimalFeedbackControl P A Abar B C Cbar D Q Qbar QN R h w ξ) := by
  have hu := isAdmissibleControl_stdOptimalFeedbackControl A Abar B C Cbar D Q Qbar QN R hw ξ
  exact (isOptimalControl_iff_isHamiltonianStationary hh A Abar B C Cbar D hJ hw ξ hu).mp
    (isOptimalControl_stdOptimalFeedbackControl hh A Abar B C Cbar D hJ hw ξ)

end Papers.arxiv_2210_01804
