module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolas Koumpis, Anastasios Tsiamis, and Dionysios Kalogerias, "State-Output Risk-Constrained
Quadratic Control of Partially Observed Linear Systems", arXiv:2204.08548 (arXiv:2204.08548v1),
https://arxiv.org/abs/2204.08548. Original paper copyright (c) 2022 Nikolas Koumpis, Anastasios
Tsiamis, and Dionysios Kalogerias, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2204_08548.LagrangianDuality
public import Papers.arxiv_2204_08548.Model

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# TQCQP Risk-Constraint Reformulation and Lagrangian DP Form

This module formalizes Proposition 1 (Section 3, eq. (10); Appendix 6.1) and Lemma 1
(Section 3.2, eqs. (13)–(15)) of `arXiv:2204.08548v1`.

## Main declarations

- `Papers.arxiv_2204_08548.condExp_quadForm_add_indep`: conditional quadratic expectation
  `E[quadForm Q (Z + δ) | m] = quadForm Q Z + tr(Q Cov(δ))` for `m`-measurable `Z ∈ L²` and
  `m`-independent zero-mean `δ ∈ L²`.
- `Papers.arxiv_2204_08548.integral_predictiveVar_quadForm_add_indep`: general single-step
  expected predictive variance identity for `quadForm Q (Z + δ)` with `δ ∈ L⁴`.
- `Papers.arxiv_2204_08548.integral_predictiveVar_stateStep`,
  `Papers.arxiv_2204_08548.integral_predictiveVar_outputStep`,
  `Papers.arxiv_2204_08548.trace_outputStep_const_simplify`: single-step state and output
  predictive variance identities after substituting `Z = x_t - δ_t` and `Z_y = C x_t + ζ_t`.
- `Papers.arxiv_2204_08548.tqcqpStateConstraint`,
  `Papers.arxiv_2204_08548.tqcqpOutputConstraint`,
  `Papers.arxiv_2204_08548.tqcqpStateThreshold`,
  `Papers.arxiv_2204_08548.tqcqpOutputThreshold`: repaired TQCQP constraint functionals and
  shifted tolerances.
- `Papers.arxiv_2204_08548.stateRiskCost_eq_tqcqp`,
  `Papers.arxiv_2204_08548.outputRiskCost_eq_tqcqp`,
  `Papers.arxiv_2204_08548.tqcqp_reformulation_iff`: full multi-step Proposition 1 connecting
  Problem (8) to `primal_optimal_of_constraint_shift`.
- `Papers.arxiv_2204_08548.dpTerminalCost`, `Papers.arxiv_2204_08548.dpStageCost`,
  `Papers.arxiv_2204_08548.dpInitialAdjust`,
  `Papers.arxiv_2204_08548.variationalLagrangian_eq_dp_form`: Lemma 1 dynamic programming
  reformulation of the variational Lagrangian.

## Source correspondence

Corresponds to Section 3 (eq. (10), Proposition 1), Section 3.2 (eqs. (13)–(15), Lemma 1), and
Appendix 6.1 (eqs. (22)–(39)) of `arXiv:2204.08548v1`, with the following adjustments:

- In `arXiv:2204.08548v1` Proposition 1 and Appendix 6.1,
  `E[δ_tᵀ Q_s W Q_s δ_t]` is evaluated as `(tr(Q_s W))²` instead of `tr(Q_s W Q_s W)`, producing
  `+ 4 N (tr(Q_s W))²` in `ε̄_s` instead of `+ 4 N tr(Q_s W Q_s W)`.
- In eq. (10) (`main.tex:265`), the output constraint omits `8 x_tᵀ Cᵀ Q_o P Q_o ε̄`, and in both
  eq. (10) (`main.tex:275`) and Appendix 6.1 (`main.tex:808`) the constant
  `-8 N tr(Cᵀ Q_o P Q_o C W)` has inverted sign `-` instead of `+` in `ε̄_o`.
- In Proposition 1 (`main.tex:273`), `P` prints `(H C)ᵀ` instead of `(C H)ᵀ`.
-/

public section

namespace Papers.arxiv_2204_08548

open MeasureTheory
open scoped Matrix MeasureTheory ProbabilityTheory ENNReal

section Helpers

private lemma holder442 : ENNReal.HolderTriple 4 4 2 := ⟨by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num⟩

private lemma indepFun_of_indep {Ω β γ : Type*} {m₀ m₁ m₂ : MeasurableSpace Ω}
    [MeasurableSpace β] [MeasurableSpace γ] {μ : @Measure Ω m₀}
    (hind : ProbabilityTheory.Indep m₁ m₂ (_mΩ := m₀) μ) {f : Ω → β} {g : Ω → γ}
    (hf : Measurable[m₁] f) (hg : Measurable[m₂] g) : f ⟂ᵢ[μ] g :=
  ProbabilityTheory.IndepFun.symm <| (@ProbabilityTheory.IndepFun_iff_Indep _ _ _ m₀ _ _ g f μ).mpr
    (ProbabilityTheory.indep_of_indep_of_le hind (measurable_iff_comap_le.mp hf)
      (measurable_iff_comap_le.mp hg)).symm

private lemma measurable_mulVec_map {ι κ : Type*} [Fintype ι] (M : Matrix κ ι ℝ) :
    Measurable (fun v : ι → ℝ ↦ M *ᵥ v) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

private lemma measurable_mulVec_add_map {ι κ : Type*} [Fintype ι] (M : Matrix κ ι ℝ)
    (c : κ → ℝ) : Measurable (fun v : ι → ℝ ↦ M *ᵥ v + c) :=
  (measurable_mulVec_map M).add measurable_const

private lemma measurable_pair_mulVec_add {ι κ : Type*} [Fintype ι] (M : Matrix κ ι ℝ) :
    Measurable (fun pair : (ι → ℝ) × (κ → ℝ) ↦ M *ᵥ pair.1 + pair.2) :=
  ((measurable_mulVec_map M).comp measurable_fst).add measurable_snd

private lemma memLp_mulVec_coord {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (M : Matrix κ ι ℝ) {f : Ω → ι → ℝ} {p : ℝ≥0∞}
    (hf : MemLp f p μ) (i : κ) : MemLp (fun ω ↦ (M *ᵥ f ω) i) p μ := by
  have hfc := memLp_pi_iff.mp hf
  simp only [Matrix.mulVec, dotProduct]
  exact memLp_finsetSum Finset.univ fun j _ ↦ (hfc j).const_mul (M i j)

private lemma memLp_quadForm_of_L4 {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (Q : Matrix ι ι ℝ) {f : Ω → ι → ℝ} (hf : MemLp f 4 μ) :
    MemLp (fun ω ↦ quadForm Q (f ω)) 2 μ := by
  have hfc := memLp_pi_iff.mp hf
  have h4 := holder442
  have hfun : ∀ ω, quadForm Q (f ω) = ∑ i : ι, ∑ j : ι, Q i j * (f ω j * f ω i) := fun ω ↦ by
    simp only [quadForm_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hfun]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    show MemLp (fun ω ↦ ∑ j : ι, Q i j * (f ω j * f ω i)) 2 μ from
      memLp_finsetSum Finset.univ fun j _ ↦ ((hfc j).mul (hfc i) : MemLp _ 2 μ).const_mul (Q i j)

private lemma integrable_quadForm_of_L2 {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (Q : Matrix ι ι ℝ) {f : Ω → ι → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ quadForm Q (f ω)) μ := by
  have hfc := memLp_pi_iff.mp hf
  have hfun : ∀ ω, quadForm Q (f ω) = ∑ i : ι, ∑ j : ι, Q i j * (f ω j * f ω i) := fun ω ↦ by
    simp only [quadForm_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hfun]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ((hfc j).integrable_mul (hfc i)).const_mul (Q i j)

private lemma integrable_dotProduct_mulVec_of_L2 {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (M : Matrix ι ι ℝ) {f g : Ω → ι → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ f ω ⬝ᵥ (M *ᵥ g ω)) μ := by
  have hfc := memLp_pi_iff.mp hf
  exact integrable_finsetSum Finset.univ fun i _ ↦
    show Integrable (fun ω ↦ f ω i * (M *ᵥ g ω) i) μ from
      (hfc i).integrable_mul (memLp_mulVec_coord M hg i)

private lemma integrable_dotProduct_const_of_L2 {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] (c : ι → ℝ) {f : Ω → ι → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ f ω ⬝ᵥ c) μ := by
  have hfc := memLp_pi_iff.mp hf
  exact integrable_finsetSum Finset.univ fun i _ ↦
    show Integrable (fun ω ↦ f ω i * c i) μ from ((hfc i).integrable one_le_two).mul_const (c i)

private lemma integral_dotProduct_const_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] (c : ι → ℝ) {δ : Ω → ι → ℝ}
    (hδL2 : MemLp δ 2 μ) (hδ0 : vecMean μ δ = 0) :
    ∫ ω, δ ω ⬝ᵥ c ∂μ = 0 := by
  have hδc := memLp_pi_iff.mp hδL2
  simp only [dotProduct]
  rw [integral_finsetSum Finset.univ fun i _ ↦ ((hδc i).integrable one_le_two).mul_const (c i)]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_mul_const]
    have h0 := congrFun hδ0 i
    rw [vecMean_apply (hδL2.integrable one_le_two) i, Pi.zero_apply] at h0
    simp [h0]

private lemma measurable_quadForm_of {Ω ι : Type*} [Fintype ι] (m : MeasurableSpace Ω)
    (Q : Matrix ι ι ℝ) {f : Ω → ι → ℝ} (hf : Measurable[m] f) :
    Measurable[m] (fun ω ↦ quadForm Q (f ω)) := by
  have hc : Continuous (fun v : ι → ℝ ↦ quadForm Q v) := by
    simp only [quadForm_def, Matrix.mulVec, dotProduct]
    fun_prop
  exact hc.measurable.comp hf

private lemma dotProduct_mulVec_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix κ ι ℝ) (x : ι → ℝ) (v : κ → ℝ) :
    (C *ᵥ x) ⬝ᵥ v = x ⬝ᵥ (Cᵀ *ᵥ v) := by
  calc
    (C *ᵥ x) ⬝ᵥ v = v ⬝ᵥ (C *ᵥ x) := dotProduct_comm _ _
    _ = (v ᵥ* C) ⬝ᵥ x := by rw [← Matrix.dotProduct_mulVec]
    _ = (Cᵀ *ᵥ v) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose]
    _ = x ⬝ᵥ (Cᵀ *ᵥ v) := dotProduct_comm _ _

private lemma isSymm_mul_symm_mul {ι : Type*} [Fintype ι] {Q W : Matrix ι ι ℝ}
    (hQ : Q.IsSymm) (hW : W.IsSymm) : (Q * W * Q).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hQ.eq, hW.eq, Matrix.mul_assoc]

end Helpers

section SingleStepLemmas

private lemma condExp_dotProduct_mulVec_indep_zero {Ω ι : Type*} [m₀ : MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : ℕ → MeasurableSpace Ω)
    (hm : ℱ 0 ≤ m₀) (M : Matrix ι ι ℝ) {Z δ : Ω → ι → ℝ}
    (hZm : StronglyMeasurable[ℱ 0] Z) (hZL2 : MemLp Z 2 μ)
    (hδm : Measurable[m₀] δ) (hδL2 : MemLp δ 2 μ) (hδ0 : vecMean μ δ = 0)
    (hind : ProbabilityTheory.Indep (ℱ 0) (MeasurableSpace.comap δ inferInstance) μ) :
    μ[fun ω ↦ Z ω ⬝ᵥ (M *ᵥ δ ω) | ℱ 0] =ᵐ[μ] 0 := by
  have hZc := memLp_pi_iff.mp hZL2
  have hδc := memLp_pi_iff.mp hδL2
  have hMδ_int : ∀ i, Integrable (fun ω ↦ (M *ᵥ δ ω) i) μ := fun i ↦
    (memLp_mulVec_coord M hδL2 i).integrable one_le_two
  have hMδ_mean : ∀ i, ∫ ω, (M *ᵥ δ ω) i ∂μ = 0 := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    rw [integral_finsetSum Finset.univ fun j _ ↦ ((hδc j).integrable one_le_two).const_mul (M i j)]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [integral_const_mul]
      have h0 := congrFun hδ0 j
      rw [vecMean_apply (hδL2.integrable one_le_two) j, Pi.zero_apply] at h0
      simp [h0]
  have hMδ_sm : ∀ i, StronglyMeasurable[MeasurableSpace.comap δ inferInstance]
      (fun ω ↦ (M *ᵥ δ ω) i) := fun i ↦
    (((continuous_apply i).measurable.comp (measurable_mulVec_map M)).comp
      (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hterm : ∀ i : ι, μ[fun ω ↦ Z ω i * (M *ᵥ δ ω) i | ℱ 0] =ᵐ[μ] 0 := fun i ↦ by
    have hpull : μ[(fun ω ↦ Z ω i) * (fun ω ↦ (M *ᵥ δ ω) i) | ℱ 0] =ᵐ[μ]
        (fun ω ↦ Z ω i) * μ[fun ω ↦ (M *ᵥ δ ω) i | ℱ 0] :=
      condExp_mul_of_stronglyMeasurable_left
        ((continuous_apply i).comp_stronglyMeasurable hZm)
        ((hZc i).integrable_mul (memLp_mulVec_coord M hδL2 i)) (hMδ_int i)
    have hindep := condExp_indep_eq hδm.comap_le hm (hMδ_sm i) hind.symm
    filter_upwards [hpull, hindep] with ω hp hi
    change μ[fun ω' ↦ Z ω' i * (M *ᵥ δ ω') i | ℱ 0] ω = 0
    have hp' : μ[fun ω' ↦ Z ω' i * (M *ᵥ δ ω') i | ℱ 0] ω =
        Z ω i * μ[fun ω' ↦ (M *ᵥ δ ω') i | ℱ 0] ω := hp
    rw [hp', hi, hMδ_mean i, mul_zero]
  have hfun : (fun ω ↦ Z ω ⬝ᵥ (M *ᵥ δ ω)) = ∑ i : ι, fun ω ↦ Z ω i * (M *ᵥ δ ω) i := by
    ext ω; simp [dotProduct]
  rw [hfun]
  refine (condExp_finsetSum (s := Finset.univ)
    (fun i _ ↦ (hZc i).integrable_mul (memLp_mulVec_coord M hδL2 i)) (ℱ 0)).trans ?_
  filter_upwards [ae_all_iff.mpr hterm] with ω hω
  simp only [Finset.sum_apply, Pi.zero_apply] at hω ⊢
  exact Finset.sum_eq_zero fun i _ ↦ hω i

private lemma condExp_quadForm_add_indep_aux {Ω ι : Type*} [m₀ : MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : ℕ → MeasurableSpace Ω) (hm : ℱ 0 ≤ m₀)
    (Q : Matrix ι ι ℝ) {Z δ : Ω → ι → ℝ}
    (hZm : StronglyMeasurable[ℱ 0] Z) (hZL2 : MemLp Z 2 μ)
    (hδm : Measurable[m₀] δ) (hδL2 : MemLp δ 2 μ) (hδ0 : vecMean μ δ = 0)
    (hind : ProbabilityTheory.Indep (ℱ 0) (MeasurableSpace.comap δ inferInstance) μ) :
    μ[fun ω ↦ quadForm Q (Z ω + δ ω) | ℱ 0] =ᵐ[μ]
      fun ω ↦ quadForm Q (Z ω) + (Q * covMatrix μ δ).trace := by
  have h1_int := integrable_quadForm_of_L2 Q hZL2
  have h2_int := integrable_dotProduct_mulVec_of_L2 Q hZL2 hδL2
  have h3_int := integrable_dotProduct_mulVec_of_L2 Q hδL2 hZL2
  have h4_int := integrable_quadForm_of_L2 Q hδL2
  have h12_int : Integrable (fun ω ↦ quadForm Q (Z ω) + Z ω ⬝ᵥ (Q *ᵥ δ ω)) μ := h1_int.add h2_int
  have h123_int : Integrable (fun ω ↦ quadForm Q (Z ω) + Z ω ⬝ᵥ (Q *ᵥ δ ω) +
      δ ω ⬝ᵥ (Q *ᵥ Z ω)) μ := h12_int.add h3_int
  have hpt : (fun ω ↦ quadForm Q (Z ω + δ ω)) = fun ω ↦
      (quadForm Q (Z ω) + Z ω ⬝ᵥ (Q *ᵥ δ ω) + δ ω ⬝ᵥ (Q *ᵥ Z ω)) + quadForm Q (δ ω) := by
    ext ω; rw [quadForm_add]
  rw [hpt]
  have ha1 : μ[fun ω ↦ (quadForm Q (Z ω) + Z ω ⬝ᵥ (Q *ᵥ δ ω) + δ ω ⬝ᵥ (Q *ᵥ Z ω)) +
      quadForm Q (δ ω) | ℱ 0] =ᵐ[μ]
      μ[fun ω ↦ quadForm Q (Z ω) + Z ω ⬝ᵥ (Q *ᵥ δ ω) + δ ω ⬝ᵥ (Q *ᵥ Z ω) | ℱ 0] +
        μ[fun ω ↦ quadForm Q (δ ω) | ℱ 0] := condExp_add h123_int h4_int (ℱ 0)
  have ha2 : μ[fun ω ↦ (quadForm Q (Z ω) + Z ω ⬝ᵥ (Q *ᵥ δ ω)) + δ ω ⬝ᵥ (Q *ᵥ Z ω) | ℱ 0] =ᵐ[μ]
      μ[fun ω ↦ quadForm Q (Z ω) + Z ω ⬝ᵥ (Q *ᵥ δ ω) | ℱ 0] +
        μ[fun ω ↦ δ ω ⬝ᵥ (Q *ᵥ Z ω) | ℱ 0] := condExp_add h12_int h3_int (ℱ 0)
  have ha3 : μ[fun ω ↦ quadForm Q (Z ω) + Z ω ⬝ᵥ (Q *ᵥ δ ω) | ℱ 0] =ᵐ[μ]
      μ[fun ω ↦ quadForm Q (Z ω) | ℱ 0] + μ[fun ω ↦ Z ω ⬝ᵥ (Q *ᵥ δ ω) | ℱ 0] :=
    condExp_add h1_int h2_int (ℱ 0)
  have hZq : StronglyMeasurable[ℱ 0] (fun ω ↦ quadForm Q (Z ω)) :=
    (measurable_quadForm_of (ℱ 0) Q hZm.measurable).stronglyMeasurable
  have hc1 := condExp_of_stronglyMeasurable hm hZq h1_int
  have hc2 := condExp_dotProduct_mulVec_indep_zero ℱ hm Q hZm hZL2 hδm hδL2 hδ0 hind
  have h3eq : (fun ω ↦ δ ω ⬝ᵥ (Q *ᵥ Z ω)) = fun ω ↦ Z ω ⬝ᵥ (Qᵀ *ᵥ δ ω) := by
    ext ω
    calc δ ω ⬝ᵥ (Q *ᵥ Z ω) = (Z ω ᵥ* Qᵀ) ⬝ᵥ δ ω := by
          rw [dotProduct_comm, Matrix.vecMul_transpose]
      _ = Z ω ⬝ᵥ (Qᵀ *ᵥ δ ω) := by rw [Matrix.dotProduct_mulVec]
  have hc3 : μ[fun ω ↦ δ ω ⬝ᵥ (Q *ᵥ Z ω) | ℱ 0] =ᵐ[μ] 0 := by
    rw [h3eq]; exact condExp_dotProduct_mulVec_indep_zero ℱ hm Qᵀ hZm hZL2 hδm hδL2 hδ0 hind
  have hδq : StronglyMeasurable[MeasurableSpace.comap δ inferInstance] (fun ω ↦ quadForm Q (δ ω)) :=
    (measurable_quadForm_of _ Q (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hc4 := condExp_indep_eq hδm.comap_le hm hδq hind.symm
  have htr : ∫ ω, quadForm Q (δ ω) ∂μ = (Q * covMatrix μ δ).trace := by
    simpa [centeredVec_of_vecMean_eq_zero hδ0] using integral_quadForm_centeredVec Q hδL2
  filter_upwards [ha1, ha2, ha3, hc2, hc3, hc4] with ω h1 h2 h3 c2 c3 c4
  simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 h3 c2 c3
  rw [h1, h2, h3, hc1, c2, c3, c4, htr]; ring

/-- Conditional quadratic expectation under independent zero-mean additive perturbation:
`E[quadForm Q (Z + δ) | ℱ 0] = quadForm Q Z + tr(Q Cov(δ))` a.e. -/
theorem condExp_quadForm_add_indep {Ω ι : Type*} [m₀ : MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : ℕ → MeasurableSpace Ω) (hm : ℱ 0 ≤ m₀)
    (Q : Matrix ι ι ℝ) {Z δ : Ω → ι → ℝ}
    (hZm : StronglyMeasurable[ℱ 0] Z) (hZL2 : MemLp Z 2 μ)
    (hδm : Measurable[m₀] δ) (hδL2 : MemLp δ 2 μ) (hδ0 : vecMean μ δ = 0)
    (hind : ProbabilityTheory.Indep (ℱ 0) (MeasurableSpace.comap δ inferInstance) μ) :
    μ[fun ω ↦ quadForm Q (Z ω + δ ω) | ℱ 0] =ᵐ[μ]
      fun ω ↦ quadForm Q (Z ω) + (Q * covMatrix μ δ).trace :=
  condExp_quadForm_add_indep_aux ℱ hm Q hZm hZL2 hδm hδL2 hδ0 hind

private lemma predictiveVar_quadForm_add_indep_aux {Ω ι : Type*} [m₀ : MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : ℕ → MeasurableSpace Ω)
    (hm : ℱ 0 ≤ m₀) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) {Z δ : Ω → ι → ℝ}
    (hZm : StronglyMeasurable[ℱ 0] Z) (hZL2 : MemLp Z 2 μ)
    (hδm : Measurable[m₀] δ) (hδL4 : HasFiniteFourthMoment μ δ) (hδ0 : vecMean μ δ = 0)
    (hind : ProbabilityTheory.Indep (ℱ 0) (MeasurableSpace.comap δ inferInstance) μ) :
    Integrable (fun ω ↦ (quadForm Q (Z ω + δ ω) -
        μ[fun ω' ↦ quadForm Q (Z ω' + δ ω') | ℱ 0] ω) ^ 2) μ ∧
      ∫ ω, (quadForm Q (Z ω + δ ω) -
        μ[fun ω' ↦ quadForm Q (Z ω' + δ ω') | ℱ 0] ω) ^ 2 ∂μ =
        fourthCentralQuad μ Q δ +
          4 * ∫ ω, quadForm (Q * covMatrix μ δ * Q) (Z ω) ∂μ +
          4 * ∫ ω, Z ω ⬝ᵥ (Q *ᵥ thirdMomentVec μ Q δ) ∂μ := by
  have hδL2 : MemLp δ 2 μ := hδL4.memLp_two
  have hδc2 := memLp_pi_iff.mp hδL2
  have hQZc := memLp_pi_iff.mp (MemLp.of_eval fun i ↦ memLp_mulVec_coord Q hZL2 i)
  let W := covMatrix μ δ
  let trQW := (Q * W).trace
  let Mw := thirdMomentVec μ Q δ
  let mQ : Ω → ℝ := fun ω ↦ quadForm Q (δ ω) - trQW
  have hmQ_L2 : MemLp mQ 2 μ := (memLp_quadForm_of_L4 Q hδL4).sub (memLp_const trQW)
  have hmQ_meas : Measurable[MeasurableSpace.comap δ inferInstance] mQ :=
    (measurable_quadForm_of _ Q (measurable_iff_comap_le.mpr le_rfl)).sub measurable_const
  have hδ_coord : ∀ i : ι, Measurable[MeasurableSpace.comap δ inferInstance] (fun ω ↦ δ ω i) :=
    fun i ↦ (@measurable_pi_apply ι (fun _ ↦ ℝ) _ i).comp (measurable_iff_comap_le.mpr le_rfl)
  have hp1_int : Integrable (fun ω ↦ (mQ ω) ^ 2) μ :=
    (MemLp.integrable_mul hmQ_L2 hmQ_L2).congr (Filter.Eventually.of_forall fun _ ↦ (sq _).symm)
  have hQZ_meas : ∀ i, Measurable[ℱ 0] (fun ω ↦ (Q *ᵥ Z ω) i) := fun i ↦
    ((continuous_apply i).measurable.comp (measurable_mulVec_map Q)).comp hZm.measurable
  have hp2_term_indep : ∀ i, (fun ω ↦ (Q *ᵥ Z ω) i) ⟂ᵢ[μ] (fun ω ↦ δ ω i * mQ ω) := fun i ↦
    indepFun_of_indep hind (hQZ_meas i) ((hδ_coord i).mul hmQ_meas)
  have hp2_term_int : ∀ i, Integrable (fun ω ↦ (Q *ᵥ Z ω) i * (δ ω i * mQ ω)) μ := fun i ↦
    (hp2_term_indep i).integrable_mul ((hQZc i).integrable one_le_two)
      ((hδc2 i).integrable_mul hmQ_L2)
  have hp2_fun : (fun ω ↦ 4 * ((Z ω ⬝ᵥ (Q *ᵥ δ ω)) * mQ ω)) =
      fun ω ↦ 4 * ∑ i : ι, (Q *ᵥ Z ω) i * (δ ω i * mQ ω) := by
    ext ω; rw [dotProduct_mulVec_comm_of_isSymm hQ (Z ω) (δ ω)]
    simp only [dotProduct, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hp2_int : Integrable (fun ω ↦ 4 * ((Z ω ⬝ᵥ (Q *ᵥ δ ω)) * mQ ω)) μ := by
    rw [hp2_fun]; exact (integrable_finsetSum Finset.univ fun i _ ↦ hp2_term_int i).const_mul 4
  have hp3_term_indep : ∀ i j,
      (fun ω ↦ (Q *ᵥ Z ω) i * (Q *ᵥ Z ω) j) ⟂ᵢ[μ] (fun ω ↦ δ ω i * δ ω j) := fun i j ↦
    indepFun_of_indep hind ((hQZ_meas i).mul (hQZ_meas j)) ((hδ_coord i).mul (hδ_coord j))
  have hp3_term_int : ∀ i j,
      Integrable (fun ω ↦ ((Q *ᵥ Z ω) i * (Q *ᵥ Z ω) j) * (δ ω i * δ ω j)) μ := fun i j ↦
    (hp3_term_indep i j).integrable_mul ((hQZc i).integrable_mul (hQZc j))
      ((hδc2 i).integrable_mul (hδc2 j))
  have hp3_fun : (fun ω ↦ 4 * (Z ω ⬝ᵥ (Q *ᵥ δ ω)) ^ 2) =
      fun ω ↦ 4 * ∑ i : ι, ∑ j : ι, ((Q *ᵥ Z ω) i * (Q *ᵥ Z ω) j) * (δ ω i * δ ω j) := by
    ext ω; rw [dotProduct_mulVec_comm_of_isSymm hQ (Z ω) (δ ω)]
    congr 1; simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hp3_int : Integrable (fun ω ↦ 4 * (Z ω ⬝ᵥ (Q *ᵥ δ ω)) ^ 2) μ := by
    rw [hp3_fun]
    exact (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hp3_term_int i j).const_mul 4
  have hcond := condExp_quadForm_add_indep_aux ℱ hm Q hZm hZL2 hδm hδL2 hδ0 hind
  have hae : (fun ω ↦ (quadForm Q (Z ω + δ ω) -
        μ[fun ω' ↦ quadForm Q (Z ω' + δ ω') | ℱ 0] ω) ^ 2) =ᵐ[μ]
      fun ω ↦ (mQ ω) ^ 2 + 4 * ((Z ω ⬝ᵥ (Q *ᵥ δ ω)) * mQ ω) +
        4 * (Z ω ⬝ᵥ (Q *ᵥ δ ω)) ^ 2 := by
    filter_upwards [hcond] with ω hω
    rw [hω, quadForm_add_of_isSymm hQ]; dsimp [mQ, trQW, W]; ring
  refine ⟨((hp1_int.add hp2_int).add hp3_int).congr hae.symm, ?_⟩
  have ha1 := integral_add
    (f := fun ω ↦ (mQ ω) ^ 2 + 4 * ((Z ω ⬝ᵥ (Q *ᵥ δ ω)) * mQ ω))
    (g := fun ω ↦ 4 * (Z ω ⬝ᵥ (Q *ᵥ δ ω)) ^ 2) (hp1_int.add hp2_int) hp3_int
  have ha2 := integral_add
    (f := fun ω ↦ (mQ ω) ^ 2) (g := fun ω ↦ 4 * ((Z ω ⬝ᵥ (Q *ᵥ δ ω)) * mQ ω))
    hp1_int hp2_int
  rw [integral_congr_ae hae, ha1, ha2]
  have e1 : ∫ ω, (mQ ω) ^ 2 ∂μ = fourthCentralQuad μ Q δ := by
    simp [fourthCentralQuad_def, mQ, centeredVec_of_vecMean_eq_zero hδ0, trQW, W]
  have e2 : ∫ ω, 4 * ((Z ω ⬝ᵥ (Q *ᵥ δ ω)) * mQ ω) ∂μ = 4 * ∫ ω, Z ω ⬝ᵥ (Q *ᵥ Mw) ∂μ := by
    rw [hp2_fun, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hp2_term_int i]
    have hprod : ∀ i : ι, ∫ ω, (Q *ᵥ Z ω) i * (δ ω i * mQ ω) ∂μ =
        (∫ ω, (Q *ᵥ Z ω) i ∂μ) * Mw i := fun i ↦ by
      rw [(hp2_term_indep i).integral_fun_mul_eq_mul_integral
        ((hQZ_meas i).mono hm le_rfl).aestronglyMeasurable
        (((measurable_pi_apply i).comp hδm).mul
          (hmQ_meas.mono hδm.comap_le le_rfl)).aestronglyMeasurable]
      congr 1
      have h1 : Integrable (fun ω ↦ δ ω i * quadForm Q (δ ω)) μ :=
        (hδc2 i).integrable_mul (memLp_quadForm_of_L4 Q hδL4)
      have h2 : Integrable (fun ω ↦ δ ω i * trQW) μ :=
        ((hδc2 i).integrable one_le_two).mul_const trQW
      have hδi0 : ∫ ω, δ ω i ∂μ = 0 := by
        have h0 := congrFun hδ0 i; rwa [vecMean_apply (hδL2.integrable one_le_two) i] at h0
      have hpt' : ∀ ω, δ ω i * mQ ω = δ ω i * quadForm Q (δ ω) - δ ω i * trQW :=
        fun ω ↦ by dsimp [mQ]; ring
      simp_rw [hpt']
      rw [integral_sub h1 h2, integral_mul_const, hδi0, zero_mul, sub_zero]
      simpa [Mw, centeredVec_of_vecMean_eq_zero hδ0] using (thirdMomentVec_apply Q hδL4 i).symm
    simp_rw [hprod]
    have hRHS : ∫ ω, Z ω ⬝ᵥ (Q *ᵥ Mw) ∂μ = ∑ i : ι, (∫ ω, (Q *ᵥ Z ω) i ∂μ) * Mw i := by
      have hpt' : ∀ ω, Z ω ⬝ᵥ (Q *ᵥ Mw) = ∑ i : ι, (Q *ᵥ Z ω) i * Mw i := fun ω ↦ by
        rw [dotProduct_mulVec_comm_of_isSymm hQ (Z ω) Mw, dotProduct_comm]
        rfl
      simp_rw [hpt']
      rw [integral_finsetSum Finset.univ fun i _ ↦
        ((memLp_mulVec_coord Q hZL2 i).integrable one_le_two).mul_const (Mw i)]
      exact Finset.sum_congr rfl fun i _ ↦ integral_mul_const _ _
    rw [hRHS]
  have e3 : ∫ ω, 4 * (Z ω ⬝ᵥ (Q *ᵥ δ ω)) ^ 2 ∂μ = 4 * ∫ ω, quadForm (Q * W * Q) (Z ω) ∂μ := by
    rw [hp3_fun, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hp3_term_int i j]
    have hprod : ∀ i j : ι,
        ∫ ω, ((Q *ᵥ Z ω) i * (Q *ᵥ Z ω) j) * (δ ω i * δ ω j) ∂μ =
          (∫ ω, (Q *ᵥ Z ω) i * (Q *ᵥ Z ω) j ∂μ) * W i j := fun i j ↦ by
      rw [(hp3_term_indep i j).integral_fun_mul_eq_mul_integral
        (((hQZ_meas i).mono hm le_rfl).mul ((hQZ_meas j).mono hm le_rfl)).aestronglyMeasurable
        (((measurable_pi_apply i).comp hδm).mul
          ((measurable_pi_apply j).comp hδm)).aestronglyMeasurable]
      simp [W, covMatrix_apply, centeredVec_of_vecMean_eq_zero hδ0]
    have hsum : ∀ i, ∫ ω, ∑ j : ι, ((Q *ᵥ Z ω) i * (Q *ᵥ Z ω) j) * (δ ω i * δ ω j) ∂μ =
        ∑ j : ι, (∫ ω, (Q *ᵥ Z ω) i * (Q *ᵥ Z ω) j ∂μ) * W i j := fun i ↦ by
      rw [integral_finsetSum Finset.univ fun j _ ↦ hp3_term_int i j]
      exact Finset.sum_congr rfl fun j _ ↦ hprod i j
    simp_rw [hsum]
    have hpt' : ∀ ω, quadForm (Q * W * Q) (Z ω) =
        ∑ i : ι, ∑ j : ι, W i j * ((Q *ᵥ Z ω) i * (Q *ᵥ Z ω) j) := fun ω ↦ by
      have hq : quadForm (Q * W * Q) (Z ω) = quadForm W (Q *ᵥ Z ω) := by
        nth_rw 1 [← hQ.eq]; exact quadForm_transpose_mul_mul W Q (Z ω)
      rw [hq]; simp only [quadForm_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring_nf
    have hRHS : ∫ ω, quadForm (Q * W * Q) (Z ω) ∂μ =
        ∑ i : ι, ∑ j : ι, (∫ ω, (Q *ᵥ Z ω) i * (Q *ᵥ Z ω) j ∂μ) * W i j := by
      have hterm_int : ∀ i j : ι,
          Integrable (fun ω ↦ W i j * ((Q *ᵥ Z ω) i * (Q *ᵥ Z ω) j)) μ := fun i j ↦
        ((memLp_mulVec_coord Q hZL2 i).integrable_mul
          (memLp_mulVec_coord Q hZL2 j)).const_mul (W i j)
      have hpt_eq : (fun ω ↦ quadForm (Q * W * Q) (Z ω)) =
          fun ω ↦ ∑ i : ι, ∑ j : ι, W i j * ((Q *ᵥ Z ω) i * (Q *ᵥ Z ω) j) :=
        funext hpt'
      have hs_outer := integral_finsetSum (s := Finset.univ)
        (f := fun i ω ↦ ∑ j : ι, W i j * ((Q *ᵥ Z ω) i * (Q *ᵥ Z ω) j))
        (μ := μ) fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j
      rw [hpt_eq]
      change ∫ ω, ∑ i : ι, (fun i ω ↦ ∑ j : ι, W i j * ((Q *ᵥ Z ω) i * (Q *ᵥ Z ω) j)) i ω ∂μ = _
      rw [hs_outer]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs_inner := integral_finsetSum (s := Finset.univ)
        (f := fun j ω ↦ W i j * ((Q *ᵥ Z ω) i * (Q *ᵥ Z ω) j))
        (μ := μ) fun j _ ↦ hterm_int i j
      change ∫ ω, ∑ j : ι, (fun j ω ↦ W i j * ((Q *ᵥ Z ω) i * (Q *ᵥ Z ω) j)) j ω ∂μ = _
      rw [hs_inner]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, mul_comm]
    rw [hRHS]
  rw [e1, e2, e3]; ring

/-- General single-step expected predictive variance identity for `quadForm Q (Z + δ)`. -/
theorem integral_predictiveVar_quadForm_add_indep {Ω ι : Type*} [m₀ : MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : ℕ → MeasurableSpace Ω)
    (hm : ℱ 0 ≤ m₀) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) {Z δ : Ω → ι → ℝ}
    (hZm : StronglyMeasurable[ℱ 0] Z) (hZL2 : MemLp Z 2 μ)
    (hδm : Measurable[m₀] δ) (hδL4 : HasFiniteFourthMoment μ δ) (hδ0 : vecMean μ δ = 0)
    (hind : ProbabilityTheory.Indep (ℱ 0) (MeasurableSpace.comap δ inferInstance) μ) :
    ∫ ω, (quadForm Q (Z ω + δ ω) - μ[fun ω' ↦ quadForm Q (Z ω' + δ ω') | ℱ 0] ω) ^ 2 ∂μ =
      fourthCentralQuad μ Q δ +
        4 * ∫ ω, quadForm (Q * covMatrix μ δ * Q) (Z ω) ∂μ +
        4 * ∫ ω, Z ω ⬝ᵥ (Q *ᵥ thirdMomentVec μ Q δ) ∂μ :=
  (predictiveVar_quadForm_add_indep_aux ℱ hm hQ hZm hZL2 hδm hδL4 hδ0 hind).2

/-- Single-step state predictive variance formula after substituting `Z = X - δ`
(`x̃_t = x_t - δ_t`). -/
theorem integral_predictiveVar_stateStep {Ω n : Type*} [m₀ : MeasurableSpace Ω] [Fintype n]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : ℕ → MeasurableSpace Ω) (hm : ℱ 0 ≤ m₀)
    {Qs : Matrix n n ℝ} (hQs : Qs.IsSymm) {Z δ : Ω → n → ℝ}
    (hZm : StronglyMeasurable[ℱ 0] Z) (hZL2 : MemLp Z 2 μ)
    (hδm : Measurable[m₀] δ) (hδL4 : HasFiniteFourthMoment μ δ) (hδ0 : vecMean μ δ = 0)
    (hind : ProbabilityTheory.Indep (ℱ 0) (MeasurableSpace.comap δ inferInstance) μ) :
    ∫ ω, (quadForm Qs (Z ω + δ ω) - μ[fun ω' ↦ quadForm Qs (Z ω' + δ ω') | ℱ 0] ω) ^ 2 ∂μ =
      fourthCentralQuad μ Qs δ - 4 * (Qs * covMatrix μ δ * Qs * covMatrix μ δ).trace +
        ∫ ω, (4 * quadForm (Qs * covMatrix μ δ * Qs) (Z ω + δ ω) +
          4 * ((Z ω + δ ω) ⬝ᵥ (Qs *ᵥ thirdMomentVec μ Qs δ))) ∂μ := by
  have hbase := integral_predictiveVar_quadForm_add_indep ℱ hm hQs hZm hZL2 hδm hδL4 hδ0 hind
  let W := covMatrix μ δ
  let M := Qs * W * Qs
  let Mw := thirdMomentVec μ Qs δ
  have hδL2 := hδL4.memLp_two
  have hM : M.IsSymm := isSymm_mul_symm_mul hQs (isSymm_covMatrix μ δ)
  have hXL2 : MemLp (fun ω ↦ Z ω + δ ω) 2 μ := hZL2.add hδL2
  have hZMδ_zero : ∫ ω, Z ω ⬝ᵥ (M *ᵥ δ ω) ∂μ = 0 := by
    have hcond := condExp_dotProduct_mulVec_indep_zero ℱ hm M hZm hZL2 hδm hδL2 hδ0 hind
    rw [← integral_condExp hm, integral_congr_ae hcond]
    simp only [Pi.zero_apply, integral_zero]
  have hqX : ∫ ω, quadForm M (Z ω + δ ω) ∂μ = ∫ ω, quadForm M (Z ω) ∂μ + (M * W).trace := by
    have hpt : ∀ ω, quadForm M (Z ω + δ ω) =
        quadForm M (Z ω) + 2 * (Z ω ⬝ᵥ (M *ᵥ δ ω)) + quadForm M (δ ω) :=
      fun ω ↦ quadForm_add_of_isSymm hM (Z ω) (δ ω)
    simp_rw [hpt]
    have ha1 := integral_add
      (f := fun ω ↦ quadForm M (Z ω) + 2 * (Z ω ⬝ᵥ (M *ᵥ δ ω)))
      (g := fun ω ↦ quadForm M (δ ω))
      ((integrable_quadForm_of_L2 M hZL2).add
        ((integrable_dotProduct_mulVec_of_L2 M hZL2 hδL2).const_mul 2))
      (integrable_quadForm_of_L2 M hδL2)
    have ha2 := integral_add (f := fun ω ↦ quadForm M (Z ω))
      (g := fun ω ↦ 2 * (Z ω ⬝ᵥ (M *ᵥ δ ω)))
      (integrable_quadForm_of_L2 M hZL2)
      ((integrable_dotProduct_mulVec_of_L2 M hZL2 hδL2).const_mul 2)
    rw [ha1, ha2]
    rw [integral_const_mul, hZMδ_zero, mul_zero, add_zero]
    simpa [W, centeredVec_of_vecMean_eq_zero hδ0] using integral_quadForm_centeredVec M hδL2
  have hlinX : ∫ ω, (Z ω + δ ω) ⬝ᵥ (Qs *ᵥ Mw) ∂μ = ∫ ω, Z ω ⬝ᵥ (Qs *ᵥ Mw) ∂μ := by
    simp_rw [add_dotProduct]
    rw [integral_add (integrable_dotProduct_const_of_L2 _ hZL2)
        (integrable_dotProduct_const_of_L2 _ hδL2),
      integral_dotProduct_const_eq_zero (Qs *ᵥ Mw) hδL2 hδ0, add_zero]
  have hsum_int : ∫ ω, (4 * quadForm M (Z ω + δ ω) + 4 * ((Z ω + δ ω) ⬝ᵥ (Qs *ᵥ Mw))) ∂μ =
      4 * ∫ ω, quadForm M (Z ω + δ ω) ∂μ + 4 * ∫ ω, (Z ω + δ ω) ⬝ᵥ (Qs *ᵥ Mw) ∂μ := by
    rw [integral_add ((integrable_quadForm_of_L2 M hXL2).const_mul 4)
        ((integrable_dotProduct_const_of_L2 _ hXL2).const_mul 4),
      integral_const_mul, integral_const_mul]
  rw [hbase, hsum_int, hqX, hlinX]; dsimp [M, W, Mw]; ring

/-- Algebraic simplification `4 tr(Q_o P Q_o (ε̄ ε̄ᵀ + C W Cᵀ)) - 8 tr(Cᵀ Q_o P Q_o C W) =
4 ε̄ᵀ Q_o P Q_o ε̄ - 4 tr(Cᵀ Q_o P Q_o C W)`. -/
theorem trace_outputStep_const_simplify {n q : Type*} [Fintype n] [Fintype q]
    (Qo P : Matrix q q ℝ) (C : Matrix q n ℝ) (W : Matrix n n ℝ) (εbar : q → ℝ) :
    4 * (Qo * P * Qo * (Matrix.vecMulVec εbar εbar + C * W * Cᵀ)).trace -
      8 * (Cᵀ * Qo * P * Qo * C * W).trace =
      4 * quadForm (Qo * P * Qo) εbar - 4 * (Cᵀ * Qo * P * Qo * C * W).trace := by
  have h1 : (Qo * P * Qo * Matrix.vecMulVec εbar εbar).trace = quadForm (Qo * P * Qo) εbar :=
    (quadForm_eq_trace_outer (Qo * P * Qo) εbar).symm
  have h2 : (Qo * P * Qo * (C * W * Cᵀ)).trace = (Cᵀ * Qo * P * Qo * C * W).trace := by
    rw [← Matrix.mul_assoc (Qo * P * Qo) (C * W) Cᵀ, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.trace_add, h1, h2]; ring

/-- Single-step output predictive variance formula after substituting `Z_y = C x_t + (ε̄ - C δ_t)`.
-/
theorem integral_predictiveVar_outputStep {Ω n q : Type*} [m₀ : MeasurableSpace Ω]
    [Fintype n] [Fintype q] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : ℕ → MeasurableSpace Ω) (hm : ℱ 0 ≤ m₀) (C : Matrix q n ℝ)
    {Qo : Matrix q q ℝ} (hQo : Qo.IsSymm) {Xpred δ : Ω → n → ℝ} {η : Ω → q → ℝ}
    (εbar : q → ℝ) (hXm : StronglyMeasurable[ℱ 0] Xpred) (hXL2 : MemLp Xpred 2 μ)
    (hδm : Measurable[m₀] δ) (hδL4 : HasFiniteFourthMoment μ δ) (hδ0 : vecMean μ δ = 0)
    (hηm : Measurable[m₀] η) (hηL4 : HasFiniteFourthMoment μ η) (hη0 : vecMean μ η = 0)
    (hind : ProbabilityTheory.Indep (ℱ 0)
      (MeasurableSpace.comap (fun ω ↦ (δ ω, η ω)) inferInstance) μ) :
    let X : Ω → n → ℝ := fun ω ↦ Xpred ω + δ ω
    let p : Ω → q → ℝ := fun ω ↦ C *ᵥ δ ω + η ω
    let Y : Ω → q → ℝ := fun ω ↦ C *ᵥ X ω + (εbar + η ω)
    let W := covMatrix μ δ
    let P := combinedNoiseCov C W (crossCovMatrix μ δ η) (covMatrix μ η)
    let M := thirdMomentVec μ Qo p
    let Z_mat : Matrix q q ℝ := fun i j ↦
      ∫ ω, (εbar - C *ᵥ δ ω) i * (εbar - C *ᵥ δ ω) j ∂μ
    ∫ ω, (quadForm Qo (Y ω) - μ[fun ω' ↦ quadForm Qo (Y ω') | ℱ 0] ω) ^ 2 ∂μ =
      fourthCentralQuad μ Qo p + 4 * (εbar ⬝ᵥ (Qo *ᵥ M)) -
        8 * (Cᵀ * Qo * P * Qo * C * W).trace + 4 * (Qo * P * Qo * Z_mat).trace +
        ∫ ω, (4 * quadForm (Cᵀ * Qo * P * Qo * C) (X ω) +
          4 * (X ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ (M + (2 : ℝ) • (P *ᵥ (Qo *ᵥ εbar))))))) ∂μ := by
  intro X p Y W P M Z_mat
  let Zy : Ω → q → ℝ := fun ω ↦ C *ᵥ Xpred ω + εbar
  have hδL2 := hδL4.memLp_two
  have hηL2 := hηL4.memLp_two
  have hX_L2 : MemLp X 2 μ := hXL2.add hδL2
  have hZy_meas : StronglyMeasurable[ℱ 0] Zy :=
    ((measurable_mulVec_add_map C εbar).comp hXm.measurable).stronglyMeasurable
  have hZy_L2 : MemLp Zy 2 μ :=
    (MemLp.of_eval fun i ↦ memLp_mulVec_coord C hXL2 i).add (memLp_const εbar)
  have hp_m : Measurable[m₀] p := (measurable_pair_mulVec_add C).comp (hδm.prodMk hηm)
  have hp_L4 : HasFiniteFourthMoment μ p := (hδL4.mulVec C).add hηL4
  have hp_eq : p = combinedNoise μ C δ η := by
    ext ω i; simp [p, combinedNoise_def, centeredVec_of_vecMean_eq_zero hδ0,
      centeredVec_of_vecMean_eq_zero hη0]
  have hp_0 : vecMean μ p = 0 := hp_eq ▸
    vecMean_combinedNoise μ C (hδL2.integrable one_le_two) (hηL2.integrable one_le_two)
  have hp_indep : ProbabilityTheory.Indep (ℱ 0) (MeasurableSpace.comap p inferInstance) μ := by
    refine ProbabilityTheory.indep_of_indep_of_le_right hind ?_
    change MeasurableSpace.comap
      ((fun pair : (n → ℝ) × (q → ℝ) ↦ C *ᵥ pair.1 + pair.2) ∘ fun ω ↦ (δ ω, η ω))
      inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pair_mulVec_add C).comap_le
  have hY_eq : ∀ ω, Y ω = Zy ω + p ω := fun ω ↦ by
    ext i; simp [Y, Zy, p, X, Matrix.mulVec_add]; ring
  have hP_eq : covMatrix μ p = P := hp_eq ▸ covMatrix_combinedNoise_eq μ C hδL2 hηL2
  have hbase := integral_predictiveVar_quadForm_add_indep ℱ hm hQo hZy_meas hZy_L2 hp_m hp_L4
    hp_0 hp_indep
  simp_rw [← hY_eq] at hbase; rw [hP_eq] at hbase
  let K := Qo * P * Qo
  have hK : K.IsSymm := isSymm_mul_symm_mul hQo
    (isSymm_combinedNoiseCov C (isSymm_covMatrix μ δ) (isSymm_covMatrix μ η))
  let ζ : Ω → q → ℝ := fun ω ↦ εbar - C *ᵥ δ ω
  have hZy_split : ∀ ω, Zy ω = C *ᵥ X ω + ζ ω := fun ω ↦ by
    ext i; simp [Zy, X, ζ, Matrix.mulVec_add]
  have hζ_L2 : MemLp ζ 2 μ :=
    (memLp_const εbar).sub (MemLp.of_eval fun i ↦ memLp_mulVec_coord C hδL2 i)
  have hCX_L2 : MemLp (fun ω ↦ C *ᵥ X ω) 2 μ := MemLp.of_eval fun i ↦ memLp_mulVec_coord C hX_L2 i
  have hCXpred_L2 : MemLp (fun ω ↦ C *ᵥ Xpred ω) 2 μ :=
    MemLp.of_eval fun i ↦ memLp_mulVec_coord C hXL2 i
  have hCδ_L2 : MemLp (fun ω ↦ C *ᵥ δ ω) 2 μ := MemLp.of_eval fun i ↦ memLp_mulVec_coord C hδL2 i
  have hCδ_0 : vecMean μ (fun ω ↦ C *ᵥ δ ω) = 0 := by
    ext i; rw [vecMean_apply (hCδ_L2.integrable one_le_two) i]
    have hδc := memLp_pi_iff.mp hδL2
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [integral_finsetSum Finset.univ fun j _ ↦ ((hδc j).integrable one_le_two).const_mul (C i j)]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [integral_const_mul]
      have h0 := congrFun hδ0 j
      rw [vecMean_apply (hδL2.integrable one_le_two) j, Pi.zero_apply] at h0
      simp [h0]
  have hCX_K_Cδ_zero : ∫ ω, (C *ᵥ Xpred ω) ⬝ᵥ (K *ᵥ (C *ᵥ δ ω)) ∂μ = 0 := by
    have hCδ_m : Measurable[m₀] (fun ω ↦ C *ᵥ δ ω) := (measurable_mulVec_map C).comp hδm
    have hCδ_ind : ProbabilityTheory.Indep (ℱ 0)
        (MeasurableSpace.comap (fun ω ↦ C *ᵥ δ ω) inferInstance) μ := by
      have hleδ : MeasurableSpace.comap δ inferInstance ≤
          MeasurableSpace.comap (fun ω ↦ (δ ω, η ω)) inferInstance := by
        change MeasurableSpace.comap (Prod.fst ∘ fun ω ↦ (δ ω, η ω)) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono measurable_fst.comap_le
      have hle : MeasurableSpace.comap (fun ω ↦ C *ᵥ δ ω) inferInstance ≤
          MeasurableSpace.comap δ inferInstance := by
        change MeasurableSpace.comap ((fun v : n → ℝ ↦ C *ᵥ v) ∘ δ) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_mulVec_map C).comap_le
      exact ProbabilityTheory.indep_of_indep_of_le_right
        (ProbabilityTheory.indep_of_indep_of_le_right hind hleδ) hle
    have hcond := condExp_dotProduct_mulVec_indep_zero ℱ hm K
      ((measurable_mulVec_map C).comp hXm.measurable).stronglyMeasurable hCXpred_L2
      hCδ_m hCδ_L2 hCδ_0 hCδ_ind
    have hcond' : μ[fun ω ↦ (C *ᵥ Xpred ω) ⬝ᵥ (K *ᵥ (C *ᵥ δ ω)) | ℱ 0] =ᵐ[μ] 0 := hcond
    rw [← integral_condExp hm, integral_congr_ae hcond']
    simp only [Pi.zero_apply, integral_zero]
  have hCδ_quad : ∫ ω, quadForm K (C *ᵥ δ ω) ∂μ = (Cᵀ * K * C * W).trace := by
    have h1 : ∀ ω, quadForm K (C *ᵥ δ ω) = quadForm (Cᵀ * K * C) (δ ω) :=
      fun ω ↦ (quadForm_transpose_mul_mul K C (δ ω)).symm
    simp_rw [h1]
    simpa [W, centeredVec_of_vecMean_eq_zero hδ0] using
      integral_quadForm_centeredVec (Cᵀ * K * C) hδL2
  have hζ_quad : ∫ ω, quadForm K (ζ ω) ∂μ = (K * Z_mat).trace := by
    have hζc := memLp_pi_iff.mp hζ_L2
    have hpt : ∀ ω, quadForm K (ζ ω) = ∑ i : q, ∑ j : q, K i j * (ζ ω j * ζ ω i) := fun ω ↦ by
      simp only [quadForm_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_ij : ∀ i j : q, Integrable (fun ω ↦ K i j * (ζ ω j * ζ ω i)) μ := fun i j ↦
      ((hζc j).integrable_mul (hζc i)).const_mul (K i j)
    have hint_i : ∀ i : q, Integrable (fun ω ↦ ∑ j : q, K i j * (ζ ω j * ζ ω i)) μ := fun i ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j
    simp_rw [hpt]
    have hs1 := integral_finsetSum Finset.univ (f := fun i ω ↦ ∑ j : q, K i j * (ζ ω j * ζ ω i))
      fun i _ ↦ hint_i i
    rw [hs1]
    simp only [Matrix.trace, Matrix.diag_apply, Z_mat]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs2 := integral_finsetSum Finset.univ (f := fun j ω ↦ K i j * (ζ ω j * ζ ω i))
      fun j _ ↦ hint_ij i j
    rw [hs2]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul (K i j) _
  have hK_quad : ∫ ω, quadForm K (Zy ω) ∂μ =
      ∫ ω, quadForm (Cᵀ * K * C) (X ω) ∂μ +
        2 * ∫ ω, X ω ⬝ᵥ (Cᵀ *ᵥ (K *ᵥ εbar)) ∂μ -
        2 * (Cᵀ * K * C * W).trace + (K * Z_mat).trace := by
    have hpt : ∀ ω, quadForm K (Zy ω) =
        quadForm (Cᵀ * K * C) (X ω) + 2 * (X ω ⬝ᵥ (Cᵀ *ᵥ (K *ᵥ εbar))) -
          2 * ((C *ᵥ X ω) ⬝ᵥ (K *ᵥ (C *ᵥ δ ω))) + quadForm K (ζ ω) := fun ω ↦ by
      rw [hZy_split ω, quadForm_add_of_isSymm hK (C *ᵥ X ω) (ζ ω),
        quadForm_transpose_mul_mul K C (X ω)]
      have h1 : (C *ᵥ X ω) ⬝ᵥ (K *ᵥ εbar) = X ω ⬝ᵥ (Cᵀ *ᵥ (K *ᵥ εbar)) :=
        dotProduct_mulVec_left C (X ω) (K *ᵥ εbar)
      have hsub_v : (C *ᵥ X ω) ⬝ᵥ (K *ᵥ ζ ω) =
          X ω ⬝ᵥ (Cᵀ *ᵥ (K *ᵥ εbar)) - (C *ᵥ X ω) ⬝ᵥ (K *ᵥ (C *ᵥ δ ω)) := by
        change (C *ᵥ X ω) ⬝ᵥ (K *ᵥ (εbar - C *ᵥ δ ω)) = _
        rw [Matrix.mulVec_sub, dotProduct_sub, h1]
      rw [hsub_v]; ring
    have hcross : ∫ ω, (C *ᵥ X ω) ⬝ᵥ (K *ᵥ (C *ᵥ δ ω)) ∂μ = (Cᵀ * K * C * W).trace := by
      have hpt' : ∀ ω, (C *ᵥ X ω) ⬝ᵥ (K *ᵥ (C *ᵥ δ ω)) =
          (C *ᵥ Xpred ω) ⬝ᵥ (K *ᵥ (C *ᵥ δ ω)) + quadForm K (C *ᵥ δ ω) := fun ω ↦ by
        have hCX' : C *ᵥ X ω = C *ᵥ Xpred ω + C *ᵥ δ ω := by simp [X, Matrix.mulVec_add]
        rw [hCX', add_dotProduct, quadForm_def]
      simp_rw [hpt']
      rw [integral_add (integrable_dotProduct_mulVec_of_L2 K hCXpred_L2 hCδ_L2)
        (integrable_quadForm_of_L2 K hCδ_L2), hCX_K_Cδ_zero, zero_add, hCδ_quad]
    have i1 := integrable_quadForm_of_L2 (Cᵀ * K * C) hX_L2
    have i2 := (integrable_dotProduct_const_of_L2 (Cᵀ *ᵥ (K *ᵥ εbar)) hX_L2).const_mul 2
    have i3 := (integrable_dotProduct_mulVec_of_L2 K hCX_L2 hCδ_L2).const_mul 2
    have i4 := integrable_quadForm_of_L2 K hζ_L2
    simp_rw [hpt]
    have ha1 := integral_add
      (f := fun ω ↦ quadForm (Cᵀ * K * C) (X ω) + 2 * (X ω ⬝ᵥ (Cᵀ *ᵥ (K *ᵥ εbar))) -
        2 * ((C *ᵥ X ω) ⬝ᵥ (K *ᵥ (C *ᵥ δ ω))))
      (g := fun ω ↦ quadForm K (ζ ω)) ((i1.add i2).sub i3) i4
    have ha2 := integral_sub
      (f := fun ω ↦ quadForm (Cᵀ * K * C) (X ω) + 2 * (X ω ⬝ᵥ (Cᵀ *ᵥ (K *ᵥ εbar))))
      (g := fun ω ↦ 2 * ((C *ᵥ X ω) ⬝ᵥ (K *ᵥ (C *ᵥ δ ω)))) (i1.add i2) i3
    have ha3 := integral_add (f := fun ω ↦ quadForm (Cᵀ * K * C) (X ω))
      (g := fun ω ↦ 2 * (X ω ⬝ᵥ (Cᵀ *ᵥ (K *ᵥ εbar)))) i1 i2
    rw [ha1, ha2, ha3]
    rw [integral_const_mul, integral_const_mul, hcross, hζ_quad]
  have hlin : ∫ ω, Zy ω ⬝ᵥ (Qo *ᵥ M) ∂μ =
      ∫ ω, X ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ M)) ∂μ + εbar ⬝ᵥ (Qo *ᵥ M) := by
    have hpt : ∀ ω, Zy ω ⬝ᵥ (Qo *ᵥ M) =
        X ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ M)) + (εbar ⬝ᵥ (Qo *ᵥ M) - (C *ᵥ δ ω) ⬝ᵥ (Qo *ᵥ M)) := fun ω ↦ by
      rw [hZy_split ω, add_dotProduct]
      have h1 : (C *ᵥ X ω) ⬝ᵥ (Qo *ᵥ M) = X ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ M)) :=
        dotProduct_mulVec_left C (X ω) (Qo *ᵥ M)
      have h2 : ζ ω ⬝ᵥ (Qo *ᵥ M) = εbar ⬝ᵥ (Qo *ᵥ M) - (C *ᵥ δ ω) ⬝ᵥ (Qo *ᵥ M) := by
        simp [ζ, sub_dotProduct]
      rw [h1, h2]
    simp_rw [hpt]
    have ha1 := integral_add (f := fun ω ↦ X ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ M)))
      (g := fun ω ↦ εbar ⬝ᵥ (Qo *ᵥ M) - (C *ᵥ δ ω) ⬝ᵥ (Qo *ᵥ M))
      (integrable_dotProduct_const_of_L2 _ hX_L2)
      ((integrable_const _).sub (integrable_dotProduct_const_of_L2 _ hCδ_L2))
    have ha2 := integral_sub (f := fun _ : Ω ↦ εbar ⬝ᵥ (Qo *ᵥ M))
      (g := fun ω ↦ (C *ᵥ δ ω) ⬝ᵥ (Qo *ᵥ M))
      (integrable_const _) (integrable_dotProduct_const_of_L2 _ hCδ_L2)
    rw [ha1, ha2]
    rw [integral_const, integral_dotProduct_const_eq_zero (Qo *ᵥ M) hCδ_L2 hCδ_0, sub_zero]
    simp
  have hrhs_int : ∫ ω, (4 * quadForm (Cᵀ * Qo * P * Qo * C) (X ω) +
        4 * (X ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ (M + (2 : ℝ) • (P *ᵥ (Qo *ᵥ εbar))))))) ∂μ =
      4 * ∫ ω, quadForm (Cᵀ * K * C) (X ω) ∂μ +
        4 * ∫ ω, X ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ M)) ∂μ +
        8 * ∫ ω, X ω ⬝ᵥ (Cᵀ *ᵥ (K *ᵥ εbar)) ∂μ := by
    have hvec : Cᵀ *ᵥ (Qo *ᵥ (M + (2 : ℝ) • (P *ᵥ (Qo *ᵥ εbar)))) =
        Cᵀ *ᵥ (Qo *ᵥ M) + (2 : ℝ) • (Cᵀ *ᵥ (K *ᵥ εbar)) := by
      simp [K, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hpt1 : ∀ ω, 4 * quadForm (Cᵀ * Qo * P * Qo * C) (X ω) +
        4 * (X ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ (M + (2 : ℝ) • (P *ᵥ (Qo *ᵥ εbar)))))) =
        4 * quadForm (Cᵀ * K * C) (X ω) +
          (4 * (X ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ M))) + 8 * (X ω ⬝ᵥ (Cᵀ *ᵥ (K *ᵥ εbar)))) := fun ω ↦ by
      rw [hvec, dotProduct_add, dotProduct_smul, smul_eq_mul]; simp only [K, Matrix.mul_assoc]; ring
    simp_rw [hpt1]
    have ha1 := integral_add (f := fun ω ↦ 4 * quadForm (Cᵀ * K * C) (X ω))
      (g := fun ω ↦ 4 * (X ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ M))) + 8 * (X ω ⬝ᵥ (Cᵀ *ᵥ (K *ᵥ εbar))))
      ((integrable_quadForm_of_L2 (Cᵀ * K * C) hX_L2).const_mul 4)
      (((integrable_dotProduct_const_of_L2 _ hX_L2).const_mul 4).add
        ((integrable_dotProduct_const_of_L2 _ hX_L2).const_mul 8))
    have ha2 := integral_add (f := fun ω ↦ 4 * (X ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ M))))
      (g := fun ω ↦ 8 * (X ω ⬝ᵥ (Cᵀ *ᵥ (K *ᵥ εbar))))
      ((integrable_dotProduct_const_of_L2 _ hX_L2).const_mul 4)
      ((integrable_dotProduct_const_of_L2 _ hX_L2).const_mul 8)
    rw [ha1, ha2]
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  rw [hbase, hK_quad, hlin, hrhs_int]; dsimp [K]; simp only [Matrix.mul_assoc]; ring

end SingleStepLemmas

section Proposition1AndLemma1

variable {Ω n m q : Type*} [m₀ : MeasurableSpace Ω] [Fintype n] [Fintype m] [Fintype q]

/-- Repaired TQCQP state constraint functional
`∑_{t=1}^N E[4 x_tᵀ Q_s W Q_s x_t + 4 x_tᵀ Q_s M_w]`. -/
@[expose] noncomputable def tqcqpStateConstraint (μ : Measure Ω) (Qs W : Matrix n n ℝ) (Mw : n → ℝ)
    (x : ℕ → Ω → n → ℝ) (N : ℕ) : ℝ :=
  ∫ ω, ∑ t ∈ Finset.Icc 1 N, (4 * quadForm (Qs * W * Qs) (x t ω) + 4 * (x t ω ⬝ᵥ (Qs *ᵥ Mw))) ∂μ

lemma tqcqpStateConstraint_def (μ : Measure Ω) (Qs W : Matrix n n ℝ) (Mw : n → ℝ)
    (x : ℕ → Ω → n → ℝ) (N : ℕ) :
    tqcqpStateConstraint μ Qs W Mw x N =
      ∫ ω, ∑ t ∈ Finset.Icc 1 N,
        (4 * quadForm (Qs * W * Qs) (x t ω) + 4 * (x t ω ⬝ᵥ (Qs *ᵥ Mw))) ∂μ := rfl

/-- Repaired TQCQP output constraint functional
`∑_{t=1}^N E[4 x_tᵀ Cᵀ Q_o P Q_o C x_t + 4 x_tᵀ Cᵀ Q_o (M + 2 P Q_o ε̄)]`. -/
@[expose] noncomputable def tqcqpOutputConstraint (μ : Measure Ω) (Qo : Matrix q q ℝ)
    (C : Matrix q n ℝ) (P : Matrix q q ℝ) (M εbar : q → ℝ) (x : ℕ → Ω → n → ℝ) (N : ℕ) : ℝ :=
  ∫ ω, ∑ t ∈ Finset.Icc 1 N,
    (4 * quadForm (Cᵀ * Qo * P * Qo * C) (x t ω) +
      4 * (x t ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ (M + (2 : ℝ) • (P *ᵥ (Qo *ᵥ εbar))))))) ∂μ

lemma tqcqpOutputConstraint_def (μ : Measure Ω) (Qo : Matrix q q ℝ)
    (C : Matrix q n ℝ) (P : Matrix q q ℝ) (M εbar : q → ℝ) (x : ℕ → Ω → n → ℝ) (N : ℕ) :
    tqcqpOutputConstraint μ Qo C P M εbar x N =
      ∫ ω, ∑ t ∈ Finset.Icc 1 N,
        (4 * quadForm (Cᵀ * Qo * P * Qo * C) (x t ω) +
          4 * (x t ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ (M + (2 : ℝ) • (P *ᵥ (Qo *ᵥ εbar))))))) ∂μ := rfl

/-- Repaired TQCQP state tolerance `ε̄_s = ε_s - N m_w + 4 N tr(Q_s W Q_s W)`. -/
@[expose] def tqcqpStateThreshold (εs mw : ℝ) (Qs W : Matrix n n ℝ) (N : ℕ) : ℝ :=
  εs - (N : ℝ) * mw + 4 * (N : ℝ) * (Qs * W * Qs * W).trace

lemma tqcqpStateThreshold_def (εs mw : ℝ) (Qs W : Matrix n n ℝ) (N : ℕ) :
    tqcqpStateThreshold εs mw Qs W N =
      εs - (N : ℝ) * mw + 4 * (N : ℝ) * (Qs * W * Qs * W).trace := rfl

/-- Repaired TQCQP output tolerance
`ε̄_o = ε_o - N m_{wε} - 4 N ε̄ᵀ Q_o M + 8 N tr(Cᵀ Q_o P Q_o C W) - 4 N tr(Q_o P Q_o Z)`. -/
@[expose] def tqcqpOutputThreshold (εo mwε : ℝ) (Qo P : Matrix q q ℝ) (C : Matrix q n ℝ)
    (W : Matrix n n ℝ) (Z : Matrix q q ℝ) (M εbar : q → ℝ) (N : ℕ) : ℝ :=
  εo - (N : ℝ) * mwε - 4 * (N : ℝ) * (εbar ⬝ᵥ (Qo *ᵥ M)) +
    8 * (N : ℝ) * (Cᵀ * Qo * P * Qo * C * W).trace - 4 * (N : ℝ) * (Qo * P * Qo * Z).trace

lemma tqcqpOutputThreshold_def (εo mwε : ℝ) (Qo P : Matrix q q ℝ) (C : Matrix q n ℝ)
    (W : Matrix n n ℝ) (Z : Matrix q q ℝ) (M εbar : q → ℝ) (N : ℕ) :
    tqcqpOutputThreshold εo mwε Qo P C W Z M εbar N =
      εo - (N : ℝ) * mwε - 4 * (N : ℝ) * (εbar ⬝ᵥ (Qo *ᵥ M)) +
        8 * (N : ℝ) * (Cᵀ * Qo * P * Qo * C * W).trace -
        4 * (N : ℝ) * (Qo * P * Qo * Z).trace := rfl

omit [Fintype q] in
private lemma indep_centered_of_pair {μ : Measure Ω} (ℱ : ℕ → MeasurableSpace Ω) (t : ℕ)
    {w : Ω → n → ℝ} {ε : Ω → q → ℝ}
    (hind : ProbabilityTheory.Indep (ℱ t)
      (MeasurableSpace.comap (fun ω ↦ (w ω, ε ω)) inferInstance) μ) :
    ProbabilityTheory.Indep (ℱ t) (MeasurableSpace.comap (centeredVec μ w) inferInstance) μ := by
  refine ProbabilityTheory.indep_of_indep_of_le_right hind ?_
  change MeasurableSpace.comap
    ((fun pair : (n → ℝ) × (q → ℝ) ↦ pair.1 - vecMean μ w) ∘ fun ω ↦ (w ω, ε ω)) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_fst.sub measurable_const).comap_le

private lemma indep_centered_pair_of_pair {μ : Measure Ω} (ℱ : ℕ → MeasurableSpace Ω) (t : ℕ)
    {w : Ω → n → ℝ} {ε : Ω → q → ℝ}
    (hind : ProbabilityTheory.Indep (ℱ t)
      (MeasurableSpace.comap (fun ω ↦ (w ω, ε ω)) inferInstance) μ) :
    ProbabilityTheory.Indep (ℱ t) (MeasurableSpace.comap
      (fun ω ↦ (centeredVec μ w ω, centeredVec μ ε ω)) inferInstance) μ := by
  refine ProbabilityTheory.indep_of_indep_of_le_right hind ?_
  change MeasurableSpace.comap ((fun pair : (n → ℝ) × (q → ℝ) ↦
      (pair.1 - vecMean μ w, pair.2 - vecMean μ ε)) ∘ fun ω ↦ (w ω, ε ω)) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    ((measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const)).comap_le

omit m₀ [Fintype q] in
private lemma stronglyMeasurable_step_pred_state {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {x : ℕ → Ω → n → ℝ} {y : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {t : ℕ}
    (hu_sm : StronglyMeasurable[obsFiltration y u (t - 1)] (u (t - 1))) (c : n → ℝ) :
    StronglyMeasurable[extFiltration x y u (t - 1)]
      (fun ω ↦ A *ᵥ x (t - 1) ω + B *ᵥ u (t - 1) ω + c) := by
  let mExt := extFiltration x y u (t - 1)
  have hx_m : Measurable[mExt] (x (t - 1)) :=
    measurable_extFiltration_state x y u (k := t - 1) (t := t - 1) le_rfl
  have hu_m : Measurable[mExt] (u (t - 1)) :=
    hu_sm.measurable.mono (obsFiltration_le_extFiltration x y u (t - 1)) le_rfl
  have hc : Measurable[mExt] (fun _ : Ω ↦ c) := @measurable_const (n → ℝ) Ω _ mExt c
  have h1 : Measurable[mExt] (fun ω ↦ A *ᵥ x (t - 1) ω) :=
    (measurable_mulVec_map A).comp hx_m
  have h2 : Measurable[mExt] (fun ω ↦ B *ᵥ u (t - 1) ω) :=
    (measurable_mulVec_map B).comp hu_m
  have h12 : Measurable[mExt] (fun ω ↦ A *ᵥ x (t - 1) ω + B *ᵥ u (t - 1) ω) :=
    @Measurable.add (n → ℝ) Ω _ _ mExt _ _ _ h1 h2
  exact (@Measurable.add (n → ℝ) Ω _ _ mExt _ _ _ h12 hc).stronglyMeasurable

omit [Fintype q] in
/-- Proposition 1 (State Risk Constraint Reformulation). -/
theorem stateRiskCost_eq_tqcqp {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ) {Qs : Matrix n n ℝ}
    (hQs : Qs.IsSymm) {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ}
    {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t)) (hε_meas : ∀ t, Measurable (ε t))
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L4 : ∀ t ∈ Set.Icc 1 N, HasFiniteFourthMoment μ (w t))
    (hind : IsNoiseProcessIndependent μ x₀ w ε)
    (hu_adm : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N)
    (W : Matrix n n ℝ) (Mw : n → ℝ) (mw : ℝ)
    (hw_cov : ∀ t ∈ Set.Icc 1 N, covMatrix μ (w t) = W)
    (hw_third : ∀ t ∈ Set.Icc 1 N, thirdMomentVec μ Qs (w t) = Mw)
    (hw_fourth : ∀ t ∈ Set.Icc 1 N, fourthCentralQuad μ Qs (w t) = mw) :
    stateRiskCost μ (extFiltration (stateProcess A B x₀ w u)
      (outputProcess C (stateProcess A B x₀ w u) ε) u) Qs (stateProcess A B x₀ w u) N =
      tqcqpStateConstraint μ Qs W Mw (stateProcess A B x₀ w u) N +
        (N : ℝ) * mw - 4 * (N : ℝ) * (Qs * W * Qs * W).trace := by
  let x := stateProcess A B x₀ w u
  let y := outputProcess C x ε
  let ℱbar := extFiltration x y u
  have hfilt := admissible_filtrations_le_and_measurable A B C hx₀_meas
    (fun t _ ↦ hw_meas t) (fun t _ ↦ hε_meas t) (fun t ht ↦ (hu_adm t ht).1)
  have hxL2 := memLp_stateProcess A B C hx₀_L2 (fun t ht ↦ (hw_L4 t ht).memLp_two) hu_adm
  have hind_step := indep_extFiltration_noise_of_admissible A B C hx₀_meas hw_meas hε_meas hind
    (fun t ht ↦ (hu_adm t ht).1)
  have hstep : ∀ t ∈ Finset.Icc 1 N,
      Integrable (fun ω ↦ (quadForm Qs (x t ω) -
        μ[fun ω' ↦ quadForm Qs (x t ω') | ℱbar (t - 1)] ω) ^ 2) μ ∧
      ∫ ω, (quadForm Qs (x t ω) - μ[fun ω' ↦ quadForm Qs (x t ω') | ℱbar (t - 1)] ω) ^ 2 ∂μ =
        mw - 4 * (Qs * W * Qs * W).trace +
          ∫ ω, (4 * quadForm (Qs * W * Qs) (x t ω) + 4 * (x t ω ⬝ᵥ (Qs *ᵥ Mw))) ∂μ := by
    intro t ht
    have ht_set : t ∈ Set.Icc 1 N := Finset.mem_Icc.mp ht
    have ht1 : 1 ≤ t := ht_set.1; have htN : t ≤ N := ht_set.2
    have hsub_lt : t - 1 < N := by omega
    have hm_le : ℱbar (t - 1) ≤ m₀ := (hfilt (t - 1) hsub_lt.le).2.1
    let Z : Ω → n → ℝ := fun ω ↦ A *ᵥ x (t - 1) ω + B *ᵥ u (t - 1) ω + vecMean μ (w t)
    let δ : Ω → n → ℝ := centeredVec μ (w t)
    have hZ_sm : StronglyMeasurable[ℱbar (t - 1)] Z :=
      stronglyMeasurable_step_pred_state (hu_adm (t - 1) hsub_lt).1 (vecMean μ (w t))
    have hZ_L2 : MemLp Z 2 μ :=
      ((MemLp.of_eval fun i ↦ memLp_mulVec_coord A (hxL2 (t - 1) hsub_lt.le) i).add
        (MemLp.of_eval fun i ↦ memLp_mulVec_coord B (hu_adm (t - 1) hsub_lt).2 i)).add
        (memLp_const _)
    have hδ_m : Measurable δ := (hw_meas t).sub measurable_const
    have hδ_L4 : HasFiniteFourthMoment μ δ := (hw_L4 t ht_set).centeredVec
    have hδ_0 : vecMean μ δ = 0 := vecMean_centeredVec μ (hw_L4 t ht_set).integrable
    have hδ_ind := indep_centered_of_pair (q := q) ℱbar (t - 1) (hind_step t ht_set)
    have hx_eq : ∀ ω, x t ω = Z ω + δ ω := fun ω ↦ by
      have ht_succ : t = (t - 1) + 1 := by omega
      nth_rw 1 [ht_succ]; simp only [x, stateProcess_succ, Z, δ, centeredVec_def]
      ext i; simp only [Pi.add_apply, Pi.sub_apply]
      rw [show t - 1 + 1 = t by omega]; ring
    have haux := predictiveVar_quadForm_add_indep_aux (fun _ ↦ ℱbar (t - 1)) hm_le hQs hZ_sm
      hZ_L2 hδ_m hδ_L4 hδ_0 hδ_ind
    have hstat := integral_predictiveVar_stateStep (fun _ ↦ ℱbar (t - 1)) hm_le hQs hZ_sm hZ_L2
      hδ_m hδ_L4 hδ_0 hδ_ind
    have hcov_eq : covMatrix μ δ = W := by
      rw [← hw_cov t ht_set]
      ext i j; simp [covMatrix_apply, δ, centeredVec_of_vecMean_eq_zero hδ_0]
    have hMw_eq : thirdMomentVec μ Qs δ = Mw := by
      rw [← hw_third t ht_set]; simp [thirdMomentVec_def, δ, centeredVec_of_vecMean_eq_zero hδ_0]
    have hmw_eq : fourthCentralQuad μ Qs δ = mw := by
      rw [← hw_fourth t ht_set]
      have hcov_δ : covMatrix μ δ = covMatrix μ (w t) := by
        ext i j; simp [covMatrix_apply, δ, centeredVec_of_vecMean_eq_zero hδ_0]
      simp [fourthCentralQuad_def, δ, centeredVec_of_vecMean_eq_zero hδ_0, hcov_δ]
    simp_rw [← hx_eq] at haux hstat; rw [hcov_eq, hMw_eq, hmw_eq] at hstat
    exact ⟨haux.1, hstat⟩
  have hrhs_int : ∀ t ∈ Finset.Icc 1 N,
      Integrable (fun ω ↦ 4 * quadForm (Qs * W * Qs) (x t ω) + 4 * (x t ω ⬝ᵥ (Qs *ᵥ Mw))) μ :=
    fun t ht ↦ ((integrable_quadForm_of_L2 (Qs * W * Qs)
      (hxL2 t (Finset.mem_Icc.mp ht).2)).const_mul 4).add
      ((integrable_dotProduct_const_of_L2 _ (hxL2 t (Finset.mem_Icc.mp ht).2)).const_mul 4)
  rw [stateRiskCost_def, tqcqpStateConstraint_def]
  have hs_l := integral_finsetSum (Finset.Icc 1 N)
    (f := fun t ω ↦ (quadForm Qs (x t ω) - μ[fun ω' ↦ quadForm Qs (x t ω') | ℱbar (t - 1)] ω) ^ 2)
    fun t ht ↦ (hstep t ht).1
  have hs_r := integral_finsetSum (Finset.Icc 1 N)
    (f := fun t ω ↦ 4 * quadForm (Qs * W * Qs) (x t ω) + 4 * (x t ω ⬝ᵥ (Qs *ᵥ Mw))) hrhs_int
  rw [hs_l, hs_r]
  have hsum_eq : ∑ t ∈ Finset.Icc 1 N, ∫ ω, (quadForm Qs (x t ω) -
        μ[fun ω' ↦ quadForm Qs (x t ω') | ℱbar (t - 1)] ω) ^ 2 ∂μ =
      ∑ t ∈ Finset.Icc 1 N, (mw - 4 * (Qs * W * Qs * W).trace +
        ∫ ω, (4 * quadForm (Qs * W * Qs) (x t ω) + 4 * (x t ω ⬝ᵥ (Qs *ᵥ Mw))) ∂μ) :=
    Finset.sum_congr rfl fun t ht ↦ (hstep t ht).2
  rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
  simp only [Nat.add_one_sub_one, nsmul_eq_mul]; ring

/-- Proposition 1 (Output Risk Constraint Reformulation). -/
theorem outputRiskCost_eq_tqcqp {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ) {Qo : Matrix q q ℝ}
    (hQo : Qo.IsSymm) {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ}
    {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t)) (hε_meas : ∀ t, Measurable (ε t))
    (hx₀_L2 : MemLp x₀ 2 μ)
    (hw_L4 : ∀ t ∈ Set.Icc 1 N, HasFiniteFourthMoment μ (w t))
    (hε_L4 : ∀ t ∈ Set.Icc 1 N, HasFiniteFourthMoment μ (ε t))
    (hind : IsNoiseProcessIndependent μ x₀ w ε)
    (hu_adm : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N)
    (εbar : q → ℝ) (W : Matrix n n ℝ) (H : Matrix n q ℝ) (E P : Matrix q q ℝ)
    (M : q → ℝ) (mwε : ℝ) (Z : Matrix q q ℝ)
    (hε_mean : ∀ t ∈ Set.Icc 1 N, vecMean μ (ε t) = εbar)
    (hw_cov : ∀ t ∈ Set.Icc 1 N, covMatrix μ (w t) = W)
    (hε_cov : ∀ t ∈ Set.Icc 1 N, covMatrix μ (ε t) = E)
    (hwε_cross : ∀ t ∈ Set.Icc 1 N, crossCovMatrix μ (w t) (ε t) = H)
    (hP : P = combinedNoiseCov C W H E)
    (hp_third : ∀ t ∈ Set.Icc 1 N, combinedThirdMomentVec μ C Qo (w t) (ε t) = M)
    (hp_fourth : ∀ t ∈ Set.Icc 1 N, combinedFourthCentralQuad μ C Qo (w t) (ε t) = mwε)
    (hZ : ∀ t ∈ Set.Icc 1 N, zetaSecondMoment μ C (w t) (ε t) = Z) :
    outputRiskCost μ (extFiltration (stateProcess A B x₀ w u)
      (outputProcess C (stateProcess A B x₀ w u) ε) u) Qo
      (outputProcess C (stateProcess A B x₀ w u) ε) N =
      tqcqpOutputConstraint μ Qo C P M εbar (stateProcess A B x₀ w u) N +
        (N : ℝ) * mwε + 4 * (N : ℝ) * (εbar ⬝ᵥ (Qo *ᵥ M)) -
        8 * (N : ℝ) * (Cᵀ * Qo * P * Qo * C * W).trace +
        4 * (N : ℝ) * (Qo * P * Qo * Z).trace := by
  let x := stateProcess A B x₀ w u
  let y := outputProcess C x ε
  let ℱbar := extFiltration x y u
  have hfilt := admissible_filtrations_le_and_measurable A B C hx₀_meas
    (fun t _ ↦ hw_meas t) (fun t _ ↦ hε_meas t) (fun t ht ↦ (hu_adm t ht).1)
  have hxL2 := memLp_stateProcess A B C hx₀_L2 (fun t ht ↦ (hw_L4 t ht).memLp_two) hu_adm
  have hind_step := indep_extFiltration_noise_of_admissible A B C hx₀_meas hw_meas hε_meas hind
    (fun t ht ↦ (hu_adm t ht).1)
  have hstep : ∀ t ∈ Finset.Icc 1 N,
      Integrable (fun ω ↦ (quadForm Qo (y t ω) -
        μ[fun ω' ↦ quadForm Qo (y t ω') | ℱbar (t - 1)] ω) ^ 2) μ ∧
      ∫ ω, (quadForm Qo (y t ω) - μ[fun ω' ↦ quadForm Qo (y t ω') | ℱbar (t - 1)] ω) ^ 2 ∂μ =
        mwε + 4 * (εbar ⬝ᵥ (Qo *ᵥ M)) - 8 * (Cᵀ * Qo * P * Qo * C * W).trace +
          4 * (Qo * P * Qo * Z).trace +
          ∫ ω, (4 * quadForm (Cᵀ * Qo * P * Qo * C) (x t ω) +
            4 * (x t ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ (M + (2 : ℝ) • (P *ᵥ (Qo *ᵥ εbar))))))) ∂μ := by
    intro t ht
    have ht_set : t ∈ Set.Icc 1 N := Finset.mem_Icc.mp ht
    have ht1 : 1 ≤ t := ht_set.1; have htN : t ≤ N := ht_set.2
    have hsub_lt : t - 1 < N := by omega
    have hm_le : ℱbar (t - 1) ≤ m₀ := (hfilt (t - 1) hsub_lt.le).2.1
    let Xpred : Ω → n → ℝ := fun ω ↦ A *ᵥ x (t - 1) ω + B *ᵥ u (t - 1) ω + vecMean μ (w t)
    let δ : Ω → n → ℝ := centeredVec μ (w t)
    let η : Ω → q → ℝ := centeredVec μ (ε t)
    have hX_sm : StronglyMeasurable[ℱbar (t - 1)] Xpred :=
      stronglyMeasurable_step_pred_state (hu_adm (t - 1) hsub_lt).1 (vecMean μ (w t))
    have hX_L2 : MemLp Xpred 2 μ :=
      ((MemLp.of_eval fun i ↦ memLp_mulVec_coord A (hxL2 (t - 1) hsub_lt.le) i).add
        (MemLp.of_eval fun i ↦ memLp_mulVec_coord B (hu_adm (t - 1) hsub_lt).2 i)).add
        (memLp_const _)
    have hδ_m : Measurable δ := (hw_meas t).sub measurable_const
    have hη_m : Measurable η := (hε_meas t).sub measurable_const
    have hδ_L4 : HasFiniteFourthMoment μ δ := (hw_L4 t ht_set).centeredVec
    have hη_L4 : HasFiniteFourthMoment μ η := (hε_L4 t ht_set).centeredVec
    have hδ_0 : vecMean μ δ = 0 := vecMean_centeredVec μ (hw_L4 t ht_set).integrable
    have hη_0 : vecMean μ η = 0 := vecMean_centeredVec μ (hε_L4 t ht_set).integrable
    have hp_ind := indep_centered_pair_of_pair ℱbar (t - 1) (hind_step t ht_set)
    have hx_eq : ∀ ω, x t ω = Xpred ω + δ ω := fun ω ↦ by
      have ht_succ : t = (t - 1) + 1 := by omega
      nth_rw 1 [ht_succ]; simp only [x, stateProcess_succ, Xpred, δ, centeredVec_def]
      ext i; simp only [Pi.add_apply, Pi.sub_apply]
      rw [show t - 1 + 1 = t by omega]; ring
    have hy_eq : ∀ ω, y t ω = C *ᵥ (Xpred ω + δ ω) + (εbar + η ω) := fun ω ↦ by
      simp only [y, outputProcess_apply, ← hx_eq ω, η, centeredVec_def, hε_mean t ht_set]
      ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    let p_t : Ω → q → ℝ := fun ω ↦ C *ᵥ δ ω + η ω
    have hp_eq : p_t = combinedNoise μ C (w t) (ε t) := by
      ext ω i; simp [p_t, combinedNoise_def, δ, η]
    have hZy_sm : StronglyMeasurable[ℱbar (t - 1)] (fun ω ↦ C *ᵥ Xpred ω + εbar) :=
      ((measurable_mulVec_add_map C εbar).comp hX_sm.measurable).stronglyMeasurable
    have hZy_L2 : MemLp (fun ω ↦ C *ᵥ Xpred ω + εbar) 2 μ :=
      (MemLp.of_eval fun i ↦ memLp_mulVec_coord C hX_L2 i).add (memLp_const _)
    have hp_m : Measurable p_t := (measurable_pair_mulVec_add C).comp (hδ_m.prodMk hη_m)
    have hp_L4 : HasFiniteFourthMoment μ p_t := (hδ_L4.mulVec C).add hη_L4
    have hp_0 : vecMean μ p_t = 0 := hp_eq ▸
      vecMean_combinedNoise μ C (hw_L4 t ht_set).integrable (hε_L4 t ht_set).integrable
    have hp_ind2 : ProbabilityTheory.Indep (ℱbar (t - 1))
        (MeasurableSpace.comap p_t inferInstance) μ := by
      refine ProbabilityTheory.indep_of_indep_of_le_right hp_ind ?_
      change MeasurableSpace.comap
        ((fun pair : (n → ℝ) × (q → ℝ) ↦ C *ᵥ pair.1 + pair.2) ∘ fun ω ↦ (δ ω, η ω))
        inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pair_mulVec_add C).comap_le
    have hy_split : ∀ ω, y t ω = (C *ᵥ Xpred ω + εbar) + p_t ω := fun ω ↦ by
      rw [hy_eq ω]; ext i; simp [p_t, Matrix.mulVec_add]; ring
    have hint_step := (predictiveVar_quadForm_add_indep_aux (fun _ ↦ ℱbar (t - 1)) hm_le hQo
      hZy_sm hZy_L2 hp_m hp_L4 hp_0 hp_ind2).1
    simp_rw [← hy_split] at hint_step
    have hstat := integral_predictiveVar_outputStep (fun _ ↦ ℱbar (t - 1)) hm_le C hQo εbar
      hX_sm hX_L2 hδ_m hδ_L4 hδ_0 hη_m hη_L4 hη_0 hp_ind
    dsimp only at hstat
    have hW_eq : covMatrix μ δ = W := by
      rw [← hw_cov t ht_set]
      ext i j; simp [covMatrix_apply, δ, centeredVec_of_vecMean_eq_zero hδ_0]
    have hE_eq : covMatrix μ η = E := by
      rw [← hε_cov t ht_set]
      ext i j; simp [covMatrix_apply, η, centeredVec_of_vecMean_eq_zero hη_0]
    have hH_eq : crossCovMatrix μ δ η = H := by
      rw [← hwε_cross t ht_set]
      ext i j; simp [crossCovMatrix_apply, δ, η, centeredVec_of_vecMean_eq_zero hδ_0,
        centeredVec_of_vecMean_eq_zero hη_0]
    have hP_eq : combinedNoiseCov C (covMatrix μ δ) (crossCovMatrix μ δ η) (covMatrix μ η) = P := by
      rw [hW_eq, hH_eq, hE_eq, hP]
    have hM_eq : thirdMomentVec μ Qo p_t = M := by
      rw [← hp_third t ht_set, combinedThirdMomentVec_def, hp_eq]
    have hmwε_eq : fourthCentralQuad μ Qo p_t = mwε := by
      rw [← hp_fourth t ht_set, combinedFourthCentralQuad_def, hp_eq]
    have hZ_eq : (fun i j ↦ ∫ ω, (εbar - C *ᵥ δ ω) i * (εbar - C *ᵥ δ ω) j ∂μ) = Z := by
      rw [← hZ t ht_set]; ext i j; simp [zetaSecondMoment_apply, hε_mean t ht_set, δ]
    simp_rw [← hy_eq, ← hx_eq] at hstat
    change ∫ ω, (quadForm Qo (y t ω) -
        μ[fun ω' ↦ quadForm Qo (y t ω') | ℱbar (t - 1)] ω) ^ 2 ∂μ = _ at hstat
    rw [hP_eq, hW_eq, hM_eq, hmwε_eq, hZ_eq] at hstat
    exact ⟨hint_step, hstat⟩
  have hrhs_int : ∀ t ∈ Finset.Icc 1 N,
      Integrable (fun ω ↦ 4 * quadForm (Cᵀ * Qo * P * Qo * C) (x t ω) +
        4 * (x t ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ (M + (2 : ℝ) • (P *ᵥ (Qo *ᵥ εbar))))))) μ :=
    fun t ht ↦ ((integrable_quadForm_of_L2 (Cᵀ * Qo * P * Qo * C)
      (hxL2 t (Finset.mem_Icc.mp ht).2)).const_mul 4).add
      ((integrable_dotProduct_const_of_L2 _ (hxL2 t (Finset.mem_Icc.mp ht).2)).const_mul 4)
  rw [outputRiskCost_def, tqcqpOutputConstraint_def]
  have hs_l := integral_finsetSum (Finset.Icc 1 N)
    (f := fun t ω ↦ (quadForm Qo (y t ω) - μ[fun ω' ↦ quadForm Qo (y t ω') | ℱbar (t - 1)] ω) ^ 2)
    fun t ht ↦ (hstep t ht).1
  have hs_r := integral_finsetSum (Finset.Icc 1 N)
    (f := fun t ω ↦ 4 * quadForm (Cᵀ * Qo * P * Qo * C) (x t ω) +
      4 * (x t ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ (M + (2 : ℝ) • (P *ᵥ (Qo *ᵥ εbar))))))) hrhs_int
  rw [hs_l, hs_r]
  have hsum_eq : ∑ t ∈ Finset.Icc 1 N, ∫ ω, (quadForm Qo (y t ω) -
        μ[fun ω' ↦ quadForm Qo (y t ω') | ℱbar (t - 1)] ω) ^ 2 ∂μ =
      ∑ t ∈ Finset.Icc 1 N, (mwε + 4 * (εbar ⬝ᵥ (Qo *ᵥ M)) -
        8 * (Cᵀ * Qo * P * Qo * C * W).trace + 4 * (Qo * P * Qo * Z).trace +
        ∫ ω, (4 * quadForm (Cᵀ * Qo * P * Qo * C) (x t ω) +
          4 * (x t ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ (M + (2 : ℝ) • (P *ᵥ (Qo *ᵥ εbar))))))) ∂μ) :=
    Finset.sum_congr rfl fun t ht ↦ (hstep t ht).2
  rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
  simp only [Nat.add_one_sub_one, nsmul_eq_mul]; ring

/-- Full Proposition 1 equivalence between Problem (8) and the repaired sequential TQCQP,
connected directly to `primal_optimal_of_constraint_shift`. -/
theorem tqcqp_reformulation_iff {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) {Qs : Matrix n n ℝ} {Qo : Matrix q q ℝ}
    (hQs : Qs.IsSymm) (hQo : Qo.IsSymm) {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ}
    {ε : ℕ → Ω → q → ℝ} {N : ℕ}
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t)) (hε_meas : ∀ t, Measurable (ε t))
    (hx₀_L2 : MemLp x₀ 2 μ)
    (hw_L4 : ∀ t ∈ Set.Icc 1 N, HasFiniteFourthMoment μ (w t))
    (hε_L4 : ∀ t ∈ Set.Icc 1 N, HasFiniteFourthMoment μ (ε t))
    (hind : IsNoiseProcessIndependent μ x₀ w ε)
    (εbar : q → ℝ) (W : Matrix n n ℝ) (H : Matrix n q ℝ) (E P : Matrix q q ℝ)
    (Mw : n → ℝ) (mw : ℝ) (M : q → ℝ) (mwε : ℝ) (Z : Matrix q q ℝ)
    (hε_mean : ∀ t ∈ Set.Icc 1 N, vecMean μ (ε t) = εbar)
    (hw_cov : ∀ t ∈ Set.Icc 1 N, covMatrix μ (w t) = W)
    (hε_cov : ∀ t ∈ Set.Icc 1 N, covMatrix μ (ε t) = E)
    (hwε_cross : ∀ t ∈ Set.Icc 1 N, crossCovMatrix μ (w t) (ε t) = H)
    (hP : P = combinedNoiseCov C W H E)
    (hw_third : ∀ t ∈ Set.Icc 1 N, thirdMomentVec μ Qs (w t) = Mw)
    (hw_fourth : ∀ t ∈ Set.Icc 1 N, fourthCentralQuad μ Qs (w t) = mw)
    (hp_third : ∀ t ∈ Set.Icc 1 N, combinedThirdMomentVec μ C Qo (w t) (ε t) = M)
    (hp_fourth : ∀ t ∈ Set.Icc 1 N, combinedFourthCentralQuad μ C Qo (w t) (ε t) = mwε)
    (hZ : ∀ t ∈ Set.Icc 1 N, zetaSecondMoment μ C (w t) (ε t) = Z)
    (εs εo : ℝ) :
    (let xFn : (ℕ → Ω → m → ℝ) → ℕ → Ω → n → ℝ := fun u ↦ stateProcess A B x₀ w u
    let yFn : (ℕ → Ω → m → ℝ) → ℕ → Ω → q → ℝ := fun u ↦ outputProcess C (xFn u) ε
    let 𝒰 : Set (ℕ → Ω → m → ℝ) := {u | IsAdmissibleControl μ (yFn u) u N}
    let J₀ : (ℕ → Ω → m → ℝ) → ℝ := fun u ↦ lqCost μ Q R (xFn u) u N
    let Js₀ : (ℕ → Ω → m → ℝ) → ℝ :=
      fun u ↦ stateRiskCost μ (extFiltration (xFn u) (yFn u) u) Qs (xFn u) N
    let Jo₀ : (ℕ → Ω → m → ℝ) → ℝ :=
      fun u ↦ outputRiskCost μ (extFiltration (xFn u) (yFn u) u) Qo (yFn u) N
    let Js : (ℕ → Ω → m → ℝ) → ℝ := fun u ↦ tqcqpStateConstraint μ Qs W Mw (xFn u) N
    let Jo : (ℕ → Ω → m → ℝ) → ℝ := fun u ↦ tqcqpOutputConstraint μ Qo C P M εbar (xFn u) N
    let εsBar := tqcqpStateThreshold εs mw Qs W N
    let εoBar := tqcqpOutputThreshold εo mwε Qo P C W Z M εbar N
    (∀ u ∈ 𝒰, Js₀ u ≤ εs ↔ Js u ≤ εsBar) ∧
    (∀ u ∈ 𝒰, Jo₀ u ≤ εo ↔ Jo u ≤ εoBar) ∧
    primalFeasible 𝒰 Js₀ Jo₀ εs εo = primalFeasible 𝒰 Js Jo εsBar εoBar ∧
    primalOptVal 𝒰 J₀ Js₀ Jo₀ εs εo = primalOptVal 𝒰 J₀ Js Jo εsBar εoBar ∧
    ∀ uStar,
      (uStar ∈ primalFeasible 𝒰 Js Jo εsBar εoBar ∧
        ∀ u ∈ primalFeasible 𝒰 Js Jo εsBar εoBar, J₀ uStar ≤ J₀ u) →
      (uStar ∈ primalFeasible 𝒰 Js₀ Jo₀ εs εo ∧
        ∀ u ∈ primalFeasible 𝒰 Js₀ Jo₀ εs εo, J₀ uStar ≤ J₀ u)) := by
  intro xFn yFn 𝒰 J₀ Js₀ Jo₀ Js Jo εsBar εoBar
  let cs : ℝ := (N : ℝ) * mw - 4 * (N : ℝ) * (Qs * W * Qs * W).trace
  let co : ℝ := (N : ℝ) * mwε + 4 * (N : ℝ) * (εbar ⬝ᵥ (Qo *ᵥ M)) -
    8 * (N : ℝ) * (Cᵀ * Qo * P * Qo * C * W).trace + 4 * (N : ℝ) * (Qo * P * Qo * Z).trace
  have hJs : ∀ u ∈ 𝒰, Js₀ u = Js u + cs := fun u hu ↦ by
    have hs := stateRiskCost_eq_tqcqp A B C hQs hx₀_meas hw_meas hε_meas hx₀_L2 hw_L4 hind hu
      W Mw mw hw_cov hw_third hw_fourth
    dsimp only [Js₀, Js, xFn, yFn, cs]; linarith
  have hJo : ∀ u ∈ 𝒰, Jo₀ u = Jo u + co := fun u hu ↦ by
    have ho := outputRiskCost_eq_tqcqp A B C hQo hx₀_meas hw_meas hε_meas hx₀_L2 hw_L4 hε_L4
      hind hu εbar W H E P M mwε Z hε_mean hw_cov hε_cov hwε_cross hP hp_third hp_fourth hZ
    dsimp only [Jo₀, Jo, xFn, yFn, co]; linarith
  have hεs : εsBar = εs - cs := by simp only [εsBar, tqcqpStateThreshold_def, cs]; ring
  have hεo : εoBar = εo - co := by simp only [εoBar, tqcqpOutputThreshold_def, co]; ring
  have hshift := primal_optimal_of_constraint_shift (J := J₀) hJs hJo hεs hεo
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, hshift.1, hshift.2.1, hshift.2.2⟩
  · have := hJs u hu; rw [hεs]; constructor <;> intro h <;> linarith
  · have := hJo u hu; rw [hεo]; constructor <;> intro h <;> linarith

/-- Dynamic programming terminal cost
`g_N(x_N; μ_{s,o}) = x_Nᵀ Q_{μ_{s,o}} x_N + x_Nᵀ M_{μ_{s,o}}`. -/
@[expose] def dpTerminalCost (Qμ : Matrix n n ℝ) (Mμ : n → ℝ) (x : n → ℝ) : ℝ :=
  quadForm Qμ x + x ⬝ᵥ Mμ

lemma dpTerminalCost_def (Qμ : Matrix n n ℝ) (Mμ : n → ℝ) (x : n → ℝ) :
    dpTerminalCost Qμ Mμ x = quadForm Qμ x + x ⬝ᵥ Mμ := rfl

/-- Dynamic programming stage cost
`g(x_t, u_t; μ_{s,o}) = x_tᵀ Q_{μ_{s,o}} x_t + x_tᵀ M_{μ_{s,o}} + u_tᵀ R u_t`. -/
@[expose] def dpStageCost (Qμ : Matrix n n ℝ) (Mμ : n → ℝ) (R : Matrix m m ℝ)
    (x : n → ℝ) (u : m → ℝ) : ℝ :=
  quadForm Qμ x + x ⬝ᵥ Mμ + quadForm R u

lemma dpStageCost_def (Qμ : Matrix n n ℝ) (Mμ : n → ℝ) (R : Matrix m m ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    dpStageCost Qμ Mμ R x u = quadForm Qμ x + x ⬝ᵥ Mμ + quadForm R u := rfl

/-- Initial state adjustment
`g_0(x_0; μ_{s,o}) = -x_0ᵀ (Q_{μ_{s,o}} - Q) x_0 - x_0ᵀ M_{μ_{s,o}}`. -/
@[expose] def dpInitialAdjust (Q Qμ : Matrix n n ℝ) (Mμ : n → ℝ) (x₀ : n → ℝ) : ℝ :=
  -quadForm (Qμ - Q) x₀ - x₀ ⬝ᵥ Mμ

lemma dpInitialAdjust_def (Q Qμ : Matrix n n ℝ) (Mμ : n → ℝ) (x₀ : n → ℝ) :
    dpInitialAdjust Q Qμ Mμ x₀ = -quadForm (Qμ - Q) x₀ - x₀ ⬝ᵥ Mμ := rfl

/-- Lemma 1 (Lagrangian Reformulation): the variational Lagrangian of the sequential TQCQP equals
the dynamic-programming expectation plus `-μ_s ε̄_s - μ_o ε̄_o` for every `N : ℕ`. -/
theorem variationalLagrangian_eq_dp_form {μ : Measure Ω} [IsFiniteMeasure μ]
    (Q Qs : Matrix n n ℝ) (Qo : Matrix q q ℝ) (C : Matrix q n ℝ) (R : Matrix m m ℝ)
    (W : Matrix n n ℝ) (P : Matrix q q ℝ) (Mw : n → ℝ) (M εbar : q → ℝ)
    (εsBar εoBar μs μo : ℝ) (xFn : (ℕ → Ω → m → ℝ) → ℕ → Ω → n → ℝ)
    (u : ℕ → Ω → m → ℝ) (N : ℕ)
    (hx : ∀ t ≤ N, MemLp (xFn u t) 2 μ) (hu : ∀ t < N, MemLp (u t) 2 μ) :
    (let Qμ := inflatedStateWeight Q Qs Qo C W P μs μo
    let Mμ := riskLinearWeight Qs Qo C P Mw M εbar μs μo
    variationalLagrangian
      (fun u' ↦ lqCost μ Q R (xFn u') u' N)
      (fun u' ↦ tqcqpStateConstraint μ Qs W Mw (xFn u') N)
      (fun u' ↦ tqcqpOutputConstraint μ Qo C P M εbar (xFn u') N)
      εsBar εoBar u μs μo =
      (∫ ω, (dpTerminalCost Qμ Mμ (xFn u N ω) +
        ∑ t ∈ Finset.range N, dpStageCost Qμ Mμ R (xFn u t ω) (u t ω) +
        dpInitialAdjust Q Qμ Mμ (xFn u 0 ω)) ∂μ) + (-μs * εsBar - μo * εoBar)) := by
  intro Qμ Mμ
  let riskTerm : (n → ℝ) → ℝ := fun v ↦
    μs * (4 * quadForm (Qs * W * Qs) v + 4 * (v ⬝ᵥ (Qs *ᵥ Mw))) +
      μo * (4 * quadForm (Cᵀ * Qo * P * Qo * C) v +
        4 * (v ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ (M + (2 : ℝ) • (P *ᵥ (Qo *ᵥ εbar)))))))
  have hrisk_add : ∀ v : n → ℝ, quadForm Q v + riskTerm v = dpTerminalCost Qμ Mμ v := fun v ↦ by
    simp only [riskTerm, dpTerminalCost_def, Qμ, Mμ, inflatedStateWeight_def, riskLinearWeight_def,
      quadForm_add_mat, quadForm_smul_mat, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hvec : Cᵀ *ᵥ (Qo *ᵥ (M + (2 : ℝ) • (P *ᵥ (Qo *ᵥ εbar)))) =
        Cᵀ *ᵥ (Qo *ᵥ M) + (2 : ℝ) • (Cᵀ *ᵥ (Qo *ᵥ (P *ᵥ (Qo *ᵥ εbar)))) := by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hvec, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  have hinit : ∀ v : n → ℝ, quadForm Q v = dpTerminalCost Qμ Mμ v + dpInitialAdjust Q Qμ Mμ v :=
    fun v ↦ by simp only [dpTerminalCost_def, dpInitialAdjust_def, quadForm_sub_mat]; ring
  have hpt : ∀ ω,
      (quadForm Q (xFn u N ω) +
        ∑ t ∈ Finset.range N, (quadForm Q (xFn u t ω) + quadForm R (u t ω))) +
      μs * (∑ t ∈ Finset.Icc 1 N, (4 * quadForm (Qs * W * Qs) (xFn u t ω) +
        4 * (xFn u t ω ⬝ᵥ (Qs *ᵥ Mw)))) +
      μo * (∑ t ∈ Finset.Icc 1 N, (4 * quadForm (Cᵀ * Qo * P * Qo * C) (xFn u t ω) +
        4 * (xFn u t ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ (M + (2 : ℝ) • (P *ᵥ (Qo *ᵥ εbar)))))))) =
      dpTerminalCost Qμ Mμ (xFn u N ω) +
        ∑ t ∈ Finset.range N, dpStageCost Qμ Mμ R (xFn u t ω) (u t ω) +
        dpInitialAdjust Q Qμ Mμ (xFn u 0 ω) := by
    intro ω
    have hcomb :
        μs * (∑ t ∈ Finset.Icc 1 N, (4 * quadForm (Qs * W * Qs) (xFn u t ω) +
          4 * (xFn u t ω ⬝ᵥ (Qs *ᵥ Mw)))) +
        μo * (∑ t ∈ Finset.Icc 1 N, (4 * quadForm (Cᵀ * Qo * P * Qo * C) (xFn u t ω) +
          4 * (xFn u t ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ (M + (2 : ℝ) • (P *ᵥ (Qo *ᵥ εbar)))))))) =
        ∑ t ∈ Finset.Icc 1 N, riskTerm (xFn u t ω) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, riskTerm]
    rw [add_assoc, hcomb]; clear hcomb
    have hsum_id : ∀ K : ℕ,
        quadForm Q (xFn u K ω) +
          ∑ t ∈ Finset.range K, (quadForm Q (xFn u t ω) + quadForm R (u t ω)) +
          ∑ t ∈ Finset.Icc 1 K, riskTerm (xFn u t ω) =
        dpTerminalCost Qμ Mμ (xFn u K ω) +
          ∑ t ∈ Finset.range K, dpStageCost Qμ Mμ R (xFn u t ω) (u t ω) +
          dpInitialAdjust Q Qμ Mμ (xFn u 0 ω) := by
      intro K
      induction K with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, add_zero, Finset.Icc_eq_empty_of_lt
          Nat.zero_lt_one, hinit (xFn u 0 ω)]
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.succ_pos k)]
        have hIcc1 : Finset.Icc (Nat.succ 0) k = Finset.Icc 1 k := rfl
        rw [hIcc1]
        have hterm := hrisk_add (xFn u (k + 1) ω)
        have hstage : dpTerminalCost Qμ Mμ (xFn u k ω) + quadForm R (u k ω) =
            dpStageCost Qμ Mμ R (xFn u k ω) (u k ω) := by
          simp [dpTerminalCost_def, dpStageCost_def]
        linarith
    exact hsum_id N
  have hi_lq : Integrable (fun ω ↦ quadForm Q (xFn u N ω) +
      ∑ t ∈ Finset.range N, (quadForm Q (xFn u t ω) + quadForm R (u t ω))) μ :=
    (integrable_quadForm_of_L2 Q (hx N le_rfl)).add <|
      integrable_finsetSum (Finset.range N) fun t ht ↦
        (integrable_quadForm_of_L2 Q (hx t (Finset.mem_range.mp ht).le)).add
          (integrable_quadForm_of_L2 R (hu t (Finset.mem_range.mp ht)))
  have hi_s : Integrable (fun ω ↦ μs * ∑ t ∈ Finset.Icc 1 N,
      (4 * quadForm (Qs * W * Qs) (xFn u t ω) + 4 * (xFn u t ω ⬝ᵥ (Qs *ᵥ Mw)))) μ :=
    (integrable_finsetSum (Finset.Icc 1 N) fun t ht ↦
      ((integrable_quadForm_of_L2 (Qs * W * Qs)
        (hx t (Finset.mem_Icc.mp ht).2)).const_mul 4).add
        ((integrable_dotProduct_const_of_L2 _
          (hx t (Finset.mem_Icc.mp ht).2)).const_mul 4)).const_mul μs
  have hi_o : Integrable (fun ω ↦ μo * ∑ t ∈ Finset.Icc 1 N,
      (4 * quadForm (Cᵀ * Qo * P * Qo * C) (xFn u t ω) +
        4 * (xFn u t ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ (M + (2 : ℝ) • (P *ᵥ (Qo *ᵥ εbar)))))))) μ :=
    (integrable_finsetSum (Finset.Icc 1 N) fun t ht ↦
      ((integrable_quadForm_of_L2 (Cᵀ * Qo * P * Qo * C)
        (hx t (Finset.mem_Icc.mp ht).2)).const_mul 4).add
        ((integrable_dotProduct_const_of_L2 _
          (hx t (Finset.mem_Icc.mp ht).2)).const_mul 4)).const_mul μo
  rw [variationalLagrangian_eq_expanded, lqCost_def, tqcqpStateConstraint_def,
    tqcqpOutputConstraint_def]
  have hint_lhs :
      (∫ ω, (quadForm Q (xFn u N ω) +
          ∑ t ∈ Finset.range N, (quadForm Q (xFn u t ω) + quadForm R (u t ω))) ∂μ) +
        μs * (∫ ω, ∑ t ∈ Finset.Icc 1 N,
          (4 * quadForm (Qs * W * Qs) (xFn u t ω) + 4 * (xFn u t ω ⬝ᵥ (Qs *ᵥ Mw))) ∂μ) +
        μo * (∫ ω, ∑ t ∈ Finset.Icc 1 N,
          (4 * quadForm (Cᵀ * Qo * P * Qo * C) (xFn u t ω) +
            4 * (xFn u t ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ (M + (2 : ℝ) • (P *ᵥ (Qo *ᵥ εbar))))))) ∂μ) =
      ∫ ω, (dpTerminalCost Qμ Mμ (xFn u N ω) +
        ∑ t ∈ Finset.range N, dpStageCost Qμ Mμ R (xFn u t ω) (u t ω) +
        dpInitialAdjust Q Qμ Mμ (xFn u 0 ω)) ∂μ := by
    have ha1 := integral_add
      (f := fun ω ↦ quadForm Q (xFn u N ω) +
        ∑ t ∈ Finset.range N, (quadForm Q (xFn u t ω) + quadForm R (u t ω)))
      (g := fun ω ↦ μs * ∑ t ∈ Finset.Icc 1 N,
        (4 * quadForm (Qs * W * Qs) (xFn u t ω) + 4 * (xFn u t ω ⬝ᵥ (Qs *ᵥ Mw))))
      hi_lq hi_s
    have ha2 := integral_add
      (f := fun ω ↦ quadForm Q (xFn u N ω) +
        ∑ t ∈ Finset.range N, (quadForm Q (xFn u t ω) + quadForm R (u t ω)) +
        μs * ∑ t ∈ Finset.Icc 1 N,
          (4 * quadForm (Qs * W * Qs) (xFn u t ω) + 4 * (xFn u t ω ⬝ᵥ (Qs *ᵥ Mw))))
      (g := fun ω ↦ μo * ∑ t ∈ Finset.Icc 1 N,
        (4 * quadForm (Cᵀ * Qo * P * Qo * C) (xFn u t ω) +
          4 * (xFn u t ω ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ (M + (2 : ℝ) • (P *ᵥ (Qo *ᵥ εbar))))))))
      (hi_lq.add hi_s) hi_o
    rw [← integral_const_mul μs, ← integral_const_mul μo, ← ha1, ← ha2]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  linarith

end Proposition1AndLemma1

end Papers.arxiv_2204_08548
