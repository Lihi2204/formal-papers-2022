module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Nieman, Michel Mandjes, Liron
   Ravner, "Input estimation from discrete workload observations in a L\'evy-driven storage
   system", arXiv:2205.09980, https://arxiv.org/abs/2205.09980, DOI:
   https://doi.org/10.1016/j.spl.2024.110250. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09980.ProbingIdentities
public import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Process.MarkovChain

/-!
# Martingale Difference Variance and Numerator Central Limit Theorem

Formalizes the martingale central limit argument of Section 5 (`\ref{sec:clt}`) in Nieman,
Mandjes, and Ravner:
- `condExp_martingaleDiff_history`: zero conditional mean `E[Z_{i+1} | ℱ_i] = 0` for the
  Poisson-probed increments `martingaleDiff v₀ J T Q ξ α (i + 1)` via `\eqref{e:lapVi}`.
- `integral_martingaleDiff_sq_stationary`: exact stationary second moment `\eqref{e:cltvar2}` and
  its identity with `asympVar Q ξ α * (α * (1 - ∫ x, x ∂Q) / φ(α))^2` (`\eqref{e:cltvar}` and
  `\eqref{e:avar}`), proved via martingale orthogonality and stationarity without singularities at
  `ξ = φ(α)` or `ξ = φ(2α)`.
- `condExp_martingaleDiff_sq_history` and `tendstoInDistribution_martingaleDiff_sum`
  (`\eqref{e:numclt}`): ergodicity of predictable quadratic variation via `StorageErgodic` and the
  unconditional Lindeberg martingale array CLT from `MartingaleLindeberg`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2205_09980

/-! ### History Measurability and Martingale Difference Conditional Mean -/

section MartingaleMean

private theorem measurable_poissonWorkload_history {Ω₀ Ω ΩT : Type*}
    (v₀ : Ω₀ → ℝ) (J : ℝ → Ω → ℝ) (T : ℕ → ΩT → ℝ) {k i : ℕ} (hki : k ≤ i) :
    @Measurable _ _ (poissonWorkloadHistory v₀ J T i) _ (poissonWorkload v₀ J T k) := by
  have heq : poissonWorkload v₀ J T k =
      (fun w : Fin (i + 1) → ℝ ↦ w ⟨k, Nat.lt_succ_of_le hki⟩) ∘
        (fun p (j : Fin (i + 1)) ↦ poissonWorkload v₀ J T j.1 p) := by
    ext p; rfl
  rw [heq, poissonWorkloadHistory_eq]
  exact (measurable_pi_apply _).comp (@Measurable.of_comap_le _ _ _ _ _ le_rfl)

private theorem integrable_exp_neg_poissonWorkload {Ω₀ Ω ΩT : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [MeasurableSpace ΩT] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P_T : Measure ΩT} [IsProbabilityMeasure P_T]
    {v₀ : Ω₀ → ℝ} (hv₀_m : Measurable v₀) {J : ℝ → Ω → ℝ} (hJ : ProbabilityTheory.IsLevyProcess P J)
    {T : ℕ → ΩT → ℝ} (hT_m : ∀ j, Measurable (T j)) {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    Integrable (fun p ↦ Real.exp (-α * poissonWorkload v₀ J T k p)) ((P₀.prod P).prod P_T) :=
  Integrable.of_bound (Real.continuous_exp.measurable.comp (measurable_const.mul
    (measurable_poissonWorkload hJ hv₀_m hT_m k))).aestronglyMeasurable 1
    (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα)
        (poissonWorkload_nonneg v₀ T k (hJ.isCadlag p.1.2)))

private theorem integrable_ind_zero_poissonWorkload {Ω₀ Ω ΩT : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [MeasurableSpace ΩT] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P_T : Measure ΩT} [IsProbabilityMeasure P_T]
    {v₀ : Ω₀ → ℝ} (hv₀_m : Measurable v₀) {J : ℝ → Ω → ℝ} (hJ : ProbabilityTheory.IsLevyProcess P J)
    {T : ℕ → ΩT → ℝ} (hT_m : ∀ j, Measurable (T j)) (k : ℕ) :
    Integrable (fun p ↦ if poissonWorkload v₀ J T k p = 0 then (1 : ℝ) else 0)
      ((P₀.prod P).prod P_T) :=
  Integrable.of_bound (Measurable.ite
    ((measurable_poissonWorkload hJ hv₀_m hT_m k) (measurableSet_singleton 0))
    measurable_const measurable_const).aestronglyMeasurable 1
    (ae_of_all _ fun p ↦ by split_ifs <;> simp)

private theorem integrable_martingaleDiff {Ω₀ Ω ΩT : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [MeasurableSpace ΩT] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P_T : Measure ΩT} [IsProbabilityMeasure P_T]
    {v₀ : Ω₀ → ℝ} (hv₀_m : Measurable v₀) {J : ℝ → Ω → ℝ} (hJ : ProbabilityTheory.IsLevyProcess P J)
    {T : ℕ → ΩT → ℝ} (hT_m : ∀ j, Measurable (T j)) (Q : Measure ℝ) (ξ : ℝ) {α : ℝ}
    (hα : 0 ≤ α) (k : ℕ) :
    Integrable (martingaleDiff v₀ J T Q ξ α k) ((P₀.prod P).prod P_T) :=
  Integrable.of_bound
    (measurable_martingaleDiff hJ hv₀_m hT_m Q ξ α k).aestronglyMeasurable
    (|ξ - levyExponent Q α| + |ξ| + α)
    (ae_of_all _ fun p ↦ by
      simpa [Real.norm_eq_abs] using abs_martingaleDiff_le v₀ T Q ξ hα k (hJ.isCadlag p.1.2))

/-- **Martingale difference property** (`Input_estimation_arxiv.tex:270–277`):
for any initial law `v₀ ≥ 0` a.s., `ξ > 0`, `α ≥ 0`, and `i : ℕ`,
`E[Z_{i+1} | V_0, …, V_i] = 0` almost surely. -/
theorem condExp_martingaleDiff_history {Ω₀ Ω ΩT : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [MeasurableSpace ΩT] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P_T : Measure ΩT} [IsProbabilityMeasure P_T]
    {v₀ : Ω₀ → ℝ} (hv₀_m : Measurable v₀) (hv₀_nn : ∀ᵐ ω₀ ∂P₀, 0 ≤ v₀ ω₀)
    {J : ℝ → Ω → ℝ} {Q : Measure ℝ} (h : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q)
    {T : ℕ → ΩT → ℝ} (hind : ProbabilityTheory.iIndepFun T P_T) (hT_m : ∀ j, Measurable (T j))
    {ξ α : ℝ} (hT : ∀ j, ProbabilityTheory.HasLaw (T j) (ProbabilityTheory.expMeasure ξ) P_T)
    (hξ : 0 < ξ) (hα : 0 ≤ α) (i : ℕ) :
    ((P₀.prod P).prod P_T)[martingaleDiff v₀ J T Q ξ α (i + 1) |
        poissonWorkloadHistory v₀ J T i] =ᵐ[(P₀.prod P).prod P_T] 0 := by
  let ρ := (P₀.prod P).prod P_T
  let m_i := poissonWorkloadHistory v₀ J T i
  have hm_le := poissonWorkloadHistory_le h.isLevyProcess hv₀_m hT_m i
  let f1 : ((Ω₀ × Ω) × ΩT) → ℝ :=
    fun p ↦ (ξ - levyExponent Q α) * Real.exp (-α * poissonWorkload v₀ J T (i + 1) p)
  let f2 : ((Ω₀ × Ω) × ΩT) → ℝ :=
    fun p ↦ ξ * Real.exp (-α * poissonWorkload v₀ J T i p)
  let f3 : ((Ω₀ × Ω) × ΩT) → ℝ :=
    fun p ↦ α * (if poissonWorkload v₀ J T (i + 1) p = 0 then (1 : ℝ) else 0)
  have he1 := integrable_exp_neg_poissonWorkload (P₀ := P₀) (P_T := P_T)
    hv₀_m h.isLevyProcess hT_m hα (i + 1)
  have he0 := integrable_exp_neg_poissonWorkload (P₀ := P₀) (P_T := P_T)
    hv₀_m h.isLevyProcess hT_m hα i
  have hi1 := integrable_ind_zero_poissonWorkload (P₀ := P₀) (P_T := P_T)
    hv₀_m h.isLevyProcess hT_m (i + 1)
  have hf1_int : Integrable f1 ρ := he1.const_mul _
  have hf2_int : Integrable f2 ρ := he0.const_mul _
  have hf3_int : Integrable f3 ρ := hi1.const_mul _
  have heq_fun : martingaleDiff v₀ J T Q ξ α (i + 1) = (f1 - f2) + f3 := by
    ext p; simp [martingaleDiff_apply, f1, f2, f3]
  have hf2_sm : StronglyMeasurable[m_i] f2 :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_poissonWorkload_history v₀ J T le_rfl))).const_mul ξ
      |>.stronglyMeasurable
  have hf2_ce : ρ[f2 | m_i] = f2 := condExp_of_stronglyMeasurable hm_le hf2_sm hf2_int
  have hsm1 := condExp_smul (μ := ρ) (ξ - levyExponent Q α)
    (fun p ↦ Real.exp (-α * poissonWorkload v₀ J T (i + 1) p)) m_i
  have hsm3 := condExp_smul (μ := ρ) α
    (fun p ↦ if poissonWorkload v₀ J T (i + 1) p = 0 then (1 : ℝ) else 0) m_i
  have hlap := condExp_exp_neg_poissonWorkload_mul_sub_history
    hv₀_m hv₀_nn h hind hT_m hξ hα hT i
  have hp0 := condExp_ind_zero_poissonWorkload_history
    hv₀_m hv₀_nn h hind hT_m hT hξ i
  rw [heq_fun]
  filter_upwards [condExp_add (hf1_int.sub hf2_int) hf3_int m_i,
    condExp_sub hf1_int hf2_int m_i, hsm1, hsm3, hlap, hp0] with p ha hs h1 h3 hl hpz
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at *
  change ρ[f1 - f2 + f3 | m_i] p = 0
  rw [ha, hs]
  have h1' : ρ[f1 | m_i] p = (ξ - levyExponent Q α) *
      ρ[fun q ↦ Real.exp (-α * poissonWorkload v₀ J T (i + 1) q) | m_i] p := h1
  have h3' : ρ[f3 | m_i] p = α *
      ρ[fun q ↦ if poissonWorkload v₀ J T (i + 1) q = 0 then (1 : ℝ) else 0 | m_i] p := h3
  have hf2p : ρ[f2 | m_i] p = f2 p := congrFun hf2_ce p
  rw [h1', h3', hf2p, hl, hpz]
  dsimp only [f2]
  ring

end MartingaleMean

/-! ### Stationary Second Moment (`\eqref{e:cltvar}`, `\eqref{e:cltvar2}`, `\eqref{e:avar}`) -/

section StationarySecondMoment

/-- Closed-form stationary second moment `\eqref{e:cltvar2}` of the Poisson-probed martingale
difference `Z_1` and its equivalence with `asympVar Q ξ α * (α * (1 - ∫ x, x ∂Q) / φ(α)) ^ 2`.
-/
theorem integral_martingaleDiff_sq_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1)
    {ΩT : Type*} [MeasurableSpace ΩT] {P_T : Measure ΩT} [IsProbabilityMeasure P_T]
    {T : ℕ → ΩT → ℝ} (hind : ProbabilityTheory.iIndepFun T P_T) (hT_m : ∀ j, Measurable (T j))
    {ξ α : ℝ} (hT : ∀ j, ProbabilityTheory.HasLaw (T j) (ProbabilityTheory.expMeasure ξ) P_T)
    (hξ : 0 < ξ) (hα : 0 < α) :
    let stat := ProbabilityTheory.stationaryStorageLaw P J
    let φ₁ := levyExponent Q α
    let φ₂ := levyExponent Q (2 * α)
    (∫ p, (martingaleDiff id J T Q ξ α 1 p) ^ 2 ∂((stat.prod P).prod P_T) =
      ((φ₁ ^ 2 - 2 * ξ * φ₁) * (2 / φ₂) + α + 2 * (ξ - φ₁)) *
        (α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q))) ∧
    (∫ p, (martingaleDiff id J T Q ξ α 1 p) ^ 2 ∂((stat.prod P).prod P_T) =
      asympVar Q ξ α * (α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q) / φ₁) ^ 2) := by
  intro stat φ₁ φ₂
  have := h.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
  have := ProbabilityTheory.isMarkovKernel_storageExpKernel P J h.isLevyProcess hξ
  let ρ := (stat.prod P).prod P_T
  let κ := ProbabilityTheory.storageExpKernel P J h.isLevyProcess ξ
  have hstat_nn : ∀ᵐ v ∂stat, 0 ≤ v := by
    rw [ae_iff]
    exact measure_mono_null (fun _ hv ↦ not_le.mp hv)
      (ProbabilityTheory.stationaryStorageLaw_Iio_zero_eq_zero h.isLevyProcess)
  have hm_stat : Measurable (id : ℝ → ℝ) := measurable_id
  have hmc := hasLaw_poissonWorkload_markovChainLaw hm_stat hstat_nn h.isLevyProcess hind hT hξ
  have hmap_id : stat.map id = stat := Measure.map_id
  rw [hmap_id] at hmc
  have hV0_law : ProbabilityTheory.HasLaw (poissonWorkload id J T 0) stat ρ := by
    have hcomp : ProbabilityTheory.HasLaw
        ((fun w : ℕ → ℝ ↦ w 0) ∘ (fun p n ↦ poissonWorkload id J T n p))
        ((markovChainLaw stat κ).map (fun w : ℕ → ℝ ↦ w 0)) ρ :=
      ⟨hmc.aemeasurable.eval 0, by
        rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable
          hmc.aemeasurable, hmc.map_eq]⟩
    simpa [Function.comp_def, markovChainLaw_map_eval_zero] using hcomp
  have hV1_law : ProbabilityTheory.HasLaw (poissonWorkload id J T 1) stat ρ := by
    have hcomp : ProbabilityTheory.HasLaw
        ((fun w : ℕ → ℝ ↦ w 1) ∘ (fun p n ↦ poissonWorkload id J T n p))
        ((markovChainLaw stat κ).map (fun w : ℕ → ℝ ↦ w 1)) ρ :=
      ⟨hmc.aemeasurable.eval 1, by
        rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 1).aemeasurable
          hmc.aemeasurable, hmc.map_eq]⟩
    have hinv : κ ∘ₘ stat = stat :=
      ProbabilityTheory.storageExpKernel_invariant_stationaryStorageLaw h hmean hlt hξ
    have hmap1 : (markovChainLaw stat κ).map (fun w : ℕ → ℝ ↦ w 1) = stat := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, markovChainLaw_map_eval_succ stat κ 0,
        markovChainLaw_map_eval_zero, hinv]
    simpa [Function.comp_def, hmap1] using hcomp
  let A : ((ℝ × Ω) × ΩT) → ℝ := fun p ↦
    (ξ - φ₁) * Real.exp (-α * poissonWorkload id J T 1 p) +
      α * (if poissonWorkload id J T 1 p = 0 then (1 : ℝ) else 0)
  let B : ((ℝ × Ω) × ΩT) → ℝ := fun p ↦ ξ * Real.exp (-α * poissonWorkload id J T 0 p)
  have hZ1_eq (p : (ℝ × Ω) × ΩT) : martingaleDiff id J T Q ξ α 1 p = A p - B p := by
    simp [martingaleDiff_apply, A, B, φ₁]; ring
  have hZ1_int : Integrable (martingaleDiff id J T Q ξ α 1) ρ :=
    integrable_martingaleDiff hm_stat h.isLevyProcess hT_m Q ξ hα.le 1
  have hB_sm : StronglyMeasurable[poissonWorkloadHistory id J T 0] B :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_poissonWorkload_history id J T le_rfl))).const_mul ξ |>.stronglyMeasurable
  have hB_bd (p : (ℝ × Ω) × ΩT) : |B p| ≤ ξ := by
    have he : Real.exp (-α * poissonWorkload id J T 0 p) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le)
        (poissonWorkload_nonneg id T 0 (h.isLevyProcess.isCadlag p.1.2))
    rw [abs_of_nonneg (mul_nonneg hξ.le (Real.exp_nonneg _))]
    exact mul_le_of_le_one_right hξ.le he
  have hBZ_int : Integrable (fun p ↦ B p * martingaleDiff id J T Q ξ α 1 p) ρ :=
    hZ1_int.bdd_mul
      (hB_sm.mono (poissonWorkloadHistory_le h.isLevyProcess hm_stat hT_m 0)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hB_bd p)
  have hBZ_zero : ∫ p, B p * martingaleDiff id J T Q ξ α 1 p ∂ρ = 0 := by
    have hm_le := poissonWorkloadHistory_le h.isLevyProcess hm_stat hT_m 0
    have hpull := condExp_mul_of_stronglyMeasurable_left hB_sm hBZ_int hZ1_int
    have hcm := condExp_martingaleDiff_history hm_stat hstat_nn h hind hT_m hT hξ hα.le 0
    have hmul : (fun p ↦ B p * martingaleDiff id J T Q ξ α 1 p) =
        B * martingaleDiff id J T Q ξ α 1 := rfl
    rw [hmul, ← integral_condExp hm_le]
    calc ∫ x, ρ[B * martingaleDiff id J T Q ξ α 1 | poissonWorkloadHistory id J T 0] x ∂ρ
        = ∫ _x, (0 : ℝ) ∂ρ := integral_congr_ae (by
            filter_upwards [hpull, hcm] with p hp1 hp2
            simp only [Pi.mul_apply, Pi.zero_apply] at hp1 hp2
            rw [hp1, show (1 : ℕ) = 0 + 1 from rfl, hp2, mul_zero])
      _ = 0 := integral_zero _ _
  have hA2_pt (p : (ℝ × Ω) × ΩT) : A p ^ 2 =
      (ξ - φ₁) ^ 2 * Real.exp (-(2 * α) * poissonWorkload id J T 1 p) +
        (2 * (ξ - φ₁) * α + α ^ 2) *
          (if poissonWorkload id J T 1 p = 0 then (1 : ℝ) else 0) := by
    dsimp only [A]
    have h2 : Real.exp (-α * poissonWorkload id J T 1 p) ^ 2 =
        Real.exp (-(2 * α) * poissonWorkload id J T 1 p) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    by_cases h0 : poissonWorkload id J T 1 p = 0
    · simp only [h0, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]; ring
    · simp only [h0, ↓reduceIte, mul_zero, add_zero]; rw [← h2]; ring
  have hB2_pt (p : (ℝ × Ω) × ΩT) :
      B p ^ 2 = ξ ^ 2 * Real.exp (-(2 * α) * poissonWorkload id J T 0 p) := by
    dsimp only [B]
    have h2 : Real.exp (-α * poissonWorkload id J T 0 p) ^ 2 =
        Real.exp (-(2 * α) * poissonWorkload id J T 0 p) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow, h2]
  have hZ1_sq_pt (p : (ℝ × Ω) × ΩT) :
      (martingaleDiff id J T Q ξ α 1 p) ^ 2 = A p ^ 2 - B p ^ 2 -
        2 * (B p * martingaleDiff id J T Q ξ α 1 p) := by
    rw [hZ1_eq]; ring
  have he2_1 := integrable_exp_neg_poissonWorkload (P₀ := stat) (P_T := P_T)
    hm_stat h.isLevyProcess hT_m (by linarith : 0 ≤ 2 * α) 1
  have he2_0 := integrable_exp_neg_poissonWorkload (P₀ := stat) (P_T := P_T)
    hm_stat h.isLevyProcess hT_m (by linarith : 0 ≤ 2 * α) 0
  have hi_1 := integrable_ind_zero_poissonWorkload (P₀ := stat) (P_T := P_T)
    hm_stat h.isLevyProcess hT_m 1
  have hA2_int : Integrable (fun p ↦ A p ^ 2) ρ := by
    simp_rw [hA2_pt]
    exact (he2_1.const_mul _).add (hi_1.const_mul _)
  have hB2_int : Integrable (fun p ↦ B p ^ 2) ρ := by
    simp_rw [hB2_pt]; exact he2_0.const_mul _
  have hE2_1 : ∫ p, Real.exp (-(2 * α) * poissonWorkload id J T 1 p) ∂ρ =
      (2 * α) * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q) / φ₂ := by
    have hm : AEStronglyMeasurable (fun v : ℝ ↦ Real.exp (-(2 * α) * v))
        (ρ.map (poissonWorkload id J T 1)) := by
      rw [hV1_law.map_eq]
      exact (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable
    have hmap : ∫ p, Real.exp (-(2 * α) * poissonWorkload id J T 1 p) ∂ρ =
        ∫ v, Real.exp (-(2 * α) * v) ∂stat := by
      simpa [hV1_law.map_eq] using (integral_map hV1_law.aemeasurable hm).symm
    rw [hmap]
    simpa [φ₂, levyExponent_apply] using
      h.integral_exp_neg_stationaryStorageLaw_of_pos hmean hlt (by linarith : 0 < 2 * α)
  have hE2_0 : ∫ p, Real.exp (-(2 * α) * poissonWorkload id J T 0 p) ∂ρ =
      (2 * α) * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q) / φ₂ := by
    have hm : AEStronglyMeasurable (fun v : ℝ ↦ Real.exp (-(2 * α) * v))
        (ρ.map (poissonWorkload id J T 0)) := by
      rw [hV0_law.map_eq]
      exact (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable
    have hmap : ∫ p, Real.exp (-(2 * α) * poissonWorkload id J T 0 p) ∂ρ =
        ∫ v, Real.exp (-(2 * α) * v) ∂stat := by
      simpa [hV0_law.map_eq] using (integral_map hV0_law.aemeasurable hm).symm
    rw [hmap]
    simpa [φ₂, levyExponent_apply] using
      h.integral_exp_neg_stationaryStorageLaw_of_pos hmean hlt (by linarith : 0 < 2 * α)
  have hI0_1 : ∫ p, (if poissonWorkload id J T 1 p = 0 then (1 : ℝ) else 0) ∂ρ =
      1 - ∫ x in Ioi (0 : ℝ), x ∂Q := by
    have hm : AEStronglyMeasurable (fun v : ℝ ↦ if v = 0 then (1 : ℝ) else 0)
        (ρ.map (poissonWorkload id J T 1)) := by
      rw [hV1_law.map_eq]
      exact (Measurable.ite (measurableSet_singleton 0) measurable_const
        measurable_const).aestronglyMeasurable
    have hmap : ∫ p, (if poissonWorkload id J T 1 p = 0 then (1 : ℝ) else 0) ∂ρ =
        ∫ v, (if v = 0 then (1 : ℝ) else 0) ∂stat := by
      simpa [hV1_law.map_eq] using (integral_map hV1_law.aemeasurable hm).symm
    have hstat0 : ∫ v, (if v = 0 then (1 : ℝ) else 0) ∂stat = stat.real {0} := by
      rw [← mul_one (stat.real {0}), ← smul_eq_mul, ← setIntegral_const,
        ← integral_indicator (measurableSet_singleton 0)]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      simp [Set.indicator_apply]
    rw [hmap, hstat0]
    exact h.measureReal_stationaryStorageLaw_singleton_zero hmean hlt
  have hmain : ∫ p, (martingaleDiff id J T Q ξ α 1 p) ^ 2 ∂ρ =
      ((φ₁ ^ 2 - 2 * ξ * φ₁) * (2 / φ₂) + α + 2 * (ξ - φ₁)) *
        (α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q)) := by
    have hAB_int : Integrable (fun p ↦ A p ^ 2 - B p ^ 2) ρ := hA2_int.sub hB2_int
    have h2BZ_int : Integrable (fun p ↦ 2 * (B p * martingaleDiff id J T Q ξ α 1 p)) ρ :=
      hBZ_int.const_mul 2
    rw [integral_congr_ae (ae_of_all _ hZ1_sq_pt), integral_sub hAB_int h2BZ_int,
      integral_sub hA2_int hB2_int, integral_const_mul, hBZ_zero, mul_zero, sub_zero]
    simp_rw [hA2_pt, hB2_pt]
    rw [integral_add (he2_1.const_mul _) (hi_1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hE2_1, hE2_0, hI0_1]
    ring
  refine ⟨hmain, hmain.trans ?_⟩
  rw [asympVar_of_pos Q ξ hα]
  have hφ1_pos : 0 < φ₁ := by
    dsimp only [φ₁]; rw [levyExponent_apply]
    exact ProbabilityTheory.subordinatorStorageExponent_pos_of_mean_lt_one h.2.1 hmean hlt hα
  have hφ2_pos : 0 < φ₂ := by
    dsimp only [φ₂]; rw [levyExponent_apply]
    exact ProbabilityTheory.subordinatorStorageExponent_pos_of_mean_lt_one h.2.1 hmean hlt
      (by linarith)
  have h1m_pos : 0 < 1 - ∫ x in Ioi (0 : ℝ), x ∂Q := sub_pos.mpr hlt
  change ((φ₁ ^ 2 - 2 * ξ * φ₁) * (2 / φ₂) + α + 2 * (ξ - φ₁)) *
      (α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q)) =
    (φ₁ ^ 2 / (α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q))) *
      (α + 2 * ξ * (1 - 2 * φ₁ / φ₂) + (2 * φ₁ / φ₂) * (φ₁ - φ₂)) *
      (α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q) / φ₁) ^ 2
  field_simp [hα.ne', hφ1_pos.ne', hφ2_pos.ne', h1m_pos.ne']
  ring

end StationarySecondMoment

/-! ### Conditional Second Moment Kernel and Martingale Numerator CLT (`\eqref{e:numclt}`) -/

section NumeratorCLT

private theorem condExp_comp_markovChain_pref {α : Type*} [mα : MeasurableSpace α] {ρ : Measure α}
    [IsProbabilityMeasure ρ] {X : ℕ → α → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {κ : ProbabilityTheory.Kernel ℝ ℝ} [ProbabilityTheory.IsMarkovKernel κ]
    (hX_m : ∀ n, Measurable (X n))
    (hX_law : ProbabilityTheory.HasLaw (fun a n ↦ X n a) (markovChainLaw ν κ) ρ)
    {f : ℝ → ℝ} (hf_m : Measurable f) {C : ℝ} (hf_bd : ∀ y, |f y| ≤ C) (i : ℕ) :
    ρ[fun a ↦ f (X (i + 1) a) |
        MeasurableSpace.comap (fun a (k : Fin (i + 1)) ↦ X k.1 a) inferInstance] =ᵐ[ρ]
      fun a ↦ ∫ y, f y ∂(κ (X i a)) := by
  let pref : α → Fin (i + 1) → ℝ := fun a k ↦ X k.1 a
  have hpref_m : Measurable pref := measurable_pi_iff.mpr fun k : Fin (i + 1) ↦ hX_m k.1
  have hm_le : MeasurableSpace.comap pref inferInstance ≤ mα := hpref_m.comap_le
  have : SigmaFinite (ρ.trim hm_le) := inferInstance
  let g : ℝ → ℝ := fun x ↦ ∫ y, f y ∂(κ x)
  have hg_sm : StronglyMeasurable g := hf_m.stronglyMeasurable.integral_kernel
  have hXi_m_pref : @Measurable α ℝ (MeasurableSpace.comap pref inferInstance) _ (X i) := by
    have heq : X i = (fun w : Fin (i + 1) → ℝ ↦ w (Fin.last i)) ∘ pref := by ext a; simp [pref]
    rw [heq]
    exact (measurable_pi_apply (Fin.last i)).comp
      (@Measurable.of_comap_le _ _ (MeasurableSpace.comap pref inferInstance) _ pref le_rfl)
  have hgX_sm : StronglyMeasurable[MeasurableSpace.comap pref inferInstance]
      (fun a ↦ g (X i a)) := hg_sm.comp_measurable hXi_m_pref
  have hf_int : Integrable (fun a ↦ f (X (i + 1) a)) ρ :=
    Integrable.of_bound (hf_m.comp (hX_m (i + 1))).aestronglyMeasurable C
      (ae_of_all _ fun a ↦ by simpa [Real.norm_eq_abs] using hf_bd (X (i + 1) a))
  have hg_bd (x : ℝ) : |g x| ≤ C := by
    calc |∫ y, f y ∂(κ x)| ≤ ∫ y, |f y| ∂(κ x) := abs_integral_le_integral_abs
      _ ≤ ∫ _y, C ∂(κ x) := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (integrable_const C) (ae_of_all _ fun y ↦ hf_bd y)
      _ = C := by simp
  have hgX_int : Integrable (fun a ↦ g (X i a)) ρ :=
    Integrable.of_bound (hg_sm.measurable.comp (hX_m i)).aestronglyMeasurable C
      (ae_of_all _ fun a ↦ by simpa [Real.norm_eq_abs] using hg_bd (X i a))
  have hstep := ((hasLaw_markovChainLaw_iff (ν := ν) (κ := κ) (X := X)
    (fun n ↦ (hX_m n).aemeasurable)).mp hX_law).2 i
  rw [prefixLaw_def, blockLaw_def] at hstep
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le hf_int
    (fun _ _ _ ↦ hgX_int.integrableOn) (fun S hS _ ↦ ?_) hgX_sm.aestronglyMeasurable).symm
  rcases hS with ⟨A, hA, rfl⟩
  have hL : ρ.map (fun a ↦ (pref a, X (i + 1) a)) =
      (ρ.map pref) ⊗ₘ κ.comap (fun w : Fin (i + 1) → ℝ ↦ w (Fin.last i))
        (measurable_pi_apply (Fin.last i)) := hstep
  have hf_pair_int : IntegrableOn (fun q : (Fin (i + 1) → ℝ) × ℝ ↦ f q.2) (A ×ˢ univ)
      (ρ.map (fun a ↦ (pref a, X (i + 1) a))) :=
    (Integrable.of_bound (hf_m.comp measurable_snd).aestronglyMeasurable C
      (ae_of_all _ fun q ↦ by simpa [Real.norm_eq_abs] using hf_bd q.2)).integrableOn
  have hpre : (fun a ↦ (pref a, X (i + 1) a)) ⁻¹' (A ×ˢ univ) = pref ⁻¹' A := by ext a; simp
  calc ∫ a in pref ⁻¹' A, g (X i a) ∂ρ
      = ∫ a in pref ⁻¹' A, (fun w : Fin (i + 1) → ℝ ↦ g (w (Fin.last i))) (pref a) ∂ρ := by
        refine setIntegral_congr_fun (hpref_m hA) fun a _ ↦ ?_; simp [pref]
    _ = ∫ w in A, g (w (Fin.last i)) ∂(ρ.map pref) :=
        (setIntegral_map hA
          (hg_sm.measurable.comp (measurable_pi_apply (Fin.last i))).aestronglyMeasurable
          hpref_m.aemeasurable).symm
    _ = ∫ w in A, ∫ y in (univ : Set ℝ), f y ∂((κ.comap
          (fun w : Fin (i + 1) → ℝ ↦ w (Fin.last i)) (measurable_pi_apply (Fin.last i))) w)
          ∂(ρ.map pref) := by
        refine setIntegral_congr_fun hA fun w _ ↦ ?_
        simp [g, ProbabilityTheory.Kernel.comap_apply, Measure.restrict_univ]
    _ = ∫ q in A ×ˢ (univ : Set ℝ), f q.2 ∂((ρ.map pref) ⊗ₘ
          κ.comap (fun w : Fin (i + 1) → ℝ ↦ w (Fin.last i)) (measurable_pi_apply (Fin.last i))) :=
        (Measure.setIntegral_compProd hA MeasurableSet.univ (hL ▸ hf_pair_int)).symm
    _ = ∫ q in A ×ˢ (univ : Set ℝ), f q.2 ∂(ρ.map (fun a ↦ (pref a, X (i + 1) a))) := by rw [hL]
    _ = ∫ a in pref ⁻¹' A, f (X (i + 1) a) ∂ρ := by
        have hsm := setIntegral_map (μ := ρ) (hA.prod MeasurableSet.univ)
          (hf_m.comp measurable_snd).aestronglyMeasurable
          (hpref_m.prodMk (hX_m (i + 1))).aemeasurable
        rw [hpre] at hsm
        exact hsm

private noncomputable def condSqExpFn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (J : ℝ → Ω → ℝ) (hJ : ProbabilityTheory.IsLevyProcess P J)
    (Q : Measure ℝ) (ξ α x : ℝ) : ℝ :=
  let κ := ProbabilityTheory.storageExpKernel P J hJ ξ
  let φ := levyExponent Q α
  (ξ - φ) ^ 2 * (∫ y, Real.exp (-(2 * α) * max y 0) ∂(κ x)) -
    2 * ξ * (ξ - φ) * Real.exp (-α * max x 0) *
      (∫ y, Real.exp (-α * max y 0) ∂(κ x)) +
    (2 * (ξ - φ) * α + α ^ 2 - 2 * ξ * α * Real.exp (-α * max x 0)) *
      (∫ y, (if y = 0 then (1 : ℝ) else 0) ∂(κ x)) +
    ξ ^ 2 * Real.exp (-(2 * α) * max x 0)

private theorem measurable_condSqExpFn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (J : ℝ → Ω → ℝ) (hJ : ProbabilityTheory.IsLevyProcess P J)
    (Q : Measure ℝ) (ξ α : ℝ) : Measurable (condSqExpFn J hJ Q ξ α) := by
  let f2 : ℝ → ℝ := fun y ↦ Real.exp (-(2 * α) * max y 0)
  let f1 : ℝ → ℝ := fun y ↦ Real.exp (-α * max y 0)
  let f0 : ℝ → ℝ := fun y ↦ if y = 0 then (1 : ℝ) else 0
  have hf2 : StronglyMeasurable fun x ↦
      ∫ y, f2 y ∂(ProbabilityTheory.storageExpKernel P J hJ ξ x) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_id.max measurable_const))).stronglyMeasurable.integral_kernel
  have hf1 : StronglyMeasurable fun x ↦
      ∫ y, f1 y ∂(ProbabilityTheory.storageExpKernel P J hJ ξ x) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_id.max measurable_const))).stronglyMeasurable.integral_kernel
  have hf0 : StronglyMeasurable fun x ↦
      ∫ y, f0 y ∂(ProbabilityTheory.storageExpKernel P J hJ ξ x) :=
    (Measurable.ite (measurableSet_singleton 0) measurable_const
      measurable_const).stronglyMeasurable.integral_kernel
  have hex1 : Measurable fun x : ℝ ↦ Real.exp (-α * max x 0) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.max measurable_const))
  have hex2 : Measurable fun x : ℝ ↦ Real.exp (-(2 * α) * max x 0) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.max measurable_const))
  unfold condSqExpFn
  exact (((measurable_const.mul hf2.measurable).sub
    ((measurable_const.mul hex1).mul hf1.measurable)).add
    (((measurable_const.sub (measurable_const.mul hex1))).mul hf0.measurable)).add
    (measurable_const.mul hex2)

private theorem abs_condSqExpFn_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (J : ℝ → Ω → ℝ) (hJ : ProbabilityTheory.IsLevyProcess P J)
    (Q : Measure ℝ) {ξ α : ℝ} (hξ : 0 < ξ) (hα : 0 ≤ α) (x : ℝ) :
    |condSqExpFn J hJ Q ξ α x| ≤ (ξ - levyExponent Q α) ^ 2 +
      2 * |ξ| * |ξ - levyExponent Q α| +
      (|2 * (ξ - levyExponent Q α) * α + α ^ 2| + 2 * |ξ| * α) + ξ ^ 2 := by
  have := ProbabilityTheory.isMarkovKernel_storageExpKernel P J hJ hξ
  let κ := ProbabilityTheory.storageExpKernel P J hJ ξ
  let φ := levyExponent Q α
  have he1 (y : ℝ) : |Real.exp (-α * max y 0)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (le_max_right y 0)
  have he2 (y : ℝ) : |Real.exp (-(2 * α) * max y 0)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by linarith)) (le_max_right y 0)
  have hi0 (y : ℝ) : |(if y = 0 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  have hint_bd (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1) : |∫ y, f y ∂(κ x)| ≤ 1 := by
    calc |∫ y, f y ∂(κ x)| ≤ ∫ y, |f y| ∂(κ x) := abs_integral_le_integral_abs
      _ ≤ ∫ _y, (1 : ℝ) ∂(κ x) := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (integrable_const 1) (ae_of_all _ hf)
      _ = 1 := by simp
  have hm2 : |∫ y, Real.exp (-(2 * α) * max y 0) ∂(κ x)| ≤ 1 := hint_bd _ he2
  have hm1 : |∫ y, Real.exp (-α * max y 0) ∂(κ x)| ≤ 1 := hint_bd _ he1
  have hm0 : |∫ y, (if y = 0 then (1 : ℝ) else 0) ∂(κ x)| ≤ 1 := hint_bd _ hi0
  dsimp only [condSqExpFn]
  have t1 : |(ξ - φ) ^ 2 * ∫ y, Real.exp (-(2 * α) * max y 0) ∂(κ x)| ≤ (ξ - φ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) hm2
  have t2 : |2 * ξ * (ξ - φ) * Real.exp (-α * max x 0) * ∫ y, Real.exp (-α * max y 0) ∂(κ x)| ≤
      2 * |ξ| * |ξ - φ| := by
    have ha : |2 * ξ * (ξ - φ) * Real.exp (-α * max x 0)| ≤ 2 * |ξ| * |ξ - φ| := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      exact mul_le_of_le_one_right (by positivity) (he1 x)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hm1 |>.trans ha
  have t3 : |(2 * (ξ - φ) * α + α ^ 2 - 2 * ξ * α * Real.exp (-α * max x 0)) *
      ∫ y, (if y = 0 then (1 : ℝ) else 0) ∂(κ x)| ≤
      |2 * (ξ - φ) * α + α ^ 2| + 2 * |ξ| * α := by
    have ha : |2 * (ξ - φ) * α + α ^ 2 - 2 * ξ * α * Real.exp (-α * max x 0)| ≤
        |2 * (ξ - φ) * α + α ^ 2| + 2 * |ξ| * α := by
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hα]
      exact mul_le_of_le_one_right (by positivity) (he1 x)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hm0).trans ha
  have t4 : |ξ ^ 2 * Real.exp (-(2 * α) * max x 0)| ≤ ξ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (he2 x)
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add t1 t2)) t3)) t4)

/-- Conditional second moment of `Z_{i+1}` given `(V_0, …, V_i)` equals `condSqExpFn ... (V_i)`.
-/
private theorem condExp_martingaleDiff_sq_history {Ω₀ Ω ΩT : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [MeasurableSpace ΩT] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P_T : Measure ΩT} [IsProbabilityMeasure P_T]
    {v₀ : Ω₀ → ℝ} (hv₀_m : Measurable v₀) (hv₀_nn : ∀ᵐ ω₀ ∂P₀, 0 ≤ v₀ ω₀)
    {J : ℝ → Ω → ℝ} (hJ : ProbabilityTheory.IsLevyProcess P J) {Q : Measure ℝ}
    {T : ℕ → ΩT → ℝ} (hind : ProbabilityTheory.iIndepFun T P_T) (hT_m : ∀ j, Measurable (T j))
    {ξ α : ℝ} (hT : ∀ j, ProbabilityTheory.HasLaw (T j) (ProbabilityTheory.expMeasure ξ) P_T)
    (hξ : 0 < ξ) (hα : 0 ≤ α) (i : ℕ) :
    ((P₀.prod P).prod P_T)[fun q ↦ (martingaleDiff v₀ J T Q ξ α (i + 1) q) ^ 2 |
        poissonWorkloadHistory v₀ J T i] =ᵐ[(P₀.prod P).prod P_T]
      fun p ↦ condSqExpFn J hJ Q ξ α (poissonWorkload v₀ J T i p) := by
  have := ProbabilityTheory.isMarkovKernel_storageExpKernel P J hJ hξ
  have : IsProbabilityMeasure (P₀.map v₀) :=
    (Measure.isProbabilityMeasure_map_iff hv₀_m.aemeasurable).mpr inferInstance
  let ρ := (P₀.prod P).prod P_T
  let φ := levyExponent Q α
  let f2 : ℝ → ℝ := fun y ↦ Real.exp (-(2 * α) * max y 0)
  let f1 : ℝ → ℝ := fun y ↦ Real.exp (-α * max y 0)
  let f0 : ℝ → ℝ := fun y ↦ if y = 0 then (1 : ℝ) else 0
  have hf2_m : Measurable f2 :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.max measurable_const))
  have hf1_m : Measurable f1 :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.max measurable_const))
  have hf0_m : Measurable f0 :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hf2_bd (y : ℝ) : |f2 y| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by linarith)) (le_max_right y 0)
  have hf1_bd (y : ℝ) : |f1 y| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (le_max_right y 0)
  have hf0_bd (y : ℝ) : |f0 y| ≤ 1 := by dsimp [f0]; split_ifs <;> norm_num
  have hmc := hasLaw_poissonWorkload_markovChainLaw hv₀_m hv₀_nn hJ hind hT hξ
  have hV_m := measurable_poissonWorkload hJ hv₀_m hT_m
  have hce2 := condExp_comp_markovChain_pref hV_m hmc hf2_m hf2_bd i
  have hce1 := condExp_comp_markovChain_pref hV_m hmc hf1_m hf1_bd i
  have hce0 := condExp_comp_markovChain_pref hV_m hmc hf0_m hf0_bd i
  rw [← poissonWorkloadHistory_eq] at hce2 hce1 hce0
  let m_i := poissonWorkloadHistory v₀ J T i
  have hm_le := poissonWorkloadHistory_le hJ hv₀_m hT_m i
  let e1 : ((Ω₀ × Ω) × ΩT) → ℝ := fun p ↦ Real.exp (-α * max (poissonWorkload v₀ J T i p) 0)
  let e2 : ((Ω₀ × Ω) × ΩT) → ℝ := fun p ↦ Real.exp (-(2 * α) * max (poissonWorkload v₀ J T i p) 0)
  have he1_m_i : Measurable[m_i] e1 := Real.continuous_exp.measurable.comp
    (measurable_const.mul ((measurable_poissonWorkload_history v₀ J T le_rfl).max measurable_const))
  have he2_m_i : Measurable[m_i] e2 := Real.continuous_exp.measurable.comp
    (measurable_const.mul ((measurable_poissonWorkload_history v₀ J T le_rfl).max measurable_const))
  let t2 : ((Ω₀ × Ω) × ΩT) → ℝ := fun p ↦ (ξ - φ) ^ 2 * f2 (poissonWorkload v₀ J T (i + 1) p)
  let t1 : ((Ω₀ × Ω) × ΩT) → ℝ :=
    fun p ↦ (2 * ξ * (ξ - φ) * e1 p) * f1 (poissonWorkload v₀ J T (i + 1) p)
  let t0 : ((Ω₀ × Ω) × ΩT) → ℝ := fun p ↦
    (2 * (ξ - φ) * α + α ^ 2 - 2 * ξ * α * e1 p) * f0 (poissonWorkload v₀ J T (i + 1) p)
  let tC : ((Ω₀ × Ω) × ΩT) → ℝ := fun p ↦ ξ ^ 2 * e2 p
  have ht2_int : Integrable t2 ρ := (Integrable.of_bound
    (hf2_m.comp (hV_m (i + 1))).aestronglyMeasurable 1
    (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hf2_bd _)).const_mul _
  have hF1_int : Integrable (fun p ↦ f1 (poissonWorkload v₀ J T (i + 1) p)) ρ :=
    Integrable.of_bound (hf1_m.comp (hV_m (i + 1))).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hf1_bd _)
  have hF0_int : Integrable (fun p ↦ f0 (poissonWorkload v₀ J T (i + 1) p)) ρ :=
    Integrable.of_bound (hf0_m.comp (hV_m (i + 1))).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hf0_bd _)
  have ht1_sm : StronglyMeasurable[m_i] (fun p ↦ 2 * ξ * (ξ - φ) * e1 p) :=
    (measurable_const.mul he1_m_i).stronglyMeasurable
  have ht0_sm : StronglyMeasurable[m_i]
      (fun p ↦ 2 * (ξ - φ) * α + α ^ 2 - 2 * ξ * α * e1 p) :=
    (measurable_const.sub (measurable_const.mul he1_m_i)).stronglyMeasurable
  have ht1_int : Integrable t1 ρ :=
    hF1_int.bdd_mul (ht1_sm.mono hm_le).aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hf1_bd _))
  have ht0_int : Integrable t0 ρ := by
    have hbd_t0 : ∀ p : (Ω₀ × Ω) × ΩT,
        ‖2 * (ξ - φ) * α + α ^ 2 - 2 * ξ * α * e1 p‖ ≤
          |2 * (ξ - φ) * α + α ^ 2| + 2 * ξ * α := fun p ↦ by
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hξ, abs_of_nonneg hα]
      exact mul_le_of_le_one_right (by positivity) (hf1_bd _)
    exact hF0_int.bdd_mul (ht0_sm.mono hm_le).aestronglyMeasurable (ae_of_all _ hbd_t0)
  have htC_sm : StronglyMeasurable[m_i] tC := (measurable_const.mul he2_m_i).stronglyMeasurable
  have htC_int : Integrable tC ρ := Integrable.of_bound
    (htC_sm.mono hm_le).aestronglyMeasurable (ξ ^ 2)
    (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (hf2_bd _))
  have hZ_sq : (fun q ↦ (martingaleDiff v₀ J T Q ξ α (i + 1) q) ^ 2) = (t2 - t1 + t0) + tC := by
    ext q
    have hnn1 := poissonWorkload_nonneg v₀ T (i + 1) (hJ.isCadlag q.1.2)
    have hnn0 := poissonWorkload_nonneg v₀ T i (hJ.isCadlag q.1.2)
    simp only [Pi.add_apply, Pi.sub_apply, martingaleDiff_apply, Nat.add_sub_cancel, t2, t1, t0,
      tC, f2, f1, f0, e1, e2, max_eq_left hnn1, max_eq_left hnn0, φ]
    have h2 : Real.exp (-α * poissonWorkload v₀ J T (i + 1) q) ^ 2 =
        Real.exp (-(2 * α) * poissonWorkload v₀ J T (i + 1) q) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h20 : Real.exp (-α * poissonWorkload v₀ J T i q) ^ 2 =
        Real.exp (-(2 * α) * poissonWorkload v₀ J T i q) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    by_cases h0 : poissonWorkload v₀ J T (i + 1) q = 0
    · simp only [h0, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]; rw [← h20]; ring
    · simp only [h0, ↓reduceIte, mul_zero, add_zero]; rw [← h2, ← h20]; ring
  have hp2 := condExp_smul (μ := ρ) ((ξ - φ) ^ 2)
    (fun p ↦ f2 (poissonWorkload v₀ J T (i + 1) p)) m_i
  have hp1 := condExp_mul_of_stronglyMeasurable_left ht1_sm ht1_int hF1_int
  have hp0 := condExp_mul_of_stronglyMeasurable_left ht0_sm ht0_int hF0_int
  have hpC := condExp_of_stronglyMeasurable hm_le htC_sm htC_int
  rw [hZ_sq]
  filter_upwards [condExp_add (ht2_int.sub ht1_int |>.add ht0_int) htC_int m_i,
    condExp_add (ht2_int.sub ht1_int) ht0_int m_i, condExp_sub ht2_int ht1_int m_i,
    hp2, hp1, hp0, hce2, hce1, hce0] with p ha1 ha2 hs h2p h1p h0p hc2 hc1 hc0
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha1 ha2 hs h2p h1p h0p
  change ρ[(t2 - t1 + t0) + tC | m_i] p = condSqExpFn J hJ Q ξ α (poissonWorkload v₀ J T i p)
  rw [ha1, ha2, hs, congrFun hpC p]
  have ht2p : ρ[t2 | m_i] p = (ξ - φ) ^ 2 *
      ρ[fun q ↦ f2 (poissonWorkload v₀ J T (i + 1) q) | m_i] p := h2p
  have ht1p : ρ[t1 | m_i] p = (2 * ξ * (ξ - φ) * e1 p) *
      ρ[fun q ↦ f1 (poissonWorkload v₀ J T (i + 1) q) | m_i] p := h1p
  have ht0p : ρ[t0 | m_i] p = (2 * (ξ - φ) * α + α ^ 2 - 2 * ξ * α * e1 p) *
      ρ[fun q ↦ f0 (poissonWorkload v₀ J T (i + 1) q) | m_i] p := h0p
  rw [ht2p, ht1p, ht0p, hc2, hc1, hc0]
  rfl

private theorem ae_tendsto_cesaro_poissonWorkload_range {Ω₀ Ω ΩT : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [MeasurableSpace ΩT] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P_T : Measure ΩT} [IsProbabilityMeasure P_T]
    {v₀ : Ω₀ → ℝ} (hv₀_m : Measurable v₀) (hv₀_nn : ∀ᵐ ω₀ ∂P₀, 0 ≤ v₀ ω₀)
    {J : ℝ → Ω → ℝ} {Q : Measure ℝ} (h : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1)
    {T : ℕ → ΩT → ℝ} (hind : ProbabilityTheory.iIndepFun T P_T)
    {ξ : ℝ} (hT : ∀ j, ProbabilityTheory.HasLaw (T j) (ProbabilityTheory.expMeasure ξ) P_T)
    (hξ : 0 < ξ) {f : ℝ → ℝ} (hf : Integrable f (ProbabilityTheory.stationaryStorageLaw P J)) :
    ∀ᵐ p ∂((P₀.prod P).prod P_T), Tendsto (fun N : ℕ ↦
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (poissonWorkload v₀ J T k p))
      atTop (𝓝 (∫ v, f v ∂ProbabilityTheory.stationaryStorageLaw P J)) := by
  let μ₀ : Measure ℝ := P₀.map v₀
  have : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff hv₀_m.aemeasurable).mpr inferInstance
  have hμ₀ : μ₀ (Iio 0) = 0 := by
    rw [Measure.map_apply hv₀_m measurableSet_Iio]
    exact measure_mono_null (fun _ hx ↦ not_le.mpr hx) (ae_iff.mp hv₀_nn)
  have hexp := ProbabilityTheory.ae_tendsto_cesaro_storageWorkload_exp h hmean hlt hμ₀ hind hT hξ hf
  let Φ : (Ω₀ × Ω) × ΩT → (ℝ × Ω) × ΩT := fun p ↦ ((v₀ p.1.1, p.1.2), p.2)
  have hΦm : Measurable Φ := (hv₀_m.prodMap measurable_id).prodMap measurable_id
  have hmap_Φ : ((P₀.prod P).prod P_T).map Φ = (μ₀.prod P).prod P_T := by
    change ((P₀.prod P).prod P_T).map (Prod.map (Prod.map v₀ id) id) = _
    rw [← Measure.map_prod_map (P₀.prod P) P_T (hv₀_m.prodMap measurable_id) measurable_id,
      ← Measure.map_prod_map P₀ P hv₀_m measurable_id, Measure.map_id, Measure.map_id]
  have hcomp := (⟨hΦm, hmap_Φ⟩ :
    MeasurePreserving Φ ((P₀.prod P).prod P_T) ((μ₀.prod P).prod P_T)).quasiMeasurePreserving.ae
    hexp
  have hv0_ae : ∀ᵐ p ∂((P₀.prod P).prod P_T), 0 ≤ v₀ p.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hv₀_nn)
  have hT_pos : ∀ᵐ p ∂((P₀.prod P).prod P_T), ∀ j : ℕ, 0 ≤ T j p.2 :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_all_iff.mpr fun j ↦ (ae_pos_of_hasLaw_expMeasure (hT j)).mono fun _ h ↦ h.le)
  filter_upwards [hcomp, hv0_ae, hT_pos] with p hp hv0 hTp
  refine hp.congr fun N ↦ congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  dsimp only [Φ]
  rw [poissonWorkload_apply, workload_apply, probeTime_apply, max_eq_left hv0]
  exact congrArg (fun t ↦ f (ProbabilityTheory.storageWorkload (v₀ p.1.1) J t p.1.2))
    (Finset.sum_congr rfl fun j _ ↦ (max_eq_left (hTp j)).symm)

/-- **Martingale numerator CLT (`\eqref{e:numclt}`)** (`Input_estimation_arxiv.tex:305–329`):
for arbitrary initial workload `v₀ ≥ 0` a.s., `ξ > 0`, `α > 0`, and subcritical driftless
subordinator `J`,
`n^{-1/2} ∑_{i=1}^n Z_i → N(0, asympVar Q ξ α * (α * (1 - E[J(1)]) / φ(α))^2)` in
distribution. -/
theorem tendstoInDistribution_martingaleDiff_sum {Ω₀ Ω ΩT Ω' : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [MeasurableSpace ΩT] [MeasurableSpace Ω'] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {P : Measure Ω} [IsProbabilityMeasure P] {P_T : Measure ΩT}
    [IsProbabilityMeasure P_T] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {v₀ : Ω₀ → ℝ} (hv₀_m : Measurable v₀) (hv₀_nn : ∀ᵐ ω₀ ∂P₀, 0 ≤ v₀ ω₀)
    {J : ℝ → Ω → ℝ} {Q : Measure ℝ} (h : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1)
    {T : ℕ → ΩT → ℝ} (hind : ProbabilityTheory.iIndepFun T P_T) (hT_m : ∀ j, Measurable (T j))
    {ξ α : ℝ} (hT : ∀ j, ProbabilityTheory.HasLaw (T j) (ProbabilityTheory.expMeasure ξ) P_T)
    (hξ : 0 < ξ) (hα : 0 < α) {Z : Ω' → ℝ}
    (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.gaussianReal 0 ⟨asympVar Q ξ α *
      (α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q) / levyExponent Q α) ^ 2,
      mul_nonneg (asympVar_nonneg h.2.1 hmean hlt hξ.le α) (sq_nonneg _)⟩) P') :
    MeasureTheory.TendstoInDistribution (fun (n : ℕ) p ↦
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i ∈ Finset.Icc 1 n, martingaleDiff v₀ J T Q ξ α i p)
      atTop Z (fun _ ↦ (P₀.prod P).prod P_T) P' := by
  let ρ := (P₀.prod P).prod P_T
  let stat := ProbabilityTheory.stationaryStorageLaw P J
  have := h.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
  let ρ_st := (stat.prod P).prod P_T
  let g := condSqExpFn J h.isLevyProcess Q ξ α
  have hg_m : Measurable g := measurable_condSqExpFn J h.isLevyProcess Q ξ α
  let M_g : ℝ := (ξ - levyExponent Q α) ^ 2 + 2 * |ξ| * |ξ - levyExponent Q α| +
    (|2 * (ξ - levyExponent Q α) * α + α ^ 2| + 2 * |ξ| * α) + ξ ^ 2
  have hg_bd (x : ℝ) : |g x| ≤ M_g := abs_condSqExpFn_le J h.isLevyProcess Q hξ hα.le x
  have hg_int : Integrable g stat := Integrable.of_bound hg_m.aestronglyMeasurable M_g
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hg_bd x)
  have hstat_nn : ∀ᵐ v ∂stat, 0 ≤ v := by
    rw [ae_iff]
    exact measure_mono_null (fun _ hv ↦ not_le.mp hv)
      (ProbabilityTheory.stationaryStorageLaw_Iio_zero_eq_zero h.isLevyProcess)
  have hstat_int : ∫ x, g x ∂stat =
      asympVar Q ξ α * (α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q) / levyExponent Q α) ^ 2 := by
    have hV0_law : ProbabilityTheory.HasLaw (poissonWorkload id J T 0) stat ρ_st := by
      have hmc := hasLaw_poissonWorkload_markovChainLaw measurable_id hstat_nn h.isLevyProcess
        hind hT hξ
      have := ProbabilityTheory.isMarkovKernel_storageExpKernel P J h.isLevyProcess hξ
      rw [Measure.map_id] at hmc
      have hcomp : ProbabilityTheory.HasLaw
          ((fun w : ℕ → ℝ ↦ w 0) ∘ (fun p n ↦ poissonWorkload id J T n p))
          ((markovChainLaw stat (ProbabilityTheory.storageExpKernel P J h.isLevyProcess ξ)).map
            (fun w : ℕ → ℝ ↦ w 0)) ρ_st :=
        ⟨hmc.aemeasurable.eval 0, by
          rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable
            hmc.aemeasurable, hmc.map_eq]⟩
      simpa [Function.comp_def, markovChainLaw_map_eval_zero] using hcomp
    have hce_st := condExp_martingaleDiff_sq_history (Q := Q) measurable_id hstat_nn h.isLevyProcess
      hind hT_m hT hξ hα.le 0
    have hm_le_st := poissonWorkloadHistory_le h.isLevyProcess measurable_id hT_m 0
    have hm_g : AEStronglyMeasurable g (ρ_st.map (poissonWorkload id J T 0)) := by
      rw [hV0_law.map_eq]; exact hg_m.aestronglyMeasurable
    have hg_eq : ∫ x, g x ∂stat = ∫ p, g (poissonWorkload id J T 0 p) ∂ρ_st := by
      simpa [hV0_law.map_eq] using integral_map hV0_law.aemeasurable hm_g
    rw [hg_eq, integral_congr_ae hce_st.symm, integral_condExp hm_le_st]
    exact (integral_martingaleDiff_sq_stationary h hmean hlt hind hT_m hT hξ hα).2
  let ℱ_int : ℤ → MeasurableSpace ((Ω₀ × Ω) × ΩT) := fun t ↦ poissonWorkloadHistory v₀ J T t.toNat
  let ξ_arr : ℕ → ℤ → ((Ω₀ × Ω) × ΩT) → ℝ :=
    fun n t p ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * martingaleDiff v₀ J T Q ξ α t.toNat p
  have hℱ_mono : Monotone ℱ_int := fun _ _ hle ↦
    monotone_poissonWorkloadHistory v₀ J T (Int.toNat_le_toNat hle)
  have hℱ_le (t : ℤ) := poissonWorkloadHistory_le h.isLevyProcess hv₀_m hT_m t.toNat
  have hξ_meas (n : ℕ) (t : ℤ) (_ht1 : 1 ≤ t) (_ : t ≤ n) :
      StronglyMeasurable[ℱ_int t] (ξ_arr n t) := by
    let k := t.toNat
    let instM : MeasurableSpace ((Ω₀ × Ω) × ΩT) := ℱ_int t
    have hm1 : Measurable[ℱ_int t] (poissonWorkload v₀ J T k) :=
      measurable_poissonWorkload_history v₀ J T le_rfl
    have hm0 : Measurable[ℱ_int t] (poissonWorkload v₀ J T (k - 1)) :=
      measurable_poissonWorkload_history v₀ J T (Nat.sub_le k 1)
    have he1 : Measurable[ℱ_int t] (fun p ↦ Real.exp (-α * poissonWorkload v₀ J T k p)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hm1)
    have he0 : Measurable[ℱ_int t] (fun p ↦ Real.exp (-α * poissonWorkload v₀ J T (k - 1) p)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hm0)
    have hi1 : Measurable[ℱ_int t]
        (fun p ↦ if poissonWorkload v₀ J T k p = 0 then (1 : ℝ) else 0) := by
      let instD := Classical.decPred (fun p ↦ poissonWorkload v₀ J T k p = 0)
      exact Measurable.ite (hm1 (measurableSet_singleton 0)) measurable_const measurable_const
    have hmd : Measurable[ℱ_int t] (martingaleDiff v₀ J T Q ξ α k) := by
      have heq : martingaleDiff v₀ J T Q ξ α k = fun p ↦
          (ξ - levyExponent Q α) * Real.exp (-α * poissonWorkload v₀ J T k p) -
            ξ * Real.exp (-α * poissonWorkload v₀ J T (k - 1) p) +
            α * (if poissonWorkload v₀ J T k p = 0 then (1 : ℝ) else 0) := by
        ext p; exact martingaleDiff_apply v₀ J T Q ξ α k p
      rw [heq]
      exact ((measurable_const.mul he1).sub (measurable_const.mul he0)).add
        (measurable_const.mul hi1)
    exact (measurable_const.mul hmd).stronglyMeasurable
  have hξ_mem (n : ℕ) (t : ℤ) (_ : 1 ≤ t) (_ : t ≤ n) : MemLp (ξ_arr n t) 2 ρ := by
    have hm : Measurable (ξ_arr n t) :=
      measurable_const.mul (measurable_martingaleDiff h.isLevyProcess hv₀_m hT_m Q ξ α t.toNat)
    exact MemLp.of_bound hm.aestronglyMeasurable
      (|(n : ℝ) ^ (-(1 / 2 : ℝ))| * (|ξ - levyExponent Q α| + |ξ| + α))
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_martingaleDiff_le v₀ T Q ξ hα.le t.toNat (h.isLevyProcess.isCadlag p.1.2))
          (abs_nonneg _))
  have hξ_cond (n : ℕ) (t : ℤ) (ht1 : 1 ≤ t) (_ : t ≤ n) :
      ρ[ξ_arr n t | ℱ_int (t - 1)] =ᵐ[ρ] 0 := by
    have hto : t.toNat = (t - 1).toNat + 1 := by omega
    have hfun : ξ_arr n t = (n : ℝ) ^ (-(1 / 2 : ℝ)) •
        martingaleDiff v₀ J T Q ξ α ((t - 1).toNat + 1) := by
      ext p; dsimp only [ξ_arr, Pi.smul_apply]; rw [hto, smul_eq_mul]
    rw [hfun]
    filter_upwards [condExp_smul (μ := ρ) ((n : ℝ) ^ (-(1 / 2 : ℝ)))
        (martingaleDiff v₀ J T Q ξ α ((t - 1).toNat + 1)) (ℱ_int (t - 1)),
      condExp_martingaleDiff_history hv₀_m hv₀_nn h hind hT_m hT hξ hα.le (t - 1).toNat]
      with p hsm hcm
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at *
    rw [hsm, hcm, mul_zero]
  let v_nn : ℝ≥0 := ⟨asympVar Q ξ α *
    (α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q) / levyExponent Q α) ^ 2,
    mul_nonneg (asympVar_nonneg h.2.1 hmean hlt hξ.le α) (sq_nonneg _)⟩
  have hV_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ ρ.real {p | ε ≤
      |(∑ t ∈ Finset.Icc (1 : ℤ) n, ρ[fun q ↦ ξ_arr n t q ^ 2 | ℱ_int (t - 1)] p) - (v_nn : ℝ)|})
      atTop (𝓝 0) := by
    intro ε hε
    let Csum : ℕ → ((Ω₀ × Ω) × ΩT) → ℝ :=
      fun n p ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (poissonWorkload v₀ J T k p)
    have hC_m (n : ℕ) : AEStronglyMeasurable (Csum n) ρ :=
      (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
        hg_m.comp (measurable_poissonWorkload h.isLevyProcess hv₀_m hT_m k))).aestronglyMeasurable
    have hC_ae : ∀ᵐ p ∂ρ, Tendsto (fun n ↦ Csum n p) atTop (𝓝 (v_nn : ℝ)) := by
      have hces := ae_tendsto_cesaro_poissonWorkload_range hv₀_m hv₀_nn h hmean hlt hind hT hξ
        hg_int
      rwa [hstat_int] at hces
    have hC_prob : Tendsto (fun n ↦ ρ.real {p | ε ≤ |Csum n p - (v_nn : ℝ)|}) atTop (𝓝 0) := by
      have hm := MeasureTheory.tendstoInMeasure_of_tendsto_ae hC_m hC_ae
      simpa [Real.norm_eq_abs] using
        (MeasureTheory.tendstoInMeasure_iff_measureReal_norm.mp hm) ε hε
    refine hC_prob.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpow2 : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      norm_num
      exact Real.rpow_neg_one (n : ℝ)
    have hae_t (t : ℤ) (ht : t ∈ Finset.Icc (1 : ℤ) n) :
        ρ[fun q ↦ ξ_arr n t q ^ 2 | ℱ_int (t - 1)] =ᵐ[ρ]
          fun p ↦ (n : ℝ)⁻¹ * g (poissonWorkload v₀ J T (t - 1).toNat p) := by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hto : t.toNat = (t - 1).toNat + 1 := by omega
      have hfun : (fun q ↦ ξ_arr n t q ^ 2) = (n : ℝ)⁻¹ •
          fun q ↦ (martingaleDiff v₀ J T Q ξ α ((t - 1).toNat + 1) q) ^ 2 := by
        ext q; simp only [ξ_arr, Pi.smul_apply, smul_eq_mul, mul_pow, hpow2, hto]
      rw [hfun]
      filter_upwards [condExp_smul (μ := ρ) ((n : ℝ)⁻¹)
          (fun q ↦ (martingaleDiff v₀ J T Q ξ α ((t - 1).toNat + 1) q) ^ 2) (ℱ_int (t - 1)),
        condExp_martingaleDiff_sq_history (Q := Q) hv₀_m hv₀_nn h.isLevyProcess hind hT_m hT hξ
          hα.le (t - 1).toNat] with p hsm hsq
      simp only [Pi.smul_apply, smul_eq_mul] at hsm
      rw [hsm, hsq]
    have hae_all : ∀ᵐ p ∂ρ, ∀ t ∈ Finset.Icc (1 : ℤ) n,
        ρ[fun q ↦ ξ_arr n t q ^ 2 | ℱ_int (t - 1)] p =
          (n : ℝ)⁻¹ * g (poissonWorkload v₀ J T (t - 1).toNat p) :=
      (ae_ball_iff (Finset.Icc (1 : ℤ) n).countable_toSet).mpr fun t ht ↦ hae_t t ht
    refine measureReal_congr ?_
    filter_upwards [hae_all] with p hp
    have hsum_eq : ∑ t ∈ Finset.Icc (1 : ℤ) n, ρ[fun q ↦ ξ_arr n t q ^ 2 | ℱ_int (t - 1)] p =
        Csum n p := by
      rw [Finset.sum_congr rfl hp, ← Finset.mul_sum]
      refine congrArg ((n : ℝ)⁻¹ * ·) ?_
      exact Finset.sum_bij (fun t _ ↦ (t - 1).toNat)
        (fun t ht ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at ht; omega))
        (fun t₁ ht₁ t₂ ht₂ h ↦ by simp only [Finset.mem_Icc] at ht₁ ht₂; omega)
        (fun k hk ↦ ⟨(k : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by
          have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    exact Iff.of_eq (congrArg (fun x ↦ ε ≤ |x - (v_nn : ℝ)|) hsum_eq.symm)
  have hL : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ ∑ t ∈ Finset.Icc (1 : ℤ) n,
      ∫ p in {p | ε < |ξ_arr n t p|}, (ξ_arr n t p) ^ 2 ∂ρ) atTop (𝓝 0) := by
    intro ε hε
    let B : ℝ := |ξ - levyExponent Q α| + |ξ| + α
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * B) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      simpa only [zero_mul] using h0.mul_const B
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε))
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩)
    have hBn : (n : ℝ) ^ (-(1 / 2 : ℝ)) * B ≤ ε := (hN n ((le_max_left N 1).trans hn)).le
    refine (Finset.sum_eq_zero fun t _ ↦ ?_).symm
    have hem : {p | ε < |ξ_arr n t p|} = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      have hle : |ξ_arr n t p| ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * B := by
        dsimp only [ξ_arr]
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        exact mul_le_mul_of_nonneg_left
          (abs_martingaleDiff_le v₀ T Q ξ hα.le t.toNat (h.isLevyProcess.isCadlag p.1.2))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact not_lt_of_ge (hle.trans hBn) hp
    simp [hem]
  have hclt := ProbabilityTheory.tendstoInDistribution_sum_Icc_of_uncondLindeberg
    hℱ_mono hℱ_le hξ_meas hξ_mem hξ_cond hV_prob hL hZ
  refine hclt.congr (fun n ↦ ae_of_all _ fun p ↦ ?_) .rfl
  change (∑ t ∈ Finset.Icc (1 : ℤ) n, (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      martingaleDiff v₀ J T Q ξ α t.toNat p) =
    (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i ∈ Finset.Icc 1 n, martingaleDiff v₀ J T Q ξ α i p
  rw [← Finset.mul_sum]
  refine congrArg ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ·) ?_
  symm
  refine Finset.sum_bij (fun i _ ↦ (i : ℤ))
    (fun i hi ↦ Finset.mem_Icc.mpr (by
      simp only [Finset.mem_Icc] at hi
      exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩))
    (fun _ _ _ _ h ↦ by omega)
    (fun t ht ↦ by
      simp only [Finset.mem_Icc] at ht
      exact ⟨t.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun i _ ↦ by rw [Int.toNat_natCast])

end NumeratorCLT

end Papers.arxiv_2205_09980
