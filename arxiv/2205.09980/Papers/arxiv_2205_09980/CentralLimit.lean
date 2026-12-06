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

public import Papers.arxiv_2205_09980.AsymptoticVariance
public import Papers.arxiv_2205_09980.Consistency
public import Papers.arxiv_2205_09980.GridDiscrepancy

import PaperLib.Probability.LevyProcess.ParametricSubordinator
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Central Limit Theorem for the Grid-Rounded Estimator (`\ref{t:clt}`)

Formalizes the proof and statement of Theorem `\ref{t:clt}` (`Input_estimation_arxiv.tex:246–256`,
Section `\ref{sec:clt}`) of Nieman, Mandjes, and Ravner:
- Telescoping remainder inequality `\eqref{e:remainder}` bounding `E|∑ (Z_i^Δ - Z_i)|` via
  `E|e^{-α V_i^Δ} - e^{-α V_i}|` and `E|1_{V_i^Δ = 0} - 1_{V_i = 0}|`.
- Theorem `\ref{t:clt}` (`clt_gridEstimator` for `α > 0`, `clt_gridEstimator_zero` for `α = 0`),
  combining `tendstoInDistribution_martingaleDiff_sum`, `GridDiscrepancy` bounds `A(Δ), B(Δ)` with
  any `β < ε < 1 - 1 / (2γ)` (avoiding the `(δ, ε) = (β₀, β₀^2)` proof gap in
  `Input_estimation_arxiv.tex:405` while establishing the full theorem), denominator convergence
  `\eqref{e:erg}`, and Slutsky's theorem.
- Canonical joint non-vacuity witness on `gammaProcess 1 (1 / 2)` (`β = 0 < 1/4`, `γ = 3/4`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2205_09980

/-! ### Remainder Telescoping Inequality (`\eqref{e:remainder}`) -/

section RemainderTelescoping

private theorem sum_gridMartingaleDiff_sub_martingaleDiff_le {Ω₀ Ω ΩT : Type*}
    (v₀ : Ω₀ → ℝ) {J : ℝ → Ω → ℝ} (T : ℕ → ΩT → ℝ) {Q : Measure ℝ}
    {Δ ξ α : ℝ} (hξ : 0 ≤ ξ) (hα : 0 ≤ α) (hφ : 0 ≤ levyExponent Q α)
    {n : ℕ} {p : (Ω₀ × Ω) × ΩT}
    (hv₀ : 0 ≤ v₀ p.1.1) (hJ0 : J 0 p.1.2 = 0)
    (hJ : IsCadlag (fun s : ℝ≥0 ↦ J (s : ℝ) p.1.2)) :
    |∑ i ∈ Finset.Icc 1 n, (gridMartingaleDiff v₀ J T Q Δ ξ α i p -
        martingaleDiff v₀ J T Q ξ α i p)| ≤
      levyExponent Q α * ∑ i ∈ Finset.Icc 1 n,
          |Real.exp (-α * gridWorkload v₀ J T Δ i p) -
            Real.exp (-α * poissonWorkload v₀ J T i p)| +
        ξ +
      α * ∑ i ∈ Finset.Icc 1 n,
          |(if gridWorkload v₀ J T Δ i p = 0 then (1 : ℝ) else 0) -
            (if poissonWorkload v₀ J T i p = 0 then (1 : ℝ) else 0)| := by
  let Vd := fun i ↦ gridWorkload v₀ J T Δ i p
  let V := fun i ↦ poissonWorkload v₀ J T i p
  let φ := levyExponent Q α
  have hV0 : Vd 0 = V 0 :=
    (gridWorkload_zero T Δ hv₀ hJ0).trans (poissonWorkload_zero T hv₀ hJ0).symm
  have htel : ∑ i ∈ Finset.Icc 1 n,
      ((Real.exp (-α * Vd i) - Real.exp (-α * Vd (i - 1))) -
        (Real.exp (-α * V i) - Real.exp (-α * V (i - 1)))) =
      Real.exp (-α * Vd n) - Real.exp (-α * V n) := by
    have hbij : ∀ (W : ℕ → ℝ),
        ∑ i ∈ Finset.Icc 1 n, (Real.exp (-α * W i) - Real.exp (-α * W (i - 1))) =
          Real.exp (-α * W n) - Real.exp (-α * W 0) := fun W ↦ by
      have heq : ∑ i ∈ Finset.Icc 1 n, (Real.exp (-α * W i) - Real.exp (-α * W (i - 1))) =
          ∑ k ∈ Finset.range n, (Real.exp (-α * W (k + 1)) - Real.exp (-α * W k)) :=
        Finset.sum_bij (fun i _ ↦ i - 1)
          (fun i hi ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hi; omega))
          (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_Icc] at hi₁ hi₂; omega)
          (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hk⟩, by omega⟩)
          (fun i hi ↦ by simp only [Finset.mem_Icc] at hi; rw [Nat.sub_add_cancel hi.1])
      rw [heq, Finset.sum_range_sub (fun k ↦ Real.exp (-α * W k)) n]
    rw [Finset.sum_sub_distrib, hbij Vd, hbij V, hV0]
    ring
  have hdiff_pt (i : ℕ) : gridMartingaleDiff v₀ J T Q Δ ξ α i p - martingaleDiff v₀ J T Q ξ α i p =
      -φ * (Real.exp (-α * Vd i) - Real.exp (-α * V i)) +
        ξ * ((Real.exp (-α * Vd i) - Real.exp (-α * Vd (i - 1))) -
          (Real.exp (-α * V i) - Real.exp (-α * V (i - 1)))) +
        α * ((if Vd i = 0 then (1 : ℝ) else 0) - (if V i = 0 then (1 : ℝ) else 0)) := by
    simp only [gridMartingaleDiff_apply, martingaleDiff_apply, Vd, V, φ]; ring
  have hsum_eq : ∑ i ∈ Finset.Icc 1 n,
      (gridMartingaleDiff v₀ J T Q Δ ξ α i p - martingaleDiff v₀ J T Q ξ α i p) =
      -φ * ∑ i ∈ Finset.Icc 1 n, (Real.exp (-α * Vd i) - Real.exp (-α * V i)) +
        ξ * (Real.exp (-α * Vd n) - Real.exp (-α * V n)) +
        α * ∑ i ∈ Finset.Icc 1 n,
          ((if Vd i = 0 then (1 : ℝ) else 0) - (if V i = 0 then (1 : ℝ) else 0)) := by
    simp_rw [hdiff_pt, Finset.sum_add_distrib, ← Finset.mul_sum, htel]
  have hbd_n : |Real.exp (-α * Vd n) - Real.exp (-α * V n)| ≤ 1 := by
    have h1 : Real.exp (-α * Vd n) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (gridWorkload_nonneg v₀ T Δ n hJ))
    have h2 : Real.exp (-α * V n) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (poissonWorkload_nonneg v₀ T n hJ))
    exact abs_le.mpr ⟨by linarith [Real.exp_pos (-α * Vd n)], by linarith [Real.exp_pos (-α * V n)]⟩
  rw [hsum_eq]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul, abs_neg, abs_of_nonneg hφ]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hφ
  · rw [abs_mul, abs_of_nonneg hξ]
    exact mul_le_of_le_one_right hξ hbd_n
  · rw [abs_mul, abs_of_nonneg hα]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hα

end RemainderTelescoping

/-! ### Central Limit Theorem (`\ref{t:clt}`) -/

section CentralLimitTheorem

/-- **Theorem `\ref{t:clt}`** (`Input_estimation_arxiv.tex:246–256`):
if `J` is a subcritical driftless subordinator with Blumenthal–Getoor index `β < 1 / 4`,
`γ ∈ (1 / (2 - 2 √β), 1)`, the initial workload `v₀` has the stationary law
`stationaryStorageLaw P J`, `T` are i.i.d. `expMeasure ξ` (`ξ > 0`), and `α > 0`, then
`√n (gridEstimator v₀ J T (n ^ (-γ)) ξ α n - φ(α)) → N(0, asympVar Q ξ α)` in distribution. -/
theorem clt_gridEstimator {Ω₀ Ω ΩT Ω' : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [MeasurableSpace ΩT] [MeasurableSpace Ω'] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {P : Measure Ω} [IsProbabilityMeasure P] {P_T : Measure ΩT}
    [IsProbabilityMeasure P_T] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {v₀ : Ω₀ → ℝ} (hv₀_m : Measurable v₀)
    {J : ℝ → Ω → ℝ} {Q : Measure ℝ} (h : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q)
    (hv₀_law : ProbabilityTheory.HasLaw v₀ (ProbabilityTheory.stationaryStorageLaw P J) P₀)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1)
    (hβ : ProbabilityTheory.blumenthalGetoorIndex Q < 1 / 4)
    {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (1 / (2 - 2 * Real.sqrt (ProbabilityTheory.blumenthalGetoorIndex Q))) 1)
    {T : ℕ → ΩT → ℝ} (hind : ProbabilityTheory.iIndepFun T P_T) (hT_m : ∀ j, Measurable (T j))
    {ξ α : ℝ} (hT : ∀ j, ProbabilityTheory.HasLaw (T j) (ProbabilityTheory.expMeasure ξ) P_T)
    (hξ : 0 < ξ) (hα : 0 < α) {Y : Ω' → ℝ}
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 ⟨asympVar Q ξ α,
      asympVar_nonneg h.2.1 hmean hlt hξ.le α⟩) P') :
    MeasureTheory.TendstoInDistribution (fun (n : ℕ) p ↦
        Real.sqrt (n : ℝ) * (gridEstimator v₀ J T ((n : ℝ) ^ (-γ)) ξ α n p - levyExponent Q α))
      atTop Y (fun _ ↦ (P₀.prod P).prod P_T) P' := by
  let ρ := (P₀.prod P).prod P_T
  have := h.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
  have hv₀_nn : ∀ᵐ ω₀ ∂P₀, 0 ≤ v₀ ω₀ := by
    rw [ae_iff]
    refine measure_mono_null (fun _ hx ↦ mem_preimage.mpr (mem_Iio.mpr (not_le.mp hx))) ?_
    rw [← Measure.map_apply hv₀_m measurableSet_Iio, hv₀_law.map_eq]
    exact ProbabilityTheory.stationaryStorageLaw_Iio_zero_eq_zero h.isLevyProcess
  have hv₀_ae : ∀ᵐ p ∂ρ, 0 ≤ v₀ p.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hv₀_nn)
  set β := ProbabilityTheory.blumenthalGetoorIndex Q
  have hβ0 : 0 ≤ β := ProbabilityTheory.blumenthalGetoorIndex_nonneg Q
  have hsq_lt : Real.sqrt β < 1 / 2 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2)).mpr (by norm_num; linarith)
  have hden_pos : 0 < 2 - 2 * Real.sqrt β := by linarith
  have hden_le : 2 - 2 * Real.sqrt β ≤ 2 := by linarith [Real.sqrt_nonneg β]
  have hγ_half : 1 / 2 < γ :=
    ((one_div_le_one_div_of_le hden_pos hden_le).trans_eq (by norm_num)).trans_lt hγ.1
  have hγ0 : 0 < γ := by linarith
  have hβ_le_sq : β ≤ Real.sqrt β := by
    have hsq1 : Real.sqrt β ≤ 1 := by linarith
    calc β = Real.sqrt β * Real.sqrt β := (Real.mul_self_sqrt hβ0).symm
      _ ≤ 1 * Real.sqrt β := mul_le_mul_of_nonneg_right hsq1 (Real.sqrt_nonneg β)
      _ = Real.sqrt β := one_mul _
  let u : ℝ := 1 - 1 / (2 * γ)
  have hsq_lt_u : Real.sqrt β < u := by
    have h1 : 1 < γ * (2 - 2 * Real.sqrt β) := (div_lt_iff₀ hden_pos).mp hγ.1
    have h2 : 1 / (2 * γ) < 1 - Real.sqrt β := by rw [div_lt_iff₀ (by linarith)]; linarith
    dsimp only [u]; linarith
  have hu_lt1 : u < 1 := by
    dsimp only [u]; have hinv : 0 < 1 / (2 * γ) := by positivity
    linarith
  let ε : ℝ := (β + u) / 2
  have hβε : β < ε := by dsimp only [ε]; linarith
  have hε0 : 0 < ε := by linarith
  have hε1 : ε ≤ 1 := by dsimp only [ε]; linarith
  have hγ_eps : 1 / 2 < γ * (1 - ε) := by
    have hlt_u : ε < u := by dsimp only [ε]; linarith
    have h1 : 1 / (2 * γ) < 1 - ε := by dsimp only [u] at hlt_u; linarith
    have h2 : 1 / 2 = γ * (1 / (2 * γ)) := by field_simp [hγ0.ne']
    rw [h2]; exact mul_lt_mul_of_pos_left h1 hγ0
  obtain ⟨C_B, hC_B_pos, hB_bd⟩ :=
    integral_abs_ind_zero_gridWorkload_sub_poissonWorkload_le (P_T := P_T) hv₀_m h hv₀_law hmean hlt
      hT_m hβε hε0 hε1
  let C_A : ℝ := α + ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-α * y)) ∂Q
  have hφ_pos : 0 < levyExponent Q α := by
    rw [levyExponent_apply]
    exact ProbabilityTheory.subordinatorStorageExponent_pos_of_mean_lt_one h.2.1 hmean hlt hα
  let Δ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-γ)
  let X : ℕ → ((Ω₀ × Ω) × ΩT) → ℝ := fun n p ↦
    (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i ∈ Finset.Icc 1 n, martingaleDiff v₀ J T Q ξ α i p
  let W : ℕ → ((Ω₀ × Ω) × ΩT) → ℝ := fun n p ↦
    (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i ∈ Finset.Icc 1 n,
      (gridMartingaleDiff v₀ J T Q (Δ n) ξ α i p - martingaleDiff v₀ J T Q ξ α i p)
  let D : ℕ → ((Ω₀ × Ω) × ΩT) → ℝ := fun n p ↦
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * gridWorkload v₀ J T (Δ n) i p)
  let D₀ : ℕ → ((Ω₀ × Ω) × ΩT) → ℝ := fun n p ↦
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * poissonWorkload v₀ J T i p)
  let c : ℝ := α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q) / levyExponent Q α
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero hα.ne' (sub_pos.mpr hlt).ne') hφ_pos.ne'
  let v_num : ℝ≥0 := ⟨asympVar Q ξ α * c ^ 2,
    mul_nonneg (asympVar_nonneg h.2.1 hmean hlt hξ.le α) (sq_nonneg _)⟩
  let P_num : Measure ℝ := ProbabilityTheory.gaussianReal 0 v_num
  have hZ : ProbabilityTheory.HasLaw (id : ℝ → ℝ) P_num P_num :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hX_clt := tendstoInDistribution_martingaleDiff_sum hv₀_m hv₀_nn h hmean hlt hind hT_m hT
    hξ hα hZ
  have hW_m (n : ℕ) : Measurable (W n) := measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    (measurable_gridMartingaleDiff h.isLevyProcess hv₀_m hT_m Q (Δ n) ξ α i).sub
      (measurable_martingaleDiff h.isLevyProcess hv₀_m hT_m Q ξ α i))
  have hD_m (n : ℕ) : Measurable (D n) := measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_gridWorkload h.isLevyProcess hv₀_m hT_m (Δ n) i)))
  have hD₀_m (n : ℕ) : Measurable (D₀ n) := measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_poissonWorkload h.isLevyProcess hv₀_m hT_m i)))
  have hW_int_bd : ∀ᶠ n : ℕ in atTop, ∫ p, |W n p| ∂ρ ≤
      (levyExponent Q α * C_A / 2) * (n : ℝ) ^ (-(γ - 1 / 2)) +
        ξ * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
        (α * C_B) * (n : ℝ) ^ (-(γ * (1 - ε) - 1 / 2)) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hΔ_pos : 0 < Δ n := Real.rpow_pos_of_pos hn_pos _
    have hΔ_le1 : Δ n ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
    let fA (i : ℕ) (p : (Ω₀ × Ω) × ΩT) : ℝ :=
      |Real.exp (-α * gridWorkload v₀ J T (Δ n) i p) -
        Real.exp (-α * poissonWorkload v₀ J T i p)|
    let fB (i : ℕ) (p : (Ω₀ × Ω) × ΩT) : ℝ :=
      |(if gridWorkload v₀ J T (Δ n) i p = 0 then (1 : ℝ) else 0) -
        (if poissonWorkload v₀ J T i p = 0 then (1 : ℝ) else 0)|
    have hfA_m (i : ℕ) : Measurable (fA i) := continuous_abs.measurable.comp
      ((Real.continuous_exp.measurable.comp (measurable_const.mul
        (measurable_gridWorkload h.isLevyProcess hv₀_m hT_m (Δ n) i))).sub
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          (measurable_poissonWorkload h.isLevyProcess hv₀_m hT_m i))))
    have hfB_m (i : ℕ) : Measurable (fB i) := continuous_abs.measurable.comp
      ((Measurable.ite ((measurable_gridWorkload h.isLevyProcess hv₀_m hT_m (Δ n) i)
          (measurableSet_singleton 0)) measurable_const measurable_const).sub
        (Measurable.ite ((measurable_poissonWorkload h.isLevyProcess hv₀_m hT_m i)
          (measurableSet_singleton 0)) measurable_const measurable_const))
    have hfA_int (i : ℕ) : Integrable (fA i) ρ :=
      Integrable.of_bound (hfA_m i).aestronglyMeasurable 2 (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        have h1 : Real.exp (-α * gridWorkload v₀ J T (Δ n) i p) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le)
            (gridWorkload_nonneg v₀ T (Δ n) i (h.isLevyProcess.isCadlag p.1.2)))
        have h2 : Real.exp (-α * poissonWorkload v₀ J T i p) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le)
            (poissonWorkload_nonneg v₀ T i (h.isLevyProcess.isCadlag p.1.2)))
        exact (abs_sub _ _).trans (by
          linarith [abs_of_pos (Real.exp_pos (-α * gridWorkload v₀ J T (Δ n) i p)),
            abs_of_pos (Real.exp_pos (-α * poissonWorkload v₀ J T i p))]))
    have hfB_int (i : ℕ) : Integrable (fB i) ρ :=
      Integrable.of_bound (hfB_m i).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; split_ifs <;> norm_num)
    have hW_int : Integrable (fun p ↦ |W n p|) ρ := by
      refine Integrable.of_bound (continuous_abs.measurable.comp (hW_m n)).aestronglyMeasurable
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) * (2 * (|ξ - levyExponent Q α| + |ξ| + α))))
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      dsimp only [W]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
        (Real.rpow_nonneg hn_pos.le _)
      calc ∑ i ∈ Finset.Icc 1 n,
            |gridMartingaleDiff v₀ J T Q (Δ n) ξ α i p - martingaleDiff v₀ J T Q ξ α i p|
          ≤ ∑ _i ∈ Finset.Icc 1 n, (2 * (|ξ - levyExponent Q α| + |ξ| + α)) :=
            Finset.sum_le_sum fun i _ ↦ (abs_sub _ _).trans (by
              have h1 := abs_gridMartingaleDiff_le v₀ T Q (Δ n) ξ hα.le i
                (h.isLevyProcess.isCadlag p.1.2)
              have h2 := abs_martingaleDiff_le v₀ T Q ξ hα.le i (h.isLevyProcess.isCadlag p.1.2)
              linarith)
        _ = (n : ℝ) * (2 * (|ξ - levyExponent Q α| + |ξ| + α)) := by
            simp [Nat.card_Icc, nsmul_eq_mul]
    let bound : ((Ω₀ × Ω) × ΩT) → ℝ := fun p ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      (levyExponent Q α * ∑ i ∈ Finset.Icc 1 n, fA i p + ξ + α * ∑ i ∈ Finset.Icc 1 n, fB i p)
    have hbound_int : Integrable bound ρ :=
      (((integrable_finsetSum _ fun i _ ↦ hfA_int i).const_mul _).add (integrable_const ξ)).add
        ((integrable_finsetSum _ fun i _ ↦ hfB_int i).const_mul α) |>.const_mul _
    have hpt : ∀ᵐ p ∂ρ, |W n p| ≤ bound p := hv₀_ae.mono fun p hp ↦ by
      dsimp only [W, bound]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
      exact mul_le_mul_of_nonneg_left (sum_gridMartingaleDiff_sub_martingaleDiff_le v₀ T (Q := Q)
        hξ.le hα.le hφ_pos.le hp (h.isLevyProcess.zero_apply p.1.2)
        (h.isLevyProcess.isCadlag p.1.2)) (Real.rpow_nonneg hn_pos.le _)
    have hle := integral_mono_ae hW_int hbound_int hpt
    have hA_sum : ∫ p, (∑ i ∈ Finset.Icc 1 n, fA i p) ∂ρ ≤ (n : ℝ) * (C_A * (Δ n / 2)) := by
      rw [integral_finsetSum _ fun i _ ↦ hfA_int i]
      calc ∑ i ∈ Finset.Icc 1 n, ∫ p, fA i p ∂ρ
          ≤ ∑ _i ∈ Finset.Icc 1 n, C_A * (Δ n / 2) := Finset.sum_le_sum fun i _ ↦
            integral_abs_exp_neg_gridWorkload_sub_poissonWorkload_le (P_T := P_T) hv₀_m h hv₀_law
              hmean hlt hT_m hΔ_pos hα.le i
        _ = (n : ℝ) * (C_A * (Δ n / 2)) := by simp [Nat.card_Icc, nsmul_eq_mul]
    have hB_sum : ∫ p, (∑ i ∈ Finset.Icc 1 n, fB i p) ∂ρ ≤
        (n : ℝ) * (C_B * (Δ n) ^ (1 - ε)) := by
      rw [integral_finsetSum _ fun i _ ↦ hfB_int i]
      calc ∑ i ∈ Finset.Icc 1 n, ∫ p, fB i p ∂ρ
          ≤ ∑ _i ∈ Finset.Icc 1 n, C_B * (Δ n) ^ (1 - ε) := Finset.sum_le_sum fun i _ ↦
            hB_bd hΔ_pos hΔ_le1 i
        _ = (n : ℝ) * (C_B * (Δ n) ^ (1 - ε)) := by simp [Nat.card_Icc, nsmul_eq_mul]
    have hbound_val : ∫ p, bound p ∂ρ = (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (levyExponent Q α * ∫ p, ∑ i ∈ Finset.Icc 1 n, fA i p ∂ρ + ξ +
          α * ∫ p, ∑ i ∈ Finset.Icc 1 n, fB i p ∂ρ) := by
      have hA_int : Integrable (fun p ↦ levyExponent Q α * ∑ i ∈ Finset.Icc 1 n, fA i p) ρ :=
        (integrable_finsetSum _ fun i _ ↦ hfA_int i).const_mul _
      have hB_int : Integrable (fun p ↦ α * ∑ i ∈ Finset.Icc 1 n, fB i p) ρ :=
        (integrable_finsetSum _ fun i _ ↦ hfB_int i).const_mul α
      have hAξ_int : Integrable (fun p ↦
          levyExponent Q α * ∑ i ∈ Finset.Icc 1 n, fA i p + ξ) ρ :=
        hA_int.add (integrable_const ξ)
      dsimp only [bound]
      rw [integral_const_mul, integral_add hAξ_int hB_int, integral_add hA_int
        (integrable_const ξ), integral_const_mul, integral_const_mul, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    have hp1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) * Δ n) = (n : ℝ) ^ (-(γ - 1 / 2)) := by
      dsimp only [Δ]
      calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) * (n : ℝ) ^ (-γ))
          = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-γ)) := by
            rw [Real.rpow_one]
        _ = (n : ℝ) ^ (-(1 / 2 : ℝ) + ((1 : ℝ) + -γ)) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ (-(γ - 1 / 2)) := by ring_nf
    have hp2 : (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) * (Δ n) ^ (1 - ε)) =
        (n : ℝ) ^ (-(γ * (1 - ε) - 1 / 2)) := by
      dsimp only [Δ]
      rw [← Real.rpow_mul hn_pos.le]
      calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) * (n : ℝ) ^ (-γ * (1 - ε)))
          = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-γ * (1 - ε))) := by
            rw [Real.rpow_one]
        _ = (n : ℝ) ^ (-(1 / 2 : ℝ) + ((1 : ℝ) + -γ * (1 - ε))) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ (-(γ * (1 - ε) - 1 / 2)) := by ring_nf
    have hrhs_le : ∫ p, bound p ∂ρ ≤ (levyExponent Q α * C_A / 2) * (n : ℝ) ^ (-(γ - 1 / 2)) +
        ξ * (n : ℝ) ^ (-(1 / 2 : ℝ)) + (α * C_B) * (n : ℝ) ^ (-(γ * (1 - ε) - 1 / 2)) := by
      rw [hbound_val]
      have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          (levyExponent Q α * ∫ p, ∑ i ∈ Finset.Icc 1 n, fA i p ∂ρ + ξ +
            α * ∫ p, ∑ i ∈ Finset.Icc 1 n, fB i p ∂ρ) ≤
          (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (levyExponent Q α * ((n : ℝ) * (C_A * (Δ n / 2))) + ξ +
              α * ((n : ℝ) * (C_B * (Δ n) ^ (1 - ε)))) := by
        gcongr
      refine h1.trans_eq ?_
      calc (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (levyExponent Q α * ((n : ℝ) * (C_A * (Δ n / 2))) + ξ +
              α * ((n : ℝ) * (C_B * (Δ n) ^ (1 - ε))))
          = (levyExponent Q α * C_A / 2) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) * Δ n)) +
              ξ * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
              (α * C_B) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) * (Δ n) ^ (1 - ε))) := by ring
        _ = (levyExponent Q α * C_A / 2) * (n : ℝ) ^ (-(γ - 1 / 2)) +
              ξ * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
              (α * C_B) * (n : ℝ) ^ (-(γ * (1 - ε) - 1 / 2)) := by rw [hp1, hp2]
    exact hle.trans hrhs_le
  have hW0 : ∀ ε' : ℝ, 0 < ε' → Tendsto (fun n ↦ ρ.real {p | ε' ≤ |W n p|}) atTop (𝓝 0) := by
    intro ε' hε'
    have ht1 : Tendsto (fun n : ℕ ↦ (levyExponent Q α * C_A / 2) * (n : ℝ) ^ (-(γ - 1 / 2)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using ((tendsto_rpow_neg_atTop
        (by linarith : 0 < γ - 1 / 2)).comp tendsto_natCast_atTop_atTop).const_mul
        (levyExponent Q α * C_A / 2)
    have ht2 : Tendsto (fun n : ℕ ↦ ξ * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using ((tendsto_rpow_neg_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).const_mul ξ
    have ht3 : Tendsto (fun n : ℕ ↦ (α * C_B) * (n : ℝ) ^ (-(γ * (1 - ε) - 1 / 2)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using ((tendsto_rpow_neg_atTop
        (by linarith : 0 < γ * (1 - ε) - 1 / 2)).comp tendsto_natCast_atTop_atTop).const_mul
        (α * C_B)
    have hRHS : Tendsto (fun n : ℕ ↦
        (ε')⁻¹ * ((levyExponent Q α * C_A / 2) * (n : ℝ) ^ (-(γ - 1 / 2)) +
          ξ * (n : ℝ) ^ (-(1 / 2 : ℝ)) + (α * C_B) * (n : ℝ) ^ (-(γ * (1 - ε) - 1 / 2))))
        atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using ((ht1.add ht2).add ht3).const_mul (ε')⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRHS
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (hW_int_bd.mono fun n hn ↦ ?_)
    have hW_abs_int : Integrable (fun p ↦ |W n p|) ρ := by
      refine Integrable.of_bound (continuous_abs.measurable.comp (hW_m n)).aestronglyMeasurable
        (|(n : ℝ) ^ (-(1 / 2 : ℝ))| * ((n : ℝ) * (2 * (|ξ - levyExponent Q α| + |ξ| + α))))
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      dsimp only [W]; rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
      calc ∑ i ∈ Finset.Icc 1 n,
            |gridMartingaleDiff v₀ J T Q (Δ n) ξ α i p - martingaleDiff v₀ J T Q ξ α i p|
          ≤ ∑ _i ∈ Finset.Icc 1 n, (2 * (|ξ - levyExponent Q α| + |ξ| + α)) :=
            Finset.sum_le_sum fun i _ ↦ (abs_sub _ _).trans (by
              have h1 := abs_gridMartingaleDiff_le v₀ T Q (Δ n) ξ hα.le i
                (h.isLevyProcess.isCadlag p.1.2)
              have h2 := abs_martingaleDiff_le v₀ T Q ξ hα.le i (h.isLevyProcess.isCadlag p.1.2)
              linarith)
        _ = (n : ℝ) * (2 * (|ξ - levyExponent Q α| + |ξ| + α)) := by
            simp [Nat.card_Icc, nsmul_eq_mul]
    have hmk := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (ae_of_all ρ fun _ ↦ abs_nonneg _) hW_abs_int ε'
    exact ((le_div_iff₀' hε').mpr hmk).trans (by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hε'.le))
  have hD0_prob : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ ρ.real {p | η ≤ |D₀ n p - c|})
      atTop (𝓝 0) := by
    intro η hη
    let fExp : ℝ → ℝ := fun v ↦ Real.exp (-α * max v 0)
    have hfExp_m : Measurable fExp := Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_id.max measurable_const))
    have hfExp_int : Integrable fExp (ProbabilityTheory.stationaryStorageLaw P J) :=
      Integrable.of_bound hfExp_m.aestronglyMeasurable 1 (ae_of_all _ fun v ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (le_max_right v 0))
    have hces := ae_tendsto_cesaro_poissonWorkload hv₀_m hv₀_nn h hmean hlt hind hT hξ hfExp_int
    have hI_exp : ∫ v, fExp v ∂ProbabilityTheory.stationaryStorageLaw P J = c := by
      have hstat_nn : ∀ᵐ v ∂ProbabilityTheory.stationaryStorageLaw P J, 0 ≤ v := by
        rw [ae_iff]
        exact measure_mono_null (fun _ hv ↦ not_le.mp hv)
          (ProbabilityTheory.stationaryStorageLaw_Iio_zero_eq_zero h.isLevyProcess)
      rw [integral_congr_ae (hstat_nn.mono fun v hv ↦
        show fExp v = Real.exp (-α * v) by simp only [fExp, max_eq_left hv])]
      simpa [c, levyExponent_apply] using
        h.integral_exp_neg_stationaryStorageLaw_of_pos hmean hlt hα
    have hD0_ae : ∀ᵐ p ∂ρ, Tendsto (fun n ↦ D₀ n p) atTop (𝓝 c) := by
      filter_upwards [hces] with p hp
      rw [← hI_exp]
      refine hp.congr fun n ↦ congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp [fExp, max_eq_left (poissonWorkload_nonneg v₀ T i (h.isLevyProcess.isCadlag p.1.2))]
    have hm := MeasureTheory.tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (hD₀_m n).aestronglyMeasurable) hD0_ae
    simpa [Real.norm_eq_abs] using
      (MeasureTheory.tendstoInMeasure_iff_measureReal_norm.mp hm) η hη
  have hDD0_prob : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ ρ.real {p | η ≤ |D n p - D₀ n p|})
      atTop (𝓝 0) := by
    intro η hη
    have hRHS : Tendsto (fun n : ℕ ↦ η⁻¹ * (C_A / 2 * (n : ℝ) ^ (-γ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using (((tendsto_rpow_neg_atTop hγ0).comp
        tendsto_natCast_atTop_atTop).const_mul (C_A / 2)).const_mul η⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRHS
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hΔ_pos : 0 < Δ n := Real.rpow_pos_of_pos hn_pos _
    have hdiff_int : Integrable (fun p ↦ |D n p - D₀ n p|) ρ :=
      Integrable.of_bound (continuous_abs.measurable.comp
        ((hD_m n).sub (hD₀_m n))).aestronglyMeasurable 2 (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        have hbd (W_fn : ℕ → ((Ω₀ × Ω) × ΩT) → ℝ) (hnn : ∀ i, 0 ≤ W_fn i p) :
            |(n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * W_fn i p)| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
          refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr hn_pos.le)).trans ?_
          have hs : ∑ i ∈ Finset.Icc 1 n, |Real.exp (-α * W_fn i p)| ≤ (n : ℝ) := by
            calc ∑ i ∈ Finset.Icc 1 n, |Real.exp (-α * W_fn i p)|
                ≤ ∑ _i ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
                  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (hnn i)
              _ = (n : ℝ) := by simp [Nat.card_Icc]
          calc (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, |Real.exp (-α * W_fn i p)|
              ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn_pos.le)
            _ = 1 := inv_mul_cancel₀ hn_pos.ne'
        dsimp only [D, D₀]
        exact ((abs_sub _ _).trans (add_le_add
          (hbd (fun i q ↦ gridWorkload v₀ J T (Δ n) i q)
            fun i ↦ gridWorkload_nonneg v₀ T (Δ n) i (h.isLevyProcess.isCadlag p.1.2))
          (hbd (fun i q ↦ poissonWorkload v₀ J T i q)
            fun i ↦ poissonWorkload_nonneg v₀ T i (h.isLevyProcess.isCadlag p.1.2)))).trans_eq
          (by norm_num))
    let fA (i : ℕ) (p : (Ω₀ × Ω) × ΩT) : ℝ :=
      |Real.exp (-α * gridWorkload v₀ J T (Δ n) i p) -
        Real.exp (-α * poissonWorkload v₀ J T i p)|
    have hfA_m (i : ℕ) : Measurable (fA i) := continuous_abs.measurable.comp
      ((Real.continuous_exp.measurable.comp (measurable_const.mul
        (measurable_gridWorkload h.isLevyProcess hv₀_m hT_m (Δ n) i))).sub
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          (measurable_poissonWorkload h.isLevyProcess hv₀_m hT_m i))))
    have hfA_int (i : ℕ) : Integrable (fA i) ρ :=
      Integrable.of_bound (hfA_m i).aestronglyMeasurable 2 (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        have h1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le)
          (gridWorkload_nonneg v₀ T (Δ n) i (h.isLevyProcess.isCadlag p.1.2)))
        have h2 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le)
          (poissonWorkload_nonneg v₀ T i (h.isLevyProcess.isCadlag p.1.2)))
        exact (abs_sub _ _).trans (by
          linarith [abs_of_pos (Real.exp_pos (-α * gridWorkload v₀ J T (Δ n) i p)),
            abs_of_pos (Real.exp_pos (-α * poissonWorkload v₀ J T i p))]))
    have hpt (p : (Ω₀ × Ω) × ΩT) :
        |D n p - D₀ n p| ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, fA i p := by
      dsimp only [D, D₀, fA]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (inv_nonneg.mpr hn_pos.le)
    have hint_le : ∫ p, |D n p - D₀ n p| ∂ρ ≤ C_A / 2 * (n : ℝ) ^ (-γ) := by
      calc ∫ p, |D n p - D₀ n p| ∂ρ
          ≤ ∫ p, (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, fA i p ∂ρ :=
            integral_mono hdiff_int ((integrable_finsetSum _ fun i _ ↦ hfA_int i).const_mul _)
              hpt
        _ = (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, ∫ p, fA i p ∂ρ := by
            rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hfA_int i]
        _ ≤ (n : ℝ)⁻¹ * ∑ _i ∈ Finset.Icc 1 n, C_A * (Δ n / 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              integral_abs_exp_neg_gridWorkload_sub_poissonWorkload_le (P_T := P_T) hv₀_m h hv₀_law
                hmean hlt hT_m hΔ_pos hα.le i) (inv_nonneg.mpr hn_pos.le)
        _ = C_A / 2 * (n : ℝ) ^ (-γ) := by
            simp only [Nat.card_Icc, Nat.add_sub_cancel, Finset.sum_const, nsmul_eq_mul, Δ]
            field_simp [hn_pos.ne']
    have hmk := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (ae_of_all ρ fun _ ↦ abs_nonneg _) hdiff_int η
    exact ((le_div_iff₀' hη).mpr hmk).trans (by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hη.le))
  have hDc : ∀ ε' : ℝ, 0 < ε' → Tendsto (fun n ↦ ρ.real {p | ε' ≤ |D n p - c|}) atTop (𝓝 0) := by
    intro ε' hε'
    have hsum : Tendsto (fun n ↦ ρ.real {p | ε' / 2 ≤ |D n p - D₀ n p|} +
        ρ.real {p | ε' / 2 ≤ |D₀ n p - c|}) atTop (𝓝 0) := by
      simpa only [add_zero] using
        (hDD0_prob (ε' / 2) (half_pos hε')).add (hD0_prob (ε' / 2) (half_pos hε'))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    have hsub : {p | ε' ≤ |D n p - c|} ⊆
        {p | ε' / 2 ≤ |D n p - D₀ n p|} ∪ {p | ε' / 2 ≤ |D₀ n p - c|} := fun p hp ↦ by
      by_contra hmem
      have h1 : |D n p - D₀ n p| < ε' / 2 := not_le.mp fun hle ↦ hmem (Or.inl hle)
      have h2 : |D₀ n p - c| < ε' / 2 := not_le.mp fun hle ↦ hmem (Or.inr hle)
      have htri : |D n p - c| ≤ |D n p - D₀ n p| + |D₀ n p - c| := abs_sub_le _ _ _
      linarith [show ε' ≤ |D n p - c| from hp]
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hXW_clt : MeasureTheory.TendstoInDistribution (fun n p ↦ X n p + W n p) atTop (id : ℝ → ℝ)
      (fun _ ↦ ρ) P_num := by
    refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hX_clt
      (fun n ↦ (hX_clt.forall_aemeasurable n).add (hW_m n).aemeasurable) fun ε' hε' ↦ ?_
    refine (hW0 ε' hε').congr fun n ↦ congrArg (ρ.real ·) (ext fun p ↦ ?_)
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Real.dist_eq]
    dsimp only [X]
    rw [add_sub_cancel_left]
  have hdiv := hXW_clt.div_of_tendsto_measure_abs_sub_ge hc (fun n ↦ (hD_m n).aemeasurable) hDc
  have hv_eq : v_num / ⟨c ^ 2, sq_nonneg c⟩ =
      ⟨asympVar Q ξ α, asympVar_nonneg h.2.1 hmean hlt hξ.le α⟩ :=
    Subtype.ext (by change (asympVar Q ξ α * c ^ 2) / c ^ 2 = asympVar Q ξ α; field_simp [hc])
  have hYc : ProbabilityTheory.HasLaw (fun ω' : ℝ ↦ ω' / c)
      (ProbabilityTheory.gaussianReal 0 ⟨asympVar Q ξ α,
        asympVar_nonneg h.2.1 hmean hlt hξ.le α⟩) P_num :=
    (congrArg₂ ProbabilityTheory.gaussianReal (zero_div c) hv_eq) ▸
      ProbabilityTheory.gaussianReal_div_const hZ c
  have hratio : MeasureTheory.TendstoInDistribution (fun n p ↦ (X n p + W n p) / D n p)
      atTop Y (fun _ ↦ ρ) P' := by
    refine ⟨hdiv.forall_aemeasurable, hY.aemeasurable, ?_⟩
    have hlim_eq : (⟨P_num.map (fun ω' : ℝ ↦ ω' / c), inferInstance⟩ :
          MeasureTheory.ProbabilityMeasure ℝ) =
        ⟨P'.map Y, inferInstance⟩ :=
      MeasureTheory.ProbabilityMeasure.toMeasure_injective (hYc.map_eq.trans hY.map_eq.symm)
    exact hlim_eq ▸ hdiv.tendsto
  refine hratio.congr (fun n ↦ ae_of_all _ fun p ↦ ?_) .rfl
  rcases n with _ | m
  · simp [X, W, D]
  · have hsum_add : X (m + 1) p + W (m + 1) p = (↑(m + 1) : ℝ) ^ (-(1 / 2 : ℝ)) *
        ∑ i ∈ Finset.Icc 1 (m + 1), gridMartingaleDiff v₀ J T Q (Δ (m + 1)) ξ α i p := by
      dsimp only [X, W]
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine congrArg ((↑(m + 1) : ℝ) ^ (-(1 / 2 : ℝ)) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      ring
    rw [hsum_add]
    exact (sqrt_mul_gridEstimator_sub_eq v₀ J T Q (Δ (m + 1)) ξ α (Nat.succ_pos m) p).symm

/-- Degenerate `α = 0` boundary case of Theorem `\ref{t:clt}`: since `φ̂_n^Δ(0) = φ(0) = 0`,
`√n (gridEstimator v₀ J T Δ ξ 0 n - levyExponent Q 0)` vanishes identically and converges in
distribution to `N(0, 0) = δ_0`. -/
theorem clt_gridEstimator_zero {Ω₀ Ω ΩT Ω' : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [MeasurableSpace ΩT] [MeasurableSpace Ω'] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {P : Measure Ω} [IsProbabilityMeasure P] {P_T : Measure ΩT}
    [IsProbabilityMeasure P_T] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (v₀ : Ω₀ → ℝ) (J : ℝ → Ω → ℝ) (Q : Measure ℝ) (Δ : ℕ → ℝ) (T : ℕ → ΩT → ℝ) (ξ : ℝ)
    {Y : Ω' → ℝ} (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 0) P') :
    MeasureTheory.TendstoInDistribution (fun (n : ℕ) p ↦
        Real.sqrt (n : ℝ) * (gridEstimator v₀ J T (Δ n) ξ 0 n p - levyExponent Q 0))
      atTop Y (fun _ ↦ (P₀.prod P).prod P_T) P' := by
  let ρ := (P₀.prod P).prod P_T
  have hzero : (fun (n : ℕ) (p : (Ω₀ × Ω) × ΩT) ↦
      Real.sqrt (n : ℝ) * (gridEstimator v₀ J T (Δ n) ξ 0 n p - levyExponent Q 0)) =
      fun _ _ ↦ (0 : ℝ) := by
    ext n p; simp [gridEstimator_zero_alpha]
  rw [hzero]
  refine MeasureTheory.tendstoInDistribution_of_identDistrib 0
    (fun _ ↦ ProbabilityTheory.IdentDistrib.refl aemeasurable_const)
    ⟨aemeasurable_const, hY.aemeasurable, ?_⟩
  rw [Measure.map_const, measure_univ, one_smul, hY.map_eq, ProbabilityTheory.gaussianReal_zero_var]

end CentralLimitTheorem

/-! ### Canonical Non-Vacuity Witness -/

section Witnesses

/-- **Joint non-vacuity witness** for Theorem `\ref{t:clt}` on the subcritical gamma storage
system `gammaProcess 1 (1 / 2)` (`β = 0 < 1 / 4`, `γ = 3 / 4 ∈ (1 / 2, 1)`), with stationary
initial law `v₀ = id ~ stationaryStorageLaw P J`, probing rate `ξ = 1`, and `α = 1`. -/
theorem clt_gamma_witness :
    let Q := ProbabilityTheory.gammaLevyMeasure 1 (1 / 2)
    let J := ProbabilityTheory.gammaProcess 1 (1 / 2)
    let P := ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw
    let P₀ : Measure ℝ := ProbabilityTheory.stationaryStorageLaw P J
    let v₀ : ℝ → ℝ := id
    let P_T : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1)
    let T : ℕ → (ℕ → ℝ) → ℝ := fun j ω_T ↦ ω_T j
    let hmean := ProbabilityTheory.integrableOn_id_gammaLevyMeasure
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    let hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1 := by
      rw [show Q = ProbabilityTheory.gammaLevyMeasure 1 (1 / 2) from rfl,
        ProbabilityTheory.integral_Ioi_id_gammaLevyMeasure one_pos (by norm_num)]
      norm_num
    let hlaw : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q := by
      simpa [Q, J, P] using ProbabilityTheory.hasZeroDriftSubordinatorLaw_gammaProcess
        (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    let σ_sq : ℝ≥0 := ⟨asympVar Q 1 1, asympVar_nonneg hlaw.2.1 hmean hlt zero_le_one 1⟩
    let _hP : IsProbabilityMeasure P := hlaw.isLevyProcess.isProbabilityMeasure
    let _hP₀ : IsProbabilityMeasure P₀ :=
      hlaw.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
    let _hExp : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
    ProbabilityTheory.blumenthalGetoorIndex Q = 0 ∧
      levyExponent Q 1 = 1 - Real.log (3 / 2) ∧
      MeasureTheory.TendstoInDistribution (fun (n : ℕ) p ↦
          Real.sqrt (n : ℝ) * (gridEstimator v₀ J T ((n : ℝ) ^ (-(3 / 4 : ℝ))) 1 1 n p -
            levyExponent Q 1))
        atTop (id : ℝ → ℝ) (fun _ ↦ (P₀.prod P).prod P_T)
          (ProbabilityTheory.gaussianReal 0 σ_sq) := by
  intro Q J P P₀ v₀ P_T T hmean hlt hlaw σ_sq
  have : IsProbabilityMeasure P := hlaw.isLevyProcess.isProbabilityMeasure
  have : IsProbabilityMeasure P₀ := hlaw.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure P_T := inferInstance
  have hβ0 : ProbabilityTheory.blumenthalGetoorIndex Q = 0 :=
    ProbabilityTheory.blumenthalGetoorIndex_gammaLevyMeasure one_pos (by norm_num)
  have hβ : ProbabilityTheory.blumenthalGetoorIndex Q < 1 / 4 := by rw [hβ0]; norm_num
  have hγ : (3 / 4 : ℝ) ∈ Set.Ioo
      (1 / (2 - 2 * Real.sqrt (ProbabilityTheory.blumenthalGetoorIndex Q))) 1 := by
    rw [hβ0, Real.sqrt_zero]; constructor <;> norm_num
  have hv₀_law : ProbabilityTheory.HasLaw v₀ (ProbabilityTheory.stationaryStorageLaw P J) P₀ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hind : ProbabilityTheory.iIndepFun T P_T :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
  have hT_m : ∀ j, Measurable (T j) := fun j ↦ measurable_pi_apply j
  have hT : ∀ j, ProbabilityTheory.HasLaw (T j) (ProbabilityTheory.expMeasure 1) P_T :=
    fun j ↦ (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1) j).hasLaw
  have hY : ProbabilityTheory.HasLaw (id : ℝ → ℝ) (ProbabilityTheory.gaussianReal 0 σ_sq)
      (ProbabilityTheory.gaussianReal 0 σ_sq) := ⟨aemeasurable_id, Measure.map_id⟩
  have hφ1 : levyExponent Q 1 = 1 - Real.log (3 / 2) := by
    rw [levyExponent_apply, ProbabilityTheory.subordinatorStorageExponent_def,
      ProbabilityTheory.integral_Ioi_one_sub_exp_gammaLevyMeasure one_pos (by norm_num) zero_le_one]
    norm_num
  exact ⟨hβ0, hφ1, clt_gridEstimator measurable_id hlaw hv₀_law hmean hlt hβ hγ hind hT_m hT
    one_pos one_pos hY⟩

end Witnesses

end Papers.arxiv_2205_09980
