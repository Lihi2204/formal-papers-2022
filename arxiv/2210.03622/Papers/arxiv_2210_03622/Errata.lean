/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Lambardi di San Miniato,
   "Bias-reduced estimation of mean absolute deviation around the median", arXiv:2210.03622
   (v1), https://arxiv.org/abs/2210.03622, DOI: https://doi.org/10.2139/ssrn.4308385. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2210_03622.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Repairable Errata in Section 2 of arXiv:2210.03622v1

This module formalizes two repairable discrepancies in Section 2 of Michele Lambardi di San
Miniato, *"Bias-reduced estimation of mean absolute deviation around the median"*
(`arXiv:2210.03622v1`), providing both counterexamples on genuine probability spaces and the
corresponding sharp repaired theorems under standard Lean axioms:

1. **Missing scale factor in the variance of the oracle MAD estimator**: the unscaled oracle
   estimator $\bar{\gamma}_n$ has variance $\gamma^2 v / n$ rather than $v / n$, while the
   rescaled estimator $\bar{\gamma}_n / \gamma$ has variance $v / n$.
2. **Interchange of expectation and $o_p(n^\alpha)$**: convergence in probability of
   $X_n / n^\alpha \to 0$ with finite expectations does not by itself imply
   $\mathbb{E}[X_n] = o(n^\alpha)$, whereas adding uniform integrability of
   $\{X_n / n^\alpha\}$ yields $\mathbb{E}[X_n] = o(n^\alpha)$ by Vitali convergence.

## Main declarations

- `Papers.«arxiv-2210.03622».variance_oracleMad_eq`: exact variance $\gamma^2 v / n$ of the
  oracle MAD estimator $\bar{\gamma}_n$.
- `Papers.«arxiv-2210.03622».variance_oracleMad_div_gamma_eq`: exact variance $v / n$ of the
  rescaled oracle estimator $\bar{\gamma}_n / \gamma$.
- `Papers.«arxiv-2210.03622».counterexample_variance_oracleMad_eq_v_div_n`: explicit counterexample
  with i.i.d. standard Laplace errors and $\gamma = 2$ disproving $\mathbb{V}(\bar{\gamma}_n) =
  v / n$.
- `Papers.«arxiv-2210.03622».counterexample_expectation_isLittleOInProb`: explicit counterexample
  disproving $\mathbb{E}[o_p(n^\alpha)] = o(n^\alpha)$ without uniform integrability.
- `Papers.«arxiv-2210.03622».isLittleOReal_integral_of_isLittleOInProb_of_unifIntegrable` and
  `Papers.«arxiv-2210.03622».isLittleOReal_integral_of_isLittleOInProb_of_uniformIntegrable`:
  sharp Vitali convergence theorems yielding $\mathbb{E}[X_n] = o(n^\alpha)$.
-/

public section

namespace Papers.arxiv_2210_03622

open scoped Real InnerProductSpace NNReal ENNReal Topology
open Filter MeasureTheory ProbabilityTheory

/-! ### Erratum 1: exact variance of the oracle MAD estimator -/

/-- Exact variance of the oracle MAD estimator under independent, identically distributed errors
with finite second moment: `Var(γ̄_n) = γ² · Var(|ε_0|) / n`. -/
theorem variance_oracleMad_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} (hn : n ≠ 0)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p))
    {γ : ℝ} (hγ : 0 ≤ γ) {ε : ℕ → Ω → ℝ}
    (hindep : iIndepFun ε P)
    (hident : ∀ i < n, IdentDistrib (ε i) (ε 0) P P)
    (hmem : MemLp (fun ω ↦ |ε 0 ω|) 2 P) :
    variance (oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β) P =
      γ ^ 2 * variance (fun ω ↦ |ε 0 ω|) P / (n : ℝ) := by
  have hfun : oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β =
      fun ω ↦ (γ * (n : ℝ)⁻¹) * ∑ i ∈ Finset.range n, |ε i ω| := by
    ext ω
    rw [oracleMad_eq_linearModel n x β hγ ε ω, mul_assoc]
  have hindep_abs : iIndepFun (fun i ω ↦ |ε i ω|) P :=
    hindep.comp (fun _ ↦ abs) (fun _ ↦ continuous_abs.measurable)
  have hident_abs : ∀ i ∈ Finset.range n,
      IdentDistrib (fun ω ↦ |ε i ω|) (fun ω ↦ |ε 0 ω|) P P :=
    fun i hi ↦ (hident i (Finset.mem_range.mp hi)).comp continuous_abs.measurable
  have hmem_abs : ∀ i ∈ Finset.range n, MemLp (fun ω ↦ |ε i ω|) 2 P :=
    fun i hi ↦ (hident_abs i hi).memLp_iff.mpr hmem
  have hsum_var : variance (fun ω ↦ ∑ i ∈ Finset.range n, |ε i ω|) P =
      ∑ i ∈ Finset.range n, variance (fun ω ↦ |ε i ω|) P := by
    have h := IndepFun.variance_sum (s := Finset.range n) (X := fun i ω ↦ |ε i ω|) (μ := P)
      hmem_abs (fun i _ j _ hij ↦ hindep_abs.indepFun hij)
    have hsum_fun : (∑ i ∈ Finset.range n, fun ω ↦ |ε i ω|) =
        fun ω ↦ ∑ i ∈ Finset.range n, |ε i ω| := by
      ext ω; simp [Finset.sum_apply]
    rwa [hsum_fun] at h
  have hsum_eq : ∑ i ∈ Finset.range n, variance (fun ω ↦ |ε i ω|) P =
      (n : ℝ) * variance (fun ω ↦ |ε 0 ω|) P := by
    calc
      ∑ i ∈ Finset.range n, variance (fun ω ↦ |ε i ω|) P
        = ∑ _i ∈ Finset.range n, variance (fun ω ↦ |ε 0 ω|) P :=
          Finset.sum_congr rfl fun i hi ↦ (hident_abs i hi).variance_eq
      _ = (n : ℝ) * variance (fun ω ↦ |ε 0 ω|) P := by simp
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [hfun, variance_const_mul, hsum_var, hsum_eq]
  field_simp [hn']

/-- Exact variance of the scale-normalized oracle MAD estimator `γ̄_n / γ`:
for `γ > 0`, `Var(γ̄_n / γ) = Var(|ε_0|) / n`. -/
theorem variance_oracleMad_div_gamma_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} (hn : n ≠ 0)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p))
    {γ : ℝ} (hγ : 0 < γ) {ε : ℕ → Ω → ℝ}
    (hindep : iIndepFun ε P)
    (hident : ∀ i < n, IdentDistrib (ε i) (ε 0) P P)
    (hmem : MemLp (fun ω ↦ |ε 0 ω|) 2 P) :
    variance (fun ω ↦ oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω / γ) P =
      variance (fun ω ↦ |ε 0 ω|) P / (n : ℝ) := by
  have hfun : (fun ω ↦ oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω / γ) =
      fun ω ↦ γ⁻¹ * oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω := by
    ext ω; rw [div_eq_inv_mul]
  rw [hfun, variance_const_mul, variance_oracleMad_eq hn x β hγ.le hindep hident hmem]
  field_simp [hγ.ne']

/-- Counterexample showing that `Var(γ̄_n) = Var(|ε_0|) / n` fails in general under all model
assumptions: with i.i.d. `Laplace(0, 1)` errors, `p = 2`, `n = 1`, and `γ = 2`, the true variance
of `γ̄_1` is `4`, whereas `Var(|ε_0|) / 1 = 1`. -/
theorem counterexample_variance_oracleMad_eq_v_div_n :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (p n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p))
      (γ : ℝ) (ε : ℕ → Ω → ℝ),
      p = 2 ∧ n = 1 ∧ 0 < γ ∧
      (∀ i, x i ≠ 0) ∧ β ≠ 0 ∧
      iIndepFun ε P ∧
      (∀ i, IdentDistrib (ε i) (ε 0) P P) ∧
      (∀ i, HasLaw (ε i) (TauCeti.Probability.laplaceMeasure 0 1) P) ∧
      (∀ i, P.real {ω | ε i ω ≤ 0} = 1 / 2) ∧
      (∀ i, ∫ ω, |ε i ω| ∂P = 1) ∧
      MemLp (fun ω ↦ |ε 0 ω|) 2 P ∧
      variance (oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β) P ≠
        variance (fun ω ↦ |ε 0 ω|) P / (n : ℝ) := by
  let μ : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 1
  have hμ_prob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let ε : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hmp : ∀ i, MeasurePreserving (ε i) P μ :=
    fun i ↦ ⟨measurable_pi_apply i, Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) i⟩
  have hlaw : ∀ i, HasLaw (ε i) μ P := fun i ↦ (hmp i).hasLaw
  have hindep : iIndepFun ε P := iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)
  have hident : ∀ i, IdentDistrib (ε i) (ε 0) P P := fun i ↦
    { aemeasurable_fst := (measurable_pi_apply i).aemeasurable
      aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
      map_eq := by rw [(hmp i).map_eq, (hmp 0).map_eq] }
  have hlap := laplace_mad_error_properties
  have hmed : ∀ i, P.real {ω | ε i ω ≤ 0} = 1 / 2 := by
    intro i
    have hpre : {ω : ℕ → ℝ | ε i ω ≤ 0} = ε i ⁻¹' Set.Iic 0 := rfl
    rw [hpre, (hmp i).measureReal_preimage measurableSet_Iic.nullMeasurableSet]
    exact hlap.1
  have habs : ∀ i, ∫ ω, |ε i ω| ∂P = 1 := by
    intro i
    have h1 : ∫ ω, |ε i ω| ∂P = ∫ x, |x| ∂(P.map (ε i)) :=
      (integral_map (μ := P) (φ := ε i) (measurable_pi_apply i).aemeasurable
        continuous_abs.aestronglyMeasurable).symm
    rw [h1, (hmp i).map_eq]
    exact hlap.2.1
  have hmem_μ : MemLp (fun x : ℝ ↦ |x|) 2 μ := by
    rw [memLp_two_iff_integrable_sq continuous_abs.aestronglyMeasurable]
    simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1) 0 2
  have hmem : MemLp (fun ω ↦ |ε 0 ω|) 2 P :=
    hmem_μ.comp_measurePreserving (hmp 0)
  have hvar0 : variance (fun ω ↦ |ε 0 ω|) P = 1 := by
    have h1 : variance (fun ω ↦ |ε 0 ω|) P = variance (fun x : ℝ ↦ |x|) (P.map (ε 0)) :=
      (variance_map continuous_abs.aemeasurable (measurable_pi_apply 0).aemeasurable).symm
    rw [h1, (hmp 0).map_eq]
    exact hlap.2.2.2
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 : e₀ 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := by rw [h]
    simp [e₀] at h0
  refine ⟨ℕ → ℝ, inferInstance, P, hP_prob, 2, 1, fun _ ↦ e₀, e₀, 2, ε,
    rfl, rfl, by norm_num, fun _ ↦ he₀_ne, he₀_ne,
    hindep, hident, hlaw, hmed, habs, hmem, ?_⟩
  rw [variance_oracleMad_eq one_ne_zero (fun _ ↦ e₀) e₀ (by norm_num) hindep
    (fun i _ ↦ hident i) hmem, hvar0]
  norm_num

/-! ### Erratum 2: expectation of `o_p(n^α)` and Vitali convergence -/

/-- Counterexample showing that `X_n = o_p(n^α)` with finite expectations `E|X_n| < ∞` does not
imply `E[X_n] = o(n^α)` without uniform integrability. -/
theorem counterexample_expectation_isLittleOInProb (α : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      (∀ n, Measurable (X n)) ∧
      (∀ n, Integrable (X n) P) ∧
      IsLittleOInProb P α X ∧
      ¬ IsLittleOReal α (fun n ↦ ∫ ω, X n ω ∂P) := by
  let P : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp [P, Real.volume_Ioc]
  let X : ℕ → ℝ → ℝ := fun n ω ↦
    if n = 0 then 0
    else (n : ℝ) ^ α * (n : ℝ) * (Set.Ioc (0 : ℝ) (n : ℝ)⁻¹).indicator (fun _ ↦ (1 : ℝ)) ω
  have hP_Ioc : ∀ n : ℕ, 1 ≤ n → P.real (Set.Ioc (0 : ℝ) (n : ℝ)⁻¹) = (n : ℝ)⁻¹ := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    have hsub : Set.Ioc (0 : ℝ) (n : ℝ)⁻¹ ⊆ Set.Ioc (0 : ℝ) 1 :=
      Set.Ioc_subset_Ioc_right hinv_le
    rw [Measure.real, Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (inv_nonneg.mpr hn_pos.le)]
  have hmeas : ∀ n, Measurable (X n) := by
    intro n
    dsimp only [X]
    split_ifs
    · exact measurable_const
    · exact (measurable_const.indicator measurableSet_Ioc).const_mul _
  have hint : ∀ n, Integrable (X n) P := by
    intro n
    dsimp only [X]
    split_ifs
    · exact integrable_zero _ _ _
    · exact ((integrable_const (1 : ℝ)).indicator measurableSet_Ioc).const_mul _
  have ho_p : IsLittleOInProb P α X := by
    rw [isLittleOInProb_def]
    intro ε hε
    have htend_inv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htend_inv
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
    have hsub : {ω : ℝ | ε < |X n ω / (n : ℝ) ^ α|} ⊆ Set.Ioc (0 : ℝ) (n : ℝ)⁻¹ := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_ofPred_eq, X, hn_ne, ↓reduceIte, Set.indicator_of_notMem hnot,
        mul_zero, zero_div, abs_zero] at hω
      linarith
    calc
      P.real {ω : ℝ | ε < |X n ω / (n : ℝ) ^ α|}
        ≤ P.real (Set.Ioc (0 : ℝ) (n : ℝ)⁻¹) := measureReal_mono hsub
      _ = (n : ℝ)⁻¹ := hP_Ioc n hn
  have hnot_o : ¬ IsLittleOReal α (fun n ↦ ∫ ω, X n ω ∂P) := by
    rw [isLittleOReal_def]
    intro ho
    have hval : ∀ᶠ n : ℕ in atTop, (∫ ω, X n ω ∂P) / (n : ℝ) ^ α = 1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hrpow_ne : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn_pos α).ne'
      have hX_eq : X n = fun ω ↦
          (n : ℝ) ^ α * (n : ℝ) * (Set.Ioc (0 : ℝ) (n : ℝ)⁻¹).indicator (fun _ ↦ (1 : ℝ)) ω := by
        ext ω; simp [X, hn_ne]
      rw [hX_eq, integral_const_mul, integral_indicator_const _ measurableSet_Ioc, smul_eq_mul,
        mul_one, hP_Ioc n hn, mul_assoc, mul_inv_cancel₀ hn_pos.ne', mul_one, div_self hrpow_ne]
    have htend1 : Tendsto (fun n : ℕ ↦ (∫ ω, X n ω ∂P) / (n : ℝ) ^ α) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (hval.mono fun _ h ↦ h.symm)
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique ho htend1
    norm_num at h01
  exact ⟨ℝ, inferInstance, P, hP_prob, X, hmeas, hint, ho_p, hnot_o⟩

private theorem isLittleOReal_integral_of_isLittleOInProb_aux
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, AEStronglyMeasurable (fun ω ↦ X n ω / (n : ℝ) ^ α) P)
    (hX : IsLittleOInProb P α X)
    (hUI : UnifIntegrable (fun n ω ↦ X n ω / (n : ℝ) ^ α) 1 P) :
    IsLittleOReal α (fun n ↦ ∫ ω, X n ω ∂P) := by
  let f : ℕ → Ω → ℝ := fun n ω ↦ X n ω / (n : ℝ) ^ α
  have htend_m : TendstoInMeasure P f atTop (0 : Ω → ℝ) :=
    isLittleOInProb_iff_tendstoInMeasure.mp hX
  have hLp : Tendsto (fun n : ℕ ↦ eLpNorm (f n - (0 : Ω → ℝ)) 1 P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top hmeas
      (MemLp.zero) hUI htend_m
  simp only [sub_zero] at hLp
  have htoReal : Tendsto (fun n : ℕ ↦ (eLpNorm (f n) 1 P).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hLp
    simpa [Function.comp_def, ENNReal.toReal_zero] using h
  rw [isLittleOReal_def]
  refine squeeze_zero_norm (fun n ↦ ?_) htoReal
  rw [← integral_div]
  change ‖∫ ω, f n ω ∂P‖ ≤ (eLpNorm (f n) 1 P).toReal
  by_cases hint : Integrable (f n) P
  · calc
      ‖∫ ω, f n ω ∂P‖
        ≤ ∫ ω, ‖f n ω‖ ∂P := norm_integral_le_integral_norm _
      _ = (∫⁻ ω, ‖f n ω‖ₑ ∂P).toReal := by
          rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hmeas n).norm]
          congr 1; exact lintegral_congr fun ω ↦ ofReal_norm (f n ω)
      _ = (eLpNorm (f n) 1 P).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm]; exact hmeas n
  · rw [integral_undef hint, norm_zero]
    exact ENNReal.toReal_nonneg

/-- Vitali convergence repair for `E[o_p(n^α)] = o(n^α)`: if `X_n = o_p(n^α)`, each `X_n` is
a.e. strongly measurable, and `{X_n / n^α}` is uniformly integrable in `L^1`, then
`E[X_n] = o(n^α)`. -/
theorem isLittleOReal_integral_of_isLittleOInProb_of_unifIntegrable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, AEStronglyMeasurable (X n) P)
    (hX : IsLittleOInProb P α X)
    (hUI : UnifIntegrable (fun n ω ↦ X n ω / (n : ℝ) ^ α) 1 P) :
    IsLittleOReal α (fun n ↦ ∫ ω, X n ω ∂P) :=
  isLittleOReal_integral_of_isLittleOInProb_aux
    (fun n ↦ by
      simpa only [div_eq_mul_inv] using (hmeas n).mul_const ((n : ℝ) ^ α)⁻¹) hX hUI

/-- Convenience corollary of `isLittleOReal_integral_of_isLittleOInProb_of_unifIntegrable` taking
Mathlib's bundled `UniformIntegrable` hypothesis. -/
theorem isLittleOReal_integral_of_isLittleOInProb_of_uniformIntegrable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsLittleOInProb P α X)
    (hUI : UniformIntegrable (fun n ω ↦ X n ω / (n : ℝ) ^ α) 1 P) :
    IsLittleOReal α (fun n ↦ ∫ ω, X n ω ∂P) :=
  isLittleOReal_integral_of_isLittleOInProb_aux hUI.aestronglyMeasurable hX hUI.unifIntegrable

end Papers.arxiv_2210_03622
