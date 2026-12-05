module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenting Liu, Jinlong Lei, Peng Yi, Yiguang
   Hong, "No-regret learning for repeated non-cooperative games with lossy bandits",
   arXiv:2205.06968 (v1), https://arxiv.org/abs/2205.06968. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.BoundedLil
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Empirical Update-Count Step-Size Concentration

This module formalizes almost-sure concentration and Mean Value Theorem deviation bounds for
empirical update-count step-sizes `1 / (∑_{t=1}^k I_i^t) ^ q` and pre-step update counts under
independent Bernoulli feedback indicators in repeated games with lossy bandit feedback, proved
under standard Lean axioms via the bounded law of the iterated logarithm.
-/

public section

namespace Papers.arxiv_2205_06968

open Filter MeasureTheory
open ProbabilityTheory (iIndepFun)
open scoped Topology

/-! ### Empirical Update-Count Step-Size Concentration (Lemma 8) -/

/-- Cumulative empirical update count `Γ_i^k(ω) = ∑_{t=1}^k I_i^t(ω)` of player `i` up to round
`k`. -/
noncomputable def updateCount {N : ℕ} {Ω : Type*}
    (I_seq : Fin N → ℕ → Ω → ℝ) (i : Fin N) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ Finset.Icc 1 k, I_seq i t ω

/-- Unapplied definitional unfolding of `updateCount`. -/
theorem updateCount_def {N : ℕ} {Ω : Type*} (I_seq : Fin N → ℕ → Ω → ℝ) :
    updateCount I_seq = fun i k ω ↦ ∑ t ∈ Finset.Icc 1 k, I_seq i t ω := by
  rfl

/-- Pointwise evaluation of `updateCount`. -/
@[simp, grind =]
theorem updateCount_apply {N : ℕ} {Ω : Type*}
    (I_seq : Fin N → ℕ → Ω → ℝ) (i : Fin N) (k : ℕ) (ω : Ω) :
    updateCount I_seq i k ω = ∑ t ∈ Finset.Icc 1 k, I_seq i t ω := by
  rfl

/-- Empirical update-count step-size `γ_{i,k}(ω) = 1 / (Γ_i^k(ω)) ^ q` when loss probabilities
are unknown. -/
noncomputable def empiricalStepSize {N : ℕ} {Ω : Type*}
    (I_seq : Fin N → ℕ → Ω → ℝ) (q : ℝ) (i : Fin N) (k : ℕ) (ω : Ω) : ℝ :=
  1 / (updateCount I_seq i k ω) ^ q

/-- Unapplied definitional unfolding of `empiricalStepSize`. -/
theorem empiricalStepSize_def {N : ℕ} {Ω : Type*}
    (I_seq : Fin N → ℕ → Ω → ℝ) (q : ℝ) :
    empiricalStepSize I_seq q = fun i k ω ↦ 1 / (updateCount I_seq i k ω) ^ q := by
  rfl

/-- Pointwise evaluation of `empiricalStepSize`. -/
@[simp, grind =]
theorem empiricalStepSize_apply {N : ℕ} {Ω : Type*}
    (I_seq : Fin N → ℕ → Ω → ℝ) (q : ℝ) (i : Fin N) (k : ℕ) (ω : Ω) :
    empiricalStepSize I_seq q i k ω = 1 / (updateCount I_seq i k ω) ^ q := by
  rfl

/-- Empirical step-size deviation `γ̃_{i,k}(ω) = γ_{i,k}(ω) - 1 / (k ^ q * p_i ^ q)`. -/
noncomputable def empiricalStepError {N : ℕ} {Ω : Type*}
    (I_seq : Fin N → ℕ → Ω → ℝ) (p : Fin N → ℝ) (q : ℝ)
    (i : Fin N) (k : ℕ) (ω : Ω) : ℝ :=
  empiricalStepSize I_seq q i k ω - 1 / ((k : ℝ) ^ q * (p i) ^ q)

/-- Unapplied definitional unfolding of `empiricalStepError`. -/
theorem empiricalStepError_def {N : ℕ} {Ω : Type*}
    (I_seq : Fin N → ℕ → Ω → ℝ) (p : Fin N → ℝ) (q : ℝ) :
    empiricalStepError I_seq p q =
      fun i k ω ↦ empiricalStepSize I_seq q i k ω - 1 / ((k : ℝ) ^ q * (p i) ^ q) := by
  rfl

/-- Pointwise evaluation of `empiricalStepError`. -/
@[simp, grind =]
theorem empiricalStepError_apply {N : ℕ} {Ω : Type*}
    (I_seq : Fin N → ℕ → Ω → ℝ) (p : Fin N → ℝ) (q : ℝ)
    (i : Fin N) (k : ℕ) (ω : Ω) :
    empiricalStepError I_seq p q i k ω =
      empiricalStepSize I_seq q i k ω - 1 / ((k : ℝ) ^ q * (p i) ^ q) := by
  rfl

/-- Deterministic Mean Value Theorem conversion from sub-`k ^ (1 / 2 + σ)` count deviations to
inverse-`q`-power step-size upper and error bounds. -/
private lemma eventually_inv_rpow_bounds_of_sublinear_dev {N : ℕ}
    {Γ : Fin N → ℕ → ℝ} {p : Fin N → ℝ} {q σ ε : ℝ}
    (hp : ∀ i, 0 < p i) (hq : q ∈ Set.Ioc (1 / 2 : ℝ) 1)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hε : 0 < ε)
    (hdev : ∀ i : Fin N,
      Tendsto (fun k : ℕ ↦ |Γ i k - (k : ℝ) * p i| / (k : ℝ) ^ (1 / 2 + σ)) atTop (𝓝 0)) :
    ∃ k₀ ≥ 1, ∀ k ≥ k₀, ∀ i : Fin N,
      1 / (Γ i k) ^ q ≤ 2 ^ q / ((k : ℝ) ^ q * (p i) ^ q) ∧
      |1 / (Γ i k) ^ q - 1 / ((k : ℝ) ^ q * (p i) ^ q)| ≤
        2 * q * ε / ((p i) ^ 2 * (k : ℝ) ^ (1 / 2 + q - σ)) := by
  have hq_pos : 0 < q := by linarith [hq.1]
  have h_each : ∀ i : Fin N, ∀ᶠ k in atTop,
      1 / (Γ i k) ^ q ≤ 2 ^ q / ((k : ℝ) ^ q * (p i) ^ q) ∧
      |1 / (Γ i k) ^ q - 1 / ((k : ℝ) ^ q * (p i) ^ q)| ≤
        2 * q * ε / ((p i) ^ 2 * (k : ℝ) ^ (1 / 2 + q - σ)) := by
    intro i
    have hpi : 0 < p i := hp i
    let δ : ℝ := ε * (p i) ^ (q - 1) / (2 : ℝ) ^ q
    have hδ_pos : 0 < δ := by positivity
    have hev1 := (hdev i).eventually (gt_mem_nhds (half_pos hpi))
    have hev2 := (hdev i).eventually (gt_mem_nhds hδ_pos)
    filter_upwards [eventually_ge_atTop 1, hev1, hev2] with k hk hhalf hδ_lt
    have hk_pos : 0 < (k : ℝ) := by positivity
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hrpow_pos : 0 < (k : ℝ) ^ (1 / 2 + σ) := Real.rpow_pos_of_pos hk_pos _
    have hrpow_le_k : (k : ℝ) ^ (1 / 2 + σ) ≤ (k : ℝ) := by
      calc
        (k : ℝ) ^ (1 / 2 + σ) ≤ (k : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith [hσ.2])
        _ = (k : ℝ) := Real.rpow_one _
    have habs_half : |Γ i k - (k : ℝ) * p i| ≤ (p i / 2) * (k : ℝ) := by
      have h1 : |Γ i k - (k : ℝ) * p i| ≤ (p i / 2) * (k : ℝ) ^ (1 / 2 + σ) :=
        (div_le_iff₀ hrpow_pos).mp hhalf.le
      exact h1.trans (mul_le_mul_of_nonneg_left hrpow_le_k (half_pos hpi).le)
    have hΓ_ge : (k : ℝ) * p i / 2 ≤ Γ i k := by
      have hlow := (abs_le.mp habs_half).1
      linarith
    have ha_pos : 0 < (k : ℝ) * p i / 2 := by positivity
    have hΓ_pos : 0 < Γ i k := ha_pos.trans_le hΓ_ge
    have hbound_a : 1 / (Γ i k) ^ q ≤ 2 ^ q / ((k : ℝ) ^ q * (p i) ^ q) := by
      have hrpow_mono : ((k : ℝ) * p i / 2) ^ q ≤ (Γ i k) ^ q :=
        Real.rpow_le_rpow ha_pos.le hΓ_ge hq_pos.le
      have hinv := one_div_le_one_div_of_le (Real.rpow_pos_of_pos ha_pos q) hrpow_mono
      refine hinv.trans_eq ?_
      rw [Real.div_rpow (mul_nonneg hk_pos.le hpi.le) zero_le_two,
        Real.mul_rpow hk_pos.le hpi.le, one_div_div]
    refine ⟨hbound_a, ?_⟩
    let a : ℝ := (k : ℝ) * p i / 2
    let f : ℝ → ℝ := fun u ↦ u ^ (-q)
    let f' : ℝ → ℝ := fun u ↦ (-q) * u ^ (-q - 1)
    let C_lip : ℝ := q * (2 : ℝ) ^ (q + 1) / ((k : ℝ) ^ (q + 1) * (p i) ^ (q + 1))
    have hderiv_on : ∀ u ∈ Set.Ici a, HasDerivWithinAt f (f' u) (Set.Ici a) u := by
      intro u hu
      have hu_pos : 0 < u := ha_pos.trans_le hu
      exact (Real.hasDerivAt_rpow_const (p := -q) (Or.inl hu_pos.ne')).hasDerivWithinAt
    have hderiv_bound : ∀ u ∈ Set.Ici a, ‖f' u‖ ≤ C_lip := by
      intro u hu
      have hu_ge : a ≤ u := hu
      have hu_pos : 0 < u := ha_pos.trans_le hu_ge
      rw [Real.norm_eq_abs]
      dsimp [f']
      rw [abs_mul, abs_neg, abs_of_pos hq_pos, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
      have hmono : u ^ (-q - 1) ≤ a ^ (-q - 1) :=
        Real.rpow_le_rpow_of_nonpos ha_pos hu_ge (by linarith)
      refine (mul_le_mul_of_nonneg_left hmono hq_pos.le).trans_eq ?_
      dsimp [a, C_lip]
      rw [show -q - 1 = -(q + 1) by ring, Real.rpow_neg ha_pos.le,
        Real.div_rpow (mul_nonneg hk_pos.le hpi.le) zero_le_two,
        Real.mul_rpow hk_pos.le hpi.le, inv_div]
      ring
    have hx_mem : (k : ℝ) * p i ∈ Set.Ici a := by
      change a ≤ (k : ℝ) * p i
      dsimp [a]
      linarith
    have hy_mem : Γ i k ∈ Set.Ici a := hΓ_ge
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv_on hderiv_bound (convex_Ici a) hx_mem hy_mem
    have hf_diff :
        ‖f (Γ i k) - f ((k : ℝ) * p i)‖ =
          |1 / (Γ i k) ^ q - 1 / ((k : ℝ) ^ q * (p i) ^ q)| := by
      rw [Real.norm_eq_abs]
      dsimp [f]
      rw [Real.rpow_neg hΓ_pos.le, Real.rpow_neg (mul_nonneg hk_pos.le hpi.le),
        Real.mul_rpow hk_pos.le hpi.le, one_div, one_div]
    rw [hf_diff, Real.norm_eq_abs] at hmvt
    have habs_δ : |Γ i k - (k : ℝ) * p i| ≤ δ * (k : ℝ) ^ (1 / 2 + σ) :=
      (div_le_iff₀ hrpow_pos).mp hδ_lt.le
    have hC_nn : 0 ≤ C_lip := by dsimp [C_lip]; positivity
    calc
      |1 / (Γ i k) ^ q - 1 / ((k : ℝ) ^ q * (p i) ^ q)|
        ≤ C_lip * |Γ i k - (k : ℝ) * p i| := hmvt
      _ ≤ C_lip * (δ * (k : ℝ) ^ (1 / 2 + σ)) := mul_le_mul_of_nonneg_left habs_δ hC_nn
      _ = 2 * q * ε / ((p i) ^ 2 * (k : ℝ) ^ (1 / 2 + q - σ)) := by
          dsimp [C_lip, δ]
          have h2q : (2 : ℝ) ^ (q + 1) = (2 : ℝ) ^ q * 2 := by
            rw [Real.rpow_add zero_lt_two, Real.rpow_one]
          have hp_split : (p i) ^ (q + 1) = (p i) ^ (q - 1) * (p i) ^ 2 := by
            rw [← Real.rpow_natCast (p i) 2, ← Real.rpow_add hpi]
            congr 1; ring
          have hk_split :
              (k : ℝ) ^ (q + 1) = (k : ℝ) ^ (1 / 2 + σ) * (k : ℝ) ^ (1 / 2 + q - σ) := by
            rw [← Real.rpow_add hk_pos]
            congr 1; ring
          rw [h2q, hp_split, hk_split]
          have h2_ne : ((2 : ℝ) ^ q) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two q).ne'
          have hp1_ne : ((p i) ^ (q - 1)) ≠ 0 := (Real.rpow_pos_of_pos hpi _).ne'
          have hp2_ne : (p i) ^ 2 ≠ 0 := pow_ne_zero 2 hpi.ne'
          have hk1_ne : ((k : ℝ) ^ (1 / 2 + σ)) ≠ 0 := hrpow_pos.ne'
          have hk2_ne : ((k : ℝ) ^ (1 / 2 + q - σ)) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
          field_simp [h2_ne, hp1_ne, hp2_ne, hk1_ne, hk2_ne]
  have hall : ∀ᶠ k in atTop, ∀ i : Fin N,
      1 / (Γ i k) ^ q ≤ 2 ^ q / ((k : ℝ) ^ q * (p i) ^ q) ∧
      |1 / (Γ i k) ^ q - 1 / ((k : ℝ) ^ q * (p i) ^ q)| ≤
        2 * q * ε / ((p i) ^ 2 * (k : ℝ) ^ (1 / 2 + q - σ)) :=
    eventually_all.mpr h_each
  obtain ⟨k₀, hk₀⟩ := (eventually_ge_atTop 1 |>.and hall).exists_forall_of_atTop
  exact ⟨k₀, (hk₀ k₀ le_rfl).1, fun k hk ↦ (hk₀ k hk).2⟩

/-- Almost-sure sub-`k ^ (1 / 2 + σ)` concentration of `updateCount I_seq i k ω - k * p_i` via the
bounded law of the iterated logarithm. -/
private lemma ae_tendsto_updateCount_sub_div {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {I_seq : Fin N → ℕ → Ω → ℝ} {p : Fin N → ℝ} {σ : ℝ}
    (hmeas : ∀ i, ∀ k ≥ 1, AEMeasurable (I_seq i k) ℙ)
    (hval : ∀ i, ∀ k ≥ 1, ∀ ω, I_seq i k ω = 0 ∨ I_seq i k ω = 1)
    (hmean : ∀ i, ∀ k ≥ 1, ∫ ω, I_seq i k ω ∂ℙ = p i)
    (hindep : ∀ i, iIndepFun (fun t : ℕ ↦ I_seq i (t + 1)) ℙ)
    (hσ : 0 < σ) :
    ∀ᵐ ω ∂ℙ, ∀ i : Fin N,
      Tendsto (fun k : ℕ ↦ |updateCount I_seq i k ω - (k : ℝ) * p i| / (k : ℝ) ^ (1 / 2 + σ))
        atTop (𝓝 0) := by
  rw [ae_all_iff]
  intro i
  let X : ℕ → Ω → ℝ := fun t ω ↦ I_seq i (t + 1) ω - p i
  have hX_indep : iIndepFun X ℙ :=
    (hindep i).comp (fun _ x ↦ x - p i) (fun _ ↦ measurable_id.sub measurable_const)
  have hX_meas : ∀ t, AEMeasurable (X t) ℙ :=
    fun t ↦ (hmeas i (t + 1) (by omega)).sub_const (p i)
  have hI_int : ∀ t : ℕ, Integrable (I_seq i (t + 1)) ℙ := by
    intro t
    refine Integrable.of_bound (hmeas i (t + 1) (by omega)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rcases hval i (t + 1) (by omega) ω with h0 | h1
    · simp [h0]
    · simp [h1]
  have hX_mean : ∀ t, ∫ ω, X t ω ∂ℙ = 0 := by
    intro t
    dsimp [X]
    rw [integral_sub (hI_int t) (integrable_const (p i)), hmean i (t + 1) (by omega),
      integral_const, probReal_univ, one_smul, sub_self]
  have hX_bound : ∀ t, ∀ᵐ ω ∂ℙ, |X t ω| ≤ 1 + |p i| := by
    intro t
    refine Eventually.of_forall fun ω ↦ ?_
    dsimp [X]
    rcases hval i (t + 1) (by omega) ω with h0 | h1
    · rw [h0, zero_sub, abs_neg]
      linarith [abs_nonneg (p i)]
    · rw [h1]
      linarith [abs_sub_le (1 : ℝ) 0 (p i), show |(1 : ℝ) - 0| = 1 by norm_num,
        show |0 - p i| = |p i| by simp]
  obtain ⟨C, _, hae_lil⟩ :=
    hX_indep.exists_ae_eventually_abs_sum_range_le_of_abs_le_const hX_meas hX_mean hX_bound
  have hlim : Tendsto (fun k : ℕ ↦
      C * (Real.log (Real.log (k : ℝ)) ^ (1 / 2 : ℝ) / (k : ℝ) ^ σ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (ProbabilityTheory.tendsto_rpow_log_log_div_rpow_atTop (1 / 2 : ℝ) hσ).const_mul C
  filter_upwards [hae_lil] with ω hω
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 1, hω] with k hk1 hk_lil
  have hsum_eq : ∑ t ∈ Finset.range k, X t ω = updateCount I_seq i k ω - (k : ℝ) * p i := by
    dsimp [X, updateCount]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 1
    have hIco : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := rfl
    rw [hIco, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [add_comm]
  rw [← hsum_eq]
  have hk_pos : 0 < (k : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hk1)
  have hratio_eq :
      Real.sqrt ((k : ℝ) * Real.log (Real.log (k : ℝ))) / (k : ℝ) ^ (1 / 2 + σ) =
        Real.log (Real.log (k : ℝ)) ^ (1 / 2 : ℝ) / (k : ℝ) ^ σ := by
    rw [Real.sqrt_mul hk_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.rpow_add hk_pos (1 / 2) σ]
    have hk_half_ne : ((k : ℝ) ^ (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
    have hk_σ_ne : ((k : ℝ) ^ σ) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
    field_simp [hk_half_ne, hk_σ_ne]
  calc
    |∑ t ∈ Finset.range k, X t ω| / (k : ℝ) ^ (1 / 2 + σ)
      ≤ (C * Real.sqrt ((k : ℝ) * Real.log (Real.log (k : ℝ)))) / (k : ℝ) ^ (1 / 2 + σ) :=
        div_le_div_of_nonneg_right hk_lil (Real.rpow_nonneg hk_pos.le _)
    _ = C * (Real.sqrt ((k : ℝ) * Real.log (Real.log (k : ℝ))) / (k : ℝ) ^ (1 / 2 + σ)) :=
        mul_div_assoc C _ _
    _ = C * (Real.log (Real.log (k : ℝ)) ^ (1 / 2 : ℝ) / (k : ℝ) ^ σ) := by
        rw [hratio_eq]

/-- Strong sample-path-first empirical step-size concentration bound: on a single `ℙ`-conull
event, for every `ε > 0` there exists `k₀ ≥ 1` such that both the step-size upper bound and the
sub-`k ^ (-(1 / 2 + q - σ))` error bound hold for all `k ≥ k₀` and all players `i : Fin N`. -/
theorem empiricalStepSize_ae_eventually_bounds {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {I_seq : Fin N → ℕ → Ω → ℝ} {p : Fin N → ℝ} {q σ : ℝ}
    (hp : ∀ i, 0 < p i)
    (hmeas : ∀ i, ∀ k ≥ 1, AEMeasurable (I_seq i k) ℙ)
    (hval : ∀ i, ∀ k ≥ 1, ∀ ω, I_seq i k ω = 0 ∨ I_seq i k ω = 1)
    (hmean : ∀ i, ∀ k ≥ 1, ∫ ω, I_seq i k ω ∂ℙ = p i)
    (hindep : ∀ i, iIndepFun (fun t : ℕ ↦ I_seq i (t + 1)) ℙ)
    (hq : q ∈ Set.Ioc (1 / 2 : ℝ) 1) (hσ : σ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∀ᵐ ω ∂ℙ, ∀ ε > 0, ∃ k₀ ≥ 1, ∀ k ≥ k₀, ∀ i : Fin N,
      empiricalStepSize I_seq q i k ω ≤ 2 ^ q / ((k : ℝ) ^ q * (p i) ^ q) ∧
      |empiricalStepError I_seq p q i k ω| ≤
        2 * q * ε / ((p i) ^ 2 * (k : ℝ) ^ (1 / 2 + q - σ)) := by
  filter_upwards [ae_tendsto_updateCount_sub_div ℙ hmeas hval hmean hindep hσ.1] with ω hω
  intro ε hε
  exact eventually_inv_rpow_bounds_of_sublinear_dev
    (Γ := fun i k ↦ updateCount I_seq i k ω) hp hq hσ hε hω

/-- Universal-`ε` almost-sure empirical step-size upper and deviation bounds (Lemma 8). -/
theorem empiricalStepSize_ae_forall_eps_eventually_le {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {I_seq : Fin N → ℕ → Ω → ℝ} {p : Fin N → ℝ} {q σ : ℝ}
    (hp : ∀ i, 0 < p i)
    (hmeas : ∀ i, ∀ k ≥ 1, AEMeasurable (I_seq i k) ℙ)
    (hval : ∀ i, ∀ k ≥ 1, ∀ ω, I_seq i k ω = 0 ∨ I_seq i k ω = 1)
    (hmean : ∀ i, ∀ k ≥ 1, ∫ ω, I_seq i k ω ∂ℙ = p i)
    (hindep : ∀ i, iIndepFun (fun t : ℕ ↦ I_seq i (t + 1)) ℙ)
    (hq : q ∈ Set.Ioc (1 / 2 : ℝ) 1) (hσ : σ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∀ ε > 0, ∀ᵐ ω ∂ℙ, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ i : Fin N,
      empiricalStepSize I_seq q i k ω ≤ 2 ^ q / ((k : ℝ) ^ q * (p i) ^ q) ∧
      |empiricalStepError I_seq p q i k ω| ≤
        2 * q * ε / ((p i) ^ 2 * (k : ℝ) ^ (1 / 2 + q - σ)) := by
  intro ε hε
  filter_upwards [empiricalStepSize_ae_eventually_bounds ℙ hp hmeas hval hmean hindep hq hσ]
    with ω hω
  obtain ⟨k₀, _, hk₀⟩ := hω ε hε
  exact ⟨k₀, hk₀⟩

/-- Existential-`ε` statement of Lemma 8 matching the quantifier ordering in the source paper. -/
theorem lemma7_empiricalStepSize_bounds {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {I_seq : Fin N → ℕ → Ω → ℝ} {p : Fin N → ℝ} {q σ : ℝ}
    (hp : ∀ i, 0 < p i)
    (hmeas : ∀ i, ∀ k ≥ 1, AEMeasurable (I_seq i k) ℙ)
    (hval : ∀ i, ∀ k ≥ 1, ∀ ω, I_seq i k ω = 0 ∨ I_seq i k ω = 1)
    (hmean : ∀ i, ∀ k ≥ 1, ∫ ω, I_seq i k ω ∂ℙ = p i)
    (hindep : ∀ i, iIndepFun (fun t : ℕ ↦ I_seq i (t + 1)) ℙ)
    (hq : q ∈ Set.Ioc (1 / 2 : ℝ) 1) (hσ : σ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∀ᵐ ω ∂ℙ, ∃ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ i : Fin N,
      empiricalStepSize I_seq q i k ω ≤ 2 ^ q / ((k : ℝ) ^ q * (p i) ^ q) ∧
      |empiricalStepError I_seq p q i k ω| ≤
        2 * q * ε / ((p i) ^ 2 * (k : ℝ) ^ (1 / 2 + q - σ)) := by
  filter_upwards [empiricalStepSize_ae_forall_eps_eventually_le ℙ hp hmeas hval hmean hindep
    hq hσ 1 zero_lt_one] with ω hω
  exact ⟨1, zero_lt_one, hω⟩

/-- Predictable pre-step companion to Lemma 8 for `updateCount I_seq i (k - 1) ω + 1`, governing
`γ_{i,k}` on `{I_i^k = 1}` when conditioning on `ℱ_k`. -/
theorem preStepEmpirical_ae_eventually_bounds {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {I_seq : Fin N → ℕ → Ω → ℝ} {p : Fin N → ℝ} {q σ ε : ℝ}
    (hp : ∀ i, 0 < p i)
    (hmeas : ∀ i, ∀ k ≥ 1, AEMeasurable (I_seq i k) ℙ)
    (hval : ∀ i, ∀ k ≥ 1, ∀ ω, I_seq i k ω = 0 ∨ I_seq i k ω = 1)
    (hmean : ∀ i, ∀ k ≥ 1, ∫ ω, I_seq i k ω ∂ℙ = p i)
    (hindep : ∀ i, iIndepFun (fun t : ℕ ↦ I_seq i (t + 1)) ℙ)
    (hq : q ∈ Set.Ioc (1 / 2 : ℝ) 1) (hσ : σ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hε : 0 < ε) :
    ∀ᵐ ω ∂ℙ, ∃ k₀ ≥ 1, ∀ k ≥ k₀, ∀ i : Fin N,
      1 / (updateCount I_seq i (k - 1) ω + 1) ^ q ≤ 2 ^ q / ((k : ℝ) ^ q * (p i) ^ q) ∧
      |1 / (updateCount I_seq i (k - 1) ω + 1) ^ q - 1 / ((k : ℝ) ^ q * (p i) ^ q)| ≤
        2 * q * ε / ((p i) ^ 2 * (k : ℝ) ^ (1 / 2 + q - σ)) := by
  filter_upwards [ae_tendsto_updateCount_sub_div ℙ hmeas hval hmean hindep hσ.1] with ω hω
  refine eventually_inv_rpow_bounds_of_sublinear_dev
    (Γ := fun i k ↦ updateCount I_seq i (k - 1) ω + 1) hp hq hσ hε fun i ↦ ?_
  have hshift_dev : Tendsto (fun m : ℕ ↦
      |updateCount I_seq i m ω - (m : ℝ) * p i| / (m : ℝ) ^ (1 / 2 + σ)) atTop (𝓝 0) := hω i
  have hconst_dev : Tendsto (fun m : ℕ ↦ |1 - p i| / ((m + 1 : ℕ) : ℝ) ^ (1 / 2 + σ))
      atTop (𝓝 0) := by
    have htop : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop := by
      have h : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      refine h.congr fun m ↦ ?_
      push_cast
      ring
    have hm := ((tendsto_rpow_neg_atTop (by linarith [hσ.1] : 0 < 1 / 2 + σ)).comp htop).const_mul
      |1 - p i|
    rw [mul_zero] at hm
    refine hm.congr fun m ↦ ?_
    dsimp
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  have hsum_zero : Tendsto (fun m : ℕ ↦
      |updateCount I_seq i m ω - (m : ℝ) * p i| / (m : ℝ) ^ (1 / 2 + σ) +
        |1 - p i| / ((m + 1 : ℕ) : ℝ) ^ (1 / 2 + σ)) atTop (𝓝 0) := by
    simpa using hshift_dev.add hconst_dev
  rw [← tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hsum_zero
  filter_upwards [eventually_ge_atTop 1] with m hm
  simp only [Nat.add_sub_cancel]
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  have hrpow_le : (m : ℝ) ^ (1 / 2 + σ) ≤ ((m + 1 : ℕ) : ℝ) ^ (1 / 2 + σ) :=
    Real.rpow_le_rpow hm_pos.le hm_le (by linarith [hσ.1])
  have hsplit : updateCount I_seq i m ω + 1 - ((m + 1 : ℕ) : ℝ) * p i =
      (updateCount I_seq i m ω - (m : ℝ) * p i) + (1 - p i) := by
    push_cast; ring
  rw [hsplit]
  have htri :
      |(updateCount I_seq i m ω - (m : ℝ) * p i) + (1 - p i)| ≤
        |updateCount I_seq i m ω - (m : ℝ) * p i| + |1 - p i| :=
    abs_add_le _ _
  calc
    |(updateCount I_seq i m ω - (m : ℝ) * p i) + (1 - p i)| / ((m + 1 : ℕ) : ℝ) ^ (1 / 2 + σ)
      ≤ (|updateCount I_seq i m ω - (m : ℝ) * p i| + |1 - p i|) /
          ((m + 1 : ℕ) : ℝ) ^ (1 / 2 + σ) :=
        div_le_div_of_nonneg_right htri (by positivity)
    _ = |updateCount I_seq i m ω - (m : ℝ) * p i| / ((m + 1 : ℕ) : ℝ) ^ (1 / 2 + σ) +
          |1 - p i| / ((m + 1 : ℕ) : ℝ) ^ (1 / 2 + σ) :=
        add_div _ _ _
    _ ≤ |updateCount I_seq i m ω - (m : ℝ) * p i| / (m : ℝ) ^ (1 / 2 + σ) +
          |1 - p i| / ((m + 1 : ℕ) : ℝ) ^ (1 / 2 + σ) := by
        gcongr

end Papers.arxiv_2205_06968
