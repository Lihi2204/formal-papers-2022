module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Champagnat, Denis Villemonais,
   "Quasi-limiting estimates for periodic absorbed Markov chains", arXiv:2211.02706,
   https://arxiv.org/abs/2211.02706. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02706.Defs
public import Papers.arxiv_2211_02706.QuasiStationary
public import Papers.arxiv_2211_02706.PeriodicSemigroup

/-!
# Periodic Quasi-Limiting Estimates: Theorem 3.2 and Remarks 3–4

This module formalizes the remaining results of Section 3 (`note_periodic_2022_10_21.tex`,
lines 408–601) of Nicolas Champagnat and Denis Villemonais, *Quasi-limiting estimates for
periodic absorbed Markov chains* (`arXiv:2211.02706`):

1. **Construction of the Lyapunov sub-eigenfunction `\varphi_2` and Remark 3 (`\label{rem:main}`,
   lines 443–482)**:
   For the level set `compactLevelSet A0 V η ε = {x ∈ A0 | ε ≤ η x ∧ V x ≤ ε⁻¹}`, there exists
   `ε₀ > 0` with `0 < ν.real (compactLevelSet A0 V η ε₀)`. For any `θ₂ ∈ (0, θ₀)` with
   `(θ₀ / θ₂) ^ t * α < 1` and any measurable `K ⊆ compactLevelSet A0 V η δ` (`δ > 0`) with
   `0 < ν.real K`, the average `phi2Fun P t n₀ θ₂ K` satisfies `0 ≤ φ₂ ≤ 1`, vanishes outside
   `A_0`, is bounded below by a positive constant on `K`, satisfies the sub-eigenfunction
   inequality `Q_1 φ₂ ≥ θ₂^t φ₂` (`\eqref{eq:phi_2-Lyap}`), and is dominated by `C_phi * η`
   (`\eqref{eq:phi_2<eta}`).
2. **Theorem 3.2 (`\label{thm:QLD-periodic}`, `\eqref{eq:main-1}`, `\eqref{eq:hyp-main}`,
   `\eqref{eq:main-2}`, lines 411–441 & 483–557)**:
   Geometric `V`-weighted convergence estimates for the conditional expectations
   `condSemigrpPair P (n * t + j.1) μ f` toward the periodic limiting functional
   `periodicLimitPair P t A η ν μ j f`, both in the large-`n` regime `\eqref{eq:hyp-main}` with
   rate `α^n` (`thm_QLD_periodic_large_n`) and for all `n ≥ 1` with rate `α_bar^n` and denominator
   involving `φ₂` (`thm_QLD_periodic`).
3. **Remark 4 (`\label{rem:QLD}`, lines 559–601)**:
   The periodic limiting probability measures `periodicLimitMeasure P t A η ν μ j` are independent
   of `j : Fin t` (and coincide with `periodicQSD P t ν (θ₀ ^ t)`) if and only if
   `θ₀ ^ i.1 * measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η` is independent of `i : Fin t`
   (`rem_QLD_characterization`).
-/

public section

namespace Papers.arxiv_2211_02706

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

variable {E : Type*} [MeasurableSpace E]

/-! ### Part 1: Level Sets, Sub-Eigenfunction `\varphi_2`, and Remark 3 -/

/-- The level set `K = {x ∈ A_0 : \eta(x) ≥ \varepsilon, V(x) ≤ 1 / \varepsilon}` used in Remark 3
and the construction of `\varphi_2` (`note_periodic_2022_10_21.tex`, lines 449 & 460). -/
def compactLevelSet (A0 : Set E) (V η : E → ℝ) (ε : ℝ) : Set E :=
  {x ∈ A0 | ε ≤ η x ∧ V x ≤ ε⁻¹}

omit [MeasurableSpace E] in
/-- Definitional equality for `compactLevelSet`. -/
theorem compactLevelSet_def (A0 : Set E) (V η : E → ℝ) (ε : ℝ) :
    compactLevelSet A0 V η ε = {x ∈ A0 | ε ≤ η x ∧ V x ≤ ε⁻¹} := by rfl

omit [MeasurableSpace E] in
/-- Membership characterization for `compactLevelSet`. -/
@[simp, grind =]
theorem mem_compactLevelSet_iff (A0 : Set E) (V η : E → ℝ) (ε : ℝ) (x : E) :
    x ∈ compactLevelSet A0 V η ε ↔ x ∈ A0 ∧ ε ≤ η x ∧ V x ≤ ε⁻¹ := by rfl

omit [MeasurableSpace E] in
/-- Every `compactLevelSet A0 V η ε` is contained in `A0`. -/
theorem compactLevelSet_subset (A0 : Set E) (V η : E → ℝ) (ε : ℝ) :
    compactLevelSet A0 V η ε ⊆ A0 := fun _ hx ↦ hx.1

/-- Measurability of `compactLevelSet A0 V η ε`. -/
theorem measurableSet_compactLevelSet {A0 : Set E} {V η : E → ℝ} (hA0 : MeasurableSet A0)
    (hV : Measurable V) (hη : Measurable η) (ε : ℝ) :
    MeasurableSet (compactLevelSet A0 V η ε) :=
  hA0.inter ((measurableSet_le measurable_const hη).inter (measurableSet_le hV measurable_const))

omit [MeasurableSpace E] in
/-- Antitonicity of `compactLevelSet A0 V η ε` in `ε > 0`: if `0 < δ ≤ ε`, then
`compactLevelSet A0 V η ε ⊆ compactLevelSet A0 V η δ`. -/
theorem compactLevelSet_anti {A0 : Set E} {V η : E → ℝ} {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) :
    compactLevelSet A0 V η ε ⊆ compactLevelSet A0 V η δ :=
  fun _ ⟨hxA, hη, hV⟩ ↦ ⟨hxA, hδε.trans hη, hV.trans (inv_anti₀ hδ hδε)⟩

/-- Under `HasAperiodicQEstimate`, there exists `ε₀ > 0` such that
`0 < ν.real (compactLevelSet (A ⟨0, hQ.periodic.period_pos⟩) V η ε₀)`
(`note_periodic_2022_10_21.tex`, lines 458–461). -/
theorem HasAperiodicQEstimate.exists_compactLevelSet_measureReal_pos {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      0 < ν.real (compactLevelSet (A ⟨0, hQ.periodic.period_pos⟩) V η ε₀) := by
  have : IsProbabilityMeasure ν := hQ.isProb_nu
  let A0 : Set E := A ⟨0, hQ.periodic.period_pos⟩
  by_contra hnot
  have hnull_n : ∀ m : ℕ, ν (compactLevelSet A0 V η (((m : ℝ) + 1)⁻¹)) = 0 := fun m ↦ by
    have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr (Nat.cast_add_one_pos m)
    have hle : ν.real (compactLevelSet A0 V η (((m : ℝ) + 1)⁻¹)) ≤ 0 :=
      not_lt.mp fun hpos ↦ hnot ⟨((m : ℝ) + 1)⁻¹, hm_pos, hpos⟩
    exact (measureReal_eq_zero_iff (measure_ne_top ν _)).mp (le_antisymm hle measureReal_nonneg)
  have hsub : {x ∈ A0 | 0 < η x} ⊆ ⋃ m : ℕ, compactLevelSet A0 V η (((m : ℝ) + 1)⁻¹) := by
    intro x ⟨hxA, hηx⟩; rw [Set.mem_iUnion]
    rcases exists_nat_gt (max (η x)⁻¹ (V x)) with ⟨m, hm⟩
    have hm1 : max (η x)⁻¹ (V x) ≤ (m : ℝ) + 1 := hm.le.trans (by linarith)
    refine ⟨m, hxA,
      (inv_le_comm₀ hηx (Nat.cast_add_one_pos m)).mp ((le_max_left _ _).trans hm1), ?_⟩
    rw [inv_inv]; exact (le_max_right _ _).trans hm1
  have hpos_null : ν {x ∈ A0 | 0 < η x} = 0 :=
    measure_mono_null hsub (measure_iUnion_null_iff.mpr hnull_n)
  have hae_zero : η =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
    have hA0_ae : ∀ᵐ x ∂ν, x ∈ A0 := ae_iff.mpr hQ.nu_support_A0
    have hnotpos_ae : ∀ᵐ x ∂ν, x ∉ {y ∈ A0 | 0 < η y} := by rw [ae_iff]; simpa using hpos_null
    filter_upwards [hA0_ae, hnotpos_ae] with x hxA hxnot
    exact le_antisymm (not_lt.mp fun hpos ↦ hxnot ⟨hxA, hpos⟩) (hQ.eta_nonneg x)
  have hint0 : ∫ x, η x ∂ν = 0 := by rw [integral_congr_ae hae_zero, integral_zero]
  exact hQ.nu_eta_pos.ne' hint0

/-- Under `HasAperiodicQEstimate`, there exists `θ₂ ∈ (0, θ₀)` such that
`α < (θ₀ / θ₂) ^ t * α` and `(θ₀ / θ₂) ^ t * α < 1`
(`note_periodic_2022_10_21.tex`, lines 454–457). -/
theorem HasAperiodicQEstimate.exists_theta2 {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    ∃ θ₂ : ℝ, 0 < θ₂ ∧ θ₂ < θ₀ ∧ α < (θ₀ / θ₂) ^ t * α ∧ (θ₀ / θ₂) ^ t * α < 1 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr hQ.periodic.period_pos
  let c : ℝ := α ^ ((2 * (t : ℝ))⁻¹)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hQ.alpha_pos _
  have hc_lt_one : c < 1 :=
    Real.rpow_lt_one hQ.alpha_pos.le hQ.alpha_lt_one (inv_pos.mpr (by linarith))
  have hct_pos : 0 < c ^ t := pow_pos hc_pos t
  have hct_lt_one : c ^ t < 1 := pow_lt_one₀ hc_pos.le hc_lt_one hQ.periodic.period_pos.ne'
  have hct_sq : (c ^ t) ^ 2 = α := by
    have h1 : c ^ t = α ^ ((2 : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast c t, ← Real.rpow_mul hQ.alpha_pos.le]
      congr 1; field_simp [ht_pos.ne']
    rw [h1, ← Real.rpow_natCast (α ^ ((2 : ℝ)⁻¹)) 2, ← Real.rpow_mul hQ.alpha_pos.le]; norm_num
  have hdiv : θ₀ / (θ₀ * c) = c⁻¹ := by
    rw [div_mul_eq_div_div, div_self hQ.theta0_pos.ne', one_div]
  refine ⟨θ₀ * c, mul_pos hQ.theta0_pos hc_pos, mul_lt_of_lt_one_right hQ.theta0_pos hc_lt_one,
    ?_, ?_⟩
  · rw [hdiv, inv_pow]
    exact lt_mul_of_one_lt_left hQ.alpha_pos (one_lt_inv_iff₀.mpr ⟨hct_pos, hct_lt_one⟩)
  · rw [hdiv, inv_pow, ← hct_sq, sq, inv_mul_cancel_left₀ hct_pos.ne']; exact hct_lt_one

/-- Lower bound `\eqref{eq:lemme-note}` at a large step `n₀ ≥ 1` on a measurable subset
`K ⊆ compactLevelSet (A 0) V η δ` with `δ > 0` and `0 < ν.real K`
(`note_periodic_2022_10_21.tex`, lines 462–465). -/
theorem HasAperiodicQEstimate.exists_qStepOp_indicator_ge {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {θ₂ : ℝ} (hθ₂_pos : 0 < θ₂) (hθ₂_lt : θ₂ < θ₀)
    {δ : ℝ} (hδ : 0 < δ) {K : Set E} (hK_meas : MeasurableSet K)
    (hK_sub : K ⊆ compactLevelSet (A ⟨0, hQ.periodic.period_pos⟩) V η δ)
    (hK_pos : 0 < ν.real K) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ x ∈ K, 1 ≤ (θ₂ ^ (n₀ * t))⁻¹ * qStepOp P t n₀ (K.indicator (fun _ ↦ (1 : ℝ))) x := by
  let A0 : Set E := A ⟨0, hQ.periodic.period_pos⟩
  let f : E → ℝ := K.indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator hK_meas
  have hf_le_V : ∀ x ∈ A0, |f x| ≤ V x := fun x hx ↦ by
    have h1 : |f x| ≤ 1 := by by_cases hxK : x ∈ K <;> simp [f, hxK]
    exact h1.trans (hQ.one_le_V x hx)
  have hint_f : ∫ y, f y ∂ν = ν.real K := by dsimp [f]; rw [integral_indicator hK_meas]; simp
  let m0 : ℝ := 2⁻¹ * (δ * ν.real K)
  have hm0_pos : 0 < m0 := by positivity
  have h_tend1 : Tendsto (fun n : ℕ ↦ C_Q * δ⁻¹ * α ^ n) atTop (𝓝 (C_Q * δ⁻¹ * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hQ.alpha_pos.le hQ.alpha_lt_one).const_mul (C_Q * δ⁻¹)
  rw [mul_zero] at h_tend1
  have hev1 : ∀ᶠ n : ℕ in atTop, C_Q * δ⁻¹ * α ^ n < m0 := h_tend1.eventually_lt_const hm0_pos
  have hr_gt_one : 1 < (θ₀ / θ₂) ^ t :=
    one_lt_pow₀ ((one_lt_div hθ₂_pos).mpr hθ₂_lt) hQ.periodic.period_pos.ne'
  have h_tend2 : Tendsto (fun n : ℕ ↦ ((θ₀ / θ₂) ^ t) ^ n * m0) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr_gt_one).atTop_mul_const hm0_pos
  have hev2 : ∀ᶠ n : ℕ in atTop, 1 ≤ ((θ₀ / θ₂) ^ t) ^ n * m0 := h_tend2.eventually_ge_atTop 1
  have hev3 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  rcases (hev3.and (hev1.and hev2)).exists with ⟨n₀, hn₀, hlt1, hge2⟩
  refine ⟨n₀, hn₀, fun x hxK ↦ ?_⟩
  rcases hK_sub hxK with ⟨hxA0, hηx, hVx⟩
  have hq := hQ.q_estimate f hf_meas hf_le_V n₀ x hxA0; rw [hint_f] at hq
  have hlow1 : η x * ν.real K - C_Q * α ^ n₀ * V x ≤ (θ₀ ^ (n₀ * t))⁻¹ * qStepOp P t n₀ f x := by
    have habs := neg_le_of_abs_le hq; linarith
  have hη_ge : δ * ν.real K ≤ η x * ν.real K := mul_le_mul_of_nonneg_right hηx hK_pos.le
  have hV_le : C_Q * α ^ n₀ * V x ≤ C_Q * δ⁻¹ * α ^ n₀ := by
    simpa [mul_right_comm] using
      mul_le_mul_of_nonneg_left hVx (mul_nonneg hQ.C_Q_nonneg (pow_nonneg hQ.alpha_pos.le n₀))
  have hlow2 : m0 ≤ (θ₀ ^ (n₀ * t))⁻¹ * qStepOp P t n₀ f x := by dsimp [m0] at hlt1 ⊢; linarith
  have hpow_id : (θ₂ ^ (n₀ * t))⁻¹ = ((θ₀ / θ₂) ^ t) ^ n₀ * (θ₀ ^ (n₀ * t))⁻¹ := by
    rw [← pow_mul, Nat.mul_comm t n₀, div_pow, div_mul_eq_mul_div,
      mul_inv_cancel₀ (pow_ne_zero (n₀ * t) hQ.theta0_pos.ne'), one_div]
  calc
    (1 : ℝ) ≤ ((θ₀ / θ₂) ^ t) ^ n₀ * m0 := hge2
    _ ≤ ((θ₀ / θ₂) ^ t) ^ n₀ * ((θ₀ ^ (n₀ * t))⁻¹ * qStepOp P t n₀ f x) :=
      mul_le_mul_of_nonneg_left hlow2
        (pow_nonneg (pow_nonneg (div_nonneg hQ.theta0_pos.le hθ₂_pos.le) t) n₀)
    _ = (θ₂ ^ (n₀ * t))⁻¹ * qStepOp P t n₀ f x := by rw [hpow_id, mul_assoc]

private theorem qStepOp_eq_semigrpOp (P : Kernel E E) (t k : ℕ) (f : E → ℝ) :
    qStepOp P t k f = semigrpOp P (k * t) f := funext (qStepOp_def P t k f)

private theorem integral_finset_sum_aux {ι : Type*} (s : Finset ι) (μ : Measure E)
    (f : ι → E → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rcases ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) with ⟨hInt, hEq⟩
    have haInt := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨haInt.add hInt, by rw [integral_add haInt hInt, hEq]⟩

/-- The sub-eigenfunction `\varphi_2(x)` defined in the proof of Theorem 3.2
(`note_periodic_2022_10_21.tex`, line 468). -/
noncomputable def phi2Fun (P : Kernel E E) (t n₀ : ℕ) (θ₂ : ℝ) (K : Set E) (x : E) : ℝ :=
  (∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹)⁻¹ *
    ∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹ * qStepOp P t k (K.indicator (fun _ ↦ (1 : ℝ))) x

/-- Definitional equality for `phi2Fun`. -/
theorem phi2Fun_def (P : Kernel E E) (t n₀ : ℕ) (θ₂ : ℝ) (K : Set E) (x : E) :
    phi2Fun P t n₀ θ₂ K x =
      (∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹)⁻¹ *
        ∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹ *
          qStepOp P t k (K.indicator (fun _ ↦ (1 : ℝ))) x := by rfl

omit [MeasurableSpace E] in
private theorem phi2Norm_pos {t n₀ : ℕ} {θ₂ : ℝ} (hn₀ : 1 ≤ n₀) (hθ₂ : 0 < θ₂) :
    0 < ∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹ := by
  have hle := Finset.single_le_sum (f := fun k : ℕ ↦ (θ₂ ^ (k * t))⁻¹)
    (fun k _ ↦ inv_nonneg.mpr (pow_nonneg hθ₂.le (k * t))) (Finset.mem_range.mpr hn₀)
  have h0 : (θ₂ ^ (0 * t))⁻¹ = 1 := by simp
  rw [h0] at hle; exact zero_lt_one.trans_le hle

/-- Measurability of `phi2Fun P t n₀ θ₂ K` when `K` is measurable. -/
theorem measurable_phi2Fun (P : Kernel E E) (t n₀ : ℕ) (θ₂ : ℝ)
    {K : Set E} (hK : MeasurableSet K) : Measurable (phi2Fun P t n₀ θ₂ K) := by
  unfold phi2Fun
  refine measurable_const.mul (Finset.measurable_sum (Finset.range n₀) fun k _ ↦ ?_)
  simp_rw [qStepOp_def]
  exact measurable_const.mul
    (measurable_semigrpOp P (k * t) ((measurable_const (a := (1 : ℝ))).indicator hK))

/-- Nonnegativity of `phi2Fun P t n₀ θ₂ K` when `0 < θ₂`. -/
theorem phi2Fun_nonneg (P : Kernel E E) (t n₀ : ℕ) {θ₂ : ℝ} (hθ₂ : 0 < θ₂) (K : Set E)
    (x : E) : 0 ≤ phi2Fun P t n₀ θ₂ K x := by
  rw [phi2Fun_def]
  refine mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun k _ ↦
    inv_nonneg.mpr (pow_nonneg hθ₂.le _))) (Finset.sum_nonneg fun k _ ↦ ?_)
  rw [qStepOp_def]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hθ₂.le _))
    (semigrpOp_nonneg _ (fun y ↦ by by_cases hy : y ∈ K <;> simp [hy]) x)

/-- Upper bound `phi2Fun P t n₀ θ₂ K x ≤ 1` for a sub-Markov kernel `P` and `0 < θ₂`. -/
theorem IsSubMarkovKernel.phi2Fun_le_one {P : Kernel E E} (hP : IsSubMarkovKernel P)
    (t n₀ : ℕ) {θ₂ : ℝ} (hθ₂ : 0 < θ₂) {K : Set E} (hK : MeasurableSet K) (x : E) :
    phi2Fun P t n₀ θ₂ K x ≤ 1 := by
  rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀
  · simp [phi2Fun_def]
  · rw [phi2Fun_def]
    have hS : 0 < ∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹ := phi2Norm_pos hn₀ hθ₂
    have hsum_le : (∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹ *
        qStepOp P t k (K.indicator (fun _ ↦ (1 : ℝ))) x) ≤
        ∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹ := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hqk_le : qStepOp P t k (K.indicator (fun _ ↦ (1 : ℝ))) x ≤ 1 := by
        rw [qStepOp_def, semigrpOp_indicator_one P (k * t) hK x]
        exact (hP.pow (k * t)).real_le_one x K
      simpa using mul_le_mul_of_nonneg_left hqk_le (inv_nonneg.mpr (pow_nonneg hθ₂.le _))
    calc
      (∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹)⁻¹ *
          ∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹ *
            qStepOp P t k (K.indicator (fun _ ↦ (1 : ℝ))) x ≤
          (∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹)⁻¹ *
            ∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹ :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hS.le)
      _ = 1 := inv_mul_cancel₀ hS.ne'

/-- When `K ⊆ A_0`, `phi2Fun P t n₀ θ₂ K` vanishes outside `A_0`. -/
theorem IsPeriodicSubMarkov.phi2Fun_eq_zero_outside {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} (hP : IsPeriodicSubMarkov P t A) (n₀ : ℕ) (θ₂ : ℝ) {K : Set E}
    (hK_sub : K ⊆ A ⟨0, hP.period_pos⟩) {x : E} (hx : x ∉ A ⟨0, hP.period_pos⟩) :
    phi2Fun P t n₀ θ₂ K x = 0 := by
  let i₀ : Fin t := ⟨0, hP.period_pos⟩
  rcases hP.exists_mem x with ⟨i, hi⟩
  have hf_out : ∀ y ∉ A i₀, K.indicator (fun _ ↦ (1 : ℝ)) y = 0 := fun y hy ↦
    Set.indicator_of_notMem (fun hyK ↦ hy (hK_sub hyK)) _
  rw [phi2Fun_def]
  have hsum0 : (∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹ *
      qStepOp P t k (K.indicator (fun _ ↦ (1 : ℝ))) x) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : i₀.1 ≠ (i.1 + k * t) % t := fun hEq ↦ hx <| by
      have hii0 : i = i₀ := by
        ext; simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2] using hEq.symm
      rwa [hii0] at hi
    rw [qStepOp_def, hP.semigrpOp_eq_zero_of_support (k * t) i i₀ hi hf_out hne, mul_zero]
  rw [hsum0, mul_zero]

/-- Strict positivity lower bound on `K` for `phi2Fun P t n₀ θ₂ K` (`1 ≤ n₀`, `0 < θ₂`). -/
theorem le_phi2Fun_of_mem (P : Kernel E E) (t : ℕ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {θ₂ : ℝ}
    (hθ₂ : 0 < θ₂) {K : Set E} (hK : MeasurableSet K) {x : E} (hx : x ∈ K) :
    (∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹)⁻¹ ≤ phi2Fun P t n₀ θ₂ K x := by
  have hS : 0 < ∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹ := phi2Norm_pos hn₀ hθ₂
  rw [phi2Fun_def]
  have h1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹ *
      qStepOp P t k (K.indicator (fun _ ↦ (1 : ℝ))) x := by
    have hle := Finset.single_le_sum
      (f := fun k : ℕ ↦ (θ₂ ^ (k * t))⁻¹ * qStepOp P t k (K.indicator (fun _ ↦ (1 : ℝ))) x)
      (fun k _ ↦ by
        rw [qStepOp_def]
        exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hθ₂.le _))
          (semigrpOp_nonneg _ (fun y ↦ by by_cases hy : y ∈ K <;> simp [hy]) x))
      (Finset.mem_range.mpr hn₀)
    have h0 : (θ₂ ^ (0 * t))⁻¹ * qStepOp P t 0 (K.indicator (fun _ ↦ (1 : ℝ))) x = 1 := by
      rw [Nat.zero_mul, pow_zero, inv_one, one_mul,
        qStepOp_zero P t (measurable_const.indicator hK) x, Set.indicator_of_mem hx]
    rwa [h0] at hle
  simpa using mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hS.le)

/-- One-period Lyapunov sub-eigenfunction inequality `\eqref{eq:phi_2-Lyap}`
(`note_periodic_2022_10_21.tex`, line 474):
`θ₂ ^ t * phi2Fun P t n₀ θ₂ K x ≤ qStepOp P t 1 (phi2Fun P t n₀ θ₂ K) x`. -/
theorem IsSubMarkovKernel.phi2Fun_lyapunov_one {P : Kernel E E} (hP : IsSubMarkovKernel P)
    (t : ℕ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {θ₂ : ℝ} (hθ₂ : 0 < θ₂) {K : Set E}
    (hK : MeasurableSet K)
    (h_n0 : ∀ y ∈ K, 1 ≤ (θ₂ ^ (n₀ * t))⁻¹ * qStepOp P t n₀ (K.indicator (fun _ ↦ (1 : ℝ))) y)
    (x : E) :
    θ₂ ^ t * phi2Fun P t n₀ θ₂ K x ≤ qStepOp P t 1 (phi2Fun P t n₀ θ₂ K) x := by
  have : IsFiniteKernel P := hP.isFiniteKernel
  let f : E → ℝ := K.indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator hK
  have hf_bdd : ∀ y, |f y| ≤ 1 := fun y ↦ by by_cases hy : y ∈ K <;> simp [f, hy]
  let S : ℝ := ∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹
  have hS : 0 < S := phi2Norm_pos hn₀ hθ₂
  let g : ℕ → E → ℝ := fun k y ↦ (θ₂ ^ (k * t))⁻¹ * qStepOp P t k f y
  have hg_int : ∀ k : ℕ, Integrable (g k) ((P ^ t) x) := fun k ↦ by
    have hqk_meas : Measurable (qStepOp P t k f) := by
      rw [qStepOp_eq_semigrpOp]; exact measurable_semigrpOp P (k * t) hf_meas
    have hqk_bdd : ∀ y, |qStepOp P t k f y| ≤ 1 := fun y ↦ by
      rw [qStepOp_def, semigrpOp_indicator_one P (k * t) hK y, abs_of_nonneg measureReal_nonneg]
      exact (hP.pow (k * t)).real_le_one y K
    exact (hP.integrable_of_bdd t x hqk_meas hqk_bdd).const_mul _
  have hsum_int : (∫ y, (∑ k ∈ Finset.range n₀, g k y) ∂(P ^ t) x) =
      ∑ k ∈ Finset.range n₀, ∫ y, g k y ∂(P ^ t) x :=
    (integral_finset_sum_aux (Finset.range n₀) ((P ^ t) x) g (fun k _ ↦ hg_int k)).2
  have hstep_g : ∀ k : ℕ, (∫ y, g k y ∂(P ^ t) x) =
      (θ₂ ^ (k * t))⁻¹ * qStepOp P t (k + 1) f x := fun k ↦ by
    dsimp [g]; rw [integral_const_mul]; congr 1
    have hInt_f : Integrable f ((P ^ (t + k * t)) x) :=
      hP.integrable_of_bdd (t + k * t) x hf_meas hf_bdd
    have hadd : (k + 1) * t = t + k * t := by ring
    rw [qStepOp_def, hadd, semigrpOp_add_steps t (k * t) hInt_f, semigrpOp_def,
      qStepOp_eq_semigrpOp]
  have hrhs : qStepOp P t 1 (phi2Fun P t n₀ θ₂ K) x =
      S⁻¹ * ∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹ * qStepOp P t (k + 1) f x := by
    rw [qStepOp_one, semigrpOp_def]
    change (∫ y, S⁻¹ * (∑ k ∈ Finset.range n₀, g k y) ∂(P ^ t) x) = _
    rw [integral_const_mul, hsum_int]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ hstep_g k
  have hlhs : θ₂ ^ t * phi2Fun P t n₀ θ₂ K x =
      S⁻¹ * ∑ k ∈ Finset.range n₀, θ₂ ^ t * ((θ₂ ^ (k * t))⁻¹ * qStepOp P t k f x) := by
    rw [phi2Fun_def, ← mul_assoc, mul_comm (θ₂ ^ t) S⁻¹, mul_assoc, Finset.mul_sum]
  rw [hlhs, hrhs]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hS.le)
  let m : ℕ := n₀ - 1
  have hm : m + 1 = n₀ := Nat.sub_add_cancel hn₀
  rw [← hm, Finset.sum_range_succ' (fun k ↦ θ₂ ^ t * ((θ₂ ^ (k * t))⁻¹ * qStepOp P t k f x)) m,
    Finset.sum_range_succ (fun k ↦ (θ₂ ^ (k * t))⁻¹ * qStepOp P t (k + 1) f x) m]
  have hsum_eq : (∑ k ∈ Finset.range m,
      θ₂ ^ t * ((θ₂ ^ ((k + 1) * t))⁻¹ * qStepOp P t (k + 1) f x)) =
      ∑ k ∈ Finset.range m, (θ₂ ^ (k * t))⁻¹ * qStepOp P t (k + 1) f x := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : θ₂ ^ t * (θ₂ ^ ((k + 1) * t))⁻¹ = (θ₂ ^ (k * t))⁻¹ := by
      have h1 : (k + 1) * t = t + k * t := by ring
      rw [h1, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero t hθ₂.ne'), one_mul]
    rw [← mul_assoc, hpow]
  rw [hsum_eq]
  have hterm : θ₂ ^ t * ((θ₂ ^ (0 * t))⁻¹ * qStepOp P t 0 f x) ≤
      (θ₂ ^ (m * t))⁻¹ * qStepOp P t (m + 1) f x := by
    rw [Nat.zero_mul, pow_zero, inv_one, one_mul, qStepOp_zero P t hf_meas x]
    have hpow_m : (θ₂ ^ (m * t))⁻¹ = θ₂ ^ t * (θ₂ ^ ((m + 1) * t))⁻¹ := by
      have h1 : (m + 1) * t = t + m * t := by ring
      rw [h1, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero t hθ₂.ne'), one_mul]
    rw [hpow_m, mul_assoc, hm]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hθ₂.le t)
    dsimp [f]
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]; exact h_n0 x hxK
    · rw [Set.indicator_of_notMem hxK, qStepOp_def]
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hθ₂.le _))
        (semigrpOp_nonneg _ (fun y ↦ by by_cases hy : y ∈ K <;> simp [hy]) x)
  linarith

/-- Multi-period Lyapunov sub-eigenfunction inequality for `phi2Fun P t n₀ θ₂ K`
(`note_periodic_2022_10_21.tex`, lines 474 & 547):
for all `m : ℕ` and `x : E`,
`(θ₂ ^ t) ^ m * phi2Fun P t n₀ θ₂ K x ≤ qStepOp P t m (phi2Fun P t n₀ θ₂ K) x`. -/
theorem IsSubMarkovKernel.phi2Fun_lyapunov {P : Kernel E E} (hP : IsSubMarkovKernel P)
    (t : ℕ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {θ₂ : ℝ} (hθ₂ : 0 < θ₂) {K : Set E}
    (hK : MeasurableSet K)
    (h_n0 : ∀ y ∈ K, 1 ≤ (θ₂ ^ (n₀ * t))⁻¹ * qStepOp P t n₀ (K.indicator (fun _ ↦ (1 : ℝ))) y)
    (m : ℕ) (x : E) :
    (θ₂ ^ t) ^ m * phi2Fun P t n₀ θ₂ K x ≤ qStepOp P t m (phi2Fun P t n₀ θ₂ K) x := by
  have : IsFiniteKernel P := hP.isFiniteKernel
  have hφ₂_meas : Measurable (phi2Fun P t n₀ θ₂ K) := measurable_phi2Fun P t n₀ θ₂ hK
  have hφ₂_bdd : ∀ y, |phi2Fun P t n₀ θ₂ K y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (phi2Fun_nonneg P t n₀ hθ₂ K y)]; exact hP.phi2Fun_le_one t n₀ hθ₂ hK y
  induction m generalizing x with
  | zero => rw [pow_zero, one_mul, qStepOp_zero P t hφ₂_meas x]
  | succ m ih =>
    have hadd : (m + 1) * t = t + m * t := by ring
    have hInt : Integrable (phi2Fun P t n₀ θ₂ K) ((P ^ (t + m * t)) x) :=
      hP.integrable_of_bdd (t + m * t) x hφ₂_meas hφ₂_bdd
    have hInt_qm : Integrable (qStepOp P t m (phi2Fun P t n₀ θ₂ K)) ((P ^ t) x) := by
      rw [qStepOp_eq_semigrpOp]; exact integrable_semigrpOp_of_add t (m * t) hInt
    have hInt_phi2 : Integrable (phi2Fun P t n₀ θ₂ K) ((P ^ t) x) :=
      hP.integrable_of_bdd t x hφ₂_meas hφ₂_bdd
    rw [qStepOp_def, hadd, semigrpOp_add_steps t (m * t) hInt, ← qStepOp_eq_semigrpOp]
    calc
      (θ₂ ^ t) ^ (m + 1) * phi2Fun P t n₀ θ₂ K x =
          (θ₂ ^ t) ^ m * (θ₂ ^ t * phi2Fun P t n₀ θ₂ K x) := by rw [pow_succ']; ring
      _ ≤ (θ₂ ^ t) ^ m * qStepOp P t 1 (phi2Fun P t n₀ θ₂ K) x :=
        mul_le_mul_of_nonneg_left (hP.phi2Fun_lyapunov_one t hn₀ hθ₂ hK h_n0 x)
          (pow_nonneg (pow_nonneg hθ₂.le t) m)
      _ = semigrpOp P t (fun y ↦ (θ₂ ^ t) ^ m * phi2Fun P t n₀ θ₂ K y) x := by
        rw [qStepOp_one, semigrpOp_const_mul]
      _ ≤ semigrpOp P t (qStepOp P t m (phi2Fun P t n₀ θ₂ K)) x :=
        semigrpOp_mono (hInt_phi2.const_mul _) hInt_qm ih

/-- Domination of `phi2Fun P t n₀ θ₂ K` by a constant multiple of `η` (`\eqref{eq:phi_2<eta}`,
`note_periodic_2022_10_21.tex`, line 479). -/
theorem HasAperiodicQEstimate.phi2Fun_le_mul_eta {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {θ₂ : ℝ} (hθ₂ : 0 < θ₂) {δ : ℝ} (hδ : 0 < δ)
    {K : Set E} (hK : MeasurableSet K)
    (hK_sub : K ⊆ compactLevelSet (A ⟨0, hQ.periodic.period_pos⟩) V η δ) :
    ∃ C_phi : ℝ, 0 < C_phi ∧ ∀ x : E, phi2Fun P t n₀ θ₂ K x ≤ C_phi * η x := by
  let S : ℝ := ∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹
  have hS : 0 < S := phi2Norm_pos hn₀ hθ₂
  let C_phi : ℝ := S⁻¹ * ∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹ * (δ⁻¹ * (θ₀ ^ t) ^ k)
  have hC_pos : 0 < C_phi := by
    refine mul_pos (inv_pos.mpr hS) ?_
    have hle := Finset.single_le_sum
      (f := fun k : ℕ ↦ (θ₂ ^ (k * t))⁻¹ * (δ⁻¹ * (θ₀ ^ t) ^ k))
      (fun k _ ↦ mul_nonneg (inv_nonneg.mpr (pow_nonneg hθ₂.le _))
        (mul_nonneg (inv_nonneg.mpr hδ.le) (pow_nonneg (pow_nonneg hQ.theta0_pos.le t) k)))
      (Finset.mem_range.mpr hn₀)
    have h0 : (θ₂ ^ (0 * t))⁻¹ * (δ⁻¹ * (θ₀ ^ t) ^ 0) = δ⁻¹ := by simp
    rw [h0] at hle; exact (inv_pos.mpr hδ).trans_le hle
  refine ⟨C_phi, hC_pos, fun x ↦ ?_⟩
  rw [phi2Fun_def]; dsimp [C_phi, S]; rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (inv_nonneg.mpr hS.le)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg hθ₂.le _))
  have hind_le : ∀ y : E, K.indicator (fun _ ↦ (1 : ℝ)) y ≤ δ⁻¹ * η y := fun y ↦ by
    by_cases hyK : y ∈ K
    · rw [Set.indicator_of_mem hyK]
      calc
        (1 : ℝ) = δ⁻¹ * δ := (inv_mul_cancel₀ hδ.ne').symm
        _ ≤ δ⁻¹ * η y := mul_le_mul_of_nonneg_left (hK_sub hyK).2.1 (inv_nonneg.mpr hδ.le)
    · rw [Set.indicator_of_notMem hyK]
      exact mul_nonneg (inv_nonneg.mpr hδ.le) (hQ.eta_nonneg y)
  have hInt_ind : Integrable (K.indicator (fun _ ↦ (1 : ℝ))) ((P ^ (k * t)) x) :=
    hQ.periodic.subMarkov.integrable_of_bdd (k * t) x (measurable_const.indicator hK)
      (M := 1) (fun y ↦ by by_cases hy : y ∈ K <;> simp [hy])
  calc
    qStepOp P t k (K.indicator (fun _ ↦ (1 : ℝ))) x ≤
        qStepOp P t k (fun y ↦ δ⁻¹ * η y) x := by
      rw [qStepOp_def, qStepOp_def]
      exact semigrpOp_mono hInt_ind ((hQ.integrable_eta_pow (k * t) x).const_mul δ⁻¹) hind_le
    _ = δ⁻¹ * qStepOp P t k η x := by
      rw [qStepOp_def, qStepOp_def]; exact semigrpOp_const_mul P (k * t) δ⁻¹ η x
    _ = δ⁻¹ * (θ₀ ^ t) ^ k * η x := by rw [hQ.qStepOp_eta k x]; ring

/-- **Remark 3 (`\label{rem:main}`, `note_periodic_2022_10_21.tex` lines 443–482)**:
For any fixed `ε > 0`, there exist `θ₂ ∈ (0, θ₀)` with `α < (θ₀ / θ₂) ^ t * α < 1`,
`C_phi > 0`, `c_inf > 0`, and a measurable function `φ₂ : E → ℝ` satisfying:
- `0 ≤ φ₂(x) ≤ 1` for all `x ∈ E`, and `φ₂(x) = 0` for `x ∉ A_0`;
- `∃ x ∈ A_0, 0 < φ₂(x)`;
- `φ₂(x) ≤ C_phi * η(x)` for all `x ∈ E` (`\eqref{eq:phi_2<eta}`);
- `c_inf ≤ φ₂(x)` for all `x ∈ compactLevelSet A_0 V η ε`;
- `(θ₂ ^ t) ^ m * φ₂(x) ≤ qStepOp P t m φ₂ x` for all `m : ℕ` and `x ∈ E`
  (`\eqref{eq:phi_2-Lyap}`). -/
theorem rem_main_phi2 {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (θ₂ C_phi c_inf : ℝ) (φ₂ : E → ℝ),
      0 < θ₂ ∧ θ₂ < θ₀ ∧ α < (θ₀ / θ₂) ^ t * α ∧ (θ₀ / θ₂) ^ t * α < 1 ∧
      0 < C_phi ∧ 0 < c_inf ∧ Measurable φ₂ ∧
      (∀ x : E, 0 ≤ φ₂ x ∧ φ₂ x ≤ 1) ∧
      (∀ x ∉ A ⟨0, hQ.periodic.period_pos⟩, φ₂ x = 0) ∧
      (∃ x ∈ A ⟨0, hQ.periodic.period_pos⟩, 0 < φ₂ x) ∧
      (∀ x : E, φ₂ x ≤ C_phi * η x) ∧
      (∀ x ∈ compactLevelSet (A ⟨0, hQ.periodic.period_pos⟩) V η ε, c_inf ≤ φ₂ x) ∧
      (∀ m : ℕ, ∀ x : E, (θ₂ ^ t) ^ m * φ₂ x ≤ qStepOp P t m φ₂ x) := by
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel
  have : IsProbabilityMeasure ν := hQ.isProb_nu
  let A0 : Set E := A ⟨0, hQ.periodic.period_pos⟩
  have hA0_meas : MeasurableSet A0 :=
    hQ.periodic.measurableSet_part ⟨0, hQ.periodic.period_pos⟩
  rcases hQ.exists_theta2 with ⟨θ₂, hθ₂_pos, hθ₂_lt, hα_lt, hα_bar_lt⟩
  rcases hQ.exists_compactLevelSet_measureReal_pos with ⟨ε₀, hε₀_pos, hK0_pos⟩
  let δ : ℝ := min ε ε₀
  have hδ_pos : 0 < δ := lt_min hε hε₀_pos
  let K : Set E := compactLevelSet A0 V η δ
  have hK_meas : MeasurableSet K :=
    measurableSet_compactLevelSet hA0_meas hQ.measurable_V hQ.measurable_eta δ
  have hK0_sub_K : compactLevelSet A0 V η ε₀ ⊆ K := compactLevelSet_anti hδ_pos (min_le_right ε ε₀)
  have hK_eps_sub_K : compactLevelSet A0 V η ε ⊆ K := compactLevelSet_anti hδ_pos (min_le_left ε ε₀)
  have hK_pos : 0 < ν.real K := hK0_pos.trans_le (measureReal_mono hK0_sub_K)
  rcases hQ.exists_qStepOp_indicator_ge hθ₂_pos hθ₂_lt hδ_pos hK_meas Subset.rfl hK_pos with
    ⟨n₀, hn₀, h_n0⟩
  rcases hQ.phi2Fun_le_mul_eta hn₀ hθ₂_pos hδ_pos hK_meas Subset.rfl with
    ⟨C_phi, hC_phi_pos, hle_eta⟩
  let c_inf : ℝ := (∑ k ∈ Finset.range n₀, (θ₂ ^ (k * t))⁻¹)⁻¹
  have hc_inf_pos : 0 < c_inf := inv_pos.mpr (phi2Norm_pos hn₀ hθ₂_pos)
  rcases nonempty_of_measureReal_ne_zero hK_pos.ne' with ⟨x₀, hx₀⟩
  refine ⟨θ₂, C_phi, c_inf, phi2Fun P t n₀ θ₂ K, hθ₂_pos, hθ₂_lt, hα_lt, hα_bar_lt, hC_phi_pos,
    hc_inf_pos, measurable_phi2Fun P t n₀ θ₂ hK_meas,
    fun x ↦ ⟨phi2Fun_nonneg P t n₀ hθ₂_pos K x,
      hQ.periodic.subMarkov.phi2Fun_le_one t n₀ hθ₂_pos hK_meas x⟩,
    fun x hx ↦ hQ.periodic.phi2Fun_eq_zero_outside n₀ θ₂ (compactLevelSet_subset A0 V η δ) hx,
    ⟨x₀, hx₀.1, hc_inf_pos.trans_le (le_phi2Fun_of_mem P t hn₀ hθ₂_pos hK_meas hx₀)⟩, hle_eta,
    fun x hx ↦ le_phi2Fun_of_mem P t hn₀ hθ₂_pos hK_meas (hK_eps_sub_K hx),
    fun m x ↦ hQ.periodic.subMarkov.phi2Fun_lyapunov t hn₀ hθ₂_pos hK_meas h_n0 m x⟩

/-! ### Part 2: Theorem 3.2 (`\label{thm:QLD-periodic}`) -/

/-- The periodic limiting expectation functional
`\frac{\sum_{i = 0}^{t - 1} (\mu|_{A_i} P_{t - i} \eta) \nu P_{i + j} f}
  {\sum_{i = 0}^{t - 1} (\mu|_{A_i} P_{t - i} \eta) \nu P_{i + j} \mathbbm{1}_E}`
appearing in Theorem 3.2 (`note_periodic_2022_10_21.tex`, lines 417–418 & 436–437). -/
noncomputable def periodicLimitPair (P : Kernel E E) (t : ℕ) (A : Fin t → Set E)
    (η : E → ℝ) (ν μ : Measure E) (j : Fin t) (f : E → ℝ) : ℝ :=
  (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η *
    measureSemigrpPair P (i.1 + j.1) ν f) /
  (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η *
    measureSemigrpPair P (i.1 + j.1) ν (fun _ ↦ (1 : ℝ)))

/-- Definitional equality for `periodicLimitPair`. -/
theorem periodicLimitPair_def (P : Kernel E E) (t : ℕ) (A : Fin t → Set E)
    (η : E → ℝ) (ν μ : Measure E) (j : Fin t) (f : E → ℝ) :
    periodicLimitPair P t A η ν μ j f =
      (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η *
        measureSemigrpPair P (i.1 + j.1) ν f) /
      (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η *
        measureSemigrpPair P (i.1 + j.1) ν (fun _ ↦ (1 : ℝ))) := by rfl

/-- The conditional expectation functional `\frac{\mu P_m f}{\mu P_m \mathbbm{1}_E}` at time `m`
given non-absorption (`note_periodic_2022_10_21.tex`, line 417). -/
noncomputable def condSemigrpPair (P : Kernel E E) (m : ℕ) (μ : Measure E) (f : E → ℝ) : ℝ :=
  measureSemigrpPair P m μ f / measureSemigrpPair P m μ (fun _ ↦ (1 : ℝ))

/-- Definitional equality for `condSemigrpPair`. -/
theorem condSemigrpPair_def (P : Kernel E E) (m : ℕ) (μ : Measure E) (f : E → ℝ) :
    condSemigrpPair P m μ f =
      measureSemigrpPair P m μ f / measureSemigrpPair P m μ (fun _ ↦ (1 : ℝ)) := by rfl

/-- Antitonicity of the survival probability `semigrpOp P m 1_E(x)` in the time step `m : ℕ` for a
sub-Markov kernel `P`. -/
theorem IsSubMarkovKernel.semigrpOp_const_one_anti {P : Kernel E E} (hP : IsSubMarkovKernel P)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (x : E) :
    semigrpOp P m₂ (fun _ ↦ (1 : ℝ)) x ≤ semigrpOp P m₁ (fun _ ↦ (1 : ℝ)) x := by
  have : IsFiniteKernel P := hP.isFiniteKernel
  have hadd : m₂ = m₁ + (m₂ - m₁) := (Nat.add_sub_of_le hm).symm
  have hInt1 : ∀ k y, Integrable (fun _ : E ↦ (1 : ℝ)) ((P ^ k) y) := fun k y ↦
    hP.integrable_of_bdd k y (measurable_const (a := (1 : ℝ))) (M := 1) (fun _ ↦ by simp)
  rw [hadd, semigrpOp_add_steps m₁ (m₂ - m₁) (hInt1 (m₁ + (m₂ - m₁)) x)]
  exact semigrpOp_mono (integrable_semigrpOp_of_add m₁ (m₂ - m₁) (hInt1 (m₁ + (m₂ - m₁)) x))
    (hInt1 m₁ x) (hP.semigrpOp_const_one_le_one (m₂ - m₁))

private theorem measureSemigrpPair_nonneg (P : Kernel E E) (n : ℕ) (μ : Measure E)
    {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ measureSemigrpPair P n μ f := by
  rw [measureSemigrpPair_def]; exact integral_nonneg fun x ↦ semigrpOp_nonneg n hf x

/-- Lower bound `\nu P_m \mathbbm{1}_E ≥ \theta_0^{2 t}` for all `m ≤ 2 * t`
(`note_periodic_2022_10_21.tex`, line 501). -/
theorem HasAperiodicQEstimate.measureSemigrpPair_const_one_nu_ge_of_le {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {m : ℕ} (hm : m ≤ 2 * t) :
    θ₀ ^ (2 * t) ≤ measureSemigrpPair P m ν (fun _ ↦ (1 : ℝ)) := by
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel
  have : IsProbabilityMeasure ν := hQ.isProb_nu
  have h2t : measureSemigrpPair P (2 * t) ν (fun _ ↦ (1 : ℝ)) = θ₀ ^ (2 * t) := by
    have h1 := hQ.measureSemigrpPair_mul_t_nu 2 (measurable_const (a := (1 : ℝ)))
      (fun x hx ↦ by simpa using hQ.one_le_V x hx)
    rw [h1, integral_const, probReal_univ, smul_eq_mul, mul_one, mul_one, ← pow_mul, Nat.mul_comm]
  rw [← h2t, measureSemigrpPair_def, measureSemigrpPair_def]
  have hInt : ∀ k : ℕ, Integrable (semigrpOp P k (fun _ ↦ (1 : ℝ))) ν := fun k ↦ by
    refine Integrable.of_bound
      (measurable_semigrpOp P k (measurable_const (a := (1 : ℝ)))).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (semigrpOp_nonneg k (fun _ ↦ zero_le_one) x)]
    exact hQ.periodic.subMarkov.semigrpOp_const_one_le_one k x
  exact integral_mono (hInt (2 * t)) (hInt m) (hQ.periodic.subMarkov.semigrpOp_const_one_anti hm)

/-- Lower bound `\nu P_{i + j} \mathbbm{1}_E ≥ \theta_0^{2 t}` for all `i, j : Fin t`
(`note_periodic_2022_10_21.tex`, line 501). -/
theorem HasAperiodicQEstimate.measureSemigrpPair_const_one_nu_ge {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (i j : Fin t) :
    θ₀ ^ (2 * t) ≤ measureSemigrpPair P (i.1 + j.1) ν (fun _ ↦ (1 : ℝ)) :=
  hQ.measureSemigrpPair_const_one_nu_ge_of_le (by omega)

/-- Upper bound `|\nu P_{i + j} f| ≤ \int V \, d\nu` for all `i, j : Fin t` and
`f ∈ \mathcal{B}_V` (`note_periodic_2022_10_21.tex`, lines 521–525 & 539). -/
theorem HasAperiodicQEstimate.abs_measureSemigrpPair_nu_le {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {f : E → ℝ} (hf : memBV P t A V f) (i j : Fin t) :
    |measureSemigrpPair P (i.1 + j.1) ν f| ≤ ∫ y, V y ∂ν := by
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel
  rcases (memBV_iff P t A V f).mp hf with ⟨ht, hf_meas, hf_int, hf_BV⟩
  let i₀ : Fin t := ⟨0, ht⟩
  have hA0_ae : ∀ᵐ x ∂ν, x ∈ A i₀ := ae_iff.mpr hQ.nu_support_A0
  have h_part : ∀ r : Fin t,
      |∫ x, semigrpOp P r.1 ((A r).indicator f) x ∂ν| ≤ ∫ y, V y ∂ν := fun r ↦ by
    let g : E → ℝ := semigrpOp P r.1 ((A r).indicator f)
    have hg_meas : Measurable g :=
      measurable_semigrpOp P r.1 (hf_meas.indicator (hQ.periodic.measurableSet_part r))
    have hg_ae : ∀ᵐ x ∂ν, ‖g x‖ ≤ V x := by
      filter_upwards [hA0_ae] with x hx; rw [Real.norm_eq_abs]; exact hf_BV r x hx
    have hg_int : Integrable g ν := hQ.integrable_V_nu.mono' hg_meas.aestronglyMeasurable hg_ae
    have hnorm : |∫ x, g x ∂ν| ≤ ∫ x, |g x| ∂ν := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g
    exact hnorm.trans (integral_mono_ae hg_int.norm hQ.integrable_V_nu hg_ae)
  by_cases hij : i.1 + j.1 < t
  · let r : Fin t := ⟨i.1 + j.1, hij⟩
    have hidx : cyclicIndex hQ.periodic (i₀.1 + r.1) = r := by rw [Nat.zero_add, cyclicIndex_coe]
    have hpair := hQ.periodic.measureSemigrpPair_eq_indicator_cyclicIndex r.1 i₀ hQ.nu_support_A0 f
    rw [hidx] at hpair; change |measureSemigrpPair P r.1 ν f| ≤ ∫ y, V y ∂ν
    rw [hpair, measureSemigrpPair_def]; exact h_part r
  · have hlt : i.1 + j.1 - t < t := by omega
    let r : Fin t := ⟨i.1 + j.1 - t, hlt⟩
    have htr : t + r.1 = i.1 + j.1 := by dsimp [r]; omega
    let g : E → ℝ := semigrpOp P r.1 ((A r).indicator f)
    have hg_meas : Measurable g :=
      measurable_semigrpOp P r.1 (hf_meas.indicator (hQ.periodic.measurableSet_part r))
    have hInt_ind : ∀ m z, Integrable ((A r).indicator f) ((P ^ m) z) := fun m z ↦
      (hf_int m z).indicator (hQ.periodic.measurableSet_part r)
    have hpair_eq : measureSemigrpPair P (i.1 + j.1) ν f = θ₀ ^ t * ∫ x, g x ∂ν := by
      rw [← hQ.measureSemigrpPair_t_nu hg_meas (hf_BV r)]
      have hcomp_nu : measureSemigrpPair P t ν g =
          measureSemigrpPair P (t + r.1) ν ((A r).indicator f) := by
        rw [measureSemigrpPair_def, measureSemigrpPair_def]
        exact integral_congr_ae (Eventually.of_forall fun z ↦
          (semigrpOp_add_steps t r.1 (hInt_ind (t + r.1) z)).symm)
      have hidx_tr : cyclicIndex hQ.periodic (i₀.1 + (t + r.1)) = r := by
        rw [Nat.zero_add, Nat.add_comm t r.1, cyclicIndex_add_period, cyclicIndex_coe]
      have hpair_tr :=
        hQ.periodic.measureSemigrpPair_eq_indicator_cyclicIndex (t + r.1) i₀ hQ.nu_support_A0 f
      rw [hidx_tr] at hpair_tr; rw [hcomp_nu, ← hpair_tr, htr]
    rw [hpair_eq, abs_mul, abs_of_pos (pow_pos hQ.theta0_pos t)]
    simpa using mul_le_mul (pow_le_one₀ hQ.theta0_pos.le hQ.theta0_le_one) (h_part r)
      (abs_nonneg _) zero_le_one

/-- Uniform bound `|periodicLimitPair P t A η ν μ j f| ≤ (∫ y, V y ∂ν) / θ₀ ^ (2 * t)` for all
`f ∈ \mathcal{B}_V` (`note_periodic_2022_10_21.tex`, line 539). -/
theorem HasAperiodicQEstimate.abs_periodicLimitPair_le {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    (μ : Measure E) (j : Fin t) {f : E → ℝ} (hf : memBV P t A V f) :
    |periodicLimitPair P t A η ν μ j f| ≤ (∫ y, V y ∂ν) / θ₀ ^ (2 * t) := by
  let w : Fin t → ℝ := fun i ↦ measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η
  have hw_nonneg : ∀ i : Fin t, 0 ≤ w i := fun i ↦
    measureSemigrpPair_nonneg P (t - i.1) (μ.restrict (A i)) hQ.eta_nonneg
  have hθ2t_pos : 0 < θ₀ ^ (2 * t) := pow_pos hQ.theta0_pos (2 * t)
  have hV_nonneg : 0 ≤ ∫ y, V y ∂ν := integral_nonneg hQ.V_nonneg
  rw [periodicLimitPair_def]
  change |(∑ i : Fin t, w i * measureSemigrpPair P (i.1 + j.1) ν f) /
    (∑ i : Fin t, w i * measureSemigrpPair P (i.1 + j.1) ν (fun _ ↦ (1 : ℝ)))| ≤ _
  have hnum : |∑ i : Fin t, w i * measureSemigrpPair P (i.1 + j.1) ν f| ≤
      (∫ y, V y ∂ν) * ∑ i : Fin t, w i := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hw_nonneg i), mul_comm (∫ y, V y ∂ν) (w i)]
    exact mul_le_mul_of_nonneg_left (hQ.abs_measureSemigrpPair_nu_le hf i j) (hw_nonneg i)
  have hden : θ₀ ^ (2 * t) * (∑ i : Fin t, w i) ≤
      ∑ i : Fin t, w i * measureSemigrpPair P (i.1 + j.1) ν (fun _ ↦ (1 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm (θ₀ ^ (2 * t)) (w i)]
    exact mul_le_mul_of_nonneg_left (hQ.measureSemigrpPair_const_one_nu_ge i j) (hw_nonneg i)
  by_cases hsum : (∑ i : Fin t, w i) ≤ 0
  · have hnum0 : |∑ i : Fin t, w i * measureSemigrpPair P (i.1 + j.1) ν f| = 0 :=
      le_antisymm (hnum.trans (mul_nonpos_of_nonneg_of_nonpos hV_nonneg hsum)) (abs_nonneg _)
    rw [abs_div, hnum0, zero_div]; exact div_nonneg hV_nonneg hθ2t_pos.le
  · have hsum_pos : 0 < ∑ i : Fin t, w i := not_le.mp hsum
    have hden_pos : 0 < ∑ i : Fin t,
        w i * measureSemigrpPair P (i.1 + j.1) ν (fun _ ↦ (1 : ℝ)) :=
      (mul_pos hθ2t_pos hsum_pos).trans_le hden
    rw [abs_div, abs_of_pos hden_pos]
    calc
      |∑ i : Fin t, w i * measureSemigrpPair P (i.1 + j.1) ν f| /
          (∑ i : Fin t, w i * measureSemigrpPair P (i.1 + j.1) ν (fun _ ↦ (1 : ℝ))) ≤
          ((∫ y, V y ∂ν) * ∑ i : Fin t, w i) / (θ₀ ^ (2 * t) * ∑ i : Fin t, w i) :=
        div_le_div₀ (mul_nonneg hV_nonneg hsum_pos.le) hnum (mul_pos hθ2t_pos hsum_pos) hden
      _ = (∫ y, V y ∂ν) / θ₀ ^ (2 * t) :=
        mul_div_mul_right (∫ y, V y ∂ν) (θ₀ ^ (2 * t)) hsum_pos.ne'

/-- Pointwise lower bound on `(θ₀ ^ (n * t + j.1))⁻¹ * semigrpOp P (n * t + j.1) 1_E(x)` for
`x ∈ A k` via step `n + 1` of `\eqref{eq:lemme-note}` (`note_periodic_2022_10_21.tex`,
lines 511–515). -/
private theorem inv_theta0_mul_semigrpOp_const_one_ge {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    (n : ℕ) (j k : Fin t) {x : E} (hx : x ∈ A k) :
    θ₀ ^ (2 * t) * semigrpOp P (t - k.1) η x - C_Q * α ^ n * semigrpOp P (t - k.1) V x ≤
      (θ₀ ^ (n * t + j.1))⁻¹ * semigrpOp P (n * t + j.1) (fun _ ↦ (1 : ℝ)) x := by
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel
  have : IsProbabilityMeasure ν := hQ.isProb_nu
  let i₀ : Fin t := ⟨0, hQ.periodic.period_pos⟩
  let oneF : E → ℝ := fun _ ↦ (1 : ℝ)
  have hle_steps : n * t + j.1 ≤ (t - k.1) + (n + 1) * t := by
    have := k.2; have := j.2; have h1 : (n + 1) * t = n * t + t := Nat.succ_mul n t; omega
  have hInt_one : Integrable oneF ((P ^ ((t - k.1) + (n + 1) * t)) x) :=
    hQ.periodic.subMarkov.integrable_of_bdd _ x (measurable_const (a := (1 : ℝ)))
      (M := 1) (fun _ ↦ by simp [oneF])
  have hInt_qn : Integrable (qStepOp P t (n + 1) oneF) ((P ^ (t - k.1)) x) := by
    rw [qStepOp_eq_semigrpOp]; exact integrable_semigrpOp_of_add (t - k.1) ((n + 1) * t) hInt_one
  have hcompl : ((P ^ (t - k.1)) x) (A i₀)ᶜ = 0 := by
    have hidx : cyclicIndex hQ.periodic (k.1 + (t - k.1)) = i₀ := by
      ext; rw [val_cyclicIndex, Nat.add_sub_of_le k.2.le, Nat.mod_self]
    have hc := hQ.periodic.pow_apply_compl_cyclicIndex (t - k.1) k hx; rwa [hidx] at hc
  have hq_ae : ∀ᵐ y ∂(P ^ (t - k.1)) x,
      η y - C_Q * α ^ n * V y ≤ (θ₀ ^ ((n + 1) * t))⁻¹ * qStepOp P t (n + 1) oneF y := by
    filter_upwards [ae_iff.mpr hcompl] with y hy
    have hq := hQ.q_estimate oneF (measurable_const (a := (1 : ℝ)))
      (fun z hz ↦ by simpa [oneF] using hQ.one_le_V z hz) (n + 1) y hy
    have hint1 : ∫ z, oneF z ∂ν = 1 := by simp [oneF]
    rw [hint1, mul_one] at hq
    have hlow := neg_le_of_abs_le hq
    have hα_le : C_Q * α ^ (n + 1) * V y ≤ C_Q * α ^ n * V y :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hQ.alpha_pos.le hQ.alpha_lt_one.le
          (Nat.le_succ n)) hQ.C_Q_nonneg) (hQ.V_nonneg y)
    linarith
  have hstep1 : semigrpOp P (t - k.1) η x - C_Q * α ^ n * semigrpOp P (t - k.1) V x ≤
      (θ₀ ^ ((n + 1) * t))⁻¹ * semigrpOp P ((t - k.1) + (n + 1) * t) oneF x := by
    have hlhs : semigrpOp P (t - k.1) η x - C_Q * α ^ n * semigrpOp P (t - k.1) V x =
        semigrpOp P (t - k.1) (fun y ↦ η y - C_Q * α ^ n * V y) x := by
      rw [semigrpOp_sub (hQ.integrable_eta_pow (t - k.1) x)
        ((hQ.integrable_V_pow (t - k.1) x).const_mul _), semigrpOp_const_mul]
    have hrhs : (θ₀ ^ ((n + 1) * t))⁻¹ * semigrpOp P ((t - k.1) + (n + 1) * t) oneF x =
        semigrpOp P (t - k.1) (fun y ↦ (θ₀ ^ ((n + 1) * t))⁻¹ * qStepOp P t (n + 1) oneF y) x := by
      rw [semigrpOp_const_mul, semigrpOp_add_steps (t - k.1) ((n + 1) * t) hInt_one,
        qStepOp_eq_semigrpOp]
    rw [hlhs, hrhs, semigrpOp_def, semigrpOp_def]
    exact integral_mono_ae
      ((hQ.integrable_eta_pow (t - k.1) x).sub ((hQ.integrable_V_pow (t - k.1) x).const_mul _))
      (hInt_qn.const_mul _) hq_ae
  have hθ_pos : 0 < θ₀ ^ (t - j.1) := pow_pos hQ.theta0_pos (t - j.1)
  have hθ_ge : θ₀ ^ (2 * t) ≤ θ₀ ^ (t - j.1) :=
    pow_le_pow_of_le_one hQ.theta0_pos.le hQ.theta0_le_one (by omega)
  have hθ_le : θ₀ ^ (t - j.1) ≤ 1 := pow_le_one₀ hQ.theta0_pos.le hQ.theta0_le_one
  have hpow_comb : θ₀ ^ (t - j.1) * (θ₀ ^ ((n + 1) * t))⁻¹ = (θ₀ ^ (n * t + j.1))⁻¹ := by
    have h1 : (n + 1) * t = (t - j.1) + (n * t + j.1) := by
      have := j.2; have hsucc : (n + 1) * t = n * t + t := Nat.succ_mul n t; omega
    rw [h1, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero (t - j.1) hQ.theta0_pos.ne'), one_mul]
  have hmul := mul_le_mul_of_nonneg_left hstep1 hθ_pos.le
  rw [mul_sub, ← mul_assoc (θ₀ ^ (t - j.1)) (θ₀ ^ ((n + 1) * t))⁻¹, hpow_comb] at hmul
  have hη_ge : θ₀ ^ (2 * t) * semigrpOp P (t - k.1) η x ≤
      θ₀ ^ (t - j.1) * semigrpOp P (t - k.1) η x :=
    mul_le_mul_of_nonneg_right hθ_ge (semigrpOp_nonneg _ hQ.eta_nonneg x)
  have hV_le : θ₀ ^ (t - j.1) * (C_Q * α ^ n * semigrpOp P (t - k.1) V x) ≤
      C_Q * α ^ n * semigrpOp P (t - k.1) V x :=
    mul_le_of_le_one_left
      (mul_nonneg (mul_nonneg hQ.C_Q_nonneg (pow_nonneg hQ.alpha_pos.le n))
        (semigrpOp_nonneg _ hQ.V_nonneg x)) hθ_le
  have hanti : (θ₀ ^ (n * t + j.1))⁻¹ * semigrpOp P ((t - k.1) + (n + 1) * t) oneF x ≤
      (θ₀ ^ (n * t + j.1))⁻¹ * semigrpOp P (n * t + j.1) oneF x :=
    mul_le_mul_of_nonneg_left (hQ.periodic.subMarkov.semigrpOp_const_one_anti hle_steps x)
      (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le _))
  linarith

/-- Measure-integrated lower bound on `(θ₀ ^ (n * t + j.1))⁻¹ * \mu P_{n * t + j.1} \mathbbm{1}_E`
under hypothesis `\eqref{eq:hyp-main}` (`note_periodic_2022_10_21.tex`, lines 511–517). -/
theorem HasAperiodicQEstimate.inv_theta0_mul_measureSemigrpPair_const_one_ge {P : Kernel E E}
    {t : ℕ} {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {μ : Measure E}
    (hIntV : ∀ i : Fin t, Integrable (semigrpOp P (t - i.1) V) (μ.restrict (A i)))
    (hEta_pos : 0 < ∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η)
    {n : ℕ} (hn : 1 ≤ n)
    (h_hyp : cPrimeQ t V ν θ₀ C_Q α etaRatioBound * (θ₀ ^ (4 * t))⁻¹ * α ^ n *
      ((∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) V) /
        (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η)) ≤ 1 / 2)
    (j : Fin t) :
    2⁻¹ * θ₀ ^ (2 * t) * (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η) ≤
      (θ₀ ^ (n * t + j.1))⁻¹ * measureSemigrpPair P (n * t + j.1) μ (fun _ ↦ (1 : ℝ)) := by
  let oneF : E → ℝ := fun _ ↦ (1 : ℝ)
  have hInt1 : ∀ i : Fin t, Integrable (semigrpOp P (n * t + j.1) oneF) (μ.restrict (A i)) :=
    fun i ↦ (hQ.integrable_semigrpOp_restrict i (hIntV i)).2 hQ.memBV_const_one hn j
  have hIntEta : ∀ i : Fin t, Integrable (semigrpOp P (t - i.1) η) (μ.restrict (A i)) :=
    fun i ↦ (hQ.integrable_semigrpOp_restrict i (hIntV i)).1
  have hdecomp : measureSemigrpPair P (n * t + j.1) μ oneF =
      ∑ i : Fin t, measureSemigrpPair P (n * t + j.1) (μ.restrict (A i)) oneF := by
    simp_rw [measureSemigrpPair_def]; exact hQ.periodic.integral_eq_sum_restrict μ hInt1
  have hsum_low : θ₀ ^ (2 * t) *
      (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η) -
      C_Q * α ^ n * (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) V) ≤
      (θ₀ ^ (n * t + j.1))⁻¹ * measureSemigrpPair P (n * t + j.1) μ oneF := by
    rw [hdecomp, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [measureSemigrpPair_def, measureSemigrpPair_def, measureSemigrpPair_def,
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((hIntEta i).const_mul _) ((hIntV i).const_mul _)]
    refine integral_mono_ae
      (((hIntEta i).const_mul _).sub ((hIntV i).const_mul _)) ((hInt1 i).const_mul _) ?_
    filter_upwards [ae_restrict_mem (hQ.periodic.measurableSet_part i)] with x hx
    exact inv_theta0_mul_semigrpOp_const_one_ge hQ n j i hx
  have hCQ_le : C_Q ≤ cPrimeQ t V ν θ₀ C_Q α etaRatioBound * (θ₀ ^ (2 * t))⁻¹ := by
    rw [cPrimeQ_def]
    have hθ_ge : 1 ≤ (θ₀ ^ (2 * t))⁻¹ :=
      one_le_inv_iff₀.mpr ⟨pow_pos hQ.theta0_pos (2 * t),
        pow_le_one₀ hQ.theta0_pos.le hQ.theta0_le_one⟩
    have hM_ge : 1 ≤ etaRatioBound * (∫ y, V y ∂ν) + C_Q * α := hQ.one_le_lyapunovConst
    have hfac_ge : 1 ≤ (θ₀ ^ (2 * t))⁻¹ *
        (etaRatioBound * (∫ y, V y ∂ν) + C_Q * α) ^ 2 * (θ₀ ^ (2 * t))⁻¹ := by
      have hsq : 1 ≤ (etaRatioBound * (∫ y, V y ∂ν) + C_Q * α) ^ 2 := by nlinarith
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hθ_ge hsq) hθ_ge
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hfac_ge hQ.C_Q_nonneg
  have hSV_nonneg : 0 ≤ ∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) V :=
    Finset.sum_nonneg fun i _ ↦
      measureSemigrpPair_nonneg P (t - i.1) (μ.restrict (A i)) hQ.V_nonneg
  have hCQ_term : C_Q * α ^ n *
      (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) V) ≤
      cPrimeQ t V ν θ₀ C_Q α etaRatioBound * (θ₀ ^ (2 * t))⁻¹ * α ^ n *
        (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) V) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCQ_le (pow_nonneg hQ.alpha_pos.le n)) hSV_nonneg
  have hθ2t_pos : 0 < θ₀ ^ (2 * t) := pow_pos hQ.theta0_pos (2 * t)
  have hmul_hyp := mul_le_mul_of_nonneg_right h_hyp (mul_pos hθ2t_pos hEta_pos).le
  have hpow4 : (θ₀ ^ (4 * t))⁻¹ * θ₀ ^ (2 * t) = (θ₀ ^ (2 * t))⁻¹ := by
    have h4 : 4 * t = 2 * t + 2 * t := by ring
    rw [h4, pow_add, mul_inv, inv_mul_cancel_right₀ hθ2t_pos.ne']
  have h_hyp_expanded : cPrimeQ t V ν θ₀ C_Q α etaRatioBound * (θ₀ ^ (2 * t))⁻¹ * α ^ n *
      (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) V) ≤
      2⁻¹ * θ₀ ^ (2 * t) *
        (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η) := by
    have hId : cPrimeQ t V ν θ₀ C_Q α etaRatioBound * (θ₀ ^ (4 * t))⁻¹ * α ^ n *
        ((∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) V) /
          (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η)) *
        (θ₀ ^ (2 * t) * (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η)) =
        cPrimeQ t V ν θ₀ C_Q α etaRatioBound * ((θ₀ ^ (4 * t))⁻¹ * θ₀ ^ (2 * t)) * α ^ n *
          (((∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) V) /
            (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η)) *
            (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η)) := by ring
    rw [hId, hpow4, div_mul_cancel₀ _ hEta_pos.ne'] at hmul_hyp; linarith
  linarith

/-- **Theorem 3.2, Part 2 (`\label{thm:QLD-periodic}`, `\eqref{eq:main-2}` under
`\eqref{eq:hyp-main}`, `note_periodic_2022_10_21.tex` lines 426–440 & 483–533)**:
There exists a constant `C' ≥ 0` (independent of `n`, `μ`, `f`, `j`) such that for every measure
`μ : Measure E` with `∀ i : Fin t, Integrable (semigrpOp P (t - i.1) V) (μ.restrict (A i))` and
`0 < ∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η`, every `n ≥ 1` satisfying
`\eqref{eq:hyp-main}`, every `f ∈ \mathcal{B}_V`, and every `j : Fin t`,
`|condSemigrpPair P (n * t + j.1) μ f - periodicLimitPair P t A η ν μ j f| ≤
  C' * α ^ n * ((∑ i, μ|_{A_i} P_{t - i} V) / (∑ i, μ|_{A_i} P_{t - i} η))`. -/
theorem thm_QLD_periodic_large_n {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ (μ : Measure E),
        (∀ i : Fin t, Integrable (semigrpOp P (t - i.1) V) (μ.restrict (A i))) →
        0 < (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η) →
        ∀ (n : ℕ), 1 ≤ n →
          cPrimeQ t V ν θ₀ C_Q α etaRatioBound * (θ₀ ^ (4 * t))⁻¹ * α ^ n *
            ((∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) V) /
              (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η)) ≤ 1 / 2 →
          ∀ (f : E → ℝ), memBV P t A V f → ∀ (j : Fin t),
            |condSemigrpPair P (n * t + j.1) μ f - periodicLimitPair P t A η ν μ j f| ≤
              C' * α ^ n *
                ((∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) V) /
                  (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η)) := by
  have hθ2t_pos : 0 < θ₀ ^ (2 * t) := pow_pos hQ.theta0_pos (2 * t)
  have hV_nonneg : 0 ≤ ∫ y, V y ∂ν := integral_nonneg hQ.V_nonneg
  let L_max : ℝ := (∫ y, V y ∂ν) / θ₀ ^ (2 * t)
  have hL_nonneg : 0 ≤ L_max := div_nonneg hV_nonneg hθ2t_pos.le
  let C' : ℝ := 2 * (1 + L_max) * (cPrimeQ t V ν θ₀ C_Q α etaRatioBound / α) * (θ₀ ^ (2 * t))⁻¹
  have hC'_nonneg : 0 ≤ C' := by
    dsimp [C']; have := hQ.cPrimeQ_nonneg; have := hQ.alpha_pos; positivity
  refine ⟨C', hC'_nonneg, fun μ hIntV hEta_pos n hn h_hyp f hf j ↦ ?_⟩
  let S_η : ℝ := ∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η
  let S_V : ℝ := ∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) V
  let a : ℝ := (θ₀ ^ (n * t + j.1))⁻¹ * measureSemigrpPair P (n * t + j.1) μ f
  let b : ℝ := (θ₀ ^ (n * t + j.1))⁻¹ * measureSemigrpPair P (n * t + j.1) μ (fun _ ↦ (1 : ℝ))
  let a₀ : ℝ := (θ₀ ^ (t + j.1))⁻¹ * ∑ i : Fin t,
    measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η * measureSemigrpPair P (i.1 + j.1) ν f
  let b₀ : ℝ := (θ₀ ^ (t + j.1))⁻¹ * ∑ i : Fin t,
    measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η *
      measureSemigrpPair P (i.1 + j.1) ν (fun _ ↦ (1 : ℝ))
  let err : ℝ := (cPrimeQ t V ν θ₀ C_Q α etaRatioBound / α) * α ^ n * S_V
  have herr_eq : cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) * S_V = err := by
    dsimp [err]; have hn_eq : n = n - 1 + 1 := (Nat.sub_add_cancel hn).symm
    conv_rhs => rw [hn_eq, pow_succ]
    have hα_ne : α ≠ 0 := hQ.alpha_pos.ne'; field_simp [hα_ne]
  have ha_err : |a - a₀| ≤ err := herr_eq ▸ thm_eta_periodic_measure hQ hIntV hf hn j
  have hb_err : |b - b₀| ≤ err :=
    herr_eq ▸ thm_eta_periodic_measure hQ hIntV hQ.memBV_const_one hn j
  have hb_ge : 2⁻¹ * θ₀ ^ (2 * t) * S_η ≤ b :=
    hQ.inv_theta0_mul_measureSemigrpPair_const_one_ge hIntV hEta_pos hn h_hyp j
  have hb_pos : 0 < b := (by positivity : 0 < 2⁻¹ * θ₀ ^ (2 * t) * S_η).trans_le hb_ge
  have hb₀_pos : 0 < b₀ := by
    refine mul_pos (inv_pos.mpr (pow_pos hQ.theta0_pos _)) ?_
    have hlow : θ₀ ^ (2 * t) * S_η ≤ ∑ i : Fin t,
        measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η *
          measureSemigrpPair P (i.1 + j.1) ν (fun _ ↦ (1 : ℝ)) := by
      dsimp [S_η]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_comm (θ₀ ^ (2 * t))]
      exact mul_le_mul_of_nonneg_left (hQ.measureSemigrpPair_const_one_nu_ge i j)
        (measureSemigrpPair_nonneg P (t - i.1) (μ.restrict (A i)) hQ.eta_nonneg)
    exact (mul_pos hθ2t_pos hEta_pos).trans_le hlow
  have hcond_eq : condSemigrpPair P (n * t + j.1) μ f = a / b := by
    rw [condSemigrpPair_def]
    exact (mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ hQ.theta0_pos.ne'))).symm
  have hlim_eq : periodicLimitPair P t A η ν μ j f = a₀ / b₀ := by
    rw [periodicLimitPair_def]
    exact (mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ hQ.theta0_pos.ne'))).symm
  have hlim_le : |a₀ / b₀| ≤ L_max := hlim_eq ▸ hQ.abs_periodicLimitPair_le μ j hf
  have hquot_id : a / b - a₀ / b₀ = ((a - a₀) - (a₀ / b₀) * (b - b₀)) / b := by
    have hb_ne : b ≠ 0 := hb_pos.ne'; have hb₀_ne : b₀ ≠ 0 := hb₀_pos.ne'
    field_simp [hb_ne, hb₀_ne]; ring
  rw [hcond_eq, hlim_eq, hquot_id, abs_div, abs_of_pos hb_pos]
  have hnum_le : |(a - a₀) - (a₀ / b₀) * (b - b₀)| ≤ (1 + L_max) * err := by
    calc
      |(a - a₀) - (a₀ / b₀) * (b - b₀)| ≤ |a - a₀| + |(a₀ / b₀) * (b - b₀)| := abs_sub _ _
      _ = |a - a₀| + |a₀ / b₀| * |b - b₀| := by rw [abs_mul]
      _ ≤ err + L_max * err :=
        add_le_add ha_err (mul_le_mul hlim_le hb_err (abs_nonneg _) hL_nonneg)
      _ = (1 + L_max) * err := by ring
  have herr_nonneg : 0 ≤ err := (abs_nonneg _).trans ha_err
  calc
    |(a - a₀) - (a₀ / b₀) * (b - b₀)| / b ≤ ((1 + L_max) * err) / (2⁻¹ * θ₀ ^ (2 * t) * S_η) :=
      div_le_div₀ (mul_nonneg (by linarith) herr_nonneg) hnum_le
        (by positivity : 0 < 2⁻¹ * θ₀ ^ (2 * t) * S_η) hb_ge
    _ = C' * α ^ n * (S_V / S_η) := by dsimp [C', err]; ring

/-- Lower bound on `\mu P_{n * t + j.1} \mathbbm{1}_E` via a Lyapunov sub-eigenfunction `φ₂`
(`note_periodic_2022_10_21.tex`, lines 541–548). -/
private theorem measureSemigrpPair_const_one_ge_of_lyapunov {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} (hP : IsPeriodicSubMarkov P t A)
    {θ₂ : ℝ} {φ₂ : E → ℝ} (hφ₂_meas : Measurable φ₂)
    (hφ₂_bounds : ∀ x : E, 0 ≤ φ₂ x ∧ φ₂ x ≤ 1)
    (hφ₂_lyap : ∀ m : ℕ, ∀ x : E, (θ₂ ^ t) ^ m * φ₂ x ≤ qStepOp P t m φ₂ x) (μ : Measure E)
    (hInt_phi2 : ∀ i : Fin t, Integrable (semigrpOp P (t - i.1) φ₂) (μ.restrict (A i)))
    (n : ℕ) (j : Fin t)
    (hInt1 : ∀ i : Fin t,
      Integrable (semigrpOp P (n * t + j.1) (fun _ ↦ (1 : ℝ))) (μ.restrict (A i))) :
    (θ₂ ^ t) ^ (n + 1) * (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) φ₂) ≤
      measureSemigrpPair P (n * t + j.1) μ (fun _ ↦ (1 : ℝ)) := by
  have : IsFiniteKernel P := hP.subMarkov.isFiniteKernel
  let oneF : E → ℝ := fun _ ↦ (1 : ℝ)
  have hdecomp : measureSemigrpPair P (n * t + j.1) μ oneF =
      ∑ i : Fin t, measureSemigrpPair P (n * t + j.1) (μ.restrict (A i)) oneF := by
    simp_rw [measureSemigrpPair_def]; exact hP.integral_eq_sum_restrict μ hInt1
  rw [hdecomp, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [measureSemigrpPair_def, measureSemigrpPair_def, ← integral_const_mul]
  refine integral_mono ((hInt_phi2 i).const_mul _) (hInt1 i) fun x ↦ ?_
  have hle_steps : n * t + j.1 ≤ (t - i.1) + (n + 1) * t := by
    have := i.2; have := j.2; have h1 : (n + 1) * t = n * t + t := Nat.succ_mul n t; omega
  have hφ₂_bdd : ∀ y, |φ₂ y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (hφ₂_bounds y).1]; exact (hφ₂_bounds y).2
  have hInt_φ₂_add : Integrable φ₂ ((P ^ ((t - i.1) + (n + 1) * t)) x) :=
    hP.subMarkov.integrable_of_bdd _ x hφ₂_meas hφ₂_bdd
  have hInt_one_add : Integrable oneF ((P ^ ((t - i.1) + (n + 1) * t)) x) :=
    hP.subMarkov.integrable_of_bdd _ x (measurable_const (a := (1 : ℝ))) (M := 1)
      (fun _ ↦ by simp [oneF])
  have hInt_qn : Integrable (qStepOp P t (n + 1) φ₂) ((P ^ (t - i.1)) x) := by
    rw [qStepOp_eq_semigrpOp]; exact integrable_semigrpOp_of_add (t - i.1) ((n + 1) * t) hInt_φ₂_add
  have hInt_φ₂_ti : Integrable φ₂ ((P ^ (t - i.1)) x) :=
    hP.subMarkov.integrable_of_bdd _ x hφ₂_meas hφ₂_bdd
  calc
    (θ₂ ^ t) ^ (n + 1) * semigrpOp P (t - i.1) φ₂ x =
        semigrpOp P (t - i.1) (fun y ↦ (θ₂ ^ t) ^ (n + 1) * φ₂ y) x :=
      (semigrpOp_const_mul P (t - i.1) ((θ₂ ^ t) ^ (n + 1)) φ₂ x).symm
    _ ≤ semigrpOp P (t - i.1) (qStepOp P t (n + 1) φ₂) x :=
      semigrpOp_mono (hInt_φ₂_ti.const_mul _) hInt_qn (hφ₂_lyap (n + 1))
    _ = semigrpOp P ((t - i.1) + (n + 1) * t) φ₂ x := by
      rw [qStepOp_eq_semigrpOp]
      exact (semigrpOp_add_steps (t - i.1) ((n + 1) * t) hInt_φ₂_add).symm
    _ ≤ semigrpOp P ((t - i.1) + (n + 1) * t) oneF x :=
      semigrpOp_mono hInt_φ₂_add hInt_one_add (fun y ↦ (hφ₂_bounds y).2)
    _ ≤ semigrpOp P (n * t + j.1) oneF x := hP.subMarkov.semigrpOp_const_one_anti hle_steps x

/-- **Theorem 3.2, Part 1 and Remark 3 (`\label{thm:QLD-periodic}`, `\eqref{eq:main-1}`,
`\label{rem:main}`, `note_periodic_2022_10_21.tex` lines 411–422, 443–451, & 535–557)**:
For any fixed `ε > 0`, there exist constants `C ≥ 0`, `α_bar ∈ (α, 1)`, `C_phi > 0`, `c_inf > 0`,
and a measurable function `φ₂ : E → ℝ` satisfying Remark 3 (`c_inf ≤ φ₂` on
`compactLevelSet A_0 V η ε`, `0 ≤ φ₂ ≤ 1`, `φ₂ = 0` outside `A_0`, `φ₂ ≤ C_phi * η`) such that for
every measure `μ : Measure E` with `∀ i, Integrable (semigrpOp P (t - i.1) V) (μ.restrict (A i))`
and `0 < ∑ i, μ|_{A_i} P_{t - i} φ₂`, every `f ∈ \mathcal{B}_V`, every `n ≥ 1`, and every
`j : Fin t`,
`|condSemigrpPair P (n * t + j.1) μ f - periodicLimitPair P t A η ν μ j f| ≤
  C * α_bar ^ n * ((∑ i, μ|_{A_i} P_{t - i} V) / (∑ i, μ|_{A_i} P_{t - i} φ₂))`. -/
theorem thm_QLD_periodic {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C α_bar C_phi c_inf : ℝ) (φ₂ : E → ℝ),
      0 ≤ C ∧ α < α_bar ∧ α_bar < 1 ∧ 0 < C_phi ∧ 0 < c_inf ∧ Measurable φ₂ ∧
      (∀ x : E, 0 ≤ φ₂ x ∧ φ₂ x ≤ 1) ∧
      (∀ x ∉ A ⟨0, hQ.periodic.period_pos⟩, φ₂ x = 0) ∧
      (∃ x ∈ A ⟨0, hQ.periodic.period_pos⟩, 0 < φ₂ x) ∧
      (∀ x : E, φ₂ x ≤ C_phi * η x) ∧
      (∀ x ∈ compactLevelSet (A ⟨0, hQ.periodic.period_pos⟩) V η ε, c_inf ≤ φ₂ x) ∧
      ∀ (μ : Measure E),
        (∀ i : Fin t, Integrable (semigrpOp P (t - i.1) V) (μ.restrict (A i))) →
        0 < (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) φ₂) →
        ∀ (f : E → ℝ), memBV P t A V f → ∀ (n : ℕ), 1 ≤ n → ∀ (j : Fin t),
          |condSemigrpPair P (n * t + j.1) μ f - periodicLimitPair P t A η ν μ j f| ≤
            C * α_bar ^ n *
              ((∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) V) /
                (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) φ₂)) := by
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel
  rcases rem_main_phi2 hQ hε with
    ⟨θ₂, C_phi, c_inf, φ₂, hθ₂_pos, hθ₂_lt, hα_lt, hα_bar_lt, hC_phi_pos, hc_inf_pos,
      hφ₂_meas, hφ₂_bounds, hφ₂_out, hφ₂_pos, hφ₂_le_eta, hφ₂_ge_c, hφ₂_lyap⟩
  rcases thm_QLD_periodic_large_n hQ with ⟨C', hC'_nonneg, h_large_n⟩
  let α_bar : ℝ := (θ₀ / θ₂) ^ t * α
  have hθ2t_pos : 0 < θ₀ ^ (2 * t) := pow_pos hQ.theta0_pos (2 * t)
  have hV_nonneg : 0 ≤ ∫ y, V y ∂ν := integral_nonneg hQ.V_nonneg
  let L_max : ℝ := (∫ y, V y ∂ν) / θ₀ ^ (2 * t)
  have hL_nonneg : 0 ≤ L_max := div_nonneg hV_nonneg hθ2t_pos.le
  let cP : ℝ := cPrimeQ t V ν θ₀ C_Q α etaRatioBound
  have hcP_nonneg : 0 ≤ cP := hQ.cPrimeQ_nonneg
  let C_num : ℝ := (θ₀ ^ (2 * t))⁻¹ * (∫ y, V y ∂ν) * (2 * cP * (θ₀ ^ (4 * t))⁻¹) + cP / α
  let C_small : ℝ := C_num * (θ₂ ^ t)⁻¹ + L_max * (2 * cP * (θ₀ ^ (4 * t))⁻¹ * C_phi)
  let C : ℝ := max (C' * C_phi) C_small
  have hC_nonneg : 0 ≤ C := le_max_of_le_left (mul_nonneg hC'_nonneg hC_phi_pos.le)
  refine ⟨C, α_bar, C_phi, c_inf, φ₂, hC_nonneg, hα_lt, hα_bar_lt, hC_phi_pos, hc_inf_pos,
    hφ₂_meas, hφ₂_bounds, hφ₂_out, hφ₂_pos, hφ₂_le_eta, hφ₂_ge_c,
    fun μ hIntV hPhi2_pos f hf n hn j ↦ ?_⟩
  let S_φ₂ : ℝ := ∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) φ₂
  let S_η : ℝ := ∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η
  let S_V : ℝ := ∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) V
  have hIntEta : ∀ i : Fin t, Integrable (semigrpOp P (t - i.1) η) (μ.restrict (A i)) :=
    fun i ↦ (hQ.integrable_semigrpOp_restrict i (hIntV i)).1
  have hφ₂_bdd : ∀ y, |φ₂ y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (hφ₂_bounds y).1]; exact (hφ₂_bounds y).2
  have hIntPhi2 : ∀ i : Fin t, Integrable (semigrpOp P (t - i.1) φ₂) (μ.restrict (A i)) :=
    fun i ↦ by
      refine ((hIntEta i).const_mul C_phi).mono'
        (measurable_semigrpOp P (t - i.1) hφ₂_meas).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (semigrpOp_nonneg _ (fun y ↦ (hφ₂_bounds y).1) x),
        ← semigrpOp_const_mul]
      exact semigrpOp_mono (hQ.periodic.subMarkov.integrable_of_bdd _ x hφ₂_meas hφ₂_bdd)
        ((hQ.integrable_eta_pow (t - i.1) x).const_mul C_phi) hφ₂_le_eta
  have hS_φ₂_le : S_φ₂ ≤ C_phi * S_η := by
    dsimp [S_φ₂, S_η]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [measureSemigrpPair_def, measureSemigrpPair_def, ← integral_const_mul]
    refine integral_mono (hIntPhi2 i) ((hIntEta i).const_mul C_phi) fun x ↦ ?_
    rw [← semigrpOp_const_mul]
    exact semigrpOp_mono (hQ.periodic.subMarkov.integrable_of_bdd _ x hφ₂_meas hφ₂_bdd)
      ((hQ.integrable_eta_pow (t - i.1) x).const_mul C_phi) hφ₂_le_eta
  have hEta_pos : 0 < S_η := (mul_pos_iff_of_pos_left hC_phi_pos).mp (hPhi2_pos.trans_le hS_φ₂_le)
  have hSV_nonneg : 0 ≤ S_V :=
    Finset.sum_nonneg fun i _ ↦
      measureSemigrpPair_nonneg P (t - i.1) (μ.restrict (A i)) hQ.V_nonneg
  have hr_ge_one : 1 ≤ (θ₀ / θ₂) ^ t := one_le_pow₀ ((one_le_div hθ₂_pos).mpr hθ₂_lt.le)
  have hα_bar_pos : 0 < α_bar := hQ.alpha_pos.trans hα_lt
  have hα_le_α_bar : α ^ n ≤ α_bar ^ n := by
    dsimp [α_bar]; rw [mul_pow]
    exact le_mul_of_one_le_left (pow_nonneg hQ.alpha_pos.le n) (one_le_pow₀ hr_ge_one)
  have hratio_le : S_V / S_η ≤ C_phi * (S_V / S_φ₂) := by
    rw [← mul_div_assoc, ← mul_div_mul_left S_V S_η hC_phi_pos.ne']
    exact div_le_div_of_nonneg_left (mul_nonneg hC_phi_pos.le hSV_nonneg) hPhi2_pos hS_φ₂_le
  by_cases h_hyp : cP * (θ₀ ^ (4 * t))⁻¹ * α ^ n * (S_V / S_η) ≤ 1 / 2
  · calc
      |condSemigrpPair P (n * t + j.1) μ f - periodicLimitPair P t A η ν μ j f| ≤
          C' * α ^ n * (S_V / S_η) := h_large_n μ hIntV hEta_pos n hn h_hyp f hf j
      _ ≤ C' * α_bar ^ n * (C_phi * (S_V / S_φ₂)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hα_le_α_bar hC'_nonneg) hratio_le
          (div_nonneg hSV_nonneg hEta_pos.le) (mul_nonneg hC'_nonneg (pow_nonneg hα_bar_pos.le n))
      _ = (C' * C_phi) * α_bar ^ n * (S_V / S_φ₂) := by ring
      _ ≤ C * α_bar ^ n * (S_V / S_φ₂) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hα_bar_pos.le n))
          (div_nonneg hSV_nonneg hPhi2_pos.le)
  · have h_not_hyp : 1 / 2 < cP * (θ₀ ^ (4 * t))⁻¹ * α ^ n * (S_V / S_η) := not_le.mp h_hyp
    have hS_η_le : S_η ≤ 2 * cP * (θ₀ ^ (4 * t))⁻¹ * α ^ n * S_V := by
      have hmul := mul_le_mul_of_nonneg_right h_not_hyp.le (by positivity : 0 ≤ 2 * S_η)
      have hId : cP * (θ₀ ^ (4 * t))⁻¹ * α ^ n * (S_V / S_η) * (2 * S_η) =
          2 * cP * (θ₀ ^ (4 * t))⁻¹ * α ^ n * ((S_V / S_η) * S_η) := by ring
      rw [hId, div_mul_cancel₀ S_V hEta_pos.ne'] at hmul; linarith
    have h1_le_bar : 1 ≤ (2 * cP * (θ₀ ^ (4 * t))⁻¹ * C_phi) * α_bar ^ n * (S_V / S_φ₂) := by
      have h1 : 1 ≤ 2 * (cP * (θ₀ ^ (4 * t))⁻¹ * α ^ n * (S_V / S_η)) := by linarith
      have h2 : cP * (θ₀ ^ (4 * t))⁻¹ * α ^ n * (S_V / S_η) ≤
          cP * (θ₀ ^ (4 * t))⁻¹ * α_bar ^ n * (C_phi * (S_V / S_φ₂)) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hα_le_α_bar
            (mul_nonneg hcP_nonneg (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le _))))
          hratio_le (div_nonneg hSV_nonneg hEta_pos.le)
          (mul_nonneg (mul_nonneg hcP_nonneg (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le _)))
            (pow_nonneg hα_bar_pos.le n))
      linarith
    let a : ℝ := (θ₀ ^ (n * t + j.1))⁻¹ * measureSemigrpPair P (n * t + j.1) μ f
    let b : ℝ := (θ₀ ^ (n * t + j.1))⁻¹ * measureSemigrpPair P (n * t + j.1) μ (fun _ ↦ (1 : ℝ))
    let a₀ : ℝ := (θ₀ ^ (t + j.1))⁻¹ * ∑ i : Fin t,
      measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η * measureSemigrpPair P (i.1 + j.1) ν f
    have ha_err : |a - a₀| ≤ (cP / α) * α ^ n * S_V := by
      have herr_eq : cP * α ^ (n - 1) * S_V = (cP / α) * α ^ n * S_V := by
        have hn_eq : n = n - 1 + 1 := (Nat.sub_add_cancel hn).symm
        conv_rhs => rw [hn_eq, pow_succ]
        have hα_ne : α ≠ 0 := hQ.alpha_pos.ne'
        field_simp [hα_ne]
      rw [← herr_eq]; exact thm_eta_periodic_measure hQ hIntV hf hn j
    have ha₀_le : |a₀| ≤ (θ₀ ^ (2 * t))⁻¹ * (∫ y, V y ∂ν) * S_η := by
      dsimp [a₀]; rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hQ.theta0_pos _))]
      have hθ_le : (θ₀ ^ (t + j.1))⁻¹ ≤ (θ₀ ^ (2 * t))⁻¹ :=
        inv_anti₀ (pow_pos hQ.theta0_pos _)
          (pow_le_pow_of_le_one hQ.theta0_pos.le hQ.theta0_le_one (by omega))
      have hsum_le : |∑ i : Fin t,
          measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η *
            measureSemigrpPair P (i.1 + j.1) ν f| ≤ (∫ y, V y ∂ν) * S_η := by
        dsimp [S_η]; rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        have hw_nonneg : 0 ≤ measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η :=
          measureSemigrpPair_nonneg P (t - i.1) (μ.restrict (A i)) hQ.eta_nonneg
        rw [abs_mul, abs_of_nonneg hw_nonneg, mul_comm (∫ y, V y ∂ν)]
        exact mul_le_mul_of_nonneg_left (hQ.abs_measureSemigrpPair_nu_le hf i j) hw_nonneg
      calc
        (θ₀ ^ (t + j.1))⁻¹ * |∑ i : Fin t,
            measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η *
              measureSemigrpPair P (i.1 + j.1) ν f| ≤
            (θ₀ ^ (2 * t))⁻¹ * ((∫ y, V y ∂ν) * S_η) :=
          mul_le_mul hθ_le hsum_le (abs_nonneg _) (inv_nonneg.mpr hθ2t_pos.le)
        _ = (θ₀ ^ (2 * t))⁻¹ * (∫ y, V y ∂ν) * S_η := by ring
    have ha_le : |a| ≤ C_num * α ^ n * S_V := by
      have htri : |a| ≤ |a₀| + |a - a₀| := by simpa using abs_add_le a₀ (a - a₀)
      have ha₀_le2 : |a₀| ≤
          (θ₀ ^ (2 * t))⁻¹ * (∫ y, V y ∂ν) * (2 * cP * (θ₀ ^ (4 * t))⁻¹ * α ^ n * S_V) :=
        ha₀_le.trans (mul_le_mul_of_nonneg_left hS_η_le
          (mul_nonneg (inv_nonneg.mpr hθ2t_pos.le) hV_nonneg))
      dsimp [C_num]; linarith
    have hInt1 : ∀ i : Fin t,
        Integrable (semigrpOp P (n * t + j.1) (fun _ ↦ (1 : ℝ))) (μ.restrict (A i)) :=
      fun i ↦ (hQ.integrable_semigrpOp_restrict i (hIntV i)).2 hQ.memBV_const_one hn j
    have hm1_ge : (θ₂ ^ t) ^ (n + 1) * S_φ₂ ≤
        measureSemigrpPair P (n * t + j.1) μ (fun _ ↦ (1 : ℝ)) :=
      measureSemigrpPair_const_one_ge_of_lyapunov hQ.periodic hφ₂_meas hφ₂_bounds
        hφ₂_lyap μ hIntPhi2 n j hInt1
    have hb_ge : θ₂ ^ t * (((θ₀ / θ₂) ^ t) ^ n)⁻¹ * S_φ₂ ≤ b := by
      dsimp [b]
      have hθ_inv_ge : ((θ₀ ^ t) ^ n)⁻¹ ≤ (θ₀ ^ (n * t + j.1))⁻¹ := by
        rw [← pow_mul, Nat.mul_comm t n]
        exact inv_anti₀ (pow_pos hQ.theta0_pos _)
          (pow_le_pow_of_le_one hQ.theta0_pos.le hQ.theta0_le_one (Nat.le_add_right _ _))
      have h1 : ((θ₀ ^ t) ^ n)⁻¹ * ((θ₂ ^ t) ^ (n + 1) * S_φ₂) ≤
          (θ₀ ^ (n * t + j.1))⁻¹ * measureSemigrpPair P (n * t + j.1) μ (fun _ ↦ (1 : ℝ)) :=
        mul_le_mul hθ_inv_ge hm1_ge
          (mul_nonneg (pow_nonneg (pow_nonneg hθ₂_pos.le t) (n + 1)) hPhi2_pos.le)
          (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le _))
      have hId : ((θ₀ ^ t) ^ n)⁻¹ * ((θ₂ ^ t) ^ (n + 1) * S_φ₂) =
          θ₂ ^ t * (((θ₀ / θ₂) ^ t) ^ n)⁻¹ * S_φ₂ := by
        rw [pow_succ, div_pow, div_pow, inv_div, div_eq_inv_mul]; ring
      rwa [hId] at h1
    have hb_low_pos : 0 < θ₂ ^ t * (((θ₀ / θ₂) ^ t) ^ n)⁻¹ * S_φ₂ :=
      mul_pos (mul_pos (pow_pos hθ₂_pos t)
        (inv_pos.mpr (pow_pos (pow_pos (div_pos hQ.theta0_pos hθ₂_pos) t) n))) hPhi2_pos
    have hb_pos : 0 < b := hb_low_pos.trans_le hb_ge
    have hcond_eq : condSemigrpPair P (n * t + j.1) μ f = a / b := by
      rw [condSemigrpPair_def]
      exact (mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ hQ.theta0_pos.ne'))).symm
    have hC_num_nonneg : 0 ≤ C_num := by
      dsimp [C_num]; have := hQ.alpha_pos; have := hQ.theta0_pos; positivity
    have hquot1 : |a / b| ≤ (C_num * (θ₂ ^ t)⁻¹) * α_bar ^ n * (S_V / S_φ₂) := by
      rw [abs_div, abs_of_pos hb_pos]
      calc
        |a| / b ≤ (C_num * α ^ n * S_V) / (θ₂ ^ t * (((θ₀ / θ₂) ^ t) ^ n)⁻¹ * S_φ₂) :=
          div_le_div₀ (mul_nonneg (mul_nonneg hC_num_nonneg (pow_nonneg hQ.alpha_pos.le n))
            hSV_nonneg) ha_le hb_low_pos hb_ge
        _ = (C_num * (θ₂ ^ t)⁻¹) * (((θ₀ / θ₂) ^ t) ^ n * α ^ n) * (S_V / S_φ₂) := by
          rw [div_eq_mul_inv, mul_inv, mul_inv, inv_inv]; ring
        _ = (C_num * (θ₂ ^ t)⁻¹) * α_bar ^ n * (S_V / S_φ₂) := by dsimp [α_bar]; rw [mul_pow]
    have hquot2 : |periodicLimitPair P t A η ν μ j f| ≤
        (L_max * (2 * cP * (θ₀ ^ (4 * t))⁻¹ * C_phi)) * α_bar ^ n * (S_V / S_φ₂) := by
      calc
        |periodicLimitPair P t A η ν μ j f| ≤ L_max * 1 := by
          rw [mul_one]; exact hQ.abs_periodicLimitPair_le μ j hf
        _ ≤ L_max * ((2 * cP * (θ₀ ^ (4 * t))⁻¹ * C_phi) * α_bar ^ n * (S_V / S_φ₂)) :=
          mul_le_mul_of_nonneg_left h1_le_bar hL_nonneg
        _ = (L_max * (2 * cP * (θ₀ ^ (4 * t))⁻¹ * C_phi)) * α_bar ^ n * (S_V / S_φ₂) := by ring
    calc
      |condSemigrpPair P (n * t + j.1) μ f - periodicLimitPair P t A η ν μ j f| ≤
          |a / b| + |periodicLimitPair P t A η ν μ j f| := by rw [hcond_eq]; exact abs_sub _ _
      _ ≤ (C_num * (θ₂ ^ t)⁻¹) * α_bar ^ n * (S_V / S_φ₂) +
          (L_max * (2 * cP * (θ₀ ^ (4 * t))⁻¹ * C_phi)) * α_bar ^ n * (S_V / S_φ₂) :=
        add_le_add hquot1 hquot2
      _ = C_small * α_bar ^ n * (S_V / S_φ₂) := by dsimp [C_small]; ring
      _ ≤ C * α_bar ^ n * (S_V / S_φ₂) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hα_bar_pos.le n))
          (div_nonneg hSV_nonneg hPhi2_pos.le)

/-! ### Part 3: Remark 4 (`\label{rem:QLD}`) -/

/-- The `j`-th periodic limiting probability measure
`\frac{\sum_{i = 0}^{t - 1} (\mu|_{A_i} P_{t - i} \eta) \nu P_{i + j}}
  {\sum_{i = 0}^{t - 1} (\mu|_{A_i} P_{t - i} \eta) \nu P_{i + j} \mathbbm{1}_E}`
from Remark 4 (`\label{rem:QLD}`, `note_periodic_2022_10_21.tex` lines 562–566). -/
noncomputable def periodicLimitMeasure (P : Kernel E E) (t : ℕ) (A : Fin t → Set E)
    (η : E → ℝ) (ν μ : Measure E) (j : Fin t) : Measure E :=
  ENNReal.ofReal
      (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η *
        (measureAct P (i.1 + j.1) ν).real Set.univ)⁻¹ •
    ∑ i : Fin t,
      ENNReal.ofReal (measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η) •
        measureAct P (i.1 + j.1) ν

/-- Definitional equality for `periodicLimitMeasure`. -/
theorem periodicLimitMeasure_def (P : Kernel E E) (t : ℕ) (A : Fin t → Set E)
    (η : E → ℝ) (ν μ : Measure E) (j : Fin t) :
    periodicLimitMeasure P t A η ν μ j =
      ENNReal.ofReal
          (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η *
            (measureAct P (i.1 + j.1) ν).real Set.univ)⁻¹ •
        ∑ i : Fin t,
          ENNReal.ofReal (measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η) •
            measureAct P (i.1 + j.1) ν := by rfl

private theorem measure_finset_sum_apply_aux {ι : Type*} (s : Finset ι) (μ : ι → Measure E)
    (B : Set E) : (∑ i ∈ s, μ i) B = ∑ i ∈ s, μ i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private def shiftEquiv {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) (j : Fin t) : Fin t ≃ Fin t where
  toFun i := cyclicIndex hP (i.1 + j.1)
  invFun r := cyclicIndex hP (r.1 + (t - j.1))
  left_inv i := by
    ext
    rw [val_cyclicIndex, val_cyclicIndex, Nat.mod_add_mod, Nat.add_assoc,
      Nat.add_sub_of_le j.2.le, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  right_inv r := by
    ext
    rw [val_cyclicIndex, val_cyclicIndex, Nat.mod_add_mod, Nat.add_assoc,
      Nat.sub_add_cancel j.2.le, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]

private theorem measureAct_nu_eq_cyclicIndex {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (m : ℕ) :
    measureAct P m ν =
      ENNReal.ofReal (θ₀ ^ m * (θ₀ ^ (cyclicIndex hQ.periodic m).1)⁻¹) •
        measureAct P (cyclicIndex hQ.periodic m).1 ν := by
  let r := cyclicIndex hQ.periodic m
  let q := m / t
  have hm : q * t + r.1 = m := by dsimp [q, r]; rw [val_cyclicIndex, Nat.mul_comm, Nat.div_add_mod]
  have hpow : (θ₀ ^ t) ^ q = θ₀ ^ m * (θ₀ ^ r.1)⁻¹ := by
    rw [← pow_mul, Nat.mul_comm, ← hm, pow_add,
      mul_inv_cancel_right₀ (pow_ne_zero r.1 hQ.theta0_pos.ne')]
  calc
    measureAct P m ν = measureAct P (q * t + r.1) ν := by rw [hm]
    _ = measureAct P r.1 (measureAct P (q * t) ν) := (measureAct_add P (q * t) r.1 ν).symm
    _ = ENNReal.ofReal (θ₀ ^ m * (θ₀ ^ r.1)⁻¹) • measureAct P r.1 ν := by
      rw [hQ.measureAct_mul_t_nu q, measureAct_smul, hpow]

private theorem theta0_pow_t_rpow_neg_div {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {t : ℕ} (ht : 0 < t) (r : ℕ) :
    (θ₀ ^ t) ^ (-(r : ℝ) / (t : ℝ)) = (θ₀ ^ r)⁻¹ := by
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  rw [← Real.rpow_natCast θ₀ t, ← Real.rpow_mul hθ₀.le, mul_div_cancel₀ _ ht_ne,
    Real.rpow_neg hθ₀.le, Real.rpow_natCast]

/-- **Remark 4 (`\label{rem:QLD}`, `note_periodic_2022_10_21.tex` lines 559–601)**:
Under the assumptions of Theorem 3.2, for any initial measure `μ : Measure E` such that
`0 < ∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η`:
1. The periodic limiting measures `periodicLimitMeasure P t A η ν μ j` are independent of
   `j : Fin t` if and only if they all coincide with the unique quasi-stationary distribution
   `periodicQSD P t ν (θ₀ ^ t)` from Proposition 2.1;
2. This holds if and only if `θ₀ ^ i.1 * measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η` is
   independent of `i : Fin t` (equivalently, `∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i))`
   is independent of `i : Fin t`). -/
theorem rem_QLD_characterization {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {μ : Measure E}
    (hEta_pos : 0 < ∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η) :
    ((∀ j₁ j₂ : Fin t,
        periodicLimitMeasure P t A η ν μ j₁ = periodicLimitMeasure P t A η ν μ j₂) ↔
      (∀ j : Fin t,
        periodicLimitMeasure P t A η ν μ j = periodicQSD P t ν (θ₀ ^ t))) ∧
    ((∀ j₁ j₂ : Fin t,
        periodicLimitMeasure P t A η ν μ j₁ = periodicLimitMeasure P t A η ν μ j₂) ↔
      (∀ i k : Fin t,
        θ₀ ^ i.1 * measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η =
          θ₀ ^ k.1 * measureSemigrpPair P (t - k.1) (μ.restrict (A k)) η)) ∧
    ((∀ i k : Fin t,
        θ₀ ^ i.1 * measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η =
          θ₀ ^ k.1 * measureSemigrpPair P (t - k.1) (μ.restrict (A k)) η) ↔
      (∀ i k : Fin t,
        (∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i))) =
          ∫ x, etaStep P θ₀ η (t - k.1) x ∂(μ.restrict (A k)))) := by
  have : IsProbabilityMeasure ν := hQ.isProb_nu
  let i0 : Fin t := ⟨0, hQ.periodic.period_pos⟩
  let w : Fin t → ℝ := fun i ↦ measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η
  let u : Fin t → ℝ := fun i ↦ θ₀ ^ i.1 * w i
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦
    measureSemigrpPair_nonneg P (t - i.1) (μ.restrict (A i)) hQ.eta_nonneg
  have hu_nonneg : ∀ i, 0 ≤ u i := fun i ↦ mul_nonneg (pow_nonneg hQ.theta0_pos.le _) (hw_nonneg i)
  have h_act_pos : ∀ r : Fin t, 0 < (measureAct P r.1 ν).real Set.univ := fun r ↦
    hQ.isQSDOnA0_nu.measureAct_real_univ_pos hQ.periodic r.2.le
  have hc_pos : ∀ r : Fin t, 0 < (θ₀ ^ r.1)⁻¹ * (measureAct P r.1 ν).real Set.univ := fun r ↦
    mul_pos (inv_pos.mpr (pow_pos hQ.theta0_pos _)) (h_act_pos r)
  let σ : Fin t → Fin t ≃ Fin t := shiftEquiv hQ.periodic
  let D : Fin t → ℝ := fun j ↦
    ∑ r : Fin t, u ((σ j).symm r) * ((θ₀ ^ r.1)⁻¹ * (measureAct P r.1 ν).real Set.univ)
  have hu_sum_pos : 0 < ∑ i : Fin t, u i := by
    have hlow : θ₀ ^ t * (∑ i : Fin t, w i) ≤ ∑ i : Fin t, u i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hQ.theta0_pos.le hQ.theta0_le_one i.2.le) (hw_nonneg i)
    exact (mul_pos (pow_pos hQ.theta0_pos t) hEta_pos).trans_le hlow
  have h_ex_u : ∃ i₁ : Fin t, 0 < u i₁ := by
    by_contra! hle
    exact (not_le_of_gt hu_sum_pos (Finset.sum_nonpos fun i _ ↦ hle i)).elim
  have hD_pos : ∀ j : Fin t, 0 < D j := fun j ↦ by
    rcases h_ex_u with ⟨i₁, hi₁⟩
    have hpos : 0 < u ((σ j).symm (σ j i₁)) *
        ((θ₀ ^ (σ j i₁).1)⁻¹ * (measureAct P (σ j i₁).1 ν).real Set.univ) := by
      rw [Equiv.symm_apply_apply]; exact mul_pos hi₁ (hc_pos _)
    exact hpos.trans_le (Finset.single_le_sum
      (fun r _ ↦ mul_nonneg (hu_nonneg _) (hc_pos r).le) (Finset.mem_univ (σ j i₁)))
  have h_plm_eq : ∀ j : Fin t,
      periodicLimitMeasure P t A η ν μ j =
        ENNReal.ofReal (D j)⁻¹ •
          ∑ r : Fin t,
            ENNReal.ofReal (u ((σ j).symm r) * (θ₀ ^ r.1)⁻¹) • measureAct P r.1 ν := fun j ↦ by
    rw [periodicLimitMeasure_def]
    have h_term : ∀ i : Fin t,
        ENNReal.ofReal (w i) • measureAct P (i.1 + j.1) ν =
          ENNReal.ofReal (θ₀ ^ j.1) •
            (ENNReal.ofReal (u i * (θ₀ ^ (σ j i).1)⁻¹) • measureAct P (σ j i).1 ν) := fun i ↦ by
      rw [measureAct_nu_eq_cyclicIndex hQ (i.1 + j.1)]
      change ENNReal.ofReal (w i) •
          (ENNReal.ofReal (θ₀ ^ (i.1 + j.1) * (θ₀ ^ (σ j i).1)⁻¹) • measureAct P (σ j i).1 ν) = _
      rw [smul_smul, smul_smul, ← ENNReal.ofReal_mul (hw_nonneg i),
        ← ENNReal.ofReal_mul (pow_nonneg hQ.theta0_pos.le _)]
      congr 2; dsimp [u]; rw [pow_add]; ring
    have h_den_term : ∀ i : Fin t,
        w i * (measureAct P (i.1 + j.1) ν).real Set.univ =
          θ₀ ^ j.1 * (u i * ((θ₀ ^ (σ j i).1)⁻¹ * (measureAct P (σ j i).1 ν).real Set.univ)) :=
      fun i ↦ by
        rw [measureReal_def, measureAct_nu_eq_cyclicIndex hQ (i.1 + j.1), smul_apply, smul_eq_mul,
          ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hQ.theta0_pos.le _)
            (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le _))), ← measureReal_def]
        change w i * ((θ₀ ^ (i.1 + j.1) * (θ₀ ^ (σ j i).1)⁻¹) *
            (measureAct P (σ j i).1 ν).real Set.univ) = _
        dsimp [u]; rw [pow_add]; ring
    have h_num : (∑ i : Fin t, ENNReal.ofReal (w i) • measureAct P (i.1 + j.1) ν) =
        ENNReal.ofReal (θ₀ ^ j.1) •
          ∑ r : Fin t,
            ENNReal.ofReal (u ((σ j).symm r) * (θ₀ ^ r.1)⁻¹) • measureAct P r.1 ν := by
      simp_rw [h_term, ← Finset.smul_sum]; congr 1
      rw [← Equiv.sum_comp (σ j)
        (fun r ↦ ENNReal.ofReal (u ((σ j).symm r) * (θ₀ ^ r.1)⁻¹) • measureAct P r.1 ν)]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [Equiv.symm_apply_apply]
    have h_den : (∑ i : Fin t, w i * (measureAct P (i.1 + j.1) ν).real Set.univ) =
        θ₀ ^ j.1 * D j := by
      simp_rw [h_den_term, ← Finset.mul_sum]; congr 1; dsimp [D]
      rw [← Equiv.sum_comp (σ j)
        (fun r ↦ u ((σ j).symm r) * ((θ₀ ^ r.1)⁻¹ * (measureAct P r.1 ν).real Set.univ))]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [Equiv.symm_apply_apply]
    have hcancel : (θ₀ ^ j.1 * D j)⁻¹ * θ₀ ^ j.1 = (D j)⁻¹ := by
      rw [mul_inv, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero j.1 hQ.theta0_pos.ne'), one_mul]
    rw [h_num, h_den, smul_smul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg (pow_nonneg hQ.theta0_pos.le _)
        (hD_pos j).le)), hcancel]
  have h_u_to_qsd : (∀ i k : Fin t, u i = u k) →
      ∀ j : Fin t, periodicLimitMeasure P t A η ν μ j = periodicQSD P t ν (θ₀ ^ t) := by
    intro hu j
    have hu_eq : ∀ i : Fin t, u i = u i0 := fun i ↦ hu i i0
    have hu0_pos : 0 < u i0 := by
      by_contra hle
      have hnonpos : ∑ i : Fin t, u i ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ (hu_eq i).le.trans (not_lt.mp hle)
      exact (not_le_of_gt hu_sum_pos hnonpos).elim
    have hnorm_eq : periodicQSDNorm P t ν (θ₀ ^ t) =
        ∑ r : Fin t, (θ₀ ^ r.1)⁻¹ * (measureAct P r.1 ν).real Set.univ := by
      rw [periodicQSDNorm_def,
        ← Fin.sum_univ_eq_sum_range
          (fun i : ℕ ↦ ((θ₀ ^ t) ^ (-(i : ℝ) / (t : ℝ))) * (measureAct P i ν).real Set.univ) t]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [theta0_pow_t_rpow_neg_div hQ.theta0_pos hQ.periodic.period_pos r.1]
    have hDj : D j = u i0 * periodicQSDNorm P t ν (θ₀ ^ t) := by
      dsimp [D]; simp_rw [hu_eq, ← Finset.mul_sum, hnorm_eq]
    have hqsd_sum : (∑ i ∈ Finset.range t,
        ENNReal.ofReal ((θ₀ ^ t) ^ (-(i : ℝ) / (t : ℝ))) • measureAct P i ν) =
        ∑ r : Fin t, ENNReal.ofReal ((θ₀ ^ r.1)⁻¹) • measureAct P r.1 ν := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun i : ℕ ↦ ENNReal.ofReal ((θ₀ ^ t) ^ (-(i : ℝ) / (t : ℝ))) • measureAct P i ν) t]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [theta0_pow_t_rpow_neg_div hQ.theta0_pos hQ.periodic.period_pos r.1]
    rw [h_plm_eq j, periodicQSD_def, hqsd_sum, hDj]
    have h_pull : (∑ r : Fin t,
        ENNReal.ofReal (u ((σ j).symm r) * (θ₀ ^ r.1)⁻¹) • measureAct P r.1 ν) =
        ENNReal.ofReal (u i0) •
          ∑ r : Fin t, ENNReal.ofReal ((θ₀ ^ r.1)⁻¹) • measureAct P r.1 ν := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hu_eq ((σ j).symm r), smul_smul, ENNReal.ofReal_mul hu0_pos.le]
    have hcancel : (u i0 * periodicQSDNorm P t ν (θ₀ ^ t))⁻¹ * u i0 =
        (periodicQSDNorm P t ν (θ₀ ^ t))⁻¹ := by
      rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hu0_pos.ne', one_mul]
    rw [h_pull, smul_smul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (hDj ▸ (hD_pos j).le)), hcancel]
  have h_indep_to_u :
      (∀ j₁ j₂ : Fin t,
        periodicLimitMeasure P t A η ν μ j₁ = periodicLimitMeasure P t A η ν μ j₂) →
      ∀ i k : Fin t, u i = u k := by
    intro hindep
    have h_eval : ∀ j r : Fin t,
        ((periodicLimitMeasure P t A η ν μ j) (A r)).toReal =
          (D j)⁻¹ * u ((σ j).symm r) *
            ((θ₀ ^ r.1)⁻¹ * (measureAct P r.1 ν).real Set.univ) := fun j r ↦ by
      rw [h_plm_eq j, smul_apply, measure_finset_sum_apply_aux, Finset.sum_eq_single r]
      · have : IsFiniteMeasure (measureAct P r.1 ν) :=
          hQ.periodic.subMarkov.isFiniteMeasure_measureAct r.1 ν
        have hcyc : cyclicIndex hQ.periodic (i0.1 + r.1) = r := by
          ext; rw [val_cyclicIndex, show i0.1 = 0 from rfl, Nat.zero_add, Nat.mod_eq_of_lt r.2]
        have hrestr := hQ.periodic.measureAct_restrict_cyclicIndex r.1 i0 hQ.nu_support_A0
        rw [hcyc] at hrestr
        have hAr : (measureAct P r.1 ν) (A r) = (measureAct P r.1 ν) Set.univ := by
          rw [← Measure.restrict_apply_univ, hrestr]
        rw [smul_apply, hAr, smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (inv_nonneg.mpr (hD_pos j).le),
          ENNReal.toReal_ofReal
            (mul_nonneg (hu_nonneg _) (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le _))),
          ← measureReal_def]; ring
      · intro r' _ hr'
        rw [smul_apply, smul_eq_mul]
        have hne : r.1 ≠ (i0.1 + r'.1) % t := by
          change r.1 ≠ (0 + r'.1) % t
          rw [Nat.zero_add, Nat.mod_eq_of_lt r'.2]; exact fun h ↦ hr' (Fin.ext h.symm)
        rw [hQ.periodic.measureAct_apply_part_eq_zero_of_ne r'.1 i0 r hQ.nu_support_A0 hne,
          mul_zero]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    have hσ0 : ∀ r : Fin t, (σ i0).symm r = r := fun r ↦
      (σ i0).symm_apply_eq.mpr (by
        ext; change r.1 = (r.1 + 0) % t; rw [Nat.add_zero, Nat.mod_eq_of_lt r.2])
    have h_rel : ∀ j r : Fin t, (D j)⁻¹ * u ((σ j).symm r) = (D i0)⁻¹ * u r := fun j r ↦ by
      have h1 := congrArg (fun m : Measure E ↦ (m (A r)).toReal) (hindep j i0)
      rw [h_eval j r, h_eval i0 r, hσ0 r] at h1
      exact mul_right_cancel₀ (hc_pos r).ne' h1
    have hD_eq : ∀ j : Fin t, (D j)⁻¹ = (D i0)⁻¹ := fun j ↦ by
      have hsum : (∑ r : Fin t, (D j)⁻¹ * u ((σ j).symm r)) = ∑ r : Fin t, (D i0)⁻¹ * u r :=
        Finset.sum_congr rfl fun r _ ↦ h_rel j r
      rw [← Finset.mul_sum, ← Finset.mul_sum, Equiv.sum_comp (σ j).symm u] at hsum
      exact mul_right_cancel₀ hu_sum_pos.ne' hsum
    have hu_eq : ∀ j : Fin t, u j = u i0 := fun j ↦ by
      have hsymm_self : (σ j).symm j = i0 :=
        (σ j).symm_apply_eq.mpr (by
          ext; change j.1 = (0 + j.1) % t; rw [Nat.zero_add, Nat.mod_eq_of_lt j.2])
      have h1 := h_rel j j
      rw [hsymm_self, hD_eq j] at h1
      exact (mul_left_cancel₀ (inv_ne_zero (hD_pos i0).ne') h1).symm
    exact fun i k ↦ (hu_eq i).trans (hu_eq k).symm
  have h_u_iff_etaStep :
      (∀ i k : Fin t, u i = u k) ↔
        (∀ i k : Fin t,
          (∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i))) =
            ∫ x, etaStep P θ₀ η (t - k.1) x ∂(μ.restrict (A k))) := by
    have h_id : ∀ i : Fin t,
        (∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i))) = (θ₀ ^ t)⁻¹ * u i := fun i ↦ by
      simp_rw [etaStep_def]; rw [integral_const_mul, ← measureSemigrpPair_def]
      have hpow : (θ₀ ^ (t - i.1))⁻¹ = (θ₀ ^ t)⁻¹ * θ₀ ^ i.1 := by
        have h1 : θ₀ ^ (t - i.1) * θ₀ ^ i.1 = θ₀ ^ t := by rw [← pow_add, Nat.sub_add_cancel i.2.le]
        rw [← h1, mul_inv, inv_mul_cancel_right₀ (pow_ne_zero i.1 hQ.theta0_pos.ne')]
      rw [hpow, mul_assoc]
    simp_rw [h_id]
    exact ⟨fun h i k ↦ congrArg ((θ₀ ^ t)⁻¹ * ·) (h i k),
      fun h i k ↦ mul_left_cancel₀ (inv_ne_zero (pow_ne_zero t hQ.theta0_pos.ne')) (h i k)⟩
  refine ⟨⟨fun h ↦ h_u_to_qsd (h_indep_to_u h), fun h j₁ j₂ ↦ (h j₁).trans (h j₂).symm⟩,
    ⟨h_indep_to_u, fun h j₁ j₂ ↦ (h_u_to_qsd h j₁).trans (h_u_to_qsd h j₂).symm⟩,
    h_u_iff_etaStep⟩

end Papers.arxiv_2211_02706
