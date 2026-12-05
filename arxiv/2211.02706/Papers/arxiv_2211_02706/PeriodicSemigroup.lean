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

/-!
# Periodic Semigroup Support, Consequences of the `Q`-Estimate, and Theorem 3.1

This module formalizes the periodic support properties of `(P ^ k)_{k ∈ ℕ}` under the standing
`t`-periodicity assumption `\eqref{eq:periodic}`, the structural consequences of the aperiodic
`Q`-assumption `\eqref{eq:lemme-note}` on `A_0` (Lyapunov bound `\eqref{eq:borne-triviale}`,
eigenfunction invariance `Q_1 η = θ₀^t η`, normalization `ν(η) = 1`, QSD invariance `\nu Q_1 =
θ₀^t \nu`, and non-emptiness of `\mathcal{B}_V`), and **Theorem 3.1** (`\label{thm:eta-periodic}`,
`\eqref{eq:main-eta-periodic}`) of Nicolas Champagnat and Denis Villemonais, *Quasi-limiting
estimates for periodic absorbed Markov chains* (`arXiv:2211.02706`), Sections 2–3.
-/

public section

namespace Papers.arxiv_2211_02706

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

variable {E : Type*} [MeasurableSpace E]

/-! ### Part 1: Multi-Step Periodic Support and Semigroup Decomposition -/

private theorem ae_mem_of_compl_eq_zero {μ : Measure E} {s : Set E} (h : μ sᶜ = 0) :
    ∀ᵐ x ∂μ, x ∈ s :=
  ae_iff.mpr h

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

private theorem qStepOp_eq_semigrpOp (P : Kernel E E) (t k : ℕ) (f : E → ℝ) :
    qStepOp P t k f = semigrpOp P (k * t) f :=
  funext (qStepOp_def P t k f)

private theorem semigrpOp_mono_ae {P : Kernel E E} {n : ℕ} {f g : E → ℝ} {x : E}
    (hf : Integrable f ((P ^ n) x)) (hg : Integrable g ((P ^ n) x))
    (hfg : ∀ᵐ y ∂(P ^ n) x, f y ≤ g y) :
    semigrpOp P n f x ≤ semigrpOp P n g x := by
  rw [semigrpOp_def, semigrpOp_def]
  exact integral_mono_ae hf hg hfg

private theorem semigrpOp_mul_const (P : Kernel E E) (n : ℕ) (f : E → ℝ) (c : ℝ) (x : E) :
    semigrpOp P n (fun y ↦ f y * c) x = semigrpOp P n f x * c := by
  rw [semigrpOp_def, semigrpOp_def, integral_mul_const]

private theorem integral_indicator_const_one (μ : Measure E) {s : Set E} (hs : MeasurableSet s) :
    (∫ y, s.indicator (fun _ ↦ (1 : ℝ)) y ∂μ) = μ.real s := by
  rw [integral_indicator hs]
  simp

/-- Modular addition rule for `cyclicIndex`: reducing the left summand modulo `t` preserves the
cyclic index. -/
theorem cyclicIndex_add_mod {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) (a b : ℕ) :
    cyclicIndex hP (a % t + b) = cyclicIndex hP (a + b) := by
  ext
  simp [Nat.add_mod]

/-- Adding a multiple of the period `t` preserves `cyclicIndex`. -/
@[simp, grind =]
theorem cyclicIndex_add_mul_period {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) (a k : ℕ) :
    cyclicIndex hP (a + k * t) = cyclicIndex hP a := by
  ext
  simp [Nat.add_mul_mod_self_right]

/-- Adding `t` preserves `cyclicIndex`. -/
@[simp, grind =]
theorem cyclicIndex_add_period {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) (a : ℕ) :
    cyclicIndex hP (a + t) = cyclicIndex hP a := by
  simpa using cyclicIndex_add_mul_period hP a 1

/-- If `x ∈ A i` and `x ∈ A j`, then `i = j` by pairwise disjointness of the cyclic partition. -/
theorem IsPeriodicSubMarkov.mem_unique {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) {i j : Fin t} {x : E} (hi : x ∈ A i) (hj : x ∈ A j) :
    i = j := by
  by_contra hne
  exact Set.disjoint_left.mp (hP.pairwise_disjoint hne) hi hj

/-- Every state `x : E` belongs to some cyclic class `A i`. -/
theorem IsPeriodicSubMarkov.exists_mem {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) (x : E) : ∃ i : Fin t, x ∈ A i := by
  have hx : x ∈ ⋃ i : Fin t, A i := by
    rw [hP.iUnion_eq_univ]
    exact Set.mem_univ x
  exact Set.mem_iUnion.mp hx

/-- Pointwise decomposition of any function `f : E → ℝ` across the disjoint cyclic partition
`E = ⋃ i : Fin t, A i`. -/
theorem IsPeriodicSubMarkov.sum_indicator_apply {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) (f : E → ℝ) (x : E) :
    (∑ i : Fin t, (A i).indicator f x) = f x := by
  rcases hP.exists_mem x with ⟨i₀, hi₀⟩
  rw [Finset.sum_eq_single i₀]
  · exact Set.indicator_of_mem hi₀ f
  · intro j _ hne
    exact Set.indicator_of_notMem (fun hj ↦ hne (hP.mem_unique hj hi₀)) f
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i₀))

/-- One-step periodic support rule: for `x ∈ A i`, `P x` assigns zero mass to the complement of
`A ((i + 1) % t)`. -/
theorem IsPeriodicSubMarkov.apply_compl_cyclicIndex_succ {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} (hP : IsPeriodicSubMarkov P t A) (i : Fin t) {x : E} (hx : x ∈ A i) :
    P x (A (cyclicIndex hP (i.1 + 1)))ᶜ = 0 := by
  have : IsFiniteMeasure (P x) := hP.subMarkov.isFiniteMeasure_apply x
  have hstep := hP.step_periodic i (cyclicIndex hP (i.1 + 1)) x hx
  simp only [val_cyclicIndex, ↓reduceIte] at hstep
  rw [measure_compl (hP.measurableSet_part _) (measure_ne_top (P x) _), hstep, tsub_self]

/-- Multi-step periodic support rule: for `x ∈ A i` and any `k : ℕ`, `(P ^ k) x` is supported on
`A ((i + k) % t)`. -/
theorem IsPeriodicSubMarkov.pow_apply_compl_cyclicIndex {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} (hP : IsPeriodicSubMarkov P t A) (k : ℕ) (i : Fin t) {x : E}
    (hx : x ∈ A i) :
    ((P ^ k) x) (A (cyclicIndex hP (i.1 + k)))ᶜ = 0 := by
  induction k generalizing i x with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, Nat.add_zero, cyclicIndex_coe hP i,
      Measure.dirac_apply' x (hP.measurableSet_part i).compl]
    simp [hx]
  | succ k ih =>
    have hpow : (P ^ (k + 1) : Kernel E E) = (P ^ k) ∘ₖ P := by
      rw [pow_add, pow_one]
      rfl
    have hs : MeasurableSet (A (cyclicIndex hP (i.1 + (k + 1))))ᶜ :=
      (hP.measurableSet_part _).compl
    rw [hpow, Kernel.comp_apply' _ _ _ hs]
    have hae := ae_mem_of_compl_eq_zero (hP.apply_compl_cyclicIndex_succ i hx)
    have hzero : ∀ᵐ y ∂P x, ((P ^ k) y) (A (cyclicIndex hP (i.1 + (k + 1))))ᶜ = 0 := by
      filter_upwards [hae] with y hy
      have hidx : cyclicIndex hP ((cyclicIndex hP (i.1 + 1)).1 + k) =
          cyclicIndex hP (i.1 + (k + 1)) := by
        rw [val_cyclicIndex, cyclicIndex_add_mod, Nat.add_assoc, Nat.add_comm 1 k]
      rw [← hidx]
      exact ih (cyclicIndex hP (i.1 + 1)) hy
    exact (lintegral_congr_ae hzero).trans lintegral_zero

/-- For `x ∈ A i` and `k : ℕ`, `(P ^ k) x` assigns zero mass to `A j` whenever
`j.1 ≠ (i.1 + k) % t`. -/
theorem IsPeriodicSubMarkov.pow_apply_eq_zero_of_ne {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} (hP : IsPeriodicSubMarkov P t A) (k : ℕ) (i j : Fin t) {x : E}
    (hx : x ∈ A i) (hne : j.1 ≠ (i.1 + k) % t) :
    ((P ^ k) x) (A j) = 0 := by
  have hne' : j ≠ cyclicIndex hP (i.1 + k) := fun h ↦ hne (congrArg Fin.val h)
  have hsub : A j ⊆ (A (cyclicIndex hP (i.1 + k)))ᶜ :=
    (hP.pairwise_disjoint hne').subset_compl_right
  exact measure_mono_null hsub (hP.pow_apply_compl_cyclicIndex k i hx)

/-- For `x ∈ A i` and `k : ℕ`, the mass of `(P ^ k) x` on `A ((i + k) % t)` equals its total mass
on `Set.univ`. -/
theorem IsPeriodicSubMarkov.pow_apply_cyclicIndex_eq_univ {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} (hP : IsPeriodicSubMarkov P t A) (k : ℕ) (i : Fin t) {x : E}
    (hx : x ∈ A i) :
    ((P ^ k) x) (A (cyclicIndex hP (i.1 + k))) = ((P ^ k) x) Set.univ := by
  rw [← measure_add_measure_compl (hP.measurableSet_part (cyclicIndex hP (i.1 + k))),
    hP.pow_apply_compl_cyclicIndex k i hx, add_zero]

/-- For `x ∈ A i` and `k : ℕ`, `P_k f(x) = P_k (f 1_{A_{(i + k) % t}})(x)`. -/
theorem IsPeriodicSubMarkov.semigrpOp_eq_indicator_cyclicIndex {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} (hP : IsPeriodicSubMarkov P t A) (k : ℕ) (i : Fin t) {x : E}
    (hx : x ∈ A i) (f : E → ℝ) :
    semigrpOp P k f x = semigrpOp P k ((A (cyclicIndex hP (i.1 + k))).indicator f) x := by
  refine semigrpOp_congr_ae ?_
  filter_upwards [ae_mem_of_compl_eq_zero (hP.pow_apply_compl_cyclicIndex k i hx)] with y hy
  exact (Set.indicator_of_mem hy f).symm

/-- If `f` is supported on `A j`, then for `x ∈ A i` with `j.1 ≠ (i.1 + k) % t`,
`P_k f(x) = 0`. -/
theorem IsPeriodicSubMarkov.semigrpOp_eq_zero_of_support {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} (hP : IsPeriodicSubMarkov P t A) (k : ℕ) (i j : Fin t) {x : E}
    (hx : x ∈ A i) {f : E → ℝ} (hf : ∀ y ∉ A j, f y = 0) (hne : j.1 ≠ (i.1 + k) % t) :
    semigrpOp P k f x = 0 := by
  rw [hP.semigrpOp_eq_indicator_cyclicIndex k i hx f]
  have hne' : j ≠ cyclicIndex hP (i.1 + k) := fun h ↦ hne (congrArg Fin.val h)
  have hzero : (A (cyclicIndex hP (i.1 + k))).indicator f = fun _ ↦ (0 : ℝ) := by
    ext y
    by_cases hy : y ∈ A (cyclicIndex hP (i.1 + k))
    · rw [Set.indicator_of_mem hy]
      exact hf y (Set.disjoint_right.mp (hP.pairwise_disjoint hne') hy)
    · exact Set.indicator_of_notMem hy f
  rw [hzero, semigrpOp_zero_fun]

/-- Decomposition of `P_m f(x)` as the sum of `P_m (f 1_{A_i})(x)` over `i : Fin t`. -/
theorem IsPeriodicSubMarkov.semigrpOp_sum_indicators {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} (hP : IsPeriodicSubMarkov P t A) (m : ℕ) {f : E → ℝ} {x : E}
    (hf : Integrable f ((P ^ m) x)) :
    semigrpOp P m f x = ∑ i : Fin t, semigrpOp P m ((A i).indicator f) x := by
  have hcongr : f = fun y ↦ ∑ i : Fin t, (A i).indicator f y :=
    funext fun y ↦ (hP.sum_indicator_apply f y).symm
  conv_lhs => rw [semigrpOp_def, hcongr]
  have hsum := (integral_finset_sum_aux Finset.univ ((P ^ m) x)
    (fun i : Fin t ↦ (A i).indicator f)
    (fun i _ ↦ hf.indicator (hP.measurableSet_part i))).2
  simpa [semigrpOp_def] using hsum

/-- Measure-level periodic support rule: if `μ` is concentrated on `A i`, then `μ P_k` is
concentrated on `A ((i + k) % t)`. -/
theorem IsPeriodicSubMarkov.measureAct_compl_cyclicIndex {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} (hP : IsPeriodicSubMarkov P t A) (k : ℕ) (i : Fin t) {μ : Measure E}
    (hμ : μ (A i)ᶜ = 0) :
    (measureAct P k μ) (A (cyclicIndex hP (i.1 + k)))ᶜ = 0 := by
  rw [measureAct_apply P k μ (hP.measurableSet_part _).compl]
  have hzero : ∀ᵐ x ∂μ, ((P ^ k) x) (A (cyclicIndex hP (i.1 + k)))ᶜ = 0 := by
    filter_upwards [ae_mem_of_compl_eq_zero hμ] with x hx
    exact hP.pow_apply_compl_cyclicIndex k i hx
  exact (lintegral_congr_ae hzero).trans lintegral_zero

/-- If `μ` is concentrated on `A i`, then `\mu P_k f = \mu P_k (f 1_{A_{(i + k) % t}})`. -/
theorem IsPeriodicSubMarkov.measureSemigrpPair_eq_indicator_cyclicIndex {P : Kernel E E}
    {t : ℕ} {A : Fin t → Set E} (hP : IsPeriodicSubMarkov P t A) (k : ℕ) (i : Fin t)
    {μ : Measure E} (hμ : μ (A i)ᶜ = 0) (f : E → ℝ) :
    measureSemigrpPair P k μ f =
      measureSemigrpPair P k μ ((A (cyclicIndex hP (i.1 + k))).indicator f) := by
  rw [measureSemigrpPair_def, measureSemigrpPair_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_of_compl_eq_zero hμ] with x hx
  exact hP.semigrpOp_eq_indicator_cyclicIndex k i hx f

/-- Decomposition of an integral `∫ x, g x ∂μ` across the cyclic partition restrictions
`μ.restrict (A i)`. -/
theorem IsPeriodicSubMarkov.integral_eq_sum_restrict {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} (hP : IsPeriodicSubMarkov P t A) (μ : Measure E) {g : E → ℝ}
    (hg : ∀ i : Fin t, Integrable g (μ.restrict (A i))) :
    ∫ x, g x ∂μ = ∑ i : Fin t, ∫ x, g x ∂(μ.restrict (A i)) := by
  have hcongr : g = fun x ↦ ∑ i : Fin t, (A i).indicator g x :=
    funext fun x ↦ (hP.sum_indicator_apply g x).symm
  have hInt : ∀ i : Fin t, Integrable ((A i).indicator g) μ := fun i ↦
    (integrable_indicator_iff (hP.measurableSet_part i)).mpr (hg i)
  conv_lhs => rw [hcongr]
  rw [(integral_finset_sum_aux Finset.univ μ (fun i : Fin t ↦ (A i).indicator g)
    (fun i _ ↦ hInt i)).2]
  exact Finset.sum_congr rfl fun i _ ↦ integral_indicator (hP.measurableSet_part i)

/-! ### Part 2: Consequences of `HasAperiodicQEstimate` (`\eqref{eq:lemme-note}`) -/

omit [MeasurableSpace E] in
private theorem eq_zero_of_abs_le_mul_pow {d C α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (h : ∀ k : ℕ, |d| ≤ C * α ^ k) : d = 0 := by
  have htend : Tendsto (fun k : ℕ ↦ C * α ^ k) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).const_mul C
  rw [mul_zero] at htend
  exact abs_nonpos_iff.mp (ge_of_tendsto htend (Eventually.of_forall h))

omit [MeasurableSpace E] in
private theorem pow_mul_inv_succ_mul {θ₀ : ℝ} (hθ : 0 < θ₀) (k t : ℕ) :
    θ₀ ^ t * (θ₀ ^ ((k + 1) * t))⁻¹ = (θ₀ ^ (k * t))⁻¹ := by
  have h1 : (k + 1) * t = t + k * t := by ring
  rw [h1, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero t hθ.ne'), one_mul]

/-- Under `HasAperiodicQEstimate`, `V` is nonnegative everywhere on `E`. -/
theorem HasAperiodicQEstimate.V_nonneg {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (x : E) :
    0 ≤ V x := by
  by_cases hx : x ∈ A ⟨0, hQ.periodic.period_pos⟩
  · exact zero_le_one.trans (hQ.one_le_V x hx)
  · rw [hQ.V_eq_zero_outside x hx]

/-- Under `HasAperiodicQEstimate`, `η x ≤ etaRatioBound * V x` for all `x : E`. -/
theorem HasAperiodicQEstimate.eta_le_mul_V_all {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (x : E) :
    η x ≤ etaRatioBound * V x := by
  by_cases hx : x ∈ A ⟨0, hQ.periodic.period_pos⟩
  · exact hQ.eta_le_mul_V x hx
  · rw [hQ.eta_eq_zero_outside x hx, hQ.V_eq_zero_outside x hx, mul_zero]

/-- Under `HasAperiodicQEstimate`, `η` is integrable under every `(P ^ m) x`. -/
theorem HasAperiodicQEstimate.integrable_eta_pow {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (m : ℕ) (x : E) :
    Integrable η ((P ^ m) x) := by
  refine ((hQ.integrable_V_pow m x).const_mul etaRatioBound).mono'
    hQ.measurable_eta.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hQ.eta_nonneg y)]
  exact hQ.eta_le_mul_V_all y

/-- Under `HasAperiodicQEstimate`, `η` is integrable with respect to `ν`. -/
theorem HasAperiodicQEstimate.integrable_eta_nu {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    Integrable η ν := by
  refine (hQ.integrable_V_nu.const_mul etaRatioBound).mono'
    hQ.measurable_eta.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hQ.eta_nonneg y)]
  exact hQ.eta_le_mul_V_all y

/-- Under `HasAperiodicQEstimate`, `0 < etaRatioBound`. -/
theorem HasAperiodicQEstimate.etaRatioBound_pos {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    0 < etaRatioBound := by
  rcases hQ.exists_eta_pos with ⟨x₀, hx₀, hηpos⟩
  have hle := hQ.eta_le_mul_V x₀ hx₀
  have hVpos : 0 < V x₀ := zero_lt_one.trans_le (hQ.one_le_V x₀ hx₀)
  by_contra hnot
  have hle0 : etaRatioBound ≤ 0 := le_of_not_gt hnot
  have hnonpos : etaRatioBound * V x₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle0 hVpos.le
  linarith

/-- Rescaled one-step Lyapunov bound `\eqref{eq:borne-triviale}` on `A_0`:
`(θ₀ ^ t)⁻¹ * Q_1 V(x) ≤ (‖η / V‖_∞ ν(V) + C_Q α) V(x)`. -/
theorem HasAperiodicQEstimate.inv_theta0_pow_mul_qStepOp_one_V_le {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {x : E}
    (hx : x ∈ A ⟨0, hQ.periodic.period_pos⟩) :
    (θ₀ ^ t)⁻¹ * qStepOp P t 1 V x ≤
      (etaRatioBound * (∫ y, V y ∂ν) + C_Q * α) * V x := by
  have hV_abs : ∀ y ∈ A ⟨0, hQ.periodic.period_pos⟩, |V y| ≤ V y := fun y _ ↦ by
    rw [abs_of_nonneg (hQ.V_nonneg y)]
  have h1 := hQ.q_estimate V hQ.measurable_V hV_abs 1 x hx
  rw [Nat.one_mul, pow_one] at h1
  have h2 : (θ₀ ^ t)⁻¹ * qStepOp P t 1 V x - η x * (∫ y, V y ∂ν) ≤ C_Q * α * V x :=
    (le_abs_self _).trans h1
  have h3 : η x * (∫ y, V y ∂ν) ≤ etaRatioBound * V x * (∫ y, V y ∂ν) :=
    mul_le_mul_of_nonneg_right (hQ.eta_le_mul_V x hx) (integral_nonneg hQ.V_nonneg)
  linarith

/-- Trivial Lyapunov bound `\eqref{eq:borne-triviale}` (`note_periodic_2022_10_21.tex`, line 354):
for all `x ∈ A_0`, `Q_1 V(x) ≤ (‖η / V‖_∞ ν(V) + C_Q α) V(x)`. -/
theorem HasAperiodicQEstimate.qStepOp_one_V_le {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {x : E}
    (hx : x ∈ A ⟨0, hQ.periodic.period_pos⟩) :
    qStepOp P t 1 V x ≤ (etaRatioBound * (∫ y, V y ∂ν) + C_Q * α) * V x := by
  have hQ1_nonneg : 0 ≤ qStepOp P t 1 V x := by
    rw [qStepOp_one]
    exact semigrpOp_nonneg t hQ.V_nonneg x
  have hθ_pos : 0 < θ₀ ^ t := pow_pos hQ.theta0_pos t
  have hθ_le : θ₀ ^ t ≤ 1 := pow_le_one₀ hQ.theta0_pos.le hQ.theta0_le_one
  have h1 : 1 ≤ (θ₀ ^ t)⁻¹ := (one_le_inv₀ hθ_pos).mpr hθ_le
  calc
    qStepOp P t 1 V x = 1 * qStepOp P t 1 V x := (one_mul _).symm
    _ ≤ (θ₀ ^ t)⁻¹ * qStepOp P t 1 V x := mul_le_mul_of_nonneg_right h1 hQ1_nonneg
    _ ≤ (etaRatioBound * (∫ y, V y ∂ν) + C_Q * α) * V x :=
      hQ.inv_theta0_pow_mul_qStepOp_one_V_le hx

/-- Since `ν` is a probability measure supported on `A_0`, `ν.real (A 0) = 1`. -/
theorem HasAperiodicQEstimate.nu_real_A0 {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    ν.real (A ⟨0, hQ.periodic.period_pos⟩) = 1 := by
  have : IsProbabilityMeasure ν := hQ.isProb_nu
  have hA0 := measure_add_measure_compl (μ := ν)
    (hQ.periodic.measurableSet_part ⟨0, hQ.periodic.period_pos⟩)
  rw [hQ.nu_support_A0, add_zero, measure_univ] at hA0
  simp [measureReal_def, hA0]

/-- Eigenfunction invariance `Q_1 η(x) = θ₀^t η(x)` for all `x ∈ E`. -/
theorem HasAperiodicQEstimate.qStepOp_one_eta {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (x : E) :
    qStepOp P t 1 η x = θ₀ ^ t * η x := by
  let i₀ : Fin t := ⟨0, hQ.periodic.period_pos⟩
  by_cases hx : x ∈ A i₀
  · let f₀ : E → ℝ := (A i₀).indicator (fun _ ↦ (1 : ℝ))
    have hf₀_meas : Measurable f₀ :=
      measurable_const.indicator (hQ.periodic.measurableSet_part i₀)
    have hf₀_bdd : ∀ y, |f₀ y| ≤ 1 := fun y ↦ by
      by_cases hy : y ∈ A i₀ <;> simp [f₀, hy]
    have hf₀_le_V : ∀ y ∈ A i₀, |f₀ y| ≤ V y := fun y hy ↦
      (hf₀_bdd y).trans (hQ.one_le_V y hy)
    have hnu_f₀ : ∫ y, f₀ y ∂ν = 1 := by
      dsimp [f₀]
      rw [integral_indicator_const_one ν (hQ.periodic.measurableSet_part i₀), hQ.nu_real_A0]
    have h_diff : qStepOp P t 1 η x - θ₀ ^ t * η x = 0 := by
      refine eq_zero_of_abs_le_mul_pow hQ.alpha_pos.le hQ.alpha_lt_one
        (C := C_Q * qStepOp P t 1 V x + θ₀ ^ t * C_Q * α * V x) fun k ↦ ?_
      have hInt_f₀ : Integrable f₀ ((P ^ (t + k * t)) x) :=
        hQ.periodic.subMarkov.integrable_of_bdd (t + k * t) x hf₀_meas hf₀_bdd
      have hcomp : semigrpOp P t (qStepOp P t k f₀) x = qStepOp P t (k + 1) f₀ x := by
        rw [qStepOp_eq_semigrpOp, qStepOp_def, ← semigrpOp_add_steps t (k * t) hInt_f₀]
        congr 2
        ring
      have hInt_qk : Integrable (qStepOp P t k f₀) ((P ^ t) x) := by
        rw [qStepOp_eq_semigrpOp]
        exact integrable_semigrpOp_of_add t (k * t) hInt_f₀
      have hInt_sub : Integrable (fun y ↦ (θ₀ ^ (k * t))⁻¹ * qStepOp P t k f₀ y - η y)
          ((P ^ t) x) :=
        (hInt_qk.const_mul (θ₀ ^ (k * t))⁻¹).sub (hQ.integrable_eta_pow t x)
      have hcompl_t : ((P ^ t) x) (A i₀)ᶜ = 0 := by
        have hidx : cyclicIndex hQ.periodic (i₀.1 + t) = i₀ := by
          rw [cyclicIndex_add_period, cyclicIndex_coe]
        simpa [hidx] using hQ.periodic.pow_apply_compl_cyclicIndex t i₀ hx
      have hbound_ae : ∀ᵐ y ∂(P ^ t) x,
          |(θ₀ ^ (k * t))⁻¹ * qStepOp P t k f₀ y - η y| ≤ C_Q * α ^ k * V y := by
        filter_upwards [ae_mem_of_compl_eq_zero hcompl_t] with y hy
        simpa [hnu_f₀] using hQ.q_estimate f₀ hf₀_meas hf₀_le_V k y hy
      have hstep1 : |(θ₀ ^ (k * t))⁻¹ * qStepOp P t (k + 1) f₀ x - qStepOp P t 1 η x| ≤
          C_Q * α ^ k * qStepOp P t 1 V x := by
        have hlin : (θ₀ ^ (k * t))⁻¹ * qStepOp P t (k + 1) f₀ x - qStepOp P t 1 η x =
            semigrpOp P t (fun y ↦ (θ₀ ^ (k * t))⁻¹ * qStepOp P t k f₀ y - η y) x := by
          rw [qStepOp_one, semigrpOp_sub (hInt_qk.const_mul _) (hQ.integrable_eta_pow t x),
            semigrpOp_const_mul, hcomp]
        rw [hlin]
        calc
          |semigrpOp P t (fun y ↦ (θ₀ ^ (k * t))⁻¹ * qStepOp P t k f₀ y - η y) x| ≤
              semigrpOp P t (fun y ↦ |(θ₀ ^ (k * t))⁻¹ * qStepOp P t k f₀ y - η y|) x :=
            abs_semigrpOp_le P t _ x
          _ ≤ semigrpOp P t (fun y ↦ C_Q * α ^ k * V y) x :=
            semigrpOp_mono_ae hInt_sub.norm ((hQ.integrable_V_pow t x).const_mul _) hbound_ae
          _ = C_Q * α ^ k * qStepOp P t 1 V x := by
            rw [qStepOp_one, semigrpOp_const_mul]
      have hstep2_raw := hQ.q_estimate f₀ hf₀_meas hf₀_le_V (k + 1) x hx
      rw [hnu_f₀, mul_one] at hstep2_raw
      have hθ_pos : 0 < θ₀ ^ t := pow_pos hQ.theta0_pos t
      have hpow_mul := pow_mul_inv_succ_mul hQ.theta0_pos k t
      have hstep2 : |(θ₀ ^ (k * t))⁻¹ * qStepOp P t (k + 1) f₀ x - θ₀ ^ t * η x| ≤
          θ₀ ^ t * C_Q * α * V x * α ^ k := by
        have hmul := mul_le_mul_of_nonneg_left hstep2_raw hθ_pos.le
        rw [← abs_of_pos hθ_pos, ← abs_mul, mul_sub, ← mul_assoc, hpow_mul] at hmul
        calc
          |(θ₀ ^ (k * t))⁻¹ * qStepOp P t (k + 1) f₀ x - θ₀ ^ t * η x| ≤
              |θ₀ ^ t| * (C_Q * α ^ (k + 1) * V x) := hmul
          _ = θ₀ ^ t * C_Q * α * V x * α ^ k := by
            rw [abs_of_pos hθ_pos, pow_succ]
            ring
      have htri : |qStepOp P t 1 η x - θ₀ ^ t * η x| ≤
          |(θ₀ ^ (k * t))⁻¹ * qStepOp P t (k + 1) f₀ x - qStepOp P t 1 η x| +
            |(θ₀ ^ (k * t))⁻¹ * qStepOp P t (k + 1) f₀ x - θ₀ ^ t * η x| := by
        rw [abs_sub_comm ((θ₀ ^ (k * t))⁻¹ * qStepOp P t (k + 1) f₀ x) (qStepOp P t 1 η x)]
        exact abs_sub_le _ _ _
      linarith
    linarith
  · rcases hQ.periodic.exists_mem x with ⟨i, hi⟩
    have hne : i₀.1 ≠ (i.1 + t) % t := by
      intro hEq
      have hidx : i₀ = i := by
        ext
        simpa [Nat.add_mod_right, Nat.mod_eq_of_lt i.2] using hEq
      exact hx (hidx ▸ hi)
    rw [qStepOp_one, hQ.periodic.semigrpOp_eq_zero_of_support t i i₀ hi hQ.eta_eq_zero_outside hne,
      hQ.eta_eq_zero_outside x hx, mul_zero]

/-- Multi-step eigenfunction invariance `Q_k η(x) = (θ₀^t)^k η(x)` for all `k ∈ ℕ` and `x ∈ E`. -/
theorem HasAperiodicQEstimate.qStepOp_eta {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (k : ℕ) (x : E) :
    qStepOp P t k η x = (θ₀ ^ t) ^ k * η x := by
  induction k generalizing x with
  | zero =>
    rw [qStepOp_zero P t hQ.measurable_eta x, pow_zero, one_mul]
  | succ k ih =>
    have hadd : (k + 1) * t = t + k * t := by ring
    rw [qStepOp_def, hadd, semigrpOp_add_steps t (k * t) (hQ.integrable_eta_pow (t + k * t) x)]
    have hcongr : semigrpOp P (k * t) η = fun y ↦ (θ₀ ^ t) ^ k * η y := by
      ext y
      rw [← qStepOp_def, ih y]
    rw [hcongr, semigrpOp_const_mul, ← qStepOp_one, hQ.qStepOp_one_eta x, pow_succ]
    ring

/-- Normalization `ν(η) = 1` implied by `\eqref{eq:lemme-note}` and `Q_k η = θ₀^{k t} η`. -/
theorem HasAperiodicQEstimate.integral_eta_nu {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    ∫ x, η x ∂ν = 1 := by
  rcases hQ.exists_eta_pos with ⟨x₀, hx₀, hηpos⟩
  have hBpos : 0 < etaRatioBound := hQ.etaRatioBound_pos
  let f : E → ℝ := fun y ↦ etaRatioBound⁻¹ * η y
  have hf_meas : Measurable f := measurable_const.mul hQ.measurable_eta
  have hf_le_V : ∀ y ∈ A ⟨0, hQ.periodic.period_pos⟩, |f y| ≤ V y := fun y hy ↦ by
    dsimp [f]
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hBpos.le) (hQ.eta_nonneg y))]
    calc
      etaRatioBound⁻¹ * η y ≤ etaRatioBound⁻¹ * (etaRatioBound * V y) :=
        mul_le_mul_of_nonneg_left (hQ.eta_le_mul_V y hy) (inv_nonneg.mpr hBpos.le)
      _ = V y := inv_mul_cancel_left₀ hBpos.ne' (V y)
  have h_zero : (etaRatioBound⁻¹ * η x₀) * (1 - ∫ x, η x ∂ν) = 0 := by
    refine eq_zero_of_abs_le_mul_pow hQ.alpha_pos.le hQ.alpha_lt_one (C := C_Q * V x₀) fun k ↦ ?_
    have hq := hQ.q_estimate f hf_meas hf_le_V k x₀ hx₀
    have hqk : qStepOp P t k f x₀ = etaRatioBound⁻¹ * ((θ₀ ^ t) ^ k * η x₀) := by
      rw [qStepOp_def, semigrpOp_const_mul, ← qStepOp_def, hQ.qStepOp_eta k x₀]
    have hpow : (θ₀ ^ (k * t))⁻¹ * (θ₀ ^ t) ^ k = 1 := by
      rw [Nat.mul_comm k t, pow_mul]
      exact inv_mul_cancel₀ (pow_ne_zero k (pow_ne_zero t hQ.theta0_pos.ne'))
    have hint : ∫ y, f y ∂ν = etaRatioBound⁻¹ * ∫ y, η y ∂ν := integral_const_mul _ _
    have hId : (θ₀ ^ (k * t))⁻¹ * qStepOp P t k f x₀ - η x₀ * ∫ y, f y ∂ν =
        (etaRatioBound⁻¹ * η x₀) * (1 - ∫ x, η x ∂ν) := by
      rw [hqk, hint]
      calc
        (θ₀ ^ (k * t))⁻¹ * (etaRatioBound⁻¹ * ((θ₀ ^ t) ^ k * η x₀)) -
            η x₀ * (etaRatioBound⁻¹ * ∫ y, η y ∂ν) =
          etaRatioBound⁻¹ * η x₀ * ((θ₀ ^ (k * t))⁻¹ * (θ₀ ^ t) ^ k) -
            etaRatioBound⁻¹ * η x₀ * ∫ y, η y ∂ν := by ring
        _ = (etaRatioBound⁻¹ * η x₀) * (1 - ∫ x, η x ∂ν) := by
          rw [hpow]
          ring
    rw [← hId]
    simpa [mul_assoc, mul_comm, mul_left_comm] using hq
  have hfac_ne : etaRatioBound⁻¹ * η x₀ ≠ 0 :=
    mul_ne_zero (inv_ne_zero hBpos.ne') hηpos.ne'
  have hsub : 1 - ∫ x, η x ∂ν = 0 := (mul_eq_zero.mp h_zero).resolve_left hfac_ne
  linarith

/-- Under `HasAperiodicQEstimate`, `1 ≤ etaRatioBound * ∫ x, V x ∂ν`. -/
theorem HasAperiodicQEstimate.one_le_etaRatioBound_mul_integral_V {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    1 ≤ etaRatioBound * ∫ x, V x ∂ν := by
  rw [← hQ.integral_eta_nu, ← integral_const_mul]
  exact integral_mono hQ.integrable_eta_nu (hQ.integrable_V_nu.const_mul _) hQ.eta_le_mul_V_all

/-- Under `HasAperiodicQEstimate`, `1 ≤ etaRatioBound * (∫ x, V x ∂ν) + C_Q * α`. -/
theorem HasAperiodicQEstimate.one_le_lyapunovConst {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    1 ≤ etaRatioBound * (∫ x, V x ∂ν) + C_Q * α := by
  have h1 := hQ.one_le_etaRatioBound_mul_integral_V
  have h2 : 0 ≤ C_Q * α := mul_nonneg hQ.C_Q_nonneg hQ.alpha_pos.le
  linarith

/-- One-period QSD invariance of `ν` on `V`-bounded measurable functions: for every measurable
`g : E → ℝ` with `∀ x ∈ A_0, |g x| ≤ V x`, `\nu P_t g = θ₀^t \nu(g)`. -/
theorem HasAperiodicQEstimate.measureSemigrpPair_t_nu {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {g : E → ℝ}
    (hg_meas : Measurable g) (hg_le : ∀ x ∈ A ⟨0, hQ.periodic.period_pos⟩, |g x| ≤ V x) :
    measureSemigrpPair P t ν g = θ₀ ^ t * ∫ y, g y ∂ν := by
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel
  let i₀ : Fin t := ⟨0, hQ.periodic.period_pos⟩
  let g₀ : E → ℝ := (A i₀).indicator g
  have hg₀_meas : Measurable g₀ := hg_meas.indicator (hQ.periodic.measurableSet_part i₀)
  have hg₀_le_all : ∀ x, |g₀ x| ≤ V x := fun x ↦ by
    by_cases hx : x ∈ A i₀
    · simpa [g₀, hx] using hg_le x hx
    · simp [g₀, hx, hQ.V_nonneg x]
  have hpair_eq : measureSemigrpPair P t ν g = measureSemigrpPair P t ν g₀ := by
    have hidx : cyclicIndex hQ.periodic (i₀.1 + t) = i₀ := by
      rw [cyclicIndex_add_period, cyclicIndex_coe]
    simpa [g₀, hidx] using
      hQ.periodic.measureSemigrpPair_eq_indicator_cyclicIndex t i₀ hQ.nu_support_A0 g
  have hint_eq : ∫ y, g₀ y ∂ν = ∫ y, g y ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_of_compl_eq_zero hQ.nu_support_A0] with y hy
    exact Set.indicator_of_mem hy g
  rw [hpair_eq, ← hint_eq]
  let M : ℝ := etaRatioBound * (∫ y, V y ∂ν) + C_Q * α
  have hM_pos : 0 < M := zero_lt_one.trans_le hQ.one_le_lyapunovConst
  let h : E → ℝ := semigrpOp P t g₀
  have hh_meas : Measurable h := measurable_semigrpOp P t hg₀_meas
  have hInt_g₀ : ∀ m x, Integrable g₀ ((P ^ m) x) := fun m x ↦
    (hQ.integrable_V_pow m x).mono' hg₀_meas.aestronglyMeasurable
      (Eventually.of_forall hg₀_le_all)
  have hh_le : ∀ x ∈ A i₀, |h x| ≤ M * V x := fun x hx ↦ by
    calc
      |semigrpOp P t g₀ x| ≤ semigrpOp P t (fun y ↦ |g₀ y|) x := abs_semigrpOp_le P t g₀ x
      _ ≤ semigrpOp P t V x :=
        semigrpOp_mono (hInt_g₀ t x).norm (hQ.integrable_V_pow t x) hg₀_le_all
      _ ≤ M * V x := by
        rw [← qStepOp_one]
        exact hQ.qStepOp_one_V_le hx
  let hScaled : E → ℝ := fun x ↦ M⁻¹ * h x
  have hhScaled_meas : Measurable hScaled := measurable_const.mul hh_meas
  have hhScaled_le : ∀ x ∈ A i₀, |hScaled x| ≤ V x := fun x hx ↦ by
    dsimp [hScaled]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
    calc
      M⁻¹ * |h x| ≤ M⁻¹ * (M * V x) :=
        mul_le_mul_of_nonneg_left (hh_le x hx) (inv_nonneg.mpr hM_pos.le)
      _ = V x := inv_mul_cancel_left₀ hM_pos.ne' (V x)
  rcases hQ.exists_eta_pos with ⟨x₀, hx₀, hηpos⟩
  have h_zero : η x₀ * (measureSemigrpPair P t ν g₀ - θ₀ ^ t * ∫ y, g₀ y ∂ν) = 0 := by
    refine eq_zero_of_abs_le_mul_pow hQ.alpha_pos.le hQ.alpha_lt_one
        (C := (M + θ₀ ^ t * α) * C_Q * V x₀) fun k ↦ ?_
    have hcomp : qStepOp P t k hScaled x₀ = M⁻¹ * qStepOp P t (k + 1) g₀ x₀ := by
      have hadd : (k + 1) * t = k * t + t := by ring
      rw [qStepOp_def, semigrpOp_const_mul, qStepOp_def, hadd,
        semigrpOp_add_steps (k * t) t (hInt_g₀ (k * t + t) x₀)]
    have h1_raw := hQ.q_estimate hScaled hhScaled_meas hhScaled_le k x₀ hx₀
    have hint_hScaled : ∫ y, hScaled y ∂ν = M⁻¹ * measureSemigrpPair P t ν g₀ := by
      rw [measureSemigrpPair_def]
      exact integral_const_mul M⁻¹ h
    have h1 : |(θ₀ ^ (k * t))⁻¹ * qStepOp P t (k + 1) g₀ x₀ -
        η x₀ * measureSemigrpPair P t ν g₀| ≤ M * C_Q * V x₀ * α ^ k := by
      have hmul := mul_le_mul_of_nonneg_left h1_raw hM_pos.le
      rw [← abs_of_pos hM_pos, ← abs_mul, hcomp, hint_hScaled] at hmul
      have hId : M * ((θ₀ ^ (k * t))⁻¹ * (M⁻¹ * qStepOp P t (k + 1) g₀ x₀) -
          η x₀ * (M⁻¹ * measureSemigrpPair P t ν g₀)) =
          (θ₀ ^ (k * t))⁻¹ * qStepOp P t (k + 1) g₀ x₀ -
            η x₀ * measureSemigrpPair P t ν g₀ := by
        calc
          M * ((θ₀ ^ (k * t))⁻¹ * (M⁻¹ * qStepOp P t (k + 1) g₀ x₀) -
              η x₀ * (M⁻¹ * measureSemigrpPair P t ν g₀)) =
            (M * M⁻¹) * ((θ₀ ^ (k * t))⁻¹ * qStepOp P t (k + 1) g₀ x₀ -
              η x₀ * measureSemigrpPair P t ν g₀) := by ring
          _ = (θ₀ ^ (k * t))⁻¹ * qStepOp P t (k + 1) g₀ x₀ -
              η x₀ * measureSemigrpPair P t ν g₀ := by
            rw [mul_inv_cancel₀ hM_pos.ne', one_mul]
      rw [hId, abs_of_pos hM_pos] at hmul
      linarith
    have h2_raw := hQ.q_estimate g₀ hg₀_meas (fun x _ ↦ hg₀_le_all x) (k + 1) x₀ hx₀
    have hθ_pos : 0 < θ₀ ^ t := pow_pos hQ.theta0_pos t
    have hpow_mul := pow_mul_inv_succ_mul hQ.theta0_pos k t
    have h2 : |(θ₀ ^ (k * t))⁻¹ * qStepOp P t (k + 1) g₀ x₀ -
        η x₀ * (θ₀ ^ t * ∫ y, g₀ y ∂ν)| ≤ θ₀ ^ t * α * C_Q * V x₀ * α ^ k := by
      have hmul := mul_le_mul_of_nonneg_left h2_raw hθ_pos.le
      rw [← abs_of_pos hθ_pos, ← abs_mul] at hmul
      have hId : θ₀ ^ t * ((θ₀ ^ ((k + 1) * t))⁻¹ * qStepOp P t (k + 1) g₀ x₀ -
          η x₀ * ∫ y, g₀ y ∂ν) =
          (θ₀ ^ (k * t))⁻¹ * qStepOp P t (k + 1) g₀ x₀ -
            η x₀ * (θ₀ ^ t * ∫ y, g₀ y ∂ν) := by
        calc
          θ₀ ^ t * ((θ₀ ^ ((k + 1) * t))⁻¹ * qStepOp P t (k + 1) g₀ x₀ -
              η x₀ * ∫ y, g₀ y ∂ν) =
            (θ₀ ^ t * (θ₀ ^ ((k + 1) * t))⁻¹) * qStepOp P t (k + 1) g₀ x₀ -
              η x₀ * (θ₀ ^ t * ∫ y, g₀ y ∂ν) := by ring
          _ = (θ₀ ^ (k * t))⁻¹ * qStepOp P t (k + 1) g₀ x₀ -
              η x₀ * (θ₀ ^ t * ∫ y, g₀ y ∂ν) := by rw [hpow_mul]
      rw [hId, pow_succ, abs_of_pos hθ_pos] at hmul
      linarith
    have htri : |η x₀ * (measureSemigrpPair P t ν g₀ - θ₀ ^ t * ∫ y, g₀ y ∂ν)| ≤
        |(θ₀ ^ (k * t))⁻¹ * qStepOp P t (k + 1) g₀ x₀ -
          η x₀ * measureSemigrpPair P t ν g₀| +
        |(θ₀ ^ (k * t))⁻¹ * qStepOp P t (k + 1) g₀ x₀ -
          η x₀ * (θ₀ ^ t * ∫ y, g₀ y ∂ν)| := by
      rw [mul_sub,
        abs_sub_comm ((θ₀ ^ (k * t))⁻¹ * qStepOp P t (k + 1) g₀ x₀)
          (η x₀ * measureSemigrpPair P t ν g₀)]
      exact abs_sub_le _ _ _
    linarith
  have hsub : measureSemigrpPair P t ν g₀ - θ₀ ^ t * ∫ y, g₀ y ∂ν = 0 :=
    (mul_eq_zero.mp h_zero).resolve_left hηpos.ne'
  linarith

/-- One-period measure action invariance `\nu P_t = θ₀^t \nu`. -/
theorem HasAperiodicQEstimate.measureAct_t_nu {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    measureAct P t ν = ENNReal.ofReal (θ₀ ^ t) • ν := by
  have : IsProbabilityMeasure ν := hQ.isProb_nu
  ext s hs
  have hg_meas : Measurable (s.indicator (fun _ ↦ (1 : ℝ))) := measurable_const.indicator hs
  have hg_le : ∀ x ∈ A ⟨0, hQ.periodic.period_pos⟩,
      |s.indicator (fun _ ↦ (1 : ℝ)) x| ≤ V x := fun x hx ↦ by
    have h1 : |s.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
      by_cases hxs : x ∈ s <;> simp [hxs]
    exact h1.trans (hQ.one_le_V x hx)
  have hpair := hQ.measureSemigrpPair_t_nu hg_meas hg_le
  rw [hQ.periodic.subMarkov.measureSemigrpPair_indicator_one t ν hs,
    integral_indicator_const_one ν hs] at hpair
  have hfin1 : measureAct P t ν s ≠ ⊤ := by
    have hle : measureAct P t ν s ≤ 1 := by
      rw [measureAct_apply P t ν hs]
      calc
        ∫⁻ x, (P ^ t) x s ∂ν ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂ν :=
          lintegral_mono fun x ↦ (measure_mono (Set.subset_univ s)).trans
            ((isSubMarkovKernel_iff _).mp (hQ.periodic.subMarkov.pow t) x)
        _ = 1 := by simp
    exact (hle.trans_lt ENNReal.one_lt_top).ne
  have hfin2 : (ENNReal.ofReal (θ₀ ^ t) • ν) s ≠ ⊤ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν s)
  rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin2]
  change (measureAct P t ν).real s = ((ENNReal.ofReal (θ₀ ^ t) • ν) s).toReal
  rw [hpair, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hQ.theta0_pos.le t), measureReal_def]

/-- Multi-period measure action invariance `\nu P_{k t} = (θ₀^t)^k \nu` for all `k ∈ ℕ`. -/
theorem HasAperiodicQEstimate.measureAct_mul_t_nu {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (k : ℕ) :
    measureAct P (k * t) ν = ENNReal.ofReal ((θ₀ ^ t) ^ k) • ν := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hadd : (k + 1) * t = k * t + t := by ring
    rw [hadd, ← measureAct_add P (k * t) t ν, ih, measureAct_smul, hQ.measureAct_t_nu,
      smul_smul, ← ENNReal.ofReal_mul (pow_nonneg (pow_nonneg hQ.theta0_pos.le t) k), pow_succ]

/-- Multi-period QSD pairing identity `\nu P_{k t} g = (θ₀^t)^k \nu(g)` for all `k ∈ ℕ` and every
measurable `g : E → ℝ` with `∀ x ∈ A_0, |g x| ≤ V x`. -/
theorem HasAperiodicQEstimate.measureSemigrpPair_mul_t_nu {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (k : ℕ) {g : E → ℝ}
    (hg_meas : Measurable g) (hg_le : ∀ x ∈ A ⟨0, hQ.periodic.period_pos⟩, |g x| ≤ V x) :
    measureSemigrpPair P (k * t) ν g = (θ₀ ^ t) ^ k * ∫ y, g y ∂ν := by
  let i₀ : Fin t := ⟨0, hQ.periodic.period_pos⟩
  let g₀ : E → ℝ := (A i₀).indicator g
  have hg₀_meas : Measurable g₀ := hg_meas.indicator (hQ.periodic.measurableSet_part i₀)
  have hg₀_le_all : ∀ x, |g₀ x| ≤ V x := fun x ↦ by
    by_cases hx : x ∈ A i₀
    · simpa [g₀, hx] using hg_le x hx
    · simp [g₀, hx, hQ.V_nonneg x]
  have hInt_g₀_nu : Integrable g₀ ν :=
    hQ.integrable_V_nu.mono' hg₀_meas.aestronglyMeasurable (Eventually.of_forall hg₀_le_all)
  have hInt_act : Integrable g₀ (measureAct P (k * t) ν) := by
    rw [hQ.measureAct_mul_t_nu k]
    exact hInt_g₀_nu.smul_measure ENNReal.ofReal_ne_top
  have hpair_eq : measureSemigrpPair P (k * t) ν g = measureSemigrpPair P (k * t) ν g₀ := by
    have hidx : cyclicIndex hQ.periodic (i₀.1 + k * t) = i₀ := by
      rw [cyclicIndex_add_mul_period, cyclicIndex_coe]
    simpa [g₀, hidx] using
      hQ.periodic.measureSemigrpPair_eq_indicator_cyclicIndex (k * t) i₀ hQ.nu_support_A0 g
  have hint_eq : ∫ y, g₀ y ∂ν = ∫ y, g y ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_of_compl_eq_zero hQ.nu_support_A0] with y hy
    exact Set.indicator_of_mem hy g
  rw [hpair_eq, measureSemigrpPair_eq_integral_measureAct (k * t) ν hInt_act,
    hQ.measureAct_mul_t_nu k, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg (pow_nonneg hQ.theta0_pos.le t) k), smul_eq_mul, hint_eq]

/-- Under `HasAperiodicQEstimate`, `ν` is a quasi-stationary distribution for `(Q_k)_{k ∈ ℕ}` on
`A_0` with absorption rate `θ₀ ^ t` (`IsQSDOnA0 P t A ν (θ₀ ^ t)`). -/
theorem HasAperiodicQEstimate.isQSDOnA0_nu {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    IsQSDOnA0 P t A ν (θ₀ ^ t) where
  period_pos := hQ.periodic.period_pos
  isProb := hQ.isProb_nu
  support_A0 := hQ.nu_support_A0
  rate_pos := pow_pos hQ.theta0_pos t
  measureAct_mul_eq := hQ.measureAct_mul_t_nu

/-- Every measurable function `f : E → ℝ` bounded by `1` in absolute value belongs to
`\mathcal{B}_V` (`note_periodic_2022_10_21.tex`, line 368). -/
theorem HasAperiodicQEstimate.memBV_of_abs_le_one {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {f : E → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ 1) :
    memBV P t A V f := by
  rw [memBV_iff]
  refine ⟨hQ.periodic.period_pos, hf_meas,
    fun m x ↦ hQ.periodic.subMarkov.integrable_of_bdd m x hf_meas hf_bdd, fun i x hx ↦ ?_⟩
  have hind_bdd : ∀ y, |(A i).indicator f y| ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ A i
    · simpa [hy] using hf_bdd y
    · simp [hy]
  have hInt_ind : Integrable (fun y ↦ |(A i).indicator f y|) ((P ^ i.1) x) :=
    hQ.periodic.subMarkov.integrable_of_bdd i.1 x
      (hf_meas.indicator (hQ.periodic.measurableSet_part i)).norm (M := 1)
      (fun y ↦ by simpa using hind_bdd y)
  have hInt_one : Integrable (fun _ : E ↦ (1 : ℝ)) ((P ^ i.1) x) :=
    hQ.periodic.subMarkov.integrable_of_bdd i.1 x measurable_const (M := 1) (fun _ ↦ by simp)
  calc
    |semigrpOp P i.1 ((A i).indicator f) x| ≤
        semigrpOp P i.1 (fun y ↦ |(A i).indicator f y|) x :=
      abs_semigrpOp_le P i.1 _ x
    _ ≤ semigrpOp P i.1 (fun _ ↦ (1 : ℝ)) x :=
      semigrpOp_mono hInt_ind hInt_one hind_bdd
    _ ≤ 1 := hQ.periodic.subMarkov.semigrpOp_const_one_le_one i.1 x
    _ ≤ V x := hQ.one_le_V x hx

/-- The constant function `1` belongs to `\mathcal{B}_V`. -/
theorem HasAperiodicQEstimate.memBV_const_one {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    memBV P t A V (fun _ ↦ (1 : ℝ)) :=
  hQ.memBV_of_abs_le_one measurable_const (fun _ ↦ by simp)

/-- The indicator function `s.indicator 1` of any measurable set `s` belongs to `\mathcal{B}_V`. -/
theorem HasAperiodicQEstimate.memBV_indicator_one {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {s : Set E}
    (hs : MeasurableSet s) :
    memBV P t A V (s.indicator (fun _ ↦ (1 : ℝ))) :=
  hQ.memBV_of_abs_le_one (measurable_const.indicator hs) fun x ↦ by
    by_cases hxs : x ∈ s <;> simp [hxs]

/-- Non-emptiness of `\mathcal{B}_V` via `P_j g` (`note_periodic_2022_10_21.tex`, lines 366–368):
for any `j : Fin t` and any measurable `g : E → ℝ` vanishing outside `A_0` with
`|g x| ≤ V x / (‖η / V‖_∞ ν(V) + C_Q α)` on `A_0`, `P_j g ∈ \mathcal{B}_V`. -/
theorem HasAperiodicQEstimate.memBV_semigrpOp {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (j : Fin t) {g : E → ℝ}
    (hg_meas : Measurable g)
    (hg_out : ∀ x ∉ A ⟨0, hQ.periodic.period_pos⟩, g x = 0)
    (hg_le : ∀ x ∈ A ⟨0, hQ.periodic.period_pos⟩,
      |g x| ≤ V x / (etaRatioBound * (∫ y, V y ∂ν) + C_Q * α)) :
    memBV P t A V (semigrpOp P j.1 g) := by
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel
  let i₀ : Fin t := ⟨0, hQ.periodic.period_pos⟩
  let M : ℝ := etaRatioBound * (∫ y, V y ∂ν) + C_Q * α
  have hM_ge_one : 1 ≤ M := hQ.one_le_lyapunovConst
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
  have hg_le_all : ∀ x, |g x| ≤ M⁻¹ * V x := fun x ↦ by
    by_cases hx : x ∈ A i₀
    · simpa [div_eq_inv_mul] using hg_le x hx
    · simp [hg_out x hx, hQ.V_eq_zero_outside x hx]
  have hInt_g : ∀ m x, Integrable g ((P ^ m) x) := fun m x ↦
    ((hQ.integrable_V_pow m x).const_mul M⁻¹).mono' hg_meas.aestronglyMeasurable
      (Eventually.of_forall hg_le_all)
  rw [memBV_iff]
  refine ⟨hQ.periodic.period_pos, measurable_semigrpOp P j.1 hg_meas,
    fun m x ↦ integrable_semigrpOp_of_add m j.1 (hInt_g (m + j.1) x), fun i x hx ↦ ?_⟩
  have hidx : cyclicIndex hQ.periodic (i₀.1 + i.1) = i := by
    rw [Nat.zero_add, cyclicIndex_coe]
  have h1 : semigrpOp P i.1 ((A i).indicator (semigrpOp P j.1 g)) x =
      semigrpOp P (i.1 + j.1) g x := by
    have hEq := (hQ.periodic.semigrpOp_eq_indicator_cyclicIndex i.1 i₀ hx (semigrpOp P j.1 g)).symm
    rw [hidx] at hEq
    rw [hEq, ← semigrpOp_add_steps i.1 j.1 (hInt_g (i.1 + j.1) x)]
  rw [h1]
  by_cases hmod : (i.1 + j.1) % t = 0
  · have hcases : i.1 + j.1 = 0 ∨ i.1 + j.1 = t := by
      have := i.2
      have := j.2
      by_cases hij : i.1 + j.1 < t
      · left
        have hlt_mod := Nat.mod_eq_of_lt hij
        omega
      · right
        have hge_mod : (i.1 + j.1) % t = i.1 + j.1 - t := by
          rw [Nat.mod_eq_sub_mod (not_lt.mp hij)]
          exact Nat.mod_eq_of_lt (by omega)
        omega
    rcases hcases with hzero | hperiod
    · rw [hzero, semigrpOp_zero P hg_meas x]
      calc
        |g x| ≤ M⁻¹ * V x := hg_le_all x
        _ ≤ 1 * V x :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hM_ge_one) (hQ.V_nonneg x)
        _ = V x := one_mul (V x)
    · rw [hperiod]
      calc
        |semigrpOp P t g x| ≤ semigrpOp P t (fun y ↦ |g y|) x := abs_semigrpOp_le P t g x
        _ ≤ semigrpOp P t (fun y ↦ M⁻¹ * V y) x :=
          semigrpOp_mono (hInt_g t x).norm ((hQ.integrable_V_pow t x).const_mul M⁻¹) hg_le_all
        _ = M⁻¹ * qStepOp P t 1 V x := by
          rw [qStepOp_one, semigrpOp_const_mul]
        _ ≤ M⁻¹ * (M * V x) :=
          mul_le_mul_of_nonneg_left (hQ.qStepOp_one_V_le hx) (inv_nonneg.mpr hM_pos.le)
        _ = V x := inv_mul_cancel_left₀ hM_pos.ne' (V x)
  · have hne : i₀.1 ≠ (i₀.1 + (i.1 + j.1)) % t := by
      change 0 ≠ (0 + (i.1 + j.1)) % t
      simpa using Ne.symm hmod
    rw [hQ.periodic.semigrpOp_eq_zero_of_support (i.1 + j.1) i₀ i₀ hx hg_out hne, abs_zero]
    exact hQ.V_nonneg x

/-! ### Part 3: Theorem 3.1 (`\label{thm:eta-periodic}`, `\eqref{eq:main-eta-periodic}`) -/

/-- Nonnegativity of the constant `cPrimeQ` from Theorem 3.1. -/
theorem HasAperiodicQEstimate.cPrimeQ_nonneg {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    0 ≤ cPrimeQ t V ν θ₀ C_Q α etaRatioBound := by
  rw [cPrimeQ_def]
  exact mul_nonneg (mul_nonneg hQ.C_Q_nonneg (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le _)))
    (sq_nonneg _)

/-- **Theorem 3.1 (sharp `\alpha^{n - 1}` form, `\label{thm:eta-periodic}`,
`\eqref{eq:main-eta-periodic}`, `note_periodic_2022_10_21.tex` lines 370–406)**:
Under `\eqref{eq:periodic}` and `\eqref{eq:lemme-note}`, for every `f ∈ \mathcal{B}_V`, `n ≥ 1`,
`j, k ∈ {0, ..., t - 1}`, and `x ∈ A_k`,
`|\theta_0^{-(n t + j)} P_{n t + j} f(x) - \theta_0^{-(t + j)} P_{t - k} \eta(x) \, \nu P_{k + j} f|
  \le C'_Q \alpha^{n - 1} P_{t - k} V(x)`. -/
theorem thm_eta_periodic_sharp {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {f : E → ℝ} (hf : memBV P t A V f) {n : ℕ} (hn : 1 ≤ n) (j k : Fin t) {x : E}
    (hx : x ∈ A k) :
    |(θ₀ ^ (n * t + j.1))⁻¹ * semigrpOp P (n * t + j.1) f x -
      (θ₀ ^ (t + j.1))⁻¹ * semigrpOp P (t - k.1) η x * measureSemigrpPair P (k.1 + j.1) ν f| ≤
      cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) * semigrpOp P (t - k.1) V x := by
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel
  rcases (memBV_iff P t A V f).mp hf with ⟨ht, hf_meas, hf_int, hf_BV⟩
  let i₀ : Fin t := ⟨0, ht⟩
  let i : Fin t := cyclicIndex hQ.periodic (k.1 + j.1)
  have hi_val : i.1 = (k.1 + j.1) % t := val_cyclicIndex hQ.periodic (k.1 + j.1)
  have hi_lt : i.1 < t := i.2
  have hk_lt : k.1 < t := k.2
  have hj_lt : j.1 < t := j.2
  let m : ℕ := t + j.1 - i.1
  have hm_add : m + ((n - 1) * t + i.1) = n * t + j.1 := by
    have hi_le : i.1 ≤ k.1 + j.1 := hi_val ▸ Nat.mod_le (k.1 + j.1) t
    have hmul : (n - 1) * t + t = n * t := by
      cases n with
      | zero => omega
      | succ n' => simp [Nat.succ_mul]
    omega
  have hidx_f : cyclicIndex hQ.periodic (k.1 + (n * t + j.1)) = i := by
    rw [← Nat.add_assoc, Nat.add_right_comm k.1 (n * t) j.1, cyclicIndex_add_mul_period]
  have hsem_f : semigrpOp P (n * t + j.1) f x =
      semigrpOp P (n * t + j.1) ((A i).indicator f) x := by
    simpa [hidx_f] using hQ.periodic.semigrpOp_eq_indicator_cyclicIndex (n * t + j.1) k hx f
  let g : E → ℝ := semigrpOp P i.1 ((A i).indicator f)
  have hg_meas : Measurable g :=
    measurable_semigrpOp P i.1 (hf_meas.indicator (hQ.periodic.measurableSet_part i))
  have hg_le : ∀ y ∈ A i₀, |g y| ≤ V y := hf_BV i
  have hInt_ind : ∀ r z, Integrable ((A i).indicator f) ((P ^ r) z) := fun r z ↦
    (hf_int r z).indicator (hQ.periodic.measurableSet_part i)
  have hcomp_f : semigrpOp P (n * t + j.1) ((A i).indicator f) x =
      semigrpOp P m (qStepOp P t (n - 1) g) x := by
    rw [← hm_add, semigrpOp_add_steps m ((n - 1) * t + i.1)
      (hInt_ind (m + ((n - 1) * t + i.1)) x)]
    refine semigrpOp_congr_ae (Eventually.of_forall fun y ↦ ?_)
    rw [qStepOp_def, semigrpOp_add_steps ((n - 1) * t) i.1
      (hInt_ind ((n - 1) * t + i.1) y)]
  have hInt_qg : Integrable (qStepOp P t (n - 1) g) ((P ^ m) x) := by
    have h1 := integrable_semigrpOp_of_add m ((n - 1) * t + i.1)
      (hInt_ind (m + ((n - 1) * t + i.1)) x)
    have hcongr : semigrpOp P ((n - 1) * t + i.1) ((A i).indicator f) =
        qStepOp P t (n - 1) g :=
      funext fun y ↦ by
        rw [qStepOp_def]
        exact semigrpOp_add_steps ((n - 1) * t) i.1 (hInt_ind ((n - 1) * t + i.1) y)
    rwa [hcongr] at h1
  have hm_mod : (k.1 + m) % t = 0 := by
    dsimp [m]
    rw [hi_val]
    by_cases hkj : k.1 + j.1 < t
    · rw [Nat.mod_eq_of_lt hkj, show k.1 + (t + j.1 - (k.1 + j.1)) = t by omega, Nat.mod_self]
    · have hmod : (k.1 + j.1) % t = k.1 + j.1 - t := by
        rw [Nat.mod_eq_sub_mod (not_lt.mp hkj)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod, show k.1 + (t + j.1 - (k.1 + j.1 - t)) = 2 * t by omega, Nat.mul_mod_left]
  have hcompl_m : ((P ^ m) x) (A i₀)ᶜ = 0 := by
    have hidx_m : cyclicIndex hQ.periodic (k.1 + m) = i₀ := by
      ext
      exact hm_mod
    simpa [hidx_m] using hQ.periodic.pow_apply_compl_cyclicIndex m k hx
  have hbound_ae : ∀ᵐ y ∂(P ^ m) x,
      |(θ₀ ^ ((n - 1) * t))⁻¹ * qStepOp P t (n - 1) g y - η y * ∫ z, g z ∂ν| ≤
        C_Q * α ^ (n - 1) * V y := by
    filter_upwards [ae_mem_of_compl_eq_zero hcompl_m] with y hy
    exact hQ.q_estimate g hg_meas hg_le (n - 1) y hy
  have hInt_lhs : Integrable
      (fun y ↦ (θ₀ ^ ((n - 1) * t))⁻¹ * qStepOp P t (n - 1) g y - η y * ∫ z, g z ∂ν)
      ((P ^ m) x) :=
    (hInt_qg.const_mul _).sub ((hQ.integrable_eta_pow m x).mul_const _)
  have hstep_m :
      |(θ₀ ^ ((n - 1) * t))⁻¹ * semigrpOp P (n * t + j.1) f x -
        semigrpOp P m η x * ∫ z, g z ∂ν| ≤
        C_Q * α ^ (n - 1) * semigrpOp P m V x := by
    have hlin : (θ₀ ^ ((n - 1) * t))⁻¹ * semigrpOp P (n * t + j.1) f x -
        semigrpOp P m η x * ∫ z, g z ∂ν =
        semigrpOp P m
          (fun y ↦ (θ₀ ^ ((n - 1) * t))⁻¹ * qStepOp P t (n - 1) g y - η y * ∫ z, g z ∂ν) x := by
      rw [hsem_f, hcomp_f, semigrpOp_sub (hInt_qg.const_mul _)
        ((hQ.integrable_eta_pow m x).mul_const _), semigrpOp_const_mul, semigrpOp_mul_const]
    rw [hlin]
    calc
      |semigrpOp P m
          (fun y ↦ (θ₀ ^ ((n - 1) * t))⁻¹ * qStepOp P t (n - 1) g y - η y * ∫ z, g z ∂ν) x| ≤
          semigrpOp P m
            (fun y ↦ |(θ₀ ^ ((n - 1) * t))⁻¹ * qStepOp P t (n - 1) g y - η y * ∫ z, g z ∂ν|) x :=
        abs_semigrpOp_le P m _ x
      _ ≤ semigrpOp P m (fun y ↦ C_Q * α ^ (n - 1) * V y) x :=
        semigrpOp_mono_ae hInt_lhs.norm ((hQ.integrable_V_pow m x).const_mul _) hbound_ae
      _ = C_Q * α ^ (n - 1) * semigrpOp P m V x := semigrpOp_const_mul P m _ V x
  have hint_g : ∫ z, g z ∂ν = measureSemigrpPair P i.1 ν f := by
    have hidx_i : cyclicIndex hQ.periodic (i₀.1 + i.1) = i := by
      rw [Nat.zero_add, cyclicIndex_coe]
    have hpair := hQ.periodic.measureSemigrpPair_eq_indicator_cyclicIndex i.1 i₀ hQ.nu_support_A0 f
    rw [hidx_i] at hpair
    rw [← measureSemigrpPair_def]
    exact hpair.symm
  let M : ℝ := etaRatioBound * (∫ y, V y ∂ν) + C_Q * α
  have hM_ge_one : 1 ≤ M := hQ.one_le_lyapunovConst
  have h_eta_and_V :
      semigrpOp P m η x * ∫ z, g z ∂ν =
        semigrpOp P (t - k.1) η x * measureSemigrpPair P (k.1 + j.1) ν f ∧
      semigrpOp P m V x ≤ M ^ 2 * semigrpOp P (t - k.1) V x := by
    by_cases hkj : k.1 + j.1 < t
    · have hi_eq : i.1 = k.1 + j.1 := by rw [hi_val, Nat.mod_eq_of_lt hkj]
      have hm_eq : m = t - k.1 := by dsimp [m]; omega
      refine ⟨by rw [hm_eq, hint_g, hi_eq], ?_⟩
      rw [hm_eq]
      have hV_nonneg : 0 ≤ semigrpOp P (t - k.1) V x := semigrpOp_nonneg _ hQ.V_nonneg x
      have hM2 : 1 ≤ M ^ 2 := by nlinarith
      nlinarith
    · have hi_eq : i.1 = k.1 + j.1 - t := by
        rw [hi_val, Nat.mod_eq_sub_mod (not_lt.mp hkj)]
        exact Nat.mod_eq_of_lt (by omega)
      have hti : t + i.1 = k.1 + j.1 := by omega
      have hm_eq : m = (t - k.1) + t := by dsimp [m]; omega
      constructor
      · have h_eta : semigrpOp P m η x = θ₀ ^ t * semigrpOp P (t - k.1) η x := by
          rw [hm_eq, semigrpOp_add_steps (t - k.1) t (hQ.integrable_eta_pow ((t - k.1) + t) x)]
          have hcongr : semigrpOp P t η = fun y ↦ θ₀ ^ t * η y :=
            funext fun y ↦ by rw [← qStepOp_one, hQ.qStepOp_one_eta y]
          rw [hcongr, semigrpOp_const_mul]
        have h_nu : θ₀ ^ t * ∫ z, g z ∂ν = measureSemigrpPair P (k.1 + j.1) ν f := by
          rw [← hQ.measureSemigrpPair_t_nu hg_meas hg_le]
          have hcomp_nu : measureSemigrpPair P t ν g =
              measureSemigrpPair P (t + i.1) ν ((A i).indicator f) := by
            rw [measureSemigrpPair_def, measureSemigrpPair_def]
            exact integral_congr_ae (Eventually.of_forall fun z ↦
              (semigrpOp_add_steps t i.1 (hInt_ind (t + i.1) z)).symm)
          have hidx_ti : cyclicIndex hQ.periodic (i₀.1 + (t + i.1)) = i := by
            rw [Nat.zero_add, Nat.add_comm t i.1, cyclicIndex_add_period, cyclicIndex_coe]
          have hpair_ti :=
            hQ.periodic.measureSemigrpPair_eq_indicator_cyclicIndex (t + i.1) i₀ hQ.nu_support_A0 f
          rw [hidx_ti] at hpair_ti
          rw [hcomp_nu, ← hpair_ti, hti]
        rw [h_eta, mul_right_comm, h_nu, mul_comm]
      · rw [hm_eq, semigrpOp_add_steps (t - k.1) t (hQ.integrable_V_pow ((t - k.1) + t) x)]
        have hQ1V_le_all : ∀ y, semigrpOp P t V y ≤ M * V y := fun y ↦ by
          by_cases hy : y ∈ A i₀
          · rw [← qStepOp_one]
            exact hQ.qStepOp_one_V_le hy
          · rcases hQ.periodic.exists_mem y with ⟨l, hl⟩
            have hne : i₀.1 ≠ (l.1 + t) % t := fun hEq ↦
              hy ((by ext; simpa [Nat.add_mod_right, Nat.mod_eq_of_lt l.2] using hEq : i₀ = l) ▸ hl)
            rw [hQ.periodic.semigrpOp_eq_zero_of_support t l i₀ hl hQ.V_eq_zero_outside hne,
              hQ.V_eq_zero_outside y hy, mul_zero]
        have hInt_Q1V : Integrable (semigrpOp P t V) ((P ^ (t - k.1)) x) :=
          integrable_semigrpOp_of_add (t - k.1) t (hQ.integrable_V_pow ((t - k.1) + t) x)
        have hle1 : semigrpOp P (t - k.1) (semigrpOp P t V) x ≤
            M * semigrpOp P (t - k.1) V x := by
          calc
            semigrpOp P (t - k.1) (semigrpOp P t V) x ≤
                semigrpOp P (t - k.1) (fun y ↦ M * V y) x :=
              semigrpOp_mono hInt_Q1V ((hQ.integrable_V_pow (t - k.1) x).const_mul M) hQ1V_le_all
            _ = M * semigrpOp P (t - k.1) V x := semigrpOp_const_mul P (t - k.1) M V x
        have hV_nonneg : 0 ≤ semigrpOp P (t - k.1) V x := semigrpOp_nonneg _ hQ.V_nonneg x
        have hMM2 : M ≤ M ^ 2 := by nlinarith
        nlinarith
  have hθ_pos : 0 < (θ₀ ^ (t + j.1))⁻¹ := inv_pos.mpr (pow_pos hQ.theta0_pos _)
  have hpow_comb : (θ₀ ^ (t + j.1))⁻¹ * (θ₀ ^ ((n - 1) * t))⁻¹ = (θ₀ ^ (n * t + j.1))⁻¹ := by
    rw [← mul_inv, ← pow_add]
    congr 2
    cases n with
    | zero => omega
    | succ n' => simp [Nat.succ_mul]; omega
  have hθ_mono : (θ₀ ^ (t + j.1))⁻¹ ≤ (θ₀ ^ (2 * t))⁻¹ :=
    inv_anti₀ (pow_pos hQ.theta0_pos _)
      (pow_le_pow_of_le_one hQ.theta0_pos.le hQ.theta0_le_one (by omega))
  have hmul := mul_le_mul_of_nonneg_left hstep_m hθ_pos.le
  rw [← abs_of_pos hθ_pos, ← abs_mul, mul_sub, ← mul_assoc, hpow_comb, h_eta_and_V.1,
    abs_of_pos hθ_pos, ← mul_assoc] at hmul
  calc
    |(θ₀ ^ (n * t + j.1))⁻¹ * semigrpOp P (n * t + j.1) f x -
        (θ₀ ^ (t + j.1))⁻¹ * semigrpOp P (t - k.1) η x * measureSemigrpPair P (k.1 + j.1) ν f| ≤
        (θ₀ ^ (t + j.1))⁻¹ * (C_Q * α ^ (n - 1) * semigrpOp P m V x) := hmul
    _ ≤ (θ₀ ^ (2 * t))⁻¹ * (C_Q * α ^ (n - 1) * (M ^ 2 * semigrpOp P (t - k.1) V x)) := by
      refine mul_le_mul hθ_mono ?_
        (mul_nonneg (mul_nonneg hQ.C_Q_nonneg (pow_nonneg hQ.alpha_pos.le _))
          (semigrpOp_nonneg _ hQ.V_nonneg x))
        (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le _))
      exact mul_le_mul_of_nonneg_left h_eta_and_V.2
        (mul_nonneg hQ.C_Q_nonneg (pow_nonneg hQ.alpha_pos.le _))
    _ = cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) * semigrpOp P (t - k.1) V x := by
      rw [cPrimeQ_def]
      ring

/-- **Theorem 3.1 (`\alpha^n` form with `C'_Q / \alpha`, `\label{thm:eta-periodic}`)**:
for every `f ∈ \mathcal{B}_V`, `n ≥ 1`, `j, k ∈ {0, ..., t - 1}`, and `x ∈ A_k`,
`|\theta_0^{-(n t + j)} P_{n t + j} f(x) - \theta_0^{-(t + j)} P_{t - k} \eta(x) \, \nu P_{k + j} f|
  \le (C'_Q / \alpha) \alpha^n P_{t - k} V(x)`. -/
theorem thm_eta_periodic_div_alpha {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {f : E → ℝ} (hf : memBV P t A V f) {n : ℕ} (hn : 1 ≤ n) (j k : Fin t) {x : E}
    (hx : x ∈ A k) :
    |(θ₀ ^ (n * t + j.1))⁻¹ * semigrpOp P (n * t + j.1) f x -
      (θ₀ ^ (t + j.1))⁻¹ * semigrpOp P (t - k.1) η x * measureSemigrpPair P (k.1 + j.1) ν f| ≤
      (cPrimeQ t V ν θ₀ C_Q α etaRatioBound / α) * α ^ n * semigrpOp P (t - k.1) V x := by
  have hpow : (cPrimeQ t V ν θ₀ C_Q α etaRatioBound / α) * α ^ n =
      cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) := by
    have hn_eq : n = n - 1 + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hn_eq, pow_succ]
    rw [div_eq_mul_inv, mul_assoc, mul_left_comm α⁻¹, inv_mul_cancel₀ hQ.alpha_pos.ne', mul_one]
  rw [hpow]
  exact thm_eta_periodic_sharp hQ hf hn j k hx

/-- **Theorem 3.1 (existential constant `C < +\infty` form, `\label{thm:eta-periodic}`,
`note_periodic_2022_10_21.tex` line 372)**:
there exists `C ≥ 0` such that for all `f ∈ \mathcal{B}_V`, `n ≥ 1`, `j, k : Fin t`, and `x ∈ A_k`,
`|\theta_0^{-(n t + j)} P_{n t + j} f(x) - \theta_0^{-(t + j)} P_{t - k} \eta(x) \, \nu P_{k + j} f|
  \le C \alpha^n P_{t - k} V(x)`. -/
theorem thm_eta_periodic {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → ℝ), memBV P t A V f → ∀ (n : ℕ), 1 ≤ n →
      ∀ (j k : Fin t), ∀ x ∈ A k,
        |(θ₀ ^ (n * t + j.1))⁻¹ * semigrpOp P (n * t + j.1) f x -
          (θ₀ ^ (t + j.1))⁻¹ * semigrpOp P (t - k.1) η x *
            measureSemigrpPair P (k.1 + j.1) ν f| ≤
          C * α ^ n * semigrpOp P (t - k.1) V x :=
  ⟨cPrimeQ t V ν θ₀ C_Q α etaRatioBound / α,
    div_nonneg hQ.cPrimeQ_nonneg hQ.alpha_pos.le,
    fun _ hf _ hn j k _ hx ↦ thm_eta_periodic_div_alpha hQ hf hn j k hx⟩

/-- Helper: under `Integrable (semigrpOp P (t - k.1) V) (μ.restrict (A k))`, both
`semigrpOp P (t - k.1) η` and `semigrpOp P (n * t + j.1) f` (for `f ∈ \mathcal{B}_V` and `n ≥ 1`)
are integrable on `μ.restrict (A k)`. -/
theorem HasAperiodicQEstimate.integrable_semigrpOp_restrict {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {μ : Measure E} (k : Fin t)
    (hIntV : Integrable (semigrpOp P (t - k.1) V) (μ.restrict (A k))) :
    Integrable (semigrpOp P (t - k.1) η) (μ.restrict (A k)) ∧
      ∀ {f : E → ℝ}, memBV P t A V f → ∀ {n : ℕ}, 1 ≤ n → ∀ (j : Fin t),
        Integrable (semigrpOp P (n * t + j.1) f) (μ.restrict (A k)) := by
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel
  have hIntEta : Integrable (semigrpOp P (t - k.1) η) (μ.restrict (A k)) := by
    refine (hIntV.const_mul etaRatioBound).mono'
      (measurable_semigrpOp P (t - k.1) hQ.measurable_eta).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (semigrpOp_nonneg _ hQ.eta_nonneg x),
      ← semigrpOp_const_mul]
    exact semigrpOp_mono (hQ.integrable_eta_pow (t - k.1) x)
      ((hQ.integrable_V_pow (t - k.1) x).const_mul etaRatioBound) hQ.eta_le_mul_V_all
  refine ⟨hIntEta, fun {f} hf {n} hn j ↦ ?_⟩
  rcases (memBV_iff P t A V f).mp hf with ⟨_, hf_meas, _, _⟩
  let c₁ : ℝ := θ₀ ^ (n * t + j.1) * (θ₀ ^ (t + j.1))⁻¹ * |measureSemigrpPair P (k.1 + j.1) ν f|
  let c₂ : ℝ := θ₀ ^ (n * t + j.1) * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1)
  have hInt_bound : Integrable
      (fun x ↦ c₁ * semigrpOp P (t - k.1) η x + c₂ * semigrpOp P (t - k.1) V x)
      (μ.restrict (A k)) :=
    (hIntEta.const_mul c₁).add (hIntV.const_mul c₂)
  refine hInt_bound.mono' (measurable_semigrpOp P (n * t + j.1) hf_meas).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (hQ.periodic.measurableSet_part k)] with x hx
  rw [Real.norm_eq_abs]
  have hsharp := thm_eta_periodic_sharp hQ hf hn j k hx
  have hθ_pos : 0 < θ₀ ^ (n * t + j.1) := pow_pos hQ.theta0_pos _
  have htri : |(θ₀ ^ (n * t + j.1))⁻¹ * semigrpOp P (n * t + j.1) f x| ≤
      |(θ₀ ^ (t + j.1))⁻¹ * semigrpOp P (t - k.1) η x * measureSemigrpPair P (k.1 + j.1) ν f| +
        cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) * semigrpOp P (t - k.1) V x := by
    have h1 := abs_add_le
      ((θ₀ ^ (n * t + j.1))⁻¹ * semigrpOp P (n * t + j.1) f x -
        (θ₀ ^ (t + j.1))⁻¹ * semigrpOp P (t - k.1) η x * measureSemigrpPair P (k.1 + j.1) ν f)
      ((θ₀ ^ (t + j.1))⁻¹ * semigrpOp P (t - k.1) η x * measureSemigrpPair P (k.1 + j.1) ν f)
    rw [sub_add_cancel] at h1
    linarith
  have hmul := mul_le_mul_of_nonneg_left htri hθ_pos.le
  rw [abs_mul, abs_inv, abs_of_pos hθ_pos, ← mul_assoc,
    mul_inv_cancel₀ hθ_pos.ne', one_mul] at hmul
  have hrhs : θ₀ ^ (n * t + j.1) *
      (|(θ₀ ^ (t + j.1))⁻¹ * semigrpOp P (t - k.1) η x * measureSemigrpPair P (k.1 + j.1) ν f| +
        cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) * semigrpOp P (t - k.1) V x) =
      c₁ * semigrpOp P (t - k.1) η x + c₂ * semigrpOp P (t - k.1) V x := by
    have hη_nonneg : 0 ≤ semigrpOp P (t - k.1) η x := semigrpOp_nonneg _ hQ.eta_nonneg x
    have hθtj_pos : 0 < (θ₀ ^ (t + j.1))⁻¹ := inv_pos.mpr (pow_pos hQ.theta0_pos _)
    rw [abs_mul, abs_mul, abs_of_pos hθtj_pos, abs_of_nonneg hη_nonneg]
    dsimp [c₁, c₂]
    ring
  linarith

/-- Measure-integrated Theorem 3.1 on a single cyclic restriction `μ.restrict (A k)`. -/
theorem thm_eta_periodic_measure_restrict {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {μ : Measure E} (k : Fin t)
    (hIntV : Integrable (semigrpOp P (t - k.1) V) (μ.restrict (A k)))
    {f : E → ℝ} (hf : memBV P t A V f) {n : ℕ} (hn : 1 ≤ n) (j : Fin t) :
    |(θ₀ ^ (n * t + j.1))⁻¹ * measureSemigrpPair P (n * t + j.1) (μ.restrict (A k)) f -
      (θ₀ ^ (t + j.1))⁻¹ * measureSemigrpPair P (t - k.1) (μ.restrict (A k)) η *
        measureSemigrpPair P (k.1 + j.1) ν f| ≤
      cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) *
        measureSemigrpPair P (t - k.1) (μ.restrict (A k)) V := by
  have hInts := hQ.integrable_semigrpOp_restrict k hIntV
  have hIntEta := hInts.1
  have hIntF := hInts.2 hf hn j
  have hlin : (θ₀ ^ (n * t + j.1))⁻¹ * measureSemigrpPair P (n * t + j.1) (μ.restrict (A k)) f -
      (θ₀ ^ (t + j.1))⁻¹ * measureSemigrpPair P (t - k.1) (μ.restrict (A k)) η *
        measureSemigrpPair P (k.1 + j.1) ν f =
      ∫ x, ((θ₀ ^ (n * t + j.1))⁻¹ * semigrpOp P (n * t + j.1) f x -
        (θ₀ ^ (t + j.1))⁻¹ * semigrpOp P (t - k.1) η x *
          measureSemigrpPair P (k.1 + j.1) ν f) ∂(μ.restrict (A k)) := by
    rw [integral_sub (hIntF.const_mul _) ((hIntEta.const_mul _).mul_const _),
      integral_const_mul, integral_mul_const, integral_const_mul, ← measureSemigrpPair_def,
      ← measureSemigrpPair_def]
  rw [hlin]
  calc
    |∫ x, ((θ₀ ^ (n * t + j.1))⁻¹ * semigrpOp P (n * t + j.1) f x -
        (θ₀ ^ (t + j.1))⁻¹ * semigrpOp P (t - k.1) η x *
          measureSemigrpPair P (k.1 + j.1) ν f) ∂(μ.restrict (A k))| ≤
        ∫ x, |(θ₀ ^ (n * t + j.1))⁻¹ * semigrpOp P (n * t + j.1) f x -
          (θ₀ ^ (t + j.1))⁻¹ * semigrpOp P (t - k.1) η x *
            measureSemigrpPair P (k.1 + j.1) ν f| ∂(μ.restrict (A k)) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x ↦ (θ₀ ^ (n * t + j.1))⁻¹ * semigrpOp P (n * t + j.1) f x -
          (θ₀ ^ (t + j.1))⁻¹ * semigrpOp P (t - k.1) η x *
            measureSemigrpPair P (k.1 + j.1) ν f)
    _ ≤ ∫ x, (cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) *
          semigrpOp P (t - k.1) V x) ∂(μ.restrict (A k)) := by
      refine integral_mono_ae
        ((hIntF.const_mul _).sub ((hIntEta.const_mul _).mul_const _)).norm
        (hIntV.const_mul _) ?_
      filter_upwards [ae_restrict_mem (hQ.periodic.measurableSet_part k)] with x hx
      exact thm_eta_periodic_sharp hQ hf hn j k hx
    _ = cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) *
        measureSemigrpPair P (t - k.1) (μ.restrict (A k)) V := by
      rw [integral_const_mul, ← measureSemigrpPair_def]

/-- **Measure-integrated Theorem 3.1** across all cyclic partition components `μ.restrict (A i)`
(used directly in the proof of Theorem 3.2, `note_periodic_2022_10_21.tex` lines 488–496). -/
theorem thm_eta_periodic_measure {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {μ : Measure E}
    (hIntV : ∀ i : Fin t, Integrable (semigrpOp P (t - i.1) V) (μ.restrict (A i)))
    {f : E → ℝ} (hf : memBV P t A V f) {n : ℕ} (hn : 1 ≤ n) (j : Fin t) :
    |(θ₀ ^ (n * t + j.1))⁻¹ * measureSemigrpPair P (n * t + j.1) μ f -
      (θ₀ ^ (t + j.1))⁻¹ * ∑ i : Fin t,
        measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η *
          measureSemigrpPair P (i.1 + j.1) ν f| ≤
      cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) *
        ∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) V := by
  have hIntF : ∀ i : Fin t, Integrable (semigrpOp P (n * t + j.1) f) (μ.restrict (A i)) :=
    fun i ↦ (hQ.integrable_semigrpOp_restrict i (hIntV i)).2 hf hn j
  have hdecomp : measureSemigrpPair P (n * t + j.1) μ f =
      ∑ i : Fin t, measureSemigrpPair P (n * t + j.1) (μ.restrict (A i)) f := by
    simp_rw [measureSemigrpPair_def]
    exact hQ.periodic.integral_eq_sum_restrict μ hIntF
  rw [hdecomp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  calc
    |∑ i : Fin t, ((θ₀ ^ (n * t + j.1))⁻¹ *
        measureSemigrpPair P (n * t + j.1) (μ.restrict (A i)) f -
      (θ₀ ^ (t + j.1))⁻¹ * (measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η *
        measureSemigrpPair P (i.1 + j.1) ν f))| ≤
        ∑ i : Fin t, |(θ₀ ^ (n * t + j.1))⁻¹ *
          measureSemigrpPair P (n * t + j.1) (μ.restrict (A i)) f -
        (θ₀ ^ (t + j.1))⁻¹ * measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η *
          measureSemigrpPair P (i.1 + j.1) ν f| := by
      simpa [mul_assoc] using
        (Finset.abs_sum_le_sum_abs (fun i : Fin t ↦ (θ₀ ^ (n * t + j.1))⁻¹ *
          measureSemigrpPair P (n * t + j.1) (μ.restrict (A i)) f -
          (θ₀ ^ (t + j.1))⁻¹ * measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η *
            measureSemigrpPair P (i.1 + j.1) ν f) Finset.univ)
    _ ≤ ∑ i : Fin t, cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) *
        measureSemigrpPair P (t - i.1) (μ.restrict (A i)) V :=
      Finset.sum_le_sum fun i _ ↦ thm_eta_periodic_measure_restrict hQ i (hIntV i) hf hn j

end Papers.arxiv_2211_02706
