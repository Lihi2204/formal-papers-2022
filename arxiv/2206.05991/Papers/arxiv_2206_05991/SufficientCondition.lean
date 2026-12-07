module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiguan Chen, Yulin Song, Zengwu Wang,
   Zengting Yuan, "The G-Martingale Approach for G-Utility Maximization", arXiv:2206.05991v1,
   https://arxiv.org/abs/2206.05991v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05991.SublinearFramework

/-!
# Continuous-Time G-Market Model and Sufficient Condition for G-Utility Maximization

This module formalizes Section 3 of Chen–Song–Wang–Yuan (`arXiv:2206.05991`): the bond-stock
financial market under volatility uncertainty driven by a `G`-Brownian motion, admissible
portfolio strategies `\Pi`, the discounted wealth process `\bar{X}_t^{x_0, \pi}`, the concavity
lower-expectation inequality, and the `G`-martingale sufficient condition for `G`-utility
maximization.

## Main declarations

* `Papers.«arxiv-2206.05991».bondPrice`, `Papers.«arxiv-2206.05991».stockPrice`: deterministic
  bond price `R_t = e^{rt}` and `G`-Brownian stock price `S_t`.
* `Papers.«arxiv-2206.05991».IsAdmissibleStrategy`: admissible trading strategies `\pi \in \Pi`.
* `Papers.«arxiv-2206.05991».discountedWealth`, `Papers.«arxiv-2206.05991».nominalWealth`,
  `Papers.«arxiv-2206.05991».discountedWealth_zero_ae_eq`,
  `Papers.«arxiv-2206.05991».discountedWealth_eq_mul_stochasticExp`: discounted and nominal
  portfolio wealth processes and their exact Doléans–Dade decomposition.
* `Papers.«arxiv-2206.05991».isScenarioIntegrableBdd_add_localItoIntegral_of_bdd`,
  `Papers.«arxiv-2206.05991».isScenarioIntegrableBdd_log_discountedWealth`,
  `Papers.«arxiv-2206.05991».isScenarioIntegrableBdd_log_discountedWealth_of_volatilityScenarioSet`:
  scenario integrability and uniform expectation bounds for bounded drift plus local Itô
  integrals and for `\ln \bar{X}_T^{x_0, \pi}`.
* `Papers.«arxiv-2206.05991».IsConcaveOnPos`, `Papers.«arxiv-2206.05991».real_log_isConcaveOnPos`,
  `Papers.«arxiv-2206.05991».concavity_lowerExp_ineq`,
  `Papers.«arxiv-2206.05991».sufficient_optimality_condition`,
  `Papers.«arxiv-2206.05991».log_utility_sufficient_condition`,
  `Papers.«arxiv-2206.05991».log_utility_sufficient_condition_volatility`: concavity
  lower-expectation bound and Proposition 3.2 sufficient condition for `G`-utility optimality.

## Source correspondence

* `main.tex`: Section 3 (discounted wealth equation, eqs. (3.1), (3.2), Proposition 3.2) and
  Section 4 (eq. (4.1)).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_05991

/-! ### 1. Bond, stock, admissible strategies, and wealth processes -/

section MarketAndWealth

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Safe asset (bond) price process `R_t = exp(r t)` solving `dR_t = r R_t dt`, `R_0 = 1`. -/
def bondPrice (r : ℝ) (t : ℝ≥0) : ℝ :=
  Real.exp (r * (t : ℝ))

/-- Pointwise evaluation of `bondPrice`. -/
theorem bondPrice_apply (r : ℝ) (t : ℝ≥0) : bondPrice r t = Real.exp (r * (t : ℝ)) := by rfl

/-- Initial bond price `R_0 = 1`. -/
theorem bondPrice_zero (r : ℝ) : bondPrice r 0 = 1 := by simp [bondPrice_apply]

/-- Strict positivity `R_t > 0` of the bond price. -/
theorem bondPrice_pos (r : ℝ) (t : ℝ≥0) : 0 < bondPrice r t := Real.exp_pos _

/-- Risky asset (stock) price process
`S_t^γ = exp(μ t + σ B_t^γ + (c - \frac{1}{2} σ²) \langle B^γ \rangle_t)`. -/
def stockPrice (hW : IsFilteredPreBrownianReal ℱ W P) (μ σ c : ℝ)
    (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (μ * (t : ℝ) + σ * gBrownian hW γ t ω +
    (c - (1 / 2) * σ ^ 2) * gBrownianQuadVar γ t ω)

/-- Pointwise evaluation of `stockPrice`. -/
theorem stockPrice_apply (hW : IsFilteredPreBrownianReal ℱ W P) (μ σ c : ℝ)
    (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    stockPrice hW μ σ c γ t ω =
      Real.exp (μ * (t : ℝ) + σ * gBrownian hW γ t ω +
        (c - (1 / 2) * σ ^ 2) * gBrownianQuadVar γ t ω) := by rfl

/-- Strict positivity `S_t^γ > 0` of the stock price. -/
theorem stockPrice_pos (hW : IsFilteredPreBrownianReal ℱ W P) (μ σ c : ℝ)
    (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : 0 < stockPrice hW μ σ c γ t ω :=
  Real.exp_pos _

/-- **Admissible trading strategy** `\pi \in \Pi = M_{\tilde{G}}^2(\Omega_T)`
(Definition 3.1 of `arXiv:2206.05991v1`): a scenario-indexed strongly predictable process
`\pi^\gamma` belonging to `BrownianIntegrable ℱ P` for every `\gamma \in \Gamma` with uniformly
bounded `L^2((0, T] \times \Omega)` energy
`\sup_{\gamma \in \Gamma} \mathbb{E}_P[\int_0^T |\pi_s^\gamma|^2 \, \mathrm{d}s] < \infty`. -/
def IsAdmissibleStrategy (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (Γ : Set (ℝ≥0 → Ω → ℝ)) (T : ℝ≥0)
    (π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ γ ∈ Γ, BrownianIntegrable ℱ P (π γ)) ∧
    BddAbove ((fun γ ↦ ∫ p, (π γ p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)) '' Γ)

/-- Characterization of `IsAdmissibleStrategy`. -/
theorem isAdmissibleStrategy_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Γ : Set (ℝ≥0 → Ω → ℝ)} {T : ℝ≥0} {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} :
    IsAdmissibleStrategy ℱ P Γ T π ↔
      (∀ γ ∈ Γ, BrownianIntegrable ℱ P (π γ)) ∧
        BddAbove ((fun γ ↦ ∫ p, (π γ p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)) '' Γ) := by rfl

private lemma memLp_timeMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) := by
  have h := hH.memLp T
  rwa [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] at h

private lemma memLp_nnvolume_Ioc {f : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hf : MemLp f 2 ((volume.restrict (Set.Ioc 0 (t : ℝ))).comap ((↑) : ℝ≥0 → ℝ))) :
    MemLp f 2 (nnvolume.restrict (Set.Ioc 0 t)) := by
  rwa [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at hf

/-- Any uniformly bounded strongly predictable strategy belongs to `IsAdmissibleStrategy`. -/
theorem isAdmissibleStrategy_of_bdd {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {Γ : Set (ℝ≥0 → Ω → ℝ)} (T : ℝ≥0) {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hpred : ∀ γ ∈ Γ, IsStronglyPredictable ℱ (π γ))
    {K : ℝ} (hK : ∀ γ ∈ Γ, ∀ t ω, |π γ t ω| ≤ K) :
    IsAdmissibleStrategy ℱ P Γ T π := by
  have hbi : ∀ γ ∈ Γ, BrownianIntegrable ℱ P (π γ) := fun γ hγ ↦
    ⟨hpred γ hγ, fun _ ↦
      MemLp.of_bound ((hpred γ hγ).mono ℱ.predictable_le_prod).aestronglyMeasurable K
        (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hK γ hγ p.1 p.2)⟩
  refine ⟨hbi, ⟨K ^ 2 * ((timeMeasure T).prod P).real Set.univ, ?_⟩⟩
  rintro _ ⟨γ, hγ, rfl⟩
  have hint_sq : Integrable (fun p : ℝ≥0 × Ω ↦ (π γ p.1 p.2) ^ 2) ((timeMeasure T).prod P) :=
    (memLp_timeMeasure (hbi γ hγ) T).integrable_sq
  have hnorm : ‖∫ p, (π γ p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)‖ ≤
      K ^ 2 * ((timeMeasure T).prod P).real Set.univ := by
    rw [← setIntegral_univ]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun p _ ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK γ hγ p.1 p.2) 2
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hnorm)

/-- Any constant portfolio weight `π₀ : ℝ` defines an admissible trading strategy. -/
theorem isAdmissibleStrategy_const (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    (Γ : Set (ℝ≥0 → Ω → ℝ)) (T : ℝ≥0) (π₀ : ℝ) :
    IsAdmissibleStrategy ℱ P Γ T (fun _ _ _ ↦ π₀) :=
  isAdmissibleStrategy_of_bdd T
    (fun _ _ ↦ show StronglyMeasurable[ℱ.predictable] (fun _ : ℝ≥0 × Ω ↦ π₀) from
      stronglyMeasurable_const)
    (fun _ _ _ _ ↦ le_rfl)

/-- **Discounted wealth process** `\bar{X}_t^{x_0, \pi}` solving
`d\bar{X}_t = \pi_t \bar{X}_t ((\mu - r) dt + \sigma dB_t + c d\langle B \rangle_t)` with
`\bar{X}_0 = x_0` (Section 3, discounted wealth equation preceding eq. (3.1) of
`arXiv:2206.05991v1`). -/
def discountedWealth (hW : IsFilteredPreBrownianReal ℱ W P) (r μ σ c x₀ : ℝ)
    (π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x₀ * Real.exp ((∫ s in Set.Ioc 0 t, π γ s ω * (μ - r) ∂nnvolume) +
    hW.localItoIntegral (fun s ω' ↦ π γ s ω' * σ * γ s ω') t ω +
    ∫ s in Set.Ioc 0 t, (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2 ∂nnvolume)

/-- Pointwise evaluation of `discountedWealth`. -/
theorem discountedWealth_apply (hW : IsFilteredPreBrownianReal ℱ W P) (r μ σ c x₀ : ℝ)
    (π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    discountedWealth hW r μ σ c x₀ π γ t ω =
      x₀ * Real.exp ((∫ s in Set.Ioc 0 t, π γ s ω * (μ - r) ∂nnvolume) +
        hW.localItoIntegral (fun s ω' ↦ π γ s ω' * σ * γ s ω') t ω +
        ∫ s in Set.Ioc 0 t,
          (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2 ∂nnvolume) := by
  unfold discountedWealth; rfl

/-- **Nominal wealth process** `X_t^{x_0, \pi} = R_t \bar{X}_t^{x_0, \pi}`. -/
def nominalWealth (hW : IsFilteredPreBrownianReal ℱ W P) (r μ σ c x₀ : ℝ)
    (π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  bondPrice r t * discountedWealth hW r μ σ c x₀ π γ t ω

/-- Pointwise evaluation of `nominalWealth`. -/
theorem nominalWealth_apply (hW : IsFilteredPreBrownianReal ℱ W P) (r μ σ c x₀ : ℝ)
    (π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    nominalWealth hW r μ σ c x₀ π γ t ω =
      bondPrice r t * discountedWealth hW r μ σ c x₀ π γ t ω := by rfl

/-- Strict positivity `\bar{X}_t^{x_0, \pi, \gamma} > 0` whenever `x_0 > 0`. -/
theorem discountedWealth_pos (hW : IsFilteredPreBrownianReal ℱ W P) (r μ σ c : ℝ)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ)
    (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < discountedWealth hW r μ σ c x₀ π γ t ω :=
  mul_pos hx₀ (Real.exp_pos _)

/-- Initial discounted wealth `\bar{X}_0^{x_0, \pi} = x_0` `P`-almost surely. -/
theorem discountedWealth_zero_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ)
    {Γ : Set (ℝ≥0 → Ω → ℝ)} (hγΓ : γ ∈ Γ) {T : ℝ≥0} {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissibleStrategy ℱ P Γ T π) (r μ σ c x₀ : ℝ) :
    (fun ω ↦ discountedWealth hW r μ σ c x₀ π γ 0 ω) =ᵐ[P] fun _ ↦ x₀ := by
  let M : ℝ := max |σMin| |σMax|
  have hγb : ∀ s ω, |γ s ω| ≤ M := fun s ω ↦
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ.mem_Icc s ω).1),
      (hγ.mem_Icc s ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hH_bi : BrownianIntegrable ℱ P (fun s ω ↦ π γ s ω * σ * γ s ω) := by
    have h1 : BrownianIntegrable ℱ P (fun s ω ↦ π γ s ω * σ) := by
      simpa only [mul_comm σ] using (hπ.1 γ hγΓ).const_mul σ
    exact h1.mul_of_bound hγ.isStronglyPredictable M (fun t ω ↦ by
      rw [Real.norm_eq_abs]; exact hγb t ω)
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  filter_upwards [hW.localItoIntegral_zero_time_ae_eq hc hH_bi.locallyBrownianIntegrable] with ω h0
  simp [discountedWealth, h0]

/-- Decomposition of `\bar{X}_t^{x_0, \pi, \gamma}` as the product of `x_0`, the finite-variation
drift exponential, and the Doléans–Dade stochastic exponential of `\pi \sigma \gamma \bullet W`,
up to `P`-indistinguishability. -/
theorem discountedWealth_eq_mul_stochasticExp (hW : IsFilteredPreBrownianReal ℱ W P)
    {σMin σMax : ℝ} {γ : ℝ≥0 → Ω → ℝ}
    (hγ : IsVolatilityScenario ℱ σMin σMax γ) {Γ : Set (ℝ≥0 → Ω → ℝ)} (hγΓ : γ ∈ Γ) {T : ℝ≥0}
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hπ : IsAdmissibleStrategy ℱ P Γ T π)
    (r μ σ c x₀ : ℝ) :
    discountedWealth hW r μ σ c x₀ π γ ≡ᵐ[P] fun t ω ↦
      x₀ * Real.exp (∫ s in Set.Ioc 0 t,
          π γ s ω * ((μ - r) + c * (γ s ω) ^ 2) ∂nnvolume) *
        hW.stochasticExp (fun s ω' ↦ π γ s ω' * σ * γ s ω') t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let M : ℝ := max |σMin| |σMax|
  have hγb : ∀ s ω, |γ s ω| ≤ M := fun s ω ↦
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ.mem_Icc s ω).1),
      (hγ.mem_Icc s ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  filter_upwards [(hπ.1 γ hγΓ).locallyBrownianIntegrable.ae_memLp] with ω hmem t
  have hmem_t : MemLp (fun s ↦ π γ s ω) 2 (nnvolume.restrict (Set.Ioc 0 t)) :=
    memLp_nnvolume_Ioc (hmem t)
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) := ⟨by simp⟩
  have hint_pi : IntegrableOn (fun s ↦ π γ s ω) (Set.Ioc 0 t) nnvolume :=
    hmem_t.integrable one_le_two
  have hint_sq : IntegrableOn (fun s ↦ (π γ s ω) ^ 2) (Set.Ioc 0 t) nnvolume :=
    hmem_t.integrable_sq
  have hint1 : IntegrableOn (fun s ↦ π γ s ω * (μ - r)) (Set.Ioc 0 t) nnvolume :=
    hint_pi.mul_const _
  have hsm_γ : StronglyMeasurable (fun s ↦ γ s ω) :=
    ((hγ.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).stronglyMeasurable
  have hint2 : IntegrableOn (fun s ↦ π γ s ω * c * (γ s ω) ^ 2) (Set.Ioc 0 t) nnvolume := by
    refine Integrable.mono' (hint_pi.norm.const_mul (|c| * M ^ 2)) ?_ ?_
    · exact ((hint_pi.aestronglyMeasurable.mul_const c).mul
        (hsm_γ.aestronglyMeasurable.pow 2))
    · filter_upwards with s
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Real.norm_eq_abs]
      calc |π γ s ω| * |c| * |γ s ω| ^ 2
          ≤ |π γ s ω| * |c| * M ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hγb s ω) 2)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |c| * M ^ 2 * |π γ s ω| := by ring
  have hint3 : IntegrableOn (fun s ↦ (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2 * (γ s ω) ^ 2)
      (Set.Ioc 0 t) nnvolume := by
    refine Integrable.mono' (hint_sq.norm.const_mul ((1 / 2) * σ ^ 2 * M ^ 2)) ?_ ?_
    · exact ((((hint_sq.aestronglyMeasurable.const_mul (1 / 2)).mul_const (σ ^ 2)).mul
        (hsm_γ.aestronglyMeasurable.pow 2)))
    · filter_upwards with s
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc (1 / 2 : ℝ) * (π γ s ω) ^ 2 * σ ^ 2 * (γ s ω) ^ 2
          = (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2 * |γ s ω| ^ 2 := by rw [sq_abs]
        _ ≤ (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2 * M ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hγb s ω) 2) (by positivity)
        _ = (1 / 2) * σ ^ 2 * M ^ 2 * (π γ s ω) ^ 2 := by ring
  have hquad_eq :
      (∫ s in Set.Ioc 0 t, (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2
        ∂nnvolume) =
      (∫ s in Set.Ioc 0 t, π γ s ω * c * (γ s ω) ^ 2 ∂nnvolume) -
        (1 / 2) * itoQuadVar (fun s ω' ↦ π γ s ω' * σ * γ s ω') t ω := by
    have hsplit : (fun s ↦ (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2) =
        fun s ↦ π γ s ω * c * (γ s ω) ^ 2 - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2 * (γ s ω) ^ 2 := by
      ext s; ring
    rw [hsplit, integral_sub hint2 hint3, itoQuadVar_apply, ← integral_const_mul]
    congr 2
    ext s; ring
  have hdrift_eq :
      (∫ s in Set.Ioc 0 t, π γ s ω * ((μ - r) + c * (γ s ω) ^ 2) ∂nnvolume) =
      (∫ s in Set.Ioc 0 t, π γ s ω * (μ - r) ∂nnvolume) +
        ∫ s in Set.Ioc 0 t, π γ s ω * c * (γ s ω) ^ 2 ∂nnvolume := by
    have hsplit : (fun s ↦ π γ s ω * ((μ - r) + c * (γ s ω) ^ 2)) =
        fun s ↦ π γ s ω * (μ - r) + π γ s ω * c * (γ s ω) ^ 2 := by
      ext s; ring
    rw [hsplit, integral_add hint1 hint2]
  rw [discountedWealth, hW.stochasticExp_apply, mul_assoc, ← Real.exp_add, hquad_eq, hdrift_eq]
  congr 2; ring

/-- Any sum of a uniformly bounded strongly measurable drift `D γ` and a local Itô integral of a
scenario-wise bounded strongly predictable integrand `H γ` satisfies `IsScenarioIntegrableBdd`. -/
theorem isScenarioIntegrableBdd_add_localItoIntegral_of_bdd
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Γ : Set (ℝ≥0 → Ω → ℝ)}
    {D : (ℝ≥0 → Ω → ℝ) → Ω → ℝ} {H : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hD_sm : ∀ γ ∈ Γ, StronglyMeasurable (D γ))
    {C : ℝ} (hD_bdd : ∀ γ ∈ Γ, ∀ ω, |D γ ω| ≤ C)
    (hH_pred : ∀ γ ∈ Γ, IsStronglyPredictable ℱ (H γ))
    (hH_bdd : ∀ γ ∈ Γ, ∃ M : ℝ, ∀ t ω, |H γ t ω| ≤ M)
    (T : ℝ≥0) :
    IsScenarioIntegrableBdd P Γ (fun γ ω ↦ D γ ω + hW.localItoIntegral (H γ) T ω) := by
  have hD_int : ∀ γ ∈ Γ, Integrable (D γ) P := fun γ hγ ↦
    Integrable.of_bound (hD_sm γ hγ).aestronglyMeasurable C
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hD_bdd γ hγ ω)
  have hI_int_zero : ∀ γ ∈ Γ,
      Integrable (hW.localItoIntegral (H γ) T) P ∧
        ∫ ω, hW.localItoIntegral (H γ) T ω ∂P = 0 := by
    intro γ hγ
    obtain ⟨M, hMb⟩ := hH_bdd γ hγ
    have hH_bi : BrownianIntegrable ℱ P (H γ) := ⟨hH_pred γ hγ, fun _ ↦
      MemLp.of_bound ((hH_pred γ hγ).mono ℱ.predictable_le_prod).aestronglyMeasurable M
        (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hMb p.1 p.2)⟩
    have hind : hW.localItoIntegral (H γ) T =ᵐ[P] hW.itoIntegral (H γ) T :=
      (hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi).ae_eq_eval T
    have hito_int : Integrable (hW.itoIntegral (H γ) T) P :=
      (hW.memLp_itoIntegral hc hH_bi T).integrable one_le_two
    refine ⟨hito_int.congr hind.symm, ?_⟩
    rw [integral_congr_ae hind, hW.integral_itoIntegral_eq_zero hc hH_bi T]
  have h_abs_int : ∀ γ ∈ Γ, |∫ ω, (D γ ω + hW.localItoIntegral (H γ) T ω) ∂P| ≤ C := by
    intro γ hγ
    obtain ⟨hI_int, hI_zero⟩ := hI_int_zero γ hγ
    rw [integral_add (hD_int γ hγ) hI_int, hI_zero, add_zero]
    have hnorm : ‖∫ ω, D γ ω ∂P‖ ≤ C * P.real Set.univ := by
      rw [← setIntegral_univ]
      exact norm_setIntegral_le_of_norm_le_const (measure_lt_top P Set.univ) fun ω _ ↦ by
        simpa [Real.norm_eq_abs] using hD_bdd γ hγ ω
    simpa [Real.norm_eq_abs, probReal_univ] using hnorm
  rw [isScenarioIntegrableBdd_iff]
  refine ⟨fun γ hγ ↦ (hD_int γ hγ).add (hI_int_zero γ hγ).1, ⟨C, ?_⟩, ⟨-C, ?_⟩⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact (abs_le.mp (h_abs_int γ hγ)).2
  · rintro _ ⟨γ, hγ, rfl⟩
    exact (abs_le.mp (h_abs_int γ hγ)).1

/-- Uniform predictability and boundedness for all scenarios in `volatilityScenarioSet`. -/
private lemma volatilityScenarioSet_bdd (σMin σMax : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ volatilityScenarioSet ℱ σMin σMax,
      IsStronglyPredictable ℱ γ ∧ ∀ t ω, |γ t ω| ≤ M := by
  refine ⟨max |σMin| |σMax|, le_trans (abs_nonneg _) (le_max_left _ _), fun γ hγ ↦ ?_⟩
  rw [mem_volatilityScenarioSet_iff] at hγ
  refine ⟨hγ.isStronglyPredictable, fun t ω ↦ ?_⟩
  exact abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ.mem_Icc t ω).1),
      (hγ.mem_Icc t ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

private lemma isScenarioIntegrableBdd_congr_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Γ : Set (ℝ≥0 → Ω → ℝ)} {X Y : (ℝ≥0 → Ω → ℝ) → Ω → ℝ}
    (hX : IsScenarioIntegrableBdd P Γ X) (hXY : ∀ γ ∈ Γ, X γ =ᵐ[P] Y γ) :
    IsScenarioIntegrableBdd P Γ Y := by
  rw [isScenarioIntegrableBdd_iff] at hX ⊢
  have himg : ((fun γ ↦ ∫ ω, Y γ ω ∂P) '' Γ) = (fun γ ↦ ∫ ω, X γ ω ∂P) '' Γ := by
    ext x; simp only [mem_image]
    exact ⟨fun ⟨γ, hγ, hx⟩ ↦ ⟨γ, hγ, (integral_congr_ae (hXY γ hγ)).symm ▸ hx⟩,
      fun ⟨γ, hγ, hx⟩ ↦ ⟨γ, hγ, integral_congr_ae (hXY γ hγ) ▸ hx⟩⟩
  exact ⟨fun γ hγ ↦ (hX.1 γ hγ).congr (hXY γ hγ), himg ▸ hX.2.1, himg ▸ hX.2.2⟩

/-- Log discounted wealth `\ln \bar{X}_T^{x_0, \pi}` satisfies `IsScenarioIntegrableBdd` for
every admissible strategy `\pi \in M_{\tilde{G}}^2(\Omega_T)` whenever the scenario set `Γ` is
uniformly bounded and strongly predictable. -/
theorem isScenarioIntegrableBdd_log_discountedWealth
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Γ : Set (ℝ≥0 → Ω → ℝ)}
    (hΓ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ Γ, IsStronglyPredictable ℱ γ ∧ ∀ t ω, |γ t ω| ≤ M)
    (r μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {T : ℝ≥0}
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hπ : IsAdmissibleStrategy ℱ P Γ T π) :
    IsScenarioIntegrableBdd P Γ
      (fun γ ω ↦ Real.log (discountedWealth hW r μ σ c x₀ π γ T ω)) := by
  obtain ⟨M, hM0, hΓ⟩ := hΓ_bdd
  obtain ⟨C₂, hC₂⟩ := hπ.2
  let b : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun γ s ω ↦
    π γ s ω * (μ - r) + (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2
  let D : (ℝ≥0 → Ω → ℝ) → Ω → ℝ := fun γ ω ↦
    Real.log x₀ + ∫ s in Set.Ioc 0 T, b γ s ω ∂nnvolume
  let H : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun γ s ω ↦ π γ s ω * σ * γ s ω
  have hb_int_prod : ∀ γ ∈ Γ, Integrable (Function.uncurry (b γ)) ((timeMeasure T).prod P) := by
    intro γ hγ
    have hmem := memLp_timeMeasure (hπ.1 γ hγ) T
    have hint_pi : Integrable (Function.uncurry (π γ)) ((timeMeasure T).prod P) :=
      hmem.integrable one_le_two
    have hint_sq : Integrable (fun p : ℝ≥0 × Ω ↦ (π γ p.1 p.2) ^ 2) ((timeMeasure T).prod P) :=
      hmem.integrable_sq
    have hsm_γ : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ γ p.1 p.2) :=
      (hΓ γ hγ).1.mono ℱ.predictable_le_prod
    have hsm_π : StronglyMeasurable (Function.uncurry (π γ)) :=
      (hπ.1 γ hγ).isStronglyPredictable.mono ℱ.predictable_le_prod
    have hsm_b : StronglyMeasurable (Function.uncurry (b γ)) :=
      (hsm_π.mul_const (μ - r)).add
        (((hsm_π.mul_const c).sub ((hsm_π.pow 2).const_mul (1 / 2) |>.mul_const (σ ^ 2))).mul
          (hsm_γ.pow 2))
    refine Integrable.mono'
      ((hint_pi.norm.const_mul (|μ - r| + |c| * M ^ 2)).add
        (hint_sq.norm.const_mul ((1 / 2) * σ ^ 2 * M ^ 2)))
      hsm_b.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hγp : |γ p.1 p.2| ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) ((hΓ γ hγ).2 p.1 p.2) 2
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs]
    dsimp only [b, Function.uncurry]
    have hsub : |(π γ p.1 p.2 * c - (1 / 2) * (π γ p.1 p.2) ^ 2 * σ ^ 2) * (γ p.1 p.2) ^ 2| ≤
        |π γ p.1 p.2| * |c| * M ^ 2 + (1 / 2) * σ ^ 2 * M ^ 2 * (π γ p.1 p.2) ^ 2 := by
      rw [abs_mul, abs_pow]
      refine (mul_le_mul (abs_sub _ _) hγp (sq_nonneg _) (by positivity)).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_pow, abs_pow, sq_abs, sq_abs]
      ring_nf; rfl
    calc |π γ p.1 p.2 * (μ - r) +
            (π γ p.1 p.2 * c - (1 / 2) * (π γ p.1 p.2) ^ 2 * σ ^ 2) * (γ p.1 p.2) ^ 2|
        ≤ |π γ p.1 p.2 * (μ - r)| +
            |(π γ p.1 p.2 * c - (1 / 2) * (π γ p.1 p.2) ^ 2 * σ ^ 2) * (γ p.1 p.2) ^ 2| :=
          abs_add_le _ _
      _ ≤ |π γ p.1 p.2| * |μ - r| +
            (|π γ p.1 p.2| * |c| * M ^ 2 + (1 / 2) * σ ^ 2 * M ^ 2 * (π γ p.1 p.2) ^ 2) := by
          rw [abs_mul]; exact add_le_add le_rfl hsub
      _ = (|μ - r| + |c| * M ^ 2) * |π γ p.1 p.2| +
            (1 / 2) * σ ^ 2 * M ^ 2 * (π γ p.1 p.2) ^ 2 := by ring
  have hlog_ae : ∀ γ ∈ Γ,
      (fun ω ↦ Real.log (discountedWealth hW r μ σ c x₀ π γ T ω)) =ᵐ[P]
        fun ω ↦ D γ ω + hW.localItoIntegral (H γ) T ω := by
    intro γ hγ
    filter_upwards [(hπ.1 γ hγ).locallyBrownianIntegrable.ae_memLp] with ω hmem
    have hmem_T : MemLp (fun s ↦ π γ s ω) 2 (nnvolume.restrict (Set.Ioc 0 T)) :=
      memLp_nnvolume_Ioc (hmem T)
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) := ⟨by simp⟩
    have hint_pi : IntegrableOn (fun s ↦ π γ s ω) (Set.Ioc 0 T) nnvolume :=
      hmem_T.integrable one_le_two
    have hint_sq : IntegrableOn (fun s ↦ (π γ s ω) ^ 2) (Set.Ioc 0 T) nnvolume :=
      hmem_T.integrable_sq
    have hsm_γ : StronglyMeasurable (fun s ↦ γ s ω) :=
      ((hΓ γ hγ).1.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const) |>.stronglyMeasurable
    have h1 : IntegrableOn (fun s ↦ π γ s ω * (μ - r)) (Set.Ioc 0 T) nnvolume :=
      hint_pi.mul_const _
    have h2 : IntegrableOn
        (fun s ↦ (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2)
        (Set.Ioc 0 T) nnvolume := by
      refine Integrable.mono'
        ((hint_pi.norm.const_mul (|c| * M ^ 2)).add
          (hint_sq.norm.const_mul ((1 / 2) * σ ^ 2 * M ^ 2)))
        ((((hint_pi.aestronglyMeasurable.mul_const c).sub
          ((hint_sq.aestronglyMeasurable.const_mul (1 / 2)).mul_const (σ ^ 2))).mul
          (hsm_γ.aestronglyMeasurable.pow 2))) (.of_forall fun s ↦ ?_)
      have hγs : (γ s ω) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (γ s ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hΓ γ hγ).2 s ω) 2
      rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_pow, sq_abs]
      refine (mul_le_mul (abs_sub _ _) hγs (sq_nonneg _) (by positivity)).trans ?_
      simp only [abs_mul, abs_pow, sq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring_nf; rfl
    rw [discountedWealth, Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp only [D, H]
    have hsplit : (fun s ↦ b γ s ω) = fun s ↦
        π γ s ω * (μ - r) +
          (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2 := rfl
    rw [hsplit, integral_add h1 h2]
    ring
  have hD_int : ∀ γ ∈ Γ, Integrable (D γ) P := by
    intro γ hγ
    have hfub : Integrable (fun ω ↦ ∫ s, b γ s ω ∂(timeMeasure T)) P :=
      (hb_int_prod γ hγ).integral_prod_right
    rw [timeMeasure_def, ← nnvolume_def] at hfub
    exact (integrable_const (Real.log x₀)).add hfub
  have hH_bi : ∀ γ ∈ Γ, BrownianIntegrable ℱ P (H γ) := fun γ hγ ↦ by
    have h1 : BrownianIntegrable ℱ P (fun s ω ↦ π γ s ω * σ) := by
      simpa only [mul_comm σ] using (hπ.1 γ hγ).const_mul σ
    exact h1.mul_of_bound (hΓ γ hγ).1 M fun t ω ↦ by
      rw [Real.norm_eq_abs]; exact (hΓ γ hγ).2 t ω
  have hI_int_zero : ∀ γ ∈ Γ,
      Integrable (hW.localItoIntegral (H γ) T) P ∧
        ∫ ω, hW.localItoIntegral (H γ) T ω ∂P = 0 := by
    intro γ hγ
    have hind := (hW.localItoIntegral_eq_itoIntegral_indist hc (hH_bi γ hγ)).ae_eq_eval T
    have hito_int := (hW.memLp_itoIntegral hc (hH_bi γ hγ) T).integrable one_le_two
    refine ⟨hito_int.congr hind.symm, ?_⟩
    rw [integral_congr_ae hind, hW.integral_itoIntegral_eq_zero hc (hH_bi γ hγ) T]
  let A : ℝ := |μ - r| + |c| * M ^ 2
  let B : ℝ := |μ - r| + (|c| + (1 / 2) * σ ^ 2) * M ^ 2
  let C : ℝ := |Real.log x₀| + A * (T : ℝ) + B * C₂
  have h_abs_int : ∀ γ ∈ Γ, |∫ ω, (D γ ω + hW.localItoIntegral (H γ) T ω) ∂P| ≤ C := by
    intro γ hγ
    obtain ⟨hI_int, hI_zero⟩ := hI_int_zero γ hγ
    rw [integral_add (hD_int γ hγ) hI_int, hI_zero, add_zero]
    have hD_eq : ∫ ω, D γ ω ∂P =
        Real.log x₀ + ∫ p, b γ p.1 p.2 ∂((timeMeasure T).prod P) := by
      have hfub_eq : ∫ ω, (∫ s in Set.Ioc 0 T, b γ s ω ∂nnvolume) ∂P =
          ∫ p, b γ p.1 p.2 ∂((timeMeasure T).prod P) := by
        have h := (integral_prod_symm (fun p : ℝ≥0 × Ω ↦ b γ p.1 p.2) (hb_int_prod γ hγ)).symm
        conv_lhs at h => rw [timeMeasure_def, ← nnvolume_def]
        exact h
      have hfub_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, b γ s ω ∂nnvolume) P := by
        have hfub := (hb_int_prod γ hγ).integral_prod_right
        rwa [timeMeasure_def, ← nnvolume_def] at hfub
      rw [show D γ = fun ω ↦ Real.log x₀ + ∫ s in Set.Ioc 0 T, b γ s ω ∂nnvolume from rfl,
        integral_add (integrable_const _) hfub_int,
        integral_const, probReal_univ, one_smul, hfub_eq]
    have hmem := memLp_timeMeasure (hπ.1 γ hγ) T
    have hint_sq : Integrable (fun p : ℝ≥0 × Ω ↦ (π γ p.1 p.2) ^ 2) ((timeMeasure T).prod P) :=
      hmem.integrable_sq
    have hL2_le : ∫ p, (π γ p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤ C₂ :=
      hC₂ ⟨γ, hγ, rfl⟩
    have hmeas_vol : ((timeMeasure T).prod P).real Set.univ = (T : ℝ) := by
      rw [Measure.real_def, ← univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ,
        mul_one, ENNReal.coe_toReal]
    have hb_bound : |∫ p, b γ p.1 p.2 ∂((timeMeasure T).prod P)| ≤ A * (T : ℝ) + B * C₂ := by
      have hnorm_le : ‖∫ p, b γ p.1 p.2 ∂((timeMeasure T).prod P)‖ ≤
          ∫ p, (A + B * (π γ p.1 p.2) ^ 2) ∂((timeMeasure T).prod P) := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono (hb_int_prod γ hγ).norm
          ((integrable_const A).add (hint_sq.const_mul B)) fun p ↦ ?_)
        rw [Real.norm_eq_abs]
        have hlin : |π γ p.1 p.2| ≤ 1 + (π γ p.1 p.2) ^ 2 := by
          nlinarith [sq_nonneg (|π γ p.1 p.2| - 1), sq_abs (π γ p.1 p.2)]
        have hγp : |γ p.1 p.2| ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) ((hΓ γ hγ).2 p.1 p.2) 2
        have hsub : |(π γ p.1 p.2 * c - (1 / 2) * (π γ p.1 p.2) ^ 2 * σ ^ 2) * (γ p.1 p.2) ^ 2| ≤
            (|c| * (1 + (π γ p.1 p.2) ^ 2) + (1 / 2) * σ ^ 2 * (π γ p.1 p.2) ^ 2) * M ^ 2 := by
          rw [abs_mul, abs_pow]
          refine mul_le_mul ?_ hγp (sq_nonneg _) (by positivity)
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_pow, abs_pow, sq_abs, sq_abs]
          refine add_le_add ?_ (by ring_nf; rfl)
          rw [mul_comm |c|]
          exact mul_le_mul_of_nonneg_right hlin (abs_nonneg c)
        calc |b γ p.1 p.2|
            ≤ |π γ p.1 p.2 * (μ - r)| +
                |(π γ p.1 p.2 * c - (1 / 2) * (π γ p.1 p.2) ^ 2 * σ ^ 2) * (γ p.1 p.2) ^ 2| :=
              abs_add_le _ _
          _ ≤ (1 + (π γ p.1 p.2) ^ 2) * |μ - r| +
                (|c| * (1 + (π γ p.1 p.2) ^ 2) + (1 / 2) * σ ^ 2 * (π γ p.1 p.2) ^ 2) * M ^ 2 := by
              rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_right hlin (abs_nonneg _)) hsub
          _ = A + B * (π γ p.1 p.2) ^ 2 := by dsimp only [A, B]; ring
      rw [Real.norm_eq_abs] at hnorm_le
      refine hnorm_le.trans ?_
      rw [integral_add (integrable_const A) (hint_sq.const_mul B), integral_const,
        integral_const_mul, smul_eq_mul, hmeas_vol, mul_comm (T : ℝ) A]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hL2_le (by positivity))
    rw [hD_eq]
    exact (abs_add_le _ _).trans (by
      dsimp only [C]; rw [add_assoc]; exact add_le_add le_rfl hb_bound)
  have hIsBdd : IsScenarioIntegrableBdd P Γ (fun γ ω ↦ D γ ω + hW.localItoIntegral (H γ) T ω) := by
    rw [isScenarioIntegrableBdd_iff]
    refine ⟨fun γ hγ ↦ (hD_int γ hγ).add (hI_int_zero γ hγ).1, ⟨C, ?_⟩, ⟨-C, ?_⟩⟩
    · rintro _ ⟨γ, hγ, rfl⟩
      exact (abs_le.mp (h_abs_int γ hγ)).2
    · rintro _ ⟨γ, hγ, rfl⟩
      exact (abs_le.mp (h_abs_int γ hγ)).1
  exact isScenarioIntegrableBdd_congr_ae hIsBdd fun γ hγ ↦ (hlog_ae γ hγ).symm

/-- Log discounted wealth satisfies `IsScenarioIntegrableBdd` for every admissible strategy
`\pi \in M_{\tilde{G}}^2(\Omega_T)` over `volatilityScenarioSet ℱ σMin σMax`. -/
theorem isScenarioIntegrableBdd_log_discountedWealth_of_volatilityScenarioSet
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (r μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {T : ℝ≥0}
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π) :
    IsScenarioIntegrableBdd P (volatilityScenarioSet ℱ σMin σMax)
      (fun γ ω ↦ Real.log (discountedWealth hW r μ σ c x₀ π γ T ω)) :=
  isScenarioIntegrableBdd_log_discountedWealth hW hc (volatilityScenarioSet_bdd σMin σMax)
    r μ σ c hx₀ hπ

end MarketAndWealth

/-! ### 2. Concavity inequality and Proposition 3.2 sufficient condition -/

section SufficientOptimality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Differentiable concavity on `(0, ∞)`: `U y - U x ≤ U' x * (y - x)` for all `0 < x, y`. -/
def IsConcaveOnPos (U U' : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → U y - U x ≤ U' x * (y - x)

/-- Definitional unfolding of `IsConcaveOnPos`. -/
theorem isConcaveOnPos_iff {U U' : ℝ → ℝ} :
    IsConcaveOnPos U U' ↔ ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → U y - U x ≤ U' x * (y - x) := by rfl

/-- Natural logarithm `Real.log` satisfies `IsConcaveOnPos Real.log (fun x ↦ x⁻¹)`. -/
theorem real_log_isConcaveOnPos : IsConcaveOnPos Real.log (fun x ↦ x⁻¹) := by
  intro x y hx hy
  have hlog : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hx.le
  have h1 : x * (Real.log y - Real.log x) ≤ y - x := by
    calc x * (Real.log y - Real.log x) ≤ x * (y / x - 1) := hmul
      _ = y - x := by field_simp [hx.ne']
  calc Real.log y - Real.log x = x⁻¹ * (x * (Real.log y - Real.log x)) := by field_simp [hx.ne']
    _ ≤ x⁻¹ * (y - x) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hx.le)

/-- **Concavity lower-expectation bound** (Section 3, eq. (3.2) of `arXiv:2206.05991v1`):
`\mathcal{E}[U'(\bar{X}_T^{\pi^*})(\bar{X}_T^{\pi^*} - \bar{X}_T^{\pi})] \le
\mathcal{E}[U(\bar{X}_T^{\pi^*})] - \mathcal{E}[U(\bar{X}_T^{\pi})]`. -/
theorem concavity_lowerExp_ineq (hW : IsFilteredPreBrownianReal ℱ W P)
    [IsProbabilityMeasure P] {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty)
    {U U' : ℝ → ℝ} (hU : IsConcaveOnPos U U') (r μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (π_star π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hBddStar : IsScenarioIntegrableBdd P Γ
      (fun γ ω ↦ U (discountedWealth hW r μ σ c x₀ π_star γ T ω)))
    (hBddPi : IsScenarioIntegrableBdd P Γ
      (fun γ ω ↦ U (discountedWealth hW r μ σ c x₀ π γ T ω)))
    (hBddLin : IsScenarioIntegrableBdd P Γ
      (fun γ ω ↦ U' (discountedWealth hW r μ σ c x₀ π_star γ T ω) *
        (discountedWealth hW r μ σ c x₀ π_star γ T ω -
          discountedWealth hW r μ σ c x₀ π γ T ω))) :
    extendedLowerExp P Γ
        (fun γ ω ↦ U' (discountedWealth hW r μ σ c x₀ π_star γ T ω) *
          (discountedWealth hW r μ σ c x₀ π_star γ T ω -
            discountedWealth hW r μ σ c x₀ π γ T ω)) ≤
      extendedLowerExp P Γ (fun γ ω ↦ U (discountedWealth hW r μ σ c x₀ π_star γ T ω)) -
        extendedLowerExp P Γ (fun γ ω ↦ U (discountedWealth hW r μ σ c x₀ π γ T ω)) := by
  have hpoint : ∀ γ ∈ Γ, ∀ ω,
      U' (discountedWealth hW r μ σ c x₀ π_star γ T ω) *
          (discountedWealth hW r μ σ c x₀ π_star γ T ω -
            discountedWealth hW r μ σ c x₀ π γ T ω) ≤
        U (discountedWealth hW r μ σ c x₀ π_star γ T ω) -
          U (discountedWealth hW r μ σ c x₀ π γ T ω) := by
    intro γ _ ω
    have hx := discountedWealth_pos hW r μ σ c hx₀ π_star γ T ω
    have hy := discountedWealth_pos hW r μ σ c hx₀ π γ T ω
    have h := hU hx hy
    linarith
  exact (extendedLowerExp_mono hΓ (hBddStar.add hBddPi.neg) hBddLin hpoint).trans
    (extendedLowerExp_sub_ge hΓ hBddStar hBddPi)

/-- Scenario-wise expectation dominance `∫ X^γ dP ≤ ∫ Y^γ dP` across all `γ ∈ Γ` implies
`extendedLowerExp P Γ X ≤ extendedLowerExp P Γ Y`. -/
theorem extendedLowerExp_le_of_integral_le {P : Measure Ω}
    {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty)
    {X Y : (ℝ≥0 → Ω → ℝ) → Ω → ℝ}
    (hX : IsScenarioIntegrableBdd P Γ X)
    (hle : ∀ γ ∈ Γ, ∫ ω, X γ ω ∂P ≤ ∫ ω, Y γ ω ∂P) :
    extendedLowerExp P Γ X ≤ extendedLowerExp P Γ Y := by
  rw [extendedLowerExp_apply, extendedLowerExp_apply, neg_le_neg_iff,
    extendedUpperExp_apply, extendedUpperExp_apply]
  refine csSup_le (hΓ.image _) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hint_le : ∫ ω, (-Y) γ ω ∂P ≤ ∫ ω, (-X) γ ω ∂P := by
    simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff]
    exact hle γ hγ
  exact hint_le.trans (le_csSup (isScenarioIntegrableBdd_iff.mp hX.neg).2.1 ⟨γ, hγ, rfl⟩)

/-- **Sufficient optimality condition** (Proposition 3.2 of `arXiv:2206.05991v1`, sharpened to
symmetric `G`-supermartingales): if `\pi^* \in \Pi` is such that
`U'(\bar{X}_T^{x_0, \pi^*}) \bar{X}_T^{x_0, \pi^*}` is the terminal value of a symmetric
`G`-martingale starting at `m₀`, and for every `\pi \in \Pi = M_{\tilde{G}}^2(\Omega_T)`,
`U'(\bar{X}_T^{x_0, \pi^*}) \bar{X}_T^{x_0, \pi}` is the terminal value of a symmetric
`G`-supermartingale starting at `m₀` (in particular, a nonnegative Doléans–Dade local martingale),
then `\pi^*` maximizes `\mathcal{E}[U(\bar{X}_T^{x_0, \pi})]` over `\Pi`. -/
theorem sufficient_optimality_condition (hW : IsFilteredPreBrownianReal ℱ W P)
    [IsProbabilityMeasure P] {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty)
    {U U' : ℝ → ℝ} (hU : IsConcaveOnPos U U') (r μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {T : ℝ≥0} {π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ_star : IsAdmissibleStrategy ℱ P Γ T π_star) (m₀ : ℝ)
    (hMartStar : ∃ M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ,
      IsSymmetricGMartingaleFrom ℱ P Γ m₀ M ∧
      ∀ γ ∈ Γ, ∀ ω, M γ T ω =
        U' (discountedWealth hW r μ σ c x₀ π_star γ T ω) *
          discountedWealth hW r μ σ c x₀ π_star γ T ω)
    (hSuper : ∀ π, IsAdmissibleStrategy ℱ P Γ T π →
      ∃ M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ,
        IsSymmetricGSupermartingaleFrom ℱ P Γ m₀ M ∧
        ∀ γ ∈ Γ, ∀ ω, M γ T ω =
          U' (discountedWealth hW r μ σ c x₀ π_star γ T ω) *
            discountedWealth hW r μ σ c x₀ π γ T ω)
    (hBdd : ∀ π, IsAdmissibleStrategy ℱ P Γ T π →
      IsScenarioIntegrableBdd P Γ
        (fun γ ω ↦ U (discountedWealth hW r μ σ c x₀ π γ T ω))) :
    ∀ π, IsAdmissibleStrategy ℱ P Γ T π →
      extendedLowerExp P Γ (fun γ ω ↦ U (discountedWealth hW r μ σ c x₀ π γ T ω)) ≤
        extendedLowerExp P Γ (fun γ ω ↦ U (discountedWealth hW r μ σ c x₀ π_star γ T ω)) := by
  intro π hπ
  obtain ⟨M_star, hM_star, hM_star_eq⟩ := hMartStar
  obtain ⟨M_pi, hM_pi, hM_pi_eq⟩ := hSuper π hπ
  refine extendedLowerExp_le_of_integral_le hΓ (hBdd π hπ) fun γ hγ ↦ ?_
  have hU_pi : Integrable (fun ω ↦ U (discountedWealth hW r μ σ c x₀ π γ T ω)) P :=
    (isScenarioIntegrableBdd_iff.mp (hBdd π hπ)).1 γ hγ
  have hU_star : Integrable (fun ω ↦ U (discountedWealth hW r μ σ c x₀ π_star γ T ω)) P :=
    (isScenarioIntegrableBdd_iff.mp (hBdd π_star hπ_star)).1 γ hγ
  obtain ⟨hInt_star, hEq_star⟩ := hM_star.integral_eq hγ T
  obtain ⟨hInt_pi, hLe_pi⟩ := hM_pi.integral_le hγ T
  have hpoint : ∀ ω,
      U (discountedWealth hW r μ σ c x₀ π γ T ω) -
          U (discountedWealth hW r μ σ c x₀ π_star γ T ω) ≤
        M_pi γ T ω - M_star γ T ω := by
    intro ω
    have hx := discountedWealth_pos hW r μ σ c hx₀ π_star γ T ω
    have hy := discountedWealth_pos hW r μ σ c hx₀ π γ T ω
    have h := hU hx hy
    rw [hM_pi_eq γ hγ ω, hM_star_eq γ hγ ω]
    linarith
  have hint := integral_mono (hU_pi.sub hU_star) (hInt_pi.sub hInt_star) hpoint
  dsimp only [Pi.sub_apply] at hint
  rw [integral_sub hU_pi hU_star, integral_sub hInt_pi hInt_star, hEq_star] at hint
  linarith

/-- **Log-utility specialization** (Section 4, eq. (4.1) of `arXiv:2206.05991v1`, sharpened to
symmetric `G`-supermartingales): if `\pi^* \in \Pi` is such that the wealth ratio process
`\bar{X}_t^{x_0, \pi} / \bar{X}_t^{x_0, \pi^*}` is a symmetric `G`-supermartingale starting at
`1` for every `\pi \in \Pi`, then `\pi^*` maximizes `\mathcal{E}[\ln(\bar{X}_T^{x_0, \pi})]` over
`\Pi`, with scenario integrability and boundedness deduced from the uniform scenario bound
`hΓ_bdd` and strategy admissibility. -/
theorem log_utility_sufficient_condition (hW : IsFilteredPreBrownianReal ℱ W P)
    [IsProbabilityMeasure P] (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty)
    (hΓ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ Γ, IsStronglyPredictable ℱ γ ∧ ∀ t ω, |γ t ω| ≤ M)
    (r μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {T : ℝ≥0}
    {π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ_star : IsAdmissibleStrategy ℱ P Γ T π_star)
    (hRatioSuper : ∀ π, IsAdmissibleStrategy ℱ P Γ T π →
      IsSymmetricGSupermartingaleFrom ℱ P Γ 1 (fun γ t ω ↦
        discountedWealth hW r μ σ c x₀ π γ t ω /
          discountedWealth hW r μ σ c x₀ π_star γ t ω)) :
    ∀ π, IsAdmissibleStrategy ℱ P Γ T π →
      extendedLowerExp P Γ (fun γ ω ↦ Real.log (discountedWealth hW r μ σ c x₀ π γ T ω)) ≤
        extendedLowerExp P Γ
          (fun γ ω ↦ Real.log (discountedWealth hW r μ σ c x₀ π_star γ T ω)) := by
  refine sufficient_optimality_condition hW hΓ real_log_isConcaveOnPos r μ σ c hx₀ hπ_star 1
    ⟨fun _ _ _ ↦ 1,
      isSymmetricGMartingaleFrom_iff.mpr
        ⟨isSymmetricGMartingale_iff.mpr fun _ _ ↦ martingale_const ℱ P (1 : ℝ),
          fun _ _ ↦ .of_forall fun _ ↦ rfl⟩,
      fun γ _ ω ↦ by simp [(discountedWealth_pos hW r μ σ c hx₀ π_star γ T ω).ne']⟩
    (fun π hπ ↦ ⟨_, hRatioSuper π hπ, fun γ _ ω ↦ by ring⟩)
    (fun _ hπ ↦ isScenarioIntegrableBdd_log_discountedWealth hW hc hΓ_bdd r μ σ c hx₀ hπ)

/-- Volatility-interval specialization of `log_utility_sufficient_condition` for
`Γ = volatilityScenarioSet ℱ σMin σMax`. -/
theorem log_utility_sufficient_condition_volatility (hW : IsFilteredPreBrownianReal ℱ W P)
    [IsProbabilityMeasure P] (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ : σMin ≤ σMax)
    (r μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {T : ℝ≥0}
    {π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ_star : IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π_star)
    (hRatioSuper : ∀ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π →
      IsSymmetricGSupermartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1 (fun γ t ω ↦
        discountedWealth hW r μ σ c x₀ π γ t ω /
          discountedWealth hW r μ σ c x₀ π_star γ t ω)) :
    ∀ π, IsAdmissibleStrategy ℱ P (volatilityScenarioSet ℱ σMin σMax) T π →
      extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log (discountedWealth hW r μ σ c x₀ π γ T ω)) ≤
        extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log (discountedWealth hW r μ σ c x₀ π_star γ T ω)) :=
  log_utility_sufficient_condition hW hc (nonempty_volatilityScenarioSet ℱ hσ)
    (volatilityScenarioSet_bdd σMin σMax) r μ σ c hx₀ hπ_star hRatioSuper

end SufficientOptimality

end Papers.arxiv_2206_05991
