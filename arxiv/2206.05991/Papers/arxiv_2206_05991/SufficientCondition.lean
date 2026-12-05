module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiguan Chen, Yulin Song, Zengwu Wang,
   Zengting Yuan, "The G-Martingale Approach for G-Utility Maximization", arXiv:2206.05991,
   https://arxiv.org/abs/2206.05991. Original paper copyright (c) 2022 the author(s), licensed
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

* `main.tex`: Section 3 (`\label{bar_X}`, `\label{op}`,
  `\label{sc1}`, `\label{sc}`) and Section 4 (`\label{ecmv}`).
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

/-- Strict positivity `S_t^γ > 0` of the stock price. -/
theorem stockPrice_pos (hW : IsFilteredPreBrownianReal ℱ W P) (μ σ c : ℝ)
    (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : 0 < stockPrice hW μ σ c γ t ω :=
  Real.exp_pos _

/-- **Admissible trading strategy** `\pi \in \Pi` (Definition 3.1 of `arXiv:2206.05991`):
a scenario-indexed portfolio proportion process `\pi^\gamma` that is strongly predictable and
uniformly bounded across all volatility scenarios `\gamma \in \Gamma`, times, and paths. -/
def IsAdmissibleStrategy (ℱ : Filtration ℝ≥0 mΩ) (Γ : Set (ℝ≥0 → Ω → ℝ))
    (π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ γ ∈ Γ, IsStronglyPredictable ℱ (π γ)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ γ ∈ Γ, ∀ t ω, |π γ t ω| ≤ K

/-- Characterization of `IsAdmissibleStrategy`. -/
theorem isAdmissibleStrategy_iff {ℱ : Filtration ℝ≥0 mΩ} {Γ : Set (ℝ≥0 → Ω → ℝ)}
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} :
    IsAdmissibleStrategy ℱ Γ π ↔
      (∀ γ ∈ Γ, IsStronglyPredictable ℱ (π γ)) ∧
        ∃ K : ℝ, 0 ≤ K ∧ ∀ γ ∈ Γ, ∀ t ω, |π γ t ω| ≤ K := by rfl

/-- Any constant portfolio weight `π₀ : ℝ` defines an admissible trading strategy. -/
theorem isAdmissibleStrategy_const (ℱ : Filtration ℝ≥0 mΩ) (Γ : Set (ℝ≥0 → Ω → ℝ))
    (π₀ : ℝ) :
    IsAdmissibleStrategy ℱ Γ (fun _ _ _ ↦ π₀) :=
  ⟨fun _ _ ↦ show StronglyMeasurable[ℱ.predictable] (fun _ : ℝ≥0 × Ω ↦ π₀) from
      stronglyMeasurable_const,
    |π₀|, abs_nonneg _, fun _ _ _ _ ↦ le_rfl⟩

/-- **Discounted wealth process** `\bar{X}_t^{x_0, \pi}` solving
`d\bar{X}_t = \pi_t \bar{X}_t ((\mu - r) dt + \sigma dB_t + c d\langle B \rangle_t)` with
`\bar{X}_0 = x_0` (Section 3, eq. `\label{bar_X}` of `arXiv:2206.05991`). -/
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
    {Γ : Set (ℝ≥0 → Ω → ℝ)} (hγΓ : γ ∈ Γ) {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissibleStrategy ℱ Γ π) (r μ σ c x₀ : ℝ) :
    (fun ω ↦ discountedWealth hW r μ σ c x₀ π γ 0 ω) =ᵐ[P] fun _ ↦ x₀ := by
  obtain ⟨K, hK0, hKb⟩ := hπ.2
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ π γ s ω * σ * γ s ω
  have hH_pred : IsStronglyPredictable ℱ H :=
    ((hπ.1 γ hγΓ).mul
      (show IsStronglyPredictable ℱ (fun _ _ ↦ σ) from stronglyMeasurable_const)).mul
      hγ.isStronglyPredictable
  have hH_bdd : ∀ s ω, |H s ω| ≤ K * |σ| * max |σMin| |σMax| := fun s ω ↦ by
    dsimp only [H]
    rw [abs_mul, abs_mul]
    have hγb : |γ s ω| ≤ max |σMin| |σMax| :=
      abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ.mem_Icc s ω).1),
        (hγ.mem_Icc s ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hKb γ hγΓ s ω) (abs_nonneg _)) hγb (abs_nonneg _)
      (mul_nonneg hK0 (abs_nonneg _))
  filter_upwards [hW.localItoIntegral_zero_time_ae_eq hc
    (locallyBrownianIntegrable_of_bdd hH_pred hH_bdd)] with ω h0
  simp [discountedWealth, H, h0]

/-- Decomposition of `\bar{X}_t^{x_0, \pi, \gamma}` as the product of `x_0`, the finite-variation
drift exponential, and the Doléans–Dade stochastic exponential of `\pi \sigma \gamma \bullet W`. -/
theorem discountedWealth_eq_mul_stochasticExp (hW : IsFilteredPreBrownianReal ℱ W P)
    {σMin σMax : ℝ} {γ : ℝ≥0 → Ω → ℝ}
    (hγ : IsVolatilityScenario ℱ σMin σMax γ) {Γ : Set (ℝ≥0 → Ω → ℝ)} (hγΓ : γ ∈ Γ)
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hπ : IsAdmissibleStrategy ℱ Γ π)
    (r μ σ c x₀ : ℝ) (t : ℝ≥0) (ω : Ω) :
    discountedWealth hW r μ σ c x₀ π γ t ω =
      x₀ * Real.exp (∫ s in Set.Ioc 0 t,
          π γ s ω * ((μ - r) + c * (γ s ω) ^ 2) ∂nnvolume) *
        hW.stochasticExp (fun s ω' ↦ π γ s ω' * σ * γ s ω') t ω := by
  obtain ⟨K, _, hKb⟩ := hπ.2
  let M : ℝ := max |σMin| |σMax|
  have hγb : ∀ s ω, |γ s ω| ≤ M := fun s ω ↦
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ.mem_Icc s ω).1),
      (hγ.mem_Icc s ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hint1 : IntegrableOn (fun s ↦ π γ s ω * (μ - r)) (Set.Ioc 0 t) nnvolume := by
    have hsm : StronglyMeasurable (fun s ↦ π γ s ω * (μ - r)) :=
      ((StronglyMeasurable.mul (hπ.1 γ hγΓ) stronglyMeasurable_const).mono
        ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const) |>.stronglyMeasurable
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := K * |μ - r|))
      hsm.aestronglyMeasurable (.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hKb γ hγΓ s ω) (abs_nonneg _)
  have hint2 : IntegrableOn (fun s ↦ π γ s ω * c * (γ s ω) ^ 2) (Set.Ioc 0 t) nnvolume := by
    have hsm : StronglyMeasurable (fun s ↦ π γ s ω * c * (γ s ω) ^ 2) :=
      (((StronglyMeasurable.mul (hπ.1 γ hγΓ) stronglyMeasurable_const).mul
        (hγ.isStronglyPredictable.pow 2)).mono
        ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
        |>.stronglyMeasurable
    refine Integrable.mono'
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := K * |c| * M ^ 2))
      hsm.aestronglyMeasurable (.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hKb γ hγΓ s ω) (abs_nonneg _))
      (pow_le_pow_left₀ (abs_nonneg _) (hγb s ω) 2) (sq_nonneg _)
      (mul_nonneg (by positivity) (abs_nonneg _))
  have hint3 : IntegrableOn (fun s ↦ (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2 * (γ s ω) ^ 2)
      (Set.Ioc 0 t) nnvolume := by
    have hsm : StronglyMeasurable (fun s ↦ (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2 * (γ s ω) ^ 2) :=
      ((((stronglyMeasurable_const.mul ((hπ.1 γ hγΓ).pow 2)).mul stronglyMeasurable_const).mul
        (hγ.isStronglyPredictable.pow 2)).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const) |>.stronglyMeasurable
    refine Integrable.mono'
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 / 2) * K ^ 2 * σ ^ 2 * M ^ 2))
      hsm.aestronglyMeasurable (.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_pow, abs_pow, abs_pow]
    have h1 : (1 / 2 : ℝ) * |π γ s ω| ^ 2 ≤ (1 / 2) * K ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hKb γ hγΓ s ω) 2) (by norm_num)
    have h2 : (1 / 2 : ℝ) * |π γ s ω| ^ 2 * |σ| ^ 2 ≤ (1 / 2) * K ^ 2 * |σ| ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have h3 := mul_le_mul h2 (pow_le_pow_left₀ (abs_nonneg _) (hγb s ω) 2) (sq_nonneg _)
      (by positivity)
    simpa only [sq_abs] using h3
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

/-- Log discounted wealth `\ln \bar{X}_T^{x_0, \pi}` satisfies `IsScenarioIntegrableBdd` for
every admissible strategy `\pi` whenever the scenario set `Γ` is uniformly bounded and strongly
predictable. -/
theorem isScenarioIntegrableBdd_log_discountedWealth
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Γ : Set (ℝ≥0 → Ω → ℝ)}
    (hΓ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ Γ, IsStronglyPredictable ℱ γ ∧ ∀ t ω, |γ t ω| ≤ M)
    (r μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hπ : IsAdmissibleStrategy ℱ Γ π) (T : ℝ≥0) :
    IsScenarioIntegrableBdd P Γ
      (fun γ ω ↦ Real.log (discountedWealth hW r μ σ c x₀ π γ T ω)) := by
  obtain ⟨M, _, hΓ⟩ := hΓ_bdd
  obtain ⟨K, hK0, hKb⟩ := hπ.2
  let D : (ℝ≥0 → Ω → ℝ) → Ω → ℝ := fun γ ω ↦
    Real.log x₀ + (∫ s in Set.Ioc 0 T, π γ s ω * (μ - r) ∂nnvolume) +
      ∫ s in Set.Ioc 0 T,
        (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2 ∂nnvolume
  let H : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun γ s ω ↦ π γ s ω * σ * γ s ω
  have heq : (fun γ ω ↦ Real.log (discountedWealth hW r μ σ c x₀ π γ T ω)) =
      fun γ ω ↦ D γ ω + hW.localItoIntegral (H γ) T ω := by
    ext γ ω
    rw [discountedWealth, Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp only [D, H]
    ring
  rw [heq]
  have hD_sm : ∀ γ ∈ Γ, StronglyMeasurable (D γ) := by
    intro γ hγ
    have hf1 : IsStronglyPredictable ℱ (fun s ω ↦ π γ s ω * (μ - r)) :=
      (hπ.1 γ hγ).mul stronglyMeasurable_const
    have hf2 : IsStronglyPredictable ℱ
        (fun s ω ↦ (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2) :=
      StronglyMeasurable.mul
        (StronglyMeasurable.sub
          (StronglyMeasurable.mul (hπ.1 γ hγ) (stronglyMeasurable_const (b := c)))
          (StronglyMeasurable.mul
            (StronglyMeasurable.mul (stronglyMeasurable_const (b := (1 / 2 : ℝ)))
              ((hπ.1 γ hγ).pow 2))
            (stronglyMeasurable_const (b := σ ^ 2))))
        ((hΓ γ hγ).1.pow 2)
    have h1 : StronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 T, π γ s ω * (μ - r) ∂nnvolume) :=
      (stronglyAdapted_setIntegral_Ioc hf1 T).mono (ℱ.le T)
    have h2 : StronglyMeasurable
        (fun ω ↦ ∫ s in Set.Ioc 0 T,
          (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2 ∂nnvolume) :=
      (stronglyAdapted_setIntegral_Ioc hf2 T).mono (ℱ.le T)
    exact (stronglyMeasurable_const.add h1).add h2
  let C : ℝ := |Real.log x₀| + K * |μ - r| * (T : ℝ) +
    (K * |c| + (1 / 2) * K ^ 2 * σ ^ 2) * M ^ 2 * (T : ℝ)
  have hD_bdd : ∀ γ ∈ Γ, ∀ ω, |D γ ω| ≤ C := by
    intro γ hγ ω
    have hnnreal : nnvolume.real (Set.Ioc (0 : ℝ≥0) T) = (T : ℝ) := by
      rw [Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
    have hI1 : |∫ s in Set.Ioc 0 T, π γ s ω * (μ - r) ∂nnvolume| ≤ K * |μ - r| * (T : ℝ) := by
      have h := norm_setIntegral_le_of_norm_le_const (μ := nnvolume) (s := Set.Ioc 0 T)
        (f := fun s ↦ π γ s ω * (μ - r)) measure_Ioc_lt_top fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hKb γ hγ s ω) (abs_nonneg _)
      simpa [Real.norm_eq_abs, hnnreal] using h
    have hI2 : |∫ s in Set.Ioc 0 T,
          (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2 ∂nnvolume| ≤
        (K * |c| + (1 / 2) * K ^ 2 * σ ^ 2) * M ^ 2 * (T : ℝ) := by
      have h := norm_setIntegral_le_of_norm_le_const (μ := nnvolume) (s := Set.Ioc 0 T)
        (f := fun s ↦ (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2)
        measure_Ioc_lt_top fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        have h1 : |π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2| ≤
            K * |c| + (1 / 2) * K ^ 2 * σ ^ 2 := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_pow, abs_pow]
          have ha : |π γ s ω| * |c| ≤ K * |c| :=
            mul_le_mul_of_nonneg_right (hKb γ hγ s ω) (abs_nonneg _)
          have hb : (1 / 2 : ℝ) * |π γ s ω| ^ 2 * |σ| ^ 2 ≤ (1 / 2) * K ^ 2 * σ ^ 2 := by
            rw [sq_abs σ]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg _) (hKb γ hγ s ω) 2) (by norm_num))
              (sq_nonneg _)
          exact add_le_add ha hb
        have h2 : |γ s ω| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ((hΓ γ hγ).2 s ω) 2
        exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      simpa [Real.norm_eq_abs, hnnreal] using h
    have htri : |D γ ω| ≤ |Real.log x₀| +
        |∫ s in Set.Ioc 0 T, π γ s ω * (μ - r) ∂nnvolume| +
        |∫ s in Set.Ioc 0 T,
          (π γ s ω * c - (1 / 2) * (π γ s ω) ^ 2 * σ ^ 2) * (γ s ω) ^ 2 ∂nnvolume| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    exact htri.trans (add_le_add (add_le_add le_rfl hI1) hI2)
  have hH_pred : ∀ γ ∈ Γ, IsStronglyPredictable ℱ (H γ) := fun γ hγ ↦
    ((hπ.1 γ hγ).mul (show IsStronglyPredictable ℱ (fun _ _ ↦ σ) from
      stronglyMeasurable_const)).mul (hΓ γ hγ).1
  have hH_bdd : ∀ γ ∈ Γ, ∃ M' : ℝ, ∀ t ω, |H γ t ω| ≤ M' := by
    intro γ hγ
    refine ⟨K * |σ| * M, fun t ω ↦ ?_⟩
    dsimp only [H]
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hKb γ hγ t ω) (abs_nonneg _))
      ((hΓ γ hγ).2 t ω) (abs_nonneg _) (mul_nonneg hK0 (abs_nonneg _))
  exact isScenarioIntegrableBdd_add_localItoIntegral_of_bdd hW hc hD_sm hD_bdd hH_pred hH_bdd T

/-- Log discounted wealth satisfies `IsScenarioIntegrableBdd` for every admissible strategy
over `volatilityScenarioSet ℱ σMin σMax`. -/
theorem isScenarioIntegrableBdd_log_discountedWealth_of_volatilityScenarioSet
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (r μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {π : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π) (T : ℝ≥0) :
    IsScenarioIntegrableBdd P (volatilityScenarioSet ℱ σMin σMax)
      (fun γ ω ↦ Real.log (discountedWealth hW r μ σ c x₀ π γ T ω)) :=
  isScenarioIntegrableBdd_log_discountedWealth hW hc (volatilityScenarioSet_bdd σMin σMax)
    r μ σ c hx₀ hπ T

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

/-- **Concavity lower-expectation bound** (Section 3, eq. `\label{sc1}` of `arXiv:2206.05991`):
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

/-- **Sufficient optimality condition** (Proposition 3.2, `\label{sc}` of `arXiv:2206.05991`):
if `\pi^* \in \Pi` is such that for every `\pi \in \Pi`, `U'(\bar{X}_T^{x_0, \pi^*})
\bar{X}_T^{x_0, \pi}` is the terminal value of a symmetric `G`-martingale starting at a common
baseline `m₀`, then `\pi^*` maximizes `\mathcal{E}[U(\bar{X}_T^{x_0, \pi})]` over `\Pi`. -/
theorem sufficient_optimality_condition (hW : IsFilteredPreBrownianReal ℱ W P)
    [IsProbabilityMeasure P] {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty)
    {U U' : ℝ → ℝ} (hU : IsConcaveOnPos U U') (r μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ_star : IsAdmissibleStrategy ℱ Γ π_star) (T : ℝ≥0) (m₀ : ℝ)
    (hMart : ∀ π, IsAdmissibleStrategy ℱ Γ π →
      ∃ M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ,
        IsSymmetricGMartingaleFrom ℱ P Γ m₀ M ∧
        ∀ γ ∈ Γ, ∀ ω, M γ T ω =
          U' (discountedWealth hW r μ σ c x₀ π_star γ T ω) *
            discountedWealth hW r μ σ c x₀ π γ T ω)
    (hBdd : ∀ π, IsAdmissibleStrategy ℱ Γ π →
      IsScenarioIntegrableBdd P Γ
        (fun γ ω ↦ U (discountedWealth hW r μ σ c x₀ π γ T ω))) :
    ∀ π, IsAdmissibleStrategy ℱ Γ π →
      extendedLowerExp P Γ (fun γ ω ↦ U (discountedWealth hW r μ σ c x₀ π γ T ω)) ≤
        extendedLowerExp P Γ (fun γ ω ↦ U (discountedWealth hW r μ σ c x₀ π_star γ T ω)) := by
  intro π hπ
  obtain ⟨M_star, hM_star, hM_star_eq⟩ := hMart π_star hπ_star
  obtain ⟨M_pi, hM_pi, hM_pi_eq⟩ := hMart π hπ
  have hzero : extendedLowerExp P Γ
      (fun γ ω ↦ U' (discountedWealth hW r μ σ c x₀ π_star γ T ω) *
        (discountedWealth hW r μ σ c x₀ π_star γ T ω -
          discountedWealth hW r μ σ c x₀ π γ T ω)) = 0 := by
    have hdiff_eq :
        extendedLowerExp P Γ
            (fun γ ω ↦ U' (discountedWealth hW r μ σ c x₀ π_star γ T ω) *
              (discountedWealth hW r μ σ c x₀ π_star γ T ω -
                discountedWealth hW r μ σ c x₀ π γ T ω)) =
          extendedLowerExp P Γ (fun γ ω ↦ M_star γ T ω - M_pi γ T ω) := by
      simp only [extendedLowerExp_apply, extendedUpperExp_apply]
      congr 2; ext x; simp only [mem_image, Pi.neg_apply]
      refine ⟨?_, ?_⟩
      · rintro ⟨γ, hγ, rfl⟩
        refine ⟨γ, hγ, integral_congr_ae (.of_forall fun ω ↦ ?_)⟩
        dsimp only
        rw [hM_star_eq γ hγ ω, hM_pi_eq γ hγ ω]; ring
      · rintro ⟨γ, hγ, rfl⟩
        refine ⟨γ, hγ, integral_congr_ae (.of_forall fun ω ↦ ?_)⟩
        dsimp only
        rw [hM_star_eq γ hγ ω, hM_pi_eq γ hγ ω]; ring
    rw [hdiff_eq]
    exact hM_star.sub_extendedLowerExp_eval_zero hΓ hM_pi T
  have hBddLin : IsScenarioIntegrableBdd P Γ
      (fun γ ω ↦ U' (discountedWealth hW r μ σ c x₀ π_star γ T ω) *
        (discountedWealth hW r μ σ c x₀ π_star γ T ω -
          discountedWealth hW r μ σ c x₀ π γ T ω)) := by
    have hsub_bdd :=
      (hM_star.isScenarioIntegrableBdd_eval T).add (hM_pi.isScenarioIntegrableBdd_eval T).neg
    rw [isScenarioIntegrableBdd_iff] at hsub_bdd ⊢
    refine ⟨fun γ hγ ↦ (hsub_bdd.1 γ hγ).congr (.of_forall fun ω ↦ ?_), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.neg_apply, hM_star_eq γ hγ ω, hM_pi_eq γ hγ ω]; ring
    · convert hsub_bdd.2.1 using 1
      ext x; simp only [mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨γ, hγ, rfl⟩
        refine ⟨γ, hγ, integral_congr_ae (.of_forall fun ω ↦ ?_)⟩
        simp only [Pi.add_apply, Pi.neg_apply, hM_star_eq γ hγ ω, hM_pi_eq γ hγ ω]; ring
      · rintro ⟨γ, hγ, rfl⟩
        refine ⟨γ, hγ, integral_congr_ae (.of_forall fun ω ↦ ?_)⟩
        simp only [Pi.add_apply, Pi.neg_apply, hM_star_eq γ hγ ω, hM_pi_eq γ hγ ω]; ring
    · convert hsub_bdd.2.2 using 1
      ext x; simp only [mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨γ, hγ, rfl⟩
        refine ⟨γ, hγ, integral_congr_ae (.of_forall fun ω ↦ ?_)⟩
        simp only [Pi.add_apply, Pi.neg_apply, hM_star_eq γ hγ ω, hM_pi_eq γ hγ ω]; ring
      · rintro ⟨γ, hγ, rfl⟩
        refine ⟨γ, hγ, integral_congr_ae (.of_forall fun ω ↦ ?_)⟩
        simp only [Pi.add_apply, Pi.neg_apply, hM_star_eq γ hγ ω, hM_pi_eq γ hγ ω]; ring
  have hineq := concavity_lowerExp_ineq hW hΓ hU r μ σ c hx₀ π_star π T
    (hBdd π_star hπ_star) (hBdd π hπ) hBddLin
  rw [hzero] at hineq
  linarith

/-- **Log-utility specialization** (Section 4, eq. `\label{ecmv}` of `arXiv:2206.05991`):
if `\pi^* \in \Pi` is such that the wealth ratio process `\bar{X}_t^{x_0, \pi} /
\bar{X}_t^{x_0, \pi^*}` is a symmetric `G`-martingale starting at `1` for every `\pi \in \Pi`,
then `\pi^*` maximizes `\mathcal{E}[\ln(\bar{X}_T^{x_0, \pi})]` over `\Pi`, with scenario
integrability and boundedness deduced from the uniform scenario bound `hΓ_bdd` and strategy
admissibility. -/
theorem log_utility_sufficient_condition (hW : IsFilteredPreBrownianReal ℱ W P)
    [IsProbabilityMeasure P] (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty)
    (hΓ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ Γ, IsStronglyPredictable ℱ γ ∧ ∀ t ω, |γ t ω| ≤ M)
    (r μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ_star : IsAdmissibleStrategy ℱ Γ π_star) (T : ℝ≥0)
    (hRatioMart : ∀ π, IsAdmissibleStrategy ℱ Γ π →
      IsSymmetricGMartingaleFrom ℱ P Γ 1 (fun γ t ω ↦
        discountedWealth hW r μ σ c x₀ π γ t ω /
          discountedWealth hW r μ σ c x₀ π_star γ t ω)) :
    ∀ π, IsAdmissibleStrategy ℱ Γ π →
      extendedLowerExp P Γ (fun γ ω ↦ Real.log (discountedWealth hW r μ σ c x₀ π γ T ω)) ≤
        extendedLowerExp P Γ
          (fun γ ω ↦ Real.log (discountedWealth hW r μ σ c x₀ π_star γ T ω)) := by
  refine sufficient_optimality_condition hW hΓ real_log_isConcaveOnPos r μ σ c hx₀ hπ_star T 1
    (fun π hπ ↦ ⟨_, hRatioMart π hπ, fun γ _ ω ↦ ?_⟩)
    (fun _ hπ ↦ isScenarioIntegrableBdd_log_discountedWealth hW hc hΓ_bdd r μ σ c hx₀ hπ T)
  ring

/-- Volatility-interval specialization of `log_utility_sufficient_condition` for
`Γ = volatilityScenarioSet ℱ σMin σMax`. -/
theorem log_utility_sufficient_condition_volatility (hW : IsFilteredPreBrownianReal ℱ W P)
    [IsProbabilityMeasure P] (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σMin σMax : ℝ} (hσ : σMin ≤ σMax)
    (r μ σ c : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {π_star : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hπ_star : IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π_star) (T : ℝ≥0)
    (hRatioMart : ∀ π, IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π →
      IsSymmetricGMartingaleFrom ℱ P (volatilityScenarioSet ℱ σMin σMax) 1 (fun γ t ω ↦
        discountedWealth hW r μ σ c x₀ π γ t ω /
          discountedWealth hW r μ σ c x₀ π_star γ t ω)) :
    ∀ π, IsAdmissibleStrategy ℱ (volatilityScenarioSet ℱ σMin σMax) π →
      extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log (discountedWealth hW r μ σ c x₀ π γ T ω)) ≤
        extendedLowerExp P (volatilityScenarioSet ℱ σMin σMax)
          (fun γ ω ↦ Real.log (discountedWealth hW r μ σ c x₀ π_star γ T ω)) :=
  log_utility_sufficient_condition hW hc (nonempty_volatilityScenarioSet ℱ hσ)
    (volatilityScenarioSet_bdd σMin σMax) r μ σ c hx₀ hπ_star T hRatioMart

end SufficientOptimality

end Papers.arxiv_2206_05991
