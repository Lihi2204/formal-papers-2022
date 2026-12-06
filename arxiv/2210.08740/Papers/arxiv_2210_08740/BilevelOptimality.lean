module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Peter W. Glynn, "Risk-Sensitive
   Markov Decision Processes with Long-Run CVaR Criterion", arXiv:2210.08740 (v1),
   https://arxiv.org/abs/2210.08740v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08740.Model

/-!
# Bilevel Reduction and Optimality of Deterministic Stationary Policies

Formalizes the first half of Section 3 of Li Xia and Peter W. Glynn,
*"Risk-Sensitive Markov Decision Processes with Long-Run CVaR Criterion"* (`arXiv:2210.08740v1`):

- Rockafellar–Uryasev variational characterization and convexity of long-run $\mathrm{CVaR}$ in
  terms of pseudo-$\mathrm{CVaR}$,
  including explicit $\widetilde{\mathrm{CVaR}}^\pi(y)$ bilevel and minimax-swapped forms.
- Finite outer search space reduction:
  $\mathrm{VaR}^\pi \in \mathbb{C} := \{c(i, a) : i \in S, a \in A\}$ with
  $|\mathbb{C}| \le |S||A|$, reducing the outer minimization from $\mathbb{R}$ to the finite set
  $\mathbb{C}$ and attaining the finite-outer bilevel minimum at $(y^*, d^*) \in \mathbb{C} \times
  \mathcal{D}_0$.
- Existence of a deterministic stationary policy attaining the global minimum of long-run
  $\mathrm{CVaR}$ over all randomized stationary policies.
- Equivalence between the bilevel policy formulation and the bilinear occupancy-measure
  program for unichain MDPs via
  `ProbabilityTheory.policyStateActionOccupancy`.

## Main declarations

- `Papers.arxiv_2210_08740.costRange`: finite image $\mathbb{C} = \{c(i, a) : i \in S, a \in A\}$
  with cardinality bound `card_costRange_le`.
- `Papers.arxiv_2210_08740.lemma1_rockafellar_uryasev`,
  `Papers.arxiv_2210_08740.convexOn_pseudoCVaR`,
  `Papers.arxiv_2210_08740.longRunCVaR_le_pseudoCVaR`,
  `Papers.arxiv_2210_08740.isLeast_range_pseudoCVaR`: Rockafellar–Uryasev convexity and
  variational characterization.
- `Papers.arxiv_2210_08740.bilevel_real_reduction`,
  `Papers.arxiv_2210_08740.bilevel_real_reduction_explicit`,
  `Papers.arxiv_2210_08740.bilevel_real_swap`: real-line bilevel reductions and order
  interchange.
- `Papers.arxiv_2210_08740.longRunVaR_mem_costRange`,
  `Papers.arxiv_2210_08740.bilevel_finite_reduction`,
  `Papers.arxiv_2210_08740.bilevel_finite_reduction_explicit`,
  `Papers.arxiv_2210_08740.exists_isLeast_bilevel_finite`: finite reduction of the outer quantile
  optimization and attainment.
- `Papers.arxiv_2210_08740.exists_deterministic_optimal_longRunCVaR`: optimality of deterministic
  stationary policies.
- `Papers.arxiv_2210_08740.occupancyPseudoCVaR`,
  `Papers.arxiv_2210_08740.occupancyPseudoCVaR_policyStateActionOccupancy`,
  `Papers.arxiv_2210_08740.bilevel_lp_equivalence`,
  `Papers.arxiv_2210_08740.bilevel_lp_opt_eq`,
  `Papers.arxiv_2210_08740.exists_isLeast_bilevel_lp`: bilinear occupancy-LP reformulation,
  optimization-value equivalence, and minimum attainment for unichain MDPs.

## Source correspondence

- Lemma 1 (`CVaR_MDP_v16.tex:389-397`), Eq. (8) (`CVaR_MDP_v16.tex:400-403`):
  `lemma1_rockafellar_uryasev`, `convexOn_pseudoCVaR`, `longRunCVaR_le_pseudoCVaR`,
  `isLeast_range_pseudoCVaR`.
- Eq. (9) (`CVaR_MDP_v16.tex:406-410`): `bilevel_real_reduction`, `bilevel_real_reduction_explicit`,
  `bilevel_real_swap`.
- Lemma 2, Eq. (13) (`CVaR_MDP_v16.tex:470-479`): `costRange`, `card_costRange_le`,
  `longRunVaR_mem_costRange`, `isLeast_image_pseudoCVaR_costRange`, `bilevel_finite_reduction`,
  `bilevel_finite_reduction_explicit`, `exists_isLeast_bilevel_finite`.
- Theorem 1 (`CVaR_MDP_v16.tex:500-503`): `exists_deterministic_optimal_longRunCVaR`.
- Eq. (10) (`CVaR_MDP_v16.tex:426-438`): `occupancyPseudoCVaR`,
  `occupancyPseudoCVaR_policyStateActionOccupancy`, `bilevel_lp_equivalence`, `bilevel_lp_opt_eq`,
  `exists_isLeast_bilevel_lp`.

## Formalization notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2210_08740

/-! ### 1. Rockafellar–Uryasev Variational Formula and Finite Cost Support -/

section RockafellarUryasevFinite

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Finite set $\mathbb{C} := \{c(i, a) : i \in S, a \in A\}$ of all one-step cost values. -/
noncomputable def costRange (c : S → A → ℝ) : Finset ℝ :=
  Finset.univ.image (fun sa : S × A ↦ c sa.1 sa.2)

/-- Definitional equality for `Papers.arxiv_2210_08740.costRange`. -/
lemma costRange_def (c : S → A → ℝ) :
    costRange c = Finset.univ.image (fun sa : S × A ↦ c sa.1 sa.2) :=
  by rfl

/-- Membership characterization for `Papers.arxiv_2210_08740.costRange`. -/
@[simp, grind =]
lemma mem_costRange_iff (c : S → A → ℝ) (y : ℝ) :
    y ∈ costRange c ↔ ∃ (s : S) (a : A), c s a = y := by
  simp [costRange_def, Prod.exists]

/-- Cardinality bound $|\mathbb{C}| \le |S| \cdot |A|$. -/
theorem card_costRange_le (c : S → A → ℝ) :
    (costRange c).card ≤ Fintype.card S * Fintype.card A := by
  simpa only [costRange_def, Finset.card_univ, Fintype.card_prod] using
    Finset.card_image_le (f := fun sa : S × A ↦ c sa.1 sa.2) (s := Finset.univ)

/-- Nonemptiness of `costRange c` when both `S` and `A` are nonempty. -/
lemma nonempty_costRange [Nonempty S] [Nonempty A] (c : S → A → ℝ) :
    (costRange c).Nonempty := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨c s a, (mem_costRange_iff c _).mpr ⟨s, a, rfl⟩⟩

/-- **Rockafellar–Uryasev theorem**: for any integrable real random variable
with probability law `μ` and confidence level $\alpha \in (0, 1)$, the Rockafellar–Uryasev
excess-loss functional $y \mapsto y + \frac{1}{1 - \alpha}\mathbb{E}[(X - y)^+]$ is convex on
$\mathbb{R}$, attains its global minimum $\mathrm{CVaR}(X)$, and achieves this minimum at
$y^* = \mathrm{VaR}(X)$. -/
theorem lemma1_rockafellar_uryasev {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (rockafellarUryasevObj μ α) ∧
      IsLeast (Set.range (rockafellarUryasevObj μ α)) (expectedShortfall μ α) ∧
      rockafellarUryasevObj μ α (valueAtRisk μ α) = expectedShortfall μ α :=
  ⟨convexOn_rockafellarUryasevObj hμ hα,
    isLeast_range_rockafellarUryasevObj hμ hα,
    rockafellarUryasevObj_valueAtRisk hμ hα⟩

/-- **Rockafellar–Uryasev theorem for real random variables**: for any
integrable random variable `X : Ω → ℝ` on a probability space `(Ω, P)` and confidence level
$\alpha \in (0, 1)$, $y \mapsto y + \frac{1}{1 - \alpha}\mathbb{E}[(X - y)^+]$ is convex on
$\mathbb{R}$, attains its global minimum `rvExpectedShortfall P α X`, and achieves this minimum at
$y^* = \mathrm{rvValueAtRisk}\, P\, \alpha\, X$. -/
theorem lemma1_rockafellar_uryasev_rv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (rockafellarUryasevObj (P.map X) α) ∧
      IsLeast (Set.range (rockafellarUryasevObj (P.map X) α)) (rvExpectedShortfall P α X) ∧
      rockafellarUryasevObj (P.map X) α (rvValueAtRisk P α X) = rvExpectedShortfall P α X := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hid : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  rw [rvExpectedShortfall_apply, rvValueAtRisk_apply]
  exact lemma1_rockafellar_uryasev hid hα

/-- **Convexity of long-run pseudo-CVaR**: for every stationary policy `π` and
confidence level $\alpha \in (0, 1)$, $y \mapsto \widetilde{\mathrm{CVaR}}^\pi(y)$ is convex on
$\mathbb{R}$. -/
theorem convexOn_pseudoCVaR [DecidableEq S] {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    ConvexOn ℝ Set.univ (pseudoCVaR c α hPπ) := by
  have _ := isProbabilityMeasure_steadyCostMeasure c hπ hPπ
  rw [show pseudoCVaR c α hPπ = rockafellarUryasevObj (steadyCostMeasure c hPπ) α from
    funext (pseudoCVaR_eq_rockafellarUryasevObj c α hπ hPπ)]
  exact convexOn_rockafellarUryasevObj (integrable_steadyCostMeasure c hPπ id) hα

/-- **Rockafellar–Uryasev lower bound**:
$\mathrm{CVaR}^\pi \le \widetilde{\mathrm{CVaR}}^\pi(y)$ for every $y \in \mathbb{R}$ and
$\alpha \in (0, 1)$. -/
theorem longRunCVaR_le_pseudoCVaR [DecidableEq S] {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    longRunCVaR c α hPπ ≤ pseudoCVaR c α hPπ y := by
  have _ := isProbabilityMeasure_steadyCostMeasure c hπ hPπ
  rw [longRunCVaR_def, pseudoCVaR_eq_rockafellarUryasevObj c α hπ hPπ y]
  exact expectedShortfall_le_rockafellarUryasevObj (integrable_steadyCostMeasure c hPπ id) hα y

/-- **Rockafellar–Uryasev variational characterization**: $\mathrm{CVaR}^\pi$ is the least value of
$\widetilde{\mathrm{CVaR}}^\pi(y)$ over $y \in \mathbb{R}$, attained at $y = \mathrm{VaR}^\pi$. -/
theorem isLeast_range_pseudoCVaR [DecidableEq S] {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    IsLeast (Set.range (pseudoCVaR c α hPπ)) (longRunCVaR c α hPπ) :=
  ⟨⟨longRunVaR c α hPπ, (longRunCVaR_eq_pseudoCVaR_longRunVaR c hα hπ hPπ).symm⟩,
    by rintro _ ⟨y, rfl⟩; exact longRunCVaR_le_pseudoCVaR c hα hπ hPπ y⟩

/-- **Quantile inclusion in the finite cost set**: for every stationary
policy `π` and confidence level $\alpha \in (0, 1)$, $\mathrm{VaR}^\pi \in \mathbb{C}$. -/
theorem longRunVaR_mem_costRange [DecidableEq S] {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    longRunVaR c α hPπ ∈ costRange c := by
  let _ : MeasurableSpace (S × A) := ⊤
  have _ : DiscreteMeasurableSpace (S × A) := ⟨fun _ ↦ trivial⟩
  have _ := isProbabilityMeasure_steadyCostMeasure c hπ hPπ
  have hae : ∀ᵐ x ∂(steadyCostMeasure c hPπ), x ∈ costRange c := by
    rw [steadyCostMeasure_eq_map_discrete c hPπ, ae_iff]
    have hset : {x : ℝ | x ∉ costRange c} = (costRange c : Set ℝ)ᶜ := rfl
    rw [hset, Measure.map_apply (measurable_of_finite _) (Finset.measurableSet _).compl]
    have hcompl : (fun sa : S × A ↦ c sa.1 sa.2) ⁻¹' (costRange c : Set ℝ)ᶜ = ∅ := by
      ext sa; simp
    rw [hcompl, measure_empty]
  rw [longRunVaR_def, valueAtRisk_apply]
  exact Measure.quantile_mem_finset _ hae hα

/-- **Finite-domain Rockafellar–Uryasev minimum**:
$\mathrm{CVaR}^\pi = \min_{y \in \mathbb{C}} \widetilde{\mathrm{CVaR}}^\pi(y)$. -/
theorem isLeast_image_pseudoCVaR_costRange [DecidableEq S] {P : S → A → S → ℝ} (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    IsLeast ((pseudoCVaR c α hPπ) '' (costRange c : Set ℝ)) (longRunCVaR c α hPπ) :=
  ⟨⟨longRunVaR c α hPπ, Finset.mem_coe.mpr (longRunVaR_mem_costRange c hα hπ hPπ),
      (longRunCVaR_eq_pseudoCVaR_longRunVaR c hα hπ hPπ).symm⟩,
    by rintro _ ⟨y, _, rfl⟩; exact longRunCVaR_le_pseudoCVaR c hα hπ hPπ y⟩

end RockafellarUryasevFinite

/-! ### 2. Bilevel Reduction and Optimality of Deterministic Stationary Policies -/

section BilevelAndDeterministicOptimality

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Set of achievable long-run $\mathrm{CVaR}$ values over all randomized stationary policies
$\pi \in \mathcal{D}$. -/
noncomputable def randomizedLongRunCVaRSet {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) (α : ℝ) : Set ℝ :=
  {g : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
    g = longRunCVaR c α (hU.isUnichain_stochastic hπ)}

/-- Definitional equality for `Papers.arxiv_2210_08740.randomizedLongRunCVaRSet`. -/
lemma randomizedLongRunCVaRSet_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) (α : ℝ) :
    randomizedLongRunCVaRSet hU c α =
      {g : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
        g = longRunCVaR c α (hU.isUnichain_stochastic hπ)} :=
  by rfl

/-- Set of achievable long-run $\mathrm{VaR}$ values over all randomized stationary policies
$\pi \in \mathcal{D}$. -/
noncomputable def varRange {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (c : S → A → ℝ)
    (α : ℝ) : Set ℝ :=
  {y : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
    y = longRunVaR c α (hU.isUnichain_stochastic hπ)}

/-- Definitional equality for `Papers.arxiv_2210_08740.varRange`. -/
lemma varRange_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (c : S → A → ℝ) (α : ℝ) :
    varRange hU c α =
      {y : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
        y = longRunVaR c α (hU.isUnichain_stochastic hπ)} :=
  by rfl

/-- Membership characterization for `Papers.arxiv_2210_08740.varRange`. -/
@[simp, grind =]
lemma mem_varRange_iff {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (c : S → A → ℝ)
    (α y : ℝ) :
    y ∈ varRange hU c α ↔
      ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
        y = longRunVaR c α (hU.isUnichain_stochastic hπ) :=
  Iff.rfl

/-- Every achievable long-run $\mathrm{VaR}^\pi$ over randomized stationary policies lies in the
finite one-step cost support $\mathbb{C}$. -/
theorem varRange_subset_costRange {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (c : S → A → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    varRange hU c α ⊆ (costRange c : Set ℝ) := by
  rintro y ⟨π, hπ, rfl⟩
  exact Finset.mem_coe.mpr (longRunVaR_mem_costRange c hα hπ (hU.isUnichain_stochastic hπ))

/-- **Bilevel finite-set reduction**:
minimizing $\mathrm{CVaR}^\pi$ over all randomized stationary policies $\pi \in \mathcal{D}$
coincides with the finite-outer bilevel minimum
$\min_{y \in \mathbb{C}} \min_{\pi \in \mathcal{D}} \widetilde{\mathrm{CVaR}}^\pi(y)$,
where $|\mathbb{C}| \le |S||A|$. -/
theorem bilevel_finite_reduction [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    sInf (randomizedLongRunCVaRSet hU c α) =
      sInf ((fun y : ℝ ↦ optimalAverageCost hU (pseudoCost c α y)) '' (costRange c : Set ℝ)) := by
  have : Nonempty S := hU.nonempty_state
  have hC_ne : ((costRange c : Set ℝ)).Nonempty := Finset.coe_nonempty.mpr (nonempty_costRange c)
  have hC_fin : ((costRange c : Set ℝ)).Finite := Finset.finite_toSet _
  obtain ⟨d₀⟩ : Nonempty (S → A) := inferInstance
  have hR_ne : (randomizedLongRunCVaRSet hU c α).Nonempty :=
    ⟨longRunCVaR c α (hU.isUnichain_deterministic d₀),
      deterministicPolicyMatrix d₀, isStochasticMatrix_deterministicPolicyMatrix d₀, rfl⟩
  have hR_bdd : BddBelow (randomizedLongRunCVaRSet hU c α) := by
    refine ⟨sInf ((fun y : ℝ ↦ optimalAverageCost hU (pseudoCost c α y)) ''
      (costRange c : Set ℝ)), ?_⟩
    rintro _ ⟨π, hπ, rfl⟩
    let hPπ := hU.isUnichain_stochastic hπ
    have hy : longRunVaR c α hPπ ∈ costRange c := longRunVaR_mem_costRange c hα hπ hPπ
    calc
      sInf ((fun y : ℝ ↦ optimalAverageCost hU (pseudoCost c α y)) '' (costRange c : Set ℝ))
        ≤ optimalAverageCost hU (pseudoCost c α (longRunVaR c α hPπ)) :=
          csInf_le (hC_fin.image _).bddBelow
            ⟨longRunVaR c α hPπ, Finset.mem_coe.mpr hy, rfl⟩
      _ ≤ policyAverageCost (pseudoCost c α (longRunVaR c α hPπ)) hPπ :=
          optimalAverageCost_le_policyAverageCost hU (pseudoCost c α (longRunVaR c α hPπ)) hπ
      _ = longRunCVaR c α hPπ := by
          rw [← pseudoCVaR_eq_policyAverageCost, longRunCVaR_eq_pseudoCVaR_longRunVaR c hα hπ hPπ]
  apply le_antisymm
  · refine le_csInf (hC_ne.image _) ?_
    rintro _ ⟨y, _, rfl⟩
    let d_y := optimalAvgGreedyRule hU (pseudoCost c α y)
    calc
      sInf (randomizedLongRunCVaRSet hU c α)
        ≤ longRunCVaR c α (hU.isUnichain_deterministic d_y) :=
          csInf_le hR_bdd ⟨deterministicPolicyMatrix d_y,
            isStochasticMatrix_deterministicPolicyMatrix d_y, rfl⟩
      _ ≤ pseudoCVaR c α (hU.isUnichain_deterministic d_y) y :=
          longRunCVaR_le_pseudoCVaR c hα (isStochasticMatrix_deterministicPolicyMatrix d_y) _ y
      _ = policyAverageCost (pseudoCost c α y) (hU.isUnichain_deterministic d_y) :=
          pseudoCVaR_eq_policyAverageCost c α _ y
      _ = optimalAverageCost hU (pseudoCost c α y) :=
          policyAverageCost_optimalAvgGreedyRule hU (pseudoCost c α y)
  · refine le_csInf hR_ne ?_
    rintro _ ⟨π, hπ, rfl⟩
    let hPπ := hU.isUnichain_stochastic hπ
    have hy : longRunVaR c α hPπ ∈ costRange c := longRunVaR_mem_costRange c hα hπ hPπ
    calc
      sInf ((fun y : ℝ ↦ optimalAverageCost hU (pseudoCost c α y)) '' (costRange c : Set ℝ))
        ≤ optimalAverageCost hU (pseudoCost c α (longRunVaR c α hPπ)) :=
          csInf_le (hC_fin.image _).bddBelow
            ⟨longRunVaR c α hPπ, Finset.mem_coe.mpr hy, rfl⟩
      _ ≤ policyAverageCost (pseudoCost c α (longRunVaR c α hPπ)) hPπ :=
          optimalAverageCost_le_policyAverageCost hU (pseudoCost c α (longRunVaR c α hPπ)) hπ
      _ = longRunCVaR c α hPπ := by
          rw [← pseudoCVaR_eq_policyAverageCost, longRunCVaR_eq_pseudoCVaR_longRunVaR c hα hπ hPπ]

/-- **Explicit finite-outer bilevel reduction**:
minimizing $\mathrm{CVaR}^\pi$ over all randomized stationary policies $\pi \in \mathcal{D}$
coincides with
$\min_{y \in \mathbb{C}} \inf_{\pi \in \mathcal{D}} \widetilde{\mathrm{CVaR}}^\pi(y)$,
where $|\mathbb{C}| \le |S||A|$. -/
theorem bilevel_finite_reduction_explicit [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    sInf (randomizedLongRunCVaRSet hU c α) =
      sInf ((fun y : ℝ ↦
        sInf {g : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
          g = pseudoCVaR c α (hU.isUnichain_stochastic hπ) y}) '' (costRange c : Set ℝ)) := by
  rw [bilevel_finite_reduction hU c hα]
  refine congrArg sInf (Set.image_congr fun y _ ↦ ?_)
  simp_rw [pseudoCVaR_eq_policyAverageCost]
  exact optimalAverageCost_eq_sInf_stochastic hU (pseudoCost c α y)

/-- **Attainment of the finite-outer bilevel minimum**:
there exist $y^* \in \mathbb{C}$ and a deterministic stationary policy $d^* : S \to A$ attaining
the minimum of the finite-outer bilevel problem and achieving the global minimum of long-run
$\mathrm{CVaR}$ over all randomized stationary policies $\pi \in \mathcal{D}$. -/
theorem exists_isLeast_bilevel_finite [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ yStar ∈ costRange c, ∃ dStar : S → A,
      IsLeast
        ((fun y : ℝ ↦
          sInf {g : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
            g = pseudoCVaR c α (hU.isUnichain_stochastic hπ) y}) '' (costRange c : Set ℝ))
        (pseudoCVaR c α (hU.isUnichain_deterministic dStar) yStar) ∧
      IsLeast (randomizedLongRunCVaRSet hU c α)
        (longRunCVaR c α (hU.isUnichain_deterministic dStar)) := by
  have : Nonempty S := hU.nonempty_state
  obtain ⟨yStar, hyStar, hyMin⟩ := Finset.exists_min_image (costRange c)
    (fun y : ℝ ↦ optimalAverageCost hU (pseudoCost c α y)) (nonempty_costRange c)
  let dStar := optimalAvgGreedyRule hU (pseudoCost c α yStar)
  let hPdStar := hU.isUnichain_deterministic dStar
  have hπStar : IsStochasticMatrix (deterministicPolicyMatrix dStar) :=
    isStochasticMatrix_deterministicPolicyMatrix dStar
  have hpseudo_eq : pseudoCVaR c α hPdStar yStar =
    optimalAverageCost hU (pseudoCost c α yStar) := by
    rw [pseudoCVaR_eq_policyAverageCost, policyAverageCost_optimalAvgGreedyRule]
  have hinner (y : ℝ) :
      sInf {g : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
        g = pseudoCVaR c α (hU.isUnichain_stochastic hπ) y} =
      optimalAverageCost hU (pseudoCost c α y) := by
    simp_rw [pseudoCVaR_eq_policyAverageCost]
    exact (optimalAverageCost_eq_sInf_stochastic hU (pseudoCost c α y)).symm
  refine ⟨yStar, hyStar, dStar, ⟨⟨yStar, Finset.mem_coe.mpr hyStar, ?_⟩, ?_⟩,
    ⟨deterministicPolicyMatrix dStar, hπStar, rfl⟩, ?_⟩
  · dsimp only; rw [hinner yStar, hpseudo_eq]
  · rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [hinner y, hpseudo_eq]
    exact hyMin y (Finset.mem_coe.mp hy)
  · rintro _ ⟨π, hπ, rfl⟩
    let hPπ := hU.isUnichain_stochastic hπ
    have hy : longRunVaR c α hPπ ∈ costRange c := longRunVaR_mem_costRange c hα hπ hPπ
    calc
      longRunCVaR c α hPdStar
        ≤ pseudoCVaR c α hPdStar yStar := longRunCVaR_le_pseudoCVaR c hα hπStar hPdStar yStar
      _ = optimalAverageCost hU (pseudoCost c α yStar) := hpseudo_eq
      _ ≤ optimalAverageCost hU (pseudoCost c α (longRunVaR c α hPπ)) := hyMin _ hy
      _ ≤ policyAverageCost (pseudoCost c α (longRunVaR c α hPπ)) hPπ :=
          optimalAverageCost_le_policyAverageCost hU (pseudoCost c α (longRunVaR c α hPπ)) hπ
      _ = longRunCVaR c α hPπ := by
          rw [← pseudoCVaR_eq_policyAverageCost, longRunCVaR_eq_pseudoCVaR_longRunVaR c hα hπ hPπ]

/-- **Optimality of deterministic stationary policies**:
the global minimum of long-run $\mathrm{CVaR}$ over all randomized stationary policies
$\pi \in \mathcal{D}$ is attained by a deterministic stationary policy $d^* : S \to A$. -/
theorem exists_deterministic_optimal_longRunCVaR [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ dStar : S → A,
      IsLeast (randomizedLongRunCVaRSet hU c α)
        (longRunCVaR c α (hU.isUnichain_deterministic dStar)) := by
  obtain ⟨_, _, dStar, _, hdStar⟩ := exists_isLeast_bilevel_finite hU c hα
  exact ⟨dStar, hdStar⟩

/-- **Real-line bilevel reduction**: minimizing $\mathrm{CVaR}^\pi$ over
all randomized stationary policies $\pi \in \mathcal{D}$ coincides with the outer minimization over
$y \in \mathbb{R}$ of the inner optimal average pseudo-cost
$\min_{\pi \in \mathcal{D}} \widetilde{\mathrm{CVaR}}^\pi(y)$. -/
theorem bilevel_real_reduction [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    sInf (randomizedLongRunCVaRSet hU c α) =
      sInf (Set.range fun y : ℝ ↦ optimalAverageCost hU (pseudoCost c α y)) := by
  have : Nonempty S := hU.nonempty_state
  obtain ⟨_, hdStar⟩ := exists_deterministic_optimal_longRunCVaR hU c hα
  have h_lb : ∀ y : ℝ,
      sInf (randomizedLongRunCVaRSet hU c α) ≤ optimalAverageCost hU (pseudoCost c α y) := by
    intro y
    let d_y := optimalAvgGreedyRule hU (pseudoCost c α y)
    calc
      sInf (randomizedLongRunCVaRSet hU c α)
        ≤ longRunCVaR c α (hU.isUnichain_deterministic d_y) :=
          csInf_le hdStar.bddBelow ⟨deterministicPolicyMatrix d_y,
            isStochasticMatrix_deterministicPolicyMatrix d_y, rfl⟩
      _ ≤ pseudoCVaR c α (hU.isUnichain_deterministic d_y) y :=
          longRunCVaR_le_pseudoCVaR c hα (isStochasticMatrix_deterministicPolicyMatrix d_y) _ y
      _ = policyAverageCost (pseudoCost c α y) (hU.isUnichain_deterministic d_y) :=
          pseudoCVaR_eq_policyAverageCost c α _ y
      _ = optimalAverageCost hU (pseudoCost c α y) :=
          policyAverageCost_optimalAvgGreedyRule hU (pseudoCost c α y)
  have hS_bdd : BddBelow (Set.range fun y : ℝ ↦ optimalAverageCost hU (pseudoCost c α y)) :=
    ⟨sInf (randomizedLongRunCVaRSet hU c α), by rintro _ ⟨y, rfl⟩; exact h_lb y⟩
  refine le_antisymm (le_csInf (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨y, rfl⟩; exact h_lb y
  · rw [bilevel_finite_reduction hU c hα]
    exact csInf_le_csInf hS_bdd ((Finset.coe_nonempty.mpr (nonempty_costRange c)).image _)
      (Set.image_subset_range _ _)

/-- **Explicit real-line bilevel reduction**: minimizing $\mathrm{CVaR}^\pi$
over all randomized stationary policies $\pi \in \mathcal{D}$ equals
$\inf_{y \in \mathbb{R}} \inf_{\pi \in \mathcal{D}} \widetilde{\mathrm{CVaR}}^\pi(y)$. -/
theorem bilevel_real_reduction_explicit [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    sInf (randomizedLongRunCVaRSet hU c α) =
      sInf (Set.range fun y : ℝ ↦
        sInf {g : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
          g = pseudoCVaR c α (hU.isUnichain_stochastic hπ) y}) := by
  rw [bilevel_real_reduction hU c hα]
  congr 2
  funext y
  simp_rw [pseudoCVaR_eq_policyAverageCost]
  exact optimalAverageCost_eq_sInf_stochastic hU (pseudoCost c α y)

/-- **Bilevel minimax order interchange**:
$\inf_{y \in \mathbb{R}} \inf_{\pi \in \mathcal{D}} \widetilde{\mathrm{CVaR}}^\pi(y) =
\inf_{\pi \in \mathcal{D}} \inf_{y \in \mathbb{R}} \widetilde{\mathrm{CVaR}}^\pi(y)$. -/
theorem bilevel_real_swap [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    sInf (Set.range fun y : ℝ ↦
        sInf {g : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
          g = pseudoCVaR c α (hU.isUnichain_stochastic hπ) y}) =
      sInf {g : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
        g = sInf (Set.range (pseudoCVaR c α (hU.isUnichain_stochastic hπ)))} := by
  rw [← bilevel_real_reduction_explicit hU c hα, randomizedLongRunCVaRSet_def]
  congr 1
  ext g
  refine exists_congr fun π ↦ exists_congr fun hπ ↦ ?_
  rw [(isLeast_range_pseudoCVaR c hα hπ (hU.isUnichain_stochastic hπ)).csInf_eq]

end BilevelAndDeterministicOptimality

/-! ### 3. Bilinear Occupancy-Measure Formulation -/

section BilinearOccupancyLP

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Bilinear occupancy-measure objective
$y + \frac{1}{1 - \alpha} \sum_{i, a} x(i, a)\max(c(i, a) - y, 0)$ of Eq. (10)
(`CVaR_MDP_v16.tex:426-438`). -/
noncomputable def occupancyPseudoCVaR (c : S → A → ℝ) (α : ℝ) (x : S × A → ℝ) (y : ℝ) : ℝ :=
  y + (1 - α)⁻¹ * ∑ sa : S × A, x sa * max (c sa.1 sa.2 - y) 0

/-- Definitional equality for `Papers.arxiv_2210_08740.occupancyPseudoCVaR`. -/
lemma occupancyPseudoCVaR_def (c : S → A → ℝ) (α : ℝ) (x : S × A → ℝ) (y : ℝ) :
    occupancyPseudoCVaR c α x y =
      y + (1 - α)⁻¹ * ∑ sa : S × A, x sa * max (c sa.1 sa.2 - y) 0 :=
  by rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_08740.occupancyPseudoCVaR`. -/
@[simp, grind =]
lemma occupancyPseudoCVaR_apply (c : S → A → ℝ) (α : ℝ) (x : S × A → ℝ) (y : ℝ) :
    occupancyPseudoCVaR c α x y =
      y + (1 - α)⁻¹ * ∑ sa : S × A, x sa * max (c sa.1 sa.2 - y) 0 :=
  by rfl

/-- Evaluating `occupancyPseudoCVaR` at `policyStateActionOccupancy hPπ` recovers
`pseudoCVaR c α hPπ y`. -/
theorem occupancyPseudoCVaR_policyStateActionOccupancy [DecidableEq S] {P : S → A → S → ℝ}
    (c : S → A → ℝ) (α : ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    occupancyPseudoCVaR c α (policyStateActionOccupancy hPπ) y = pseudoCVaR c α hPπ y := by
  rw [occupancyPseudoCVaR_apply, pseudoCVaR_apply]
  have hsum :
      ∑ sa : S × A,
          policyStateActionOccupancy hPπ sa * (y + (1 - α)⁻¹ * max (c sa.1 sa.2 - y) 0) =
        (∑ sa : S × A, policyStateActionOccupancy hPπ sa) * y +
          (1 - α)⁻¹ *
            ∑ sa : S × A, policyStateActionOccupancy hPπ sa * max (c sa.1 sa.2 - y) 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun sa _ ↦ by ring
  simpa only [pseudoCost_apply, sum_policyStateActionOccupancy hπ hPπ, one_mul] using hsum.symm

/-- Conversely, in a unichain MDP (`IsUnichainMDP P`), every primal-feasible occupancy vector `x`
is realized as `policyStateActionOccupancy` of a stationary randomized policy `π`. -/
theorem bilevel_lp_equivalence [DecidableEq S] [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) {x : S × A → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x) :
    ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
      policyStateActionOccupancy (hU.isUnichain_stochastic hπ) = x :=
  ProbabilityTheory.exists_isStochasticMatrix_occupancy_eq_of_isPrimalFeasible hU hx

/-- **Optimization-value equivalence for the bilinear occupancy LP**:
in a unichain MDP, the minimum long-run $\mathrm{CVaR}$ over all randomized stationary policies
equals the infimum of the bilinear occupancy-measure objective
$y + \frac{1}{1 - \alpha}\sum_{i, a} x(i, a)\max(c(i, a) - y, 0)$ over all primal-feasible
occupancy vectors `x` and thresholds `y : ℝ`. -/
theorem bilevel_lp_opt_eq [DecidableEq S] [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    sInf (randomizedLongRunCVaRSet hU c α) =
      sInf {v : ℝ | ∃ (x : S × A → ℝ) (y : ℝ),
        LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x ∧
          v = occupancyPseudoCVaR c α x y} := by
  have : Nonempty S := hU.nonempty_state
  obtain ⟨_, hdStar⟩ := exists_deterministic_optimal_longRunCVaR hU c hα
  have hL_sub : randomizedLongRunCVaRSet hU c α ⊆
      {v : ℝ | ∃ (x : S × A → ℝ) (y : ℝ),
        LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x ∧
          v = occupancyPseudoCVaR c α x y} := by
    rintro _ ⟨π, hπ, rfl⟩
    let hPπ := hU.isUnichain_stochastic hπ
    refine ⟨policyStateActionOccupancy hPπ, longRunVaR c α hPπ,
      isPrimalFeasible_policyStateActionOccupancy hU.isMDPTransitionKernel hπ hPπ, ?_⟩
    rw [occupancyPseudoCVaR_policyStateActionOccupancy c α hπ hPπ,
      longRunCVaR_eq_pseudoCVaR_longRunVaR c hα hπ hPπ]
  have hR_ne : ({v : ℝ | ∃ (x : S × A → ℝ) (y : ℝ),
      LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x ∧
        v = occupancyPseudoCVaR c α x y}).Nonempty :=
    hdStar.nonempty.mono hL_sub
  have hR_lb : ∀ v ∈ {v : ℝ | ∃ (x : S × A → ℝ) (y : ℝ),
      LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x ∧
        v = occupancyPseudoCVaR c α x y},
      sInf (randomizedLongRunCVaRSet hU c α) ≤ v := by
    rintro _ ⟨x, y, hx, rfl⟩
    obtain ⟨π, hπ, rfl⟩ := bilevel_lp_equivalence hU hx
    let hPπ := hU.isUnichain_stochastic hπ
    calc
      sInf (randomizedLongRunCVaRSet hU c α)
        ≤ longRunCVaR c α hPπ := csInf_le hdStar.bddBelow ⟨π, hπ, rfl⟩
      _ ≤ pseudoCVaR c α hPπ y := longRunCVaR_le_pseudoCVaR c hα hπ hPπ y
      _ = occupancyPseudoCVaR c α (policyStateActionOccupancy hPπ) y :=
          (occupancyPseudoCVaR_policyStateActionOccupancy c α hπ hPπ y).symm
  have hR_bdd : BddBelow {v : ℝ | ∃ (x : S × A → ℝ) (y : ℝ),
      LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x ∧
        v = occupancyPseudoCVaR c α x y} :=
    ⟨sInf (randomizedLongRunCVaRSet hU c α), hR_lb⟩
  exact le_antisymm (le_csInf hR_ne hR_lb) (csInf_le_csInf hR_bdd hdStar.nonempty hL_sub)

/-- **Attainment of the bilinear occupancy LP minimum**:
in a unichain MDP, there exist a primal-feasible occupancy vector `xStar : S × A → ℝ` and
threshold `yStar : ℝ` attaining the global minimum of the bilinear occupancy-measure objective
`occupancyPseudoCVaR c α x y`. -/
theorem exists_isLeast_bilevel_lp [DecidableEq S] [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (xStar : S × A → ℝ) (yStar : ℝ),
      LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) xStar ∧
        IsLeast {v : ℝ | ∃ (x : S × A → ℝ) (y : ℝ),
          LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x ∧
            v = occupancyPseudoCVaR c α x y} (occupancyPseudoCVaR c α xStar yStar) := by
  have : Nonempty S := hU.nonempty_state
  obtain ⟨dStar, hdStar⟩ := exists_deterministic_optimal_longRunCVaR hU c hα
  let πStar : Matrix S A ℝ := deterministicPolicyMatrix dStar
  have hπStar : IsStochasticMatrix πStar := isStochasticMatrix_deterministicPolicyMatrix dStar
  let hPπStar := hU.isUnichain_stochastic hπStar
  let xStar : S × A → ℝ := policyStateActionOccupancy hPπStar
  let yStar : ℝ := longRunVaR c α hPπStar
  have hxStar :
      LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) xStar :=
    isPrimalFeasible_policyStateActionOccupancy hU.isMDPTransitionKernel hπStar hPπStar
  refine ⟨xStar, yStar, hxStar, ⟨xStar, yStar, hxStar, rfl⟩, ?_⟩
  rintro _ ⟨x, y, hx, rfl⟩
  obtain ⟨π, hπ, hpi_eq⟩ := bilevel_lp_equivalence hU hx
  let hPπ := hU.isUnichain_stochastic hπ
  calc
    occupancyPseudoCVaR c α xStar yStar
      = pseudoCVaR c α hPπStar (longRunVaR c α hPπStar) :=
          occupancyPseudoCVaR_policyStateActionOccupancy c α hπStar hPπStar yStar
    _ = longRunCVaR c α hPπStar :=
          (longRunCVaR_eq_pseudoCVaR_longRunVaR c hα hπStar hPπStar).symm
    _ ≤ longRunCVaR c α hPπ := hdStar.2 ⟨π, hπ, rfl⟩
    _ ≤ pseudoCVaR c α hPπ y := longRunCVaR_le_pseudoCVaR c hα hπ hPπ y
    _ = occupancyPseudoCVaR c α x y := by
          rw [← hpi_eq, occupancyPseudoCVaR_policyStateActionOccupancy c α hπ hPπ y]

end BilinearOccupancyLP

end Papers.arxiv_2210_08740
