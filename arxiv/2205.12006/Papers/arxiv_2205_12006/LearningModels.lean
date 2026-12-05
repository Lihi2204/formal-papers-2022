module

/-
Source paper attribution (adapted work):
Justin Dumouchelle, Rahul Patel, Elias B. Khalil, and Merve Bodur, "Neur2SP: Neural Two-Stage
Stochastic Programming," arXiv:2205.12006v2 (2022), https://arxiv.org/abs/2205.12006.
Copyright (c) 2022 Justin Dumouchelle, Rahul Patel, Elias B. Khalil, and Merve Bodur. Licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties;
see Section 5 disclaimer of warranties).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source paper.
No endorsement by the original authors or licensor is implied. See README.md.
-/

public import Papers.arxiv_2205_12006.ReluMipEncoding
public import Papers.arxiv_2205_12006.TwoStageProgram

/-!
# Single-Cut and Multi-Cut Neural Learning Models and Supervised Data Generation

Formalizes Sections 4.1 ("Learning Models"), 4.3 ("Data Generation"), and the learning-side
complexity analysis of Section 4.4 ("Multi-cut vs. Single-cut Trade-offs") of Justin Dumouchelle,
Rahul Patel, Elias B. Khalil, and Merve Bodur, *Neur2SP: Neural Two-Stage Stochastic Programming*
(`arXiv:2205.12006v2`):

1. **Single-cut DeepSets learning model (`Papers.arxiv_2205_12006.SingleCutModel`)**: scenario
   encoder $\Psi^1(p_k, \xi_k)$, mean-aggregation across an arbitrary finite number $K$ of
   scenarios,
   post-aggregation network $\Psi^2$, and scalar-output ReLU feed-forward network
   $\Phi^{\mathrm{SC}}(x, \Psi^2(\bigoplus_{k=1}^K \Psi^1(p_k, \xi_k)))$ predicting the expected
   second-stage recourse $\sum_{k=1}^K p_k Q(x, \xi_k)$. Establishes DeepSets permutation
   invariance under scenario relabeling, singleton and interval-preservation properties of mean
   aggregation, continuity in the first-stage decision $x$ for arbitrary (possibly nonlinear or
   discontinuous) embedding maps $\Psi^1$ and $\Psi^2$, and surrogate-to-$\mathrm{EF}(K)$ objective
   and minimizer suboptimality bounds.
2. **Multi-cut learning model (`Papers.arxiv_2205_12006.MultiCutModel`)**: scenario-wise ReLU
   feed-forward predictor $\Phi^{\mathrm{MC}}(x, \xi_k)$ approximating single-scenario recourse
   $Q(x, \xi_k)$ and aggregated via $\sum_{k=1}^K p_k \Phi^{\mathrm{MC}}(x, \xi_k)$, with
   permutation invariance, continuity in $x$, and scenario-wise approximation error aggregation to
   expected recourse and surrogate minimizers.
3. **Supervised data generation labels and subproblem solve counts**: single-cut regression targets
   $\sum_{k'=1}^{K'} p_{k'} Q(x, \xi_{k'})$ (`TwoStageRecourseModel.singleCutSampleLabel`),
   multi-cut regression targets $Q(x, \xi)$ (`TwoStageRecourseModel.multiCutSampleLabel`),
   decomposition of single-cut labels into probability-weighted multi-cut labels, restriction to
   active nonzero-probability scenarios (`Papers.arxiv_2205_12006.activeScenarioSupport`), and the
   upper bound of at most $K'$ second-stage subproblem evaluations per single-cut training sample.
4. **Concrete non-degenerate two-dimensional witnesses**: explicit two-hidden-layer
   `SingleCutModel` and `MultiCutModel` instances on $n = 2, d_\Xi = 2$ certifying nonzero
   predictions, DeepSets permutation invariance across $K = 2$ distinct scenarios, and direct
   scenario-cardinality transfer from $K' = 2$ to $K = 3$.

## Main declarations

- **Single-cut DeepSets learning model**:
  - `Papers.arxiv_2205_12006.SingleCutModel`
  - `Papers.arxiv_2205_12006.SingleCutModel.meanScenarioLatent`,
    `Papers.arxiv_2205_12006.SingleCutModel.scenarioSetEmbedding`,
    `Papers.arxiv_2205_12006.SingleCutModel.predict`,
    `Papers.arxiv_2205_12006.SingleCutModel.surrogateObj`,
    `Papers.arxiv_2205_12006.SingleCutModel.predict_eq_weighted_singleton`
  - `Papers.arxiv_2205_12006.SingleCutModel.meanScenarioLatent_comp_perm`,
    `Papers.arxiv_2205_12006.SingleCutModel.scenarioSetEmbedding_comp_perm`,
    `Papers.arxiv_2205_12006.SingleCutModel.predict_comp_perm`,
    `Papers.arxiv_2205_12006.SingleCutModel.surrogateObj_comp_perm`
  - `Papers.arxiv_2205_12006.SingleCutModel.meanScenarioLatent_fin_one`,
    `Papers.arxiv_2205_12006.SingleCutModel.meanScenarioLatent_const`,
    `Papers.arxiv_2205_12006.SingleCutModel.meanScenarioLatent_mem_Icc`
  - `Papers.arxiv_2205_12006.SingleCutModel.continuous_predict`,
    `Papers.arxiv_2205_12006.SingleCutModel.continuous_surrogateObj`
  - `Papers.arxiv_2205_12006.SingleCutModel.surrogateObj_sub_efValueObj`,
    `Papers.arxiv_2205_12006.SingleCutModel.abs_surrogateObj_sub_efValueObj_le`,
    `Papers.arxiv_2205_12006.efValueObj_sub_le_two_mul_of_isMinOn_singleCut`,
    `Papers.arxiv_2205_12006.abs_efValueObj_sub_efValueObj_le_two_mul_of_isMinOn_singleCut`
- **Multi-cut learning model**:
  - `Papers.arxiv_2205_12006.MultiCutModel`
  - `Papers.arxiv_2205_12006.MultiCutModel.predictScenario`,
    `Papers.arxiv_2205_12006.MultiCutModel.predictExpected`,
    `Papers.arxiv_2205_12006.MultiCutModel.surrogateObj`
  - `Papers.arxiv_2205_12006.MultiCutModel.predictExpected_comp_perm`,
    `Papers.arxiv_2205_12006.MultiCutModel.surrogateObj_comp_perm`
  - `Papers.arxiv_2205_12006.MultiCutModel.continuous_predictScenario`,
    `Papers.arxiv_2205_12006.MultiCutModel.continuous_predictExpected`,
    `Papers.arxiv_2205_12006.MultiCutModel.continuous_surrogateObj`
  - `Papers.arxiv_2205_12006.MultiCutModel.abs_predictExpected_sub_efRecourse_le`,
    `Papers.arxiv_2205_12006.MultiCutModel.abs_predictExpected_sub_efRecourse_le_of_prob`,
    `Papers.arxiv_2205_12006.MultiCutModel.surrogateObj_sub_efValueObj`,
    `Papers.arxiv_2205_12006.MultiCutModel.abs_surrogateObj_sub_efValueObj_le`,
    `Papers.arxiv_2205_12006.MultiCutModel.abs_surrogateObj_sub_efValueObj_le_of_prob`,
    `Papers.arxiv_2205_12006.efValueObj_sub_le_two_mul_of_isMinOn_multiCut`,
    `Papers.arxiv_2205_12006.efValueObj_sub_le_two_mul_of_isMinOn_multiCut_of_prob`
- **Supervised data generation & active subproblem count bounds**:
  - `Papers.arxiv_2205_12006.TwoStageRecourseModel.singleCutSampleLabel`,
    `Papers.arxiv_2205_12006.TwoStageRecourseModel.multiCutSampleLabel`
  - `Papers.arxiv_2205_12006.singleCutSampleLabel_eq_sum_multiCutSampleLabel`,
    `Papers.arxiv_2205_12006.singleCutSampleLabel_fin_one`
  - `Papers.arxiv_2205_12006.activeScenarioSupport`,
    `Papers.arxiv_2205_12006.singleCutSampleLabel_eq_sum_active`,
    `Papers.arxiv_2205_12006.card_activeScenarioSupport_le`,
    `Papers.arxiv_2205_12006.card_activeScenarioSupport_eq_of_forall_ne_zero`,
    `Papers.arxiv_2205_12006.card_activeScenarioSupport_lt_of_eq_zero`
- **Concrete two-dimensional benchmark witnesses**:
  - `Papers.arxiv_2205_12006.benchmarkPredictorParams`,
    `Papers.arxiv_2205_12006.singleCutBenchmarkModel`,
    `Papers.arxiv_2205_12006.multiCutBenchmarkModel`,
    `Papers.arxiv_2205_12006.singleCutBenchmarkModel_spec`,
    `Papers.arxiv_2205_12006.multiCutBenchmarkModel_spec`

## Source correspondence

Corresponds to `sections/04_methodology.tex`
(`arXiv:2205.12006v2`):
- Section 4.1 (`\label{sec:methodology_lm}`, lines 53–80):
  - Single-cut DeepSets architecture
    $\Phi^{\mathrm{SC}}(x, \Psi^2(\bigoplus_{k=1}^K \Psi^1(p_k, \xi_k)))$, arbitrary complexity of
    $\Psi^1, \Psi^2$, and evaluation across arbitrary scenario cardinalities $K$ (lines 60–66):
    `SingleCutModel`, `SingleCutModel.meanScenarioLatent`, `SingleCutModel.scenarioSetEmbedding`,
    `SingleCutModel.predict`, `SingleCutModel.surrogateObj`,
    `SingleCutModel.meanScenarioLatent_comp_perm`, `SingleCutModel.scenarioSetEmbedding_comp_perm`,
    `SingleCutModel.predict_comp_perm`, `SingleCutModel.surrogateObj_comp_perm`,
    `SingleCutModel.meanScenarioLatent_fin_one`, `SingleCutModel.meanScenarioLatent_const`,
    `SingleCutModel.meanScenarioLatent_mem_Icc`, `SingleCutModel.continuous_predict`,
    `SingleCutModel.continuous_surrogateObj`, `SingleCutModel.abs_surrogateObj_sub_efValueObj_le`,
    `efValueObj_sub_le_two_mul_of_isMinOn_singleCut`.
  - Multi-cut scenario-wise architecture $\sum_{k=1}^K p_k \Phi^{\mathrm{MC}}(x, \xi_k)$
    (lines 70–72): `MultiCutModel`, `MultiCutModel.predictScenario`,
    `MultiCutModel.predictExpected`, `MultiCutModel.surrogateObj`,
    `MultiCutModel.predictExpected_comp_perm`, `MultiCutModel.surrogateObj_comp_perm`,
    `MultiCutModel.continuous_predictScenario`, `MultiCutModel.continuous_predictExpected`,
    `MultiCutModel.continuous_surrogateObj`,
    `MultiCutModel.abs_predictExpected_sub_efRecourse_le`,
    `MultiCutModel.abs_predictExpected_sub_efRecourse_le_of_prob`,
    `MultiCutModel.abs_surrogateObj_sub_efValueObj_le`,
    `efValueObj_sub_le_two_mul_of_isMinOn_multiCut`.
- Section 4.3 (`\label{sec:methodology_dg}`, lines 149–163) and Section 4.4 (lines 169–175):
  `TwoStageRecourseModel.singleCutSampleLabel`, `TwoStageRecourseModel.multiCutSampleLabel`,
  `singleCutSampleLabel_eq_sum_multiCutSampleLabel`, `singleCutSampleLabel_fin_one`,
  `activeScenarioSupport`, `singleCutSampleLabel_eq_sum_active`, `card_activeScenarioSupport_le`,
  `card_activeScenarioSupport_eq_of_forall_ne_zero`, `card_activeScenarioSupport_lt_of_eq_zero`.
-/

@[expose] public section

open Matrix Optimization

namespace Papers.arxiv_2205_12006

/-! ### Private Continuity and Surrogate Optimality Helpers -/

section PrivateHelpers

private lemma continuous_append_left {n m : ℕ} (e : Fin m → ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ Fin.append x e) := by
  rw [continuous_pi_iff]
  intro i
  refine Fin.addCases (fun i₀ ↦ ?_) (fun j₀ ↦ ?_) i
  · simpa only [Fin.append_left] using continuous_apply i₀
  · simpa only [Fin.append_right] using continuous_const

private lemma continuous_dotProduct_const_left {n : ℕ} (c : Fin n → ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ c ⬝ᵥ x) := by
  have hEq : (fun x : Fin n → ℝ ↦ c ⬝ᵥ x) = fun x ↦ ∑ i : Fin n, c i * x i := by
    funext x
    simp only [dotProduct]
  rw [hEq]
  fun_prop

private lemma sub_le_two_mul_of_isMinOn_approx {X : Type*} {S : Set X} {f fHat : X → ℝ}
    {xHat xOpt : X} {δ : ℝ}
    (hHat : |fHat xHat - f xHat| ≤ δ)
    (hOpt : |fHat xOpt - f xOpt| ≤ δ)
    (hMin : IsMinOn fHat S xHat)
    (hxOpt : xOpt ∈ S) :
    f xHat - f xOpt ≤ 2 * δ := by
  have h1 : f xHat - fHat xHat ≤ δ := by linarith [(abs_le.mp hHat).1]
  have h2 : fHat xOpt - f xOpt ≤ δ := by linarith [(abs_le.mp hOpt).2]
  have h3 : fHat xHat ≤ fHat xOpt := isMinOn_iff.mp hMin xOpt hxOpt
  linarith

end PrivateHelpers

/-! ### 1. Single-Cut DeepSets Learning Model (`SingleCutModel`) -/

/-- Single-cut DeepSets neural architecture for predicting expected second-stage recourse costs of a
two-stage stochastic program over first-stage dimension `n` and scenario dimension `dΞ`:
1. `scenarioEncoder` ($\Psi^1$) maps each weighted scenario pair $(p_k, \xi_k)$ into a
   `dLat`-dimensional latent space;
2. `postAggregator` ($\Psi^2$) maps the mean-aggregated latent vector across any finite scenario
   count $K$ into a `dEmb`-dimensional scenario-set embedding;
3. `predictor` ($\Phi^{\mathrm{SC}}$) is a scalar-output ReLU multilayer perceptron of input width
   `n + dEmb` and hidden-layer widths `d` evaluated on `[x, e]`.

Because only `predictor` is embedded into the downstream mixed-integer program, `scenarioEncoder`
and `postAggregator` may be arbitrary (potentially nonlinear or discontinuous) maps, and a single
trained `SingleCutModel` applies to scenario sets of any finite cardinality $K$. -/
@[ext]
structure SingleCutModel (n dΞ dLat dEmb ℓ : ℕ) (d : Fin (ℓ + 1) → ℕ) where
  /-- Scenario-encoding map $\Psi^1 : \mathbb{R} \times \mathbb{R}^{d_\Xi} \to
  \mathbb{R}^{d_{\mathrm{lat}}}$ applied independently to each $(p_k, \xi_k)$. -/
  scenarioEncoder : ℝ × (Fin dΞ → ℝ) → Fin dLat → ℝ
  /-- Post-aggregation map $\Psi^2 : \mathbb{R}^{d_{\mathrm{lat}}} \to
  \mathbb{R}^{d_{\mathrm{emb}}}$ producing the scenario-set embedding. -/
  postAggregator : (Fin dLat → ℝ) → Fin dEmb → ℝ
  /-- Scalar-output ReLU feed-forward network $\Phi^{\mathrm{SC}}$ predicting expected second-stage
  recourse from concatenated first-stage decisions and scenario-set embeddings. -/
  predictor : ReluMLPParams (n + dEmb) ℓ d

namespace SingleCutModel

variable {n dΞ dLat dEmb ℓ : ℕ} {d : Fin (ℓ + 1) → ℕ}

/-- Coordinatewise mean-aggregated latent representation
$\frac{1}{K} \sum_{k=1}^K \Psi^1(p_k, \xi_k) \in \mathbb{R}^{d_{\mathrm{lat}}}$ of a finite
$K$-scenario set. -/
noncomputable def meanScenarioLatent (M : SingleCutModel n dΞ dLat dEmb ℓ d) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) : Fin dLat → ℝ :=
  fun j ↦ (∑ k : Fin K, M.scenarioEncoder (p k, ξ k) j) / (K : ℝ)

theorem meanScenarioLatent_def (M : SingleCutModel n dΞ dLat dEmb ℓ d) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) :
    M.meanScenarioLatent p ξ =
      fun j ↦ (∑ k : Fin K, M.scenarioEncoder (p k, ξ k) j) / (K : ℝ) :=
  rfl

@[simp, grind =]
theorem meanScenarioLatent_apply (M : SingleCutModel n dΞ dLat dEmb ℓ d) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (j : Fin dLat) :
    M.meanScenarioLatent p ξ j =
      (∑ k : Fin K, M.scenarioEncoder (p k, ξ k) j) / (K : ℝ) :=
  rfl

/-- DeepSets scenario-set embedding
$\Psi^2\bigl(\frac{1}{K} \sum_{k=1}^K \Psi^1(p_k, \xi_k)\bigr) \in
\mathbb{R}^{d_{\mathrm{emb}}}$. -/
noncomputable def scenarioSetEmbedding (M : SingleCutModel n dΞ dLat dEmb ℓ d) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) : Fin dEmb → ℝ :=
  M.postAggregator (M.meanScenarioLatent p ξ)

theorem scenarioSetEmbedding_def (M : SingleCutModel n dΞ dLat dEmb ℓ d) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) :
    M.scenarioSetEmbedding p ξ = M.postAggregator (M.meanScenarioLatent p ξ) :=
  rfl

@[simp, grind =]
theorem scenarioSetEmbedding_apply (M : SingleCutModel n dΞ dLat dEmb ℓ d) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (i : Fin dEmb) :
    M.scenarioSetEmbedding p ξ i = M.postAggregator (M.meanScenarioLatent p ξ) i :=
  rfl

/-- Single-cut predicted expected second-stage cost
$\Phi^{\mathrm{SC}}(x, \Psi^2(\bigoplus_{k=1}^K \Psi^1(p_k, \xi_k)))$ for first-stage decision
`x : Fin n → ℝ` and $K$-scenario set `(p, ξ)`. -/
noncomputable def predict (M : SingleCutModel n dΞ dLat dEmb ℓ d) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (x : Fin n → ℝ) : ℝ :=
  M.predictor.eval (Fin.append x (M.scenarioSetEmbedding p ξ))

theorem predict_def (M : SingleCutModel n dΞ dLat dEmb ℓ d) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (x : Fin n → ℝ) :
    M.predict p ξ x = M.predictor.eval (Fin.append x (M.scenarioSetEmbedding p ξ)) :=
  rfl

@[simp, grind =]
theorem predict_apply (M : SingleCutModel n dΞ dLat dEmb ℓ d) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (x : Fin n → ℝ) :
    M.predict p ξ x = M.predictor.eval (Fin.append x (M.scenarioSetEmbedding p ξ)) :=
  rfl

/-- Single-cut surrogate two-stage objective
$c^\top x + \Phi^{\mathrm{SC}}(x, \Psi^2(\bigoplus_{k=1}^K \Psi^1(p_k, \xi_k)))$. -/
noncomputable def surrogateObj (M : SingleCutModel n dΞ dLat dEmb ℓ d) (c : Fin n → ℝ) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (x : Fin n → ℝ) : ℝ :=
  c ⬝ᵥ x + M.predict p ξ x

theorem surrogateObj_def (M : SingleCutModel n dΞ dLat dEmb ℓ d) (c : Fin n → ℝ) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (x : Fin n → ℝ) :
    M.surrogateObj c p ξ x = c ⬝ᵥ x + M.predict p ξ x :=
  rfl

@[simp, grind =]
theorem surrogateObj_apply (M : SingleCutModel n dΞ dLat dEmb ℓ d) (c : Fin n → ℝ) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (x : Fin n → ℝ) :
    M.surrogateObj c p ξ x = c ⬝ᵥ x + M.predict p ξ x :=
  rfl

/-- Representation of `SingleCutModel.predict` as a single-component ($\Lambda = 1$)
`weightedRecourse` with unit weight over the fixed scenario-set embedding. -/
theorem predict_eq_weighted_singleton (M : SingleCutModel n dΞ dLat dEmb ℓ d) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (x : Fin n → ℝ) :
    M.predict p ξ x =
      weightedRecourse (fun _ : Fin 1 ↦ (1 : ℝ))
        (fun _ x' ↦ M.predictor.eval (Fin.append x' (M.scenarioSetEmbedding p ξ))) x := by
  simp only [predict_def, weightedRecourse_apply, Fin.sum_univ_one, one_mul]

/-- Permutation invariance of `meanScenarioLatent` under simultaneous scenario relabeling by any
permutation `π : Equiv.Perm (Fin K)`. -/
theorem meanScenarioLatent_comp_perm (M : SingleCutModel n dΞ dLat dEmb ℓ d) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (π : Equiv.Perm (Fin K)) :
    M.meanScenarioLatent (p ∘ π) (ξ ∘ π) = M.meanScenarioLatent p ξ := by
  ext j
  simp only [meanScenarioLatent_apply, Function.comp_apply]
  rw [Equiv.sum_comp π (fun k ↦ M.scenarioEncoder (p k, ξ k) j)]

/-- DeepSets permutation invariance of `scenarioSetEmbedding` under simultaneous scenario relabeling
by `π : Equiv.Perm (Fin K)`. -/
theorem scenarioSetEmbedding_comp_perm (M : SingleCutModel n dΞ dLat dEmb ℓ d) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (π : Equiv.Perm (Fin K)) :
    M.scenarioSetEmbedding (p ∘ π) (ξ ∘ π) = M.scenarioSetEmbedding p ξ := by
  rw [scenarioSetEmbedding_def, scenarioSetEmbedding_def, meanScenarioLatent_comp_perm]

/-- DeepSets permutation invariance of the single-cut prediction `predict` under simultaneous
scenario relabeling by `π : Equiv.Perm (Fin K)`. -/
theorem predict_comp_perm (M : SingleCutModel n dΞ dLat dEmb ℓ d) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (π : Equiv.Perm (Fin K)) (x : Fin n → ℝ) :
    M.predict (p ∘ π) (ξ ∘ π) x = M.predict p ξ x := by
  rw [predict_def, predict_def, scenarioSetEmbedding_comp_perm]

/-- DeepSets permutation invariance of the single-cut surrogate objective `surrogateObj` under
simultaneous scenario relabeling by `π : Equiv.Perm (Fin K)`. -/
theorem surrogateObj_comp_perm (M : SingleCutModel n dΞ dLat dEmb ℓ d) (c : Fin n → ℝ) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (π : Equiv.Perm (Fin K)) (x : Fin n → ℝ) :
    M.surrogateObj c (p ∘ π) (ξ ∘ π) x = M.surrogateObj c p ξ x := by
  rw [surrogateObj_def, surrogateObj_def, predict_comp_perm]

/-- On a singleton scenario set ($K = 1$), `meanScenarioLatent` equals the encoded latent vector of
the unique scenario. -/
theorem meanScenarioLatent_fin_one (M : SingleCutModel n dΞ dLat dEmb ℓ d)
    (p : Fin 1 → ℝ) (ξ : Fin 1 → Fin dΞ → ℝ) :
    M.meanScenarioLatent p ξ = M.scenarioEncoder (p 0, ξ 0) := by
  ext j
  simp [meanScenarioLatent_apply]

/-- For a nonempty scenario set ($0 < K$) whose encoded latent vectors all equal `v`,
`meanScenarioLatent` equals `v`. -/
theorem meanScenarioLatent_const (M : SingleCutModel n dΞ dLat dEmb ℓ d) {K : ℕ}
    {p : Fin K → ℝ} {ξ : Fin K → Fin dΞ → ℝ} {v : Fin dLat → ℝ}
    (hK : 0 < K) (hConst : ∀ k : Fin K, M.scenarioEncoder (p k, ξ k) = v) :
    M.meanScenarioLatent p ξ = v := by
  have hKNe : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  ext j
  simp only [meanScenarioLatent_apply, hConst, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hKNe]

/-- Coordinatewise range preservation of mean-aggregation: for $0 < K$, if every scenario's `j`-th
latent coordinate lies in `[lo, hi]`, then `M.meanScenarioLatent p ξ j ∈ Set.Icc lo hi`. -/
theorem meanScenarioLatent_mem_Icc (M : SingleCutModel n dΞ dLat dEmb ℓ d) {K : ℕ}
    {p : Fin K → ℝ} {ξ : Fin K → Fin dΞ → ℝ} {j : Fin dLat} {lo hi : ℝ}
    (hK : 0 < K)
    (hBounds : ∀ k : Fin K,
      lo ≤ M.scenarioEncoder (p k, ξ k) j ∧ M.scenarioEncoder (p k, ξ k) j ≤ hi) :
    M.meanScenarioLatent p ξ j ∈ Set.Icc lo hi := by
  have hKPos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [meanScenarioLatent_apply, Set.mem_Icc, le_div_iff₀ hKPos, div_le_iff₀ hKPos]
  constructor
  · calc
      lo * (K : ℝ) = ∑ _k : Fin K, lo := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ ∑ k : Fin K, M.scenarioEncoder (p k, ξ k) j :=
        Finset.sum_le_sum fun k _ ↦ (hBounds k).1
  · calc
      ∑ k : Fin K, M.scenarioEncoder (p k, ξ k) j ≤ ∑ _k : Fin K, hi :=
        Finset.sum_le_sum fun k _ ↦ (hBounds k).2
      _ = hi * (K : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Continuity of `x ↦ M.predict p ξ x` for any fixed scenario set `(p, ξ)`, holding for arbitrary
(possibly discontinuous or nonlinear) `scenarioEncoder` and `postAggregator` maps. -/
@[fun_prop]
theorem continuous_predict (M : SingleCutModel n dΞ dLat dEmb ℓ d) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) :
    Continuous (M.predict p ξ) := by
  rw [funext (M.predict_def p ξ)]
  exact M.predictor.continuous_eval.comp (continuous_append_left (M.scenarioSetEmbedding p ξ))

/-- Continuity of the single-cut surrogate objective `x ↦ M.surrogateObj c p ξ x` for arbitrary
`scenarioEncoder` and `postAggregator` maps. -/
@[fun_prop]
theorem continuous_surrogateObj (M : SingleCutModel n dΞ dLat dEmb ℓ d) (c : Fin n → ℝ) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) :
    Continuous (M.surrogateObj c p ξ) := by
  rw [funext (M.surrogateObj_def c p ξ)]
  exact (continuous_dotProduct_const_left c).add (M.continuous_predict p ξ)

/-- Exact cancellation of the linear first-stage cost between the single-cut surrogate objective
and the extensive-form value objective `P.efValueObj p ξ`. -/
theorem surrogateObj_sub_efValueObj (M : SingleCutModel n dΞ dLat dEmb ℓ d)
    {Y : Type*} (P : TwoStageRecourseModel n (Fin dΞ → ℝ) Y) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (x : Fin n → ℝ) :
    M.surrogateObj P.firstStageCost p ξ x - P.efValueObj p ξ x =
      M.predict p ξ x - P.efRecourse p ξ x := by
  rw [surrogateObj_def, TwoStageRecourseModel.efValueObj_def, add_sub_add_left_eq_sub]

/-- Pointwise recourse prediction error `|M.predict p ξ x - P.efRecourse p ξ x| ≤ ε` transfers
identically to the full single-cut surrogate objective against `P.efValueObj p ξ x`. -/
theorem abs_surrogateObj_sub_efValueObj_le (M : SingleCutModel n dΞ dLat dEmb ℓ d)
    {Y : Type*} (P : TwoStageRecourseModel n (Fin dΞ → ℝ) Y) {K : ℕ}
    {p : Fin K → ℝ} {ξ : Fin K → Fin dΞ → ℝ} {x : Fin n → ℝ} {ε : ℝ}
    (hErr : |M.predict p ξ x - P.efRecourse p ξ x| ≤ ε) :
    |M.surrogateObj P.firstStageCost p ξ x - P.efValueObj p ξ x| ≤ ε := by
  rwa [M.surrogateObj_sub_efValueObj P p ξ x]

end SingleCutModel

/-- Single-cut surrogate-minimizer suboptimality bound: if `M.predict p ξ` approximates
`P.efRecourse p ξ` uniformly within `ε` on `P.firstStageFeasible`, and `xHat ∈ P.firstStageFeasible`
minimizes the single-cut surrogate objective on `P.firstStageFeasible`, then for every feasible
decision `xOpt ∈ P.firstStageFeasible`, `P.efValueObj p ξ xHat - P.efValueObj p ξ xOpt ≤ 2 * ε`. -/
theorem efValueObj_sub_le_two_mul_of_isMinOn_singleCut
    {n dΞ dLat dEmb ℓ K : ℕ} {d : Fin (ℓ + 1) → ℕ} {Y : Type*}
    {M : SingleCutModel n dΞ dLat dEmb ℓ d}
    {P : TwoStageRecourseModel n (Fin dΞ → ℝ) Y}
    {p : Fin K → ℝ} {ξ : Fin K → Fin dΞ → ℝ} {xHat xOpt : Fin n → ℝ} {ε : ℝ}
    (hErr : ∀ x ∈ P.firstStageFeasible, |M.predict p ξ x - P.efRecourse p ξ x| ≤ ε)
    (hxHat : xHat ∈ P.firstStageFeasible)
    (hMinHat : IsMinOn (M.surrogateObj P.firstStageCost p ξ) P.firstStageFeasible xHat)
    (hxOpt : xOpt ∈ P.firstStageFeasible) :
    P.efValueObj p ξ xHat - P.efValueObj p ξ xOpt ≤ 2 * ε :=
  sub_le_two_mul_of_isMinOn_approx
    (M.abs_surrogateObj_sub_efValueObj_le P (hErr xHat hxHat))
    (M.abs_surrogateObj_sub_efValueObj_le P (hErr xOpt hxOpt))
    hMinHat hxOpt

/-- Two-sided absolute objective gap bound between a single-cut surrogate minimizer `xHat` and a
true extensive-form minimizer `xOpt` under uniform recourse approximation error `ε`. -/
theorem abs_efValueObj_sub_efValueObj_le_two_mul_of_isMinOn_singleCut
    {n dΞ dLat dEmb ℓ K : ℕ} {d : Fin (ℓ + 1) → ℕ} {Y : Type*}
    {M : SingleCutModel n dΞ dLat dEmb ℓ d}
    {P : TwoStageRecourseModel n (Fin dΞ → ℝ) Y}
    {p : Fin K → ℝ} {ξ : Fin K → Fin dΞ → ℝ} {xHat xOpt : Fin n → ℝ} {ε : ℝ}
    (hErr : ∀ x ∈ P.firstStageFeasible, |M.predict p ξ x - P.efRecourse p ξ x| ≤ ε)
    (hxHat : xHat ∈ P.firstStageFeasible)
    (hMinHat : IsMinOn (M.surrogateObj P.firstStageCost p ξ) P.firstStageFeasible xHat)
    (hxOpt : xOpt ∈ P.firstStageFeasible)
    (hMinOpt : IsMinOn (P.efValueObj p ξ) P.firstStageFeasible xOpt) :
    |P.efValueObj p ξ xHat - P.efValueObj p ξ xOpt| ≤ 2 * ε := by
  have hUpper : P.efValueObj p ξ xHat - P.efValueObj p ξ xOpt ≤ 2 * ε :=
    efValueObj_sub_le_two_mul_of_isMinOn_singleCut hErr hxHat hMinHat hxOpt
  have hLower : P.efValueObj p ξ xOpt ≤ P.efValueObj p ξ xHat :=
    isMinOn_iff.mp hMinOpt xHat hxHat
  have hNonneg : 0 ≤ P.efValueObj p ξ xHat - P.efValueObj p ξ xOpt := sub_nonneg.mpr hLower
  rwa [abs_of_nonneg hNonneg]

/-! ### 2. Multi-Cut Learning Model (`MultiCutModel`) -/

/-- Multi-cut neural architecture for predicting single-scenario second-stage recourse costs of a
two-stage stochastic program over first-stage dimension `n` and scenario dimension `dΞ`, consisting
of a scalar-output ReLU multilayer perceptron $\Phi^{\mathrm{MC}}$ of input width `n + dΞ` and
hidden-layer widths `d` evaluated separately on `[x, ξ_k]` for each scenario $k$. -/
@[ext]
structure MultiCutModel (n dΞ ℓ : ℕ) (d : Fin (ℓ + 1) → ℕ) where
  /-- Scalar-output ReLU feed-forward network $\Phi^{\mathrm{MC}}$ predicting $Q(x, \xi_k)$ from
  the concatenated vector `[x, ξ_k]`. -/
  predictor : ReluMLPParams (n + dΞ) ℓ d

namespace MultiCutModel

variable {n dΞ ℓ : ℕ} {d : Fin (ℓ + 1) → ℕ}

/-- Single-scenario recourse prediction $\Phi^{\mathrm{MC}}(x, \xi_k)$ at first-stage decision `x`
and scenario vector `ξk`. -/
noncomputable def predictScenario (M : MultiCutModel n dΞ ℓ d)
    (x : Fin n → ℝ) (ξk : Fin dΞ → ℝ) : ℝ :=
  M.predictor.eval (Fin.append x ξk)

theorem predictScenario_def (M : MultiCutModel n dΞ ℓ d)
    (x : Fin n → ℝ) (ξk : Fin dΞ → ℝ) :
    M.predictScenario x ξk = M.predictor.eval (Fin.append x ξk) :=
  rfl

@[simp, grind =]
theorem predictScenario_apply (M : MultiCutModel n dΞ ℓ d)
    (x : Fin n → ℝ) (ξk : Fin dΞ → ℝ) :
    M.predictScenario x ξk = M.predictor.eval (Fin.append x ξk) :=
  rfl

/-- Multi-cut expected recourse approximation $\sum_{k=1}^K p_k \Phi^{\mathrm{MC}}(x, \xi_k)$,
defined via `Optimization.weightedRecourse`. -/
noncomputable def predictExpected (M : MultiCutModel n dΞ ℓ d) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (x : Fin n → ℝ) : ℝ :=
  weightedRecourse p (fun k x' ↦ M.predictScenario x' (ξ k)) x

theorem predictExpected_def (M : MultiCutModel n dΞ ℓ d) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (x : Fin n → ℝ) :
    M.predictExpected p ξ x =
      weightedRecourse p (fun k x' ↦ M.predictScenario x' (ξ k)) x :=
  rfl

@[simp, grind =]
theorem predictExpected_apply (M : MultiCutModel n dΞ ℓ d) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (x : Fin n → ℝ) :
    M.predictExpected p ξ x = ∑ k : Fin K, p k * M.predictScenario x (ξ k) := by
  rw [predictExpected_def, weightedRecourse_apply]

/-- Multi-cut surrogate two-stage objective
$c^\top x + \sum_{k=1}^K p_k \Phi^{\mathrm{MC}}(x, \xi_k)$. -/
noncomputable def surrogateObj (M : MultiCutModel n dΞ ℓ d) (c : Fin n → ℝ) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (x : Fin n → ℝ) : ℝ :=
  c ⬝ᵥ x + M.predictExpected p ξ x

theorem surrogateObj_def (M : MultiCutModel n dΞ ℓ d) (c : Fin n → ℝ) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (x : Fin n → ℝ) :
    M.surrogateObj c p ξ x = c ⬝ᵥ x + M.predictExpected p ξ x :=
  rfl

@[simp, grind =]
theorem surrogateObj_apply (M : MultiCutModel n dΞ ℓ d) (c : Fin n → ℝ) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (x : Fin n → ℝ) :
    M.surrogateObj c p ξ x = c ⬝ᵥ x + M.predictExpected p ξ x :=
  rfl

/-- Permutation invariance of `predictExpected` under simultaneous relabeling of scenario weights
and realizations by `π : Equiv.Perm (Fin K)`. -/
theorem predictExpected_comp_perm (M : MultiCutModel n dΞ ℓ d) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (π : Equiv.Perm (Fin K)) (x : Fin n → ℝ) :
    M.predictExpected (p ∘ π) (ξ ∘ π) x = M.predictExpected p ξ x := by
  simp only [predictExpected_apply, Function.comp_apply]
  exact Equiv.sum_comp π fun k ↦ p k * M.predictScenario x (ξ k)

/-- Permutation invariance of the multi-cut surrogate objective `surrogateObj` under simultaneous
scenario relabeling by `π : Equiv.Perm (Fin K)`. -/
theorem surrogateObj_comp_perm (M : MultiCutModel n dΞ ℓ d) (c : Fin n → ℝ) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (π : Equiv.Perm (Fin K)) (x : Fin n → ℝ) :
    M.surrogateObj c (p ∘ π) (ξ ∘ π) x = M.surrogateObj c p ξ x := by
  rw [surrogateObj_def, surrogateObj_def, predictExpected_comp_perm]

/-- Continuity of the single-scenario prediction `x ↦ M.predictScenario x ξk`. -/
@[fun_prop]
theorem continuous_predictScenario (M : MultiCutModel n dΞ ℓ d) (ξk : Fin dΞ → ℝ) :
    Continuous (fun x ↦ M.predictScenario x ξk) := by
  rw [funext fun x ↦ M.predictScenario_def x ξk]
  exact M.predictor.continuous_eval.comp (continuous_append_left ξk)

/-- Continuity of the multi-cut expected recourse prediction `x ↦ M.predictExpected p ξ x`. -/
@[fun_prop]
theorem continuous_predictExpected (M : MultiCutModel n dΞ ℓ d) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) :
    Continuous (M.predictExpected p ξ) := by
  have hCont : ∀ k : Fin K, Continuous (fun x ↦ M.predictScenario x (ξ k)) :=
    fun k ↦ M.continuous_predictScenario (ξ k)
  rw [funext (M.predictExpected_apply p ξ)]
  fun_prop

/-- Continuity of the multi-cut surrogate objective `x ↦ M.surrogateObj c p ξ x`. -/
@[fun_prop]
theorem continuous_surrogateObj (M : MultiCutModel n dΞ ℓ d) (c : Fin n → ℝ) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) :
    Continuous (M.surrogateObj c p ξ) := by
  rw [funext (M.surrogateObj_def c p ξ)]
  exact (continuous_dotProduct_const_left c).add (M.continuous_predictExpected p ξ)

/-- Scenario-wise approximation error aggregation: under nonnegative weights `p`, per-scenario
prediction bounds `|M.predictScenario x (ξ k) - P.recourseValue x (ξ k)| ≤ ε k` imply
`|M.predictExpected p ξ x - P.efRecourse p ξ x| ≤ ∑ k, p k * ε k`. -/
theorem abs_predictExpected_sub_efRecourse_le (M : MultiCutModel n dΞ ℓ d)
    {Y : Type*} (P : TwoStageRecourseModel n (Fin dΞ → ℝ) Y) {K : ℕ}
    {p : Fin K → ℝ} {ξ : Fin K → Fin dΞ → ℝ} {x : Fin n → ℝ} {ε : Fin K → ℝ}
    (hp : ∀ k : Fin K, 0 ≤ p k)
    (hErr : ∀ k : Fin K, |M.predictScenario x (ξ k) - P.recourseValue x (ξ k)| ≤ ε k) :
    |M.predictExpected p ξ x - P.efRecourse p ξ x| ≤ ∑ k : Fin K, p k * ε k := by
  rw [M.predictExpected_apply, TwoStageRecourseModel.efRecourse_apply, ← Finset.sum_sub_distrib]
  have hFactor :
      (∑ k : Fin K, (p k * M.predictScenario x (ξ k) - p k * P.recourseValue x (ξ k))) =
        ∑ k : Fin K, p k * (M.predictScenario x (ξ k) - P.recourseValue x (ξ k)) :=
    Finset.sum_congr rfl fun k _ ↦ (mul_sub _ _ _).symm
  rw [hFactor]
  calc
    |∑ k : Fin K, p k * (M.predictScenario x (ξ k) - P.recourseValue x (ξ k))|
      ≤ ∑ k : Fin K, |p k * (M.predictScenario x (ξ k) - P.recourseValue x (ξ k))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin K, p k * |M.predictScenario x (ξ k) - P.recourseValue x (ξ k)| := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hp k)]
    _ ≤ ∑ k : Fin K, p k * ε k :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hErr k) (hp k)

/-- Under probability weights (`0 ≤ p k` and `∑ k, p k = 1`), uniform per-scenario error bounds
`ε k ≤ εMax` yield `|M.predictExpected p ξ x - P.efRecourse p ξ x| ≤ εMax`. -/
theorem abs_predictExpected_sub_efRecourse_le_of_prob (M : MultiCutModel n dΞ ℓ d)
    {Y : Type*} (P : TwoStageRecourseModel n (Fin dΞ → ℝ) Y) {K : ℕ}
    {p : Fin K → ℝ} {ξ : Fin K → Fin dΞ → ℝ} {x : Fin n → ℝ}
    {ε : Fin K → ℝ} {εMax : ℝ}
    (hp : ∀ k : Fin K, 0 ≤ p k) (hSum : ∑ k : Fin K, p k = 1)
    (hErr : ∀ k : Fin K, |M.predictScenario x (ξ k) - P.recourseValue x (ξ k)| ≤ ε k)
    (hMax : ∀ k : Fin K, ε k ≤ εMax) :
    |M.predictExpected p ξ x - P.efRecourse p ξ x| ≤ εMax := by
  calc
    |M.predictExpected p ξ x - P.efRecourse p ξ x|
      ≤ ∑ k : Fin K, p k * ε k := M.abs_predictExpected_sub_efRecourse_le P hp hErr
    _ ≤ ∑ k : Fin K, p k * εMax :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hMax k) (hp k)
    _ = (∑ k : Fin K, p k) * εMax := (Finset.sum_mul _ _ _).symm
    _ = εMax := by rw [hSum, one_mul]

/-- Exact cancellation of the linear first-stage cost between the multi-cut surrogate objective and
`P.efValueObj p ξ`. -/
theorem surrogateObj_sub_efValueObj (M : MultiCutModel n dΞ ℓ d)
    {Y : Type*} (P : TwoStageRecourseModel n (Fin dΞ → ℝ) Y) {K : ℕ}
    (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ) (x : Fin n → ℝ) :
    M.surrogateObj P.firstStageCost p ξ x - P.efValueObj p ξ x =
      M.predictExpected p ξ x - P.efRecourse p ξ x := by
  rw [surrogateObj_def, TwoStageRecourseModel.efValueObj_def, add_sub_add_left_eq_sub]

/-- Scenario-wise recourse prediction bounds transfer to the full multi-cut surrogate objective
against `P.efValueObj p ξ x`. -/
theorem abs_surrogateObj_sub_efValueObj_le (M : MultiCutModel n dΞ ℓ d)
    {Y : Type*} (P : TwoStageRecourseModel n (Fin dΞ → ℝ) Y) {K : ℕ}
    {p : Fin K → ℝ} {ξ : Fin K → Fin dΞ → ℝ} {x : Fin n → ℝ} {ε : Fin K → ℝ}
    (hp : ∀ k : Fin K, 0 ≤ p k)
    (hErr : ∀ k : Fin K, |M.predictScenario x (ξ k) - P.recourseValue x (ξ k)| ≤ ε k) :
    |M.surrogateObj P.firstStageCost p ξ x - P.efValueObj p ξ x| ≤ ∑ k : Fin K, p k * ε k := by
  rw [M.surrogateObj_sub_efValueObj P p ξ x]
  exact M.abs_predictExpected_sub_efRecourse_le P hp hErr

/-- Under probability weights (`0 ≤ p k` and `∑ k, p k = 1`), scenario-wise error bounds
`ε k ≤ εMax` yield `|M.surrogateObj P.firstStageCost p ξ x - P.efValueObj p ξ x| ≤ εMax`. -/
theorem abs_surrogateObj_sub_efValueObj_le_of_prob (M : MultiCutModel n dΞ ℓ d)
    {Y : Type*} (P : TwoStageRecourseModel n (Fin dΞ → ℝ) Y) {K : ℕ}
    {p : Fin K → ℝ} {ξ : Fin K → Fin dΞ → ℝ} {x : Fin n → ℝ}
    {ε : Fin K → ℝ} {εMax : ℝ}
    (hp : ∀ k : Fin K, 0 ≤ p k) (hSum : ∑ k : Fin K, p k = 1)
    (hErr : ∀ k : Fin K, |M.predictScenario x (ξ k) - P.recourseValue x (ξ k)| ≤ ε k)
    (hMax : ∀ k : Fin K, ε k ≤ εMax) :
    |M.surrogateObj P.firstStageCost p ξ x - P.efValueObj p ξ x| ≤ εMax := by
  rw [M.surrogateObj_sub_efValueObj P p ξ x]
  exact M.abs_predictExpected_sub_efRecourse_le_of_prob P hp hSum hErr hMax

end MultiCutModel

/-- Multi-cut surrogate-minimizer suboptimality bound: under nonnegative weights `p` and
scenario-wise recourse prediction bounds `ε k` across `P.firstStageFeasible`, any multi-cut
surrogate minimizer `xHat ∈ P.firstStageFeasible` satisfies
`P.efValueObj p ξ xHat - P.efValueObj p ξ xOpt ≤ 2 * ∑ k, p k * ε k` against every feasible
`xOpt ∈ P.firstStageFeasible`. -/
theorem efValueObj_sub_le_two_mul_of_isMinOn_multiCut
    {n dΞ ℓ K : ℕ} {d : Fin (ℓ + 1) → ℕ} {Y : Type*}
    {M : MultiCutModel n dΞ ℓ d}
    {P : TwoStageRecourseModel n (Fin dΞ → ℝ) Y}
    {p : Fin K → ℝ} {ξ : Fin K → Fin dΞ → ℝ}
    {xHat xOpt : Fin n → ℝ} {ε : Fin K → ℝ}
    (hp : ∀ k : Fin K, 0 ≤ p k)
    (hErr : ∀ x ∈ P.firstStageFeasible,
      ∀ k : Fin K, |M.predictScenario x (ξ k) - P.recourseValue x (ξ k)| ≤ ε k)
    (hxHat : xHat ∈ P.firstStageFeasible)
    (hMinHat : IsMinOn (M.surrogateObj P.firstStageCost p ξ) P.firstStageFeasible xHat)
    (hxOpt : xOpt ∈ P.firstStageFeasible) :
    P.efValueObj p ξ xHat - P.efValueObj p ξ xOpt ≤ 2 * ∑ k : Fin K, p k * ε k :=
  sub_le_two_mul_of_isMinOn_approx
    (M.abs_surrogateObj_sub_efValueObj_le P hp (hErr xHat hxHat))
    (M.abs_surrogateObj_sub_efValueObj_le P hp (hErr xOpt hxOpt))
    hMinHat hxOpt

/-- Multi-cut surrogate-minimizer suboptimality bound under probability weights (`0 ≤ p k` and
`∑ k, p k = 1`) and uniform scenario error ceiling `ε k ≤ εMax`:
`P.efValueObj p ξ xHat - P.efValueObj p ξ xOpt ≤ 2 * εMax`. -/
theorem efValueObj_sub_le_two_mul_of_isMinOn_multiCut_of_prob
    {n dΞ ℓ K : ℕ} {d : Fin (ℓ + 1) → ℕ} {Y : Type*}
    {M : MultiCutModel n dΞ ℓ d}
    {P : TwoStageRecourseModel n (Fin dΞ → ℝ) Y}
    {p : Fin K → ℝ} {ξ : Fin K → Fin dΞ → ℝ}
    {xHat xOpt : Fin n → ℝ} {ε : Fin K → ℝ} {εMax : ℝ}
    (hp : ∀ k : Fin K, 0 ≤ p k) (hSum : ∑ k : Fin K, p k = 1)
    (hErr : ∀ x ∈ P.firstStageFeasible,
      ∀ k : Fin K, |M.predictScenario x (ξ k) - P.recourseValue x (ξ k)| ≤ ε k)
    (hMax : ∀ k : Fin K, ε k ≤ εMax)
    (hxHat : xHat ∈ P.firstStageFeasible)
    (hMinHat : IsMinOn (M.surrogateObj P.firstStageCost p ξ) P.firstStageFeasible xHat)
    (hxOpt : xOpt ∈ P.firstStageFeasible) :
    P.efValueObj p ξ xHat - P.efValueObj p ξ xOpt ≤ 2 * εMax :=
  sub_le_two_mul_of_isMinOn_approx
    (M.abs_surrogateObj_sub_efValueObj_le_of_prob P hp hSum (hErr xHat hxHat) hMax)
    (M.abs_surrogateObj_sub_efValueObj_le_of_prob P hp hSum (hErr xOpt hxOpt) hMax)
    hMinHat hxOpt

/-! ### 3. Supervised Data Generation Labels and Subproblem Solve Counts -/

section DataGeneration

variable {n : ℕ} {Ξ Y : Type*}

/-- Supervised regression target $\sum_{k'=1}^{K'} p_{k'} Q(x, \xi_{k'})$ for a single-cut training
sample consisting of a first-stage decision `x` and a sampled scenario set `(p, ξ)` of cardinality
`K'`. -/
noncomputable def TwoStageRecourseModel.singleCutSampleLabel (P : TwoStageRecourseModel n Ξ Y)
    {K' : ℕ} (p : Fin K' → ℝ) (ξ : Fin K' → Ξ) (x : Fin n → ℝ) : ℝ :=
  P.efRecourse p ξ x

theorem TwoStageRecourseModel.singleCutSampleLabel_def (P : TwoStageRecourseModel n Ξ Y)
    {K' : ℕ} (p : Fin K' → ℝ) (ξ : Fin K' → Ξ) (x : Fin n → ℝ) :
    P.singleCutSampleLabel p ξ x = P.efRecourse p ξ x :=
  rfl

@[simp, grind =]
theorem TwoStageRecourseModel.singleCutSampleLabel_apply (P : TwoStageRecourseModel n Ξ Y)
    {K' : ℕ} (p : Fin K' → ℝ) (ξ : Fin K' → Ξ) (x : Fin n → ℝ) :
    P.singleCutSampleLabel p ξ x = P.efRecourse p ξ x :=
  rfl

/-- Supervised regression target $Q(x, \xi)$ for a multi-cut training sample consisting of a
first-stage decision `x` and a single sampled scenario `ξ`. -/
noncomputable def TwoStageRecourseModel.multiCutSampleLabel (P : TwoStageRecourseModel n Ξ Y)
    (ξ : Ξ) (x : Fin n → ℝ) : ℝ :=
  P.recourseValue x ξ

theorem TwoStageRecourseModel.multiCutSampleLabel_def (P : TwoStageRecourseModel n Ξ Y)
    (ξ : Ξ) (x : Fin n → ℝ) :
    P.multiCutSampleLabel ξ x = P.recourseValue x ξ :=
  rfl

@[simp, grind =]
theorem TwoStageRecourseModel.multiCutSampleLabel_apply (P : TwoStageRecourseModel n Ξ Y)
    (ξ : Ξ) (x : Fin n → ℝ) :
    P.multiCutSampleLabel ξ x = P.recourseValue x ξ :=
  rfl

/-- Every single-cut sample label over $K'$ scenarios decomposes into the `p`-weighted linear
combination of the $K'$ individual multi-cut sample labels `P.multiCutSampleLabel (ξ k') x`. -/
theorem singleCutSampleLabel_eq_sum_multiCutSampleLabel (P : TwoStageRecourseModel n Ξ Y)
    {K' : ℕ} (p : Fin K' → ℝ) (ξ : Fin K' → Ξ) (x : Fin n → ℝ) :
    P.singleCutSampleLabel p ξ x = ∑ k' : Fin K', p k' * P.multiCutSampleLabel (ξ k') x := by
  simp only [TwoStageRecourseModel.singleCutSampleLabel_apply,
    TwoStageRecourseModel.efRecourse_apply, TwoStageRecourseModel.multiCutSampleLabel_apply]

/-- On a singleton scenario sample ($K' = 1$) with unit weight, the single-cut sample label
coincides with the multi-cut sample label. -/
theorem singleCutSampleLabel_fin_one (P : TwoStageRecourseModel n Ξ Y)
    (ξ : Fin 1 → Ξ) (x : Fin n → ℝ) :
    P.singleCutSampleLabel (fun _ : Fin 1 ↦ (1 : ℝ)) ξ x = P.multiCutSampleLabel (ξ 0) x := by
  rw [singleCutSampleLabel_eq_sum_multiCutSampleLabel, Fin.sum_univ_one, one_mul]

/-- Active scenario index finset $\{k' \in [K'] \mid p_{k'} \ne 0\}$ of nonzero-weight scenarios in
a $K'$-scenario sample. -/
noncomputable def activeScenarioSupport {K' : ℕ} (p : Fin K' → ℝ) : Finset (Fin K') := by
  classical
  exact {k' : Fin K' | p k' ≠ 0}.toFinset

theorem activeScenarioSupport_def {K' : ℕ} (p : Fin K' → ℝ) :
    (activeScenarioSupport p : Set (Fin K')) = {k' : Fin K' | p k' ≠ 0} := by
  classical
  ext k'
  simp [activeScenarioSupport]

@[simp, grind =]
theorem mem_activeScenarioSupport_iff {K' : ℕ} {p : Fin K' → ℝ} {k' : Fin K'} :
    k' ∈ activeScenarioSupport p ↔ p k' ≠ 0 := by
  classical
  simp [activeScenarioSupport]

/-- Computing a single-cut training label requires evaluating `P.multiCutSampleLabel (ξ k') x` only
for active scenarios `k' ∈ activeScenarioSupport p`. -/
theorem singleCutSampleLabel_eq_sum_active (P : TwoStageRecourseModel n Ξ Y)
    {K' : ℕ} (p : Fin K' → ℝ) (ξ : Fin K' → Ξ) (x : Fin n → ℝ) :
    P.singleCutSampleLabel p ξ x =
      ∑ k' ∈ activeScenarioSupport p, p k' * P.multiCutSampleLabel (ξ k') x := by
  rw [singleCutSampleLabel_eq_sum_multiCutSampleLabel]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun k' _ hk' ↦ ?_
  rw [mem_activeScenarioSupport_iff, not_not] at hk'
  rw [hk', zero_mul]

/-- Generating one single-cut training label on a $K'$-scenario sample requires solving at most $K'$
second-stage recourse subproblems. -/
theorem card_activeScenarioSupport_le {K' : ℕ} (p : Fin K' → ℝ) :
    (activeScenarioSupport p).card ≤ K' := by
  calc
    (activeScenarioSupport p).card ≤ (Finset.univ : Finset (Fin K')).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = K' := Fintype.card_fin K'

/-- When every scenario in a $K'$-scenario sample carries nonzero weight, all $K'$ second-stage
subproblems belong to `activeScenarioSupport p`. -/
theorem card_activeScenarioSupport_eq_of_forall_ne_zero {K' : ℕ} {p : Fin K' → ℝ}
    (hp : ∀ k' : Fin K', p k' ≠ 0) :
    (activeScenarioSupport p).card = K' := by
  have hUniv : activeScenarioSupport p = Finset.univ := by
    ext k'
    simp [hp k']
  rw [hUniv, Finset.card_univ, Fintype.card_fin]

/-- When at least one scenario in a $K'$-scenario sample has zero weight, strictly fewer than $K'$
second-stage subproblems are active. -/
theorem card_activeScenarioSupport_lt_of_eq_zero {K' : ℕ} {p : Fin K' → ℝ} {k₀ : Fin K'}
    (hk₀ : p k₀ = 0) :
    (activeScenarioSupport p).card < K' := by
  have hSub : activeScenarioSupport p ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun hEq ↦ ?_⟩
    have hMem : k₀ ∈ activeScenarioSupport p := by
      rw [hEq]
      exact Finset.mem_univ k₀
    exact (mem_activeScenarioSupport_iff.mp hMem) hk₀
  calc
    (activeScenarioSupport p).card < (Finset.univ : Finset (Fin K')).card :=
      Finset.card_lt_card hSub
    _ = K' := Fintype.card_fin K'

end DataGeneration

/-! ### 4. Concrete Non-Degenerate Two-Dimensional Benchmark Witnesses -/

section ConcreteWitnesses

/-- Concrete two-hidden-layer ReLU MLP parameter bundle (`d₀ = 4`, `ℓ = 1`, width `2` per hidden
layer) shared by the two-dimensional `SingleCutModel` and `MultiCutModel` benchmark witnesses. -/
def benchmarkPredictorParams : ReluMLPParams (2 + 2) 1 (fun _ ↦ 2) where
  inputWeight := Matrix.of fun j i ↦
    if j = 0 then ![1, 2, 1, 0] i else ![-1, 1, 0, -1] i
  inputBias := ![1, -1]
  hiddenWeight _ := Matrix.of fun j i ↦
    if j = 0 then ![1, 1] i else ![-1, 2] i
  hiddenBias _ := ![0, -1]
  outputWeight := ![2, -1]
  outputBias := 1

/-- Concrete non-degenerate `SingleCutModel` on $n = 2, d_\Xi = 2, d_{\mathrm{lat}} = 2,
d_{\mathrm{emb}} = 2$ with quadratic nonlinear `scenarioEncoder` and `postAggregator` maps and a
two-hidden-layer ReLU predictor. -/
def singleCutBenchmarkModel : SingleCutModel 2 2 2 2 1 (fun _ ↦ 2) where
  scenarioEncoder pξ := ![pξ.1 * (pξ.2 0) ^ 2, pξ.1 * pξ.2 1]
  postAggregator z := ![z 0 + (z 1) ^ 2, z 0 - z 1]
  predictor := benchmarkPredictorParams

/-- Concrete non-degenerate `MultiCutModel` on $n = 2, d_\Xi = 2$ with a two-hidden-layer ReLU
predictor. -/
def multiCutBenchmarkModel : MultiCutModel 2 2 1 (fun _ ↦ 2) where
  predictor := benchmarkPredictorParams

private lemma benchmarkPredictorParams_eval_of_bounds (x e : Fin 2 → ℝ)
    (hPos : 0 ≤ x 0 + 2 * x 1 + e 0 + 1)
    (hNeg : -x 0 + x 1 - e 1 - 1 ≤ 0) :
    benchmarkPredictorParams.eval (Fin.append x e) = 2 * (x 0 + 2 * x 1 + e 0 + 1) + 1 := by
  let α : Fin (2 + 2) → ℝ := Fin.append x e
  have hα0 : α 0 = x 0 := Fin.append_left x e 0
  have hα1 : α 1 = x 1 := Fin.append_left x e 1
  have hα2 : α 2 = e 0 := Fin.append_right x e 0
  have hα3 : α 3 = e 1 := Fin.append_right x e 1
  have hp00 : benchmarkPredictorParams.preAct α 0 0 = x 0 + 2 * x 1 + e 0 + 1 := by
    rw [benchmarkPredictorParams.preAct_zero_apply, Fin.sum_univ_four, hα0, hα1, hα2, hα3]
    norm_num [benchmarkPredictorParams]
  have hp01 : benchmarkPredictorParams.preAct α 0 1 = -x 0 + x 1 - e 1 - 1 := by
    rw [benchmarkPredictorParams.preAct_zero_apply, Fin.sum_univ_four, hα0, hα1, hα2, hα3]
    norm_num [benchmarkPredictorParams]
    ring
  have hh00 : benchmarkPredictorParams.evalHidden α 0 0 = x 0 + 2 * x 1 + e 0 + 1 := by
    rw [benchmarkPredictorParams.evalHidden_eq_relu_preAct, hp00, Real.relu_of_nonneg hPos]
  have hh01 : benchmarkPredictorParams.evalHidden α 0 1 = 0 := by
    rw [benchmarkPredictorParams.evalHidden_eq_relu_preAct, hp01, Real.relu_of_nonpos hNeg]
  have hp10 : benchmarkPredictorParams.preAct α 1 0 = x 0 + 2 * x 1 + e 0 + 1 := by
    change benchmarkPredictorParams.preAct α (0 : Fin 1).succ 0 = x 0 + 2 * x 1 + e 0 + 1
    rw [benchmarkPredictorParams.preAct_succ_apply, Fin.sum_univ_two]
    change benchmarkPredictorParams.hiddenWeight 0 0 0 *
        benchmarkPredictorParams.evalHidden α 0 0 +
      benchmarkPredictorParams.hiddenWeight 0 0 1 *
        benchmarkPredictorParams.evalHidden α 0 1 +
      benchmarkPredictorParams.hiddenBias 0 0 = x 0 + 2 * x 1 + e 0 + 1
    rw [hh00, hh01]
    norm_num [benchmarkPredictorParams]
  have hp11 : benchmarkPredictorParams.preAct α 1 1 = -(x 0 + 2 * x 1 + e 0 + 1) - 1 := by
    change benchmarkPredictorParams.preAct α (0 : Fin 1).succ 1 = -(x 0 + 2 * x 1 + e 0 + 1) - 1
    rw [benchmarkPredictorParams.preAct_succ_apply, Fin.sum_univ_two]
    change benchmarkPredictorParams.hiddenWeight 0 1 0 *
        benchmarkPredictorParams.evalHidden α 0 0 +
      benchmarkPredictorParams.hiddenWeight 0 1 1 *
        benchmarkPredictorParams.evalHidden α 0 1 +
      benchmarkPredictorParams.hiddenBias 0 1 = -(x 0 + 2 * x 1 + e 0 + 1) - 1
    rw [hh00, hh01]
    norm_num [benchmarkPredictorParams]
    ring
  have hh10 : benchmarkPredictorParams.evalHidden α 1 0 = x 0 + 2 * x 1 + e 0 + 1 := by
    rw [benchmarkPredictorParams.evalHidden_eq_relu_preAct, hp10, Real.relu_of_nonneg hPos]
  have hh11 : benchmarkPredictorParams.evalHidden α 1 1 = 0 := by
    rw [benchmarkPredictorParams.evalHidden_eq_relu_preAct, hp11,
      Real.relu_of_nonpos (by linarith)]
  rw [benchmarkPredictorParams.eval_eq_sum_add, Fin.sum_univ_two]
  change benchmarkPredictorParams.outputWeight 0 * benchmarkPredictorParams.evalHidden α 1 0 +
    benchmarkPredictorParams.outputWeight 1 * benchmarkPredictorParams.evalHidden α 1 1 +
    benchmarkPredictorParams.outputBias = 2 * (x 0 + 2 * x 1 + e 0 + 1) + 1
  rw [hh10, hh11]
  norm_num [benchmarkPredictorParams]

/-- Intended-domain verification for `singleCutBenchmarkModel` on $n = 2, d_\Xi = 2$:
1. evaluates to a nonzero prediction (`31 / 2`) on $K' = 2$ distinct scenarios in $\mathbb{R}^2$;
2. satisfies DeepSets permutation invariance under `Equiv.swap 0 1` on $K' = 2$ distinct scenarios;
3. transfers directly without parameter changes to a $K = 3$ scenario set, yielding a distinct
   nonzero prediction (`155 / 9`) and continuous first-stage surrogate objective. -/
theorem singleCutBenchmarkModel_spec :
    let M := singleCutBenchmarkModel
    let x : Fin 2 → ℝ := ![1, 2]
    let p₂ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let ξ₂ : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![0, 2]]
    let p₃ : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let ξ₃ : Fin 3 → Fin 2 → ℝ := ![![2, 0], ![0, 4], ![4, 0]]
    ξ₂ 0 ≠ ξ₂ 1 ∧
      M.predict p₂ ξ₂ x = 31 / 2 ∧
      M.predict (p₂ ∘ Equiv.swap 0 1) (ξ₂ ∘ Equiv.swap 0 1) x = M.predict p₂ ξ₂ x ∧
      M.predict p₃ ξ₃ x = 155 / 9 ∧
      M.predict p₂ ξ₂ x ≠ M.predict p₃ ξ₃ x ∧
      Continuous (M.predict p₃ ξ₃) := by
  intro M x p₂ ξ₂ p₃ ξ₃
  have hDistinct : ξ₂ 0 ≠ ξ₂ 1 := by
    intro hEq
    have h0 := congrFun hEq 0
    norm_num [ξ₂] at h0
  have hEmb₂ : M.scenarioSetEmbedding p₂ ξ₂ = ![5 / 4, 1 / 2] := by
    ext i
    fin_cases i <;>
      simp [M, singleCutBenchmarkModel, SingleCutModel.scenarioSetEmbedding_apply,
        SingleCutModel.meanScenarioLatent_apply, Fin.sum_univ_two, p₂, ξ₂] <;>
      norm_num
  have hPred₂ : M.predict p₂ ξ₂ x = 31 / 2 := by
    rw [SingleCutModel.predict_def, hEmb₂]
    change benchmarkPredictorParams.eval (Fin.append x ![5 / 4, 1 / 2]) = 31 / 2
    rw [benchmarkPredictorParams_eval_of_bounds x ![5 / 4, 1 / 2]
      (by norm_num [x]) (by norm_num [x])]
    norm_num [x]
  have hEmb₃ : M.scenarioSetEmbedding p₃ ξ₃ = ![19 / 9, 5 / 3] := by
    ext i
    fin_cases i <;>
      simp [M, singleCutBenchmarkModel, SingleCutModel.scenarioSetEmbedding_apply,
        SingleCutModel.meanScenarioLatent_apply, Fin.sum_univ_three, p₃, ξ₃] <;>
      norm_num
  have hPred₃ : M.predict p₃ ξ₃ x = 155 / 9 := by
    rw [SingleCutModel.predict_def, hEmb₃]
    change benchmarkPredictorParams.eval (Fin.append x ![19 / 9, 5 / 3]) = 155 / 9
    rw [benchmarkPredictorParams_eval_of_bounds x ![19 / 9, 5 / 3]
      (by norm_num [x]) (by norm_num [x])]
    norm_num [x]
  refine ⟨hDistinct, hPred₂, M.predict_comp_perm p₂ ξ₂ (Equiv.swap 0 1) x, hPred₃, ?_,
    M.continuous_predict p₃ ξ₃⟩
  rw [hPred₂, hPred₃]
  norm_num

/-- Intended-domain verification for `multiCutBenchmarkModel` on $n = 2, d_\Xi = 2$:
1. produces distinct nonzero scenario predictions (`17` and `13`) and nonzero expected prediction
   (`15`) across $K' = 2$ distinct scenarios;
2. satisfies permutation invariance under `Equiv.swap 0 1`;
3. evaluates on $K = 3$ scenarios with distinct expected prediction (`17`), while active-scenario
   counting certifies `(activeScenarioSupport ![1 / 2, 1 / 2]).card = 2`. -/
theorem multiCutBenchmarkModel_spec :
    let M := multiCutBenchmarkModel
    let x : Fin 2 → ℝ := ![1, 2]
    let p₂ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let ξ₂ : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![0, 2]]
    let p₃ : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let ξ₃ : Fin 3 → Fin 2 → ℝ := ![![2, 0], ![0, 4], ![4, 0]]
    M.predictScenario x (ξ₂ 0) = 17 ∧
      M.predictScenario x (ξ₂ 1) = 13 ∧
      M.predictExpected p₂ ξ₂ x = 15 ∧
      M.predictExpected (p₂ ∘ Equiv.swap 0 1) (ξ₂ ∘ Equiv.swap 0 1) x =
        M.predictExpected p₂ ξ₂ x ∧
      M.predictExpected p₃ ξ₃ x = 17 ∧
      (activeScenarioSupport p₂).card = 2 := by
  intro M x p₂ ξ₂ p₃ ξ₃
  have hScen20 : M.predictScenario x (ξ₂ 0) = 17 := by
    rw [MultiCutModel.predictScenario_def]
    change benchmarkPredictorParams.eval (Fin.append x (ξ₂ 0)) = 17
    rw [benchmarkPredictorParams_eval_of_bounds x (ξ₂ 0)
      (by norm_num [x, ξ₂]) (by norm_num [x, ξ₂])]
    norm_num [x, ξ₂]
  have hScen21 : M.predictScenario x (ξ₂ 1) = 13 := by
    rw [MultiCutModel.predictScenario_def]
    change benchmarkPredictorParams.eval (Fin.append x (ξ₂ 1)) = 13
    rw [benchmarkPredictorParams_eval_of_bounds x (ξ₂ 1)
      (by norm_num [x, ξ₂]) (by norm_num [x, ξ₂])]
    norm_num [x, ξ₂]
  have hExp₂ : M.predictExpected p₂ ξ₂ x = 15 := by
    rw [MultiCutModel.predictExpected_apply, Fin.sum_univ_two, hScen20, hScen21]
    norm_num [p₂]
  have hScen31 : M.predictScenario x (ξ₃ 1) = 13 := by
    rw [MultiCutModel.predictScenario_def]
    change benchmarkPredictorParams.eval (Fin.append x (ξ₃ 1)) = 13
    rw [benchmarkPredictorParams_eval_of_bounds x (ξ₃ 1)
      (by norm_num [x, ξ₃]) (by norm_num [x, ξ₃])]
    norm_num [x, ξ₃]
  have hScen32 : M.predictScenario x (ξ₃ 2) = 21 := by
    rw [MultiCutModel.predictScenario_def]
    change benchmarkPredictorParams.eval (Fin.append x (ξ₃ 2)) = 21
    rw [benchmarkPredictorParams_eval_of_bounds x (ξ₃ 2)
      (by norm_num [x, ξ₃]) (by norm_num [x, ξ₃])]
    norm_num [x, ξ₃]
  have hExp₃ : M.predictExpected p₃ ξ₃ x = 17 := by
    have h30 : ξ₃ 0 = ξ₂ 0 := rfl
    rw [MultiCutModel.predictExpected_apply, Fin.sum_univ_three, h30, hScen20, hScen31, hScen32]
    norm_num [p₃]
  have hActive : (activeScenarioSupport p₂).card = 2 :=
    card_activeScenarioSupport_eq_of_forall_ne_zero fun k ↦ by
      fin_cases k <;> norm_num [p₂]
  exact ⟨hScen20, hScen21, hExp₂, M.predictExpected_comp_perm p₂ ξ₂ (Equiv.swap 0 1) x,
    hExp₃, hActive⟩

end ConcreteWitnesses

end Papers.arxiv_2205_12006
