module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Dalle, Léo Baty, Louis Bouvier,
   Axel Parmentier, "Learning with Combinatorial Optimization Layers: a Probabilistic Approach",
   arXiv:2207.13513 (v2), https://arxiv.org/abs/2207.13513. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2207_13513.Defs
public import Papers.arxiv_2207_13513.AdditivePerturbation
public import Papers.arxiv_2207_13513.MultiplicativePerturbation
public import Papers.arxiv_2207_13513.FrankWolfeAndSparseMAP

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Learning by Experience: Smooth Regret Surrogates and Pushforward Jacobians

True regret $\mathcal{R}(\theta) = c(f(\theta))$, expected regret surrogates
$\mathcal{R}_{\widehat{p}}(\theta) = \mathbb{E}_{\widehat{p}(\cdot \mid \theta)}[c(V)]$, affine
coincidence, convex Jensen bounds, regret gradients with zero-mean baselines, vector-valued
pushforward Jacobians, and sparse Frank–Wolfe instantiations (eqs. `(1000)` & `(1012)`) for
`arXiv:2207.13513v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_13513.trueRegret`, `Papers.arxiv_2207_13513.expectedRegret`,
  `Papers.arxiv_2207_13513.perturbedAdditiveRegret`,
  `Papers.arxiv_2207_13513.perturbedMultiplicativeRegret`: true and expected regret functionals.
- `Papers.arxiv_2207_13513.expectedRegret_eq_eval_probLayerExpectation`,
  `Papers.arxiv_2207_13513.eval_probLayerExpectation_le_expectedRegret`: affine coincidence on
  $\mathrm{conv}(\mathcal{V})$ and convex Jensen upper bound.
- `Papers.arxiv_2207_13513.hasGradientAt_perturbedAdditiveRegret`,
  `Papers.arxiv_2207_13513.gradient_perturbedAdditiveRegret_sub_baseline`,
  `Papers.arxiv_2207_13513.hasGradientAt_perturbedMultiplicativeRegret`,
  `Papers.arxiv_2207_13513.gradient_perturbedMultiplicativeRegret_sub_baseline`,
  `Papers.arxiv_2207_13513.hasGradientAt_expectedRegret`,
  `Papers.arxiv_2207_13513.hasGradientAt_expectedRegret_frankWolfeWeightsParam`: expected regret
  gradients, zero-mean control-variate baselines, and sparse Frank–Wolfe eq. `(1000)`.
- `Papers.arxiv_2207_13513.probPushforward`,
  `Papers.arxiv_2207_13513.perturbedAdditivePushforward`,
  `Papers.arxiv_2207_13513.perturbedMultiplicativePushforward`,
  `Papers.arxiv_2207_13513.hasFDerivAt_perturbedAdditivePushforward`,
  `Papers.arxiv_2207_13513.hasFDerivAt_perturbedMultiplicativePushforward`,
  `Papers.arxiv_2207_13513.hasFDerivAt_probPushforward`,
  `Papers.arxiv_2207_13513.hasFDerivAt_probPushforward_frankWolfeWeightsParam`: vector-valued
  pushforward Jacobians and sparse Frank–Wolfe eq. `(1012)`.

## Source correspondence

Anchored to `inferopt_paper_v2.tex` (`arXiv:2207.13513v2`):
- Section  (lines 886–1017): ,
  , , zero-mean baseline
  subtraction (lines 991–996), generic/Frank-Wolfe regret gradient (line 1000), and vector-valued
  pushforward remark (lines 1003–1016).

## Formalization Notes

In the multiplicative vector-valued pushforward Jacobian formula at line 1010 (analogous to
), the right-hand factor scales the column direction via
right composition with $\mathrm{diag}((\varepsilon \theta)^{-1})$ rather than left row-scaling; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_13513

open MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators InnerProductSpace NNReal ENNReal Topology

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "μStd(" d ")" => stdGaussian (EuclideanSpace ℝ (Fin d))

/-! ### Regret and vector-valued pushforward definitions -/

/-- True (non-smooth) regret $\mathcal{R}(\theta) = c(f(\theta))$ of a combinatorial oracle. -/
def trueRegret {d : ℕ} (c : Euc(d) → ℝ) (f : Euc(d) → Euc(d)) (θ : Euc(d)) : ℝ := c (f θ)

theorem trueRegret_def {d : ℕ} (c : Euc(d) → ℝ) (f : Euc(d) → Euc(d)) (θ : Euc(d)) :
    trueRegret c f θ = c (f θ) := by rfl

/-- Expected regret $\mathcal{R}_{\widehat{p}}(\theta) =
\sum_{v \in \mathcal{V}} \widehat{p}(v \mid \theta) c(v)$ of a probabilistic layer. -/
def expectedRegret {d : ℕ} (V : Finset Euc(d)) (p : Euc(d) → Euc(d) → ℝ)
    (c : Euc(d) → ℝ) (θ : Euc(d)) : ℝ := ∑ v ∈ V, p v θ * c v

theorem expectedRegret_def {d : ℕ} (V : Finset Euc(d)) (p : Euc(d) → Euc(d) → ℝ)
    (c : Euc(d) → ℝ) (θ : Euc(d)) :
    expectedRegret V p c θ = ∑ v ∈ V, p v θ * c v := by rfl

/-- Expected regret $\mathcal{R}_{\widehat{p}_\varepsilon^+}(\theta) =
\mathbb{E}[(c \circ f)(\theta + \varepsilon Z)]$ under additive Gaussian perturbation. -/
noncomputable def perturbedAdditiveRegret {d : ℕ} (ε : ℝ) (c : Euc(d) → ℝ)
    (f : Euc(d) → Euc(d)) (θ : Euc(d)) : ℝ := ∫ z, c (f (θ + ε • z)) ∂μStd(d)

theorem perturbedAdditiveRegret_def {d : ℕ} (ε : ℝ) (c : Euc(d) → ℝ)
    (f : Euc(d) → Euc(d)) (θ : Euc(d)) :
    perturbedAdditiveRegret ε c f θ = ∫ z, c (f (θ + ε • z)) ∂μStd(d) := by rfl

/-- Expected regret $\mathcal{R}_{\widehat{p}_\varepsilon^\odot}(\theta) =
\mathbb{E}[(c \circ f)(\theta \odot e^{\varepsilon Z - \varepsilon^2 \mathbf{1}/2})]$. -/
noncomputable def perturbedMultiplicativeRegret {d : ℕ} (ε : ℝ) (c : Euc(d) → ℝ)
    (f : Euc(d) → Euc(d)) (θ : Euc(d)) : ℝ := ∫ z, c (f (multPerturb ε θ z)) ∂μStd(d)

theorem perturbedMultiplicativeRegret_def {d : ℕ} (ε : ℝ) (c : Euc(d) → ℝ)
    (f : Euc(d) → Euc(d)) (θ : Euc(d)) :
    perturbedMultiplicativeRegret ε c f θ = ∫ z, c (f (multPerturb ε θ z)) ∂μStd(d) := by rfl

/-- Vector-valued pushforward $\sum_{v \in \mathcal{V}} \widehat{p}(v \mid \theta) c(v)$. -/
def probPushforward {d m : ℕ} (V : Finset Euc(d)) (p : Euc(d) → Euc(d) → ℝ)
    (c : Euc(d) → Euc(m)) (θ : Euc(d)) : Euc(m) := ∑ v ∈ V, p v θ • c v

theorem probPushforward_def {d m : ℕ} (V : Finset Euc(d)) (p : Euc(d) → Euc(d) → ℝ)
    (c : Euc(d) → Euc(m)) (θ : Euc(d)) :
    probPushforward V p c θ = ∑ v ∈ V, p v θ • c v := by rfl

@[simp]
theorem probPushforward_apply {d m : ℕ} (V : Finset Euc(d)) (p : Euc(d) → Euc(d) → ℝ)
    (c : Euc(d) → Euc(m)) (θ : Euc(d)) (j : Fin m) :
    probPushforward V p c θ j = ∑ v ∈ V, p v θ * c v j := by simp [probPushforward]

/-- Vector-valued pushforward $\mathbb{E}[(c \circ f)(\theta + \varepsilon Z)]$. -/
noncomputable def perturbedAdditivePushforward {d m : ℕ} (ε : ℝ) (c : Euc(d) → Euc(m))
    (f : Euc(d) → Euc(d)) (θ : Euc(d)) : Euc(m) := ∫ z, c (f (θ + ε • z)) ∂μStd(d)

theorem perturbedAdditivePushforward_def {d m : ℕ} (ε : ℝ) (c : Euc(d) → Euc(m))
    (f : Euc(d) → Euc(d)) (θ : Euc(d)) :
    perturbedAdditivePushforward ε c f θ = ∫ z, c (f (θ + ε • z)) ∂μStd(d) := by rfl

/-- Vector-valued pushforward $\mathbb{E}[(c \circ f)(\theta \odot
e^{\varepsilon Z - \varepsilon^2 \mathbf{1}/2})]$. -/
noncomputable def perturbedMultiplicativePushforward {d m : ℕ} (ε : ℝ) (c : Euc(d) → Euc(m))
    (f : Euc(d) → Euc(d)) (θ : Euc(d)) : Euc(m) := ∫ z, c (f (multPerturb ε θ z)) ∂μStd(d)

theorem perturbedMultiplicativePushforward_def {d m : ℕ} (ε : ℝ) (c : Euc(d) → Euc(m))
    (f : Euc(d) → Euc(d)) (θ : Euc(d)) :
    perturbedMultiplicativePushforward ε c f θ = ∫ z, c (f (multPerturb ε θ z)) ∂μStd(d) := by rfl

/-! ### Expected regret bridges, affine coincidence, and Jensen upper bound -/

private lemma continuous_shift_exp {d : ℕ} (ε : ℝ) (θ : Euc(d)) :
    Continuous (fun z : Euc(d) ↦ θ + ε • z) := continuous_const.add (continuous_const_smul ε)

private lemma continuous_multPerturb_exp {d : ℕ} (ε : ℝ) (θ : Euc(d)) :
    Continuous (multPerturb ε θ) :=
  (show multPerturb ε θ = Optimization.diagCLM θ.ofLp ∘ logNormalFactor ε by
    ext z i; simp [multPerturb_apply]) ▸
    (Optimization.diagCLM θ.ofLp).continuous.comp ((funext (logNormalFactor_def ε)) ▸
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        Real.continuous_exp.comp
          ((continuous_const.mul (EuclideanSpace.proj i).continuous).sub continuous_const)))

private lemma integrable_ind_comp {d : ℕ} {T : Euc(d) → Euc(d)} (hT : Continuous T)
    {f : Euc(d) → Euc(d)} (hf : Measurable f) (v : Euc(d)) :
    Integrable (fun z ↦ ({u : Euc(d) | f u = v}).indicator (fun _ ↦ (1 : ℝ)) (T z)) μStd(d) :=
  Integrable.of_bound (((measurable_const.indicator (hf (measurableSet_singleton v))).comp
    hT.measurable).stronglyMeasurable.aestronglyMeasurable) 1
    (ae_of_all _ fun z ↦ by by_cases hz : f (T z) = v <;> simp [Set.indicator, hz])

private lemma sum_ind_const {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {V : Finset Euc(d)} {f : Euc(d) → Euc(d)} (hfV : ∀ u, f u ∈ V) (c : Euc(d) → E)
    (u : Euc(d)) :
    ∑ v ∈ V, (({w : Euc(d) | f w = v}).indicator (fun _ ↦ (1 : ℝ)) u) • c v = c (f u) :=
  (Finset.sum_eq_single (f u) (fun v _ hv ↦ by simp [Set.indicator, hv.symm])
    fun hmem ↦ absurd (hfV u) hmem).trans (by simp [Set.indicator])

private lemma measurable_comp_of_mem_finset {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {V : Finset Euc(d)} {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hfV : ∀ u, f u ∈ V)
    (c : Euc(d) → E) : Measurable (fun u ↦ c (f u)) := by
  rw [show (fun u ↦ c (f u)) =
      fun u ↦ ∑ v ∈ V, (({w : Euc(d) | f w = v}).indicator (fun _ ↦ (1 : ℝ)) u) • c v from
    funext fun u ↦ (sum_ind_const hfV c u).symm]
  exact Finset.measurable_sum V fun v _ ↦
    ((measurable_const.indicator (hf_meas (measurableSet_singleton v))).smul_const (c v))

private lemma norm_comp_le_of_mem_finset {d : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {V : Finset Euc(d)} {f : Euc(d) → Euc(d)} (hfV : ∀ u, f u ∈ V) (c : Euc(d) → E) :
    ∃ B, ∀ u, ‖c (f u)‖ ≤ B :=
  ⟨V.sup' ⟨f 0, hfV 0⟩ (fun v ↦ ‖c v‖), fun u ↦ Finset.le_sup' (fun v ↦ ‖c v‖) (hfV u)⟩

/-- Vertex decomposition of the additive expected regret for any cost $c : \mathbb{R}^d \to
\mathbb{R}$. -/
theorem perturbedAdditiveRegret_eq_expectedRegret {d : ℕ} (ε : ℝ) {V : Finset Euc(d)}
    (c : Euc(d) → ℝ) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hfV : ∀ u, f u ∈ V)
    (θ : Euc(d)) :
    perturbedAdditiveRegret ε c f θ = expectedRegret V (perturbedAdditiveProb ε f) c θ := by
  rw [perturbedAdditiveRegret_def, expectedRegret_def]
  simp_rw [perturbedAdditiveProb_def, ← integral_mul_const]
  rw [← integral_finsetSum V fun v _ ↦
    (integrable_ind_comp (continuous_shift_exp ε θ) hf_meas v).mul_const (c v)]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    simpa [smul_eq_mul] using (sum_ind_const hfV c (θ + ε • z)).symm)

/-- Vertex decomposition of the multiplicative expected regret for any cost $c$. -/
theorem perturbedMultiplicativeRegret_eq_expectedRegret {d : ℕ} (ε : ℝ) {V : Finset Euc(d)}
    (c : Euc(d) → ℝ) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hfV : ∀ u, f u ∈ V)
    (θ : Euc(d)) :
    perturbedMultiplicativeRegret ε c f θ =
      expectedRegret V (perturbedMultiplicativeProb ε f) c θ := by
  rw [perturbedMultiplicativeRegret_def, expectedRegret_def]
  simp_rw [perturbedMultiplicativeProb_def, ← integral_mul_const]
  rw [← integral_finsetSum V fun v _ ↦
    (integrable_ind_comp (continuous_multPerturb_exp ε θ) hf_meas v).mul_const (c v)]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    simpa [smul_eq_mul] using (sum_ind_const hfV c (multPerturb ε θ z)).symm)

/-- Vertex decomposition of the additive vector-valued pushforward expectation. -/
theorem perturbedAdditivePushforward_eq_probPushforward {d m : ℕ} (ε : ℝ) {V : Finset Euc(d)}
    (c : Euc(d) → Euc(m)) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hfV : ∀ u, f u ∈ V)
    (θ : Euc(d)) :
    perturbedAdditivePushforward ε c f θ =
      probPushforward V (perturbedAdditiveProb ε f) c θ := by
  rw [perturbedAdditivePushforward_def, probPushforward_def]
  simp_rw [perturbedAdditiveProb_def, ← integral_smul_const]
  rw [← integral_finsetSum V fun v _ ↦
    (integrable_ind_comp (continuous_shift_exp ε θ) hf_meas v).smul_const (c v)]
  exact integral_congr_ae (ae_of_all _ fun z ↦ (sum_ind_const hfV c (θ + ε • z)).symm)

/-- Vertex decomposition of the multiplicative vector-valued pushforward expectation. -/
theorem perturbedMultiplicativePushforward_eq_probPushforward {d m : ℕ} (ε : ℝ)
    {V : Finset Euc(d)} (c : Euc(d) → Euc(m)) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f)
    (hfV : ∀ u, f u ∈ V) (θ : Euc(d)) :
    perturbedMultiplicativePushforward ε c f θ =
      probPushforward V (perturbedMultiplicativeProb ε f) c θ := by
  rw [perturbedMultiplicativePushforward_def, probPushforward_def]
  simp_rw [perturbedMultiplicativeProb_def, ← integral_smul_const]
  rw [← integral_finsetSum V fun v _ ↦
    (integrable_ind_comp (continuous_multPerturb_exp ε θ) hf_meas v).smul_const (c v)]
  exact integral_congr_ae (ae_of_all _ fun z ↦ (sum_ind_const hfV c (multPerturb ε θ z)).symm)

/-- When $c$ is affine on $\mathrm{conv}(\mathcal{V})$, expected regret equals $c$ evaluated at
the expected layer output. -/
theorem expectedRegret_eq_eval_probLayerExpectation {d : ℕ} {V : Finset Euc(d)}
    {p : Euc(d) → Euc(d) → ℝ} {c : Euc(d) → ℝ} {θ : Euc(d)}
    (hc : ∀ x ∈ convexHull ℝ (V : Set Euc(d)), ∀ y ∈ convexHull ℝ (V : Set Euc(d)),
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → c (a • x + b • y) = a * c x + b * c y)
    (hp : V.IsSimplexWeightOn (fun v ↦ p v θ)) :
    expectedRegret V p c θ = c (probLayerExpectation V p θ) := by
  rcases Finset.isSimplexWeightOn_iff.mp hp with ⟨hp0, hp1⟩
  have hK : Convex ℝ (convexHull ℝ (V : Set Euc(d))) := convex_convexHull ℝ _
  have hconv : ConvexOn ℝ (convexHull ℝ (V : Set Euc(d))) c :=
    ⟨hK, fun x hx y hy a b ha hb hab ↦ (hc x hx y hy a b ha hb hab).le⟩
  have hconc : ConcaveOn ℝ (convexHull ℝ (V : Set Euc(d))) c :=
    ⟨hK, fun x hx y hy a b ha hb hab ↦ (hc x hx y hy a b ha hb hab).ge⟩
  rw [expectedRegret_def, probLayerExpectation_def]
  exact le_antisymm
    (hconc.le_map_sum hp0 hp1 fun v hv ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
    (hconv.map_sum_le hp0 hp1 fun v hv ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))

/-- Specialization of `expectedRegret_eq_eval_probLayerExpectation` to linear cost functionals. -/
theorem expectedRegret_eq_eval_probLayerExpectation_of_linear {d : ℕ} {V : Finset Euc(d)}
    {p : Euc(d) → Euc(d) → ℝ} (c : Euc(d) →ₗ[ℝ] ℝ) {θ : Euc(d)}
    (hp : V.IsSimplexWeightOn (fun v ↦ p v θ)) :
    expectedRegret V p c θ = c (probLayerExpectation V p θ) :=
  expectedRegret_eq_eval_probLayerExpectation
    (fun x _ y _ a b _ _ _ ↦ by simp [map_add, map_smul, smul_eq_mul]) hp

/-- When $c$ is convex on $\mathrm{conv}(\mathcal{V})$, expected regret upper-bounds
$c(\widehat{f}(\theta))$ by Jensen's inequality. -/
theorem eval_probLayerExpectation_le_expectedRegret {d : ℕ} {V : Finset Euc(d)}
    {p : Euc(d) → Euc(d) → ℝ} {c : Euc(d) → ℝ} {θ : Euc(d)}
    (hc : ConvexOn ℝ (convexHull ℝ (V : Set Euc(d))) c)
    (hp : V.IsSimplexWeightOn (fun v ↦ p v θ)) :
    c (probLayerExpectation V p θ) ≤ expectedRegret V p c θ := by
  rcases Finset.isSimplexWeightOn_iff.mp hp with ⟨hp0, hp1⟩
  rw [expectedRegret_def, probLayerExpectation_def]
  exact hc.map_sum_le hp0 hp1 fun v hv ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)

/-! ### Regret gradients, baseline control variates, and pushforward Jacobians -/

private lemma integral_smul_sub_const_eq {d : ℕ} {T : Euc(d) → Euc(d)} (hT : Continuous T)
    {φ : Euc(d) → ℝ} (hφ_meas : Measurable φ) {B : ℝ} (hφ_bdd : ∀ u, |φ u| ≤ B) (c₀ : ℝ) :
    ∫ z, φ (T z) • z ∂μStd(d) = ∫ z, (φ (T z) - c₀) • z ∂μStd(d) := by
  have h1 : Integrable (fun z : Euc(d) ↦ φ (T z) • z) μStd(d) :=
    (IsGaussian.integrable_id.norm.const_mul (max B 0)).mono'
      ((hφ_meas.comp hT.measurable).stronglyMeasurable.smul
        stronglyMeasurable_id).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hφ_bdd _).trans (le_max_left B 0)) (norm_nonneg z))
  have h2 : Integrable (fun z : Euc(d) ↦ c₀ • z) μStd(d) := IsGaussian.integrable_id.smul c₀
  simp_rw [sub_smul]
  rw [integral_sub h1 h2, integral_smul, integral_id_stdGaussian, smul_zero, sub_zero]

/-- Gradient of the additive expected regret for bounded measurable $c \circ f$. -/
theorem hasGradientAt_perturbedAdditiveRegret_of_bounded {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {c : Euc(d) → ℝ} {f : Euc(d) → Euc(d)} (hcf_meas : Measurable (c ∘ f))
    (hcf_bdd : ∃ B, ∀ u, |c (f u)| ≤ B) (θ : Euc(d)) :
    HasGradientAt (perturbedAdditiveRegret ε c f)
      (ε⁻¹ • ∫ z, c (f (θ + ε • z)) • z ∂μStd(d)) θ := by
  rcases hcf_bdd with ⟨B, hB⟩; rw [funext (perturbedAdditiveRegret_def ε c f)]
  exact hasGradientAt_integral_shift_stdGaussian hε hcf_meas hB θ

/-- Gradient $\nabla_\theta \mathcal{R}_{\widehat{p}_\varepsilon^+}(\theta) =
\varepsilon^{-1} \mathbb{E}[(c \circ f)(\theta + \varepsilon Z) Z]$ for arbitrary cost $c$. -/
theorem hasGradientAt_perturbedAdditiveRegret {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} (c : Euc(d) → ℝ) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f)
    (hfV : ∀ u, f u ∈ V) (θ : Euc(d)) :
    HasGradientAt (perturbedAdditiveRegret ε c f)
      (ε⁻¹ • ∫ z, c (f (θ + ε • z)) • z ∂μStd(d)) θ :=
  hasGradientAt_perturbedAdditiveRegret_of_bounded hε
    (measurable_comp_of_mem_finset hf_meas hfV c) (norm_comp_le_of_mem_finset hfV c) θ

/-- Explicit gradient value of `perturbedAdditiveRegret` for arbitrary cost $c$ on $\mathcal{V}$. -/
theorem gradient_perturbedAdditiveRegret {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} (c : Euc(d) → ℝ) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f)
    (hfV : ∀ u, f u ∈ V) (θ : Euc(d)) :
    gradient (perturbedAdditiveRegret ε c f) θ =
      ε⁻¹ • ∫ z, c (f (θ + ε • z)) • z ∂μStd(d) :=
  (hasGradientAt_perturbedAdditiveRegret hε c hf_meas hfV θ).gradient

/-- Control-variate baseline identity for the additive expected regret gradient. -/
theorem gradient_perturbedAdditiveRegret_sub_baseline {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} (c : Euc(d) → ℝ) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f)
    (hfV : ∀ u, f u ∈ V) (θ : Euc(d)) :
    gradient (perturbedAdditiveRegret ε c f) θ =
      ε⁻¹ • ∫ z, (c (f (θ + ε • z)) - c (f θ)) • z ∂μStd(d) := by
  rcases norm_comp_le_of_mem_finset hfV c with ⟨B, hB⟩
  rw [gradient_perturbedAdditiveRegret hε c hf_meas hfV θ,
    integral_smul_sub_const_eq (continuous_shift_exp ε θ)
      (measurable_comp_of_mem_finset hf_meas hfV c) hB (c (f θ))]

/-- Gradient of the multiplicative expected regret for bounded measurable $c \circ f$. -/
theorem hasGradientAt_perturbedMultiplicativeRegret_of_bounded {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {c : Euc(d) → ℝ} {f : Euc(d) → Euc(d)} (hcf_meas : Measurable (c ∘ f))
    (hcf_bdd : ∃ B, ∀ u, |c (f u)| ≤ B) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) :
    HasGradientAt (perturbedMultiplicativeRegret ε c f)
      (hadamard (invScaledVec ε θ) (∫ z, c (f (multPerturb ε θ z)) • z ∂μStd(d))) θ := by
  rcases hcf_bdd with ⟨B, hB⟩; rw [funext (perturbedMultiplicativeRegret_def ε c f)]
  exact hasGradientAt_integral_multPerturb_stdGaussian hε hcf_meas hB hθ

/-- Gradient $\nabla_\theta \mathcal{R}_{\widehat{p}_\varepsilon^\odot}(\theta)$ for arbitrary
cost $c : \mathbb{R}^d \to \mathbb{R}$ when $f$ takes values in $\mathcal{V}$. -/
theorem hasGradientAt_perturbedMultiplicativeRegret {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} (c : Euc(d) → ℝ) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f)
    (hfV : ∀ u, f u ∈ V) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) :
    HasGradientAt (perturbedMultiplicativeRegret ε c f)
      (hadamard (invScaledVec ε θ) (∫ z, c (f (multPerturb ε θ z)) • z ∂μStd(d))) θ :=
  hasGradientAt_perturbedMultiplicativeRegret_of_bounded hε
    (measurable_comp_of_mem_finset hf_meas hfV c) (norm_comp_le_of_mem_finset hfV c) hθ

/-- Explicit gradient value of `perturbedMultiplicativeRegret` for arbitrary cost $c$. -/
theorem gradient_perturbedMultiplicativeRegret {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} (c : Euc(d) → ℝ) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f)
    (hfV : ∀ u, f u ∈ V) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) :
    gradient (perturbedMultiplicativeRegret ε c f) θ =
      hadamard (invScaledVec ε θ) (∫ z, c (f (multPerturb ε θ z)) • z ∂μStd(d)) :=
  (hasGradientAt_perturbedMultiplicativeRegret hε c hf_meas hfV hθ).gradient

/-- Control-variate baseline identity for the multiplicative expected regret gradient. -/
theorem gradient_perturbedMultiplicativeRegret_sub_baseline {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} (c : Euc(d) → ℝ) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f)
    (hfV : ∀ u, f u ∈ V) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) :
    gradient (perturbedMultiplicativeRegret ε c f) θ =
      hadamard (invScaledVec ε θ)
        (∫ z, (c (f (multPerturb ε θ z)) - c (f θ)) • z ∂μStd(d)) := by
  rcases norm_comp_le_of_mem_finset hfV c with ⟨B, hB⟩
  rw [gradient_perturbedMultiplicativeRegret hε c hf_meas hfV hθ,
    integral_smul_sub_const_eq (continuous_multPerturb_exp ε θ)
      (measurable_comp_of_mem_finset hf_meas hfV c) hB (c (f θ))]

/-- Gradient $\nabla_\theta \mathcal{R}_{\widehat{p}}(\theta) =
\sum_{v \in \mathcal{V}} c(v) \nabla_\theta \widehat{p}(v \mid \theta)$ for differentiable
vertex probabilities. -/
theorem hasGradientAt_expectedRegret {d : ℕ} (V : Finset Euc(d)) (p : Euc(d) → Euc(d) → ℝ)
    (gp : Euc(d) → Euc(d)) (c : Euc(d) → ℝ) (θ : Euc(d))
    (hp : ∀ v ∈ V, HasGradientAt (p v) (gp v) θ) :
    HasGradientAt (expectedRegret V p c) (∑ v ∈ V, c v • gp v) θ := by
  rw [hasGradientAt_iff_hasFDerivAt, funext (expectedRegret_def V p c)]
  refine (HasFDerivAt.fun_sum fun v hv ↦
    (hasGradientAt_iff_hasFDerivAt.mp (hp v hv)).mul_const (c v)).congr_fderiv ?_
  ext x; simp

/-- Explicit gradient value of `expectedRegret` when vertex probabilities are differentiable. -/
theorem gradient_expectedRegret {d : ℕ} (V : Finset Euc(d)) (p : Euc(d) → Euc(d) → ℝ)
    (gp : Euc(d) → Euc(d)) (c : Euc(d) → ℝ) (θ : Euc(d))
    (hp : ∀ v ∈ V, HasGradientAt (p v) (gp v) θ) :
    gradient (expectedRegret V p c) θ = ∑ v ∈ V, c v • gp v :=
  (hasGradientAt_expectedRegret V p gp c θ hp).gradient

/-- Jacobian of a vector-valued additive pushforward for bounded measurable $c \circ f$. -/
theorem hasFDerivAt_perturbedAdditivePushforward_of_bounded {d m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {c : Euc(d) → Euc(m)} {f : Euc(d) → Euc(d)} (hcf_meas : Measurable (c ∘ f))
    (hcf_bdd : ∃ B, ∀ u, ‖c (f u)‖ ≤ B) (θ : Euc(d)) :
    HasFDerivAt (perturbedAdditivePushforward ε c f)
      (ε⁻¹ • ∫ z, InnerProductSpace.rankOne ℝ (c (f (θ + ε • z))) z ∂μStd(d)) θ := by
  rcases hcf_bdd with ⟨B, hB⟩; rw [funext (perturbedAdditivePushforward_def ε c f)]
  exact hasFDerivAt_integral_shift_stdGaussian hε hcf_meas hB θ

/-- Jacobian $J_\theta \mathbb{E}[(c \circ f)(\theta + \varepsilon Z)]$ for arbitrary
vector-valued $c : \mathbb{R}^d \to \mathbb{R}^m$ and $\mathcal{V}$-valued $f$. -/
theorem hasFDerivAt_perturbedAdditivePushforward {d m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} (c : Euc(d) → Euc(m)) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f)
    (hfV : ∀ u, f u ∈ V) (θ : Euc(d)) :
    HasFDerivAt (perturbedAdditivePushforward ε c f)
      (ε⁻¹ • ∫ z, InnerProductSpace.rankOne ℝ (c (f (θ + ε • z))) z ∂μStd(d)) θ :=
  hasFDerivAt_perturbedAdditivePushforward_of_bounded hε
    (measurable_comp_of_mem_finset hf_meas hfV c) (norm_comp_le_of_mem_finset hfV c) θ

/-- Explicit Fréchet derivative of `perturbedAdditivePushforward`. -/
theorem fderiv_perturbedAdditivePushforward {d m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} (c : Euc(d) → Euc(m)) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f)
    (hfV : ∀ u, f u ∈ V) (θ : Euc(d)) :
    fderiv ℝ (perturbedAdditivePushforward ε c f) θ =
      ε⁻¹ • ∫ z, InnerProductSpace.rankOne ℝ (c (f (θ + ε • z))) z ∂μStd(d) :=
  (hasFDerivAt_perturbedAdditivePushforward hε c hf_meas hfV θ).fderiv

/-- Jacobian of a vector-valued multiplicative pushforward for bounded measurable $c \circ f$. -/
theorem hasFDerivAt_perturbedMultiplicativePushforward_of_bounded {d m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {c : Euc(d) → Euc(m)} {f : Euc(d) → Euc(d)} (hcf_meas : Measurable (c ∘ f))
    (hcf_bdd : ∃ B, ∀ u, ‖c (f u)‖ ≤ B) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) :
    HasFDerivAt (perturbedMultiplicativePushforward ε c f)
      (∫ z, InnerProductSpace.rankOne ℝ (c (f (multPerturb ε θ z)))
        (hadamard (invScaledVec ε θ) z) ∂μStd(d)) θ := by
  rcases hcf_bdd with ⟨B, hB⟩; rw [funext (perturbedMultiplicativePushforward_def ε c f)]
  exact hasFDerivAt_integral_multPerturb_stdGaussian hε hcf_meas hB hθ

/-- Jacobian $J_\theta \mathbb{E}[(c \circ f)(\theta \odot e^{\varepsilon Z -
\varepsilon^2 \mathbf{1}/2})]$ for arbitrary $c : \mathbb{R}^d \to \mathbb{R}^m$ and
$\mathcal{V}$-valued $f$. -/
theorem hasFDerivAt_perturbedMultiplicativePushforward {d m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} (c : Euc(d) → Euc(m)) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f)
    (hfV : ∀ u, f u ∈ V) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) :
    HasFDerivAt (perturbedMultiplicativePushforward ε c f)
      (∫ z, InnerProductSpace.rankOne ℝ (c (f (multPerturb ε θ z)))
        (hadamard (invScaledVec ε θ) z) ∂μStd(d)) θ :=
  hasFDerivAt_perturbedMultiplicativePushforward_of_bounded hε
    (measurable_comp_of_mem_finset hf_meas hfV c) (norm_comp_le_of_mem_finset hfV c) hθ

/-- Explicit Fréchet derivative of `perturbedMultiplicativePushforward`. -/
theorem fderiv_perturbedMultiplicativePushforward {d m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} (c : Euc(d) → Euc(m)) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f)
    (hfV : ∀ u, f u ∈ V) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) :
    fderiv ℝ (perturbedMultiplicativePushforward ε c f) θ =
      ∫ z, InnerProductSpace.rankOne ℝ (c (f (multPerturb ε θ z)))
        (hadamard (invScaledVec ε θ) z) ∂μStd(d) :=
  (hasFDerivAt_perturbedMultiplicativePushforward hε c hf_meas hfV hθ).fderiv

/-- Right-diagonal factorization of $J_\theta \mathbb{E}[(c \circ f)(\theta \odot
e^{\varepsilon Z - \varepsilon^2 \mathbf{1}/2})]$ as right composition with
$\mathrm{diag}((\varepsilon \theta)^{-1})$. -/
theorem fderiv_perturbedMultiplicativePushforward_eq_comp_diagCLM {d m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} (c : Euc(d) → Euc(m)) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f)
    (hfV : ∀ u, f u ∈ V) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) :
    fderiv ℝ (perturbedMultiplicativePushforward ε c f) θ =
      (∫ z, InnerProductSpace.rankOne ℝ (c (f (multPerturb ε θ z))) z ∂μStd(d)).comp
        (Optimization.diagCLM (invScaledVec ε θ).ofLp) := by
  rcases norm_comp_le_of_mem_finset hfV c with ⟨B, hB⟩
  rw [fderiv_perturbedMultiplicativePushforward hε c hf_meas hfV hθ]
  exact integral_rankOne_hadamard_invScaledVec_eq ε
    (measurable_comp_of_mem_finset hf_meas hfV c) hB θ

/-- Jacobian $\sum_{v \in \mathcal{V}} c(v) \nabla_\theta \widehat{p}(v \mid \theta)^\top$ of
a differentiable vector-valued pushforward layer. -/
theorem hasFDerivAt_probPushforward {d m : ℕ} (V : Finset Euc(d)) (p : Euc(d) → Euc(d) → ℝ)
    (gp : Euc(d) → Euc(d)) (c : Euc(d) → Euc(m)) (θ : Euc(d))
    (hp : ∀ v ∈ V, HasGradientAt (p v) (gp v) θ) :
    HasFDerivAt (probPushforward V p c)
      (∑ v ∈ V, InnerProductSpace.rankOne ℝ (c v) (gp v)) θ := by
  unfold probPushforward
  refine HasFDerivAt.fun_sum fun v hv ↦ ?_
  refine ((hasGradientAt_iff_hasFDerivAt.mp (hp v hv)).smul_const (c v)).congr_fderiv ?_
  ext x j; simp

/-- Explicit Fréchet derivative of `probPushforward`. -/
theorem fderiv_probPushforward {d m : ℕ} (V : Finset Euc(d)) (p : Euc(d) → Euc(d) → ℝ)
    (gp : Euc(d) → Euc(d)) (c : Euc(d) → Euc(m)) (θ : Euc(d))
    (hp : ∀ v ∈ V, HasGradientAt (p v) (gp v) θ) :
    fderiv ℝ (probPushforward V p c) θ = ∑ v ∈ V, InnerProductSpace.rankOne ℝ (c v) (gp v) :=
  (hasFDerivAt_probPushforward V p gp c θ hp).fderiv

/-- Sparse regret gradient reduction (eq. `(1000)`): when vertex probability gradients vanish
outside an active support `S ⊆ V`, $\nabla_\theta \mathcal{R}_{\widehat{p}}(\theta)$ sums solely
over `S`. -/
theorem hasGradientAt_expectedRegret_of_support {d : ℕ} {V S : Finset Euc(d)} (hSV : S ⊆ V)
    (p : Euc(d) → Euc(d) → ℝ) (gp : Euc(d) → Euc(d)) (c : Euc(d) → ℝ) (θ : Euc(d))
    (hp : ∀ v ∈ V, HasGradientAt (p v) (gp v) θ)
    (hzero : ∀ v ∈ V, v ∉ S → gp v = 0) :
    HasGradientAt (expectedRegret V p c) (∑ v ∈ S, c v • gp v) θ := by
  refine HasFDerivAt.congr_fderiv (hasGradientAt_expectedRegret V p gp c θ hp)
    (congrArg (InnerProductSpace.toDual ℝ Euc(d)) ?_)
  refine (Finset.sum_subset hSV fun v hv hvn ↦ ?_).symm
  rw [hzero v hv hvn, smul_zero]

/-- Sparse Frank–Wolfe regret gradient (eq. `(1000)`): for `frankWolfeWeightsParam`, the regret
gradient sums over `V ∩ frankWolfeSupport v₀ atoms k` of size $\le k + 1$. -/
theorem hasGradientAt_expectedRegret_frankWolfeWeightsParam {d : ℕ} (V : Finset Euc(d))
    (v₀ : Euc(d)) (atoms : ℕ → Euc(d)) {γ : ℕ → Euc(d) → ℝ} {gγ : ℕ → Euc(d) → Euc(d)}
    {k : ℕ} (c : Euc(d) → ℝ) {θ : Euc(d)} (hγ : ∀ t < k, HasGradientAt (γ t) (gγ t θ) θ) :
    HasGradientAt (expectedRegret V (frankWolfeWeightsParam v₀ atoms γ k) c)
      (∑ v ∈ V ∩ frankWolfeSupport v₀ atoms k,
        c v • frankWolfeWeightsGrad v₀ atoms γ gγ k v θ) θ ∧
      (V ∩ frankWolfeSupport v₀ atoms k).card ≤ k + 1 := by
  refine ⟨hasGradientAt_expectedRegret_of_support Finset.inter_subset_left
    (frankWolfeWeightsParam v₀ atoms γ k) (fun v ↦ frankWolfeWeightsGrad v₀ atoms γ gγ k v θ)
    c θ (fun v _ ↦ hasGradientAt_frankWolfeWeightsParam v₀ atoms hγ v) (fun v hv hvn ↦ ?_),
    (Finset.card_le_card Finset.inter_subset_right).trans
      (card_frankWolfeSupport_le v₀ atoms k)⟩
  exact frankWolfeWeightsGrad_eq_zero_of_notMem_support v₀ atoms γ gγ k
    (fun hmem ↦ hvn (Finset.mem_inter.mpr ⟨hv, hmem⟩)) θ

/-- Local active-face specialization of eq. `(1000)` for any regret weight family agreeing near
$\theta$ with `frankWolfeWeightsParam`. -/
theorem hasGradientAt_expectedRegret_of_eventuallyEq_frankWolfe {d : ℕ} {V : Finset Euc(d)}
    {p : Euc(d) → Euc(d) → ℝ} (v₀ : Euc(d)) (atoms : ℕ → Euc(d)) {γ : ℕ → Euc(d) → ℝ}
    {gγ : ℕ → Euc(d) → Euc(d)} {k : ℕ} (c : Euc(d) → ℝ) {θ : Euc(d)}
    (hγ : ∀ t < k, HasGradientAt (γ t) (gγ t θ) θ)
    (heq : ∀ v ∈ V, p v =ᶠ[𝓝 θ] frankWolfeWeightsParam v₀ atoms γ k v) :
    HasGradientAt (expectedRegret V p c)
      (∑ v ∈ V ∩ frankWolfeSupport v₀ atoms k,
        c v • frankWolfeWeightsGrad v₀ atoms γ gγ k v θ) θ := by
  have hmain := (hasGradientAt_expectedRegret_frankWolfeWeightsParam V v₀ atoms c hγ).1
  refine hmain.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ θ' in 𝓝 θ, ∀ v ∈ V, p v θ' = frankWolfeWeightsParam v₀ atoms γ k v θ' :=
    (Filter.eventually_all_finset V).mpr heq
  exact hev.mono fun θ' hθ' ↦ Finset.sum_congr rfl fun v hv ↦ by simp [hθ' v hv]

/-- Sparse vector pushforward Jacobian reduction (eq. `(1012)`): when vertex probability
gradients vanish outside `S ⊆ V`, the pushforward Jacobian sums solely over `S`. -/
theorem hasFDerivAt_probPushforward_of_support {d m : ℕ} {V S : Finset Euc(d)} (hSV : S ⊆ V)
    (p : Euc(d) → Euc(d) → ℝ) (gp : Euc(d) → Euc(d)) (c : Euc(d) → Euc(m)) (θ : Euc(d))
    (hp : ∀ v ∈ V, HasGradientAt (p v) (gp v) θ)
    (hzero : ∀ v ∈ V, v ∉ S → gp v = 0) :
    HasFDerivAt (probPushforward V p c)
      (∑ v ∈ S, InnerProductSpace.rankOne ℝ (c v) (gp v)) θ := by
  refine (hasFDerivAt_probPushforward V p gp c θ hp).congr_fderiv ?_
  refine (Finset.sum_subset hSV fun v hv hvn ↦ ?_).symm
  rw [hzero v hv hvn, map_zero]

/-- Sparse Frank–Wolfe vector pushforward Jacobian (eq. `(1012)`): for `frankWolfeWeightsParam`,
the pushforward Jacobian sums over `V ∩ frankWolfeSupport v₀ atoms k` of size $\le k + 1$. -/
theorem hasFDerivAt_probPushforward_frankWolfeWeightsParam {d m : ℕ} (V : Finset Euc(d))
    (v₀ : Euc(d)) (atoms : ℕ → Euc(d)) {γ : ℕ → Euc(d) → ℝ} {gγ : ℕ → Euc(d) → Euc(d)}
    {k : ℕ} (c : Euc(d) → Euc(m)) {θ : Euc(d)}
    (hγ : ∀ t < k, HasGradientAt (γ t) (gγ t θ) θ) :
    HasFDerivAt (probPushforward V (frankWolfeWeightsParam v₀ atoms γ k) c)
      (∑ v ∈ V ∩ frankWolfeSupport v₀ atoms k,
        InnerProductSpace.rankOne ℝ (c v) (frankWolfeWeightsGrad v₀ atoms γ gγ k v θ)) θ ∧
      (V ∩ frankWolfeSupport v₀ atoms k).card ≤ k + 1 := by
  refine ⟨hasFDerivAt_probPushforward_of_support Finset.inter_subset_left
    (frankWolfeWeightsParam v₀ atoms γ k) (fun v ↦ frankWolfeWeightsGrad v₀ atoms γ gγ k v θ)
    c θ (fun v _ ↦ hasGradientAt_frankWolfeWeightsParam v₀ atoms hγ v) (fun v hv hvn ↦ ?_),
    (Finset.card_le_card Finset.inter_subset_right).trans
      (card_frankWolfeSupport_le v₀ atoms k)⟩
  exact frankWolfeWeightsGrad_eq_zero_of_notMem_support v₀ atoms γ gγ k
    (fun hmem ↦ hvn (Finset.mem_inter.mpr ⟨hv, hmem⟩)) θ

/-- Local active-face specialization of eq. `(1012)` for any pushforward weight family agreeing
near $\theta$ with `frankWolfeWeightsParam`. -/
theorem hasFDerivAt_probPushforward_of_eventuallyEq_frankWolfe {d m : ℕ} {V : Finset Euc(d)}
    {p : Euc(d) → Euc(d) → ℝ} (v₀ : Euc(d)) (atoms : ℕ → Euc(d)) {γ : ℕ → Euc(d) → ℝ}
    {gγ : ℕ → Euc(d) → Euc(d)} {k : ℕ} (c : Euc(d) → Euc(m)) {θ : Euc(d)}
    (hγ : ∀ t < k, HasGradientAt (γ t) (gγ t θ) θ)
    (heq : ∀ v ∈ V, p v =ᶠ[𝓝 θ] frankWolfeWeightsParam v₀ atoms γ k v) :
    HasFDerivAt (probPushforward V p c)
      (∑ v ∈ V ∩ frankWolfeSupport v₀ atoms k,
        InnerProductSpace.rankOne ℝ (c v) (frankWolfeWeightsGrad v₀ atoms γ gγ k v θ)) θ := by
  have hmain := (hasFDerivAt_probPushforward_frankWolfeWeightsParam V v₀ atoms c hγ).1
  refine hmain.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ θ' in 𝓝 θ, ∀ v ∈ V, p v θ' = frankWolfeWeightsParam v₀ atoms γ k v θ' :=
    (Filter.eventually_all_finset V).mpr heq
  exact hev.mono fun θ' hθ' ↦
    Finset.sum_congr rfl fun v hv ↦ by simp [hθ' v hv]

/-- Joint non-vacuity witness on $\mathcal{V} = \{\mathrm{e}_0, \mathrm{e}_1\} \subset
\mathbb{R}^2$ verifying all Section 4 expected regret bridges, affine coincidence, strict Jensen
inequality for $c(v) = \lVert v \rVert^2$, regret gradients with baseline subtraction, and
vector-valued pushforward Jacobians under positive $\theta$. -/
theorem experience_learning_joint_witness :
    let e₀ : Euc(2) := toLp 2 ![1, 0]
    let e₁ : Euc(2) := toLp 2 ![0, 1]
    let V : Finset Euc(2) := {e₀, e₁}
    ∃ (hV : V.Nonempty), let f := canonicalMaxOracle V hV
      let θ : Euc(2) := toLp 2 ![1, 1]
      let cLin : Euc(2) →ₗ[ℝ] ℝ := (innerSL ℝ (toLp 2 ![1, 2] : Euc(2))).toLinearMap
      let cQuad : Euc(2) → ℝ := fun v ↦ ‖v‖ ^ 2
      let cVec : Euc(2) → Euc(1) := fun v ↦ toLp 2 ![v 0 + 2 * v 1]
      IsMaxOracle V f ∧ Measurable f ∧ (∀ i, 0 < θ i) ∧
      perturbedAdditiveRegret 1 cLin f θ =
        cLin (probLayerExpectation V (perturbedAdditiveProb 1 f) θ) ∧
      cQuad (probLayerExpectation V (perturbedAdditiveProb 1 f) θ) ≤
        perturbedAdditiveRegret 1 cQuad f θ ∧
      HasGradientAt (perturbedAdditiveRegret 1 cQuad f)
        (gradient (perturbedAdditiveRegret 1 cQuad f) θ) θ ∧
      gradient (perturbedAdditiveRegret 1 cQuad f) θ =
        (1 : ℝ)⁻¹ • ∫ z, (cQuad (f (θ + (1 : ℝ) • z)) - cQuad (f θ)) • z ∂μStd(2) ∧
      HasGradientAt (perturbedMultiplicativeRegret 1 cQuad f)
        (gradient (perturbedMultiplicativeRegret 1 cQuad f) θ) θ ∧
      HasFDerivAt (perturbedAdditivePushforward 1 cVec f)
        (fderiv ℝ (perturbedAdditivePushforward 1 cVec f) θ) θ ∧
      HasFDerivAt (perturbedMultiplicativePushforward 1 cVec f)
        (fderiv ℝ (perturbedMultiplicativePushforward 1 cVec f) θ) θ := by
  intro e₀ e₁ V
  have hV : V.Nonempty := ⟨e₀, by simp [V]⟩
  refine ⟨hV, ?_⟩
  set f := canonicalMaxOracle V hV
  let θ : Euc(2) := toLp 2 ![1, 1]
  let cLin : Euc(2) →ₗ[ℝ] ℝ := (innerSL ℝ (toLp 2 ![1, 2] : Euc(2))).toLinearMap
  let cQuad : Euc(2) → ℝ := fun v ↦ ‖v‖ ^ 2
  let cVec : Euc(2) → Euc(1) := fun v ↦ toLp 2 ![v 0 + 2 * v 1]
  have hf := isMaxOracle_canonicalMaxOracle V hV
  have hfm := measurable_canonicalMaxOracle V hV
  have hfV : ∀ u, f u ∈ V := fun u ↦ ((isMaxOracle_iff V f).mp hf u).1
  have hθ : ∀ i : Fin 2, 0 < θ i := fun i ↦ by fin_cases i <;> norm_num [θ]
  have hθ_ne : ∀ i : Fin 2, θ i ≠ 0 := fun i ↦ (hθ i).ne'
  have hcQuad : ConvexOn ℝ (convexHull ℝ (V : Set Euc(2))) cQuad := by
    refine ⟨convex_convexHull ℝ _, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp [cQuad]
    have htri := norm_add_le (a • x) (b • y)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at htri
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
          = a * 1 * ‖x‖ ^ 2 + b * 1 * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 := by ring
        _ = a * (a + b) * ‖x‖ ^ 2 + b * (a + b) * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
            rw [hab]
        _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖), hsq, hid]
  have hAddGrad := hasGradientAt_perturbedAdditiveRegret zero_lt_one cQuad hfm hfV θ
  have hMulGrad := hasGradientAt_perturbedMultiplicativeRegret zero_lt_one cQuad hfm hfV hθ_ne
  have hAddFD := hasFDerivAt_perturbedAdditivePushforward zero_lt_one cVec hfm hfV θ
  have hMulFD := hasFDerivAt_perturbedMultiplicativePushforward zero_lt_one cVec hfm hfV hθ_ne
  refine ⟨hf, hfm, hθ, ?_, ?_, hAddGrad.gradient ▸ hAddGrad,
    gradient_perturbedAdditiveRegret_sub_baseline zero_lt_one cQuad hfm hfV θ,
    hMulGrad.gradient ▸ hMulGrad, hAddFD.fderiv ▸ hAddFD, hMulFD.fderiv ▸ hMulFD⟩
  · rw [perturbedAdditiveRegret_eq_expectedRegret 1 cLin hfm hfV θ]
    exact expectedRegret_eq_eval_probLayerExpectation_of_linear cLin
      (isSimplexWeightOn_perturbedAdditiveProb 1 hfm hfV θ)
  · rw [perturbedAdditiveRegret_eq_expectedRegret 1 cQuad hfm hfV θ]
    exact eval_probLayerExpectation_le_expectedRegret hcQuad
      (isSimplexWeightOn_perturbedAdditiveProb 1 hfm hfV θ)

end Papers.arxiv_2207_13513
