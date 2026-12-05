module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.Assumptions

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.PopulationSampling.Finite

/-!
# Sample, Empirical, and Bootstrap Deviation Moment Bounds

This module formalizes the integrability criteria and moment bounds for population deviations
$\mathbf{x} - \mathbf{x}^*$, sample-average deviations $\bar{\mathbf{x}} - \mathbf{x}^*$,
empirical centered observations $\mathbf{x}_i - \bar{\mathbf{x}}$, and bootstrap resampled
deviations $\tilde{\mathbf{x}} - \bar{\mathbf{x}}$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.HasFiniteMomentsUpTo8.integrable_norm_sub_pow`,
  `Papers.arxiv_2208_07996.HasFiniteMomentsUpTo8.integrable_id`,
  `Papers.arxiv_2208_07996.HasFiniteMomentsUpTo8.integrable_norm_sub_xStar_pow`,
  `Papers.arxiv_2208_07996.HasFiniteMomentsUpTo8.integrable_eval_norm_sub_xStar_pow`,
  `Papers.arxiv_2208_07996.HasFiniteMomentsUpTo8.integrable_of_bound_sum_norm_sub_xStar_pow`,
  `Papers.arxiv_2208_07996.HasFiniteMomentsAllOrders.integrable_norm_sub_pow`,
  `Papers.arxiv_2208_07996.HasFiniteMomentsAllOrders.integrable_id`,
  `Papers.arxiv_2208_07996.HasFiniteMomentsAllOrders.integrable_norm_sub_xStar_pow`,
  `Papers.arxiv_2208_07996.HasFiniteMomentsAllOrders.integrable_eval_norm_sub_xStar_pow`:
  integrability and polynomial-domination criteria (with
  `HasFiniteMomentsAllOrders.integrable_of_bound_sum_norm_sub_xStar_pow`) under `sampleLaw μ n`.
- `Papers.arxiv_2208_07996.sampleMean_pow_two_mul_le`,
  `Papers.arxiv_2208_07996.bootstrapSingleExpect_abs_mean_pow_two_mul_le`,
  `Papers.arxiv_2208_07996.sampleMean_abs_pow_bound`,
  `Papers.arxiv_2208_07996.sampleMean_abs_pow_two_mul_bound`:
  quantitative and asymptotic $O(n^{-l/2})$ moment bounds for averages of independent centered
  random variables and conditional bootstrap resample averages.
- `Papers.arxiv_2208_07996.moments_bound_upTo8`,
  `Papers.arxiv_2208_07996.moments_bound_allOrders`:
  moment bounds $\mathbb{E}\|\mathbf{x} - \mathbf{x}^*\|^k = O(1)$,
  $\mathbb{E}\|\mathbf{x}_i - \bar{\mathbf{x}}\|^k = O(1)$, and
  $\mathbb{E}\|\bar{\mathbf{x}} - \mathbf{x}^*\|^k = O(n^{-k/2})$ up to order $8$ and for all
  orders.
- `Papers.arxiv_2208_07996.bootstrap_diff_moments_bound_upTo8`,
  `Papers.arxiv_2208_07996.bootstrap_diff_moments_bound_allOrders`:
  joint sampling-and-bootstrap moment bounds
  $\mathbb{E}\|\tilde{\mathbf{x}} - \bar{\mathbf{x}}\|^k = O(n^{-k/2})$ up to order $8$ and for
  all orders.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{lm:moments1}` (§6.3, Lemma 5): `sampleMean_pow_two_mul_le`,
  `bootstrapSingleExpect_abs_mean_pow_two_mul_le`, `sampleMean_abs_pow_bound`,
  `sampleMean_abs_pow_two_mul_bound`.
- `\label{lm:moments2}` (§6.3, Lemma 6): `moments_bound_upTo8`.
- `\label{lm:moments3}` (§6.3, Lemma 7): `bootstrap_diff_moments_bound_upTo8`.
- `\label{lm:moments2_2}` (§7.3, Lemma 8): `moments_bound_allOrders`.
- `\label{lm:moments3_2}` (§7.3, Lemma 9): `bootstrap_diff_moments_bound_allOrders`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Elementary Algebraic and Euclidean Norm Inequalities -/

private lemma integrable_add_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma add_pow_le_two_pow_mul_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ (2 : ℝ) ^ k * (a ^ k + b ^ k) := by
  have hab : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ k ≤ (2 * max a b) ^ k := pow_le_pow_left₀ (by linarith) hab k
  have h2 : (max a b) ^ k ≤ a ^ k + b ^ k := by
    rcases le_total a b with hle | hle
    · rw [max_eq_right hle]; linarith [pow_nonneg ha k]
    · rw [max_eq_left hle]; linarith [pow_nonneg hb k]
  rw [mul_pow] at h1; exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

private lemma pow_le_one_add_pow_of_le {u : ℝ} (hu : 0 ≤ u) {j m : ℕ} (hjm : j ≤ m) :
    u ^ j ≤ 1 + u ^ m := by
  rcases le_total u 1 with h1 | h1
  · have hj := pow_le_pow_left₀ hu h1 j; rw [one_pow] at hj; linarith [pow_nonneg hu m]
  · linarith [pow_le_pow_right₀ h1 hjm]

private lemma finset_sum_pow_le_card_pow_mul_sum_pow {ι : Type*} (s : Finset ι)
    {u : ι → ℝ} (hu : ∀ i ∈ s, 0 ≤ u i) {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ s, u i) ^ k ≤ (s.card : ℝ) ^ k * ∑ i ∈ s, (u i) ^ k := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [zero_pow (by omega : k ≠ 0)]
  · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image u hs
    have hsum_le : ∑ i ∈ s, u i ≤ (s.card : ℝ) * u i₀ := by
      calc ∑ i ∈ s, u i ≤ ∑ _i ∈ s, u i₀ := Finset.sum_le_sum fun i hi ↦ hmax i hi
        _ = (s.card : ℝ) * u i₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hpow_le := pow_le_pow_left₀ (Finset.sum_nonneg hu) hsum_le k
    have hsingle := Finset.single_le_sum (fun i hi ↦ pow_nonneg (hu i hi) k) hi₀
    rw [mul_pow] at hpow_le
    exact hpow_le.trans (mul_le_mul_of_nonneg_left hsingle (by positivity))

private lemma rpow_div_two_mul_pow_le_one_add {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y)
    {l k : ℕ} (hl : l ≤ 2 * k) :
    a ^ ((l : ℝ) / 2) * y ^ l ≤ 1 + a ^ k * y ^ (2 * k) := by
  have hle := pow_le_one_add_pow_of_le (mul_nonneg (Real.sqrt_nonneg a) hy) hl
  have h1 : (Real.sqrt a) ^ l = a ^ ((l : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha, one_div_mul_eq_div]
  have h2 : (Real.sqrt a) ^ (2 * k) = a ^ k := by rw [pow_mul, Real.sq_sqrt ha]
  rw [mul_pow, mul_pow, h1, h2] at hle; exact hle

private lemma le_mul_of_forall_pos_le_mul_add {A B M : ℝ} (hB : 0 ≤ B)
    (h : ∀ ε : ℝ, 0 < ε → A ≤ B * (M + ε)) : A ≤ B * M := by
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  have hB1 : 0 < B + 1 := by linarith
  have hε : 0 < δ / (B + 1) := div_pos hδ hB1
  have hlt : B * (δ / (B + 1)) < (B + 1) * (δ / (B + 1)) :=
    mul_lt_mul_of_pos_right (by linarith) hε
  rw [mul_div_cancel₀ _ hB1.ne'] at hlt; linarith [h (δ / (B + 1)) hε]

private lemma abs_coord_le_norm {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    |w a| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w a

private lemma norm_le_sum_abs_coord {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    ‖w‖ ≤ ∑ a : Fin d, |w a| := by
  conv_lhs => rw [eq_sum_stdBasis w]
  refine (norm_sum_le Finset.univ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ ↦ ?_))
  rw [norm_smul, norm_stdBasis, mul_one, Real.norm_eq_abs]

private lemma norm_pow_le_card_pow_mul_sum_abs_coord_pow {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) :
    ‖w‖ ^ k ≤ (d : ℝ) ^ k * ∑ a : Fin d, |w a| ^ k := by
  calc ‖w‖ ^ k ≤ (∑ a : Fin d, |w a|) ^ k :=
        pow_le_pow_left₀ (norm_nonneg w) (norm_le_sum_abs_coord w) k
    _ ≤ ((Finset.univ : Finset (Fin d)).card : ℝ) ^ k * ∑ a : Fin d, |w a| ^ k :=
        finset_sum_pow_le_card_pow_mul_sum_pow Finset.univ (fun a _ ↦ abs_nonneg (w a)) hk
    _ = (d : ℝ) ^ k * ∑ a : Fin d, |w a| ^ k := by rw [Finset.card_univ, Fintype.card_fin]

private lemma integrable_comp_eval_pi {ι α E : Type*} [Fintype ι] [MeasurableSpace α]
    [NormedAddCommGroup E] {ν : Measure α} [IsProbabilityMeasure ν] {f : α → E}
    (hf : Integrable f ν) (i : ι) :
    Integrable (fun z : ι → α ↦ f (z i)) (Measure.pi fun _ : ι ↦ ν) := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ ν) i
  have hmap : Integrable f ((Measure.pi fun _ : ι ↦ ν).map (Function.eval i)) := by
    rwa [hmp.map_eq]
  exact (integrable_map_measure hmap.1 hmp.measurable.aemeasurable).mp hmap

private lemma integral_comp_eval_pi {ι α E : Type*} [Fintype ι] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure α} [IsProbabilityMeasure ν]
    {f : α → E} (hf : AEStronglyMeasurable f ν) (i : ι) :
    ∫ z : ι → α, f (z i) ∂(Measure.pi fun _ : ι ↦ ν) = ∫ u : α, f u ∂ν := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ ν) i
  have hmap : AEStronglyMeasurable f ((Measure.pi fun _ : ι ↦ ν).map (Function.eval i)) := by
    rwa [hmp.map_eq]
  rw [← integral_map hmp.measurable.aemeasurable hmap, hmp.map_eq]

/-! ### Section 2: Integrability and Moment Helpers on `sampleLaw μ n` -/

private lemma integrable_norm_sub_pow_of_integrable {d k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hk : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ k) μ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - x₀‖ ^ k) μ := by
  refine ((hk.add (integrable_const (‖x₀‖ ^ k))).const_mul ((2 : ℝ) ^ k)).mono'
    ((continuous_id.sub continuous_const).norm.pow k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z x₀) k).trans
    (add_pow_le_two_pow_mul_add_pow (norm_nonneg z) (norm_nonneg x₀) k)

private lemma integrable_norm_sub_xStar_pow_of_le {d m k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_m : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - xStar μ‖ ^ m) μ) (hk : k ≤ m) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - xStar μ‖ ^ k) μ := by
  refine ((integrable_const (1 : ℝ)).add hμ_m).mono'
    ((continuous_id.sub continuous_const).norm.pow k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  exact pow_le_one_add_pow_of_le (norm_nonneg _) hk

/-- Under `HasFiniteMomentsUpTo8 μ`, any shifted norm power `z ↦ ‖z - x₀‖ ^ k` with $k \le 8$ is
integrable under a probability measure $\mu$. -/
theorem HasFiniteMomentsUpTo8.integrable_norm_sub_pow {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (x₀ : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ 8) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - x₀‖ ^ k) μ :=
  integrable_norm_sub_pow_of_integrable ((hasFiniteMomentsUpTo8_iff μ).mp hμ k hk) x₀

/-- Under `HasFiniteMomentsUpTo8 μ`, the identity map on $\mathbb{R}^d$ is integrable under
$\mu$. -/
theorem HasFiniteMomentsUpTo8.integrable_id {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : HasFiniteMomentsUpTo8 μ) :
    Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ := by
  have h1 := (hasFiniteMomentsUpTo8_iff μ).mp hμ 1 (by omega)
  simp only [pow_one] at h1
  exact (integrable_norm_iff continuous_id.aestronglyMeasurable).mp h1

/-- Under `HasFiniteMomentsUpTo8 μ`, the centered moment integrand `z ↦ ‖z - xStar μ‖ ^ k` is
integrable under $\mu$ for all $k \le 8$. -/
theorem HasFiniteMomentsUpTo8.integrable_norm_sub_xStar_pow {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {k : ℕ} (hk : k ≤ 8) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - xStar μ‖ ^ k) μ :=
  hμ.integrable_norm_sub_pow (xStar μ) hk

/-- Under `HasFiniteMomentsUpTo8 μ`, the $i$-th sample centered norm power
`x ↦ ‖x i - xStar μ‖ ^ k` is integrable under `sampleLaw μ n` for all $k \le 8$. -/
theorem HasFiniteMomentsUpTo8.integrable_eval_norm_sub_xStar_pow {d n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (i : Fin n) {k : ℕ} (hk : k ≤ 8) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖x i - xStar μ‖ ^ k)
      (sampleLaw μ n) := by
  rw [sampleLaw_def]; exact integrable_comp_eval_pi (hμ.integrable_norm_sub_xStar_pow hk) i

/-- Under `HasFiniteMomentsUpTo8 μ`, any almost-everywhere strongly measurable function on
$(\mathbb{R}^d)^n$ dominated by $C_0 + C_1 \sum_{i=1}^n \|\mathbf{x}_i - \mathbf{x}^*\|^k$ with
$k \le 8$ is integrable under `sampleLaw μ n`. -/
theorem HasFiniteMomentsUpTo8.integrable_of_bound_sum_norm_sub_xStar_pow {d n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {Φ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hΦ_meas : AEStronglyMeasurable Φ (sampleLaw μ n)) {C₀ C₁ : ℝ} {k : ℕ} (hk : k ≤ 8)
    (hΦ_bound : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      |Φ x| ≤ C₀ + C₁ * ∑ i : Fin n, ‖x i - xStar μ‖ ^ k) :
    Integrable Φ (sampleLaw μ n) := by
  refine ((integrable_const C₀).add
    ((integrable_finsetSum Finset.univ fun i _ ↦
      hμ.integrable_eval_norm_sub_xStar_pow i hk).const_mul C₁)).mono' hΦ_meas
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; exact hΦ_bound x

/-- Under `HasFiniteMomentsAllOrders μ`, any shifted norm power `z ↦ ‖z - x₀‖ ^ k` is integrable
under a probability measure $\mu$ for every $k : \mathbb{N}$. -/
theorem HasFiniteMomentsAllOrders.integrable_norm_sub_pow {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsAllOrders μ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - x₀‖ ^ k) μ :=
  integrable_norm_sub_pow_of_integrable ((hasFiniteMomentsAllOrders_iff μ).mp hμ k) x₀

/-- Under `HasFiniteMomentsAllOrders μ`, the identity map on $\mathbb{R}^d$ is integrable under
$\mu$. -/
theorem HasFiniteMomentsAllOrders.integrable_id {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : HasFiniteMomentsAllOrders μ) :
    Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ :=
  hμ.hasFiniteMomentsUpTo8.integrable_id

/-- Under `HasFiniteMomentsAllOrders μ`, the centered moment integrand `z ↦ ‖z - xStar μ‖ ^ k` is
integrable under $\mu$ for every $k : \mathbb{N}$. -/
theorem HasFiniteMomentsAllOrders.integrable_norm_sub_xStar_pow {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsAllOrders μ) (k : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - xStar μ‖ ^ k) μ :=
  hμ.integrable_norm_sub_pow (xStar μ) k

/-- Under `HasFiniteMomentsAllOrders μ`, the $i$-th sample centered norm power
`x ↦ ‖x i - xStar μ‖ ^ k` is integrable under `sampleLaw μ n` for every $k : \mathbb{N}$. -/
theorem HasFiniteMomentsAllOrders.integrable_eval_norm_sub_xStar_pow {d n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsAllOrders μ) (i : Fin n) (k : ℕ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖x i - xStar μ‖ ^ k)
      (sampleLaw μ n) := by
  rw [sampleLaw_def]; exact integrable_comp_eval_pi (hμ.integrable_norm_sub_xStar_pow k) i

/-- Under `HasFiniteMomentsAllOrders μ`, any almost-everywhere strongly measurable function on
$(\mathbb{R}^d)^n$ dominated by $C_0 + C_1 \sum_{i=1}^n \|\mathbf{x}_i - \mathbf{x}^*\|^k$ is
integrable under `sampleLaw μ n`. -/
theorem HasFiniteMomentsAllOrders.integrable_of_bound_sum_norm_sub_xStar_pow {d n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsAllOrders μ) {Φ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hΦ_meas : AEStronglyMeasurable Φ (sampleLaw μ n)) {C₀ C₁ : ℝ} (k : ℕ)
    (hΦ_bound : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      |Φ x| ≤ C₀ + C₁ * ∑ i : Fin n, ‖x i - xStar μ‖ ^ k) :
    Integrable Φ (sampleLaw μ n) := by
  refine ((integrable_const C₀).add
    ((integrable_finsetSum Finset.univ fun i _ ↦
      hμ.integrable_eval_norm_sub_xStar_pow i k).const_mul C₁)).mono' hΦ_meas
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; exact hΦ_bound x

/-! ### Section 3: Centered i.i.d. Sample-Mean Moment Bounds -/

/-- Recursive universal constant $C_k \ge 0$ governing the $2k$-th moment bound for sums and
averages of independent centered random variables. -/
def sampleMeanMomentConst : ℕ → ℝ
  | 0 => 1
  | k + 1 => (2 : ℝ) ^ (2 * k + 3) * (1 + sampleMeanMomentConst k)

/-- Base value `sampleMeanMomentConst 0 = 1`. -/
@[simp]
theorem sampleMeanMomentConst_zero : sampleMeanMomentConst 0 = 1 :=
  by rfl

/-- Step recurrence for `sampleMeanMomentConst`. -/
@[simp]
theorem sampleMeanMomentConst_succ (k : ℕ) :
    sampleMeanMomentConst (k + 1) = (2 : ℝ) ^ (2 * k + 3) * (1 + sampleMeanMomentConst k) :=
  by rfl

/-- Nonnegativity of `sampleMeanMomentConst k` for every $k : \mathbb{N}$. -/
theorem sampleMeanMomentConst_nonneg (k : ℕ) : 0 ≤ sampleMeanMomentConst k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [sampleMeanMomentConst_succ]; positivity

private lemma integrable_abs_pow_of_le {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {ϕ : α → ℝ} (hϕ : Continuous ϕ) {m : ℕ} (hint : Integrable (fun u : α ↦ |ϕ u| ^ m) ν)
    {j : ℕ} (hj : j ≤ m) : Integrable (fun u : α ↦ |ϕ u| ^ j) ν := by
  refine ((integrable_const (1 : ℝ)).add hint).mono' (hϕ.abs.pow j).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) j)]
  exact pow_le_one_add_pow_of_le (abs_nonneg (ϕ u)) hj

private lemma continuous_finsetSum_comp {α : Type*} [TopologicalSpace α] {n : ℕ}
    {ϕ : α → ℝ} (hϕ : Continuous ϕ) (s : Finset (Fin n)) :
    Continuous (fun z : Fin n → α ↦ ∑ i ∈ s, ϕ (z i)) := by fun_prop

private lemma integrable_finsetSum_abs_pow_pi {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] {n : ℕ}
    {ν : Measure α} [IsProbabilityMeasure ν] {ϕ : α → ℝ} (hϕ : Continuous ϕ) {m : ℕ}
    (hint : Integrable (fun u : α ↦ |ϕ u| ^ m) ν) (s : Finset (Fin n)) {j : ℕ} (hj : j ≤ m) :
    Integrable (fun z : Fin n → α ↦ |∑ i ∈ s, ϕ (z i)| ^ j)
      (Measure.pi fun _ : Fin n ↦ ν) := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp
  · have hcoord : ∀ i : Fin n,
        Integrable (fun z : Fin n → α ↦ |ϕ (z i)| ^ j) (Measure.pi fun _ : Fin n ↦ ν) :=
      fun i ↦ integrable_comp_eval_pi (integrable_abs_pow_of_le hϕ hint hj) i
    refine ((integrable_finsetSum s fun i _ ↦ hcoord i).const_mul ((s.card : ℝ) ^ j)).mono'
      (((continuous_finsetSum_comp hϕ s).abs).pow j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) j)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) j).trans
      (finset_sum_pow_le_card_pow_mul_sum_pow s (fun i _ ↦ abs_nonneg _) hjpos)

private lemma integrable_finsetSum_pow_pi {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] {n : ℕ}
    {ν : Measure α} [IsProbabilityMeasure ν] {ϕ : α → ℝ} (hϕ : Continuous ϕ) {m : ℕ}
    (hint : Integrable (fun u : α ↦ |ϕ u| ^ m) ν) (s : Finset (Fin n)) {j : ℕ} (hj : j ≤ m) :
    Integrable (fun z : Fin n → α ↦ (∑ i ∈ s, ϕ (z i)) ^ j)
      (Measure.pi fun _ : Fin n ↦ ν) := by
  refine (integrable_finsetSum_abs_pow_pi hϕ hint s hj).mono'
    ((continuous_finsetSum_comp hϕ s).pow j).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]

private lemma integral_finsetSum_pow_two_mul_le_of_all_le_two {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] (k : ℕ) {n : ℕ}
    {ν : Measure α} [IsProbabilityMeasure ν] {ϕ : α → ℝ} (hϕ : Continuous ϕ)
    (hmean : ∫ u : α, ϕ u ∂ν = 0) (hint : ∀ j ≤ 2 * k, Integrable (fun u : α ↦ |ϕ u| ^ j) ν)
    (hbound : ∀ j ≤ 2 * k, ∫ u : α, |ϕ u| ^ j ∂ν ≤ 2) (s : Finset (Fin n)) :
    ∫ z : Fin n → α, (∑ i ∈ s, ϕ (z i)) ^ (2 * k) ∂(Measure.pi fun _ : Fin n ↦ ν) ≤
      sampleMeanMomentConst k * (s.card : ℝ) ^ k := by
  induction k generalizing s with
  | zero => simp
  | succ k ihk =>
    classical
    let π : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ ν
    have ihk_all : ∀ s' : Finset (Fin n),
        ∫ z : Fin n → α, (∑ i ∈ s', ϕ (z i)) ^ (2 * k) ∂π ≤
          sampleMeanMomentConst k * (s'.card : ℝ) ^ k :=
      fun s' ↦ ihk (fun j hj ↦ hint j (by omega)) (fun j hj ↦ hbound j (by omega)) s'
    have htop_int : Integrable (fun u : α ↦ |ϕ u| ^ (2 * (k + 1))) ν :=
      hint (2 * (k + 1)) le_rfl
    induction s using Finset.induction_on with
    | empty => simp [show 2 * (k + 1) ≠ 0 by omega]
    | @insert a s ha ihs =>
      let m : ℕ := 2 * (k + 1)
      have hm_eq : m = 2 * k + 2 := rfl
      have hhiid : iIndepFun (fun i (z : Fin n → α) ↦ ϕ (z i)) π :=
        iIndepFun_pi (X := fun _ (u : α) ↦ ϕ u) (fun _ ↦ hϕ.measurable.aemeasurable)
      have hind_base :
          IndepFun (fun z : Fin n → α ↦ ∑ i ∈ s, ϕ (z i)) (fun z : Fin n → α ↦ ϕ (z a)) π := by
        have hsum_fn : (∑ i ∈ s, fun z : Fin n → α ↦ ϕ (z i)) =
            fun z : Fin n → α ↦ ∑ i ∈ s, ϕ (z i) := by funext z; simp
        rw [← hsum_fn]
        exact hhiid.indepFun_finsetSum_of_notMem
          (fun i ↦ (hϕ.comp (continuous_apply i)).measurable) ha
      have hind_pow : ∀ j : ℕ,
          IndepFun (fun z : Fin n → α ↦ (ϕ (z a)) ^ j)
            (fun z : Fin n → α ↦ (∑ i ∈ s, ϕ (z i)) ^ (m - j)) π := fun j ↦
        (hind_base.symm).comp (continuous_pow j).measurable (continuous_pow (m - j)).measurable
      have hcoord_int : ∀ j ≤ m, Integrable (fun z : Fin n → α ↦ (ϕ (z a)) ^ j) π := fun j hj ↦ by
        simpa only [Finset.sum_singleton] using integrable_finsetSum_pow_pi hϕ htop_int {a} hj
      have hsum_int : ∀ j ≤ m, Integrable (fun z : Fin n → α ↦ (∑ i ∈ s, ϕ (z i)) ^ j) π :=
        fun j hj ↦ integrable_finsetSum_pow_pi hϕ htop_int s hj
      have hterm_int : ∀ j ∈ Finset.range (m + 1),
          Integrable (fun z : Fin n → α ↦
            (ϕ (z a)) ^ j * (∑ i ∈ s, ϕ (z i)) ^ (m - j) * (m.choose j : ℝ)) π := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact ((hind_pow j).integrable_mul (hcoord_int j hjm)
          (hsum_int (m - j) (Nat.sub_le m j))).mul_const (m.choose j : ℝ)
      have hterm_eq : ∀ j : ℕ,
          ∫ z : Fin n → α,
              (ϕ (z a)) ^ j * (∑ i ∈ s, ϕ (z i)) ^ (m - j) * (m.choose j : ℝ) ∂π =
            (∫ z : Fin n → α, (ϕ (z a)) ^ j ∂π) *
              (∫ z : Fin n → α, (∑ i ∈ s, ϕ (z i)) ^ (m - j) ∂π) * (m.choose j : ℝ) := by
        intro j; rw [integral_mul_const]; congr 1
        exact (hind_pow j).integral_fun_mul_eq_mul_integral
          (((hϕ.comp (continuous_apply a)).pow j).aestronglyMeasurable)
          (((continuous_finsetSum_comp hϕ s).pow (m - j)).aestronglyMeasurable)
      have hexp : (fun z : Fin n → α ↦ (∑ i ∈ insert a s, ϕ (z i)) ^ m) =
          fun z : Fin n → α ↦ ∑ j ∈ Finset.range (m + 1),
            (ϕ (z a)) ^ j * (∑ i ∈ s, ϕ (z i)) ^ (m - j) * (m.choose j : ℝ) := by
        funext z; rw [Finset.sum_insert ha, add_pow]
      change ∫ z : Fin n → α, (∑ i ∈ insert a s, ϕ (z i)) ^ m ∂π ≤ _
      rw [hexp, integral_finsetSum (Finset.range (m + 1)) hterm_int]
      simp_rw [hterm_eq]
      rw [show m + 1 = (2 * k + 1) + 1 + 1 by omega,
        Finset.sum_range_succ', Finset.sum_range_succ']
      have hj0 : (∫ z : Fin n → α, (ϕ (z a)) ^ 0 ∂π) *
          (∫ z : Fin n → α, (∑ i ∈ s, ϕ (z i)) ^ (m - 0) ∂π) * (m.choose 0 : ℝ) =
          ∫ z : Fin n → α, (∑ i ∈ s, ϕ (z i)) ^ m ∂π := by simp [π]
      have hmean_a : ∫ z : Fin n → α, ϕ (z a) ∂π = 0 := by
        rw [integral_comp_eval_pi hϕ.aestronglyMeasurable a, hmean]
      have hj1 : (∫ z : Fin n → α, (ϕ (z a)) ^ (0 + 1) ∂π) *
          (∫ z : Fin n → α, (∑ i ∈ s, ϕ (z i)) ^ (m - (0 + 1)) ∂π) *
          (m.choose (0 + 1) : ℝ) = 0 := by simp [hmean_a]
      rw [hj0, hj1, add_zero]
      have hrest_bound : ∀ i ∈ Finset.range (2 * k + 1),
          (∫ z : Fin n → α, (ϕ (z a)) ^ (i + 1 + 1) ∂π) *
            (∫ z : Fin n → α, (∑ l ∈ s, ϕ (z l)) ^ (m - (i + 1 + 1)) ∂π) *
            (m.choose (i + 1 + 1) : ℝ) ≤
          2 * (1 + sampleMeanMomentConst k) * ((s.card : ℝ) + 1) ^ k *
            (m.choose (i + 2) : ℝ) := by
        intro i hi
        have him : i + 2 ≤ m := by have := Finset.mem_range.mp hi; omega
        have hsub_le : m - (i + 2) ≤ 2 * k := by omega
        have hphi_le : |∫ z : Fin n → α, (ϕ (z a)) ^ (i + 2) ∂π| ≤ 2 := by
          calc |∫ z : Fin n → α, (ϕ (z a)) ^ (i + 2) ∂π|
              ≤ ∫ z : Fin n → α, |(ϕ (z a)) ^ (i + 2)| ∂π := abs_integral_le_integral_abs
            _ = ∫ z : Fin n → α, |ϕ (z a)| ^ (i + 2) ∂π := by simp_rw [abs_pow]
            _ = ∫ u : α, |ϕ u| ^ (i + 2) ∂ν :=
                integral_comp_eval_pi (hϕ.abs.pow (i + 2)).aestronglyMeasurable a
            _ ≤ 2 := hbound (i + 2) him
        have hS_le : |∫ z : Fin n → α, (∑ l ∈ s, ϕ (z l)) ^ (m - (i + 2)) ∂π| ≤
            (1 + sampleMeanMomentConst k) * ((s.card : ℝ) + 1) ^ k := by
          have h1 : |∫ z : Fin n → α, (∑ l ∈ s, ϕ (z l)) ^ (m - (i + 2)) ∂π| ≤
              ∫ z : Fin n → α, |∑ l ∈ s, ϕ (z l)| ^ (m - (i + 2)) ∂π := by
            simpa only [abs_pow] using (abs_integral_le_integral_abs
              (f := fun z : Fin n → α ↦ (∑ l ∈ s, ϕ (z l)) ^ (m - (i + 2))) (μ := π))
          have h2 : ∫ z : Fin n → α, |∑ l ∈ s, ϕ (z l)| ^ (m - (i + 2)) ∂π ≤
              ∫ z : Fin n → α, (1 + (∑ l ∈ s, ϕ (z l)) ^ (2 * k)) ∂π := by
            refine integral_mono (integrable_finsetSum_abs_pow_pi hϕ htop_int s (by omega))
              (integrable_add_fn (integrable_const (1 : ℝ))
                (integrable_finsetSum_pow_pi hϕ htop_int s (by omega))) fun z ↦ ?_
            have hpow_even : |∑ l ∈ s, ϕ (z l)| ^ (2 * k) = (∑ l ∈ s, ϕ (z l)) ^ (2 * k) := by
              rw [pow_mul, pow_mul, sq_abs]
            rw [← hpow_even]; exact pow_le_one_add_pow_of_le (abs_nonneg _) hsub_le
          have h3 : ∫ z : Fin n → α, (1 + (∑ l ∈ s, ϕ (z l)) ^ (2 * k)) ∂π ≤
              1 + sampleMeanMomentConst k * (s.card : ℝ) ^ k := by
            rw [integral_add (integrable_const (1 : ℝ))
              (integrable_finsetSum_pow_pi hϕ htop_int s (by omega)),
              integral_const, probReal_univ, one_smul]
            linarith [ihk_all s]
          have hcard0 : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg (α := ℝ) s.card
          have hcard1 : (1 : ℝ) ≤ ((s.card : ℝ) + 1) ^ k :=
            one_le_pow₀ (by linarith : (1 : ℝ) ≤ (s.card : ℝ) + 1)
          have hcard2 : (s.card : ℝ) ^ k ≤ ((s.card : ℝ) + 1) ^ k :=
            pow_le_pow_left₀ hcard0 (by linarith) k
          have hC0 : 0 ≤ sampleMeanMomentConst k := sampleMeanMomentConst_nonneg k
          have h13 := (h1.trans h2).trans h3
          nlinarith
        have hprod_le :
            (∫ z : Fin n → α, (ϕ (z a)) ^ (i + 2) ∂π) *
              (∫ z : Fin n → α, (∑ l ∈ s, ϕ (z l)) ^ (m - (i + 2)) ∂π) ≤
            2 * ((1 + sampleMeanMomentConst k) * ((s.card : ℝ) + 1) ^ k) := by
          have habs_le := mul_le_mul hphi_le hS_le (abs_nonneg _) (by positivity)
          rw [← abs_mul] at habs_le; exact (le_abs_self _).trans habs_le
        simpa only [Nat.add_assoc, mul_assoc] using
          mul_le_mul_of_nonneg_right hprod_le (Nat.cast_nonneg (m.choose (i + 2)))
      have hchoose_sum : ∑ i ∈ Finset.range (2 * k + 1), (m.choose (i + 2) : ℝ) ≤
          (2 : ℝ) ^ (2 * k + 2) := by
        have hfull : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) = (2 : ℝ) ^ (2 * k + 2) := by
          rw [← Nat.cast_sum, Nat.sum_range_choose m, Nat.cast_pow, Nat.cast_ofNat, hm_eq]
        rw [show m + 1 = (2 * k + 1) + 1 + 1 by omega,
          Finset.sum_range_succ', Finset.sum_range_succ'] at hfull
        have h0 : (0 : ℝ) ≤ (m.choose 0 : ℝ) + (m.choose 1 : ℝ) := by positivity
        linarith
      have hsum_rest :
          ∑ i ∈ Finset.range (2 * k + 1),
            (∫ z : Fin n → α, (ϕ (z a)) ^ (i + 1 + 1) ∂π) *
              (∫ z : Fin n → α, (∑ l ∈ s, ϕ (z l)) ^ (m - (i + 1 + 1)) ∂π) *
              (m.choose (i + 1 + 1) : ℝ) ≤
          sampleMeanMomentConst (k + 1) * ((s.card : ℝ) + 1) ^ k := by
        calc ∑ i ∈ Finset.range (2 * k + 1),
              (∫ z : Fin n → α, (ϕ (z a)) ^ (i + 1 + 1) ∂π) *
                (∫ z : Fin n → α, (∑ l ∈ s, ϕ (z l)) ^ (m - (i + 1 + 1)) ∂π) *
                (m.choose (i + 1 + 1) : ℝ)
            ≤ ∑ i ∈ Finset.range (2 * k + 1),
                2 * (1 + sampleMeanMomentConst k) * ((s.card : ℝ) + 1) ^ k *
                  (m.choose (i + 2) : ℝ) := Finset.sum_le_sum hrest_bound
          _ = 2 * (1 + sampleMeanMomentConst k) * ((s.card : ℝ) + 1) ^ k *
                ∑ i ∈ Finset.range (2 * k + 1), (m.choose (i + 2) : ℝ) := by
              rw [← Finset.mul_sum]
          _ ≤ 2 * (1 + sampleMeanMomentConst k) * ((s.card : ℝ) + 1) ^ k *
                (2 : ℝ) ^ (2 * k + 2) := by
              refine mul_le_mul_of_nonneg_left hchoose_sum ?_
              have := sampleMeanMomentConst_nonneg k; positivity
          _ = sampleMeanMomentConst (k + 1) * ((s.card : ℝ) + 1) ^ k := by
              simp only [sampleMeanMomentConst_succ, pow_succ]; ring
      have hcard_insert : ((insert a s).card : ℝ) = (s.card : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      have hih_mono :
          sampleMeanMomentConst (k + 1) * (s.card : ℝ) ^ (k + 1) ≤
            sampleMeanMomentConst (k + 1) * (s.card : ℝ) * ((s.card : ℝ) + 1) ^ k := by
        rw [pow_succ', ← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg s.card) (by linarith) k)
          (mul_nonneg (sampleMeanMomentConst_nonneg (k + 1)) (Nat.cast_nonneg s.card))
      have hihs : ∫ z : Fin n → α, (∑ i ∈ s, ϕ (z i)) ^ m ∂π ≤
          sampleMeanMomentConst (k + 1) * (s.card : ℝ) ^ (k + 1) := ihs
      rw [hcard_insert, pow_succ']; linarith [hihs, hsum_rest, hih_mono]

private lemma integral_abs_mean_pow_two_mul_pi_le {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] (k : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {ν : Measure α} [IsProbabilityMeasure ν] {ϕ : α → ℝ} (hϕ : Continuous ϕ)
    (hmean : ∫ u : α, ϕ u ∂ν = 0) (hint : Integrable (fun u : α ↦ |ϕ u| ^ (2 * k)) ν) :
    ∫ z : Fin n → α,
        |(n : ℝ)⁻¹ * ∑ i : Fin n, ϕ (z i)| ^ (2 * k) ∂(Measure.pi fun _ : Fin n ↦ ν) ≤
      sampleMeanMomentConst k * (∫ u : α, |ϕ u| ^ (2 * k) ∂ν) / (n : ℝ) ^ k := by
  let π : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ ν
  let M : ℝ := ∫ u : α, |ϕ u| ^ (2 * k) ∂ν
  have hM0 : 0 ≤ M := integral_nonneg fun u ↦ pow_nonneg (abs_nonneg _) (2 * k)
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · have hsum_le : ∫ z : Fin n → α, (∑ i : Fin n, ϕ (z i)) ^ (2 * k) ∂π ≤
        sampleMeanMomentConst k * (n : ℝ) ^ k * M := by
      refine le_mul_of_forall_pos_le_mul_add
        (mul_nonneg (sampleMeanMomentConst_nonneg k) (by positivity)) fun ε hε ↦ ?_
      have hMε_pos : 0 < M + ε := by linarith
      let σ : ℝ := (M + ε) ^ (((2 * k : ℕ) : ℝ)⁻¹)
      have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hMε_pos _
      have hσ_pow : σ ^ (2 * k) = M + ε := by
        dsimp [σ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hMε_pos.le,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
      let ψ : α → ℝ := fun u ↦ σ⁻¹ * ϕ u
      have hψ_cont : Continuous ψ := continuous_const.mul hϕ
      have hψ_mean : ∫ u : α, ψ u ∂ν = 0 := by dsimp [ψ]; rw [integral_const_mul, hmean, mul_zero]
      have hψ_pow_eq : (fun u : α ↦ |ψ u| ^ (2 * k)) =
          fun u : α ↦ (M + ε)⁻¹ * |ϕ u| ^ (2 * k) := by
        funext u; dsimp [ψ]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hσ_pos), mul_pow, inv_pow, hσ_pow]
      have hψ_top_int : Integrable (fun u : α ↦ |ψ u| ^ (2 * k)) ν := by
        rw [hψ_pow_eq]; exact hint.const_mul (M + ε)⁻¹
      have hψ_top_le : ∫ u : α, |ψ u| ^ (2 * k) ∂ν ≤ 1 := by
        rw [hψ_pow_eq, integral_const_mul]
        change (M + ε)⁻¹ * M ≤ 1; rw [inv_mul_le_iff₀ hMε_pos, mul_one]; linarith
      have hψ_int_all : ∀ j ≤ 2 * k, Integrable (fun u : α ↦ |ψ u| ^ j) ν :=
        fun j hj ↦ integrable_abs_pow_of_le hψ_cont hψ_top_int hj
      have hψ_bound_all : ∀ j ≤ 2 * k, ∫ u : α, |ψ u| ^ j ∂ν ≤ 2 := by
        intro j hj
        have hle := integral_mono (hψ_int_all j hj)
          (integrable_add_fn (integrable_const (1 : ℝ)) hψ_top_int)
          fun u ↦ pow_le_one_add_pow_of_le (abs_nonneg _) hj
        rw [integral_add (integrable_const (1 : ℝ)) hψ_top_int, integral_const,
          probReal_univ, one_smul] at hle
        linarith
      have hmain := integral_finsetSum_pow_two_mul_le_of_all_le_two k hψ_cont hψ_mean
        hψ_int_all hψ_bound_all (Finset.univ : Finset (Fin n))
      rw [Finset.card_univ, Fintype.card_fin] at hmain
      have hpull : (fun z : Fin n → α ↦ (∑ i : Fin n, ψ (z i)) ^ (2 * k)) =
          fun z : Fin n → α ↦ (M + ε)⁻¹ * (∑ i : Fin n, ϕ (z i)) ^ (2 * k) := by
        funext z; dsimp [ψ]; rw [← Finset.mul_sum, mul_pow, inv_pow, hσ_pow]
      rw [hpull, integral_const_mul, inv_mul_le_iff₀ hMε_pos, mul_comm (M + ε)] at hmain
      exact hmain
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ k := by positivity
    have hpull_n : (fun z : Fin n → α ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, ϕ (z i)| ^ (2 * k)) =
        fun z : Fin n → α ↦
          ((n : ℝ) ^ k * (n : ℝ) ^ k)⁻¹ * (∑ i : Fin n, ϕ (z i)) ^ (2 * k) := by
      funext z
      have hpow_even : |∑ i : Fin n, ϕ (z i)| ^ (2 * k) = (∑ i : Fin n, ϕ (z i)) ^ (2 * k) := by
        rw [pow_mul, pow_mul, sq_abs]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ)⁻¹), mul_pow, hpow_even, inv_pow,
        two_mul, pow_add]
    change ∫ z : Fin n → α, |(n : ℝ)⁻¹ * ∑ i : Fin n, ϕ (z i)| ^ (2 * k) ∂π ≤
      sampleMeanMomentConst k * M / (n : ℝ) ^ k
    rw [hpull_n, integral_const_mul]
    calc ((n : ℝ) ^ k * (n : ℝ) ^ k)⁻¹ * ∫ z : Fin n → α, (∑ i : Fin n, ϕ (z i)) ^ (2 * k) ∂π
        ≤ ((n : ℝ) ^ k * (n : ℝ) ^ k)⁻¹ * (sampleMeanMomentConst k * (n : ℝ) ^ k * M) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = sampleMeanMomentConst k * M / (n : ℝ) ^ k := by field_simp [hn_pos.ne']

/-- Quantitative centered sample-mean $2k$-th moment bound: for every $k : \mathbb{N}$, there
exists a universal constant $C_k \ge 0$ depending only on $k$ such that for any probability
measure $\nu$ on $\mathbb{R}$ with zero mean and finite $2k$-th moment and all $n \ge 1$, the
$2k$-th moment of the sample mean $\frac{1}{n} \sum_{i=1}^n z_i$ is at most
$C_k (\int |u|^{2k}\,\mathrm{d}\nu) / n^k$. -/
theorem sampleMean_pow_two_mul_le (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ), 1 ≤ n →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        ∫ z : ℝ, z ∂ν = 0 →
        Integrable (fun z : ℝ ↦ |z| ^ (2 * k)) ν →
        ∫ z : Fin n → ℝ,
            |(n : ℝ)⁻¹ * ∑ i : Fin n, z i| ^ (2 * k) ∂(Measure.pi fun _ : Fin n ↦ ν) ≤
          C * (∫ u : ℝ, |u| ^ (2 * k) ∂ν) / (n : ℝ) ^ k :=
  ⟨sampleMeanMomentConst k, sampleMeanMomentConst_nonneg k, fun _ hn _ _ hmean hint ↦
    integral_abs_mean_pow_two_mul_pi_le k hn continuous_id hmean hint⟩

/-- Quantitative $2k$-th moment bound for a uniform $m$-draw average from any centered nonempty
finite population $v : \kappa \to \mathbb{R}$ with $\sum_{i \in \kappa} v_i = 0$. -/
theorem finite_unif_abs_mean_pow_two_mul_le_const {κ : Type*} [Fintype κ] [Nonempty κ]
    (k : ℕ) {m : ℕ} (hm : 1 ≤ m) (v : κ → ℝ) (hv : ∑ i : κ, v i = 0) :
    (Fintype.card (Fin m → κ) : ℝ)⁻¹ *
        ∑ k₀ : Fin m → κ, |(m : ℝ)⁻¹ * ∑ j : Fin m, v (k₀ j)| ^ (2 * k) ≤
      sampleMeanMomentConst k / (m : ℝ) ^ k *
        ((Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, |v i| ^ (2 * k)) := by
  let ν : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype v : Measure ℝ)
  have hκ_ne : Fintype.card κ ≠ 0 := Fintype.card_ne_zero
  have hν_int : Integrable (fun u : ℝ ↦ |u| ^ (2 * k)) ν := by
    dsimp [ν]
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, integrable_finsetSum_measure]
    intro i _
    exact (integrable_dirac' (continuous_abs.pow (2 * k)).stronglyMeasurable
      (by simp)).smul_measure (by simp [hκ_ne])
  have hν_mean : ∫ u : ℝ, u ∂ν = 0 := by
    dsimp [ν]
    have h := TauCeti.Probability.integral_empiricalMeasureOfFintype (x := v) (f := fun u : ℝ ↦ u)
      continuous_id'.stronglyMeasurable
    rw [h, smul_eq_mul, hv, mul_zero]
  have hν_moment :
      ∫ u : ℝ, |u| ^ (2 * k) ∂ν = (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, |v i| ^ (2 * k) := by
    dsimp [ν]
    have h := TauCeti.Probability.integral_empiricalMeasureOfFintype (x := v)
      (f := fun u : ℝ ↦ |u| ^ (2 * k)) (continuous_abs.pow (2 * k)).stronglyMeasurable
    rw [h, smul_eq_mul]
  let Φ : (Fin m → ℝ) → ℝ := fun z ↦ |(m : ℝ)⁻¹ * ∑ j : Fin m, z j| ^ (2 * k)
  have hΦ_cont : Continuous Φ := by dsimp [Φ]; fun_prop
  have hbridge : ∫ z : Fin m → ℝ, Φ z ∂(Measure.pi fun _ : Fin m ↦ ν) =
      (Fintype.card (Fin m → κ) : ℝ)⁻¹ * ∑ k₀ : Fin m → κ, Φ (fun j ↦ v (k₀ j)) := by
    let : MeasurableSpace κ := ⊤
    have : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
    have hsel : Measurable (fun k₀ : Fin m → κ ↦ fun j : Fin m ↦ v (k₀ j)) :=
      measurable_of_finite _
    rw [show (Measure.pi fun _ : Fin m ↦ ν) =
          (ProbabilityMeasure.pi fun _ : Fin m ↦
            TauCeti.Probability.empiricalMeasureOfFintype v).toMeasure from
          (ProbabilityMeasure.toMeasure_pi _).symm,
      TauCeti.Probability.pi_empiricalMeasureOfFintype_eq_map_uniformOn,
      integral_map hsel.aemeasurable hΦ_cont.stronglyMeasurable.aestronglyMeasurable,
      TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
  have hbound :=
    integral_abs_mean_pow_two_mul_pi_le k hm (ϕ := fun u : ℝ ↦ u) continuous_id' hν_mean hν_int
  change ∫ z : Fin m → ℝ, Φ z ∂(Measure.pi fun _ : Fin m ↦ ν) ≤
    sampleMeanMomentConst k * (∫ u : ℝ, |u| ^ (2 * k) ∂ν) / (m : ℝ) ^ k at hbound
  rw [hbridge, hν_moment] at hbound
  exact hbound.trans (le_of_eq (by ring))

/-- Explicit-constant conditional bootstrap $2k$-th moment bound for a centered finite population
$v : \mathrm{Fin}\,n \to \mathbb{R}$ with $\sum_{i=1}^n v_i = 0$ under resamples of size
$m \ge 1$. -/
theorem bootstrapSingleExpect_abs_mean_pow_two_mul_le_const (k : ℕ) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (v : Fin n → ℝ) (hv : ∑ i : Fin n, v i = 0) :
    bootstrapSingleExpect (fun k₀ : Fin m → Fin n ↦
        |(m : ℝ)⁻¹ * ∑ j : Fin m, v (k₀ j)| ^ (2 * k)) ≤
      sampleMeanMomentConst k / (m : ℝ) ^ k * ((n : ℝ)⁻¹ * ∑ i : Fin n, |v i| ^ (2 * k)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa only [bootstrapSingleExpect_def, Fintype.card_fin] using
    finite_unif_abs_mean_pow_two_mul_le_const k hm v hv

/-- Quantitative conditional bootstrap $2k$-th moment bound for a centered finite population
$v : \mathrm{Fin}\,n \to \mathbb{R}$ with $\sum_{i=1}^n v_i = 0$ under resamples of size
$m \ge 1$. -/
theorem bootstrapSingleExpect_abs_mean_pow_two_mul_le (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m →
      ∀ (v : Fin n → ℝ), ∑ i : Fin n, v i = 0 →
        bootstrapSingleExpect (fun k₀ : Fin m → Fin n ↦
          |(m : ℝ)⁻¹ * ∑ j : Fin m, v (k₀ j)| ^ (2 * k)) ≤
          C / (m : ℝ) ^ k * ((n : ℝ)⁻¹ * ∑ i : Fin n, |v i| ^ (2 * k)) :=
  ⟨sampleMeanMomentConst k, sampleMeanMomentConst_nonneg k,
    fun hn hm v hv ↦ bootstrapSingleExpect_abs_mean_pow_two_mul_le_const k hn hm v hv⟩

/-- Centered i.i.d. sample-mean moment bound for general exponent $1 \le l \le 2k$: if $\nu$ is a
probability distribution on $\mathbb{R}$ with zero mean and finite $2k$-th moment, then there
exists a constant $C \ge 0$ independent of $n$ such that
$\mathbb{E}|\bar{X}|^l \le C / n^{l/2}$ for all $n \ge 1$. -/
theorem sampleMean_abs_pow_bound {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ 2 * k)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hmean : ∫ z : ℝ, z ∂ν = 0)
    (hint : Integrable (fun z : ℝ ↦ |z| ^ (2 * k)) ν) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ), 1 ≤ n →
      ∫ z : Fin n → ℝ,
          |(n : ℝ)⁻¹ * ∑ i : Fin n, z i| ^ l ∂(Measure.pi fun _ : Fin n ↦ ν) ≤
        C / (n : ℝ) ^ ((l : ℝ) / 2) := by
  let C : ℝ := 1 + sampleMeanMomentConst k * ∫ u : ℝ, |u| ^ (2 * k) ∂ν
  have hM0 : 0 ≤ ∫ u : ℝ, |u| ^ (2 * k) ∂ν :=
    integral_nonneg fun u ↦ pow_nonneg (abs_nonneg u) (2 * k)
  have hC0 : 0 ≤ C := by dsimp [C]; have := sampleMeanMomentConst_nonneg k; positivity
  refine ⟨C, hC0, fun n hn ↦ ?_⟩
  let π : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((l : ℝ) / 2) := Real.rpow_pos_of_pos hn0 _
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  have hint_pow : ∀ {j : ℕ}, j ≤ 2 * k →
      Integrable (fun z : Fin n → ℝ ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, z i| ^ j) π := by
    intro j hj
    have hsum := integrable_finsetSum_abs_pow_pi continuous_id hint (Finset.univ : Finset (Fin n))
      hj
    have heq : (fun z : Fin n → ℝ ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, z i| ^ j) =
        fun z : Fin n → ℝ ↦ ((n : ℝ)⁻¹) ^ j * |∑ i : Fin n, z i| ^ j := by
      funext z; rw [abs_mul, abs_of_pos (inv_pos.mpr hn0), mul_pow]
    rw [heq]; exact hsum.const_mul _
  have hint_le := integral_mono ((hint_pow hlk).const_mul ((n : ℝ) ^ ((l : ℝ) / 2)))
    (integrable_add_fn (integrable_const (1 : ℝ)) ((hint_pow le_rfl).const_mul ((n : ℝ) ^ k)))
    fun z ↦ rpow_div_two_mul_pow_le_one_add hn0.le (abs_nonneg _) hlk
  rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) ((hint_pow le_rfl).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hint_le
  have h2k_bound := integral_abs_mean_pow_two_mul_pi_le k hn continuous_id hmean hint
  have hmul_2k : (n : ℝ) ^ k *
      ∫ z : Fin n → ℝ, |(n : ℝ)⁻¹ * ∑ i : Fin n, z i| ^ (2 * k) ∂π ≤
      sampleMeanMomentConst k * ∫ u : ℝ, |u| ^ (2 * k) ∂ν := by
    rw [mul_comm, ← le_div_iff₀ hpow_pos]; exact h2k_bound
  rw [le_div_iff₀ hrpow_pos, mul_comm]; dsimp [C]; linarith [hl_pos]

/-- Even-exponent specialization of `sampleMean_abs_pow_bound` for $l = 2m \le 2k$ with integer
denominator $(n : \mathbb{R})^m$. -/
theorem sampleMean_abs_pow_two_mul_bound {k m : ℕ} (hm : m ≤ k)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hmean : ∫ z : ℝ, z ∂ν = 0)
    (hint : Integrable (fun z : ℝ ↦ |z| ^ (2 * k)) ν) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ), 1 ≤ n →
      ∫ z : Fin n → ℝ,
          |(n : ℝ)⁻¹ * ∑ i : Fin n, z i| ^ (2 * m) ∂(Measure.pi fun _ : Fin n ↦ ν) ≤
        C / (n : ℝ) ^ m := by
  have hint_2m := integrable_abs_pow_of_le continuous_id hint (by omega : 2 * m ≤ 2 * k)
  have hM0 : 0 ≤ ∫ u : ℝ, |u| ^ (2 * m) ∂ν :=
    integral_nonneg fun u ↦ pow_nonneg (abs_nonneg u) (2 * m)
  exact ⟨sampleMeanMomentConst m * ∫ u : ℝ, |u| ^ (2 * m) ∂ν,
    mul_nonneg (sampleMeanMomentConst_nonneg m) hM0,
    fun _ hn ↦ integral_abs_mean_pow_two_mul_pi_le m hn continuous_id hmean hint_2m⟩

/-! ### Section 4: Vector Moment Bounds for Population and Sample Averages -/

/-- Pointwise bound on $\|\bar{\mathbf{x}} - \mathbf{x}^*\|$ in terms of $\|\mathbf{x}^*\|$ and
$\sum_{i=1}^n \|\mathbf{x}_i - \mathbf{x}^*\|$, valid for all $n \ge 0$. -/
theorem norm_sampleAvg_sub_xStar_le_sum {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ‖sampleAvg x - xStar μ‖ ≤ ‖xStar μ‖ + ∑ i : Fin n, ‖x i - xStar μ‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp [sampleAvg_def]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hnpos)
    have hsub : sampleAvg x - xStar μ = (n : ℝ)⁻¹ • ∑ i : Fin n, (x i - xStar μ) := by
      rw [sampleAvg_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
        inv_mul_cancel₀ hn0, one_smul]
    have hle : ‖sampleAvg x - xStar μ‖ ≤ ∑ i : Fin n, ‖x i - xStar μ‖ := by
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul hn1 (norm_sum_le Finset.univ _) (norm_nonneg _) zero_le_one).trans
        (le_of_eq (one_mul _))
    linarith [norm_nonneg (xStar μ)]

/-- Pointwise bound on $\|\tilde{\mathbf{x}} - \bar{\mathbf{x}}\|$ in terms of $\|\mathbf{x}^*\|$
and $\sum_{i=1}^n \|\mathbf{x}_i - \mathbf{x}^*\|$, valid for all $n \ge 0$. -/
theorem norm_bootstrapMean_sub_sampleAvg_le_sum {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (k₀ : Fin n → Fin n) :
    ‖bootstrapMean x k₀ - sampleAvg x‖ ≤ 2 * ‖xStar μ‖ + 2 * ∑ i : Fin n, ‖x i - xStar μ‖ := by
  have hbm : ‖bootstrapMean x k₀ - xStar μ‖ ≤ ‖xStar μ‖ + ∑ i : Fin n, ‖x i - xStar μ‖ := by
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp [bootstrapMean_def]
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub : bootstrapMean x k₀ - xStar μ =
          (n : ℝ)⁻¹ • ∑ j : Fin n, (x (k₀ j) - xStar μ) := by
        rw [bootstrapMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
          inv_mul_cancel₀ hn0, one_smul]
      have heach : ∀ j : Fin n, ‖x (k₀ j) - xStar μ‖ ≤ ∑ i : Fin n, ‖x i - xStar μ‖ := fun j ↦
        Finset.single_le_sum (fun i _ ↦ norm_nonneg (x i - xStar μ)) (Finset.mem_univ (k₀ j))
      have hle : ‖bootstrapMean x k₀ - xStar μ‖ ≤ ∑ i : Fin n, ‖x i - xStar μ‖ := by
        rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
        calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, (x (k₀ j) - xStar μ)‖
            ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, ∑ i : Fin n, ‖x i - xStar μ‖ :=
              mul_le_mul_of_nonneg_left ((norm_sum_le Finset.univ _).trans
                (Finset.sum_le_sum fun j _ ↦ heach j)) (by positivity)
          _ = ∑ i : Fin n, ‖x i - xStar μ‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                inv_mul_cancel_left₀ hn0]
      linarith [norm_nonneg (xStar μ)]
  have htri : ‖bootstrapMean x k₀ - sampleAvg x‖ ≤
      ‖bootstrapMean x k₀ - xStar μ‖ + ‖sampleAvg x - xStar μ‖ := by
    simpa only [sub_sub_sub_cancel_right] using
      norm_sub_le (bootstrapMean x k₀ - xStar μ) (sampleAvg x - xStar μ)
  linarith [norm_sampleAvg_sub_xStar_le_sum μ x]

/-- Polynomial-growth integrability criterion under `sampleLaw μ n`: if $\mu$ has finite centered
$m$-th moment and $|\Phi(\mathbf{x})| \le (A + B \sum_{i=1}^n \|\mathbf{x}_i - \mathbf{x}^*\|)^k$
for a continuous $\Phi$ with $k \le m$, then $\Phi$ is integrable under `sampleLaw μ n`. -/
theorem integrable_of_le_const_add_sum_norm {d n m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_m : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - xStar μ‖ ^ m) μ)
    {Φ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ} (hΦ : Continuous Φ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {k : ℕ} (hk : k ≤ m)
    (hbound : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      |Φ x| ≤ (A + B * ∑ i : Fin n, ‖x i - xStar μ‖) ^ k) :
    Integrable Φ (sampleLaw μ n) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · refine (integrable_const (1 : ℝ)).mono' hΦ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; simpa only [pow_zero] using hbound x
  · have hμ_k := integrable_norm_sub_xStar_pow_of_le hμ_m hk
    have heval_k : ∀ i : Fin n,
        Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖x i - xStar μ‖ ^ k)
          (sampleLaw μ n) := fun i ↦ by rw [sampleLaw_def]; exact integrable_comp_eval_pi hμ_k i
    refine (integrable_add_fn (integrable_const ((2 : ℝ) ^ k * A ^ k))
      ((integrable_finsetSum Finset.univ fun i _ ↦ heval_k i).const_mul
        ((2 : ℝ) ^ k * B ^ k * (n : ℝ) ^ k))).mono' hΦ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    have hsum0 : 0 ≤ ∑ i : Fin n, ‖x i - xStar μ‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    have hsum_pow : (∑ i : Fin n, ‖x i - xStar μ‖) ^ k ≤
        (n : ℝ) ^ k * ∑ i : Fin n, ‖x i - xStar μ‖ ^ k := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        finset_sum_pow_le_card_pow_mul_sum_pow Finset.univ
          (fun i _ ↦ norm_nonneg (x i - xStar μ)) hkpos
    have h1 := (hbound x).trans (add_pow_le_two_pow_mul_add_pow hA (mul_nonneg hB hsum0) k)
    rw [mul_pow] at h1
    have : 0 ≤ (2 : ℝ) ^ k * B ^ k := by positivity
    nlinarith

/-- If $\mu$ has finite centered $m$-th moment and $k \le m$, then
`x ↦ ‖sampleAvg x - xStar μ‖ ^ k` is integrable under `sampleLaw μ n`. -/
theorem integrable_norm_sampleAvg_sub_xStar_pow {d n m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_m : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - xStar μ‖ ^ m) μ)
    {k : ℕ} (hk : k ≤ m) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖sampleAvg x - xStar μ‖ ^ k)
      (sampleLaw μ n) := by
  refine integrable_of_le_const_add_sum_norm hμ_m
    ((continuous_sampleAvg.sub continuous_const).norm.pow k)
    (norm_nonneg (xStar μ)) zero_le_one hk fun x ↦ ?_
  rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) k), one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sampleAvg_sub_xStar_le_sum μ x) k

/-- If $\mu$ has finite centered $m$-th moment and $k \le m$, then
`x ↦ ‖x i - sampleAvg x‖ ^ k` is integrable under `sampleLaw μ n` for every
$i \in \mathrm{Fin}\,n$. -/
theorem integrable_norm_eval_sub_sampleAvg_pow {d n m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_m : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - xStar μ‖ ^ m) μ)
    (i : Fin n) {k : ℕ} (hk : k ≤ m) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖x i - sampleAvg x‖ ^ k)
      (sampleLaw μ n) := by
  refine integrable_of_le_const_add_sum_norm hμ_m
    (((continuous_apply i).sub continuous_sampleAvg).norm.pow k)
    (norm_nonneg (xStar μ)) zero_le_two hk fun x ↦ ?_
  rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  have htri : ‖x i - sampleAvg x‖ ≤ ‖x i - xStar μ‖ + ‖sampleAvg x - xStar μ‖ := by
    simpa only [sub_sub_sub_cancel_right] using
      norm_sub_le (x i - xStar μ) (sampleAvg x - xStar μ)
  have hsingle := Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j - xStar μ)) (Finset.mem_univ i)
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by linarith [norm_sampleAvg_sub_xStar_le_sum μ x]) k

private lemma integral_norm_sampleAvg_sub_xStar_pow_two_mul_le {d n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] {m : ℕ} (hm : 1 ≤ m)
    (hμ_id : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ)
    (hμ_2m : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - xStar μ‖ ^ (2 * m)) μ) :
    ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        ‖sampleAvg x - xStar μ‖ ^ (2 * m) ∂sampleLaw μ n ≤
      (d : ℝ) ^ (2 * m + 1) * sampleMeanMomentConst m *
        (∫ z : EuclideanSpace ℝ (Fin d), ‖z - xStar μ‖ ^ (2 * m) ∂μ) / (n : ℝ) ^ m := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ϕ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun a z ↦ z a - xStar μ a
  have hϕ_cont : ∀ a : Fin d, Continuous (ϕ a) :=
    fun a ↦ (EuclideanSpace.proj a).continuous.sub continuous_const
  have hϕ_mean : ∀ a : Fin d, ∫ z, ϕ a z ∂μ = 0 := by
    intro a; dsimp [ϕ]
    have hint_a : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z a) μ :=
      (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hμ_id
    rw [integral_sub hint_a (integrable_const _), integral_const, probReal_univ, one_smul,
      ← xStar_apply μ hμ_id a, sub_self]
  have hϕ_int : ∀ a : Fin d, Integrable (fun z ↦ |ϕ a z| ^ (2 * m)) μ := fun a ↦ by
    refine hμ_2m.mono' ((hϕ_cont a).abs.pow (2 * m)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) (2 * m))]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm (z - xStar μ) a) (2 * m)
  have hcoord_eq : ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin d),
      (sampleAvg x - xStar μ) a = (n : ℝ)⁻¹ * ∑ i : Fin n, ϕ a (x i) := by
    intro x a
    change sampleAvg x a - xStar μ a = (n : ℝ)⁻¹ * ∑ i : Fin n, (x i a - xStar μ a)
    rw [sampleAvg_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn0]
  have hcoord_int : ∀ a : Fin d,
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        |(sampleAvg x - xStar μ) a| ^ (2 * m)) (sampleLaw μ n) := fun a ↦ by
    have hmeas : AEStronglyMeasurable
        (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ |(sampleAvg x - xStar μ) a| ^ (2 * m))
        (sampleLaw μ n) := by
      simp_rw [hcoord_eq]
      exact (((continuous_finsetSum_comp (hϕ_cont a) Finset.univ).const_mul (n : ℝ)⁻¹).abs.pow
        (2 * m)).aestronglyMeasurable
    refine (integrable_norm_sampleAvg_sub_xStar_pow (n := n) hμ_2m le_rfl).mono' hmeas
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) (2 * m))]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm (sampleAvg x - xStar μ) a) (2 * m)
  have hcoord_bound : ∀ a : Fin d,
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        |(sampleAvg x - xStar μ) a| ^ (2 * m) ∂sampleLaw μ n ≤
      sampleMeanMomentConst m * (∫ z, ‖z - xStar μ‖ ^ (2 * m) ∂μ) / (n : ℝ) ^ m := by
    intro a; simp_rw [hcoord_eq]; rw [sampleLaw_def]
    refine (integral_abs_mean_pow_two_mul_pi_le m hn (hϕ_cont a) (hϕ_mean a) (hϕ_int a)).trans ?_
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (integral_mono (hϕ_int a) hμ_2m fun z ↦
        pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm (z - xStar μ) a) (2 * m))
      (sampleMeanMomentConst_nonneg m)) (by positivity)
  have hint_le := integral_mono (integrable_norm_sampleAvg_sub_xStar_pow hμ_2m le_rfl)
    ((integrable_finsetSum Finset.univ fun a _ ↦ hcoord_int a).const_mul ((d : ℝ) ^ (2 * m)))
    fun x ↦ norm_pow_le_card_pow_mul_sum_abs_coord_pow (sampleAvg x - xStar μ) (k := 2 * m)
      (by omega)
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun a _ ↦ hcoord_int a)] at hint_le
  calc ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        ‖sampleAvg x - xStar μ‖ ^ (2 * m) ∂sampleLaw μ n
      ≤ (d : ℝ) ^ (2 * m) * ∑ _a : Fin d,
          (sampleMeanMomentConst m * (∫ z, ‖z - xStar μ‖ ^ (2 * m) ∂μ) / (n : ℝ) ^ m) :=
        hint_le.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ ↦ hcoord_bound a) (by positivity))
    _ = (d : ℝ) ^ (2 * m + 1) * sampleMeanMomentConst m *
          (∫ z, ‖z - xStar μ‖ ^ (2 * m) ∂μ) / (n : ℝ) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]; ring

private lemma moments_bound_of_integrable_pow_two_mul {d m k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ 2 * m) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ_id : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ)
    (hμ_2m : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - xStar μ‖ ^ (2 * m)) μ) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ), 1 ≤ n → ∀ (i : Fin n),
      (∫ z, ‖z - xStar μ‖ ^ k ∂μ ≤ C) ∧
      (∫ x, ‖x i - sampleAvg x‖ ^ k ∂sampleLaw μ n ≤ C) ∧
      (∫ x, ‖sampleAvg x - xStar μ‖ ^ k ∂sampleLaw μ n ≤ C / (n : ℝ) ^ ((k : ℝ) / 2)) := by
  have hm1 : 1 ≤ m := by omega
  have hμ_k := integrable_norm_sub_xStar_pow_of_le hμ_2m hkm
  let M_k : ℝ := ∫ z, ‖z - xStar μ‖ ^ k ∂μ
  let M_2m : ℝ := ∫ z, ‖z - xStar μ‖ ^ (2 * m) ∂μ
  let C₃ : ℝ := 1 + (d : ℝ) ^ (2 * m + 1) * sampleMeanMomentConst m * M_2m
  let C : ℝ := (2 : ℝ) ^ k * (M_k + C₃)
  have hMk_nonneg : 0 ≤ M_k := integral_nonneg fun z ↦ pow_nonneg (norm_nonneg _) k
  have hM2m_nonneg : 0 ≤ M_2m := integral_nonneg fun z ↦ pow_nonneg (norm_nonneg _) (2 * m)
  have hC3_nonneg : 0 ≤ C₃ := by dsimp [C₃]; have := sampleMeanMomentConst_nonneg m; positivity
  have h1_le_2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨C, by dsimp [C]; positivity, fun n hn i ↦ ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hn0 _
  have hrpow_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ ((k : ℝ) / 2) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by positivity)
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  have havg_bound :
      ∫ x, ‖sampleAvg x - xStar μ‖ ^ k ∂sampleLaw μ n ≤ C₃ / (n : ℝ) ^ ((k : ℝ) / 2) := by
    have hint_k := integrable_norm_sampleAvg_sub_xStar_pow (n := n) hμ_2m hkm
    have hint_2m := integrable_norm_sampleAvg_sub_xStar_pow (n := n) hμ_2m le_rfl
    have hint_le := integral_mono (hint_k.const_mul ((n : ℝ) ^ ((k : ℝ) / 2)))
      (integrable_add_fn (integrable_const (1 : ℝ)) (hint_2m.const_mul ((n : ℝ) ^ m)))
      fun x ↦ rpow_div_two_mul_pow_le_one_add hn0.le (norm_nonneg _) hkm
    rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) (hint_2m.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hint_le
    have h2m_bound := integral_norm_sampleAvg_sub_xStar_pow_two_mul_le hn hm1 hμ_id hμ_2m
    have hmul_2m : (n : ℝ) ^ m * ∫ x, ‖sampleAvg x - xStar μ‖ ^ (2 * m) ∂sampleLaw μ n ≤
        (d : ℝ) ^ (2 * m + 1) * sampleMeanMomentConst m * M_2m := by
      rw [mul_comm, ← le_div_iff₀ hpow_pos]; exact h2m_bound
    rw [le_div_iff₀ hrpow_pos, mul_comm]; dsimp [C₃]; linarith
  refine ⟨by dsimp [C]; nlinarith, ?_,
    havg_bound.trans (div_le_div_of_nonneg_right (by dsimp [C]; nlinarith) hrpow_pos.le)⟩
  have heval_k : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖x i - xStar μ‖ ^ k) (sampleLaw μ n) := by
    rw [sampleLaw_def]; exact integrable_comp_eval_pi hμ_k i
  have heval_eq : ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
      ‖x i - xStar μ‖ ^ k ∂sampleLaw μ n = M_k := by
    rw [sampleLaw_def]; exact integral_comp_eval_pi hμ_k.aestronglyMeasurable i
  have havg_k := integrable_norm_sampleAvg_sub_xStar_pow (n := n) hμ_2m hkm
  have hint_le := integral_mono (integrable_norm_eval_sub_sampleAvg_pow hμ_2m i hkm)
    (integrable_add_fn (heval_k.const_mul ((2 : ℝ) ^ k)) (havg_k.const_mul ((2 : ℝ) ^ k)))
    fun x ↦ by
      have htri : ‖x i - sampleAvg x‖ ≤ ‖x i - xStar μ‖ + ‖sampleAvg x - xStar μ‖ := by
        simpa only [sub_sub_sub_cancel_right] using
          norm_sub_le (x i - xStar μ) (sampleAvg x - xStar μ)
      have h1 := (pow_le_pow_left₀ (norm_nonneg _) htri k).trans
        (add_pow_le_two_pow_mul_add_pow (norm_nonneg _) (norm_nonneg _) k)
      linarith
  rw [integral_add (heval_k.const_mul _) (havg_k.const_mul _),
    integral_const_mul, integral_const_mul, heval_eq] at hint_le
  have havg_le_C3 := havg_bound.trans (div_le_self hC3_nonneg hrpow_ge_one)
  have h2k_pos : 0 ≤ (2 : ℝ) ^ k := by positivity
  dsimp [C]; nlinarith

/-- Moment bounds up to order $8$: under `HasFiniteMomentsUpTo8 μ`, for every $1 \le k \le 8$
there exists $C \ge 0$ independent of $n$ such that $\mathbb{E}\|\mathbf{x} - \mathbf{x}^*\|^k \le
C$, $\mathbb{E}\|\mathbf{x}_i - \bar{\mathbf{x}}\|^k \le C$, and
$\mathbb{E}\|\bar{\mathbf{x}} - \mathbf{x}^*\|^k \le C / n^{k/2}$ for all $n \ge 1$ and
$i \in \mathrm{Fin}\,n$. -/
theorem moments_bound_upTo8 {d k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ), 1 ≤ n → ∀ (i : Fin n),
      (∫ z, ‖z - xStar μ‖ ^ k ∂μ ≤ C) ∧
      (∫ x, ‖x i - sampleAvg x‖ ^ k ∂sampleLaw μ n ≤ C) ∧
      (∫ x, ‖sampleAvg x - xStar μ‖ ^ k ∂sampleLaw μ n ≤ C / (n : ℝ) ^ ((k : ℝ) / 2)) :=
  moments_bound_of_integrable_pow_two_mul (m := 4) hk1 (by omega) μ hμ.integrable_id
    (hμ.integrable_norm_sub_xStar_pow (by omega))

/-- Moment bounds of all orders: under `HasFiniteMomentsAllOrders μ`, for every $k \ge 1$ there
exists $C \ge 0$ independent of $n$ such that $\mathbb{E}\|\mathbf{x} - \mathbf{x}^*\|^k \le C$,
$\mathbb{E}\|\mathbf{x}_i - \bar{\mathbf{x}}\|^k \le C$, and
$\mathbb{E}\|\bar{\mathbf{x}} - \mathbf{x}^*\|^k \le C / n^{k/2}$ for all $n \ge 1$ and
$i \in \mathrm{Fin}\,n$. -/
theorem moments_bound_allOrders {d k : ℕ} (hk1 : 1 ≤ k)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ), 1 ≤ n → ∀ (i : Fin n),
      (∫ z, ‖z - xStar μ‖ ^ k ∂μ ≤ C) ∧
      (∫ x, ‖x i - sampleAvg x‖ ^ k ∂sampleLaw μ n ≤ C) ∧
      (∫ x, ‖sampleAvg x - xStar μ‖ ^ k ∂sampleLaw μ n ≤ C / (n : ℝ) ^ ((k : ℝ) / 2)) :=
  moments_bound_of_integrable_pow_two_mul (m := k) hk1 (by omega) μ hμ.integrable_id
    (hμ.integrable_norm_sub_xStar_pow (2 * k))

/-! ### Section 5: Bootstrap Resample Deviation Moment Bounds -/

private lemma bootstrapSingleExpect_norm_bootstrapMean_sub_sampleAvg_pow_two_mul_le {d n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
        ‖bootstrapMean x k₀ - sampleAvg x‖ ^ (2 * m)) ≤
      (d : ℝ) ^ (2 * m + 1) * sampleMeanMomentConst m / (n : ℝ) ^ m *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ (2 * m)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_expect :
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
        ∑ a : Fin d, |(bootstrapMean x k₀ - sampleAvg x) a| ^ (2 * m)) =
      ∑ a : Fin d, bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
        |(bootstrapMean x k₀ - sampleAvg x) a| ^ (2 * m)) := by
    simp only [bootstrapSingleExpect_def, Finset.mul_sum]; rw [Finset.sum_comm]
  have hcoord : ∀ a : Fin d,
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
        |(bootstrapMean x k₀ - sampleAvg x) a| ^ (2 * m)) ≤
      sampleMeanMomentConst m / (n : ℝ) ^ m *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ (2 * m)) := by
    intro a
    let v : Fin n → ℝ := fun i ↦ x i a - sampleAvg x a
    have hv_sum : ∑ i : Fin n, v i = 0 := by
      have h0 := congrArg (EuclideanSpace.proj a) (sum_sub_sampleAvg_eq_zero hn x)
      simp only [map_sum, map_sub, map_zero, EuclideanSpace.coe_proj] at h0; exact h0
    have hdiff_eq : ∀ k₀ : Fin n → Fin n,
        (bootstrapMean x k₀ - sampleAvg x) a = (n : ℝ)⁻¹ * ∑ j : Fin n, v (k₀ j) := by
      intro k₀
      change bootstrapMean x k₀ a - sampleAvg x a =
        (n : ℝ)⁻¹ * ∑ j : Fin n, (x (k₀ j) a - sampleAvg x a)
      rw [bootstrapMean_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn0]
    simp_rw [hdiff_eq]
    have hbound := bootstrapSingleExpect_abs_mean_pow_two_mul_le_const m hn hn v hv_sum
    have hv_le : ∑ i : Fin n, |v i| ^ (2 * m) ≤ ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ (2 * m) :=
      Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm (x i - sampleAvg x) a) (2 * m)
    refine hbound.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hv_le (by positivity)) ?_)
    have := sampleMeanMomentConst_nonneg m; positivity
  have hmono := bootstrapSingleExpect_mono fun k₀ : Fin n → Fin n ↦
    norm_pow_le_card_pow_mul_sum_abs_coord_pow (bootstrapMean x k₀ - sampleAvg x) (k := 2 * m)
      (by omega)
  rw [bootstrapSingleExpect_const_mul, hsum_expect] at hmono
  calc bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
        ‖bootstrapMean x k₀ - sampleAvg x‖ ^ (2 * m))
      ≤ (d : ℝ) ^ (2 * m) * ∑ _a : Fin d,
          (sampleMeanMomentConst m / (n : ℝ) ^ m *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ (2 * m))) :=
        hmono.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ ↦ hcoord a) (by positivity))
    _ = (d : ℝ) ^ (2 * m + 1) * sampleMeanMomentConst m / (n : ℝ) ^ m *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ (2 * m)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]; ring

/-- If $\mu$ has finite centered $m$-th moment and $k \le m$, then the conditional bootstrap
moment `x ↦ bootstrapSingleExpect (fun k₀ ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ k)` is integrable
under `sampleLaw μ n`. -/
theorem integrable_bootstrapSingleExpect_norm_sub_pow {d n m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_m : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - xStar μ‖ ^ m) μ)
    {k : ℕ} (hk : k ≤ m) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ k))
      (sampleLaw μ n) := by
  simp_rw [bootstrapSingleExpect_def]
  refine (integrable_finsetSum Finset.univ fun k₀ _ ↦ ?_).const_mul _
  refine integrable_of_le_const_add_sum_norm hμ_m
    (((continuous_bootstrapMean k₀).sub continuous_sampleAvg).norm.pow k)
    (mul_nonneg zero_le_two (norm_nonneg (xStar μ))) zero_le_two hk fun x ↦ ?_
  rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_bootstrapMean_sub_sampleAvg_le_sum μ x k₀) k

private lemma bootstrap_diff_moments_bound_of_integrable_pow_two_mul {d m k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ 2 * m) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ_id : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ)
    (hμ_2m : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - xStar μ‖ ^ (2 * m)) μ) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ), 1 ≤ n →
      ∫ x, bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ k) ∂sampleLaw μ n ≤
        C / (n : ℝ) ^ ((k : ℝ) / 2) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨B_2m, hB2m_nonneg, hB2m⟩ :=
    moments_bound_of_integrable_pow_two_mul (m := m) (by omega : 1 ≤ 2 * m) le_rfl μ hμ_id hμ_2m
  let C : ℝ := 1 + (d : ℝ) ^ (2 * m + 1) * sampleMeanMomentConst m * B_2m
  refine ⟨C, by dsimp [C]; have := sampleMeanMomentConst_nonneg m; positivity, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hn0 _
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  let α_m : ℝ := (d : ℝ) ^ (2 * m + 1) * sampleMeanMomentConst m * (n : ℝ)⁻¹
  have hα_nonneg : 0 ≤ α_m := by dsimp [α_m]; have := sampleMeanMomentConst_nonneg m; positivity
  have hpt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      (n : ℝ) ^ ((k : ℝ) / 2) * bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ k) ≤
      1 + α_m * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ (2 * m) := by
    intro x
    have hexp_le := bootstrapSingleExpect_mono fun k₀ : Fin n → Fin n ↦
      rpow_div_two_mul_pow_le_one_add hn0.le (norm_nonneg (bootstrapMean x k₀ - sampleAvg x)) hkm
    rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_add,
      bootstrapSingleExpect_const hn, bootstrapSingleExpect_const_mul] at hexp_le
    have h2m_le := mul_le_mul_of_nonneg_left
      (bootstrapSingleExpect_norm_bootstrapMean_sub_sampleAvg_pow_two_mul_le hn hm1 x) hpow_pos.le
    have hcancel : (n : ℝ) ^ m * ((d : ℝ) ^ (2 * m + 1) * sampleMeanMomentConst m / (n : ℝ) ^ m *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ (2 * m))) =
        α_m * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ (2 * m) := by
      dsimp [α_m]; rw [← mul_assoc, mul_div_cancel₀ _ hpow_pos.ne']; ring
    linarith
  have hint_lhs := (integrable_bootstrapSingleExpect_norm_sub_pow (n := n) hμ_2m hkm).const_mul
    ((n : ℝ) ^ ((k : ℝ) / 2))
  have hint_sum : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ (2 * m)) (sampleLaw μ n) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_norm_eval_sub_sampleAvg_pow hμ_2m i le_rfl
  have hint_le := integral_mono hint_lhs
    (integrable_add_fn (integrable_const (1 : ℝ)) (hint_sum.const_mul α_m)) hpt
  rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) (hint_sum.const_mul α_m),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum Finset.univ
      (fun i _ ↦ integrable_norm_eval_sub_sampleAvg_pow hμ_2m i le_rfl)] at hint_le
  have hsum_le : ∑ i : Fin n, ∫ x, ‖x i - sampleAvg x‖ ^ (2 * m) ∂sampleLaw μ n ≤
      (n : ℝ) * B_2m := by
    calc ∑ i : Fin n, ∫ x, ‖x i - sampleAvg x‖ ^ (2 * m) ∂sampleLaw μ n
        ≤ ∑ _i : Fin n, B_2m := Finset.sum_le_sum fun i _ ↦ (hB2m n hn i).2.1
      _ = (n : ℝ) * B_2m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hterm_le : α_m * ∑ i : Fin n, ∫ x, ‖x i - sampleAvg x‖ ^ (2 * m) ∂sampleLaw μ n ≤
      (d : ℝ) ^ (2 * m + 1) * sampleMeanMomentConst m * B_2m := by
    calc α_m * ∑ i : Fin n, ∫ x, ‖x i - sampleAvg x‖ ^ (2 * m) ∂sampleLaw μ n
        ≤ α_m * ((n : ℝ) * B_2m) := mul_le_mul_of_nonneg_left hsum_le hα_nonneg
      _ = (d : ℝ) ^ (2 * m + 1) * sampleMeanMomentConst m * B_2m := by
          dsimp [α_m]; field_simp [hn0.ne']
  rw [le_div_iff₀ hrpow_pos, mul_comm]; dsimp [C]; linarith

/-- Joint sampling-and-bootstrap deviation moment bound up to order $8$: under
`HasFiniteMomentsUpTo8 μ`, for every $1 \le k \le 8$ there exists $C \ge 0$ independent of $n$
such that $\mathbb{E}\|\tilde{\mathbf{x}} - \bar{\mathbf{x}}\|^k \le C / n^{k/2}$ for all
$n \ge 1$. -/
theorem bootstrap_diff_moments_bound_upTo8 {d k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ), 1 ≤ n →
      ∫ x, bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ k) ∂sampleLaw μ n ≤
        C / (n : ℝ) ^ ((k : ℝ) / 2) :=
  bootstrap_diff_moments_bound_of_integrable_pow_two_mul (m := 4) hk1 (by omega) μ
    hμ.integrable_id (hμ.integrable_norm_sub_xStar_pow (by omega))

/-- Joint sampling-and-bootstrap deviation moment bound of all orders: under
`HasFiniteMomentsAllOrders μ`, for every $k \ge 1$ there exists $C \ge 0$ independent of $n$ such
that $\mathbb{E}\|\tilde{\mathbf{x}} - \bar{\mathbf{x}}\|^k \le C / n^{k/2}$ for all $n \ge 1$. -/
theorem bootstrap_diff_moments_bound_allOrders {d k : ℕ} (hk1 : 1 ≤ k)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ), 1 ≤ n →
      ∫ x, bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ k) ∂sampleLaw μ n ≤
        C / (n : ℝ) ^ ((k : ℝ) / 2) :=
  bootstrap_diff_moments_bound_of_integrable_pow_two_mul (m := k) hk1 (by omega) μ
    hμ.integrable_id (hμ.integrable_norm_sub_xStar_pow (2 * k))

end Papers.arxiv_2208_07996
