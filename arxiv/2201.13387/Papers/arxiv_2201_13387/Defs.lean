module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boxin Zhao, Boxiang Lyu, Mladen Kolar,
   "L-SVRG and L-Katyusha with Adaptive Sampling", arXiv:2201.13387 (v1),
   https://arxiv.org/abs/2201.13387. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Problem Setup, Sampling Variances, Step Operators, and Deterministic Lemmas

Core problem quantities, variance-reduced gradient estimators, importance and oracle dynamic
sampling distributions, deterministic step operators, Lyapunov potentials, and technical lemmas
for `arXiv:2201.13387v1` (*L-SVRG and L-Katyusha with Adaptive Sampling* by Boxin Zhao, Boxiang
Lyu, and Mladen Kolar), proved under standard Lean axioms on canonical `TauCeti` and `Mathlib`
carriers over a real inner product space `E`.

## Main declarations

* `Papers.arxiv_2201_13387.avgSmoothness`, `Papers.arxiv_2201_13387.maxSmoothness`,
  `Papers.arxiv_2201_13387.smoothnessHeterogeneity`,
  `Papers.arxiv_2201_13387.optHeterogeneity`: average smoothness $\bar{L}$, maximum smoothness
  $L_{\max}$, smoothness heterogeneity $L_{\max}/\bar{L}$, and optimization heterogeneity
  $\sigma_\star^2$.
* `Papers.arxiv_2201_13387.hasLipschitzGrad_finiteSumObj_avgSmoothness`,
  `Papers.arxiv_2201_13387.convexOn_and_hasLipschitzGrad_finiteSumObj`,
  `Papers.arxiv_2201_13387.bregman_nonneg_and_le_half_mul_norm_sq`,
  `Papers.arxiv_2201_13387.norm_grad_sub_sq_div_two_mul_le_bregman`,
  `Papers.arxiv_2201_13387.convex_smooth_bregman_bounds`: convexity and $\bar{L}$-smoothness
  of `TauCeti.finiteSumObj` and convex-smooth Bregman bounds.
* `Papers.arxiv_2201_13387.effSamplingVar`, `Papers.arxiv_2201_13387.samplingVar`,
  `Papers.arxiv_2201_13387.importanceSamplingDist`,
  `Papers.arxiv_2201_13387.oracleSamplingDist`,
  `Papers.arxiv_2201_13387.effSamplingVar_oracleSamplingDist_le`: effective sampling variance
  $V_e^t(\mathbf{p})$, sampling variance $V^t(\mathbf{p})$, importance sampling distribution
  $\mathbf{p}^{\mathrm{IS}}$, oracle dynamic sampling distribution $\mathbf{p}_\star^t$, and
  simplex optimality of $\mathbf{p}_\star^t$.
* `Papers.arxiv_2201_13387.controlVariateDist`,
  `Papers.arxiv_2201_13387.controlVariateDist_le_two_mul_sub`,
  `Papers.arxiv_2201_13387.effSamplingVar_importanceSamplingDist_le`: control-variate distance
  $\mathcal{D}^t$ and Bregman suboptimality bounds for $V_e^t(\mathbf{p}^{\mathrm{IS}})$.
* `Papers.arxiv_2201_13387.asLsvrgGradEst`, `Papers.arxiv_2201_13387.asLsvrgXStep`,
  `Papers.arxiv_2201_13387.coinFlipUpdate`, `Papers.arxiv_2201_13387.asLkatyushaInterp`,
  `Papers.arxiv_2201_13387.asLkatyushaZStep`, `Papers.arxiv_2201_13387.asLkatyushaVStep`,
  `Papers.arxiv_2201_13387.katyushaLyapunov`, `Papers.arxiv_2201_13387.asLsvrgRate`,
  `Papers.arxiv_2201_13387.asLkatyushaRate`,
  `Papers.arxiv_2201_13387.katyushaZPotential_step_le`,
  `Papers.arxiv_2201_13387.finiteSumObj_asLkatyushaVStep_le`: AS-LSVRG and AS-LKatyusha step
  operators, Lyapunov potentials, contraction factors, mirror-step potential inequality, and
  coupled gradient-descent inequality.

## Source correspondence

Anchored to `main.tex` (`arXiv:2201.13387v1`):
* , , ,
  , : `TauCeti.finiteSumObj`,
  `TauCeti.finiteSumGrad`, `avgSmoothness`, `maxSmoothness`, `smoothnessHeterogeneity`,
  `optHeterogeneity`.
* , , :
  `asLsvrgGradEst`, `asLsvrgXStep`, `coinFlipUpdate`, `asLkatyushaInterp`, `asLkatyushaZStep`,
  `asLkatyushaVStep`, `katyushaZPotential`, `katyushaVPotential`, `katyushaWPotential`,
  `katyushaLyapunov`, `asLsvrgRate`, `asLkatyushaRate`.
* , , : `effSamplingVar`,
  `samplingVar`, `importanceSamplingDist`, `oracleSamplingDist`, `controlVariateDist`.
* : `hasLipschitzGrad_finiteSumObj_avgSmoothness`,
  `convexOn_and_hasLipschitzGrad_finiteSumObj`.
* :
  `bregman_nonneg_and_le_half_mul_norm_sq`, `norm_grad_sub_sq_le_two_mul_bregman`,
  `norm_grad_sub_sq_div_two_mul_le_bregman`, `convex_smooth_bregman_bounds`.
* : `sum_prob_mul_norm_asLsvrgGradEst_sub_sq_le_controlVariate`,
  `sum_prob_mul_norm_asLsvrgGradEst_sub_sq_le`.
* : `weighted_controlVariateDist_le`.
* : `katyushaZPotential_step_le`,
  `katyushaZPotential_avgSmoothness_step_le`.
* : `asLkatyushaVStep_sub_le`, `finiteSumObj_asLkatyushaVStep_le`,
  `finiteSumObj_asLkatyushaVStep_le_of_eta_eq`.

## Formalization Notes

* In Algorithm 2 (, Line 6) and in intermediate displays of the
  appendix ( and the proof of ),
  the gradient estimator omits `\nabla` on $f_{i_t}(w^t)$ (and on $F(w^t)$ in Algorithm 2 Line 6),
  writing $\nabla f_{i_t}(x^t) - f_{i_t}(w^t)$; `asLsvrgGradEst` uses `g i x - g i w` and
  `TauCeti.finiteSumGrad g w` as in Algorithm 1 Line 5.
* In `\eqref{eq:opt-dyn-samp}`, the denominator
  $\sum_{j=1}^n \Vert \nabla f_j(x^t) - \nabla f_j(w^t) \Vert$ vanishes when all component
  gradient differences are zero (such as at initialization $x^0 = w^0$); `oracleSamplingDist`
  totalizes that degenerate case to the uniform distribution `(n : ℝ)⁻¹` so it forms a valid
  probability distribution whenever `0 < n` while matching `\eqref{eq:opt-dyn-samp}` whenever
  the denominator is nonzero.
* Formulas dividing by $L$ or $L_i$ (`\eqref{eq:cvx-prop-2}`, $\mathbf{p}^{\mathrm{IS}}$, and
  `\eqref{eq:D-def}`) require strict positivity `0 < L` / `0 < L i`; the cleared cocoercivity
  bound `norm_grad_sub_sq_le_two_mul_bregman` holds for all `0 ≤ L`.
* In the proof of , the intermediate display writes $\mu(x^t - z^t)$ for
  $\mu(x^t - z^{t+1})$ (corrected on the next line) and writes `=` where dropping
  $-\frac{\mu}{2}\Vert x^t - z^{t+1}\Vert^2 \le 0$ for `0 ≤ μ` yields the stated inequality.
-/

public section

noncomputable section

open Set Finset ProbabilityTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2201_13387

/-! ### Smoothness and heterogeneity quantities -/

section SmoothnessQuantities

/-- Average smoothness constant $\bar{L} = n^{-1} \sum_{i < n} L_i$ of an $n$-component
finite-sum problem. -/
def avgSmoothness {n : ℕ} (L : Fin n → ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, L i

theorem avgSmoothness_def {n : ℕ} (L : Fin n → ℝ) :
    avgSmoothness L = (n : ℝ)⁻¹ * ∑ i : Fin n, L i := by rfl

@[simp, grind =]
theorem avgSmoothness_zero (L : Fin 0 → ℝ) : avgSmoothness L = 0 := by simp [avgSmoothness_def]

/-- Multiplying `avgSmoothness L` by `n` recovers $\sum_{i < n} L_i$ when `0 < n`. -/
theorem mul_avgSmoothness {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) :
    (n : ℝ) * avgSmoothness L = ∑ i : Fin n, L i := by
  rw [avgSmoothness_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- Average smoothness is nonnegative whenever all component constants are nonnegative. -/
theorem avgSmoothness_nonneg {n : ℕ} {L : Fin n → ℝ} (hL : ∀ i : Fin n, 0 ≤ L i) :
    0 ≤ avgSmoothness L := by
  rw [avgSmoothness_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (sum_nonneg fun i _ ↦ hL i)

/-- Average smoothness is strictly positive when `0 < n` and every $L_i > 0$. -/
theorem avgSmoothness_pos {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ} (hL : ∀ i : Fin n, 0 < L i) :
    0 < avgSmoothness L := by
  rw [avgSmoothness_def]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
    (sum_pos (fun i _ ↦ hL i) (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩))

/-- Maximum component smoothness $L_{\max} = \max_{i < n} L_i$ for `0 < n`. -/
def maxSmoothness {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) L

theorem maxSmoothness_def {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) :
    maxSmoothness hn L = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) L := by rfl

/-- Every component smoothness constant $L_i$ is bounded above by `maxSmoothness hn L`. -/
theorem le_maxSmoothness {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) (i : Fin n) :
    L i ≤ maxSmoothness hn L := le_sup' L (mem_univ i)

/-- Maximum smoothness is strictly positive when `0 < n` and all $L_i > 0$. -/
theorem maxSmoothness_pos {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ} (hL : ∀ i : Fin n, 0 < L i) :
    0 < maxSmoothness hn L :=
  (hL ⟨0, hn⟩).trans_le (le_maxSmoothness hn L ⟨0, hn⟩)

/-- Average smoothness is at most maximum smoothness for any `0 < n`. -/
theorem avgSmoothness_le_maxSmoothness {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) :
    avgSmoothness L ≤ maxSmoothness hn L := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [avgSmoothness_def]
  have hsum : ∑ i : Fin n, L i ≤ (n : ℝ) * maxSmoothness hn L :=
    (sum_le_sum fun i _ ↦ le_maxSmoothness hn L i).trans_eq (by simp [sum_const, nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hn_pos.ne' _)

/-- Smoothness heterogeneity ratio $L_{\max} / \bar{L}$ of an $n$-component problem (`0 < n`). -/
def smoothnessHeterogeneity {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) : ℝ :=
  maxSmoothness hn L / avgSmoothness L

theorem smoothnessHeterogeneity_def {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) :
    smoothnessHeterogeneity hn L = maxSmoothness hn L / avgSmoothness L := by rfl

/-- Smoothness heterogeneity satisfies $1 \le L_{\max} / \bar{L}$ when `0 < n` and all $L_i > 0$. -/
theorem one_le_smoothnessHeterogeneity {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 < L i) : 1 ≤ smoothnessHeterogeneity hn L := by
  rw [smoothnessHeterogeneity_def, one_le_div (avgSmoothness_pos hn hL)]
  exact avgSmoothness_le_maxSmoothness hn L

/-- Static importance sampling distribution $p_i^{\mathrm{IS}} = L_i / \sum_{j < n} L_j$. -/
def importanceSamplingDist {n : ℕ} (L : Fin n → ℝ) (i : Fin n) : ℝ := L i / ∑ j : Fin n, L j

theorem importanceSamplingDist_def {n : ℕ} (L : Fin n → ℝ) :
    importanceSamplingDist L = fun i ↦ L i / ∑ j : Fin n, L j := by rfl

@[simp, grind =]
theorem importanceSamplingDist_apply {n : ℕ} (L : Fin n → ℝ) (i : Fin n) :
    importanceSamplingDist L i = L i / ∑ j : Fin n, L j := by rfl

/-- Equivalent expression $p_i^{\mathrm{IS}} = L_i / (n \bar{L})$ when `0 < n`. -/
theorem importanceSamplingDist_eq_div_avgSmoothness {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ)
    (i : Fin n) : importanceSamplingDist L i = L i / ((n : ℝ) * avgSmoothness L) := by
  rw [importanceSamplingDist_apply, mul_avgSmoothness hn]

/-- Every coordinate of `importanceSamplingDist L` is strictly positive when `0 < n` and
$L_j > 0$. -/
theorem importanceSamplingDist_pos {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ j : Fin n, 0 < L j) (i : Fin n) : 0 < importanceSamplingDist L i := by
  rw [importanceSamplingDist_eq_div_avgSmoothness hn]
  exact div_pos (hL i) (mul_pos (Nat.cast_pos.mpr hn) (avgSmoothness_pos hn hL))

/-- When `0 < n` and all $L_i > 0$, `importanceSamplingDist L` is a probability distribution. -/
theorem isProbDist_importanceSamplingDist {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 < L i) : IsProbDist (importanceSamplingDist L) := by
  refine isProbDist_iff.mpr ⟨fun i ↦ (importanceSamplingDist_pos hn hL i).le, ?_⟩
  have hsum_pos : 0 < ∑ j : Fin n, L j :=
    sum_pos (fun j _ ↦ hL j) (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
  simp only [importanceSamplingDist_apply, ← sum_div]
  exact div_self hsum_pos.ne'

end SmoothnessQuantities

/-! ### Normed-space variance, distance, and potential carriers -/

section NormedCarriers

variable {E : Type*} [NormedAddCommGroup E]

/-- Optimization heterogeneity $\sigma_\star^2 = n^{-1} \sum_{i < n} \Vert g_i(x^\star) \Vert^2$. -/
def optHeterogeneity {n : ℕ} (g : Fin n → E → E) (xStar : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i xStar‖ ^ 2

theorem optHeterogeneity_def {n : ℕ} (g : Fin n → E → E) (xStar : E) :
    optHeterogeneity g xStar = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i xStar‖ ^ 2 := by rfl

/-- Optimization heterogeneity $\sigma_\star^2$ is always nonnegative. -/
theorem optHeterogeneity_nonneg {n : ℕ} (g : Fin n → E → E) (xStar : E) :
    0 ≤ optHeterogeneity g xStar := by
  rw [optHeterogeneity_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Effective sampling variance
$V_e(p) = n^{-2} \sum_{i < n} \Vert g_i(x) - g_i(w) \Vert^2 / p_i$. -/
def effSamplingVar {n : ℕ} (g : Fin n → E → E) (x w : E) (p : Fin n → ℝ) : ℝ :=
  ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ‖g i x - g i w‖ ^ 2 / p i

theorem effSamplingVar_def {n : ℕ} (g : Fin n → E → E) (x w : E) (p : Fin n → ℝ) :
    effSamplingVar g x w p = ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ‖g i x - g i w‖ ^ 2 / p i := by rfl

@[simp, grind =]
theorem effSamplingVar_self {n : ℕ} (g : Fin n → E → E) (w : E) (p : Fin n → ℝ) :
    effSamplingVar g w w p = 0 := by simp [effSamplingVar_def]

/-- Effective sampling variance is nonnegative for nonnegative weights $p_i \ge 0$. -/
theorem effSamplingVar_nonneg {n : ℕ} (g : Fin n → E → E) (x w : E) {p : Fin n → ℝ}
    (hp : ∀ i : Fin n, 0 ≤ p i) : 0 ≤ effSamplingVar g x w p := by
  rw [effSamplingVar_def]
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hp i))

/-- Closed-form effective sampling variance under importance sampling:
$V_e(\mathbf{p}^{\mathrm{IS}}) = (\bar{L} / n) \sum_{i < n} \Vert g_i(x) - g_i(w) \Vert^2 / L_i$. -/
theorem effSamplingVar_importanceSamplingDist {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 < L i) (g : Fin n → E → E) (x w : E) :
    effSamplingVar g x w (importanceSamplingDist L) =
      avgSmoothness L / (n : ℝ) * ∑ i : Fin n, ‖g i x - g i w‖ ^ 2 / L i := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [effSamplingVar_def]
  have hterm : ∀ i : Fin n,
      ‖g i x - g i w‖ ^ 2 / importanceSamplingDist L i =
        (n : ℝ) * avgSmoothness L * (‖g i x - g i w‖ ^ 2 / L i) := by
    intro i
    have hLi : L i ≠ 0 := (hL i).ne'
    rw [importanceSamplingDist_eq_div_avgSmoothness hn]
    field_simp [hLi]
  simp only [hterm, ← mul_sum]
  field_simp [hn0]

/-- Oracle optimal dynamic sampling distribution
$p_{\star, i} = \Vert g_i(x) - g_i(w) \Vert / \sum_{j < n} \Vert g_j(x) - g_j(w) \Vert$,
totalized to $n^{-1}$ when $\sum_{j < n} \Vert g_j(x) - g_j(w) \Vert = 0$. -/
def oracleSamplingDist {n : ℕ} (g : Fin n → E → E) (x w : E) (i : Fin n) : ℝ :=
  if ∑ j : Fin n, ‖g j x - g j w‖ = 0 then (n : ℝ)⁻¹
  else ‖g i x - g i w‖ / ∑ j : Fin n, ‖g j x - g j w‖

theorem oracleSamplingDist_def {n : ℕ} (g : Fin n → E → E) (x w : E) :
    oracleSamplingDist g x w = fun i ↦
      if ∑ j : Fin n, ‖g j x - g j w‖ = 0 then (n : ℝ)⁻¹
      else ‖g i x - g i w‖ / ∑ j : Fin n, ‖g j x - g j w‖ := by rfl

@[simp, grind =]
theorem oracleSamplingDist_apply {n : ℕ} (g : Fin n → E → E) (x w : E) (i : Fin n) :
    oracleSamplingDist g x w i =
      if ∑ j : Fin n, ‖g j x - g j w‖ = 0 then (n : ℝ)⁻¹
      else ‖g i x - g i w‖ / ∑ j : Fin n, ‖g j x - g j w‖ := by rfl

/-- Uniform fallback of `oracleSamplingDist` when all gradient differences vanish. -/
theorem oracleSamplingDist_of_sum_eq_zero {n : ℕ} {g : Fin n → E → E} {x w : E}
    (h0 : ∑ j : Fin n, ‖g j x - g j w‖ = 0) (i : Fin n) :
    oracleSamplingDist g x w i = (n : ℝ)⁻¹ := by
  rw [oracleSamplingDist_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd h0 h

/-- Closed-form oracle dynamic sampling distribution when
$\sum_j \Vert g_j(x) - g_j(w) \Vert \ne 0$. -/
theorem oracleSamplingDist_of_sum_ne_zero {n : ℕ} {g : Fin n → E → E} {x w : E}
    (hne : ∑ j : Fin n, ‖g j x - g j w‖ ≠ 0) (i : Fin n) :
    oracleSamplingDist g x w i = ‖g i x - g i w‖ / ∑ j : Fin n, ‖g j x - g j w‖ := by
  rw [oracleSamplingDist_apply]
  exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne

/-- Any component $i$ with $g_i(x) \ne g_i(w)$ has strictly positive `oracleSamplingDist` mass. -/
theorem oracleSamplingDist_pos_of_ne {n : ℕ} {g : Fin n → E → E} {x w : E} {i : Fin n}
    (hi : g i x ≠ g i w) : 0 < oracleSamplingDist g x w i := by
  have hnorm_pos : 0 < ‖g i x - g i w‖ := norm_sub_pos_iff.mpr hi
  have hsum_pos : 0 < ∑ j : Fin n, ‖g j x - g j w‖ :=
    lt_of_lt_of_le hnorm_pos
      (single_le_sum (f := fun j : Fin n ↦ ‖g j x - g j w‖) (fun _ _ ↦ norm_nonneg _) (mem_univ i))
  rw [oracleSamplingDist_of_sum_ne_zero hsum_pos.ne']
  exact div_pos hnorm_pos hsum_pos

/-- When every component satisfies $g_j(x) \ne g_j(w)$, all oracle weights are strictly positive. -/
theorem oracleSamplingDist_pos {n : ℕ} {g : Fin n → E → E} {x w : E}
    (hne : ∀ j : Fin n, g j x ≠ g j w) (i : Fin n) : 0 < oracleSamplingDist g x w i :=
  oracleSamplingDist_pos_of_ne (hne i)

/-- For any `0 < n` and $x, w \in E$, `oracleSamplingDist g x w` is a probability distribution. -/
theorem isProbDist_oracleSamplingDist {n : ℕ} (hn : 0 < n) (g : Fin n → E → E) (x w : E) :
    IsProbDist (oracleSamplingDist g x w) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases h0 : ∑ j : Fin n, ‖g j x - g j w‖ = 0
  · refine isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩
    · simp [oracleSamplingDist_apply, h0, hn_pos.le]
    · simp [oracleSamplingDist_apply, h0, sum_const, nsmul_eq_mul, hn_pos.ne']
  · have hpos : 0 < ∑ j : Fin n, ‖g j x - g j w‖ :=
      lt_of_le_of_ne (sum_nonneg fun _ _ ↦ norm_nonneg _) (Ne.symm h0)
    refine isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩
    · rw [oracleSamplingDist_of_sum_ne_zero h0]
      exact div_nonneg (norm_nonneg _) hpos.le
    · simp only [oracleSamplingDist_of_sum_ne_zero h0, ← sum_div]
      exact div_self h0

/-- Exact effective sampling variance of `oracleSamplingDist`:
$V_e(\mathbf{p}_\star) = (n^{-1} \sum_{i < n} \Vert g_i(x) - g_i(w) \Vert)^2$. -/
theorem effSamplingVar_oracleSamplingDist_eq {n : ℕ} (g : Fin n → E → E) (x w : E) :
    effSamplingVar g x w (oracleSamplingDist g x w) =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i w‖) ^ 2 := by
  rw [effSamplingVar_def]
  set D : ℝ := ∑ j : Fin n, ‖g j x - g j w‖
  by_cases hD : D = 0
  · have hall : ∀ i : Fin n, ‖g i x - g i w‖ = 0 := fun i ↦
      (sum_eq_zero_iff_of_nonneg (fun j _ ↦ norm_nonneg (g j x - g j w))).mp hD i (mem_univ i)
    simp [D, hD, hall]
  · have hterm : ∀ i : Fin n,
        ‖g i x - g i w‖ ^ 2 / oracleSamplingDist g x w i = ‖g i x - g i w‖ * D := by
      intro i
      rw [oracleSamplingDist_of_sum_ne_zero hD]
      by_cases hi : ‖g i x - g i w‖ = 0
      · simp [hi]
      · change ‖g i x - g i w‖ ^ 2 / (‖g i x - g i w‖ / D) = ‖g i x - g i w‖ * D
        field_simp [hi, hD]
    simp only [hterm, ← sum_mul]
    change ((n : ℝ) ^ 2)⁻¹ * (D * D) = ((n : ℝ)⁻¹ * D) ^ 2
    ring

/-- The oracle dynamic sampling distribution minimizes `effSamplingVar g x w` over all
probability distributions $q$ assigning strictly positive mass whenever $g_i(x) \ne g_i(w)$. -/
theorem effSamplingVar_oracleSamplingDist_le_of_pos_on_supp {n : ℕ} (g : Fin n → E → E)
    (x w : E) {q : Fin n → ℝ} (hq : IsProbDist q)
    (hq_supp : ∀ i : Fin n, g i x ≠ g i w → 0 < q i) :
    effSamplingVar g x w (oracleSamplingDist g x w) ≤ effSamplingVar g x w q := by
  rw [effSamplingVar_oracleSamplingDist_eq, effSamplingVar_def]
  set a : Fin n → ℝ := fun i ↦ (n : ℝ)⁻¹ * ‖g i x - g i w‖
  set S : ℝ := ∑ i : Fin n, a i
  have hS : S = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i w‖ := by simp [S, a, mul_sum]
  have hRHS : ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ‖g i x - g i w‖ ^ 2 / q i =
      ∑ i : Fin n, a i ^ 2 / q i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by simp only [a]; ring
  rw [← hS, hRHS]
  have hqb : ∀ i : Fin n, q i * (a i / q i) = a i := fun i ↦ by
    by_cases hgi : g i x = g i w
    · simp [a, hgi]
    · exact mul_div_cancel₀ (a i) (hq_supp i hgi).ne'
  have hqb_sq : ∀ i : Fin n, q i * (a i / q i) ^ 2 = a i ^ 2 / q i := fun i ↦ by
    by_cases hqi : q i = 0
    · simp [hqi]
    · field_simp [hqi]
  have hdiff : 0 ≤ ∑ i : Fin n, q i * (a i / q i - S) ^ 2 :=
    sum_nonneg fun i _ ↦ mul_nonneg (hq.nonneg i) (sq_nonneg _)
  have hterm : ∀ i : Fin n,
      q i * (a i / q i - S) ^ 2 = a i ^ 2 / q i - 2 * S * a i + q i * S ^ 2 := fun i ↦ by
    calc
      q i * (a i / q i - S) ^ 2
        = q i * (a i / q i) ^ 2 - 2 * S * (q i * (a i / q i)) + q i * S ^ 2 := by ring
      _ = a i ^ 2 / q i - 2 * S * a i + q i * S ^ 2 := by rw [hqb_sq i, hqb i]
  have hexpand : ∑ i : Fin n, q i * (a i / q i - S) ^ 2 =
      (∑ i : Fin n, a i ^ 2 / q i) - S ^ 2 := by
    calc
      ∑ i : Fin n, q i * (a i / q i - S) ^ 2
        = ∑ i : Fin n, (a i ^ 2 / q i - 2 * S * a i + q i * S ^ 2) :=
          sum_congr rfl fun i _ ↦ hterm i
      _ = (∑ i : Fin n, a i ^ 2 / q i) - 2 * S * (∑ i : Fin n, a i) +
            (∑ i : Fin n, q i) * S ^ 2 := by
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
      _ = (∑ i : Fin n, a i ^ 2 / q i) - S ^ 2 := by rw [hq.sum_eq_one]; ring
  linarith

/-- Simplex optimality of `oracleSamplingDist` over strictly positive probability distributions. -/
theorem effSamplingVar_oracleSamplingDist_le {n : ℕ} (g : Fin n → E → E) (x w : E)
    {q : Fin n → ℝ} (hq : IsProbDist q) (hq_pos : ∀ i : Fin n, 0 < q i) :
    effSamplingVar g x w (oracleSamplingDist g x w) ≤ effSamplingVar g x w q :=
  effSamplingVar_oracleSamplingDist_le_of_pos_on_supp g x w hq fun i _ ↦ hq_pos i

/-- Oracle dynamic sampling achieves no larger effective variance than importance sampling
$\mathbf{p}^{\mathrm{IS}}$ whenever `0 < n` and all $L_i > 0$. -/
theorem effSamplingVar_oracleSamplingDist_le_importanceSamplingDist {n : ℕ} (hn : 0 < n)
    {L : Fin n → ℝ} (hL : ∀ i : Fin n, 0 < L i) (g : Fin n → E → E) (x w : E) :
    effSamplingVar g x w (oracleSamplingDist g x w) ≤
      effSamplingVar g x w (importanceSamplingDist L) :=
  effSamplingVar_oracleSamplingDist_le g x w (isProbDist_importanceSamplingDist hn hL)
    (importanceSamplingDist_pos hn hL)

/-- Inverse-smoothness-weighted control-variate distance
$\mathcal{D}(x^\star, w) = n^{-1} \sum_{i < n} \Vert g_i(w) - g_i(x^\star) \Vert^2 / L_i$. -/
def controlVariateDist {n : ℕ} (L : Fin n → ℝ) (g : Fin n → E → E) (xStar w : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i w - g i xStar‖ ^ 2 / L i

theorem controlVariateDist_def {n : ℕ} (L : Fin n → ℝ) (g : Fin n → E → E) (xStar w : E) :
    controlVariateDist L g xStar w =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i w - g i xStar‖ ^ 2 / L i := by rfl

@[simp, grind =]
theorem controlVariateDist_self {n : ℕ} (L : Fin n → ℝ) (g : Fin n → E → E) (xStar : E) :
    controlVariateDist L g xStar xStar = 0 := by simp [controlVariateDist_def]

/-- Control-variate distance is nonnegative whenever all $L_i \ge 0$. -/
theorem controlVariateDist_nonneg {n : ℕ} {L : Fin n → ℝ} (hL : ∀ i : Fin n, 0 ≤ L i)
    (g : Fin n → E → E) (xStar w : E) : 0 ≤ controlVariateDist L g xStar w := by
  rw [controlVariateDist_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hL i))

/-- Mirror-iterate Lyapunov potential
$\mathcal{Z}(z) = \frac{L(1 + \eta \kappa)}{2 \eta} \Vert z - x^\star \Vert^2$. -/
def katyushaZPotential (L η κ : ℝ) (xStar z : E) : ℝ :=
  L * (1 + η * κ) / (2 * η) * ‖z - xStar‖ ^ 2

theorem katyushaZPotential_def (L η κ : ℝ) (xStar z : E) :
    katyushaZPotential L η κ xStar z = L * (1 + η * κ) / (2 * η) * ‖z - xStar‖ ^ 2 := by rfl

@[simp, grind =]
theorem katyushaZPotential_self (L η κ : ℝ) (xStar : E) :
    katyushaZPotential L η κ xStar xStar = 0 := by simp [katyushaZPotential_def]

/-- `katyushaZPotential` is nonnegative for $L \ge 0$, $\eta > 0$, and $1 + \eta \kappa \ge 0$. -/
theorem katyushaZPotential_nonneg {L η κ : ℝ} (hL : 0 ≤ L) (hη : 0 < η) (hκ : 0 ≤ 1 + η * κ)
    (xStar z : E) : 0 ≤ katyushaZPotential L η κ xStar z := by
  rw [katyushaZPotential_def]
  exact mul_nonneg (div_nonneg (mul_nonneg hL hκ) (by positivity)) (sq_nonneg _)

end NormedCarriers

/-! ### Generic potentials, coin-flip updates, and contraction rates -/

section GenericPotentialsAndRates

/-- Coupled-iterate Lyapunov potential $\mathcal{V}(v) = \theta_1^{-1} (F(v) - F(x^\star))$. -/
def katyushaVPotential {X : Type*} {n : ℕ} (f : Fin n → X → ℝ) (θ₁ : ℝ) (xStar v : X) : ℝ :=
  θ₁⁻¹ * (TauCeti.finiteSumObj f v - TauCeti.finiteSumObj f xStar)

theorem katyushaVPotential_def {X : Type*} {n : ℕ} (f : Fin n → X → ℝ) (θ₁ : ℝ)
    (xStar v : X) :
    katyushaVPotential f θ₁ xStar v =
      θ₁⁻¹ * (TauCeti.finiteSumObj f v - TauCeti.finiteSumObj f xStar) := by rfl

@[simp, grind =]
theorem katyushaVPotential_self {X : Type*} {n : ℕ} (f : Fin n → X → ℝ) (θ₁ : ℝ) (xStar : X) :
    katyushaVPotential f θ₁ xStar xStar = 0 := by simp [katyushaVPotential_def]

/-- `katyushaVPotential` is nonnegative when $\theta_1 \ge 0$ and $x^\star$ minimizes $F$. -/
theorem katyushaVPotential_nonneg {X : Type*} {n : ℕ} {f : Fin n → X → ℝ} {θ₁ : ℝ}
    (hθ₁ : 0 ≤ θ₁) {xStar : X} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (v : X) :
    0 ≤ katyushaVPotential f θ₁ xStar v := by
  rw [katyushaVPotential_def]
  exact mul_nonneg (inv_nonneg.mpr hθ₁) (sub_nonneg.mpr (hxStar (mem_univ v)))

/-- Snapshot Lyapunov potential
$\mathcal{W}(w) = \frac{\theta_2 (1 + \theta_1)}{\rho \theta_1} (F(w) - F(x^\star))$. -/
def katyushaWPotential {X : Type*} {n : ℕ} (f : Fin n → X → ℝ) (ρ θ₁ θ₂ : ℝ)
    (xStar w : X) : ℝ :=
  θ₂ * (1 + θ₁) / (ρ * θ₁) * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f xStar)

theorem katyushaWPotential_def {X : Type*} {n : ℕ} (f : Fin n → X → ℝ) (ρ θ₁ θ₂ : ℝ)
    (xStar w : X) :
    katyushaWPotential f ρ θ₁ θ₂ xStar w =
      θ₂ * (1 + θ₁) / (ρ * θ₁) * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f xStar) := by
  rfl

@[simp, grind =]
theorem katyushaWPotential_self {X : Type*} {n : ℕ} (f : Fin n → X → ℝ) (ρ θ₁ θ₂ : ℝ)
    (xStar : X) : katyushaWPotential f ρ θ₁ θ₂ xStar xStar = 0 := by
  simp [katyushaWPotential_def]

/-- `katyushaWPotential` is nonnegative when $\rho > 0$, $\theta_1 > 0$, $\theta_2 \ge 0$, and
$x^\star$ minimizes $F$. -/
theorem katyushaWPotential_nonneg {X : Type*} {n : ℕ} {f : Fin n → X → ℝ} {ρ θ₁ θ₂ : ℝ}
    (hρ : 0 < ρ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    {xStar : X} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (w : X) :
    0 ≤ katyushaWPotential f ρ θ₁ θ₂ xStar w := by
  rw [katyushaWPotential_def]
  exact mul_nonneg (div_nonneg (mul_nonneg hθ₂ (by linarith)) (mul_pos hρ hθ₁).le)
    (sub_nonneg.mpr (hxStar (mem_univ w)))

/-- Total Lyapunov function $\Psi = \mathcal{Z} + \mathcal{V} + \mathcal{W}$ of AS-LKatyusha. -/
def katyushaLyapunov {E : Type*} [NormedAddCommGroup E] {n : ℕ} (f : Fin n → E → ℝ)
    (L η κ ρ θ₁ θ₂ : ℝ) (xStar z v w : E) : ℝ :=
  katyushaZPotential L η κ xStar z + katyushaVPotential f θ₁ xStar v +
    katyushaWPotential f ρ θ₁ θ₂ xStar w

theorem katyushaLyapunov_def {E : Type*} [NormedAddCommGroup E] {n : ℕ} (f : Fin n → E → ℝ)
    (L η κ ρ θ₁ θ₂ : ℝ) (xStar z v w : E) :
    katyushaLyapunov f L η κ ρ θ₁ θ₂ xStar z v w =
      katyushaZPotential L η κ xStar z + katyushaVPotential f θ₁ xStar v +
        katyushaWPotential f ρ θ₁ θ₂ xStar w := by rfl

@[simp, grind =]
theorem katyushaLyapunov_self {E : Type*} [NormedAddCommGroup E] {n : ℕ} (f : Fin n → E → ℝ)
    (L η κ ρ θ₁ θ₂ : ℝ) (xStar : E) :
    katyushaLyapunov f L η κ ρ θ₁ θ₂ xStar xStar xStar xStar = 0 := by
  simp [katyushaLyapunov_def]

/-- `katyushaLyapunov` is nonnegative under positive parameter weights at a minimizer $x^\star$. -/
theorem katyushaLyapunov_nonneg {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    {f : Fin n → E → ℝ} {L η κ ρ θ₁ θ₂ : ℝ} (hL : 0 ≤ L) (hη : 0 < η) (hκ : 0 ≤ 1 + η * κ)
    (hρ : 0 < ρ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (z v w : E) :
    0 ≤ katyushaLyapunov f L η κ ρ θ₁ θ₂ xStar z v w := by
  rw [katyushaLyapunov_def]
  exact add_nonneg (add_nonneg (katyushaZPotential_nonneg hL hη hκ xStar z)
    (katyushaVPotential_nonneg hθ₁.le hxStar v))
    (katyushaWPotential_nonneg hρ hθ₁ hθ₂ hxStar w)

/-- Loopless Bernoulli coin-flip control-variate update returning `next` on `true` and `prev`
on `false`. -/
def coinFlipUpdate {X : Type*} (next prev : X) (b : Bool) : X := if b then next else prev

theorem coinFlipUpdate_def {X : Type*} (next prev : X) :
    coinFlipUpdate next prev = fun b ↦ if b then next else prev := by rfl

theorem coinFlipUpdate_apply {X : Type*} (next prev : X) (b : Bool) :
    coinFlipUpdate next prev b = if b then next else prev := by rfl

@[simp, grind =]
theorem coinFlipUpdate_true {X : Type*} (next prev : X) :
    coinFlipUpdate next prev true = next := by rfl

@[simp, grind =]
theorem coinFlipUpdate_false {X : Type*} (next prev : X) :
    coinFlipUpdate next prev false = prev := by rfl

/-- Geometric contraction factor $\alpha_1 = \max(1 - \eta \mu, 1 - \rho / 2)$ for AS-LSVRG. -/
def asLsvrgRate (η μ ρ : ℝ) : ℝ := max (1 - η * μ) (1 - ρ / 2)

theorem asLsvrgRate_def (η μ ρ : ℝ) : asLsvrgRate η μ ρ = max (1 - η * μ) (1 - ρ / 2) := by rfl

/-- `asLsvrgRate η μ ρ` lies in $(0, 1)$ when $0 < \eta \mu < 1$ and $0 < \rho$. -/
theorem asLsvrgRate_mem_Ioo {η μ ρ : ℝ} (hημ_pos : 0 < η * μ) (hημ_lt : η * μ < 1)
    (hρ_pos : 0 < ρ) : 0 < asLsvrgRate η μ ρ ∧ asLsvrgRate η μ ρ < 1 := by
  rw [asLsvrgRate_def]
  exact ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) (by linarith)⟩

/-- Geometric contraction factor
$\alpha_2 = \max((1 + \eta \kappa)^{-1},
\max(1 - \theta_1 / 2, 1 - \rho \theta_1 / (1 + \theta_1)))$ for AS-LKatyusha. -/
def asLkatyushaRate (η κ θ₁ ρ : ℝ) : ℝ :=
  max (1 + η * κ)⁻¹ (max (1 - θ₁ / 2) (1 - ρ * θ₁ / (1 + θ₁)))

theorem asLkatyushaRate_def (η κ θ₁ ρ : ℝ) :
    asLkatyushaRate η κ θ₁ ρ =
      max (1 + η * κ)⁻¹ (max (1 - θ₁ / 2) (1 - ρ * θ₁ / (1 + θ₁))) := by rfl

/-- `asLkatyushaRate η κ θ₁ ρ` lies in $(0, 1)$ when $\eta > 0$, $\kappa > 0$,
$0 < \theta_1 \le 1 / 2$, and $0 < \rho$. -/
theorem asLkatyushaRate_mem_Ioo {η κ θ₁ ρ : ℝ} (hη : 0 < η) (hκ : 0 < κ) (hθ₁_pos : 0 < θ₁)
    (hθ₁_le : θ₁ ≤ 1 / 2) (hρ_pos : 0 < ρ) :
    0 < asLkatyushaRate η κ θ₁ ρ ∧ asLkatyushaRate η κ θ₁ ρ < 1 := by
  rw [asLkatyushaRate_def]
  have h1 : 0 < (1 + η * κ)⁻¹ := inv_pos.mpr (by positivity)
  have h1_lt : (1 + η * κ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [mul_pos hη hκ])
  have h3_pos : 0 < ρ * θ₁ / (1 + θ₁) := div_pos (mul_pos hρ_pos hθ₁_pos) (by linarith)
  exact ⟨lt_max_of_lt_left h1, max_lt h1_lt (max_lt (by linarith) (by linarith))⟩

end GenericPotentialsAndRates

/-! ### Module-level step operators -/

section ModuleOperators

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Importance-weighted SVRG gradient estimator
$g_i = (n p_i)^{-1} (g_i(x) - g_i(w)) + \nabla F(w)$ shared by AS-LSVRG and AS-LKatyusha. -/
def asLsvrgGradEst {n : ℕ} (g : Fin n → E → E) (x w : E) (p : Fin n → ℝ) (i : Fin n) : E :=
  ((n : ℝ) * p i)⁻¹ • (g i x - g i w) + TauCeti.finiteSumGrad g w

theorem asLsvrgGradEst_def {n : ℕ} (g : Fin n → E → E) (x w : E) (p : Fin n → ℝ) :
    asLsvrgGradEst g x w p = fun i ↦
      ((n : ℝ) * p i)⁻¹ • (g i x - g i w) + TauCeti.finiteSumGrad g w := by rfl

@[simp, grind =]
theorem asLsvrgGradEst_apply {n : ℕ} (g : Fin n → E → E) (x w : E) (p : Fin n → ℝ)
    (i : Fin n) :
    asLsvrgGradEst g x w p i =
      ((n : ℝ) * p i)⁻¹ • (g i x - g i w) + TauCeti.finiteSumGrad g w := by rfl

/-- Unbiasedness of `asLsvrgGradEst`: if `0 < n`, $\sum_i p_i = 1$, and $p_i \ne 0$ for all $i$,
then $\sum_{i < n} p_i g_i = \nabla F(x)$. -/
theorem sum_prob_smul_asLsvrgGradEst {n : ℕ} (hn : 0 < n) (g : Fin n → E → E) (x w : E)
    {p : Fin n → ℝ} (hsum : ∑ i : Fin n, p i = 1) (hp_ne : ∀ i : Fin n, p i ≠ 0) :
    ∑ i : Fin n, p i • asLsvrgGradEst g x w p i = TauCeti.finiteSumGrad g x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hterm : ∀ i : Fin n,
      p i • asLsvrgGradEst g x w p i =
        (n : ℝ)⁻¹ • (g i x - g i w) + p i • TauCeti.finiteSumGrad g w := fun i ↦ by
    rw [asLsvrgGradEst_apply, smul_add, smul_smul]
    congr 2
    have hpi := hp_ne i
    field_simp [hn0, hpi]
  simp only [hterm, sum_add_distrib, ← smul_sum, ← sum_smul, hsum, one_smul,
    sum_sub_distrib, smul_sub, ← TauCeti.finiteSumGrad_def, sub_add_cancel]

/-- Primal gradient step $x^+ = x - \eta \cdot g_{\mathrm{est}}$ of AS-LSVRG. -/
def asLsvrgXStep (η : ℝ) (x gEst : E) : E := x - η • gEst

theorem asLsvrgXStep_def (η : ℝ) (x gEst : E) : asLsvrgXStep η x gEst = x - η • gEst := by rfl

@[simp, grind =]
theorem asLsvrgXStep_zero_lr (x gEst : E) : asLsvrgXStep 0 x gEst = x := by
  simp [asLsvrgXStep_def]

@[simp, grind =]
theorem asLsvrgXStep_zero_grad (η : ℝ) (x : E) : asLsvrgXStep η x 0 = x := by
  simp [asLsvrgXStep_def]

/-- Three-point momentum interpolation
$x^t = \theta_1 z^t + \theta_2 w^t + (1 - \theta_1 - \theta_2) v^t$ of AS-LKatyusha. -/
def asLkatyushaInterp (θ₁ θ₂ : ℝ) (z w v : E) : E := θ₁ • z + θ₂ • w + (1 - θ₁ - θ₂) • v

theorem asLkatyushaInterp_def (θ₁ θ₂ : ℝ) (z w v : E) :
    asLkatyushaInterp θ₁ θ₂ z w v = θ₁ • z + θ₂ • w + (1 - θ₁ - θ₂) • v := by rfl

@[simp, grind =]
theorem asLkatyushaInterp_same (θ₁ θ₂ : ℝ) (u : E) : asLkatyushaInterp θ₁ θ₂ u u u = u := by
  rw [asLkatyushaInterp_def, ← add_smul, ← add_smul]
  ring_nf
  exact one_smul ℝ u

/-- Exact rearrangement
$z - x = (\theta_2 / \theta_1) (x - w) + ((1 - \theta_1 - \theta_2) / \theta_1) (x - v)$ for
$x = \mathrm{asLkatyushaInterp}\,\theta_1\,\theta_2\,z\,w\,v$ when $\theta_1 \ne 0$. -/
theorem sub_asLkatyushaInterp_eq {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (z w v : E) :
    z - asLkatyushaInterp θ₁ θ₂ z w v =
      (θ₂ / θ₁) • (asLkatyushaInterp θ₁ θ₂ z w v - w) +
        ((1 - θ₁ - θ₂) / θ₁) • (asLkatyushaInterp θ₁ θ₂ z w v - v) := by
  set x : E := asLkatyushaInterp θ₁ θ₂ z w v
  have hx : θ₁ • z = x - θ₂ • w - (1 - θ₁ - θ₂) • v := by simp only [x, asLkatyushaInterp_def]; abel
  have hmul : θ₁ • (z - x) = θ₂ • (x - w) + (1 - θ₁ - θ₂) • (x - v) := by
    rw [smul_sub, hx]; match_scalars <;> ring
  calc
    z - x = θ₁⁻¹ • (θ₁ • (z - x)) := by rw [smul_smul, inv_mul_cancel₀ hθ₁, one_smul]
    _ = θ₁⁻¹ • (θ₂ • (x - w) + (1 - θ₁ - θ₂) • (x - v)) := by rw [hmul]
    _ = (θ₂ / θ₁) • (x - w) + ((1 - θ₁ - θ₂) / θ₁) • (x - v) := by
        rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]

/-- Proximal mirror step
$z^{t+1} = (1 + \eta \kappa)^{-1} (\eta \kappa x^t + z^t - (\eta / L) g_{\mathrm{est}})$ of
AS-LKatyusha. -/
def asLkatyushaZStep (η κ L : ℝ) (x z gEst : E) : E :=
  (1 + η * κ)⁻¹ • ((η * κ) • x + z - (η / L) • gEst)

theorem asLkatyushaZStep_def (η κ L : ℝ) (x z gEst : E) :
    asLkatyushaZStep η κ L x z gEst =
      (1 + η * κ)⁻¹ • ((η * κ) • x + z - (η / L) • gEst) := by rfl

/-- Linear coupling step $v^{t+1} = x^t + \theta_1 (z^{t+1} - z^t)$ of AS-LKatyusha. -/
def asLkatyushaVStep (θ₁ : ℝ) (x z zNext : E) : E := x + θ₁ • (zNext - z)

theorem asLkatyushaVStep_def (θ₁ : ℝ) (x z zNext : E) :
    asLkatyushaVStep θ₁ x z zNext = x + θ₁ • (zNext - z) := by rfl

@[simp, grind =]
theorem asLkatyushaVStep_self (θ₁ : ℝ) (x z : E) : asLkatyushaVStep θ₁ x z z = x := by
  simp [asLkatyushaVStep_def]

/-- Increment identity $v^{t+1} - x^t = \theta_1 (z^{t+1} - z^t)$ for `asLkatyushaVStep`. -/
theorem asLkatyushaVStep_sub_left (θ₁ : ℝ) (x z zNext : E) :
    asLkatyushaVStep θ₁ x z zNext - x = θ₁ • (zNext - z) := by
  rw [asLkatyushaVStep_def, add_sub_cancel_left]

end ModuleOperators

/-! ### Inner-product smoothness, variance identities, and deterministic Lemmas 1–6 -/

section InnerProductLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sampling variance $V(p) = V_e(p) - \Vert \nabla F(x) - \nabla F(w) \Vert^2$. -/
def samplingVar {n : ℕ} (g : Fin n → E → E) (x w : E) (p : Fin n → ℝ) : ℝ :=
  effSamplingVar g x w p - ‖TauCeti.finiteSumGrad g x - TauCeti.finiteSumGrad g w‖ ^ 2

theorem samplingVar_def {n : ℕ} (g : Fin n → E → E) (x w : E) (p : Fin n → ℝ) :
    samplingVar g x w p =
      effSamplingVar g x w p - ‖TauCeti.finiteSumGrad g x - TauCeti.finiteSumGrad g w‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem samplingVar_self {n : ℕ} (g : Fin n → E → E) (w : E) (p : Fin n → ℝ) :
    samplingVar g w w p = 0 := by simp [samplingVar_def]

/-- Sampling variance never exceeds effective sampling variance: $V(p) \le V_e(p)$. -/
theorem samplingVar_le_effSamplingVar {n : ℕ} (g : Fin n → E → E) (x w : E) (p : Fin n → ℝ) :
    samplingVar g x w p ≤ effSamplingVar g x w p := sub_le_self _ (sq_nonneg _)

/-- If each $(f_i, g_i)$ is $L_i$-smooth with `0 < n`, then `TauCeti.finiteSumObj f` has
$\bar{L}$-Lipschitz gradient `TauCeti.finiteSumGrad g` for $\bar{L} = \mathrm{avgSmoothness}\,L$. -/
theorem hasLipschitzGrad_finiteSumObj_avgSmoothness {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) :
    TauCeti.HasLipschitzGrad (avgSmoothness L)
      (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmax : TauCeti.HasLipschitzGrad (maxSmoothness hn L)
      (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) :=
    TauCeti.hasLipschitzGrad_finiteSumObj hn fun i ↦ (hsmooth i).mono (le_maxSmoothness hn L i)
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨avgSmoothness_nonneg fun i ↦ (hsmooth i).nonneg,
    hmax.hasFDerivAt, fun x y ↦ ?_⟩
  rw [TauCeti.finiteSumGrad_def, TauCeti.finiteSumGrad_def, ← smul_sub, ← sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), avgSmoothness_def]
  calc
    (n : ℝ)⁻¹ * ‖∑ i : Fin n, (g i x - g i y)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, L i * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ (hsmooth i).lipschitz x y)
          (inv_nonneg.mpr hn_pos.le)
    _ = (n : ℝ)⁻¹ * (∑ i : Fin n, L i) * ‖x - y‖ := by rw [← sum_mul, mul_assoc]

/-- Convexity and $\bar{L}$-smoothness of `TauCeti.finiteSumObj f` when `0 < n` and each $f_i$ is
globally convex and $L_i$-smooth. -/
theorem convexOn_and_hasLipschitzGrad_finiteSumObj {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) :
    ConvexOn ℝ univ (TauCeti.finiteSumObj f) ∧
      TauCeti.HasLipschitzGrad (avgSmoothness L)
        (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) :=
  ⟨TauCeti.convexOn_finiteSumObj hconv, hasLipschitzGrad_finiteSumObj_avgSmoothness hn hsmooth⟩

/-- Any minimal smoothness constant $L_F$ of `TauCeti.finiteSumObj f` satisfies
$L_F \le \bar{L}$. -/
theorem le_avgSmoothness_of_minimal {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ} {L_F : ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hmin : ∀ L' : ℝ,
      TauCeti.HasLipschitzGrad L' (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) → L_F ≤ L') :
    L_F ≤ avgSmoothness L :=
  hmin (avgSmoothness L) (hasLipschitzGrad_finiteSumObj_avgSmoothness hn hsmooth)

/-- At any global minimizer $x^\star$ of `TauCeti.finiteSumObj f` (`0 < n`),
`TauCeti.finiteSumGrad g xStar = 0`. -/
theorem finiteSumGrad_eq_zero_of_isMin {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) :
    TauCeti.finiteSumGrad g xStar = 0 :=
  (hasLipschitzGrad_finiteSumObj_avgSmoothness hn hsmooth).grad_eq_zero_of_isMin hxStar

/-- Convexity lower bound and $L$-smoothness quadratic upper bound on the Bregman divergence
$f(y) - f(x) - \langle g(x), y - x \rangle_\mathbb{R}$. -/
theorem bregman_nonneg_and_le_half_mul_norm_sq {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    0 ≤ f y - f x - ⟪g x, y - x⟫_ℝ ∧
      f y - f x - ⟪g x, y - x⟫_ℝ ≤ L / 2 * ‖x - y‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · linarith [hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) y]
  · have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x y
    rw [norm_sub_rev x y]; linarith

/-- Multiplication-cleared Bregman cocoercivity bound
$\Vert g(x) - g(y) \Vert^2 \le 2 L (f(y) - f(x) - \langle g(x), y - x \rangle_\mathbb{R})$ valid
for all $L \ge 0$, including $L = 0$. -/
theorem norm_grad_sub_sq_le_two_mul_bregman {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    ‖g x - g y‖ ^ 2 ≤ 2 * L * (f y - f x - ⟪g x, y - x⟫_ℝ) := by
  rcases eq_or_lt_of_le hsmooth.nonneg with rfl | hL
  · have hzero : ‖g x - g y‖ = 0 :=
      le_antisymm (by simpa using hsmooth.lipschitz x y) (norm_nonneg _)
    simp [hzero]
  · have hcoc := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hf hsmooth.hasFDerivAt
      hsmooth.apply_le_add_inner_add_div_norm_sq x y
    rw [norm_sub_rev (g y) (g x)] at hcoc
    have h2L : 0 < 2 * L := by positivity
    calc
      ‖g x - g y‖ ^ 2 = (2 * L) * (1 / (2 * L) * ‖g x - g y‖ ^ 2) := by field_simp [h2L.ne']
      _ ≤ 2 * L * (f y - f x - ⟪g x, y - x⟫_ℝ) := mul_le_mul_of_nonneg_left hcoc h2L.le

/-- Bregman cocoercivity lower bound
$\Vert g(x) - g(y) \Vert^2 / (2 L) \le f(y) - f(x) - \langle g(x), y - x \rangle_\mathbb{R}$ for
`0 < L`. -/
theorem norm_grad_sub_sq_div_two_mul_le_bregman {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (x y : E) : ‖g x - g y‖ ^ 2 / (2 * L) ≤ f y - f x - ⟪g x, y - x⟫_ℝ := by
  rw [div_le_iff₀ (by positivity : 0 < 2 * L), mul_comm]
  exact norm_grad_sub_sq_le_two_mul_bregman hf hsmooth x y

/-- Combined convex $L$-smooth Bregman bounds for `0 < L`. -/
theorem convex_smooth_bregman_bounds {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (x y : E) :
    (0 ≤ f y - f x - ⟪g x, y - x⟫_ℝ ∧ f y - f x - ⟪g x, y - x⟫_ℝ ≤ L / 2 * ‖x - y‖ ^ 2) ∧
      ‖g x - g y‖ ^ 2 / (2 * L) ≤ f y - f x - ⟪g x, y - x⟫_ℝ :=
  ⟨bregman_nonneg_and_le_half_mul_norm_sq hf hsmooth x y,
    norm_grad_sub_sq_div_two_mul_le_bregman hL hf hsmooth x y⟩

private lemma sum_prob_mul_norm_inv_smul_sub_sq {n : ℕ} {p : Fin n → ℝ}
    (hsum : ∑ i : Fin n, p i = 1) (hp_ne : ∀ i : Fin n, p i ≠ 0) (v : Fin n → E) :
    ∑ i : Fin n, p i * ‖(p i)⁻¹ • v i - ∑ j : Fin n, v j‖ ^ 2 =
      (∑ i : Fin n, ‖v i‖ ^ 2 / p i) - ‖∑ j : Fin n, v j‖ ^ 2 := by
  set S : E := ∑ j : Fin n, v j
  have hterm : ∀ i : Fin n,
      p i * ‖(p i)⁻¹ • v i - S‖ ^ 2 = ‖v i‖ ^ 2 / p i - 2 * ⟪v i, S⟫_ℝ + p i * ‖S‖ ^ 2 := by
    intro i
    have hpi := hp_ne i
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
    calc
      p i * ((p i)⁻¹ ^ 2 * ‖v i‖ ^ 2 - 2 * ((p i)⁻¹ * ⟪v i, S⟫_ℝ) + ‖S‖ ^ 2)
        = (p i * (p i)⁻¹ ^ 2) * ‖v i‖ ^ 2 - 2 * (p i * (p i)⁻¹) * ⟪v i, S⟫_ℝ +
            p i * ‖S‖ ^ 2 := by ring
      _ = ‖v i‖ ^ 2 / p i - 2 * ⟪v i, S⟫_ℝ + p i * ‖S‖ ^ 2 := by field_simp [hpi]
  calc
    ∑ i : Fin n, p i * ‖(p i)⁻¹ • v i - S‖ ^ 2
      = ∑ i : Fin n, (‖v i‖ ^ 2 / p i - 2 * ⟪v i, S⟫_ℝ + p i * ‖S‖ ^ 2) :=
        sum_congr rfl fun i _ ↦ hterm i
    _ = (∑ i : Fin n, ‖v i‖ ^ 2 / p i) - 2 * (∑ i : Fin n, ⟪v i, S⟫_ℝ) +
          (∑ i : Fin n, p i) * ‖S‖ ^ 2 := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
    _ = (∑ i : Fin n, ‖v i‖ ^ 2 / p i) - ‖S‖ ^ 2 := by
        rw [← sum_inner, hsum, real_inner_self_eq_norm_sq]; ring

/-- Exact variance identity $\sum_{i < n} p_i \Vert g_i - \nabla F(x) \Vert^2 = V(p)$ for any
strictly positive probability distribution $p$ on `Fin n`. -/
theorem sum_prob_mul_norm_asLsvrgGradEst_sub_sq {n : ℕ} (g : Fin n → E → E) (x w : E)
    {p : Fin n → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i : Fin n, 0 < p i) :
    ∑ i : Fin n, p i * ‖asLsvrgGradEst g x w p i - TauCeti.finiteSumGrad g x‖ ^ 2 =
      samplingVar g x w p := by
  set v : Fin n → E := fun i ↦ (n : ℝ)⁻¹ • (g i x - g i w)
  have hv_sum : ∑ j : Fin n, v j = TauCeti.finiteSumGrad g x - TauCeti.finiteSumGrad g w := by
    simp only [v, TauCeti.finiteSumGrad_def, ← smul_sum, ← smul_sub, sum_sub_distrib]
  have hv_sq : ∑ i : Fin n, ‖v i‖ ^ 2 / p i = effSamplingVar g x w p := by
    rw [effSamplingVar_def, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]; ring
  have hrew : ∀ i : Fin n,
      asLsvrgGradEst g x w p i - TauCeti.finiteSumGrad g x =
        (p i)⁻¹ • v i - ∑ j : Fin n, v j := fun i ↦ by
    rw [asLsvrgGradEst_apply, hv_sum]
    simp only [v, smul_smul, mul_inv_rev, mul_comm (p i)⁻¹ (n : ℝ)⁻¹]; abel
  simp only [hrew]
  rw [sum_prob_mul_norm_inv_smul_sub_sq hp.sum_eq_one (fun i ↦ (hp_pos i).ne') v,
    hv_sum, hv_sq, samplingVar_def]

/-- Sampling variance $V(p)$ is nonnegative for every strictly positive probability distribution
$p$ on `Fin n`. -/
theorem samplingVar_nonneg {n : ℕ} (g : Fin n → E → E) (x w : E)
    {p : Fin n → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i : Fin n, 0 < p i) :
    0 ≤ samplingVar g x w p := by
  rw [← sum_prob_mul_norm_asLsvrgGradEst_sub_sq g x w hp hp_pos]
  exact sum_nonneg fun i _ ↦ mul_nonneg (hp.nonneg i) (sq_nonneg _)

/-- Exact second-moment identity
$\sum_{i < n} p_i \Vert g_i \Vert^2 = V(p) + \Vert \nabla F(x) \Vert^2$ for `0 < n` and strictly
positive $p$. -/
theorem sum_prob_mul_norm_asLsvrgGradEst_sq {n : ℕ} (hn : 0 < n) (g : Fin n → E → E)
    (x w : E) {p : Fin n → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i : Fin n, 0 < p i) :
    ∑ i : Fin n, p i * ‖asLsvrgGradEst g x w p i‖ ^ 2 =
      samplingVar g x w p + ‖TauCeti.finiteSumGrad g x‖ ^ 2 := by
  have hunb := sum_prob_smul_asLsvrgGradEst hn g x w hp.sum_eq_one fun i ↦ (hp_pos i).ne'
  have hvar := sum_prob_mul_norm_asLsvrgGradEst_sub_sq g x w hp hp_pos
  have hterm : ∀ i : Fin n,
      p i * ‖asLsvrgGradEst g x w p i‖ ^ 2 =
        p i * ‖asLsvrgGradEst g x w p i - TauCeti.finiteSumGrad g x‖ ^ 2 +
          2 * ⟪p i • asLsvrgGradEst g x w p i, TauCeti.finiteSumGrad g x⟫_ℝ -
          p i * ‖TauCeti.finiteSumGrad g x‖ ^ 2 := fun i ↦ by
    rw [norm_sub_sq_real, real_inner_smul_left]; ring
  calc
    ∑ i : Fin n, p i * ‖asLsvrgGradEst g x w p i‖ ^ 2
      = ∑ i : Fin n, (p i * ‖asLsvrgGradEst g x w p i - TauCeti.finiteSumGrad g x‖ ^ 2 +
          2 * ⟪p i • asLsvrgGradEst g x w p i, TauCeti.finiteSumGrad g x⟫_ℝ -
          p i * ‖TauCeti.finiteSumGrad g x‖ ^ 2) := sum_congr rfl fun i _ ↦ hterm i
    _ = (∑ i : Fin n, p i * ‖asLsvrgGradEst g x w p i - TauCeti.finiteSumGrad g x‖ ^ 2) +
          2 * ⟪∑ i : Fin n, p i • asLsvrgGradEst g x w p i, TauCeti.finiteSumGrad g x⟫_ℝ -
          (∑ i : Fin n, p i) * ‖TauCeti.finiteSumGrad g x‖ ^ 2 := by
        rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_inner, ← sum_mul]
    _ = samplingVar g x w p + ‖TauCeti.finiteSumGrad g x‖ ^ 2 := by
        rw [hvar, hunb, hp.sum_eq_one, real_inner_self_eq_norm_sq]; ring

/-- Uniform average of component Bregman divergences equals the Bregman divergence of
`TauCeti.finiteSumObj f`. -/
theorem avg_bregman_eq_finiteSumObj_bregman {n : ℕ} (f : Fin n → E → ℝ) (g : Fin n → E → E)
    (x y : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (f i y - f i x - ⟪g i x, y - x⟫_ℝ) =
      TauCeti.finiteSumObj f y - TauCeti.finiteSumObj f x -
        ⟪TauCeti.finiteSumGrad g x, y - x⟫_ℝ := by
  simp only [TauCeti.finiteSumObj_def, TauCeti.finiteSumGrad_def, real_inner_smul_left,
    sum_inner, sum_sub_distrib]; ring

/-- Inverse-smoothness-weighted gradient-difference average bounded by twice the finite-sum
Bregman divergence. -/
theorem avg_norm_grad_sub_sq_div_le_bregman {n : ℕ} {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hL : ∀ i : Fin n, 0 < L i) (x y : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 / L i ≤
      2 * (TauCeti.finiteSumObj f y - TauCeti.finiteSumObj f x -
        ⟪TauCeti.finiteSumGrad g x, y - x⟫_ℝ) := by
  have hcomp : ∀ i : Fin n,
      ‖g i x - g i y‖ ^ 2 / L i ≤ 2 * (f i y - f i x - ⟪g i x, y - x⟫_ℝ) := fun i ↦ by
    have hb := norm_grad_sub_sq_div_two_mul_le_bregman (hL i) (hconv i) (hsmooth i) x y
    calc
      ‖g i x - g i y‖ ^ 2 / L i = 2 * (‖g i x - g i y‖ ^ 2 / (2 * L i)) := by ring
      _ ≤ 2 * (f i y - f i x - ⟪g i x, y - x⟫_ℝ) :=
        mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 / L i
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, 2 * (f i y - f i x - ⟪g i x, y - x⟫_ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hcomp i)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (f i y - f i x - ⟪g i x, y - x⟫_ℝ)) := by
        rw [← mul_sum]; ring
    _ = 2 * (TauCeti.finiteSumObj f y - TauCeti.finiteSumObj f x -
          ⟪TauCeti.finiteSumGrad g x, y - x⟫_ℝ) := by rw [avg_bregman_eq_finiteSumObj_bregman]

/-- Effective sampling variance under importance sampling bounded by
$2 \bar{L} (F(w) - F(x) - \langle \nabla F(x), w - x \rangle_\mathbb{R})$. -/
theorem effSamplingVar_importanceSamplingDist_le_bregman {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hL : ∀ i : Fin n, 0 < L i) (x w : E) :
    effSamplingVar g x w (importanceSamplingDist L) ≤
      2 * avgSmoothness L * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f x -
        ⟪TauCeti.finiteSumGrad g x, w - x⟫_ℝ) := by
  rw [effSamplingVar_importanceSamplingDist hn hL, div_eq_mul_inv, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (avg_norm_grad_sub_sq_div_le_bregman hconv hsmooth hL x w)
    (avgSmoothness_pos hn hL).le).trans_eq (by ring)

/-- Suboptimality bound $\mathcal{D}(x^\star, w) \le 2 (F(w) - F(x^\star))$ at a global minimizer
$x^\star$ of `TauCeti.finiteSumObj f`. -/
theorem controlVariateDist_le_two_mul_sub {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hL : ∀ i : Fin n, 0 < L i)
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (w : E) :
    controlVariateDist L g xStar w ≤
      2 * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f xStar) := by
  have hsymm : controlVariateDist L g xStar w =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i xStar - g i w‖ ^ 2 / L i := by
    rw [controlVariateDist_def]; congr 1; exact sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
  rw [hsymm]
  have hb := avg_norm_grad_sub_sq_div_le_bregman hconv hsmooth hL xStar w
  simpa [finiteSumGrad_eq_zero_of_isMin hn hsmooth hxStar] using hb

/-- Deterministic coin-flip recursion bound for `controlVariateDist` (`0 ≤ ρ`). -/
theorem weighted_controlVariateDist_le {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hL : ∀ i : Fin n, 0 < L i)
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x w : E) :
    (1 - ρ) * controlVariateDist L g xStar w + ρ * controlVariateDist L g xStar x ≤
      2 * ρ * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
        (1 - ρ) * controlVariateDist L g xStar w := by
  linarith [mul_le_mul_of_nonneg_left
    (controlVariateDist_le_two_mul_sub hn hconv hsmooth hL hxStar x) hρ]

private lemma norm_sub_sq_le_two_mul_add_two_mul (a b c : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a - c‖ ^ 2 + 2 * ‖b - c‖ ^ 2 := by
  have h1 : a - b = (a - c) - (b - c) := by abel
  have hnonneg : 0 ≤ ‖(a - c) + (b - c)‖ ^ 2 := sq_nonneg _
  rw [h1, norm_sub_sq_real]; rw [norm_add_sq_real] at hnonneg; linarith

/-- Importance-sampling effective variance bound in terms of suboptimality and control-variate
distance: $V_e(\mathbf{p}^{\mathrm{IS}}) \le 4 \bar{L} (F(x) - F(x^\star)) +
2 \bar{L} \mathcal{D}(x^\star, w)$. -/
theorem effSamplingVar_importanceSamplingDist_le {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hL : ∀ i : Fin n, 0 < L i)
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (x w : E) :
    effSamplingVar g x w (importanceSamplingDist L) ≤
      4 * avgSmoothness L * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
        2 * avgSmoothness L * controlVariateDist L g xStar w := by
  rw [effSamplingVar_importanceSamplingDist hn hL]
  have hterm : ∀ i : Fin n,
      ‖g i x - g i w‖ ^ 2 / L i ≤
        2 * (‖g i x - g i xStar‖ ^ 2 / L i) + 2 * (‖g i w - g i xStar‖ ^ 2 / L i) := fun i ↦ by
    have hdiv := div_le_div_of_nonneg_right
      (norm_sub_sq_le_two_mul_add_two_mul (g i x) (g i w) (g i xStar)) (hL i).le
    linarith [show (2 * ‖g i x - g i xStar‖ ^ 2 + 2 * ‖g i w - g i xStar‖ ^ 2) / L i =
      2 * (‖g i x - g i xStar‖ ^ 2 / L i) + 2 * (‖g i w - g i xStar‖ ^ 2 / L i) by ring]
  have hsplit : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i w‖ ^ 2 / L i ≤
      2 * controlVariateDist L g xStar x + 2 * controlVariateDist L g xStar w := by
    calc
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i w‖ ^ 2 / L i
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
            (2 * (‖g i x - g i xStar‖ ^ 2 / L i) + 2 * (‖g i w - g i xStar‖ ^ 2 / L i)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hterm i)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = 2 * controlVariateDist L g xStar x + 2 * controlVariateDist L g xStar w := by
          simp only [controlVariateDist_def, sum_add_distrib, ← mul_sum]; ring
  have hx := controlVariateDist_le_two_mul_sub hn hconv hsmooth hL hxStar x
  have hcomb : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i w‖ ^ 2 / L i ≤
      4 * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
        2 * controlVariateDist L g xStar w := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (avgSmoothness_pos hn hL).le
  linarith [show avgSmoothness L / (n : ℝ) * ∑ i : Fin n, ‖g i x - g i w‖ ^ 2 / L i =
    avgSmoothness L * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i w‖ ^ 2 / L i) by ring]

/-- Importance-sampling effective variance bound purely in terms of suboptimalities:
$V_e(\mathbf{p}^{\mathrm{IS}}) \le 4 \bar{L} (F(x) - F(x^\star)) +
4 \bar{L} (F(w) - F(x^\star))$. -/
theorem effSamplingVar_importanceSamplingDist_le_four_mul {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hL : ∀ i : Fin n, 0 < L i)
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (x w : E) :
    effSamplingVar g x w (importanceSamplingDist L) ≤
      4 * avgSmoothness L * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
        4 * avgSmoothness L * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f xStar) := by
  have h1 := effSamplingVar_importanceSamplingDist_le hn hconv hsmooth hL hxStar x w
  have hw := mul_le_mul_of_nonneg_left
    (controlVariateDist_le_two_mul_sub hn hconv hsmooth hL hxStar w)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (avgSmoothness_pos hn hL).le)
  linarith

/-- Variance bound for `asLsvrgGradEst` in terms of suboptimality and `controlVariateDist`. -/
theorem sum_prob_mul_norm_asLsvrgGradEst_sub_sq_le_controlVariate {n : ℕ} (hn : 0 < n)
    {L : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hL : ∀ i : Fin n, 0 < L i)
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (x w : E)
    {p : Fin n → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i : Fin n, 0 < p i) :
    ∑ i : Fin n, p i * ‖asLsvrgGradEst g x w p i - TauCeti.finiteSumGrad g x‖ ^ 2 ≤
      4 * avgSmoothness L * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
        2 * avgSmoothness L * controlVariateDist L g xStar w +
        (effSamplingVar g x w p - effSamplingVar g x w (importanceSamplingDist L)) := by
  rw [sum_prob_mul_norm_asLsvrgGradEst_sub_sq g x w hp hp_pos]
  linarith [samplingVar_le_effSamplingVar g x w p,
    effSamplingVar_importanceSamplingDist_le hn hconv hsmooth hL hxStar x w]

/-- Variance bound for `asLsvrgGradEst` purely in terms of objective suboptimalities. -/
theorem sum_prob_mul_norm_asLsvrgGradEst_sub_sq_le {n : ℕ} (hn : 0 < n)
    {L : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hL : ∀ i : Fin n, 0 < L i)
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (x w : E)
    {p : Fin n → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i : Fin n, 0 < p i) :
    ∑ i : Fin n, p i * ‖asLsvrgGradEst g x w p i - TauCeti.finiteSumGrad g x‖ ^ 2 ≤
      4 * avgSmoothness L * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
        4 * avgSmoothness L * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f xStar) +
        (effSamplingVar g x w p - effSamplingVar g x w (importanceSamplingDist L)) := by
  rw [sum_prob_mul_norm_asLsvrgGradEst_sub_sq g x w hp hp_pos]
  linarith [samplingVar_le_effSamplingVar g x w p,
    effSamplingVar_importanceSamplingDist_le_four_mul hn hconv hsmooth hL hxStar x w]

private lemma inner_sub_sub_eq_half (a b c : E) :
    ⟪a - b, c - b⟫_ℝ = (‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 - ‖a - c‖ ^ 2) / 2 := by
  have h : ‖a - c‖ ^ 2 = ‖(a - b) - (c - b)‖ ^ 2 := by congr 2; abel
  rw [h, norm_sub_sq_real (a - b) (c - b), norm_sub_rev c b]; ring

/-- Deterministic mirror-step potential inequality for `asLkatyushaZStep`: for `0 < Lbar`,
`0 < η`, `0 ≤ μ`, and $\kappa = \mu / \bar{L}$,
$\frac{\bar{L}}{2 \eta} \Vert z - z^+ \Vert^2 + \mathcal{Z}(z^+) -
(1 + \eta \kappa)^{-1} \mathcal{Z}(z) \le
\langle g_{\mathrm{est}}, x^\star - z^+ \rangle_\mathbb{R} +
\frac{\mu}{2} \Vert x - x^\star \Vert^2$. -/
theorem katyushaZPotential_step_le {Lbar η μ : ℝ} (hLbar : 0 < Lbar) (hη : 0 < η)
    (hμ : 0 ≤ μ) (x z gEst xStar : E) :
    Lbar / (2 * η) * ‖z - asLkatyushaZStep η (μ / Lbar) Lbar x z gEst‖ ^ 2 +
        katyushaZPotential Lbar η (μ / Lbar) xStar
          (asLkatyushaZStep η (μ / Lbar) Lbar x z gEst) -
        (1 + η * (μ / Lbar))⁻¹ * katyushaZPotential Lbar η (μ / Lbar) xStar z ≤
      ⟪gEst, xStar - asLkatyushaZStep η (μ / Lbar) Lbar x z gEst⟫_ℝ +
        μ / 2 * ‖x - xStar‖ ^ 2 := by
  set κ : ℝ := μ / Lbar
  set zNext : E := asLkatyushaZStep η κ Lbar x z gEst
  have hκ_nonneg : 0 ≤ κ := div_nonneg hμ hLbar.le
  have h1κ : 0 < 1 + η * κ := by positivity
  have hLbar_κ : Lbar * κ = μ := mul_div_cancel₀ μ hLbar.ne'
  have hz_eq : (1 + η * κ) • zNext = (η * κ) • x + z - (η / Lbar) • gEst := by
    simp only [zNext, asLkatyushaZStep_def]; rw [smul_smul, mul_inv_cancel₀ h1κ.ne', one_smul]
  have hg_eq : gEst = μ • (x - zNext) + (Lbar / η) • (z - zNext) := by
    have hstep : (η / Lbar) • gEst = (η * κ) • (x - zNext) + (z - zNext) := by
      calc
        (η / Lbar) • gEst = (η * κ) • x + z - ((η * κ) • x + z - (η / Lbar) • gEst) := by abel
        _ = (η * κ) • x + z - (1 + η * κ) • zNext := by rw [hz_eq]
        _ = (η * κ) • (x - zNext) + (z - zNext) := by match_scalars <;> ring
    calc
      gEst = (Lbar / η) • ((η / Lbar) • gEst) := by
        rw [smul_smul, show Lbar / η * (η / Lbar) = 1 by field_simp [hLbar.ne', hη.ne'], one_smul]
      _ = (Lbar / η) • ((η * κ) • (x - zNext) + (z - zNext)) := by rw [hstep]
      _ = μ • (x - zNext) + (Lbar / η) • (z - zNext) := by
        rw [smul_add, smul_smul]; congr 2
        calc Lbar / η * (η * κ) = Lbar * κ := by field_simp [hη.ne']
          _ = μ := hLbar_κ
  have hin : ⟪gEst, xStar - zNext⟫_ℝ =
      μ * ((‖x - zNext‖ ^ 2 + ‖zNext - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2) / 2) +
        (Lbar / η) * ((‖z - zNext‖ ^ 2 + ‖zNext - xStar‖ ^ 2 - ‖z - xStar‖ ^ 2) / 2) := by
    rw [hg_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_sub_sub_eq_half x zNext xStar, inner_sub_sub_eq_half z zNext xStar]
  have hZ_coeff : Lbar * (1 + η * κ) / (2 * η) = μ / 2 + Lbar / (2 * η) := by
    calc Lbar * (1 + η * κ) / (2 * η) = (Lbar + η * (Lbar * κ)) / (2 * η) := by ring
      _ = (Lbar + η * μ) / (2 * η) := by rw [hLbar_κ]
      _ = μ / 2 + Lbar / (2 * η) := by field_simp [hη.ne']; ring
  have hZ0_coeff : (1 + η * κ)⁻¹ * (Lbar * (1 + η * κ) / (2 * η)) = Lbar / (2 * η) := by
    field_simp [h1κ.ne', hη.ne']
  have hdiff :
      (⟪gEst, xStar - zNext⟫_ℝ + μ / 2 * ‖x - xStar‖ ^ 2) -
        (Lbar / (2 * η) * ‖z - zNext‖ ^ 2 +
          katyushaZPotential Lbar η κ xStar zNext -
          (1 + η * κ)⁻¹ * katyushaZPotential Lbar η κ xStar z) =
      μ / 2 * ‖x - zNext‖ ^ 2 := by
    rw [katyushaZPotential_def, katyushaZPotential_def, hin, ← mul_assoc (1 + η * κ)⁻¹,
      hZ0_coeff, hZ_coeff]
    ring
  linarith [mul_nonneg (by positivity : 0 ≤ μ / 2) (sq_nonneg ‖x - zNext‖)]

/-- Specialization of `katyushaZPotential_step_le` to $\bar{L} = \mathrm{avgSmoothness}\,L$. -/
theorem katyushaZPotential_avgSmoothness_step_le {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 < L i) {η μ : ℝ} (hη : 0 < η) (hμ : 0 ≤ μ)
    (x z gEst xStar : E) :
    avgSmoothness L / (2 * η) *
        ‖z - asLkatyushaZStep η (μ / avgSmoothness L) (avgSmoothness L) x z gEst‖ ^ 2 +
        katyushaZPotential (avgSmoothness L) η (μ / avgSmoothness L) xStar
          (asLkatyushaZStep η (μ / avgSmoothness L) (avgSmoothness L) x z gEst) -
        (1 + η * (μ / avgSmoothness L))⁻¹ *
          katyushaZPotential (avgSmoothness L) η (μ / avgSmoothness L) xStar z ≤
      ⟪gEst,
        xStar - asLkatyushaZStep η (μ / avgSmoothness L) (avgSmoothness L) x z gEst⟫_ℝ +
        μ / 2 * ‖x - xStar‖ ^ 2 :=
  katyushaZPotential_step_le (avgSmoothness_pos hn hL) hη hμ x z gEst xStar

/-- Coupled-step descent inequality for any `Lbar`-smooth function $(F, \nabla F)$ with
`0 < Lbar`, `0 < η`, `0 < θ₁`, and `η * θ₁ < 1`. -/
theorem asLkatyushaVStep_sub_le {Lbar η θ₁ : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad Lbar F gradF)
    (hLbar : 0 < Lbar) (hη : 0 < η) (hθ₁ : 0 < θ₁) (hηθ : η * θ₁ < 1)
    (x z zNext gEst : E) :
    θ₁⁻¹ * (F (asLkatyushaVStep θ₁ x z zNext) - F x) -
        η / (2 * Lbar * (1 - η * θ₁)) * ‖gEst - gradF x‖ ^ 2 ≤
      Lbar / (2 * η) * ‖zNext - z‖ ^ 2 + ⟪gEst, zNext - z⟫_ℝ := by
  set vNext : E := asLkatyushaVStep θ₁ x z zNext
  have hv_diff : vNext - x = θ₁ • (zNext - z) := asLkatyushaVStep_sub_left θ₁ x z zNext
  have h1m : 0 < 1 - η * θ₁ := sub_pos.mpr hηθ
  have hα_pos : 0 < Lbar * (1 - η * θ₁) / (η * θ₁) := by positivity
  set α : ℝ := Lbar * (1 - η * θ₁) / (η * θ₁)
  have hdesc : F vNext - F x ≤ ⟪gradF x, vNext - x⟫_ℝ + Lbar / 2 * ‖vNext - x‖ ^ 2 := by
    linarith [hsmooth.apply_le_add_inner_add_div_norm_sq x vNext]
  have hyoung : -(1 / (2 * α) * ‖gEst - gradF x‖ ^ 2) ≤
      ⟪gEst - gradF x, vNext - x⟫_ℝ + α / 2 * ‖vNext - x‖ ^ 2 := by
    have hsq : 0 ≤ 1 / (2 * α) * ‖(gEst - gradF x) + α • (vNext - x)‖ ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow,
      real_inner_smul_right] at hsq
    have hexp : 1 / (2 * α) * (‖gEst - gradF x‖ ^ 2 + 2 * (α * ⟪gEst - gradF x, vNext - x⟫_ℝ) +
        α ^ 2 * ‖vNext - x‖ ^ 2) =
        1 / (2 * α) * ‖gEst - gradF x‖ ^ 2 + ⟪gEst - gradF x, vNext - x⟫_ℝ +
          α / 2 * ‖vNext - x‖ ^ 2 := by field_simp [hα_pos.ne']
    linarith
  have hsum_in : ⟪gradF x, vNext - x⟫_ℝ + ⟪gEst - gradF x, vNext - x⟫_ℝ = ⟪gEst, vNext - x⟫_ℝ := by
    rw [← inner_add_left, add_sub_cancel]
  have hcoeff_v : Lbar / 2 * ‖vNext - x‖ ^ 2 + α / 2 * ‖vNext - x‖ ^ 2 =
      Lbar / (2 * η * θ₁) * ‖vNext - x‖ ^ 2 := by
    simp only [α]; field_simp [hη.ne', hθ₁.ne']; ring
  have hcoeff_g : θ₁⁻¹ * (1 / (2 * α)) = η / (2 * Lbar * (1 - η * θ₁)) := by
    simp only [α]; field_simp [hLbar.ne', h1m.ne', hη.ne', hθ₁.ne']
  have hv_norm : ‖vNext - x‖ ^ 2 = θ₁ ^ 2 * ‖zNext - z‖ ^ 2 := by
    rw [hv_diff, norm_smul, Real.norm_of_nonneg hθ₁.le, mul_pow]
  have hv_in : ⟪gEst, vNext - x⟫_ℝ = θ₁ * ⟪gEst, zNext - z⟫_ℝ := by
    rw [hv_diff, real_inner_smul_right]
  have hraw : (F vNext - F x) - 1 / (2 * α) * ‖gEst - gradF x‖ ^ 2 ≤
      ⟪gEst, vNext - x⟫_ℝ + Lbar / (2 * η * θ₁) * ‖vNext - x‖ ^ 2 := by linarith
  calc
    θ₁⁻¹ * (F vNext - F x) - η / (2 * Lbar * (1 - η * θ₁)) * ‖gEst - gradF x‖ ^ 2
      = θ₁⁻¹ * ((F vNext - F x) - 1 / (2 * α) * ‖gEst - gradF x‖ ^ 2) := by
        rw [← hcoeff_g]; ring
    _ ≤ θ₁⁻¹ * (⟪gEst, vNext - x⟫_ℝ + Lbar / (2 * η * θ₁) * ‖vNext - x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hθ₁.le)
    _ = Lbar / (2 * η) * ‖zNext - z‖ ^ 2 + ⟪gEst, zNext - z⟫_ℝ := by
        rw [hv_in, hv_norm]; field_simp [hη.ne', hθ₁.ne']; ring

/-- Coupled-step descent inequality for `TauCeti.finiteSumObj f` with
$\bar{L} = \mathrm{avgSmoothness}\,L$. -/
theorem finiteSumObj_asLkatyushaVStep_le {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hL : ∀ i : Fin n, 0 < L i) {η θ₁ : ℝ} (hη : 0 < η) (hθ₁ : 0 < θ₁) (hηθ : η * θ₁ < 1)
    (x z zNext gEst : E) :
    θ₁⁻¹ * (TauCeti.finiteSumObj f (asLkatyushaVStep θ₁ x z zNext) -
          TauCeti.finiteSumObj f x) -
        η / (2 * avgSmoothness L * (1 - η * θ₁)) *
          ‖gEst - TauCeti.finiteSumGrad g x‖ ^ 2 ≤
      avgSmoothness L / (2 * η) * ‖zNext - z‖ ^ 2 + ⟪gEst, zNext - z⟫_ℝ :=
  asLkatyushaVStep_sub_le (hasLipschitzGrad_finiteSumObj_avgSmoothness hn hsmooth)
    (avgSmoothness_pos hn hL) hη hθ₁ hηθ x z zNext gEst

/-- For $\eta = \theta_2 / ((1 + \theta_2) \theta_1)$ with `0 < θ₁` and `0 < θ₂`,
$\eta \theta_1 < 1$. -/
theorem katyushaEta_mul_theta_lt_one {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    θ₂ / ((1 + θ₂) * θ₁) * θ₁ < 1 := by
  have h1 : 0 < 1 + θ₂ := by linarith
  rw [show θ₂ / ((1 + θ₂) * θ₁) * θ₁ = θ₂ / (1 + θ₂) by field_simp [h1.ne', hθ₁.ne'],
    div_lt_one h1]
  linarith

/-- Under $\eta = \theta_2 / ((1 + \theta_2) \theta_1)$ with `0 < θ₁`, `0 < θ₂`, and `Lbar ≠ 0`,
$\frac{\eta}{2 \bar{L} (1 - \eta \theta_1)} = \frac{\theta_2}{2 \bar{L} \theta_1}$. -/
theorem katyushaEta_coeff_eq {Lbar θ₁ θ₂ : ℝ} (hLbar : Lbar ≠ 0) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) :
    let η := θ₂ / ((1 + θ₂) * θ₁)
    η / (2 * Lbar * (1 - η * θ₁)) = θ₂ / (2 * Lbar * θ₁) := by
  dsimp only; have h1 : 0 < 1 + θ₂ := by linarith
  field_simp [hLbar, hθ₁.ne', h1.ne']; ring

/-- Specialization of `finiteSumObj_asLkatyushaVStep_le` at
$\eta = \theta_2 / ((1 + \theta_2) \theta_1)$. -/
theorem finiteSumObj_asLkatyushaVStep_le_of_eta_eq {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hL : ∀ i : Fin n, 0 < L i) {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (x z zNext gEst : E) :
    let η := θ₂ / ((1 + θ₂) * θ₁)
    θ₁⁻¹ * (TauCeti.finiteSumObj f (asLkatyushaVStep θ₁ x z zNext) -
          TauCeti.finiteSumObj f x) -
        θ₂ / (2 * avgSmoothness L * θ₁) *
          ‖gEst - TauCeti.finiteSumGrad g x‖ ^ 2 ≤
      avgSmoothness L / (2 * η) * ‖zNext - z‖ ^ 2 + ⟪gEst, zNext - z⟫_ℝ := by
  dsimp only
  set η : ℝ := θ₂ / ((1 + θ₂) * θ₁)
  have hη : 0 < η := div_pos hθ₂ (mul_pos (by linarith) hθ₁)
  have hLbar : 0 < avgSmoothness L := avgSmoothness_pos hn hL
  have hmain := finiteSumObj_asLkatyushaVStep_le hn hsmooth hL hη hθ₁
    (katyushaEta_mul_theta_lt_one hθ₁ hθ₂) x z zNext gEst
  rwa [katyushaEta_coeff_eq hLbar.ne' hθ₁ hθ₂] at hmain

end InnerProductLemmas

/-! ### Non-vacuity and strict dynamic-vs-importance sampling witness -/

section Witness

/-- Concrete two-component strongly convex optimization problem on `ℝ` simultaneously inhabiting
convexity, heterogeneous positive $L_i$-smoothness ($1 < L_{\max} / \bar{L}$), positive
optimization heterogeneity ($\sigma_\star^2 > 0$), global optimality, and a strict variance gap
$V_e(\mathbf{p}_\star) < V_e(\mathbf{p}^{\mathrm{IS}})$. -/
theorem exists_heterogeneous_adaptive_sampling_witness :
    ∃ (L : Fin 2 → ℝ) (f : Fin 2 → ℝ → ℝ) (g : Fin 2 → ℝ → ℝ) (xStar x w : ℝ),
      (∀ i : Fin 2, 0 < L i) ∧
      (∀ i : Fin 2, ConvexOn ℝ univ (f i)) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) ∧
      StrongConvexOn univ (1 / 2 : ℝ) (TauCeti.finiteSumObj f) ∧
      IsMinOn (TauCeti.finiteSumObj f) univ xStar ∧
      1 < smoothnessHeterogeneity (by decide : 0 < 2) L ∧
      0 < optHeterogeneity g xStar ∧
      effSamplingVar g x w (oracleSamplingDist g x w) <
        effSamplingVar g x w (importanceSamplingDist L) := by
  let L : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let f : Fin 2 → ℝ → ℝ := fun i u ↦ if i = 0 then u ^ 2 / 2 else u
  let g : Fin 2 → ℝ → ℝ := fun i u ↦ if i = 0 then u else 1
  refine ⟨L, f, g, -1, 1, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [L]
  · intro i; fin_cases i
    · change ConvexOn ℝ univ (fun u : ℝ ↦ u ^ 2 / 2)
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
    · change ConvexOn ℝ univ (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      exact LinearMap.id.convexOn convex_univ
  · intro i; fin_cases i
    · simpa [L, f, g, Real.norm_eq_abs, sq_abs] using
        (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ))
    · change TauCeti.HasLipschitzGrad 2 (fun u : ℝ ↦ u) (fun _ : ℝ ↦ (1 : ℝ))
      refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, fun u ↦ ?_, fun u v ↦ by simp⟩
      have hid : innerSL ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by ext; simp
      rw [hid]
      exact (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt
  · refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [TauCeti.finiteSumObj_def, Fin.sum_univ_two, f, Fin.isValue, ↓reduceIte,
      one_ne_zero, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
  · intro u _
    change TauCeti.finiteSumObj f (-1) ≤ TauCeti.finiteSumObj f u
    simp only [TauCeti.finiteSumObj_def, Fin.sum_univ_two, f, Fin.isValue, ↓reduceIte,
      one_ne_zero]
    nlinarith [sq_nonneg (u + 1)]
  · have havg : avgSmoothness L = 3 / 2 := by
      simp [avgSmoothness_def, Fin.sum_univ_two, L]; norm_num
    have hmax : maxSmoothness (by decide : 0 < 2) L = 2 := by
      refine le_antisymm ?_ (le_maxSmoothness (by decide : 0 < 2) L 1)
      simp only [maxSmoothness_def, sup'_le_iff]
      intro i _; fin_cases i <;> simp [L]
    rw [smoothnessHeterogeneity_def, havg, hmax]; norm_num
  · simp [optHeterogeneity_def, g]
  · have horacle : effSamplingVar g 1 0 (oracleSamplingDist g 1 0) = 1 / 4 := by
      rw [effSamplingVar_oracleSamplingDist_eq]; simp [Fin.sum_univ_two, g]; norm_num
    have his : effSamplingVar g 1 0 (importanceSamplingDist L) = 3 / 4 := by
      simp [effSamplingVar_def, importanceSamplingDist_apply, Fin.sum_univ_two, L, g]; norm_num
    linarith

end Witness

end Papers.arxiv_2201_13387
