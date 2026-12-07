module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonas Berx, "Hierarchical deposition and scale-free networks: a visibility algorithm approach",
arXiv:2202.05125 (v3), https://arxiv.org/abs/2202.05125, published in Phys. Rev. E 106, 064305
(2022), https://doi.org/10.1103/PhysRevE.106.064305. Original paper copyright (c) 2022 Jonas Berx,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2202_05125.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hierarchical Random Deposition Model (HRDM): Walk, Invariance, and Moments

This module formalizes Section III and Appendix B of Jonas Berx, *"Hierarchical deposition and
scale-free networks: a visibility algorithm approach"* (`arXiv:2202.05125v3`):

1. **HRDM geometric random walk**: `hrdmStepPMF`, `hrdmMeasure`, `hrdmStep`,
   `hrdmPartialHeight`, `hrdmHeight`, `hrdmStep_iIndepFun`, uniform convergence, and
   `hrdmHeightLaw`.
2. **Retrodictivity ($\lambda \ge 3$) vs. non-retrodictivity ($\lambda = 2$)**:
   `hrdmPartialHeight_injective_of_three_le` and `hrdmPartialHeight_not_injective_two`.
3. **Spatial hierarchical $\lambda$-ary tree HRDM, parameter invariance,
   and flat boundaries**: `hrdmBlockIndex`, `hrdmSpatialMeasure`, `hrdmSpatialHeight`,
   single-site marginal equivalence `hrdmSpatialHeight_marginal_eq_partialHeight`,
   distributional invariance of `horizontalVisibilityGraph (hrdmSpatialHeight lam n Ω)` (and
   all graph observables) across `(1 - a, a)`, `(1 - a, 0)`, and `(0, a)` for `a ∈ Set.Icc 0 1`,
   exact tree-edge probability `1 / 8` at `(\lambda = 3, n = 2, P = 1/2, Q = 1/2)`, plus
   path-graph collapse (interior degree `2`, mean degree `2 * (1 - 1 / λ^n)`, zero local
   clustering) at `(0, 0)` and `(1, 0)`.
4. **Characteristic function and exact moments**:
   infinite-product formula `charFun_hrdmHeightLaw`, exact mean `(P - Q) / (λ - 1)`, exact
   variance `((P + Q) - (P - Q)^2) / (λ^2 - 1)`, and numerical checks at `(3, 1/2, 1/2)` and
   `(3, 1/3, 1/4)`.

## Main declarations

- `Papers.arxiv_2202_05125.hrdmStepPMF`, `Papers.arxiv_2202_05125.hrdmMeasure`: single-step PMF
  and infinite product probability measure on `ℕ → Fin 3`.
- `Papers.arxiv_2202_05125.hrdmStep`, `Papers.arxiv_2202_05125.hrdmPartialHeight`,
  `Papers.arxiv_2202_05125.hrdmHeight`, `Papers.arxiv_2202_05125.hrdmHeightLaw`: HRDM
  geometric random walk and limiting height law.
- `Papers.arxiv_2202_05125.hrdmPartialHeight_injective_of_three_le`,
  `Papers.arxiv_2202_05125.hrdmPartialHeight_not_injective_two`: retrodictivity dichotomy.
- `Papers.arxiv_2202_05125.hrdmBlockIndex`, `Papers.arxiv_2202_05125.hrdmSpatialMeasure`,
  `Papers.arxiv_2202_05125.hrdmSpatialHeight`,
  `Papers.arxiv_2202_05125.hrdmSpatialHeight_marginal_eq_partialHeight`,
  `Papers.arxiv_2202_05125.hrdmSpatialGraph_param_invariance_left`,
  `Papers.arxiv_2202_05125.hrdmSpatialGraph_param_invariance_right`,
  `Papers.arxiv_2202_05125.hrdmSpatialGraph_adj_zero_two_prob_three_two`: spatial tree HRDM
  field, marginal agreement, HVG invariance, and tree-correlation witness.
- `Papers.arxiv_2202_05125.charFun_hrdmHeightLaw`,
  `Papers.arxiv_2202_05125.hrdmHeight_mean`, `Papers.arxiv_2202_05125.hrdmHeight_variance`:
  characteristic function and exact moments.

## Source correspondence

- , : `hrdmStepPMF`, `hrdmMeasure`,
  `hrdmStep`, `hrdmPartialHeight`, `hrdmHeight`, `hrdmHeightLaw`.
- Sec. III.A (retrodictivity): `hrdmPartialHeight_injective_of_three_le`,
  `hrdmPartialHeight_not_injective_two`.
- Sec. III.A: `hrdmSpatialMeasure`,
  `hrdmSpatialHeight`, `hrdmSpatialHeight_marginal_eq_partialHeight`,
  `hrdmSpatialGraph_param_invariance_left`, `hrdmSpatialGraph_param_invariance_right`,
  `hrdmSpatialGraph_expectation_invariance_left`, `hrdmSpatialGraph_expectation_invariance_right`,
  `hrdmSpatialGraph_adj_zero_two_prob_three_two`.
- Sec. III.A (flat boundary graphs): `hrdmSpatialGraph_ae_eq_pathGraph_zero`,
  `hrdmSpatialGraph_ae_eq_pathGraph_one`, `pathGraph_degree_interior`, `pathGraph_mean_degree`,
  `pathGraph_localClusteringCoeff_eq_zero`.
- : `hrdmCharFactor`, `charFun_hrdmHeightLaw`.
- App. B (mean and variance): `hrdmHeight_mean`, `hrdmHeight_variance`,
  `hrdmHeight_mean_half_half`, `hrdmHeight_variance_half_half`,
  `hrdmHeight_mean_third_quarter`, `hrdmHeight_variance_third_quarter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_05125

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

attribute [local instance] SimpleGraph.instMeasurableSpace

private lemma sq_le_sq_of_abs_le {x b : ℝ} (h : |x| ≤ b) : x ^ 2 ≤ b ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h; nlinarith

/-! ### 1. HRDM Probability Space and Geometric Random Walk -/

private noncomputable def hrdmStepWeight (P Q : ℝ) : Fin 3 → ℝ≥0∞ :=
  ![ENNReal.ofReal Q, ENNReal.ofReal (1 - P - Q), ENNReal.ofReal P]

private lemma sum_hrdmStepWeight (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    ∑ c : Fin 3, hrdmStepWeight P Q c = 1 := by
  have h1 : 0 ≤ 1 - P - Q := sub_nonneg.mpr (by linarith)
  have hsum : ∑ c : Fin 3, hrdmStepWeight P Q c =
      ENNReal.ofReal Q + ENNReal.ofReal (1 - P - Q) + ENNReal.ofReal P := by
    simp [Fin.sum_univ_three, hrdmStepWeight]
  rw [hsum, ← ENNReal.ofReal_add hQ h1, ← ENNReal.ofReal_add (by linarith) hP,
    show Q + (1 - P - Q) + P = 1 by ring, ENNReal.ofReal_one]

/-- Single-step probability mass function on `Fin 3` for the HRDM, assigning probability `Q` to
`0` (erosion), `1 - P - Q` to `1` (no event), and `P` to `2` (deposition). -/
noncomputable def hrdmStepPMF (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    PMF (Fin 3) :=
  PMF.ofFintype (hrdmStepWeight P Q) (sum_hrdmStepWeight P Q hP hQ hPQ)

@[simp] theorem hrdmStepPMF_apply_zero (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    hrdmStepPMF P Q hP hQ hPQ 0 = ENNReal.ofReal Q := by
  simp [hrdmStepPMF, hrdmStepWeight]

@[simp] theorem hrdmStepPMF_apply_one (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    hrdmStepPMF P Q hP hQ hPQ 1 = ENNReal.ofReal (1 - P - Q) := by
  simp [hrdmStepPMF, hrdmStepWeight]

@[simp] theorem hrdmStepPMF_apply_two (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    hrdmStepPMF P Q hP hQ hPQ 2 = ENNReal.ofReal P := by
  simp [hrdmStepPMF, hrdmStepWeight]

/-- Infinite product probability measure on `ℕ → Fin 3` governing a single HRDM column. -/
noncomputable def hrdmMeasure (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    Measure (ℕ → Fin 3) :=
  Measure.infinitePi fun _ : ℕ ↦ (hrdmStepPMF P Q hP hQ hPQ).toMeasure

/-- Definitional unfolding of `hrdmMeasure`. -/
theorem hrdmMeasure_def (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    hrdmMeasure P Q hP hQ hPQ =
      Measure.infinitePi fun _ : ℕ ↦ (hrdmStepPMF P Q hP hQ hPQ).toMeasure := by
  rw [hrdmMeasure]

noncomputable instance instIsProbabilityMeasureHrdmMeasure
    (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    IsProbabilityMeasure (hrdmMeasure P Q hP hQ hPQ) := by
  rw [hrdmMeasure_def]; infer_instance

/-- Signed step indicator $a_j \in \{-1, 0, 1\}$ encoded on `Fin 3`. -/
def hrdmStepSign (c : Fin 3) : ℝ :=
  match c with
  | 0 => -1
  | 1 => 0
  | 2 => 1

@[simp] theorem hrdmStepSign_zero : hrdmStepSign 0 = -1 := by rw [hrdmStepSign]
@[simp] theorem hrdmStepSign_one : hrdmStepSign 1 = 0 := by rw [hrdmStepSign]
@[simp] theorem hrdmStepSign_two : hrdmStepSign 2 = 1 := by rw [hrdmStepSign]

theorem abs_hrdmStepSign_le_one (c : Fin 3) : |hrdmStepSign c| ≤ 1 := by
  fin_cases c <;> norm_num

/-- The $(j + 1)$-th geometric walk increment
$X_{j+1}(\omega) = a_{j+1}(\omega) \lambda^{-(j+1)}$. -/
noncomputable def hrdmStep (lam j : ℕ) (ω : ℕ → Fin 3) : ℝ :=
  hrdmStepSign (ω j) * (lam : ℝ)⁻¹ ^ (j + 1)

/-- Definitional unfolding of `hrdmStep`. -/
theorem hrdmStep_def (lam j : ℕ) (ω : ℕ → Fin 3) :
    hrdmStep lam j ω = hrdmStepSign (ω j) * (lam : ℝ)⁻¹ ^ (j + 1) := by
  rw [hrdmStep]

theorem hrdmStep_measurable (lam j : ℕ) : Measurable (hrdmStep lam j) :=
  ((measurable_of_finite hrdmStepSign).comp (measurable_pi_apply j)).mul measurable_const

theorem abs_hrdmStep_le (lam j : ℕ) (ω : ℕ → Fin 3) :
    |hrdmStep lam j ω| ≤ (lam : ℝ)⁻¹ ^ (j + 1) := by
  have hnn : 0 ≤ (lam : ℝ)⁻¹ ^ (j + 1) := pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _
  rw [hrdmStep_def, abs_mul, abs_of_nonneg hnn]
  exact mul_le_of_le_one_left hnn (abs_hrdmStepSign_le_one (ω j))

/-- The increments `(hrdmStep lam j)_{j : ℕ}` are mutually independent under `hrdmMeasure`. -/
theorem hrdmStep_iIndepFun (lam : ℕ) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    iIndepFun (hrdmStep lam) (hrdmMeasure P Q hP hQ hPQ) :=
  (iIndepFun_infinitePi fun _ ↦ measurable_id).comp
    (fun j c ↦ hrdmStepSign c * (lam : ℝ)⁻¹ ^ (j + 1)) (fun _ ↦ measurable_of_finite _)

/-- Generation-$n$ height $H^{(n)}(\omega) = \sum_{j=0}^{n-1} X_{j+1}(\omega)$. -/
noncomputable def hrdmPartialHeight (lam n : ℕ) (ω : ℕ → Fin 3) : ℝ :=
  ∑ j ∈ Finset.range n, hrdmStep lam j ω

/-- Definitional unfolding of `hrdmPartialHeight`. -/
theorem hrdmPartialHeight_def (lam n : ℕ) (ω : ℕ → Fin 3) :
    hrdmPartialHeight lam n ω = ∑ j ∈ Finset.range n, hrdmStep lam j ω := by
  rw [hrdmPartialHeight]

@[simp] theorem hrdmPartialHeight_zero (lam : ℕ) (ω : ℕ → Fin 3) :
    hrdmPartialHeight lam 0 ω = 0 := by simp [hrdmPartialHeight_def]

theorem hrdmPartialHeight_succ (lam n : ℕ) (ω : ℕ → Fin 3) :
    hrdmPartialHeight lam (n + 1) ω = hrdmPartialHeight lam n ω + hrdmStep lam n ω :=
  Finset.sum_range_succ _ n

theorem hrdmPartialHeight_measurable (lam n : ℕ) : Measurable (hrdmPartialHeight lam n) :=
  Finset.measurable_sum _ fun j _ ↦ hrdmStep_measurable lam j

/-- Limiting interface height $H(\omega) = \sum_{j=0}^{\infty} X_{j+1}(\omega)$. -/
noncomputable def hrdmHeight (lam : ℕ) (ω : ℕ → Fin 3) : ℝ :=
  ∑' j : ℕ, hrdmStep lam j ω

/-- Definitional unfolding of `hrdmHeight`. -/
theorem hrdmHeight_def (lam : ℕ) (ω : ℕ → Fin 3) :
    hrdmHeight lam ω = ∑' j : ℕ, hrdmStep lam j ω := by rw [hrdmHeight]

theorem hrdmHeight_measurable (lam : ℕ) : Measurable (hrdmHeight lam) :=
  Measurable.tsum fun j ↦ hrdmStep_measurable lam j

private lemma inv_nat_lt_one {lam : ℕ} (hlam : 2 ≤ lam) : (lam : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < lam))

private lemma summable_inv_pow_succ {lam : ℕ} (hlam : 2 ≤ lam) :
    Summable (fun j : ℕ ↦ (lam : ℝ)⁻¹ ^ (j + 1)) := by
  simpa [pow_succ'] using
    (summable_geometric_of_lt_one (by positivity) (inv_nat_lt_one hlam)).mul_left (lam : ℝ)⁻¹

private lemma tsum_inv_pow_succ {lam : ℕ} (hlam : 2 ≤ lam) :
    (∑' j : ℕ, (lam : ℝ)⁻¹ ^ (j + 1)) = 1 / ((lam : ℝ) - 1) := by
  have h0 : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : (lam : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : lam ≠ 1))
  calc
    (∑' j : ℕ, (lam : ℝ)⁻¹ ^ (j + 1))
      = (lam : ℝ)⁻¹ * ∑' j : ℕ, (lam : ℝ)⁻¹ ^ j := by simp_rw [pow_succ']; exact tsum_mul_left
    _ = (lam : ℝ)⁻¹ * (1 - (lam : ℝ)⁻¹)⁻¹ := by
        rw [tsum_geometric_of_lt_one (by positivity) (inv_nat_lt_one hlam)]
    _ = 1 / ((lam : ℝ) - 1) := by field_simp

/-- For $\lambda \ge 2$, the step series $\sum_{j=0}^\infty X_{j+1}(\omega)$ is absolutely
summable for every trajectory $\omega$. -/
theorem hrdmStep_summable {lam : ℕ} (hlam : 2 ≤ lam) (ω : ℕ → Fin 3) :
    Summable (fun j : ℕ ↦ hrdmStep lam j ω) :=
  Summable.of_norm_bounded (summable_inv_pow_succ hlam) (fun j ↦ abs_hrdmStep_le lam j ω)

/-- For $\lambda \ge 2$, every limiting height satisfies $|H(\omega)| \le (\lambda - 1)^{-1}$. -/
theorem abs_hrdmHeight_le {lam : ℕ} (hlam : 2 ≤ lam) (ω : ℕ → Fin 3) :
    |hrdmHeight lam ω| ≤ 1 / ((lam : ℝ) - 1) := by
  rw [hrdmHeight_def, ← Real.norm_eq_abs, ← tsum_inv_pow_succ hlam]
  exact (norm_tsum_le_tsum_norm (Summable.norm (hrdmStep_summable hlam ω))).trans
    (Summable.tsum_le_tsum (fun j ↦ abs_hrdmStep_le lam j ω)
      (Summable.norm (hrdmStep_summable hlam ω)) (summable_inv_pow_succ hlam))

/-- Exponential tail bound $|H(\omega) - H^{(n)}(\omega)| \le \frac{\lambda^{-n}}{\lambda - 1}$. -/
theorem abs_hrdmHeight_sub_partialHeight_le {lam : ℕ} (hlam : 2 ≤ lam) (n : ℕ) (ω : ℕ → Fin 3) :
    |hrdmHeight lam ω - hrdmPartialHeight lam n ω| ≤ ((lam : ℝ)⁻¹) ^ n / ((lam : ℝ) - 1) := by
  have hsplit := (hrdmStep_summable hlam ω).sum_add_tsum_nat_add n
  rw [hrdmHeight_def, hrdmPartialHeight_def, ← hsplit, add_sub_cancel_left, ← Real.norm_eq_abs]
  have hrew : (fun k : ℕ ↦ (lam : ℝ)⁻¹ ^ (k + n + 1)) =
      fun k : ℕ ↦ ((lam : ℝ)⁻¹) ^ n * (lam : ℝ)⁻¹ ^ (k + 1) := by
    ext k; rw [show k + n + 1 = n + (k + 1) by omega, pow_add]
  have hsum_tail : Summable (fun k : ℕ ↦ (lam : ℝ)⁻¹ ^ (k + n + 1)) := by
    rw [hrew]; exact (summable_inv_pow_succ hlam).mul_left (((lam : ℝ)⁻¹) ^ n)
  have hnorm_tail : Summable (fun k : ℕ ↦ ‖hrdmStep lam (k + n) ω‖) :=
    Summable.norm ((hrdmStep_summable hlam ω).comp_injective (add_left_injective n))
  calc
    ‖∑' k : ℕ, hrdmStep lam (k + n) ω‖
      ≤ ∑' k : ℕ, ‖hrdmStep lam (k + n) ω‖ := norm_tsum_le_tsum_norm hnorm_tail
    _ ≤ ∑' k : ℕ, (lam : ℝ)⁻¹ ^ (k + n + 1) :=
        Summable.tsum_le_tsum (fun k ↦ abs_hrdmStep_le lam (k + n) ω) hnorm_tail hsum_tail
    _ = ((lam : ℝ)⁻¹) ^ n * ∑' k : ℕ, (lam : ℝ)⁻¹ ^ (k + 1) := by rw [hrew, tsum_mul_left]
    _ = ((lam : ℝ)⁻¹) ^ n / ((lam : ℝ) - 1) := by rw [tsum_inv_pow_succ hlam]; ring

/-- For $\lambda \ge 2$, the finite-generation heights converge uniformly to the limiting height. -/
theorem tendstoUniformly_hrdmPartialHeight {lam : ℕ} (hlam : 2 ≤ lam) :
    TendstoUniformly (hrdmPartialHeight lam) (hrdmHeight lam) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hpos : (0 : ℝ) < (lam : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < lam))
  have htend : Tendsto (fun n : ℕ ↦ ((lam : ℝ)⁻¹) ^ n / ((lam : ℝ) - 1)) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_nat_lt_one hlam)).div_const
        ((lam : ℝ) - 1)
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with n hn ω
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_hrdmHeight_sub_partialHeight_le hlam n ω) hn

/-- Limiting probability distribution $\mathcal{P}$ of the HRDM height $H$ on $\mathbb{R}$. -/
noncomputable def hrdmHeightLaw (lam : ℕ) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    Measure ℝ :=
  (hrdmMeasure P Q hP hQ hPQ).map (hrdmHeight lam)

/-- Definitional unfolding of `hrdmHeightLaw`. -/
theorem hrdmHeightLaw_def (lam : ℕ) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    hrdmHeightLaw lam P Q hP hQ hPQ = (hrdmMeasure P Q hP hQ hPQ).map (hrdmHeight lam) := by
  rw [hrdmHeightLaw]

noncomputable instance instIsProbabilityMeasureHrdmHeightLaw
    (lam : ℕ) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    IsProbabilityMeasure (hrdmHeightLaw lam P Q hP hQ hPQ) :=
  ⟨by rw [hrdmHeightLaw_def, Measure.map_apply (hrdmHeight_measurable lam) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-! ### 2. Retrodictivity ($\lambda \ge 3$) vs. Non-Retrodictivity ($\lambda = 2$) -/

/-- Finite-trajectory height map $a \mapsto \sum_{j=0}^{n-1} a_j \lambda^{-(j+1)}$ on
`Fin n → Fin 3`. -/
noncomputable def hrdmTrajectoryHeight (lam n : ℕ) (a : Fin n → Fin 3) : ℝ :=
  ∑ j : Fin n, hrdmStepSign (a j) * (lam : ℝ)⁻¹ ^ (j.val + 1)

/-- Definitional unfolding of `hrdmTrajectoryHeight`. -/
theorem hrdmTrajectoryHeight_def (lam n : ℕ) (a : Fin n → Fin 3) :
    hrdmTrajectoryHeight lam n a =
      ∑ j : Fin n, hrdmStepSign (a j) * (lam : ℝ)⁻¹ ^ (j.val + 1) := by
  rw [hrdmTrajectoryHeight]

private lemma base_lam_fin_injective {lam : ℕ} (hlam : 3 ≤ lam) (n : ℕ) :
    Function.Injective
      (fun a : Fin n → Fin 3 ↦ ∑ j : Fin n, (a j : ℕ) * lam ^ (n - 1 - j.val)) := by
  induction n with
  | zero => intro a b _; ext j; exact j.elim0
  | succ n ih =>
    intro a b hab
    have hsplit (c : Fin (n + 1) → Fin 3) :
        ∑ j : Fin (n + 1), (c j : ℕ) * lam ^ (n - j.val) =
          lam * (∑ i : Fin n, (c i.castSucc : ℕ) * lam ^ (n - 1 - i.val)) +
            (c (Fin.last n) : ℕ) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, add_left_inj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp : n - i.val = (n - 1 - i.val) + 1 := by omega
      simp only [Fin.val_castSucc, hexp, pow_succ]; ring
    simp only [Nat.add_sub_cancel, hsplit] at hab
    have ha_lt : (a (Fin.last n) : ℕ) < lam := lt_of_lt_of_le (a (Fin.last n)).isLt hlam
    have hb_lt : (b (Fin.last n) : ℕ) < lam := lt_of_lt_of_le (b (Fin.last n)).isLt hlam
    have hlast_val : (a (Fin.last n) : ℕ) = (b (Fin.last n) : ℕ) := by
      have hmod := congrArg (· % lam) hab
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] using hmod
    have hinit_sum :
        ∑ i : Fin n, (a i.castSucc : ℕ) * lam ^ (n - 1 - i.val) =
          ∑ i : Fin n, (b i.castSucc : ℕ) * lam ^ (n - 1 - i.val) := by
      have hdiv := congrArg (· / lam) hab
      simpa [Nat.mul_add_div (show 0 < lam by omega), Nat.div_eq_of_lt ha_lt,
        Nat.div_eq_of_lt hb_lt] using hdiv
    have hinit : Fin.init a = Fin.init b := ih hinit_sum
    ext j
    refine Fin.lastCases (congrArg Fin.val (Fin.ext hlast_val))
      (fun i ↦ congrArg Fin.val (congrFun hinit i)) j

/-- **Retrodictivity ($\lambda \ge 3$, Sec. III.A)**: every finite-generation height value
determines a unique deposition/erosion trajectory $a \in \{-1, 0, 1\}^n$. -/
theorem hrdmPartialHeight_injective_of_three_le {lam : ℕ} (hlam : 3 ≤ lam) (n : ℕ) :
    Function.Injective (hrdmTrajectoryHeight lam n) := by
  intro a b hab
  have hlam_ne : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscale (c : Fin n → Fin 3) :
      (lam : ℝ) ^ n * hrdmTrajectoryHeight lam n c =
        ∑ j : Fin n, hrdmStepSign (c j) * (lam : ℝ) ^ (n - 1 - j.val) := by
    rw [hrdmTrajectoryHeight_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow_n : (lam : ℝ) ^ n = (lam : ℝ) ^ (n - 1 - j.val) * (lam : ℝ) ^ (j.val + 1) := by
      rw [← pow_add, show (n - 1 - j.val) + (j.val + 1) = n by omega]
    calc
      (lam : ℝ) ^ n * (hrdmStepSign (c j) * (lam : ℝ)⁻¹ ^ (j.val + 1))
        = hrdmStepSign (c j) * ((lam : ℝ) ^ (n - 1 - j.val) *
            ((lam : ℝ) ^ (j.val + 1) * (lam : ℝ)⁻¹ ^ (j.val + 1))) := by rw [hpow_n]; ring
      _ = hrdmStepSign (c j) * (lam : ℝ) ^ (n - 1 - j.val) := by
          rw [← mul_pow, mul_inv_cancel₀ hlam_ne, one_pow, mul_one]
  have hscaled_eq :
      ∑ j : Fin n, hrdmStepSign (a j) * (lam : ℝ) ^ (n - 1 - j.val) =
        ∑ j : Fin n, hrdmStepSign (b j) * (lam : ℝ) ^ (n - 1 - j.val) := by
    rw [← hscale a, ← hscale b, hab]
  have hsign_cast (x : Fin 3) : hrdmStepSign x = ((x : ℕ) : ℝ) - 1 := by fin_cases x <;> norm_num
  have hnat_real :
      ((∑ j : Fin n, (a j : ℕ) * lam ^ (n - 1 - j.val) : ℕ) : ℝ) =
        ((∑ j : Fin n, (b j : ℕ) * lam ^ (n - 1 - j.val) : ℕ) : ℝ) := by
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
    have hshift (c : Fin n → Fin 3) :
        ∑ j : Fin n, ((c j : ℕ) : ℝ) * (lam : ℝ) ^ (n - 1 - j.val) =
          (∑ j : Fin n, hrdmStepSign (c j) * (lam : ℝ) ^ (n - 1 - j.val)) +
            ∑ j : Fin n, (lam : ℝ) ^ (n - 1 - j.val) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsign_cast]; ring
    rw [hshift a, hshift b, hscaled_eq]
  exact base_lam_fin_injective hlam n (Nat.cast_injective hnat_real)

/-- **Non-retrodictivity ($\lambda = 2$, Sec. III.A)**: two distinct two-step trajectories
$(+1, -1)$ and $(0, +1)$ yield the exact same height $1/4$. -/
theorem hrdmPartialHeight_not_injective_two :
    ∃ a b : Fin 2 → Fin 3, a ≠ b ∧ hrdmTrajectoryHeight 2 2 a = hrdmTrajectoryHeight 2 2 b := by
  refine ⟨![2, 0], ![1, 2], ?_, ?_⟩
  · intro h; have h0 := congrFun h 0; simp at h0
  · simp [hrdmTrajectoryHeight_def, Fin.sum_univ_two]; norm_num

/-! ### 3. Spatial HRDM Field, Parameter Invariance, and Boundaries -/

/-- Block index $\lfloor i / \lambda^{n - 1 - g} \rfloor < \lambda^{g + 1}$ of site
`i : Fin (lam ^ n)` at generation `g : Fin n` in the hierarchical $\lambda$-ary tree. -/
def hrdmBlockIndex (lam n : ℕ) (g : Fin n) (i : Fin (lam ^ n)) : Fin (lam ^ (g.val + 1)) :=
  ⟨i.val / lam ^ (n - 1 - g.val), by
    have hpow_pos : 0 < lam ^ n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hlam_pos : 0 < lam := by
      cases lam with
      | zero =>
        have hn0 : n ≠ 0 := Nat.ne_of_gt (Fin.pos g)
        rw [zero_pow hn0] at hpow_pos
        exact False.elim (Nat.lt_irrefl 0 hpow_pos)
      | succ k => omega
    have hmul : lam ^ n = lam ^ (n - 1 - g.val) * lam ^ (g.val + 1) := by
      rw [← pow_add, show (n - 1 - g.val) + (g.val + 1) = n by omega]
    exact Nat.div_lt_of_lt_mul (hmul ▸ i.isLt)⟩

/-- Value of `hrdmBlockIndex lam n g i` as integer division. -/
@[simp] theorem hrdmBlockIndex_val (lam n : ℕ) (g : Fin n) (i : Fin (lam ^ n)) :
    (hrdmBlockIndex lam n g i).val = i.val / lam ^ (n - 1 - g.val) := by
  rw [hrdmBlockIndex]

/-- Hierarchical $\lambda$-ary tree probability measure on
`(g : Fin n) → Fin (lam ^ (g.val + 1)) → Fin 3`: at generation $g + 1$ ($0 \le g < n$),
$\lambda^{g+1}$ independent block increments are sampled from `hrdmStepPMF P Q hP hQ hPQ`. -/
noncomputable def hrdmSpatialMeasure (lam n : ℕ) (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    Measure ((g : Fin n) → Fin (lam ^ (g.val + 1)) → Fin 3) :=
  Measure.pi fun g : Fin n ↦
    Measure.pi fun _ : Fin (lam ^ (g.val + 1)) ↦ (hrdmStepPMF P Q hP hQ hPQ).toMeasure

/-- Definitional unfolding of `hrdmSpatialMeasure`. -/
theorem hrdmSpatialMeasure_def (lam n : ℕ) (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    hrdmSpatialMeasure lam n P Q hP hQ hPQ =
      Measure.pi fun g : Fin n ↦
        Measure.pi fun _ : Fin (lam ^ (g.val + 1)) ↦ (hrdmStepPMF P Q hP hQ hPQ).toMeasure := by
  rw [hrdmSpatialMeasure]

noncomputable instance instIsProbabilityMeasureHrdmSpatialMeasure (lam n : ℕ) (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    IsProbabilityMeasure (hrdmSpatialMeasure lam n P Q hP hQ hPQ) := by
  rw [hrdmSpatialMeasure_def]; infer_instance

/-- Spatial height profile $i \mapsto H^{(n)}_i(\Omega)$ across the $\lambda^n$ sites in
generation $n$ of the hierarchical random deposition model, where
every site in generation-$(g+1)$ block $\lfloor i / \lambda^{n-1-g} \rfloor$ shares the same
increment $a_{g+1,b}\lambda^{-(g+1)}$. -/
noncomputable def hrdmSpatialHeight (lam n : ℕ)
    (Ω : (g : Fin n) → Fin (lam ^ (g.val + 1)) → Fin 3) (i : Fin (lam ^ n)) : ℝ :=
  ∑ g : Fin n, hrdmStepSign (Ω g (hrdmBlockIndex lam n g i)) * (lam : ℝ)⁻¹ ^ (g.val + 1)

/-- Definitional unfolding of `hrdmSpatialHeight`. -/
theorem hrdmSpatialHeight_def (lam n : ℕ)
    (Ω : (g : Fin n) → Fin (lam ^ (g.val + 1)) → Fin 3) (i : Fin (lam ^ n)) :
    hrdmSpatialHeight lam n Ω i =
      ∑ g : Fin n, hrdmStepSign (Ω g (hrdmBlockIndex lam n g i)) * (lam : ℝ)⁻¹ ^ (g.val + 1) := by
  rw [hrdmSpatialHeight]

/-- Measurability of the site-$i$ spatial height `hrdmSpatialHeight lam n · i`. -/
theorem hrdmSpatialHeight_measurable (lam n : ℕ) (i : Fin (lam ^ n)) :
    Measurable (fun Ω : (g : Fin n) → Fin (lam ^ (g.val + 1)) → Fin 3 ↦
      hrdmSpatialHeight lam n Ω i) := by
  simp_rw [hrdmSpatialHeight_def]
  exact Finset.measurable_sum _ fun g _ ↦
    ((measurable_of_finite hrdmStepSign).comp
      ((measurable_pi_apply (hrdmBlockIndex lam n g i)).comp (measurable_pi_apply g))).mul
      measurable_const

/-- **Single-site marginal law**: at every site `i : Fin (lam ^ n)`, the distribution of the
spatial tree height `hrdmSpatialHeight lam n Ω i` coincides with the law of the single-site
partial height `hrdmPartialHeight lam n` under `hrdmMeasure`. -/
theorem hrdmSpatialHeight_marginal_eq_partialHeight (lam n : ℕ) (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) (i : Fin (lam ^ n)) :
    Measure.map (fun Ω ↦ hrdmSpatialHeight lam n Ω i)
        (hrdmSpatialMeasure lam n P Q hP hQ hPQ) =
      Measure.map (hrdmPartialHeight lam n) (hrdmMeasure P Q hP hQ hPQ) := by
  let μ₀ : Measure (Fin 3) := (hrdmStepPMF P Q hP hQ hPQ).toMeasure
  let projS : ((g : Fin n) → Fin (lam ^ (g.val + 1)) → Fin 3) → (Fin n → Fin 3) :=
    fun Ω g ↦ Ω g (hrdmBlockIndex lam n g i)
  have hprojS_meas : Measurable projS := Measurable.of_eval fun g ↦
    (measurable_pi_apply (hrdmBlockIndex lam n g i)).comp (measurable_pi_apply g)
  have hmapS : (hrdmSpatialMeasure lam n P Q hP hQ hPQ).map projS =
      Measure.pi fun _ : Fin n ↦ μ₀ := by
    rw [hrdmSpatialMeasure_def]
    have hpi := Measure.pi_map_pi
      (μ := fun g : Fin n ↦ Measure.pi fun _ : Fin (lam ^ (g.val + 1)) ↦ μ₀)
      (f := fun g ω ↦ ω (hrdmBlockIndex lam n g i))
      (fun g ↦ (measurable_pi_apply (hrdmBlockIndex lam n g i)).aemeasurable)
    change Measure.map (fun Ω g ↦ Ω g (hrdmBlockIndex lam n g i))
      (Measure.pi fun g : Fin n ↦ Measure.pi fun _ : Fin (lam ^ (g.val + 1)) ↦ μ₀) = _
    rw [hpi]
    congr 1; funext g
    exact (measurePreserving_eval (fun _ : Fin (lam ^ (g.val + 1)) ↦ μ₀)
      (hrdmBlockIndex lam n g i)).map_eq
  let e : Fin n ≃ Finset.range n :=
    { toFun := fun g ↦ ⟨g.1, Finset.mem_range.mpr g.2⟩
      invFun := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let cEquiv := (MeasurableEquiv.piCongrLeft (fun _ : Finset.range n ↦ Fin 3) e).symm
  let projW : (ℕ → Fin 3) → (Fin n → Fin 3) := fun ω g ↦ ω g.val
  have hprojW_eq : projW = cEquiv ∘ (Finset.range n).restrict := by
    funext ω g
    change ω g.val =
      (Equiv.piCongrLeft (fun _ : Finset.range n ↦ Fin 3) e).symm
        ((Finset.range n).restrict ω) g
    rw [Equiv.piCongrLeft_symm_apply]
    rfl
  have hprojW_meas : Measurable projW := Measurable.of_eval fun g ↦ measurable_pi_apply g.val
  have hmapW : (hrdmMeasure P Q hP hQ hPQ).map projW = Measure.pi fun _ : Fin n ↦ μ₀ := by
    rw [hrdmMeasure_def, hprojW_eq,
      ← Measure.map_map cEquiv.measurable (Finset.measurable_restrict _)]
    rw [Measure.infinitePi_map_restrict]
    exact (measurePreserving_piCongrLeft (fun _ : Finset.range n ↦ μ₀) e).symm.map_eq
  have htraj_meas : Measurable (hrdmTrajectoryHeight lam n) := by
    change Measurable fun a ↦ hrdmTrajectoryHeight lam n a
    simp_rw [hrdmTrajectoryHeight_def]
    exact Finset.measurable_sum _ fun g _ ↦
      ((measurable_of_finite hrdmStepSign).comp (measurable_pi_apply g)).mul measurable_const
  have hs_eq : (fun Ω ↦ hrdmSpatialHeight lam n Ω i) = hrdmTrajectoryHeight lam n ∘ projS := by
    ext Ω; simp [hrdmSpatialHeight_def, hrdmTrajectoryHeight_def, projS]
  have hw_eq : hrdmPartialHeight lam n = hrdmTrajectoryHeight lam n ∘ projW := by
    ext ω
    simp only [hrdmPartialHeight_def, hrdmTrajectoryHeight_def, hrdmStep_def, Function.comp_apply,
      projW]
    exact (Fin.sum_univ_eq_sum_range
      (fun j ↦ hrdmStepSign (ω j) * (lam : ℝ)⁻¹ ^ (j + 1)) n).symm
  rw [hs_eq, hw_eq, ← Measure.map_map htraj_meas hprojS_meas,
    ← Measure.map_map htraj_meas hprojW_meas, hmapS, hmapW]

private def hrdmStepToUp : Fin 3 → Fin 3 | 0 => 1 | 1 => 1 | 2 => 2
private def hrdmStepToDown : Fin 3 → Fin 3 | 0 => 0 | 1 => 1 | 2 => 1

private lemma hrdmSpatialGraph_measurable (lam n : ℕ) :
    Measurable (fun Ω : (g : Fin n) → Fin (lam ^ (g.val + 1)) → Fin 3 ↦
      horizontalVisibilityGraph (hrdmSpatialHeight lam n Ω)) := by
  have hh := hrdmSpatialHeight_measurable lam n
  refine SimpleGraph.measurable_iff_adj.mpr fun u v ↦ ?_
  simp only [horizontalVisibilityGraph_adj, horizVisible_iff]
  refine Measurable.and measurable_const
    (Measurable.forall fun k ↦ Measurable.imp measurable_const
      (Measurable.imp measurable_const ?_))
  have hs := (measurableSet_lt (hh k) (hh u)).inter (measurableSet_lt (hh k) (hh v))
  intro t _
  by_cases hT : True ∈ t <;> by_cases hF : False ∈ t
  · convert MeasurableSet.univ; ext Ω
    by_cases hp : hrdmSpatialHeight lam n Ω k < hrdmSpatialHeight lam n Ω u ∧
      hrdmSpatialHeight lam n Ω k < hrdmSpatialHeight lam n Ω v
    · simp [eq_true hp, hT]
    · simp [eq_false hp, hF]
  · convert hs; ext Ω
    by_cases hp : hrdmSpatialHeight lam n Ω k < hrdmSpatialHeight lam n Ω u ∧
      hrdmSpatialHeight lam n Ω k < hrdmSpatialHeight lam n Ω v
    · simp [hT, hp]
    · simp [hF, hp]
  · convert hs.compl; ext Ω
    by_cases hp : hrdmSpatialHeight lam n Ω k < hrdmSpatialHeight lam n Ω u ∧
      hrdmSpatialHeight lam n Ω k < hrdmSpatialHeight lam n Ω v
    · simp [hT, hp]
    · simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        eq_false hp, hF, true_iff]
      exact not_false
  · convert MeasurableSet.empty; ext Ω
    by_cases hp : hrdmSpatialHeight lam n Ω k < hrdmSpatialHeight lam n Ω u ∧
      hrdmSpatialHeight lam n Ω k < hrdmSpatialHeight lam n Ω v
    · simp [eq_true hp, hT]
    · simp [eq_false hp, hF]

private lemma hrdmSpatialGraph_of_step_relabel (lam n : ℕ) {P₁ Q₁ P₂ Q₂ : ℝ}
    (hP₁ : 0 ≤ P₁) (hQ₁ : 0 ≤ Q₁) (hPQ₁ : P₁ + Q₁ ≤ 1)
    (hP₂ : 0 ≤ P₂) (hQ₂ : 0 ≤ Q₂) (hPQ₂ : P₂ + Q₂ ≤ 1)
    (f : Fin 3 → Fin 3)
    (hmap : (hrdmStepPMF P₁ Q₁ hP₁ hQ₁ hPQ₁).map f = hrdmStepPMF P₂ Q₂ hP₂ hQ₂ hPQ₂)
    (hnull : 1 - P₁ - Q₁ = 0)
    (b : ℝ) (haff_step : ∀ c : Fin 3, c ≠ 1 → hrdmStepSign c = 2 * hrdmStepSign (f c) + b) :
    Measure.map (fun Ω ↦ horizontalVisibilityGraph (hrdmSpatialHeight lam n Ω))
      (hrdmSpatialMeasure lam n P₁ Q₁ hP₁ hQ₁ hPQ₁) =
    Measure.map (fun Ω ↦ horizontalVisibilityGraph (hrdmSpatialHeight lam n Ω))
      (hrdmSpatialMeasure lam n P₂ Q₂ hP₂ hQ₂ hPQ₂) := by
  let μ₁ := (hrdmStepPMF P₁ Q₁ hP₁ hQ₁ hPQ₁).toMeasure
  let μ₂ := (hrdmStepPMF P₂ Q₂ hP₂ hQ₂ hPQ₂).toMeasure
  let φ : ((g : Fin n) → Fin (lam ^ (g.val + 1)) → Fin 3) →
      (g : Fin n) → Fin (lam ^ (g.val + 1)) → Fin 3 :=
    fun Ω g blk ↦ f (Ω g blk)
  have hφ_meas : Measurable φ := Measurable.of_eval fun g ↦ Measurable.of_eval fun blk ↦
    (measurable_of_finite f).comp ((measurable_pi_apply blk).comp (measurable_pi_apply g))
  have hmap_lvl (g : Fin n) :
      (Measure.pi fun _ : Fin (lam ^ (g.val + 1)) ↦ μ₁).map (fun ω blk ↦ f (ω blk)) =
        Measure.pi fun _ : Fin (lam ^ (g.val + 1)) ↦ μ₂ := by
    rw [Measure.pi_map_pi (f := fun _ (c : Fin 3) ↦ f c)
      (fun _ ↦ (measurable_of_finite f).aemeasurable)]
    congr 1; funext _
    dsimp [μ₁, μ₂]
    rw [PMF.toMeasure_map (p := hrdmStepPMF P₁ Q₁ hP₁ hQ₁ hPQ₁) f (measurable_of_finite f), hmap]
  have hmap_pi : (hrdmSpatialMeasure lam n P₁ Q₁ hP₁ hQ₁ hPQ₁).map φ =
      hrdmSpatialMeasure lam n P₂ Q₂ hP₂ hQ₂ hPQ₂ := by
    let ψ : (g : Fin n) → (Fin (lam ^ (g.val + 1)) → Fin 3) →
        (Fin (lam ^ (g.val + 1)) → Fin 3) := fun _ ω blk ↦ f (ω blk)
    have hψ_meas : ∀ g : Fin n, AEMeasurable (ψ g)
        (Measure.pi fun _ : Fin (lam ^ (g.val + 1)) ↦ μ₁) := fun g ↦
      (Measurable.of_eval fun blk ↦
        (measurable_of_finite f).comp (measurable_pi_apply blk)).aemeasurable
    have hpi := Measure.pi_map_pi
      (μ := fun g : Fin n ↦ Measure.pi fun _ : Fin (lam ^ (g.val + 1)) ↦ μ₁)
      (f := ψ) hψ_meas
    rw [hrdmSpatialMeasure_def, hrdmSpatialMeasure_def]
    change Measure.map (fun Ω g ↦ ψ g (Ω g))
      (Measure.pi fun g : Fin n ↦ Measure.pi fun _ : Fin (lam ^ (g.val + 1)) ↦ μ₁) = _
    rw [hpi]
    congr 1; funext g; exact hmap_lvl g
  have hae : ∀ᵐ Ω ∂hrdmSpatialMeasure lam n P₁ Q₁ hP₁ hQ₁ hPQ₁,
      horizontalVisibilityGraph (hrdmSpatialHeight lam n Ω) =
        horizontalVisibilityGraph (hrdmSpatialHeight lam n (φ Ω)) := by
    have hm1 : μ₁ {1} = 0 := by
      dsimp [μ₁]; rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1)]; simp [hnull]
    have hall : ∀ g : Fin n, ∀ blk : Fin (lam ^ (g.val + 1)),
        ∀ᵐ Ω ∂hrdmSpatialMeasure lam n P₁ Q₁ hP₁ hQ₁ hPQ₁, Ω g blk ≠ 1 := fun g blk ↦ by
      rw [hrdmSpatialMeasure_def, ae_iff]
      have hpre : {Ω : (g : Fin n) → Fin (lam ^ (g.val + 1)) → Fin 3 | ¬ Ω g blk ≠ 1} =
          Function.eval g ⁻¹' (Function.eval blk ⁻¹' ({1} : Set (Fin 3))) := by
        ext Ω; simp
      have heval_g := measurePreserving_eval
        (fun k : Fin n ↦ Measure.pi fun _ : Fin (lam ^ (k.val + 1)) ↦ μ₁) g
      have heval_b := measurePreserving_eval (fun _ : Fin (lam ^ (g.val + 1)) ↦ μ₁) blk
      rw [hpre, heval_g.measure_preimage (MeasurableSet.nullMeasurableSet
        ((measurableSet_singleton 1).preimage (measurable_pi_apply blk))),
        heval_b.measure_preimage (MeasurableSet.nullMeasurableSet (measurableSet_singleton 1)), hm1]
    have hae_ne : ∀ᵐ Ω ∂hrdmSpatialMeasure lam n P₁ Q₁ hP₁ hQ₁ hPQ₁,
        ∀ g : Fin n, ∀ blk : Fin (lam ^ (g.val + 1)), Ω g blk ≠ 1 :=
      ae_all_iff.mpr fun g ↦ ae_all_iff.mpr fun blk ↦ hall g blk
    filter_upwards [hae_ne] with Ω hΩ
    have haff : hrdmSpatialHeight lam n Ω =
        fun i ↦ 2 * hrdmSpatialHeight lam n (φ Ω) i +
          b * ∑ g : Fin n, (lam : ℝ)⁻¹ ^ (g.val + 1) := by
      ext i
      simp only [hrdmSpatialHeight_def, φ, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [haff_step (Ω g (hrdmBlockIndex lam n g i))
        (hΩ g (hrdmBlockIndex lam n g i))]
      ring
    rw [haff]; exact horizontalVisibilityGraph_affine _ two_pos _
  rw [Measure.map_congr hae]
  change Measure.map ((fun Ω ↦ horizontalVisibilityGraph (hrdmSpatialHeight lam n Ω)) ∘ φ)
    (hrdmSpatialMeasure lam n P₁ Q₁ hP₁ hQ₁ hPQ₁) = _
  rw [← Measure.map_map (hrdmSpatialGraph_measurable lam n) hφ_meas, hmap_pi]

/-- **Parameter invariance (, left leg)**: for all $a \in [0, 1]$, the
horizontal visibility graph law at $(P, Q) = (1 - a, a)$ coincides identically with the law at
$(P, Q) = (1 - a, 0)$. -/
theorem hrdmSpatialGraph_param_invariance_left (lam n : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Measure.map (fun Ω ↦ horizontalVisibilityGraph (hrdmSpatialHeight lam n Ω))
      (hrdmSpatialMeasure lam n (1 - a) a (sub_nonneg.mpr ha1) ha0 (by linarith)) =
    Measure.map (fun Ω ↦ horizontalVisibilityGraph (hrdmSpatialHeight lam n Ω))
      (hrdmSpatialMeasure lam n (1 - a) 0 (sub_nonneg.mpr ha1) le_rfl (by linarith)) := by
  refine hrdmSpatialGraph_of_step_relabel lam n (P₁ := 1 - a) (Q₁ := a) (P₂ := 1 - a) (Q₂ := 0)
    (sub_nonneg.mpr ha1) ha0 (by linarith) (sub_nonneg.mpr ha1) le_rfl (by linarith)
    hrdmStepToUp ?_ (show 1 - (1 - a) - a = 0 by ring) (-1) ?_
  · ext c; fin_cases c <;> simp [PMF.map_apply, hrdmStepToUp, Fin.sum_univ_three]
  · intro c hc; fin_cases c <;> simp_all [hrdmStepToUp]; norm_num

/-- **Parameter invariance (, right leg)**: for all $a \in [0, 1]$, the
horizontal visibility graph law at $(P, Q) = (1 - a, a)$ coincides identically with the law at
$(P, Q) = (0, a)$. -/
theorem hrdmSpatialGraph_param_invariance_right (lam n : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Measure.map (fun Ω ↦ horizontalVisibilityGraph (hrdmSpatialHeight lam n Ω))
      (hrdmSpatialMeasure lam n (1 - a) a (sub_nonneg.mpr ha1) ha0 (by linarith)) =
    Measure.map (fun Ω ↦ horizontalVisibilityGraph (hrdmSpatialHeight lam n Ω))
      (hrdmSpatialMeasure lam n 0 a le_rfl ha0 (by linarith)) := by
  refine hrdmSpatialGraph_of_step_relabel lam n (P₁ := 1 - a) (Q₁ := a) (P₂ := 0) (Q₂ := a)
    (sub_nonneg.mpr ha1) ha0 (by linarith) le_rfl ha0 (by linarith)
    hrdmStepToDown ?_ (show 1 - (1 - a) - a = 0 by ring) 1 ?_
  · ext c; fin_cases c <;> simp [PMF.map_apply, hrdmStepToDown, Fin.sum_univ_three]
  · intro c hc; fin_cases c <;> simp_all [hrdmStepToDown]; norm_num

/-- **Observable expectation invariance (, left leg)**: every measurable
graph observable $X$ (including mean degree, degree variance, and mean clustering coefficient)
satisfies $X(1 - a, a) = X(1 - a, 0)$ for $a \in [0, 1]$. -/
theorem hrdmSpatialGraph_expectation_invariance_left (lam n : ℕ) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (F : SimpleGraph (Fin (lam ^ n)) → ℝ)
    (hF : Measurable F) :
    (∫ Ω, F (horizontalVisibilityGraph (hrdmSpatialHeight lam n Ω))
        ∂hrdmSpatialMeasure lam n (1 - a) a (sub_nonneg.mpr ha1) ha0 (by linarith)) =
      (∫ Ω, F (horizontalVisibilityGraph (hrdmSpatialHeight lam n Ω))
        ∂hrdmSpatialMeasure lam n (1 - a) 0 (sub_nonneg.mpr ha1) le_rfl (by linarith)) := by
  have hg₁ := (hrdmSpatialGraph_measurable lam n).aemeasurable
    (μ := hrdmSpatialMeasure lam n (1 - a) a (sub_nonneg.mpr ha1) ha0 (by linarith))
  have hg₂ := (hrdmSpatialGraph_measurable lam n).aemeasurable
    (μ := hrdmSpatialMeasure lam n (1 - a) 0 (sub_nonneg.mpr ha1) le_rfl (by linarith))
  rw [← integral_map hg₁ hF.aestronglyMeasurable,
    hrdmSpatialGraph_param_invariance_left lam n ha0 ha1,
    integral_map hg₂ hF.aestronglyMeasurable]

/-- **Observable expectation invariance (, right leg)**: every measurable
graph observable $X$ satisfies $X(1 - a, a) = X(0, a)$ for $a \in [0, 1]$. -/
theorem hrdmSpatialGraph_expectation_invariance_right (lam n : ℕ) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (F : SimpleGraph (Fin (lam ^ n)) → ℝ)
    (hF : Measurable F) :
    (∫ Ω, F (horizontalVisibilityGraph (hrdmSpatialHeight lam n Ω))
        ∂hrdmSpatialMeasure lam n (1 - a) a (sub_nonneg.mpr ha1) ha0 (by linarith)) =
      (∫ Ω, F (horizontalVisibilityGraph (hrdmSpatialHeight lam n Ω))
        ∂hrdmSpatialMeasure lam n 0 a le_rfl ha0 (by linarith)) := by
  have hg₁ := (hrdmSpatialGraph_measurable lam n).aemeasurable
    (μ := hrdmSpatialMeasure lam n (1 - a) a (sub_nonneg.mpr ha1) ha0 (by linarith))
  have hg₂ := (hrdmSpatialGraph_measurable lam n).aemeasurable
    (μ := hrdmSpatialMeasure lam n 0 a le_rfl ha0 (by linarith))
  rw [← integral_map hg₁ hF.aestronglyMeasurable,
    hrdmSpatialGraph_param_invariance_right lam n ha0 ha1,
    integral_map hg₂ hF.aestronglyMeasurable]

/-- Any constant height profile $x : \mathrm{Fin}\,N \to \mathbb{R}$ induces the path graph
`SimpleGraph.pathGraph N`. -/
theorem horizontalVisibilityGraph_const_eq_pathGraph {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i j, x i = x j) :
    horizontalVisibilityGraph x = SimpleGraph.pathGraph N := by
  ext i j
  rw [horizontalVisibilityGraph_adj, horizVisible_iff, SimpleGraph.pathGraph_adj]
  constructor
  · rintro ⟨hne, hvis⟩
    rcases lt_or_gt_of_ne hne with hij | hji
    · left; by_contra hstep
      have hlt := (hvis ⟨i.val + 1, by omega⟩
        (by simp [le_of_lt hij, Fin.lt_def]) (by simp [le_of_lt hij, Fin.lt_def]; omega)).1
      rw [hx _ i] at hlt; exact lt_irrefl _ hlt
    · right; by_contra hstep
      have hlt := (hvis ⟨j.val + 1, by omega⟩
        (by simp [le_of_lt hji, Fin.lt_def]) (by simp [le_of_lt hji, Fin.lt_def]; omega)).1
      rw [hx _ i] at hlt; exact lt_irrefl _ hlt
  · rintro (h | h)
    · refine ⟨Fin.ne_of_val_ne (by omega), fun k hik hkj ↦ ?_⟩
      simp only [min_eq_left (Fin.le_def.mpr (show i.val ≤ j.val by omega)),
        max_eq_right (Fin.le_def.mpr (show i.val ≤ j.val by omega)), Fin.lt_def] at hik hkj
      omega
    · refine ⟨Fin.ne_of_val_ne (by omega), fun k hjk hki ↦ ?_⟩
      simp only [min_eq_right (Fin.le_def.mpr (show j.val ≤ i.val by omega)),
        max_eq_left (Fin.le_def.mpr (show j.val ≤ i.val by omega)), Fin.lt_def] at hjk hki
      omega

/-- The path graph on `Fin N` is acyclic. -/
theorem pathGraph_isAcyclic (N : ℕ) : (SimpleGraph.pathGraph N).IsAcyclic := by
  intro v c hc
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image c.support.toFinset (fun u : Fin N ↦ u.val)
    ⟨v, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support c)⟩
  obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
    (List.mem_toFinset.mp hm_mem)
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hlen_pos : 0 < c.length := by omega
  let u₁ : Fin N := if i = 0 then c.getVert (c.length - 1) else c.getVert (i - 1)
  let u₂ : Fin N := if i = c.length then c.getVert 1 else c.getVert (i + 1)
  have hu₁_adj : (SimpleGraph.pathGraph N).Adj m u₁ := by
    rw [← hi_eq]; dsimp [u₁]; split_ifs with hi0
    · rw [hi0, c.getVert_zero]
      have hadj := c.adj_getVert_succ (show c.length - 1 < c.length by omega)
      rw [show c.length - 1 + 1 = c.length by omega, c.getVert_length] at hadj; exact hadj.symm
    · have hadj := c.adj_getVert_succ (show i - 1 < c.length by omega)
      rw [show i - 1 + 1 = i by omega] at hadj; exact hadj.symm
  have hu₂_adj : (SimpleGraph.pathGraph N).Adj m u₂ := by
    rw [← hi_eq]; dsimp [u₂]; split_ifs with hilast
    · rw [hilast, c.getVert_length]
      have h0 : (SimpleGraph.pathGraph N).Adj (c.getVert 0) (c.getVert 1) := by
        simpa using c.adj_getVert_succ hlen_pos
      rwa [c.getVert_zero] at h0
    · exact c.adj_getVert_succ (by omega)
  have hu₁_supp : u₁ ∈ c.support := by
    dsimp [u₁]; split_ifs
    · exact c.getVert_mem_support _
    · exact c.getVert_mem_support _
  have hu₂_supp : u₂ ∈ c.support := by
    dsimp [u₂]; split_ifs
    · exact c.getVert_mem_support _
    · exact c.getVert_mem_support _
  have hu₁_le : u₁.val ≤ m.val := hm_max u₁ (List.mem_toFinset.mpr hu₁_supp)
  have hu₂_le : u₂.val ≤ m.val := hm_max u₂ (List.mem_toFinset.mpr hu₂_supp)
  rw [SimpleGraph.pathGraph_adj] at hu₁_adj hu₂_adj
  have hu_eq : u₁ = u₂ := by
    dsimp [u₁, u₂] at hu₁_adj hu₂_adj hu₁_le hu₂_le ⊢
    split_ifs at hu₁_adj hu₂_adj hu₁_le hu₂_le ⊢ <;> exact Fin.ext (by omega)
  rcases eq_or_ne i 0 with rfl | hi0
  · have hneq : (0 : ℕ) ≠ c.length := by omega
    simp only [u₁, u₂, ↓reduceIte, hneq] at hu_eq
    have := hc.getVert_injOn (by simp; omega) (by simp; omega) hu_eq; omega
  · rcases eq_or_ne i c.length with rfl | hilast
    · simp only [u₁, u₂, hi0, ↓reduceIte] at hu_eq
      have := hc.getVert_injOn (by simp; omega) (by simp; omega) hu_eq; omega
    · simp only [u₁, u₂, hi0, hilast, ↓reduceIte] at hu_eq
      rcases eq_or_ne i 1 with rfl | hi1
      · simp only [Nat.sub_self, Nat.reduceAdd, c.getVert_zero, ← c.getVert_length] at hu_eq
        have := hc.getVert_injOn (by simp; omega) (by simp; omega) hu_eq; omega
      · have := hc.getVert_injOn (by simp; omega) (by simp; omega) hu_eq; omega

/-- The local clustering coefficient of `SimpleGraph.pathGraph N` vanishes identically. -/
theorem pathGraph_localClusteringCoeff_eq_zero (N : ℕ) :
    (SimpleGraph.pathGraph N).localClusteringCoeff = 0 :=
  (pathGraph_isAcyclic N).localClusteringCoeff_eq_zero

/-- Every interior vertex $0 < i < N - 1$ of `SimpleGraph.pathGraph N` has degree $2$. -/
theorem pathGraph_degree_interior {N : ℕ} {i : Fin N} (hi0 : 0 < i.val) (hiN : i.val + 1 < N) :
    (SimpleGraph.pathGraph N).degree i = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.pathGraph N).neighborFinset i =
      {⟨i.val - 1, by omega⟩, ⟨i.val + 1, hiN⟩} := by
    ext j; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  rw [hset, Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]

/-- The mean degree of `SimpleGraph.pathGraph N` ($N \ge 1$) equals $2(1 - 1/N)$. -/
theorem pathGraph_mean_degree {N : ℕ} (hN : 1 ≤ N) :
    ((∑ i : Fin N, (SimpleGraph.pathGraph N).degree i : ℕ) : ℝ) / (N : ℝ) =
      2 * (1 - 1 / (N : ℝ)) := by
  have hcard : ∀ i : Fin N, (SimpleGraph.pathGraph N).degree i =
      (if 0 < i.val then 1 else 0) + (if i.val + 1 < N then 1 else 0) := by
    intro i; rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases h0 : 0 < i.val <;> by_cases h1 : i.val + 1 < N
    · have hset : (SimpleGraph.pathGraph N).neighborFinset i =
          {⟨i.val - 1, by omega⟩, ⟨i.val + 1, h1⟩} := by
        ext j; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hset, Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      simp [h0, h1]
    · have hset : (SimpleGraph.pathGraph N).neighborFinset i = {⟨i.val - 1, by omega⟩} := by
        ext j; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hset, Finset.card_singleton]; simp [h0, h1]
    · have hset : (SimpleGraph.pathGraph N).neighborFinset i = {⟨i.val + 1, h1⟩} := by
        ext j; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hset, Finset.card_singleton]; simp [h0, h1]
    · have hset : (SimpleGraph.pathGraph N).neighborFinset i = ∅ := by
        ext j; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
          Finset.notMem_empty, iff_false]; omega
      rw [hset, Finset.card_empty]; simp [h0, h1]
  have hs0 : (∑ i : Fin N, if 0 < i.val then 1 else 0) = N - 1 := by
    rw [← Finset.card_filter, show Finset.univ.filter (fun i : Fin N ↦ 0 < i.val) =
      Finset.univ.erase ⟨0, by omega⟩ by ext i; simp [Fin.ext_iff]; omega,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hs1 : (∑ i : Fin N, if i.val + 1 < N then 1 else 0) = N - 1 := by
    rw [← Finset.card_filter, show Finset.univ.filter (fun i : Fin N ↦ i.val + 1 < N) =
      Finset.univ.erase ⟨N - 1, by omega⟩ by ext i; simp [Fin.ext_iff]; omega,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ i : Fin N, (SimpleGraph.pathGraph N).degree i = 2 * (N - 1) := by
    simp_rw [hcard, Finset.sum_add_distrib, hs0, hs1]; omega
  rw [hsum, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hN, Nat.cast_one]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma hrdmSpatialGraph_ae_pathGraph_of_dirac (lam n : ℕ) {P Q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) (c₀ : Fin 3)
    (hc₀ : (hrdmStepPMF P Q hP hQ hPQ).toMeasure ({c₀}ᶜ) = 0) :
    ∀ᵐ Ω ∂hrdmSpatialMeasure lam n P Q hP hQ hPQ,
      horizontalVisibilityGraph (hrdmSpatialHeight lam n Ω) = SimpleGraph.pathGraph (lam ^ n) := by
  let μ₀ := (hrdmStepPMF P Q hP hQ hPQ).toMeasure
  have hall : ∀ g : Fin n, ∀ blk : Fin (lam ^ (g.val + 1)),
      ∀ᵐ Ω ∂hrdmSpatialMeasure lam n P Q hP hQ hPQ, Ω g blk = c₀ := fun g blk ↦ by
    rw [hrdmSpatialMeasure_def, ae_iff]
    have hpre : {Ω : (g : Fin n) → Fin (lam ^ (g.val + 1)) → Fin 3 | Ω g blk ≠ c₀} =
        Function.eval g ⁻¹' (Function.eval blk ⁻¹' (({c₀} : Set (Fin 3))ᶜ)) := by
      ext Ω; simp
    have heval_g := measurePreserving_eval
      (fun k : Fin n ↦ Measure.pi fun _ : Fin (lam ^ (k.val + 1)) ↦ μ₀) g
    have heval_b := measurePreserving_eval (fun _ : Fin (lam ^ (g.val + 1)) ↦ μ₀) blk
    rw [hpre, heval_g.measure_preimage (MeasurableSet.nullMeasurableSet
      ((measurableSet_singleton c₀).compl.preimage (measurable_pi_apply blk))),
      heval_b.measure_preimage (MeasurableSet.nullMeasurableSet
        (measurableSet_singleton c₀).compl), hc₀]
  have hae_eq : ∀ᵐ Ω ∂hrdmSpatialMeasure lam n P Q hP hQ hPQ,
      ∀ g : Fin n, ∀ blk : Fin (lam ^ (g.val + 1)), Ω g blk = c₀ :=
    ae_all_iff.mpr fun g ↦ ae_all_iff.mpr fun blk ↦ hall g blk
  filter_upwards [hae_eq] with Ω hΩ
  apply horizontalVisibilityGraph_const_eq_pathGraph
  intro i j; simp [hrdmSpatialHeight_def, hΩ]

/-- At $(P, Q) = (0, 0)$ (no deposition or erosion), the spatial HRDM HVG is almost surely the
path graph on $\lambda^n$ vertices. -/
theorem hrdmSpatialGraph_ae_eq_pathGraph_zero (lam n : ℕ) :
    ∀ᵐ Ω ∂hrdmSpatialMeasure lam n 0 0 le_rfl le_rfl (by norm_num),
      horizontalVisibilityGraph (hrdmSpatialHeight lam n Ω) = SimpleGraph.pathGraph (lam ^ n) := by
  refine hrdmSpatialGraph_ae_pathGraph_of_dirac lam n le_rfl le_rfl (by norm_num) 1 ?_
  rw [PMF.toMeasure_apply _ (measurableSet_singleton 1).compl,
    tsum_eq_sum (s := Finset.univ) (fun c hc ↦ (hc (Finset.mem_univ c)).elim)]
  simp [Fin.sum_univ_three]

/-- At $(P, Q) = (1, 0)$ (deterministic full-layer deposition), the spatial HRDM HVG is almost
surely the path graph on $\lambda^n$ vertices. -/
theorem hrdmSpatialGraph_ae_eq_pathGraph_one (lam n : ℕ) :
    ∀ᵐ Ω ∂hrdmSpatialMeasure lam n 1 0 zero_le_one le_rfl (by norm_num),
      horizontalVisibilityGraph (hrdmSpatialHeight lam n Ω) = SimpleGraph.pathGraph (lam ^ n) := by
  refine hrdmSpatialGraph_ae_pathGraph_of_dirac lam n zero_le_one le_rfl (by norm_num) 2 ?_
  rw [PMF.toMeasure_apply _ (measurableSet_singleton 2).compl,
    tsum_eq_sum (s := Finset.univ) (fun c hc ↦ (hc (Finset.mem_univ c)).elim)]
  simp [Fin.sum_univ_three]

/-- **Hierarchical tree correlation check**: at $\lambda = 3, n = 2, P = Q = 1/2$, sites $0$ and
$2$ share the generation-1 increment $a_{1,0}/3$, so the HVG edge $\{0, 2\}$ occurs with exact
probability $1/8$ (in contrast to $7/32$ under independent column walks). -/
theorem hrdmSpatialGraph_adj_zero_two_prob_three_two :
    (hrdmSpatialMeasure 3 2 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)).real
      {Ω | (horizontalVisibilityGraph (hrdmSpatialHeight 3 2 Ω)).Adj
        ⟨0, by decide⟩ ⟨2, by decide⟩} = 1 / 8 := by
  let μ := hrdmSpatialMeasure 3 2 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  let μ₀ := (hrdmStepPMF (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)).toMeasure
  let s : Fin (3 ^ ((1 : Fin 2).val + 1)) → Set (Fin 3) := fun b ↦
    if b.val = 0 then {2} else if b.val = 1 then {0} else if b.val = 2 then {2} else Set.univ
  let T : Set ((g : Fin 2) → Fin (3 ^ (g.val + 1)) → Fin 3) :=
    Function.eval (1 : Fin 2) ⁻¹' (Set.univ.pi s)
  let S : Set ((g : Fin 2) → Fin (3 ^ (g.val + 1)) → Fin 3) :=
    {Ω | (horizontalVisibilityGraph (hrdmSpatialHeight 3 2 Ω)).Adj ⟨0, by decide⟩ ⟨2, by decide⟩}
  have hm1 : μ₀ {1} = 0 := by
    dsimp [μ₀]; rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1)]; norm_num
  have hne1 (b : Fin (3 ^ ((1 : Fin 2).val + 1))) : ∀ᵐ Ω ∂μ, Ω 1 b ≠ 1 := by
    dsimp [μ]; rw [hrdmSpatialMeasure_def, ae_iff]
    have hpre : {Ω : (g : Fin 2) → Fin (3 ^ (g.val + 1)) → Fin 3 | ¬ Ω 1 b ≠ 1} =
        Function.eval (1 : Fin 2) ⁻¹' (Function.eval b ⁻¹' ({1} : Set (Fin 3))) := by
      ext Ω; simp
    have heval_g := measurePreserving_eval
      (fun k : Fin 2 ↦ Measure.pi fun _ : Fin (3 ^ (k.val + 1)) ↦ μ₀) (1 : Fin 2)
    have heval_b := measurePreserving_eval (fun _ : Fin (3 ^ ((1 : Fin 2).val + 1)) ↦ μ₀) b
    rw [hpre, heval_g.measure_preimage (MeasurableSet.nullMeasurableSet
      ((measurableSet_singleton 1).preimage (measurable_pi_apply b)))]
    erw [heval_b.measure_preimage (MeasurableSet.nullMeasurableSet (measurableSet_singleton 1))]
    exact hm1
  have hae_iff : ∀ᵐ Ω ∂μ, (Ω ∈ S ↔ Ω ∈ T) := by
    filter_upwards [hne1 0, hne1 1, hne1 2] with Ω h0 h1 h2
    have hblk : hrdmBlockIndex 3 2 0 ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
        hrdmBlockIndex 3 2 0 ⟨1, by decide⟩ = ⟨0, by decide⟩ ∧
        hrdmBlockIndex 3 2 0 ⟨2, by decide⟩ = ⟨0, by decide⟩ ∧
        hrdmBlockIndex 3 2 1 ⟨0, by decide⟩ = 0 ∧
        hrdmBlockIndex 3 2 1 ⟨1, by decide⟩ = 1 ∧
        hrdmBlockIndex 3 2 1 ⟨2, by decide⟩ = 2 := by
      simp [Fin.ext_iff]
    have hadj : Ω ∈ S ↔
        hrdmSpatialHeight 3 2 Ω ⟨1, by decide⟩ < hrdmSpatialHeight 3 2 Ω ⟨0, by decide⟩ ∧
        hrdmSpatialHeight 3 2 Ω ⟨1, by decide⟩ < hrdmSpatialHeight 3 2 Ω ⟨2, by decide⟩ := by
      simp only [S, Set.mem_ofPred_eq, horizontalVisibilityGraph_adj, horizVisible_iff]
      have hmin : min (⟨0, by decide⟩ : Fin (3 ^ 2)) ⟨2, by decide⟩ = ⟨0, by decide⟩ := by decide
      have hmax : max (⟨0, by decide⟩ : Fin (3 ^ 2)) ⟨2, by decide⟩ = ⟨2, by decide⟩ := by decide
      rw [hmin, hmax]
      constructor
      · intro ⟨_, h⟩
        exact h ⟨1, by decide⟩ (by decide) (by decide)
      · intro h
        refine ⟨by decide, fun k hk0 hk2 ↦ ?_⟩
        rw [Fin.lt_def] at hk0 hk2
        have hk1 : k = ⟨1, by decide⟩ := Fin.ext (by dsimp at hk0 hk2 ⊢; omega)
        subst hk1; exact h
    have hS_step : Ω ∈ S ↔
        hrdmStepSign (Ω 1 1) < hrdmStepSign (Ω 1 0) ∧
        hrdmStepSign (Ω 1 1) < hrdmStepSign (Ω 1 2) := by
      rw [hadj]
      simp only [hrdmSpatialHeight_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hblk]
      constructor
      · rintro ⟨hl, hr⟩; constructor <;> linarith
      · rintro ⟨hl, hr⟩; constructor <;> linarith
    have hT_eq : Ω ∈ T ↔ Ω 1 0 = 2 ∧ Ω 1 1 = 0 ∧ Ω 1 2 = 2 := by
      simp only [T, Set.mem_preimage, Set.mem_pi, Set.mem_univ, Function.eval, s, forall_true_left]
      constructor
      · intro h
        have h0' := h 0; have h1' := h 1; have h2' := h 2
        simp only [Fin.val_zero, ↓reduceIte, Set.mem_singleton_iff, Fin.val_one] at h0' h1' h2'
        exact ⟨h0', h1', h2'⟩
      · rintro ⟨h0', h1', h2'⟩ b
        fin_cases b <;> simp [h0', h1', h2']
    rw [hS_step, hT_eq]
    generalize Ω 1 0 = c0 at h0 ⊢
    generalize Ω 1 1 = c1 at h1 ⊢
    generalize Ω 1 2 = c2 at h2 ⊢
    fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> simp_all
  have hmeas_eq : μ S = μ T := measure_congr hae_iff
  have heval_g := measurePreserving_eval
    (fun k : Fin 2 ↦ Measure.pi fun _ : Fin (3 ^ (k.val + 1)) ↦ μ₀) (1 : Fin 2)
  have hpi_meas : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.univ_pi fun b ↦ by
      dsimp [s]; split_ifs <;> simp
  have hμT : μ T = ∏ b : Fin (3 ^ ((1 : Fin 2).val + 1)), μ₀ (s b) := by
    dsimp [μ, T]
    rw [hrdmSpatialMeasure_def, heval_g.measure_preimage hpi_meas.nullMeasurableSet]
    exact Measure.pi_pi (fun _ : Fin (3 ^ ((1 : Fin 2).val + 1)) ↦ μ₀) s
  have hμ₀_0 : μ₀ {0} = ENNReal.ofReal (1 / 2) := by
    dsimp [μ₀]; rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0)]; simp
  have hμ₀_2 : μ₀ {2} = ENNReal.ofReal (1 / 2) := by
    dsimp [μ₀]; rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 2)]; simp
  have hμ₀_univ : μ₀ Set.univ = 1 := by simp [μ₀]
  have hprod : (∏ b : Fin (3 ^ ((1 : Fin 2).val + 1)), μ₀ (s b)) = ENNReal.ofReal (1 / 8) := by
    have htail (k : Fin 8) (hk : 2 ≤ k.val) : μ₀ (s (Fin.succ k)) = 1 := by
      have hs : s (Fin.succ k) = Set.univ := by
        simp only [s, Fin.val_succ]; split_ifs <;> first | contradiction | omega | rfl
      rw [hs, hμ₀_univ]
    have hs0 : μ₀ (s 0) = ENNReal.ofReal (1 / 2) := by simp [s, hμ₀_2]
    have hs1 : μ₀ (s (Fin.succ 0)) = ENNReal.ofReal (1 / 2) := by
      rw [show (Fin.succ 0 : Fin 9) = 1 from rfl]; simp [s, hμ₀_0]
    have hs2 : μ₀ (s (Fin.succ 1)) = ENNReal.ofReal (1 / 2) := by
      rw [show (Fin.succ 1 : Fin 9) = 2 from rfl]; simp [s, hμ₀_2]
    change (∏ b : Fin 9, μ₀ (s b)) = ENNReal.ofReal (1 / 8)
    rw [Fin.prod_univ_succ, Fin.prod_univ_eight, hs0, hs1, hs2,
      htail 2 (by decide), htail 3 (by decide), htail 4 (by decide),
      htail 5 (by decide), htail 6 (by decide), htail 7 (by decide)]
    simp only [mul_one]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  change (μ S).toReal = 1 / 8
  rw [hmeas_eq, hμT, hprod, ENNReal.toReal_ofReal (by norm_num)]

/-! ### 4. Characteristic Function and Exact Moments -/

/-- Single-step characteristic function factor
$P e^{i t \lambda^{-(j+1)}} + Q e^{-i t \lambda^{-(j+1)}} + (1 - P - Q)$ in
`\eqref{eq:char_function}`. -/
noncomputable def hrdmCharFactor (lam : ℕ) (P Q : ℝ) (j : ℕ) (t : ℝ) : ℂ :=
  (P : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((lam : ℝ)⁻¹ ^ (j + 1) : ℝ)) +
    (Q : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * ((lam : ℝ)⁻¹ ^ (j + 1) : ℝ)) +
    ((1 - P - Q : ℝ) : ℂ)

/-- Definitional unfolding of `hrdmCharFactor`. -/
theorem hrdmCharFactor_def (lam : ℕ) (P Q : ℝ) (j : ℕ) (t : ℝ) :
    hrdmCharFactor lam P Q j t =
      (P : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((lam : ℝ)⁻¹ ^ (j + 1) : ℝ)) +
        (Q : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * ((lam : ℝ)⁻¹ ^ (j + 1) : ℝ)) +
        ((1 - P - Q : ℝ) : ℂ) := by
  rw [hrdmCharFactor]

private lemma integral_hrdmStep_fn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) (j : ℕ)
    (g : Fin 3 → E) :
    (∫ ω, g (ω j) ∂hrdmMeasure P Q hP hQ hPQ) =
      Q • g 0 + (1 - P - Q) • g 1 + P • g 2 := by
  have heq : (fun ω : ℕ → Fin 3 ↦ g (ω j)) =
      fun ω ↦ ({0} : Set (Fin 3)).indicator (fun _ ↦ g 0) (ω j) +
        ({1} : Set (Fin 3)).indicator (fun _ ↦ g 1) (ω j) +
        ({2} : Set (Fin 3)).indicator (fun _ ↦ g 2) (ω j) := by
    ext ω; generalize hc : ω j = c; fin_cases c <;> simp
  have hm : ∀ c : Fin 3, MeasurableSet ((fun ω : ℕ → Fin 3 ↦ ω j) ⁻¹' ({c} : Set (Fin 3))) :=
    fun c ↦ (measurableSet_singleton c).preimage (measurable_pi_apply j)
  have hpre : ∀ c : Fin 3, (fun ω : ℕ → Fin 3 ↦ ({c} : Set (Fin 3)).indicator (fun _ ↦ g c) (ω j)) =
      ((fun ω : ℕ → Fin 3 ↦ ω j) ⁻¹' ({c} : Set (Fin 3))).indicator (fun _ ↦ g c) := by
    intro c; ext ω; simp [Set.indicator]
  have hind : ∀ c : Fin 3,
      (∫ ω, (({c} : Set (Fin 3)).indicator (fun _ ↦ g c)) (ω j) ∂hrdmMeasure P Q hP hQ hPQ) =
        ((hrdmStepPMF P Q hP hQ hPQ c).toReal) • g c := by
    intro c
    rw [hpre c, integral_indicator_const _ (hm c)]
    have heval := measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ (hrdmStepPMF P Q hP hQ hPQ).toMeasure) j
    rw [hrdmMeasure_def, Measure.real]
    have hmeas_eq : (Measure.infinitePi fun _ : ℕ ↦ (hrdmStepPMF P Q hP hQ hPQ).toMeasure)
        ((fun ω : ℕ → Fin 3 ↦ ω j) ⁻¹' ({c} : Set (Fin 3))) =
        (hrdmStepPMF P Q hP hQ hPQ).toMeasure ({c} : Set (Fin 3)) :=
      heval.measure_preimage (MeasurableSet.nullMeasurableSet (measurableSet_singleton c))
    rw [hmeas_eq, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c)]
  have hint : ∀ c : Fin 3,
      Integrable (fun ω ↦ ({c} : Set (Fin 3)).indicator (fun _ ↦ g c) (ω j))
        (hrdmMeasure P Q hP hQ hPQ) := fun c ↦ by
    rw [hpre c]
    exact (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator (hm c)
  have hint01 : Integrable (fun ω ↦ ({0} : Set (Fin 3)).indicator (fun _ ↦ g 0) (ω j) +
      ({1} : Set (Fin 3)).indicator (fun _ ↦ g 1) (ω j)) (hrdmMeasure P Q hP hQ hPQ) :=
    (hint 0).add (hint 1)
  have h1 : 0 ≤ 1 - P - Q := by linarith
  rw [heq, integral_add hint01 (hint 2), integral_add (hint 0) (hint 1), hind 0, hind 1, hind 2]
  simp [hrdmStepPMF, hrdmStepWeight, ENNReal.toReal_ofReal, hQ, h1, hP]

private lemma integral_exp_hrdmStep (lam j : ℕ) (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) (t : ℝ) :
    (∫ ω, Complex.exp (Complex.I * (t : ℂ) * (hrdmStep lam j ω : ℂ))
      ∂hrdmMeasure P Q hP hQ hPQ) = hrdmCharFactor lam P Q j t := by
  simp_rw [hrdmStep_def]
  rw [integral_hrdmStep_fn P Q hP hQ hPQ j (fun c ↦
    Complex.exp (Complex.I * (t : ℂ) * ((hrdmStepSign c * (lam : ℝ)⁻¹ ^ (j + 1) : ℝ) : ℂ)))]
  simp only [hrdmStepSign_zero, hrdmStepSign_one, hrdmStepSign_two, Complex.real_smul,
    hrdmCharFactor_def]
  push_cast
  simp only [mul_neg, neg_mul, zero_mul, mul_zero, Complex.exp_zero, one_mul]
  ring

private lemma integral_exp_hrdmPartialHeight (lam n : ℕ) (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) (t : ℝ) :
    (∫ ω, Complex.exp (Complex.I * (t : ℂ) * (hrdmPartialHeight lam n ω : ℂ))
      ∂hrdmMeasure P Q hP hQ hPQ) = ∏ j ∈ Finset.range n, hrdmCharFactor lam P Q j t := by
  let μ := hrdmMeasure P Q hP hQ hPQ
  let X : ℕ → (ℕ → Fin 3) → ℂ :=
    fun j ω ↦ Complex.exp (Complex.I * (t : ℂ) * (hrdmStep lam j ω : ℂ))
  have hX_meas : ∀ j, Measurable (X j) := fun j ↦
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hrdmStep_measurable lam j)))
  have hX_indep : iIndepFun X μ :=
    (hrdmStep_iIndepFun lam P Q hP hQ hPQ).comp
      (fun _ x ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))
      (fun _ ↦ Complex.continuous_exp.measurable.comp
        (measurable_const.mul Complex.continuous_ofReal.measurable))
  have hX_int : ∀ j, Integrable (X j) μ := fun j ↦
    Integrable.of_bound (hX_meas j).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      have hrew : Complex.I * (t : ℂ) * (hrdmStep lam j ω : ℂ) =
          ((t * hrdmStep lam j ω : ℝ) : ℂ) * Complex.I := by push_cast; ring
      dsimp [X]; rw [hrew, Complex.norm_exp_ofReal_mul_I])
  have hprod_eq : ∀ ω, Complex.exp (Complex.I * (t : ℂ) * (hrdmPartialHeight lam n ω : ℂ)) =
      (∏ j ∈ Finset.range n, X j) ω := fun ω ↦ by
    simp only [hrdmPartialHeight_def, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum,
      Finset.prod_apply, X]
  have hind_prod : ∀ m : ℕ, (∫ ω, (∏ j ∈ Finset.range m, X j) ω ∂μ) =
      ∏ j ∈ Finset.range m, hrdmCharFactor lam P Q j t := by
    intro m
    induction m with
    | zero => simp [μ]
    | succ m ih =>
      have hsucc : (∏ j ∈ Finset.range (m + 1), X j) =
          fun ω ↦ (∏ j ∈ Finset.range m, X j) ω * X m ω := by
        ext ω; simp [Finset.prod_range_succ]
      rw [hsucc, Finset.prod_range_succ]
      have hind := hX_indep.indepFun_finsetProd_of_notMem hX_meas
        (s := Finset.range m) (i := m) Finset.notMem_range_self
      have hprod_meas : AEStronglyMeasurable (∏ j ∈ Finset.range m, X j) μ := by
        have hfn : (∏ j ∈ Finset.range m, X j) = fun ω ↦ ∏ j ∈ Finset.range m, X j ω := by
          ext ω; simp
        rw [hfn]; exact (Finset.measurable_fun_prod _ fun j _ ↦ hX_meas j).aestronglyMeasurable
      rw [hind.integral_fun_mul_eq_mul_integral hprod_meas (hX_int m).aestronglyMeasurable, ih,
        integral_exp_hrdmStep]
  simp_rw [hprod_eq]; exact hind_prod n

private lemma multipliable_hrdmCharFactor {lam : ℕ} (hlam : 2 ≤ lam) (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) (t : ℝ) :
    Multipliable (fun j : ℕ ↦ hrdmCharFactor lam P Q j t) := by
  have hrew : (fun j : ℕ ↦ hrdmCharFactor lam P Q j t) =
      fun j : ℕ ↦ 1 + (hrdmCharFactor lam P Q j t - 1) := by ext j; ring
  rw [hrew]
  refine Complex.multipliable_one_add_of_summable ?_
  have hev : ∀ᶠ j : ℕ in atTop,
      ‖hrdmCharFactor lam P Q j t - 1‖ ≤ 2 * |t| * (lam : ℝ)⁻¹ ^ (j + 1) := by
    have htend : Tendsto (fun j : ℕ ↦ |t| * (lam : ℝ)⁻¹ ^ (j + 1)) atTop (𝓝 0) := by
      have hbase : Tendsto (fun j : ℕ ↦ |t| * ((lam : ℝ)⁻¹ * (lam : ℝ)⁻¹ ^ j)) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_nat_lt_one hlam)).const_mul (lam : ℝ)⁻¹).const_mul |t|
      simpa [pow_succ'] using hbase
    filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with j hj
    rw [← integral_exp_hrdmStep lam j P Q hP hQ hPQ t,
      show (1 : ℂ) = ∫ _, (1 : ℂ) ∂hrdmMeasure P Q hP hQ hPQ by simp, ← integral_sub]
    · calc
        ‖∫ ω, (Complex.exp (Complex.I * (t : ℂ) * (hrdmStep lam j ω : ℂ)) - 1)
            ∂hrdmMeasure P Q hP hQ hPQ‖
          ≤ ∫ ω, ‖Complex.exp (Complex.I * (t : ℂ) * (hrdmStep lam j ω : ℂ)) - 1‖
              ∂hrdmMeasure P Q hP hQ hPQ := norm_integral_le_integral_norm _
        _ ≤ ∫ _, 2 * |t| * (lam : ℝ)⁻¹ ^ (j + 1) ∂hrdmMeasure P Q hP hQ hPQ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const _) (ae_of_all _ fun ω ↦ ?_)
            set z : ℂ := Complex.I * (t : ℂ) * (hrdmStep lam j ω : ℂ)
            have hz_norm : ‖z‖ ≤ |t| * (lam : ℝ)⁻¹ ^ (j + 1) := by
              simp only [z, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (abs_hrdmStep_le lam j ω) (abs_nonneg t)
            calc
              ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := Complex.norm_exp_sub_one_le (hz_norm.trans hj.le)
              _ ≤ 2 * (|t| * (lam : ℝ)⁻¹ ^ (j + 1)) := by linarith
              _ = 2 * |t| * (lam : ℝ)⁻¹ ^ (j + 1) := by ring
        _ = 2 * |t| * (lam : ℝ)⁻¹ ^ (j + 1) := by simp
    · exact Integrable.of_bound ((Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (hrdmStep_measurable lam j)))).aestronglyMeasurable) 1
        (ae_of_all _ fun ω ↦ by
          have hrew' : Complex.I * (t : ℂ) * (hrdmStep lam j ω : ℂ) =
              ((t * hrdmStep lam j ω : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hrew', Complex.norm_exp_ofReal_mul_I])
    · exact integrable_const _
  rw [← Nat.cofinite_eq_atTop] at hev
  exact Summable.of_norm_bounded_eventually ((summable_inv_pow_succ hlam).mul_left (2 * |t|)) hev

/-- **Characteristic function (, App. B)**: for $\lambda \ge 2$,
$$\varphi_H(t) = \prod_{j=1}^\infty
  \left[P e^{i t \lambda^{-j}} + Q e^{-i t \lambda^{-j}} + (1 - P - Q)\right].$$ -/
theorem charFun_hrdmHeightLaw {lam : ℕ} (hlam : 2 ≤ lam) (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) (t : ℝ) :
    charFun (hrdmHeightLaw lam P Q hP hQ hPQ) t = ∏' j : ℕ, hrdmCharFactor lam P Q j t := by
  rw [charFun_apply_real, hrdmHeightLaw_def,
    integral_map (hrdmHeight_measurable lam).aemeasurable (by fun_prop)]
  have hlhs : Tendsto
      (fun n : ℕ ↦ ∫ ω, Complex.exp (Complex.I * (t : ℂ) * (hrdmPartialHeight lam n ω : ℂ))
        ∂hrdmMeasure P Q hP hQ hPQ)
      atTop
      (𝓝 (∫ ω, Complex.exp ((t : ℂ) * (hrdmHeight lam ω : ℂ) * Complex.I)
        ∂hrdmMeasure P Q hP hQ hPQ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ ?_)
      (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · exact (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (hrdmPartialHeight_measurable lam n)))).aestronglyMeasurable
    · have hrew : Complex.I * (t : ℂ) * (hrdmPartialHeight lam n ω : ℂ) =
          ((t * hrdmPartialHeight lam n ω : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I]
    · have hrew : ((t : ℂ) * (hrdmHeight lam ω : ℂ) * Complex.I) =
          Complex.I * (t : ℂ) * (hrdmHeight lam ω : ℂ) := by ring
      rw [hrew]
      exact (Complex.continuous_exp.tendsto _).comp
        (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
          ((hrdmStep_summable hlam ω).hasSum.tendsto_sum_nat)))
  have hrhs : Tendsto
      (fun n : ℕ ↦ ∏ j ∈ Finset.range n, hrdmCharFactor lam P Q j t)
      atTop (𝓝 (∏' j : ℕ, hrdmCharFactor lam P Q j t)) :=
    (multipliable_hrdmCharFactor hlam P Q hP hQ hPQ t).hasProd.tendsto_prod_nat
  simp_rw [integral_exp_hrdmPartialHeight] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

private lemma integral_hrdmStep (lam j : ℕ) (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    (∫ ω, hrdmStep lam j ω ∂hrdmMeasure P Q hP hQ hPQ) =
      (P - Q) * (lam : ℝ)⁻¹ ^ (j + 1) := by
  simp_rw [hrdmStep_def]
  rw [integral_hrdmStep_fn P Q hP hQ hPQ j (fun c ↦ hrdmStepSign c * (lam : ℝ)⁻¹ ^ (j + 1))]
  simp only [hrdmStepSign_zero, hrdmStepSign_one, hrdmStepSign_two, smul_eq_mul]; ring

private lemma integral_hrdmStep_sq (lam j : ℕ) (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    (∫ ω, (hrdmStep lam j ω) ^ 2 ∂hrdmMeasure P Q hP hQ hPQ) =
      (P + Q) * ((lam : ℝ) ^ 2)⁻¹ ^ (j + 1) := by
  simp_rw [hrdmStep_def]
  rw [integral_hrdmStep_fn P Q hP hQ hPQ j (fun c ↦ (hrdmStepSign c * (lam : ℝ)⁻¹ ^ (j + 1)) ^ 2)]
  have hpow : ((lam : ℝ)⁻¹ ^ (j + 1)) ^ 2 = ((lam : ℝ) ^ 2)⁻¹ ^ (j + 1) := by
    rw [← pow_mul, mul_comm (j + 1) 2, pow_mul, inv_pow]
  simp only [hrdmStepSign_zero, hrdmStepSign_one, hrdmStepSign_two, smul_eq_mul, mul_pow, hpow]
  ring

private lemma integrable_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (n : ℕ) (hf : ∀ j < n, Integrable (f j) μ) :
    Integrable (fun ω ↦ ∑ j ∈ Finset.range n, f j ω) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (by omega)).add (hf n (by omega))

private lemma integral_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (n : ℕ) (hf : ∀ j < n, Integrable (f j) μ) :
    (∫ ω, ∑ j ∈ Finset.range n, f j ω ∂μ) = ∑ j ∈ Finset.range n, ∫ ω, f j ω ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range n fun j hj ↦ hf j (by omega)) (hf n (by omega)),
      ih fun j hj ↦ hf j (by omega)]

/-- **First moment (`App. B`, Eq. 552)**: for $\lambda \ge 2$,
$$\langle h \rangle = \frac{P - Q}{\lambda - 1}.$$ -/
theorem hrdmHeight_mean {lam : ℕ} (hlam : 2 ≤ lam) (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    (∫ x, x ∂hrdmHeightLaw lam P Q hP hQ hPQ) = (P - Q) / ((lam : ℝ) - 1) := by
  rw [hrdmHeightLaw_def, integral_map (hrdmHeight_measurable lam).aemeasurable (by fun_prop)]
  simp_rw [hrdmHeight_def]
  have hint : ∀ j : ℕ, Integrable (hrdmStep lam j) (hrdmMeasure P Q hP hQ hPQ) := fun j ↦
    Integrable.of_bound (hrdmStep_measurable lam j).aestronglyMeasurable ((lam : ℝ)⁻¹ ^ (j + 1))
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_hrdmStep_le lam j ω)
  have hsum_norm : Summable (fun j : ℕ ↦ ∫ ω, ‖hrdmStep lam j ω‖ ∂hrdmMeasure P Q hP hQ hPQ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (summable_inv_pow_succ hlam)
    calc
      ∫ ω, ‖hrdmStep lam j ω‖ ∂hrdmMeasure P Q hP hQ hPQ
        ≤ ∫ _, (lam : ℝ)⁻¹ ^ (j + 1) ∂hrdmMeasure P Q hP hQ hPQ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
            (ae_of_all _ fun ω ↦ by simp only [Real.norm_eq_abs, abs_hrdmStep_le])
      _ = (lam : ℝ)⁻¹ ^ (j + 1) := by simp
  rw [← integral_tsum_of_summable_integral_norm hint hsum_norm]
  simp_rw [integral_hrdmStep, tsum_mul_left, tsum_inv_pow_succ hlam]; ring

/-- **Variance (`App. B`, Eq. 553)**: for $\lambda \ge 2$,
$$\sigma_h^2 = \frac{(P + Q) - (P - Q)^2}{\lambda^2 - 1}.$$ -/
theorem hrdmHeight_variance {lam : ℕ} (hlam : 2 ≤ lam) (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    (∫ x, (x - (P - Q) / ((lam : ℝ) - 1)) ^ 2 ∂hrdmHeightLaw lam P Q hP hQ hPQ) =
      ((P + Q) - (P - Q) ^ 2) / ((lam : ℝ) ^ 2 - 1) := by
  let μ := hrdmMeasure P Q hP hQ hPQ
  let c : ℕ → ℝ := fun j ↦ (P - Q) * (lam : ℝ)⁻¹ ^ (j + 1)
  let Y : ℕ → (ℕ → Fin 3) → ℝ := fun j ω ↦ hrdmStep lam j ω - c j
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ (hrdmStep_measurable lam j).sub measurable_const
  have hY_bdd : ∀ j ω, |Y j ω| ≤ 2 * (lam : ℝ)⁻¹ ^ (j + 1) := by
    intro j ω
    have hinv_nn : 0 ≤ (lam : ℝ)⁻¹ ^ (j + 1) := by positivity
    have hc_le : |c j| ≤ (lam : ℝ)⁻¹ ^ (j + 1) := by
      dsimp [c]; rw [abs_mul, abs_of_nonneg hinv_nn]
      exact mul_le_of_le_one_left hinv_nn (abs_le.mpr ⟨by linarith, by linarith⟩)
    calc
      |Y j ω| ≤ |hrdmStep lam j ω| + |c j| := abs_sub _ _
      _ ≤ (lam : ℝ)⁻¹ ^ (j + 1) + (lam : ℝ)⁻¹ ^ (j + 1) :=
          add_le_add (abs_hrdmStep_le lam j ω) hc_le
      _ = 2 * (lam : ℝ)⁻¹ ^ (j + 1) := by ring
  have hY_mean : ∀ j, (∫ ω, Y j ω ∂μ) = 0 := fun j ↦ by
    dsimp [Y, μ]
    rw [integral_sub (Integrable.of_bound (hrdmStep_measurable lam j).aestronglyMeasurable _
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_hrdmStep_le lam j ω))
      (integrable_const _), integral_hrdmStep, integral_const]; simp [c]
  have hY_sq : ∀ j,
      (∫ ω, (Y j ω) ^ 2 ∂μ) = ((P + Q) - (P - Q) ^ 2) * ((lam : ℝ) ^ 2)⁻¹ ^ (j + 1) := by
    intro j
    have hint1 : Integrable (fun ω ↦ (hrdmStep lam j ω) ^ 2) μ :=
      Integrable.of_bound ((hrdmStep_measurable lam j).pow_const 2).aestronglyMeasurable
        (((lam : ℝ)⁻¹ ^ (j + 1)) ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_sq]; exact sq_le_sq_of_abs_le (abs_hrdmStep_le lam j ω))
    have hint2 : Integrable (fun ω ↦ 2 * c j * hrdmStep lam j ω) μ :=
      (Integrable.of_bound (hrdmStep_measurable lam j).aestronglyMeasurable _
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_hrdmStep_le lam j ω)).const_mul _
    have h12 : Integrable (fun ω ↦ (hrdmStep lam j ω) ^ 2 - 2 * c j * hrdmStep lam j ω) μ :=
      hint1.sub hint2
    have hrew_sq : (fun ω ↦ (Y j ω) ^ 2) =
        fun ω ↦ ((hrdmStep lam j ω) ^ 2 - 2 * c j * hrdmStep lam j ω) + c j ^ 2 := by
      ext ω; dsimp [Y]; ring
    rw [hrew_sq, integral_add h12 (integrable_const _), integral_sub hint1 hint2,
      integral_const_mul, integral_hrdmStep_sq, integral_hrdmStep, integral_const]
    have hcpow : (c j) ^ 2 = (P - Q) ^ 2 * ((lam : ℝ) ^ 2)⁻¹ ^ (j + 1) := by
      change ((P - Q) * (lam : ℝ)⁻¹ ^ (j + 1)) ^ 2 = _
      rw [mul_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul, inv_pow]
    have huniv : μ.real Set.univ = 1 := by simp [Measure.real]
    simp only [huniv, smul_eq_mul, hcpow]; ring
  have hY_indep : iIndepFun Y μ :=
    (hrdmStep_iIndepFun lam P Q hP hQ hPQ).comp (fun j x ↦ x - c j)
      (fun _ ↦ measurable_id.sub measurable_const)
  have hpart_sq : ∀ n : ℕ,
      (∫ ω, (∑ j ∈ Finset.range n, Y j ω) ^ 2 ∂μ) =
        ((P + Q) - (P - Q) ^ 2) * ∑ j ∈ Finset.range n, ((lam : ℝ) ^ 2)⁻¹ ^ (j + 1) := by
    intro n
    have hsq_exp : ∀ ω, (∑ j ∈ Finset.range n, Y j ω) ^ 2 =
        (∑ j ∈ Finset.range n, (Y j ω) ^ 2) +
          ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, if j = k then 0 else Y j ω * Y k ω := by
      intro ω; rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.sum_erase_add _ _ hj, add_comm, sq]
      congr 1; symm
      rw [← Finset.sum_erase_add (Finset.range n)
        (fun k ↦ if j = k then (0 : ℝ) else Y j ω * Y k ω) hj]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
      simp [hne]
    have hint_diag : ∀ j < n, Integrable (fun ω ↦ (Y j ω) ^ 2) μ := fun j _ ↦
      Integrable.of_bound ((hY_meas j).pow_const 2).aestronglyMeasurable
        ((2 * (lam : ℝ)⁻¹ ^ (j + 1)) ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_sq]; exact sq_le_sq_of_abs_le (hY_bdd j ω))
    have hint_off : ∀ j < n, ∀ k < n,
        Integrable (fun ω ↦ if j = k then 0 else Y j ω * Y k ω) μ := by
      intro j _ k _
      by_cases hjk : j = k
      · subst hjk; simp
      · simp only [hjk, ↓reduceIte]
        exact Integrable.of_bound ((hY_meas j).mul (hY_meas k)).aestronglyMeasurable
          ((2 * (lam : ℝ)⁻¹ ^ (j + 1)) * (2 * (lam : ℝ)⁻¹ ^ (k + 1)))
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hY_bdd j ω) (hY_bdd k ω) (abs_nonneg _) (by positivity))
    simp_rw [hsq_exp]
    rw [integral_add (integrable_sum_range n hint_diag)
      (integrable_sum_range n fun j hj ↦ integrable_sum_range n (hint_off j hj)),
      integral_sum_range n hint_diag,
      integral_sum_range n fun j hj ↦ integrable_sum_range n (hint_off j hj)]
    have hoff_zero :
        (∑ j ∈ Finset.range n, ∫ ω, ∑ k ∈ Finset.range n,
          (if j = k then (0 : ℝ) else Y j ω * Y k ω) ∂μ) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [integral_sum_range n (hint_off j (Finset.mem_range.mp hj))]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp
      · simp only [hjk, ↓reduceIte]
        rw [(hY_indep.indepFun hjk).integral_fun_mul_eq_mul_integral
          (hY_meas j).aestronglyMeasurable (hY_meas k).aestronglyMeasurable, hY_mean j, zero_mul]
    rw [hoff_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ hY_sq j
  rw [hrdmHeightLaw_def, integral_map (hrdmHeight_measurable lam).aemeasurable (by fun_prop)]
  have hlim_Y : ∀ ω, Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, Y j ω) ^ 2) atTop
      (𝓝 ((hrdmHeight lam ω - (P - Q) / ((lam : ℝ) - 1)) ^ 2)) := by
    intro ω
    have hsum_c : HasSum c ((P - Q) / ((lam : ℝ) - 1)) := by
      convert ((summable_inv_pow_succ hlam).mul_left (P - Q)).hasSum
      change _ = ∑' j : ℕ, (P - Q) * (lam : ℝ)⁻¹ ^ (j + 1)
      rw [tsum_mul_left, tsum_inv_pow_succ hlam]; ring
    have hsub := ((hrdmStep_summable hlam ω).hasSum.sub hsum_c).tendsto_sum_nat.pow 2
    simpa [Y, hrdmHeight_def] using hsub
  have hlhs : Tendsto (fun n : ℕ ↦ ∫ ω, (∑ j ∈ Finset.range n, Y j ω) ^ 2 ∂μ) atTop
      (𝓝 (∫ ω, (hrdmHeight lam ω - (P - Q) / ((lam : ℝ) - 1)) ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ (2 / ((lam : ℝ) - 1)) ^ 2)
      (fun n ↦ ((Finset.measurable_fun_sum _ fun j _ ↦ hY_meas j).pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ hlim_Y)
    rw [Real.norm_eq_abs, abs_sq]
    have hpos : (0 : ℝ) < (lam : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < lam))
    have hsum_bdd : |∑ j ∈ Finset.range n, Y j ω| ≤ 2 / ((lam : ℝ) - 1) := by
      calc
        |∑ j ∈ Finset.range n, Y j ω|
          ≤ ∑ j ∈ Finset.range n, |Y j ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range n, 2 * (lam : ℝ)⁻¹ ^ (j + 1) :=
            Finset.sum_le_sum fun j _ ↦ hY_bdd j ω
        _ ≤ ∑' j : ℕ, 2 * (lam : ℝ)⁻¹ ^ (j + 1) :=
            ((summable_inv_pow_succ hlam).mul_left 2).sum_le_tsum _ (fun _ _ ↦ by positivity)
        _ = 2 / ((lam : ℝ) - 1) := by rw [tsum_mul_left, tsum_inv_pow_succ hlam]; ring
    exact sq_le_sq_of_abs_le hsum_bdd
  have hlam2 : 2 ≤ lam ^ 2 := by nlinarith
  have hcast : ((lam ^ 2 : ℕ) : ℝ) = (lam : ℝ) ^ 2 := Nat.cast_pow lam 2
  have hhas : HasSum (fun j : ℕ ↦ ((lam : ℝ) ^ 2)⁻¹ ^ (j + 1)) (1 / ((lam : ℝ) ^ 2 - 1)) := by
    have hts := tsum_inv_pow_succ hlam2; rw [hcast] at hts
    have hs : Summable (fun j : ℕ ↦ ((lam : ℝ) ^ 2)⁻¹ ^ (j + 1)) := by
      simpa [hcast] using summable_inv_pow_succ hlam2
    exact hts ▸ hs.hasSum
  have hrhs : Tendsto
      (fun n : ℕ ↦ ((P + Q) - (P - Q) ^ 2) * ∑ j ∈ Finset.range n, ((lam : ℝ) ^ 2)⁻¹ ^ (j + 1))
      atTop (𝓝 (((P + Q) - (P - Q) ^ 2) / ((lam : ℝ) ^ 2 - 1))) := by
    simpa [div_eq_mul_inv] using hhas.tendsto_sum_nat.const_mul ((P + Q) - (P - Q) ^ 2)
  simp_rw [hpart_sq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- For $\lambda = 3$, $P = Q = 1/2$, the mean height vanishes: $\langle h \rangle = 0$. -/
theorem hrdmHeight_mean_half_half :
    (∫ x, x ∂hrdmHeightLaw 3 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)) = 0 := by
  rw [hrdmHeight_mean (by omega)]; norm_num

/-- For $\lambda = 3$, $P = Q = 1/2$, the height variance equals $\sigma_h^2 = 1/8$. -/
theorem hrdmHeight_variance_half_half :
    (∫ x, (x - 0) ^ 2 ∂hrdmHeightLaw 3 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)) =
      1 / 8 := by
  have h := hrdmHeight_variance (by omega : 2 ≤ 3) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢; exact h

/-- For $\lambda = 3$, $P = 1/3$, $Q = 1/4$, the mean height equals $\langle h \rangle = 1/24$. -/
theorem hrdmHeight_mean_third_quarter :
    (∫ x, x ∂hrdmHeightLaw 3 (1 / 3) (1 / 4) (by norm_num) (by norm_num) (by norm_num)) =
      1 / 24 := by
  rw [hrdmHeight_mean (by omega)]; norm_num

/-- For $\lambda = 3$, $P = 1/3$, $Q = 1/4$, the height variance equals
$\sigma_h^2 = 83/1152$. -/
theorem hrdmHeight_variance_third_quarter :
    (∫ x, (x - 1 / 24) ^ 2 ∂hrdmHeightLaw 3 (1 / 3) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num)) = 83 / 1152 := by
  have h := hrdmHeight_variance (by omega : 2 ≤ 3) (1 / 3) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢; exact h

end Papers.arxiv_2202_05125
