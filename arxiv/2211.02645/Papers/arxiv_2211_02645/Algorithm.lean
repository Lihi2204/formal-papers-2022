module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baiwei Guo, Yuning Jiang, Maryam Kamgarpour, and Giancarlo Ferrari-Trecate, "Safe Zeroth-Order
Convex Optimization Using Quadratic Local Approximations", arXiv:2211.02645,
https://arxiv.org/abs/2211.02645. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.TrustRegion.ClusterSet
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2211_02645.SafeSet

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Safe Zeroth-Order Sequential QCQP Algorithm and Termination Complexity (`arXiv:2211.02645`)

Iteration-dependent finite-difference step sizes, quadratic local safe sets, strongly convex
proximal QCQP subproblems and unique minimizer attainment, infinite and finite-threshold SZO-QQ
iterates, all-step strict-feasibility invariants, objective monotonicity and cluster-point value
convergence, Ostrowski connectedness of the cluster-point set, and finite-termination iteration
complexity from Baiwei Guo, Yuning Jiang, Maryam Kamgarpour, and Giancarlo Ferrari-Trecate,
*Safe Zeroth-Order Convex Optimization Using Quadratic Local Approximations*
(`main.tex`, Sections III-B, IV-A, IV-B, and Appendix A).

## Main declarations

* `Papers.arxiv_2211_02645.szoIterStep`, `Papers.arxiv_2211_02645.szoIterStep_zero`,
  `Papers.arxiv_2211_02645.szoIterStep_of_pos`,
  `Papers.arxiv_2211_02645.szoIterStep_le_szoBaseStep`,
  `Papers.arxiv_2211_02645.szoIterStep_le_one_div`,
  `Papers.arxiv_2211_02645.szoIterStep_pos`, `Papers.arxiv_2211_02645.tendsto_szoIterStep_zero`:
  iteration-$k$ finite-difference step size $\nu_0^* = 2 l_0^* / \sqrt{d}$ and
  $\nu_k^* = \min(2 l_k^* / \sqrt{d}, 1 / k)$ for $k \ge 1$, positivity at strictly feasible points,
  and convergence $\nu_k^* \to 0$ as $k \to \infty$.
* `Papers.arxiv_2211_02645.szoIterSafeSet`, `Papers.arxiv_2211_02645.mem_szoIterSafeSet_iff`,
  `Papers.arxiv_2211_02645.self_mem_szoIterSafeSet`,
  `Papers.arxiv_2211_02645.isClosed_szoIterSafeSet`,
  `Papers.arxiv_2211_02645.convex_szoIterSafeSet`,
  `Papers.arxiv_2211_02645.isCompact_szoIterSafeSet`,
  `Papers.arxiv_2211_02645.szoIterSafeSet_subset_szoFeasibleSet`,
  `Papers.arxiv_2211_02645.isStrictlyFeasible_of_mem_szoIterSafeSet`:
  iteration-$k$ local quadratic safe set $\mathcal{S}(x_k)$, geometry, feasibility, and preservation
  of strict feasibility under $M_i > M_{i,\mathrm{inf}}$.
* `Papers.arxiv_2211_02645.szoSubproblemObj`,
  `Papers.arxiv_2211_02645.strongConvexOn_szoSubproblemObj`,
  `Papers.arxiv_2211_02645.strictConvexOn_szoSubproblemObj`,
  `Papers.arxiv_2211_02645.existsUnique_mem_and_isMinOn_szoSubproblemObj_of_isClosed_convex`,
  `Papers.arxiv_2211_02645.existsUnique_mem_and_isMinOn_szoSubproblemObj`:
  proximal QCQP subproblem objective $x \mapsto f_0(x) + \mu \|x - x_k\|^2$, $(2\mu)$-strong
  convexity, coercivity on closed convex domains, and unique minimizer attainment.
* `Papers.arxiv_2211_02645.szoNextPoint`,
  `Papers.arxiv_2211_02645.szoNextPoint_mem_and_isMinOn`,
  `Papers.arxiv_2211_02645.eq_szoNextPoint_of_mem_and_isMinOn`,
  `Papers.arxiv_2211_02645.szoSeq`,
  `Papers.arxiv_2211_02645.szoStoppingSet`, `Papers.arxiv_2211_02645.szoStoppingIter`,
  `Papers.arxiv_2211_02645.szoOutput`:
  canonical proximal QCQP step operator, infinite iterate sequence $\{x_k\}_{k \ge 0}$, stopping
  index $K := \inf \{k : \|x_{k+1} - x_k\| \le \xi\}$, and terminated output $\tilde{x} = x_{K+1}$.
* `Papers.arxiv_2211_02645.isStrictlyFeasible_szoSeq`,
  `Papers.arxiv_2211_02645.szoSeq_mem_szoFeasibleSet`,
  `Papers.arxiv_2211_02645.szoSeq_succ_mem_and_isMinOn`,
  `Papers.arxiv_2211_02645.obj_szoSeq_succ_add_mul_norm_sq_le`,
  `Papers.arxiv_2211_02645.tendsto_szoIterStep_szoSeq_zero`,
  `Papers.arxiv_2211_02645.tendsto_forwardFDGrad_szoIterStep`:
  all-step strict feasibility, proximal sufficient decrease
  $f_0(x_{k+1}) + \mu \|x_{k+1} - x_k\|^2 \le f_0(x_k)$, vanishing finite-difference step sizes, and
  subsequence finite-difference gradient consistency.
* `Papers.arxiv_2211_02645.antitone_obj_szoSeq`,
  `Papers.arxiv_2211_02645.szoSeq_mem_szoSublevelSet`,
  `Papers.arxiv_2211_02645.mapClusterPt_szoSeq_succ_iff`,
  `Papers.arxiv_2211_02645.nonempty_clusterSet_szoSeq`,
  `Papers.arxiv_2211_02645.exists_mapClusterPt_szoSeq`,
  `Papers.arxiv_2211_02645.isCompact_clusterSet_szoSeq`,
  `Papers.arxiv_2211_02645.isConnected_clusterSet_szoSeq`,
  `Papers.arxiv_2211_02645.bddBelow_range_obj_szoSeq`,
  `Papers.arxiv_2211_02645.tendsto_obj_szoSeq_of_mapClusterPt`,
  `Papers.arxiv_2211_02645.szoSeq_convergence_properties`:
  monotonicity of $\{f_0(x_k)\}$, compact sublevel confinement, nonemptiness, compactness, and
  Ostrowski connectedness of the cluster-point set, and convergence
  $f_0(x_k) \to f_0(x_c) \ge \inf_\Omega f_0$ for every accumulation point $x_c$.
* `Papers.arxiv_2211_02645.mul_sum_norm_szoSeq_sub_sq_le`,
  `Papers.arxiv_2211_02645.summable_norm_szoSeq_sub_sq`,
  `Papers.arxiv_2211_02645.tendsto_norm_szoSeq_sub_zero`,
  `Papers.arxiv_2211_02645.nonempty_szoStoppingSet`,
  `Papers.arxiv_2211_02645.szoStoppingIter_mem_szoStoppingSet`,
  `Papers.arxiv_2211_02645.isStrictlyFeasible_szoOutput`,
  `Papers.arxiv_2211_02645.lt_norm_sub_of_lt_szoStoppingIter`,
  `Papers.arxiv_2211_02645.szoStoppingIter_le`,
  `Papers.arxiv_2211_02645.not_sum_norm_szoSeq_sub_sq_le_without_reg_witness`:
  $\mu$-scaled telescoping square-increment bound, square-summability and vanishing step norms,
  finite-time stopping guarantee, strict feasibility of $\tilde{x}$, worst-case iteration bound
  $K \le (f_0(x_0) - \inf_{x \in \Omega} f_0(x)) / (\mu \xi^2)$, and a concrete sharpness witness
  for the factor $\mu$ in the telescoping bound.

## Source correspondence

From `main.tex`:

* , , ,
  (lines 245–288): `Papers.arxiv_2211_02645.szoIterStep`,
  `Papers.arxiv_2211_02645.szoIterSafeSet`,
  `Papers.arxiv_2211_02645.szoSubproblemObj`,
  `Papers.arxiv_2211_02645.existsUnique_mem_and_isMinOn_szoSubproblemObj`,
  `Papers.arxiv_2211_02645.szoNextPoint`,
  `Papers.arxiv_2211_02645.szoSeq`, `Papers.arxiv_2211_02645.szoStoppingSet`,
  `Papers.arxiv_2211_02645.szoStoppingIter`,
  `Papers.arxiv_2211_02645.szoOutput`, `Papers.arxiv_2211_02645.isStrictlyFeasible_szoSeq`,
  `Papers.arxiv_2211_02645.szoSeq_mem_szoFeasibleSet`,
  `Papers.arxiv_2211_02645.tendsto_szoIterStep_szoSeq_zero`.
*  and Footnote 1 (lines 296–308) and Appendix A
   (lines 419–434):
  `Papers.arxiv_2211_02645.obj_szoSeq_succ_add_mul_norm_sq_le`,
  `Papers.arxiv_2211_02645.antitone_obj_szoSeq`,
  `Papers.arxiv_2211_02645.szoSeq_mem_szoSublevelSet`,
  `Papers.arxiv_2211_02645.mapClusterPt_szoSeq_succ_iff`,
  `Papers.arxiv_2211_02645.nonempty_clusterSet_szoSeq`,
  `Papers.arxiv_2211_02645.exists_mapClusterPt_szoSeq`,
  `Papers.arxiv_2211_02645.bddBelow_range_obj_szoSeq`,
  `Papers.arxiv_2211_02645.tendsto_obj_szoSeq_of_mapClusterPt`,
  `Papers.arxiv_2211_02645.obj_mapClusterPt_le_obj_szoSeq`,
  `Papers.arxiv_2211_02645.szoSeq_convergence_properties`.
* , ,
  (lines 346–370): `Papers.arxiv_2211_02645.mul_sum_norm_szoSeq_sub_sq_le`,
  `Papers.arxiv_2211_02645.summable_norm_szoSeq_sub_sq`,
  `Papers.arxiv_2211_02645.tendsto_norm_szoSeq_sub_zero`,
  `Papers.arxiv_2211_02645.nonempty_szoStoppingSet`,
  `Papers.arxiv_2211_02645.szoStoppingIter_mem_szoStoppingSet`,
  `Papers.arxiv_2211_02645.isStrictlyFeasible_szoOutput`,
  `Papers.arxiv_2211_02645.lt_norm_sub_of_lt_szoStoppingIter`,
  `Papers.arxiv_2211_02645.szoStoppingIter_le`.

## Formalization Notes

* **Equation (7) initial index ( line 257 and
  line 272)**: Algorithm 1 initializes at $k = 0$, where the expression $1 / k$ in
  $\nu_k^* = \min\{2 l_k^* / \sqrt{d}, 1 / k\}$ is undefined.
  `Papers.arxiv_2211_02645.szoIterStep` sets
  $\nu_0^* = 2 l_0^* / \sqrt{d}$ at $k = 0$ (matching the local safe-set construction at $x_0$) and
  $\nu_k^* = \min\{2 l_k^* / \sqrt{d}, 1 / k\}$ for all $k \ge 1$, preserving $0 < \nu_k^* \le
  2 l_k^* / \sqrt{d}$ for every $k \ge 0$ and $\nu_k^* \to 0$ as $k \to \infty$.
* **Equation (11) missing penalty factor $\mu$ (, line 365)**:
  the telescoping step writes $f_0(x_0) - f_0(x_k) \ge \sum_{i=0}^{k-1} \|x_i - x_{i+1}\|^2$,
  omitting the regularization factor $\mu$ from $f_0(x_k) - f_0(x_{k+1}) \ge \mu
  \|x_k - x_{k+1}\|^2$ (line 360) that is subsequently restored in $f_0(x_0) - f_0(x_K) \ge K \mu
  \xi^2$ (line 368). For $0 < \mu < 1$, the unscaled inequality can fail under all standing
  assumptions (`Papers.arxiv_2211_02645.not_sum_norm_szoSeq_sub_sq_le_without_reg_witness`),
  whereas the
  $\mu$-scaled bound $\mu \sum_{i=0}^{k-1} \|x_{i+1} - x_i\|^2 \le f_0(x_0) - f_0(x_k) \le
  f_0(x_0) - \inf_{x \in \Omega} f_0(x)$ holds unconditionally
  (`Papers.arxiv_2211_02645.mul_sum_norm_szoSeq_sub_sq_le`).
* **Termination complexity hypotheses (, line 352)**:
  lists Assumptions 1–4 in the statement, whereas the proof (lines 360–369) uses only convexity of
  $f_0$, Assumptions 1–3, $M_i > M_{i,\mathrm{inf}}$, and $\mu > 0$.
  `Papers.arxiv_2211_02645.szoStoppingIter_le` establishes the complexity bound without requiring
  `Papers.arxiv_2211_02645.HasNonzeroActiveGradients`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2211_02645

open Optimization PaperLib.Optimization.FirstOrder

/-! ### 1. Step-size schedule, local safe set, proximal QCQP subproblem, and SZO-QQ iterates -/

section StepAndSafeSet

variable {d m : ℕ} [NeZero m]

/-- Iteration-$k$ finite-difference step size for SZO-QQ: at $k = 0$, the base safe step
$\nu_0^* := 2 l^*(x_0) / \sqrt{d}$; for $k \ge 1$,
$\nu_k^* := \min(2 l^*(x_k) / \sqrt{d}, 1 / k)$. Setting $\nu_0^* = 2 l^*(x_0) / \sqrt{d}$ avoids
division by zero in $1 / k$ at initialization $k = 0$ while matching
$\min(2 l_k^* / \sqrt{d}, 1 / k)$ identically for all $k \ge 1$, preserving
$0 < \nu_k^* \le 2 l_k^* / \sqrt{d}$ for every $k \ge 0$ and $\nu_k^* \to 0$ as $k \to \infty$. -/
def szoIterStep (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L_max : ℝ) (k : ℕ)
    (x_k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if k = 0 then szoBaseStep d f L_max x_k
  else min (szoBaseStep d f L_max x_k) (1 / (k : ℝ))

theorem szoIterStep_def (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L_max : ℝ) (k : ℕ)
    (x_k : EuclideanSpace ℝ (Fin d)) :
    szoIterStep f L_max k x_k =
      if k = 0 then szoBaseStep d f L_max x_k
      else min (szoBaseStep d f L_max x_k) (1 / (k : ℝ)) := rfl

@[simp, grind =] theorem szoIterStep_zero (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L_max : ℝ)
    (x_k : EuclideanSpace ℝ (Fin d)) :
    szoIterStep f L_max 0 x_k = szoBaseStep d f L_max x_k := by
  simp [szoIterStep_def]

@[simp, grind =] theorem szoIterStep_succ (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L_max : ℝ)
    (k : ℕ) (x_k : EuclideanSpace ℝ (Fin d)) :
    szoIterStep f L_max (k + 1) x_k =
      min (szoBaseStep d f L_max x_k) (1 / ((k + 1 : ℕ) : ℝ)) := by
  simp [szoIterStep_def]

/-- For every $k > 0$, `szoIterStep` equals $\min(2 l^*(x_k) / \sqrt{d}, 1 / k)$. -/
theorem szoIterStep_of_pos (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L_max : ℝ) {k : ℕ}
    (hk : 0 < k) (x_k : EuclideanSpace ℝ (Fin d)) :
    szoIterStep f L_max k x_k = min (szoBaseStep d f L_max x_k) (1 / (k : ℝ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp

@[simp, grind =] theorem szoIterStep_zero_lip (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ)
    (x_k : EuclideanSpace ℝ (Fin d)) :
    szoIterStep f 0 k x_k = 0 := by
  rcases k with _ | k
  · simp
  · rw [szoIterStep_succ, szoBaseStep_zero_lip]
    exact min_eq_left (by positivity)

@[simp, grind =] theorem szoIterStep_zero_dim (f : Fin m → EuclideanSpace ℝ (Fin 0) → ℝ)
    (L_max : ℝ) (k : ℕ) (x_k : EuclideanSpace ℝ (Fin 0)) :
    szoIterStep f L_max k x_k = 0 := by
  rcases k with _ | k
  · simp
  · rw [szoIterStep_succ, szoBaseStep_zero_dim]
    exact min_eq_left (by positivity)

/-- At every iteration $k \in \mathbb{N}$, `szoIterStep f L_max k x_k ≤ szoBaseStep d f L_max x_k`.
-/
theorem szoIterStep_le_szoBaseStep (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L_max : ℝ) (k : ℕ)
    (x_k : EuclideanSpace ℝ (Fin d)) :
    szoIterStep f L_max k x_k ≤ szoBaseStep d f L_max x_k := by
  rcases k with _ | k
  · simp
  · rw [szoIterStep_succ]
    exact min_le_left _ _

/-- For every $k > 0$, `szoIterStep f L_max k x_k ≤ 1 / k`. -/
theorem szoIterStep_le_one_div (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L_max : ℝ) {k : ℕ}
    (hk : 0 < k) (x_k : EuclideanSpace ℝ (Fin d)) :
    szoIterStep f L_max k x_k ≤ 1 / (k : ℝ) := by
  rw [szoIterStep_of_pos f L_max hk x_k]
  exact min_le_right _ _

/-- Nonnegativity of `szoIterStep` whenever $x_k \in \Omega$ and $0 \le L_{\max}$. -/
theorem szoIterStep_nonneg {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_max : ℝ} (k : ℕ)
    {x_k : EuclideanSpace ℝ (Fin d)} (hx_k : x_k ∈ szoFeasibleSet f) (hL : 0 ≤ L_max) :
    0 ≤ szoIterStep f L_max k x_k := by
  rcases k with _ | k
  · exact szoBaseStep_nonneg hx_k hL
  · rw [szoIterStep_succ]
    exact le_min (szoBaseStep_nonneg hx_k hL) (by positivity)

/-- Strict positivity of `szoIterStep` in positive dimension at strictly feasible $x_k$ when
$0 < L_{\max}$. -/
theorem szoIterStep_pos [NeZero d] {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_max : ℝ} (k : ℕ)
    {x_k : EuclideanSpace ℝ (Fin d)} (hx_k : IsStrictlyFeasible f x_k) (hL : 0 < L_max) :
    0 < szoIterStep f L_max k x_k := by
  rcases k with _ | k
  · exact szoBaseStep_pos hx_k hL
  · rw [szoIterStep_succ]
    exact lt_min (szoBaseStep_pos hx_k hL) (by positivity)

/-- Whenever `0 ≤ szoBaseStep d f L_max (x k)` holds eventually along $k \to \infty$, the step-size
sequence `k ↦ szoIterStep f L_max k (x k)` converges to $0$. -/
theorem tendsto_szoIterStep_zero {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_max : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hbase : ∀ᶠ k in atTop, 0 ≤ szoBaseStep d f L_max (x k)) :
    Tendsto (fun k ↦ szoIterStep f L_max k (x k)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ hinv
  · filter_upwards [hbase, eventually_gt_atTop 0] with k hk_nn hk_pos
    rw [szoIterStep_of_pos f L_max hk_pos]
    exact le_min hk_nn (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with k hk_pos
    exact szoIterStep_le_one_div f L_max hk_pos (x k)

/-- Iteration-$k$ quadratic local safe set $\mathcal{S}(x_k) := \mathcal{S}(x_k; \nu_k^*)$ built
with step size $\nu_k^* = \mathrm{szoIterStep}(f, L_{\max}, k, x_k)$. -/
def szoIterSafeSet (L M : Fin m → ℝ) (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ)
    (x_k : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  szoSafeSetWithStep (szoIterStep f (maxLipConst L) k x_k) M f x_k

theorem szoIterSafeSet_def (L M : Fin m → ℝ) (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ)
    (x_k : EuclideanSpace ℝ (Fin d)) :
    szoIterSafeSet L M f k x_k =
      szoSafeSetWithStep (szoIterStep f (maxLipConst L) k x_k) M f x_k := rfl

/-- At initial iteration $k = 0$, `szoIterSafeSet` coincides with `szoBaseSafeSet`. -/
theorem szoIterSafeSet_zero (L M : Fin m → ℝ) (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    szoIterSafeSet L M f 0 x₀ = szoBaseSafeSet L M f x₀ := by
  rw [szoIterSafeSet_def, szoIterStep_zero, szoBaseSafeSet_def]

@[simp, grind =] theorem mem_szoIterSafeSet_iff {L M : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {k : ℕ} {x_k x : EuclideanSpace ℝ (Fin d)} :
    x ∈ szoIterSafeSet L M f k x_k ↔
      ∀ i, szoQuadApprox (szoIterStep f (maxLipConst L) k x_k) (M i) (f i) x_k x ≤ 0 :=
  mem_szoSafeSetWithStep_iff

/-- Every feasible center $x_k \in \Omega$ belongs to `szoIterSafeSet L M f k x_k`. -/
theorem self_mem_szoIterSafeSet {L M : Fin m → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (k : ℕ) {x_k : EuclideanSpace ℝ (Fin d)} (hx_k : x_k ∈ szoFeasibleSet f) :
    x_k ∈ szoIterSafeSet L M f k x_k :=
  self_mem_szoSafeSetWithStep hx_k

/-- Every strictly feasible center $x_k$ belongs to `szoIterSafeSet L M f k x_k`. -/
theorem IsStrictlyFeasible.self_mem_szoIterSafeSet {L M : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (k : ℕ) {x_k : EuclideanSpace ℝ (Fin d)}
    (hx_k : IsStrictlyFeasible f x_k) : x_k ∈ szoIterSafeSet L M f k x_k :=
  Papers.arxiv_2211_02645.self_mem_szoIterSafeSet k hx_k.mem_szoFeasibleSet

/-- Nonemptiness of `szoIterSafeSet L M f k x_k` for any feasible center $x_k \in \Omega$. -/
theorem nonempty_szoIterSafeSet {L M : Fin m → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (k : ℕ) {x_k : EuclideanSpace ℝ (Fin d)} (hx_k : x_k ∈ szoFeasibleSet f) :
    (szoIterSafeSet L M f k x_k).Nonempty :=
  ⟨x_k, self_mem_szoIterSafeSet k hx_k⟩

/-- Closedness of `szoIterSafeSet L M f k x_k`. -/
theorem isClosed_szoIterSafeSet (L M : Fin m → ℝ) (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (x_k : EuclideanSpace ℝ (Fin d)) :
    IsClosed (szoIterSafeSet L M f k x_k) :=
  isClosed_szoSafeSetWithStep _ M f x_k

/-- Convexity of `szoIterSafeSet L M f k x_k` whenever $0 \le M_i$ for every $i$. -/
theorem convex_szoIterSafeSet (L : Fin m → ℝ) {M : Fin m → ℝ} (hM : ∀ i, 0 ≤ M i)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) (x_k : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (szoIterSafeSet L M f k x_k) :=
  convex_szoSafeSetWithStep _ hM f x_k

/-- Compactness of `szoIterSafeSet L M f k x_k` whenever at least one smoothness parameter satisfies
$0 < M_i$ (in particular whenever $0 < M_i$ for all $i$). -/
theorem isCompact_szoIterSafeSet (L : Fin m → ℝ) {M : Fin m → ℝ} (hM : ∃ i, 0 < M i)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) (x_k : EuclideanSpace ℝ (Fin d)) :
    IsCompact (szoIterSafeSet L M f k x_k) :=
  isCompact_szoSafeSetWithStep _ hM f x_k

/-- Compactness of `szoIterSafeSet L M f k x_k` when $0 < M_i$ for every constraint $i$. -/
theorem isCompact_szoIterSafeSet_of_forall_pos (L : Fin m → ℝ) {M : Fin m → ℝ} (hM : ∀ i, 0 < M i)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) (x_k : EuclideanSpace ℝ (Fin d)) :
    IsCompact (szoIterSafeSet L M f k x_k) :=
  isCompact_szoIterSafeSet L ⟨0, hM 0⟩ f k x_k

/-- Feasibility $\mathcal{S}(x_k) \subseteq \Omega$ in positive dimension under
`HasSmoothnessBounds` and strict feasibility of $x_k$. -/
theorem szoIterSafeSet_subset_szoFeasibleSet [NeZero d]
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ} (k : ℕ) {x_k : EuclideanSpace ℝ (Fin d)}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx_k : IsStrictlyFeasible f x_k) :
    szoIterSafeSet L M f k x_k ⊆ szoFeasibleSet f := by
  rcases h.maxLipConst_nonneg.eq_or_lt with hL0 | hLpos
  · exact fun x _ ↦
      (isStrictlyFeasible_univ_of_maxLipConst_eq_zero h hx_k hL0.symm x).mem_szoFeasibleSet
  · exact szoSafeSetWithStep_subset_szoFeasibleSet h hx_k (szoIterStep_pos k hx_k hLpos)
      (szoIterStep_le_szoBaseStep f (maxLipConst L) k x_k)

/-- Preservation of strict feasibility across `szoIterSafeSet L M f k x_k` under
`HasSmoothnessBounds`, strict feasibility of $x_k$, and $M_{i,\mathrm{inf}} < M_i$ for all $i$. -/
theorem isStrictlyFeasible_of_mem_szoIterSafeSet [NeZero d]
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ} {k : ℕ}
    {x_k x : EuclideanSpace ℝ (Fin d)} (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx_k : IsStrictlyFeasible f x_k) (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i)
    (hx : x ∈ szoIterSafeSet L M f k x_k) : IsStrictlyFeasible f x := by
  rcases h.maxLipConst_nonneg.eq_or_lt with hL0 | hLpos
  · exact isStrictlyFeasible_univ_of_maxLipConst_eq_zero h hx_k hL0.symm x
  · exact isStrictlyFeasible_of_mem_szoSafeSetWithStep h hx_k hM
      (szoIterStep_pos k hx_k hLpos) (szoIterStep_le_szoBaseStep f (maxLipConst L) k x_k) hx

end StepAndSafeSet

section SubproblemAndIterates

variable {d m : ℕ}

/-- Proximal QCQP subproblem objective $x \mapsto f_0(x) + \mu \|x - x_k\|^2$ centered at $x_k$. -/
def szoSubproblemObj (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (x_k x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f₀ x + μ * ‖x - x_k‖ ^ 2

theorem szoSubproblemObj_def (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (x_k x : EuclideanSpace ℝ (Fin d)) :
    szoSubproblemObj f₀ μ x_k x = f₀ x + μ * ‖x - x_k‖ ^ 2 := rfl

@[simp, grind =] theorem szoSubproblemObj_self (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (x_k : EuclideanSpace ℝ (Fin d)) :
    szoSubproblemObj f₀ μ x_k x_k = f₀ x_k := by
  simp [szoSubproblemObj_def]

@[simp, grind =] theorem szoSubproblemObj_zero_reg (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_k x : EuclideanSpace ℝ (Fin d)) :
    szoSubproblemObj f₀ 0 x_k x = f₀ x := by
  simp [szoSubproblemObj_def]

/-- Continuity of `szoSubproblemObj f₀ μ x_k` whenever $f_0$ is continuous. -/
theorem continuous_szoSubproblemObj {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₀ : Continuous f₀)
    (μ : ℝ) (x_k : EuclideanSpace ℝ (Fin d)) :
    Continuous (szoSubproblemObj f₀ μ x_k) := by
  change Continuous fun x ↦ f₀ x + μ * ‖x - x_k‖ ^ 2
  exact hf₀.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))

/-- For any convex objective $f_0$ on $\mathbb{R}^d$ and any $\mu \in \mathbb{R}$,
`szoSubproblemObj f₀ μ x_k` is $(2\mu)$-strongly convex on $\mathbb{R}^d$. -/
theorem strongConvexOn_szoSubproblemObj {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (μ : ℝ) (x_k : EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn Set.univ (2 * μ) (szoSubproblemObj f₀ μ x_k) := by
  rw [strongConvexOn_iff_convex]
  have haff : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin d) ↦ μ * (‖x_k‖ ^ 2 - 2 * ⟪x, x_k⟫)) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    dsimp only
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp only [smul_eq_mul]
    have hc : (a + b) * (μ * ‖x_k‖ ^ 2) = μ * ‖x_k‖ ^ 2 := by rw [hab, one_mul]
    linarith
  convert hf₀.add haff using 1
  ext x
  rw [Pi.add_apply, szoSubproblemObj_def, norm_sub_sq_real]
  ring

/-- Convexity of `szoSubproblemObj f₀ μ x_k` on $\mathbb{R}^d$ when $f_0$ is convex and
$0 \le \mu$. -/
theorem convexOn_szoSubproblemObj {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀ : ConvexOn ℝ Set.univ f₀) {μ : ℝ} (hμ : 0 ≤ μ) (x_k : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (szoSubproblemObj f₀ μ x_k) :=
  strongConvexOn_zero.mp
    ((strongConvexOn_szoSubproblemObj hf₀ μ x_k).mono (mul_nonneg zero_le_two hμ))

/-- Strict convexity of `szoSubproblemObj f₀ μ x_k` on $\mathbb{R}^d$ when $f_0$ is convex and
$0 < \mu$. -/
theorem strictConvexOn_szoSubproblemObj {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀ : ConvexOn ℝ Set.univ f₀) {μ : ℝ} (hμ : 0 < μ) (x_k : EuclideanSpace ℝ (Fin d)) :
    StrictConvexOn ℝ Set.univ (szoSubproblemObj f₀ μ x_k) :=
  (strongConvexOn_szoSubproblemObj hf₀ μ x_k).strictConvexOn (mul_pos two_pos hμ)

/-- **Existence and uniqueness of the proximal subproblem minimizer on any nonempty closed convex
domain:** if $f_0 : \mathbb{R}^d \to \mathbb{R}$ is convex and $0 < \mu$, then for every nonempty
closed convex set $S \subseteq \mathbb{R}^d$ (even if $S$ is unbounded), there exists a unique
$x_{\mathrm{next}} \in S$ minimizing `szoSubproblemObj f₀ μ x_k` over $S$. -/
theorem existsUnique_mem_and_isMinOn_szoSubproblemObj_of_isClosed_convex
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (hμ : 0 < μ) (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) (x_k : EuclideanSpace ℝ (Fin d)) :
    ∃! xNext, xNext ∈ S ∧ IsMinOn (szoSubproblemObj f₀ μ x_k) S xNext := by
  obtain ⟨y₀, hy₀⟩ := hS_ne
  have hf₀_cont : Continuous f₀ := continuousOn_univ.mp (hf₀.continuousOn isOpen_univ)
  have hobj_cont := continuous_szoSubproblemObj hf₀_cont μ x_k
  have hsc := strongConvexOn_szoSubproblemObj hf₀ μ x_k
  let sublvl : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | szoSubproblemObj f₀ μ x_k x ≤ szoSubproblemObj f₀ μ x_k y₀}
  have hsub_comp : IsCompact sublvl :=
    isCompact_sublevel_of_strongConvexOn (mul_pos two_pos hμ) hsc (szoSubproblemObj f₀ μ x_k y₀)
  have hK_comp : IsCompact (S ∩ sublvl) :=
    hsub_comp.of_isClosed_subset (hS_closed.inter hsub_comp.isClosed) inter_subset_right
  have hy₀_sub : y₀ ∈ sublvl :=
    show szoSubproblemObj f₀ μ x_k y₀ ≤ szoSubproblemObj f₀ μ x_k y₀ from le_rfl
  have hK_ne : (S ∩ sublvl).Nonempty := ⟨y₀, hy₀, hy₀_sub⟩
  obtain ⟨xNext, ⟨hxNext_S, _⟩, hxNext_minK⟩ := hK_comp.exists_isMinOn hK_ne hobj_cont.continuousOn
  have hxNext_min : IsMinOn (szoSubproblemObj f₀ μ x_k) S xNext := by
    rw [isMinOn_iff]
    intro y hy
    by_cases hysub : szoSubproblemObj f₀ μ x_k y ≤ szoSubproblemObj f₀ μ x_k y₀
    · exact hxNext_minK ⟨hy, hysub⟩
    · exact (hxNext_minK ⟨hy₀, hy₀_sub⟩).trans (lt_of_not_ge hysub).le
  refine ⟨xNext, ⟨hxNext_S, hxNext_min⟩, fun y ⟨hy_S, hy_min⟩ ↦ ?_⟩
  by_contra hne
  have hmid_S : (1 / 2 : ℝ) • xNext + (1 / 2 : ℝ) • y ∈ S :=
    hS_conv hxNext_S hy_S (by norm_num) (by norm_num) (by norm_num)
  have hstrict := (strictConvexOn_szoSubproblemObj hf₀ hμ x_k).2 (mem_univ xNext) (mem_univ y)
    (Ne.symm hne) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid_ge : szoSubproblemObj f₀ μ x_k xNext ≤
      szoSubproblemObj f₀ μ x_k ((1 / 2 : ℝ) • xNext + (1 / 2 : ℝ) • y) := hxNext_min hmid_S
  have heq : szoSubproblemObj f₀ μ x_k xNext = szoSubproblemObj f₀ μ x_k y :=
    le_antisymm (hxNext_min hy_S) (hy_min hxNext_S)
  simp only [smul_eq_mul] at hstrict
  linarith

/-- Unique attainment of the proximal QCQP subproblem over `szoSafeSetWithStep ν M f x_k` for any
feasible center $x_k \in \Omega$, convex $f_0$, $0 < \mu$, and $0 \le M_i$ for all $i$. -/
theorem existsUnique_mem_szoSafeSetWithStep_and_isMinOn_szoSubproblemObj
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : ℝ} {M : Fin m → ℝ} {μ : ℝ} {x_k : EuclideanSpace ℝ (Fin d)}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (hμ : 0 < μ) (hx_k : x_k ∈ szoFeasibleSet f)
    (hM : ∀ i, 0 ≤ M i) :
    ∃! xNext, xNext ∈ szoSafeSetWithStep ν M f x_k ∧
      IsMinOn (szoSubproblemObj f₀ μ x_k) (szoSafeSetWithStep ν M f x_k) xNext :=
  existsUnique_mem_and_isMinOn_szoSubproblemObj_of_isClosed_convex hf₀ hμ
    ⟨x_k, self_mem_szoSafeSetWithStep hx_k⟩ (isClosed_szoSafeSetWithStep ν M f x_k)
    (convex_szoSafeSetWithStep ν hM f x_k) x_k

/-- **Existence and uniqueness of the iteration-$k$ SZO-QQ subproblem minimizer:** whenever $f_0$ is
convex on $\mathbb{R}^d$, $0 < \mu$, $x_k \in \Omega$, and $0 \le M_i$ for all $i$, there exists a
unique $x_{\mathrm{next}} \in \mathcal{S}(x_k)$ minimizing `szoSubproblemObj f₀ μ x_k` over
`szoIterSafeSet L M f k x_k`. -/
theorem existsUnique_mem_and_isMinOn_szoSubproblemObj [NeZero m]
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L M : Fin m → ℝ} {μ : ℝ} {k : ℕ} {x_k : EuclideanSpace ℝ (Fin d)}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (hμ : 0 < μ) (hx_k : x_k ∈ szoFeasibleSet f)
    (hM : ∀ i, 0 ≤ M i) :
    ∃! xNext, xNext ∈ szoIterSafeSet L M f k x_k ∧
      IsMinOn (szoSubproblemObj f₀ μ x_k) (szoIterSafeSet L M f k x_k) xNext :=
  existsUnique_mem_szoSafeSetWithStep_and_isMinOn_szoSubproblemObj hf₀ hμ hx_k hM

/-- Canonical SZO-QQ proximal QCQP step operator $x_{k+1} = \arg\min_{x \in \mathcal{S}(x_k)}
(f_0(x) + \mu \|x - x_k\|^2)$, returning the unique subproblem minimizer whenever one exists and
$x_k$ otherwise. -/
def szoNextPoint [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L M : Fin m → ℝ) (μ : ℝ) (k : ℕ)
    (x_k : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  @dite _ (∃ x ∈ szoIterSafeSet L M f k x_k,
      IsMinOn (szoSubproblemObj f₀ μ x_k) (szoIterSafeSet L M f k x_k) x)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ x_k)

theorem szoNextPoint_def [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L M : Fin m → ℝ) (μ : ℝ) (k : ℕ)
    (x_k : EuclideanSpace ℝ (Fin d)) :
    szoNextPoint f₀ f L M μ k x_k =
      @dite _ (∃ x ∈ szoIterSafeSet L M f k x_k,
          IsMinOn (szoSubproblemObj f₀ μ x_k) (szoIterSafeSet L M f k x_k) x)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ x_k) := rfl

/-- Unconditional safe-set membership of `szoNextPoint` whenever $x_k \in \Omega$. -/
theorem szoNextPoint_mem_szoIterSafeSet [NeZero m]
    (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (L M : Fin m → ℝ) (μ : ℝ) (k : ℕ) {x_k : EuclideanSpace ℝ (Fin d)}
    (hx_k : x_k ∈ szoFeasibleSet f) :
    szoNextPoint f₀ f L M μ k x_k ∈ szoIterSafeSet L M f k x_k := by
  classical
  rw [szoNextPoint_def]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact self_mem_szoIterSafeSet k hx_k

/-- Specification of `szoNextPoint`: when $f_0$ is convex, $0 < \mu$, $x_k \in \Omega$, and
$0 \le M_i$ for all $i$, `szoNextPoint` lies in `szoIterSafeSet L M f k x_k` and minimizes
`szoSubproblemObj f₀ μ x_k` over `szoIterSafeSet L M f k x_k`. -/
theorem szoNextPoint_mem_and_isMinOn [NeZero m]
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L M : Fin m → ℝ} {μ : ℝ} {k : ℕ} {x_k : EuclideanSpace ℝ (Fin d)}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (hμ : 0 < μ) (hx_k : x_k ∈ szoFeasibleSet f)
    (hM : ∀ i, 0 ≤ M i) :
    szoNextPoint f₀ f L M μ k x_k ∈ szoIterSafeSet L M f k x_k ∧
      IsMinOn (szoSubproblemObj f₀ μ x_k) (szoIterSafeSet L M f k x_k)
        (szoNextPoint f₀ f L M μ k x_k) := by
  obtain ⟨xNext, hxNext, _⟩ := existsUnique_mem_and_isMinOn_szoSubproblemObj (L := L) (k := k)
    hf₀ hμ hx_k hM
  have hex : ∃ x ∈ szoIterSafeSet L M f k x_k,
      IsMinOn (szoSubproblemObj f₀ μ x_k) (szoIterSafeSet L M f k x_k) x := ⟨xNext, hxNext⟩
  rw [szoNextPoint_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

/-- Uniqueness characterization of `szoNextPoint`: under convex $f_0$, $0 < \mu$, $x_k \in \Omega$,
and $0 \le M_i$, any $y \in \mathcal{S}(x_k)$ minimizing `szoSubproblemObj f₀ μ x_k` over
$\mathcal{S}(x_k)$ equals `szoNextPoint f₀ f L M μ k x_k`. -/
theorem eq_szoNextPoint_of_mem_and_isMinOn [NeZero m]
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L M : Fin m → ℝ} {μ : ℝ} {k : ℕ} {x_k y : EuclideanSpace ℝ (Fin d)}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (hμ : 0 < μ) (hx_k : x_k ∈ szoFeasibleSet f)
    (hM : ∀ i, 0 ≤ M i) (hy_mem : y ∈ szoIterSafeSet L M f k x_k)
    (hy_min : IsMinOn (szoSubproblemObj f₀ μ x_k) (szoIterSafeSet L M f k x_k) y) :
    y = szoNextPoint f₀ f L M μ k x_k := by
  obtain ⟨xNext, _, huniq⟩ := existsUnique_mem_and_isMinOn_szoSubproblemObj (L := L) (k := k)
    hf₀ hμ hx_k hM
  exact (huniq y ⟨hy_mem, hy_min⟩).trans
    (huniq _ (szoNextPoint_mem_and_isMinOn hf₀ hμ hx_k hM)).symm

/-- Infinite SZO-QQ iterate sequence ($\xi = 0$, without termination): $x_0$ at $k = 0$ and
$x_{k+1} = \mathrm{szoNextPoint}(f_0, f, L, M, \mu, k, x_k)$ for $k \ge 0$. -/
def szoSeq [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L M : Fin m → ℝ) (μ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | k + 1 => szoNextPoint f₀ f L M μ k (szoSeq f₀ f L M μ x₀ k)

@[simp, grind =] theorem szoSeq_zero [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L M : Fin m → ℝ) (μ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    szoSeq f₀ f L M μ x₀ 0 = x₀ := rfl

@[simp, grind =] theorem szoSeq_succ [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L M : Fin m → ℝ) (μ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    szoSeq f₀ f L M μ x₀ (k + 1) =
      szoNextPoint f₀ f L M μ k (szoSeq f₀ f L M μ x₀ k) := rfl

/-- Set of candidate stopping iteration indices $\{k \in \mathbb{N} : \|x_{k+1} - x_k\| \le \xi\}$
for threshold $\xi$. -/
def szoStoppingSet [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L M : Fin m → ℝ) (μ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℝ) : Set ℕ :=
  {k : ℕ | ‖szoSeq f₀ f L M μ x₀ (k + 1) - szoSeq f₀ f L M μ x₀ k‖ ≤ ξ}

theorem szoStoppingSet_def [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L M : Fin m → ℝ) (μ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℝ) :
    szoStoppingSet f₀ f L M μ x₀ ξ =
      {k : ℕ | ‖szoSeq f₀ f L M μ x₀ (k + 1) - szoSeq f₀ f L M μ x₀ k‖ ≤ ξ} := rfl

@[simp, grind =] theorem mem_szoStoppingSet_iff [NeZero m] {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L M : Fin m → ℝ} {μ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {ξ : ℝ} {k : ℕ} :
    k ∈ szoStoppingSet f₀ f L M μ x₀ ξ ↔
      ‖szoSeq f₀ f L M μ x₀ (k + 1) - szoSeq f₀ f L M μ x₀ k‖ ≤ ξ := Iff.rfl

/-- First stopping iteration $K := \inf \{k \in \mathbb{N} : \|x_{k+1} - x_k\| \le \xi\}$ of
SZO-QQ. -/
def szoStoppingIter [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L M : Fin m → ℝ) (μ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℝ) : ℕ :=
  sInf (szoStoppingSet f₀ f L M μ x₀ ξ)

theorem szoStoppingIter_def [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L M : Fin m → ℝ) (μ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℝ) :
    szoStoppingIter f₀ f L M μ x₀ ξ = sInf (szoStoppingSet f₀ f L M μ x₀ ξ) := rfl

/-- Minimality of `szoStoppingIter`: for every $k < K$, $\|x_{k+1} - x_k\| > \xi$. -/
theorem lt_norm_sub_of_lt_szoStoppingIter [NeZero m]
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L M : Fin m → ℝ} {μ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {ξ : ℝ} {k : ℕ}
    (hk : k < szoStoppingIter f₀ f L M μ x₀ ξ) :
    ξ < ‖szoSeq f₀ f L M μ x₀ (k + 1) - szoSeq f₀ f L M μ x₀ k‖ := by
  rw [szoStoppingIter_def] at hk
  have hnot : k ∉ szoStoppingSet f₀ f L M μ x₀ ξ := fun hmem ↦ not_le_of_gt hk (Nat.sInf_le hmem)
  exact lt_of_not_ge (mt mem_szoStoppingSet_iff.mpr hnot)

/-- Terminated output $\tilde{x} := x_{K+1}$ returned by SZO-QQ upon triggering
$\|x_{K+1} - x_K\| \le \xi$. -/
def szoOutput [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L M : Fin m → ℝ) (μ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  szoSeq f₀ f L M μ x₀ (szoStoppingIter f₀ f L M μ x₀ ξ + 1)

theorem szoOutput_def [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L M : Fin m → ℝ) (μ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℝ) :
    szoOutput f₀ f L M μ x₀ ξ = szoSeq f₀ f L M μ x₀ (szoStoppingIter f₀ f L M μ x₀ ξ + 1) := rfl

end SubproblemAndIterates

/-! ### 2. All-step strict feasibility, proximal sufficient decrease, and step-size vanishing -/

section StrictFeasibilityInvariants

variable {d m : ℕ} [NeZero d] [NeZero m]
  {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ}

/-- **All-step strict-feasibility invariant:** under `HasSmoothnessBounds`, strict feasibility of
$x_0$, and $M_{i,\mathrm{inf}} < M_i$ for every constraint $i$, every iterate $x_k$ of `szoSeq`
($k \in \mathbb{N}$) is strictly feasible. -/
theorem isStrictlyFeasible_szoSeq {μ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (k : ℕ) :
    IsStrictlyFeasible f (szoSeq f₀ f L M μ x₀ k) := by
  induction k with
  | zero => simpa using hx₀
  | succ k ih =>
    rw [szoSeq_succ]
    exact isStrictlyFeasible_of_mem_szoIterSafeSet h ih hM
      (szoNextPoint_mem_szoIterSafeSet f₀ L M μ k ih.mem_szoFeasibleSet)

/-- **All-step feasibility invariant:** under `HasSmoothnessBounds`, strict feasibility of $x_0$,
and $M_{i,\mathrm{inf}} < M_i$ for all $i$, every iterate $x_k$ belongs to `szoFeasibleSet f`. -/
theorem szoSeq_mem_szoFeasibleSet {μ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (k : ℕ) :
    szoSeq f₀ f L M μ x₀ k ∈ szoFeasibleSet f :=
  (isStrictlyFeasible_szoSeq h hx₀ hM k).mem_szoFeasibleSet

/-- Every coordinate forward-difference query point $x_k + \nu_k^* e_j$ sampled at iteration $k$
belongs to `szoFeasibleSet f` whenever $d \ge 4$ (and for all $k \ge 1$ once $\nu_k^* \le l_k^*$).
More generally, at every iteration $k$, `0 ≤ szoIterStep` holds along `szoSeq`. -/
theorem szoIterStep_szoSeq_nonneg {μ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (k : ℕ) :
    0 ≤ szoIterStep f (maxLipConst L) k (szoSeq f₀ f L M μ x₀ k) :=
  szoIterStep_nonneg k (szoSeq_mem_szoFeasibleSet h hx₀ hM k) h.maxLipConst_nonneg

/-- Strict positivity of the finite-difference step size $\nu_k^*$ along `szoSeq` at every
iteration $k \in \mathbb{N}$ whenever $0 < L_{\max}$. -/
theorem szoIterStep_szoSeq_pos_of_maxLipConst_pos {μ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hL : 0 < maxLipConst L) (k : ℕ) :
    0 < szoIterStep f (maxLipConst L) k (szoSeq f₀ f L M μ x₀ k) :=
  szoIterStep_pos k (isStrictlyFeasible_szoSeq h hx₀ hM k) hL

/-- Vanishing of the finite-difference step-size sequence $\nu_k^* \to 0$ as $k \to \infty$ along
`szoSeq`. -/
theorem tendsto_szoIterStep_szoSeq_zero {μ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) :
    Tendsto (fun k ↦ szoIterStep f (maxLipConst L) k (szoSeq f₀ f L M μ x₀ k)) atTop (𝓝 0) :=
  tendsto_szoIterStep_zero (Eventually.of_forall fun k ↦
    szoBaseStep_nonneg (szoSeq_mem_szoFeasibleSet h hx₀ hM k) h.maxLipConst_nonneg)

/-- Moving-point finite-difference gradient consistency under `szoIterStep`: along any index map
$\varphi \to \infty$ and strictly feasible points $u(\varphi(j)) \to x_c$, the forward-difference
gradient $\nabla^{\nu_{\varphi(j)}^*} f_i(u(\varphi(j)))$ converges to $\nabla f_i(x_c)$ (handling
both $0 < L_{\max}$ and the degenerate $L_{\max} = 0$ case uniformly). -/
theorem tendsto_forwardFDGrad_szoIterStep {α : Type*} {l : Filter α}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (i : Fin m)
    {φ : α → ℕ} {u : ℕ → EuclideanSpace ℝ (Fin d)} {x_c : EuclideanSpace ℝ (Fin d)}
    (hφ : Tendsto φ l atTop) (hu_sf : ∀ k, IsStrictlyFeasible f (u k))
    (hu_lim : Tendsto (fun j ↦ u (φ j)) l (𝓝 x_c)) :
    Tendsto (fun j ↦ forwardFDGrad
      (szoIterStep f (maxLipConst L) (φ j) (u (φ j))) (f i) (u (φ j))) l
      (𝓝 (gradient (f i) x_c)) := by
  rcases h.maxLipConst_nonneg.eq_or_lt with hL0 | hLpos
  · have hLi0 : L i = 0 :=
      le_antisymm ((le_maxLipConst L i).trans_eq hL0.symm) (h.constraint_lip_nonneg i)
    have hgrad0 : gradient (f i) x_c = 0 :=
      norm_le_zero_iff.mp ((h.norm_gradient_constraint_le i x_c).trans_eq hLi0)
    rw [← hL0, hgrad0]
    simp only [szoIterStep_zero_lip, forwardFDGrad_zero_step]
    exact tendsto_const_nhds
  · have hν_lim : Tendsto
        (fun j ↦ szoIterStep f (maxLipConst L) (φ j) (u (φ j))) l (𝓝 0) :=
      (tendsto_szoIterStep_zero (Eventually.of_forall fun k ↦
        szoBaseStep_nonneg (hu_sf k).mem_szoFeasibleSet hLpos.le)).comp hφ
    have hν_pos : ∀ᶠ j in l, 0 < szoIterStep f (maxLipConst L) (φ j) (u (φ j)) :=
      Eventually.of_forall fun j ↦ szoIterStep_pos (φ j) (hu_sf (φ j)) hLpos
    exact tendsto_forwardFDGrad_constraint h i hu_lim hν_lim hν_pos

/-- At every step $k \in \mathbb{N}$, $x_{k+1}$ belongs to `szoIterSafeSet L M f k x_k` and
globally minimizes `szoSubproblemObj f₀ μ x_k` over `szoIterSafeSet L M f k x_k`. -/
theorem szoSeq_succ_mem_and_isMinOn {μ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i)
    (hμ : 0 < μ) (k : ℕ) :
    szoSeq f₀ f L M μ x₀ (k + 1) ∈ szoIterSafeSet L M f k (szoSeq f₀ f L M μ x₀ k) ∧
      IsMinOn (szoSubproblemObj f₀ μ (szoSeq f₀ f L M μ x₀ k))
        (szoIterSafeSet L M f k (szoSeq f₀ f L M μ x₀ k))
        (szoSeq f₀ f L M μ x₀ (k + 1)) := by
  rw [szoSeq_succ]
  exact szoNextPoint_mem_and_isMinOn hf₀ hμ (szoSeq_mem_szoFeasibleSet h hx₀ hM k)
    h.constraint_smooth_nonneg

/-- **Proximal sufficient-decrease inequality:** for every $k \in \mathbb{N}$,
$f_0(x_{k+1}) + \mu \|x_{k+1} - x_k\|^2 \le f_0(x_k)$. -/
theorem obj_szoSeq_succ_add_mul_norm_sq_le {μ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i)
    (hμ : 0 < μ) (k : ℕ) :
    f₀ (szoSeq f₀ f L M μ x₀ (k + 1)) +
      μ * ‖szoSeq f₀ f L M μ x₀ (k + 1) - szoSeq f₀ f L M μ x₀ k‖ ^ 2 ≤
      f₀ (szoSeq f₀ f L M μ x₀ k) := by
  have hmin := (szoSeq_succ_mem_and_isMinOn hf₀ h hx₀ hM hμ k).2
  have hself := self_mem_szoIterSafeSet (L := L) (M := M) k
    (szoSeq_mem_szoFeasibleSet (μ := μ) h hx₀ hM k)
  have hle := isMinOn_iff.mp hmin _ hself
  rwa [szoSubproblemObj_def, szoSubproblemObj_self] at hle

/-- **Monotonicity of objective values along SZO-QQ:** `{f_0(x_k)}_{k \ge 0}` is non-increasing. -/
theorem antitone_obj_szoSeq {μ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i)
    (hμ : 0 < μ) :
    Antitone (fun k ↦ f₀ (szoSeq f₀ f L M μ x₀ k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    have hdesc := obj_szoSeq_succ_add_mul_norm_sq_le hf₀ h hx₀ hM hμ k
    nlinarith [sq_nonneg ‖szoSeq f₀ f L M μ x₀ (k + 1) - szoSeq f₀ f L M μ x₀ k‖]

/-- Every iterate $x_k$ has objective value at most $f_0(x_0)$. -/
theorem obj_szoSeq_le_init {μ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i)
    (hμ : 0 < μ) (k : ℕ) :
    f₀ (szoSeq f₀ f L M μ x₀ k) ≤ f₀ x₀ := by
  simpa using antitone_obj_szoSeq hf₀ h hx₀ hM hμ (Nat.zero_le k)

/-- Finite telescoping sum bound without sublevel assumptions: for all $k \in \mathbb{N}$,
$\mu \sum_{i=0}^{k-1} \|x_{i+1} - x_i\|^2 \le f_0(x_0) - f_0(x_k)$. -/
theorem mul_sum_norm_szoSeq_sub_sq_le_sub {μ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i)
    (hμ : 0 < μ) (k : ℕ) :
    μ * ∑ i ∈ Finset.range k, ‖szoSeq f₀ f L M μ x₀ (i + 1) - szoSeq f₀ f L M μ x₀ i‖ ^ 2 ≤
      f₀ x₀ - f₀ (szoSeq f₀ f L M μ x₀ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    linarith [obj_szoSeq_succ_add_mul_norm_sq_le hf₀ h hx₀ hM hμ k]

end StrictFeasibilityInvariants

/-! ### 3. Accumulation points, cluster-set connectedness, and objective value convergence -/

section AccumulationAndValueConvergence

/-- Shift invariance of `MapClusterPt` between `{x_k}_{k \ge 1}` (`k ↦ szoSeq ... (k + 1)`) and
`{x_k}_{k \ge 0}` (`szoSeq ...`). -/
theorem mapClusterPt_szoSeq_succ_iff {d m : ℕ} [NeZero m]
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L M : Fin m → ℝ} {μ : ℝ} {x₀ x_c : EuclideanSpace ℝ (Fin d)} :
    MapClusterPt x_c atTop (fun k ↦ szoSeq f₀ f L M μ x₀ (k + 1)) ↔
      MapClusterPt x_c atTop (szoSeq f₀ f L M μ x₀) := by
  simp only [mapClusterPt_def]
  have hmap : map (fun k ↦ szoSeq f₀ f L M μ x₀ (k + 1)) atTop =
      map (szoSeq f₀ f L M μ x₀) atTop := by
    rw [show (fun k ↦ szoSeq f₀ f L M μ x₀ (k + 1)) =
      (szoSeq f₀ f L M μ x₀) ∘ (fun k : ℕ ↦ k + 1) from rfl, ← Filter.map_map,
      Filter.map_add_atTop_eq_nat 1]
  rw [hmap]

/-- Equality of cluster-point sets between `{x_k}_{k \ge 1}` and `{x_k}_{k \ge 0}`. -/
theorem clusterSet_szoSeq_succ_eq {d m : ℕ} [NeZero m]
    (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (L M : Fin m → ℝ) (μ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    clusterSet (fun k ↦ szoSeq f₀ f L M μ x₀ (k + 1)) = clusterSet (szoSeq f₀ f L M μ x₀) := by
  ext x_c
  rw [mem_clusterSet_iff, mem_clusterSet_iff, mapClusterPt_szoSeq_succ_iff]

variable {d m : ℕ} [NeZero d] [NeZero m]
  {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ}
  {μ β : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}

/-- Under `HasBoundedSublevel`, every iterate $x_k$ of `szoSeq` remains inside the compact feasible
sublevel set $\mathcal{P}_\beta = \{x \in \Omega : f_0(x) \le \beta\}$. -/
theorem szoSeq_mem_szoSublevelSet
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ) (k : ℕ) :
    szoSeq f₀ f L M μ x₀ k ∈ szoSublevelSet f₀ f β := by
  rw [mem_szoSublevelSet_iff]
  have hx₀_β : f₀ x₀ ≤ β := (mem_szoSublevelSet_iff.mp (hasBoundedSublevel_iff.mp hsub).2).2
  exact ⟨szoSeq_mem_szoFeasibleSet h hx₀ hM k, (obj_szoSeq_le_init hf₀ h hx₀ hM hμ k).trans hx₀_β⟩

/-- Containment of the cluster-point set `clusterSet (szoSeq ...)` inside `szoSublevelSet f₀ f β`.
-/
theorem clusterSet_szoSeq_subset_szoSublevelSet
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ) :
    clusterSet (szoSeq f₀ f L M μ x₀) ⊆ szoSublevelSet f₀ f β :=
  clusterSet_subset_of_eventually_mem
    (isClosed_szoSublevelSet h.continuous_obj h.continuous_constraint β)
    (Eventually.of_forall (szoSeq_mem_szoSublevelSet hf₀ h hx₀ hsub hM hμ))

/-- Every accumulation point $x_c$ of `szoSeq` belongs to `szoSublevelSet f₀ f β`. -/
theorem mem_szoSublevelSet_of_mapClusterPt_szoSeq {x_c : EuclideanSpace ℝ (Fin d)}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ)
    (hx_c : MapClusterPt x_c atTop (szoSeq f₀ f L M μ x₀)) :
    x_c ∈ szoSublevelSet f₀ f β :=
  clusterSet_szoSeq_subset_szoSublevelSet hf₀ h hx₀ hsub hM hμ (mem_clusterSet_iff.mpr hx_c)

/-- Every accumulation point $x_c$ of `szoSeq` belongs to `szoFeasibleSet f`. -/
theorem mem_szoFeasibleSet_of_mapClusterPt_szoSeq {x_c : EuclideanSpace ℝ (Fin d)}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ)
    (hx_c : MapClusterPt x_c atTop (szoSeq f₀ f L M μ x₀)) :
    x_c ∈ szoFeasibleSet f :=
  szoSublevelSet_subset_szoFeasibleSet f₀ f β
    (mem_szoSublevelSet_of_mapClusterPt_szoSeq hf₀ h hx₀ hsub hM hμ hx_c)

/-- **Nonemptiness of the cluster-point set:** `szoSeq` admits at least one accumulation point. -/
theorem nonempty_clusterSet_szoSeq
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ) :
    (clusterSet (szoSeq f₀ f L M μ x₀)).Nonempty :=
  clusterSet_nonempty_of_isCompact
    (hsub.isCompact_szoSublevelSet h.continuous_obj h.continuous_constraint)
    (Eventually.of_forall (szoSeq_mem_szoSublevelSet hf₀ h hx₀ hsub hM hμ))

/-- Existence of an accumulation point $x_c \in \mathcal{P}_\beta \subseteq \Omega$ of `szoSeq`. -/
theorem exists_mapClusterPt_szoSeq
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ) :
    ∃ x_c ∈ szoSublevelSet f₀ f β, MapClusterPt x_c atTop (szoSeq f₀ f L M μ x₀) := by
  obtain ⟨x_c, hx_c⟩ := nonempty_clusterSet_szoSeq hf₀ h hx₀ hsub hM hμ
  rw [mem_clusterSet_iff] at hx_c
  exact ⟨x_c, mem_szoSublevelSet_of_mapClusterPt_szoSeq hf₀ h hx₀ hsub hM hμ hx_c, hx_c⟩

/-- Compactness of the cluster-point set `clusterSet (szoSeq ...)`. -/
theorem isCompact_clusterSet_szoSeq
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ) :
    IsCompact (clusterSet (szoSeq f₀ f L M μ x₀)) :=
  isCompact_clusterSet_of_isCompact
    (hsub.isCompact_szoSublevelSet h.continuous_obj h.continuous_constraint)
    (Eventually.of_forall (szoSeq_mem_szoSublevelSet hf₀ h hx₀ hsub hM hμ))

/-- Lower boundedness of the sequence of objective values `{f_0(x_k)}_{k \ge 0}`. -/
theorem bddBelow_range_obj_szoSeq
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) :
    BddBelow (Set.range fun k ↦ f₀ (szoSeq f₀ f L M μ x₀ k)) := by
  refine (bddBelow_image_szoFeasibleSet h.continuous_obj h.continuous_constraint hsub).mono ?_
  rintro _ ⟨k, rfl⟩
  exact mem_image_of_mem f₀ (szoSeq_mem_szoFeasibleSet h hx₀ hM k)

/-- Every iterate objective value $f_0(x_k)$ is bounded below by the feasible optimal value
$\inf_{x \in \Omega} f_0(x)$. -/
theorem sInf_image_szoFeasibleSet_le_obj_szoSeq
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (k : ℕ) :
    sInf (f₀ '' szoFeasibleSet f) ≤ f₀ (szoSeq f₀ f L M μ x₀ k) :=
  csInf_le (bddBelow_image_szoFeasibleSet h.continuous_obj h.continuous_constraint hsub)
    (mem_image_of_mem f₀ (szoSeq_mem_szoFeasibleSet h hx₀ hM k))

/-- **Objective value convergence to any accumulation point's value:** for every accumulation point
$x_c$ of `szoSeq`, $\lim_{k \to \infty} f_0(x_k) = f_0(x_c)$ and
$\inf_{x \in \Omega} f_0(x) \le f_0(x_c)$. -/
theorem tendsto_obj_szoSeq_of_mapClusterPt {x_c : EuclideanSpace ℝ (Fin d)}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ)
    (hx_c : MapClusterPt x_c atTop (szoSeq f₀ f L M μ x₀)) :
    Tendsto (fun k ↦ f₀ (szoSeq f₀ f L M μ x₀ k)) atTop (𝓝 (f₀ x_c)) ∧
      sInf (f₀ '' szoFeasibleSet f) ≤ f₀ x_c := by
  have hanti := antitone_obj_szoSeq hf₀ h hx₀ hM hμ
  have hbdd := bddBelow_range_obj_szoSeq (μ := μ) h hx₀ hsub hM
  have hlim_inf : Tendsto (fun k ↦ f₀ (szoSeq f₀ f L M μ x₀ k)) atTop
      (𝓝 (⨅ k, f₀ (szoSeq f₀ f L M μ x₀ k))) :=
    tendsto_atTop_ciInf hanti hbdd
  have hclust_val : MapClusterPt (f₀ x_c) atTop (fun k ↦ f₀ (szoSeq f₀ f L M μ x₀ k)) :=
    hx_c.continuousAt_comp h.continuous_obj.continuousAt
  have heq : f₀ x_c = ⨅ k, f₀ (szoSeq f₀ f L M μ x₀ k) :=
    eq_of_nhds_neBot (hclust_val.clusterPt.mono hlim_inf)
  refine ⟨heq ▸ hlim_inf, ?_⟩
  exact csInf_le (bddBelow_image_szoFeasibleSet h.continuous_obj h.continuous_constraint hsub)
    (mem_image_of_mem f₀ (mem_szoFeasibleSet_of_mapClusterPt_szoSeq hf₀ h hx₀ hsub hM hμ hx_c))

/-- For any accumulation point $x_c$ of `szoSeq` and every iteration $k \in \mathbb{N}$,
$f_0(x_c) \le f_0(x_k)$. -/
theorem obj_mapClusterPt_le_obj_szoSeq {x_c : EuclideanSpace ℝ (Fin d)}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ)
    (hx_c : MapClusterPt x_c atTop (szoSeq f₀ f L M μ x₀)) (k : ℕ) :
    f₀ x_c ≤ f₀ (szoSeq f₀ f L M μ x₀ k) := by
  have hlim := (tendsto_obj_szoSeq_of_mapClusterPt hf₀ h hx₀ hsub hM hμ hx_c).1
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  exact antitone_obj_szoSeq hf₀ h hx₀ hM hμ hn

/-! ### 4. Telescoping square-increment bound, Ostrowski connectedness, and termination complexity
-/

/-- **$\mu$-scaled telescoping square-increment bound:** for every $k \in \mathbb{N}$,
$\mu \sum_{i=0}^{k-1} \|x_{i+1} - x_i\|^2 \le f_0(x_0) - f_0(x_k) \le
f_0(x_0) - \inf_{x \in \Omega} f_0(x)$. -/
theorem mul_sum_norm_szoSeq_sub_sq_le
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ) (k : ℕ) :
    μ * ∑ i ∈ Finset.range k, ‖szoSeq f₀ f L M μ x₀ (i + 1) - szoSeq f₀ f L M μ x₀ i‖ ^ 2 ≤
        f₀ x₀ - f₀ (szoSeq f₀ f L M μ x₀ k) ∧
      f₀ x₀ - f₀ (szoSeq f₀ f L M μ x₀ k) ≤ f₀ x₀ - sInf (f₀ '' szoFeasibleSet f) :=
  ⟨mul_sum_norm_szoSeq_sub_sq_le_sub hf₀ h hx₀ hM hμ k,
    sub_le_sub_left (sInf_image_szoFeasibleSet_le_obj_szoSeq h hx₀ hsub hM k) (f₀ x₀)⟩

/-- **Square-summability of successive step increments:**
$\sum_{k=0}^\infty \|x_{k+1} - x_k\|^2 < \infty$. -/
theorem summable_norm_szoSeq_sub_sq
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ) :
    Summable (fun k ↦ ‖szoSeq f₀ f L M μ x₀ (k + 1) - szoSeq f₀ f L M μ x₀ k‖ ^ 2) := by
  refine summable_of_sum_range_le (c := (f₀ x₀ - sInf (f₀ '' szoFeasibleSet f)) / μ)
    (fun _ ↦ sq_nonneg _) fun k ↦ ?_
  rw [le_div_iff₀' hμ]
  have htele := mul_sum_norm_szoSeq_sub_sq_le hf₀ h hx₀ hsub hM hμ k
  exact htele.1.trans htele.2

/-- Infinite-series upper bound $\mu \sum_{k=0}^\infty \|x_{k+1} - x_k\|^2 \le
f_0(x_0) - \inf_{x \in \Omega} f_0(x)$. -/
theorem mul_tsum_norm_szoSeq_sub_sq_le
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ) :
    μ * ∑' k, ‖szoSeq f₀ f L M μ x₀ (k + 1) - szoSeq f₀ f L M μ x₀ k‖ ^ 2 ≤
      f₀ x₀ - sInf (f₀ '' szoFeasibleSet f) := by
  have hsum := summable_norm_szoSeq_sub_sq hf₀ h hx₀ hsub hM hμ
  rw [← le_div_iff₀' hμ]
  refine hsum.tsum_le_of_sum_range_le fun k ↦ ?_
  rw [le_div_iff₀' hμ]
  have htele := mul_sum_norm_szoSeq_sub_sq_le hf₀ h hx₀ hsub hM hμ k
  exact htele.1.trans htele.2

/-- **Vanishing of successive step lengths:** $\lim_{k \to \infty} \|x_{k+1} - x_k\| = 0$. -/
theorem tendsto_norm_szoSeq_sub_zero
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ) :
    Tendsto (fun k ↦ ‖szoSeq f₀ f L M μ x₀ (k + 1) - szoSeq f₀ f L M μ x₀ k‖) atTop (𝓝 0) := by
  have hsq := (summable_norm_szoSeq_sub_sq hf₀ h hx₀ hsub hM hμ).tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- **Ostrowski connectedness of the SZO-QQ cluster-point set:** because `szoSeq` remains in the
compact sublevel set $\mathcal{P}_\beta$ and $\|x_{k+1} - x_k\| \to 0$, `clusterSet (szoSeq ...)` is
connected (as well as nonempty and compact). -/
theorem isConnected_clusterSet_szoSeq
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ) :
    IsConnected (clusterSet (szoSeq f₀ f L M μ x₀)) :=
  isConnected_clusterSet_of_isCompact_of_tendsto_norm_sub_succ
    (hsub.isCompact_szoSublevelSet h.continuous_obj h.continuous_constraint)
    (Eventually.of_forall (szoSeq_mem_szoSublevelSet hf₀ h hx₀ hsub hM hμ))
    (tendsto_norm_szoSeq_sub_zero hf₀ h hx₀ hsub hM hμ)

/-- Distance from $x_k$ to `clusterSet (szoSeq ...)` converges to $0$ as $k \to \infty$. -/
theorem tendsto_infDist_clusterSet_szoSeq_zero
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ) :
    Tendsto (fun k ↦ Metric.infDist (szoSeq f₀ f L M μ x₀ k)
      (clusterSet (szoSeq f₀ f L M μ x₀))) atTop (𝓝 0) :=
  tendsto_infDist_clusterSet_zero_of_isCompact
    (hsub.isCompact_szoSublevelSet h.continuous_obj h.continuous_constraint)
    (Eventually.of_forall (szoSeq_mem_szoSublevelSet hf₀ h hx₀ hsub hM hμ))

/-- **Bundled asymptotic convergence properties of SZO-QQ without termination ($\xi = 0$):**
(1) `{f_0(x_k)}` is non-increasing, (2) `{x_k}_{k \ge 1}` has at least one accumulation point
$x_c \in \Omega$ with square-summable increments $\sum_{k=0}^\infty \|x_{k+1} - x_k\|^2 < \infty$,
and (3) for every accumulation point $x_c$ of `{x_k}_{k \ge 1}`, $f_0$ is bounded below on $\Omega$
and $\lim_{k \to \infty} f_0(x_k) = f_0(x_c) \ge \inf_{x \in \Omega} f_0(x)$. -/
theorem szoSeq_convergence_properties
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ) :
    Antitone (fun k ↦ f₀ (szoSeq f₀ f L M μ x₀ k)) ∧
      (∃ x_c ∈ szoFeasibleSet f,
        MapClusterPt x_c atTop (fun k ↦ szoSeq f₀ f L M μ x₀ (k + 1))) ∧
      Summable (fun k ↦ ‖szoSeq f₀ f L M μ x₀ (k + 1) - szoSeq f₀ f L M μ x₀ k‖ ^ 2) ∧
      BddBelow (f₀ '' szoFeasibleSet f) ∧
      ∀ x_c, MapClusterPt x_c atTop (fun k ↦ szoSeq f₀ f L M μ x₀ (k + 1)) →
        Tendsto (fun k ↦ f₀ (szoSeq f₀ f L M μ x₀ k)) atTop (𝓝 (f₀ x_c)) ∧
          sInf (f₀ '' szoFeasibleSet f) ≤ f₀ x_c := by
  obtain ⟨x_c, hx_c_sub, hx_c⟩ := exists_mapClusterPt_szoSeq hf₀ h hx₀ hsub hM hμ
  refine ⟨antitone_obj_szoSeq hf₀ h hx₀ hM hμ,
    ⟨x_c, szoSublevelSet_subset_szoFeasibleSet f₀ f β hx_c_sub,
      mapClusterPt_szoSeq_succ_iff.mpr hx_c⟩,
    summable_norm_szoSeq_sub_sq hf₀ h hx₀ hsub hM hμ,
    bddBelow_image_szoFeasibleSet h.continuous_obj h.continuous_constraint hsub,
    fun y hy ↦ tendsto_obj_szoSeq_of_mapClusterPt hf₀ h hx₀ hsub hM hμ
      (mapClusterPt_szoSeq_succ_iff.mp hy)⟩

/-- **Nonemptiness of the stopping set (`0 < ξ`):** because $\|x_{k+1} - x_k\| \to 0$, the stopping
condition $\|x_{k+1} - x_k\| \le \xi$ (and even $\|x_{k+1} - x_k\| < \xi$) is achieved at finitely
many iterations, preventing `Nat.sInf` from defaulting to $0$ on an empty set. -/
theorem nonempty_szoStoppingSet {ξ : ℝ}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ) (hξ : 0 < ξ) :
    (szoStoppingSet f₀ f L M μ x₀ ξ).Nonempty := by
  have hev : ∀ᶠ k in atTop,
      ‖szoSeq f₀ f L M μ x₀ (k + 1) - szoSeq f₀ f L M μ x₀ k‖ < ξ :=
    (tendsto_norm_szoSeq_sub_zero hf₀ h hx₀ hsub hM hμ).eventually (Iio_mem_nhds hξ)
  obtain ⟨k, hk⟩ := hev.exists
  exact ⟨k, mem_szoStoppingSet_iff.mpr hk.le⟩

/-- At the first stopping index $K = \mathrm{szoStoppingIter}$, the stopping criterion
$\|x_{K+1} - x_K\| \le \xi$ holds. -/
theorem szoStoppingIter_mem_szoStoppingSet {ξ : ℝ}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ) (hξ : 0 < ξ) :
    szoStoppingIter f₀ f L M μ x₀ ξ ∈ szoStoppingSet f₀ f L M μ x₀ ξ := by
  rw [szoStoppingIter_def]
  exact Nat.sInf_mem (nonempty_szoStoppingSet hf₀ h hx₀ hsub hM hμ hξ)

/-- Step-length bound $\|\tilde{x} - x_K\| \le \xi$ satisfied by the terminated output `szoOutput`.
-/
theorem norm_szoOutput_sub_le {ξ : ℝ}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ) (hξ : 0 < ξ) :
    ‖szoOutput f₀ f L M μ x₀ ξ -
      szoSeq f₀ f L M μ x₀ (szoStoppingIter f₀ f L M μ x₀ ξ)‖ ≤ ξ := by
  rw [szoOutput_def]
  exact mem_szoStoppingSet_iff.mp (szoStoppingIter_mem_szoStoppingSet hf₀ h hx₀ hsub hM hμ hξ)

/-- Strict feasibility of the terminated output $\tilde{x} = \mathrm{szoOutput}$. -/
theorem isStrictlyFeasible_szoOutput (ξ : ℝ)
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) :
    IsStrictlyFeasible f (szoOutput f₀ f L M μ x₀ ξ) := by
  rw [szoOutput_def]
  exact isStrictlyFeasible_szoSeq h hx₀ hM _

/-- Feasibility $\tilde{x} \in \Omega$ and objective improvement $f_0(\tilde{x}) \le f_0(x_0)$ of
the terminated output `szoOutput`. -/
theorem szoOutput_mem_szoFeasibleSet_and_obj_le (ξ : ℝ)
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i)
    (hμ : 0 < μ) :
    szoOutput f₀ f L M μ x₀ ξ ∈ szoFeasibleSet f ∧ f₀ (szoOutput f₀ f L M μ x₀ ξ) ≤ f₀ x₀ := by
  rw [szoOutput_def]
  exact ⟨szoSeq_mem_szoFeasibleSet h hx₀ hM _, obj_szoSeq_le_init hf₀ h hx₀ hM hμ _⟩

/-- **Worst-case finite-termination iteration complexity bound:** for every threshold $\xi > 0$,
the first stopping iteration $K := \inf \{k : \|x_{k+1} - x_k\| \le \xi\}$ satisfies
$K \le \frac{f_0(x_0) - \inf_{x \in \Omega} f_0(x)}{\mu \xi^2}$ (without requiring any active
gradient qualification). -/
theorem szoStoppingIter_le {ξ : ℝ}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ) (hξ : 0 < ξ) :
    (szoStoppingIter f₀ f L M μ x₀ ξ : ℝ) ≤
      (f₀ x₀ - sInf (f₀ '' szoFeasibleSet f)) / (μ * ξ ^ 2) := by
  set K := szoStoppingIter f₀ f L M μ x₀ ξ
  have hden : 0 < μ * ξ ^ 2 := mul_pos hμ (sq_pos_of_pos hξ)
  rw [le_div_iff₀ hden]
  have hlower : (K : ℝ) * ξ ^ 2 ≤
      ∑ i ∈ Finset.range K, ‖szoSeq f₀ f L M μ x₀ (i + 1) - szoSeq f₀ f L M μ x₀ i‖ ^ 2 := by
    have hconst : (K : ℝ) * ξ ^ 2 = ∑ _i ∈ Finset.range K, ξ ^ 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hlt := lt_norm_sub_of_lt_szoStoppingIter (Finset.mem_range.mp hi)
    exact (sq_le_sq₀ hξ.le (norm_nonneg _)).mpr hlt.le
  have hmul : (K : ℝ) * (μ * ξ ^ 2) ≤
      μ * ∑ i ∈ Finset.range K, ‖szoSeq f₀ f L M μ x₀ (i + 1) - szoSeq f₀ f L M μ x₀ i‖ ^ 2 := by
    calc
      (K : ℝ) * (μ * ξ ^ 2) = μ * ((K : ℝ) * ξ ^ 2) := by ring
      _ ≤ μ * ∑ i ∈ Finset.range K,
            ‖szoSeq f₀ f L M μ x₀ (i + 1) - szoSeq f₀ f L M μ x₀ i‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hlower hμ.le
  have htele := mul_sum_norm_szoSeq_sub_sq_le hf₀ h hx₀ hsub hM hμ K
  exact hmul.trans (htele.1.trans htele.2)

end AccumulationAndValueConvergence

/-! ### 5. Intended-domain non-vacuity and hypothesis-sharpness witnesses -/

section NonVacuityAndSharpness

private lemma norm_fin_one' (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| :=
  (sq_eq_sq₀ (norm_nonneg v) (abs_nonneg (v 0))).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]

private lemma inner_fin_one' (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫ = u 0 * v 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]

private lemma affine_fin_one_props (a c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * x 0 + c) ∧
      ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * x 0 + c) ∧
      (∀ x₁ x₂ : EuclideanSpace ℝ (Fin 1),
        |(a * x₁ 0 + c) - (a * x₂ 0 + c)| ≤ |a| * ‖x₁ - x₂‖) ∧
      (∀ x₁ x₂ : EuclideanSpace ℝ (Fin 1),
        ‖gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ a * z 0 + c) x₁ -
          gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ a * z 0 + c) x₂‖ ≤ 0 * ‖x₁ - x₂‖) ∧
      ∀ x : EuclideanSpace ℝ (Fin 1),
        gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ a * z 0 + c) x =
          a • EuclideanSpace.single 0 1 := by
  let w : EuclideanSpace ℝ (Fin 1) := a • EuclideanSpace.single 0 1
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * x 0 + c) = fun x ↦ ⟪w, x⟫ + c := by
    ext x; rw [inner_fin_one']; simp [w]
  have hd : ∀ x : EuclideanSpace ℝ (Fin 1), HasFDerivAt (fun z ↦ ⟪w, z⟫ + c) (innerSL ℝ w) x :=
    fun x ↦ by simpa using ((innerSL ℝ w).hasFDerivAt (x := x)).add_const c
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1), gradient (fun z ↦ ⟪w, z⟫ + c) x = w := fun x ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hd x)).gradient
  have hcd : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ ⟪w, z⟫ + c) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
    rw [show fderiv ℝ (fun z ↦ ⟪w, z⟫ + c) = fun _ ↦ innerSL ℝ w from
      funext fun x ↦ (hd x).fderiv]
    exact continuous_const
  refine ⟨⟨convex_univ, fun x _ y _ u v _ _ huv ↦ ?_⟩, heq ▸ hcd, fun x₁ x₂ ↦ ?_,
    heq ▸ fun _ _ ↦ by simp [hgrad], heq ▸ hgrad⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hc : (u + v) * c = c := by rw [huv, one_mul]
    linarith
  · rw [norm_fin_one', PiLp.sub_apply,
      show (a * x₁ 0 + c) - (a * x₂ 0 + c) = a * (x₁ 0 - x₂ 0) by ring, abs_mul]

/-- **Sharpness of the regularization factor $\mu$ in Equation (9):** on $\Omega = [-1, 1] \subset
\mathbb{R}^1$ ($f_1(x) = -x - 1$, $f_2(x) = x - 1$) with $f_0(x) = \frac{1}{10} x$, $x_0 = 0$,
$L = (1, 1)$, $M = (1, 1) > (0, 0) = M_{\mathrm{inf}}$, and $\mu = \frac{1}{100} > 0$, all standing
assumptions of the paper hold (including `ConvexOn` for $f_0$ and $f_i$, `HasSmoothnessBounds`,
`IsStrictlyFeasible`, `HasBoundedSublevel`, and `HasNonzeroActiveGradients`), yet at $k = 1$,
$f_0(x_0) - \inf_{x \in \Omega} f_0(x) = \frac{1}{10} < \frac{1}{4} = \sum_{i=0}^{0}
\|x_{i+1} - x_i\|^2$. -/
theorem not_sum_norm_szoSeq_sub_sq_le_without_reg_witness :
    let f₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 10 : ℝ) * x 0 + 0
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      ![fun x ↦ (-1 : ℝ) * x 0 + (-1), fun x ↦ (1 : ℝ) * x 0 + (-1)]
    let L : Fin 2 → ℝ := ![1, 1]
    let M : Fin 2 → ℝ := ![1, 1]
    let μ : ℝ := 1 / 100
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    ConvexOn ℝ Set.univ f₀ ∧ (∀ i, ConvexOn ℝ Set.univ (f i)) ∧
      HasSmoothnessBounds f₀ f (1 / 10) L 0 M ∧ IsStrictlyFeasible f x₀ ∧
      HasBoundedSublevel f₀ f x₀ 1 ∧ (∀ x_c, HasNonzeroActiveGradients f x_c) ∧
      (∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) ∧ 0 < μ ∧
      ¬ (∑ i ∈ Finset.range 1, ‖szoSeq f₀ f L M μ x₀ (i + 1) - szoSeq f₀ f L M μ x₀ i‖ ^ 2 ≤
          f₀ x₀ - sInf (f₀ '' szoFeasibleSet f)) := by
  intro f₀ f L M μ x₀
  have hp₀ := affine_fin_one_props (1 / 10) 0
  have hp₁ := affine_fin_one_props (-1) (-1)
  have hp₂ := affine_fin_one_props 1 (-1)
  have hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i) := fun i ↦ by
    fin_cases i <;> [exact hp₁.1; exact hp₂.1]
  have hsmooth : HasSmoothnessBounds f₀ f (1 / 10) L 0 M := by
    rw [hasSmoothnessBounds_iff]
    refine ⟨hp₀.2.1, fun x₁ x₂ ↦ (hp₀.2.2.1 x₁ x₂).trans_eq (by norm_num), hp₀.2.2.2.1,
      fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨hp₁.2.1, fun x₁ x₂ ↦ (hp₁.2.2.1 x₁ x₂).trans_eq (by norm_num [L]),
        fun x₁ x₂ ↦ (hp₁.2.2.2.1 x₁ x₂).trans (by simp [M])⟩
    · exact ⟨hp₂.2.1, fun x₁ x₂ ↦ (hp₂.2.2.1 x₁ x₂).trans_eq (by norm_num [L]),
        fun x₁ x₂ ↦ (hp₂.2.2.2.1 x₁ x₂).trans (by simp [M])⟩
  have hx₀_sf : IsStrictlyFeasible f x₀ := by
    rw [isStrictlyFeasible_iff]
    intro i; fin_cases i <;> simp [f, x₀]
  have hsub : HasBoundedSublevel f₀ f x₀ 1 := by
    rw [hasBoundedSublevel_iff]
    refine ⟨Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1)) |>.mpr ⟨1, ?_⟩,
      mem_szoSublevelSet_iff.mpr ⟨hx₀_sf.mem_szoFeasibleSet, by simp [f₀, x₀]⟩⟩
    intro x hx
    have hx_feas := (mem_szoSublevelSet_iff.mp hx).1
    have h0 := mem_szoFeasibleSet_iff.mp hx_feas 0
    have h1 := mem_szoFeasibleSet_iff.mp hx_feas 1
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [mem_closedBall, dist_zero_right, norm_fin_one', abs_le]
    exact ⟨by linarith, by linarith⟩
  have hcq : ∀ x_c, HasNonzeroActiveGradients f x_c := fun x_c ↦
    hasNonzeroActiveGradients_of_convex_of_isStrictlyFeasible hf_conv
      (fun i ↦ hsmooth.differentiable_constraint i x_c) hx₀_sf
  have hM_gt : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i := fun i ↦ by
    have hΩ := nontrivial_szoFeasibleSet_of_isStrictlyFeasible hsmooth.continuous_constraint hx₀_sf
    have hle0 : infSmoothConstOn (szoFeasibleSet f) (f i) ≤ 0 := by
      refine infSmoothConstOn_le_of_nontrivial hΩ fun x₁ _ x₂ _ ↦ ?_
      fin_cases i <;> [exact hp₁.2.2.2.1 x₁ x₂; exact hp₂.2.2.2.1 x₁ x₂]
    have hMi : M i = 1 := by fin_cases i <;> rfl
    linarith
  have hμ_pos : 0 < μ := by norm_num [μ]
  refine ⟨hp₀.1, hf_conv, hsmooth, hx₀_sf, hsub, hcq, hM_gt, hμ_pos, ?_⟩
  have hsingle0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
  have hLmax : maxLipConst L = 1 := by
    rw [maxLipConst_def]; refine le_antisymm ?_ (Finset.le_sup' L (Finset.mem_univ (0 : Fin 2)))
    simp [L, Fin.forall_fin_two]
  have hl0 : szoLipRadius f 1 x₀ = 1 :=
    le_antisymm ((szoLipRadius_le_neg_div f 1 x₀ 0).trans_eq (by simp [f, x₀]))
      (le_szoLipRadius_iff.mpr fun i ↦ by fin_cases i <;> simp [f, x₀])
  have hstep0 : szoIterStep f (maxLipConst L) 0 x₀ = 2 := by
    rw [szoIterStep_zero, hLmax, szoBaseStep_def, hl0]; norm_num
  let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1 / 2]
  have hyStar_mem : yStar ∈ szoIterSafeSet L M f 0 x₀ := by
    rw [mem_szoIterSafeSet_iff, hstep0]
    intro i; fin_cases i
    · rw [szoQuadApprox_def, inner_fin_one', norm_fin_one', forwardFDGrad_apply_single]
      simp [f, M, x₀, yStar]; norm_num
    · rw [szoQuadApprox_def, inner_fin_one', norm_fin_one', forwardFDGrad_apply_single]
      simp [f, M, x₀, yStar]; norm_num
  have hyStar_min : IsMinOn (szoSubproblemObj f₀ μ x₀) (szoIterSafeSet L M f 0 x₀) yStar := by
    rw [isMinOn_iff]
    intro x hx
    have hx0 := (mem_szoIterSafeSet_iff.mp hx) 0
    rw [hstep0, szoQuadApprox_def, inner_fin_one', norm_fin_one', forwardFDGrad_apply_single] at hx0
    simp only [f, M, x₀, Matrix.cons_val_zero, PiLp.zero_apply, mul_zero, zero_add,
      PiLp.smul_apply, hsingle0, smul_eq_mul, mul_one, sub_zero, sq_abs] at hx0
    have hfac : -1 + (-1 * 2 + -1 - -1) / 2 * x 0 + 2 * x 0 ^ 2 =
        (2 * x 0 + 1) * (x 0 - 1) := by ring
    rw [hfac] at hx0
    have hx_ge : -1 / 2 ≤ x 0 := by
      by_contra! hlt
      have hprod : 0 < (2 * x 0 + 1) * (x 0 - 1) := mul_pos_of_neg_of_neg (by linarith)
        (by linarith)
      linarith
    rw [szoSubproblemObj_def, szoSubproblemObj_def, norm_fin_one', norm_fin_one']
    simp only [f₀, μ, x₀, yStar, Matrix.cons_val_zero, sub_zero, sq_abs, add_zero]
    have hdiff : (1 / 10 : ℝ) * x 0 + 1 / 100 * (x 0) ^ 2 -
        ((1 / 10 : ℝ) * (-1 / 2) + 1 / 100 * (-1 / 2 : ℝ) ^ 2) =
        (x 0 + 1 / 2) * (x 0 + 19 / 2) / 100 := by ring
    nlinarith
  have hx1_eq : szoSeq f₀ f L M μ x₀ 1 = yStar :=
    (eq_szoNextPoint_of_mem_and_isMinOn hp₀.1 hμ_pos hx₀_sf.mem_szoFeasibleSet
      hsmooth.constraint_smooth_nonneg hyStar_mem hyStar_min).symm
  have hnorm_x1 : ‖szoSeq f₀ f L M μ x₀ 1 - x₀‖ ^ 2 = 1 / 4 := by
    rw [hx1_eq, norm_fin_one']; simp [x₀, yStar]; norm_num
  let zMin : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  have hzMin_feas : zMin ∈ szoFeasibleSet f := by
    rw [mem_szoFeasibleSet_iff]; intro i; fin_cases i <;> simp [f, zMin]
  have hinf_ge : -1 / 10 ≤ sInf (f₀ '' szoFeasibleSet f) := by
    refine le_csInf ⟨f₀ zMin, mem_image_of_mem f₀ hzMin_feas⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx0 := mem_szoFeasibleSet_iff.mp hx 0
    simp only [f, f₀, Matrix.cons_val_zero] at hx0 ⊢
    linarith
  rw [Finset.sum_range_one, szoSeq_zero, hnorm_x1]
  have hf0_x0 : f₀ x₀ = 0 := by simp [f₀, x₀]
  rw [hf0_x0]
  linarith

/-- **Joint intended-domain non-vacuity witness on $\mathbb{R}^2$ ($m = 3$):** concrete 2D problem
simultaneously satisfying every hypothesis of SZO-QQ (`ConvexOn`, `HasSmoothnessBounds` with
$0 < L_{\max}$, `IsStrictlyFeasible`, `HasBoundedSublevel`, $M_{i,\mathrm{inf}} < M_i$, $0 < \mu$,
and $0 < \xi$), witnessing nonemptiness and connectedness of `clusterSet (szoSeq ...)`, strict
feasibility of `szoOutput`, and the termination complexity bound. -/
theorem exists_szoSeq_convergence_and_termination_witness :
    ∃ (f₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (L₀ : ℝ) (L : Fin 3 → ℝ) (M₀ : ℝ) (M : Fin 3 → ℝ)
      (μ β ξ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      ConvexOn ℝ Set.univ f₀ ∧ (∀ i, ConvexOn ℝ Set.univ (f i)) ∧
      HasSmoothnessBounds f₀ f L₀ L M₀ M ∧ 0 < maxLipConst L ∧
      IsStrictlyFeasible f x₀ ∧ HasBoundedSublevel f₀ f x₀ β ∧
      (∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) ∧ 0 < μ ∧ 0 < ξ ∧
      IsConnected (clusterSet (szoSeq f₀ f L M μ x₀)) ∧
      IsStrictlyFeasible f (szoOutput f₀ f L M μ x₀ ξ) ∧
      (szoStoppingIter f₀ f L M μ x₀ ξ : ℝ) ≤
        (f₀ x₀ - sInf (f₀ '' szoFeasibleSet f)) / (μ * ξ ^ 2) := by
  obtain ⟨f₀, f, L₀, L, M₀, M, x₀, _, β, _, hf₀, hf_conv, hsmooth₀, hx₀_sf, hsub, _, _, _⟩ :=
    exists_joint_szo_assumptions_witness
  let L' : Fin 3 → ℝ := fun i ↦ L i + 1
  let M' : Fin 3 → ℝ := fun i ↦ M i + 1
  have hsmooth : HasSmoothnessBounds f₀ f L₀ L' M₀ M' := by
    rw [hasSmoothnessBounds_iff]
    refine ⟨hsmooth₀.contDiff_obj, hsmooth₀.abs_sub_obj_le, hsmooth₀.norm_gradient_obj_sub_le,
      fun i ↦ ⟨hsmooth₀.contDiff_constraint i, fun x₁ x₂ ↦
        (hsmooth₀.abs_sub_constraint_le i x₁ x₂).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)),
        fun x₁ x₂ ↦ (hsmooth₀.norm_gradient_constraint_sub_le i x₁ x₂).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))⟩⟩
  have hLpos : 0 < maxLipConst L' :=
    (lt_add_of_le_of_pos (hsmooth₀.constraint_lip_nonneg 0) zero_lt_one).trans_le
      (le_maxLipConst L' 0)
  have hM_gt : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M' i := fun i ↦
    lt_add_of_le_of_pos (hsmooth₀.infSmoothConstOn_le hx₀_sf i).2 zero_lt_one
  exact ⟨f₀, f, L₀, L', M₀, M', 1, β, 1 / 10, x₀, hf₀, hf_conv, hsmooth, hLpos, hx₀_sf, hsub,
    hM_gt, zero_lt_one, by norm_num,
    isConnected_clusterSet_szoSeq hf₀ hsmooth hx₀_sf hsub hM_gt zero_lt_one,
    isStrictlyFeasible_szoOutput (1 / 10) hsmooth hx₀_sf hM_gt,
    szoStoppingIter_le hf₀ hsmooth hx₀_sf hsub hM_gt zero_lt_one (by norm_num)⟩

end NonVacuityAndSharpness

end Papers.arxiv_2211_02645

end
