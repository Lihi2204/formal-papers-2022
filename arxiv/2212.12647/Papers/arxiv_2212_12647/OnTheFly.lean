module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai Ming Chau, Shingyu Leung, "Within-Cluster
   Variability Exponent for Identifying Coherent Structures in Dynamical Systems", arXiv:2212.12647
   (v1), https://arxiv.org/abs/2212.12647. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12647.TrajectoryClustering

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# On-the-Fly Trajectory $k$-Means Clustering (`arXiv:2212.12647`, Section 3.4)

Formalization of the streaming (*on-the-fly*) trajectory $k$-means clustering algorithm,
incremental centroid initialization, within-stage WCSS descent, and operation-count complexity
analysis from Chau–Leung (`arXiv:2212.12647v1`, Section 3.4):

1. **Intermediate prefix trajectories**: column-index embedding (`prefixColIdx`), single
   prefix trajectory matrix $\mathbf{X}_j^z \in \mathbb{R}^{d \times (z+1)}$
   (`prefixMatrix`), sample family restriction (`prefixFamily`), reflexivity and
   transitivity of prefix restriction, and direct correspondence with `ODE.nonautFlow` and
   `ODE.nonautFlowGlobal` along the discrete time grid `timeGrid`.
2. **Prefix centroid consistency, WCSS extension jump, and on-the-fly schedule**: warm-start
   centroid initialization (`prefixInitMeans`), restriction identity showing that columns
   $0, \dots, z_1$ of the new initial centroids coincide with the previous stage's empirical means
   (`prefixInitMeans_restrict_eq`), incremental centroid update computing averages only on
   newly arrived columns $c > z_1$ (`prefixInitMeansIncremental`,
   `prefixInitMeansIncremental_eq`), exact arrival-residual WCSS jump identity and
   monotonicity under horizon extension (`prefixWCSS_extend_sub_eq`,
   `prefixWCSS_le_extend`), single-stage and multi-checkpoint *on-the-fly-$\alpha$* execution
   (`onTheFlyStageStep`, `onTheFlySchedule`), and within-stage WCSS descent.
3. **Computational complexity identities and bounds**: exact operation-count sum
   $\sum_{i=1}^m M k d \alpha i$ (`onTheFlyOps`), closed-form $\mathbb{N}$ and $\mathbb{R}$
   identities (`two_mul_onTheFlyOps_eq`, `onTheFlyOps_eq`,
   `onTheFlyOps_cast_real_eq`), exact $n = m \alpha$ formula and $O(M k d n^2 / \alpha)$ upper
   bound (`onTheFlyOps_real_eq_of_mul`, `onTheFlyOps_real_le`), *on-the-fly-1*
   specialization (`onTheFlyOne_ops_eq`, `onTheFlyOne_ops_le`), linear-regime
   $O(M k d n)$ scaling when $\alpha \ge c n$ (`onTheFlyLinear_ops_le`), and an explicit
   non-vacuity witness on genuine $C^\infty$ 2D ODE trajectories
   (`Fin 3 → Matrix (Fin 2) (Fin 4) ℝ`, `exists_prefix_optimal_assign_change`).

## Main declarations

- `prefixColIdx`, `prefixMatrix`, `prefixMatrix_self`,
  `prefixMatrix_prefixMatrix`, `prefixFamily`, `prefixFamily_self`,
  `prefixFamily_prefixFamily`, `prefixMatrix_trajectoryMatrix_col_eq`,
  `prefixMatrix_trajectoryMatrix_col_zero`, `prefixMatrix_trajectoryMatrix_step_eq`,
  `prefixMatrix_trajectoryMatrixGlobal_col_eq`: intermediate prefix trajectory matrices and
  ODE flow correspondence.
- `prefixInitMeans`, `prefixMatrix_clusterMean_eq`, `prefixInitMeans_restrict_eq`,
  `prefixInitMeans_restrict_assign_eq`, `prefixInitMeansIncremental`,
  `prefixInitMeansIncremental_eq`, `prefixWCSS_extend_sub_eq`,
  `prefixWCSS_le_extend`: prefix centroid consistency, incremental centroid initialization,
  and horizon-extension WCSS jump formulas.
- `onTheFlyStageStep`, `onTheFlyStageStep_one`, `onTheFlyStageStep_energy_le`,
  `onTheFlyStageStep_energy_lt_of_ne`, `onTheFlyStageStep_fixed_of_card_le`,
  `onTheFlySchedule`, `onTheFlySchedule_stage_extend_le`,
  `onTheFlySchedule_stage_energy_le`: *on-the-fly-$\alpha$* stage updates, multi-checkpoint
  schedule, and monotone/strict energy descent.
- `onTheFlyOps`, `two_mul_onTheFlyOps_eq`, `onTheFlyOps_eq`,
  `onTheFlyOps_cast_real_eq`, `onTheFlyOps_real_eq_of_mul`, `onTheFlyOps_real_le`,
  `onTheFlyOne_ops_eq`, `onTheFlyOne_ops_le`, `onTheFlyLinear_ops_le`,
  `exists_prefix_optimal_assign_change`: operation-count identities, quadratic and linear
  complexity bounds, and explicit prefix-extension partition-change witness.

## Source correspondence

- `chaleu22_NonFormat.tex` (Section 3.4, ,
  lines 244–292):
  - Intermediate trajectory $\mathbf{X}_j^z \in \mathbb{R}^{d \times (z+1)}$ (lines 249–257):
    `prefixColIdx`, `prefixMatrix`, `prefixFamily`, `prefixMatrix_prefixMatrix`,
    `prefixMatrix_trajectoryMatrix_col_eq`, `prefixMatrix_trajectoryMatrix_step_eq`.
  - Steps 1–3 for *on-the-fly-1* and *on-the-fly-$\alpha$*, plus incremental mean calculation
    (lines 258–280, 290): `prefixInitMeans`, `prefixInitMeans_restrict_eq`,
    `prefixInitMeansIncremental`, `prefixInitMeansIncremental_eq`, `prefixWCSS_extend_sub_eq`,
    `prefixWCSS_le_extend`, `onTheFlyStageStep`, `onTheFlySchedule`,
    `onTheFlySchedule_stage_energy_le`.
  - Computational complexity $O(\sum_{i=1}^{n/\alpha} M k d \alpha i) = O(M k d n^2 / \alpha)$,
    *on-the-fly-1* $O(M k d n^2)$, and linear $\alpha = O(n)$ regime $O(M k d n)$ (lines 282–287):
    `onTheFlyOps`, `onTheFlyOps_eq`, `onTheFlyOps_real_eq_of_mul`, `onTheFlyOps_real_le`,
    `onTheFlyOne_ops_eq`, `onTheFlyOne_ops_le`, `onTheFlyLinear_ops_le`.
  - Distinct stationary classifications and WCSS values between *on-the-fly* and full-horizon
    $k$-means (, , lines 548–550,
    651–652): `exists_prefix_optimal_assign_change`.

## Formalization Notes

- **Prefix range $0 \le z \le n$**: line 249 states $0 < z < n$ for intermediate trajectories while
  Step 3 advances up to the terminal horizon $n$. Indexing prefix horizons under `hz : z ≤ n`
  uniformly covers both intermediate stages ($z < n$) and the final stage ($z = n$, where
  `prefixMatrix le_rfl X = X`).
- **Empty clusters in prefix centroid restriction**: Step 3 writes
  $\frac{1}{\mathrm{card}(C_l)} \sum_{\lambda_j = l} \mathbf{X}_j^{z+\alpha}$, which assumes
  $C_l \neq \emptyset$. Because `Finset.centroid` defaults empty-set centroids via an ambient-space
  `Classical.choice` that varies with column dimension $z + 1$, clusterwise centroid restriction
  (`prefixInitMeans_restrict_eq`) takes `(clusterSet assign l).Nonempty`, whereas the assigned
  centroid identity (`prefixInitMeans_restrict_assign_eq`) and WCSS extension formulas
  (`prefixWCSS_extend_sub_eq`, `prefixWCSS_le_extend`) hold unconditionally for every assignment
  since $j \in C_{\mathrm{assign}(j)}$ is always nonempty.
- **Exact stage divisibility $n = m \alpha$**: line 284 writes
  $\sum_{i=1}^{n/\alpha} M k d \alpha i$ for $z$ a multiple of a positive integer $\alpha$. We
  parameterize the stage count by $m : \mathbb{N}$ and relate it to the horizon via
  `hn : n = m * α` with `1 ≤ α`.
-/

public section

namespace Papers.arxiv_2212_12647

open Set
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 1. Intermediate Prefix Trajectories -/

section PrefixTrajectories

/-- Order-preserving embedding of prefix column indices `Fin (z + 1)` into `Fin (n + 1)` for
`z ≤ n`. -/
@[expose] def prefixColIdx {n z : ℕ} (hz : z ≤ n) (i : Fin (z + 1)) : Fin (n + 1) :=
  Fin.castLE (Nat.succ_le_succ hz) i

lemma prefixColIdx_def {n z : ℕ} (hz : z ≤ n) :
    prefixColIdx hz = fun i ↦ Fin.castLE (Nat.succ_le_succ hz) i := rfl

@[simp, grind =]
lemma prefixColIdx_apply {n z : ℕ} (hz : z ≤ n) (i : Fin (z + 1)) :
    prefixColIdx hz i = Fin.castLE (Nat.succ_le_succ hz) i := rfl

lemma val_prefixColIdx {n z : ℕ} (hz : z ≤ n) (i : Fin (z + 1)) :
    (prefixColIdx hz i : ℕ) = (i : ℕ) := rfl

lemma prefixColIdx_zero {n z : ℕ} (hz : z ≤ n) : prefixColIdx hz 0 = 0 := rfl

lemma prefixColIdx_self {n : ℕ} (i : Fin (n + 1)) : prefixColIdx le_rfl i = i := rfl

lemma prefixColIdx_trans {n z₁ z₂ : ℕ} (h₁₂ : z₁ ≤ z₂) (h₂ : z₂ ≤ n) (i : Fin (z₁ + 1)) :
    prefixColIdx h₂ (prefixColIdx h₁₂ i) = prefixColIdx (h₁₂.trans h₂) i := rfl

/-- Injectivity of `prefixColIdx hz`. -/
theorem prefixColIdx_injective {n z : ℕ} (hz : z ≤ n) :
    Function.Injective (prefixColIdx hz) :=
  Fin.castLE_injective (Nat.succ_le_succ hz)

/-- Intermediate prefix trajectory matrix
$\mathbf{X}^z = (\mathbf{x}(t_0)\ \mathbf{x}(t_1)\ \dots\ \mathbf{x}(t_z)) \in
\mathbb{R}^{d \times (z+1)}$ retaining the first `z + 1` columns of `X` for `z ≤ n`. -/
@[expose] def prefixMatrix {d n : ℕ} {z : ℕ} (hz : z ≤ n) (X : Matrix (Fin d) (Fin (n + 1)) ℝ) :
    Matrix (Fin d) (Fin (z + 1)) ℝ :=
  Matrix.of fun row i ↦ X row (prefixColIdx hz i)

lemma prefixMatrix_def {d n z : ℕ} (hz : z ≤ n) (X : Matrix (Fin d) (Fin (n + 1)) ℝ) :
    prefixMatrix hz X = Matrix.of fun row i ↦ X row (prefixColIdx hz i) := rfl

@[simp, grind =]
lemma prefixMatrix_apply {d n z : ℕ} (hz : z ≤ n) (X : Matrix (Fin d) (Fin (n + 1)) ℝ)
    (row : Fin d) (i : Fin (z + 1)) :
    prefixMatrix hz X row i = X row (prefixColIdx hz i) := rfl

/-- At the full horizon `z = n`, `prefixMatrix le_rfl X` equals `X`. -/
@[simp, grind =]
theorem prefixMatrix_self {d n : ℕ} (X : Matrix (Fin d) (Fin (n + 1)) ℝ) :
    prefixMatrix le_rfl X = X := by
  ext row i; rfl

/-- Transitivity of prefix restriction: restricting from `n` to `z₂` and then to `z₁` agrees with
restricting directly from `n` to `z₁`. -/
@[simp, grind =]
theorem prefixMatrix_prefixMatrix {d n z₁ z₂ : ℕ} (h₁₂ : z₁ ≤ z₂) (h₂ : z₂ ≤ n)
    (X : Matrix (Fin d) (Fin (n + 1)) ℝ) :
    prefixMatrix h₁₂ (prefixMatrix h₂ X) = prefixMatrix (h₁₂.trans h₂) X := by
  ext row i; rfl

/-- Column `i` of `prefixMatrix hz X` equals column `prefixColIdx hz i` of `X`. -/
@[simp, grind =]
theorem trajectoryCol_prefixMatrix {d n z : ℕ} (hz : z ≤ n)
    (X : Matrix (Fin d) (Fin (n + 1)) ℝ) (i : Fin (z + 1)) :
    trajectoryCol (prefixMatrix hz X) i = trajectoryCol X (prefixColIdx hz i) := by
  ext row
  simp only [trajectoryCol_apply, prefixMatrix_apply, prefixColIdx_apply]

/-- Family of intermediate prefix trajectory matrices $\{\mathbf{X}_j^z\}_{j=1}^M$ in
$\mathbb{R}^{d \times (z+1)}$ obtained by restricting each sample trajectory `X j` to its first
`z + 1` columns. -/
@[expose] def prefixFamily {M d n : ℕ} {z : ℕ} (hz : z ≤ n)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    Fin M → Matrix (Fin d) (Fin (z + 1)) ℝ :=
  fun j ↦ prefixMatrix hz (X j)

lemma prefixFamily_def {M d n z : ℕ} (hz : z ≤ n)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    prefixFamily hz X = fun j ↦ prefixMatrix hz (X j) := rfl

@[simp, grind =]
lemma prefixFamily_apply {M d n z : ℕ} (hz : z ≤ n)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (j : Fin M) :
    prefixFamily hz X j = prefixMatrix hz (X j) := rfl

/-- At `z = n`, `prefixFamily le_rfl X` equals `X`. -/
@[simp, grind =]
theorem prefixFamily_self {M d n : ℕ} (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    prefixFamily le_rfl X = X :=
  funext fun j ↦ prefixMatrix_self (X j)

/-- Transitivity of `prefixFamily` across `z₁ ≤ z₂ ≤ n`. -/
@[simp, grind =]
theorem prefixFamily_prefixFamily {M d n z₁ z₂ : ℕ} (h₁₂ : z₁ ≤ z₂) (h₂ : z₂ ≤ n)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    prefixFamily h₁₂ (prefixFamily h₂ X) = prefixFamily (h₁₂.trans h₂) X :=
  funext fun j ↦ prefixMatrix_prefixMatrix h₁₂ h₂ (X j)

/-- Column `i` of the prefix of an ODE `trajectoryMatrix` equals `ODE.nonautFlow` evaluated at the
embedded grid time `timeGrid t₀ T n (prefixColIdx hz i)`. -/
theorem prefixMatrix_trajectoryMatrix_col_eq {d n z : ℕ} (hz : z ≤ n)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b t₀ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (i : Fin (z + 1)) :
    trajectoryCol (prefixMatrix hz (trajectoryMatrix u a b t₀ T n x₀)) i =
      ODE.nonautFlow u a b t₀ x₀ (timeGrid t₀ T n (prefixColIdx hz i)) := by
  rw [trajectoryCol_prefixMatrix, trajectoryMatrix_col_eq]

/-- When `t₀ ∈ [a, b]`, column `0` of `prefixMatrix hz (trajectoryMatrix u a b t₀ T n x₀)` equals
the initial state `x₀`. -/
theorem prefixMatrix_trajectoryMatrix_col_zero {d n z : ℕ} (hz : z ≤ n)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    trajectoryCol (prefixMatrix hz (trajectoryMatrix u a b t₀ T n x₀)) 0 = x₀ := by
  rw [trajectoryCol_prefixMatrix, prefixColIdx_zero, trajectoryMatrix_col_zero u ht₀ T n x₀]

/-- **Stepwise flow cocycle on prefix trajectories**: for continuous uniformly Lipschitz `u` on
`[a, b]` and discrete grid times in `[a, b]`, advancing column `i.castSucc` (`i : Fin z`) of
`prefixMatrix hz (trajectoryMatrix u a b t₀ T n x₀)` along `ODE.nonautFlow` produces column
`i.succ`. -/
theorem prefixMatrix_trajectoryMatrix_step_eq {d n z : ℕ} (hz : z ≤ n)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {a b K t₀ T : ℝ}
    (hgrid : ∀ j : Fin (n + 1), timeGrid t₀ T n j ∈ Icc a b)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u τ x - u τ y‖ ≤ K * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d)) (i : Fin z) :
    ODE.nonautFlow u a b (timeGrid t₀ T n (prefixColIdx hz i.castSucc))
        (trajectoryCol (prefixMatrix hz (trajectoryMatrix u a b t₀ T n x₀)) i.castSucc)
        (timeGrid t₀ T n (prefixColIdx hz i.succ)) =
      trajectoryCol (prefixMatrix hz (trajectoryMatrix u a b t₀ T n x₀)) i.succ := by
  let i' : Fin n := Fin.castLE hz i
  have hcast : prefixColIdx hz i.castSucc = i'.castSucc := rfl
  have hsucc : prefixColIdx hz i.succ = i'.succ := rfl
  rw [trajectoryCol_prefixMatrix, trajectoryCol_prefixMatrix, hcast, hsucc]
  exact trajectoryMatrix_step_eq hgrid hu_cont hu_lip x₀ i'

/-- Column `i` of the prefix of `trajectoryMatrixGlobal` equals `ODE.nonautFlowGlobal` evaluated at
`timeGrid t₀ T n (prefixColIdx hz i)`. -/
theorem prefixMatrix_trajectoryMatrixGlobal_col_eq {d n z : ℕ} (hz : z ≤ n)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₀ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (i : Fin (z + 1)) :
    trajectoryCol (prefixMatrix hz (trajectoryMatrixGlobal u t₀ T n x₀)) i =
      ODE.nonautFlowGlobal u t₀ x₀ (timeGrid t₀ T n (prefixColIdx hz i)) := by
  rw [trajectoryCol_prefixMatrix, trajectoryMatrixGlobal_col_eq]

end PrefixTrajectories

/-! ### 2. Prefix Centroid Consistency, WCSS Extension Jump, and On-the-Fly Schedule -/

section OnTheFlyAlgorithm

private lemma frobenius_norm_sq_eq_sum {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    ‖A‖ ^ 2 = ∑ r : Fin d, ∑ c : Fin m, (A r c) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq A, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [sq]

/-- Initial centroid matrices $\frac{1}{\mathrm{card}(C_l)} \sum_{\lambda_j = l} \mathbf{X}_j^z$ at
prefix horizon `z ≤ n` induced by a cluster label vector `assign` from a previous stage. -/
@[expose] noncomputable def prefixInitMeans {M k d n z : ℕ} (hz : z ≤ n)
    (assign : Fin M → Fin k) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    Fin k → Matrix (Fin d) (Fin (z + 1)) ℝ :=
  lloydUpdateMeans (prefixFamily hz X) assign

lemma prefixInitMeans_def {M k d n z : ℕ} (hz : z ≤ n)
    (assign : Fin M → Fin k) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    prefixInitMeans hz assign X = lloydUpdateMeans (prefixFamily hz X) assign := rfl

@[simp, grind =]
lemma prefixInitMeans_apply {M k d n z : ℕ} (hz : z ≤ n)
    (assign : Fin M → Fin k) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (l : Fin k) :
    prefixInitMeans hz assign X l = clusterMean (clusterSet assign l) (prefixFamily hz X) := rfl

/-- On any nonempty cluster `C`, restricting the empirical mean at prefix horizon `z₂` to the first
`z₁ + 1` columns (`z₁ ≤ z₂ ≤ n`) recovers the empirical mean at prefix horizon `z₁`. -/
theorem prefixMatrix_clusterMean_eq {M d n z₁ z₂ : ℕ}
    (h₁ : z₁ ≤ n) (h₂ : z₂ ≤ n) (h₁₂ : z₁ ≤ z₂)
    {C : Finset (Fin M)} (hC : C.Nonempty)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    prefixMatrix h₁₂ (clusterMean C (prefixFamily h₂ X)) = clusterMean C (prefixFamily h₁ X) := by
  ext r i
  rw [prefixMatrix_apply, clusterMean_apply hC, clusterMean_apply hC]
  rfl

/-- **Prefix centroid restriction identity**: on any nonempty cluster `clusterSet assign l` with
`z₁ ≤ z₂ ≤ n`, the first `z₁ + 1` columns of `prefixInitMeans h₂ assign X l` equal the stage-`z₁`
centroid `lloydUpdateMeans (prefixFamily h₁ X) assign l`. -/
theorem prefixInitMeans_restrict_eq {M k d n z₁ z₂ : ℕ}
    (h₁ : z₁ ≤ n) (h₂ : z₂ ≤ n) (h₁₂ : z₁ ≤ z₂)
    (assign : Fin M → Fin k) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    {l : Fin k} (hC : (clusterSet assign l).Nonempty) :
    prefixMatrix h₁₂ (prefixInitMeans h₂ assign X l) =
      lloydUpdateMeans (prefixFamily h₁ X) assign l := by
  rw [prefixInitMeans_apply, lloydUpdateMeans_apply]
  exact prefixMatrix_clusterMean_eq h₁ h₂ h₁₂ hC X

/-- Unconditional prefix centroid restriction at any assigned cluster `assign j`: because
`j ∈ clusterSet assign (assign j)`, restricting `prefixInitMeans h₂ assign X (assign j)` to its
first `z₁ + 1` columns always equals `lloydUpdateMeans (prefixFamily h₁ X) assign (assign j)`. -/
theorem prefixInitMeans_restrict_assign_eq {M k d n z₁ z₂ : ℕ}
    (h₁ : z₁ ≤ n) (h₂ : z₂ ≤ n) (h₁₂ : z₁ ≤ z₂)
    (assign : Fin M → Fin k) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (j : Fin M) :
    prefixMatrix h₁₂ (prefixInitMeans h₂ assign X (assign j)) =
      lloydUpdateMeans (prefixFamily h₁ X) assign (assign j) :=
  prefixInitMeans_restrict_eq h₁ h₂ h₁₂ assign X
    ⟨j, (mem_clusterSet_iff assign (assign j) j).mpr rfl⟩

/-- Incremental centroid initialization from horizon `z₁` to `z₂`: reuses `prevMeans` verbatim on
existing columns `c ≤ z₁` and averages only the newly arrived trajectory columns `z₁ < c ≤ z₂`
across `clusterSet assign l`. -/
@[expose] noncomputable def prefixInitMeansIncremental {M k d n z₁ z₂ : ℕ}
    (h₂ : z₂ ≤ n) (assign : Fin M → Fin k)
    (prevMeans : Fin k → Matrix (Fin d) (Fin (z₁ + 1)) ℝ)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (l : Fin k) :
    Matrix (Fin d) (Fin (z₂ + 1)) ℝ :=
  Matrix.of fun r c ↦
    if hc : (c : ℕ) ≤ z₁ then
      prevMeans l r ⟨c.1, Nat.lt_succ_of_le hc⟩
    else
      ((clusterSet assign l).card : ℝ)⁻¹ *
        ∑ j ∈ clusterSet assign l, X j r (prefixColIdx h₂ c)

lemma prefixInitMeansIncremental_def {M k d n z₁ z₂ : ℕ}
    (h₂ : z₂ ≤ n) (assign : Fin M → Fin k)
    (prevMeans : Fin k → Matrix (Fin d) (Fin (z₁ + 1)) ℝ)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (l : Fin k) :
    prefixInitMeansIncremental h₂ assign prevMeans X l =
      Matrix.of fun (r : Fin d) (c : Fin (z₂ + 1)) ↦
        if hc : (c : ℕ) ≤ z₁ then
          prevMeans l r ⟨c.1, Nat.lt_succ_of_le hc⟩
        else
          ((clusterSet assign l).card : ℝ)⁻¹ *
            ∑ j ∈ clusterSet assign l, X j r (prefixColIdx h₂ c) := rfl

@[simp, grind =]
lemma prefixInitMeansIncremental_apply {M k d n z₁ z₂ : ℕ}
    (h₂ : z₂ ≤ n) (assign : Fin M → Fin k)
    (prevMeans : Fin k → Matrix (Fin d) (Fin (z₁ + 1)) ℝ)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (l : Fin k) (r : Fin d) (c : Fin (z₂ + 1)) :
    prefixInitMeansIncremental h₂ assign prevMeans X l r c =
      if hc : (c : ℕ) ≤ z₁ then
        prevMeans l r ⟨c.1, Nat.lt_succ_of_le hc⟩
      else
        ((clusterSet assign l).card : ℝ)⁻¹ *
          ∑ j ∈ clusterSet assign l, X j r (prefixColIdx h₂ c) := rfl

/-- On previously observed columns `(c : ℕ) ≤ z₁`, `prefixInitMeansIncremental` reuses `prevMeans`
without summing over `Fin M`. -/
theorem prefixInitMeansIncremental_apply_le {M k d n z₁ z₂ : ℕ}
    (h₂ : z₂ ≤ n) (assign : Fin M → Fin k)
    (prevMeans : Fin k → Matrix (Fin d) (Fin (z₁ + 1)) ℝ)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (l : Fin k) (r : Fin d) {c : Fin (z₂ + 1)} (hc : (c : ℕ) ≤ z₁) :
    prefixInitMeansIncremental h₂ assign prevMeans X l r c =
      prevMeans l r ⟨c.1, Nat.lt_succ_of_le hc⟩ := by
  simp only [prefixInitMeansIncremental_apply, hc, ↓reduceDIte]

/-- On newly arrived columns `z₁ < (c : ℕ)`, `prefixInitMeansIncremental` averages the arrival
column across `clusterSet assign l`. -/
theorem prefixInitMeansIncremental_apply_gt {M k d n z₁ z₂ : ℕ}
    (h₂ : z₂ ≤ n) (assign : Fin M → Fin k)
    (prevMeans : Fin k → Matrix (Fin d) (Fin (z₁ + 1)) ℝ)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (l : Fin k) (r : Fin d) {c : Fin (z₂ + 1)} (hc : z₁ < (c : ℕ)) :
    prefixInitMeansIncremental h₂ assign prevMeans X l r c =
      ((clusterSet assign l).card : ℝ)⁻¹ *
        ∑ j ∈ clusterSet assign l, X j r (prefixColIdx h₂ c) := by
  simp only [prefixInitMeansIncremental_apply, not_le.mpr hc, ↓reduceDIte]

/-- **Equivalence of incremental and full-prefix centroid initialization**: on any nonempty cluster
`clusterSet assign l` whose stage-`z₁` mean matches `lloydUpdateMeans (prefixFamily h₁ X) assign l`,
averaging only the new columns `z₁ < c ≤ z₂` produces the exact full-prefix centroid
`prefixInitMeans h₂ assign X l`. -/
theorem prefixInitMeansIncremental_eq {M k d n z₁ z₂ : ℕ}
    (h₁ : z₁ ≤ n) (h₂ : z₂ ≤ n) (h₁₂ : z₁ ≤ z₂)
    (assign : Fin M → Fin k)
    (prevMeans : Fin k → Matrix (Fin d) (Fin (z₁ + 1)) ℝ)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) {l : Fin k}
    (hC : (clusterSet assign l).Nonempty)
    (hprev : prevMeans l = lloydUpdateMeans (prefixFamily h₁ X) assign l) :
    prefixInitMeansIncremental h₂ assign prevMeans X l = prefixInitMeans h₂ assign X l := by
  ext r c
  by_cases hc : (c : ℕ) ≤ z₁
  · rw [prefixInitMeansIncremental_apply_le h₂ assign prevMeans X l r hc, hprev]
    let i : Fin (z₁ + 1) := ⟨c.1, Nat.lt_succ_of_le hc⟩
    have hci : prefixColIdx h₁₂ i = c := by
      ext
      rfl
    rw [← prefixInitMeans_restrict_eq h₁ h₂ h₁₂ assign X hC, prefixMatrix_apply, hci]
  · rw [prefixInitMeansIncremental_apply_gt h₂ assign prevMeans X l r (not_le.mp hc),
      prefixInitMeans_apply, clusterMean_apply hC]
    rfl

/-- Unconditional equivalence of `prefixInitMeansIncremental` and `prefixInitMeans` at every
assigned cluster `assign j`. -/
theorem prefixInitMeansIncremental_assign_eq {M k d n z₁ z₂ : ℕ}
    (h₁ : z₁ ≤ n) (h₂ : z₂ ≤ n) (h₁₂ : z₁ ≤ z₂)
    (assign : Fin M → Fin k) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (j : Fin M) :
    prefixInitMeansIncremental h₂ assign (lloydUpdateMeans (prefixFamily h₁ X) assign) X
        (assign j) =
      prefixInitMeans h₂ assign X (assign j) :=
  prefixInitMeansIncremental_eq h₁ h₂ h₁₂ assign _ X
    ⟨j, (mem_clusterSet_iff assign (assign j) j).mpr rfl⟩ rfl

private lemma sum_fin_split_le_gt {z₁ z₂ : ℕ} (h₁₂ : z₁ ≤ z₂) (f : Fin (z₂ + 1) → ℝ) :
    (∑ c : Fin (z₂ + 1), f c) =
      (∑ i : Fin (z₁ + 1), f (prefixColIdx h₁₂ i)) +
        ∑ c ∈ Finset.univ.filter (fun c : Fin (z₂ + 1) ↦ z₁ < (c : ℕ)), f c := by
  have hpart : (∑ c : Fin (z₂ + 1), f c) =
      (∑ c ∈ Finset.univ.filter (fun c : Fin (z₂ + 1) ↦ (c : ℕ) ≤ z₁), f c) +
        ∑ c ∈ Finset.univ.filter (fun c : Fin (z₂ + 1) ↦ ¬ (c : ℕ) ≤ z₁), f c :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin (z₂ + 1) ↦ (c : ℕ) ≤ z₁) f).symm
  have hgt : Finset.univ.filter (fun c : Fin (z₂ + 1) ↦ ¬ (c : ℕ) ≤ z₁) =
      Finset.univ.filter (fun c : Fin (z₂ + 1) ↦ z₁ < (c : ℕ)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  have hle : (∑ i : Fin (z₁ + 1), f (prefixColIdx h₁₂ i)) =
      ∑ c ∈ Finset.univ.filter (fun c : Fin (z₂ + 1) ↦ (c : ℕ) ≤ z₁), f c := by
    refine Finset.sum_bij (fun i _ ↦ prefixColIdx h₁₂ i) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp i.isLt⟩
    · intro i₁ _ i₂ _ h
      exact prefixColIdx_injective h₁₂ h
    · intro c hc
      have hc_le : (c : ℕ) ≤ z₁ := (Finset.mem_filter.mp hc).2
      exact ⟨⟨c.1, Nat.lt_succ_of_le hc_le⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro _ _
      rfl
  rw [hpart, hgt, hle]

/-- **Exact WCSS horizon-extension residual identity**: for any fixed assignment `assign` and
`z₁ ≤ z₂ ≤ n`, extending the trajectories from `z₁` to `z₂` increases `lloydEnergy` by the exact
sum of squared residuals across the newly arrived columns `z₁ < c ≤ z₂`. -/
theorem prefixWCSS_extend_sub_eq {M k d n z₁ z₂ : ℕ}
    (h₁ : z₁ ≤ n) (h₂ : z₂ ≤ n) (h₁₂ : z₁ ≤ z₂)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (assign : Fin M → Fin k) :
    lloydEnergy (prefixFamily h₂ X) assign - lloydEnergy (prefixFamily h₁ X) assign =
      ∑ j : Fin M, ∑ r : Fin d,
        ∑ c ∈ Finset.univ.filter (fun c : Fin (z₂ + 1) ↦ z₁ < (c : ℕ)),
          (X j r (prefixColIdx h₂ c) - prefixInitMeans h₂ assign X (assign j) r c) ^ 2 := by
  rw [lloydEnergy_eq_sum_frobenius_sq, lloydEnergy_eq_sum_frobenius_sq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sum_fin_split_le_gt h₁₂]
  have hprefix_eq :
      (∑ i : Fin (z₁ + 1),
          ((prefixFamily h₂ X j - lloydUpdateMeans (prefixFamily h₂ X) assign (assign j)) r
            (prefixColIdx h₁₂ i)) ^ 2) =
        ∑ i : Fin (z₁ + 1),
          ((prefixFamily h₁ X j -
            lloydUpdateMeans (prefixFamily h₁ X) assign (assign j)) r i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm := congrArg (fun A ↦ A r i) (prefixInitMeans_restrict_assign_eq h₁ h₂ h₁₂ assign X j)
    simp only [prefixMatrix_apply, prefixInitMeans_def] at hm
    simp only [Matrix.sub_apply, prefixFamily_apply, prefixMatrix_apply, prefixColIdx_apply] at hm ⊢
    rw [hm]
    rfl
  rw [hprefix_eq, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Matrix.sub_apply, prefixFamily_apply, prefixMatrix_apply, prefixInitMeans_def]

/-- **Monotonicity of prefix WCSS under horizon extension**: for any fixed assignment `assign` and
`z₁ ≤ z₂ ≤ n`, `lloydEnergy (prefixFamily h₁ X) assign ≤ lloydEnergy (prefixFamily h₂ X) assign`. -/
theorem prefixWCSS_le_extend {M k d n z₁ z₂ : ℕ}
    (h₁ : z₁ ≤ n) (h₂ : z₂ ≤ n) (h₁₂ : z₁ ≤ z₂)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (assign : Fin M → Fin k) :
    lloydEnergy (prefixFamily h₁ X) assign ≤ lloydEnergy (prefixFamily h₂ X) assign := by
  have hsub := prefixWCSS_extend_sub_eq h₁ h₂ h₁₂ X assign
  have hnonneg : 0 ≤ ∑ j : Fin M, ∑ r : Fin d,
      ∑ c ∈ Finset.univ.filter (fun c : Fin (z₂ + 1) ↦ z₁ < (c : ℕ)),
        (X j r (prefixColIdx h₂ c) - prefixInitMeans h₂ assign X (assign j) r c) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Single re-classification stage of the *on-the-fly* algorithm at prefix horizon `z ≤ n`: runs
`iters` iterations of `lloydStep` on `prefixFamily hz X` starting from the previous stage's
assignment `assign` (whose first step uses the warm-start centroids `prefixInitMeans hz assign X`).
-/
@[expose] noncomputable def onTheFlyStageStep {M k d n z : ℕ} [NeZero k]
    (hz : z ≤ n) (iters : ℕ) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (assign : Fin M → Fin k) : Fin M → Fin k :=
  (lloydStep (prefixFamily hz X))^[iters] assign

lemma onTheFlyStageStep_def {M k d n z : ℕ} [NeZero k]
    (hz : z ≤ n) (iters : ℕ) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (assign : Fin M → Fin k) :
    onTheFlyStageStep hz iters X assign = (lloydStep (prefixFamily hz X))^[iters] assign := rfl

@[simp, grind =]
lemma onTheFlyStageStep_zero {M k d n z : ℕ} [NeZero k]
    (hz : z ≤ n) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (assign : Fin M → Fin k) :
    onTheFlyStageStep hz 0 X assign = assign := rfl

/-- One Lloyd iteration in `onTheFlyStageStep` performs conservative Voronoi reassignment
against the warm-start prefix centroids `prefixInitMeans hz assign X`. -/
theorem onTheFlyStageStep_one {M k d n z : ℕ} [NeZero k]
    (hz : z ≤ n) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (assign : Fin M → Fin k) :
    onTheFlyStageStep hz 1 X assign =
      lloydAssignConservative (prefixFamily hz X) assign (prefixInitMeans hz assign X) := rfl

/-- Iteration step formula for `onTheFlyStageStep`. -/
theorem onTheFlyStageStep_succ {M k d n z : ℕ} [NeZero k]
    (hz : z ≤ n) (iters : ℕ) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (assign : Fin M → Fin k) :
    onTheFlyStageStep hz (iters + 1) X assign =
      lloydStep (prefixFamily hz X) (onTheFlyStageStep hz iters X assign) :=
  Function.iterate_succ_apply' (lloydStep (prefixFamily hz X)) iters assign

/-- **Within-stage monotone WCSS descent**: running `onTheFlyStageStep hz iters X` never increases
`lloydEnergy (prefixFamily hz X)`. -/
theorem onTheFlyStageStep_energy_le {M k d n z : ℕ} [NeZero k]
    (hz : z ≤ n) (iters : ℕ) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (assign : Fin M → Fin k) :
    lloydEnergy (prefixFamily hz X) (onTheFlyStageStep hz iters X assign) ≤
      lloydEnergy (prefixFamily hz X) assign := by
  induction iters with
  | zero => exact le_rfl
  | succ t ih =>
    rw [onTheFlyStageStep_succ]
    exact (lloydEnergy_step_le (prefixFamily hz X) _).trans ih

/-- **Strict within-stage WCSS descent**: when `1 ≤ iters` and `assign` is not already a fixed point
of `lloydStep (prefixFamily hz X)`, `onTheFlyStageStep` strictly decreases `lloydEnergy`. -/
theorem onTheFlyStageStep_energy_lt_of_ne {M k d n z : ℕ} [NeZero k]
    (hz : z ≤ n) {iters : ℕ} (hiters : 1 ≤ iters)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) {assign : Fin M → Fin k}
    (hne : lloydStep (prefixFamily hz X) assign ≠ assign) :
    lloydEnergy (prefixFamily hz X) (onTheFlyStageStep hz iters X assign) <
      lloydEnergy (prefixFamily hz X) assign := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hiters
  have h1 : lloydEnergy (prefixFamily hz X) (lloydStep (prefixFamily hz X) assign) <
      lloydEnergy (prefixFamily hz X) assign :=
    lloydEnergy_step_lt_of_ne (prefixFamily hz X) hne
  have hr : onTheFlyStageStep hz (1 + r) X assign =
      onTheFlyStageStep hz r X (lloydStep (prefixFamily hz X) assign) := by
    rw [onTheFlyStageStep_def, onTheFlyStageStep_def, add_comm 1 r, Function.iterate_add_apply,
      Function.iterate_one]
  rw [hr]
  exact (onTheFlyStageStep_energy_le hz r X _).trans_lt h1

/-- Whenever `Fintype.card (Fin M → Fin k) ≤ iters`, `onTheFlyStageStep hz iters X assign` reaches a
Voronoi-stationary fixed point of `lloydStep (prefixFamily hz X)`. -/
theorem onTheFlyStageStep_fixed_of_card_le {M k d n z : ℕ} [NeZero k]
    (hz : z ≤ n) {iters : ℕ} (hiters : Fintype.card (Fin M → Fin k) ≤ iters)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (assign : Fin M → Fin k) :
    lloydStep (prefixFamily hz X) (onTheFlyStageStep hz iters X assign) =
      onTheFlyStageStep hz iters X assign := by
  obtain ⟨t, ht_le, ht_fix⟩ := exists_lloydStep_fixed (prefixFamily hz X) assign
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (ht_le.trans hiters)
  have hstay : ∀ s : ℕ,
      (lloydStep (prefixFamily hz X))^[t + s] assign =
        (lloydStep (prefixFamily hz X))^[t] assign := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [← add_assoc, Function.iterate_succ_apply', ih, ht_fix]
  rw [onTheFlyStageStep_def, hstay r, ht_fix]

/-- Multi-stage *on-the-fly-$\alpha$* clustering schedule across checkpoints
`z = α, 2 * α, ..., m * α` (`m * α ≤ n`), executing `iters` iterations of `onTheFlyStageStep` at
each checkpoint starting from initial assignment `assign₀`. -/
@[expose] noncomputable def onTheFlySchedule {M k d n : ℕ} [NeZero k] (α : ℕ) :
    (m : ℕ) → (iters : ℕ) → (m * α ≤ n) →
      (Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) → (Fin M → Fin k) → (Fin M → Fin k)
  | 0, _, _, _, assign₀ => assign₀
  | s + 1, iters, hs, X, assign₀ =>
    onTheFlyStageStep hs iters X
      (onTheFlySchedule α s iters
        ((Nat.mul_le_mul_right α (Nat.le_succ s)).trans hs) X assign₀)

@[simp, grind =]
lemma onTheFlySchedule_zero {M k d n : ℕ} [NeZero k] (α iters : ℕ) (h0 : 0 * α ≤ n)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (assign₀ : Fin M → Fin k) :
    onTheFlySchedule α 0 iters h0 X assign₀ = assign₀ := rfl

@[simp, grind =]
lemma onTheFlySchedule_succ {M k d n : ℕ} [NeZero k] (α s iters : ℕ)
    (hs : (s + 1) * α ≤ n) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (assign₀ : Fin M → Fin k) :
    onTheFlySchedule α (s + 1) iters hs X assign₀ =
      onTheFlyStageStep hs iters X
        (onTheFlySchedule α s iters
          ((Nat.mul_le_mul_right α (Nat.le_succ s)).trans hs) X assign₀) := rfl

/-- Between checkpoint `s * α` and the arrival of the next `α` trajectory columns at `(s + 1) * α`
(prior to re-classification), the prefix WCSS of the stage-`s` assignment increases monotonically.
-/
theorem onTheFlySchedule_stage_extend_le {M k d n : ℕ} [NeZero k]
    (α s iters : ℕ) (hs : (s + 1) * α ≤ n)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (assign₀ : Fin M → Fin k) :
    let hs' : s * α ≤ n := (Nat.mul_le_mul_right α (Nat.le_succ s)).trans hs
    lloydEnergy (prefixFamily hs' X) (onTheFlySchedule α s iters hs' X assign₀) ≤
      lloydEnergy (prefixFamily hs X) (onTheFlySchedule α s iters hs' X assign₀) := by
  intro hs'
  exact prefixWCSS_le_extend hs' hs (Nat.mul_le_mul_right α (Nat.le_succ s)) X _

/-- **Within-stage energy descent along `onTheFlySchedule`**: at checkpoint `(s + 1) * α`,
running stage `s + 1` monotonically decreases `lloydEnergy (prefixFamily hs X)` relative to the
stage-`s` assignment evaluated on the extended prefix `prefixFamily hs X`. -/
theorem onTheFlySchedule_stage_energy_le {M k d n : ℕ} [NeZero k]
    (α s iters : ℕ) (hs : (s + 1) * α ≤ n)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (assign₀ : Fin M → Fin k) :
    lloydEnergy (prefixFamily hs X) (onTheFlySchedule α (s + 1) iters hs X assign₀) ≤
      lloydEnergy (prefixFamily hs X)
        (onTheFlySchedule α s iters
          ((Nat.mul_le_mul_right α (Nat.le_succ s)).trans hs) X assign₀) := by
  rw [onTheFlySchedule_succ]
  exact onTheFlyStageStep_energy_le hs iters X _

end OnTheFlyAlgorithm

/-! ### 3. Computational Complexity Identities and Bounds -/

section ComplexityBounds

/-- Cumulative per-iteration distance-evaluation cost
$\sum_{i=1}^m M k d \alpha i$ across `m` re-classification checkpoints of *on-the-fly-$\alpha$*,
where stage `i` processes $M$ trajectories against $k$ centroids of length $d \alpha i$. -/
@[expose] def onTheFlyOps (M k d α m : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 m, M * k * d * α * i

lemma onTheFlyOps_def (M k d α : ℕ) :
    onTheFlyOps M k d α = fun m ↦ ∑ i ∈ Finset.Icc 1 m, M * k * d * α * i := rfl

@[simp, grind =]
lemma onTheFlyOps_apply (M k d α m : ℕ) :
    onTheFlyOps M k d α m = ∑ i ∈ Finset.Icc 1 m, M * k * d * α * i := rfl

private lemma two_mul_sum_Icc_one (m : ℕ) :
    2 * (∑ i ∈ Finset.Icc 1 m, i) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ s ih =>
    have hsplit : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : s + 1 ∉ Finset.Icc 1 s := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, mul_add, ih]; ring

/-- Exact natural-number doubling identity:
`2 * onTheFlyOps M k d α m = M * k * d * α * (m * (m + 1))`. -/
theorem two_mul_onTheFlyOps_eq (M k d α m : ℕ) :
    2 * onTheFlyOps M k d α m = M * k * d * α * (m * (m + 1)) := by
  rw [onTheFlyOps_apply, ← Finset.mul_sum]
  calc 2 * (M * k * d * α * ∑ i ∈ Finset.Icc 1 m, i)
      = M * k * d * α * (2 * ∑ i ∈ Finset.Icc 1 m, i) := by ring
    _ = M * k * d * α * (m * (m + 1)) := by rw [two_mul_sum_Icc_one]

/-- **Closed-form natural-number identity for `onTheFlyOps`**:
`onTheFlyOps M k d α m = M * k * d * α * (m * (m + 1) / 2)`. -/
theorem onTheFlyOps_eq (M k d α m : ℕ) :
    onTheFlyOps M k d α m = M * k * d * α * (m * (m + 1) / 2) := by
  rw [onTheFlyOps_apply, ← Finset.mul_sum]
  congr 1
  have htwo := two_mul_sum_Icc_one m
  omega

/-- **Closed-form real identity for `onTheFlyOps`**:
`(onTheFlyOps M k d α m : ℝ) = (M : ℝ) * k * d * α * (m * (m + 1) / 2)`. -/
theorem onTheFlyOps_cast_real_eq (M k d α m : ℕ) :
    (onTheFlyOps M k d α m : ℝ) = (M : ℝ) * k * d * α * (m * (m + 1) / 2) := by
  have h2 : (2 : ℝ) * (onTheFlyOps M k d α m : ℝ) =
      (M : ℝ) * k * d * α * ((m : ℝ) * (m + 1)) := by
    exact_mod_cast two_mul_onTheFlyOps_eq M k d α m
  linarith

/-- Exact real expression for `onTheFlyOps` in terms of `n = m * α` with `1 ≤ α`:
`(onTheFlyOps M k d α m : ℝ) = (1 / 2 : ℝ) * M * k * d * n * (n / α + 1)`. -/
theorem onTheFlyOps_real_eq_of_mul {M k d α m n : ℕ} (hα : 1 ≤ α) (hn : n = m * α) :
    (onTheFlyOps M k d α m : ℝ) = (1 / 2 : ℝ) * M * k * d * n * ((n : ℝ) / α + 1) := by
  have hα_pos : (0 : ℝ) < α := by exact_mod_cast hα
  have hnR : (n : ℝ) = (m : ℝ) * α := by exact_mod_cast hn
  have hdiv : (n : ℝ) / α = m := by rw [hnR, mul_div_cancel_right₀ (m : ℝ) hα_pos.ne']
  rw [onTheFlyOps_cast_real_eq, hdiv, hnR]; ring

/-- **Quadratic-over-batch complexity bound $O(M k d n^2 / \alpha)$**: when `n = m * α` with
`1 ≤ α` and `1 ≤ m`, `(onTheFlyOps M k d α m : ℝ) ≤ (M : ℝ) * k * d * ((n : ℝ) ^ 2 / α)`. -/
theorem onTheFlyOps_real_le {M k d α m n : ℕ} (hα : 1 ≤ α) (hm : 1 ≤ m) (hn : n = m * α) :
    (onTheFlyOps M k d α m : ℝ) ≤ (M : ℝ) * k * d * ((n : ℝ) ^ 2 / α) := by
  have hα_pos : (0 : ℝ) < α := by exact_mod_cast hα
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (n : ℝ) = (m : ℝ) * α := by exact_mod_cast hn
  have hdiv : (n : ℝ) / α = m := by rw [hnR, mul_div_cancel_right₀ (m : ℝ) hα_pos.ne']
  have hpref : 0 ≤ (1 / 2 : ℝ) * M * k * d * n := by positivity
  calc (onTheFlyOps M k d α m : ℝ)
      = (1 / 2 : ℝ) * M * k * d * n * ((n : ℝ) / α + 1) := onTheFlyOps_real_eq_of_mul hα hn
    _ ≤ (1 / 2 : ℝ) * M * k * d * n * (2 * ((n : ℝ) / α)) :=
        mul_le_mul_of_nonneg_left (by linarith) hpref
    _ = (M : ℝ) * k * d * ((n : ℝ) ^ 2 / α) := by ring

/-- Exact operation count for *on-the-fly-1* (`α = 1`, `m = n`):
`onTheFlyOps M k d 1 n = M * k * d * (n * (n + 1) / 2)`. -/
theorem onTheFlyOne_ops_eq (M k d n : ℕ) :
    onTheFlyOps M k d 1 n = M * k * d * (n * (n + 1) / 2) := by
  rw [onTheFlyOps_eq, mul_one]

/-- Quadratic $O(M k d n^2)$ upper bound for *on-the-fly-1* when `1 ≤ n`:
`(onTheFlyOps M k d 1 n : ℝ) ≤ (M : ℝ) * k * d * (n : ℝ) ^ 2`. -/
theorem onTheFlyOne_ops_le (M k d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (onTheFlyOps M k d 1 n : ℝ) ≤ (M : ℝ) * k * d * (n : ℝ) ^ 2 := by
  have h := onTheFlyOps_real_le (M := M) (k := k) (d := d) (le_rfl : 1 ≤ 1) hn (Nat.mul_one n).symm
  simpa using h

/-- **Linear-regime $O(M k d n)$ complexity bound**: choosing `α` as at least a fixed positive
fraction `c * n ≤ α` (`0 < c`, `1 ≤ α`, `n = m * α`) yields linear scaling in `n`:
`(onTheFlyOps M k d α m : ℝ) ≤ ((1 / c + 1) / 2) * M * k * d * n`. -/
theorem onTheFlyLinear_ops_le {M k d α m n : ℕ} {c : ℝ}
    (hα : 1 ≤ α) (hc : 0 < c) (hcn : c * (n : ℝ) ≤ α) (hn : n = m * α) :
    (onTheFlyOps M k d α m : ℝ) ≤ ((1 / c + 1) / 2) * M * k * d * n := by
  have hα_pos : (0 : ℝ) < α := by exact_mod_cast hα
  have hratio : (n : ℝ) / α ≤ 1 / c := by
    rw [div_le_div_iff₀ hα_pos hc]
    linarith
  have hpref : 0 ≤ (1 / 2 : ℝ) * M * k * d * n := by positivity
  calc (onTheFlyOps M k d α m : ℝ)
      = (1 / 2 : ℝ) * M * k * d * n * ((n : ℝ) / α + 1) :=
        onTheFlyOps_real_eq_of_mul hα hn
    _ ≤ (1 / 2 : ℝ) * M * k * d * n * (1 / c + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hpref
    _ = ((1 / c + 1) / 2) * M * k * d * n := by ring

end ComplexityBounds

/-! ### 4. Non-Vacuity Witness: Horizon Extension Changes Optimal 2-Means Partition -/

section NonVacuityWitness

private lemma lloydEnergy_comp_equiv {M k d m : ℕ}
    (Y : Fin M → Matrix (Fin d) (Fin (m + 1)) ℝ) (assign : Fin M → Fin k)
    (e : Fin k ≃ Fin k) :
    lloydEnergy Y (e ∘ assign) = lloydEnergy Y assign := by
  rw [lloydEnergy_eq_sum_frobenius_sq, lloydEnergy_eq_sum_frobenius_sq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hset : clusterSet (e ∘ assign) (e (assign j)) = clusterSet assign (assign j) := by
    ext j'
    simp only [mem_clusterSet_iff, Function.comp_apply, e.injective.eq_iff]
  simp only [Function.comp_apply, lloydUpdateMeans_apply, hset]

private lemma trajClusterWCSS_singleton {M d m : ℕ}
    (Y : Fin M → Matrix (Fin d) (Fin (m + 1)) ℝ) (j₀ : Fin M) :
    trajClusterWCSS {j₀} Y (clusterMean {j₀} Y) = 0 := by
  rw [trajClusterWCSS_apply, Finset.sum_singleton,
    clusterMean_eq_smul_sum (Finset.singleton_nonempty j₀)]; simp

private lemma trajClusterWCSS_pair {M d m : ℕ}
    (Y : Fin M → Matrix (Fin d) (Fin (m + 1)) ℝ) {j₁ j₂ : Fin M} (hne : j₁ ≠ j₂) :
    trajClusterWCSS {j₁, j₂} Y (clusterMean {j₁, j₂} Y) = (1 / 2 : ℝ) * ‖Y j₁ - Y j₂‖ ^ 2 := by
  have hmean : clusterMean {j₁, j₂} Y = (2 : ℝ)⁻¹ • (Y j₁ + Y j₂) := by
    rw [clusterMean_eq_smul_sum ⟨j₁, by simp⟩, Finset.card_pair hne, Finset.sum_pair hne]; norm_num
  have hd1 : Y j₁ - (2 : ℝ)⁻¹ • (Y j₁ + Y j₂) = (2 : ℝ)⁻¹ • (Y j₁ - Y j₂) := by
    ext r c; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hd2 : Y j₂ - (2 : ℝ)⁻¹ • (Y j₁ + Y j₂) = -((2 : ℝ)⁻¹ • (Y j₁ - Y j₂)) := by
    ext r c
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [trajClusterWCSS_apply, Finset.sum_pair hne, hmean, hd1, hd2, norm_neg, norm_smul]
  norm_num; ring

private lemma lloydEnergy_fin3_pair_singleton {d m : ℕ}
    (Y : Fin 3 → Matrix (Fin d) (Fin (m + 1)) ℝ) {assign : Fin 3 → Fin 2}
    {j₁ j₂ j₃ : Fin 3} (h12 : j₁ ≠ j₂)
    (hc0 : clusterSet assign 0 = {j₁, j₂}) (hc1 : clusterSet assign 1 = {j₃}) :
    lloydEnergy Y assign = (1 / 2 : ℝ) * ‖Y j₁ - Y j₂‖ ^ 2 := by
  rw [lloydEnergy_apply, trajPartitionWCSS_apply, Fin.sum_univ_two, lloydUpdateMeans_apply,
    lloydUpdateMeans_apply, hc0, hc1, trajClusterWCSS_pair Y h12, trajClusterWCSS_singleton Y j₃,
    add_zero]

private lemma lloydEnergy_fin3_singleton_pair {d m : ℕ}
    (Y : Fin 3 → Matrix (Fin d) (Fin (m + 1)) ℝ) {assign : Fin 3 → Fin 2}
    {j₁ j₂ j₃ : Fin 3} (h23 : j₂ ≠ j₃)
    (hc0 : clusterSet assign 0 = {j₁}) (hc1 : clusterSet assign 1 = {j₂, j₃}) :
    lloydEnergy Y assign = (1 / 2 : ℝ) * ‖Y j₂ - Y j₃‖ ^ 2 := by
  rw [lloydEnergy_apply, trajPartitionWCSS_apply, Fin.sum_univ_two, lloydUpdateMeans_apply,
    lloydUpdateMeans_apply, hc0, hc1, trajClusterWCSS_singleton Y j₁, trajClusterWCSS_pair Y h23,
    zero_add]

private lemma lloydEnergy_fin3_const_zero_ge_pair {d m : ℕ}
    (Y : Fin 3 → Matrix (Fin d) (Fin (m + 1)) ℝ) {j₁ j₂ : Fin 3} (h12 : j₁ ≠ j₂) :
    (1 / 2 : ℝ) * ‖Y j₁ - Y j₂‖ ^ 2 ≤ lloydEnergy Y (fun _ : Fin 3 ↦ (0 : Fin 2)) := by
  let c0 : Fin 3 → Fin 2 := fun _ ↦ 0
  let μ := clusterMean (clusterSet c0 0) Y
  have hle_cent := trajClusterWCSS_centroid_le {j₁, j₂} Y μ
  have hsub : ({j₁, j₂} : Finset (Fin 3)) ⊆ clusterSet c0 0 := fun _ _ ↦ by simp [c0]
  have hle_sub : trajClusterWCSS {j₁, j₂} Y μ ≤ trajClusterWCSS (clusterSet c0 0) Y μ := by
    rw [trajClusterWCSS_apply, trajClusterWCSS_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have henergy : lloydEnergy Y c0 = trajClusterWCSS (clusterSet c0 0) Y μ +
      trajClusterWCSS (clusterSet c0 1) Y (lloydUpdateMeans Y c0 1) := by
    rw [lloydEnergy_apply, trajPartitionWCSS_apply, Fin.sum_univ_two, lloydUpdateMeans_apply]
  have hnonneg := trajClusterWCSS_nonneg (clusterSet c0 1) Y (lloydUpdateMeans Y c0 1)
  rw [← trajClusterWCSS_pair Y h12]; linarith

private lemma lloydEnergy_fin3_ge_min_pairs {d m : ℕ}
    (Y : Fin 3 → Matrix (Fin d) (Fin (m + 1)) ℝ) {B : ℝ}
    (h01 : B ≤ (1 / 2 : ℝ) * ‖Y 0 - Y 1‖ ^ 2) (h02 : B ≤ (1 / 2 : ℝ) * ‖Y 0 - Y 2‖ ^ 2)
    (h12 : B ≤ (1 / 2 : ℝ) * ‖Y 1 - Y 2‖ ^ 2) (assign : Fin 3 → Fin 2) :
    B ≤ lloydEnergy Y assign := by
  let assign₁ : Fin 3 → Fin 2 := fun j ↦ if j = 2 then 1 else 0
  let assign₂ : Fin 3 → Fin 2 := fun j ↦ if j = 0 then 0 else 1
  let assignMid : Fin 3 → Fin 2 := fun j ↦ if j = 1 then 1 else 0
  have hfin2 : ∀ l : Fin 2, l = 0 ∨ l = 1 := fun l ↦ by fin_cases l <;> simp
  obtain ⟨assign', ha0, heq⟩ : ∃ assign' : Fin 3 → Fin 2,
      assign' 0 = 0 ∧ lloydEnergy Y assign' = lloydEnergy Y assign := by
    rcases hfin2 (assign 0) with h0 | h0
    · exact ⟨assign, h0, rfl⟩
    · exact ⟨Equiv.swap 0 1 ∘ assign, by simp [h0], lloydEnergy_comp_equiv Y assign _⟩
  rw [← heq]
  rcases hfin2 (assign' 1) with ha1 | ha1 <;> rcases hfin2 (assign' 2) with ha2 | ha2
  · have hconst : assign' = fun _ : Fin 3 ↦ (0 : Fin 2) := by
      funext j; fin_cases j <;> simp [ha0, ha1, ha2]
    rw [hconst]; exact h01.trans (lloydEnergy_fin3_const_zero_ge_pair Y (by decide))
  · have heqA : assign' = assign₁ := by funext j; fin_cases j <;> simp [assign₁, ha0, ha1, ha2]
    have hc0 : clusterSet assign₁ 0 = {0, 1} := by ext j; fin_cases j <;> simp [assign₁]
    have hc1 : clusterSet assign₁ 1 = {2} := by ext j; fin_cases j <;> simp [assign₁]
    rwa [heqA, lloydEnergy_fin3_pair_singleton Y (by decide) hc0 hc1]
  · have heqM : assign' = assignMid := by funext j; fin_cases j <;> simp [assignMid, ha0, ha1, ha2]
    have hc0 : clusterSet assignMid 0 = {0, 2} := by ext j; fin_cases j <;> simp [assignMid]
    have hc1 : clusterSet assignMid 1 = {1} := by ext j; fin_cases j <;> simp [assignMid]
    rwa [heqM, lloydEnergy_fin3_pair_singleton Y (by decide) hc0 hc1]
  · have heqB : assign' = assign₂ := by funext j; fin_cases j <;> simp [assign₂, ha0, ha1, ha2]
    have hc0 : clusterSet assign₂ 0 = {0} := by ext j; fin_cases j <;> simp [assign₂]
    have hc1 : clusterSet assign₂ 1 = {1, 2} := by ext j; fin_cases j <;> simp [assign₂]
    rwa [heqB, lloydEnergy_fin3_singleton_pair Y (by decide) hc0 hc1]

private lemma norm_sub_clusterMean_pair_sq {M d m : ℕ}
    (Y : Fin M → Matrix (Fin d) (Fin (m + 1)) ℝ) {j₁ j₂ : Fin M} (h12 : j₁ ≠ j₂) (j₃ : Fin M) :
    ‖Y j₃ - clusterMean {j₁, j₂} Y‖ ^ 2 =
      (1 / 2 : ℝ) * ‖Y j₁ - Y j₃‖ ^ 2 + (1 / 2 : ℝ) * ‖Y j₂ - Y j₃‖ ^ 2 -
        (1 / 4 : ℝ) * ‖Y j₁ - Y j₂‖ ^ 2 := by
  have hmean : clusterMean {j₁, j₂} Y = (2 : ℝ)⁻¹ • (Y j₁ + Y j₂) := by
    rw [clusterMean_eq_smul_sum ⟨j₁, by simp⟩, Finset.card_pair h12, Finset.sum_pair h12]
    norm_num
  rw [hmean]
  simp only [frobenius_norm_sq_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

private lemma lloydStep_fin3_eq_self_of_pair_singleton {d m : ℕ}
    (Y : Fin 3 → Matrix (Fin d) (Fin (m + 1)) ℝ) {assign : Fin 3 → Fin 2}
    {l₁ l₂ : Fin 2} {j₁ j₂ j₃ : Fin 3} (hl : l₁ ≠ l₂) (h12 : j₁ ≠ j₂)
    (hcov : ∀ j : Fin 3, j = j₁ ∨ j = j₂ ∨ j = j₃)
    (hc_pair : clusterSet assign l₁ = {j₁, j₂}) (hc_sing : clusterSet assign l₂ = {j₃})
    (hlt1 : (1 / 4 : ℝ) * ‖Y j₁ - Y j₂‖ ^ 2 < ‖Y j₁ - Y j₃‖ ^ 2)
    (hlt2 : (1 / 4 : ℝ) * ‖Y j₁ - Y j₂‖ ^ 2 < ‖Y j₂ - Y j₃‖ ^ 2) :
    lloydStep Y assign = assign := by
  have ha1 : assign j₁ = l₁ := (mem_clusterSet_iff assign l₁ j₁).mp (by simp [hc_pair])
  have ha2 : assign j₂ = l₁ := (mem_clusterSet_iff assign l₁ j₂).mp (by simp [hc_pair])
  have ha3 : assign j₃ = l₂ := (mem_clusterSet_iff assign l₂ j₃).mp (by simp [hc_sing])
  have hmean_sing : clusterMean {j₃} Y = Y j₃ := by
    rw [clusterMean_eq_smul_sum ⟨j₃, by simp⟩, Finset.card_singleton, Finset.sum_singleton]
    simp
  have hl_cases : ∀ l : Fin 2, l = l₁ ∨ l = l₂ := fun l ↦ by
    fin_cases l <;> fin_cases l₁ <;> fin_cases l₂ <;> simp_all
  have hnn : 0 ≤ ‖Y j₁ - Y j₂‖ ^ 2 := sq_nonneg _
  funext j
  rw [lloydStep_apply]
  refine lloydAssignConservative_eq_self_of_le Y assign _ fun l ↦ ?_
  have hsq : ‖Y j - lloydUpdateMeans Y assign (assign j)‖ ^ 2 ≤
      ‖Y j - lloydUpdateMeans Y assign l‖ ^ 2 := by
    rcases hl_cases l with hl' | hl' <;> rcases hcov j with hj | hj | hj
    · rw [hl', hj, ha1]
    · rw [hl', hj, ha2]
    · rw [hl', hj, ha3, lloydUpdateMeans_apply, lloydUpdateMeans_apply, hc_sing, hc_pair,
        hmean_sing, sub_self, norm_zero, zero_pow two_ne_zero,
        norm_sub_clusterMean_pair_sq Y h12 j₃]
      linarith
    · rw [hl', hj, ha1, lloydUpdateMeans_apply, lloydUpdateMeans_apply, hc_pair, hc_sing,
        hmean_sing, norm_sub_clusterMean_pair_sq Y h12 j₁, sub_self, norm_zero,
        zero_pow two_ne_zero, norm_sub_rev (Y j₂) (Y j₁)]
      linarith
    · rw [hl', hj, ha2, lloydUpdateMeans_apply, lloydUpdateMeans_apply, hc_pair, hc_sing,
        hmean_sing, norm_sub_clusterMean_pair_sq Y h12 j₂, sub_self, norm_zero,
        zero_pow two_ne_zero]
      linarith
    · rw [hl', hj, ha3]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

private lemma coordOne_fin2_eq_inner_fly (p : EuclideanSpace ℝ (Fin 2)) :
    p 1 = ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

private noncomputable def witnessRate (t : ℝ) : ℝ :=
  6 * Real.pi * Real.sin ((Real.pi / 2) * t) - 5 * Real.pi * Real.sin (Real.pi * t)

private noncomputable def witnessProfile (t : ℝ) : ℝ :=
  12 * (1 - Real.cos ((Real.pi / 2) * t)) - 5 * (1 - Real.cos (Real.pi * t))

private noncomputable def witnessVel (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (witnessRate t * Real.sin ((Real.pi / 2) * p 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private noncomputable def witnessInit : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![12, 1 / 3]]

private def witnessAssignOne : Fin 3 → Fin 2 := fun j ↦ if j = 2 then 1 else 0

private def witnessAssignTwo : Fin 3 → Fin 2 := fun j ↦ if j = 0 then 0 else 1

private noncomputable def witnessTraj : Fin 3 → Matrix (Fin 2) (Fin 4) ℝ :=
  fun j ↦ trajectoryMatrixGlobal witnessVel 0 3 3 (witnessInit j)

private noncomputable def witnessEntry (j : Fin 3) (r : Fin 2) (c : Fin 4) : ℝ :=
  match j.1, r.1, c.1 with
  | 0, _, _ => 0
  | 1, 0, 0 => 0
  | 1, 0, 1 => 2
  | 1, 0, 2 => 24
  | 1, 0, _ => 2
  | 1, _, _ => 1
  | _, 0, 0 => 12
  | _, 0, 1 => 13
  | _, 0, 2 => 24
  | _, 0, _ => 13
  | _, _, _ => 1 / 3

private lemma contDiff_witnessVel : ContDiff ℝ ∞ (Function.uncurry witnessVel) := by
  have hf_smooth : ContDiff ℝ ∞ witnessRate :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).sub
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hfun : Function.uncurry witnessVel = fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (witnessRate q.1 * Real.sin ((Real.pi / 2) * L q.2)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    funext ⟨t, p⟩
    have hLp : L p = p 1 := (coordOne_fin2_eq_inner_fly p).symm
    simp [witnessVel, hLp]
  rw [hfun]
  have h1 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ witnessRate q.1 :=
    hf_smooth.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      Real.sin ((Real.pi / 2) * L q.2) :=
    Real.contDiff_sin.comp (contDiff_const.mul (L.contDiff.comp contDiff_snd))
  exact (h1.mul h2).smul contDiff_const

private lemma lipschitz_witnessVel (t : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖witnessVel t p - witnessVel t q‖ ≤ (11 * Real.pi * (Real.pi / 2)) * ‖p - q‖ := by
  have hB : (0 : ℝ) ≤ 11 * Real.pi := by positivity
  have hf_bound : |witnessRate t| ≤ 11 * Real.pi := by
    have ha : |6 * Real.pi * Real.sin ((Real.pi / 2) * t)| ≤ 6 * Real.pi := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 6 * Real.pi)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have hb : |5 * Real.pi * Real.sin (Real.pi * t)| ≤ 5 * Real.pi := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 5 * Real.pi)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    calc |witnessRate t|
        ≤ |6 * Real.pi * Real.sin ((Real.pi / 2) * t)| +
            |5 * Real.pi * Real.sin (Real.pi * t)| := abs_sub _ _
      _ ≤ 6 * Real.pi + 5 * Real.pi := add_le_add ha hb
      _ = 11 * Real.pi := by ring
  have he0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hsub : witnessVel t p - witnessVel t q =
      (witnessRate t * (Real.sin ((Real.pi / 2) * p 1) - Real.sin ((Real.pi / 2) * q 1))) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    simp only [witnessVel, ← sub_smul]
    congr 1
    ring
  rw [hsub, norm_smul, he0, mul_one, Real.norm_eq_abs, abs_mul]
  have hsin : |Real.sin ((Real.pi / 2) * p 1) - Real.sin ((Real.pi / 2) * q 1)| ≤
      (Real.pi / 2) * ‖p - q‖ := by
    have h1 : |Real.sin ((Real.pi / 2) * p 1) - Real.sin ((Real.pi / 2) * q 1)| ≤
        |(Real.pi / 2) * p 1 - (Real.pi / 2) * q 1| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        Real.lipschitzWith_sin.dist_le_mul ((Real.pi / 2) * p 1) ((Real.pi / 2) * q 1)
    have h2 : |(Real.pi / 2) * p 1 - (Real.pi / 2) * q 1| = (Real.pi / 2) * |p 1 - q 1| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have h3 : |p 1 - q 1| ≤ ‖p - q‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p - q) 1
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (by positivity))
  calc |witnessRate t| * |Real.sin ((Real.pi / 2) * p 1) - Real.sin ((Real.pi / 2) * q 1)|
      ≤ (11 * Real.pi) * ((Real.pi / 2) * ‖p - q‖) :=
        mul_le_mul hf_bound hsin (abs_nonneg _) hB
    _ = (11 * Real.pi * (Real.pi / 2)) * ‖p - q‖ := by ring

private lemma nonautFlowGlobal_witnessVel (p₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ODE.nonautFlowGlobal witnessVel 0 p₀ t =
      p₀ + (witnessProfile t * Real.sin ((Real.pi / 2) * p₀ 1)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  have hF_deriv : ∀ r : ℝ, HasDerivAt witnessProfile (witnessRate r) r := fun r ↦ by
    have hlin1 : HasDerivAt (fun s ↦ (Real.pi / 2) * s) (Real.pi / 2) r := by
      simpa using (hasDerivAt_id r).const_mul (Real.pi / 2)
    have hcos1 : HasDerivAt (fun s ↦ Real.cos ((Real.pi / 2) * s))
        (-Real.sin ((Real.pi / 2) * r) * (Real.pi / 2)) r :=
      (Real.hasDerivAt_cos ((Real.pi / 2) * r)).comp r hlin1
    have hpart1 := ((hasDerivAt_const r (1 : ℝ)).sub hcos1).const_mul 12
    have hlin2 : HasDerivAt (fun s ↦ Real.pi * s) Real.pi r := by
      simpa using (hasDerivAt_id r).const_mul Real.pi
    have hcos2 : HasDerivAt (fun s ↦ Real.cos (Real.pi * s))
        (-Real.sin (Real.pi * r) * Real.pi) r :=
      (Real.hasDerivAt_cos (Real.pi * r)).comp r hlin2
    have hpart2 := ((hasDerivAt_const r (1 : ℝ)).sub hcos2).const_mul 5
    convert hpart1.sub hpart2 using 1
    · rfl
    · rw [witnessRate]; ring
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ p₀ + (witnessProfile r * Real.sin ((Real.pi / 2) * p₀ 1)) • e₀
  have hγ0 : γ 0 = p₀ := by simp [γ, witnessProfile]
  have hγ_deriv : ∀ r : ℝ, HasDerivAt γ (witnessVel r (γ r)) r := fun r ↦ by
    have hcoord : γ r 1 = p₀ 1 := by simp [γ, e₀, PiLp.add_apply, PiLp.smul_apply]
    have hvec : HasDerivAt γ ((witnessRate r * Real.sin ((Real.pi / 2) * p₀ 1)) • e₀) r :=
      (((hF_deriv r).mul_const _).smul_const e₀).const_add p₀
    simpa [witnessVel, e₀, hcoord] using hvec
  exact (ODE.eq_nonautFlowGlobal_of_hasDerivAt contDiff_witnessVel.continuous
    lipschitz_witnessVel hγ0 hγ_deriv t).symm

private lemma witnessTraj_apply (j : Fin 3) (r : Fin 2) (c : Fin 4) :
    witnessTraj j r c = witnessEntry j r c := by
  have hF0 : witnessProfile 0 = 0 := by simp [witnessProfile]
  have hF1 : witnessProfile 1 = 2 := by
    simp only [witnessProfile, mul_one, Real.cos_pi_div_two, Real.cos_pi]; norm_num
  have hF2 : witnessProfile 2 = 24 := by
    simp only [witnessProfile, show (Real.pi / 2) * (2 : ℝ) = Real.pi by ring,
      show Real.pi * (2 : ℝ) = 2 * Real.pi by ring, Real.cos_pi, Real.cos_two_pi]
    norm_num
  have hF3 : witnessProfile 3 = 2 := by
    simp only [witnessProfile, show (Real.pi / 2) * (3 : ℝ) = Real.pi / 2 + Real.pi by ring,
      show Real.pi * (3 : ℝ) = Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_pi, Real.cos_pi_div_two, Real.cos_pi]
    norm_num
  have ht0 : timeGrid 0 3 3 0 = 0 := by simp [timeGrid_apply]
  have ht1 : timeGrid 0 3 3 1 = 1 := by simp [timeGrid_apply]
  have ht2 : timeGrid 0 3 3 2 = 2 := by simp [timeGrid_apply]
  have ht3 : timeGrid 0 3 3 3 = 3 := by simp [timeGrid_apply]
  have he0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
  have he1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
  have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> simp
  rw [witnessTraj, trajectoryMatrixGlobal_apply, nonautFlowGlobal_witnessVel,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases hj with rfl | rfl | rfl
  · have hs0 : Real.sin ((Real.pi / 2) * (witnessInit 0) 1) = 0 := by simp [witnessInit]
    have hx0 : (witnessInit 0) r = 0 := by rcases hr with rfl | rfl <;> simp [witnessInit]
    rw [hs0, hx0, mul_zero, zero_mul, add_zero]
    rfl
  · rcases hr with rfl | rfl
    · have hs1 : Real.sin ((Real.pi / 2) * (witnessInit 1) 1) = 1 := by simp [witnessInit]
      have hx10 : (witnessInit 1) 0 = 0 := by simp [witnessInit]
      rw [hs1, hx10, he0, zero_add, mul_one, mul_one]
      rcases hc with rfl | rfl | rfl | rfl
      · rw [ht0, hF0]; rfl
      · rw [ht1, hF1]; rfl
      · rw [ht2, hF2]; rfl
      · rw [ht3, hF3]; rfl
    · have hx11 : (witnessInit 1) 1 = 1 := by simp [witnessInit]
      rw [he1, hx11, mul_zero, add_zero]
      rfl
  · rcases hr with rfl | rfl
    · have hx21 : (witnessInit 2) 1 = 1 / 3 := by simp [witnessInit]
      have hs2 : Real.sin ((Real.pi / 2) * (witnessInit 2) 1) = 1 / 2 := by
        rw [hx21, show (Real.pi / 2) * (1 / 3 : ℝ) = Real.pi / 6 by ring, Real.sin_pi_div_six]
      have hx20 : (witnessInit 2) 0 = 12 := by simp [witnessInit]
      rw [hs2, hx20, he0, mul_one]
      rcases hc with rfl | rfl | rfl | rfl
      · rw [ht0, hF0]; dsimp only [witnessEntry]; norm_num
      · rw [ht1, hF1]; dsimp only [witnessEntry]; norm_num
      · rw [ht2, hF2]; dsimp only [witnessEntry]; norm_num
      · rw [ht3, hF3]; dsimp only [witnessEntry]; norm_num
    · have hx21 : (witnessInit 2) 1 = 1 / 3 := by simp [witnessInit]
      rw [he1, hx21, mul_zero, add_zero]
      rfl

private lemma witnessTraj_prefix_one_norm_sq :
    ‖prefixFamily (by decide : 1 ≤ 3) witnessTraj 0 -
        prefixFamily (by decide : 1 ≤ 3) witnessTraj 1‖ ^ 2 = 6 ∧
      ‖prefixFamily (by decide : 1 ≤ 3) witnessTraj 0 -
        prefixFamily (by decide : 1 ≤ 3) witnessTraj 2‖ ^ 2 = 2819 / 9 ∧
      ‖prefixFamily (by decide : 1 ≤ 3) witnessTraj 1 -
        prefixFamily (by decide : 1 ≤ 3) witnessTraj 2‖ ^ 2 = 2393 / 9 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [frobenius_norm_sq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.sub_apply, prefixFamily_apply, prefixMatrix_apply, witnessTraj_apply]
      dsimp only [witnessEntry, prefixColIdx, Fin.castLE]
      norm_num

private lemma witnessTraj_prefix_two_norm_sq :
    ‖prefixFamily (by decide : 2 ≤ 3) witnessTraj 0 -
        prefixFamily (by decide : 2 ≤ 3) witnessTraj 1‖ ^ 2 = 583 ∧
      ‖prefixFamily (by decide : 2 ≤ 3) witnessTraj 0 -
        prefixFamily (by decide : 2 ≤ 3) witnessTraj 2‖ ^ 2 = 2668 / 3 ∧
      ‖prefixFamily (by decide : 2 ≤ 3) witnessTraj 1 -
        prefixFamily (by decide : 2 ≤ 3) witnessTraj 2‖ ^ 2 = 799 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [frobenius_norm_sq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Matrix.sub_apply, prefixFamily_apply, prefixMatrix_apply, witnessTraj_apply]
      dsimp only [witnessEntry, prefixColIdx, Fin.castLE]
      norm_num

private lemma witnessTraj_full_norm_sq :
    ‖witnessTraj 0 - witnessTraj 1‖ ^ 2 = 588 ∧
      ‖witnessTraj 0 - witnessTraj 2‖ ^ 2 = 9526 / 9 ∧
      ‖witnessTraj 1 - witnessTraj 2‖ ^ 2 = 3490 / 9 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [frobenius_norm_sq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [Matrix.sub_apply, witnessTraj_apply]
      dsimp only [witnessEntry]
      norm_num

/-- **Non-vacuity witness on genuine $C^\infty$ 2D ODE trajectories**: exhibits a $C^\infty$
globally spatially Lipschitz velocity field
`u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` and three distinct initial states
`x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)` such that, for the discrete trajectory family
`X j := trajectoryMatrixGlobal u 0 3 3 (x₀ j)` ($n = 3$, $\Delta t = 1$):
1. At intermediate horizon `z = 1` (`h₁ : 1 ≤ 3`), `assign₁` (`{0, 1}` vs. `{2}`) globally minimizes
   `lloydEnergy (prefixFamily h₁ X)` across all assignments and is a `lloydStep` fixed point;
2. Extending to horizon `z = 2` (`h₂ : 2 ≤ 3`), `assign₂` (`{0}` vs. `{1, 2}`) globally minimizes
   `lloydEnergy (prefixFamily h₂ X)` with strictly smaller WCSS than `assign₁`, changing the
   underlying 2-cluster partition;
3. Running `onTheFlySchedule 1 3 1` from `assign₁` stabilizes at `assign₁` whereas `assign₂` is a
   full-horizon `lloydStep X` fixed point with strictly smaller full-horizon WCSS. -/
theorem exists_prefix_optimal_assign_change :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (assign₁ assign₂ : Fin 3 → Fin 2),
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∃ K ≥ 0, ∀ t p q, ‖u t p - u t q‖ ≤ K * ‖p - q‖) ∧
      Function.Injective x₀ ∧
      let X : Fin 3 → Matrix (Fin 2) (Fin 4) ℝ :=
        fun j ↦ trajectoryMatrixGlobal u 0 3 3 (x₀ j)
      let h₁ : 1 ≤ 3 := by decide
      let h₂ : 2 ≤ 3 := by decide
      (∀ assign : Fin 3 → Fin 2,
          lloydEnergy (prefixFamily h₁ X) assign₁ ≤ lloydEnergy (prefixFamily h₁ X) assign) ∧
        (∀ assign : Fin 3 → Fin 2,
          lloydEnergy (prefixFamily h₂ X) assign₂ ≤ lloydEnergy (prefixFamily h₂ X) assign) ∧
        lloydEnergy (prefixFamily h₂ X) assign₂ < lloydEnergy (prefixFamily h₂ X) assign₁ ∧
        clusterSet assign₂ 0 ≠ clusterSet assign₁ 0 ∧
        clusterSet assign₂ 0 ≠ clusterSet assign₁ 1 ∧
        onTheFlySchedule 1 3 1 (by decide) X assign₁ = assign₁ ∧
        lloydStep X assign₂ = assign₂ ∧
        lloydEnergy X assign₂ < lloydEnergy X assign₁ := by
  have hinj : Function.Injective witnessInit := fun j₁ j₂ heq ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | norm_num [witnessInit] at h1
  refine ⟨witnessVel, witnessInit, witnessAssignOne, witnessAssignTwo, contDiff_witnessVel,
    ⟨11 * Real.pi * (Real.pi / 2), by positivity, lipschitz_witnessVel⟩, hinj, ?_⟩
  dsimp only
  have hX : (fun j ↦ trajectoryMatrixGlobal witnessVel 0 3 3 (witnessInit j)) = witnessTraj := rfl
  rw [hX]
  let h₁ : 1 ≤ 3 := by decide
  let h₂ : 2 ≤ 3 := by decide
  have hc1_0 : clusterSet witnessAssignOne 0 = {0, 1} := by
    ext j; fin_cases j <;> simp [witnessAssignOne]
  have hc1_1 : clusterSet witnessAssignOne 1 = {2} := by
    ext j; fin_cases j <;> simp [witnessAssignOne]
  have hc2_0 : clusterSet witnessAssignTwo 0 = {0} := by
    ext j; fin_cases j <;> simp [witnessAssignTwo]
  have hc2_1 : clusterSet witnessAssignTwo 1 = {1, 2} := by
    ext j; fin_cases j <;> simp [witnessAssignTwo]
  have hn1 := witnessTraj_prefix_one_norm_sq
  have hn2 := witnessTraj_prefix_two_norm_sq
  have hn3 := witnessTraj_full_norm_sq
  have he1_a1 : lloydEnergy (prefixFamily h₁ witnessTraj) witnessAssignOne = 3 := by
    rw [lloydEnergy_fin3_pair_singleton (prefixFamily h₁ witnessTraj) (by decide) hc1_0 hc1_1,
      hn1.1]
    norm_num
  have he2_a1 : lloydEnergy (prefixFamily h₂ witnessTraj) witnessAssignOne = 583 / 2 := by
    rw [lloydEnergy_fin3_pair_singleton (prefixFamily h₂ witnessTraj) (by decide) hc1_0 hc1_1,
      hn2.1]
    norm_num
  have he2_a2 : lloydEnergy (prefixFamily h₂ witnessTraj) witnessAssignTwo = 799 / 6 := by
    rw [lloydEnergy_fin3_singleton_pair (prefixFamily h₂ witnessTraj) (by decide) hc2_0 hc2_1,
      hn2.2.2]
    norm_num
  have he3_a1 : lloydEnergy witnessTraj witnessAssignOne = 294 := by
    rw [lloydEnergy_fin3_pair_singleton witnessTraj (by decide) hc1_0 hc1_1, hn3.1]
    norm_num
  have he3_a2 : lloydEnergy witnessTraj witnessAssignTwo = 1745 / 9 := by
    rw [lloydEnergy_fin3_singleton_pair witnessTraj (by decide) hc2_0 hc2_1, hn3.2.2]
    norm_num
  have hopt1 : ∀ assign : Fin 3 → Fin 2,
      lloydEnergy (prefixFamily h₁ witnessTraj) witnessAssignOne ≤
        lloydEnergy (prefixFamily h₁ witnessTraj) assign := by
    rw [he1_a1]
    exact lloydEnergy_fin3_ge_min_pairs (prefixFamily h₁ witnessTraj)
      (by linarith [hn1.1]) (by linarith [hn1.2.1]) (by linarith [hn1.2.2])
  have hopt2 : ∀ assign : Fin 3 → Fin 2,
      lloydEnergy (prefixFamily h₂ witnessTraj) witnessAssignTwo ≤
        lloydEnergy (prefixFamily h₂ witnessTraj) assign := by
    rw [he2_a2]
    exact lloydEnergy_fin3_ge_min_pairs (prefixFamily h₂ witnessTraj)
      (by linarith [hn2.1]) (by linarith [hn2.2.1]) (by linarith [hn2.2.2])
  have hcov012 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := fun j ↦ by fin_cases j <;> simp
  have hcov120 : ∀ j : Fin 3, j = 1 ∨ j = 2 ∨ j = 0 := fun j ↦ by fin_cases j <;> simp
  have hfix1_z1 : lloydStep (prefixFamily h₁ witnessTraj) witnessAssignOne = witnessAssignOne :=
    lloydStep_fin3_eq_self_of_pair_singleton (prefixFamily h₁ witnessTraj)
      (by decide) (by decide) hcov012 hc1_0 hc1_1
      (by linarith [hn1.1, hn1.2.1]) (by linarith [hn1.1, hn1.2.2])
  have hfix1_z2 : lloydStep (prefixFamily h₂ witnessTraj) witnessAssignOne = witnessAssignOne :=
    lloydStep_fin3_eq_self_of_pair_singleton (prefixFamily h₂ witnessTraj)
      (by decide) (by decide) hcov012 hc1_0 hc1_1
      (by linarith [hn2.1, hn2.2.1]) (by linarith [hn2.1, hn2.2.2])
  have hfix1_z3 : lloydStep witnessTraj witnessAssignOne = witnessAssignOne :=
    lloydStep_fin3_eq_self_of_pair_singleton witnessTraj
      (by decide) (by decide) hcov012 hc1_0 hc1_1
      (by linarith [hn3.1, hn3.2.1]) (by linarith [hn3.1, hn3.2.2])
  have hfix2_z3 : lloydStep witnessTraj witnessAssignTwo = witnessAssignTwo :=
    lloydStep_fin3_eq_self_of_pair_singleton witnessTraj
      (by decide) (by decide) hcov120 hc2_1 hc2_0
      (by rw [norm_sub_rev (witnessTraj 1) (witnessTraj 0)]; linarith [hn3.2.2, hn3.1])
      (by rw [norm_sub_rev (witnessTraj 2) (witnessTraj 0)]; linarith [hn3.2.2, hn3.2.1])
  have hsched : onTheFlySchedule 1 3 1 (by decide) witnessTraj witnessAssignOne =
      witnessAssignOne := by
    simp only [onTheFlySchedule_succ, onTheFlySchedule_zero, onTheFlyStageStep_def,
      Function.iterate_one]
    have h3' : prefixFamily (by decide : 3 * 1 ≤ 3) witnessTraj = witnessTraj :=
      prefixFamily_self witnessTraj
    rw [hfix1_z1, hfix1_z2, h3', hfix1_z3]
  have hne_c00 : clusterSet witnessAssignTwo 0 ≠ clusterSet witnessAssignOne 0 := fun h ↦ by
    have hmem : (1 : Fin 3) ∈ clusterSet witnessAssignOne 0 := by simp [hc1_0]
    rw [← h] at hmem
    simp [hc2_0] at hmem
  have hne_c01 : clusterSet witnessAssignTwo 0 ≠ clusterSet witnessAssignOne 1 := fun h ↦ by
    have hmem : (0 : Fin 3) ∈ clusterSet witnessAssignTwo 0 := by simp [hc2_0]
    rw [h] at hmem
    simp [hc1_1] at hmem
  exact ⟨hopt1, hopt2, by linarith, hne_c00, hne_c01, hsched, hfix2_z3, by linarith⟩

end NonVacuityWitness

end Papers.arxiv_2212_12647
