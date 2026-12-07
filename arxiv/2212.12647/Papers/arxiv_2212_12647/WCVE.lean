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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Within-Cluster Variability Exponent (`arXiv:2212.12647`, Section 3.2)

Formalization of the Within-Cluster Variability Exponent (WCVE) and all five structural and
computational properties from Chau–Leung (`arXiv:2212.12647v1`, Section 3.2):

1. **Within-cluster dispersion and WCVE definitions**: empirical within-cluster variance
   (`clusterVar`), sample standard deviation (`clusterSD`), mean absolute deviation
   (`clusterMAD`), time-normalized pre-logarithmic scales (`wcveSDScale`,
   `wcveMADScale`), logarithmic exponents (`wcveSD`, `wcveMAD`), and trajectory-point
   assignments (`pointWCVESD`, `pointWCVEMAD`), together with nonnegativity, singleton
   vanishing for MAD, and exact positivity characterizations.
2. **Property 1 (entrywise $\ell_1$ vs Frobenius $\ell_2$ norm)**: entrywise $\ell_1$ norm
   (`matrixL1Norm`), $\ell_1$-based MAD and WCVE (`clusterL1MAD`, `wcveL1MADScale`,
   `wcveL1MAD`), sharp norm equivalence
   $\|\mathbf{A}\|_2 \le \|\mathbf{A}\|_1 \le \sqrt{d(n+1)}\,\|\mathbf{A}\|_2$, and additive WCVE
   sandwich bounds up to $\frac{1}{2}\log(d(n+1))$.
3. **Property 2 (cluster-wise constancy)**: `pointWCVESD` and `pointWCVEMAD` depend on
   the trajectory index $j$ solely through its cluster label $\mathrm{assign}(j)$.
4. **Property 3 (horizon / measurement discontinuity)**: explicit $M = 3$, $d = 2$ $C^\infty$
   globally Lipschitz ODE trajectories with distinct initial states for which refining the time
   measurements strictly switches the global $k = 2$ WCSS-optimal cluster membership of $j = 0$ and
   strictly jumps `pointWCVEMAD` (as well as a continuous-time horizon jump at $T = 1/2$ for
   optimal `wcveMADScale`).
5. **Property 4 ($k$-monotonicity, MAD–variance–SD hierarchy, and $k \to M$ regime)**: global
   minimum WCSS (`minWCSS`), antitonicity in $k$, exact vanishing for $M \le k$, Cauchy–Schwarz
   inequalities $\mathrm{MAD}^2 \le \mathrm{Var}$ (`C.Nonempty`),
   $\mathrm{MAD} \le \sqrt{(|C|-1)/|C|}\,\mathrm{SD} \le \mathrm{SD}$ (`2 ≤ C.card`), strict
   inequality $\mathrm{WCVE}_{\mathrm{MAD}} < \mathrm{WCVE}_{\mathrm{SD}}$ on non-degenerate
   clusters, weighted partition sum bound $\sum_l |C_l|\,\mathrm{MAD}(C_l)^2 \le \mathrm{WCSS}$,
   and divergence $\log(\delta / (n+1)) \to -\infty$ as $\delta \to 0^+$.
6. **Property 5 ($O(dnM)$ evaluation complexity independent of $k$)**: one-pass centroid WCSS
   identity, active-cluster cardinality bound $|\mathrm{image}(\mathrm{assign})| \le M$ independent
   of $k$, and operation count `wcveEvalOps` bounded by $16 d n M$ for $d, n \ge 1$.

## Main declarations

- `clusterVar`, `clusterSD`, `clusterMAD`, `wcveSDScale`, `wcveMADScale`,
  `wcveSD`, `wcveMAD`, `pointWCVESD`, `pointWCVEMAD`: dispersion functionals and
  SD/MAD WCVE definitions, with `clusterMAD_pos_iff` and `clusterSD_pos_iff`.
- `matrixL1Norm`, `clusterL1MAD`, `wcveL1MADScale`, `wcveL1MAD`,
  `frobenius_le_matrixL1Norm`, `matrixL1Norm_le_sqrt_mul_frobenius`,
  `wcveMAD_le_wcveL1MAD`, `wcveL1MAD_le_wcveMAD_add`: $\ell_1$ vs Frobenius bounds.
- `pointWCVESD_eq_of_assign_eq`, `pointWCVEMAD_eq_of_assign_eq`: constancy within
  clusters.
- `wcve_discontinuous_in_horizon`, `wcveMADScale_discontinuous_at_horizon`: measurement
  and terminal-time discontinuity of optimal $k$-means WCVE.
- `minWCSS`, `minWCSS_antitone`, `minWCSS_eq_zero_of_le`,
  `clusterMAD_sq_le_clusterVar`, `clusterMAD_le_sqrt_clusterVar`,
  `clusterMAD_le_clusterSD`, `wcveMAD_lt_wcveSD`, `wcveMAD_le_wcveSD`,
  `weighted_sq_clusterMAD_le_wcss`, `tendsto_log_div_atBot`: $k$-monotonicity, MAD–SD
  bounds, and zero-dispersion logarithmic asymptotics.
- `trajClusterWCSS_eq_sum_norm_sq_sub`, `wcveClusterEvalOps`, `wcveEvalOps`,
  `wcveClusterEvalOps_le_wcveEvalOps`, `wcveEvalOps_le`: one-pass variance formula and
  $k$-independent $O(d n M)$ evaluation complexity.

## Source correspondence

- `chaleu22_NonFormat.tex` (Section 3.2, lines 162–197):
  -  (Eq. (5), lines 169–176): `clusterSD`, `wcveSDScale`, `wcveSD`,
    `pointWCVESD`, `clusterSD_pos_iff`, `wcveSDScale_pos_iff`.
  -  (Eq. (6), lines 177–188): `clusterMAD`, `wcveMADScale`, `wcveMAD`,
    `pointWCVEMAD`, `clusterMAD_pos_iff`, `wcveMADScale_pos_iff`.
  - Property 1 (line 191, $\ell_1$ vs $\ell_2$ norm): `matrixL1Norm`, `clusterL1MAD`,
    `wcveL1MADScale`, `wcveL1MAD`, `frobenius_le_matrixL1Norm`,
    `matrixL1Norm_le_sqrt_mul_frobenius`, `clusterMAD_le_clusterL1MAD`,
    `clusterL1MAD_le_sqrt_mul_clusterMAD`, `wcveMAD_le_wcveL1MAD`, `wcveL1MAD_le_wcveMAD_add`.
  - Property 2 (line 192, constancy on clusters): `pointWCVESD_eq_of_assign_eq`,
    `pointWCVEMAD_eq_of_assign_eq`, `pointWCVESD_eq_wcveSD_of_mem`,
    `pointWCVEMAD_eq_wcveMAD_of_mem`.
  - Property 3 (line 193, horizon discontinuity): `wcve_discontinuous_in_horizon`,
    `wcveMADScale_discontinuous_at_horizon`.
  - Property 4 (line 194, $k$-monotonicity, MAD vs variance/SD, $k \to M$ regime): `minWCSS`,
    `minWCSS_antitone`, `minWCSS_eq_zero_of_le`, `clusterMAD_sq_le_clusterVar`,
    `clusterMAD_le_sqrt_clusterVar`, `clusterMAD_le_clusterSD`, `wcveMAD_le_wcveSD`,
    `weighted_sq_clusterMAD_le_wcss`, `tendsto_log_div_atBot`.
  - Property 5 (line 195, $O(dnM)$ evaluation complexity): `trajClusterWCSS_eq_sum_norm_sq_sub`,
    `card_image_assign_le`, `wcveClusterEvalOps`, `wcveEvalOps`,
    `wcveClusterEvalOps_le_wcveEvalOps`, `wcveEvalOps_le`.

## Formalization Notes

- **Sample standard deviation on small clusters**: Eq. (5) divides by $\mathrm{card}(C_{\lambda_j})
  - 1$, which vanishes on singleton clusters and is negative on empty clusters. Genuine sample-SD
  positivity holds if and only if `C` contains two trajectories with distinct values
  (`clusterSD_pos_iff`, which automatically implies `2 ≤ C.card`).
- **Dimensional scaling in "the variance bounds the MAD from above" (line 194)**: variance has
  squared units whereas MAD has linear units (`exists_clusterVar_lt_clusterMAD` shows raw
  `clusterVar < clusterMAD` on genuine ODE trajectories at small amplitude). The exact
  Cauchy–Schwarz relation is $\mathrm{MAD}(C)^2 \le \mathrm{Var}(C)$
  (`clusterMAD_sq_le_clusterVar` for `C.Nonempty`), i.e.,
  $\mathrm{MAD}(C) \le \sqrt{\mathrm{Var}(C)} \le \mathrm{SD}(C)$
  (`clusterMAD_le_sqrt_clusterVar` for `C.Nonempty`, `clusterMAD_le_clusterSD` for `2 ≤ C.card`).
- **Logarithmic limit as $k \to M$ (line 194)**: line 194 states that as $k$ approaches $M$, WCSS
  converges to zero and "the WCVE converges to zero". Pre-logarithmically, `minWCSS X k = 0` for
  $M \le k$ (`minWCSS_eq_zero_of_le`) and the normalized MAD dispersion `wcveMADScale` vanishes on
  zero-WCSS singleton clusters (while Eq. (5)'s sample-SD denominator `(C.card : ℝ) - 1` vanishes
  at `C.card = 1`); after applying $\log$, $\log(\delta / (n+1)) \to -\infty$ as $\delta \to 0^+$
  (`tendsto_log_div_atBot`), rather than converging to $0$ (note `Real.log 0 = 0` in Mathlib is
  only a totalization convention, not a continuous limit).
- **$O(dnM)$ complexity at $n = 0$ and large $k$ (line 195)**: trajectory matrices have $n + 1$
  columns, so the exact entry count per pass is $d(n+1)M$, which is $O(dnM)$ for $n \ge 1$;
  moreover, $k$-independence holds when cluster-level normalization touches only the nonempty
  clusters `Finset.univ.image assign` (at most $M$ of them), avoiding an $O(dk)$ sweep over empty
  labels when $k \gg M$.
-/

public section

namespace Papers.arxiv_2212_12647

open Filter Topology
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 1. Within-Cluster Dispersion and WCVE Definitions -/

section Definitions

private lemma frobenius_norm_sq {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    ‖A‖ ^ 2 = ∑ r : Fin d, ∑ c : Fin m, (A r c) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq A, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [sq]

/-- Empirical within-cluster variance
$\frac{1}{|C|} \sum_{j \in C} \|\mathbf{X}_j - \mathbf{m}\|_2^2$ around `clusterMean C X`
(totalized to `0` when `C = ∅`). -/
@[expose] noncomputable def clusterVar {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) : ℝ :=
  trajClusterWCSS C X (clusterMean C X) / (C.card : ℝ)
lemma clusterVar_def {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    clusterVar C X = trajClusterWCSS C X (clusterMean C X) / (C.card : ℝ) := rfl
@[simp, grind =]
lemma clusterVar_apply {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    clusterVar C X = trajClusterWCSS C X (clusterMean C X) / (C.card : ℝ) := rfl

/-- Sample within-cluster standard deviation
$\sqrt{\frac{1}{|C| - 1} \sum_{j \in C} \|\mathbf{X}_j - \mathbf{m}\|_2^2}$ around
`clusterMean C X` (totalized to `0` when `C.card ≤ 1`). -/
@[expose] noncomputable def clusterSD {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) : ℝ :=
  Real.sqrt (trajClusterWCSS C X (clusterMean C X) / ((C.card : ℝ) - 1))
lemma clusterSD_def {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    clusterSD C X = Real.sqrt (trajClusterWCSS C X (clusterMean C X) / ((C.card : ℝ) - 1)) := rfl
@[simp, grind =]
lemma clusterSD_apply {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    clusterSD C X = Real.sqrt (trajClusterWCSS C X (clusterMean C X) / ((C.card : ℝ) - 1)) := rfl

/-- Within-cluster mean absolute deviation
$\frac{1}{|C|} \sum_{j \in C} \|\mathbf{X}_j - \mathbf{m}\|_2$ around `clusterMean C X` under the
Frobenius norm (totalized to `0` when `C = ∅`). -/
@[expose] noncomputable def clusterMAD {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) : ℝ :=
  (∑ j ∈ C, ‖X j - clusterMean C X‖) / (C.card : ℝ)
lemma clusterMAD_def {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    clusterMAD C X = (∑ j ∈ C, ‖X j - clusterMean C X‖) / (C.card : ℝ) := rfl
@[simp, grind =]
lemma clusterMAD_apply {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    clusterMAD C X = (∑ j ∈ C, ‖X j - clusterMean C X‖) / (C.card : ℝ) := rfl

/-- Time-normalized pre-logarithmic SD scale $\frac{1}{n + 1}\,\mathrm{SD}(C, \mathbf{X})$. -/
@[expose] noncomputable def wcveSDScale {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) : ℝ :=
  (1 / ((n : ℝ) + 1)) * clusterSD C X
lemma wcveSDScale_def {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    wcveSDScale n C X = (1 / ((n : ℝ) + 1)) * clusterSD C X := rfl
@[simp, grind =]
lemma wcveSDScale_apply {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    wcveSDScale n C X = (1 / ((n : ℝ) + 1)) * clusterSD C X := rfl

/-- Time-normalized pre-logarithmic MAD scale $\frac{1}{n + 1}\,\mathrm{MAD}(C, \mathbf{X})$. -/
@[expose] noncomputable def wcveMADScale {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) : ℝ :=
  (1 / ((n : ℝ) + 1)) * clusterMAD C X
lemma wcveMADScale_def {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    wcveMADScale n C X = (1 / ((n : ℝ) + 1)) * clusterMAD C X := rfl
@[simp, grind =]
lemma wcveMADScale_apply {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    wcveMADScale n C X = (1 / ((n : ℝ) + 1)) * clusterMAD C X := rfl

/-- Cluster-level Within-Cluster Variability Exponent based on sample standard deviation:
$\log\left(\frac{1}{n + 1}\,\mathrm{SD}(C, \mathbf{X})\right)$. -/
@[expose] noncomputable def wcveSD {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) : ℝ :=
  Real.log (wcveSDScale n C X)
lemma wcveSD_def {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    wcveSD n C X = Real.log (wcveSDScale n C X) := rfl
@[simp, grind =]
lemma wcveSD_apply {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    wcveSD n C X = Real.log (wcveSDScale n C X) := rfl

/-- Cluster-level Within-Cluster Variability Exponent based on mean absolute deviation:
$\log\left(\frac{1}{n + 1}\,\mathrm{MAD}(C, \mathbf{X})\right)$. -/
@[expose] noncomputable def wcveMAD {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) : ℝ :=
  Real.log (wcveMADScale n C X)
lemma wcveMAD_def {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    wcveMAD n C X = Real.log (wcveMADScale n C X) := rfl
@[simp, grind =]
lemma wcveMAD_apply {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    wcveMAD n C X = Real.log (wcveMADScale n C X) := rfl

/-- Trajectory-point SD-based WCVE at takeoff index `j`, evaluating `wcveSD` on the assigned
cluster `clusterSet assign (assign j)`. -/
@[expose] noncomputable def pointWCVESD {M k d : ℕ} (n : ℕ)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (assign : Fin M → Fin k) (j : Fin M) : ℝ :=
  wcveSD n (clusterSet assign (assign j)) X
lemma pointWCVESD_def {M k d : ℕ} (n : ℕ)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (assign : Fin M → Fin k) (j : Fin M) :
    pointWCVESD n X assign j = wcveSD n (clusterSet assign (assign j)) X := rfl
@[simp, grind =]
lemma pointWCVESD_apply {M k d : ℕ} (n : ℕ)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (assign : Fin M → Fin k) (j : Fin M) :
    pointWCVESD n X assign j = wcveSD n (clusterSet assign (assign j)) X := rfl

/-- Trajectory-point MAD-based WCVE at takeoff index `j`, evaluating `wcveMAD` on the assigned
cluster `clusterSet assign (assign j)`. -/
@[expose] noncomputable def pointWCVEMAD {M k d : ℕ} (n : ℕ)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (assign : Fin M → Fin k) (j : Fin M) : ℝ :=
  wcveMAD n (clusterSet assign (assign j)) X
lemma pointWCVEMAD_def {M k d : ℕ} (n : ℕ)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (assign : Fin M → Fin k) (j : Fin M) :
    pointWCVEMAD n X assign j = wcveMAD n (clusterSet assign (assign j)) X := rfl
@[simp, grind =]
lemma pointWCVEMAD_apply {M k d : ℕ} (n : ℕ)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (assign : Fin M → Fin k) (j : Fin M) :
    pointWCVEMAD n X assign j = wcveMAD n (clusterSet assign (assign j)) X := rfl

/-- Nonnegativity of `clusterVar`. -/
theorem clusterVar_nonneg {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) : 0 ≤ clusterVar C X := by
  rw [clusterVar_apply]
  exact div_nonneg (trajClusterWCSS_nonneg C X _) (Nat.cast_nonneg _)

/-- Nonnegativity of `clusterSD`. -/
theorem clusterSD_nonneg {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) : 0 ≤ clusterSD C X := by
  rw [clusterSD_apply]
  exact Real.sqrt_nonneg _

/-- Nonnegativity of `clusterMAD`. -/
theorem clusterMAD_nonneg {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) : 0 ≤ clusterMAD C X := by
  rw [clusterMAD_apply]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg _)

/-- Nonnegativity of `wcveSDScale`. -/
theorem wcveSDScale_nonneg {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) : 0 ≤ wcveSDScale n C X := by
  rw [wcveSDScale_apply]
  exact mul_nonneg (by positivity) (clusterSD_nonneg C X)

/-- Nonnegativity of `wcveMADScale`. -/
theorem wcveMADScale_nonneg {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) : 0 ≤ wcveMADScale n C X := by
  rw [wcveMADScale_apply]
  exact mul_nonneg (by positivity) (clusterMAD_nonneg C X)

/-- On a singleton cluster `{j₀}`, `clusterMean {j₀} X` equals `X j₀`. -/
theorem clusterMean_singleton {M d n : ℕ} (j₀ : Fin M)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    clusterMean {j₀} X = X j₀ := by
  rw [clusterMean_eq_smul_sum (Finset.singleton_nonempty j₀) X]
  simp

/-- On a singleton cluster `{j₀}`, `trajClusterWCSS {j₀} X (clusterMean {j₀} X)` vanishes. -/
theorem trajClusterWCSS_singleton {M d n : ℕ} (j₀ : Fin M)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    trajClusterWCSS {j₀} X (clusterMean {j₀} X) = 0 := by
  rw [trajClusterWCSS_apply, clusterMean_singleton]
  simp

/-- On a singleton cluster `{j₀}`, `clusterMAD` vanishes. -/
theorem clusterMAD_singleton {M d n : ℕ} (j₀ : Fin M)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) : clusterMAD {j₀} X = 0 := by
  rw [clusterMAD_apply, clusterMean_singleton]
  simp

private lemma exists_ne_clusterMean_iff {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    (∃ j ∈ C, X j ≠ clusterMean C X) ↔ ∃ j₁ ∈ C, ∃ j₂ ∈ C, X j₁ ≠ X j₂ := by
  constructor
  · rintro ⟨j, hj, hne⟩
    by_contra hall
    push Not at hall
    have hconst : ∀ j' ∈ C, X j' = X j := fun j' hj' ↦ hall j' hj' j hj
    have hcard_ne : (C.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.Nonempty.card_ne_zero ⟨j, hj⟩)
    have hmean : clusterMean C X = X j := by
      ext r c
      rw [clusterMean_apply ⟨j, hj⟩ X r c,
        Finset.sum_congr rfl fun j' hj' ↦ by rw [hconst j' hj'],
        Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_ne]
    exact hne hmean.symm
  · rintro ⟨j₁, hj₁, j₂, hj₂, hne⟩
    by_contra hall
    push Not at hall
    exact hne ((hall j₁ hj₁).trans (hall j₂ hj₂).symm)

private lemma card_ge_two_of_exists_ne {M d n : ℕ} {C : Finset (Fin M)}
    {X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ}
    (h : ∃ j₁ ∈ C, ∃ j₂ ∈ C, X j₁ ≠ X j₂) : 2 ≤ C.card := by
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := h
  exact Finset.one_lt_card.mpr ⟨j₁, hj₁, j₂, hj₂, fun heq ↦ hne (congrArg X heq)⟩

/-- `clusterMAD C X` is strictly positive if and only if `C` contains two trajectories with
distinct values. -/
theorem clusterMAD_pos_iff {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    0 < clusterMAD C X ↔ ∃ j₁ ∈ C, ∃ j₂ ∈ C, X j₁ ≠ X j₂ := by
  rw [clusterMAD_apply, ← exists_ne_clusterMean_iff]
  by_cases hC : C.Nonempty
  · have hcard : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
    rw [div_pos_iff_of_pos_right hcard,
      Finset.sum_pos_iff_of_nonneg fun _ _ ↦ norm_nonneg _]
    simp only [norm_pos_iff, sub_ne_zero]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hC]
    simp

/-- `wcveMADScale n C X` is strictly positive if and only if `C` contains two trajectories with
distinct values. -/
theorem wcveMADScale_pos_iff {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    0 < wcveMADScale n C X ↔ ∃ j₁ ∈ C, ∃ j₂ ∈ C, X j₁ ≠ X j₂ := by
  rw [wcveMADScale_apply, mul_pos_iff_of_pos_left (by positivity), clusterMAD_pos_iff]

/-- `clusterSD C X` is strictly positive if and only if `C` contains two trajectories with distinct
values (which automatically entails `2 ≤ C.card`). -/
theorem clusterSD_pos_iff {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    0 < clusterSD C X ↔ ∃ j₁ ∈ C, ∃ j₂ ∈ C, X j₁ ≠ X j₂ := by
  rw [clusterSD_apply, Real.sqrt_pos]
  by_cases h2 : 2 ≤ C.card
  · have hden : (0 : ℝ) < (C.card : ℝ) - 1 := by
      have h2R : (2 : ℝ) ≤ C.card := by exact_mod_cast h2
      linarith
    rw [div_pos_iff_of_pos_right hden, trajClusterWCSS_apply,
      Finset.sum_pos_iff_of_nonneg fun _ _ ↦ sq_nonneg _, ← exists_ne_clusterMean_iff]
    simp only [sq_pos_iff, norm_ne_zero_iff, sub_ne_zero]
  · constructor
    · intro hpos
      have hle1 : C.card ≤ 1 := by omega
      interval_cases hcard : C.card
      · rw [Finset.card_eq_zero.mp hcard, trajClusterWCSS_apply] at hpos
        norm_num at hpos
      · norm_num at hpos
    · intro hex
      exact absurd (card_ge_two_of_exists_ne hex) h2

/-- `wcveSDScale n C X` is strictly positive if and only if `C` contains two trajectories with
distinct values. -/
theorem wcveSDScale_pos_iff {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    0 < wcveSDScale n C X ↔ ∃ j₁ ∈ C, ∃ j₂ ∈ C, X j₁ ≠ X j₂ := by
  rw [wcveSDScale_apply, mul_pos_iff_of_pos_left (by positivity), clusterSD_pos_iff]

end Definitions

/-! ### 2. Property 1: Entrywise $\ell_1$ Norm vs Frobenius Norm -/

section L1Comparison

/-- Entrywise $\ell_1$ norm $\sum_{r, c} |A_{r, c}|$ on `Matrix (Fin d) (Fin (n + 1)) ℝ`. -/
@[expose] def matrixL1Norm {d n : ℕ} (A : Matrix (Fin d) (Fin (n + 1)) ℝ) : ℝ :=
  ∑ r : Fin d, ∑ c : Fin (n + 1), |A r c|
lemma matrixL1Norm_def {d n : ℕ} (A : Matrix (Fin d) (Fin (n + 1)) ℝ) :
    matrixL1Norm A = ∑ r : Fin d, ∑ c : Fin (n + 1), |A r c| := rfl
@[simp, grind =]
lemma matrixL1Norm_apply {d n : ℕ} (A : Matrix (Fin d) (Fin (n + 1)) ℝ) :
    matrixL1Norm A = ∑ r : Fin d, ∑ c : Fin (n + 1), |A r c| := rfl

/-- Nonnegativity of `matrixL1Norm`. -/
theorem matrixL1Norm_nonneg {d n : ℕ} (A : Matrix (Fin d) (Fin (n + 1)) ℝ) :
    0 ≤ matrixL1Norm A := by
  rw [matrixL1Norm_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Within-cluster MAD measured in the entrywise $\ell_1$ matrix norm. -/
@[expose] noncomputable def clusterL1MAD {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) : ℝ :=
  (∑ j ∈ C, matrixL1Norm (X j - clusterMean C X)) / (C.card : ℝ)
lemma clusterL1MAD_def {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    clusterL1MAD C X = (∑ j ∈ C, matrixL1Norm (X j - clusterMean C X)) / (C.card : ℝ) := rfl
@[simp, grind =]
lemma clusterL1MAD_apply {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    clusterL1MAD C X = (∑ j ∈ C, matrixL1Norm (X j - clusterMean C X)) / (C.card : ℝ) := rfl

/-- Time-normalized pre-logarithmic $\ell_1$ MAD scale. -/
@[expose] noncomputable def wcveL1MADScale {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) : ℝ :=
  (1 / ((n : ℝ) + 1)) * clusterL1MAD C X
lemma wcveL1MADScale_def {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    wcveL1MADScale n C X = (1 / ((n : ℝ) + 1)) * clusterL1MAD C X := rfl
@[simp, grind =]
lemma wcveL1MADScale_apply {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    wcveL1MADScale n C X = (1 / ((n : ℝ) + 1)) * clusterL1MAD C X := rfl

/-- Within-Cluster Variability Exponent defined via the entrywise $\ell_1$ MAD. -/
@[expose] noncomputable def wcveL1MAD {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) : ℝ :=
  Real.log (wcveL1MADScale n C X)
lemma wcveL1MAD_def {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    wcveL1MAD n C X = Real.log (wcveL1MADScale n C X) := rfl
@[simp, grind =]
lemma wcveL1MAD_apply {M d : ℕ} (n : ℕ) (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    wcveL1MAD n C X = Real.log (wcveL1MADScale n C X) := rfl

/-- Lower equivalence bound: the Frobenius norm never exceeds the entrywise $\ell_1$ norm. -/
theorem frobenius_le_matrixL1Norm {d n : ℕ} (A : Matrix (Fin d) (Fin (n + 1)) ℝ) :
    ‖A‖ ≤ matrixL1Norm A := by
  let S : Finset (Fin d × Fin (n + 1)) := Finset.univ ×ˢ Finset.univ
  have hsq : ‖A‖ ^ 2 ≤ (matrixL1Norm A) * (matrixL1Norm A) := by
    have hlhs : ‖A‖ ^ 2 = ∑ p ∈ S, (A p.1 p.2) ^ 2 := by
      rw [frobenius_norm_sq, ← Finset.sum_product']
    have hrhs : matrixL1Norm A = ∑ p ∈ S, |A p.1 p.2| := by
      rw [matrixL1Norm_apply, ← Finset.sum_product']
    rw [hlhs, hrhs, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_le : |A p.1 p.2| ≤ ∑ q ∈ S, |A q.1 q.2| :=
      Finset.single_le_sum (f := fun q : Fin d × Fin (n + 1) ↦ |A q.1 q.2|)
        (fun _ _ ↦ abs_nonneg _) hp
    calc (A p.1 p.2) ^ 2 = |A p.1 p.2| * |A p.1 p.2| := by rw [← sq_abs, sq]
      _ ≤ |A p.1 p.2| * ∑ q ∈ S, |A q.1 q.2| :=
        mul_le_mul_of_nonneg_left hp_le (abs_nonneg _)
  nlinarith [norm_nonneg A, matrixL1Norm_nonneg A]

/-- Upper Cauchy–Schwarz equivalence bound:
`matrixL1Norm A ≤ Real.sqrt ((d : ℝ) * ((n : ℝ) + 1)) * ‖A‖`. -/
theorem matrixL1Norm_le_sqrt_mul_frobenius {d n : ℕ} (A : Matrix (Fin d) (Fin (n + 1)) ℝ) :
    matrixL1Norm A ≤ Real.sqrt ((d : ℝ) * ((n : ℝ) + 1)) * ‖A‖ := by
  let S : Finset (Fin d × Fin (n + 1)) := Finset.univ ×ˢ Finset.univ
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun p ↦ |A p.1 p.2|)
  have h1 : (∑ p ∈ S, (1 : ℝ) * |A p.1 p.2|) = matrixL1Norm A := by
    simp only [one_mul]
    rw [matrixL1Norm_apply, ← Finset.sum_product']
  have h2 : ∑ p ∈ S, (1 : ℝ) ^ 2 = (d : ℝ) * ((n : ℝ) + 1) := by simp [S]
  have h3 : ∑ p ∈ S, |A p.1 p.2| ^ 2 = ‖A‖ ^ 2 := by
    simp only [sq_abs]
    rw [frobenius_norm_sq, ← Finset.sum_product']
  rw [h1, h2, h3] at hcs
  have hrhs_nn : 0 ≤ Real.sqrt ((d : ℝ) * ((n : ℝ) + 1)) * ‖A‖ := by positivity
  have hsq : (matrixL1Norm A) ^ 2 ≤ (Real.sqrt ((d : ℝ) * ((n : ℝ) + 1)) * ‖A‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hcs
  nlinarith [matrixL1Norm_nonneg A]

/-- `clusterMAD` is bounded above by `clusterL1MAD`. -/
theorem clusterMAD_le_clusterL1MAD {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    clusterMAD C X ≤ clusterL1MAD C X := by
  rw [clusterMAD_apply, clusterL1MAD_apply]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j _ ↦ frobenius_le_matrixL1Norm (X j - clusterMean C X))
    (Nat.cast_nonneg _)

/-- `clusterL1MAD` is bounded above by `√(d * (n + 1)) * clusterMAD`. -/
theorem clusterL1MAD_le_sqrt_mul_clusterMAD {M d n : ℕ} (C : Finset (Fin M))
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    clusterL1MAD C X ≤ Real.sqrt ((d : ℝ) * ((n : ℝ) + 1)) * clusterMAD C X := by
  rw [clusterL1MAD_apply, clusterMAD_apply, ← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j _ ↦ matrixL1Norm_le_sqrt_mul_frobenius (X j - clusterMean C X))
    (Nat.cast_nonneg _)

/-- On any cluster with `0 < clusterMAD C X`, `wcveMAD n C X ≤ wcveL1MAD n C X`. -/
theorem wcveMAD_le_wcveL1MAD {M d : ℕ} (n : ℕ) {C : Finset (Fin M)}
    {X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ} (hpos : 0 < clusterMAD C X) :
    wcveMAD n C X ≤ wcveL1MAD n C X := by
  rw [wcveMAD_apply, wcveL1MAD_apply]
  have hscale_pos : 0 < wcveMADScale n C X := by
    rw [wcveMADScale_apply]
    exact mul_pos (by positivity) hpos
  refine Real.log_le_log hscale_pos ?_
  rw [wcveMADScale_apply, wcveL1MADScale_apply]
  exact mul_le_mul_of_nonneg_left (clusterMAD_le_clusterL1MAD C X) (by positivity)

/-- On any cluster with `0 < d` and `0 < clusterMAD C X`, replacing the Frobenius norm by the
entrywise $\ell_1$ norm increases WCVE by at most $\frac{1}{2}\log(d(n+1))$. -/
theorem wcveL1MAD_le_wcveMAD_add {M d : ℕ} (n : ℕ) {C : Finset (Fin M)}
    {X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ} (hd : 0 < d) (hpos : 0 < clusterMAD C X) :
    wcveL1MAD n C X ≤ wcveMAD n C X + (1 / 2) * Real.log ((d : ℝ) * ((n : ℝ) + 1)) := by
  have hdn_pos : (0 : ℝ) < (d : ℝ) * ((n : ℝ) + 1) := by
    have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  have hmad_scale_pos : 0 < wcveMADScale n C X := by
    rw [wcveMADScale_apply]
    exact mul_pos (by positivity) hpos
  have hl1_le_mad : wcveMADScale n C X ≤ wcveL1MADScale n C X := by
    rw [wcveMADScale_apply, wcveL1MADScale_apply]
    exact mul_le_mul_of_nonneg_left (clusterMAD_le_clusterL1MAD C X) (by positivity)
  have hl1_upper : wcveL1MADScale n C X ≤
      Real.sqrt ((d : ℝ) * ((n : ℝ) + 1)) * wcveMADScale n C X := by
    rw [wcveL1MADScale_apply, wcveMADScale_apply]
    calc (1 / ((n : ℝ) + 1)) * clusterL1MAD C X
        ≤ (1 / ((n : ℝ) + 1)) * (Real.sqrt ((d : ℝ) * ((n : ℝ) + 1)) * clusterMAD C X) :=
          mul_le_mul_of_nonneg_left (clusterL1MAD_le_sqrt_mul_clusterMAD C X) (by positivity)
      _ = Real.sqrt ((d : ℝ) * ((n : ℝ) + 1)) * ((1 / ((n : ℝ) + 1)) * clusterMAD C X) := by ring
  rw [wcveL1MAD_apply, wcveMAD_apply]
  have hlog := Real.log_le_log (hmad_scale_pos.trans_le hl1_le_mad) hl1_upper
  rw [Real.log_mul (Real.sqrt_pos.mpr hdn_pos).ne' hmad_scale_pos.ne',
    Real.log_sqrt hdn_pos.le] at hlog
  linarith

end L1Comparison

/-! ### 3. Property 2: Constancy of WCVE Within Clusters -/

section ClusterConstancy

/-- Trajectory-point SD-based WCVE is constant across all indices sharing a cluster label. -/
theorem pointWCVESD_eq_of_assign_eq {M k d : ℕ} (n : ℕ)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (assign : Fin M → Fin k)
    {j₁ j₂ : Fin M} (h : assign j₁ = assign j₂) :
    pointWCVESD n X assign j₁ = pointWCVESD n X assign j₂ := by
  simp only [pointWCVESD_apply, h]

/-- Trajectory-point MAD-based WCVE is constant across all indices sharing a cluster label. -/
theorem pointWCVEMAD_eq_of_assign_eq {M k d : ℕ} (n : ℕ)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (assign : Fin M → Fin k)
    {j₁ j₂ : Fin M} (h : assign j₁ = assign j₂) :
    pointWCVEMAD n X assign j₁ = pointWCVEMAD n X assign j₂ := by
  simp only [pointWCVEMAD_apply, h]

/-- Every member `j ∈ clusterSet assign l` takes the cluster value
`wcveSD n (clusterSet assign l) X`. -/
theorem pointWCVESD_eq_wcveSD_of_mem {M k d : ℕ} (n : ℕ)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (assign : Fin M → Fin k)
    {l : Fin k} {j : Fin M} (hj : j ∈ clusterSet assign l) :
    pointWCVESD n X assign j = wcveSD n (clusterSet assign l) X := by
  rw [pointWCVESD_apply, (mem_clusterSet_iff assign l j).mp hj]

/-- Every member `j ∈ clusterSet assign l` takes the cluster value
`wcveMAD n (clusterSet assign l) X`. -/
theorem pointWCVEMAD_eq_wcveMAD_of_mem {M k d : ℕ} (n : ℕ)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (assign : Fin M → Fin k)
    {l : Fin k} {j : Fin M} (hj : j ∈ clusterSet assign l) :
    pointWCVEMAD n X assign j = wcveMAD n (clusterSet assign l) X := by
  rw [pointWCVEMAD_apply, (mem_clusterSet_iff assign l j).mp hj]

end ClusterConstancy

/-! ### 4. Property 3: Discontinuity of WCVE Under Horizon / Measurement Changes -/

section HorizonDiscontinuity

private lemma pair_clusterMean_sub {M d m : ℕ} {a b : Fin M} (hab : a ≠ b)
    (Y : Fin M → Matrix (Fin d) (Fin (m + 1)) ℝ) :
    Y a - clusterMean {a, b} Y = (2 : ℝ)⁻¹ • (Y a - Y b) := by
  have hne : ({a, b} : Finset (Fin M)).Nonempty := ⟨a, by simp⟩
  have hcard : (({a, b} : Finset (Fin M)).card : ℝ) = 2 := by
    rw [Finset.card_pair hab]
    norm_num
  rw [clusterMean_eq_smul_sum hne Y, hcard, Finset.sum_pair hab]
  ext r c
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

private lemma pair_trajClusterWCSS {M d m : ℕ} {a b : Fin M} (hab : a ≠ b)
    (Y : Fin M → Matrix (Fin d) (Fin (m + 1)) ℝ) :
    trajClusterWCSS {a, b} Y (clusterMean {a, b} Y) = (1 / 2) * ‖Y a - Y b‖ ^ 2 := by
  have hba : b ≠ a := hab.symm
  have hswap : ({b, a} : Finset (Fin M)) = {a, b} := Finset.pair_comm b a
  have hsub_a := pair_clusterMean_sub hab Y
  have hsub_b : Y b - clusterMean {a, b} Y = (2 : ℝ)⁻¹ • (Y b - Y a) := by
    rw [← hswap]
    exact pair_clusterMean_sub hba Y
  rw [trajClusterWCSS_apply, Finset.sum_pair hab, hsub_a, hsub_b, norm_smul, norm_smul,
    norm_sub_rev (Y b) (Y a)]
  have hinv : ‖(2 : ℝ)⁻¹‖ = 1 / 2 := by norm_num
  rw [hinv]
  ring

private lemma pair_clusterMAD {M d m : ℕ} {a b : Fin M} (hab : a ≠ b)
    (Y : Fin M → Matrix (Fin d) (Fin (m + 1)) ℝ) :
    clusterMAD {a, b} Y = (1 / 2) * ‖Y a - Y b‖ := by
  have hba : b ≠ a := hab.symm
  have hswap : ({b, a} : Finset (Fin M)) = {a, b} := Finset.pair_comm b a
  have hsub_a := pair_clusterMean_sub hab Y
  have hsub_b : Y b - clusterMean {a, b} Y = (2 : ℝ)⁻¹ • (Y b - Y a) := by
    rw [← hswap]
    exact pair_clusterMean_sub hba Y
  have hcard : (({a, b} : Finset (Fin M)).card : ℝ) = 2 := by
    rw [Finset.card_pair hab]
    norm_num
  have hinv : ‖(2 : ℝ)⁻¹‖ = 1 / 2 := by norm_num
  rw [clusterMAD_apply, hcard, Finset.sum_pair hab, hsub_a, hsub_b, norm_smul, norm_smul,
    norm_sub_rev (Y b) (Y a), hinv]
  ring

private lemma optimal_two_cluster_fin3 {d m : ℕ} (Y : Fin 3 → Matrix (Fin d) (Fin (m + 1)) ℝ)
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (huniv : ∀ j : Fin 3, j = a ∨ j = b ∨ j = c)
    (hlt_ac : ‖Y a - Y b‖ ^ 2 < ‖Y a - Y c‖ ^ 2)
    (hlt_bc : ‖Y a - Y b‖ ^ 2 < ‖Y b - Y c‖ ^ 2) :
    (∃ assign₀ : Fin 3 → Fin 2, lloydEnergy Y assign₀ = (1 / 2) * ‖Y a - Y b‖ ^ 2) ∧
      ∀ assign : Fin 3 → Fin 2,
        (∀ assign' : Fin 3 → Fin 2, lloydEnergy Y assign ≤ lloydEnergy Y assign') →
        clusterSet assign (assign a) = {a, b} := by
  let assign₀ : Fin 3 → Fin 2 := fun j ↦ if j = c then 1 else 0
  have hc0 : clusterSet assign₀ 0 = {a, b} := by
    ext j
    rcases huniv j with rfl | rfl | rfl <;> simp [assign₀, hac, hbc, hac.symm, hbc.symm]
  have hc1 : clusterSet assign₀ 1 = {c} := by
    ext j
    rcases huniv j with rfl | rfl | rfl <;> simp [assign₀, hac, hbc]
  have henergy₀ : lloydEnergy Y assign₀ = (1 / 2) * ‖Y a - Y b‖ ^ 2 := by
    rw [lloydEnergy_apply, trajPartitionWCSS_apply, Fin.sum_univ_two]
    simp only [lloydUpdateMeans_apply, hc0, hc1, trajClusterWCSS_singleton, add_zero]
    exact pair_trajClusterWCSS hab Y
  refine ⟨⟨assign₀, henergy₀⟩, fun assign hopt ↦ ?_⟩
  have hbound : lloydEnergy Y assign ≤ (1 / 2) * ‖Y a - Y b‖ ^ 2 :=
    (hopt assign₀).trans_eq henergy₀
  have hpair_lb : ∀ {u v : Fin 3} (huv : u ≠ v), assign u = assign v →
      (1 / 2) * ‖Y u - Y v‖ ^ 2 ≤ lloydEnergy Y assign := by
    intro u v huv heq
    let l := assign u
    have hsub : ({u, v} : Finset (Fin 3)) ⊆ clusterSet assign l := by
      intro w hw
      rw [mem_clusterSet_iff]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · rfl
      · rw [Finset.mem_singleton.mp hw', heq.symm]
    have h1 : trajClusterWCSS {u, v} Y (clusterMean {u, v} Y) ≤
        trajClusterWCSS {u, v} Y (clusterMean (clusterSet assign l) Y) :=
      trajClusterWCSS_centroid_le {u, v} Y _
    have h2 : trajClusterWCSS {u, v} Y (clusterMean (clusterSet assign l) Y) ≤
        trajClusterWCSS (clusterSet assign l) Y (clusterMean (clusterSet assign l) Y) := by
      simp only [trajClusterWCSS_apply]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have h3 : trajClusterWCSS (clusterSet assign l) Y (clusterMean (clusterSet assign l) Y) ≤
        lloydEnergy Y assign := by
      rw [lloydEnergy_apply, trajPartitionWCSS_apply]
      have hle := Finset.single_le_sum
        (f := fun l' : Fin 2 ↦
          trajClusterWCSS (clusterSet assign l') Y (lloydUpdateMeans Y assign l'))
        (fun l' _ ↦ trajClusterWCSS_nonneg _ Y _) (Finset.mem_univ l)
      simpa only [lloydUpdateMeans_apply] using hle
    rw [← pair_trajClusterWCSS huv Y]
    exact (h1.trans h2).trans h3
  have h_not_ac : assign a ≠ assign c := fun hac_eq ↦ by
    linarith [hpair_lb hac hac_eq]
  have h_not_bc : assign b ≠ assign c := fun hbc_eq ↦ by
    linarith [hpair_lb hbc hbc_eq]
  have hab_eq : assign a = assign b := by
    have ha2 := (assign a).isLt
    have hb2 := (assign b).isLt
    have hc2 := (assign c).isLt
    have h1 : (assign a).1 ≠ (assign c).1 := fun h ↦ h_not_ac (Fin.ext h)
    have h2 : (assign b).1 ≠ (assign c).1 := fun h ↦ h_not_bc (Fin.ext h)
    exact Fin.ext (by omega)
  ext j
  rw [mem_clusterSet_iff, Finset.mem_insert, Finset.mem_singleton]
  rcases huniv j with rfl | rfl | rfl
  · simp
  · simp [hab.symm, hab_eq.symm]
  · simp [hac.symm, hbc.symm, h_not_ac.symm]

private lemma coordOne_fin2_eq_inner (p : EuclideanSpace ℝ (Fin 2)) :
    p 1 = ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

private noncomputable def shearField (f : ℝ → ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun t p ↦ (f t * Real.sin ((Real.pi / 2) * p 1)) •
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private lemma contDiff_shearField {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Function.uncurry (shearField f)) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hfun : Function.uncurry (shearField f) = fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (f q.1 * Real.sin ((Real.pi / 2) * L q.2)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    funext ⟨t, p⟩
    have hLp : L p = p 1 := (coordOne_fin2_eq_inner p).symm
    simp [shearField, hLp]
  rw [hfun]
  have h1 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ f q.1 :=
    hf.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      Real.sin ((Real.pi / 2) * L q.2) :=
    Real.contDiff_sin.comp (contDiff_const.mul (L.contDiff.comp contDiff_snd))
  exact (h1.mul h2).smul contDiff_const

private lemma lipschitz_shearField {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ t : ℝ, |f t| ≤ B) (t : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖shearField f t p - shearField f t q‖ ≤ (B * (Real.pi / 2)) * ‖p - q‖ := by
  have he0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hsub : shearField f t p - shearField f t q =
      (f t * (Real.sin ((Real.pi / 2) * p 1) - Real.sin ((Real.pi / 2) * q 1))) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    simp only [shearField, ← sub_smul]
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
  calc |f t| * |Real.sin ((Real.pi / 2) * p 1) - Real.sin ((Real.pi / 2) * q 1)|
      ≤ B * ((Real.pi / 2) * ‖p - q‖) :=
        mul_le_mul (hf t) hsin (abs_nonneg _) hB
    _ = (B * (Real.pi / 2)) * ‖p - q‖ := by ring

private lemma nonautFlowGlobal_shearField {f F : ℝ → ℝ} {B : ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hB : 0 ≤ B) (hf_bound : ∀ t : ℝ, |f t| ≤ B)
    (hF0 : F 0 = 0) (hF : ∀ t : ℝ, HasDerivAt F (f t) t)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ODE.nonautFlowGlobal (shearField f) 0 p₀ t =
      p₀ + (F t * Real.sin ((Real.pi / 2) * p₀ 1)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ p₀ + (F r * Real.sin ((Real.pi / 2) * p₀ 1)) • e₀
  have hγ0 : γ 0 = p₀ := by simp [γ, hF0]
  have hγ_deriv : ∀ r : ℝ, HasDerivAt γ (shearField f r (γ r)) r := fun r ↦ by
    have hcoord : γ r 1 = p₀ 1 := by
      simp [γ, e₀, PiLp.add_apply, PiLp.smul_apply]
    have hvec : HasDerivAt γ
        ((f r * Real.sin ((Real.pi / 2) * p₀ 1)) • e₀) r :=
      (((hF r).mul_const _).smul_const e₀).const_add p₀
    simpa [shearField, e₀, hcoord] using hvec
  exact (ODE.eq_nonautFlowGlobal_of_hasDerivAt (contDiff_shearField hf_smooth).continuous
    (lipschitz_shearField hB hf_bound) hγ0 hγ_deriv t).symm

private lemma matrix_fin2_fin2_norm_sq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ ^ 2 = (A 0 0) ^ 2 + (A 0 1) ^ 2 + ((A 1 0) ^ 2 + (A 1 1) ^ 2) := by
  rw [frobenius_norm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]

private lemma matrix_fin2_fin3_norm_sq (A : Matrix (Fin 2) (Fin 3) ℝ) :
    ‖A‖ ^ 2 = (A 0 0) ^ 2 + (A 0 1) ^ 2 + (A 0 2) ^ 2 +
      ((A 1 0) ^ 2 + (A 1 1) ^ 2 + (A 1 2) ^ 2) := by
  rw [frobenius_norm_sq, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]

private lemma trajectoryMatrixGlobal_shearField_zero {f F : ℝ → ℝ} {B : ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hB : 0 ≤ B) (hf_bound : ∀ t : ℝ, |f t| ≤ B)
    (hF0 : F 0 = 0) (hF : ∀ t : ℝ, HasDerivAt F (f t) t)
    (T : ℝ) (n : ℕ) (p₀ : EuclideanSpace ℝ (Fin 2)) (i : Fin (n + 1)) :
    trajectoryMatrixGlobal (shearField f) 0 T n p₀ 0 i =
      p₀ 0 + F (timeGrid 0 T n i) * Real.sin ((Real.pi / 2) * p₀ 1) := by
  rw [trajectoryMatrixGlobal_apply, nonautFlowGlobal_shearField hf_smooth hB hf_bound hF0 hF p₀]
  simp [PiLp.add_apply, PiLp.smul_apply]

private lemma trajectoryMatrixGlobal_shearField_one {f F : ℝ → ℝ} {B : ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hB : 0 ≤ B) (hf_bound : ∀ t : ℝ, |f t| ≤ B)
    (hF0 : F 0 = 0) (hF : ∀ t : ℝ, HasDerivAt F (f t) t)
    (T : ℝ) (n : ℕ) (p₀ : EuclideanSpace ℝ (Fin 2)) (i : Fin (n + 1)) :
    trajectoryMatrixGlobal (shearField f) 0 T n p₀ 1 i = p₀ 1 := by
  rw [trajectoryMatrixGlobal_apply, nonautFlowGlobal_shearField hf_smooth hB hf_bound hF0 hF p₀]
  simp [PiLp.add_apply, PiLp.smul_apply]

private lemma shearField_traj_sub_norm_sq_one {f F : ℝ → ℝ} {B : ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hB : 0 ≤ B) (hf_bound : ∀ t : ℝ, |f t| ≤ B)
    (hF0 : F 0 = 0) (hF : ∀ t : ℝ, HasDerivAt F (f t) t)
    (T : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖trajectoryMatrixGlobal (shearField f) 0 T 1 p -
        trajectoryMatrixGlobal (shearField f) 0 T 1 q‖ ^ 2 =
      (p 0 - q 0) ^ 2 +
        (p 0 - q 0 + F T * (Real.sin ((Real.pi / 2) * p 1) -
          Real.sin ((Real.pi / 2) * q 1))) ^ 2 +
        2 * (p 1 - q 1) ^ 2 := by
  have hg0 : timeGrid 0 T 1 0 = 0 := by simp [timeGrid_apply]
  have hg1 : timeGrid 0 T 1 1 = T := by simp [timeGrid_apply]
  rw [matrix_fin2_fin2_norm_sq]
  simp only [Matrix.sub_apply,
    trajectoryMatrixGlobal_shearField_zero hf_smooth hB hf_bound hF0 hF,
    trajectoryMatrixGlobal_shearField_one hf_smooth hB hf_bound hF0 hF, hg0, hg1, hF0]
  ring

private lemma shearField_traj_sub_norm_sq_two {f F : ℝ → ℝ} {B : ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hB : 0 ≤ B) (hf_bound : ∀ t : ℝ, |f t| ≤ B)
    (hF0 : F 0 = 0) (hF : ∀ t : ℝ, HasDerivAt F (f t) t)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖trajectoryMatrixGlobal (shearField f) 0 1 2 p -
        trajectoryMatrixGlobal (shearField f) 0 1 2 q‖ ^ 2 =
      (p 0 - q 0) ^ 2 +
        (p 0 - q 0 + F (1 / 2) * (Real.sin ((Real.pi / 2) * p 1) -
          Real.sin ((Real.pi / 2) * q 1))) ^ 2 +
        (p 0 - q 0 + F 1 * (Real.sin ((Real.pi / 2) * p 1) -
          Real.sin ((Real.pi / 2) * q 1))) ^ 2 +
        3 * (p 1 - q 1) ^ 2 := by
  have hg0 : timeGrid 0 1 2 0 = 0 := by simp [timeGrid_apply]
  have hg1 : timeGrid 0 1 2 1 = 1 / 2 := by simp [timeGrid_apply]
  have hg2 : timeGrid 0 1 2 2 = 1 := by simp [timeGrid_apply]
  rw [matrix_fin2_fin3_norm_sq]
  simp only [Matrix.sub_apply,
    trajectoryMatrixGlobal_shearField_zero hf_smooth hB hf_bound hF0 hF,
    trajectoryMatrixGlobal_shearField_one hf_smooth hB hf_bound hF0 hF, hg0, hg1, hg2, hF0]
  ring

/-- **Measurement / grid-refinement discontinuity of WCVE on genuine ODE trajectories**: there
exist a $C^\infty$ globally spatially Lipschitz velocity field
`u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` and $M = 3$ injective initial
conditions `x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)` such that, when trajectory matrices are
generated via `trajectoryMatrixGlobal u 0 1 n (x₀ j)` at $n = 1$ versus $n = 2$, every global
$k = 2$ WCSS minimizer switches the cluster of $j = 0$ from $\{0, 1\}$ to $\{0, 2\}$ and strictly
jumps `pointWCVEMAD` from $\log(1/2)$ to $\log(\sqrt{310}/6)$. -/
theorem wcve_discontinuous_in_horizon :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∃ K ≥ 0, ∀ t p q, ‖u t p - u t q‖ ≤ K * ‖p - q‖) ∧
      Function.Injective x₀ ∧
      let X₁ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
        fun j ↦ trajectoryMatrixGlobal u 0 1 1 (x₀ j)
      let X₂ : Fin 3 → Matrix (Fin 2) (Fin 3) ℝ :=
        fun j ↦ trajectoryMatrixGlobal u 0 1 2 (x₀ j)
      ∀ (assign₁ assign₂ : Fin 3 → Fin 2),
        (∀ a : Fin 3 → Fin 2, lloydEnergy X₁ assign₁ ≤ lloydEnergy X₁ a) →
        (∀ a : Fin 3 → Fin 2, lloydEnergy X₂ assign₂ ≤ lloydEnergy X₂ a) →
        clusterSet assign₁ (assign₁ 0) = {0, 1} ∧
        clusterSet assign₂ (assign₂ 0) = {0, 2} ∧
        pointWCVEMAD 1 X₁ assign₁ 0 < pointWCVEMAD 2 X₂ assign₂ 0 := by
  let f : ℝ → ℝ := fun t ↦ 20 * Real.pi * Real.sin (2 * Real.pi * t)
  let F : ℝ → ℝ := fun t ↦ 10 * (1 - Real.cos (2 * Real.pi * t))
  let u := shearField f
  let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![3, -1]]
  have hf_smooth : ContDiff ℝ ∞ f :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hB : (0 : ℝ) ≤ 20 * Real.pi := by positivity
  have hf_bound : ∀ t : ℝ, |f t| ≤ 20 * Real.pi := fun t ↦ by
    rw [show f t = (20 * Real.pi) * Real.sin (2 * Real.pi * t) from rfl, abs_mul,
      abs_of_nonneg hB]
    exact mul_le_of_le_one_right hB (Real.abs_sin_le_one _)
  have hF0 : F 0 = 0 := by simp [F]
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (f t) t := fun t ↦ by
    have hlin : HasDerivAt (fun r ↦ 2 * Real.pi * r) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hcos : HasDerivAt (fun r ↦ Real.cos (2 * Real.pi * r))
        (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t :=
      (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hlin
    convert ((hasDerivAt_const t (1 : ℝ)).sub hcos).const_mul 10 using 1
    simp only [f]
    ring
  have hinj : Function.Injective x₀ := fun j₁ j₂ heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | norm_num [x₀] at h0
  refine ⟨u, x₀, contDiff_shearField hf_smooth,
    ⟨20 * Real.pi * (Real.pi / 2), by positivity, lipschitz_shearField hB hf_bound⟩,
    hinj, ?_⟩
  intro X₁ X₂ assign₁ assign₂ hopt₁ hopt₂
  have hF_eval : F (1 / 2) = 20 ∧ F 1 = 0 := by
    refine ⟨?_, by simp [F]⟩
    simp only [F, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    norm_num
  have hsin_x : Real.sin ((Real.pi / 2) * (x₀ 0) 1) = 0 ∧
      Real.sin ((Real.pi / 2) * (x₀ 1) 1) = 1 ∧
      Real.sin ((Real.pi / 2) * (x₀ 2) 1) = -1 :=
    ⟨by simp [x₀], by simp [x₀], by simp [x₀]⟩
  have hnorms₁ : ‖X₁ 0 - X₁ 1‖ ^ 2 = 4 ∧ ‖X₁ 0 - X₁ 2‖ ^ 2 = 20 ∧
      ‖X₁ 1 - X₁ 2‖ ^ 2 = 16 := by
    simp only [X₁, u, shearField_traj_sub_norm_sq_one hf_smooth hB hf_bound hF0 hF_deriv,
      hF_eval.2, hsin_x.1, hsin_x.2.1, hsin_x.2.2]
    norm_num [x₀]
  have hnorms₂ : ‖X₂ 0 - X₂ 2‖ ^ 2 = 310 ∧ ‖X₂ 0 - X₂ 1‖ ^ 2 = 446 ∧
      ‖X₂ 2 - X₂ 1‖ ^ 2 = 1464 := by
    simp only [X₂, u, shearField_traj_sub_norm_sq_two hf_smooth hB hf_bound hF0 hF_deriv,
      hF_eval.1, hF_eval.2, hsin_x.1, hsin_x.2.1, hsin_x.2.2]
    norm_num [x₀]
  have huniv012 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := fun j ↦ by fin_cases j <;> simp
  have huniv021 : ∀ j : Fin 3, j = 0 ∨ j = 2 ∨ j = 1 := fun j ↦ by fin_cases j <;> simp
  have hc₁ : clusterSet assign₁ (assign₁ 0) = {0, 1} :=
    (optimal_two_cluster_fin3 X₁ (by decide) (by decide) (by decide) huniv012
      (by rw [hnorms₁.1, hnorms₁.2.1]; norm_num)
      (by rw [hnorms₁.1, hnorms₁.2.2]; norm_num)).2 assign₁ hopt₁
  have hc₂ : clusterSet assign₂ (assign₂ 0) = {0, 2} :=
    (optimal_two_cluster_fin3 X₂ (by decide) (by decide) (by decide) huniv021
      (by rw [hnorms₂.1, hnorms₂.2.1]; norm_num)
      (by rw [hnorms₂.1, hnorms₂.2.2]; norm_num)).2 assign₂ hopt₂
  have hn1 : ‖X₁ 0 - X₁ 1‖ = 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorms₁.1, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hn2 : ‖X₂ 0 - X₂ 2‖ = Real.sqrt 310 := by
    rw [← hnorms₂.1, Real.sqrt_sq (norm_nonneg _)]
  have hmad₁ : wcveMADScale 1 {0, 1} X₁ = 1 / 2 := by
    rw [wcveMADScale_apply, pair_clusterMAD (by decide) X₁, hn1]
    norm_num
  have hmad₂ : wcveMADScale 2 {0, 2} X₂ = Real.sqrt 310 / 6 := by
    rw [wcveMADScale_apply, pair_clusterMAD (by decide) X₂, hn2]
    norm_num
    ring
  have hlt_scale : wcveMADScale 1 {0, 1} X₁ < wcveMADScale 2 {0, 2} X₂ := by
    rw [hmad₁, hmad₂]
    have hsqrt_gt : (3 : ℝ) < Real.sqrt 310 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  refine ⟨hc₁, hc₂, ?_⟩
  rw [pointWCVEMAD_apply, pointWCVEMAD_apply, hc₁, hc₂, wcveMAD_apply, wcveMAD_apply]
  exact Real.log_lt_log (by rw [hmad₁]; norm_num) hlt_scale

/-- **Terminal-time ($t_n = T$) jump discontinuity of optimal MAD dispersion on genuine ODE
trajectories**: there exist a $C^\infty$ autonomous globally spatially Lipschitz velocity field
`u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` and $M = 3$ injective initial
conditions `x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)` such that, for
`XT j := trajectoryMatrixGlobal u 0 T 1 (x₀ j)` ($n = 1$), as the terminal time $T$ crosses
$T_* = 1 / 2$, every global $k = 2$ WCSS minimizer jumps `wcveMADScale` at $j = 0$ from
$\ge 1 / 2 > 0$ (for $0 \le T < 1/2$) to $0$ (for $1/2 < T \le 1$). -/
theorem wcveMADScale_discontinuous_at_horizon :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∃ K ≥ 0, ∀ t p q, ‖u t p - u t q‖ ≤ K * ‖p - q‖) ∧
      Function.Injective x₀ ∧
      (∀ T : ℝ, 0 ≤ T → T < 1 / 2 →
        let XT : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
          fun j ↦ trajectoryMatrixGlobal u 0 T 1 (x₀ j)
        ∀ assign : Fin 3 → Fin 2,
          (∀ a : Fin 3 → Fin 2, lloydEnergy XT assign ≤ lloydEnergy XT a) →
          (1 / 2 : ℝ) ≤ wcveMADScale 1 (clusterSet assign (assign 0)) XT) ∧
      (∀ T : ℝ, 1 / 2 < T → T ≤ 1 →
        let XT : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
          fun j ↦ trajectoryMatrixGlobal u 0 T 1 (x₀ j)
        ∀ assign : Fin 3 → Fin 2,
          (∀ a : Fin 3 → Fin 2, lloydEnergy XT assign ≤ lloydEnergy XT a) →
          wcveMADScale 1 (clusterSet assign (assign 0)) XT = 0) := by
  let f : ℝ → ℝ := fun _ ↦ 8
  let F : ℝ → ℝ := fun t ↦ 8 * t
  let u := shearField f
  let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![6, 0]]
  have hf_smooth : ContDiff ℝ ∞ f := contDiff_const
  have hB : (0 : ℝ) ≤ 8 := by norm_num
  have hf_bound : ∀ t : ℝ, |f t| ≤ 8 := fun _ ↦ by norm_num [f]
  have hF0 : F 0 = 0 := by simp [F]
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (f t) t := fun t ↦ by
    simpa [F, f] using ((hasDerivAt_id t).const_mul 8)
  have hinj : Function.Injective x₀ := fun j₁ j₂ heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | norm_num [x₀] at h0
  have hsin_x : Real.sin ((Real.pi / 2) * (x₀ 0) 1) = 0 ∧
      Real.sin ((Real.pi / 2) * (x₀ 1) 1) = 1 ∧
      Real.sin ((Real.pi / 2) * (x₀ 2) 1) = 0 :=
    ⟨by simp [x₀], by simp [x₀], by simp [x₀]⟩
  have hdists (T : ℝ) :
      ‖trajectoryMatrixGlobal u 0 T 1 (x₀ 0) -
          trajectoryMatrixGlobal u 0 T 1 (x₀ 1)‖ ^ 2 = 3 + (1 + 8 * T) ^ 2 ∧
        ‖trajectoryMatrixGlobal u 0 T 1 (x₀ 0) -
          trajectoryMatrixGlobal u 0 T 1 (x₀ 2)‖ ^ 2 = 72 ∧
        ‖trajectoryMatrixGlobal u 0 T 1 (x₀ 1) -
          trajectoryMatrixGlobal u 0 T 1 (x₀ 2)‖ ^ 2 = 27 + (5 - 8 * T) ^ 2 := by
    dsimp only [u]
    rw [shearField_traj_sub_norm_sq_one hf_smooth hB hf_bound hF0 hF_deriv,
      shearField_traj_sub_norm_sq_one hf_smooth hB hf_bound hF0 hF_deriv,
      shearField_traj_sub_norm_sq_one hf_smooth hB hf_bound hF0 hF_deriv,
      hsin_x.1, hsin_x.2.1, hsin_x.2.2]
    dsimp only [F]
    exact ⟨by norm_num [x₀]; ring, by norm_num [x₀], by norm_num [x₀]; ring⟩
  refine ⟨u, x₀, contDiff_shearField hf_smooth,
    ⟨8 * (Real.pi / 2), by positivity, lipschitz_shearField hB hf_bound⟩,
    hinj, ?_, ?_⟩
  · intro T hT0 hTh XT assign hopt
    have ⟨hd01, hd02, hd12⟩ :
        ‖XT 0 - XT 1‖ ^ 2 = 3 + (1 + 8 * T) ^ 2 ∧
          ‖XT 0 - XT 2‖ ^ 2 = 72 ∧
          ‖XT 1 - XT 2‖ ^ 2 = 27 + (5 - 8 * T) ^ 2 := hdists T
    have huniv012 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := fun j ↦ by fin_cases j <;> simp
    have hlt1 : ‖XT 0 - XT 1‖ ^ 2 < ‖XT 0 - XT 2‖ ^ 2 := by
      rw [hd01, hd02]
      exact (fun (t : ℝ) (ht0 : 0 ≤ t) (hth : t < 1 / 2) ↦
        show 3 + (1 + 8 * t) ^ 2 < 72 by nlinarith) T hT0 hTh
    have hlt2 : ‖XT 0 - XT 1‖ ^ 2 < ‖XT 1 - XT 2‖ ^ 2 := by
      rw [hd01, hd12]
      exact (fun (t : ℝ) (ht0 : 0 ≤ t) (hth : t < 1 / 2) ↦
        show 3 + (1 + 8 * t) ^ 2 < 27 + (5 - 8 * t) ^ 2 by nlinarith) T hT0 hTh
    have hc : clusterSet assign (assign 0) = {0, 1} :=
      (optimal_two_cluster_fin3 XT (by decide) (by decide) (by decide) huniv012
        hlt1 hlt2).2 assign hopt
    rw [hc, wcveMADScale_apply, pair_clusterMAD (by decide) XT,
      show (1 : ℝ) / ((1 : ℕ) + 1) = 1 / 2 by norm_num]
    exact (fun (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (heq : s ^ 2 = 3 + (1 + 8 * t) ^ 2) ↦
      show (1 / 2 : ℝ) ≤ (1 / 2) * ((1 / 2) * s) by nlinarith)
      ‖XT 0 - XT 1‖ T (norm_nonneg _) hT0 hd01
  · intro T hTh hT1 XT assign hopt
    have ⟨hd01, hd02, hd12⟩ :
        ‖XT 0 - XT 1‖ ^ 2 = 3 + (1 + 8 * T) ^ 2 ∧
          ‖XT 0 - XT 2‖ ^ 2 = 72 ∧
          ‖XT 1 - XT 2‖ ^ 2 = 27 + (5 - 8 * T) ^ 2 := hdists T
    have hd10 : ‖XT 1 - XT 0‖ ^ 2 = 3 + (1 + 8 * T) ^ 2 := by
      rw [norm_sub_rev]; exact hd01
    have hd20 : ‖XT 2 - XT 0‖ ^ 2 = 72 := by
      rw [norm_sub_rev]; exact hd02
    have huniv120 : ∀ j : Fin 3, j = 1 ∨ j = 2 ∨ j = 0 := fun j ↦ by fin_cases j <;> simp
    have hlt1 : ‖XT 1 - XT 2‖ ^ 2 < ‖XT 1 - XT 0‖ ^ 2 := by
      rw [hd12, hd10]
      exact (fun (t : ℝ) (hth : 1 / 2 < t) (ht1 : t ≤ 1) ↦
        show 27 + (5 - 8 * t) ^ 2 < 3 + (1 + 8 * t) ^ 2 by nlinarith) T hTh hT1
    have hlt2 : ‖XT 1 - XT 2‖ ^ 2 < ‖XT 2 - XT 0‖ ^ 2 := by
      rw [hd12, hd20]
      exact (fun (t : ℝ) (hth : 1 / 2 < t) (ht1 : t ≤ 1) ↦
        show 27 + (5 - 8 * t) ^ 2 < 72 by nlinarith) T hTh hT1
    have hc12 : clusterSet assign (assign 1) = {1, 2} :=
      (optimal_two_cluster_fin3 XT (by decide) (by decide) (by decide) huniv120
        hlt1 hlt2).2 assign hopt
    have hc0 : clusterSet assign (assign 0) = {0} := by
      have h0_not : (0 : Fin 3) ∉ clusterSet assign (assign 1) := by simp [hc12]
      have h12_mem : (1 : Fin 3) ∈ clusterSet assign (assign 1) ∧
          (2 : Fin 3) ∈ clusterSet assign (assign 1) := by simp [hc12]
      rw [mem_clusterSet_iff] at h0_not
      rw [mem_clusterSet_iff, mem_clusterSet_iff] at h12_mem
      ext j
      rw [mem_clusterSet_iff, Finset.mem_singleton]
      fin_cases j
      · simp
      · simp [Ne.symm h0_not]
      · have h20 : assign 2 ≠ assign 0 := fun h20 ↦ h0_not (h20.symm.trans h12_mem.2)
        simp [h20]
    rw [hc0, wcveMADScale_apply, clusterMAD_singleton, mul_zero]

end HorizonDiscontinuity

/-! ### 5. Property 4: $k$-Monotonicity, MAD–Variance–SD Bounds, and $k \to M$ Behavior -/

section MonotonicityAndBounds

/-- Global minimum of the $k$-means within-cluster sum of squares over all label assignments
`assign : Fin M → Fin k`. -/
@[expose] noncomputable def minWCSS {M d n : ℕ} (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (k : ℕ) [NeZero k] : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun assign : Fin M → Fin k ↦ lloydEnergy X assign)
lemma minWCSS_def {M d n : ℕ} (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (k : ℕ) [NeZero k] :
    minWCSS X k =
      Finset.univ.inf' Finset.univ_nonempty (fun assign : Fin M → Fin k ↦ lloydEnergy X assign) :=
  rfl
@[simp, grind =]
lemma minWCSS_apply {M d n : ℕ} (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (k : ℕ) [NeZero k] :
    minWCSS X k =
      Finset.univ.inf' Finset.univ_nonempty (fun assign : Fin M → Fin k ↦ lloydEnergy X assign) :=
  rfl

/-- `minWCSS X k` is bounded above by `lloydEnergy X assign` for every `assign : Fin M → Fin k`. -/
theorem minWCSS_le_lloydEnergy {M d n : ℕ} (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    {k : ℕ} [NeZero k] (assign : Fin M → Fin k) :
    minWCSS X k ≤ lloydEnergy X assign := by
  rw [minWCSS_apply]
  exact Finset.inf'_le _ (Finset.mem_univ assign)

/-- Nonnegativity of `minWCSS`. -/
theorem minWCSS_nonneg {M d n : ℕ} (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (k : ℕ) [NeZero k] : 0 ≤ minWCSS X k := by
  rw [minWCSS_apply, Finset.le_inf'_iff]
  intro assign _
  exact lloydEnergy_nonneg X assign

/-- Existence of a global WCSS-minimizing assignment attaining `minWCSS X k`. -/
theorem exists_lloydEnergy_eq_minWCSS {M d n : ℕ} (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (k : ℕ) [NeZero k] :
    ∃ assign : Fin M → Fin k, lloydEnergy X assign = minWCSS X k := by
  rw [minWCSS_apply]
  obtain ⟨assign, _, h⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a : Fin M → Fin k ↦ lloydEnergy X a)
  exact ⟨assign, h.symm⟩

/-- **Antitonicity of optimal WCSS in the cluster count $k$**: for `k₁ ≤ k₂`, increasing the
number of clusters can only reduce or preserve `minWCSS`. -/
theorem minWCSS_antitone {M d n : ℕ} (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂] (hk : k₁ ≤ k₂) :
    minWCSS X k₂ ≤ minWCSS X k₁ := by
  obtain ⟨assign, hassign⟩ := exists_lloydEnergy_eq_minWCSS X k₁
  let assign' : Fin M → Fin k₂ := fun j ↦ Fin.castLE hk (assign j)
  have hcluster : ∀ j : Fin M, clusterSet assign' (assign' j) = clusterSet assign (assign j) := by
    intro j
    ext j'
    simp only [mem_clusterSet_iff, assign', (Fin.castLE_injective hk).eq_iff]
  have henergy : lloydEnergy X assign' = lloydEnergy X assign := by
    rw [lloydEnergy_eq_sum_frobenius_sq, lloydEnergy_eq_sum_frobenius_sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [lloydUpdateMeans_apply, hcluster j]
  exact (minWCSS_le_lloydEnergy X assign').trans (henergy.trans hassign).le

/-- **Vanishing of optimal WCSS for $k \ge M$**: once the cluster budget reaches or exceeds the
number of trajectories `M`, `minWCSS X k = 0`. -/
theorem minWCSS_eq_zero_of_le {M d n : ℕ} (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    {k : ℕ} [NeZero k] (hMk : M ≤ k) : minWCSS X k = 0 := by
  let assign : Fin M → Fin k := Fin.castLE hMk
  have hsingle : ∀ j : Fin M, clusterSet assign (assign j) = {j} := by
    intro j
    ext j'
    simp only [mem_clusterSet_iff, Finset.mem_singleton, assign, (Fin.castLE_injective hMk).eq_iff]
  have henergy : lloydEnergy X assign = 0 := by
    rw [lloydEnergy_eq_sum_frobenius_sq]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [lloydUpdateMeans_apply, hsingle j, clusterMean_singleton, sub_self, norm_zero,
      zero_pow two_ne_zero]
  exact le_antisymm ((minWCSS_le_lloydEnergy X assign).trans_eq henergy) (minWCSS_nonneg X k)

/-- **Cauchy–Schwarz / Jensen MAD–variance inequality**: on any nonempty cluster `C`, the squared
cluster MAD never exceeds the within-cluster variance `clusterVar C X`. -/
theorem clusterMAD_sq_le_clusterVar {M d n : ℕ} {C : Finset (Fin M)} (hC : C.Nonempty)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    clusterMAD C X ^ 2 ≤ clusterVar C X := by
  have hcard_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq C (fun _ ↦ (1 : ℝ))
    (fun j ↦ ‖X j - clusterMean C X‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [clusterMAD_apply, clusterVar_apply, trajClusterWCSS_apply, div_pow]
  calc (∑ x ∈ C, ‖X x - clusterMean C X‖) ^ 2 / (C.card : ℝ) ^ 2
      ≤ (C.card : ℝ) * (∑ x ∈ C, ‖X x - clusterMean C X‖ ^ 2) / (C.card : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hcs (sq_nonneg _)
    _ = (∑ x ∈ C, ‖X x - clusterMean C X‖ ^ 2) / (C.card : ℝ) := by
        rw [sq, mul_div_mul_left _ _ hcard_pos.ne']

/-- Square-root form of the MAD–variance inequality on any nonempty cluster `C`:
`clusterMAD C X ≤ Real.sqrt (clusterVar C X)`. -/
theorem clusterMAD_le_sqrt_clusterVar {M d n : ℕ} {C : Finset (Fin M)} (hC : C.Nonempty)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    clusterMAD C X ≤ Real.sqrt (clusterVar C X) :=
  Real.le_sqrt_of_sq_le (clusterMAD_sq_le_clusterVar hC X)

/-- Sharpness witness for dimensional scaling on genuine ODE trajectories: for a smooth
nonautonomous globally Lipschitz planar shear flow at small transverse displacement,
`clusterVar C X < clusterMAD C X` holds even though `clusterMAD C X ^ 2 ≤ clusterVar C X`. -/
theorem exists_clusterVar_lt_clusterMAD :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∃ K ≥ 0, ∀ t p q, ‖u t p - u t q‖ ≤ K * ‖p - q‖) ∧
      Function.Injective x₀ ∧
      let X : Fin 2 → Matrix (Fin 2) (Fin 4) ℝ :=
        fun j ↦ trajectoryMatrixGlobal u 0 1 3 (x₀ j)
      let C : Finset (Fin 2) := {0, 1}
      0 < clusterMAD C X ∧ clusterVar C X < clusterMAD C X := by
  let f : ℝ → ℝ := fun t ↦ (1 / 2) * Real.cos t
  let F : ℝ → ℝ := fun t ↦ (1 / 2) * Real.sin t
  let u := shearField f
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 1 / 3]]
  have hf_smooth : ContDiff ℝ ∞ f := contDiff_const.mul Real.contDiff_cos
  have hB : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hf_bound : ∀ t : ℝ, |f t| ≤ 1 / 2 := fun t ↦ by
    rw [show f t = (1 / 2) * Real.cos t from rfl, abs_mul, abs_of_nonneg hB]
    exact mul_le_of_le_one_right hB (Real.abs_cos_le_one t)
  have hF0 : F 0 = 0 := by simp [F]
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (f t) t := fun t ↦
    (Real.hasDerivAt_sin t).const_mul (1 / 2)
  have hinj : Function.Injective x₀ := fun j₁ j₂ heq ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | norm_num [x₀] at h1
  refine ⟨u, x₀, contDiff_shearField hf_smooth,
    ⟨(1 / 2) * (Real.pi / 2), by positivity, lipschitz_shearField hB hf_bound⟩, hinj, ?_⟩
  intro X C
  have hrow0 (c : Fin 4) : ((X 0 - X 1) 0 c) ^ 2 ≤ 1 / 4 := by
    have heq : (X 0 - X 1) 0 c =
        -(F (timeGrid 0 1 3 c) * Real.sin ((Real.pi / 2) * (1 / 3))) := by
      dsimp only [X, u]
      rw [Matrix.sub_apply,
        trajectoryMatrixGlobal_shearField_zero hf_smooth hB hf_bound hF0 hF_deriv,
        trajectoryMatrixGlobal_shearField_zero hf_smooth hB hf_bound hF0 hF_deriv]
      norm_num [x₀]
    have habs : |(X 0 - X 1) 0 c| ≤ 1 / 2 := by
      rw [heq, abs_neg, abs_mul,
        show F (timeGrid 0 1 3 c) = (1 / 2) * Real.sin (timeGrid 0 1 3 c) from rfl,
        abs_mul, abs_of_nonneg hB]
      calc (1 / 2) * |Real.sin (timeGrid 0 1 3 c)| * |Real.sin ((Real.pi / 2) * (1 / 3))|
          ≤ (1 / 2) * |Real.sin (timeGrid 0 1 3 c)| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ = (1 / 2) * |Real.sin (timeGrid 0 1 3 c)| := mul_one _
        _ ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hB
        _ = 1 / 2 := by norm_num
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, sq_le_sq]
    simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using habs
  have hrow1 (c : Fin 4) : (X 0 - X 1) 1 c = -(1 / 3 : ℝ) := by
    dsimp only [X, u]
    rw [Matrix.sub_apply,
      trajectoryMatrixGlobal_shearField_one hf_smooth hB hf_bound hF0 hF_deriv,
      trajectoryMatrixGlobal_shearField_one hf_smooth hB hf_bound hF0 hF_deriv]
    norm_num [x₀]
  have hsq_bounds : (4 / 9 : ℝ) ≤ ‖X 0 - X 1‖ ^ 2 ∧ ‖X 0 - X 1‖ ^ 2 ≤ 13 / 9 := by
    rw [frobenius_norm_sq, Fin.sum_univ_two]
    have hs1 : ∑ c : Fin 4, ((X 0 - X 1) 1 c) ^ 2 = 4 / 9 := by
      simp only [hrow1]; norm_num
    have hs0_nn : 0 ≤ ∑ c : Fin 4, ((X 0 - X 1) 0 c) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs0_le : ∑ c : Fin 4, ((X 0 - X 1) 0 c) ^ 2 ≤ 1 := by
      calc ∑ c : Fin 4, ((X 0 - X 1) 0 c) ^ 2
          ≤ ∑ _c : Fin 4, (1 / 4 : ℝ) := Finset.sum_le_sum fun c _ ↦ hrow0 c
        _ = 1 := by norm_num
    rw [hs1]
    exact (fun (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) ↦
      show (4 / 9 : ℝ) ≤ a + 4 / 9 ∧ a + 4 / 9 ≤ 13 / 9 by constructor <;> linarith)
      _ hs0_nn hs0_le
  have hvar : clusterVar C X = (1 / 4) * ‖X 0 - X 1‖ ^ 2 := by
    rw [clusterVar_apply, show C = {0, 1} from rfl,
      pair_trajClusterWCSS (by decide) X, Finset.card_pair (by decide)]
    norm_num; ring
  have hmad : clusterMAD C X = (1 / 2) * ‖X 0 - X 1‖ :=
    pair_clusterMAD (by decide) X
  rw [hvar, hmad]
  exact (fun (s : ℝ) (hs0 : 0 ≤ s) (hlo : 4 / 9 ≤ s ^ 2) (hhi : s ^ 2 ≤ 13 / 9) ↦
    show 0 < (1 / 2) * s ∧ (1 / 4) * s ^ 2 < (1 / 2) * s by
      have hpos : 0 < s := by nlinarith
      have hlt2 : s < 2 := by nlinarith
      exact ⟨by linarith, by nlinarith⟩)
    ‖X 0 - X 1‖ (norm_nonneg _) hsq_bounds.1 hsq_bounds.2

/-- Sharp sample-SD comparison on clusters of cardinality `2 ≤ C.card`:
`clusterMAD C X ≤ Real.sqrt (((C.card : ℝ) - 1) / (C.card : ℝ)) * clusterSD C X`. -/
theorem clusterMAD_le_sqrt_div_mul_clusterSD {M d n : ℕ} {C : Finset (Fin M)} (hC : 2 ≤ C.card)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    clusterMAD C X ≤ Real.sqrt (((C.card : ℝ) - 1) / (C.card : ℝ)) * clusterSD C X := by
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hcard_pos : (0 : ℝ) < C.card := by
    have h2R : (2 : ℝ) ≤ C.card := by exact_mod_cast hC
    linarith
  have hsub_pos : (0 : ℝ) < (C.card : ℝ) - 1 := by
    have h2R : (2 : ℝ) ≤ C.card := by exact_mod_cast hC
    linarith
  have hvar_eq : clusterVar C X =
      (((C.card : ℝ) - 1) / (C.card : ℝ)) *
        (trajClusterWCSS C X (clusterMean C X) / ((C.card : ℝ) - 1)) := by
    rw [clusterVar_apply]
    field_simp [hcard_pos.ne', hsub_pos.ne']
  refine (clusterMAD_le_sqrt_clusterVar hCne X).trans_eq ?_
  rw [hvar_eq, Real.sqrt_mul (div_nonneg hsub_pos.le hcard_pos.le), clusterSD_apply]

/-- Within-cluster MAD never exceeds sample within-cluster SD (`clusterMAD C X ≤ clusterSD C X`)
for any cluster with `2 ≤ C.card`. -/
theorem clusterMAD_le_clusterSD {M d n : ℕ} {C : Finset (Fin M)} (hC : 2 ≤ C.card)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    clusterMAD C X ≤ clusterSD C X := by
  have hcard_pos : (0 : ℝ) < C.card := by
    have h2R : (2 : ℝ) ≤ C.card := by exact_mod_cast hC
    linarith
  have hfac_le : Real.sqrt (((C.card : ℝ) - 1) / (C.card : ℝ)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact (div_le_one hcard_pos).mpr (by linarith)
  exact (clusterMAD_le_sqrt_div_mul_clusterSD hC X).trans
    (mul_le_of_le_one_left (clusterSD_nonneg C X) hfac_le)

/-- On any cluster with `0 < clusterMAD C X`, Bessel's correction `(|C| - 1) / |C| < 1` forces the
strict inequality `wcveMAD n C X < wcveSD n C X`. -/
theorem wcveMAD_lt_wcveSD {M d : ℕ} (n : ℕ) {C : Finset (Fin M)}
    {X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ} (hpos : 0 < clusterMAD C X) :
    wcveMAD n C X < wcveSD n C X := by
  have hex := (clusterMAD_pos_iff C X).mp hpos
  have h2 : 2 ≤ C.card := card_ge_two_of_exists_ne hex
  have hsd_pos : 0 < clusterSD C X := (clusterSD_pos_iff C X).mpr hex
  have hcard_pos : (0 : ℝ) < C.card := by
    have h2R : (2 : ℝ) ≤ C.card := by exact_mod_cast h2
    linarith
  have hsub_nn : 0 ≤ (C.card : ℝ) - 1 := by
    have h2R : (2 : ℝ) ≤ C.card := by exact_mod_cast h2
    linarith
  have hfac_lt : Real.sqrt (((C.card : ℝ) - 1) / (C.card : ℝ)) < 1 :=
    calc Real.sqrt (((C.card : ℝ) - 1) / (C.card : ℝ))
        < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_nonneg hsub_nn hcard_pos.le)
            ((div_lt_one hcard_pos).mpr (by linarith))
      _ = 1 := Real.sqrt_one
  have hmad_lt_sd : clusterMAD C X < clusterSD C X :=
    (clusterMAD_le_sqrt_div_mul_clusterSD h2 X).trans_lt
      (mul_lt_of_lt_one_left hsd_pos hfac_lt)
  have hscale_pos : 0 < wcveMADScale n C X := by
    rw [wcveMADScale_apply]
    exact mul_pos (by positivity) hpos
  have hscale_lt : wcveMADScale n C X < wcveSDScale n C X := by
    rw [wcveMADScale_apply, wcveSDScale_apply]
    exact mul_lt_mul_of_pos_left hmad_lt_sd (by positivity)
  rw [wcveMAD_apply, wcveSD_apply]
  exact Real.log_lt_log hscale_pos hscale_lt

/-- On any cluster with `0 < clusterMAD C X`, `wcveMAD n C X ≤ wcveSD n C X`. -/
theorem wcveMAD_le_wcveSD {M d : ℕ} (n : ℕ) {C : Finset (Fin M)}
    {X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ} (hpos : 0 < clusterMAD C X) :
    wcveMAD n C X ≤ wcveSD n C X :=
  (wcveMAD_lt_wcveSD n hpos).le

/-- **Weighted partition MAD–WCSS inequality**: summing $|C_l|\,\mathrm{MAD}(C_l)^2$ over all
clusters $l$ is bounded above by the total partition WCSS around the empirical means. -/
theorem weighted_sq_clusterMAD_le_wcss {M k d n : ℕ}
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (assign : Fin M → Fin k) :
    ∑ l : Fin k, ((clusterSet assign l).card : ℝ) * clusterMAD (clusterSet assign l) X ^ 2 ≤
      trajPartitionWCSS X assign (lloydUpdateMeans X assign) := by
  rw [trajPartitionWCSS_apply]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [lloydUpdateMeans_apply]
  let C := clusterSet assign l
  by_cases hC : C.Nonempty
  · have hcard_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
    calc (C.card : ℝ) * clusterMAD C X ^ 2
        ≤ (C.card : ℝ) * clusterVar C X :=
          mul_le_mul_of_nonneg_left (clusterMAD_sq_le_clusterVar hC X) hcard_pos.le
      _ = trajClusterWCSS C X (clusterMean C X) := by
          rw [clusterVar_apply, mul_div_cancel₀ _ hcard_pos.ne']
  · simp [C, Finset.not_nonempty_iff_eq_empty.mp hC]

/-- **Logarithmic divergence as dispersion approaches zero**: as the cluster dispersion $\delta > 0$
tends to $0^+$, $\log(\delta / (n + 1))$ diverges to $-\infty$ (`Filter.atBot`). -/
theorem tendsto_log_div_atBot (n : ℕ) :
    Tendsto (fun δ : ℝ ↦ Real.log (δ / ((n : ℝ) + 1))) (𝓝[>] 0) atBot := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcont : Tendsto (fun δ : ℝ ↦ δ / ((n : ℝ) + 1)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [zero_div] using (continuous_id'.div_const ((n : ℝ) + 1)).tendsto (0 : ℝ)
  have hwithin : Tendsto (fun δ : ℝ ↦ δ / ((n : ℝ) + 1)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcont.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ div_pos hδ hn_pos)
  exact Real.tendsto_log_nhdsGT_zero.comp hwithin

end MonotonicityAndBounds

/-! ### 6. Property 5: $O(d n M)$ Evaluation Complexity Independent of $k$ -/

section Complexity

/-- **One-pass centroid WCSS identity**: on any nonempty cluster `C`, the within-cluster sum of
squares equals `(∑ j ∈ C, ‖X j‖ ^ 2) - C.card * ‖clusterMean C X‖ ^ 2`, permitting single-pass
accumulation over the `M` trajectories. -/
theorem trajClusterWCSS_eq_sum_norm_sq_sub {M d n : ℕ} {C : Finset (Fin M)} (hC : C.Nonempty)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    trajClusterWCSS C X (clusterMean C X) =
      (∑ j ∈ C, ‖X j‖ ^ 2) - (C.card : ℝ) * ‖clusterMean C X‖ ^ 2 := by
  have h0 := trajClusterWCSS_eq_centroid_add hC X 0
  rw [trajClusterWCSS_apply] at h0
  simp only [sub_zero] at h0
  linarith

/-- Regardless of the total cluster budget `k`, at most `M` clusters in `Finset.univ.image assign`
are nonempty. -/
theorem card_image_assign_le {M k : ℕ} (assign : Fin M → Fin k) :
    (Finset.univ.image assign).card ≤ M := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_image_le (f := assign) (s := (Finset.univ : Finset (Fin M)))

/-- Exact arithmetic operation count for evaluating WCVE across `M` trajectories of size
`d × (n + 1)` given label assignment `assign : Fin M → Fin k`, normalizing only the nonempty
clusters `Finset.univ.image assign`:
- `d * (n + 1) * M` additions to accumulate cluster matrix sums,
- `d * (n + 1) * (Finset.univ.image assign).card` divisions to form active cluster means,
- `3 * d * (n + 1) * M` operations to evaluate all trajectory deviations and norms,
- `3 * M + 3 * (Finset.univ.image assign).card` scalar count, normalization, logarithm, and
  takeoff-grid assignment operations. -/
@[expose] def wcveClusterEvalOps (d n : ℕ) {M k : ℕ} (assign : Fin M → Fin k) : ℕ :=
  4 * d * (n + 1) * M + d * (n + 1) * (Finset.univ.image assign).card +
    3 * M + 3 * (Finset.univ.image assign).card
lemma wcveClusterEvalOps_def (d n : ℕ) {M k : ℕ} (assign : Fin M → Fin k) :
    wcveClusterEvalOps d n assign =
      4 * d * (n + 1) * M + d * (n + 1) * (Finset.univ.image assign).card +
        3 * M + 3 * (Finset.univ.image assign).card := rfl
@[simp, grind =]
lemma wcveClusterEvalOps_apply (d n : ℕ) {M k : ℕ} (assign : Fin M → Fin k) :
    wcveClusterEvalOps d n assign =
      4 * d * (n + 1) * M + d * (n + 1) * (Finset.univ.image assign).card +
        3 * M + 3 * (Finset.univ.image assign).card := rfl

/-- Worst-case $k$-independent operation budget `5 * d * (n + 1) * M + 6 * M` for evaluating WCVE
given precomputed cluster labels on `M` trajectories in $\mathbb{R}^{d \times (n + 1)}$. -/
@[expose] def wcveEvalOps (d n M : ℕ) : ℕ :=
  5 * d * (n + 1) * M + 6 * M
lemma wcveEvalOps_def (d n M : ℕ) :
    wcveEvalOps d n M = 5 * d * (n + 1) * M + 6 * M := rfl
@[simp, grind =]
lemma wcveEvalOps_apply (d n M : ℕ) :
    wcveEvalOps d n M = 5 * d * (n + 1) * M + 6 * M := rfl

/-- For every cluster count `k` and assignment `assign : Fin M → Fin k`, the active-cluster
evaluation cost `wcveClusterEvalOps d n assign` is bounded by the $k$-independent budget
`wcveEvalOps d n M`. -/
theorem wcveClusterEvalOps_le_wcveEvalOps (d n : ℕ) {M k : ℕ} (assign : Fin M → Fin k) :
    wcveClusterEvalOps d n assign ≤ wcveEvalOps d n M := by
  have hcard : (Finset.univ.image assign).card ≤ M := card_image_assign_le assign
  have h1 : d * (n + 1) * (Finset.univ.image assign).card ≤ d * (n + 1) * M :=
    Nat.mul_le_mul_left (d * (n + 1)) hcard
  have h2 : 3 * (Finset.univ.image assign).card ≤ 3 * M :=
    Nat.mul_le_mul_left 3 hcard
  calc wcveClusterEvalOps d n assign
      = 4 * d * (n + 1) * M + d * (n + 1) * (Finset.univ.image assign).card +
          3 * M + 3 * (Finset.univ.image assign).card := rfl
    _ ≤ 4 * d * (n + 1) * M + d * (n + 1) * M + 3 * M + 3 * M := by omega
    _ = 5 * d * (n + 1) * M + 6 * M := by ring

/-- **$O(d n M)$ evaluation bound**: for `1 ≤ d` and `1 ≤ n`, `wcveEvalOps d n M ≤ 16 * d * n * M`
uniformly and independently of the number of clusters `k`. -/
theorem wcveEvalOps_le {d n M : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    wcveEvalOps d n M ≤ 16 * d * n * M := by
  have h1 : 1 ≤ d * n := Nat.mul_le_mul hd hn
  have hM : 6 * M ≤ 6 * (d * n) * M := by
    calc 6 * M = 6 * 1 * M := by ring
      _ ≤ 6 * (d * n) * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 6 h1)
  have hn1 : n + 1 ≤ 2 * n := by omega
  have hmain : 5 * d * (n + 1) * M ≤ 10 * d * n * M := by
    calc 5 * d * (n + 1) * M ≤ 5 * d * (2 * n) * M :=
          Nat.mul_le_mul_right M (Nat.mul_le_mul_left (5 * d) hn1)
      _ = 10 * d * n * M := by ring
  rw [wcveEvalOps_apply]
  calc 5 * d * (n + 1) * M + 6 * M
      ≤ 10 * d * n * M + 6 * (d * n) * M := Nat.add_le_add hmain hM
    _ = 16 * d * n * M := by ring

end Complexity

end Papers.arxiv_2212_12647
