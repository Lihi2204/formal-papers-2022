module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. U. Jamilov, "A family of non-Volterra
   quadratic operators corresponding to permutations", arXiv:2210.05107,
   https://arxiv.org/abs/2210.05107v1, DOI: https://doi.org/10.46298/cm.10135. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.QuadraticStochastic.CoordinateSimplex
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Definitions and Basic Properties for Permutation Quadratic Stochastic Operators

This module formalizes the Section 2 definitions and Section 3 operator constructions from
U. U. Jamilov, *A family of non-Volterra quadratic operators corresponding to permutations*
(`arXiv:2210.05107`, *Communications in Mathematics* 31 (2023), Issue 1, pp. 31–44), using the
canonical `Dynamics.simplex`, `Dynamics.QuadraticStochasticOperator`, `Dynamics.IsVolterraCubic`,
`TauCeti.stdSimplexBoundary`, `omegaLimit`, and `Equiv.Perm.cycleFactorsFinset` carriers.

## Main declarations

- `IsRegularQSO`, `IsErgodicQSO`, `IsRegularQSO.isErgodicQSO`,
  `mem_simplex_and_isFixedPt_of_tendsto_iterate`: regularity, Ulam ergodicity, and the basic
  relation that regular QSOs are ergodic and trajectory limits are fixed points.
- `omegaLimitSet`, `IsLyapunovOn`, `IsLyapunov`: the $\omega$-limit set $\omega_V(x^{(0)})$ via
  Mathlib's `omegaLimit` and Lyapunov functions on subsets of the simplex.
- `simplexBoundary`, `simplexInterior`, `upperSimplex`, `lastVertex`, `gammaSet`, `fixedManifold`,
  `invariantZeroFace`, `cycleSum`, `fixedCoord`, `invariantCycleLevel`, `invariantCycleRatio`:
  simplex regions, invariant subsets, and coordinate functionals from Sections 2–3.
- `fMap`, `permCoeff`, `permQSO`, `convexPermQSO`: the one-dimensional quadratic map $f$, the
  permutation QSO $V_\pi$, and the convex combination family
  $V_\alpha = \alpha V_1 + (1 - \alpha) V_\pi$, together with coordinate evaluation formulas,
  non-Volterra verification (`not_isVolterraCubic_convexPermQSO`, `not_isVolterraCubic_permQSO`,
  `isVolterraCubic_convexPermQSO_zero`), and forward invariance of `upperSimplex`.
- `permOrbit`, `idLimitPt`, `permLimitPt`, `convexLimitPt`: permutation orbits and the explicit
  limit points $\widetilde{x}$, $x_\xi^r$, and $b \in X$ appearing in Theorems 3.1 and 3.5.
-/

public section

namespace Papers.arxiv_2210_05107

open Filter Dynamics
open scoped Topology BigOperators

/-! ### 1. General QSO Dynamical Definitions (Section 2) -/

section GeneralQSO

variable {ι : Type*} [Fintype ι]

/-- A quadratic stochastic operator `V` on `simplex ι` is *regular* if for every initial point
`x ∈ simplex ι`, the trajectory `n ↦ V (V^[n] x)` converges (equivalently `V^[n] x` converges). -/
def IsRegularQSO (V : QuadraticStochasticOperator ι) : Prop :=
  ∀ x ∈ simplex ι, ∃ L : ι → ℝ, Tendsto (fun n : ℕ ↦ V (V^[n] x)) atTop (𝓝 L)

/-- Definitional unfolding of `IsRegularQSO`. -/
theorem isRegularQSO_def (V : QuadraticStochasticOperator ι) :
    IsRegularQSO V =
      ∀ x ∈ simplex ι, ∃ L : ι → ℝ, Tendsto (fun n : ℕ ↦ V (V^[n] x)) atTop (𝓝 L) := by
  rfl

/-- Characterization of `IsRegularQSO` in terms of `V^[n] x`. -/
theorem isRegularQSO_iff_iterate (V : QuadraticStochasticOperator ι) :
    IsRegularQSO V ↔
      ∀ x ∈ simplex ι, ∃ L : ι → ℝ, Tendsto (fun n : ℕ ↦ V^[n] x) atTop (𝓝 L) := by
  simp only [isRegularQSO_def]
  constructor
  · intro h x hx
    obtain ⟨L, hL⟩ := h x hx
    refine ⟨L, ?_⟩
    have hshift : (fun n : ℕ ↦ V (V^[n] x)) = fun n : ℕ ↦ V^[n + 1] x := by
      ext n
      rw [Function.iterate_succ_apply']
    rw [hshift] at hL
    exact (tendsto_add_atTop_iff_nat 1).mp hL
  · intro h x hx
    obtain ⟨L, hL⟩ := h x hx
    refine ⟨L, ?_⟩
    have hshift : (fun n : ℕ ↦ V (V^[n] x)) = fun n : ℕ ↦ V^[n + 1] x := by
      ext n
      rw [Function.iterate_succ_apply']
    rw [hshift]
    exact (tendsto_add_atTop_iff_nat 1).mpr hL

/-- Any limit point of a convergent trajectory of a QSO belongs to the simplex and is a fixed
point of `V` (Section 2 remark). -/
theorem mem_simplex_and_isFixedPt_of_tendsto_iterate (V : QuadraticStochasticOperator ι)
    {x L : ι → ℝ} (hx : x ∈ simplex ι)
    (hL : Tendsto (fun n : ℕ ↦ V^[n] x) atTop (𝓝 L)) :
    L ∈ simplex ι ∧ Function.IsFixedPt V L := by
  have hmem : L ∈ simplex ι :=
    isClosed_simplex.mem_of_tendsto hL (Eventually.of_forall fun n ↦ V.iterate_mem_simplex n hx)
  have hL1 : Tendsto (fun n : ℕ ↦ V (V^[n] x)) atTop (𝓝 (V L)) :=
    (V.continuous.tendsto L).comp hL
  have hL2 : Tendsto (fun n : ℕ ↦ V (V^[n] x)) atTop (𝓝 L) := by
    have hshift : (fun n : ℕ ↦ V (V^[n] x)) = fun n : ℕ ↦ V^[n + 1] x := by
      ext n
      rw [Function.iterate_succ_apply']
    rw [hshift]
    exact (tendsto_add_atTop_iff_nat 1).mpr hL
  exact ⟨hmem, tendsto_nhds_unique hL1 hL2⟩

/-- A quadratic stochastic operator `V` on `simplex ι` is *ergodic* (in Ulam's Cesàro sense) if for
every initial point `x ∈ simplex ι`, the Cesàro averages `(1 / n) ∑_{k < n} V^[k] x` converge. -/
def IsErgodicQSO (V : QuadraticStochasticOperator ι) : Prop :=
  ∀ x ∈ simplex ι,
    ∃ L : ι → ℝ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, V^[k] x) atTop (𝓝 L)

/-- Definitional unfolding of `IsErgodicQSO`. -/
theorem isErgodicQSO_def (V : QuadraticStochasticOperator ι) :
    IsErgodicQSO V =
      ∀ x ∈ simplex ι,
        ∃ L : ι → ℝ,
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, V^[k] x) atTop (𝓝 L) := by
  rfl

/-- Every regular QSO is ergodic (Section 2 remark). -/
theorem IsRegularQSO.isErgodicQSO {V : QuadraticStochasticOperator ι} (hV : IsRegularQSO V) :
    IsErgodicQSO V := by
  intro x hx
  obtain ⟨L, hL⟩ := (isRegularQSO_iff_iterate V).mp hV x hx
  exact ⟨L, hL.cesaro_smul⟩

/-- The $\omega$-limit set $\omega_V(x_0)$ of a trajectory $\{V^n(x_0) : n \in \mathbb{N}\}$,
defined via Mathlib's canonical `omegaLimit`. -/
def omegaLimitSet (V : QuadraticStochasticOperator ι) (x₀ : ι → ℝ) : Set (ι → ℝ) :=
  omegaLimit atTop (fun n x ↦ V^[n] x) {x₀}

/-- Definitional unfolding of `omegaLimitSet`. -/
theorem omegaLimitSet_def (V : QuadraticStochasticOperator ι) (x₀ : ι → ℝ) :
    omegaLimitSet V x₀ = omegaLimit atTop (fun n x ↦ V^[n] x) {x₀} := by
  rfl

/-- Membership in `omegaLimitSet V x₀` is equivalent to being a cluster point of `n ↦ V^[n] x₀`. -/
@[simp]
theorem mem_omegaLimitSet_iff (V : QuadraticStochasticOperator ι) {x₀ y : ι → ℝ} :
    y ∈ omegaLimitSet V x₀ ↔ MapClusterPt y atTop (fun n : ℕ ↦ V^[n] x₀) := by
  rw [omegaLimitSet_def, mem_omegaLimit_singleton_iff_mapClusterPt]

/-- If the trajectory `n ↦ V^[n] x₀` converges to `L`, then `omegaLimitSet V x₀ = {L}`. -/
theorem omegaLimitSet_eq_singleton_of_tendsto (V : QuadraticStochasticOperator ι)
    {x₀ L : ι → ℝ} (hL : Tendsto (fun n : ℕ ↦ V^[n] x₀) atTop (𝓝 L)) :
    omegaLimitSet V x₀ = {L} := by
  ext y
  rw [mem_omegaLimitSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hy
    exact eq_of_nhds_neBot (Filter.NeBot.mono hy (inf_le_inf_left (𝓝 y) hL))
  · rintro rfl
    exact hL.mapClusterPt

/-- A continuous function `φ : (ι → ℝ) → ℝ` on a set `S` is a *Lyapunov function* for `V` on `S`
if `φ (V x) ≥ φ x` for all `x ∈ S` or `φ (V x) ≤ φ x` for all `x ∈ S`. -/
def IsLyapunovOn (V : QuadraticStochasticOperator ι) (S : Set (ι → ℝ))
    (φ : (ι → ℝ) → ℝ) : Prop :=
  ContinuousOn φ S ∧ ((∀ x ∈ S, φ x ≤ φ (V x)) ∨ (∀ x ∈ S, φ (V x) ≤ φ x))

/-- Definitional unfolding of `IsLyapunovOn`. -/
theorem isLyapunovOn_def (V : QuadraticStochasticOperator ι) (S : Set (ι → ℝ))
    (φ : (ι → ℝ) → ℝ) :
    IsLyapunovOn V S φ =
      (ContinuousOn φ S ∧ ((∀ x ∈ S, φ x ≤ φ (V x)) ∨ (∀ x ∈ S, φ (V x) ≤ φ x))) := by
  rfl

/-- Characterization of `IsLyapunovOn`. -/
@[simp]
theorem isLyapunovOn_iff {V : QuadraticStochasticOperator ι} {S : Set (ι → ℝ)}
    {φ : (ι → ℝ) → ℝ} :
    IsLyapunovOn V S φ ↔
      ContinuousOn φ S ∧ ((∀ x ∈ S, φ x ≤ φ (V x)) ∨ (∀ x ∈ S, φ (V x) ≤ φ x)) := by
  rfl

/-- A Lyapunov function for `V` on the entire simplex `simplex ι` (Section 2 definition). -/
def IsLyapunov (V : QuadraticStochasticOperator ι) (φ : (ι → ℝ) → ℝ) : Prop :=
  IsLyapunovOn V (simplex ι) φ

/-- Definitional unfolding of `IsLyapunov`. -/
theorem isLyapunov_def (V : QuadraticStochasticOperator ι) (φ : (ι → ℝ) → ℝ) :
    IsLyapunov V φ = IsLyapunovOn V (simplex ι) φ := by
  rfl

/-- Characterization of `IsLyapunov`. -/
@[simp]
theorem isLyapunov_iff {V : QuadraticStochasticOperator ι} {φ : (ι → ℝ) → ℝ} :
    IsLyapunov V φ ↔
      ContinuousOn φ (simplex ι) ∧
        ((∀ x ∈ simplex ι, φ x ≤ φ (V x)) ∨ (∀ x ∈ simplex ι, φ (V x) ≤ φ x)) := by
  rfl

end GeneralQSO

section SimplexBoundaryInterior

/-- Boundary $\partial S^{m-1}$ of the standard simplex, via `TauCeti.stdSimplexBoundary`. -/
def simplexBoundary (ι : Type*) : Set (ι → ℝ) :=
  TauCeti.stdSimplexBoundary ι

/-- Definitional unfolding of `simplexBoundary`. -/
theorem simplexBoundary_def (ι : Type*) :
    simplexBoundary ι = TauCeti.stdSimplexBoundary ι := by
  rfl

/-- Membership in `simplexBoundary ι`: points of `simplex ι` with at least one zero coordinate. -/
@[simp]
theorem mem_simplexBoundary_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    x ∈ simplexBoundary ι ↔ x ∈ simplex ι ∧ ∃ i : ι, x i = 0 := by
  rw [simplexBoundary_def, TauCeti.mem_stdSimplexBoundary, simplex_eq_range_stdSimplex_weights]

/-- Interior $\mathrm{int} S^{m-1}$ of the standard simplex: points with strictly positive
coordinates. -/
def simplexInterior (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x ∈ simplex ι | ∀ i : ι, 0 < x i}

/-- Definitional unfolding of `simplexInterior`. -/
theorem simplexInterior_def (ι : Type*) [Fintype ι] :
    simplexInterior ι = {x ∈ simplex ι | ∀ i : ι, 0 < x i} := by
  rfl

/-- Membership in `simplexInterior ι`. -/
@[simp]
theorem mem_simplexInterior_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    x ∈ simplexInterior ι ↔ x ∈ simplex ι ∧ ∀ i : ι, 0 < x i := by
  rfl

/-- On `simplex ι`, strict positivity of all coordinates is equivalent to positivity of their
product $x_1 \cdots x_m > 0$ (matching the Section 2 display for $\mathrm{int} S^{m-1}$). -/
theorem mem_simplexInterior_iff_prod_pos {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    x ∈ simplexInterior ι ↔ x ∈ simplex ι ∧ 0 < ∏ i : ι, x i := by
  simp only [mem_simplexInterior_iff, and_congr_right_iff]
  intro hx
  constructor
  · intro hpos
    exact Finset.prod_pos fun i _ ↦ hpos i
  · intro hprod i
    by_contra hi
    have h0 : x i = 0 := le_antisymm (not_lt.mp hi) (nonneg_of_mem_simplex hx i)
    have hzero : ∏ j : ι, x j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h0
    linarith

end SimplexBoundaryInterior

/-! ### 2. The One-Dimensional Map `fMap` and Simplex Subsets for $S^n \subset \mathbb{R}^{n+1}$ -/

section Regions

/-- The one-dimensional quadratic map $f(x) = 2x^2 - 2x + 1$ governing the last coordinate $x_m$. -/
def fMap (x : ℝ) : ℝ :=
  2 * x ^ 2 - 2 * x + 1

/-- Definitional unfolding of `fMap`. -/
theorem fMap_def : fMap = fun x : ℝ ↦ 2 * x ^ 2 - 2 * x + 1 := by
  rfl

/-- Pointwise evaluation of `fMap`. -/
@[simp]
theorem fMap_apply (x : ℝ) : fMap x = 2 * x ^ 2 - 2 * x + 1 := by
  rfl

/-- Completion of the square: $f(x) = 2(x - 1/2)^2 + 1/2$, hence $f(x) \ge 1/2$ for all $x$. -/
theorem half_le_fMap (x : ℝ) : (1 / 2 : ℝ) ≤ fMap x := by
  rw [fMap_apply]
  nlinarith [sq_nonneg (2 * x - 1)]

/-- For $x \in [0, 1]$, we have $f(x) \le 1$. -/
theorem fMap_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : fMap x ≤ 1 := by
  rw [fMap_apply]
  nlinarith

/-- For $x \in (0, 1)$, we have $f(x) < 1$. -/
theorem fMap_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : fMap x < 1 := by
  rw [fMap_apply]
  nlinarith

/-- The distinguished vertex $\mathbf{e}_m = (0, \dots, 0, 1) \in S^n$. -/
def lastVertex (n : ℕ) : Fin (n + 1) → ℝ :=
  Pi.single (Fin.last n) 1

/-- Definitional unfolding of `lastVertex`. -/
theorem lastVertex_def (n : ℕ) : lastVertex n = Pi.single (Fin.last n) 1 := by
  rfl

/-- Evaluation of `lastVertex n` at `Fin.castSucc k` is `0`. -/
@[simp]
theorem lastVertex_castSucc (n : ℕ) (k : Fin n) : lastVertex n (Fin.castSucc k) = 0 := by
  rw [lastVertex_def, Pi.single_eq_of_ne (Fin.castSucc_ne_last k)]

/-- Evaluation of `lastVertex n` at `Fin.last n` is `1`. -/
@[simp]
theorem lastVertex_last (n : ℕ) : lastVertex n (Fin.last n) = 1 := by
  rw [lastVertex_def, Pi.single_eq_same]

/-- `lastVertex n` lies in `simplex (Fin (n + 1))`. -/
theorem lastVertex_mem_simplex (n : ℕ) : lastVertex n ∈ simplex (Fin (n + 1)) :=
  single_mem_simplex (Fin.last n)

/-- A point `x ∈ simplex (Fin (n + 1))` equals `lastVertex n` iff `x (Fin.last n) = 1`. -/
theorem eq_lastVertex_iff_last_eq_one {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : x ∈ simplex (Fin (n + 1))) :
    x = lastVertex n ↔ x (Fin.last n) = 1 := by
  constructor
  · rintro rfl
    exact lastVertex_last n
  · intro h1
    have hsum : ∑ i : Fin n, x (Fin.castSucc i) = 0 := by
      have htot := sum_eq_one_of_mem_simplex hx
      rw [Fin.sum_univ_castSucc, h1] at htot
      linarith
    have hzero : ∀ i : Fin n, x (Fin.castSucc i) = 0 := fun i ↦ by
      have h := Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_ : j ∈ Finset.univ) ↦ nonneg_of_mem_simplex hx (Fin.castSucc j))
      exact h.mp hsum i (Finset.mem_univ i)
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [h1, lastVertex_last]
    · rw [hzero i, lastVertex_castSucc]

/-- The set $\Gamma = \{x \in S^n : x_m = 0\} \cup \{\mathbf{e}_m\}$ from Theorem 3.1/3.5. -/
def gammaSet (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x ∈ simplex (Fin (n + 1)) | x (Fin.last n) = 0} ∪ {lastVertex n}

/-- Definitional unfolding of `gammaSet`. -/
theorem gammaSet_def (n : ℕ) :
    gammaSet n = {x ∈ simplex (Fin (n + 1)) | x (Fin.last n) = 0} ∪ {lastVertex n} := by
  rfl

/-- Membership in `gammaSet n`. -/
@[simp]
theorem mem_gammaSet_iff {n : ℕ} {x : Fin (n + 1) → ℝ} :
    x ∈ gammaSet n ↔
      (x ∈ simplex (Fin (n + 1)) ∧ x (Fin.last n) = 0) ∨ x = lastVertex n := by
  rfl

/-- On `simplex (Fin (n + 1))`, membership in `gammaSet n` is equivalent to `x_m = 0 ∨ x_m = 1`. -/
theorem mem_gammaSet_iff_of_mem_simplex {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : x ∈ simplex (Fin (n + 1))) :
    x ∈ gammaSet n ↔ x (Fin.last n) = 0 ∨ x (Fin.last n) = 1 := by
  rw [mem_gammaSet_iff, eq_lastVertex_iff_last_eq_one hx]
  tauto

/-- A point `x ∈ simplex (Fin (n + 1))` lies outside `gammaSet n` iff `0 < x_m < 1`. -/
theorem mem_simplex_diff_gammaSet_iff {n : ℕ} {x : Fin (n + 1) → ℝ} :
    x ∈ simplex (Fin (n + 1)) \ gammaSet n ↔
      x ∈ simplex (Fin (n + 1)) ∧ 0 < x (Fin.last n) ∧ x (Fin.last n) < 1 := by
  constructor
  · rintro ⟨hx, hnot⟩
    rw [mem_gammaSet_iff_of_mem_simplex hx] at hnot
    push Not at hnot
    have h0 : 0 ≤ x (Fin.last n) := nonneg_of_mem_simplex hx (Fin.last n)
    have h1 : x (Fin.last n) ≤ 1 := le_one_of_mem_simplex hx (Fin.last n)
    exact ⟨hx, lt_of_le_of_ne h0 (Ne.symm hnot.1), lt_of_le_of_ne h1 hnot.2⟩
  · rintro ⟨hx, hpos, hlt⟩
    refine ⟨hx, ?_⟩
    rw [mem_gammaSet_iff_of_mem_simplex hx]
    rintro (h0 | h1) <;> linarith

/-- The forward-invariant upper half-simplex $S^n_{\ge 1/2} = \{x \in S^n : x_m \ge 1/2\}$. -/
def upperSimplex (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x ∈ simplex (Fin (n + 1)) | (1 / 2 : ℝ) ≤ x (Fin.last n)}

/-- Definitional unfolding of `upperSimplex`. -/
theorem upperSimplex_def (n : ℕ) :
    upperSimplex n = {x ∈ simplex (Fin (n + 1)) | (1 / 2 : ℝ) ≤ x (Fin.last n)} := by
  rfl

/-- Membership in `upperSimplex n`. -/
@[simp]
theorem mem_upperSimplex_iff {n : ℕ} {x : Fin (n + 1) → ℝ} :
    x ∈ upperSimplex n ↔ x ∈ simplex (Fin (n + 1)) ∧ (1 / 2 : ℝ) ≤ x (Fin.last n) := by
  rfl

/-- The coordinate sum $\varphi_\tau(x) = \sum_{k \in \mathrm{supp}(\tau)} x_k$ attached to a
cycle factor $\tau$ of $\pi$. -/
def cycleSum {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ k ∈ τ.support, x (Fin.castSucc k)

/-- Definitional unfolding of `cycleSum`. -/
theorem cycleSum_def {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin (n + 1) → ℝ) :
    cycleSum τ x = ∑ k ∈ τ.support, x (Fin.castSucc k) := by
  rfl

/-- Continuity of `cycleSum τ`. -/
theorem continuous_cycleSum {n : ℕ} (τ : Equiv.Perm (Fin n)) : Continuous (cycleSum τ) := by
  unfold cycleSum
  fun_prop

/-- The coordinate functional $\phi_k(x) = x_k$ for $k \in E_{m-1}$. -/
def fixedCoord {n : ℕ} (k : Fin n) (x : Fin (n + 1) → ℝ) : ℝ :=
  x (Fin.castSucc k)

/-- Definitional unfolding of `fixedCoord`. -/
theorem fixedCoord_def {n : ℕ} (k : Fin n) (x : Fin (n + 1) → ℝ) :
    fixedCoord k x = x (Fin.castSucc k) := by
  rfl

/-- Pointwise evaluation of `fixedCoord`. -/
@[simp]
theorem fixedCoord_apply {n : ℕ} (k : Fin n) (x : Fin (n + 1) → ℝ) :
    fixedCoord k x = x (Fin.castSucc k) := by
  rfl

/-- Continuity of `fixedCoord k`. -/
theorem continuous_fixedCoord {n : ℕ} (k : Fin n) : Continuous (fixedCoord k) :=
  continuous_apply (Fin.castSucc k)

/-- The invariant face $\Gamma_\beta = \{x \in S^n : \forall i \in \beta, x_i = 0\}$ from
Proposition 3.3(i). -/
def invariantZeroFace {n : ℕ} (β : Set (Fin n)) : Set (Fin (n + 1) → ℝ) :=
  {x ∈ simplex (Fin (n + 1)) | ∀ i ∈ β, x (Fin.castSucc i) = 0}

/-- Definitional unfolding of `invariantZeroFace`. -/
theorem invariantZeroFace_def {n : ℕ} (β : Set (Fin n)) :
    invariantZeroFace β = {x ∈ simplex (Fin (n + 1)) | ∀ i ∈ β, x (Fin.castSucc i) = 0} := by
  rfl

/-- Membership in `invariantZeroFace`. -/
@[simp]
theorem mem_invariantZeroFace_iff {n : ℕ} {β : Set (Fin n)} {x : Fin (n + 1) → ℝ} :
    x ∈ invariantZeroFace β ↔ x ∈ simplex (Fin (n + 1)) ∧ ∀ i ∈ β, x (Fin.castSucc i) = 0 := by
  rfl

/-- The invariant level set $M_{\mu, \tau} = \{x \in S^n : \varphi_\tau(x) = \mu, x_m = 1/2\}$
from Proposition 3.3(i). -/
def invariantCycleLevel {n : ℕ} (τ : Equiv.Perm (Fin n)) (μ : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {x ∈ simplex (Fin (n + 1)) | cycleSum τ x = μ ∧ x (Fin.last n) = 1 / 2}

/-- Definitional unfolding of `invariantCycleLevel`. -/
theorem invariantCycleLevel_def {n : ℕ} (τ : Equiv.Perm (Fin n)) (μ : ℝ) :
    invariantCycleLevel τ μ =
      {x ∈ simplex (Fin (n + 1)) | cycleSum τ x = μ ∧ x (Fin.last n) = 1 / 2} := by
  rfl

/-- Membership in `invariantCycleLevel`. -/
@[simp]
theorem mem_invariantCycleLevel_iff {n : ℕ} {τ : Equiv.Perm (Fin n)} {μ : ℝ}
    {x : Fin (n + 1) → ℝ} :
    x ∈ invariantCycleLevel τ μ ↔
      x ∈ simplex (Fin (n + 1)) ∧ cycleSum τ x = μ ∧ x (Fin.last n) = 1 / 2 := by
  rfl

/-- The invariant ratio set $M_{\nu, \tau_1, \tau_2} = \{x \in S^n : \varphi_{\tau_1}(x) =
\nu \varphi_{\tau_2}(x)\}$ from Proposition 3.3(i). -/
def invariantCycleRatio {n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n)) (ν : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {x ∈ simplex (Fin (n + 1)) | cycleSum τ₁ x = ν * cycleSum τ₂ x}

/-- Definitional unfolding of `invariantCycleRatio`. -/
theorem invariantCycleRatio_def {n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n)) (ν : ℝ) :
    invariantCycleRatio τ₁ τ₂ ν =
      {x ∈ simplex (Fin (n + 1)) | cycleSum τ₁ x = ν * cycleSum τ₂ x} := by
  rfl

/-- Membership in `invariantCycleRatio`. -/
@[simp]
theorem mem_invariantCycleRatio_iff {n : ℕ} {τ₁ τ₂ : Equiv.Perm (Fin n)} {ν : ℝ}
    {x : Fin (n + 1) → ℝ} :
    x ∈ invariantCycleRatio τ₁ τ₂ ν ↔
      x ∈ simplex (Fin (n + 1)) ∧ cycleSum τ₁ x = ν * cycleSum τ₂ x := by
  rfl

/-- The fixed-point set $X = \{x \in S^n : \forall \tau \in \mathrm{cycles}(\pi),
\forall k, l \in \mathrm{supp}(\tau), x_k = x_l \land x_m = 1/2\}$ (Prop. 3.3(ii)). -/
def fixedManifold {n : ℕ} (π : Equiv.Perm (Fin n)) : Set (Fin (n + 1) → ℝ) :=
  {x ∈ simplex (Fin (n + 1)) |
    (∀ τ ∈ π.cycleFactorsFinset, ∀ k ∈ τ.support, ∀ l ∈ τ.support,
      x (Fin.castSucc k) = x (Fin.castSucc l)) ∧
    x (Fin.last n) = 1 / 2}

/-- Definitional unfolding of `fixedManifold`. -/
theorem fixedManifold_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    fixedManifold π =
      {x ∈ simplex (Fin (n + 1)) |
        (∀ τ ∈ π.cycleFactorsFinset, ∀ k ∈ τ.support, ∀ l ∈ τ.support,
          x (Fin.castSucc k) = x (Fin.castSucc l)) ∧
        x (Fin.last n) = 1 / 2} := by
  rfl

/-- Membership in `fixedManifold π`. -/
@[simp]
theorem mem_fixedManifold_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {x : Fin (n + 1) → ℝ} :
    x ∈ fixedManifold π ↔
      x ∈ simplex (Fin (n + 1)) ∧
        (∀ τ ∈ π.cycleFactorsFinset, ∀ k ∈ τ.support, ∀ l ∈ τ.support,
          x (Fin.castSucc k) = x (Fin.castSucc l)) ∧
        x (Fin.last n) = 1 / 2 := by
  rfl

end Regions

/-! ### 3. Construction of $V_\pi$ and $V_\alpha$ as Canonical `QuadraticStochasticOperator`s -/

section Operators

/-- Cubic transition coefficients $p_{ij, k}^\pi$ of the permutation QSO $V_\pi$:
- if `i, j < n` or `i = j = last n`, all probability mass goes to `k = last n`;
- if one of `i, j` is `last n` and the other is `castSucc r`, all probability mass goes to
  `castSucc (π⁻¹ r)`. -/
def permCoeff {n : ℕ} (π : Equiv.Perm (Fin n)) (i j k : Fin (n + 1)) : ℝ :=
  if hi : i = Fin.last n then
    if hj : j = Fin.last n then
      if k = Fin.last n then 1 else 0
    else
      if k = Fin.castSucc (π⁻¹ (j.castPred hj)) then 1 else 0
  else
    if j = Fin.last n then
      if k = Fin.castSucc (π⁻¹ (i.castPred hi)) then 1 else 0
    else
      if k = Fin.last n then 1 else 0

/-- Definitional unfolding of `permCoeff`. -/
theorem permCoeff_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i j k : Fin (n + 1)) :
    permCoeff π i j k =
      if hi : i = Fin.last n then
        if hj : j = Fin.last n then
          if k = Fin.last n then 1 else 0
        else
          if k = Fin.castSucc (π⁻¹ (j.castPred hj)) then 1 else 0
      else
        if j = Fin.last n then
          if k = Fin.castSucc (π⁻¹ (i.castPred hi)) then 1 else 0
        else
          if k = Fin.last n then 1 else 0 := by
  rfl

private lemma permCoeff_nonneg {n : ℕ} (π : Equiv.Perm (Fin n)) (i j k : Fin (n + 1)) :
    0 ≤ permCoeff π i j k := by
  unfold permCoeff
  split_ifs <;> norm_num

private lemma permCoeff_symm {n : ℕ} (π : Equiv.Perm (Fin n)) (i j k : Fin (n + 1)) :
    permCoeff π i j k = permCoeff π j i k := by
  unfold permCoeff
  by_cases hi : i = Fin.last n <;> by_cases hj : j = Fin.last n <;> simp [hi, hj]

private lemma sum_permCoeff {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin (n + 1)) :
    ∑ k : Fin (n + 1), permCoeff π i j k = 1 := by
  unfold permCoeff
  by_cases hi : i = Fin.last n <;> by_cases hj : j = Fin.last n <;> simp [hi, hj]

/-- The non-Volterra permutation QSO $V_\pi$ from equation (3) of the paper. -/
def permQSO {n : ℕ} (π : Equiv.Perm (Fin n)) : QuadraticStochasticOperator (Fin (n + 1)) where
  coeff := permCoeff π
  coeff_nonneg := permCoeff_nonneg π
  coeff_symm := permCoeff_symm π
  sum_coeff := sum_permCoeff π

/-- Definitional unfolding of `(permQSO π).coeff`. -/
theorem permQSO_coeff_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permQSO π).coeff = permCoeff π := by
  rfl

/-- Coordinate formula for `permQSO π` on `Fin.castSucc k`:
$(V_\pi x)_k = 2 x_m x_{\pi(k)}$ (equation (3), first line). -/
theorem permQSO_apply_castSucc {n : ℕ} (π : Equiv.Perm (Fin n))
    (x : Fin (n + 1) → ℝ) (k : Fin n) :
    permQSO π x (Fin.castSucc k) = 2 * x (Fin.last n) * x (Fin.castSucc (π k)) := by
  rw [QuadraticStochasticOperator.apply_eq, permQSO_coeff_def]
  rw [Fin.sum_univ_castSucc]
  have h1 :
      ∑ i : Fin n, ∑ j : Fin (n + 1),
        permCoeff π (Fin.castSucc i) j (Fin.castSucc k) * x (Fin.castSucc i) * x j =
      x (Fin.castSucc (π k)) * x (Fin.last n) := by
    have hinner : ∀ i : Fin n,
        ∑ j : Fin (n + 1),
          permCoeff π (Fin.castSucc i) j (Fin.castSucc k) * x (Fin.castSucc i) * x j =
        if i = π k then x (Fin.castSucc i) * x (Fin.last n) else 0 := by
      intro i
      rw [Fin.sum_univ_castSucc]
      have hsub : ∑ j : Fin n,
          permCoeff π (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc k) *
            x (Fin.castSucc i) * x (Fin.castSucc j) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hc : permCoeff π (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc k) = 0 := by
          simp [permCoeff, Fin.castSucc_ne_last]
        rw [hc, zero_mul, zero_mul]
      rw [hsub, zero_add]
      have hlast : permCoeff π (Fin.castSucc i) (Fin.last n) (Fin.castSucc k) =
          if k = π⁻¹ i then 1 else 0 := by
        simp [permCoeff, Fin.castSucc_ne_last]
      rw [hlast]
      by_cases hik : i = π k
      · subst hik
        simp
      · have hki : k ≠ π⁻¹ i := fun h ↦ hik (by rw [h]; exact (π.apply_symm_apply i).symm)
        simp only [hki, hik, ↓reduceIte, zero_mul]
    simp_rw [hinner]
    simp
  have h2 :
      ∑ j : Fin (n + 1),
        permCoeff π (Fin.last n) j (Fin.castSucc k) * x (Fin.last n) * x j =
      x (Fin.last n) * x (Fin.castSucc (π k)) := by
    rw [Fin.sum_univ_castSucc]
    have hll : permCoeff π (Fin.last n) (Fin.last n) (Fin.castSucc k) = 0 := by
      simp [permCoeff, Fin.castSucc_ne_last]
    rw [hll, zero_mul, zero_mul, add_zero]
    have hterm : ∀ j : Fin n,
        permCoeff π (Fin.last n) (Fin.castSucc j) (Fin.castSucc k) *
          x (Fin.last n) * x (Fin.castSucc j) =
        if j = π k then x (Fin.last n) * x (Fin.castSucc j) else 0 := by
      intro j
      have hc : permCoeff π (Fin.last n) (Fin.castSucc j) (Fin.castSucc k) =
          if k = π⁻¹ j then 1 else 0 := by
        simp [permCoeff, Fin.castSucc_ne_last]
      rw [hc]
      by_cases hjk : j = π k
      · subst hjk
        simp
      · have hkj : k ≠ π⁻¹ j := fun h ↦ hjk (by rw [h]; exact (π.apply_symm_apply j).symm)
        simp only [hkj, hjk, ↓reduceIte, zero_mul]
    simp_rw [hterm]
    simp
  rw [h1, h2]
  ring

/-- Coordinate formula for `permQSO π` on `Fin.last n`:
$(V_\pi x)_m = x_m^2 + (\sum_{i=1}^{m-1} x_i)^2$ (equation (3), second line). -/
theorem permQSO_apply_last {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin (n + 1) → ℝ) :
    permQSO π x (Fin.last n) =
      x (Fin.last n) ^ 2 + (∑ i : Fin n, x (Fin.castSucc i)) ^ 2 := by
  rw [QuadraticStochasticOperator.apply_eq, permQSO_coeff_def, Fin.sum_univ_castSucc]
  have h1 :
      ∑ i : Fin n, ∑ j : Fin (n + 1),
        permCoeff π (Fin.castSucc i) j (Fin.last n) * x (Fin.castSucc i) * x j =
      (∑ i : Fin n, x (Fin.castSucc i)) ^ 2 := by
    have hinner : ∀ i : Fin n,
        ∑ j : Fin (n + 1),
          permCoeff π (Fin.castSucc i) j (Fin.last n) * x (Fin.castSucc i) * x j =
        x (Fin.castSucc i) * ∑ j : Fin n, x (Fin.castSucc j) := by
      intro i
      rw [Fin.sum_univ_castSucc]
      have hlast : permCoeff π (Fin.castSucc i) (Fin.last n) (Fin.last n) = 0 := by
        simp [permCoeff, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
      rw [hlast, zero_mul, zero_mul, add_zero]
      have hsub : ∀ j : Fin n,
          permCoeff π (Fin.castSucc i) (Fin.castSucc j) (Fin.last n) = 1 := by
        intro j
        simp [permCoeff, Fin.castSucc_ne_last]
      simp_rw [hsub, one_mul, Finset.mul_sum]
    simp_rw [hinner, ← Finset.sum_mul, sq]
  have h2 :
      ∑ j : Fin (n + 1),
        permCoeff π (Fin.last n) j (Fin.last n) * x (Fin.last n) * x j =
      x (Fin.last n) ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    have hsub : ∑ j : Fin n,
        permCoeff π (Fin.last n) (Fin.castSucc j) (Fin.last n) *
          x (Fin.last n) * x (Fin.castSucc j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hc : permCoeff π (Fin.last n) (Fin.castSucc j) (Fin.last n) = 0 := by
        simp [permCoeff, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
      rw [hc, zero_mul, zero_mul]
    rw [hsub, zero_add]
    have hll : permCoeff π (Fin.last n) (Fin.last n) (Fin.last n) = 1 := by
      simp [permCoeff]
    rw [hll]
    ring
  rw [h1, h2]
  ring

/-- The convex combination QSO $V_\alpha = \alpha V_1 + (1 - \alpha) V_\pi$ for $\alpha \in [0, 1]$
(equation (4) of the paper). -/
def convexPermQSO {n : ℕ} (π : Equiv.Perm (Fin n)) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : QuadraticStochasticOperator (Fin (n + 1)) where
  coeff i j k := α * permCoeff 1 i j k + (1 - α) * permCoeff π i j k
  coeff_nonneg i j k := by
    have h0 : 0 ≤ α := hα.1
    have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
    exact add_nonneg (mul_nonneg h0 (permCoeff_nonneg 1 i j k))
      (mul_nonneg h1 (permCoeff_nonneg π i j k))
  coeff_symm i j k := by
    rw [permCoeff_symm 1, permCoeff_symm π]
  sum_coeff i j := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_permCoeff 1, sum_permCoeff π]
    ring

/-- Definitional unfolding of `(convexPermQSO π α hα).coeff`. -/
theorem convexPermQSO_coeff_apply {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (i j k : Fin (n + 1)) :
    (convexPermQSO π α hα).coeff i j k =
      α * permCoeff 1 i j k + (1 - α) * permCoeff π i j k := by
  rfl

/-- Pointwise convex combination identity $V_\alpha(x) = \alpha V_{\mathrm{Id}}(x) +
(1 - \alpha) V_\pi(x)$. -/
theorem convexPermQSO_apply_eq_convex {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x : Fin (n + 1) → ℝ) :
    convexPermQSO π α hα x = α • permQSO 1 x + (1 - α) • permQSO π x := by
  ext k
  simp only [QuadraticStochasticOperator.apply_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    convexPermQSO_coeff_apply, permQSO_coeff_def]
  have hterm : ∀ i j : Fin (n + 1),
      (α * permCoeff 1 i j k + (1 - α) * permCoeff π i j k) * x i * x j =
        α * (permCoeff 1 i j k * x i * x j) +
          (1 - α) * (permCoeff π i j k * x i * x j) := fun i j ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Coordinate formula for `convexPermQSO` on `Fin.castSucc k` (equation (4), first line):
$(V_\alpha x)_k = 2 x_m (\alpha x_k + (1 - \alpha) x_{\pi(k)})$. -/
theorem convexPermQSO_apply_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x : Fin (n + 1) → ℝ) (k : Fin n) :
    convexPermQSO π α hα x (Fin.castSucc k) =
      2 * x (Fin.last n) * (α * x (Fin.castSucc k) + (1 - α) * x (Fin.castSucc (π k))) := by
  rw [convexPermQSO_apply_eq_convex, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, permQSO_apply_castSucc, permQSO_apply_castSucc]
  simp only [Equiv.Perm.coe_one, id_eq]
  ring

/-- Simplified coordinate formula on fixed points of $\pi$: for $k \notin \mathrm{supp}(\pi)$,
$(V_\alpha x)_k = 2 x_m x_k$ (equation (5), second line). -/
theorem convexPermQSO_apply_castSucc_of_notMem_support {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x : Fin (n + 1) → ℝ) {k : Fin n} (hk : k ∉ π.support) :
    convexPermQSO π α hα x (Fin.castSucc k) = 2 * x (Fin.last n) * x (Fin.castSucc k) := by
  rw [convexPermQSO_apply_castSucc, Equiv.Perm.notMem_support.mp hk]
  ring

/-- Coordinate formula for `convexPermQSO` on `Fin.last n` (equation (4), second line):
$(V_\alpha x)_m = x_m^2 + (\sum_{i=1}^{m-1} x_i)^2$. -/
theorem convexPermQSO_apply_last {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x : Fin (n + 1) → ℝ) :
    convexPermQSO π α hα x (Fin.last n) =
      x (Fin.last n) ^ 2 + (∑ i : Fin n, x (Fin.castSucc i)) ^ 2 := by
  rw [convexPermQSO_apply_eq_convex, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, permQSO_apply_last, permQSO_apply_last]
  ring

/-- On `simplex (Fin (n + 1))`, the last coordinate evolves via `fMap`:
$(V_\alpha x)_m = f(x_m) = 2 x_m^2 - 2 x_m + 1$. -/
theorem convexPermQSO_apply_last_eq_fMap {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {x : Fin (n + 1) → ℝ} (hx : x ∈ simplex (Fin (n + 1))) :
    convexPermQSO π α hα x (Fin.last n) = fMap (x (Fin.last n)) := by
  have hsum : ∑ i : Fin n, x (Fin.castSucc i) = 1 - x (Fin.last n) := by
    have htot := sum_eq_one_of_mem_simplex hx
    rw [Fin.sum_univ_castSucc] at htot
    linarith
  rw [convexPermQSO_apply_last, hsum, fMap_apply]
  ring

/-- When $\pi = 1$, $V_\alpha$ coincides with $V_1 = V_{\mathrm{Id}}$ for all $\alpha \in [0, 1]$
(Section 3 remark). -/
theorem convexPermQSO_perm_one {n : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    convexPermQSO (1 : Equiv.Perm (Fin n)) α hα = permQSO 1 := by
  ext i j k
  rw [convexPermQSO_coeff_apply, permQSO_coeff_def]
  ring

/-- At $\alpha = 0$, $V_0 = V_\pi$. -/
theorem convexPermQSO_zero {n : ℕ} (π : Equiv.Perm (Fin n))
    (h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one) :
    convexPermQSO π 0 h0 = permQSO π := by
  ext i j k
  rw [convexPermQSO_coeff_apply, permQSO_coeff_def]
  ring

/-- At $\alpha = 1$, $V_1 = V_{\mathrm{Id}}$. -/
theorem convexPermQSO_one {n : ℕ} (π : Equiv.Perm (Fin n))
    (h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one) :
    convexPermQSO π 1 h1 = permQSO 1 := by
  ext i j k
  rw [convexPermQSO_coeff_apply, permQSO_coeff_def]
  ring

/-- Every `convexPermQSO π α hα` on `Fin (n + 1)` with `n ≥ 1` is non-Volterra:
for $i = j = 0 < n$ and $k = \mathrm{last}\ n \notin \{0\}$, we have $p_{00, m} = 1 \neq 0$. -/
theorem not_isVolterraCubic_convexPermQSO {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ¬ IsVolterraCubic (convexPermQSO π α hα).coeff := by
  intro hV
  have h0 : (Fin.castSucc (0 : Fin n)) ≠ Fin.last n := Fin.castSucc_ne_last 0
  have hzero := hV.eq_zero h0.symm h0.symm
  have hn : n ≠ 0 := NeZero.ne n
  have hone : (convexPermQSO π α hα).coeff
      (Fin.castSucc (0 : Fin n)) (Fin.castSucc (0 : Fin n)) (Fin.last n) = 1 := by
    rw [convexPermQSO_coeff_apply]
    simp [permCoeff, hn]
  linarith

/-- Every `permQSO π` on `Fin (n + 1)` with `n ≥ 1` is non-Volterra. -/
theorem not_isVolterraCubic_permQSO {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    ¬ IsVolterraCubic (permQSO π).coeff := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  rw [← convexPermQSO_zero π h0]
  exact not_isVolterraCubic_convexPermQSO π h0

/-- Sharpness of `[NeZero n]` ($m \ge 2$): when $n = 0$ ($m = 1$, index type `Fin 1`),
`IsVolterraCubic` holds vacuously for `convexPermQSO π α hα`. -/
theorem isVolterraCubic_convexPermQSO_zero (π : Equiv.Perm (Fin 0)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsVolterraCubic (convexPermQSO π α hα).coeff := by
  intro i j k hki _
  exact False.elim (hki (Fin.ext (by omega)))

/-- For every `x ∈ simplex (Fin (n + 1))`, `V_α x` lands in `upperSimplex n` ($x'_m \ge 1/2$). -/
theorem convexPermQSO_apply_mem_upperSimplex {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {x : Fin (n + 1) → ℝ} (hx : x ∈ simplex (Fin (n + 1))) :
    convexPermQSO π α hα x ∈ upperSimplex n := by
  rw [mem_upperSimplex_iff]
  refine ⟨(convexPermQSO π α hα).apply_mem_simplex hx, ?_⟩
  rw [convexPermQSO_apply_last_eq_fMap π hα hx]
  exact half_le_fMap _

/-- `upperSimplex n` is forward-invariant under `convexPermQSO π α hα`. -/
theorem mapsTo_convexPermQSO_upperSimplex {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Set.MapsTo (convexPermQSO π α hα) (upperSimplex n) (upperSimplex n) :=
  fun _ hx ↦ convexPermQSO_apply_mem_upperSimplex π hα hx.1

/-- For every `x ∈ simplex (Fin (n + 1))` and `k ≥ 1`, the `k`-th iterate lies in
`upperSimplex n`. -/
theorem convexPermQSO_iterate_mem_upperSimplex {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {x : Fin (n + 1) → ℝ} (hx : x ∈ simplex (Fin (n + 1)))
    {k : ℕ} (hk : 1 ≤ k) :
    (convexPermQSO π α hα)^[k] x ∈ upperSimplex n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_succ_apply']
  exact convexPermQSO_apply_mem_upperSimplex π hα
    ((convexPermQSO π α hα).iterate_mem_simplex m hx)

/-- Action of `convexPermQSO` on `cycleSum τ`: for any cycle factor `τ ∈ π.cycleFactorsFinset`,
$\varphi_\tau(V_\alpha x) = 2 x_m \varphi_\tau(x)$. -/
theorem cycleSum_convexPermQSO {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {τ : Equiv.Perm (Fin n)}
    (hτ : τ ∈ π.cycleFactorsFinset) (x : Fin (n + 1) → ℝ) :
    cycleSum τ (convexPermQSO π α hα x) = 2 * x (Fin.last n) * cycleSum τ x := by
  rw [cycleSum_def, cycleSum_def]
  simp_rw [convexPermQSO_apply_castSucc, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have hperm : ∑ k ∈ τ.support, x (Fin.castSucc (π k)) =
      ∑ k ∈ τ.support, x (Fin.castSucc k) := by
    have heq : ∀ k ∈ τ.support, π k = τ k := fun k hk ↦
      ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ).2 k hk).symm
    calc
      ∑ k ∈ τ.support, x (Fin.castSucc (π k))
          = ∑ k ∈ τ.support, x (Fin.castSucc (τ k)) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [heq k hk]
      _ = ∑ k ∈ τ.support, x (Fin.castSucc k) := by
            refine Finset.sum_bij (fun k _ ↦ τ k) ?_ ?_ ?_ ?_
            · intro k hk
              rwa [Equiv.Perm.apply_mem_support]
            · intro a _ b _ hab
              exact τ.injective hab
            · intro b hb
              refine ⟨τ.symm b, ?_, τ.apply_symm_apply b⟩
              rw [Equiv.Perm.mem_support] at hb ⊢
              intro hfix
              apply hb
              have := congrArg τ hfix
              rwa [τ.apply_symm_apply] at this
            · intro _ _; rfl
  rw [hperm]
  ring

end Operators

/-! ### 4. Permutation Orbits and Explicit Limit Points for Theorems 3.1 and 3.5 -/

section LimitPoints

/-- The finite orbit of `k : Fin n` under a permutation `π : Equiv.Perm (Fin n)`, defined as
`{ (π ^ m) k | m < orderOf π }`. -/
noncomputable def permOrbit {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) : Finset (Fin n) :=
  (Finset.range (orderOf π)).image fun m ↦ (π ^ m) k

/-- Definitional unfolding of `permOrbit`. -/
theorem permOrbit_def {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) :
    permOrbit π k = (Finset.range (orderOf π)).image fun m ↦ (π ^ m) k := by
  rfl

/-- Membership in `permOrbit π k`: `j ∈ permOrbit π k ↔ ∃ m : ℕ, (π ^ m) k = j`. -/
theorem mem_permOrbit_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {k j : Fin n} :
    j ∈ permOrbit π k ↔ ∃ m : ℕ, (π ^ m) k = j := by
  rw [permOrbit_def, Finset.mem_image]
  constructor
  · rintro ⟨m, _, rfl⟩
    exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩
    have hpos : 0 < orderOf π := orderOf_pos π
    refine ⟨m % orderOf π, Finset.mem_range.mpr (Nat.mod_lt m hpos), ?_⟩
    rw [pow_mod_orderOf]

/-- Every element belongs to its own `permOrbit`. -/
theorem mem_permOrbit_self {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) :
    k ∈ permOrbit π k :=
  mem_permOrbit_iff.mpr ⟨0, rfl⟩

/-- `permOrbit π k` is always nonempty. -/
theorem permOrbit_nonempty {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) :
    (permOrbit π k).Nonempty :=
  ⟨k, mem_permOrbit_self π k⟩

/-- Applying `π` preserves `permOrbit π k`. -/
theorem permOrbit_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) :
    permOrbit π (π k) = permOrbit π k := by
  ext j
  simp only [mem_permOrbit_iff]
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨m + 1, ?_⟩
    rw [pow_succ, Equiv.Perm.coe_mul, Function.comp_apply]
  · rintro ⟨m, rfl⟩
    cases m with
    | zero =>
      have hpos : 0 < orderOf π := orderOf_pos π
      refine ⟨orderOf π - 1, ?_⟩
      have h1 : orderOf π - 1 + 1 = orderOf π := Nat.sub_add_cancel hpos
      change ((π ^ (orderOf π - 1)) * π) k = (π ^ 0) k
      rw [← pow_succ, h1, pow_orderOf_eq_one, pow_zero]
    | succ m =>
      refine ⟨m, ?_⟩
      rw [pow_succ, Equiv.Perm.coe_mul, Function.comp_apply]

/-- For a fixed point `k ∉ π.support`, `permOrbit π k = {k}`. -/
theorem permOrbit_eq_singleton_of_notMem_support {n : ℕ} {π : Equiv.Perm (Fin n)} {k : Fin n}
    (hk : k ∉ π.support) : permOrbit π k = {k} := by
  have hfix : π k = k := Equiv.Perm.notMem_support.mp hk
  have hpow : ∀ m : ℕ, (π ^ m) k = k := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih, hfix]
  ext j
  rw [mem_permOrbit_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨m, rfl⟩
    exact hpow m
  · rintro rfl
    exact ⟨0, rfl⟩

/-- The limit point $\widetilde{\mathbf{x}}$ of $V_{\mathrm{Id}}$ starting at $x \in S^n \setminus
\Gamma$: $\widetilde{x}_k = \frac{x_k}{2(1 - x_m)}$ for $k < m$ and $\widetilde{x}_m = 1/2$. -/
noncomputable def idLimitPt {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦ Fin.lastCases (1 / 2) (fun k ↦ x (Fin.castSucc k) / (2 * (1 - x (Fin.last n)))) i

/-- Definitional unfolding of `idLimitPt`. -/
theorem idLimitPt_def {n : ℕ} (x : Fin (n + 1) → ℝ) :
    idLimitPt x =
      fun i ↦ Fin.lastCases (1 / 2) (fun k ↦ x (Fin.castSucc k) / (2 * (1 - x (Fin.last n)))) i :=
  by rfl

/-- Evaluation of `idLimitPt x` at `Fin.castSucc k`. -/
@[simp]
theorem idLimitPt_castSucc {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin n) :
    idLimitPt x (Fin.castSucc k) = x (Fin.castSucc k) / (2 * (1 - x (Fin.last n))) := by
  rw [idLimitPt_def]
  simp

/-- Evaluation of `idLimitPt x` at `Fin.last n`. -/
@[simp]
theorem idLimitPt_last {n : ℕ} (x : Fin (n + 1) → ℝ) :
    idLimitPt x (Fin.last n) = 1 / 2 := by
  rw [idLimitPt_def]
  simp

/-- The `r`-th periodic limit point $\mathbf{x}_\xi^r$ of $V_\pi$ starting at
$x \in S^n \setminus \Gamma$: $(\mathbf{x}_\xi^r)_k = \frac{x_{\pi^r(k)}}{2(1 - x_m)}$ for $k < m$
and $(\mathbf{x}_\xi^r)_m = 1/2$. -/
noncomputable def permLimitPt {n : ℕ} (π : Equiv.Perm (Fin n)) (r : ℕ)
    (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦
    Fin.lastCases (1 / 2)
      (fun k ↦ x (Fin.castSucc ((π ^ r) k)) / (2 * (1 - x (Fin.last n)))) i

/-- Definitional unfolding of `permLimitPt`. -/
theorem permLimitPt_def {n : ℕ} (π : Equiv.Perm (Fin n)) (r : ℕ) (x : Fin (n + 1) → ℝ) :
    permLimitPt π r x =
      fun i ↦
        Fin.lastCases (1 / 2)
          (fun k ↦ x (Fin.castSucc ((π ^ r) k)) / (2 * (1 - x (Fin.last n)))) i := by
  rfl

/-- Evaluation of `permLimitPt π r x` at `Fin.castSucc k`. -/
@[simp]
theorem permLimitPt_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (r : ℕ)
    (x : Fin (n + 1) → ℝ) (k : Fin n) :
    permLimitPt π r x (Fin.castSucc k) =
      x (Fin.castSucc ((π ^ r) k)) / (2 * (1 - x (Fin.last n))) := by
  rw [permLimitPt_def]
  simp

/-- Evaluation of `permLimitPt π r x` at `Fin.last n`. -/
@[simp]
theorem permLimitPt_last {n : ℕ} (π : Equiv.Perm (Fin n)) (r : ℕ) (x : Fin (n + 1) → ℝ) :
    permLimitPt π r x (Fin.last n) = 1 / 2 := by
  rw [permLimitPt_def]
  simp

/-- The cycle-averaged limit point $\mathbf{b} \in X$ of $V_\alpha$ ($\alpha \in (0, 1)$) starting
at $x \in S^n \setminus \Gamma$: coordinates in each cycle $\tau$ are averaged over
$\mathrm{supp}(\tau)$, fixed coordinates of $\pi$ scale by $1 / (2 (1 - x_m))$, and
$b_m = 1/2$. -/
noncomputable def convexLimitPt {n : ℕ} (π : Equiv.Perm (Fin n))
    (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦
    Fin.lastCases (1 / 2)
      (fun k ↦ (∑ j ∈ permOrbit π k, x (Fin.castSucc j)) /
        (((permOrbit π k).card : ℝ) * (2 * (1 - x (Fin.last n))))) i

/-- Definitional unfolding of `convexLimitPt`. -/
theorem convexLimitPt_def {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin (n + 1) → ℝ) :
    convexLimitPt π x =
      fun i ↦
        Fin.lastCases (1 / 2)
          (fun k ↦ (∑ j ∈ permOrbit π k, x (Fin.castSucc j)) /
            (((permOrbit π k).card : ℝ) * (2 * (1 - x (Fin.last n))))) i := by
  rfl

/-- Evaluation of `convexLimitPt π x` at `Fin.last n`. -/
@[simp]
theorem convexLimitPt_last {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin (n + 1) → ℝ) :
    convexLimitPt π x (Fin.last n) = 1 / 2 := by
  rw [convexLimitPt_def]
  simp

/-- Evaluation of `convexLimitPt π x` at `Fin.castSucc k`. -/
@[simp]
theorem convexLimitPt_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin (n + 1) → ℝ) (k : Fin n) :
    convexLimitPt π x (Fin.castSucc k) =
      (∑ j ∈ permOrbit π k, x (Fin.castSucc j)) /
        (((permOrbit π k).card : ℝ) * (2 * (1 - x (Fin.last n)))) := by
  rw [convexLimitPt_def]
  simp

end LimitPoints

attribute [nolint defsWithUnderscore]
  IsRegularQSO IsErgodicQSO omegaLimitSet IsLyapunovOn IsLyapunov
  simplexBoundary simplexInterior fMap lastVertex gammaSet upperSimplex
  cycleSum fixedCoord invariantZeroFace invariantCycleLevel
  invariantCycleRatio fixedManifold permCoeff permQSO convexPermQSO
  permOrbit idLimitPt permLimitPt convexLimitPt

end Papers.arxiv_2210_05107
