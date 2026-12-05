module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "On The Memory Complexity of Uniformity Testing", arXiv:2206.09395 (v1),
   https://arxiv.org/abs/2206.09395. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2206_09395.LowerBound

/-!
# Stationary-Distribution Lower Bounds and Asymptotic Cesàro Limits (Section 5.2)

This module formalizes the stationary-distribution $\Omega(n)$ lower bounds and the general
asymptotic Cesàro state-distribution theory of Section 5.2 of
`uniformity.tex` (`arXiv:2206.09395v1`) under standard Lean axioms:
1. **Shared stationary distributions and the ergodic $\Omega(n)$ bound**:
   Applying Speyer's subspace inequality to $\ker(\pi_u A) \cap \ker(\mathbf{1}^\top)$ produces
   strictly positive alternatives $q \in \mathrm{altHypothesisSet}\ n\ \varepsilon$ sharing the
   unique stationary distribution of an irreducible $\mathbf{P}(u)$ whenever
   $S < (1 - 2\varepsilon)n - 1$, yielding $(1 - 2\varepsilon)n - 1 \le S$.
2. **Asymptotic Cesàro state distributions and worst-case alternative error bounds**:
   For every (irreducible or reducible) $S$-state randomized tester $T$ and every probability
   distribution $p$, the $N$-step Cesàro state distribution converges to a stationary probability
   distribution `T.cesaroLimitDist p`, proving `T.asymptoticDecisionProb p b ∈ [0, 1]` and
   boundedness above of `T.errorProbH1 ε`.
3. **Poisson potentials and the unconditional $\Omega(n)$ bound for arbitrary testers**:
   Solving $h \mathbin{{}_v*} (I - \mathbf{P}(u)) = e_{s_{\mathrm{init}}} - \pi_u$ via closedness of
   finite-dimensional subspaces yields $\frac{1 - 2\varepsilon}{2} n - \frac{1}{2} \le S$ for every
   (irreducible or reducible) randomized tester $T$.

## Main declarations
- `RandUniformityTester.stationaryInducedLinearMap`, `finrank_ker_stationaryInduced_inter_sum_ge`,
  `exists_isProbDist_tvDistVec_ge_and_isStationaryMeasure`,
  `exists_mem_altHypothesisSet_same_unique_stationary_of_isIrreducible`,
  `linear_lower_bound_states`, `thm_lower_bound_of_isIrreducible`.
- `RandUniformityTester.cesaroLimitDist`, `RandUniformityTester.tendsto_cesaro_Icc`,
  `RandUniformityTester.isProbDist_cesaroLimitDist`,
  `RandUniformityTester.isStationaryMeasure_cesaroLimitDist`,
  `RandUniformityTester.asymptoticDecisionProb_nonneg`,
  `RandUniformityTester.asymptoticDecisionProb_le_one`,
  `RandUniformityTester.bddAbove_asymptoticDecisionProb_altHypothesisSet`,
  `RandUniformityTester.asymptoticDecisionProb_false_le_errorProbH1`.
- `exists_poisson_solution_of_tendsto_cesaro`, `tendsto_cesaro_of_poisson_and_stationary`,
  `unconditional_linear_lower_bound_states`.

## Source correspondence
Source file: `uniformity.tex` (`arXiv:2206.09395v1`):
- Section 1 (lines 84–87, 107–111, eq. `\label{eq:pefd}`, Theorem 2 `\label{thm:lower_bound}`):
  `asymptoticDecisionProb_false_le_errorProbH1`, `linear_lower_bound_states`,
  `thm_lower_bound_of_isIrreducible`, `unconditional_linear_lower_bound_states`.
- Sections 5.2–5.3 (lines 335–389): `stationaryInducedLinearMap`, `cesaroLimitDist`,
  `sqrt_lower_bound_states_any_tester`, `unconditional_linear_lower_bound_states`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2206_09395

/-! ### 1. Stationary kernel linear map and the ergodic $\Omega(n)$ lower bound -/

/-- The linear map $x \mapsto (\pi_u \mathbin{{}_v*} \mathbf{P}(x), \sum_{m=1}^n x_m)$
corresponding to $B = M A$ together with the zero-sum constraint $\mathbf{1}^\top x = 0$. -/
def RandUniformityTester.stationaryInducedLinearMap {S n : ℕ}
    (T : RandUniformityTester S n) (π_u : Fin S → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] ((Fin S → ℝ) × ℝ) where
  toFun x := (π_u ᵥ* T.inducedMatrix x, ∑ m : Fin n, x m)
  map_add' x y := by ext j <;> simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by ext j <;> simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_left_comm]

/-- Evaluation of `RandUniformityTester.stationaryInducedLinearMap`. -/
@[simp, grind =]
theorem RandUniformityTester.stationaryInducedLinearMap_apply {S n : ℕ}
    (T : RandUniformityTester S n) (π_u : Fin S → ℝ) (x : Fin n → ℝ) :
    T.stationaryInducedLinearMap π_u x = (π_u ᵥ* T.inducedMatrix x, ∑ m : Fin n, x m) := by rfl

/-- Characterization of membership in `LinearMap.ker (T.stationaryInducedLinearMap π_u)`. -/
theorem RandUniformityTester.mem_ker_stationaryInducedLinearMap_iff {S n : ℕ}
    (T : RandUniformityTester S n) (π_u : Fin S → ℝ) (x : Fin n → ℝ) :
    x ∈ LinearMap.ker (T.stationaryInducedLinearMap π_u) ↔
      π_u ᵥ* T.inducedMatrix x = 0 ∧ ∑ m : Fin n, x m = 0 := by
  simp [LinearMap.mem_ker, Prod.ext_iff]

/-- Dimension lower bound $\dim(\ker(\pi_u A) \cap \ker(\mathbf{1}^\top)) \ge n - 1 - S$. -/
theorem finrank_ker_stationaryInduced_inter_sum_ge {S n : ℕ}
    (T : RandUniformityTester S n) (π_u : Fin S → ℝ) :
    n - 1 - S ≤ Module.finrank ℝ (LinearMap.ker (T.stationaryInducedLinearMap π_u)) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (T.stationaryInducedLinearMap π_u)
  have hdom : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  have hcod : Module.finrank ℝ (LinearMap.range (T.stationaryInducedLinearMap π_u)) ≤ S + 1 := by
    have hle := Submodule.finrank_le (LinearMap.range (T.stationaryInducedLinearMap π_u))
    rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, Module.finrank_self] at hle
    exact hle
  omega

private lemma exists_scaled_probDist_isStationaryMeasure {S n : ℕ} [NeZero n]
    (T : RandUniformityTester S n) {π_u : Fin S → ℝ}
    (hstat : IsStationaryMeasure (T.inducedMatrix (uniformDist n)) π_u)
    (hS : S + 1 < n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ q : Fin n → ℝ, IsProbDist q ∧ (∀ m : Fin n, (1 - c) / (n : ℝ) ≤ q m) ∧
      c * (((n - 1 - S : ℕ) : ℝ) / (2 * (n : ℝ))) ≤ tvDistVec q (uniformDist n) ∧
      IsStationaryMeasure (T.inducedMatrix q) π_u := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set V₁ := LinearMap.ker (T.stationaryInducedLinearMap π_u)
  have hdim : n - 1 - S ≤ Module.finrank ℝ V₁ := finrank_ker_stationaryInduced_inter_sum_ge T π_u
  have hk1 : 1 ≤ Module.finrank ℝ V₁ := by omega
  obtain ⟨y, hyV, _, _, hy_le, hy_sum, _⟩ :=
    exists_mem_subspace_linfNormVec_eq_one_and_lpNormVec_ge V₁ hk1 le_rfl
  obtain ⟨hBy, hsum_y⟩ := (T.mem_ker_stationaryInducedLinearMap_iff π_u y).mp hyV
  let q : Fin n → ℝ := fun m ↦ (1 - c * y m) / (n : ℝ)
  have hq_lower : ∀ m : Fin n, (1 - c) / (n : ℝ) ≤ q m := fun m ↦ by
    dsimp [q]; refine div_le_div_of_nonneg_right ?_ hn_pos.le
    have hcy : c * y m ≤ c * 1 := mul_le_mul_of_nonneg_left (abs_le.mp (hy_le m)).2 hc0
    linarith
  have hq_prob : IsProbDist q := by
    rw [isProbDist_iff]
    refine ⟨fun m ↦ (div_nonneg (by linarith) hn_pos.le).trans (hq_lower m), ?_⟩
    simp only [q, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      hsum_y, mul_zero, zero_div, sub_zero]
    simp [hn_ne]
  have hq_tv : c * (((n - 1 - S : ℕ) : ℝ) / (2 * (n : ℝ))) ≤ tvDistVec q (uniformDist n) := by
    rw [tvDistVec_apply]
    have hdiff : ∑ m : Fin n, |q m - uniformDist n m| = (c / (n : ℝ)) * ∑ m : Fin n, |y m| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [uniformDist_apply]; dsimp only [q]
      rw [show (1 - c * y m) / (n : ℝ) - 1 / (n : ℝ) = -((c * y m) / (n : ℝ)) by ring,
        abs_neg, abs_div, abs_mul, abs_of_nonneg hc0, abs_of_pos hn_pos]; ring
    rw [hdiff]
    have hcast : ((n - 1 - S : ℕ) : ℝ) ≤ ∑ m : Fin n, |y m| :=
      (Nat.cast_le.mpr hdim).trans hy_sum
    calc c * (((n - 1 - S : ℕ) : ℝ) / (2 * (n : ℝ)))
        = (1 / 2 : ℝ) * ((c / (n : ℝ)) * ((n - 1 - S : ℕ) : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((c / (n : ℝ)) * ∑ m : Fin n, |y m|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcast (by positivity)) (by norm_num)
  have hq_stat : IsStationaryMeasure (T.inducedMatrix q) π_u := by
    rw [isStationaryMeasure_iff]; ext j
    have hstat_j := congrFun ((isStationaryMeasure_iff _ _).mp hstat) j
    have hBy_j := congrFun hBy j
    simp only [Matrix.vecMul, dotProduct, RandUniformityTester.inducedMatrix_apply,
      uniformDist_apply, Pi.zero_apply] at hstat_j hBy_j ⊢
    have hsplit : ∑ i : Fin S, π_u i * ∑ m : Fin n, T.transProb (i, j) m * q m =
        (∑ i : Fin S, π_u i * ∑ m : Fin n, T.transProb (i, j) m * (1 / (n : ℝ))) -
          (c / (n : ℝ)) * ∑ i : Fin S, π_u i * ∑ m : Fin n, T.transProb (i, j) m * y m := by
      simp only [q, Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsplit, hstat_j, hBy_j, mul_zero, sub_zero]
  exact ⟨q, hq_prob, hq_lower, hq_tv, hq_stat⟩

/-- **Shared Stationary Distribution Theorem for $S = O(n)$**: for any $S$-state randomized
uniformity tester $T$ over alphabet $\mathrm{Fin}\,n$ with $S + 1 < n$ and any stationary measure
$\pi_u$ of $\mathbf{P}(u)$, there exists a probability distribution $q$ with
$d_{\mathrm{TV}}(q, u) \ge \frac{n - 1 - S}{2n}$ such that $\pi_u$ is stationary for
$\mathbf{P}(q)$. -/
theorem exists_isProbDist_tvDistVec_ge_and_isStationaryMeasure {S n : ℕ} [NeZero n]
    (T : RandUniformityTester S n) {π_u : Fin S → ℝ}
    (hstat : IsStationaryMeasure (T.inducedMatrix (uniformDist n)) π_u) (hS : S + 1 < n) :
    ∃ q : Fin n → ℝ, IsProbDist q ∧
      ((n - 1 - S : ℕ) : ℝ) / (2 * (n : ℝ)) ≤ tvDistVec q (uniformDist n) ∧
      IsStationaryMeasure (T.inducedMatrix q) π_u := by
  obtain ⟨q, hq_prob, _, hq_tv, hq_stat⟩ :=
    exists_scaled_probDist_isStationaryMeasure T hstat hS zero_le_one le_rfl
  rw [one_mul] at hq_tv; exact ⟨q, hq_prob, hq_tv, hq_stat⟩

/-- If $S + 1 < n$ and $S \le (1 - 2\varepsilon)n - 1$, there exists a distribution
$q \in \mathrm{altHypothesisSetGe}\ n\ \varepsilon$ sharing the stationary measure $\pi_u$. -/
theorem exists_mem_altHypothesisSetGe_isStationaryMeasure {S n : ℕ} [NeZero n]
    (T : RandUniformityTester S n) {π_u : Fin S → ℝ} {ε : ℝ}
    (hstat : IsStationaryMeasure (T.inducedMatrix (uniformDist n)) π_u)
    (hS_lt : S + 1 < n) (hS : (S : ℝ) ≤ (1 - 2 * ε) * (n : ℝ) - 1) :
    ∃ q ∈ altHypothesisSetGe n ε, IsStationaryMeasure (T.inducedMatrix q) π_u := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨q, hq_prob, hq_tv, hq_stat⟩ :=
    exists_isProbDist_tvDistVec_ge_and_isStationaryMeasure T hstat hS_lt
  have hcast : ((n - 1 - S : ℕ) : ℝ) = (n : ℝ) - 1 - (S : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hε_le : ε ≤ ((n - 1 - S : ℕ) : ℝ) / (2 * (n : ℝ)) := by
    rw [hcast, le_div_iff₀ (by positivity)]; linarith
  exact ⟨q, mem_altHypothesisSetGe_iff.mpr ⟨hq_prob, hε_le.trans hq_tv⟩, hq_stat⟩

/-- **Strict Alternative Indistinguishability Theorem for Ergodic Testers**: if $\varepsilon \ge 0$,
$S < (1 - 2\varepsilon)n - 1$, and $\mathbf{P}(u)$ is irreducible, there exists a strictly positive
alternative distribution $q \in \mathrm{altHypothesisSet}\ n\ \varepsilon$ such that
$\mathbf{P}(q)$ is irreducible, shares the unique stationary distribution of $\mathbf{P}(u)$, and
satisfies `T.asymptoticDecisionProb (uniformDist n) true + T.asymptoticDecisionProb q false = 1`. -/
theorem exists_mem_altHypothesisSet_same_unique_stationary_of_isIrreducible {S n : ℕ} [NeZero n]
    (T : RandUniformityTester S n) {ε : ℝ} (hε : 0 ≤ ε)
    (hS : (S : ℝ) < (1 - 2 * ε) * (n : ℝ) - 1)
    (hIrr_u : (T.inducedMatrix (uniformDist n)).IsIrreducible) :
    ∃ q ∈ altHypothesisSet n ε, (∀ m : Fin n, 0 < q m) ∧ (T.inducedMatrix q).IsIrreducible ∧
      (∀ π : Fin S → ℝ, IsStationaryMeasure (T.inducedMatrix (uniformDist n)) π →
        IsProbDist π → IsStationaryMeasure (T.inducedMatrix q) π) ∧
      T.asymptoticDecisionProb (uniformDist n) true + T.asymptoticDecisionProb q false = 1 := by
  have : Nonempty (Fin S) := ⟨T.sInit⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hS_lt_real : ((S + 1 : ℕ) : ℝ) < (n : ℝ) := by push_cast; nlinarith
  have hS_lt : S + 1 < n := Nat.cast_lt.mp hS_lt_real
  have hStoch_u := T.isStochasticMatrix_inducedMatrix (isProbDist_uniformDist n)
  have hU_u : (T.inducedMatrix (uniformDist n)).IsUnichain := hIrr_u.isUnichain hStoch_u
  set π_u := hU_u.stationary
  have hstat_u := hU_u.isStationaryMeasure_stationary
  have hprob_u := hU_u.isProbDist_stationary
  set B : ℝ := ((n - 1 - S : ℕ) : ℝ) / (2 * (n : ℝ))
  have hcast : ((n - 1 - S : ℕ) : ℝ) = (n : ℝ) - 1 - (S : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hε_lt_B : ε < B := by dsimp [B]; rw [hcast, lt_div_iff₀ (by positivity)]; linarith
  have hB_pos : 0 < B := lt_of_le_of_lt hε hε_lt_B
  set c : ℝ := (ε + B) / (2 * B)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hc_lt_one : c < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨q, hq_prob, hq_lower, hq_tv, hq_stat⟩ :=
    exists_scaled_probDist_isStationaryMeasure T hstat_u hS_lt hc0 hc1
  have hq_mem : q ∈ altHypothesisSet n ε := by
    rw [mem_altHypothesisSet_iff]
    refine ⟨hq_prob, lt_of_lt_of_le ?_ hq_tv⟩
    have hcB_eq : c * B = (ε + B) / 2 := by dsimp [c]; field_simp [hB_pos.ne']
    rw [hcB_eq]; linarith
  have hq_pos : ∀ m : Fin n, 0 < q m := fun m ↦
    lt_of_lt_of_le (div_pos (by linarith) hn_pos) (hq_lower m)
  have hStoch_q := T.isStochasticMatrix_inducedMatrix hq_prob
  have hmat_ge : ∀ i j : Fin S,
      (1 - c) * T.inducedMatrix (uniformDist n) i j ≤ T.inducedMatrix q i j := fun i j ↦ by
    simp only [RandUniformityTester.inducedMatrix_apply, uniformDist_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [← mul_assoc, mul_comm (1 - c), mul_assoc, mul_one_div]
    exact mul_le_mul_of_nonneg_left (hq_lower m) (T.transProb_nonneg i j m)
  have hIrr_q := isIrreducible_of_entrywise_ge_smul hStoch_q.nonneg hIrr_u (by linarith) hmat_ge
  have hU_q : (T.inducedMatrix q).IsUnichain := hIrr_q.isUnichain hStoch_q
  have hstat_eq : hU_q.stationary = π_u := (hU_q.eq_stationary hprob_u hq_stat).symm
  have herr_sum :
      T.asymptoticDecisionProb (uniformDist n) true + T.asymptoticDecisionProb q false = 1 := by
    rw [T.asymptoticDecisionProb_true_of_isUnichain (uniformDist n) hU_u,
      T.asymptoticDecisionProb_false_of_isUnichain q hU_q, hstat_eq]
    exact T.stationaryErrorH0_add_stationaryErrorH1 hprob_u.sum_eq_one
  refine ⟨q, hq_mem, hq_pos, hIrr_q, fun π hπ_stat hπ_prob ↦ ?_, herr_sum⟩
  have hπ_eq : π = π_u := hU_u.eq_stationary hπ_prob hπ_stat
  rwa [hπ_eq]

/-- **The $\Omega(n)$ State-Space Lower Bound for Ergodic Testers**: any $S$-state randomized
uniformity tester $T$ over $\mathrm{Fin}\,n$ whose uniform transition matrix $\mathbf{P}(u)$ is
irreducible and which achieves type-I and type-II error probabilities at most $\delta < 1/2$ across
$\mathrm{altHypothesisSet}\ n\ \varepsilon$ ($\varepsilon \ge 0$) satisfies
$S \ge (1 - 2\varepsilon)n - 1$. -/
theorem linear_lower_bound_states {S n : ℕ} [NeZero n]
    (T : RandUniformityTester S n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : δ < 1 / 2)
    (hIrr_u : (T.inducedMatrix (uniformDist n)).IsIrreducible) (herr0 : T.errorProbH0 ≤ δ)
    (herr1 : ∀ q ∈ altHypothesisSet n ε, T.asymptoticDecisionProb q false ≤ δ) :
    (1 - 2 * ε) * (n : ℝ) - 1 ≤ (S : ℝ) := by
  by_contra! hlt
  obtain ⟨q, hq_mem, _, _, _, hsum⟩ :=
    exists_mem_altHypothesisSet_same_unique_stationary_of_isIrreducible T hε hlt hIrr_u
  have hq_err := herr1 q hq_mem
  rw [← RandUniformityTester.errorProbH0_def] at hsum; linarith

/-! ### 2. Asymptotic Cesàro state distributions and worst-case alternative error bounds -/

/-- The asymptotic Cesàro state distribution
$\pi^\infty(p) = \lim_{N \to \infty} \frac{1}{N}\sum_{t=1}^N (\mathbf{P}(p)^t)_{s_{\mathrm{init}}}$
induced on any (irreducible or reducible) $S$-state randomized tester $T$. -/
noncomputable def RandUniformityTester.cesaroLimitDist {S n : ℕ}
    (T : RandUniformityTester S n) (p : Fin n → ℝ) : Fin S → ℝ :=
  limUnder atTop
    (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit)

/-- Unfolding formula for `RandUniformityTester.cesaroLimitDist`. -/
theorem RandUniformityTester.cesaroLimitDist_def {S n : ℕ}
    (T : RandUniformityTester S n) (p : Fin n → ℝ) :
    T.cesaroLimitDist p =
      limUnder atTop
        (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit) := by
  rfl

private lemma cesaro_Icc_apply {S : ℕ} (P : Matrix (Fin S) (Fin S) ℝ) (s₀ i : Fin S) (N : ℕ) :
    ((1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (P ^ t) s₀) i =
      (1 / (N : ℝ)) * ∑ t ∈ Finset.Icc 1 N, (P ^ t) s₀ i := by
  simp [Pi.smul_apply, smul_eq_mul]

/-- For every randomized uniformity tester $T$ (whether irreducible or reducible) and every
probability distribution $p$ on $\mathrm{Fin}\,n$, the $N$-step Cesàro state distribution converges
as $N \to \infty$ to `T.cesaroLimitDist p`. -/
theorem RandUniformityTester.tendsto_cesaro_Icc {S n : ℕ}
    (T : RandUniformityTester S n) {p : Fin n → ℝ} (hp : IsProbDist p) :
    Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit)
      atTop (𝓝 (T.cesaroLimitDist p)) := by
  let _ : MeasurableSpace (Fin S) := ⊤
  have _ : DiscreteMeasurableSpace (Fin S) := ⟨fun _ ↦ trivial⟩
  have hP : IsStochasticMatrix (T.inducedMatrix p) := T.isStochasticMatrix_inducedMatrix hp
  let κ := rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)
  have hcoord : ∀ j : Fin S, ∃ L : ℝ,
      Tendsto
        (fun N : ℕ ↦ ((1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit) j)
        atTop (𝓝 L) := fun j ↦ by
    have hlim :=
      Measure.tendsto_integral_visitCount_div_markovChainLaw (Measure.dirac T.sInit) κ j
    refine ⟨_, hlim.congr fun N ↦ ?_⟩
    rw [MeasureTheory.integral_div,
      Kernel.integral_visitCount_succ_markovChainLaw_dirac κ T.sInit j N, cesaro_Icc_apply,
      div_eq_inv_mul, one_div]; congr 1
    have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range]; simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Measure.real_def, ← rowStochastic.toKernel_pow,
      rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow, ENNReal.coe_toReal,
      IsStochasticMatrix.coe_toRowStochastic_pow_apply hP, add_comm 1 t]
  choose L hL using hcoord
  have hvec : Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit)
      atTop (𝓝 L) := tendsto_pi_nhds.mpr hL
  rw [cesaroLimitDist_def, hvec.limUnder_eq]; exact hvec

/-- For any probability distribution $p$, `T.cesaroLimitDist p` is a probability distribution on
$\mathrm{Fin}\,S$. -/
theorem RandUniformityTester.isProbDist_cesaroLimitDist {S n : ℕ}
    (T : RandUniformityTester S n) {p : Fin n → ℝ} (hp : IsProbDist p) :
    IsProbDist (T.cesaroLimitDist p) := by
  have hlim := T.tendsto_cesaro_Icc hp
  rw [isProbDist_iff]; refine ⟨fun j ↦ ?_, ?_⟩
  · refine ge_of_tendsto (tendsto_pi_nhds.mp hlim j) (Filter.Eventually.of_forall fun N ↦ ?_)
    rw [cesaro_Icc_apply]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ ↦
        (T.isStochasticMatrix_inducedMatrix_pow hp t).nonneg T.sInit j)
  · have hsum_lim :
        Tendsto
          (fun N : ℕ ↦
            ∑ j : Fin S, ((1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit) j)
          atTop (𝓝 (∑ j : Fin S, T.cesaroLimitDist p j)) :=
      tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_pi_nhds.mp hlim j
    have hsum_one :
        Tendsto
          (fun N : ℕ ↦
            ∑ j : Fin S, ((1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit) j)
          atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      simp_rw [cesaro_Icc_apply, ← Finset.mul_sum]; rw [Finset.sum_comm]
      have hrow : ∑ t ∈ Finset.Icc 1 N, ∑ j : Fin S, (T.inducedMatrix p ^ t) T.sInit j =
          (N : ℝ) := by
        calc ∑ t ∈ Finset.Icc 1 N, ∑ j : Fin S, (T.inducedMatrix p ^ t) T.sInit j
            = ∑ _t ∈ Finset.Icc 1 N, (1 : ℝ) :=
              Finset.sum_congr rfl fun t _ ↦
                (T.isStochasticMatrix_inducedMatrix_pow hp t).row_sum T.sInit
          _ = (N : ℝ) := by simp [Nat.card_Icc, show N + 1 - 1 = N by omega]
      rw [hrow, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega))]
    exact tendsto_nhds_unique hsum_lim hsum_one

/-- For any probability distribution $p$, `T.cesaroLimitDist p` is stationary for
`T.inducedMatrix p`. -/
theorem RandUniformityTester.isStationaryMeasure_cesaroLimitDist {S n : ℕ}
    (T : RandUniformityTester S n) {p : Fin n → ℝ} (hp : IsProbDist p) :
    IsStationaryMeasure (T.inducedMatrix p) (T.cesaroLimitDist p) := by
  let c : ℕ → Fin S → ℝ :=
    fun N ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit
  have hlim : Tendsto c atTop (𝓝 (T.cesaroLimitDist p)) := T.tendsto_cesaro_Icc hp
  rw [isStationaryMeasure_iff]; ext j
  have hvec_lim : Tendsto (fun N : ℕ ↦ (c N ᵥ* T.inducedMatrix p) j) atTop
      (𝓝 ((T.cesaroLimitDist p ᵥ* T.inducedMatrix p) j)) := by
    simp only [Matrix.vecMul, dotProduct]
    exact tendsto_finsetSum Finset.univ fun i _ ↦
      (tendsto_pi_nhds.mp hlim i).mul tendsto_const_nhds
  have hdiff_zero : Tendsto (fun N : ℕ ↦ (c N ᵥ* T.inducedMatrix p) j - c N j) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    by_cases hN : N = 0
    · simp [c, hN, Matrix.vecMul, dotProduct]
    · have htel : (c N ᵥ* T.inducedMatrix p) j - c N j =
          (1 / (N : ℝ)) *
            ((T.inducedMatrix p ^ (N + 1)) T.sInit j - T.inducedMatrix p T.sInit j) := by
        have hstep (t : ℕ) : (T.inducedMatrix p ^ (t + 1)) T.sInit j =
            ∑ i : Fin S, (T.inducedMatrix p ^ t) T.sInit i * T.inducedMatrix p i j := by
          rw [pow_succ, Matrix.mul_apply]
        have hlhs : (c N ᵥ* T.inducedMatrix p) j =
            (1 / (N : ℝ)) * ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ (t + 1)) T.sInit j := by
          simp only [Matrix.vecMul, dotProduct, c, cesaro_Icc_apply]
          simp_rw [hstep, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        have hrhs : c N j =
            (1 / (N : ℝ)) * ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit j :=
          cesaro_Icc_apply (T.inducedMatrix p) T.sInit j N
        rw [hlhs, hrhs, ← mul_sub]; congr 1
        have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hIcc, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel]
        have h1 := Finset.sum_range_succ (fun k ↦ (T.inducedMatrix p ^ (1 + k)) T.sInit j) N
        have h2 := Finset.sum_range_succ' (fun k ↦ (T.inducedMatrix p ^ (1 + k)) T.sInit j) N
        have hsum_shift : ∑ k ∈ Finset.range N, (T.inducedMatrix p ^ (1 + k + 1)) T.sInit j =
            ∑ k ∈ Finset.range N, (T.inducedMatrix p ^ (1 + (k + 1))) T.sInit j :=
          Finset.sum_congr rfl fun k _ ↦ by rw [add_assoc]
        rw [hsum_shift]; simp only [add_zero, pow_one, add_comm 1 N] at h1 h2 ⊢; linarith
      rw [htel, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), one_div_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
      have hStochN := T.isStochasticMatrix_inducedMatrix_pow hp (N + 1)
      have hStoch1 := T.isStochasticMatrix_inducedMatrix hp
      have hleN : (T.inducedMatrix p ^ (N + 1)) T.sInit j ≤ 1 :=
        (Finset.single_le_sum (fun s _ ↦ hStochN.nonneg T.sInit s) (Finset.mem_univ j)).trans_eq
          (hStochN.row_sum T.sInit)
      have hle1 : T.inducedMatrix p T.sInit j ≤ 1 :=
        (Finset.single_le_sum (fun s _ ↦ hStoch1.nonneg T.sInit s) (Finset.mem_univ j)).trans_eq
          (hStoch1.row_sum T.sInit)
      rw [abs_sub_le_iff]
      exact ⟨by linarith [hStoch1.nonneg T.sInit j], by linarith [hStochN.nonneg T.sInit j]⟩
  have hlim_j : Tendsto (fun N : ℕ ↦ c N j) atTop (𝓝 (T.cesaroLimitDist p j)) :=
    tendsto_pi_nhds.mp hlim j
  have hsum := hdiff_zero.add hlim_j
  simp only [sub_add_cancel, zero_add] at hsum
  exact tendsto_nhds_unique hvec_lim hsum

/-- For any randomized tester $T$ (irreducible or reducible) and any probability distribution $p$,
`T.asymptoticDecisionProb p true = T.stationaryErrorH0 (T.cesaroLimitDist p)`. -/
theorem RandUniformityTester.asymptoticDecisionProb_true_eq_cesaroLimitDist {S n : ℕ}
    (T : RandUniformityTester S n) {p : Fin n → ℝ} (hp : IsProbDist p) :
    T.asymptoticDecisionProb p true = T.stationaryErrorH0 (T.cesaroLimitDist p) :=
  T.asymptoticDecisionProb_true_eq_stationaryErrorH0 p (T.tendsto_cesaro_Icc hp)

/-- For any randomized tester $T$ (irreducible or reducible) and any probability distribution $p$,
`T.asymptoticDecisionProb p false = T.stationaryErrorH1 (T.cesaroLimitDist p)`. -/
theorem RandUniformityTester.asymptoticDecisionProb_false_eq_cesaroLimitDist {S n : ℕ}
    (T : RandUniformityTester S n) {p : Fin n → ℝ} (hp : IsProbDist p) :
    T.asymptoticDecisionProb p false = T.stationaryErrorH1 (T.cesaroLimitDist p) :=
  T.asymptoticDecisionProb_false_eq_stationaryErrorH1 p (T.tendsto_cesaro_Icc hp)

/-- Nonnegativity of `stationaryErrorH0 π` when $\pi$ is a probability distribution. -/
theorem RandUniformityTester.stationaryErrorH0_nonneg {S n : ℕ}
    (T : RandUniformityTester S n) {π : Fin S → ℝ} (hπ : IsProbDist π) :
    0 ≤ T.stationaryErrorH0 π := by
  rw [stationaryErrorH0_def]
  exact Finset.sum_nonneg fun s _ ↦ hπ.nonneg s

/-- Nonnegativity of `stationaryErrorH1 π` when $\pi$ is a probability distribution. -/
theorem RandUniformityTester.stationaryErrorH1_nonneg {S n : ℕ}
    (T : RandUniformityTester S n) {π : Fin S → ℝ} (hπ : IsProbDist π) :
    0 ≤ T.stationaryErrorH1 π := by
  rw [stationaryErrorH1_def]
  exact Finset.sum_nonneg fun s _ ↦ hπ.nonneg s

/-- Upper bound `stationaryErrorH0 π ≤ 1` when $\pi$ is a probability distribution. -/
theorem RandUniformityTester.stationaryErrorH0_le_one {S n : ℕ}
    (T : RandUniformityTester S n) {π : Fin S → ℝ} (hπ : IsProbDist π) :
    T.stationaryErrorH0 π ≤ 1 := by
  linarith [T.stationaryErrorH0_add_stationaryErrorH1 hπ.sum_eq_one,
    T.stationaryErrorH1_nonneg hπ]

/-- Upper bound `stationaryErrorH1 π ≤ 1` when $\pi$ is a probability distribution. -/
theorem RandUniformityTester.stationaryErrorH1_le_one {S n : ℕ}
    (T : RandUniformityTester S n) {π : Fin S → ℝ} (hπ : IsProbDist π) :
    T.stationaryErrorH1 π ≤ 1 := by
  linarith [T.stationaryErrorH0_add_stationaryErrorH1 hπ.sum_eq_one,
    T.stationaryErrorH0_nonneg hπ]

/-- For any randomized tester $T$ and probability distribution $p$, the asymptotic decision
probabilities for `true` and `false` sum to $1$. -/
theorem RandUniformityTester.asymptoticDecisionProb_true_add_false {S n : ℕ}
    (T : RandUniformityTester S n) {p : Fin n → ℝ} (hp : IsProbDist p) :
    T.asymptoticDecisionProb p true + T.asymptoticDecisionProb p false = 1 := by
  rw [T.asymptoticDecisionProb_true_eq_cesaroLimitDist hp,
    T.asymptoticDecisionProb_false_eq_cesaroLimitDist hp]
  exact T.stationaryErrorH0_add_stationaryErrorH1 (T.isProbDist_cesaroLimitDist hp).sum_eq_one

/-- For any randomized tester $T$, probability distribution $p$, and decision $b$,
`0 ≤ T.asymptoticDecisionProb p b`. -/
theorem RandUniformityTester.asymptoticDecisionProb_nonneg {S n : ℕ}
    (T : RandUniformityTester S n) {p : Fin n → ℝ} (hp : IsProbDist p) (b : Bool) :
    0 ≤ T.asymptoticDecisionProb p b := by
  cases b
  · rw [T.asymptoticDecisionProb_false_eq_cesaroLimitDist hp]
    exact T.stationaryErrorH1_nonneg (T.isProbDist_cesaroLimitDist hp)
  · rw [T.asymptoticDecisionProb_true_eq_cesaroLimitDist hp]
    exact T.stationaryErrorH0_nonneg (T.isProbDist_cesaroLimitDist hp)

/-- For any randomized tester $T$, probability distribution $p$, and decision $b$,
`T.asymptoticDecisionProb p b ≤ 1`. -/
theorem RandUniformityTester.asymptoticDecisionProb_le_one {S n : ℕ}
    (T : RandUniformityTester S n) {p : Fin n → ℝ} (hp : IsProbDist p) (b : Bool) :
    T.asymptoticDecisionProb p b ≤ 1 := by
  have hsum := T.asymptoticDecisionProb_true_add_false hp
  cases b
  · linarith [T.asymptoticDecisionProb_nonneg hp true]
  · linarith [T.asymptoticDecisionProb_nonneg hp false]

/-- The image of `altHypothesisSet n ε` under `q ↦ T.asymptoticDecisionProb q false` is bounded
above (by $1$). -/
theorem RandUniformityTester.bddAbove_asymptoticDecisionProb_altHypothesisSet {S n : ℕ}
    (T : RandUniformityTester S n) (ε : ℝ) :
    BddAbove ((fun q : Fin n → ℝ ↦ T.asymptoticDecisionProb q false) ''
      altHypothesisSet n ε) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact T.asymptoticDecisionProb_le_one (mem_altHypothesisSet_iff.mp hq).1 false

/-- Every alternative $q \in \mathrm{altHypothesisSet}\ n\ \varepsilon$ satisfies
`T.asymptoticDecisionProb q false ≤ T.errorProbH1 ε`. -/
theorem RandUniformityTester.asymptoticDecisionProb_false_le_errorProbH1 {S n : ℕ}
    (T : RandUniformityTester S n) {ε : ℝ} {q : Fin n → ℝ}
    (hq : q ∈ altHypothesisSet n ε) :
    T.asymptoticDecisionProb q false ≤ T.errorProbH1 ε := by
  rw [errorProbH1_def]
  exact le_csSup (T.bddAbove_asymptoticDecisionProb_altHypothesisSet ε) ⟨q, hq, rfl⟩

/-- For any (irreducible or reducible) $S$-state randomized tester $T$ over $\mathrm{Fin}\,n$ with
$S + 1 < n$ and $S \le (1 - 2\varepsilon)n - 1$, there exists an alternative distribution
$q \in \mathrm{altHypothesisSetGe}\ n\ \varepsilon$ for which `T.cesaroLimitDist (uniformDist n)`
is stationary under $\mathbf{P}(q)$. -/
theorem exists_mem_altHypothesisSetGe_same_cesaro_limit {S n : ℕ} [NeZero n]
    (T : RandUniformityTester S n) {ε : ℝ} (hS_lt : S + 1 < n)
    (hS : (S : ℝ) ≤ (1 - 2 * ε) * (n : ℝ) - 1) :
    ∃ q ∈ altHypothesisSetGe n ε,
      IsProbDist (T.cesaroLimitDist (uniformDist n)) ∧
      IsStationaryMeasure (T.inducedMatrix (uniformDist n))
        (T.cesaroLimitDist (uniformDist n)) ∧
      IsStationaryMeasure (T.inducedMatrix q) (T.cesaroLimitDist (uniformDist n)) := by
  have hu : IsProbDist (uniformDist n) := isProbDist_uniformDist n
  obtain ⟨q, hq_mem, hq_stat⟩ :=
    exists_mem_altHypothesisSetGe_isStationaryMeasure T
      (T.isStationaryMeasure_cesaroLimitDist hu) hS_lt hS
  exact ⟨q, hq_mem, T.isProbDist_cesaroLimitDist hu,
    T.isStationaryMeasure_cesaroLimitDist hu, hq_stat⟩

/-- Unconditional $\Omega(\sqrt{n})$ state lower bound holding for every (irreducible or reducible)
randomized tester $T$ via identical transition matrices (`lem_sameP`): if $T$ achieves error at most
$\delta < 1/2$, then $S^2 \ge (1 - 2\varepsilon)n - 1$. -/
theorem sqrt_lower_bound_states_any_tester {S n : ℕ} [NeZero n]
    (T : RandUniformityTester S n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : δ < 1 / 2)
    (herr0 : T.errorProbH0 ≤ δ)
    (herr1 : ∀ q ∈ altHypothesisSet n ε, T.asymptoticDecisionProb q false ≤ δ) :
    (1 - 2 * ε) * (n : ℝ) - 1 ≤ (S : ℝ) ^ 2 := by
  by_contra! hlt
  obtain ⟨q, hq_mem, hq_mat⟩ := exists_mem_altHypothesisSet_inducedMatrix_eq T hε hlt
  have hu : IsProbDist (uniformDist n) := isProbDist_uniformDist n
  have hces_eq : T.cesaroLimitDist q = T.cesaroLimitDist (uniformDist n) := by
    simp only [RandUniformityTester.cesaroLimitDist_def, hq_mat]
  have h0 := T.asymptoticDecisionProb_true_eq_cesaroLimitDist hu
  have h1 :=
    T.asymptoticDecisionProb_false_eq_cesaroLimitDist (mem_altHypothesisSet_iff.mp hq_mem).1
  rw [hces_eq] at h1
  have hsum :=
    T.stationaryErrorH0_add_stationaryErrorH1 (T.isProbDist_cesaroLimitDist hu).sum_eq_one
  have hq_err := herr1 q hq_mem
  rw [RandUniformityTester.errorProbH0_def] at herr0; linarith

/-- **Theorem 2 for Irreducible Testers on Even Alphabets**: any $S$-state randomized uniformity
tester $T$ on $\mathrm{Fin}\,(2m)$ ($m \neq 0$) whose uniform transition matrix $\mathbf{P}(u)$ is
irreducible and which achieves `T.errorProbH0 ≤ δ` and `T.errorProbH1 ε ≤ δ`
($\varepsilon \in (0, 1/2)$, $\delta \in (0, 1/2)$) satisfies both
$(1 - 2\varepsilon)(2m) - 1 \le S$ and
$1 + \frac{1 - 2\varepsilon}{4\varepsilon}\log\frac{1 - \delta}{\delta} \le S$. -/
theorem thm_lower_bound_of_isIrreducible {S m : ℕ} [NeZero m]
    (T : RandUniformityTester S (2 * m)) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hIrr_u : (T.inducedMatrix (uniformDist (2 * m))).IsIrreducible)
    (herr0 : T.errorProbH0 ≤ δ) (herr1 : T.errorProbH1 ε ≤ δ) :
    (1 - 2 * ε) * ((2 * m : ℕ) : ℝ) - 1 ≤ (S : ℝ) ∧
      1 + ((1 - 2 * ε) / (4 * ε)) * Real.log ((1 - δ) / δ) ≤ (S : ℝ) ∧
      (1 / 2 : ℝ) * ((1 - 2 * ε) * ((2 * m : ℕ) : ℝ) +
        ((1 - 2 * ε) / (4 * ε)) * Real.log ((1 - δ) / δ)) ≤ (S : ℝ) := by
  have : NeZero (2 * m) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩
  have herr1_pt : ∀ q ∈ altHypothesisSet (2 * m) ε, T.asymptoticDecisionProb q false ≤ δ :=
    fun q hq ↦ (T.asymptoticDecisionProb_false_le_errorProbH1 hq).trans herr1
  have hlin := linear_lower_bound_states T hε0.le hδ1 hIrr_u herr0 herr1_pt
  have hinv := (inv_eps_lower_bound_states_of_altHypothesisSet T hε0 hε1 hδ0 hδ1
    hIrr_u herr0 herr1_pt).2
  exact ⟨hlin, hinv, by linarith⟩

/-! ### 3. Poisson potentials for Cesàro limits and unconditional $\Omega(n)$ lower bound -/

private def oneSubVecMulLinearMap {S : ℕ} (P : Matrix (Fin S) (Fin S) ℝ) :
    (Fin S → ℝ) →ₗ[ℝ] (Fin S → ℝ) where
  toFun v := v ᵥ* (1 - P)
  map_add' u v := by simp [Matrix.add_vecMul]
  map_smul' c v := by simp [Matrix.smul_vecMul]

private lemma pi_single_sub_pow_mem_range_oneSubVecMul {S : ℕ}
    (P : Matrix (Fin S) (Fin S) ℝ) (s₀ : Fin S) (t : ℕ) :
    Pi.single s₀ (1 : ℝ) - (P ^ t) s₀ ∈ LinearMap.range (oneSubVecMulLinearMap P) := by
  induction t with
  | zero =>
    have h0 : Pi.single s₀ (1 : ℝ) - (P ^ 0) s₀ = 0 := by
      ext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [h0]; exact (LinearMap.range (oneSubVecMulLinearMap P)).zero_mem
  | succ t ih =>
    have hstep : (P ^ t) s₀ - (P ^ (t + 1)) s₀ = oneSubVecMulLinearMap P ((P ^ t) s₀) := by
      change (P ^ t) s₀ - (P ^ (t + 1)) s₀ = (P ^ t) s₀ ᵥ* (1 - P)
      rw [Matrix.vecMul_sub, Matrix.vecMul_one, pow_succ]
      ext j; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    rw [show Pi.single s₀ (1 : ℝ) - (P ^ (t + 1)) s₀ =
      (Pi.single s₀ (1 : ℝ) - (P ^ t) s₀) + ((P ^ t) s₀ - (P ^ (t + 1)) s₀) by
      exact (sub_add_sub_cancel _ _ _).symm, hstep]
    exact Submodule.add_mem _ ih (LinearMap.mem_range_self _ _)

/-- **Existence of a Poisson Potential for Finite-State Cesàro Limits**: if the $N$-step Cesàro
row averages of $P$ from $s_0$ converge to $\pi$, there exists $h : \mathrm{Fin}\,S \to \mathbb{R}$
solving $h \mathbin{{}_v*} (I - P) = e_{s_0} - \pi$. -/
theorem exists_poisson_solution_of_tendsto_cesaro {S : ℕ}
    (P : Matrix (Fin S) (Fin S) ℝ) (s₀ : Fin S) {π : Fin S → ℝ}
    (hlim : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (P ^ t) s₀)
      atTop (𝓝 π)) :
    ∃ h : Fin S → ℝ, h ᵥ* (1 - P) = Pi.single s₀ (1 : ℝ) - π := by
  set R := LinearMap.range (oneSubVecMulLinearMap P)
  have hclosed : IsClosed (R : Set (Fin S → ℝ)) := Submodule.isClosed_of_finiteDimensional R
  have hmem : ∀ᶠ N : ℕ in atTop,
      Pi.single s₀ (1 : ℝ) - ((1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (P ^ t) s₀) ∈
        (R : Set (Fin S → ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : Pi.single s₀ (1 : ℝ) - ((1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (P ^ t) s₀) =
        (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (Pi.single s₀ (1 : ℝ) - (P ^ t) s₀) := by
      ext j
      simp_rw [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply,
        Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        show N + 1 - 1 = N by omega, nsmul_eq_mul, smul_eq_mul]
      field_simp [hN_ne]
    rw [heq]
    exact R.smul_mem _ (R.sum_mem fun t _ ↦ pi_single_sub_pow_mem_range_oneSubVecMul P s₀ t)
  exact LinearMap.mem_range.mp (hclosed.mem_of_tendsto (tendsto_const_nhds.sub hlim) hmem)

/-- **Cesàro Limit Identification from Poisson and Stationarity Equations**: if $Q$ is
row-stochastic, $\pi$ is stationary for $Q$, and $h \mathbin{{}_v*} (I - Q) = e_{s_0} - \pi$, then
the $N$-step Cesàro averages of $Q$ starting from $s_0$ converge to $\pi$. -/
theorem tendsto_cesaro_of_poisson_and_stationary {S : ℕ}
    {Q : Matrix (Fin S) (Fin S) ℝ} (hQ : IsStochasticMatrix Q) (s₀ : Fin S) {π h : Fin S → ℝ}
    (hstat : IsStationaryMeasure Q π) (hpoiss : h ᵥ* (1 - Q) = Pi.single s₀ (1 : ℝ) - π) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (Q ^ t) s₀) atTop (𝓝 π) := by
  have ht_eq (t : ℕ) : (Q ^ t) s₀ - π = h ᵥ* (Q ^ t) - h ᵥ* (Q ^ (t + 1)) := by
    have hstat_t : π ᵥ* (Q ^ t) = π := (isStationaryMeasure_iff _ _).mp (hstat.pow t)
    have hsingle : Pi.single s₀ (1 : ℝ) ᵥ* (Q ^ t) = (Q ^ t) s₀ := by
      ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    have hmul := congrArg (· ᵥ* (Q ^ t)) hpoiss
    rw [Matrix.sub_vecMul, hsingle, hstat_t, Matrix.vecMul_vecMul, sub_mul, one_mul,
      ← pow_succ' Q t, Matrix.vecMul_sub] at hmul
    exact hmul.symm
  have htel_range (N : ℕ) (j : Fin S) :
      (∑ k ∈ Finset.range N, (Q ^ (k + 1)) s₀ j) - (N : ℝ) * π j =
        (h ᵥ* Q) j - (h ᵥ* (Q ^ (N + 1))) j := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      have hstep := congrFun (ht_eq (N + 1)) j; simp only [Pi.sub_apply] at hstep; linarith
  have habs_vecMul {M : Matrix (Fin S) (Fin S) ℝ} (hM : IsStochasticMatrix M) (j : Fin S) :
      |(h ᵥ* M) j| ≤ ∑ i : Fin S, |h i| := by
    simp only [Matrix.vecMul, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hM.nonneg i j)]
    exact mul_le_of_le_one_right (abs_nonneg (h i))
      ((Finset.single_le_sum (fun r _ ↦ hM.nonneg i r) (Finset.mem_univ j)).trans_eq (hM.row_sum i))
  rw [tendsto_pi_nhds]; intro j
  set C : ℝ := 2 * ∑ i : Fin S, |h i|
  have hdiff : Tendsto
      (fun N : ℕ ↦ ((1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (Q ^ t) s₀) j - π j)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat C)
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hIcc : ∑ t ∈ Finset.Icc 1 N, (Q ^ t) s₀ j = ∑ k ∈ Finset.range N, (Q ^ (k + 1)) s₀ j := by
      rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) by ext t; simp,
        Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]
    have hrew : ((1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (Q ^ t) s₀) j - π j =
        ((h ᵥ* Q) j - (h ᵥ* (Q ^ (N + 1))) j) / (N : ℝ) := by
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hIcc]
      have htel := htel_range N j; field_simp [hN_pos.ne']; linarith
    rw [hrew, Real.norm_eq_abs, abs_div, abs_of_pos hN_pos]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    have htri := abs_sub ((h ᵥ* Q) j) ((h ᵥ* (Q ^ (N + 1))) j)
    linarith [habs_vecMul hQ j, habs_vecMul (hQ.pow (N + 1)) j]
  simpa using hdiff.add (tendsto_const_nhds (x := π j))

private def poissonStationaryLinearMap {S n : ℕ}
    (T : RandUniformityTester S n) (π_u h : Fin S → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] ((Fin S → ℝ) × (Fin S → ℝ) × ℝ) where
  toFun x := (π_u ᵥ* T.inducedMatrix x, h ᵥ* T.inducedMatrix x, ∑ m : Fin n, x m)
  map_add' x y := Prod.ext
    (by ext j; simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib])
    (Prod.ext (by ext j; simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib])
      (by simp [Finset.sum_add_distrib]))
  map_smul' c x := Prod.ext
    (by ext j; simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_left_comm])
    (Prod.ext (by ext j; simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_left_comm])
      (by simp [Finset.mul_sum]))

/-- **Unconditional $\Omega(n)$ State-Space Lower Bound**: every (irreducible or reducible)
$S$-state randomized uniformity tester $T$ over $\mathrm{Fin}\,n$ ($n \neq 0$) achieving
`T.errorProbH0 ≤ δ` and `T.errorProbH1 ε ≤ δ` with $\varepsilon \ge 0$ and $\delta < 1 / 2$
satisfies $\frac{1 - 2\varepsilon}{2} n - \frac{1}{2} \le S$ (equivalently
$(1 - 2\varepsilon)n - 1 \le 2S$). -/
theorem unconditional_linear_lower_bound_states {S n : ℕ} [NeZero n]
    (T : RandUniformityTester S n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : δ < 1 / 2)
    (herr0 : T.errorProbH0 ≤ δ) (herr1 : T.errorProbH1 ε ≤ δ) :
    ((1 - 2 * ε) / 2) * (n : ℝ) - 1 / 2 ≤ (S : ℝ) ∧
      (1 - 2 * ε) * (n : ℝ) - 1 ≤ 2 * (S : ℝ) := by
  suffices hmain : (1 - 2 * ε) * (n : ℝ) - 1 ≤ 2 * (S : ℝ) from ⟨by linarith, hmain⟩
  by_contra! hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hu : IsProbDist (uniformDist n) := isProbDist_uniformDist n
  set π_u := T.cesaroLimitDist (uniformDist n)
  obtain ⟨h, hh_poiss⟩ := exists_poisson_solution_of_tendsto_cesaro
    (T.inducedMatrix (uniformDist n)) T.sInit (T.tendsto_cesaro_Icc hu)
  set Φ := poissonStationaryLinearMap T π_u h
  have hdim : n - (2 * S + 1) ≤ Module.finrank ℝ (LinearMap.ker Φ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    have hdom : Module.finrank ℝ (Fin n → ℝ) = n := by simp
    have hle := Submodule.finrank_le (LinearMap.range Φ)
    simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
      Module.finrank_self] at hle
    omega
  have h2S_lt : 2 * S + 1 < n := (Nat.cast_lt (α := ℝ)).mp (by push_cast; nlinarith)
  obtain ⟨y, hy_ker, _, _, hy_le, hy_sum, _⟩ :=
    exists_mem_subspace_linfNormVec_eq_one_and_lpNormVec_ge (LinearMap.ker Φ) (by omega) le_rfl
  obtain ⟨hπy, hhy, hsum_y⟩ : π_u ᵥ* T.inducedMatrix y = 0 ∧ h ᵥ* T.inducedMatrix y = 0 ∧
      ∑ m : Fin n, y m = 0 := by
    simpa [Φ, poissonStationaryLinearMap, LinearMap.mem_ker, Prod.ext_iff] using hy_ker
  let q : Fin n → ℝ := fun m ↦ (1 - y m) / (n : ℝ)
  have hq_prob : IsProbDist q := by
    rw [isProbDist_iff]
    refine ⟨fun m ↦ div_nonneg (by linarith [(abs_le.mp (hy_le m)).2]) hn_pos.le, ?_⟩
    simp [q, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div, hsum_y, hn_pos.ne']
  have hq_mem : q ∈ altHypothesisSet n ε := by
    rw [mem_altHypothesisSet_iff]; refine ⟨hq_prob, ?_⟩
    rw [tvDistVec_apply]
    have hdiff : ∑ m : Fin n, |q m - uniformDist n m| = (1 / (n : ℝ)) * ∑ m : Fin n, |y m| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [uniformDist_apply]; dsimp only [q]
      rw [show (1 - y m) / (n : ℝ) - 1 / (n : ℝ) = -(y m / (n : ℝ)) by ring,
        abs_neg, abs_div, abs_of_pos hn_pos, one_div_mul_eq_div]
    have hcast_dim : (n : ℝ) - (2 * (S : ℝ) + 1) ≤ ∑ m : Fin n, |y m| := by
      have h1 : ((n - (2 * S + 1) : ℕ) : ℝ) ≤ ∑ m : Fin n, |y m| :=
        (Nat.cast_le.mpr hdim).trans hy_sum
      rw [Nat.cast_sub h2S_lt.le] at h1; push_cast at h1; linarith
    have hgt : ε < (1 / 2 : ℝ) * ((1 / (n : ℝ)) * ((n : ℝ) - (2 * (S : ℝ) + 1))) := by
      rw [show (1 / 2 : ℝ) * ((1 / (n : ℝ)) * ((n : ℝ) - (2 * (S : ℝ) + 1))) =
        ((n : ℝ) - (2 * (S : ℝ) + 1)) / (2 * (n : ℝ)) by ring, lt_div_iff₀ (by positivity)]
      linarith
    rw [hdiff]
    exact hgt.trans_le (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hcast_dim (by positivity)) (by norm_num))
  have hvec_eq (v : Fin S → ℝ) (hv : v ᵥ* T.inducedMatrix y = 0) :
      v ᵥ* T.inducedMatrix q = v ᵥ* T.inducedMatrix (uniformDist n) := by
    ext j; have hv_j := congrFun hv j
    simp only [Matrix.vecMul, dotProduct, RandUniformityTester.inducedMatrix_apply,
      uniformDist_apply, Pi.zero_apply] at hv_j ⊢
    have hsplit : ∑ i : Fin S, v i * ∑ m : Fin n, T.transProb (i, j) m * q m =
        (∑ i : Fin S, v i * ∑ m : Fin n, T.transProb (i, j) m * (1 / (n : ℝ))) -
          (1 / (n : ℝ)) * ∑ i : Fin S, v i * ∑ m : Fin n, T.transProb (i, j) m * y m := by
      simp only [q, Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsplit, hv_j, mul_zero, sub_zero]
  have hstat_q : IsStationaryMeasure (T.inducedMatrix q) π_u := by
    rw [isStationaryMeasure_iff, hvec_eq π_u hπy]
    exact (isStationaryMeasure_iff _ _).mp (T.isStationaryMeasure_cesaroLimitDist hu)
  have hpoiss_q : h ᵥ* (1 - T.inducedMatrix q) = Pi.single T.sInit (1 : ℝ) - π_u := by
    rw [Matrix.vecMul_sub, hvec_eq h hhy, ← Matrix.vecMul_sub, hh_poiss]
  have hces_q : T.cesaroLimitDist q = π_u :=
    tendsto_nhds_unique (T.tendsto_cesaro_Icc hq_prob)
      (tendsto_cesaro_of_poisson_and_stationary (T.isStochasticMatrix_inducedMatrix hq_prob)
        T.sInit hstat_q hpoiss_q)
  have herr_u := T.asymptoticDecisionProb_true_eq_cesaroLimitDist hu
  have herr_q := T.asymptoticDecisionProb_false_eq_cesaroLimitDist hq_prob
  rw [hces_q] at herr_q
  have hsum :=
    T.stationaryErrorH0_add_stationaryErrorH1 (T.isProbDist_cesaroLimitDist hu).sum_eq_one
  have hq_le := (T.asymptoticDecisionProb_false_le_errorProbH1 hq_mem).trans herr1
  rw [RandUniformityTester.errorProbH0_def] at herr0; linarith

end Papers.arxiv_2206_09395
