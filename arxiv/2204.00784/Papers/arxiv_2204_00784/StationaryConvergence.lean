module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somenath Biswas, "Various proofs of the
   Fundamental Theorem of Markov Chains", arXiv:2204.00784, https://arxiv.org/abs/2204.00784.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import Papers.arxiv_2204_00784.CouplingConvergence

/-!
# Convergence to Stationarity via Matrix Analysis

This module formalizes Subsection 4.2.5 ("Convergence through matrix analysis") of Somenath Biswas,
*"Various proofs of the Fundamental Theorem of Markov Chains"* (`arXiv:2204.00784v1`), in Lean with
standard axioms, and combines it with both stationary-distribution constructions from Subsections
4.1.1 and 4.1.2:

* Rank-one stationary matrix identities: `isStochasticMatrix_mul_stationaryMatrix` ($R \Pi = \Pi$
  for any row-stochastic matrix $R$) and `stationaryMatrix_mul_eq_stationaryMatrix`
  ($\Pi R = \Pi$ whenever $\pi R = \pi$).
* Positive Doeblin minorization parameter `doeblinDelta` ($\delta = \min_{i, j} P(i, j)/\pi_j$),
  contraction ratio `doeblinTheta` ($\theta = 1 - \delta \in [0, 1)$), and residual stochastic
  matrix `doeblinResidualMatrix` ($Q = \theta^{-1}(P - (1 - \theta)\Pi)$).
* Splitting identity `eq_one_sub_theta_mul_stationaryMatrix_add_theta_mul`
  ($P = (1 - \theta)\Pi + \theta Q$), matrix-power error factorization
  `pow_sub_stationaryMatrix_eq` ($P^n - \Pi = \theta^n (Q^n - \Pi Q^{n-1})$), geometric
  total-variation decay `tvDistVec_pow_row_le_theta_pow`
  ($\|P^n(x, \cdot) - \pi\|_{\mathrm{TV}} \le \theta^n$), and bridge to
  `ProbabilityTheory.IsDoeblinMinorized` (`isDoeblinMinorized_of_isPositiveMatrix`).
* Matrix-analytic convergence theorem `tendsto_pow_stationaryMatrix_of_matrix_analysis` and the
  full Section 4 Fundamental Theorem combining matrix-analytic convergence with both the upward
  spanning-tree stationary distribution `treeStationaryDist`
  (`fundamental_theorem_matrix_analysis`) and the probabilistic return-time stationary distribution
  `probStationaryDist` (`fundamental_theorem_probabilistic_matrix_analysis`).

## Main declarations

* `Papers.«arxiv-2204.00784».isStochasticMatrix_mul_stationaryMatrix`,
  `Papers.«arxiv-2204.00784».stationaryMatrix_mul_eq_stationaryMatrix`.
* `Papers.«arxiv-2204.00784».doeblinDelta`, `Papers.«arxiv-2204.00784».doeblinTheta`,
  `Papers.«arxiv-2204.00784».doeblinResidualMatrix`,
  `Papers.«arxiv-2204.00784».doeblinDelta_pos_and_le_one`,
  `Papers.«arxiv-2204.00784».eq_one_sub_theta_mul_stationaryMatrix_add_theta_mul`,
  `Papers.«arxiv-2204.00784».isStochasticMatrix_and_isStationaryMeasure_doeblinResidualMatrix`,
  `Papers.«arxiv-2204.00784».pow_sub_stationaryMatrix_eq`,
  `Papers.«arxiv-2204.00784».tvDistVec_pow_row_le_theta_pow`,
  `Papers.«arxiv-2204.00784».isDoeblinMinorized_of_isPositiveMatrix`.
* `Papers.«arxiv-2204.00784».tendsto_pow_stationaryMatrix_of_matrix_analysis`,
  `Papers.«arxiv-2204.00784».fundamental_theorem_matrix_analysis`,
  `Papers.«arxiv-2204.00784».fundamental_theorem_probabilistic_matrix_analysis`.

## Source correspondence

* `markov-thm-5.tex`, Subsection 4.2.5 ("Convergence through matrix
  analysis", lines 1186–1240) and Theorem 9 (`\label{conv-thm}`, lines 806–810):
  * Fact 13 (`\label{pi-fact}`, lines 1190–1196): `isStochasticMatrix_mul_stationaryMatrix`,
    `stationaryMatrix_mul_eq_stationaryMatrix`.
  * Splitting $P = (1 - \theta)\Pi + \theta Q$ (Eq. (14), line 1201), error equations
    `\label{error-eq}` and `\label{n-error-eq}` (Eqs. (15)–(16), lines 1204–1225), and rowwise TV
    bound $\|P^n(x, \cdot) - \pi\|_{\mathrm{TV}} \le \theta^n$ (lines 1230–1237):
    `doeblinDelta`, `doeblinTheta`, `doeblinResidualMatrix`, `doeblinDelta_pos_and_le_one`,
    `eq_one_sub_theta_mul_stationaryMatrix_add_theta_mul`, `pow_sub_stationaryMatrix_eq`,
    `tvDistVec_pow_row_le_theta_pow`.
  * Theorem 9 (`\label{conv-thm}`) via matrix analysis and synthesis with Subsections 4.1.2 and
    4.1.1: `tendsto_pow_stationaryMatrix_of_matrix_analysis`,
    `fundamental_theorem_matrix_analysis`, `fundamental_theorem_probabilistic_matrix_analysis`.
  * Note on line 1239 of `markov-thm-5.tex` (`arXiv:2204.00784v1`): the line
    `"Second proof that uses an interesting matrix norm\\"` is an unexpanded heading stub with no
    accompanying mathematical statement or proof before Section 5.
-/

@[expose] public section

open scoped BigOperators Matrix NNReal ENNReal Topology ProbabilityTheory
open Filter Finset Function MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2204_00784

section MatrixAnalysisProof

/-- Left multiplication of a rank-one stationary matrix by a row-stochastic matrix: for every
row-stochastic matrix $R$ and any vector $\pi : \Omega \to \mathbb{R}$, $R \Pi = \Pi$. -/
theorem isStochasticMatrix_mul_stationaryMatrix {Ω : Type*} [Fintype Ω]
    {R : Matrix Ω Ω ℝ} (hR : IsStochasticMatrix R) (π : Ω → ℝ) :
    R * stationaryMatrix π = stationaryMatrix π := by
  ext i j
  simp only [Matrix.mul_apply, stationaryMatrix_apply, ← Finset.sum_mul, hR.row_sum i, one_mul]

/-- Right multiplication of a rank-one stationary matrix by a matrix preserving $\pi$: if $\pi$ is
stationary for $R$ ($\pi R = \pi$), then $\Pi R = \Pi$. -/
theorem stationaryMatrix_mul_eq_stationaryMatrix {Ω : Type*} [Fintype Ω]
    {R : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hπ : IsStationaryMeasure R π) :
    stationaryMatrix π * R = stationaryMatrix π :=
  stationaryMatrix_mul_of_isStationaryMeasure hπ

/-- Doeblin minorization parameter $\delta = \min_{i, j} (P_{ij} / \pi_j)$ on a nonempty finite
state space. -/
noncomputable def doeblinDelta {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p : Ω × Ω ↦ P p.1 p.2 / π p.2

/-- Definitional unfolding of `doeblinDelta`. -/
lemma doeblinDelta_def {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) :
    doeblinDelta P π =
      Finset.univ.inf' Finset.univ_nonempty fun p : Ω × Ω ↦ P p.1 p.2 / π p.2 := rfl

/-- Doeblin contraction ratio $\theta = 1 - \delta$ on a nonempty finite state space. -/
noncomputable def doeblinTheta {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) : ℝ :=
  1 - doeblinDelta P π

/-- Definitional unfolding of `doeblinTheta`. -/
lemma doeblinTheta_def {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) :
    doeblinTheta P π = 1 - doeblinDelta P π := rfl

/-- Residual stochastic matrix $Q = \frac{1}{\theta}(P - (1 - \theta)\Pi)$ when $\theta \ne 0$,
defaulting to $\Pi$ when $\theta = 0$ (where $P = \Pi$). -/
noncomputable def doeblinResidualMatrix {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) : Matrix Ω Ω ℝ :=
  if doeblinTheta P π = 0 then stationaryMatrix π
  else (doeblinTheta P π)⁻¹ • (P - (1 - doeblinTheta P π) • stationaryMatrix π)

/-- Definitional unfolding of `doeblinResidualMatrix`. -/
lemma doeblinResidualMatrix_def {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) :
    doeblinResidualMatrix P π =
      if doeblinTheta P π = 0 then stationaryMatrix π
      else (doeblinTheta P π)⁻¹ • (P - (1 - doeblinTheta P π) • stationaryMatrix π) := rfl

/-- Entrywise lower bound `doeblinDelta P π * π j ≤ P i j` when $\pi$ is strictly positive. -/
lemma doeblinDelta_mul_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hπ_pos : ∀ j, 0 < π j) (i j : Ω) :
    doeblinDelta P π * π j ≤ P i j := by
  have hle : doeblinDelta P π ≤ P i j / π j :=
    Finset.inf'_le (fun p : Ω × Ω ↦ P p.1 p.2 / π p.2) (Finset.mem_univ (i, j))
  exact (le_div_iff₀ (hπ_pos j)).mp hle

/-- Bounds $0 < \delta \le 1$ and $0 \le \theta < 1$ for any positive row-stochastic matrix $P$
and strictly positive probability distribution $\pi$ on a nonempty finite state space. -/
theorem doeblinDelta_pos_and_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hP : IsStochasticMatrix P) (hPos : IsPositiveMatrix P)
    (hπ_prob : IsProbDist π) (hπ_pos : ∀ j, 0 < π j) :
    0 < doeblinDelta P π ∧ doeblinDelta P π ≤ 1 ∧
      0 ≤ doeblinTheta P π ∧ doeblinTheta P π < 1 := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun p : Ω × Ω ↦ P p.1 p.2 / π p.2)
  have hpos : 0 < doeblinDelta P π := by
    rw [doeblinDelta_def, hp]
    exact div_pos (hPos p.1 p.2) (hπ_pos p.2)
  obtain ⟨i₀⟩ := ‹Nonempty Ω›
  have hsum : ∑ j : Ω, doeblinDelta P π * π j ≤ ∑ j : Ω, P i₀ j :=
    Finset.sum_le_sum fun j _ ↦ doeblinDelta_mul_le hπ_pos i₀ j
  rw [← Finset.mul_sum, hπ_prob.sum_eq_one, mul_one, hP.row_sum i₀] at hsum
  rw [doeblinTheta_def]
  exact ⟨hpos, hsum, by linarith, by linarith⟩

/-- Doeblin convex-combination splitting identity: for any row-stochastic matrix $P$ and strictly
positive probability distribution $\pi$ on a nonempty finite state space,
$P = (1 - \theta)\Pi + \theta Q$ where $Q = \mathrm{doeblinResidualMatrix}\,P\,\pi$. -/
theorem eq_one_sub_theta_mul_stationaryMatrix_add_theta_mul {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hP : IsStochasticMatrix P)
    (hπ_prob : IsProbDist π) (hπ_pos : ∀ j, 0 < π j) :
    P = (1 - doeblinTheta P π) • stationaryMatrix π +
      doeblinTheta P π • doeblinResidualMatrix P π := by
  rw [doeblinResidualMatrix_def]
  by_cases hθ0 : doeblinTheta P π = 0
  · rw [ite_eq_left hθ0, hθ0, sub_zero, zero_smul, add_zero, one_smul]
    have hδ1 : doeblinDelta P π = 1 := by rw [doeblinTheta_def] at hθ0; linarith
    have hle : ∀ i j, π j ≤ P i j := fun i j ↦ by
      have hdm := doeblinDelta_mul_le (P := P) hπ_pos i j
      rw [hδ1, one_mul] at hdm
      exact hdm
    ext i j
    by_contra hne
    have hlt : π j < P i j := lt_of_le_of_ne (hle i j) (Ne.symm hne)
    have hsum_lt : ∑ k : Ω, π k < ∑ k : Ω, P i k :=
      Finset.sum_lt_sum (fun k _ ↦ hle i k) ⟨j, Finset.mem_univ j, hlt⟩
    rw [hπ_prob.sum_eq_one, hP.row_sum i] at hsum_lt
    exact lt_irrefl 1 hsum_lt
  · rw [ite_eq_right hθ0, smul_smul, mul_inv_cancel₀ hθ0, one_smul]
    ext i j; simp

/-- The residual matrix $Q = \mathrm{doeblinResidualMatrix}\,P\,\pi$ is row-stochastic, and if
$\pi$ is stationary for $P$, then $\pi$ is also stationary for $Q$. -/
theorem isStochasticMatrix_and_isStationaryMeasure_doeblinResidualMatrix {Ω : Type*} [Fintype Ω]
    [Nonempty Ω] {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hP : IsStochasticMatrix P)
    (hPos : IsPositiveMatrix P) (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    (hπ_pos : ∀ j, 0 < π j) :
    IsStochasticMatrix (doeblinResidualMatrix P π) ∧
      IsStationaryMeasure (doeblinResidualMatrix P π) π := by
  rw [doeblinResidualMatrix_def]
  have hstat_pi : IsStationaryMeasure (stationaryMatrix π) π := by
    rw [isStationaryMeasure_iff, vecMul_stationaryMatrix hπ_prob.sum_eq_one]
  by_cases hθ0 : doeblinTheta P π = 0
  · rw [ite_eq_left hθ0]
    exact ⟨isStochasticMatrix_stationaryMatrix hπ_prob, hstat_pi⟩
  · rw [ite_eq_right hθ0]
    obtain ⟨_, _, hθ_nn, _⟩ := doeblinDelta_pos_and_le_one hP hPos hπ_prob hπ_pos
    have hθ_pos : 0 < doeblinTheta P π := lt_of_le_of_ne hθ_nn (Ne.symm hθ0)
    have h1θ : 1 - doeblinTheta P π = doeblinDelta P π := by rw [doeblinTheta_def]; ring
    have hQ_st : IsStochasticMatrix
        ((doeblinTheta P π)⁻¹ • (P - (1 - doeblinTheta P π) • stationaryMatrix π)) := by
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · simp only [Matrix.smul_apply, Matrix.sub_apply, stationaryMatrix_apply, smul_eq_mul, h1θ]
        exact mul_nonneg (inv_nonneg.mpr hθ_pos.le)
          (sub_nonneg.mpr (doeblinDelta_mul_le hπ_pos i j))
      · simp only [Matrix.smul_apply, Matrix.sub_apply, stationaryMatrix_apply, smul_eq_mul,
          ← Finset.mul_sum, Finset.sum_sub_distrib, hP.row_sum i, hπ_prob.sum_eq_one, mul_one]
        rw [show (1 : ℝ) - (1 - doeblinTheta P π) = doeblinTheta P π by ring]
        exact inv_mul_cancel₀ hθ0
    refine ⟨hQ_st, ?_⟩
    rw [isStationaryMeasure_iff]
    ext j
    simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, Matrix.sub_apply,
      stationaryMatrix_apply, smul_eq_mul, h1θ]
    have hstat_j : ∑ i : Ω, π i * P i j = π j := by
      simpa [Matrix.vecMul, dotProduct] using congr_fun ((isStationaryMeasure_iff P π).mp hπ_stat) j
    have hsum_j :
        ∑ i : Ω, π i * ((doeblinTheta P π)⁻¹ * (P i j - doeblinDelta P π * π j)) =
          (doeblinTheta P π)⁻¹ *
            (∑ i : Ω, π i * P i j - (doeblinDelta P π * ∑ i : Ω, π i) * π j) := by
      have hterm (i : Ω) :
          π i * ((doeblinTheta P π)⁻¹ * (P i j - doeblinDelta P π * π j)) =
            (doeblinTheta P π)⁻¹ * (π i * P i j - (doeblinDelta P π * π i) * π j) := by ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum]
    rw [hsum_j, hstat_j, hπ_prob.sum_eq_one, mul_one, ← h1θ]
    field_simp [hθ0]
    ring

/-- Matrix-power error factorization: for any positive row-stochastic matrix $P$ with strictly
positive stationary probability distribution $\pi$ and every $n \ge 1$,
$P^n - \Pi = \theta^n (Q^n - \Pi Q^{n-1})$. -/
theorem pow_sub_stationaryMatrix_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hP : IsStochasticMatrix P) (hPos : IsPositiveMatrix P)
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) (hπ_pos : ∀ j, 0 < π j)
    {n : ℕ} (hn : 1 ≤ n) :
    P ^ n - stationaryMatrix π =
      (doeblinTheta P π) ^ n •
        ((doeblinResidualMatrix P π) ^ n -
          stationaryMatrix π * (doeblinResidualMatrix P π) ^ (n - 1)) := by
  set θ := doeblinTheta P π
  set Q := doeblinResidualMatrix P π
  obtain ⟨hQ_st, hQ_stat⟩ :=
    isStochasticMatrix_and_isStationaryMeasure_doeblinResidualMatrix hP hPos hπ_prob hπ_stat hπ_pos
  have hPiQ (m : ℕ) : stationaryMatrix π * Q ^ m = stationaryMatrix π :=
    stationaryMatrix_mul_eq_stationaryMatrix (hQ_stat.pow m)
  have hstat_pi : IsStationaryMeasure (stationaryMatrix π) π := by
    rw [isStationaryMeasure_iff, vecMul_stationaryMatrix hπ_prob.sum_eq_one]
  have hPi_sq : stationaryMatrix π * stationaryMatrix π = stationaryMatrix π :=
    stationaryMatrix_mul_eq_stationaryMatrix hstat_pi
  have hP_split : P = (1 - θ) • stationaryMatrix π + θ • Q :=
    eq_one_sub_theta_mul_stationaryMatrix_add_theta_mul hP hπ_prob hπ_pos
  have hpow_eq : ∀ m : ℕ,
      P ^ (1 + m) = (1 - θ ^ (1 + m)) • stationaryMatrix π + θ ^ (1 + m) • Q ^ (1 + m) := by
    intro m
    induction m with
    | zero => simpa using hP_split
    | succ k ih =>
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega, pow_succ, ih, hP_split]
      have hQ_Pi : Q ^ (1 + k) * stationaryMatrix π = stationaryMatrix π :=
        isStochasticMatrix_mul_stationaryMatrix (hQ_st.pow (1 + k)) π
      have hPi_Q : stationaryMatrix π * Q = stationaryMatrix π := by simpa using hPiQ 1
      ext i j
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hPi_sq, hPi_Q, hQ_Pi]
      rw [show Q ^ (1 + k) * Q = Q ^ (1 + k + 1) from (pow_succ Q (1 + k)).symm]
      rw [show θ ^ (1 + k + 1) = θ ^ (1 + k) * θ from pow_succ θ (1 + k)]
      ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [hpow_eq m, hPiQ (1 + m - 1)]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Geometric rowwise total-variation decay: for any positive row-stochastic matrix $P$ with
strictly positive stationary probability distribution $\pi$ and every $n \ge 1$ and $x \in \Omega$,
`tvDistVec ((P ^ n) x) π = (doeblinTheta P π) ^ n * tvDistVec ((Q ^ n) x) ((Π * Q ^ (n - 1)) x)`
and `tvDistVec ((P ^ n) x) π ≤ (doeblinTheta P π) ^ n`. -/
theorem tvDistVec_pow_row_le_theta_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hP : IsStochasticMatrix P) (hPos : IsPositiveMatrix P)
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) (hπ_pos : ∀ j, 0 < π j)
    {n : ℕ} (hn : 1 ≤ n) (x : Ω) :
    tvDistVec ((P ^ n) x) π =
      (doeblinTheta P π) ^ n *
        tvDistVec ((doeblinResidualMatrix P π ^ n) x)
          ((stationaryMatrix π * doeblinResidualMatrix P π ^ (n - 1)) x) ∧
      tvDistVec ((P ^ n) x) π ≤ (doeblinTheta P π) ^ n := by
  obtain ⟨_, _, hθ_nn, _⟩ := doeblinDelta_pos_and_le_one hP hPos hπ_prob hπ_pos
  obtain ⟨hQ_st, hQ_stat⟩ :=
    isStochasticMatrix_and_isStationaryMeasure_doeblinResidualMatrix hP hPos hπ_prob hπ_stat hπ_pos
  have hdiff := pow_sub_stationaryMatrix_eq hP hPos hπ_prob hπ_stat hπ_pos hn
  have hθn_nn : 0 ≤ (doeblinTheta P π) ^ n := pow_nonneg hθ_nn n
  have htv_eq : tvDistVec ((P ^ n) x) π =
      (doeblinTheta P π) ^ n *
        tvDistVec ((doeblinResidualMatrix P π ^ n) x)
          ((stationaryMatrix π * doeblinResidualMatrix P π ^ (n - 1)) x) := by
    rw [tvDistVec_apply, tvDistVec_apply]
    have hentry (y : Ω) :
        |(P ^ n) x y - π y| =
          (doeblinTheta P π) ^ n *
            |(doeblinResidualMatrix P π ^ n) x y -
              (stationaryMatrix π * doeblinResidualMatrix P π ^ (n - 1)) x y| := by
      have hev := congr_fun (congr_fun hdiff x) y
      simp only [Matrix.sub_apply, Matrix.smul_apply, stationaryMatrix_apply, smul_eq_mul] at hev
      rw [hev, abs_mul, abs_of_nonneg hθn_nn]
    simp_rw [hentry, ← Finset.mul_sum]
    ring
  have hrowQ : IsProbDist ((doeblinResidualMatrix P π ^ n) x) :=
    ⟨fun y ↦ (hQ_st.pow n).nonneg x y, (hQ_st.pow n).row_sum x⟩
  have hrowPiQ : IsProbDist ((stationaryMatrix π * doeblinResidualMatrix P π ^ (n - 1)) x) := by
    rw [stationaryMatrix_mul_eq_stationaryMatrix (hQ_stat.pow (n - 1))]
    exact hπ_prob
  have htv_le : tvDistVec ((doeblinResidualMatrix P π ^ n) x)
      ((stationaryMatrix π * doeblinResidualMatrix P π ^ (n - 1)) x) ≤ 1 :=
    tvDistVec_le_one hrowQ hrowPiQ
  exact ⟨htv_eq, htv_eq ▸ mul_le_of_le_one_right hθn_nn htv_le⟩

/-- Every positive row-stochastic matrix $P$ on a nonempty finite state space satisfies
`ProbabilityTheory.IsDoeblinMinorized` with minorization parameter
$\delta = \mathrm{doeblinDelta}\,P\,\pi > 0$ and reference probability measure $\pi$. -/
theorem isDoeblinMinorized_of_isPositiveMatrix {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {P : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (hP : IsStochasticMatrix P) (hPos : IsPositiveMatrix P) (hπ_prob : IsProbDist π)
    (hπ_pos : ∀ j, 0 < π j) :
    ProbabilityTheory.IsDoeblinMinorized
      (Matrix.rowStochastic.toKernel hP.toRowStochastic)
      (doeblinDelta P π) hπ_prob.toPMF.toMeasure := by
  classical
  obtain ⟨hδ_pos, _, _, _⟩ := doeblinDelta_pos_and_le_one hP hPos hπ_prob hπ_pos
  rw [ProbabilityTheory.isDoeblinMinorized_iff]
  refine ⟨hδ_pos.le, inferInstance, fun x B _hB ↦ ?_⟩
  let S : Finset Ω := Finset.univ.filter (· ∈ B)
  have hs : B = ⋃ j ∈ S, ({j} : Set Ω) := by ext j; simp [S]
  have hdisj : Set.PairwiseDisjoint (S : Set Ω) (fun j ↦ ({j} : Set Ω)) :=
    fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab
  have hsum_L : hπ_prob.toPMF.toMeasure B = ∑ j ∈ S, hπ_prob.toPMF.toMeasure {j} := by
    conv_lhs => rw [hs]
    exact measure_biUnion_finset hdisj (fun j _ ↦ measurableSet_singleton j)
  have hsum_R : Matrix.rowStochastic.toKernel hP.toRowStochastic x B =
      ∑ j ∈ S, Matrix.rowStochastic.toKernel hP.toRowStochastic x {j} := by
    conv_lhs => rw [hs]
    exact measure_biUnion_finset hdisj (fun j _ ↦ measurableSet_singleton j)
  rw [hsum_L, hsum_R, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hR_eq : ((Matrix.rowStochastic.toKernel hP.toRowStochastic x) {j}) =
      ENNReal.ofReal (P x j) := by
    rw [Matrix.rowStochastic.toKernel_apply_singleton, ← ENNReal.ofReal_coe_nnreal,
      IsStochasticMatrix.coe_toRowStochastic_apply hP]
  rw [hR_eq,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j), IsProbDist.toPMF_apply,
    ← ENNReal.ofReal_mul hδ_pos.le]
  exact ENNReal.ofReal_le_ofReal (doeblinDelta_mul_le hπ_pos x j)

/-- Convergence to a stationary distribution via matrix analysis: given any stationary probability
distribution $\pi$ of an ergodic row-stochastic matrix $P$ on a finite state space, $\pi$ is
unique, $P^n \to \Pi$, every row of $P^n$ converges to $\pi$ in total-variation distance, and
$\sigma P^n \to \pi$ both coordinatewise and in total-variation distance for every initial
probability distribution $\sigma$. -/
theorem tendsto_pow_stationaryMatrix_of_matrix_analysis {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hErg : IsErgodic P)
    {π : Ω → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) :
    (∀ π' : Ω → ℝ, IsProbDist π' → IsStationaryMeasure P π' → π' = π) ∧
      Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (stationaryMatrix π)) ∧
      (∀ x : Ω, Tendsto (fun n : ℕ ↦ tvDistVec ((P ^ n) x) π) atTop (𝓝 0)) ∧
      (∀ σ : Ω → ℝ, IsProbDist σ →
        Tendsto (fun n : ℕ ↦ σ ᵥ* P ^ n) atTop (𝓝 π) ∧
        Tendsto (fun n : ℕ ↦ tvDistVec (σ ᵥ* P ^ n) π) atTop (𝓝 0)) := by
  have : Nonempty Ω := hπ_prob.nonempty
  obtain ⟨k, hk, hpos_k⟩ := exists_pos_pow_ge_one_forall_ge_of_isErgodic hErg
  have hPk_stoch : IsStochasticMatrix (P ^ k) := hP.pow k
  have hPk_pos : IsPositiveMatrix (P ^ k) := hpos_k k le_rfl
  have hπ_stat_k : IsStationaryMeasure (P ^ k) π := hπ_stat.pow k
  have hπ_pos : ∀ j : Ω, 0 < π j := fun j ↦ by
    rw [← congr_fun ((isStationaryMeasure_iff (P ^ k) π).mp hπ_stat_k) j]
    exact vecMul_pos_of_isPositiveMatrix hPk_pos hπ_prob j
  obtain ⟨_, _, hθ_nn, hθ_lt1⟩ := doeblinDelta_pos_and_le_one hPk_stoch hPk_pos hπ_prob hπ_pos
  have hθ_pow : Tendsto (fun m : ℕ ↦ (doeblinTheta (P ^ k) π) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt1
  have htv_lim : ∀ x : Ω, Tendsto (fun m : ℕ ↦ tvDistVec (((P ^ k) ^ m) x) π) atTop (𝓝 0) :=
    fun x ↦ (tendsto_add_atTop_iff_nat 1).mp <|
      squeeze_zero (fun _ ↦ tvDistVec_nonneg _ _)
        (fun m ↦ (tvDistVec_pow_row_le_theta_pow hPk_stoch hPk_pos hπ_prob hπ_stat_k hπ_pos
          (Nat.le_add_left 1 m) x).2)
        ((tendsto_add_atTop_iff_nat 1).mpr hθ_pow)
  have hlim_k : Tendsto (fun m : ℕ ↦ (P ^ k) ^ m) atTop (𝓝 (stationaryMatrix π)) :=
    (tendsto_pow_stationaryMatrix_iff_forall_entry (P ^ k) π).mpr
      ((tendsto_tvDistVec_pow_row_iff_forall_entry (P ^ k) π).mp htv_lim)
  obtain ⟨⟨π₀, _, huniq₀⟩, _, _, hlim_P, _⟩ :=
    fundamental_theorem_of_positive_case hP hk hπ_prob hπ_stat_k hπ_pos hlim_k
  have huniq : ∀ π' : Ω → ℝ, IsProbDist π' → IsStationaryMeasure P π' → π' = π :=
    fun π' hprob' hstat' ↦
      (huniq₀ π' ⟨hprob', hstat'⟩).trans (huniq₀ π ⟨hπ_prob, hπ_stat⟩).symm
  have htv_P : ∀ x : Ω, Tendsto (fun n : ℕ ↦ tvDistVec ((P ^ n) x) π) atTop (𝓝 0) :=
    (tendsto_tvDistVec_pow_row_iff_forall_entry P π).mpr
      ((tendsto_pow_stationaryMatrix_iff_forall_entry P π).mp hlim_P)
  exact ⟨huniq, hlim_P, htv_P,
    fun σ hσ ↦ tendsto_vecMul_pow_of_tendsto_stationaryMatrix hlim_P hσ⟩

/-- Fundamental theorem of finite ergodic Markov chains combining the upward spanning-tree
stationary distribution `treeStationaryDist P` with matrix-analytic Doeblin convergence: for any
finite ergodic row-stochastic matrix $P$ on a nonempty state space $\Omega$, there exists a unique
stationary probability distribution $\pi > 0$, $P^n \to \Pi$, and both `σ ᵥ* P ^ n → π` and
`tvDistVec (σ ᵥ* P ^ n) π → 0` for every initial probability distribution $\sigma$. -/
theorem fundamental_theorem_matrix_analysis {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hErg : IsErgodic P) :
    ∃ π : Ω → ℝ, (∃! π' : Ω → ℝ, IsProbDist π' ∧ IsStationaryMeasure P π') ∧
      IsProbDist π ∧ IsStationaryMeasure P π ∧ (∀ x : Ω, 0 < π x) ∧
      Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (stationaryMatrix π)) ∧
      (∀ σ : Ω → ℝ, IsProbDist σ →
        Tendsto (fun n : ℕ ↦ σ ᵥ* P ^ n) atTop (𝓝 π) ∧
        Tendsto (fun n : ℕ ↦ tvDistVec (σ ᵥ* P ^ n) π) atTop (𝓝 0)) := by
  let π : Ω → ℝ := treeStationaryDist P
  have hπ_prob : IsProbDist π := isProbDist_treeStationaryDist hP hErg.1
  have hπ_stat : IsStationaryMeasure P π := isStationaryMeasure_treeStationaryDist hP
  have hπ_pos : ∀ x : Ω, 0 < π x := treeStationaryDist_pos hErg.1
  obtain ⟨huniq, hlim_P, _, hconv⟩ :=
    tendsto_pow_stationaryMatrix_of_matrix_analysis hP hErg hπ_prob hπ_stat
  exact ⟨π, ⟨π, ⟨hπ_prob, hπ_stat⟩, fun π' ⟨h1, h2⟩ ↦ huniq π' h1 h2⟩,
    hπ_prob, hπ_stat, hπ_pos, hlim_P, hconv⟩

/-- Fundamental theorem of finite ergodic Markov chains combining the return-time stationary
distribution `probStationaryDist hP z₀` with matrix-analytic Doeblin convergence: for any finite
ergodic row-stochastic matrix $P$ and reference state $z_0 \in \Omega$, the excursion-normalized
distribution $\pi = \mathrm{probStationaryDist}\,hP\,z_0$ is the unique stationary probability
distribution of $P$, satisfies $\pi(x) > 0$ for all $x$, and attracts $P^n$ and $\sigma P^n$
entrywise and in total-variation distance. -/
theorem fundamental_theorem_probabilistic_matrix_analysis {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hErg : IsErgodic P) (z₀ : Ω) :
    let π := probStationaryDist hP z₀
    (∃! π' : Ω → ℝ, IsProbDist π' ∧ IsStationaryMeasure P π') ∧
      IsProbDist π ∧ IsStationaryMeasure P π ∧ (∀ x : Ω, 0 < π x) ∧
      Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (stationaryMatrix π)) ∧
      (∀ x : Ω, Tendsto (fun n : ℕ ↦ tvDistVec ((P ^ n) x) π) atTop (𝓝 0)) ∧
      (∀ σ : Ω → ℝ, IsProbDist σ →
        Tendsto (fun n : ℕ ↦ σ ᵥ* P ^ n) atTop (𝓝 π) ∧
        Tendsto (fun n : ℕ ↦ tvDistVec (σ ᵥ* P ^ n) π) atTop (𝓝 0)) := by
  let π : Ω → ℝ := probStationaryDist hP z₀
  have hπ_prob : IsProbDist π := isProbDist_probStationaryDist hP hErg.1 z₀
  have hπ_stat : IsStationaryMeasure P π := isStationaryMeasure_probStationaryDist hP hErg.1 z₀
  have hπ_pos : ∀ x : Ω, 0 < π x := probStationaryDist_pos hP hErg.1 z₀
  obtain ⟨huniq, hlim_P, htv_P, hconv⟩ :=
    tendsto_pow_stationaryMatrix_of_matrix_analysis hP hErg hπ_prob hπ_stat
  exact ⟨⟨π, ⟨hπ_prob, hπ_stat⟩, fun π' ⟨h1, h2⟩ ↦ huniq π' h1 h2⟩,
    hπ_prob, hπ_stat, hπ_pos, hlim_P, htv_P, hconv⟩

end MatrixAnalysisProof

end Papers.arxiv_2204_00784
