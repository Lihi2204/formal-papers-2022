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

public import PaperLib.Probability.MarkovChain.FundamentalMatrix
public import Papers.arxiv_2206_09395.Defs

/-!
# Stationary Cut-Flow Conservation, Two-State Ergodic Reset, and TV Submultiplicativity

This module formalizes the stationary cut-flow conservation identity (Lemma 8), the Kac return-time
bound and two-absorbing-state ergodic reset perturbation (Lemma 6), the abstract recurrent-class
stationary perturbation equations, and total-variation mixing submultiplicativity from Section 5.3
and Appendix B of `uniformity.tex` (`arXiv:2206.09395v1`) under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2206.09395».stationary_cut_flow_eq`, `Papers.«arxiv-2206.09395».lem_simple`:
  stationary cut-flow conservation (Lemma 8).
- `Papers.«arxiv-2206.09395».ergodicResetAbsorbProb`, `Papers.«arxiv-2206.09395».transientBlock`,
  `Papers.«arxiv-2206.09395».absorbProbVec`, `Papers.«arxiv-2206.09395».expectedAbsorbTime`,
  `Papers.«arxiv-2206.09395».ergodicResetTwoMatrix`,
  `Papers.«arxiv-2206.09395».ergodicResetTwoStationary`,
  `Papers.«arxiv-2206.09395».lem_make_ergodic`:
  two-absorbing-state $\delta$-reset Markov chain and stationary perturbation bound (Lemma 6).
- `Papers.«arxiv-2206.09395».recurrentPerturbationVec`,
  `Papers.«arxiv-2206.09395».sub_vecMul_one_sub_eq_perturbation`,
  `Papers.«arxiv-2206.09395».sum_inflow_le_delta_of_cut_flow`,
  `Papers.«arxiv-2206.09395».abs_perturbation_le_delta_mul`,
  `Papers.«arxiv-2206.09395».l2Norm_perturbation_le`:
  abstract recurrent-class perturbation equation and norm bounds.
- `Papers.«arxiv-2206.09395».abs_sub_le_tvDistVec`,
  `Papers.«arxiv-2206.09395».tvDistVec_vecMul_le_two_mul_of_forall_tvDistVec_le`,
  `Papers.«arxiv-2206.09395».tvDistVec_vecMul_pow_add_le_of_isPrimitive`:
  pointwise coordinate bound and geometric total-variation contraction for primitive chains.
- `Papers.«arxiv-2206.09395».ReducibleState`, `Papers.«arxiv-2206.09395».IsClosedRecurrentClasses`,
  `Papers.«arxiv-2206.09395».transientSubmatrix`, `Papers.«arxiv-2206.09395».recurrentClassMatrix`,
  `Papers.«arxiv-2206.09395».reducibleResetMatrix`:
  multi-class reducible state space, submatrices, and $\delta$-reset transition matrix.

## Source correspondence

Source file: `uniformity.tex` (`arXiv:2206.09395v1`):
- Section 5.3 (lines 350–365, Lemma 6 `\label{lem:make_ergodic}`):
  `ergodicResetAbsorbProb`, `kac_return_time_game_bound`, `ergodicResetTwoMatrix`,
  `ergodicResetTwoStationary`, `lem_make_ergodic`.
- Appendix B (lines 428–469, Lemma 8 `\label{lem:simple}` and eqs. `\label{eq:norm_bound}`,
  `\label{eq:mixing}`):
  `stationary_cut_flow_eq`, `lem_simple`, `recurrentPerturbationVec`,
  `sub_vecMul_one_sub_eq_perturbation`, `abs_perturbation_le_delta_mul`, `l2Norm_perturbation_le`,
  `tvDistVec_vecMul_pow_add_le_of_isPrimitive`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2206_09395

/-! ### 1. Stationary cut-flow conservation (Lemma 8) and two-absorbing-state reset (Lemma 6) -/

/-- **Stationary Cut-Flow Conservation Lemma**: for any finite row-stochastic matrix $P$, stationary
measure $\pi$, and subset $C \subseteq \mathcal{S}$,
$\sum_{i \in C} \sum_{j \in C^c} \pi_i P_{i, j} = \sum_{i \in C^c} \sum_{j \in C} \pi_i P_{i, j}$.
-/
theorem stationary_cut_flow_eq {𝒮 : Type*} [Fintype 𝒮] [DecidableEq 𝒮]
    {P : Matrix 𝒮 𝒮 ℝ} (hP : IsStochasticMatrix P) {π : 𝒮 → ℝ}
    (hstat : IsStationaryMeasure P π) (C : Finset 𝒮) :
    ∑ i ∈ C, ∑ j ∈ Cᶜ, π i * P i j = ∑ i ∈ Cᶜ, ∑ j ∈ C, π i * P i j := by
  have h1 : (∑ i ∈ C, ∑ j ∈ C, π i * P i j) + (∑ i ∈ C, ∑ j ∈ Cᶜ, π i * P i j) =
      ∑ i ∈ C, π i := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_add_sum_compl, ← Finset.mul_sum, hP.row_sum i, mul_one]
  have h2 : (∑ i ∈ C, ∑ j ∈ C, π i * P i j) + (∑ i ∈ Cᶜ, ∑ j ∈ C, π i * P i j) =
      ∑ j ∈ C, π j := by
    rw [Finset.sum_comm (s := C) (t := C), Finset.sum_comm (s := Cᶜ) (t := C),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_add_sum_compl]
    simpa [Matrix.vecMul, dotProduct] using congrFun ((isStationaryMeasure_iff P π).mp hstat) j
  linarith

/-- Alias for `stationary_cut_flow_eq` matching Lemma 8 (`\label{lem:simple}`). -/
theorem lem_simple {𝒮 : Type*} [Fintype 𝒮] [DecidableEq 𝒮]
    {P : Matrix 𝒮 𝒮 ℝ} (hP : IsStochasticMatrix P) {π : 𝒮 → ℝ}
    (hstat : IsStationaryMeasure P π) (C : Finset 𝒮) :
    ∑ i ∈ C, ∑ j ∈ Cᶜ, π i * P i j = ∑ i ∈ Cᶜ, ∑ j ∈ C, π i * P i j :=
  stationary_cut_flow_eq hP hstat C

/-- **General Stationary-Process Cut-Flow Conservation (Lemma 8, `\label{lem:simple}`)**:
for any finite measure $\mu$ on $\Omega$, sequence $\{X_n\}$ over a measurable alphabet
$\mathcal{S}$ whose one-step marginals agree on a measurable set $\mathcal{C} \subseteq \mathcal{S}$
($\mu(X_n \in \mathcal{C}) = \mu(X_{n+1} \in \mathcal{C})$),
$\mu(X_n \in \mathcal{C},\, X_{n+1} \in \mathcal{C}^c) =
\mu(X_n \in \mathcal{C}^c,\, X_{n+1} \in \mathcal{C})$. -/
theorem lem_simple_stationary_process {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → 𝒮} {C : Set 𝒮} (n : ℕ)
    (hXn : Measurable (X n)) (hXn1 : Measurable (X (n + 1))) (hC : MeasurableSet C)
    (hstat : μ (X n ⁻¹' C) = μ (X (n + 1) ⁻¹' C)) :
    μ (X n ⁻¹' C ∩ X (n + 1) ⁻¹' Cᶜ) = μ (X n ⁻¹' Cᶜ ∩ X (n + 1) ⁻¹' C) := by
  have hA : MeasurableSet (X n ⁻¹' C) := hXn hC
  have hB : MeasurableSet (X (n + 1) ⁻¹' C) := hXn1 hC
  have h1 : μ (X n ⁻¹' C ∩ X (n + 1) ⁻¹' C) + μ (X n ⁻¹' C ∩ X (n + 1) ⁻¹' Cᶜ) =
      μ (X n ⁻¹' C) := by
    simpa only [Set.preimage_compl, Set.sdiff_eq] using
      measure_inter_add_sdiff (X n ⁻¹' C) hB (μ := μ)
  have h2 : μ (X n ⁻¹' C ∩ X (n + 1) ⁻¹' C) + μ (X n ⁻¹' Cᶜ ∩ X (n + 1) ⁻¹' C) =
      μ (X (n + 1) ⁻¹' C) := by
    simpa only [Set.inter_comm (X (n + 1) ⁻¹' C), Set.preimage_compl, Set.sdiff_eq] using
      measure_inter_add_sdiff (X (n + 1) ⁻¹' C) hA (μ := μ)
  exact (ENNReal.add_right_inj (measure_ne_top μ _)).mp (h1.trans (hstat.trans h2.symm))

/-- The Kac return-time stationary expression $\pi_i = \frac{p_\infty(i)}{1 + \delta \tau_s}$ for
absorbing state $i \in \mathrm{Fin}\,2$ under reset probability $\delta$ and expected absorption
time $\tau_s$. -/
noncomputable def ergodicResetAbsorbProb (p_inf : Fin 2 → ℝ) (τ_s δ : ℝ) (i : Fin 2) : ℝ :=
  p_inf i / (1 + δ * τ_s)

/-- Unfolding formula for `ergodicResetAbsorbProb`. -/
theorem ergodicResetAbsorbProb_def (p_inf : Fin 2 → ℝ) (τ_s δ : ℝ) (i : Fin 2) :
    ergodicResetAbsorbProb p_inf τ_s δ i = p_inf i / (1 + δ * τ_s) := by rfl

/-- Evaluation of `ergodicResetAbsorbProb`. -/
@[simp, grind =]
theorem ergodicResetAbsorbProb_apply (p_inf : Fin 2 → ℝ) (τ_s δ : ℝ) (i : Fin 2) :
    ergodicResetAbsorbProb p_inf τ_s δ i = p_inf i / (1 + δ * τ_s) := by rfl

/-- Monotonicity of the Kac expected return time bound
$\frac{1 + \delta \tau_s}{p_\infty(i)} \le \frac{1 + \delta T_{\mathrm{hit}}}{p_\infty(i)}$. -/
private theorem expectedReturnTime_le {p_inf : Fin 2 → ℝ} {τ_s T_hit δ : ℝ} {i : Fin 2}
    (hp : 0 < p_inf i) (hτ : τ_s ≤ T_hit) (hδ : 0 ≤ δ) :
    (1 + δ * τ_s) / p_inf i ≤ (1 + δ * T_hit) / p_inf i :=
  div_le_div_of_nonneg_right (by nlinarith) hp.le

/-- Algebraic derivation of the Kac return-time game upper bound
$(1 - \delta) + \delta T_{\mathrm{hit}} + (\delta T_{\mathrm{hit}} + 1)\frac{1 - p_0}{p_0} \le
\frac{1 + \delta T_{\mathrm{hit}}}{p_0}$. -/
theorem kac_return_time_game_bound {p₀ δ T_hit : ℝ} (hp₀ : 0 < p₀) (hδ : 0 ≤ δ) :
    (1 - δ) + δ * T_hit + (δ * T_hit + 1) * ((1 - p₀) / p₀) ≤ (1 + δ * T_hit) / p₀ := by
  rw [le_div_iff₀ hp₀]
  have h1 : ((1 - δ) + δ * T_hit + (δ * T_hit + 1) * ((1 - p₀) / p₀)) * p₀ =
      1 + δ * T_hit - δ * p₀ := by field_simp [hp₀.ne']; ring
  rw [h1]; nlinarith

/-- Perturbation bound on `ergodicResetAbsorbProb` when $\delta = \frac{1}{M T_{\mathrm{hit}}}$ and
$0 \le \tau_s \le T_{\mathrm{hit}}$. -/
theorem abs_ergodicResetAbsorbProb_sub_le {p_inf : Fin 2 → ℝ} (hp : IsProbDist p_inf)
    {τ_s T_hit M δ : ℝ} (hτ0 : 0 ≤ τ_s) (hτ : τ_s ≤ T_hit)
    (hT : 0 < T_hit) (hM : 0 < M) (hδ : δ = 1 / (M * T_hit)) (i : Fin 2) :
    |ergodicResetAbsorbProb p_inf τ_s δ i - p_inf i| ≤ (1 / (M + 1)) * p_inf i ∧
      |ergodicResetAbsorbProb p_inf τ_s δ i - p_inf i| ≤
        (1 / (M + 1)) * max (p_inf 0) (p_inf 1) ∧
      |ergodicResetAbsorbProb p_inf τ_s δ i - p_inf i| ≤ 1 / (M + 1) := by
  have hδ_nn : 0 ≤ δ := by rw [hδ]; positivity
  have h1_pos : 0 < 1 + δ * τ_s := by nlinarith
  have hpi_nn : 0 ≤ p_inf i := hp.nonneg i
  have hdiff : ergodicResetAbsorbProb p_inf τ_s δ i - p_inf i =
      -(p_inf i * (δ * τ_s / (1 + δ * τ_s))) := by
    rw [ergodicResetAbsorbProb_apply]; field_simp [h1_pos.ne']; ring
  have habs : |ergodicResetAbsorbProb p_inf τ_s δ i - p_inf i| =
      (δ * τ_s / (1 + δ * τ_s)) * p_inf i := by
    rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hpi_nn,
      abs_of_nonneg (div_nonneg (mul_nonneg hδ_nn hτ0) h1_pos.le), mul_comm]
  have hδτ_le : δ * τ_s ≤ 1 / M := by
    rw [hδ]
    calc (1 / (M * T_hit)) * τ_s ≤ (1 / (M * T_hit)) * T_hit :=
        mul_le_mul_of_nonneg_left hτ (by positivity)
      _ = 1 / M := by field_simp [hM.ne', hT.ne']
  have hfrac_le : δ * τ_s / (1 + δ * τ_s) ≤ 1 / (M + 1) := by
    rw [div_le_div_iff₀ h1_pos (by linarith), le_div_iff₀ hM] at *; linarith
  have hbound1 : |ergodicResetAbsorbProb p_inf τ_s δ i - p_inf i| ≤ (1 / (M + 1)) * p_inf i := by
    rw [habs]; exact mul_le_mul_of_nonneg_right hfrac_le hpi_nn
  have hpi_le_max : p_inf i ≤ max (p_inf 0) (p_inf 1) := by
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hmax_le_one : max (p_inf 0) (p_inf 1) ≤ 1 := by
    have hsum := hp.sum_eq_one; rw [Fin.sum_univ_two] at hsum
    exact max_le (by linarith [hp.nonneg 1]) (by linarith [hp.nonneg 0])
  have hbound2 : |ergodicResetAbsorbProb p_inf τ_s δ i - p_inf i| ≤
      (1 / (M + 1)) * max (p_inf 0) (p_inf 1) :=
    hbound1.trans (mul_le_mul_of_nonneg_left hpi_le_max (by positivity))
  have hbound3 : |ergodicResetAbsorbProb p_inf τ_s δ i - p_inf i| ≤ 1 / (M + 1) :=
    hbound2.trans (by simpa using mul_le_mul_of_nonneg_left hmax_le_one (by positivity))
  exact ⟨hbound1, hbound2, hbound3⟩

/-- The transient-to-transient transition block $Q_{u, v} = P(\mathrm{inl}\,u, \mathrm{inl}\,v)$ of
a Markov chain on $\mathrm{Fin}\,T \oplus \mathrm{Fin}\,2$. -/
def transientBlock {T : ℕ} (P : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ) :
    Matrix (Fin T) (Fin T) ℝ := fun u v ↦ P (Sum.inl u) (Sum.inl v)
/-- Unfolding formula for `transientBlock`. -/
theorem transientBlock_def {T : ℕ} (P : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ) :
    transientBlock P = fun u v ↦ P (Sum.inl u) (Sum.inl v) := by rfl
/-- Entry evaluation of `transientBlock`. -/
@[simp, grind =]
theorem transientBlock_apply {T : ℕ} (P : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ)
    (u v : Fin T) : transientBlock P u v = P (Sum.inl u) (Sum.inl v) := by rfl

/-- The absorption probability vector
$p_\infty(i) = \sum_{u \in \mathrm{Fin}\,T} h_u P(\mathrm{inl}\,u, \mathrm{inr}\,i)$ into absorbing
state $i \in \mathrm{Fin}\,2$ given expected transient visit counts $h$. -/
def absorbProbVec {T : ℕ} (P : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ)
    (h : Fin T → ℝ) (i : Fin 2) : ℝ := ∑ u : Fin T, h u * P (Sum.inl u) (Sum.inr i)
/-- Unfolding formula for `absorbProbVec`. -/
theorem absorbProbVec_def {T : ℕ} (P : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ) (h : Fin T → ℝ) :
    absorbProbVec P h = fun i ↦ ∑ u : Fin T, h u * P (Sum.inl u) (Sum.inr i) := by rfl
/-- Pointwise evaluation of `absorbProbVec`. -/
@[simp, grind =]
theorem absorbProbVec_apply {T : ℕ} (P : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ)
    (h : Fin T → ℝ) (i : Fin 2) :
    absorbProbVec P h i = ∑ u : Fin T, h u * P (Sum.inl u) (Sum.inr i) := by rfl

/-- The expected absorption time $\tau_s = \sum_{u \in \mathrm{Fin}\,T} h_u$ from the transient
visit-count vector $h$. -/
def expectedAbsorbTime {T : ℕ} (h : Fin T → ℝ) : ℝ := ∑ u : Fin T, h u
/-- Unfolding formula for `expectedAbsorbTime`. -/
theorem expectedAbsorbTime_def {T : ℕ} (h : Fin T → ℝ) : expectedAbsorbTime h = ∑ u : Fin T, h u :=
  by rfl
/-- Nonnegativity of `expectedAbsorbTime h` when $h \ge 0$. -/
theorem expectedAbsorbTime_nonneg {T : ℕ} {h : Fin T → ℝ} (hh : ∀ u : Fin T, 0 ≤ h u) :
    0 ≤ expectedAbsorbTime h := by
  rw [expectedAbsorbTime_def]; exact Finset.sum_nonneg fun u _ ↦ hh u

/-- When $P$ is row-stochastic and $h \ge 0$ satisfies $h^\top (I - Q) = e_s^\top$ for
$s \in \mathrm{Fin}\,T$, the absorption probability vector `absorbProbVec P h` is a valid
probability distribution on $\mathrm{Fin}\,2$. -/
theorem isProbDist_absorbProbVec {T : ℕ} {P : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ}
    (hP : IsStochasticMatrix P) {s : Fin T} {h : Fin T → ℝ} (hh_nn : ∀ u : Fin T, 0 ≤ h u)
    (hh_eq : h ᵥ* (1 - transientBlock P) = Pi.single s 1) : IsProbDist (absorbProbVec P h) := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [absorbProbVec_apply]
    exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hh_nn u) (hP.nonneg _ _)
  have hrow : ∀ u : Fin T,
      ∑ i : Fin 2, P (Sum.inl u) (Sum.inr i) = 1 - ∑ v : Fin T, transientBlock P u v := fun u ↦ by
    have h1 := hP.row_sum (Sum.inl u)
    rw [Fintype.sum_sum_type] at h1; simp only [transientBlock_apply]; linarith
  have hsub : h ᵥ* (1 - transientBlock P) = h - h ᵥ* transientBlock P := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one]
  have hrhs : ∑ v : Fin T, (h ᵥ* (1 - transientBlock P)) v =
      (∑ u : Fin T, h u) - ∑ u : Fin T, h u * ∑ v : Fin T, transientBlock P u v := by
    rw [hsub]; simp only [Pi.sub_apply, Finset.sum_sub_distrib, Matrix.vecMul, dotProduct]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦
      (Finset.mul_sum Finset.univ (fun v ↦ transientBlock P u v) (h u)).symm
  have hlhs : ∑ i : Fin 2, absorbProbVec P h i =
      (∑ u : Fin T, h u) - ∑ u : Fin T, h u * ∑ v : Fin T, transientBlock P u v := by
    simp only [absorbProbVec_apply]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow, mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [hlhs, ← hrhs, hh_eq]; simp

/-- The $\delta$-reset perturbed transition matrix on $\mathrm{Fin}\,T \oplus \mathrm{Fin}\,2$
obtained by redirecting each absorbing state $\mathrm{inr}\,i$ ($i \in \mathrm{Fin}\,2$) to the
initial transient state $\mathrm{inl}\,s$ with probability $\delta$ and keeping it at
$\mathrm{inr}\,i$ with probability $1 - \delta$. -/
def ergodicResetTwoMatrix {T : ℕ} (P : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ)
    (s : Fin T) (δ : ℝ) : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ :=
  fun x y ↦ match x with
    | Sum.inl u => P (Sum.inl u) y
    | Sum.inr i => if y = Sum.inl s then δ else if y = Sum.inr i then 1 - δ else 0
/-- Unfolding formula for `ergodicResetTwoMatrix`. -/
theorem ergodicResetTwoMatrix_def {T : ℕ} (P : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ)
    (s : Fin T) (δ : ℝ) :
    ergodicResetTwoMatrix P s δ = fun x y ↦ match x with
      | Sum.inl u => P (Sum.inl u) y
      | Sum.inr i => if y = Sum.inl s then δ else if y = Sum.inr i then 1 - δ else 0 := by rfl
/-- Evaluation of `ergodicResetTwoMatrix` on transient row $\mathrm{inl}\,u$. -/
@[simp, grind =]
theorem ergodicResetTwoMatrix_inl {T : ℕ} (P : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ)
    (s : Fin T) (δ : ℝ) (u : Fin T) (y : Fin T ⊕ Fin 2) :
    ergodicResetTwoMatrix P s δ (Sum.inl u) y = P (Sum.inl u) y := by rfl
/-- Evaluation of `ergodicResetTwoMatrix` on absorbing row $\mathrm{inr}\,i$. -/
@[simp, grind =]
theorem ergodicResetTwoMatrix_inr {T : ℕ} (P : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ)
    (s : Fin T) (δ : ℝ) (i : Fin 2) (y : Fin T ⊕ Fin 2) :
    ergodicResetTwoMatrix P s δ (Sum.inr i) y =
      if y = Sum.inl s then δ else if y = Sum.inr i then 1 - δ else 0 := by rfl

/-- When $P$ is row-stochastic and $\delta \in [0, 1]$, `ergodicResetTwoMatrix P s δ` is
row-stochastic. -/
theorem isStochasticMatrix_ergodicResetTwoMatrix {T : ℕ}
    {P : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ} (hP : IsStochasticMatrix P)
    (s : Fin T) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsStochasticMatrix (ergodicResetTwoMatrix P s δ) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · cases x with
    | inl u => rw [ergodicResetTwoMatrix_inl]; exact hP.nonneg (Sum.inl u) y
    | inr i => rw [ergodicResetTwoMatrix_inr]; split_ifs <;> linarith
  · cases x with
    | inl u => simp only [ergodicResetTwoMatrix_inl]; exact hP.row_sum (Sum.inl u)
    | inr i =>
      rw [Fintype.sum_sum_type]
      simp only [ergodicResetTwoMatrix_inr, Sum.inl.injEq, reduceCtorEq, ite_false, Sum.inr.injEq]
      simp [Finset.sum_ite_eq']

/-- The explicit stationary probability distribution of `ergodicResetTwoMatrix P s δ` determined by
the transient visit-count vector $h$:
$\pi(\mathrm{inl}\,u) = \frac{\delta h_u}{1 + \delta \tau_s}$ and
$\pi(\mathrm{inr}\,i) = \frac{p_\infty(i)}{1 + \delta \tau_s}$. -/
noncomputable def ergodicResetTwoStationary {T : ℕ}
    (P : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ) (h : Fin T → ℝ) (δ : ℝ) : Fin T ⊕ Fin 2 → ℝ :=
  fun x ↦ match x with
    | Sum.inl u => (δ * h u) / (1 + δ * expectedAbsorbTime h)
    | Sum.inr i => ergodicResetAbsorbProb (absorbProbVec P h) (expectedAbsorbTime h) δ i
/-- Unfolding formula for `ergodicResetTwoStationary`. -/
theorem ergodicResetTwoStationary_def {T : ℕ}
    (P : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ) (h : Fin T → ℝ) (δ : ℝ) :
    ergodicResetTwoStationary P h δ = fun x ↦ match x with
      | Sum.inl u => (δ * h u) / (1 + δ * expectedAbsorbTime h)
      | Sum.inr i => ergodicResetAbsorbProb (absorbProbVec P h) (expectedAbsorbTime h) δ i := by rfl
/-- Evaluation of `ergodicResetTwoStationary` on transient state $\mathrm{inl}\,u$. -/
@[simp, grind =]
theorem ergodicResetTwoStationary_inl {T : ℕ}
    (P : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ) (h : Fin T → ℝ) (δ : ℝ) (u : Fin T) :
    ergodicResetTwoStationary P h δ (Sum.inl u) =
      (δ * h u) / (1 + δ * expectedAbsorbTime h) := by rfl
/-- Evaluation of `ergodicResetTwoStationary` on absorbing state $\mathrm{inr}\,i$. -/
@[simp, grind =]
theorem ergodicResetTwoStationary_inr {T : ℕ}
    (P : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ) (h : Fin T → ℝ) (δ : ℝ) (i : Fin 2) :
    ergodicResetTwoStationary P h δ (Sum.inr i) =
      ergodicResetAbsorbProb (absorbProbVec P h) (expectedAbsorbTime h) δ i := by rfl

/-- When $P$ is row-stochastic, $h \ge 0$ satisfies $h^\top (I - Q) = e_s^\top$, and $\delta \ge 0$,
`ergodicResetTwoStationary P h δ` is a probability distribution on
$\mathrm{Fin}\,T \oplus \mathrm{Fin}\,2$. -/
theorem isProbDist_ergodicResetTwoStationary {T : ℕ}
    {P : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ} (hP : IsStochasticMatrix P)
    {s : Fin T} {h : Fin T → ℝ} (hh_nn : ∀ u : Fin T, 0 ≤ h u)
    (hh_eq : h ᵥ* (1 - transientBlock P) = Pi.single s 1) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    IsProbDist (ergodicResetTwoStationary P h δ) := by
  have habs_prob := isProbDist_absorbProbVec hP hh_nn hh_eq
  have hτ_nn := expectedAbsorbTime_nonneg hh_nn
  have hZ_pos : 0 < 1 + δ * expectedAbsorbTime h := by nlinarith
  rw [isProbDist_iff]; refine ⟨fun x ↦ ?_, ?_⟩
  · cases x with
    | inl u =>
      rw [ergodicResetTwoStationary_inl]; exact div_nonneg (mul_nonneg hδ0 (hh_nn u)) hZ_pos.le
    | inr i =>
      rw [ergodicResetTwoStationary_inr, ergodicResetAbsorbProb_apply]
      exact div_nonneg (habs_prob.nonneg i) hZ_pos.le
  · rw [Fintype.sum_sum_type]
    simp only [ergodicResetTwoStationary_inl, ergodicResetTwoStationary_inr,
      ergodicResetAbsorbProb_apply, ← Finset.sum_div, ← Finset.mul_sum, ← expectedAbsorbTime_def,
      habs_prob.sum_eq_one]
    rw [← add_div, add_comm (δ * expectedAbsorbTime h) 1, div_self hZ_pos.ne']

/-- When $P$ is row-stochastic and $h \ge 0$ satisfies $h^\top (I - Q) = e_s^\top$,
`ergodicResetTwoStationary P h δ` is stationary for `ergodicResetTwoMatrix P s δ`. -/
theorem isStationaryMeasure_ergodicResetTwoStationary {T : ℕ}
    {P : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ} (hP : IsStochasticMatrix P)
    {s : Fin T} {h : Fin T → ℝ} (hh_nn : ∀ u : Fin T, 0 ≤ h u)
    (hh_eq : h ᵥ* (1 - transientBlock P) = Pi.single s 1) (δ : ℝ) :
    IsStationaryMeasure (ergodicResetTwoMatrix P s δ) (ergodicResetTwoStationary P h δ) := by
  have habs_prob := isProbDist_absorbProbVec hP hh_nn hh_eq
  have hsub : h ᵥ* (1 - transientBlock P) = h - h ᵥ* transientBlock P := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one]
  rw [isStationaryMeasure_iff]; ext y; simp only [Matrix.vecMul, dotProduct]
  rw [Fintype.sum_sum_type]
  cases y with
  | inl v =>
    simp only [ergodicResetTwoStationary_inl, ergodicResetTwoStationary_inr,
      ergodicResetAbsorbProb_apply, ergodicResetTwoMatrix_inl, ergodicResetTwoMatrix_inr,
      Sum.inl.injEq, reduceCtorEq, ite_false]
    have hv_eq := congrFun (hsub.symm.trans hh_eq) v
    simp only [Pi.sub_apply, Matrix.vecMul, dotProduct, transientBlock_apply,
      Pi.single_apply] at hv_eq
    have h1 : ∑ u : Fin T, (δ * h u / (1 + δ * expectedAbsorbTime h)) * P (Sum.inl u) (Sum.inl v) =
        (δ / (1 + δ * expectedAbsorbTime h)) * ∑ u : Fin T, h u * P (Sum.inl u) (Sum.inl v) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ by ring
    have h2 : ∑ i : Fin 2,
          (absorbProbVec P h i / (1 + δ * expectedAbsorbTime h)) * (if v = s then δ else 0) =
        (δ / (1 + δ * expectedAbsorbTime h)) * (if v = s then 1 else 0) := by
      rw [← Finset.sum_mul, ← Finset.sum_div, habs_prob.sum_eq_one]; split_ifs <;> ring
    rw [h1, h2, ← mul_add, show (∑ u : Fin T, h u * P (Sum.inl u) (Sum.inl v)) +
      (if v = s then 1 else 0) = h v by linarith]; ring
  | inr j =>
    simp only [ergodicResetTwoStationary_inl, ergodicResetTwoStationary_inr,
      ergodicResetAbsorbProb_apply, ergodicResetTwoMatrix_inl, ergodicResetTwoMatrix_inr,
      reduceCtorEq, ite_false, Sum.inr.injEq]
    have h1 : ∑ u : Fin T, (δ * h u / (1 + δ * expectedAbsorbTime h)) * P (Sum.inl u) (Sum.inr j) =
        (δ / (1 + δ * expectedAbsorbTime h)) * absorbProbVec P h j := by
      rw [absorbProbVec_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ by ring
    have h2 : ∑ i : Fin 2,
          (absorbProbVec P h i / (1 + δ * expectedAbsorbTime h)) * (if j = i then 1 - δ else 0) =
        ((1 - δ) / (1 + δ * expectedAbsorbTime h)) * absorbProbVec P h j := by
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)]; simp only [ite_true]; ring
    rw [h1, h2]; ring

/-- **Two-Absorbing-State Ergodic Reset Perturbation Lemma (Lemma 6, `\label{lem:make_ergodic}`)**:
for any row-stochastic Markov chain $P$ on $\mathrm{Fin}\,T \oplus \mathrm{Fin}\,2$ whose transient
visit-count vector $h \ge 0$ satisfies $h^\top (I - Q) = e_s^\top$ with expected absorption time
$\tau_s = \sum_u h_u \le T_{\mathrm{hit}}$ ($T_{\mathrm{hit}} > 0$) and reset probability
$\delta = \frac{1}{M T_{\mathrm{hit}}} \le 1$ ($M > 0$), the perturbed chain
`ergodicResetTwoMatrix P s δ` is row-stochastic with stationary probability distribution
`ergodicResetTwoStationary P h δ`, and for every absorbing state $i \in \mathrm{Fin}\,2$:
$|\pi(\mathrm{inr}\,i) - p_\infty(i)| \le \frac{1}{M + 1} p_\infty(i) \le
\frac{1}{M + 1}\max(p_\infty(0), p_\infty(1)) \le \frac{1}{M + 1}$. -/
theorem lem_make_ergodic {T : ℕ} {P : Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ}
    (hP : IsStochasticMatrix P) {s : Fin T} {h : Fin T → ℝ} (hh_nn : ∀ u : Fin T, 0 ≤ h u)
    (hh_eq : h ᵥ* (1 - transientBlock P) = Pi.single s 1) {T_hit M δ : ℝ}
    (hτ : expectedAbsorbTime h ≤ T_hit) (hT : 0 < T_hit) (hM : 0 < M) (hδ1 : δ ≤ 1)
    (hδ : δ = 1 / (M * T_hit)) (i : Fin 2) :
    IsStochasticMatrix (ergodicResetTwoMatrix P s δ) ∧
      IsProbDist (ergodicResetTwoStationary P h δ) ∧
      IsStationaryMeasure (ergodicResetTwoMatrix P s δ) (ergodicResetTwoStationary P h δ) ∧
      |ergodicResetTwoStationary P h δ (Sum.inr i) - absorbProbVec P h i| ≤
        (1 / (M + 1)) * absorbProbVec P h i ∧
      |ergodicResetTwoStationary P h δ (Sum.inr i) - absorbProbVec P h i| ≤
        (1 / (M + 1)) * max (absorbProbVec P h 0) (absorbProbVec P h 1) ∧
      |ergodicResetTwoStationary P h δ (Sum.inr i) - absorbProbVec P h i| ≤ 1 / (M + 1) := by
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have habs_prob := isProbDist_absorbProbVec hP hh_nn hh_eq
  have hbd := abs_ergodicResetAbsorbProb_sub_le habs_prob (expectedAbsorbTime_nonneg hh_nn)
    hτ hT hM hδ i
  exact ⟨isStochasticMatrix_ergodicResetTwoMatrix hP s hδ0 hδ1,
    isProbDist_ergodicResetTwoStationary hP hh_nn hh_eq hδ0,
    isStationaryMeasure_ergodicResetTwoStationary hP hh_nn hh_eq δ, hbd.1, hbd.2.1, hbd.2.2⟩

/-! ### 2. Abstract recurrent-class stationary perturbation equations and norm bounds -/

/-- The recurrent-class stationary perturbation vector
$e_j = \frac{1}{\pi(\mathcal{R}_k)}\mathrm{inflow}_j - \delta(\tilde{\pi} \mathbin{{}_v*} P)_j$. -/
noncomputable def recurrentPerturbationVec {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (π_tilde inflow : Fin m → ℝ) (π_Rk δ : ℝ) : Fin m → ℝ :=
  fun j ↦ (1 / π_Rk) * inflow j - δ * (π_tilde ᵥ* P) j
/-- Unfolding formula for `recurrentPerturbationVec`. -/
theorem recurrentPerturbationVec_def {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (π_tilde inflow : Fin m → ℝ) (π_Rk δ : ℝ) :
    recurrentPerturbationVec P π_tilde inflow π_Rk δ =
      fun j ↦ (1 / π_Rk) * inflow j - δ * (π_tilde ᵥ* P) j := by rfl
/-- Pointwise evaluation of `recurrentPerturbationVec`. -/
@[simp, grind =]
theorem recurrentPerturbationVec_apply {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (π_tilde inflow : Fin m → ℝ) (π_Rk δ : ℝ) (j : Fin m) :
    recurrentPerturbationVec P π_tilde inflow π_Rk δ j =
      (1 / π_Rk) * inflow j - δ * (π_tilde ᵥ* P) j := by rfl

/-- Matrix-vector perturbation equations $\tilde{\pi} = \tilde{\pi}\mathbf{P} + \mathbf{e}$ and
$(\tilde{\pi} - \pi^\infty)(\mathbf{I} - \mathbf{P}) = \mathbf{e}$ on a recurrent class. -/
theorem sub_vecMul_one_sub_eq_perturbation {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    {π_tilde π_inf inflow : Fin m → ℝ} {π_Rk δ : ℝ} (hstat_inf : IsStationaryMeasure P π_inf)
    (hstat_tilde : ∀ j : Fin m,
      π_tilde j = (1 - δ) * (π_tilde ᵥ* P) j + (1 / π_Rk) * inflow j) :
    π_tilde = π_tilde ᵥ* P + recurrentPerturbationVec P π_tilde inflow π_Rk δ ∧
      (π_tilde - π_inf) ᵥ* (1 - P) = recurrentPerturbationVec P π_tilde inflow π_Rk δ := by
  have h1 : π_tilde = π_tilde ᵥ* P + recurrentPerturbationVec P π_tilde inflow π_Rk δ := by
    ext j; rw [Pi.add_apply, recurrentPerturbationVec_apply, hstat_tilde j]; ring
  refine ⟨h1, ?_⟩
  rw [Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.sub_vecMul,
    (isStationaryMeasure_iff P π_inf).mp hstat_inf]
  ext j; have h1j := congrFun h1 j; simp only [Pi.sub_apply, Pi.add_apply] at h1j ⊢; linarith

/-- Application of Lemma 8 (`stationary_cut_flow_eq`) to bound the total stationary inflow from the
transient states $T$ into a recurrent class $R_k \subseteq T^c$ by $\delta$. -/
theorem sum_inflow_le_delta_of_cut_flow {𝒮 : Type*} [Fintype 𝒮] [DecidableEq 𝒮]
    {P : Matrix 𝒮 𝒮 ℝ} (hP : IsStochasticMatrix P) {π : 𝒮 → ℝ}
    (hprob : IsProbDist π) (hstat : IsStationaryMeasure P π)
    (T R_k : Finset 𝒮) (hR : R_k ⊆ Tᶜ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hreset : ∀ i ∈ Tᶜ, ∑ j ∈ T, P i j ≤ δ) :
    ∑ j ∈ R_k, ∑ i ∈ T, π i * P i j ≤ δ := by
  calc ∑ j ∈ R_k, ∑ i ∈ T, π i * P i j
      ≤ ∑ j ∈ Tᶜ, ∑ i ∈ T, π i * P i j :=
        Finset.sum_le_sum_of_subset_of_nonneg hR fun j _ _ ↦
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (hprob.nonneg i) (hP.nonneg i j)
    _ = ∑ i ∈ T, ∑ j ∈ Tᶜ, π i * P i j := Finset.sum_comm
    _ = ∑ i ∈ Tᶜ, ∑ j ∈ T, π i * P i j := stationary_cut_flow_eq hP hstat T
    _ = ∑ i ∈ Tᶜ, π i * ∑ j ∈ T, P i j :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
    _ ≤ ∑ i ∈ Tᶜ, π i * δ :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hreset i hi) (hprob.nonneg i)
    _ = (∑ i ∈ Tᶜ, π i) * δ := (Finset.sum_mul ..).symm
    _ ≤ 1 * δ := mul_le_mul_of_nonneg_right
        ((Finset.sum_le_univ_sum_of_nonneg hprob.nonneg).trans_eq hprob.sum_eq_one) hδ
    _ = δ := one_mul δ

/-- Coordinatewise bound $|e_j| \le \delta (1 + 1 / \pi(\mathcal{R}_k))$ on the recurrent-class
perturbation vector. -/
theorem abs_perturbation_le_delta_mul {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : IsStochasticMatrix P) {π_tilde inflow : Fin m → ℝ} (hπ_tilde : IsProbDist π_tilde)
    {π_Rk δ : ℝ} (hinflow_nn : ∀ j : Fin m, 0 ≤ inflow j)
    (hinflow_sum : ∑ j : Fin m, inflow j ≤ δ) (hπ_Rk : 0 < π_Rk) (hδ : 0 ≤ δ) (j : Fin m) :
    |recurrentPerturbationVec P π_tilde inflow π_Rk δ j| ≤ δ * (1 + 1 / π_Rk) := by
  rw [recurrentPerturbationVec_apply]
  have hvec_nn : ∀ j' : Fin m, 0 ≤ (π_tilde ᵥ* P) j' := fun j' ↦ by
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hπ_tilde.nonneg i) (hP.nonneg i j')
  have hvec_le : (π_tilde ᵥ* P) j ≤ 1 := by
    calc (π_tilde ᵥ* P) j ≤ ∑ j' : Fin m, (π_tilde ᵥ* P) j' :=
        Finset.single_le_sum (fun j' _ ↦ hvec_nn j') (Finset.mem_univ j)
      _ = ∑ i : Fin m, π_tilde i * ∑ j' : Fin m, P i j' := by
        simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ i : Fin m, π_tilde i := Finset.sum_congr rfl fun i _ ↦ by rw [hP.row_sum i, mul_one]
      _ = 1 := hπ_tilde.sum_eq_one
  have hinflow_le : inflow j ≤ δ :=
    (Finset.single_le_sum (fun j' _ ↦ hinflow_nn j') (Finset.mem_univ j)).trans hinflow_sum
  have h1_nn : 0 ≤ (1 / π_Rk) * inflow j := mul_nonneg (by positivity) (hinflow_nn j)
  have h1_le : (1 / π_Rk) * inflow j ≤ δ * (1 / π_Rk) := by
    rw [mul_comm δ]; exact mul_le_mul_of_nonneg_left hinflow_le (by positivity)
  have h2_nn : 0 ≤ δ * (π_tilde ᵥ* P) j := mul_nonneg hδ (hvec_nn j)
  have h2_le : δ * (π_tilde ᵥ* P) j ≤ δ := by simpa using mul_le_mul_of_nonneg_left hvec_le hδ
  have hδ_div_nn : 0 ≤ δ * (1 / π_Rk) := mul_nonneg hδ (by positivity)
  rw [abs_le]; constructor <;> linarith

/-- Euclidean $\ell^2$ norm bound $\|\mathbf{e}\|_2 \le m \delta (1 + 1 / \pi(\mathcal{R}_k))$ on
the recurrent-class perturbation vector. -/
theorem l2Norm_perturbation_le {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : IsStochasticMatrix P) {π_tilde inflow : Fin m → ℝ} (hπ_tilde : IsProbDist π_tilde)
    {π_Rk δ : ℝ} (hinflow_nn : ∀ j : Fin m, 0 ≤ inflow j)
    (hinflow_sum : ∑ j : Fin m, inflow j ≤ δ) (hπ_Rk : 0 < π_Rk) (hδ : 0 ≤ δ) :
    Real.sqrt (∑ j : Fin m, (recurrentPerturbationVec P π_tilde inflow π_Rk δ j) ^ 2) ≤
      (m : ℝ) * δ * (1 + 1 / π_Rk) := by
  set B : ℝ := δ * (1 + 1 / π_Rk)
  have hB_nn : 0 ≤ B := mul_nonneg hδ (by positivity)
  have hmB_nn : 0 ≤ (m : ℝ) * B := mul_nonneg (Nat.cast_nonneg m) hB_nn
  rw [mul_assoc]; refine Real.sqrt_le_iff.mpr ⟨hmB_nn, ?_⟩
  have hsum : ∑ j : Fin m, (recurrentPerturbationVec P π_tilde inflow π_Rk δ j) ^ 2 ≤
      (m : ℝ) * B ^ 2 := by
    calc ∑ j : Fin m, (recurrentPerturbationVec P π_tilde inflow π_Rk δ j) ^ 2
        ≤ ∑ _j : Fin m, B ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs]; exact sq_le_sq.mpr (by
            rw [abs_abs, abs_of_nonneg hB_nn]
            exact abs_perturbation_le_delta_mul hP hπ_tilde hinflow_nn hinflow_sum hπ_Rk hδ j)
      _ = (m : ℝ) * B ^ 2 := by simp [nsmul_eq_mul]
  have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero m
  calc ∑ j : Fin m, (recurrentPerturbationVec P π_tilde inflow π_Rk δ j) ^ 2
      ≤ (m : ℝ) * B ^ 2 := hsum
    _ ≤ (m : ℝ) ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_right hm_sq (sq_nonneg B)
    _ = ((m : ℝ) * B) ^ 2 := (mul_pow (m : ℝ) B 2).symm

/-! ### 3. Pointwise total-variation bound and submultiplicativity for primitive chains -/

/-- Pointwise coordinate bound $|\mu(i) - \nu(i)| \le d_{\mathrm{TV}}(\mu, \nu)$ whenever
$\sum_x \mu(x) = \sum_x \nu(x)$. -/
theorem abs_sub_le_tvDistVec {S : Type*} [Fintype S] {μ ν : S → ℝ}
    (heq : ∑ x : S, μ x = ∑ x : S, ν x) (i : S) :
    |μ i - ν i| ≤ tvDistVec μ ν := by
  classical
  simpa using abs_sum_sub_le_tvDistVec heq {i}

private lemma max_sub_zero_identities (a b : ℝ) :
    max (a - b) 0 - max (b - a) 0 = a - b ∧
      max (a - b) 0 + max (b - a) 0 = |a - b| := by
  rcases le_total b a with h | h
  · have h1 : 0 ≤ a - b := sub_nonneg.mpr h
    have h2 : b - a ≤ 0 := sub_nonpos.mpr h
    rw [max_eq_left h1, max_eq_right h2, abs_of_nonneg h1]; constructor <;> ring
  · have h1 : a - b ≤ 0 := sub_nonpos.mpr h
    have h2 : 0 ≤ b - a := sub_nonneg.mpr h
    rw [max_eq_right h1, max_eq_left h2, abs_of_nonpos h1]; constructor <;> ring

/-- **Total-variation contraction from mixing to stationarity**: if `tvDistVec (α ᵥ* M) π ≤ c` for
every probability distribution $\alpha$, then for any two probability distributions $\mu, \nu$,
`tvDistVec (μ ᵥ* M) (ν ᵥ* M) ≤ 2 * c * tvDistVec μ ν`. -/
theorem tvDistVec_vecMul_le_two_mul_of_forall_tvDistVec_le {S : Type*} [Fintype S]
    (M : Matrix S S ℝ) (π : S → ℝ) {c : ℝ}
    (hmix : ∀ α : S → ℝ, IsProbDist α → tvDistVec (α ᵥ* M) π ≤ c)
    {μ ν : S → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    tvDistVec (μ ᵥ* M) (ν ᵥ* M) ≤ 2 * c * tvDistVec μ ν := by
  set d := tvDistVec μ ν
  rcases eq_or_lt_of_le (show 0 ≤ d from tvDistVec_nonneg μ ν) with hd0 | hd_pos
  · have heq : μ = ν := tvDistVec_eq_zero_iff.mp hd0.symm
    rw [← hd0, heq, tvDistVec_self, mul_zero]
  · let α : S → ℝ := fun j ↦ max (μ j - ν j) 0 / d
    let β : S → ℝ := fun j ↦ max (ν j - μ j) 0 / d
    have hdiff_sum : (∑ j : S, max (μ j - ν j) 0) - ∑ j : S, max (ν j - μ j) 0 = 0 := by
      rw [← Finset.sum_sub_distrib,
        Finset.sum_congr rfl fun j _ ↦ (max_sub_zero_identities (μ j) (ν j)).1,
        Finset.sum_sub_distrib, hμ.sum_eq_one, hν.sum_eq_one, sub_self]
    have hadd_sum : (∑ j : S, max (μ j - ν j) 0) + ∑ j : S, max (ν j - μ j) 0 = 2 * d := by
      rw [← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun j _ ↦ (max_sub_zero_identities (μ j) (ν j)).2]
      dsimp [d]; rw [tvDistVec_apply]; ring
    have hα_prob : IsProbDist α := by
      rw [isProbDist_iff]; refine ⟨fun j ↦ div_nonneg (le_max_right _ _) hd_pos.le, ?_⟩
      dsimp [α]; rw [← Finset.sum_div, show ∑ j : S, max (μ j - ν j) 0 = d by linarith,
        div_self hd_pos.ne']
    have hβ_prob : IsProbDist β := by
      rw [isProbDist_iff]; refine ⟨fun j ↦ div_nonneg (le_max_right _ _) hd_pos.le, ?_⟩
      dsimp [β]; rw [← Finset.sum_div, show ∑ j : S, max (ν j - μ j) 0 = d by linarith,
        div_self hd_pos.ne']
    have hdecomp : ∀ j : S, μ j - ν j = d * (α j - β j) := fun j ↦ by
      dsimp [α, β]
      rw [← sub_div, (max_sub_zero_identities (μ j) (ν j)).1, mul_div_cancel₀ _ hd_pos.ne']
    have hscale : tvDistVec (μ ᵥ* M) (ν ᵥ* M) = d * tvDistVec (α ᵥ* M) (β ᵥ* M) := by
      simp only [tvDistVec_apply]
      have hcoord : ∀ l : S, |(μ ᵥ* M) l - (ν ᵥ* M) l| = d * |(α ᵥ* M) l - (β ᵥ* M) l| := fun l ↦ by
        have hl : (μ ᵥ* M) l - (ν ᵥ* M) l = d * ((α ᵥ* M) l - (β ᵥ* M) l) := by
          simp only [Matrix.vecMul, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
          simp_rw [hdecomp, mul_assoc]; exact (Finset.mul_sum ..).symm
        rw [hl, abs_mul, abs_of_pos hd_pos]
      simp_rw [hcoord, ← Finset.mul_sum]; ring
    have htri : tvDistVec (α ᵥ* M) (β ᵥ* M) ≤ 2 * c := by
      calc tvDistVec (α ᵥ* M) (β ᵥ* M)
          ≤ tvDistVec (α ᵥ* M) π + tvDistVec π (β ᵥ* M) := tvDistVec_triangle _ π _
        _ = tvDistVec (α ᵥ* M) π + tvDistVec (β ᵥ* M) π := by rw [tvDistVec_comm π]
        _ ≤ c + c := add_le_add (hmix α hα_prob) (hmix β hβ_prob)
        _ = 2 * c := by ring
    rw [hscale, mul_comm (2 * c) d]
    exact mul_le_mul_of_nonneg_left htri hd_pos.le

/-- Multi-block geometric TV contraction for a primitive row-stochastic matrix $P$ at block length
$T_1 = \max(P.\mathrm{mixingTime}(\pi, 1/4), 1)$. -/
theorem tvDistVec_vecMul_pow_add_le_of_isPrimitive {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    {π : S → ℝ} (hπ_stat : IsStationaryMeasure P π) (hπ_prob : IsProbDist π)
    {μ ν : S → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) (q r : ℕ) :
    let T₁ := max (P.mixingTime π (1 / 4)) 1
    tvDistVec (μ ᵥ* P ^ (q * T₁ + r)) (ν ᵥ* P ^ (q * T₁ + r)) ≤ (1 / 2 : ℝ) ^ q := by
  intro T₁
  have hmax_le : P.maxTvDist π T₁ ≤ 1 / 4 :=
    (Matrix.maxTvDist_antitone hP hπ_stat (le_max_left _ 1)).trans
      (IsPrimitive.maxTvDist_mixingTime_le hP hPrim hπ_stat hπ_prob (by norm_num))
  have hstep : ∀ {μ' ν' : S → ℝ}, IsProbDist μ' → IsProbDist ν' →
      tvDistVec (μ' ᵥ* P ^ T₁) (ν' ᵥ* P ^ T₁) ≤ (1 / 2 : ℝ) * tvDistVec μ' ν' := by
    intro μ' ν' hμ' hν'
    have h := tvDistVec_vecMul_le_two_mul_of_forall_tvDistVec_le (P ^ T₁) π
      (fun α hα ↦ (Matrix.tvDistVec_vecMul_pow_le_maxTvDist P π T₁ hα).trans hmax_le) hμ' hν'
    linarith
  have hq : tvDistVec (μ ᵥ* P ^ (q * T₁)) (ν ᵥ* P ^ (q * T₁)) ≤
      (1 / 2 : ℝ) ^ q * tvDistVec μ ν := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, pow_add, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, pow_succ']
      exact (hstep ((hP.pow (q * T₁)).vecMul_isProbDist hμ)
        ((hP.pow (q * T₁)).vecMul_isProbDist hν)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih (by norm_num))
  have hq1 : tvDistVec (μ ᵥ* P ^ (q * T₁)) (ν ᵥ* P ^ (q * T₁)) ≤ (1 / 2 : ℝ) ^ q :=
    hq.trans (mul_le_of_le_one_right (by positivity) (tvDistVec_le_one hμ hν))
  rw [pow_add, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  exact ((hP.pow r).tvDistVec_vecMul_le _ _).trans hq1

/-! ### 4. Multi-class reducible state space, submatrices, and $\delta$-reset chain -/

/-- State space $\mathrm{Fin}\,T \oplus \bigoplus_{k \in \mathrm{Fin}\,K} \mathrm{Fin}\,(m_k)$ of a
reducible Markov chain with $T$ transient states and $K$ recurrent classes of sizes $m_k$. -/
abbrev ReducibleState (T K : ℕ) (m : Fin K → ℕ) : Type := Fin T ⊕ (Σ k : Fin K, Fin (m k))

/-- A transition matrix $P$ on `ReducibleState T K m` has closed recurrent classes if no state in
class $k$ has positive transition probability to any state outside class $k$. -/
def IsClosedRecurrentClasses {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ) : Prop :=
  ∀ (k : Fin K) (i : Fin (m k)) (y : ReducibleState T K m),
    (∀ j : Fin (m k), y ≠ Sum.inr ⟨k, j⟩) → P (Sum.inr ⟨k, i⟩) y = 0
/-- Unfolding formula for `IsClosedRecurrentClasses`. -/
theorem isClosedRecurrentClasses_def {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ) :
    IsClosedRecurrentClasses P =
      ∀ (k : Fin K) (i : Fin (m k)) (y : ReducibleState T K m),
        (∀ j : Fin (m k), y ≠ Sum.inr ⟨k, j⟩) → P (Sum.inr ⟨k, i⟩) y = 0 := by rfl
/-- Characterization of `IsClosedRecurrentClasses`. -/
@[simp, grind =]
theorem isClosedRecurrentClasses_iff {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ) :
    IsClosedRecurrentClasses P ↔
      ∀ (k : Fin K) (i : Fin (m k)) (y : ReducibleState T K m),
        (∀ j : Fin (m k), y ≠ Sum.inr ⟨k, j⟩) → P (Sum.inr ⟨k, i⟩) y = 0 := by rfl

/-- The $T \times T$ transient-to-transient transition submatrix
$Q_{u, v} = P(\mathrm{inl}\,u, \mathrm{inl}\,v)$ of $P$ on `ReducibleState T K m`. -/
def transientSubmatrix {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ) :
    Matrix (Fin T) (Fin T) ℝ := fun u v ↦ P (Sum.inl u) (Sum.inl v)
/-- Unfolding formula for `transientSubmatrix`. -/
theorem transientSubmatrix_def {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ) :
    transientSubmatrix P = fun u v ↦ P (Sum.inl u) (Sum.inl v) := by rfl
/-- Entry evaluation of `transientSubmatrix`. -/
@[simp, grind =]
theorem transientSubmatrix_apply {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ) (u v : Fin T) :
    transientSubmatrix P u v = P (Sum.inl u) (Sum.inl v) := by rfl

/-- The $m_k \times m_k$ transition submatrix of recurrent class $k$. -/
def recurrentClassMatrix {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ) (k : Fin K) :
    Matrix (Fin (m k)) (Fin (m k)) ℝ := fun i j ↦ P (Sum.inr ⟨k, i⟩) (Sum.inr ⟨k, j⟩)
/-- Unfolding formula for `recurrentClassMatrix`. -/
theorem recurrentClassMatrix_def {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ) (k : Fin K) :
    recurrentClassMatrix P k = fun i j ↦ P (Sum.inr ⟨k, i⟩) (Sum.inr ⟨k, j⟩) := by rfl
/-- Entry evaluation of `recurrentClassMatrix`. -/
@[simp, grind =]
theorem recurrentClassMatrix_apply {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ) (k : Fin K) (i j : Fin (m k)) :
    recurrentClassMatrix P k i j = P (Sum.inr ⟨k, i⟩) (Sum.inr ⟨k, j⟩) := by rfl

/-- When $P$ is row-stochastic and has closed recurrent classes, each class submatrix
`recurrentClassMatrix P k` is row-stochastic. -/
theorem isStochasticMatrix_recurrentClassMatrix {T K : ℕ} {m : Fin K → ℕ}
    {P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ}
    (hP : IsStochasticMatrix P) (hclosed : IsClosedRecurrentClasses P) (k : Fin K) :
    IsStochasticMatrix (recurrentClassMatrix P k) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [recurrentClassMatrix_apply]; exact hP.nonneg _ _
  have h1 := hP.row_sum (Sum.inr ⟨k, i⟩)
  rw [Fintype.sum_sum_type, Fintype.sum_sigma] at h1
  have htrans : ∑ u : Fin T, P (Sum.inr ⟨k, i⟩) (Sum.inl u) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ isClosedRecurrentClasses_iff _ |>.mp hclosed k i _
      fun _ ↦ Sum.inl_ne_inr
  have hother : ∑ k' : Fin K, ∑ j : Fin (m k'), P (Sum.inr ⟨k, i⟩) (Sum.inr ⟨k', j⟩) =
      ∑ j : Fin (m k), P (Sum.inr ⟨k, i⟩) (Sum.inr ⟨k, j⟩) := by
    refine Finset.sum_eq_single k (fun k' _ hk' ↦ ?_) (fun hk ↦ (hk (Finset.mem_univ k)).elim)
    exact Finset.sum_eq_zero fun j _ ↦ isClosedRecurrentClasses_iff _ |>.mp hclosed k i _
      fun _ hEq ↦ hk' (Sigma.mk.inj_iff.mp (Sum.inr.inj hEq)).1
  simp only [recurrentClassMatrix_apply]; linarith

/-- The $\delta$-reset perturbed transition matrix on `ReducibleState T K m` scaling recurrent
transitions by $1 - \delta$ and redirecting to $\mathrm{inl}\,s$ with probability $\delta$. -/
def reducibleResetMatrix {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ)
    (s : Fin T) (δ : ℝ) : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ :=
  fun x y ↦ match x with
    | Sum.inl u => P (Sum.inl u) y
    | Sum.inr p => (1 - δ) * P (Sum.inr p) y + if y = Sum.inl s then δ else 0
/-- Unfolding formula for `reducibleResetMatrix`. -/
theorem reducibleResetMatrix_def {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ) (s : Fin T) (δ : ℝ) :
    reducibleResetMatrix P s δ = fun x y ↦ match x with
      | Sum.inl u => P (Sum.inl u) y
      | Sum.inr p => (1 - δ) * P (Sum.inr p) y + if y = Sum.inl s then δ else 0 := by rfl
/-- Evaluation of `reducibleResetMatrix` on transient row $\mathrm{inl}\,u$. -/
@[simp, grind =]
theorem reducibleResetMatrix_inl {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ)
    (s : Fin T) (δ : ℝ) (u : Fin T) (y : ReducibleState T K m) :
    reducibleResetMatrix P s δ (Sum.inl u) y = P (Sum.inl u) y := by rfl
/-- Evaluation of `reducibleResetMatrix` on recurrent row $\mathrm{inr}\,p$. -/
@[simp, grind =]
theorem reducibleResetMatrix_inr {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ)
    (s : Fin T) (δ : ℝ) (p : Σ k : Fin K, Fin (m k)) (y : ReducibleState T K m) :
    reducibleResetMatrix P s δ (Sum.inr p) y =
      (1 - δ) * P (Sum.inr p) y + if y = Sum.inl s then δ else 0 := by rfl

/-- When $P$ is row-stochastic and $\delta \in [0, 1]$, `reducibleResetMatrix P s δ` is
row-stochastic. -/
theorem isStochasticMatrix_reducibleResetMatrix {T K : ℕ} {m : Fin K → ℕ}
    {P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ} (hP : IsStochasticMatrix P)
    (s : Fin T) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsStochasticMatrix (reducibleResetMatrix P s δ) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · cases x with
    | inl u => rw [reducibleResetMatrix_inl]; exact hP.nonneg _ _
    | inr p =>
      rw [reducibleResetMatrix_inr]
      refine add_nonneg (mul_nonneg (by linarith) (hP.nonneg _ _)) ?_
      split_ifs <;> linarith
  · cases x with
    | inl u => simp only [reducibleResetMatrix_inl]; exact hP.row_sum (Sum.inl u)
    | inr p =>
      simp only [reducibleResetMatrix_inr, Finset.sum_add_distrib, ← Finset.mul_sum,
        hP.row_sum (Sum.inr p), mul_one]
      rw [Fintype.sum_sum_type]
      simp [Sum.inl.injEq, reduceCtorEq, Finset.sum_ite_eq']

end Papers.arxiv_2206_09395
