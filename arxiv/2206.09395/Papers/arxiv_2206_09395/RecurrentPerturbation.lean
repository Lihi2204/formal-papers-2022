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

public import Papers.arxiv_2206_09395.ErgodicReduction

/-!
# Multi-Class Reducible Stationary Perturbation and Error Bound (Lemma 7)

This module formalizes the multi-class reducible Markov chain perturbation analysis from Section 5.3
and Appendix B (Lemma 7) of `uniformity.tex` (`arXiv:2206.09395v1`)
under standard Lean axioms: conditional stationary distributions and exact inflow-outflow
conservation, a callback-free proof of Lemma 7 (`lem_new_pi`) from `IsPrimitive` and `mixingTime`,
the transient stationary identity (`reducibleReset_transient_eq_ergodicResetTwoStationary`) from
`IsUnit (1 - transientSubmatrix P)`, the end-to-end reducible error perturbation bound
(`reducible_ergodicErrorProb_le`), and a 5-state non-vacuity witness (`twoClassWitnessMatrix`).

## Main declarations

- `Papers.«arxiv-2206.09395».classStationaryMass`, `Papers.«arxiv-2206.09395».condClassStationary`,
  `Papers.«arxiv-2206.09395».classInflow`,
  `Papers.«arxiv-2206.09395».sum_classInflow_eq_delta_mul_classStationaryMass`,
  `Papers.«arxiv-2206.09395».condClassStationary_sub_stationary_eq_vecMul_deviationMatrix`,
  `Papers.«arxiv-2206.09395».lem_new_pi`.
- `Papers.«arxiv-2206.09395».collapsedClassMatrix`,
  `Papers.«arxiv-2206.09395».reducibleReset_transient_eq_ergodicResetTwoStationary`,
  `Papers.«arxiv-2206.09395».classStationaryMass_eq_ergodicResetTwoStationary`,
  `Papers.«arxiv-2206.09395».ergodicSuccessProb_ge`,
  `Papers.«arxiv-2206.09395».ergodicErrorProb_le`,
  `Papers.«arxiv-2206.09395».reducible_ergodicErrorProb_le`.

## Source correspondence

- `uniformity.tex` (`arXiv:2206.09395v1`), Section 5.3 (lines
  366–389, Lemma 7 `\label{lem:new_pi}`) and Appendix B (lines 426–469, proof of Lemma 7).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2206_09395

/-! ### 1. Class stationary mass, conditional distributions, and inflow conservation -/

/-- Total stationary mass $\pi(\mathcal{R}_k) = \sum_i \pi(\mathrm{inr}\,\langle k, i \rangle)$ of
recurrent class $k$. -/
def classStationaryMass {T K : ℕ} {m : Fin K → ℕ}
    (π : ReducibleState T K m → ℝ) (k : Fin K) : ℝ :=
  ∑ i : Fin (m k), π (Sum.inr ⟨k, i⟩)
/-- Unfolding formula for `classStationaryMass`. -/
theorem classStationaryMass_def {T K : ℕ} {m : Fin K → ℕ}
    (π : ReducibleState T K m → ℝ) (k : Fin K) :
    classStationaryMass π k = ∑ i : Fin (m k), π (Sum.inr ⟨k, i⟩) := by rfl
/-- If $\pi$ is a probability distribution on `ReducibleState T K m`, then
$0 \le \pi(\mathcal{R}_k) \le 1$. -/
theorem classStationaryMass_bounds {T K : ℕ} {m : Fin K → ℕ}
    {π : ReducibleState T K m → ℝ} (hπ : IsProbDist π) (k : Fin K) :
    0 ≤ classStationaryMass π k ∧ classStationaryMass π k ≤ 1 := by
  refine ⟨by rw [classStationaryMass_def]; exact Finset.sum_nonneg fun i _ ↦ hπ.nonneg _, ?_⟩
  have h1 := hπ.sum_eq_one; rw [Fintype.sum_sum_type, Fintype.sum_sigma] at h1
  have htrans : 0 ≤ ∑ u : Fin T, π (Sum.inl u) := Finset.sum_nonneg fun u _ ↦ hπ.nonneg _
  have hle : classStationaryMass π k ≤
      ∑ k' : Fin K, ∑ i : Fin (m k'), π (Sum.inr ⟨k', i⟩) := by
    rw [classStationaryMass_def]
    exact Finset.single_le_sum
      (f := fun k' : Fin K ↦ ∑ i : Fin (m k'), π (Sum.inr ⟨k', i⟩))
      (fun k' _ ↦ Finset.sum_nonneg fun i _ ↦ hπ.nonneg (Sum.inr ⟨k', i⟩)) (Finset.mem_univ k)
  linarith
/-- Any recurrent class $k$ with positive stationary mass $\pi(\mathcal{R}_k) > 0$ is nonempty. -/
theorem nonempty_fin_of_classStationaryMass_pos {T K : ℕ} {m : Fin K → ℕ}
    {π : ReducibleState T K m → ℝ} {k : Fin K} (hRk : 0 < classStationaryMass π k) :
    Nonempty (Fin (m k)) := by
  by_contra h; rw [not_nonempty_iff] at h
  rw [classStationaryMass_def, Finset.univ_eq_empty, Finset.sum_empty] at hRk
  exact lt_irrefl 0 hRk
/-- Each nonempty irreducible recurrent class of a closed-recurrent-class row-stochastic matrix is
a unichain. -/
theorem isUnichain_recurrentClassMatrix {T K : ℕ} {m : Fin K → ℕ}
    {P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ}
    (hP : IsStochasticMatrix P) (hclosed : IsClosedRecurrentClasses P) {k : Fin K}
    [Nonempty (Fin (m k))] (hIrr : (recurrentClassMatrix P k).IsIrreducible) :
    (recurrentClassMatrix P k).IsUnichain :=
  hIrr.isUnichain (isStochasticMatrix_recurrentClassMatrix hP hclosed k)
/-- Each primitive recurrent class with positive stationary mass is a unichain. -/
theorem isUnichain_recurrentClassMatrix_of_pos {T K : ℕ} {m : Fin K → ℕ}
    {P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ}
    (hP : IsStochasticMatrix P) (hclosed : IsClosedRecurrentClasses P)
    {π : ReducibleState T K m → ℝ} {k : Fin K} (hRk : 0 < classStationaryMass π k)
    (hPrim : (recurrentClassMatrix P k).IsPrimitive) :
    (recurrentClassMatrix P k).IsUnichain := by
  have : Nonempty (Fin (m k)) := nonempty_fin_of_classStationaryMass_pos hRk
  exact hPrim.isIrreducible.isUnichain (isStochasticMatrix_recurrentClassMatrix hP hclosed k)
/-- Conditional stationary distribution $\tilde{\pi}^{(k)}_i =
\pi(\mathrm{inr}\,\langle k, i \rangle) / \pi(\mathcal{R}_k)$ on recurrent class $k$. -/
noncomputable def condClassStationary {T K : ℕ} {m : Fin K → ℕ}
    (π : ReducibleState T K m → ℝ) (k : Fin K) (i : Fin (m k)) : ℝ :=
  π (Sum.inr ⟨k, i⟩) / classStationaryMass π k
/-- Unfolding formula for `condClassStationary`. -/
theorem condClassStationary_def {T K : ℕ} {m : Fin K → ℕ}
    (π : ReducibleState T K m → ℝ) (k : Fin K) :
    condClassStationary π k = fun i ↦ π (Sum.inr ⟨k, i⟩) / classStationaryMass π k := by rfl
/-- Coordinate evaluation of `condClassStationary`. -/
@[simp, grind =]
theorem condClassStationary_apply {T K : ℕ} {m : Fin K → ℕ}
    (π : ReducibleState T K m → ℝ) (k : Fin K) (i : Fin (m k)) :
    condClassStationary π k i = π (Sum.inr ⟨k, i⟩) / classStationaryMass π k := by rfl
/-- When $\pi$ is a probability distribution and $\pi(\mathcal{R}_k) > 0$, `condClassStationary π k`
is a probability distribution on $\mathrm{Fin}\,(m_k)$. -/
theorem isProbDist_condClassStationary {T K : ℕ} {m : Fin K → ℕ}
    {π : ReducibleState T K m → ℝ} (hπ : IsProbDist π) {k : Fin K}
    (hRk : 0 < classStationaryMass π k) :
    IsProbDist (condClassStationary π k) := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ by rw [condClassStationary_apply]; exact div_nonneg (hπ.nonneg _) hRk.le, ?_⟩
  simp only [condClassStationary_apply, ← Finset.sum_div, ← classStationaryMass_def,
    div_self hRk.ne']
/-- Stationary inflow vector $\mathrm{inflow}^{(k)}_j = \sum_u \pi(\mathrm{inl}\,u)
P(\mathrm{inl}\,u, \mathrm{inr}\,\langle k, j \rangle)$ into state $j$ of class $k$. -/
def classInflow {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ)
    (π : ReducibleState T K m → ℝ) (k : Fin K) (j : Fin (m k)) : ℝ :=
  ∑ u : Fin T, π (Sum.inl u) * P (Sum.inl u) (Sum.inr ⟨k, j⟩)
/-- Unfolding formula for `classInflow`. -/
theorem classInflow_def {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ)
    (π : ReducibleState T K m → ℝ) (k : Fin K) :
    classInflow P π k = fun j ↦ ∑ u : Fin T, π (Sum.inl u) * P (Sum.inl u) (Sum.inr ⟨k, j⟩) := by
  rfl
/-- Coordinate evaluation of `classInflow`. -/
@[simp, grind =]
theorem classInflow_apply {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ)
    (π : ReducibleState T K m → ℝ) (k : Fin K) (j : Fin (m k)) :
    classInflow P π k j = ∑ u : Fin T, π (Sum.inl u) * P (Sum.inl u) (Sum.inr ⟨k, j⟩) := by rfl
/-- Nonnegativity of `classInflow P π k j` when $P$ is row-stochastic and $\pi$ is a probability
distribution. -/
theorem classInflow_nonneg {T K : ℕ} {m : Fin K → ℕ}
    {P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ} (hP : IsStochasticMatrix P)
    {π : ReducibleState T K m → ℝ} (hπ : IsProbDist π) (k : Fin K) (j : Fin (m k)) :
    0 ≤ classInflow P π k j := by
  rw [classInflow_apply]; exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hπ.nonneg _) (hP.nonneg _ _)
/-- **Recurrent-Class Stationary Balance Equation**: for any stationary measure $\pi$ of
`reducibleResetMatrix P s δ` when $P$ has closed recurrent classes,
$\pi(\mathrm{inr}\,\langle k, j \rangle) = (1 - \delta) \sum_i
\pi(\mathrm{inr}\,\langle k, i \rangle) P^{(k)}_{i, j} + \mathrm{inflow}^{(k)}_j$. -/
theorem stationary_reducibleResetMatrix_inr_eq {T K : ℕ} {m : Fin K → ℕ}
    {P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ}
    (hclosed : IsClosedRecurrentClasses P) {s : Fin T} {δ : ℝ}
    {π : ReducibleState T K m → ℝ}
    (hπ_stat : IsStationaryMeasure (reducibleResetMatrix P s δ) π)
    (k : Fin K) (j : Fin (m k)) :
    π (Sum.inr ⟨k, j⟩) =
      (1 - δ) * (∑ i : Fin (m k), π (Sum.inr ⟨k, i⟩) * recurrentClassMatrix P k i j) +
        classInflow P π k j := by
  have hj := (congrFun ((isStationaryMeasure_iff _ _).mp hπ_stat) (Sum.inr ⟨k, j⟩)).symm
  simp only [Matrix.vecMul, dotProduct] at hj
  rw [Fintype.sum_sum_type, Fintype.sum_sigma] at hj
  simp only [reducibleResetMatrix_inl, reducibleResetMatrix_inr, reduceCtorEq, ite_false,
    add_zero] at hj
  have hrec : ∑ k' : Fin K, ∑ i : Fin (m k'),
        π (Sum.inr ⟨k', i⟩) * ((1 - δ) * P (Sum.inr ⟨k', i⟩) (Sum.inr ⟨k, j⟩)) =
      (1 - δ) * ∑ i : Fin (m k), π (Sum.inr ⟨k, i⟩) * recurrentClassMatrix P k i j := by
    rw [Finset.sum_eq_single k (fun k' _ hk' ↦ ?_) (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [recurrentClassMatrix_apply]; ring
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [isClosedRecurrentClasses_iff _ |>.mp hclosed k' i (Sum.inr ⟨k, j⟩) (fun _ hEq ↦
        hk' (Sigma.mk.inj_iff.mp (Sum.inr.inj hEq)).1.symm), mul_zero, mul_zero]
  rw [hrec, ← classInflow_apply] at hj; linarith
/-- **Exact Inflow-Outflow Conservation on a Recurrent Class**:
$\sum_{j \in \mathrm{Fin}\,(m_k)} \mathrm{inflow}^{(k)}_j = \delta \pi(\mathcal{R}_k)$. -/
theorem sum_classInflow_eq_delta_mul_classStationaryMass {T K : ℕ} {m : Fin K → ℕ}
    {P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ}
    (hP : IsStochasticMatrix P) (hclosed : IsClosedRecurrentClasses P)
    {s : Fin T} {δ : ℝ} {π : ReducibleState T K m → ℝ}
    (hπ_stat : IsStationaryMeasure (reducibleResetMatrix P s δ) π) (k : Fin K) :
    ∑ j : Fin (m k), classInflow P π k j = δ * classStationaryMass π k := by
  have hPk := isStochasticMatrix_recurrentClassMatrix hP hclosed k
  have hsum : ∑ j : Fin (m k), π (Sum.inr ⟨k, j⟩) =
      (1 - δ) * (∑ j : Fin (m k), ∑ i : Fin (m k),
        π (Sum.inr ⟨k, i⟩) * recurrentClassMatrix P k i j) +
      ∑ j : Fin (m k), classInflow P π k j := by
    calc ∑ j : Fin (m k), π (Sum.inr ⟨k, j⟩)
        = ∑ j : Fin (m k), ((1 - δ) * (∑ i : Fin (m k),
            π (Sum.inr ⟨k, i⟩) * recurrentClassMatrix P k i j) + classInflow P π k j) :=
          Finset.sum_congr rfl fun j _ ↦ stationary_reducibleResetMatrix_inr_eq hclosed hπ_stat k j
      _ = (1 - δ) * (∑ j : Fin (m k), ∑ i : Fin (m k),
            π (Sum.inr ⟨k, i⟩) * recurrentClassMatrix P k i j) +
          ∑ j : Fin (m k), classInflow P π k j := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdouble : ∑ j : Fin (m k), ∑ i : Fin (m k),
        π (Sum.inr ⟨k, i⟩) * recurrentClassMatrix P k i j = classStationaryMass π k := by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hPk.row_sum, mul_one, classStationaryMass_def]
  rw [hdouble, ← classStationaryMass_def] at hsum; linarith
/-- **Inflow Upper Bound**: $\sum_j \mathrm{inflow}^{(k)}_j \le \delta$ when $\delta \ge 0$. -/
theorem sum_classInflow_le_delta {T K : ℕ} {m : Fin K → ℕ}
    {P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ}
    (hP : IsStochasticMatrix P) (hclosed : IsClosedRecurrentClasses P)
    {s : Fin T} {δ : ℝ} (hδ0 : 0 ≤ δ) {π : ReducibleState T K m → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure (reducibleResetMatrix P s δ) π)
    (k : Fin K) :
    ∑ j : Fin (m k), classInflow P π k j ≤ δ := by
  rw [sum_classInflow_eq_delta_mul_classStationaryMass hP hclosed hπ_stat k]
  simpa using mul_le_mul_of_nonneg_left (classStationaryMass_bounds hπ_prob k).2 hδ0
/-- On any recurrent class $k$, `condClassStationary π k` satisfies
$(\tilde{\pi}^{(k)} - \pi^{\infty,(k)})(I - P^{(k)}) = \mathbf{e}^{(k)}$. -/
theorem condClassStationary_perturbation_eq {T K : ℕ} {m : Fin K → ℕ}
    {P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ}
    (hclosed : IsClosedRecurrentClasses P) {s : Fin T} {δ : ℝ}
    {π : ReducibleState T K m → ℝ}
    (hπ_stat : IsStationaryMeasure (reducibleResetMatrix P s δ) π) (k : Fin K)
    {π_inf : Fin (m k) → ℝ} (hstat_inf : IsStationaryMeasure (recurrentClassMatrix P k) π_inf) :
    (condClassStationary π k - π_inf) ᵥ* (1 - recurrentClassMatrix P k) =
      recurrentPerturbationVec (recurrentClassMatrix P k) (condClassStationary π k)
        (classInflow P π k) (classStationaryMass π k) δ := by
  refine (sub_vecMul_one_sub_eq_perturbation hstat_inf fun j ↦ ?_).2
  rw [condClassStationary_apply, stationary_reducibleResetMatrix_inr_eq hclosed hπ_stat k j]
  simp only [Matrix.vecMul, dotProduct, condClassStationary_apply]
  have hdiv : ∑ i : Fin (m k),
        (π (Sum.inr ⟨k, i⟩) / classStationaryMass π k) * recurrentClassMatrix P k i j =
      (∑ i : Fin (m k), π (Sum.inr ⟨k, i⟩) * recurrentClassMatrix P k i j) /
        classStationaryMass π k := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ div_mul_eq_mul_div _ _ _
  rw [hdiv]; ring
/-- **Exact Deviation-Matrix Perturbation Identity on a Unichain Recurrent Class**:
$\tilde{\pi}^{(k)} - \pi^{\infty,(k)} = \mathbf{e}^{(k)} D^{(k)}$. -/
theorem condClassStationary_sub_stationary_eq_vecMul_deviationMatrix {T K : ℕ} {m : Fin K → ℕ}
    {P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ}
    (hclosed : IsClosedRecurrentClasses P) {s : Fin T} {δ : ℝ}
    {π : ReducibleState T K m → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure (reducibleResetMatrix P s δ) π)
    {k : Fin K} (hU : (recurrentClassMatrix P k).IsUnichain) (hRk : 0 < classStationaryMass π k) :
    condClassStationary π k - hU.stationary =
      recurrentPerturbationVec (recurrentClassMatrix P k) (condClassStationary π k)
        (classInflow P π k) (classStationaryMass π k) δ ᵥ* hU.deviationMatrix := by
  have hcond_prob := isProbDist_condClassStationary hπ_prob hRk
  have hpert := condClassStationary_perturbation_eq hclosed hπ_stat k
    hU.isStationaryMeasure_stationary
  rw [← hpert, Matrix.vecMul_vecMul, hU.one_sub_mul_deviationMatrix, Matrix.vecMul_sub,
    Matrix.vecMul_one]
  have hzero : (condClassStationary π k - hU.stationary) ᵥ* hU.stationaryMatrix = 0 := by
    ext i; simp only [Matrix.vecMul, dotProduct, IsUnichain.stationaryMatrix_apply, Pi.sub_apply,
      ← Finset.sum_mul, Finset.sum_sub_distrib, hcond_prob.sum_eq_one,
      hU.isProbDist_stationary.sum_eq_one, sub_self, zero_mul, Pi.zero_apply]
  rw [hzero, sub_zero]
/-- Coordinatewise perturbation bound in terms of the column $\ell^1$ sum of `hU.deviationMatrix`
on any unichain recurrent class. -/
theorem abs_condClassStationary_sub_le_mul_sum_deviationMatrix {T K : ℕ} {m : Fin K → ℕ}
    {P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ}
    (hP : IsStochasticMatrix P) (hclosed : IsClosedRecurrentClasses P)
    {s : Fin T} {δ : ℝ} (hδ0 : 0 ≤ δ) {π : ReducibleState T K m → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure (reducibleResetMatrix P s δ) π)
    {k : Fin K} (hU : (recurrentClassMatrix P k).IsUnichain) (hRk : 0 < classStationaryMass π k)
    (i : Fin (m k)) :
    |condClassStationary π k i - hU.stationary i| ≤
      δ * (1 + 1 / classStationaryMass π k) * ∑ j : Fin (m k), |hU.deviationMatrix j i| := by
  have hPk := isStochasticMatrix_recurrentClassMatrix hP hclosed k
  have hcond_prob := isProbDist_condClassStationary hπ_prob hRk
  have hinflow_nn := classInflow_nonneg hP hπ_prob k
  have hinflow_sum := sum_classInflow_le_delta hP hclosed hδ0 hπ_prob hπ_stat k
  have hId := congrFun
    (condClassStationary_sub_stationary_eq_vecMul_deviationMatrix hclosed hπ_prob hπ_stat hU hRk) i
  rw [Pi.sub_apply] at hId
  set e := recurrentPerturbationVec (recurrentClassMatrix P k) (condClassStationary π k)
    (classInflow P π k) (classStationaryMass π k) δ
  set B : ℝ := δ * (1 + 1 / classStationaryMass π k)
  have he_le : ∀ j : Fin (m k), |e j| ≤ B :=
    abs_perturbation_le_delta_mul hPk hcond_prob hinflow_nn hinflow_sum hRk hδ0
  calc |condClassStationary π k i - hU.stationary i|
      = |∑ j : Fin (m k), e j * hU.deviationMatrix j i| := by rw [hId]; rfl
    _ ≤ ∑ j : Fin (m k), |e j * hU.deviationMatrix j i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (m k), |e j| * |hU.deviationMatrix j i| :=
        Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin (m k), B * |hU.deviationMatrix j i| :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (he_le j) (abs_nonneg _)
    _ = B * ∑ j : Fin (m k), |hU.deviationMatrix j i| := (Finset.mul_sum ..).symm

/-! ### 2. Callback-free proof of Lemma 7 (`\label{lem:new_pi}`) -/

private lemma sum_geom_half_le_two (Q : ℕ) :
    ∑ q ∈ Finset.range Q, (1 / 2 : ℝ) ^ q ≤ 2 := by
  have hid : ∑ q ∈ Finset.range Q, (1 / 2 : ℝ) ^ q = 2 - 2 * (1 / 2 : ℝ) ^ Q := by
    induction Q with
    | zero => simp
    | succ Q ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hid]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Q by positivity]

/-- **Conditional Stationary Distribution Perturbation Lemma (Lemma 7, `\label{lem:new_pi}`)**:
for any row-stochastic matrix $P$ on `ReducibleState T K m` with closed recurrent classes, any
stationary probability distribution $\pi$ of `reducibleResetMatrix P s δ` with
$\pi(\mathcal{R}_k) > 0$, and any primitive recurrent class
`hPrim : (recurrentClassMatrix P k).IsPrimitive` whose mixing time at threshold $1 / 4$ satisfies
$T_{\mathrm{mix}}^{(k)}(1/4) + 1 \le T_{\mathrm{hit}}$ ($T_{\mathrm{hit}} > 0$) with
$\delta = \frac{1}{M T_{\mathrm{hit}}}$ ($M > 0$), for every state $i \in \mathrm{Fin}\,(m_k)$:
1. $|\tilde{\pi}^{(k)}_i - \pi^{\infty,(k)}_i| \le \frac{2}{M}$,
2. $|\tilde{\pi}^{(k)}_i - \pi^{\infty,(k)}_i| \le
   \frac{m_k}{M}\left(1 + \frac{1}{\pi(\mathcal{R}_k)}\right)$, and
3. $\tilde{\pi}^{(k)}_i \ge \pi^{\infty,(k)}_i -
   \frac{m_k}{M}\left(1 + \frac{1}{\pi(\mathcal{R}_k)}\right)$. -/
theorem lem_new_pi {T K : ℕ} {m : Fin K → ℕ}
    {P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ}
    (hP : IsStochasticMatrix P) (hclosed : IsClosedRecurrentClasses P)
    {s : Fin T} {δ T_hit M : ℝ} {π : ReducibleState T K m → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure (reducibleResetMatrix P s δ) π)
    {k : Fin K} (hPrim : (recurrentClassMatrix P k).IsPrimitive)
    (hRk : 0 < classStationaryMass π k) (i : Fin (m k))
    (hhit :
      (((recurrentClassMatrix P k).mixingTime
        (isUnichain_recurrentClassMatrix_of_pos hP hclosed hRk hPrim).stationary
        (1 / 4) : ℕ) : ℝ) + 1 ≤ T_hit)
    (hThit : 0 < T_hit) (hM : 0 < M) (hδ : δ = 1 / (M * T_hit)) :
    let hU := isUnichain_recurrentClassMatrix_of_pos hP hclosed hRk hPrim
    |condClassStationary π k i - hU.stationary i| ≤ 2 / M ∧
      |condClassStationary π k i - hU.stationary i| ≤
        ((m k : ℝ) / M) * (1 + 1 / classStationaryMass π k) ∧
      hU.stationary i - ((m k : ℝ) / M) * (1 + 1 / classStationaryMass π k) ≤
        condClassStationary π k i := by
  set P_k := recurrentClassMatrix P k
  set hU := isUnichain_recurrentClassMatrix_of_pos hP hclosed hRk hPrim
  set π_inf := hU.stationary
  set R_k := classStationaryMass π k
  have hPk : IsStochasticMatrix P_k := isStochasticMatrix_recurrentClassMatrix hP hclosed k
  have hδ_pos : 0 < δ := by rw [hδ]; positivity
  have hδRk_pos : 0 < δ * R_k := mul_pos hδ_pos hRk
  have hcond_prob := isProbDist_condClassStationary hπ_prob hRk
  let μ_in : Fin (m k) → ℝ := fun j ↦ classInflow P π k j / (δ * R_k)
  let ν_out : Fin (m k) → ℝ := condClassStationary π k ᵥ* P_k
  have hμ_in_prob : IsProbDist μ_in := by
    rw [isProbDist_iff]
    refine ⟨fun j ↦ div_nonneg (classInflow_nonneg hP hπ_prob k j) hδRk_pos.le, ?_⟩
    dsimp [μ_in]
    rw [← Finset.sum_div, sum_classInflow_eq_delta_mul_classStationaryMass hP hclosed hπ_stat k,
      div_self hδRk_pos.ne']
  have hν_out_prob : IsProbDist ν_out := hPk.vecMul_isProbDist hcond_prob
  have hpert_smul : (condClassStationary π k - π_inf) ᵥ* (1 - P_k) = δ • (μ_in - ν_out) := by
    rw [condClassStationary_perturbation_eq hclosed hπ_stat k hU.isStationaryMeasure_stationary]
    ext j
    simp only [recurrentPerturbationVec_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, μ_in,
      ν_out, P_k, R_k]
    field_simp [hδ_pos.ne', hRk.ne']
  have htel : ∀ N : ℕ, condClassStationary π k i - π_inf i =
      ((condClassStationary π k ᵥ* P_k ^ N) i - π_inf i) +
        δ * ∑ t ∈ Finset.range N, ((μ_in ᵥ* P_k ^ t) i - (ν_out ᵥ* P_k ^ t) i) := fun N ↦ by
    set d_vec := condClassStationary π k - π_inf
    have hsum_tel : ∑ t ∈ Finset.range N, ((δ • (μ_in - ν_out)) ᵥ* P_k ^ t) =
        d_vec - d_vec ᵥ* P_k ^ N := by
      have hterm : ∀ t : ℕ, (δ • (μ_in - ν_out)) ᵥ* P_k ^ t =
          d_vec ᵥ* P_k ^ t - d_vec ᵥ* P_k ^ (t + 1) := fun t ↦ by
        rw [← hpert_smul, Matrix.vecMul_vecMul, Matrix.sub_mul, Matrix.one_mul, ← pow_succ',
          Matrix.vecMul_sub]
      simp_rw [hterm]
      simpa using Finset.sum_range_sub' (fun t ↦ d_vec ᵥ* P_k ^ t) N
    have hi := congrFun hsum_tel i
    have hstatN : (π_inf ᵥ* P_k ^ N) i = π_inf i :=
      congrFun ((isStationaryMeasure_iff _ _).mp (hU.isStationaryMeasure_stationary.pow N)) i
    simp only [Finset.sum_apply, Matrix.smul_vecMul, Matrix.sub_vecMul, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum, d_vec, hstatN] at hi
    linarith
  set T₁ : ℕ := max (P_k.mixingTime π_inf (1 / 4)) 1
  have hblock_sum : ∀ Q : ℕ,
      ∑ t ∈ Finset.range (Q * T₁), |(μ_in ᵥ* P_k ^ t) i - (ν_out ᵥ* P_k ^ t) i| ≤
        (T₁ : ℝ) * ∑ q ∈ Finset.range Q, (1 / 2 : ℝ) ^ q := fun Q ↦ by
    induction Q with
    | zero => simp
    | succ Q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, mul_add]
      refine add_le_add ih ?_
      calc ∑ r ∈ Finset.range T₁,
            |(μ_in ᵥ* P_k ^ (Q * T₁ + r)) i - (ν_out ᵥ* P_k ^ (Q * T₁ + r)) i|
          ≤ ∑ _r ∈ Finset.range T₁, (1 / 2 : ℝ) ^ Q := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have h1 := ((hPk.pow (Q * T₁ + r)).vecMul_isProbDist hμ_in_prob).sum_eq_one
            have h2 := ((hPk.pow (Q * T₁ + r)).vecMul_isProbDist hν_out_prob).sum_eq_one
            exact (abs_sub_le_tvDistVec (h1.trans h2.symm) i).trans
              (tvDistVec_vecMul_pow_add_le_of_isPrimitive hPk hPrim
                hU.isStationaryMeasure_stationary hU.isProbDist_stationary
                hμ_in_prob hν_out_prob Q r)
        _ = (T₁ : ℝ) * (1 / 2 : ℝ) ^ Q := by simp [nsmul_eq_mul]
  have hQ_bound : ∀ Q : ℕ,
      |condClassStationary π k i - π_inf i| ≤ (1 / 2 : ℝ) ^ Q + 2 * δ * (T₁ : ℝ) := fun Q ↦ by
    rw [htel (Q * T₁)]
    have hrem : |(condClassStationary π k ᵥ* P_k ^ (Q * T₁)) i - π_inf i| ≤ (1 / 2 : ℝ) ^ Q := by
      have hstatQ : hU.stationary = hU.stationary ᵥ* P_k ^ (Q * T₁) :=
        ((isStationaryMeasure_iff _ _).mp (hU.isStationaryMeasure_stationary.pow (Q * T₁))).symm
      have h1 := ((hPk.pow (Q * T₁)).vecMul_isProbDist hcond_prob).sum_eq_one
      refine (abs_sub_le_tvDistVec (h1.trans hU.isProbDist_stationary.sum_eq_one.symm) i).trans ?_
      rw [hstatQ]
      exact tvDistVec_vecMul_pow_add_le_of_isPrimitive hPk hPrim
        hU.isStationaryMeasure_stationary hU.isProbDist_stationary
        hcond_prob hU.isProbDist_stationary Q 0
    have hsum_abs : |δ * ∑ t ∈ Finset.range (Q * T₁),
          ((μ_in ᵥ* P_k ^ t) i - (ν_out ᵥ* P_k ^ t) i)| ≤ 2 * δ * (T₁ : ℝ) := by
      rw [abs_mul, abs_of_pos hδ_pos]
      calc δ * |∑ t ∈ Finset.range (Q * T₁), ((μ_in ᵥ* P_k ^ t) i - (ν_out ᵥ* P_k ^ t) i)|
          ≤ δ * ∑ t ∈ Finset.range (Q * T₁), |(μ_in ᵥ* P_k ^ t) i - (ν_out ᵥ* P_k ^ t) i| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hδ_pos.le
        _ ≤ δ * ((T₁ : ℝ) * ∑ q ∈ Finset.range Q, (1 / 2 : ℝ) ^ q) :=
            mul_le_mul_of_nonneg_left (hblock_sum Q) hδ_pos.le
        _ ≤ δ * ((T₁ : ℝ) * 2) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (sum_geom_half_le_two Q) (Nat.cast_nonneg T₁)) hδ_pos.le
        _ = 2 * δ * (T₁ : ℝ) := by ring
    exact (abs_add_le _ _).trans (add_le_add hrem hsum_abs)
  have hlim : Tendsto (fun Q : ℕ ↦ (1 / 2 : ℝ) ^ Q + 2 * δ * (T₁ : ℝ))
      atTop (𝓝 (0 + 2 * δ * (T₁ : ℝ))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).add tendsto_const_nhds
  have hle_T1 : |condClassStationary π k i - π_inf i| ≤ 2 * δ * (T₁ : ℝ) := by
    simpa using ge_of_tendsto hlim (Eventually.of_forall hQ_bound)
  have hT1_le_hit : (T₁ : ℝ) ≤ T_hit := by
    have hnat : T₁ ≤ P_k.mixingTime π_inf (1 / 4) + 1 := by dsimp [T₁]; omega
    exact (show (T₁ : ℝ) ≤ ((P_k.mixingTime π_inf (1 / 4) : ℕ) : ℝ) + 1 by
      exact_mod_cast hnat).trans hhit
  have h2M : |condClassStationary π k i - π_inf i| ≤ 2 / M :=
    hle_T1.trans ((mul_le_mul_of_nonneg_left hT1_le_hit (by positivity)).trans_eq
      (by rw [hδ]; field_simp [hM.ne', hThit.ne']))
  have hm_ge : (1 : ℝ) ≤ (m k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.pos
  have h1_div_Rk : 1 ≤ 1 / R_k := (one_le_div hRk).mpr (classStationaryMass_bounds hπ_prob k).2
  have h2_le_rhs : 2 / M ≤ ((m k : ℝ) / M) * (1 + 1 / R_k) := by
    calc 2 / M ≤ (1 / M) * (1 + 1 / R_k) := by
          rw [show (2 : ℝ) / M = (1 / M) * 2 by ring]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ ((m k : ℝ) / M) * (1 + 1 / R_k) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm_ge hM.le) (by positivity)
  have hm_bd : |condClassStationary π k i - π_inf i| ≤ ((m k : ℝ) / M) * (1 + 1 / R_k) :=
    h2M.trans h2_le_rhs
  exact ⟨h2M, hm_bd, by linarith [(abs_le.mp hm_bd).1]⟩

/-! ### 3. Collapsed chain, transient stationary identity, and reducible error bound -/

/-- Collapsed two-absorbing-state transition matrix on $\mathrm{Fin}\,T \oplus \mathrm{Fin}\,2$
merging class $k$ into $\mathrm{inr}\,0$ and all $k' \neq k$ into $\mathrm{inr}\,1$. -/
def collapsedClassMatrix {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ) (k : Fin K) :
    Matrix (Fin T ⊕ Fin 2) (Fin T ⊕ Fin 2) ℝ :=
  fun x y ↦ match x, y with
    | Sum.inl u, Sum.inl v => P (Sum.inl u) (Sum.inl v)
    | Sum.inl u, Sum.inr i =>
        if i = 0 then ∑ j : Fin (m k), P (Sum.inl u) (Sum.inr ⟨k, j⟩)
        else ∑ k' ∈ Finset.univ.erase k, ∑ j : Fin (m k'), P (Sum.inl u) (Sum.inr ⟨k', j⟩)
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr i, Sum.inr j => if i = j then 1 else 0
/-- Unfolding formula for `collapsedClassMatrix`. -/
theorem collapsedClassMatrix_def {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ) (k : Fin K) :
    collapsedClassMatrix P k = fun x y ↦ match x, y with
      | Sum.inl u, Sum.inl v => P (Sum.inl u) (Sum.inl v)
      | Sum.inl u, Sum.inr i =>
          if i = 0 then ∑ j : Fin (m k), P (Sum.inl u) (Sum.inr ⟨k, j⟩)
          else ∑ k' ∈ Finset.univ.erase k, ∑ j : Fin (m k'), P (Sum.inl u) (Sum.inr ⟨k', j⟩)
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr i, Sum.inr j => if i = j then 1 else 0 := by rfl
/-- Transient-to-transient entry of `collapsedClassMatrix`. -/
@[simp, grind =] theorem collapsedClassMatrix_inl_inl {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ) (k : Fin K) (u v : Fin T) :
    collapsedClassMatrix P k (Sum.inl u) (Sum.inl v) = P (Sum.inl u) (Sum.inl v) := by rfl
/-- Transient-to-absorbing entry of `collapsedClassMatrix`. -/
@[simp, grind =] theorem collapsedClassMatrix_inl_inr {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ) (k : Fin K) (u : Fin T)
    (i : Fin 2) :
    collapsedClassMatrix P k (Sum.inl u) (Sum.inr i) =
      if i = 0 then ∑ j : Fin (m k), P (Sum.inl u) (Sum.inr ⟨k, j⟩)
      else ∑ k' ∈ Finset.univ.erase k, ∑ j : Fin (m k'), P (Sum.inl u) (Sum.inr ⟨k', j⟩) := by rfl
/-- Absorbing-to-transient entry of `collapsedClassMatrix`. -/
@[simp, grind =] theorem collapsedClassMatrix_inr_inl {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ) (k : Fin K) (i : Fin 2)
    (v : Fin T) :
    collapsedClassMatrix P k (Sum.inr i) (Sum.inl v) = 0 := by rfl
/-- Absorbing-to-absorbing entry of `collapsedClassMatrix`. -/
@[simp, grind =] theorem collapsedClassMatrix_inr_inr {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ) (k : Fin K) (i j : Fin 2) :
    collapsedClassMatrix P k (Sum.inr i) (Sum.inr j) = if i = j then 1 else 0 := by rfl
/-- The transient block of `collapsedClassMatrix P k` equals `transientSubmatrix P`. -/
@[simp] theorem transientBlock_collapsedClassMatrix {T K : ℕ} {m : Fin K → ℕ}
    (P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ) (k : Fin K) :
    transientBlock (collapsedClassMatrix P k) = transientSubmatrix P := by ext u v; simp
/-- When $P$ is row-stochastic, `collapsedClassMatrix P k` is row-stochastic. -/
theorem isStochasticMatrix_collapsedClassMatrix {T K : ℕ} {m : Fin K → ℕ}
    {P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ} (hP : IsStochasticMatrix P)
    (k : Fin K) : IsStochasticMatrix (collapsedClassMatrix P k) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · cases x with
    | inl u =>
      cases y with
      | inl v => rw [collapsedClassMatrix_inl_inl]; exact hP.nonneg _ _
      | inr i =>
        rw [collapsedClassMatrix_inl_inr]; split_ifs
        · exact Finset.sum_nonneg fun j _ ↦ hP.nonneg _ _
        · exact Finset.sum_nonneg fun k' _ ↦ Finset.sum_nonneg fun j _ ↦ hP.nonneg _ _
    | inr i =>
      cases y with
      | inl v => rw [collapsedClassMatrix_inr_inl]
      | inr j => rw [collapsedClassMatrix_inr_inr]; split_ifs <;> norm_num
  · cases x with
    | inl u =>
      have h1 := hP.row_sum (Sum.inl u); rw [Fintype.sum_sum_type, Fintype.sum_sigma] at h1
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      simp only [collapsedClassMatrix_inl_inl, collapsedClassMatrix_inl_inr, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun k' : Fin K ↦ ∑ j : Fin (m k'), P (Sum.inl u) (Sum.inr ⟨k', j⟩)) (Finset.mem_univ k)
      linarith
    | inr i => rw [Fintype.sum_sum_type]; simp [Finset.sum_ite_eq]
/-- **Transient Stationary Identity for `reducibleResetMatrix`**: when $1 - Q$ is invertible
(`IsUnit (1 - transientSubmatrix P)`) and $h \ge 0$ satisfies $h^\top(1 - Q) = e_s^\top$, every
stationary probability distribution $\pi$ of `reducibleResetMatrix P s δ` ($\delta \ge 0$) agrees on
all transient states $\mathrm{inl}\,u$ with
`ergodicResetTwoStationary (collapsedClassMatrix P k) h δ`. -/
theorem reducibleReset_transient_eq_ergodicResetTwoStationary {T K : ℕ} {m : Fin K → ℕ}
    {P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ}
    (hclosed : IsClosedRecurrentClasses P) (hunit : IsUnit (1 - transientSubmatrix P))
    {s : Fin T} {h : Fin T → ℝ} (hh_nn : ∀ u : Fin T, 0 ≤ h u)
    (hh_eq : h ᵥ* (1 - transientSubmatrix P) = Pi.single s 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) {π : ReducibleState T K m → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure (reducibleResetMatrix P s δ) π)
    (k : Fin K) (u : Fin T) :
    π (Sum.inl u) = ergodicResetTwoStationary (collapsedClassMatrix P k) h δ (Sum.inl u) := by
  let π_T : Fin T → ℝ := fun v ↦ π (Sum.inl v)
  let R_tot : ℝ := ∑ k' : Fin K, ∑ i : Fin (m k'), π (Sum.inr ⟨k', i⟩)
  have hlin : π_T ᵥ* (1 - transientSubmatrix P) =
      ((δ * R_tot) • h) ᵥ* (1 - transientSubmatrix P) := by
    rw [Matrix.smul_vecMul, hh_eq]; ext v
    have hv := (congrFun ((isStationaryMeasure_iff _ _).mp hπ_stat) (Sum.inl v)).symm
    simp only [Matrix.vecMul, dotProduct] at hv; rw [Fintype.sum_sum_type, Fintype.sum_sigma] at hv
    simp only [reducibleResetMatrix_inl, reducibleResetMatrix_inr, Sum.inl.injEq] at hv
    have hrec : ∑ k' : Fin K, ∑ i : Fin (m k'),
          π (Sum.inr ⟨k', i⟩) * ((1 - δ) * P (Sum.inr ⟨k', i⟩) (Sum.inl v) +
            if v = s then δ else 0) =
        (δ * R_tot) * ((Pi.single s (1 : ℝ) : Fin T → ℝ) v) := by
      have hzero : ∀ (k' : Fin K) (i : Fin (m k')), P (Sum.inr ⟨k', i⟩) (Sum.inl v) = 0 :=
        fun k' i ↦ isClosedRecurrentClasses_iff _ |>.mp hclosed k' i _ fun _ ↦ Sum.inl_ne_inr
      simp_rw [hzero, mul_zero, zero_add, ← Finset.sum_mul]
      rw [Pi.single_apply]; by_cases hvs : v = s <;> simp [hvs, R_tot, mul_comm]
    rw [hrec] at hv
    simp only [Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hT_eq : (π_T ᵥ* transientSubmatrix P) v =
        ∑ u' : Fin T, π (Sum.inl u') * P (Sum.inl u') (Sum.inl v) := by
      simp [Matrix.vecMul, dotProduct, π_T]
    change π_T v - (π_T ᵥ* transientSubmatrix P) v = _
    rw [hT_eq]; dsimp [π_T]; linarith
  have hπT_eq : π_T = (δ * R_tot) • h := by
    have hinv := congrArg (fun w : Fin T → ℝ ↦ w ᵥ* (↑hunit.unit⁻¹ : Matrix (Fin T) (Fin T) ℝ)) hlin
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
      show (1 - transientSubmatrix P) * (↑hunit.unit⁻¹ : Matrix (Fin T) (Fin T) ℝ) = 1 from
        hunit.mul_val_inv, Matrix.vecMul_one, Matrix.vecMul_one] at hinv
    exact hinv
  have hsum1 : (∑ v : Fin T, π_T v) + R_tot = 1 := by
    have h1 := hπ_prob.sum_eq_one; rw [Fintype.sum_sum_type, Fintype.sum_sigma] at h1; exact h1
  have hsum_T : ∑ v : Fin T, π_T v = δ * R_tot * expectedAbsorbTime h := by
    rw [hπT_eq]; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, expectedAbsorbTime_def]
  have hZ_pos : 0 < 1 + δ * expectedAbsorbTime h := by
    have := expectedAbsorbTime_nonneg hh_nn; nlinarith
  have hR_eq : R_tot * (1 + δ * expectedAbsorbTime h) = 1 := by linarith
  have hpu : π (Sum.inl u) = δ * R_tot * h u := by simpa [π_T] using congrFun hπT_eq u
  rw [ergodicResetTwoStationary_inl, eq_div_iff hZ_pos.ne']
  calc π (Sum.inl u) * (1 + δ * expectedAbsorbTime h)
      = (δ * h u) * (R_tot * (1 + δ * expectedAbsorbTime h)) := by rw [hpu]; ring
    _ = δ * h u := by rw [hR_eq, mul_one]
/-- When $1 - Q$ is invertible (`IsUnit (1 - transientSubmatrix P)`), $h \ge 0$ satisfies
$h^\top(1 - Q) = e_s^\top$, and $\delta > 0$, `classStationaryMass π k` equals
`ergodicResetTwoStationary (collapsedClassMatrix P k) h δ (Sum.inr 0)`. -/
theorem classStationaryMass_eq_ergodicResetTwoStationary {T K : ℕ} {m : Fin K → ℕ}
    {P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ}
    (hP : IsStochasticMatrix P) (hclosed : IsClosedRecurrentClasses P)
    (hunit : IsUnit (1 - transientSubmatrix P))
    {s : Fin T} {h : Fin T → ℝ} (hh_nn : ∀ u : Fin T, 0 ≤ h u)
    (hh_eq : h ᵥ* (1 - transientSubmatrix P) = Pi.single s 1)
    {δ : ℝ} (hδ_pos : 0 < δ) {π : ReducibleState T K m → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure (reducibleResetMatrix P s δ) π)
    (k : Fin K) :
    classStationaryMass π k =
      ergodicResetTwoStationary (collapsedClassMatrix P k) h δ (Sum.inr 0) := by
  have htrans := reducibleReset_transient_eq_ergodicResetTwoStationary hclosed hunit hh_nn hh_eq
    hδ_pos.le hπ_prob hπ_stat k
  have hflow := (sum_classInflow_eq_delta_mul_classStationaryMass hP hclosed hπ_stat k).symm
  have hrhs : ∑ j : Fin (m k), classInflow P π k j =
      δ * ergodicResetTwoStationary (collapsedClassMatrix P k) h δ (Sum.inr 0) := by
    simp only [classInflow_apply, htrans, ergodicResetTwoStationary_inl,
      ergodicResetTwoStationary_inr, ergodicResetAbsorbProb_apply, absorbProbVec_apply,
      collapsedClassMatrix_inl_inr, ↓reduceIte]
    rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← Finset.mul_sum]; ring
  exact mul_left_cancel₀ hδ_pos.ne' (hflow.trans hrhs)
/-- **Reducible-to-Ergodic Asymptotic Success Probability Perturbation Bound**:
$\sum_k \pi_{\mathcal{R}}(k) c_{\mathrm{erg}}(k) \ge \sum_k p_{\mathrm{abs}}(k) c_\infty(k) -
\frac{S^2(1 + 1/\pi_{\min}) + K}{M}$. -/
theorem ergodicSuccessProb_ge {K S : ℕ} {m_size : Fin K → ℕ}
    {p_abs π_R c_erg c_inf : Fin K → ℝ} {M π_min : ℝ} (hM : 0 < M) (hπ_min : 0 < π_min)
    (habs : ∀ k : Fin K, |π_R k - p_abs k| ≤ 1 / (M + 1))
    (hp_nn : ∀ k : Fin K, 0 ≤ p_abs k) (hp_le : ∀ k : Fin K, p_abs k ≤ 1)
    (hc_nn : ∀ k : Fin K, 0 ≤ c_erg k) (hc_le : ∀ k : Fin K, c_erg k ≤ 1)
    (hcond : ∀ k : Fin K, c_inf k - ((m_size k : ℝ) ^ 2 / M) * (1 + 1 / π_min) ≤ c_erg k)
    (hsize : ∑ k : Fin K, (m_size k) ^ 2 ≤ S ^ 2) :
    (∑ k : Fin K, p_abs k * c_inf k) -
        (∑ k : Fin K, ((m_size k : ℝ) ^ 2 / M) * (1 + 1 / π_min)) - (K : ℝ) / (M + 1) ≤
      ∑ k : Fin K, π_R k * c_erg k ∧
    (∑ k : Fin K, p_abs k * c_inf k) - ((S : ℝ) ^ 2 * (1 + 1 / π_min) + (K : ℝ)) / M ≤
      ∑ k : Fin K, π_R k * c_erg k := by
  have hstep1 : (∑ k : Fin K, p_abs k * c_erg k) - (K : ℝ) / (M + 1) ≤
      ∑ k : Fin K, π_R k * c_erg k := by
    have hK : (K : ℝ) / (M + 1) = ∑ _k : Fin K, (1 / (M + 1)) := by
      simp [nsmul_eq_mul, div_eq_mul_inv]
    rw [hK, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_abs := (abs_le.mp (habs k)).1
    have h1 := mul_le_mul_of_nonneg_right (by linarith : p_abs k - 1 / (M + 1) ≤ π_R k) (hc_nn k)
    have hmul_le := mul_le_mul_of_nonneg_left (hc_le k) (by positivity : 0 ≤ 1 / (M + 1))
    linarith
  have hstep2 : (∑ k : Fin K, p_abs k * c_inf k) -
      (∑ k : Fin K, ((m_size k : ℝ) ^ 2 / M) * (1 + 1 / π_min)) ≤
        ∑ k : Fin K, p_abs k * c_erg k := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (hcond k) (hp_nn k)
    have hpen := mul_le_mul_of_nonneg_right (hp_le k)
      (by positivity : 0 ≤ ((m_size k : ℝ) ^ 2 / M) * (1 + 1 / π_min))
    linarith
  have hsum_size : ∑ k : Fin K, ((m_size k : ℝ) ^ 2 / M) * (1 + 1 / π_min) ≤
      ((S : ℝ) ^ 2 / M) * (1 + 1 / π_min) := by
    rw [← Finset.sum_mul, ← Finset.sum_div]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hM.le) (by positivity)
    exact_mod_cast hsize
  have hK_le : (K : ℝ) / (M + 1) ≤ (K : ℝ) / M :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg K) hM (by linarith)
  have hcomb : (∑ k : Fin K, ((m_size k : ℝ) ^ 2 / M) * (1 + 1 / π_min)) + (K : ℝ) / (M + 1) ≤
      ((S : ℝ) ^ 2 * (1 + 1 / π_min) + (K : ℝ)) / M := by
    rw [add_div, mul_div_right_comm]; exact add_le_add hsum_size hK_le
  exact ⟨by linarith, by linarith⟩
/-- **Reducible-to-Ergodic Asymptotic Error Probability Perturbation Bound**:
$P_e^{\mathrm{erg}} \le P_e + \frac{S^2(1 + 1/\pi_{\min}) + K}{M}$. -/
theorem ergodicErrorProb_le {K S : ℕ} {m_size : Fin K → ℕ}
    {p_abs π_R c_erg c_inf : Fin K → ℝ} {M π_min : ℝ} (hM : 0 < M) (hπ_min : 0 < π_min)
    (habs : ∀ k : Fin K, |π_R k - p_abs k| ≤ 1 / (M + 1))
    (hp_nn : ∀ k : Fin K, 0 ≤ p_abs k) (hp_le : ∀ k : Fin K, p_abs k ≤ 1)
    (hc_nn : ∀ k : Fin K, 0 ≤ c_erg k) (hc_le : ∀ k : Fin K, c_erg k ≤ 1)
    (hcond : ∀ k : Fin K, c_inf k - ((m_size k : ℝ) ^ 2 / M) * (1 + 1 / π_min) ≤ c_erg k)
    (hsize : ∑ k : Fin K, (m_size k) ^ 2 ≤ S ^ 2) :
    1 - ∑ k : Fin K, π_R k * c_erg k ≤
      (1 - ∑ k : Fin K, p_abs k * c_inf k) +
        ((S : ℝ) ^ 2 * (1 + 1 / π_min) + (K : ℝ)) / M := by
  have h := (ergodicSuccessProb_ge hM hπ_min habs hp_nn hp_le hc_nn hc_le hcond hsize).2; linarith
/-- **End-to-End Reducible-to-Ergodic Error Perturbation Theorem on `ReducibleState T K m`**:
combining Lemma 6 (`lem_make_ergodic`), the transient stationary identity from
`IsUnit (1 - transientSubmatrix P)`, and Lemma 7 (`lem_new_pi` on each primitive recurrent class).
-/
theorem reducible_ergodicErrorProb_le {T K S : ℕ} {m : Fin K → ℕ}
    {P : Matrix (ReducibleState T K m) (ReducibleState T K m) ℝ}
    (hP : IsStochasticMatrix P) (hclosed : IsClosedRecurrentClasses P)
    (hunit : IsUnit (1 - transientSubmatrix P))
    {s : Fin T} {h : Fin T → ℝ} (hh_nn : ∀ u : Fin T, 0 ≤ h u)
    (hh_eq : h ᵥ* (1 - transientSubmatrix P) = Pi.single s 1)
    {δ T_hit M π_min : ℝ} (hτ : expectedAbsorbTime h ≤ T_hit)
    (hThit : 0 < T_hit) (hM : 0 < M) (hπ_min : 0 < π_min)
    (hδ1 : δ ≤ 1) (hδ : δ = 1 / (M * T_hit))
    {π : ReducibleState T K m → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure (reducibleResetMatrix P s δ) π)
    (hπ_Rk : ∀ k : Fin K, π_min ≤ classStationaryMass π k)
    (hPrim : ∀ k : Fin K, (recurrentClassMatrix P k).IsPrimitive)
    (hhit : ∀ k : Fin K,
      (((recurrentClassMatrix P k).mixingTime
        (isUnichain_recurrentClassMatrix_of_pos hP hclosed
          (hπ_min.trans_le (hπ_Rk k)) (hPrim k)).stationary
        (1 / 4) : ℕ) : ℝ) + 1 ≤ T_hit)
    (A : ∀ k : Fin K, Finset (Fin (m k))) (hsize : ∑ k : Fin K, (m k) ^ 2 ≤ S ^ 2) :
    1 - (∑ k : Fin K, classStationaryMass π k * ∑ i ∈ A k, condClassStationary π k i) ≤
      (1 - ∑ k : Fin K,
        absorbProbVec (collapsedClassMatrix P k) h 0 *
          ∑ i ∈ A k,
            (isUnichain_recurrentClassMatrix_of_pos hP hclosed
              (hπ_min.trans_le (hπ_Rk k)) (hPrim k)).stationary i) +
      ((S : ℝ) ^ 2 * (1 + 1 / π_min) + (K : ℝ)) / M := by
  have hδ_pos : 0 < δ := by rw [hδ]; positivity
  have hh_col : ∀ k : Fin K,
      h ᵥ* (1 - transientBlock (collapsedClassMatrix P k)) = Pi.single s 1 := fun k ↦ by
    rwa [transientBlock_collapsedClassMatrix]
  have habs : ∀ k : Fin K,
      |classStationaryMass π k - absorbProbVec (collapsedClassMatrix P k) h 0| ≤
        1 / (M + 1) := fun k ↦ by
    rw [classStationaryMass_eq_ergodicResetTwoStationary hP hclosed hunit hh_nn hh_eq hδ_pos
      hπ_prob hπ_stat k]
    exact (lem_make_ergodic (isStochasticMatrix_collapsedClassMatrix hP k) hh_nn (hh_col k)
      hτ hThit hM hδ1 hδ 0).2.2.2.2.2
  have hp_prob : ∀ k : Fin K, IsProbDist (absorbProbVec (collapsedClassMatrix P k) h) := fun k ↦
    isProbDist_absorbProbVec (isStochasticMatrix_collapsedClassMatrix hP k) hh_nn (hh_col k)
  have hp_nn : ∀ k : Fin K, 0 ≤ absorbProbVec (collapsedClassMatrix P k) h 0 :=
    fun k ↦ (hp_prob k).nonneg 0
  have hp_le : ∀ k : Fin K, absorbProbVec (collapsedClassMatrix P k) h 0 ≤ 1 := fun k ↦ by
    have hsum := (hp_prob k).sum_eq_one; rw [Fin.sum_univ_two] at hsum
    linarith [(hp_prob k).nonneg 1]
  have hc_nn : ∀ k : Fin K, 0 ≤ ∑ i ∈ A k, condClassStationary π k i := fun k ↦ by
    have hprob := isProbDist_condClassStationary hπ_prob (hπ_min.trans_le (hπ_Rk k))
    exact Finset.sum_nonneg fun i _ ↦ hprob.nonneg i
  have hc_le : ∀ k : Fin K, ∑ i ∈ A k, condClassStationary π k i ≤ 1 := fun k ↦ by
    have hprob := isProbDist_condClassStationary hπ_prob (hπ_min.trans_le (hπ_Rk k))
    exact (Finset.sum_le_univ_sum_of_nonneg hprob.nonneg).trans_eq hprob.sum_eq_one
  have hcond : ∀ k : Fin K,
      (∑ i ∈ A k,
        (isUnichain_recurrentClassMatrix_of_pos hP hclosed
          (hπ_min.trans_le (hπ_Rk k)) (hPrim k)).stationary i) -
        ((m k : ℝ) ^ 2 / M) * (1 + 1 / π_min) ≤
          ∑ i ∈ A k, condClassStationary π k i := fun k ↦ by
    have hRk_pos : 0 < classStationaryMass π k := hπ_min.trans_le (hπ_Rk k)
    have hstep : (∑ i ∈ A k,
          (isUnichain_recurrentClassMatrix_of_pos hP hclosed hRk_pos (hPrim k)).stationary i) -
        ∑ _i ∈ A k, ((m k : ℝ) / M) * (1 + 1 / classStationaryMass π k) ≤
          ∑ i ∈ A k, condClassStationary π k i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ ↦
        (lem_new_pi hP hclosed hπ_prob hπ_stat (hPrim k) hRk_pos i (hhit k) hThit hM hδ).2.2
    have hcard : ((A k).card : ℝ) ≤ (m k : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (A k)).trans_eq (Fintype.card_fin (m k))
    have hdiv_le : 1 + 1 / classStationaryMass π k ≤ 1 + 1 / π_min :=
      add_le_add_right (div_le_div_of_nonneg_left zero_le_one hπ_min (hπ_Rk k)) 1
    have hpen : ∑ _i ∈ A k, ((m k : ℝ) / M) * (1 + 1 / classStationaryMass π k) ≤
        ((m k : ℝ) ^ 2 / M) * (1 + 1 / π_min) := by
      rw [Finset.sum_const, nsmul_eq_mul, sq, mul_div_assoc]
      calc ((A k).card : ℝ) * (((m k : ℝ) / M) * (1 + 1 / classStationaryMass π k))
          ≤ (m k : ℝ) * (((m k : ℝ) / M) * (1 + 1 / classStationaryMass π k)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ (m k : ℝ) * (((m k : ℝ) / M) * (1 + 1 / π_min)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) (Nat.cast_nonneg _)
        _ = (m k : ℝ) * ((m k : ℝ) / M) * (1 + 1 / π_min) := by ring
    linarith
  exact ergodicErrorProb_le hM hπ_min habs hp_nn hp_le hc_nn hc_le hcond hsize

/-! ### 4. Concrete non-vacuity witness on a 5-state multi-class reducible chain -/

/-- Concrete 5-state reducible transition matrix (`T = 1`, `K = 2`, two 2-state recurrent classes
evolving under `Matrix.flipChainFinTwo`) witnessing joint satisfiability of the multi-class
reducible hypotheses. -/
noncomputable def twoClassWitnessMatrix :
    Matrix (ReducibleState 1 2 (fun _ ↦ 2)) (ReducibleState 1 2 (fun _ ↦ 2)) ℝ :=
  fun x y ↦ match x, y with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl _, Sum.inr _ => 1 / 4
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr ⟨k₁, i⟩, Sum.inr ⟨k₂, j⟩ => if k₁ = k₂ then Matrix.flipChainFinTwo i j else 0
/-- Joint satisfiability witness for `IsStochasticMatrix`, `IsClosedRecurrentClasses`,
`IsUnit (1 - transientSubmatrix _)`, and `(recurrentClassMatrix _ k).IsPrimitive`. -/
theorem twoClassWitnessMatrix_joint_satisfiable :
    IsStochasticMatrix twoClassWitnessMatrix ∧
      IsClosedRecurrentClasses twoClassWitnessMatrix ∧
      IsUnit (1 - transientSubmatrix twoClassWitnessMatrix) ∧
      (Pi.single (0 : Fin 1) (1 : ℝ)) ᵥ* (1 - transientSubmatrix twoClassWitnessMatrix) =
        Pi.single (0 : Fin 1) (1 : ℝ) ∧
      ∀ k : Fin 2, (recurrentClassMatrix twoClassWitnessMatrix k).IsPrimitive := by
  have hsub : transientSubmatrix twoClassWitnessMatrix = 0 := by
    ext u v; simp [twoClassWitnessMatrix]
  refine ⟨⟨fun x y ↦ ?_, fun x ↦ ?_⟩, isClosedRecurrentClasses_iff _ |>.mpr fun k i y hy ↦ ?_,
    by rw [hsub, sub_zero]; exact isUnit_one, by rw [hsub, sub_zero, Matrix.vecMul_one], fun k ↦ ?_⟩
  · cases x with
    | inl _ => cases y <;> norm_num [twoClassWitnessMatrix]
    | inr p =>
      cases y with
      | inl _ => norm_num [twoClassWitnessMatrix]
      | inr q =>
        simp only [twoClassWitnessMatrix, Matrix.flipChainFinTwo_apply]; split_ifs <;> norm_num
  · cases x with
    | inl u =>
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      norm_num [twoClassWitnessMatrix, Fin.sum_univ_two]
    | inr p =>
      rcases p with ⟨k, i⟩; rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      have h1 : ∑ v : Fin 1, twoClassWitnessMatrix (Sum.inr ⟨k, i⟩) (Sum.inl v) = 0 := by
        simp [twoClassWitnessMatrix]
      have h2 : ∑ k' : Fin 2, ∑ j : Fin 2,
            twoClassWitnessMatrix (Sum.inr ⟨k, i⟩) (Sum.inr ⟨k', j⟩) =
          ∑ j : Fin 2, Matrix.flipChainFinTwo i j := by
        rw [Finset.sum_eq_single k
          (fun k' _ hk' ↦ Finset.sum_eq_zero fun j _ ↦ by simp [twoClassWitnessMatrix, hk'.symm])
          (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
        simp [twoClassWitnessMatrix]
      rw [h1, zero_add, h2]; exact Matrix.isStochasticMatrix_flipChainFinTwo.row_sum i
  · cases y with
    | inl v => simp [twoClassWitnessMatrix]
    | inr q =>
      simp [twoClassWitnessMatrix, show k ≠ q.1 from fun h ↦ hy q.2 (by cases q; subst h; rfl)]
  · rw [show recurrentClassMatrix twoClassWitnessMatrix k = Matrix.flipChainFinTwo by
      ext i j; simp [recurrentClassMatrix_apply, twoClassWitnessMatrix]]
    refine ⟨Matrix.isStochasticMatrix_flipChainFinTwo.nonneg, 1, Nat.one_pos, fun i j ↦ ?_⟩
    rw [pow_one]; fin_cases i <;> fin_cases j <;> norm_num [Matrix.flipChainFinTwo_apply]

end Papers.arxiv_2206_09395
