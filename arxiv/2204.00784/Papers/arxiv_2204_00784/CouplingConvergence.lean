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

public import Papers.arxiv_2204_00784.CouplingBasics
public import Papers.arxiv_2204_00784.SpanningTreeStationarity

import TauCeti.Probability.MarkovChain.Product.Basic

/-!
# Independent-Coupling Proof of Convergence to Stationarity

This module formalizes Subsection 4.2.4 of Somenath Biswas, *"Various proofs of the Fundamental
Theorem of Markov Chains"* (`arXiv:2204.00784v1`), under standard Lean axioms, and combines it
with both stationary-distribution constructions from Subsections 4.1.1 and 4.1.2:

* Independent product transition matrix `prodTransitionMatrix P P`
  (`Q((i, k), (j, l)) = P(i, j) P(k, l)`), faithful coupling property, kernel parallel
  composition `toKernel_prodTransitionMatrix`, two-time coordinate independence
  `prob_coord_fst_and_snd_eq_mul`, product ergodicity `isErgodic_prodTransitionMatrix` (plus the
  periodic `Fin 2` counterexample `not_isGraphIrreducible_prod_swapMatrixFinTwo`), and almost-sure
  infinitely many simultaneous visits `prob_forall_exists_ge_diagonal_eq_one`.
* First common visit time `diagonalHitTime` ($\tau = \inf\{n \mid X_n = Y_n = t\}$) and
  target-state stuck process `karandikarStick` ($Z_i = Y_i$ for $i \le \tau$ and $Z_i = X_i$ for
  $i > \tau$).
* Cylinder-event identity `prob_prefix_karandikarStick_and_tau_eq`, pathwise cylinder equality
  `prefixLaw_karandikarStick_eq`, Markov property `isTimeHomogeneousMarkovChain_karandikarStick`,
  and marginal equality `prob_karandikarStick_eq_pow`.
* Entrywise bound `abs_pow_sub_pow_le_prob_tau_gt`
  ($|P^n(i, k) - P^n(j, k)| \le \mathbb{P}_{i,j}(\tau > n)$), almost-sure finite diagonal hitting
  `tendsto_prob_diagonalHitTime_gt_zero`, column stabilization
  `tendsto_pow_apply_sub_pow_apply_zero_of_coupling`, stationary weighting and convergence
  `tendsto_pow_stationaryMatrix_of_coupling` and `tendsto_tvDistVec_pow_row_of_coupling`, and the
  full Section 4 Fundamental Theorem combining coupling convergence with both the graph-theoretic
  spanning-tree distribution `treeStationaryDist` (`fundamental_theorem_coupling`) and the
  probabilistic return-time distribution `probStationaryDist`
  (`fundamental_theorem_probabilistic_coupling`).

## Main declarations

* `Papers.«arxiv-2204.00784».prodTransitionMatrix`,
  `Papers.«arxiv-2204.00784».prob_coord_fst_and_snd_eq_mul`,
  `Papers.«arxiv-2204.00784».isErgodic_prodTransitionMatrix`,
  `Papers.«arxiv-2204.00784».not_isGraphIrreducible_prod_swapMatrixFinTwo`,
  `Papers.«arxiv-2204.00784».prob_forall_exists_ge_diagonal_eq_one`.
* `Papers.«arxiv-2204.00784».diagonalHitTime`,
  `Papers.«arxiv-2204.00784».karandikarStick`,
  `Papers.«arxiv-2204.00784».prob_prefix_karandikarStick_and_tau_eq`,
  `Papers.«arxiv-2204.00784».prefixLaw_karandikarStick_eq`,
  `Papers.«arxiv-2204.00784».isTimeHomogeneousMarkovChain_karandikarStick`,
  `Papers.«arxiv-2204.00784».prob_karandikarStick_eq_pow`.
* `Papers.«arxiv-2204.00784».abs_pow_sub_pow_le_prob_tau_gt`,
  `Papers.«arxiv-2204.00784».tendsto_prob_diagonalHitTime_gt_zero`,
  `Papers.«arxiv-2204.00784».tendsto_pow_apply_sub_pow_apply_zero_of_coupling`,
  `Papers.«arxiv-2204.00784».tendsto_pow_stationaryMatrix_of_coupling`,
  `Papers.«arxiv-2204.00784».tendsto_tvDistVec_pow_row_of_coupling`,
  `Papers.«arxiv-2204.00784».fundamental_theorem_coupling`,
  `Papers.«arxiv-2204.00784».fundamental_theorem_probabilistic_coupling`.

## Source correspondence

* `markov-thm-5.tex`, Subsection 4.2.4 ("An coupling based proof
  of convergence", lines 929–1056) and Theorem 9 (`\label{conv-thm}`, lines 806–810):
  * Independent copies $(X_i), (Y_i)$ and two-time independence (line 944):
    `prob_coord_fst_and_snd_eq_mul`.
  * Product chain $N = (X_i, Y_i)$, transition matrix $Q$, ergodicity, and footnote on necessity
    of aperiodicity (lines 945–955): `prodTransitionMatrix`,
    `isFaithfulCoupling_prodTransitionMatrix`, `isErgodic_prodTransitionMatrix`,
    `not_isGraphIrreducible_prod_swapMatrixFinTwo`.
  * Infinitely many simultaneous visits to $(t, t)$ and first common visit time $\tau$
    (lines 958–959): `prob_forall_exists_ge_diagonal_eq_one`, `diagonalHitTime`.
  * Equation (8) (`\label{karandikar-sticking}`), Claim 12 (`\label{z-chain-markov}`), Equation (9)
    (`\label{karand-1}`), and Equation (10) (`\label{karand-2}`) (lines 961–1005):
    `karandikarStick`, `prob_prefix_karandikarStick_and_tau_eq`, `prefixLaw_karandikarStick_eq`,
    `isTimeHomogeneousMarkovChain_karandikarStick`, `prob_karandikarStick_eq_pow`.
  * Entrywise inequality, Equation (11) (`\label{karand-3}`), Equations (12)–(13)
    (`\label{karand-4}`, `\label{karand-5}`), and Theorem 9 (`\label{conv-thm}`) (lines 1011–1056):
    `abs_pow_sub_pow_le_prob_tau_gt`, `tendsto_prob_diagonalHitTime_gt_zero`,
    `tendsto_pow_apply_sub_pow_apply_zero_of_coupling`, `tendsto_pow_stationaryMatrix_of_coupling`,
    `tendsto_tvDistVec_pow_row_of_coupling`.
  * Synthesis with Subsection 4.1.2 (`treeStationaryDist`) and Subsection 4.1.1
    (`probStationaryDist`): `fundamental_theorem_coupling`,
    `fundamental_theorem_probabilistic_coupling`.
-/

@[expose] public section

open scoped BigOperators Matrix NNReal ENNReal Topology ProbabilityTheory
open Filter Finset Function MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2204_00784

/-! ### 1. Independent product Markov chain and product ergodicity -/

section ProductChain

/-- Independent product transition matrix $Q((i, k), (j, l)) = P(i, j) P(k, l)$ on
$\Omega \times \Omega$. -/
def prodTransitionMatrix {Ω : Type*} (P₁ P₂ : Matrix Ω Ω ℝ) :
    Matrix (Ω × Ω) (Ω × Ω) ℝ :=
  Matrix.of fun p q ↦ P₁ p.1 q.1 * P₂ p.2 q.2

/-- Definitional unfolding of `prodTransitionMatrix`. -/
lemma prodTransitionMatrix_def {Ω : Type*} (P₁ P₂ : Matrix Ω Ω ℝ) :
    prodTransitionMatrix P₁ P₂ = Matrix.of fun p q ↦ P₁ p.1 q.1 * P₂ p.2 q.2 := rfl

/-- Entrywise evaluation of `prodTransitionMatrix`. -/
@[simp, grind =]
lemma prodTransitionMatrix_apply {Ω : Type*} (P₁ P₂ : Matrix Ω Ω ℝ) (p q : Ω × Ω) :
    prodTransitionMatrix P₁ P₂ p q = P₁ p.1 q.1 * P₂ p.2 q.2 := rfl

/-- `prodTransitionMatrix P₁ P₂` is row-stochastic whenever $P_1, P_2$ are row-stochastic. -/
theorem isStochasticMatrix_prodTransitionMatrix {Ω : Type*} [Fintype Ω]
    {P₁ P₂ : Matrix Ω Ω ℝ} (hP₁ : IsStochasticMatrix P₁) (hP₂ : IsStochasticMatrix P₂) :
    IsStochasticMatrix (prodTransitionMatrix P₁ P₂) := by
  refine ⟨fun p q ↦ mul_nonneg (hP₁.nonneg p.1 q.1) (hP₂.nonneg p.2 q.2), fun p ↦ ?_⟩
  simp_rw [prodTransitionMatrix_apply, Fintype.sum_prod_type, ← Finset.mul_sum,
    hP₂.row_sum p.2, mul_one, hP₁.row_sum p.1]

/-- The independent product chain `prodTransitionMatrix P P` is a faithful coupling of $P$. -/
theorem isFaithfulCoupling_prodTransitionMatrix {Ω : Type*} [Fintype Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) :
    IsFaithfulCoupling (prodTransitionMatrix P P) P := by
  refine ⟨fun i j i' j' ↦ mul_nonneg (hP.nonneg i i') (hP.nonneg j j'), fun i j i' ↦ ?_,
    fun i j j' ↦ ?_⟩
  · simp_rw [prodTransitionMatrix_apply, ← Finset.mul_sum, hP.row_sum j, mul_one]
  · simp_rw [prodTransitionMatrix_apply, ← Finset.sum_mul, hP.row_sum i, one_mul]

/-- Matrix powers of `prodTransitionMatrix P₁ P₂` factor entrywise as $(P_1^n)(i, j) (P_2^n)(k, l)$.
-/
theorem prodTransitionMatrix_pow_apply {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P₁ P₂ : Matrix Ω Ω ℝ) (n : ℕ) (p q : Ω × Ω) :
    (prodTransitionMatrix P₁ P₂ ^ n) p q = (P₁ ^ n) p.1 q.1 * (P₂ ^ n) p.2 q.2 := by
  induction n generalizing p q with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [Prod.ext_iff, h1, h2]
  | succ n ih =>
    rw [pow_succ', pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_prod_type]
    simp_rw [prodTransitionMatrix_apply, ih]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    ring

/-- The Markov kernel of `prodTransitionMatrix P₁ P₂` coincides with the parallel composition
`κ₁ ∥ₖ κ₂` of the Markov kernels of $P_1, P_2$. -/
theorem toKernel_prodTransitionMatrix {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P₁ P₂ : Matrix Ω Ω ℝ} (hP₁ : IsStochasticMatrix P₁) (hP₂ : IsStochasticMatrix P₂) :
    Matrix.rowStochastic.toKernel
        (isStochasticMatrix_prodTransitionMatrix hP₁ hP₂).toRowStochastic =
      Matrix.rowStochastic.toKernel hP₁.toRowStochastic ∥ₖ
        Matrix.rowStochastic.toKernel hP₂.toRowStochastic := by
  refine (ProbabilityTheory.Kernel.toMatrix_inj _ _).mp ?_
  funext p q
  rw [Matrix.rowStochastic.toMatrix_toKernel, ProbabilityTheory.Kernel.toMatrix_apply,
    ProbabilityTheory.Kernel.parallelComp_apply, ← Set.singleton_prod_singleton,
    Measure.prod_prod, Matrix.rowStochastic.toKernel_apply_singleton,
    Matrix.rowStochastic.toKernel_apply_singleton, ← ENNReal.coe_mul, ENNReal.toNNReal_coe]
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, IsStochasticMatrix.coe_toRowStochastic_apply,
    IsStochasticMatrix.coe_toRowStochastic_apply hP₁,
    IsStochasticMatrix.coe_toRowStochastic_apply hP₂, prodTransitionMatrix_apply]

/-- If $P$ is ergodic (irreducible and aperiodic), then the independent product transition matrix
`prodTransitionMatrix P P` is also ergodic (both irreducible and aperiodic). -/
theorem isErgodic_prodTransitionMatrix {Ω : Type*} [Finite Ω]
    {P : Matrix Ω Ω ℝ} (hErg : IsErgodic P) :
    IsErgodic (prodTransitionMatrix P P) := by
  classical
  have := Fintype.ofFinite Ω
  obtain ⟨k, hk, hpos_k⟩ := exists_pos_pow_ge_one_forall_ge_of_isErgodic hErg
  have hnn : ∀ p q : Ω × Ω, 0 ≤ prodTransitionMatrix P P p q :=
    fun p q ↦ mul_nonneg (hErg.1.1 p.1 q.1) (hErg.1.1 p.2 q.2)
  have hprim : (prodTransitionMatrix P P).IsPrimitive := by
    refine ⟨hnn, k, hk, fun p q ↦ ?_⟩
    rw [prodTransitionMatrix_pow_apply]
    exact mul_pos (hpos_k k le_rfl p.1 q.1) (hpos_k k le_rfl p.2 q.2)
  exact (isErgodic_iff_isPrimitive _).mpr hprim

/-- Necessity of aperiodicity for product irreducibility: the bipartite 2-state swap chain
`swapMatrixFinTwo` is graph-irreducible (and not aperiodic), yet its independent product
`prodTransitionMatrix swapMatrixFinTwo swapMatrixFinTwo` is *not* graph-irreducible. -/
theorem not_isGraphIrreducible_prod_swapMatrixFinTwo :
    IsGraphIrreducible swapMatrixFinTwo ∧
      ¬ IsGraphIrreducible (prodTransitionMatrix swapMatrixFinTwo swapMatrixFinTwo) := by
  refine ⟨isGraphIrreducible_swapMatrixFinTwo, fun hIrr ↦ ?_⟩
  rw [isGraphIrreducible_iff_isIrreducible] at hIrr
  obtain ⟨k, _, hpos⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos hIrr.nonneg).mp hIrr (0, 0) (0, 1)
  rw [prodTransitionMatrix_pow_apply] at hpos
  have hsq : swapMatrixFinTwo ^ 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, swapMatrixFinTwo_apply,
        Matrix.one_apply]
  have hparity (m : ℕ) : (swapMatrixFinTwo ^ m) 0 0 * (swapMatrixFinTwo ^ m) 0 1 = 0 := by
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [show r + r = 2 * r by omega, pow_mul, hsq, one_pow]
      simp
    · rw [pow_add, pow_mul, hsq, one_pow, Matrix.one_mul, pow_one]
      simp [swapMatrixFinTwo_apply]
  rw [hparity k] at hpos
  exact lt_irrefl 0 hpos

private lemma prodMarkovChainLaw_eq_map_prod {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (i j : Ω) :
    let hQ := isStochasticMatrix_prodTransitionMatrix hP hP
    TauCeti.Probability.markovChainLaw (Measure.dirac (i, j))
        (Matrix.rowStochastic.toKernel hQ.toRowStochastic) =
      ((TauCeti.Probability.markovChainLaw (Measure.dirac i)
          (Matrix.rowStochastic.toKernel hP.toRowStochastic)).prod
        (TauCeti.Probability.markovChainLaw (Measure.dirac j)
          (Matrix.rowStochastic.toKernel hP.toRowStochastic))).map
        (fun p k ↦ (p.1 k, p.2 k)) := by
  intro hQ
  have hpar := MeasureTheory.Measure.markovChainLaw_parallelComp
    (Measure.dirac i) (Measure.dirac j)
    (Matrix.rowStochastic.toKernel hP.toRowStochastic)
    (Matrix.rowStochastic.toKernel hP.toRowStochastic)
  rw [Measure.dirac_prod_dirac] at hpar
  have hkeq := toKernel_prodTransitionMatrix hP hP
  have hml : TauCeti.Probability.markovChainLaw (Measure.dirac (i, j))
      (Matrix.rowStochastic.toKernel hQ.toRowStochastic) =
    TauCeti.Probability.markovChainLaw (Measure.dirac (i, j))
      (Matrix.rowStochastic.toKernel hP.toRowStochastic ∥ₖ
        Matrix.rowStochastic.toKernel hP.toRowStochastic) := by
    congr 1
  exact hml.trans hpar

/-- Two-time coordinate independence under the independent product Markov chain started at $(i, j)$:
for all step indices $a, b \in \mathbb{N}$ and states $i', j' \in \Omega$,
$\rho_{\mathbb{R}}\{X_a = i' \land Y_b = j'\}
= \rho_{\mathbb{R}}\{X_a = i'\} \cdot \rho_{\mathbb{R}}\{Y_b = j'\}$. -/
theorem prob_coord_fst_and_snd_eq_mul {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (i j : Ω) (a b : ℕ) (i' j' : Ω) :
    let hQ := isStochasticMatrix_prodTransitionMatrix hP hP
    let ρ := TauCeti.Probability.markovChainLaw (Measure.dirac (i, j))
      (Matrix.rowStochastic.toKernel hQ.toRowStochastic)
    ρ.real {ω | (ω a).1 = i' ∧ (ω b).2 = j'} =
      ρ.real {ω | (ω a).1 = i'} * ρ.real {ω | (ω b).2 = j'} := by
  intro hQ ρ
  set νX := TauCeti.Probability.markovChainLaw (Measure.dirac i)
    (Matrix.rowStochastic.toKernel hP.toRowStochastic)
  set νY := TauCeti.Probability.markovChainLaw (Measure.dirac j)
    (Matrix.rowStochastic.toKernel hP.toRowStochastic)
  let fzip : (ℕ → Ω) × (ℕ → Ω) → (ℕ → Ω × Ω) := fun p k ↦ (p.1 k, p.2 k)
  have hfzip : Measurable fzip :=
    measurable_pi_iff.mpr fun k ↦ ((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd)
  have hρ_eq : ρ = (νX.prod νY).map fzip := prodMarkovChainLaw_eq_map_prod hP i j
  have hmA : MeasurableSet {ω : ℕ → Ω × Ω | (ω a).1 = i'} :=
    (measurable_fst.comp (measurable_pi_apply a)) (measurableSet_singleton i')
  have hmB : MeasurableSet {ω : ℕ → Ω × Ω | (ω b).2 = j'} :=
    (measurable_snd.comp (measurable_pi_apply b)) (measurableSet_singleton j')
  have hmAB : MeasurableSet {ω : ℕ → Ω × Ω | (ω a).1 = i' ∧ (ω b).2 = j'} := hmA.inter hmB
  have hpreAB : fzip ⁻¹' {ω : ℕ → Ω × Ω | (ω a).1 = i' ∧ (ω b).2 = j'} =
      {x : ℕ → Ω | x a = i'} ×ˢ {y : ℕ → Ω | y b = j'} := by
    ext ⟨x, y⟩; simp [fzip]
  have hpreA : fzip ⁻¹' {ω : ℕ → Ω × Ω | (ω a).1 = i'} =
      {x : ℕ → Ω | x a = i'} ×ˢ (Set.univ : Set (ℕ → Ω)) := by
    ext ⟨x, y⟩; simp [fzip]
  have hpreB : fzip ⁻¹' {ω : ℕ → Ω × Ω | (ω b).2 = j'} =
      (Set.univ : Set (ℕ → Ω)) ×ˢ {y : ℕ → Ω | y b = j'} := by
    ext ⟨x, y⟩; simp [fzip]
  rw [hρ_eq, Measure.real_def, Measure.real_def, Measure.real_def,
    Measure.map_apply hfzip hmAB, Measure.map_apply hfzip hmA,
    Measure.map_apply hfzip hmB, hpreAB, hpreA, hpreB,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul, ENNReal.toReal_mul]

/-- Infinitely many simultaneous visits to a target state: under an ergodic row-stochastic matrix
$P$, the independent product chain started at any pair $(i, j) \in \Omega \times \Omega$ visits the
diagonal state $(t, t)$ infinitely often with probability $1$. -/
theorem prob_forall_exists_ge_diagonal_eq_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hErg : IsErgodic P) (t i j : Ω) :
    let hQ := isStochasticMatrix_prodTransitionMatrix hP hP
    let ρ := TauCeti.Probability.markovChainLaw (Measure.dirac (i, j))
      (Matrix.rowStochastic.toKernel hQ.toRowStochastic)
    ρ {ω | ∀ m : ℕ, ∃ n ≥ m, (ω n).1 = t ∧ (ω n).2 = t} = 1 := by
  intro hQ ρ
  let η := Matrix.rowStochastic.toKernel hQ.toRowStochastic
  have hQ_erg : IsErgodic (prodTransitionMatrix P P) := isErgodic_prodTransitionMatrix hErg
  have : ProbabilityTheory.Kernel.IsIrreducible Measure.count η := by
    refine ProbabilityTheory.Kernel.isIrreducible_count_iff_forall_reaches.mpr fun p q ↦ ?_
    obtain ⟨w, hw1⟩ := (isGraphIrreducible_iff.mp hQ_erg.1).2 p q
    refine (ProbabilityTheory.Kernel.reaches_def p q).mpr ⟨w.length, ?_⟩
    rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
      SubmonoidClass.coe_pow, ENNReal.coe_pos, ← NNReal.coe_pos,
      IsStochasticMatrix.coe_toRowStochastic_pow_apply hQ]
    exact pow_apply_pos_of_transitionWalk hQ.nonneg w hw1
  have hrec : η.IsRecurrent (t, t) := ProbabilityTheory.Kernel.isRecurrent_of_finite (t, t)
  set S : Set (ℕ → Ω × Ω) := {ω | ∀ m : ℕ, ∃ n ≥ m, (ω n).1 = t ∧ (ω n).2 = t}
  have hae : ∀ᵐ ω ∂ρ, ω ∈ S := by
    filter_upwards [hrec.ae_forall_infinite_setOf_eq (Measure.dirac (i, j))] with ω hω m
    obtain ⟨n, hn_eq, hmn⟩ := (hω (t, t)).exists_gt m
    exact ⟨n, hmn.le, Prod.ext_iff.mp hn_eq⟩
  have hcompl : ρ Sᶜ = 0 := ae_iff.mp hae
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = ρ Set.univ := measure_univ.symm
    _ = ρ (S ∪ Sᶜ) := by rw [Set.union_compl_self]
    _ ≤ ρ S + ρ Sᶜ := measure_union_le S Sᶜ
    _ = ρ S := by rw [hcompl, add_zero]

end ProductChain

/-! ### 2. Diagonal hitting time, target-state stuck process, and cylinder equivalence -/

section DiagonalHittingAndKarandikarStick

/-- First common visit time $\tau(\omega) = \inf\{n \in \mathbb{N} \mid X_n(\omega) = t \land
Y_n(\omega) = t\}$ to a fixed target state $t \in \Omega$ in $\mathbb{N}_\infty$. -/
noncomputable def diagonalHitTime {Ω : Type*} (t : Ω) (ω : ℕ → Ω × Ω) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : (ω n).1 = t ∧ (ω n).2 = t), (n : ℕ∞)

/-- Definitional unfolding of `diagonalHitTime`. -/
lemma diagonalHitTime_def {Ω : Type*} (t : Ω) :
    diagonalHitTime t = fun ω : ℕ → Ω × Ω ↦
      ⨅ (n : ℕ) (_ : (ω n).1 = t ∧ (ω n).2 = t), (n : ℕ∞) := rfl

/-- Pointwise evaluation of `diagonalHitTime`. -/
@[simp, grind =]
lemma diagonalHitTime_apply {Ω : Type*} (t : Ω) (ω : ℕ → Ω × Ω) :
    diagonalHitTime t ω = ⨅ (n : ℕ) (_ : (ω n).1 = t ∧ (ω n).2 = t), (n : ℕ∞) := rfl

/-- Characterization of `diagonalHitTime t ω = m` for a finite natural number $m$. -/
theorem diagonalHitTime_eq_coe_iff {Ω : Type*} (t : Ω) (ω : ℕ → Ω × Ω) (m : ℕ) :
    diagonalHitTime t ω = (m : ℕ∞) ↔
      ((ω m).1 = t ∧ (ω m).2 = t) ∧ ∀ k < m, ¬ ((ω k).1 = t ∧ (ω k).2 = t) := by
  classical
  rw [diagonalHitTime_apply]
  refine ⟨fun h ↦ ?_, fun ⟨hm, hlt⟩ ↦ ?_⟩
  · have hex : ∃ n : ℕ, (ω n).1 = t ∧ (ω n).2 = t := by
      by_contra hno
      have htop : (⨅ (n : ℕ) (_ : (ω n).1 = t ∧ (ω n).2 = t), (n : ℕ∞)) = ⊤ := by
        simp only [iInf_eq_top]
        exact fun n hn ↦ (hno ⟨n, hn⟩).elim
      rw [htop] at h
      exact (WithTop.coe_ne_top : (m : ℕ∞) ≠ ⊤) h.symm
    let n₀ := Nat.find hex
    have hn₀_spec : (ω n₀).1 = t ∧ (ω n₀).2 = t := Nat.find_spec hex
    have hn₀_eq : (n₀ : ℕ∞) = ⨅ (n : ℕ) (_ : (ω n).1 = t ∧ (ω n).2 = t), (n : ℕ∞) :=
      le_antisymm (le_iInf₂ fun n hn ↦ Nat.cast_le.mpr (Nat.find_min' hex hn))
        (iInf₂_le n₀ hn₀_spec)
    have hnm : n₀ = m := Nat.cast_injective (hn₀_eq.trans h)
    subst hnm
    exact ⟨hn₀_spec, fun k hk ↦ Nat.find_min hex hk⟩
  · exact le_antisymm (iInf₂_le m hm) (le_iInf₂ fun k hk ↦ Nat.cast_le.mpr (by
      by_contra hlt'
      exact hlt k (by omega) hk))

/-- Characterization of `(n : ℕ∞) < diagonalHitTime t ω`. -/
theorem lt_diagonalHitTime_iff {Ω : Type*} (t : Ω) (ω : ℕ → Ω × Ω) (n : ℕ) :
    (n : ℕ∞) < diagonalHitTime t ω ↔ ∀ k ≤ n, ¬ ((ω k).1 = t ∧ (ω k).2 = t) := by
  rw [diagonalHitTime_apply]
  refine ⟨fun h k hk hhit ↦ ?_, fun h ↦ ?_⟩
  · have hle := h.trans_le (iInf₂_le k hhit)
    rw [Nat.cast_lt] at hle
    omega
  · by_cases hex : ∃ k : ℕ, (ω k).1 = t ∧ (ω k).2 = t
    · classical
      let m := Nat.find hex
      have hm_eq : (m : ℕ∞) = ⨅ (k : ℕ) (_ : (ω k).1 = t ∧ (ω k).2 = t), (k : ℕ∞) :=
        le_antisymm (le_iInf₂ fun k hk ↦ Nat.cast_le.mpr (Nat.find_min' hex hk))
          (iInf₂_le m (Nat.find_spec hex))
      rw [← hm_eq, Nat.cast_lt]
      by_contra hle
      exact h m (by omega) (Nat.find_spec hex)
    · have htop : (⨅ (k : ℕ) (_ : (ω k).1 = t ∧ (ω k).2 = t), (k : ℕ∞)) = ⊤ := by
        simp only [iInf_eq_top]
        exact fun k hk ↦ (hex ⟨k, hk⟩).elim
      rw [htop]
      exact WithTop.coe_lt_top n

/-- Target-state stuck process: $Z_i = Y_i$ for $i \le \tau$ and $Z_i = X_i$ for $i > \tau$,
where $\tau$ is the first time $X_\tau = Y_\tau = t$. -/
noncomputable def karandikarStick {Ω : Type*} (t : Ω) (ω : ℕ → Ω × Ω) (i : ℕ) : Ω :=
  stickProcess (fun k w ↦ (w k).1) (fun k w ↦ (w k).2) (diagonalHitTime t) i ω

/-- Definitional unfolding of `karandikarStick`. -/
lemma karandikarStick_def {Ω : Type*} (t : Ω) :
    karandikarStick t =
      fun ω (i : ℕ) ↦ if (i : ℕ∞) ≤ diagonalHitTime t ω then (ω i).2 else (ω i).1 := rfl

/-- Pointwise evaluation of `karandikarStick`. -/
@[simp, grind =]
lemma karandikarStick_apply {Ω : Type*} (t : Ω) (ω : ℕ → Ω × Ω) (i : ℕ) :
    karandikarStick t ω i =
      if (i : ℕ∞) ≤ diagonalHitTime t ω then (ω i).2 else (ω i).1 := rfl

private lemma measurableSet_diagonalHitTime_eq {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (t : Ω) (m : ℕ) :
    MeasurableSet {ω : ℕ → Ω × Ω | diagonalHitTime t ω = (m : ℕ∞)} := by
  have hset : {ω : ℕ → Ω × Ω | diagonalHitTime t ω = (m : ℕ∞)} =
      {ω : ℕ → Ω × Ω | ((ω m).1 = t ∧ (ω m).2 = t)} ∩
        ⋂ k ∈ Finset.range m, {ω : ℕ → Ω × Ω | ¬ ((ω k).1 = t ∧ (ω k).2 = t)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, diagonalHitTime_eq_coe_iff, Set.mem_inter_iff,
      Set.mem_iInter, Finset.mem_range, not_and]
  rw [hset]
  refine (((measurable_fst.comp (measurable_pi_apply m)) (measurableSet_singleton t)).inter
    ((measurable_snd.comp (measurable_pi_apply m)) (measurableSet_singleton t))).inter
    (Finset.measurableSet_biInter _ fun k _ ↦
      (((measurable_fst.comp (measurable_pi_apply k)) (measurableSet_singleton t)).inter
        ((measurable_snd.comp (measurable_pi_apply k)) (measurableSet_singleton t))).compl)

private lemma measurableSet_lt_diagonalHitTime {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (t : Ω) (n : ℕ) :
    MeasurableSet {ω : ℕ → Ω × Ω | (n : ℕ∞) < diagonalHitTime t ω} := by
  have hset : {ω : ℕ → Ω × Ω | (n : ℕ∞) < diagonalHitTime t ω} =
      ⋂ k ∈ Finset.Iic n, {ω : ℕ → Ω × Ω | ¬ ((ω k).1 = t ∧ (ω k).2 = t)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, lt_diagonalHitTime_iff, Set.mem_iInter, Finset.mem_Iic, not_and]
  rw [hset]
  exact Finset.measurableSet_biInter _ fun k _ ↦
    (((measurable_fst.comp (measurable_pi_apply k)) (measurableSet_singleton t)).inter
      ((measurable_snd.comp (measurable_pi_apply k)) (measurableSet_singleton t))).compl

private lemma measurable_karandikarStick {Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (t : Ω) (k : ℕ) :
    Measurable (fun ω : ℕ → Ω × Ω ↦ karandikarStick t ω k) := by
  have hle_meas : MeasurableSet {ω : ℕ → Ω × Ω | (k : ℕ∞) ≤ diagonalHitTime t ω} := by
    rcases k with _ | k
    · have huniv : {ω : ℕ → Ω × Ω | ((0 : ℕ) : ℕ∞) ≤ diagonalHitTime t ω} = Set.univ := by
        ext; simp
      rw [huniv]; exact MeasurableSet.univ
    · have heq : {ω : ℕ → Ω × Ω | ((k + 1 : ℕ) : ℕ∞) ≤ diagonalHitTime t ω} =
          {ω : ℕ → Ω × Ω | (k : ℕ∞) < diagonalHitTime t ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        cases diagonalHitTime t ω using ENat.recTopCoe with
        | top => simp
        | coe m => simp only [Nat.cast_le, Nat.cast_lt]; omega
      rw [heq]
      exact measurableSet_lt_diagonalHitTime t k
  exact Measurable.ite hle_meas (measurable_snd.comp (measurable_pi_apply k))
    (measurable_fst.comp (measurable_pi_apply k))

private lemma prodMarkovChainLaw_map_fst {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (i j : Ω) :
    let hQ := isStochasticMatrix_prodTransitionMatrix hP hP
    let ρ := TauCeti.Probability.markovChainLaw (Measure.dirac (i, j))
      (Matrix.rowStochastic.toKernel hQ.toRowStochastic)
    ρ.map (fun ω k ↦ (ω k).1) =
      TauCeti.Probability.markovChainLaw (Measure.dirac i)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic) := by
  intro hQ ρ
  have h1 := MeasureTheory.Measure.markovChainLaw_map_fst_of_isCoupling
    (κ := Matrix.rowStochastic.toKernel hP.toRowStochastic)
    (κ' := Matrix.rowStochastic.toKernel hP.toRowStochastic)
    (η := Matrix.rowStochastic.toKernel hQ.toRowStochastic)
    (Measure.dirac (i, j))
    ((isFaithfulCoupling_iff_kernel_isCoupling hP hQ).mp
      (isFaithfulCoupling_prodTransitionMatrix hP))
  have hfst : (Measure.dirac (i, j)).fst = Measure.dirac i := by
    rw [Measure.fst, Measure.map_dirac' measurable_fst]
  rwa [hfst] at h1

private lemma prodMarkovChainLaw_map_snd {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (i j : Ω) :
    let hQ := isStochasticMatrix_prodTransitionMatrix hP hP
    let ρ := TauCeti.Probability.markovChainLaw (Measure.dirac (i, j))
      (Matrix.rowStochastic.toKernel hQ.toRowStochastic)
    ρ.map (fun ω k ↦ (ω k).2) =
      TauCeti.Probability.markovChainLaw (Measure.dirac j)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic) := by
  intro hQ ρ
  have h2 := MeasureTheory.Measure.markovChainLaw_map_snd_of_isCoupling
    (κ := Matrix.rowStochastic.toKernel hP.toRowStochastic)
    (κ' := Matrix.rowStochastic.toKernel hP.toRowStochastic)
    (η := Matrix.rowStochastic.toKernel hQ.toRowStochastic)
    (Measure.dirac (i, j))
    ((isFaithfulCoupling_iff_kernel_isCoupling hP hQ).mp
      (isFaithfulCoupling_prodTransitionMatrix hP))
  have hsnd : (Measure.dirac (i, j)).snd = Measure.dirac j := by
    rw [Measure.snd, Measure.map_dirac' measurable_snd]
  rwa [hsnd] at h2

private lemma markovChainLaw_dirac_eval_eq_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (x₀ k : Ω) (n : ℕ) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
      (Matrix.rowStochastic.toKernel hP.toRowStochastic)).real {ω : ℕ → Ω | ω n = k} =
      (P ^ n) x₀ k := by
  have hMC := isTimeHomogeneousMarkovChain_markovChainLaw_dirac hP x₀
  have hm0 : MeasurableSet {ω : ℕ → Ω | ω 0 = x₀} := by
    rw [show {ω : ℕ → Ω | ω 0 = x₀} = (fun ω : ℕ → Ω ↦ ω 0) ⁻¹' {x₀} from rfl]
    exact measurable_pi_apply 0 (measurableSet_singleton x₀)
  have hx0 : (TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
      (Matrix.rowStochastic.toKernel hP.toRowStochastic)) {ω | ω 0 = x₀} = 1 := by
    have h0 := congrArg (fun ν : Measure Ω ↦ ν {x₀})
      (TauCeti.Probability.markovChainLaw_map_eval_zero (Measure.dirac x₀)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic))
    rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton x₀)] at h0
    simpa [Set.preimage] using h0
  have hx0_ne : (TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
      (Matrix.rowStochastic.toKernel hP.toRowStochastic)) {ω | ω 0 = x₀} ≠ 0 := by
    rw [hx0]; exact one_ne_zero
  have hcond := hMC.cond_add_eq_pow_apply 0 n x₀ k hx0_ne
  rw [Measure.real_def, ProbabilityTheory.cond_apply hm0,
    ENNReal.toReal_mul, hx0, inv_one, ENNReal.toReal_one, one_mul, ← Measure.real_def] at hcond
  have hinter : {ω : ℕ → Ω | ω 0 = x₀} ∩ {ω : ℕ → Ω | ω (0 + n) = k} =ᵐ[
      TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic)]
      {ω : ℕ → Ω | ω n = k} := by
    filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
      (Matrix.rowStochastic.toKernel hP.toRowStochastic) x₀] with ω hω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, zero_add]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hω, h⟩⟩
  rw [measureReal_congr hinter] at hcond
  exact hcond

/-- Cylinder-event identity for `karandikarStick` and `diagonalHitTime = m`: for every
$n, m \in \mathbb{N}$ and path $w : \mathrm{Fin}(n + 1) \to \Omega$, the cylinder probabilities of
$(Y_0, \dots, Y_n)$ and $(Z_0, \dots, Z_n)$ intersected with $\{\tau = m\}$ coincide under the
independent product Markov chain started at $(i, j)$. -/
theorem prob_prefix_karandikarStick_and_tau_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (t i j : Ω)
    (n m : ℕ) (w : Fin (n + 1) → Ω) :
    let hQ := isStochasticMatrix_prodTransitionMatrix hP hP
    let ρ := TauCeti.Probability.markovChainLaw (Measure.dirac (i, j))
      (Matrix.rowStochastic.toKernel hQ.toRowStochastic)
    ρ.real {ω | (∀ k : Fin (n + 1), (ω k).2 = w k) ∧ diagonalHitTime t ω = (m : ℕ∞)} =
      ρ.real {ω | (∀ k : Fin (n + 1), karandikarStick t ω k = w k) ∧
        diagonalHitTime t ω = (m : ℕ∞)} := by
  intro hQ ρ
  by_cases hnm : n ≤ m
  · congr 1; ext ω
    simp only [Set.mem_ofPred_eq, and_congr_left_iff]
    intro hτ
    refine forall_congr' fun k ↦ ?_
    have hle : (k.val : ℕ∞) ≤ diagonalHitTime t ω := by
      rw [hτ, Nat.cast_le]; omega
    rw [karandikarStick_apply, ite_eq_left hle]
  · push Not at hnm
    let mFin : Fin (n + 1) := ⟨m, Nat.lt_succ_of_lt hnm⟩
    by_cases hmt : w mFin = t
    · have hρ_eq : ρ =
          ((TauCeti.Probability.markovChainLaw (Measure.dirac i)
              (Matrix.rowStochastic.toKernel hP.toRowStochastic)).prod
            (TauCeti.Probability.markovChainLaw (Measure.dirac j)
              (Matrix.rowStochastic.toKernel hP.toRowStochastic))).map
            (fun p k ↦ (p.1 k, p.2 k)) :=
        prodMarkovChainLaw_eq_map_prod hP i j
      set νX := TauCeti.Probability.markovChainLaw (Measure.dirac i)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic)
      set νY := TauCeti.Probability.markovChainLaw (Measure.dirac j)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic)
      let fzip : (ℕ → Ω) × (ℕ → Ω) → (ℕ → Ω × Ω) := fun p k ↦ (p.1 k, p.2 k)
      have hfzip : Measurable fzip :=
        measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).comp measurable_fst |>.prodMk
          ((measurable_pi_apply k).comp measurable_snd)
      let A_LHS : Set ((ℕ → Ω) × (ℕ → Ω)) :=
        fzip ⁻¹' {ω | (∀ k : Fin (n + 1), (ω k).2 = w k) ∧ diagonalHitTime t ω = (m : ℕ∞)}
      let A_RHS : Set ((ℕ → Ω) × (ℕ → Ω)) :=
        fzip ⁻¹' {ω | (∀ k : Fin (n + 1), karandikarStick t ω k = w k) ∧
          diagonalHitTime t ω = (m : ℕ∞)}
      have hLHS_real :
          ρ.real {ω | (∀ k : Fin (n + 1), (ω k).2 = w k) ∧ diagonalHitTime t ω = (m : ℕ∞)} =
            (νX.prod νY).real A_LHS := by
        rw [hρ_eq, Measure.real_def, Measure.map_apply hfzip _]
        · rfl
        · have hs : {ω : ℕ → Ω × Ω | ∀ k : Fin (n + 1), (ω k).2 = w k} =
              ⋂ k : Fin (n + 1), (fun ω : ℕ → Ω × Ω ↦ (ω k.val).2) ⁻¹' {w k} := by
            ext ω; simp
          have hmY : MeasurableSet
              {ω : ℕ → Ω × Ω | ∀ k : Fin (n + 1), (ω k).2 = w k} := by
            rw [hs]
            exact MeasurableSet.iInter fun k ↦
              (measurable_snd.comp (measurable_pi_apply k.val)) (measurableSet_singleton (w k))
          exact hmY.inter (measurableSet_diagonalHitTime_eq t m)
      have hRHS_real :
          ρ.real {ω | (∀ k : Fin (n + 1), karandikarStick t ω k = w k) ∧
            diagonalHitTime t ω = (m : ℕ∞)} = (νX.prod νY).real A_RHS := by
        rw [hρ_eq, Measure.real_def, Measure.map_apply hfzip _]
        · rfl
        · have hs : {ω : ℕ → Ω × Ω | ∀ k : Fin (n + 1), karandikarStick t ω k = w k} =
              ⋂ k : Fin (n + 1),
                (fun ω : ℕ → Ω × Ω ↦ karandikarStick t ω k.val) ⁻¹' {w k} := by
            ext ω; simp
          have hmZ : MeasurableSet
              {ω : ℕ → Ω × Ω | ∀ k : Fin (n + 1), karandikarStick t ω k = w k} := by
            rw [hs]
            exact MeasurableSet.iInter fun k ↦
              (measurable_karandikarStick t k.val) (measurableSet_singleton (w k))
          exact hmZ.inter (measurableSet_diagonalHitTime_eq t m)
      rw [hLHS_real, hRHS_real]
      let goodPairs : Finset ((Fin (m + 1) → Ω) × (Fin (m + 1) → Ω)) :=
        Finset.univ.filter fun uv ↦
          (uv.1 (Fin.last m) = t ∧ uv.2 (Fin.last m) = t) ∧
          (∀ k : Fin m, ¬ (uv.1 k.castSucc = t ∧ uv.2 k.castSucc = t)) ∧
          (∀ k : Fin (m + 1), uv.2 k = w ⟨k.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ k.isLt)
            (Nat.lt_succ_of_lt hnm)⟩)
      let tailSet : Set (ℕ → Ω) :=
        {z | ∀ k : Fin (n - m), z (m + k.val + 1) = w ⟨m + k.val + 1, by omega⟩}
      let rectX (u : Fin (m + 1) → Ω) : Set (ℕ → Ω) := {x | ∀ k : Fin (m + 1), x k = u k}
      let rectY (v : Fin (m + 1) → Ω) : Set (ℕ → Ω) := {y | ∀ k : Fin (m + 1), y k = v k}
      have hpart_LHS : A_LHS =
          ⋃ uv ∈ goodPairs, (rectX uv.1) ×ˢ (rectY uv.2 ∩ tailSet) := by
        ext ⟨x, y⟩
        simp only [A_LHS, fzip, Set.mem_preimage, Set.mem_ofPred_eq,
          diagonalHitTime_eq_coe_iff, Set.mem_iUnion, Set.mem_prod, Set.mem_inter_iff,
          goodPairs, Finset.mem_filter, Finset.mem_univ, true_and, rectX, rectY, tailSet]
        constructor
        · rintro ⟨hw, hhit, hmin⟩
          refine ⟨(fun k ↦ x k.val, fun k ↦ y k.val),
            ⟨⟨hhit.1, hhit.2⟩, fun k ↦ hmin k.val k.isLt,
              fun k ↦ hw ⟨k.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ k.isLt)
                (Nat.lt_succ_of_lt hnm)⟩⟩,
            fun _ ↦ rfl, ⟨fun _ ↦ rfl, fun k ↦ hw ⟨m + k.val + 1, by omega⟩⟩⟩
        · rintro ⟨⟨u, v⟩, ⟨⟨hut, hvt⟩, huv_min, hvw⟩, hx, hy, hy_tail⟩
          refine ⟨fun k ↦ ?_, ⟨(hx (Fin.last m)).trans hut, (hy (Fin.last m)).trans hvt⟩,
            fun k hk ↦ ?_⟩
          · by_cases hkm : k.val ≤ m
            · have hk1 : k.val < m + 1 := Nat.lt_succ_of_le hkm
              rw [hy ⟨k.val, hk1⟩]
              exact hvw ⟨k.val, hk1⟩
            · have hk_idx : m + (k.val - m - 1) + 1 = k.val := by omega
              have hk_lt : k.val - m - 1 < n - m := by omega
              simpa [hk_idx, Fin.ext_iff] using hy_tail ⟨k.val - m - 1, hk_lt⟩
          · rw [hx ⟨k, Nat.lt_succ_of_lt hk⟩, hy ⟨k, Nat.lt_succ_of_lt hk⟩]
            exact huv_min ⟨k, hk⟩
      have hpart_RHS : A_RHS =
          ⋃ uv ∈ goodPairs, (rectX uv.1 ∩ tailSet) ×ˢ (rectY uv.2) := by
        ext ⟨x, y⟩
        simp only [A_RHS, fzip, Set.mem_preimage, Set.mem_ofPred_eq,
          diagonalHitTime_eq_coe_iff, Set.mem_iUnion, Set.mem_prod, Set.mem_inter_iff,
          goodPairs, Finset.mem_filter, Finset.mem_univ, true_and, rectX, rectY, tailSet]
        constructor
        · rintro ⟨hw, hhit, hmin⟩
          have hτ : diagonalHitTime t (fzip (x, y)) = (m : ℕ∞) :=
            (diagonalHitTime_eq_coe_iff t (fzip (x, y)) m).mpr ⟨hhit, hmin⟩
          refine ⟨(fun k ↦ x k.val, fun k ↦ y k.val),
            ⟨⟨hhit.1, hhit.2⟩, fun k ↦ hmin k.val k.isLt, fun k ↦ ?_⟩,
            ⟨fun _ ↦ rfl, fun k ↦ ?_⟩, fun _ ↦ rfl⟩
          · have hle : (k.val : ℕ∞) ≤ diagonalHitTime t (fzip (x, y)) := by
              rw [hτ, Nat.cast_le]; exact Nat.le_of_lt_succ k.isLt
            have hzk := hw ⟨k.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ k.isLt)
              (Nat.lt_succ_of_lt hnm)⟩
            rwa [karandikarStick_apply, ite_eq_left hle] at hzk
          · have hlt : diagonalHitTime t (fzip (x, y)) < ((m + k.val + 1 : ℕ) : ℕ∞) := by
              rw [hτ, Nat.cast_lt]; omega
            have hzk := hw ⟨m + k.val + 1, by omega⟩
            rwa [karandikarStick_apply, ite_eq_right hlt.not_ge] at hzk
        · rintro ⟨⟨u, v⟩, ⟨⟨hut, hvt⟩, huv_min, hvw⟩, ⟨hx, hx_tail⟩, hy⟩
          have hτ : diagonalHitTime t (fzip (x, y)) = (m : ℕ∞) :=
            (diagonalHitTime_eq_coe_iff t (fzip (x, y)) m).mpr
              ⟨⟨(hx (Fin.last m)).trans hut, (hy (Fin.last m)).trans hvt⟩,
               fun k hk ↦ by
                 dsimp [fzip]
                 rw [hx ⟨k, Nat.lt_succ_of_lt hk⟩, hy ⟨k, Nat.lt_succ_of_lt hk⟩]
                 exact huv_min ⟨k, hk⟩⟩
          refine ⟨fun k ↦ ?_, ⟨(hx (Fin.last m)).trans hut, (hy (Fin.last m)).trans hvt⟩,
            fun k hk ↦ ?_⟩
          · by_cases hkm : k.val ≤ m
            · have hle : (k.val : ℕ∞) ≤ diagonalHitTime t (fzip (x, y)) := by
                rw [hτ, Nat.cast_le]; exact hkm
              rw [karandikarStick_apply, ite_eq_left hle]
              dsimp [fzip]
              rw [hy ⟨k.val, Nat.lt_succ_of_le hkm⟩]
              exact hvw ⟨k.val, Nat.lt_succ_of_le hkm⟩
            · have hlt : diagonalHitTime t (fzip (x, y)) < (k.val : ℕ∞) := by
                rw [hτ, Nat.cast_lt]; omega
              rw [karandikarStick_apply, ite_eq_right hlt.not_ge]
              dsimp [fzip]
              have hk_idx : m + (k.val - m - 1) + 1 = k.val := by omega
              have hk_lt : k.val - m - 1 < n - m := by omega
              simpa [hk_idx, Fin.ext_iff] using hx_tail ⟨k.val - m - 1, hk_lt⟩
          · rw [hx ⟨k, Nat.lt_succ_of_lt hk⟩, hy ⟨k, Nat.lt_succ_of_lt hk⟩]
            exact huv_min ⟨k, hk⟩
      have hmeas_rectX (u : Fin (m + 1) → Ω) : MeasurableSet (rectX u) := by
        have hs : rectX u = ⋂ k : Fin (m + 1), (fun x : ℕ → Ω ↦ x k.val) ⁻¹' {u k} := by
          ext x; simp [rectX]
        rw [hs]
        exact MeasurableSet.iInter fun k ↦ measurable_pi_apply k.val (measurableSet_singleton (u k))
      have hmeas_rectY (v : Fin (m + 1) → Ω) : MeasurableSet (rectY v) := by
        have hs : rectY v = ⋂ k : Fin (m + 1), (fun y : ℕ → Ω ↦ y k.val) ⁻¹' {v k} := by
          ext y; simp [rectY]
        rw [hs]
        exact MeasurableSet.iInter fun k ↦ measurable_pi_apply k.val (measurableSet_singleton (v k))
      have hmeas_tail : MeasurableSet tailSet := by
        have hs : tailSet = ⋂ k : Fin (n - m),
            (fun z : ℕ → Ω ↦ z (m + k.val + 1)) ⁻¹' {w ⟨m + k.val + 1, by omega⟩} := by
          ext z; simp [tailSet]
        rw [hs]
        exact MeasurableSet.iInter fun k ↦
          measurable_pi_apply (m + k.val + 1) (measurableSet_singleton _)
      have hdisj_LHS : Set.PairwiseDisjoint
          (goodPairs : Set ((Fin (m + 1) → Ω) × (Fin (m + 1) → Ω)))
          fun uv ↦ (rectX uv.1) ×ˢ (rectY uv.2 ∩ tailSet) := by
        intro uv₁ _ uv₂ _ hne
        refine Set.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 ↦ hne ?_
        ext k
        · exact (h1.1 k).symm.trans (h2.1 k)
        · exact (h1.2.1 k).symm.trans (h2.2.1 k)
      have hdisj_RHS : Set.PairwiseDisjoint
          (goodPairs : Set ((Fin (m + 1) → Ω) × (Fin (m + 1) → Ω)))
          fun uv ↦ (rectX uv.1 ∩ tailSet) ×ˢ (rectY uv.2) := by
        intro uv₁ _ uv₂ _ hne
        refine Set.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 ↦ hne ?_
        ext k
        · exact (h1.1.1 k).symm.trans (h2.1.1 k)
        · exact (h1.2 k).symm.trans (h2.2 k)
      rw [hpart_LHS, hpart_RHS,
        measureReal_biUnion_finset hdisj_LHS (fun uv _ ↦ (hmeas_rectX uv.1).prod
          ((hmeas_rectY uv.2).inter hmeas_tail)),
        measureReal_biUnion_finset hdisj_RHS (fun uv _ ↦ ((hmeas_rectX uv.1).inter hmeas_tail).prod
          (hmeas_rectY uv.2))]
      refine Finset.sum_congr rfl fun uv huv ↦ ?_
      have hut : uv.1 (Fin.last m) = t := (Finset.mem_filter.mp huv).2.1.1
      have hvt : uv.2 (Fin.last m) = t := (Finset.mem_filter.mp huv).2.1.2
      have hMC_X := isTimeHomogeneousMarkovChain_markovChainLaw_dirac hP i
      have hMC_Y := isTimeHomogeneousMarkovChain_markovChainLaw_dirac hP j
      have htail_factor :
          ∀ (Z₀ : Ω),
            IsTimeHomogeneousMarkovChain
              (TauCeti.Probability.markovChainLaw (Measure.dirac Z₀)
                (Matrix.rowStochastic.toKernel hP.toRowStochastic))
              (fun k (x : ℕ → Ω) ↦ x k) P →
            ∀ (u : Fin (m + 1) → Ω),
            u (Fin.last m) = t →
            (TauCeti.Probability.markovChainLaw (Measure.dirac Z₀)
              (Matrix.rowStochastic.toKernel hP.toRowStochastic)).real
              (rectX u ∩ tailSet) =
              (TauCeti.Probability.markovChainLaw (Measure.dirac Z₀)
                (Matrix.rowStochastic.toKernel hP.toRowStochastic)).real (rectX u) *
                (P t (w ⟨m + 1, by omega⟩) *
                  ∏ k : Fin (n - m - 1),
                    P (w ⟨m + k.val + 1, by omega⟩) (w ⟨m + k.val + 2, by omega⟩)) := by
        intro Z₀ hMC u hu_t
        let full : Fin (n + 1) → Ω := fun k ↦
          if hk : k.val ≤ m then u ⟨k.val, Nat.lt_succ_of_le hk⟩ else w k
        have hinter_eq : rectX u ∩ tailSet = {x | ∀ k : Fin (n + 1), x k = full k} := by
          ext x
          simp only [rectX, tailSet, Set.mem_inter_iff, Set.mem_ofPred_eq, full]
          refine ⟨fun ⟨hx₁, hx₂⟩ k ↦ ?_, fun hx ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩
          · by_cases hk : k.val ≤ m
            · simp only [hk, ↓reduceDIte]; exact hx₁ ⟨k.val, Nat.lt_succ_of_le hk⟩
            · simp only [hk, ↓reduceDIte]
              have heq_idx : m + (k.val - m - 1) + 1 = k.val := by omega
              simpa [heq_idx, Fin.ext_iff] using hx₂ ⟨k.val - m - 1, by omega⟩
          · have hk := hx ⟨k.val, by omega⟩
            have hkm : k.val ≤ m := Nat.le_of_lt_succ k.isLt
            simpa [hkm, Fin.ext_iff] using hk
          · have hk := hx ⟨m + k.val + 1, by omega⟩
            have hnot : ¬ (m + k.val + 1 ≤ m) := by omega
            simpa [hnot, Fin.ext_iff] using hk
        rw [hinter_eq, hMC.cylinder_eq_mul_prod n full, hMC.cylinder_eq_mul_prod m u]
        have hfull0 : full 0 = u 0 := by simp [full]
        have hlen2 : m + (1 + (n - m - 1)) = n := by omega
        have hsplit_prod : ∏ k : Fin n, P (full k.castSucc) (full k.succ) =
            (∏ k : Fin m, P (u k.castSucc) (u k.succ)) *
            (P t (w ⟨m + 1, by omega⟩) *
              ∏ k : Fin (n - m - 1),
                P (w ⟨m + k.val + 1, by omega⟩) (w ⟨m + k.val + 2, by omega⟩)) := by
          have hfin_eq : ∏ k : Fin n, P (full k.castSucc) (full k.succ) =
              ∏ k : Fin (m + (1 + (n - m - 1))),
                P (full (Fin.cast hlen2 k).castSucc) (full (Fin.cast hlen2 k).succ) :=
            (Equiv.prod_comp (finCongr hlen2) _).symm
          rw [hfin_eq, Fin.prod_univ_add, Fin.prod_univ_add]
          congr 1
          · refine Finset.prod_congr rfl fun k _ ↦ ?_
            have hk1 : (Fin.cast hlen2 (Fin.castAdd (1 + (n - m - 1)) k)).castSucc.val ≤ m := by
              simp only [Fin.val_castSucc, Fin.val_cast, Fin.val_castAdd]
              omega
            have hk2 : (Fin.cast hlen2 (Fin.castAdd (1 + (n - m - 1)) k)).succ.val ≤ m := by
              simp only [Fin.val_succ, Fin.val_cast, Fin.val_castAdd]
              omega
            simp only [full, hk1, ↓reduceDIte, hk2]
            rfl
          · rw [Fin.prod_univ_one]
            congr 1
            · have hm1 : (Fin.cast hlen2
                  (Fin.natAdd m (Fin.castAdd (n - m - 1) 0))).castSucc.val ≤ m := by
                simp
              have hm2 : ¬ ((Fin.cast hlen2
                  (Fin.natAdd m (Fin.castAdd (n - m - 1) 0))).succ.val ≤ m) := by
                simp
              simp only [full, hm1, ↓reduceDIte, hm2]
              rw [show (⟨(Fin.cast hlen2
                  (Fin.natAdd m (Fin.castAdd (n - m - 1) 0))).castSucc.val,
                  Nat.lt_succ_of_le hm1⟩ : Fin (m + 1)) = Fin.last m from Fin.ext (by simp), hu_t]
              exact congrArg (fun idx ↦ P t (w idx)) (Fin.ext (by dsimp))
            · refine Finset.prod_congr rfl fun k _ ↦ ?_
              have h1 : ¬ ((Fin.cast hlen2 (Fin.natAdd m (Fin.natAdd 1 k))).castSucc.val ≤ m) := by
                simp only [Fin.val_castSucc, Fin.val_cast, Fin.val_natAdd]
                omega
              have h2 : ¬ ((Fin.cast hlen2 (Fin.natAdd m (Fin.natAdd 1 k))).succ.val ≤ m) := by
                simp only [Fin.val_succ, Fin.val_cast, Fin.val_natAdd]
                omega
              simp only [full, h1, ↓reduceDIte, h2]
              have idx1 : (Fin.cast hlen2 (Fin.natAdd m (Fin.natAdd 1 k))).castSucc =
                  ⟨m + k.val + 1, by omega⟩ := by ext; simp; omega
              have idx2 : (Fin.cast hlen2 (Fin.natAdd m (Fin.natAdd 1 k))).succ =
                  ⟨m + k.val + 2, by omega⟩ := by ext; simp; omega
              rw [idx1, idx2]
        rw [hfull0, hsplit_prod]; ring
      rw [Measure.real_def, Measure.real_def, Measure.prod_prod, Measure.prod_prod,
        ENNReal.toReal_mul, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
        ← Measure.real_def, ← Measure.real_def]
      have hX_f := htail_factor i hMC_X uv.1 hut
      have hY_f := htail_factor j hMC_Y uv.2 hvt
      change νX.real (rectX uv.1) * νY.real (rectY uv.2 ∩ tailSet) =
        νX.real (rectX uv.1 ∩ tailSet) * νY.real (rectY uv.2)
      rw [hX_f, hY_f]
      ring
    · have hlhs0 : {ω : ℕ → Ω × Ω | (∀ k : Fin (n + 1), (ω k).2 = w k) ∧
          diagonalHitTime t ω = (m : ℕ∞)} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hw hτ
        have hm_hit := ((diagonalHitTime_eq_coe_iff t ω m).mp hτ).1.2
        exact hmt ((hw mFin).symm.trans hm_hit)
      have hrhs0 : {ω : ℕ → Ω × Ω | (∀ k : Fin (n + 1), karandikarStick t ω k = w k) ∧
          diagonalHitTime t ω = (m : ℕ∞)} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hw hτ
        have hm_hit := ((diagonalHitTime_eq_coe_iff t ω m).mp hτ).1.2
        have hz := hw mFin
        have hle : ((mFin : ℕ) : ℕ∞) ≤ diagonalHitTime t ω := by rw [hτ]
        rw [karandikarStick_apply, ite_eq_left hle] at hz
        exact hmt (hz.symm.trans hm_hit)
      rw [hlhs0, hrhs0, measureReal_empty]

/-- Cylinder-distribution equality: under the independent product Markov chain started at $(i, j)$,
the stuck process $Z_n = \mathrm{karandikarStick}\,t\,\omega\,n$ has the exact same
finite-dimensional cylinder probabilities as the second coordinate process $Y$. -/
theorem prefixLaw_karandikarStick_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (t i j : Ω)
    (n : ℕ) (w : Fin (n + 1) → Ω) :
    let hQ := isStochasticMatrix_prodTransitionMatrix hP hP
    let ρ := TauCeti.Probability.markovChainLaw (Measure.dirac (i, j))
      (Matrix.rowStochastic.toKernel hQ.toRowStochastic)
    ρ.real {ω | ∀ k : Fin (n + 1), (ω k).2 = w k} =
      ρ.real {ω | ∀ k : Fin (n + 1), karandikarStick t ω k = w k} := by
  intro hQ ρ
  let SY : Set (ℕ → Ω × Ω) := {ω | ∀ k : Fin (n + 1), (ω k).2 = w k}
  let SZ : Set (ℕ → Ω × Ω) := {ω | ∀ k : Fin (n + 1), karandikarStick t ω k = w k}
  let E_m (m : ℕ) : Set (ℕ → Ω × Ω) := {ω | diagonalHitTime t ω = (m : ℕ∞)}
  let E_gt : Set (ℕ → Ω × Ω) := {ω | (n : ℕ∞) < diagonalHitTime t ω}
  have hmeas_SY : MeasurableSet SY := by
    have hs : SY = ⋂ k : Fin (n + 1), (fun ω : ℕ → Ω × Ω ↦ (ω k.val).2) ⁻¹' {w k} := by
      ext ω; simp [SY]
    rw [hs]
    exact MeasurableSet.iInter fun k ↦
      (measurable_snd.comp (measurable_pi_apply k.val)) (measurableSet_singleton (w k))
  have hmeas_SZ : MeasurableSet SZ := by
    have hs : SZ = ⋂ k : Fin (n + 1),
        (fun ω : ℕ → Ω × Ω ↦ karandikarStick t ω k.val) ⁻¹' {w k} := by
      ext ω; simp [SZ]
    rw [hs]
    exact MeasurableSet.iInter fun k ↦
      (measurable_karandikarStick t k.val) (measurableSet_singleton (w k))
  have hmeas_Em (m : ℕ) : MeasurableSet (E_m m) := measurableSet_diagonalHitTime_eq t m
  have hmeas_Egt : MeasurableSet E_gt := measurableSet_lt_diagonalHitTime t n
  have hpart_univ : (⋃ m ∈ Finset.range (n + 1), E_m m) ∪ E_gt = Set.univ := by
    ext ω
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, Set.mem_univ, iff_true]
    cases hτ : diagonalHitTime t ω using ENat.recTopCoe with
    | top =>
      right
      change (n : ℕ∞) < diagonalHitTime t ω
      rw [hτ]
      exact WithTop.coe_lt_top n
    | coe m =>
      by_cases hm : m < n + 1
      · left; exact ⟨m, hm, hτ⟩
      · right
        change (n : ℕ∞) < diagonalHitTime t ω
        rw [hτ, Nat.cast_lt]
        omega
  have hdisj_Em (S : Set (ℕ → Ω × Ω)) :
      Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ) (fun m ↦ S ∩ E_m m) := by
    intro m₁ _ m₂ _ hne
    refine Set.disjoint_left.mpr fun ω ⟨_, h1⟩ ⟨_, h2⟩ ↦ ?_
    exact hne (Nat.cast_injective (h1.symm.trans h2))
  have hdisj_gt (S : Set (ℕ → Ω × Ω)) :
      Disjoint (⋃ m ∈ Finset.range (n + 1), (S ∩ E_m m)) (S ∩ E_gt) := by
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff] at h1 h2
    obtain ⟨m, hm, _, hτm⟩ := h1
    rcases h2 with ⟨_, hgt⟩
    change diagonalHitTime t ω = (m : ℕ∞) at hτm
    change (n : ℕ∞) < diagonalHitTime t ω at hgt
    rw [hτm, Nat.cast_lt] at hgt
    omega
  have hsplit (S : Set (ℕ → Ω × Ω)) (hS : MeasurableSet S) :
      ρ.real S = (∑ m ∈ Finset.range (n + 1), ρ.real (S ∩ E_m m)) + ρ.real (S ∩ E_gt) := by
    have hunion : S = (⋃ m ∈ Finset.range (n + 1), (S ∩ E_m m)) ∪ (S ∩ E_gt) := by
      ext ω
      have hu : ω ∈ (⋃ m ∈ Finset.range (n + 1), E_m m) ∪ E_gt := by rw [hpart_univ]; trivial
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff] at hu ⊢
      constructor
      · intro hω
        rcases hu with ⟨m, hm, hEm⟩ | hEgt
        · exact Or.inl ⟨m, hm, hω, hEm⟩
        · exact Or.inr ⟨hω, hEgt⟩
      · rintro (⟨m, _, hω, _⟩ | ⟨hω, _⟩) <;> exact hω
    conv_lhs => rw [hunion]
    rw [measureReal_union (hdisj_gt S) (hS.inter hmeas_Egt)
      (measure_ne_top _ _) (measure_ne_top _ _),
      measureReal_biUnion_finset (hdisj_Em S) (fun m _ ↦ hS.inter (hmeas_Em m))]
  have hgt_eq : SY ∩ E_gt = SZ ∩ E_gt := by
    ext ω
    simp only [Set.mem_inter_iff, SY, SZ, E_gt, and_congr_left_iff]
    intro hτ
    refine forall_congr' fun k ↦ ?_
    have hle : (k.val : ℕ∞) ≤ diagonalHitTime t ω :=
      le_trans (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)) hτ.le
    rw [karandikarStick_apply, ite_eq_left hle]
  rw [hsplit SY hmeas_SY, hsplit SZ hmeas_SZ, hgt_eq]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ prob_prefix_karandikarStick_and_tau_eq hP t i j n m w

/-- Markov property of the target-state stuck process: under the independent product Markov chain
started at $(i, j)$, the stuck process `fun k ω ↦ karandikarStick t ω k` is a time-homogeneous
Markov chain with transition matrix $P$. -/
theorem isTimeHomogeneousMarkovChain_karandikarStick {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (t i j : Ω) :
    let hQ := isStochasticMatrix_prodTransitionMatrix hP hP
    let ρ := TauCeti.Probability.markovChainLaw (Measure.dirac (i, j))
      (Matrix.rowStochastic.toKernel hQ.toRowStochastic)
    IsTimeHomogeneousMarkovChain ρ (fun k ω ↦ karandikarStick t ω k) P := by
  intro hQ ρ
  have hY_chain : IsTimeHomogeneousMarkovChain ρ (fun k ω ↦ (ω k).2) P := by
    refine ⟨hP, fun k ↦ measurable_snd.comp (measurable_pi_apply k), ?_⟩
    intro n w
    have hlaw_snd := prodMarkovChainLaw_map_snd hP i j
    have hMC_Y := isTimeHomogeneousMarkovChain_markovChainLaw_dirac hP j
    have hcyl := hMC_Y.cylinder_succ n w
    have hmap_Y : Measurable (fun (ω : ℕ → Ω × Ω) (k : ℕ) ↦ (ω k).2) :=
      measurable_pi_iff.mpr fun k ↦ measurable_snd.comp (measurable_pi_apply k)
    have hset₁ : {ω : ℕ → Ω × Ω | ∀ k : Fin (n + 2), (ω k).2 = w k} =
        (fun ω k ↦ (ω k).2) ⁻¹' {ω : ℕ → Ω | ∀ k : Fin (n + 2), ω k = w k} := rfl
    have hset₂ : {ω : ℕ → Ω × Ω | ∀ k : Fin (n + 1), (ω k.castSucc).2 = w k.castSucc} =
        (fun ω k ↦ (ω k).2) ⁻¹' {ω : ℕ → Ω | ∀ k : Fin (n + 1), ω k.castSucc = w k.castSucc} :=
      rfl
    have hm₁ : MeasurableSet {ω : ℕ → Ω | ∀ k : Fin (n + 2), ω k = w k} := by
      have hs : {ω : ℕ → Ω | ∀ k : Fin (n + 2), ω k = w k} =
          ⋂ k : Fin (n + 2), (fun ω : ℕ → Ω ↦ ω k.val) ⁻¹' {w k} := by
        ext ω; simp
      rw [hs]
      exact MeasurableSet.iInter fun k ↦ measurable_pi_apply k.val (measurableSet_singleton (w k))
    have hm₂ : MeasurableSet {ω : ℕ → Ω | ∀ k : Fin (n + 1), ω k.castSucc = w k.castSucc} := by
      have hs : {ω : ℕ → Ω | ∀ k : Fin (n + 1), ω k.castSucc = w k.castSucc} =
          ⋂ k : Fin (n + 1), (fun ω : ℕ → Ω ↦ ω k.castSucc.val) ⁻¹' {w k.castSucc} := by
        ext ω; simp
      rw [hs]
      exact MeasurableSet.iInter fun k ↦
        measurable_pi_apply k.castSucc.val (measurableSet_singleton (w k.castSucc))
    have hev₁ : ρ.real {ω : ℕ → Ω × Ω | ∀ k : Fin (n + 2), (ω k).2 = w k} =
        (TauCeti.Probability.markovChainLaw (Measure.dirac j)
          (Matrix.rowStochastic.toKernel hP.toRowStochastic)).real
          {ω : ℕ → Ω | ∀ k : Fin (n + 2), ω k = w k} := by
      rw [← hlaw_snd, Measure.real_def, Measure.real_def, hset₁, Measure.map_apply hmap_Y hm₁]
    have hev₂ : ρ.real {ω : ℕ → Ω × Ω | ∀ k : Fin (n + 1), (ω k.castSucc).2 = w k.castSucc} =
        (TauCeti.Probability.markovChainLaw (Measure.dirac j)
          (Matrix.rowStochastic.toKernel hP.toRowStochastic)).real
          {ω : ℕ → Ω | ∀ k : Fin (n + 1), ω k.castSucc = w k.castSucc} := by
      rw [← hlaw_snd, Measure.real_def, Measure.real_def, hset₂, Measure.map_apply hmap_Y hm₂]
    rw [hev₁, hev₂]
    exact hcyl
  refine ⟨hP, fun k ↦ measurable_karandikarStick t k, fun n w ↦ ?_⟩
  have h1 := prefixLaw_karandikarStick_eq hP t i j (n + 1) w
  have h2 := prefixLaw_karandikarStick_eq hP t i j n (fun k ↦ w k.castSucc)
  have hset_eq : {ω : ℕ → Ω × Ω | ∀ k : Fin (n + 1), (ω k.castSucc).2 = w k.castSucc} =
      {ω : ℕ → Ω × Ω | ∀ k : Fin (n + 1), (ω k).2 = w k.castSucc} := by
    ext ω
    refine forall_congr' fun k ↦ ?_
    simp [Fin.val_castSucc]
  have hset_eq_Z :
      {ω : ℕ → Ω × Ω | ∀ k : Fin (n + 1), karandikarStick t ω k.castSucc = w k.castSucc} =
      {ω : ℕ → Ω × Ω | ∀ k : Fin (n + 1), karandikarStick t ω k = w k.castSucc} := by
    ext ω
    refine forall_congr' fun k ↦ ?_
    simp [Fin.val_castSucc]
  rw [← h1, hset_eq_Z, ← h2, ← hset_eq]
  exact hY_chain.cylinder_succ n w

/-- Marginal-distribution equality at every step $n \in \mathbb{N}$: under the independent product
chain started at $(i, j)$, $\mathbb{P}_{i,j}(Z_n = k) = \mathbb{P}_{i,j}(Y_n = k) = P^n(j, k)$. -/
theorem prob_karandikarStick_eq_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (t i j k : Ω) (n : ℕ) :
    let hQ := isStochasticMatrix_prodTransitionMatrix hP hP
    let ρ := TauCeti.Probability.markovChainLaw (Measure.dirac (i, j))
      (Matrix.rowStochastic.toKernel hQ.toRowStochastic)
    ρ.real {ω | karandikarStick t ω n = k} = (P ^ n) j k := by
  intro hQ ρ
  let S : Finset (Fin (n + 1) → Ω) := Finset.univ.filter fun w ↦ w (Fin.last n) = k
  have hpartY : {ω : ℕ → Ω × Ω | (ω n).2 = k} =
      ⋃ w ∈ S, {ω | ∀ m : Fin (n + 1), (ω m).2 = w m} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hn ↦ ⟨fun m ↦ (ω m).2, hn, fun _ ↦ rfl⟩,
      fun ⟨w, hwk, hw⟩ ↦ (hw (Fin.last n)).trans hwk⟩
  have hpartZ : {ω : ℕ → Ω × Ω | karandikarStick t ω n = k} =
      ⋃ w ∈ S, {ω | ∀ m : Fin (n + 1), karandikarStick t ω m = w m} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hn ↦ ⟨fun m ↦ karandikarStick t ω m, hn, fun _ ↦ rfl⟩,
      fun ⟨w, hwk, hw⟩ ↦ (hw (Fin.last n)).trans hwk⟩
  have hdisjY : Set.PairwiseDisjoint (S : Set (Fin (n + 1) → Ω))
      fun w ↦ {ω : ℕ → Ω × Ω | ∀ m : Fin (n + 1), (ω m).2 = w m} :=
    fun w₁ _ w₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne (funext fun m ↦ (h1 m).symm.trans (h2 m))
  have hdisjZ : Set.PairwiseDisjoint (S : Set (Fin (n + 1) → Ω))
      fun w ↦ {ω : ℕ → Ω × Ω | ∀ m : Fin (n + 1), karandikarStick t ω m = w m} :=
    fun w₁ _ w₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne (funext fun m ↦ (h1 m).symm.trans (h2 m))
  have hmeasY (w : Fin (n + 1) → Ω) :
      MeasurableSet {ω : ℕ → Ω × Ω | ∀ m : Fin (n + 1), (ω m).2 = w m} := by
    have hs : {ω : ℕ → Ω × Ω | ∀ m : Fin (n + 1), (ω m).2 = w m} =
        ⋂ m : Fin (n + 1), (fun ω : ℕ → Ω × Ω ↦ (ω m.val).2) ⁻¹' {w m} := by
      ext ω; simp
    rw [hs]
    exact MeasurableSet.iInter fun m ↦
      (measurable_snd.comp (measurable_pi_apply m.val)) (measurableSet_singleton (w m))
  have hmeasZ (w : Fin (n + 1) → Ω) :
      MeasurableSet {ω : ℕ → Ω × Ω | ∀ m : Fin (n + 1), karandikarStick t ω m = w m} := by
    have hs : {ω : ℕ → Ω × Ω | ∀ m : Fin (n + 1), karandikarStick t ω m = w m} =
        ⋂ m : Fin (n + 1), (fun ω : ℕ → Ω × Ω ↦ karandikarStick t ω m.val) ⁻¹' {w m} := by
      ext ω; simp
    rw [hs]
    exact MeasurableSet.iInter fun m ↦
      (measurable_karandikarStick t m.val) (measurableSet_singleton (w m))
  have heq_prob : ρ.real {ω | karandikarStick t ω n = k} = ρ.real {ω | (ω n).2 = k} := by
    rw [hpartZ, hpartY, measureReal_biUnion_finset hdisjZ (fun w _ ↦ hmeasZ w),
      measureReal_biUnion_finset hdisjY (fun w _ ↦ hmeasY w)]
    refine Finset.sum_congr rfl fun w _ ↦ (prefixLaw_karandikarStick_eq hP t i j n w).symm
  rw [heq_prob]
  have hlaw_snd := prodMarkovChainLaw_map_snd hP i j
  have hmap_Y : Measurable (fun (ω : ℕ → Ω × Ω) (m : ℕ) ↦ (ω m).2) :=
    measurable_pi_iff.mpr fun m ↦ measurable_snd.comp (measurable_pi_apply m)
  have hset_Y : {ω : ℕ → Ω × Ω | (ω n).2 = k} =
      (fun ω m ↦ (ω m).2) ⁻¹' {ω : ℕ → Ω | ω n = k} := rfl
  have hm_Y : MeasurableSet {ω : ℕ → Ω | ω n = k} := by
    rw [show {ω : ℕ → Ω | ω n = k} = (fun ω : ℕ → Ω ↦ ω n) ⁻¹' {k} from rfl]
    exact measurable_pi_apply n (measurableSet_singleton k)
  have hev_map : ρ.real {ω : ℕ → Ω × Ω | (ω n).2 = k} =
      (TauCeti.Probability.markovChainLaw (Measure.dirac j)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic)).real {ω : ℕ → Ω | ω n = k} := by
    rw [← hlaw_snd, Measure.real_def, Measure.real_def, hset_Y, Measure.map_apply hmap_Y hm_Y]
  rw [hev_map]
  exact markovChainLaw_dirac_eval_eq_pow hP j k n

end DiagonalHittingAndKarandikarStick

/-! ### 3. Entrywise bound, column stabilization, and convergence to stationarity via coupling -/

section KarandikarConvergence

/-- Entrywise difference bound via independent coupling: for all states $i, j, k, t \in \Omega$
and step $n \ge 0$, $|(P^n)(i, k) - (P^n)(j, k)| \le \rho_{\mathbb{R}}\{n < \tau\}$ under the
independent product chain started at $(i, j)$, where $\tau = \mathrm{diagonalHitTime}\,t$. -/
theorem abs_pow_sub_pow_le_prob_tau_gt {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (t i j k : Ω) (n : ℕ) :
    let hQ := isStochasticMatrix_prodTransitionMatrix hP hP
    let ρ := TauCeti.Probability.markovChainLaw (Measure.dirac (i, j))
      (Matrix.rowStochastic.toKernel hQ.toRowStochastic)
    |(P ^ n) i k - (P ^ n) j k| ≤ ρ.real {ω | (n : ℕ∞) < diagonalHitTime t ω} := by
  intro hQ ρ
  have hX_prob : ρ.real {ω | (ω n).1 = k} = (P ^ n) i k := by
    have hlaw_fst := prodMarkovChainLaw_map_fst hP i j
    have hmap_X : Measurable (fun (ω : ℕ → Ω × Ω) (m : ℕ) ↦ (ω m).1) :=
      measurable_pi_iff.mpr fun m ↦ measurable_fst.comp (measurable_pi_apply m)
    have hset_X : {ω : ℕ → Ω × Ω | (ω n).1 = k} =
        (fun ω m ↦ (ω m).1) ⁻¹' {ω : ℕ → Ω | ω n = k} := rfl
    have hm_X : MeasurableSet {ω : ℕ → Ω | ω n = k} := by
      rw [show {ω : ℕ → Ω | ω n = k} = (fun ω : ℕ → Ω ↦ ω n) ⁻¹' {k} from rfl]
      exact measurable_pi_apply n (measurableSet_singleton k)
    have hev : ρ.real {ω : ℕ → Ω × Ω | (ω n).1 = k} =
        (TauCeti.Probability.markovChainLaw (Measure.dirac i)
          (Matrix.rowStochastic.toKernel hP.toRowStochastic)).real {ω : ℕ → Ω | ω n = k} := by
      rw [← hlaw_fst, Measure.real_def, Measure.real_def, hset_X, Measure.map_apply hmap_X hm_X]
    rw [hev]
    exact markovChainLaw_dirac_eval_eq_pow hP i k n
  have hZ_prob : ρ.real {ω | karandikarStick t ω n = k} = (P ^ n) j k :=
    prob_karandikarStick_eq_pow hP t i j k n
  have hX_meas : Measurable (fun ω : ℕ → Ω × Ω ↦ (ω n).1) :=
    measurable_fst.comp (measurable_pi_apply n)
  have hZ_meas : Measurable (fun ω : ℕ → Ω × Ω ↦ karandikarStick t ω n) :=
    measurable_karandikarStick t n
  let A := {ω : ℕ → Ω × Ω | (ω n).1 = k ∧ karandikarStick t ω n ≠ k}
  let B := {ω : ℕ → Ω × Ω | (ω n).1 = k ∧ karandikarStick t ω n = k}
  let C := {ω : ℕ → Ω × Ω | karandikarStick t ω n = k ∧ (ω n).1 ≠ k}
  have hmeasA : MeasurableSet A :=
    (hX_meas (measurableSet_singleton k)).inter (hZ_meas (measurableSet_singleton k)).compl
  have hmeasB : MeasurableSet B :=
    (hX_meas (measurableSet_singleton k)).inter (hZ_meas (measurableSet_singleton k))
  have hmeasC : MeasurableSet C :=
    (hZ_meas (measurableSet_singleton k)).inter (hX_meas (measurableSet_singleton k)).compl
  have hX_split : ρ.real {ω | (ω n).1 = k} = ρ.real A + ρ.real B := by
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun ω hA hB ↦ hA.2 hB.2
    have hunion : {ω : ℕ → Ω × Ω | (ω n).1 = k} = A ∪ B := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, A, B]; tauto
    rw [hunion, measureReal_union hdisj hmeasB]
  have hZ_split : ρ.real {ω | karandikarStick t ω n = k} = ρ.real B + ρ.real C := by
    have hdisj : Disjoint B C := Set.disjoint_left.mpr fun ω hB hC ↦ hC.2 hB.1
    have hunion : {ω : ℕ → Ω × Ω | karandikarStick t ω n = k} = B ∪ C := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, B, C]; tauto
    rw [hunion, measureReal_union hdisj hmeasC]
  have hdiff : (P ^ n) i k - (P ^ n) j k = ρ.real A - ρ.real C := by
    rw [← hX_prob, ← hZ_prob, hX_split, hZ_split]; ring
  have hAC_sub : A ∪ C ⊆ {ω : ℕ → Ω × Ω | (n : ℕ∞) < diagonalHitTime t ω} := by
    intro ω hω
    have hne : (ω n).1 ≠ karandikarStick t ω n := by
      rcases hω with hA | hC
      · exact fun h ↦ hA.2 (hA.1 ▸ h.symm)
      · exact fun h ↦ hC.2 (h ▸ hC.1)
    by_contra hnot
    have hle : diagonalHitTime t ω ≤ (n : ℕ∞) := not_lt.mp hnot
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [karandikarStick_apply, ite_eq_right hlt.not_ge] at hne
      exact hne rfl
    · rw [karandikarStick_apply, ite_eq_left heq.symm.le] at hne
      have hm_spec := (diagonalHitTime_eq_coe_iff t ω n).mp heq
      exact hne (hm_spec.1.1.trans hm_spec.1.2.symm)
  have hdisjAC : Disjoint A C := Set.disjoint_left.mpr fun ω hA hC ↦ hC.2 hA.1
  have hbound : |ρ.real A - ρ.real C| ≤ ρ.real {ω | (n : ℕ∞) < diagonalHitTime t ω} := by
    calc |ρ.real A - ρ.real C|
        ≤ ρ.real A + ρ.real C := by
          have h1 : 0 ≤ ρ.real A := measureReal_nonneg
          have h2 : 0 ≤ ρ.real C := measureReal_nonneg
          rw [abs_le]; constructor <;> linarith
      _ = ρ.real (A ∪ C) := (measureReal_union hdisjAC hmeasC).symm
      _ ≤ ρ.real {ω | (n : ℕ∞) < diagonalHitTime t ω} := measureReal_mono hAC_sub
  rwa [hdiff]

/-- Under an ergodic stochastic matrix $P$, the independent product chain hits any diagonal state
$(t, t)$ almost surely in finite time, so $\mathbb{P}_{i,j}(\tau > n) \to 0$ as $n \to \infty$. -/
theorem tendsto_prob_diagonalHitTime_gt_zero {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hErg : IsErgodic P) (t i j : Ω) :
    let hQ := isStochasticMatrix_prodTransitionMatrix hP hP
    let ρ := TauCeti.Probability.markovChainLaw (Measure.dirac (i, j))
      (Matrix.rowStochastic.toKernel hQ.toRowStochastic)
    Tendsto (fun n : ℕ ↦ ρ.real {ω | (n : ℕ∞) < diagonalHitTime t ω}) atTop (𝓝 0) := by
  intro hQ ρ
  let η := Matrix.rowStochastic.toKernel hQ.toRowStochastic
  have hQ_erg : IsErgodic (prodTransitionMatrix P P) := isErgodic_prodTransitionMatrix hErg
  have : ProbabilityTheory.Kernel.IsIrreducible Measure.count η := by
    refine ProbabilityTheory.Kernel.isIrreducible_count_iff_forall_reaches.mpr fun p q ↦ ?_
    obtain ⟨w, hw1⟩ := (isGraphIrreducible_iff.mp hQ_erg.1).2 p q
    refine (ProbabilityTheory.Kernel.reaches_def p q).mpr ⟨w.length, ?_⟩
    rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
      SubmonoidClass.coe_pow, ENNReal.coe_pos, ← NNReal.coe_pos,
      IsStochasticMatrix.coe_toRowStochastic_pow_apply hQ]
    exact pow_apply_pos_of_transitionWalk hQ.nonneg w hw1
  have hrec : η.IsRecurrent (t, t) := ProbabilityTheory.Kernel.isRecurrent_of_finite (t, t)
  have hae_hit : ∀ᵐ ω ∂ρ, ∃ n : ℕ, (ω n).1 = t ∧ (ω n).2 = t := by
    filter_upwards [hrec.ae_hittingAfter_ne_top_of_isIrreducible (Measure.dirac (i, j)) (t, t)]
      with ω hω
    by_contra hno
    apply hω
    refine MeasureTheory.hittingAfter_eq_top_iff.mpr fun n _ hn ↦ ?_
    have hn' : (ω n).1 = t ∧ (ω n).2 = t := Prod.ext_iff.mp (Set.mem_singleton_iff.mp hn)
    exact hno ⟨n, hn'⟩
  let A (n : ℕ) : Set (ℕ → Ω × Ω) := {ω | (n : ℕ∞) < diagonalHitTime t ω}
  have hA_meas (n : ℕ) : MeasurableSet (A n) := measurableSet_lt_diagonalHitTime t n
  have hA_anti : Antitone A := fun m n hmn ω hω ↦
    lt_of_le_of_lt (Nat.cast_le.mpr hmn) (Set.mem_ofPred_eq.mp hω)
  have hInter_zero : ρ (⋂ n : ℕ, A n) = 0 := by
    refine measure_mono_null (t := {ω | ¬ ∃ n : ℕ, (ω n).1 = t ∧ (ω n).2 = t}) ?_
      (ae_iff.mp hae_hit)
    intro ω hω ⟨n, hn⟩
    have hlt := Set.mem_iInter.mp hω n
    exact (lt_diagonalHitTime_iff t ω n).mp hlt n le_rfl hn
  have hlim_enn : Tendsto (fun n : ℕ ↦ ρ (A n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hInter_zero] using
      tendsto_measure_iInter_atTop (μ := ρ) (fun n ↦ (hA_meas n).nullMeasurableSet) hA_anti
        ⟨0, measure_ne_top _ _⟩
  simpa only [Function.comp_def, Measure.real_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_enn

/-- Column-stabilization limit via independent coupling: for any ergodic row-stochastic matrix $P$
on a nonempty finite state space, $(P^n)(i, k) - (P^n)(j, k) \to 0$ as $n \to \infty$ for all
$i, j, k \in \Omega$. -/
theorem tendsto_pow_apply_sub_pow_apply_zero_of_coupling {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hErg : IsErgodic P)
    (i j k : Ω) :
    Tendsto (fun n : ℕ ↦ (P ^ n) i k - (P ^ n) j k) atTop (𝓝 0) := by
  classical
  let _ : MeasurableSpace Ω := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  obtain ⟨t⟩ := ‹Nonempty Ω›
  have hlim_tau := tendsto_prob_diagonalHitTime_gt_zero hP hErg t i j
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ ↦ abs_nonneg _)
    (fun n ↦ abs_pow_sub_pow_le_prob_tau_gt hP t i j k n) hlim_tau

/-- Convergence to a stationary distribution via independent coupling: given any stationary
probability distribution $\pi$ of an ergodic row-stochastic matrix $P$ on a nonempty finite state
space, $\sum_{i \in \Omega} \pi_i ((P^n)(i, k) - (P^n)(j, k)) = \pi_k - (P^n)(j, k) \to 0$, so
$P^n \to \Pi$, $\pi$ is unique, and $\sigma P^n \to \pi$ both coordinatewise and in
total-variation distance for every initial probability distribution $\sigma$. -/
theorem tendsto_pow_stationaryMatrix_of_coupling {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hP : IsStochasticMatrix P)
    (hErg : IsErgodic P) (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) :
    (∀ π' : Ω → ℝ, IsProbDist π' → IsStationaryMeasure P π' → π' = π) ∧
      Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (stationaryMatrix π)) ∧
      (∀ σ : Ω → ℝ, IsProbDist σ →
        Tendsto (fun n : ℕ ↦ σ ᵥ* P ^ n) atTop (𝓝 π) ∧
        Tendsto (fun n : ℕ ↦ tvDistVec (σ ᵥ* P ^ n) π) atTop (𝓝 0)) := by
  have hentry (j k : Ω) : Tendsto (fun n : ℕ ↦ (P ^ n) j k) atTop (𝓝 (π k)) := by
    have hsum_eq (n : ℕ) :
        ∑ i : Ω, π i * ((P ^ n) i k - (P ^ n) j k) = π k - (P ^ n) j k := by
      have hstat_n : ∑ i : Ω, π i * (P ^ n) i k = π k := by
        simpa [Matrix.vecMul, dotProduct] using
          congr_fun ((isStationaryMeasure_iff (P ^ n) π).mp (hπ_stat.pow n)) k
      simp_rw [mul_sub, Finset.sum_sub_distrib, hstat_n, ← Finset.sum_mul, hπ_prob.sum_eq_one,
        one_mul]
    have hsum_lim :
        Tendsto (fun n : ℕ ↦ ∑ i : Ω, π i * ((P ^ n) i k - (P ^ n) j k)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ ↦
        (tendsto_pow_apply_sub_pow_apply_zero_of_coupling hP hErg i j k).const_mul (π i)
    have hsub_lim : Tendsto (fun n : ℕ ↦ π k - (P ^ n) j k) atTop (𝓝 0) :=
      hsum_lim.congr hsum_eq
    simpa using (tendsto_const_nhds (x := π k)).sub hsub_lim
  have hlim_mat : Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (stationaryMatrix π)) :=
    (tendsto_pow_stationaryMatrix_iff_forall_entry P π).mpr hentry
  have huniq : ∀ π' : Ω → ℝ, IsProbDist π' → IsStationaryMeasure P π' → π' = π := by
    intro π' hprob' hstat'
    have hconst : (fun n : ℕ ↦ π' ᵥ* P ^ n) = fun _ ↦ π' :=
      funext fun n ↦ (isStationaryMeasure_iff (P ^ n) π').mp (hstat'.pow n)
    have hconv := (tendsto_vecMul_pow_of_tendsto_stationaryMatrix hlim_mat hprob').1
    rw [hconst] at hconv
    exact tendsto_nhds_unique tendsto_const_nhds hconv
  exact ⟨huniq, hlim_mat, fun σ hσ ↦ tendsto_vecMul_pow_of_tendsto_stationaryMatrix hlim_mat hσ⟩

/-- Rowwise total-variation convergence via independent coupling: for any ergodic row-stochastic
matrix $P$ with stationary probability distribution $\pi$ on a nonempty finite state space,
$\|P^n(x, \cdot) - \pi\|_{\mathrm{TV}} \to 0$ as $n \to \infty$ for every state $x \in \Omega$. -/
theorem tendsto_tvDistVec_pow_row_of_coupling {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hP : IsStochasticMatrix P)
    (hErg : IsErgodic P) (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) (x : Ω) :
    Tendsto (fun n : ℕ ↦ tvDistVec ((P ^ n) x) π) atTop (𝓝 0) :=
  (tendsto_tvDistVec_pow_row_iff_forall_entry P π).mpr
    ((tendsto_pow_stationaryMatrix_iff_forall_entry P π).mp
      (tendsto_pow_stationaryMatrix_of_coupling hP hErg hπ_prob hπ_stat).2.1) x

/-- Fundamental theorem of finite ergodic Markov chains combining the upward spanning-tree
stationary distribution `treeStationaryDist P` with independent-coupling convergence: for any
finite ergodic row-stochastic matrix $P$ on a nonempty state space $\Omega$, there exists a unique
stationary probability distribution $\pi > 0$, $P^n \to \Pi$, and both `σ ᵥ* P ^ n → π` and
`tvDistVec (σ ᵥ* P ^ n) π → 0` for every initial probability distribution $\sigma$. -/
theorem fundamental_theorem_coupling {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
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
  obtain ⟨huniq, hlim, hconv⟩ :=
    tendsto_pow_stationaryMatrix_of_coupling hP hErg hπ_prob hπ_stat
  exact ⟨π, ⟨π, ⟨hπ_prob, hπ_stat⟩, fun π' ⟨h1, h2⟩ ↦ huniq π' h1 h2⟩,
    hπ_prob, hπ_stat, hπ_pos, hlim, hconv⟩

/-- Fundamental theorem of finite ergodic Markov chains combining the return-time stationary
distribution `probStationaryDist hP z₀` with independent-coupling convergence: for any finite
ergodic row-stochastic matrix $P$ and reference state $z_0 \in \Omega$, the excursion-normalized
distribution $\pi = \mathrm{probStationaryDist}\,hP\,z_0$ is the unique stationary probability
distribution of $P$, satisfies $\pi(x) > 0$ for all $x$, and attracts $P^n$ and $\sigma P^n$
entrywise and in total-variation distance. -/
theorem fundamental_theorem_probabilistic_coupling {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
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
  have : Nonempty Ω := ⟨z₀⟩
  let π : Ω → ℝ := probStationaryDist hP z₀
  have hπ_prob : IsProbDist π := isProbDist_probStationaryDist hP hErg.1 z₀
  have hπ_stat : IsStationaryMeasure P π := isStationaryMeasure_probStationaryDist hP hErg.1 z₀
  have hπ_pos : ∀ x : Ω, 0 < π x := probStationaryDist_pos hP hErg.1 z₀
  obtain ⟨huniq, hlim, hconv⟩ :=
    tendsto_pow_stationaryMatrix_of_coupling hP hErg hπ_prob hπ_stat
  exact ⟨⟨π, ⟨hπ_prob, hπ_stat⟩, fun π' ⟨h1, h2⟩ ↦ huniq π' h1 h2⟩,
    hπ_prob, hπ_stat, hπ_pos, hlim,
    fun x ↦ tendsto_tvDistVec_pow_row_of_coupling hP hErg hπ_prob hπ_stat x, hconv⟩

end KarandikarConvergence

end Papers.arxiv_2204_00784
