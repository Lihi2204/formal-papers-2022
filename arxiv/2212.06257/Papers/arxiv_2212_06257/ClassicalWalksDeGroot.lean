module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Böttcher, Mason A. Porter, "Complex
   networks with complex weights", arXiv:2212.06257 (v2), https://arxiv.org/abs/2212.06257, DOI:
   https://doi.org/10.1103/PhysRevE.109.024314. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2212_06257.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Classical Random Walks and Continuous-Time DeGroot Consensus

Formalization of continuous-time random walks (CTRWs), left- and right-stochastic walk
Hamiltonians, unweighted and weighted continuous-time DeGroot consensus dynamics, connected-graph
consensus convergence, and classical consensus order parameter bounds from Böttcher and Porter,
*Complex networks with complex weights* (`arXiv:2212.06257v2`).

## Main declarations

- `hasDerivAt_ctrwTrajectory`, `hasDerivAt_ctrwTrajectory_ham`,
  `sum_ctrwTrajectory_eq_of_mem_colStochastic`, `ctrwTrajectory_nonneg_of_nonneg`: CTRW diffusion
  ODE, probability conservation, and entrywise nonnegativity preservation (Eq. (1)).
- `rescaledRowStochastic_of_support`, `leftStochastic_classicalWalkHamiltonian`,
  `rightStochastic_of_inv_degreeMatrix_mul`, `classicalWalkHamiltonian_mulVec_degree_eq_zero`,
  `ctrwTrajectory_stationary_degree`: nonnegative stochastic rescalings (`Matrix.rowStochastic` and
  `Matrix.colStochastic`) and stationary degree vector for `H_c = L D⁻¹` (Section II.A).
- `neg_combinatorialLaplacian_mulVec_eq_degrootField`,
  `combinatorialLaplacian_adjMatrix_eq_lapMatrix`, `sum_degrootField_eq_zero`,
  `neg_classicalWalkHamiltonian_mulVec_eq_weightedDegrootField`, `weightedDegrootField_const`,
  `sum_weightedDegrootField_eq_zero`, `inv_degreeMatrix_mul_isSymm_iff`,
  `inv_degreeMatrix_mul_adjMatrix_isSymm_iff_regular`,
  `weightedDegrootField_inv_degree_eq_zero_iff_const`: unweighted and weighted DeGroot dynamics,
  regularity criterion for symmetry of `D⁻¹ A`, and consensus equilibria (Eqs. (2)–(3)).
- `exampleNonRegularAdjMatrix`, `exampleNonRegularRowStochastic`,
  `exampleNonRegularRowStochastic_mem_rowStochastic`, `fig1aTriadWeight`,
  `fig1aTriadWeight_mem_rowStochastic`, `fig1aTriadWeight_mem_colStochastic`: minimal loopless
  non-regular `P_3` path example (`D⁻¹ A` with zero diagonal) and Fig. 1(a) triad example.
- `tendsto_degroot_consensus_of_connected`, `tendsto_classicalConsensusOrder_of_connected`,
  `mulVec_sub_one_eq_zero_of_tendsto_ctrwTrajectory`,
  `weightedDegrootField_eq_zero_of_tendsto_ctrwTrajectory`,
  `tendsto_weightedDegroot_consensus_of_connected`: asymptotic unweighted and weighted consensus
  convergence on connected finite simple graphs (Sections II.A, II.C).
- `classicalConsensusOrder_const`, `classicalConsensusOrder_single`,
  `one_div_card_le_classicalConsensusOrder`, `classicalConsensusOrder_nonneg_le_one`: exact
  bounds `1 / N ≤ r_c ≤ 1` on the classical consensus order parameter (Eq. (12)).

## Source correspondence

- `cplx-weights.tex`, Section II.A (lines 163–208, Eqs. (1)–(3))
  and Section II.C (lines 287–296, Eq. (12)), and `fig1-LB-072323.png` panel (a).

## Formalization notes

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2212_06257

open scoped BigOperators Matrix

public section

section CTRWAndDeGroot

variable {V : Type*}

private abbrev matrixPiTopReal (V : Type*) : TopologicalSpace (Matrix V V ℝ) := inferInstance

section OperatorNormed

attribute [local instance]
  Matrix.linftyOpNormedAddCommGroup
  Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

private noncomputable def matrixEntryCLMReal [Fintype V] (i j : V) : Matrix V V ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_linfty_opNorm M i j)

private noncomputable def matrixMulVecCLM [Fintype V] (x₀ : V → ℝ) :
    Matrix V V ℝ →L[ℝ] (V → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M *ᵥ x₀
      map_add' := fun M N ↦ Matrix.add_mulVec M N x₀
      map_smul' := fun c M ↦ by ext i; simp [Matrix.smul_mulVec] }
    ‖x₀‖ (fun M ↦ by simpa [mul_comm] using Matrix.linfty_opNorm_mulVec M x₀)

private lemma linftyOp_top_eq_pi_real [Fintype V] :
    (Matrix.linftyOpNormedAddCommGroup (m := V) (n := V) (α := ℝ)).toUniformSpace.toTopologicalSpace
      = matrixPiTopReal V := by
  classical
  let tL :=
    (Matrix.linftyOpNormedAddCommGroup (m := V) (n := V) (α := ℝ)).toUniformSpace.toTopologicalSpace
  have h1 : @Continuous (Matrix V V ℝ) (Matrix V V ℝ) tL (matrixPiTopReal V) id := by
    change @Continuous (Matrix V V ℝ) (V → V → ℝ) tL Pi.topologicalSpace (fun M i j ↦ M i j)
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ (matrixEntryCLMReal i j).continuous
  have h2 : @Continuous (Matrix V V ℝ) (Matrix V V ℝ) (matrixPiTopReal V) tL id := by
    have hid : (id : Matrix V V ℝ → Matrix V V ℝ) = fun M ↦
        ∑ i : V, ∑ j : V,
          M i j • Matrix.of (fun r s ↦ if r = i ∧ s = j then (1 : ℝ) else 0) := by
      funext M; ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, ite_and]
      simp
    rw [hid]
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    have hij : @Continuous (Matrix V V ℝ) ℝ (matrixPiTopReal V) inferInstance
        (fun M ↦ M i j) := by
      change @Continuous (V → V → ℝ) ℝ Pi.topologicalSpace inferInstance (fun M ↦ M i j)
      exact (continuous_apply j).comp (continuous_apply i)
    exact hij.smul continuous_const
  exact TopologicalSpace.ext_iff.mpr fun s ↦
    ⟨fun hs ↦ h2.isOpen_preimage s hs, fun hs ↦ h1.isOpen_preimage s hs⟩

private lemma exp_top_congr {R : Type*} [Ring R] {t₁ t₂ : TopologicalSpace R}
    (h₁ : @IsTopologicalRing R t₁ _) (h₂ : @IsTopologicalRing R t₂ _)
    (ht : t₁ = t₂) (A : R) :
    @NormedSpace.exp R _ t₁ h₁ A = @NormedSpace.exp R _ t₂ h₂ A := by
  subst ht; rfl

private lemma linftyOp_exp_eq_real [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    @NormedSpace.exp (Matrix V V ℝ) Matrix.instRing
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace inferInstance A =
      @NormedSpace.exp (Matrix V V ℝ) Matrix.instRing (matrixPiTopReal V) inferInstance A :=
  exp_top_congr _ _ linftyOp_top_eq_pi_real A

private lemma hasDerivAt_matrixExp_entry_real [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (k l : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (@NormedSpace.exp (Matrix V V ℝ)
        Matrix.instRing (matrixPiTopReal V) inferInstance (s • A)) k l)
      ((A * @NormedSpace.exp (Matrix V V ℝ)
        Matrix.instRing (matrixPiTopReal V) inferInstance (t • A)) k l) t := by
  have h := (matrixEntryCLMReal k l).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' A t)
  change HasDerivAt (fun s : ℝ ↦ (@NormedSpace.exp (Matrix V V ℝ) Matrix.instRing
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace inferInstance
      (s • A)) k l)
    ((A * @NormedSpace.exp (Matrix V V ℝ) Matrix.instRing
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace inferInstance
      (t • A)) k l) t at h
  simp_rw [linftyOp_exp_eq_real] at h
  exact h

private lemma hasDerivAt_mulVec_exp_smul_real [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (x₀ : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ @NormedSpace.exp (Matrix V V ℝ)
        Matrix.instRing (matrixPiTopReal V) inferInstance (s • A) *ᵥ x₀)
      ((A * @NormedSpace.exp (Matrix V V ℝ)
        Matrix.instRing (matrixPiTopReal V) inferInstance (t • A)) *ᵥ x₀) t := by
  have h := (matrixMulVecCLM x₀).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)
  change HasDerivAt (fun s : ℝ ↦ @NormedSpace.exp (Matrix V V ℝ) Matrix.instRing
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace inferInstance
      (s • A) *ᵥ x₀)
    ((A * @NormedSpace.exp (Matrix V V ℝ) Matrix.instRing
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace inferInstance
      (t • A)) *ᵥ x₀) t at h
  simp_rw [linftyOp_exp_eq_real] at h
  exact h

private lemma exp_nonneg_of_entry_nonneg [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : ∀ i j : V, 0 ≤ M i j) (i j : V) :
    0 ≤ (@NormedSpace.exp (Matrix V V ℝ) Matrix.instRing
      (matrixPiTopReal V) inferInstance M) i j := by
  have hpow : ∀ n : ℕ, ∀ a b : V, 0 ≤ (M ^ n) a b := by
    intro n
    induction n with
    | zero =>
      intro a b
      by_cases hab : a = b <;> simp [hab]
    | succ n ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih a k) (hM k b)
  have hsum := (matrixEntryCLMReal i j).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M)
  have hnonneg : ∀ n : ℕ,
      0 ≤ (matrixEntryCLMReal i j) (((n.factorial : ℝ)⁻¹ : ℝ) • M ^ n) := by
    intro n
    change 0 ≤ (n.factorial : ℝ)⁻¹ * (M ^ n) i j
    exact mul_nonneg (by positivity) (hpow n i j)
  have hres := hsum.nonneg hnonneg
  change 0 ≤ (@NormedSpace.exp (Matrix V V ℝ) Matrix.instRing
    Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace inferInstance M) i j at hres
  rwa [linftyOp_exp_eq_real] at hres

end OperatorNormed

/-- The CTRW trajectory `x(t) = exp(t (W - 1)) x₀` solves `dx/dt = (W - 1) x` (Eq. (1)). -/
theorem hasDerivAt_ctrwTrajectory [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (x₀ : V → ℝ) (t : ℝ) :
    HasDerivAt (ctrwTrajectory W x₀) ((W - 1) *ᵥ ctrwTrajectory W x₀ t) t := by
  have hmul := hasDerivAt_mulVec_exp_smul_real (W - 1) x₀ t
  have hfun : (fun s : ℝ ↦ NormedSpace.exp (s • (W - 1)) *ᵥ x₀) = ctrwTrajectory W x₀ := by
    funext s; rw [ctrwTrajectory_def]
  rw [hfun, ← Matrix.mulVec_mulVec, ← ctrwTrajectory_def] at hmul
  exact hmul

/-- Equivalent Hamiltonian form `dx/dt = -H_c x` of the CTRW ODE (Eq. (1)). -/
theorem hasDerivAt_ctrwTrajectory_ham [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (x₀ : V → ℝ) (t : ℝ) :
    HasDerivAt (ctrwTrajectory W x₀)
      (-(classicalWalkHamiltonian W *ᵥ ctrwTrajectory W x₀ t)) t := by
  have hmat : -(classicalWalkHamiltonian W *ᵥ ctrwTrajectory W x₀ t) =
      (W - 1) *ᵥ ctrwTrajectory W x₀ t := by
    rw [classicalWalkHamiltonian_def]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Pi.neg_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hmat]
  exact hasDerivAt_ctrwTrajectory W x₀ t

/-- Total probability `∑ i, x_i(t)` is conserved along `ctrwTrajectory` when `W` is
column-stochastic (`W ∈ Matrix.colStochastic ℝ V`). -/
theorem sum_ctrwTrajectory_eq_of_mem_colStochastic [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : W ∈ Matrix.colStochastic ℝ V) (x₀ : V → ℝ) (t : ℝ) :
    ∑ i : V, ctrwTrajectory W x₀ t i = ∑ i : V, x₀ i := by
  let S : ℝ → ℝ := fun s ↦ ∑ i : V, ctrwTrajectory W x₀ s i
  have hderiv : ∀ s : ℝ, HasDerivAt S 0 s := by
    intro s
    have hpi := hasDerivAt_pi.mp (hasDerivAt_ctrwTrajectory W x₀ s)
    have hsum : HasDerivAt S (∑ i : V, ((W - 1) *ᵥ ctrwTrajectory W x₀ s) i) s :=
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hpi i
    have hzero : ∑ i : V, ((W - 1) *ᵥ ctrwTrajectory W x₀ s) i = 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.sum_mul]
      have hcol : ∑ i : V, (W i j - (1 : Matrix V V ℝ) i j) = 0 := by
        rw [Finset.sum_sub_distrib, Matrix.sum_col_of_mem_colStochastic hW j]
        simp [Matrix.one_apply]
      rw [hcol, zero_mul]
    rwa [hzero] at hsum
  have hconst : S t = S 0 :=
    is_const_of_deriv_eq_zero
      (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
  have hS0 : S 0 = ∑ i : V, x₀ i := by simp [S, ctrwTrajectory_def]
  rw [← hS0]
  exact hconst

/-- Rescaling nonnegative weights supported on a `{0, 1}` adjacency matrix `A` by row-wise
total out-weight yields a row-stochastic matrix (`W' ∈ Matrix.rowStochastic ℝ V`, Section II.A). -/
theorem rescaledRowStochastic_of_support [Fintype V] [DecidableEq V]
    {A W : Matrix V V ℝ} (hA01 : ∀ i j : V, A i j = 0 ∨ A i j = 1)
    (hsupp : ∀ i j : V, A i j = 0 → W i j = 0)
    (hWnn : ∀ i j : V, 0 ≤ W i j)
    (hsum : ∀ i : V, ∑ j : V, A i j * W i j ≠ 0) :
    let W' : Matrix V V ℝ := fun i j ↦ W i j / ∑ k : V, A i k * W i k
    W' ∈ Matrix.rowStochastic ℝ V := by
  intro W'
  have hAnn : ∀ i j : V, 0 ≤ A i j := fun i j ↦ by
    rcases hA01 i j with h0 | h1
    · rw [h0]
    · rw [h1]; exact zero_le_one
  have hdenom_pos : ∀ i : V, 0 < ∑ k : V, A i k * W i k := fun i ↦
    lt_of_le_of_ne
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hAnn i k) (hWnn i k))
      (Ne.symm (hsum i))
  have hnonneg : ∀ i j : V, 0 ≤ W' i j := fun i j ↦
    div_nonneg (hWnn i j) (hdenom_pos i).le
  have hrow : ∀ i : V, ∑ j : V, W' i j = 1 := by
    intro i
    have hmul_eq : ∀ j : V, A i j * W i j = W i j := fun j ↦ by
      rcases hA01 i j with h0 | h1
      · simp [h0, hsupp i j h0]
      · simp [h1]
    simp only [W', ← Finset.sum_div]
    rw [Finset.sum_congr rfl fun j _ ↦ (hmul_eq j).symm]
    exact div_self (hsum i)
  exact Matrix.mem_rowStochastic_iff_sum.mpr ⟨hnonneg, hrow⟩

private lemma inv_degreeMatrix_eq [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hdeg : ∀ i : V, nodeDegree A i ≠ 0) :
    (degreeMatrix A)⁻¹ = Matrix.diagonal (fun i ↦ (nodeDegree A i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [degreeMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hdeg i)]
  · simp [hij]

private lemma classicalWalkHamiltonian_mul_inv_degreeMatrix [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hdeg : ∀ i : V, nodeDegree A i ≠ 0) :
    classicalWalkHamiltonian (A * (degreeMatrix A)⁻¹) =
      combinatorialLaplacian A * (degreeMatrix A)⁻¹ := by
  have hunit : IsUnit (degreeMatrix A).det := by
    rw [degreeMatrix_def, Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdeg i)
  rw [classicalWalkHamiltonian_def, combinatorialLaplacian_def, sub_mul,
    Matrix.mul_nonsing_inv _ hunit]

/-- For a nonnegative, degree-balanced network with nonzero degrees, `W = A D⁻¹` is
column-stochastic and induces the classical random-walk Hamiltonian `H_c = L D⁻¹`. -/
theorem leftStochastic_classicalWalkHamiltonian [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {W : Matrix V V ℝ} (hAnn : ∀ i j : V, 0 ≤ A i j)
    (hdeg : ∀ i : V, nodeDegree A i ≠ 0) (hbal : IsBalancedWeight A)
    (hW : W = A * (degreeMatrix A)⁻¹) :
    W ∈ Matrix.colStochastic ℝ V ∧
      classicalWalkHamiltonian W = combinatorialLaplacian A * (degreeMatrix A)⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_colStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · rw [hW, inv_degreeMatrix_eq hdeg, Matrix.mul_diagonal]
      have hdj : 0 ≤ nodeDegree A j := by
        rw [nodeDegree_def]
        exact Finset.sum_nonneg fun k _ ↦ hAnn j k
      exact mul_nonneg (hAnn i j) (inv_nonneg.mpr hdj)
    · rw [hW, inv_degreeMatrix_eq hdeg]
      simp only [Matrix.mul_diagonal]
      rw [← Finset.sum_mul]
      have hsum : ∑ i : V, A i j = nodeDegree A j := by
        rw [nodeDegree_def, ← (isBalancedWeight_def A).mp hbal j]
      rw [hsum, mul_inv_cancel₀ (hdeg j)]
  · rw [hW]
    exact classicalWalkHamiltonian_mul_inv_degreeMatrix hdeg

/-- For a nonnegative network with nonzero out-degrees `k_i ≠ 0`, the rescaled weight matrix
`W = D⁻¹ A` is row-stochastic (Eq. (3)). -/
theorem rightStochastic_of_inv_degreeMatrix_mul [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hAnn : ∀ i j : V, 0 ≤ A i j)
    (hdeg : ∀ i : V, nodeDegree A i ≠ 0) :
    (degreeMatrix A)⁻¹ * A ∈ Matrix.rowStochastic ℝ V := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [inv_degreeMatrix_eq hdeg, Matrix.diagonal_mul]
    have hdi : 0 ≤ nodeDegree A i := by
      rw [nodeDegree_def]
      exact Finset.sum_nonneg fun k _ ↦ hAnn i k
    exact mul_nonneg (inv_nonneg.mpr hdi) (hAnn i j)
  · rw [inv_degreeMatrix_eq hdeg]
    simp only [Matrix.diagonal_mul]
    rw [← Finset.mul_sum, ← nodeDegree_def, inv_mul_cancel₀ (hdeg i)]

/-- Relation `-(L x) = degrootField A x` between the combinatorial graph Laplacian and the
continuous-time DeGroot consensus model (Eq. (2)). -/
theorem neg_combinatorialLaplacian_mulVec_eq_degrootField [Fintype V] [DecidableEq V]
    {R : Type*} [Ring R] (A : Matrix V V R) (x : V → R) :
    -(combinatorialLaplacian A *ᵥ x) = degrootField A x := by
  ext i; rw [Pi.neg_apply, degrootField_def]
  have hmul : (combinatorialLaplacian A *ᵥ x) i = nodeDegree A i * x i - ∑ j : V, A i j * x j := by
    simp only [Matrix.mulVec, dotProduct, combinatorialLaplacian_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hmul, nodeDegree_def]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  abel

/-- For any weight matrix `A` with nonzero out-degrees `nodeDegree A i ≠ 0` (in particular any
undirected network, where `A * D⁻¹` is also left-stochastic), the node degree vector `k` is a
stationary state (`H_c k = 0`) of `H_c = L D⁻¹` (Section II.A). -/
theorem classicalWalkHamiltonian_mulVec_degree_eq_zero [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hdeg : ∀ i : V, nodeDegree A i ≠ 0) :
    classicalWalkHamiltonian (A * (degreeMatrix A)⁻¹) *ᵥ nodeDegree A = 0 := by
  have hHc : classicalWalkHamiltonian (A * (degreeMatrix A)⁻¹) =
      combinatorialLaplacian A * (degreeMatrix A)⁻¹ :=
    classicalWalkHamiltonian_mul_inv_degreeMatrix hdeg
  have hdk : (degreeMatrix A)⁻¹ *ᵥ nodeDegree A = fun _ : V ↦ (1 : ℝ) := by
    ext j; rw [inv_degreeMatrix_eq hdeg, Matrix.mulVec_diagonal, inv_mul_cancel₀ (hdeg j)]
  have hL1 : combinatorialLaplacian A *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 := by
    have h := neg_combinatorialLaplacian_mulVec_eq_degrootField A (fun _ : V ↦ (1 : ℝ))
    have h0 : degrootField A (fun _ : V ↦ (1 : ℝ)) = 0 := by
      ext i; simp [degrootField_def]
    rw [h0] at h
    exact neg_eq_zero.mp h
  rw [hHc, ← Matrix.mulVec_mulVec, hdk, hL1]

/-- For any matrix `A` with nonzero out-degrees (and in particular for symmetric adjacency
matrices), the node degree vector `k` is a stationary trajectory of `dx/dt = -H_c x` with
`H_c = L D⁻¹` (`x(t) = k` for all `t`, Section II.A, line 176). -/
theorem ctrwTrajectory_stationary_degree [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hdeg : ∀ i : V, nodeDegree A i ≠ 0) (t : ℝ) :
    ctrwTrajectory (A * (degreeMatrix A)⁻¹) (nodeDegree A) t = nodeDegree A := by
  let W := A * (degreeMatrix A)⁻¹
  have hstat : (W - 1) *ᵥ nodeDegree A = 0 := by
    have h0 := classicalWalkHamiltonian_mulVec_degree_eq_zero hdeg
    rw [classicalWalkHamiltonian_def] at h0
    have hneg : (W - 1) *ᵥ nodeDegree A = -((1 - W) *ᵥ nodeDegree A) := by
      rw [← Matrix.neg_mulVec, neg_sub]
    rw [hneg, h0, neg_zero]
  have hderiv : ∀ s : ℝ, HasDerivAt (ctrwTrajectory W (nodeDegree A)) 0 s := by
    intro s
    have hd := hasDerivAt_mulVec_exp_smul_real (W - 1) (nodeDegree A) s
    have hfun : (fun r : ℝ ↦ NormedSpace.exp (r • (W - 1)) *ᵥ nodeDegree A) =
        ctrwTrajectory W (nodeDegree A) := by
      funext r; rw [ctrwTrajectory_def]
    have hcomm : Commute (W - 1) (NormedSpace.exp (s • (W - 1))) :=
      ((Commute.refl (W - 1)).smul_right s).exp_right
    have hzero : ((W - 1) * NormedSpace.exp (s • (W - 1))) *ᵥ nodeDegree A = 0 := by
      rw [hcomm.eq, ← Matrix.mulVec_mulVec, hstat, Matrix.mulVec_zero]
    rw [hfun, hzero] at hd
    exact hd
  have hconst : ctrwTrajectory W (nodeDegree A) t = ctrwTrajectory W (nodeDegree A) 0 :=
    is_const_of_deriv_eq_zero
      (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
  have h0 : ctrwTrajectory W (nodeDegree A) 0 = nodeDegree A := by simp [ctrwTrajectory_def]
  exact hconst.trans h0

/-- For a symmetric adjacency matrix `A` with nonzero degrees, the right-stochastic matrix
`D⁻¹ A` is symmetric if and only if every pair of adjacent nodes (`A i j ≠ 0`) has equal degree
(Section II.A, line 207). -/
theorem inv_degreeMatrix_mul_isSymm_iff [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (hdeg : ∀ i : V, nodeDegree A i ≠ 0) :
    ((degreeMatrix A)⁻¹ * A).IsSymm ↔
      ∀ i j : V, A i j ≠ 0 → nodeDegree A i = nodeDegree A j := by
  rw [inv_degreeMatrix_eq hdeg]
  constructor
  · intro hsym i j hij
    have he := congrFun (congrFun hsym j) i
    simp only [Matrix.transpose_apply, Matrix.diagonal_mul] at he
    rw [hA.apply i j] at he
    exact inv_inj.mp (mul_right_cancel₀ hij he)
  · intro heq
    ext i j
    simp only [Matrix.transpose_apply, Matrix.diagonal_mul]
    by_cases hij : A i j = 0
    · have hji : A j i = 0 := by rw [hA.apply i j, hij]
      simp [hij, hji]
    · rw [hA.apply i j, heq i j hij]

private lemma nodeDegree_adjMatrix_ne_zero_of_connected [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (u : V) :
    nodeDegree (G.adjMatrix ℝ) u ≠ 0 := by
  have ⟨v, huv⟩ : ∃ v : V, v ≠ u := by
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    by_cases hau : a = u
    · subst hau; exact ⟨b, hab.symm⟩
    · exact ⟨a, hau⟩
  have hwalk := (hG.preconnected u v).some
  cases hwalk with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ =>
    have hdeg_pos : 0 < G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr hadj⟩
    have hnd : nodeDegree (G.adjMatrix ℝ) u = (G.degree u : ℝ) := by
      rw [nodeDegree_def]
      simp [SimpleGraph.adjMatrix_apply, SimpleGraph.degree_eq_sum_if_adj]
    rw [hnd]
    exact Nat.cast_ne_zero.mpr hdeg_pos.ne'

/-- On a connected finite simple graph `G` with `2 ≤ Fintype.card V`, the right-stochastic matrix
`D⁻¹ A` is symmetric if and only if `G` is regular (Section II.A, line 207). -/
theorem inv_degreeMatrix_mul_adjMatrix_isSymm_iff_regular [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ((degreeMatrix (G.adjMatrix ℝ))⁻¹ * G.adjMatrix ℝ).IsSymm ↔
      ∀ u v : V, G.degree u = G.degree v := by
  have hdeg : ∀ u : V, nodeDegree (G.adjMatrix ℝ) u ≠ 0 :=
    nodeDegree_adjMatrix_ne_zero_of_connected hG hcard
  have hnd : ∀ u : V, nodeDegree (G.adjMatrix ℝ) u = (G.degree u : ℝ) := fun u ↦ by
    rw [nodeDegree_def]
    simp [SimpleGraph.adjMatrix_apply, SimpleGraph.degree_eq_sum_if_adj]
  rw [inv_degreeMatrix_mul_isSymm_iff (G.isSymm_adjMatrix) hdeg]
  constructor
  · intro hadj u v
    have hwalk : G.Walk u v := (hG.preconnected u v).some
    induction hwalk with
    | nil => rfl
    | @cons a b c hab _ ih =>
      have hne : G.adjMatrix ℝ a b ≠ 0 := by simp [SimpleGraph.adjMatrix_apply, hab]
      have hab_deg : G.degree a = G.degree b := by
        have hcast := hadj a b hne
        rw [hnd a, hnd b] at hcast
        exact_mod_cast hcast
      exact hab_deg.trans ih
  · intro hreg u v _
    rw [hnd u, hnd v, hreg u v]

/-- Our `combinatorialLaplacian (G.adjMatrix R)` coincides with Mathlib's `G.lapMatrix R`. -/
theorem combinatorialLaplacian_adjMatrix_eq_lapMatrix [Fintype V] [DecidableEq V]
    {R : Type*} [Ring R] (G : SimpleGraph V) [DecidableRel G.Adj] :
    combinatorialLaplacian (G.adjMatrix R) = G.lapMatrix R := by
  ext i j
  rw [combinatorialLaplacian_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, nodeDegree_def]
  have hdeg : (∑ k : V, G.adjMatrix R i k) = (G.degree i : R) := by
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.degree_eq_sum_if_adj]
  rw [hdeg]

/-- On a connected finite simple graph `G` with `2 ≤ Fintype.card V`, the stationary states of
the weighted DeGroot dynamics (Eq. (3)) with `W = D⁻¹ A` are precisely the constant consensus
vectors `x_u = x_v` (Section II.A, line 206). -/
theorem weightedDegrootField_inv_degree_eq_zero_iff_const [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (x : V → ℝ) :
    weightedDegrootField ((degreeMatrix (G.adjMatrix ℝ))⁻¹ * G.adjMatrix ℝ) x = 0 ↔
      ∀ u v : V, x u = x v := by
  have hdeg : ∀ u : V, nodeDegree (G.adjMatrix ℝ) u ≠ 0 :=
    nodeDegree_adjMatrix_ne_zero_of_connected hG hcard
  have hfield :
      weightedDegrootField ((degreeMatrix (G.adjMatrix ℝ))⁻¹ * G.adjMatrix ℝ) x = 0 ↔
        combinatorialLaplacian (G.adjMatrix ℝ) *ᵥ x = 0 := by
    rw [funext_iff, funext_iff]
    refine forall_congr' fun i ↦ ?_
    have hmul :
        weightedDegrootField ((degreeMatrix (G.adjMatrix ℝ))⁻¹ * G.adjMatrix ℝ) x i =
          (nodeDegree (G.adjMatrix ℝ) i)⁻¹ *
            (-(combinatorialLaplacian (G.adjMatrix ℝ) *ᵥ x) i) := by
      rw [weightedDegrootField_def, inv_degreeMatrix_eq hdeg]
      simp only [Matrix.diagonal_mul, mul_assoc, ← Finset.mul_sum]
      congr 1
      have hneg := congrFun (neg_combinatorialLaplacian_mulVec_eq_degrootField (G.adjMatrix ℝ) x) i
      rw [degrootField_def] at hneg
      exact hneg.symm
    rw [hmul, Pi.zero_apply, mul_eq_zero, neg_eq_zero, inv_eq_zero, or_iff_right (hdeg i)]
  rw [hfield, combinatorialLaplacian_adjMatrix_eq_lapMatrix,
    G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
  exact ⟨fun h u v ↦ h u v (hG.preconnected u v), fun h u v _ ↦ h u v⟩

/-- On an undirected (symmetric) network, the unweighted DeGroot vector field conserves the
sum of node opinions: `∑ i, degrootField A x i = 0`. -/
theorem sum_degrootField_eq_zero [Fintype V] {R : Type*} [Ring R]
    {A : Matrix V V R} (hA : A.IsSymm) (x : V → R) :
    ∑ i : V, degrootField A x i = 0 := by
  simp only [degrootField_def, mul_sub, Finset.sum_sub_distrib]; rw [Finset.sum_comm]
  have hsym : ∑ j : V, ∑ i : V, A i j * x j = ∑ i : V, ∑ j : V, A i j * x i :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.IsSymm.apply hA j i]
  rw [hsym, sub_self]

/-- For a row-stochastic weight matrix `W`, `-(H_c x) = weightedDegrootField W x` (Eq. (3)). -/
theorem neg_classicalWalkHamiltonian_mulVec_eq_weightedDegrootField [Fintype V] [DecidableEq V]
    {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    {W : Matrix V V R} (hW : W ∈ Matrix.rowStochastic R V) (x : V → R) :
    -(classicalWalkHamiltonian W *ᵥ x) = weightedDegrootField W x := by
  ext i; rw [Pi.neg_apply, weightedDegrootField_def]
  have hmul : (classicalWalkHamiltonian W *ᵥ x) i = x i - ∑ j : V, W i j * x j := by
    simp only [Matrix.mulVec, dotProduct, classicalWalkHamiltonian_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  have hrow : (∑ j : V, W i j) * x i = x i := by
    rw [Matrix.sum_row_of_mem_rowStochastic hW i, one_mul]
  conv_lhs => rw [hmul, ← hrow, Finset.sum_mul, neg_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_sub]

/-- Any constant consensus vector `fun _ ↦ c` is an equilibrium of `weightedDegrootField`. -/
theorem weightedDegrootField_const [Fintype V] {R : Type*} [Ring R]
    (W : Matrix V V R) (c : R) :
    weightedDegrootField W (fun _ ↦ c) = 0 := by
  ext i; rw [weightedDegrootField_def, Pi.zero_apply]; simp

/-- Balanced weight matrices conserve total opinion `∑ i, weightedDegrootField W x i = 0`. -/
theorem sum_weightedDegrootField_eq_zero [Fintype V] {R : Type*} [Ring R]
    {W : Matrix V V R} (hW : IsBalancedWeight W) (x : V → R) :
    ∑ i : V, weightedDegrootField W x i = 0 := by
  simp only [weightedDegrootField_def, mul_sub, Finset.sum_sub_distrib]; rw [Finset.sum_comm]
  have hbal : ∑ j : V, ∑ i : V, W i j * x j = ∑ i : V, ∑ j : V, W i j * x i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_mul, ← Finset.sum_mul, (isBalancedWeight_def W).mp hW i]
  rw [hbal, sub_self]

/-- Adjacency matrix of the minimal loopless non-regular undirected path graph `P_3`
(`0 - 1 - 2`). -/
noncomputable def exampleNonRegularAdjMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]]

theorem exampleNonRegularAdjMatrix_def :
    exampleNonRegularAdjMatrix = ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]] := by
  unfold exampleNonRegularAdjMatrix; rfl

/-- Row-stochastic transition matrix `D⁻¹ A` of the minimal loopless non-regular undirected graph
`P_3` (`![![0, 1, 0], ![1 / 2, 0, 1 / 2], ![0, 1, 0]]`). -/
noncomputable def exampleNonRegularRowStochastic : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 1, 0], ![1 / 2, 0, 1 / 2], ![0, 1, 0]]

theorem exampleNonRegularRowStochastic_def :
    exampleNonRegularRowStochastic = ![![0, 1, 0], ![1 / 2, 0, 1 / 2], ![0, 1, 0]] := by
  unfold exampleNonRegularRowStochastic; rfl

/-- The row-stochastic transition matrix `exampleNonRegularRowStochastic` has zero diagonal. -/
theorem exampleNonRegularRowStochastic_diag_zero :
    ∀ i : Fin 3, exampleNonRegularRowStochastic i i = 0 := fun i ↦ by
  fin_cases i <;> simp [exampleNonRegularRowStochastic_def]

/-- `exampleNonRegularRowStochastic` equals `D⁻¹ A` for the `P_3` adjacency matrix
`exampleNonRegularAdjMatrix`. -/
theorem exampleNonRegularRowStochastic_eq_inv_degreeMatrix_mul :
    exampleNonRegularRowStochastic =
      (degreeMatrix exampleNonRegularAdjMatrix)⁻¹ * exampleNonRegularAdjMatrix := by
  have hdeg : ∀ i : Fin 3, nodeDegree exampleNonRegularAdjMatrix i ≠ 0 := fun i ↦ by
    rw [nodeDegree_def, Fin.sum_univ_three, exampleNonRegularAdjMatrix_def]
    fin_cases i <;> norm_num
  rw [inv_degreeMatrix_eq hdeg]; ext i j; rw [Matrix.diagonal_mul]
  rw [nodeDegree_def, Fin.sum_univ_three, exampleNonRegularAdjMatrix_def,
    exampleNonRegularRowStochastic_def]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `exampleNonRegularRowStochastic` is row-stochastic (`∈ Matrix.rowStochastic ℝ (Fin 3)`). -/
theorem exampleNonRegularRowStochastic_mem_rowStochastic :
    exampleNonRegularRowStochastic ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [exampleNonRegularRowStochastic_def]
  · fin_cases i <;> norm_num [Fin.sum_univ_three, exampleNonRegularRowStochastic_def]

/-- On `P_3` with `W = D⁻¹ A`, the weighted DeGroot vector field does not conserve the sum of
node opinions for initial state `![1, 0, 0]`. -/
theorem sum_weightedDegrootField_exampleNonRegular_ne_zero :
    ∑ i : Fin 3, weightedDegrootField exampleNonRegularRowStochastic ![1, 0, 0] i ≠ 0 := by
  simp_rw [weightedDegrootField_def, Fin.sum_univ_three]
  simp [exampleNonRegularRowStochastic_def]
  norm_num

/-- The CTRW trajectory under `exampleNonRegularRowStochastic` fails to conserve total opinion
from initial state `![1, 0, 0]`. -/
theorem exists_sum_ctrwTrajectory_exampleNonRegular_ne :
    ∃ t : ℝ, ∑ i : Fin 3, ctrwTrajectory exampleNonRegularRowStochastic ![1, 0, 0] t i ≠
      ∑ i : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) i := by
  by_contra h; push Not at h
  let W := exampleNonRegularRowStochastic
  let x₀ : Fin 3 → ℝ := ![1, 0, 0]
  have hderiv := hasDerivAt_pi.mp (hasDerivAt_ctrwTrajectory W x₀ 0)
  have hsum : HasDerivAt (fun t ↦ ∑ i : Fin 3, ctrwTrajectory W x₀ t i)
      (∑ i : Fin 3, ((W - 1) *ᵥ ctrwTrajectory W x₀ 0) i) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hderiv i
  have hconst : HasDerivAt (fun t ↦ ∑ i : Fin 3, ctrwTrajectory W x₀ t i) 0 0 := by
    rw [show (fun t ↦ ∑ i : Fin 3, ctrwTrajectory W x₀ t i) = fun _ ↦ ∑ i : Fin 3, x₀ i from
      funext h]
    exact hasDerivAt_const 0 _
  have heq := hsum.unique hconst
  have h0 : ctrwTrajectory W x₀ 0 = x₀ := by simp [ctrwTrajectory_def]
  rw [h0] at heq
  have hdeg : (W - 1) *ᵥ x₀ = weightedDegrootField W x₀ := by
    rw [← neg_classicalWalkHamiltonian_mulVec_eq_weightedDegrootField
      exampleNonRegularRowStochastic_mem_rowStochastic, classicalWalkHamiltonian_def]
    ext i
    simp only [W, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Pi.neg_apply,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdeg] at heq; exact sum_weightedDegrootField_exampleNonRegular_ne_zero heq

/-- Doubly-stochastic weight matrix `W = (1/2) (J - I)` of the closed three-node triad with
real edge weights `1/2` shown in Fig. 1(a). -/
noncomputable def fig1aTriadWeight : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • Matrix.of (fun i j : Fin 3 ↦ if i ≠ j then (1 : ℝ) else 0)

theorem fig1aTriadWeight_def :
    fig1aTriadWeight =
      (1 / 2 : ℝ) • Matrix.of (fun i j : Fin 3 ↦ if i ≠ j then (1 : ℝ) else 0) := by
  unfold fig1aTriadWeight; rfl

@[simp]
theorem fig1aTriadWeight_apply (i j : Fin 3) :
    fig1aTriadWeight i j = if i ≠ j then 1 / 2 else 0 := by
  rw [fig1aTriadWeight_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The triad weight matrix of Fig. 1(a) is symmetric (`W^T = W`). -/
theorem fig1aTriadWeight_isSymm : fig1aTriadWeight.IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, fig1aTriadWeight_apply, fig1aTriadWeight_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

/-- The triad weight matrix of Fig. 1(a) is row-stochastic. -/
theorem fig1aTriadWeight_mem_rowStochastic :
    fig1aTriadWeight ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [fig1aTriadWeight_apply]; split_ifs <;> norm_num
  · fin_cases i <;> (simp [Fin.sum_univ_three]; norm_num)

/-- The triad weight matrix of Fig. 1(a) is column-stochastic. -/
theorem fig1aTriadWeight_mem_colStochastic :
    fig1aTriadWeight ∈ Matrix.colStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · rw [fig1aTriadWeight_apply]; split_ifs <;> norm_num
  · fin_cases j <;> (simp [Fin.sum_univ_three]; norm_num)

end CTRWAndDeGroot

section ConnectedDeGrootConsensus

variable {V : Type*}

private lemma exp_smul_mulVec_of_mulVec_eq [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) {ev : V → ℝ} {lam : ℝ} (heig : M *ᵥ ev = lam • ev) (t : ℝ) :
    NormedSpace.exp (t • M) *ᵥ ev = Real.exp (t * lam) • ev := by
  let g : ℝ → V → ℝ := fun s ↦ NormedSpace.exp ((-s) • M) *ᵥ (Real.exp (s * lam) • ev)
  have hderiv_vec : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ Real.exp (r * lam) • ev)
        (lam • (Real.exp (s * lam) • ev)) s := by
    intro s; rw [hasDerivAt_pi]; intro k
    have hc : HasDerivAt (fun r : ℝ ↦ r * lam) lam s := by
      simpa using (hasDerivAt_id s).mul_const lam
    have hmul := hc.exp.mul_const (ev k)
    have heq : (Real.exp (s * lam) * lam) * ev k =
        (lam • (Real.exp (s * lam) • ev)) k := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    exact heq ▸ hmul
  have hderiv_g : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s; rw [hasDerivAt_pi]; intro k
    have hc_neg : HasDerivAt (fun r : ℝ ↦ -r) (-1) s := (hasDerivAt_id s).neg
    have hmat_deriv : ∀ l : V,
        HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • M) k l)
          (((-M) * NormedSpace.exp ((-s) • M)) k l) s := fun l ↦ by
      have hd := (hasDerivAt_matrixExp_entry_real M k l (-s)).comp s hc_neg
      have hfun : (fun r : ℝ ↦ NormedSpace.exp ((-r) • M) k l) =
          (fun r : ℝ ↦ NormedSpace.exp (r • M) k l) ∘ Neg.neg := rfl
      have hpt : ((-M) * NormedSpace.exp ((-s) • M)) k l =
          (M * NormedSpace.exp ((-s) • M)) k l * -1 := by
        rw [Matrix.neg_mul, Matrix.neg_apply]; ring
      rw [hfun, hpt]
      exact hd
    have hsum : HasDerivAt (fun r : ℝ ↦ g r k)
        (∑ l : V, (((-M) * NormedSpace.exp ((-s) • M)) k l * (Real.exp (s * lam) • ev) l +
          NormedSpace.exp ((-s) • M) k l * (lam • (Real.exp (s * lam) • ev)) l)) s := by
      refine HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ ?_
      exact (hmat_deriv l).mul ((hasDerivAt_pi.mp (hderiv_vec s)) l)
    have hzero :
        (∑ l : V, (((-M) * NormedSpace.exp ((-s) • M)) k l * (Real.exp (s * lam) • ev) l +
          NormedSpace.exp ((-s) • M) k l * (lam • (Real.exp (s * lam) • ev)) l)) = 0 := by
      have hcomm : Commute (-M) (NormedSpace.exp ((-s) • M)) :=
        ((Commute.refl M).neg_left.smul_right (-s)).exp_right
      rw [Finset.sum_add_distrib, hcomm.eq]
      have hterm1 :
          ∑ l : V, (NormedSpace.exp ((-s) • M) * (-M)) k l * (Real.exp (s * lam) • ev) l =
          (NormedSpace.exp ((-s) • M) *ᵥ ((-M) *ᵥ (Real.exp (s * lam) • ev))) k := by
        rw [Matrix.mulVec_mulVec]; rfl
      have hterm2 :
          ∑ l : V, NormedSpace.exp ((-s) • M) k l * (lam • (Real.exp (s * lam) • ev)) l =
          (NormedSpace.exp ((-s) • M) *ᵥ (lam • (Real.exp (s * lam) • ev))) k := rfl
      rw [hterm1, hterm2, ← Pi.add_apply, ← Matrix.mulVec_add]
      have hvec :
          (-M) *ᵥ (Real.exp (s * lam) • ev) + lam • (Real.exp (s * lam) • ev) = 0 := by
        rw [Matrix.neg_mulVec, Matrix.mulVec_smul, heig]
        ext r; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        ring
      rw [hvec, Matrix.mulVec_zero, Pi.zero_apply]
    rwa [hzero] at hsum
  have hgconst : g t = g 0 :=
    is_const_of_deriv_eq_zero
      (fun s ↦ (hderiv_g s).differentiableAt) (fun s ↦ (hderiv_g s).deriv) t 0
  have hg0 : g 0 = ev := by simp [g]
  rw [hg0] at hgconst
  have hexp_mul : NormedSpace.exp (t • M) * NormedSpace.exp ((-t) • M) = 1 := by
    have hcomm : Commute (t • M) ((-t) • M) := ((Commute.refl M).smul_left _).smul_right _
    have hadd : t • M + (-t) • M = 0 := by rw [← add_smul, add_neg_cancel, zero_smul]
    exact (Matrix.exp_add_of_commute (t • M) ((-t) • M) hcomm).symm.trans (by
      rw [hadd, NormedSpace.exp_zero])
  calc
    NormedSpace.exp (t • M) *ᵥ ev = NormedSpace.exp (t • M) *ᵥ g t := by rw [hgconst]
    _ = (NormedSpace.exp (t • M) * NormedSpace.exp ((-t) • M)) *ᵥ
          (Real.exp (t * lam) • ev) := by dsimp [g]; rw [Matrix.mulVec_mulVec]
    _ = Real.exp (t * lam) • ev := by rw [hexp_mul, Matrix.one_mulVec]

/-- Entrywise nonnegativity preservation for the CTRW trajectory `x(t) = exp(t (W - 1)) x₀`:
whenever `t ≥ 0`, `x₀ ≥ 0`, and `W` has nonnegative off-diagonal entries (`i ≠ j → 0 ≤ W i j`),
`0 ≤ ctrwTrajectory W x₀ t i` for every vertex `i` (Eq. (1)). -/
theorem ctrwTrajectory_nonneg_of_nonneg [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hWnn : ∀ i j : V, i ≠ j → 0 ≤ W i j)
    {x₀ : V → ℝ} (hx₀ : ∀ i : V, 0 ≤ x₀ i) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    0 ≤ ctrwTrajectory W x₀ t i := by
  let c : ℝ := ∑ k : V, |W k k|
  let P : Matrix V V ℝ := W + c • (1 : Matrix V V ℝ)
  have hPnn : ∀ a b : V, 0 ≤ P a b := by
    intro a b
    simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      have hle : |W a a| ≤ c :=
        Finset.single_le_sum (fun k _ ↦ abs_nonneg (W k k)) (Finset.mem_univ a)
      simp
      linarith [neg_abs_le (W a a)]
    · simp [hab, hWnn a b hab]
  have hMnn : ∀ a b : V, 0 ≤ (t • P) a b := fun a b ↦ mul_nonneg ht (hPnn a b)
  have hdecomp : t • (W - 1) = t • P + (-(t * (c + 1))) • (1 : Matrix V V ℝ) := by
    ext a b
    simp only [P, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> ring
  have hcomm : Commute (t • P) ((-(t * (c + 1))) • (1 : Matrix V V ℝ)) :=
    (Commute.one_right (t • P)).smul_right (-(t * (c + 1)))
  have hexp_eq : NormedSpace.exp (t • (W - 1)) =
      NormedSpace.exp (t • P) * NormedSpace.exp ((-(t * (c + 1))) • (1 : Matrix V V ℝ)) := by
    rw [hdecomp]
    exact Matrix.exp_add_of_commute (t • P) ((-(t * (c + 1))) • (1 : Matrix V V ℝ)) hcomm
  have hid_eig : (1 : Matrix V V ℝ) *ᵥ x₀ = (1 : ℝ) • x₀ := by simp
  have hid_exp : NormedSpace.exp ((-(t * (c + 1))) • (1 : Matrix V V ℝ)) *ᵥ x₀ =
      Real.exp (-(t * (c + 1))) • x₀ := by
    simpa [mul_one] using
      exp_smul_mulVec_of_mulVec_eq (1 : Matrix V V ℝ) hid_eig (-(t * (c + 1)))
  rw [ctrwTrajectory_def, hexp_eq, ← Matrix.mulVec_mulVec, hid_exp]
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (exp_nonneg_of_entry_nonneg hMnn i j)
      (mul_nonneg (Real.exp_pos _).le (hx₀ j))

private lemma exp_neg_smul_mulVec_eigenvectorBasis [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (m : V) (t : ℝ) :
    NormedSpace.exp ((-t) • A) *ᵥ (fun k ↦ (hA.eigenvectorBasis m).ofLp k) =
      Real.exp (-t * hA.eigenvalues m) • (fun k ↦ (hA.eigenvectorBasis m).ofLp k) := by
  exact exp_smul_mulVec_of_mulVec_eq A
    (by ext k; exact congrFun (hA.mulVec_eigenvectorBasis m) k) (-t)

/-- On a nonempty connected finite simple graph `G`, the unweighted continuous-time DeGroot
trajectory `exp(-t L) x₀` converges pointwise at every vertex to the uniform opinion average
`N⁻¹ ∑ k, x₀ k` as `t → ∞` (Section II.C). -/
theorem tendsto_degroot_consensus_of_connected [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (x₀ : V → ℝ) (i : V) :
    Filter.Tendsto
      (fun t : ℝ ↦ (NormedSpace.exp ((-t) • G.lapMatrix ℝ) *ᵥ x₀) i)
      Filter.atTop
      (nhds ((Fintype.card V : ℝ)⁻¹ * ∑ k : V, x₀ k)) := by
  let L := G.lapMatrix ℝ
  have hL : L.IsHermitian := G.isHermitian_lapMatrix ℝ
  let e : V → V → ℝ := fun m k ↦ (hL.eigenvectorBasis m).ofLp k
  let c : V → ℝ := fun m ↦ ∑ k : V, e m k * x₀ k
  have hx₀ : x₀ = ∑ m : V, c m • e m := by
    let v : EuclideanSpace ℝ V := WithLp.toLp 2 x₀
    have hv := hL.eigenvectorBasis.sum_repr v
    ext k
    have hk := congrArg (fun w : EuclideanSpace ℝ V ↦ w.ofLp k) hv
    rw [WithLp.ofLp_sum, Finset.sum_apply] at hk
    have hrhs : (∑ m : V, c m • e m) k = ∑ m : V, c m * e m k := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change v.ofLp k = (∑ m : V, c m • e m) k
    rw [← hk, hrhs]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [hL.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ by dsimp [v, e]; simp [mul_comm]
  have htraj : ∀ t : ℝ,
      (NormedSpace.exp ((-t) • L) *ᵥ x₀) i =
        ∑ m : V, c m * Real.exp (-t * hL.eigenvalues m) * e m i := by
    intro t
    rw [hx₀, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.mulVec_smul, exp_neg_smul_mulVec_eigenvectorBasis hL m t]
    simp only [Pi.smul_apply, smul_eq_mul]; dsimp [e]; ring
  have hlam_nonneg : ∀ m : V, 0 ≤ hL.eigenvalues m := fun m ↦ by
    rw [hL.eigenvalues_eq m]
    simpa [RCLike.re_to_real] using
      (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg ⇑(hL.eigenvectorBasis m)
  have hconst_of_zero : ∀ m : V, hL.eigenvalues m = 0 →
      ∃ α : ℝ, (∀ k : V, e m k = α) ∧ (Fintype.card V : ℝ) * α ^ 2 = 1 := by
    intro m hm0
    have hmul0 : L *ᵥ e m = 0 := by
      have h1 : L *ᵥ e m = hL.eigenvalues m • e m := by
        ext k; exact congrFun (hL.mulVec_eigenvectorBasis m) k
      rw [h1, hm0, zero_smul]
    have hall : ∀ u v : V, e m u = e m v := fun u v ↦
      (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hmul0) u v (hG.preconnected u v)
    let u₀ : V := Classical.arbitrary V
    refine ⟨e m u₀, fun k ↦ hall k u₀, ?_⟩
    have hsq : ‖hL.eigenvectorBasis m‖ ^ 2 = 1 := by
      rw [hL.eigenvectorBasis.orthonormal.1 m, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    have hsum_eq : ∑ k : V, ((hL.eigenvectorBasis m).ofLp k) ^ 2 =
        (Fintype.card V : ℝ) * (e m u₀) ^ 2 := by
      have hsq_k : ∀ k : V, ((hL.eigenvectorBasis m).ofLp k) ^ 2 = (e m u₀) ^ 2 := fun k ↦ by
        rw [show (hL.eigenvectorBasis m).ofLp k = e m u₀ from hall k u₀]
      rw [Finset.sum_congr rfl fun k _ ↦ hsq_k k,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rwa [hsum_eq] at hsq
  have hexists_zero : ∃ m₀ : V, hL.eigenvalues m₀ = 0 := by
    let v₁ : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
    have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by
      have hu := congrArg (fun w : EuclideanSpace ℝ V ↦ w.ofLp (Classical.arbitrary V)) h0
      simp [v₁] at hu
    have hrep : ∃ m₀ : V, hL.eigenvectorBasis.repr v₁ m₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have hv0 := hL.eigenvectorBasis.sum_repr v₁
      simp [hall] at hv0; exact hv₁_ne hv0.symm
    obtain ⟨m₀, hm₀⟩ := hrep
    have hsum_ne : ∑ k : V, e m₀ k ≠ 0 := by
      rw [hL.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct] at hm₀
      simpa [v₁, e, star_trivial] using hm₀
    have hmul_sum : hL.eigenvalues m₀ * ∑ k : V, e m₀ k = 0 := by
      have h1 : hL.eigenvalues m₀ * ∑ k : V, e m₀ k = ∑ k : V, (L *ᵥ e m₀) k := by
        have heq : L *ᵥ e m₀ = hL.eigenvalues m₀ • e m₀ := by
          ext k; exact congrFun (hL.mulVec_eigenvectorBasis m₀) k
        rw [heq, Finset.mul_sum]; simp [Pi.smul_apply, smul_eq_mul]
      rw [h1]
      have hdot : ∑ k : V, (L *ᵥ e m₀) k = (1 : V → ℝ) ⬝ᵥ (L *ᵥ e m₀) := by simp [dotProduct]
      rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        (G.isSymm_lapMatrix ℝ).eq, G.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]
    exact ⟨m₀, (mul_eq_zero.mp hmul_sum).resolve_right hsum_ne⟩
  obtain ⟨m₀, hm₀⟩ := hexists_zero
  obtain ⟨α₀, hα₀_eq, hα₀_sq⟩ := hconst_of_zero m₀ hm₀
  have hm₀_unique : ∀ m : V, hL.eigenvalues m = 0 → m = m₀ := by
    intro m hm; by_contra hne
    obtain ⟨α, hα_eq, hα_sq⟩ := hconst_of_zero m hm
    have horth := (orthonormal_iff_ite.mp hL.eigenvectorBasis.orthonormal) m m₀
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct] at horth
    have hprod0 : (Fintype.card V : ℝ) * (α * α₀) = 0 := by
      have hsum : ∑ k : V, e m₀ k * e m k = (Fintype.card V : ℝ) * (α * α₀) := by
        rw [Finset.sum_congr rfl fun k _ ↦ by rw [hα_eq k, hα₀_eq k, mul_comm],
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simpa [e, star_trivial] using hsum.symm.trans horth
    have ha0 := (mul_eq_zero.mp hprod0).resolve_left
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rcases mul_eq_zero.mp ha0 with ha | ha₀
    · rw [ha, zero_pow two_ne_zero, mul_zero] at hα_sq; exact one_ne_zero hα_sq.symm
    · rw [ha₀, zero_pow two_ne_zero, mul_zero] at hα₀_sq; exact one_ne_zero hα₀_sq.symm
  have hm₀_term : ∀ t : ℝ,
      c m₀ * Real.exp (-t * hL.eigenvalues m₀) * e m₀ i =
        (Fintype.card V : ℝ)⁻¹ * ∑ k : V, x₀ k := by
    intro t; rw [hm₀, mul_zero, Real.exp_zero, mul_one]
    have hα_inv : α₀ ^ 2 = (Fintype.card V : ℝ)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hα₀_sq)
    calc
      c m₀ * e m₀ i = (∑ k : V, α₀ * x₀ k) * α₀ := by dsimp [c]; simp_rw [hα₀_eq]
      _ = α₀ ^ 2 * ∑ k : V, x₀ k := by rw [← Finset.mul_sum]; ring
      _ = (Fintype.card V : ℝ)⁻¹ * ∑ k : V, x₀ k := by rw [hα_inv]
  have hfun_eq : (fun t : ℝ ↦ (NormedSpace.exp ((-t) • L) *ᵥ x₀) i) =
      fun t : ℝ ↦ (Fintype.card V : ℝ)⁻¹ * ∑ k : V, x₀ k +
        ∑ m ∈ Finset.univ.erase m₀, c m * Real.exp (-t * hL.eigenvalues m) * e m i := by
    funext t
    rw [htraj t, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀), hm₀_term t]
  rw [hfun_eq]
  have hrest : Filter.Tendsto
      (fun t : ℝ ↦ ∑ m ∈ Finset.univ.erase m₀, c m * Real.exp (-t * hL.eigenvalues m) * e m i)
      Filter.atTop (nhds 0) := by
    rw [← Finset.sum_const_zero (s := Finset.univ.erase m₀)]
    refine tendsto_finsetSum (Finset.univ.erase m₀) fun m hm ↦ ?_
    have hlam_pos : 0 < hL.eigenvalues m :=
      lt_of_le_of_ne (hlam_nonneg m) fun h0 ↦ (Finset.mem_erase.mp hm).1 (hm₀_unique m h0.symm)
    have hexp_lim : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t * hL.eigenvalues m))
        Filter.atTop (nhds 0) := by
      have harg : ∀ t : ℝ, -t * hL.eigenvalues m = (-hL.eigenvalues m) * t := fun t ↦ by ring
      simp_rw [harg]
      exact Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam_pos))
    simpa using ((tendsto_const_nhds (x := c m)).mul hexp_lim).mul
      (tendsto_const_nhds (x := e m i))
  simpa using (tendsto_const_nhds (x := (Fintype.card V : ℝ)⁻¹ * ∑ k : V, x₀ k)).add hrest

/-- On a nonempty connected finite simple graph `G`, if initial opinions sum to `1`, then the
classical consensus order parameter `r_c(x(t), 1/N)` converges to `1` as `t → ∞` (Sec. II.C). -/
theorem tendsto_classicalConsensusOrder_of_connected [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) {x₀ : V → ℝ}
    (hx₀ : ∑ k : V, x₀ k = 1) :
    Filter.Tendsto
      (fun t : ℝ ↦
        classicalConsensusOrder (NormedSpace.exp ((-t) • G.lapMatrix ℝ) *ᵥ x₀)
          (Fintype.card V : ℝ)⁻¹)
      Filter.atTop (nhds 1) := by
  have hsum_lim : Filter.Tendsto
      (fun t : ℝ ↦ ∑ i : V,
        |(NormedSpace.exp ((-t) • G.lapMatrix ℝ) *ᵥ x₀) i - (Fintype.card V : ℝ)⁻¹|)
      Filter.atTop (nhds 0) := by
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset V))]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hi := tendsto_degroot_consensus_of_connected G hG x₀ i
    rw [hx₀, mul_one] at hi
    simpa using (hi.sub (tendsto_const_nhds (x := (Fintype.card V : ℝ)⁻¹))).abs
  have hmul_lim : Filter.Tendsto
      (fun t : ℝ ↦ 1 - (1 / (2 * (Fintype.card V : ℝ) * (Fintype.card V : ℝ)⁻¹)) *
        ∑ i : V,
          |(NormedSpace.exp ((-t) • G.lapMatrix ℝ) *ᵥ x₀) i - (Fintype.card V : ℝ)⁻¹|)
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hsum_lim)
  refine hmul_lim.congr fun t ↦ ?_
  rw [classicalConsensusOrder_def]

/-- Any limiting state `x* = lim_{t → ∞} exp(t (W - 1)) x₀` of the linear diffusion dynamics
satisfies `(W - 1) *ᵥ x* = 0` (Section II.C, line 296). -/
theorem mulVec_sub_one_eq_zero_of_tendsto_ctrwTrajectory [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (x₀ xStar : V → ℝ)
    (hlim : Filter.Tendsto (ctrwTrajectory W x₀) Filter.atTop (nhds xStar)) :
    (W - 1) *ᵥ xStar = 0 := by
  ext i
  rw [Pi.zero_apply]
  let f : ℝ → ℝ := fun t ↦ ctrwTrajectory W x₀ t i
  have hf_diff : ∀ t : ℝ, HasDerivAt f (((W - 1) *ᵥ ctrwTrajectory W x₀ t) i) t := fun t ↦
    (hasDerivAt_pi.mp (hasDerivAt_ctrwTrajectory W x₀ t)) i
  have hmvt : ∀ t : ℝ, ∃ c ∈ Set.Ioo t (t + 1), deriv f c = f (t + 1) - f t := by
    intro t
    have hlt : t < t + 1 := lt_add_one t
    obtain ⟨c, hcmem, hce⟩ := exists_deriv_eq_slope f hlt
      (fun x _ ↦ (hf_diff x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf_diff x).differentiableAt.differentiableWithinAt)
    have hsub1 : t + 1 - t = (1 : ℝ) := by ring
    rw [hsub1, div_one] at hce
    exact ⟨c, hcmem, hce⟩
  choose c hc_mem hc_eq using hmvt
  have hc_top : Filter.Tendsto c Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun t ↦ (hc_mem t).1.le) Filter.tendsto_id
  have hcont_lin : Continuous (fun v : V → ℝ ↦ ((W - 1) *ᵥ v) i) := by
    simp_rw [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  have hderiv_lim : Filter.Tendsto (fun t ↦ deriv f (c t)) Filter.atTop
      (nhds (((W - 1) *ᵥ xStar) i)) := by
    have heq : (fun t ↦ deriv f (c t)) = fun t ↦ ((W - 1) *ᵥ ctrwTrajectory W x₀ (c t)) i :=
      funext fun t ↦ (hf_diff (c t)).deriv
    rw [heq]
    exact (hcont_lin.tendsto xStar).comp (hlim.comp hc_top)
  have hdiff_lim : Filter.Tendsto (fun t ↦ f (t + 1) - f t) Filter.atTop (nhds 0) := by
    have hfi : Filter.Tendsto f Filter.atTop (nhds (xStar i)) :=
      (continuous_apply i).tendsto xStar |>.comp hlim
    have hfi1 : Filter.Tendsto (fun t ↦ f (t + 1)) Filter.atTop (nhds (xStar i)) :=
      hfi.comp (Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa only [sub_self] using hfi1.sub hfi
  have heq_fn : (fun t ↦ deriv f (c t)) = fun t ↦ f (t + 1) - f t := funext hc_eq
  rw [heq_fn] at hderiv_lim
  exact tendsto_nhds_unique hderiv_lim hdiff_lim

/-- Any limiting state `x* = lim_{t → ∞} exp(t (W - 1)) x₀` of a row-stochastic weighted DeGroot
system is a stationary equilibrium `weightedDegrootField W x* = 0` (Sections II.A and II.C). -/
theorem weightedDegrootField_eq_zero_of_tendsto_ctrwTrajectory [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : W ∈ Matrix.rowStochastic ℝ V) (x₀ xStar : V → ℝ)
    (hlim : Filter.Tendsto (ctrwTrajectory W x₀) Filter.atTop (nhds xStar)) :
    weightedDegrootField W xStar = 0 := by
  rw [← neg_classicalWalkHamiltonian_mulVec_eq_weightedDegrootField hW xStar]
  have hstat := mulVec_sub_one_eq_zero_of_tendsto_ctrwTrajectory W x₀ xStar hlim
  have hneg : -(classicalWalkHamiltonian W *ᵥ xStar) = (W - 1) *ᵥ xStar := by
    rw [classicalWalkHamiltonian_def, ← Matrix.neg_mulVec, neg_sub]
  rw [hneg, hstat]

/-- On a connected finite simple graph `G` with `2 ≤ Fintype.card V`, the weighted DeGroot
trajectory `ctrwTrajectory ((degreeMatrix A)⁻¹ * A) x₀ t` (`A = G.adjMatrix ℝ`) converges
pointwise at every vertex `i` as `t → ∞` to the degree-weighted consensus average
`(∑ k, G.degree k)⁻¹ * ∑ k, G.degree k * x₀ k` (Sections II.A and II.C, lines 206 and 296). -/
theorem tendsto_weightedDegroot_consensus_of_connected [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (x₀ : V → ℝ) (i : V) :
    Filter.Tendsto
      (fun t : ℝ ↦
        ctrwTrajectory ((degreeMatrix (G.adjMatrix ℝ))⁻¹ * G.adjMatrix ℝ) x₀ t i)
      Filter.atTop
      (nhds ((∑ k : V, (G.degree k : ℝ))⁻¹ * ∑ k : V, (G.degree k : ℝ) * x₀ k)) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  let W : Matrix V V ℝ := (degreeMatrix A)⁻¹ * A
  let L : Matrix V V ℝ := G.lapMatrix ℝ
  have hdeg : ∀ u : V, nodeDegree A u ≠ 0 :=
    nodeDegree_adjMatrix_ne_zero_of_connected hG hcard
  have hnd : ∀ u : V, nodeDegree A u = (G.degree u : ℝ) := fun u ↦ by
    rw [nodeDegree_def]
    simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.degree_eq_sum_if_adj]
  have hd_pos : ∀ u : V, (0 : ℝ) < (G.degree u : ℝ) := fun u ↦ by
    have hne : (G.degree u : ℝ) ≠ 0 := hnd u ▸ hdeg u
    exact lt_of_le_of_ne (Nat.cast_nonneg _) hne.symm
  let d : V → ℝ := fun u ↦ (G.degree u : ℝ)
  let s : V → ℝ := fun u ↦ Real.sqrt (d u)
  let sinv : V → ℝ := fun u ↦ (Real.sqrt (d u))⁻¹
  have hs_pos : ∀ u : V, 0 < s u := fun u ↦ Real.sqrt_pos.mpr (hd_pos u)
  have hs_sq : ∀ u : V, s u ^ 2 = d u := fun u ↦ Real.sq_sqrt (hd_pos u).le
  have hs_mul_sinv : ∀ u : V, s u * sinv u = 1 := fun u ↦ mul_inv_cancel₀ (hs_pos u).ne'
  have hsinv_sq : ∀ u : V, sinv u * sinv u = (d u)⁻¹ := fun u ↦ by
    dsimp only [sinv]; rw [← mul_inv, Real.mul_self_sqrt (hd_pos u).le]
  let S : Matrix V V ℝ := Matrix.diagonal s
  let Sinv : Matrix V V ℝ := Matrix.diagonal sinv
  let Lsym : Matrix V V ℝ := Sinv * L * Sinv
  have hS_Sinv : S * Sinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b <;> simp [hab, Matrix.one_apply, hs_mul_sinv]
  have hSinv_S : Sinv * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b <;> simp [hab, Matrix.one_apply, mul_comm, hs_mul_sinv]
  have hDinv_eq : (degreeMatrix A)⁻¹ = Sinv * Sinv := by
    rw [inv_degreeMatrix_eq hdeg, Matrix.diagonal_mul_diagonal]
    congr 1; ext u; rw [hnd u, hsinv_sq u]
  have hLsym_herm : Lsym.IsHermitian := by
    ext a b
    dsimp only [Lsym, L, Sinv]
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply,
      Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← (G.isSymm_lapMatrix ℝ).apply a b]
    ring
  let e : V → V → ℝ := fun m k ↦ (hLsym_herm.eigenvectorBasis m).ofLp k
  let c : V → ℝ := fun m ↦ ∑ k : V, e m k * (s k * x₀ k)
  have hSx₀ : S *ᵥ x₀ = ∑ m : V, c m • e m := by
    let v : EuclideanSpace ℝ V := WithLp.toLp 2 (S *ᵥ x₀)
    have hv := hLsym_herm.eigenvectorBasis.sum_repr v
    ext k
    have hk := congrArg (fun w : EuclideanSpace ℝ V ↦ w.ofLp k) hv
    rw [WithLp.ofLp_sum, Finset.sum_apply] at hk
    have hrhs : (∑ m : V, c m • e m) k = ∑ m : V, c m * e m k := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change v.ofLp k = (∑ m : V, c m • e m) k
    rw [← hk, hrhs]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [hLsym_herm.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [v, e, S]
    simp [Matrix.mulVec_diagonal, mul_comm]
  have hx₀ : x₀ = ∑ m : V, c m • (Sinv *ᵥ e m) := by
    have hmul := congrArg (fun y ↦ Sinv *ᵥ y) hSx₀
    rw [Matrix.mulVec_mulVec, hSinv_S, Matrix.one_mulVec, Matrix.mulVec_sum] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.mulVec_smul]
  have hW_eig : ∀ m : V, (W - 1) *ᵥ (Sinv *ᵥ e m) = (-hLsym_herm.eigenvalues m) • (Sinv *ᵥ e m) :=
    fun m ↦ by
    have hW1 : W - 1 = -(Sinv * Sinv * L) := by
      have hunit : IsUnit (degreeMatrix A).det := by
        rw [degreeMatrix_def, Matrix.det_diagonal]
        exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun u _ ↦ hdeg u)
      have hLdef : L = degreeMatrix A - A := by
        dsimp only [L]
        rw [← combinatorialLaplacian_adjMatrix_eq_lapMatrix G, combinatorialLaplacian_def]
      calc
        W - 1 = (degreeMatrix A)⁻¹ * A - (degreeMatrix A)⁻¹ * degreeMatrix A := by
          rw [Matrix.nonsing_inv_mul _ hunit]
        _ = -((degreeMatrix A)⁻¹ * (degreeMatrix A - A)) := by
          rw [← mul_sub, ← neg_sub (degreeMatrix A) A, mul_neg]
        _ = -(Sinv * Sinv * L) := by rw [← hLdef, hDinv_eq]
    have heig : Lsym *ᵥ e m = hLsym_herm.eigenvalues m • e m := by
      ext k; exact congrFun (hLsym_herm.mulVec_eigenvectorBasis m) k
    calc
      (W - 1) *ᵥ (Sinv *ᵥ e m)
        = -(Sinv *ᵥ ((Sinv * L * Sinv) *ᵥ e m)) := by
          rw [hW1, Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          simp only [Matrix.mul_assoc]
      _ = -(Sinv *ᵥ (hLsym_herm.eigenvalues m • e m)) := by dsimp [Lsym]; rw [heig]
      _ = (-hLsym_herm.eigenvalues m) • (Sinv *ᵥ e m) := by
          rw [Matrix.mulVec_smul, neg_smul]
  have htraj : ∀ t : ℝ,
      ctrwTrajectory W x₀ t i =
        ∑ m : V, c m * Real.exp (-t * hLsym_herm.eigenvalues m) * (sinv i * e m i) := by
    intro t
    rw [ctrwTrajectory_def]
    conv_lhs => rw [hx₀]
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.mulVec_smul, exp_smul_mulVec_of_mulVec_eq (W - 1) (hW_eig m) t]
    simp only [Pi.smul_apply, smul_eq_mul, Sinv, Matrix.mulVec_diagonal]
    rw [mul_assoc, mul_neg, neg_mul]
  have hlam_nonneg : ∀ m : V, 0 ≤ hLsym_herm.eigenvalues m := fun m ↦ by
    rw [hLsym_herm.eigenvalues_eq m]
    have hdot :
        (⇑(hLsym_herm.eigenvectorBasis m) ⬝ᵥ (Lsym *ᵥ ⇑(hLsym_herm.eigenvectorBasis m))) =
          (Sinv *ᵥ ⇑(hLsym_herm.eigenvectorBasis m)) ⬝ᵥ
            (L *ᵥ (Sinv *ᵥ ⇑(hLsym_herm.eigenvectorBasis m))) := by
      have hSinvT : Sinvᵀ = Sinv := Matrix.diagonal_transpose sinv
      calc
        ⇑(hLsym_herm.eigenvectorBasis m) ⬝ᵥ ((Sinv * L * Sinv) *ᵥ ⇑(hLsym_herm.eigenvectorBasis m))
          = ⇑(hLsym_herm.eigenvectorBasis m) ⬝ᵥ
              (Sinv *ᵥ (L *ᵥ (Sinv *ᵥ ⇑(hLsym_herm.eigenvectorBasis m)))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (Sinv *ᵥ ⇑(hLsym_herm.eigenvectorBasis m)) ⬝ᵥ
              (L *ᵥ (Sinv *ᵥ ⇑(hLsym_herm.eigenvectorBasis m))) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSinvT]
    have hnn := (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg
      (Sinv *ᵥ ⇑(hLsym_herm.eigenvectorBasis m))
    simpa [RCLike.re_to_real, hdot] using hnn
  let Dtot : ℝ := ∑ k : V, d k
  have hDtot_pos : 0 < Dtot := Finset.sum_pos (fun k _ ↦ hd_pos k) Finset.univ_nonempty
  have hconst_of_zero : ∀ m : V, hLsym_herm.eigenvalues m = 0 →
      ∃ α : ℝ, (∀ k : V, e m k = α * s k) ∧ Dtot * α ^ 2 = 1 := by
    intro m hm0
    have hLsym0 : Lsym *ᵥ e m = 0 := by
      have h1 : Lsym *ᵥ e m = hLsym_herm.eigenvalues m • e m := by
        ext k; exact congrFun (hLsym_herm.mulVec_eigenvectorBasis m) k
      rw [h1, hm0, zero_smul]
    have hmul0 : L *ᵥ (Sinv *ᵥ e m) = 0 := by
      have hS := congrArg (fun y ↦ S *ᵥ y) hLsym0
      rw [Matrix.mulVec_zero] at hS
      have hassoc : S *ᵥ (Lsym *ᵥ e m) = (S * Sinv) *ᵥ (L *ᵥ (Sinv *ᵥ e m)) := by
        simp only [Lsym, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hassoc, hS_Sinv, Matrix.one_mulVec] at hS
      exact hS
    have hall : ∀ u v : V, (Sinv *ᵥ e m) u = (Sinv *ᵥ e m) v := fun u v ↦
      (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hmul0) u v (hG.preconnected u v)
    let u₀ : V := Classical.arbitrary V
    let α : ℝ := (Sinv *ᵥ e m) u₀
    refine ⟨α, fun k ↦ ?_, ?_⟩
    · have hk : sinv k * e m k = α := by
        simpa [α, Sinv, Matrix.mulVec_diagonal] using hall k u₀
      calc
        e m k = (s k * sinv k) * e m k := by rw [hs_mul_sinv k, one_mul]
        _ = (sinv k * e m k) * s k := by ring
        _ = α * s k := by rw [hk]
    · have hsq : ‖hLsym_herm.eigenvectorBasis m‖ ^ 2 = 1 := by
        rw [hLsym_herm.eigenvectorBasis.orthonormal.1 m, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      have hsum_eq : ∑ k : V, ((hLsym_herm.eigenvectorBasis m).ofLp k) ^ 2 = Dtot * α ^ 2 := by
        have hsq_k : ∀ k : V, ((hLsym_herm.eigenvectorBasis m).ofLp k) ^ 2 = α ^ 2 * d k := by
          intro k
          have hk : sinv k * e m k = α := by
            simpa [α, Sinv, Matrix.mulVec_diagonal] using hall k u₀
          have hek : (hLsym_herm.eigenvectorBasis m).ofLp k = α * s k := by
            calc
              (hLsym_herm.eigenvectorBasis m).ofLp k = e m k := rfl
              _ = (s k * sinv k) * e m k := by rw [hs_mul_sinv k, one_mul]
              _ = (sinv k * e m k) * s k := by ring
              _ = α * s k := by rw [hk]
          rw [hek, mul_pow, hs_sq k]
        simp_rw [hsq_k, ← Finset.mul_sum, Dtot, mul_comm]
      rwa [hsum_eq] at hsq
  have hexists_zero : ∃ m₀ : V, hLsym_herm.eigenvalues m₀ = 0 := by
    let vs : EuclideanSpace ℝ V := WithLp.toLp 2 s
    have hvs_ne : vs ≠ 0 := fun h0 ↦ by
      have hu := congrArg (fun w : EuclideanSpace ℝ V ↦ w.ofLp (Classical.arbitrary V)) h0
      simp only [vs, WithLp.ofLp_zero, Pi.zero_apply] at hu
      exact (hs_pos (Classical.arbitrary V)).ne' hu
    have hrep : ∃ m₀ : V, hLsym_herm.eigenvectorBasis.repr vs m₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have hv0 := hLsym_herm.eigenvectorBasis.sum_repr vs
      simp [hall] at hv0; exact hvs_ne hv0.symm
    obtain ⟨m₀, hm₀⟩ := hrep
    have hsum_ne : ∑ k : V, e m₀ k * s k ≠ 0 := by
      rw [hLsym_herm.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct] at hm₀
      simpa [vs, e, star_trivial, mul_comm] using hm₀
    have hmul_sum : hLsym_herm.eigenvalues m₀ * ∑ k : V, e m₀ k * s k = 0 := by
      have h1 : hLsym_herm.eigenvalues m₀ * ∑ k : V, e m₀ k * s k = s ⬝ᵥ (Lsym *ᵥ e m₀) := by
        have heq : Lsym *ᵥ e m₀ = hLsym_herm.eigenvalues m₀ • e m₀ := by
          ext k; exact congrFun (hLsym_herm.mulVec_eigenvectorBasis m₀) k
        rw [heq, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [h1]
      have hS_dot : s ⬝ᵥ (Lsym *ᵥ e m₀) = (1 : V → ℝ) ⬝ᵥ (L *ᵥ (Sinv *ᵥ e m₀)) := by
        have hSs : Sinv *ᵥ s = (1 : V → ℝ) := by
          ext k; simp [Sinv, Matrix.mulVec_diagonal, mul_comm, hs_mul_sinv k]
        calc
          s ⬝ᵥ ((Sinv * L * Sinv) *ᵥ e m₀)
            = s ⬝ᵥ (Sinv *ᵥ (L *ᵥ (Sinv *ᵥ e m₀))) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = (Sinv *ᵥ s) ⬝ᵥ (L *ᵥ (Sinv *ᵥ e m₀)) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.diagonal_transpose]
          _ = (1 : V → ℝ) ⬝ᵥ (L *ᵥ (Sinv *ᵥ e m₀)) := by rw [hSs]
      rw [hS_dot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        (G.isSymm_lapMatrix ℝ).eq, G.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]
    exact ⟨m₀, (mul_eq_zero.mp hmul_sum).resolve_right hsum_ne⟩
  obtain ⟨m₀, hm₀⟩ := hexists_zero
  obtain ⟨α₀, hα₀_eq, hα₀_sq⟩ := hconst_of_zero m₀ hm₀
  have hm₀_unique : ∀ m : V, hLsym_herm.eigenvalues m = 0 → m = m₀ := by
    intro m hm; by_contra hne
    obtain ⟨α, hα_eq, hα_sq⟩ := hconst_of_zero m hm
    have horth := (orthonormal_iff_ite.mp hLsym_herm.eigenvectorBasis.orthonormal) m m₀
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct] at horth
    have hprod0 : Dtot * (α * α₀) = 0 := by
      have hsum : ∑ k : V, e m₀ k * e m k = Dtot * (α * α₀) := by
        have hterm : ∀ k : V, e m₀ k * e m k = (α * α₀) * d k := fun k ↦ by
          rw [hα₀_eq k, hα_eq k]
          calc
            (α₀ * s k) * (α * s k) = (α * α₀) * (s k ^ 2) := by ring
            _ = (α * α₀) * d k := by rw [hs_sq k]
        simp_rw [hterm, ← Finset.mul_sum, Dtot, mul_comm]
      simpa [e, star_trivial] using hsum.symm.trans horth
    have ha0 := (mul_eq_zero.mp hprod0).resolve_left hDtot_pos.ne'
    rcases mul_eq_zero.mp ha0 with ha | ha₀
    · rw [ha, zero_pow two_ne_zero, mul_zero] at hα_sq; exact one_ne_zero hα_sq.symm
    · rw [ha₀, zero_pow two_ne_zero, mul_zero] at hα₀_sq; exact one_ne_zero hα₀_sq.symm
  have hm₀_term : ∀ t : ℝ,
      c m₀ * Real.exp (-t * hLsym_herm.eigenvalues m₀) * (sinv i * e m₀ i) =
        (Dtot)⁻¹ * ∑ k : V, d k * x₀ k := by
    intro t; rw [hm₀, mul_zero, Real.exp_zero, mul_one]
    have hα_inv : α₀ ^ 2 = Dtot⁻¹ :=
      eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hα₀_sq)
    have hsinvi : sinv i * e m₀ i = α₀ := by
      rw [hα₀_eq i, mul_comm α₀ (s i), ← mul_assoc, mul_comm (sinv i) (s i), hs_mul_sinv i,
        one_mul]
    have hcm0 : c m₀ = α₀ * ∑ k : V, d k * x₀ k := by
      dsimp only [c]
      have hterm : ∀ k : V, e m₀ k * (s k * x₀ k) = α₀ * (d k * x₀ k) := fun k ↦ by
        rw [hα₀_eq k]
        calc
          (α₀ * s k) * (s k * x₀ k) = α₀ * (s k ^ 2 * x₀ k) := by ring
          _ = α₀ * (d k * x₀ k) := by rw [hs_sq k]
      simp_rw [hterm, ← Finset.mul_sum]
    rw [hsinvi, hcm0]
    calc
      (α₀ * ∑ k : V, d k * x₀ k) * α₀ = α₀ ^ 2 * ∑ k : V, d k * x₀ k := by ring
      _ = Dtot⁻¹ * ∑ k : V, d k * x₀ k := by rw [hα_inv]
  have hfun_eq : (fun t : ℝ ↦ ctrwTrajectory W x₀ t i) =
      fun t : ℝ ↦ (Dtot)⁻¹ * ∑ k : V, d k * x₀ k +
        ∑ m ∈ Finset.univ.erase m₀,
          c m * Real.exp (-t * hLsym_herm.eigenvalues m) * (sinv i * e m i) := by
    funext t
    rw [htraj t, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀), hm₀_term t]
  rw [show ((degreeMatrix (G.adjMatrix ℝ))⁻¹ * G.adjMatrix ℝ) = W from rfl, hfun_eq]
  have hrest : Filter.Tendsto
      (fun t : ℝ ↦ ∑ m ∈ Finset.univ.erase m₀,
        c m * Real.exp (-t * hLsym_herm.eigenvalues m) * (sinv i * e m i))
      Filter.atTop (nhds 0) := by
    rw [← Finset.sum_const_zero (s := Finset.univ.erase m₀)]
    refine tendsto_finsetSum (Finset.univ.erase m₀) fun m hm ↦ ?_
    have hlam_pos : 0 < hLsym_herm.eigenvalues m :=
      lt_of_le_of_ne (hlam_nonneg m) fun h0 ↦ (Finset.mem_erase.mp hm).1 (hm₀_unique m h0.symm)
    have hexp_lim : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t * hLsym_herm.eigenvalues m))
        Filter.atTop (nhds 0) := by
      have harg : ∀ t : ℝ, -t * hLsym_herm.eigenvalues m = (-hLsym_herm.eigenvalues m) * t :=
        fun t ↦ by ring
      simp_rw [harg]
      exact Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam_pos))
    simpa using ((tendsto_const_nhds (x := c m)).mul hexp_lim).mul
      (tendsto_const_nhds (x := sinv i * e m i))
  simpa using (tendsto_const_nhds (x := Dtot⁻¹ * ∑ k : V, d k * x₀ k)).add hrest

end ConnectedDeGrootConsensus

section ConsensusOrderParameters

variable {V : Type*}

/-- At exact consensus `x_i = x*` (`N > 0`, `x* ≠ 0`), the classical consensus order parameter
equals `1` (Eq. (12)). -/
theorem classicalConsensusOrder_const [Fintype V] (hV : 0 < Fintype.card V)
    {xStar : ℝ} (hxStar : xStar ≠ 0) :
    classicalConsensusOrder (fun _ : V ↦ xStar) xStar = 1 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV.ne'
  have hden : 2 * (Fintype.card V : ℝ) * xStar ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hN) hxStar
  have hsum : ∑ _i : V, |xStar - xStar| = 0 := by simp
  rw [classicalConsensusOrder_def, hsum]
  calc
    1 - 1 / (2 * (Fintype.card V : ℝ) * xStar) * 0
      = (2 * (Fintype.card V : ℝ) * xStar) / (2 * (Fintype.card V : ℝ) * xStar) := by
          rw [mul_zero, sub_zero, div_self hden]
    _ = 1 := div_self hden

/-- When all opinion mass `N x*` (`x* > 0`) is concentrated on a single node `i₀`, the classical
consensus order parameter attains `1 / N` (Eq. (12)). -/
theorem classicalConsensusOrder_single [Fintype V] [DecidableEq V]
    (hV : 0 < Fintype.card V) {xStar : ℝ} (hxStar : 0 < xStar) (i₀ : V) :
    classicalConsensusOrder (fun i : V ↦ if i = i₀ then (Fintype.card V : ℝ) * xStar else 0)
      xStar = 1 / (Fintype.card V : ℝ) := by
  rw [classicalConsensusOrder_def]
  set N : ℝ := (Fintype.card V : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr hV
  have hNge1 : 1 ≤ N := Nat.one_le_cast.mpr hV
  have hsum : ∑ i : V, |(if i = i₀ then N * xStar else 0) - xStar| = 2 * (N - 1) * xStar := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    have h0 : |N * xStar - xStar| = (N - 1) * xStar := by
      have hnonneg : 0 ≤ (N - 1) * xStar := mul_nonneg (sub_nonneg.mpr hNge1) hxStar.le
      calc |N * xStar - xStar| = |(N - 1) * xStar| := by ring_nf
      _ = (N - 1) * xStar := abs_of_nonneg hnonneg
    have hrest : ∑ i ∈ Finset.univ.erase i₀, |(if i = i₀ then N * xStar else 0) - xStar| =
        (N - 1) * xStar := by
      have hterm : ∀ i ∈ Finset.univ.erase i₀,
          |(if i = i₀ then N * xStar else 0) - xStar| = xStar := by
        intro i hi; simp [(Finset.mem_erase.mp hi).1, abs_of_pos hxStar]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, nsmul_eq_mul,
        Nat.cast_sub hV, Nat.cast_one]
    rw [h0, hrest]; ring
  rw [hsum]; field_simp [hNpos.ne', hxStar.ne']; ring

/-- Sharp lower bound `1 / N ≤ r_c(x, x*)` for nonnegative opinions summing to `N x*` with
`x* > 0` (Eq. (12)). -/
theorem one_div_card_le_classicalConsensusOrder [Fintype V]
    (hV : 0 < Fintype.card V) {xStar : ℝ} (hxStar : 0 < xStar)
    {x : V → ℝ} (hx : ∀ i : V, 0 ≤ x i)
    (hsum : ∑ i : V, x i = (Fintype.card V : ℝ) * xStar) :
    1 / (Fintype.card V : ℝ) ≤ classicalConsensusOrder x xStar := by
  classical
  rw [classicalConsensusOrder_def]
  set N : ℝ := (Fintype.card V : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr hV
  have hNge1 : 1 ≤ N := Nat.one_le_cast.mpr hV
  have habs_le : ∑ i : V, |x i - xStar| ≤ 2 * (N - 1) * xStar := by
    by_cases hle : ∀ i : V, x i ≤ xStar
    · have hzero : ∑ i : V, (xStar - x i) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum,
          sub_self]
      have heq : ∀ i : V, x i = xStar := fun i ↦ by
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hle j)).mp
          hzero i (Finset.mem_univ i)
        linarith
      rw [Finset.sum_eq_zero fun i _ ↦ by rw [heq i, sub_self, abs_zero]]
      exact mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hNge1)) hxStar.le
    · push Not at hle
      obtain ⟨i₀, hi₀⟩ := hle
      let S : Finset V := Finset.univ.filter fun i : V ↦ xStar ≤ x i
      have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.le⟩
      have hScard : (1 : ℝ) ≤ (S.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨i₀, hi₀S⟩)
      have hsplit_abs : ∑ i : V, |x i - xStar| =
          ∑ i ∈ S, (x i - xStar) + ∑ i ∈ Sᶜ, (xStar - x i) := by
        rw [← Finset.sum_add_sum_compl S (fun i ↦ |x i - xStar|)]
        congr 1
        · exact Finset.sum_congr rfl fun i hi ↦
            abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2)
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hnot : ¬ xStar ≤ x i := fun h ↦
            (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hnot)), neg_sub]
      have hbal : ∑ i ∈ Sᶜ, (xStar - x i) = ∑ i ∈ S, (x i - xStar) := by
        have htot : ∑ i ∈ S, (x i - xStar) + ∑ i ∈ Sᶜ, (x i - xStar) = 0 := by
          rw [Finset.sum_add_sum_compl S (fun i ↦ x i - xStar), Finset.sum_sub_distrib, hsum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_self]
        have hneg : ∑ i ∈ Sᶜ, (xStar - x i) = -∑ i ∈ Sᶜ, (x i - xStar) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        linarith
      rw [hsplit_abs, hbal, ← two_mul]
      have hS_sum : ∑ i ∈ S, x i ≤ N * xStar :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦ hx i).trans
          hsum.le
      have hdiff : ∑ i ∈ S, (x i - xStar) ≤ (N - 1) * xStar := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hcx : 1 * xStar ≤ (S.card : ℝ) * xStar :=
          mul_le_mul_of_nonneg_right hScard hxStar.le
        linarith
      linarith
  have hdenom : 0 < 2 * N * xStar := by positivity
  have hfrac : (1 / (2 * N * xStar)) * ∑ i : V, |x i - xStar| ≤ 1 - 1 / N := by
    calc (1 / (2 * N * xStar)) * ∑ i : V, |x i - xStar|
        ≤ (1 / (2 * N * xStar)) * (2 * (N - 1) * xStar) :=
          mul_le_mul_of_nonneg_left habs_le (by positivity)
      _ = 1 - 1 / N := by field_simp [hNpos.ne', hxStar.ne']
  linarith

/-- For nonnegative opinions summing to `N x*` with `x* > 0`, the classical consensus order
parameter lies in `[0, 1]` (Eq. (12)). -/
theorem classicalConsensusOrder_nonneg_le_one [Fintype V]
    (hV : 0 < Fintype.card V) {xStar : ℝ} (hxStar : 0 < xStar)
    {x : V → ℝ} (hx : ∀ i : V, 0 ≤ x i)
    (hsum : ∑ i : V, x i = (Fintype.card V : ℝ) * xStar) :
    0 ≤ classicalConsensusOrder x xStar ∧ classicalConsensusOrder x xStar ≤ 1 := by
  refine ⟨?_, ?_⟩
  · have hlow := one_div_card_le_classicalConsensusOrder hV hxStar hx hsum
    have hpos : (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) := by positivity
    exact hpos.trans hlow
  · rw [classicalConsensusOrder_def]
    have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
    have hfrac : 0 ≤ (1 / (2 * (Fintype.card V : ℝ) * xStar)) * ∑ i : V, |x i - xStar| := by
      have habs : 0 ≤ ∑ i : V, |x i - xStar| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      positivity
    linarith

end ConsensusOrderParameters

end

end Papers.arxiv_2212_06257
