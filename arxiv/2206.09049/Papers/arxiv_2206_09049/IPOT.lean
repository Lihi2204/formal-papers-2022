module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qichen Liao, Zihao Wang, Jing Chen, Bo Bai,
   Shi Jin, Hao Wu, "Fast Sinkhorn II: Collinear Triangular Matrix and Linear Time Accurate
   Computation of Optimal Transport", arXiv:2206.09049, https://arxiv.org/abs/2206.09049, DOI:
   https://doi.org/10.1007/s10915-023-02403-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Data.Matrix.EntropicTransport
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Discrete Wasserstein-1 Metric and the Inexact Proximal Point Method (IPOT)

This module formalizes the mathematical foundations of discrete optimal transport under $\ell^1$
ground costs and the Inexact Proximal Point Method (IPOT) under standard Lean axioms.

Given two finite discrete probability vectors $u$ and $v$ and a cost matrix $C$, the discrete
optimal transport problem minimizes the Frobenius inner product $\langle C, \Gamma \rangle$ over
the transport polytope of nonnegative couplings $\Gamma$ satisfying the row-sum and column-sum
marginal constraints $\Gamma \mathbf{1} = u$ and $\Gamma^\top \mathbf{1} = v$.

To avoid the small-regularization numerical instability of standard entropic Sinkhorn, the IPOT
method solves a sequence of proximal point subproblems regularized by the Kullback–Leibler Bregman
divergence $D_h(\Gamma, \Gamma^{(t)})$ with step parameter $\delta > 0$. Rewriting each proximal
objective in terms of relative entropy against the Hadamard product $Q^{(t)} = K \odot \Gamma^{(t)}$
of the Gibbs kernel $K_{ij} = e^{-C_{ij}/\delta}$ with the current plan $\Gamma^{(t)}$ shows that
each proximal subproblem admits a unique strictly positive minimizer characterized as a Sinkhorn
diagonal scaling $\mathrm{diag}(\phi) Q^{(t)} \mathrm{diag}(\psi)$ satisfying the marginal
equations. Each outer iteration performs $L$ inner Sinkhorn scaling updates followed by a diagonal
matrix scaling update, preserving strict positivity and exact row marginals. Finally, for
nonnegative discrete densities that contain zero entries, adding a positive shift $\eta > 0$ and
renormalizing yields strictly positive probability vectors suitable for Sinkhorn and IPOT scaling.

## Main declarations

* `Papers.«arxiv-2206.09049».IsProbVec`: predicate for discrete probability distributions
  ($u_i \ge 0$ and $\sum_i u_i = 1$).
* `Papers.«arxiv-2206.09049».l1CostMatrix`: pairwise $\ell^1$ ground cost matrix
  $C_{ij} = \sum_k |x_{ik} - y_{jk}|$.
* `Papers.«arxiv-2206.09049».wasserstein1`: discrete optimal transport value
  $\inf_{\Gamma \in \Pi(u, v)} \langle C, \Gamma \rangle$, with attainment
  `exists_isLeast_wasserstein1` and `exists_mem_transportPolytope_wasserstein1_eq`.
* `Papers.«arxiv-2206.09049».klBregmanDiv`: Kullback–Leibler Bregman divergence on matrices, with
  positivity and equality characterization `klBregmanDiv_eq_zero_iff`.
* `Papers.«arxiv-2206.09049».gibbsKernel` and `Papers.«arxiv-2206.09049».ipotSubproblemObj`:
  the Gibbs kernel $K_{ij} = e^{-C_{ij}/\delta}$ and the IPOT proximal objective, together with
  `ipotSubproblemObj_eq_relEntropy`, `isMinOn_ipotSubproblemObj_iff_exists_scaling`, and
  `existsUnique_isMinOn_ipotSubproblemObj`.
* `Papers.«arxiv-2206.09049».vecDiv`, `Papers.«arxiv-2206.09049».ipotInnerStep`,
  `Papers.«arxiv-2206.09049».IPOTState`, `Papers.«arxiv-2206.09049».ipotInit`,
  `Papers.«arxiv-2206.09049».ipotOuterStep`, and `Papers.«arxiv-2206.09049».ipotRun`: the
  Sinkhorn inner step and IPOT outer iteration, with fixed-point soundness
  `ipotInnerStep_eq_self_iff`, strict positivity `ipotRun_pos`, and row-marginal exactness
  `ipotRun_Γ_mulVec_one`.
* `Papers.«arxiv-2206.09049».shiftNormalize` and `Papers.«arxiv-2206.09049».shiftedWasserstein1`:
  shift-normalized discrete densities and rescaled Wasserstein-1 functional, with
  `isProbVec_shiftNormalize` and `shiftNormalize_pos`.

## Source correspondence

* Section 2 (`\label{sec:2}`), Equation `(2.1)` (`\label{eqn:ot}`): `IsProbVec`, `l1CostMatrix`,
  `wasserstein1`, `hasMarginals_iff_mulVec_one`, `exists_mem_transportPolytope_wasserstein1_eq`.
* Section 2, Equations `(2.2)`–`(2.3)` (`\label{eqn:ipotproblem}`, `\label{solution}`):
  `klBregmanDiv`, `gibbsKernel`, `ipotSubproblemObj`, `ipotSubproblemObj_eq_relEntropy`,
  `isDiagonalScaling_iff_eq_diagonal_mul_diagonal`, `hasMarginals_diagonal_mul_diagonal_iff`,
  `isMinOn_ipotSubproblemObj_iff_exists_scaling`, `existsUnique_isMinOn_ipotSubproblemObj`.
* Section 2, Equation `(2.4)` (`\label{update_sinkhorn}`) and Algorithm 1 (`\label{alg:IPOT}`):
  `vecDiv`, `ipotInnerStep`, `ipotInnerStep_eq_self_iff`, `IPOTState`, `ipotInit`,
  `ipotOuterStep`, `ipotRun`, `ipotRun_pos`, `ipotRun_Γ_mulVec_one`.
* Section 6 (`\label{sec:5}`), Equation `(6.1)` (`\label{eqn:shift}`): `shiftNormalize`,
  `shiftedWasserstein1`, `isProbVec_shiftNormalize`, `shiftNormalize_pos`.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2206_09049

/-! ### Discrete probability vectors and transport polytopes -/

/-- A vector `u` indexed by a finite type `ι` is a discrete probability distribution if all of its
entries are nonnegative and sum to `1`. -/
def IsProbVec {ι : Type*} [Fintype ι] (u : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1

/-- Definitional expansion of `IsProbVec`. -/
theorem isProbVec_def {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    IsProbVec u = ((∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1) := by
  rfl

/-- Characterization of `IsProbVec` by entrywise nonnegativity and unit total mass. -/
@[simp, grind =]
theorem isProbVec_iff {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    IsProbVec u ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 := by
  rfl

/-- Every coordinate of a discrete probability vector is nonnegative. -/
theorem IsProbVec.nonneg {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : IsProbVec u) (i : ι) :
    0 ≤ u i :=
  hu.1 i

/-- The coordinates of a discrete probability vector sum to `1`. -/
theorem IsProbVec.sum_eq_one {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : IsProbVec u) :
    ∑ i, u i = 1 :=
  hu.2

/-- Every coordinate of a discrete probability vector is at most `1`. -/
theorem IsProbVec.le_one {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : IsProbVec u) (i : ι) :
    u i ≤ 1 :=
  hu.sum_eq_one ▸ Finset.single_le_sum (fun j _ ↦ hu.nonneg j) (Finset.mem_univ i)

/-- The index type of a discrete probability vector is nonempty. -/
theorem IsProbVec.nonempty {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : IsProbVec u) :
    Nonempty ι :=
  Finset.univ_nonempty_iff.mp
    (Finset.nonempty_of_sum_ne_zero (by rw [hu.sum_eq_one]; exact one_ne_zero))

/-- Every discrete probability vector has at least one strictly positive coordinate. -/
theorem IsProbVec.exists_pos {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : IsProbVec u) :
    ∃ i, 0 < u i := by
  by_contra h
  push Not at h
  have hzero : ∀ i, u i = 0 := fun i ↦ le_antisymm (h i) (hu.nonneg i)
  have hsum : ∑ i, u i = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
  linarith [hu.sum_eq_one]

/-- The uniform distribution `i ↦ 1 / card ι` on a nonempty finite type is a probability vector. -/
theorem isProbVec_const_inv_card (ι : Type*) [Fintype ι] [Nonempty ι] :
    IsProbVec (fun _ : ι ↦ (1 : ℝ) / Fintype.card ι) := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun _ ↦ by positivity, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hcard.ne']

/-- Row and column marginal constraints `Matrix.HasMarginals Γ u v` are equivalent to the
matrix-vector identities `Γ *ᵥ 1 = u` and `Γᵀ *ᵥ 1 = v`. -/
theorem hasMarginals_iff_mulVec_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Γ : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    Matrix.HasMarginals Γ u v ↔ Γ *ᵥ 1 = u ∧ Γᵀ *ᵥ 1 = v := by
  simp [Matrix.hasMarginals_def, funext_iff, Matrix.mulVec, dotProduct]

/-- Membership in `Matrix.transportPolytope u v` is equivalent to entrywise nonnegativity together
with `Γ *ᵥ 1 = u` and `Γᵀ *ᵥ 1 = v`. -/
theorem mem_transportPolytope_iff_mulVec_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Γ : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    Γ ∈ Matrix.transportPolytope u v ↔
      (∀ i j, 0 ≤ Γ i j) ∧ Γ *ᵥ 1 = u ∧ Γᵀ *ᵥ 1 = v := by
  rw [Matrix.mem_transportPolytope, hasMarginals_iff_mulVec_one]

/-- The transport polytope `Matrix.transportPolytope u v` is compact for any `u` and `v`. -/
theorem isCompact_transportPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) :
    IsCompact (Matrix.transportPolytope u v) := by
  have hEq : Matrix.transportPolytope u v =
      {P : Matrix ι κ ℝ | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P u v} := by
    ext P
    exact Matrix.mem_transportPolytope
  rw [hEq]
  exact Matrix.isCompact_setOf_nonneg_hasMarginals u v

/-- The outer product coupling `Matrix.vecMulVec u v` of two probability vectors belongs to their
transport polytope. -/
theorem vecMulVec_mem_transportPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u : ι → ℝ} {v : κ → ℝ} (hu : IsProbVec u) (hv : IsProbVec v) :
    Matrix.vecMulVec u v ∈ Matrix.transportPolytope u v := by
  rw [Matrix.mem_transportPolytope]
  refine ⟨fun i j ↦ mul_nonneg (hu.nonneg i) (hv.nonneg j), ?_⟩
  rw [Matrix.hasMarginals_def]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp [Matrix.vecMulVec_apply, ← Finset.mul_sum, hv.sum_eq_one]
  · simp [Matrix.vecMulVec_apply, ← Finset.sum_mul, hu.sum_eq_one]

/-- The transport polytope between any two discrete probability vectors is nonempty. -/
theorem transportPolytope_nonempty_of_isProbVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u : ι → ℝ} {v : κ → ℝ} (hu : IsProbVec u) (hv : IsProbVec v) :
    (Matrix.transportPolytope u v).Nonempty :=
  ⟨Matrix.vecMulVec u v, vecMulVec_mem_transportPolytope hu hv⟩

/-- For any entrywise nonnegative vector `u`, the diagonal matrix `Matrix.diagonal u` belongs to
the self-transport polytope `Matrix.transportPolytope u u`. -/
theorem diagonal_mem_transportPolytope {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) :
    Matrix.diagonal u ∈ Matrix.transportPolytope u u := by
  rw [Matrix.mem_transportPolytope]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      simpa using hu i
    · simp [Matrix.diagonal_apply_ne _ hij]
  · rw [Matrix.hasMarginals_def]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [Finset.sum_eq_single i (fun j _ hj ↦ Matrix.diagonal_apply_ne _ hj.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi), Matrix.diagonal_apply_eq]
    · rw [Finset.sum_eq_single j (fun i _ hi ↦ Matrix.diagonal_apply_ne _ hi)
        (fun hj ↦ absurd (Finset.mem_univ j) hj), Matrix.diagonal_apply_eq]

/-! ### Pairwise $\ell^1$ ground cost matrix -/

/-- The pairwise $\ell^1$ cost matrix between point configurations `x : ι → d → ℝ` and
`y : κ → d → ℝ`, with entries `C i j = ∑ k, |x i k - y j k|`. -/
def l1CostMatrix {ι κ d : Type*} [Fintype d] (x : ι → d → ℝ) (y : κ → d → ℝ) :
    Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ ∑ k, |x i k - y j k|

/-- Definitional expansion of `l1CostMatrix`. -/
theorem l1CostMatrix_def {ι κ d : Type*} [Fintype d] (x : ι → d → ℝ) (y : κ → d → ℝ) :
    l1CostMatrix x y = Matrix.of fun i j ↦ ∑ k, |x i k - y j k| := by
  rfl

/-- Entrywise formula for `l1CostMatrix`. -/
@[simp, grind =]
theorem l1CostMatrix_apply {ι κ d : Type*} [Fintype d]
    (x : ι → d → ℝ) (y : κ → d → ℝ) (i : ι) (j : κ) :
    l1CostMatrix x y i j = ∑ k, |x i k - y j k| := by
  rfl

/-- Every entry of an $\ell^1$ cost matrix is nonnegative. -/
theorem l1CostMatrix_nonneg {ι κ d : Type*} [Fintype d]
    (x : ι → d → ℝ) (y : κ → d → ℝ) (i : ι) (j : κ) :
    0 ≤ l1CostMatrix x y i j :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Diagonal entries of the $\ell^1$ cost matrix of a point configuration with itself vanish. -/
theorem l1CostMatrix_self_diag {ι d : Type*} [Fintype d] (x : ι → d → ℝ) (i : ι) :
    l1CostMatrix x x i i = 0 := by
  simp

/-- Transposing the $\ell^1$ cost matrix swaps the two point configurations. -/
@[simp]
theorem l1CostMatrix_transpose {ι κ d : Type*} [Fintype d]
    (x : ι → d → ℝ) (y : κ → d → ℝ) :
    (l1CostMatrix x y)ᵀ = l1CostMatrix y x := by
  ext j i
  simp [abs_sub_comm]

/-- Entrywise symmetry of `l1CostMatrix` upon swapping arguments. -/
theorem l1CostMatrix_symm_apply {ι κ d : Type*} [Fintype d]
    (x : ι → d → ℝ) (y : κ → d → ℝ) (i : ι) (j : κ) :
    l1CostMatrix x y i j = l1CostMatrix y x j i := by
  simp [abs_sub_comm]

/-- Pointwise triangle inequality for `l1CostMatrix`. -/
theorem l1CostMatrix_triangle {ι κ μ d : Type*} [Fintype d]
    (x : ι → d → ℝ) (y : κ → d → ℝ) (z : μ → d → ℝ) (i : ι) (j : κ) (m : μ) :
    l1CostMatrix x z i m ≤ l1CostMatrix x y i j + l1CostMatrix y z j m := by
  simp only [l1CostMatrix_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ abs_sub_le (x i k) (y j k) (z m k)

/-- One-dimensional specialization of `l1CostMatrix` over `Fin 1`. -/
theorem l1CostMatrix_fin_one {ι κ : Type*} (p : ι → ℝ) (q : κ → ℝ) (i : ι) (j : κ) :
    l1CostMatrix (fun i (_ : Fin 1) ↦ p i) (fun j (_ : Fin 1) ↦ q j) i j = |p i - q j| := by
  simp

/-- Two-dimensional specialization of `l1CostMatrix` over `Fin 2`. -/
theorem l1CostMatrix_fin_two {ι κ : Type*}
    (p : ι → Fin 2 → ℝ) (q : κ → Fin 2 → ℝ) (i : ι) (j : κ) :
    l1CostMatrix p q i j = |p i 0 - q j 0| + |p i 1 - q j 1| := by
  simp [Fin.sum_univ_two]

/-! ### Discrete optimal transport and Wasserstein-1 distance -/

/-- The discrete optimal transport (Wasserstein-1) value for cost matrix `C` and marginals `u` and
`v`, defined as the infimum of the Frobenius inner product `⟪C, Γ⟫_ℝ` over `Γ` in
`Matrix.transportPolytope u v`. -/
noncomputable def wasserstein1 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) : ℝ :=
  sInf ((fun Γ ↦ ⟪C, Γ⟫_ℝ) '' Matrix.transportPolytope u v)

/-- Definitional expansion of `wasserstein1`. -/
theorem wasserstein1_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    wasserstein1 C u v = sInf ((fun Γ ↦ ⟪C, Γ⟫_ℝ) '' Matrix.transportPolytope u v) := by
  rfl

private theorem continuous_frobenius_inner_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) : Continuous (fun Γ : Matrix ι κ ℝ ↦ ⟪C, Γ⟫_ℝ) := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul]
  fun_prop

private theorem isCompact_image_transportPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    IsCompact ((fun Γ ↦ ⟪C, Γ⟫_ℝ) '' Matrix.transportPolytope u v) :=
  (isCompact_transportPolytope u v).image (continuous_frobenius_inner_right C)

/-- The optimal transport value `wasserstein1 C u v` is bounded above by the transport cost
`⟪C, Γ⟫_ℝ` of any feasible coupling `Γ ∈ Matrix.transportPolytope u v`. -/
theorem wasserstein1_le_frobenius_inner {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) {u : ι → ℝ} {v : κ → ℝ} {Γ : Matrix ι κ ℝ}
    (hΓ : Γ ∈ Matrix.transportPolytope u v) :
    wasserstein1 C u v ≤ ⟪C, Γ⟫_ℝ :=
  csInf_le (isCompact_image_transportPolytope C u v).bddBelow ⟨Γ, hΓ, rfl⟩

/-- When the transport polytope is nonempty, any uniform lower bound on `⟪C, Γ⟫_ℝ` across feasible
couplings is a lower bound on `wasserstein1 C u v`. -/
theorem le_wasserstein1 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) {u : ι → ℝ} {v : κ → ℝ}
    (hne : (Matrix.transportPolytope u v).Nonempty) {b : ℝ}
    (hb : ∀ Γ ∈ Matrix.transportPolytope u v, b ≤ ⟪C, Γ⟫_ℝ) :
    b ≤ wasserstein1 C u v := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨Γ, hΓ, rfl⟩
  exact hb Γ hΓ

/-- For discrete probability vectors `u` and `v`, the infimum defining `wasserstein1 C u v` is
attained as a least element on `Matrix.transportPolytope u v`. -/
theorem exists_isLeast_wasserstein1 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) {u : ι → ℝ} {v : κ → ℝ} (hu : IsProbVec u) (hv : IsProbVec v) :
    ∃ Γ ∈ Matrix.transportPolytope u v,
      IsLeast ((fun P ↦ ⟪C, P⟫_ℝ) '' Matrix.transportPolytope u v) ⟪C, Γ⟫_ℝ := by
  obtain ⟨Γ, hΓ, hmin⟩ :=
    (isCompact_transportPolytope u v).exists_isMinOn
      (transportPolytope_nonempty_of_isProbVec hu hv)
      (continuous_frobenius_inner_right C).continuousOn
  refine ⟨Γ, hΓ, ⟨Γ, hΓ, rfl⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact isMinOn_iff.mp hmin P hP

/-- For discrete probability vectors `u` and `v`, there exists an optimal transport plan
`Γ ∈ Matrix.transportPolytope u v` achieving `⟪C, Γ⟫_ℝ = wasserstein1 C u v`. -/
theorem exists_mem_transportPolytope_wasserstein1_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) {u : ι → ℝ} {v : κ → ℝ} (hu : IsProbVec u) (hv : IsProbVec v) :
    ∃ Γ ∈ Matrix.transportPolytope u v,
      ⟪C, Γ⟫_ℝ = wasserstein1 C u v ∧
        ∀ P ∈ Matrix.transportPolytope u v, ⟪C, Γ⟫_ℝ ≤ ⟪C, P⟫_ℝ := by
  obtain ⟨Γ, hΓ, hLeast⟩ := exists_isLeast_wasserstein1 C hu hv
  refine ⟨Γ, hΓ, hLeast.csInf_eq.symm, fun P hP ↦ hLeast.2 ⟨P, hP, rfl⟩⟩

/-- When the cost matrix has nonnegative entries and `u`, `v` are probability vectors,
`wasserstein1 C u v` is nonnegative. -/
theorem wasserstein1_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hu : IsProbVec u) (hv : IsProbVec v) :
    0 ≤ wasserstein1 C u v := by
  obtain ⟨Γ, hΓ, hEq, _⟩ := exists_mem_transportPolytope_wasserstein1_eq C hu hv
  have hΓ0 := (Matrix.mem_transportPolytope.mp hΓ).1
  rw [← hEq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC i j) (hΓ0 i j)

/-- For a nonnegative cost matrix with zero diagonal and a probability vector `u`, the
self-transport cost `wasserstein1 C u u` vanishes. -/
theorem wasserstein1_self_eq_zero {ι : Type*} [Fintype ι]
    {C : Matrix ι ι ℝ} {u : ι → ℝ}
    (hC_diag : ∀ i, C i i = 0) (hC_nonneg : ∀ i j, 0 ≤ C i j) (hu : IsProbVec u) :
    wasserstein1 C u u = 0 := by
  classical
  refine le_antisymm ?_ (wasserstein1_nonneg hC_nonneg hu hu)
  have hle := wasserstein1_le_frobenius_inner C (diagonal_mem_transportPolytope hu.nonneg)
  have hzero : ⟪C, Matrix.diagonal u⟫_ℝ = 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [hC_diag i]
    · simp [Matrix.diagonal_apply_ne _ hij]
  linarith

/-- Transposing the cost matrix and exchanging the two marginals leaves `wasserstein1` unchanged. -/
theorem wasserstein1_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    wasserstein1 Cᵀ v u = wasserstein1 C u v := by
  have himg : ((fun Γ ↦ ⟪Cᵀ, Γ⟫_ℝ) '' Matrix.transportPolytope v u) =
      ((fun Γ ↦ ⟪C, Γ⟫_ℝ) '' Matrix.transportPolytope u v) := by
    ext r
    constructor
    · rintro ⟨Γ, hΓ, rfl⟩
      obtain ⟨hΓ0, hΓm⟩ := Matrix.mem_transportPolytope.mp hΓ
      obtain ⟨hrow, hcol⟩ := (Matrix.hasMarginals_def Γ v u).mp hΓm
      refine ⟨Γᵀ, Matrix.mem_transportPolytope.mpr
        ⟨fun i j ↦ hΓ0 j i, (Matrix.hasMarginals_def _ _ _).mpr ⟨hcol, hrow⟩⟩, ?_⟩
      dsimp only
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
        Finset.sum_comm]
      simp only [Matrix.transpose_apply]
    · rintro ⟨Γ, hΓ, rfl⟩
      obtain ⟨hΓ0, hΓm⟩ := Matrix.mem_transportPolytope.mp hΓ
      obtain ⟨hrow, hcol⟩ := (Matrix.hasMarginals_def Γ u v).mp hΓm
      refine ⟨Γᵀ, Matrix.mem_transportPolytope.mpr
        ⟨fun j i ↦ hΓ0 i j, (Matrix.hasMarginals_def _ _ _).mpr ⟨hcol, hrow⟩⟩, ?_⟩
      dsimp only
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
        Finset.sum_comm]
      simp only [Matrix.transpose_apply]
  rw [wasserstein1_def, wasserstein1_def, himg]

/-! ### KL Bregman divergence, Gibbs kernel, and IPOT proximal subproblem -/

/-- The Kullback–Leibler Bregman divergence between matrices `A` and `B`, defined as
`Matrix.relEntropy A B - ∑ i, ∑ j, A i j + ∑ i, ∑ j, B i j`. -/
noncomputable def klBregmanDiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℝ) : ℝ :=
  Matrix.relEntropy A B - ∑ i, ∑ j, A i j + ∑ i, ∑ j, B i j

/-- Definitional expansion of `klBregmanDiv`. -/
theorem klBregmanDiv_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℝ) :
    klBregmanDiv A B = Matrix.relEntropy A B - ∑ i, ∑ j, A i j + ∑ i, ∑ j, B i j := by
  rfl

/-- Entrywise sum representation of `klBregmanDiv`. -/
theorem klBregmanDiv_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℝ) :
    klBregmanDiv A B =
      ∑ i, ∑ j, (A i j * Real.log (A i j) - A i j * Real.log (B i j) - A i j + B i j) := by
  simp only [klBregmanDiv_def, Matrix.relEntropy_def, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

/-- For strictly positive matrices `A` and `B`, `klBregmanDiv A B` equals
`∑ i, ∑ j, (A i j * log (A i j / B i j) - A i j + B i j)`. -/
theorem klBregmanDiv_eq_sum_div {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A B : Matrix ι κ ℝ} (hA : ∀ i j, 0 < A i j) (hB : ∀ i j, 0 < B i j) :
    klBregmanDiv A B =
      ∑ i, ∑ j, (A i j * Real.log (A i j / B i j) - A i j + B i j) := by
  rw [klBregmanDiv_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.log_div (hA i j).ne' (hB i j).ne']
  ring

/-- The KL Bregman divergence of any matrix from itself is zero. -/
@[simp]
theorem klBregmanDiv_self {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    klBregmanDiv A A = 0 := by
  rw [klBregmanDiv_def, Matrix.relEntropy_self]
  ring

/-- Quantitative Hellinger lower bound on the KL Bregman divergence for `A ≥ 0` and `B > 0`. -/
theorem sum_sum_sq_sqrt_sub_sqrt_le_klBregmanDiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A B : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 < B i j) :
    ∑ i, ∑ j, (√(A i j) - √(B i j)) ^ 2 ≤ klBregmanDiv A B := by
  rw [klBregmanDiv_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hcell := TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub (hB i j) (hA i j)
  linarith

/-- Nonnegativity of the KL Bregman divergence for entrywise nonnegative `A` and strictly positive
`B`. -/
theorem klBregmanDiv_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A B : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 < B i j) :
    0 ≤ klBregmanDiv A B :=
  le_trans (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sum_sum_sq_sqrt_sub_sqrt_le_klBregmanDiv hA hB)

/-- For entrywise nonnegative `A` and strictly positive `B`, `klBregmanDiv A B = 0` holds if and
only if `A = B`. -/
theorem klBregmanDiv_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A B : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 < B i j) :
    klBregmanDiv A B = 0 ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ klBregmanDiv_self A⟩
  have hle := sum_sum_sq_sqrt_sub_sqrt_le_klBregmanDiv hA hB
  rw [h] at hle
  have hrow : ∀ i, 0 ≤ ∑ j, (√(A i j) - √(B i j)) ^ 2 :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hrow i).mp
    (le_antisymm hle (Finset.sum_nonneg fun i _ ↦ hrow i))
  ext i j
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    (hzero i (Finset.mem_univ i)) j (Finset.mem_univ j)
  rw [sq_eq_zero_iff, sub_eq_zero] at hij
  rw [← Real.sq_sqrt (hA i j), ← Real.sq_sqrt (hB i j).le, hij]

/-- The Gibbs kernel matrix `K` associated with cost matrix `C` and regularization parameter `δ`,
with entries `exp (-C i j / δ)`. -/
noncomputable def gibbsKernel {ι κ : Type*} (C : Matrix ι κ ℝ) (δ : ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ Real.exp (-C i j / δ)

/-- Definitional expansion of `gibbsKernel`. -/
theorem gibbsKernel_def {ι κ : Type*} (C : Matrix ι κ ℝ) (δ : ℝ) :
    gibbsKernel C δ = Matrix.of fun i j ↦ Real.exp (-C i j / δ) := by
  rfl

/-- Entrywise formula for `gibbsKernel`. -/
@[simp, grind =]
theorem gibbsKernel_apply {ι κ : Type*} (C : Matrix ι κ ℝ) (δ : ℝ) (i : ι) (j : κ) :
    gibbsKernel C δ i j = Real.exp (-C i j / δ) := by
  rfl

/-- Every entry of `gibbsKernel C δ` is strictly positive. -/
theorem gibbsKernel_pos {ι κ : Type*} (C : Matrix ι κ ℝ) (δ : ℝ) (i : ι) (j : κ) :
    0 < gibbsKernel C δ i j :=
  Real.exp_pos _

/-- Transposing `gibbsKernel C δ` yields `gibbsKernel Cᵀ δ`. -/
@[simp]
theorem gibbsKernel_transpose {ι κ : Type*} (C : Matrix ι κ ℝ) (δ : ℝ) :
    (gibbsKernel C δ)ᵀ = gibbsKernel Cᵀ δ := by
  ext j i
  simp

/-- The Hadamard product `gibbsKernel C δ ⊙ Γt` is entrywise strictly positive whenever `Γt` is. -/
theorem hadamard_gibbsKernel_pos {ι κ : Type*} (C : Matrix ι κ ℝ) (δ : ℝ)
    {Γt : Matrix ι κ ℝ} (hΓt : ∀ i j, 0 < Γt i j) (i : ι) (j : κ) :
    0 < (gibbsKernel C δ ⊙ Γt) i j :=
  mul_pos (gibbsKernel_pos C δ i j) (hΓt i j)

/-- The objective functional `⟪C, Γ⟫_ℝ + δ * klBregmanDiv Γ Γt` of a single IPOT proximal point
subproblem at reference plan `Γt` and parameter `δ`. -/
noncomputable def ipotSubproblemObj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C Γt : Matrix ι κ ℝ) (δ : ℝ) (Γ : Matrix ι κ ℝ) : ℝ :=
  ⟪C, Γ⟫_ℝ + δ * klBregmanDiv Γ Γt

/-- Definitional expansion of `ipotSubproblemObj`. -/
theorem ipotSubproblemObj_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C Γt : Matrix ι κ ℝ) (δ : ℝ) (Γ : Matrix ι κ ℝ) :
    ipotSubproblemObj C Γt δ Γ = ⟪C, Γ⟫_ℝ + δ * klBregmanDiv Γ Γt := by
  rfl

/-- Reformulation of `ipotSubproblemObj` in terms of `Matrix.relEntropy` against the proximal
kernel `gibbsKernel C δ ⊙ Γt`. -/
theorem ipotSubproblemObj_eq_relEntropy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) {Γt : Matrix ι κ ℝ} {δ : ℝ} (hδ : δ ≠ 0)
    (hΓt : ∀ i j, 0 < Γt i j) (Γ : Matrix ι κ ℝ) :
    ipotSubproblemObj C Γt δ Γ =
      δ * Matrix.relEntropy Γ (gibbsKernel C δ ⊙ Γt) +
        δ * (∑ i, ∑ j, Γt i j - ∑ i, ∑ j, Γ i j) := by
  have hlog : ∀ i j, Real.log ((gibbsKernel C δ ⊙ Γt) i j) =
      -C i j / δ + Real.log (Γt i j) := by
    intro i j
    rw [Matrix.hadamard_apply, gibbsKernel_apply,
      Real.log_mul (Real.exp_ne_zero _) (hΓt i j).ne', Real.log_exp]
  rw [ipotSubproblemObj_def, Matrix.frobenius_real_inner_eq_sum_mul, klBregmanDiv_def,
    Matrix.relEntropy_def, Matrix.relEntropy_def]
  have hrel : δ * ∑ i, ∑ j,
        (Γ i j * Real.log (Γ i j) - Γ i j * Real.log ((gibbsKernel C δ ⊙ Γt) i j)) =
      ∑ i, ∑ j, C i j * Γ i j +
        δ * ∑ i, ∑ j, (Γ i j * Real.log (Γ i j) - Γ i j * Real.log (Γt i j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hlog i j]
    field_simp
    ring
  linarith

/-! ### Diagonal-scaling optimality and uniqueness of the IPOT subproblem -/

/-- `Matrix.IsDiagonalScaling Γ Q φ ψ` is equivalent to the matrix product identity
`Γ = Matrix.diagonal φ * Q * Matrix.diagonal ψ`. -/
theorem isDiagonalScaling_iff_eq_diagonal_mul_diagonal {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Γ Q : Matrix ι κ ℝ) (φ : ι → ℝ) (ψ : κ → ℝ) :
    Matrix.IsDiagonalScaling Γ Q φ ψ ↔
      Γ = Matrix.diagonal φ * Q * Matrix.diagonal ψ := by
  rw [Matrix.isDiagonalScaling_def]
  constructor
  · intro h
    ext i j
    simp [h i j, Matrix.mul_diagonal, Matrix.diagonal_mul]
  · rintro rfl i j
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul]

private theorem transpose_diagonal_mul_diagonal {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Q : Matrix ι κ ℝ) (φ : ι → ℝ) (ψ : κ → ℝ) :
    (Matrix.diagonal φ * Q * Matrix.diagonal ψ)ᵀ =
      Matrix.diagonal ψ * Qᵀ * Matrix.diagonal φ := by
  simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Row-sum product `(Matrix.diagonal φ * Q * Matrix.diagonal ψ) *ᵥ 1` evaluated at coordinate `i`
equals `φ i * (Q *ᵥ ψ) i`. -/
theorem mulVec_one_diagonal_mul_diagonal_apply {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Q : Matrix ι κ ℝ) (φ : ι → ℝ) (ψ : κ → ℝ) (i : ι) :
    ((Matrix.diagonal φ * Q * Matrix.diagonal ψ) *ᵥ 1) i = φ i * (Q *ᵥ ψ) i := by
  simp [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Matrix.diagonal_mul, Finset.mul_sum,
    mul_assoc]

/-- Marginal constraints `Matrix.HasMarginals` on a diagonal scaling
`Matrix.diagonal φ * Q * Matrix.diagonal ψ` are equivalent to the coupled Sinkhorn system
`(Matrix.diagonal φ * Q * Matrix.diagonal ψ) *ᵥ 1 = u` and
`(Matrix.diagonal ψ * Qᵀ * Matrix.diagonal φ) *ᵥ 1 = v`. -/
theorem hasMarginals_diagonal_mul_diagonal_iff {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Q : Matrix ι κ ℝ) (φ : ι → ℝ) (ψ : κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    Matrix.HasMarginals (Matrix.diagonal φ * Q * Matrix.diagonal ψ) u v ↔
      (Matrix.diagonal φ * Q * Matrix.diagonal ψ) *ᵥ 1 = u ∧
        (Matrix.diagonal ψ * Qᵀ * Matrix.diagonal φ) *ᵥ 1 = v := by
  rw [hasMarginals_iff_mulVec_one, transpose_diagonal_mul_diagonal]

private theorem isMinOn_ipotSubproblemObj_iff_relEntropy {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C Γt : Matrix ι κ ℝ} {δ : ℝ} {u : ι → ℝ} {v : κ → ℝ} {Γ : Matrix ι κ ℝ}
    (hδ : 0 < δ) (hΓt : ∀ i j, 0 < Γt i j) (hΓ : Γ ∈ Matrix.transportPolytope u v) :
    IsMinOn (ipotSubproblemObj C Γt δ) (Matrix.transportPolytope u v) Γ ↔
      ∀ P : Matrix ι κ ℝ, (∀ i j, 0 ≤ P i j) → Matrix.HasMarginals P u v →
        Matrix.relEntropy Γ (gibbsKernel C δ ⊙ Γt) ≤
          Matrix.relEntropy P (gibbsKernel C δ ⊙ Γt) := by
  obtain ⟨_, hΓm⟩ := Matrix.mem_transportPolytope.mp hΓ
  rw [isMinOn_iff]
  constructor
  · intro hmin P hP0 hPm
    have hle := hmin P (Matrix.mem_transportPolytope.mpr ⟨hP0, hPm⟩)
    rw [ipotSubproblemObj_eq_relEntropy C hδ.ne' hΓt Γ,
      ipotSubproblemObj_eq_relEntropy C hδ.ne' hΓt P,
      hΓm.sum_sum_eq, hPm.sum_sum_eq] at hle
    exact le_of_mul_le_mul_left (by linarith) hδ
  · intro hmin P hP
    obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.mp hP
    rw [ipotSubproblemObj_eq_relEntropy C hδ.ne' hΓt Γ,
      ipotSubproblemObj_eq_relEntropy C hδ.ne' hΓt P,
      hΓm.sum_sum_eq, hPm.sum_sum_eq]
    have hle := mul_le_mul_of_nonneg_left (hmin P hP0 hPm) hδ.le
    linarith

/-- Diagonal-scaling optimality criterion for the IPOT proximal subproblem: for `δ > 0`, strictly
positive reference plan `Γt`, and strictly positive marginals `u` and `v`, a feasible plan
`Γ ∈ Matrix.transportPolytope u v` minimizes `ipotSubproblemObj C Γt δ` over
`Matrix.transportPolytope u v` if and only if `Γ` is a strictly positive Sinkhorn diagonal scaling
of `gibbsKernel C δ ⊙ Γt` satisfying the marginal equations. -/
theorem isMinOn_ipotSubproblemObj_iff_exists_scaling {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {C Γt : Matrix ι κ ℝ} {δ : ℝ} {u : ι → ℝ} {v : κ → ℝ} {Γ : Matrix ι κ ℝ}
    (hδ : 0 < δ) (hΓt : ∀ i j, 0 < Γt i j)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hΓ : Γ ∈ Matrix.transportPolytope u v) :
    IsMinOn (ipotSubproblemObj C Γt δ) (Matrix.transportPolytope u v) Γ ↔
      ∃ (φ : ι → ℝ) (ψ : κ → ℝ),
        (∀ i, 0 < φ i) ∧ (∀ j, 0 < ψ j) ∧
          Γ = Matrix.diagonal φ * (gibbsKernel C δ ⊙ Γt) * Matrix.diagonal ψ ∧
          (Matrix.diagonal φ * (gibbsKernel C δ ⊙ Γt) * Matrix.diagonal ψ) *ᵥ 1 = u ∧
          (Matrix.diagonal ψ * (gibbsKernel C δ ⊙ Γt)ᵀ * Matrix.diagonal φ) *ᵥ 1 = v := by
  obtain ⟨hΓ0, hΓm⟩ := Matrix.mem_transportPolytope.mp hΓ
  rw [isMinOn_ipotSubproblemObj_iff_relEntropy hδ hΓt hΓ,
    Matrix.relEntropy_minOn_iff_exists_isDiagonalScaling
      (hadamard_gibbsKernel_pos C δ hΓt) hu hv hΓ0 hΓm]
  constructor
  · rintro ⟨φ, ψ, hφ, hψ, hscale⟩
    rw [isDiagonalScaling_iff_eq_diagonal_mul_diagonal] at hscale
    have hm := (hasMarginals_diagonal_mul_diagonal_iff
      (gibbsKernel C δ ⊙ Γt) φ ψ u v).mp (hscale ▸ hΓm)
    exact ⟨φ, ψ, hφ, hψ, hscale, hm.1, hm.2⟩
  · rintro ⟨φ, ψ, hφ, hψ, hscale, _, _⟩
    exact ⟨φ, ψ, hφ, hψ, (isDiagonalScaling_iff_eq_diagonal_mul_diagonal _ _ _ _).mpr hscale⟩

/-- Every minimizer of `ipotSubproblemObj C Γt δ` on `Matrix.transportPolytope u v` for `δ > 0`,
`Γt > 0`, and strictly positive marginals `u, v` has strictly positive entries. -/
theorem pos_of_isMinOn_ipotSubproblemObj {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C Γt : Matrix ι κ ℝ} {δ : ℝ} {u : ι → ℝ} {v : κ → ℝ} {Γ : Matrix ι κ ℝ}
    (hδ : 0 < δ) (hΓt : ∀ i j, 0 < Γt i j)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hΓ : Γ ∈ Matrix.transportPolytope u v)
    (hmin : IsMinOn (ipotSubproblemObj C Γt δ) (Matrix.transportPolytope u v) Γ) :
    ∀ i j, 0 < Γ i j := by
  obtain ⟨hΓ0, hΓm⟩ := Matrix.mem_transportPolytope.mp hΓ
  exact Matrix.pos_of_relEntropy_minOn (gibbsKernel C δ ⊙ Γt) u v hu hv hΓ0 hΓm
    ((isMinOn_ipotSubproblemObj_iff_relEntropy hδ hΓt hΓ).mp hmin)

/-- At most one feasible plan in `Matrix.transportPolytope u v` minimizes
`ipotSubproblemObj C Γt δ` when `δ > 0`, `Γt > 0`, and `u, v > 0`. -/
theorem eq_of_isMinOn_ipotSubproblemObj {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C Γt : Matrix ι κ ℝ} {δ : ℝ} {u : ι → ℝ} {v : κ → ℝ} {Γ₁ Γ₂ : Matrix ι κ ℝ}
    (hδ : 0 < δ) (hΓt : ∀ i j, 0 < Γt i j)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hΓ₁ : Γ₁ ∈ Matrix.transportPolytope u v)
    (hmin₁ : IsMinOn (ipotSubproblemObj C Γt δ) (Matrix.transportPolytope u v) Γ₁)
    (hΓ₂ : Γ₂ ∈ Matrix.transportPolytope u v)
    (hmin₂ : IsMinOn (ipotSubproblemObj C Γt δ) (Matrix.transportPolytope u v) Γ₂) :
    Γ₁ = Γ₂ := by
  obtain ⟨hΓ₁0, hΓ₁m⟩ := Matrix.mem_transportPolytope.mp hΓ₁
  obtain ⟨hΓ₂0, hΓ₂m⟩ := Matrix.mem_transportPolytope.mp hΓ₂
  have hQ := hadamard_gibbsKernel_pos C δ hΓt
  obtain ⟨φ₁, ψ₁, hφ₁, hψ₁, hs₁⟩ :=
    Matrix.exists_isDiagonalScaling_of_relEntropy_minOn hQ hu hv hΓ₁0 hΓ₁m
      ((isMinOn_ipotSubproblemObj_iff_relEntropy hδ hΓt hΓ₁).mp hmin₁)
  obtain ⟨φ₂, ψ₂, hφ₂, hψ₂, hs₂⟩ :=
    Matrix.exists_isDiagonalScaling_of_relEntropy_minOn hQ hu hv hΓ₂0 hΓ₂m
      ((isMinOn_ipotSubproblemObj_iff_relEntropy hδ hΓt hΓ₂).mp hmin₂)
  exact hs₁.eq_of_hasMarginals hs₂ hQ hφ₁ hψ₁ hφ₂ hψ₂ hΓ₁m hΓ₂m

/-- Existence, uniqueness, and strict positivity of the IPOT proximal subproblem minimizer: for
`δ > 0`, strictly positive `Γt`, and strictly positive marginals `u` and `v` of equal total mass,
there exists a unique `Γ ∈ Matrix.transportPolytope u v` minimizing `ipotSubproblemObj C Γt δ` on
`Matrix.transportPolytope u v`, and every entry of `Γ` is strictly positive. -/
theorem existsUnique_isMinOn_ipotSubproblemObj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) {Γt : Matrix ι κ ℝ} {δ : ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (hδ : 0 < δ) (hΓt : ∀ i j, 0 < Γt i j)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hmass : ∑ i, u i = ∑ j, v j) :
    ∃! Γ : Matrix ι κ ℝ,
      Γ ∈ Matrix.transportPolytope u v ∧
        IsMinOn (ipotSubproblemObj C Γt δ) (Matrix.transportPolytope u v) Γ ∧
        ∀ i j, 0 < Γ i j := by
  obtain ⟨Γ, hΓ0, hΓm, hrel⟩ :=
    Matrix.exists_relEntropy_minOn_of_pos (gibbsKernel C δ ⊙ Γt) u v hu hv hmass
  have hΓ : Γ ∈ Matrix.transportPolytope u v := Matrix.mem_transportPolytope.mpr ⟨hΓ0, hΓm⟩
  have hmin : IsMinOn (ipotSubproblemObj C Γt δ) (Matrix.transportPolytope u v) Γ :=
    (isMinOn_ipotSubproblemObj_iff_relEntropy hδ hΓt hΓ).mpr hrel
  have hpos := pos_of_isMinOn_ipotSubproblemObj hδ hΓt hu hv hΓ hmin
  refine ⟨Γ, ⟨hΓ, hmin, hpos⟩, ?_⟩
  rintro Γ' ⟨hΓ', hmin', _⟩
  exact eq_of_isMinOn_ipotSubproblemObj hδ hΓt hu hv hΓ' hmin' hΓ hmin

/-! ### Sinkhorn inner update, IPOT outer iteration, and invariants -/

/-- Entrywise division `(u ⊘ v) i = u i / v i` of real vectors. -/
noncomputable def vecDiv {ι : Type*} (u v : ι → ℝ) : ι → ℝ :=
  fun i ↦ u i / v i

/-- Definitional expansion of `vecDiv`. -/
theorem vecDiv_def {ι : Type*} (u v : ι → ℝ) :
    vecDiv u v = fun i ↦ u i / v i := by
  rfl

/-- Coordinatewise evaluation of `vecDiv`. -/
@[simp, grind =]
theorem vecDiv_apply {ι : Type*} (u v : ι → ℝ) (i : ι) :
    vecDiv u v i = u i / v i := by
  rfl

/-- Entrywise division preserves strict positivity. -/
theorem vecDiv_pos {ι : Type*} {u v : ι → ℝ} {i : ι} (hu : 0 < u i) (hv : 0 < v i) :
    0 < vecDiv u v i :=
  div_pos hu hv

private theorem mulVec_pos_of_pos {ι κ : Type*} [Fintype κ] [Nonempty κ]
    {M : Matrix ι κ ℝ} {x : κ → ℝ} (hM : ∀ i j, 0 < M i j) (hx : ∀ j, 0 < x j) (i : ι) :
    0 < (M *ᵥ x) i :=
  Finset.sum_pos (fun j _ ↦ mul_pos (hM i j) (hx j)) Finset.univ_nonempty

/-- One Sinkhorn inner update step `(φ, ψ) ↦ (φ', ψ')` for proximal kernel `Q` and target
marginals `u` and `v`, updating `ψ' = vecDiv v (Qᵀ *ᵥ φ)` followed by `φ' = vecDiv u (Q *ᵥ ψ')`. -/
noncomputable def ipotInnerStep {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) (Q : Matrix ι κ ℝ)
    (φψ : (ι → ℝ) × (κ → ℝ)) : (ι → ℝ) × (κ → ℝ) :=
  let ψ' := vecDiv v (Qᵀ *ᵥ φψ.1)
  let φ' := vecDiv u (Q *ᵥ ψ')
  (φ', ψ')

/-- Definitional expansion of `ipotInnerStep`. -/
theorem ipotInnerStep_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) (Q : Matrix ι κ ℝ) (φψ : (ι → ℝ) × (κ → ℝ)) :
    ipotInnerStep u v Q φψ =
      (vecDiv u (Q *ᵥ vecDiv v (Qᵀ *ᵥ φψ.1)), vecDiv v (Qᵀ *ᵥ φψ.1)) := by
  rfl

/-- First projection of `ipotInnerStep`. -/
@[simp]
theorem ipotInnerStep_fst {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) (Q : Matrix ι κ ℝ) (φψ : (ι → ℝ) × (κ → ℝ)) :
    (ipotInnerStep u v Q φψ).1 = vecDiv u (Q *ᵥ vecDiv v (Qᵀ *ᵥ φψ.1)) := by
  rfl

/-- Second projection of `ipotInnerStep`. -/
@[simp]
theorem ipotInnerStep_snd {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) (Q : Matrix ι κ ℝ) (φψ : (ι → ℝ) × (κ → ℝ)) :
    (ipotInnerStep u v Q φψ).2 = vecDiv v (Qᵀ *ᵥ φψ.1) := by
  rfl

/-- Expresses the updated row scaling `(ipotInnerStep u v Q φψ).1` in terms of the updated column
scaling `(ipotInnerStep u v Q φψ).2`. -/
theorem ipotInnerStep_fst_eq_vecDiv_snd {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) (Q : Matrix ι κ ℝ) (φψ : (ι → ℝ) × (κ → ℝ)) :
    (ipotInnerStep u v Q φψ).1 = vecDiv u (Q *ᵥ (ipotInnerStep u v Q φψ).2) := by
  rfl

/-- A single Sinkhorn inner update produces strictly positive row and column scaling vectors
whenever `u > 0`, `v > 0`, `Q > 0`, and the input row scaling `φψ.1` is strictly positive. -/
theorem ipotInnerStep_pos {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {u : ι → ℝ} {v : κ → ℝ} {Q : Matrix ι κ ℝ} {φψ : (ι → ℝ) × (κ → ℝ)}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hQ : ∀ i j, 0 < Q i j) (hφ : ∀ i, 0 < φψ.1 i) :
    (∀ i, 0 < (ipotInnerStep u v Q φψ).1 i) ∧
      (∀ j, 0 < (ipotInnerStep u v Q φψ).2 j) := by
  have hψ' : ∀ j, 0 < (vecDiv v (Qᵀ *ᵥ φψ.1)) j := fun j ↦
    vecDiv_pos (hv j) (mulVec_pos_of_pos (fun j' i' ↦ hQ i' j') hφ j)
  refine ⟨fun i ↦ vecDiv_pos (hu i) (mulVec_pos_of_pos hQ hψ' i), hψ'⟩

/-- Iterating `ipotInnerStep` any number of steps preserves strict positivity of both scaling
vectors. -/
theorem iterate_ipotInnerStep_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ]
    {u : ι → ℝ} {v : κ → ℝ} {Q : Matrix ι κ ℝ} {φψ : (ι → ℝ) × (κ → ℝ)}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hQ : ∀ i j, 0 < Q i j)
    (hφ : ∀ i, 0 < φψ.1 i) (hψ : ∀ j, 0 < φψ.2 j) (L : ℕ) :
    (∀ i, 0 < ((ipotInnerStep u v Q)^[L] φψ).1 i) ∧
      (∀ j, 0 < ((ipotInnerStep u v Q)^[L] φψ).2 j) := by
  induction L with
  | zero => exact ⟨hφ, hψ⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ipotInnerStep_pos hu hv hQ ih.1

/-- Iterating `ipotInnerStep` at least once produces strictly positive scaling vectors from any
strictly positive initial row vector `φ`, regardless of the initial column vector `ψ`. -/
theorem iterate_ipotInnerStep_pos_of_one_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ]
    {u : ι → ℝ} {v : κ → ℝ} {Q : Matrix ι κ ℝ} {φ : ι → ℝ} (ψ : κ → ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hQ : ∀ i j, 0 < Q i j)
    (hφ : ∀ i, 0 < φ i) {L : ℕ} (hL : 1 ≤ L) :
    (∀ i, 0 < ((ipotInnerStep u v Q)^[L] (φ, ψ)).1 i) ∧
      (∀ j, 0 < ((ipotInnerStep u v Q)^[L] (φ, ψ)).2 j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [Nat.add_comm 1 k, Function.iterate_add_apply, Function.iterate_one]
  have h1 := ipotInnerStep_pos hu hv hQ (φψ := (φ, ψ)) hφ
  exact iterate_ipotInnerStep_pos hu hv hQ h1.1 h1.2 k

/-- Row-marginal exactness after one Sinkhorn inner step: because `φ'` is updated last via
`u ⊘ (Q *ᵥ ψ')`, the scaled matrix `Matrix.diagonal φ' * Q * Matrix.diagonal ψ'` has exact row sum
vector `u`. -/
theorem mulVec_one_diagonal_mul_diagonal_ipotInnerStep {ι κ : Type*}
    [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] [DecidableEq ι] [DecidableEq κ]
    (u : ι → ℝ) {v : κ → ℝ} {Q : Matrix ι κ ℝ} {φ : ι → ℝ} (ψ : κ → ℝ)
    (hv : ∀ j, 0 < v j) (hQ : ∀ i j, 0 < Q i j) (hφ : ∀ i, 0 < φ i) :
    (Matrix.diagonal (ipotInnerStep u v Q (φ, ψ)).1 * Q *
      Matrix.diagonal (ipotInnerStep u v Q (φ, ψ)).2) *ᵥ 1 = u := by
  ext i
  rw [mulVec_one_diagonal_mul_diagonal_apply, ipotInnerStep_fst_eq_vecDiv_snd, vecDiv_apply]
  have hψ' : ∀ j, 0 < (ipotInnerStep u v Q (φ, ψ)).2 j := fun j ↦
    vecDiv_pos (hv j) (mulVec_pos_of_pos (fun j' i' ↦ hQ i' j') hφ j)
  exact div_mul_cancel₀ (u i) (mulVec_pos_of_pos hQ hψ' i).ne'

/-- Row-marginal exactness after `L ≥ 1` Sinkhorn inner steps. -/
theorem mulVec_one_diagonal_mul_diagonal_iterate_ipotInnerStep {ι κ : Type*}
    [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] [DecidableEq ι] [DecidableEq κ]
    {u : ι → ℝ} {v : κ → ℝ} {Q : Matrix ι κ ℝ} {φ : ι → ℝ} (ψ : κ → ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hQ : ∀ i j, 0 < Q i j)
    (hφ : ∀ i, 0 < φ i) {L : ℕ} (hL : 1 ≤ L) :
    (Matrix.diagonal ((ipotInnerStep u v Q)^[L] (φ, ψ)).1 * Q *
      Matrix.diagonal ((ipotInnerStep u v Q)^[L] (φ, ψ)).2) *ᵥ 1 = u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  rw [Function.iterate_succ_apply']
  have hφk : ∀ i, 0 < ((ipotInnerStep u v Q)^[k] (φ, ψ)).1 i := by
    rcases k.eq_zero_or_pos with rfl | hk
    · exact hφ
    · exact (iterate_ipotInnerStep_pos_of_one_le ψ hu hv hQ hφ hk).1
  exact mulVec_one_diagonal_mul_diagonal_ipotInnerStep u
    ((ipotInnerStep u v Q)^[k] (φ, ψ)).2 hv hQ hφk

/-- Fixed-point soundness of the Sinkhorn inner step: for strictly positive kernel `Q` and strictly
positive scaling vectors `φ` and `ψ`, `(φ, ψ)` is a fixed point of `ipotInnerStep u v Q` if and
only if `(Matrix.diagonal φ * Q * Matrix.diagonal ψ) *ᵥ 1 = u` and
`(Matrix.diagonal ψ * Qᵀ * Matrix.diagonal φ) *ᵥ 1 = v`. -/
theorem ipotInnerStep_eq_self_iff {ι κ : Type*}
    [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] [DecidableEq ι] [DecidableEq κ]
    {u : ι → ℝ} {v : κ → ℝ} {Q : Matrix ι κ ℝ} {φ : ι → ℝ} {ψ : κ → ℝ}
    (hQ : ∀ i j, 0 < Q i j) (hφ : ∀ i, 0 < φ i) (hψ : ∀ j, 0 < ψ j) :
    ipotInnerStep u v Q (φ, ψ) = (φ, ψ) ↔
      (Matrix.diagonal φ * Q * Matrix.diagonal ψ) *ᵥ 1 = u ∧
        (Matrix.diagonal ψ * Qᵀ * Matrix.diagonal φ) *ᵥ 1 = v := by
  have hQφ : ∀ j, 0 < (Qᵀ *ᵥ φ) j :=
    fun j ↦ mulVec_pos_of_pos (fun j' i' ↦ hQ i' j') hφ j
  have hQψ : ∀ i, 0 < (Q *ᵥ ψ) i :=
    fun i ↦ mulVec_pos_of_pos hQ hψ i
  constructor
  · intro hfp
    have hsnd : vecDiv v (Qᵀ *ᵥ φ) = ψ := congrArg Prod.snd hfp
    have hfst : vecDiv u (Q *ᵥ ψ) = φ := by
      have h1 := congrArg Prod.fst hfp
      simpa [hsnd] using h1
    refine ⟨?_, ?_⟩
    · ext i
      rw [mulVec_one_diagonal_mul_diagonal_apply]
      have hi := congrFun hfst i
      rw [vecDiv_apply, div_eq_iff (hQψ i).ne'] at hi
      exact hi.symm
    · ext j
      rw [mulVec_one_diagonal_mul_diagonal_apply]
      have hj := congrFun hsnd j
      rw [vecDiv_apply, div_eq_iff (hQφ j).ne'] at hj
      exact hj.symm
  · rintro ⟨hu_eq, hv_eq⟩
    have hsnd : vecDiv v (Qᵀ *ᵥ φ) = ψ := by
      ext j
      have hj := congrFun hv_eq j
      rw [mulVec_one_diagonal_mul_diagonal_apply] at hj
      rw [vecDiv_apply, div_eq_iff (hQφ j).ne']
      exact hj.symm
    have hfst : vecDiv u (Q *ᵥ ψ) = φ := by
      ext i
      have hi := congrFun hu_eq i
      rw [mulVec_one_diagonal_mul_diagonal_apply] at hi
      rw [vecDiv_apply, div_eq_iff (hQψ i).ne']
      exact hi.symm
    rw [ipotInnerStep_def, hsnd, hfst]

/-- Algorithmic state of the IPOT outer loop, bundling the row scaling vector `φ`, the column
scaling vector `ψ`, and the current transport plan matrix `Γ`. -/
@[ext]
structure IPOTState (ι κ : Type*) where
  /-- Row scaling vector. -/
  φ : ι → ℝ
  /-- Column scaling vector. -/
  ψ : κ → ℝ
  /-- Transport plan matrix. -/
  Γ : Matrix ι κ ℝ

/-- Initial state of the IPOT algorithm: uniform scaling vectors `1 / card ι` and `1 / card κ` and
the all-ones matrix `Matrix.of 1`. -/
noncomputable def ipotInit (ι κ : Type*) [Fintype ι] [Fintype κ] : IPOTState ι κ where
  φ := fun _ ↦ (1 : ℝ) / Fintype.card ι
  ψ := fun _ ↦ (1 : ℝ) / Fintype.card κ
  Γ := Matrix.of 1

/-- Definitional expansion of `ipotInit`. -/
theorem ipotInit_def (ι κ : Type*) [Fintype ι] [Fintype κ] :
    ipotInit ι κ =
      { φ := fun _ ↦ (1 : ℝ) / Fintype.card ι
        ψ := fun _ ↦ (1 : ℝ) / Fintype.card κ
        Γ := Matrix.of 1 } := by
  rfl

/-- Row scaling vector of `ipotInit`. -/
@[simp, grind =]
theorem ipotInit_φ (ι κ : Type*) [Fintype ι] [Fintype κ] :
    (ipotInit ι κ).φ = fun _ ↦ (1 : ℝ) / Fintype.card ι := by
  rfl

/-- Column scaling vector of `ipotInit`. -/
@[simp, grind =]
theorem ipotInit_ψ (ι κ : Type*) [Fintype ι] [Fintype κ] :
    (ipotInit ι κ).ψ = fun _ ↦ (1 : ℝ) / Fintype.card κ := by
  rfl

/-- Transport plan matrix of `ipotInit`. -/
@[simp, grind =]
theorem ipotInit_Γ (ι κ : Type*) [Fintype ι] [Fintype κ] :
    (ipotInit ι κ).Γ = Matrix.of 1 := by
  rfl

/-- The initial transport plan `Matrix.of 1` agrees with the outer product `Matrix.vecMulVec 1 1`
of all-ones vectors. -/
theorem ipotInit_Γ_eq_vecMulVec_one (ι κ : Type*) [Fintype ι] [Fintype κ] :
    (ipotInit ι κ).Γ = Matrix.vecMulVec 1 1 := by
  ext i j
  simp [Matrix.vecMulVec_apply]

/-- On nonempty finite index types, all three components of `ipotInit ι κ` are strictly
positive. -/
theorem ipotInit_pos (ι κ : Type*) [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] :
    (∀ i, 0 < (ipotInit ι κ).φ i) ∧
      (∀ j, 0 < (ipotInit ι κ).ψ j) ∧
      (∀ i j, 0 < (ipotInit ι κ).Γ i j) := by
  have hι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hκ : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ _ ↦ ?_⟩
  · rw [ipotInit_φ]
    exact div_pos one_pos hι
  · rw [ipotInit_ψ]
    exact div_pos one_pos hκ
  · rw [ipotInit_Γ]
    exact one_pos

/-- One outer proximal iteration of IPOT with Gibbs kernel `K` and `L` inner Sinkhorn steps: forms
`Q = K ⊙ s.Γ`, runs `L` steps of `ipotInnerStep u v Q` from `(s.φ, s.ψ)`, and updates the plan to
`Matrix.diagonal φ' * Q * Matrix.diagonal ψ'`. -/
noncomputable def ipotOuterStep {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (u : ι → ℝ) (v : κ → ℝ) (K : Matrix ι κ ℝ) (L : ℕ)
    (s : IPOTState ι κ) : IPOTState ι κ :=
  let Q := K ⊙ s.Γ
  let φψ := (ipotInnerStep u v Q)^[L] (s.φ, s.ψ)
  { φ := φψ.1
    ψ := φψ.2
    Γ := Matrix.diagonal φψ.1 * Q * Matrix.diagonal φψ.2 }

/-- Definitional expansion of `ipotOuterStep`. -/
theorem ipotOuterStep_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (u : ι → ℝ) (v : κ → ℝ) (K : Matrix ι κ ℝ) (L : ℕ) (s : IPOTState ι κ) :
    ipotOuterStep u v K L s =
      let Q := K ⊙ s.Γ
      let φψ := (ipotInnerStep u v Q)^[L] (s.φ, s.ψ)
      { φ := φψ.1
        ψ := φψ.2
        Γ := Matrix.diagonal φψ.1 * Q * Matrix.diagonal φψ.2 } := by
  rfl

/-- Updated row scaling vector `(ipotOuterStep u v K L s).φ`. -/
@[simp]
theorem ipotOuterStep_φ {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (u : ι → ℝ) (v : κ → ℝ) (K : Matrix ι κ ℝ) (L : ℕ) (s : IPOTState ι κ) :
    (ipotOuterStep u v K L s).φ =
      ((ipotInnerStep u v (K ⊙ s.Γ))^[L] (s.φ, s.ψ)).1 := by
  rfl

/-- Updated column scaling vector `(ipotOuterStep u v K L s).ψ`. -/
@[simp]
theorem ipotOuterStep_ψ {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (u : ι → ℝ) (v : κ → ℝ) (K : Matrix ι κ ℝ) (L : ℕ) (s : IPOTState ι κ) :
    (ipotOuterStep u v K L s).ψ =
      ((ipotInnerStep u v (K ⊙ s.Γ))^[L] (s.φ, s.ψ)).2 := by
  rfl

/-- Updated transport plan `(ipotOuterStep u v K L s).Γ` expanded in terms of the inner Sinkhorn
iterate. -/
@[simp]
theorem ipotOuterStep_Γ {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (u : ι → ℝ) (v : κ → ℝ) (K : Matrix ι κ ℝ) (L : ℕ) (s : IPOTState ι κ) :
    (ipotOuterStep u v K L s).Γ =
      Matrix.diagonal ((ipotInnerStep u v (K ⊙ s.Γ))^[L] (s.φ, s.ψ)).1 * (K ⊙ s.Γ) *
        Matrix.diagonal ((ipotInnerStep u v (K ⊙ s.Γ))^[L] (s.φ, s.ψ)).2 := by
  rfl

/-- Expresses `(ipotOuterStep u v K L s).Γ` directly as the diagonal scaling of `K ⊙ s.Γ` by
`(ipotOuterStep u v K L s).φ` and `(ipotOuterStep u v K L s).ψ`. -/
theorem ipotOuterStep_Γ_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (u : ι → ℝ) (v : κ → ℝ) (K : Matrix ι κ ℝ) (L : ℕ) (s : IPOTState ι κ) :
    (ipotOuterStep u v K L s).Γ =
      Matrix.diagonal (ipotOuterStep u v K L s).φ * (K ⊙ s.Γ) *
        Matrix.diagonal (ipotOuterStep u v K L s).ψ := by
  rfl

/-- `ipotOuterStep` preserves strict positivity of `φ`, `ψ`, and `Γ`. -/
theorem ipotOuterStep_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] [DecidableEq ι] [DecidableEq κ]
    {u : ι → ℝ} {v : κ → ℝ} {K : Matrix ι κ ℝ} (L : ℕ) {s : IPOTState ι κ}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hK : ∀ i j, 0 < K i j)
    (hφ : ∀ i, 0 < s.φ i) (hψ : ∀ j, 0 < s.ψ j) (hΓ : ∀ i j, 0 < s.Γ i j) :
    (∀ i, 0 < (ipotOuterStep u v K L s).φ i) ∧
      (∀ j, 0 < (ipotOuterStep u v K L s).ψ j) ∧
      (∀ i j, 0 < (ipotOuterStep u v K L s).Γ i j) := by
  have hQ : ∀ i j, 0 < (K ⊙ s.Γ) i j := fun i j ↦ mul_pos (hK i j) (hΓ i j)
  have hinner := iterate_ipotInnerStep_pos (φψ := (s.φ, s.ψ)) hu hv hQ hφ hψ L
  refine ⟨hinner.1, hinner.2, fun i j ↦ ?_⟩
  rw [ipotOuterStep_Γ, Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact mul_pos (mul_pos (hinner.1 i) (hQ i j)) (hinner.2 j)

/-- State of the IPOT algorithm after `t` outer proximal iterations with `L` inner Sinkhorn steps
per outer iteration, starting from `ipotInit ι κ`. -/
noncomputable def ipotRun {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (u : ι → ℝ) (v : κ → ℝ) (K : Matrix ι κ ℝ) (L t : ℕ) : IPOTState ι κ :=
  (ipotOuterStep u v K L)^[t] (ipotInit ι κ)

/-- Definitional expansion of `ipotRun`. -/
theorem ipotRun_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (u : ι → ℝ) (v : κ → ℝ) (K : Matrix ι κ ℝ) (L t : ℕ) :
    ipotRun u v K L t = (ipotOuterStep u v K L)^[t] (ipotInit ι κ) := by
  rfl

/-- At outer step `t = 0`, `ipotRun` equals `ipotInit ι κ`. -/
@[simp]
theorem ipotRun_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (u : ι → ℝ) (v : κ → ℝ) (K : Matrix ι κ ℝ) (L : ℕ) :
    ipotRun u v K L 0 = ipotInit ι κ := by
  rfl

/-- Successor recursion for `ipotRun`: step `t + 1` applies `ipotOuterStep` to step `t`. -/
@[simp]
theorem ipotRun_succ {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (u : ι → ℝ) (v : κ → ℝ) (K : Matrix ι κ ℝ) (L t : ℕ) :
    ipotRun u v K L (t + 1) = ipotOuterStep u v K L (ipotRun u v K L t) := by
  rw [ipotRun_def, Function.iterate_succ_apply', ← ipotRun_def]

/-- Strict positivity invariant of IPOT: for strictly positive marginals `u > 0`, `v > 0` and
strictly positive kernel `K > 0`, every iterate `ipotRun u v K L t` has strictly positive `φ`, `ψ`,
and `Γ`. -/
theorem ipotRun_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] [DecidableEq ι] [DecidableEq κ]
    {u : ι → ℝ} {v : κ → ℝ} {K : Matrix ι κ ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hK : ∀ i j, 0 < K i j) (L t : ℕ) :
    (∀ i, 0 < (ipotRun u v K L t).φ i) ∧
      (∀ j, 0 < (ipotRun u v K L t).ψ j) ∧
      (∀ i j, 0 < (ipotRun u v K L t).Γ i j) := by
  induction t with
  | zero =>
    rw [ipotRun_zero]
    exact ipotInit_pos ι κ
  | succ k ih =>
    rw [ipotRun_succ]
    exact ipotOuterStep_pos L hu hv hK ih.1 ih.2.1 ih.2.2

/-- Row-marginal invariant of IPOT: when `1 ≤ L` and `1 ≤ t`, the transport plan
`(ipotRun u v K L t).Γ` satisfies `(ipotRun u v K L t).Γ *ᵥ 1 = u`. -/
theorem ipotRun_Γ_mulVec_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] [DecidableEq ι] [DecidableEq κ]
    {u : ι → ℝ} {v : κ → ℝ} {K : Matrix ι κ ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hK : ∀ i j, 0 < K i j)
    {L t : ℕ} (hL : 1 ≤ L) (ht : 1 ≤ t) :
    (ipotRun u v K L t).Γ *ᵥ 1 = u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [ipotRun_succ, ipotOuterStep_Γ]
  have hk := ipotRun_pos hu hv hK L k
  have hQ : ∀ i j, 0 < (K ⊙ (ipotRun u v K L k).Γ) i j :=
    fun i j ↦ mul_pos (hK i j) (hk.2.2 i j)
  exact mulVec_one_diagonal_mul_diagonal_iterate_ipotInnerStep
    (ipotRun u v K L k).ψ hu hv hQ hk.1 hL

/-! ### Rescaled Wasserstein-1 functional for numerical stability -/

/-- Shift-and-normalize rescaling `(f i / ∑ j, |f j| + η) / (1 + N * η)` of a vector
`f : Fin N → ℝ` with shift parameter `η`. -/
noncomputable def shiftNormalize (N : ℕ) (f : Fin N → ℝ) (η : ℝ) : Fin N → ℝ :=
  fun i ↦ (f i / (∑ j, |f j|) + η) / (1 + (N : ℝ) * η)

/-- Definitional expansion of `shiftNormalize`. -/
theorem shiftNormalize_def (N : ℕ) (f : Fin N → ℝ) (η : ℝ) :
    shiftNormalize N f η = fun i ↦ (f i / (∑ j, |f j|) + η) / (1 + (N : ℝ) * η) := by
  rfl

/-- Coordinatewise formula for `shiftNormalize`. -/
@[simp, grind =]
theorem shiftNormalize_apply (N : ℕ) (f : Fin N → ℝ) (η : ℝ) (i : Fin N) :
    shiftNormalize N f η i = (f i / (∑ j, |f j|) + η) / (1 + (N : ℝ) * η) := by
  rfl

/-- The rescaled Wasserstein-1 functional evaluating `wasserstein1 C` on `shiftNormalize N f η`
and `shiftNormalize N g η`. -/
noncomputable def shiftedWasserstein1 {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ)
    (f g : Fin N → ℝ) (η : ℝ) : ℝ :=
  wasserstein1 C (shiftNormalize N f η) (shiftNormalize N g η)

/-- Definitional expansion of `shiftedWasserstein1`. -/
theorem shiftedWasserstein1_def {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ)
    (f g : Fin N → ℝ) (η : ℝ) :
    shiftedWasserstein1 C f g η =
      wasserstein1 C (shiftNormalize N f η) (shiftNormalize N g η) := by
  rfl

private theorem sum_abs_eq_sum_of_nonneg {N : ℕ} {f : Fin N → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ j, |f j| = ∑ j, f j :=
  Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hf j)

private theorem sum_abs_pos_of_exists_pos {N : ℕ} {f : Fin N → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hpos : ∃ i, 0 < f i) :
    0 < ∑ j, |f j| := by
  obtain ⟨i₀, hi₀⟩ := hpos
  rw [sum_abs_eq_sum_of_nonneg hf]
  exact Finset.sum_pos' (fun j _ ↦ hf j) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

/-- For any entrywise nonnegative vector `f : Fin N → ℝ` with at least one positive entry and any
`η > 0`, every coordinate of `shiftNormalize N f η` is strictly positive, eliminating all zero
entries. -/
theorem shiftNormalize_pos {N : ℕ} {f : Fin N → ℝ} {η : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hpos : ∃ i, 0 < f i) (hη : 0 < η) (i : Fin N) :
    0 < shiftNormalize N f η i := by
  have hS : 0 < ∑ j, |f j| := sum_abs_pos_of_exists_pos hf hpos
  have hden : 0 < 1 + (N : ℝ) * η := by positivity
  have hnum : 0 < f i / (∑ j, |f j|) + η :=
    add_pos_of_nonneg_of_pos (div_nonneg (hf i) hS.le) hη
  exact div_pos hnum hden

/-- For any entrywise nonnegative vector `f : Fin N → ℝ` with at least one positive entry and any
`η > 0`, `shiftNormalize N f η` is a valid discrete probability vector. -/
theorem isProbVec_shiftNormalize {N : ℕ} {f : Fin N → ℝ} {η : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hpos : ∃ i, 0 < f i) (hη : 0 < η) :
    IsProbVec (shiftNormalize N f η) := by
  rw [isProbVec_iff]
  refine ⟨fun i ↦ (shiftNormalize_pos hf hpos hη i).le, ?_⟩
  have hS : 0 < ∑ j, |f j| := sum_abs_pos_of_exists_pos hf hpos
  have hSeq : ∑ j, |f j| = ∑ j, f j := sum_abs_eq_sum_of_nonneg hf
  have hden : 1 + (N : ℝ) * η ≠ 0 := by positivity
  simp only [shiftNormalize_apply, ← Finset.sum_div]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← hSeq, div_self hS.ne']
  simp [Finset.sum_const, nsmul_eq_mul, div_self hden]

/-- At `η = 0`, `shiftNormalize` leaves any discrete probability vector unchanged. -/
theorem shiftNormalize_zero_of_isProbVec {N : ℕ} {f : Fin N → ℝ} (hf : IsProbVec f) :
    shiftNormalize N f 0 = f := by
  ext i
  rw [shiftNormalize_apply, sum_abs_eq_sum_of_nonneg hf.nonneg, hf.sum_eq_one]
  simp

/-- At `η = 0`, `shiftedWasserstein1` agrees with `wasserstein1` on discrete probability
vectors. -/
theorem shiftedWasserstein1_zero_of_isProbVec {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ)
    {f g : Fin N → ℝ} (hf : IsProbVec f) (hg : IsProbVec g) :
    shiftedWasserstein1 C f g 0 = wasserstein1 C f g := by
  rw [shiftedWasserstein1_def, shiftNormalize_zero_of_isProbVec hf,
    shiftNormalize_zero_of_isProbVec hg]

/-- Nonnegativity of `shiftedWasserstein1` for nonnegative cost matrices and nonzero nonnegative
input vectors with `η > 0`. -/
theorem shiftedWasserstein1_nonneg {N : ℕ} {C : Matrix (Fin N) (Fin N) ℝ}
    {f g : Fin N → ℝ} {η : ℝ} (hC : ∀ i j, 0 ≤ C i j)
    (hf : ∀ i, 0 ≤ f i) (hf_pos : ∃ i, 0 < f i)
    (hg : ∀ i, 0 ≤ g i) (hg_pos : ∃ i, 0 < g i) (hη : 0 < η) :
    0 ≤ shiftedWasserstein1 C f g η :=
  wasserstein1_nonneg hC
    (isProbVec_shiftNormalize hf hf_pos hη)
    (isProbVec_shiftNormalize hg hg_pos hη)

/-- Self-distance vanishing of `shiftedWasserstein1` when `C` is nonnegative with zero diagonal. -/
theorem shiftedWasserstein1_self_eq_zero {N : ℕ} {C : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → ℝ} {η : ℝ} (hC_diag : ∀ i, C i i = 0) (hC_nonneg : ∀ i j, 0 ≤ C i j)
    (hf : ∀ i, 0 ≤ f i) (hf_pos : ∃ i, 0 < f i) (hη : 0 < η) :
    shiftedWasserstein1 C f f η = 0 :=
  wasserstein1_self_eq_zero hC_diag hC_nonneg (isProbVec_shiftNormalize hf hf_pos hη)

/-! ### Benchmark evaluations and joint non-vacuity -/

/-- Joint non-vacuity witness on `Fin 2`: two nonnegative discrete vectors with zero entries become
strictly positive probability vectors under `shiftNormalize`, admit a unique strictly positive
minimizer of the IPOT proximal subproblem, and satisfy all strict positivity and row-marginal
invariants of `ipotRun`. -/
theorem exists_shiftNormalize_ipot_witness :
    let x : Fin 2 → Fin 1 → ℝ := fun i _ ↦ (i : ℝ)
    let C := l1CostMatrix x x
    let f : Fin 2 → ℝ := ![1, 0]
    let g : Fin 2 → ℝ := ![0, 1]
    let u := shiftNormalize 2 f (1 / 10)
    let v := shiftNormalize 2 g (1 / 10)
    IsProbVec u ∧ IsProbVec v ∧ (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      (∃! Γ : Matrix (Fin 2) (Fin 2) ℝ,
        Γ ∈ Matrix.transportPolytope u v ∧
          IsMinOn (ipotSubproblemObj C (ipotInit (Fin 2) (Fin 2)).Γ 1)
            (Matrix.transportPolytope u v) Γ ∧
          ∀ i j, 0 < Γ i j) ∧
      (ipotRun u v (gibbsKernel C 1) 2 1).Γ *ᵥ 1 = u := by
  intro x C f g u v
  have hf0 : ∀ i : Fin 2, 0 ≤ f i := by
    intro i
    fin_cases i <;> norm_num [f]
  have hg0 : ∀ i : Fin 2, 0 ≤ g i := by
    intro i
    fin_cases i <;> norm_num [g]
  have hfpos : ∃ i : Fin 2, 0 < f i := ⟨0, by norm_num [f]⟩
  have hgpos : ∃ i : Fin 2, 0 < g i := ⟨1, by norm_num [g]⟩
  have hη : (0 : ℝ) < 1 / 10 := by norm_num
  have hu_prob : IsProbVec u := isProbVec_shiftNormalize hf0 hfpos hη
  have hv_prob : IsProbVec v := isProbVec_shiftNormalize hg0 hgpos hη
  have hu_pos : ∀ i, 0 < u i := shiftNormalize_pos hf0 hfpos hη
  have hv_pos : ∀ j, 0 < v j := shiftNormalize_pos hg0 hgpos hη
  have hmass : ∑ i, u i = ∑ j, v j := by rw [hu_prob.sum_eq_one, hv_prob.sum_eq_one]
  refine ⟨hu_prob, hv_prob, hu_pos, hv_pos, ?_, ?_⟩
  · exact existsUnique_isMinOn_ipotSubproblemObj C one_pos
      (ipotInit_pos (Fin 2) (Fin 2)).2.2 hu_pos hv_pos hmass
  · exact ipotRun_Γ_mulVec_one hu_pos hv_pos (gibbsKernel_pos C 1) (by decide) (by decide)

end Papers.arxiv_2206_09049
