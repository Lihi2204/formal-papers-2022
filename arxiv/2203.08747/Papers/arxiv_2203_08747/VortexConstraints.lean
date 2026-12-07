module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to
   relativistic non-Abelian Chern-Simons-Higgs vortex equations on graphs", arXiv:2203.08747,
   https://arxiv.org/abs/2203.08747. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to
relativistic non-Abelian Chern-Simons-Higgs vortex equations on graphs", arXiv:2203.08747 (v2),
https://arxiv.org/abs/2203.08747. Original paper copyright (c) 2022 Yuanyang Hu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2203_08747.CartanMatrix
public import Papers.arxiv_2203_08747.GraphCalculus
public import Papers.arxiv_2203_08747.GraphSobolev
public import Papers.arxiv_2203_08747.AbelianThreshold

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Non-Abelian Vortex Equations, Necessary Threshold, and Energy Functional

This module formalizes Section 3 and the variational energy functional of Section 4 of Hu
(`arXiv:2203.08747v2`):
1. The relativistic non-Abelian Chern–Simons–Higgs system Eq. (1.1) (`main.tex:82-84`), the
   log-translation Eq. (3.1) (`main.tex:270-272`) and background subtraction $u_i = u_i^0 + v_i$
   yielding the reduced system Eqs. (3.4)–(3.5) (`main.tex:283-289`), and the integrated square
   identity Eq. (3.14) (`main.tex:327-330`).
2. The necessary coupling threshold $\lambda \ge \lambda_0$ (Theorem 1.1(i), Eq. (1.8), Lemma 3.1,
   Eq. (3.7), `main.tex:118-124,297-302`), strict inequality $\lambda > \lambda_0$ whenever the
   vortex source density is non-constant on $V$ or $N = 0$, and the sharp single-vertex boundary
   witness at $\lambda = \lambda_0 = 16\pi$ on $V = \mathrm{Fin}\,1$ with Cartan matrix $A_1 = (2)$.
3. The variational energy functional $I(\mathbf{v})$ (Eq. (4.1), `main.tex:341-343`) and its
   Euler–Lagrange characterization.

## Formalization Notes

- **Implicit physical assumption `0 < lam`**: In `necessary_lambda_ge_criticalLambda0` and
  `necessary_lambda_gt_criticalLambda0` (Lemma 3.1, Eq. (3.7), `main.tex:297-302`), `0 < lam` is
  made explicit because negative $\lambda < 0$ can admit solutions below $\lambda_0$ even on
  connected 2-vertex graphs with non-constant vortex source density (witnessed by
  `negative_lambda_nonAbelianCSHSolution_counterexample`).
- **Boundary equality $\lambda = \lambda_0$**: When the vortex source density is constant on $V$
  and $N \ne 0$ (e.g., $|V| = 1$ with $N_1 = 1$), the constant configuration $U_i \equiv 1/2$ solves
  Eq. (1.1) at exact equality $\lambda = \lambda_0$ (`saturated_single_vertex_counterexample`).
  Strict inequality $\lambda > \lambda_0$ holds unconditionally whenever the vortex source density
  is non-constant on $V$ or $N = 0$ (with $\lambda > 0$).
-/

public section

namespace Papers.arxiv_2203_08747

open Matrix Filter Topology Set
open scoped Matrix

/-! ### Section 3: Non-Abelian CSH System, Reduction, and Necessary Threshold -/

section NonAbelianSystem

variable {V : Type*} [Fintype V] {n : ℕ}

/-- The relativistic non-Abelian Chern–Simons–Higgs vortex equations Eq. (1.1) on a finite
weighted graph `G` with Cartan matrix `K`, vortex counts `N : Fin n → ℕ`, vortex locations
`p : ∀ i, Fin (N i) → V`, and coupling constant `λ : ℝ`. -/
@[expose] def IsNonAbelianCSHSolution (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (lam : ℝ) (u : Fin n → V → ℝ) : Prop :=
  ∀ (i : Fin n) (x : V),
    muLaplacian G μ w (u i) x =
      lam * ((∑ j : Fin n, ∑ k : Fin n,
          K k j * K j i * Real.exp (u j x) * Real.exp (u k x)) -
        ∑ j : Fin n, K j i * Real.exp (u j x)) +
      abelianSource μ (N i) (p i) x

/-- The zero-mean background function $u_i^0$ solving
$\Delta u_i^0 = 4\pi \sum_{s=1}^{N_i} \delta_{p_{is}} - \frac{4\pi N_i}{|V|}$ with
$\int_V u_i^0 \, d\mu = 0$. -/
@[expose] noncomputable def bgU0 (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (i : Fin n) : V → ℝ :=
  poissonZeroMean G μ w
    (fun x ↦ abelianSource μ (N i) (p i) x - 4 * Real.pi * (N i : ℝ) / graphVolume μ)

theorem muIntegral_bgU0_eq_zero (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (i : Fin n) :
    muIntegral μ (bgU0 G μ w N p i) = 0 :=
  muIntegral_poissonZeroMean G μ w _

theorem muLaplacian_bgU0 {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (hμ : IsPosVertexMeasure μ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (i : Fin n) (x : V) :
    muLaplacian G μ w (bgU0 G μ w N p i) x =
      abelianSource μ (N i) (p i) x - 4 * Real.pi * (N i : ℝ) / graphVolume μ := by
  have hne : Nonempty V := hG.nonempty
  have hvol : 0 < graphVolume μ := graphVolume_pos hμ
  have hf : muIntegral μ
      (fun x ↦ abelianSource μ (N i) (p i) x - 4 * Real.pi * (N i : ℝ) / graphVolume μ) = 0 := by
    rw [muIntegral_fun_sub, muIntegral_abelianSource hμ (N i) (p i), muIntegral_const,
      div_mul_cancel₀ _ hvol.ne', sub_self]
  exact muLaplacian_poissonZeroMean G hG hw hμ hf x

/-- Reduced exponential Higgs field $U_i(x) = e^{u_i^0(x) + v_i(x)}$ from Eq. (3.5). -/
@[expose] noncomputable def reducedExpU (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (v : Fin n → V → ℝ) (i : Fin n) (x : V) : ℝ :=
  Real.exp (bgU0 G μ w N p i x + v i x)

lemma reducedExpU_def (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (v : Fin n → V → ℝ) (i : Fin n) (x : V) :
    reducedExpU G μ w N p v i x = Real.exp (bgU0 G μ w N p i x + v i x) := rfl

lemma reducedExpU_pos (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (v : Fin n → V → ℝ) (i : Fin n) (x : V) :
    0 < reducedExpU G μ w N p v i x :=
  Real.exp_pos _

/-- The reduced vortex system Eqs. (3.4)–(3.5) satisfied by $v_i = u_i - \ln R_i - u_i^0$.
-/
@[expose] def IsReducedCSHSolution (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (lam : ℝ) (v : Fin n → V → ℝ) : Prop :=
  ∀ (i : Fin n) (x : V),
    muLaplacian G μ w (v i) x =
      lam * ((∑ j : Fin n, ∑ k : Fin n,
          tildeK K j k * tildeK K i j *
            reducedExpU G μ w N p v j x * reducedExpU G μ w N p v k x) -
        ∑ j : Fin n, tildeK K i j * reducedExpU G μ w N p v j x) +
      4 * Real.pi * (N i : ℝ) / graphVolume μ

/-- Equivalence between `IsReducedCSHSolution` for `v` and `IsNonAbelianCSHSolution` for
$u_i = \ln R_i + u_i^0 + v_i$ (Eq. (3.1) and Eq. (3.4)). -/
theorem isReducedCSHSolution_iff_isNonAbelianCSHSolution {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ) (v : Fin n → V → ℝ) :
    IsReducedCSHSolution G μ w K N p lam v ↔
      IsNonAbelianCSHSolution G μ w K N p lam
        (fun i x ↦ Real.log (rowSumInvKT K i) + bgU0 G μ w N p i x + v i x) := by
  have hR_pos : ∀ j : Fin n, 0 < rowSumInvKT K j := fun j ↦ rowSumInvKT_pos j.pos hK j
  have hexp_shift : ∀ (j : Fin n) (x : V),
      Real.exp (Real.log (rowSumInvKT K j) + bgU0 G μ w N p j x + v j x) =
        rowSumInvKT K j * reducedExpU G μ w N p v j x := fun j x ↦ by
    rw [add_assoc, Real.exp_add, Real.exp_log (hR_pos j), reducedExpU]
  have hlap_shift : ∀ (i : Fin n) (x : V),
      muLaplacian G μ w (fun y ↦ Real.log (rowSumInvKT K i) + bgU0 G μ w N p i y + v i y) x =
        muLaplacian G μ w (v i) x + abelianSource μ (N i) (p i) x -
          4 * Real.pi * (N i : ℝ) / graphVolume μ := fun i x ↦ by
    have hfun : (fun y ↦ Real.log (rowSumInvKT K i) + bgU0 G μ w N p i y + v i y) =
        fun y ↦ (bgU0 G μ w N p i + v i) y + Real.log (rowSumInvKT K i) := by
      ext y; dsimp [Pi.add_apply]; ring
    rw [hfun, muLaplacian_add_const, muLaplacian_add, muLaplacian_bgU0 hG hw hμ N p i x]
    ring
  have hnonlin : ∀ (i : Fin n) (x : V),
      (∑ j : Fin n, ∑ k : Fin n, K k j * K j i *
        Real.exp (Real.log (rowSumInvKT K j) + bgU0 G μ w N p j x + v j x) *
        Real.exp (Real.log (rowSumInvKT K k) + bgU0 G μ w N p k x + v k x)) -
      ∑ j : Fin n, K j i *
        Real.exp (Real.log (rowSumInvKT K j) + bgU0 G μ w N p j x + v j x) =
      (∑ j : Fin n, ∑ k : Fin n, tildeK K j k * tildeK K i j *
        reducedExpU G μ w N p v j x * reducedExpU G μ w N p v k x) -
      ∑ j : Fin n, tildeK K i j * reducedExpU G μ w N p v j x := by
    intro i x
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hexp_shift j x, hexp_shift k x, tildeK_apply, tildeK_apply]
      ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hexp_shift j x, tildeK_apply]
      ring
  constructor
  · intro hv i x
    rw [hlap_shift i x, hnonlin i x, hv i x]
    ring
  · intro hu i x
    have h := hu i x
    rw [hlap_shift i x, hnonlin i x] at h
    linarith

/-- Algebraic identity
$A \left(\lambda \tilde{K} U \tilde{K} (\mathbf{U} - \mathbf{1}) + \frac{4\pi\mathbf{N}}{|V|}\right)
= \lambda U Q (\mathbf{U} - \mathbf{1}) + \frac{\mathbf{b}}{|V|}$. -/
theorem matrixA_mul_reducedRHS {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    (hK : IsCartanDecomposition K P S) (N : Fin n → ℕ) (vol lam : ℝ) (U : Fin n → ℝ) (i : Fin n) :
    ∑ m : Fin n, matrixA P S i m *
        (lam * ((∑ j : Fin n, ∑ k : Fin n, tildeK K j k * tildeK K m j * U j * U k) -
          ∑ j : Fin n, tildeK K m j * U j) + 4 * Real.pi * (N m : ℝ) / vol) =
      lam * ∑ k : Fin n, U i * matrixQ K S i k * (U k - 1) + sourceVecB P S N i / vol := by
  have hsum : ∑ m : Fin n, matrixA P S i m *
        (lam * ((∑ j : Fin n, ∑ k : Fin n, tildeK K j k * tildeK K m j * U j * U k) -
          ∑ j : Fin n, tildeK K m j * U j) + 4 * Real.pi * (N m : ℝ) / vol) =
      lam * ((∑ m : Fin n, matrixA P S i m *
          ∑ j : Fin n, ∑ k : Fin n, tildeK K j k * tildeK K m j * U j * U k) -
        ∑ m : Fin n, matrixA P S i m * ∑ j : Fin n, tildeK K m j * U j) +
      (∑ m : Fin n, matrixA P S i m * (4 * Real.pi * (N m : ℝ))) / vol := by
    calc (∑ m : Fin n, matrixA P S i m *
          (lam * ((∑ j : Fin n, ∑ k : Fin n, tildeK K j k * tildeK K m j * U j * U k) -
            ∑ j : Fin n, tildeK K m j * U j) + 4 * Real.pi * (N m : ℝ) / vol))
        = ∑ m : Fin n, (lam * (matrixA P S i m *
            ∑ j : Fin n, ∑ k : Fin n, tildeK K j k * tildeK K m j * U j * U k) -
          lam * (matrixA P S i m * ∑ j : Fin n, tildeK K m j * U j) +
          (matrixA P S i m * (4 * Real.pi * (N m : ℝ))) / vol) :=
          Finset.sum_congr rfl fun m _ ↦ by ring
      _ = lam * ((∑ m : Fin n, matrixA P S i m *
            ∑ j : Fin n, ∑ k : Fin n, tildeK K j k * tildeK K m j * U j * U k) -
          ∑ m : Fin n, matrixA P S i m * ∑ j : Fin n, tildeK K m j * U j) +
        (∑ m : Fin n, matrixA P S i m * (4 * Real.pi * (N m : ℝ))) / vol := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.sum_div]
          ring
  have hquad : (∑ m : Fin n, matrixA P S i m *
      ∑ j : Fin n, ∑ k : Fin n, tildeK K j k * tildeK K m j * U j * U k) =
      ∑ k : Fin n, U i * matrixQ K S i k * U k := by
    calc (∑ m : Fin n, matrixA P S i m *
            ∑ j : Fin n, ∑ k : Fin n, tildeK K j k * tildeK K m j * U j * U k)
        = ∑ j : Fin n, ∑ k : Fin n,
            (∑ m : Fin n, matrixA P S i m * tildeK K m j) * (tildeK K j k * U j * U k) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = ∑ j : Fin n, ∑ k : Fin n,
            ((if i = j then (P i)⁻¹ * rowSumInvKT K i else 0) * tildeK K j k) *
              (U j * U k) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hAK : (∑ m : Fin n, matrixA P S i m * tildeK K m j) =
              (matrixA P S * tildeK K) i j := rfl
          rw [hAK, matrixA_mul_tildeK hK, diagonal_apply]
          split_ifs <;> ring
      _ = ∑ k : Fin n, ((P i)⁻¹ * rowSumInvKT K i * tildeK K i k) * (U i * U k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = ∑ k : Fin n, U i * matrixQ K S i k * U k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hQ : (P i)⁻¹ * rowSumInvKT K i * tildeK K i k = matrixQ K S i k := by
            have h1 := congrFun (congrFun (diagonal_div_mul_tildeK hK) i) k
            simp only [Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
            linarith [show (P i)⁻¹ * rowSumInvKT K i * tildeK K i k =
              rowSumInvKT K i / P i * tildeK K i k by ring]
          rw [hQ]; ring
  have hlin : (∑ m : Fin n, matrixA P S i m * ∑ j : Fin n, tildeK K m j * U j) =
      ∑ k : Fin n, U i * matrixQ K S i k := by
    calc (∑ m : Fin n, matrixA P S i m * ∑ j : Fin n, tildeK K m j * U j)
        = ∑ j : Fin n, (∑ m : Fin n, matrixA P S i m * tildeK K m j) * U j := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = ∑ j : Fin n, (if i = j then (P i)⁻¹ * rowSumInvKT K i else 0) * U j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hAK : (∑ m : Fin n, matrixA P S i m * tildeK K m j) =
              (matrixA P S * tildeK K) i j := rfl
          rw [hAK, matrixA_mul_tildeK hK, diagonal_apply]
          split_ifs <;> ring
      _ = (P i)⁻¹ * rowSumInvKT K i * U i := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = U i * ((P i)⁻¹ * rowSumInvKT K i) := by ring
      _ = U i * ∑ k : Fin n, matrixQ K S i k := by
          have hQ1 : (P i)⁻¹ * rowSumInvKT K i = ∑ k : Fin n, matrixQ K S i k := by
            have h1 := congrFun (matrixQ_mulVec_one hK) i
            simp only [mulVec, dotProduct, Pi.one_apply, mul_one, div_eq_inv_mul] at h1
            exact h1.symm
          rw [hQ1]
      _ = ∑ k : Fin n, U i * matrixQ K S i k := Finset.mul_sum _ _ _
  have hb : (∑ m : Fin n, matrixA P S i m * (4 * Real.pi * (N m : ℝ))) = sourceVecB P S N i := by
    rw [sourceVecB_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsum, hquad, hlin, hb, ← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Left multiplication of Eq. (3.5) by $A = P^{-1} S^{-1} P^{-1}$ yields Eq. (3.10):
$\Delta(A \mathbf{v}) = \lambda U Q (\mathbf{U} - \mathbf{1}) + \frac{\mathbf{b}}{|V|}$. -/
theorem IsReducedCSHSolution.matrixA_laplacian {G : SimpleGraph V} {μ : V → ℝ} {w : V → V → ℝ}
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} {v : Fin n → V → ℝ}
    (hv : IsReducedCSHSolution G μ w K N p lam v) (i : Fin n) (x : V) :
    ∑ m : Fin n, matrixA P S i m * muLaplacian G μ w (v m) x =
      lam * ∑ k : Fin n,
        reducedExpU G μ w N p v i x * matrixQ K S i k * (reducedExpU G μ w N p v k x - 1) +
        sourceVecB P S N i / graphVolume μ := by
  simp_rw [hv _ x]
  exact matrixA_mul_reducedRHS hK N (graphVolume μ) lam (fun j ↦ reducedExpU G μ w N p v j x) i

/-- Integral balance identity Eq. (3.11):
$\int_V U Q (\mathbf{U} - \mathbf{1}) \, d\mu + \frac{\mathbf{b}}{\lambda} = \mathbf{0}$. -/
theorem IsReducedCSHSolution.integral_constraint [Nonempty V] {G : SimpleGraph V} {μ : V → ℝ}
    {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {v : Fin n → V → ℝ} (hv : IsReducedCSHSolution G μ w K N p lam v) (i : Fin n) :
    (∑ k : Fin n, muIntegral μ (fun x ↦
        reducedExpU G μ w N p v i x * matrixQ K S i k * (reducedExpU G μ w N p v k x - 1))) +
      sourceVecB P S N i / lam = 0 := by
  have hvol : 0 < graphVolume μ := graphVolume_pos hμ
  have hint0 : muIntegral μ
      (fun x ↦ ∑ m : Fin n, matrixA P S i m * muLaplacian G μ w (v m) x) = 0 := by
    rw [muIntegral_sum]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [muIntegral_const_mul, muIntegral_muLaplacian_eq_zero G hμ hw (v m), mul_zero]
  have hrew : (fun x ↦ ∑ m : Fin n, matrixA P S i m * muLaplacian G μ w (v m) x) =
      fun x ↦ lam * ∑ k : Fin n,
        reducedExpU G μ w N p v i x * matrixQ K S i k * (reducedExpU G μ w N p v k x - 1) +
        sourceVecB P S N i / graphVolume μ :=
    funext (hv.matrixA_laplacian hK i)
  rw [hrew, muIntegral_fun_add, muIntegral_const_mul, muIntegral_sum, muIntegral_const,
    div_mul_cancel₀ _ hvol.ne'] at hint0
  have hdiv := congrArg (· / lam) hint0
  simp only [zero_div, add_div, mul_div_cancel_left₀ _ hlam.ne'] at hdiv
  exact hdiv

/-- Completed-square identity Eq. (3.14):
$\int_V (\mathbf{U} - \tfrac{1}{2}\mathbf{1})^T Q (\mathbf{U} - \tfrac{1}{2}\mathbf{1}) \, d\mu
= \frac{|V|}{4}\sum_{i,j} P_i^{-1}(K^{-1})_{ji} - \frac{4\pi}{\lambda}\sum_{i,j}
P_i^{-1}(K^{-1})_{ji} N_j$. -/
theorem IsReducedCSHSolution.square_identity [Nonempty V] {G : SimpleGraph V} {μ : V → ℝ}
    {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {v : Fin n → V → ℝ} (hv : IsReducedCSHSolution G μ w K N p lam v) :
    muIntegral μ (fun x ↦ ∑ i : Fin n, ∑ k : Fin n,
        (reducedExpU G μ w N p v i x - 1 / 2) * matrixQ K S i k *
          (reducedExpU G μ w N p v k x - 1 / 2)) =
      (graphVolume μ / 4) * criticalThresholdDenom K P -
        4 * Real.pi * criticalThresholdNum K P N / lam := by
  have hsum_i := Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦
    hv.integral_constraint hμ hw hK hlam i
  rw [Finset.sum_add_distrib] at hsum_i
  have halg : ∀ x : V,
      (∑ i : Fin n, ∑ k : Fin n,
        (reducedExpU G μ w N p v i x - 1 / 2) * matrixQ K S i k *
          (reducedExpU G μ w N p v k x - 1 / 2)) =
      (∑ i : Fin n, ∑ k : Fin n,
        reducedExpU G μ w N p v i x * matrixQ K S i k *
          (reducedExpU G μ w N p v k x - 1)) +
      (1 / 4 : ℝ) * ∑ i : Fin n, ∑ k : Fin n, matrixQ K S i k := by
    intro x
    have hsym : (∑ i : Fin n, ∑ k : Fin n, reducedExpU G μ w N p v k x * matrixQ K S i k) =
        ∑ i : Fin n, ∑ k : Fin n, reducedExpU G μ w N p v i x * matrixQ K S i k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hK.isSymm_matrixQ.apply i k]
    calc (∑ i : Fin n, ∑ k : Fin n,
            (reducedExpU G μ w N p v i x - 1 / 2) * matrixQ K S i k *
              (reducedExpU G μ w N p v k x - 1 / 2))
        = (∑ i : Fin n, ∑ k : Fin n,
            reducedExpU G μ w N p v i x * matrixQ K S i k *
              (reducedExpU G μ w N p v k x - 1)) +
          (1 / 2 : ℝ) * (∑ i : Fin n, ∑ k : Fin n,
            reducedExpU G μ w N p v i x * matrixQ K S i k) -
          (1 / 2 : ℝ) * (∑ i : Fin n, ∑ k : Fin n,
            reducedExpU G μ w N p v k x * matrixQ K S i k) +
          (1 / 4 : ℝ) * ∑ i : Fin n, ∑ k : Fin n, matrixQ K S i k := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (∑ i : Fin n, ∑ k : Fin n,
            reducedExpU G μ w N p v i x * matrixQ K S i k *
              (reducedExpU G μ w N p v k x - 1)) +
          (1 / 4 : ℝ) * ∑ i : Fin n, ∑ k : Fin n, matrixQ K S i k := by
          rw [hsym]; ring
  have hQ_one : (∑ i : Fin n, ∑ k : Fin n, matrixQ K S i k) = criticalThresholdDenom K P := by
    have h1 := one_dotProduct_matrixQ_one hK
    simp only [dotProduct, mulVec, Pi.one_apply, one_mul, mul_one, Finset.mul_sum] at h1
    rw [h1, criticalThresholdDenom_def]
  have hb_one : (∑ i : Fin n, sourceVecB P S N i / lam) =
      4 * Real.pi * criticalThresholdNum K P N / lam := by
    rw [← Finset.sum_div]
    have h1 := one_dotProduct_sourceVecB hK N
    simp only [dotProduct, Pi.one_apply, one_mul] at h1
    rw [h1, criticalThresholdNum_def]
  have hint_eq : muIntegral μ (fun x ↦ ∑ i : Fin n, ∑ k : Fin n,
      reducedExpU G μ w N p v i x * matrixQ K S i k *
        (reducedExpU G μ w N p v k x - 1)) =
      -(4 * Real.pi * criticalThresholdNum K P N / lam) := by
    have hswap : (∑ i : Fin n, ∑ k : Fin n, muIntegral μ (fun x ↦
        reducedExpU G μ w N p v i x * matrixQ K S i k * (reducedExpU G μ w N p v k x - 1))) =
        muIntegral μ (fun x ↦ ∑ i : Fin n, ∑ k : Fin n,
          reducedExpU G μ w N p v i x * matrixQ K S i k * (reducedExpU G μ w N p v k x - 1)) := by
      simp_rw [← muIntegral_sum]
    rw [← hswap, ← hb_one]
    linarith
  have hfn : (fun x ↦ ∑ i : Fin n, ∑ k : Fin n,
      (reducedExpU G μ w N p v i x - 1 / 2) * matrixQ K S i k *
        (reducedExpU G μ w N p v k x - 1 / 2)) =
      fun x ↦ (∑ i : Fin n, ∑ k : Fin n,
        reducedExpU G μ w N p v i x * matrixQ K S i k *
          (reducedExpU G μ w N p v k x - 1)) +
        (1 / 4 : ℝ) * criticalThresholdDenom K P := by
    ext x; rw [halg x, hQ_one]
  rw [hfn, muIntegral_fun_add, hint_eq, muIntegral_const]
  ring

/-- The critical coupling threshold $\lambda_0$ from Eq. (1.8) and Eq. (3.7):
$\lambda_0 = \frac{16\pi}{|V|}
\frac{\sum_{i,j} P_i^{-1} (K^{-1})_{ji} N_j}{\sum_{i,j} P_i^{-1} (K^{-1})_{ji}}$. -/
@[expose] noncomputable def criticalLambda0 (μ : V → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (P : Fin n → ℝ) (N : Fin n → ℕ) : ℝ :=
  (16 * Real.pi / graphVolume μ) * (criticalThresholdNum K P N / criticalThresholdDenom K P)

lemma criticalLambda0_nonneg [Nonempty V] (hn : 0 < n) {μ : V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (N : Fin n → ℕ) :
    0 ≤ criticalLambda0 μ K P N := by
  have hvol : 0 < graphVolume μ := graphVolume_pos hμ
  exact mul_nonneg (div_nonneg (by positivity) hvol.le)
    (div_nonneg (criticalThresholdNum_nonneg hK N) (criticalThresholdDenom_pos hn hK).le)

lemma criticalLambda0_pos [Nonempty V] (hn : 0 < n) {μ : V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} (hN : ∃ i : Fin n, 0 < N i) :
    0 < criticalLambda0 μ K P N := by
  have hvol : 0 < graphVolume μ := graphVolume_pos hμ
  exact mul_pos (div_pos (by positivity) hvol)
    (div_pos (criticalThresholdNum_pos hK hN) (criticalThresholdDenom_pos hn hK))

/-- **Non-strict necessary coupling bound (Eq. (1.8), Eq. (3.7))**: for every connected
finite weighted graph (including single-vertex graphs), any solution of Eq. (1.1) at `λ > 0`
satisfies $\lambda \ge \lambda_0$. -/
theorem necessary_lambda_ge_criticalLambda0 (hn : 0 < n) {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {u : Fin n → V → ℝ} (hu : IsNonAbelianCSHSolution G μ w K N p lam u) :
    criticalLambda0 μ K P N ≤ lam := by
  have hne : Nonempty V := hG.nonempty
  have hvol : 0 < graphVolume μ := graphVolume_pos hμ
  let v : Fin n → V → ℝ := fun i x ↦ u i x - Real.log (rowSumInvKT K i) - bgU0 G μ w N p i x
  have hv : IsReducedCSHSolution G μ w K N p lam v := by
    rw [isReducedCSHSolution_iff_isNonAbelianCSHSolution hG hw hμ hK]
    convert hu using 2 with i x
    dsimp [v]; ring
  have hsq := hv.square_identity hμ hw hK hlam
  have hnonneg : 0 ≤ muIntegral μ (fun x ↦ ∑ i : Fin n, ∑ k : Fin n,
      (reducedExpU G μ w N p v i x - 1 / 2) * matrixQ K S i k *
        (reducedExpU G μ w N p v k x - 1 / 2)) := by
    refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ.nonneg x) ?_
    have hpsd := (hK.posDef_matrixQ hn).posSemidef
    have hq := hpsd.dotProduct_mulVec_nonneg
      (fun i ↦ reducedExpU G μ w N p v i x - 1 / 2)
    simpa [dotProduct, mulVec, Finset.mul_sum, mul_assoc] using hq
  rw [hsq] at hnonneg
  have hden := criticalThresholdDenom_pos hn hK
  have h1 : 4 * Real.pi * criticalThresholdNum K P N / lam ≤
      (graphVolume μ / 4) * criticalThresholdDenom K P := by linarith
  have h2 : 4 * Real.pi * criticalThresholdNum K P N ≤
      lam * ((graphVolume μ / 4) * criticalThresholdDenom K P) := (div_le_iff₀' hlam).mp h1
  rw [criticalLambda0]
  have h3 : (16 * Real.pi / graphVolume μ) *
      (criticalThresholdNum K P N / criticalThresholdDenom K P) *
      ((graphVolume μ / 4) * criticalThresholdDenom K P) =
      4 * Real.pi * criticalThresholdNum K P N := by
    field_simp [hvol.ne', hden.ne']
    ring
  have hfac : 0 < (graphVolume μ / 4) * criticalThresholdDenom K P := by positivity
  nlinarith

/-- **Strict necessary coupling bound (Theorem 1.1(i), Eq. (1.8))**: whenever the vortex
source density is non-constant on `V` (or `N = 0`), every solution of Eq. (1.1) at `λ > 0`
satisfies strict inequality $\lambda > \lambda_0$. -/
theorem necessary_lambda_gt_criticalLambda0 (hn : 0 < n) {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    (hnonconst : (∃ (i : Fin n) (x₀ x₁ : V),
        abelianSource μ (N i) (p i) x₀ ≠ abelianSource μ (N i) (p i) x₁) ∨
      ∀ i : Fin n, N i = 0)
    {u : Fin n → V → ℝ} (hu : IsNonAbelianCSHSolution G μ w K N p lam u) :
    criticalLambda0 μ K P N < lam := by
  by_cases hN0 : ∀ i : Fin n, N i = 0
  · have hnum0 : criticalThresholdNum K P N = 0 := by
      simp [criticalThresholdNum_def, hN0]
    rw [criticalLambda0, hnum0, zero_div, mul_zero]
    exact hlam
  · push Not at hN0
    obtain ⟨i_pos, hi_pos_ne⟩ := hN0
    have hi_pos : 0 < N i_pos := Nat.pos_of_ne_zero hi_pos_ne
    obtain ⟨i₀, x₀, x₁, hne_src⟩ := hnonconst.resolve_right (by push Not; exact ⟨i_pos, hi_pos_ne⟩)
    refine lt_of_le_of_ne (necessary_lambda_ge_criticalLambda0 hn hG hμ hw hK hlam hu) fun heq ↦ ?_
    have hne : Nonempty V := hG.nonempty
    have hvol : 0 < graphVolume μ := graphVolume_pos hμ
    have hden := criticalThresholdDenom_pos hn hK
    let v : Fin n → V → ℝ := fun i x ↦ u i x - Real.log (rowSumInvKT K i) - bgU0 G μ w N p i x
    have hv : IsReducedCSHSolution G μ w K N p lam v := by
      rw [isReducedCSHSolution_iff_isNonAbelianCSHSolution hG hw hμ hK]
      convert hu using 2 with i x
      dsimp [v]; ring
    have hsq := hv.square_identity hμ hw hK hlam
    have hrhs0 : (graphVolume μ / 4) * criticalThresholdDenom K P -
        4 * Real.pi * criticalThresholdNum K P N / lam = 0 := by
      rw [← heq, criticalLambda0]
      have hnum_ne : criticalThresholdNum K P N ≠ 0 :=
        (criticalThresholdNum_pos hK ⟨i_pos, hi_pos⟩).ne'
      field_simp [hvol.ne', hden.ne', hnum_ne]
      ring
    rw [hrhs0] at hsq
    have hpt0 : ∀ x : V, (∑ i : Fin n, ∑ k : Fin n,
        (reducedExpU G μ w N p v i x - 1 / 2) * matrixQ K S i k *
          (reducedExpU G μ w N p v k x - 1 / 2)) = 0 :=
      eq_zero_of_muIntegral_eq_zero hμ (fun x ↦ by
        have hq := (hK.posDef_matrixQ hn).posSemidef.dotProduct_mulVec_nonneg
          (fun i ↦ reducedExpU G μ w N p v i x - 1 / 2)
        simpa [dotProduct, mulVec, Finset.mul_sum, mul_assoc] using hq) hsq
    have hU_half : ∀ (i : Fin n) (x : V), reducedExpU G μ w N p v i x = 1 / 2 := by
      intro i x
      let vec : Fin n → ℝ := fun m ↦ reducedExpU G μ w N p v m x - 1 / 2
      have hvec0 : vec = 0 := by
        by_contra hnz
        have hnz_fs : Finsupp.equivFunOnFinite.symm vec ≠ 0 := fun h0 ↦
          hnz (funext fun m ↦ by simpa using DFunLike.congr_fun h0 m)
        have hpos := (hK.posDef_matrixQ hn).2 hnz_fs
        have hform : (∑ m : Fin n, ∑ k : Fin n,
            (reducedExpU G μ w N p v m x - 1 / 2) * matrixQ K S m k *
              (reducedExpU G μ w N p v k x - 1 / 2)) =
            (Finsupp.equivFunOnFinite.symm vec).sum fun m xm ↦
              (Finsupp.equivFunOnFinite.symm vec).sum fun k xk ↦
                star xm * matrixQ K S m k * xk := by
          simp [vec, Finsupp.sum_fintype, mul_assoc]
        rw [← hform, hpt0 x] at hpos
        exact lt_irrefl 0 hpos
      have hi := congrFun hvec0 i
      dsimp [vec] at hi
      linarith
    have hv_eq : ∀ x : V, v i₀ x = -Real.log 2 - bgU0 G μ w N p i₀ x := fun x ↦ by
      have h1 := congrArg Real.log (hU_half i₀ x)
      rw [reducedExpU, Real.log_exp] at h1
      have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      linarith
    have hlap_v : ∀ x : V, muLaplacian G μ w (v i₀) x =
        4 * Real.pi * (N i₀ : ℝ) / graphVolume μ - abelianSource μ (N i₀) (p i₀) x := fun x ↦ by
      have hfn : v i₀ = fun y ↦ (-(bgU0 G μ w N p i₀)) y + (-Real.log 2) := funext fun y ↦ by
        rw [hv_eq y]; dsimp; ring
      rw [hfn, muLaplacian_add_const, muLaplacian_neg, muLaplacian_bgU0 hG hw hμ N p i₀ x]
      ring
    have hv_x₀ := hv i₀ x₀
    have hv_x₁ := hv i₀ x₁
    rw [hlap_v x₀] at hv_x₀
    rw [hlap_v x₁] at hv_x₁
    simp_rw [hU_half] at hv_x₀ hv_x₁
    exact hne_src (by linarith)

/-- **Sharp boundary witness at $\lambda = \lambda_0 = 16\pi$ on a single-vertex graph**:
for $V = \mathrm{Fin}\,1$ with $\mu(0) = 1$, $n = 1$, Cartan matrix $K = (2)$ (`cartanA1`),
$N_1 = 1$, and $\lambda = \lambda_0 = 16\pi$, the constant field $u_1(0) = -\ln 4$ solves
Eq. (1.1) identically, showing that strict inequality $\lambda > \lambda_0$ requires
non-constant vortex source density (when $N \ne 0$). -/
theorem saturated_single_vertex_counterexample :
    let G : SimpleGraph (Fin 1) := ⊥
    let μ : Fin 1 → ℝ := fun _ ↦ 1
    let w : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let N : Fin 1 → ℕ := fun _ ↦ 1
    let p : ∀ i : Fin 1, Fin (N i) → Fin 1 := fun _ _ ↦ 0
    let lam : ℝ := criticalLambda0 μ cartanA1 (fun _ ↦ 1) N
    let u : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ -Real.log 4
    lam = 16 * Real.pi ∧ IsNonAbelianCSHSolution G μ w cartanA1 N p lam u := by
  dsimp only
  have hvol : graphVolume (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by simp [graphVolume_def]
  have hinv : cartanA1⁻¹ = Matrix.of fun _ _ ↦ (2⁻¹ : ℝ) := by
    apply inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; norm_num [cartanA1_def, Matrix.mul_apply]
  have hden : criticalThresholdDenom cartanA1 (fun _ ↦ 1) = 1 / 2 := by
    simp [criticalThresholdDenom_def, hinv]
  have hnum : criticalThresholdNum cartanA1 (fun _ ↦ 1) (fun _ ↦ 1) = 1 / 2 := by
    simp [criticalThresholdNum_def, hinv]
  have hlam : criticalLambda0 (fun _ : Fin 1 ↦ (1 : ℝ)) cartanA1 (fun _ ↦ 1) (fun _ ↦ 1) =
      16 * Real.pi := by
    rw [criticalLambda0, hvol, hden, hnum]
    ring
  refine ⟨hlam, fun i x ↦ ?_⟩
  rw [Subsingleton.elim i 0, Subsingleton.elim x 0, hlam]
  have hlap : muLaplacian (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ 1) (fun _ _ ↦ 1)
      (fun _ ↦ -Real.log 4) 0 = 0 := by
    simp [muLaplacian_def]
  have hexp : Real.exp (-Real.log 4) = 1 / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hsrc : abelianSource (fun _ : Fin 1 ↦ (1 : ℝ)) 1 (fun _ ↦ 0) 0 = 4 * Real.pi := by
    simp [abelianSource_def, muDirac_self]
  rw [hlap, hsrc]
  simp only [Fin.sum_univ_one, cartanA1_def, of_apply, hexp]
  ring

/-- **Negative-coupling witness showing `0 < lam` is required in Theorem 1.1(i) and Lemma 3.1**:
on the connected 2-vertex graph $K_2$ (`V = Fin 2`, `G = ⊤`) with unit vertex measure `μ ≡ 1`,
positive edge weight $w_{01} = w_{10} = \frac{4\pi}{7 \ln 4}$, Cartan matrix `cartanA1`,
single vortex `N = (1)` at `0` (so the vortex source density is non-constant on `V`), and
$\lambda = -\frac{16\pi}{7} < 0 < 8\pi = \lambda_0$, the profile $u(0) = 0$, $u(1) = -\ln 4$
solves Eq. (1.1) (`IsNonAbelianCSHSolution`). Thus the literal threshold claims
(Theorem 1.1(i), Eq. (1.8), Lemma 3.1, Eq. (3.7)) fail for $\lambda < 0$ without `0 < lam`. -/
theorem negative_lambda_nonAbelianCSHSolution_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let μ : Fin 2 → ℝ := fun _ ↦ 1
    let c : ℝ := 4 * Real.pi / (7 * Real.log 4)
    let w : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ c
    let N : Fin 1 → ℕ := fun _ ↦ 1
    let p : ∀ i : Fin 1, Fin (N i) → Fin 2 := fun _ _ ↦ 0
    let lam : ℝ := -(16 * Real.pi / 7)
    let u : Fin 1 → Fin 2 → ℝ := fun _ x ↦ if x = 0 then 0 else -Real.log 4
    G.Connected ∧ IsPosVertexMeasure μ ∧ G.IsPosEdgeWeight w ∧
      (∃ (i : Fin 1) (x₀ x₁ : Fin 2),
        abelianSource μ (N i) (p i) x₀ ≠ abelianSource μ (N i) (p i) x₁) ∧
      lam < 0 ∧ criticalLambda0 μ cartanA1 (fun _ ↦ 1) N = 8 * Real.pi ∧
      lam < criticalLambda0 μ cartanA1 (fun _ ↦ 1) N ∧
      IsNonAbelianCSHSolution G μ w cartanA1 N p lam u := by
  dsimp only
  have hG : (⊤ : SimpleGraph (Fin 2)).Connected :=
    ⟨fun x y ↦ if h : x = y then h ▸ .refl _ else SimpleGraph.Adj.reachable h⟩
  have hμ : IsPosVertexMeasure (fun _ : Fin 2 ↦ (1 : ℝ)) := fun _ ↦ one_pos
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hc_pos : 0 < 4 * Real.pi / (7 * Real.log 4) :=
    div_pos (by positivity) (mul_pos (by norm_num) hlog4_pos)
  have hw : (⊤ : SimpleGraph (Fin 2)).IsPosEdgeWeight
      (fun _ _ : Fin 2 ↦ 4 * Real.pi / (7 * Real.log 4)) :=
    ⟨fun _ _ _ ↦ hc_pos, fun _ _ ↦ rfl⟩
  have hnonconst : ∃ (i : Fin 1) (x₀ x₁ : Fin 2),
      abelianSource (fun _ : Fin 2 ↦ (1 : ℝ)) ((fun _ : Fin 1 ↦ 1) i)
        ((fun (_ : Fin 1) _ ↦ (0 : Fin 2)) i) x₀ ≠
      abelianSource (fun _ : Fin 2 ↦ (1 : ℝ)) ((fun _ : Fin 1 ↦ 1) i)
        ((fun (_ : Fin 1) _ ↦ (0 : Fin 2)) i) x₁ := by
    refine ⟨0, 0, 1, ?_⟩
    have h0 : abelianSource (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (fun _ ↦ 0) 0 = 4 * Real.pi := by
      simp [abelianSource_def, muDirac_self]
    have h1 : abelianSource (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (fun _ ↦ 0) 1 = 0 := by
      simp [abelianSource_def, muDirac_of_ne]
    rw [h0, h1]
    exact (by positivity : (0 : ℝ) < 4 * Real.pi).ne'
  have hvol : graphVolume (fun _ : Fin 2 ↦ (1 : ℝ)) = 2 := by simp [graphVolume_def]
  have hinv : cartanA1⁻¹ = Matrix.of fun _ _ ↦ (2⁻¹ : ℝ) := by
    apply inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; norm_num [cartanA1_def, Matrix.mul_apply]
  have hden : criticalThresholdDenom cartanA1 (fun _ ↦ 1) = 1 / 2 := by
    simp [criticalThresholdDenom_def, hinv]
  have hnum : criticalThresholdNum cartanA1 (fun _ ↦ 1) (fun _ ↦ 1) = 1 / 2 := by
    simp [criticalThresholdNum_def, hinv]
  have hlam0 : criticalLambda0 (fun _ : Fin 2 ↦ (1 : ℝ)) cartanA1 (fun _ ↦ 1) (fun _ ↦ 1) =
      8 * Real.pi := by
    rw [criticalLambda0, hvol, hden, hnum]
    ring
  have hlam_neg : -(16 * Real.pi / 7) < 0 := by linarith [Real.pi_pos]
  refine ⟨hG, hμ, hw, hnonconst, hlam_neg, hlam0, by linarith [Real.pi_pos], fun i x ↦ ?_⟩
  rcases Subsingleton.elim i 0 with rfl
  have hmul_c : (4 * Real.pi / (7 * Real.log 4)) * Real.log 4 = 4 * Real.pi / 7 := by
    field_simp [hlog4_pos.ne']
  let u1 : Fin 2 → ℝ := fun y ↦ if y = 0 then 0 else -Real.log 4
  have hu0 : u1 0 = 0 := by simp [u1]
  have hu1 : u1 1 = -Real.log 4 := by simp [u1]
  have hlap0 : muLaplacian (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1)
      (fun _ _ ↦ 4 * Real.pi / (7 * Real.log 4)) u1 0 = -(4 * Real.pi / 7) := by
    rw [muLaplacian_def, Fin.sum_univ_two]
    have h00 : ¬ (⊤ : SimpleGraph (Fin 2)).Adj 0 0 := by decide
    have h10 : (⊤ : SimpleGraph (Fin 2)).Adj 1 0 := by decide
    simp only [h00, h10, ↓reduceIte, hu0, hu1]
    linarith [hmul_c]
  have hlap1 : muLaplacian (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1)
      (fun _ _ ↦ 4 * Real.pi / (7 * Real.log 4)) u1 1 = 4 * Real.pi / 7 := by
    rw [muLaplacian_def, Fin.sum_univ_two]
    have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    have h11 : ¬ (⊤ : SimpleGraph (Fin 2)).Adj 1 1 := by decide
    simp only [h01, h11, ↓reduceIte, hu0, hu1]
    linarith [hmul_c]
  have hsrc0 : abelianSource (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (fun _ ↦ 0) 0 = 4 * Real.pi := by
    simp [abelianSource_def, muDirac_self]
  have hsrc1 : abelianSource (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (fun _ ↦ 0) 1 = 0 := by
    simp [abelianSource_def, muDirac_of_ne]
  have hexp1 : Real.exp (-Real.log 4) = 1 / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  fin_cases x
  · change muLaplacian (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1)
        (fun _ _ ↦ 4 * Real.pi / (7 * Real.log 4)) u1 0 =
      -(16 * Real.pi / 7) * ((∑ j : Fin 1, ∑ k : Fin 1,
          cartanA1 k j * cartanA1 j 0 * Real.exp (u1 0) * Real.exp (u1 0)) -
        ∑ j : Fin 1, cartanA1 j 0 * Real.exp (u1 0)) +
      abelianSource (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (fun _ ↦ 0) 0
    rw [hlap0, hsrc0, hu0, Real.exp_zero]
    simp only [Fin.sum_univ_one, cartanA1_def, of_apply]
    ring
  · change muLaplacian (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1)
        (fun _ _ ↦ 4 * Real.pi / (7 * Real.log 4)) u1 1 =
      -(16 * Real.pi / 7) * ((∑ j : Fin 1, ∑ k : Fin 1,
          cartanA1 k j * cartanA1 j 1 * Real.exp (u1 1) * Real.exp (u1 1)) -
        ∑ j : Fin 1, cartanA1 j 1 * Real.exp (u1 1)) +
      abelianSource (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (fun _ ↦ 0) 1
    rw [hlap1, hsrc1, hu1, hexp1]
    simp only [Fin.sum_univ_one, cartanA1_def, of_apply]
    ring

end NonAbelianSystem

/-! ### Section 4 (Part 1): Energy Functional `I(v)` and Euler–Lagrange Equivalence -/

section EnergyFunctional

variable {V : Type*} [Fintype V] {n : ℕ}

/-- The variational energy functional $I(\mathbf{v})$ from Eq. (4.1):
$$I(\mathbf{v}) = \frac{1}{2}\sum_{j,k=1}^n \int_V A_{kj}\Gamma(v_k, v_j)\,d\mu
+ \frac{\lambda}{2}\int_V (\mathbf{U}-\mathbf{1})^T Q (\mathbf{U}-\mathbf{1})\,d\mu
+ \int_V \frac{\mathbf{b}^T \mathbf{v}}{|V|}\,d\mu.$$ -/
@[expose] noncomputable def vortexEnergyI (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (lam : ℝ) (v : Fin n → V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ j : Fin n, ∑ k : Fin n,
      matrixA P S k j * muIntegral μ (carreDuChamp G μ w (v k) (v j))) +
    (lam / 2) * muIntegral μ (fun x ↦ ∑ j : Fin n, ∑ k : Fin n,
      (reducedExpU G μ w N p v j x - 1) * matrixQ K S j k *
        (reducedExpU G μ w N p v k x - 1)) +
    muIntegral μ (fun x ↦ ∑ j : Fin n, (sourceVecB P S N j / graphVolume μ) * v j x)

lemma vortexEnergyI_def (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (lam : ℝ) (v : Fin n → V → ℝ) :
    vortexEnergyI G μ w K S P N p lam v =
      (1 / 2 : ℝ) * (∑ j : Fin n, ∑ k : Fin n,
          matrixA P S k j * muIntegral μ (carreDuChamp G μ w (v k) (v j))) +
        (lam / 2) * muIntegral μ (fun x ↦ ∑ j : Fin n, ∑ k : Fin n,
          (reducedExpU G μ w N p v j x - 1) * matrixQ K S j k *
            (reducedExpU G μ w N p v k x - 1)) +
        muIntegral μ (fun x ↦ ∑ j : Fin n, (sourceVecB P S N j / graphVolume μ) * v j x) := rfl

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ)
    (x : ℝ) (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- First variation (directional derivative at $s = 0$) of `vortexEnergyI` along any test vector
$\boldsymbol{\varphi} : \mathrm{Fin}\,n \to V \to \mathbb{R}$. -/
theorem hasDerivAt_vortexEnergyI_line {G : SimpleGraph V} {μ : V → ℝ} {w : V → V → ℝ}
    (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (lam : ℝ) (v φ : Fin n → V → ℝ) :
    HasDerivAt (fun s : ℝ ↦ vortexEnergyI G μ w K S P N p lam (fun i x ↦ v i x + s * φ i x))
      (∑ j : Fin n, muIntegral μ (fun x ↦
        (-(∑ k : Fin n, matrixA P S j k * muLaplacian G μ w (v k) x) +
          lam * ∑ k : Fin n,
            reducedExpU G μ w N p v j x * matrixQ K S j k *
              (reducedExpU G μ w N p v k x - 1) +
          sourceVecB P S N j / graphVolume μ) * φ j x)) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (∑ j : Fin n, ∑ k : Fin n,
      matrixA P S k j * muIntegral μ (carreDuChamp G μ w
        (fun x ↦ v k x + s * φ k x) (fun x ↦ v j x + s * φ j x))))
      (∑ j : Fin n, muIntegral μ (fun x ↦
        (-(∑ k : Fin n, matrixA P S j k * muLaplacian G μ w (v k) x)) * φ j x)) 0 := by
    have hpoly : (fun s : ℝ ↦ (1 / 2 : ℝ) * (∑ j : Fin n, ∑ k : Fin n,
        matrixA P S k j * muIntegral μ (carreDuChamp G μ w
          (fun x ↦ v k x + s * φ k x) (fun x ↦ v j x + s * φ j x)))) =
        fun s : ℝ ↦
          ((1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin n,
            matrixA P S k j * muIntegral μ (carreDuChamp G μ w (v k) (v j))) +
          s * (∑ j : Fin n, ∑ k : Fin n,
            matrixA P S k j * muIntegral μ (carreDuChamp G μ w (v k) (φ j))) +
          s ^ 2 * ((1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin n,
            matrixA P S k j * muIntegral μ (carreDuChamp G μ w (φ k) (φ j))) := by
      ext s
      have hbilin : ∀ j k : Fin n,
          muIntegral μ (carreDuChamp G μ w
            (fun x ↦ v k x + s * φ k x) (fun x ↦ v j x + s * φ j x)) =
          muIntegral μ (carreDuChamp G μ w (v k) (v j)) +
            s * muIntegral μ (carreDuChamp G μ w (v k) (φ j)) +
            s * muIntegral μ (carreDuChamp G μ w (φ k) (v j)) +
            s ^ 2 * muIntegral μ (carreDuChamp G μ w (φ k) (φ j)) := by
        intro j k
        have hfn : carreDuChamp G μ w
            (fun x ↦ v k x + s * φ k x) (fun x ↦ v j x + s * φ j x) =
            fun x ↦ carreDuChamp G μ w (v k) (v j) x +
              s * carreDuChamp G μ w (v k) (φ j) x +
              s * carreDuChamp G μ w (φ k) (v j) x +
              s ^ 2 * carreDuChamp G μ w (φ k) (φ j) x := by
          ext x
          change carreDuChamp G μ w (v k + s • φ k) (v j + s • φ j) x = _
          rw [carreDuChamp_add_left, carreDuChamp_add_right, carreDuChamp_add_right,
            carreDuChamp_smul_left, carreDuChamp_smul_left,
            carreDuChamp_smul_right, carreDuChamp_smul_right]
          ring
        rw [hfn, muIntegral_fun_add, muIntegral_fun_add, muIntegral_fun_add,
          muIntegral_const_mul, muIntegral_const_mul, muIntegral_const_mul]
      have hswap_vk : (∑ j : Fin n, ∑ k : Fin n,
          matrixA P S k j * muIntegral μ (carreDuChamp G μ w (φ k) (v j))) =
          ∑ j : Fin n, ∑ k : Fin n,
            matrixA P S k j * muIntegral μ (carreDuChamp G μ w (v k) (φ j)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hK.isSymm_matrixA.apply k j]
        congr 2
        ext x
        exact carreDuChamp_comm G μ w (φ j) (v k) x
      have hexp : ∀ j k : Fin n,
          matrixA P S k j * muIntegral μ (carreDuChamp G μ w
            (fun x ↦ v k x + s * φ k x) (fun x ↦ v j x + s * φ j x)) =
          matrixA P S k j * muIntegral μ (carreDuChamp G μ w (v k) (v j)) +
            s * (matrixA P S k j * muIntegral μ (carreDuChamp G μ w (v k) (φ j))) +
            s * (matrixA P S k j * muIntegral μ (carreDuChamp G μ w (φ k) (v j))) +
            s ^ 2 * (matrixA P S k j * muIntegral μ (carreDuChamp G μ w (φ k) (φ j))) := by
        intro j k; rw [hbilin j k]; ring
      simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hswap_vk]
      ring
    rw [hpoly]
    have hsq0 : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by
      have hm : HasDerivAt (fun s : ℝ ↦ s * s) (1 * 0 + 0 * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))
      have heq : (fun s : ℝ ↦ s * s) = fun s : ℝ ↦ s ^ 2 := funext fun s ↦ (sq s).symm
      rw [heq] at hm
      convert hm using 1
      ring
    have hd := (((hasDerivAt_id (0 : ℝ)).mul_const
        (∑ j : Fin n, ∑ k : Fin n,
          matrixA P S k j * muIntegral μ (carreDuChamp G μ w (v k) (φ j)))).const_add
        ((1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin n,
          matrixA P S k j * muIntegral μ (carreDuChamp G μ w (v k) (v j)))).add
      (hsq0.mul_const ((1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin n,
        matrixA P S k j * muIntegral μ (carreDuChamp G μ w (φ k) (φ j))))
    convert hd using 1
    · rfl
    have h0 : (1 : ℝ) * (∑ j : Fin n, ∑ k : Fin n,
          matrixA P S k j * muIntegral μ (carreDuChamp G μ w (v k) (φ j))) +
          0 * ((1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin n,
            matrixA P S k j * muIntegral μ (carreDuChamp G μ w (φ k) (φ j))) =
          ∑ j : Fin n, ∑ k : Fin n,
            matrixA P S k j * muIntegral μ (carreDuChamp G μ w (v k) (φ j)) := by ring
    rw [h0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgreen : ∀ k : Fin n,
        matrixA P S k j * muIntegral μ (carreDuChamp G μ w (v k) (φ j)) =
          muIntegral μ (fun x ↦ -(matrixA P S j k * muLaplacian G μ w (v k) x) * φ j x) := by
      intro k
      rw [muIntegral_carreDuChamp_eq_neg_muIntegral_muLaplacian_mul G hμ hw (v k) (φ j),
        hK.isSymm_matrixA.apply k j, mul_neg, ← neg_mul, ← muIntegral_const_mul]
      congr 1; ext x; ring
    simp only [hgreen, ← muIntegral_sum, ← Finset.sum_mul]
    congr 1; ext x; rw [Finset.sum_neg_distrib]
  have h2 : HasDerivAt (fun s : ℝ ↦ (lam / 2) * muIntegral μ (fun x ↦
      ∑ j : Fin n, ∑ k : Fin n,
        (reducedExpU G μ w N p (fun i y ↦ v i y + s * φ i y) j x - 1) * matrixQ K S j k *
          (reducedExpU G μ w N p (fun i y ↦ v i y + s * φ i y) k x - 1)))
      (∑ j : Fin n, muIntegral μ (fun x ↦
        (lam * ∑ k : Fin n,
          reducedExpU G μ w N p v j x * matrixQ K S j k *
            (reducedExpU G μ w N p v k x - 1)) * φ j x)) 0 := by
    have hterm : ∀ (x : V) (j k : Fin n),
        HasDerivAt (fun s : ℝ ↦
          (reducedExpU G μ w N p (fun i y ↦ v i y + s * φ i y) j x - 1) * matrixQ K S j k *
            (reducedExpU G μ w N p (fun i y ↦ v i y + s * φ i y) k x - 1))
          (reducedExpU G μ w N p v j x * φ j x * matrixQ K S j k *
              (reducedExpU G μ w N p v k x - 1) +
            (reducedExpU G μ w N p v j x - 1) * matrixQ K S j k *
              (reducedExpU G μ w N p v k x * φ k x)) 0 := by
      intro x j k
      have hd_exp : ∀ m : Fin n,
          HasDerivAt (fun s : ℝ ↦ reducedExpU G μ w N p (fun i y ↦ v i y + s * φ i y) m x)
            (reducedExpU G μ w N p v m x * φ m x) 0 := by
        intro m
        have hlin : HasDerivAt (fun s : ℝ ↦ bgU0 G μ w N p m x + (v m x + s * φ m x))
            (φ m x) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (φ m x)).const_add
            (bgU0 G μ w N p m x + v m x)
        have hcomp : HasDerivAt (fun s : ℝ ↦ Real.exp (bgU0 G μ w N p m x + (v m x + s * φ m x)))
            (Real.exp (bgU0 G μ w N p m x + (v m x + 0 * φ m x)) * φ m x) 0 :=
          hlin.exp
        have hval : Real.exp (bgU0 G μ w N p m x + (v m x + 0 * φ m x)) * φ m x =
            reducedExpU G μ w N p v m x * φ m x := by
          simp [reducedExpU]
        rwa [hval] at hcomp
      have hmul : HasDerivAt (fun s : ℝ ↦
          (reducedExpU G μ w N p (fun i y ↦ v i y + s * φ i y) j x - 1) * matrixQ K S j k *
            (reducedExpU G μ w N p (fun i y ↦ v i y + s * φ i y) k x - 1))
          (reducedExpU G μ w N p v j x * φ j x * matrixQ K S j k *
              (reducedExpU G μ w N p (fun i y ↦ v i y + 0 * φ i y) k x - 1) +
            (reducedExpU G μ w N p (fun i y ↦ v i y + 0 * φ i y) j x - 1) * matrixQ K S j k *
              (reducedExpU G μ w N p v k x * φ k x)) 0 :=
        ((hd_exp j).sub_const 1).mul_const (matrixQ K S j k) |>.mul
          ((hd_exp k).sub_const 1)
      have hval2 : reducedExpU G μ w N p v j x * φ j x * matrixQ K S j k *
            (reducedExpU G μ w N p (fun i y ↦ v i y + 0 * φ i y) k x - 1) +
          (reducedExpU G μ w N p (fun i y ↦ v i y + 0 * φ i y) j x - 1) * matrixQ K S j k *
            (reducedExpU G μ w N p v k x * φ k x) =
          reducedExpU G μ w N p v j x * φ j x * matrixQ K S j k *
            (reducedExpU G μ w N p v k x - 1) +
          (reducedExpU G μ w N p v j x - 1) * matrixQ K S j k *
            (reducedExpU G μ w N p v k x * φ k x) := by
        simp [reducedExpU]
      rwa [hval2] at hmul
    have hsum_deriv : HasDerivAt (fun s : ℝ ↦ (lam / 2) * muIntegral μ (fun x ↦
        ∑ j : Fin n, ∑ k : Fin n,
          (reducedExpU G μ w N p (fun i y ↦ v i y + s * φ i y) j x - 1) * matrixQ K S j k *
            (reducedExpU G μ w N p (fun i y ↦ v i y + s * φ i y) k x - 1)))
        ((lam / 2) * ∑ x : V, μ x * ∑ j : Fin n, ∑ k : Fin n,
          (reducedExpU G μ w N p v j x * φ j x * matrixQ K S j k *
              (reducedExpU G μ w N p v k x - 1) +
            (reducedExpU G μ w N p v j x - 1) * matrixQ K S j k *
              (reducedExpU G μ w N p v k x * φ k x))) 0 := by
      have hint_rew : (fun s : ℝ ↦ (lam / 2) * muIntegral μ (fun x ↦
          ∑ j : Fin n, ∑ k : Fin n,
            (reducedExpU G μ w N p (fun i y ↦ v i y + s * φ i y) j x - 1) * matrixQ K S j k *
              (reducedExpU G μ w N p (fun i y ↦ v i y + s * φ i y) k x - 1))) =
          fun s : ℝ ↦ (lam / 2) * ∑ x : V, μ x * ∑ j : Fin n, ∑ k : Fin n,
            (reducedExpU G μ w N p (fun i y ↦ v i y + s * φ i y) j x - 1) * matrixQ K S j k *
              (reducedExpU G μ w N p (fun i y ↦ v i y + s * φ i y) k x - 1) := by
        ext s; rw [muIntegral_def]
      rw [hint_rew]
      refine HasDerivAt.const_mul (lam / 2) ?_
      refine hasDerivAt_finset_sum Finset.univ _ _ 0 fun x _ ↦ ?_
      exact (hasDerivAt_finset_sum Finset.univ _ _ 0 fun j _ ↦
        hasDerivAt_finset_sum Finset.univ _ _ 0 fun k _ ↦ hterm x j k).const_mul (μ x)
    convert hsum_deriv using 1
    simp only [muIntegral_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsym_term : (∑ j : Fin n, ∑ k : Fin n,
        (reducedExpU G μ w N p v j x - 1) * matrixQ K S j k *
          (reducedExpU G μ w N p v k x * φ k x)) =
        ∑ j : Fin n, ∑ k : Fin n,
          reducedExpU G μ w N p v j x * φ j x * matrixQ K S j k *
            (reducedExpU G μ w N p v k x - 1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hK.isSymm_matrixQ.apply k j]
      ring
    have hsplit_jk : (∑ j : Fin n, ∑ k : Fin n,
        (reducedExpU G μ w N p v j x * φ j x * matrixQ K S j k *
            (reducedExpU G μ w N p v k x - 1) +
          (reducedExpU G μ w N p v j x - 1) * matrixQ K S j k *
            (reducedExpU G μ w N p v k x * φ k x))) =
        (∑ j : Fin n, ∑ k : Fin n, reducedExpU G μ w N p v j x * φ j x * matrixQ K S j k *
          (reducedExpU G μ w N p v k x - 1)) +
        ∑ j : Fin n, ∑ k : Fin n, (reducedExpU G μ w N p v j x - 1) * matrixQ K S j k *
          (reducedExpU G μ w N p v k x * φ k x) := by
      simp only [Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]
    rw [hsplit_jk, hsym_term, ← two_mul]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcancel : lam / 2 * (μ x * (2 * (reducedExpU G μ w N p v j x * φ j x *
        matrixQ K S j k * (reducedExpU G μ w N p v k x - 1)))) =
        μ x * (lam * (reducedExpU G μ w N p v j x * matrixQ K S j k *
          (reducedExpU G μ w N p v k x - 1)) * φ j x) := by ring
    exact hcancel.symm
  have h3 : HasDerivAt (fun s : ℝ ↦
      muIntegral μ (fun x ↦
        ∑ j : Fin n, (sourceVecB P S N j / graphVolume μ) * (v j x + s * φ j x)))
      (∑ j : Fin n, muIntegral μ (fun x ↦ (sourceVecB P S N j / graphVolume μ) * φ j x)) 0 := by
    have hlin : (fun s : ℝ ↦
        muIntegral μ (fun x ↦
          ∑ j : Fin n, (sourceVecB P S N j / graphVolume μ) * (v j x + s * φ j x))) =
        fun s : ℝ ↦
          muIntegral μ (fun x ↦ ∑ j : Fin n, (sourceVecB P S N j / graphVolume μ) * v j x) +
          s * ∑ j : Fin n, muIntegral μ (fun x ↦ (sourceVecB P S N j / graphVolume μ) * φ j x) := by
      ext s
      have hfn : (fun x ↦ ∑ j : Fin n, (sourceVecB P S N j / graphVolume μ) * (v j x + s * φ j x)) =
          fun x ↦ (∑ j : Fin n, (sourceVecB P S N j / graphVolume μ) * v j x) +
            s * ∑ j : Fin n, (sourceVecB P S N j / graphVolume μ) * φ j x := by
        ext x
        have h1 : ∀ j : Fin n, (sourceVecB P S N j / graphVolume μ) * (v j x + s * φ j x) =
            (sourceVecB P S N j / graphVolume μ) * v j x +
              s * ((sourceVecB P S N j / graphVolume μ) * φ j x) := fun j ↦ by ring
        simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hfn, muIntegral_fun_add, muIntegral_const_mul]
      congr 1
      rw [muIntegral_sum]
    rw [hlin]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (∑ j : Fin n, muIntegral μ (fun x ↦ (sourceVecB P S N j / graphVolume μ) * φ j x))).const_add
      (muIntegral μ (fun x ↦ ∑ j : Fin n, (sourceVecB P S N j / graphVolume μ) * v j x))
  dsimp [vortexEnergyI]
  convert (h1.add h2).add h3 using 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← muIntegral_fun_add, ← muIntegral_fun_add]
  congr 1; ext x; ring

/-- **Euler–Lagrange equivalence**: `v` solves the reduced system Eq. (3.5) if and only if
the directional derivative of $I$ vanishes along every direction $\boldsymbol{\varphi}$. -/
theorem isReducedCSHSolution_iff_forall_deriv_eq_zero {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ) (v : Fin n → V → ℝ) :
    IsReducedCSHSolution G μ w K N p lam v ↔
      ∀ φ : Fin n → V → ℝ,
        (∑ j : Fin n, muIntegral μ (fun x ↦
          (-(∑ k : Fin n, matrixA P S j k * muLaplacian G μ w (v k) x) +
            lam * ∑ k : Fin n,
              reducedExpU G μ w N p v j x * matrixQ K S j k *
                (reducedExpU G μ w N p v k x - 1) +
            sourceVecB P S N j / graphVolume μ) * φ j x)) = 0 := by
  constructor
  · intro hv φ
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h0 : (fun x ↦ (-(∑ k : Fin n, matrixA P S j k * muLaplacian G μ w (v k) x) +
        lam * ∑ k : Fin n,
          reducedExpU G μ w N p v j x * matrixQ K S j k *
            (reducedExpU G μ w N p v k x - 1) +
        sourceVecB P S N j / graphVolume μ) * φ j x) = 0 := by
      ext x; rw [hv.matrixA_laplacian hK j x]; simp
    rw [h0, muIntegral_zero]
  · intro hcrit i x
    classical
    have hA_row : ∀ j : Fin n,
        ∑ k : Fin n, matrixA P S j k * muLaplacian G μ w (v k) x =
          lam * ∑ k : Fin n,
            reducedExpU G μ w N p v j x * matrixQ K S j k *
              (reducedExpU G μ w N p v k x - 1) +
            sourceVecB P S N j / graphVolume μ := by
      intro j
      let φ : Fin n → V → ℝ := fun m y ↦ if m = j ∧ y = x then 1 else 0
      have h0 := hcrit φ
      rw [Finset.sum_eq_single j] at h0
      · rw [muIntegral_def, Finset.sum_eq_single x] at h0
        · simp only [φ, and_self, ↓reduceIte, mul_one] at h0
          have h1 := (mul_eq_zero.mp h0).resolve_left (hμ.ne' x)
          linarith
        · intro y _ hy
          simp [φ, hy]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      · intro m _ hm
        have hzero : (fun y ↦ (-(∑ k : Fin n, matrixA P S m k * muLaplacian G μ w (v k) y) +
            lam * ∑ k : Fin n,
              reducedExpU G μ w N p v m y * matrixQ K S m k *
                (reducedExpU G μ w N p v k y - 1) +
            sourceVecB P S N m / graphVolume μ) * φ m y) = 0 := by
          ext y; simp [φ, hm]
        rw [hzero, muIntegral_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hvec : (matrixA P S).mulVec (fun k ↦ muLaplacian G μ w (v k) x) =
        (matrixA P S).mulVec (fun k ↦
          lam * ((∑ j : Fin n, ∑ m : Fin n, tildeK K j m * tildeK K k j *
              reducedExpU G μ w N p v j x * reducedExpU G μ w N p v m x) -
            ∑ j : Fin n, tildeK K k j * reducedExpU G μ w N p v j x) +
          4 * Real.pi * (N k : ℝ) / graphVolume μ) := by
      ext j
      simp only [mulVec, dotProduct]
      rw [hA_row j, ← matrixA_mul_reducedRHS hK N (graphVolume μ) lam
        (fun m ↦ reducedExpU G μ w N p v m x) j]
    exact congrFun (Matrix.mulVec_injective_of_isUnit hK.posDef_matrixA.isUnit hvec) i

end EnergyFunctional

end arxiv_2203_08747

end Papers
