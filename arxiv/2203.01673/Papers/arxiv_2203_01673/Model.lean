module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charo I. del Genio, Sergio Faci-Lázaro,
   Jesús Gómez-Gardeñes, Stefano Boccaletti, "Mean-field nature of synchronization stability in
   networks with multiple interaction layers", arXiv:2203.01673 (v1),
   https://arxiv.org/abs/2203.01673. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.Combinatorics.SpectralGraph.WeightedLaplacian.AlgebraicConnectivity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Multilayer Diffusive-Coupling Dynamics and Master Stability Projection

Formalizes the multilayer network dynamical model, graph Laplacian construction, synchronized
trajectory invariance, variational linearization, eigenmode projection onto the reference layer's
Laplacian eigenvectors, and the Rössler oscillator benchmark dynamics of del Genio et al.
(`arXiv:2203.01673v1`).

## Main declarations

- `laplacianOfWeight`: Graph Laplacian $L_{i,i} = \sum_j W_{i,j}$, $L_{i,j} = -W_{i,j}$
  ($i \neq j$).
- `laplacianOfWeight_eq_weightedGraph_laplacian`: Agreement with
  `SimpleGraph.WeightedGraph.laplacian` for loopless symmetric nonnegative weights.
- `IsMultilayerTrajectory`: Diffusive-coupling multilayer ODE system (`\eqref{dynamics}`).
- `isMultilayerTrajectory_sync`: Invariance of the synchronized manifold
  $\mathbf{x}_i = \mathbf{s}$.
- `IsVariationalPerturbation` & `projected_variational_ode_eq`: Linearization around $\mathbf{s}$
  and projection onto orthonormal Laplacian eigenvectors of layer 0 (`\eqref{maineq}`).
- `rosslerField` & `fderiv_rosslerField_apply`: Rössler oscillator dynamics and exact Jacobian.

## Source correspondence

- `QIsynch.tex`, Results ("The model", lines 139–177, Eqs.
  `\eqref{dynamics}` and `\eqref{maineq}`) and Methods ("Layer dynamics", lines 524–540).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2203_01673

open Matrix Finset PaperLib

public section

/-- Graph Laplacian matrix $L$ associated to a weighted adjacency matrix $W$ on `Fin N`:
$L_{i,i} = \sum_{j \neq i} W_{i,j}$ on the diagonal (which equals $\sum_{j} W_{i,j}$ for loopless
networks $W_{i,i} = 0$) and $L_{i,j} = -W_{i,j}$ off the diagonal. -/
def laplacianOfWeight {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, W i k else -W i j

lemma laplacianOfWeight_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) :
    laplacianOfWeight W =
      Matrix.of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, W i k else -W i j := by
  rfl

@[simp]
lemma laplacianOfWeight_apply_diag {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    laplacianOfWeight W i i = ∑ k ∈ Finset.univ.erase i, W i k := by
  simp [laplacianOfWeight]

/-- For a loopless weighted adjacency matrix ($W_{i,i} = 0$), the diagonal entry equals the full
row sum $L_{i,i} = \sum_{j=1}^N W_{i,j}$ (`QIsynch.tex:156`). -/
theorem laplacianOfWeight_apply_diag_of_diag_zero {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hdiag : ∀ i : Fin N, W i i = 0) (i : Fin N) :
    laplacianOfWeight W i i = ∑ k : Fin N, W i k := by
  rw [laplacianOfWeight_apply_diag,
    ← Finset.add_sum_erase Finset.univ (fun k ↦ W i k) (Finset.mem_univ i), hdiag i, zero_add]

@[simp]
lemma laplacianOfWeight_apply_of_ne {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) {i j : Fin N}
    (hij : i ≠ j) : laplacianOfWeight W i j = -W i j := by
  simp [laplacianOfWeight, hij]

/-- Every row of `laplacianOfWeight W` sums to zero (`diffusive coupling`). -/
theorem laplacianOfWeight_row_sum {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    ∑ j : Fin N, laplacianOfWeight W i j = 0 := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ laplacianOfWeight W i j) (Finset.mem_univ i),
    laplacianOfWeight_apply_diag]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, laplacianOfWeight W i j =
        ∑ j ∈ Finset.univ.erase i, -W i j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    exact laplacianOfWeight_apply_of_ne W hij
  rw [hrest, Finset.sum_neg_distrib, add_neg_cancel]

/-- Constant vectors lie in the kernel of `laplacianOfWeight W`. -/
theorem laplacianOfWeight_mulVec_const {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) :
    laplacianOfWeight W *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hsum : (∑ j : Fin N, laplacianOfWeight W i j * c) =
      (∑ j : Fin N, laplacianOfWeight W i j) * c :=
    (Finset.sum_mul _ _ _).symm
  rw [hsum, laplacianOfWeight_row_sum, zero_mul]

/-- Symmetry of the weighted adjacency matrix implies symmetry of `laplacianOfWeight W`. -/
theorem laplacianOfWeight_isSymm {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm) :
    (laplacianOfWeight W).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, laplacianOfWeight, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, neg_inj]
    exact congrFun (congrFun hW i) j

/-- `laplacianOfWeight W` agrees unconditionally with `Matrix.outLaplacian W`. -/
theorem laplacianOfWeight_eq_outLaplacian {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) :
    laplacianOfWeight W = W.outLaplacian := by
  ext i j
  rw [Matrix.outLaplacian_apply, Matrix.outWeight_def]
  by_cases hij : i = j
  · subst hij
    simp only [laplacianOfWeight_apply_diag, ↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ W i k) (Finset.mem_univ i)]
    ring
  · simp [hij]

/-- For a `SimpleGraph.WeightedGraph` on `Fin N`, `laplacianOfWeight X.weightMatrix` agrees with
`X.laplacian`. -/
theorem laplacianOfWeight_eq_weightedGraph_laplacian {N : ℕ}
    (X : SimpleGraph.WeightedGraph (Fin N)) :
    laplacianOfWeight X.weightMatrix = X.laplacian := by
  rw [SimpleGraph.WeightedGraph.laplacian_def, laplacianOfWeight_eq_outLaplacian]

/-- Diffusive-coupling multilayer network ODE system (`\eqref{dynamics}`):
$\dot{\mathbf{x}}_i(t) = \mathbf{F}(\mathbf{x}_i(t)) - \sum_{\alpha} \sigma_\alpha \sum_j
L^{(\alpha)}_{i,j} \mathbf{H}_\alpha(\mathbf{x}_j(t))$. -/
def IsMultilayerTrajectory {N M m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (H : Fin M → (Fin m → ℝ) → (Fin m → ℝ))
    (σ : Fin M → ℝ) (W : Fin M → Matrix (Fin N) (Fin N) ℝ)
    (x : ℝ → Fin N → Fin m → ℝ) : Prop :=
  ∀ (t : ℝ) (i : Fin N),
    HasDerivAt (fun τ ↦ x τ i)
      (F (x t i) -
        ∑ α : Fin M, σ α • ∑ j : Fin N, laplacianOfWeight (W α) i j • H α (x t j)) t

lemma isMultilayerTrajectory_def {N M m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (H : Fin M → (Fin m → ℝ) → (Fin m → ℝ))
    (σ : Fin M → ℝ) (W : Fin M → Matrix (Fin N) (Fin N) ℝ)
    (x : ℝ → Fin N → Fin m → ℝ) :
    IsMultilayerTrajectory F H σ W x ↔
      ∀ (t : ℝ) (i : Fin N),
        HasDerivAt (fun τ ↦ x τ i)
          (F (x t i) -
            ∑ α : Fin M, σ α • ∑ j : Fin N, laplacianOfWeight (W α) i j • H α (x t j)) t := by
  rfl

/-- Any solution $\dot{\mathbf{s}}(t) = \mathbf{F}(\mathbf{s}(t))$ of the isolated node dynamics
yields a globally synchronized trajectory $\mathbf{x}_i(t) = \mathbf{s}(t)$ of the multilayer
system (`\eqref{dynamics}`), because diffusive coupling vanishes on uniform states. -/
theorem isMultilayerTrajectory_sync {N M m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (H : Fin M → (Fin m → ℝ) → (Fin m → ℝ))
    (σ : Fin M → ℝ) (W : Fin M → Matrix (Fin N) (Fin N) ℝ)
    (s : ℝ → Fin m → ℝ) (hs : ∀ t : ℝ, HasDerivAt s (F (s t)) t) :
    IsMultilayerTrajectory F H σ W (fun t _ ↦ s t) := by
  intro t i
  have hcouple :
      (∑ α : Fin M, σ α • ∑ j : Fin N, laplacianOfWeight (W α) i j • H α (s t)) = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hinner :
        (∑ j : Fin N, laplacianOfWeight (W α) i j • H α (s t)) =
          (∑ j : Fin N, laplacianOfWeight (W α) i j) • H α (s t) :=
      Finset.sum_smul.symm
    rw [hinner, laplacianOfWeight_row_sum, zero_smul, smul_zero]
  rw [hcouple, sub_zero]
  exact hs t

/-- Right-hand side vector field of the diffusive-coupling multilayer network ODE
(`\eqref{dynamics}`). -/
def multilayerVectorField {N M m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (H : Fin M → (Fin m → ℝ) → (Fin m → ℝ))
    (σ : Fin M → ℝ) (W : Fin M → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Fin m → ℝ) (i : Fin N) : Fin m → ℝ :=
  F (x i) - ∑ α : Fin M, σ α • ∑ j : Fin N, laplacianOfWeight (W α) i j • H α (x j)

lemma multilayerVectorField_def {N M m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (H : Fin M → (Fin m → ℝ) → (Fin m → ℝ))
    (σ : Fin M → ℝ) (W : Fin M → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Fin m → ℝ) (i : Fin N) :
    multilayerVectorField F H σ W x i =
      F (x i) - ∑ α : Fin M, σ α • ∑ j : Fin N, laplacianOfWeight (W α) i j • H α (x j) := by
  rfl

/-- Exact Fréchet derivative of the $i$-th node component of the multilayer vector field
`\eqref{dynamics}` at a state `x`, yielding the variational operator of
`IsVariationalPerturbation` when evaluated along `x i = s(t)` (`QIsynch.tex:159-160`). -/
theorem hasFDerivAt_multilayerVectorField {N M m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (H : Fin M → (Fin m → ℝ) → (Fin m → ℝ))
    (σ : Fin M → ℝ) (W : Fin M → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Fin m → ℝ)
    (hF : ∀ i : Fin N, DifferentiableAt ℝ F (x i))
    (hH : ∀ (α : Fin M) (j : Fin N), DifferentiableAt ℝ (H α) (x j))
    (i : Fin N) :
    HasFDerivAt (fun y : Fin N → Fin m → ℝ ↦ multilayerVectorField F H σ W y i)
      ((fderiv ℝ F (x i)).comp (ContinuousLinearMap.proj i) -
        ∑ α : Fin M, σ α • ∑ j : Fin N, laplacianOfWeight (W α) i j •
          (fderiv ℝ (H α) (x j)).comp (ContinuousLinearMap.proj j)) x := by
  have hFi : HasFDerivAt (fun y : Fin N → Fin m → ℝ ↦ F (y i))
      ((fderiv ℝ F (x i)).comp (ContinuousLinearMap.proj i)) x :=
    (hF i).hasFDerivAt.comp x (hasFDerivAt_apply i x)
  have hHi :
      HasFDerivAt
        (fun y : Fin N → Fin m → ℝ ↦
          ∑ α : Fin M, σ α • ∑ j : Fin N, laplacianOfWeight (W α) i j • H α (y j))
        (∑ α : Fin M, σ α • ∑ j : Fin N, laplacianOfWeight (W α) i j •
          (fderiv ℝ (H α) (x j)).comp (ContinuousLinearMap.proj j)) x := by
    refine HasFDerivAt.fun_sum fun α _ ↦ ?_
    refine HasFDerivAt.const_smul ?_ (σ α)
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    refine HasFDerivAt.const_smul ?_ (laplacianOfWeight (W α) i j)
    exact (hH α j).hasFDerivAt.comp x (hasFDerivAt_apply j x)
  exact hFi.sub hHi

/-- Linearized variational ODE along a synchronized trajectory $\mathbf{s}(t)$:
$\dot{\delta\mathbf{x}}_i(t) = J\mathbf{F}(\mathbf{s}(t))(\delta\mathbf{x}_i(t)) -
\sum_{\alpha} \sigma_\alpha \sum_j L^{(\alpha)}_{i,j}
J\mathbf{H}_\alpha(\mathbf{s}(t))(\delta\mathbf{x}_j(t))$. -/
@[expose] def IsVariationalPerturbation {N M m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (H : Fin M → (Fin m → ℝ) → (Fin m → ℝ))
    (σ : Fin M → ℝ) (W : Fin M → Matrix (Fin N) (Fin N) ℝ)
    (s : ℝ → Fin m → ℝ) (δx : ℝ → Fin N → Fin m → ℝ) : Prop :=
  ∀ (t : ℝ) (i : Fin N),
    HasDerivAt (fun τ ↦ δx τ i)
      (fderiv ℝ F (s t) (δx t i) -
        ∑ α : Fin M, σ α •
          ∑ j : Fin N, laplacianOfWeight (W α) i j • fderiv ℝ (H α) (s t) (δx t j)) t

/-- Orthogonal eigenvector matrix $V$ and eigenvalues $\lambda$ of a symmetric Laplacian $L$,
with $\lambda_0 = 0$ and normalized uniform synchronization eigenvector
$V_{i,0} = N^{-1/2}$. -/
@[expose] def IsLaplacianEigenbasis {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ) : Prop :=
  V ∈ Matrix.orthogonalGroup (Fin N) ℝ ∧
    (∀ i r : Fin N, ∑ j : Fin N, L i j * V j r = lam r * V i r) ∧
    (∀ hN : 0 < N, lam ⟨0, hN⟩ = 0) ∧
    (∀ (hN : 0 < N) (i : Fin N), V i ⟨0, hN⟩ = 1 / Real.sqrt N)

/-- Projection $\boldsymbol{\eta}_j = \sum_{i} V^{(0)}_{i,j} \delta\mathbf{x}_i$ of the global
synchronization error onto the $j$-th Laplacian eigenvector of the reference layer `0`. -/
@[expose] def projectedMode {N m : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℝ)
    (δx : Fin N → Fin m → ℝ) (j : Fin N) : Fin m → ℝ :=
  ∑ i : Fin N, V₀ i j • δx i

lemma projectedMode_def {N m : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℝ)
    (δx : Fin N → Fin m → ℝ) (j : Fin N) :
    projectedMode V₀ δx j = ∑ i : Fin N, V₀ i j • δx i :=
  rfl

/-- Inverse eigenmode expansion $\delta\mathbf{x}_i = \sum_j V^{(0)}_{i,j} \boldsymbol{\eta}_j$
for an orthogonal eigenvector matrix $V^{(0)}$. -/
theorem reconstruct_from_projectedMode {N m : ℕ} {V₀ : Matrix (Fin N) (Fin N) ℝ}
    (hV₀ : V₀ ∈ Matrix.orthogonalGroup (Fin N) ℝ) (δx : Fin N → Fin m → ℝ) (i : Fin N) :
    ∑ j : Fin N, V₀ i j • projectedMode V₀ δx j = δx i := by
  rw [Matrix.mem_orthogonalGroup_iff] at hV₀
  simp only [projectedMode, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hinner : ∀ l : Fin N, (∑ j : Fin N, (V₀ i j * V₀ l j) • δx l) =
      (∑ j : Fin N, V₀ i j * V₀ l j) • δx l := fun _ ↦ Finset.sum_smul.symm
  simp_rw [hinner]
  have hentry : ∀ l : Fin N,
      (∑ j : Fin N, V₀ i j * V₀ l j) = (1 : Matrix (Fin N) (Fin N) ℝ) i l := by
    intro l
    have h := congrFun (congrFun hV₀ i) l
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using h
  simp_rw [hentry, Matrix.one_apply, ite_smul, one_smul, zero_smul]
  simp

private lemma laplacian_ortho_decomp {N : ℕ} {L V : Matrix (Fin N) (Fin N) ℝ} {lam : Fin N → ℝ}
    (hV : IsLaplacianEigenbasis L V lam) (i l : Fin N) :
    L i l = ∑ r : Fin N, lam r * V i r * V l r := by
  rcases hV with ⟨horth, heig, _, _⟩
  rw [Matrix.mem_orthogonalGroup_iff] at horth
  calc
    L i l = ∑ j : Fin N, L i j * (1 : Matrix (Fin N) (Fin N) ℝ) j l := by
      simp [Matrix.one_apply]
    _ = ∑ j : Fin N, L i j * (∑ r : Fin N, V j r * V l r) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h := congrFun (congrFun horth j) l
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrArg (L i j * ·) h.symm
    _ = ∑ j : Fin N, ∑ r : Fin N, L i j * V j r * V l r := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ∑ r : Fin N, ∑ j : Fin N, L i j * V j r * V l r := Finset.sum_comm
    _ = ∑ r : Fin N, lam r * V i r * V l r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h := congrArg (· * V l r) (heig i r)
      simpa [Finset.sum_mul] using h

private lemma overlap_col_zero_eq_zero {N : ℕ} {Lα L₀ Vα V₀ : Matrix (Fin N) (Fin N) ℝ}
    {lamα lam₀ : Fin N → ℝ} (hN : 0 < N)
    (hVα : IsLaplacianEigenbasis Lα Vα lamα) (hV₀ : IsLaplacianEigenbasis L₀ V₀ lam₀)
    {r : Fin N} (hr : r ≠ ⟨0, hN⟩) :
    (Vαᵀ * V₀) r ⟨0, hN⟩ = 0 := by
  have horthα : Vα ∈ Matrix.orthogonalGroup (Fin N) ℝ := hVα.1
  rw [Matrix.mem_orthogonalGroup_iff'] at horthα
  have hcol : ∀ i : Fin N, V₀ i ⟨0, hN⟩ = Vα i ⟨0, hN⟩ := fun i ↦ by
    rw [hV₀.2.2.2 hN i, hVα.2.2.2 hN i]
  have h := congrFun (congrFun horthα r) ⟨0, hN⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hr, ↓reduceIte] at h
  simpa [Matrix.mul_apply, Matrix.transpose_apply, hcol] using h

private lemma layer_coupling_projected_mode {N m : ℕ} (hN : 0 < N)
    {Lα L₀ Vα V₀ : Matrix (Fin N) (Fin N) ℝ} {lamα lam₀ : Fin N → ℝ}
    (hVα : IsLaplacianEigenbasis Lα Vα lamα) (hV₀ : IsLaplacianEigenbasis L₀ V₀ lam₀)
    (A : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (δx : Fin N → Fin m → ℝ) (j : Fin N) :
    ∑ i : Fin N, V₀ i j • ∑ l : Fin N, Lα i l • A (δx l) =
      ∑ k : Fin N, ∑ r : Fin N,
        (if k ≠ ⟨0, hN⟩ ∧ r ≠ ⟨0, hN⟩ then
          (lamα r * (Vαᵀ * V₀) r k * (Vαᵀ * V₀) r j) • A (projectedMode V₀ δx k)
        else 0) := by
  have h0 : lamα ⟨0, hN⟩ = 0 := hVα.2.2.1 hN
  have hL : ∀ i l, Lα i l = ∑ r : Fin N, lamα r * Vα i r * Vα l r :=
    laplacian_ortho_decomp hVα
  have hrec : ∀ l, δx l = ∑ k : Fin N, V₀ l k • projectedMode V₀ δx k :=
    fun l ↦ (reconstruct_from_projectedMode hV₀.1 δx l).symm
  have hstep1 :
      (∑ i : Fin N, V₀ i j • ∑ l : Fin N, Lα i l • A (δx l)) =
        ∑ k : Fin N, ∑ r : Fin N,
          (lamα r * (Vαᵀ * V₀) r k * (Vαᵀ * V₀) r j) • A (projectedMode V₀ δx k) := by
    have hterm :
        ∀ i l : Fin N,
          V₀ i j • (Lα i l • A (δx l)) =
            ∑ k : Fin N, ∑ r : Fin N,
              (lamα r * (Vα l r * V₀ l k) * (Vα i r * V₀ i j)) • A (projectedMode V₀ δx k) := by
      intro i l
      conv_lhs => rw [hrec l, map_sum]
      simp_rw [map_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hL i l, Finset.sum_smul]
      simp_rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [smul_smul, smul_smul]
      congr 1
      ring
    simp_rw [Finset.smul_sum, hterm]
    have hswap1 :
        (∑ i : Fin N, ∑ l : Fin N, ∑ k : Fin N, ∑ r : Fin N,
          (lamα r * (Vα l r * V₀ l k) * (Vα i r * V₀ i j)) • A (projectedMode V₀ δx k)) =
        ∑ k : Fin N, ∑ r : Fin N, ∑ l : Fin N, ∑ i : Fin N,
          (lamα r * (Vα l r * V₀ l k) * (Vα i r * V₀ i j)) • A (projectedMode V₀ δx k) := by
      calc
        (∑ i : Fin N, ∑ l : Fin N, ∑ k : Fin N, ∑ r : Fin N,
          (lamα r * (Vα l r * V₀ l k) * (Vα i r * V₀ i j)) • A (projectedMode V₀ δx k))
          = ∑ l : Fin N, ∑ i : Fin N, ∑ k : Fin N, ∑ r : Fin N,
              (lamα r * (Vα l r * V₀ l k) * (Vα i r * V₀ i j)) • A (projectedMode V₀ δx k) :=
            Finset.sum_comm
        _ = ∑ l : Fin N, ∑ k : Fin N, ∑ i : Fin N, ∑ r : Fin N,
              (lamα r * (Vα l r * V₀ l k) * (Vα i r * V₀ i j)) • A (projectedMode V₀ δx k) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k : Fin N, ∑ l : Fin N, ∑ i : Fin N, ∑ r : Fin N,
              (lamα r * (Vα l r * V₀ l k) * (Vα i r * V₀ i j)) • A (projectedMode V₀ δx k) :=
            Finset.sum_comm
        _ = ∑ k : Fin N, ∑ l : Fin N, ∑ r : Fin N, ∑ i : Fin N,
              (lamα r * (Vα l r * V₀ l k) * (Vα i r * V₀ i j)) • A (projectedMode V₀ δx k) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k : Fin N, ∑ r : Fin N, ∑ l : Fin N, ∑ i : Fin N,
              (lamα r * (Vα l r * V₀ l k) * (Vα i r * V₀ i j)) • A (projectedMode V₀ δx k) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap1]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    calc
      (∑ l : Fin N, ∑ i : Fin N, lamα r * (Vα l r * V₀ l k) * (Vα i r * V₀ i j))
        = ∑ l : Fin N, lamα r * (Vα l r * V₀ l k) * ∑ i : Fin N, Vα i r * V₀ i j := by
          refine Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
      _ = lamα r * (∑ l : Fin N, Vα l r * V₀ l k) * ∑ i : Fin N, Vα i r * V₀ i j := by
          have hl : (∑ l : Fin N, lamα r * (Vα l r * V₀ l k)) =
              lamα r * ∑ l : Fin N, Vα l r * V₀ l k := (Finset.mul_sum _ _ _).symm
          rw [← Finset.sum_mul, hl]
  rw [hstep1]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hk : k = ⟨0, hN⟩
  · subst hk
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    by_cases hr : r = ⟨0, hN⟩
    · subst hr
      simp [h0]
    · simp [overlap_col_zero_eq_zero hN hVα hV₀ hr]
  · by_cases hr : r = ⟨0, hN⟩
    · subst hr
      simp [hk, h0]
    · simp [hk, hr]

private lemma ref_layer_coupling_projected_mode {N m : ℕ}
    {L₀ V₀ : Matrix (Fin N) (Fin N) ℝ} {lam₀ : Fin N → ℝ}
    (hV₀ : IsLaplacianEigenbasis L₀ V₀ lam₀)
    (A : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (δx : Fin N → Fin m → ℝ) (j : Fin N) :
    ∑ i : Fin N, V₀ i j • ∑ l : Fin N, L₀ i l • A (δx l) =
      lam₀ j • A (projectedMode V₀ δx j) := by
  have horth : V₀ ∈ Matrix.orthogonalGroup (Fin N) ℝ := hV₀.1
  rw [Matrix.mem_orthogonalGroup_iff'] at horth
  have hL : ∀ i l, L₀ i l = ∑ r : Fin N, lam₀ r * V₀ i r * V₀ l r :=
    laplacian_ortho_decomp hV₀
  have hident : ∀ a b : Fin N, (∑ i : Fin N, V₀ i a * V₀ i b) =
      (1 : Matrix (Fin N) (Fin N) ℝ) a b := fun a b ↦ by
    have h := congrFun (congrFun horth a) b
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using h
  calc
    ∑ i : Fin N, V₀ i j • ∑ l : Fin N, L₀ i l • A (δx l)
      = ∑ i : Fin N, ∑ l : Fin N, V₀ i j • (L₀ i l • A (δx l)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.smul_sum
    _ = ∑ l : Fin N, ∑ i : Fin N, (V₀ i j * L₀ i l) • A (δx l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
    _ = ∑ l : Fin N, (∑ i : Fin N, V₀ i j * L₀ i l) • A (δx l) := by
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_smul.symm
    _ = ∑ l : Fin N, (lam₀ j * V₀ l j) • A (δx l) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        congr 1
        simp_rw [hL]
        calc
          ∑ i : Fin N, V₀ i j * ∑ r : Fin N, lam₀ r * V₀ i r * V₀ l r
            = ∑ i : Fin N, ∑ r : Fin N, (V₀ i j * V₀ i r) * (lam₀ r * V₀ l r) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
          _ = ∑ r : Fin N, (∑ i : Fin N, V₀ i j * V₀ i r) * (lam₀ r * V₀ l r) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
          _ = lam₀ j * V₀ l j := by
              simp [hident, Matrix.one_apply]
    _ = lam₀ j • A (projectedMode V₀ δx j) := by
        simp_rw [← smul_smul, ← Finset.smul_sum, ← map_smul, ← map_sum]
        rw [map_smul, projectedMode_def]

/-- Master Stability Equation (`\eqref{maineq}`) obtained by linearizing the multilayer
dynamics around a synchronized trajectory $\mathbf{s}(t)$ and projecting onto the orthonormal
Laplacian eigenvectors $V^{(0)}$ of the reference layer `0`. -/
theorem projected_variational_ode_eq {N M m : ℕ} (hN : 0 < N)
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (H : Fin (M + 1) → (Fin m → ℝ) → (Fin m → ℝ))
    (σ : Fin (M + 1) → ℝ) (W : Fin (M + 1) → Matrix (Fin N) (Fin N) ℝ)
    (V : Fin (M + 1) → Matrix (Fin N) (Fin N) ℝ) (lam : Fin (M + 1) → Fin N → ℝ)
    (hV : ∀ α : Fin (M + 1), IsLaplacianEigenbasis (laplacianOfWeight (W α)) (V α) (lam α))
    (s : ℝ → Fin m → ℝ) (δx : ℝ → Fin N → Fin m → ℝ)
    (hvar : IsVariationalPerturbation F H σ W s δx)
    (j : Fin N) (t : ℝ) :
    HasDerivAt (fun τ ↦ projectedMode (V 0) (δx τ) j)
      ((fderiv ℝ F (s t) - (σ 0 * lam 0 j) • fderiv ℝ (H 0) (s t))
          (projectedMode (V 0) (δx t) j) -
        ∑ α : Fin M, σ α.succ • ∑ k : Fin N, ∑ r : Fin N,
          if k ≠ ⟨0, hN⟩ ∧ r ≠ ⟨0, hN⟩ then
            (lam α.succ r * ((V α.succ)ᵀ * V 0) r k * ((V α.succ)ᵀ * V 0) r j) •
              fderiv ℝ (H α.succ) (s t) (projectedMode (V 0) (δx t) k)
          else 0) t := by
  have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin N, V 0 i j • δx τ i)
      (∑ i : Fin N, V 0 i j •
        (fderiv ℝ F (s t) (δx t i) -
          ∑ α : Fin (M + 1), σ α •
            ∑ l : Fin N, laplacianOfWeight (W α) i l • fderiv ℝ (H α) (s t) (δx t l))) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact (hvar t i).const_smul (V 0 i j)
  have hderiv :
      (∑ i : Fin N, V 0 i j •
        (fderiv ℝ F (s t) (δx t i) -
          ∑ α : Fin (M + 1), σ α •
            ∑ l : Fin N, laplacianOfWeight (W α) i l • fderiv ℝ (H α) (s t) (δx t l))) =
      ((fderiv ℝ F (s t) - (σ 0 * lam 0 j) • fderiv ℝ (H 0) (s t))
          (projectedMode (V 0) (δx t) j) -
        ∑ α : Fin M, σ α.succ • ∑ k : Fin N, ∑ r : Fin N,
          if k ≠ ⟨0, hN⟩ ∧ r ≠ ⟨0, hN⟩ then
            (lam α.succ r * ((V α.succ)ᵀ * V 0) r k * ((V α.succ)ᵀ * V 0) r j) •
              fderiv ℝ (H α.succ) (s t) (projectedMode (V 0) (δx t) k)
          else 0) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib]
    have hF : (∑ i : Fin N, V 0 i j • fderiv ℝ F (s t) (δx t i)) =
        fderiv ℝ F (s t) (projectedMode (V 0) (δx t) j) := by
      simp_rw [← map_smul, ← map_sum]
      rfl
    rw [hF]
    have hsplit :
        (∑ i : Fin N, V 0 i j •
          ∑ α : Fin (M + 1), σ α •
            ∑ l : Fin N, laplacianOfWeight (W α) i l • fderiv ℝ (H α) (s t) (δx t l)) =
        (σ 0 * lam 0 j) • fderiv ℝ (H 0) (s t) (projectedMode (V 0) (δx t) j) +
          ∑ α : Fin M, σ α.succ • ∑ k : Fin N, ∑ r : Fin N,
            if k ≠ ⟨0, hN⟩ ∧ r ≠ ⟨0, hN⟩ then
              (lam α.succ r * ((V α.succ)ᵀ * V 0) r k * ((V α.succ)ᵀ * V 0) r j) •
                fderiv ℝ (H α.succ) (s t) (projectedMode (V 0) (δx t) k)
            else 0 := by
      calc
        (∑ i : Fin N, V 0 i j •
          ∑ α : Fin (M + 1), σ α •
            ∑ l : Fin N, laplacianOfWeight (W α) i l • fderiv ℝ (H α) (s t) (δx t l))
          = ∑ i : Fin N, ∑ α : Fin (M + 1), σ α • (V 0 i j •
              ∑ l : Fin N, laplacianOfWeight (W α) i l • fderiv ℝ (H α) (s t) (δx t l)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun α _ ↦ smul_comm _ _ _
        _ = ∑ α : Fin (M + 1), σ α • ∑ i : Fin N, V 0 i j •
              ∑ l : Fin N, laplacianOfWeight (W α) i l • fderiv ℝ (H α) (s t) (δx t l) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun α _ ↦ Finset.smul_sum.symm
        _ = (σ 0 * lam 0 j) • fderiv ℝ (H 0) (s t) (projectedMode (V 0) (δx t) j) +
              ∑ α : Fin M, σ α.succ • ∑ k : Fin N, ∑ r : Fin N,
                if k ≠ ⟨0, hN⟩ ∧ r ≠ ⟨0, hN⟩ then
                  (lam α.succ r * ((V α.succ)ᵀ * V 0) r k * ((V α.succ)ᵀ * V 0) r j) •
                    fderiv ℝ (H α.succ) (s t) (projectedMode (V 0) (δx t) k)
                else 0 := by
              rw [Fin.sum_univ_succ]
              congr 1
              · rw [ref_layer_coupling_projected_mode (hV 0), smul_smul]
              · refine Finset.sum_congr rfl fun α _ ↦ ?_
                rw [layer_coupling_projected_mode hN (hV α.succ) (hV 0)]
    rw [hsplit]
    simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply]
    abel
  exact hderiv ▸ hsum

/-- Longitudinal mode (`j = ⟨0, hN⟩`) decoupling (`QIsynch.tex:163-170`, `185-188`): for
symmetric layer adjacency matrices $W^{(\alpha)}$, the projection of the variational perturbation
onto the uniform synchronization eigenvector $V^{(0)}_{i,0} = N^{-1/2}$ evolves solely according
to the isolated node Jacobian
$\dot{\boldsymbol{\eta}}_0(t) = J\mathbf{F}(\mathbf{s}(t))(\boldsymbol{\eta}_0(t))$. -/
theorem projected_variational_ode_zero_eq {N M m : ℕ} (hN : 0 < N)
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (H : Fin M → (Fin m → ℝ) → (Fin m → ℝ))
    (σ : Fin M → ℝ) (W : Fin M → Matrix (Fin N) (Fin N) ℝ)
    (hW : ∀ α : Fin M, (W α).IsSymm)
    (V₀ : Matrix (Fin N) (Fin N) ℝ)
    (hcol₀ : ∀ i : Fin N, V₀ i ⟨0, hN⟩ = 1 / Real.sqrt N)
    (s : ℝ → Fin m → ℝ) (δx : ℝ → Fin N → Fin m → ℝ)
    (hvar : IsVariationalPerturbation F H σ W s δx) (t : ℝ) :
    HasDerivAt (fun τ ↦ projectedMode V₀ (δx τ) ⟨0, hN⟩)
      (fderiv ℝ F (s t) (projectedMode V₀ (δx t) ⟨0, hN⟩)) t := by
  have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin N, V₀ i ⟨0, hN⟩ • δx τ i)
      (∑ i : Fin N, V₀ i ⟨0, hN⟩ •
        (fderiv ℝ F (s t) (δx t i) -
          ∑ α : Fin M, σ α •
            ∑ l : Fin N, laplacianOfWeight (W α) i l • fderiv ℝ (H α) (s t) (δx t l))) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact (hvar t i).const_smul (V₀ i ⟨0, hN⟩)
  have hderiv :
      (∑ i : Fin N, V₀ i ⟨0, hN⟩ •
        (fderiv ℝ F (s t) (δx t i) -
          ∑ α : Fin M, σ α •
            ∑ l : Fin N, laplacianOfWeight (W α) i l • fderiv ℝ (H α) (s t) (δx t l))) =
      fderiv ℝ F (s t) (projectedMode V₀ (δx t) ⟨0, hN⟩) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib]
    have hF : (∑ i : Fin N, V₀ i ⟨0, hN⟩ • fderiv ℝ F (s t) (δx t i)) =
        fderiv ℝ F (s t) (projectedMode V₀ (δx t) ⟨0, hN⟩) := by
      simp_rw [← map_smul, ← map_sum]
      rfl
    have hcouple :
        (∑ i : Fin N, V₀ i ⟨0, hN⟩ •
          ∑ α : Fin M, σ α •
            ∑ l : Fin N, laplacianOfWeight (W α) i l • fderiv ℝ (H α) (s t) (δx t l)) = 0 := by
      simp_rw [hcol₀, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp_rw [smul_comm (1 / Real.sqrt N) (σ α), ← Finset.smul_sum, smul_smul]
      have hcol_sum : ∑ i : Fin N, laplacianOfWeight (W α) i l = 0 := by
        have hsym : (laplacianOfWeight (W α)).IsSymm := laplacianOfWeight_isSymm (hW α)
        calc
          ∑ i : Fin N, laplacianOfWeight (W α) i l
            = ∑ i : Fin N, laplacianOfWeight (W α) l i := by
                refine Finset.sum_congr rfl fun i _ ↦ (congrFun (congrFun hsym i) l).symm
          _ = 0 := laplacianOfWeight_row_sum (W α) l
      rw [← Finset.sum_smul, hcol_sum, zero_smul, smul_zero]
    rw [hF, hcouple, sub_zero]
  exact hderiv ▸ hsum

/-- Rössler oscillator vector field $\mathbf{F}(x_1, x_2, x_3) =
(-x_2 - x_3,\; x_1 + a x_2,\; b + (x_1 - c) x_3)$ (`Methods: Layer dynamics`). -/
@[expose] def rosslerField (a b c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-x 1 - x 2, x 0 + a * x 1, b + (x 0 - c) * x 2]

lemma rosslerField_def (a b c : ℝ) (x : Fin 3 → ℝ) :
    rosslerField a b c x = ![-x 1 - x 2, x 0 + a * x 1, b + (x 0 - c) * x 2] :=
  rfl

@[simp]
lemma rosslerField_apply_zero (a b c : ℝ) (x : Fin 3 → ℝ) :
    rosslerField a b c x 0 = -x 1 - x 2 :=
  rfl

@[simp]
lemma rosslerField_apply_one (a b c : ℝ) (x : Fin 3 → ℝ) :
    rosslerField a b c x 1 = x 0 + a * x 1 :=
  rfl

@[simp]
lemma rosslerField_apply_two (a b c : ℝ) (x : Fin 3 → ℝ) :
    rosslerField a b c x 2 = b + (x 0 - c) * x 2 :=
  rfl

/-- Exact Jacobian matrix $J\mathbf{F}(x_1, x_2, x_3)$ of the Rössler oscillator vector field. -/
@[expose] def rosslerJacobianMatrix (a c : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -1
    | 0, 2 => -1
    | 1, 0 => 1
    | 1, 1 => a
    | 1, 2 => 0
    | 2, 0 => x 2
    | 2, 1 => 0
    | 2, 2 => x 0 - c

/-- Exact Fréchet derivative of `rosslerField a b c` at `x`. -/
theorem hasFDerivAt_rosslerField (a b c : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (rosslerField a b c)
      (Matrix.toLin' (rosslerJacobianMatrix a c x)).toContinuousLinearMap x := by
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ -y 1 - y 2)
      (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3) -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)) x :=
    (hasFDerivAt_apply (1 : Fin 3) x).neg.sub (hasFDerivAt_apply (2 : Fin 3) x)
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0 + a * y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3) +
        a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)) x :=
    (hasFDerivAt_apply (0 : Fin 3) x).add ((hasFDerivAt_apply (1 : Fin 3) x).const_mul a)
  have h2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ b + (y 0 - c) * y 2)
      (x 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3) +
        (x 0 - c) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)) x := by
    have ha : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0 - c)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)) x :=
      (hasFDerivAt_apply (0 : Fin 3) x).sub_const c
    have hb : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)) x :=
      hasFDerivAt_apply (2 : Fin 3) x
    convert ((ha.mul hb).const_add b) using 1
    rw [add_comm]
  have hpi :
      HasFDerivAt (fun (y : Fin 3 → ℝ) (i : Fin 3) ↦ rosslerField a b c y i)
        (ContinuousLinearMap.pi fun i : Fin 3 ↦
          match i with
          | 0 =>
              -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3) -
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)
          | 1 =>
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3) +
                a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)
          | 2 =>
              x 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3) +
                (x 0 - c) •
                  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  convert hpi using 1
  ext v i
  fin_cases i
  · simp [rosslerJacobianMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · simp [rosslerJacobianMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [rosslerJacobianMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Evaluation of `fderiv ℝ (rosslerField a b c) x` on a tangent vector `v`. -/
theorem fderiv_rosslerField_apply (a b c : ℝ) (x v : Fin 3 → ℝ) :
    fderiv ℝ (rosslerField a b c) x v =
      ![-v 1 - v 2, v 0 + a * v 1, x 2 * v 0 + (x 0 - c) * v 2] := by
  rw [(hasFDerivAt_rosslerField a b c x).fderiv]
  ext i
  fin_cases i <;>
    simp [rosslerJacobianMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

/-- Layer-1 coupling function $\mathbf{H}_1(x_1, x_2, x_3) = (0, x_2, 0)$ (`Methods`). -/
@[expose] def rosslerCoupling₁ (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, x 1, 0]

/-- Layer-2 coupling function $\mathbf{H}_2(x_1, x_2, x_3) = (x_1, 0, 0)$ (`Methods`). -/
@[expose] def rosslerCoupling₂ (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0, 0, 0]

/-- Exact Fréchet derivative of `rosslerCoupling₁`. -/
theorem fderiv_rosslerCoupling₁_apply (x v : Fin 3 → ℝ) :
    fderiv ℝ rosslerCoupling₁ x v = ![0, v 1, 0] := by
  have h : HasFDerivAt (fun (y : Fin 3 → ℝ) (i : Fin 3) ↦ rosslerCoupling₁ y i)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        match i with
        | 0 => 0
        | 1 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)
        | 2 => 0) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hasFDerivAt_const (0 : ℝ) x
    · exact hasFDerivAt_apply (1 : Fin 3) x
    · exact hasFDerivAt_const (0 : ℝ) x
  rw [h.fderiv]
  ext i
  fin_cases i <;> rfl

/-- Exact Fréchet derivative of `rosslerCoupling₂`. -/
theorem fderiv_rosslerCoupling₂_apply (x v : Fin 3 → ℝ) :
    fderiv ℝ rosslerCoupling₂ x v = ![v 0, 0, 0] := by
  have h : HasFDerivAt (fun (y : Fin 3 → ℝ) (i : Fin 3) ↦ rosslerCoupling₂ y i)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        match i with
        | 0 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)
        | 1 => 0
        | 2 => 0) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hasFDerivAt_apply (0 : Fin 3) x
    · exact hasFDerivAt_const (0 : ℝ) x
    · exact hasFDerivAt_const (0 : ℝ) x
  rw [h.fderiv]
  ext i
  fin_cases i <;> rfl

end

end Papers.arxiv_2203_01673
