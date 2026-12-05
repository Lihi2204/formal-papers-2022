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

public import Papers.arxiv_2206_09049.BlockCollinear
public import Papers.arxiv_2206_09049.FastSinkhorn1D

/-!
# 2D Fast Sinkhorn II Algorithm and $O(MN)$ Cost Computation

This module formalizes Section 5.2 of Liao et al. (`arXiv:2206.09049`) in Lean with standard
axioms: the 2D uniform-grid $\ell^1$ cost matrix and Gibbs kernel on an $M \times N$ grid,
membership of the 2D kernel in `blockColtUnitSet N M`, the $O(MN)$ 2D FS-2 algorithm
(`\label{alg:FS-22d}`) and its exact equivalence with 2D IPOT at every iteration, $O(MN)$
computation of the 2D Wasserstein-1 transport cost $\langle C, \Gamma \rangle$, and joint
non-vacuity witnesses.

## Main declarations

* `Papers.«arxiv-2206.09049».grid2DCost`: pairwise $\ell^1$ ground cost on an $M \times N$
  uniform grid (`Fin M × Fin N`) with vertical spacing `h₁` (within columns) and horizontal spacing
  `h₂` (between columns), satisfying `grid2DCost N M h₁ h₂ (i, p) (j, q) = h₁|p - q| + h₂|i - j|`
  for `0 ≤ h₁, h₂`.
* `Papers.«arxiv-2206.09049».grid2DKernel`: 2D Gibbs kernel
  $K_{(i,p),(j,q)} = e^{-h_1 |p - q| / \delta} e^{-h_2 |i - j| / \delta}$, together with
  `grid2DKernel_eq_blockColt` and `grid2DKernel_mem_blockColtUnitSet`.
* `Papers.«arxiv-2206.09049».FS2State2D`, `fs2StateMatrix2D`, `fs2TransposeMatrix2D`,
  `fs2Init2D`, `fs2InnerStep2D`, `fs2OuterStep2D`, `fs2Run2D`: the 2D FS-2 state and $O(MN)$
  iterations using `bcmv` for both $Q^\top \phi$ and $Q \psi$, keeping separate superdiagonal and
  ratio parameters for $\Gamma$ and $\Gamma^\top$.
* `Papers.«arxiv-2206.09049».fs2Run2D_eq_ipotRun`: exact equivalence at every outer iteration `t`
  between `fs2Run2D` and `ipotRun u v (grid2DKernel N M h₁ h₂ δ) L t` in `φ`, `ψ`, `Γ`, and `Γᵀ`.
* `Papers.«arxiv-2206.09049».blockColtCostInner`, `blockColtCostInner_eq`, `fs2Cost2D`,
  `fs2Cost2D_eq_ipotRun`: exact $O(MN)$ 2D Wasserstein-1 cost formula decomposing
  `⟪grid2DCost N M h₁ h₂, blockColt γ γ' r r' rL rU⟫_ℝ` into the $O(MN)$ vertical 1D block CoLT
  costs plus the $O(MN)$ horizontal block-distance recursion.
* `Papers.«arxiv-2206.09049».exists_fs2_2D_witness`: nontrivial $2 \times 3$ grid (`N = 2, M = 3`)
  non-vacuity witness with asymmetric probability distributions and distinct grid spacings
  `h₁ = 1 / 2`, `h₂ = 1 / 3`.

## Source correspondence

* Section 5.2 (`\label{alg:FS-22d}`):
  - 2D uniform-grid $\ell^1$ cost and kernel (`K_0`, $\lambda_1, \lambda_2$):
    `grid2DCost`, `grid2DKernel`, `grid2DKernel_eq_gibbsKernel`, `grid2DKernel_eq_blockColt`,
    `grid2DKernel_mem_blockColtUnitSet`.
  - Algorithm 6 (`\label{alg:FS-22d}`): `FS2State2D`, `fs2Init2D`, `fs2InnerStep2D`,
    `fs2OuterStep2D`, `fs2Run2D`, `fs2Run2D_eq_ipotRun`.
  - $O(MN)$ 2D Wasserstein-1 cost computation: `blockColtCostInner`, `blockColtCostInner_eq`,
    `fs2Cost2D`, `fs2Cost2D_eq_ipotRun`.

## Formalization notes

* Algorithm 6 (`\label{alg:FS-22d}`) inherits the same discrepancies noted in Section 4:
  1. Line 3 of Algorithm 6 writes `λ` in `\widehat{\alpha}^L, \widehat{\beta}^L, ... ← λ 1_{N(M-1)}`
     where `λ₂` is meant (`\lambda_2 = e^{-h_2 / \delta}`); `fs2Init2D` and `fs2OuterStep2D` use
     `λ₁` for intra-block updates and `λ₂` for inter-block updates.
  2. Like Algorithm 5, Algorithm 6's loop variables store $Q^{(t)}$ across outer iterations, reuse
     a single intra-block superdiagonal $\gamma'$ for $(Q^{(t)})^\top$ inside the inner `BCMV`
     step, and multiply the superdiagonal and ratio vectors by $\lambda_1, \lambda_2$ after the
     final inner loop, leaving $Q^{(t+1)} = K \odot \Gamma^{(t)}$ rather than $\Gamma^{(t)}$ for
     the post-loop cost evaluation. `fs2OuterStep2D` maintains separate parameters for $\Gamma$ and
     $\Gamma^\top$ and applies Hadamard multiplication by $K$ at the start of each outer step,
     yielding exact agreement with 2D IPOT (`fs2Run2D_eq_ipotRun`).
-/

public section

namespace Papers.arxiv_2206_09049

open scoped BigOperators Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-! ### 2D uniform-grid cost matrix and Gibbs kernel -/

/-- 2D uniform-grid $\ell^1$ cost matrix on `Fin M × Fin N` (column-major blocks of length `N`):
vertical spacing `h₁` along `Fin N` and horizontal spacing `h₂` along `Fin M`. -/
def grid2DCost (N M : ℕ) (h₁ h₂ : ℝ) : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ :=
  l1CostMatrix
    (fun (a : Fin M × Fin N) (k : Fin 2) ↦ if k = 0 then (a.2.1 : ℝ) * h₁ else (a.1.1 : ℝ) * h₂)
    (fun (b : Fin M × Fin N) (k : Fin 2) ↦ if k = 0 then (b.2.1 : ℝ) * h₁ else (b.1.1 : ℝ) * h₂)

/-- Definitional expansion of `grid2DCost`. -/
theorem grid2DCost_def (N M : ℕ) (h₁ h₂ : ℝ) :
    grid2DCost N M h₁ h₂ =
      l1CostMatrix
        (fun (a : Fin M × Fin N) (k : Fin 2) ↦
          if k = 0 then (a.2.1 : ℝ) * h₁ else (a.1.1 : ℝ) * h₂)
        (fun (b : Fin M × Fin N) (k : Fin 2) ↦
          if k = 0 then (b.2.1 : ℝ) * h₁ else (b.1.1 : ℝ) * h₂) := by rfl

/-- Decomposition of `grid2DCost N M h₁ h₂ (i, p) (j, q)` as a sum of 1D grid costs. -/
@[simp, grind =]
theorem grid2DCost_apply (N M : ℕ) (h₁ h₂ : ℝ) (i j : Fin M) (p q : Fin N) :
    grid2DCost N M h₁ h₂ (i, p) (j, q) =
      grid1DCost N h₁ p q + grid1DCost M h₂ i j := by
  rw [grid2DCost_def, l1CostMatrix_fin_two]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero, grid1DCost_apply, ← sub_mul, abs_mul]

/-- Natural-number distance formula for `grid2DCost N M h₁ h₂` when `h₁, h₂ ≥ 0`. -/
theorem grid2DCost_apply_nat_of_nonneg (N M : ℕ) {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (i j : Fin M) (p q : Fin N) :
    grid2DCost N M h₁ h₂ (i, p) (j, q) =
      ((max p.1 q.1 - min p.1 q.1 : ℕ) : ℝ) * h₁ +
        ((max i.1 j.1 - min i.1 j.1 : ℕ) : ℝ) * h₂ := by
  rw [grid2DCost_apply, grid1DCost_apply_nat_of_nonneg N hh₁,
    grid1DCost_apply_nat_of_nonneg M hh₂]

/-- Every entry of `grid2DCost N M h₁ h₂` is nonnegative. -/
theorem grid2DCost_nonneg (N M : ℕ) (h₁ h₂ : ℝ) (a b : Fin M × Fin N) :
    0 ≤ grid2DCost N M h₁ h₂ a b :=
  l1CostMatrix_nonneg _ _ a b

/-- `grid2DCost N M h₁ h₂` is symmetric. -/
@[simp]
theorem grid2DCost_transpose (N M : ℕ) (h₁ h₂ : ℝ) :
    (grid2DCost N M h₁ h₂)ᵀ = grid2DCost N M h₁ h₂ :=
  l1CostMatrix_transpose _ _

/-- 2D uniform-grid Gibbs kernel `grid2DKernel N M h₁ h₂ δ` with
$\lambda_1 = e^{-h_1/\delta}$ and $\lambda_2 = e^{-h_2/\delta}$. -/
noncomputable def grid2DKernel (N M : ℕ) (h₁ h₂ δ : ℝ) :
    Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ :=
  Matrix.of fun (a b : Fin M × Fin N) ↦
    Real.exp (-h₂ / δ) ^ (max a.1.1 b.1.1 - min a.1.1 b.1.1) * grid1DKernel N h₁ δ a.2 b.2

/-- Definitional expansion of `grid2DKernel`. -/
theorem grid2DKernel_def (N M : ℕ) (h₁ h₂ δ : ℝ) :
    grid2DKernel N M h₁ h₂ δ =
      Matrix.of fun (a b : Fin M × Fin N) ↦
        Real.exp (-h₂ / δ) ^ (max a.1.1 b.1.1 - min a.1.1 b.1.1) * grid1DKernel N h₁ δ a.2 b.2 := by
  rfl

/-- Entrywise factorization of `grid2DKernel N M h₁ h₂ δ`. -/
@[simp, grind =]
theorem grid2DKernel_apply (N M : ℕ) (h₁ h₂ δ : ℝ) (i j : Fin M) (p q : Fin N) :
    grid2DKernel N M h₁ h₂ δ (i, p) (j, q) =
      Real.exp (-h₂ / δ) ^ (max i.1 j.1 - min i.1 j.1) * grid1DKernel N h₁ δ p q := by rfl

/-- Every entry of `grid2DKernel N M h₁ h₂ δ` is strictly positive. -/
theorem grid2DKernel_pos (N M : ℕ) (h₁ h₂ δ : ℝ) (a b : Fin M × Fin N) :
    0 < grid2DKernel N M h₁ h₂ δ a b :=
  mul_pos (pow_pos (Real.exp_pos _) _) (grid1DKernel_pos N h₁ δ a.2 b.2)

/-- `grid2DKernel N M h₁ h₂ δ` is symmetric. -/
@[simp]
theorem grid2DKernel_transpose (N M : ℕ) (h₁ h₂ δ : ℝ) :
    (grid2DKernel N M h₁ h₂ δ)ᵀ = grid2DKernel N M h₁ h₂ δ := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp [max_comm, min_comm]

/-- For `h₁, h₂ ≥ 0`, `grid2DKernel N M h₁ h₂ δ` equals `gibbsKernel (grid2DCost N M h₁ h₂) δ`. -/
theorem grid2DKernel_eq_gibbsKernel (N M : ℕ) {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (δ : ℝ) :
    grid2DKernel N M h₁ h₂ δ = gibbsKernel (grid2DCost N M h₁ h₂) δ := by
  ext ⟨i, p⟩ ⟨j, q⟩
  rw [grid2DKernel_apply, gibbsKernel_apply, grid2DCost_apply, neg_add, add_div, Real.exp_add,
    ← gibbsKernel_apply (grid1DCost N h₁) δ p q, ← grid1DKernel_eq_gibbsKernel N hh₁ δ,
    ← gibbsKernel_apply (grid1DCost M h₂) δ i j, ← grid1DKernel_eq_gibbsKernel M hh₂ δ,
    grid1DKernel_apply, grid1DKernel_apply, mul_comm]

/-- Explicit `blockColt` representation of `grid2DKernel N M h₁ h₂ δ` with
$\lambda_1 = e^{-h_1/\delta}$ and $\lambda_2 = e^{-h_2/\delta}$. -/
theorem grid2DKernel_eq_blockColt (N M : ℕ) (h₁ h₂ δ : ℝ) :
    let lam₁ := Real.exp (-h₁ / δ)
    let lam₂ := Real.exp (-h₂ / δ)
    grid2DKernel N M h₁ h₂ δ =
      blockColt (fun _ _ ↦ 1) (fun _ _ ↦ lam₁) (fun _ _ ↦ lam₁) (fun _ _ ↦ lam₁)
        (fun _ _ ↦ lam₂) (fun _ _ ↦ lam₂) := by
  intro lam₁ lam₂
  ext ⟨i, p⟩ ⟨j, q⟩
  rw [grid2DKernel_apply, grid1DKernel_eq_coltMatrix N h₁ δ, blockColt_def, blockMat_apply]
  rcases le_or_gt j i with hji | hij
  · rw [blockColtBlock_of_le _ _ _ _ _ _ hji]
    simp only [Matrix.diagonal_mul, blockLowerProd_const]
    rw [max_eq_left (Fin.le_def.mp hji), min_eq_right (Fin.le_def.mp hji)]
  · rw [blockColtBlock_of_lt _ _ _ _ _ _ hij]
    simp only [Matrix.diagonal_mul, blockUpperProd_const]
    rw [max_eq_right (Fin.lt_def.mp hij).le, min_eq_left (Fin.lt_def.mp hij).le]

/-- The 2D uniform-grid Gibbs kernel `grid2DKernel N M h₁ h₂ δ` belongs to
`blockColtUnitSet N M`. -/
theorem grid2DKernel_mem_blockColtUnitSet (N M : ℕ) (h₁ h₂ δ : ℝ) :
    grid2DKernel N M h₁ h₂ δ ∈ blockColtUnitSet N M := by
  rw [grid2DKernel_eq_blockColt N M h₁ h₂ δ]
  exact blockColt_mem_blockColtUnitSet
    (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ Real.exp_ne_zero _)
    (fun _ _ ↦ Real.exp_ne_zero _) (fun _ _ ↦ Real.exp_ne_zero _)
    (fun _ _ ↦ Real.exp_ne_zero _) (fun _ _ ↦ Real.exp_ne_zero _)

private lemma hadamard_transpose2 {ι κ : Type*} (A B : Matrix ι κ ℝ) :
    (A ⊙ B)ᵀ = Aᵀ ⊙ Bᵀ := by
  ext i j; rfl

/-! ### 2D FS-2 algorithm and exact equivalence with 2D IPOT -/

/-- State of the repaired $O(MN)$ 2D FS-2 algorithm storing `φ, ψ : Fin M × Fin N → ℝ` and
the `blockColt` parameter arrays for both $\Gamma$ and $\Gamma^\top$. -/
@[ext]
structure FS2State2D (N M : ℕ) where
  /-- Row scaling vector. -/
  φ : Fin M × Fin N → ℝ
  /-- Column scaling vector. -/
  ψ : Fin M × Fin N → ℝ
  /-- Diagonal entries of $\Gamma$ (and $\Gamma^\top$). -/
  γ : Fin M → Fin N → ℝ
  /-- Intra-block superdiagonal entries of $\Gamma$. -/
  γ' : Fin M → Fin (N - 1) → ℝ
  /-- Intra-block lower ratio vectors of $\Gamma$. -/
  r : Fin M → Fin (N - 1) → ℝ
  /-- Intra-block upper ratio vectors of $\Gamma$. -/
  r' : Fin M → Fin (N - 2) → ℝ
  /-- Inter-block lower ratio vectors of $\Gamma$. -/
  rL : Fin (M - 1) → Fin N → ℝ
  /-- Inter-block upper ratio vectors of $\Gamma$. -/
  rU : Fin (M - 1) → Fin N → ℝ
  /-- Intra-block superdiagonal entries of $\Gamma^\top$. -/
  γT' : Fin M → Fin (N - 1) → ℝ
  /-- Intra-block lower ratio vectors of $\Gamma^\top$. -/
  rT : Fin M → Fin (N - 1) → ℝ
  /-- Intra-block upper ratio vectors of $\Gamma^\top$. -/
  rT' : Fin M → Fin (N - 2) → ℝ
  /-- Inter-block lower ratio vectors of $\Gamma^\top$. -/
  rTL : Fin (M - 1) → Fin N → ℝ
  /-- Inter-block upper ratio vectors of $\Gamma^\top$. -/
  rTU : Fin (M - 1) → Fin N → ℝ

/-- Transport plan matrix $\Gamma$ represented by an `FS2State2D N M`. -/
def fs2StateMatrix2D {N M : ℕ} (s : FS2State2D N M) :
    Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ :=
  blockColt s.γ s.γ' s.r s.r' s.rL s.rU

/-- Definitional expansion of `fs2StateMatrix2D`. -/
theorem fs2StateMatrix2D_def {N M : ℕ} (s : FS2State2D N M) :
    fs2StateMatrix2D s = blockColt s.γ s.γ' s.r s.r' s.rL s.rU := by rfl

/-- Transpose transport plan $\Gamma^\top$ represented by an `FS2State2D N M`. -/
def fs2TransposeMatrix2D {N M : ℕ} (s : FS2State2D N M) :
    Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ :=
  blockColt s.γ s.γT' s.rT s.rT' s.rTL s.rTU

/-- Definitional expansion of `fs2TransposeMatrix2D`. -/
theorem fs2TransposeMatrix2D_def {N M : ℕ} (s : FS2State2D N M) :
    fs2TransposeMatrix2D s = blockColt s.γ s.γT' s.rT s.rT' s.rTL s.rTU := by rfl

/-- Initial state of 2D FS-2 matching `ipotInit (Fin M × Fin N) (Fin M × Fin N)`. -/
noncomputable def fs2Init2D (N M : ℕ) : FS2State2D N M where
  φ := fun _ ↦ (1 : ℝ) / (M * N : ℕ)
  ψ := fun _ ↦ (1 : ℝ) / (M * N : ℕ)
  γ := 1
  γ' := 1
  r := 1
  r' := 1
  rL := 1
  rU := 1
  γT' := 1
  rT := 1
  rT' := 1
  rTL := 1
  rTU := 1

/-- The initial 2D FS-2 state represents the all-ones initial 2D IPOT transport plan. -/
theorem fs2StateMatrix2D_fs2Init2D (N M : ℕ) :
    fs2StateMatrix2D (fs2Init2D N M) = (ipotInit (Fin M × Fin N) (Fin M × Fin N)).Γ := by
  rw [fs2StateMatrix2D_def, fs2Init2D, ipotInit_Γ]
  exact (blockColt_one N M).symm

/-- The initial 2D FS-2 transpose matrix agrees with the transpose of the initial 2D IPOT plan. -/
theorem fs2TransposeMatrix2D_fs2Init2D (N M : ℕ) :
    fs2TransposeMatrix2D (fs2Init2D N M) = (ipotInit (Fin M × Fin N) (Fin M × Fin N)).Γᵀ := by
  rw [fs2TransposeMatrix2D_def, fs2Init2D, ipotInit_Γ]
  have h1 : (Matrix.of 1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ)ᵀ = Matrix.of 1 := by
    ext a b; simp
  rw [h1]
  exact (blockColt_one N M).symm

/-- One $O(MN)$ inner Sinkhorn vector update in 2D FS-2 using `bcmv` on both $Q^\top$ and $Q$. -/
noncomputable def fs2InnerStep2D {N M : ℕ} (u v : Fin M × Fin N → ℝ)
    (d : Fin M → Fin N → ℝ) (d' qL : Fin M → Fin (N - 1) → ℝ)
    (qU : Fin M → Fin (N - 2) → ℝ) (qBL qBU : Fin (M - 1) → Fin N → ℝ)
    (dT' pL : Fin M → Fin (N - 1) → ℝ) (pU : Fin M → Fin (N - 2) → ℝ)
    (pBL pBU : Fin (M - 1) → Fin N → ℝ)
    (φψ : (Fin M × Fin N → ℝ) × (Fin M × Fin N → ℝ)) :
    (Fin M × Fin N → ℝ) × (Fin M × Fin N → ℝ) :=
  let ψ' := vecDiv v (bcmv φψ.1 d dT' pL pU pBL pBU)
  let φ' := vecDiv u (bcmv ψ' d d' qL qU qBL qBU)
  (φ', ψ')

/-- Definitional expansion of `fs2InnerStep2D`. -/
theorem fs2InnerStep2D_def {N M : ℕ} (u v : Fin M × Fin N → ℝ)
    (d : Fin M → Fin N → ℝ) (d' qL : Fin M → Fin (N - 1) → ℝ)
    (qU : Fin M → Fin (N - 2) → ℝ) (qBL qBU : Fin (M - 1) → Fin N → ℝ)
    (dT' pL : Fin M → Fin (N - 1) → ℝ) (pU : Fin M → Fin (N - 2) → ℝ)
    (pBL pBU : Fin (M - 1) → Fin N → ℝ)
    (φψ : (Fin M × Fin N → ℝ) × (Fin M × Fin N → ℝ)) :
    fs2InnerStep2D u v d d' qL qU qBL qBU dT' pL pU pBL pBU φψ =
      (vecDiv u (bcmv (vecDiv v (bcmv φψ.1 d dT' pL pU pBL pBU)) d d' qL qU qBL qBU),
        vecDiv v (bcmv φψ.1 d dT' pL pU pBL pBU)) := by rfl

/-- When `blockColt d dT' pL pU pBL pBU = (blockColt d d' qL qU qBL qBU)ᵀ`, `fs2InnerStep2D` agrees
identically with `ipotInnerStep u v (blockColt d d' qL qU qBL qBU)`. -/
theorem fs2InnerStep2D_eq_ipotInnerStep {N M : ℕ} (u v : Fin M × Fin N → ℝ)
    (d : Fin M → Fin N → ℝ) (d' qL : Fin M → Fin (N - 1) → ℝ)
    (qU : Fin M → Fin (N - 2) → ℝ) (qBL qBU : Fin (M - 1) → Fin N → ℝ)
    (dT' pL : Fin M → Fin (N - 1) → ℝ) (pU : Fin M → Fin (N - 2) → ℝ)
    (pBL pBU : Fin (M - 1) → Fin N → ℝ)
    (htrans : blockColt d dT' pL pU pBL pBU = (blockColt d d' qL qU qBL qBU)ᵀ)
    (φψ : (Fin M × Fin N → ℝ) × (Fin M × Fin N → ℝ)) :
    fs2InnerStep2D u v d d' qL qU qBL qBU dT' pL pU pBL pBU φψ =
      ipotInnerStep u v (blockColt d d' qL qU qBL qBU) φψ := by
  rw [fs2InnerStep2D_def, ipotInnerStep_def, bcmv_eq_mulVec, bcmv_eq_mulVec, htrans]

/-- Repaired $O(MN)$ outer step of the 2D FS-2 algorithm for `grid2DKernel N M h₁ h₂ δ`. -/
noncomputable def fs2OuterStep2D {N M : ℕ} (u v : Fin M × Fin N → ℝ)
    (h₁ h₂ δ : ℝ) (L : ℕ) (s : FS2State2D N M) : FS2State2D N M :=
  let lam₁ := Real.exp (-h₁ / δ)
  let lam₂ := Real.exp (-h₂ / δ)
  let d := s.γ
  let d' := fun k i ↦ lam₁ * s.γ' k i
  let qL := fun k i ↦ lam₁ * s.r k i
  let qU := fun k i ↦ lam₁ * s.r' k i
  let qBL := fun m p ↦ lam₂ * s.rL m p
  let qBU := fun m p ↦ lam₂ * s.rU m p
  let dT' := fun k i ↦ lam₁ * s.γT' k i
  let pL := fun k i ↦ lam₁ * s.rT k i
  let pU := fun k i ↦ lam₁ * s.rT' k i
  let pBL := fun m p ↦ lam₂ * s.rTL m p
  let pBU := fun m p ↦ lam₂ * s.rTU m p
  let φψ := (fs2InnerStep2D u v d d' qL qU qBL qBU dT' pL pU pBL pBU)^[L] (s.φ, s.ψ)
  let φ' := φψ.1
  let ψ' := φψ.2
  { φ := φ'
    ψ := ψ'
    γ := fun k p ↦ φ' (k, p) * d k p * ψ' (k, p)
    γ' := fun k i ↦ φ' (k, ⟨i.1, by omega⟩) * d' k i * ψ' (k, ⟨i.1 + 1, by omega⟩)
    r := fun k i ↦ (φ' (k, ⟨i.1 + 1, by omega⟩) / φ' (k, ⟨i.1, by omega⟩)) * qL k i
    r' := fun k i ↦ (φ' (k, ⟨i.1, by omega⟩) / φ' (k, ⟨i.1 + 1, by omega⟩)) * qU k i
    rL := fun m p ↦ (φ' (⟨m.1 + 1, by omega⟩, p) / φ' (⟨m.1, by omega⟩, p)) * qBL m p
    rU := fun m p ↦ (φ' (⟨m.1, by omega⟩, p) / φ' (⟨m.1 + 1, by omega⟩, p)) * qBU m p
    γT' := fun k i ↦ ψ' (k, ⟨i.1, by omega⟩) * dT' k i * φ' (k, ⟨i.1 + 1, by omega⟩)
    rT := fun k i ↦ (ψ' (k, ⟨i.1 + 1, by omega⟩) / ψ' (k, ⟨i.1, by omega⟩)) * pL k i
    rT' := fun k i ↦ (ψ' (k, ⟨i.1, by omega⟩) / ψ' (k, ⟨i.1 + 1, by omega⟩)) * pU k i
    rTL := fun m p ↦ (ψ' (⟨m.1 + 1, by omega⟩, p) / ψ' (⟨m.1, by omega⟩, p)) * pBL m p
    rTU := fun m p ↦ (ψ' (⟨m.1, by omega⟩, p) / ψ' (⟨m.1 + 1, by omega⟩, p)) * pBU m p }

/-- Repaired 2D FS-2 algorithm iterating `fs2OuterStep2D` `t` times from `fs2Init2D N M`. -/
noncomputable def fs2Run2D (N M : ℕ) (u v : Fin M × Fin N → ℝ) (h₁ h₂ δ : ℝ) (L t : ℕ) :
    FS2State2D N M :=
  (fs2OuterStep2D u v h₁ h₂ δ L)^[t] (fs2Init2D N M)

/-- Zero outer iterations of `fs2Run2D` return `fs2Init2D N M`. -/
@[simp]
theorem fs2Run2D_zero (N M : ℕ) (u v : Fin M × Fin N → ℝ) (h₁ h₂ δ : ℝ) (L : ℕ) :
    fs2Run2D N M u v h₁ h₂ δ L 0 = fs2Init2D N M := by rfl

/-- Unfolding of `fs2Run2D` at `t + 1` outer iterations. -/
@[simp]
theorem fs2Run2D_succ (N M : ℕ) (u v : Fin M × Fin N → ℝ) (h₁ h₂ δ : ℝ) (L t : ℕ) :
    fs2Run2D N M u v h₁ h₂ δ L (t + 1) =
      fs2OuterStep2D u v h₁ h₂ δ L (fs2Run2D N M u v h₁ h₂ δ L t) := by
  rw [fs2Run2D, Function.iterate_succ_apply', ← fs2Run2D]

private lemma fs2InnerStep2D_iterate_eq {N M : ℕ} (u v : Fin M × Fin N → ℝ)
    (d : Fin M → Fin N → ℝ) (d' qL : Fin M → Fin (N - 1) → ℝ)
    (qU : Fin M → Fin (N - 2) → ℝ) (qBL qBU : Fin (M - 1) → Fin N → ℝ)
    (dT' pL : Fin M → Fin (N - 1) → ℝ) (pU : Fin M → Fin (N - 2) → ℝ)
    (pBL pBU : Fin (M - 1) → Fin N → ℝ)
    (htrans : blockColt d dT' pL pU pBL pBU = (blockColt d d' qL qU qBL qBU)ᵀ)
    (L : ℕ) (φψ : (Fin M × Fin N → ℝ) × (Fin M × Fin N → ℝ)) :
    (fs2InnerStep2D u v d d' qL qU qBL qBU dT' pL pU pBL pBU)^[L] φψ =
      (ipotInnerStep u v (blockColt d d' qL qU qBL qBU))^[L] φψ := by
  have hfun : fs2InnerStep2D u v d d' qL qU qBL qBU dT' pL pU pBL pBU =
      ipotInnerStep u v (blockColt d d' qL qU qBL qBU) :=
    funext (fs2InnerStep2D_eq_ipotInnerStep u v d d' qL qU qBL qBU dT' pL pU pBL pBU htrans)
  rw [hfun]

/-- Exact equivalence between the $O(MN)$ 2D FS-2 algorithm (`fs2Run2D`) and 2D IPOT
(`ipotRun`) at every outer iteration `t`, whenever `u, v > 0`: `φ`, `ψ`, the represented transport
plan `fs2StateMatrix2D`, and `fs2TransposeMatrix2D` match `ipotRun` identically. -/
theorem fs2Run2D_eq_ipotRun {N M : ℕ} [NeZero N] [NeZero M] {u v : Fin M × Fin N → ℝ}
    (hu : ∀ a, 0 < u a) (hv : ∀ b, 0 < v b) (h₁ h₂ δ : ℝ) (L t : ℕ) :
    let fs := fs2Run2D N M u v h₁ h₂ δ L t
    let ip := ipotRun u v (grid2DKernel N M h₁ h₂ δ) L t
    fs.φ = ip.φ ∧ fs.ψ = ip.ψ ∧ fs2StateMatrix2D fs = ip.Γ ∧ fs2TransposeMatrix2D fs = ip.Γᵀ := by
  induction t with
  | zero =>
    rw [fs2Run2D_zero, ipotRun_zero]
    refine ⟨?_, ?_, fs2StateMatrix2D_fs2Init2D N M, fs2TransposeMatrix2D_fs2Init2D N M⟩
    · rw [ipotInit_φ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; rfl
    · rw [ipotInit_ψ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; rfl
  | succ k ih =>
    rcases ih with ⟨ihφ, ihψ, ihΓ, ihΓT⟩
    let ipk := ipotRun u v (grid2DKernel N M h₁ h₂ δ) L k
    let fsk := fs2Run2D N M u v h₁ h₂ δ L k
    let lam₁ := Real.exp (-h₁ / δ)
    let lam₂ := Real.exp (-h₂ / δ)
    let d := fsk.γ
    let d' := fun a i ↦ lam₁ * fsk.γ' a i
    let qL := fun a i ↦ lam₁ * fsk.r a i
    let qU := fun a i ↦ lam₁ * fsk.r' a i
    let qBL := fun m p ↦ lam₂ * fsk.rL m p
    let qBU := fun m p ↦ lam₂ * fsk.rU m p
    let dT' := fun a i ↦ lam₁ * fsk.γT' a i
    let pL := fun a i ↦ lam₁ * fsk.rT a i
    let pU := fun a i ↦ lam₁ * fsk.rT' a i
    let pBL := fun m p ↦ lam₂ * fsk.rTL m p
    let pBU := fun m p ↦ lam₂ * fsk.rTU m p
    have hQeq : blockColt d d' qL qU qBL qBU = grid2DKernel N M h₁ h₂ δ ⊙ ipk.Γ := by
      rw [← ihΓ, fs2StateMatrix2D_def, grid2DKernel_eq_blockColt N M h₁ h₂ δ, blockColt_hadamard]
      congr 1
      ext a p; simp [d, fsk]
    have hQTeq : blockColt d dT' pL pU pBL pBU = (blockColt d d' qL qU qBL qBU)ᵀ := by
      have h1 : blockColt d dT' pL pU pBL pBU = grid2DKernel N M h₁ h₂ δ ⊙ ipk.Γᵀ := by
        rw [← ihΓT, fs2TransposeMatrix2D_def, grid2DKernel_eq_blockColt N M h₁ h₂ δ,
          blockColt_hadamard]
        congr 1
        ext a p; simp [d, fsk]
      rw [h1, hQeq, hadamard_transpose2, grid2DKernel_transpose]
    have hinner :
        (fs2InnerStep2D u v d d' qL qU qBL qBU dT' pL pU pBL pBU)^[L] (fsk.φ, fsk.ψ) =
          (ipotInnerStep u v (grid2DKernel N M h₁ h₂ δ ⊙ ipk.Γ))^[L] (ipk.φ, ipk.ψ) := by
      rw [fs2InnerStep2D_iterate_eq u v d d' qL qU qBL qBU dT' pL pU pBL pBU hQTeq L
        (fsk.φ, fsk.ψ), ihφ, ihψ, hQeq]
    have hpos_ip := ipotRun_pos hu hv (grid2DKernel_pos N M h₁ h₂ δ) L k
    have hQpos : ∀ a b, 0 < (grid2DKernel N M h₁ h₂ δ ⊙ ipk.Γ) a b :=
      fun a b ↦ mul_pos (grid2DKernel_pos N M h₁ h₂ δ a b) (hpos_ip.2.2 a b)
    have hφ'pos : ∀ a, 0 < ((ipotInnerStep u v (grid2DKernel N M h₁ h₂ δ ⊙ ipk.Γ))^[L]
        (ipk.φ, ipk.ψ)).1 a :=
      (iterate_ipotInnerStep_pos hu hv hQpos hpos_ip.1 hpos_ip.2.1 L).1
    have hψ'pos : ∀ b, 0 < ((ipotInnerStep u v (grid2DKernel N M h₁ h₂ δ ⊙ ipk.Γ))^[L]
        (ipk.φ, ipk.ψ)).2 b :=
      (iterate_ipotInnerStep_pos hu hv hQpos hpos_ip.1 hpos_ip.2.1 L).2
    have hfst : ((fs2InnerStep2D u v d d' qL qU qBL qBU dT' pL pU pBL pBU)^[L] (fsk.φ, fsk.ψ)).1 =
        ((ipotInnerStep u v (grid2DKernel N M h₁ h₂ δ ⊙ ipk.Γ))^[L] (ipk.φ, ipk.ψ)).1 :=
      congrArg Prod.fst hinner
    have hsnd : ((fs2InnerStep2D u v d d' qL qU qBL qBU dT' pL pU pBL pBU)^[L] (fsk.φ, fsk.ψ)).2 =
        ((ipotInnerStep u v (grid2DKernel N M h₁ h₂ δ ⊙ ipk.Γ))^[L] (ipk.φ, ipk.ψ)).2 :=
      congrArg Prod.snd hinner
    have hΓeq : fs2StateMatrix2D (fs2Run2D N M u v h₁ h₂ δ L (k + 1)) =
        (ipotRun u v (grid2DKernel N M h₁ h₂ δ) L (k + 1)).Γ := by
      rw [fs2Run2D_succ, ipotRun_succ, ipotOuterStep_Γ, fs2StateMatrix2D_def]
      dsimp only [fs2OuterStep2D]
      rw [hfst, hsnd]
      exact (diag_mul_blockColt_mul_diag (fun a ↦ (hφ'pos a).ne') _ d d' qL qU qBL qBU).symm.trans
        (by rw [hQeq])
    have hΓTeq : fs2TransposeMatrix2D (fs2Run2D N M u v h₁ h₂ δ L (k + 1)) =
        (ipotRun u v (grid2DKernel N M h₁ h₂ δ) L (k + 1)).Γᵀ := by
      rw [fs2Run2D_succ, ipotRun_succ, ipotOuterStep_Γ, fs2TransposeMatrix2D_def]
      dsimp only [fs2OuterStep2D]
      rw [hfst, hsnd]
      have hscale := diag_mul_blockColt_mul_diag (fun b ↦ (hψ'pos b).ne')
        ((ipotInnerStep u v (grid2DKernel N M h₁ h₂ δ ⊙ ipk.Γ))^[L] (ipk.φ, ipk.ψ)).1
        d dT' pL pU pBL pBU
      have hT : (Matrix.diagonal ((ipotInnerStep u v (grid2DKernel N M h₁ h₂ δ ⊙ ipk.Γ))^[L]
            (ipk.φ, ipk.ψ)).1 * (grid2DKernel N M h₁ h₂ δ ⊙ ipk.Γ) *
          Matrix.diagonal ((ipotInnerStep u v (grid2DKernel N M h₁ h₂ δ ⊙ ipk.Γ))^[L]
            (ipk.φ, ipk.ψ)).2)ᵀ =
          Matrix.diagonal ((ipotInnerStep u v (grid2DKernel N M h₁ h₂ δ ⊙ ipk.Γ))^[L]
            (ipk.φ, ipk.ψ)).2 * (blockColt d d' qL qU qBL qBU)ᵀ *
          Matrix.diagonal ((ipotInnerStep u v (grid2DKernel N M h₁ h₂ δ ⊙ ipk.Γ))^[L]
            (ipk.φ, ipk.ψ)).1 := by
        rw [hQeq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc]
      rw [hT, ← hQTeq, hscale]
      congr 1; ext a p; ring
    refine ⟨?_, ?_, hΓeq, hΓTeq⟩
    · rw [fs2Run2D_succ, ipotRun_succ, ipotOuterStep_φ]; exact hfst
    · rw [fs2Run2D_succ, ipotRun_succ, ipotOuterStep_ψ]; exact hsnd

/-! ### Exact $O(MN)$ 2D Wasserstein-1 cost inner product -/

private def blockRowMassLowerAux {N M : ℕ} (γ : Fin M → Fin N → ℝ)
    (γ' r : Fin M → Fin (N - 1) → ℝ) (r' : Fin M → Fin (N - 2) → ℝ)
    (rL : Fin (M - 1) → Fin N → ℝ) : (k : ℕ) → k < M → (Fin N → ℝ) × (Fin N → ℝ)
  | 0, hk => (0, cmv 1 (γ ⟨0, hk⟩) (γ' ⟨0, hk⟩) (r ⟨0, hk⟩) (r' ⟨0, hk⟩))
  | k + 1, hk =>
    let prev := blockRowMassLowerAux γ γ' r r' rL k (by omega)
    let rowSum := fun p ↦ rL ⟨k, by omega⟩ p * prev.2 p
    let dSum := cmv 1 (γ ⟨k + 1, hk⟩) (γ' ⟨k + 1, hk⟩) (r ⟨k + 1, hk⟩) (r' ⟨k + 1, hk⟩)
    (fun p ↦ rL ⟨k, by omega⟩ p * prev.1 p + rowSum p, fun p ↦ rowSum p + dSum p)

private def blockRowMassUpperAux {N M : ℕ} (γ : Fin M → Fin N → ℝ)
    (γ' r : Fin M → Fin (N - 1) → ℝ) (r' : Fin M → Fin (N - 2) → ℝ)
    (rU : Fin (M - 1) → Fin N → ℝ) : (k : ℕ) → k < M → (Fin N → ℝ) × (Fin N → ℝ)
  | 0, _ => (0, 0)
  | m + 1, _ =>
    let prev := blockRowMassUpperAux γ γ' r r' rU m (by omega)
    let j : Fin (M - 1) := ⟨M - 1 - (m + 1), by omega⟩
    let k1 : Fin M := ⟨M - 1 - m, by omega⟩
    let dSum := cmv 1 (γ k1) (γ' k1) (r k1) (r' k1)
    let tailSum := fun p ↦ rU j p * (prev.2 p + dSum p)
    (fun p ↦ rU j p * prev.1 p + tailSum p, tailSum)

private def blockVertWeightLowerAux {N M : ℕ} (rL : Fin (M - 1) → Fin N → ℝ) :
    (k : ℕ) → k < M → (Fin N → ℝ)
  | 0, _ => 1
  | m + 1, _ =>
    let prev := blockVertWeightLowerAux rL m (by omega)
    let j : Fin (M - 1) := ⟨M - 1 - (m + 1), by omega⟩
    fun p ↦ 1 + rL j p * prev p

private def blockVertWeightUpperAux {N M : ℕ} (rU : Fin (M - 1) → Fin N → ℝ) :
    (k : ℕ) → k < M → (Fin N → ℝ)
  | 0, _ => 0
  | k + 1, _ =>
    let prev := blockVertWeightUpperAux rU k (by omega)
    fun p ↦ rU ⟨k, by omega⟩ p * (1 + prev p)

private def blockVertWeight {N M : ℕ} (rL rU : Fin (M - 1) → Fin N → ℝ) (j : Fin M) (p : Fin N) :
    ℝ :=
  blockVertWeightLowerAux rL (M - 1 - j.1) (by omega) p +
    blockVertWeightUpperAux rU j.1 j.2 p

private theorem blockVertWeightLower_eq_sum {N M : ℕ} (rL : Fin (M - 1) → Fin N → ℝ)
    (j : Fin M) (p : Fin N) :
    blockVertWeightLowerAux rL (M - 1 - j.1) (by omega) p =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ j.1 ≤ i.1), blockLowerProd rL i j p := by
  let S : Fin M → ℝ := fun a ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ a.1 ≤ i.1), blockLowerProd rL i a p
  have haux : ∀ (k : ℕ) (hk : k < M),
      blockVertWeightLowerAux rL k hk p = S ⟨M - 1 - k, by omega⟩ := by
    intro k; induction k with
    | zero =>
      intro hk
      let a₀ : Fin M := ⟨M - 1 - 0, by omega⟩
      have hfilt : Finset.univ.filter (fun i : Fin M ↦ a₀.1 ≤ i.1) = {a₀} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, a₀]; omega
      dsimp only [blockVertWeightLowerAux, S]
      rw [hfilt, Finset.sum_singleton, blockLowerProd_diag]; rfl
    | succ m ih =>
      intro hk
      have hprev := ih (by omega)
      let j₀ : Fin (M - 1) := ⟨M - 1 - (m + 1), by omega⟩
      let a₀ : Fin M := ⟨j₀.1, by omega⟩
      let a₁ : Fin M := ⟨j₀.1 + 1, by omega⟩
      have ha₀_eq : (⟨M - 1 - (m + 1), by omega⟩ : Fin M) = a₀ := Fin.ext rfl
      have ha₁_eq : (⟨M - 1 - m, by omega⟩ : Fin M) = a₁ :=
        Fin.ext (by change M - 1 - m = M - 1 - (m + 1) + 1; omega)
      rw [ha₁_eq] at hprev
      set s := Finset.univ.filter (fun i : Fin M ↦ a₁.1 ≤ i.1)
      have ha₀_notMem : a₀ ∉ s := by simp [s, a₀, a₁]
      have hfilt : Finset.univ.filter (fun i : Fin M ↦ a₀.1 ≤ i.1) = insert a₀ s := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s,
          Fin.ext_iff]; change j₀.1 ≤ i.1 ↔ i.1 = j₀.1 ∨ j₀.1 + 1 ≤ i.1; omega
      dsimp only [blockVertWeightLowerAux]
      rw [ha₀_eq, hprev]
      dsimp only [S]
      rw [hfilt, Finset.sum_insert ha₀_notMem, blockLowerProd_diag, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : a₁.1 ≤ i.1 := (Finset.mem_filter.mp hi).2
      have hji : j₀.1 < i.1 := by
        change M - 1 - (m + 1) + 1 ≤ i.1 at hi1
        change M - 1 - (m + 1) < i.1
        omega
      exact (blockLowerProd_pred_col rL i j₀ hji p).symm
  have h := haux (M - 1 - j.1) (by omega)
  have hj : (⟨M - 1 - (M - 1 - j.1), by omega⟩ : Fin M) = j :=
    Fin.ext (by change M - 1 - (M - 1 - j.1) = j.1; omega)
  rwa [hj] at h

private theorem blockVertWeightUpper_eq_sum {N M : ℕ} (rU : Fin (M - 1) → Fin N → ℝ)
    (j : Fin M) (p : Fin N) :
    blockVertWeightUpperAux rU j.1 j.2 p =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.1 < j.1), blockUpperProd rU i j p := by
  let S : Fin M → ℝ := fun a ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.1 < a.1), blockUpperProd rU i a p
  have haux : ∀ (k : ℕ) (hk : k < M),
      blockVertWeightUpperAux rU k hk p = S ⟨k, hk⟩ := by
    intro k; induction k with
    | zero =>
      intro hk
      have hemp : Finset.univ.filter (fun i : Fin M ↦ i.1 < 0) = ∅ := by
        ext i; simp
      dsimp only [blockVertWeightUpperAux, S]
      rw [hemp, Finset.sum_empty]; rfl
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      let j₀ : Fin (M - 1) := ⟨k, by omega⟩
      let a₀ : Fin M := ⟨k, by omega⟩
      let a₁ : Fin M := ⟨k + 1, hk⟩
      set s := Finset.univ.filter (fun i : Fin M ↦ i.1 < a₀.1)
      have ha₀_notMem : a₀ ∉ s := by simp [s, a₀]
      have hfilt : Finset.univ.filter (fun i : Fin M ↦ i.1 < a₁.1) = insert a₀ s := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s,
          Fin.ext_iff]; change i.1 < k + 1 ↔ i.1 = k ∨ i.1 < k; omega
      dsimp only [blockVertWeightUpperAux]
      rw [hprev]
      dsimp only [S]
      rw [hfilt, Finset.sum_insert ha₀_notMem, mul_add, mul_one, add_comm]
      have hsum : rU j₀ p * ∑ x ∈ s, blockUpperProd rU x a₀ p =
          ∑ x ∈ s, blockUpperProd rU x a₁ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi0 : i.1 ≤ j₀.1 := Nat.le_of_lt (Finset.mem_filter.mp hi).2
        exact (blockUpperProd_succ_col rU i j₀ hi0 p).symm
      have hsingle : rU j₀ p = blockUpperProd rU a₀ a₁ p := by
        have hstep := blockUpperProd_succ_col rU a₀ j₀ le_rfl p
        have hdiag : blockUpperProd rU a₀ ⟨j₀.1, by omega⟩ p = 1 := by
          change blockUpperProd rU a₀ a₀ p = 1; exact blockUpperProd_diag rU a₀ p
        have ha1 : (⟨j₀.1 + 1, by omega⟩ : Fin M) = a₁ := Fin.ext rfl
        rw [hdiag, mul_one, ha1] at hstep
        exact hstep.symm
      change rU j₀ p * ∑ x ∈ s, blockUpperProd rU x a₀ p + rU j₀ p =
        blockUpperProd rU a₀ a₁ p + ∑ x ∈ s, blockUpperProd rU x a₁ p
      rw [hsum, hsingle, add_comm]
  exact haux j.1 j.2

private theorem blockVertWeight_eq_sum {N M : ℕ} (rL rU : Fin (M - 1) → Fin N → ℝ)
    (j : Fin M) (p : Fin N) :
    blockVertWeight rL rU j p =
      ∑ i : Fin M, (if j ≤ i then blockLowerProd rL i j p else blockUpperProd rU i j p) := by
  rw [blockVertWeight, blockVertWeightLower_eq_sum, blockVertWeightUpper_eq_sum, add_comm]
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin M ↦ i.1 < j.1))
      (Finset.univ.filter (fun i : Fin M ↦ j.1 ≤ i.1)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ absurd h1 (not_lt_of_ge h2)
  have hunion : Finset.univ.filter (fun i : Fin M ↦ i.1 < j.1) ∪
      Finset.univ.filter (fun i : Fin M ↦ j.1 ≤ i.1) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.1 < j.1), blockUpperProd rU i j p =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.1 < j.1),
        (if j ≤ i then blockLowerProd rL i j p else blockUpperProd rU i j p) :=
    Finset.sum_congr rfl fun i hi ↦
      (ite_eq_right_iff.mpr fun hji ↦ absurd (Fin.not_le.mpr (Finset.mem_filter.mp hi).2)
        (not_not.mpr hji)).symm
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ j.1 ≤ i.1), blockLowerProd rL i j p =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ j.1 ≤ i.1),
        (if j ≤ i then blockLowerProd rL i j p else blockUpperProd rU i j p) :=
    Finset.sum_congr rfl fun i hi ↦
      (ite_eq_left_iff.mpr fun hji ↦ absurd (Finset.mem_filter.mp hi).2 hji).symm
  rw [h1, h2, ← Finset.sum_union hdisj, hunion]

private theorem blockRowMassLower_eq_sum {N M : ℕ} (γ : Fin M → Fin N → ℝ)
    (γ' r : Fin M → Fin (N - 1) → ℝ) (r' : Fin M → Fin (N - 2) → ℝ)
    (rL rU : Fin (M - 1) → Fin N → ℝ) (i : Fin M) (p : Fin N) :
    (blockRowMassLowerAux γ γ' r r' rL i.1 i.2).1 p =
      ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ i.1),
        ((i.1 - j.1 : ℕ) : ℝ) *
          (blockColtBlock γ γ' r r' rL rU i j *ᵥ (1 : Fin N → ℝ)) p := by
  let P₁ : Fin M → Fin N → ℝ := fun a q ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ a.1),
      ((a.1 - j.1 : ℕ) : ℝ) * (blockColtBlock γ γ' r r' rL rU a j *ᵥ (1 : Fin N → ℝ)) q
  let P₂ : Fin M → Fin N → ℝ := fun a q ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ a.1),
      (blockColtBlock γ γ' r r' rL rU a j *ᵥ (1 : Fin N → ℝ)) q
  have haux : ∀ (k : ℕ) (hk : k < M),
      blockRowMassLowerAux γ γ' r r' rL k hk = (P₁ ⟨k, hk⟩, P₂ ⟨k, hk⟩) := by
    intro k; induction k with
    | zero =>
      intro hk
      have hfilt : Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ 0) = {⟨0, hk⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      rw [blockRowMassLowerAux]
      refine Prod.ext ?_ ?_
      · ext q; dsimp only [P₁]; rw [hfilt, Finset.sum_singleton]; simp
      · ext q; dsimp only [P₂]; rw [hfilt, Finset.sum_singleton, blockColtBlock_diag, cmv_eq_mulVec]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      let i₀ : Fin (M - 1) := ⟨k, by omega⟩
      let i₁ : Fin M := ⟨k + 1, hk⟩
      set s := Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ k)
      have hi₁_notMem : i₁ ∉ s := by simp [s, i₁]
      have hfilt : Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ k + 1) = insert i₁ s := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s, i₁,
          Fin.ext_iff]; omega
      rw [blockRowMassLowerAux, hprev]
      refine Prod.ext ?_ ?_
      · ext q
        dsimp only [P₁, P₂]
        rw [hfilt, Finset.sum_insert hi₁_notMem, Nat.sub_self, Nat.cast_zero, zero_mul, zero_add,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j.1 ≤ i₀.1 := (Finset.mem_filter.mp hj).2
        have hmv : ((blockColtBlock γ γ' r r' rL rU i₁ j) *ᵥ (1 : Fin N → ℝ)) q =
            rL i₀ q * ((blockColtBlock γ γ' r r' rL rU ⟨k, by omega⟩ j) *ᵥ (1 : Fin N → ℝ)) q := by
          change ((blockColtBlock γ γ' r r' rL rU ⟨i₀.1 + 1, hk⟩ j) *ᵥ (1 : Fin N → ℝ)) q = _
          rw [blockColtBlock_succ_row γ γ' r r' rL rU i₀ j hjk]
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum]; rfl
        have hsub : k + 1 - j.1 = (k - j.1) + 1 := by
          have hjk' : j.1 ≤ k := hjk
          omega
        rw [hmv, hsub, Nat.cast_add, Nat.cast_one]
        ring
      · ext q
        dsimp only [P₂]
        rw [hfilt, Finset.sum_insert hi₁_notMem, blockColtBlock_diag, cmv_eq_mulVec, add_comm,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j.1 ≤ i₀.1 := (Finset.mem_filter.mp hj).2
        have hmv : ((blockColtBlock γ γ' r r' rL rU i₁ j) *ᵥ (1 : Fin N → ℝ)) q =
            rL i₀ q * ((blockColtBlock γ γ' r r' rL rU ⟨k, by omega⟩ j) *ᵥ (1 : Fin N → ℝ)) q := by
          change ((blockColtBlock γ γ' r r' rL rU ⟨i₀.1 + 1, hk⟩ j) *ᵥ (1 : Fin N → ℝ)) q = _
          rw [blockColtBlock_succ_row γ γ' r r' rL rU i₀ j hjk]
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum]; rfl
        exact hmv.symm
  exact congrFun (congrArg Prod.fst (haux i.1 i.2)) p

private theorem blockRowMassUpper_eq_sum {N M : ℕ} (γ : Fin M → Fin N → ℝ)
    (γ' r : Fin M → Fin (N - 1) → ℝ) (r' : Fin M → Fin (N - 2) → ℝ)
    (rL rU : Fin (M - 1) → Fin N → ℝ) (i : Fin M) (p : Fin N) :
    (blockRowMassUpperAux γ γ' r r' rU (M - 1 - i.1) (by omega)).1 p =
      ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i.1 < j.1),
        ((j.1 - i.1 : ℕ) : ℝ) *
          (blockColtBlock γ γ' r r' rL rU i j *ᵥ (1 : Fin N → ℝ)) p := by
  let Q₁ : Fin M → Fin N → ℝ := fun a q ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ a.1 < j.1),
      ((j.1 - a.1 : ℕ) : ℝ) * (blockColtBlock γ γ' r r' rL rU a j *ᵥ (1 : Fin N → ℝ)) q
  let Q₂ : Fin M → Fin N → ℝ := fun a q ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ a.1 < j.1),
      (blockColtBlock γ γ' r r' rL rU a j *ᵥ (1 : Fin N → ℝ)) q
  have haux : ∀ (k : ℕ) (hk : k < M),
      blockRowMassUpperAux γ γ' r r' rU k hk =
        (Q₁ ⟨M - 1 - k, by omega⟩, Q₂ ⟨M - 1 - k, by omega⟩) := by
    intro k; induction k with
    | zero =>
      intro hk
      have hemp : Finset.univ.filter (fun j : Fin M ↦ (⟨M - 1 - 0, by omega⟩ : Fin M).1 < j.1) =
          ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; change ¬ (M - 1 < j.1); omega
      rw [blockRowMassUpperAux]
      refine Prod.ext ?_ ?_ <;> (ext q; dsimp only [Q₁, Q₂]; rw [hemp, Finset.sum_empty]; rfl)
    | succ m ih =>
      intro hk
      have hprev := ih (by omega)
      let i₀ : Fin (M - 1) := ⟨M - 1 - (m + 1), by omega⟩
      let a₀ : Fin M := ⟨i₀.1, by omega⟩
      let a₁ : Fin M := ⟨i₀.1 + 1, by omega⟩
      have ha₀_eq : (⟨M - 1 - (m + 1), by omega⟩ : Fin M) = a₀ := Fin.ext rfl
      have ha₁_eq : (⟨M - 1 - m, by omega⟩ : Fin M) = a₁ :=
        Fin.ext (by change M - 1 - m = M - 1 - (m + 1) + 1; omega)
      rw [ha₁_eq] at hprev
      set s := Finset.univ.filter (fun j : Fin M ↦ a₁.1 < j.1)
      have ha₁_notMem : a₁ ∉ s := by simp [s, a₁]
      have hfilt : Finset.univ.filter (fun j : Fin M ↦ a₀.1 < j.1) = insert a₁ s := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s,
          Fin.ext_iff]; change i₀.1 < j.1 ↔ j.1 = i₀.1 + 1 ∨ i₀.1 + 1 < j.1; omega
      rw [blockRowMassUpperAux, ha₁_eq, hprev, cmv_eq_mulVec]
      refine Prod.ext ?_ ?_
      · ext q
        rw [ha₀_eq]; dsimp only [Q₁, Q₂]
        have hsub : a₁.1 - a₀.1 = 1 := by change i₀.1 + 1 - i₀.1 = 1; omega
        rw [hfilt, Finset.sum_insert ha₁_notMem, hsub, Nat.cast_one, one_mul, mul_add,
          Finset.mul_sum, Finset.mul_sum, add_comm ((blockColtBlock γ γ' r r' rL rU a₀ a₁ *ᵥ 1) q),
          ← add_assoc]
        congr 1
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have h1j : i₀.1 + 1 < j.1 := (Finset.mem_filter.mp hj).2
          have hmv : ((blockColtBlock γ γ' r r' rL rU a₀ j) *ᵥ (1 : Fin N → ℝ)) q =
              rU i₀ q * ((blockColtBlock γ γ' r r' rL rU a₁ j) *ᵥ (1 : Fin N → ℝ)) q := by
            change ((blockColtBlock γ γ' r r' rL rU ⟨i₀.1, by omega⟩ j) *ᵥ (1 : Fin N → ℝ)) q = _
            rw [blockColtBlock_pred_row γ γ' r r' rL rU i₀ j (by omega)]
            simp [Matrix.mulVec, dotProduct, Finset.mul_sum]; rfl
          have hdiff : j.1 - a₀.1 = (j.1 - a₁.1) + 1 := by
            change j.1 - i₀.1 = j.1 - (i₀.1 + 1) + 1; omega
          rw [hmv, hdiff, Nat.cast_add, Nat.cast_one]
          change rU i₀ q * (((j.1 - a₁.1 : ℕ) : ℝ) * (blockColtBlock γ γ' r r' rL rU a₁ j *ᵥ 1) q) +
              rU i₀ q * (blockColtBlock γ γ' r r' rL rU a₁ j *ᵥ 1) q =
            (((j.1 - a₁.1 : ℕ) : ℝ) + 1) * (rU i₀ q * (blockColtBlock γ γ' r r' rL rU a₁ j *ᵥ 1) q)
          ring
        · have hsucc := blockColtBlock_pred_row γ γ' r r' rL rU i₀ a₁ (by omega)
          change rU i₀ q * (coltMatrix (γ a₁) (γ' a₁) (r a₁) (r' a₁) *ᵥ 1) q =
            (blockColtBlock γ γ' r r' rL rU ⟨i₀.1, by omega⟩ a₁ *ᵥ 1) q
          rw [hsucc, blockColtBlock_diag]
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum]; rfl
      · ext q
        rw [ha₀_eq]; dsimp only [Q₂]
        rw [hfilt, Finset.sum_insert ha₁_notMem, mul_add, add_comm]
        have hsum : rU i₀ q * ∑ x ∈ s, (blockColtBlock γ γ' r r' rL rU a₁ x *ᵥ 1) q =
            ∑ x ∈ s, (blockColtBlock γ γ' r r' rL rU a₀ x *ᵥ 1) q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have h1j : i₀.1 + 1 < j.1 := (Finset.mem_filter.mp hj).2
          have hmv : ((blockColtBlock γ γ' r r' rL rU a₀ j) *ᵥ (1 : Fin N → ℝ)) q =
              rU i₀ q * ((blockColtBlock γ γ' r r' rL rU a₁ j) *ᵥ (1 : Fin N → ℝ)) q := by
            change ((blockColtBlock γ γ' r r' rL rU ⟨i₀.1, by omega⟩ j) *ᵥ (1 : Fin N → ℝ)) q = _
            rw [blockColtBlock_pred_row γ γ' r r' rL rU i₀ j (by omega)]
            simp [Matrix.mulVec, dotProduct, Finset.mul_sum]; rfl
          exact hmv.symm
        have hsingle : rU i₀ q * (coltMatrix (γ a₁) (γ' a₁) (r a₁) (r' a₁) *ᵥ 1) q =
            (blockColtBlock γ γ' r r' rL rU a₀ a₁ *ᵥ 1) q := by
          have hsucc := blockColtBlock_pred_row γ γ' r r' rL rU i₀ a₁
            (by change i₀.1 < i₀.1 + 1; omega)
          change rU i₀ q * (coltMatrix (γ a₁) (γ' a₁) (r a₁) (r' a₁) *ᵥ 1) q =
            (blockColtBlock γ γ' r r' rL rU ⟨i₀.1, by omega⟩ a₁ *ᵥ 1) q
          rw [hsucc, blockColtBlock_diag]
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum]; rfl
        rw [hsum, hsingle]
  have h := congrFun (congrArg Prod.fst (haux (M - 1 - i.1) (by omega))) p
  have hi : (⟨M - 1 - (M - 1 - i.1), by omega⟩ : Fin M) = i :=
    Fin.ext (by change M - 1 - (M - 1 - i.1) = i.1; omega)
  rwa [hi] at h

/-- Exact $O(MN)$ 2D Wasserstein-1 cost formula for a `blockColt` matrix against
`grid2DCost N M h₁ h₂`: decomposes the total inner product into the $O(MN)$ vertical 1D block CoLT
costs weighted by `blockVertWeight` plus the $O(MN)$ horizontal block-distance recurrences
`blockRowMassLowerAux` and `blockRowMassUpperAux`. -/
def blockColtCostInner {N M : ℕ} (h₁ h₂ : ℝ) (γ : Fin M → Fin N → ℝ)
    (γ' r : Fin M → Fin (N - 1) → ℝ) (r' : Fin M → Fin (N - 2) → ℝ)
    (rL rU : Fin (M - 1) → Fin N → ℝ) : ℝ :=
  let vertCost := ∑ j : Fin M, ∑ p : Fin N,
    blockVertWeight rL rU j p *
      (coltLowerRowCost h₁ (γ j) (r j) p + coltUpperRowCost h₁ (γ' j) (r' j) p)
  let horizCost := ∑ i : Fin M, ∑ p : Fin N,
    h₂ * ((blockRowMassLowerAux γ γ' r r' rL i.1 i.2).1 p +
      (blockRowMassUpperAux γ γ' r r' rU (M - 1 - i.1) (by omega)).1 p)
  vertCost + horizCost

/-- Exact identity `⟪grid2DCost N M h₁ h₂, blockColt γ γ' r r' rL rU⟫_ℝ =
blockColtCostInner h₁ h₂ γ γ' r r' rL rU` for all `N, M : ℕ` and `h₁, h₂ ≥ 0`. -/
theorem blockColtCostInner_eq {N M : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (γ : Fin M → Fin N → ℝ) (γ' r : Fin M → Fin (N - 1) → ℝ) (r' : Fin M → Fin (N - 2) → ℝ)
    (rL rU : Fin (M - 1) → Fin N → ℝ) :
    ⟪grid2DCost N M h₁ h₂, blockColt γ γ' r r' rL rU⟫_ℝ =
      blockColtCostInner h₁ h₂ γ γ' r r' rL rU := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Fintype.sum_prod_type, grid2DCost_apply_nat_of_nonneg N M hh₁ hh₂, blockColt_def,
    blockMat_apply, add_mul, Finset.sum_add_distrib]
  rw [blockColtCostInner]
  congr 1
  · calc
      ∑ i : Fin M, ∑ p : Fin N, ∑ j : Fin M, ∑ q : Fin N,
          ((max p.1 q.1 - min p.1 q.1 : ℕ) : ℝ) * h₁ * blockColtBlock γ γ' r r' rL rU i j p q
        = ∑ i : Fin M, ∑ j : Fin M, ∑ p : Fin N, ∑ q : Fin N,
            ((max p.1 q.1 - min p.1 q.1 : ℕ) : ℝ) * h₁ *
              blockColtBlock γ γ' r r' rL rU i j p q := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ j : Fin M, ∑ i : Fin M, ∑ p : Fin N, ∑ q : Fin N,
            ((max p.1 q.1 - min p.1 q.1 : ℕ) : ℝ) * h₁ * blockColtBlock γ γ' r r' rL rU i j p q :=
            Finset.sum_comm
      _ = ∑ j : Fin M, ∑ p : Fin N, ∑ i : Fin M, ∑ q : Fin N,
            ((max p.1 q.1 - min p.1 q.1 : ℕ) : ℝ) * h₁ *
              blockColtBlock γ γ' r r' rL rU i j p q := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ j : Fin M, ∑ p : Fin N,
            blockVertWeight rL rU j p *
              (coltLowerRowCost h₁ (γ j) (r j) p + coltUpperRowCost h₁ (γ' j) (r' j) p) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
            rw [blockVertWeight_eq_sum, Finset.sum_mul,
              coltLowerRowCost_eq_sum hh₁ (γ j) (γ' j) (r j) (r' j) p,
              coltUpperRowCost_eq_sum hh₁ (γ j) (γ' j) (r j) (r' j) p]
            have hdisj : Disjoint (Finset.univ.filter (fun q : Fin N ↦ q.1 ≤ p.1))
                (Finset.univ.filter (fun q : Fin N ↦ p.1 < q.1)) :=
              Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ absurd h1 (not_le_of_gt h2)
            have hunion : Finset.univ.filter (fun q : Fin N ↦ q.1 ≤ p.1) ∪
                Finset.univ.filter (fun q : Fin N ↦ p.1 < q.1) = Finset.univ := by
              ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                iff_true]
              omega
            rw [← Finset.sum_union hdisj, hunion]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rcases le_or_gt j i with hji | hij
            · rw [blockColtBlock_of_le _ _ _ _ _ _ hji, ite_eq_left_iff.mpr (fun h ↦ absurd hji h)]
              simp only [Matrix.diagonal_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [grid1DCost_apply_nat_of_nonneg N hh₁ p q]; ring
            · rw [blockColtBlock_of_lt _ _ _ _ _ _ hij,
                ite_eq_right_iff.mpr (fun h ↦ absurd h hij.not_ge)]
              simp only [Matrix.diagonal_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [grid1DCost_apply_nat_of_nonneg N hh₁ p q]; ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      ∑ p : Fin N, ∑ j : Fin M, ∑ q : Fin N,
          ((max i.1 j.1 - min i.1 j.1 : ℕ) : ℝ) * h₂ * blockColtBlock γ γ' r r' rL rU i j p q
        = ∑ p : Fin N, ∑ j : Fin M, ∑ q : Fin N,
            ((max i.1 j.1 - min i.1 j.1 : ℕ) : ℝ) * h₂ * blockColtBlock γ γ' r r' rL rU i j p q :=
            rfl
      _ = ∑ p : Fin N, h₂ * ((blockRowMassLowerAux γ γ' r r' rL i.1 i.2).1 p +
            (blockRowMassUpperAux γ γ' r r' rU (M - 1 - i.1) (by omega)).1 p) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [blockRowMassLower_eq_sum γ γ' r r' rL rU i p,
            blockRowMassUpper_eq_sum γ γ' r r' rL rU i p, mul_add, Finset.mul_sum, Finset.mul_sum]
          have hdisj : Disjoint (Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ i.1))
              (Finset.univ.filter (fun j : Fin M ↦ i.1 < j.1)) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ absurd h1 (not_le_of_gt h2)
          have hunion : Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ i.1) ∪
              Finset.univ.filter (fun j : Fin M ↦ i.1 < j.1) = Finset.univ := by
            ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true]
            omega
          have hL : ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ i.1),
              h₂ * (((i.1 - j.1 : ℕ) : ℝ) * (blockColtBlock γ γ' r r' rL rU i j *ᵥ 1) p) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ i.1),
                ∑ q : Fin N, ((max i.1 j.1 - min i.1 j.1 : ℕ) : ℝ) * h₂ *
                  blockColtBlock γ γ' r r' rL rU i j p q := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hji : j.1 ≤ i.1 := (Finset.mem_filter.mp hj).2
            rw [max_eq_left hji, min_eq_right hji]
            simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ by ring
          have hU : ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i.1 < j.1),
              h₂ * (((j.1 - i.1 : ℕ) : ℝ) * (blockColtBlock γ γ' r r' rL rU i j *ᵥ 1) p) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i.1 < j.1),
                ∑ q : Fin N, ((max i.1 j.1 - min i.1 j.1 : ℕ) : ℝ) * h₂ *
                  blockColtBlock γ γ' r r' rL rU i j p q := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hij : i.1 < j.1 := (Finset.mem_filter.mp hj).2
            rw [max_eq_right hij.le, min_eq_left hij.le]
            simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ by ring
          rw [hL, hU, ← Finset.sum_union hdisj, hunion]

/-- Total $O(MN)$ 2D Wasserstein-1 cost computed from the final `FS2State2D N M` after `t` outer
iterations with grid spacings `h₁, h₂`. -/
noncomputable def fs2Cost2D (N M : ℕ) (u v : Fin M × Fin N → ℝ) (h₁ h₂ δ : ℝ) (L t : ℕ) : ℝ :=
  let s := fs2Run2D N M u v h₁ h₂ δ L t
  blockColtCostInner h₁ h₂ s.γ s.γ' s.r s.r' s.rL s.rU

/-- Exact equivalence between the $O(MN)$ 2D FS-2 transport cost `fs2Cost2D` and the 2D IPOT
Frobenius inner product `⟪grid2DCost N M h₁ h₂, (ipotRun u v (grid2DKernel N M h₁ h₂ δ) L t).Γ⟫_ℝ`
for every iteration `t` and every `h₁, h₂ ≥ 0`. -/
theorem fs2Cost2D_eq_ipotRun {N M : ℕ} [NeZero N] [NeZero M] {u v : Fin M × Fin N → ℝ}
    (hu : ∀ a, 0 < u a) (hv : ∀ b, 0 < v b) {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (δ : ℝ) (L t : ℕ) :
    fs2Cost2D N M u v h₁ h₂ δ L t =
      ⟪grid2DCost N M h₁ h₂, (ipotRun u v (grid2DKernel N M h₁ h₂ δ) L t).Γ⟫_ℝ := by
  have heq := (fs2Run2D_eq_ipotRun hu hv h₁ h₂ δ L t).2.2.1
  rw [fs2Cost2D, ← blockColtCostInner_eq hh₁ hh₂, ← fs2StateMatrix2D_def, heq]

/-! ### Joint non-vacuity witness -/

/-- Joint non-vacuity witness on a $3 \times 2$ 2D grid (`N = 2, M = 3`) with asymmetric
probability distributions `u ≠ v` and distinct positive spacings `h₁ = 1 / 2`, `h₂ = 1 / 3`:
`fs2Run2D` matches `ipotRun` identically in `φ`, `ψ`, `Γ`, `Γᵀ`, and 2D Wasserstein-1 cost, and
preserves exact row marginals. -/
theorem exists_fs2_2D_witness :
    let u : Fin 3 × Fin 2 → ℝ := fun a ↦ (a.1.1 + a.2.1 + 1 : ℕ) / (15 : ℝ)
    let v : Fin 3 × Fin 2 → ℝ := fun b ↦ (3 - b.1.1 + b.2.1 : ℕ) / (15 : ℝ)
    let fs := fs2Run2D 2 3 u v (1 / 2) (1 / 3) 1 2 2
    let ip := ipotRun u v (grid2DKernel 2 3 (1 / 2) (1 / 3) 1) 2 2
    IsProbVec u ∧ IsProbVec v ∧
      fs.φ = ip.φ ∧ fs.ψ = ip.ψ ∧ fs2StateMatrix2D fs = ip.Γ ∧
      fs2Cost2D 2 3 u v (1 / 2) (1 / 3) 1 2 2 = ⟪grid2DCost 2 3 (1 / 2) (1 / 3), ip.Γ⟫_ℝ ∧
      fs2StateMatrix2D fs *ᵥ 1 = u := by
  intro u v fs ip
  have hu0 : ∀ a : Fin 3 × Fin 2, 0 ≤ u a := fun a ↦ by positivity
  have hv0 : ∀ b : Fin 3 × Fin 2, 0 ≤ v b := fun b ↦ by positivity
  have hu_pos : ∀ a : Fin 3 × Fin 2, 0 < u a := fun a ↦ by
    dsimp only [u]; positivity
  have hv_pos : ∀ b : Fin 3 × Fin 2, 0 < v b := fun b ↦ by
    rcases b with ⟨⟨i, hi⟩, ⟨p, hp⟩⟩
    dsimp only [v]
    have : 0 < 3 - i + p := by omega
    positivity
  have hu_prob : IsProbVec u := (isProbVec_iff u).mpr ⟨hu0, by
    simp only [u, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num⟩
  have hv_prob : IsProbVec v := (isProbVec_iff v).mpr ⟨hv0, by
    simp only [v, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num⟩
  have hrun := fs2Run2D_eq_ipotRun hu_pos hv_pos (1 / 2) (1 / 3) 1 2 2
  have hcost := fs2Cost2D_eq_ipotRun hu_pos hv_pos
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 3) 1 2 2
  have hmarg := ipotRun_Γ_mulVec_one hu_pos hv_pos (grid2DKernel_pos 2 3 (1 / 2) (1 / 3) 1)
    (L := 2) (t := 2) (by decide) (by decide)
  exact ⟨hu_prob, hv_prob, hrun.1, hrun.2.1, hrun.2.2.1, hcost, hrun.2.2.1.symm ▸ hmarg⟩

end Papers.arxiv_2206_09049
