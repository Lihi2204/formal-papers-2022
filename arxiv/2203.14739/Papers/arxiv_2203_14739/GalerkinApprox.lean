module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Larkin, "Global Regular Solutions for
   the Multi-dimensional Kuramoto-Sivashinsky Equation posed on Smooth Domains",
   arXiv:2203.14739v1, https://arxiv.org/abs/2203.14739. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14739.SolutionDefs

import PaperLib.Analysis.ODE.VariableGronwall
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Galerkin ODE Approximations and A Priori Estimate I for the Multi-dimensional K–S System

This module constructs the finite-dimensional Dirichlet–Navier Galerkin approximations and proves
Estimate I in Theorem 3.1 of N. A. Larkin (`arXiv:2203.14739v1`) under standard Lean axioms:

1. **Modal initial-data projection** (`galerkinInitialApprox`,
   `norm_weakLaplacian_galerkinInitialApprox_sq_le`, `tendsto_galerkinInitialApprox_h2`):
   projects $u_0 \in (W^{2,2}(\Omega) \cap H^1_0(\Omega))^n$ onto the first $N$ smooth Dirichlet
   Laplacian eigenfunctions of `PDE.DirichletEigenbasis`, proving Bessel monotonicity
   $\|\Delta_w u^N(0)\|_{L^2}^2 \le \|\Delta_w u_0\|_{L^2}^2$ and $W^{2,2}(\Omega)$ convergence.
2. **Global unclamped Galerkin ODE trajectories and Estimate I** (`GalerkinApproxSequence`,
   `exists_galerkinApproxSequence`): solves the $N$-mode Galerkin ODE via a radially clamped
   Lipschitz vector field on $\mathbb{R}^{n \times N}$ (`ODE.globalSolution`), establishes
   `(3.12)`–`(3.15)` via degree-$2$ homogeneity of the convective nonlinearity, applies the
   small-data barrier `(3.10)` (with canonical `navierSupConst`) to keep the trajectory unclamped
   for all $t \ge 0$, and proves exponential decay `(3.11)` / `(3.16)`, the dissipation bound
   `(3.17)` with constant $2/\theta$, and $N$-independent bounds in $L^\infty(\mathbb{R}^+;
   W^{2,2})$, $L^2(\mathbb{R}^+; W^{4,2})$, and $L^2(\mathbb{R}^+; L^2)$.
3. **Smooth-domain inhabitation** (`exists_unitBall_galerkinApproxSequence`): instantiates
   `GalerkinApproxSequence` with nonzero initial data on $B(0, 1) \subset \mathbb{R}^n$
   ($2 \le n \le 7$).

## Main declarations

* `Papers.arxiv_2203_14739.galerkinInitialApprox`
* `Papers.arxiv_2203_14739.norm_weakLaplacian_galerkinInitialApprox_sq_le`
* `Papers.arxiv_2203_14739.tendsto_galerkinInitialApprox_h2`
* `Papers.arxiv_2203_14739.GalerkinApproxSequence`
* `Papers.arxiv_2203_14739.exists_galerkinApproxSequence`
* `Papers.arxiv_2203_14739.exists_unitBall_galerkinApproxSequence`

## Source correspondence

* Source file: `main.tex` (Section 3, Theorem 3.1 / Estimate I,
  lines 279–348).

## Formalization notes

* In `main.tex` lines 284, 288–289, the basis index is printed as $w_j(x)$ instead of $w_k(x)$.
* In `(3.11)` (`main.tex` line 299), $+2\|\Delta^2 u\| \|\Delta u_j\|$ stands for the signed inner
  product $+2(\Delta u_j, \Delta^2 u_j)$, bounded via $2|(\Delta u_j, \Delta^2 u_j)| \le
  \frac{2}{a}\|\Delta^2 u_j\|^2$ to obtain `(3.12)`.
* On `main.tex` line 315, $2\theta \sum_{j=1}^n \|\Delta^2 u_j\|$ omits the exponent $2$, and on
  line 341 `(3.22)` refers back to `(3.13)` (giving `(3.17)` with $C = 2/\theta$).
-/

public section

noncomputable section

namespace Papers.arxiv_2203_14739

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Real Topology ZeroAtInfty

private abbrev ModalSpace (n N : ℕ) : Type := EuclideanSpace ℝ (Fin n × Fin N)

/-! ### 1. Modal Basis Lifts and Initial-Data Projection -/

section ModalAndInitial

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
  (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne)

private lemma orthonormal_basis_fin (N : ℕ) : Orthonormal ℝ (fun k : Fin N ↦ D.basis k.1) :=
  D.basis.orthonormal.comp Fin.val Fin.val_injective

private lemma inner_sum_basis_fin {N : ℕ} (c : Fin N → ℝ) {k₀ : ℕ} (hk₀ : k₀ < N) :
    ⟪∑ k : Fin N, c k • D.basis k.1, D.basis k₀⟫_ℝ = c ⟨k₀, hk₀⟩ := by
  rw [sum_inner]
  have hterm : ∀ k : Fin N,
      ⟪c k • D.basis k.1, D.basis k₀⟫_ℝ = if k = ⟨k₀, hk₀⟩ then c k else 0 := fun k ↦ by
    rw [real_inner_smul_left]
    by_cases hk : k = ⟨k₀, hk₀⟩
    · subst hk; simp [D.basis.orthonormal.1 k₀]
    · simp [hk, D.basis.orthonormal.2 (fun hval ↦ hk (Fin.ext hval))]
  simp_rw [hterm]; simp

private lemma norm_sq_sum_basis_fin {N : ℕ} (c : Fin N → ℝ) :
    ‖∑ k : Fin N, c k • D.basis k.1‖ ^ 2 = ∑ k : Fin N, (c k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [real_inner_smul_right, inner_sum_basis_fin D c k.2, sq]

private def modalLiftWkp4 (N : ℕ) (j : Fin n) : ModalSpace n N →L[ℝ] TauCeti.Wkp volume Ω 2 4 :=
  ∑ k : Fin N, (EuclideanSpace.proj (𝕜 := ℝ) (j, k)).smulRight (D.eigfunWkp 4 k.1)

private def modalLiftLp (N : ℕ) (j : Fin n) :
    ModalSpace n N →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  ∑ k : Fin N, (EuclideanSpace.proj (𝕜 := ℝ) (j, k)).smulRight (D.basis k.1)

private lemma modalLiftWkp4_apply (N : ℕ) (j : Fin n) (x : ModalSpace n N) :
    modalLiftWkp4 D N j x = ∑ k : Fin N, x (j, k) • D.eigfunWkp 4 k.1 := by simp [modalLiftWkp4]

private lemma modalLiftLp_apply (N : ℕ) (j : Fin n) (x : ModalSpace n N) :
    modalLiftLp D N j x = ∑ k : Fin N, x (j, k) • D.basis k.1 := by simp [modalLiftLp]

private lemma value_modalLiftWkp4 (N : ℕ) (j : Fin n) (x : ModalSpace n N) :
    TauCeti.Wkp.value 4 (modalLiftWkp4 D N j x) = modalLiftLp D N j x := by
  rw [modalLiftWkp4_apply, modalLiftLp_apply, ← TauCeti.Wkp.valueL_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, TauCeti.Wkp.valueL_apply, D.value_eigfunWkp]

private lemma firstOrder_modalLiftWkp4_mem_w1p0 (N : ℕ) (j : Fin n) (x : ModalSpace n N) :
    TauCeti.Wkp.firstOrder 3 (modalLiftWkp4 D N j x) ∈ TauCeti.w1p0Submodule volume Ω 2 := by
  rw [modalLiftWkp4_apply, ← TauCeti.Wkp.firstOrderL_apply, map_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [map_smul, TauCeti.Wkp.firstOrderL_apply]
  exact Submodule.smul_mem _ _ (D.firstOrder_eigfunWkp_mem_w1p0 3 k.1)

private lemma weakLaplacianWkpL_modalLiftWkp4 (N : ℕ) (j : Fin n) (x : ModalSpace n N) :
    PDE.weakLaplacianWkpL 2 (modalLiftWkp4 D N j x) =
      ∑ k : Fin N, (-(D.eigval k.1 * x (j, k))) • D.eigfunWkp 2 k.1 := by
  rw [modalLiftWkp4_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, D.weakLaplacianWkpL_eigfunWkp 2 k.1, smul_smul]; congr 1; ring

private lemma lowerOrder_weakLaplacian_modalLiftWkp4_mem_w1p0
    (N : ℕ) (j : Fin n) (x : ModalSpace n N) :
    TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 (modalLiftWkp4 D N j x)) ∈
      TauCeti.w1p0Submodule volume Ω 2 := by
  rw [weakLaplacianWkpL_modalLiftWkp4, ← TauCeti.Wkp.lowerOrderL_apply, map_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [map_smul, TauCeti.Wkp.lowerOrderL_apply, ← TauCeti.Wkp.firstOrder_one]
  exact Submodule.smul_mem _ _ (D.firstOrder_eigfunWkp_mem_w1p0 1 k.1)

private lemma value_weakLaplacian_modalLiftWkp4 (N : ℕ) (j : Fin n) (x : ModalSpace n N) :
    TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (modalLiftWkp4 D N j x)) =
      ∑ k : Fin N, (-(D.eigval k.1 * x (j, k))) • D.basis k.1 := by
  rw [weakLaplacianWkpL_modalLiftWkp4, ← TauCeti.Wkp.valueL_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, TauCeti.Wkp.valueL_apply, D.value_eigfunWkp]

private lemma bilaplacian_modalLiftWkp4 (N : ℕ) (j : Fin n) (x : ModalSpace n N) :
    TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (modalLiftWkp4 D N j x)) =
      ∑ k : Fin N, ((D.eigval k.1) ^ 2 * x (j, k)) • D.basis k.1 := by
  rw [weakLaplacianWkpL_modalLiftWkp4, ← PDE.weakLaplacianWkpL_zero, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, D.weakLaplacianWkpL_eigfunWkp 0 k.1, smul_smul,
    (TauCeti.Wkp.value_zero _).symm.trans (D.value_eigfunWkp 0 k.1)]
  congr 1; ring

private lemma norm_sq_weakLaplacian_modalLiftWkp4 (N : ℕ) (j : Fin n) (x : ModalSpace n N) :
    ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (modalLiftWkp4 D N j x))‖ ^ 2 =
      ∑ k : Fin N, (D.eigval k.1 * x (j, k)) ^ 2 := by
  rw [value_weakLaplacian_modalLiftWkp4, norm_sq_sum_basis_fin]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_sq_bilaplacian_modalLiftWkp4 (N : ℕ) (j : Fin n) (x : ModalSpace n N) :
    ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (modalLiftWkp4 D N j x))‖ ^ 2 =
      ∑ k : Fin N, ((D.eigval k.1) ^ 2 * x (j, k)) ^ 2 := by
  rw [bilaplacian_modalLiftWkp4, norm_sq_sum_basis_fin]

/-- The `N`-mode Dirichlet eigenfunction truncation of initial data `u₀ : Fin n → W^{2,2}(Ω)` in
`W^{4,2}(Ω)`, defined componentwise by `∑ k < N, ⟪u₀ j, φ_k⟫_{L²(Ω)} φ_k`. -/
def galerkinInitialApprox (u₀ : Fin n → TauCeti.Wkp volume Ω 2 2) (N : ℕ) (j : Fin n) :
    TauCeti.Wkp volume Ω 2 4 :=
  ∑ k ∈ Finset.range N, ⟪TauCeti.Wkp.value 2 (u₀ j), D.basis k⟫_ℝ • D.eigfunWkp 4 k

@[simp]
theorem galerkinInitialApprox_zero (u₀ : Fin n → TauCeti.Wkp volume Ω 2 2) (j : Fin n) :
    galerkinInitialApprox D u₀ 0 j = 0 := by simp [galerkinInitialApprox]

private def initialModalPoint (u₀ : Fin n → TauCeti.Wkp volume Ω 2 2) (N : ℕ) : ModalSpace n N :=
  WithLp.toLp 2 fun p : Fin n × Fin N ↦ ⟪TauCeti.Wkp.value 2 (u₀ p.1), D.basis p.2.1⟫_ℝ

private lemma modalLiftWkp4_initialModalPoint
    (u₀ : Fin n → TauCeti.Wkp volume Ω 2 2) (N : ℕ) (j : Fin n) :
    modalLiftWkp4 D N j (initialModalPoint D u₀ N) = galerkinInitialApprox D u₀ N j := by
  rw [modalLiftWkp4_apply, galerkinInitialApprox, ← Fin.sum_univ_eq_sum_range]; rfl

private lemma inner_weakLaplacianL_basis_eq {v : TauCeti.Wkp volume Ω 2 2}
    (hv : TauCeti.Wkp.firstOrder 1 v ∈ TauCeti.w1p0Submodule volume Ω 2) (k : ℕ) :
    ⟪D.basis k, TauCeti.Wkp.weakLaplacianL v⟫_ℝ =
      -(D.eigval k * ⟪TauCeti.Wkp.value 2 v, D.basis k⟫_ℝ) := by
  let v₀ : TauCeti.W1p0 volume Ω 2 :=
    ⟨TauCeti.Wkp.lowerOrder 1 v, by rwa [← TauCeti.Wkp.firstOrder_one]⟩
  calc ⟪D.basis k, TauCeti.Wkp.weakLaplacianL v⟫_ℝ
      = ⟪TauCeti.Wkp.weakLaplacianL v,
          TauCeti.W1p.value (D.eigfunW1 k : TauCeti.W1p volume Ω 2)⟫_ℝ := by
        rw [real_inner_comm, D.basis_val k]
    _ = -⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 v),
          TauCeti.W1p.gradient (D.eigfunW1 k : TauCeti.W1p volume Ω 2)⟫_ℝ :=
        PDE.inner_weakLaplacianL_value_eq_neg_inner_gradient v (D.eigfunW1 k)
    _ = -(D.eigval k * ⟪TauCeti.Wkp.value 2 v, D.basis k⟫_ℝ) := by
        rw [real_inner_comm, D.eigfun_weak_inner k v₀]
        change -(D.eigval k * ⟪D.basis k, TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 v)⟫_ℝ) = _
        rw [TauCeti.Wkp.value_lowerOrder_one, real_inner_comm]

/-- Bessel monotonicity of the weak Laplacian `L²(Ω)` norm for `galerkinInitialApprox`: for every
truncation order `N` and component `j`,
`‖Δ_w (galerkinInitialApprox D u₀ N j)‖_{L²(Ω)}² ≤ ‖Δ_w (u₀ j)‖_{L²(Ω)}²`. -/
theorem norm_weakLaplacian_galerkinInitialApprox_sq_le {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    (hu₀_bc : ∀ j, TauCeti.Wkp.firstOrder 1 (u₀ j) ∈ TauCeti.w1p0Submodule volume Ω 2)
    (N : ℕ) (j : Fin n) :
    ‖TauCeti.Wkp.value 2
        (PDE.weakLaplacianWkpL 2 (galerkinInitialApprox D u₀ N j))‖ ^ 2 ≤
      ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 := by
  rw [← modalLiftWkp4_initialModalPoint, norm_sq_weakLaplacian_modalLiftWkp4]
  have hterm : ∀ k : Fin N, (D.eigval k.1 * (initialModalPoint D u₀ N) (j, k)) ^ 2 =
      ‖⟪D.basis k.1, TauCeti.Wkp.weakLaplacianL (u₀ j)⟫_ℝ‖ ^ 2 := fun k ↦ by
    rw [inner_weakLaplacianL_basis_eq D (hu₀_bc j) k.1, Real.norm_eq_abs, sq_abs]
    change (D.eigval k.1 * ⟪TauCeti.Wkp.value 2 (u₀ j), D.basis k.1⟫_ℝ) ^ 2 = _; ring
  simp_rw [hterm]
  exact Orthonormal.sum_inner_products_le _ (orthonormal_basis_fin D N)

/-- Strong `W^{2,2}(Ω)` convergence of `galerkinInitialApprox D u₀ N j` to `u₀ j` as `N → ∞`
whenever `u₀ j ∈ W^{2,2}(Ω) ∩ H¹₀(Ω)`. -/
theorem tendsto_galerkinInitialApprox_h2 {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    (hu₀_bc : ∀ j, TauCeti.Wkp.firstOrder 1 (u₀ j) ∈ TauCeti.w1p0Submodule volume Ω 2)
    (j : Fin n) :
    Tendsto (fun N ↦
        TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) (galerkinInitialApprox D u₀ N j))
      atTop (𝓝 (u₀ j)) := by
  obtain ⟨C₂, _, hC₂⟩ := PDE.exists_norm_wkp_two_le_norm_weakLaplacian hn hΩ
  let w : ℕ → TauCeti.Wkp volume Ω 2 2 := fun N ↦
    TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) (galerkinInitialApprox D u₀ N j)
  have hlap_tend : Tendsto (fun N ↦ TauCeti.Wkp.weakLaplacianL (w N)) atTop
      (𝓝 (TauCeti.Wkp.weakLaplacianL (u₀ j))) :=
    (D.basis.hasSum_repr (TauCeti.Wkp.weakLaplacianL (u₀ j))).tendsto_sum_nat.congr fun N ↦ by
      rw [← PDE.value_weakLaplacianWkpL 2, ← modalLiftWkp4_initialModalPoint,
        value_weakLaplacian_modalLiftWkp4, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [HilbertBasis.repr_apply_apply, inner_weakLaplacianL_basis_eq D (hu₀_bc j) k.1]; rfl
  have hnorm_lap : Tendsto (fun N ↦ ‖TauCeti.Wkp.weakLaplacianL (w N - u₀ j)‖) atTop (𝓝 0) := by
    simpa only [map_sub] using tendsto_iff_norm_sub_tendsto_zero.mp hlap_tend
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (Eventually.of_forall fun N ↦ ?_)
    (by simpa only [mul_zero] using hnorm_lap.const_mul C₂)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine hC₂ (w N - u₀ j) ?_
  rw [← TauCeti.Wkp.lowerOrderL_apply, map_sub, TauCeti.Wkp.lowerOrderL_apply,
    TauCeti.Wkp.lowerOrderL_apply]
  refine Submodule.sub_mem _ ?_ (by rw [← TauCeti.Wkp.firstOrder_one]; exact hu₀_bc j)
  have hfo : TauCeti.Wkp.lowerOrder 1 (w N) =
      TauCeti.Wkp.firstOrder 3 (galerkinInitialApprox D u₀ N j) := by
    apply TauCeti.W1p.ext_value
    rw [TauCeti.Wkp.value_lowerOrder_one, TauCeti.Wkp.value_lowerOrderIter,
      TauCeti.Wkp.value_firstOrder]
  rw [hfo, ← modalLiftWkp4_initialModalPoint]
  exact firstOrder_modalLiftWkp4_mem_w1p0 D N j _

end ModalAndInitial

/-! ### 2. Radially Clamped Galerkin Vector Field and Global Lipschitz Continuity -/

section ClampedVectorField

private def radialClampFactor (M : ℝ) {n N : ℕ} (x : ModalSpace n N) : ℝ := min 1 (M / ‖x‖)

private def radialClamp (M : ℝ) {n N : ℕ} (x : ModalSpace n N) : ModalSpace n N :=
  radialClampFactor M x • x

private lemma radialClamp_eq_self {M : ℝ} {n N : ℕ} {x : ModalSpace n N} (hx : ‖x‖ ≤ M) :
    radialClamp M x = x := by
  rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hpos
  · rw [norm_eq_zero.mp h0.symm, radialClamp, smul_zero]
  · rw [radialClamp, radialClampFactor, min_eq_left ((one_le_div hpos).mpr hx), one_smul]

private lemma norm_radialClamp_le {M : ℝ} (hM : 0 < M) {n N : ℕ} (x : ModalSpace n N) :
    ‖radialClamp M x‖ ≤ M := by
  rcases le_or_gt ‖x‖ M with hle | hgt
  · rwa [radialClamp_eq_self hle]
  · have hpos : 0 < ‖x‖ := hM.trans hgt
    rw [radialClamp, radialClampFactor, min_eq_right ((div_le_one hpos).mpr hgt.le), norm_smul,
      Real.norm_eq_abs, abs_of_pos (div_pos hM hpos), div_mul_cancel₀ M hpos.ne']

private lemma norm_radialClamp_sub_le_of_le {M : ℝ} (hM : 0 < M) {n N : ℕ}
    {x y : ModalSpace n N} (hxy : ‖x‖ ≤ ‖y‖) :
    ‖radialClamp M x - radialClamp M y‖ ≤ 2 * ‖x - y‖ := by
  rcases le_or_gt ‖y‖ M with hyM | hMy
  · rw [radialClamp_eq_self (hxy.trans hyM), radialClamp_eq_self hyM]
    linarith [norm_nonneg (x - y)]
  · have hy_pos : 0 < ‖y‖ := hM.trans hMy
    have hdiv_y : M / ‖y‖ ≤ 1 := (div_le_one hy_pos).mpr hMy.le
    have hcy : radialClamp M y = (M / ‖y‖) • y := by
      rw [radialClamp, radialClampFactor, min_eq_right hdiv_y]
    have htri := norm_sub_norm_le y x; rw [norm_sub_rev] at htri
    rcases le_or_gt ‖x‖ M with hxM | hMx
    · rw [radialClamp_eq_self hxM, hcy]
      have hsplit : x - (M / ‖y‖) • y = (x - y) + (1 - M / ‖y‖) • y := by
        rw [sub_smul, one_smul]; abel
      have h1 : ‖(1 - M / ‖y‖) • y‖ = ‖y‖ - M := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hdiv_y),
          sub_mul, one_mul, div_mul_cancel₀ M hy_pos.ne']
      exact (hsplit ▸ norm_add_le _ _).trans (by linarith)
    · have hx_pos : 0 < ‖x‖ := hM.trans hMx
      have hdiv_x : M / ‖x‖ ≤ 1 := (div_le_one hx_pos).mpr hMx.le
      rw [radialClamp, radialClampFactor, min_eq_right hdiv_x, hcy]
      have hsplit : (M / ‖x‖) • x - (M / ‖y‖) • y =
          (M / ‖x‖) • (x - y) + (M / ‖x‖ - M / ‖y‖) • y := by rw [smul_sub, sub_smul]; abel
      have h1 : ‖(M / ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hM hx_pos)]
        exact (mul_le_mul_of_nonneg_right hdiv_x (norm_nonneg _)).trans_eq (one_mul _)
      have h2 : ‖(M / ‖x‖ - M / ‖y‖) • y‖ ≤ ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left hM.le hx_pos hxy)), sub_mul,
          div_mul_cancel₀ M hy_pos.ne',
          show M / ‖x‖ * ‖y‖ - M = (M / ‖x‖) * (‖y‖ - ‖x‖) by field_simp [hx_pos.ne']]
        exact (mul_le_mul_of_nonneg_right hdiv_x (sub_nonneg.mpr hxy)).trans (by linarith)
      exact (hsplit ▸ norm_add_le _ _).trans (by linarith)

private lemma lipschitzWith_radialClamp {M : ℝ} (hM : 0 < M) (n N : ℕ) :
    LipschitzWith 2 (radialClamp M : ModalSpace n N → ModalSpace n N) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact norm_radialClamp_sub_le_of_le hM hxy
  · rw [norm_sub_rev (radialClamp M x), norm_sub_rev x y]
    exact norm_radialClamp_sub_le_of_le hM hyx

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
  (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne)

private def galerkinLin (N : ℕ) : ModalSpace n N →L[ℝ] ModalSpace n N :=
  ∑ p : Fin n × Fin N, (-((D.eigval p.2.1) ^ 2 - D.eigval p.2.1)) •
    (EuclideanSpace.proj (𝕜 := ℝ) p).smulRight (EuclideanSpace.single p 1)

private lemma galerkinLin_apply (N : ℕ) (x : ModalSpace n N) (j : Fin n) (k : Fin N) :
    galerkinLin D N x (j, k) = -((D.eigval k.1) ^ 2 - D.eigval k.1) * x (j, k) := by
  simp [galerkinLin, Pi.single_apply]

private def galerkinNonlin (hn7 : n ≤ 7) (N : ℕ) (x : ModalSpace n N) : ModalSpace n N :=
  WithLp.toLp 2 fun p : Fin n × Fin N ↦
    -⟪ksNonlinearityLp hn hn7 hΩ (fun i ↦ modalLiftWkp4 D N i x) p.1, D.basis p.2.1⟫_ℝ

private lemma galerkinNonlin_apply (hn7 : n ≤ 7) (N : ℕ) (x : ModalSpace n N) (j : Fin n)
    (k : Fin N) :
    galerkinNonlin D hn7 N x (j, k) =
      -⟪ksNonlinearityLp hn hn7 hΩ (fun i ↦ modalLiftWkp4 D N i x) j, D.basis k.1⟫_ℝ := rfl

private def galerkinUnclamped (hn7 : n ≤ 7) (N : ℕ) (x : ModalSpace n N) : ModalSpace n N :=
  galerkinLin D N x + galerkinNonlin D hn7 N x

private def modalResidualLp (hn7 : n ≤ 7) (N : ℕ) (x : ModalSpace n N) (j : Fin n) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (modalLiftWkp4 D N j x)) +
    TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (modalLiftWkp4 D N j x)) +
    ksNonlinearityLp hn hn7 hΩ (fun i ↦ modalLiftWkp4 D N i x) j

private lemma inner_modalResidualLp_basis (hn7 : n ≤ 7) (N : ℕ) (x : ModalSpace n N)
    (j : Fin n) (k : Fin N) :
    ⟪modalResidualLp D hn7 N x j, D.basis k.1⟫_ℝ = -galerkinUnclamped D hn7 N x (j, k) := by
  rw [modalResidualLp, inner_add_left, inner_add_left,
    bilaplacian_modalLiftWkp4, inner_sum_basis_fin D _ k.2,
    value_weakLaplacian_modalLiftWkp4, inner_sum_basis_fin D _ k.2]
  change _ = -(galerkinLin D N x (j, k) + galerkinNonlin D hn7 N x (j, k))
  rw [galerkinLin_apply, galerkinNonlin_apply]; ring

private lemma abs_zeroAtInfty_le_norm (φ : C₀(EuclideanSpace ℝ (Fin n), ℝ))
    (z : EuclideanSpace ℝ (Fin n)) : |φ z| ≤ ‖φ‖ :=
  (Real.norm_eq_abs _).symm.trans_le
    ((φ.toBCF.norm_coe_le_norm z).trans_eq ZeroAtInftyContinuousMap.norm_toBCF_eq_norm)

private lemma galerkinNonlin_smul (hn7 : n ≤ 7) (N : ℕ) (c : ℝ) (x : ModalSpace n N) :
    galerkinNonlin D hn7 N (c • x) = (c ^ 2) • galerkinNonlin D hn7 N x := by
  ext ⟨j, k⟩
  rw [PiLp.smul_apply, smul_eq_mul, galerkinNonlin_apply, galerkinNonlin_apply, ← D.basis_val k.1,
    inner_ksNonlinearityLp_eq_neg_half_sq hn hn7 hΩ _ j (D.eigfunW1 k.1) (D.eigfunW1 k.1).2,
    inner_ksNonlinearityLp_eq_neg_half_sq hn hn7 hΩ _ j (D.eigfunW1 k.1) (D.eigfunW1 k.1).2]
  have hsum : (∑ i : Fin n, ∫ z in (Ω : Set _),
        (TauCeti.Wkp.value 4 (modalLiftWkp4 D N i (c • x)) z) ^ 2 *
          weakPartialL Ω j (D.eigfunW1 k.1 : TauCeti.W1p volume Ω 2) z) =
      c ^ 2 * ∑ i : Fin n, ∫ z in (Ω : Set _),
        (TauCeti.Wkp.value 4 (modalLiftWkp4 D N i x) z) ^ 2 *
          weakPartialL Ω j (D.eigfunW1 k.1 : TauCeti.W1p volume Ω 2) z := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_const_mul]
    have hv : TauCeti.Wkp.value 4 (modalLiftWkp4 D N i (c • x)) =
        c • TauCeti.Wkp.value 4 (modalLiftWkp4 D N i x) := by
      rw [map_smul, ← TauCeti.Wkp.valueL_apply, map_smul, TauCeti.Wkp.valueL_apply]
    rw [hv]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (TauCeti.Wkp.value 4 (modalLiftWkp4 D N i x))] with z hz
    rw [hz, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum]; ring

private lemma coord_galerkinNonlin_sub_le (hn7 : n ≤ 7)
    (T₀ : TauCeti.Wkp volume Ω 2 4 →L[ℝ] C₀(EuclideanSpace ℝ (Fin n), ℝ))
    (hT₀ : ∀ v : TauCeti.Wkp volume Ω 2 4,
      (TauCeti.Wkp.value 4 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] T₀ v)
    (N : ℕ) {M : ℝ} (hM : 0 < M)
    {x y : ModalSpace n N} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (p : Fin n × Fin N) :
    |(galerkinNonlin D hn7 N x - galerkinNonlin D hn7 N y) p| ≤
      ((∑ i : Fin n, M * ‖T₀.comp (modalLiftWkp4 D N i)‖ ^ 2) *
        ∫ z in (Ω : Set _),
          |weakPartialL Ω p.1 (D.eigfunW1 p.2.1 : TauCeti.W1p volume Ω 2) z|) * ‖x - y‖ := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  rcases p with ⟨j, k⟩
  let L := fun i : Fin n ↦ T₀.comp (modalLiftWkp4 D N i)
  let wp := weakPartialL Ω j (D.eigfunW1 k.1 : TauCeti.W1p volume Ω 2)
  have hwp_int : IntegrableOn (fun z ↦ |wp z|) (Ω : Set _) volume :=
    ((Lp.memLp wp).integrable one_le_two).norm.congr
      (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)
  have hdiff_eq : (galerkinNonlin D hn7 N x - galerkinNonlin D hn7 N y) (j, k) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∫ z in (Ω : Set _),
        ((L i x z + L i y z) * (L i x z - L i y z)) * wp z := by
    have h1 : (galerkinNonlin D hn7 N x - galerkinNonlin D hn7 N y) (j, k) =
        -⟪ksNonlinearityLp hn hn7 hΩ (fun i ↦ modalLiftWkp4 D N i x) j -
            ksNonlinearityLp hn hn7 hΩ (fun i ↦ modalLiftWkp4 D N i y) j,
          TauCeti.W1p.value (D.eigfunW1 k.1 : TauCeti.W1p volume Ω 2)⟫_ℝ := by
      change galerkinNonlin D hn7 N x (j, k) - galerkinNonlin D hn7 N y (j, k) = _
      rw [galerkinNonlin_apply, galerkinNonlin_apply, inner_sub_left, D.basis_val k.1]; ring
    rw [h1, inner_sub_ksNonlinearityLp_eq hn hn7 hΩ _ _ j (D.eigfunW1 k.1) (D.eigfunW1 k.1).2]
    have hsum : (∑ i : Fin n, ∫ z in (Ω : Set _),
          ((TauCeti.Wkp.value 4 (modalLiftWkp4 D N i x) z +
              TauCeti.Wkp.value 4 (modalLiftWkp4 D N i y) z) *
            (TauCeti.Wkp.value 4 (modalLiftWkp4 D N i x) z -
              TauCeti.Wkp.value 4 (modalLiftWkp4 D N i y) z)) * wp z) =
        ∑ i : Fin n, ∫ z in (Ω : Set _),
          ((L i x z + L i y z) * (L i x z - L i y z)) * wp z := by
      refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
      filter_upwards [hT₀ (modalLiftWkp4 D N i x), hT₀ (modalLiftWkp4 D N i y)]
        with z hzx hzy
      simp only [L, ContinuousLinearMap.comp_apply, hzx, hzy]
    rw [hsum]; ring
  rw [hdiff_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsum_le : |∑ i : Fin n, ∫ z in (Ω : Set _),
        ((L i x z + L i y z) * (L i x z - L i y z)) * wp z| ≤
      ∑ i : Fin n, (2 * M * ‖L i‖ ^ 2 * ‖x - y‖) * ∫ z in (Ω : Set _), |wp z| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    let Bi : ℝ := 2 * M * ‖L i‖ ^ 2 * ‖x - y‖
    have hBi_bd : ∀ z, |(L i x z + L i y z) * (L i x z - L i y z)| ≤ Bi := fun z ↦ by
      have h1 : |L i x z + L i y z| ≤ ‖L i‖ * (2 * M) := by
        have hp : |L i x z + L i y z| ≤ ‖L i (x + y)‖ := by
          change |(L i x + L i y) z| ≤ _; rw [← map_add]; exact abs_zeroAtInfty_le_norm _ z
        exact hp.trans (((L i).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)))
      have h2 : |L i x z - L i y z| ≤ ‖L i‖ * ‖x - y‖ := by
        have hm : |L i x z - L i y z| ≤ ‖L i (x - y)‖ := by
          change |(L i x - L i y) z| ≤ _; rw [← map_sub]; exact abs_zeroAtInfty_le_norm _ z
        exact hm.trans ((L i).le_opNorm _)
      rw [abs_mul]
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by dsimp [Bi]; ring)
    have hint_lhs : IntegrableOn (fun z ↦
        |((L i x z + L i y z) * (L i x z - L i y z)) * wp z|) (Ω : Set _) volume := by
      refine (hwp_int.const_mul Bi).mono' ?_ (Eventually.of_forall fun z ↦ ?_)
      · exact continuous_abs.comp_aestronglyMeasurable
          ((((((L i x).continuous.add (L i y).continuous).mul
            ((L i x).continuous.sub (L i y).continuous)).aestronglyMeasurable).mul
            (Lp.aestronglyMeasurable wp)))
      · rw [Real.norm_eq_abs, abs_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hBi_bd z) (abs_nonneg _)
    calc |∫ z in (Ω : Set _), ((L i x z + L i y z) * (L i x z - L i y z)) * wp z|
        ≤ ∫ z in (Ω : Set _), |((L i x z + L i y z) * (L i x z - L i y z)) * wp z| :=
          (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans_eq
            (integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)))
      _ ≤ ∫ z in (Ω : Set _), Bi * |wp z| :=
          integral_mono hint_lhs (hwp_int.const_mul Bi) fun z ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hBi_bd z) (abs_nonneg _)
      _ = Bi * ∫ z in (Ω : Set _), |wp z| := integral_const_mul Bi _
  refine (mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans_eq ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma exists_lipschitz_clampedGalerkin (hn7 : n ≤ 7) (N : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun x : ModalSpace n N ↦ galerkinLin D N x + galerkinNonlin D hn7 N (radialClamp M x)) := by
  obtain ⟨T₀, _, _, hT₀⟩ := PDE.exists_zeroAtInfty_sup_bound_wkp hn hΩ (m := 4) (by omega)
  let C_L : ℝ := ∑ i : Fin n, M * ‖T₀.comp (modalLiftWkp4 D N i)‖ ^ 2
  let W_sum : ℝ := ∑ p : Fin n × Fin N,
    ∫ z in (Ω : Set _), |weakPartialL Ω p.1 (D.eigfunW1 p.2.1 : TauCeti.W1p volume Ω 2) z|
  have hCL_nn : 0 ≤ C_L := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hW_nn : 0 ≤ W_sum := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  let K_nl : ℝ := 2 * C_L * W_sum
  refine ⟨⟨‖galerkinLin D N‖ + K_nl, by dsimp [K_nl]; positivity⟩,
    LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change dist _ _ ≤ (‖galerkinLin D N‖ + K_nl) * dist x y
  rw [dist_eq_norm, dist_eq_norm]
  have hlin : ‖galerkinLin D N x - galerkinLin D N y‖ ≤ ‖galerkinLin D N‖ * ‖x - y‖ := by
    rw [← map_sub]; exact (galerkinLin D N).le_opNorm (x - y)
  let x' := radialClamp M x; let y' := radialClamp M y
  have hxy' : ‖x' - y'‖ ≤ 2 * ‖x - y‖ := by
    simpa only [NNReal.coe_ofNat, dist_eq_norm] using
      (lipschitzWith_radialClamp hM n N).dist_le_mul x y
  have hl1 : ‖galerkinNonlin D hn7 N x' - galerkinNonlin D hn7 N y'‖ ≤
      ∑ p : Fin n × Fin N, |(galerkinNonlin D hn7 N x' - galerkinNonlin D hn7 N y') p| := by
    have hsq : ‖galerkinNonlin D hn7 N x' - galerkinNonlin D hn7 N y'‖ ^ 2 ≤
        (∑ p : Fin n × Fin N, |(galerkinNonlin D hn7 N x' - galerkinNonlin D hn7 N y') p|) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp_rw [Real.norm_eq_abs]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith [norm_nonneg (galerkinNonlin D hn7 N x' - galerkinNonlin D hn7 N y'),
      Finset.sum_nonneg (s := Finset.univ)
        (fun p : Fin n × Fin N ↦ fun _ ↦ abs_nonneg ((galerkinNonlin D hn7 N x' -
          galerkinNonlin D hn7 N y') p))]
  have hcoord : ∀ p : Fin n × Fin N,
      |(galerkinNonlin D hn7 N x' - galerkinNonlin D hn7 N y') p| ≤
        (2 * C_L * ∫ z in (Ω : Set _),
          |weakPartialL Ω p.1 (D.eigfunW1 p.2.1 : TauCeti.W1p volume Ω 2) z|) * ‖x - y‖ :=
    fun p ↦ (coord_galerkinNonlin_sub_le D hn7 T₀ (fun v ↦ (hT₀ v).1) N hM
      (norm_radialClamp_le hM x) (norm_radialClamp_le hM y) p).trans
      ((mul_le_mul_of_nonneg_left hxy'
        (mul_nonneg hCL_nn (integral_nonneg fun _ ↦ abs_nonneg _))).trans_eq (by ring))
  have hnl : ‖galerkinNonlin D hn7 N x' - galerkinNonlin D hn7 N y'‖ ≤ K_nl * ‖x - y‖ := by
    refine hl1.trans ((Finset.sum_le_sum fun p _ ↦ hcoord p).trans_eq ?_)
    dsimp only [K_nl, W_sum]; rw [← Finset.sum_mul, Finset.mul_sum]
  have hadd : (galerkinLin D N x + galerkinNonlin D hn7 N x') -
      (galerkinLin D N y + galerkinNonlin D hn7 N y') =
      (galerkinLin D N x - galerkinLin D N y) +
        (galerkinNonlin D hn7 N x' - galerkinNonlin D hn7 N y') := by abel
  exact (hadd ▸ norm_add_le _ _).trans (by linarith)

end ClampedVectorField

/-! ### 3. Differential Energy Inequality (Estimate I) and Galerkin Sequence -/

section EstimateI

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma le_initial_of_deriv_add_dissipation_le_zero {E E' B : ℝ → ℝ} {α K : ℝ}
    (hE_cont : Continuous E) (hB_nn : ∀ t, 0 ≤ B t) (hE_deriv : ∀ t, HasDerivAt E (E' t) t)
    (hineq : ∀ t, E' t + (α - K * E t) * B t ≤ 0) (hK_nn : 0 ≤ K) (h0 : 0 < α - K * E 0) :
    ∀ {t : ℝ}, 0 ≤ t → E t ≤ E 0 ∧ 0 < α - K * E t := by
  have hle : ∀ {t : ℝ}, 0 ≤ t → E t ≤ E 0 := fun {t} ht ↦ by
    let S : Set ℝ := {s ∈ Icc 0 t | E s ≤ E 0}
    have hS_ne : S.Nonempty := ⟨0, left_mem_Icc.mpr ht, le_rfl⟩
    have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
    let s₀ : ℝ := sSup S
    have hs₀_mem : s₀ ∈ S :=
      (isClosed_Icc.inter (isClosed_le hE_cont continuous_const)).csSup_mem hS_ne hS_bdd
    rcases eq_or_lt_of_le hs₀_mem.1.2 with h_eq | hs₀_lt
    · exact h_eq ▸ hs₀_mem.2
    · exfalso
      have hg_cont : Continuous (fun s ↦ α - K * E s) :=
        continuous_const.sub (continuous_const.mul hE_cont)
      have hgs₀ : 0 < α - K * E s₀ := by linarith [mul_le_mul_of_nonneg_left hs₀_mem.2 hK_nn]
      obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
        Metric.mem_nhds_iff.mp (hg_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgs₀))
      let t₂ : ℝ := min t (s₀ + δ / 2)
      have hs₀_lt_t₂ : s₀ < t₂ := lt_min hs₀_lt (by linarith)
      have hanti : AntitoneOn E (Icc s₀ t₂) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₀ t₂) hE_cont.continuousOn
          (f' := E') (fun s _ ↦ (hE_deriv s).hasDerivWithinAt) fun s hs ↦ ?_
        rw [interior_Icc] at hs
        have hs_ball : s ∈ Metric.ball s₀ δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
          linarith [hs.2, min_le_right t (s₀ + δ / 2)]
        linarith [hineq s, mul_nonneg (hδ_sub hs_ball).le (hB_nn s)]
      have ht₂_le : E t₂ ≤ E 0 :=
        (hanti (left_mem_Icc.mpr hs₀_lt_t₂.le) (right_mem_Icc.mpr hs₀_lt_t₂.le)
          hs₀_lt_t₂.le).trans hs₀_mem.2
      exact hs₀_lt_t₂.not_ge
        (le_csSup hS_bdd ⟨⟨hs₀_mem.1.1.trans hs₀_lt_t₂.le, min_le_left _ _⟩, ht₂_le⟩)
  exact fun {t} ht ↦ ⟨hle ht, by linarith [mul_le_mul_of_nonneg_left (hle ht) hK_nn]⟩

private lemma convective_sum_estimate {n : ℕ} {C_s a θ : ℝ}
    (hCs : 0 ≤ C_s) (ha : 0 < a) (hθ : 0 < θ) (d g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i)
    {E B : ℝ} (hB : B = ∑ i : Fin n, (d i) ^ 2) (hgrad_le : a * ∑ i : Fin n, (g i) ^ 2 ≤ E) :
    2 * C_s * (∑ i : Fin n, d i * g i) * (∑ j : Fin n, d j) ≤
      (θ / 2 + (2 * C_s ^ 2 * (n : ℝ) ^ 3 / (a * θ)) * E) * B := by
  have hB_nn : 0 ≤ B := hB ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hstep1 : ∀ i : Fin n, d i * (∑ j : Fin n, d j) ≤ (n : ℝ) * B := fun i ↦ by
    rw [Finset.mul_sum]
    have hpair : ∀ j : Fin n, d i * d j ≤ B := fun j ↦ by
      have hi := hB ▸ Finset.single_le_sum (fun m _ ↦ sq_nonneg (d m)) (Finset.mem_univ i)
      have hj := hB ▸ Finset.single_le_sum (fun m _ ↦ sq_nonneg (d m)) (Finset.mem_univ j)
      nlinarith [sq_nonneg (d i - d j)]
    exact (Finset.sum_le_sum fun j _ ↦ hpair j).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
  have hstep2 : 2 * C_s * (∑ i : Fin n, d i * g i) * (∑ j : Fin n, d j) ≤
      (2 * C_s * (n : ℝ) * ∑ i : Fin n, g i) * B := by
    have hlhs : 2 * C_s * (∑ i : Fin n, d i * g i) * (∑ j : Fin n, d j) =
        ∑ i : Fin n, (2 * C_s * g i) * (d i * ∑ j : Fin n, d j) := by
      rw [mul_assoc (2 * C_s), Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs : (2 * C_s * (n : ℝ) * ∑ i : Fin n, g i) * B =
        ∑ i : Fin n, (2 * C_s * g i) * ((n : ℝ) * B) := by
      rw [mul_assoc (2 * C_s * (n : ℝ)), Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlhs, hrhs]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hstep1 i) (mul_nonneg (mul_nonneg zero_le_two hCs) (hg i))
  let S_g : ℝ := ∑ i : Fin n, g i
  have hyoung : 2 * C_s * (n : ℝ) * S_g ≤ θ / 2 + (2 * C_s ^ 2 * (n : ℝ) ^ 2 / θ) * S_g ^ 2 := by
    have hsq : 0 ≤ (θ - 2 * C_s * (n : ℝ) * S_g) ^ 2 / (2 * θ) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hid : θ / 2 + (2 * C_s ^ 2 * (n : ℝ) ^ 2 / θ) * S_g ^ 2 - 2 * C_s * (n : ℝ) * S_g =
        (θ - 2 * C_s * (n : ℝ) * S_g) ^ 2 / (2 * θ) := by field_simp [hθ.ne']; ring
    linarith
  have hcs : S_g ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (g i) ^ 2 := by
    simpa [S_g, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ)) g
  have hgrad_div : ∑ i : Fin n, (g i) ^ 2 ≤ E / a := (le_div_iff₀ ha).mpr (by linarith)
  have hcoef : (2 * C_s ^ 2 * (n : ℝ) ^ 2 / θ) * S_g ^ 2 ≤
      (2 * C_s ^ 2 * (n : ℝ) ^ 3 / (a * θ)) * E := by
    calc (2 * C_s ^ 2 * (n : ℝ) ^ 2 / θ) * S_g ^ 2
        ≤ (2 * C_s ^ 2 * (n : ℝ) ^ 2 / θ) * ((n : ℝ) * ∑ i : Fin n, (g i) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (2 * C_s ^ 2 * (n : ℝ) ^ 3 / θ) * ∑ i : Fin n, (g i) ^ 2 := by ring
      _ ≤ (2 * C_s ^ 2 * (n : ℝ) ^ 3 / θ) * (E / a) :=
          mul_le_mul_of_nonneg_left hgrad_div (by positivity)
      _ = (2 * C_s ^ 2 * (n : ℝ) ^ 3 / (a * θ)) * E := by field_simp [ha.ne', hθ.ne']
  exact hstep2.trans (mul_le_mul_of_nonneg_right (hyoung.trans (by linarith)) hB_nn)

section SpatialModalBounds

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
  (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne)

private def modalLapEnergy (N : ℕ) (x : ModalSpace n N) : ℝ :=
  ∑ j : Fin n, ∑ k : Fin N, (D.eigval k.1 * x (j, k)) ^ 2

private def modalBilapEnergy (N : ℕ) (x : ModalSpace n N) : ℝ :=
  ∑ j : Fin n, ∑ k : Fin N, ((D.eigval k.1) ^ 2 * x (j, k)) ^ 2

private lemma modalLapEnergy_eq_sum_norm_sq (N : ℕ) (x : ModalSpace n N) :
    modalLapEnergy D N x =
      ∑ j : Fin n,
        ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (modalLiftWkp4 D N j x))‖ ^ 2 :=
  Finset.sum_congr rfl fun j _ ↦ (norm_sq_weakLaplacian_modalLiftWkp4 D N j x).symm

private lemma modalBilapEnergy_eq_sum_norm_sq (N : ℕ) (x : ModalSpace n N) :
    modalBilapEnergy D N x =
      ∑ j : Fin n,
        ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (modalLiftWkp4 D N j x))‖ ^ 2 :=
  Finset.sum_congr rfl fun j _ ↦ (norm_sq_bilaplacian_modalLiftWkp4 D N j x).symm

private lemma clamped_modal_energy_ineq (hn7 : n ≤ 7) {l₀ l₁ : Fin n → ℝ}
    (hl : ∀ i, l₀ i < l₁ i) (hsub : Ω ≤ TauCeti.PDE.openBox l₀ l₁)
    (hθ : 0 < 1 - 1 / PDE.boxSteklovConst l₀ l₁)
    {M : ℝ} (hM : 0 < M) (N : ℕ) (x : ModalSpace n N) :
    let a := PDE.boxSteklovConst l₀ l₁
    let θ := 1 - 1 / a
    let C_s := navierSupConst hn hn7 hΩ
    let V := galerkinLin D N x + galerkinNonlin D hn7 N (radialClamp M x)
    (∑ j : Fin n, ∑ k : Fin N, 2 * (D.eigval k.1) ^ 2 * x (j, k) * V (j, k)) +
      (θ / 2) * modalBilapEnergy D N x +
      (θ - (2 * C_s ^ 2 * (n : ℝ) ^ 3 / (a * θ)) * modalLapEnergy D N x) *
        modalBilapEnergy D N x ≤ 0 := by
  dsimp only
  let a := PDE.boxSteklovConst l₀ l₁
  let θ := 1 - 1 / a
  let C_s := navierSupConst hn hn7 hΩ
  have hn_pos : 0 < n := by omega
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
  have ha_pos : 0 < a := PDE.boxSteklovConst_pos hl
  have hCs_nn : 0 ≤ C_s := navierSupConst_nonneg hn hn7 hΩ
  let u_x : Fin n → TauCeti.Wkp volume Ω 2 4 := fun j ↦ modalLiftWkp4 D N j x
  have hu1 := fun j ↦ firstOrder_modalLiftWkp4_mem_w1p0 D N j x
  have hu2 := fun j ↦ lowerOrder_weakLaplacian_modalLiftWkp4_mem_w1p0 D N j x
  let c_x : ℝ := radialClampFactor M x
  have hc_nn : 0 ≤ c_x := le_min zero_le_one (div_nonneg hM.le (norm_nonneg x))
  have hc_le1 : c_x ≤ 1 := min_le_left 1 (M / ‖x‖)
  have hc_sq_le1 : c_x ^ 2 ≤ 1 := by nlinarith [hc_nn, hc_le1]
  let V := galerkinLin D N x + galerkinNonlin D hn7 N (radialClamp M x)
  have hcomp : ∀ j : Fin n,
      (∑ k : Fin N, 2 * (D.eigval k.1) ^ 2 * x (j, k) * V (j, k)) +
          2 * θ * ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_x j))‖ ^ 2 ≤
        2 * C_s * (∑ i : Fin n,
          ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_x i))‖ *
            ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_x i))‖) *
          ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_x j))‖ := fun j ↦ by
    have hv_apply : ∀ k : Fin N, V (j, k) =
        -((D.eigval k.1) ^ 2 - D.eigval k.1) * x (j, k) -
          c_x ^ 2 * ⟪ksNonlinearityLp hn hn7 hΩ u_x j, D.basis k.1⟫_ℝ := fun k ↦ by
      change galerkinLin D N x (j, k) + galerkinNonlin D hn7 N (c_x • x) (j, k) = _
      rw [galerkinLin_apply, galerkinNonlin_smul D hn7 N c_x x, PiLp.smul_apply, smul_eq_mul,
        galerkinNonlin_apply]; ring
    let bilap_j := TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_x j))
    have hnonlin_inner : ⟪ksNonlinearityLp hn hn7 hΩ u_x j, bilap_j⟫_ℝ =
        ∑ k : Fin N, ((D.eigval k.1) ^ 2 * x (j, k)) *
          ⟪ksNonlinearityLp hn hn7 hΩ u_x j, D.basis k.1⟫_ℝ := by
      dsimp only [bilap_j, u_x]; rw [bilaplacian_modalLiftWkp4, inner_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_right]
    have hsplit : ∑ k : Fin N, 2 * (D.eigval k.1) ^ 2 * x (j, k) * V (j, k) =
        -2 * (∑ k : Fin N, ((D.eigval k.1) ^ 2 * x (j, k)) ^ 2) +
          2 * (∑ k : Fin N, (D.eigval k.1) ^ 3 * (x (j, k)) ^ 2) -
          2 * c_x ^ 2 * ⟪ksNonlinearityLp hn hn7 hΩ u_x j, bilap_j⟫_ℝ := by
      rw [hnonlin_inner]; simp_rw [hv_apply]
      have halg : ∀ k : Fin N, 2 * (D.eigval k.1) ^ 2 * x (j, k) *
          (-((D.eigval k.1) ^ 2 - D.eigval k.1) * x (j, k) -
            c_x ^ 2 * ⟪ksNonlinearityLp hn hn7 hΩ u_x j, D.basis k.1⟫_ℝ) =
          (-2 * ((D.eigval k.1) ^ 2 * x (j, k)) ^ 2 +
            2 * ((D.eigval k.1) ^ 3 * (x (j, k)) ^ 2)) -
            2 * c_x ^ 2 * (((D.eigval k.1) ^ 2 * x (j, k)) *
              ⟪ksNonlinearityLp hn hn7 hΩ u_x j, D.basis k.1⟫_ℝ) := fun _ ↦ by ring
      simp_rw [halg]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hcube_le : ∑ k : Fin N, (D.eigval k.1) ^ 3 * (x (j, k)) ^ 2 ≤
        (1 / a) * ∑ k : Fin N, ((D.eigval k.1) ^ 2 * x (j, k)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have hlam_pos := D.eigval_pos k.1
      calc (D.eigval k.1) ^ 3 * (x (j, k)) ^ 2
          = (1 / D.eigval k.1) * ((D.eigval k.1) ^ 2 * x (j, k)) ^ 2 := by
            field_simp [hlam_pos.ne']
        _ ≤ (1 / a) * ((D.eigval k.1) ^ 2 * x (j, k)) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (one_div_le_one_div_of_le ha_pos (D.boxSteklovConst_le_eigval hl hsub k.1))
              (sq_nonneg _)
    have hbilap_sq : ‖bilap_j‖ ^ 2 = ∑ k : Fin N, ((D.eigval k.1) ^ 2 * x (j, k)) ^ 2 :=
      norm_sq_bilaplacian_modalLiftWkp4 D N j x
    have hcs_ip : -⟪ksNonlinearityLp hn hn7 hΩ u_x j, bilap_j⟫_ℝ ≤
        ‖ksNonlinearityLp hn hn7 hΩ u_x j‖ * ‖bilap_j‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hks_bd := norm_ksNonlinearityLp_le hn hn7 hΩ u_x hu1 hu2 j
    have hks_rw : ∑ i : Fin n,
          (C_s * ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_x i))‖) *
            ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_x i))‖ =
        C_s * ∑ i : Fin n,
          ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_x i))‖ *
            ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_x i))‖ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hnonlin_le : -2 * c_x ^ 2 * ⟪ksNonlinearityLp hn hn7 hΩ u_x j, bilap_j⟫_ℝ ≤
        2 * C_s * (∑ i : Fin n,
          ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_x i))‖ *
            ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_x i))‖) * ‖bilap_j‖ := by
      have h1 : -2 * c_x ^ 2 * ⟪ksNonlinearityLp hn hn7 hΩ u_x j, bilap_j⟫_ℝ ≤
          2 * (‖ksNonlinearityLp hn hn7 hΩ u_x j‖ * ‖bilap_j‖) :=
        (by nlinarith [sq_nonneg c_x, hcs_ip] :
          -2 * c_x ^ 2 * ⟪ksNonlinearityLp hn hn7 hΩ u_x j, bilap_j⟫_ℝ ≤
            (2 * c_x ^ 2) * (‖ksNonlinearityLp hn hn7 hΩ u_x j‖ * ‖bilap_j‖)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hks_rw ▸ hks_bd) (norm_nonneg bilap_j)) zero_le_two
      linarith
    have htheta_eq : (-2 + 2 * (1 / a)) * ‖bilap_j‖ ^ 2 + 2 * θ * ‖bilap_j‖ ^ 2 = 0 := by
      dsimp only [θ]; ring
    rw [hsplit]; dsimp only [bilap_j] at hbilap_sq hnonlin_le htheta_eq ⊢
    rw [← hbilap_sq] at hcube_le ⊢; linarith
  have hB_eq := modalBilapEnergy_eq_sum_norm_sq D N x
  have hE_eq := modalLapEnergy_eq_sum_norm_sq D N x
  have hsum_j : (∑ j : Fin n, ∑ k : Fin N, 2 * (D.eigval k.1) ^ 2 * x (j, k) * V (j, k)) +
      2 * θ * modalBilapEnergy D N x ≤
      2 * C_s * (∑ i : Fin n,
        ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_x i))‖ *
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_x i))‖) *
        (∑ j : Fin n,
          ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_x j))‖) := by
    rw [hB_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum fun j _ ↦ hcomp j).trans_eq (Finset.mul_sum _ _ _).symm
  have hvec := steklov_navier_vector_sum hn_pos hl hsub u_x hu1 hu2
  have hgrad : a * ∑ i : Fin n, ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_x i))‖ ^ 2 ≤
      modalLapEnergy D N x := by rw [hE_eq]; exact hvec.2.2.1
  linarith [hsum_j.trans (convective_sum_estimate hCs_nn ha_pos hθ
    (fun i ↦ ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_x i))‖)
    (fun i ↦ ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_x i))‖)
    (fun _ ↦ norm_nonneg _) hB_eq hgrad)]

private lemma norm_modalLiftLp_unclamped_sq_le (hn7 : n ≤ 7) {l₀ l₁ : Fin n → ℝ}
    (hl : ∀ i, l₀ i < l₁ i) (hsub : Ω ≤ TauCeti.PDE.openBox l₀ l₁)
    (ha_ge1 : 1 ≤ PDE.boxSteklovConst l₀ l₁)
    {E₀ : ℝ} (N : ℕ) (x : ModalSpace n N) (hx : modalLapEnergy D N x ≤ E₀) (j : Fin n) :
    ‖modalLiftLp D N j (galerkinUnclamped D hn7 N x)‖ ^ 2 ≤
      (2 + (n : ℝ) * navierSupConst hn hn7 hΩ * Real.sqrt E₀) ^ 2 * modalBilapEnergy D N x := by
  have hn_pos : 0 < n := by omega
  let C_s : ℝ := navierSupConst hn hn7 hΩ
  have hCs_nn : 0 ≤ C_s := navierSupConst_nonneg hn hn7 hΩ
  have hbessel : ‖modalLiftLp D N j (galerkinUnclamped D hn7 N x)‖ ^ 2 ≤
      ‖modalResidualLp D hn7 N x j‖ ^ 2 := by
    rw [modalLiftLp_apply, norm_sq_sum_basis_fin]
    have hterm : ∀ k : Fin N, (galerkinUnclamped D hn7 N x (j, k)) ^ 2 =
        ‖⟪D.basis k.1, modalResidualLp D hn7 N x j⟫_ℝ‖ ^ 2 := fun k ↦ by
      rw [real_inner_comm, inner_modalResidualLp_basis, Real.norm_eq_abs, sq_abs, neg_sq]
    simp_rw [hterm]
    exact Orthonormal.sum_inner_products_le _ (orthonormal_basis_fin D N)
  let u_x := fun i ↦ modalLiftWkp4 D N i x
  have hd_le : ∀ i : Fin n,
      ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_x i))‖ ≤
        Real.sqrt (modalBilapEnergy D N x) := fun i ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    rw [modalBilapEnergy_eq_sum_norm_sq]
    exact Finset.single_le_sum
      (f := fun m : Fin n ↦
        ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_x m))‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hlap_le : ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (u_x j))‖ ≤
      Real.sqrt (modalBilapEnergy D N x) :=
    ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right ha_ge1 (norm_nonneg _))).trans
      ((PDE.boxSteklovConst_mul_norm_value_weakLaplacianWkpL_le hn_pos hl hsub
        (u_x j) (lowerOrder_weakLaplacian_modalLiftWkp4_mem_w1p0 D N j x)).trans (hd_le j))
  have hgrad_le : ∀ i : Fin n,
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_x i))‖ ≤ Real.sqrt E₀ := fun i ↦ by
    have hc := (steklov_navier_chain hn_pos hl hsub (u_x i)
      (firstOrder_modalLiftWkp4_mem_w1p0 D N i x)
      (lowerOrder_weakLaplacian_modalLiftWkp4_mem_w1p0 D N i x)).2.2.1
    have h1 :=
      (one_mul (‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_x i))‖ ^ 2)).symm.trans_le
        (mul_le_mul_of_nonneg_right ha_ge1 (sq_nonneg _))
    have h2 : ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (u_x i))‖ ^ 2 ≤ E₀ := by
      refine (Finset.single_le_sum
        (f := fun m : Fin n ↦
          ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (u_x m))‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans ?_
      rwa [← modalLapEnergy_eq_sum_norm_sq]
    exact Real.le_sqrt_of_sq_le ((h1.trans hc).trans h2)
  have hnl_le : ‖ksNonlinearityLp hn hn7 hΩ u_x j‖ ≤
      ((n : ℝ) * C_s * Real.sqrt E₀) * Real.sqrt (modalBilapEnergy D N x) :=
    (norm_ksNonlinearityLp_le hn hn7 hΩ u_x
      (fun i ↦ firstOrder_modalLiftWkp4_mem_w1p0 D N i x)
      (fun i ↦ lowerOrder_weakLaplacian_modalLiftWkp4_mem_w1p0 D N i x) j).trans
      ((Finset.sum_le_sum fun i _ ↦
        mul_le_mul (mul_le_mul_of_nonneg_left (hd_le i) hCs_nn) (hgrad_le i)
          (norm_nonneg _) (mul_nonneg hCs_nn (Real.sqrt_nonneg _))).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]; ring))
  have hres_le : ‖modalResidualLp D hn7 N x j‖ ≤
      (2 + (n : ℝ) * C_s * Real.sqrt E₀) * Real.sqrt (modalBilapEnergy D N x) := by
    rw [modalResidualLp]
    linarith [norm_add_le
      (TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_x j)) +
        TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (u_x j)))
      (ksNonlinearityLp hn hn7 hΩ u_x j),
      norm_add_le (TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_x j)))
        (TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (u_x j))),
      hd_le j]
  have hB_nn : 0 ≤ modalBilapEnergy D N x :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hres_le 2
  rw [mul_pow, Real.sq_sqrt hB_nn] at hsq
  exact hbessel.trans hsq

end SpatialModalBounds

/-- Bundled sequence of finite-dimensional Dirichlet–Navier Galerkin approximations `(u_gal N,
ut_gal N)` on `Ω × [0, ∞)` together with the uniform `H²`, `H⁴`, time-derivative, exponential
decay, and integrated energy bounds. -/
structure GalerkinApproxSequence {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7) (l₀ l₁ : Fin n → ℝ)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne)
    (u₀ : Fin n → TauCeti.Wkp volume Ω 2 2) where
  /-- Spatial `W^{4,2}(Ω)` Galerkin approximations `u_gal N t j`. -/
  u_gal : ℕ → ℝ → Fin n → TauCeti.Wkp volume Ω 2 4
  /-- `L²(Ω)` time-derivative approximations `ut_gal N t j`. -/
  ut_gal : ℕ → ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
  /-- Uniform `L^∞(ℝ⁺; W^{2,2}(Ω))` bound constant independent of `N`, `t`, and `j`. -/
  M_h2 : ℝ
  /-- Uniform `L²(ℝ⁺; W^{4,2}(Ω))` bound constant independent of `N`, `t`, and `j`. -/
  M_h4 : ℝ
  /-- Uniform `L²(ℝ⁺; L²(Ω))` time-derivative bound constant independent of `N`, `t`, and `j`. -/
  M_dt : ℝ
  /-- Nonnegativity of `M_h2`. -/
  M_h2_nonneg : 0 ≤ M_h2
  /-- Nonnegativity of `M_h4`. -/
  M_h4_nonneg : 0 ≤ M_h4
  /-- Nonnegativity of `M_dt`. -/
  M_dt_nonneg : 0 ≤ M_dt
  /-- Initial value agreement with the `N`-mode projection `galerkinInitialApprox`. -/
  initial_eq : ∀ (N : ℕ) (j : Fin n), u_gal N 0 j = galerkinInitialApprox D u₀ N j
  /-- Continuity in time of `u_gal N` for each mode count `N`. -/
  u_cont : ∀ N : ℕ, Continuous (u_gal N)
  /-- Continuity in time of `ut_gal N` for each mode count `N`. -/
  ut_cont : ∀ N : ℕ, Continuous (ut_gal N)
  /-- Homogeneous Dirichlet trace `u_gal N t j ∈ H¹₀(Ω)` for all `N`, `t`, `j`. -/
  dirichlet_u : ∀ (N : ℕ) (t : ℝ) (j : Fin n),
    TauCeti.Wkp.firstOrder 3 (u_gal N t j) ∈ TauCeti.w1p0Submodule volume Ω 2
  /-- Homogeneous Navier Laplacian trace `Δ_w (u_gal N t j) ∈ H¹₀(Ω)` for all `N`, `t`, `j`. -/
  dirichlet_laplacian : ∀ (N : ℕ) (t : ℝ) (j : Fin n),
    TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 (u_gal N t j)) ∈
      TauCeti.w1p0Submodule volume Ω 2
  /-- Bochner fundamental theorem of calculus in `L²(Ω)` on `[0, t]` for all `t ≥ 0`. -/
  bochner_ftc : ∀ (N : ℕ) (j : Fin n) {t : ℝ}, 0 ≤ t →
    TauCeti.Wkp.value 4 (u_gal N t j) =
      TauCeti.Wkp.value 4 (u_gal N 0 j) + ∫ s in (0 : ℝ)..t, ut_gal N s j
  /-- Exact `N`-mode Galerkin weak ODE tested against `D.basis k` for every `k < N`. -/
  galerkin_ode : ∀ (N : ℕ) (t : ℝ) (j : Fin n) (k : ℕ), k < N →
    ⟪ut_gal N t j +
        TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_gal N t j)) +
        TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (u_gal N t j)) +
        ksNonlinearityLp hn hn7 hΩ (u_gal N t) j,
      D.basis k⟫_ℝ = 0
  /-- Strong `W^{2,2}(Ω)` convergence of `u_gal N 0 j` to `u₀ j` as `N → ∞`. -/
  tendsto_initial_h2 : ∀ j : Fin n,
    Tendsto (fun N ↦ TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) (u_gal N 0 j))
      atTop (𝓝 (u₀ j))
  /-- Uniform exponential `L²(Ω)` decay of `∑_j ‖Δ_w (u_gal N t j)‖²` for `t ≥ 0`. -/
  decay_estimate : ∀ (N : ℕ) {t : ℝ}, 0 ≤ t →
    ∑ j : Fin n,
        ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (u_gal N t j))‖ ^ 2 ≤
      (∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2) *
        Real.exp (-(PDE.boxSteklovConst l₀ l₁ ^ 2 *
          (1 - 1 / PDE.boxSteklovConst l₀ l₁) * t / 2))
  /-- Uniform energy and integrated bilaplacian dissipation bound for `t ≥ 0`. -/
  energy_estimate : ∀ (N : ℕ) {t : ℝ}, 0 ≤ t →
    (∑ j : Fin n,
        ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (u_gal N t j))‖ ^ 2) +
      (∫ s in (0 : ℝ)..t, ∑ j : Fin n,
        ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_gal N s j))‖ ^ 2) ≤
      (2 / (1 - 1 / PDE.boxSteklovConst l₀ l₁)) *
        ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2
  /-- Uniform `W^{2,2}(Ω)` norm bound for `t ≥ 0`. -/
  norm_h2_le : ∀ (N : ℕ) {t : ℝ}, 0 ≤ t → ∀ j : Fin n,
    ‖TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) (u_gal N t j)‖ ≤ M_h2
  /-- Uniform `L²(0, t; W^{4,2}(Ω))` integral norm bound for `t ≥ 0`. -/
  integral_norm_h4_sq_le : ∀ (N : ℕ) {t : ℝ}, 0 ≤ t → ∀ j : Fin n,
    ∫ s in (0 : ℝ)..t, ‖u_gal N s j‖ ^ 2 ≤ M_h4 ^ 2
  /-- Uniform `L²(0, t; L²(Ω))` time-derivative integral norm bound for `t ≥ 0`. -/
  integral_norm_dt_sq_le : ∀ (N : ℕ) {t : ℝ}, 0 ≤ t → ∀ j : Fin n,
    ∫ s in (0 : ℝ)..t, ‖ut_gal N s j‖ ^ 2 ≤ M_dt ^ 2

/-- Existence of global unclamped Dirichlet–Navier Galerkin approximations: for `2 ≤ n ≤ 7`, a
nonempty smooth bounded domain `Ω ⊆ openBox l₀ l₁` with `θ = 1 - 1 / a > 0`
(`a = boxSteklovConst l₀ l₁`), canonical Navier constant `C_s = navierSupConst hn hn7 hΩ`, and
initial data `u₀ ∈ (W^{2,2}(Ω) ∩ H¹₀(Ω))ⁿ` satisfying the smallness condition
`0 < θ - (2 C_s² 7³ / (a θ)) ∑_j ‖Δ_w (u₀ j)‖²`, there exists a `GalerkinApproxSequence`. -/
theorem exists_galerkinApproxSequence {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {l₀ l₁ : Fin n → ℝ} (hl : ∀ i, l₀ i < l₁ i)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Ω ≤ TauCeti.PDE.openBox l₀ l₁)
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne)
    (hθ : 0 < 1 - 1 / PDE.boxSteklovConst l₀ l₁)
    (u₀ : Fin n → TauCeti.Wkp volume Ω 2 2)
    (hu₀_bc : ∀ j, TauCeti.Wkp.firstOrder 1 (u₀ j) ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hsmall : 0 < (1 - 1 / PDE.boxSteklovConst l₀ l₁) -
      (2 * (navierSupConst hn hn7 hΩ) ^ 2 * (7 : ℝ) ^ 3 /
        (PDE.boxSteklovConst l₀ l₁ * (1 - 1 / PDE.boxSteklovConst l₀ l₁))) *
        ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2) :
    Nonempty (GalerkinApproxSequence hn hn7 l₀ l₁ D u₀) := by
  let a : ℝ := PDE.boxSteklovConst l₀ l₁
  let θ : ℝ := 1 - 1 / a
  let C_s : ℝ := navierSupConst hn hn7 hΩ
  have hn_pos : 0 < n := by omega
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
  have ha_pos : 0 < a := PDE.boxSteklovConst_pos hl
  have ha_ge1 : 1 ≤ a := ((div_lt_one ha_pos).mp (by linarith [hθ])).le
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith [div_pos zero_lt_one ha_pos]
  have hCs_nn : 0 ≤ C_s := navierSupConst_nonneg hn hn7 hΩ
  let E₀ : ℝ := ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2
  have hE₀_nn : 0 ≤ E₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hlam0_pos : 0 < D.eigval 0 := D.eigval_zero_pos
  let M : ℝ := Real.sqrt (E₀ / (D.eigval 0) ^ 2) + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  choose K_lip hLip using fun N : ℕ ↦ exists_lipschitz_clampedGalerkin D hn7 N hM_pos
  let V_clamp : ∀ N : ℕ, ModalSpace n N → ModalSpace n N :=
    fun N x ↦ galerkinLin D N x + galerkinNonlin D hn7 N (radialClamp M x)
  let γ : ∀ N : ℕ, ℝ → ModalSpace n N :=
    fun N ↦ ODE.globalSolution (V_clamp N) (hLip N) (initialModalPoint D u₀ N)
  have hγ_zero : ∀ N : ℕ, γ N 0 = initialModalPoint D u₀ N :=
    fun N ↦ ODE.globalSolution_zero (V_clamp N) (hLip N) _
  have hγ_cont : ∀ N : ℕ, Continuous (γ N) :=
    fun N ↦ ODE.continuous_globalSolution_apply (V_clamp N) (hLip N) _
  have hγ_deriv : ∀ (N : ℕ) (t : ℝ), HasDerivAt (γ N) (V_clamp N (γ N t)) t :=
    fun N t ↦ ODE.hasDerivAt_globalSolution (V_clamp N) (hLip N) _ t
  let E_N : ℕ → ℝ → ℝ := fun N t ↦ modalLapEnergy D N (γ N t)
  let B_N : ℕ → ℝ → ℝ := fun N t ↦ modalBilapEnergy D N (γ N t)
  let E'_N : ℕ → ℝ → ℝ := fun N t ↦
    ∑ j : Fin n, ∑ k : Fin N, 2 * (D.eigval k.1) ^ 2 * γ N t (j, k) * V_clamp N (γ N t) (j, k)
  have hE_deriv : ∀ (N : ℕ) (t : ℝ), HasDerivAt (E_N N) (E'_N N t) t := fun N t ↦ by
    refine HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_
    have hc : HasDerivAt (fun s ↦ γ N s (j, k)) (V_clamp N (γ N t) (j, k)) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (j, k)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv N t)
    exact ((hc.const_mul (D.eigval k.1)).pow 2).congr_deriv (by ring)
  have hE_cont : ∀ N : ℕ, Continuous (E_N N) :=
    fun N ↦ continuous_iff_continuousAt.mpr fun t ↦ (hE_deriv N t).continuousAt
  have hE'_cont : ∀ N : ℕ, Continuous (E'_N N) := fun N ↦
    continuous_sum_finset Finset.univ fun j _ ↦ continuous_sum_finset Finset.univ fun k _ ↦
      (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (j, k)).continuous.comp
        (hγ_cont N))).mul ((EuclideanSpace.proj (𝕜 := ℝ) (j, k)).continuous.comp
          ((hLip N).continuous.comp (hγ_cont N)))
  have hB_cont : ∀ N : ℕ, Continuous (B_N N) := fun N ↦
    continuous_sum_finset Finset.univ fun j _ ↦ continuous_sum_finset Finset.univ fun k _ ↦
      (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (j, k)).continuous.comp
        (hγ_cont N))).pow 2
  let K_n : ℝ := 2 * C_s ^ 2 * (n : ℝ) ^ 3 / (a * θ)
  have hE0_le : ∀ N : ℕ, E_N N 0 ≤ E₀ := fun N ↦ by
    dsimp only [E_N]; rw [modalLapEnergy_eq_sum_norm_sq, hγ_zero N]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [modalLiftWkp4_initialModalPoint]
      exact norm_weakLaplacian_galerkinInitialApprox_sq_le D hu₀_bc N j
  have hB_nn : ∀ N s, 0 ≤ B_N N s :=
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbarrier : ∀ (N : ℕ) {t : ℝ}, 0 ≤ t → E_N N t ≤ E_N N 0 ∧ 0 < θ - K_n * E_N N t := by
    intro N t ht
    have hK_le : K_n ≤ 2 * C_s ^ 2 * (7 : ℝ) ^ 3 / (a * θ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hn7) 3) (by positivity))
        (by positivity)
    have h0_pos : 0 < θ - K_n * E_N N 0 := by
      have hm1 := mul_le_mul hK_le (hE0_le N)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      dsimp only [a, θ, C_s, E₀] at hm1 ⊢; linarith
    exact le_initial_of_deriv_add_dissipation_le_zero (hE_cont N) (hB_nn N) (hE_deriv N)
      (fun s ↦ by
        linarith [clamped_modal_energy_ineq D hn7 hl hsub hθ hM_pos N (γ N s),
          mul_nonneg (show 0 ≤ θ / 2 by positivity) (hB_nn N s)])
      (by dsimp [K_n]; positivity) h0_pos ht
  have hV_eq_on_nonneg : ∀ (N : ℕ) {t : ℝ}, 0 ≤ t →
      V_clamp N (γ N t) = galerkinUnclamped D hn7 N (γ N t) := fun N {t} ht ↦ by
    have hnorm_sq : (D.eigval 0) ^ 2 * ‖γ N t‖ ^ 2 ≤ E_N N t := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hlam0_pos.le (D.eigval_ge_zero_mode k.1) 2) (sq_nonneg _)
    have hdiv : ‖γ N t‖ ^ 2 ≤ E₀ / (D.eigval 0) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hlam0_pos)).mpr
        (by linarith [hnorm_sq, (hbarrier N ht).1.trans (hE0_le N)])
    dsimp only [V_clamp, galerkinUnclamped]
    rw [radialClamp_eq_self (by dsimp [M]; linarith [Real.le_sqrt_of_sq_le hdiv])]
  have hdiss_ineq : ∀ (N : ℕ) {t : ℝ}, 0 ≤ t → E'_N N t + (θ / 2) * B_N N t ≤ 0 :=
    fun N {t} ht ↦ by
      linarith [clamped_modal_energy_ineq D hn7 hl hsub hθ hM_pos N (γ N t),
        mul_nonneg (hbarrier N ht).2.le (hB_nn N t)]
  have hint_diss : ∀ (N : ℕ) {t : ℝ}, 0 ≤ t →
      E_N N t + (θ / 2) * (∫ s in (0 : ℝ)..t, B_N N s) ≤ E₀ := fun N {t} ht ↦ by
    have hftc : ∫ s in (0 : ℝ)..t, E'_N N s = E_N N t - E_N N 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hE_deriv N s)
        ((hE'_cont N).intervalIntegrable 0 t)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) ht
      (((hE'_cont N).intervalIntegrable 0 t).add
        (((hB_cont N).intervalIntegrable 0 t).const_mul (θ / 2)))
      (intervalIntegrable_const (c := (0 : ℝ))) (fun s hs ↦ hdiss_ineq N hs.1)
    rw [intervalIntegral.integral_add ((hE'_cont N).intervalIntegrable 0 t)
          (((hB_cont N).intervalIntegrable 0 t).const_mul (θ / 2)),
        intervalIntegral.integral_const_mul, hftc, intervalIntegral.integral_zero] at hmono
    linarith [hE0_le N]
  have h2θ : (2 / θ) * (θ / 2) = 1 := by
    rw [div_mul_div_comm, mul_comm 2 θ, div_self (mul_ne_zero hθ.ne' two_ne_zero)]
  have hint_B_le : ∀ (N : ℕ) {t : ℝ}, 0 ≤ t →
      ∫ s in (0 : ℝ)..t, B_N N s ≤ (2 / θ) * E₀ := fun N {t} ht ↦ by
    have hEn_nn : 0 ≤ E_N N t :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [hint_diss N ht] : (θ / 2) * ∫ s in (0 : ℝ)..t, B_N N s ≤ E₀)
      (by positivity : 0 ≤ 2 / θ)
    rwa [← mul_assoc, h2θ, one_mul] at hmul
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := PDE.exists_norm_wkp_two_le_norm_weakLaplacian hn hΩ
  obtain ⟨C₄, hC₄_nn, hC₄⟩ := PDE.exists_norm_wkp_four_le_norm_bilaplacian hn hΩ
  let K_dt : ℝ := 2 + (n : ℝ) * C_s * Real.sqrt E₀
  have hv_clamp_cont : ∀ N : ℕ,
      Continuous (fun t : ℝ ↦ galerkinUnclamped D hn7 N (γ N (max 0 t))) := fun N ↦ by
    have hcongr : (fun t : ℝ ↦ galerkinUnclamped D hn7 N (γ N (max 0 t))) =
        fun t : ℝ ↦ V_clamp N (γ N (max 0 t)) :=
      funext fun t ↦ (hV_eq_on_nonneg N (le_max_left 0 t)).symm
    rw [hcongr]
    exact (hLip N).continuous.comp ((hγ_cont N).comp (continuous_const.max continuous_id))
  refine ⟨{
    u_gal := fun N t j ↦ modalLiftWkp4 D N j (γ N (max 0 t))
    ut_gal := fun N t j ↦ modalLiftLp D N j (galerkinUnclamped D hn7 N (γ N (max 0 t)))
    M_h2 := C₂ * Real.sqrt E₀
    M_h4 := C₄ * Real.sqrt ((2 / θ) * E₀)
    M_dt := K_dt * Real.sqrt ((2 / θ) * E₀)
    M_h2_nonneg := mul_nonneg hC₂_nn (Real.sqrt_nonneg _)
    M_h4_nonneg := mul_nonneg hC₄_nn (Real.sqrt_nonneg _)
    M_dt_nonneg := mul_nonneg (by dsimp [K_dt]; positivity) (Real.sqrt_nonneg _)
    initial_eq := fun N j ↦ by rw [max_self, hγ_zero N, modalLiftWkp4_initialModalPoint]
    u_cont := fun N ↦ continuous_pi fun j ↦
      (modalLiftWkp4 D N j).continuous.comp
        ((hγ_cont N).comp (continuous_const.max continuous_id))
    ut_cont := fun N ↦ continuous_pi fun j ↦
      (modalLiftLp D N j).continuous.comp (hv_clamp_cont N)
    dirichlet_u := fun N _ j ↦ firstOrder_modalLiftWkp4_mem_w1p0 D N j _
    dirichlet_laplacian := fun N _ j ↦ lowerOrder_weakLaplacian_modalLiftWkp4_mem_w1p0 D N j _
    bochner_ftc := fun N j {t} ht ↦ by
      rw [max_eq_right ht, max_self, value_modalLiftWkp4, value_modalLiftWkp4]
      have hint_eq : ∫ s in (0 : ℝ)..t,
            modalLiftLp D N j (galerkinUnclamped D hn7 N (γ N (max 0 s))) =
          ∫ s in (0 : ℝ)..t, modalLiftLp D N j (V_clamp N (γ N s)) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht] at hs; rw [max_eq_right hs.1, hV_eq_on_nonneg N hs.1]
      have hftc : ∫ s in (0 : ℝ)..t, modalLiftLp D N j (V_clamp N (γ N s)) =
          modalLiftLp D N j (γ N t) - modalLiftLp D N j (γ N 0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ (modalLiftLp D N j).hasFDerivAt.comp_hasDerivAt s (hγ_deriv N s))
          (((modalLiftLp D N j).continuous.comp
            ((hLip N).continuous.comp (hγ_cont N))).intervalIntegrable 0 t)
      rw [hint_eq, hftc, add_sub_cancel]
    galerkin_ode := fun N t j k hk ↦ by
      let x := γ N (max 0 t)
      have hsplit : modalLiftLp D N j (galerkinUnclamped D hn7 N x) +
          TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (modalLiftWkp4 D N j x)) +
          TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (modalLiftWkp4 D N j x)) +
          ksNonlinearityLp hn hn7 hΩ (fun i ↦ modalLiftWkp4 D N i x) j =
          modalLiftLp D N j (galerkinUnclamped D hn7 N x) + modalResidualLp D hn7 N x j := by
        rw [modalResidualLp]; abel
      rw [hsplit, inner_add_left, modalLiftLp_apply, inner_sum_basis_fin D _ hk,
        inner_modalResidualLp_basis D hn7 N x j ⟨k, hk⟩, add_neg_cancel]
    tendsto_initial_h2 := fun j ↦
      (tendsto_galerkinInitialApprox_h2 D hu₀_bc j).congr fun N ↦ by
        rw [max_self, hγ_zero N, modalLiftWkp4_initialModalPoint]
    decay_estimate := fun N {t} ht ↦ by
      rw [max_eq_right ht, ← modalLapEnergy_eq_sum_norm_sq]
      have hexp_le : E_N N t ≤ E_N N 0 * Real.exp (-(a ^ 2 * θ / 2) * (t - 0)) := by
        refine ODE.le_mul_exp_sub_of_hasDerivAt_le_const_mul ht
          (hE_cont N).continuousOn (fun s _ ↦ hE_deriv N s) (fun s hs ↦ ?_)
          t (right_mem_Icc.mpr ht)
        have hv_sum := steklov_navier_vector_sum hn_pos hl hsub
          (fun j ↦ modalLiftWkp4 D N j (γ N s))
          (fun j ↦ firstOrder_modalLiftWkp4_mem_w1p0 D N j _)
          (fun j ↦ lowerOrder_weakLaplacian_modalLiftWkp4_mem_w1p0 D N j _)
        have ha2_le : a ^ 2 * E_N N s ≤ B_N N s := by
          dsimp only [E_N, B_N]
          rw [modalLapEnergy_eq_sum_norm_sq, modalBilapEnergy_eq_sum_norm_sq]
          exact hv_sum.2.2.2.1
        linarith [hdiss_ineq N hs.1.le,
          mul_le_mul_of_nonneg_left ha2_le (show 0 ≤ θ / 2 by positivity)]
      rw [show -(a ^ 2 * θ / 2) * (t - 0) = -(a ^ 2 * θ * t / 2) by ring] at hexp_le
      exact hexp_le.trans (mul_le_mul_of_nonneg_right (hE0_le N) (Real.exp_pos _).le)
    energy_estimate := fun N {t} ht ↦ by
      rw [max_eq_right ht, ← modalLapEnergy_eq_sum_norm_sq]
      have hint_congr : (∫ s in (0 : ℝ)..t, ∑ j : Fin n,
          ‖TauCeti.Wkp.weakLaplacianL
            (PDE.weakLaplacianWkpL 2 (modalLiftWkp4 D N j (γ N (max 0 s))))‖ ^ 2) =
          ∫ s in (0 : ℝ)..t, B_N N s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht] at hs; rw [max_eq_right hs.1, ← modalBilapEnergy_eq_sum_norm_sq]
      rw [hint_congr]
      have hmul := mul_le_mul_of_nonneg_left (hint_diss N ht) (by positivity : 0 ≤ 2 / θ)
      rw [mul_add, ← mul_assoc (2 / θ), h2θ, one_mul] at hmul
      have hEn_nn : 0 ≤ E_N N t :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hEn_le : E_N N t ≤ (2 / θ) * E_N N t :=
        (one_mul (E_N N t)).symm.trans_le
          (mul_le_mul_of_nonneg_right ((one_le_div hθ).mpr (by linarith [hθ_lt1])) hEn_nn)
      linarith
    norm_h2_le := fun N {t} ht j ↦ by
      rw [max_eq_right ht]
      let f₂ := TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) (modalLiftWkp4 D N j (γ N t))
      have hfo : TauCeti.Wkp.lowerOrder 1 f₂ =
          TauCeti.Wkp.firstOrder 3 (modalLiftWkp4 D N j (γ N t)) := by
        apply TauCeti.W1p.ext_value
        rw [TauCeti.Wkp.value_lowerOrder_one, TauCeti.Wkp.value_lowerOrderIter,
          TauCeti.Wkp.value_firstOrder]
      have hc2 := hC₂ f₂ (hfo ▸ firstOrder_modalLiftWkp4_mem_w1p0 D N j _)
      rw [← PDE.value_weakLaplacianWkpL 2] at hc2
      have hsq_le : ‖TauCeti.Wkp.value 2
          (PDE.weakLaplacianWkpL 2 (modalLiftWkp4 D N j (γ N t)))‖ ^ 2 ≤ E₀ := by
        refine (Finset.single_le_sum
          (f := fun m : Fin n ↦
            ‖TauCeti.Wkp.value 2
              (PDE.weakLaplacianWkpL 2 (modalLiftWkp4 D N m (γ N t)))‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans ?_
        rw [← modalLapEnergy_eq_sum_norm_sq]
        exact (hbarrier N ht).1.trans (hE0_le N)
      exact hc2.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq_le) hC₂_nn)
    integral_norm_h4_sq_le := fun N {t} ht j ↦ by
      have hcont_u : Continuous (fun s : ℝ ↦ ‖modalLiftWkp4 D N j (γ N (max 0 s))‖ ^ 2) :=
        (((modalLiftWkp4 D N j).continuous.comp
          ((hγ_cont N).comp (continuous_const.max continuous_id))).norm).pow 2
      have hmono : ∫ s in (0 : ℝ)..t, ‖modalLiftWkp4 D N j (γ N (max 0 s))‖ ^ 2 ≤
          ∫ s in (0 : ℝ)..t, C₄ ^ 2 * B_N N s := by
        refine intervalIntegral.integral_mono_on ht (hcont_u.intervalIntegrable 0 t)
          (((hB_cont N).intervalIntegrable 0 t).const_mul (C₄ ^ 2)) fun s hs ↦ ?_
        rw [max_eq_right hs.1]
        have hsq := pow_le_pow_left₀ (norm_nonneg _)
          (hC₄ (modalLiftWkp4 D N j (γ N s)) (firstOrder_modalLiftWkp4_mem_w1p0 D N j _)
            (lowerOrder_weakLaplacian_modalLiftWkp4_mem_w1p0 D N j _)) 2
        rw [mul_pow] at hsq
        refine hsq.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C₄))
        dsimp only [B_N]; rw [modalBilapEnergy_eq_sum_norm_sq]
        exact Finset.single_le_sum
          (f := fun m : Fin n ↦ ‖TauCeti.Wkp.weakLaplacianL
            (PDE.weakLaplacianWkpL 2 (modalLiftWkp4 D N m (γ N s)))‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      rw [intervalIntegral.integral_const_mul] at hmono
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (2 / θ) * E₀)]
      exact hmono.trans (mul_le_mul_of_nonneg_left (hint_B_le N ht) (sq_nonneg C₄))
    integral_norm_dt_sq_le := fun N {t} ht j ↦ by
      have hv_cont : Continuous (fun s : ℝ ↦
          ‖modalLiftLp D N j (galerkinUnclamped D hn7 N (γ N (max 0 s)))‖ ^ 2) :=
        (((modalLiftLp D N j).continuous.comp (hv_clamp_cont N)).norm).pow 2
      have hmono : ∫ s in (0 : ℝ)..t,
            ‖modalLiftLp D N j (galerkinUnclamped D hn7 N (γ N (max 0 s)))‖ ^ 2 ≤
          ∫ s in (0 : ℝ)..t, K_dt ^ 2 * B_N N s := by
        refine intervalIntegral.integral_mono_on ht (hv_cont.intervalIntegrable 0 t)
          (((hB_cont N).intervalIntegrable 0 t).const_mul (K_dt ^ 2)) fun s hs ↦ ?_
        rw [max_eq_right hs.1]
        exact norm_modalLiftLp_unclamped_sq_le D hn7 hl hsub ha_ge1 N (γ N s)
          ((hbarrier N hs.1).1.trans (hE0_le N)) j
      rw [intervalIntegral.integral_const_mul] at hmono
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (2 / θ) * E₀)]
      exact hmono.trans (mul_le_mul_of_nonneg_left (hint_B_le N ht) (sq_nonneg K_dt))
  }⟩

/-! ### 4. Intended-Domain Non-Vacuity Witness on the Open Unit Ball -/

/-- Concrete smooth-domain inhabitation witness: for every dimension `2 ≤ n ≤ 7`, on the open unit
ball `B(0, 1) ⊆ (-1, 1)ⁿ` in `ℝⁿ`, there exist a `DirichletEigenbasis D` and nonzero initial data
`u₀ ∈ (W^{2,2}(B(0, 1)) ∩ H¹₀(B(0, 1)))ⁿ` satisfying `θ = 1 - 1 / a > 0`, the smallness
inequality, and `Nonempty (GalerkinApproxSequence hn hn7 (-1) 1 D u₀)` with `u₀ ≠ 0`. -/
theorem exists_unitBall_galerkinApproxSequence {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7) :
    let Ω : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, Metric.isOpen_ball⟩
    let l₀ : Fin n → ℝ := fun _ ↦ -1
    let l₁ : Fin n → ℝ := fun _ ↦ 1
    let hΩ := TauCeti.PDE.isSmoothBoundedDomain_ball
      (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one
    let hΩ_ne := Metric.nonempty_ball (x := (0 : EuclideanSpace ℝ (Fin n))).mpr zero_lt_one
    ∃ (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne)
      (u₀ : Fin n → TauCeti.Wkp volume Ω 2 2),
      Ω ≤ TauCeti.PDE.openBox l₀ l₁ ∧
      0 < 1 - 1 / PDE.boxSteklovConst l₀ l₁ ∧
      u₀ ≠ 0 ∧
      (∀ j, TauCeti.Wkp.firstOrder 1 (u₀ j) ∈ TauCeti.w1p0Submodule volume Ω 2) ∧
      Nonempty (GalerkinApproxSequence hn hn7 l₀ l₁ D u₀) := by
  dsimp only
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, Metric.isOpen_ball⟩
  let l₀ : Fin n → ℝ := fun _ ↦ -1
  let l₁ : Fin n → ℝ := fun _ ↦ 1
  have hl : ∀ i : Fin n, l₀ i < l₁ i := fun _ ↦ by norm_num [l₀, l₁]
  have hsub : Ω ≤ TauCeti.PDE.openBox l₀ l₁ := fun x hx ↦ by
    rw [TauCeti.PDE.mem_openBox_iff]; intro i
    have h1 : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
    exact abs_lt.mp ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i :
      |x i| ≤ ‖x‖).trans_lt h1)
  have ha_gt1 : 1 < PDE.boxSteklovConst l₀ l₁ := by
    rw [PDE.boxSteklovConst_def]
    simp only [l₀, l₁, sub_neg_eq_add, one_add_one_eq_two, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
    nlinarith
  have ha_pos : 0 < PDE.boxSteklovConst l₀ l₁ := zero_lt_one.trans ha_gt1
  have hθ : 0 < 1 - 1 / PDE.boxSteklovConst l₀ l₁ := by
    linarith [(div_lt_one ha_pos).mpr ha_gt1]
  obtain ⟨D, _, _⟩ := PDE.exists_dirichletEigenbasis_unitBall hn
  let hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    TauCeti.PDE.isSmoothBoundedDomain_ball (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one
  let C_s : ℝ := navierSupConst hn hn7 hΩ
  have hCs_nn : 0 ≤ C_s := navierSupConst_nonneg hn hn7 hΩ
  let θ : ℝ := 1 - 1 / PDE.boxSteklovConst l₀ l₁
  let K7 : ℝ := 2 * C_s ^ 2 * (7 : ℝ) ^ 3 / (PDE.boxSteklovConst l₀ l₁ * θ)
  let N₀ : ℝ := ‖TauCeti.Wkp.weakLaplacianL (D.eigfunWkp 2 0)‖ ^ 2
  have hK7_nn : 0 ≤ K7 := by dsimp [K7]; positivity
  let ε : ℝ := Real.sqrt (θ / (2 * (K7 * N₀ + 1)))
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  let i₀ : Fin n := ⟨0, by omega⟩
  let u₀ : Fin n → TauCeti.Wkp volume Ω 2 2 :=
    fun j ↦ if j = i₀ then ε • D.eigfunWkp 2 0 else 0
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hi₀ : u₀ i₀ = 0 := congrFun h0 i₀
    dsimp only [u₀] at hi₀; simp only [↓reduceIte] at hi₀
    have hv0 : TauCeti.Wkp.value 2 (0 : TauCeti.Wkp volume Ω 2 2) = 0 := by
      rw [← TauCeti.Wkp.valueL_apply, map_zero]
    have hval := congrArg (TauCeti.Wkp.value 2) hi₀
    rw [TauCeti.Wkp.value_smul, D.value_eigfunWkp, hv0] at hval
    have hnorm := congrArg norm hval
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, D.basis.orthonormal.1 0, mul_one,
      norm_zero] at hnorm
    exact hε_pos.ne' hnorm
  have hu₀_bc : ∀ j, TauCeti.Wkp.firstOrder 1 (u₀ j) ∈ TauCeti.w1p0Submodule volume Ω 2 :=
    fun j ↦ by
      dsimp only [u₀]; split_ifs
      · rw [← TauCeti.Wkp.firstOrderL_apply, map_smul, TauCeti.Wkp.firstOrderL_apply]
        exact Submodule.smul_mem _ _ (D.firstOrder_eigfunWkp_mem_w1p0 1 0)
      · rw [← TauCeti.Wkp.firstOrderL_apply, map_zero]; exact Submodule.zero_mem _
  have hsmall : 0 < θ - K7 * ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 := by
    have hsum_eq : ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 = ε ^ 2 * N₀ := by
      have hterm : ∀ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 =
          if j = i₀ then ε ^ 2 * N₀ else 0 := fun j ↦ by
        dsimp only [u₀]; split_ifs
        · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, mul_pow]
        · rw [map_zero, norm_zero, zero_pow two_ne_zero]
      simp_rw [hterm]; simp
    rw [hsum_eq]
    have hε_sq : ε ^ 2 = θ / (2 * (K7 * N₀ + 1)) := Real.sq_sqrt (by positivity)
    have hden_pos : 0 < K7 * N₀ + 1 := by positivity
    have hprod_le : K7 * (ε ^ 2 * N₀) ≤ θ / 2 := by
      rw [hε_sq]
      calc K7 * (θ / (2 * (K7 * N₀ + 1)) * N₀)
          = (θ / 2) * ((K7 * N₀) / (K7 * N₀ + 1)) := by field_simp [hden_pos.ne']
        _ ≤ (θ / 2) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one hden_pos).mpr (by linarith)) (by positivity)
        _ = θ / 2 := mul_one _
    linarith
  exact ⟨D, u₀, hsub, hθ, hu₀_ne, hu₀_bc,
    exists_galerkinApproxSequence hn hn7 hl hsub hΩ
      (Metric.nonempty_ball.mpr zero_lt_one) D hθ u₀ hu₀_bc hsmall⟩

end EstimateI

end Papers.arxiv_2203_14739

end
end
