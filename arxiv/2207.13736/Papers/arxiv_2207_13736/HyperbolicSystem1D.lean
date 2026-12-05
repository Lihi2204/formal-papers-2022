module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Hong, Jing-Mei Qiu, "A mass
   conservative Eulerian-Lagrangian Runge-Kutta discontinuous Galerkin method for wave equations
   with large time stepping", arXiv:2207.13736 (v1), https://arxiv.org/abs/2207.13736. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13736.MeshAndProjection
public import PaperLib.Analysis.NonlinearKineticDecoupling.StrictlyHyperbolic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Diagonal

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Hyperbolic Wave Systems, Eigen-Decompositions, and Non-Mass-Conservative Schemes

Formalizes Sections 1 and 3.1(3) (up to the consistent eigenvector decomposition) of Hong–Qiu
(`arXiv:2207.13736v1`).

## Main declarations

* `Papers.arxiv_2207_13736.IsGeneralWaveEq`,
  `Papers.arxiv_2207_13736.IsGeneralHyperbolicSystem`,
  `Papers.arxiv_2207_13736.generalWaveEq_implies_system`:
  general $d$-dimensional second-order wave equation `\eqref{general_linearwave}`, first-order
  hyperbolic system `\eqref{general_hypersystem}`, and smooth reduction via Clairaut symmetry.
* `Papers.arxiv_2207_13736.waveMatrix1D`, `Papers.arxiv_2207_13736.IsWaveEq1D`,
  `Papers.arxiv_2207_13736.IsWaveSystem1D`,
  `Papers.arxiv_2207_13736.waveEq1D_iff_waveSystem1D`:
  1D wave equation `\eqref{2d_hcl}` and its $2 \times 2$ first-order system `\eqref{eq: 1d_system}`.
* `Papers.arxiv_2207_13736.waveEigval1D`, `Papers.arxiv_2207_13736.waveRightEigMatrix`,
  `Papers.arxiv_2207_13736.waveLeftEigMatrix`,
  `Papers.arxiv_2207_13736.waveMatrix1D_eq_eigDecomp`,
  `Papers.arxiv_2207_13736.isStrictlyHyperbolicOn_waveFlux1D`:
  eigen-decomposition `\eqref{eigenvecterandarepresent}` and bridge to
  `MeasureTheory.IsStrictlyHyperbolicOn`.
* `Papers.arxiv_2207_13736.eigPickupVec`,
  `Papers.arxiv_2207_13736.eigPickup_sum_eq_basis`,
  `Papers.arxiv_2207_13736.wave_pickup_u1`, `Papers.arxiv_2207_13736.wave_pickup_u2`,
  `Papers.arxiv_2207_13736.deriv_eigPickup_sum_zero`:
  consistent global eigenvector approximations `(R_p, R_p⁻¹)`
  (`\eqref{approxieigenvecterandarepresent}`, `\eqref{eq: pickupu1u2}`, and Remark
  `algorithm_Q.tex:1473–1476`).
* `Papers.arxiv_2207_13736.nmcForwardEulerCellIntegral`,
  `Papers.arxiv_2207_13736.nmc_remark_part1_flux_mismatch`,
  `Papers.arxiv_2207_13736.nmc_remark_part2_initial_mass_mismatch`:
  non-mass-conservative (NMC) scheme (`\eqref{nmcapproxieigenvecterandarepresent}`–
  `algorithm_Q.tex:769`) and constructive proofs of both failure modes in Remark
  `algorithm_Q.tex:771–778`.

## Source correspondence

* `intro.tex`:
  * Sec 1 (lines 3–17): `\eqref{general_linearwave}` and `\eqref{general_hypersystem}`.
* `algorithm_Q.tex`:
  * Sec 3.1 (lines 331–410): `\eqref{2d_hcl}`, `\eqref{eq: 1d_system}`,
    `\eqref{eigenvecterandarepresent}`.
  * Sec 3.1 Step (3) NMC (lines 614–778): `\eqref{nmcapproxieigenvecterandarepresent}`,
    `\eqref{nmcapproxieigenvectora}`, `\eqref{nonmassconserveeqn of v1}`,
    `\eqref{nonmassconserveeqn of v2}`, `\eqref{NMCeqn:integralu1}`, Forward-Euler
    (lines 759–769), Remark (lines 771–778).
  * Sec 3.1 Step (3) continuous eigenvectors (lines 792–833):
    `\eqref{approxieigenvecterandarepresent}`, `\eqref{eq: pickupu1u2}`.

## Formalization Notes

None in the declarations of this module.
-/

@[expose] public section

namespace Papers.arxiv_2207_13736

open MeasureTheory Set

/-! ### General Multi-Dimensional Wave Equation & First-Order System
(`\eqref{general_linearwave}`–`\eqref{general_hypersystem}`) -/

section GeneralWaveAndSystem

/-- Second-order $d$-dimensional wave equation `\eqref{general_linearwave}`:
$u_{tt} - \nabla \cdot (\mathbf{Q}(\mathbf{x}, t) \nabla u) = 0$ with
$\mathbf{Q} = \mathrm{diag}(q_1, \dots, q_d)$. -/
noncomputable def IsGeneralWaveEq {d : ℕ} (q : Fin d → (Fin d → ℝ) → ℝ → ℝ)
    (u : (Fin d → ℝ) → ℝ → ℝ) : Prop :=
  ∀ (x : Fin d → ℝ) (t : ℝ),
    deriv (fun τ ↦ deriv (u x) τ) t -
      ∑ j : Fin d, deriv (fun s ↦ q j (Function.update x j s) t *
        deriv (fun r ↦ u (Function.update x j r) t) s) (x j) = 0

@[simp, grind =]
theorem isGeneralWaveEq_iff {d : ℕ} (q : Fin d → (Fin d → ℝ) → ℝ → ℝ)
    (u : (Fin d → ℝ) → ℝ → ℝ) :
    IsGeneralWaveEq q u ↔
      ∀ (x : Fin d → ℝ) (t : ℝ),
        deriv (fun τ ↦ deriv (u x) τ) t -
          ∑ j : Fin d, deriv (fun s ↦ q j (Function.update x j s) t *
            deriv (fun r ↦ u (Function.update x j r) t) s) (x j) = 0 :=
  Iff.rfl

/-- First-order $d$-dimensional linear hyperbolic system `\eqref{general_hypersystem}`:
$U_t + \sum_{j=1}^d (A_j(\mathbf{x}, t) U)_{x_j} = 0$. -/
noncomputable def IsGeneralHyperbolicSystem {d m : ℕ}
    (A : Fin d → (Fin d → ℝ) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (U : (Fin d → ℝ) → ℝ → Fin m → ℝ) : Prop :=
  ∀ (x : Fin d → ℝ) (t : ℝ) (i : Fin m),
    deriv (fun τ ↦ U x τ i) t +
      ∑ j : Fin d, deriv (fun s ↦
        (A j (Function.update x j s) t).mulVec (U (Function.update x j s) t) i) (x j) = 0

@[simp, grind =]
theorem isGeneralHyperbolicSystem_iff {d m : ℕ}
    (A : Fin d → (Fin d → ℝ) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (U : (Fin d → ℝ) → ℝ → Fin m → ℝ) :
    IsGeneralHyperbolicSystem A U ↔
      ∀ (x : Fin d → ℝ) (t : ℝ) (i : Fin m),
        deriv (fun τ ↦ U x τ i) t +
          ∑ j : Fin d, deriv (fun s ↦
            (A j (Function.update x j s) t).mulVec (U (Function.update x j s) t) i) (x j) = 0 :=
  Iff.rfl

/-- Flux coefficient matrices $A_j(\mathbf{x}, t) \in \mathbb{R}^{(d+1)\times(d+1)}$ rewriting
`\eqref{general_linearwave}` into `\eqref{general_hypersystem}` on state $(u_t, u_{x_1}, \dots,
u_{x_d})^T$. -/
def generalWaveMatrix {d : ℕ} (q : Fin d → (Fin d → ℝ) → ℝ → ℝ) (j : Fin d)
    (x : Fin d → ℝ) (t : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun r c ↦
    if r = 0 ∧ c = j.succ then -q j x t
    else if r = j.succ ∧ c = 0 then -1
    else 0

/-- First-order state vector $U = (u_t, \partial_{x_1} u, \dots, \partial_{x_d} u)^T$ associated
with scalar wave field $u(\mathbf{x}, t)$. -/
noncomputable def generalWaveState {d : ℕ} (u : (Fin d → ℝ) → ℝ → ℝ)
    (x : Fin d → ℝ) (t : ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons (deriv (u x) t) fun j ↦ deriv (fun r ↦ u (Function.update x j r) t) (x j)

private lemma mulVec_generalWaveMatrix_zero {d : ℕ} (q : Fin d → (Fin d → ℝ) → ℝ → ℝ)
    (j : Fin d) (x : Fin d → ℝ) (t : ℝ) (v : Fin (d + 1) → ℝ) :
    (generalWaveMatrix q j x t).mulVec v 0 = -q j x t * v j.succ := by
  have hzero : (0 : Fin (d + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  simp [Matrix.mulVec, dotProduct, generalWaveMatrix, Matrix.of_apply, hzero]

private lemma mulVec_generalWaveMatrix_succ {d : ℕ} (q : Fin d → (Fin d → ℝ) → ℝ → ℝ)
    (j k : Fin d) (x : Fin d → ℝ) (t : ℝ) (v : Fin (d + 1) → ℝ) :
    (generalWaveMatrix q j x t).mulVec v k.succ = if j = k then -v 0 else 0 := by
  simp only [Matrix.mulVec, dotProduct, generalWaveMatrix, Matrix.of_apply]
  have hterm : ∀ c : Fin (d + 1),
      (if k.succ = (0 : Fin (d + 1)) ∧ c = j.succ then -q j x t
        else if k.succ = j.succ ∧ c = 0 then -1 else 0) * v c =
        if c = 0 ∧ j = k then -v 0 else 0 := fun c ↦ by
    have hnz : k.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero k
    by_cases hc : c = 0 <;> by_cases hjk : j = k
    · subst hc hjk; simp [hnz]
    · subst hc; simp [hnz, Fin.succ_inj, hjk, Ne.symm hjk]
    · subst hjk; simp [hnz, hc]
    · simp [hnz, hc]
  simp_rw [hterm]
  by_cases hjk : j = k
  · simp [hjk]
  · simp [hjk]

private lemma hasDerivAt_update {d : ℕ} (x : Fin d → ℝ) (k : Fin d) (s : ℝ) :
    HasDerivAt (Function.update x k) (Pi.single k (1 : ℝ)) s := by
  rw [hasDerivAt_pi]
  intro i
  by_cases hi : i = k
  · subst hi
    simpa [Pi.single_eq_same] using
      (hasDerivAt_id s).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ Function.update_self i τ x)
  · simpa [Pi.single_eq_of_ne hi] using
      (hasDerivAt_const s (x i)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ Function.update_of_ne hi τ x)

private lemma deriv_update_comm_of_contDiff_two {d : ℕ} {u : (Fin d → ℝ) → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x : Fin d → ℝ) (t : ℝ) (k : Fin d) :
    deriv (fun τ ↦ deriv (fun r ↦ u (Function.update x k r) τ) (x k)) t =
      deriv (fun s ↦ deriv (fun τ ↦ u (Function.update x k s) τ) t) (x k) := by
  let g := Function.uncurry u
  have hg_diff : ∀ y : (Fin d → ℝ) × ℝ, DifferentiableAt ℝ g y := fun y ↦
    (hu.contDiffAt (x := y)).differentiableAt (by simp)
  have hg'_diff : DifferentiableAt ℝ (fderiv ℝ g) (x, t) :=
    ((hu.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).contDiffAt (x := (x, t))).differentiableAt
      (by simp)
  have hdx_eq : ∀ τ : ℝ, deriv (fun r ↦ u (Function.update x k r) τ) (x k) =
      fderiv ℝ g (x, τ) (Pi.single k (1 : ℝ), 0) := fun τ ↦ by
    have hpath : HasDerivAt (fun r ↦ (Function.update x k r, τ)) (Pi.single k 1, 0) (x k) :=
      (hasDerivAt_update x k (x k)).prodMk (hasDerivAt_const (x k) τ)
    have hg_upd : DifferentiableAt ℝ g (Function.update x k (x k), τ) := by
      rw [Function.update_eq_self]
      exact hg_diff (x, τ)
    have hcomp := hg_upd.hasFDerivAt.comp_hasDerivAt (x k) hpath
    rw [Function.update_eq_self] at hcomp
    exact hcomp.deriv
  have hdt_eq : ∀ s : ℝ, deriv (fun τ ↦ u (Function.update x k s) τ) t =
      fderiv ℝ g (Function.update x k s, t) (0, 1) := fun s ↦ by
    have hpath : HasDerivAt (fun τ ↦ (Function.update x k s, τ)) (0, 1) t :=
      (hasDerivAt_const t (Function.update x k s)).prodMk (hasDerivAt_id t)
    exact ((hg_diff (Function.update x k s, t)).hasFDerivAt.comp_hasDerivAt t hpath).deriv
  simp_rw [hdx_eq, hdt_eq]
  have h1 : HasDerivAt (fun τ ↦ fderiv ℝ g (x, τ) (Pi.single k 1, 0))
      ((fderiv ℝ (fderiv ℝ g) (x, t) (0, 1)) (Pi.single k 1, 0)) t := by
    have hpath : HasDerivAt (fun τ ↦ (x, τ)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hF := hg'_diff.hasFDerivAt.comp_hasDerivAt t hpath
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt
      t hF
  have h2 : HasDerivAt (fun s ↦ fderiv ℝ g (Function.update x k s, t) (0, 1))
      ((fderiv ℝ (fderiv ℝ g) (x, t) (Pi.single k 1, 0)) (0, 1)) (x k) := by
    have hpath : HasDerivAt (fun s ↦ (Function.update x k s, t)) (Pi.single k 1, 0) (x k) :=
      (hasDerivAt_update x k (x k)).prodMk (hasDerivAt_const (x k) t)
    have hg'_upd : DifferentiableAt ℝ (fderiv ℝ g) (Function.update x k (x k), t) := by
      rw [Function.update_eq_self]
      exact hg'_diff
    have hF := hg'_upd.hasFDerivAt.comp_hasDerivAt (x k) hpath
    have hF' : HasDerivAt (fun s ↦ fderiv ℝ g (Function.update x k s, t))
        (fderiv ℝ (fderiv ℝ g) (x, t) (Pi.single k 1, 0)) (x k) := by
      rwa [Function.update_eq_self] at hF
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : Fin d → ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt
      (x k) hF'
  rw [h1.deriv, h2.deriv]
  exact ((hu.contDiffAt (x := (x, t))).isSymmSndFDerivAt (by simp)).eq (0, 1) (Pi.single k 1, 0)

/-- Any $C^2$ solution of `\eqref{general_linearwave}` solves the first-order hyperbolic system
`\eqref{general_hypersystem}` with coefficient matrices `generalWaveMatrix` and state
`generalWaveState`. -/
theorem generalWaveEq_implies_system {d : ℕ} (q : Fin d → (Fin d → ℝ) → ℝ → ℝ)
    (u : (Fin d → ℝ) → ℝ → ℝ) (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hwave : IsGeneralWaveEq q u) :
    IsGeneralHyperbolicSystem (generalWaveMatrix q) (generalWaveState u) := by
  intro x t i
  induction i using Fin.cases with
  | zero =>
    have hsum : ∀ j : Fin d,
        deriv (fun s ↦ (generalWaveMatrix q j (Function.update x j s) t).mulVec
          (generalWaveState u (Function.update x j s) t) 0) (x j) =
          -deriv (fun s ↦ q j (Function.update x j s) t *
            deriv (fun r ↦ u (Function.update x j r) t) s) (x j) := fun j ↦ by
      have hfun : (fun s ↦ (generalWaveMatrix q j (Function.update x j s) t).mulVec
          (generalWaveState u (Function.update x j s) t) 0) =
          fun s ↦ -(q j (Function.update x j s) t *
            deriv (fun r ↦ u (Function.update x j r) t) s) := by
        ext s
        rw [mulVec_generalWaveMatrix_zero]
        have hcomp : generalWaveState u (Function.update x j s) t j.succ =
            deriv (fun r ↦ u (Function.update x j r) t) s := by
          simp [generalWaveState, Function.update_idem, Function.update_self]
        rw [hcomp, neg_mul]
      rw [hfun, deriv.fun_neg]
    simp_rw [hsum, Finset.sum_neg_distrib]
    change deriv (fun τ ↦ deriv (u x) τ) t + -∑ j : Fin d, _ = 0
    rw [← sub_eq_add_neg]
    exact hwave x t
  | succ k =>
    have hterm : ∀ j : Fin d,
        deriv (fun s ↦ (generalWaveMatrix q j (Function.update x j s) t).mulVec
          (generalWaveState u (Function.update x j s) t) k.succ) (x j) =
          if j = k then -deriv (fun s ↦ deriv (u (Function.update x k s)) t) (x k) else 0 :=
      fun j ↦ by
      have hfun : (fun s ↦ (generalWaveMatrix q j (Function.update x j s) t).mulVec
          (generalWaveState u (Function.update x j s) t) k.succ) =
          fun s ↦ if j = k then -deriv (u (Function.update x j s)) t else 0 := by
        ext s
        rw [mulVec_generalWaveMatrix_succ]
        simp [generalWaveState]
      rw [hfun]
      by_cases hjk : j = k
      · subst hjk; simp [deriv.fun_neg]
      · simp [hjk]
    simp_rw [hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hlhs : deriv (fun τ ↦ generalWaveState u x τ k.succ) t =
        deriv (fun τ ↦ deriv (fun r ↦ u (Function.update x k r) τ) (x k)) t := by
      simp [generalWaveState]
    rw [hlhs, deriv_update_comm_of_contDiff_two hu x t k, add_neg_cancel]

end GeneralWaveAndSystem

/-! ### 1D Wave Equation `\eqref{2d_hcl}` and $2 \times 2$ Hyperbolic System
(`\eqref{eq: 1d_system}`) -/

section WaveSystem1D

/-- 1D wave system matrix $A(x) = \begin{bmatrix} 0 & -a^2(x) \\ -1 & 0 \end{bmatrix}$ from
`\eqref{eq: 1d_system}`. -/
def waveMatrix1D (a : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -(a x) ^ 2; -1, 0]

/-- Source vector $F(x, t) = [f(x, t), 0]^T$ from `\eqref{eq: 1d_system}`. -/
def waveSource1D (f : ℝ → ℝ → ℝ) (x t : ℝ) : Fin 2 → ℝ :=
  ![f x t, 0]

/-- Second-order 1D scalar wave equation `\eqref{2d_hcl}`: $u_{tt} = (a^2(x) u_x)_x + f(x, t)$. -/
noncomputable def IsWaveEq1D (a : ℝ → ℝ) (f u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    deriv (fun τ ↦ deriv (u x) τ) t =
      deriv (fun y ↦ (a y) ^ 2 * deriv (fun z ↦ u z t) y) x + f x t

/-- First-order 1D linear hyperbolic system `\eqref{eq: 1d_system}`:
$U_t + (A(x) U)_x = F(x, t)$. -/
noncomputable def IsWaveSystem1D (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (U : ℝ → ℝ → Fin 2 → ℝ) : Prop :=
  ∀ (x t : ℝ) (i : Fin 2),
    deriv (fun τ ↦ U x τ i) t + deriv (fun y ↦ (waveMatrix1D a y).mulVec (U y t) i) x =
      waveSource1D f x t i

/-- First-order state vector $U(x, t) = [u_t(x, t), u_x(x, t)]^T$ associated with `u`. -/
noncomputable def waveStateOfScalar (u : ℝ → ℝ → ℝ) (x t : ℝ) : Fin 2 → ℝ :=
  ![deriv (u x) t, deriv (fun y ↦ u y t) x]

private lemma mulVec_waveMatrix1D_zero (a : ℝ → ℝ) (x : ℝ) (v : Fin 2 → ℝ) :
    (waveMatrix1D a x).mulVec v 0 = -(a x) ^ 2 * v 1 := by
  simp [waveMatrix1D, Matrix.mulVec, dotProduct]

private lemma mulVec_waveMatrix1D_one (a : ℝ → ℝ) (x : ℝ) (v : Fin 2 → ℝ) :
    (waveMatrix1D a x).mulVec v 1 = -v 0 := by
  simp [waveMatrix1D, Matrix.mulVec, dotProduct]

private lemma mixed_partial_1d_eq_of_contDiff_two {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    deriv (fun τ ↦ deriv (fun y ↦ u y τ) x) t = deriv (fun y ↦ deriv (u y) t) x := by
  let g := Function.uncurry u
  have hg_diff : ∀ p : ℝ × ℝ, DifferentiableAt ℝ g p := fun p ↦
    (hu.contDiffAt (x := p)).differentiableAt (by simp)
  have hg'_diff : DifferentiableAt ℝ (fderiv ℝ g) (x, t) :=
    ((hu.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).contDiffAt (x := (x, t))).differentiableAt
      (by simp)
  have hdx : ∀ τ : ℝ, deriv (fun y ↦ u y τ) x = fderiv ℝ g (x, τ) (1, 0) := fun τ ↦ by
    have hp : HasDerivAt (fun y ↦ (y, τ)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x τ)
    exact ((hg_diff (x, τ)).hasFDerivAt.comp_hasDerivAt x hp).deriv
  have hdt : ∀ y : ℝ, deriv (u y) t = fderiv ℝ g (y, t) (0, 1) := fun y ↦ by
    have hp : HasDerivAt (fun τ ↦ (y, τ)) (0, 1) t :=
      (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
    exact ((hg_diff (y, t)).hasFDerivAt.comp_hasDerivAt t hp).deriv
  simp_rw [hdx, hdt]
  have h1 : HasDerivAt (fun τ ↦ fderiv ℝ g (x, τ) (1, 0))
      ((fderiv ℝ (fderiv ℝ g) (x, t) (0, 1)) (1, 0)) t := by
    have hp : HasDerivAt (fun τ ↦ (x, τ)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t
      (hg'_diff.hasFDerivAt.comp_hasDerivAt t hp)
  have h2 : HasDerivAt (fun y ↦ fderiv ℝ g (y, t) (0, 1))
      ((fderiv ℝ (fderiv ℝ g) (x, t) (1, 0)) (0, 1)) x := by
    have hp : HasDerivAt (fun y ↦ (y, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt x
      (hg'_diff.hasFDerivAt.comp_hasDerivAt x hp)
  rw [h1.deriv, h2.deriv]
  exact ((hu.contDiffAt (x := (x, t))).isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)

/-- **Equivalence between 1D wave PDE `\eqref{2d_hcl}` and first-order system
`\eqref{eq: 1d_system}`** for any $C^2$ scalar solution `u`. -/
theorem waveEq1D_iff_waveSystem1D (a : ℝ → ℝ) (f u : ℝ → ℝ → ℝ)
    (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    IsWaveEq1D a f u ↔ IsWaveSystem1D a f (waveStateOfScalar u) := by
  constructor
  · intro h x t i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have hmul : (fun y ↦ (waveMatrix1D a y).mulVec (waveStateOfScalar u y t) 0) =
          fun y ↦ -((a y) ^ 2 * deriv (fun z ↦ u z t) y) := by
        ext y
        rw [mulVec_waveMatrix1D_zero, waveStateOfScalar]
        simp [neg_mul]
      rw [hmul, deriv.fun_neg]
      dsimp [waveStateOfScalar, waveSource1D]
      have hxt := h x t
      linarith
    · have hmul : (fun y ↦ (waveMatrix1D a y).mulVec (waveStateOfScalar u y t) 1) =
          fun y ↦ -deriv (u y) t := by
        ext y
        rw [mulVec_waveMatrix1D_one, waveStateOfScalar]
        rfl
      rw [hmul, deriv.fun_neg]
      dsimp [waveStateOfScalar, waveSource1D]
      rw [mixed_partial_1d_eq_of_contDiff_two hu x t, add_neg_cancel]
  · intro h x t
    have h0 := h x t 0
    have hmul : (fun y ↦ (waveMatrix1D a y).mulVec (waveStateOfScalar u y t) 0) =
        fun y ↦ -((a y) ^ 2 * deriv (fun z ↦ u z t) y) := by
      ext y
      rw [mulVec_waveMatrix1D_zero, waveStateOfScalar]
      simp [neg_mul]
    rw [hmul, deriv.fun_neg] at h0
    dsimp [waveStateOfScalar, waveSource1D] at h0
    linarith

end WaveSystem1D

/-! ### Eigen-Decomposition `\eqref{eigenvecterandarepresent}` & Strict Hyperbolicity -/

section EigenDecomposition

/-- Characteristic eigenvalues $\lambda^{(1)}(x) = a(x)$ and $\lambda^{(2)}(x) = -a(x)$ of
`waveMatrix1D a x`. -/
def waveEigval1D (a : ℝ → ℝ) : Fin 2 → ℝ → ℝ :=
  ![a, fun x ↦ -a x]

/-- Diagonal eigenvalue matrix $\Lambda(x) = \mathrm{diag}(a(x), -a(x))$. -/
def waveEigDiag1D (a : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![a x, -a x]

/-- Right eigenvector matrix $R(x) = \begin{bmatrix} -a(x) & a(x) \\ 1 & 1 \end{bmatrix}$ from
`\eqref{eigenvecterandarepresent}`. -/
def waveRightEigMatrix (a : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-a x, a x; 1, 1]

/-- Left eigenvector matrix $R^{-1}(x) = \begin{bmatrix} -\frac{1}{2a(x)} & \frac12 \\
\frac{1}{2a(x)} & \frac12 \end{bmatrix}$ from `\eqref{eigenvecterandarepresent}`. -/
noncomputable def waveLeftEigMatrix (a : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(-1) / (2 * a x), 1 / 2; 1 / (2 * a x), 1 / 2]

/-- Right-left inverse relation $R(x) R^{-1}(x) = I$ whenever $a(x) \neq 0$. -/
theorem waveRightEigMatrix_mul_left {a : ℝ → ℝ} {x : ℝ} (ha : a x ≠ 0) :
    waveRightEigMatrix a x * waveLeftEigMatrix a x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [waveRightEigMatrix, waveLeftEigMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [ha] <;> ring

/-- Left-right inverse relation $R^{-1}(x) R(x) = I$ whenever $a(x) \neq 0$. -/
theorem waveLeftEigMatrix_mul_right {a : ℝ → ℝ} {x : ℝ} (ha : a x ≠ 0) :
    waveLeftEigMatrix a x * waveRightEigMatrix a x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [waveRightEigMatrix, waveLeftEigMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [ha] <;> ring

/-- Exact spectral factorization $A(x) = R(x)\Lambda(x)R^{-1}(x)$
(`\eqref{eigenvecterandarepresent}`) whenever $a(x) \neq 0$. -/
theorem waveMatrix1D_eq_eigDecomp {a : ℝ → ℝ} {x : ℝ} (ha : a x ≠ 0) :
    waveMatrix1D a x =
      waveRightEigMatrix a x * waveEigDiag1D a x * waveLeftEigMatrix a x := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [waveEigDiag1D, Matrix.diagonal_mul, Fin.sum_univ_two, Fin.isValue]
  fin_cases i <;> fin_cases j <;>
    simp [waveMatrix1D, waveRightEigMatrix, waveLeftEigMatrix] <;>
    field_simp [ha] <;> ring

/-- **Bridge to `PaperLib.MeasureTheory.IsStrictlyHyperbolicOn`**: for any constant positive
wave speed $a_0 > 0$, the 1D wave flux $F(U) = A(a_0) U$ on `EuclideanSpace ℝ (Fin 2)` is
strictly hyperbolic on `Set.univ`, with sorted eigenvalues $\lambda_0 = -a_0 < \lambda_1 = a_0$,
unit right eigenvectors, and dual left eigenvectors. -/
theorem isStrictlyHyperbolicOn_waveFlux1D {a₀ : ℝ} (ha₀ : 0 < a₀) :
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun U ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(a₀ ^ 2) * U 1, -U 0]
        map_add' := fun u v ↦ by
          ext i
          fin_cases i
          · simp; ring
          · simp; ring
        map_smul' := fun c u ↦ by
          ext i
          fin_cases i
          · simp; ring
          · simp
        cont := by
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
          rw [continuous_pi_iff]
          intro i
          fin_cases i
          · exact ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous))
          · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.neg }
    let s : ℝ := Real.sqrt (a₀ ^ 2 + 1)
    let r : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      ![fun _ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a₀ / s, 1 / s],
        fun _ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-a₀ / s, 1 / s]]
    let l : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      ![fun _ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s / (2 * a₀), s / 2],
        fun _ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-s / (2 * a₀), s / 2]]
    MeasureTheory.IsStrictlyHyperbolicOn Set.univ L ![fun _ ↦ -a₀, fun _ ↦ a₀] r l := by
  intro L s r l
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = a₀ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  refine ⟨isOpen_univ, L.contDiff.contDiffOn,
    fun i ↦ by fin_cases i <;> exact contDiffOn_const,
    fun i ↦ by fin_cases i <;> exact contDiffOn_const,
    fun i ↦ by fin_cases i <;> exact contDiffOn_const,
    fun _ _ i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij.ne
      · simp; linarith
      · exact absurd hij (by decide)
      · exact absurd rfl hij.ne,
    fun u _ i ↦ by
      rw [L.hasFDerivAt.fderiv]
      fin_cases i <;> ext k <;> fin_cases k <;> simp [L, r] <;> ring,
    fun u _ i w ↦ by
      rw [L.hasFDerivAt.fderiv]
      fin_cases i <;>
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, L, l] <;>
        field_simp [ha₀.ne'] <;> ring,
    fun u _ i ↦ by
      have hsq : ‖r i u‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        fin_cases i <;>
          simp [Fin.sum_univ_two, r, Real.norm_eq_abs, sq_abs] <;>
          field_simp [hs_pos.ne'] <;> nlinarith [hs_sq]
      nlinarith [norm_nonneg (r i u)],
    fun u _ i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, l, r] <;>
        field_simp [ha₀.ne', hs_pos.ne'] <;> ring⟩

end EigenDecomposition

/-! ### Consistent Global Approximations $(R_p, R_p^{-1})$
(`\eqref{approxieigenvecterandarepresent}`, `\eqref{eq: pickupu1u2}`) -/

section ConsistentEigenvectors

/-- Weighted characteristic pickup row vector $r_{im} l^{(m)} \in \mathbb{R}^2$ reconstructing
the $i$-th physical component from the $m$-th characteristic family. -/
def eigPickupVec (R L : Matrix (Fin 2) (Fin 2) ℝ) (i m : Fin 2) : Fin 2 → ℝ :=
  fun k ↦ R i m * L m k

theorem eigPickupVec_def (R L : Matrix (Fin 2) (Fin 2) ℝ) (i m k : Fin 2) :
    eigPickupVec R L i m k = R i m * L m k := rfl

/-- **Remark `algorithm_Q.tex:1473–1476`**: for *any* consistent matrix pair `(R, L)` with
$R L = I$, summing the pickup vectors across characteristic families yields the $i$-th standard
basis vector $e_i$. -/
theorem eigPickup_sum_eq_basis {R L : Matrix (Fin 2) (Fin 2) ℝ} (hinv : R * L = 1) (i k : Fin 2) :
    eigPickupVec R L i 0 k + eigPickupVec R L i 1 k = if i = k then 1 else 0 := by
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i k) hinv
  simpa [eigPickupVec, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using hentry

/-- General pickup identity $(r_{i,0} l^{(0)} + r_{i,1} l^{(1)}) \cdot U = U_i$ for any pair
satisfying $R L = I$. -/
theorem eigPickup_dotProduct_sum {R L : Matrix (Fin 2) (Fin 2) ℝ} (hinv : R * L = 1)
    (i : Fin 2) (U : Fin 2 → ℝ) :
    dotProduct (eigPickupVec R L i 0) U + dotProduct (eigPickupVec R L i 1) U = U i := by
  have h1 : dotProduct (eigPickupVec R L i 0) U + dotProduct (eigPickupVec R L i 1) U =
      (eigPickupVec R L i 0 0 + eigPickupVec R L i 1 0) * U 0 +
        (eigPickupVec R L i 0 1 + eigPickupVec R L i 1 1) * U 1 := by
    simp [dotProduct, Fin.sum_univ_two]; ring
  rw [h1, eigPickup_sum_eq_basis hinv i 0, eigPickup_sum_eq_basis hinv i 1]
  fin_cases i <;> simp

/-- Componentwise pickup identity `\eqref{eq: pickupu1u2}` for $u^1 = U_0$:
$(r_{11}^p(x) l_p^{(1)}(x) + r_{12}^p(x) l_p^{(2)}(x)) U(x) = u^1(x)$. -/
theorem wave_pickup_u1 {a_p : ℝ → ℝ} {x : ℝ} (ha : a_p x ≠ 0) (U : Fin 2 → ℝ) :
    dotProduct (eigPickupVec (waveRightEigMatrix a_p x) (waveLeftEigMatrix a_p x) 0 0) U +
      dotProduct (eigPickupVec (waveRightEigMatrix a_p x) (waveLeftEigMatrix a_p x) 0 1) U =
      U 0 :=
  eigPickup_dotProduct_sum (waveRightEigMatrix_mul_left ha) 0 U

/-- Componentwise pickup identity `\eqref{eq: pickupu1u2}` for $u^2 = U_1$:
$(r_{21}^p(x) l_p^{(1)}(x) + r_{22}^p(x) l_p^{(2)}(x)) U(x) = u^2(x)$. -/
theorem wave_pickup_u2 {a_p : ℝ → ℝ} {x : ℝ} (ha : a_p x ≠ 0) (U : Fin 2 → ℝ) :
    dotProduct (eigPickupVec (waveRightEigMatrix a_p x) (waveLeftEigMatrix a_p x) 1 0) U +
      dotProduct (eigPickupVec (waveRightEigMatrix a_p x) (waveLeftEigMatrix a_p x) 1 1) U =
      U 1 :=
  eigPickup_dotProduct_sum (waveRightEigMatrix_mul_left ha) 1 U

/-- Explicit entries $r_{11}^p(x) l_p^{(1)}(x) = [\tfrac12, -\tfrac{a_p(x)}{2}]$ when
$a_p(x) \neq 0$. -/
theorem waveEigPickup_00 {a_p : ℝ → ℝ} {x : ℝ} (ha : a_p x ≠ 0) :
    eigPickupVec (waveRightEigMatrix a_p x) (waveLeftEigMatrix a_p x) 0 0 =
      ![1 / 2, -a_p x / 2] := by
  ext k; fin_cases k <;>
    simp [eigPickupVec, waveRightEigMatrix, waveLeftEigMatrix] <;>
    field_simp [ha]

/-- Explicit entries $r_{12}^p(x) l_p^{(2)}(x) = [\tfrac12, \tfrac{a_p(x)}{2}]$ when
$a_p(x) \neq 0$. -/
theorem waveEigPickup_01 {a_p : ℝ → ℝ} {x : ℝ} (ha : a_p x ≠ 0) :
    eigPickupVec (waveRightEigMatrix a_p x) (waveLeftEigMatrix a_p x) 0 1 =
      ![1 / 2, a_p x / 2] := by
  ext k; fin_cases k <;>
    simp [eigPickupVec, waveRightEigMatrix, waveLeftEigMatrix] <;>
    field_simp [ha]

/-- Explicit entries $r_{21}^p(x) l_p^{(1)}(x) = [-\tfrac{1}{2a_p(x)}, \tfrac12]$ when
$a_p(x) \neq 0$. -/
theorem waveEigPickup_10 {a_p : ℝ → ℝ} {x : ℝ} (ha : a_p x ≠ 0) :
    eigPickupVec (waveRightEigMatrix a_p x) (waveLeftEigMatrix a_p x) 1 0 =
      ![(-1) / (2 * a_p x), 1 / 2] := by
  ext k; fin_cases k
  · dsimp [eigPickupVec, waveRightEigMatrix, waveLeftEigMatrix]
    field_simp [ha]
  · simp [eigPickupVec, waveRightEigMatrix, waveLeftEigMatrix]

/-- Explicit entries $r_{22}^p(x) l_p^{(2)}(x) = [\tfrac{1}{2a_p(x)}, \tfrac12]$ when
$a_p(x) \neq 0$. -/
theorem waveEigPickup_11 {a_p : ℝ → ℝ} {x : ℝ} (ha : a_p x ≠ 0) :
    eigPickupVec (waveRightEigMatrix a_p x) (waveLeftEigMatrix a_p x) 1 1 =
      ![1 / (2 * a_p x), 1 / 2] := by
  ext k; fin_cases k
  · dsimp [eigPickupVec, waveRightEigMatrix, waveLeftEigMatrix]
    field_simp [ha]
  · simp [eigPickupVec, waveRightEigMatrix, waveLeftEigMatrix]

/-- Spatial derivative cancellation $(r_{i1}^p l_p^{(1)})_x + (r_{i2}^p l_p^{(2)})_x = 0$ for any
globally consistent matrix pair `(R(x), L(x))`. -/
theorem deriv_eigPickup_sum_zero {R L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hinv : ∀ y : ℝ, R y * L y = 1) (x : ℝ) (ii kk : Fin 2) :
    deriv (fun y ↦ eigPickupVec (R y) (L y) ii 0 kk + eigPickupVec (R y) (L y) ii 1 kk) x = 0 := by
  have hconst : (fun y ↦ eigPickupVec (R y) (L y) ii 0 kk + eigPickupVec (R y) (L y) ii 1 kk) =
      fun _ ↦ if ii = kk then (1 : ℝ) else 0 := by
    ext y; exact eigPickup_sum_eq_basis (hinv y) ii kk
  rw [hconst]
  exact deriv_const x _

end ConsistentEigenvectors

/-! ### Non-Mass-Conservative (NMC) ELDG Scheme (`algorithm_Q.tex:617–778`) -/

section NonMassConservativeELDG

/-- Interface Lax–Friedrichs numerical vector flux
$\widehat{(A U - \nu U)}_{j+1/2}$ from `algorithm_Q.tex:702`. -/
noncomputable def nmcLFNumFlux (A_plus A_minus : Matrix (Fin 2) (Fin 2) ℝ)
    (nu alpha12 : ℝ) (U_minus U_plus : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun k ↦ (1 / 2 : ℝ) *
    (((A_plus.mulVec U_plus k - nu * U_plus k) + (A_minus.mulVec U_minus k - nu * U_minus k)) -
      alpha12 * (U_plus k - U_minus k))

/-- When $A$ is continuous across the interface ($A_+ = A_-$), `nmcLFNumFlux` specializes directly
to `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux`. -/
theorem nmcLFNumFlux_eq_laxFriedrichs (A_face : Matrix (Fin 2) (Fin 2) ℝ) (nu alpha12 : ℝ)
    (U_minus U_plus : Fin 2 → ℝ) :
    nmcLFNumFlux A_face A_face nu alpha12 U_minus U_plus =
      NumericalAnalysis.FiniteVolume.laxFriedrichsFlux
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm
            (A_face.mulVec (WithLp.equiv 2 (Fin 2 → ℝ) w) - nu • (WithLp.equiv 2 (Fin 2 → ℝ) w)))
        alpha12 ((WithLp.equiv 2 (Fin 2 → ℝ)).symm U_minus)
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm U_plus) := by
  ext k
  rw [nmcLFNumFlux, NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def]
  simp
  ring

/-- Maximum characteristic wave speed relative to edge slope $\alpha_{1,2}$
(`algorithm_Q.tex:704`). -/
def nmcWaveSpeedBound (a_face nu1 nu2 : ℝ) : ℝ :=
  max |a_face - nu1| |(-a_face) - nu2|

/-- Forward-Euler NMC update formula (`algorithm_Q.tex:759–769`) for $\int_{I_j} u^{1,n+1}\,dx$
using cellwise piecewise-constant eigenvectors $(R_j, R_j^{-1})$
(`\eqref{nmcapproxieigenvecterandarepresent}`). -/
noncomputable def nmcForwardEulerCellIntegral {N : ℕ} (m : Mesh1D N)
    (nu1 nu2 : Fin (N + 1) → ℝ) {tCur tNext : ℝ}
    (hnc1 : IsNonCrossingMesh m nu1 tCur tNext) (hnc2 : IsNonCrossingMesh m nu2 tCur tNext)
    (ht : tCur ≤ tNext) (aCell : Fin N → ℝ) (U : ℝ → Fin 2 → ℝ)
    (fHat1 fHat2 : Fin (N + 1) → Fin 2 → ℝ) (j : Fin N) : ℝ :=
  let up1 := upstreamMesh m nu1 ht hnc1
  let up2 := upstreamMesh m nu2 ht hnc2
  let Rj := waveRightEigMatrix (fun _ ↦ aCell j) 0
  let Lj := waveLeftEigMatrix (fun _ ↦ aCell j) 0
  let l1 : Fin 2 → ℝ := fun k ↦ Lj 0 k
  let l2 : Fin 2 → ℝ := fun k ↦ Lj 1 k
  Rj 0 0 * (∫ x in up1.leftEdge j..up1.rightEdge j, dotProduct l1 (U x)) -
    (tNext - tCur) * (Rj 0 0 * dotProduct l1 (fHat1 j.succ - fHat1 j.castSucc)) +
  Rj 0 1 * (∫ x in up2.leftEdge j..up2.rightEdge j, dotProduct l2 (U x)) -
    (tNext - tCur) * (Rj 0 1 * dotProduct l2 (fHat2 j.succ - fHat2 j.castSucc))

/-- **Proof of NMC Remark (1) (`algorithm_Q.tex:774`)**: when piecewise-constant cell speeds satisfy
$a_0 \neq a_1$, the left and right cell pickup vectors $r_0^{11} l_0^{(1)}$ and $r_1^{11} l_1^{(1)}$
differ across the shared interface, so adjacent numerical flux terms fail to cancel. -/
theorem nmc_remark_part1_flux_mismatch :
    ∃ a₀ a₁ : ℝ, a₀ ≠ 0 ∧ a₁ ≠ 0 ∧ ∃ fFace : Fin 2 → ℝ,
      eigPickupVec (waveRightEigMatrix (fun _ ↦ a₀) 0)
          (waveLeftEigMatrix (fun _ ↦ a₀) 0) 0 0 1 * fFace 1 +
        eigPickupVec (waveRightEigMatrix (fun _ ↦ a₀) 0)
          (waveLeftEigMatrix (fun _ ↦ a₀) 0) 0 0 0 * fFace 0 ≠
      eigPickupVec (waveRightEigMatrix (fun _ ↦ a₁) 0)
          (waveLeftEigMatrix (fun _ ↦ a₁) 0) 0 0 1 * fFace 1 +
        eigPickupVec (waveRightEigMatrix (fun _ ↦ a₁) 0)
          (waveLeftEigMatrix (fun _ ↦ a₁) 0) 0 0 0 * fFace 0 := by
  refine ⟨1, 2, by norm_num, by norm_num, ![0, 1], ?_⟩
  rw [waveEigPickup_00 (by norm_num), waveEigPickup_00 (by norm_num)]
  norm_num

private lemma integral_const_of_eqOn_Ioo {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioo a b, f x = c) :
    IntervalIntegrable f volume a b ∧ ∫ x in a..b, f x = (b - a) * c := by
  have hsub : Set.Ioc a b \ Set.Ioo a b ⊆ {b} := fun x hx ↦
    le_antisymm hx.1.2 (not_lt.mp fun hlt ↦ hx.2 ⟨hx.1.1, hlt⟩)
  have hnull : volume (Set.Ioc a b \ Set.Ioo a b) = 0 :=
    measure_mono_null hsub Real.volume_singleton
  have hae : f =ᵐ[volume.restrict (Set.Ioc a b)] fun _ ↦ c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with x hx hx_not
    have hx_oo : x ∈ Set.Ioo a b := by_contra fun hnot ↦ hx_not ⟨hx, hnot⟩
    exact hf x hx_oo
  have hioc_eq : (fun _ : ℝ ↦ c) =ᵐ[volume.restrict (Set.Ioc a b)] f := hae.symm
  have hint_c : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioc a b) volume :=
    (intervalIntegrable_const (c := c)).1
  have hint : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hint_c.congr_fun_ae hioc_eq
  have hae_uIoc : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b → f x = c := by
    rw [Set.uIoc_of_le hab]
    exact (ae_restrict_iff' measurableSet_Ioc).mp hae
  have heq : (∫ x in a..b, f x) = ∫ _ in a..b, c := intervalIntegral.integral_congr_ae hae_uIoc
  rw [heq, intervalIntegral.integral_const, smul_eq_mul]
  exact ⟨hint, rfl⟩

/-- **Proof of NMC Remark (2) (`algorithm_Q.tex:775`)**: on a concrete 2-cell periodic partition
$[0, 1] \cup [1, 2]$ with piecewise-constant $a_0 = 1, a_1 = 2$ and non-crossing characteristic
speeds $\nu^{(1)} = (1, \tfrac12, 1), \nu^{(2)} = (-1, -\tfrac12, -1)$, the upstream NMC sum at
$\Delta t = \tfrac12$ disagrees strictly with the background mass $\sum_j \int_{I_j} u^{1,n}\,dx$
($\tfrac{1}{8} \neq 0$). -/
theorem nmc_remark_part2_initial_mass_mismatch :
    ∃ (m : Mesh1D 2) (nu1 nu2 : Fin 3 → ℝ)
      (hnc1 : IsNonCrossingMesh m nu1 0 (1 / 2))
      (hnc2 : IsNonCrossingMesh m nu2 0 (1 / 2))
      (aCell : Fin 2 → ℝ) (U : ℝ → Fin 2 → ℝ),
      (∀ j : Fin 2, aCell j ≠ 0) ∧
      nu1 ⟨0, Nat.succ_pos 2⟩ = nu1 ⟨2, Nat.lt_succ_self 2⟩ ∧
      nu2 ⟨0, Nat.succ_pos 2⟩ = nu2 ⟨2, Nat.lt_succ_self 2⟩ ∧
      (∀ c : Fin 2, Function.Periodic (fun x ↦ U x c) m.domainLength) ∧
      (∀ a b : ℝ, ∀ c : Fin 2, IntervalIntegrable (fun x ↦ U x c) volume a b) ∧
      let up1 := upstreamMesh m nu1 (by norm_num) hnc1
      let up2 := upstreamMesh m nu2 (by norm_num) hnc2
      (∑ j : Fin 2,
        ((waveRightEigMatrix (fun _ ↦ aCell j) 0 0 0 *
            ∫ x in up1.leftEdge j..up1.rightEdge j,
              dotProduct (fun k ↦ waveLeftEigMatrix (fun _ ↦ aCell j) 0 0 k) (U x)) +
          (waveRightEigMatrix (fun _ ↦ aCell j) 0 0 1 *
            ∫ x in up2.leftEdge j..up2.rightEdge j,
              dotProduct (fun k ↦ waveLeftEigMatrix (fun _ ↦ aCell j) 0 1 k) (U x)))) ≠
        ∑ j : Fin 2, ∫ x in m.leftEdge j..m.rightEdge j, U x 0 := by
  let m : Mesh1D 2 := uniformMesh1D 0 2 (by norm_num) 2 (by norm_num)
  let nu1 : Fin 3 → ℝ := ![1, 1 / 2, 1]
  let nu2 : Fin 3 → ℝ := ![-1, -1 / 2, -1]
  have hm_nodes : ∀ i : Fin 3, m.nodes i = FiniteElement.uniformMeshNode 0 2 2 i.val :=
    fun _ ↦ rfl
  have hup1_mono : StrictMono fun i : Fin 3 ↦ upstreamEdge (m.nodes i) (1 / 2) (nu1 i) 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals
      dsimp only
      rw [upstreamEdge_def, dynamicEdge_def, upstreamEdge_def, dynamicEdge_def,
        hm_nodes, hm_nodes, FiniteElement.uniformMeshNode_def, FiniteElement.uniformMeshNode_def]
      dsimp only [nu1]; norm_num
  have hup2_mono : StrictMono fun i : Fin 3 ↦ upstreamEdge (m.nodes i) (1 / 2) (nu2 i) 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals
      dsimp only
      rw [upstreamEdge_def, dynamicEdge_def, upstreamEdge_def, dynamicEdge_def,
        hm_nodes, hm_nodes, FiniteElement.uniformMeshNode_def, FiniteElement.uniformMeshNode_def]
      dsimp only [nu2]; norm_num
  let hnc1 := isNonCrossingMesh_of_upstream m nu1 (by norm_num) hup1_mono
  let hnc2 := isNonCrossingMesh_of_upstream m nu2 (by norm_num) hup2_mono
  let aCell : Fin 2 → ℝ := ![1, 2]
  let ind : ℝ → ℝ := periodicExtend 0 2 fun y ↦ if y < 1 then 1 else 0
  let U : ℝ → Fin 2 → ℝ := fun x ↦ ![0, ind x]
  have hm_len : m.domainLength = 2 := by
    change m.rightEnd - m.leftEnd = 2
    rw [uniformMesh1D_leftEnd, uniformMesh1D_rightEnd]; norm_num
  have ha_nz : ∀ j : Fin 2, aCell j ≠ 0 := fun j ↦ by
    fin_cases j <;> norm_num [aCell]
  have hnu1_per : nu1 ⟨0, Nat.succ_pos 2⟩ = nu1 ⟨2, Nat.lt_succ_self 2⟩ := by
    norm_num [nu1]
  have hnu2_per : nu2 ⟨0, Nat.succ_pos 2⟩ = nu2 ⟨2, Nat.lt_succ_self 2⟩ := by
    norm_num [nu2]
  have hI_neg : ∀ x ∈ Set.Ioo (-1 : ℝ) 0, ind x = 0 := fun x ⟨hx0, hx1⟩ ↦ by
    have hf : Int.floor (x / 2) = -1 := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hfr : Int.fract (x / 2) = x / 2 + 1 := by rw [Int.fract, hf]; push_cast; ring
    simp [ind, periodicExtend_def, hfr]
    linarith
  have hI_01 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ind x = 1 := fun x ⟨hx0, hx1⟩ ↦ by
    have hf : Int.floor (x / 2) = 0 := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hfr : Int.fract (x / 2) = x / 2 := by rw [Int.fract, hf]; push_cast; ring
    simp [ind, periodicExtend_def, hfr]
    linarith
  have hI_12 : ∀ x ∈ Set.Ioo (1 : ℝ) 2, ind x = 0 := fun x ⟨hx0, hx1⟩ ↦ by
    have hf : Int.floor (x / 2) = 0 := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hfr : Int.fract (x / 2) = x / 2 := by rw [Int.fract, hf]; push_cast; ring
    simp [ind, periodicExtend_def, hfr]
    linarith
  have hI_23 : ∀ x ∈ Set.Ioo (2 : ℝ) 3, ind x = 1 := fun x ⟨hx0, hx1⟩ ↦ by
    have hf : Int.floor (x / 2) = 1 := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hfr : Int.fract (x / 2) = x / 2 - 1 := by rw [Int.fract, hf]; push_cast; ring
    simp [ind, periodicExtend_def, hfr]
    linarith
  have hU_per : ∀ c : Fin 2, Function.Periodic (fun x ↦ U x c) m.domainLength := fun c ↦ by
    rw [hm_len]
    fin_cases c
    · intro x; simp [U]
    · simpa [U, ind] using periodicExtend_periodic 0 2 fun y ↦ if y < 1 then 1 else 0
  have hint_01_full := integral_const_of_eqOn_Ioo (by norm_num : (0 : ℝ) ≤ 1) hI_01
  have hint_12_full := integral_const_of_eqOn_Ioo (by norm_num : (1 : ℝ) ≤ 2) hI_12
  have hint_02 : IntervalIntegrable ind volume 0 (0 + 2) := by
    simpa using hint_01_full.1.trans hint_12_full.1
  have hU_int : ∀ a b : ℝ, ∀ c : Fin 2, IntervalIntegrable (fun x ↦ U x c) volume a b :=
    fun a b c ↦ by
      fin_cases c
      · simp [U]
      · simpa [U] using (periodicExtend_periodic 0 2 _).intervalIntegrable (by norm_num) hint_02 a b
  refine ⟨m, nu1, nu2, hnc1, hnc2, aCell, U, ha_nz, hnu1_per, hnu2_per, hU_per, hU_int, ?_⟩
  dsimp only
  have hdot_00 : (fun x ↦ dotProduct (fun k ↦ waveLeftEigMatrix (fun _ ↦ aCell 0) 0 0 k)
      (U x)) = fun x ↦ (1 / 2) * ind x := by
    ext x; simp [dotProduct, Fin.sum_univ_two, waveLeftEigMatrix, U]
  have hdot_01 : (fun x ↦ dotProduct (fun k ↦ waveLeftEigMatrix (fun _ ↦ aCell 0) 0 1 k)
      (U x)) = fun x ↦ (1 / 2) * ind x := by
    ext x; simp [dotProduct, Fin.sum_univ_two, waveLeftEigMatrix, U]
  have hdot_10 : (fun x ↦ dotProduct (fun k ↦ waveLeftEigMatrix (fun _ ↦ aCell 1) 0 0 k)
      (U x)) = fun x ↦ (1 / 2) * ind x := by
    ext x; simp [dotProduct, Fin.sum_univ_two, waveLeftEigMatrix, U]
  have hdot_11 : (fun x ↦ dotProduct (fun k ↦ waveLeftEigMatrix (fun _ ↦ aCell 1) 0 1 k)
      (U x)) = fun x ↦ (1 / 2) * ind x := by
    ext x; simp [dotProduct, Fin.sum_univ_two, waveLeftEigMatrix, U]
  have hint_m1_0 := integral_const_of_eqOn_Ioo (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    (fun x hx ↦ hI_neg x ⟨by linarith [hx.1], hx.2⟩)
  have hint_0_34 := integral_const_of_eqOn_Ioo (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (fun x hx ↦ hI_01 x ⟨hx.1, by linarith [hx.2]⟩)
  have hint_12_1 := integral_const_of_eqOn_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (fun x hx ↦ hI_01 x ⟨by linarith [hx.1], hx.2⟩)
  have hint_1_54 := integral_const_of_eqOn_Ioo (by norm_num : (1 : ℝ) ≤ 5 / 4)
    (fun x hx ↦ hI_12 x ⟨hx.1, by linarith [hx.2]⟩)
  have hint_34_1 := integral_const_of_eqOn_Ioo (by norm_num : (3 / 4 : ℝ) ≤ 1)
    (fun x hx ↦ hI_01 x ⟨by linarith [hx.1], hx.2⟩)
  have hint_1_32 := integral_const_of_eqOn_Ioo (by norm_num : (1 : ℝ) ≤ 3 / 2)
    (fun x hx ↦ hI_12 x ⟨hx.1, by linarith [hx.2]⟩)
  have hint_54_2 := integral_const_of_eqOn_Ioo (by norm_num : (5 / 4 : ℝ) ≤ 2)
    (fun x hx ↦ hI_12 x ⟨by linarith [hx.1], hx.2⟩)
  have hint_2_52 := integral_const_of_eqOn_Ioo (by norm_num : (2 : ℝ) ≤ 5 / 2)
    (fun x hx ↦ hI_23 x ⟨hx.1, by linarith [hx.2]⟩)
  have hi01 : (∫ x in (-1 / 2 : ℝ)..(3 / 4 : ℝ), ind x) = 3 / 4 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_m1_0.1 hint_0_34.1,
      hint_m1_0.2, hint_0_34.2]
    norm_num
  have hi02 : (∫ x in (1 / 2 : ℝ)..(5 / 4 : ℝ), ind x) = 1 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_12_1.1 hint_1_54.1,
      hint_12_1.2, hint_1_54.2]
    norm_num
  have hi11 : (∫ x in (3 / 4 : ℝ)..(3 / 2 : ℝ), ind x) = 1 / 4 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_34_1.1 hint_1_32.1,
      hint_34_1.2, hint_1_32.2]
    norm_num
  have hi12 : (∫ x in (5 / 4 : ℝ)..(5 / 2 : ℝ), ind x) = 1 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_54_2.1 hint_2_52.1,
      hint_54_2.2, hint_2_52.2]
    norm_num
  have h_up_left : ∀ (nu : Fin 3 → ℝ) (hnc : IsNonCrossingMesh m nu 0 (1 / 2)) (j : Fin 2),
      (upstreamMesh m nu (by norm_num) hnc).leftEdge j =
        dynamicEdge (m.nodes j.castSucc) (1 / 2) (nu j.castSucc) 0 := fun _ _ _ ↦ rfl
  have h_up_right : ∀ (nu : Fin 3 → ℝ) (hnc : IsNonCrossingMesh m nu 0 (1 / 2)) (j : Fin 2),
      (upstreamMesh m nu (by norm_num) hnc).rightEdge j =
        dynamicEdge (m.nodes j.succ) (1 / 2) (nu j.succ) 0 := fun _ _ _ ↦ rfl
  have hl_up1_0 : (upstreamMesh m nu1 (by norm_num) hnc1).leftEdge 0 = -1 / 2 := by
    rw [h_up_left, dynamicEdge_def, hm_nodes, FiniteElement.uniformMeshNode_def]
    dsimp only [nu1]; norm_num
  have hr_up1_0 : (upstreamMesh m nu1 (by norm_num) hnc1).rightEdge 0 = 3 / 4 := by
    rw [h_up_right, dynamicEdge_def, hm_nodes, FiniteElement.uniformMeshNode_def]
    dsimp only [nu1]; norm_num
  have hl_up2_0 : (upstreamMesh m nu2 (by norm_num) hnc2).leftEdge 0 = 1 / 2 := by
    rw [h_up_left, dynamicEdge_def, hm_nodes, FiniteElement.uniformMeshNode_def]
    dsimp only [nu2]; norm_num
  have hr_up2_0 : (upstreamMesh m nu2 (by norm_num) hnc2).rightEdge 0 = 5 / 4 := by
    rw [h_up_right, dynamicEdge_def, hm_nodes, FiniteElement.uniformMeshNode_def]
    dsimp only [nu2]; norm_num
  have hl_up1_1 : (upstreamMesh m nu1 (by norm_num) hnc1).leftEdge 1 = 3 / 4 := by
    rw [h_up_left, dynamicEdge_def, hm_nodes, FiniteElement.uniformMeshNode_def]
    dsimp only [nu1]; norm_num
  have hr_up1_1 : (upstreamMesh m nu1 (by norm_num) hnc1).rightEdge 1 = 3 / 2 := by
    rw [h_up_right, dynamicEdge_def, hm_nodes, FiniteElement.uniformMeshNode_def]
    dsimp only [nu1]; norm_num
  have hl_up2_1 : (upstreamMesh m nu2 (by norm_num) hnc2).leftEdge 1 = 5 / 4 := by
    rw [h_up_left, dynamicEdge_def, hm_nodes, FiniteElement.uniformMeshNode_def]
    dsimp only [nu2]; norm_num
  have hr_up2_1 : (upstreamMesh m nu2 (by norm_num) hnc2).rightEdge 1 = 5 / 2 := by
    rw [h_up_right, dynamicEdge_def, hm_nodes, FiniteElement.uniformMeshNode_def]
    dsimp only [nu2]; norm_num
  have hrhs : ∑ j : Fin 2, ∫ x in m.leftEdge j..m.rightEdge j, U x 0 = 0 := by
    simp [U]
  rw [hrhs, Fin.sum_univ_two]
  rw [hl_up1_0, hr_up1_0, hl_up2_0, hr_up2_0, hl_up1_1, hr_up1_1, hl_up2_1, hr_up2_1]
  rw [hdot_00, hdot_01, hdot_10, hdot_11]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [hi01, hi02, hi11, hi12]
  simp [waveRightEigMatrix, aCell]
  norm_num

end NonMassConservativeELDG

end Papers.arxiv_2207_13736
