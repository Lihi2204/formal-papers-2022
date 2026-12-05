module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhuang Song, Yanying Wang, Dong Liu, "A
   nonlinear weighted anisotropic total variation regularization for electrical impedance
   tomography", arXiv:2203.00250 (v1), https://arxiv.org/abs/2203.00250. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00250.AdmmThresholding
public import Papers.arxiv_2203_00250.PreprocessingMetrics

/-!
# Modified NWATV Reconstruction Loop and Stopping-Criterion Analysis

This module formalizes the iterative electrical impedance tomography (EIT) reconstruction algorithm
of Section IV-B (Algorithm 1) and the parameter-ratio scaling property noted in Section VI of
Yizhuang Song, Yanying Wang, and Dong Liu, *"A nonlinear weighted anisotropic total variation
regularization for electrical impedance tomography"*, `arXiv:2203.00250v1`, proved under standard
Lean axioms:

1. **ADMM initialization and modified NWATV iteration (Section IV-B, Section VI)**:
   initial state `Papers.«arxiv-2203.00250».admmInitState` with $\delta\bm{\sigma}_0 = \mathbf{0}$,
   $\mathbf{z}_0 = \mathbf{0}$, $\mathbf{p}_0 = \mathbf{1}$, $\mathbf{y}_0 = \mathbf{0}$, and single
   modified iteration `Papers.«arxiv-2203.00250».mnwatvStep` combining `sigmaUpdate`, interior
   characteristic blocking `interiorBlock` on the perturbation iterate $\delta\bm{\sigma}_{n+1}$
   (preserving the reference background $\sigma_0$ outside $\widetilde\Omega$ in `\eqref{a51}` and
   `\eqref{modify_result}`), `zUpdate`, regularized stacked edge weights, and `yUpdate`, together
   with specialization to `nwatvStep` on `Set.univ`, exterior vanishing, Pythagorean $\ell_2$
   decomposition, norm contraction, weight bounds, and $(\lambda, \rho, \mathbf{y})$ scaling
   invariance.
2. **Euclidean stopping distance, bounded-iteration loop, and reconstruction maps (Section IV-B)**:
   iterate-change distance `Papers.«arxiv-2203.00250».stepChangeNorm` satisfying translation
   invariance $\|\bm{\sigma}_{n+1} - \bm{\sigma}_n\|_2 =
   \|\delta\bm{\sigma}_{n+1} - \delta\bm{\sigma}_n\|_2$ under adding $\sigma_0$
   (`Papers.«arxiv-2203.00250».stepChangeNorm_add_const`), fuel-bounded recursion
   `Papers.«arxiv-2203.00250».mnwatvLoopAux` and loop `Papers.«arxiv-2203.00250».mnwatvLoop` over
   up to `maxIter - 1` iterations (`mnwatvLoopState`, `mnwatvLoopSteps`, `mnwatvStoppedEarly`),
   end-to-end reconstructions `Papers.«arxiv-2203.00250».mnwatvPerturbation`,
   `Papers.«arxiv-2203.00250».mnwatvReconstruct`, `Papers.«arxiv-2203.00250».nwatvPerturbation`,
   and `Papers.«arxiv-2203.00250».nwatvReconstruct`, stopping-criterion guarantees, exterior
   conductivity preservation, and zero-voltage fixed-point recovery.

## Main declarations

- `Papers.«arxiv-2203.00250».admmInitState`, `Papers.«arxiv-2203.00250».admmInitState_weight_pos`,
  `Papers.«arxiv-2203.00250».mnwatvStep`, `Papers.«arxiv-2203.00250».mnwatvStep_univ_eq_nwatvStep`,
  `Papers.«arxiv-2203.00250».mnwatvStep_fst_of_mem`,
  `Papers.«arxiv-2203.00250».mnwatvStep_fst_of_notMem`,
  `Papers.«arxiv-2203.00250».mnwatvStep_vecL2NormSq_eq_add_exterior`,
  `Papers.«arxiv-2203.00250».mnwatvStep_vecL2NormSq_le`,
  `Papers.«arxiv-2203.00250».mnwatvStep_weight_pos`,
  `Papers.«arxiv-2203.00250».mnwatvStep_weight_le_inv`,
  `Papers.«arxiv-2203.00250».mnwatvStep_z_scale_invariant`,
  `Papers.«arxiv-2203.00250».mnwatvStep_z_eq_ratio`.
- `Papers.«arxiv-2203.00250».stepChangeNorm`, `Papers.«arxiv-2203.00250».stepChangeNorm_add_const`,
  `Papers.«arxiv-2203.00250».mnwatvLoopAux`, `Papers.«arxiv-2203.00250».mnwatvLoop`,
  `Papers.«arxiv-2203.00250».mnwatvLoopState`, `Papers.«arxiv-2203.00250».mnwatvLoopSteps`,
  `Papers.«arxiv-2203.00250».mnwatvStoppedEarly`, `Papers.«arxiv-2203.00250».mnwatvPerturbation`,
  `Papers.«arxiv-2203.00250».mnwatvReconstruct`, `Papers.«arxiv-2203.00250».nwatvPerturbation`,
  `Papers.«arxiv-2203.00250».nwatvReconstruct`,
  `Papers.«arxiv-2203.00250».mnwatvLoopState_eq_iterate`,
  `Papers.«arxiv-2203.00250».nwatvPerturbation_eq_iterate_nwatvStep`,
  `Papers.«arxiv-2203.00250».mnwatvLoopSteps_le`,
  `Papers.«arxiv-2203.00250».one_le_mnwatvLoopSteps`,
  `Papers.«arxiv-2203.00250».mnwatvLoop_stopping_criterion`,
  `Papers.«arxiv-2203.00250».mnwatvPerturbation_of_notMem`,
  `Papers.«arxiv-2203.00250».mnwatvReconstruct_of_notMem`,
  `Papers.«arxiv-2203.00250».mnwatvLoopState_weight_pos`,
  `Papers.«arxiv-2203.00250».mnwatvPerturbation_zero_voltage`,
  `Papers.«arxiv-2203.00250».mnwatvReconstruct_zero_voltage`,
  `Papers.«arxiv-2203.00250».nwatvReconstruct_zero_voltage`.

## Source correspondence

- Section IV-B, `\label{The proposed algorithm}` (Algorithm 1, lines 314–329), `\eqref{a51}`,
  `\eqref{modify_result}`, `\eqref{a62}`, `\eqref{a7}`, `\eqref{a8}`, and Section VI
  (`\label{section:discussion}`, line 587): `Papers.«arxiv-2203.00250».admmInitState`,
  `Papers.«arxiv-2203.00250».mnwatvStep`, `Papers.«arxiv-2203.00250».mnwatvStep_univ_eq_nwatvStep`,
  `Papers.«arxiv-2203.00250».mnwatvStep_z_scale_invariant`,
  `Papers.«arxiv-2203.00250».mnwatvStep_z_eq_ratio`, `Papers.«arxiv-2203.00250».stepChangeNorm`,
  `Papers.«arxiv-2203.00250».stepChangeNorm_add_const`, `Papers.«arxiv-2203.00250».mnwatvLoop`,
  `Papers.«arxiv-2203.00250».mnwatvPerturbation`, `Papers.«arxiv-2203.00250».mnwatvReconstruct`,
  `Papers.«arxiv-2203.00250».nwatvPerturbation`, `Papers.«arxiv-2203.00250».nwatvReconstruct`,
  `Papers.«arxiv-2203.00250».mnwatvLoop_stopping_criterion`.
-/

public section

noncomputable section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2203_00250

/-! ### 1. ADMM Initialization and Modified NWATV Iteration -/

section InitState

/-- Initial ADMM 4-tuple $(\delta\bm{\sigma}_0, \mathbf{z}_0, \mathbf{p}_0, \mathbf{y}_0) =
(\mathbf{0}, \mathbf{0}, \mathbf{1}, \mathbf{0})$ with unit initial edge-indicator weights. -/
def admmInitState (ι : Type*) :
    (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) :=
  (0, 0, 1, 0)

/-- Definitional formula for `Papers.«arxiv-2203.00250».admmInitState`. -/
theorem admmInitState_def (ι : Type*) : admmInitState ι = (0, 0, 1, 0) := by rfl

@[simp, grind =]
theorem admmInitState_fst (ι : Type*) : (admmInitState ι).1 = 0 := by rfl

@[simp, grind =]
theorem admmInitState_z (ι : Type*) : (admmInitState ι).2.1 = 0 := by rfl

@[simp, grind =]
theorem admmInitState_p (ι : Type*) : (admmInitState ι).2.2.1 = 1 := by rfl

@[simp, grind =]
theorem admmInitState_y (ι : Type*) : (admmInitState ι).2.2.2 = 0 := by rfl

/-- Every initial edge-weight component in `admmInitState` is strictly positive (`0 < 1`). -/
theorem admmInitState_weight_pos {ι : Type*} (k : Fin 2 × ι) :
    0 < (admmInitState ι).2.2.1 k :=
  zero_lt_one

end InitState

section MnwatvStep

variable {m ι : Type*} [Fintype m] [Fintype ι]

/-- Single modified NWATV-ADMM iteration: computes `sigmaUpdate`, applies interior characteristic
blocking on `Ωtilde`, and updates the auxiliary gradient variable $\mathbf{z}$, the
$\delta$-regularized stacked edge weight $\mathbf{p}$, and the dual multiplier $\mathbf{y}$. -/
def mnwatvStep (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι) (δV : m → ℝ)
    (lam rho delta : ℝ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) :
    (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) :=
  let D := stackedDiff Dx Dy
  let δσNext := interiorBlock Ωtilde (sigmaUpdate S D δV rho state.2.1 state.2.2.2)
  let zNext := zUpdate D lam rho δσNext state.2.2.1 state.2.2.2
  (δσNext, zNext, stackWeight (regEdgeIndicator Dx Dy delta δσNext),
    yUpdate D rho δσNext zNext state.2.2.2)

/-- Definitional formula for `Papers.«arxiv-2203.00250».mnwatvStep`. -/
theorem mnwatvStep_def (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι) (δV : m → ℝ)
    (lam rho delta : ℝ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) :
    mnwatvStep S Dx Dy Ωtilde δV lam rho delta state =
      let D := stackedDiff Dx Dy
      let δσNext := interiorBlock Ωtilde (sigmaUpdate S D δV rho state.2.1 state.2.2.2)
      let zNext := zUpdate D lam rho δσNext state.2.2.1 state.2.2.2
      (δσNext, zNext, stackWeight (regEdgeIndicator Dx Dy delta δσNext),
        yUpdate D rho δσNext zNext state.2.2.2) := by rfl

/-- First projection (`δσNext`) of `mnwatvStep`. -/
theorem mnwatvStep_fst (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι) (δV : m → ℝ)
    (lam rho delta : ℝ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) :
    (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).1 =
      interiorBlock Ωtilde (sigmaUpdate S (stackedDiff Dx Dy) δV rho state.2.1 state.2.2.2) := by
  rfl

/-- Auxiliary variable projection (`zNext`) of `mnwatvStep`. -/
theorem mnwatvStep_z (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι) (δV : m → ℝ)
    (lam rho delta : ℝ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) :
    (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).2.1 =
      zUpdate (stackedDiff Dx Dy) lam rho
        (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).1 state.2.2.1 state.2.2.2 := by
  rfl

/-- Stacked edge-weight projection (`pNext`) of `mnwatvStep`. -/
theorem mnwatvStep_p (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι) (δV : m → ℝ)
    (lam rho delta : ℝ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) :
    (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).2.2.1 =
      stackWeight (regEdgeIndicator Dx Dy delta
        (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).1) := by
  rfl

/-- Dual multiplier projection (`yNext`) of `mnwatvStep`. -/
theorem mnwatvStep_y (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι) (δV : m → ℝ)
    (lam rho delta : ℝ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) :
    (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).2.2.2 =
      yUpdate (stackedDiff Dx Dy) rho
        (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).1
        (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).2.1 state.2.2.2 := by
  rfl

/-- On `Ωtilde = Set.univ`, `mnwatvStep` reduces identically to `nwatvStep`. -/
@[simp, grind =]
theorem mnwatvStep_univ_eq_nwatvStep (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (δV : m → ℝ)
    (lam rho delta : ℝ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) :
    mnwatvStep S Dx Dy Set.univ δV lam rho delta state =
      nwatvStep S Dx Dy δV lam rho delta state := by
  rw [mnwatvStep_def, nwatvStep_def]
  simp only [interiorBlock_univ]

/-- Inside `Ωtilde`, the perturbation iterate of `mnwatvStep` agrees with `sigmaUpdate`. -/
@[simp, grind =]
theorem mnwatvStep_fst_of_mem (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) {Ωtilde : Set ι}
    (δV : m → ℝ) (lam rho delta : ℝ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ))
    {q : ι} (hq : q ∈ Ωtilde) :
    (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).1 q =
      sigmaUpdate S (stackedDiff Dx Dy) δV rho state.2.1 state.2.2.2 q := by
  rw [mnwatvStep_fst, interiorBlock_of_mem hq]

/-- Outside `Ωtilde`, the perturbation iterate produced by `mnwatvStep` vanishes identically. -/
@[simp, grind =]
theorem mnwatvStep_fst_of_notMem (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) {Ωtilde : Set ι}
    (δV : m → ℝ) (lam rho delta : ℝ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ))
    {q : ι} (hq : q ∉ Ωtilde) :
    (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).1 q = 0 := by
  rw [mnwatvStep_fst, interiorBlock_of_notMem hq]

/-- Idempotence of interior blocking on the perturbation output of `mnwatvStep`. -/
@[simp, grind =]
theorem interiorBlock_mnwatvStep_fst (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho delta : ℝ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) :
    interiorBlock Ωtilde (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).1 =
      (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).1 := by
  rw [mnwatvStep_fst, interiorBlock_idem]

/-- Exact Pythagorean $\ell_2$ decomposition between `sigmaUpdate` and blocked `mnwatvStep`. -/
theorem mnwatvStep_vecL2NormSq_eq_add_exterior (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (Ωtilde : Set ι) (δV : m → ℝ) (lam rho delta : ℝ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) :
    Matrix.vecL2NormSq (sigmaUpdate S (stackedDiff Dx Dy) δV rho state.2.1 state.2.2.2) =
      Matrix.vecL2NormSq (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).1 +
        Matrix.vecL2NormSq (sigmaUpdate S (stackedDiff Dx Dy) δV rho state.2.1 state.2.2.2 -
          (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).1) := by
  rw [mnwatvStep_fst]
  exact vecL2NormSq_eq_interiorBlock_add_sub Ωtilde _

/-- Euclidean norm contraction of `mnwatvStep` relative to the unblocked `sigmaUpdate`. -/
theorem mnwatvStep_vecL2NormSq_le (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho delta : ℝ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) :
    Matrix.vecL2NormSq (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).1 ≤
      Matrix.vecL2NormSq (sigmaUpdate S (stackedDiff Dx Dy) δV rho state.2.1 state.2.2.2) := by
  rw [mnwatvStep_fst]
  exact vecL2NormSq_interiorBlock_le Ωtilde _

/-- Strict positivity of every updated weight component of `mnwatvStep` when `0 < delta`. -/
theorem mnwatvStep_weight_pos (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho : ℝ) {delta : ℝ} (hdelta : 0 < delta)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) (k : Fin 2 × ι) :
    0 < (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).2.2.1 k := by
  rw [mnwatvStep_p, stackWeight_apply]
  exact regEdgeIndicator_pos Dx Dy hdelta _ k.2

/-- Upper bound `≤ delta⁻¹` on every updated weight component of `mnwatvStep` when `0 < delta`. -/
theorem mnwatvStep_weight_le_inv (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho : ℝ) {delta : ℝ} (hdelta : 0 < delta)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) (k : Fin 2 × ι) :
    (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).2.2.1 k ≤ delta⁻¹ := by
  rw [mnwatvStep_p, stackWeight_apply]
  exact regEdgeIndicator_le_inv Dx Dy hdelta _ k.2

/-- Parameter-ratio scaling invariance of the $\mathbf{z}$-subproblem inside `mnwatvStep` under
common positive rescaling $c > 0$ of $(\lambda, \rho, \mathbf{y}_n)$. -/
theorem mnwatvStep_z_scale_invariant (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho delta : ℝ) {c : ℝ} (hc : 0 < c)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) :
    zUpdate (stackedDiff Dx Dy) (c * lam) (c * rho)
        (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).1 state.2.2.1 (c • state.2.2.2) =
      (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).2.1 :=
  zUpdate_scale_invariant (stackedDiff Dx Dy) lam rho hc _ _ _

/-- For `0 < rho`, the $\mathbf{z}$-component of `mnwatvStep` depends on $\lambda$ solely through
the parameter ratio $\lambda / \rho$. -/
theorem mnwatvStep_z_eq_ratio (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam : ℝ) {rho : ℝ} (hrho : 0 < rho) (delta : ℝ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) :
    (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).2.1 =
      zUpdate (stackedDiff Dx Dy) (lam / rho) 1
        (mnwatvStep S Dx Dy Ωtilde δV 0 rho delta state).1 state.2.2.1 (rho⁻¹ • state.2.2.2) := by
  change zUpdate (stackedDiff Dx Dy) lam rho (mnwatvStep S Dx Dy Ωtilde δV 0 rho delta state).1
      state.2.2.1 state.2.2.2 = _
  rw [← zUpdate_scale_invariant (stackedDiff Dx Dy) (lam / rho) 1 hrho _ _ (rho⁻¹ • state.2.2.2),
    mul_div_cancel₀ lam hrho.ne', mul_one, smul_inv_smul₀ hrho.ne']

end MnwatvStep

/-! ### 2. Stopping Distance, Bounded-Iteration Loop, and Reconstruction Maps -/

section StepChangeNorm

variable {ι : Type*} [Fintype ι]

/-- Euclidean iterate-change norm $\|\mathbf{u} - \mathbf{v}\|_2 = \sqrt{\sum_q (u_q - v_q)^2}$
governing the iterate-difference stopping tolerance. -/
def stepChangeNorm (u v : ι → ℝ) : ℝ :=
  Real.sqrt (Matrix.vecL2NormSq (u - v))

/-- Definitional formula for `Papers.«arxiv-2203.00250».stepChangeNorm`. -/
theorem stepChangeNorm_def (u v : ι → ℝ) :
    stepChangeNorm u v = Real.sqrt (Matrix.vecL2NormSq (u - v)) := by rfl

/-- Nonnegativity of `stepChangeNorm`. -/
theorem stepChangeNorm_nonneg (u v : ι → ℝ) : 0 ≤ stepChangeNorm u v :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem stepChangeNorm_self (u : ι → ℝ) : stepChangeNorm u u = 0 := by
  simp [stepChangeNorm_def]

@[simp, grind =]
theorem stepChangeNorm_eq_zero_iff {u v : ι → ℝ} : stepChangeNorm u v = 0 ↔ u = v := by
  rw [stepChangeNorm_def, Real.sqrt_eq_zero (Matrix.vecL2NormSq_nonneg _),
    Matrix.vecL2NormSq_eq_zero_iff, sub_eq_zero]

/-- Symmetry of `stepChangeNorm`. -/
theorem stepChangeNorm_comm (u v : ι → ℝ) : stepChangeNorm u v = stepChangeNorm v u := by
  rw [stepChangeNorm_def, stepChangeNorm_def, ← neg_sub v u, Matrix.vecL2NormSq_neg]

/-- Shift invariance of `stepChangeNorm` under adding constant background conductivity $\sigma_0$.
-/
@[simp]
theorem stepChangeNorm_add_const (σ₀ : ℝ) (u v : ι → ℝ) :
    stepChangeNorm (fun q ↦ σ₀ + u q) (fun q ↦ σ₀ + v q) = stepChangeNorm u v := by
  have hsub : (fun q ↦ σ₀ + u q) - (fun q ↦ σ₀ + v q) = u - v := by
    ext q
    simp [Pi.sub_apply]
  rw [stepChangeNorm_def, stepChangeNorm_def, hsub]

/-- Interior characteristic blocking is nonexpansive in `stepChangeNorm`. -/
theorem stepChangeNorm_interiorBlock_le (Ωtilde : Set ι) (u v : ι → ℝ) :
    stepChangeNorm (interiorBlock Ωtilde u) (interiorBlock Ωtilde v) ≤ stepChangeNorm u v := by
  have hsub : interiorBlock Ωtilde u - interiorBlock Ωtilde v = interiorBlock Ωtilde (u - v) := by
    ext q
    by_cases hq : q ∈ Ωtilde <;> simp [hq]
  rw [stepChangeNorm_def, stepChangeNorm_def, hsub]
  exact Real.sqrt_le_sqrt (vecL2NormSq_interiorBlock_le Ωtilde (u - v))

end StepChangeNorm

section MnwatvLoop

variable {m ι : Type*} [Fintype m] [Fintype ι]

/-- Fuel-bounded auxiliary recursion executing `mnwatvStep` up to `fuel` times and stopping early
with flag `true` as soon as `stepChangeNorm next.1 state.1 < tol`. -/
def mnwatvLoopAux (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho delta tol : ℝ) :
    ℕ → ℕ → ((ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) →
      ((ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) × ℕ × Bool
  | 0, steps, state => (state, steps, false)
  | fuel + 1, steps, state =>
      let next := mnwatvStep S Dx Dy Ωtilde δV lam rho delta state
      if stepChangeNorm next.1 state.1 < tol then (next, steps + 1, true)
      else mnwatvLoopAux S Dx Dy Ωtilde δV lam rho delta tol fuel (steps + 1) next

@[simp, grind =]
theorem mnwatvLoopAux_zero (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho delta tol : ℝ) (steps : ℕ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) :
    mnwatvLoopAux S Dx Dy Ωtilde δV lam rho delta tol 0 steps state = (state, steps, false) := by
  rfl

/-- Successor unfolding formula for `mnwatvLoopAux`. -/
theorem mnwatvLoopAux_succ (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho delta tol : ℝ) (fuel steps : ℕ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) :
    mnwatvLoopAux S Dx Dy Ωtilde δV lam rho delta tol (fuel + 1) steps state =
      if stepChangeNorm (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state).1 state.1 < tol then
        (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state, steps + 1, true)
      else
        mnwatvLoopAux S Dx Dy Ωtilde δV lam rho delta tol fuel (steps + 1)
          (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state) := by
  rfl

/-- Bounded-iteration MNWATV loop executing up to `maxIter - 1` steps from `admmInitState ι` and
returning `(finalState, steps, stoppedEarly)`. -/
def mnwatvLoop (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho delta tol : ℝ) (maxIter : ℕ) :
    ((ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) × ℕ × Bool :=
  mnwatvLoopAux S Dx Dy Ωtilde δV lam rho delta tol (maxIter - 1) 0 (admmInitState ι)

/-- Definitional formula for `Papers.«arxiv-2203.00250».mnwatvLoop`. -/
theorem mnwatvLoop_def (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho delta tol : ℝ) (maxIter : ℕ) :
    mnwatvLoop S Dx Dy Ωtilde δV lam rho delta tol maxIter =
      mnwatvLoopAux S Dx Dy Ωtilde δV lam rho delta tol (maxIter - 1) 0 (admmInitState ι) := by
  rfl

/-- Final 4-tuple ADMM state $(\delta\bm{\sigma}, \mathbf{z}, \mathbf{p}, \mathbf{y})$ returned by
`mnwatvLoop`. -/
def mnwatvLoopState (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho delta tol : ℝ) (maxIter : ℕ) :
    (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) :=
  (mnwatvLoop S Dx Dy Ωtilde δV lam rho delta tol maxIter).1

/-- Definitional formula for `Papers.«arxiv-2203.00250».mnwatvLoopState`. -/
theorem mnwatvLoopState_def (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho delta tol : ℝ) (maxIter : ℕ) :
    mnwatvLoopState S Dx Dy Ωtilde δV lam rho delta tol maxIter =
      (mnwatvLoop S Dx Dy Ωtilde δV lam rho delta tol maxIter).1 := by
  rfl

/-- Number of `mnwatvStep` updates executed by `mnwatvLoop` before termination. -/
def mnwatvLoopSteps (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho delta tol : ℝ) (maxIter : ℕ) : ℕ :=
  (mnwatvLoop S Dx Dy Ωtilde δV lam rho delta tol maxIter).2.1

/-- Definitional formula for `Papers.«arxiv-2203.00250».mnwatvLoopSteps`. -/
theorem mnwatvLoopSteps_def (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho delta tol : ℝ) (maxIter : ℕ) :
    mnwatvLoopSteps S Dx Dy Ωtilde δV lam rho delta tol maxIter =
      (mnwatvLoop S Dx Dy Ωtilde δV lam rho delta tol maxIter).2.1 := by
  rfl

/-- Boolean flag recording whether `mnwatvLoop` terminated via the tolerance condition. -/
def mnwatvStoppedEarly (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho delta tol : ℝ) (maxIter : ℕ) : Bool :=
  (mnwatvLoop S Dx Dy Ωtilde δV lam rho delta tol maxIter).2.2

/-- Definitional formula for `Papers.«arxiv-2203.00250».mnwatvStoppedEarly`. -/
theorem mnwatvStoppedEarly_def (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho delta tol : ℝ) (maxIter : ℕ) :
    mnwatvStoppedEarly S Dx Dy Ωtilde δV lam rho delta tol maxIter =
      (mnwatvLoop S Dx Dy Ωtilde δV lam rho delta tol maxIter).2.2 := by
  rfl

/-- Full MNWATV perturbation reconstruction filtering boundary artifacts via
`preprocessedVoltage (boundarySubmatrix S B) lamB δV` and running `mnwatvLoop` on `Ωtilde`. -/
def mnwatvPerturbation (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (B Ωtilde : Set ι) (δV : m → ℝ) (lamB lam rho delta tol : ℝ) (maxIter : ℕ) : ι → ℝ := by
  classical
  exact (mnwatvLoopState S Dx Dy Ωtilde
    (preprocessedVoltage (boundarySubmatrix S B) lamB δV) lam rho delta tol maxIter).1

/-- Definitional formula for `Papers.«arxiv-2203.00250».mnwatvPerturbation`. -/
theorem mnwatvPerturbation_def (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (B Ωtilde : Set ι) [Fintype B] [DecidableEq B]
    (δV : m → ℝ) (lamB lam rho delta tol : ℝ) (maxIter : ℕ) :
    mnwatvPerturbation S Dx Dy B Ωtilde δV lamB lam rho delta tol maxIter =
      (mnwatvLoopState S Dx Dy Ωtilde
        (preprocessedVoltage (boundarySubmatrix S B) lamB δV) lam rho delta tol maxIter).1 := by
  classical
  exact congr_arg Prod.fst (congr_arg
    (fun v ↦ mnwatvLoopState S Dx Dy Ωtilde v lam rho delta tol maxIter) (by congr!))

/-- Pointwise evaluation of `mnwatvPerturbation`. -/
theorem mnwatvPerturbation_apply (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (B Ωtilde : Set ι) [Fintype B] [DecidableEq B]
    (δV : m → ℝ) (lamB lam rho delta tol : ℝ) (maxIter : ℕ) (q : ι) :
    mnwatvPerturbation S Dx Dy B Ωtilde δV lamB lam rho delta tol maxIter q =
      (mnwatvLoopState S Dx Dy Ωtilde
        (preprocessedVoltage (boundarySubmatrix S B) lamB δV) lam rho delta tol maxIter).1 q := by
  rw [mnwatvPerturbation_def]

/-- Full MNWATV conductivity reconstruction $\bm{\sigma} = \sigma_0 + \delta\bm{\sigma}$ combining
boundary pre-processing, interior blocking, and reference background conductivity $\sigma_0$. -/
def mnwatvReconstruct (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (B Ωtilde : Set ι) (σ₀ : ℝ) (δV : m → ℝ) (lamB lam rho delta tol : ℝ) (maxIter : ℕ) : ι → ℝ :=
  fun q ↦ σ₀ + mnwatvPerturbation S Dx Dy B Ωtilde δV lamB lam rho delta tol maxIter q

/-- Definitional formula for `Papers.«arxiv-2203.00250».mnwatvReconstruct`. -/
theorem mnwatvReconstruct_def (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (B Ωtilde : Set ι) (σ₀ : ℝ) (δV : m → ℝ) (lamB lam rho delta tol : ℝ) (maxIter : ℕ) :
    mnwatvReconstruct S Dx Dy B Ωtilde σ₀ δV lamB lam rho delta tol maxIter =
      fun q ↦ σ₀ + mnwatvPerturbation S Dx Dy B Ωtilde δV lamB lam rho delta tol maxIter q := by
  rfl

@[simp, grind =]
theorem mnwatvReconstruct_apply (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (B Ωtilde : Set ι) (σ₀ : ℝ) (δV : m → ℝ) (lamB lam rho delta tol : ℝ) (maxIter : ℕ) (q : ι) :
    mnwatvReconstruct S Dx Dy B Ωtilde σ₀ δV lamB lam rho delta tol maxIter q =
      σ₀ + mnwatvPerturbation S Dx Dy B Ωtilde δV lamB lam rho delta tol maxIter q := by
  rfl

/-- Unblocked NWATV perturbation reconstruction (`Ωtilde = Set.univ`, raw voltage datum `δV`). -/
def nwatvPerturbation (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (δV : m → ℝ) (lam rho delta tol : ℝ) (maxIter : ℕ) : ι → ℝ :=
  (mnwatvLoopState S Dx Dy Set.univ δV lam rho delta tol maxIter).1

/-- Definitional formula for `Papers.«arxiv-2203.00250».nwatvPerturbation`. -/
theorem nwatvPerturbation_def (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (δV : m → ℝ) (lam rho delta tol : ℝ) (maxIter : ℕ) :
    nwatvPerturbation S Dx Dy δV lam rho delta tol maxIter =
      (mnwatvLoopState S Dx Dy Set.univ δV lam rho delta tol maxIter).1 := by
  rfl

/-- Pointwise evaluation of `nwatvPerturbation`. -/
theorem nwatvPerturbation_apply (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (δV : m → ℝ) (lam rho delta tol : ℝ) (maxIter : ℕ) (q : ι) :
    nwatvPerturbation S Dx Dy δV lam rho delta tol maxIter q =
      (mnwatvLoopState S Dx Dy Set.univ δV lam rho delta tol maxIter).1 q := by
  rfl

/-- Unblocked NWATV conductivity reconstruction $\bm{\sigma} = \sigma_0 + \delta\bm{\sigma}$. -/
def nwatvReconstruct (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (σ₀ : ℝ) (δV : m → ℝ) (lam rho delta tol : ℝ) (maxIter : ℕ) : ι → ℝ :=
  fun q ↦ σ₀ + nwatvPerturbation S Dx Dy δV lam rho delta tol maxIter q

/-- Definitional formula for `Papers.«arxiv-2203.00250».nwatvReconstruct`. -/
theorem nwatvReconstruct_def (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (σ₀ : ℝ) (δV : m → ℝ) (lam rho delta tol : ℝ) (maxIter : ℕ) :
    nwatvReconstruct S Dx Dy σ₀ δV lam rho delta tol maxIter =
      fun q ↦ σ₀ + nwatvPerturbation S Dx Dy δV lam rho delta tol maxIter q := by
  rfl

@[simp, grind =]
theorem nwatvReconstruct_apply (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (σ₀ : ℝ) (δV : m → ℝ) (lam rho delta tol : ℝ) (maxIter : ℕ) (q : ι) :
    nwatvReconstruct S Dx Dy σ₀ δV lam rho delta tol maxIter q =
      σ₀ + nwatvPerturbation S Dx Dy δV lam rho delta tol maxIter q := by
  rfl

/-- With `B = ∅` and `Ωtilde = Set.univ`, `mnwatvPerturbation` reduces to `nwatvPerturbation`. -/
@[simp, grind =]
theorem mnwatvPerturbation_empty_univ (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (δV : m → ℝ) (lamB lam rho delta tol : ℝ) (maxIter : ℕ) :
    mnwatvPerturbation S Dx Dy ∅ Set.univ δV lamB lam rho delta tol maxIter =
      nwatvPerturbation S Dx Dy δV lam rho delta tol maxIter := by
  classical
  rw [mnwatvPerturbation_def, nwatvPerturbation_def, preprocessedVoltage_def]
  have hmul : ∀ w : (∅ : Set ι) → ℝ, boundarySubmatrix S (∅ : Set ι) *ᵥ w = 0 := fun w ↦ by
    ext p
    simp [Matrix.mulVec, dotProduct]
  rw [hmul, sub_zero]

/-- With `B = ∅` and `Ωtilde = Set.univ`, `mnwatvReconstruct` reduces to `nwatvReconstruct`. -/
@[simp, grind =]
theorem mnwatvReconstruct_empty_univ (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (σ₀ : ℝ) (δV : m → ℝ) (lamB lam rho delta tol : ℝ) (maxIter : ℕ) :
    mnwatvReconstruct S Dx Dy ∅ Set.univ σ₀ δV lamB lam rho delta tol maxIter =
      nwatvReconstruct S Dx Dy σ₀ δV lam rho delta tol maxIter := by
  ext q
  simp

/-! #### Loop invariants, stopping criterion, and zero-measurement fixed point -/

private lemma mnwatvLoopAux_spec (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho delta tol : ℝ) :
    ∀ (fuel steps : ℕ)
      (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)),
      let res := mnwatvLoopAux S Dx Dy Ωtilde δV lam rho delta tol fuel steps state
      let f := mnwatvStep S Dx Dy Ωtilde δV lam rho delta
      steps ≤ res.2.1 ∧ res.2.1 ≤ steps + fuel ∧ res.1 = f^[res.2.1 - steps] state ∧
        (res.2.2 = false → res.2.1 = steps + fuel) ∧
        (res.2.2 = true →
          steps + 1 ≤ res.2.1 ∧ stepChangeNorm res.1.1 (f^[res.2.1 - 1 - steps] state).1 < tol)
  | 0, steps, state => by simp
  | fuel + 1, steps, state => by
      dsimp only
      rw [mnwatvLoopAux_succ]
      split_ifs with hstop
      · dsimp only
        refine ⟨by omega, by omega, ?_, by simp, fun _ ↦ ⟨by omega, ?_⟩⟩
        · simp [show steps + 1 - steps = 1 by omega]
        · simpa [show steps + 1 - 1 - steps = 0 by omega] using hstop
      · have ih := mnwatvLoopAux_spec S Dx Dy Ωtilde δV lam rho delta tol fuel (steps + 1)
          (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state)
        dsimp only at ih
        set r := mnwatvLoopAux S Dx Dy Ωtilde δV lam rho delta tol fuel (steps + 1)
          (mnwatvStep S Dx Dy Ωtilde δV lam rho delta state)
        rcases ih with ⟨hle1, hle2, hiter, hf0, ht0⟩
        refine ⟨by omega, by omega, ?_, fun hf ↦ by have := hf0 hf; omega, fun ht ↦ ?_⟩
        · rw [hiter, show r.2.1 - steps = (r.2.1 - (steps + 1)) + 1 by omega,
            Function.iterate_succ_apply]
        · obtain ⟨hge, hlt⟩ := ht0 ht
          refine ⟨by omega, ?_⟩
          rwa [show r.2.1 - 1 - steps = (r.2.1 - 1 - (steps + 1)) + 1 by omega,
            Function.iterate_succ_apply]

/-- Exact iterate characterization: `mnwatvLoopState` equals `(mnwatvStep ...)^[mnwatvLoopSteps]`
applied to `admmInitState ι`. -/
theorem mnwatvLoopState_eq_iterate (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho delta tol : ℝ) (maxIter : ℕ) :
    mnwatvLoopState S Dx Dy Ωtilde δV lam rho delta tol maxIter =
      (mnwatvStep S Dx Dy Ωtilde δV lam rho delta)^[
        mnwatvLoopSteps S Dx Dy Ωtilde δV lam rho delta tol maxIter] (admmInitState ι) := by
  simpa only [mnwatvLoopState_def, mnwatvLoopSteps_def, mnwatvLoop_def, Nat.sub_zero] using
    (mnwatvLoopAux_spec S Dx Dy Ωtilde δV lam rho delta tol (maxIter - 1) 0 (admmInitState ι)).2.2.1

/-- Exact iterate characterization for unblocked `nwatvPerturbation` via iterates of `nwatvStep`. -/
theorem nwatvPerturbation_eq_iterate_nwatvStep (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (δV : m → ℝ) (lam rho delta tol : ℝ) (maxIter : ℕ) :
    nwatvPerturbation S Dx Dy δV lam rho delta tol maxIter =
      ((nwatvStep S Dx Dy δV lam rho delta)^[
        mnwatvLoopSteps S Dx Dy Set.univ δV lam rho delta tol maxIter] (admmInitState ι)).1 := by
  rw [nwatvPerturbation_def, mnwatvLoopState_eq_iterate,
    funext (mnwatvStep_univ_eq_nwatvStep S Dx Dy δV lam rho delta)]

/-- The number of steps executed by `mnwatvLoop` never exceeds `maxIter - 1`. -/
theorem mnwatvLoopSteps_le (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho delta tol : ℝ) (maxIter : ℕ) :
    mnwatvLoopSteps S Dx Dy Ωtilde δV lam rho delta tol maxIter ≤ maxIter - 1 := by
  simpa only [mnwatvLoopSteps_def, mnwatvLoop_def, zero_add] using
    (mnwatvLoopAux_spec S Dx Dy Ωtilde δV lam rho delta tol (maxIter - 1) 0 (admmInitState ι)).2.1

/-- Whenever `2 ≤ maxIter`, `mnwatvLoop` executes at least one ADMM iteration. -/
theorem one_le_mnwatvLoopSteps (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho delta tol : ℝ) {maxIter : ℕ} (hM : 2 ≤ maxIter) :
    1 ≤ mnwatvLoopSteps S Dx Dy Ωtilde δV lam rho delta tol maxIter := by
  obtain ⟨fuel, hfuel⟩ : ∃ fuel : ℕ, maxIter - 1 = fuel + 1 := ⟨maxIter - 2, by omega⟩
  rw [mnwatvLoopSteps_def, mnwatvLoop_def, hfuel, mnwatvLoopAux_succ]
  split_ifs
  · simp
  · exact (mnwatvLoopAux_spec S Dx Dy Ωtilde δV lam rho delta tol fuel 1
      (mnwatvStep S Dx Dy Ωtilde δV lam rho delta (admmInitState ι))).1

/-- Stopping-criterion guarantee for `mnwatvLoop`: whenever `mnwatvLoop` terminates in strictly
fewer than `maxIter - 1` steps, `mnwatvStoppedEarly` is `true`, at least one step was executed, and
the terminating step satisfied `stepChangeNorm δσFinal δσPrev < tol`. -/
theorem mnwatvLoop_stopping_criterion (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho delta tol : ℝ) {maxIter : ℕ}
    (hlt : mnwatvLoopSteps S Dx Dy Ωtilde δV lam rho delta tol maxIter < maxIter - 1) :
    let k := mnwatvLoopSteps S Dx Dy Ωtilde δV lam rho delta tol maxIter
    let prev := (mnwatvStep S Dx Dy Ωtilde δV lam rho delta)^[k - 1] (admmInitState ι)
    1 ≤ k ∧ mnwatvStoppedEarly S Dx Dy Ωtilde δV lam rho delta tol maxIter = true ∧
      stepChangeNorm
        (mnwatvLoopState S Dx Dy Ωtilde δV lam rho delta tol maxIter).1 prev.1 < tol := by
  have hspec := mnwatvLoopAux_spec S Dx Dy Ωtilde δV lam rho delta tol (maxIter - 1) 0
    (admmInitState ι)
  simp only [← mnwatvLoop_def, ← mnwatvLoopState_def, ← mnwatvLoopSteps_def,
    ← mnwatvStoppedEarly_def, zero_add, Nat.sub_zero] at hspec
  rcases hspec with ⟨_, _, _, hfalse, htrue⟩
  have hbool : mnwatvStoppedEarly S Dx Dy Ωtilde δV lam rho delta tol maxIter = true := by
    cases hb : mnwatvStoppedEarly S Dx Dy Ωtilde δV lam rho delta tol maxIter
    · exfalso
      have := hfalse hb
      omega
    · rfl
  exact ⟨(htrue hbool).1, hbool, (htrue hbool).2⟩

/-- Outside `Ωtilde`, the perturbation returned by `mnwatvLoopState` vanishes for all `maxIter`. -/
@[simp, grind =]
theorem mnwatvLoopState_fst_of_notMem (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) {Ωtilde : Set ι}
    (δV : m → ℝ) (lam rho delta tol : ℝ) (maxIter : ℕ) {q : ι} (hq : q ∉ Ωtilde) :
    (mnwatvLoopState S Dx Dy Ωtilde δV lam rho delta tol maxIter).1 q = 0 := by
  rw [mnwatvLoopState_eq_iterate]
  cases mnwatvLoopSteps S Dx Dy Ωtilde δV lam rho delta tol maxIter with
  | zero => simp
  | succ k' =>
    rw [Function.iterate_succ_apply']
    exact mnwatvStep_fst_of_notMem S Dx Dy δV lam rho delta _ hq

/-- Outside `Ωtilde`, `mnwatvPerturbation` vanishes identically for every `maxIter : ℕ`. -/
@[simp, grind =]
theorem mnwatvPerturbation_of_notMem (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (B : Set ι) {Ωtilde : Set ι} (δV : m → ℝ) (lamB lam rho delta tol : ℝ) (maxIter : ℕ)
    {q : ι} (hq : q ∉ Ωtilde) :
    mnwatvPerturbation S Dx Dy B Ωtilde δV lamB lam rho delta tol maxIter q = 0 := by
  classical
  rw [mnwatvPerturbation_def]
  exact mnwatvLoopState_fst_of_notMem S Dx Dy _ lam rho delta tol maxIter hq

/-- Outside `Ωtilde`, `mnwatvReconstruct` preserves the exact reference conductivity `σ₀` for every
`maxIter : ℕ`. -/
theorem mnwatvReconstruct_of_notMem (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (B : Set ι) {Ωtilde : Set ι} (σ₀ : ℝ) (δV : m → ℝ) (lamB lam rho delta tol : ℝ) (maxIter : ℕ)
    {q : ι} (hq : q ∉ Ωtilde) :
    mnwatvReconstruct S Dx Dy B Ωtilde σ₀ δV lamB lam rho delta tol maxIter q = σ₀ := by
  rw [mnwatvReconstruct_apply, mnwatvPerturbation_of_notMem S Dx Dy B δV lamB lam rho delta tol
    maxIter hq, add_zero]

/-- Strict positivity of all edge-indicator weights in `mnwatvLoopState` whenever `0 < delta`. -/
theorem mnwatvLoopState_weight_pos (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (Ωtilde : Set ι)
    (δV : m → ℝ) (lam rho : ℝ) {delta : ℝ} (hdelta : 0 < delta) (tol : ℝ) (maxIter : ℕ)
    (k : Fin 2 × ι) :
    0 < (mnwatvLoopState S Dx Dy Ωtilde δV lam rho delta tol maxIter).2.2.1 k := by
  rw [mnwatvLoopState_eq_iterate]
  cases mnwatvLoopSteps S Dx Dy Ωtilde δV lam rho delta tol maxIter with
  | zero => exact admmInitState_weight_pos k
  | succ n' =>
    rw [Function.iterate_succ_apply']
    exact mnwatvStep_weight_pos S Dx Dy Ωtilde δV lam rho hdelta _ k

private lemma mnwatvStep_zero_primal_dual {S : Matrix m ι ℝ} {Dx Dy : Matrix ι ι ℝ}
    (hker : Matrix.HasJointTrivialKernel S (stackedDiff Dx Dy)) (Ωtilde : Set ι)
    (lam : ℝ) {rho : ℝ} (hrho : 0 < rho) (delta : ℝ)
    {state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)}
    (hz : state.2.1 = 0) (hy : state.2.2.2 = 0) :
    let next := mnwatvStep S Dx Dy Ωtilde 0 lam rho delta state
    next.1 = 0 ∧ next.2.1 = 0 ∧ next.2.2.2 = 0 := by
  have hraw : sigmaUpdate S (stackedDiff Dx Dy) 0 rho state.2.1 state.2.2.2 = 0 := by
    rw [hz, hy]
    symm
    exact (isMin_nwatvAugLag_sigma_iff_eq_sigmaUpdate hker 0 0 hrho 0 0 0 0).mp
      ((isMin_nwatvAugLag_sigma_iff_normal_eq S (stackedDiff Dx Dy) 0 0 hrho 0 0 0 0).mpr (by simp))
  have hfst : (mnwatvStep S Dx Dy Ωtilde 0 lam rho delta state).1 = 0 := by
    rw [mnwatvStep_fst, hraw, interiorBlock_zero]
  have hz' : (mnwatvStep S Dx Dy Ωtilde 0 lam rho delta state).2.1 = 0 := by
    rw [mnwatvStep_z, hfst, hy]
    ext k
    rw [zUpdate_apply, Matrix.mulVec_zero, Pi.zero_apply, zero_div, add_zero,
      softThresholdFormula_def]
    split_ifs <;> simp
  have hy' : (mnwatvStep S Dx Dy Ωtilde 0 lam rho delta state).2.2.2 = 0 := by
    rw [mnwatvStep_y, hfst, hz', hy, yUpdate_def, Matrix.mulVec_zero, sub_self, smul_zero,
      add_zero]
  exact ⟨hfst, hz', hy'⟩

private lemma iterate_mnwatvStep_zero_primal_dual {S : Matrix m ι ℝ} {Dx Dy : Matrix ι ι ℝ}
    (hker : Matrix.HasJointTrivialKernel S (stackedDiff Dx Dy)) (Ωtilde : Set ι)
    (lam : ℝ) {rho : ℝ} (hrho : 0 < rho) (delta : ℝ) :
    ∀ n : ℕ, let s := (mnwatvStep S Dx Dy Ωtilde 0 lam rho delta)^[n] (admmInitState ι)
      s.1 = 0 ∧ s.2.1 = 0 ∧ s.2.2.2 = 0
  | 0 => ⟨rfl, rfl, rfl⟩
  | n + 1 => by
      obtain ⟨_, hz, hy⟩ := iterate_mnwatvStep_zero_primal_dual hker Ωtilde lam hrho delta n
      rw [Function.iterate_succ_apply']
      exact mnwatvStep_zero_primal_dual hker Ωtilde lam hrho delta hz hy

/-- Zero-measurement fixed-point theorem for `mnwatvPerturbation`: under `0 < rho` and
`Matrix.HasJointTrivialKernel S (stackedDiff Dx Dy)`, zero boundary voltage `δV = 0` yields zero
perturbation for all `maxIter : ℕ`, stopping on step `1` whenever `0 < tol` and `2 ≤ maxIter`. -/
theorem mnwatvPerturbation_zero_voltage {S : Matrix m ι ℝ} {Dx Dy : Matrix ι ι ℝ}
    (hker : Matrix.HasJointTrivialKernel S (stackedDiff Dx Dy))
    (B Ωtilde : Set ι) (lamB lam : ℝ) {rho : ℝ} (hrho : 0 < rho) (delta tol : ℝ) (maxIter : ℕ) :
    mnwatvPerturbation S Dx Dy B Ωtilde 0 lamB lam rho delta tol maxIter = 0 ∧
      (0 < tol → 2 ≤ maxIter →
        mnwatvLoopSteps S Dx Dy Ωtilde 0 lam rho delta tol maxIter = 1 ∧
          mnwatvStoppedEarly S Dx Dy Ωtilde 0 lam rho delta tol maxIter = true) := by
  classical
  refine ⟨?_, fun htol hM ↦ ?_⟩
  · rw [mnwatvPerturbation_def, preprocessedVoltage_zero_right, mnwatvLoopState_eq_iterate]
    exact (iterate_mnwatvStep_zero_primal_dual hker Ωtilde lam hrho delta _).1
  · obtain ⟨fuel, hfuel⟩ : ∃ fuel : ℕ, maxIter - 1 = fuel + 1 := ⟨maxIter - 2, by omega⟩
    have hfst0 : (mnwatvStep S Dx Dy Ωtilde 0 lam rho delta (admmInitState ι)).1 = 0 :=
      (mnwatvStep_zero_primal_dual hker Ωtilde lam hrho delta rfl rfl).1
    have hnorm : stepChangeNorm (mnwatvStep S Dx Dy Ωtilde 0 lam rho delta (admmInitState ι)).1
        (admmInitState ι).1 < tol := by
      simpa only [hfst0, admmInitState_fst, stepChangeNorm_self] using htol
    simp only [mnwatvLoopSteps_def, mnwatvStoppedEarly_def, mnwatvLoop_def, hfuel,
      mnwatvLoopAux_succ, hnorm, ↓reduceIte, zero_add, and_self]

/-- Zero-measurement fixed-point theorem for `mnwatvReconstruct`: under `0 < rho` and
`Matrix.HasJointTrivialKernel S (stackedDiff Dx Dy)`, `δV = 0` recovers `fun _ ↦ σ₀`. -/
theorem mnwatvReconstruct_zero_voltage {S : Matrix m ι ℝ} {Dx Dy : Matrix ι ι ℝ}
    (hker : Matrix.HasJointTrivialKernel S (stackedDiff Dx Dy))
    (B Ωtilde : Set ι) (σ₀ : ℝ) (lamB lam : ℝ) {rho : ℝ} (hrho : 0 < rho) (delta tol : ℝ)
    (maxIter : ℕ) :
    mnwatvReconstruct S Dx Dy B Ωtilde σ₀ 0 lamB lam rho delta tol maxIter = fun _ ↦ σ₀ := by
  have h0 := (mnwatvPerturbation_zero_voltage hker B Ωtilde lamB lam hrho delta tol maxIter).1
  ext q
  rw [mnwatvReconstruct_apply, h0, Pi.zero_apply, add_zero]

/-- Zero-measurement fixed-point corollary for unblocked `nwatvReconstruct`. -/
theorem nwatvReconstruct_zero_voltage {S : Matrix m ι ℝ} {Dx Dy : Matrix ι ι ℝ}
    (hker : Matrix.HasJointTrivialKernel S (stackedDiff Dx Dy))
    (σ₀ : ℝ) (lam : ℝ) {rho : ℝ} (hrho : 0 < rho) (delta tol : ℝ) (maxIter : ℕ) :
    nwatvReconstruct S Dx Dy σ₀ 0 lam rho delta tol maxIter = fun _ ↦ σ₀ := by
  rw [← mnwatvReconstruct_empty_univ S Dx Dy σ₀ 0 0 lam rho delta tol maxIter]
  exact mnwatvReconstruct_zero_voltage hker ∅ Set.univ σ₀ 0 lam hrho delta tol maxIter

end MnwatvLoop

end Papers.arxiv_2203_00250
