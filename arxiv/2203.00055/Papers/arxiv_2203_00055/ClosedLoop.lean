module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sribalaji C. Anand, André M. H. Teixeira,
   "Risk-averse controller design against data injection attacks on actuators for uncertain
   control systems", arXiv:2203.00055, https://arxiv.org/abs/2203.00055, DOI:
   https://doi.org/10.23919/ACC53348.2022.9867257. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Closed-Loop System Under Actuator Attacks and Primal OOG

Formalization of Section II (closed-loop dynamics) and Section III (primal output-to-output
$\ell_2$-gain problem) from Anand and Teixeira (`arXiv:2203.00055`).

## Main declarations

- `UncertainPlant`, `UncertainPlant.plantMatrix`, `IsControllablePlant`, `IsInvertibleBC`,
  `IsInvertibleCJ`: uncertain square LTI plant and standing assumptions.
- `coupledState`, `processState`, `detectorState`, `perfOut`, `residueOut`, `clA`, `clB`, `clCp`,
  `clCr`, `clTraj`, `closedLoop_eq_coupled`: coupled dynamics and closed-loop equivalence.
- `horizonEnergy`, `horizonEnergy_eq_tail_of_zero_init`, `clPerfOut`, `clResidueOut`,
  `oogPrimal`, `detOOGPrimal`, `oogPrimalSet_bddAbove`, `oogPrimal_nonneg`,
  `oogPrimal_mono_threshold`, `oogPrimal_zero_threshold`: finite-horizon energy and primal OOG.

## Source correspondence

In `arXiv:2203.00055` (`2_Problembackground.tex`, `3_Problem_Formulation.tex`):
- `\eqref{P}`, `\eqref{C}`, `\eqref{D}`: `processState`, `detectorState`, `perfOut`, `residueOut`.
- Assumption 2.1, Assumption 2.2, Assumption 2.3:
  `IsControllablePlant`, `IsInvertibleBC`, zero-initial-state `clPerfOut`/`clResidueOut`.
- `\eqref{system:CL}`: `clA`, `clB`, `clCp`, `clCr`, `clTraj`, `closedLoop_eq_coupled`.
- `\eqref{opti_oog_primal}`, `\eqref{eqq4}`: `horizonEnergy`, `oogPrimal`, `detOOGPrimal`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2203_00055

/-! ### Uncertain square LTI plant and standing assumptions -/

section Plant

/-- Square discrete-time LTI plant with parametric uncertainty $\Delta A(\delta)$, performance
output matrix $C_J$, and observer gain $L$. -/
structure UncertainPlant (n_x : ℕ) (Ω : Type*) where
  /-- Nominal state transition matrix $A$. -/
  A : Matrix (Fin n_x) (Fin n_x) ℝ
  /-- Input matrix $B$. -/
  B : Matrix (Fin n_x) (Fin n_x) ℝ
  /-- Measurement output matrix $C$. -/
  C : Matrix (Fin n_x) (Fin n_x) ℝ
  /-- Virtual performance output matrix $C_J$. -/
  C_J : Matrix (Fin n_x) (Fin n_x) ℝ
  /-- Detector observer gain $L$. -/
  L : Matrix (Fin n_x) (Fin n_x) ℝ
  /-- Parametric uncertainty perturbation $\Delta A(\delta)$. -/
  ΔA : Ω → Matrix (Fin n_x) (Fin n_x) ℝ
  /-- Distinguished nominal uncertainty parameter in $\Omega$. -/
  zeroΩ : Ω
  /-- Zero uncertainty yields zero perturbation: $\Delta A(0) = 0$. -/
  ΔA_zero : ΔA zeroΩ = 0

variable {n_x : ℕ} {Ω : Type*}

/-- Uncertain plant state matrix $A^\Delta = A + \Delta A(\delta)$ at uncertainty $\delta$. -/
def UncertainPlant.plantMatrix (sys : UncertainPlant n_x Ω) (δ : Ω) :
    Matrix (Fin n_x) (Fin n_x) ℝ := sys.A + sys.ΔA δ

/-- Definitional formula for `UncertainPlant.plantMatrix`. -/
theorem plantMatrix_def (sys : UncertainPlant n_x Ω) (δ : Ω) :
    sys.plantMatrix δ = sys.A + sys.ΔA δ := rfl

/-- At `sys.zeroΩ`, `UncertainPlant.plantMatrix` equals `sys.A`. -/
@[simp, grind =]
lemma plantMatrix_zero (sys : UncertainPlant n_x Ω) : sys.plantMatrix sys.zeroΩ = sys.A := by
  simp [UncertainPlant.plantMatrix, sys.ΔA_zero]

/-- Controllability of $(A^\Delta, B)$ for every uncertainty parameter $\delta \in \Omega$. -/
def IsControllablePlant (sys : UncertainPlant n_x Ω) (Ω_set : Set Ω) : Prop :=
  ∀ δ ∈ Ω_set, Matrix.IsControllable (sys.plantMatrix δ) sys.B

/-- Definitional proposition for `IsControllablePlant`. -/
theorem isControllablePlant_def (sys : UncertainPlant n_x Ω) (Ω_set : Set Ω) :
    IsControllablePlant sys Ω_set =
      (∀ δ ∈ Ω_set, Matrix.IsControllable (sys.plantMatrix δ) sys.B) := rfl

/-- Characterization of `IsControllablePlant` by pointwise controllability on `Ω_set`. -/
@[simp, grind =]
lemma isControllablePlant_iff {sys : UncertainPlant n_x Ω} {Ω_set : Set Ω} :
    IsControllablePlant sys Ω_set ↔
      ∀ δ ∈ Ω_set, Matrix.IsControllable (sys.plantMatrix δ) sys.B := Iff.rfl

/-- Invertibility of the input and measurement matrices $B$ and $C$. -/
def IsInvertibleBC (sys : UncertainPlant n_x Ω) : Prop := IsUnit sys.B.det ∧ IsUnit sys.C.det

/-- Definitional proposition for `IsInvertibleBC`. -/
theorem isInvertibleBC_def (sys : UncertainPlant n_x Ω) :
    IsInvertibleBC sys = (IsUnit sys.B.det ∧ IsUnit sys.C.det) := rfl

/-- Characterization of `IsInvertibleBC`. -/
@[simp, grind =]
lemma isInvertibleBC_iff {sys : UncertainPlant n_x Ω} :
    IsInvertibleBC sys ↔ IsUnit sys.B.det ∧ IsUnit sys.C.det := Iff.rfl

/-- Invertibility of the performance output matrix $C_J$. -/
def IsInvertibleCJ (sys : UncertainPlant n_x Ω) : Prop := IsUnit sys.C_J.det

/-- Definitional proposition for `IsInvertibleCJ`. -/
theorem isInvertibleCJ_def (sys : UncertainPlant n_x Ω) :
    IsInvertibleCJ sys = IsUnit sys.C_J.det := rfl

/-- Characterization of `IsInvertibleCJ`. -/
@[simp, grind =]
lemma isInvertibleCJ_iff {sys : UncertainPlant n_x Ω} :
    IsInvertibleCJ sys ↔ IsUnit sys.C_J.det := Iff.rfl

end Plant

/-! ### Coupled process–controller–detector dynamics and closed-loop equivalence -/

section CoupledClosedLoop

variable {n_x : ℕ} {Ω : Type*}

/-- Coupled state pair $(x_p[k], \hat{x}_p[k])$ under static output feedback $u[k] = K y[k]$,
actuator attack $\tilde{u}[k] = u[k] + a[k]$, and observer-based detector update. -/
def coupledState (sys : UncertainPlant n_x Ω) (δ : Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_p0 xhat_p0 : Fin n_x → ℝ) (a : ℕ → Fin n_x → ℝ) :
    ℕ → (Fin n_x → ℝ) × (Fin n_x → ℝ)
  | 0 => (x_p0, xhat_p0)
  | k + 1 =>
    let st := coupledState sys δ K x_p0 xhat_p0 a k
    let y := sys.C *ᵥ st.1
    let u := K *ᵥ y
    (sys.plantMatrix δ *ᵥ st.1 + sys.B *ᵥ (u + a k),
      sys.A *ᵥ st.2 + sys.B *ᵥ u + sys.L *ᵥ (y - sys.C *ᵥ st.2))

/-- Process state trajectory $x_p[k]$ in the coupled plant–controller–detector loop. -/
def processState (sys : UncertainPlant n_x Ω) (δ : Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_p0 xhat_p0 : Fin n_x → ℝ) (a : ℕ → Fin n_x → ℝ) (k : ℕ) : Fin n_x → ℝ :=
  (coupledState sys δ K x_p0 xhat_p0 a k).1

/-- Initial value of `processState` at $k = 0$. -/
@[simp, grind =]
lemma processState_zero (sys : UncertainPlant n_x Ω) (δ : Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_p0 xhat_p0 : Fin n_x → ℝ) (a : ℕ → Fin n_x → ℝ) :
    processState sys δ K x_p0 xhat_p0 a 0 = x_p0 := rfl

/-- One-step recursion for `processState`. -/
@[simp, grind =]
lemma processState_succ (sys : UncertainPlant n_x Ω) (δ : Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_p0 xhat_p0 : Fin n_x → ℝ) (a : ℕ → Fin n_x → ℝ) (k : ℕ) :
    processState sys δ K x_p0 xhat_p0 a (k + 1) =
      sys.plantMatrix δ *ᵥ processState sys δ K x_p0 xhat_p0 a k +
        sys.B *ᵥ (K *ᵥ (sys.C *ᵥ processState sys δ K x_p0 xhat_p0 a k) + a k) := rfl

/-- Detector state estimate trajectory $\hat{x}_p[k]$ in the coupled loop. -/
def detectorState (sys : UncertainPlant n_x Ω) (δ : Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_p0 xhat_p0 : Fin n_x → ℝ) (a : ℕ → Fin n_x → ℝ) (k : ℕ) : Fin n_x → ℝ :=
  (coupledState sys δ K x_p0 xhat_p0 a k).2

/-- Initial value of `detectorState` at $k = 0$. -/
@[simp, grind =]
lemma detectorState_zero (sys : UncertainPlant n_x Ω) (δ : Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_p0 xhat_p0 : Fin n_x → ℝ) (a : ℕ → Fin n_x → ℝ) :
    detectorState sys δ K x_p0 xhat_p0 a 0 = xhat_p0 := rfl

/-- One-step recursion for `detectorState`. -/
@[simp, grind =]
lemma detectorState_succ (sys : UncertainPlant n_x Ω) (δ : Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_p0 xhat_p0 : Fin n_x → ℝ) (a : ℕ → Fin n_x → ℝ) (k : ℕ) :
    detectorState sys δ K x_p0 xhat_p0 a (k + 1) =
      sys.A *ᵥ detectorState sys δ K x_p0 xhat_p0 a k +
        sys.B *ᵥ (K *ᵥ (sys.C *ᵥ processState sys δ K x_p0 xhat_p0 a k)) +
        sys.L *ᵥ (sys.C *ᵥ processState sys δ K x_p0 xhat_p0 a k -
          sys.C *ᵥ detectorState sys δ K x_p0 xhat_p0 a k) := rfl

/-- Virtual performance output $y_p[k] = C_J x_p[k]$ of the coupled loop. -/
def perfOut (sys : UncertainPlant n_x Ω) (δ : Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_p0 xhat_p0 : Fin n_x → ℝ) (a : ℕ → Fin n_x → ℝ) (k : ℕ) : Fin n_x → ℝ :=
  sys.C_J *ᵥ processState sys δ K x_p0 xhat_p0 a k

/-- Definitional formula for `perfOut`. -/
theorem perfOut_def (sys : UncertainPlant n_x Ω) (δ : Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_p0 xhat_p0 : Fin n_x → ℝ) (a : ℕ → Fin n_x → ℝ) (k : ℕ) :
    perfOut sys δ K x_p0 xhat_p0 a k = sys.C_J *ᵥ processState sys δ K x_p0 xhat_p0 a k := rfl

/-- Detector residue output $y_r[k] = C x_p[k] - C \hat{x}_p[k]$ of the coupled loop. -/
def residueOut (sys : UncertainPlant n_x Ω) (δ : Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_p0 xhat_p0 : Fin n_x → ℝ) (a : ℕ → Fin n_x → ℝ) (k : ℕ) : Fin n_x → ℝ :=
  sys.C *ᵥ processState sys δ K x_p0 xhat_p0 a k -
    sys.C *ᵥ detectorState sys δ K x_p0 xhat_p0 a k

/-- Definitional formula for `residueOut`. -/
theorem residueOut_def (sys : UncertainPlant n_x Ω) (δ : Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_p0 xhat_p0 : Fin n_x → ℝ) (a : ℕ → Fin n_x → ℝ) (k : ℕ) :
    residueOut sys δ K x_p0 xhat_p0 a k =
      sys.C *ᵥ processState sys δ K x_p0 xhat_p0 a k -
        sys.C *ᵥ detectorState sys δ K x_p0 xhat_p0 a k := rfl

/-- Augmented closed-loop transition matrix $A_{cl}^{\Delta}$ on $(x_p, x_p - \hat{x}_p)$. -/
def clA (sys : UncertainPlant n_x Ω) (δ : Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ) :
    Matrix (Fin n_x ⊕ Fin n_x) (Fin n_x ⊕ Fin n_x) ℝ :=
  Matrix.fromBlocks (sys.plantMatrix δ + sys.B * K * sys.C) 0 (sys.ΔA δ) (sys.A - sys.L * sys.C)

/-- Definitional formula for `clA`. -/
theorem clA_def (sys : UncertainPlant n_x Ω) (δ : Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ) :
    clA sys δ K = Matrix.fromBlocks (sys.plantMatrix δ + sys.B * K * sys.C) 0
      (sys.ΔA δ) (sys.A - sys.L * sys.C) := rfl

/-- Augmented closed-loop attack input matrix $B_{cl} = [B^T, B^T]^T$. -/
def clB (sys : UncertainPlant n_x Ω) : Matrix (Fin n_x ⊕ Fin n_x) (Fin n_x) ℝ :=
  Matrix.fromRows sys.B sys.B

/-- Definitional formula for `clB`. -/
theorem clB_def (sys : UncertainPlant n_x Ω) : clB sys = Matrix.fromRows sys.B sys.B := rfl

/-- Augmented closed-loop performance output matrix $C_p = [C_J, 0]$. -/
def clCp (sys : UncertainPlant n_x Ω) : Matrix (Fin n_x) (Fin n_x ⊕ Fin n_x) ℝ :=
  Matrix.fromCols sys.C_J 0

/-- Definitional formula for `clCp`. -/
theorem clCp_def (sys : UncertainPlant n_x Ω) : clCp sys = Matrix.fromCols sys.C_J 0 := rfl

/-- Augmented closed-loop residue output matrix $C_r = [0, C]$. -/
def clCr (sys : UncertainPlant n_x Ω) : Matrix (Fin n_x) (Fin n_x ⊕ Fin n_x) ℝ :=
  Matrix.fromCols 0 sys.C

/-- Definitional formula for `clCr`. -/
theorem clCr_def (sys : UncertainPlant n_x Ω) : clCr sys = Matrix.fromCols 0 sys.C := rfl

/-- Augmented closed-loop state trajectory starting from $(x_p[0], x_p[0] - \hat{x}_p[0])$. -/
def clTraj (sys : UncertainPlant n_x Ω) (δ : Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_p0 xhat_p0 : Fin n_x → ℝ) (a : ℕ → Fin n_x → ℝ) : ℕ → Fin n_x ⊕ Fin n_x → ℝ :=
  Matrix.controlTrajectory (clA sys δ K) (clB sys) (Sum.elim x_p0 (x_p0 - xhat_p0)) a

/-- Definitional formula for `clTraj`. -/
theorem clTraj_def (sys : UncertainPlant n_x Ω) (δ : Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_p0 xhat_p0 : Fin n_x → ℝ) (a : ℕ → Fin n_x → ℝ) :
    clTraj sys δ K x_p0 xhat_p0 a =
      Matrix.controlTrajectory (clA sys δ K) (clB sys) (Sum.elim x_p0 (x_p0 - xhat_p0)) a := rfl

/-- Initial value of `clTraj` at $k = 0$. -/
@[simp, grind =]
lemma clTraj_zero (sys : UncertainPlant n_x Ω) (δ : Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_p0 xhat_p0 : Fin n_x → ℝ) (a : ℕ → Fin n_x → ℝ) :
    clTraj sys δ K x_p0 xhat_p0 a 0 = Sum.elim x_p0 (x_p0 - xhat_p0) := rfl

/-- One-step transition of `clTraj`. -/
@[simp, grind =]
lemma clTraj_succ (sys : UncertainPlant n_x Ω) (δ : Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_p0 xhat_p0 : Fin n_x → ℝ) (a : ℕ → Fin n_x → ℝ) (k : ℕ) :
    clTraj sys δ K x_p0 xhat_p0 a (k + 1) =
      clA sys δ K *ᵥ clTraj sys δ K x_p0 xhat_p0 a k + clB sys *ᵥ a k := rfl

/-- Equivalence between the augmented closed-loop state trajectory and the coupled
process–controller–detector recursion $(x_p[k], x_p[k] - \hat{x}_p[k])$. -/
theorem closedLoop_eq_coupled (sys : UncertainPlant n_x Ω) (δ : Ω)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) (x_p0 xhat_p0 : Fin n_x → ℝ)
    (a : ℕ → Fin n_x → ℝ) (k : ℕ) :
    Matrix.controlTrajectory (clA sys δ K) (clB sys) (Sum.elim x_p0 (x_p0 - xhat_p0)) a k =
      Sum.elim (processState sys δ K x_p0 xhat_p0 a k)
        (processState sys δ K x_p0 xhat_p0 a k - detectorState sys δ K x_p0 xhat_p0 a k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Matrix.controlTrajectory_succ, ih, clA, clB, Matrix.fromBlocks_mulVec,
      Matrix.fromRows_mulVec]
    have h1 : (sys.plantMatrix δ + sys.B * K * sys.C) *ᵥ processState sys δ K x_p0 xhat_p0 a k +
        0 *ᵥ (processState sys δ K x_p0 xhat_p0 a k - detectorState sys δ K x_p0 xhat_p0 a k) +
        sys.B *ᵥ a k = processState sys δ K x_p0 xhat_p0 a (k + 1) := by
      simp [Matrix.add_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec, add_assoc]
    have h2 : sys.ΔA δ *ᵥ processState sys δ K x_p0 xhat_p0 a k + (sys.A - sys.L * sys.C) *ᵥ
          (processState sys δ K x_p0 xhat_p0 a k - detectorState sys δ K x_p0 xhat_p0 a k) +
        sys.B *ᵥ a k =
        processState sys δ K x_p0 xhat_p0 a (k + 1) -
          detectorState sys δ K x_p0 xhat_p0 a (k + 1) := by
      simp only [processState_succ, detectorState_succ, UncertainPlant.plantMatrix,
        Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
        ← Matrix.mulVec_mulVec]
      abel
    ext (i | i) <;> [exact congrFun h1 i; exact congrFun h2 i]

/-- Equivalence between augmented closed-loop performance output $C_p x[k]$ and `perfOut`. -/
theorem closedLoop_perfOut_eq (sys : UncertainPlant n_x Ω) (δ : Ω)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) (x_p0 xhat_p0 : Fin n_x → ℝ)
    (a : ℕ → Fin n_x → ℝ) (k : ℕ) :
    clCp sys *ᵥ clTraj sys δ K x_p0 xhat_p0 a k = perfOut sys δ K x_p0 xhat_p0 a k := by
  rw [clTraj, closedLoop_eq_coupled, clCp, Matrix.fromCols_mulVec_sumElim,
    Matrix.zero_mulVec, add_zero, perfOut]

/-- Equivalence between augmented closed-loop residue output $C_r x[k]$ and `residueOut`. -/
theorem closedLoop_residueOut_eq (sys : UncertainPlant n_x Ω) (δ : Ω)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) (x_p0 xhat_p0 : Fin n_x → ℝ)
    (a : ℕ → Fin n_x → ℝ) (k : ℕ) :
    clCr sys *ᵥ clTraj sys δ K x_p0 xhat_p0 a k = residueOut sys δ K x_p0 xhat_p0 a k := by
  rw [clTraj, closedLoop_eq_coupled, clCr, Matrix.fromCols_mulVec_sumElim,
    Matrix.zero_mulVec, zero_add, Matrix.mulVec_sub, residueOut]

/-- Performance output of the closed-loop system starting from equilibrium $x[0] = 0$. -/
def clPerfOut (sys : UncertainPlant n_x Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ) (δ : Ω)
    (a : ℕ → Fin n_x → ℝ) (k : ℕ) : Fin n_x → ℝ :=
  clCp sys *ᵥ Matrix.controlTrajectory (clA sys δ K) (clB sys) 0 a k

/-- Definitional formula for `clPerfOut`. -/
theorem clPerfOut_def (sys : UncertainPlant n_x Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ) (δ : Ω)
    (a : ℕ → Fin n_x → ℝ) (k : ℕ) :
    clPerfOut sys K δ a k =
      clCp sys *ᵥ Matrix.controlTrajectory (clA sys δ K) (clB sys) 0 a k := rfl

/-- Residue output of the closed-loop system starting from equilibrium $x[0] = 0$. -/
def clResidueOut (sys : UncertainPlant n_x Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ) (δ : Ω)
    (a : ℕ → Fin n_x → ℝ) (k : ℕ) : Fin n_x → ℝ :=
  clCr sys *ᵥ Matrix.controlTrajectory (clA sys δ K) (clB sys) 0 a k

/-- Definitional formula for `clResidueOut`. -/
theorem clResidueOut_def (sys : UncertainPlant n_x Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ) (δ : Ω)
    (a : ℕ → Fin n_x → ℝ) (k : ℕ) :
    clResidueOut sys K δ a k =
      clCr sys *ᵥ Matrix.controlTrajectory (clA sys δ K) (clB sys) 0 a k := rfl

/-- At $k = 0$, `clPerfOut` vanishes. -/
@[simp, grind =]
lemma clPerfOut_zero (sys : UncertainPlant n_x Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ) (δ : Ω)
    (a : ℕ → Fin n_x → ℝ) : clPerfOut sys K δ a 0 = 0 := by simp [clPerfOut]

/-- At $k = 0$, `clResidueOut` vanishes. -/
@[simp, grind =]
lemma clResidueOut_zero (sys : UncertainPlant n_x Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ) (δ : Ω)
    (a : ℕ → Fin n_x → ℝ) : clResidueOut sys K δ a 0 = 0 := by simp [clResidueOut]

/-- Under zero attack $a = 0$, `clPerfOut` vanishes identically. -/
@[simp, grind =]
lemma clPerfOut_zero_attack (sys : UncertainPlant n_x Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (δ : Ω) : clPerfOut sys K δ 0 = 0 := by
  ext k i; simp [clPerfOut, Matrix.controlTrajectory_zero_init_zero_control]

/-- Under zero attack $a = 0$, `clResidueOut` vanishes identically. -/
@[simp, grind =]
lemma clResidueOut_zero_attack (sys : UncertainPlant n_x Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (δ : Ω) : clResidueOut sys K δ 0 = 0 := by
  ext k i; simp [clResidueOut, Matrix.controlTrajectory_zero_init_zero_control]

/-- Under zero initial states $x_p[0] = \hat{x}_p[0] = 0$, `clPerfOut` equals `perfOut`. -/
theorem clPerfOut_eq_perfOut (sys : UncertainPlant n_x Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (δ : Ω) (a : ℕ → Fin n_x → ℝ) (k : ℕ) :
    clPerfOut sys K δ a k = perfOut sys δ K 0 0 a k := by
  have h0 : Sum.elim (0 : Fin n_x → ℝ) ((0 : Fin n_x → ℝ) - 0) = 0 := by ext (i | i) <;> simp
  rw [clPerfOut, ← closedLoop_perfOut_eq, clTraj, h0]

/-- Under zero initial states $x_p[0] = \hat{x}_p[0] = 0$, `clResidueOut` equals `residueOut`. -/
theorem clResidueOut_eq_residueOut (sys : UncertainPlant n_x Ω) (K : Matrix (Fin n_x) (Fin n_x) ℝ)
    (δ : Ω) (a : ℕ → Fin n_x → ℝ) (k : ℕ) :
    clResidueOut sys K δ a k = residueOut sys δ K 0 0 a k := by
  have h0 : Sum.elim (0 : Fin n_x → ℝ) ((0 : Fin n_x → ℝ) - 0) = 0 := by ext (i | i) <;> simp
  rw [clResidueOut, ← closedLoop_residueOut_eq, clTraj, h0]

end CoupledClosedLoop

/-! ### Finite-horizon squared $\ell_2$ energy and primal OOG -/

section PrimalOOG

variable {n_x : ℕ} {Ω : Type*}

/-- Finite-horizon squared $\ell_2$ energy $\|y\|_{\ell_2, [0, N_h]}^2$. -/
def horizonEnergy (N_h : ℕ) (y : ℕ → Fin n_x → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N_h + 1), ∑ i : Fin n_x, (y k i) ^ 2

/-- Definitional formula for `horizonEnergy`. -/
theorem horizonEnergy_def (N_h : ℕ) (y : ℕ → Fin n_x → ℝ) :
    horizonEnergy N_h y = ∑ k ∈ Finset.range (N_h + 1), ∑ i : Fin n_x, (y k i) ^ 2 := rfl

/-- Finite-horizon squared $\ell_2$ energy is nonnegative. -/
theorem horizonEnergy_nonneg (N_h : ℕ) (y : ℕ → Fin n_x → ℝ) : 0 ≤ horizonEnergy N_h y :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Finite-horizon squared $\ell_2$ energy of the zero signal vanishes. -/
@[simp, grind =]
lemma horizonEnergy_zero_fun (N_h : ℕ) : horizonEnergy N_h (0 : ℕ → Fin n_x → ℝ) = 0 := by
  simp [horizonEnergy]

/-- Zero finite-horizon squared $\ell_2$ energy on $[0, N_h]$ iff $y[k] = 0$ for $k \le N_h$. -/
theorem horizonEnergy_eq_zero_iff {N_h : ℕ} {y : ℕ → Fin n_x → ℝ} :
    horizonEnergy N_h y = 0 ↔ ∀ k ≤ N_h, y k = 0 := by
  simp only [horizonEnergy]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have hk' := h k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hk'
    ext i; exact sq_eq_zero_iff.mp (hk' i (Finset.mem_univ i))
  · simp [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- When $y[0] = 0$, `horizonEnergy` over $[0, N_h]$ equals the stacked tail sum over `Fin N_h`. -/
theorem horizonEnergy_eq_tail_of_zero_init {N_h : ℕ} {y : ℕ → Fin n_x → ℝ} (hy0 : y 0 = 0) :
    horizonEnergy N_h y = ∑ t : Fin N_h, ∑ i : Fin n_x, (y (t.val + 1) i) ^ 2 := by
  rw [horizonEnergy_def, Finset.sum_range_succ', hy0]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero]
  exact (Fin.sum_univ_eq_sum_range (fun k ↦ ∑ i : Fin n_x, (y (k + 1) i) ^ 2) N_h).symm

/-- Primal OOG $q(K, \delta)$ over horizon $N_h$ and threshold $\varepsilon_r$ from $x[0] = 0$. -/
noncomputable def oogPrimal (sys : UncertainPlant n_x Ω) (N_h : ℕ) (ε_r : ℝ)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) (δ : Ω) : ℝ :=
  sSup { val : ℝ | ∃ a : ℕ → Fin n_x → ℝ,
    horizonEnergy N_h (clResidueOut sys K δ a) ≤ ε_r ∧
      val = horizonEnergy N_h (clPerfOut sys K δ a) }

/-- Definitional formula for `oogPrimal`. -/
theorem oogPrimal_def (sys : UncertainPlant n_x Ω) (N_h : ℕ) (ε_r : ℝ)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) (δ : Ω) :
    oogPrimal sys N_h ε_r K δ = sSup { val : ℝ | ∃ a : ℕ → Fin n_x → ℝ,
      horizonEnergy N_h (clResidueOut sys K δ a) ≤ ε_r ∧
        val = horizonEnergy N_h (clPerfOut sys K δ a) } := rfl

/-- Deterministic primal OOG $q(K, 0)$ at nominal uncertainty `sys.zeroΩ`. -/
noncomputable def detOOGPrimal (sys : UncertainPlant n_x Ω) (N_h : ℕ) (ε_r : ℝ)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) : ℝ := oogPrimal sys N_h ε_r K sys.zeroΩ

/-- Definitional formula for `detOOGPrimal`. -/
theorem detOOGPrimal_def (sys : UncertainPlant n_x Ω) (N_h : ℕ) (ε_r : ℝ)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) :
    detOOGPrimal sys N_h ε_r K = oogPrimal sys N_h ε_r K sys.zeroΩ := rfl

private def vecNormSq {α : Type*} [Fintype α] (v : α → ℝ) : ℝ := ∑ i : α, (v i) ^ 2

private def matFrobSq {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) : ℝ :=
  ∑ i : α, ∑ j : β, (M i j) ^ 2

private lemma vecNormSq_nonneg {α : Type*} [Fintype α] (v : α → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma matFrobSq_nonneg {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    0 ≤ matFrobSq M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma vecNormSq_add_le {α : Type*} [Fintype α] (u v : α → ℝ) :
    vecNormSq (u + v) ≤ 2 * vecNormSq u + 2 * vecNormSq v := by
  have h : vecNormSq (u + v) ≤ ∑ i : α, (2 * (u i) ^ 2 + 2 * (v i) ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ by change (u i + v i) ^ 2 ≤ _; nlinarith [sq_nonneg (u i - v i)]
  simpa [vecNormSq, Finset.sum_add_distrib, Finset.mul_sum] using h

private lemma vecNormSq_sub_le {α : Type*} [Fintype α] (u v : α → ℝ) :
    vecNormSq (u - v) ≤ 2 * vecNormSq u + 2 * vecNormSq v := by
  simpa [sub_eq_add_neg, vecNormSq] using vecNormSq_add_le u (-v)

private lemma vecNormSq_mulVec_le {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (v : β → ℝ) : vecNormSq (M *ᵥ v) ≤ matFrobSq M * vecNormSq v := by
  calc vecNormSq (M *ᵥ v) = ∑ i : α, (∑ j : β, M i j * v j) ^ 2 := by
        simp [vecNormSq, Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : α, (∑ j : β, (M i j) ^ 2) * vecNormSq v :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) v
    _ = matFrobSq M * vecNormSq v := by rw [← Finset.sum_mul]; rfl

private lemma inv_mulVec_of_isUnit_det {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsUnit M.det) (v : Fin m → ℝ) : M⁻¹ *ᵥ (M *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]

private lemma horizonEnergy_state_bound (sys : UncertainPlant n_x Ω) (hBC : IsInvertibleBC sys)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) (δ : Ω) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ (a : ℕ → Fin n_x → ℝ) (k : ℕ),
      vecNormSq (Matrix.controlTrajectory (clA sys δ K) (clB sys) 0 a k) ≤
        C k * horizonEnergy k (clResidueOut sys K δ a) := by
  let cA := matFrobSq (clA sys δ K); let cB := matFrobSq (clB sys)
  let cBi := matFrobSq sys.B⁻¹; let cCi := matFrobSq sys.C⁻¹
  let M : ℝ := max (2 * cA + 4 * cB * cBi * cA) (4 * cB * cBi * cCi)
  have hM : 0 ≤ M := le_max_of_le_right
    (by positivity [matFrobSq_nonneg (clB sys), matFrobSq_nonneg sys.B⁻¹, matFrobSq_nonneg sys.C⁻¹])
  let C : ℕ → ℝ := Nat.rec 0 (fun _ ck ↦ M * max ck 1)
  have hC : ∀ k, 0 ≤ C k := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k _ => exact mul_nonneg hM (le_trans zero_le_one (le_max_right _ _))
  refine ⟨C, hC, fun a k ↦ ?_⟩
  induction k with
  | zero => simp [vecNormSq, C]
  | succ k ih =>
    set z := Matrix.controlTrajectory (clA sys δ K) (clB sys) 0 a
    have hz : z (k + 1) = (clA sys δ K) *ᵥ z k + (clB sys) *ᵥ a k :=
      Matrix.controlTrajectory_succ _ _ _ _ _
    have hzr : vecNormSq (z (k + 1) ∘ Sum.inr) ≤
        cCi * vecNormSq (clResidueOut sys K δ a (k + 1)) := by
      have hr : clResidueOut sys K δ a (k + 1) = sys.C *ᵥ (z (k + 1) ∘ Sum.inr) := by
        rw [clResidueOut, clCr, Matrix.fromCols_mulVec, Matrix.zero_mulVec, zero_add]
      rw [show z (k + 1) ∘ Sum.inr = sys.C⁻¹ *ᵥ clResidueOut sys K δ a (k + 1) by
        rw [hr, inv_mulVec_of_isUnit_det hBC.2]]
      exact vecNormSq_mulVec_le sys.C⁻¹ _
    have ha : vecNormSq (a k) ≤
        cBi * (2 * vecNormSq (z (k + 1) ∘ Sum.inr) + 2 * (cA * vecNormSq (z k))) := by
      have hBa : sys.B *ᵥ a k = z (k + 1) ∘ Sum.inr - (clA sys δ K *ᵥ z k) ∘ Sum.inr := by
        ext i; have h' := congrFun hz (Sum.inr i)
        simp only [Pi.add_apply, clB, Matrix.fromRows_mulVec, Sum.elim_inr,
          Function.comp_apply, Pi.sub_apply] at h' ⊢; linarith
      rw [show a k = sys.B⁻¹ *ᵥ (z (k + 1) ∘ Sum.inr - (clA sys δ K *ᵥ z k) ∘ Sum.inr) by
        rw [← hBa, inv_mulVec_of_isUnit_det hBC.1]]
      refine (vecNormSq_mulVec_le sys.B⁻¹ _).trans (mul_le_mul_of_nonneg_left ?_
        (matFrobSq_nonneg _))
      have hinr : vecNormSq ((clA sys δ K *ᵥ z k) ∘ Sum.inr) ≤ vecNormSq (clA sys δ K *ᵥ z k) := by
        have hsum : vecNormSq (clA sys δ K *ᵥ z k) =
            vecNormSq ((clA sys δ K *ᵥ z k) ∘ Sum.inl) +
              vecNormSq ((clA sys δ K *ᵥ z k) ∘ Sum.inr) := Fintype.sum_sum_type _
        linarith [vecNormSq_nonneg ((clA sys δ K *ᵥ z k) ∘ Sum.inl)]
      linarith [vecNormSq_sub_le (z (k + 1) ∘ Sum.inr) ((clA sys δ K *ᵥ z k) ∘ Sum.inr),
        vecNormSq_mulVec_le (clA sys δ K) (z k)]
    have hz1 : vecNormSq (z (k + 1)) ≤ 2 * (cA * vecNormSq (z k)) + 2 * (cB * vecNormSq (a k)) := by
      rw [hz]; linarith [vecNormSq_add_le (clA sys δ K *ᵥ z k) (clB sys *ᵥ a k),
        vecNormSq_mulVec_le (clA sys δ K) (z k), vecNormSq_mulVec_le (clB sys) (a k)]
    have hBc : 0 ≤ 2 * cB := by positivity [matFrobSq_nonneg (clB sys)]
    have h4B : 0 ≤ 4 * cB * cBi := by
      positivity [matFrobSq_nonneg (clB sys), matFrobSq_nonneg sys.B⁻¹]
    have hstep : vecNormSq (z (k + 1)) ≤
        M * (vecNormSq (z k) + vecNormSq (clResidueOut sys K δ a (k + 1))) := by
      have hm1 := mul_le_mul_of_nonneg_right (le_max_left (2 * cA + 4 * cB * cBi * cA)
        (4 * cB * cBi * cCi)) (vecNormSq_nonneg (z k))
      have hm2 := mul_le_mul_of_nonneg_right (le_max_right (2 * cA + 4 * cB * cBi * cA)
        (4 * cB * cBi * cCi)) (vecNormSq_nonneg (clResidueOut sys K δ a (k + 1)))
      linarith [mul_le_mul_of_nonneg_left ha hBc, mul_le_mul_of_nonneg_left hzr h4B]
    have hE : horizonEnergy (k + 1) (clResidueOut sys K δ a) =
        horizonEnergy k (clResidueOut sys K δ a) + vecNormSq (clResidueOut sys K δ a (k + 1)) := by
      simp [horizonEnergy, vecNormSq, Finset.sum_range_succ]
    have hinner : vecNormSq (z k) + vecNormSq (clResidueOut sys K δ a (k + 1)) ≤
        max (C k) 1 * horizonEnergy (k + 1) (clResidueOut sys K δ a) := by
      rw [hE]; linarith [mul_le_mul_of_nonneg_right (le_max_left (C k) 1)
        (horizonEnergy_nonneg k (clResidueOut sys K δ a)),
        mul_le_mul_of_nonneg_right (le_max_right (C k) 1)
          (vecNormSq_nonneg (clResidueOut sys K δ a (k + 1)))]
    exact hstep.trans ((mul_le_mul_of_nonneg_left hinner hM).trans_eq (by ring))

/-- Under invertibility of $B$ and $C$, the feasible objective set of `oogPrimal` is bounded
above. -/
theorem oogPrimalSet_bddAbove (sys : UncertainPlant n_x Ω) (hBC : IsInvertibleBC sys) (N_h : ℕ)
    (ε_r : ℝ) (K : Matrix (Fin n_x) (Fin n_x) ℝ) (δ : Ω) :
    BddAbove { val : ℝ | ∃ a : ℕ → Fin n_x → ℝ,
      horizonEnergy N_h (clResidueOut sys K δ a) ≤ ε_r ∧
        val = horizonEnergy N_h (clPerfOut sys K δ a) } := by
  obtain ⟨C, hC_nn, hbound⟩ := horizonEnergy_state_bound sys hBC K δ
  refine ⟨(∑ k ∈ Finset.range (N_h + 1), matFrobSq (clCp sys) * C k) * ε_r, ?_⟩
  rintro val ⟨a, ha_res, rfl⟩
  have hsum : horizonEnergy N_h (clPerfOut sys K δ a) ≤
      (∑ k ∈ Finset.range (N_h + 1), matFrobSq (clCp sys) * C k) *
        horizonEnergy N_h (clResidueOut sys K δ a) := by
    rw [horizonEnergy_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : k ≤ N_h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 := vecNormSq_mulVec_le (clCp sys)
      (Matrix.controlTrajectory (clA sys δ K) (clB sys) 0 a k)
    have h3 : horizonEnergy k (clResidueOut sys K δ a) ≤
        horizonEnergy N_h (clResidueOut sys K δ a) := by
      simp only [horizonEnergy]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hk_le))
        fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hCp := matFrobSq_nonneg (clCp sys)
    calc ∑ i : Fin n_x, (clPerfOut sys K δ a k i) ^ 2
        ≤ matFrobSq (clCp sys) * (C k * horizonEnergy k (clResidueOut sys K δ a)) :=
          h1.trans (mul_le_mul_of_nonneg_left (hbound a k) hCp)
      _ ≤ matFrobSq (clCp sys) * (C k * horizonEnergy N_h (clResidueOut sys K δ a)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (hC_nn k)) hCp
      _ = matFrobSq (clCp sys) * C k * horizonEnergy N_h (clResidueOut sys K δ a) := by ring
  exact hsum.trans (mul_le_mul_of_nonneg_left ha_res
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (matFrobSq_nonneg _) (hC_nn k)))

/-- For $\varepsilon_r \ge 0$, `oogPrimal` is nonnegative. -/
theorem oogPrimal_nonneg (sys : UncertainPlant n_x Ω) (N_h : ℕ) {ε_r : ℝ} (hε : 0 ≤ ε_r)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) (δ : Ω) : 0 ≤ oogPrimal sys N_h ε_r K δ := by
  rw [oogPrimal_def]
  by_cases hBdd : BddAbove { val : ℝ | ∃ a : ℕ → Fin n_x → ℝ,
      horizonEnergy N_h (clResidueOut sys K δ a) ≤ ε_r ∧
        val = horizonEnergy N_h (clPerfOut sys K δ a) }
  · exact le_csSup hBdd ⟨0, by simpa using hε, by simp⟩
  · rw [Real.sSup_of_not_bddAbove hBdd]

/-- The primal OOG `oogPrimal` is monotonically nondecreasing in $\varepsilon_r$, provided the
upper feasible objective set is bounded above. -/
theorem oogPrimal_mono_threshold (sys : UncertainPlant n_x Ω) (N_h : ℕ) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) (K : Matrix (Fin n_x) (Fin n_x) ℝ) (δ : Ω)
    (hBdd : BddAbove { val : ℝ | ∃ a : ℕ → Fin n_x → ℝ,
      horizonEnergy N_h (clResidueOut sys K δ a) ≤ ε₂ ∧
        val = horizonEnergy N_h (clPerfOut sys K δ a) }) :
    oogPrimal sys N_h ε₁ K δ ≤ oogPrimal sys N_h ε₂ K δ := by
  rw [oogPrimal_def, oogPrimal_def]
  set S₁ := { val : ℝ | ∃ a : ℕ → Fin n_x → ℝ,
    horizonEnergy N_h (clResidueOut sys K δ a) ≤ ε₁ ∧
      val = horizonEnergy N_h (clPerfOut sys K δ a) }
  set S₂ := { val : ℝ | ∃ a : ℕ → Fin n_x → ℝ,
    horizonEnergy N_h (clResidueOut sys K δ a) ≤ ε₂ ∧
      val = horizonEnergy N_h (clPerfOut sys K δ a) }
  by_cases hne₁ : S₁.Nonempty
  · exact csSup_le_csSup hBdd hne₁ fun val ⟨a, ha, hval⟩ ↦ ⟨a, ha.trans hε, hval⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne₁, Real.sSup_empty]
    by_cases hne₂ : S₂.Nonempty
    · obtain ⟨v, a, ha, rfl⟩ := hne₂
      exact (horizonEnergy_nonneg N_h _).trans (le_csSup hBdd ⟨a, ha, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne₂, Real.sSup_empty]

/-- Threshold monotonicity of `oogPrimal` under invertibility of $B$ and $C$. -/
theorem oogPrimal_mono_threshold_of_invertibleBC (sys : UncertainPlant n_x Ω)
    (hBC : IsInvertibleBC sys) (N_h : ℕ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (K : Matrix (Fin n_x) (Fin n_x) ℝ) (δ : Ω) :
    oogPrimal sys N_h ε₁ K δ ≤ oogPrimal sys N_h ε₂ K δ :=
  oogPrimal_mono_threshold sys N_h hε K δ (oogPrimalSet_bddAbove sys hBC N_h ε₂ K δ)

/-- Under invertibility of $B$ and $C$, vanishing closed-loop residue output over $[0, N_h]$
forces $a[k] = 0$ for all $k < N_h$. -/
theorem attack_eq_zero_of_clResidueOut_eq_zero (sys : UncertainPlant n_x Ω)
    (hBC : IsInvertibleBC sys) (N_h : ℕ) (K : Matrix (Fin n_x) (Fin n_x) ℝ) (δ : Ω)
    (a : ℕ → Fin n_x → ℝ) (hres : ∀ m ≤ N_h, clResidueOut sys K δ a m = 0) :
    ∀ k < N_h, a k = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hzk : Matrix.controlTrajectory (clA sys δ K) (clB sys) 0 a k = 0 := by
      rw [Matrix.controlTrajectory_congr (v := 0) (fun j hj ↦ ih j hj (lt_trans hj hk))]
      exact Matrix.controlTrajectory_zero_init_zero_control _ _ _
    have hCB : sys.C *ᵥ (sys.B *ᵥ a k) = 0 := by
      have hm := hres (k + 1) (Nat.succ_le_of_lt hk)
      rwa [clResidueOut, Matrix.controlTrajectory_succ, hzk, Matrix.mulVec_zero, zero_add,
        clCr, clB, Matrix.fromRows_mulVec, Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec,
        zero_add] at hm
    have hBa : sys.B *ᵥ a k = 0 := by
      have h1 := congrArg (sys.C⁻¹ *ᵥ ·) hCB
      rwa [inv_mulVec_of_isUnit_det hBC.2, Matrix.mulVec_zero] at h1
    have h2 := congrArg (sys.B⁻¹ *ᵥ ·) hBa
    rwa [inv_mulVec_of_isUnit_det hBC.1, Matrix.mulVec_zero] at h2

/-- At $\varepsilon_r = 0$, invertibility of $B$ and $C$ forces `oogPrimal sys N_h 0 K δ = 0`. -/
theorem oogPrimal_zero_threshold (sys : UncertainPlant n_x Ω) (hBC : IsInvertibleBC sys)
    (N_h : ℕ) (K : Matrix (Fin n_x) (Fin n_x) ℝ) (δ : Ω) :
    oogPrimal sys N_h 0 K δ = 0 := by
  rw [oogPrimal_def]
  have hset : { val : ℝ | ∃ a : ℕ → Fin n_x → ℝ,
      horizonEnergy N_h (clResidueOut sys K δ a) ≤ 0 ∧
        val = horizonEnergy N_h (clPerfOut sys K δ a) } = {0} := by
    ext val
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha_le, rfl⟩
      have hres := horizonEnergy_eq_zero_iff.mp (le_antisymm ha_le (horizonEnergy_nonneg N_h _))
      have ha_eq := attack_eq_zero_of_clResidueOut_eq_zero sys hBC N_h K δ a hres
      rw [Set.mem_singleton_iff, horizonEnergy_eq_zero_iff]
      intro m hm
      have hzm : Matrix.controlTrajectory (clA sys δ K) (clB sys) 0 a m = 0 := by
        rw [Matrix.controlTrajectory_congr (v := 0) (fun j hj ↦ ha_eq j (lt_of_lt_of_le hj hm))]
        exact Matrix.controlTrajectory_zero_init_zero_control _ _ _
      rw [clPerfOut, hzm, Matrix.mulVec_zero]
    · rintro rfl; exact ⟨0, by simp, by simp⟩
  rw [hset, csSup_singleton]

end PrimalOOG

end Papers.arxiv_2203_00055
