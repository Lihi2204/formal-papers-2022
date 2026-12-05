module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Derr, Chris H. Rycroft, "A
   projection method for porous media flow", arXiv:2206.14379 (v1),
   https://arxiv.org/abs/2206.14379. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Papers.arxiv_2206_14379.BilinearProjection
public import Papers.arxiv_2206_14379.EnoAdvection
public import Papers.arxiv_2206_14379.StaggeredGrid

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-Stepping Scheme and Chorin Velocity Projection

This module formalizes the two-stage Heun time-integration scheme, intermediate velocity
predictors, Chorin velocity projection, elliptic pressure-increment equation, and reference-map
advection update from Sections 3.3 and 3.5 (Eqs. 29–36 and Eq. 42) of Nicholas J. Derr and
Chris H. Rycroft, *"A projection method for porous media flow"* (`arXiv:2206.14379v1`), proven
under standard Lean axioms.

## Main declarations

- `forwardEulerStep`, `heunStep`: first-order forward Euler predictor stage (Eq. 29) and
  second-order explicit Heun Runge–Kutta update (Eq. 30), with exactness on quadratic-in-time
  trajectories (`heunStep_quadratic_exact`) and quadratic local error of the predictor
  (`forwardEulerStep_quadratic_error`).
- `phiPredictor2D`, `phiHeunStep2D`: predictor–corrector Heun update for the cell-centered solid
  volume fraction (Eq. 31), with discrete periodic solid mass conservation
  (`sum_phiPredictor2D_eq`, `sum_phiHeunStep2D_eq`).
- `refMapPredictor2D`, `refMapHeunStep2D`: Heun–ENO2 update for the Eulerian inverse reference map
  `X` (Eq. 42), with exact preservation under zero solid velocity (`refMapHeunStep2D_vel_zero`)
  and exact advection of affine reference maps by constant velocity fields on interior cells
  (`refMapHeunStep2D_affine_exact`).
- `dragForce2D`, `carmanKozenyDragCoeff`, `solidIntermediateVel2D`, `fluidIntermediateVel2D`:
  interphase drag force and intermediate velocity updates combining Heun elastic/drag terms,
  lagged pore-pressure gradients, and Crank–Nicolson viscous stress divergence (Eqs. 32–33).
- `intermediateMeanVel`, `specificVolume`, `materialSpecificVolume`, `projectSolidVel`,
  `projectFluidVel`, `updateMidpointPressure`: volume-averaged intermediate velocity (Eq. 34),
  phase and mixture specific volumes, Chorin velocity projection (Eq. 35), and midpoint pressure
  update.
- `meanVel_project_eq`, `contDivergence_meanVel_project_eq_zero_iff`: algebraic and continuous
  differential Chorin projection theorems deriving the elliptic pressure-increment PDE
  `∇ · [Δt ν̄(φ) ∇q^n] = ∇ · V̄*` (Eq. 36).
- `velCorrection_norm_le`, `heunSubstitutionError_norm_le`: `O(Δt^2)` velocity correction scaling
  and `O(Δt^3)` local Heun substitution error bound preserving second-order temporal accuracy.
- `q1ProjectionEnergy_nonneg`: nonnegativity `qᵀ b = qᵀ M q ≥ 0` of the discrete `Q1` projection
  energy when `M q = b`.

## Source correspondence

- Section 3.3 (`main_arxiv.tex:371-376`), Eqs. (29)–(30): `forwardEulerStep`, `heunStep`.
- Section 3.3 (`main_arxiv.tex:380`), Eq. (31): `phiPredictor2D`, `phiHeunStep2D`.
- Section 3.3 (`main_arxiv.tex:382-389`), Eqs. (32)–(33): `dragForce2D`,
  `solidIntermediateVel2D`, `fluidIntermediateVel2D`.
- Section 3.3 (`main_arxiv.tex:392-410`), Eqs. (34)–(36): `intermediateMeanVel`,
  `specificVolume`, `materialSpecificVolume`, `projectSolidVel`, `projectFluidVel`,
  `updateMidpointPressure`, `meanVel_project_eq`, `contDivergence_meanVel_project_eq_zero_iff`,
  `heunSubstitutionError_norm_le`.
- Section 3.5 (`main_arxiv.tex:469`), Eq. (42): `refMapPredictor2D`, `refMapHeunStep2D`.
-/

@[expose] public section

namespace Papers.arxiv_2206_14379

noncomputable section

/-! ### 1. Heun's Two-Stage Explicit Runge–Kutta Scheme (Eqs. 29–30) -/

/-- Forward Euler predictor stage `ψ^{\overline{n+1}} = ψ^n + Δt · g(ψ^n, t_n)` (Eq. 29). -/
def forwardEulerStep {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : V → ℝ → V) (ψn : V) (tn dt : ℝ) : V :=
  ψn + dt • g ψn tn

/-- Heun's two-stage explicit RK2 update
`ψ^{n+1} = ψ^n + (Δt / 2) · [g(ψ^n, t_n) + g(ψ^{\overline{n+1}}, t_{n+1})]` (Eq. 30),
with `t_{n+1} = t_n + Δt`. -/
def heunStep {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : V → ℝ → V) (ψn : V) (tn dt : ℝ) : V :=
  let ψPred := forwardEulerStep g ψn tn dt
  ψn + (dt / 2) • (g ψn tn + g ψPred (tn + dt))

@[simp]
theorem forwardEulerStep_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : V → ℝ → V) (ψn : V) (tn dt : ℝ) :
    forwardEulerStep g ψn tn dt = ψn + dt • g ψn tn := rfl

@[simp]
theorem heunStep_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : V → ℝ → V) (ψn : V) (tn dt : ℝ) :
    heunStep g ψn tn dt =
      ψn + (dt / 2) • (g ψn tn + g (forwardEulerStep g ψn tn dt) (tn + dt)) := rfl

/-- Evaluation of `heunStep` at discrete time level `t_n = n Δt` uses `t_{n+1} = (n + 1) Δt`. -/
theorem heunStep_stepTime {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : V → ℝ → V) (ψn : V) (dt : ℝ) (n : ℕ) :
    heunStep g ψn (stepTime dt n) dt =
      ψn + (dt / 2) • (g ψn (stepTime dt n) +
        g (forwardEulerStep g ψn (stepTime dt n) dt) (stepTime dt (n + 1))) := by
  rw [heunStep_def, stepTime_succ]

/-- Any equilibrium state where `g ψn tn = 0` and `g ψn (tn + dt) = 0` is preserved identically
by both `forwardEulerStep` and `heunStep`. -/
theorem heunStep_eq_self_of_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : V → ℝ → V} {ψn : V} {tn dt : ℝ}
    (h0 : g ψn tn = 0) (h1 : g ψn (tn + dt) = 0) :
    forwardEulerStep g ψn tn dt = ψn ∧ heunStep g ψn tn dt = ψn := by
  have hPred : forwardEulerStep g ψn tn dt = ψn := by
    simp [forwardEulerStep, h0]
  refine ⟨hPred, ?_⟩
  simp [heunStep, h0, h1]

/-- **Forward Euler truncation error on quadratic trajectories**:
for `ψ(t) = c_0 + c_1 t + c_2 t^2` with `dψ/dt = g(ψ, t) = c_1 + 2 c_2 t`, the forward Euler
predictor error `ψ^{\overline{n+1}} - ψ(t_n + Δt)` equals `-c_2 Δt^2`. -/
theorem forwardEulerStep_quadratic_error (c0 c1 c2 tn dt : ℝ) :
    let ψ : ℝ → ℝ := fun t => c0 + c1 * t + c2 * t ^ 2
    let g : ℝ → ℝ → ℝ := fun _ t => c1 + 2 * c2 * t
    forwardEulerStep g (ψ tn) tn dt - ψ (tn + dt) = -c2 * dt ^ 2 := by
  dsimp only [forwardEulerStep, smul_eq_mul]
  ring

/-- **Second-order temporal exactness of `heunStep` (Eqs. 29–30)**:
on any quadratic trajectory `ψ(t) = c_0 + c_1 t + c_2 t^2` with `dψ/dt = g(ψ, t) = c_1 + 2 c_2 t`,
Heun's method integrates from `t_n` to `t_n + Δt` with zero error. -/
theorem heunStep_quadratic_exact (c0 c1 c2 tn dt : ℝ) :
    let ψ : ℝ → ℝ := fun t => c0 + c1 * t + c2 * t ^ 2
    let g : ℝ → ℝ → ℝ := fun _ t => c1 + 2 * c2 * t
    heunStep g (ψ tn) tn dt = ψ (tn + dt) := by
  dsimp only [heunStep, forwardEulerStep, smul_eq_mul]
  ring

/-- Vector-valued version of `heunStep_quadratic_exact` over any real vector space `V`. -/
theorem heunStep_quadratic_exact_vec {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c0 c1 c2 : V) (tn dt : ℝ) :
    let ψ : ℝ → V := fun t => c0 + t • c1 + (t ^ 2) • c2
    let g : V → ℝ → V := fun _ t => c1 + (2 * t) • c2
    heunStep g (ψ tn) tn dt = ψ (tn + dt) := by
  dsimp only [heunStep, forwardEulerStep]
  module

/-! ### 2. Solid Volume-Fraction Heun Update and Discrete Mass Conservation (Eq. 31) -/

/-- Forward Euler predictor for the solid volume fraction (Eqs. 29, 31):
`φ^{\overline{n+1}}_{i,j} = φ^n_{i,j} - Δt (∇ · (φ^n v_s^n))_{i,j}`. -/
def phiPredictor2D (g : StaggeredRectGrid2D)
    (φn : Fin g.m → Fin g.n → ℝ) (vsn : Fin g.m → Fin g.n → ℝ × ℝ)
    (dt : ℝ) (i : Fin g.m) (j : Fin g.n) : ℝ :=
  φn i j - dt * g.cellSolidFluxDiv2D φn vsn i j

/-- Heun's second-order update for the solid volume fraction (Eq. 31):
`φ^{n+1}_{i,j} = φ^n_{i,j} - (Δt / 2) [(∇ · (φ^n v_s^n))_{i,j} +
(∇ · (φ^{\overline{n+1}} v_s^{\overline{n+1}}))_{i,j}]`. -/
def phiHeunStep2D (g : StaggeredRectGrid2D)
    (φn : Fin g.m → Fin g.n → ℝ) (vsn vsPred : Fin g.m → Fin g.n → ℝ × ℝ)
    (dt : ℝ) (i : Fin g.m) (j : Fin g.n) : ℝ :=
  let φPred := phiPredictor2D g φn vsn dt
  φn i j - (dt / 2) * (g.cellSolidFluxDiv2D φn vsn i j + g.cellSolidFluxDiv2D φPred vsPred i j)

@[simp]
theorem phiPredictor2D_def (g : StaggeredRectGrid2D)
    (φn : Fin g.m → Fin g.n → ℝ) (vsn : Fin g.m → Fin g.n → ℝ × ℝ)
    (dt : ℝ) (i : Fin g.m) (j : Fin g.n) :
    phiPredictor2D g φn vsn dt i j = φn i j - dt * g.cellSolidFluxDiv2D φn vsn i j := rfl

@[simp]
theorem phiHeunStep2D_def (g : StaggeredRectGrid2D)
    (φn : Fin g.m → Fin g.n → ℝ) (vsn vsPred : Fin g.m → Fin g.n → ℝ × ℝ)
    (dt : ℝ) (i : Fin g.m) (j : Fin g.n) :
    phiHeunStep2D g φn vsn vsPred dt i j =
      φn i j - (dt / 2) *
        (g.cellSolidFluxDiv2D φn vsn i j +
          g.cellSolidFluxDiv2D (phiPredictor2D g φn vsn dt) vsPred i j) := rfl

/-- Divided-difference form of Eq. (31) for nonzero time step `Δt ≠ 0`. -/
theorem phiHeunStep2D_sub_div_dt (g : StaggeredRectGrid2D)
    (φn : Fin g.m → Fin g.n → ℝ) (vsn vsPred : Fin g.m → Fin g.n → ℝ × ℝ)
    {dt : ℝ} (hdt : dt ≠ 0) (i : Fin g.m) (j : Fin g.n) :
    (phiHeunStep2D g φn vsn vsPred dt i j - φn i j) / dt =
      -(1 / 2) *
        (g.cellSolidFluxDiv2D φn vsn i j +
          g.cellSolidFluxDiv2D (phiPredictor2D g φn vsn dt) vsPred i j) := by
  simp only [phiHeunStep2D_def]
  field_simp
  ring

/-- `phiHeunStep2D` is an instance of `heunStep` applied to the negative solid flux divergence
operator `φ ↦ -(∇ · (φ v_s))`. -/
theorem phiHeunStep2D_eq_heunStep (g : StaggeredRectGrid2D)
    (φn : Fin g.m → Fin g.n → ℝ) (vs : ℝ → Fin g.m → Fin g.n → ℝ × ℝ) (tn dt : ℝ) :
    phiHeunStep2D g φn (vs tn) (vs (tn + dt)) dt =
      heunStep (fun φ t i j => -g.cellSolidFluxDiv2D φ (vs t) i j) φn tn dt := by
  ext i j
  simp only [phiHeunStep2D_def, heunStep_def, forwardEulerStep_def,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hPred : (φn + dt • fun a b => -g.cellSolidFluxDiv2D φn (vs tn) a b) =
      phiPredictor2D g φn (vs tn) dt := by
    ext a b
    simp only [phiPredictor2D_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hPred]
  ring

/-- **Discrete solid mass conservation for the forward Euler predictor**:
on any periodic `StaggeredRectGrid2D`, `∑_{i,j} φ^{\overline{n+1}}_{i,j} = ∑_{i,j} φ^n_{i,j}`. -/
theorem sum_phiPredictor2D_eq (g : StaggeredRectGrid2D)
    (φn : Fin g.m → Fin g.n → ℝ) (vsn : Fin g.m → Fin g.n → ℝ × ℝ) (dt : ℝ) :
    ∑ i : Fin g.m, ∑ j : Fin g.n, phiPredictor2D g φn vsn dt i j =
      ∑ i : Fin g.m, ∑ j : Fin g.n, φn i j := by
  simp only [phiPredictor2D_def, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_cellSolidFluxDiv2D_eq_zero, mul_zero, sub_zero]

/-- **Discrete solid mass conservation for the Heun update (Eq. 31)**:
on any periodic `StaggeredRectGrid2D`, `∑_{i,j} φ^{n+1}_{i,j} = ∑_{i,j} φ^n_{i,j}`. -/
theorem sum_phiHeunStep2D_eq (g : StaggeredRectGrid2D)
    (φn : Fin g.m → Fin g.n → ℝ) (vsn vsPred : Fin g.m → Fin g.n → ℝ × ℝ) (dt : ℝ) :
    ∑ i : Fin g.m, ∑ j : Fin g.n, phiHeunStep2D g φn vsn vsPred dt i j =
      ∑ i : Fin g.m, ∑ j : Fin g.n, φn i j := by
  simp only [phiHeunStep2D_def, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_cellSolidFluxDiv2D_eq_zero, add_zero, mul_zero, sub_zero]

/-! ### 3. Reference Map Heun–ENO2 Update (Eq. 42) -/

/-- Forward Euler ENO2 predictor for the Eulerian inverse reference map (Eqs. 29, 42):
`X^{\overline{n+1}}_{i,j} = X^n_{i,j} - Δt (v_s^n · ∇ X^n)_{i,j}`. -/
noncomputable def refMapPredictor2D {m n : ℕ}
    (vsn : Fin m × Fin n → EuclideanSpace ℝ (Fin 2))
    (Xn : Fin m × Fin n → EuclideanSpace ℝ (Fin 2))
    (dx dy dt : ℝ) (ij : Fin m × Fin n) : EuclideanSpace ℝ (Fin 2) :=
  Xn ij - dt • eno2AdvectVec2D vsn Xn dx dy ij

/-- Heun–ENO2 second-order update for the Eulerian inverse reference map (Eq. 42):
`X^{n+1}_{i,j} = X^n_{i,j} - (Δt / 2) [(v_s^n · ∇ X^n)_{i,j} +
(v_s^{\overline{n+1}} · ∇ X^{\overline{n+1}})_{i,j}]`. -/
noncomputable def refMapHeunStep2D {m n : ℕ}
    (vsn vsPred : Fin m × Fin n → EuclideanSpace ℝ (Fin 2))
    (Xn : Fin m × Fin n → EuclideanSpace ℝ (Fin 2))
    (dx dy dt : ℝ) (ij : Fin m × Fin n) : EuclideanSpace ℝ (Fin 2) :=
  let XPred := refMapPredictor2D vsn Xn dx dy dt
  Xn ij - (dt / 2) • (eno2AdvectVec2D vsn Xn dx dy ij + eno2AdvectVec2D vsPred XPred dx dy ij)

@[simp]
theorem refMapPredictor2D_def {m n : ℕ}
    (vsn : Fin m × Fin n → EuclideanSpace ℝ (Fin 2))
    (Xn : Fin m × Fin n → EuclideanSpace ℝ (Fin 2))
    (dx dy dt : ℝ) (ij : Fin m × Fin n) :
    refMapPredictor2D vsn Xn dx dy dt ij = Xn ij - dt • eno2AdvectVec2D vsn Xn dx dy ij := rfl

@[simp]
theorem refMapHeunStep2D_def {m n : ℕ}
    (vsn vsPred : Fin m × Fin n → EuclideanSpace ℝ (Fin 2))
    (Xn : Fin m × Fin n → EuclideanSpace ℝ (Fin 2))
    (dx dy dt : ℝ) (ij : Fin m × Fin n) :
    refMapHeunStep2D vsn vsPred Xn dx dy dt ij =
      Xn ij - (dt / 2) •
        (eno2AdvectVec2D vsn Xn dx dy ij +
          eno2AdvectVec2D vsPred (refMapPredictor2D vsn Xn dx dy dt) dx dy ij) := rfl

/-- `eno2AdvectVec2D` vanishes identically when the advection velocity field is zero. -/
theorem eno2AdvectVec2D_vel_zero {m n : ℕ}
    (X : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (dx dy : ℝ) (ij : Fin m × Fin n) :
    eno2AdvectVec2D 0 X dx dy ij = 0 := by
  ext c
  rw [eno2AdvectVec2D_apply]
  change ((0 : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) ij) 0 * _ +
    ((0 : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) ij) 1 * _ = 0
  simp

/-- **Exact preservation under zero solid velocity**: when `v_s^n = 0` and
`v_s^{\overline{n+1}} = 0`, `refMapHeunStep2D` preserves any reference map `X^n` (in particular
any constant or steady affine reference map) identically on all cells. -/
theorem refMapHeunStep2D_vel_zero {m n : ℕ}
    (Xn : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (dx dy dt : ℝ) :
    refMapHeunStep2D 0 0 Xn dx dy dt = Xn := by
  ext ij c
  have hPred : refMapPredictor2D 0 Xn dx dy dt = Xn := by
    ext p q
    simp [refMapPredictor2D_def, eno2AdvectVec2D_vel_zero]
  simp [refMapHeunStep2D_def, hPred, eno2AdvectVec2D_vel_zero]

/-- **Exact preservation of spatially constant reference maps**: for arbitrary solid velocities,
a spatially uniform reference map `X^n ≡ X_0` is invariant under `refMapHeunStep2D`. -/
theorem refMapHeunStep2D_const {m n : ℕ}
    (vsn vsPred : Fin m × Fin n → EuclideanSpace ℝ (Fin 2))
    (X0 : EuclideanSpace ℝ (Fin 2)) (dx dy dt : ℝ) :
    refMapHeunStep2D vsn vsPred (fun _ => X0) dx dy dt = fun _ => X0 := by
  have hAdvConst : ∀ v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2),
      eno2AdvectVec2D v (fun _ => X0) dx dy = 0 := by
    intro v
    ext p c
    simp [eno2AdvectVec2D_apply, eno2AdvectScalar2D_const]
  have hPred : refMapPredictor2D vsn (fun _ => X0) dx dy dt = fun _ => X0 := by
    ext p c
    simp [refMapPredictor2D_def, hAdvConst]
  ext p c
  simp [refMapHeunStep2D_def, hPred, hAdvConst]

private noncomputable def affineVecField2D {m n : ℕ}
    (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (x0 y0 dx dy : ℝ)
    (p : Fin m × Fin n) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun c : Fin 2 =>
    b c + A c 0 * (x0 + (p.1.val : ℝ) * dx) + A c 1 * (y0 + (p.2.val : ℝ) * dy)

private theorem eno2AdvectVec2D_affine {m n : ℕ}
    (u : EuclideanSpace ℝ (Fin 2)) (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
    (x0 y0 : ℝ) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (ij : Fin m × Fin n)
    (hiLo : 2 ≤ ij.1.val) (hiHi : ij.1.val + 2 < m)
    (hjLo : 2 ≤ ij.2.val) (hjHi : ij.2.val + 2 < n) :
    eno2AdvectVec2D (fun _ => u) (affineVecField2D A b x0 y0 dx dy) dx dy ij =
      WithLp.toLp 2 fun c : Fin 2 => u 0 * A c 0 + u 1 * A c 1 := by
  have hq := eno2AdvectVec2D_quadratic (fun _ : Fin m × Fin n => u)
    b (fun c => A c 0) (fun c => A c 1) 0 0 0 x0 y0 hdx hdy ij hiLo hiHi hjLo hjHi
  ext c
  have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w c) hq
  simpa [affineVecField2D] using hc

private lemma periodicIndex_val_eq {m : ℕ} (i : Fin m) (k : ℤ)
    (hlo : 0 ≤ (i.val : ℤ) + k) (hhi : (i.val : ℤ) + k < m) :
    ((periodicIndex i k).val : ℤ) = (i.val : ℤ) + k := by
  have hReal : ((periodicIndex i k).val : ℝ) = (i.val : ℝ) + (k : ℝ) :=
    periodicIndex_cast_val i k hlo hhi
  exact_mod_cast hReal

/-- **Exact interior advection of affine reference maps by a constant solid velocity**:
if `X^n(x) = A x + b` at cell centers `(x_0 + i Δx, y_0 + j Δy)` and
`v_s^n = v_s^{\overline{n+1}} ≡ u`, then on every interior cell `(i, j)` with `4 ≤ i < m - 4` and
`4 ≤ j < n - 4`, `refMapHeunStep2D` computes the exact characteristic advection
`A (x_{i,j} - Δt u) + b`. -/
theorem refMapHeunStep2D_affine_exact {m n : ℕ}
    (u : EuclideanSpace ℝ (Fin 2)) (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
    (x0 y0 : ℝ) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (dt : ℝ)
    (ij : Fin m × Fin n)
    (hiLo : 4 ≤ ij.1.val) (hiHi : ij.1.val + 4 < m)
    (hjLo : 4 ≤ ij.2.val) (hjHi : ij.2.val + 4 < n) :
    let Xn : Fin m × Fin n → EuclideanSpace ℝ (Fin 2) := fun p =>
      WithLp.toLp 2 fun c : Fin 2 =>
        b c + A c 0 * (x0 + (p.1.val : ℝ) * dx) + A c 1 * (y0 + (p.2.val : ℝ) * dy)
    let xi := x0 + (ij.1.val : ℝ) * dx
    let yj := y0 + (ij.2.val : ℝ) * dy
    refMapHeunStep2D (fun _ => u) (fun _ => u) Xn dx dy dt ij =
      WithLp.toLp 2 fun c : Fin 2 =>
        b c + A c 0 * (xi - dt * u 0) + A c 1 * (yj - dt * u 1) := by
  dsimp only
  have hAdv1 : eno2AdvectVec2D (fun _ => u) (affineVecField2D A b x0 y0 dx dy) dx dy ij =
      WithLp.toLp 2 fun c : Fin 2 => u 0 * A c 0 + u 1 * A c 1 :=
    eno2AdvectVec2D_affine u A b x0 y0 hdx hdy ij
      (by omega) (by omega) (by omega) (by omega)
  let bPred : Fin 2 → ℝ := fun c => b c - dt * (u 0 * A c 0 + u 1 * A c 1)
  have hPredStencil : ∀ (ki kj : ℤ), -2 ≤ ki → ki ≤ 2 → -2 ≤ kj → kj ≤ 2 →
      refMapPredictor2D (fun _ => u) (affineVecField2D A b x0 y0 dx dy) dx dy dt
        (periodicIndex ij.1 ki, periodicIndex ij.2 kj) =
      affineVecField2D A bPred x0 y0 dx dy
        (periodicIndex ij.1 ki, periodicIndex ij.2 kj) := by
    intro ki kj hkiLo hkiHi hkjLo hkjHi
    have hiZ := periodicIndex_val_eq ij.1 ki (by omega) (by omega)
    have hjZ := periodicIndex_val_eq ij.2 kj (by omega) (by omega)
    have hAdvP :
        eno2AdvectVec2D (fun _ => u) (affineVecField2D A b x0 y0 dx dy) dx dy
          (periodicIndex ij.1 ki, periodicIndex ij.2 kj) =
        WithLp.toLp 2 fun c : Fin 2 => u 0 * A c 0 + u 1 * A c 1 := by
      refine eno2AdvectVec2D_affine u A b x0 y0 hdx hdy
        (periodicIndex ij.1 ki, periodicIndex ij.2 kj) ?_ ?_ ?_ ?_ <;>
        dsimp only <;> omega
    ext c
    simp only [refMapPredictor2D_def, hAdvP, affineVecField2D, bPred, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
    ring
  have hAdv2 : eno2AdvectVec2D (fun _ => u)
      (refMapPredictor2D (fun _ => u) (affineVecField2D A b x0 y0 dx dy) dx dy dt) dx dy ij =
      WithLp.toLp 2 fun c : Fin 2 => u 0 * A c 0 + u 1 * A c 1 := by
    have hEqStencil :
        eno2AdvectVec2D (fun _ => u)
          (refMapPredictor2D (fun _ => u) (affineVecField2D A b x0 y0 dx dy) dx dy dt) dx dy ij =
        eno2AdvectVec2D (fun _ => u) (affineVecField2D A bPred x0 y0 dx dy) dx dy ij := by
      ext c
      have hComp : ∀ (ki kj : ℤ), -2 ≤ ki → ki ≤ 2 → -2 ≤ kj → kj ≤ 2 →
          refMapPredictor2D (fun _ => u) (affineVecField2D A b x0 y0 dx dy) dx dy dt
            (periodicIndex ij.1 ki, periodicIndex ij.2 kj) c =
          affineVecField2D A bPred x0 y0 dx dy
            (periodicIndex ij.1 ki, periodicIndex ij.2 kj) c := fun ki kj a1 a2 a3 a4 =>
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w c) (hPredStencil ki kj a1 a2 a3 a4)
      have h0 := hComp 0 0 (by omega) (by omega) (by omega) (by omega)
      have hx : ∀ ki : ℤ, -2 ≤ ki → ki ≤ 2 →
          refMapPredictor2D (fun _ => u) (affineVecField2D A b x0 y0 dx dy) dx dy dt
            (periodicIndex ij.1 ki, ij.2) c =
          affineVecField2D A bPred x0 y0 dx dy (periodicIndex ij.1 ki, ij.2) c := by
        intro ki a1 a2
        simpa [periodicIndex_zero] using hComp ki 0 a1 a2 (by omega) (by omega)
      have hy : ∀ kj : ℤ, -2 ≤ kj → kj ≤ 2 →
          refMapPredictor2D (fun _ => u) (affineVecField2D A b x0 y0 dx dy) dx dy dt
            (ij.1, periodicIndex ij.2 kj) c =
          affineVecField2D A bPred x0 y0 dx dy (ij.1, periodicIndex ij.2 kj) c := by
        intro kj a3 a4
        simpa [periodicIndex_zero] using hComp 0 kj (by omega) (by omega) a3 a4
      simp only [periodicIndex_zero] at h0
      rw [eno2AdvectVec2D_apply, eno2AdvectVec2D_apply]
      change u 0 * eno2Deriv1D _ _ _ _ _ (u 0) dx + u 1 * eno2Deriv1D _ _ _ _ _ (u 1) dy =
        u 0 * eno2Deriv1D _ _ _ _ _ (u 0) dx + u 1 * eno2Deriv1D _ _ _ _ _ (u 1) dy
      dsimp only
      rw [h0, hx (-2) (by omega) (by omega), hx (-1) (by omega) (by omega),
        hx 1 (by omega) (by omega), hx 2 (by omega) (by omega),
        hy (-2) (by omega) (by omega), hy (-1) (by omega) (by omega),
        hy 1 (by omega) (by omega), hy 2 (by omega) (by omega)]
    rw [hEqStencil]
    exact eno2AdvectVec2D_affine u A bPred x0 y0 hdx hdy ij
      (by omega) (by omega) (by omega) (by omega)
  change refMapHeunStep2D (fun _ => u) (fun _ => u)
    (affineVecField2D A b x0 y0 dx dy) dx dy dt ij = _
  ext c
  simp only [refMapHeunStep2D_def, hAdv1, hAdv2, affineVecField2D, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### 4. Intermediate Velocity Predictors `v_s*, v_f*` (Eqs. 32–33) -/

/-- Interphase viscous drag force `d = Γ(φ) (v_f - v_s)` exerted by the fluid on the solid
(Section 2.1, Eq. 8; Section 3.3, line 382). -/
def dragForce2D (Γ : ℝ → ℝ) (φ : ℝ) (vs vf : ℝ × ℝ) : ℝ × ℝ :=
  (Γ φ * (vf.1 - vs.1), Γ φ * (vf.2 - vs.2))

/-- Carman–Kozeny drag prefactor `Γ(φ) = Γ_0 φ^2 / (1 - φ)` (Section 2.1, Eq. 9). -/
def carmanKozenyDragCoeff (Γ0 φ : ℝ) : ℝ :=
  Γ0 * φ ^ 2 / (1 - φ)

@[simp]
theorem dragForce2D_def (Γ : ℝ → ℝ) (φ : ℝ) (vs vf : ℝ × ℝ) :
    dragForce2D Γ φ vs vf = (Γ φ * (vf.1 - vs.1), Γ φ * (vf.2 - vs.2)) := rfl

/-- Action–reaction anti-symmetry of interphase drag: swapping `v_s` and `v_f` negates `d`. -/
theorem dragForce2D_swap (Γ : ℝ → ℝ) (φ : ℝ) (vs vf : ℝ × ℝ) :
    dragForce2D Γ φ vf vs = (-(dragForce2D Γ φ vs vf).1, -(dragForce2D Γ φ vs vf).2) := by
  simp only [dragForce2D_def, Prod.mk.injEq]
  constructor <;> ring

/-- Solid intermediate velocity update `v_s*` (Eq. 32), combining Heun's method for elastic
stress divergence and interphase drag, lagged pore-pressure gradient `(∇p)^{n-1/2}`, and
semi-implicit Crank–Nicolson viscous stress divergence. -/
def solidIntermediateVel2D (g : StaggeredRectGrid2D)
    (rhoHatS dt : ℝ) (Γ : ℝ → ℝ)
    (φn φPred φNext : Fin g.m → Fin g.n → ℝ)
    (vsn vsPred vfn vfPred : Fin g.m → Fin g.n → ℝ × ℝ)
    (σel_n σed_n σel_pred σed_pred : Fin g.m → Fin g.n → (ℝ × ℝ) × (ℝ × ℝ))
    (σvl_n σvd_n σvl_next σvd_next : Fin g.m → Fin g.n → (ℝ × ℝ) × (ℝ × ℝ))
    (pHalfPrev : Fin g.m → Fin g.n → ℝ)
    (i : Fin g.m) (j : Fin g.n) : ℝ × ℝ :=
  let divTe_n := g.cellStressDiv2D σel_n σed_n i j
  let divTe_pred := g.cellStressDiv2D σel_pred σed_pred i j
  let divTv_n := g.cellStressDiv2D σvl_n σvd_n i j
  let divTv_next := g.cellStressDiv2D σvl_next σvd_next i j
  let dn := dragForce2D Γ (φn i j) (vsn i j) (vfn i j)
  let dPred := dragForce2D Γ (φPred i j) (vsPred i j) (vfPred i j)
  let gradP := g.cellPressureGrad2D pHalfPrev i j
  let ax := (1 / 2) * ((divTe_n.1 + dn.1) / (rhoHatS * φn i j) +
      (divTe_pred.1 + dPred.1) / (rhoHatS * φPred i j)) -
    gradP.1 / rhoHatS +
    (1 / 2) * (divTv_n.1 / (rhoHatS * φn i j) + divTv_next.1 / (rhoHatS * φNext i j))
  let ay := (1 / 2) * ((divTe_n.2 + dn.2) / (rhoHatS * φn i j) +
      (divTe_pred.2 + dPred.2) / (rhoHatS * φPred i j)) -
    gradP.2 / rhoHatS +
    (1 / 2) * (divTv_n.2 / (rhoHatS * φn i j) + divTv_next.2 / (rhoHatS * φNext i j))
  ((vsn i j).1 + dt * ax, (vsn i j).2 + dt * ay)

/-- Fluid intermediate velocity update `v_f*` (Eq. 33), combining Heun's method for the reaction
drag force `-d` with the lagged pore-pressure gradient `(∇p)^{n-1/2}`. -/
def fluidIntermediateVel2D (g : StaggeredRectGrid2D)
    (rhoHatF dt : ℝ) (Γ : ℝ → ℝ)
    (φn φPred : Fin g.m → Fin g.n → ℝ)
    (vsn vsPred vfn vfPred : Fin g.m → Fin g.n → ℝ × ℝ)
    (pHalfPrev : Fin g.m → Fin g.n → ℝ)
    (i : Fin g.m) (j : Fin g.n) : ℝ × ℝ :=
  let dn := dragForce2D Γ (φn i j) (vsn i j) (vfn i j)
  let dPred := dragForce2D Γ (φPred i j) (vsPred i j) (vfPred i j)
  let gradP := g.cellPressureGrad2D pHalfPrev i j
  let ax := (1 / 2) * ((-dn.1) / (rhoHatF * (1 - φn i j)) +
      (-dPred.1) / (rhoHatF * (1 - φPred i j))) -
    gradP.1 / rhoHatF
  let ay := (1 / 2) * ((-dn.2) / (rhoHatF * (1 - φn i j)) +
      (-dPred.2) / (rhoHatF * (1 - φPred i j))) -
    gradP.2 / rhoHatF
  ((vfn i j).1 + dt * ax, (vfn i j).2 + dt * ay)

/-- Under zero stress divergences, zero pressure gradient, and equal solid/fluid velocities
(`v_s = v_f`), both `solidIntermediateVel2D` and `fluidIntermediateVel2D` preserve the current
velocities identically. -/
theorem intermediateVel2D_equilibrium (g : StaggeredRectGrid2D)
    (rhoHatS rhoHatF dt : ℝ) (Γ : ℝ → ℝ)
    (φn φPred φNext : Fin g.m → Fin g.n → ℝ)
    (vn vPred : Fin g.m → Fin g.n → ℝ × ℝ)
    (σel_n σed_n σel_pred σed_pred : Fin g.m → Fin g.n → (ℝ × ℝ) × (ℝ × ℝ))
    (σvl_n σvd_n σvl_next σvd_next : Fin g.m → Fin g.n → (ℝ × ℝ) × (ℝ × ℝ))
    (pHalfPrev : Fin g.m → Fin g.n → ℝ) (i : Fin g.m) (j : Fin g.n)
    (hDivEn : g.cellStressDiv2D σel_n σed_n i j = (0, 0))
    (hDivEp : g.cellStressDiv2D σel_pred σed_pred i j = (0, 0))
    (hDivVn : g.cellStressDiv2D σvl_n σvd_n i j = (0, 0))
    (hDivVx : g.cellStressDiv2D σvl_next σvd_next i j = (0, 0))
    (hGradP : g.cellPressureGrad2D pHalfPrev i j = (0, 0)) :
    solidIntermediateVel2D g rhoHatS dt Γ φn φPred φNext vn vPred vn vPred
      σel_n σed_n σel_pred σed_pred σvl_n σvd_n σvl_next σvd_next pHalfPrev i j = vn i j ∧
    fluidIntermediateVel2D g rhoHatF dt Γ φn φPred vn vPred vn vPred
      pHalfPrev i j = vn i j := by
  refine ⟨?_, ?_⟩
  · simp [solidIntermediateVel2D, hDivEn, hDivEp, hDivVn, hDivVx, hGradP, dragForce2D]
  · simp [fluidIntermediateVel2D, hGradP, dragForce2D]

/-! ### 5. Chorin Velocity Projection, Elliptic PDE, and Local Error Scaling (Eqs. 34–36) -/

/-- Volume-averaged intermediate material velocity `V̄* = φ* v_s* + (1 - φ*) v_f*` (Eq. 34). -/
def intermediateMeanVel {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φStar : ℝ) (vsStar vfStar : V) : V :=
  φStar • vsStar + (1 - φStar) • vfStar

/-- Specific volume `ν_α = 1 / ρ̂_α` of phase `α` (Section 3.3, line 396). -/
def specificVolume (rhoHat : ℝ) : ℝ := 1 / rhoHat

/-- Material-averaged specific volume `ν̄(φ) = φ ν_s + (1 - φ) ν_f` (Eq. 36). -/
def materialSpecificVolume (φ νs νf : ℝ) : ℝ := φ * νs + (1 - φ) * νf

/-- Chorin velocity projection for the solid phase
`v_s^{n+1} = v_s* - Δt ν_s ∇q^n` (Eq. 35). -/
def projectSolidVel {V : Type*} [AddCommGroup V] [Module ℝ V]
    (vsStar gradQ : V) (dt νs : ℝ) : V :=
  vsStar - (dt * νs) • gradQ

/-- Chorin velocity projection for the fluid phase
`v_f^{n+1} = v_f* - Δt ν_f ∇q^n` (Eq. 35). -/
def projectFluidVel {V : Type*} [AddCommGroup V] [Module ℝ V]
    (vfStar gradQ : V) (dt νf : ℝ) : V :=
  vfStar - (dt * νf) • gradQ

/-- Midpoint pressure update `p^{n+1/2} = p^{n-1/2} + q^n` (Section 3.3, line 395). -/
def updateMidpointPressure {P : Type*} [Add P] (pHalfPrev q : P) : P :=
  pHalfPrev + q

@[simp] theorem intermediateMeanVel_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φStar : ℝ) (vsStar vfStar : V) :
    intermediateMeanVel φStar vsStar vfStar = φStar • vsStar + (1 - φStar) • vfStar := rfl

@[simp] theorem specificVolume_def (rhoHat : ℝ) : specificVolume rhoHat = 1 / rhoHat := rfl

@[simp] theorem materialSpecificVolume_def (φ νs νf : ℝ) :
    materialSpecificVolume φ νs νf = φ * νs + (1 - φ) * νf := rfl

@[simp] theorem projectSolidVel_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (vsStar gradQ : V) (dt νs : ℝ) :
    projectSolidVel vsStar gradQ dt νs = vsStar - (dt * νs) • gradQ := rfl

@[simp] theorem projectFluidVel_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (vfStar gradQ : V) (dt νf : ℝ) :
    projectFluidVel vfStar gradQ dt νf = vfStar - (dt * νf) • gradQ := rfl

@[simp] theorem updateMidpointPressure_def {P : Type*} [Add P] (pHalfPrev q : P) :
    updateMidpointPressure pHalfPrev q = pHalfPrev + q := rfl

/-- Nonnegativity of `materialSpecificVolume` for physical volume fractions `0 ≤ φ ≤ 1` and
nonnegative specific volumes `0 ≤ ν_s`, `0 ≤ ν_f`. -/
theorem materialSpecificVolume_nonneg {φ νs νf : ℝ}
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (hνs : 0 ≤ νs) (hνf : 0 ≤ νf) :
    0 ≤ materialSpecificVolume φ νs νf := by
  dsimp only [materialSpecificVolume]
  have h1φ : 0 ≤ 1 - φ := sub_nonneg.mpr hφ1
  positivity

/-- **Algebraic Chorin Projection Identity (Eqs. 34–36)**:
combining the projected solid and fluid velocities with weights `φ` and `1 - φ` yields
`φ v_s^{n+1} + (1 - φ) v_f^{n+1} = V̄* - Δt ν̄(φ) ∇q^n`. -/
theorem meanVel_project_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ dt νs νf : ℝ) (vsStar vfStar gradQ : V) :
    intermediateMeanVel φ
        (projectSolidVel vsStar gradQ dt νs)
        (projectFluidVel vfStar gradQ dt νf) =
      intermediateMeanVel φ vsStar vfStar -
        (dt * materialSpecificVolume φ νs νf) • gradQ := by
  dsimp only [intermediateMeanVel, projectSolidVel, projectFluidVel, materialSpecificVolume]
  module

/-- Continuous divergence `∇ · F(x) = ∑_i ∂_{x_i} F_i(x)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def contDivergence {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1)

/-- **Fundamental Chorin Projection Theorem (Eq. 36, continuous differential setting)**:
at any point `x` where `V̄*` and `Δt ν̄(φ) ∇q^n` are differentiable, the projected mean material
velocity `V̄^{n+1} = φ v_s^{n+1} + (1 - φ) v_f^{n+1}` is divergence-free if and only if `q^n`
solves the elliptic pressure-increment PDE `∇ · [Δt ν̄(φ) ∇q^n] = ∇ · V̄*`. -/
theorem contDivergence_meanVel_project_eq_zero_iff {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (vsStar vfStar gradQ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (dt νs νf : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hV : DifferentiableAt ℝ (fun y => intermediateMeanVel (φ y) (vsStar y) (vfStar y)) x)
    (hQ : DifferentiableAt ℝ
      (fun y => (dt * materialSpecificVolume (φ y) νs νf) • gradQ y) x) :
    contDivergence
        (fun y => intermediateMeanVel (φ y)
          (projectSolidVel (vsStar y) (gradQ y) dt νs)
          (projectFluidVel (vfStar y) (gradQ y) dt νf)) x = 0 ↔
      contDivergence (fun y => (dt * materialSpecificVolume (φ y) νs νf) • gradQ y) x =
        contDivergence (fun y => intermediateMeanVel (φ y) (vsStar y) (vfStar y)) x := by
  have hSub :
      (fun y => intermediateMeanVel (φ y)
        (projectSolidVel (vsStar y) (gradQ y) dt νs)
        (projectFluidVel (vfStar y) (gradQ y) dt νf)) =
      (fun y => intermediateMeanVel (φ y) (vsStar y) (vfStar y) -
        (dt * materialSpecificVolume (φ y) νs νf) • gradQ y) := by
    funext y
    exact meanVel_project_eq (φ y) dt νs νf (vsStar y) (vfStar y) (gradQ y)
  have hDivSub :
      contDivergence
        (fun y => intermediateMeanVel (φ y) (vsStar y) (vfStar y) -
          (dt * materialSpecificVolume (φ y) νs νf) • gradQ y) x =
      contDivergence (fun y => intermediateMeanVel (φ y) (vsStar y) (vfStar y)) x -
        contDivergence (fun y => (dt * materialSpecificVolume (φ y) νs νf) • gradQ y) x := by
    dsimp only [contDivergence]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    let projI : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hVi : DifferentiableAt ℝ
        (fun y => intermediateMeanVel (φ y) (vsStar y) (vfStar y) i) x :=
      projI.differentiableAt.comp x hV
    have hQi : DifferentiableAt ℝ
        (fun y => ((dt * materialSpecificVolume (φ y) νs νf) • gradQ y) i) x :=
      projI.differentiableAt.comp x hQ
    have hFderiv := fderiv_sub hVi hQi
    exact congrArg (fun L => L (EuclideanSpace.single i 1)) hFderiv
  rw [hSub, hDivSub, sub_eq_zero, eq_comm]

/-- **Second-order velocity projection difference bound (Section 3.3, line 410)**:
if `‖∇q^n‖ ≤ C_q |Δt|`, then the Chorin velocity correction `v_α^{n+1} - v_α* = -Δt ν_α ∇q^n`
satisfies `‖v_α^{n+1} - v_α*‖ ≤ C_q |ν_α| Δt^2`. -/
theorem velCorrection_norm_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (vStar gradQ : E) (dt νa Cq : ℝ) (hGrad : ‖gradQ‖ ≤ Cq * |dt|) :
    ‖(vStar - (dt * νa) • gradQ) - vStar‖ ≤ Cq * |νa| * dt ^ 2 := by
  have hDiff : (vStar - (dt * νa) • gradQ) - vStar = -(dt * νa) • gradQ := by module
  rw [hDiff, norm_smul, norm_neg, Real.norm_eq_abs, abs_mul]
  have hNonneg : 0 ≤ |dt| * |νa| := mul_nonneg (abs_nonneg dt) (abs_nonneg νa)
  calc
    |dt| * |νa| * ‖gradQ‖ ≤ |dt| * |νa| * (Cq * |dt|) :=
      mul_le_mul_of_nonneg_left hGrad hNonneg
    _ = Cq * |νa| * |dt| ^ 2 := by ring
    _ = Cq * |νa| * dt ^ 2 := by rw [sq_abs]

/-- **Third-order local Heun substitution error scaling (Section 3.3, line 410)**:
replacing `v_α^{n+1}` by `v_α*` in the second stage of Heun's method introduces a local error
`e^n = Δt (v_α^{n+1} - v_α*)` satisfying `‖e^n‖ ≤ C_q |ν_α| |Δt|^3`. -/
theorem heunSubstitutionError_norm_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (vStar gradQ : E) (dt νa Cq : ℝ) (hGrad : ‖gradQ‖ ≤ Cq * |dt|) :
    ‖dt • ((vStar - (dt * νa) • gradQ) - vStar)‖ ≤ Cq * |νa| * |dt| ^ 3 := by
  rw [norm_smul, Real.norm_eq_abs]
  calc
    |dt| * ‖(vStar - (dt * νa) • gradQ) - vStar‖ ≤ |dt| * (Cq * |νa| * dt ^ 2) :=
      mul_le_mul_of_nonneg_left (velCorrection_norm_le vStar gradQ dt νa Cq hGrad) (abs_nonneg dt)
    _ = |dt| * (Cq * |νa| * |dt| ^ 2) := by rw [sq_abs]
    _ = Cq * |νa| * |dt| ^ 3 := by ring

/-- **Discrete `Q1` projection energy nonnegativity (Eqs. 40–41)**:
whenever a nodal pressure increment `q` solves the assembled finite-element system `M q = b`
with `Δt ≥ 0`, `Δx > 0`, `Δy > 0`, and `ν̄_{i,j} ≥ 0`, the discrete projection energy
`qᵀ b = qᵀ M q` is nonnegative. -/
theorem q1ProjectionEnergy_nonneg {dt dx dy : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hdy : 0 < dy)
    {m n : ℕ} [NeZero m] [NeZero n]
    {nuBar : Fin m → Fin n → ℝ} (hnu : ∀ ci cj, 0 ≤ nuBar ci cj)
    (VStar : Fin m → Fin n → ℝ × ℝ) (q : Fin m × Fin n → ℝ)
    (hSolve : (globalStiffnessMatrix2D dt dx dy m n nuBar).mulVec q =
      globalLoadVector2D dx dy m n VStar) :
    0 ≤ ∑ μ : Fin m × Fin n, q μ * globalLoadVector2D dx dy m n VStar μ := by
  have hQuadEq :
      (∑ μ : Fin m × Fin n, q μ * globalLoadVector2D dx dy m n VStar μ) =
      ∑ μ : Fin m × Fin n, ∑ ν : Fin m × Fin n,
        q μ * globalStiffnessMatrix2D dt dx dy m n nuBar μ ν * q ν := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hμ := congrFun hSolve μ
    rw [← hμ]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => by ring
  rw [hQuadEq]
  exact globalStiffnessMatrix2D_posSemidef hdt hdx hdy hnu q

/-- Specialization of `q1ProjectionEnergy_nonneg` to the mixture specific volume
`ν̄(φ_{i,j}) = φ_{i,j} ν_s + (1 - φ_{i,j}) ν_f` for physical volume fractions `0 ≤ φ_{i,j} ≤ 1`
and nonnegative phase specific volumes `0 ≤ ν_s`, `0 ≤ ν_f`. -/
theorem q1ProjectionEnergy_materialSpecificVolume_nonneg {dt dx dy νs νf : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hdy : 0 < dy) (hνs : 0 ≤ νs) (hνf : 0 ≤ νf)
    {m n : ℕ} [NeZero m] [NeZero n] {φ : Fin m → Fin n → ℝ}
    (hφ0 : ∀ ci cj, 0 ≤ φ ci cj) (hφ1 : ∀ ci cj, φ ci cj ≤ 1)
    (VStar : Fin m → Fin n → ℝ × ℝ) (q : Fin m × Fin n → ℝ)
    (hSolve : (globalStiffnessMatrix2D dt dx dy m n
        (fun ci cj => materialSpecificVolume (φ ci cj) νs νf)).mulVec q =
      globalLoadVector2D dx dy m n VStar) :
    0 ≤ ∑ μ : Fin m × Fin n, q μ * globalLoadVector2D dx dy m n VStar μ :=
  q1ProjectionEnergy_nonneg hdt hdx hdy
    (fun ci cj => materialSpecificVolume_nonneg (hφ0 ci cj) (hφ1 ci cj) hνs hνf)
    VStar q hSolve

end

end Papers.arxiv_2206_14379

end
