module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Garcia, Isaac Weintraub, David W.
   Casbeer, Meir Pachter, "Optimal Strategies for the Game of Protecting a Plane in 3-D",
   arXiv:2202.01826, https://arxiv.org/abs/2202.01826. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Definitions for the 3-D Plane-Protection Differential Game

Core mathematical definitions for the three-pursuer, one-evader reach-avoid differential game
of protecting a plane in 3-D Euclidean space (`arXiv:2202.01826`, Sections II–IV).

## Main declarations

- `Point3`, `Point2`, `State`: canonical 3-D and 2-D Euclidean spaces and the 12-dimensional
  joint state `(x_E, (x_1, x_2, x_3))`.
- `goalPlane`, `gameSet`, `controlSet`, `captureSet`, `goalReachedSet`, `terminationSet`,
  `terminalPayoff`, `IsAdmissibleTrajectory`: single-integrator kinematics (`\eqref{eq:xD}`),
  unit-speed control sphere, termination sets (`\eqref{eq:TwoSets}`–`\eqref{eq:Terme}`), and
  terminal separation payoff (`\eqref{eq:costDG}`).
- `GameOutcome`, `PrefersE`, `PrefersP`: Type $E$ order of preference.
- `hamiltonian`, `IsHamiltonianOptimalControl`: control Hamiltonian and pointwise saddle-point
  optimality condition.
- `bisectorPlaneFn`, `evaderHalfSpace`, `evaderReachableRegion`: Voronoi dominance half-spaces
  (`\eqref{eq:OP-Ei}`–`\eqref{eq:SpyS}`).
- `nuE`, `nu`, `muE`, `mu`, `etaE`, `eta`, `detLambda`, `xOpt`, `yOpt`, `zOpt`, `valueFn`,
  `interceptionPoint`, `optStrategyE`, `optStrategyP`: closed-form Value function, optimal
  interception point, and state-feedback strategies (`\eqref{eq:ValueFn}`–`\eqref{eq:yoterms}`).
- `barrierCenterX`, `barrierCenterY`, `barrierFn`, `pursuerWinRegion`, `evaderWinRegion`,
  `projectedConvexHull`, `barrierSurface`, `barrierCrossSection`: Barrier function, winning
  regions, Barrier surface, and fixed-pursuer cross-section (`\eqref{eq:ReDef}`,
  `\eqref{eq:BarrSurface}`, `\eqref{eq:aPar}`, `\eqref{eq:BarrFn}`).

## Source correspondence

- `GPlane3D.tex`: Sections II–IV.
-/

public section

namespace Papers.arxiv_2202_01826

/-- Three-dimensional Euclidean space `ℝ³` carrying agent positions and velocity controls. -/
abbrev Point3 := EuclideanSpace ℝ (Fin 3)

/-- Two-dimensional Euclidean space `ℝ²` carrying `x`-`y` plane projections. -/
abbrev Point2 := EuclideanSpace ℝ (Fin 2)

/-- Complete 12-dimensional state `x = (x_E, x_1, x_2, x_3)` of the evader and three pursuers. -/
abbrev State := Point3 × (Fin 3 → Point3)

/-- Projection onto the `x`-`y` plane `(x, y, z) ↦ (x, y)`. -/
noncomputable def projXY (p : Point3) : Point2 :=
  !₂[p 0, p 1]

lemma projXY_def (p : Point3) : projXY p = !₂[p 0, p 1] := by
  unfold projXY; rfl

@[simp]
lemma projXY_apply_zero (p : Point3) : projXY p 0 = p 0 := by
  unfold projXY; rfl

@[simp]
lemma projXY_apply_one (p : Point3) : projXY p 1 = p 1 := by
  unfold projXY; rfl

/-- The protected goal plane `Ω_G = {(x, y, z) ∈ ℝ³ | z = 0}`. -/
def goalPlane : Set Point3 :=
  {p : Point3 | p 2 = 0}

lemma goalPlane_def : goalPlane = {p : Point3 | p 2 = 0} := by
  unfold goalPlane; rfl

@[simp]
lemma mem_goalPlane_iff (p : Point3) : p ∈ goalPlane ↔ p 2 = 0 := by
  unfold goalPlane; rfl

/-- The open upper half-space game set `Ω = {(x, y, z) ∈ ℝ³ | z > 0}`. -/
def gameSet : Set Point3 :=
  {p : Point3 | 0 < p 2}

lemma gameSet_def : gameSet = {p : Point3 | 0 < p 2} := by
  unfold gameSet; rfl

@[simp]
lemma mem_gameSet_iff (p : Point3) : p ∈ gameSet ↔ 0 < p 2 := by
  unfold gameSet; rfl

/-- The unit-speed velocity control set `𝒰 = {u ∈ ℝ³ | ‖u‖₂ = 1}`. -/
noncomputable def controlSet : Set Point3 :=
  Metric.sphere (0 : Point3) 1

lemma controlSet_def : controlSet = Metric.sphere (0 : Point3) 1 := by
  unfold controlSet; rfl

@[simp]
lemma mem_controlSet_iff (u : Point3) : u ∈ controlSet ↔ ‖u‖ = 1 := by
  simp [controlSet]

/-- The capture termination set `𝒯_p = ⋃_{i=1}^3 {x | ‖x_i - x_E‖₂ = 0}` (`\eqref{eq:Termc}`). -/
def captureSet : Set State :=
  {x : State | ∃ i : Fin 3, ‖x.2 i - x.1‖ = 0}

lemma captureSet_def : captureSet = {x : State | ∃ i : Fin 3, ‖x.2 i - x.1‖ = 0} := by
  unfold captureSet; rfl

@[simp]
lemma mem_captureSet_iff (x : State) : x ∈ captureSet ↔ ∃ i : Fin 3, x.2 i = x.1 := by
  simp [captureSet, sub_eq_zero]

/-- The evader goal-reaching termination set `𝒯_e = {x | z_E = 0}` (`\eqref{eq:Terme}`). -/
def goalReachedSet : Set State :=
  {x : State | x.1 2 = 0}

lemma goalReachedSet_def : goalReachedSet = {x : State | x.1 2 = 0} := by
  unfold goalReachedSet; rfl

@[simp]
lemma mem_goalReachedSet_iff (x : State) : x ∈ goalReachedSet ↔ x.1 2 = 0 := by
  unfold goalReachedSet; rfl

/-- The combined two-termination set `𝒯 = 𝒯_p ∪ 𝒯_e` (`\eqref{eq:TwoSets}`). -/
def terminationSet : Set State :=
  captureSet ∪ goalReachedSet

lemma terminationSet_def : terminationSet = captureSet ∪ goalReachedSet := by
  unfold terminationSet; rfl

@[simp]
lemma mem_terminationSet_iff (x : State) :
    x ∈ terminationSet ↔ (∃ i : Fin 3, x.2 i = x.1) ∨ x.1 2 = 0 := by
  simp [terminationSet]

/-- Terminal performance functional `Φ_p(x_f) = z_{E_f}` (`\eqref{eq:costDG}`). -/
def terminalPayoff (x : State) : ℝ :=
  x.1 2

lemma terminalPayoff_def (x : State) : terminalPayoff x = x.1 2 := by
  unfold terminalPayoff; rfl

@[simp]
lemma terminalPayoff_apply (x : State) : terminalPayoff x = x.1 2 := by
  unfold terminalPayoff; rfl

/-- Admissibility of a trajectory `x` under single-integrator kinematics (`\eqref{eq:xD}`) with
unit-norm controls `u_E(t), u_i(t) ∈ 𝒰` on a time interval `I`. -/
def IsAdmissibleTrajectory (I : Set ℝ) (x : ℝ → State)
    (uE : ℝ → Point3) (uP : ℝ → Fin 3 → Point3) : Prop :=
  ∀ t ∈ I,
    uE t ∈ controlSet ∧
    (∀ i : Fin 3, uP t i ∈ controlSet) ∧
    HasDerivAt (fun s ↦ (x s).1) (uE t) t ∧
    (∀ i : Fin 3, HasDerivAt (fun s ↦ (x s).2 i) (uP t i) t)

lemma isAdmissibleTrajectory_def (I : Set ℝ) (x : ℝ → State)
    (uE : ℝ → Point3) (uP : ℝ → Fin 3 → Point3) :
    IsAdmissibleTrajectory I x uE uP ↔
      ∀ t ∈ I,
        uE t ∈ controlSet ∧
        (∀ i : Fin 3, uP t i ∈ controlSet) ∧
        HasDerivAt (fun s ↦ (x s).1) (uE t) t ∧
        (∀ i : Fin 3, HasDerivAt (fun s ↦ (x s).2 i) (uP t i) t) := by
  unfold IsAdmissibleTrajectory; rfl

/-- Play outcomes: either a terminating play with numerical payoff `ζ ∈ ℝ` or non-termination
`Υ`. -/
inductive GameOutcome where
  | terminating (ζ : ℝ)
  | nonTerminating

/-- Evader strict preference relation `o₁ ≻_E o₂` of Type `E`. -/
def PrefersE : GameOutcome → GameOutcome → Prop
  | .terminating ζa, .terminating ζb => ζa < ζb
  | .terminating _, .nonTerminating => True
  | .nonTerminating, _ => False

@[simp]
lemma prefersE_terminating_terminating (ζa ζb : ℝ) :
    PrefersE (.terminating ζa) (.terminating ζb) ↔ ζa < ζb := by
  unfold PrefersE; rfl

@[simp]
lemma prefersE_terminating_nonTerminating (ζ : ℝ) :
    PrefersE (.terminating ζ) .nonTerminating := by
  unfold PrefersE; trivial

@[simp]
lemma not_prefersE_nonTerminating (o : GameOutcome) :
    ¬ PrefersE .nonTerminating o := by
  cases o <;> simp [PrefersE]

/-- Pursuer-team strict preference relation `o₁ ≻_P o₂` of Type `E`. -/
def PrefersP : GameOutcome → GameOutcome → Prop
  | .nonTerminating, .terminating _ => True
  | .terminating ζb, .terminating ζa => ζa < ζb
  | _, .nonTerminating => False

@[simp]
lemma prefersP_nonTerminating_terminating (ζ : ℝ) :
    PrefersP .nonTerminating (.terminating ζ) := by
  unfold PrefersP; trivial

@[simp]
lemma prefersP_terminating_terminating (ζb ζa : ℝ) :
    PrefersP (.terminating ζb) (.terminating ζa) ↔ ζa < ζb := by
  unfold PrefersP; rfl

@[simp]
lemma not_prefersP_nonTerminating (o : GameOutcome) :
    ¬ PrefersP o .nonTerminating := by
  cases o <;> simp [PrefersP]

/-- Control Hamiltonian `ℋ = ⟨λ_E, u_E⟩ + ∑_{i=1}^3 ⟨λ_i, u_i⟩`. -/
noncomputable def hamiltonian (lam : State) (uE : Point3) (uP : Fin 3 → Point3) : ℝ :=
  inner ℝ lam.1 uE + ∑ i : Fin 3, inner ℝ (lam.2 i) (uP i)

lemma hamiltonian_def (lam : State) (uE : Point3) (uP : Fin 3 → Point3) :
    hamiltonian lam uE uP = inner ℝ lam.1 uE + ∑ i : Fin 3, inner ℝ (lam.2 i) (uP i) := by
  unfold hamiltonian; rfl

/-- Pointwise saddle-point optimality of `(u_E, u_P)` for the Hamiltonian `ℋ(λ, ·, ·)` over `𝒰`. -/
def IsHamiltonianOptimalControl (lam : State) (uE : Point3) (uP : Fin 3 → Point3) : Prop :=
  uE ∈ controlSet ∧
  (∀ i : Fin 3, uP i ∈ controlSet) ∧
  (∀ uE' ∈ controlSet, hamiltonian lam uE uP ≤ hamiltonian lam uE' uP) ∧
  (∀ uP' : Fin 3 → Point3, (∀ i : Fin 3, uP' i ∈ controlSet) →
    hamiltonian lam uE uP' ≤ hamiltonian lam uE uP)

lemma isHamiltonianOptimalControl_def (lam : State) (uE : Point3) (uP : Fin 3 → Point3) :
    IsHamiltonianOptimalControl lam uE uP ↔
      uE ∈ controlSet ∧
      (∀ i : Fin 3, uP i ∈ controlSet) ∧
      (∀ uE' ∈ controlSet, hamiltonian lam uE uP ≤ hamiltonian lam uE' uP) ∧
      (∀ uP' : Fin 3 → Point3, (∀ i : Fin 3, uP' i ∈ controlSet) →
        hamiltonian lam uE uP' ≤ hamiltonian lam uE uP) := by
  unfold IsHamiltonianOptimalControl; rfl

/-- Bisector hyperplane functional `H_i` between `E` and pursuer `P_i` (`\eqref{eq:OP-Ei}`). -/
noncomputable def bisectorPlaneFn (x : State) (i : Fin 3) (p : Point3) : ℝ :=
  (x.1 0 - x.2 i 0) * p 0 + (x.1 1 - x.2 i 1) * p 1 + (x.1 2 - x.2 i 2) * p 2 -
    (‖x.1‖ ^ 2 - ‖x.2 i‖ ^ 2) / 2

lemma bisectorPlaneFn_def (x : State) (i : Fin 3) (p : Point3) :
    bisectorPlaneFn x i p =
      (x.1 0 - x.2 i 0) * p 0 + (x.1 1 - x.2 i 1) * p 1 + (x.1 2 - x.2 i 2) * p 2 -
        (‖x.1‖ ^ 2 - ‖x.2 i‖ ^ 2) / 2 := by
  unfold bisectorPlaneFn; rfl

/-- Evader dominance half-space `ℰ_i = {p ∈ ℝ³ | H_i(p) > 0}` (`\eqref{eq:halfplane}`). -/
def evaderHalfSpace (x : State) (i : Fin 3) : Set Point3 :=
  {p : Point3 | 0 < bisectorPlaneFn x i p}

lemma evaderHalfSpace_def (x : State) (i : Fin 3) :
    evaderHalfSpace x i = {p : Point3 | 0 < bisectorPlaneFn x i p} := by
  unfold evaderHalfSpace; rfl

@[simp]
lemma mem_evaderHalfSpace_iff (x : State) (i : Fin 3) (p : Point3) :
    p ∈ evaderHalfSpace x i ↔ 0 < bisectorPlaneFn x i p := by
  unfold evaderHalfSpace; rfl

/-- Evader joint reachable region `ℰ = ⋂_{i=1}^3 ℰ_i` (`\eqref{eq:SpyS}`). -/
def evaderReachableRegion (x : State) : Set Point3 :=
  ⋂ i : Fin 3, evaderHalfSpace x i

lemma evaderReachableRegion_def (x : State) :
    evaderReachableRegion x = ⋂ i : Fin 3, evaderHalfSpace x i := by
  unfold evaderReachableRegion; rfl

@[simp]
lemma mem_evaderReachableRegion_iff (x : State) (p : Point3) :
    p ∈ evaderReachableRegion x ↔ ∀ i : Fin 3, 0 < bisectorPlaneFn x i p := by
  simp [evaderReachableRegion]

/-- Signed `x`-`y` area determinant `ν_E` of the pursuer triangle (`\eqref{eq:zoterms}`). -/
def nuE (x : State) : ℝ :=
  x.2 0 0 * (x.2 1 1 - x.2 2 1) +
  x.2 1 0 * (x.2 2 1 - x.2 0 1) +
  x.2 2 0 * (x.2 0 1 - x.2 1 1)

lemma nuE_def (x : State) :
    nuE x =
      x.2 0 0 * (x.2 1 1 - x.2 2 1) +
      x.2 1 0 * (x.2 2 1 - x.2 0 1) +
      x.2 2 0 * (x.2 0 1 - x.2 1 1) := by
  unfold nuE; rfl

/-- Signed `x`-`y` area determinant `ν_i` replacing pursuer `i` by `E` (`\eqref{eq:zoterms}`). -/
def nu (x : State) : Fin 3 → ℝ
  | 0 => x.2 1 0 * (x.2 2 1 - x.1 1) + x.2 2 0 * (x.1 1 - x.2 1 1) + x.1 0 * (x.2 1 1 - x.2 2 1)
  | 1 => x.2 2 0 * (x.2 0 1 - x.1 1) + x.2 0 0 * (x.1 1 - x.2 2 1) + x.1 0 * (x.2 2 1 - x.2 0 1)
  | 2 => x.2 0 0 * (x.2 1 1 - x.1 1) + x.2 1 0 * (x.1 1 - x.2 0 1) + x.1 0 * (x.2 0 1 - x.2 1 1)

lemma nu_zero (x : State) :
    nu x 0 = x.2 1 0 * (x.2 2 1 - x.1 1) + x.2 2 0 * (x.1 1 - x.2 1 1) +
      x.1 0 * (x.2 1 1 - x.2 2 1) := by
  unfold nu; rfl

lemma nu_one (x : State) :
    nu x 1 = x.2 2 0 * (x.2 0 1 - x.1 1) + x.2 0 0 * (x.1 1 - x.2 2 1) +
      x.1 0 * (x.2 2 1 - x.2 0 1) := by
  unfold nu; rfl

lemma nu_two (x : State) :
    nu x 2 = x.2 0 0 * (x.2 1 1 - x.1 1) + x.2 1 0 * (x.1 1 - x.2 0 1) +
      x.1 0 * (x.2 0 1 - x.2 1 1) := by
  unfold nu; rfl

/-- Signed `y`-`z` area determinant `μ_E` of the pursuer triangle (`\eqref{eq:xoterms}`). -/
def muE (x : State) : ℝ :=
  x.2 0 1 * (x.2 1 2 - x.2 2 2) +
  x.2 1 1 * (x.2 2 2 - x.2 0 2) +
  x.2 2 1 * (x.2 0 2 - x.2 1 2)

lemma muE_def (x : State) :
    muE x =
      x.2 0 1 * (x.2 1 2 - x.2 2 2) +
      x.2 1 1 * (x.2 2 2 - x.2 0 2) +
      x.2 2 1 * (x.2 0 2 - x.2 1 2) := by
  unfold muE; rfl

/-- Signed `y`-`z` area determinant `μ_i` replacing pursuer `i` by `E` (`\eqref{eq:xoterms}`). -/
def mu (x : State) : Fin 3 → ℝ
  | 0 => x.2 1 1 * (x.2 2 2 - x.1 2) + x.2 2 1 * (x.1 2 - x.2 1 2) + x.1 1 * (x.2 1 2 - x.2 2 2)
  | 1 => x.2 2 1 * (x.2 0 2 - x.1 2) + x.2 0 1 * (x.1 2 - x.2 2 2) + x.1 1 * (x.2 2 2 - x.2 0 2)
  | 2 => x.2 0 1 * (x.2 1 2 - x.1 2) + x.2 1 1 * (x.1 2 - x.2 0 2) + x.1 1 * (x.2 0 2 - x.2 1 2)

lemma mu_zero (x : State) :
    mu x 0 = x.2 1 1 * (x.2 2 2 - x.1 2) + x.2 2 1 * (x.1 2 - x.2 1 2) +
      x.1 1 * (x.2 1 2 - x.2 2 2) := by
  unfold mu; rfl

lemma mu_one (x : State) :
    mu x 1 = x.2 2 1 * (x.2 0 2 - x.1 2) + x.2 0 1 * (x.1 2 - x.2 2 2) +
      x.1 1 * (x.2 2 2 - x.2 0 2) := by
  unfold mu; rfl

lemma mu_two (x : State) :
    mu x 2 = x.2 0 1 * (x.2 1 2 - x.1 2) + x.2 1 1 * (x.1 2 - x.2 0 2) +
      x.1 1 * (x.2 0 2 - x.2 1 2) := by
  unfold mu; rfl

/-- Signed `z`-`x` area determinant `η_E` of the pursuer triangle (`\eqref{eq:yoterms}`). -/
def etaE (x : State) : ℝ :=
  x.2 0 0 * (x.2 2 2 - x.2 1 2) +
  x.2 1 0 * (x.2 0 2 - x.2 2 2) +
  x.2 2 0 * (x.2 1 2 - x.2 0 2)

lemma etaE_def (x : State) :
    etaE x =
      x.2 0 0 * (x.2 2 2 - x.2 1 2) +
      x.2 1 0 * (x.2 0 2 - x.2 2 2) +
      x.2 2 0 * (x.2 1 2 - x.2 0 2) := by
  unfold etaE; rfl

/-- Signed `z`-`x` area determinant `η_i` replacing pursuer `i` by `E` (`\eqref{eq:yoterms}`). -/
def eta (x : State) : Fin 3 → ℝ
  | 0 => x.2 1 0 * (x.1 2 - x.2 2 2) + x.2 2 0 * (x.2 1 2 - x.1 2) + x.1 0 * (x.2 2 2 - x.2 1 2)
  | 1 => x.2 2 0 * (x.1 2 - x.2 0 2) + x.2 0 0 * (x.2 2 2 - x.1 2) + x.1 0 * (x.2 0 2 - x.2 2 2)
  | 2 => x.2 0 0 * (x.1 2 - x.2 1 2) + x.2 1 0 * (x.2 0 2 - x.1 2) + x.1 0 * (x.2 1 2 - x.2 0 2)

lemma eta_zero (x : State) :
    eta x 0 = x.2 1 0 * (x.1 2 - x.2 2 2) + x.2 2 0 * (x.2 1 2 - x.1 2) +
      x.1 0 * (x.2 2 2 - x.2 1 2) := by
  unfold eta; rfl

lemma eta_one (x : State) :
    eta x 1 = x.2 2 0 * (x.1 2 - x.2 0 2) + x.2 0 0 * (x.2 2 2 - x.1 2) +
      x.1 0 * (x.2 0 2 - x.2 2 2) := by
  unfold eta; rfl

lemma eta_two (x : State) :
    eta x 2 = x.2 0 0 * (x.1 2 - x.2 1 2) + x.2 1 0 * (x.2 0 2 - x.1 2) +
      x.1 0 * (x.2 1 2 - x.2 0 2) := by
  unfold eta; rfl

/-- Orientation determinant `Λ` of the relative vectors `(x_E - x_i)_{i=1}^3`
(`\eqref{eq:Denominator}`). -/
def detLambda (x : State) : ℝ :=
  x.1 0 * (x.2 2 1 * x.2 0 2 - x.2 0 1 * x.2 2 2) +
  x.1 1 * (x.2 0 0 * x.2 2 2 - x.2 2 0 * x.2 0 2) +
  x.1 2 * (x.2 2 0 * x.2 0 1 - x.2 0 0 * x.2 2 1) -
  x.2 1 0 * (x.2 2 1 * (x.2 0 2 - x.1 2) + x.2 0 1 * (x.1 2 - x.2 2 2) +
    x.1 1 * (x.2 2 2 - x.2 0 2)) -
  x.2 1 1 * (x.2 2 0 * (x.1 2 - x.2 0 2) + x.2 0 0 * (x.2 2 2 - x.1 2) +
    x.1 0 * (x.2 0 2 - x.2 2 2)) -
  x.2 1 2 * (x.2 2 0 * (x.2 0 1 - x.1 1) + x.2 0 0 * (x.1 1 - x.2 2 1) +
    x.1 0 * (x.2 2 1 - x.2 0 1))

lemma detLambda_def (x : State) :
    detLambda x =
      x.1 0 * (x.2 2 1 * x.2 0 2 - x.2 0 1 * x.2 2 2) +
      x.1 1 * (x.2 0 0 * x.2 2 2 - x.2 2 0 * x.2 0 2) +
      x.1 2 * (x.2 2 0 * x.2 0 1 - x.2 0 0 * x.2 2 1) -
      x.2 1 0 * (x.2 2 1 * (x.2 0 2 - x.1 2) + x.2 0 1 * (x.1 2 - x.2 2 2) +
        x.1 1 * (x.2 2 2 - x.2 0 2)) -
      x.2 1 1 * (x.2 2 0 * (x.1 2 - x.2 0 2) + x.2 0 0 * (x.2 2 2 - x.1 2) +
        x.1 0 * (x.2 0 2 - x.2 2 2)) -
      x.2 1 2 * (x.2 2 0 * (x.2 0 1 - x.1 1) + x.2 0 0 * (x.1 1 - x.2 2 1) +
        x.1 0 * (x.2 2 1 - x.2 0 1)) := by
  unfold detLambda; rfl

/-- Optimal interception `x`-coordinate `x^*(x)` (`\eqref{eq:Xopt}`). -/
noncomputable def xOpt (x : State) : ℝ :=
  (muE x * ‖x.1‖ ^ 2 - mu x 0 * ‖x.2 0‖ ^ 2 - mu x 1 * ‖x.2 1‖ ^ 2 - mu x 2 * ‖x.2 2‖ ^ 2) /
    (2 * detLambda x)

lemma xOpt_def (x : State) :
    xOpt x =
      (muE x * ‖x.1‖ ^ 2 - mu x 0 * ‖x.2 0‖ ^ 2 - mu x 1 * ‖x.2 1‖ ^ 2 - mu x 2 * ‖x.2 2‖ ^ 2) /
        (2 * detLambda x) := by
  unfold xOpt; rfl

/-- Optimal interception `y`-coordinate `y^*(x)` (`\eqref{eq:Yopt}`). -/
noncomputable def yOpt (x : State) : ℝ :=
  (etaE x * ‖x.1‖ ^ 2 - eta x 0 * ‖x.2 0‖ ^ 2 - eta x 1 * ‖x.2 1‖ ^ 2 - eta x 2 * ‖x.2 2‖ ^ 2) /
    (2 * detLambda x)

lemma yOpt_def (x : State) :
    yOpt x =
      (etaE x * ‖x.1‖ ^ 2 - eta x 0 * ‖x.2 0‖ ^ 2 - eta x 1 * ‖x.2 1‖ ^ 2 - eta x 2 * ‖x.2 2‖ ^ 2) /
        (2 * detLambda x) := by
  unfold yOpt; rfl

/-- Value function `V(x)` and optimal interception `z`-coordinate `z^*(x)`
(`\eqref{eq:ValueFn}`). -/
noncomputable def valueFn (x : State) : ℝ :=
  (nuE x * ‖x.1‖ ^ 2 - nu x 0 * ‖x.2 0‖ ^ 2 - nu x 1 * ‖x.2 1‖ ^ 2 - nu x 2 * ‖x.2 2‖ ^ 2) /
    (2 * detLambda x)

lemma valueFn_def (x : State) :
    valueFn x =
      (nuE x * ‖x.1‖ ^ 2 - nu x 0 * ‖x.2 0‖ ^ 2 - nu x 1 * ‖x.2 1‖ ^ 2 - nu x 2 * ‖x.2 2‖ ^ 2) /
        (2 * detLambda x) := by
  unfold valueFn; rfl

/-- Optimal interception point `I^*(x) = (x^*(x), y^*(x), V(x)) ∈ ℝ³`. -/
noncomputable def interceptionPoint (x : State) : Point3 :=
  !₂[xOpt x, yOpt x, valueFn x]

lemma interceptionPoint_def (x : State) :
    interceptionPoint x = !₂[xOpt x, yOpt x, valueFn x] := by
  unfold interceptionPoint; rfl

@[simp]
lemma interceptionPoint_apply_zero (x : State) : interceptionPoint x 0 = xOpt x := by
  unfold interceptionPoint; rfl

@[simp]
lemma interceptionPoint_apply_one (x : State) : interceptionPoint x 1 = yOpt x := by
  unfold interceptionPoint; rfl

@[simp]
lemma interceptionPoint_apply_two (x : State) : interceptionPoint x 2 = valueFn x := by
  unfold interceptionPoint; rfl

/-- Distance `d_E(x) = ‖I^*(x) - x_E‖₂` from the evader to the optimal interception point
(`\eqref{eq:OptimalInputE}`). -/
noncomputable def distE (x : State) : ℝ :=
  ‖interceptionPoint x - x.1‖

lemma distE_def (x : State) : distE x = ‖interceptionPoint x - x.1‖ := by
  unfold distE; rfl

/-- Distance `d_i(x) = ‖I^*(x) - x_i‖₂` from pursuer `i` to the optimal interception point
(`\eqref{eq:OptimalInputsP}`). -/
noncomputable def distP (x : State) (i : Fin 3) : ℝ :=
  ‖interceptionPoint x - x.2 i‖

lemma distP_def (x : State) (i : Fin 3) : distP x i = ‖interceptionPoint x - x.2 i‖ := by
  unfold distP; rfl

/-- Evader optimal state-feedback strategy `u_E^*(x) = (I^*(x) - x_E) / d_E(x)`
(`\eqref{eq:OptimalInputE}`). -/
noncomputable def optStrategyE (x : State) : Point3 :=
  (distE x)⁻¹ • (interceptionPoint x - x.1)

lemma optStrategyE_def (x : State) :
    optStrategyE x = (distE x)⁻¹ • (interceptionPoint x - x.1) := by
  unfold optStrategyE; rfl

/-- Pursuer `i` optimal state-feedback strategy `u_i^*(x) = (I^*(x) - x_i) / d_i(x)`
(`\eqref{eq:OptimalInputsP}`). -/
noncomputable def optStrategyP (x : State) (i : Fin 3) : Point3 :=
  (distP x i)⁻¹ • (interceptionPoint x - x.2 i)

lemma optStrategyP_def (x : State) (i : Fin 3) :
    optStrategyP x i = (distP x i)⁻¹ • (interceptionPoint x - x.2 i) := by
  unfold optStrategyP; rfl

/-- Barrier sphere center `x`-coordinate `a(x)` (`\eqref{eq:aPar}`). -/
noncomputable def barrierCenterX (x : State) : ℝ :=
  ((x.2 1 1 - x.2 2 1) * ‖x.2 0‖ ^ 2 +
   (x.2 2 1 - x.2 0 1) * ‖x.2 1‖ ^ 2 +
   (x.2 0 1 - x.2 1 1) * ‖x.2 2‖ ^ 2) / (2 * nuE x)

lemma barrierCenterX_def (x : State) :
    barrierCenterX x =
      ((x.2 1 1 - x.2 2 1) * ‖x.2 0‖ ^ 2 +
       (x.2 2 1 - x.2 0 1) * ‖x.2 1‖ ^ 2 +
       (x.2 0 1 - x.2 1 1) * ‖x.2 2‖ ^ 2) / (2 * nuE x) := by
  unfold barrierCenterX; rfl

/-- Barrier sphere center `y`-coordinate `b(x)` (`\eqref{eq:aPar}`). -/
noncomputable def barrierCenterY (x : State) : ℝ :=
  ((x.2 2 0 - x.2 1 0) * ‖x.2 0‖ ^ 2 +
   (x.2 0 0 - x.2 2 0) * ‖x.2 1‖ ^ 2 +
   (x.2 1 0 - x.2 0 0) * ‖x.2 2‖ ^ 2) / (2 * nuE x)

lemma barrierCenterY_def (x : State) :
    barrierCenterY x =
      ((x.2 2 0 - x.2 1 0) * ‖x.2 0‖ ^ 2 +
       (x.2 0 0 - x.2 2 0) * ‖x.2 1‖ ^ 2 +
       (x.2 1 0 - x.2 0 0) * ‖x.2 2‖ ^ 2) / (2 * nuE x) := by
  unfold barrierCenterY; rfl

/-- Barrier sphere center `(a(x), b(x), 0) ∈ ℝ³`. -/
noncomputable def barrierCenter (x : State) : Point3 :=
  !₂[barrierCenterX x, barrierCenterY x, 0]

lemma barrierCenter_def (x : State) :
    barrierCenter x = !₂[barrierCenterX x, barrierCenterY x, 0] := by
  unfold barrierCenter; rfl

@[simp]
lemma barrierCenter_apply_zero (x : State) : barrierCenter x 0 = barrierCenterX x := by
  unfold barrierCenter; rfl

@[simp]
lemma barrierCenter_apply_one (x : State) : barrierCenter x 1 = barrierCenterY x := by
  unfold barrierCenter; rfl

@[simp]
lemma barrierCenter_apply_two (x : State) : barrierCenter x 2 = 0 := by
  unfold barrierCenter; rfl

/-- Squared radius `r² = (x_1 - a)² + (y_1 - b)² + z_1²` of the Barrier sphere
(`\eqref{eq:BarrFn}`). -/
noncomputable def barrierRadiusSq (x : State) : ℝ :=
  (x.2 0 0 - barrierCenterX x) ^ 2 + (x.2 0 1 - barrierCenterY x) ^ 2 + (x.2 0 2) ^ 2

lemma barrierRadiusSq_def (x : State) :
    barrierRadiusSq x =
      (x.2 0 0 - barrierCenterX x) ^ 2 + (x.2 0 1 - barrierCenterY x) ^ 2 +
        (x.2 0 2) ^ 2 := by
  unfold barrierRadiusSq; rfl

/-- Barrier function `B(x)` (`\eqref{eq:BarrFn}`). -/
noncomputable def barrierFn (x : State) : ℝ :=
  (x.1 0 - barrierCenterX x) ^ 2 + (x.1 1 - barrierCenterY x) ^ 2 + (x.1 2) ^ 2 -
    barrierRadiusSq x

lemma barrierFn_def (x : State) :
    barrierFn x =
      (x.1 0 - barrierCenterX x) ^ 2 + (x.1 1 - barrierCenterY x) ^ 2 + (x.1 2) ^ 2 -
        barrierRadiusSq x := by
  unfold barrierFn; rfl

/-- Pursuer-team winning region `ℛ_p = {x | B(x) > 0}` (`\eqref{eq:ReDef}`). -/
def pursuerWinRegion : Set State :=
  {x : State | 0 < barrierFn x}

lemma pursuerWinRegion_def : pursuerWinRegion = {x : State | 0 < barrierFn x} := by
  unfold pursuerWinRegion; rfl

@[simp]
lemma mem_pursuerWinRegion_iff (x : State) : x ∈ pursuerWinRegion ↔ 0 < barrierFn x := by
  unfold pursuerWinRegion; rfl

/-- Evader winning region `ℛ_e = {x | B(x) < 0}` (`\eqref{eq:ReDef}`). -/
def evaderWinRegion : Set State :=
  {x : State | barrierFn x < 0}

lemma evaderWinRegion_def : evaderWinRegion = {x : State | barrierFn x < 0} := by
  unfold evaderWinRegion; rfl

@[simp]
lemma mem_evaderWinRegion_iff (x : State) : x ∈ evaderWinRegion ↔ barrierFn x < 0 := by
  unfold evaderWinRegion; rfl

/-- Unconstrained Barrier sphere locus `ℬ_s = {x | B(x) = 0}`. -/
def barrierSphereSet : Set State :=
  {x : State | barrierFn x = 0}

lemma barrierSphereSet_def : barrierSphereSet = {x : State | barrierFn x = 0} := by
  unfold barrierSphereSet; rfl

@[simp]
lemma mem_barrierSphereSet_iff (x : State) : x ∈ barrierSphereSet ↔ barrierFn x = 0 := by
  unfold barrierSphereSet; rfl

/-- Projected convex hull `ℋ_{xy}` of the three pursuers in `ℝ²`. -/
noncomputable def projectedConvexHull (p : Fin 3 → Point3) : Set Point2 :=
  convexHull ℝ {projXY (p 0), projXY (p 1), projXY (p 2)}

lemma projectedConvexHull_def (p : Fin 3 → Point3) :
    projectedConvexHull p = convexHull ℝ {projXY (p 0), projXY (p 1), projXY (p 2)} := by
  unfold projectedConvexHull; rfl

/-- Cylinder `ℬ_{xy} = {x | z_E > 0 ∧ (x_E, y_E) ∈ ℋ_{xy}}`. -/
def barrierCylinderSet : Set State :=
  {x : State | 0 < x.1 2 ∧ projXY x.1 ∈ projectedConvexHull x.2}

lemma barrierCylinderSet_def :
    barrierCylinderSet = {x : State | 0 < x.1 2 ∧ projXY x.1 ∈ projectedConvexHull x.2} := by
  unfold barrierCylinderSet; rfl

@[simp]
lemma mem_barrierCylinderSet_iff (x : State) :
    x ∈ barrierCylinderSet ↔ 0 < x.1 2 ∧ projXY x.1 ∈ projectedConvexHull x.2 := by
  unfold barrierCylinderSet; rfl

/-- The Barrier surface `ℬ = ℬ_{xy} ∩ ℬ_s`. -/
def barrierSurface : Set State :=
  barrierCylinderSet ∩ barrierSphereSet

lemma barrierSurface_def : barrierSurface = barrierCylinderSet ∩ barrierSphereSet := by
  unfold barrierSurface; rfl

@[simp]
lemma mem_barrierSurface_iff (x : State) :
    x ∈ barrierSurface ↔
      0 < x.1 2 ∧ projXY x.1 ∈ projectedConvexHull x.2 ∧ barrierFn x = 0 := by
  simp [barrierSurface, and_assoc]

/-- Fixed-pursuer cross-section cylinder `𝒞_{xy}` in `ℝ³` (Corollary 1). -/
def barrierCrossSectionXY (p : Fin 3 → Point3) : Set Point3 :=
  {q : Point3 | 0 < q 2 ∧ projXY q ∈ projectedConvexHull p}

lemma barrierCrossSectionXY_def (p : Fin 3 → Point3) :
    barrierCrossSectionXY p = {q : Point3 | 0 < q 2 ∧ projXY q ∈ projectedConvexHull p} := by
  unfold barrierCrossSectionXY; rfl

@[simp]
lemma mem_barrierCrossSectionXY_iff (p : Fin 3 → Point3) (q : Point3) :
    q ∈ barrierCrossSectionXY p ↔ 0 < q 2 ∧ projXY q ∈ projectedConvexHull p := by
  unfold barrierCrossSectionXY; rfl

/-- Fixed-pursuer cross-section sphere `𝒞_s` in `ℝ³` (Corollary 1). -/
def barrierCrossSectionSphere (p : Fin 3 → Point3) : Set Point3 :=
  {q : Point3 |
    (q 0 - barrierCenterX (0, p)) ^ 2 + (q 1 - barrierCenterY (0, p)) ^ 2 + (q 2) ^ 2 =
      barrierRadiusSq (0, p)}

lemma barrierCrossSectionSphere_def (p : Fin 3 → Point3) :
    barrierCrossSectionSphere p =
      {q : Point3 |
        (q 0 - barrierCenterX (0, p)) ^ 2 + (q 1 - barrierCenterY (0, p)) ^ 2 + (q 2) ^ 2 =
          barrierRadiusSq (0, p)} := by
  unfold barrierCrossSectionSphere; rfl

@[simp]
lemma mem_barrierCrossSectionSphere_iff (p : Fin 3 → Point3) (q : Point3) :
    q ∈ barrierCrossSectionSphere p ↔
      (q 0 - barrierCenterX (0, p)) ^ 2 + (q 1 - barrierCenterY (0, p)) ^ 2 + (q 2) ^ 2 =
        barrierRadiusSq (0, p) := by
  unfold barrierCrossSectionSphere; rfl

/-- Fixed-pursuer Barrier surface cross-section `𝒞 = 𝒞_{xy} ∩ 𝒞_s` in `ℝ³` (Corollary 1). -/
def barrierCrossSection (p : Fin 3 → Point3) : Set Point3 :=
  barrierCrossSectionXY p ∩ barrierCrossSectionSphere p

lemma barrierCrossSection_def (p : Fin 3 → Point3) :
    barrierCrossSection p = barrierCrossSectionXY p ∩ barrierCrossSectionSphere p := by
  unfold barrierCrossSection; rfl

@[simp]
lemma mem_barrierCrossSection_iff (p : Fin 3 → Point3) (q : Point3) :
    q ∈ barrierCrossSection p ↔
      q ∈ barrierCrossSectionXY p ∧ q ∈ barrierCrossSectionSphere p := by
  unfold barrierCrossSection; rfl

end Papers.arxiv_2202_01826
