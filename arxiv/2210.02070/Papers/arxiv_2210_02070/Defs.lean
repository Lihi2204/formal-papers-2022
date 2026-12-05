module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bock, Martin Georg Weiß,
   "Non-Convergence and Limit Cycles in the Adam optimizer", arXiv:2210.02070 (v1),
   https://arxiv.org/abs/2210.02070v1, DOI: https://doi.org/10.1007/978-3-030-30484-3_20. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Definitions for Non-Convergence and Limit Cycles in the Adam Optimizer

Core dynamical systems, hyperparameter predicates, explicit `ε = 0` 2-limit-cycle states,
Jacobian matrices, exceptional curvature, and local stability thresholds from Bock and Weiß
(`arXiv:2210.02070v1`).

## Main declarations

- **Algorithm 1 & dynamical decomposition**: `smoothAdamStep`, `smoothAdamTrajectory`,
  `autonomousAdamMap`, `biasCorrectionPerturbation`, `nonautonomousAdamMap`,
  `nonautonomousAdamMap_eq_add`.
- **Scalar quadratic specialization**: `quadObjective`, `quadAutonomousMap`,
  `quadBiasPerturbation`, `quadNonautonomousMap`, `quadNonautonomousMap_eq_add`.
- **Explicit `ε = 0` 2-cycle & Jacobians**: `explicitCycleM`, `explicitCycleV`,
  `explicitCycleW`, `explicitCyclePt₁`, `explicitCyclePt₂`, `cycleJacobian`,
  `reducedCycleJacobian`, `similarityDiag`, `IsLocallyAttractiveCycle`.
- **Step 3 & local stability thresholds**: `exceptionalCurvature`,
  `SatisfiesLocalStabilityBound`, `bifurcationLearningRate`.

## Source correspondence

Anchored to `ICANN_2019.tex` (`arXiv:2210.02070v1`):
- Algorithm 1 (`\label{alg:ADAM}`, lines 211–228): `smoothAdamStep`, `smoothAdamTrajectory`.
- Equations `(1)`–`(3)` (`\label{eq:System_Origin}`, lines 244–265): `nonautonomousAdamMap`,
  `autonomousAdamMap`, `biasCorrectionPerturbation`, `nonautonomousAdamMap_eq_add`.
- Equation `(4)` (`\label{eq:wtildeExplizit}`, lines 311–321): `explicitCycleM`,
  `explicitCycleV`, `explicitCycleW`, `explicitCyclePt₁`, `explicitCyclePt₂`.
- Step 2 Jacobian (lines 333–349): `cycleJacobian`, `reducedCycleJacobian`,
  `IsLocallyAttractiveCycle`.
- Equation `(5)` (`\label{eq:cException}`, line 442): `exceptionalCurvature`.
- Equation `(6)` (`\label{eq:Our_inequality}`, line 555) and bifurcation threshold (line 642):
  `SatisfiesLocalStabilityBound`, `bifurcationLearningRate`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2210_02070

open Optimization Matrix

/-! ### Hyperparameter predicates -/

/-- Strictly positive decay rates `β₁, β₂ ∈ (0, 1)` and learning rate `α > 0`, allowing `ε ∈ ℝ`
(including `ε = 0` in the autonomous limit-cycle analysis). -/
def HasStrictAdamDecay (cfg : AdamParams) : Prop :=
  0 < cfg.lr ∧ 0 < cfg.beta1 ∧ cfg.beta1 < 1 ∧ 0 < cfg.beta2 ∧ cfg.beta2 < 1

@[simp, grind =]
theorem hasStrictAdamDecay_iff (cfg : AdamParams) :
    HasStrictAdamDecay cfg ↔
      0 < cfg.lr ∧ 0 < cfg.beta1 ∧ cfg.beta1 < 1 ∧ 0 < cfg.beta2 ∧ cfg.beta2 < 1 :=
  Iff.rfl

/-- Strict decay rates together with `0 < ε`. -/
def HasStrictAdmissibleAdam (cfg : AdamParams) : Prop :=
  HasStrictAdamDecay cfg ∧ 0 < cfg.eps

@[simp, grind =]
theorem hasStrictAdmissibleAdam_iff (cfg : AdamParams) :
    HasStrictAdmissibleAdam cfg ↔ HasStrictAdamDecay cfg ∧ 0 < cfg.eps :=
  Iff.rfl

theorem HasStrictAdmissibleAdam.toIsAdmissible {cfg : AdamParams}
    (h : HasStrictAdmissibleAdam cfg) : cfg.IsAdmissible := by
  rcases h with ⟨⟨hlr, hb1, hb1', hb2, hb2'⟩, heps⟩
  exact ⟨hlr, hb1.le, hb1', hb2.le, hb2', heps⟩

/-! ### Algorithm 1 and dynamical system decomposition -/

/-- Bias-correction multiplier `√(1 - β₂ ^ (t + 1)) / (1 - β₁ ^ (t + 1))` at iteration `t`. -/
noncomputable def biasCorrectionFactor (cfg : AdamParams) (t : ℕ) : ℝ :=
  Real.sqrt (1 - cfg.beta2 ^ (t + 1)) / (1 - cfg.beta1 ^ (t + 1))

theorem biasCorrectionFactor_def (cfg : AdamParams) (t : ℕ) :
    biasCorrectionFactor cfg t =
      Real.sqrt (1 - cfg.beta2 ^ (t + 1)) / (1 - cfg.beta1 ^ (t + 1)) :=
  rfl

section GeneralDim

variable {ι : Type*}

/-- Smooth-denominator Adam update (Algorithm 1), using `√(v_{t+1} + ε)`
inside the square root and bias correction `√(1 - β₂ ^ (t + 1)) / (1 - β₁ ^ (t + 1))`. -/
noncomputable def smoothAdamStep (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ) :
    AdamState ι :=
  let t := st.step + 1
  let m : ι → ℝ := fun i ↦ cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i
  let v : ι → ℝ := fun i ↦ cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2
  let corr := biasCorrectionFactor cfg st.step
  { step := t
    params := fun i ↦ st.params i - cfg.lr * corr * (m i / Real.sqrt (v i + cfg.eps))
    firstMoment := m
    secondMoment := v }

theorem smoothAdamStep_def (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ) :
    smoothAdamStep cfg st g =
      { step := st.step + 1
        params := fun i ↦ st.params i - cfg.lr * biasCorrectionFactor cfg st.step *
          ((cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i) /
            Real.sqrt (cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2 + cfg.eps))
        firstMoment := fun i ↦ cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i
        secondMoment := fun i ↦ cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2 } :=
  rfl

@[simp, grind =]
theorem smoothAdamStep_step (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ) :
    (smoothAdamStep cfg st g).step = st.step + 1 := rfl

@[simp, grind =]
theorem smoothAdamStep_firstMoment (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ) (i : ι) :
    (smoothAdamStep cfg st g).firstMoment i =
      cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i := rfl

@[simp, grind =]
theorem smoothAdamStep_secondMoment (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ) (i : ι) :
    (smoothAdamStep cfg st g).secondMoment i =
      cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2 := rfl

@[simp, grind =]
theorem smoothAdamStep_params (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ) (i : ι) :
    (smoothAdamStep cfg st g).params i =
      st.params i - cfg.lr * biasCorrectionFactor cfg st.step *
        ((cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i) /
          Real.sqrt (cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2 + cfg.eps)) :=
  rfl

/-- Iterated trajectory of Algorithm 1 from initial weights `w₀` with
`m₀ = 0`, `v₀ = 0`, and gradient map `grad : (ι → ℝ) → (ι → ℝ)`. -/
noncomputable def smoothAdamTrajectory (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ)) :
    ℕ → (ι → ℝ) → AdamState ι
  | 0, w₀ => AdamState.init w₀
  | t + 1, w₀ =>
    let st := smoothAdamTrajectory cfg grad t w₀
    smoothAdamStep cfg st (grad st.params)

@[simp, grind =]
theorem smoothAdamTrajectory_zero (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ)) (w₀ : ι → ℝ) :
    smoothAdamTrajectory cfg grad 0 w₀ = AdamState.init w₀ := rfl

@[simp, grind =]
theorem smoothAdamTrajectory_succ (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ)) (t : ℕ)
    (w₀ : ι → ℝ) :
    smoothAdamTrajectory cfg grad (t + 1) w₀ =
      smoothAdamStep cfg (smoothAdamTrajectory cfg grad t w₀)
        (grad (smoothAdamTrajectory cfg grad t w₀).params) := rfl

@[simp, grind =]
theorem smoothAdamTrajectory_step (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ)) (t : ℕ)
    (w₀ : ι → ℝ) :
    (smoothAdamTrajectory cfg grad t w₀).step = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Autonomous Adam map `T̄(x; p)` without bias correction,
acting on triples `(m, v, w) : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)`. -/
noncomputable def autonomousAdamMap (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (x : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) :=
  let m := x.1
  let v := x.2.1
  let w := x.2.2
  let gw := grad w
  let m' : ι → ℝ := fun i ↦ cfg.beta1 * m i + (1 - cfg.beta1) * gw i
  let v' : ι → ℝ := fun i ↦ cfg.beta2 * v i + (1 - cfg.beta2) * (gw i) ^ 2
  let w' : ι → ℝ := fun i ↦ w i - cfg.lr * (m' i / Real.sqrt (v' i + cfg.eps))
  (m', v', w')

theorem autonomousAdamMap_def (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (m v w : ι → ℝ) :
    autonomousAdamMap cfg grad (m, v, w) =
      (fun i ↦ cfg.beta1 * m i + (1 - cfg.beta1) * grad w i,
       fun i ↦ cfg.beta2 * v i + (1 - cfg.beta2) * (grad w i) ^ 2,
       fun i ↦ w i - cfg.lr *
         ((cfg.beta1 * m i + (1 - cfg.beta1) * grad w i) /
           Real.sqrt (cfg.beta2 * v i + (1 - cfg.beta2) * (grad w i) ^ 2 + cfg.eps))) :=
  rfl

/-- Non-autonomous bias-correction perturbation `Θ(t, x; p)`. -/
noncomputable def biasCorrectionPerturbation (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (t : ℕ) (x : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) :=
  let m := x.1
  let v := x.2.1
  let w := x.2.2
  let gw := grad w
  let m' : ι → ℝ := fun i ↦ cfg.beta1 * m i + (1 - cfg.beta1) * gw i
  let v' : ι → ℝ := fun i ↦ cfg.beta2 * v i + (1 - cfg.beta2) * (gw i) ^ 2
  let dw : ι → ℝ := fun i ↦
    -cfg.lr * (biasCorrectionFactor cfg t - 1) * (m' i / Real.sqrt (v' i + cfg.eps))
  (0, 0, dw)

theorem biasCorrectionPerturbation_def (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (t : ℕ) (m v w : ι → ℝ) :
    biasCorrectionPerturbation cfg grad t (m, v, w) =
      (0, 0, fun i ↦ -cfg.lr * (biasCorrectionFactor cfg t - 1) *
        ((cfg.beta1 * m i + (1 - cfg.beta1) * grad w i) /
          Real.sqrt (cfg.beta2 * v i + (1 - cfg.beta2) * (grad w i) ^ 2 + cfg.eps))) :=
  rfl

/-- Full non-autonomous Adam map `T(t, x; p)`. -/
noncomputable def nonautonomousAdamMap (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (t : ℕ) (x : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) :=
  let m := x.1
  let v := x.2.1
  let w := x.2.2
  let gw := grad w
  let m' : ι → ℝ := fun i ↦ cfg.beta1 * m i + (1 - cfg.beta1) * gw i
  let v' : ι → ℝ := fun i ↦ cfg.beta2 * v i + (1 - cfg.beta2) * (gw i) ^ 2
  let w' : ι → ℝ := fun i ↦
    w i - cfg.lr * biasCorrectionFactor cfg t * (m' i / Real.sqrt (v' i + cfg.eps))
  (m', v', w')

/-- Decomposition `T(t, x; p) = T̄(x; p) + Θ(t, x; p)`. -/
theorem nonautonomousAdamMap_eq_add (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (t : ℕ) (x : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) :
    nonautonomousAdamMap cfg grad t x =
      autonomousAdamMap cfg grad x + biasCorrectionPerturbation cfg grad t x := by
  rcases x with ⟨m, v, w⟩
  ext i <;>
    simp only [nonautonomousAdamMap, autonomousAdamMap, biasCorrectionPerturbation, Prod.fst_add,
      Prod.snd_add, Pi.add_apply, Pi.zero_apply, add_zero]
  ring

end GeneralDim

/-! ### Scalar quadratic specialization `f(w) = (1 / 2) c w ^ 2` -/

/-- Scalar quadratic objective `f(w) = (1 / 2) c w ^ 2`. -/
noncomputable def quadObjective (c w : ℝ) : ℝ := (1 / 2 : ℝ) * c * w ^ 2

theorem quadObjective_def (c w : ℝ) : quadObjective c w = (1 / 2 : ℝ) * c * w ^ 2 := rfl

/-- Autonomous scalar quadratic Adam map `T̄(m, v, w; p)` on `Fin 3 → ℝ`, where index `0` is `m`,
index `1` is `v`, and index `2` is `w`. -/
noncomputable def quadAutonomousMap (cfg : AdamParams) (c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let m' := cfg.beta1 * x 0 + (1 - cfg.beta1) * (c * x 2)
  let v' := cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2
  ![m', v', x 2 - cfg.lr * (m' / Real.sqrt (v' + cfg.eps))]

@[simp, grind =]
theorem quadAutonomousMap_zero (cfg : AdamParams) (c : ℝ) (x : Fin 3 → ℝ) :
    quadAutonomousMap cfg c x 0 = cfg.beta1 * x 0 + (1 - cfg.beta1) * (c * x 2) := rfl

@[simp, grind =]
theorem quadAutonomousMap_one (cfg : AdamParams) (c : ℝ) (x : Fin 3 → ℝ) :
    quadAutonomousMap cfg c x 1 = cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2 := rfl

@[simp, grind =]
theorem quadAutonomousMap_two (cfg : AdamParams) (c : ℝ) (x : Fin 3 → ℝ) :
    quadAutonomousMap cfg c x 2 =
      x 2 - cfg.lr * ((cfg.beta1 * x 0 + (1 - cfg.beta1) * (c * x 2)) /
        Real.sqrt (cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2 + cfg.eps)) := rfl

/-- Non-autonomous scalar quadratic bias-correction perturbation `Θ(t, x; p)` on `Fin 3 → ℝ`. -/
noncomputable def quadBiasPerturbation (cfg : AdamParams) (c : ℝ) (t : ℕ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  let m' := cfg.beta1 * x 0 + (1 - cfg.beta1) * (c * x 2)
  let v' := cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2
  ![0, 0, -cfg.lr * (biasCorrectionFactor cfg t - 1) * (m' / Real.sqrt (v' + cfg.eps))]

@[simp, grind =]
theorem quadBiasPerturbation_zero (cfg : AdamParams) (c : ℝ) (t : ℕ) (x : Fin 3 → ℝ) :
    quadBiasPerturbation cfg c t x 0 = 0 := rfl

@[simp, grind =]
theorem quadBiasPerturbation_one (cfg : AdamParams) (c : ℝ) (t : ℕ) (x : Fin 3 → ℝ) :
    quadBiasPerturbation cfg c t x 1 = 0 := rfl

@[simp, grind =]
theorem quadBiasPerturbation_two (cfg : AdamParams) (c : ℝ) (t : ℕ) (x : Fin 3 → ℝ) :
    quadBiasPerturbation cfg c t x 2 =
      -cfg.lr * (biasCorrectionFactor cfg t - 1) *
        ((cfg.beta1 * x 0 + (1 - cfg.beta1) * (c * x 2)) /
          Real.sqrt (cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2 + cfg.eps)) := rfl

/-- Non-autonomous scalar quadratic Adam map `T(t, x; p)` on `Fin 3 → ℝ`. -/
noncomputable def quadNonautonomousMap (cfg : AdamParams) (c : ℝ) (t : ℕ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  let m' := cfg.beta1 * x 0 + (1 - cfg.beta1) * (c * x 2)
  let v' := cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2
  ![m', v', x 2 - cfg.lr * biasCorrectionFactor cfg t * (m' / Real.sqrt (v' + cfg.eps))]

@[simp, grind =]
theorem quadNonautonomousMap_zero (cfg : AdamParams) (c : ℝ) (t : ℕ) (x : Fin 3 → ℝ) :
    quadNonautonomousMap cfg c t x 0 = cfg.beta1 * x 0 + (1 - cfg.beta1) * (c * x 2) := rfl

@[simp, grind =]
theorem quadNonautonomousMap_one (cfg : AdamParams) (c : ℝ) (t : ℕ) (x : Fin 3 → ℝ) :
    quadNonautonomousMap cfg c t x 1 = cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2 := rfl

@[simp, grind =]
theorem quadNonautonomousMap_two (cfg : AdamParams) (c : ℝ) (t : ℕ) (x : Fin 3 → ℝ) :
    quadNonautonomousMap cfg c t x 2 =
      x 2 - cfg.lr * biasCorrectionFactor cfg t *
        ((cfg.beta1 * x 0 + (1 - cfg.beta1) * (c * x 2)) /
          Real.sqrt (cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2 + cfg.eps)) := rfl

/-- Scalar quadratic decomposition `T(t, x; p) = T̄(x; p) + Θ(t, x; p)`. -/
theorem quadNonautonomousMap_eq_add (cfg : AdamParams) (c : ℝ) (t : ℕ) (x : Fin 3 → ℝ) :
    quadNonautonomousMap cfg c t x =
      quadAutonomousMap cfg c x + quadBiasPerturbation cfg c t x := by
  ext i
  fin_cases i
  · simp
  · simp
  · simp; ring

/-- Non-autonomous trajectory `x_{t+1} = T(t, x_t; p)` starting from `x₀` at time `t₀`. -/
noncomputable def quadOrbitFrom (cfg : AdamParams) (c : ℝ) (t₀ : ℕ) (x₀ : Fin 3 → ℝ) :
    ℕ → Fin 3 → ℝ
  | 0 => x₀
  | k + 1 => quadNonautonomousMap cfg c (t₀ + k) (quadOrbitFrom cfg c t₀ x₀ k)

@[simp, grind =]
theorem quadOrbitFrom_zero (cfg : AdamParams) (c : ℝ) (t₀ : ℕ) (x₀ : Fin 3 → ℝ) :
    quadOrbitFrom cfg c t₀ x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem quadOrbitFrom_succ (cfg : AdamParams) (c : ℝ) (t₀ : ℕ) (x₀ : Fin 3 → ℝ) (k : ℕ) :
    quadOrbitFrom cfg c t₀ x₀ (k + 1) =
      quadNonautonomousMap cfg c (t₀ + k) (quadOrbitFrom cfg c t₀ x₀ k) := rfl

/-! ### Explicit `ε = 0` 2-limit-cycle and Jacobians -/

/-- Explicit `ε = 0` 2-cycle first-moment coordinate `m̃`. -/
noncomputable def explicitCycleM (α β₁ c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (c * (β₁ - 1) ^ 2 * α / (β₁ + 1) ^ 2)

theorem explicitCycleM_def (α β₁ c : ℝ) :
    explicitCycleM α β₁ c = (1 / 2 : ℝ) * (c * (β₁ - 1) ^ 2 * α / (β₁ + 1) ^ 2) := rfl

/-- Explicit `ε = 0` 2-cycle second-moment coordinate `ṽ`. -/
noncomputable def explicitCycleV (α β₁ c : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (α ^ 2 * (β₁ ^ 2 - 2 * β₁ + 1) * c ^ 2 / (β₁ + 1) ^ 2)

theorem explicitCycleV_def (α β₁ c : ℝ) :
    explicitCycleV α β₁ c =
      (1 / 4 : ℝ) * (α ^ 2 * (β₁ ^ 2 - 2 * β₁ + 1) * c ^ 2 / (β₁ + 1) ^ 2) := rfl

/-- Explicit `ε = 0` 2-cycle weight coordinate `w̃`. -/
noncomputable def explicitCycleW (α β₁ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (α * (β₁ - 1) / (β₁ + 1))

theorem explicitCycleW_def (α β₁ : ℝ) :
    explicitCycleW α β₁ = (1 / 2 : ℝ) * (α * (β₁ - 1) / (β₁ + 1)) := rfl

/-- First point `x̃₁ = (m̃, ṽ, w̃)` of the explicit `ε = 0` 2-limit-cycle. -/
noncomputable def explicitCyclePt₁ (α β₁ c : ℝ) : Fin 3 → ℝ :=
  ![explicitCycleM α β₁ c, explicitCycleV α β₁ c, explicitCycleW α β₁]

/-- Second point `x̃₂ = (-m̃, ṽ, -w̃)` of the explicit `ε = 0` 2-limit-cycle. -/
noncomputable def explicitCyclePt₂ (α β₁ c : ℝ) : Fin 3 → ℝ :=
  ![-explicitCycleM α β₁ c, explicitCycleV α β₁ c, -explicitCycleW α β₁]

@[simp, grind =]
theorem explicitCyclePt₁_zero (α β₁ c : ℝ) :
    explicitCyclePt₁ α β₁ c 0 = explicitCycleM α β₁ c := rfl

@[simp, grind =]
theorem explicitCyclePt₁_one (α β₁ c : ℝ) :
    explicitCyclePt₁ α β₁ c 1 = explicitCycleV α β₁ c := rfl

@[simp, grind =]
theorem explicitCyclePt₁_two (α β₁ c : ℝ) :
    explicitCyclePt₁ α β₁ c 2 = explicitCycleW α β₁ := rfl

@[simp, grind =]
theorem explicitCyclePt₂_zero (α β₁ c : ℝ) :
    explicitCyclePt₂ α β₁ c 0 = -explicitCycleM α β₁ c := rfl

@[simp, grind =]
theorem explicitCyclePt₂_one (α β₁ c : ℝ) :
    explicitCyclePt₂ α β₁ c 1 = explicitCycleV α β₁ c := rfl

@[simp, grind =]
theorem explicitCyclePt₂_two (α β₁ c : ℝ) :
    explicitCyclePt₂ α β₁ c 2 = -explicitCycleW α β₁ := rfl

/-- Explicit `3 × 3` Jacobian matrix `D(T̄²)(x̃₁)` at `ε = 0` (Section 3, Step 2). -/
noncomputable def cycleJacobian (α β₁ β₂ c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(β₁ + 2) * β₁,
     2 * (β₁ + 1) * β₂ / (α * c),
     c * (β₁ - 1) * (β₁ + 2 * β₂ - 1);
     -2 * (β₂ - 1) * α * β₁ * c,
     3 * β₂ ^ 2 - 2 * β₂,
     2 * c ^ 2 * (β₁ - 1) * (β₁ + (3 / 2 : ℝ) * β₂ - (1 / 2 : ℝ)) * (β₂ - 1) * α / (β₁ + 1);
     2 * β₁ * (β₁ + 1) * (1 - β₁ - 2 * β₂) / (c * (β₁ - 1)),
     2 * (2 * β₁ + 3 * β₂ - 1) * (β₁ + 1) * β₂ / (c ^ 2 * α * (β₁ - 1)),
     2 * β₁ ^ 2 + (8 * β₂ - 6) * β₁ + 6 * β₂ ^ 2 - 6 * β₂ + 1]

/-- Reduced `3 × 3` Jacobian matrix `J₀(β₁, β₂)` independent of `α` and `c`, conjugate to
`cycleJacobian α β₁ β₂ c` via `similarityDiag α c`. -/
noncomputable def reducedCycleJacobian (β₁ β₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(β₁ + 2) * β₁,
     2 * (β₁ + 1) * β₂,
     (β₁ - 1) * (β₁ + 2 * β₂ - 1);
     -2 * (β₂ - 1) * β₁,
     3 * β₂ ^ 2 - 2 * β₂,
     2 * (β₁ - 1) * (β₁ + (3 / 2 : ℝ) * β₂ - (1 / 2 : ℝ)) * (β₂ - 1) / (β₁ + 1);
     2 * β₁ * (β₁ + 1) * (1 - β₁ - 2 * β₂) / (β₁ - 1),
     2 * (2 * β₁ + 3 * β₂ - 1) * (β₁ + 1) * β₂ / (β₁ - 1),
     2 * β₁ ^ 2 + (8 * β₂ - 6) * β₁ + 6 * β₂ ^ 2 - 6 * β₂ + 1]

/-- Similarity scaling matrix `diag(c, -α c ^ 2, 1)` relating `cycleJacobian` and
`reducedCycleJacobian`. -/
def similarityDiag (α c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![c, -(α * c ^ 2), 1]

/-- Contractive-linearization condition for the `ε = 0` 2-limit-cycle: there exist an invertible
change-of-basis matrix `W` and contraction factor `r < 1` such that `W⁻¹ * J₀(β₁, β₂) * W` has
`ℓ∞` operator norm at most `r`. Depends only on `(β₁, β₂)`. -/
def IsLocallyAttractiveCycle (β₁ β₂ : ℝ) : Prop :=
  ∃ (W : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ),
    IsUnit W.det ∧ r < 1 ∧
      ∀ i : Fin 3, ∑ j : Fin 3, |(W⁻¹ * reducedCycleJacobian β₁ β₂ * W) i j| ≤ r

/-! ### Step 3 exceptional curvature and local stability bound -/

/-- Exceptional curvature `ĉ(α, β₁, β₂)` defined in `\label{eq:cException}` (line 442). -/
noncomputable def exceptionalCurvature (α β₁ β₂ : ℝ) : ℝ :=
  2 * (β₁ ^ 2 * β₂ + 3 * β₁ * β₂ ^ 2 - 3 * β₁ * β₂ - 1) /
    (α * β₁ * (β₁ ^ 2 + 3 * β₁ * β₂ - 2 * β₁ + 3 * β₂ - 3))

theorem exceptionalCurvature_def (α β₁ β₂ : ℝ) :
    exceptionalCurvature α β₁ β₂ =
      2 * (β₁ ^ 2 * β₂ + 3 * β₁ * β₂ ^ 2 - 3 * β₁ * β₂ - 1) /
        (α * β₁ * (β₁ ^ 2 + 3 * β₁ * β₂ - 2 * β₁ + 3 * β₂ - 3)) :=
  rfl

/-- Hyperparameter stability inequality `\label{eq:Our_inequality}` (line 555):
`α * μ_max / √ε * (1 - β₁) < 2 β₁ + 2`. -/
noncomputable def SatisfiesLocalStabilityBound (cfg : AdamParams) (μMax : ℝ) : Prop :=
  cfg.lr * μMax / Real.sqrt cfg.eps * (1 - cfg.beta1) < 2 * cfg.beta1 + 2

theorem satisfiesLocalStabilityBound_def (cfg : AdamParams) (μMax : ℝ) :
    SatisfiesLocalStabilityBound cfg μMax =
      (cfg.lr * μMax / Real.sqrt cfg.eps * (1 - cfg.beta1) < 2 * cfg.beta1 + 2) :=
  rfl

/-- Bifurcation learning rate `α_Bifurcation` from Section 4 (line 642). -/
noncomputable def bifurcationLearningRate (β₁ ε μMax : ℝ) : ℝ :=
  (2 * β₁ + 2) * Real.sqrt ε / ((1 - β₁) * μMax)

theorem bifurcationLearningRate_def (β₁ ε μMax : ℝ) :
    bifurcationLearningRate β₁ ε μMax =
      (2 * β₁ + 2) * Real.sqrt ε / ((1 - β₁) * μMax) :=
  rfl

end Papers.arxiv_2210_02070
