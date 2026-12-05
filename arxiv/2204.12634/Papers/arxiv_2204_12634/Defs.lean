module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter A. Fisher, Anuradha M. Annaswamy,
   "Discrete-Time Adaptive Control of a Class of Nonlinear Systems Using High-Order Tuners",
   arXiv:2204.12634, https://arxiv.org/abs/2204.12634. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Topology.MetricSpace.Lipschitz
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.FirstOrder.HighOrderTuner.Basic

/-!
# Problem Setting and Adaptive Control Algorithms (`arXiv:2204.12634`)

Core definitions for the discrete-time nonlinear plant, reference model, certainty-equivalence
adaptive controller, equivalent algebraic error model, normalized loss functions, gradient descent
adaptive law, and high-order tuner adaptive law from Sections 2, 4, and 5 of Fisher and Annaswamy,
*Discrete-Time Adaptive Control of a Class of Nonlinear Systems Using High-Order Tuners*
(`arXiv:2204.12634`).

## Main declarations

- `plantStep`, `refStep`, `regressor`, `paramMatrix`, `thetaParam`, `thetaTilde`
- `certaintyControl`, `optimalControl`, `predictionError`, `normFactor`
- `lossFn`, `lossGrad`, `normLossFn`, `normLossGrad`, `causalLossGrad`
- `adaptiveControlLoop`, `adaptivePlantState`, `adaptiveRefState`, `adaptiveThetaHat`,
  `adaptiveAuxState`, `adaptiveStateError`, `adaptiveRegressor`, `adaptiveControlInput`,
  `adaptivePredictionError`, `adaptiveNormFactor`
- `gdAdaptStep`, `htAdaptStep`, `htSeqStep`, `htAlpha`

## Source correspondence

- `eqn:plant` (`2_problem_setting.tex:33`): `plantStep`
- `eqn:reference_model` (`2_problem_setting.tex:47`): `refStep`
- `eqn:optimal_feedback` (`2_problem_setting.tex:76`): `optimalControl`
- `eqn:feedback` (`2_problem_setting.tex:84`): `certaintyControl`
- `eqn:e` (`2_problem_setting.tex:88`): `adaptiveStateError`
- `eqn:Theta`, `eqn:Theta_star`, `eqn:Theta_tilde`, `eqn:phi` (`2_problem_setting.tex:102-105`):
  `thetaParam`, `thetaTilde`, `regressor`
- `eqn:prediction_error` (`2_problem_setting.tex:126`): `predictionError`
- `alg:adaptive_control` (`2_problem_setting.tex:135-154`): `adaptiveControlLoop`
- `eqn:loss_function`, `eqn:L_gradient`, `eqn:loss_normalized`, `eqn:N`, `eqn:f_gradient`,
  `eqn:gd_adaptive_law` (`4_gd_adaptive_control.tex:16-36`):
  `lossFn`, `lossGrad`, `normLossFn`, `normFactor`, `normLossGrad`, `gdAdaptStep`
- `alg:high_order_tuner`, `eqn:ht_Xi`, `eqn:ht_Theta_bar`, `eqn:ht_Theta`,
  `eqn:ht_L_gradient_k`, `eqn:ht_L_gradient_k+1` (`5_ht_adaptive_control.tex:24-56`):
  `causalLossGrad`, `htAdaptStep`, `htSeqStep`
- `eqn:ht_alpha` (`c_appendix.tex:168`): `htAlpha`

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_12634

open Matrix PaperLib

section ProblemSetting

/-- One step of the discrete-time nonlinear plant (`eqn:plant`):
`x_{p(k+1)} = A_p x_{pk} + B (∑ i, f_i(x_{pk}) • a_i + u_k)`. -/
def plantStep {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (Ap : Matrix n n ℝ) (B : Matrix n m ℝ) (a : p → EuclideanSpace ℝ m)
    (f : p → EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ n :=
  WithLp.toLp 2 (Ap *ᵥ x.ofLp + B *ᵥ ((∑ i : p, f i x • a i).ofLp + u.ofLp))

/-- Definitional unfolding of `plantStep`. -/
theorem plantStep_def {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (Ap : Matrix n n ℝ) (B : Matrix n m ℝ) (a : p → EuclideanSpace ℝ m)
    (f : p → EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    plantStep Ap B a f x u =
      WithLp.toLp 2 (Ap *ᵥ x.ofLp + B *ᵥ ((∑ i : p, f i x • a i).ofLp + u.ofLp)) := (rfl)

/-- One step of the Schur-stable reference model (`eqn:reference_model`):
`x_{m(k+1)} = A_m x_{mk} + B r_k`. -/
def refStep {n m : Type*} [Fintype n] [Fintype m]
    (Am : Matrix n n ℝ) (B : Matrix n m ℝ) (xm : EuclideanSpace ℝ n)
    (r : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (Am *ᵥ xm.ofLp + B *ᵥ r.ofLp)

/-- Definitional unfolding of `refStep`. -/
theorem refStep_def {n m : Type*} [Fintype n] [Fintype m]
    (Am : Matrix n n ℝ) (B : Matrix n m ℝ) (xm : EuclideanSpace ℝ n)
    (r : EuclideanSpace ℝ m) :
    refStep Am B xm r = WithLp.toLp 2 (Am *ᵥ xm.ofLp + B *ᵥ r.ofLp) := (rfl)

/-- Regressor vector `φ(x) = [xᵀ, -f₁(x), ..., -f_p(x)]ᵀ` in `EuclideanSpace ℝ (n ⊕ p)`
(`eqn:phi`). -/
def regressor {n p : Type*} (f : p → EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ (n ⊕ p) :=
  WithLp.toLp 2 (Sum.elim x.ofLp (fun i ↦ -f i x))

/-- Definitional unfolding of `regressor`. -/
theorem regressor_def {n p : Type*} (f : p → EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) :
    regressor f x = WithLp.toLp 2 (Sum.elim x.ofLp (fun i ↦ -f i x)) := (rfl)

@[simp]
theorem regressor_inl {n p : Type*} (f : p → EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n)
    (j : n) :
    (regressor f x).ofLp (Sum.inl j) = x.ofLp j := (rfl)

@[simp]
theorem regressor_inr {n p : Type*} (f : p → EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n)
    (i : p) :
    (regressor f x).ofLp (Sum.inr i) = -f i x := (rfl)

/-- Matrix whose `i`-th column is the vector `a i` (`Matrix m p ℝ`). -/
def paramMatrix {m p : Type*} (a : p → EuclideanSpace ℝ m) : Matrix m p ℝ :=
  Matrix.of fun j i ↦ (a i).ofLp j

/-- Definitional unfolding of `paramMatrix`. -/
theorem paramMatrix_def {m p : Type*} (a : p → EuclideanSpace ℝ m) :
    paramMatrix a = Matrix.of fun j i ↦ (a i).ofLp j := (rfl)

@[simp]
theorem paramMatrix_apply {m p : Type*} (a : p → EuclideanSpace ℝ m) (j : m) (i : p) :
    paramMatrix a j i = (a i).ofLp j := (rfl)

/-- Combined parameter matrix `Θ = [K, a₁, ..., a_p]` in `Matrix m (n ⊕ p) ℝ`
(`eqn:Theta`, `eqn:Theta_star`). -/
def thetaParam {n m p : Type*} (K : Matrix m n ℝ) (a : p → EuclideanSpace ℝ m) :
    Matrix m (n ⊕ p) ℝ :=
  Matrix.fromCols K (paramMatrix a)

/-- Definitional unfolding of `thetaParam`. -/
theorem thetaParam_def {n m p : Type*} (K : Matrix m n ℝ) (a : p → EuclideanSpace ℝ m) :
    thetaParam K a = Matrix.fromCols K (paramMatrix a) := (rfl)

@[simp]
theorem thetaParam_inl {n m p : Type*} (K : Matrix m n ℝ) (a : p → EuclideanSpace ℝ m)
    (r : m) (j : n) :
    thetaParam K a r (Sum.inl j) = K r j := (rfl)

@[simp]
theorem thetaParam_inr {n m p : Type*} (K : Matrix m n ℝ) (a : p → EuclideanSpace ℝ m)
    (r : m) (i : p) :
    thetaParam K a r (Sum.inr i) = (a i).ofLp r := (rfl)

/-- Parameter error matrix `Θ̃ = Θ̂ - Θ_*` (`eqn:Theta_tilde`). -/
def thetaTilde {n m p : Type*} (thetaHat thetaStar : Matrix m (n ⊕ p) ℝ) :
    Matrix m (n ⊕ p) ℝ :=
  thetaHat - thetaStar

/-- Definitional unfolding of `thetaTilde`. -/
theorem thetaTilde_def {n m p : Type*} (thetaHat thetaStar : Matrix m (n ⊕ p) ℝ) :
    thetaTilde thetaHat thetaStar = thetaHat - thetaStar := (rfl)

/-- Ideal feedback-linearizing control law `u = K_* x + r - ∑ i, f_i(x) • a_i`
(`eqn:optimal_feedback`). -/
def optimalControl {n m p : Type*} [Fintype n] [Fintype p]
    (KStar : Matrix m n ℝ) (a : p → EuclideanSpace ℝ m)
    (f : p → EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) (r : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ m :=
  WithLp.toLp 2 (KStar *ᵥ x.ofLp) + r - ∑ i : p, f i x • a i

/-- Definitional unfolding of `optimalControl`. -/
theorem optimalControl_def {n m p : Type*} [Fintype n] [Fintype p]
    (KStar : Matrix m n ℝ) (a : p → EuclideanSpace ℝ m)
    (f : p → EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) (r : EuclideanSpace ℝ m) :
    optimalControl KStar a f x r =
      WithLp.toLp 2 (KStar *ᵥ x.ofLp) + r - ∑ i : p, f i x • a i := (rfl)

/-- Certainty-equivalence adaptive control input `u = K̂ x + r - ∑ i, f_i(x) • â_i`
(`eqn:feedback`). -/
def certaintyControl {n m p : Type*} [Fintype n] [Fintype p]
    (Khat : Matrix m n ℝ) (ahat : p → EuclideanSpace ℝ m)
    (f : p → EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) (r : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ m :=
  WithLp.toLp 2 (Khat *ᵥ x.ofLp) + r - ∑ i : p, f i x • ahat i

/-- Definitional unfolding of `certaintyControl`. -/
theorem certaintyControl_def {n m p : Type*} [Fintype n] [Fintype p]
    (Khat : Matrix m n ℝ) (ahat : p → EuclideanSpace ℝ m)
    (f : p → EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) (r : EuclideanSpace ℝ m) :
    certaintyControl Khat ahat f x r =
      WithLp.toLp 2 (Khat *ᵥ x.ofLp) + r - ∑ i : p, f i x • ahat i := (rfl)

/-- Prediction error `ε_{k+1} = (Bᵀ B)⁻¹ Bᵀ (e_{k+1} - A_m e_k)` (`eqn:prediction_error`). -/
def predictionError {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (Am : Matrix n n ℝ)
    (e eNext : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ (eNext.ofLp - Am *ᵥ e.ofLp))

/-- Definitional unfolding of `predictionError`. -/
theorem predictionError_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (Am : Matrix n n ℝ)
    (e eNext : EuclideanSpace ℝ n) :
    predictionError B Am e eNext =
      WithLp.toLp 2 (((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ (eNext.ofLp - Am *ᵥ e.ofLp)) := (rfl)

end ProblemSetting

section LossAndUpdates

/-- Normalization factor `N_k = max μ ‖φ_k‖²` (`eqn:N`). -/
def normFactor {n p : Type*} [Fintype n] [Fintype p]
    (mu : ℝ) (phi : EuclideanSpace ℝ (n ⊕ p)) : ℝ :=
  max mu (‖phi‖ ^ 2)

/-- Definitional unfolding of `normFactor`. -/
theorem normFactor_def {n p : Type*} [Fintype n] [Fintype p]
    (mu : ℝ) (phi : EuclideanSpace ℝ (n ⊕ p)) :
    normFactor mu phi = max mu (‖phi‖ ^ 2) := (rfl)

/-- Quadratic regression loss `L_k(Θ̂) = ½ ‖(Θ̂ - Θ_*) φ_k‖²` (`eqn:loss_function`). -/
def lossFn {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (thetaStar : Matrix m (n ⊕ p) ℝ) (phi : EuclideanSpace ℝ (n ⊕ p))
    (thetaHat : Matrix m (n ⊕ p) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 ((thetaHat - thetaStar) *ᵥ phi.ofLp)‖ ^ 2

/-- Definitional unfolding of `lossFn`. -/
theorem lossFn_def {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (thetaStar : Matrix m (n ⊕ p) ℝ) (phi : EuclideanSpace ℝ (n ⊕ p))
    (thetaHat : Matrix m (n ⊕ p) ℝ) :
    lossFn thetaStar phi thetaHat =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 ((thetaHat - thetaStar) *ᵥ phi.ofLp)‖ ^ 2 := (rfl)

/-- Gradient of `L_k` at `Θ̂`: `∇L_k(Θ̂) = ((Θ̂ - Θ_*) φ_k) φ_kᵀ` (`eqn:L_gradient`). -/
def lossGrad {n m p : Type*} [Fintype n] [Fintype p]
    (thetaStar : Matrix m (n ⊕ p) ℝ) (phi : EuclideanSpace ℝ (n ⊕ p))
    (thetaHat : Matrix m (n ⊕ p) ℝ) : Matrix m (n ⊕ p) ℝ :=
  Matrix.vecMulVec ((thetaHat - thetaStar) *ᵥ phi.ofLp) phi.ofLp

/-- Definitional unfolding of `lossGrad`. -/
theorem lossGrad_def {n m p : Type*} [Fintype n] [Fintype p]
    (thetaStar : Matrix m (n ⊕ p) ℝ) (phi : EuclideanSpace ℝ (n ⊕ p))
    (thetaHat : Matrix m (n ⊕ p) ℝ) :
    lossGrad thetaStar phi thetaHat =
      Matrix.vecMulVec ((thetaHat - thetaStar) *ᵥ phi.ofLp) phi.ofLp := (rfl)

/-- Normalized loss `f̄_k(Θ̂) = L_k(Θ̂) / N_k` (`eqn:loss_normalized`). -/
def normLossFn {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (mu : ℝ) (thetaStar : Matrix m (n ⊕ p) ℝ) (phi : EuclideanSpace ℝ (n ⊕ p))
    (thetaHat : Matrix m (n ⊕ p) ℝ) : ℝ :=
  lossFn thetaStar phi thetaHat / normFactor mu phi

/-- Definitional unfolding of `normLossFn`. -/
theorem normLossFn_def {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (mu : ℝ) (thetaStar : Matrix m (n ⊕ p) ℝ)
    (phi : EuclideanSpace ℝ (n ⊕ p)) (thetaHat : Matrix m (n ⊕ p) ℝ) :
    normLossFn mu thetaStar phi thetaHat =
      lossFn thetaStar phi thetaHat / normFactor mu phi := (rfl)

/-- Normalized gradient `∇f̄_k(Θ̂) = (1 / N_k) ∇L_k(Θ̂)` (`eqn:f_gradient`). -/
def normLossGrad {n m p : Type*} [Fintype n] [Fintype p]
    (mu : ℝ) (thetaStar : Matrix m (n ⊕ p) ℝ) (phi : EuclideanSpace ℝ (n ⊕ p))
    (thetaHat : Matrix m (n ⊕ p) ℝ) : Matrix m (n ⊕ p) ℝ :=
  (normFactor mu phi)⁻¹ • lossGrad thetaStar phi thetaHat

/-- Definitional unfolding of `normLossGrad`. -/
theorem normLossGrad_def {n m p : Type*} [Fintype n] [Fintype p]
    (mu : ℝ) (thetaStar : Matrix m (n ⊕ p) ℝ)
    (phi : EuclideanSpace ℝ (n ⊕ p)) (thetaHat : Matrix m (n ⊕ p) ℝ) :
    normLossGrad mu thetaStar phi thetaHat =
      (normFactor mu phi)⁻¹ • lossGrad thetaStar phi thetaHat := (rfl)

/-- Causal gradient evaluator using only `(Θ̂_k, φ_k, ε_{k+1})` without `Θ_*`:
`∇L_k(Θ) = ((Θ - Θ̂_k) φ_k + ε_{k+1}) φ_kᵀ` (`alg:high_order_tuner`, `eqn:ht_L_gradient_k+1`). -/
def causalLossGrad {n m p : Type*} [Fintype n] [Fintype p]
    (thetaHat : Matrix m (n ⊕ p) ℝ) (phi : EuclideanSpace ℝ (n ⊕ p))
    (eps : EuclideanSpace ℝ m) (theta : Matrix m (n ⊕ p) ℝ) : Matrix m (n ⊕ p) ℝ :=
  Matrix.vecMulVec ((theta - thetaHat) *ᵥ phi.ofLp + eps.ofLp) phi.ofLp

/-- Definitional unfolding of `causalLossGrad`. -/
theorem causalLossGrad_def {n m p : Type*} [Fintype n] [Fintype p]
    (thetaHat : Matrix m (n ⊕ p) ℝ) (phi : EuclideanSpace ℝ (n ⊕ p))
    (eps : EuclideanSpace ℝ m) (theta : Matrix m (n ⊕ p) ℝ) :
    causalLossGrad thetaHat phi eps theta =
      Matrix.vecMulVec ((theta - thetaHat) *ᵥ phi.ofLp + eps.ofLp) phi.ofLp := (rfl)

@[simp]
theorem causalLossGrad_self {n m p : Type*} [Fintype n] [Fintype p]
    (thetaHat : Matrix m (n ⊕ p) ℝ) (phi : EuclideanSpace ℝ (n ⊕ p))
    (eps : EuclideanSpace ℝ m) :
    causalLossGrad thetaHat phi eps thetaHat = Matrix.vecMulVec eps.ofLp phi.ofLp := by
  simp [causalLossGrad_def]

section AdaptiveLoop

variable {n m p S : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype p]

/-- General direct adaptive control loop (`alg:adaptive_control`), advancing the tuple
`(x_{pk}, x_{mk}, Θ̂_k, s_k)` with an arbitrary causal parameter-update routine `adapt`. -/
def adaptiveControlLoop (Ap : Matrix n n ℝ) (B : Matrix n m ℝ)
    (a : p → EuclideanSpace ℝ m) (f : p → EuclideanSpace ℝ n → ℝ)
    (Am : Matrix n n ℝ) (r : ℕ → EuclideanSpace ℝ m)
    (adapt : ℕ → S → Matrix m (n ⊕ p) ℝ → EuclideanSpace ℝ (n ⊕ p) → EuclideanSpace ℝ m →
      S × Matrix m (n ⊕ p) ℝ)
    (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ : Matrix m (n ⊕ p) ℝ) (s₀ : S) :
    ℕ → EuclideanSpace ℝ n × EuclideanSpace ℝ n × Matrix m (n ⊕ p) ℝ × S
  | 0 => (xp₀, xm₀, theta₀, s₀)
  | k + 1 =>
    let cur := adaptiveControlLoop Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k
    let xpk := cur.1
    let xmk := cur.2.1
    let thetaHatk := cur.2.2.1
    let sk := cur.2.2.2
    let phik := regressor f xpk
    let uk := WithLp.toLp 2 (thetaHatk *ᵥ phik.ofLp) + r k
    let xpNext := plantStep Ap B a f xpk uk
    let xmNext := refStep Am B xmk (r k)
    let ek := xpk - xmk
    let eNext := xpNext - xmNext
    let epsNext := predictionError B Am ek eNext
    let upd := adapt k sk thetaHatk phik epsNext
    (xpNext, xmNext, upd.2, upd.1)

/-- Plant state `x_{pk}` generated by `adaptiveControlLoop`. -/
def adaptivePlantState (Ap : Matrix n n ℝ) (B : Matrix n m ℝ)
    (a : p → EuclideanSpace ℝ m) (f : p → EuclideanSpace ℝ n → ℝ)
    (Am : Matrix n n ℝ) (r : ℕ → EuclideanSpace ℝ m)
    (adapt : ℕ → S → Matrix m (n ⊕ p) ℝ → EuclideanSpace ℝ (n ⊕ p) → EuclideanSpace ℝ m →
      S × Matrix m (n ⊕ p) ℝ)
    (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ : Matrix m (n ⊕ p) ℝ) (s₀ : S) (k : ℕ) :
    EuclideanSpace ℝ n :=
  (adaptiveControlLoop Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).1

/-- Reference state `x_{mk}` generated by `adaptiveControlLoop`. -/
def adaptiveRefState (Ap : Matrix n n ℝ) (B : Matrix n m ℝ)
    (a : p → EuclideanSpace ℝ m) (f : p → EuclideanSpace ℝ n → ℝ)
    (Am : Matrix n n ℝ) (r : ℕ → EuclideanSpace ℝ m)
    (adapt : ℕ → S → Matrix m (n ⊕ p) ℝ → EuclideanSpace ℝ (n ⊕ p) → EuclideanSpace ℝ m →
      S × Matrix m (n ⊕ p) ℝ)
    (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ : Matrix m (n ⊕ p) ℝ) (s₀ : S) (k : ℕ) :
    EuclideanSpace ℝ n :=
  (adaptiveControlLoop Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).2.1

/-- Parameter estimate `Θ̂_k` generated by `adaptiveControlLoop`. -/
def adaptiveThetaHat (Ap : Matrix n n ℝ) (B : Matrix n m ℝ)
    (a : p → EuclideanSpace ℝ m) (f : p → EuclideanSpace ℝ n → ℝ)
    (Am : Matrix n n ℝ) (r : ℕ → EuclideanSpace ℝ m)
    (adapt : ℕ → S → Matrix m (n ⊕ p) ℝ → EuclideanSpace ℝ (n ⊕ p) → EuclideanSpace ℝ m →
      S × Matrix m (n ⊕ p) ℝ)
    (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ : Matrix m (n ⊕ p) ℝ) (s₀ : S) (k : ℕ) :
    Matrix m (n ⊕ p) ℝ :=
  (adaptiveControlLoop Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).2.2.1

/-- Auxiliary adaptive state `s_k` generated by `adaptiveControlLoop`. -/
def adaptiveAuxState (Ap : Matrix n n ℝ) (B : Matrix n m ℝ)
    (a : p → EuclideanSpace ℝ m) (f : p → EuclideanSpace ℝ n → ℝ)
    (Am : Matrix n n ℝ) (r : ℕ → EuclideanSpace ℝ m)
    (adapt : ℕ → S → Matrix m (n ⊕ p) ℝ → EuclideanSpace ℝ (n ⊕ p) → EuclideanSpace ℝ m →
      S × Matrix m (n ⊕ p) ℝ)
    (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ : Matrix m (n ⊕ p) ℝ) (s₀ : S) (k : ℕ) : S :=
  (adaptiveControlLoop Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).2.2.2

/-- Tracking error `e_k = x_{pk} - x_{mk}` (`eqn:e`). -/
def adaptiveStateError (Ap : Matrix n n ℝ) (B : Matrix n m ℝ)
    (a : p → EuclideanSpace ℝ m) (f : p → EuclideanSpace ℝ n → ℝ)
    (Am : Matrix n n ℝ) (r : ℕ → EuclideanSpace ℝ m)
    (adapt : ℕ → S → Matrix m (n ⊕ p) ℝ → EuclideanSpace ℝ (n ⊕ p) → EuclideanSpace ℝ m →
      S × Matrix m (n ⊕ p) ℝ)
    (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ : Matrix m (n ⊕ p) ℝ) (s₀ : S) (k : ℕ) :
    EuclideanSpace ℝ n :=
  adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k -
    adaptiveRefState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k

/-- Regressor `φ_k = regressor f x_{pk}` along `adaptiveControlLoop`. -/
def adaptiveRegressor (Ap : Matrix n n ℝ) (B : Matrix n m ℝ)
    (a : p → EuclideanSpace ℝ m) (f : p → EuclideanSpace ℝ n → ℝ)
    (Am : Matrix n n ℝ) (r : ℕ → EuclideanSpace ℝ m)
    (adapt : ℕ → S → Matrix m (n ⊕ p) ℝ → EuclideanSpace ℝ (n ⊕ p) → EuclideanSpace ℝ m →
      S × Matrix m (n ⊕ p) ℝ)
    (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ : Matrix m (n ⊕ p) ℝ) (s₀ : S) (k : ℕ) :
    EuclideanSpace ℝ (n ⊕ p) :=
  regressor f (adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)

/-- Control input `u_k = Θ̂_k φ_k + r_k` applied in Algorithm 1 (`alg:adaptive_control`). -/
def adaptiveControlInput (Ap : Matrix n n ℝ) (B : Matrix n m ℝ)
    (a : p → EuclideanSpace ℝ m) (f : p → EuclideanSpace ℝ n → ℝ)
    (Am : Matrix n n ℝ) (r : ℕ → EuclideanSpace ℝ m)
    (adapt : ℕ → S → Matrix m (n ⊕ p) ℝ → EuclideanSpace ℝ (n ⊕ p) → EuclideanSpace ℝ m →
      S × Matrix m (n ⊕ p) ℝ)
    (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ : Matrix m (n ⊕ p) ℝ) (s₀ : S) (k : ℕ) :
    EuclideanSpace ℝ m :=
  WithLp.toLp 2
    ((adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k) *ᵥ
      (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).ofLp) + r k

/-- Prediction error `ε_{k+1}` computed at step `k` of `adaptiveControlLoop`
(`eqn:prediction_error`). -/
def adaptivePredictionError (Ap : Matrix n n ℝ) (B : Matrix n m ℝ)
    (a : p → EuclideanSpace ℝ m) (f : p → EuclideanSpace ℝ n → ℝ)
    (Am : Matrix n n ℝ) (r : ℕ → EuclideanSpace ℝ m)
    (adapt : ℕ → S → Matrix m (n ⊕ p) ℝ → EuclideanSpace ℝ (n ⊕ p) → EuclideanSpace ℝ m →
      S × Matrix m (n ⊕ p) ℝ)
    (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ : Matrix m (n ⊕ p) ℝ) (s₀ : S) (k : ℕ) :
    EuclideanSpace ℝ m :=
  predictionError B Am
    (adaptiveStateError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
    (adaptiveStateError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ (k + 1))

/-- Normalization factor `N_k = max μ ‖φ_k‖²` along `adaptiveControlLoop`. -/
def adaptiveNormFactor (Ap : Matrix n n ℝ) (B : Matrix n m ℝ)
    (a : p → EuclideanSpace ℝ m) (f : p → EuclideanSpace ℝ n → ℝ)
    (Am : Matrix n n ℝ) (r : ℕ → EuclideanSpace ℝ m)
    (adapt : ℕ → S → Matrix m (n ⊕ p) ℝ → EuclideanSpace ℝ (n ⊕ p) → EuclideanSpace ℝ m →
      S × Matrix m (n ⊕ p) ℝ)
    (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ : Matrix m (n ⊕ p) ℝ) (s₀ : S) (mu : ℝ) (k : ℕ) :
    ℝ :=
  normFactor mu (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)

variable (Ap : Matrix n n ℝ) (B : Matrix n m ℝ) (a : p → EuclideanSpace ℝ m)
  (f : p → EuclideanSpace ℝ n → ℝ) (Am : Matrix n n ℝ) (r : ℕ → EuclideanSpace ℝ m)
  (adapt : ℕ → S → Matrix m (n ⊕ p) ℝ → EuclideanSpace ℝ (n ⊕ p) → EuclideanSpace ℝ m →
    S × Matrix m (n ⊕ p) ℝ)
  (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ : Matrix m (n ⊕ p) ℝ) (s₀ : S)

theorem adaptivePlantState_def (k : ℕ) :
    adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k =
      (adaptiveControlLoop Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).1 := (rfl)

theorem adaptiveRefState_def (k : ℕ) :
    adaptiveRefState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k =
      (adaptiveControlLoop Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).2.1 := (rfl)

theorem adaptiveThetaHat_def (k : ℕ) :
    adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k =
      (adaptiveControlLoop Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).2.2.1 := (rfl)

theorem adaptiveAuxState_def (k : ℕ) :
    adaptiveAuxState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k =
      (adaptiveControlLoop Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).2.2.2 := (rfl)

theorem adaptiveStateError_def (k : ℕ) :
    adaptiveStateError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k =
      adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k -
        adaptiveRefState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k := (rfl)

theorem adaptiveRegressor_def (k : ℕ) :
    adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k =
      regressor f (adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k) := (rfl)

theorem adaptiveControlInput_def (k : ℕ) :
    adaptiveControlInput Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k =
      WithLp.toLp 2
        ((adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k) *ᵥ
          (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).ofLp) + r k := (rfl)

theorem adaptivePredictionError_def (k : ℕ) :
    adaptivePredictionError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k =
      predictionError B Am
        (adaptiveStateError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
        (adaptiveStateError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ (k + 1)) := (rfl)

theorem adaptiveNormFactor_def (mu : ℝ) (k : ℕ) :
    adaptiveNormFactor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ mu k =
      normFactor mu (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k) := (rfl)

@[simp]
theorem adaptivePlantState_zero :
    adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ 0 = xp₀ := (rfl)

@[simp]
theorem adaptiveRefState_zero :
    adaptiveRefState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ 0 = xm₀ := (rfl)

@[simp]
theorem adaptiveThetaHat_zero :
    adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ 0 = theta₀ := (rfl)

@[simp]
theorem adaptiveAuxState_zero :
    adaptiveAuxState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ 0 = s₀ := (rfl)

@[simp]
theorem adaptivePlantState_succ (k : ℕ) :
    adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ (k + 1) =
      plantStep Ap B a f
        (adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
        (adaptiveControlInput Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k) := (rfl)

@[simp]
theorem adaptiveRefState_succ (k : ℕ) :
    adaptiveRefState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ (k + 1) =
      refStep Am B (adaptiveRefState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k) (r k) := (rfl)

@[simp]
theorem adaptiveThetaHat_succ (k : ℕ) :
    adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ (k + 1) =
      (adapt k (adaptiveAuxState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
        (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
        (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
        (adaptivePredictionError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)).2 := (rfl)

@[simp]
theorem adaptiveAuxState_succ (k : ℕ) :
    adaptiveAuxState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ (k + 1) =
      (adapt k (adaptiveAuxState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
        (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
        (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
        (adaptivePredictionError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)).1 := (rfl)

end AdaptiveLoop

/-- Normalized gradient descent adaptive law (`eqn:gd_adaptive_law`):
`Θ̂_{k+1} = Θ̂_k - (γ / N_k) ε_{k+1} φ_kᵀ`. -/
def gdAdaptStep {n p m : Type*} [Fintype n] [Fintype p]
    (mu gamma : ℝ) (_k : ℕ) (_s : Unit) (thetaHat : Matrix m (n ⊕ p) ℝ)
    (phi : EuclideanSpace ℝ (n ⊕ p)) (eps : EuclideanSpace ℝ m) :
    Unit × Matrix m (n ⊕ p) ℝ :=
  ((), thetaHat - (gamma / normFactor mu phi) • Matrix.vecMulVec eps.ofLp phi.ofLp)

/-- Definitional unfolding of `gdAdaptStep`. -/
theorem gdAdaptStep_def {n p m : Type*} [Fintype n] [Fintype p]
    (mu gamma : ℝ) (k : ℕ) (s : Unit) (thetaHat : Matrix m (n ⊕ p) ℝ)
    (phi : EuclideanSpace ℝ (n ⊕ p)) (eps : EuclideanSpace ℝ m) :
    gdAdaptStep mu gamma k s thetaHat phi eps =
      ((), thetaHat - (gamma / normFactor mu phi) • Matrix.vecMulVec eps.ofLp phi.ofLp) := (rfl)

@[simp]
theorem gdAdaptStep_snd {n p m : Type*} [Fintype n] [Fintype p]
    (mu gamma : ℝ) (k : ℕ) (s : Unit) (thetaHat : Matrix m (n ⊕ p) ℝ)
    (phi : EuclideanSpace ℝ (n ⊕ p)) (eps : EuclideanSpace ℝ m) :
    (gdAdaptStep mu gamma k s thetaHat phi eps).2 =
      thetaHat - (gamma / normFactor mu phi) • Matrix.vecMulVec eps.ofLp phi.ofLp := (rfl)

/-- Single-step High-Order Tuner update (`eqn:ht_Xi`-`eqn:ht_Theta`) formulated via
`Optimization.htStep` on causal gradient `causalLossGrad`, returning `(Ξ̂_{k+1}, Θ̂_{k+1})`. -/
def htSeqStep {n p m : Type*} [Fintype n] [Fintype p]
    (mu beta gamma : ℝ) (xi thetaHat : Matrix m (n ⊕ p) ℝ)
    (phi : EuclideanSpace ℝ (n ⊕ p)) (eps : EuclideanSpace ℝ m) :
    Matrix m (n ⊕ p) ℝ × Matrix m (n ⊕ p) ℝ :=
  let step := Optimization.htStep (causalLossGrad thetaHat phi eps) (normFactor mu phi)
    beta gamma (thetaHat, xi)
  (step.2, step.1)

/-- Definitional unfolding of `htSeqStep`. -/
theorem htSeqStep_def {n p m : Type*} [Fintype n] [Fintype p]
    (mu beta gamma : ℝ) (xi thetaHat : Matrix m (n ⊕ p) ℝ)
    (phi : EuclideanSpace ℝ (n ⊕ p)) (eps : EuclideanSpace ℝ m) :
    htSeqStep mu beta gamma xi thetaHat phi eps =
      let step := Optimization.htStep (causalLossGrad thetaHat phi eps) (normFactor mu phi)
        beta gamma (thetaHat, xi)
      (step.2, step.1) := (rfl)

/-- Algorithm 2 (`alg:high_order_tuner`): High-Order Tuner adaptive law for
`adaptiveControlLoop`, setting `Ξ̂₀ = Θ̂₀` at `k = 0`. -/
def htAdaptStep {n p m : Type*} [Fintype n] [Fintype p]
    (mu beta gamma : ℝ) (k : ℕ) (xi thetaHat : Matrix m (n ⊕ p) ℝ)
    (phi : EuclideanSpace ℝ (n ⊕ p)) (eps : EuclideanSpace ℝ m) :
    Matrix m (n ⊕ p) ℝ × Matrix m (n ⊕ p) ℝ :=
  let xiCurr := if k = 0 then thetaHat else xi
  htSeqStep mu beta gamma xiCurr thetaHat phi eps

/-- Definitional unfolding of `htAdaptStep`. -/
theorem htAdaptStep_def {n p m : Type*} [Fintype n] [Fintype p]
    (mu beta gamma : ℝ) (k : ℕ) (xi thetaHat : Matrix m (n ⊕ p) ℝ)
    (phi : EuclideanSpace ℝ (n ⊕ p)) (eps : EuclideanSpace ℝ m) :
    htAdaptStep mu beta gamma k xi thetaHat phi eps =
      let xiCurr := if k = 0 then thetaHat else xi
      htSeqStep mu beta gamma xiCurr thetaHat phi eps := (rfl)

/-- Hyperparameter margin `α` from `eqn:ht_alpha` (`c_appendix.tex:168`):
`α = 2(1 - γ) - γ(2 - 3β)² / (β(2 - (1 + γ²)β))`. -/
def htAlpha (beta gamma : ℝ) : ℝ :=
  2 * (1 - gamma) - gamma * (2 - 3 * beta) ^ 2 / (beta * (2 - (1 + gamma ^ 2) * beta))

/-- Definitional unfolding of `htAlpha`. -/
theorem htAlpha_def (beta gamma : ℝ) :
    htAlpha beta gamma =
      2 * (1 - gamma) - gamma * (2 - 3 * beta) ^ 2 / (beta * (2 - (1 + gamma ^ 2) * beta)) :=
  (rfl)

end LossAndUpdates

end Papers.arxiv_2204_12634
