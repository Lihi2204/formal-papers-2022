module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Jacek Gondzio, "Proximal
   stabilized Interior Point Methods for quadratic programming and low-frequency-updates
   preconditioning techniques", arXiv:2205.01775v1, https://arxiv.org/abs/2205.01775. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2205_01775.ConvexFormulation

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Primal–Dual Interior-Point Method: Polynomial Convergence and Warm-Starting

Formalization of the central-path neighborhood analysis, uniform step-size lower bound, polynomial
iteration complexity of Algorithm 2, and PS-IPM warm-starting bounds of Section 3
(`\label{sec:PD_REG_IPM}`) of Cipolla and Gondzio (`arXiv:2205.01775v1`) under standard Lean
axioms, companion to `Papers/arxiv_2205_01775/PrimalDualIPM.lean`:

1. **Central-path neighborhood $\mathcal{N}_k$, rescaling bridge, and line-search step**:
   infeasible regularized neighborhood (`InRegCentralPathNbhd`), equivalence with the unscaled
   total-complementarity thresholds (`inRegCentralPathNbhd_iff_unscaled`), trial point
   (`ipmTrialPoint`), valid Armijo step (`IsValidIPMStep`, `validIPMStepSet`), residual and
   complementarity update identities (`ipmTrialPoint_primalResidual`, `ipmTrialPoint_dualResidual`,
   `ipmTrialPoint_comp_apply`, `ipmTrialPoint_inner_comp`), and existence of positive stepsizes in
   $\mathcal{N}_k$ (`exists_pos_validIPMStep_in_nbhd`).
2. **Uniform step-size lower bound and polynomial convergence of Algorithm 2**:
   explicit uniform quadratic error bound (`regIPMQuadBound`) and uniform positive step-size lower
   bound (`regIPMMinStepsize`, `regIPMMinStepsize_pos`), uniform step validity on
   $[0, \alpha_{\min}]$ (`validIPMStep_of_le_regIPMMinStepsize`), existence of the maximum valid
   stepsize $\alpha_{\max} \in [\alpha_{\min}, 1]$ (`exists_isGreatest_validIPMStep`), and
   unconditional $O(d(1 + \langle x_0, s_0 \rangle) \log(\langle x_0, s_0 \rangle / \varepsilon))$
   polynomial iteration complexity and geometric convergence (`regIPM_polynomial_convergence`),
   plus a 1D counterexample to the literal omission of $+\mathbf{g}$ in the printed
   dual-residual bound of $\mathcal{N}_k$ (`exists_counterexample_nbhd_missing_g`).
3. **PS-IPM warm-starting bounds**: metric-norm and Euclidean-norm warm-starting inequalities
   (`warmStarting_metricNorm_bound`, `warmStarting_euclidean_bound`) and asymptotic vanishing of
   proximal residuals (`tendsto_proxResidual_zero_of_step_and_inexact_tendsto`).

## Source correspondence

- `Reg_Aug_IPM.tex`, Section 3 (`\label{alg:IPM}`, lines 596–652): `InRegCentralPathNbhd`,
  `inRegCentralPathNbhd_iff_unscaled`, `ipmTrialPoint`, `IsValidIPMStep`, `validIPMStepSet`,
  `ipmTrialPoint_primalResidual`, `ipmTrialPoint_dualResidual`, `ipmTrialPoint_comp_apply`,
  `ipmTrialPoint_inner_comp`, `exists_pos_validIPMStep_in_nbhd`, `regIPMQuadBound`,
  `regIPMMinStepsize`, `validIPMStep_of_le_regIPMMinStepsize`, `exists_isGreatest_validIPMStep`,
  `regIPM_polynomial_convergence`, `exists_counterexample_nbhd_missing_g`.
- `Reg_Aug_IPM.tex`, Section 3.1 (`\eqref{eq:warm_starting}`, lines 688–701):
  `warmStarting_metricNorm_bound`, `warmStarting_euclidean_bound`,
  `tendsto_proxResidual_zero_of_step_and_inexact_tendsto`.

## Formalization notes

- In the displayed definition of $\mathcal{N}_k(\bar{\gamma}, \underline{\gamma}, \gamma_p,
  \gamma_d)$ (`Reg_Aug_IPM.tex`, line 603), the dual-residual bound writes
  $\|Q\mathbf{x} + \rho(\mathbf{x} - \mathbf{x}_k) - A^T\mathbf{y} - \mathbf{s}\| \le \gamma_d
  \mathbf{x}^T\mathbf{s}$, writing $Q$ for $H$ and omitting the linear objective term $+\mathbf{g}$
  from the dual residual $\xi_d$ of `\eqref{eq:KKT_map}`. When $\mathbf{g} \neq 0$, exact
  regularized central-path points violate the literal $+\mathbf{g}$-free inequality as
  $\mathbf{x}^T\mathbf{s} \to 0$ (`exists_counterexample_nbhd_missing_g`); `InRegCentralPathNbhd`
  restores $+\mathbf{g}$ (while `inRegCentralPathNbhd_iff_unscaled` bridges the $\mu$-scaled and
  $\mathbf{x}^T\mathbf{s}$-scaled centrality thresholds of line 601 via $\gamma = d \cdot
  \gamma_{\mathrm{lit}}$).
-/

public section

namespace Papers.arxiv_2205_01775

open Filter InnerProductSpace Matrix Set Topology

/-! ### 1. Central-Path Neighborhood $\mathcal{N}_k$, Line-Search Step, and Polynomial Decay -/

section CentralPathNeighborhood

/-- Regularized infeasible central-path neighborhood
$\mathcal{N}_k(\bar{\gamma}, \underline{\gamma}, \gamma_p, \gamma_d)$. -/
def InRegCentralPathNbhd {d m : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (g : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ δ : ℝ) (xk : EuclideanSpace ℝ (Fin d))
    (yk : EuclideanSpace ℝ (Fin m)) (gammaBar gammaUnder gammaP gammaD : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin m))
    (s : EuclideanSpace ℝ (Fin d)) : Prop :=
  let μ : ℝ := if d = 0 then 0 else ⟪x, s⟫_ℝ / (d : ℝ)
  (∀ i : Fin d, gammaUnder * μ ≤ x i * s i ∧ x i * s i ≤ gammaBar * μ) ∧
  ‖A.toEuclideanLin x + δ • (y - yk) - b‖ ≤ gammaP * ⟪x, s⟫_ℝ ∧
  ‖(H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y - s‖ ≤
    gammaD * ⟪x, s⟫_ℝ

/-- Definitional unfolding of `InRegCentralPathNbhd`. -/
theorem inRegCentralPathNbhd_def {d m : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (g : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ δ : ℝ) (xk : EuclideanSpace ℝ (Fin d))
    (yk : EuclideanSpace ℝ (Fin m)) (gammaBar gammaUnder gammaP gammaD : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin m))
    (s : EuclideanSpace ℝ (Fin d)) :
    InRegCentralPathNbhd H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD x y s =
      (let μ : ℝ := if d = 0 then 0 else ⟪x, s⟫_ℝ / (d : ℝ)
       (∀ i : Fin d, gammaUnder * μ ≤ x i * s i ∧ x i * s i ≤ gammaBar * μ) ∧
       ‖A.toEuclideanLin x + δ • (y - yk) - b‖ ≤ gammaP * ⟪x, s⟫_ℝ ∧
       ‖(H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y - s‖ ≤
         gammaD * ⟪x, s⟫_ℝ) := by rfl

/-- Logical characterization of `InRegCentralPathNbhd`. -/
@[simp, grind =]
theorem inRegCentralPathNbhd_iff {d m : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} {g : EuclideanSpace ℝ (Fin d)} {A : Matrix (Fin m) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ρ δ : ℝ} {xk : EuclideanSpace ℝ (Fin d)}
    {yk : EuclideanSpace ℝ (Fin m)} {gammaBar gammaUnder gammaP gammaD : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin m)}
    {s : EuclideanSpace ℝ (Fin d)} :
    InRegCentralPathNbhd H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD x y s ↔
      (let μ : ℝ := if d = 0 then 0 else ⟪x, s⟫_ℝ / (d : ℝ)
       (∀ i : Fin d, gammaUnder * μ ≤ x i * s i ∧ x i * s i ≤ gammaBar * μ) ∧
       ‖A.toEuclideanLin x + δ • (y - yk) - b‖ ≤ gammaP * ⟪x, s⟫_ℝ ∧
       ‖(H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y - s‖ ≤
         gammaD * ⟪x, s⟫_ℝ) := by rfl

/-- Equivalence between $\mu$-normalized centrality in `InRegCentralPathNbhd` and unscaled
total-complementarity thresholds $\underline{\gamma}_{\mathrm{lit}} \langle x, s \rangle \le x_i s_i
\le \bar{\gamma}_{\mathrm{lit}} \langle x, s \rangle$ for $d \neq 0$, under the rescaling
$\underline{\gamma} = d \cdot \underline{\gamma}_{\mathrm{lit}}$ and
$\bar{\gamma} = d \cdot \bar{\gamma}_{\mathrm{lit}}$. -/
theorem inRegCentralPathNbhd_iff_unscaled {d m : ℕ} (hd : d ≠ 0)
    {H : Matrix (Fin d) (Fin d) ℝ} {g : EuclideanSpace ℝ (Fin d)} {A : Matrix (Fin m) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ρ δ : ℝ} {xk : EuclideanSpace ℝ (Fin d)}
    {yk : EuclideanSpace ℝ (Fin m)} {gammaBarLit gammaUnderLit gammaP gammaD : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin m)}
    {s : EuclideanSpace ℝ (Fin d)} :
    InRegCentralPathNbhd H g A b ρ δ xk yk ((d : ℝ) * gammaBarLit) ((d : ℝ) * gammaUnderLit)
      gammaP gammaD x y s ↔
      (∀ i : Fin d,
        gammaUnderLit * ⟪x, s⟫_ℝ ≤ x i * s i ∧ x i * s i ≤ gammaBarLit * ⟪x, s⟫_ℝ) ∧
      ‖A.toEuclideanLin x + δ • (y - yk) - b‖ ≤ gammaP * ⟪x, s⟫_ℝ ∧
      ‖(H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y - s‖ ≤
        gammaD * ⟪x, s⟫_ℝ := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [inRegCentralPathNbhd_iff]
  simp only [hd, ↓reduceIte]
  have h1 : (d : ℝ) * gammaUnderLit * (⟪x, s⟫_ℝ / (d : ℝ)) = gammaUnderLit * ⟪x, s⟫_ℝ := by
    field_simp [hd_ne]
  have h2 : (d : ℝ) * gammaBarLit * (⟪x, s⟫_ℝ / (d : ℝ)) = gammaBarLit * ⟪x, s⟫_ℝ := by
    field_simp [hd_ne]
  simp only [h1, h2]

/-- Trial primal–dual point $(x + \alpha \Delta x, y + \alpha \Delta y, s + \alpha \Delta s)$. -/
def ipmTrialPoint {d m : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin m))
    (s dx : EuclideanSpace ℝ (Fin d)) (dy : EuclideanSpace ℝ (Fin m))
    (ds : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) :=
  (x + α • dx, y + α • dy, s + α • ds)

/-- Definitional unfolding of `ipmTrialPoint`. -/
theorem ipmTrialPoint_def {d m : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin m))
    (s dx : EuclideanSpace ℝ (Fin d)) (dy : EuclideanSpace ℝ (Fin m))
    (ds : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    ipmTrialPoint x y s dx dy ds α = (x + α • dx, y + α • dy, s + α • ds) := by rfl

/-- Evaluation formula for `ipmTrialPoint`. -/
@[simp, grind =]
theorem ipmTrialPoint_apply {d m : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin m))
    (s dx : EuclideanSpace ℝ (Fin d)) (dy : EuclideanSpace ℝ (Fin m))
    (ds : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    ipmTrialPoint x y s dx dy ds α = (x + α • dx, y + α • dy, s + α • ds) := by rfl

/-- Valid line-search step of the infeasible regularized IPM. -/
def IsValidIPMStep {d m : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (g : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ δ : ℝ) (xk : EuclideanSpace ℝ (Fin d))
    (yk : EuclideanSpace ℝ (Fin m)) (gammaBar gammaUnder gammaP gammaD σ sigmaBar : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin m)) (s dx : EuclideanSpace ℝ (Fin d))
    (dy : EuclideanSpace ℝ (Fin m)) (ds : EuclideanSpace ℝ (Fin d)) (α : ℝ) : Prop :=
  let μ : ℝ := if d = 0 then 0 else ⟪x, s⟫_ℝ / (d : ℝ)
  let trial := ipmTrialPoint x y s dx dy ds α
  0 ≤ α ∧ α ≤ 1 ∧
  (H + ρ • 1).toEuclideanLin dx - Aᵀ.toEuclideanLin dy - ds =
    -((H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y - s) ∧
  A.toEuclideanLin dx + δ • dy = -(A.toEuclideanLin x + δ • (y - yk) - b) ∧
  (∀ i : Fin d, s i * dx i + x i * ds i = σ * μ - x i * s i) ∧
  InRegCentralPathNbhd H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD
    trial.1 trial.2.1 trial.2.2 ∧
  ⟪trial.1, trial.2.2⟫_ℝ ≤ (1 - (1 - sigmaBar) * α) * ⟪x, s⟫_ℝ

/-- Definitional unfolding of `IsValidIPMStep`. -/
theorem isValidIPMStep_def {d m : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (g : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ δ : ℝ) (xk : EuclideanSpace ℝ (Fin d))
    (yk : EuclideanSpace ℝ (Fin m)) (gammaBar gammaUnder gammaP gammaD σ sigmaBar : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin m)) (s dx : EuclideanSpace ℝ (Fin d))
    (dy : EuclideanSpace ℝ (Fin m)) (ds : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    IsValidIPMStep H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD σ sigmaBar
      x y s dx dy ds α =
      (let μ : ℝ := if d = 0 then 0 else ⟪x, s⟫_ℝ / (d : ℝ)
       let trial := ipmTrialPoint x y s dx dy ds α
       0 ≤ α ∧ α ≤ 1 ∧
       (H + ρ • 1).toEuclideanLin dx - Aᵀ.toEuclideanLin dy - ds =
         -((H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y - s) ∧
       A.toEuclideanLin dx + δ • dy = -(A.toEuclideanLin x + δ • (y - yk) - b) ∧
       (∀ i : Fin d, s i * dx i + x i * ds i = σ * μ - x i * s i) ∧
       InRegCentralPathNbhd H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD
         trial.1 trial.2.1 trial.2.2 ∧
       ⟪trial.1, trial.2.2⟫_ℝ ≤ (1 - (1 - sigmaBar) * α) * ⟪x, s⟫_ℝ) := by rfl

/-- Logical characterization of `IsValidIPMStep`. -/
@[simp, grind =]
theorem isValidIPMStep_iff {d m : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} {g : EuclideanSpace ℝ (Fin d)} {A : Matrix (Fin m) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ρ δ : ℝ} {xk : EuclideanSpace ℝ (Fin d)}
    {yk : EuclideanSpace ℝ (Fin m)} {gammaBar gammaUnder gammaP gammaD σ sigmaBar : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin m)} {s dx : EuclideanSpace ℝ (Fin d)}
    {dy : EuclideanSpace ℝ (Fin m)} {ds : EuclideanSpace ℝ (Fin d)} {α : ℝ} :
    IsValidIPMStep H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD σ sigmaBar
      x y s dx dy ds α ↔
      (let μ : ℝ := if d = 0 then 0 else ⟪x, s⟫_ℝ / (d : ℝ)
       let trial := ipmTrialPoint x y s dx dy ds α
       0 ≤ α ∧ α ≤ 1 ∧
       (H + ρ • 1).toEuclideanLin dx - Aᵀ.toEuclideanLin dy - ds =
         -((H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y - s) ∧
       A.toEuclideanLin dx + δ • dy = -(A.toEuclideanLin x + δ • (y - yk) - b) ∧
       (∀ i : Fin d, s i * dx i + x i * ds i = σ * μ - x i * s i) ∧
       InRegCentralPathNbhd H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD
         trial.1 trial.2.1 trial.2.2 ∧
       ⟪trial.1, trial.2.2⟫_ℝ ≤ (1 - (1 - sigmaBar) * α) * ⟪x, s⟫_ℝ) := by rfl

/-- Primal residual linearity along a Newton step. -/
theorem ipmTrialPoint_primalResidual {d m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (δ : ℝ)
    (yk y dy : EuclideanSpace ℝ (Fin m)) (x s dx ds : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (hp : A.toEuclideanLin dx + δ • dy = -(A.toEuclideanLin x + δ • (y - yk) - b)) :
    let trial := ipmTrialPoint x y s dx dy ds α
    A.toEuclideanLin trial.1 + δ • (trial.2.1 - yk) - b =
      (1 - α) • (A.toEuclideanLin x + δ • (y - yk) - b) := by
  dsimp only
  rw [ipmTrialPoint_apply, A.toEuclideanLin.map_add, A.toEuclideanLin.map_smul]
  ext j
  have hpj := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v j) hp
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at hpj ⊢
  linear_combination α * hpj

/-- Dual residual linearity along a Newton step. -/
theorem ipmTrialPoint_dualResidual {d m : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (g : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin m) (Fin d) ℝ) (ρ : ℝ)
    (xk x s dx ds : EuclideanSpace ℝ (Fin d)) (y dy : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (hd : (H + ρ • 1).toEuclideanLin dx - Aᵀ.toEuclideanLin dy - ds =
      -((H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y - s)) :
    let trial := ipmTrialPoint x y s dx dy ds α
    (H + ρ • 1).toEuclideanLin trial.1 + (g - ρ • xk) - Aᵀ.toEuclideanLin trial.2.1 -
      trial.2.2 =
      (1 - α) • ((H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y - s) := by
  dsimp only
  rw [ipmTrialPoint_apply, (H + ρ • 1).toEuclideanLin.map_add,
    (H + ρ • 1).toEuclideanLin.map_smul, Aᵀ.toEuclideanLin.map_add, Aᵀ.toEuclideanLin.map_smul]
  ext i
  have hdi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hd
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at hdi ⊢
  linear_combination α * hdi

/-- Coordinatewise complementarity update along a Newton step. -/
theorem ipmTrialPoint_comp_apply {d : ℕ}
    (x s dx ds : EuclideanSpace ℝ (Fin d)) (σ μ α : ℝ)
    (hcomp : ∀ i : Fin d, s i * dx i + x i * ds i = σ * μ - x i * s i) (i : Fin d) :
    (x + α • dx) i * (s + α • ds) i =
      (1 - α) * (x i * s i) + α * σ * μ + α ^ 2 * (dx i * ds i) := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc
    (x i + α * dx i) * (s i + α * ds i)
        = x i * s i + α * (s i * dx i + x i * ds i) + α ^ 2 * (dx i * ds i) := by ring
    _ = x i * s i + α * (σ * μ - x i * s i) + α ^ 2 * (dx i * ds i) := by rw [hcomp i]
    _ = (1 - α) * (x i * s i) + α * σ * μ + α ^ 2 * (dx i * ds i) := by ring

/-- Total complementarity inner-product update along a Newton step. -/
theorem ipmTrialPoint_inner_comp {d : ℕ}
    (x s dx ds : EuclideanSpace ℝ (Fin d)) (σ α : ℝ)
    (hcomp : ∀ i : Fin d,
      s i * dx i + x i * ds i =
        σ * (if d = 0 then 0 else ⟪x, s⟫_ℝ / (d : ℝ)) - x i * s i) :
    ⟪x + α • dx, s + α • ds⟫_ℝ =
      (1 - α + α * σ) * ⟪x, s⟫_ℝ + α ^ 2 * ⟪dx, ds⟫_ℝ := by
  by_cases hd : d = 0
  · subst hd
    simp only [PiLp.inner_apply, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
  · simp only [hd, ↓reduceIte] at hcomp
    set μ : ℝ := ⟪x, s⟫_ℝ / (d : ℝ)
    have hinner_xs : ⟪x, s⟫_ℝ = ∑ i : Fin d, x i * s i := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    have hinner_dxds : ⟪dx, ds⟫_ℝ = ∑ i : Fin d, dx i * ds i := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    have hinner_trial : ⟪x + α • dx, s + α • ds⟫_ℝ =
        ∑ i : Fin d, (x + α • dx) i * (s + α • ds) i := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    rw [hinner_trial]
    simp_rw [ipmTrialPoint_comp_apply x s dx ds σ μ α hcomp, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      ← hinner_xs, ← hinner_dxds]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    dsimp [μ]; field_simp

private lemma trial_centrality_lower {α σ γU μ xs0 p0 q Q d : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγU : 0 ≤ γU) (hcent : γU * μ ≤ xs0)
    (hα : α * (Q + γU * (Q / d)) ≤ σ * (1 - γU) * μ) (hp0 : -Q ≤ p0) (hq : q ≤ Q / d) :
    γU * ((1 - α + α * σ) * μ + α ^ 2 * q) ≤ (1 - α) * xs0 + α * σ * μ + α ^ 2 * p0 := by
  have h1 : -(Q + γU * (Q / d)) ≤ p0 - γU * q := by linarith [mul_le_mul_of_nonneg_left hq hγU]
  have h2 : -(α * (Q + γU * (Q / d))) ≤ α * (p0 - γU * q) := by
    linarith [mul_le_mul_of_nonneg_left h1 hα0]
  have hfac : 0 ≤ σ * (1 - γU) * μ + α * (p0 - γU * q) := by linarith
  have h1α : 0 ≤ (1 - α) * (xs0 - γU * μ) :=
    mul_nonneg (sub_nonneg.mpr hα1) (sub_nonneg.mpr hcent)
  have hdiff : ((1 - α) * xs0 + α * σ * μ + α ^ 2 * p0) -
      γU * ((1 - α + α * σ) * μ + α ^ 2 * q) =
      (1 - α) * (xs0 - γU * μ) + α * (σ * (1 - γU) * μ + α * (p0 - γU * q)) := by ring
  linarith [mul_nonneg hα0 hfac]

private lemma trial_centrality_upper {α σ γB μ xs0 p0 q Q d : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγB : 0 ≤ γB) (hcent : xs0 ≤ γB * μ)
    (hα : α * (γB * (Q / d) + Q) ≤ σ * (γB - 1) * μ) (hp0 : p0 ≤ Q) (hq : -(Q / d) ≤ q) :
    (1 - α) * xs0 + α * σ * μ + α ^ 2 * p0 ≤ γB * ((1 - α + α * σ) * μ + α ^ 2 * q) := by
  have h1 : -(γB * (Q / d) + Q) ≤ γB * q - p0 := by linarith [mul_le_mul_of_nonneg_left hq hγB]
  have h2 : -(α * (γB * (Q / d) + Q)) ≤ α * (γB * q - p0) := by
    linarith [mul_le_mul_of_nonneg_left h1 hα0]
  have hfac : 0 ≤ σ * (γB - 1) * μ + α * (γB * q - p0) := by linarith
  have h1α : 0 ≤ (1 - α) * (γB * μ - xs0) :=
    mul_nonneg (sub_nonneg.mpr hα1) (sub_nonneg.mpr hcent)
  have hdiff : γB * ((1 - α + α * σ) * μ + α ^ 2 * q) -
      ((1 - α) * xs0 + α * σ * μ + α ^ 2 * p0) =
      (1 - α) * (γB * μ - xs0) + α * (σ * (γB - 1) * μ + α * (γB * q - p0)) := by ring
  linarith [mul_nonneg hα0 hfac]

private lemma trial_residual_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {rTrial r : E} {α γ xs xsTrial : ℝ} (hα1 : α ≤ 1) (hγ : 0 ≤ γ)
    (hres : rTrial = (1 - α) • r) (hr : ‖r‖ ≤ γ * xs) (hxs : (1 - α) * xs ≤ xsTrial) :
    ‖rTrial‖ ≤ γ * xsTrial := by
  have hr_eq : ‖rTrial‖ = (1 - α) * ‖r‖ := by
    rw [hres, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα1)]
  have hr_le := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hα1)
  have hr_rhs : (1 - α) * (γ * xs) ≤ γ * xsTrial := by
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hxs hγ
  exact hr_eq.trans_le (hr_le.trans hr_rhs)

private lemma inner_pos_and_avg_pos_of_ne_zero {d : ℕ} (hd0 : d ≠ 0)
    {x s : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, 0 < x i) (hs : ∀ i : Fin d, 0 < s i) :
    (0 : ℝ) < (d : ℝ) ∧ 0 < ⟪x, s⟫_ℝ ∧ 0 < ⟪x, s⟫_ℝ / (d : ℝ) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hN_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hne : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  have hxs_pos : 0 < ⟪x, s⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_pos (fun i _ ↦ mul_pos (hs i) (hx i)) Finset.univ_nonempty
  exact ⟨hN_pos, hxs_pos, div_pos hxs_pos hN_pos⟩

/-- Existence of a positive Armijo stepsize $\alpha \in (0, 1]$ preserving positivity of the
primal–dual iterates and membership in $\mathcal{N}_k(\bar{\gamma}, \underline{\gamma},
\gamma_p, \gamma_d)$ whenever $0 < \underline{\gamma} < 1 < \bar{\gamma}$ and
$0 < \sigma < \bar{\sigma}$. -/
theorem exists_pos_validIPMStep_in_nbhd {d m : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (g : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (ρ δ : ℝ)
    (xk : EuclideanSpace ℝ (Fin d)) (yk : EuclideanSpace ℝ (Fin m))
    {gammaBar gammaUnder gammaP gammaD σ sigmaBar : ℝ}
    (hγU0 : 0 < gammaUnder) (hγU1 : gammaUnder < 1) (hγB1 : 1 < gammaBar)
    (hσ0 : 0 < σ) (hσσ : σ < sigmaBar)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin m)}
    {s dx : EuclideanSpace ℝ (Fin d)} {dy : EuclideanSpace ℝ (Fin m)}
    {ds : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, 0 < x i) (hs : ∀ i : Fin d, 0 < s i)
    (hnbhd : InRegCentralPathNbhd H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD x y s)
    (hd : (H + ρ • 1).toEuclideanLin dx - Aᵀ.toEuclideanLin dy - ds =
      -((H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y - s))
    (hp : A.toEuclideanLin dx + δ • dy = -(A.toEuclideanLin x + δ • (y - yk) - b))
    (hcomp : ∀ i : Fin d,
      s i * dx i + x i * ds i =
        σ * (if d = 0 then 0 else ⟪x, s⟫_ℝ / (d : ℝ)) - x i * s i) :
    ∃ α ∈ Set.Ioc (0 : ℝ) 1,
      (∀ i : Fin d, 0 < (ipmTrialPoint x y s dx dy ds α).1 i) ∧
      (∀ i : Fin d, 0 < (ipmTrialPoint x y s dx dy ds α).2.2 i) ∧
      IsValidIPMStep H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD σ sigmaBar
        x y s dx dy ds α := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, ⟨zero_lt_one, le_rfl⟩, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
    rw [isValidIPMStep_iff]
    refine ⟨zero_le_one, le_rfl, hd, hp, hcomp, ?_, by simp [PiLp.inner_apply]⟩
    rw [inRegCentralPathNbhd_iff,
      ipmTrialPoint_primalResidual A b δ yk y dy x s dx ds 1 hp, sub_self, zero_smul, norm_zero,
      ipmTrialPoint_dualResidual H g A ρ xk x s dx ds y dy 1 hd, sub_self, zero_smul, norm_zero]
    have hxs0 : ⟪(ipmTrialPoint x y s dx dy ds 1).1,
        (ipmTrialPoint x y s dx dy ds 1).2.2⟫_ℝ = 0 := by simp [PiLp.inner_apply]
    rw [hxs0, mul_zero, mul_zero]; exact ⟨fun i ↦ Fin.elim0 i, le_rfl, le_rfl⟩
  · obtain ⟨hN_pos, hxs_pos, hμ_pos⟩ := inner_pos_and_avg_pos_of_ne_zero hd0 hx hs
    set μ : ℝ := ⟪x, s⟫_ℝ / (d : ℝ)
    rw [inRegCentralPathNbhd_iff] at hnbhd
    simp only [hd0, ↓reduceIte] at hnbhd hcomp
    rcases hnbhd with ⟨hcent, hrP, hrD⟩
    have hγP : 0 ≤ gammaP := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hrP) hxs_pos
    have hγD : 0 ≤ gammaD := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hrD) hxs_pos
    let M : ℝ := (∑ i : Fin d, (|dx i| / x i + |ds i| / s i)) + 1
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun i _ ↦ add_nonneg (div_nonneg (abs_nonneg _) (hx i).le)
        (div_nonneg (abs_nonneg _) (hs i).le)) zero_lt_one
    let αPos : ℝ := 1 / (2 * M)
    have hαPos_pos : 0 < αPos := by positivity
    let Q : ℝ := (∑ i : Fin d, |dx i * ds i|) + 1
    have hQ_pos : 0 < Q := by positivity
    have hQ_entry : ∀ i : Fin d, |dx i * ds i| ≤ Q := fun i ↦
      (Finset.single_le_sum (f := fun j : Fin d ↦ |dx j * ds j|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
    have hQ_dot : |⟪dx, ds⟫_ℝ| ≤ Q := by
      rw [PiLp.inner_apply]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have heq : (∑ i : Fin d, |⟪dx i, ds i⟫_ℝ|) = ∑ i : Fin d, |dx i * ds i| :=
        Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
      rw [heq]; exact le_add_of_nonneg_right zero_le_one
    have hQ_avg : |⟪dx, ds⟫_ℝ / (d : ℝ)| ≤ Q / (d : ℝ) := by
      rw [abs_div, abs_of_pos hN_pos]; exact div_le_div_of_nonneg_right hQ_dot hN_pos.le
    let den1 : ℝ := Q + gammaUnder * (Q / (d : ℝ))
    let den2 : ℝ := gammaBar * (Q / (d : ℝ)) + Q
    have hden1_pos : 0 < den1 := by positivity
    have hden2_pos : 0 < den2 := by positivity
    let α₁ : ℝ := σ * (1 - gammaUnder) * μ / den1
    let α₂ : ℝ := σ * (gammaBar - 1) * μ / den2
    let α₃ : ℝ := σ * ⟪x, s⟫_ℝ / Q
    let α₄ : ℝ := (sigmaBar - σ) * ⟪x, s⟫_ℝ / Q
    have hα₁_pos : 0 < α₁ := div_pos (mul_pos (mul_pos hσ0 (sub_pos.mpr hγU1)) hμ_pos) hden1_pos
    have hα₂_pos : 0 < α₂ := div_pos (mul_pos (mul_pos hσ0 (sub_pos.mpr hγB1)) hμ_pos) hden2_pos
    have hα₃_pos : 0 < α₃ := div_pos (mul_pos hσ0 hxs_pos) hQ_pos
    have hα₄_pos : 0 < α₄ := div_pos (mul_pos (sub_pos.mpr hσσ) hxs_pos) hQ_pos
    let α : ℝ := min 1 (min αPos (min α₁ (min α₂ (min α₃ α₄))))
    have hα_pos : 0 < α := lt_min zero_lt_one (lt_min hαPos_pos
      (lt_min hα₁_pos (lt_min hα₂_pos (lt_min hα₃_pos hα₄_pos))))
    have hα1 : α ≤ 1 := min_le_left _ _
    have hαPos : α ≤ αPos := (min_le_right _ _).trans (min_le_left _ _)
    have hα₁ : α ≤ α₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hα₂ : α ≤ α₂ := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hα₃ : α ≤ α₃ := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hα₄ : α ≤ α₄ := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hM_term : ∀ i : Fin d, |dx i| / x i + |ds i| / s i ≤ M := fun i ↦
      (Finset.single_le_sum (f := fun j : Fin d ↦ |dx j| / x j + |ds j| / s j)
        (fun j _ ↦ add_nonneg (div_nonneg (abs_nonneg _) (hx j).le)
          (div_nonneg (abs_nonneg _) (hs j).le)) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right zero_le_one)
    have hx_trial : ∀ i : Fin d, 0 < (x + α • dx) i := fun i ↦ by
      have hdx : |dx i| ≤ M * x i := (div_le_iff₀ (hx i)).mp
        ((le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (hs i).le)).trans (hM_term i))
      have hstep : α * |dx i| ≤ x i / 2 :=
        (mul_le_mul hαPos hdx (abs_nonneg _) hαPos_pos.le).trans_eq
          (by dsimp [αPos]; field_simp [hM_pos.ne'])
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [hx i, mul_neg α |dx i|, mul_le_mul_of_nonneg_left (neg_abs_le (dx i)) hα_pos.le]
    have hs_trial : ∀ i : Fin d, 0 < (s + α • ds) i := fun i ↦ by
      have hds : |ds i| ≤ M * s i := (div_le_iff₀ (hs i)).mp
        ((le_add_of_nonneg_left (div_nonneg (abs_nonneg _) (hx i).le)).trans (hM_term i))
      have hstep : α * |ds i| ≤ s i / 2 :=
        (mul_le_mul hαPos hds (abs_nonneg _) hαPos_pos.le).trans_eq
          (by dsimp [αPos]; field_simp [hM_pos.ne'])
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [hs i, mul_neg α |ds i|, mul_le_mul_of_nonneg_left (neg_abs_le (ds i)) hα_pos.le]
    refine ⟨α, ⟨hα_pos, hα1⟩, hx_trial, hs_trial, ?_⟩
    rw [isValidIPMStep_iff]
    simp only [hd0, ↓reduceIte, ipmTrialPoint_apply]
    have hinner_eq : ⟪x + α • dx, s + α • ds⟫_ℝ =
        (1 - α + α * σ) * ⟪x, s⟫_ℝ + α ^ 2 * ⟪dx, ds⟫_ℝ :=
      ipmTrialPoint_inner_comp x s dx ds σ α (by simpa [hd0] using hcomp)
    have hinner_ge : (1 - α) * ⟪x, s⟫_ℝ ≤ ⟪x + α • dx, s + α • ds⟫_ℝ := by
      have hαQ_dot : α * Q ≤ σ * ⟪x, s⟫_ℝ := (le_div_iff₀ hQ_pos).mp hα₃
      have hfac : 0 ≤ σ * ⟪x, s⟫_ℝ + α * ⟪dx, ds⟫_ℝ := by
        linarith [mul_le_mul_of_nonneg_left (abs_le.mp hQ_dot).1 hα_pos.le]
      have hdiff : ⟪x + α • dx, s + α • ds⟫_ℝ - (1 - α) * ⟪x, s⟫_ℝ =
          α * (σ * ⟪x, s⟫_ℝ + α * ⟪dx, ds⟫_ℝ) := by rw [hinner_eq]; ring
      linarith [mul_nonneg hα_pos.le hfac]
    refine ⟨hα_pos.le, hα1, hd, hp, hcomp, ?_, ?_⟩
    · rw [inRegCentralPathNbhd_iff]
      simp only [hd0, ↓reduceIte]
      have hμ_eq : ⟪x + α • dx, s + α • ds⟫_ℝ / (d : ℝ) =
          (1 - α + α * σ) * μ + α ^ 2 * (⟪dx, ds⟫_ℝ / (d : ℝ)) := by
        rw [hinner_eq]; dsimp [μ]; ring
      refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [ipmTrialPoint_comp_apply x s dx ds σ μ α hcomp i, hμ_eq]
        exact trial_centrality_lower hα_pos.le hα1 hγU0.le (hcent i).1
          ((le_div_iff₀ hden1_pos).mp hα₁) (abs_le.mp (hQ_entry i)).1 (abs_le.mp hQ_avg).2
      · rw [ipmTrialPoint_comp_apply x s dx ds σ μ α hcomp i, hμ_eq]
        exact trial_centrality_upper hα_pos.le hα1 (by positivity) (hcent i).2
          ((le_div_iff₀ hden2_pos).mp hα₂) (abs_le.mp (hQ_entry i)).2 (abs_le.mp hQ_avg).1
      · exact trial_residual_le hα1 hγP
          (ipmTrialPoint_primalResidual A b δ yk y dy x s dx ds α hp) hrP hinner_ge
      · exact trial_residual_le hα1 hγD
          (ipmTrialPoint_dualResidual H g A ρ xk x s dx ds y dy α hd) hrD hinner_ge
    · have hαQ_arm : α * Q ≤ (sigmaBar - σ) * ⟪x, s⟫_ℝ := (le_div_iff₀ hQ_pos).mp hα₄
      have hfac : 0 ≤ (sigmaBar - σ) * ⟪x, s⟫_ℝ - α * ⟪dx, ds⟫_ℝ := by
        linarith [mul_le_mul_of_nonneg_left (abs_le.mp hQ_dot).2 hα_pos.le]
      have hdiff : (1 - (1 - sigmaBar) * α) * ⟪x, s⟫_ℝ - ⟪x + α • dx, s + α • ds⟫_ℝ =
          α * ((sigmaBar - σ) * ⟪x, s⟫_ℝ - α * ⟪dx, ds⟫_ℝ) := by rw [hinner_eq]; ring
      linarith [mul_nonneg hα_pos.le hfac]

/-! ### 2. Uniform Step-Size Lower Bound and Polynomial Convergence -/

private lemma inner_transpose_toEuclideanLin' {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪Aᵀ.toEuclideanLin y, x⟫_ℝ = ⟪y, A.toEuclideanLin x⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma inner_add_rho_one_right {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (H + ρ • 1).toEuclideanLin v⟫_ℝ = ⟪u, H.toEuclideanLin v⟫_ℝ + ρ * ⟪u, v⟫_ℝ := by
  rw [Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    WithLp.toLp_add, WithLp.toLp_smul, inner_add_right, real_inner_smul_right]
  rfl

/-- Uniform upper-bound coefficient $K \ge 1$ on the scaled quadratic Newton direction energy
$\sum_{i=1}^d \bigl(\frac{s_i}{x_i} (\Delta x_i)^2 + \frac{x_i}{s_i} (\Delta s_i)^2\bigr)
\le K \mu$ for iterates in $\mathcal{N}_k$ with $\langle x, s \rangle \le M_0$. -/
noncomputable def regIPMQuadBound (d : ℕ)
    (ρ δ gammaBar gammaUnder gammaP gammaD σ M₀ : ℝ) : ℝ :=
  (d : ℝ) * ((σ + gammaBar) ^ 2 / gammaUnder) +
    2 * ((gammaD ^ 2 / (4 * ρ) + gammaP ^ 2 / (4 * δ)) * (d : ℝ) * M₀) + 1

/-- Definitional unfolding of `regIPMQuadBound`. -/
theorem regIPMQuadBound_def (d : ℕ)
    (ρ δ gammaBar gammaUnder gammaP gammaD σ M₀ : ℝ) :
    regIPMQuadBound d ρ δ gammaBar gammaUnder gammaP gammaD σ M₀ =
      (d : ℝ) * ((σ + gammaBar) ^ 2 / gammaUnder) +
        2 * ((gammaD ^ 2 / (4 * ρ) + gammaP ^ 2 / (4 * δ)) * (d : ℝ) * M₀) + 1 := by rfl

/-- The quadratic bound coefficient `regIPMQuadBound` is at least `1` whenever $\rho > 0$,
$\delta > 0$, $\underline{\gamma} > 0$, and $M_0 \ge 0$. -/
theorem one_le_regIPMQuadBound {d : ℕ} {ρ δ gammaBar gammaUnder gammaP gammaD σ M₀ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hγU : 0 < gammaUnder) (hM₀ : 0 ≤ M₀) :
    1 ≤ regIPMQuadBound d ρ δ gammaBar gammaUnder gammaP gammaD σ M₀ := by
  rw [regIPMQuadBound_def]
  have h1 : 0 ≤ (d : ℝ) * ((σ + gammaBar) ^ 2 / gammaUnder) := by positivity
  have h2 : 0 ≤ 2 * ((gammaD ^ 2 / (4 * ρ) + gammaP ^ 2 / (4 * δ)) * (d : ℝ) * M₀) := by
    positivity
  linarith

/-- Explicit uniform positive lower bound $\alpha_{\min} \in (0, 1]$ on valid Armijo stepsizes of
the regularized infeasible IPM over $\langle x, s \rangle \le M_0$. -/
noncomputable def regIPMMinStepsize (d : ℕ)
    (ρ δ gammaBar gammaUnder gammaP gammaD σ sigmaBar M₀ : ℝ) : ℝ :=
  if d = 0 then 1
  else
    let K := regIPMQuadBound d ρ δ gammaBar gammaUnder gammaP gammaD σ M₀
    min 1
      (min (1 / (2 * Real.sqrt (K / gammaUnder)))
        (min (σ * (1 - gammaUnder) / (K * (1 + gammaUnder / (d : ℝ))))
          (min (σ * (gammaBar - 1) / (K * (gammaBar / (d : ℝ) + 1)))
            (min (σ * (d : ℝ) / K) ((sigmaBar - σ) * (d : ℝ) / K)))))

/-- Definitional unfolding of `regIPMMinStepsize`. -/
theorem regIPMMinStepsize_def (d : ℕ)
    (ρ δ gammaBar gammaUnder gammaP gammaD σ sigmaBar M₀ : ℝ) :
    regIPMMinStepsize d ρ δ gammaBar gammaUnder gammaP gammaD σ sigmaBar M₀ =
      if d = 0 then 1
      else
        let K := regIPMQuadBound d ρ δ gammaBar gammaUnder gammaP gammaD σ M₀
        min 1
          (min (1 / (2 * Real.sqrt (K / gammaUnder)))
            (min (σ * (1 - gammaUnder) / (K * (1 + gammaUnder / (d : ℝ))))
              (min (σ * (gammaBar - 1) / (K * (gammaBar / (d : ℝ) + 1)))
                (min (σ * (d : ℝ) / K) ((sigmaBar - σ) * (d : ℝ) / K))))) := by rfl

/-- Upper bound `regIPMMinStepsize ≤ 1`. -/
theorem regIPMMinStepsize_le_one (d : ℕ)
    (ρ δ gammaBar gammaUnder gammaP gammaD σ sigmaBar M₀ : ℝ) :
    regIPMMinStepsize d ρ δ gammaBar gammaUnder gammaP gammaD σ sigmaBar M₀ ≤ 1 := by
  rw [regIPMMinStepsize_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Strict positivity of the uniform step-size lower bound `regIPMMinStepsize`. -/
theorem regIPMMinStepsize_pos {d : ℕ}
    {ρ δ gammaBar gammaUnder gammaP gammaD σ sigmaBar M₀ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ)
    (hγU0 : 0 < gammaUnder) (hγU1 : gammaUnder < 1) (hγB1 : 1 < gammaBar)
    (hσ0 : 0 < σ) (hσσ : σ < sigmaBar) (hM₀ : 0 ≤ M₀) :
    0 < regIPMMinStepsize d ρ δ gammaBar gammaUnder gammaP gammaD σ sigmaBar M₀ := by
  rw [regIPMMinStepsize_def]
  split_ifs with hd
  · exact zero_lt_one
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hK_pos : 0 < regIPMQuadBound d ρ δ gammaBar gammaUnder gammaP gammaD σ M₀ :=
      lt_of_lt_of_le zero_lt_one (one_le_regIPMQuadBound hρ hδ hγU0 hM₀)
    have h1mc : 0 < 1 - gammaUnder := sub_pos.mpr hγU1
    have hcm1 : 0 < gammaBar - 1 := sub_pos.mpr hγB1
    have hσdiff : 0 < sigmaBar - σ := sub_pos.mpr hσσ
    refine lt_min zero_lt_one (lt_min ?_ (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))))
    · exact div_pos zero_lt_one (mul_pos zero_lt_two (Real.sqrt_pos.mpr (div_pos hK_pos hγU0)))
    · positivity
    · positivity
    · positivity
    · positivity

private lemma sqrt_div_mul_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (b / a) * Real.sqrt (a / b) = 1 := by
  rw [← Real.sqrt_mul (div_nonneg hb.le ha.le)]
  have h : b / a * (a / b) = 1 := by field_simp [ha.ne', hb.ne']
  rw [h, Real.sqrt_one]

private lemma scaled_uv_sum_sq_le {a b da db σ μ γU γB : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (hγU : 0 < γU) (hσ : 0 ≤ σ)
    (hlo : γU * μ ≤ a * b) (hhi : a * b ≤ γB * μ)
    (hcomp : b * da + a * db = σ * μ - a * b) :
    (Real.sqrt (b / a) * da + Real.sqrt (a / b) * db) ^ 2 ≤ ((σ + γB) ^ 2 / γU) * μ := by
  have hab : 0 < a * b := mul_pos ha hb
  have hu : Real.sqrt (a * b) * (Real.sqrt (b / a) * da) = b * da := by
    rw [← mul_assoc, ← Real.sqrt_mul hab.le]
    have h : a * b * (b / a) = b ^ 2 := by field_simp [ha.ne']
    rw [h, Real.sqrt_sq hb.le]
  have hv : Real.sqrt (a * b) * (Real.sqrt (a / b) * db) = a * db := by
    rw [← mul_assoc, ← Real.sqrt_mul hab.le]
    have h : a * b * (a / b) = a ^ 2 := by field_simp [hb.ne']
    rw [h, Real.sqrt_sq ha.le]
  have hscaled : (a * b) * (Real.sqrt (b / a) * da + Real.sqrt (a / b) * db) ^ 2 =
      (σ * μ - a * b) ^ 2 := by
    calc (a * b) * (Real.sqrt (b / a) * da + Real.sqrt (a / b) * db) ^ 2
        = (Real.sqrt (a * b) * (Real.sqrt (b / a) * da + Real.sqrt (a / b) * db)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hab.le]
      _ = (σ * μ - a * b) ^ 2 := by rw [mul_add, hu, hv, hcomp]
  have habs : |σ * μ - a * b| ≤ (σ + γB) * μ := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hnum : (σ * μ - a * b) ^ 2 ≤ (σ + γB) ^ 2 * μ ^ 2 := by
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hdiv : (Real.sqrt (b / a) * da + Real.sqrt (a / b) * db) ^ 2 =
      (σ * μ - a * b) ^ 2 / (a * b) := by rw [← hscaled, mul_div_cancel_left₀ _ hab.ne']
  rw [hdiv]
  exact (div_le_div₀ (by positivity) hnum (mul_pos hγU hμ) hlo).trans_eq
    (by field_simp [hμ.ne', hγU.ne'])

private lemma two_mul_abs_mul_le_scaled_sq {a b da db : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * |da * db| ≤ (Real.sqrt (b / a) * da) ^ 2 + (Real.sqrt (a / b) * db) ^ 2 := by
  have hprod : da * db = (Real.sqrt (b / a) * da) * (Real.sqrt (a / b) * db) := by
    rw [← mul_mul_mul_comm, sqrt_div_mul_sqrt_div ha hb, one_mul]
  rw [hprod, abs_mul]
  nlinarith [sq_nonneg (|Real.sqrt (b / a) * da| - |Real.sqrt (a / b) * db|),
    sq_abs (Real.sqrt (b / a) * da), sq_abs (Real.sqrt (a / b) * db)]

private lemma pos_add_mul_of_scaled_sq {a b da α γU μ K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (hγU : 0 < γU) (hK : 0 < K)
    (hα0 : 0 ≤ α) (hα : α ≤ 1 / (2 * Real.sqrt (K / γU)))
    (hcent : γU * μ ≤ a * b) (hsq : (Real.sqrt (b / a) * da) ^ 2 ≤ K * μ) :
    0 < a + α * da := by
  have hsqrt_pos : 0 < Real.sqrt (K / γU) := Real.sqrt_pos.mpr (div_pos hK hγU)
  have hu_sq : (γU * μ) * (da / a) ^ 2 ≤ K * μ := by
    have h1 : (a * b) * (da / a) ^ 2 = (Real.sqrt (b / a) * da) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hb.le ha.le)]; field_simp [ha.ne']
    exact (mul_le_mul_of_nonneg_right hcent (sq_nonneg _)).trans (h1.trans_le hsq)
  have hrat_sq : (da / a) ^ 2 ≤ K / γU := (le_div_iff₀' hγU).mpr
    (le_of_mul_le_mul_right (by simpa [mul_right_comm] using hu_sq) hμ)
  have hrat_abs : |da| / a ≤ Real.sqrt (K / γU) := by
    simpa only [Real.sqrt_sq_eq_abs, abs_div, abs_of_pos ha] using Real.sqrt_le_sqrt hrat_sq
  have hstep_abs : α * |da| ≤ a / 2 :=
    (mul_le_mul hα ((div_le_iff₀ ha).mp hrat_abs) (abs_nonneg _) (by positivity)).trans_eq
      (by field_simp [hsqrt_pos.ne'])
  linarith [mul_le_mul_of_nonneg_left (neg_abs_le da) hα0]

private lemma neg_norm_sq_div_four_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (u w : E) : -(‖w‖ ^ 2 / (4 * c)) ≤ c * ‖u‖ ^ 2 + ⟪u, w⟫_ℝ := by
  have hcs : -(‖u‖ * ‖w‖) ≤ ⟪u, w⟫_ℝ := by
    have h := real_inner_le_norm (-u) w; rw [inner_neg_left, norm_neg] at h; linarith
  have h0 : 0 ≤ c * (‖u‖ - ‖w‖ / (2 * c)) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  have hexp : c * (‖u‖ - ‖w‖ / (2 * c)) ^ 2 =
      c * ‖u‖ ^ 2 - ‖u‖ * ‖w‖ + ‖w‖ ^ 2 / (4 * c) := by field_simp [hc.ne']; ring
  linarith

private lemma regIPM_scaled_quad_sum_le {d m : ℕ} (hd0 : d ≠ 0)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) (g : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (xk : EuclideanSpace ℝ (Fin d)) (yk : EuclideanSpace ℝ (Fin m))
    {gammaBar gammaUnder gammaP gammaD σ M₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin m)}
    {s dx : EuclideanSpace ℝ (Fin d)} {dy : EuclideanSpace ℝ (Fin m)}
    {ds : EuclideanSpace ℝ (Fin d)}
    (hγU0 : 0 < gammaUnder) (hσ0 : 0 ≤ σ) (hM₀ : ⟪x, s⟫_ℝ ≤ M₀)
    (hx : ∀ i : Fin d, 0 < x i) (hs : ∀ i : Fin d, 0 < s i)
    (hnbhd : InRegCentralPathNbhd H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD x y s)
    (hd : (H + ρ • 1).toEuclideanLin dx - Aᵀ.toEuclideanLin dy - ds =
      -((H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y - s))
    (hp : A.toEuclideanLin dx + δ • dy = -(A.toEuclideanLin x + δ • (y - yk) - b))
    (hcomp : ∀ i : Fin d, s i * dx i + x i * ds i = σ * (⟪x, s⟫_ℝ / (d : ℝ)) - x i * s i) :
    ∑ i : Fin d, ((Real.sqrt (s i / x i) * dx i) ^ 2 + (Real.sqrt (x i / s i) * ds i) ^ 2) ≤
      regIPMQuadBound d ρ δ gammaBar gammaUnder gammaP gammaD σ M₀ * (⟪x, s⟫_ℝ / (d : ℝ)) := by
  obtain ⟨hN_pos, hxs_pos, hμ_pos⟩ := inner_pos_and_avg_pos_of_ne_zero hd0 hx hs
  set μ : ℝ := ⟪x, s⟫_ℝ / (d : ℝ)
  rw [inRegCentralPathNbhd_iff] at hnbhd; simp only [hd0, ↓reduceIte] at hnbhd
  rcases hnbhd with ⟨hcent, hrP, hrD⟩
  set rD := (H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y - s
  set rP := A.toEuclideanLin x + δ • (y - yk) - b
  have hds_eq : ds = (H + ρ • 1).toEuclideanLin dx - Aᵀ.toEuclideanLin dy + rD := by
    ext i; have hdi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hd
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply] at hdi ⊢; linarith
  have hAdx_eq : A.toEuclideanLin dx = -rP - δ • dy := by
    ext j; have hpj := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v j) hp
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply] at hpj ⊢; linarith
  have hinner_AT : ⟪dx, Aᵀ.toEuclideanLin dy⟫_ℝ = -⟪dy, rP⟫_ℝ - δ * ‖dy‖ ^ 2 := by
    rw [real_inner_comm, inner_transpose_toEuclideanLin' A dy dx, hAdx_eq, inner_sub_right,
      inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hdxds_id : ⟪dx, ds⟫_ℝ =
      ⟪dx, H.toEuclideanLin dx⟫_ℝ + ρ * ‖dx‖ ^ 2 + δ * ‖dy‖ ^ 2 + ⟪dy, rP⟫_ℝ + ⟪dx, rD⟫_ℝ := by
    rw [hds_eq, inner_add_right, inner_sub_right, inner_add_rho_one_right,
      real_inner_self_eq_norm_sq, hinner_AT]; ring
  have hH_nn : 0 ≤ ⟪dx, H.toEuclideanLin dx⟫_ℝ :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hH).inner_nonneg_right dx
  have hxs_sq : ⟪x, s⟫_ℝ ^ 2 ≤ (d : ℝ) * M₀ * μ := by
    have heq : ⟪x, s⟫_ℝ = (d : ℝ) * μ := by dsimp [μ]; field_simp [hN_pos.ne']
    rw [sq]; nth_rw 1 [heq]
    exact (mul_le_mul_of_nonneg_left hM₀ (mul_pos hN_pos hμ_pos).le).trans_eq (by ring)
  have hrD_sq : ‖rD‖ ^ 2 ≤ gammaD ^ 2 * ((d : ℝ) * M₀ * μ) :=
    (pow_le_pow_left₀ (norm_nonneg rD) hrD 2).trans
      ((mul_pow _ _ 2).trans_le (mul_le_mul_of_nonneg_left hxs_sq (sq_nonneg _)))
  have hrP_sq : ‖rP‖ ^ 2 ≤ gammaP ^ 2 * ((d : ℝ) * M₀ * μ) :=
    (pow_le_pow_left₀ (norm_nonneg rP) hrP 2).trans
      ((mul_pow _ _ 2).trans_le (mul_le_mul_of_nonneg_left hxs_sq (sq_nonneg _)))
  have hdxds_lb : -((gammaD ^ 2 / (4 * ρ) + gammaP ^ 2 / (4 * δ)) * (d : ℝ) * M₀ * μ) ≤
      ⟪dx, ds⟫_ℝ := by
    have hdivD : ‖rD‖ ^ 2 / (4 * ρ) ≤ (gammaD ^ 2 / (4 * ρ)) * ((d : ℝ) * M₀ * μ) :=
      (div_le_div_of_nonneg_right hrD_sq (by positivity)).trans_eq (by ring)
    have hdivP : ‖rP‖ ^ 2 / (4 * δ) ≤ (gammaP ^ 2 / (4 * δ)) * ((d : ℝ) * M₀ * μ) :=
      (div_le_div_of_nonneg_right hrP_sq (by positivity)).trans_eq (by ring)
    linarith [hdxds_id, hH_nn, neg_norm_sq_div_four_le hρ dx rD, neg_norm_sq_div_four_le hδ dy rP]
  let u : Fin d → ℝ := fun i ↦ Real.sqrt (s i / x i) * dx i
  let v : Fin d → ℝ := fun i ↦ Real.sqrt (x i / s i) * ds i
  have huv_prod : ∀ i : Fin d, u i * v i = dx i * ds i := fun i ↦ by
    dsimp only [u, v]; rw [mul_mul_mul_comm, sqrt_div_mul_sqrt_div (hx i) (hs i), one_mul]
  have huv_sum_sq : ∀ i : Fin d, (u i + v i) ^ 2 ≤ ((σ + gammaBar) ^ 2 / gammaUnder) * μ :=
    fun i ↦ scaled_uv_sum_sq_le (hx i) (hs i) hμ_pos hγU0 hσ0 (hcent i).1 (hcent i).2 (hcomp i)
  have hsum_uv_prod : ∑ i : Fin d, u i * v i = ⟪dx, ds⟫_ℝ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ (huv_prod i).trans (mul_comm _ _)
  have hsum_id : ∑ i : Fin d, (u i ^ 2 + v i ^ 2) =
      (∑ i : Fin d, (u i + v i) ^ 2) - 2 * ⟪dx, ds⟫_ℝ := by
    rw [← hsum_uv_prod, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_ub : ∑ i : Fin d, (u i + v i) ^ 2 ≤
      (d : ℝ) * ((σ + gammaBar) ^ 2 / gammaUnder) * μ :=
    (Finset.sum_le_sum fun i _ ↦ huv_sum_sq i).trans_eq (by simp [mul_assoc])
  rw [hsum_id, regIPMQuadBound_def]; linarith

/-- Uniform step-size guarantee for the regularized infeasible IPM: for every positive iterate
$(x, y, s) \in \mathcal{N}_k$ with $\langle x, s \rangle \le M_0$ and exact regularized Newton
direction $(\Delta x, \Delta y, \Delta s)$, every stepsize
$\alpha \in [0, \mathrm{regIPMMinStepsize}\; d\,\rho\,\delta\,\bar{\gamma}\,\underline{\gamma}\,
\gamma_p\,\gamma_d\,\sigma\,\bar{\sigma}\,M_0]$ keeps $(x(\alpha), s(\alpha)) > 0$ and satisfies
`IsValidIPMStep`. -/
theorem validIPMStep_of_le_regIPMMinStepsize {d m : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) (g : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (xk : EuclideanSpace ℝ (Fin d)) (yk : EuclideanSpace ℝ (Fin m))
    {gammaBar gammaUnder gammaP gammaD σ sigmaBar M₀ α : ℝ}
    (hγU0 : 0 < gammaUnder) (hγB0 : 0 < gammaBar) (hσ0 : 0 < σ)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin m)}
    {s dx : EuclideanSpace ℝ (Fin d)} {dy : EuclideanSpace ℝ (Fin m)}
    {ds : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, 0 < x i) (hs : ∀ i : Fin d, 0 < s i)
    (hnbhd : InRegCentralPathNbhd H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD x y s)
    (hM₀ : ⟪x, s⟫_ℝ ≤ M₀)
    (hd : (H + ρ • 1).toEuclideanLin dx - Aᵀ.toEuclideanLin dy - ds =
      -((H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y - s))
    (hp : A.toEuclideanLin dx + δ • dy = -(A.toEuclideanLin x + δ • (y - yk) - b))
    (hcomp : ∀ i : Fin d,
      s i * dx i + x i * ds i =
        σ * (if d = 0 then 0 else ⟪x, s⟫_ℝ / (d : ℝ)) - x i * s i)
    (hα : α ∈ Set.Icc 0
      (regIPMMinStepsize d ρ δ gammaBar gammaUnder gammaP gammaD σ sigmaBar M₀)) :
    (∀ i : Fin d, 0 < (ipmTrialPoint x y s dx dy ds α).1 i) ∧
    (∀ i : Fin d, 0 < (ipmTrialPoint x y s dx dy ds α).2.2 i) ∧
    IsValidIPMStep H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD σ sigmaBar
      x y s dx dy ds α := by
  have hα0 : 0 ≤ α := hα.1
  have hα1 : α ≤ 1 := hα.2.trans
    (regIPMMinStepsize_le_one d ρ δ gammaBar gammaUnder gammaP gammaD σ sigmaBar M₀)
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, isValidIPMStep_iff.mpr
      ⟨hα0, hα1, hd, hp, hcomp, ?_, by simp [PiLp.inner_apply]⟩⟩
    rw [inRegCentralPathNbhd_iff] at hnbhd ⊢
    have hxs0 : ⟪x, s⟫_ℝ = 0 := by simp [PiLp.inner_apply]
    have hxs_t : ⟪(ipmTrialPoint x y s dx dy ds α).1,
        (ipmTrialPoint x y s dx dy ds α).2.2⟫_ℝ = 0 := by simp [PiLp.inner_apply]
    rw [hxs0, mul_zero, mul_zero] at hnbhd
    rw [ipmTrialPoint_primalResidual A b δ yk y dy x s dx ds α hp,
      norm_le_zero_iff.mp hnbhd.2.1, smul_zero, norm_zero,
      ipmTrialPoint_dualResidual H g A ρ xk x s dx ds y dy α hd,
      norm_le_zero_iff.mp hnbhd.2.2, smul_zero, norm_zero, hxs_t, mul_zero, mul_zero]
    exact ⟨fun i ↦ Fin.elim0 i, le_rfl, le_rfl⟩
  · obtain ⟨hN_pos, hxs_pos, hμ_pos⟩ := inner_pos_and_avg_pos_of_ne_zero hd0 hx hs
    set μ : ℝ := ⟪x, s⟫_ℝ / (d : ℝ)
    set K : ℝ := regIPMQuadBound d ρ δ gammaBar gammaUnder gammaP gammaD σ M₀
    have hK_pos : 0 < K :=
      lt_of_lt_of_le zero_lt_one (one_le_regIPMQuadBound hρ hδ hγU0 (hxs_pos.le.trans hM₀))
    have hquad := regIPM_scaled_quad_sum_le hd0 hH g A b hρ hδ xk yk hγU0 hσ0.le hM₀
      hx hs hnbhd hd hp (by simpa [hd0] using hcomp)
    rw [inRegCentralPathNbhd_iff] at hnbhd; simp only [hd0, ↓reduceIte] at hnbhd hcomp
    rcases hnbhd with ⟨hcent, hrP, hrD⟩
    have hγP : 0 ≤ gammaP := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hrP) hxs_pos
    have hγD : 0 ≤ gammaD := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hrD) hxs_pos
    have hα_min := hα.2; rw [regIPMMinStepsize_def] at hα_min; simp only [hd0, ↓reduceIte] at hα_min
    have hα₀ : α ≤ 1 / (2 * Real.sqrt (K / gammaUnder)) :=
      hα_min.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hα₁ : α ≤ σ * (1 - gammaUnder) / (K * (1 + gammaUnder / (d : ℝ))) :=
      hα_min.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hα₂ : α ≤ σ * (gammaBar - 1) / (K * (gammaBar / (d : ℝ) + 1)) :=
      hα_min.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hα₃ : α ≤ σ * (d : ℝ) / K :=
      hα_min.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have hα₄ : α ≤ (sigmaBar - σ) * (d : ℝ) / K :=
      hα_min.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
    set Q : ℝ := K * μ
    have hcoord_sq : ∀ i : Fin d,
        (Real.sqrt (s i / x i) * dx i) ^ 2 + (Real.sqrt (x i / s i) * ds i) ^ 2 ≤ Q := fun i ↦
      (Finset.single_le_sum (fun j _ ↦ by positivity) (Finset.mem_univ i)).trans hquad
    have hQ_entry : ∀ i : Fin d, |dx i * ds i| ≤ Q := fun i ↦ by
      linarith [(two_mul_abs_mul_le_scaled_sq (hx i) (hs i)).trans (hcoord_sq i),
        abs_nonneg (dx i * ds i)]
    have hQ_dot : |⟪dx, ds⟫_ℝ| ≤ Q := by
      rw [PiLp.inner_apply]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsum2 : 2 * ∑ i : Fin d, |⟪dx i, ds i⟫_ℝ| ≤ Q := by
        rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hquad
        have heq : |⟪dx i, ds i⟫_ℝ| = |dx i * ds i| := by simp [mul_comm]
        rw [heq]; exact two_mul_abs_mul_le_scaled_sq (hx i) (hs i)
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg ⟪dx i, ds i⟫_ℝ]
    have hQ_avg : |⟪dx, ds⟫_ℝ / (d : ℝ)| ≤ Q / (d : ℝ) := by
      rw [abs_div, abs_of_pos hN_pos]; exact div_le_div_of_nonneg_right hQ_dot hN_pos.le
    have hx_trial : ∀ i : Fin d, 0 < (x + α • dx) i := fun i ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact pos_add_mul_of_scaled_sq (hx i) (hs i) hμ_pos hγU0 hK_pos hα0 hα₀ (hcent i).1
        (le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hcoord_sq i))
    have hs_trial : ∀ i : Fin d, 0 < (s + α • ds) i := fun i ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact pos_add_mul_of_scaled_sq (hs i) (hx i) hμ_pos hγU0 hK_pos hα0 hα₀
        ((hcent i).1.trans_eq (mul_comm _ _))
        (le_trans (le_add_of_nonneg_left (sq_nonneg _)) (hcoord_sq i))
    refine ⟨hx_trial, hs_trial, ?_⟩
    rw [isValidIPMStep_iff]; simp only [hd0, ↓reduceIte, ipmTrialPoint_apply]
    have hinner_eq : ⟪x + α • dx, s + α • ds⟫_ℝ =
        (1 - α + α * σ) * ⟪x, s⟫_ℝ + α ^ 2 * ⟪dx, ds⟫_ℝ :=
      ipmTrialPoint_inner_comp x s dx ds σ α (by simpa [hd0] using hcomp)
    have hxs_eq_dμ : ⟪x, s⟫_ℝ = (d : ℝ) * μ := by dsimp [μ]; field_simp [hN_pos.ne']
    have hinner_ge : (1 - α) * ⟪x, s⟫_ℝ ≤ ⟪x + α • dx, s + α • ds⟫_ℝ := by
      have hαQ_dot : α * Q ≤ σ * ⟪x, s⟫_ℝ := by
        rw [hxs_eq_dμ]; dsimp [Q]
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right ((le_div_iff₀ hK_pos).mp hα₃) hμ_pos.le
      have hfac : 0 ≤ σ * ⟪x, s⟫_ℝ + α * ⟪dx, ds⟫_ℝ := by
        linarith [mul_le_mul_of_nonneg_left (abs_le.mp hQ_dot).1 hα0]
      have hdiff : ⟪x + α • dx, s + α • ds⟫_ℝ - (1 - α) * ⟪x, s⟫_ℝ =
          α * (σ * ⟪x, s⟫_ℝ + α * ⟪dx, ds⟫_ℝ) := by rw [hinner_eq]; ring
      linarith [mul_nonneg hα0 hfac]
    refine ⟨hα0, hα1, hd, hp, hcomp, ?_, ?_⟩
    · rw [inRegCentralPathNbhd_iff]; simp only [hd0, ↓reduceIte]
      have hμ_eq : ⟪x + α • dx, s + α • ds⟫_ℝ / (d : ℝ) =
          (1 - α + α * σ) * μ + α ^ 2 * (⟪dx, ds⟫_ℝ / (d : ℝ)) := by
        rw [hinner_eq]; dsimp [μ]; ring
      have hden1_pos : 0 < K * (1 + gammaUnder / (d : ℝ)) := by positivity
      have hden2_pos : 0 < K * (gammaBar / (d : ℝ) + 1) := by positivity
      have hcent1_α : α * (Q + gammaUnder * (Q / (d : ℝ))) ≤ σ * (1 - gammaUnder) * μ := by
        have h2 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hden1_pos).mp hα₁) hμ_pos.le
        have heq : α * (K * (1 + gammaUnder / (d : ℝ))) * μ =
            α * (Q + gammaUnder * (Q / (d : ℝ))) := by dsimp [Q]; ring
        linarith
      have hcent2_α : α * (gammaBar * (Q / (d : ℝ)) + Q) ≤ σ * (gammaBar - 1) * μ := by
        have h2 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hden2_pos).mp hα₂) hμ_pos.le
        have heq : α * (K * (gammaBar / (d : ℝ) + 1)) * μ =
            α * (gammaBar * (Q / (d : ℝ)) + Q) := by dsimp [Q]; ring
        linarith
      refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [ipmTrialPoint_comp_apply x s dx ds σ μ α hcomp i, hμ_eq]
        exact trial_centrality_lower hα0 hα1 hγU0.le (hcent i).1 hcent1_α
          (abs_le.mp (hQ_entry i)).1 (abs_le.mp hQ_avg).2
      · rw [ipmTrialPoint_comp_apply x s dx ds σ μ α hcomp i, hμ_eq]
        exact trial_centrality_upper hα0 hα1 (by positivity) (hcent i).2 hcent2_α
          (abs_le.mp (hQ_entry i)).2 (abs_le.mp hQ_avg).1
      · exact trial_residual_le hα1 hγP
          (ipmTrialPoint_primalResidual A b δ yk y dy x s dx ds α hp) hrP hinner_ge
      · exact trial_residual_le hα1 hγD
          (ipmTrialPoint_dualResidual H g A ρ xk x s dx ds y dy α hd) hrD hinner_ge
    · have hαQ_arm : α * Q ≤ (sigmaBar - σ) * ⟪x, s⟫_ℝ := by
        rw [hxs_eq_dμ]; dsimp [Q]
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right ((le_div_iff₀ hK_pos).mp hα₄) hμ_pos.le
      have hfac : 0 ≤ (sigmaBar - σ) * ⟪x, s⟫_ℝ - α * ⟪dx, ds⟫_ℝ := by
        linarith [mul_le_mul_of_nonneg_left (abs_le.mp hQ_dot).2 hα0]
      have hdiff : (1 - (1 - sigmaBar) * α) * ⟪x, s⟫_ℝ - ⟪x + α • dx, s + α • ds⟫_ℝ =
          α * ((sigmaBar - σ) * ⟪x, s⟫_ℝ - α * ⟪dx, ds⟫_ℝ) := by rw [hinner_eq]; ring
      linarith [mul_nonneg hα0 hfac]

/-- Set of valid stepsizes $\alpha \in [0, 1]$ maintaining nonnegativity, membership in
$\mathcal{N}_k$, and the Armijo complementarity reduction. -/
def validIPMStepSet {d m : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (g : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (ρ δ : ℝ)
    (xk : EuclideanSpace ℝ (Fin d)) (yk : EuclideanSpace ℝ (Fin m))
    (gammaBar gammaUnder gammaP gammaD σ sigmaBar : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin m))
    (s dx : EuclideanSpace ℝ (Fin d)) (dy : EuclideanSpace ℝ (Fin m))
    (ds : EuclideanSpace ℝ (Fin d)) : Set ℝ :=
  {α : ℝ |
    (∀ i : Fin d, 0 ≤ (ipmTrialPoint x y s dx dy ds α).1 i ∧
      0 ≤ (ipmTrialPoint x y s dx dy ds α).2.2 i) ∧
    IsValidIPMStep H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD σ sigmaBar
      x y s dx dy ds α}

/-- Definitional unfolding of `validIPMStepSet`. -/
theorem validIPMStepSet_def {d m : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ δ : ℝ) (xk : EuclideanSpace ℝ (Fin d))
    (yk : EuclideanSpace ℝ (Fin m)) (gammaBar gammaUnder gammaP gammaD σ sigmaBar : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin m))
    (s dx : EuclideanSpace ℝ (Fin d)) (dy : EuclideanSpace ℝ (Fin m))
    (ds : EuclideanSpace ℝ (Fin d)) :
    validIPMStepSet H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD σ sigmaBar
      x y s dx dy ds =
      {α : ℝ |
        (∀ i : Fin d, 0 ≤ (ipmTrialPoint x y s dx dy ds α).1 i ∧
          0 ≤ (ipmTrialPoint x y s dx dy ds α).2.2 i) ∧
        IsValidIPMStep H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD σ sigmaBar
          x y s dx dy ds α} := by rfl

/-- Membership characterization for `validIPMStepSet`. -/
@[simp, grind =]
theorem mem_validIPMStepSet_iff {d m : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    {g : EuclideanSpace ℝ (Fin d)} {A : Matrix (Fin m) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ρ δ : ℝ} {xk : EuclideanSpace ℝ (Fin d)}
    {yk : EuclideanSpace ℝ (Fin m)} {gammaBar gammaUnder gammaP gammaD σ sigmaBar : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin m)}
    {s dx : EuclideanSpace ℝ (Fin d)} {dy : EuclideanSpace ℝ (Fin m)}
    {ds : EuclideanSpace ℝ (Fin d)} {α : ℝ} :
    α ∈ validIPMStepSet H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD σ sigmaBar
      x y s dx dy ds ↔
      (∀ i : Fin d, 0 ≤ (ipmTrialPoint x y s dx dy ds α).1 i ∧
        0 ≤ (ipmTrialPoint x y s dx dy ds α).2.2 i) ∧
      IsValidIPMStep H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD σ sigmaBar
        x y s dx dy ds α := by rfl

private lemma isClosed_validIPMStepSet {d m : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (g : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (ρ δ : ℝ)
    (xk : EuclideanSpace ℝ (Fin d)) (yk : EuclideanSpace ℝ (Fin m))
    (gammaBar gammaUnder gammaP gammaD σ sigmaBar : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin m))
    (s dx : EuclideanSpace ℝ (Fin d)) (dy : EuclideanSpace ℝ (Fin m))
    (ds : EuclideanSpace ℝ (Fin d)) :
    IsClosed (validIPMStepSet H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD σ sigmaBar
      x y s dx dy ds) := by
  have hx_cont : Continuous (fun α : ℝ ↦ x + α • dx) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hs_cont : Continuous (fun α : ℝ ↦ s + α • ds) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hinner_cont : Continuous (fun α : ℝ ↦ ⟪x + α • dx, s + α • ds⟫_ℝ) :=
    hx_cont.inner hs_cont
  have hμ_cont : Continuous (fun α : ℝ ↦
      if d = 0 then (0 : ℝ) else ⟪x + α • dx, s + α • ds⟫_ℝ / (d : ℝ)) := by
    split_ifs
    · exact continuous_const
    · exact hinner_cont.div_const _
  have hcoord_x : ∀ i : Fin d, Continuous (fun α : ℝ ↦ (x + α • dx) i) := fun i ↦ by
    have heq : (fun α : ℝ ↦ (x + α • dx) i) = fun α : ℝ ↦ x i + α * dx i := by ext α; simp
    rw [heq]; exact continuous_const.add (continuous_id.mul continuous_const)
  have hcoord_s : ∀ i : Fin d, Continuous (fun α : ℝ ↦ (s + α • ds) i) := fun i ↦ by
    have heq : (fun α : ℝ ↦ (s + α • ds) i) = fun α : ℝ ↦ s i + α * ds i := by ext α; simp
    rw [heq]; exact continuous_const.add (continuous_id.mul continuous_const)
  have hrP_cont : Continuous (fun α : ℝ ↦
      ‖A.toEuclideanLin (x + α • dx) + δ • ((y + α • dy) - yk) - b‖) := by
    have heq : (fun α : ℝ ↦ ‖A.toEuclideanLin (x + α • dx) + δ • ((y + α • dy) - yk) - b‖) =
        fun α : ℝ ↦ ‖(A.toEuclideanLin x + δ • (y - yk) - b) +
          α • (A.toEuclideanLin dx + δ • dy)‖ := by
      ext α; congr 1; ext j; rw [A.toEuclideanLin.map_add, A.toEuclideanLin.map_smul]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [heq]; exact (continuous_const.add (continuous_id.smul continuous_const)).norm
  have hrD_cont : Continuous (fun α : ℝ ↦
      ‖(H + ρ • 1).toEuclideanLin (x + α • dx) + (g - ρ • xk) -
        Aᵀ.toEuclideanLin (y + α • dy) - (s + α • ds)‖) := by
    have heq : (fun α : ℝ ↦ ‖(H + ρ • 1).toEuclideanLin (x + α • dx) + (g - ρ • xk) -
          Aᵀ.toEuclideanLin (y + α • dy) - (s + α • ds)‖) =
        fun α : ℝ ↦ ‖((H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y - s) +
          α • ((H + ρ • 1).toEuclideanLin dx - Aᵀ.toEuclideanLin dy - ds)‖ := by
      ext α; congr 1; ext i
      rw [(H + ρ • 1).toEuclideanLin.map_add, (H + ρ • 1).toEuclideanLin.map_smul,
        Aᵀ.toEuclideanLin.map_add, Aᵀ.toEuclideanLin.map_smul]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [heq]; exact (continuous_const.add (continuous_id.smul continuous_const)).norm
  have h_and : ∀ {p q : ℝ → Prop},
      IsClosed {α | p α} → IsClosed {α | q α} → IsClosed {α | p α ∧ q α} :=
    fun hp hq ↦ hp.inter hq
  have h_all : ∀ {p : Fin d → ℝ → Prop},
      (∀ i, IsClosed {α | p i α}) → IsClosed {α | ∀ i, p i α} := fun hp ↦ by
    convert isClosed_iInter hp using 1; ext α; simp
  rw [validIPMStepSet_def]
  simp only [ipmTrialPoint_apply, isValidIPMStep_iff, inRegCentralPathNbhd_iff]
  exact h_and
    (h_all fun i ↦ h_and (isClosed_le continuous_const (hcoord_x i))
      (isClosed_le continuous_const (hcoord_s i)))
    (h_and (isClosed_le continuous_const continuous_id)
      (h_and (isClosed_le continuous_id continuous_const)
        (h_and isClosed_const (h_and isClosed_const (h_and isClosed_const
          (h_and
            (h_and
              (h_all fun i ↦
                h_and (isClosed_le (continuous_const.mul hμ_cont) ((hcoord_x i).mul (hcoord_s i)))
                  (isClosed_le ((hcoord_x i).mul (hcoord_s i)) (continuous_const.mul hμ_cont)))
              (h_and (isClosed_le hrP_cont (continuous_const.mul hinner_cont))
                (isClosed_le hrD_cont (continuous_const.mul hinner_cont))))
            (isClosed_le hinner_cont
              ((continuous_const.sub (continuous_const.mul continuous_id)).mul
                continuous_const))))))))

/-- Existence of the maximum valid line-search stepsize $\alpha_{\max} \in [\alpha_{\min}, 1]$ for
every positive iterate $(x, y, s) \in \mathcal{N}_k$ with $\langle x, s \rangle \le M_0$. -/
theorem exists_isGreatest_validIPMStep {d m : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) (g : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (xk : EuclideanSpace ℝ (Fin d)) (yk : EuclideanSpace ℝ (Fin m))
    {gammaBar gammaUnder gammaP gammaD σ sigmaBar M₀ : ℝ}
    (hγU0 : 0 < gammaUnder) (hγU1 : gammaUnder < 1) (hγB1 : 1 < gammaBar)
    (hσ0 : 0 < σ) (hσσ : σ < sigmaBar)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin m)}
    {s dx : EuclideanSpace ℝ (Fin d)} {dy : EuclideanSpace ℝ (Fin m)}
    {ds : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, 0 < x i) (hs : ∀ i : Fin d, 0 < s i)
    (hnbhd : InRegCentralPathNbhd H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD x y s)
    (hM₀ : ⟪x, s⟫_ℝ ≤ M₀)
    (hd : (H + ρ • 1).toEuclideanLin dx - Aᵀ.toEuclideanLin dy - ds =
      -((H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y - s))
    (hp : A.toEuclideanLin dx + δ • dy = -(A.toEuclideanLin x + δ • (y - yk) - b))
    (hcomp : ∀ i : Fin d,
      s i * dx i + x i * ds i =
        σ * (if d = 0 then 0 else ⟪x, s⟫_ℝ / (d : ℝ)) - x i * s i) :
    ∃ αMax : ℝ,
      IsGreatest
        (validIPMStepSet H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD σ sigmaBar
          x y s dx dy ds) αMax ∧
      regIPMMinStepsize d ρ δ gammaBar gammaUnder gammaP gammaD σ sigmaBar M₀ ≤ αMax ∧
      αMax ≤ 1 := by
  let S := validIPMStepSet H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD σ sigmaBar
    x y s dx dy ds
  let αMin := regIPMMinStepsize d ρ δ gammaBar gammaUnder gammaP gammaD σ sigmaBar M₀
  have hxs_nn : 0 ≤ ⟪x, s⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hs i).le (hx i).le
  have hαMin_pos : 0 < αMin :=
    regIPMMinStepsize_pos hρ hδ hγU0 hγU1 hγB1 hσ0 hσσ (hxs_nn.trans hM₀)
  obtain ⟨hx_pos, hs_pos, hvalid⟩ :=
    validIPMStep_of_le_regIPMMinStepsize hH g A b hρ hδ xk yk hγU0 (zero_lt_one.trans hγB1) hσ0
      hx hs hnbhd hM₀ hd hp hcomp ⟨hαMin_pos.le, le_rfl⟩
  have hαMin_mem : αMin ∈ S := ⟨fun i ↦ ⟨(hx_pos i).le, (hs_pos i).le⟩, hvalid⟩
  have hne : S.Nonempty := ⟨αMin, hαMin_mem⟩
  have hbdd : BddAbove S := ⟨1, fun α hα ↦ hα.2.2.1⟩
  have hclosed : IsClosed S :=
    isClosed_validIPMStepSet H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD σ sigmaBar
      x y s dx dy ds
  refine ⟨sSup S, ⟨hclosed.csSup_mem hne hbdd, fun α hα ↦ le_csSup hbdd hα⟩,
    le_csSup hbdd hαMin_mem, csSup_le hne fun α hα ↦ hα.2.2.1⟩

private lemma tendsto_zero_of_norm_le_mul {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E} {u : ℕ → ℝ} (γ : ℝ)
    (hu : Tendsto u atTop (𝓝 0)) (hf : ∀ j : ℕ, ‖f j‖ ≤ γ * u j) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupp : Tendsto (fun j ↦ γ * u j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hu.const_mul γ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp
    (fun _ ↦ norm_nonneg _) hf

private lemma tendsto_comp_and_residuals_zero_of_armijo {d m : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (g : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (ρ δ : ℝ)
    (xk : EuclideanSpace ℝ (Fin d)) (yk : EuclideanSpace ℝ (Fin m))
    {gammaBar gammaUnder gammaP gammaD sigmaBar αMin : ℝ}
    (hσBar0 : 0 < sigmaBar) (hσBar1 : sigmaBar < 1) (hαMin : 0 < αMin)
    {x s : ℕ → EuclideanSpace ℝ (Fin d)} {y : ℕ → EuclideanSpace ℝ (Fin m)} {α : ℕ → ℝ}
    (hα : ∀ j : ℕ, α j ∈ Set.Icc αMin 1)
    (hxs : ∀ j : ℕ, ∀ i : Fin d, 0 ≤ x j i ∧ 0 ≤ s j i)
    (hnbhd : ∀ j : ℕ,
      InRegCentralPathNbhd H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD (x j) (y j) (s j))
    (harmijo : ∀ j : ℕ, ⟪x (j + 1), s (j + 1)⟫_ℝ ≤ (1 - (1 - sigmaBar) * α j) * ⟪x j, s j⟫_ℝ) :
    (∀ j : ℕ, ⟪x j, s j⟫_ℝ ≤ (1 - (1 - sigmaBar) * αMin) ^ j * ⟪x 0, s 0⟫_ℝ) ∧
    Tendsto (fun j ↦ ⟪x j, s j⟫_ℝ) atTop (𝓝 0) ∧
    Tendsto (fun j ↦ A.toEuclideanLin (x j) + δ • (y j - yk) - b) atTop (𝓝 0) ∧
    Tendsto
      (fun j ↦ (H + ρ • 1).toEuclideanLin (x j) + (g - ρ • xk) - Aᵀ.toEuclideanLin (y j) - s j)
      atTop (𝓝 0) := by
  let r : ℝ := (1 - sigmaBar) * αMin
  have h1σ : 0 < 1 - sigmaBar := sub_pos.mpr hσBar1
  have hr_pos : 0 < r := mul_pos h1σ hαMin
  have hr_lt1 : r < 1 := by
    have h1 : (1 - sigmaBar) * αMin ≤ (1 - sigmaBar) * 1 :=
      mul_le_mul_of_nonneg_left ((hα 0).1.trans (hα 0).2) h1σ.le
    linarith
  have hinner_nn : ∀ j : ℕ, 0 ≤ ⟪x j, s j⟫_ℝ := fun j ↦ by
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hxs j i).2 (hxs j i).1
  have hdecay : ∀ j : ℕ, ⟪x j, s j⟫_ℝ ≤ (1 - r) ^ j * ⟪x 0, s 0⟫_ℝ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep_le : 1 - (1 - sigmaBar) * α j ≤ 1 - r := by
        linarith [mul_le_mul_of_nonneg_left (hα j).1 h1σ.le]
      calc
        ⟪x (j + 1), s (j + 1)⟫_ℝ
            ≤ (1 - (1 - sigmaBar) * α j) * ⟪x j, s j⟫_ℝ := harmijo j
        _ ≤ (1 - r) * ⟪x j, s j⟫_ℝ := mul_le_mul_of_nonneg_right hstep_le (hinner_nn j)
        _ ≤ (1 - r) * ((1 - r) ^ j * ⟪x 0, s 0⟫_ℝ) :=
            mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hr_lt1.le)
        _ = (1 - r) ^ (j + 1) * ⟪x 0, s 0⟫_ℝ := by ring
  have hpow_lim : Tendsto (fun j : ℕ ↦ (1 - r) ^ j * ⟪x 0, s 0⟫_ℝ) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr_lt1.le)
      (sub_lt_self 1 hr_pos)
    simpa only [zero_mul] using h0.mul_const ⟪x 0, s 0⟫_ℝ
  have hcomp_lim : Tendsto (fun j ↦ ⟪x j, s j⟫_ℝ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_lim hinner_nn hdecay
  exact ⟨hdecay, hcomp_lim,
    tendsto_zero_of_norm_le_mul gammaP hcomp_lim (fun j ↦ (hnbhd j).2.1),
    tendsto_zero_of_norm_le_mul gammaD hcomp_lim (fun j ↦ (hnbhd j).2.2)⟩

/-- Unconditional polynomial iteration complexity and global convergence of the regularized
infeasible IPM under the maximum valid step rule: without any assumed step-size lower bound,
every step satisfies $\alpha_j \ge \alpha_{\min} > 0$, complementarity decays geometrically with
rate $1 - (1 - \bar{\sigma})\alpha_{\min}$, reaching $\langle x_j, s_j \rangle \le \varepsilon$ and
residual bounds $O(\varepsilon)$ within
$\lceil \log(\langle x_0, s_0 \rangle / \varepsilon) / ((1 - \bar{\sigma}) \alpha_{\min}) \rceil$
iterations, and complementarity plus primal and dual residuals converge to `0`. -/
theorem regIPM_polynomial_convergence {d m : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) (g : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (xk : EuclideanSpace ℝ (Fin d)) (yk : EuclideanSpace ℝ (Fin m))
    {gammaBar gammaUnder gammaP gammaD σ sigmaBar : ℝ}
    (hγU0 : 0 < gammaUnder) (hγU1 : gammaUnder < 1) (hγB1 : 1 < gammaBar)
    (hσ0 : 0 < σ) (hσσ : σ < sigmaBar) (hσBar1 : sigmaBar < 1)
    {x s dx ds : ℕ → EuclideanSpace ℝ (Fin d)} {y dy : ℕ → EuclideanSpace ℝ (Fin m)}
    {α : ℕ → ℝ}
    (hx0_nn : ∀ i : Fin d, 0 ≤ x 0 i ∧ 0 ≤ s 0 i)
    (hnbhd0 : InRegCentralPathNbhd H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD
      (x 0) (y 0) (s 0))
    (hstep : ∀ j : ℕ,
      (⟪x j, s j⟫_ℝ = 0 ∧ x (j + 1) = x j ∧ y (j + 1) = y j ∧ s (j + 1) = s j ∧ α j = 1) ∨
      (0 < ⟪x j, s j⟫_ℝ ∧
        IsGreatest
          (validIPMStepSet H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD σ sigmaBar
            (x j) (y j) (s j) (dx j) (dy j) (ds j))
          (α j) ∧
        ipmTrialPoint (x j) (y j) (s j) (dx j) (dy j) (ds j) (α j) =
          (x (j + 1), y (j + 1), s (j + 1)))) :
    let αMin :=
      regIPMMinStepsize d ρ δ gammaBar gammaUnder gammaP gammaD σ sigmaBar ⟪x 0, s 0⟫_ℝ
    0 < αMin ∧ αMin ≤ 1 ∧
    (∀ j : ℕ, α j ∈ Set.Icc αMin 1) ∧
    (∀ j : ℕ, ⟪x j, s j⟫_ℝ ≤ (1 - (1 - sigmaBar) * αMin) ^ j * ⟪x 0, s 0⟫_ℝ) ∧
    (∀ ε : ℝ, 0 < ε → ∀ j : ℕ,
      Nat.ceil (Real.log (⟪x 0, s 0⟫_ℝ / ε) / ((1 - sigmaBar) * αMin)) ≤ j →
        ⟪x j, s j⟫_ℝ ≤ ε ∧
        ‖A.toEuclideanLin (x j) + δ • (y j - yk) - b‖ ≤ max gammaP 0 * ε ∧
        ‖(H + ρ • 1).toEuclideanLin (x j) + (g - ρ • xk) - Aᵀ.toEuclideanLin (y j) - s j‖ ≤
          max gammaD 0 * ε) ∧
    Tendsto (fun j ↦ ⟪x j, s j⟫_ℝ) atTop (𝓝 0) ∧
    Tendsto (fun j ↦ A.toEuclideanLin (x j) + δ • (y j - yk) - b) atTop (𝓝 0) ∧
    Tendsto
      (fun j ↦ (H + ρ • 1).toEuclideanLin (x j) + (g - ρ • xk) - Aᵀ.toEuclideanLin (y j) - s j)
      atTop (𝓝 0) := by
  set αMin := regIPMMinStepsize d ρ δ gammaBar gammaUnder gammaP gammaD σ sigmaBar ⟪x 0, s 0⟫_ℝ
  have hxs0_nn : 0 ≤ ⟪x 0, s 0⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx0_nn i).2 (hx0_nn i).1
  have hαMin_pos : 0 < αMin :=
    regIPMMinStepsize_pos hρ hδ hγU0 hγU1 hγB1 hσ0 hσσ hxs0_nn
  have hαMin_le1 : αMin ≤ 1 :=
    regIPMMinStepsize_le_one d ρ δ gammaBar gammaUnder gammaP gammaD σ sigmaBar ⟪x 0, s 0⟫_ℝ
  let r : ℝ := (1 - sigmaBar) * αMin
  have h1σ : 0 < 1 - sigmaBar := sub_pos.mpr hσBar1
  have hr_pos : 0 < r := mul_pos h1σ hαMin_pos
  have hr_lt1 : r < 1 := by
    have h1 : (1 - sigmaBar) * αMin ≤ (1 - sigmaBar) * 1 :=
      mul_le_mul_of_nonneg_left hαMin_le1 h1σ.le
    linarith
  have hstep_aux : ∀ j : ℕ,
      (∀ i : Fin d, 0 ≤ x j i ∧ 0 ≤ s j i) →
      InRegCentralPathNbhd H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD (x j) (y j) (s j) →
      ⟪x j, s j⟫_ℝ ≤ (1 - r) ^ j * ⟪x 0, s 0⟫_ℝ →
      α j ∈ Set.Icc αMin 1 ∧
      ⟪x (j + 1), s (j + 1)⟫_ℝ ≤ (1 - (1 - sigmaBar) * α j) * ⟪x j, s j⟫_ℝ ∧
      (∀ i : Fin d, 0 ≤ x (j + 1) i ∧ 0 ≤ s (j + 1) i) ∧
      InRegCentralPathNbhd H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD
        (x (j + 1)) (y (j + 1)) (s (j + 1)) ∧
      ⟪x (j + 1), s (j + 1)⟫_ℝ ≤ (1 - r) ^ (j + 1) * ⟪x 0, s 0⟫_ℝ := by
    intro j hnn_j hnbhd_j hdec_j
    have hxsj_le0 : ⟪x j, s j⟫_ℝ ≤ ⟪x 0, s 0⟫_ℝ := by
      have hpow_le1 : (1 - r) ^ j ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr hr_lt1.le) (sub_lt_self 1 hr_pos).le
      exact hdec_j.trans ((mul_le_mul_of_nonneg_right hpow_le1 hxs0_nn).trans_eq (one_mul _))
    rcases hstep j with ⟨hz0, hxj, hyj, hsj, hα1⟩ | ⟨hxsj_pos, hgreat, htrial⟩
    · refine ⟨by rw [hα1]; exact ⟨hαMin_le1, le_rfl⟩, by rw [hxj, hsj, hz0, mul_zero], ?_⟩
      rw [hxj, hyj, hsj]
      refine ⟨hnn_j, hnbhd_j, ?_⟩
      rw [hz0]; exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hr_lt1.le) _) hxs0_nn
    · have hd0 : d ≠ 0 := fun hd_eq ↦ by subst hd_eq; simp [PiLp.inner_apply] at hxsj_pos
      have hN_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      have hpos_j : ∀ i : Fin d, 0 < x j i ∧ 0 < s j i := fun i ↦ by
        have hcent := (inRegCentralPathNbhd_iff.mp hnbhd_j).1 i
        simp only [hd0, ↓reduceIte] at hcent
        have hprod_pos : 0 < x j i * s j i :=
          lt_of_lt_of_le (mul_pos hγU0 (div_pos hxsj_pos hN_pos)) hcent.1
        exact ⟨lt_of_le_of_ne (hnn_j i).1 fun h0 ↦ by rw [← h0, zero_mul] at hprod_pos; linarith,
          lt_of_le_of_ne (hnn_j i).2 fun h0 ↦ by rw [← h0, mul_zero] at hprod_pos; linarith⟩
      rcases hgreat.1 with ⟨hnn_next, hvalid_j⟩
      rcases isValidIPMStep_iff.mp hvalid_j with
        ⟨_, hα1, hd_j, hp_j, hcomp_j, hnbhd_next, harm_j⟩
      obtain ⟨hx_min, hs_min, hvalid_min⟩ :=
        validIPMStep_of_le_regIPMMinStepsize hH g A b hρ hδ xk yk hγU0 (zero_lt_one.trans hγB1)
          hσ0 (fun i ↦ (hpos_j i).1) (fun i ↦ (hpos_j i).2) hnbhd_j hxsj_le0 hd_j hp_j hcomp_j
          ⟨hαMin_pos.le, le_rfl⟩
      have hαMin_le_αj : αMin ≤ α j :=
        hgreat.2 ⟨fun i ↦ ⟨(hx_min i).le, (hs_min i).le⟩, hvalid_min⟩
      have hxj1 : (ipmTrialPoint (x j) (y j) (s j) (dx j) (dy j) (ds j) (α j)).1 = x (j + 1) :=
        congrArg Prod.fst htrial
      have hyj1 : (ipmTrialPoint (x j) (y j) (s j) (dx j) (dy j) (ds j) (α j)).2.1 =
          y (j + 1) := congrArg (Prod.fst ∘ Prod.snd) htrial
      have hsj1 : (ipmTrialPoint (x j) (y j) (s j) (dx j) (dy j) (ds j) (α j)).2.2 =
          s (j + 1) := congrArg (Prod.snd ∘ Prod.snd) htrial
      rw [hxj1, hsj1] at hnn_next harm_j
      rw [hxj1, hyj1, hsj1] at hnbhd_next
      have hstep_le : 1 - (1 - sigmaBar) * α j ≤ 1 - r := by
        linarith [mul_le_mul_of_nonneg_left hαMin_le_αj h1σ.le]
      have hdec_next : ⟪x (j + 1), s (j + 1)⟫_ℝ ≤ (1 - r) ^ (j + 1) * ⟪x 0, s 0⟫_ℝ :=
        calc
          ⟪x (j + 1), s (j + 1)⟫_ℝ
              ≤ (1 - (1 - sigmaBar) * α j) * ⟪x j, s j⟫_ℝ := harm_j
          _ ≤ (1 - r) * ⟪x j, s j⟫_ℝ := mul_le_mul_of_nonneg_right hstep_le hxsj_pos.le
          _ ≤ (1 - r) * ((1 - r) ^ j * ⟪x 0, s 0⟫_ℝ) :=
              mul_le_mul_of_nonneg_left hdec_j (sub_nonneg.mpr hr_lt1.le)
          _ = (1 - r) ^ (j + 1) * ⟪x 0, s 0⟫_ℝ := by ring
      exact ⟨⟨hαMin_le_αj, hα1⟩, harm_j, hnn_next, hnbhd_next, hdec_next⟩
  have hind : ∀ j : ℕ,
      (∀ i : Fin d, 0 ≤ x j i ∧ 0 ≤ s j i) ∧
      InRegCentralPathNbhd H g A b ρ δ xk yk gammaBar gammaUnder gammaP gammaD (x j) (y j) (s j) ∧
      ⟪x j, s j⟫_ℝ ≤ (1 - r) ^ j * ⟪x 0, s 0⟫_ℝ := by
    intro j
    induction j with
    | zero => exact ⟨hx0_nn, hnbhd0, by simp⟩
    | succ j ih => exact (hstep_aux j ih.1 ih.2.1 ih.2.2).2.2
  have hα_mem : ∀ j : ℕ, α j ∈ Set.Icc αMin 1 :=
    fun j ↦ (hstep_aux j (hind j).1 (hind j).2.1 (hind j).2.2).1
  have harmijo_all : ∀ j : ℕ,
      ⟪x (j + 1), s (j + 1)⟫_ℝ ≤ (1 - (1 - sigmaBar) * α j) * ⟪x j, s j⟫_ℝ :=
    fun j ↦ (hstep_aux j (hind j).1 (hind j).2.1 (hind j).2.2).2.1
  obtain ⟨hdecay, hcomp_lim, hrP_lim, hrD_lim⟩ :=
    tendsto_comp_and_residuals_zero_of_armijo H g A b ρ δ xk yk (hσ0.trans hσσ) hσBar1 hαMin_pos
      hα_mem (fun j ↦ (hind j).1) (fun j ↦ (hind j).2.1) harmijo_all
  refine ⟨hαMin_pos, hαMin_le1, hα_mem, hdecay, ?_, hcomp_lim, hrP_lim, hrD_lim⟩
  intro ε hε j hj
  have hxsj_nn : 0 ≤ ⟪x j, s j⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg ((hind j).1 i).2 ((hind j).1 i).1
  have hxsj_le_ε : ⟪x j, s j⟫_ℝ ≤ ε := by
    rcases le_or_gt ⟪x 0, s 0⟫_ℝ ε with hle0 | hgt0
    · have hpow_le1 : (1 - r) ^ j ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr hr_lt1.le) (sub_lt_self 1 hr_pos).le
      exact (hdecay j).trans ((mul_le_mul_of_nonneg_right hpow_le1 hxs0_nn).trans
        ((one_mul _).trans_le hle0))
    · have hxs0_pos : 0 < ⟪x 0, s 0⟫_ℝ := hε.trans hgt0
      have hceil : Real.log (⟪x 0, s 0⟫_ℝ / ε) / r ≤ (j : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hj)
      have hlog_le : Real.log (⟪x 0, s 0⟫_ℝ / ε) ≤ (j : ℝ) * r :=
        (div_le_iff₀ hr_pos).mp hceil
      have hneg_le : -((j : ℝ) * r) ≤ Real.log (ε / ⟪x 0, s 0⟫_ℝ) := by
        have hinv : -Real.log (⟪x 0, s 0⟫_ℝ / ε) = Real.log (ε / ⟪x 0, s 0⟫_ℝ) := by
          rw [← Real.log_inv, inv_div]
        linarith
      have h1mr_exp : (1 - r) ^ j ≤ Real.exp (-((j : ℝ) * r)) := by
        have hbase : 1 - r ≤ Real.exp (-r) := by
          simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-r)
        calc
          (1 - r) ^ j ≤ Real.exp (-r) ^ j :=
            pow_le_pow_left₀ (sub_nonneg.mpr hr_lt1.le) hbase j
          _ = Real.exp ((j : ℝ) * (-r)) := (Real.exp_nat_mul (-r) j).symm
          _ = Real.exp (-((j : ℝ) * r)) := by ring_nf
      have hexp_le : Real.exp (-((j : ℝ) * r)) ≤ ε / ⟪x 0, s 0⟫_ℝ :=
        (Real.exp_le_exp.mpr hneg_le).trans_eq (Real.exp_log (div_pos hε hxs0_pos))
      calc
        ⟪x j, s j⟫_ℝ ≤ (1 - r) ^ j * ⟪x 0, s 0⟫_ℝ := hdecay j
        _ ≤ (ε / ⟪x 0, s 0⟫_ℝ) * ⟪x 0, s 0⟫_ℝ :=
            mul_le_mul_of_nonneg_right (h1mr_exp.trans hexp_le) hxs0_pos.le
        _ = ε := div_mul_cancel₀ ε hxs0_pos.ne'
  have hrPj : ‖A.toEuclideanLin (x j) + δ • (y j - yk) - b‖ ≤ max gammaP 0 * ε :=
    ((hind j).2.1.2.1).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hxsj_nn).trans
      (mul_le_mul_of_nonneg_left hxsj_le_ε (le_max_right _ _)))
  have hrDj : ‖(H + ρ • 1).toEuclideanLin (x j) + (g - ρ • xk) - Aᵀ.toEuclideanLin (y j) - s j‖ ≤
      max gammaD 0 * ε :=
    ((hind j).2.1.2.2).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hxsj_nn).trans
      (mul_le_mul_of_nonneg_left hxsj_le_ε (le_max_right _ _)))
  exact ⟨hxsj_le_ε, hrPj, hrDj⟩

/-- Explicit 1D counterexample ($d = 1, m = 1$) showing that omitting the linear objective term
$+\mathbf{g}$ in the printed dual-residual bound of $\mathcal{N}_k$ excludes exact regularized
central-path points near optimality whenever $\mathbf{g} \neq 0$. -/
theorem exists_counterexample_nbhd_missing_g :
    ∃ (H : Matrix (Fin 1) (Fin 1) ℝ) (g : EuclideanSpace ℝ (Fin 1))
      (A : Matrix (Fin 1) (Fin 1) ℝ) (b : EuclideanSpace ℝ (Fin 1)) (ρ δ : ℝ)
      (xk : EuclideanSpace ℝ (Fin 1)) (yk : EuclideanSpace ℝ (Fin 1)),
      H.PosSemidef ∧ 0 < ρ ∧ 0 < δ ∧
      (MonotoneOperator.zeroSet
        (saddleOperator
          (Matrix.fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℝ) 0 0 H)
          (WithLp.toLp 2 (Sum.elim Fin.elim0 g.ofLp))
          (Matrix.of fun j ↦ Sum.elim Fin.elim0 (A j))
          b)).Nonempty ∧
      ∀ gammaD : ℝ, 0 < gammaD →
        ∃ (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 1))
          (s : EuclideanSpace ℝ (Fin 1)),
          (∀ i : Fin 1, 0 < x i ∧ 0 < s i) ∧
          A.toEuclideanLin x + δ • (y - yk) - b = 0 ∧
          (H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y - s = 0 ∧
          InRegCentralPathNbhd H g A b ρ δ xk yk 2 (1 / 2) 1 gammaD x y s ∧
          ¬ (‖(H + ρ • 1).toEuclideanLin x - ρ • xk - Aᵀ.toEuclideanLin y - s‖ ≤
              gammaD * ⟪x, s⟫_ℝ) := by
  let H : Matrix (Fin 1) (Fin 1) ℝ := 0
  let g : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![10]
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let b : EuclideanSpace ℝ (Fin 1) := 0
  let xk : EuclideanSpace ℝ (Fin 1) := 0
  let yk : EuclideanSpace ℝ (Fin 1) := 0
  have hzero : (0 : PrimalDualSpace 0 1 1) ∈
      MonotoneOperator.zeroSet
        (saddleOperator
          (Matrix.fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℝ) 0 0 H)
          (WithLp.toLp 2 (Sum.elim Fin.elim0 g.ofLp))
          (Matrix.of fun j ↦ Sum.elim Fin.elim0 (A j)) b) := by
    rw [mem_zeroSet_saddleOperator_iff_exists_kkt]
    refine ⟨![10], ?_⟩
    rw [isQPPrimalDualKKT_iff]
    refine ⟨?_, fun _ ↦ le_rfl, ?_, fun i ↦ by fin_cases i; norm_num, fun _ ↦ mul_zero _⟩
    · ext j; fin_cases j; simp [b, Matrix.mulVec, dotProduct]
    · ext (i | i)
      · exact i.elim0
      · fin_cases i; simp [H, g]
  refine ⟨H, g, A, b, 1, 1, xk, yk, Matrix.PosSemidef.zero, zero_lt_one, zero_lt_one,
    ⟨0, hzero⟩, fun gammaD hγD ↦ ?_⟩
  let t : ℝ := min (1 / 2) (1 / (4 * max gammaD 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_γ : t ≤ 1 / (4 * max gammaD 1) := min_le_right _ _
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]
  let y : EuclideanSpace ℝ (Fin 1) := 0
  let s : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![10 + t]
  have hxs : ⟪x, s⟫_ℝ = t * (10 + t) := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp [x, s, mul_comm]
  have hxs_pos : 0 < ⟪x, s⟫_ℝ := by rw [hxs]; positivity
  have hp_eq : A.toEuclideanLin x + (1 : ℝ) • (y - yk) - b = 0 := by simp [A, y, yk, b]
  have hd_eq : (H + (1 : ℝ) • 1).toEuclideanLin x + (g - (1 : ℝ) • xk) -
      Aᵀ.toEuclideanLin y - s = 0 := by
    ext i; fin_cases i
    simp [H, x, g, xk, A, y, s]; ring
  refine ⟨x, y, s, ?_, hp_eq, hd_eq, ?_, ?_⟩
  · intro i; fin_cases i
    have hx0 : x 0 = t := rfl
    have hs0 : s 0 = 10 + t := rfl
    rw [Fin.zero_eta, hx0, hs0]; exact ⟨ht_pos, by linarith⟩
  · rw [inRegCentralPathNbhd_iff]
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, div_one, hp_eq, hd_eq, norm_zero]
    refine ⟨fun i ↦ ?_, mul_nonneg zero_le_one hxs_pos.le, mul_nonneg hγD.le hxs_pos.le⟩
    fin_cases i
    have hx0 : x 0 = t := rfl
    have hs0 : s 0 = 10 + t := rfl
    rw [Fin.zero_eta, hx0, hs0, hxs]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hlit : (H + (1 : ℝ) • 1).toEuclideanLin x - (1 : ℝ) • xk - Aᵀ.toEuclideanLin y - s =
        -g := by
      ext i; fin_cases i
      simp [H, x, g, xk, A, y, s]
    have hnorm_g : ‖-g‖ = 10 := by
      rw [norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [g]
    rw [hlit, hnorm_g, hxs, not_le]
    have h1 : t * (10 + t) ≤ (21 / 2 : ℝ) * t := by nlinarith
    have h2 : gammaD * (t * (10 + t)) ≤ max gammaD 1 * ((21 / 2 : ℝ) * t) :=
      mul_le_mul (le_max_left _ _) h1 (by positivity) (by positivity)
    have hmax_pos : 0 < max gammaD 1 := lt_max_of_lt_right zero_lt_one
    have h3 : max gammaD 1 * ((21 / 2 : ℝ) * t) ≤ 21 / 8 := by
      have hmul := mul_le_mul_of_nonneg_left ht_le_γ
        (mul_pos hmax_pos (by norm_num : (0 : ℝ) < 21 / 2)).le
      have heq : max gammaD 1 * (21 / 2 : ℝ) * (1 / (4 * max gammaD 1)) = 21 / 8 := by
        field_simp [hmax_pos.ne']; ring
      linarith
    linarith

end CentralPathNeighborhood

/-! ### 3. PS-IPM Warm-Starting Bounds -/

section WarmStarting

/-- Metric-norm warm-starting inequality for the preconditioned proximal operator
$\mathcal{P} = \mathrm{saddleProxOp}$ at consecutive outer iterates $(z_{\mathrm{prev}}, z_k)$. -/
theorem warmStarting_metricNorm_bound {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (zPrev zk : PrimalDualSpace dFree dPos m) :
    MonotoneOperator.metricNorm (regMetricOp dFree dPos m ρ δ)
        (saddleProxOp H g A b ρ δ zk - zk) ≤
      MonotoneOperator.metricNorm (regMetricOp dFree dPos m ρ δ) (zk - zPrev) +
      MonotoneOperator.metricNorm (regMetricOp dFree dPos m ρ δ)
        (saddleProxOp H g A b ρ δ zPrev - zk) := by
  have hM := isMetricOperator_regMetricOp dFree dPos m hρ hδ
  have hsplit : saddleProxOp H g A b ρ δ zk - zk =
      (saddleProxOp H g A b ρ δ zk - saddleProxOp H g A b ρ δ zPrev) +
        (saddleProxOp H g A b ρ δ zPrev - zk) := by rw [sub_add_sub_cancel]
  have htri : MonotoneOperator.metricNorm (regMetricOp dFree dPos m ρ δ)
        (saddleProxOp H g A b ρ δ zk - zk) ≤
      MonotoneOperator.metricNorm (regMetricOp dFree dPos m ρ δ)
        (saddleProxOp H g A b ρ δ zk - saddleProxOp H g A b ρ δ zPrev) +
      MonotoneOperator.metricNorm (regMetricOp dFree dPos m ρ δ)
        (saddleProxOp H g A b ρ δ zPrev - zk) := by
    rw [hsplit]; exact MonotoneOperator.metricNorm_add_le hM _ _
  have hnonexp := metricNorm_saddleProxOp_sub_le hH g A b hρ hδ zk zPrev
  linarith

/-- Euclidean-norm warm-starting inequality for the preconditioned proximal operator
$\mathcal{P} = \mathrm{saddleProxOp}$ at consecutive outer iterates $(z_{\mathrm{prev}}, z_k)$. -/
theorem warmStarting_euclidean_bound {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (zPrev zk : PrimalDualSpace dFree dPos m) :
    ‖saddleProxOp H g A b ρ δ zk - zk‖ ≤
      (Real.sqrt (max ρ δ) / Real.sqrt (min ρ δ)) * ‖zk - zPrev‖ +
        ‖saddleProxOp H g A b ρ δ zPrev - zk‖ := by
  have hsplit : saddleProxOp H g A b ρ δ zk - zk =
      (saddleProxOp H g A b ρ δ zk - saddleProxOp H g A b ρ δ zPrev) +
        (saddleProxOp H g A b ρ δ zPrev - zk) := by rw [sub_add_sub_cancel]
  have htri : ‖saddleProxOp H g A b ρ δ zk - zk‖ ≤
      ‖saddleProxOp H g A b ρ δ zk - saddleProxOp H g A b ρ δ zPrev‖ +
        ‖saddleProxOp H g A b ρ δ zPrev - zk‖ := by
    rw [hsplit]; exact norm_add_le _ _
  have hnonexp := norm_saddleProxOp_sub_le hH g A b hρ hδ zk zPrev
  linarith

/-- Asymptotic vanishing of the warm-start proximal residual $\|\mathcal{P}(z_k) - z_k\| \to 0$
whenever $\|z_{k+1} - z_k\| \to 0$ and $\|\mathcal{P}(z_k) - z_{k+1}\| \to 0$. -/
theorem tendsto_proxResidual_zero_of_step_and_inexact_tendsto {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (z : ℕ → PrimalDualSpace dFree dPos m)
    (hstep : Tendsto (fun k ↦ ‖z (k + 1) - z k‖) atTop (𝓝 0))
    (hinexact : Tendsto (fun k ↦ ‖saddleProxOp H g A b ρ δ (z k) - z (k + 1)‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖saddleProxOp H g A b ρ δ (z k) - z k‖) atTop (𝓝 0) := by
  let η : ℝ := Real.sqrt (max ρ δ) / Real.sqrt (min ρ δ)
  have hupp : Tendsto
      (fun k ↦ η * ‖z (k + 1) - z k‖ + ‖saddleProxOp H g A b ρ δ (z k) - z (k + 1)‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hstep.const_mul η).add hinexact
  have hshift : Tendsto (fun k ↦ ‖saddleProxOp H g A b ρ δ (z (k + 1)) - z (k + 1)‖)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp
      (fun _ ↦ norm_nonneg _)
      (fun k ↦ warmStarting_euclidean_bound hH g A b hρ hδ (z k) (z (k + 1)))
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

end WarmStarting

end Papers.arxiv_2205_01775

end
