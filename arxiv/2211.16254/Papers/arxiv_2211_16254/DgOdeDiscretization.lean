module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric J. Ching, Ryan F. Johnson, Andrew D.
   Kercher, "Positivity-preserving and entropy-bounded discontinuous Galerkin method for the
   chemically reacting, compressible Euler equations. Part I: The one-dimensional case",
   arXiv:2211.16254, https://arxiv.org/abs/2211.16254, DOI:
   https://doi.org/10.1016/j.jcp.2024.112881. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Real.LogarithmicMean
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.NodalAdvection
public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import Papers.arxiv_2211_16254.Thermodynamics
public import Papers.arxiv_2211_16254.ChemicalKinetics
public import Papers.arxiv_2211_16254.EntropyVariables

/-!
# DGODE Discretization and Entropy-Conservative Two-Point Numerical State

Formalizes Sections 5.1, 5.3, and 5.3.1 of Eric J. Ching, Ryan F. Johnson, and Andrew D. Kercher,
*"Positivity-preserving and entropy-bounded discontinuous Galerkin method for the chemically
reacting, compressible Euler equations. Part I: The one-dimensional case"* (`arXiv:2211.16254`,
*J. Comput. Phys.* 505 (2024) 112881) under standard Lean axioms.

## Main declarations

* `upwindNumericalState`, `upwindBoundaryNumericalState`, `dgOdeElementResidual`,
  `IsDgOdeNewtonUpdate`, `dgOdeNewtonStep`, `dgOdeNewtonStep_isUpdate`, `dgOdeErrorNorm`,
  `SatisfiesDgOdeConvergence`, `SatisfiesConcentrationCriterion`: standard DGODE weak residual,
  Newton iteration, error norm convergence criterion, and species concentration nonnegativity
  criterion (Section 5.1).
* `sbpDgOdeElementResidual`, `projectedDgOdeElementResidual`, `meanValueNumericalState`,
  `meanValueNumericalState_symm`, `meanValueNumericalState_self`,
  `projectedDgOdeElementResidual_meanValue_eq`: Gauss–Lobatto summation-by-parts (SBP) temporal
  collocation residual and recovery from the two-point projected form via the mean-value state
  (Section 5.3).
* `polyJumpAvg`, `polyJumpAvg_one`, `polyJumpAvg_two`, `polyJumpAvg_three`, `polyJumpAvg_four`,
  `polyJumpAvg_comm`, `polyJumpAvg_self`, `pow_sub_pow_eq_polyJumpAvg`: polynomial jump averaging
  operators $\mathsf{f}_r(\alpha_L, \alpha_R)$ (Section 5.3.1).
* `ecNumericalState`, `ecNumericalState_def`, `ecNumericalState_symm`,
  `ecNumericalState_consistent`, `ecNumericalState_entropy_conservative`,
  `ecNumericalState_wellDefined_zero_conc`: Theorem 2 and Remark 3 establishing symmetry,
  consistency, entropy conservation
  $(\mathsf{v}(y_R) - \mathsf{v}(y_L)) \cdot y^\ddagger(y_L, y_R) =
  \mathcal{U}(y_R) - \mathcal{U}(y_L)$, and zero-concentration well-definedness of the closed-form
  two-point numerical state $y^\ddagger$ (Section 5.3.1).

## Source correspondence

* `manuscript_pt1.tex`:
  - Section 5.1, Eqs.,,,,,: `upwindNumericalState`,
    `upwindBoundaryNumericalState`, `dgOdeElementResidual`, `IsDgOdeNewtonUpdate`,
    `dgOdeNewtonStep`, `dgOdeErrorNorm`, `SatisfiesDgOdeConvergence`,
    `SatisfiesConcentrationCriterion`.
  - Section 5.3, Eqs.,,: `sbpDgOdeElementResidual`,
    `projectedDgOdeElementResidual`, `meanValueNumericalState`,
    `projectedDgOdeElementResidual_meanValue_eq`.
  - Section 5.3.1, Eq., Theorem 2, Remark 3:
    `polyJumpAvg`, `ecNumericalState`, `ecNumericalState_symm`, `ecNumericalState_consistent`,
    `ecNumericalState_entropy_conservative`, `ecNumericalState_wellDefined_zero_conc`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2211_16254

open NumericalAnalysis

/-! ### 1. Standard DGODE Review (Section 5.1) -/

section StandardDGODEReview

variable {d n_s : ℕ}

/-- Upwind numerical temporal state on an interior interface
(Equation `eq:upwind-numerical-flux`): $y^\dagger(y^+, y^-, n) = y^+$ if $n \ge 0$ and $-y^-$
if $n < 0$. -/
noncomputable def upwindNumericalState (yPlus yMinus : State d n_s) (n : ℝ) : State d n_s :=
  if 0 ≤ n then yPlus else -yMinus

theorem upwindNumericalState_def (yPlus yMinus : State d n_s) (n : ℝ) :
    upwindNumericalState yPlus yMinus n = if 0 ≤ n then yPlus else -yMinus := by rfl

@[simp]
theorem upwindNumericalState_of_nonneg (yPlus yMinus : State d n_s) {n : ℝ} (hn : 0 ≤ n) :
    upwindNumericalState yPlus yMinus n = yPlus := by
  rw [upwindNumericalState_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hn h

@[simp]
theorem upwindNumericalState_of_neg (yPlus yMinus : State d n_s) {n : ℝ} (hn : n < 0) :
    upwindNumericalState yPlus yMinus n = -yMinus := by
  rw [upwindNumericalState_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hn)

/-- Upwind numerical temporal state on an exterior boundary interface
(Equation `eq:upwind-numerical-flux-boundary`): $y^\dagger(y^+, y_\partial, n) = y^+$ if $n \ge 0$
and $-y_\partial$ if $n < 0$. -/
noncomputable def upwindBoundaryNumericalState (yPlus yBdry : State d n_s) (n : ℝ) : State d n_s :=
  if 0 ≤ n then yPlus else -yBdry

theorem upwindBoundaryNumericalState_def (yPlus yBdry : State d n_s) (n : ℝ) :
    upwindBoundaryNumericalState yPlus yBdry n = if 0 ≤ n then yPlus else -yBdry := by rfl

@[simp]
theorem upwindBoundaryNumericalState_of_nonneg (yPlus yBdry : State d n_s) {n : ℝ}
    (hn : 0 ≤ n) :
    upwindBoundaryNumericalState yPlus yBdry n = yPlus := by
  rw [upwindBoundaryNumericalState_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hn h

@[simp]
theorem upwindBoundaryNumericalState_of_neg (yPlus yBdry : State d n_s) {n : ℝ}
    (hn : n < 0) :
    upwindBoundaryNumericalState yPlus yBdry n = -yBdry := by
  rw [upwindBoundaryNumericalState_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hn)

/-- Element-local weak DGODE residual contribution on a temporal cell $\kappa$
(Equation `eq:dg-ode-residual`):
$\mathcal{R}_i(y) = \phi_i(t_L) y^\dagger(y(t_L), y_L^-, -1) +
\phi_i(t_R) y^\dagger(y(t_R), y_R^-, 1) - \sum_q w_q \phi'_i(t_q) y(t_q) -
\sum_q w_q \phi_i(t_q) \mathcal{S}(y(t_q))$. -/
noncomputable def dgOdeElementResidual {P : ℕ}
    (mix : ThermallyPerfectMixture n_s) (mech : ReactionMechanism n_s)
    (y : Fin (P + 1) → State d n_s) (yLMinus yRMinus : State d n_s)
    (w : Fin (P + 1) → ℝ) (phiL phiR : ℝ) (phi dphi : Fin (P + 1) → ℝ) : State d n_s :=
  phiL • upwindNumericalState (y 0) yLMinus (-1) +
    phiR • upwindNumericalState (y (Fin.last P)) yRMinus 1 -
    (∑ q : Fin (P + 1), (w q * dphi q) • y q) -
    (∑ q : Fin (P + 1), (w q * phi q) • chemicalSource mix mech (y q))

theorem dgOdeElementResidual_def {P : ℕ}
    (mix : ThermallyPerfectMixture n_s) (mech : ReactionMechanism n_s)
    (y : Fin (P + 1) → State d n_s) (yLMinus yRMinus : State d n_s)
    (w : Fin (P + 1) → ℝ) (phiL phiR : ℝ) (phi dphi : Fin (P + 1) → ℝ) :
    dgOdeElementResidual mix mech y yLMinus yRMinus w phiL phiR phi dphi =
      phiL • upwindNumericalState (y 0) yLMinus (-1) +
        phiR • upwindNumericalState (y (Fin.last P)) yRMinus 1 -
        (∑ q : Fin (P + 1), (w q * dphi q) • y q) -
        (∑ q : Fin (P + 1), (w q * phi q) • chemicalSource mix mech (y q)) := by rfl

/-- Linear system satisfied by the $k$-th Newton update
(Equation `eq:dg-ode-newtons-method`): $\frac{d\mathcal{R}}{dy}(y^k)(y^{k+1} - y^k) =
-\mathcal{R}(y^k)$. -/
def IsDgOdeNewtonUpdate {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ)
    (res yCurr yNext : Fin m → ℝ) : Prop :=
  J *ᵥ (yNext - yCurr) = -res

@[simp]
theorem isDgOdeNewtonUpdate_iff {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ)
    (res yCurr yNext : Fin m → ℝ) :
    IsDgOdeNewtonUpdate J res yCurr yNext ↔ J *ᵥ (yNext - yCurr) = -res := Iff.rfl

/-- Explicit $k$-th Newton update $y^{k+1} = y^k + J^{-1}(-\mathcal{R}(y^k))$ when the residual
Jacobian $J = \frac{d\mathcal{R}}{dy}(y^k)$ is nonsingular. -/
noncomputable def dgOdeNewtonStep {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ)
    (res yCurr : Fin m → ℝ) : Fin m → ℝ :=
  yCurr + J⁻¹ *ᵥ (-res)

theorem dgOdeNewtonStep_def {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ)
    (res yCurr : Fin m → ℝ) :
    dgOdeNewtonStep J res yCurr = yCurr + J⁻¹ *ᵥ (-res) := by rfl

theorem dgOdeNewtonStep_isUpdate {m : ℕ} {J : Matrix (Fin m) (Fin m) ℝ}
    (hJ : IsUnit J.det) (res yCurr : Fin m → ℝ) :
    IsDgOdeNewtonUpdate J res yCurr (dgOdeNewtonStep J res yCurr) := by
  rw [isDgOdeNewtonUpdate_iff, dgOdeNewtonStep_def, add_sub_cancel_left,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hJ, Matrix.one_mulVec]

/-- Weighted Euclidean local error indicator norm
$\mathrm{err}_h = \bigl\Vert \mathcal{R}(y) / (\epsilon_{\mathrm{abs}} +
\epsilon_{\mathrm{rel}} |y|) \bigr\Vert_2$. -/
noncomputable def dgOdeErrorNorm {m : ℕ} (epsAbs epsRel : ℝ) (res y : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ idx : Fin m, (res idx / (epsAbs + epsRel * |y idx|)) ^ 2)

theorem dgOdeErrorNorm_def {m : ℕ} (epsAbs epsRel : ℝ) (res y : Fin m → ℝ) :
    dgOdeErrorNorm epsAbs epsRel res y =
      Real.sqrt (∑ idx : Fin m, (res idx / (epsAbs + epsRel * |y idx|)) ^ 2) := by rfl

/-- Newton convergence criterion $\mathrm{err}_h < 1$ (Equation `eq:convergence-criterion`). -/
def SatisfiesDgOdeConvergence {m : ℕ} (epsAbs epsRel : ℝ) (res y : Fin m → ℝ) : Prop :=
  dgOdeErrorNorm epsAbs epsRel res y < 1

@[simp]
theorem satisfiesDgOdeConvergence_iff {m : ℕ} (epsAbs epsRel : ℝ) (res y : Fin m → ℝ) :
    SatisfiesDgOdeConvergence epsAbs epsRel res y ↔
      dgOdeErrorNorm epsAbs epsRel res y < 1 := Iff.rfl

/-- Exact species concentration nonnegativity criterion $C_i \ge 0$ for all $i = 1, \dots, n_s$
(Equation `eq:concentration-criterion-exact`). -/
def SatisfiesConcentrationCriterion (y : State d n_s) : Prop :=
  ∀ i : Fin n_s, 0 ≤ stateConc y i

@[simp]
theorem satisfiesConcentrationCriterion_iff (y : State d n_s) :
    SatisfiesConcentrationCriterion y ↔ ∀ i : Fin n_s, 0 ≤ stateConc y i := Iff.rfl

end StandardDGODEReview

/-! ### 2. SBP Temporal Collocation and Mean-Value Numerical State (Section 5.3) -/

section SBPTemporalCollocation

variable {d n_s : ℕ}

/-- Element-local summation-by-parts (SBP) strong-form DGODE residual at Gauss–Lobatto node $i$
(Equation `eq:dg-ode-local-discrete-form`). Since `DiscontinuousGalerkin.gllRefWeights P` and
`SummationByParts.gllDiffMatrix P` are defined on $[-1, 1]$ ($\sum_i w_i^{[-1,1]} = 2$), the affine
map $\xi_{[-1,1]} = 2\xi_{[0,1]} - 1$ satisfies
$w_i^{[-1,1]} \mathsf{D}_{ij}^{[-1,1]} = w_i^{[0,1]} \mathsf{D}_{ij}^{[0,1]}$ and
$w_i^{[0,1]} h \mathcal{S}(y_i) = w_i^{[-1,1]} (h / 2) \mathcal{S}(y_i)$. -/
noncomputable def sbpDgOdeElementResidual {P : ℕ}
    (mix : ThermallyPerfectMixture n_s) (mech : ReactionMechanism n_s)
    (h : ℝ) (y : Fin (P + 1) → State d n_s) (yLMinus yRMinus : State d n_s)
    (i : Fin (P + 1)) : State d n_s :=
  (if i = 0 then upwindNumericalState (y 0) yLMinus (-1) - (-1 : ℝ) • y 0 else 0) +
    (if i = Fin.last P then
      upwindNumericalState (y (Fin.last P)) yRMinus 1 - (1 : ℝ) • y (Fin.last P)
     else 0) +
    DiscontinuousGalerkin.gllRefWeights P i •
      ((∑ j : Fin (P + 1), SummationByParts.gllDiffMatrix P i j • y j) -
        (h / 2) • chemicalSource mix mech (y i))

theorem sbpDgOdeElementResidual_def {P : ℕ}
    (mix : ThermallyPerfectMixture n_s) (mech : ReactionMechanism n_s)
    (h : ℝ) (y : Fin (P + 1) → State d n_s) (yLMinus yRMinus : State d n_s)
    (i : Fin (P + 1)) :
    sbpDgOdeElementResidual mix mech h y yLMinus yRMinus i =
      (if i = 0 then upwindNumericalState (y 0) yLMinus (-1) - (-1 : ℝ) • y 0 else 0) +
        (if i = Fin.last P then
          upwindNumericalState (y (Fin.last P)) yRMinus 1 - (1 : ℝ) • y (Fin.last P)
         else 0) +
        DiscontinuousGalerkin.gllRefWeights P i •
          ((∑ j : Fin (P + 1), SummationByParts.gllDiffMatrix P i j • y j) -
            (h / 2) • chemicalSource mix mech (y i)) := by rfl

/-- Two-point temporal-derivative projected SBP DGODE residual at Gauss–Lobatto node $i$
(Equation `eq:dg-ode-local-discrete-form-temporal-projection`), using the $[0, 1]$ quadrature
weight scaling $w_i^{[0,1]} = w_i^{[-1,1]} / 2$ on the chemical source term. -/
noncomputable def projectedDgOdeElementResidual {P : ℕ}
    (mix : ThermallyPerfectMixture n_s) (mech : ReactionMechanism n_s)
    (yStar : State d n_s → State d n_s → State d n_s)
    (h : ℝ) (y : Fin (P + 1) → State d n_s) (yLMinus yRMinus : State d n_s)
    (i : Fin (P + 1)) : State d n_s :=
  (if i = 0 then upwindNumericalState (y 0) yLMinus (-1) - (-1 : ℝ) • y 0 else 0) +
    (if i = Fin.last P then
      upwindNumericalState (y (Fin.last P)) yRMinus 1 - (1 : ℝ) • y (Fin.last P)
     else 0) +
    DiscontinuousGalerkin.gllRefWeights P i •
      ((2 : ℝ) •
          (∑ j : Fin (P + 1), SummationByParts.gllDiffMatrix P i j • yStar (y i) (y j)) -
        (h / 2) • chemicalSource mix mech (y i))

theorem projectedDgOdeElementResidual_def {P : ℕ}
    (mix : ThermallyPerfectMixture n_s) (mech : ReactionMechanism n_s)
    (yStar : State d n_s → State d n_s → State d n_s)
    (h : ℝ) (y : Fin (P + 1) → State d n_s) (yLMinus yRMinus : State d n_s)
    (i : Fin (P + 1)) :
    projectedDgOdeElementResidual mix mech yStar h y yLMinus yRMinus i =
      (if i = 0 then upwindNumericalState (y 0) yLMinus (-1) - (-1 : ℝ) • y 0 else 0) +
        (if i = Fin.last P then
          upwindNumericalState (y (Fin.last P)) yRMinus 1 - (1 : ℝ) • y (Fin.last P)
         else 0) +
        DiscontinuousGalerkin.gllRefWeights P i •
          ((2 : ℝ) •
              (∑ j : Fin (P + 1), SummationByParts.gllDiffMatrix P i j • yStar (y i) (y j)) -
            (h / 2) • chemicalSource mix mech (y i)) := by rfl

/-- Mean-value two-point numerical state $y^{\ddagger,\mathrm{mean}}(y_L, y_R) =
\frac{1}{2}(y_L + y_R)$ (Equation `eq:mean-value-numerical-state`). -/
noncomputable def meanValueNumericalState (yL yR : State d n_s) : State d n_s :=
  ((2 : ℝ)⁻¹) • (yL + yR)

theorem meanValueNumericalState_def (yL yR : State d n_s) :
    meanValueNumericalState yL yR = ((2 : ℝ)⁻¹) • (yL + yR) := by rfl

theorem meanValueNumericalState_symm (yL yR : State d n_s) :
    meanValueNumericalState yL yR = meanValueNumericalState yR yL := by
  rw [meanValueNumericalState_def, meanValueNumericalState_def, add_comm yL yR]

theorem meanValueNumericalState_self (y : State d n_s) :
    meanValueNumericalState y y = y := by
  rw [meanValueNumericalState_def, ← two_smul ℝ y, smul_smul]
  norm_num

/-- Substituting the mean-value numerical state $y^{\ddagger,\mathrm{mean}}(y_L, y_R) =
\frac{1}{2}(y_L + y_R)$ into Equation `eq:dg-ode-local-discrete-form-temporal-projection`
recovers Equation `eq:dg-ode-local-discrete-form`. -/
theorem projectedDgOdeElementResidual_meanValue_eq {P : ℕ}
    (mix : ThermallyPerfectMixture n_s) (mech : ReactionMechanism n_s)
    (h : ℝ) (y : Fin (P + 1) → State d n_s) (yLMinus yRMinus : State d n_s)
    (i : Fin (P + 1)) :
    projectedDgOdeElementResidual mix mech meanValueNumericalState h y yLMinus yRMinus i =
      sbpDgOdeElementResidual mix mech h y yLMinus yRMinus i := by
  rw [projectedDgOdeElementResidual_def, sbpDgOdeElementResidual_def]
  congr 2
  have hsum :
      (2 : ℝ) •
        (∑ j : Fin (P + 1),
          SummationByParts.gllDiffMatrix P i j • meanValueNumericalState (y i) (y j)) =
      ∑ j : Fin (P + 1), SummationByParts.gllDiffMatrix P i j • y j := by
    rw [Finset.smul_sum]
    have hterm : ∀ j : Fin (P + 1),
        (2 : ℝ) • (SummationByParts.gllDiffMatrix P i j • meanValueNumericalState (y i) (y j)) =
          SummationByParts.gllDiffMatrix P i j • y i +
            SummationByParts.gllDiffMatrix P i j • y j := fun j ↦ by
      rw [meanValueNumericalState_def, smul_smul, smul_smul]
      have hhalf : (2 : ℝ) * SummationByParts.gllDiffMatrix P i j * (2 : ℝ)⁻¹ =
          SummationByParts.gllDiffMatrix P i j := by ring
      rw [hhalf, smul_add]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul,
      SummationByParts.sum_gllDiffMatrix_row, zero_smul, zero_add]
  rw [hsum]

end SBPTemporalCollocation

/-! ### 3. Entropy-Conservative Two-Point Numerical State and Theorem 2 (Section 5.3.1) -/

section EntropyConservativeNumericalState

/-- Polynomial jump averaging operator
$\mathsf{f}_r(\alpha_L, \alpha_R) = \frac{1}{r} \sum_{m=0}^{r-1} \alpha_L^m \alpha_R^{r-1-m}$
for $r \ge 1$ (Section 5.3.1). -/
noncomputable def polyJumpAvg (r : ℕ) (aL aR : ℝ) : ℝ :=
  (r : ℝ)⁻¹ * ∑ m ∈ Finset.range r, aL ^ m * aR ^ (r - 1 - m)

theorem polyJumpAvg_def (r : ℕ) (aL aR : ℝ) :
    polyJumpAvg r aL aR = (r : ℝ)⁻¹ * ∑ m ∈ Finset.range r, aL ^ m * aR ^ (r - 1 - m) := by rfl

/-- Closed-form specialization $\mathsf{f}_1(\alpha_L, \alpha_R) = 1$. -/
theorem polyJumpAvg_one (aL aR : ℝ) : polyJumpAvg 1 aL aR = 1 := by
  simp [polyJumpAvg_def]

/-- Closed-form specialization
$\mathsf{f}_2(\alpha_L, \alpha_R) = \frac{1}{2}(\alpha_L + \alpha_R)$. -/
theorem polyJumpAvg_two (aL aR : ℝ) : polyJumpAvg 2 aL aR = (aL + aR) / 2 := by
  rw [polyJumpAvg_def, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num; ring

/-- Closed-form specialization
$\mathsf{f}_3(\alpha_L, \alpha_R) = \frac{2}{3}\langle\!\langle\alpha\rangle\!\rangle^2 +
\frac{1}{3}\langle\!\langle\alpha^2\rangle\!\rangle$. -/
theorem polyJumpAvg_three (aL aR : ℝ) :
    polyJumpAvg 3 aL aR =
      (2 / 3 : ℝ) * ((aL + aR) / 2) * ((aL + aR) / 2) + (1 / 3 : ℝ) * ((aL ^ 2 + aR ^ 2) / 2) := by
  rw [polyJumpAvg_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num; ring

/-- Closed-form specialization
$\mathsf{f}_4(\alpha_L, \alpha_R) = \langle\!\langle\alpha\rangle\!\rangle
\langle\!\langle\alpha^2\rangle\!\rangle$. -/
theorem polyJumpAvg_four (aL aR : ℝ) :
    polyJumpAvg 4 aL aR = ((aL + aR) / 2) * ((aL ^ 2 + aR ^ 2) / 2) := by
  rw [polyJumpAvg_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num; ring

/-- Symmetry $\mathsf{f}_r(\alpha_L, \alpha_R) = \mathsf{f}_r(\alpha_R, \alpha_L)$. -/
theorem polyJumpAvg_comm (r : ℕ) (aL aR : ℝ) :
    polyJumpAvg r aL aR = polyJumpAvg r aR aL := by
  rw [polyJumpAvg_def, polyJumpAvg_def]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmr : m < r := Finset.mem_range.mp hm
  rw [show r - 1 - (r - 1 - m) = m by omega, mul_comm]

/-- Consistency $\mathsf{f}_r(\alpha, \alpha) = \alpha^{r-1}$ for $r \ge 1$. -/
theorem polyJumpAvg_self {r : ℕ} (hr : 1 ≤ r) (a : ℝ) :
    polyJumpAvg r a a = a ^ (r - 1) := by
  rw [polyJumpAvg_def]
  have hterm : ∀ m ∈ Finset.range r, a ^ m * a ^ (r - 1 - m) = a ^ (r - 1) := fun m hm ↦ by
    have hmr : m < r := Finset.mem_range.mp hm
    rw [← pow_add, show m + (r - 1 - m) = r - 1 by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hrne]

/-- Polynomial jump identity $\alpha_R^r - \alpha_L^r = r \, \mathsf{f}_r(\alpha_L, \alpha_R) \,
(\alpha_R - \alpha_L)$ for $r \ge 1$. -/
theorem pow_sub_pow_eq_polyJumpAvg {r : ℕ} (hr : 1 ≤ r) (aL aR : ℝ) :
    aR ^ r - aL ^ r = (r : ℝ) * polyJumpAvg r aL aR * (aR - aL) := by
  rw [polyJumpAvg_def]
  have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcancel : (r : ℝ) * ((r : ℝ)⁻¹ * ∑ m ∈ Finset.range r, aL ^ m * aR ^ (r - 1 - m)) =
      ∑ m ∈ Finset.range r, aL ^ m * aR ^ (r - 1 - m) := by
    field_simp [hrne]
  rw [hcancel]
  clear hrne hcancel
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hpull :
        (∑ m ∈ Finset.range k, aL ^ m * aR ^ (k + 1 - 1 - m)) =
        aR * ∑ m ∈ Finset.range k, aL ^ m * aR ^ (k - 1 - m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m < k := Finset.mem_range.mp hm
      rw [show k + 1 - 1 - m = (k - 1 - m) + 1 by omega, pow_succ]
      ring
    rw [hpull, show k + 1 - 1 - k = 0 by omega, pow_zero, mul_one]
    calc aR ^ (k + 1) - aL ^ (k + 1)
        = aR * (aR ^ k - aL ^ k) + aL ^ k * (aR - aL) := by ring
      _ = (aR * (∑ m ∈ Finset.range k, aL ^ m * aR ^ (k - 1 - m)) + aL ^ k) * (aR - aL) := by
          rw [ih]; ring

variable {d n_s : ℕ}

private theorem ico_one_eq_image_range (n : ℕ) :
    Finset.Ico 1 (n + 1) = (Finset.range n).image (· + 1) := by
  ext k
  simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨x, hx, h⟩ ↦ by omega⟩

private theorem icc_two_eq_image_range (n : ℕ) :
    Finset.Icc 2 (n + 1) = (Finset.range n).image (· + 2) := by
  ext r
  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r - 2, by omega, by omega⟩, fun ⟨x, hx, h⟩ ↦ by omega⟩

/-- Entropy-conservative two-point numerical state function $y^\ddagger(y_L, y_R)$
(Equation `eq:numerical-state-EC-transformed`). -/
noncomputable def ecNumericalState (mix : ThermallyPerfectMixture n_s)
    (yL yR : State d n_s) : State d n_s :=
  let cLog : Fin n_s → ℝ := fun i ↦ Real.logarithmicMean (stateConc yL i) (stateConc yR i)
  let vAvg : Fin d → ℝ := fun k ↦ (velocity mix yL k + velocity mix yR k) / 2
  let vSqAvg : Fin d → ℝ := fun k ↦ (velocity mix yL k ^ 2 + velocity mix yR k ^ 2) / 2
  let TL := temperature mix yL
  let TR := temperature mix yR
  let invTLog := Real.logarithmicMean TL⁻¹ TR⁻¹
  mkState
    (fun k ↦ ∑ i : Fin n_s, mix.W i * cLog i * vAvg k)
    ((∑ k : Fin d, ∑ i : Fin n_s, mix.W i * cLog i * vAvg k ^ 2) +
      ∑ i : Fin n_s, mix.W i * cLog i *
        (internalEnergyCoeff mix i 0 +
          internalEnergyCoeff mix i 1 / invTLog +
          (∑ r ∈ Finset.Icc 2 (mix.np + 1),
            internalEnergyCoeff mix i r * (polyJumpAvg (r - 1) TL TR * (TL * TR))) -
          (1 / 2 : ℝ) * ∑ k : Fin d, vSqAvg k))
    cLog

theorem ecNumericalState_def (mix : ThermallyPerfectMixture n_s) (yL yR : State d n_s) :
    ecNumericalState mix yL yR =
      mkState
        (fun k ↦ ∑ i : Fin n_s,
          mix.W i * Real.logarithmicMean (stateConc yL i) (stateConc yR i) *
            ((velocity mix yL k + velocity mix yR k) / 2))
        ((∑ k : Fin d, ∑ i : Fin n_s,
            mix.W i * Real.logarithmicMean (stateConc yL i) (stateConc yR i) *
              ((velocity mix yL k + velocity mix yR k) / 2) ^ 2) +
          ∑ i : Fin n_s,
            mix.W i * Real.logarithmicMean (stateConc yL i) (stateConc yR i) *
              (internalEnergyCoeff mix i 0 +
                internalEnergyCoeff mix i 1 /
                  Real.logarithmicMean (temperature mix yL)⁻¹ (temperature mix yR)⁻¹ +
                (∑ r ∈ Finset.Icc 2 (mix.np + 1),
                  internalEnergyCoeff mix i r *
                    (polyJumpAvg (r - 1) (temperature mix yL) (temperature mix yR) *
                      (temperature mix yL * temperature mix yR))) -
                (1 / 2 : ℝ) * ∑ k : Fin d,
                  ((velocity mix yL k ^ 2 + velocity mix yR k ^ 2) / 2)))
        (fun i ↦ Real.logarithmicMean (stateConc yL i) (stateConc yR i)) := by rfl

/-- **Theorem 2 (Symmetry)**: $y^\ddagger(y_L, y_R) = y^\ddagger(y_R, y_L)$. -/
theorem ecNumericalState_symm (mix : ThermallyPerfectMixture n_s) (yL yR : State d n_s) :
    ecNumericalState mix yL yR = ecNumericalState mix yR yL := by
  refine state_ext (fun k ↦ ?_) ?_ (fun i ↦ ?_)
  · simp only [ecNumericalState_def, stateMomentum_mkState]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.logarithmicMean_comm, add_comm (velocity mix yL k)]
  · simp only [ecNumericalState_def, stateTotalEnergy_mkState]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.logarithmicMean_comm, add_comm (velocity mix yL k)]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.logarithmicMean_comm (stateConc yL i),
        Real.logarithmicMean_comm (temperature mix yL)⁻¹, mul_comm (temperature mix yL)]
      congr 2
      · congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [polyJumpAvg_comm]
      · congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [add_comm (velocity mix yL k ^ 2)]
  · simp only [ecNumericalState_def, stateConc_mkState]
    exact Real.logarithmicMean_comm _ _

/-- **Theorem 2 (Consistency)**: $y^\ddagger(y, y) = y$ on the admissible thermodynamic domain. -/
theorem ecNumericalState_consistent {mix : ThermallyPerfectMixture n_s} {y : State d n_s}
    (hC : ∀ i, 0 < stateConc y i) (hρ : 0 < density mix y)
    (hustar : 0 < shiftedInternalEnergyDensity mix y) :
    ecNumericalState mix y y = y := by
  have hT : 0 < temperature mix y :=
    temperature_pos_of_admissible mix (fun i ↦ (hC i).le) hρ hustar
  have hρne : density mix y ≠ 0 := hρ.ne'
  have hcLog : ∀ i : Fin n_s, Real.logarithmicMean (stateConc y i) (stateConc y i) =
      stateConc y i := fun i ↦ Real.logarithmicMean_self (hC i).le
  have hinvT : Real.logarithmicMean (temperature mix y)⁻¹ (temperature mix y)⁻¹ =
      (temperature mix y)⁻¹ := Real.logarithmicMean_self (inv_nonneg.mpr hT.le)
  refine state_ext (fun k ↦ ?_) ?_ (fun i ↦ ?_)
  · simp only [ecNumericalState_def, stateMomentum_mkState, hcLog]
    rw [show (velocity mix y k + velocity mix y k) / 2 = velocity mix y k by ring,
      ← Finset.sum_mul, ← density_apply, velocity_apply, mul_div_cancel₀ _ hρne]
  · simp only [ecNumericalState_def, stateTotalEnergy_mkState, hcLog, hinvT]
    have havg : ∀ k : Fin d, (velocity mix y k + velocity mix y k) / 2 = velocity mix y k :=
      fun _ ↦ by ring
    have hsq : ∀ k : Fin d, (velocity mix y k ^ 2 + velocity mix y k ^ 2) / 2 =
        velocity mix y k ^ 2 := fun _ ↦ by ring
    simp_rw [havg, hsq]
    have hkin1 :
        (∑ k : Fin d, ∑ i : Fin n_s, mix.W i * stateConc y i * velocity mix y k ^ 2) =
        density mix y * ∑ k : Fin d, velocity mix y k ^ 2 := by
      simp_rw [← Finset.sum_mul, ← density_apply, ← Finset.mul_sum]
    have hpoly : ∀ i : Fin n_s,
        internalEnergyCoeff mix i 0 + internalEnergyCoeff mix i 1 / (temperature mix y)⁻¹ +
          (∑ r ∈ Finset.Icc 2 (mix.np + 1),
            internalEnergyCoeff mix i r *
              (polyJumpAvg (r - 1) (temperature mix y) (temperature mix y) *
                (temperature mix y * temperature mix y))) =
        speciesInternalEnergy mix i (temperature mix y) := fun i ↦ by
      rw [speciesInternalEnergy_eq_poly, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [zero_add, pow_zero, mul_one, pow_one, div_inv_eq_mul]
      have htail :
          (∑ r ∈ Finset.Icc 2 (mix.np + 1),
            internalEnergyCoeff mix i r *
              (polyJumpAvg (r - 1) (temperature mix y) (temperature mix y) *
                (temperature mix y * temperature mix y))) =
          ∑ x ∈ Finset.range mix.np, internalEnergyCoeff mix i (x + 2) *
            temperature mix y ^ (x + 2) := by
        rw [icc_two_eq_image_range, Finset.sum_image (fun a _ b _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [show x + 2 - 1 = x + 1 by omega, polyJumpAvg_self (by omega), Nat.add_sub_cancel,
          pow_succ, pow_succ]
        ring
      rw [htail]; ring
    have hsplit :
        (∑ i : Fin n_s,
          mix.W i * stateConc y i *
            (internalEnergyCoeff mix i 0 + internalEnergyCoeff mix i 1 / (temperature mix y)⁻¹ +
              (∑ r ∈ Finset.Icc 2 (mix.np + 1),
                internalEnergyCoeff mix i r *
                  (polyJumpAvg (r - 1) (temperature mix y) (temperature mix y) *
                    (temperature mix y * temperature mix y))) -
              (1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y k ^ 2)) =
        internalEnergyDensity mix y -
          (1 / 2 : ℝ) * density mix y * ∑ k : Fin d, velocity mix y k ^ 2 := by
      simp_rw [hpoly, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← density_apply,
        ← partialDensity_apply, ← internalEnergyDensity_eq_sum mix (fun i ↦ (hC i).le) hρ hustar]
      ring
    rw [hkin1, hsplit, internalEnergyDensity_def, kineticEnergyDensity_def]
    simp_rw [velocity_apply]
    have hvel : (∑ k : Fin d, (stateMomentum y k / density mix y) ^ 2) =
        (∑ k : Fin d, stateMomentum y k ^ 2) / density mix y ^ 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ div_pow _ _ 2
    rw [hvel]
    field_simp [hρne]
    ring
  · simp only [ecNumericalState_def, stateConc_mkState, hcLog]

private theorem speciesGibbs_div_temp_sub_eq (mix : ThermallyPerfectMixture n_s)
    {yL yR : State d n_s}
    (hCL : ∀ i, 0 < stateConc yL i) (hρL : 0 < density mix yL)
    (hustarL : 0 < shiftedInternalEnergyDensity mix yL)
    (hCR : ∀ i, 0 < stateConc yR i) (hρR : 0 < density mix yR)
    (hustarR : 0 < shiftedInternalEnergyDensity mix yR) (i : Fin n_s) :
    speciesGibbs mix yR i / temperature mix yR -
        speciesGibbs mix yL i / temperature mix yL =
      (internalEnergyCoeff mix i 0 +
        internalEnergyCoeff mix i 1 /
          Real.logarithmicMean (temperature mix yL)⁻¹ (temperature mix yR)⁻¹ +
        (∑ r ∈ Finset.Icc 2 (mix.np + 1),
          internalEnergyCoeff mix i r *
            (polyJumpAvg (r - 1) (temperature mix yL) (temperature mix yR) *
              (temperature mix yL * temperature mix yR)))) *
        ((temperature mix yR)⁻¹ - (temperature mix yL)⁻¹) +
      speciesGasConst mix i *
        ((stateConc yR i - stateConc yL i) /
          Real.logarithmicMean (stateConc yL i) (stateConc yR i)) := by
  set TL := temperature mix yL
  set TR := temperature mix yR
  have hTL : 0 < TL := temperature_pos_of_admissible mix (fun j ↦ (hCL j).le) hρL hustarL
  have hTR : 0 < TR := temperature_pos_of_admissible mix (fun j ↦ (hCR j).le) hρR hustarR
  have hTLne : TL ≠ 0 := hTL.ne'
  have hTRne : TR ≠ 0 := hTR.ne'
  have hinvL : 0 < TL⁻¹ := inv_pos.mpr hTL
  have hinvR : 0 < TR⁻¹ := inv_pos.mpr hTR
  have hinvLogPos : 0 < Real.logarithmicMean TL⁻¹ TR⁻¹ := Real.logarithmicMean_pos hinvL hinvR
  have hinvLogMul :
      Real.logarithmicMean TL⁻¹ TR⁻¹ * (Real.log TR⁻¹ - Real.log TL⁻¹) = TR⁻¹ - TL⁻¹ := by
    rw [Real.logarithmicMean_comm TL⁻¹ TR⁻¹]
    exact Real.logarithmicMean_mul_sub_log hinvR hinvL
  have hlogInv : Real.log TR⁻¹ - Real.log TL⁻¹ = -(Real.log TR - Real.log TL) := by
    rw [Real.log_inv, Real.log_inv]; ring
  have hcLogPos : 0 < Real.logarithmicMean (stateConc yL i) (stateConc yR i) :=
    Real.logarithmicMean_pos (hCL i) (hCR i)
  have hcLogMul :
      Real.logarithmicMean (stateConc yL i) (stateConc yR i) *
        (Real.log (stateConc yR i) - Real.log (stateConc yL i)) =
      stateConc yR i - stateConc yL i := by
    rw [Real.logarithmicMean_comm (stateConc yL i)]
    exact Real.logarithmicMean_mul_sub_log (hCR i) (hCL i)
  have hexpand : ∀ y : State d n_s, 0 < stateConc y i → 0 < temperature mix y →
      speciesGibbs mix y i / temperature mix y =
        (speciesGasConst mix i + internalEnergyCoeff mix i 1 - mix.sref i +
            mix.cpCoeff i ⟨0, Nat.succ_pos _⟩ * Real.log mix.Tref +
            (∑ k ∈ Finset.Ico 1 (mix.np + 1),
              if h : k < mix.np + 1 then
                mix.cpCoeff i ⟨k, h⟩ / (k : ℝ) * mix.Tref ^ k
              else 0) +
            speciesGasConst mix i * Real.log (mix.R0 / mix.Pref)) +
          internalEnergyCoeff mix i 0 * (temperature mix y)⁻¹ -
          internalEnergyCoeff mix i 1 * Real.log (temperature mix y) -
          (∑ r ∈ Finset.Icc 2 (mix.np + 1),
            internalEnergyCoeff mix i r / ((r - 1 : ℕ) : ℝ) *
              temperature mix y ^ (r - 1)) +
          speciesGasConst mix i * Real.log (stateConc y i) := fun y hCi hTy ↦ by
    set T := temperature mix y
    have hTne : T ≠ 0 := hTy.ne'
    have hEnth : speciesEnthalpy mix i T =
        speciesInternalEnergy mix i T + speciesGasConst mix i * T := by
      rw [speciesInternalEnergy_def]; ring
    rw [speciesGibbs_apply, speciesEntropy_apply, hEnth, speciesInternalEnergy_eq_poly,
      speciesStandardEntropy_def, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [zero_add, pow_zero, mul_one, pow_one]
    have hlogC : Real.log (stateConc y i * mix.R0 * T / mix.Pref) =
        Real.log (stateConc y i) + Real.log (mix.R0 / mix.Pref) + Real.log T := by
      rw [show stateConc y i * mix.R0 * T / mix.Pref =
            stateConc y i * (mix.R0 / mix.Pref) * T by ring,
        Real.log_mul (mul_pos hCi (div_pos mix.hR0 mix.hPref)).ne' hTne,
        Real.log_mul hCi.ne' (div_pos mix.hR0 mix.hPref).ne']
    rw [hlogC, Real.log_div hTne mix.hTref.ne', internalEnergyCoeff_one]
    have htail_diff :
        (∑ x ∈ Finset.range mix.np, internalEnergyCoeff mix i (x + 2) * T ^ (x + 2)) / T -
          (∑ k ∈ Finset.Ico 1 (mix.np + 1),
            if h : k < mix.np + 1 then
              mix.cpCoeff i ⟨k, h⟩ / (k : ℝ) * (T ^ k - mix.Tref ^ k)
            else 0) =
        (∑ k ∈ Finset.Ico 1 (mix.np + 1),
            if h : k < mix.np + 1 then
              mix.cpCoeff i ⟨k, h⟩ / (k : ℝ) * mix.Tref ^ k
            else 0) -
          (∑ r ∈ Finset.Icc 2 (mix.np + 1),
            internalEnergyCoeff mix i r / ((r - 1 : ℕ) : ℝ) * T ^ (r - 1)) := by
      rw [ico_one_eq_image_range, icc_two_eq_image_range,
        Finset.sum_image (fun a _ b _ h ↦ by omega),
        Finset.sum_image (fun a _ b _ h ↦ by omega),
        Finset.sum_image (fun a _ b _ h ↦ by omega), Finset.sum_div,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxnp : x < mix.np := Finset.mem_range.mp hx
      have hlt : x + 1 < mix.np + 1 := by omega
      rw [internalEnergyCoeff_of_two_le mix (by omega) (by omega)]
      simp only [hlt, ↓reduceDIte]
      have hidx : (⟨x + 2 - 1, hlt⟩ : Fin (mix.np + 1)) = ⟨x + 1, hlt⟩ := rfl
      have hx1ne : ((x + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hx2ne : ((x + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hidx, show x + 2 - 1 = x + 1 by omega, pow_succ]
      push_cast; field_simp [hTne, hx1ne, hx2ne]; ring
    set S1 := ∑ k ∈ Finset.Ico 1 (mix.np + 1),
      if h : k < mix.np + 1 then mix.cpCoeff i ⟨k, h⟩ / (k : ℝ) * (T ^ k - mix.Tref ^ k) else 0
    set U1 := ∑ x ∈ Finset.range mix.np, internalEnergyCoeff mix i (x + 2) * T ^ (x + 2)
    have hsplit_main :
        (U1 + (mix.cpCoeff i ⟨0, Nat.succ_pos _⟩ - speciesGasConst mix i) * T +
            internalEnergyCoeff mix i 0 + speciesGasConst mix i * T -
            T * (mix.sref i +
              mix.cpCoeff i ⟨0, Nat.succ_pos _⟩ * (Real.log T - Real.log mix.Tref) + S1 -
              speciesGasConst mix i *
                (Real.log (stateConc y i) + Real.log (mix.R0 / mix.Pref) + Real.log T))) / T =
        (speciesGasConst mix i + (mix.cpCoeff i ⟨0, Nat.succ_pos _⟩ - speciesGasConst mix i) -
            mix.sref i + mix.cpCoeff i ⟨0, Nat.succ_pos _⟩ * Real.log mix.Tref +
            speciesGasConst mix i * Real.log (mix.R0 / mix.Pref)) +
          internalEnergyCoeff mix i 0 * T⁻¹ -
          (mix.cpCoeff i ⟨0, Nat.succ_pos _⟩ - speciesGasConst mix i) * Real.log T +
          speciesGasConst mix i * Real.log (stateConc y i) + (U1 / T - S1) := by
      field_simp [hTne]; ring
    change (U1 + (mix.cpCoeff i ⟨0, Nat.succ_pos _⟩ - speciesGasConst mix i) * T +
        internalEnergyCoeff mix i 0 + speciesGasConst mix i * T -
        T * (mix.sref i +
          mix.cpCoeff i ⟨0, Nat.succ_pos _⟩ * (Real.log T - Real.log mix.Tref) + S1 -
          speciesGasConst mix i *
            (Real.log (stateConc y i) + Real.log (mix.R0 / mix.Pref) + Real.log T))) / T = _
    rw [hsplit_main, htail_diff]; ring
  rw [hexpand yR (hCR i) hTR, hexpand yL (hCL i) hTL]
  have hlogT_term :
      -(internalEnergyCoeff mix i 1 * Real.log TR) -
        -(internalEnergyCoeff mix i 1 * Real.log TL) =
      internalEnergyCoeff mix i 1 / Real.logarithmicMean TL⁻¹ TR⁻¹ * (TR⁻¹ - TL⁻¹) := by
    rw [← hinvLogMul, hlogInv]; field_simp [hinvLogPos.ne']; ring
  have hlogC_term :
      speciesGasConst mix i * Real.log (stateConc yR i) -
        speciesGasConst mix i * Real.log (stateConc yL i) =
      speciesGasConst mix i *
        ((stateConc yR i - stateConc yL i) /
          Real.logarithmicMean (stateConc yL i) (stateConc yR i)) := by
    rw [← hcLogMul]; field_simp [hcLogPos.ne']
  have hpoly_term :
      -(∑ r ∈ Finset.Icc 2 (mix.np + 1),
          internalEnergyCoeff mix i r / ((r - 1 : ℕ) : ℝ) * TR ^ (r - 1)) -
        -(∑ r ∈ Finset.Icc 2 (mix.np + 1),
          internalEnergyCoeff mix i r / ((r - 1 : ℕ) : ℝ) * TL ^ (r - 1)) =
      (∑ r ∈ Finset.Icc 2 (mix.np + 1),
        internalEnergyCoeff mix i r * (polyJumpAvg (r - 1) TL TR * (TL * TR))) *
        (TR⁻¹ - TL⁻¹) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 : 1 ≤ r - 1 := by have := (Finset.mem_Icc.mp hr).1; omega
    have hr1ne : ((r - 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow := pow_sub_pow_eq_polyJumpAvg hr1 TL TR
    have hTdiff : TR - TL = -(TL * TR) * (TR⁻¹ - TL⁻¹) := by field_simp [hTLne, hTRne]; ring
    calc -(internalEnergyCoeff mix i r / ((r - 1 : ℕ) : ℝ) * TR ^ (r - 1)) -
          -(internalEnergyCoeff mix i r / ((r - 1 : ℕ) : ℝ) * TL ^ (r - 1))
        = -(internalEnergyCoeff mix i r / ((r - 1 : ℕ) : ℝ)) * (TR ^ (r - 1) - TL ^ (r - 1)) := by
          ring
      _ = -(internalEnergyCoeff mix i r / ((r - 1 : ℕ) : ℝ)) *
            (((r - 1 : ℕ) : ℝ) * polyJumpAvg (r - 1) TL TR * (-(TL * TR) * (TR⁻¹ - TL⁻¹))) := by
          rw [hpow, hTdiff]
      _ = internalEnergyCoeff mix i r * (polyJumpAvg (r - 1) TL TR * (TL * TR)) *
            (TR⁻¹ - TL⁻¹) := by field_simp [hr1ne]
  linarith [hlogT_term, hlogC_term, hpoly_term]

/-- **Theorem 2 (Entropy Conservation)**: $(\mathsf{v}(y_R) - \mathsf{v}(y_L)) \cdot
y^\ddagger(y_L, y_R) = \mathcal{U}(y_R) - \mathcal{U}(y_L)$ on the admissible domain
(Equation `eq:numerical-state-entropy-conservative-condition`). -/
theorem ecNumericalState_entropy_conservative {mix : ThermallyPerfectMixture n_s}
    {yL yR : State d n_s}
    (hCL : ∀ i, 0 < stateConc yL i) (hρL : 0 < density mix yL)
    (hustarL : 0 < shiftedInternalEnergyDensity mix yL)
    (hCR : ∀ i, 0 < stateConc yR i) (hρR : 0 < density mix yR)
    (hustarR : 0 < shiftedInternalEnergyDensity mix yR) :
    (entropyVars mix yR - entropyVars mix yL) ⬝ᵥ ecNumericalState mix yL yR =
      entropyPotential mix yR - entropyPotential mix yL := by
  rw [entropyPotential_eq mix (fun i ↦ (hCR i).le) hρR hustarR,
    entropyPotential_eq mix (fun i ↦ (hCL i).le) hρL hustarL, state_dotProduct_eq]
  set TL := temperature mix yL
  set TR := temperature mix yR
  set βL := TL⁻¹
  set βR := TR⁻¹
  set βAvg := (βL + βR) / 2
  set dβ := βR - βL
  set cLog : Fin n_s → ℝ := fun i ↦ Real.logarithmicMean (stateConc yL i) (stateConc yR i)
  set vAvg : Fin d → ℝ := fun k ↦ (velocity mix yL k + velocity mix yR k) / 2
  set vSqAvg : Fin d → ℝ := fun k ↦ (velocity mix yL k ^ 2 + velocity mix yR k ^ 2) / 2
  set Xi : Fin n_s → ℝ := fun i ↦
    internalEnergyCoeff mix i 0 +
      internalEnergyCoeff mix i 1 / Real.logarithmicMean TL⁻¹ TR⁻¹ +
      (∑ r ∈ Finset.Icc 2 (mix.np + 1),
        internalEnergyCoeff mix i r * (polyJumpAvg (r - 1) TL TR * (TL * TR))) -
      (1 / 2 : ℝ) * ∑ k : Fin d, vSqAvg k
  have hmom_jump : ∀ k : Fin d,
      stateMomentum (entropyVars mix yR - entropyVars mix yL) k =
        βAvg * (velocity mix yR k - velocity mix yL k) + vAvg k * dβ := fun k ↦ by
    rw [stateMomentum_apply, Pi.sub_apply, ← stateMomentum_apply (entropyVars mix yR),
      ← stateMomentum_apply (entropyVars mix yL), stateMomentum_entropyVars,
      stateMomentum_entropyVars]
    dsimp only [βAvg, βL, βR, TL, TR, vAvg, dβ]; ring
  have hener_jump :
      stateTotalEnergy (entropyVars mix yR - entropyVars mix yL) = -dβ := by
    rw [stateTotalEnergy_apply, Pi.sub_apply, ← stateTotalEnergy_apply (entropyVars mix yR),
      ← stateTotalEnergy_apply (entropyVars mix yL), stateTotalEnergy_entropyVars,
      stateTotalEnergy_entropyVars]
    dsimp only [dβ, βR, βL, TR, TL]; ring
  have hconc_jump : ∀ i : Fin n_s,
      stateConc (entropyVars mix yR - entropyVars mix yL) i =
        mix.W i * Xi i * dβ + mix.R0 * ((stateConc yR i - stateConc yL i) / cLog i) -
          mix.W i * ∑ k : Fin d, βAvg * vAvg k * (velocity mix yR k - velocity mix yL k) :=
    fun i ↦ by
      rw [stateConc_apply, Pi.sub_apply, ← stateConc_apply (entropyVars mix yR),
        ← stateConc_apply (entropyVars mix yL), stateConc_entropyVars, stateConc_entropyVars]
      have hgibbs := speciesGibbs_div_temp_sub_eq mix hCL hρL hustarL hCR hρR hustarR i
      have hvel_jump :
          (1 / 2 : ℝ) * (∑ k : Fin d, velocity mix yR k ^ 2) * βR -
            (1 / 2 : ℝ) * (∑ k : Fin d, velocity mix yL k ^ 2) * βL =
          (∑ k : Fin d, βAvg * vAvg k * (velocity mix yR k - velocity mix yL k)) +
            ((1 / 2 : ℝ) * ∑ k : Fin d, vSqAvg k) * dβ := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [βAvg, vAvg, dβ, vSqAvg]; ring
      have hdiff_form :
          mix.W i *
            ((speciesGibbs mix yR i - (1 / 2 : ℝ) * ∑ k : Fin d, velocity mix yR k ^ 2) / TR) -
          mix.W i *
            ((speciesGibbs mix yL i - (1 / 2 : ℝ) * ∑ k : Fin d, velocity mix yL k ^ 2) / TL) =
          mix.W i * (speciesGibbs mix yR i / TR - speciesGibbs mix yL i / TL) -
            mix.W i *
              ((1 / 2 : ℝ) * (∑ k : Fin d, velocity mix yR k ^ 2) * βR -
                (1 / 2 : ℝ) * (∑ k : Fin d, velocity mix yL k ^ 2) * βL) := by
        dsimp only [βR, βL]; ring
      rw [hdiff_form, hgibbs, hvel_jump]
      have hWgas : mix.W i * speciesGasConst mix i = mix.R0 := weight_mul_speciesGasConst mix i
      have halg (A B C D : ℝ) :
          mix.W i * (A * (TR⁻¹ - TL⁻¹) + speciesGasConst mix i * C) -
            mix.W i * (B + D * (TR⁻¹ - TL⁻¹)) =
          mix.W i * (A - D) * (TR⁻¹ - TL⁻¹) +
            (mix.W i * speciesGasConst mix i) * C - mix.W i * B := by ring
      rw [halg, hWgas]
  simp_rw [hmom_jump, hener_jump, hconc_jump]
  simp only [ecNumericalState_def, stateMomentum_mkState, stateTotalEnergy_mkState,
    stateConc_mkState]
  have hmom_sum :
      (∑ k : Fin d,
        (βAvg * (velocity mix yR k - velocity mix yL k) + vAvg k * dβ) *
          ∑ i : Fin n_s, mix.W i * cLog i * vAvg k) =
      (∑ k : Fin d, ∑ i : Fin n_s,
        mix.W i * cLog i * (βAvg * vAvg k * (velocity mix yR k - velocity mix yL k))) +
      (∑ k : Fin d, ∑ i : Fin n_s, mix.W i * cLog i * vAvg k ^ 2) * dβ := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hconc_sum :
      (∑ i : Fin n_s,
        (mix.W i * Xi i * dβ + mix.R0 * ((stateConc yR i - stateConc yL i) / cLog i) -
          mix.W i * ∑ k : Fin d, βAvg * vAvg k * (velocity mix yR k - velocity mix yL k)) *
          cLog i) =
      (∑ i : Fin n_s, mix.W i * cLog i * Xi i) * dβ +
      (mix.R0 * ∑ i : Fin n_s, stateConc yR i) -
      (mix.R0 * ∑ i : Fin n_s, stateConc yL i) -
      (∑ k : Fin d, ∑ i : Fin n_s,
        mix.W i * cLog i * (βAvg * vAvg k * (velocity mix yR k - velocity mix yL k))) := by
    have hcLogNe : ∀ i : Fin n_s, cLog i ≠ 0 := fun i ↦
      (Real.logarithmicMean_pos (hCL i) (hCR i)).ne'
    have hsplit_i : ∀ i : Fin n_s,
        (mix.W i * Xi i * dβ + mix.R0 * ((stateConc yR i - stateConc yL i) / cLog i) -
          mix.W i * ∑ k : Fin d, βAvg * vAvg k * (velocity mix yR k - velocity mix yL k)) *
          cLog i =
        (mix.W i * cLog i * Xi i) * dβ + (mix.R0 * stateConc yR i - mix.R0 * stateConc yL i) -
          ∑ k : Fin d,
            mix.W i * cLog i * (βAvg * vAvg k * (velocity mix yR k - velocity mix yL k)) :=
      fun i ↦ by
        have hdiv : ((stateConc yR i - stateConc yL i) / cLog i) * cLog i =
            stateConc yR i - stateConc yL i := div_mul_cancel₀ _ (hcLogNe i)
        calc _ = (mix.W i * cLog i * Xi i) * dβ +
              mix.R0 * (((stateConc yR i - stateConc yL i) / cLog i) * cLog i) -
              mix.W i * cLog i *
                ∑ k : Fin d, βAvg * vAvg k * (velocity mix yR k - velocity mix yL k) := by ring
          _ = _ := by rw [hdiv, Finset.mul_sum]; ring
    simp_rw [hsplit_i]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    ring
  change (∑ k : Fin d,
      (βAvg * (velocity mix yR k - velocity mix yL k) + vAvg k * dβ) *
        ∑ i : Fin n_s, mix.W i * cLog i * vAvg k) +
      -dβ *
        ((∑ k : Fin d, ∑ i : Fin n_s, mix.W i * cLog i * vAvg k ^ 2) +
          ∑ i : Fin n_s, mix.W i * cLog i * Xi i) +
      (∑ i : Fin n_s,
        (mix.W i * Xi i * dβ + mix.R0 * ((stateConc yR i - stateConc yL i) / cLog i) -
          mix.W i * ∑ k : Fin d, βAvg * vAvg k * (velocity mix yR k - velocity mix yL k)) *
          cLog i) =
    mix.R0 * ∑ i : Fin n_s, stateConc yR i - mix.R0 * ∑ i : Fin n_s, stateConc yL i
  rw [hmom_sum, hconc_sum]
  ring

/-- **Remark 3**: $y^\ddagger(y_L, y_R)$ is well-defined when species concentrations vanish; if
$C_{L,i} = 0$ or $C_{R,i} = 0$, the $i$-th concentration component of $y^\ddagger(y_L, y_R)$ is
$0$ without division by zero. -/
theorem ecNumericalState_wellDefined_zero_conc (mix : ThermallyPerfectMixture n_s)
    (yL yR : State d n_s) (i : Fin n_s) (h0 : stateConc yL i = 0 ∨ stateConc yR i = 0) :
    stateConc (ecNumericalState mix yL yR) i = 0 := by
  simp only [ecNumericalState_def, stateConc_mkState]
  rcases h0 with hL | hR
  · exact Real.logarithmicMean_of_nonpos_left hL.le _
  · exact Real.logarithmicMean_of_nonpos_right _ hR.le

end EntropyConservativeNumericalState

end Papers.arxiv_2211_16254
