module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Antonio García, R. Abraham
   Sánchez-Isidro, "$\sqrt{T\bar{T}}$-deformed oscillator inspired by ModMax", arXiv:2209.06296
   (v1), https://arxiv.org/abs/2209.06296. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The $\sqrt{T\overline{T}}$-Deformed 2D Oscillator: Core Invariants, Lagrangians, and Hamiltonians

This module formalizes the core two-dimensional configuration-space and phase-space invariants,
the all-orders $\sqrt{T\overline{T}}$-deformed Lagrangian and Hamiltonian functions, the exact
flow equations in $\gamma$, and the conserved frequency/coefficient functions $(A, B)$ and
$(C_1, C_2)$ of `arXiv:2209.06296v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_06296.rot90`: the $90^\circ$ symplectic rotation $q \mapsto (q_1, -q_0)$ on
  `EuclideanSpace ℝ (Fin 2)` representing contraction with $\epsilon^{ij}$.
* `Papers.arxiv_2209_06296.lagrangian0`, `energy0`, `angMom0`, `invariantP`: the unperturbed 2D
  harmonic oscillator Lagrangian $L_0 = S$, energy $E_0 = \sigma$, angular momentum $J_0 = \rho$,
  and radial pairing $P = \langle v, q \rangle$, satisfying $E_0^2 - J_0^2 = L_0^2 + P^2$.
* `Papers.arxiv_2209_06296.deformedLagrangian`, `deformedEnergy`, `deformedAngMom`,
  `lagrangianFlowOp`: the all-orders $\sqrt{T\overline{T}}$-deformed Lagrangian $L$, Noether energy
  $E$, Noether angular momentum $J$, and flow operator $O^\gamma = \partial_\gamma L$.
* `Papers.arxiv_2209_06296.coeffC1`, `coeffC2`: configuration-space coefficient functions
  $C_1, C_2$ expressing $L = C_1 \sigma + C_2 \rho - \|q\|^2 \cosh\gamma$.
* `Papers.arxiv_2209_06296.dualityCharge`, `rotCharge`, `deformedHamiltonian`,
  `hamiltonianFlowOp`, `deformedDualityCharge`, `deformedRotCharge`, `freqA`, `freqB`,
  `deformedHamiltonian_dualityRotate`, `deformedHamiltonian_duality_swap`: phase-space duality and
  rotational charges $s, j$, all-orders deformed Hamiltonian $H$, flow operator
  $O^\gamma_H = -\partial_\gamma H$, deformed charges, oscillator frequencies $A, B$,
  $\gamma = 0$ harmonic-oscillator reductions, and $SO(2)$ / discrete phase-space duality
  invariance.

## Source correspondence

* Abstract & Section 1 (`2209.06296v2.tex:26, 59`): phase-space duality symmetry
  $(q \mapsto p, p \mapsto -q)$ and $SO(2)$ duality rotations.
* Section 2.1 (`2209.06296v2.tex:98-208`): all-orders Lagrangian $\sqrt{T\overline{T}}$
  deformation and flow equation.
* Section 2.2 (`2209.06296v2.tex:210-333`): all-orders Hamiltonian
  $\sqrt{T\overline{T}}$ deformation, deformed charges, and flow equation.
* Section 3 & Section 4 (`2209.06296v2.tex:357-360, 454-492`): definitions
  and algebraic decompositions in terms of $(A, B)$ and $(C_1, C_2)$.

## Formalization notes

None in the definitions and identities formalized in this module; see
`Papers/arxiv_2209_06296/README.md` for statement discrepancies in downstream equations.
-/

public section

namespace Papers.arxiv_2209_06296

open scoped RealInnerProductSpace

/-! ### Two-dimensional rotation operator and inner-product identities -/

/-- The $90^\circ$ symplectic rotation $q \mapsto (q_1, -q_0)$ on `EuclideanSpace ℝ (Fin 2)`,
representing contraction with the two-dimensional Levi-Civita symbol $\epsilon^{ij}$. -/
noncomputable def rot90 : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun q := !₂[q 1, -q 0]
  map_add' u v := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c u := by
    ext i
    fin_cases i <;> simp [mul_neg]
  norm_map' q := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
    ring

theorem rot90_def :
    (rot90 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun q ↦ !₂[q 1, -q 0] := by
  ext q i
  fin_cases i <;> simp [rot90]

@[simp]
theorem rot90_apply_zero (q : EuclideanSpace ℝ (Fin 2)) : rot90 q 0 = q 1 := by
  simp [rot90]

@[simp]
theorem rot90_apply_one (q : EuclideanSpace ℝ (Fin 2)) : rot90 q 1 = -q 0 := by
  simp [rot90]

@[simp]
theorem rot90_rot90 (q : EuclideanSpace ℝ (Fin 2)) : rot90 (rot90 q) = -q := by
  ext i
  fin_cases i <;> simp

theorem norm_rot90 (q : EuclideanSpace ℝ (Fin 2)) : ‖rot90 q‖ = ‖q‖ :=
  rot90.norm_map q

theorem norm_sq_eq_two (q : EuclideanSpace ℝ (Fin 2)) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

theorem inner_eq_two (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

theorem inner_rot90_eq_two (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, rot90 v⟫ = u 0 * v 1 - u 1 * v 0 := by
  rw [inner_eq_two]
  simp [sub_eq_add_neg]

@[simp]
theorem inner_rot90_self (q : EuclideanSpace ℝ (Fin 2)) : ⟪q, rot90 q⟫ = 0 := by
  rw [inner_rot90_eq_two]
  ring

@[simp]
theorem inner_self_rot90 (q : EuclideanSpace ℝ (Fin 2)) : ⟪rot90 q, q⟫ = 0 := by
  rw [real_inner_comm, inner_rot90_self]

theorem inner_rot90_left (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪rot90 u, v⟫ = -⟪u, rot90 v⟫ := by
  rw [inner_eq_two, inner_rot90_eq_two]
  simp
  ring

theorem inner_rot90_rot90 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪rot90 u, rot90 v⟫ = ⟪u, v⟫ :=
  rot90.inner_map_map u v

theorem inner_sq_add_inner_rot90_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ ^ 2 + ⟪u, rot90 v⟫ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_eq_two, inner_rot90_eq_two, norm_sq_eq_two, norm_sq_eq_two]
  ring

/-! ### Configuration-space invariants and deformed Lagrangian -/

/-- The unperturbed 2D harmonic oscillator Lagrangian
$L_0(q, v) = \frac{1}{2}(\|v\|^2 - \|q\|^2)$ with unit masses and frequencies. -/
noncomputable def lagrangian0 (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (‖v‖ ^ 2 - ‖q‖ ^ 2)

theorem lagrangian0_def :
    lagrangian0 = fun q v ↦ (1 / 2 : ℝ) * (‖v‖ ^ 2 - ‖q‖ ^ 2) :=
  (rfl)

@[simp]
theorem lagrangian0_apply (q v : EuclideanSpace ℝ (Fin 2)) :
    lagrangian0 q v = (1 / 2 : ℝ) * (‖v‖ ^ 2 - ‖q‖ ^ 2) :=
  (rfl)

/-- The unperturbed 2D harmonic oscillator energy
$E_0(q, v) = \sigma(q, v) = \frac{1}{2}(\|v\|^2 + \|q\|^2)$. -/
noncomputable def energy0 (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (‖v‖ ^ 2 + ‖q‖ ^ 2)

theorem energy0_def :
    energy0 = fun q v ↦ (1 / 2 : ℝ) * (‖v‖ ^ 2 + ‖q‖ ^ 2) :=
  (rfl)

@[simp]
theorem energy0_apply (q v : EuclideanSpace ℝ (Fin 2)) :
    energy0 q v = (1 / 2 : ℝ) * (‖v‖ ^ 2 + ‖q‖ ^ 2) :=
  (rfl)

/-- The unperturbed 2D angular momentum $J_0(q, v) = \rho(q, v) = \langle v, J_2 q \rangle$. -/
noncomputable def angMom0 (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪v, rot90 q⟫

theorem angMom0_def : angMom0 = fun q v ↦ ⟪v, rot90 q⟫ :=
  (rfl)

@[simp]
theorem angMom0_apply (q v : EuclideanSpace ℝ (Fin 2)) :
    angMom0 q v = ⟪v, rot90 q⟫ :=
  (rfl)

/-- The velocity-position inner product $P(q, v) = \langle v, q \rangle$. -/
noncomputable def invariantP (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪v, q⟫

theorem invariantP_def : invariantP = fun q v ↦ ⟪v, q⟫ :=
  (rfl)

@[simp]
theorem invariantP_apply (q v : EuclideanSpace ℝ (Fin 2)) :
    invariantP q v = ⟪v, q⟫ :=
  (rfl)

theorem energy0_nonneg (q v : EuclideanSpace ℝ (Fin 2)) : 0 ≤ energy0 q v := by
  rw [energy0_apply]
  positivity

/-- The algebraic identity $E_0^2 - J_0^2 = L_0^2 + P^2$. -/
theorem energy0_sq_sub_angMom0_sq (q v : EuclideanSpace ℝ (Fin 2)) :
    energy0 q v ^ 2 - angMom0 q v ^ 2 = lagrangian0 q v ^ 2 + invariantP q v ^ 2 := by
  rw [energy0_apply, angMom0_apply, lagrangian0_apply, invariantP_apply]
  have hL : ⟪v, q⟫ ^ 2 + ⟪v, rot90 q⟫ ^ 2 = ‖v‖ ^ 2 * ‖q‖ ^ 2 :=
    inner_sq_add_inner_rot90_sq v q
  linear_combination -hL

theorem angMom0_sq_le_energy0_sq (q v : EuclideanSpace ℝ (Fin 2)) :
    angMom0 q v ^ 2 ≤ energy0 q v ^ 2 := by
  rw [← sub_nonneg, energy0_sq_sub_angMom0_sq]
  positivity

theorem energy0_pos_of_sq_sub_pos {q v : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    0 < energy0 q v := by
  have hsq : 0 < energy0 q v ^ 2 := by linarith [sq_nonneg (angMom0 q v)]
  have hne : energy0 q v ≠ 0 := fun h ↦ by rw [h] at hsq; norm_num at hsq
  exact lt_of_le_of_ne (energy0_nonneg q v) hne.symm

theorem abs_lagrangian0_le_sqrt (q v : EuclideanSpace ℝ (Fin 2)) :
    |lagrangian0 q v| ≤ Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [energy0_sq_sub_angMom0_sq]
  linarith [sq_nonneg (invariantP q v)]

/-- The all-orders $\sqrt{T\overline{T}}$-deformed Lagrangian
$L(\gamma, q, v) = L_0 \cosh\gamma + \sinh\gamma \sqrt{E_0^2 - J_0^2}$. -/
noncomputable def deformedLagrangian (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  lagrangian0 q v * Real.cosh γ + Real.sinh γ * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)

theorem deformedLagrangian_def :
    deformedLagrangian = fun γ q v ↦
      lagrangian0 q v * Real.cosh γ +
        Real.sinh γ * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) :=
  (rfl)

@[simp]
theorem deformedLagrangian_apply (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    deformedLagrangian γ q v =
      lagrangian0 q v * Real.cosh γ +
        Real.sinh γ * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) :=
  (rfl)

/-- Equivalence of the deformed Lagrangian with the $(S, P)$ expression
$S \cosh\gamma + \sinh\gamma \sqrt{S^2 + P^2}$. -/
theorem deformedLagrangian_eq_SP (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    deformedLagrangian γ q v =
      lagrangian0 q v * Real.cosh γ +
        Real.sinh γ * Real.sqrt (lagrangian0 q v ^ 2 + invariantP q v ^ 2) := by
  rw [deformedLagrangian_apply, energy0_sq_sub_angMom0_sq]

/-- Equivalence of the deformed Lagrangian with the $(E_0, J_0, \|q\|^2)$ expression
$E_0 \cosh\gamma + \sinh\gamma \sqrt{E_0^2 - J_0^2} - \|q\|^2 \cosh\gamma$. -/
theorem deformedLagrangian_eq_energy0 (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    deformedLagrangian γ q v =
      energy0 q v * Real.cosh γ +
        Real.sinh γ * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) -
        ‖q‖ ^ 2 * Real.cosh γ := by
  rw [deformedLagrangian_apply, lagrangian0_apply, energy0_apply]
  ring

/-- The deformed Noether energy
$E(\gamma, q, v) = E_0 \left(\cosh\gamma + \frac{L_0 \sinh\gamma}{\sqrt{E_0^2 - J_0^2}}\right)$. -/
noncomputable def deformedEnergy (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  energy0 q v *
    (Real.cosh γ + lagrangian0 q v * Real.sinh γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2))

theorem deformedEnergy_def :
    deformedEnergy = fun γ q v ↦ energy0 q v *
      (Real.cosh γ +
        lagrangian0 q v * Real.sinh γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)) :=
  (rfl)

@[simp]
theorem deformedEnergy_apply (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    deformedEnergy γ q v = energy0 q v *
      (Real.cosh γ +
        lagrangian0 q v * Real.sinh γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)) :=
  (rfl)

/-- The deformed Noether angular momentum
$J(\gamma, q, v) = J_0 \left(\cosh\gamma + \frac{L_0 \sinh\gamma}{\sqrt{E_0^2 - J_0^2}}\right)$. -/
noncomputable def deformedAngMom (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  angMom0 q v *
    (Real.cosh γ + lagrangian0 q v * Real.sinh γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2))

theorem deformedAngMom_def :
    deformedAngMom = fun γ q v ↦ angMom0 q v *
      (Real.cosh γ +
        lagrangian0 q v * Real.sinh γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)) :=
  (rfl)

@[simp]
theorem deformedAngMom_apply (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    deformedAngMom γ q v = angMom0 q v *
      (Real.cosh γ +
        lagrangian0 q v * Real.sinh γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)) :=
  (rfl)

/-- The all-orders Lagrangian $\sqrt{T\overline{T}}$ flow operator
$O^\gamma = L_0 \sinh\gamma + \cosh\gamma \sqrt{E_0^2 - J_0^2}$. -/
noncomputable def lagrangianFlowOp (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  lagrangian0 q v * Real.sinh γ + Real.cosh γ * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)

theorem lagrangianFlowOp_def :
    lagrangianFlowOp = fun γ q v ↦
      lagrangian0 q v * Real.sinh γ +
        Real.cosh γ * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) :=
  (rfl)

@[simp]
theorem lagrangianFlowOp_apply (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    lagrangianFlowOp γ q v =
      lagrangian0 q v * Real.sinh γ +
        Real.cosh γ * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) :=
  (rfl)

private theorem abs_sinh_lt_cosh (γ : ℝ) : |Real.sinh γ| < Real.cosh γ := by
  rw [abs_lt]
  refine ⟨?_, Real.sinh_lt_cosh γ⟩
  have h := Real.sinh_lt_cosh (-γ)
  rw [Real.sinh_neg, Real.cosh_neg] at h
  linarith

theorem lagrangianFlowOp_pos (γ : ℝ) {q v : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    0 < lagrangianFlowOp γ q v := by
  rw [lagrangianFlowOp_apply]
  set Δ := Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)
  have hΔ : 0 < Δ := Real.sqrt_pos.mpr hpos
  have habs : |lagrangian0 q v| ≤ Δ := abs_lagrangian0_le_sqrt q v
  have hbound : |lagrangian0 q v * Real.sinh γ| < Real.cosh γ * Δ := by
    rw [abs_mul]
    calc
      |lagrangian0 q v| * |Real.sinh γ| ≤ Δ * |Real.sinh γ| :=
        mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ < Δ * Real.cosh γ := mul_lt_mul_of_pos_left (abs_sinh_lt_cosh γ) hΔ
      _ = Real.cosh γ * Δ := mul_comm _ _
  linarith [(abs_lt.mp hbound).1]

/-- Proof that $\sqrt{E^2 - J^2} = O^\gamma = L_0 \sinh\gamma + \cosh\gamma \sqrt{E_0^2 - J_0^2}$
on the non-degenerate locus $E_0^2 - J_0^2 > 0$. -/
theorem sqrt_deformedEnergy_sq_sub_deformedAngMom_sq (γ : ℝ)
    {q v : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    Real.sqrt (deformedEnergy γ q v ^ 2 - deformedAngMom γ q v ^ 2) =
      lagrangianFlowOp γ q v := by
  set Δ := Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)
  have hΔ_ne : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hΔ_sq : Δ ^ 2 = energy0 q v ^ 2 - angMom0 q v ^ 2 :=
    Real.sq_sqrt (le_of_lt hpos)
  have hsq : deformedEnergy γ q v ^ 2 - deformedAngMom γ q v ^ 2 =
      lagrangianFlowOp γ q v ^ 2 := by
    rw [deformedEnergy_apply, deformedAngMom_apply, lagrangianFlowOp_apply]
    set f := Real.cosh γ + lagrangian0 q v * Real.sinh γ / Δ
    have hfac : (energy0 q v * f) ^ 2 - (angMom0 q v * f) ^ 2 = Δ ^ 2 * f ^ 2 := by
      rw [hΔ_sq]
      ring
    rw [hfac]
    dsimp only [f]
    field_simp [hΔ_ne]
    ring
  rw [hsq, Real.sqrt_sq (le_of_lt (lagrangianFlowOp_pos γ hpos))]

/-- The $\sqrt{T\overline{T}}$ flow differential equation
$\frac{\partial L}{\partial \gamma} = O^\gamma$. -/
theorem hasDerivAt_deformedLagrangian (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun g ↦ deformedLagrangian g q v) (lagrangianFlowOp γ q v) γ := by
  simp only [deformedLagrangian_def, lagrangianFlowOp_def]
  have h1 : HasDerivAt (fun g ↦ lagrangian0 q v * Real.cosh g)
      (lagrangian0 q v * Real.sinh γ) γ :=
    (Real.hasDerivAt_cosh γ).const_mul (lagrangian0 q v)
  have h2 : HasDerivAt (fun g ↦ Real.sinh g * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2))
      (Real.cosh γ * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)) γ :=
    (Real.hasDerivAt_sinh γ).mul_const (Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2))
  exact h1.add h2

/-- Configuration-space coefficient function
$C_1(\gamma, q, v) = \cosh\gamma + \frac{\sigma \sinh\gamma}{\sqrt{\sigma^2 - \rho^2}}$
where $\sigma = E_0(q, v)$ and $\rho = J_0(q, v)$. -/
noncomputable def coeffC1 (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cosh γ + energy0 q v * Real.sinh γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)

theorem coeffC1_def :
    coeffC1 = fun γ q v ↦
      Real.cosh γ + energy0 q v * Real.sinh γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) :=
  (rfl)

@[simp]
theorem coeffC1_apply (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    coeffC1 γ q v =
      Real.cosh γ + energy0 q v * Real.sinh γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) :=
  (rfl)

/-- Configuration-space coefficient function
$C_2(\gamma, q, v) = -\frac{\rho \sinh\gamma}{\sqrt{\sigma^2 - \rho^2}}$
where $\sigma = E_0(q, v)$ and $\rho = J_0(q, v)$. -/
noncomputable def coeffC2 (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(angMom0 q v * Real.sinh γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2))

theorem coeffC2_def :
    coeffC2 = fun γ q v ↦
      -(angMom0 q v * Real.sinh γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)) :=
  (rfl)

@[simp]
theorem coeffC2_apply (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    coeffC2 γ q v =
      -(angMom0 q v * Real.sinh γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)) :=
  (rfl)

/-- Decomposition of the deformed Lagrangian in terms of $(C_1, C_2)$:
$L(\gamma, q, v) = C_1 \sigma + C_2 \rho - \|q\|^2 \cosh\gamma$. -/
theorem deformedLagrangian_eq_coeffC1_coeffC2 (γ : ℝ) {q v : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    deformedLagrangian γ q v =
      coeffC1 γ q v * energy0 q v + coeffC2 γ q v * angMom0 q v - ‖q‖ ^ 2 * Real.cosh γ := by
  set Δ := Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)
  have hΔ_ne : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hΔ_sq : Δ ^ 2 = energy0 q v ^ 2 - angMom0 q v ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  rw [deformedLagrangian_eq_energy0, coeffC1_apply, coeffC2_apply]
  change energy0 q v * Real.cosh γ + Real.sinh γ * Δ - ‖q‖ ^ 2 * Real.cosh γ =
    (Real.cosh γ + energy0 q v * Real.sinh γ / Δ) * energy0 q v +
      -(angMom0 q v * Real.sinh γ / Δ) * angMom0 q v - ‖q‖ ^ 2 * Real.cosh γ
  field_simp [hΔ_ne]
  linear_combination Real.sinh γ * hΔ_sq

/-- Algebraic identity $C_1^2 - C_2^2 + 1 = 2 C_1 \cosh\gamma$ on $E_0^2 - J_0^2 > 0$. -/
theorem coeffC1_sq_sub_coeffC2_sq_add_one (γ : ℝ) {q v : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    coeffC1 γ q v ^ 2 - coeffC2 γ q v ^ 2 + 1 = 2 * coeffC1 γ q v * Real.cosh γ := by
  set Δ := Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)
  have hΔ_ne : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hΔ_sq : Δ ^ 2 = energy0 q v ^ 2 - angMom0 q v ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hhyp : Real.cosh γ ^ 2 - Real.sinh γ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq γ
  rw [coeffC1_apply, coeffC2_apply]
  change (Real.cosh γ + energy0 q v * Real.sinh γ / Δ) ^ 2 -
      (-(angMom0 q v * Real.sinh γ / Δ)) ^ 2 + 1 =
    2 * (Real.cosh γ + energy0 q v * Real.sinh γ / Δ) * Real.cosh γ
  field_simp [hΔ_ne]
  linear_combination -Real.sinh γ ^ 2 * hΔ_sq - Δ ^ 2 * hhyp

theorem coeffC1_pos_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (q v : EuclideanSpace ℝ (Fin 2)) :
    0 < coeffC1 γ q v := by
  rw [coeffC1_apply]
  have hcosh : 0 < Real.cosh γ := Real.cosh_pos γ
  have hsinh : 0 ≤ Real.sinh γ := Real.sinh_nonneg_iff.mpr hγ
  have he : 0 ≤ energy0 q v := energy0_nonneg q v
  have hΔ : 0 ≤ Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) := Real.sqrt_nonneg _
  have hterm : 0 ≤ energy0 q v * Real.sinh γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) :=
    div_nonneg (mul_nonneg he hsinh) hΔ
  linarith

/-! ### Phase-space invariants and deformed Hamiltonian -/

/-- The phase-space duality generator $s(q, p) = \frac{1}{2}(\|p\|^2 + \|q\|^2)$. -/
noncomputable def dualityCharge (q p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (‖p‖ ^ 2 + ‖q‖ ^ 2)

theorem dualityCharge_def :
    dualityCharge = fun q p ↦ (1 / 2 : ℝ) * (‖p‖ ^ 2 + ‖q‖ ^ 2) :=
  (rfl)

@[simp]
theorem dualityCharge_apply (q p : EuclideanSpace ℝ (Fin 2)) :
    dualityCharge q p = (1 / 2 : ℝ) * (‖p‖ ^ 2 + ‖q‖ ^ 2) :=
  (rfl)

/-- The phase-space rotational generator $j(q, p) = \langle p, J_2 q \rangle$. -/
noncomputable def rotCharge (q p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪p, rot90 q⟫

theorem rotCharge_def : rotCharge = fun q p ↦ ⟪p, rot90 q⟫ :=
  (rfl)

@[simp]
theorem rotCharge_apply (q p : EuclideanSpace ℝ (Fin 2)) :
    rotCharge q p = ⟪p, rot90 q⟫ :=
  (rfl)

theorem dualityCharge_nonneg (q p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ dualityCharge q p := by
  rw [dualityCharge_apply]
  positivity

/-- The phase-space identity
$s^2 - j^2 = \frac{1}{4}(\|p\|^2 - \|q\|^2)^2 + \langle p, q \rangle^2$. -/
theorem dualityCharge_sq_sub_rotCharge_sq (q p : EuclideanSpace ℝ (Fin 2)) :
    dualityCharge q p ^ 2 - rotCharge q p ^ 2 =
      ((1 / 2 : ℝ) * (‖p‖ ^ 2 - ‖q‖ ^ 2)) ^ 2 + ⟪p, q⟫ ^ 2 := by
  rw [dualityCharge_apply, rotCharge_apply]
  have hL : ⟪p, q⟫ ^ 2 + ⟪p, rot90 q⟫ ^ 2 = ‖p‖ ^ 2 * ‖q‖ ^ 2 :=
    inner_sq_add_inner_rot90_sq p q
  linear_combination -hL

theorem rotCharge_sq_le_dualityCharge_sq (q p : EuclideanSpace ℝ (Fin 2)) :
    rotCharge q p ^ 2 ≤ dualityCharge q p ^ 2 := by
  rw [← sub_nonneg, dualityCharge_sq_sub_rotCharge_sq]
  positivity

/-- The all-orders $\sqrt{T\overline{T}}$-deformed Hamiltonian
$H(\gamma, q, p) = s \cosh\gamma - \sqrt{s^2 - j^2} \sinh\gamma$. -/
noncomputable def deformedHamiltonian (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dualityCharge q p * Real.cosh γ -
    Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) * Real.sinh γ

theorem deformedHamiltonian_def :
    deformedHamiltonian = fun γ q p ↦
      dualityCharge q p * Real.cosh γ -
        Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) * Real.sinh γ :=
  (rfl)

@[simp]
theorem deformedHamiltonian_apply (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    deformedHamiltonian γ q p =
      dualityCharge q p * Real.cosh γ -
        Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) * Real.sinh γ :=
  (rfl)

/-- The all-orders Hamiltonian $\sqrt{T\overline{T}}$ flow operator
$O^\gamma_H = -s \sinh\gamma + \cosh\gamma \sqrt{s^2 - j^2}$. -/
noncomputable def hamiltonianFlowOp (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -dualityCharge q p * Real.sinh γ +
    Real.cosh γ * Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)

theorem hamiltonianFlowOp_def :
    hamiltonianFlowOp = fun γ q p ↦
      -dualityCharge q p * Real.sinh γ +
        Real.cosh γ * Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) :=
  (rfl)

@[simp]
theorem hamiltonianFlowOp_apply (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianFlowOp γ q p =
      -dualityCharge q p * Real.sinh γ +
        Real.cosh γ * Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) :=
  (rfl)

/-- The Hamiltonian flow equation $\frac{\partial H}{\partial \gamma} = -O^\gamma_H$. -/
theorem hasDerivAt_deformedHamiltonian (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun g ↦ deformedHamiltonian g q p) (-hamiltonianFlowOp γ q p) γ := by
  simp only [deformedHamiltonian_def, hamiltonianFlowOp_def]
  have h1 : HasDerivAt (fun g ↦ dualityCharge q p * Real.cosh g)
      (dualityCharge q p * Real.sinh γ) γ :=
    (Real.hasDerivAt_cosh γ).const_mul (dualityCharge q p)
  have h2 : HasDerivAt
      (fun g ↦ Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) * Real.sinh g)
      (Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) * Real.cosh γ) γ :=
    (Real.hasDerivAt_sinh γ).const_mul (Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2))
  refine (h1.sub h2).congr_deriv ?_
  ring

/-- The all-orders deformed duality charge
$s_\gamma(q, p) = s_0 \left(\cosh\gamma - \frac{s_0 \sinh\gamma}{\sqrt{s_0^2 - j_0^2}}\right)$. -/
noncomputable def deformedDualityCharge (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dualityCharge q p *
    (Real.cosh γ -
      dualityCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2))

theorem deformedDualityCharge_def :
    deformedDualityCharge = fun γ q p ↦ dualityCharge q p *
      (Real.cosh γ -
        dualityCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) :=
  (rfl)

@[simp]
theorem deformedDualityCharge_apply (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    deformedDualityCharge γ q p = dualityCharge q p *
      (Real.cosh γ -
        dualityCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) :=
  (rfl)

/-- The all-orders deformed rotational charge
$j_\gamma(q, p) = j_0 \left(\cosh\gamma - \frac{s_0 \sinh\gamma}{\sqrt{s_0^2 - j_0^2}}\right)$. -/
noncomputable def deformedRotCharge (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  rotCharge q p *
    (Real.cosh γ -
      dualityCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2))

theorem deformedRotCharge_def :
    deformedRotCharge = fun γ q p ↦ rotCharge q p *
      (Real.cosh γ -
        dualityCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) :=
  (rfl)

@[simp]
theorem deformedRotCharge_apply (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    deformedRotCharge γ q p = rotCharge q p *
      (Real.cosh γ -
        dualityCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) :=
  (rfl)

/-- All-orders scaling ratio invariance $\frac{s_\gamma}{j_\gamma} = \frac{s_0}{j_0}$ on
$s_0^2 - j_0^2 > 0$ and $j_0 \ne 0$. -/
theorem deformedDualityCharge_div_deformedRotCharge (γ : ℝ) {q p : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) (hj : rotCharge q p ≠ 0)
    (hscale : Real.cosh γ - dualityCharge q p * Real.sinh γ /
      Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ≠ 0) :
    deformedDualityCharge γ q p / deformedRotCharge γ q p =
      dualityCharge q p / rotCharge q p := by
  rw [deformedDualityCharge_apply, deformedRotCharge_apply]
  set Δ := Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)
  have hΔ : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hnum : Real.cosh γ * Δ - dualityCharge q p * Real.sinh γ ≠ 0 := by
    intro h0
    apply hscale
    rw [sub_eq_zero, eq_div_iff hΔ]
    linarith
  field_simp [hj, hΔ, hnum]

/-- Phase-space oscillator frequency
$A(\gamma, q, p) = \cosh\gamma - \frac{s \sinh\gamma}{\sqrt{s^2 - j^2}}$. -/
noncomputable def freqA (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cosh γ -
    dualityCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)

theorem freqA_def :
    freqA = fun γ q p ↦ Real.cosh γ -
      dualityCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) :=
  (rfl)

@[simp]
theorem freqA_apply (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    freqA γ q p = Real.cosh γ -
      dualityCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) :=
  (rfl)

/-- Phase-space oscillator frequency
$B(\gamma, q, p) = \frac{j \sinh\gamma}{\sqrt{s^2 - j^2}}$. -/
noncomputable def freqB (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  rotCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)

theorem freqB_def :
    freqB = fun γ q p ↦
      rotCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) :=
  (rfl)

@[simp]
theorem freqB_apply (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    freqB γ q p =
      rotCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) :=
  (rfl)

/-- Decomposition of the deformed Hamiltonian in terms of $(A, B)$:
$H(\gamma, q, p) = A(\gamma, q, p) s(q, p) + B(\gamma, q, p) j(q, p)$. -/
theorem deformedHamiltonian_eq_freqA_freqB (γ : ℝ) {q p : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    deformedHamiltonian γ q p =
      freqA γ q p * dualityCharge q p + freqB γ q p * rotCharge q p := by
  set Δ := Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)
  have hΔ_ne : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hΔ_sq : Δ ^ 2 = dualityCharge q p ^ 2 - rotCharge q p ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  rw [deformedHamiltonian_apply, freqA_apply, freqB_apply]
  change dualityCharge q p * Real.cosh γ - Δ * Real.sinh γ =
    (Real.cosh γ - dualityCharge q p * Real.sinh γ / Δ) * dualityCharge q p +
      rotCharge q p * Real.sinh γ / Δ * rotCharge q p
  field_simp [hΔ_ne]
  linear_combination -Real.sinh γ * hΔ_sq

/-- Symmetry relating configuration-space $C_1(\gamma)$ and phase-space $A(-\gamma)$ on identical
vector arguments. -/
theorem coeffC1_eq_freqA_neg (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    coeffC1 γ q v = freqA (-γ) q v := by
  rw [coeffC1_apply, freqA_apply, energy0_apply, angMom0_apply, dualityCharge_apply,
    rotCharge_apply, Real.cosh_neg, Real.sinh_neg]
  ring

/-- Symmetry relating configuration-space $C_2(\gamma)$ and phase-space $B(-\gamma)$ on identical
vector arguments. -/
theorem coeffC2_eq_freqB_neg (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    coeffC2 γ q v = freqB (-γ) q v := by
  rw [coeffC2_apply, freqB_apply, energy0_apply, angMom0_apply, dualityCharge_apply,
    rotCharge_apply, Real.sinh_neg]
  ring

/-- Proof that $\sqrt{s_\gamma^2 - j_\gamma^2} = O^\gamma_H$ when $A(\gamma, q, p) \ge 0$ and
$s_0^2 - j_0^2 > 0$. -/
theorem sqrt_deformedDualityCharge_sq_sub_deformedRotCharge_sq (γ : ℝ)
    {q p : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2)
    (hA : 0 ≤ freqA γ q p) :
    Real.sqrt (deformedDualityCharge γ q p ^ 2 - deformedRotCharge γ q p ^ 2) =
      hamiltonianFlowOp γ q p := by
  set Δ := Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hpos
  have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
  have hΔ_sq : Δ ^ 2 = dualityCharge q p ^ 2 - rotCharge q p ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hsq : deformedDualityCharge γ q p ^ 2 - deformedRotCharge γ q p ^ 2 =
      (Δ * freqA γ q p) ^ 2 := by
    rw [deformedDualityCharge_apply, deformedRotCharge_apply, freqA_apply]
    set f := Real.cosh γ - dualityCharge q p * Real.sinh γ / Δ
    have hfac : (dualityCharge q p * f) ^ 2 - (rotCharge q p * f) ^ 2 = Δ ^ 2 * f ^ 2 := by
      rw [hΔ_sq]
      ring
    rw [hfac]
    ring
  rw [hsq, Real.sqrt_sq (mul_nonneg (le_of_lt hΔ_pos) hA), freqA_apply, hamiltonianFlowOp_apply]
  change Δ * (Real.cosh γ - dualityCharge q p * Real.sinh γ / Δ) =
    -dualityCharge q p * Real.sinh γ + Real.cosh γ * Δ
  field_simp [hΔ_ne]
  ring

/-! ### Zero-parameter reductions and phase-space duality invariance -/

/-- At $\gamma = 0$, `deformedLagrangian` reduces to `lagrangian0`. -/
theorem deformedLagrangian_zero (q v : EuclideanSpace ℝ (Fin 2)) :
    deformedLagrangian 0 q v = lagrangian0 q v := by
  simp

/-- At $\gamma = 0$, `deformedEnergy` reduces to `energy0`. -/
theorem deformedEnergy_zero (q v : EuclideanSpace ℝ (Fin 2)) :
    deformedEnergy 0 q v = energy0 q v := by
  simp

/-- At $\gamma = 0$, `deformedAngMom` reduces to `angMom0`. -/
theorem deformedAngMom_zero (q v : EuclideanSpace ℝ (Fin 2)) :
    deformedAngMom 0 q v = angMom0 q v := by
  simp

/-- At $\gamma = 0$, `coeffC1` reduces to $1$. -/
theorem coeffC1_zero (q v : EuclideanSpace ℝ (Fin 2)) :
    coeffC1 0 q v = 1 := by
  simp

/-- At $\gamma = 0$, `coeffC2` reduces to $0$. -/
theorem coeffC2_zero (q v : EuclideanSpace ℝ (Fin 2)) :
    coeffC2 0 q v = 0 := by
  simp

/-- At $\gamma = 0$, `deformedHamiltonian` reduces to the harmonic oscillator Hamiltonian
$s_0 = \frac{1}{2}(\|p\|^2 + \|q\|^2)$. -/
theorem deformedHamiltonian_zero (q p : EuclideanSpace ℝ (Fin 2)) :
    deformedHamiltonian 0 q p = dualityCharge q p := by
  simp

/-- At $\gamma = 0$, `deformedDualityCharge` reduces to `dualityCharge`. -/
theorem deformedDualityCharge_zero (q p : EuclideanSpace ℝ (Fin 2)) :
    deformedDualityCharge 0 q p = dualityCharge q p := by
  simp

/-- At $\gamma = 0$, `deformedRotCharge` reduces to `rotCharge`. -/
theorem deformedRotCharge_zero (q p : EuclideanSpace ℝ (Fin 2)) :
    deformedRotCharge 0 q p = rotCharge q p := by
  simp

/-- At $\gamma = 0$, `freqA` reduces to $1$. -/
theorem freqA_zero (q p : EuclideanSpace ℝ (Fin 2)) :
    freqA 0 q p = 1 := by
  simp

/-- At $\gamma = 0$, `freqB` reduces to $0$. -/
theorem freqB_zero (q p : EuclideanSpace ℝ (Fin 2)) :
    freqB 0 q p = 0 := by
  simp

/-- Continuous $SO(2)$ phase-space duality invariance of `dualityCharge`:
$s(\cos\theta\, q + \sin\theta\, p, -\sin\theta\, q + \cos\theta\, p) = s(q, p)$. -/
theorem dualityCharge_dualityRotate (θ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    dualityCharge (Real.cos θ • q + Real.sin θ • p)
      (-(Real.sin θ • q) + Real.cos θ • p) = dualityCharge q p := by
  rw [dualityCharge_apply, dualityCharge_apply, add_comm (-(Real.sin θ • q)) (Real.cos θ • p),
    ← sub_eq_add_neg, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, norm_smul,
    norm_smul, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm p q]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  linear_combination (1 / 2 : ℝ) * (‖q‖ ^ 2 + ‖p‖ ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Continuous $SO(2)$ phase-space duality invariance of `rotCharge`:
$j(\cos\theta\, q + \sin\theta\, p, -\sin\theta\, q + \cos\theta\, p) = j(q, p)$. -/
theorem rotCharge_dualityRotate (θ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    rotCharge (Real.cos θ • q + Real.sin θ • p)
      (-(Real.sin θ • q) + Real.cos θ • p) = rotCharge q p := by
  have hqp : ⟪q, rot90 p⟫ = -⟪p, rot90 q⟫ := by
    rw [← inner_rot90_left, real_inner_comm]
  rw [rotCharge_apply, rotCharge_apply]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_neg_left,
    real_inner_smul_left, real_inner_smul_right, inner_rot90_self, hqp]
  linear_combination ⟪p, rot90 q⟫ * Real.cos_sq_add_sin_sq θ

/-- Continuous $SO(2)$ phase-space duality invariance of `deformedHamiltonian`
(`2209.06296v2.tex:26, 59`). -/
theorem deformedHamiltonian_dualityRotate (γ θ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    deformedHamiltonian γ (Real.cos θ • q + Real.sin θ • p)
      (-(Real.sin θ • q) + Real.cos θ • p) = deformedHamiltonian γ q p := by
  simp only [deformedHamiltonian_apply, dualityCharge_dualityRotate, rotCharge_dualityRotate]

/-- Discrete phase-space duality invariance $H(\gamma, p, -q) = H(\gamma, q, p)$ under
$(q, p) \mapsto (p, -q)$ (`2209.06296v2.tex:26, 59`). -/
theorem deformedHamiltonian_duality_swap (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    deformedHamiltonian γ p (-q) = deformedHamiltonian γ q p := by
  simpa using deformedHamiltonian_dualityRotate γ (Real.pi / 2) q p

end Papers.arxiv_2209_06296
