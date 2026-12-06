module

/- Source paper attribution (adapted work):
   Adapted from: Kehan Long, Yinzhuang Yi, Jorge Cortés, and Nikolay Atanasov,
   "Safe and Stable Control Synthesis for Uncertain System Models via Distributionally Robust
   Optimization", arXiv:2210.01341 (v1), https://arxiv.org/abs/2210.01341v1.
   Copyright (c) 2022 Kehan Long, Yinzhuang Yi, Jorge Cortés, and Nikolay Atanasov, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2210_01341.ReformulationL2

/-!
# Adaptive Cruise Control Model, Certificates, and Distributionally Robust Synthesis

Formalization of the 3-state, 3-uncertainty Adaptive Cruise Control (ACC) model from Section V of
Kehan Long, Yinzhuang Yi, Jorge Cortés, and Nikolay Atanasov, *Safe and Stable Control Synthesis
for Uncertain System Models via Distributionally Robust Optimization* (`arXiv:2210.01341v1`),
instantiating the Euclidean ($L_2$) DRCCP synthesis pipeline on `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- Nominal ACC model: `Papers.arxiv_2210_01341.accDrag`, `Papers.arxiv_2210_01341.accDrift`,
  `Papers.arxiv_2210_01341.accInputMat`, `Papers.arxiv_2210_01341.accSystemMatrix`,
  `Papers.arxiv_2210_01341.accSystemMatrix_mulVec_augmentedControl`,
  `Papers.arxiv_2210_01341.accAdmissibleInputSet`,
  `Papers.arxiv_2210_01341.convex_accAdmissibleInputSet`,
  `Papers.arxiv_2210_01341.isClosed_accAdmissibleInputSet`,
  `Papers.arxiv_2210_01341.isCompact_accAdmissibleInputSet`,
  `Papers.arxiv_2210_01341.accAdmissibleInputSet_nonempty_iff`,
  `Papers.arxiv_2210_01341.accBaselineControl`.
- Certificates: `Papers.arxiv_2210_01341.accVelocityLyapunov`,
  `Papers.arxiv_2210_01341.gradient_accVelocityLyapunov`,
  `Papers.arxiv_2210_01341.not_isPositiveDefiniteFn_accVelocityLyapunov`,
  `Papers.arxiv_2210_01341.not_isControlLyapunovFunction_accVelocityLyapunov`,
  `Papers.arxiv_2210_01341.accSpeedErrorDrift`,
  `Papers.arxiv_2210_01341.accSpeedErrorInputMat`,
  `Papers.arxiv_2210_01341.accSpeedErrorCLF`,
  `Papers.arxiv_2210_01341.isControlLyapunovFunction_accSpeedError`,
  `Papers.arxiv_2210_01341.accCBF`, `Papers.arxiv_2210_01341.gradient_accCBF`,
  `Papers.arxiv_2210_01341.headway_nonneg_of_mem_accSafeSet`,
  `Papers.arxiv_2210_01341.isControlBarrierFunction_accCBF`.
- Parameters & synthesis: `Papers.arxiv_2210_01341.accGrav`,
  `Papers.arxiv_2210_01341.accMass`, `Papers.arxiv_2210_01341.accF0`,
  `Papers.arxiv_2210_01341.accF1`, `Papers.arxiv_2210_01341.accF2`,
  `Papers.arxiv_2210_01341.accDesiredSpeed`, `Papers.arxiv_2210_01341.accLeadSpeed`,
  `Papers.arxiv_2210_01341.accMaxAccelFactor`, `Papers.arxiv_2210_01341.accMaxDecelFactor`,
  `Papers.arxiv_2210_01341.accTablePrintedDecelFactor`,
  `Papers.arxiv_2210_01341.accAdmissibleInputSet_tablePrinted_eq_singleton`,
  `Papers.arxiv_2210_01341.accCBF_tablePrinted_pos_at_zero_headway`,
  `Papers.arxiv_2210_01341.accBaselineControl_mem_accAdmissibleInputSet`,
  `Papers.arxiv_2210_01341.accPerturbationMat`, `Papers.arxiv_2210_01341.accCubeMatrix`,
  `Papers.arxiv_2210_01341.accSupportBoxL2`,
  `Papers.arxiv_2210_01341.isCompact_accSupportBoxL2`,
  `Papers.arxiv_2210_01341.interior_accSupportBoxL2_nonempty`,
  `Papers.arxiv_2210_01341.accSamplesL2`, `Papers.arxiv_2210_01341.accSafeCruiseRegion`,
  `Papers.arxiv_2210_01341.accBaselineControl_perturbation_channels_ne_zero`,
  `Papers.arxiv_2210_01341.accRelaxationProfile`,
  `Papers.arxiv_2210_01341.accBaselineControl_unboundedDRCCPSOCPOptimal`,
  `Papers.arxiv_2210_01341.accBaselineControl_boundedDRCCPSOCPOptimal`,
  `Papers.arxiv_2210_01341.accBaselineControl_isDRSafetyStabilityController_univ`,
  `Papers.arxiv_2210_01341.accBaselineControl_isDRSafetyStabilityController_box`.

## Source correspondence

- `tex/Experiment_formulation.tex`:
  - Eq. (28) (lines 11–38, 173): `Papers.arxiv_2210_01341.accDrag`,
    `Papers.arxiv_2210_01341.accDrift`, `Papers.arxiv_2210_01341.accInputMat`,
    `Papers.arxiv_2210_01341.accSystemMatrix`,
    `Papers.arxiv_2210_01341.accAdmissibleInputSet`,
    `Papers.arxiv_2210_01341.accBaselineControl`.
  - Certificates & Table I (lines 39–49, 150–168):
    `Papers.arxiv_2210_01341.accVelocityLyapunov`, `Papers.arxiv_2210_01341.accSpeedErrorCLF`,
    `Papers.arxiv_2210_01341.isControlLyapunovFunction_accSpeedError`,
    `Papers.arxiv_2210_01341.accCBF`,
    `Papers.arxiv_2210_01341.isControlBarrierFunction_accCBF`,
    `Papers.arxiv_2210_01341.accGrav` through
    `Papers.arxiv_2210_01341.accTablePrintedDecelFactor`,
    `Papers.arxiv_2210_01341.accAdmissibleInputSet_tablePrinted_eq_singleton`,
    `Papers.arxiv_2210_01341.accCBF_tablePrinted_pos_at_zero_headway`,
    `Papers.arxiv_2210_01341.accBaselineControl_mem_accAdmissibleInputSet`.
  - Eq. (29) & Case 1 (lines 55–88, 173–196):
    `Papers.arxiv_2210_01341.accPerturbationMat`,
    `Papers.arxiv_2210_01341.accSupportBoxL2`, `Papers.arxiv_2210_01341.accSamplesL2`,
    `Papers.arxiv_2210_01341.accSafeCruiseRegion`,
    `Papers.arxiv_2210_01341.accRelaxationProfile`,
    `Papers.arxiv_2210_01341.accBaselineControl_unboundedDRCCPSOCPOptimal`,
    `Papers.arxiv_2210_01341.accBaselineControl_boundedDRCCPSOCPOptimal`,
    `Papers.arxiv_2210_01341.accBaselineControl_isDRSafetyStabilityController_univ`,
    `Papers.arxiv_2210_01341.accBaselineControl_isDRSafetyStabilityController_box`.

## Formalization Notes

- **Speed-tracking Lyapunov candidate vs. origin-centered CLF (`Experiment_formulation.tex`,
  line 42)**: $V(x) = (v - v_d)^2$ (`Papers.arxiv_2210_01341.accVelocityLyapunov`) vanishes along
  $\{x \in \mathbb{R}^3 \mid x_1 = v_d\}$ (e.g. at $(1, v_d, 0) \neq 0$), failing origin-centered
  positive definiteness under Definition 2.1, Eq. (2) (`tex/Background.tex:32–37`)
  (`Papers.arxiv_2210_01341.not_isPositiveDefiniteFn_accVelocityLyapunov`,
  `Papers.arxiv_2210_01341.not_isControlLyapunovFunction_accVelocityLyapunov`). On the 1D
  speed-error subsystem $e = v - v_d$, $V_{\mathrm{err}}(e) = e^2$
  (`Papers.arxiv_2210_01341.accSpeedErrorCLF`) satisfies
  `Papers.arxiv_2210_01341.IsControlLyapunovFunction` globally on $\mathbb{R}$ for all $m > 0$
  (`Papers.arxiv_2210_01341.isControlLyapunovFunction_accSpeedError`), while on $\mathbb{R}^3$
  `Papers.arxiv_2210_01341.accVelocityLyapunov` enters the relaxed constraint directly via
  `Papers.arxiv_2210_01341.clcVal` and `Papers.arxiv_2210_01341.uncertainCLC`.
- **Deceleration factor sign in Table I (`Experiment_formulation.tex`,
  lines 149–168, line 164)**: The parameter table prints $c_d = -0.3$
  (`Papers.arxiv_2210_01341.accTablePrintedDecelFactor`), whereas $-c_d g \le u / m \le c_a g$
  (line 36) and $h(x) = z - \frac{1}{2}\frac{(v_0 - v)^2}{c_d g} - 1.8 v$ (line 48) use $c_d > 0$
  (`Papers.arxiv_2210_01341.accMaxDecelFactor = 3 / 10`). Substituting $c_d = -0.3$ collapses
  $[-c_d g, c_a g]$ to $\{0.3 g\}$
  (`Papers.arxiv_2210_01341.accAdmissibleInputSet_tablePrinted_eq_singleton`) and makes
  $h(x) > 0$ at $z = 0$ for faster follower speeds such as $v = 45 > v_0 = 20$
  (`Papers.arxiv_2210_01341.accCBF_tablePrinted_pos_at_zero_headway`), whereas $c_d = 0.3$ yields
  a verified CBF (`Papers.arxiv_2210_01341.isControlBarrierFunction_accCBF`), $z \ge 0$
  (`Papers.arxiv_2210_01341.headway_nonneg_of_mem_accSafeSet`), and admissible braking and
  baseline controls (`Papers.arxiv_2210_01341.accBaselineControl_mem_accAdmissibleInputSet`).
-/

public section

namespace Papers.arxiv_2210_01341

open Filter MeasureTheory Metric ProbabilityTheory Set ODE ChanceConstrained
open scoped ENNReal Kronecker Matrix NNReal Topology

/-! ## 1. Nominal 3-State Adaptive Cruise Control Model -/

private lemma contDiff_coord_fin {d : ℕ} {n : WithTop ℕ∞} (i : Fin d) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).contDiff

private lemma gradient_of_coord_sq_rem {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : EuclideanSpace ℝ (Fin d)} (i : Fin d) (κ : ℝ)
    (hrem : ∀ h : EuclideanSpace ℝ (Fin d), f (x + h) - f x - inner ℝ g h = κ * (h i) ^ 2) :
    gradient f x = g := by
  refine HasGradientAt.gradient (hasGradientAt_iff_isLittleO_nhds_zero.mpr ?_)
  rw [funext hrem, Asymptotics.isLittleO_iff]
  intro c hc
  let B : ℝ := |κ| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) (div_pos hc hB)] with h hh
  rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ hB] at hh
  have hi : |h i| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le h i
  have hsq : |h i| ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
  have habs : ‖κ * (h i) ^ 2‖ = |κ| * |h i| ^ 2 := by rw [Real.norm_eq_abs, abs_mul, abs_pow]
  rw [habs]
  have hle : |κ| * |h i| ^ 2 ≤ B * ‖h‖ ^ 2 := by
    dsimp [B]; nlinarith [abs_nonneg κ, sq_nonneg |h i|, sq_nonneg ‖h‖]
  nlinarith [norm_nonneg h]

/-- Quadratic aerodynamic drag force $F_r(v) = f_0 + f_1 v + f_2 v^2$ at speed `v`. -/
@[expose]
def accDrag (f₀ f₁ f₂ v : ℝ) : ℝ := f₀ + f₁ * v + f₂ * v ^ 2
theorem accDrag_def (f₀ f₁ f₂ v : ℝ) : accDrag f₀ f₁ f₂ v = f₀ + f₁ * v + f₂ * v ^ 2 := rfl
@[simp, grind =] theorem accDrag_apply (f₀ f₁ f₂ v : ℝ) :
    accDrag f₀ f₁ f₂ v = f₀ + f₁ * v + f₂ * v ^ 2 := rfl

/-- Smoothness of `Papers.arxiv_2210_01341.accDrag` in the speed variable. -/
theorem contDiff_accDrag (f₀ f₁ f₂ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (accDrag f₀ f₁ f₂) :=
  (contDiff_const.add (contDiff_const.mul contDiff_id)).add
    (contDiff_const.mul (contDiff_id.pow 2))

/-- Nominal drift $f(x) = [x_1,\; -(1 / m) F_r(x_1),\; v_0 - x_1]^\top$ of the 3-state ACC model. -/
@[expose]
noncomputable def accDrift (m v₀ f₀ f₁ f₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 1, -(1 / m) * accDrag f₀ f₁ f₂ (x 1), v₀ - x 1]
theorem accDrift_def (m v₀ f₀ f₁ f₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    accDrift m v₀ f₀ f₁ f₂ x =
      WithLp.toLp 2 ![x 1, -(1 / m) * accDrag f₀ f₁ f₂ (x 1), v₀ - x 1] := rfl
@[simp, grind =] theorem accDrift_zero (m v₀ f₀ f₁ f₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    accDrift m v₀ f₀ f₁ f₂ x 0 = x 1 := rfl
@[simp, grind =] theorem accDrift_one (m v₀ f₀ f₁ f₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    accDrift m v₀ f₀ f₁ f₂ x 1 = -(1 / m) * accDrag f₀ f₁ f₂ (x 1) := rfl
@[simp, grind =] theorem accDrift_two (m v₀ f₀ f₁ f₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    accDrift m v₀ f₀ f₁ f₂ x 2 = v₀ - x 1 := rfl

/-- `Papers.arxiv_2210_01341.accDrift` is $C^n$-smooth on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_accDrift (m v₀ f₀ f₁ f₂ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (accDrift m v₀ f₀ f₁ f₂) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp <|
    contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact contDiff_coord_fin 1
      · exact contDiff_const.mul ((contDiff_accDrag f₀ f₁ f₂).comp (contDiff_coord_fin 1))
      · exact contDiff_const.sub (contDiff_coord_fin 1)

/-- `Papers.arxiv_2210_01341.accDrift` is locally Lipschitz on `EuclideanSpace ℝ (Fin 3)`. -/
theorem locallyLipschitz_accDrift (m v₀ f₀ f₁ f₂ : ℝ) :
    LocallyLipschitz (accDrift m v₀ f₀ f₁ f₂) :=
  (contDiff_accDrift m v₀ f₀ f₁ f₂ (n := 1)).locallyLipschitz

/-- Nominal input matrix $g(x) = [0,\; 1 / m,\; 0]^\top$ in `Matrix (Fin 3) (Fin 1) ℝ`. -/
@[expose]
noncomputable def accInputMat (m : ℝ) (_ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 / m else 0
theorem accInputMat_def (m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    accInputMat m x = Matrix.of fun i _ ↦ if i = 1 then 1 / m else 0 := rfl
@[simp, grind =] theorem accInputMat_apply (m : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (j : Fin 1) : accInputMat m x i j = if i = 1 then 1 / m else 0 := rfl

open scoped Matrix.Norms.Frobenius in
/-- `Papers.arxiv_2210_01341.accInputMat` is locally Lipschitz under the Frobenius matrix
norm. -/
theorem locallyLipschitz_accInputMat (m : ℝ) : LocallyLipschitz (accInputMat m) :=
  LocallyLipschitz.const _

/-- Augmented $3 \times 2$ nominal system matrix $\tilde{F}(x) = [f(x) \; g(x)]$. -/
@[expose]
noncomputable def accSystemMatrix (m v₀ f₀ f₁ f₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 2) ℝ := systemMatrix (accDrift m v₀ f₀ f₁ f₂) (accInputMat m) x
theorem accSystemMatrix_def (m v₀ f₀ f₁ f₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    accSystemMatrix m v₀ f₀ f₁ f₂ x = systemMatrix (accDrift m v₀ f₀ f₁ f₂) (accInputMat m) x := rfl
@[simp, grind =] theorem accSystemMatrix_zero (m v₀ f₀ f₁ f₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    accSystemMatrix m v₀ f₀ f₁ f₂ x i 0 = accDrift m v₀ f₀ f₁ f₂ x i := rfl
@[simp, grind =] theorem accSystemMatrix_one (m v₀ f₀ f₁ f₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    accSystemMatrix m v₀ f₀ f₁ f₂ x i 1 = if i = 1 then 1 / m else 0 := rfl

/-- Multiplying `Papers.arxiv_2210_01341.accSystemMatrix` by
`Papers.arxiv_2210_01341.augmentedControl u` recovers `f(x) + g(x) u`. -/
theorem accSystemMatrix_mulVec_augmentedControl (m v₀ f₀ f₁ f₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 1)) :
    WithLp.toLp 2 (accSystemMatrix m v₀ f₀ f₁ f₂ x *ᵥ WithLp.ofLp (augmentedControl u)) =
      accDrift m v₀ f₀ f₁ f₂ x + WithLp.toLp 2 (accInputMat m x *ᵥ WithLp.ofLp u) :=
  systemMatrix_mulVec_augmentedControl (accDrift m v₀ f₀ f₁ f₂) (accInputMat m) x u

/-- Admissible augmented input set $\{\underline{u} \mid -c_d g \le u / m \le c_a g\}$. -/
@[expose]
def accAdmissibleInputSet (m grav c_d c_a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {uBar | uBar ∈ augmentedInputSet 1 ∧ -c_d * grav ≤ uBar 1 / m ∧ uBar 1 / m ≤ c_a * grav}
theorem accAdmissibleInputSet_def (m grav c_d c_a : ℝ) : accAdmissibleInputSet m grav c_d c_a =
    {uBar | uBar ∈ augmentedInputSet 1 ∧ -c_d * grav ≤ uBar 1 / m ∧ uBar 1 / m ≤ c_a * grav} := rfl
@[simp, grind =] theorem mem_accAdmissibleInputSet_iff {m grav c_d c_a : ℝ}
    {uBar : EuclideanSpace ℝ (Fin 2)} : uBar ∈ accAdmissibleInputSet m grav c_d c_a ↔
      uBar ∈ augmentedInputSet 1 ∧ -c_d * grav ≤ uBar 1 / m ∧ uBar 1 / m ≤ c_a * grav := Iff.rfl

/-- `Papers.arxiv_2210_01341.accAdmissibleInputSet` is convex over `ℝ`. -/
theorem convex_accAdmissibleInputSet (m grav c_d c_a : ℝ) :
    Convex ℝ (accAdmissibleInputSet m grav c_d c_a) := by
  intro u hu v hv a b ha hb hab; rw [mem_accAdmissibleInputSet_iff] at hu hv ⊢
  have hcomb : (a • u + b • v) 1 / m = a * (u 1 / m) + b * (v 1 / m) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨convex_augmentedInputSet 1 hu.1 hv.1 ha hb hab, ?_, ?_⟩ <;> rw [hcomb]
  · calc -c_d * grav = a * (-c_d * grav) + b * (-c_d * grav) := by
          linear_combination (-c_d * grav) * hab.symm
      _ ≤ a * (u 1 / m) + b * (v 1 / m) :=
          add_le_add (mul_le_mul_of_nonneg_left hu.2.1 ha) (mul_le_mul_of_nonneg_left hv.2.1 hb)
  · calc a * (u 1 / m) + b * (v 1 / m)
        ≤ a * (c_a * grav) + b * (c_a * grav) :=
          add_le_add (mul_le_mul_of_nonneg_left hu.2.2 ha) (mul_le_mul_of_nonneg_left hv.2.2 hb)
      _ = c_a * grav := by linear_combination (c_a * grav) * hab

/-- `Papers.arxiv_2210_01341.accAdmissibleInputSet` is topologically closed in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_accAdmissibleInputSet (m grav c_d c_a : ℝ) :
    IsClosed (accAdmissibleInputSet m grav c_d c_a) := by
  have hcont : Continuous (fun uBar : EuclideanSpace ℝ (Fin 2) ↦ uBar 1 / m) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).div_const m
  exact (isClosed_augmentedInputSet 1).inter
    ((isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const))

/-- For positive vehicle mass `0 < m`, `Papers.arxiv_2210_01341.accAdmissibleInputSet` is
compact. -/
theorem isCompact_accAdmissibleInputSet {m : ℝ} (hm : 0 < m) (grav c_d c_a : ℝ) :
    IsCompact (accAdmissibleInputSet m grav c_d c_a) := by
  let M : ℝ := max |(-c_d * grav) * m| |(c_a * grav) * m|
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 + M)).of_isClosed_subset
    (isClosed_accAdmissibleInputSet m grav c_d c_a) fun uBar hu ↦ ?_
  obtain ⟨hu0, hlow, hhigh⟩ := mem_accAdmissibleInputSet_iff.mp hu
  rw [mem_augmentedInputSet_iff] at hu0
  have hlow' : (-c_d * grav) * m ≤ uBar 1 := (le_div_iff₀ hm).mp hlow
  have hhigh' : uBar 1 ≤ (c_a * grav) * m := (div_le_iff₀ hm).mp hhigh
  have habs1 : |uBar 1| ≤ M := abs_le.mpr
    ⟨by linarith [neg_abs_le ((-c_d * grav) * m), le_max_left |(-c_d * grav) * m|
          |(c_a * grav) * m|],
     by linarith [le_abs_self ((c_a * grav) * m), le_max_right |(-c_d * grav) * m|
          |(c_a * grav) * m|]⟩
  rw [Metric.mem_closedBall, dist_zero_right,
    ← sq_le_sq₀ (norm_nonneg _) (by dsimp [M]; positivity),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [hu0, Real.norm_eq_abs, abs_one]; nlinarith [abs_nonneg (uBar 1)]

/-- For `0 < m` and `0 < grav`, `Papers.arxiv_2210_01341.accAdmissibleInputSet` is nonempty iff
`-c_d ≤ c_a`. -/
theorem accAdmissibleInputSet_nonempty_iff {m grav : ℝ} (hm : 0 < m) (hgrav : 0 < grav)
    {c_d c_a : ℝ} : (accAdmissibleInputSet m grav c_d c_a).Nonempty ↔ -c_d ≤ c_a := by
  refine ⟨fun ⟨uBar, hu⟩ ↦ le_of_mul_le_mul_right
    ((mem_accAdmissibleInputSet_iff.mp hu).2.1.trans (mem_accAdmissibleInputSet_iff.mp hu).2.2)
    hgrav, fun hle ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-m * c_d * grav]
  have hdiv : (-m * c_d * grav) / m = -c_d * grav := by field_simp [hm.ne']
  refine ⟨augmentedControl u, mem_accAdmissibleInputSet_iff.mpr
    ⟨augmentedControl_mem_augmentedInputSet u, ?_, ?_⟩⟩
  · change -c_d * grav ≤ (-m * c_d * grav) / m; linarith
  · change (-m * c_d * grav) / m ≤ c_a * grav
    rw [hdiv]; exact mul_le_mul_of_nonneg_right hle hgrav.le

/-- Baseline drag-canceling controller $\underline{k}(x) = [1,\; F_r(x_1)]^\top$. -/
@[expose]
noncomputable def accBaselineControl (f₀ f₁ f₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) := augmentedControl (WithLp.toLp 2 ![accDrag f₀ f₁ f₂ (x 1)])
theorem accBaselineControl_def (f₀ f₁ f₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    accBaselineControl f₀ f₁ f₂ x =
      augmentedControl (WithLp.toLp 2 ![accDrag f₀ f₁ f₂ (x 1)]) := rfl
@[simp, grind =] theorem accBaselineControl_zero (f₀ f₁ f₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    accBaselineControl f₀ f₁ f₂ x 0 = 1 := rfl
@[simp, grind =] theorem accBaselineControl_one (f₀ f₁ f₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    accBaselineControl f₀ f₁ f₂ x 1 = accDrag f₀ f₁ f₂ (x 1) := rfl

private lemma accBaselineControl_dot_kroneckerNomVec {m : ℝ} (hm : m ≠ 0) (v₀ f₀ f₁ f₂ : ℝ)
    (J : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (accBaselineControl f₀ f₁ f₂ x) ⬝ᵥ
      kroneckerNomVec J (accSystemMatrix m v₀ f₀ f₁ f₂) x =
      gradient J x 0 * x 1 + gradient J x 2 * (v₀ - x 1) := by
  have hmul : accSystemMatrix m v₀ f₀ f₁ f₂ x *ᵥ WithLp.ofLp (accBaselineControl f₀ f₁ f₂ x) =
      ![x 1, 0, v₀ - x 1] := by
    ext i; rw [accSystemMatrix_def, accBaselineControl_def,
      systemMatrix_mulVec_augmentedControl_apply]
    fin_cases i
    · simp [Matrix.mulVec, dotProduct]
    · simp only [Fin.mk_one, accDrift_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        accInputMat_apply, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val_fin_one]; field_simp [hm]; ring
    · simp [Matrix.mulVec, dotProduct]
  rw [kroneckerNomVec_eq_vecMul, dotProduct_comm, ← Matrix.dotProduct_mulVec, hmul]
  simp [dotProduct, Fin.sum_univ_three]

/-! ## 2. Speed-Tracking Lyapunov Candidate and Safe-Distance Control Barrier Function -/

/-- Speed-tracking Lyapunov candidate $V(x) = (x_1 - v_d)^2$ around desired speed `v_d`. -/
@[expose]
def accVelocityLyapunov (v_d : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ := (x 1 - v_d) ^ 2
theorem accVelocityLyapunov_def (v_d : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    accVelocityLyapunov v_d x = (x 1 - v_d) ^ 2 := rfl
@[simp, grind =] theorem accVelocityLyapunov_apply (v_d : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    accVelocityLyapunov v_d x = (x 1 - v_d) ^ 2 := rfl

/-- `Papers.arxiv_2210_01341.accVelocityLyapunov` is $C^n$-smooth on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_accVelocityLyapunov (v_d : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (accVelocityLyapunov v_d) :=
  ((contDiff_coord_fin 1).sub contDiff_const).pow 2

/-- Euclidean gradient $\nabla V(x) = [0,\; 2 (x_1 - v_d),\; 0]^\top$ of
`Papers.arxiv_2210_01341.accVelocityLyapunov`. -/
theorem gradient_accVelocityLyapunov (v_d : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    gradient (accVelocityLyapunov v_d) x = WithLp.toLp 2 ![0, 2 * (x 1 - v_d), 0] :=
  gradient_of_coord_sq_rem 1 1 fun d ↦ by
    rw [accVelocityLyapunov_apply, accVelocityLyapunov_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [PiLp.add_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring

/-- `Papers.arxiv_2210_01341.accVelocityLyapunov v_d` is never origin-centered positive definite
on `EuclideanSpace ℝ (Fin 3)` (vanishing at `(1, v_d, 0) ≠ 0`). -/
theorem not_isPositiveDefiniteFn_accVelocityLyapunov (v_d : ℝ) :
    ¬ IsPositiveDefiniteFn (accVelocityLyapunov v_d) := by
  rw [isPositiveDefiniteFn_iff]; rintro ⟨_, hpos⟩
  let xStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, v_d, 0]
  have hxne : xStar ≠ 0 := fun h0 ↦ by
    have h00 : xStar 0 = 0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h0
    norm_num [xStar] at h00
  have hlt := hpos xStar hxne; simp [xStar] at hlt

/-- `Papers.arxiv_2210_01341.accVelocityLyapunov v_d` cannot satisfy origin-centered
`Papers.arxiv_2210_01341.IsControlLyapunovFunction` on `EuclideanSpace ℝ (Fin 3)` for any
`(f, g, X)` and `v_d : ℝ`. -/
theorem not_isControlLyapunovFunction_accVelocityLyapunov
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 1) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin 3))) (v_d : ℝ) :
    ¬ IsControlLyapunovFunction f g X (accVelocityLyapunov v_d) :=
  fun h ↦ not_isPositiveDefiniteFn_accVelocityLyapunov v_d (isControlLyapunovFunction_iff.mp h).2.1

/-- Reduced 1D speed-error drift $\dot{e} = -(1 / m) F_r(e + v_d)$ on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose]
noncomputable def accSpeedErrorDrift (m v_d f₀ f₁ f₂ : ℝ) (e : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-(1 / m) * accDrag f₀ f₁ f₂ (e 0 + v_d)]
theorem accSpeedErrorDrift_def (m v_d f₀ f₁ f₂ : ℝ) (e : EuclideanSpace ℝ (Fin 1)) :
    accSpeedErrorDrift m v_d f₀ f₁ f₂ e =
      WithLp.toLp 2 ![-(1 / m) * accDrag f₀ f₁ f₂ (e 0 + v_d)] := rfl
@[simp, grind =] theorem accSpeedErrorDrift_zero (m v_d f₀ f₁ f₂ : ℝ)
    (e : EuclideanSpace ℝ (Fin 1)) :
    accSpeedErrorDrift m v_d f₀ f₁ f₂ e 0 = -(1 / m) * accDrag f₀ f₁ f₂ (e 0 + v_d) := rfl

/-- Reduced 1D speed-error input matrix $g_{\mathrm{err}}(e) = [1 / m]$. -/
@[expose]
noncomputable def accSpeedErrorInputMat (m : ℝ) (_ : EuclideanSpace ℝ (Fin 1)) :
    Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / m
theorem accSpeedErrorInputMat_def (m : ℝ) (e : EuclideanSpace ℝ (Fin 1)) :
    accSpeedErrorInputMat m e = Matrix.of fun _ _ ↦ 1 / m := rfl
@[simp, grind =] theorem accSpeedErrorInputMat_apply (m : ℝ) (e : EuclideanSpace ℝ (Fin 1))
    (i j : Fin 1) : accSpeedErrorInputMat m e i j = 1 / m := rfl

/-- Reduced 1D speed-error Lyapunov function $V_{\mathrm{err}}(e) = e_0^2$. -/
@[expose]
def accSpeedErrorCLF (e : EuclideanSpace ℝ (Fin 1)) : ℝ := (e 0) ^ 2
theorem accSpeedErrorCLF_def (e : EuclideanSpace ℝ (Fin 1)) : accSpeedErrorCLF e = (e 0) ^ 2 := rfl
@[simp, grind =] theorem accSpeedErrorCLF_apply (e : EuclideanSpace ℝ (Fin 1)) :
    accSpeedErrorCLF e = (e 0) ^ 2 := rfl

private lemma gradient_accSpeedErrorCLF (e : EuclideanSpace ℝ (Fin 1)) :
    gradient accSpeedErrorCLF e = WithLp.toLp 2 ![2 * e 0] :=
  gradient_of_coord_sq_rem 0 1 fun d ↦ by
    rw [accSpeedErrorCLF_apply, accSpeedErrorCLF_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [PiLp.add_apply, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]; ring

/-- **Global 1D speed-error CLF**: for every `0 < m` and arbitrary `v_d, f₀, f₁, f₂`,
`Papers.arxiv_2210_01341.accSpeedErrorCLF` is a global Control Lyapunov Function on `Set.univ`. -/
theorem isControlLyapunovFunction_accSpeedError {m : ℝ} (hm : 0 < m) (v_d f₀ f₁ f₂ : ℝ) :
    IsControlLyapunovFunction (accSpeedErrorDrift m v_d f₀ f₁ f₂) (accSpeedErrorInputMat m)
      Set.univ accSpeedErrorCLF := by
  rw [isControlLyapunovFunction_iff_artstein]
  refine ⟨(contDiff_coord_fin 0).pow 2, isPositiveDefiniteFn_iff.mpr ⟨by simp, fun e he ↦
    sq_pos_of_ne_zero fun h0 ↦ he (by ext i; fin_cases i; exact h0)⟩,
    ⟨fun s ↦ 5 * s, ODE.isClassK_mul_left (by norm_num), fun e _ he hlg ↦ ?_⟩⟩
  have h0 := congr_fun hlg 0
  rw [lieDerivMat_apply, gradient_accSpeedErrorCLF, Fin.sum_univ_one,
    accSpeedErrorInputMat_apply] at h0
  simp only [Matrix.cons_val_zero] at h0
  have he0 : 2 * e 0 = 0 := (mul_eq_zero.mp h0).resolve_right (one_div_ne_zero hm.ne')
  exact (he (by ext i; fin_cases i; dsimp; linarith)).elim

/-- Safe-distance CBF $h(x) = x_2 - \frac{1}{2} \frac{(v_0 - x_1)^2}{c_d g} - \frac{9}{5} x_1$. -/
@[expose]
noncomputable def accCBF (grav v₀ c_d : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 2 - (1 / 2 : ℝ) * (v₀ - x 1) ^ 2 / (c_d * grav) - (9 / 5 : ℝ) * x 1
theorem accCBF_def (grav v₀ c_d : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : accCBF grav v₀ c_d x =
    x 2 - (1 / 2 : ℝ) * (v₀ - x 1) ^ 2 / (c_d * grav) - (9 / 5 : ℝ) * x 1 := rfl
@[simp, grind =] theorem accCBF_apply (grav v₀ c_d : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    accCBF grav v₀ c_d x =
      x 2 - (1 / 2 : ℝ) * (v₀ - x 1) ^ 2 / (c_d * grav) - (9 / 5 : ℝ) * x 1 := rfl

/-- `Papers.arxiv_2210_01341.accCBF` is $C^n$-smooth on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_accCBF (grav v₀ c_d : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (accCBF grav v₀ c_d) :=
  ((contDiff_coord_fin 2).sub ((contDiff_const.mul
    ((contDiff_const.sub (contDiff_coord_fin 1)).pow 2)).div_const (c_d * grav))).sub
    (contDiff_const.mul (contDiff_coord_fin 1))

/-- Euclidean gradient $\nabla h(x) = [0,\; (v_0 - x_1) / (c_d g) - 9 / 5,\; 1]^\top$ of
`Papers.arxiv_2210_01341.accCBF` when `c_d * grav ≠ 0`. -/
theorem gradient_accCBF {grav c_d : ℝ} (v₀ : ℝ) (hcdg : c_d * grav ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    gradient (accCBF grav v₀ c_d) x = WithLp.toLp 2 ![0, (v₀ - x 1) / (c_d * grav) - 9 / 5, 1] :=
  gradient_of_coord_sq_rem 1 (-(1 / 2 : ℝ) / (c_d * grav)) fun d ↦ mul_right_cancel₀ hcdg <| by
    rw [accCBF_apply, accCBF_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [PiLp.add_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring

/-- For `0 < c_d`, `0 < grav`, and `0 ≤ x 1`, states in `cbfZeroSuperlevelSet (accCBF ...)` satisfy
`0 ≤ x 2`. -/
theorem headway_nonneg_of_mem_accSafeSet {grav v₀ c_d : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hcd : 0 < c_d) (hgrav : 0 < grav) (hv : 0 ≤ x 1)
    (hx : x ∈ cbfZeroSuperlevelSet (accCBF grav v₀ c_d)) : 0 ≤ x 2 := by
  rw [mem_cbfZeroSuperlevelSet_iff, accCBF_apply] at hx
  have hstop : 0 ≤ (1 / 2 : ℝ) * (v₀ - x 1) ^ 2 / (c_d * grav) :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_pos hcd hgrav).le
  linarith

/-- **Adaptive Cruise Control CBF theorem**: for `0 < m`, `0 < grav`, `0 < c_d`, and arbitrary
`v₀, f₀, f₁, f₂`, `Papers.arxiv_2210_01341.accCBF grav v₀ c_d` is a Control Barrier Function on
its safe set. -/
theorem isControlBarrierFunction_accCBF {m grav c_d : ℝ}
    (hm : 0 < m) (hgrav : 0 < grav) (hcd : 0 < c_d) (v₀ f₀ f₁ f₂ : ℝ) :
    IsControlBarrierFunction (accDrift m v₀ f₀ f₁ f₂) (accInputMat m)
      (cbfZeroSuperlevelSet (accCBF grav v₀ c_d)) (accCBF grav v₀ c_d) := by
  have hcdg_pos : 0 < c_d * grav := mul_pos hcd hgrav
  rw [isControlBarrierFunction_iff_artstein]
  refine ⟨contDiff_accCBF grav v₀ c_d,
    ⟨fun s ↦ 5 * s, ODE.isExtendedClassKInf_mul_left (by norm_num), fun x hx hlg ↦ ?_⟩⟩
  rw [mem_cbfZeroSuperlevelSet_iff] at hx; have h0 := congr_fun hlg 0
  rw [lieDerivMat_apply, gradient_accCBF v₀ hcdg_pos.ne', Fin.sum_univ_three] at h0
  simp only [accInputMat_apply, Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero, zero_add,
    Matrix.cons_val_one, Matrix.cons_val_zero, (by decide : (2 : Fin 3) ≠ 1), add_zero] at h0
  have hgrad1 : (v₀ - x 1) / (c_d * grav) - 9 / 5 = 0 :=
    (mul_eq_zero.mp h0).resolve_right (one_div_ne_zero hm.ne')
  have hv_diff : v₀ - x 1 = (9 / 5 : ℝ) * (c_d * grav) :=
    (div_eq_iff hcdg_pos.ne').mp (by linarith)
  have hlf : lieDerivVec (accCBF grav v₀ c_d) (accDrift m v₀ f₀ f₁ f₂) x = v₀ - x 1 := by
    rw [lieDerivVec_eq_dotProduct, gradient_accCBF v₀ hcdg_pos.ne']
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, accDrift_zero, accDrift_one, accDrift_two, hgrad1]; ring
  rw [hlf, hv_diff]; linarith

/-! ## 3. Simulation Parameters and Deceleration Sign-Convention Analysis -/

/-- Gravitational acceleration constant $g = 9.81$. -/
@[expose]
noncomputable def accGrav : ℝ := 981 / 100
theorem accGrav_def : accGrav = 981 / 100 := rfl
/-- Following vehicle mass $m = 1650$. -/
@[expose]
def accMass : ℝ := 1650
theorem accMass_def : accMass = 1650 := rfl
/-- Constant aerodynamic drag coefficient $f_0 = 0.1$. -/
@[expose]
noncomputable def accF0 : ℝ := 1 / 10
theorem accF0_def : accF0 = 1 / 10 := rfl
/-- Linear aerodynamic drag coefficient $f_1 = 5$. -/
@[expose]
def accF1 : ℝ := 5
theorem accF1_def : accF1 = 5 := rfl
/-- Quadratic aerodynamic drag coefficient $f_2 = 0.25$. -/
@[expose]
noncomputable def accF2 : ℝ := 1 / 4
theorem accF2_def : accF2 = 1 / 4 := rfl
/-- Desired cruising speed $v_d = 35$ of the following vehicle. -/
@[expose]
def accDesiredSpeed : ℝ := 35
theorem accDesiredSpeed_def : accDesiredSpeed = 35 := rfl
/-- Constant speed $v_0 = 20$ of the leading vehicle. -/
@[expose]
def accLeadSpeed : ℝ := 20
theorem accLeadSpeed_def : accLeadSpeed = 20 := rfl
/-- Maximum acceleration factor $c_a = 0.3$ (in multiples of $g$). -/
@[expose]
noncomputable def accMaxAccelFactor : ℝ := 3 / 10
theorem accMaxAccelFactor_def : accMaxAccelFactor = 3 / 10 := rfl
/-- Positive maximum deceleration factor $c_d = 0.3$ (in multiples of $g$). -/
@[expose]
noncomputable def accMaxDecelFactor : ℝ := 3 / 10
theorem accMaxDecelFactor_def : accMaxDecelFactor = 3 / 10 := rfl
/-- Literal negative deceleration value $-0.3$ printed in the simulation parameter summary. -/
@[expose]
noncomputable def accTablePrintedDecelFactor : ℝ := -(3 / 10)
theorem accTablePrintedDecelFactor_def : accTablePrintedDecelFactor = -(3 / 10) := rfl

/-- At `c_d = Papers.arxiv_2210_01341.accTablePrintedDecelFactor` (`-3 / 10`),
`Papers.arxiv_2210_01341.accAdmissibleInputSet` collapses to the singleton
`{augmentedControl [m * c_a * g]}`, excluding zero and all braking inputs. -/
theorem accAdmissibleInputSet_tablePrinted_eq_singleton :
    accAdmissibleInputSet accMass accGrav accTablePrintedDecelFactor accMaxAccelFactor =
      {augmentedControl (WithLp.toLp 2 ![accMass * accMaxAccelFactor * accGrav])} := by
  ext uBar; rw [mem_accAdmissibleInputSet_iff, mem_augmentedInputSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hu0, hlow, hhigh⟩ ↦ ?_, ?_⟩
  · rw [accMass_def, accGrav_def, accTablePrintedDecelFactor_def] at hlow
    rw [accMass_def, accGrav_def, accMaxAccelFactor_def] at hhigh
    have hu1 : uBar 1 = accMass * accMaxAccelFactor * accGrav := by
      rw [accMass_def, accMaxAccelFactor_def, accGrav_def]; linarith
    ext i; fin_cases i
    · exact hu0
    · exact hu1
  · rintro rfl; refine ⟨augmentedControl_zero _, ?_, ?_⟩
    · change -accTablePrintedDecelFactor * accGrav ≤
        (accMass * accMaxAccelFactor * accGrav) / accMass
      norm_num [accMass_def, accGrav_def, accTablePrintedDecelFactor_def, accMaxAccelFactor_def]
    · change (accMass * accMaxAccelFactor * accGrav) / accMass ≤ accMaxAccelFactor * accGrav
      norm_num [accMass_def, accGrav_def, accMaxAccelFactor_def]

/-- At zero headway (`z = 0`) with faster follower speed `v = 45 > 20 = v₀`,
`Papers.arxiv_2210_01341.accCBF` is strictly positive under `accTablePrintedDecelFactor` and
strictly negative under `accMaxDecelFactor`. -/
theorem accCBF_tablePrinted_pos_at_zero_headway :
    let xCollision : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 45, 0]
    xCollision 2 = 0 ∧ accLeadSpeed < xCollision 1 ∧
      0 < accCBF accGrav accLeadSpeed accTablePrintedDecelFactor xCollision ∧
      accCBF accGrav accLeadSpeed accMaxDecelFactor xCollision < 0 := by
  intro xCollision; exact ⟨rfl, by norm_num [xCollision, accLeadSpeed_def],
    by norm_num [xCollision, accCBF_apply, accGrav_def, accLeadSpeed_def,
      accTablePrintedDecelFactor_def],
    by norm_num [xCollision, accCBF_apply, accGrav_def, accLeadSpeed_def, accMaxDecelFactor_def]⟩

/-- On `x 1 ∈ Set.Icc 18 22`, `Papers.arxiv_2210_01341.accBaselineControl` (as well as full
braking `-m * c_d * g`) lies inside `Papers.arxiv_2210_01341.accAdmissibleInputSet` under
`accMaxDecelFactor`. -/
theorem accBaselineControl_mem_accAdmissibleInputSet {x : EuclideanSpace ℝ (Fin 3)}
    (hv : x 1 ∈ Set.Icc (18 : ℝ) 22) :
    accBaselineControl accF0 accF1 accF2 x ∈
      accAdmissibleInputSet accMass accGrav accMaxDecelFactor accMaxAccelFactor ∧
    augmentedControl (WithLp.toLp 2 ![-accMass * accMaxDecelFactor * accGrav]) ∈
      accAdmissibleInputSet accMass accGrav accMaxDecelFactor accMaxAccelFactor := by
  obtain ⟨hv1, hv2⟩ := hv; constructor
  · rw [mem_accAdmissibleInputSet_iff]
    refine ⟨augmentedControl_mem_augmentedInputSet _, ?_, ?_⟩
    · rw [accBaselineControl_one, accDrag_apply, accF0_def, accF1_def, accF2_def, accMass_def,
        accGrav_def, accMaxDecelFactor_def]; nlinarith [sq_nonneg (x 1)]
    · rw [accBaselineControl_one, accDrag_apply, accF0_def, accF1_def, accF2_def, accMass_def,
        accGrav_def, accMaxAccelFactor_def]; nlinarith
  · rw [mem_accAdmissibleInputSet_iff]
    refine ⟨augmentedControl_mem_augmentedInputSet _, ?_, ?_⟩
    · change -accMaxDecelFactor * accGrav ≤ (-accMass * accMaxDecelFactor * accGrav) / accMass
      norm_num [accMass_def, accGrav_def, accMaxDecelFactor_def]
    · change (-accMass * accMaxDecelFactor * accGrav) / accMass ≤ accMaxAccelFactor * accGrav
      norm_num [accMass_def, accGrav_def, accMaxDecelFactor_def, accMaxAccelFactor_def]

/-! ## 4. Parametric Uncertainty Matrices for Adaptive Cruise Control -/

/-- Three-channel perturbation matrices $W_1(x), W_2(x), W_3(x)$ in `Matrix (Fin 3) (Fin 2) ℝ`
for aerodynamic drag (`j = 0`), input force (`j = 1`), and headway (`j = 2`). -/
@[expose]
noncomputable def accPerturbationMat (m : ℝ) (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    if j = 0 then (if r = 1 ∧ c = 0 then x 1 / 20 else 0)
    else if j = 1 then (if r = 1 ∧ c = 1 then (1 / 20 : ℝ) / m else 0)
    else if r = 2 ∧ c = 0 then 2 * x 2 / 25 else 0
theorem accPerturbationMat_def (m : ℝ) (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    accPerturbationMat m j x = Matrix.of fun r c ↦
      if j = 0 then (if r = 1 ∧ c = 0 then x 1 / 20 else 0)
      else if j = 1 then (if r = 1 ∧ c = 1 then (1 / 20 : ℝ) / m else 0)
      else if r = 2 ∧ c = 0 then 2 * x 2 / 25 else 0 := rfl
@[simp, grind =] theorem accPerturbationMat_apply (m : ℝ) (j : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (r : Fin 3) (c : Fin 2) :
    accPerturbationMat m j x r c =
      if j = 0 then (if r = 1 ∧ c = 0 then x 1 / 20 else 0)
      else if j = 1 then (if r = 1 ∧ c = 1 then (1 / 20 : ℝ) / m else 0)
      else if r = 2 ∧ c = 0 then 2 * x 2 / 25 else 0 := rfl

/-! ## 5. Support Cube, Empirical Dataset, Safe Cruise Region, and Closed-Loop DRCCP Synthesis -/

private lemma kroneckerPertMat_eq_vecMul_apply {n m k : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (c : Fin (m + 1)) (j : Fin k) :
    kroneckerPertMat J W x c j = (WithLp.ofLp (gradient J x) ᵥ* W j x) c := by
  have hmul : (((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ⊗ₖ gradRowMatrix J x) *
      perturbationVecMatrix W x) (c, 0) j =
      (((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ⊗ₖ gradRowMatrix J x) *ᵥ
        Matrix.vec (W j x)) (c, 0) := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [kroneckerPertMat_apply, hmul, kronecker_gradRowMatrix_mulVec_vec]

/-- Polyhedral facet matrix $C = [I_3,\; -I_3]^\top \in \mathbb{R}^{6 \times 3}$. -/
@[expose]
def accCubeMatrix : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else if i.val = j.val + 3 then -1 else 0
theorem accCubeMatrix_def : accCubeMatrix =
    Matrix.of fun i j ↦ if i.val = j.val then 1 else if i.val = j.val + 3 then -1 else 0 := rfl
@[simp, grind =] theorem accCubeMatrix_apply (i : Fin 6) (j : Fin 3) : accCubeMatrix i j =
    if i.val = j.val then 1 else if i.val = j.val + 3 then -1 else 0 := rfl

/-- Compact Euclidean ($L_2$) hypercube support $\Xi = [-2, 2]^3$. -/
@[expose]
def accSupportBoxL2 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {ζ | accCubeMatrix *ᵥ WithLp.ofLp ζ ≤ fun _ ↦ 2}
theorem accSupportBoxL2_def :
    accSupportBoxL2 = {ζ | accCubeMatrix *ᵥ WithLp.ofLp ζ ≤ fun _ ↦ 2} := rfl
@[simp, grind =] theorem mem_accSupportBoxL2_iff {ζ : EuclideanSpace ℝ (Fin 3)} :
    ζ ∈ accSupportBoxL2 ↔ accCubeMatrix *ᵥ WithLp.ofLp ζ ≤ fun _ ↦ 2 := Iff.rfl

/-- Coordinatewise characterization of `Papers.arxiv_2210_01341.accSupportBoxL2` as
$[-2, 2]^3$. -/
theorem mem_accSupportBoxL2_iff_forall_mem_Icc {ζ : EuclideanSpace ℝ (Fin 3)} :
    ζ ∈ accSupportBoxL2 ↔ ∀ j : Fin 3, ζ j ∈ Set.Icc (-2 : ℝ) 2 := by
  rw [mem_accSupportBoxL2_iff, Pi.le_def]; refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2
    have h3 := h 3; have h4 := h 4; have h5 := h 5
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, accCubeMatrix_apply,
      Fin.isValue] at h0 h1 h2 h3 h4 h5
    norm_num at h0 h1 h2 h3 h4 h5; fin_cases j <;> (dsimp; exact ⟨by linarith, by linarith⟩)
  · have h0 := h 0; have h1 := h 1; have h2 := h 2
    fin_cases i <;>
      (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, accCubeMatrix_apply, Fin.isValue]
       norm_num; linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2])

/-- `Papers.arxiv_2210_01341.accSupportBoxL2` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_accSupportBoxL2 : IsCompact accSupportBoxL2 := by
  have hclosed : IsClosed accSupportBoxL2 := by
    have heq : accSupportBoxL2 = ⋂ j : Fin 3, {ζ | -2 ≤ ζ j ∧ ζ j ≤ 2} := by
      ext ζ; rw [mem_accSupportBoxL2_iff_forall_mem_Icc, Set.mem_iInter]; rfl
    rw [heq]; exact isClosed_iInter fun j ↦
      (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j)).inter
        (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j) continuous_const)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4).of_isClosed_subset hclosed
    fun ζ hζ ↦ ?_
  rw [mem_accSupportBoxL2_iff_forall_mem_Icc] at hζ
  rw [Metric.mem_closedBall, dist_zero_right,
    ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  nlinarith [abs_le.mpr (hζ 0), abs_le.mpr (hζ 1), abs_le.mpr (hζ 2),
    abs_nonneg (ζ 0), abs_nonneg (ζ 1), abs_nonneg (ζ 2)]

/-- `Papers.arxiv_2210_01341.accSupportBoxL2` has nonempty interior in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem interior_accSupportBoxL2_nonempty : (interior accSupportBoxL2).Nonempty := by
  refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 2, fun ζ hζ ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self zero_lt_two⟩⟩
  rw [Metric.mem_ball, dist_zero_right] at hζ
  refine mem_accSupportBoxL2_iff_forall_mem_Icc.mpr fun j ↦ abs_le.mp <|
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ζ j : |ζ j| ≤ ‖ζ‖).trans hζ.le

/-- Non-constant 10-sample empirical uncertainty dataset in
`Papers.arxiv_2210_01341.accSupportBoxL2`. -/
@[expose]
noncomputable def accSamplesL2 (i : Fin 10) : EuclideanSpace ℝ (Fin 3) :=
  if i.val % 2 = 0 then WithLp.toLp 2 ![-(1 : ℝ), 0, 1 / 2]
  else WithLp.toLp 2 ![-1 / 2, 1 / 2, -(1 / 2)]
theorem accSamplesL2_def (i : Fin 10) : accSamplesL2 i =
    if i.val % 2 = 0 then WithLp.toLp 2 ![-(1 : ℝ), 0, 1 / 2]
    else WithLp.toLp 2 ![-1 / 2, 1 / 2, -(1 / 2)] := rfl

/-- Every sample in `Papers.arxiv_2210_01341.accSamplesL2` satisfies
`accCubeMatrix *ᵥ ξ_i ≤ 2`. -/
theorem accCubeMatrix_mulVec_accSamplesL2_le (i : Fin 10) :
    accCubeMatrix *ᵥ WithLp.ofLp (accSamplesL2 i) ≤ fun _ ↦ 2 := by
  change accSamplesL2 i ∈ accSupportBoxL2
  rw [mem_accSupportBoxL2_iff_forall_mem_Icc, accSamplesL2_def]
  split_ifs <;> · intro j; fin_cases j <;> norm_num

/-- Non-degeneracy of the empirical dataset: `accSamplesL2 0 ≠ accSamplesL2 1`. -/
theorem accSamplesL2_zero_ne_one : accSamplesL2 0 ≠ accSamplesL2 1 := fun h ↦ by
  have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h
  norm_num [accSamplesL2_def] at h0

/-- Safe cruising region $\{x \in \mathbb{R}^3 \mid x_1 \in [18, 22] \land 80 \le x_2\}$. -/
@[expose]
def accSafeCruiseRegion : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 1 ∈ Set.Icc (18 : ℝ) 22 ∧ 80 ≤ x 2}
theorem accSafeCruiseRegion_def :
    accSafeCruiseRegion = {x | x 1 ∈ Set.Icc (18 : ℝ) 22 ∧ 80 ≤ x 2} := rfl
@[simp, grind =] theorem mem_accSafeCruiseRegion_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ accSafeCruiseRegion ↔ x 1 ∈ Set.Icc (18 : ℝ) 22 ∧ 80 ≤ x 2 := Iff.rfl

private lemma mem_interior_accSafeCruiseRegion_cruisingPoint :
    WithLp.toLp 2 ![0, 20, 100] ∈ interior accSafeCruiseRegion := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 20, 100]
  refine mem_interior.mpr ⟨Metric.ball x₀ 1, fun x hx ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self zero_lt_one⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hx1 : |x 1 - 20| ≤ ‖x - x₀‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs, x₀, Matrix.cons_val_one, Matrix.cons_val_zero]
      using PiLp.norm_apply_le (x - x₀) 1
  have hx2 : |x 2 - 100| ≤ ‖x - x₀‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs, x₀, Matrix.cons_val]
      using PiLp.norm_apply_le (x - x₀) 2
  have h1 := abs_lt.mp (hx1.trans_lt hx); have h2 := abs_lt.mp (hx2.trans_lt hx)
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- `Papers.arxiv_2210_01341.accSafeCruiseRegion` has nonempty interior in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem interior_accSafeCruiseRegion_nonempty : (interior accSafeCruiseRegion).Nonempty :=
  ⟨WithLp.toLp 2 ![0, 20, 100], mem_interior_accSafeCruiseRegion_cruisingPoint⟩

/-- `Papers.arxiv_2210_01341.accSafeCruiseRegion` lies inside
`Papers.arxiv_2210_01341.cbfZeroSuperlevelSet` of `Papers.arxiv_2210_01341.accCBF` under the
physical parameters. -/
theorem accSafeCruiseRegion_subset_accSafeSet :
    accSafeCruiseRegion ⊆
      cbfZeroSuperlevelSet (accCBF accGrav accLeadSpeed accMaxDecelFactor) := by
  intro x hx; obtain ⟨⟨hv1, hv2⟩, hz⟩ := mem_accSafeCruiseRegion_iff.mp hx
  have hstop : (1 / 2 : ℝ) * (20 - x 1) ^ 2 / (3 / 10 * (981 / 100)) ≤ 1 := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  rw [mem_cbfZeroSuperlevelSet_iff, accCBF_apply, accGrav_def, accLeadSpeed_def,
    accMaxDecelFactor_def]; linarith

private lemma vecMul_kroneckerPertMat_acc_coords {m : ℝ} (J : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (uBar : EuclideanSpace ℝ (Fin 2)) :
    (WithLp.ofLp uBar ᵥ* kroneckerPertMat J (accPerturbationMat m) x) 0 =
      uBar 0 * (gradient J x 1 * (x 1 / 20)) ∧
    (WithLp.ofLp uBar ᵥ* kroneckerPertMat J (accPerturbationMat m) x) 1 =
      uBar 1 * (gradient J x 1 * ((1 / 20 : ℝ) / m)) ∧
    (WithLp.ofLp uBar ᵥ* kroneckerPertMat J (accPerturbationMat m) x) 2 =
      uBar 0 * (gradient J x 2 * (2 * x 2 / 25)) :=
  ⟨by simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, kroneckerPertMat_eq_vecMul_apply,
        Fin.sum_univ_three, accPerturbationMat_apply, Fin.isValue, ↓reduceIte, and_self,
        and_false, false_and, mul_zero, add_zero, zero_add, (by decide : (0 : Fin 3) ≠ 1),
        (by decide : (2 : Fin 3) ≠ 1), (by decide : (1 : Fin 2) ≠ 0)],
   by simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, kroneckerPertMat_eq_vecMul_apply,
        Fin.sum_univ_three, accPerturbationMat_apply, Fin.isValue, ↓reduceIte, and_self,
        and_false, false_and, mul_zero, add_zero, zero_add, one_ne_zero,
        (by decide : (0 : Fin 3) ≠ 1), (by decide : (2 : Fin 3) ≠ 1),
        (by decide : (0 : Fin 2) ≠ 1)],
   by simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, kroneckerPertMat_eq_vecMul_apply,
        Fin.sum_univ_three, accPerturbationMat_apply, Fin.isValue, ↓reduceIte, and_self,
        and_false, false_and, mul_zero, add_zero, zero_add, (by decide : (2 : Fin 3) ≠ 0),
        (by decide : (2 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 2),
        (by decide : (1 : Fin 2) ≠ 0)]⟩

/-- **Active 3-channel parametric uncertainty witness**: at `x₀ = (0, 20, 100)` inside
`interior accSafeCruiseRegion`, every coordinate `j : Fin 3` of `uBarᵀ R_h(x₀)` under
`Papers.arxiv_2210_01341.accBaselineControl` is strictly nonzero. -/
theorem accBaselineControl_perturbation_channels_ne_zero :
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 20, 100]
    x₀ ∈ interior accSafeCruiseRegion ∧ ∀ j : Fin 3,
      (WithLp.ofLp (accBaselineControl accF0 accF1 accF2 x₀) ᵥ*
        kroneckerPertMat (accCBF accGrav accLeadSpeed accMaxDecelFactor)
          (accPerturbationMat accMass) x₀) j ≠ 0 := by
  intro x₀
  have hcdg : accMaxDecelFactor * accGrav ≠ 0 := by
    norm_num [accMaxDecelFactor_def, accGrav_def]
  obtain ⟨hc0, hc1, hc2⟩ := vecMul_kroneckerPertMat_acc_coords (m := accMass)
    (accCBF accGrav accLeadSpeed accMaxDecelFactor) x₀
    (accBaselineControl accF0 accF1 accF2 x₀)
  refine ⟨mem_interior_accSafeCruiseRegion_cruisingPoint, fun j ↦ ?_⟩; fin_cases j
  · dsimp; rw [hc0, gradient_accCBF accLeadSpeed hcdg x₀]
    norm_num [x₀, accLeadSpeed_def]
  · dsimp; rw [hc1, gradient_accCBF accLeadSpeed hcdg x₀]
    norm_num [x₀, accBaselineControl_one, accDrag_apply, accF0_def, accF1_def,
      accF2_def, accMass_def, accLeadSpeed_def]
  · dsimp; rw [hc2, gradient_accCBF accLeadSpeed hcdg x₀]; norm_num [x₀]

/-- Smooth positive CLF relaxation profile $\delta(x) = 5 V(x) + 200$. -/
@[expose]
def accRelaxationProfile (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  5 * accVelocityLyapunov accDesiredSpeed x + 200
theorem accRelaxationProfile_def (x : EuclideanSpace ℝ (Fin 3)) : accRelaxationProfile x =
    5 * accVelocityLyapunov accDesiredSpeed x + 200 := rfl
@[simp, grind =] theorem accRelaxationProfile_apply (x : EuclideanSpace ℝ (Fin 3)) :
    accRelaxationProfile x = 5 * accVelocityLyapunov accDesiredSpeed x + 200 := rfl

private lemma affineUncertainConstraint_sample_le_four_sum_abs {qVec : Fin 2 → ℝ}
    {RMat : Matrix (Fin 2) (Fin 3) ℝ} {offset : ℝ} {uBar : EuclideanSpace ℝ (Fin 2)} (i : Fin 10) :
    let a : Fin 3 → ℝ := WithLp.ofLp uBar ᵥ* RMat
    affineUncertainConstraint qVec RMat offset uBar (WithLp.ofLp (accSamplesL2 i)) +
      3 * ‖WithLp.toLp 2 a‖ ≤
      WithLp.ofLp uBar ⬝ᵥ qVec + offset + 4 * (|a 0| + |a 1| + |a 2|) := by
  intro a
  have hsamp : ∀ j : Fin 3, |accSamplesL2 i j| ≤ 1 := fun j ↦ by
    rw [accSamplesL2_def]; split_ifs <;> fin_cases j <;> norm_num
  have hterm : ∀ j : Fin 3, a j * accSamplesL2 i j ≤ |a j| := fun j ↦
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul_of_nonneg_left (hsamp j) (abs_nonneg _)).trans_eq (mul_one _)))
  have hdot : a ⬝ᵥ WithLp.ofLp (accSamplesL2 i) ≤ |a 0| + |a 1| + |a 2| := by
    rw [dotProduct, Fin.sum_univ_three]; linarith [hterm 0, hterm 1, hterm 2]
  have hnorm : ‖WithLp.toLp 2 a‖ ≤ |a 0| + |a 1| + |a 2| := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]; nlinarith [abs_nonneg (a 0), abs_nonneg (a 1), abs_nonneg (a 2)]
  have haff : affineUncertainConstraint qVec RMat offset uBar (WithLp.ofLp (accSamplesL2 i)) =
      WithLp.ofLp uBar ⬝ᵥ qVec + offset + a ⬝ᵥ WithLp.ofLp (accSamplesL2 i) := by
    rw [affineUncertainConstraint_apply, Matrix.dotProduct_mulVec]; dsimp [a]; ring
  rw [haff]; linarith

private lemma accBaselineControl_sample_slack_nonpos {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ accSafeCruiseRegion) (l : Fin 2) (i : Fin 10) :
    let Ftilde := accSystemMatrix accMass accLeadSpeed accF0 accF1 accF2
    let W := accPerturbationMat accMass
    let V := accVelocityLyapunov accDesiredSpeed
    let h := accCBF accGrav accLeadSpeed accMaxDecelFactor
    let uBar := accBaselineControl accF0 accF1 accF2 x
    let RMat := clfCbfSynthesisRMat W V h x
    affineUncertainConstraint (clfCbfSynthesisQVec Ftilde V h x l) (RMat l)
        (clfCbfSynthesisOffset V (fun s ↦ 5 * s) h (fun s ↦ 5 * s) x (accRelaxationProfile x) l)
        uBar (WithLp.ofLp (accSamplesL2 i)) +
      3 * ‖WithLp.toLp 2 (WithLp.ofLp uBar ᵥ* RMat l)‖ ≤ 0 := by
  intro Ftilde W V h uBar RMat
  obtain ⟨⟨hv1, hv2⟩, hz⟩ := mem_accSafeCruiseRegion_iff.mp hx
  have hm_ne : accMass ≠ 0 := by norm_num [accMass_def]
  have hcdg_ne : accMaxDecelFactor * accGrav ≠ 0 := by
    norm_num [accMaxDecelFactor_def, accGrav_def]
  have hdrag_bds : 0 ≤ accDrag accF0 accF1 accF2 (x 1) ∧
      accDrag accF0 accF1 accF2 (x 1) ≤ 232 := by
    rw [accDrag_apply, accF0_def, accF1_def, accF2_def]
    exact ⟨by nlinarith, by nlinarith⟩
  revert l; rw [Fin.forall_fin_two]; constructor
  · refine (affineUncertainConstraint_sample_le_four_sum_abs i).trans ?_
    let a : Fin 3 → ℝ := WithLp.ofLp uBar ᵥ* kroneckerPertMat V W x
    change WithLp.ofLp uBar ⬝ᵥ clfCbfSynthesisQVec Ftilde V h x 0 +
      clfCbfSynthesisOffset V (fun s ↦ 5 * s) h (fun s ↦ 5 * s) x (accRelaxationProfile x) 0 +
      4 * (|a 0| + |a 1| + |a 2|) ≤ 0
    have hq0 : WithLp.ofLp uBar ⬝ᵥ clfCbfSynthesisQVec Ftilde V h x 0 = 0 := by
      change WithLp.ofLp uBar ⬝ᵥ kroneckerNomVec V Ftilde x = 0
      rw [accBaselineControl_dot_kroneckerNomVec hm_ne, gradient_accVelocityLyapunov]; simp
    have hoff0 : clfCbfSynthesisOffset V (fun s ↦ 5 * s) h (fun s ↦ 5 * s) x
        (accRelaxationProfile x) 0 = -200 := by
      change 5 * V x - accRelaxationProfile x = -200; rw [accRelaxationProfile_apply]; ring
    obtain ⟨hc0, hc1, hc2⟩ := vecMul_kroneckerPertMat_acc_coords (m := accMass) V x uBar
    have ha0 : |a 0| ≤ 38 := by
      dsimp [a]; rw [hc0, gradient_accVelocityLyapunov]
      simp only [uBar, accBaselineControl_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
        accDesiredSpeed_def, one_mul]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have ha1 : |a 1| ≤ 1 := by
      dsimp [a]; rw [hc1, gradient_accVelocityLyapunov]
      simp only [uBar, accBaselineControl_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        accDesiredSpeed_def, accMass_def]
      exact abs_le.mpr ⟨by nlinarith [hdrag_bds.1, hdrag_bds.2],
        by nlinarith [hdrag_bds.1, hdrag_bds.2]⟩
    have ha2 : |a 2| = 0 := by dsimp [a]; rw [hc2, gradient_accVelocityLyapunov]; simp
    linarith
  · refine (affineUncertainConstraint_sample_le_four_sum_abs i).trans ?_
    let b : Fin 3 → ℝ := WithLp.ofLp uBar ᵥ* kroneckerPertMat h W x
    have hb_eq : WithLp.ofLp uBar ᵥ* RMat 1 = -b := Matrix.vecMul_neg _ _
    change WithLp.ofLp uBar ⬝ᵥ clfCbfSynthesisQVec Ftilde V h x 1 +
      clfCbfSynthesisOffset V (fun s ↦ 5 * s) h (fun s ↦ 5 * s) x (accRelaxationProfile x) 1 +
      4 * (|(WithLp.ofLp uBar ᵥ* RMat 1) 0| + |(WithLp.ofLp uBar ᵥ* RMat 1) 1| +
        |(WithLp.ofLp uBar ᵥ* RMat 1) 2|) ≤ 0
    rw [hb_eq]; simp only [Pi.neg_apply, abs_neg]
    have hq1 : WithLp.ofLp uBar ⬝ᵥ clfCbfSynthesisQVec Ftilde V h x 1 =
        x 1 - accLeadSpeed := by
      change WithLp.ofLp uBar ⬝ᵥ (-kroneckerNomVec h Ftilde x) = x 1 - accLeadSpeed
      rw [dotProduct_neg, accBaselineControl_dot_kroneckerNomVec hm_ne,
        gradient_accCBF accLeadSpeed hcdg_ne]
      simp only [Matrix.cons_val_zero, Matrix.cons_val]; ring
    have hstop : (1 / 2 : ℝ) * (20 - x 1) ^ 2 / (3 / 10 * (981 / 100)) ≤ 1 := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    have hoff1 : clfCbfSynthesisOffset V (fun s ↦ 5 * s) h (fun s ↦ 5 * s) x
        (accRelaxationProfile x) 1 ≤ 203 - 5 * x 2 := by
      change -(5 * h x) ≤ 203 - 5 * x 2; dsimp [h]
      rw [accGrav_def, accLeadSpeed_def, accMaxDecelFactor_def]; linarith
    let g1 : ℝ := (accLeadSpeed - x 1) / (accMaxDecelFactor * accGrav) - 9 / 5
    have hg1_bds : -5 / 2 ≤ g1 ∧ g1 ≤ 0 := by
      dsimp [g1]; rw [accLeadSpeed_def, accMaxDecelFactor_def, accGrav_def]
      exact ⟨by have hlow : (-7 / 10 : ℝ) ≤ (20 - x 1) / (3 / 10 * (981 / 100)) := by
                  rw [le_div_iff₀ (by norm_num)]; linarith
                linarith,
             by have hhigh : (20 - x 1) / (3 / 10 * (981 / 100)) ≤ 9 / 5 := by
                  rw [div_le_iff₀ (by norm_num)]; linarith
                linarith⟩
    obtain ⟨hc0, hc1, hc2⟩ := vecMul_kroneckerPertMat_acc_coords (m := accMass) h x uBar
    have hb0 : |b 0| ≤ 3 := by
      dsimp [b]; rw [hc0, gradient_accCBF accLeadSpeed hcdg_ne]
      simp only [uBar, accBaselineControl_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
        one_mul]; change |g1 * (x 1 / 20)| ≤ 3
      exact abs_le.mpr ⟨by nlinarith [hg1_bds.1, hg1_bds.2], by nlinarith [hg1_bds.1, hg1_bds.2]⟩
    have hb1 : |b 1| ≤ 1 := by
      dsimp [b]; rw [hc1, gradient_accCBF accLeadSpeed hcdg_ne]
      simp only [uBar, accBaselineControl_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      change |accDrag accF0 accF1 accF2 (x 1) *
        (g1 * ((1 / 20 : ℝ) / accMass))| ≤ 1; rw [accMass_def]
      exact abs_le.mpr ⟨by nlinarith [hg1_bds.1, hg1_bds.2, hdrag_bds.1, hdrag_bds.2],
        by nlinarith [hg1_bds.1, hg1_bds.2, hdrag_bds.1, hdrag_bds.2]⟩
    have hb2 : |b 2| = 2 * x 2 / 25 := by
      dsimp [b]; rw [hc2, gradient_accCBF accLeadSpeed hcdg_ne]
      simp only [uBar, accBaselineControl_zero, Matrix.cons_val, one_mul]
      exact abs_of_nonneg (by linarith)
    rw [hq1, accLeadSpeed_def, hb2]; linarith

/-- **Unbounded-support DRCCP SOCP optimality for Adaptive Cruise Control**: on
`accSafeCruiseRegion`, `Papers.arxiv_2210_01341.accBaselineControl` achieves global optimality
(`y = 0`) in `IsUnboundedDRCCPSOCPOptimal` and `IsGeneralControlSynthesisOptimal` over
`Set.univ`. -/
theorem accBaselineControl_unboundedDRCCPSOCPOptimal {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ accSafeCruiseRegion) :
    let U := accAdmissibleInputSet accMass accGrav accMaxDecelFactor accMaxAccelFactor
    let Ftilde := accSystemMatrix accMass accLeadSpeed accF0 accF1 accF2
    let W := accPerturbationMat accMass
    let V := accVelocityLyapunov accDesiredSpeed
    let h := accCBF accGrav accLeadSpeed accMaxDecelFactor
    let kBar := accBaselineControl accF0 accF1 accF2 x
    let qVec := clfCbfSynthesisQVec Ftilde V h x; let RMat := clfCbfSynthesisRMat W V h x
    let offset := clfCbfSynthesisOffset V (fun s ↦ 5 * s) h (fun s ↦ 5 * s) x
      (accRelaxationProfile x)
    (∃ t s, IsUnboundedDRCCPSOCPOptimal U kBar accSamplesL2 (3 / 10) (1 / 10) qVec RMat offset
      kBar 0 t s) ∧ IsGeneralControlSynthesisOptimal 2 1 U kBar Set.univ accSamplesL2
        (3 / 10) (1 / 10) qVec RMat offset kBar := by
  intro U Ftilde W V h kBar qVec RMat offset
  have hu :=
    (accBaselineControl_mem_accAdmissibleInputSet (mem_accSafeCruiseRegion_iff.mp hx).1).1
  have hfeas : IsUnboundedDRCCPSOCPFeasible U kBar accSamplesL2 (3 / 10) (1 / 10) qVec RMat offset
      kBar 0 (fun l ↦ 3 * ‖WithLp.toLp 2 (WithLp.ofLp kBar ᵥ* RMat l)‖) 0 := by
    rw [isUnboundedDRCCPSOCPFeasible_iff, socObjectiveIneq_iff_generalControlSynthesisObj_le]
    refine ⟨hu, fun l ↦ ?_, fun l i ↦ ⟨accBaselineControl_sample_slack_nonpos hx l i, le_rfl⟩,
      by simp⟩
    simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero]; linarith
  have hopt_socp : IsUnboundedDRCCPSOCPOptimal U kBar accSamplesL2 (3 / 10) (1 / 10)
      qVec RMat offset kBar 0 (fun l ↦ 3 * ‖WithLp.toLp 2 (WithLp.ofLp kBar ᵥ* RMat l)‖) 0 :=
    isUnboundedDRCCPSOCPOptimal_iff.mpr ⟨hfeas, fun uBar' y' _ _ hsocp' ↦
      (generalControlSynthesisObj_nonneg kBar uBar').trans
        ((socObjectiveIneq_iff_generalControlSynthesisObj_le kBar uBar' y').mp
          ((isUnboundedDRCCPSOCPFeasible_iff.mp hsocp').2.2.2))⟩
  exact ⟨⟨_, _, hopt_socp⟩, (isUnboundedDRCCPSOCPOptimal_imp_optimal (by decide : 0 < 10)
    (by norm_num) ⟨by norm_num, by norm_num⟩ hopt_socp).1⟩

/-- **Bounded-support DRCCP SOCP optimality for Adaptive Cruise Control**: on
`accSafeCruiseRegion`, `Papers.arxiv_2210_01341.accBaselineControl` achieves global optimality
(`y = 0`) in `IsBoundedDRCCPSOCPOptimal` and `IsGeneralControlSynthesisOptimal` over
`accSupportBoxL2`. -/
theorem accBaselineControl_boundedDRCCPSOCPOptimal {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ accSafeCruiseRegion) :
    let U := accAdmissibleInputSet accMass accGrav accMaxDecelFactor accMaxAccelFactor
    let Ftilde := accSystemMatrix accMass accLeadSpeed accF0 accF1 accF2
    let W := accPerturbationMat accMass
    let V := accVelocityLyapunov accDesiredSpeed
    let h := accCBF accGrav accLeadSpeed accMaxDecelFactor
    let kBar := accBaselineControl accF0 accF1 accF2 x
    let qVec := clfCbfSynthesisQVec Ftilde V h x; let RMat := clfCbfSynthesisRMat W V h x
    let offset := clfCbfSynthesisOffset V (fun s ↦ 5 * s) h (fun s ↦ 5 * s) x
      (accRelaxationProfile x)
    (∃ t s β η, IsBoundedDRCCPSOCPOptimal U kBar accCubeMatrix (fun _ ↦ 2) accSamplesL2
      (3 / 10) (1 / 10) qVec RMat offset kBar 0 t s β η) ∧
      IsGeneralControlSynthesisOptimal 2 1 U kBar accSupportBoxL2 accSamplesL2 (3 / 10) (1 / 10)
        qVec RMat offset kBar := by
  intro U Ftilde W V h kBar qVec RMat offset
  have hu :=
    (accBaselineControl_mem_accAdmissibleInputSet (mem_accSafeCruiseRegion_iff.mp hx).1).1
  have hfeas : IsBoundedDRCCPSOCPFeasible U kBar accCubeMatrix (fun _ ↦ 2) accSamplesL2
      (3 / 10) (1 / 10) qVec RMat offset kBar 0
      (fun l ↦ 3 * ‖WithLp.toLp 2 (WithLp.ofLp kBar ᵥ* RMat l)‖) 0
      (fun l ↦ ‖WithLp.toLp 2 (WithLp.ofLp kBar ᵥ* RMat l)‖) 0 := by
    rw [isBoundedDRCCPSOCPFeasible_iff, socObjectiveIneq_iff_generalControlSynthesisObj_le]
    refine ⟨hu, fun _ ↦ norm_nonneg _, fun l ↦ ?_, fun _ _ ↦ le_rfl, fun l i ↦ ?_,
      fun _ _ ↦ ⟨by simp, le_rfl⟩, by simp⟩
    · simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero]; linarith
    · simp only [Pi.zero_apply, Matrix.zero_vecMul, sub_zero, zero_dotProduct, add_zero]
      have hlin : WithLp.ofLp kBar ⬝ᵥ qVec l + 3 * ‖WithLp.toLp 2 (WithLp.ofLp kBar ᵥ* RMat l)‖ +
          (WithLp.ofLp kBar ᵥ* RMat l) ⬝ᵥ WithLp.ofLp (accSamplesL2 i) + offset l =
          affineUncertainConstraint (qVec l) (RMat l) (offset l) kBar
            (WithLp.ofLp (accSamplesL2 i)) +
          3 * ‖WithLp.toLp 2 (WithLp.ofLp kBar ᵥ* RMat l)‖ := by
        rw [affineUncertainConstraint_apply, Matrix.dotProduct_mulVec]; ring
      rw [hlin]; exact accBaselineControl_sample_slack_nonpos hx l i
  have hopt_socp : IsBoundedDRCCPSOCPOptimal U kBar accCubeMatrix (fun _ ↦ 2) accSamplesL2
      (3 / 10) (1 / 10) qVec RMat offset kBar 0
      (fun l ↦ 3 * ‖WithLp.toLp 2 (WithLp.ofLp kBar ᵥ* RMat l)‖) 0
      (fun l ↦ ‖WithLp.toLp 2 (WithLp.ofLp kBar ᵥ* RMat l)‖) 0 :=
    isBoundedDRCCPSOCPOptimal_iff.mpr ⟨hfeas, fun uBar' y' _ _ _ _ hsocp' ↦
      (generalControlSynthesisObj_nonneg kBar uBar').trans
        ((socObjectiveIneq_iff_generalControlSynthesisObj_le kBar uBar' y').mp
          ((isBoundedDRCCPSOCPFeasible_iff.mp hsocp').2.2.2.2.2.2))⟩
  refine ⟨⟨_, _, _, _, hopt_socp⟩, ?_⟩; rw [accSupportBoxL2_def]
  exact (isBoundedDRCCPSOCPOptimal_imp_optimal (by decide : 0 < 10) (by norm_num)
    ⟨by norm_num, by norm_num⟩ isCompact_accSupportBoxL2 accCubeMatrix_mulVec_accSamplesL2_le
    hopt_socp).1

/-- **Closed-loop unbounded-support DRCCP controller theorem for Adaptive Cruise Control**:
`(accBaselineControl, accRelaxationProfile)` satisfies `IsCLFCBFCVaRDRCCPFeasible` pointwise on
`accSafeCruiseRegion` and solves `IsDRSafetyStabilityController` over `Set.univ`. -/
theorem accBaselineControl_isDRSafetyStabilityController_univ :
    (∀ x ∈ accSafeCruiseRegion, IsCLFCBFCVaRDRCCPFeasible 2 1
      (accSystemMatrix accMass accLeadSpeed accF0 accF1 accF2)
      (accPerturbationMat accMass) (accVelocityLyapunov accDesiredSpeed)
      (fun s ↦ 5 * s) (accCBF accGrav accLeadSpeed accMaxDecelFactor)
      (fun s ↦ 5 * s) (accAdmissibleInputSet accMass accGrav accMaxDecelFactor
        accMaxAccelFactor) Set.univ accSamplesL2 (3 / 10) (3 / 10) (1 / 10) x
      (accBaselineControl accF0 accF1 accF2 x) (accRelaxationProfile x)) ∧
    IsDRSafetyStabilityController 2 1
      (accSystemMatrix accMass accLeadSpeed accF0 accF1 accF2)
      (accPerturbationMat accMass) (accVelocityLyapunov accDesiredSpeed)
      (fun s ↦ 5 * s) (accCBF accGrav accLeadSpeed accMaxDecelFactor)
      (fun s ↦ 5 * s) accSafeCruiseRegion
      (accAdmissibleInputSet accMass accGrav accMaxDecelFactor
        accMaxAccelFactor) Set.univ accSamplesL2 (3 / 10) (3 / 10) (1 / 10)
      (accBaselineControl accF0 accF1 accF2) accRelaxationProfile := by
  have hfeas := fun (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ accSafeCruiseRegion) ↦
    (isCLFCBFCVaRDRCCPFeasible_iff_isGeneralControlSynthesisFeasible _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _).mpr (isGeneralControlSynthesisOptimal_iff.mp
        (accBaselineControl_unboundedDRCCPSOCPOptimal hx).2).1
  exact ⟨hfeas, isDRSafetyStabilityController_of_forall_isCLFCBFCVaRDRCCPFeasible
    ⟨by norm_num, by norm_num⟩ hfeas⟩

/-- **Closed-loop bounded-support DRCCP controller theorem for Adaptive Cruise Control**:
`(accBaselineControl, accRelaxationProfile)` satisfies `IsCLFCBFCVaRDRCCPFeasible` pointwise on
`accSafeCruiseRegion` and solves `IsDRSafetyStabilityController` over `accSupportBoxL2`. -/
theorem accBaselineControl_isDRSafetyStabilityController_box :
    (∀ x ∈ accSafeCruiseRegion, IsCLFCBFCVaRDRCCPFeasible 2 1
      (accSystemMatrix accMass accLeadSpeed accF0 accF1 accF2)
      (accPerturbationMat accMass) (accVelocityLyapunov accDesiredSpeed)
      (fun s ↦ 5 * s) (accCBF accGrav accLeadSpeed accMaxDecelFactor)
      (fun s ↦ 5 * s) (accAdmissibleInputSet accMass accGrav accMaxDecelFactor
        accMaxAccelFactor) accSupportBoxL2 accSamplesL2 (3 / 10) (3 / 10) (1 / 10) x
      (accBaselineControl accF0 accF1 accF2 x) (accRelaxationProfile x)) ∧
    IsDRSafetyStabilityController 2 1
      (accSystemMatrix accMass accLeadSpeed accF0 accF1 accF2)
      (accPerturbationMat accMass) (accVelocityLyapunov accDesiredSpeed)
      (fun s ↦ 5 * s) (accCBF accGrav accLeadSpeed accMaxDecelFactor)
      (fun s ↦ 5 * s) accSafeCruiseRegion
      (accAdmissibleInputSet accMass accGrav accMaxDecelFactor
        accMaxAccelFactor) accSupportBoxL2 accSamplesL2 (3 / 10) (3 / 10) (1 / 10)
      (accBaselineControl accF0 accF1 accF2) accRelaxationProfile := by
  have hfeas := fun (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ accSafeCruiseRegion) ↦
    (isCLFCBFCVaRDRCCPFeasible_iff_isGeneralControlSynthesisFeasible _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _).mpr (isGeneralControlSynthesisOptimal_iff.mp
        (accBaselineControl_boundedDRCCPSOCPOptimal hx).2).1
  exact ⟨hfeas, isDRSafetyStabilityController_of_forall_isCLFCBFCVaRDRCCPFeasible
    ⟨by norm_num, by norm_num⟩ hfeas⟩

end Papers.arxiv_2210_01341
