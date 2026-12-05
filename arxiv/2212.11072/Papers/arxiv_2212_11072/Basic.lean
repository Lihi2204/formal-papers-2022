module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Global existence and
   Blow-up for the 1D damped compressible Euler equations with time and space dependent
   perturbation", arXiv:2212.11072v2, https://arxiv.org/abs/2212.11072, DOI:
   https://doi.org/10.1016/j.na.2024.113658. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Barotropic Thermodynamics, Riemann Invariants, and Bootstrap Bounds (`arXiv:2212.11072v2`)

Barotropic ideal-gas pressure and acoustic impedance, forward and inverse Riemann-invariant
diffeomorphisms, compact-state-enclosure correspondence, quantitative small-$(r, s)$ bootstrap
estimates, and the characteristic antiderivative $\theta_\gamma(u)$ for the 1D Lagrangian
compressible Euler equations (`arXiv:2212.11072v2`, under standard Lean axioms).

## Main declarations

- `Papers.arxiv_2212_11072.lagrangianPressure`,
  `Papers.arxiv_2212_11072.lagrangianSoundSpeed`,
  `Papers.arxiv_2212_11072.lagrangianEnthalpyAux`,
  `Papers.arxiv_2212_11072.integral_Ioi_lagrangianSoundSpeed`: barotropic pressure law,
  characteristic speed, and enthalpy integral representation.
- `Papers.arxiv_2212_11072.riemannR`, `Papers.arxiv_2212_11072.riemannS`,
  `Papers.arxiv_2212_11072.riemannAdmissibleSet`,
  `Papers.arxiv_2212_11072.specificVolumeOfRiemann`,
  `Papers.arxiv_2212_11072.velocityOfRiemann`,
  `Papers.arxiv_2212_11072.riemannMap`, `Papers.arxiv_2212_11072.ofRiemannMap`: Riemann
  invariants and smooth coordinate equivalence with `{p : ℝ × ℝ | 0 < p.1}`.
- `Papers.arxiv_2212_11072.smallRiemannDelta`,
  `Papers.arxiv_2212_11072.smallRiemannLipConst`,
  `Papers.arxiv_2212_11072.exists_small_riemann_bootstrap_bounds`: quantitative small-$(r, s)$
  bootstrap bounds.
- `Papers.arxiv_2212_11072.thetaAux`, `Papers.arxiv_2212_11072.hasDerivAt_thetaAux`,
  `Papers.arxiv_2212_11072.abs_thetaAux_le_mul_abs_sub_one_on_Icc`: unified antiderivative of
  $\sqrt{c(u)}$ across $\gamma = 3$ and $\gamma \ne 3$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.11072v2`):
- Lines 108–111 (`\eqref{poly}`): `lagrangianPressure`, `hasDerivAt_lagrangianPressure`.
- Lines 564–571 (`\eqref{ri}`): `lagrangianSoundSpeed`, `lagrangianEnthalpyAux`,
  `integral_Ioi_lagrangianSoundSpeed`, `riemannR`, `riemannS`, `riemannAdmissibleSet`,
  `specificVolumeOfRiemann`, `velocityOfRiemann`, `riemannMap`, `ofRiemannMap`.
- Lines 601–606 (`\theta_\gamma`): `thetaAux`, `hasDerivAt_thetaAux`.
- Lines 1417–1425 (`\label{s-es}`, `\eqref{u-a}`–`\eqref{rs-e}`): `smallRiemannDelta`,
  `smallRiemannLipConst`, `exists_small_riemann_bootstrap_bounds`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11072

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Barotropic Ideal Gas Thermodynamics -/

section Thermodynamics

/-- Barotropic ideal-gas pressure law $p(u) = u^{-\gamma} / \gamma$ in Lagrangian specific volume
$u > 0$. -/
def lagrangianPressure (γ u : ℝ) : ℝ := u ^ (-γ) / γ

/-- Defining equation for `lagrangianPressure`. -/
theorem lagrangianPressure_def (γ u : ℝ) : lagrangianPressure γ u = u ^ (-γ) / γ := by rfl

@[simp, grind =]
theorem lagrangianPressure_one (γ : ℝ) : lagrangianPressure γ 1 = γ⁻¹ := by
  simp [lagrangianPressure_def]

/-- For $\gamma > 0$ and $u > 0$, `lagrangianPressure γ u` is strictly positive. -/
theorem lagrangianPressure_pos {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) :
    0 < lagrangianPressure γ u :=
  div_pos (Real.rpow_pos_of_pos hu (-γ)) hγ

/-- For $\gamma \ge 0$ and $u \ge 0$, `lagrangianPressure γ u` is nonnegative. -/
theorem lagrangianPressure_nonneg {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) :
    0 ≤ lagrangianPressure γ u :=
  div_nonneg (Real.rpow_nonneg hu (-γ)) hγ

/-- Derivative of `lagrangianPressure γ` at $u > 0$ for $\gamma \ne 0$:
$p'(u) = -u^{-(\gamma + 1)}$. -/
theorem hasDerivAt_lagrangianPressure {γ u : ℝ} (hγ : γ ≠ 0) (hu : 0 < u) :
    HasDerivAt (lagrangianPressure γ) (-(u ^ (-(γ + 1)))) u := by
  have h := (Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hu.ne')).div_const γ
  refine h.congr_deriv ?_
  rw [show -γ - 1 = -(γ + 1) by ring]
  field_simp [hγ]

/-- Pointwise `deriv` formula for `lagrangianPressure γ` at $u > 0$ when $\gamma \ne 0$. -/
theorem deriv_lagrangianPressure {γ u : ℝ} (hγ : γ ≠ 0) (hu : 0 < u) :
    deriv (lagrangianPressure γ) u = -(u ^ (-(γ + 1))) :=
  (hasDerivAt_lagrangianPressure hγ hu).deriv

/-- Smoothness (`ContDiffOn ℝ ∞`) of `lagrangianPressure γ` on $(0, \infty)$. -/
theorem contDiffOn_lagrangianPressure (γ : ℝ) :
    ContDiffOn ℝ ∞ (lagrangianPressure γ) (Ioi 0) :=
  (contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx).div_const γ

/-- Lagrangian acoustic impedance / characteristic speed
$c(u) = u^{-(\gamma + 1)/2} = \sqrt{-p'(u)}$. -/
def lagrangianSoundSpeed (γ u : ℝ) : ℝ := u ^ (-(γ + 1) / 2)

/-- Defining equation for `lagrangianSoundSpeed`. -/
theorem lagrangianSoundSpeed_def (γ u : ℝ) :
    lagrangianSoundSpeed γ u = u ^ (-(γ + 1) / 2) := by rfl

@[simp, grind =]
theorem lagrangianSoundSpeed_one (γ : ℝ) : lagrangianSoundSpeed γ 1 = 1 := by
  simp [lagrangianSoundSpeed_def]

/-- For $u > 0$, `lagrangianSoundSpeed γ u` is strictly positive. -/
theorem lagrangianSoundSpeed_pos {γ u : ℝ} (hu : 0 < u) : 0 < lagrangianSoundSpeed γ u :=
  Real.rpow_pos_of_pos hu _

/-- For $u \ge 0$, `lagrangianSoundSpeed γ u` is nonnegative. -/
theorem lagrangianSoundSpeed_nonneg {γ u : ℝ} (hu : 0 ≤ u) : 0 ≤ lagrangianSoundSpeed γ u :=
  Real.rpow_nonneg hu _

/-- Exact identity $c(u) = \sqrt{-p'(u)}$ for $\gamma > 1$ and $u > 0$. -/
theorem lagrangianSoundSpeed_eq_sqrt_neg_deriv_pressure {γ u : ℝ} (hγ : 1 < γ) (hu : 0 < u) :
    lagrangianSoundSpeed γ u = Real.sqrt (-deriv (lagrangianPressure γ) u) := by
  rw [deriv_lagrangianPressure (by positivity) hu, neg_neg, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hu.le, lagrangianSoundSpeed_def]
  congr 1; ring

/-- Derivative of `lagrangianSoundSpeed γ` at $u > 0$:
$c'(u) = -\frac{\gamma + 1}{2} u^{-(\gamma + 3)/2}$. -/
theorem hasDerivAt_lagrangianSoundSpeed {γ u : ℝ} (hu : 0 < u) :
    HasDerivAt (lagrangianSoundSpeed γ) (-(γ + 1) / 2 * u ^ (-(γ + 3) / 2)) u := by
  refine (Real.hasDerivAt_rpow_const (p := -(γ + 1) / 2) (Or.inl hu.ne')).congr_deriv ?_
  congr 2; ring

/-- Pointwise `deriv` formula for `lagrangianSoundSpeed γ` at $u > 0$. -/
theorem deriv_lagrangianSoundSpeed {γ u : ℝ} (hu : 0 < u) :
    deriv (lagrangianSoundSpeed γ) u = -(γ + 1) / 2 * u ^ (-(γ + 3) / 2) :=
  (hasDerivAt_lagrangianSoundSpeed hu).deriv

/-- For $\gamma > 1$, `lagrangianSoundSpeed γ` is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_lagrangianSoundSpeed {γ : ℝ} (hγ : 1 < γ) :
    StrictAntiOn (lagrangianSoundSpeed γ) (Ioi 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  exact Real.rpow_lt_rpow_of_neg hu₁ hlt (by linarith)

/-- Smoothness (`ContDiffOn ℝ ∞`) of `lagrangianSoundSpeed γ` on $(0, \infty)$. -/
theorem contDiffOn_lagrangianSoundSpeed (γ : ℝ) :
    ContDiffOn ℝ ∞ (lagrangianSoundSpeed γ) (Ioi 0) :=
  contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx

/-- Auxiliary acoustic enthalpy $\eta(u) = \frac{2}{\gamma - 1} u^{-(\gamma - 1)/2}$. -/
def lagrangianEnthalpyAux (γ u : ℝ) : ℝ := (2 / (γ - 1)) * u ^ (-(γ - 1) / 2)

/-- Defining equation for `lagrangianEnthalpyAux`. -/
theorem lagrangianEnthalpyAux_def (γ u : ℝ) :
    lagrangianEnthalpyAux γ u = (2 / (γ - 1)) * u ^ (-(γ - 1) / 2) := by rfl

@[simp, grind =]
theorem lagrangianEnthalpyAux_one (γ : ℝ) : lagrangianEnthalpyAux γ 1 = 2 / (γ - 1) := by
  simp [lagrangianEnthalpyAux_def]

/-- For $\gamma > 1$ and $u > 0$, `lagrangianEnthalpyAux γ u` is strictly positive. -/
theorem lagrangianEnthalpyAux_pos {γ u : ℝ} (hγ : 1 < γ) (hu : 0 < u) :
    0 < lagrangianEnthalpyAux γ u :=
  mul_pos (div_pos two_pos (sub_pos.mpr hγ)) (Real.rpow_pos_of_pos hu _)

/-- Derivative of `lagrangianEnthalpyAux γ` at $u > 0$ for $\gamma > 1$:
$\eta'(u) = -c(u)$. -/
theorem hasDerivAt_lagrangianEnthalpyAux {γ u : ℝ} (hγ : 1 < γ) (hu : 0 < u) :
    HasDerivAt (lagrangianEnthalpyAux γ) (-lagrangianSoundSpeed γ u) u := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have h := (Real.hasDerivAt_rpow_const (p := -(γ - 1) / 2) (Or.inl hu.ne')).const_mul (2 / (γ - 1))
  refine h.congr_deriv ?_
  rw [lagrangianSoundSpeed_def, show -(γ - 1) / 2 - 1 = -(γ + 1) / 2 by ring]
  field_simp [hγ1]

/-- Pointwise `deriv` formula for `lagrangianEnthalpyAux γ` at $u > 0$ for $\gamma > 1$. -/
theorem deriv_lagrangianEnthalpyAux {γ u : ℝ} (hγ : 1 < γ) (hu : 0 < u) :
    deriv (lagrangianEnthalpyAux γ) u = -lagrangianSoundSpeed γ u :=
  (hasDerivAt_lagrangianEnthalpyAux hγ hu).deriv

/-- Smoothness (`ContDiffOn ℝ ∞`) of `lagrangianEnthalpyAux γ` on $(0, \infty)$. -/
theorem contDiffOn_lagrangianEnthalpyAux (γ : ℝ) :
    ContDiffOn ℝ ∞ (lagrangianEnthalpyAux γ) (Ioi 0) :=
  contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx)

/-- For $\gamma > 1$ and $u > 0$, `lagrangianSoundSpeed γ` is integrable on $(u, \infty)$. -/
theorem integrableOn_Ioi_lagrangianSoundSpeed {γ u : ℝ} (hγ : 1 < γ) (hu : 0 < u) :
    IntegrableOn (lagrangianSoundSpeed γ) (Ioi u) :=
  integrableOn_Ioi_rpow_of_lt (by linarith) hu

/-- Improper integral representation $\int_u^\infty c(\xi)\,\mathrm{d}\xi = \eta(u)$ for
$\gamma > 1$ and $u > 0$. -/
theorem integral_Ioi_lagrangianSoundSpeed {γ u : ℝ} (hγ : 1 < γ) (hu : 0 < u) :
    (∫ ξ in Ioi u, lagrangianSoundSpeed γ ξ) = lagrangianEnthalpyAux γ u := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  change (∫ ξ in Ioi u, ξ ^ (-(γ + 1) / 2)) = lagrangianEnthalpyAux γ u
  rw [integral_Ioi_rpow_of_lt (by linarith) hu, lagrangianEnthalpyAux_def,
    show -(γ + 1) / 2 + 1 = -(γ - 1) / 2 by ring]
  field_simp [hγ1]

end Thermodynamics

/-! ### 2. Riemann Invariants and Coordinate Diffeomorphism -/

section RiemannInvariants

/-- Backward Riemann invariant $r(u, v) = v - \eta(u) + \frac{2}{\gamma - 1}$, normalized so that
$r(1, 0) = 0$. -/
def riemannR (γ u v : ℝ) : ℝ := v - lagrangianEnthalpyAux γ u + 2 / (γ - 1)

/-- Forward Riemann invariant $s(u, v) = v + \eta(u) - \frac{2}{\gamma - 1}$, normalized so that
$s(1, 0) = 0$. -/
def riemannS (γ u v : ℝ) : ℝ := v + lagrangianEnthalpyAux γ u - 2 / (γ - 1)

/-- Defining equation for `riemannR`. -/
theorem riemannR_def (γ u v : ℝ) :
    riemannR γ u v = v - lagrangianEnthalpyAux γ u + 2 / (γ - 1) := by rfl

/-- Defining equation for `riemannS`. -/
theorem riemannS_def (γ u v : ℝ) :
    riemannS γ u v = v + lagrangianEnthalpyAux γ u - 2 / (γ - 1) := by rfl

@[simp, grind =]
theorem riemannR_one_zero (γ : ℝ) : riemannR γ 1 0 = 0 := by
  simp [riemannR_def]

@[simp, grind =]
theorem riemannS_one_zero (γ : ℝ) : riemannS γ 1 0 = 0 := by
  simp [riemannS_def]

/-- Evaluation of `riemannR` at background specific volume $u = 1$. -/
theorem riemannR_one (γ v : ℝ) : riemannR γ 1 v = v := by
  rw [riemannR_def, lagrangianEnthalpyAux_one]; ring

/-- Evaluation of `riemannS` at background specific volume $u = 1$. -/
theorem riemannS_one (γ v : ℝ) : riemannS γ 1 v = v := by
  rw [riemannS_def, lagrangianEnthalpyAux_one]; ring

/-- Sum of Riemann invariants recovers twice the fluid velocity: $r + s = 2v$. -/
theorem riemannR_add_riemannS (γ u v : ℝ) : riemannR γ u v + riemannS γ u v = 2 * v := by
  rw [riemannR_def, riemannS_def]; ring

/-- Difference of Riemann invariants recovers twice the shifted enthalpy:
$s - r = 2\eta(u) - \frac{4}{\gamma - 1}$. -/
theorem riemannS_sub_riemannR (γ u v : ℝ) :
    riemannS γ u v - riemannR γ u v = 2 * lagrangianEnthalpyAux γ u - 4 / (γ - 1) := by
  rw [riemannR_def, riemannS_def]; ring

/-- Admissible Riemann-invariant domain
$\{(r, s) \in \mathbb{R}^2 : 1 + \frac{\gamma - 1}{4}(s - r) > 0\}$ corresponding to non-vacuum
states $u > 0$. -/
def riemannAdmissibleSet (γ : ℝ) : Set (Fin 2 → ℝ) :=
  {w | 0 < 1 + (γ - 1) / 4 * (w 1 - w 0)}

/-- Defining equation for `riemannAdmissibleSet`. -/
theorem riemannAdmissibleSet_def (γ : ℝ) :
    riemannAdmissibleSet γ = {w : Fin 2 → ℝ | 0 < 1 + (γ - 1) / 4 * (w 1 - w 0)} := by rfl

@[simp, grind =]
theorem mem_riemannAdmissibleSet_iff {γ : ℝ} {w : Fin 2 → ℝ} :
    w ∈ riemannAdmissibleSet γ ↔ 0 < 1 + (γ - 1) / 4 * (w 1 - w 0) := by rfl

/-- `riemannAdmissibleSet γ` is an open subset of `Fin 2 → ℝ`. -/
theorem isOpen_riemannAdmissibleSet (γ : ℝ) : IsOpen (riemannAdmissibleSet γ) :=
  isOpen_lt continuous_const
    (continuous_const.add (continuous_const.mul ((continuous_apply 1).sub (continuous_apply 0))))

/-- Reconstruction of specific volume $u$ from Riemann invariants $(r, s)$:
$u(r, s) = \bigl(1 + \frac{\gamma - 1}{4}(s - r)\bigr)^{-2/(\gamma - 1)}$. -/
def specificVolumeOfRiemann (γ r s : ℝ) : ℝ :=
  (1 + (γ - 1) / 4 * (s - r)) ^ (-2 / (γ - 1))

/-- Reconstruction of fluid velocity $v$ from Riemann invariants $(r, s)$:
$v(r, s) = (r + s) / 2$. -/
def velocityOfRiemann (r s : ℝ) : ℝ := (r + s) / 2

/-- Defining equation for `specificVolumeOfRiemann`. -/
theorem specificVolumeOfRiemann_def (γ r s : ℝ) :
    specificVolumeOfRiemann γ r s = (1 + (γ - 1) / 4 * (s - r)) ^ (-2 / (γ - 1)) := by rfl

/-- Defining equation for `velocityOfRiemann`. -/
theorem velocityOfRiemann_def (r s : ℝ) : velocityOfRiemann r s = (r + s) / 2 := by rfl

@[simp, grind =]
theorem specificVolumeOfRiemann_zero_zero (γ : ℝ) : specificVolumeOfRiemann γ 0 0 = 1 := by
  simp [specificVolumeOfRiemann_def]

@[simp, grind =]
theorem velocityOfRiemann_zero_zero : velocityOfRiemann 0 0 = 0 := by
  simp [velocityOfRiemann_def]

/-- Forward coordinate map $(u, v) \mapsto (r(u, v), s(u, v))$ into `Fin 2 → ℝ`. -/
def riemannMap (γ : ℝ) (p : ℝ × ℝ) : Fin 2 → ℝ := ![riemannR γ p.1 p.2, riemannS γ p.1 p.2]

/-- Inverse coordinate map $(r, s) \mapsto (u(r, s), v(r, s))$ into `ℝ × ℝ`. -/
def ofRiemannMap (γ : ℝ) (w : Fin 2 → ℝ) : ℝ × ℝ :=
  (specificVolumeOfRiemann γ (w 0) (w 1), velocityOfRiemann (w 0) (w 1))

/-- Defining equation for `riemannMap`. -/
theorem riemannMap_def (γ : ℝ) (p : ℝ × ℝ) :
    riemannMap γ p = ![riemannR γ p.1 p.2, riemannS γ p.1 p.2] := by rfl

/-- Defining equation for `ofRiemannMap`. -/
theorem ofRiemannMap_def (γ : ℝ) (w : Fin 2 → ℝ) :
    ofRiemannMap γ w =
      (specificVolumeOfRiemann γ (w 0) (w 1), velocityOfRiemann (w 0) (w 1)) := by rfl

@[simp, grind =]
theorem riemannMap_zero_apply (γ : ℝ) (p : ℝ × ℝ) : riemannMap γ p 0 = riemannR γ p.1 p.2 := by rfl

@[simp, grind =]
theorem riemannMap_one_apply (γ : ℝ) (p : ℝ × ℝ) : riemannMap γ p 1 = riemannS γ p.1 p.2 := by rfl

@[simp, grind =]
theorem ofRiemannMap_fst (γ : ℝ) (w : Fin 2 → ℝ) :
    (ofRiemannMap γ w).1 = specificVolumeOfRiemann γ (w 0) (w 1) := by rfl

@[simp, grind =]
theorem ofRiemannMap_snd (γ : ℝ) (w : Fin 2 → ℝ) :
    (ofRiemannMap γ w).2 = velocityOfRiemann (w 0) (w 1) := by rfl

private lemma one_add_quarter_riemannS_sub_riemannR {γ u : ℝ} (hγ : γ ≠ 1) (v : ℝ) :
    1 + (γ - 1) / 4 * (riemannS γ u v - riemannR γ u v) = u ^ (-(γ - 1) / 2) := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [riemannS_sub_riemannR, lagrangianEnthalpyAux_def]
  field_simp [hγ1]; ring

/-- Every physical state $(u, v)$ with $\gamma > 1$ and $u > 0$ maps into
`riemannAdmissibleSet γ`. -/
theorem mem_riemannAdmissibleSet_riemann {γ u : ℝ} (hγ : 1 < γ) (hu : 0 < u) (v : ℝ) :
    ![riemannR γ u v, riemannS γ u v] ∈ riemannAdmissibleSet γ := by
  rw [mem_riemannAdmissibleSet_iff]
  change 0 < 1 + (γ - 1) / 4 * (riemannS γ u v - riemannR γ u v)
  rw [one_add_quarter_riemannS_sub_riemannR hγ.ne']
  exact Real.rpow_pos_of_pos hu _

/-- Every physical pair $p \in \mathbb{R} \times \mathbb{R}$ with $\gamma > 1$ and $p_1 > 0$ maps
into `riemannAdmissibleSet γ` under `riemannMap γ`. -/
theorem mem_riemannAdmissibleSet_riemannMap {γ : ℝ} (hγ : 1 < γ) {p : ℝ × ℝ} (hp : 0 < p.1) :
    riemannMap γ p ∈ riemannAdmissibleSet γ :=
  mem_riemannAdmissibleSet_riemann hγ hp p.2

/-- For any $w \in \mathrm{riemannAdmissibleSet}\,\gamma$, the reconstructed specific volume is
strictly positive. -/
theorem specificVolumeOfRiemann_pos {γ : ℝ} {w : Fin 2 → ℝ} (hw : w ∈ riemannAdmissibleSet γ) :
    0 < specificVolumeOfRiemann γ (w 0) (w 1) :=
  Real.rpow_pos_of_pos hw _

@[simp, grind =]
theorem specificVolumeOfRiemann_riemann {γ u : ℝ} (hγ : 1 < γ) (hu : 0 < u) (v : ℝ) :
    specificVolumeOfRiemann γ (riemannR γ u v) (riemannS γ u v) = u := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  rw [specificVolumeOfRiemann_def, one_add_quarter_riemannS_sub_riemannR hγ.ne',
    ← Real.rpow_mul hu.le, show -(γ - 1) / 2 * (-2 / (γ - 1)) = 1 by field_simp [hγ1],
    Real.rpow_one]

@[simp, grind =]
theorem velocityOfRiemann_riemann (γ u v : ℝ) :
    velocityOfRiemann (riemannR γ u v) (riemannS γ u v) = v := by
  rw [velocityOfRiemann_def, riemannR_add_riemannS]; ring

private lemma lagrangianEnthalpyAux_specificVolumeOfRiemann {γ r s : ℝ} (hγ : 1 < γ)
    (hsr : 0 < 1 + (γ - 1) / 4 * (s - r)) :
    lagrangianEnthalpyAux γ (specificVolumeOfRiemann γ r s) =
      2 / (γ - 1) + (s - r) / 2 := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  rw [lagrangianEnthalpyAux_def, specificVolumeOfRiemann_def, ← Real.rpow_mul hsr.le,
    show -2 / (γ - 1) * (-(γ - 1) / 2) = 1 by field_simp [hγ1], Real.rpow_one]
  field_simp [hγ1]; ring

@[simp, grind =]
theorem riemannR_ofRiemann {γ r s : ℝ} (hγ : 1 < γ) (hsr : 0 < 1 + (γ - 1) / 4 * (s - r)) :
    riemannR γ (specificVolumeOfRiemann γ r s) (velocityOfRiemann r s) = r := by
  rw [riemannR_def, velocityOfRiemann_def, lagrangianEnthalpyAux_specificVolumeOfRiemann hγ hsr]
  ring

@[simp, grind =]
theorem riemannS_ofRiemann {γ r s : ℝ} (hγ : 1 < γ) (hsr : 0 < 1 + (γ - 1) / 4 * (s - r)) :
    riemannS γ (specificVolumeOfRiemann γ r s) (velocityOfRiemann r s) = s := by
  rw [riemannS_def, velocityOfRiemann_def, lagrangianEnthalpyAux_specificVolumeOfRiemann hγ hsr]
  ring

@[simp, grind =]
theorem ofRiemannMap_riemannMap {γ : ℝ} (hγ : 1 < γ) {p : ℝ × ℝ} (hp : 0 < p.1) :
    ofRiemannMap γ (riemannMap γ p) = p :=
  Prod.ext (specificVolumeOfRiemann_riemann hγ hp p.2) (velocityOfRiemann_riemann γ p.1 p.2)

@[simp, grind =]
theorem riemannMap_ofRiemannMap {γ : ℝ} (hγ : 1 < γ) {w : Fin 2 → ℝ}
    (hw : w ∈ riemannAdmissibleSet γ) : riemannMap γ (ofRiemannMap γ w) = w := by
  ext i
  fin_cases i
  · exact riemannR_ofRiemann hγ hw
  · exact riemannS_ofRiemann hγ hw

/-- Smoothness (`ContDiffOn ℝ ∞`) of the forward Riemann-invariant map on $\{p \in \mathbb{R}^2 :
p_1 > 0\}$. -/
theorem contDiffOn_riemannMap (γ : ℝ) :
    ContDiffOn ℝ ∞ (riemannMap γ) {p : ℝ × ℝ | 0 < p.1} := by
  rw [contDiffOn_pi]
  have hη : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ lagrangianEnthalpyAux γ p.1)
      {p : ℝ × ℝ | 0 < p.1} :=
    (contDiffOn_lagrangianEnthalpyAux γ).comp contDiffOn_fst fun _ hp ↦ hp
  intro i
  fin_cases i
  · exact (contDiffOn_snd.sub hη).add contDiffOn_const
  · exact (contDiffOn_snd.add hη).sub contDiffOn_const

/-- Smoothness (`ContDiffOn ℝ ∞`) of the inverse reconstruction map on `riemannAdmissibleSet γ`. -/
theorem contDiffOn_ofRiemannMap (γ : ℝ) :
    ContDiffOn ℝ ∞ (ofRiemannMap γ) (riemannAdmissibleSet γ) := by
  have hw0 : ContDiffOn ℝ ∞ (fun w : Fin 2 → ℝ ↦ w 0) (riemannAdmissibleSet γ) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiffOn
  have hw1 : ContDiffOn ℝ ∞ (fun w : Fin 2 → ℝ ↦ w 1) (riemannAdmissibleSet γ) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiffOn
  have hz : ContDiffOn ℝ ∞ (fun w : Fin 2 → ℝ ↦ 1 + (γ - 1) / 4 * (w 1 - w 0))
      (riemannAdmissibleSet γ) :=
    contDiffOn_const.add (contDiffOn_const.mul (hw1.sub hw0))
  exact (hz.rpow_const_of_ne fun _ hw ↦ ne_of_gt hw).prodMk ((hw0.add hw1).div_const 2)

/-- Forward compact-enclosure correspondence: for $\gamma > 1$ and $0 < \delta \le M$, the physical
compact box $[\delta, M] \times [-M, M]$ maps into a nonempty compact subset of
`riemannAdmissibleSet γ`. -/
theorem exists_compact_riemannAdmissibleSet_mapsTo {γ δ M : ℝ} (hγ : 1 < γ) (hδ : 0 < δ)
    (hδM : δ ≤ M) :
    ∃ K : Set (Fin 2 → ℝ), IsCompact K ∧ K.Nonempty ∧ K ⊆ riemannAdmissibleSet γ ∧
      MapsTo (riemannMap γ) {p : ℝ × ℝ | p.1 ∈ Icc δ M ∧ |p.2| ≤ M} K := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc δ M ∧ |p.2| ≤ M}
  have hS_eq : S = Icc δ M ×ˢ Icc (-M) M := by
    ext p; simp only [S, mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
  have hS_comp : IsCompact S := hS_eq ▸ isCompact_Icc.prod isCompact_Icc
  have hS_ne : S.Nonempty := ⟨(δ, 0), ⟨le_rfl, hδM⟩, by rw [abs_zero]; exact hδ.le.trans hδM⟩
  have hS_pos : S ⊆ {p : ℝ × ℝ | 0 < p.1} := fun p hp ↦ hδ.trans_le hp.1.1
  refine ⟨riemannMap γ '' S,
    hS_comp.image_of_continuousOn ((contDiffOn_riemannMap γ).continuousOn.mono hS_pos),
    hS_ne.image _, ?_, mapsTo_image _ _⟩
  rintro _ ⟨p, hp, rfl⟩
  exact mem_riemannAdmissibleSet_riemann hγ (hS_pos hp) p.2

/-- Inverse compact-enclosure correspondence: any compact
$K \subseteq \mathrm{riemannAdmissibleSet}\,\gamma$ maps under `ofRiemannMap γ` into
$[\delta, M] \times [-M, M]$ for some $0 < \delta \le M$. -/
theorem exists_Icc_abs_mapsTo_of_isCompact_riemannAdmissibleSet {γ : ℝ}
    {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) (hK_adm : K ⊆ riemannAdmissibleSet γ) :
    ∃ δ M : ℝ, 0 < δ ∧ δ ≤ M ∧
      MapsTo (ofRiemannMap γ) K {p : ℝ × ℝ | p.1 ∈ Icc δ M ∧ |p.2| ≤ M} := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, 1, one_pos, le_rfl, mapsTo_empty _ _⟩
  have hcont : ContinuousOn (ofRiemannMap γ) K :=
    (contDiffOn_ofRiemannMap γ).continuousOn.mono hK_adm
  obtain ⟨w₀, hw₀K, hw₀min⟩ := hK.exists_isMinOn hKne (continuous_fst.comp_continuousOn hcont)
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn (continuous_fst.comp_continuousOn hcont)
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn (continuous_snd.comp_continuousOn hcont)
  let δ : ℝ := specificVolumeOfRiemann γ (w₀ 0) (w₀ 1)
  let M : ℝ := max δ (max M₁ M₂)
  refine ⟨δ, M, specificVolumeOfRiemann_pos (hK_adm hw₀K), le_max_left _ _, fun w hw ↦ ?_⟩
  have hlo : δ ≤ specificVolumeOfRiemann γ (w 0) (w 1) := hw₀min hw
  have hhi₁ : specificVolumeOfRiemann γ (w 0) (w 1) ≤ M₁ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₁ w hw)
  have hhi₂ : |velocityOfRiemann (w 0) (w 1)| ≤ M₂ := by
    simpa [Real.norm_eq_abs] using hM₂ w hw
  exact ⟨⟨hlo, hhi₁.trans ((le_max_left M₁ M₂).trans (le_max_right _ _))⟩,
    hhi₂.trans ((le_max_right M₁ M₂).trans (le_max_right _ _))⟩

/-! ### 3. Quantitative Small-`(r, s)` Bootstrap Bounds -/

/-- Explicit smallness threshold $\delta_{rs}(\gamma) = \frac{4}{\gamma - 1}
\bigl(1 - 2^{-(\gamma - 1)/(\gamma + 1)}\bigr) > 0$ ensuring admissibility, $u \in [1/2, 2]$, and
$c(1)/2 \le c(u) \le 2 c(1)$ whenever $|r| + |s| \le \delta_{rs}(\gamma)$. -/
def smallRiemannDelta (γ : ℝ) : ℝ :=
  4 / (γ - 1) * (1 - (2 : ℝ) ^ (-(γ - 1) / (γ + 1)))

/-- Explicit Lipschitz constant $C_u(\gamma) = 2^{(\gamma - 1)/2} > 0$ controlling
$|u(r, s) - 1| \le C_u(\gamma)(|r| + |s|)$ whenever $|r| + |s| \le \delta_{rs}(\gamma)$. -/
def smallRiemannLipConst (γ : ℝ) : ℝ := (2 : ℝ) ^ ((γ - 1) / 2)

/-- Defining equation for `smallRiemannDelta`. -/
theorem smallRiemannDelta_def (γ : ℝ) :
    smallRiemannDelta γ = 4 / (γ - 1) * (1 - (2 : ℝ) ^ (-(γ - 1) / (γ + 1))) := by rfl

/-- Defining equation for `smallRiemannLipConst`. -/
theorem smallRiemannLipConst_def (γ : ℝ) :
    smallRiemannLipConst γ = (2 : ℝ) ^ ((γ - 1) / 2) := by rfl

/-- Positivity of `smallRiemannDelta γ` for $\gamma > 1$. -/
theorem smallRiemannDelta_pos {γ : ℝ} (hγ : 1 < γ) : 0 < smallRiemannDelta γ := by
  have hexp : -(γ - 1) / (γ + 1) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hpow : (2 : ℝ) ^ (-(γ - 1) / (γ + 1)) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
  exact mul_pos (div_pos (by norm_num) (sub_pos.mpr hγ)) (sub_pos.mpr hpow)

/-- Positivity of `smallRiemannLipConst γ`. -/
theorem smallRiemannLipConst_pos (γ : ℝ) : 0 < smallRiemannLipConst γ :=
  Real.rpow_pos_of_pos two_pos _

private lemma riemannFactor_mem_Icc_of_small {γ r s : ℝ} (hγ : 1 < γ)
    (hrs : |r| + |s| ≤ smallRiemannDelta γ) :
    1 + (γ - 1) / 4 * (s - r) ∈
      Icc ((2 : ℝ) ^ (-(γ - 1) / (γ + 1))) ((2 : ℝ) ^ ((γ - 1) / (γ + 1))) := by
  set α : ℝ := (γ - 1) / (γ + 1)
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hdiff : |(γ - 1) / 4 * (s - r)| ≤ 1 - (2 : ℝ) ^ (-α) := by
    rw [abs_mul, abs_of_pos (div_pos hγ1 (by norm_num))]
    have hsr : |s - r| ≤ |r| + |s| := (abs_sub s r).trans (by linarith [abs_neg r])
    calc (γ - 1) / 4 * |s - r|
      _ ≤ (γ - 1) / 4 * (|r| + |s|) := by gcongr
      _ ≤ (γ - 1) / 4 * smallRiemannDelta γ := by gcongr
      _ = 1 - (2 : ℝ) ^ (-α) := by
          rw [smallRiemannDelta_def, show -(γ - 1) / (γ + 1) = -α by ring]
          field_simp [hγ1.ne']
  obtain ⟨hlo, hhi⟩ := abs_le.mp hdiff
  have hsum_ge_two : 2 ≤ (2 : ℝ) ^ α + (2 : ℝ) ^ (-α) := by
    have hsq : 0 ≤ (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ α - 1) ^ 2 := by positivity
    have hid : (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ α - 1) ^ 2 = (2 : ℝ) ^ α + (2 : ℝ) ^ (-α) - 2 := by
      have hmul : (2 : ℝ) ^ (-α) * (2 : ℝ) ^ α = 1 := by
        rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
      have hmul2 : (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ α) ^ 2 = (2 : ℝ) ^ α := by
        rw [sq, ← mul_assoc, hmul, one_mul]
      calc (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ α - 1) ^ 2
        _ = (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ α) ^ 2 - 2 * ((2 : ℝ) ^ (-α) * (2 : ℝ) ^ α) +
              (2 : ℝ) ^ (-α) := by ring
        _ = (2 : ℝ) ^ α + (2 : ℝ) ^ (-α) - 2 := by rw [hmul2, hmul]; ring
    linarith
  rw [mem_Icc, show -(γ - 1) / (γ + 1) = -α by ring]
  exact ⟨by linarith, by linarith⟩

/-- Admissibility of `![r, s]` whenever $\gamma > 1$ and
$|r| + |s| \le \mathrm{smallRiemannDelta}\,\gamma$. -/
theorem mem_riemannAdmissibleSet_of_abs_add_le_smallRiemannDelta {γ r s : ℝ} (hγ : 1 < γ)
    (hrs : |r| + |s| ≤ smallRiemannDelta γ) :
    ![r, s] ∈ riemannAdmissibleSet γ :=
  (Real.rpow_pos_of_pos two_pos _).trans_le (riemannFactor_mem_Icc_of_small hγ hrs).1

/-- Enclosure $u(r, s) \in [1/2, 2]$ whenever $\gamma > 1$ and
$|r| + |s| \le \mathrm{smallRiemannDelta}\,\gamma$. -/
theorem specificVolumeOfRiemann_mem_Icc_of_abs_add_le_smallRiemannDelta {γ r s : ℝ} (hγ : 1 < γ)
    (hrs : |r| + |s| ≤ smallRiemannDelta γ) :
    specificVolumeOfRiemann γ r s ∈ Icc (1 / 2 : ℝ) 2 := by
  have hz := riemannFactor_mem_Icc_of_small hγ hrs
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hα_le : (γ - 1) / (γ + 1) ≤ (γ - 1) / 2 :=
    div_le_div_of_nonneg_left hγ1.le two_pos (by linarith)
  have hneg_le : -(γ - 1) / 2 ≤ -(γ - 1) / (γ + 1) := by
    rw [neg_div, neg_div]; linarith
  have hz_lo : (2 : ℝ) ^ (-(γ - 1) / 2) ≤ 1 + (γ - 1) / 4 * (s - r) :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two hneg_le).trans hz.1
  have hz_hi : 1 + (γ - 1) / 4 * (s - r) ≤ (2 : ℝ) ^ ((γ - 1) / 2) :=
    hz.2.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hα_le)
  have hz_pos : 0 < 1 + (γ - 1) / 4 * (s - r) :=
    (Real.rpow_pos_of_pos two_pos _).trans_le hz_lo
  have hexp_neg : -2 / (γ - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hγ1.le
  rw [specificVolumeOfRiemann_def]
  refine ⟨?_, ?_⟩
  · calc (1 / 2 : ℝ)
      _ = ((2 : ℝ) ^ ((γ - 1) / 2)) ^ (-2 / (γ - 1)) := by
          rw [← Real.rpow_mul two_pos.le, show (γ - 1) / 2 * (-2 / (γ - 1)) = -1 by
            field_simp [hγ1.ne'], Real.rpow_neg_one]; norm_num
      _ ≤ (1 + (γ - 1) / 4 * (s - r)) ^ (-2 / (γ - 1)) :=
          Real.rpow_le_rpow_of_nonpos hz_pos hz_hi hexp_neg
  · calc (1 + (γ - 1) / 4 * (s - r)) ^ (-2 / (γ - 1))
      _ ≤ ((2 : ℝ) ^ (-(γ - 1) / 2)) ^ (-2 / (γ - 1)) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos two_pos _) hz_lo hexp_neg
      _ = 2 := by
          rw [← Real.rpow_mul two_pos.le, show -(γ - 1) / 2 * (-2 / (γ - 1)) = 1 by
            field_simp [hγ1.ne'], Real.rpow_one]

/-- Sound-speed bootstrap bounds $c(1)/2 \le c(u(r, s)) \le 2 c(1)$ whenever $\gamma > 1$ and
$|r| + |s| \le \mathrm{smallRiemannDelta}\,\gamma$. -/
theorem lagrangianSoundSpeed_bounds_of_abs_add_le_smallRiemannDelta {γ r s : ℝ} (hγ : 1 < γ)
    (hrs : |r| + |s| ≤ smallRiemannDelta γ) :
    lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ (specificVolumeOfRiemann γ r s) ∧
      lagrangianSoundSpeed γ (specificVolumeOfRiemann γ r s) ≤ 2 * lagrangianSoundSpeed γ 1 := by
  have hz := riemannFactor_mem_Icc_of_small hγ hrs
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hγp : γ + 1 ≠ 0 := by linarith
  have hz_pos : 0 < 1 + (γ - 1) / 4 * (s - r) :=
    (Real.rpow_pos_of_pos two_pos _).trans_le hz.1
  have hc_eq : lagrangianSoundSpeed γ (specificVolumeOfRiemann γ r s) =
      (1 + (γ - 1) / 4 * (s - r)) ^ ((γ + 1) / (γ - 1)) := by
    rw [lagrangianSoundSpeed_def, specificVolumeOfRiemann_def, ← Real.rpow_mul hz_pos.le]
    congr 1; field_simp [hγ1]
  have hexp_pos : 0 ≤ (γ + 1) / (γ - 1) := div_nonneg (by linarith) (by linarith)
  rw [lagrangianSoundSpeed_one, hc_eq]
  refine ⟨?_, ?_⟩
  · calc (1 : ℝ) / 2
      _ = ((2 : ℝ) ^ (-(γ - 1) / (γ + 1))) ^ ((γ + 1) / (γ - 1)) := by
          rw [← Real.rpow_mul two_pos.le,
            show -(γ - 1) / (γ + 1) * ((γ + 1) / (γ - 1)) = -1 by field_simp [hγ1, hγp],
            Real.rpow_neg_one]; norm_num
      _ ≤ (1 + (γ - 1) / 4 * (s - r)) ^ ((γ + 1) / (γ - 1)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg two_pos.le _) hz.1 hexp_pos
  · calc (1 + (γ - 1) / 4 * (s - r)) ^ ((γ + 1) / (γ - 1))
      _ ≤ ((2 : ℝ) ^ ((γ - 1) / (γ + 1))) ^ ((γ + 1) / (γ - 1)) :=
          Real.rpow_le_rpow hz_pos.le hz.2 hexp_pos
      _ = 2 * 1 := by
          rw [← Real.rpow_mul two_pos.le,
            show (γ - 1) / (γ + 1) * ((γ + 1) / (γ - 1)) = 1 by field_simp [hγ1, hγp],
            Real.rpow_one, mul_one]

/-- Quantitative deviation bound
$|u(r, s) - 1| \le \mathrm{smallRiemannLipConst}\,\gamma \cdot (|r| + |s|)$
whenever $\gamma > 1$ and $|r| + |s| \le \mathrm{smallRiemannDelta}\,\gamma$. -/
theorem abs_specificVolumeOfRiemann_sub_one_le_of_abs_add_le_smallRiemannDelta {γ r s : ℝ}
    (hγ : 1 < γ) (hrs : |r| + |s| ≤ smallRiemannDelta γ) :
    |specificVolumeOfRiemann γ r s - 1| ≤ smallRiemannLipConst γ * (|r| + |s|) := by
  have hz := riemannFactor_mem_Icc_of_small hγ hrs
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  set z₀ : ℝ := (2 : ℝ) ^ (-(γ - 1) / 2)
  have hz₀_pos : 0 < z₀ := Real.rpow_pos_of_pos two_pos _
  have hz₀_le_one : z₀ ≤ 1 := by
    simpa [z₀] using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -(γ - 1) / 2 ≤ 0)
  have hα_le : (γ - 1) / (γ + 1) ≤ (γ - 1) / 2 :=
    div_le_div_of_nonneg_left hγ1.le two_pos (by linarith)
  have hneg_le : -(γ - 1) / 2 ≤ -(γ - 1) / (γ + 1) := by rw [neg_div, neg_div]; linarith
  have hz_mem : 1 + (γ - 1) / 4 * (s - r) ∈ Ici z₀ :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two hneg_le).trans hz.1
  let g : ℝ → ℝ := fun ξ ↦ ξ ^ (-2 / (γ - 1))
  let L : ℝ := 2 / (γ - 1) * (2 : ℝ) ^ ((γ + 1) / 2)
  have hg_lip : ∀ ξ ∈ Ici z₀,
      HasDerivWithinAt g ((-2 / (γ - 1)) * ξ ^ (-2 / (γ - 1) - 1)) (Ici z₀) ξ ∧
        ‖(-2 / (γ - 1)) * ξ ^ (-2 / (γ - 1) - 1)‖ ≤ L := by
    intro ξ hξ
    have hξ_pos : 0 < ξ := hz₀_pos.trans_le hξ
    refine ⟨(Real.hasDerivAt_rpow_const (Or.inl hξ_pos.ne')).hasDerivWithinAt, ?_⟩
    have hexp_eq : -2 / (γ - 1) - 1 = -(γ + 1) / (γ - 1) := by field_simp [hγ1.ne']; ring
    rw [Real.norm_eq_abs, abs_mul,
      show |-2 / (γ - 1)| = 2 / (γ - 1) by
        rw [neg_div, abs_neg, abs_of_pos (div_pos two_pos hγ1)],
      abs_of_pos (Real.rpow_pos_of_pos hξ_pos _), hexp_eq]
    have hrpow_le : ξ ^ (-(γ + 1) / (γ - 1)) ≤ (2 : ℝ) ^ ((γ + 1) / 2) := by
      calc ξ ^ (-(γ + 1) / (γ - 1))
        _ ≤ z₀ ^ (-(γ + 1) / (γ - 1)) :=
            Real.rpow_le_rpow_of_nonpos hz₀_pos hξ
              (div_nonpos_of_nonpos_of_nonneg (by linarith) hγ1.le)
        _ = (2 : ℝ) ^ ((γ + 1) / 2) := by
            rw [← Real.rpow_mul two_pos.le]; congr 1; field_simp [hγ1.ne']
    exact mul_le_mul_of_nonneg_left hrpow_le (div_nonneg two_pos.le hγ1.le)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun ξ hξ ↦ (hg_lip ξ hξ).1) (fun ξ hξ ↦ (hg_lip ξ hξ).2) (convex_Ici z₀)
    hz₀_le_one hz_mem
  have hg1 : g 1 = 1 := by simp [g]
  rw [hg1, Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmvt
  have hsr : |s - r| ≤ |r| + |s| := (abs_sub s r).trans (by linarith [abs_neg r])
  have hL_nonneg : 0 ≤ L := by positivity
  calc |specificVolumeOfRiemann γ r s - 1|
    _ ≤ L * |(γ - 1) / 4 * (s - r)| := by simpa only [specificVolumeOfRiemann_def, g] using hmvt
    _ = L * ((γ - 1) / 4 * |s - r|) := by
        rw [abs_mul, abs_of_pos (div_pos hγ1 (by norm_num))]
    _ ≤ L * ((γ - 1) / 4 * (|r| + |s|)) := by gcongr
    _ = smallRiemannLipConst γ * (|r| + |s|) := by
        have hpow : (2 : ℝ) ^ ((γ + 1) / 2) = 2 * (2 : ℝ) ^ ((γ - 1) / 2) := by
          rw [← Real.rpow_one_add' two_pos.le (by linarith : 1 + (γ - 1) / 2 ≠ 0)]
          congr 1; ring
        dsimp only [L]; rw [smallRiemannLipConst_def, hpow]; field_simp [hγ1.ne']; ring

/-- Combined quantitative small-$(r, s)$ bootstrap package for $\gamma > 1$: explicit constants
$\delta_{rs} > 0$ and $C_u > 0$ depending only on $\gamma$ ensuring admissibility, $u \in [1/2, 2]$,
$c(1)/2 \le c(u) \le 2 c(1)$, and $|u - 1| \le C_u(|r| + |s|)$. -/
theorem exists_small_riemann_bootstrap_bounds {γ : ℝ} (hγ : 1 < γ) :
    ∃ δ_rs > 0, ∃ C_u > 0, ∀ r s : ℝ, |r| + |s| ≤ δ_rs →
      ![r, s] ∈ riemannAdmissibleSet γ ∧
      specificVolumeOfRiemann γ r s ∈ Icc (1 / 2 : ℝ) 2 ∧
      lagrangianSoundSpeed γ 1 / 2 ≤
        lagrangianSoundSpeed γ (specificVolumeOfRiemann γ r s) ∧
      lagrangianSoundSpeed γ (specificVolumeOfRiemann γ r s) ≤
        2 * lagrangianSoundSpeed γ 1 ∧
      |specificVolumeOfRiemann γ r s - 1| ≤ C_u * (|r| + |s|) :=
  ⟨smallRiemannDelta γ, smallRiemannDelta_pos hγ,
    smallRiemannLipConst γ, smallRiemannLipConst_pos γ, fun _ _ hrs ↦
      ⟨mem_riemannAdmissibleSet_of_abs_add_le_smallRiemannDelta hγ hrs,
        specificVolumeOfRiemann_mem_Icc_of_abs_add_le_smallRiemannDelta hγ hrs,
        (lagrangianSoundSpeed_bounds_of_abs_add_le_smallRiemannDelta hγ hrs).1,
        (lagrangianSoundSpeed_bounds_of_abs_add_le_smallRiemannDelta hγ hrs).2,
        abs_specificVolumeOfRiemann_sub_one_le_of_abs_add_le_smallRiemannDelta hγ hrs⟩⟩

/-! ### 4. Characteristic Antiderivative $\theta_\gamma$ -/

/-- Auxiliary antiderivative $\theta_\gamma(u)$ of $\sqrt{c(u)} = u^{-(\gamma + 1)/4}$, normalized
by $\theta_\gamma(1) = 0$ across both $\gamma = 3$ and $\gamma \ne 3$. -/
def thetaAux (γ u : ℝ) : ℝ :=
  if γ = 3 then Real.log u else (4 / (3 - γ)) * u ^ ((3 - γ) / 4) - 4 / (3 - γ)

/-- Defining equation for `thetaAux`. -/
theorem thetaAux_def (γ u : ℝ) :
    thetaAux γ u =
      if γ = 3 then Real.log u else (4 / (3 - γ)) * u ^ ((3 - γ) / 4) - 4 / (3 - γ) := by rfl

@[simp, grind =]
theorem thetaAux_one (γ : ℝ) : thetaAux γ 1 = 0 := by
  rw [thetaAux_def]; split_ifs <;> simp

/-- Specialization of `thetaAux` at the critical adiabatic index $\gamma = 3$. -/
theorem thetaAux_three (u : ℝ) : thetaAux 3 u = Real.log u := by
  simp [thetaAux_def]

/-- Specialization of `thetaAux` for $\gamma \ne 3$. -/
theorem thetaAux_of_ne_three {γ : ℝ} (hγ : γ ≠ 3) (u : ℝ) :
    thetaAux γ u = (4 / (3 - γ)) * u ^ ((3 - γ) / 4) - 4 / (3 - γ) := by
  simp [thetaAux_def, hγ]

/-- Square root of `lagrangianSoundSpeed γ u` equals $u^{-(\gamma + 1)/4}$ for all $\gamma$ and
$u > 0$. -/
theorem sqrt_lagrangianSoundSpeed {γ u : ℝ} (hu : 0 < u) :
    Real.sqrt (lagrangianSoundSpeed γ u) = u ^ (-(γ + 1) / 4) := by
  rw [lagrangianSoundSpeed_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le]
  congr 1; ring

/-- Unified derivative formula $\theta_\gamma'(u) = \sqrt{c(u)} = u^{-(\gamma + 1)/4}$ valid for
every $\gamma \in \mathbb{R}$ and $u > 0$ (covering both $\gamma = 3$ and $\gamma \ne 3$). -/
theorem hasDerivAt_thetaAux {γ u : ℝ} (hu : 0 < u) :
    HasDerivAt (thetaAux γ) (Real.sqrt (lagrangianSoundSpeed γ u)) u := by
  rw [sqrt_lagrangianSoundSpeed hu]
  by_cases hγ : γ = 3
  · subst hγ
    rw [funext thetaAux_three, show -((3 : ℝ) + 1) / 4 = -1 by norm_num, Real.rpow_neg_one]
    exact Real.hasDerivAt_log hu.ne'
  · have h3γ : 3 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
    rw [funext (thetaAux_of_ne_three hγ)]
    have hd := ((Real.hasDerivAt_rpow_const (p := (3 - γ) / 4) (Or.inl hu.ne')).const_mul
      (4 / (3 - γ))).sub_const (4 / (3 - γ))
    refine hd.congr_deriv ?_
    rw [show (3 - γ) / 4 - 1 = -(γ + 1) / 4 by ring]
    field_simp [h3γ]

/-- Smoothness (`ContDiffOn ℝ ∞`) of `thetaAux γ` on $(0, \infty)$ for all
$\gamma \in \mathbb{R}$. -/
theorem contDiffOn_thetaAux (γ : ℝ) : ContDiffOn ℝ ∞ (thetaAux γ) (Ioi 0) := by
  by_cases hγ : γ = 3
  · subst hγ
    rw [funext thetaAux_three]
    exact Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx
  · rw [funext (thetaAux_of_ne_three hγ)]
    exact (contDiffOn_const.mul
      (contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx)).sub contDiffOn_const

/-- Quantitative Lipschitz bound $|\theta_\gamma(u)| \le C |u - 1|$ on compact intervals
$[\delta, M]$ with $0 < \delta \le 1 \le M$. -/
theorem abs_thetaAux_le_mul_abs_sub_one_on_Icc {γ δ M u : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h1M : 1 ≤ M) (hu : u ∈ Icc δ M) :
    |thetaAux γ u| ≤ max (δ ^ (-(γ + 1) / 4)) (M ^ (-(γ + 1) / 4)) * |u - 1| := by
  let C : ℝ := max (δ ^ (-(γ + 1) / 4)) (M ^ (-(γ + 1) / 4))
  have hderiv : ∀ ξ ∈ Icc δ M,
      HasDerivWithinAt (thetaAux γ) (Real.sqrt (lagrangianSoundSpeed γ ξ)) (Icc δ M) ξ ∧
        ‖Real.sqrt (lagrangianSoundSpeed γ ξ)‖ ≤ C := by
    intro ξ hξ
    have hξ_pos : 0 < ξ := hδ.trans_le hξ.1
    refine ⟨(hasDerivAt_thetaAux hξ_pos).hasDerivWithinAt, ?_⟩
    rw [sqrt_lagrangianSoundSpeed hξ_pos, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hξ_pos _)]
    rcases le_or_gt 0 (-(γ + 1) / 4) with hexp | hexp
    · exact (Real.rpow_le_rpow hξ_pos.le hξ.2 hexp).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hδ hξ.1 hexp.le).trans (le_max_left _ _)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun ξ hξ ↦ (hderiv ξ hξ).1) (fun ξ hξ ↦ (hderiv ξ hξ).2) (convex_Icc δ M) ⟨hδ1, h1M⟩ hu
  simpa only [thetaAux_one, sub_zero, Real.norm_eq_abs] using hmvt

/-- Existence form of the Lipschitz bound $|\theta_\gamma(u)| \le C |u - 1|$ on $[\delta, M]$ for
$0 < \delta \le 1 \le M$. -/
theorem exists_abs_thetaAux_le_on_Icc (γ : ℝ) {δ M : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h1M : 1 ≤ M) :
    ∃ C > 0, ∀ u ∈ Icc δ M, |thetaAux γ u| ≤ C * |u - 1| :=
  ⟨max (δ ^ (-(γ + 1) / 4)) (M ^ (-(γ + 1) / 4)),
    (Real.rpow_pos_of_pos hδ _).trans_le (le_max_left _ _),
    fun _ hu ↦ abs_thetaAux_le_mul_abs_sub_one_on_Icc hδ hδ1 h1M hu⟩

end RiemannInvariants

end Papers.arxiv_2212_11072
