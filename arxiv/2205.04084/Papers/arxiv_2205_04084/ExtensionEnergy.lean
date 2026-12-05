module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debajyoti Choudhuri, "A quick sneak-peek at the $s$-fractional Laplacian operator",
arXiv:2205.04084, https://arxiv.org/abs/2205.04084. Original paper copyright (c) 2022 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2205_04084.Definition

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Half-Space Extension Energy, Interior Harmonicity, and Boundary Neumann Law

Formalization of the variational energy framework in Section 2.1
(`\label{tot_energy}`–`\label{boiled_down_prob}`, lines 104–139) of Debajyoti Choudhuri,
*A quick sneak-peek at the $s$-fractional Laplacian operator* (`arXiv:2205.04084`), including
coordinate partial derivatives, the Dirichlet and total half-plane energy functionals, Gateaux
differentiability, interior harmonicity `ΔV = 0` on `ℝ × (0, ∞)`, Green's boundary identity,
the repaired Neumann boundary law `∂_y V(x, 0) = +W'(V(x, 0))`, and an explicit witness showing
that test functions vanishing along `y = 0` cannot detect the boundary condition.

## Main declarations

* `Papers.arxiv_2205_04084.partialX`, `Papers.arxiv_2205_04084.partialY`,
  `Papers.arxiv_2205_04084.halfPlaneDirichletEnergy`,
  `Papers.arxiv_2205_04084.halfPlaneTotalEnergy`,
  `Papers.arxiv_2205_04084.halfPlaneEnergyDeriv`,
  `Papers.arxiv_2205_04084.hasDerivAt_halfPlaneTotalEnergy`: coordinate partial derivatives,
  half-space
  Dirichlet and total energy functionals, first variation formula, and Fréchet differentiation at
  `t = 0`.
* `Papers.arxiv_2205_04084.harmonic_of_integral_grad_eq_zero`,
  `Papers.arxiv_2205_04084.harmonic_of_halfPlaneEnergyDeriv_eq_zero`: interior harmonicity `ΔV =
  0` on
  `ℝ × (0, ∞)` from vanishing against smooth compactly supported interior test functions.
* `Papers.arxiv_2205_04084.halfPlaneEnergyDeriv_eq_boundary_of_harmonic`,
  `Papers.arxiv_2205_04084.partialY_boundary_eq_deriv_potential_of_critical`,
  `Papers.arxiv_2205_04084.halfPlaneEnergyDeriv_eq_zero_of_harmonic_of_boundary_zero`,
  `Papers.arxiv_2205_04084.exists_harmonic_critical_interior_ne_neumann_boundary`: Green's
  boundary
  identity, repaired Neumann boundary condition `∂_y V(x, 0) = +W'(V(x, 0))`, and explicit
  demonstration that test functions vanishing on `y = 0` cannot detect the Neumann condition.

## Source correspondence

* `notes_on_fractional_Laplacian.tex` (Section 2.1):
  - `\label{tot_energy}` (line 118) and `\label{tot_energy_der}` (line 122):
    `Papers.arxiv_2205_04084.partialX`, `Papers.arxiv_2205_04084.partialY`,
    `Papers.arxiv_2205_04084.halfPlaneDirichletEnergy`,
    `Papers.arxiv_2205_04084.halfPlaneTotalEnergy`,
    `Papers.arxiv_2205_04084.halfPlaneEnergyDeriv`,
    `Papers.arxiv_2205_04084.hasDerivAt_halfPlaneTotalEnergy`.
  - `\label{tot_energy_der'}` (line 126) and line 128:
    `Papers.arxiv_2205_04084.harmonic_of_integral_grad_eq_zero`,
    `Papers.arxiv_2205_04084.harmonic_of_halfPlaneEnergyDeriv_eq_zero`.
  - `\label{tot_energy_der_prob}` (lines 131–132) and `\label{boiled_down_prob}` (lines 136–139):
    `Papers.arxiv_2205_04084.halfPlaneEnergyDeriv_eq_boundary_of_harmonic`,
    `Papers.arxiv_2205_04084.partialY_boundary_eq_deriv_potential_of_critical`,
    `Papers.arxiv_2205_04084.halfPlaneEnergyDeriv_eq_zero_of_harmonic_of_boundary_zero`,
    `Papers.arxiv_2205_04084.exists_harmonic_critical_interior_ne_neumann_boundary`.

## Formalization Notes

* Lines 118–124 swap `x` and `y` in the boundary trace (`V(0, y) = v(y)`, `W(v(y)) dy`,
  `W'(v(x))\phi(x) dy`), whereas `\eqref{tot_energy_der_prob}` and `\eqref{boiled_down_prob}` use
  the upper half-plane `ℝ × (0, ∞)` with boundary trace `v(x) = V(x, 0)` along `y = 0`.
* Display `\eqref{tot_energy_der_prob}` (lines 131–132) restricts to `Φ ∈ H_0^{1,2}(ℝ_+^2)`
  (whose trace on `y = 0` vanishes identically and therefore annihilates the boundary integral)
  and omits the outward-normal minus sign when integrating `∂_y V ∂_y Φ` by parts on `(0, ∞)`,
  yielding `\frac{∂V}{∂y}(x, 0) = -W'(v(x))` in `\eqref{boiled_down_prob}` (line 138) instead of
  the true Neumann condition `∂_y V(x, 0) = +W'(v(x))`.
-/

@[expose] public section

noncomputable section


namespace Papers.arxiv_2205_04084

open Filter MeasureTheory Metric Set FractionalEvolution
open scoped ContDiff Real Topology

/-! ### Coordinate partial derivatives and half-plane energy functionals -/

section EnergyFunctional

/-- Horizontal partial derivative `∂_x V(x, y)` of a function `V : ℝ × ℝ → ℝ`. -/
def partialX (V : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t ↦ V (t, y)) x

/-- Vertical partial derivative `∂_y V(x, y)` of a function `V : ℝ × ℝ → ℝ`. -/
def partialY (V : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t ↦ V (x, t)) y

/-- Definitional formula for `partialX`. -/
theorem partialX_def (V : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialX V x y = deriv (fun t ↦ V (t, y)) x := rfl

/-- Definitional formula for `partialY`. -/
theorem partialY_def (V : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialY V x y = deriv (fun t ↦ V (x, t)) y := rfl

@[simp] theorem partialX_const (c x y : ℝ) : partialX (fun _ ↦ c) x y = 0 := by
  simp [partialX_def]

@[simp] theorem partialY_const (c x y : ℝ) : partialY (fun _ ↦ c) x y = 0 := by
  simp [partialY_def]

@[simp] theorem partialX_zero (x y : ℝ) : partialX 0 x y = 0 := partialX_const 0 x y

@[simp] theorem partialY_zero (x y : ℝ) : partialY 0 x y = 0 := partialY_const 0 x y

@[simp] theorem partialX_add_const (V : ℝ × ℝ → ℝ) (c x y : ℝ) :
    partialX (fun p ↦ V p + c) x y = partialX V x y := by simp [partialX_def, deriv_add_const]

@[simp] theorem partialY_add_const (V : ℝ × ℝ → ℝ) (c x y : ℝ) :
    partialY (fun p ↦ V p + c) x y = partialY V x y := by simp [partialY_def, deriv_add_const]

@[simp] theorem partialX_const_add (c : ℝ) (V : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialX (fun p ↦ c + V p) x y = partialX V x y := by simp [partialX_def, deriv_const_add]

@[simp] theorem partialY_const_add (c : ℝ) (V : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialY (fun p ↦ c + V p) x y = partialY V x y := by simp [partialY_def, deriv_const_add]

@[simp] theorem partialX_smul (a : ℝ) (V : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialX (fun p ↦ a * V p) x y = a * partialX V x y := by
  simp [partialX_def, deriv_const_mul_field]

@[simp] theorem partialY_smul (a : ℝ) (V : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialY (fun p ↦ a * V p) x y = a * partialY V x y := by
  simp [partialY_def, deriv_const_mul_field]

@[simp] theorem partialX_neg (V : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialX (fun p ↦ -V p) x y = -partialX V x y := by simpa using partialX_smul (-1) V x y

@[simp] theorem partialY_neg (V : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialY (fun p ↦ -V p) x y = -partialY V x y := by simpa using partialY_smul (-1) V x y

/-- Additivity of `partialX` at points where both partial derivatives exist. -/
theorem partialX_add {V₁ V₂ : ℝ × ℝ → ℝ} {x y : ℝ}
    (h₁ : DifferentiableAt ℝ (fun t ↦ V₁ (t, y)) x)
    (h₂ : DifferentiableAt ℝ (fun t ↦ V₂ (t, y)) x) :
    partialX (fun p ↦ V₁ p + V₂ p) x y = partialX V₁ x y + partialX V₂ x y :=
  deriv_add h₁ h₂

/-- Additivity of `partialY` at points where both partial derivatives exist. -/
theorem partialY_add {V₁ V₂ : ℝ × ℝ → ℝ} {x y : ℝ}
    (h₁ : DifferentiableAt ℝ (fun t ↦ V₁ (x, t)) y)
    (h₂ : DifferentiableAt ℝ (fun t ↦ V₂ (x, t)) y) :
    partialY (fun p ↦ V₁ p + V₂ p) x y = partialY V₁ x y + partialY V₂ x y :=
  deriv_add h₁ h₂

/-- Half-space Dirichlet energy `(1 / 2) * ∫_{(x, y) ∈ ℝ × (0, ∞)} ((∂_x V)² + (∂_y V)²)` of a
scalar displacement field `V : ℝ × ℝ → ℝ`. -/
def halfPlaneDirichletEnergy (V : ℝ × ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ),
    (partialX V p.1 p.2 ^ 2 + partialY V p.1 p.2 ^ 2)

/-- Definitional formula for `halfPlaneDirichletEnergy`. -/
theorem halfPlaneDirichletEnergy_def (V : ℝ × ℝ → ℝ) :
    halfPlaneDirichletEnergy V =
      (1 / 2 : ℝ) * ∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ),
        (partialX V p.1 p.2 ^ 2 + partialY V p.1 p.2 ^ 2) := rfl

@[simp] theorem halfPlaneDirichletEnergy_const (c : ℝ) :
    halfPlaneDirichletEnergy (fun _ ↦ c) = 0 := by simp [halfPlaneDirichletEnergy_def]

@[simp] theorem halfPlaneDirichletEnergy_zero :
    halfPlaneDirichletEnergy 0 = 0 := halfPlaneDirichletEnergy_const 0

@[simp] theorem halfPlaneDirichletEnergy_neg (V : ℝ × ℝ → ℝ) :
    halfPlaneDirichletEnergy (fun p ↦ -V p) = halfPlaneDirichletEnergy V := by
  simp [halfPlaneDirichletEnergy_def]

/-- Nonnegativity of `halfPlaneDirichletEnergy`. -/
theorem halfPlaneDirichletEnergy_nonneg (V : ℝ × ℝ → ℝ) :
    0 ≤ halfPlaneDirichletEnergy V :=
  mul_nonneg (by positivity)
    (setIntegral_nonneg (MeasurableSet.univ.prod measurableSet_Ioi) fun _ _ ↦ by positivity)

/-- Iterated-integral form of `halfPlaneDirichletEnergy` under joint integrability on
`ℝ × (0, ∞)`. -/
theorem halfPlaneDirichletEnergy_eq_iterated {V : ℝ × ℝ → ℝ}
    (hV : IntegrableOn (fun p : ℝ × ℝ ↦ partialX V p.1 p.2 ^ 2 + partialY V p.1 p.2 ^ 2)
      ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ))) :
    halfPlaneDirichletEnergy V =
      (1 / 2 : ℝ) * ∫ x : ℝ, ∫ y in Ioi (0 : ℝ),
        (partialX V x y ^ 2 + partialY V x y ^ 2) := by
  rw [halfPlaneDirichletEnergy_def, Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at hV
  rw [setIntegral_prod _ hV, setIntegral_univ]

/-- Total Peierls–Nabarro energy functional
`ℰ(V) = (1 / 2) ∫_{ℝ × (0, ∞)} |∇V|² + ∫_ℝ W(V(x, 0)) dx`. -/
def halfPlaneTotalEnergy (W : ℝ → ℝ) (V : ℝ × ℝ → ℝ) : ℝ :=
  halfPlaneDirichletEnergy V + ∫ x : ℝ, W (V (x, 0))

/-- Definitional formula for `halfPlaneTotalEnergy`. -/
theorem halfPlaneTotalEnergy_def (W : ℝ → ℝ) (V : ℝ × ℝ → ℝ) :
    halfPlaneTotalEnergy W V = halfPlaneDirichletEnergy V + ∫ x : ℝ, W (V (x, 0)) := rfl

@[simp] theorem halfPlaneTotalEnergy_zero_potential (V : ℝ × ℝ → ℝ) :
    halfPlaneTotalEnergy 0 V = halfPlaneDirichletEnergy V := by simp [halfPlaneTotalEnergy_def]

/-- First variation pairing
`⟨ℰ'(V), Φ⟩ = ∫_{ℝ × (0, ∞)} (∂_x V ∂_x Φ + ∂_y V ∂_y Φ) + ∫_ℝ W'(V(x, 0)) Φ(x, 0) dx`. -/
def halfPlaneEnergyDeriv (W : ℝ → ℝ) (V Φ : ℝ × ℝ → ℝ) : ℝ :=
  (∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ),
    (partialX V p.1 p.2 * partialX Φ p.1 p.2 +
      partialY V p.1 p.2 * partialY Φ p.1 p.2)) +
    ∫ x : ℝ, deriv W (V (x, 0)) * Φ (x, 0)

/-- Definitional formula for `halfPlaneEnergyDeriv`. -/
theorem halfPlaneEnergyDeriv_def (W : ℝ → ℝ) (V Φ : ℝ × ℝ → ℝ) :
    halfPlaneEnergyDeriv W V Φ =
      (∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ),
        (partialX V p.1 p.2 * partialX Φ p.1 p.2 +
          partialY V p.1 p.2 * partialY Φ p.1 p.2)) +
        ∫ x : ℝ, deriv W (V (x, 0)) * Φ (x, 0) := rfl

@[simp] theorem halfPlaneEnergyDeriv_zero_right (W : ℝ → ℝ) (V : ℝ × ℝ → ℝ) :
    halfPlaneEnergyDeriv W V 0 = 0 := by simp [halfPlaneEnergyDeriv_def]

@[simp] theorem halfPlaneEnergyDeriv_zero_left (V Φ : ℝ × ℝ → ℝ) :
    halfPlaneEnergyDeriv 0 V Φ =
      ∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ),
        (partialX V p.1 p.2 * partialX Φ p.1 p.2 +
          partialY V p.1 p.2 * partialY Φ p.1 p.2) := by
  simp [halfPlaneEnergyDeriv_def]

/-- Iterated-integral form of `halfPlaneEnergyDeriv` under joint integrability on
`ℝ × (0, ∞)`. -/
theorem halfPlaneEnergyDeriv_eq_iterated (W : ℝ → ℝ) {V Φ : ℝ × ℝ → ℝ}
    (h_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ partialX V p.1 p.2 * partialX Φ p.1 p.2 +
        partialY V p.1 p.2 * partialY Φ p.1 p.2)
      ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ))) :
    halfPlaneEnergyDeriv W V Φ =
      (∫ x : ℝ, ∫ y in Ioi (0 : ℝ),
        (partialX V x y * partialX Φ x y + partialY V x y * partialY Φ x y)) +
        ∫ x : ℝ, deriv W (V (x, 0)) * Φ (x, 0) := by
  rw [halfPlaneEnergyDeriv_def, Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at h_int
  rw [setIntegral_prod _ h_int, setIntegral_univ]

private lemma hasDerivAt_prod_left (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t, y)) (1, 0) x := by
  simpa using ((hasDerivAt_id x).hasFDerivAt.prodMk (hasDerivAt_const x y).hasFDerivAt).hasDerivAt

private lemma hasDerivAt_prod_right (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (x, t)) (0, 1) y := by
  simpa using ((hasDerivAt_const y x).hasFDerivAt.prodMk (hasDerivAt_id y).hasFDerivAt).hasDerivAt

private lemma partialX_eq_fderiv {V : ℝ × ℝ → ℝ} {x y : ℝ} (hV : DifferentiableAt ℝ V (x, y)) :
    partialX V x y = fderiv ℝ V (x, y) (1, 0) :=
  (hV.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_prod_left x y)).deriv

private lemma partialY_eq_fderiv {V : ℝ × ℝ → ℝ} {x y : ℝ} (hV : DifferentiableAt ℝ V (x, y)) :
    partialY V x y = fderiv ℝ V (x, y) (0, 1) :=
  (hV.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_prod_right x y)).deriv

private lemma hasDerivAt_partialX_of_differentiableAt {V : ℝ × ℝ → ℝ} {x y : ℝ}
    (hV : DifferentiableAt ℝ V (x, y)) :
    HasDerivAt (fun t : ℝ ↦ V (t, y)) (partialX V x y) x := by
  rw [partialX_eq_fderiv hV]
  exact hV.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_prod_left x y)

private lemma hasDerivAt_partialY_of_differentiableAt {V : ℝ × ℝ → ℝ} {x y : ℝ}
    (hV : DifferentiableAt ℝ V (x, y)) :
    HasDerivAt (fun t : ℝ ↦ V (x, t)) (partialY V x y) y := by
  rw [partialY_eq_fderiv hV]
  exact hV.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_prod_right x y)

private lemma contDiffOn_partialX {U : Set (ℝ × ℝ)} (hU : IsOpen U) {V : ℝ × ℝ → ℝ}
    {m n : WithTop ℕ∞} (hmn : m + 1 ≤ n) (hV : ContDiffOn ℝ n V U) :
    ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ partialX V p.1 p.2) U := by
  intro p hp
  have hp_nhds : U ∈ 𝓝 p := hU.mem_nhds hp
  have hf : ContDiffAt ℝ m (fun q : ℝ × ℝ ↦ fderiv ℝ V q (1, 0)) p :=
    ((hV.contDiffAt hp_nhds).fderiv_right hmn).clm_apply contDiffAt_const
  refine (hf.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hp_nhds] with q hq
  exact partialX_eq_fderiv ((hV.contDiffAt (hU.mem_nhds hq)).differentiableAt
    (lt_of_lt_of_le (by simp) hmn).ne')

private lemma contDiffOn_partialY {U : Set (ℝ × ℝ)} (hU : IsOpen U) {V : ℝ × ℝ → ℝ}
    {m n : WithTop ℕ∞} (hmn : m + 1 ≤ n) (hV : ContDiffOn ℝ n V U) :
    ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ partialY V p.1 p.2) U := by
  intro p hp
  have hp_nhds : U ∈ 𝓝 p := hU.mem_nhds hp
  have hf : ContDiffAt ℝ m (fun q : ℝ × ℝ ↦ fderiv ℝ V q (0, 1)) p :=
    ((hV.contDiffAt hp_nhds).fderiv_right hmn).clm_apply contDiffAt_const
  refine (hf.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hp_nhds] with q hq
  exact partialY_eq_fderiv ((hV.contDiffAt (hU.mem_nhds hq)).differentiableAt
    (lt_of_lt_of_le (by simp) hmn).ne')

private lemma continuousOn_partialX {U : Set (ℝ × ℝ)} (hU : IsOpen U) {V : ℝ × ℝ → ℝ}
    (hV : ContDiffOn ℝ 1 V U) : ContinuousOn (fun p : ℝ × ℝ ↦ partialX V p.1 p.2) U :=
  (contDiffOn_partialX hU (m := 0) (by norm_num) hV).continuousOn

private lemma continuousOn_partialY {U : Set (ℝ × ℝ)} (hU : IsOpen U) {V : ℝ × ℝ → ℝ}
    (hV : ContDiffOn ℝ 1 V U) : ContinuousOn (fun p : ℝ × ℝ ↦ partialY V p.1 p.2) U :=
  (contDiffOn_partialY hU (m := 0) (by norm_num) hV).continuousOn

private lemma abs_two_mul_add_mul_le {a b t : ℝ} (ht : |t| ≤ 1) :
    2 * |(a + t * b) * b| ≤ a ^ 2 + 3 * b ^ 2 := by
  rw [abs_mul]
  have h1 : |a + t * b| ≤ |a| + |b| :=
    (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg b])
  have h2 : |a| * |b| ≤ (a ^ 2 + b ^ 2) / 2 := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  nlinarith [abs_nonneg b, sq_abs b]

/-- Gateaux / directional differentiability of `halfPlaneTotalEnergy W` at `V` in direction `Φ`
under dominated `C¹` / `L²` energy bounds. -/
theorem hasDerivAt_halfPlaneTotalEnergy {W : ℝ → ℝ} {V Φ : ℝ × ℝ → ℝ}
    (hV_diff : ContDiffOn ℝ 1 V ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)))
    (hΦ_diff : ContDiffOn ℝ 1 Φ ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)))
    (hV_int : IntegrableOn (fun p : ℝ × ℝ ↦ partialX V p.1 p.2 ^ 2 + partialY V p.1 p.2 ^ 2)
      ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)))
    (hΦ_int : IntegrableOn (fun p : ℝ × ℝ ↦ partialX Φ p.1 p.2 ^ 2 + partialY Φ p.1 p.2 ^ 2)
      ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)))
    (hW_diff : ContDiff ℝ 1 W)
    (hV0_meas : AEStronglyMeasurable (fun x : ℝ ↦ V (x, 0)) volume)
    (hΦ0_meas : AEStronglyMeasurable (fun x : ℝ ↦ Φ (x, 0)) volume)
    (hW0_int : Integrable (fun x : ℝ ↦ W (V (x, 0))) volume)
    (hW_dom : ∃ δ : ℝ, 0 < δ ∧ ∃ bound : ℝ → ℝ, Integrable bound volume ∧
      ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) δ,
        |deriv W (V (x, 0) + t * Φ (x, 0)) * Φ (x, 0)| ≤ bound x) :
    HasDerivAt (fun t : ℝ ↦ halfPlaneTotalEnergy W (fun p ↦ V p + t * Φ p))
      (halfPlaneEnergyDeriv W V Φ) 0 := by
  let U : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ioi (0 : ℝ)
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Ioi
  let μ : Measure (ℝ × ℝ) := volume.restrict U
  have hVx := continuousOn_partialX hU_open hV_diff
  have hVy := continuousOn_partialY hU_open hV_diff
  have hΦx := continuousOn_partialX hU_open hΦ_diff
  have hΦy := continuousOn_partialY hU_open hΦ_diff
  let G : ℝ → ℝ × ℝ → ℝ := fun t p ↦
    (partialX V p.1 p.2 + t * partialX Φ p.1 p.2) ^ 2 +
      (partialY V p.1 p.2 + t * partialY Φ p.1 p.2) ^ 2
  let G' : ℝ → ℝ × ℝ → ℝ := fun t p ↦
    2 * ((partialX V p.1 p.2 + t * partialX Φ p.1 p.2) * partialX Φ p.1 p.2 +
      (partialY V p.1 p.2 + t * partialY Φ p.1 p.2) * partialY Φ p.1 p.2)
  let boundG : ℝ × ℝ → ℝ := fun p ↦
    (partialX V p.1 p.2 ^ 2 + partialY V p.1 p.2 ^ 2) +
      3 * (partialX Φ p.1 p.2 ^ 2 + partialY Φ p.1 p.2 ^ 2)
  have hG_meas : ∀ t : ℝ, AEStronglyMeasurable (G t) μ := fun t ↦
    (((hVx.add (continuousOn_const.mul hΦx)).pow 2).add
      ((hVy.add (continuousOn_const.mul hΦy)).pow 2)).aestronglyMeasurable hU_open.measurableSet
  have hG'_meas : AEStronglyMeasurable (G' 0) μ :=
    (continuousOn_const.mul (((hVx.add (continuousOn_const.mul hΦx)).mul hΦx).add
      ((hVy.add (continuousOn_const.mul hΦy)).mul hΦy))).aestronglyMeasurable
      hU_open.measurableSet
  have hG0_int : Integrable (G 0) μ :=
    hV_int.congr_fun (fun _ _ ↦ by simp [G]) hU_open.measurableSet
  have hboundG_int : Integrable boundG μ :=
    (hV_int.add (hΦ_int.const_mul 3)).congr_fun (fun _ _ ↦ rfl) hU_open.measurableSet
  have hG_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := G) (F' := G') (x₀ := (0 : ℝ)) (s := Metric.ball 0 1)
    (Metric.ball_mem_nhds 0 zero_lt_one) (Eventually.of_forall hG_meas) hG0_int hG'_meas
    (Eventually.of_forall fun p t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      rw [Real.norm_eq_abs]
      have hx := abs_two_mul_add_mul_le (a := partialX V p.1 p.2) (b := partialX Φ p.1 p.2) ht.le
      have hy := abs_two_mul_add_mul_le (a := partialY V p.1 p.2) (b := partialY Φ p.1 p.2) ht.le
      calc |G' t p| ≤ 2 * (|(partialX V p.1 p.2 + t * partialX Φ p.1 p.2) * partialX Φ p.1 p.2| +
            |(partialY V p.1 p.2 + t * partialY Φ p.1 p.2) * partialY Φ p.1 p.2|) := by
            dsimp only [G']; rw [abs_mul, abs_of_pos zero_lt_two]
            exact mul_le_mul_of_nonneg_left (abs_add_le _ _) zero_le_two
        _ ≤ boundG p := by dsimp only [boundG]; linarith)
    hboundG_int
    (Eventually.of_forall fun p t _ ↦ by
      have hx : HasDerivAt (fun s : ℝ ↦ partialX V p.1 p.2 + s * partialX Φ p.1 p.2)
          (partialX Φ p.1 p.2) t := by
        simpa using ((hasDerivAt_id t).mul_const (partialX Φ p.1 p.2)).const_add
          (partialX V p.1 p.2)
      have hy : HasDerivAt (fun s : ℝ ↦ partialY V p.1 p.2 + s * partialY Φ p.1 p.2)
          (partialY Φ p.1 p.2) t := by
        simpa using ((hasDerivAt_id t).mul_const (partialY Φ p.1 p.2)).const_add
          (partialY V p.1 p.2)
      exact ((hx.pow 2).add (hy.pow 2)).congr_deriv (by dsimp only [G']; ring))
  have hDir_eq : (fun t : ℝ ↦ halfPlaneDirichletEnergy (fun p ↦ V p + t * Φ p)) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * ∫ p, G t p ∂μ := by
    ext t; rw [halfPlaneDirichletEnergy_def]; congr 1
    refine setIntegral_congr_fun hU_open.measurableSet fun p hp ↦ ?_
    have hVp := (hV_diff.contDiffAt (hU_open.mem_nhds hp)).differentiableAt (by simp)
    have hΦp := (hΦ_diff.contDiffAt (hU_open.mem_nhds hp)).differentiableAt (by simp)
    rw [partialX_add (hasDerivAt_partialX_of_differentiableAt hVp).differentiableAt
      ((hasDerivAt_partialX_of_differentiableAt hΦp).differentiableAt.const_mul t),
      partialX_smul,
      partialY_add (hasDerivAt_partialY_of_differentiableAt hVp).differentiableAt
        ((hasDerivAt_partialY_of_differentiableAt hΦp).differentiableAt.const_mul t),
      partialY_smul]
  have hDir_deriv : HasDerivAt (fun t : ℝ ↦ halfPlaneDirichletEnergy (fun p ↦ V p + t * Φ p))
      (∫ p in U, (partialX V p.1 p.2 * partialX Φ p.1 p.2 +
        partialY V p.1 p.2 * partialY Φ p.1 p.2)) 0 := by
    rw [hDir_eq]
    refine (hG_deriv.2.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun p ↦ by dsimp only [G']; ring)
  obtain ⟨δ, hδ, boundW, hboundW_int, hboundW⟩ := hW_dom
  have hW_meas0 : AEStronglyMeasurable
      (fun x : ℝ ↦ deriv W (V (x, 0) + 0 * Φ (x, 0)) * Φ (x, 0)) volume := by
    have h1 : AEStronglyMeasurable (fun x : ℝ ↦ deriv W (V (x, 0))) volume :=
      (hW_diff.continuous_deriv le_rfl).comp_aestronglyMeasurable hV0_meas
    exact (h1.mul hΦ0_meas).congr (.of_forall fun x ↦ by simp)
  have hW_deriv : HasDerivAt (fun t : ℝ ↦ ∫ x : ℝ, W (V (x, 0) + t * Φ (x, 0)))
      (∫ x : ℝ, deriv W (V (x, 0)) * Φ (x, 0)) 0 := by
    have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun t x ↦ W (V (x, 0) + t * Φ (x, 0)))
      (F' := fun t x ↦ deriv W (V (x, 0) + t * Φ (x, 0)) * Φ (x, 0))
      (x₀ := (0 : ℝ)) (s := Metric.ball 0 δ) (Metric.ball_mem_nhds 0 hδ)
      (Eventually.of_forall fun t ↦
        (hW_diff.continuous.comp_aestronglyMeasurable
          (hV0_meas.add (hΦ0_meas.const_mul t))).congr (.of_forall fun _ ↦ rfl))
      (hW0_int.congr (.of_forall fun x ↦ by simp)) hW_meas0
      (hboundW.mono fun x hx t ht ↦ by simpa [Real.norm_eq_abs] using hx t ht)
      hboundW_int
      (Eventually.of_forall fun x t _ ↦ by
        have hline : HasDerivAt (fun s : ℝ ↦ V (x, 0) + s * Φ (x, 0)) (Φ (x, 0)) t := by
          simpa using ((hasDerivAt_id t).mul_const (Φ (x, 0))).const_add (V (x, 0))
        exact (hW_diff.differentiable one_ne_zero _).hasDerivAt.comp t hline)).2
    simpa using hder
  have hsum : (fun t : ℝ ↦ halfPlaneTotalEnergy W (fun p ↦ V p + t * Φ p)) =
      (fun t : ℝ ↦ halfPlaneDirichletEnergy (fun p ↦ V p + t * Φ p)) +
        (fun t : ℝ ↦ ∫ x : ℝ, W (V (x, 0) + t * Φ (x, 0))) := rfl
  rw [hsum]
  exact hDir_deriv.add hW_deriv

end EnergyFunctional

/-! ### Interior harmonicity and Green's boundary identity -/

section InteriorAndBoundary

private lemma hasDerivAt_partialX_partialX {U : Set (ℝ × ℝ)} (hU : IsOpen U) {V : ℝ × ℝ → ℝ}
    (hV : ContDiffOn ℝ 2 V U) {x y : ℝ} (hxy : (x, y) ∈ U) :
    HasDerivAt (fun t : ℝ ↦ partialX V t y)
      (partialX (fun p : ℝ × ℝ ↦ partialX V p.1 p.2) x y) x :=
  hasDerivAt_partialX_of_differentiableAt
    (((contDiffOn_partialX hU (m := 1) (by norm_num) hV).contDiffAt
      (hU.mem_nhds hxy)).differentiableAt (by simp))

private lemma hasDerivAt_partialY_partialY {U : Set (ℝ × ℝ)} (hU : IsOpen U) {V : ℝ × ℝ → ℝ}
    (hV : ContDiffOn ℝ 2 V U) {x y : ℝ} (hxy : (x, y) ∈ U) :
    HasDerivAt (fun t : ℝ ↦ partialY V x t)
      (partialY (fun p : ℝ × ℝ ↦ partialY V p.1 p.2) x y) y :=
  hasDerivAt_partialY_of_differentiableAt
    (((contDiffOn_partialY hU (m := 1) (by norm_num) hV).contDiffAt
      (hU.mem_nhds hxy)).differentiableAt (by simp))

private lemma partialX_eq_zero_of_notMem_tsupport {Φ : ℝ × ℝ → ℝ} {x y : ℝ}
    (h : (x, y) ∉ tsupport Φ) : partialX Φ x y = 0 := by
  have h0 : (fun t : ℝ ↦ Φ (t, y)) =ᶠ[𝓝 x] 0 := by
    have hnhds : (tsupport Φ)ᶜ ∈ 𝓝 (x, y) := (isClosed_tsupport (f := Φ)).isOpen_compl.mem_nhds h
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      hnhds] with t ht
    exact image_eq_zero_of_notMem_tsupport ht
  rw [partialX_def, h0.deriv_eq]; simp

private lemma partialY_eq_zero_of_notMem_tsupport {Φ : ℝ × ℝ → ℝ} {x y : ℝ}
    (h : (x, y) ∉ tsupport Φ) : partialY Φ x y = 0 := by
  have h0 : (fun t : ℝ ↦ Φ (x, t)) =ᶠ[𝓝 y] 0 := by
    have hnhds : (tsupport Φ)ᶜ ∈ 𝓝 (x, y) := (isClosed_tsupport (f := Φ)).isOpen_compl.mem_nhds h
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      hnhds] with t ht
    exact image_eq_zero_of_notMem_tsupport ht
  rw [partialY_def, h0.deriv_eq]; simp

private lemma integrableOn_upperHalfPlane_of_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {f : ℝ × ℝ → ℝ} (hfK : ContinuousOn f K)
    (hf0 : ∀ p ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), p ∉ K → f p = 0) :
    IntegrableOn f ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) volume := by
  let H : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ioi (0 : ℝ)
  have hdiff : IntegrableOn f (H \ K) volume :=
    (integrableOn_zero (μ := volume) (s := H \ K)).congr_fun
      (fun p hp ↦ (hf0 p hp.1 hp.2).symm)
      ((MeasurableSet.univ.prod measurableSet_Ioi).diff hK.measurableSet)
  exact ((hfK.integrableOn_compact hK).union hdiff).mono_set fun p hp ↦ by
    by_cases hpK : p ∈ K <;> [exact Or.inl hpK; exact Or.inr ⟨hp, hpK⟩]

private lemma integrable_upperHalfPlane_prod {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) volume) :
    Integrable (Function.uncurry fun x y ↦ f (x, y))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict univ (Ioi (0 : ℝ)),
    Measure.restrict_univ] at hf

private lemma integrable_fst_slice_of_compactSupport {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    {Φ : ℝ × ℝ → ℝ} (hΦ : HasCompactSupport Φ) {y : ℝ}
    (hslice : ∀ x : ℝ, (x, y) ∈ U) (hfU : ContinuousOn f U)
    (hf0 : ∀ p ∉ tsupport Φ, f p = 0) :
    Integrable (fun x : ℝ ↦ f (x, y)) volume := by
  have hcont : Continuous (fun x : ℝ ↦ f (x, y)) :=
    hfU.comp_continuous (continuous_id.prodMk continuous_const) hslice
  have hc : HasCompactSupport (fun x : ℝ ↦ f (x, y)) :=
    HasCompactSupport.of_support_subset_isCompact (hΦ.isCompact.image continuous_fst) fun x hx ↦ by
      by_contra hnot
      exact hx (hf0 (x, y) fun hm ↦ hnot (mem_image_of_mem Prod.fst hm))
  exact hcont.integrable_of_hasCompactSupport hc

private lemma halfPlane_grad_integrableOn {U K : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {V Φ : ℝ × ℝ → ℝ}
    (hH_notK : ∀ p ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), p ∉ K → p ∉ tsupport Φ)
    (hV : ContDiffOn ℝ 2 V U) (hΦ1 : ContDiff ℝ 1 Φ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ partialX V p.1 p.2 * partialX Φ p.1 p.2)
        ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) volume ∧
      IntegrableOn (fun p : ℝ × ℝ ↦ partialY V p.1 p.2 * partialY Φ p.1 p.2)
        ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) volume ∧
      IntegrableOn (fun p : ℝ × ℝ ↦ partialX (fun q ↦ partialX V q.1 q.2) p.1 p.2 * Φ p)
        ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) volume ∧
      IntegrableOn (fun p : ℝ × ℝ ↦ partialY (fun q ↦ partialY V q.1 q.2) p.1 p.2 * Φ p)
        ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) volume := by
  have hV1 := hV.of_le one_le_two
  have hΦx := continuousOn_univ.mp (continuousOn_partialX isOpen_univ hΦ1.contDiffOn)
  have hΦy := continuousOn_univ.mp (continuousOn_partialY isOpen_univ hΦ1.contDiffOn)
  refine ⟨integrableOn_upperHalfPlane_of_compact hK
      (((continuousOn_partialX hU hV1).mono hKU).mul hΦx.continuousOn)
      fun p hp hpK ↦ by simp [partialX_eq_zero_of_notMem_tsupport (hH_notK p hp hpK)],
    integrableOn_upperHalfPlane_of_compact hK
      (((continuousOn_partialY hU hV1).mono hKU).mul hΦy.continuousOn)
      fun p hp hpK ↦ by simp [partialY_eq_zero_of_notMem_tsupport (hH_notK p hp hpK)],
    integrableOn_upperHalfPlane_of_compact hK
      (((continuousOn_partialX hU (contDiffOn_partialX hU (m := 1) (by norm_num) hV)).mono
        hKU).mul hΦ1.continuous.continuousOn)
      fun p hp hpK ↦ by simp [image_eq_zero_of_notMem_tsupport (hH_notK p hp hpK)],
    integrableOn_upperHalfPlane_of_compact hK
      (((continuousOn_partialY hU (contDiffOn_partialY hU (m := 1) (by norm_num) hV)).mono
        hKU).mul hΦ1.continuous.continuousOn)
      fun p hp hpK ↦ by simp [image_eq_zero_of_notMem_tsupport (hH_notK p hp hpK)]⟩

private lemma halfPlane_ibp_x {U : Set (ℝ × ℝ)} (hU : IsOpen U) {V Φ : ℝ × ℝ → ℝ}
    (hV : ContDiffOn ℝ 2 V U) (hΦ1 : ContDiff ℝ 1 Φ) (hΦ_supp : HasCompactSupport Φ)
    {y : ℝ} (hslice : ∀ x : ℝ, (x, y) ∈ U) :
    (∫ x : ℝ, partialX V x y * partialX Φ x y) =
      -∫ x : ℝ, partialX (fun q ↦ partialX V q.1 q.2) x y * Φ (x, y) := by
  have hV1 := hV.of_le one_le_two
  have hΦx : Continuous (fun p : ℝ × ℝ ↦ partialX Φ p.1 p.2) :=
    continuousOn_univ.mp (continuousOn_partialX isOpen_univ hΦ1.contDiffOn)
  have hf1 := integrable_fst_slice_of_compactSupport hΦ_supp hslice
    ((continuousOn_partialX hU hV1).mul hΦx.continuousOn)
    fun p hp ↦ by simp [partialX_eq_zero_of_notMem_tsupport hp]
  have hg1 := integrable_fst_slice_of_compactSupport hΦ_supp hslice
    ((continuousOn_partialX hU (contDiffOn_partialX hU (m := 1) (by norm_num) hV)).mul
      hΦ1.continuous.continuousOn)
    fun p hp ↦ by simp [image_eq_zero_of_notMem_tsupport hp]
  have hf3 := integrable_fst_slice_of_compactSupport hΦ_supp hslice
    ((continuousOn_partialX hU hV1).mul hΦ1.continuous.continuousOn)
    fun p hp ↦ by simp [image_eq_zero_of_notMem_tsupport hp]
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ hasDerivAt_partialX_partialX hU hV (hslice x))
    (fun x _ ↦ hasDerivAt_partialX_of_differentiableAt (hΦ1.differentiable one_ne_zero (x, y)))
    hf1 hg1 hf3

private lemma setIntegral_upperHalfPlane_eq_iterated {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) volume) :
    (∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), f p) =
      ∫ x : ℝ, ∫ y in Ioi (0 : ℝ), f (x, y) := by
  rw [Measure.volume_eq_prod] at hf ⊢
  rw [setIntegral_prod _ hf, setIntegral_univ]

private lemma halfPlane_green_bulk {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hU_ioi : (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) ⊆ U) {V Φ : ℝ × ℝ → ℝ}
    (hV : ContDiffOn ℝ 2 V U) (hΦ1 : ContDiff ℝ 1 Φ) (hΦ_supp : HasCompactSupport Φ)
    (hf1_int : IntegrableOn (fun p : ℝ × ℝ ↦ partialX V p.1 p.2 * partialX Φ p.1 p.2)
      ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) volume)
    (hf2_int : IntegrableOn (fun p : ℝ × ℝ ↦ partialY V p.1 p.2 * partialY Φ p.1 p.2)
      ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) volume)
    (hg1_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ partialX (fun q ↦ partialX V q.1 q.2) p.1 p.2 * Φ p)
      ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) volume)
    (hg2_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ partialY (fun q ↦ partialY V q.1 q.2) p.1 p.2 * Φ p)
      ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) volume)
    (hb_int : Integrable (fun x : ℝ ↦ (-partialY V x 0) * Φ (x, 0)) volume)
    (hibp_y : ∀ x : ℝ, (∫ y in Ioi (0 : ℝ), partialY V x y * partialY Φ x y) =
      -(partialY V x 0 * Φ (x, 0)) -
        ∫ y in Ioi (0 : ℝ), partialY (fun q ↦ partialY V q.1 q.2) x y * Φ (x, y)) :
    (∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ),
        (partialX V p.1 p.2 * partialX Φ p.1 p.2 + partialY V p.1 p.2 * partialY Φ p.1 p.2)) =
      (∫ x : ℝ, (-partialY V x 0) * Φ (x, 0)) -
        ∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ),
          (partialX (fun q ↦ partialX V q.1 q.2) p.1 p.2 +
            partialY (fun q ↦ partialY V q.1 q.2) p.1 p.2) * Φ p := by
  have hf1_p := integrable_upperHalfPlane_prod hf1_int
  have hg1_p := integrable_upperHalfPlane_prod hg1_int
  have hg2_p := integrable_upperHalfPlane_prod hg2_int
  have hf1_eq : (∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), partialX V p.1 p.2 * partialX Φ p.1 p.2) =
      -∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ),
        partialX (fun q ↦ partialX V q.1 q.2) p.1 p.2 * Φ p := by
    rw [setIntegral_upperHalfPlane_eq_iterated hf1_int,
      setIntegral_upperHalfPlane_eq_iterated hg1_int, integral_integral_swap hf1_p]
    have hsw : (∫ y in Ioi (0 : ℝ), ∫ x : ℝ, partialX V x y * partialX Φ x y) =
        -(∫ y in Ioi (0 : ℝ), ∫ x : ℝ,
          partialX (fun q ↦ partialX V q.1 q.2) x y * Φ (x, y)) := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦
        halfPlane_ibp_x hU hV hΦ1 hΦ_supp fun x ↦ hU_ioi ⟨trivial, hy⟩
    rw [hsw, ← integral_integral_swap hg1_p]
  have hf2_eq : (∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), partialY V p.1 p.2 * partialY Φ p.1 p.2) =
      (∫ x : ℝ, (-partialY V x 0) * Φ (x, 0)) -
        ∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ),
          partialY (fun q ↦ partialY V q.1 q.2) p.1 p.2 * Φ p := by
    rw [setIntegral_upperHalfPlane_eq_iterated hf2_int,
      setIntegral_upperHalfPlane_eq_iterated hg2_int]
    have hln : (∫ x : ℝ, ∫ y in Ioi (0 : ℝ), partialY V x y * partialY Φ x y) =
        ∫ x : ℝ, ((-partialY V x 0) * Φ (x, 0) -
          ∫ y in Ioi (0 : ℝ), partialY (fun q ↦ partialY V q.1 q.2) x y * Φ (x, y)) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [hibp_y x]; ring
    have hg2_left : Integrable
        (fun x : ℝ ↦ ∫ y in Ioi (0 : ℝ), partialY (fun q ↦ partialY V q.1 q.2) x y * Φ (x, y))
        volume := by simpa using hg2_p.integral_prod_left
    rw [hln, integral_sub hb_int hg2_left]
  have hsum : (∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ),
      (partialX (fun q ↦ partialX V q.1 q.2) p.1 p.2 * Φ p +
        partialY (fun q ↦ partialY V q.1 q.2) p.1 p.2 * Φ p)) =
      ∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ),
        (partialX (fun q ↦ partialX V q.1 q.2) p.1 p.2 +
          partialY (fun q ↦ partialY V q.1 q.2) p.1 p.2) * Φ p :=
    setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioi) fun p _ ↦ by ring
  have hadd := integral_add hg1_int hg2_int
  rw [integral_add hf1_int hf2_int, hf1_eq, hf2_eq]
  linarith [hadd, hsum]

private lemma tendsto_snd_slice_atTop_zero {Φ : ℝ × ℝ → ℝ} (hΦ_supp : HasCompactSupport Φ)
    (g : ℝ → ℝ) (x : ℝ) : Tendsto (fun y : ℝ ↦ g y * Φ (x, y)) atTop (𝓝 0) := by
  have hc : HasCompactSupport (fun y : ℝ ↦ Φ (x, y)) :=
    HasCompactSupport.of_support_subset_isCompact (hΦ_supp.isCompact.image continuous_snd)
      fun y hy ↦ mem_image_of_mem Prod.snd (subset_tsupport Φ hy)
  rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hc
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hc.filter_mono atTop_le_cocompact] with y hy; simp [hy]

/-- **Interior harmonicity (`\eqref{tot_energy_der'}`):** if `V` is `C²` on `ℝ × (0, ∞)` and
`∫ x : ℝ, ∫ y in Ioi 0, (∂_x V ∂_x Φ + ∂_y V ∂_y Φ) = 0` for every smooth function `Φ`
compactly supported in `ℝ × (0, ∞)`, then `∂_xx V + ∂_yy V = 0` everywhere on `ℝ × (0, ∞)`. -/
theorem harmonic_of_integral_grad_eq_zero {V : ℝ × ℝ → ℝ}
    (hV : ContDiffOn ℝ 2 V ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)))
    (hcrit : ∀ Φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) →
      ∫ x : ℝ, ∫ y in Ioi (0 : ℝ),
        (partialX V x y * partialX Φ x y + partialY V x y * partialY Φ x y) = 0) :
    ∀ x y : ℝ, 0 < y →
      partialX (fun p : ℝ × ℝ ↦ partialX V p.1 p.2) x y +
        partialY (fun p : ℝ × ℝ ↦ partialY V p.1 p.2) x y = 0 := by
  let U : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ioi (0 : ℝ)
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Ioi
  have hV1 := hV.of_le one_le_two
  have hVy := continuousOn_partialY hU_open hV1
  have hVxx := continuousOn_partialX hU_open (contDiffOn_partialX hU_open (m := 1) (by norm_num) hV)
  have hVyy := continuousOn_partialY hU_open (contDiffOn_partialY hU_open (m := 1) (by norm_num) hV)
  let ΔV : ℝ × ℝ → ℝ := fun p ↦
    partialX (fun q ↦ partialX V q.1 q.2) p.1 p.2 +
      partialY (fun q ↦ partialY V q.1 q.2) p.1 p.2
  have hae : ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ U → ΔV p = 0 := by
    refine hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hVxx.add hVyy).locallyIntegrableOn hU_open.measurableSet)
      fun Φ hΦ_diff hΦ_supp hΦ_sub ↦ ?_
    have hΦ1 : ContDiff ℝ 1 Φ := hΦ_diff.of_le (by norm_num)
    have hΦy := continuousOn_univ.mp (continuousOn_partialY isOpen_univ hΦ1.contDiffOn)
    obtain ⟨hf1_int, hf2_int, hg1_int, hg2_int⟩ := halfPlane_grad_integrableOn hU_open
      hΦ_supp.isCompact hΦ_sub (fun _ _ hpK ↦ hpK) hV hΦ1
    have hΦ0 : ∀ x : ℝ, Φ (x, 0) = 0 := fun x ↦ by
      by_contra hne; exact absurd (hΦ_sub (subset_tsupport Φ hne)).2 (lt_irrefl 0)
    have hibp_y : ∀ x : ℝ, (∫ y in Ioi (0 : ℝ), partialY V x y * partialY Φ x y) =
        -(partialY V x 0 * Φ (x, 0)) -
          ∫ y in Ioi (0 : ℝ), partialY (fun q ↦ partialY V q.1 q.2) x y * Φ (x, y) := fun x ↦ by
      obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ tsupport Φ, δ ≤ p.2 := by
        rcases (tsupport Φ).eq_empty_or_nonempty with he | hne
        · exact ⟨1, zero_lt_one, fun _ hp ↦ False.elim (by simp [he] at hp)⟩
        · obtain ⟨y₀, ⟨p₀, hp₀, rfl⟩, hy₀⟩ :=
            (hΦ_supp.isCompact.image continuous_snd).exists_isMinOn (hne.image Prod.snd)
              continuousOn_id
          exact ⟨p₀.2, (hΦ_sub hp₀).2, fun p hp ↦ hy₀ (mem_image_of_mem Prod.snd hp)⟩
      obtain ⟨R, hR⟩ := (hΦ_supp.isCompact.image continuous_snd).isBounded.subset_closedBall (0 : ℝ)
      have hsl : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f U → (∀ p ∉ tsupport Φ, f p = 0) →
          IntegrableOn (fun y : ℝ ↦ f (x, y)) (Ioi 0) volume := fun {f} hfU hf0 ↦ by
        have h1 : IntegrableOn (fun y : ℝ ↦ f (x, y)) (Icc δ (max R δ)) volume :=
          (hfU.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
            ⟨trivial, hδ_pos.trans_le (mem_Icc.mp hy).1⟩).integrableOn_Icc
        have h2 : IntegrableOn (fun y : ℝ ↦ f (x, y)) (Ioo 0 δ) volume :=
          (integrableOn_zero (μ := volume) (s := Ioo 0 δ)).congr_fun
            (fun y (hy : y ∈ Ioo 0 δ) ↦
              (hf0 (x, y) fun hm ↦ (hδ (x, y) hm).not_gt hy.2).symm)
            measurableSet_Ioo
        have h3 : IntegrableOn (fun y : ℝ ↦ f (x, y)) (Ioi (max R δ)) volume :=
          (integrableOn_zero (μ := volume) (s := Ioi (max R δ))).congr_fun
            (fun y (hy : y ∈ Ioi (max R δ)) ↦ (hf0 (x, y) fun hm ↦ by
              have hbd : |y| ≤ R := by
                simpa [Real.norm_eq_abs] using
                  mem_closedBall_zero_iff.mp (hR (mem_image_of_mem Prod.snd hm))
              linarith [le_abs_self y, le_max_left R δ, mem_Ioi.mp hy]).symm) measurableSet_Ioi
        exact ((h2.union h1).union h3).mono_set fun y hy ↦ by
          rcases lt_or_ge y δ with hyδ | hyδ
          · exact Or.inl (Or.inl ⟨hy, hyδ⟩)
          · rcases le_or_gt y (max R δ) with hyR | hyR
            · exact Or.inl (Or.inr ⟨hyδ, hyR⟩)
            · exact Or.inr hyR
      have hbot : Tendsto (fun y : ℝ ↦ partialY V x y * Φ (x, y)) (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)] with y _ hy
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ (hδ (x, y) hm).not_gt hy]
      have hibp := integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ))
        (u := fun y ↦ partialY V x y) (v := fun y ↦ Φ (x, y))
        (u' := fun y ↦ partialY (fun q ↦ partialY V q.1 q.2) x y) (v' := fun y ↦ partialY Φ x y)
        (fun y hy ↦ hasDerivAt_partialY_partialY hU_open hV ⟨trivial, hy⟩)
        (fun y _ ↦ hasDerivAt_partialY_of_differentiableAt (hΦ1.differentiable one_ne_zero (x, y)))
        (hsl (hVy.mul hΦy.continuousOn) fun p hp ↦ by simp [partialY_eq_zero_of_notMem_tsupport hp])
        (hsl (hVyy.mul hΦ1.continuous.continuousOn) fun p hp ↦ by
          simp [image_eq_zero_of_notMem_tsupport hp])
        hbot (tendsto_snd_slice_atTop_zero hΦ_supp (partialY V x) x)
      simpa [hΦ0 x] using hibp
    have hbulk := halfPlane_green_bulk hU_open Subset.rfl hV hΦ1 hΦ_supp hf1_int hf2_int
      hg1_int hg2_int (by simp [hΦ0]) hibp_y
    have hgrad_prod : (∫ p in U, (partialX V p.1 p.2 * partialX Φ p.1 p.2 +
        partialY V p.1 p.2 * partialY Φ p.1 p.2)) = 0 := by
      have hf12 : IntegrableOn (fun p : ℝ × ℝ ↦
          partialX V p.1 p.2 * partialX Φ p.1 p.2 + partialY V p.1 p.2 * partialY Φ p.1 p.2)
          ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) volume :=
        (hf1_int.add hf2_int).congr_fun (fun _ _ ↦ rfl) hU_open.measurableSet
      rw [setIntegral_upperHalfPlane_eq_iterated hf12]
      exact hcrit Φ hΦ_diff hΦ_supp hΦ_sub
    have hpair : (∫ p : ℝ × ℝ, Φ p • ΔV p) = ∫ p in U, ΔV p * Φ p := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hΦ_sub hm)]]
      exact setIntegral_congr_fun hU_open.measurableSet fun p _ ↦ by
        dsimp only [ΔV, smul_eq_mul]; ring
    rw [hpair]
    linarith [show (∫ x : ℝ, (-partialY V x 0) * Φ (x, 0)) = 0 by simp [hΦ0]]
  have heqOn := Measure.eqOn_open_of_ae_eq (ae_restrict_iff' hU_open.measurableSet |>.mpr hae)
    hU_open (hVxx.add hVyy) continuousOn_const
  intro x y hy
  exact heqOn (show (x, y) ∈ U from ⟨trivial, hy⟩)

/-- Corollary in terms of `halfPlaneEnergyDeriv`: if `halfPlaneEnergyDeriv W V Φ = 0` for all
smooth `Φ` compactly supported in `ℝ × (0, ∞)`, then `V` is harmonic on `ℝ × (0, ∞)`. -/
theorem harmonic_of_halfPlaneEnergyDeriv_eq_zero (W : ℝ → ℝ) {V : ℝ × ℝ → ℝ}
    (hV : ContDiffOn ℝ 2 V ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)))
    (hcrit : ∀ Φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) → halfPlaneEnergyDeriv W V Φ = 0) :
    ∀ x y : ℝ, 0 < y →
      partialX (fun p : ℝ × ℝ ↦ partialX V p.1 p.2) x y +
        partialY (fun p : ℝ × ℝ ↦ partialY V p.1 p.2) x y = 0 := by
  refine harmonic_of_integral_grad_eq_zero hV fun Φ hΦ_diff hΦ_supp hΦ_sub ↦ ?_
  have hΦ0 : ∀ x : ℝ, Φ (x, 0) = 0 := fun x ↦ by
    by_contra hne; exact absurd (hΦ_sub (subset_tsupport Φ hne)).2 (lt_irrefl 0)
  have hderiv := hcrit Φ hΦ_diff hΦ_supp hΦ_sub
  rw [halfPlaneEnergyDeriv_def, show (∫ x : ℝ, deriv W (V (x, 0)) * Φ (x, 0)) = 0 by simp [hΦ0],
    add_zero] at hderiv
  obtain ⟨hf1_int, hf2_int, _, _⟩ := halfPlane_grad_integrableOn
    (isOpen_univ.prod isOpen_Ioi) hΦ_supp.isCompact hΦ_sub (fun _ _ hpK ↦ hpK) hV
    (hΦ_diff.of_le (by norm_num))
  have hf12 : IntegrableOn (fun p : ℝ × ℝ ↦
      partialX V p.1 p.2 * partialX Φ p.1 p.2 + partialY V p.1 p.2 * partialY Φ p.1 p.2)
      ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) volume :=
    (hf1_int.add hf2_int).congr_fun (fun _ _ ↦ rfl) (MeasurableSet.univ.prod measurableSet_Ioi)
  rwa [← setIntegral_upperHalfPlane_eq_iterated hf12]

/-- **Green's boundary identity (`\eqref{tot_energy_der_prob}`):** when `V` is `C²` on an open
neighborhood `U` of `ℝ × [0, ∞)` and harmonic on `ℝ × (0, ∞)`, and `W` is `C¹`, for every
`Φ ∈ C_c^∞(ℝ²)` we have
`halfPlaneEnergyDeriv W V Φ = ∫ x, (-∂_y V(x, 0) + W'(V(x, 0))) * Φ(x, 0)`. -/
theorem halfPlaneEnergyDeriv_eq_boundary_of_harmonic {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hU_sub : (univ : Set ℝ) ×ˢ Ici (0 : ℝ) ⊆ U) {W : ℝ → ℝ} (hW : ContDiff ℝ 1 W)
    {V : ℝ × ℝ → ℝ} (hV : ContDiffOn ℝ 2 V U)
    (hΔV : ∀ x y : ℝ, 0 < y →
      partialX (fun p : ℝ × ℝ ↦ partialX V p.1 p.2) x y +
        partialY (fun p : ℝ × ℝ ↦ partialY V p.1 p.2) x y = 0)
    {Φ : ℝ × ℝ → ℝ} (hΦ_diff : ContDiff ℝ ∞ Φ) (hΦ_supp : HasCompactSupport Φ) :
    halfPlaneEnergyDeriv W V Φ =
      ∫ x : ℝ, (-partialY V x 0 + deriv W (V (x, 0))) * Φ (x, 0) := by
  let H : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ioi (0 : ℝ)
  let Hc : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ici (0 : ℝ)
  have hH_sub_Hc : H ⊆ Hc := prod_mono Subset.rfl Ioi_subset_Ici_self
  let K : Set (ℝ × ℝ) := Hc ∩ tsupport Φ
  have hK_compact : IsCompact K := hΦ_supp.isCompact.inter_left (isClosed_univ.prod isClosed_Ici)
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ_diff.of_le (by norm_num)
  have hV1 := hV.of_le one_le_two
  have hVy := continuousOn_partialY hU hV1
  have hVyy := continuousOn_partialY hU (contDiffOn_partialY hU (m := 1) (by norm_num) hV)
  have hΦy := continuousOn_univ.mp (continuousOn_partialY isOpen_univ hΦ1.contDiffOn)
  obtain ⟨hf1_int, hf2_int, hg1_int, hg2_int⟩ := halfPlane_grad_integrableOn hU hK_compact
    (inter_subset_left.trans hU_sub) (fun p hp hpK hm ↦ hpK ⟨hH_sub_Hc hp, hm⟩) hV hΦ1
  obtain ⟨R, hR⟩ := (hΦ_supp.isCompact.image continuous_snd).isBounded.subset_closedBall (0 : ℝ)
  have hsl_y : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f U → (∀ p ∉ tsupport Φ, f p = 0) → ∀ x : ℝ,
      IntegrableOn (fun y : ℝ ↦ f (x, y)) (Ioi 0) volume := fun {f} hfU hf0 x ↦ by
    have h1 : IntegrableOn (fun y : ℝ ↦ f (x, y)) (Icc 0 (max R 1)) volume :=
      (hfU.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
        hU_sub ⟨trivial, (mem_Icc.mp hy).1⟩).integrableOn_Icc
    have h2 : IntegrableOn (fun y : ℝ ↦ f (x, y)) (Ioi (max R 1)) volume :=
      (integrableOn_zero (μ := volume) (s := Ioi (max R 1))).congr_fun
        (fun y (hy : y ∈ Ioi (max R 1)) ↦ (hf0 (x, y) fun hm ↦ by
          have hbd : |y| ≤ R := by
            simpa [Real.norm_eq_abs] using
              mem_closedBall_zero_iff.mp (hR (mem_image_of_mem Prod.snd hm))
          linarith [le_abs_self y, le_max_left R 1, mem_Ioi.mp hy]).symm) measurableSet_Ioi
    exact (h1.union h2).mono_set fun y hy ↦ by
      rcases le_or_gt y (max R 1) with hle | hgt <;> [exact Or.inl ⟨hy.le, hle⟩; exact Or.inr hgt]
  have hibp_y : ∀ x : ℝ, (∫ y in Ioi (0 : ℝ), partialY V x y * partialY Φ x y) =
      -(partialY V x 0 * Φ (x, 0)) -
        ∫ y in Ioi (0 : ℝ), partialY (fun q ↦ partialY V q.1 q.2) x y * Φ (x, y) := fun x ↦ by
    have hbot : Tendsto (fun y : ℝ ↦ partialY V x y * Φ (x, y)) (𝓝[>] 0)
        (𝓝 (partialY V x 0 * Φ (x, 0))) :=
      (((hVy.continuousAt (hU.mem_nhds (hU_sub ⟨trivial, le_rfl⟩))).comp
        (continuous_const.prodMk continuous_id).continuousAt).mul
        (hΦ_diff.continuous.continuousAt.comp
          (continuous_const.prodMk continuous_id).continuousAt)).tendsto.mono_left
        nhdsWithin_le_nhds
    simpa [zero_sub] using integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ))
      (u := fun y ↦ partialY V x y) (v := fun y ↦ Φ (x, y))
      (u' := fun y ↦ partialY (fun q ↦ partialY V q.1 q.2) x y) (v' := fun y ↦ partialY Φ x y)
      (fun y hy ↦ hasDerivAt_partialY_partialY hU hV (hU_sub ⟨trivial, hy.le⟩))
      (fun y _ ↦ hasDerivAt_partialY_of_differentiableAt (hΦ1.differentiable one_ne_zero (x, y)))
      (hsl_y (hVy.mul hΦy.continuousOn)
        (fun p hp ↦ by simp [partialY_eq_zero_of_notMem_tsupport hp]) x)
      (hsl_y (hVyy.mul hΦ_diff.continuous.continuousOn) (fun p hp ↦ by
        simp [image_eq_zero_of_notMem_tsupport hp]) x)
      hbot (tendsto_snd_slice_atTop_zero hΦ_supp (partialY V x) x)
  have hΦ_fst_cs : ∀ {g : ℝ → ℝ}, Continuous g →
      Integrable (fun x : ℝ ↦ g x * Φ (x, 0)) volume := fun {g} hg ↦ by
    have hcont : Continuous (fun x : ℝ ↦ g x * Φ (x, 0)) :=
      hg.mul (hΦ_diff.continuous.comp (continuous_id.prodMk continuous_const))
    have hc : HasCompactSupport (fun x : ℝ ↦ g x * Φ (x, 0)) :=
      HasCompactSupport.of_support_subset_isCompact (hΦ_supp.isCompact.image continuous_fst)
        fun x hx ↦ by
          by_contra hnot
          have hp_not : (x, 0) ∉ tsupport Φ := fun hm ↦ hnot (mem_image_of_mem Prod.fst hm)
          exact hx (by simp [image_eq_zero_of_notMem_tsupport hp_not])
    exact hcont.integrable_of_hasCompactSupport hc
  have h_bnd_int : Integrable (fun x : ℝ ↦ (-partialY V x 0) * Φ (x, 0)) volume :=
    hΦ_fst_cs (hVy.comp_continuous (continuous_id.prodMk continuous_const)
      fun x ↦ hU_sub ⟨trivial, le_rfl⟩).neg
  have h_W_int : Integrable (fun x : ℝ ↦ deriv W (V (x, 0)) * Φ (x, 0)) volume :=
    hΦ_fst_cs ((hW.continuous_deriv le_rfl).comp (hV1.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) fun x ↦ hU_sub ⟨trivial, le_rfl⟩))
  have hbulk := halfPlane_green_bulk hU (hH_sub_Hc.trans hU_sub) hV hΦ1 hΦ_supp hf1_int hf2_int
    hg1_int hg2_int h_bnd_int hibp_y
  have hΔ_zero : (∫ p in H, (partialX (fun q ↦ partialX V q.1 q.2) p.1 p.2 +
      partialY (fun q ↦ partialY V q.1 q.2) p.1 p.2) * Φ p) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ by rw [hΔV p.1 p.2 hp.2, zero_mul]
  rw [halfPlaneEnergyDeriv_def, hbulk, hΔ_zero, sub_zero, ← integral_add h_bnd_int h_W_int]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

/-- **Repaired Neumann boundary condition (`\eqref{boiled_down_prob}`):** if `V` is `C²` on an
open neighborhood of `ℝ × [0, ∞)` and harmonic on `ℝ × (0, ∞)`, `W` is `C¹`, and
`halfPlaneEnergyDeriv W V Φ = 0` for every `Φ ∈ C_c^∞(ℝ²)`, then
`∂_y V(x, 0) = +W'(V(x, 0))` for every `x : ℝ` (repairing the `-W'(v)` sign error on line 138). -/
theorem partialY_boundary_eq_deriv_potential_of_critical {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hU_sub : (univ : Set ℝ) ×ˢ Ici (0 : ℝ) ⊆ U) {W : ℝ → ℝ} (hW : ContDiff ℝ 1 W)
    {V : ℝ × ℝ → ℝ} (hV : ContDiffOn ℝ 2 V U)
    (hΔV : ∀ x y : ℝ, 0 < y →
      partialX (fun p : ℝ × ℝ ↦ partialX V p.1 p.2) x y +
        partialY (fun p : ℝ × ℝ ↦ partialY V p.1 p.2) x y = 0)
    (hcrit : ∀ Φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      halfPlaneEnergyDeriv W V Φ = 0) :
    ∀ x : ℝ, partialY V x 0 = deriv W (V (x, 0)) := by
  let b : ℝ → ℝ := fun x ↦ -partialY V x 0 + deriv W (V (x, 0))
  have hV1 := hV.of_le one_le_two
  have hb_cont : Continuous b :=
    ((continuousOn_partialY hU hV1).comp_continuous (continuous_id.prodMk continuous_const)
      fun x ↦ hU_sub ⟨trivial, le_rfl⟩).neg.add
      ((hW.continuous_deriv le_rfl).comp (hV1.continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const) fun x ↦ hU_sub ⟨trivial, le_rfl⟩))
  let η : ContDiffBump (0 : ℝ) := default
  have hη0 : η 0 = 1 := η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le)
  have hae : ∀ᵐ x : ℝ ∂volume, b x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hb_cont.locallyIntegrable
      fun φ hφ_diff hφ_supp ↦ ?_
    let Φ : ℝ × ℝ → ℝ := fun p ↦ φ p.1 * η p.2
    have hΦ_diff : ContDiff ℝ ∞ Φ :=
      (hφ_diff.comp contDiff_fst).mul (η.contDiff.comp contDiff_snd)
    have hΦ_supp : HasCompactSupport Φ :=
      HasCompactSupport.of_support_subset_isCompact
        (hφ_supp.isCompact.prod η.hasCompactSupport.isCompact) fun p hp ↦
        ⟨subset_tsupport φ (mul_ne_zero_iff.mp hp).1,
          subset_tsupport η (mul_ne_zero_iff.mp hp).2⟩
    have hbd := halfPlaneEnergyDeriv_eq_boundary_of_harmonic hU hU_sub hW hV hΔV hΦ_diff hΦ_supp
    rw [hcrit Φ hΦ_diff hΦ_supp] at hbd
    have heq : (∫ x : ℝ, φ x • b x) =
        ∫ x : ℝ, (-partialY V x 0 + deriv W (V (x, 0))) * Φ (x, 0) :=
      integral_congr_ae (.of_forall fun x ↦ by simp [Φ, hη0, b, smul_eq_mul, mul_comm])
    rw [heq, ← hbd]
  have hzero := Measure.eq_of_ae_eq hae hb_cont continuous_zero
  intro x; have hx := congrFun hzero x; dsimp only [b, Pi.zero_apply] at hx; linarith

/-- Any smooth test function vanishing along the boundary `y = 0` (such as
`Φ ∈ H_0^{1,2}(ℝ_+^2)`) gives `halfPlaneEnergyDeriv W V Φ = 0` automatically whenever `V` is
harmonic, regardless of the boundary condition or potential `W`. -/
theorem halfPlaneEnergyDeriv_eq_zero_of_harmonic_of_boundary_zero {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hU_sub : (univ : Set ℝ) ×ˢ Ici (0 : ℝ) ⊆ U) {W : ℝ → ℝ}
    (hW : ContDiff ℝ 1 W) {V : ℝ × ℝ → ℝ} (hV : ContDiffOn ℝ 2 V U)
    (hΔV : ∀ x y : ℝ, 0 < y →
      partialX (fun p : ℝ × ℝ ↦ partialX V p.1 p.2) x y +
        partialY (fun p : ℝ × ℝ ↦ partialY V p.1 p.2) x y = 0)
    {Φ : ℝ × ℝ → ℝ} (hΦ_diff : ContDiff ℝ ∞ Φ) (hΦ_supp : HasCompactSupport Φ)
    (hΦ0 : ∀ x : ℝ, Φ (x, 0) = 0) :
    halfPlaneEnergyDeriv W V Φ = 0 := by
  rw [halfPlaneEnergyDeriv_eq_boundary_of_harmonic hU hU_sub hW hV hΔV hΦ_diff hΦ_supp]
  simp [hΦ0]

/-- Explicit witness demonstrating why `Φ ∈ H_0^{1,2}(ℝ_+^2)` (vanishing on `y = 0`) cannot detect
the Neumann boundary condition: `V(x, y) = y` with `W = 0` is smooth and harmonic on `ℝ × [0, ∞)`
and has `halfPlaneEnergyDeriv 0 V Φ = 0` for all `Φ ∈ C_c^∞(ℝ²)` vanishing on `y = 0`, yet
`∂_y V(x, 0) = 1 ≠ ±W'(V(x, 0)) = 0`. -/
theorem exists_harmonic_critical_interior_ne_neumann_boundary :
    ∃ (W : ℝ → ℝ) (V : ℝ × ℝ → ℝ),
      ContDiff ℝ 1 W ∧ ContDiff ℝ 2 V ∧
      (∀ x y : ℝ, 0 < y →
        partialX (fun p : ℝ × ℝ ↦ partialX V p.1 p.2) x y +
          partialY (fun p : ℝ × ℝ ↦ partialY V p.1 p.2) x y = 0) ∧
      (∀ Φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ → (∀ x : ℝ, Φ (x, 0) = 0) →
        halfPlaneEnergyDeriv W V Φ = 0) ∧
      (∀ x : ℝ, partialY V x 0 ≠ deriv W (V (x, 0)) ∧
        partialY V x 0 ≠ -deriv W (V (x, 0))) := by
  have hΔ : ∀ x y : ℝ, 0 < y →
      partialX (fun p : ℝ × ℝ ↦ partialX (fun q : ℝ × ℝ ↦ q.2) p.1 p.2) x y +
        partialY (fun p : ℝ × ℝ ↦ partialY (fun q : ℝ × ℝ ↦ q.2) p.1 p.2) x y = 0 := by
    intro x y _
    have hpx : (fun p : ℝ × ℝ ↦ partialX (fun q : ℝ × ℝ ↦ q.2) p.1 p.2) = 0 := by
      ext p; simp [partialX_def]
    have hpy : (fun p : ℝ × ℝ ↦ partialY (fun q : ℝ × ℝ ↦ q.2) p.1 p.2) = fun _ ↦ 1 := by
      ext p; simp [partialY_def]
    rw [hpx, hpy]; simp
  refine ⟨0, fun p : ℝ × ℝ ↦ p.2, contDiff_const, contDiff_snd, hΔ, ?_, ?_⟩
  · intro Φ hΦ_diff hΦ_supp hΦ0
    exact halfPlaneEnergyDeriv_eq_zero_of_harmonic_of_boundary_zero isOpen_univ (subset_univ _)
      contDiff_const contDiff_snd.contDiffOn hΔ hΦ_diff hΦ_supp hΦ0
  · intro x; have hpy : partialY (fun q : ℝ × ℝ ↦ q.2) x 0 = 1 := by simp [partialY_def]
    rw [hpy]; simp

end InteriorAndBoundary

end Papers.arxiv_2205_04084
