/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Hu, Zhengce Zhang, "Liouville--type
   Theorems for Steady MHD and Hall--MHD Equations in $\R^2 \times \T$", arXiv:2212.05809,
   https://arxiv.org/abs/2212.05809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05809.CutoffEnergyIdentity
public import Papers.arxiv_2212_05809.Cylindrical
public import Papers.arxiv_2212_05809.EnergyFluxBounds
public import Papers.arxiv_2212_05809.EnergyFluxCase3
public import Papers.arxiv_2212_05809.PressureCase1
public import Papers.arxiv_2212_05809.PressureCase2
public import Papers.arxiv_2212_05809.PressureCase3
public import Papers.arxiv_2212_05809.SaintVenantODE

/-!
# Liouville-Type Theorems for Steady MHD and Hall--MHD Equations in `ℝ² × 𝕋`

Formalizes Theorem 1.1 of Wentao Hu and Zhengce Zhang
(`arXiv:2212.05809`), establishing that any smooth bounded `x₃`-periodic solution `(u, b, p)` to
the unified stationary incompressible MHD / Hall--MHD system `\eqref{eq: MHD_Hall-MHD}` in
`ℝ² × 𝕋` whose local Dirichlet integral satisfies the polynomial growth bound
`∫_0^1 ∫_{|x'| ≤ R} (|∇u|² + |∇b|²) dx ≤ C R^α` (`\eqref{eq: |Du|2+|Db|2<=Ralpha}`) must be
constant provided:
1. `(u^θ, b^θ)` are axisymmetric; or
2. `(u^r, b^r)` are axisymmetric; or
3. `(r u^r, r b^r)` are uniformly bounded.

Moreover, in cases (1) and (2), the constant vectors have the purely axial form
`u = (0, 0, c₁)` and `b = (0, 0, c₂)`.

## Main declarations

* `Papers.arxiv_2212_05809.liouville_hallMHD_slab_case1`,
  `Papers.arxiv_2212_05809.liouville_hallMHD_slab_case2`,
  `Papers.arxiv_2212_05809.liouville_hallMHD_slab_case3`:
  the three individual cases (i), (ii), (iii) of Theorem 1.1.
* `Papers.arxiv_2212_05809.liouville_hallMHD_slab`:
  full Theorem 1.1 for `\eqref{eq: MHD_Hall-MHD}`.
* `Papers.arxiv_2212_05809.liouville_MHD_slab`:
  specialization of Theorem 1.1 to the stationary MHD system (`δ = 0`, `\eqref{eq: MHD}`).
* `Papers.arxiv_2212_05809.liouville_navierStokes_slab`:
  specialization of Theorem 1.1 to the stationary Navier--Stokes system (`δ = 0, b = 0`,
  `\eqref{eq: NS}`).
* `Papers.arxiv_2212_05809.exists_nontrivial_stationaryHallMHDSolution_slab`:
  explicit non-vacuity witness showing that nonzero axial flows `(0, 0, c₁)` and `(0, 0, c₂)`
  jointly satisfy all hypotheses of Theorem 1.1 for every `δ : ℝ`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809):
* Theorem 1.1 (`\label{thm: Liouville}`, lines 193--209) and Section 3:
  `liouville_hallMHD_slab`, `liouville_hallMHD_slab_case1`, `liouville_hallMHD_slab_case2`,
  `liouville_hallMHD_slab_case3`.
* Stationary MHD (`\eqref{eq: MHD}`, line 89) and Navier--Stokes (`\eqref{eq: NS}`, line 111)
  specializations: `liouville_MHD_slab`, `liouville_navierStokes_slab`.

## Formalization Notes

None (the two intermediate proof steps in Section 3.3 are repaired upstream in `PoincareCase3.lean`
and `EnergyFluxCase3.lean` without altering any hypothesis or conclusion of Theorem 1.1).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set
open scoped ContDiff

section Liouville

private lemma weightedDirichletEnergy_nonneg
    (u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    0 ≤ weightedDirichletEnergy u b R :=
  integral_nonneg fun x ↦
    mul_nonneg (add_nonneg (gradNormSq3_nonneg u x) (gradNormSq3_nonneg b x))
      (radialCutoff_nonneg _ _)

private lemma annulusDirichletEnergy_nonneg
    (u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    0 ≤ annulusDirichletEnergy u b R :=
  integral_nonneg fun x ↦ add_nonneg (gradNormSq3_nonneg u x) (gradNormSq3_nonneg b x)

private lemma weightedDirichletEnergy_le_of_flux_bounds {δ : ℝ}
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsStationaryHallMHDSolution δ u b p) {R : ℝ} (hR : 2 ≤ R)
    {B₁ B₂ B₃ B₄ B₅ B₆ : ℝ}
    (h₁ : |energyFluxI1 u R| ≤ B₁) (h₂ : |energyFluxI2 u b R| ≤ B₂)
    (h₃ : |energyFluxI3 u p 0 R| ≤ B₃) (h₄ : |energyFluxI4 u b R| ≤ B₄)
    (h₅ : |energyFluxI5 b R| ≤ B₅) (h₆ : |energyFluxI6 δ b R| ≤ B₆) :
    weightedDirichletEnergy u b R ≤ B₁ + B₂ + B₃ + B₄ + B₅ + B₆ := by
  have hid := cutoff_energy_identity hsol 0 hR
  linarith [le_abs_self (energyFluxI1 u R), le_abs_self (energyFluxI2 u b R),
    le_abs_self (energyFluxI3 u p 0 R), le_abs_self (energyFluxI4 u b R),
    le_abs_self (energyFluxI5 b R), le_abs_self (energyFluxI6 δ b R)]

private lemma weightedDirichletEnergy_eq_zero_case1 {δ α : ℝ}
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsStationaryHallMHDSolution δ u b p)
    (hgrowth : HasPolyDirichletGrowth u b α)
    (haxi_u : IsAxisymmetricCylComp (cylSwirlComp u))
    (haxi_b : IsAxisymmetricCylComp (cylSwirlComp b)) :
    ∀ R : ℝ, 2 ≤ R → weightedDirichletEnergy u b R = 0 := by
  have ⟨hu, hb, _, hu_bdd, hb_bdd, hper_u, hper_b, _, _, hdiv⟩ := hsol
  obtain ⟨C₀, hC₀, hpoly0⟩ := hgrowth
  obtain ⟨K₁, K₅, K₆, hK₁, hK₅, hK₆, h156⟩ := energyFlux_I1_I5_I6_le (δ := δ) hu hb hu_bdd hb_bdd
  obtain ⟨K₂, K₄, hK₂, hK₄, h24⟩ :=
    energyFlux_I2_I4_axisym_le hu hb hu_bdd hb_bdd hper_u hper_b hdiv
      (Or.inl haxi_u) (Or.inl haxi_b)
  obtain ⟨K₃₁, K₃₂, hK₃₁, hK₃₂, h3⟩ := pressure_flux_I3_case1_le hsol haxi_u 0
  refine saintVenant_polyGrowth_eq_zero (C₁ := K₃₂) (C₂ := K₁ + K₂ + K₃₁ + K₄ + K₅ + K₆)
    (C₀ := C₀) (α := α) hK₃₂ (by positivity) hC₀
    (fun R _ ↦ weightedDirichletEnergy_nonneg u b R)
    (fun R _ ↦ annulusDirichletEnergy_nonneg u b R)
    (fun R hR ↦ hasDerivAt_weightedDirichletEnergy hu hb (by linarith))
    (fun R hR ↦ annulusDirichletEnergy_le_weighted_add_two hu hb (by linarith))
    (fun R hR ↦ ?_)
    (fun R hR ↦ (weightedDirichletEnergy_le_localDirichletIntegral hu hb (by linarith)).trans
      (hpoly0 R (by linarith)))
  obtain ⟨b1, b5, b6⟩ := h156 R hR
  obtain ⟨b2, b4⟩ := h24 R hR
  refine (weightedDirichletEnergy_le_of_flux_bounds hsol hR b1 b2 (h3 R hR) b4 b5 b6).trans_eq ?_
  ring

private lemma weightedDirichletEnergy_eq_zero_case2 {δ : ℝ}
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsStationaryHallMHDSolution δ u b p)
    (haxi_u : IsAxisymmetricCylComp (cylRadialComp u))
    (haxi_b : IsAxisymmetricCylComp (cylRadialComp b)) :
    ∀ R : ℝ, 2 ≤ R → weightedDirichletEnergy u b R = 0 := by
  have ⟨hu, hb, _, hu_bdd, hb_bdd, hper_u, hper_b, _, _, hdiv⟩ := hsol
  obtain ⟨K₁, K₅, K₆, hK₁, hK₅, hK₆, h156⟩ := energyFlux_I1_I5_I6_le (δ := δ) hu hb hu_bdd hb_bdd
  obtain ⟨K₂, K₄, hK₂, hK₄, h24⟩ :=
    energyFlux_I2_I4_axisym_le hu hb hu_bdd hb_bdd hper_u hper_b hdiv
      (Or.inr haxi_u) (Or.inr haxi_b)
  obtain ⟨K₃, hK₃, h3⟩ := pressure_flux_I3_case2_le hsol haxi_u haxi_b 0
  refine saintVenant_sublinear_eq_zero (C := K₁ + K₂ + K₃ + K₄ + K₅ + K₆) (by positivity)
    (fun R _ ↦ weightedDirichletEnergy_nonneg u b R)
    (fun R _ ↦ annulusDirichletEnergy_nonneg u b R)
    (fun R hR ↦ hasDerivAt_weightedDirichletEnergy hu hb (by linarith))
    fun R hR ↦ ?_
  obtain ⟨b1, b5, b6⟩ := h156 R hR
  obtain ⟨b2, b4⟩ := h24 R hR
  refine (weightedDirichletEnergy_le_of_flux_bounds hsol hR b1 b2 (h3 R hR) b4 b5 b6).trans_eq ?_
  ring

private lemma weightedDirichletEnergy_eq_zero_case3 {δ : ℝ}
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsStationaryHallMHDSolution δ u b p)
    (hwt_u : IsBoundedRadialWeighted (cylRadialComp u))
    (hwt_b : IsBoundedRadialWeighted (cylRadialComp b)) :
    ∀ R : ℝ, 2 ≤ R → weightedDirichletEnergy u b R = 0 := by
  have ⟨hu, hb, _, hu_bdd, hb_bdd, hper_u, hper_b, _, _, hdiv⟩ := hsol
  obtain ⟨K₁, K₅, K₆, hK₁, hK₅, hK₆, h156⟩ := energyFlux_I1_I5_I6_le (δ := δ) hu hb hu_bdd hb_bdd
  obtain ⟨K₂, K₄, hK₂, hK₄, h24⟩ :=
    energyFlux_I2_I4_case3_le hu hb hu_bdd hb_bdd hper_u hper_b hdiv hwt_u hwt_b
  obtain ⟨K₃₁, K₃₂, hK₃₁, hK₃₂, h3⟩ := pressure_flux_I3_case3_le hsol hwt_u hwt_b 0
  refine saintVenant_sublinear_add_inv_eq_zero (C₁ := K₁ + K₂ + K₃₁ + K₄ + K₅ + K₆)
    (C₂ := K₃₂) (by positivity) hK₃₂
    (fun R _ ↦ weightedDirichletEnergy_nonneg u b R)
    (fun R _ ↦ annulusDirichletEnergy_nonneg u b R)
    (fun R hR ↦ hasDerivAt_weightedDirichletEnergy hu hb (by linarith))
    fun R hR ↦ ?_
  obtain ⟨b1, b5, b6⟩ := h156 R hR
  obtain ⟨b2, b4⟩ := h24 R hR
  refine (weightedDirichletEnergy_le_of_flux_bounds hsol hR b1 b2 (h3 R hR) b4 b5 b6).trans_eq ?_
  ring

/-- **Theorem 1.1(i)**:
if `(u, b, p)` is a smooth bounded `x₃`-periodic solution to `\eqref{eq: MHD_Hall-MHD}` in
`ℝ² × 𝕋` with polynomial local Dirichlet energy growth and axisymmetric swirl components
`(u^θ, b^θ)`, then `u(x) = (0, 0, c₁)` and `b(x) = (0, 0, c₂)` for some constants
`c₁, c₂ : ℝ`. -/
theorem liouville_hallMHD_slab_case1 {δ α : ℝ}
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsStationaryHallMHDSolution δ u b p)
    (hgrowth : HasPolyDirichletGrowth u b α)
    (haxi_u : IsAxisymmetricCylComp (cylSwirlComp u))
    (haxi_b : IsAxisymmetricCylComp (cylSwirlComp b)) :
    ∃ c₁ c₂ : ℝ,
      (∀ x : EuclideanSpace ℝ (Fin 3), u x = vec3 0 0 c₁) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), b x = vec3 0 0 c₂) := by
  have hY := weightedDirichletEnergy_eq_zero_case1 hsol hgrowth haxi_u haxi_b
  obtain ⟨hu, hb, _, _, _, hper_u, hper_b, _, _, _⟩ := hsol
  have hgn := gradNormSq3_eq_zero_of_weightedDirichletEnergy_eq_zero hu hb hper_u hper_b hY
  obtain ⟨c₁, hc₁⟩ := const_field_axial_of_axisymmetric_swirl hu (fun x ↦ (hgn x).1) haxi_u
  obtain ⟨c₂, hc₂⟩ := const_field_axial_of_axisymmetric_swirl hb (fun x ↦ (hgn x).2) haxi_b
  exact ⟨c₁, c₂, hc₁, hc₂⟩

/-- **Theorem 1.1(ii)**:
if `(u, b, p)` is a smooth bounded `x₃`-periodic solution to `\eqref{eq: MHD_Hall-MHD}` in
`ℝ² × 𝕋` with axisymmetric radial components `(u^r, b^r)`, then `u(x) = (0, 0, c₁)` and
`b(x) = (0, 0, c₂)` for some constants `c₁, c₂ : ℝ`. -/
theorem liouville_hallMHD_slab_case2 {δ : ℝ}
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsStationaryHallMHDSolution δ u b p)
    (haxi_u : IsAxisymmetricCylComp (cylRadialComp u))
    (haxi_b : IsAxisymmetricCylComp (cylRadialComp b)) :
    ∃ c₁ c₂ : ℝ,
      (∀ x : EuclideanSpace ℝ (Fin 3), u x = vec3 0 0 c₁) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), b x = vec3 0 0 c₂) := by
  have hY := weightedDirichletEnergy_eq_zero_case2 hsol haxi_u haxi_b
  obtain ⟨hu, hb, _, _, _, hper_u, hper_b, _, _, _⟩ := hsol
  have hgn := gradNormSq3_eq_zero_of_weightedDirichletEnergy_eq_zero hu hb hper_u hper_b hY
  obtain ⟨c₁, hc₁⟩ := const_field_axial_of_axisymmetric_radial hu (fun x ↦ (hgn x).1) haxi_u
  obtain ⟨c₂, hc₂⟩ := const_field_axial_of_axisymmetric_radial hb (fun x ↦ (hgn x).2) haxi_b
  exact ⟨c₁, c₂, hc₁, hc₂⟩

/-- **Theorem 1.1(iii)**:
if `(u, b, p)` is a smooth bounded `x₃`-periodic solution to `\eqref{eq: MHD_Hall-MHD}` in
`ℝ² × 𝕋` with `(r u^r, r b^r)` uniformly bounded, then `u` and `b` are constant vectors. -/
theorem liouville_hallMHD_slab_case3 {δ : ℝ}
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsStationaryHallMHDSolution δ u b p)
    (hwt_u : IsBoundedRadialWeighted (cylRadialComp u))
    (hwt_b : IsBoundedRadialWeighted (cylRadialComp b)) :
    ∃ u₀ b₀ : EuclideanSpace ℝ (Fin 3),
      (∀ x : EuclideanSpace ℝ (Fin 3), u x = u₀) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), b x = b₀) := by
  have hY := weightedDirichletEnergy_eq_zero_case3 hsol hwt_u hwt_b
  obtain ⟨hu, hb, _, _, _, hper_u, hper_b, _, _, _⟩ := hsol
  have hgn := gradNormSq3_eq_zero_of_weightedDirichletEnergy_eq_zero hu hb hper_u hper_b hY
  obtain ⟨u₀, hu₀⟩ := const_field_of_gradNormSq3_eq_zero hu (fun x ↦ (hgn x).1)
  obtain ⟨b₀, hb₀⟩ := const_field_of_gradNormSq3_eq_zero hb (fun x ↦ (hgn x).2)
  exact ⟨u₀, b₀, hu₀, hb₀⟩

/-- **Main Theorem 1.1 (`\label{thm: Liouville}` of `arXiv:2212.05809`)**:
let `(u, b, p)` be a smooth bounded `x₃`-periodic solution to the unified stationary
MHD / Hall--MHD system `\eqref{eq: MHD_Hall-MHD}` in `ℝ² × 𝕋` whose local Dirichlet integral
satisfies `∫_0^1 ∫_{|x'| ≤ R} (|∇u|² + |∇b|²) dx ≤ C R^α` (`\eqref{eq: |Du|2+|Db|2<=Ralpha}`).
If either (i) `(u^θ, b^θ)` are axisymmetric, (ii) `(u^r, b^r)` are axisymmetric, or
(iii) `(r u^r, r b^r)` are uniformly bounded, then `u` and `b` are constant vectors; moreover,
in cases (i) and (ii), `u = (0, 0, c₁)` and `b = (0, 0, c₂)`. -/
theorem liouville_hallMHD_slab {δ α : ℝ}
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsStationaryHallMHDSolution δ u b p)
    (hgrowth : HasPolyDirichletGrowth u b α)
    (hcase :
      (IsAxisymmetricCylComp (cylSwirlComp u) ∧ IsAxisymmetricCylComp (cylSwirlComp b)) ∨
      (IsAxisymmetricCylComp (cylRadialComp u) ∧ IsAxisymmetricCylComp (cylRadialComp b)) ∨
      (IsBoundedRadialWeighted (cylRadialComp u) ∧ IsBoundedRadialWeighted (cylRadialComp b))) :
    (∃ u₀ b₀ : EuclideanSpace ℝ (Fin 3),
        (∀ x : EuclideanSpace ℝ (Fin 3), u x = u₀) ∧
        (∀ x : EuclideanSpace ℝ (Fin 3), b x = b₀)) ∧
      (((IsAxisymmetricCylComp (cylSwirlComp u) ∧ IsAxisymmetricCylComp (cylSwirlComp b)) ∨
        (IsAxisymmetricCylComp (cylRadialComp u) ∧ IsAxisymmetricCylComp (cylRadialComp b))) →
        ∃ c₁ c₂ : ℝ,
          (∀ x : EuclideanSpace ℝ (Fin 3), u x = vec3 0 0 c₁) ∧
          (∀ x : EuclideanSpace ℝ (Fin 3), b x = vec3 0 0 c₂)) := by
  have haxial :
      ((IsAxisymmetricCylComp (cylSwirlComp u) ∧ IsAxisymmetricCylComp (cylSwirlComp b)) ∨
        (IsAxisymmetricCylComp (cylRadialComp u) ∧ IsAxisymmetricCylComp (cylRadialComp b))) →
      ∃ c₁ c₂ : ℝ,
        (∀ x : EuclideanSpace ℝ (Fin 3), u x = vec3 0 0 c₁) ∧
        (∀ x : EuclideanSpace ℝ (Fin 3), b x = vec3 0 0 c₂) := by
    rintro (⟨hu_ax, hb_ax⟩ | ⟨hu_ax, hb_ax⟩)
    · exact liouville_hallMHD_slab_case1 hsol hgrowth hu_ax hb_ax
    · exact liouville_hallMHD_slab_case2 hsol hu_ax hb_ax
  refine ⟨?_, haxial⟩
  rcases hcase with h12 | h3
  · obtain ⟨c₁, c₂, hc₁, hc₂⟩ := haxial (Or.inl h12)
    exact ⟨vec3 0 0 c₁, vec3 0 0 c₂, hc₁, hc₂⟩
  · rcases h3 with h2 | h3
    · obtain ⟨c₁, c₂, hc₁, hc₂⟩ := haxial (Or.inr h2)
      exact ⟨vec3 0 0 c₁, vec3 0 0 c₂, hc₁, hc₂⟩
    · exact liouville_hallMHD_slab_case3 hsol h3.1 h3.2

/-- **Stationary MHD specialization (`δ = 0`, `\eqref{eq: MHD}`) of Theorem 1.1**:
any smooth bounded `x₃`-periodic solution `(u, b, p)` to `\eqref{eq: MHD}` in `ℝ² × 𝕋` with
polynomial local Dirichlet integral growth is constant under any of conditions (i)--(iii), and
takes the axial form `u = (0, 0, c₁)`, `b = (0, 0, c₂)` in cases (i) and (ii). -/
theorem liouville_MHD_slab {α : ℝ}
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsStationaryMHDSolution u b p)
    (hgrowth : HasPolyDirichletGrowth u b α)
    (hcase :
      (IsAxisymmetricCylComp (cylSwirlComp u) ∧ IsAxisymmetricCylComp (cylSwirlComp b)) ∨
      (IsAxisymmetricCylComp (cylRadialComp u) ∧ IsAxisymmetricCylComp (cylRadialComp b)) ∨
      (IsBoundedRadialWeighted (cylRadialComp u) ∧ IsBoundedRadialWeighted (cylRadialComp b))) :
    (∃ u₀ b₀ : EuclideanSpace ℝ (Fin 3),
        (∀ x : EuclideanSpace ℝ (Fin 3), u x = u₀) ∧
        (∀ x : EuclideanSpace ℝ (Fin 3), b x = b₀)) ∧
      (((IsAxisymmetricCylComp (cylSwirlComp u) ∧ IsAxisymmetricCylComp (cylSwirlComp b)) ∨
        (IsAxisymmetricCylComp (cylRadialComp u) ∧ IsAxisymmetricCylComp (cylRadialComp b))) →
        ∃ c₁ c₂ : ℝ,
          (∀ x : EuclideanSpace ℝ (Fin 3), u x = vec3 0 0 c₁) ∧
          (∀ x : EuclideanSpace ℝ (Fin 3), b x = vec3 0 0 c₂)) :=
  liouville_hallMHD_slab hsol hgrowth hcase

/-- **Stationary Navier--Stokes specialization (`δ = 0, b = 0`, `\eqref{eq: NS}`) of Theorem 1.1**:
any smooth bounded `x₃`-periodic solution `(u, p)` to `\eqref{eq: NS}` in `ℝ² × 𝕋` with
polynomial local Dirichlet integral growth is constant when `u^θ` is axisymmetric, `u^r` is
axisymmetric, or `r u^r` is bounded, and takes the form `u = (0, 0, c)` in the first two
cases. -/
theorem liouville_navierStokes_slab {α : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsStationaryNavierStokesSolution u p)
    (hgrowth : HasPolyDirichletGrowth u 0 α)
    (hcase :
      IsAxisymmetricCylComp (cylSwirlComp u) ∨
      IsAxisymmetricCylComp (cylRadialComp u) ∨
      IsBoundedRadialWeighted (cylRadialComp u)) :
    (∃ u₀ : EuclideanSpace ℝ (Fin 3), ∀ x : EuclideanSpace ℝ (Fin 3), u x = u₀) ∧
      ((IsAxisymmetricCylComp (cylSwirlComp u) ∨ IsAxisymmetricCylComp (cylRadialComp u)) →
        ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), u x = vec3 0 0 c) := by
  have hb_swirl : IsAxisymmetricCylComp (cylSwirlComp 0) := fun r _ θ₁ θ₂ z ↦ by
    simp [cylSwirlComp_def]
  have hb_rad : IsAxisymmetricCylComp (cylRadialComp 0) := fun r _ θ₁ θ₂ z ↦ by
    simp [cylRadialComp_def]
  have hb_wt : IsBoundedRadialWeighted (cylRadialComp 0) :=
    ⟨0, le_rfl, fun r _ θ z ↦ by simp [cylRadialComp_def]⟩
  have hcase' :
      (IsAxisymmetricCylComp (cylSwirlComp u) ∧ IsAxisymmetricCylComp (cylSwirlComp 0)) ∨
      (IsAxisymmetricCylComp (cylRadialComp u) ∧ IsAxisymmetricCylComp (cylRadialComp 0)) ∨
      (IsBoundedRadialWeighted (cylRadialComp u) ∧ IsBoundedRadialWeighted (cylRadialComp 0)) := by
    rcases hcase with h1 | h2 | h3
    · exact Or.inl ⟨h1, hb_swirl⟩
    · exact Or.inr (Or.inl ⟨h2, hb_rad⟩)
    · exact Or.inr (Or.inr ⟨h3, hb_wt⟩)
  obtain ⟨⟨u₀, _, hu₀, _⟩, hax⟩ := liouville_hallMHD_slab hsol hgrowth hcase'
  refine ⟨⟨u₀, hu₀⟩, fun h12 ↦ ?_⟩
  have h12' :
      (IsAxisymmetricCylComp (cylSwirlComp u) ∧ IsAxisymmetricCylComp (cylSwirlComp 0)) ∨
      (IsAxisymmetricCylComp (cylRadialComp u) ∧ IsAxisymmetricCylComp (cylRadialComp 0)) := by
    rcases h12 with h1 | h2
    · exact Or.inl ⟨h1, hb_swirl⟩
    · exact Or.inr ⟨h2, hb_rad⟩
  obtain ⟨c, _, hc, _⟩ := hax h12'
  exact ⟨c, hc⟩

/-- **Non-vacuity witness for Theorem 1.1**:
for any `δ c₁ c₂ p₀ : ℝ`, the uniform axial velocity and magnetic fields
`u(x) = (0, 0, c₁)`, `b(x) = (0, 0, c₂)` with constant pressure `p(x) = p₀` jointly satisfy
every hypothesis of `liouville_hallMHD_slab` (`IsStationaryHallMHDSolution`, polynomial local
Dirichlet integral growth, axisymmetry of `(u^θ, b^θ)` and `(u^r, b^r)`, and boundedness of
`(r u^r, r b^r)`). -/
theorem exists_nontrivial_stationaryHallMHDSolution_slab (δ c₁ c₂ p₀ : ℝ) :
    ∃ (u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : EuclideanSpace ℝ (Fin 3) → ℝ),
      u 0 = vec3 0 0 c₁ ∧ b 0 = vec3 0 0 c₂ ∧
      IsStationaryHallMHDSolution δ u b p ∧
      HasPolyDirichletGrowth u b 1 ∧
      IsAxisymmetricCylComp (cylSwirlComp u) ∧
      IsAxisymmetricCylComp (cylSwirlComp b) ∧
      IsAxisymmetricCylComp (cylRadialComp u) ∧
      IsAxisymmetricCylComp (cylRadialComp b) ∧
      IsBoundedRadialWeighted (cylRadialComp u) ∧
      IsBoundedRadialWeighted (cylRadialComp b) := by
  let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ vec3 0 0 c₁
  let b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ vec3 0 0 c₂
  let p : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ p₀
  have hpd_const_vec : ∀ (v₀ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3)
      (x : EuclideanSpace ℝ (Fin 3)), vecPartialDeriv i (fun _ ↦ v₀) x = 0 := fun v₀ i x ↦ by
    simp [vecPartialDeriv_def]
  have hpd_const_scalar : ∀ (a₀ : ℝ) (i : Fin 3),
      partialDeriv i (fun _ ↦ a₀) = fun _ ↦ 0 := fun a₀ i ↦ funext fun x ↦ by
    simp [partialDeriv_def]
  have hcurl_b : ∀ x, curl3 b x = 0 := fun x ↦ by
    ext k; fin_cases k <;> simp [curl3_def, b, hpd_const_scalar]
  have hcross_b : ∀ x, cross3 (curl3 b x) (b x) = 0 := fun x ↦ by
    rw [hcurl_b]
    ext k; fin_cases k <;> simp [cross3_def, vec3_apply]
  have hhall_b : ∀ x, curl3 (fun y ↦ cross3 (curl3 b y) (b y)) x = 0 := fun x ↦ by
    have heq : (fun y ↦ cross3 (curl3 b y) (b y)) = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3)) :=
      funext hcross_b
    rw [heq]
    ext k; fin_cases k <;> simp [curl3_def, hpd_const_scalar]
  have hgn_u : ∀ x, gradNormSq3 u x = 0 := fun x ↦ by
    simp [gradNormSq3_def, u, hpd_const_vec]
  have hgn_b : ∀ x, gradNormSq3 b x = 0 := fun x ↦ by
    simp [gradNormSq3_def, b, hpd_const_vec]
  refine ⟨u, b, p, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨contDiff_const, contDiff_const, contDiff_const,
      Bornology.isBounded_singleton.subset Set.range_const_subset,
      Bornology.isBounded_singleton.subset Set.range_const_subset,
      fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
      fun x ↦ by
        ext k; fin_cases k <;>
          simp [convective3_def, gradient3_def, vecLaplacian3_def, laplacian3_def,
            u, b, p, hpd_const_vec, hpd_const_scalar],
      fun x ↦ by
        rw [hhall_b, smul_zero]
        ext k; fin_cases k <;>
          simp [convective3_def, vecLaplacian3_def, laplacian3_def,
            u, b, hpd_const_vec, hpd_const_scalar],
      fun x ↦ ⟨by simp [divergence3_def, u, hpd_const_vec],
        by simp [divergence3_def, b, hpd_const_vec]⟩⟩
  · refine ⟨1, zero_lt_one, fun R hR ↦ ?_⟩
    rw [localDirichletIntegral_def,
      show (∫ x in slabDisk R, (gradNormSq3 u x + gradNormSq3 b x)) = 0 by
        simp [hgn_u, hgn_b]]
    positivity
  · exact fun r _ θ₁ θ₂ z ↦ by simp [cylSwirlComp_def, u, vec3_zero, vec3_one]
  · exact fun r _ θ₁ θ₂ z ↦ by simp [cylSwirlComp_def, b, vec3_zero, vec3_one]
  · exact fun r _ θ₁ θ₂ z ↦ by simp [cylRadialComp_def, u, vec3_zero, vec3_one]
  · exact fun r _ θ₁ θ₂ z ↦ by simp [cylRadialComp_def, b, vec3_zero, vec3_one]
  · exact ⟨0, le_rfl, fun r _ θ z ↦ by simp [cylRadialComp_def, u, vec3_zero, vec3_one]⟩
  · exact ⟨0, le_rfl, fun r _ θ z ↦ by simp [cylRadialComp_def, b, vec3_zero, vec3_one]⟩

end Liouville

end Papers.arxiv_2212_05809
