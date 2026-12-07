module

/- Source paper attribution (adapted work):
   Adapted from: Valeria Giunta, Thomas Hillen, Mark A. Lewis, and Jonathan R. Potts,
   "Detecting minimum energy states and multi-stability in nonlocal advection-diffusion
   models for interacting species", arXiv:2206.07398 (v2),
   https://arxiv.org/abs/2206.07398. Copyright (c) 2022 Valeria Giunta, Thomas Hillen,
   Mark A. Lewis, and Jonathan R. Potts; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2206_07398.TorusCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Multi-Species Nonlocal Advection-Diffusion Model and Linear Stability Analysis

Formalization of Section 1 (`ems_giuntaetal.tex` line 180), Section 1.1,
and Section 2 of Giunta, Hillen, Lewis, and Potts
(`arXiv:2206.07398v2`), re-exporting `TorusCalculus`.

## Main declarations

- **Advection-diffusion PDE, mass conservation, and homogeneous steady states**:
  `advectionDiffusionRHS`, `speciesPotential`, `advectionDiffusionRHS_eq_div_log_flux`,
  `IsSteadyState`, `IsClassicalTrajectory`, `IsPositiveClassicalTrajectory`,
  `speciesMass`, `hasDerivWithinAt_speciesMass_zero`, `speciesMass_eq_initial`,
  `homogeneousState`, `isSteadyState_homogeneousState`.
- **Linear stability analysis**:
  `waveVector`, `kernelFourier`, `dispersionMatrix`,
  `linearized_fourier_mode_apply`, `isSymm_dispersionMatrix`,
  `eigenvalue_im_eq_zero_of_isSymm`, `eigenvalue_im_eq_zero_of_pos_of_isSymm`,
  `dispersionCharPoly2`, `dispersionDiscriminant2`, `dispersionEigenvaluePlus`,
  `dispersionEigenvalueMinus`, `dispersionDiscriminant2_nonneg`,
  `aeval_charpoly_dispersionMatrix_iff`, `dispersionEigenvaluePlus_pos_iff`,
  `dispersionEigenvaluePlus_neg_iff_local`.

## Source correspondence

- `ems_giuntaetal.tex` (`arXiv:2206.07398v2`):
  - Section 1 (PDE system on line 180), Section 1.1 (lines 200–231).
  - Section 2 (lines 233–310: mass conservation on line 242, homogeneous steady state on
    line 246, Fourier perturbation ansatz on line 250, dispersion matrix on line 262, two-species
    characteristic polynomial and eigenvalues on lines 296–304, and Turing instability condition on
    line 307).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_07398

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators Real Matrix

/-! ### 4. Multi-Species Nonlocal Advection-Diffusion PDE, Mass Conservation, and Steady States -/

section PDESystem

/-- Right-hand side of the nonlocal advection-diffusion PDE system (Section 1,
`ems_giuntaetal.tex` line 180):
$D_i \Delta u_i + \nabla \cdot \left(u_i \sum_{j=1}^N \gamma_{ij} \nabla (K \ast u_j)\right)$. -/
def advectionDiffusionRHS {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    (u : Fin N → PeriodicTorus L → ℝ) (i : Fin N) (x : PeriodicTorus L) : ℝ :=
  D i * torusLaplacian (u i) x +
    torusDiv (fun y ↦ u i y • ∑ j : Fin N, γ i j • torusGrad (torusConv K (u j)) y) x

/-- Definitional formula for `advectionDiffusionRHS`. -/
theorem advectionDiffusionRHS_def {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    (u : Fin N → PeriodicTorus L → ℝ) (i : Fin N) (x : PeriodicTorus L) :
    advectionDiffusionRHS D γ K u i x =
      D i * torusLaplacian (u i) x +
        torusDiv (fun y ↦ u i y • ∑ j : Fin N, γ i j • torusGrad (torusConv K (u j)) y) x := by
  rfl

/-- Log-interaction chemical potential (Section 3, `ems_giuntaetal.tex` line 322):
$\mu_i[u](x) = D_i \ln u_i(x) + \sum_{j=1}^N \gamma_{ij} (K \ast u_j)(x)$. -/
def speciesPotential {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    (u : Fin N → PeriodicTorus L → ℝ) (i : Fin N) (x : PeriodicTorus L) : ℝ :=
  D i * Real.log (u i x) + ∑ j : Fin N, γ i j * torusConv K (u j) x

/-- Definitional formula for `speciesPotential`. -/
theorem speciesPotential_def {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    (u : Fin N → PeriodicTorus L → ℝ) (i : Fin N) (x : PeriodicTorus L) :
    speciesPotential D γ K u i x =
      D i * Real.log (u i x) + ∑ j : Fin N, γ i j * torusConv K (u j) x := by rfl

/-- Equivalence between the two forms of the PDE right-hand side (Section 1, line 180, and
Section 3, line 322 of `ems_giuntaetal.tex`) on strictly positive $C^2$ densities. -/
theorem advectionDiffusionRHS_eq_div_log_flux {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) {K : PeriodicTorus L → ℝ}
    (hK : Integrable K volume) {u : Fin N → PeriodicTorus L → ℝ}
    (hu_c2 : ∀ i, IsTorusC2 (u i)) (hu_pos : ∀ i x, 0 < u i x)
    (i : Fin N) (x : PeriodicTorus L) :
    advectionDiffusionRHS D γ K u i x =
      torusDiv (fun y ↦ u i y • torusGrad (speciesPotential D γ K u i) y) x := by
  have hlog_c2 : IsTorusC2 (fun y ↦ Real.log (u i y)) :=
    isTorusC2_log (hu_c2 i) (hu_pos i)
  have hconv_c2 : ∀ j, IsTorusC2 (torusConv K (u j)) := fun j ↦
    isTorusC2_torusConv hK (hu_c2 j)
  have hpot_partial : ∀ (h : Fin n) (y : PeriodicTorus L),
      torusPartialDeriv h (speciesPotential D γ K u i) y =
        D i * (torusPartialDeriv h (u i) y / u i y) +
          ∑ j : Fin N, γ i j * torusPartialDeriv h (torusConv K (u j)) y := by
    intro h y
    have hpot_fun : speciesPotential D γ K u i =
        fun z ↦ D i * Real.log (u i z) + ∑ j : Fin N, γ i j * torusConv K (u j) z :=
      funext (speciesPotential_def D γ K u i)
    rw [hpot_fun]
    let g₁ : PeriodicTorus L → ℝ := fun z ↦ D i * Real.log (u i z)
    let g₂ : PeriodicTorus L → ℝ := fun z ↦ ∑ j : Fin N, γ i j * torusConv K (u j) z
    have hd_log : DifferentiableAt ℝ (fun s : ℝ ↦ g₁ (torusCoordLine y h s)) 0 :=
      (hlog_c2.differentiable_coord y h 0).const_mul (D i)
    have hd_conv : ∀ j, DifferentiableAt ℝ
        (fun s : ℝ ↦ γ i j * torusConv K (u j) (torusCoordLine y h s)) 0 := fun j ↦
      ((hconv_c2 j).differentiable_coord y h 0).const_mul (γ i j)
    have hd_sum : DifferentiableAt ℝ (fun s : ℝ ↦ g₂ (torusCoordLine y h s)) 0 :=
      DifferentiableAt.fun_sum fun j _ ↦ hd_conv j
    have hadd := torusPartialDeriv_add hd_log hd_sum
    have hlog_eq : torusPartialDeriv h g₁ y = D i * (torusPartialDeriv h (u i) y / u i y) := by
      dsimp [g₁]
      rw [torusPartialDeriv_smul, torusPartialDeriv_log (hu_pos i y).ne'
        ((hu_c2 i).differentiable_coord y h 0)]
    have hsum_eq : torusPartialDeriv h g₂ y =
        ∑ j : Fin N, γ i j * torusPartialDeriv h (torusConv K (u j)) y := by
      rw [torusPartialDeriv_def]
      have hd_list : HasDerivAt (fun s : ℝ ↦ g₂ (torusCoordLine y h s))
          (∑ j : Fin N, γ i j * torusPartialDeriv h (torusConv K (u j)) y) 0 := by
        refine HasDerivAt.fun_sum fun j _ ↦ ?_
        simpa [torusPartialDeriv_def] using
          ((hconv_c2 j).differentiable_coord y h 0).hasDerivAt.const_mul (γ i j)
      exact hd_list.deriv
    have hcomb := hadd.trans (by rw [hlog_eq, hsum_eq])
    change torusPartialDeriv h (fun z ↦ g₁ z + g₂ z) y = _
    exact hcomb
  have hflux_eq : (fun y : PeriodicTorus L ↦
      u i y • torusGrad (speciesPotential D γ K u i) y) =
      fun y ↦ D i • torusGrad (u i) y +
        u i y • ∑ j : Fin N, γ i j • torusGrad (torusConv K (u j)) y := by
    ext y h
    simp only [PiLp.add_apply, PiLp.smul_apply, torusGrad_apply, smul_eq_mul]
    rw [hpot_partial h y]
    have hne : u i y ≠ 0 := (hu_pos i y).ne'
    have hsum_eval : (∑ j : Fin N, γ i j • torusGrad (torusConv K (u j)) y) h =
        ∑ j : Fin N, γ i j * torusPartialDeriv h (torusConv K (u j)) y := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [torusGrad_apply, smul_eq_mul]
    rw [hsum_eval]
    field_simp [hne]
  rw [hflux_eq, advectionDiffusionRHS_def, torusDiv_def, torusDiv_def, torusLaplacian_def,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  let f₁ : PeriodicTorus L → ℝ := fun y ↦ D i * torusPartialDeriv h (u i) y
  let f₂ : PeriodicTorus L → ℝ := fun y ↦
    u i y * (∑ j : Fin N, γ i j • torusGrad (torusConv K (u j)) y) h
  have hd1 : DifferentiableAt ℝ (fun s : ℝ ↦ f₁ (torusCoordLine x h s)) 0 :=
    ((hu_c2 i).isTorusC1_partial h).differentiable_coord x h 0 |>.const_mul (D i)
  have hd2 : DifferentiableAt ℝ (fun s : ℝ ↦ f₂ (torusCoordLine x h s)) 0 := by
    have hfun : (fun s : ℝ ↦ f₂ (torusCoordLine x h s)) =
        fun s : ℝ ↦ u i (torusCoordLine x h s) *
          ∑ j : Fin N, γ i j * torusPartialDeriv h (torusConv K (u j)) (torusCoordLine x h s) := by
      ext s
      dsimp [f₂]
      congr 1
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [torusGrad_apply, smul_eq_mul]
    rw [hfun]
    refine ((hu_c2 i).differentiable_coord x h 0).mul (DifferentiableAt.fun_sum fun j _ ↦ ?_)
    exact (((hconv_c2 j).isTorusC1_partial h).differentiable_coord x h 0).const_mul (γ i j)
  have hadd := torusPartialDeriv_add hd1 hd2
  have hsmul : torusPartialDeriv h f₁ x =
      D i * torusPartialDeriv h (torusPartialDeriv h (u i)) x :=
    torusPartialDeriv_smul (D i)
  simp only [PiLp.add_apply, PiLp.smul_apply, torusGrad_apply, smul_eq_mul]
  change D i * torusPartialDeriv h (torusPartialDeriv h (u i)) x + torusPartialDeriv h f₂ x =
      torusPartialDeriv h (fun y ↦ f₁ y + f₂ y) x
  rw [hadd, hsmul]

/-- A time-independent profile `u : Fin N → PeriodicTorus L → ℝ` is a classical steady state
of the PDE system (Section 1, `ems_giuntaetal.tex` line 180) if each `u i` is $C^2$ and
`advectionDiffusionRHS D γ K u i x = 0` everywhere. -/
def IsSteadyState {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    (u : Fin N → PeriodicTorus L → ℝ) : Prop :=
  (∀ i, IsTorusC2 (u i)) ∧ ∀ i x, advectionDiffusionRHS D γ K u i x = 0

/-- Definitional formula for `IsSteadyState`. -/
theorem isSteadyState_def {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    (u : Fin N → PeriodicTorus L → ℝ) :
    IsSteadyState D γ K u =
      ((∀ i, IsTorusC2 (u i)) ∧ ∀ i x, advectionDiffusionRHS D γ K u i x = 0) := by rfl

@[simp, grind =]
theorem isSteadyState_iff {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    (u : Fin N → PeriodicTorus L → ℝ) :
    IsSteadyState D γ K u ↔
      (∀ i, IsTorusC2 (u i)) ∧ ∀ i x, advectionDiffusionRHS D γ K u i x = 0 := Iff.rfl

/-- Classical trajectory solving the PDE system (Section 1, `ems_giuntaetal.tex` line 180)
on `[0, ∞)` starting from `u₀`. -/
def IsClassicalTrajectory {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    (u₀ : Fin N → PeriodicTorus L → ℝ)
    (u : ℝ → Fin N → PeriodicTorus L → ℝ) : Prop :=
  u 0 = u₀ ∧
  (∀ t ≥ 0, ∀ i, IsTorusC2 (u t i)) ∧
  (∀ t ≥ 0, ∀ i x, DifferentiableWithinAt ℝ (fun s ↦ u s i x) (Set.Ici 0) t) ∧
  (∀ i, ContinuousOn (fun p : ℝ × PeriodicTorus L ↦
      derivWithin (fun s ↦ u s i p.2) (Set.Ici 0) p.1) (Set.Ici 0 ×ˢ Set.univ)) ∧
  (∀ i h, ContinuousOn (fun p : ℝ × PeriodicTorus L ↦
      torusPartialDeriv h (u p.1 i) p.2) (Set.Ici 0 ×ˢ Set.univ)) ∧
  (∀ t ≥ 0, ∀ i x,
    derivWithin (fun s ↦ u s i x) (Set.Ici 0) t = advectionDiffusionRHS D γ K (u t) i x)

/-- Definitional formula for `IsClassicalTrajectory`. -/
theorem isClassicalTrajectory_def {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    (u₀ : Fin N → PeriodicTorus L → ℝ)
    (u : ℝ → Fin N → PeriodicTorus L → ℝ) :
    IsClassicalTrajectory D γ K u₀ u =
      (u 0 = u₀ ∧
      (∀ t ≥ 0, ∀ i, IsTorusC2 (u t i)) ∧
      (∀ t ≥ 0, ∀ i x, DifferentiableWithinAt ℝ (fun s ↦ u s i x) (Set.Ici 0) t) ∧
      (∀ i, ContinuousOn (fun p : ℝ × PeriodicTorus L ↦
          derivWithin (fun s ↦ u s i p.2) (Set.Ici 0) p.1) (Set.Ici 0 ×ˢ Set.univ)) ∧
      (∀ i h, ContinuousOn (fun p : ℝ × PeriodicTorus L ↦
          torusPartialDeriv h (u p.1 i) p.2) (Set.Ici 0 ×ˢ Set.univ)) ∧
      (∀ t ≥ 0, ∀ i x,
        derivWithin (fun s ↦ u s i x) (Set.Ici 0) t = advectionDiffusionRHS D γ K (u t) i x)) := by
  rfl

/-- Positive classical trajectory solving the PDE system (Section 1, `ems_giuntaetal.tex`
line 180) on `[0, ∞)` starting from `u₀`. -/
def IsPositiveClassicalTrajectory {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    (u₀ : Fin N → PeriodicTorus L → ℝ)
    (u : ℝ → Fin N → PeriodicTorus L → ℝ) : Prop :=
  IsClassicalTrajectory D γ K u₀ u ∧ ∀ t ≥ 0, ∀ i x, 0 < u t i x

/-- Definitional formula for `IsPositiveClassicalTrajectory`. -/
theorem isPositiveClassicalTrajectory_def {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    (u₀ : Fin N → PeriodicTorus L → ℝ)
    (u : ℝ → Fin N → PeriodicTorus L → ℝ) :
    IsPositiveClassicalTrajectory D γ K u₀ u =
      (IsClassicalTrajectory D γ K u₀ u ∧ ∀ t ≥ 0, ∀ i x, 0 < u t i x) := by rfl

theorem isClassicalTrajectory_const_of_isSteadyState {n N : ℕ} {L : Fin n → ℝ}
    [∀ j, Fact (0 < L j)] {D : Fin N → ℝ} {γ : Matrix (Fin N) (Fin N) ℝ}
    {K : PeriodicTorus L → ℝ} {u₀ : Fin N → PeriodicTorus L → ℝ}
    (hu₀ : IsSteadyState D γ K u₀) :
    IsClassicalTrajectory D γ K u₀ (fun _ ↦ u₀) := by
  refine ⟨rfl, fun _ _ ↦ hu₀.1, fun t _ i x ↦ differentiableWithinAt_const _,
    fun i ↦ ?_, fun i h ↦ ?_, fun t ht i x ↦ ?_⟩
  · have hzero : Set.EqOn (fun p : ℝ × PeriodicTorus L ↦
        derivWithin (fun _ : ℝ ↦ u₀ i p.2) (Set.Ici 0) p.1) 0 (Set.Ici 0 ×ˢ Set.univ) :=
      fun p hp ↦ (hasDerivWithinAt_const p.1 (Set.Ici 0) (u₀ i p.2)).derivWithin
        (uniqueDiffOn_Ici 0 p.1 hp.1)
    exact continuousOn_const.congr hzero
  · exact ((hu₀.1 i).continuous_partial h).comp continuous_snd |>.continuousOn
  · rw [(hasDerivWithinAt_const t (Set.Ici 0) (u₀ i x)).derivWithin (uniqueDiffOn_Ici 0 t ht),
      hu₀.2 i x]

theorem isPositiveClassicalTrajectory_const_of_isSteadyState {n N : ℕ} {L : Fin n → ℝ}
    [∀ j, Fact (0 < L j)] {D : Fin N → ℝ} {γ : Matrix (Fin N) (Fin N) ℝ}
    {K : PeriodicTorus L → ℝ} {u₀ : Fin N → PeriodicTorus L → ℝ}
    (hu₀ : IsSteadyState D γ K u₀) (hpos : ∀ i x, 0 < u₀ i x) :
    IsPositiveClassicalTrajectory D γ K u₀ (fun _ ↦ u₀) :=
  ⟨isClassicalTrajectory_const_of_isSteadyState hu₀, fun _ _ ↦ hpos⟩

/-- Total mass (population size) of species `i`: $p_i = \int_{\mathbb{T}} u_i(x)\,dx$
(Section 2, `ems_giuntaetal.tex` line 242). -/
def speciesMass {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (u : Fin N → PeriodicTorus L → ℝ) (i : Fin N) : ℝ :=
  ∫ x : PeriodicTorus L, u i x

/-- Definitional formula for `speciesMass`. -/
theorem speciesMass_def {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (u : Fin N → PeriodicTorus L → ℝ) (i : Fin N) :
    speciesMass u i = ∫ x : PeriodicTorus L, u i x := by rfl

/-- Mass conservation rate: $\frac{d}{dt} \int_{\mathbb{T}} u_i(x, t)\,dx = 0$ on `[0, ∞)`
for any classical trajectory. -/
theorem hasDerivWithinAt_speciesMass_zero {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {D : Fin N → ℝ} {γ : Matrix (Fin N) (Fin N) ℝ} {K : PeriodicTorus L → ℝ}
    (hK : Integrable K volume) {u₀ : Fin N → PeriodicTorus L → ℝ}
    {u : ℝ → Fin N → PeriodicTorus L → ℝ}
    (hu : IsClassicalTrajectory D γ K u₀ u) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ speciesMass (u s) i) 0 (Set.Ici 0) t := by
  obtain ⟨_, hu_c2, hu_diff, hu_dt_cont, _, hu_pde⟩ := hu
  let dt : ℝ → PeriodicTorus L → ℝ := fun s x ↦ derivWithin (fun r ↦ u r i x) (Set.Ici 0) s
  have hRHS_int : ∫ x : PeriodicTorus L, advectionDiffusionRHS D γ K (u t) i x = 0 := by
    have hlap_int : ∫ x : PeriodicTorus L, torusLaplacian (u t i) x = 0 := by
      rw [← torusDiv_torusGrad]
      exact integral_torusDiv_eq_zero fun h ↦ by
        simpa [torusGrad_apply] using (hu_c2 t ht i).isTorusC1_partial h
    have hflux_c1 : ∀ h, IsTorusC1 (fun x : PeriodicTorus L ↦
        (u t i x • ∑ j : Fin N, γ i j • torusGrad (torusConv K (u t j)) x) h) := fun h ↦ by
      have heq : (fun x : PeriodicTorus L ↦
          (u t i x • ∑ j : Fin N, γ i j • torusGrad (torusConv K (u t j)) x) h) =
          fun x ↦ u t i x * ∑ j : Fin N, γ i j * torusPartialDeriv h (torusConv K (u t j)) x := by
        ext x
        change u t i x * (∑ j : Fin N, γ i j • torusGrad (torusConv K (u t j)) x) h = _
        congr 1
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [torusGrad_apply, smul_eq_mul]
      rw [heq]
      refine isTorusC1_mul (hu_c2 t ht i).toIsTorusC1 (isTorusC1_finsetSum Finset.univ fun j _ ↦ ?_)
      exact isTorusC1_smul (γ i j) ((isTorusC2_torusConv hK (hu_c2 t ht j)).isTorusC1_partial h)
    have hdiv_int := integral_torusDiv_eq_zero hflux_c1
    have h1 : Integrable (fun x : PeriodicTorus L ↦ D i * torusLaplacian (u t i) x) volume := by
      have hcont : Continuous (fun x : PeriodicTorus L ↦ D i * torusLaplacian (u t i) x) := by
        rw [show (fun x : PeriodicTorus L ↦ D i * torusLaplacian (u t i) x) =
            fun x ↦ D i * ∑ h : Fin n, torusPartialDeriv h (torusPartialDeriv h (u t i)) x from
          funext fun x ↦ by rw [torusLaplacian_def]]
        exact continuous_const.mul (continuous_finsetSum Finset.univ fun h _ ↦
          ((hu_c2 t ht i).isTorusC1_partial h).continuous_partial h)
      exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have h2 : Integrable (fun x : PeriodicTorus L ↦ torusDiv (fun y ↦
        u t i y • ∑ j : Fin N, γ i j • torusGrad (torusConv K (u t j)) y) x) volume := by
      rw [show (fun x : PeriodicTorus L ↦ torusDiv (fun y ↦
          u t i y • ∑ j : Fin N, γ i j • torusGrad (torusConv K (u t j)) y) x) =
          fun x ↦ ∑ h : Fin n, torusPartialDeriv h (fun y ↦
            (u t i y • ∑ j : Fin N, γ i j • torusGrad (torusConv K (u t j)) y) h) x from
          funext fun x ↦ torusDiv_def _ x]
      exact integrable_finsetSum Finset.univ fun h _ ↦
        ((hflux_c1 h).continuous_partial h).integrable_of_hasCompactSupport (.of_compactSpace _)
    simp_rw [advectionDiffusionRHS_def]
    rw [integral_add h1 h2, integral_const_mul, hlap_int, mul_zero, hdiv_int, add_zero]
  have hdt_int_zero : ∫ x : PeriodicTorus L, dt t x = 0 := by
    have heq : (fun x : PeriodicTorus L ↦ dt t x) =
        fun x ↦ advectionDiffusionRHS D γ K (u t) i x := funext fun x ↦ hu_pde t ht i x
    rw [heq, hRHS_int]
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (t + 1) ×ˢ (Set.univ : Set (PeriodicTorus L))) :=
    isCompact_Icc.prod isCompact_univ
  have hsub_compact : Set.Icc (0 : ℝ) (t + 1) ×ˢ (Set.univ : Set (PeriodicTorus L)) ⊆
      Set.Ici (0 : ℝ) ×ˢ Set.univ := fun p hp ↦ ⟨hp.1.1, trivial⟩
  have huc := hcomp.uniformContinuousOn_of_continuous ((hu_dt_cont i).mono hsub_compact)
  rw [Metric.uniformContinuousOn_iff] at huc
  have hV : 0 < torusVolume L := torusVolume_pos L
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * torusVolume L)) (by positivity)
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  change dist (‖s - t‖⁻¹ * ‖speciesMass (u s) i - speciesMass (u t) i - (s - t) • (0 : ℝ)‖) 0 < ε
  rw [Real.dist_eq, sub_zero]
  have hs_le : |s - t| < min δ 1 := hdist
  have hu_int : ∀ r ≥ 0, Integrable (fun x : PeriodicTorus L ↦ u r i x) volume := fun r hr ↦
    (hu_c2 r hr i).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hdt_int : Integrable (fun x : PeriodicTorus L ↦ dt t x) volume :=
    ((hu_dt_cont i).comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ ↦ ⟨ht, trivial⟩)).integrable_of_hasCompactSupport (.of_compactSpace _)
  by_cases hst : s = t
  · subst hst; simpa using hε
  · have hst_pos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
    have h_eq : speciesMass (u s) i - speciesMass (u t) i =
        ∫ x : PeriodicTorus L, (u s i x - u t i x - (s - t) * dt t x) := by
      rw [speciesMass_def, speciesMass_def, ← integral_sub (hu_int s hs) (hu_int t ht)]
      have hsub0 : ∫ x : PeriodicTorus L, (s - t) * dt t x = 0 := by
        rw [integral_const_mul, hdt_int_zero, mul_zero]
      have hint_sub : ∫ x : PeriodicTorus L, (u s i x - u t i x - (s - t) * dt t x) =
          (∫ x : PeriodicTorus L, u s i x - u t i x) - ∫ x : PeriodicTorus L, (s - t) * dt t x :=
        integral_sub ((hu_int s hs).sub (hu_int t ht)) (hdt_int.const_mul (s - t))
      rw [hint_sub, hsub0, sub_zero]
    have hpoint : ∀ x : PeriodicTorus L,
        ‖u s i x - u t i x - (s - t) * dt t x‖ ≤ (ε / (2 * torusVolume L)) * |s - t| := by
      intro x
      let g : ℝ → ℝ := fun q ↦ u q i x - q * dt t x
      have hg_diff : ∀ r ∈ Set.uIcc t s,
          HasDerivWithinAt g (dt r x - dt t x) (Set.uIcc t s) r := fun r hr ↦ by
        have hr0 : 0 ≤ r := by
          rcases Set.mem_uIcc.mp hr with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact ht.trans h1
          · exact hs.trans h1
        have hsub : Set.uIcc t s ⊆ Set.Ici (0 : ℝ) := fun q hq ↦ by
          rcases Set.mem_uIcc.mp hq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact ht.trans h1
          · exact hs.trans h1
        have hd1 := (hu_diff r hr0 i x).hasDerivWithinAt.mono hsub
        have hd2 := (hasDerivWithinAt_id r (Set.uIcc t s)).mul_const (dt t x)
        have hsub' := hd1.sub hd2
        refine hsub'.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp) rfl
          |>.congr_deriv (by simp [dt])
      have hg_bound : ∀ r ∈ Set.uIcc t s,
          ‖dt r x - dt t x‖ ≤ ε / (2 * torusVolume L) := fun r hr ↦ by
        have hr_le : |r - t| < δ := by
          have hr_abs : |r - t| ≤ |s - t| := by
            rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
              linarith
            · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
              linarith
          exact hr_abs.trans_lt (hs_le.trans_le (min_le_left _ _))
        have hr_Icc : r ∈ Set.Icc (0 : ℝ) (t + 1) := by
          have hs1 : |s - t| < 1 := hs_le.trans_le (min_le_right _ _)
          rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨ht.trans h1, by linarith [(abs_lt.mp hs1).2]⟩
          · exact ⟨hs.trans h1, by linarith⟩
        have hrt_dist : dist (r, x) (t, x) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg), Real.dist_eq]
          exact hr_le
        have h1 := hδ (r, x) ⟨hr_Icc, trivial⟩ (t, x) ⟨⟨ht, by linarith⟩, trivial⟩ hrt_dist
        rw [Real.dist_eq] at h1
        exact h1.le
      have hmvt := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
        hg_diff hg_bound Set.left_mem_uIcc Set.right_mem_uIcc
      have hdiff_g : g s - g t = u s i x - u t i x - (s - t) * dt t x := by
        dsimp [g]; ring
      rwa [hdiff_g, Real.norm_eq_abs] at hmvt
    have hint_bound : ‖speciesMass (u s) i - speciesMass (u t) i‖ ≤
        (ε / (2 * torusVolume L)) * |s - t| * torusVolume L := by
      rw [h_eq]
      have h1 := norm_integral_le_of_norm_le_const (μ := (volume : Measure (PeriodicTorus L)))
        (Eventually.of_forall hpoint)
      rwa [Measure.real_def, volume_univ_periodicTorus,
        ENNReal.toReal_ofReal (torusVolume_pos L).le] at h1
    rw [smul_zero, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (norm_nonneg _)),
      Real.norm_eq_abs]
    calc |s - t|⁻¹ * |speciesMass (u s) i - speciesMass (u t) i|
        ≤ |s - t|⁻¹ * ((ε / (2 * torusVolume L)) * |s - t| * torusVolume L) := by
          rw [← Real.norm_eq_abs (speciesMass (u s) i - speciesMass (u t) i)]
          exact mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.mpr (abs_nonneg _))
      _ = ε / 2 := by
          field_simp [hst_pos.ne', hV.ne']
      _ < ε := half_lt_self hε

/-- **Mass conservation** (Section 2, `ems_giuntaetal.tex` line 242): along any classical
trajectory `u`, `speciesMass (u t) i = speciesMass u₀ i` for all `t ≥ 0`. -/
theorem speciesMass_eq_initial {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {D : Fin N → ℝ} {γ : Matrix (Fin N) (Fin N) ℝ} {K : PeriodicTorus L → ℝ}
    (hK : Integrable K volume) {u₀ : Fin N → PeriodicTorus L → ℝ}
    {u : ℝ → Fin N → PeriodicTorus L → ℝ}
    (hu : IsClassicalTrajectory D γ K u₀ u) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    speciesMass (u t) i = speciesMass u₀ i := by
  have hcont : ContinuousOn (fun s ↦ speciesMass (u s) i) (Set.Icc 0 t) := fun s hs ↦
    (hasDerivWithinAt_speciesMass_zero hK hu i hs.1).continuousWithinAt.mono
      Set.Icc_subset_Ici_self
  have hderiv : ∀ s ∈ Set.Ico 0 t,
      HasDerivWithinAt (fun r ↦ speciesMass (u r) i) 0 (Set.Ici s) s := fun s hs ↦
    (hasDerivWithinAt_speciesMass_zero hK hu i hs.1).mono (Set.Ici_subset_Ici.mpr hs.1)
  have heq := constant_of_has_deriv_right_zero hcont hderiv t ⟨ht, le_rfl⟩
  simpa [hu.1] using heq

/-- Homogeneous steady state $\bar{u}_i(x) = p_i / |\mathbb{T}|$
(Section 2, `ems_giuntaetal.tex` line 246). -/
def homogeneousState {n N : ℕ} (L : Fin n → ℝ) (p : Fin N → ℝ) :
    Fin N → PeriodicTorus L → ℝ :=
  fun i _ ↦ p i / torusVolume L

/-- Definitional formula for `homogeneousState`. -/
theorem homogeneousState_def {n N : ℕ} (L : Fin n → ℝ) (p : Fin N → ℝ) :
    homogeneousState L p = fun i _ ↦ p i / torusVolume L := by rfl

@[simp, grind =]
theorem homogeneousState_apply {n N : ℕ} (L : Fin n → ℝ) (p : Fin N → ℝ)
    (i : Fin N) (x : PeriodicTorus L) :
    homogeneousState L p i x = p i / torusVolume L := by rfl

theorem isSteadyState_homogeneousState {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    (p : Fin N → ℝ) :
    IsSteadyState D γ K (homogeneousState L p) := by
  refine ⟨fun i ↦ isTorusC2_const (p i / torusVolume L), fun i x ↦ ?_⟩
  rw [advectionDiffusionRHS_def]
  have hlap : torusLaplacian (homogeneousState L p i) x = 0 := by
    rw [torusLaplacian_def]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    have heq : torusPartialDeriv h (homogeneousState L p i) = fun _ ↦ 0 :=
      funext (torusPartialDeriv_const h _)
    rw [heq, torusPartialDeriv_const]
  have hconv_const : ∀ j, torusConv K (homogeneousState L p j) =
      fun _ ↦ (∫ y : PeriodicTorus L, K y) * (p j / torusVolume L) := fun j ↦ by
    ext y
    rw [torusConv_apply, homogeneousState_def]
    exact integral_mul_const _ _
  have hgrad_zero : ∀ j y, torusGrad (torusConv K (homogeneousState L p j)) y = 0 := fun j y ↦ by
    ext h
    simp [torusGrad_apply, hconv_const j, torusPartialDeriv_const]
  have hdiv_zero : torusDiv (fun y ↦ homogeneousState L p i y •
      ∑ j : Fin N, γ i j • torusGrad (torusConv K (homogeneousState L p j)) y) x = 0 := by
    rw [torusDiv_def]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    have hzero : (fun y ↦ (homogeneousState L p i y •
        ∑ j : Fin N, γ i j • torusGrad (torusConv K (homogeneousState L p j)) y) h) =
        fun _ ↦ (0 : ℝ) := by
      ext y; simp [hgrad_zero]
    rw [hzero, torusPartialDeriv_const]
  rw [hlap, mul_zero, hdiv_zero, add_zero]

@[simp, grind =]
theorem speciesMass_homogeneousState {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (p : Fin N → ℝ) (i : Fin N) :
    speciesMass (homogeneousState L p) i = p i := by
  rw [speciesMass_def, homogeneousState_def, integral_const, Measure.real_def,
    volume_univ_periodicTorus, ENNReal.toReal_ofReal (torusVolume_pos L).le, smul_eq_mul,
    mul_div_cancel₀ _ (torusVolume_pos L).ne']

theorem eq_homogeneousState_of_const_of_speciesMass {n N : ℕ} {L : Fin n → ℝ}
    [∀ j, Fact (0 < L j)] {u : Fin N → PeriodicTorus L → ℝ} {p : Fin N → ℝ}
    (hconst : ∀ i x y, u i x = u i y) (hmass : ∀ i, speciesMass u i = p i) :
    u = homogeneousState L p := by
  ext i x
  have hm := hmass i
  rw [speciesMass_def, show u i = fun _ ↦ u i x from funext fun y ↦ hconst i y x,
    integral_const, Measure.real_def, volume_univ_periodicTorus,
    ENNReal.toReal_ofReal (torusVolume_pos L).le, smul_eq_mul] at hm
  rw [homogeneousState_apply, ← hm, mul_div_cancel_left₀ _ (torusVolume_pos L).ne']

end PDESystem

/-! ### 5. Section 2 Linear Stability Analysis -/

section LinearStability

/-- Wave vector $\kappa_j = 2\pi q_j / L_j$ for integer mode `q : Fin n → ℤ` (line 255). -/
def waveVector {n : ℕ} (L : Fin n → ℝ) (q : Fin n → ℤ) : Fin n → ℝ :=
  fun j ↦ 2 * π * (q j : ℝ) / L j

/-- Definitional formula for `waveVector`. -/
theorem waveVector_def {n : ℕ} (L : Fin n → ℝ) (q : Fin n → ℤ) :
    waveVector L q = fun j ↦ 2 * π * (q j : ℝ) / L j := by rfl

@[simp, grind =]
theorem waveVector_apply {n : ℕ} (L : Fin n → ℝ) (q : Fin n → ℤ) (j : Fin n) :
    waveVector L q j = 2 * π * (q j : ℝ) / L j := by rfl

/-- Real Fourier transform of an integrable kernel on `PeriodicTorus L` at mode `q` (line 274). -/
def kernelFourier {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (K : PeriodicTorus L → ℝ) (q : Fin n → ℤ) : ℝ :=
  ∫ x : PeriodicTorus L,
    K x * (∏ j : Fin n, (fourier (T := L j) (q j) (x j) : ℂ)).re

/-- Definitional formula for `kernelFourier`. -/
theorem kernelFourier_def {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (K : PeriodicTorus L → ℝ) (q : Fin n → ℤ) :
    kernelFourier K q =
      ∫ x : PeriodicTorus L,
        K x * (∏ j : Fin n, (fourier (T := L j) (q j) (x j) : ℂ)).re := by rfl

theorem torusConv_fourier_re {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {K : PeriodicTorus L → ℝ} (hK : Integrable K volume) (hKeven : ∀ x, K (-x) = K x)
    (q : Fin n → ℤ) (x : PeriodicTorus L) :
    torusConv K (fun y ↦ (∏ j : Fin n, (fourier (T := L j) (q j) (y j) : ℂ)).re) x =
      kernelFourier K q * (∏ j : Fin n, (fourier (T := L j) (q j) (x j) : ℂ)).re := by
  let F : PeriodicTorus L → ℂ := fun y ↦ ∏ j : Fin n, (fourier (T := L j) (q j) (y j) : ℂ)
  have hF_neg : ∀ y : PeriodicTorus L, F (-y) = starRingEnd ℂ (F y) := fun y ↦ by
    dsimp [F]
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change (fourier (T := L j) (q j) (-y j) : ℂ) =
      starRingEnd ℂ (fourier (T := L j) (q j) (y j) : ℂ)
    rw [← fourier_neg (n := q j) (x := y j)]
    simp [fourier_apply, smul_neg, neg_smul]
  have hF_sub : ∀ y : PeriodicTorus L, F (x - y) = F x * starRingEnd ℂ (F y) := fun y ↦ by
    dsimp [F]
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change (fourier (T := L j) (q j) (x j - y j) : ℂ) =
      (fourier (T := L j) (q j) (x j) : ℂ) *
        starRingEnd ℂ (fourier (T := L j) (q j) (y j) : ℂ)
    rw [← fourier_neg (n := q j) (x := y j), sub_eq_add_neg]
    simp [fourier_apply, AddCircle.toCircle_add, neg_smul, smul_neg]
  have hF_re : ∀ y : PeriodicTorus L,
      (F (x - y)).re = (F x).re * (F y).re + (F x).im * (F y).im := fun y ↦ by
    rw [hF_sub y, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hK_im : ∫ y : PeriodicTorus L, K y * (F y).im = 0 := by
    have hneg_int := (integral_neg_eq_self (fun y : PeriodicTorus L ↦ K y * (F y).im) volume).symm
    have hneg_eq : (fun y : PeriodicTorus L ↦ K (-y) * (F (-y)).im) =
        fun y ↦ -(K y * (F y).im) := funext fun y ↦ by
      rw [hKeven y, hF_neg y, Complex.conj_im]
      ring
    rw [hneg_eq, integral_neg] at hneg_int
    linarith
  have h1 : Integrable (fun y : PeriodicTorus L ↦ K y * ((F x).re * (F y).re)) volume := by
    have hF_cont : Continuous (fun y ↦ (F y).re) := Complex.continuous_re.comp
      (continuous_finsetProd Finset.univ fun j _ ↦
        (fourier (T := L j) (q j)).continuous.comp (continuous_apply j))
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.continuousOn
    refine (hK.norm.mul_const (|(F x).re| * M)).mono'
      (hK.aestronglyMeasurable.mul (continuous_const.mul hF_cont).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hMy : |(F y).re| ≤ M := hM y (Set.mem_univ _)
    calc |K y| * (|(F x).re| * |(F y).re|)
        ≤ |K y| * (|(F x).re| * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMy (abs_nonneg _)) (abs_nonneg _)
      _ = ‖K y‖ * (|(F x).re| * M) := by rw [Real.norm_eq_abs]
  have h2 : Integrable (fun y : PeriodicTorus L ↦ K y * ((F x).im * (F y).im)) volume := by
    have hF_cont : Continuous (fun y ↦ (F y).im) := Complex.continuous_im.comp
      (continuous_finsetProd Finset.univ fun j _ ↦
        (fourier (T := L j) (q j)).continuous.comp (continuous_apply j))
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.continuousOn
    refine (hK.norm.mul_const (|(F x).im| * M)).mono'
      (hK.aestronglyMeasurable.mul (continuous_const.mul hF_cont).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hMy : |(F y).im| ≤ M := hM y (Set.mem_univ _)
    calc |K y| * (|(F x).im| * |(F y).im|)
        ≤ |K y| * (|(F x).im| * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMy (abs_nonneg _)) (abs_nonneg _)
      _ = ‖K y‖ * (|(F x).im| * M) := by rw [Real.norm_eq_abs]
  rw [torusConv_apply]
  have hre_fun : (fun y : PeriodicTorus L ↦ K y * (F (x - y)).re) =
      fun y ↦ K y * ((F x).re * (F y).re) + K y * ((F x).im * (F y).im) := funext fun y ↦ by
    rw [hF_re y]; ring
  change ∫ y : PeriodicTorus L, K y * (F (x - y)).re = _
  rw [hre_fun, integral_add h1 h2]
  have h1' : ∫ y : PeriodicTorus L, K y * ((F x).re * (F y).re) =
      (F x).re * kernelFourier K q := by
    simp_rw [← mul_assoc, mul_comm (K _) (F x).re, mul_assoc, integral_const_mul]
    rfl
  have h2' : ∫ y : PeriodicTorus L, K y * ((F x).im * (F y).im) = 0 := by
    simp_rw [← mul_assoc, mul_comm (K _) (F x).im, mul_assoc, integral_const_mul, hK_im, mul_zero]
  rw [h1', h2', add_zero, mul_comm]

/-- Dispersion matrix $\mathcal{L}(\bm{\kappa})$ (Section 2, `ems_giuntaetal.tex` line 262):
$\mathcal{L}_{ij} = -D_i \delta_{ij} - \gamma_{ij} \bar{u}_i \hat{K}(\bm{\kappa})$. -/
def dispersionMatrix {N : ℕ} (D uBar : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    (kHat : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then -D i - γ i i * uBar i * kHat else -(γ i j * uBar i * kHat)

/-- Definitional formula for `dispersionMatrix`. -/
theorem dispersionMatrix_def {N : ℕ} (D uBar : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    (kHat : ℝ) :
    dispersionMatrix D uBar γ kHat =
      Matrix.of fun i j ↦
        if i = j then -D i - γ i i * uBar i * kHat else -(γ i j * uBar i * kHat) := by rfl

@[simp, grind =]
theorem dispersionMatrix_apply {N : ℕ} (D uBar : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    (kHat : ℝ) (i j : Fin N) :
    dispersionMatrix D uBar γ kHat i j =
      if i = j then -D i - γ i i * uBar i * kHat else -(γ i j * uBar i * kHat) := by rfl

/-- Linearized operator action on a Fourier spatial mode (Section 2, `ems_giuntaetal.tex`
lines 250–259): applying the linearized advection-diffusion operator to
$v_j e^{i \bm{\kappa}\cdot x}$ yields $|\bm{\kappa}|^2 (\mathcal{L}(\bm{\kappa}) v)_i$ times
the spatial mode. -/
theorem linearized_fourier_mode_apply {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D uBar : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) {K : PeriodicTorus L → ℝ}
    (hK : Integrable K volume) (hKeven : ∀ x, K (-x) = K x)
    (q : Fin n → ℤ) (v : Fin N → ℝ) (i : Fin N) (x : PeriodicTorus L) :
    let mode : PeriodicTorus L → ℝ :=
      fun y ↦ (∏ j : Fin n, (fourier (T := L j) (q j) (y j) : ℂ)).re
    D i * torusLaplacian (fun y ↦ v i * mode y) x +
      uBar i * ∑ j : Fin N, γ i j * torusLaplacian (fun y ↦ v j * torusConv K mode y) x =
    (∑ h : Fin n, (waveVector L q h) ^ 2) *
      ((dispersionMatrix D uBar γ (kernelFourier K q) *ᵥ v) i) * mode x := by
  intro mode
  have hlap_mode : ∀ y, torusLaplacian mode y =
      -(∑ h : Fin n, (waveVector L q h) ^ 2) * mode y := by
    intro y
    let F : PeriodicTorus L → ℂ := fun z ↦ ∏ j : Fin n, (fourier (T := L j) (q j) (z j) : ℂ)
    have hre1 : ∀ h z, torusPartialDeriv h mode z = -(waveVector L q h) * (F z).im := by
      intro h z
      have hd_re := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_fourier_prod_coord q z h 0)).deriv
      rw [torusPartialDeriv_def]
      change deriv (Complex.reCLM ∘
        fun r : ℝ ↦ ∏ j : Fin n, (fourier (T := L j) (q j) (torusCoordLine z h r j) : ℂ)) 0 = _
      rw [hd_re]
      simp only [Complex.reCLM_apply, torusCoordLine_zero]
      have hc : (2 * π * Complex.I * (q h : ℂ) / (L h : ℂ)) =
          ((waveVector L q h : ℝ) : ℂ) * Complex.I := by
        simp [waveVector_apply]; ring
      change ((2 * π * Complex.I * (q h : ℂ) / (L h : ℂ)) * F z).re = _
      rw [hc, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_mul_re]
      ring
    have him1 : ∀ h z, torusPartialDeriv h (fun w ↦ (F w).im) z = waveVector L q h * (F z).re := by
      intro h z
      have hd_im := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_fourier_prod_coord q z h 0)).deriv
      rw [torusPartialDeriv_def]
      change deriv (Complex.imCLM ∘
        fun r : ℝ ↦ ∏ j : Fin n, (fourier (T := L j) (q j) (torusCoordLine z h r j) : ℂ)) 0 = _
      rw [hd_im]
      simp only [Complex.imCLM_apply, torusCoordLine_zero]
      have hc : (2 * π * Complex.I * (q h : ℂ) / (L h : ℂ)) =
          ((waveVector L q h : ℝ) : ℂ) * Complex.I := by
        simp [waveVector_apply]; ring
      change ((2 * π * Complex.I * (q h : ℂ) / (L h : ℂ)) * F z).im = _
      rw [hc, mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_mul_im]
      ring
    rw [torusLaplacian_def]
    have hterm : ∀ h : Fin n, torusPartialDeriv h (torusPartialDeriv h mode) y =
        -((waveVector L q h) ^ 2 * mode y) := fun h ↦ by
      have heq : torusPartialDeriv h mode = fun z ↦ -(waveVector L q h) * (F z).im :=
        funext (hre1 h)
      rw [heq, torusPartialDeriv_smul, him1 h y]
      dsimp [mode, F]; ring
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
  have hlap_smul : ∀ (c : ℝ) (y : PeriodicTorus L),
      torusLaplacian (fun z ↦ c * mode z) y = c * torusLaplacian mode y := fun c y ↦ by
    simp only [torusLaplacian_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have heq : torusPartialDeriv h (fun z ↦ c * mode z) =
        fun z ↦ c * torusPartialDeriv h mode z := funext fun _ ↦ torusPartialDeriv_smul c
    rw [heq, torusPartialDeriv_smul]
  have hconv_eq : ∀ j, (fun y ↦ v j * torusConv K mode y) =
      fun y ↦ (v j * kernelFourier K q) * mode y := fun j ↦ by
    ext y
    rw [torusConv_fourier_re hK hKeven q y]
    ring
  rw [hlap_smul (v i) x, hlap_mode x]
  simp_rw [hconv_eq, hlap_smul _ x, hlap_mode x]
  rw [Matrix.mulVec]
  simp only [dotProduct]
  have hsum : (∑ j : Fin N, dispersionMatrix D uBar γ (kernelFourier K q) i j * v j) =
      -D i * v i - uBar i * ∑ j : Fin N, γ i j * (v j * kernelFourier K q) := by
    have hsplit : ∀ j : Fin N, dispersionMatrix D uBar γ (kernelFourier K q) i j * v j =
        (if i = j then -D i * v i else 0) - γ i j * (uBar i * (v j * kernelFourier K q)) := by
      intro j
      rw [dispersionMatrix_apply]
      split_ifs with hij
      · subst hij; ring
      · ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hite : (∑ j : Fin N, if i = j then -D i * v i else 0) = -D i * v i := by
      simp
    have hsub : (∑ j : Fin N, γ i j * (uBar i * (v j * kernelFourier K q))) =
        uBar i * ∑ j : Fin N, γ i j * (v j * kernelFourier K q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hite, hsub]
  rw [hsum]
  set ksq : ℝ := ∑ h : Fin n, waveVector L q h ^ 2
  have hsum_fac : (∑ x_1 : Fin N, γ i x_1 * (v x_1 * kernelFourier K q * (-ksq * mode x))) =
      (-ksq * mode x) * ∑ j : Fin N, γ i j * (v j * kernelFourier K q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_fac]
  ring

/-- Symmetry of `dispersionMatrix` when `∀ i j, uBar i = uBar j` and `γ.IsSymm` (line 287). -/
theorem isSymm_dispersionMatrix {N : ℕ} (D uBar : Fin N → ℝ) {γ : Matrix (Fin N) (Fin N) ℝ}
    (kHat : ℝ) (hu : ∀ i j, uBar i = uBar j) (hγ : γ.IsSymm) :
    (dispersionMatrix D uBar γ kHat).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, dispersionMatrix_apply]
  split_ifs with hji hij hij'
  · subst hji; rfl
  · exact absurd hji.symm hij
  · exact absurd hij'.symm hji
  · rw [hγ.apply i j, hu i j]

private lemma hermitian_eigenvalue_im_eq_zero {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hBSymm : B.IsSymm) {μ : ℂ} {w : Fin N → ℂ} (hw : w ≠ 0)
    (heig : B.map (algebraMap ℝ ℂ) *ᵥ w = μ • w) : μ.im = 0 := by
  let BC := B.map (algebraMap ℝ ℂ)
  have hHerm : BC.IsHermitian := by
    rw [Matrix.IsHermitian.ext_iff]
    intro i j
    simp [BC, hBSymm.apply i j]
  have him : (star w ⬝ᵥ (BC *ᵥ w)).im = 0 := hHerm.im_star_dotProduct_mulVec_self w
  have hww_im : (star w ⬝ᵥ w).im = 0 := by
    simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def, Complex.mul_im,
      Complex.conj_im, Complex.conj_re]
    refine Finset.sum_eq_zero fun j _ ↦ by ring
  have hww_re : (star w ⬝ᵥ w).re ≠ 0 := by
    intro h0
    apply hw
    ext i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin N)), 0 ≤ (star (w j) * w j).re :=
      fun j _ ↦ by
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        nlinarith [sq_nonneg (w j).re, sq_nonneg (w j).im]
    have hsum : (∑ j : Fin N, (star (w j) * w j).re) = 0 := by
      simpa [dotProduct] using h0
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
    have hsq : (w i).re ^ 2 + (w i).im ^ 2 = 0 := by
      simpa [Complex.mul_re, sq] using hi0
    have hre0 : (w i).re = 0 := by nlinarith [sq_nonneg (w i).im]
    have him0 : (w i).im = 0 := by nlinarith [sq_nonneg (w i).re]
    exact Complex.ext hre0 him0
  have hdot : star w ⬝ᵥ (BC *ᵥ w) = μ * (star w ⬝ᵥ w) := by
    rw [heig, dotProduct_smul, smul_eq_mul]
  rw [hdot, Complex.mul_im, hww_im, mul_zero, zero_add] at him
  exact (mul_eq_zero.mp him).resolve_right hww_re

/-- Real eigenvalues of `dispersionMatrix` when `∀ i j, uBar i = uBar j` and `γ.IsSymm`
(line 287). -/
theorem eigenvalue_im_eq_zero_of_isSymm {N : ℕ} (D uBar : Fin N → ℝ)
    {γ : Matrix (Fin N) (Fin N) ℝ} (kHat : ℝ) (hu : ∀ i j, uBar i = uBar j) (hγ : γ.IsSymm)
    {μ : ℂ} {v : Fin N → ℂ} (hv : v ≠ 0)
    (heig : (dispersionMatrix D uBar γ kHat).map (algebraMap ℝ ℂ) *ᵥ v = μ • v) :
    μ.im = 0 :=
  hermitian_eigenvalue_im_eq_zero (isSymm_dispersionMatrix D uBar kHat hu hγ) hv heig

/-- Symmetrizability and real eigenvalues for arbitrary positive densities `∀ i, 0 < uBar i`
and symmetric interaction matrix `γ.IsSymm`. -/
theorem eigenvalue_im_eq_zero_of_pos_of_isSymm {N : ℕ} (D uBar : Fin N → ℝ)
    {γ : Matrix (Fin N) (Fin N) ℝ} (kHat : ℝ) (hu : ∀ i, 0 < uBar i) (hγ : γ.IsSymm)
    {μ : ℂ} {v : Fin N → ℂ} (hv : v ≠ 0)
    (heig : (dispersionMatrix D uBar γ kHat).map (algebraMap ℝ ℂ) *ᵥ v = μ • v) :
    μ.im = 0 := by
  let w : Fin N → ℂ := fun i ↦ ((Real.sqrt (uBar i) : ℝ) : ℂ)⁻¹ * v i
  have hw : w ≠ 0 := by
    intro h0
    apply hv
    ext i
    have hne : ((Real.sqrt (uBar i) : ℝ) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hu i)).ne')
    exact (mul_eq_zero.mp (congrFun h0 i)).resolve_left hne
  let B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
    if i = j then -D i - γ i i * uBar i * kHat
    else -(γ i j * Real.sqrt (uBar i) * Real.sqrt (uBar j) * kHat)
  have hBSymm : B.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, B, Matrix.of_apply]
    split_ifs with hji hij hij'
    · subst hji; rfl
    · exact absurd hji.symm hij
    · exact absurd hij'.symm hji
    · rw [hγ.apply i j]; ring
  have hB_eig : B.map (algebraMap ℝ ℂ) *ᵥ w = μ • w := by
    ext i
    have hvi := congrFun heig i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, w] at hvi ⊢
    have hterm : ∀ j : Fin N, ((B i j : ℝ) : ℂ) * (((Real.sqrt (uBar j) : ℝ) : ℂ)⁻¹ * v j) =
        ((Real.sqrt (uBar i) : ℝ) : ℂ)⁻¹ *
          (((dispersionMatrix D uBar γ kHat i j : ℝ) : ℂ) * v j) := fun j ↦ by
      have hj_ne : ((Real.sqrt (uBar j) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hu j)).ne'
      have hi_ne : ((Real.sqrt (uBar i) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hu i)).ne'
      dsimp [B, dispersionMatrix]
      split_ifs with hij
      · subst hij
        field_simp [hi_ne]
      · have hsqi : ((Real.sqrt (uBar i) : ℝ) : ℂ) ^ 2 = (uBar i : ℂ) := by
          norm_cast; exact Real.sq_sqrt (hu i).le
        push_cast
        field_simp [hi_ne, hj_ne]
        rw [hsqi]
        ring
    simp_rw [hterm, ← Finset.mul_sum, hvi]
    ring
  exact hermitian_eigenvalue_im_eq_zero hBSymm hw hB_eig

/-- Two-species characteristic polynomial $P(\lambda)$ of $\mathcal{L}(\bm{\kappa})$
(Section 2, `ems_giuntaetal.tex` lines 296–299). -/
noncomputable def dispersionCharPoly2 (D uBar : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (kHat : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 +
    Polynomial.C ((γ 0 0 * uBar 0 + γ 1 1 * uBar 1) * kHat + (D 0 + D 1)) * Polynomial.X +
    Polynomial.C ((γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * uBar 0 * uBar 1 * kHat ^ 2 +
      (D 0 * γ 1 1 * uBar 1 + D 1 * γ 0 0 * uBar 0) * kHat + D 0 * D 1)

/-- Definitional formula for `dispersionCharPoly2`. -/
theorem dispersionCharPoly2_def (D uBar : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (kHat : ℝ) :
    dispersionCharPoly2 D uBar γ kHat =
      Polynomial.X ^ 2 +
        Polynomial.C ((γ 0 0 * uBar 0 + γ 1 1 * uBar 1) * kHat + (D 0 + D 1)) * Polynomial.X +
        Polynomial.C ((γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * uBar 0 * uBar 1 * kHat ^ 2 +
          (D 0 * γ 1 1 * uBar 1 + D 1 * γ 0 0 * uBar 0) * kHat + D 0 * D 1) := by rfl

/-- Discriminant under the square root in the two-species eigenvalues
(Section 2, `ems_giuntaetal.tex` lines 301–304). -/
def dispersionDiscriminant2 (D uBar : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (kHat : ℝ) : ℝ :=
  ((γ 0 0 * uBar 0 - γ 1 1 * uBar 1) ^ 2 + 4 * γ 0 1 * γ 1 0 * uBar 0 * uBar 1) * kHat ^ 2 +
    2 * (D 0 - D 1) * (γ 0 0 * uBar 0 - γ 1 1 * uBar 1) * kHat + (D 0 - D 1) ^ 2

/-- Definitional formula for `dispersionDiscriminant2`. -/
theorem dispersionDiscriminant2_def (D uBar : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (kHat : ℝ) :
    dispersionDiscriminant2 D uBar γ kHat =
      ((γ 0 0 * uBar 0 - γ 1 1 * uBar 1) ^ 2 + 4 * γ 0 1 * γ 1 0 * uBar 0 * uBar 1) * kHat ^ 2 +
        2 * (D 0 - D 1) * (γ 0 0 * uBar 0 - γ 1 1 * uBar 1) * kHat + (D 0 - D 1) ^ 2 := by rfl

/-- Plus branch $\lambda^+(\bm{\kappa})$ of the $N=2$ dispersion eigenvalues
(Section 2, `ems_giuntaetal.tex` lines 301–304). -/
def dispersionEigenvaluePlus (D uBar : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (kHat : ℝ) : ℝ :=
  ((-(γ 0 0 * uBar 0 + γ 1 1 * uBar 1) * kHat - (D 0 + D 1)) +
    Real.sqrt (dispersionDiscriminant2 D uBar γ kHat)) / 2

/-- Definitional formula for `dispersionEigenvaluePlus`. -/
theorem dispersionEigenvaluePlus_def (D uBar : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (kHat : ℝ) :
    dispersionEigenvaluePlus D uBar γ kHat =
      ((-(γ 0 0 * uBar 0 + γ 1 1 * uBar 1) * kHat - (D 0 + D 1)) +
        Real.sqrt (dispersionDiscriminant2 D uBar γ kHat)) / 2 := by rfl

/-- Minus branch $\lambda^-(\bm{\kappa})$ of the $N=2$ dispersion eigenvalues
(Section 2, `ems_giuntaetal.tex` lines 301–304). -/
def dispersionEigenvalueMinus (D uBar : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (kHat : ℝ) : ℝ :=
  ((-(γ 0 0 * uBar 0 + γ 1 1 * uBar 1) * kHat - (D 0 + D 1)) -
    Real.sqrt (dispersionDiscriminant2 D uBar γ kHat)) / 2

/-- Definitional formula for `dispersionEigenvalueMinus`. -/
theorem dispersionEigenvalueMinus_def (D uBar : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (kHat : ℝ) :
    dispersionEigenvalueMinus D uBar γ kHat =
      ((-(γ 0 0 * uBar 0 + γ 1 1 * uBar 1) * kHat - (D 0 + D 1)) -
        Real.sqrt (dispersionDiscriminant2 D uBar γ kHat)) / 2 := by rfl

/-- Nonnegativity of `dispersionDiscriminant2` when `γ 0 1 = γ 1 0` and `0 ≤ uBar 0`,
`0 ≤ uBar 1`. -/
theorem dispersionDiscriminant2_nonneg (D uBar : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (kHat : ℝ) (hγ : γ 0 1 = γ 1 0) (hu0 : 0 ≤ uBar 0) (hu1 : 0 ≤ uBar 1) :
    0 ≤ dispersionDiscriminant2 D uBar γ kHat := by
  rw [dispersionDiscriminant2, hγ]
  have hid : ((γ 0 0 * uBar 0 - γ 1 1 * uBar 1) ^ 2 + 4 * γ 1 0 * γ 1 0 * uBar 0 * uBar 1) *
      kHat ^ 2 + 2 * (D 0 - D 1) * (γ 0 0 * uBar 0 - γ 1 1 * uBar 1) * kHat + (D 0 - D 1) ^ 2 =
      ((γ 0 0 * uBar 0 - γ 1 1 * uBar 1) * kHat + (D 0 - D 1)) ^ 2 +
        4 * (γ 1 0 * kHat) ^ 2 * (uBar 0 * uBar 1) := by ring
  rw [hid]
  positivity

theorem charpoly_dispersionMatrix_eq (D uBar : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (kHat : ℝ) :
    Matrix.charpoly (dispersionMatrix D uBar γ kHat) = dispersionCharPoly2 D uBar γ kHat := by
  rw [Matrix.charpoly_fin_two, dispersionCharPoly2]
  have htr : Matrix.trace (dispersionMatrix D uBar γ kHat) =
      -((γ 0 0 * uBar 0 + γ 1 1 * uBar 1) * kHat + (D 0 + D 1)) := by
    simp [Matrix.trace, Fin.sum_univ_two, dispersionMatrix_apply]
    ring
  have hdet : Matrix.det (dispersionMatrix D uBar γ kHat) =
      (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * uBar 0 * uBar 1 * kHat ^ 2 +
        (D 0 * γ 1 1 * uBar 1 + D 1 * γ 0 0 * uBar 0) * kHat + D 0 * D 1 := by
    simp [Matrix.det_fin_two, dispersionMatrix_apply]
    ring
  rw [htr, hdet, map_neg, neg_mul, sub_neg_eq_add, add_assoc]

/-- Exact root characterization for the $N=2$ dispersion matrix
(Section 2, `ems_giuntaetal.tex` lines 296–304). -/
theorem aeval_charpoly_dispersionMatrix_iff (D uBar : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (kHat : ℝ) (hγ : γ 0 1 = γ 1 0) (hu0 : 0 ≤ uBar 0) (hu1 : 0 ≤ uBar 1) (μ : ℝ) :
    Polynomial.aeval μ (Matrix.charpoly (dispersionMatrix D uBar γ kHat)) = 0 ↔
      μ = dispersionEigenvaluePlus D uBar γ kHat ∨
        μ = dispersionEigenvalueMinus D uBar γ kHat := by
  rw [charpoly_dispersionMatrix_eq, dispersionCharPoly2]
  simp only [map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]
  have hdisc := dispersionDiscriminant2_nonneg D uBar γ kHat hγ hu0 hu1
  have hsq : Real.sqrt (dispersionDiscriminant2 D uBar γ kHat) ^ 2 =
      dispersionDiscriminant2 D uBar γ kHat := Real.sq_sqrt hdisc
  have hfac : μ ^ 2 + ((γ 0 0 * uBar 0 + γ 1 1 * uBar 1) * kHat + (D 0 + D 1)) * μ +
      ((γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * uBar 0 * uBar 1 * kHat ^ 2 +
        (D 0 * γ 1 1 * uBar 1 + D 1 * γ 0 0 * uBar 0) * kHat + D 0 * D 1) =
      (μ - dispersionEigenvaluePlus D uBar γ kHat) *
        (μ - dispersionEigenvalueMinus D uBar γ kHat) := by
    rw [dispersionEigenvaluePlus, dispersionEigenvalueMinus]
    have hdisc_eq : Real.sqrt (dispersionDiscriminant2 D uBar γ kHat) ^ 2 =
        ((γ 0 0 * uBar 0 - γ 1 1 * uBar 1) ^ 2 + 4 * γ 0 1 * γ 1 0 * uBar 0 * uBar 1) * kHat ^ 2 +
          2 * (D 0 - D 1) * (γ 0 0 * uBar 0 - γ 1 1 * uBar 1) * kHat + (D 0 - D 1) ^ 2 := hsq
    linear_combination (1 / 4 : ℝ) * hdisc_eq
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Turing instability condition** (Section 2, `ems_giuntaetal.tex` line 307) in the symmetric
two-species case with `uBar 0 = 1`, `uBar 1 = 1`, `D 0 = D 1`, `γ 0 1 = γ 1 0`, `γ 0 0 = γ 1 1`:
$\lambda^+(\bm{\kappa}) > 0 \iff D_1 < -\gamma_{11}\hat{K} + |\gamma_{12}\hat{K}|$. -/
theorem dispersionEigenvaluePlus_pos_iff {D uBar : Fin 2 → ℝ} {γ : Matrix (Fin 2) (Fin 2) ℝ}
    {kHat : ℝ} (hu0 : uBar 0 = 1) (hu1 : uBar 1 = 1) (hD : D 0 = D 1)
    (hγ12 : γ 0 1 = γ 1 0) (hγ11 : γ 0 0 = γ 1 1) :
    0 < dispersionEigenvaluePlus D uBar γ kHat ↔
      D 0 < -γ 0 0 * kHat + |γ 0 1 * kHat| := by
  rw [dispersionEigenvaluePlus, dispersionDiscriminant2, hu0, hu1, ← hD, ← hγ12, ← hγ11]
  have hdisc : ((γ 0 0 * 1 - γ 0 0 * 1) ^ 2 + 4 * γ 0 1 * γ 0 1 * 1 * 1) * kHat ^ 2 +
      2 * (D 0 - D 0) * (γ 0 0 * 1 - γ 0 0 * 1) * kHat + (D 0 - D 0) ^ 2 =
      (2 * (γ 0 1 * kHat)) ^ 2 := by ring
  rw [hdisc, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos zero_lt_two]
  have hsimp : (-(γ 0 0 * 1 + γ 0 0 * 1) * kHat - (D 0 + D 0) + 2 * |γ 0 1 * kHat|) / 2 =
      -γ 0 0 * kHat + |γ 0 1 * kHat| - D 0 := by ring
  rw [hsimp, sub_pos]

/-- Local-limit ($kHat = 1$, $\gamma_{11} = \gamma_{22} = 0$, $\gamma_{12} = \gamma_{21}$)
linear stability equivalence:
$\lambda^+ < 0 \iff |\gamma_{12}| < \sqrt{D_1 D_2 / (\bar{u}_1 \bar{u}_2)}$. -/
theorem dispersionEigenvaluePlus_neg_iff_local {D uBar : Fin 2 → ℝ}
    {γ : Matrix (Fin 2) (Fin 2) ℝ} (hD0 : 0 < D 0) (hD1 : 0 < D 1)
    (hu0 : 0 < uBar 0) (hu1 : 0 < uBar 1) (hγ00 : γ 0 0 = 0) (hγ11 : γ 1 1 = 0)
    (hγ12 : γ 0 1 = γ 1 0) :
    dispersionEigenvaluePlus D uBar γ 1 < 0 ↔
      |γ 0 1| < Real.sqrt (D 0 * D 1 / (uBar 0 * uBar 1)) := by
  rw [dispersionEigenvaluePlus, dispersionDiscriminant2, hγ00, hγ11, ← hγ12]
  have hdisc : ((0 * uBar 0 - 0 * uBar 1) ^ 2 + 4 * γ 0 1 * γ 0 1 * uBar 0 * uBar 1) * 1 ^ 2 +
      2 * (D 0 - D 1) * (0 * uBar 0 - 0 * uBar 1) * 1 + (D 0 - D 1) ^ 2 =
      (D 0 - D 1) ^ 2 + 4 * γ 0 1 ^ 2 * (uBar 0 * uBar 1) := by ring
  have htrace : -(0 * uBar 0 + 0 * uBar 1) * 1 - (D 0 + D 1) = -(D 0 + D 1) := by ring
  rw [hdisc, htrace]
  constructor
  · intro hlt
    have hsqrt_lt :
        Real.sqrt ((D 0 - D 1) ^ 2 + 4 * γ 0 1 ^ 2 * (uBar 0 * uBar 1)) < D 0 + D 1 := by
      linarith
    have hsq_lt : (D 0 - D 1) ^ 2 + 4 * γ 0 1 ^ 2 * (uBar 0 * uBar 1) < (D 0 + D 1) ^ 2 :=
      (Real.sqrt_lt' (by positivity : 0 < D 0 + D 1)).mp hsqrt_lt
    have hγ_sq : γ 0 1 ^ 2 < D 0 * D 1 / (uBar 0 * uBar 1) := by
      have h4 : 4 * γ 0 1 ^ 2 * (uBar 0 * uBar 1) < 4 * (D 0 * D 1) := by linarith
      rw [lt_div_iff₀ (mul_pos hu0 hu1)]
      linarith
    rw [← Real.sqrt_sq (abs_nonneg (γ 0 1)), sq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hγ_sq
  · intro hlt
    have hγ_sq : γ 0 1 ^ 2 < D 0 * D 1 / (uBar 0 * uBar 1) := by
      have hsq : |γ 0 1| ^ 2 < (Real.sqrt (D 0 * D 1 / (uBar 0 * uBar 1))) ^ 2 :=
        sq_lt_sq'
          (by linarith [abs_nonneg (γ 0 1), Real.sqrt_nonneg (D 0 * D 1 / (uBar 0 * uBar 1))]) hlt
      rw [Real.sq_sqrt (by positivity), sq_abs] at hsq
      exact hsq
    have h4 : 4 * γ 0 1 ^ 2 * (uBar 0 * uBar 1) < 4 * (D 0 * D 1) := by
      have hmul := (lt_div_iff₀ (mul_pos hu0 hu1)).mp hγ_sq
      linarith
    have hsq_lt : (D 0 - D 1) ^ 2 + 4 * γ 0 1 ^ 2 * (uBar 0 * uBar 1) < (D 0 + D 1) ^ 2 := by
      linarith
    have hsqrt_lt :
        Real.sqrt ((D 0 - D 1) ^ 2 + 4 * γ 0 1 ^ 2 * (uBar 0 * uBar 1)) < D 0 + D 1 :=
      (Real.sqrt_lt' (by positivity)).mpr hsq_lt
    linarith

end LinearStability

end Papers.arxiv_2206_07398
