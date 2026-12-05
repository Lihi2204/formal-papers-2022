module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinliang Liu, Bo Xu, Shuhao Cao, Lei Zhang,
   "Mitigating spectral bias for the multiscale operator learning", arXiv:2210.10890 (v1),
   https://arxiv.org/abs/2210.10890v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.Analysis.PDE.DirichletProblem.ContinuousDependence
public import TauCeti.Analysis.PDE.Ellipticity.Basic

/-!
# Multiscale Elliptic, Navier--Stokes, and Helmholtz PDE Benchmarks

This module formalizes the mathematical partial differential equation (PDE) benchmarks and
well-posedness properties from Sections 3.1, 3.4, and 3.5 of Xinliang Liu, Bo Xu, Shuhao Cao,
and Lei Zhang, *"Mitigating spectral bias for the multiscale operator learning"*
(`arXiv:2210.10890v1`):

1. **Divergence-form elliptic PDE and Lax--Milgram solution operator (`Section 3.1`,
   `Equation (7)`, `v2_jcp.tex` lines 702--712)**:
   - Bounded square domains `unitSquareDomain` (`(0, 1)²`) and `symmSquareDomain` (`(-1, 1)²`) in
     `EuclideanSpace ℝ (Fin 2)` with explicit ball enclosures (`unitSquareDomain_subset_ball`,
     `symmSquareDomain_subset_ball`).
   - Uniformly elliptic scalar coefficient predicate `IsEllipticCoeff`, Lax--Milgram existence
     and uniqueness `existsUnique_darcyWeakSolution` in `H¹₀(Ω)` (`TauCeti.W1p0 volume Omega 2`),
     the coefficient-to-solution operator `darcySolutionOp` (`𝒮 : a ↦ u`), explicit `H¹₀(Ω)`
     energy stability (`norm_darcySolutionOp_le`), and Lipschitz continuous dependence on `a`
     (`norm_darcySolutionOp_sub_le`).
2. **Two-phase and multiscale trigonometric coefficients (`Sections 3.1.1--3.1.2`,
   `v2_jcp.tex` lines 716--735)**:
   - Piecewise-constant two-phase coefficient `twoPhaseCoeff` (`isEllipticCoeff_twoPhaseCoeff`),
     covering both *Darcy smooth* (`a_min = 3, a_max = 12`) and *Darcy rough*
     (`a_min = 2, a_max = 12`).
   - Six-scale trigonometric product coefficient `multiscaleTrigCoeff` on `(-1, 1)²`, proved
     smooth (`contDiff_multiscaleTrigCoeff`) and uniformly elliptic with exact bounds
     `(1 / 2) ^ 12 ≤ a(x) ≤ (3 / 2) ^ 12` (`multiscaleTrigCoeff_bounds`,
     `isEllipticCoeff_multiscaleTrigCoeff`), yielding well-posedness of the multiscale
     trigonometric benchmark (`existsUnique_darcyWeakSolution_multiscaleTrig`).
3. **2D Navier--Stokes vorticity--streamfunction formulation (`Section 3.4`,
   `v2_jcp.tex` lines 1056--1068)**:
   - Skew-gradient velocity `perpGrad` (`u = ∇^⊥ ψ`), Reynolds number `reynoldsNumber`
     (`Re = ρ u L / ν`), proof that `∇ · (∇^⊥ ψ) = 0` for `C²` streamfunctions
     (`div_perpGrad_eq_zero`), and the vorticity--streamfunction PDE predicate
     `IsVorticityStreamfunctionSolution`.
4. **Acoustic Helmholtz PDE (`Section 3.5`, `v2_jcp.tex` lines 1127--1139)**:
   - Heterogeneous wave-speed field `helmholtzWaveSpeed` (`c(x) = 20 + tanh(c̃(x))`), strict
     bounds `19 < c(x) < 21` (`helmholtzWaveSpeed_bounds`), and the Helmholtz boundary-value
     predicate `IsHelmholtzSolution` with `ω = 10³` on `(0, 1)²`.

## Source correspondence

- Section 3.1 (`v2_jcp.tex`, lines 702--712): `unitSquareDomain`,
  `IsEllipticCoeff`, `scalarMatrixCoeff`, `existsUnique_darcyWeakSolution`, `darcySolutionOp`,
  `norm_darcySolutionOp_le`, `norm_darcySolutionOp_sub_le`.
- Section 3.1.1 (`v2_jcp.tex`, lines 716--724): `twoPhaseCoeff`, `isEllipticCoeff_twoPhaseCoeff`,
  `isEllipticCoeff_darcySmooth`, `isEllipticCoeff_darcyRough`.
- Section 3.1.2 (`v2_jcp.tex`, lines 726--735): `symmSquareDomain`, `multiscaleTrigCoeff`,
  `multiscaleTrigCoeff_bounds`, `contDiff_multiscaleTrigCoeff`,
  `isEllipticCoeff_multiscaleTrigCoeff`, `existsUnique_darcyWeakSolution_multiscaleTrig`.
- Section 3.4 (`v2_jcp.tex`, lines 1056--1068): `perpGrad`, `divergence2D`, `laplacian2D`,
  `reynoldsNumber`, `div_perpGrad_eq_zero`, `IsVorticityStreamfunctionSolution`.
- Section 3.5 (`v2_jcp.tex`, lines 1127--1139): `helmholtzWaveSpeed`,
  `helmholtzWaveSpeed_bounds`, `IsHelmholtzSolution`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_10890

open MeasureTheory Set TopologicalSpace
open scoped Matrix

section Domains

/-- The open unit square `(0, 1)² ⊆ ℝ²` (`v2_jcp.tex` Sections 3.1 and 3.5). -/
def unitSquareSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1)}

/-- `unitSquareSet` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_unitSquareSet : IsOpen unitSquareSet := by
  let f0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  let f1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1
  have h0 : Continuous f0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous f1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have heq : unitSquareSet = (f0 ⁻¹' Ioo 0 1) ∩ (f1 ⁻¹' Ioo 0 1) := by
    ext x
    simp [unitSquareSet, f0, f1, mem_Ioo]
  rw [heq]
  exact (h0.isOpen_preimage _ isOpen_Ioo).inter (h1.isOpen_preimage _ isOpen_Ioo)

/-- `unitSquareSet` bundled as an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquareDomain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨unitSquareSet, isOpen_unitSquareSet⟩

/-- `unitSquareDomain` is enclosed in the open Euclidean ball `Metric.ball 0 2`. -/
theorem unitSquareDomain_subset_ball :
    (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 2 := by
  intro x hx
  simp only [unitSquareDomain, Opens.coe_mk, unitSquareSet, mem_ofPred_eq] at hx
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖x‖ ^ 2 < 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  nlinarith [norm_nonneg x]

/-- The open symmetric square `(-1, 1)² ⊆ ℝ²` (`v2_jcp.tex` Section 3.1.2, line 730). -/
def symmSquareSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (-1 < x 0 ∧ x 0 < 1) ∧ (-1 < x 1 ∧ x 1 < 1)}

/-- `symmSquareSet` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_symmSquareSet : IsOpen symmSquareSet := by
  let f0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  let f1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1
  have h0 : Continuous f0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous f1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have heq : symmSquareSet = (f0 ⁻¹' Ioo (-1) 1) ∩ (f1 ⁻¹' Ioo (-1) 1) := by
    ext x
    simp [symmSquareSet, f0, f1, mem_Ioo]
  rw [heq]
  exact (h0.isOpen_preimage _ isOpen_Ioo).inter (h1.isOpen_preimage _ isOpen_Ioo)

/-- `symmSquareSet` bundled as an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
def symmSquareDomain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨symmSquareSet, isOpen_symmSquareSet⟩

/-- `symmSquareDomain` is enclosed in the open Euclidean ball `Metric.ball 0 2`. -/
theorem symmSquareDomain_subset_ball :
    (symmSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 2 := by
  intro x hx
  simp only [symmSquareDomain, Opens.coe_mk, symmSquareSet, mem_ofPred_eq] at hx
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖x‖ ^ 2 < 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  nlinarith [norm_nonneg x]

end Domains

section DarcyEllipticPDE

/-- Uniformly elliptic measurable scalar coefficient `0 < aMin ≤ a(x) ≤ aMax` on `Ω`
(`v2_jcp.tex` Section 3.1, line 711). -/
def IsEllipticCoeff (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (a : EuclideanSpace ℝ (Fin 2) → ℝ) (aMin aMax : ℝ) : Prop :=
  0 < aMin ∧ aMin ≤ aMax ∧ AEStronglyMeasurable a (volume.restrict Ω) ∧
    ∀ x ∈ Ω, aMin ≤ a x ∧ a x ≤ aMax

/-- Isotropic `2 × 2` matrix diffusion field `x ↦ a(x) I₂` corresponding to `-∇ · (a ∇u)`. -/
def scalarMatrixCoeff (a : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  a x • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- An `IsEllipticCoeff` scalar field induces a `TauCeti.PDE.UniformlyEllipticOn` isotropic
matrix coefficient field with the same constants `aMin` and `aMax`. -/
theorem IsEllipticCoeff.uniformlyEllipticOn {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {a : EuclideanSpace ℝ (Fin 2) → ℝ} {aMin aMax : ℝ}
    (ha : IsEllipticCoeff Ω a aMin aMax) :
    TauCeti.PDE.UniformlyEllipticOn Ω (scalarMatrixCoeff a) aMin aMax :=
  TauCeti.PDE.uniformlyEllipticOn_smul_one Ω a ha.1 ha.2.1 (fun _ hx ↦ ha.2.2.2 _ hx)

/-- Measurability of `scalarMatrixCoeff a` on `Ω` from `IsEllipticCoeff`. -/
theorem IsEllipticCoeff.aestronglyMeasurable_scalarMatrixCoeff
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {a : EuclideanSpace ℝ (Fin 2) → ℝ} {aMin aMax : ℝ}
    (ha : IsEllipticCoeff Ω a aMin aMax) :
    AEStronglyMeasurable (scalarMatrixCoeff a) (volume.restrict Ω) :=
  ha.2.2.1.smul aestronglyMeasurable_const

/-- **Lax--Milgram well-posedness for the divergence-form elliptic PDE (`v2_jcp.tex`
Equation `(7)`, line 711)**: for any bounded open domain `Ω ⊆ Metric.ball z R` in `ℝ²`, any
uniformly elliptic scalar coefficient `a` (`0 < aMin ≤ a(x) ≤ aMax`), and any forcing
`f ∈ L²(Ω)`, there exists a unique weak solution `u ∈ H¹₀(Ω)` to `-∇ · (a ∇u) = f` in `Ω`,
`u = 0` on `∂Ω`. -/
theorem existsUnique_darcyWeakSolution (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    {z : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball z R)
    {a : EuclideanSpace ℝ (Fin 2) → ℝ} {aMin aMax : ℝ}
    (ha : IsEllipticCoeff (Omega : Set (EuclideanSpace ℝ (Fin 2))) a aMin aMax)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃! u : TauCeti.W1p0 volume Omega 2,
      TauCeti.PDE.IsWeakSolutionDirichlet (scalarMatrixCoeff a) 0 0 f u :=
  TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball
    (b := 0) (c := 0) ha.uniformlyEllipticOn ha.aestronglyMeasurable_scalarMatrixCoeff
    aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp)
    (fun _ _ ↦ le_rfl) hball (by simp [ha.1]) f

/-- The parameter-to-solution operator `𝒮 : a ↦ u ∈ H¹₀(Ω)` defined via Lax--Milgram for the
divergence-form elliptic equation `-∇ · (a ∇u) = f` (`v2_jcp.tex` line 711). -/
noncomputable def darcySolutionOp (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    {z : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball z R)
    {a : EuclideanSpace ℝ (Fin 2) → ℝ} {aMin aMax : ℝ}
    (ha : IsEllipticCoeff (Omega : Set (EuclideanSpace ℝ (Fin 2))) a aMin aMax)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))) :
    TauCeti.W1p0 volume Omega 2 :=
  Classical.choose (existsUnique_darcyWeakSolution Omega hball ha f)

/-- `darcySolutionOp` is a weak Dirichlet solution of `-∇ · (a ∇u) = f`. -/
theorem darcySolutionOp_spec (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    {z : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball z R)
    {a : EuclideanSpace ℝ (Fin 2) → ℝ} {aMin aMax : ℝ}
    (ha : IsEllipticCoeff (Omega : Set (EuclideanSpace ℝ (Fin 2))) a aMin aMax)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))) :
    TauCeti.PDE.IsWeakSolutionDirichlet (scalarMatrixCoeff a) 0 0 f
      (darcySolutionOp Omega hball ha f) :=
  (Classical.choose_spec (existsUnique_darcyWeakSolution Omega hball ha f)).1

/-- Uniqueness of `darcySolutionOp`: any weak Dirichlet solution agrees with `darcySolutionOp`. -/
theorem darcySolutionOp_unique (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    {z : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball z R)
    {a : EuclideanSpace ℝ (Fin 2) → ℝ} {aMin aMax : ℝ}
    (ha : IsEllipticCoeff (Omega : Set (EuclideanSpace ℝ (Fin 2))) a aMin aMax)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    {u : TauCeti.W1p0 volume Omega 2}
    (hu : TauCeti.PDE.IsWeakSolutionDirichlet (scalarMatrixCoeff a) 0 0 f u) :
    u = darcySolutionOp Omega hball ha f :=
  (Classical.choose_spec (existsUnique_darcyWeakSolution Omega hball ha f)).2 u hu

private lemma darcy_coercivity_bound (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    {z : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball z R)
    {a : EuclideanSpace ℝ (Fin 2) → ℝ} {aMin aMax : ℝ}
    (ha : IsEllipticCoeff (Omega : Set (EuclideanSpace ℝ (Fin 2))) a aMin aMax) :
    ∀ w : TauCeti.W1p0 volume Omega 2,
      (aMin / (2 * ((2 * R) ^ 2 + 1))) *
        @Norm.norm (TauCeti.W1p0 volume Omega 2)
          TauCeti.W1p0.instNormedAddCommGroup.toNorm w ^ 2 ≤
        TauCeti.PDE.energyFormH1 (scalarMatrixCoeff a) 0 0
          (w : TauCeti.W1p volume Omega 2) (w : TauCeti.W1p volume Omega 2) := by
  intro w
  have hcoerc :=
    TauCeti.PDE.UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_subset_ball
      (b := 0) (c := 0) ha.uniformlyEllipticOn ha.aestronglyMeasurable_scalarMatrixCoeff
      aestronglyMeasurable_const aestronglyMeasurable_const
      (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp)
      (fun _ _ ↦ le_rfl) hball w.2
  have hconst :
      (aMin ^ 2 - 0 ^ 2 * (2 * R) ^ 2) / (2 * aMin * ((2 * R) ^ 2 + 1)) =
        aMin / (2 * ((2 * R) ^ 2 + 1)) := by
    have haMin_ne : aMin ≠ 0 := ha.1.ne'
    have hden_ne : (2 * R) ^ 2 + 1 ≠ 0 := by positivity
    field_simp [haMin_ne, hden_ne]
    ring
  have hnorm :
      @Norm.norm (TauCeti.W1p0 volume Omega 2) TauCeti.W1p0.instNormedAddCommGroup.toNorm w =
        ‖(w : TauCeti.W1p volume Omega 2)‖ :=
    (Submodule.norm_coe w).symm
  rw [hnorm, ← hconst]
  exact hcoerc

/-- **$H_0^1(\Omega)$ stability bound for `darcySolutionOp`**:
`‖𝒮(a)‖_{H¹₀(Ω)} ≤ ‖f‖_{L²(Ω)} / (aMin / (2 ((2 R)² + 1)))`. -/
theorem norm_darcySolutionOp_le (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    {z : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball z R)
    {a : EuclideanSpace ℝ (Fin 2) → ℝ} {aMin aMax : ℝ}
    (ha : IsEllipticCoeff (Omega : Set (EuclideanSpace ℝ (Fin 2))) a aMin aMax)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))) :
    @Norm.norm (TauCeti.W1p0 volume Omega 2) TauCeti.W1p0.instNormedAddCommGroup.toNorm
      (darcySolutionOp Omega hball ha f) ≤
      ‖f‖ / (aMin / (2 * ((2 * R) ^ 2 + 1))) := by
  have hC : 0 < aMin / (2 * ((2 * R) ^ 2 + 1)) := by
    have haMin := ha.1
    positivity
  exact TauCeti.PDE.norm_le_of_isWeakSolutionDirichlet hC
    (darcy_coercivity_bound Omega hball ha) (darcySolutionOp_spec Omega hball ha f)

/-- **Lipschitz continuous dependence of `𝒮(a)` on the coefficient `a ∈ L^∞(Ω)`**:
if `|a(x) - a'(x)| ≤ Λ` a.e. on `Ω`, then `‖𝒮(a) - 𝒮(a')‖_{H¹₀(Ω)} ≤ Λ ‖f‖_{L²(Ω)} / C²`
where `C = aMin / (2 ((2 R)² + 1))`. -/
theorem norm_darcySolutionOp_sub_le (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    {z : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball z R)
    {a a' : EuclideanSpace ℝ (Fin 2) → ℝ} {aMin aMax Lam : ℝ}
    (ha : IsEllipticCoeff (Omega : Set (EuclideanSpace ℝ (Fin 2))) a aMin aMax)
    (ha' : IsEllipticCoeff (Omega : Set (EuclideanSpace ℝ (Fin 2))) a' aMin aMax)
    (hLam : 0 ≤ Lam)
    (hdiff : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      |a x - a' x| ≤ Lam)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))) :
    @Norm.norm (TauCeti.W1p0 volume Omega 2) TauCeti.W1p0.instNormedAddCommGroup.toNorm
      (darcySolutionOp Omega hball ha f - darcySolutionOp Omega hball ha' f) ≤
      Lam * ‖f‖ / (aMin / (2 * ((2 * R) ^ 2 + 1))) ^ 2 := by
  have hC : 0 < aMin / (2 * ((2 * R) ^ 2 + 1)) := by
    have haMin := ha.1
    positivity
  have hcoeff := TauCeti.PDE.memLp_energyIntegrand_of_bounds (b := 0) (c := 0)
    ha.uniformlyEllipticOn.upper_nonneg
    ha.aestronglyMeasurable_scalarMatrixCoeff aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η ξ ↦ ha.uniformlyEllipticOn.upper_bound hx η ξ) (beta := 0) (fun _ _ ↦ by simp)
    (gamma := 0) (fun _ _ ↦ by simp)
  have hcoeff' := TauCeti.PDE.memLp_energyIntegrand_of_bounds (b := 0) (c := 0)
    ha'.uniformlyEllipticOn.upper_nonneg
    ha'.aestronglyMeasurable_scalarMatrixCoeff aestronglyMeasurable_const
    aestronglyMeasurable_const
    (fun _ hx η ξ ↦ ha'.uniformlyEllipticOn.upper_bound hx η ξ) (beta := 0) (fun _ _ ↦ by simp)
    (gamma := 0) (fun _ _ ↦ by simp)
  have hmat_diff :
      ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ η ξ : EuclideanSpace ℝ (Fin 2),
          |η ⬝ᵥ ((scalarMatrixCoeff a x - scalarMatrixCoeff a' x) *ᵥ ξ)| ≤
            Lam * ‖η‖ * ‖ξ‖ := by
    filter_upwards [hdiff] with x hx η ξ
    have hsub : scalarMatrixCoeff a x - scalarMatrixCoeff a' x =
        (a x - a' x) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [scalarMatrixCoeff, sub_smul]
    rw [hsub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, abs_mul]
    have hinner : |η ⬝ᵥ ξ| ≤ ‖η‖ * ‖ξ‖ := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        abs_real_inner_le_norm η ξ
    calc
      |a x - a' x| * |η ⬝ᵥ ξ| ≤ Lam * (‖η‖ * ‖ξ‖) :=
        mul_le_mul hx hinner (abs_nonneg _) hLam
      _ = Lam * ‖η‖ * ‖ξ‖ := by ring
  have h := TauCeti.PDE.norm_sub_le_of_isWeakSolutionDirichlet hcoeff hcoeff'
    hC (darcy_coercivity_bound Omega hball ha) hC (darcy_coercivity_bound Omega hball ha')
    hLam hmat_diff (beta := 0) le_rfl (Filter.Eventually.of_forall fun _ ↦ by simp)
    (gamma := 0) le_rfl (Filter.Eventually.of_forall fun _ ↦ by simp)
    (darcySolutionOp_spec Omega hball ha f) (darcySolutionOp_spec Omega hball ha' f)
  simpa [sq] using h

end DarcyEllipticPDE

section TwoPhaseAndMultiscaleCoeff

/-- Two-phase piecewise-constant diffusion coefficient `a(x) = aMax` if `0 ≤ g(x)` and `aMin`
otherwise (`v2_jcp.tex` Section 3.1.1, line 720). -/
noncomputable def twoPhaseCoeff (aMin aMax : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  by
    classical
    exact if 0 ≤ g x then aMax else aMin

/-- Any measurable threshold field `g` produces a uniformly elliptic two-phase coefficient
`twoPhaseCoeff aMin aMax g` whenever `0 < aMin ≤ aMax`. -/
theorem isEllipticCoeff_twoPhaseCoeff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {aMin aMax : ℝ} (haMin : 0 < aMin) (horder : aMin ≤ aMax)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict Ω)) :
    IsEllipticCoeff Ω (twoPhaseCoeff aMin aMax g) aMin aMax := by
  refine ⟨haMin, horder, ?_, ?_⟩
  · have hmeasSet : MeasurableSet (Ici (0 : ℝ)) := measurableSet_Ici
    have hmeas_ind : Measurable (Set.indicator (Ici (0 : ℝ)) (fun _ : ℝ ↦ aMax - aMin)) :=
      measurable_const.indicator hmeasSet
    have heq :
        twoPhaseCoeff aMin aMax g =
          fun x ↦ aMin + Set.indicator (Ici (0 : ℝ)) (fun _ : ℝ ↦ aMax - aMin) (g x) := by
      ext x
      simp only [twoPhaseCoeff, Set.indicator, mem_Ici]
      split_ifs <;> ring
    rw [heq]
    exact aestronglyMeasurable_const.add
      (hmeas_ind.comp_aemeasurable hg.aemeasurable).aestronglyMeasurable
  · intro x _
    simp only [twoPhaseCoeff]
    split_ifs
    · exact ⟨horder, le_rfl⟩
    · exact ⟨le_rfl, horder⟩

/-- *Darcy smooth* two-phase benchmark (`aMin = 3`, `aMax = 12`, contrast ratio `4`,
`v2_jcp.tex` Section 3.1.1, line 723). -/
theorem isEllipticCoeff_darcySmooth {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (unitSquareDomain : Set _))) :
    IsEllipticCoeff (unitSquareDomain : Set _) (twoPhaseCoeff 3 12 g) 3 12 :=
  isEllipticCoeff_twoPhaseCoeff (by norm_num) (by norm_num) hg

/-- *Darcy rough* two-phase benchmark (`aMin = 2`, `aMax = 12`, contrast ratio `6`,
`v2_jcp.tex` Section 3.1.1, line 723). -/
theorem isEllipticCoeff_darcyRough {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (unitSquareDomain : Set _))) :
    IsEllipticCoeff (unitSquareDomain : Set _) (twoPhaseCoeff 2 12 g) 2 12 :=
  isEllipticCoeff_twoPhaseCoeff (by norm_num) (by norm_num) hg

/-- Six-scale trigonometric diffusion coefficient on `D = (-1, 1)²` (`v2_jcp.tex`
Section 3.1.2, line 732):
`a(x) = ∏_{k=1}^6 (1 + (1 / 2) cos(a_k π (x₁ + x₂))) (1 + (1 / 2) sin(a_k π (x₂ - 3 x₁)))`. -/
noncomputable def multiscaleTrigCoeff (freq : Fin 6 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∏ k : Fin 6,
    (1 + (1 / 2 : ℝ) * Real.cos (freq k * Real.pi * (x 0 + x 1))) *
      (1 + (1 / 2 : ℝ) * Real.sin (freq k * Real.pi * (x 1 - 3 * x 0)))

private lemma trig_factor_bounds (θ : ℝ) :
    (1 / 2 : ℝ) ≤ 1 + (1 / 2 : ℝ) * Real.cos θ ∧
      1 + (1 / 2 : ℝ) * Real.cos θ ≤ (3 / 2 : ℝ) := by
  have h1 := Real.neg_one_le_cos θ
  have h2 := Real.cos_le_one θ
  constructor <;> linarith

private lemma sin_factor_bounds (θ : ℝ) :
    (1 / 2 : ℝ) ≤ 1 + (1 / 2 : ℝ) * Real.sin θ ∧
      1 + (1 / 2 : ℝ) * Real.sin θ ≤ (3 / 2 : ℝ) := by
  have h1 := Real.neg_one_le_sin θ
  have h2 := Real.sin_le_one θ
  constructor <;> linarith

/-- **Exact pointwise ellipticity bounds for `multiscaleTrigCoeff`**: for every frequency tuple
`freq : Fin 6 → ℝ` and every `x ∈ ℝ²`, `(1 / 2) ^ 12 ≤ multiscaleTrigCoeff freq x ≤ (3 / 2) ^ 12`
(contrast ratio `3 ^ 12 = 531441`). -/
theorem multiscaleTrigCoeff_bounds (freq : Fin 6 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 : ℝ) ^ 12 ≤ multiscaleTrigCoeff freq x ∧
      multiscaleTrigCoeff freq x ≤ (3 / 2 : ℝ) ^ 12 := by
  have hfactor (k : Fin 6) :
      (1 / 4 : ℝ) ≤
        (1 + (1 / 2 : ℝ) * Real.cos (freq k * Real.pi * (x 0 + x 1))) *
          (1 + (1 / 2 : ℝ) * Real.sin (freq k * Real.pi * (x 1 - 3 * x 0))) ∧
      (1 + (1 / 2 : ℝ) * Real.cos (freq k * Real.pi * (x 0 + x 1))) *
          (1 + (1 / 2 : ℝ) * Real.sin (freq k * Real.pi * (x 1 - 3 * x 0))) ≤
        (9 / 4 : ℝ) := by
    have hc := trig_factor_bounds (freq k * Real.pi * (x 0 + x 1))
    have hs := sin_factor_bounds (freq k * Real.pi * (x 1 - 3 * x 0))
    constructor <;> nlinarith
  have hprod_lo :
      (∏ _k : Fin 6, (1 / 4 : ℝ)) ≤ multiscaleTrigCoeff freq x := by
    refine Finset.prod_le_prod₀ (s := Finset.univ)
      (fun _ _ ↦ by norm_num) (fun k _ ↦ (hfactor k).1)
  have hprod_hi :
      multiscaleTrigCoeff freq x ≤ ∏ _k : Fin 6, (9 / 4 : ℝ) := by
    refine Finset.prod_le_prod₀ (s := Finset.univ)
      (fun k _ ↦ (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (hfactor k).1)
      (fun k _ ↦ (hfactor k).2)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_lo hprod_hi
  constructor
  · calc
      (1 / 2 : ℝ) ^ 12 = (1 / 4 : ℝ) ^ 6 := by norm_num
      _ ≤ multiscaleTrigCoeff freq x := hprod_lo
  · calc
      multiscaleTrigCoeff freq x ≤ (9 / 4 : ℝ) ^ 6 := hprod_hi
      _ = (3 / 2 : ℝ) ^ 12 := by norm_num

/-- `multiscaleTrigCoeff freq` is `C^∞` smooth on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_multiscaleTrigCoeff (freq : Fin 6 → ℝ) :
    ContDiff ℝ ⊤ (multiscaleTrigCoeff freq) := by
  have h0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap).contDiff
  have h1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap).contDiff
  refine contDiff_prod (t := Finset.univ) fun k _ ↦ ?_
  have harg1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      freq k * Real.pi * (x 0 + x 1)) :=
    contDiff_const.mul (h0.add h1)
  have harg2 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      freq k * Real.pi * (x 1 - 3 * x 0)) :=
    contDiff_const.mul (h1.sub (contDiff_const.mul h0))
  exact (contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp harg1))).mul
    (contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp harg2)))

/-- `multiscaleTrigCoeff freq` satisfies `IsEllipticCoeff` on `symmSquareDomain = (-1, 1)²`
with lower bound `(1 / 2) ^ 12` and upper bound `(3 / 2) ^ 12`. -/
theorem isEllipticCoeff_multiscaleTrigCoeff (freq : Fin 6 → ℝ) :
    IsEllipticCoeff (symmSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))
      (multiscaleTrigCoeff freq) ((1 / 2) ^ 12) ((3 / 2) ^ 12) := by
  refine ⟨by norm_num, by norm_num, ?_, fun x _ ↦ multiscaleTrigCoeff_bounds freq x⟩
  exact (contDiff_multiscaleTrigCoeff freq).continuous.aestronglyMeasurable

/-- Well-posedness of the multiscale trigonometric elliptic benchmark on `D = (-1, 1)²`
(`v2_jcp.tex` Section 3.1.2, lines 730--735). -/
theorem existsUnique_darcyWeakSolution_multiscaleTrig (freq : Fin 6 → ℝ)
    (f : Lp ℝ 2 (volume.restrict (symmSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃! u : TauCeti.W1p0 volume symmSquareDomain 2,
      TauCeti.PDE.IsWeakSolutionDirichlet (scalarMatrixCoeff (multiscaleTrigCoeff freq)) 0 0 f u :=
  existsUnique_darcyWeakSolution symmSquareDomain symmSquareDomain_subset_ball
    (isEllipticCoeff_multiscaleTrigCoeff freq) f

end TwoPhaseAndMultiscaleCoeff

section NavierStokesAndHelmholtz

/-- Skew-gradient (perp-gradient) velocity field `u = ∇^⊥ ψ = (-∂₂ ψ, ∂₁ ψ)` associated with a
2D streamfunction `ψ` (`v2_jcp.tex` Section 3.4, line 1056). -/
noncomputable def perpGrad (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-fderiv ℝ ψ x (EuclideanSpace.single 1 1)) • EuclideanSpace.single 0 1 +
    (fderiv ℝ ψ x (EuclideanSpace.single 0 1)) • EuclideanSpace.single 1 1

/-- 2D divergence `∇ · u = ∂₁ u₁ + ∂₂ u₂` of a vector field `u : ℝ² → ℝ²`. -/
noncomputable def divergence2D (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single 0 1) 0 + fderiv ℝ u x (EuclideanSpace.single 1 1) 1

/-- 2D Laplacian `Δ w = ∂₁² w + ∂₂² w` of a scalar field `w : ℝ² → ℝ`. -/
noncomputable def laplacian2D (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1) +
    fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 1 1)

/-- Reynolds number `Re := ρ u L / ν` (`v2_jcp.tex` Section 3.4, line 1066). -/
noncomputable def reynoldsNumber (ρ u L ν : ℝ) : ℝ :=
  ρ * u * L / ν

/-- When `ρ = 1` and `L = 1`, `reynoldsNumber 1 u 1 ν = u / ν` (`v2_jcp.tex` line 1067). -/
@[simp]
theorem reynoldsNumber_unit (u ν : ℝ) : reynoldsNumber 1 u 1 ν = u / ν := by
  simp [reynoldsNumber]

/-- **Incompressibility of streamfunction velocity**: for any `C²` streamfunction `ψ` at `x ∈ ℝ²`,
the skew-gradient velocity `u = ∇^⊥ ψ` is identically divergence-free (`∇ · (∇^⊥ ψ)(x) = 0`,
`v2_jcp.tex` lines 1056--1061). -/
theorem div_perpGrad_eq_zero {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hψ : ContDiffAt ℝ 2 ψ x) :
    divergence2D (perpGrad ψ) x = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hdf : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (le_refl _)).differentiableAt one_ne_zero
  have hd0 : HasFDerivAt (fun y ↦ fderiv ℝ ψ y e₀)
      ((fderiv ℝ (fderiv ℝ ψ) x).flip e₀) x :=
    (hdf.hasFDerivAt.clm_apply (hasFDerivAt_const e₀ x)).congr_fderiv (by ext v; simp)
  have hd1 : HasFDerivAt (fun y ↦ fderiv ℝ ψ y e₁)
      ((fderiv ℝ (fderiv ℝ ψ) x).flip e₁) x :=
    (hdf.hasFDerivAt.clm_apply (hasFDerivAt_const e₁ x)).congr_fderiv (by ext v; simp)
  have hperp : HasFDerivAt (perpGrad ψ)
      ((-((fderiv ℝ (fderiv ℝ ψ) x).flip e₁)).smulRight e₀ +
       (((fderiv ℝ (fderiv ℝ ψ) x).flip e₀)).smulRight e₁) x :=
    (hd1.neg.smul_const e₀).add (hd0.smul_const e₁)
  have hfderiv : fderiv ℝ (perpGrad ψ) x =
      (-((fderiv ℝ (fderiv ℝ ψ) x).flip e₁)).smulRight e₀ +
      (((fderiv ℝ (fderiv ℝ ψ) x).flip e₀)).smulRight e₁ :=
    hperp.fderiv
  have hsymm : fderiv ℝ (fderiv ℝ ψ) x e₀ e₁ = fderiv ℝ (fderiv ℝ ψ) x e₁ e₀ :=
    (hψ.isSymmSndFDerivAt (by simp)).eq e₀ e₁
  have he00 : e₀ 0 = 1 := by simp [e₀]
  have he01 : e₀ 1 = 0 := by simp [e₀]
  have he10 : e₁ 0 = 0 := by simp [e₁]
  have he11 : e₁ 1 = 1 := by simp [e₁]
  unfold divergence2D
  change fderiv ℝ (perpGrad ψ) x e₀ 0 + fderiv ℝ (perpGrad ψ) x e₁ 1 = 0
  rw [hfderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply,
    add_apply, neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    he00, he01, he10, he11, mul_one, mul_zero, add_zero, zero_add]
  linarith

/-- Classical vorticity--streamfunction solution predicate for the 2D Navier--Stokes equations
`∂_t ω + (∇^⊥ ψ) · ∇ ω = ν Δ ω + f` and `Δ ψ + ω = 0` (`v2_jcp.tex` Section 3.4,
lines 1058--1064). -/
def IsVorticityStreamfunctionSolution (ν : ℝ)
    (vort ψ f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
    deriv (fun s ↦ vort x s) t +
      (perpGrad (fun y ↦ ψ y t) x 0 *
        fderiv ℝ (fun y ↦ vort y t) x (EuclideanSpace.single 0 1) +
       perpGrad (fun y ↦ ψ y t) x 1 *
        fderiv ℝ (fun y ↦ vort y t) x (EuclideanSpace.single 1 1)) =
      ν * laplacian2D (fun y ↦ vort y t) x + f x t ∧
    laplacian2D (fun y ↦ ψ y t) x + vort x t = 0

/-- Heterogeneous acoustic wave-speed field `c(x) = 20 + tanh(c̃(x))` (`v2_jcp.tex`
Section 3.5, line 1137). -/
noncomputable def helmholtzWaveSpeed (cTilde : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  20 + Real.tanh (cTilde x)

/-- **Uniform strict wave-speed bounds**: for every field `c̃ : ℝ² → ℝ` and every `x ∈ ℝ²`,
`19 < c(x) < 21` and `1 / 21² < 1 / c(x)² < 1 / 19²`. -/
theorem helmholtzWaveSpeed_bounds (cTilde : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (19 < helmholtzWaveSpeed cTilde x ∧ helmholtzWaveSpeed cTilde x < 21) ∧
      (1 / (21 : ℝ) ^ 2 < 1 / (helmholtzWaveSpeed cTilde x) ^ 2 ∧
       1 / (helmholtzWaveSpeed cTilde x) ^ 2 < 1 / (19 : ℝ) ^ 2) := by
  have hcosh : 0 < Real.cosh (cTilde x) := Real.cosh_pos (cTilde x)
  have hsinh_lt : Real.sinh (cTilde x) < Real.cosh (cTilde x) := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-cTilde x)]
  have hneg_lt_sinh : -Real.cosh (cTilde x) < Real.sinh (cTilde x) := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (cTilde x)]
  have htanh_lt : Real.tanh (cTilde x) < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one hcosh]
    exact hsinh_lt
  have hneg_lt_tanh : -1 < Real.tanh (cTilde x) := by
    rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ hcosh]
    linarith
  have hlo : 19 < helmholtzWaveSpeed cTilde x := by
    unfold helmholtzWaveSpeed; linarith
  have hhi : helmholtzWaveSpeed cTilde x < 21 := by
    unfold helmholtzWaveSpeed; linarith
  refine ⟨⟨hlo, hhi⟩, ?_, ?_⟩
  · exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  · exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

/-- Classical solution predicate for the acoustic Helmholtz boundary-value problem on
`Ω = (0, 1)²` with frequency `ω` (`ω = 10³` in `v2_jcp.tex` Section 3.5, lines 1130--1136):
`(-Δ - ω² / c²(x)) u(x) = 0` in `Ω`, `∂_n u = 0` on the bottom, left, and right sides
`{x₁ = 0}`, `{x₀ = 0}`, `{x₀ = 1}`, and `∂_n u = 1` on the top side `{x₁ = 1}`. -/
def IsHelmholtzSolution (freq : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
    -laplacian2D u x - (freq ^ 2 / (c x) ^ 2) * u x = 0) ∧
  (∀ x : EuclideanSpace ℝ (Fin 2), 0 < x 0 → x 0 < 1 → x 1 = 0 →
    -fderiv ℝ u x (EuclideanSpace.single 1 1) = 0) ∧
  (∀ x : EuclideanSpace ℝ (Fin 2), x 0 = 0 → 0 < x 1 → x 1 < 1 →
    -fderiv ℝ u x (EuclideanSpace.single 0 1) = 0) ∧
  (∀ x : EuclideanSpace ℝ (Fin 2), x 0 = 1 → 0 < x 1 → x 1 < 1 →
    fderiv ℝ u x (EuclideanSpace.single 0 1) = 0) ∧
  (∀ x : EuclideanSpace ℝ (Fin 2), 0 < x 0 → x 0 < 1 → x 1 = 1 →
    fderiv ℝ u x (EuclideanSpace.single 1 1) = 1)

/-- Well-posedness witness for the *Darcy rough* two-phase benchmark (`aMin = 2, aMax = 12`)
with a sharp interface `x₀ = 1 / 2` across `unitSquareDomain = (0, 1)²`. -/
theorem existsUnique_darcyWeakSolution_darcyRough_step
    (f : Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃! u : TauCeti.W1p0 volume unitSquareDomain 2,
      TauCeti.PDE.IsWeakSolutionDirichlet
        (scalarMatrixCoeff (twoPhaseCoeff 2 12 (fun x ↦ x 0 - (1 / 2 : ℝ)))) 0 0 f u := by
  have hg : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - (1 / 2 : ℝ))
      (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub continuous_const).aestronglyMeasurable
  exact existsUnique_darcyWeakSolution unitSquareDomain unitSquareDomain_subset_ball
    (isEllipticCoeff_darcyRough hg) f

/-- Steady Taylor--Green streamfunction `ψ(x, t) = cos(x₀) cos(x₁)` on `ℝ² × ℝ`. -/
noncomputable def taylorGreenStreamfunction (x : EuclideanSpace ℝ (Fin 2)) (_t : ℝ) : ℝ :=
  Real.cos (x 0) * Real.cos (x 1)

/-- Steady Taylor--Green vorticity `ω(x, t) = 2 cos(x₀) cos(x₁)` satisfying `Δψ + ω = 0`. -/
noncomputable def taylorGreenVorticity (x : EuclideanSpace ℝ (Fin 2)) (_t : ℝ) : ℝ :=
  2 * Real.cos (x 0) * Real.cos (x 1)

/-- Steady Taylor--Green forcing `f(x, t) = 4 ν cos(x₀) cos(x₁)`. -/
noncomputable def taylorGreenForcing (ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (_t : ℝ) : ℝ :=
  4 * ν * Real.cos (x 0) * Real.cos (x 1)

private noncomputable def coordProjCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private lemma hasFDerivAt_coord0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (coordProjCLM 0) x :=
  (coordProjCLM 0).hasFDerivAt

private lemma hasFDerivAt_coord1 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (coordProjCLM 1) x :=
  (coordProjCLM 1).hasFDerivAt

private lemma fderiv_coord_lincomb_single (α β : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2))
    (hf : HasFDerivAt f (α • coordProjCLM 0 + β • coordProjCLM 1) x) (i : Fin 2) :
    fderiv ℝ f x (EuclideanSpace.single i 1) =
      α * (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 +
      β * (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [hf.fderiv]
  simp only [add_apply, smul_apply, coordProjCLM,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

private lemma hasFDerivAt_trig_prod (a c : ℝ) (g₀ g₁ : ℝ → ℝ) (g₀' g₁' : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2))
    (hg₀ : HasDerivAt g₀ (g₀' (x 0)) (x 0)) (hg₁ : HasDerivAt g₁ (g₁' (x 1)) (x 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * g₀ (y 0) * g₁ (y 1) + c)
      ((a * g₀' (x 0) * g₁ (x 1)) • coordProjCLM 0 +
       (a * g₀ (x 0) * g₁' (x 1)) • coordProjCLM 1) x := by
  have h0 := hg₀.comp_hasFDerivAt x (hasFDerivAt_coord0 x)
  have h1 := hg₁.comp_hasFDerivAt x (hasFDerivAt_coord1 x)
  refine (((hasFDerivAt_const a x).mul h0).mul h1 |>.add (hasFDerivAt_const c x)).congr_fderiv ?_
  ext v
  simp only [coordProjCLM, FunLike.coe_add, FunLike.coe_smul, zero_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_apply, ContinuousLinearMap.proj_apply,
    Pi.add_apply, Pi.smul_apply, Function.comp_apply, Pi.mul_apply, smul_eq_mul]
  ring

private lemma fderiv_cos_prod_e0 (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * Real.cos (y 0) * Real.cos (y 1) + b) x
      (EuclideanSpace.single 0 1) = -a * Real.sin (x 0) * Real.cos (x 1) := by
  rw [fderiv_coord_lincomb_single _ _ _ x
    (hasFDerivAt_trig_prod a b Real.cos Real.cos (fun t ↦ -Real.sin t) (fun t ↦ -Real.sin t) x
      (Real.hasDerivAt_cos (x 0)) (Real.hasDerivAt_cos (x 1)))]
  simp

private lemma fderiv_cos_prod_e1 (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * Real.cos (y 0) * Real.cos (y 1) + b) x
      (EuclideanSpace.single 1 1) = -a * Real.cos (x 0) * Real.sin (x 1) := by
  rw [fderiv_coord_lincomb_single _ _ _ x
    (hasFDerivAt_trig_prod a b Real.cos Real.cos (fun t ↦ -Real.sin t) (fun t ↦ -Real.sin t) x
      (Real.hasDerivAt_cos (x 0)) (Real.hasDerivAt_cos (x 1)))]
  simp

private lemma fderiv_sin_cos_e0 (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * Real.sin (y 0) * Real.cos (y 1)) x
      (EuclideanSpace.single 0 1) = a * Real.cos (x 0) * Real.cos (x 1) := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * Real.sin (y 0) * Real.cos (y 1)) =
      fun y ↦ a * Real.sin (y 0) * Real.cos (y 1) + 0 := by ext y; ring
  rw [hfun, fderiv_coord_lincomb_single _ _ _ x
    (hasFDerivAt_trig_prod a 0 Real.sin Real.cos Real.cos (fun t ↦ -Real.sin t) x
      (Real.hasDerivAt_sin (x 0)) (Real.hasDerivAt_cos (x 1)))]
  simp

private lemma fderiv_cos_sin_e1 (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * Real.cos (y 0) * Real.sin (y 1)) x
      (EuclideanSpace.single 1 1) = a * Real.cos (x 0) * Real.cos (x 1) := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * Real.cos (y 0) * Real.sin (y 1)) =
      fun y ↦ a * Real.cos (y 0) * Real.sin (y 1) + 0 := by ext y; ring
  rw [hfun, fderiv_coord_lincomb_single _ _ _ x
    (hasFDerivAt_trig_prod a 0 Real.cos Real.sin (fun t ↦ -Real.sin t) Real.cos x
      (Real.hasDerivAt_cos (x 0)) (Real.hasDerivAt_sin (x 1)))]
  simp

/-- **Non-vacuity witness for 2D Navier--Stokes**: for every viscosity `ν : ℝ`, the
Taylor--Green triple `(taylorGreenVorticity, taylorGreenStreamfunction, taylorGreenForcing ν)`
is a non-constant classical solution of `IsVorticityStreamfunctionSolution ν`. -/
theorem isVorticityStreamfunctionSolution_taylorGreen (ν : ℝ) :
    IsVorticityStreamfunctionSolution ν taylorGreenVorticity taylorGreenStreamfunction
      (taylorGreenForcing ν) := by
  intro x t
  have hψ_e0 :
      fderiv ℝ (fun y ↦ taylorGreenStreamfunction y t) x (EuclideanSpace.single 0 1) =
        -1 * Real.sin (x 0) * Real.cos (x 1) := by
    have hfun : (fun y ↦ taylorGreenStreamfunction y t) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 * Real.cos (y 0) * Real.cos (y 1) + 0 := by
      ext y; simp [taylorGreenStreamfunction]
    rw [hfun, fderiv_cos_prod_e0]
  have hψ_e1 :
      fderiv ℝ (fun y ↦ taylorGreenStreamfunction y t) x (EuclideanSpace.single 1 1) =
        -1 * Real.cos (x 0) * Real.sin (x 1) := by
    have hfun : (fun y ↦ taylorGreenStreamfunction y t) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 * Real.cos (y 0) * Real.cos (y 1) + 0 := by
      ext y; simp [taylorGreenStreamfunction]
    rw [hfun, fderiv_cos_prod_e1]
  have hω_e0 :
      fderiv ℝ (fun y ↦ taylorGreenVorticity y t) x (EuclideanSpace.single 0 1) =
        -2 * Real.sin (x 0) * Real.cos (x 1) := by
    have hfun : (fun y ↦ taylorGreenVorticity y t) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.cos (y 0) * Real.cos (y 1) + 0 := by
      ext y; simp [taylorGreenVorticity]
    rw [hfun, fderiv_cos_prod_e0]
  have hω_e1 :
      fderiv ℝ (fun y ↦ taylorGreenVorticity y t) x (EuclideanSpace.single 1 1) =
        -2 * Real.cos (x 0) * Real.sin (x 1) := by
    have hfun : (fun y ↦ taylorGreenVorticity y t) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.cos (y 0) * Real.cos (y 1) + 0 := by
      ext y; simp [taylorGreenVorticity]
    rw [hfun, fderiv_cos_prod_e1]
  have hperp0 : perpGrad (fun y ↦ taylorGreenStreamfunction y t) x 0 =
      Real.cos (x 0) * Real.sin (x 1) := by
    simp [perpGrad, hψ_e1]
  have hperp1 : perpGrad (fun y ↦ taylorGreenStreamfunction y t) x 1 =
      -Real.sin (x 0) * Real.cos (x 1) := by
    simp [perpGrad, hψ_e0]
  have hlap_ψ : laplacian2D (fun y ↦ taylorGreenStreamfunction y t) x =
      -2 * Real.cos (x 0) * Real.cos (x 1) := by
    have hf0 : (fun y ↦ fderiv ℝ (fun z ↦ taylorGreenStreamfunction z t) y
        (EuclideanSpace.single 0 1)) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ (-1 : ℝ) * Real.sin (y 0) * Real.cos (y 1) := by
      ext y
      have hfun : (fun z ↦ taylorGreenStreamfunction z t) =
          fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 * Real.cos (z 0) * Real.cos (z 1) + 0 := by
        ext z; simp [taylorGreenStreamfunction]
      rw [hfun, fderiv_cos_prod_e0]
    have hf1 : (fun y ↦ fderiv ℝ (fun z ↦ taylorGreenStreamfunction z t) y
        (EuclideanSpace.single 1 1)) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ (-1 : ℝ) * Real.cos (y 0) * Real.sin (y 1) := by
      ext y
      have hfun : (fun z ↦ taylorGreenStreamfunction z t) =
          fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 * Real.cos (z 0) * Real.cos (z 1) + 0 := by
        ext z; simp [taylorGreenStreamfunction]
      rw [hfun, fderiv_cos_prod_e1]
    unfold laplacian2D
    rw [hf0, hf1, fderiv_sin_cos_e0, fderiv_cos_sin_e1]
    ring
  have hlap_ω : laplacian2D (fun y ↦ taylorGreenVorticity y t) x =
      -4 * Real.cos (x 0) * Real.cos (x 1) := by
    have hf0 : (fun y ↦ fderiv ℝ (fun z ↦ taylorGreenVorticity z t) y
        (EuclideanSpace.single 0 1)) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ (-2 : ℝ) * Real.sin (y 0) * Real.cos (y 1) := by
      ext y
      have hfun : (fun z ↦ taylorGreenVorticity z t) =
          fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.cos (z 0) * Real.cos (z 1) + 0 := by
        ext z; simp [taylorGreenVorticity]
      rw [hfun, fderiv_cos_prod_e0]
    have hf1 : (fun y ↦ fderiv ℝ (fun z ↦ taylorGreenVorticity z t) y
        (EuclideanSpace.single 1 1)) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ (-2 : ℝ) * Real.cos (y 0) * Real.sin (y 1) := by
      ext y
      have hfun : (fun z ↦ taylorGreenVorticity z t) =
          fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.cos (z 0) * Real.cos (z 1) + 0 := by
        ext z; simp [taylorGreenVorticity]
      rw [hfun, fderiv_cos_prod_e1]
    unfold laplacian2D
    rw [hf0, hf1, fderiv_sin_cos_e0, fderiv_cos_sin_e1]
    ring
  have hdt : deriv (fun s ↦ taylorGreenVorticity x s) t = 0 := by
    simp [taylorGreenVorticity]
  constructor
  · rw [hdt, hperp0, hperp1, hω_e0, hω_e1, hlap_ω]
    simp only [taylorGreenForcing]
    ring
  · rw [hlap_ψ]
    simp only [taylorGreenVorticity]
    ring

/-- Exact plane-wave solution `u(x) = -cos((ω / 20) x₁) / ((ω / 20) sin(ω / 20))` of the
Helmholtz boundary-value problem on `(0, 1)²` with constant wave speed `c(x) = 20`. -/
noncomputable def helmholtzPlaneWaveSol (freq : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Real.cos ((freq / 20) * x 1) / ((freq / 20) * Real.sin (freq / 20))

/-- **Non-vacuity witness for the acoustic Helmholtz BVP**: for any `freq ≠ 0` with
`Real.sin (freq / 20) ≠ 0`, `helmholtzPlaneWaveSol freq` is a non-constant classical solution
of `IsHelmholtzSolution freq (helmholtzWaveSpeed (fun _ ↦ 0))`. -/
theorem isHelmholtzSolution_const_waveSpeed {freq : ℝ} (hfreq : freq ≠ 0)
    (hsin : Real.sin (freq / 20) ≠ 0) :
    IsHelmholtzSolution freq (helmholtzWaveSpeed (fun _ ↦ 0))
      (helmholtzPlaneWaveSol freq) := by
  set k : ℝ := freq / 20
  have hk : k ≠ 0 := div_ne_zero hfreq (by norm_num)
  have hc : ∀ x, helmholtzWaveSpeed (fun _ ↦ 0) x = 20 := by
    intro x; simp [helmholtzWaveSpeed]
  have hfderiv (y : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt (helmholtzPlaneWaveSol freq)
        ((Real.sin (k * y 1) / Real.sin k) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap)) y := by
    have harg : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ k * z 1)
        (k • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap)) y :=
      (hasFDerivAt_coord1 y).const_smul k
    have hcos := (Real.hasDerivAt_cos (k * y 1)).comp_hasFDerivAt y harg
    have hmul : HasFDerivAt (helmholtzPlaneWaveSol freq)
        ((k * Real.sin k)⁻¹ •
          -(-Real.sin (k * y 1) • (k •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
              (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap)))) y :=
      hcos.neg.mul_const (k * Real.sin k)⁻¹
    refine hmul.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, FunLike.coe_neg, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_apply,
      ContinuousLinearMap.proj_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    field_simp [hk, hsin]
  have hf_e0 (y : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (helmholtzPlaneWaveSol freq) y (EuclideanSpace.single 0 1) = 0 := by
    rw [(hfderiv y).fderiv]
    simp
  have hf_e1 (y : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (helmholtzPlaneWaveSol freq) y (EuclideanSpace.single 1 1) =
        Real.sin (k * y 1) / Real.sin k := by
    rw [(hfderiv y).fderiv]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    have hf0 : (fun y ↦ fderiv ℝ (helmholtzPlaneWaveSol freq) y (EuclideanSpace.single 0 1)) =
        fun _ ↦ (0 : ℝ) := funext hf_e0
    have hf1 : (fun y ↦ fderiv ℝ (helmholtzPlaneWaveSol freq) y (EuclideanSpace.single 1 1)) =
        fun y ↦ Real.sin (k * y 1) / Real.sin k := funext hf_e1
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (k * y 1) / Real.sin k)
        (((k * Real.cos (k * x 1)) / Real.sin k) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap)) x := by
      have harg : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ k * z 1)
          (k • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap)) x :=
        (hasFDerivAt_coord1 x).const_smul k
      have hsin0 := (Real.hasDerivAt_sin (k * x 1)).comp_hasFDerivAt x harg
      have hsin1 : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (k * y 1) * (Real.sin k)⁻¹)
          ((Real.sin k)⁻¹ •
            (Real.cos (k * x 1) • (k •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
                (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap)))) x :=
        hsin0.mul_const (Real.sin k)⁻¹
      have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (k * y 1) * (Real.sin k)⁻¹) =
          fun y ↦ Real.sin (k * y 1) / Real.sin k := by
        ext y; exact (div_eq_mul_inv _ _).symm
      rw [hfun] at hsin1
      refine hsin1.congr_fderiv ?_
      ext v
      simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_apply,
        ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hlap : laplacian2D (helmholtzPlaneWaveSol freq) x =
        (k * Real.cos (k * x 1)) / Real.sin k := by
      unfold laplacian2D
      rw [hf0, hf1, h2.fderiv]
      simp
    rw [hlap, hc x]
    unfold helmholtzPlaneWaveSol
    change -(k * Real.cos (k * x 1) / Real.sin k) -
      freq ^ 2 / 20 ^ 2 * (-Real.cos (k * x 1) / (k * Real.sin k)) = 0
    have hfreq_eq : freq = 20 * k := by dsimp [k]; ring
    rw [hfreq_eq]
    field_simp [hk, hsin]
    ring
  · intro x _ _ hx1
    rw [hf_e1 x, hx1, mul_zero, Real.sin_zero, zero_div, neg_zero]
  · intro x _ _ _
    rw [hf_e0 x, neg_zero]
  · intro x _ _ _
    exact hf_e0 x
  · intro x _ _ hx1
    rw [hf_e1 x, hx1, mul_one, div_self hsin]

end NavierStokesAndHelmholtz

end Papers.arxiv_2210_10890
