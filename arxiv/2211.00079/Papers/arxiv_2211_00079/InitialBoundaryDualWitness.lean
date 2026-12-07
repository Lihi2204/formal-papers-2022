module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amit Acharya, "A dual variational principle for nonlinear dislocation dynamics",
arXiv:2211.00079 (2022-10-27), https://arxiv.org/abs/2211.00079. Original paper copyright
(c) 2022 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2211_00079.InitialBoundaryDualEL

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Concrete 3D Ball Realization and Boundary-Flux Counterexample for Section 5

This module provides two non-vacuity and errata-verification results for Section 5
(`\label{sec:nonlin_bc}`, lines 281–388 of `Dislocations_dual.tex`):

1. **Concrete 3D unit-ball instantiation (`ibvp_ball3_witness`)**: on the open unit ball
   $\Omega = B(0, 1) \subset \mathbb{R}^3$ equipped with `MeasureTheory.ballGaussGreenBundle3 0 1`,
   mixed traction/Dirichlet lateral partition ($\Gamma_\tau = \{x \mid x_0 > 0\}$,
   $\Gamma_u = \{x \mid x_0 < 0\}$, $\Gamma_{\nabla u} = \emptyset$), quadratic primal potential
   $H(u, B, C) = \frac{1}{2}(\|u\|^2 + \|B\|^2 + \|C\|^2)$, and nonzero dual multiplier
   $\lambda_0(x, t) = t - 1$, all geometric, regularity, primal-stationarity, IBVP solution, and
   dual-stationarity hypotheses hold jointly with nonzero primal state $u^H_0 = 1$.
2. **Boundary-flux erratum counterexample (`counterexample_ibvp_printed_boundary_flux`)**:
   demonstrates on a concrete 2D, 2-component state that the printed boundary integrand at
   line 368 of `Dislocations_dual.tex`,
   $(\mathbb{M}_{jk} \mathfrak{A}_{Ij}(U_H) + u^H_J \mathbb{B}_{IJk} + \mathbb{C}_{IJik} B^H_{JI})
   n_k$, disagrees with the true traction flux $(\mathfrak{A}_{Ik}(U_H) + \mathbb{B}_{IJk} u^H_J +
   \mathbb{C}_{IJik} B^H_{Ji}) n_k$ even when $\mathbb{M}_{jk} = \delta_{jk}$, due to the
   transposed index order $B^H_{JI}$ vs. $B^H_{Ji}$.

## Main declarations

* `ibvpQuadraticPotential`, `ibvpQuadraticInverse`, `isIbvpStationaryPrimal_ibvpQuadraticPotential`:
  quadratic primal energy and its exact Legendre inverse on `IbvpPrimalSpace d n`.
* `ibvp_ball3_witness`: joint verification of geometric, primal, IBVP, and dual stationarity
  conditions on $B(0, 1) \subset \mathbb{R}^3$ with mixed boundary conditions.
* `ibvpPrintedBoundaryFlux`, `counterexample_ibvp_printed_boundary_flux`: concrete counterexample
  for the Section 5 line 368 printed boundary flux formula.

## Source correspondence

* `Dislocations_dual.tex` (`arXiv:2211.00079v4`), Section 5
  (`\label{sec:nonlin_bc}`, lines 284–388):
  - Concrete mixed-BC realization on $B(0, 1) \subset \mathbb{R}^3$: `ibvpQuadraticPotential`,
    `ibvpQuadraticInverse`, `ibvp_ball3_witness`.
  - Section 5 line 368 printed boundary integrand counterexample:
    `ibvpPrintedBoundaryFlux`, `counterexample_ibvp_printed_boundary_flux`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff

namespace Papers.arxiv_2211_00079

section IbvpConcreteWitness

variable {d n : ℕ}

/-- Quadratic primal potential $H(u, B, C, x, t) = \frac{1}{2}(\|u\|^2 + \|B\|^2 + \|C\|^2)$
on `IbvpPrimalSpace d n`. -/
def ibvpQuadraticPotential
    (u : Fin n → ℝ) (B : Fin n → Fin d → ℝ) (C : Fin n → Fin d → Fin d → ℝ)
    (_x : EuclideanSpace ℝ (Fin d)) (_t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((∑ I : Fin n, u I ^ 2) +
    (∑ I : Fin n, ∑ i : Fin d, B I i ^ 2) +
    (∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d, C I i j ^ 2))

theorem ibvpQuadraticPotential_def :
    ibvpQuadraticPotential (d := d) (n := n) = fun u B C x t ↦
      ibvpQuadraticPotential u B C x t := by rfl

@[simp, grind =] theorem ibvpQuadraticPotential_apply
    (u : Fin n → ℝ) (B : Fin n → Fin d → ℝ) (C : Fin n → Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ibvpQuadraticPotential u B C x t =
      (1 / 2 : ℝ) * ((∑ I : Fin n, u I ^ 2) +
        (∑ I : Fin n, ∑ i : Fin d, B I i ^ 2) +
        (∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d, C I i j ^ 2)) := by rfl

/-- Exact Legendre inverse $U_H(P, L, x, t) = P$ for `ibvpQuadraticPotential` with zero
nonlinear fluxes $(f_{nl}, A_{nl}) = (0, 0)$. -/
def ibvpQuadraticInverse
    (P : IbvpPrimalSpace d n) (_L : IbvpDualMultiplierSpace d n)
    (_x : EuclideanSpace ℝ (Fin d)) (_t : ℝ) : IbvpPrimalSpace d n := P

theorem ibvpQuadraticInverse_def :
    ibvpQuadraticInverse (d := d) (n := n) = fun P L x t ↦
      ibvpQuadraticInverse P L x t := by rfl

@[simp, grind =] theorem ibvpQuadraticInverse_apply
    (P : IbvpPrimalSpace d n) (L : IbvpDualMultiplierSpace d n)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ibvpQuadraticInverse P L x t = P := by rfl

/-- Smoothness (`ContDiff ℝ 2`) of `ibvpQuadraticPotential` on product space. -/
theorem contDiff_ibvpQuadraticPotential :
    ContDiff ℝ 2
      (fun q : IbvpPrimalSpace d n × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        ibvpQuadraticPotential q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2) := by
  simp only [ibvpQuadraticPotential_apply]
  refine contDiff_const.mul (((ContDiff.sum fun I _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) I).contDiff.comp
        contDiff_fst.fst).pow 2).add
    (ContDiff.sum fun I _ ↦ ContDiff.sum fun i _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).contDiff.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin d → ℝ) I).contDiff.comp
          contDiff_fst.snd.fst)).pow 2)).add
    (ContDiff.sum fun I _ ↦ ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).contDiff.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) i).contDiff.comp
          ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin n ↦ Fin d → Fin d → ℝ) I).contDiff.comp
            contDiff_fst.snd.snd))).pow 2))

/-- Smoothness (`ContDiff ℝ 2`) of `ibvpQuadraticInverse` on product space. -/
theorem contDiff_ibvpQuadraticInverse :
    ContDiff ℝ 2
      (fun q : (IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        ibvpQuadraticInverse q.1.1 q.1.2 q.2.1 q.2.2) :=
  contDiff_fst.fst

/-- Primal stationarity `IsIbvpStationaryPrimal` holds at every point `(P, L, x, t)` for
`ibvpQuadraticPotential` and `ibvpQuadraticInverse` with `(f_nl, A_nl) = (0, 0)`. -/
theorem isIbvpStationaryPrimal_ibvpQuadraticPotential
    (P : IbvpPrimalSpace d n) (L : IbvpDualMultiplierSpace d n)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsIbvpStationaryPrimal 0 0 ibvpQuadraticPotential ibvpQuadraticInverse P L x t := by
  rw [isIbvpStationaryPrimal_iff]
  intro dU
  let fstU := ContinuousLinearMap.fst ℝ (Fin n → ℝ)
    ((Fin n → Fin d → ℝ) × (Fin n → Fin d → Fin d → ℝ))
  let sndU := ContinuousLinearMap.snd ℝ (Fin n → ℝ)
    ((Fin n → Fin d → ℝ) × (Fin n → Fin d → Fin d → ℝ))
  let fstBC := ContinuousLinearMap.fst ℝ (Fin n → Fin d → ℝ) (Fin n → Fin d → Fin d → ℝ)
  let sndBC := ContinuousLinearMap.snd ℝ (Fin n → Fin d → ℝ) (Fin n → Fin d → Fin d → ℝ)
  have h1 : HasFDerivAt (fun U : IbvpPrimalSpace d n ↦ ∑ I : Fin n, U.1 I ^ 2)
      (∑ I : Fin n, (2 * P.1 I) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) I).comp fstU)) P := by
    refine HasFDerivAt.fun_sum fun I _ ↦ ?_
    have hc : HasFDerivAt (fun U : IbvpPrimalSpace d n ↦ U.1 I)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) I).comp fstU) P :=
      (ContinuousLinearMap.hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) I)).comp P
        (hasFDerivAt_fst (𝕜 := ℝ) (p := P))
    simpa [pow_two, add_smul, two_mul] using HasFDerivAt.fun_mul hc hc
  have h2 : HasFDerivAt (fun U : IbvpPrimalSpace d n ↦ ∑ I : Fin n, ∑ i : Fin d, U.2.1 I i ^ 2)
      (∑ I : Fin n, ∑ i : Fin d, (2 * P.2.1 I i) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin d → ℝ) I).comp
            (fstBC.comp sndU)))) P := by
    refine HasFDerivAt.fun_sum fun I _ ↦ HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hB_I : HasFDerivAt (fun U : IbvpPrimalSpace d n ↦ U.2.1 I)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin d → ℝ) I).comp
          (fstBC.comp sndU)) P :=
      (ContinuousLinearMap.hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin d → ℝ) I)).comp P
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := P.2)).comp P (hasFDerivAt_snd (𝕜 := ℝ) (p := P)))
    have hc : HasFDerivAt (fun U : IbvpPrimalSpace d n ↦ U.2.1 I i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin d → ℝ) I).comp
            (fstBC.comp sndU))) P :=
      (ContinuousLinearMap.hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)).comp P hB_I
    simpa [pow_two, add_smul, two_mul] using HasFDerivAt.fun_mul hc hc
  have h3 : HasFDerivAt
      (fun U : IbvpPrimalSpace d n ↦ ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d, U.2.2 I i j ^ 2)
      (∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d, (2 * P.2.2 I i j) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) i).comp
            ((ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin n ↦ Fin d → Fin d → ℝ) I).comp
              (sndBC.comp sndU))))) P := by
    refine HasFDerivAt.fun_sum fun I _ ↦ HasFDerivAt.fun_sum fun i _ ↦
      HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hC_I : HasFDerivAt (fun U : IbvpPrimalSpace d n ↦ U.2.2 I)
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin n ↦ Fin d → Fin d → ℝ) I).comp
          (sndBC.comp sndU)) P :=
      (ContinuousLinearMap.hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin n ↦ Fin d → Fin d → ℝ) I)).comp P
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := P.2)).comp P (hasFDerivAt_snd (𝕜 := ℝ) (p := P)))
    have hC_Ii : HasFDerivAt (fun U : IbvpPrimalSpace d n ↦ U.2.2 I i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) i).comp
          ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin n ↦ Fin d → Fin d → ℝ) I).comp
            (sndBC.comp sndU))) P :=
      (ContinuousLinearMap.hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) i)).comp P hC_I
    have hc : HasFDerivAt (fun U : IbvpPrimalSpace d n ↦ U.2.2 I i j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) i).comp
            ((ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin n ↦ Fin d → Fin d → ℝ) I).comp
              (sndBC.comp sndU)))) P :=
      (ContinuousLinearMap.hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)).comp P hC_Ii
    simpa [pow_two, add_smul, two_mul] using HasFDerivAt.fun_mul hc hc
  have hsm := ((h1.add h2).add h3).const_smul (1 / 2 : ℝ)
  have htot : HasFDerivAt
      (fun U : IbvpPrimalSpace d n ↦ ibvpPotentialM 0 0 ibvpQuadraticPotential U L x t)
      _ P :=
    hsm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun U ↦ by
      simp [ibvpPotentialM_apply, ibvpQuadraticPotential_apply, ibvpPairingLF_apply])
  rw [ibvpQuadraticInverse_apply, htot.fderiv]
  simp only [ibvpPairingUP_apply, FunLike.coe_smul, FunLike.coe_add, FunLike.coe_sum,
    Pi.smul_apply, Pi.add_apply, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, fstU, sndU, fstBC, sndBC,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    mul_add, Finset.mul_sum]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
  · exact Finset.sum_congr rfl fun I _ ↦ by ring
  · exact Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  · exact Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Concrete 3D unit-ball mixed-BC realization** (`Dislocations_dual.tex`, Section 5, lines
284–388): on $\Omega = B(0, 1) \subset \mathbb{R}^3$ with `MeasureTheory.ballGaussGreenBundle3 0 1`,
mixed lateral boundary partition ($\Gamma_\tau = \{x \mid x_0 > 0\}$,
$\Gamma_u = \{x \mid x_0 < 0\}$, $\Gamma_{\nabla u} = \emptyset$), quadratic primal potential, and
nonzero dual field $\lambda_0(x, t) = t - 1$:
1. $B(0, 1)$ is a `IsGaussGreenBoundaryDomain` with continuous outward unit normal and
   `HasFullSupportBoundaryMeasure`;
2. `IsIbvpStationaryPrimal` holds everywhere;
3. the reconstructed primal state $(u^H_0 = 1, B^H = 0, C^H = 0)$ satisfies `IsIbvpSolution`;
4. $(\lambda, \gamma, \rho) = (\lambda, 0, 0)$ is a stationary point of $S_{ibvp}$. -/
theorem ibvp_ball3_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let D : MeasureTheory.GaussGreenBundle 3 := MeasureTheory.ballGaussGreenBundle3 0 1
    let Γ_τ : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 < x 0}
    let Γ_u : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 0 < 0}
    let Γ_grad : Set (EuclideanSpace ℝ (Fin 3)) := ∅
    let u_init : EuclideanSpace ℝ (Fin 3) → Fin 1 → ℝ := fun _ _ ↦ 1
    let u_bdry : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    let lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 1 → ℝ := fun q _ ↦ q.2 - 1
    let uH : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 1 → ℝ :=
      fun q ↦ (ibvpQuadraticInverse
        (ibvpDualP (0 : Fin 1 → Fin 1 → ℝ) 0 0 lam 0 0 q) (ibvpDualL lam q) q.1 q.2).1
    let BH : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 1 → Fin 3 → ℝ :=
      fun q ↦ (ibvpQuadraticInverse
        (ibvpDualP (0 : Fin 1 → Fin 1 → ℝ) 0 0 lam 0 0 q) (ibvpDualL lam q) q.1 q.2).2.1
    let CH : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 1 → Fin 3 → Fin 3 → ℝ :=
      fun q ↦ (ibvpQuadraticInverse
        (ibvpDualP (0 : Fin 1 → Fin 1 → ℝ) 0 0 lam 0 0 q) (ibvpDualL lam q) q.1 q.2).2.2
    MeasureTheory.IsGaussGreenBoundaryDomain Ω D ∧
    ContinuousOn D.outwardNormal (frontier Ω) ∧
    HasFullSupportBoundaryMeasure Ω D ∧
    (∀ p : EuclideanSpace ℝ (Fin 3) × ℝ,
      IsIbvpStationaryPrimal 0 0 ibvpQuadraticPotential ibvpQuadraticInverse
        (ibvpDualP 0 0 0 lam 0 0 p) (ibvpDualL lam p) p.1 p.2) ∧
    IsIbvpSolution 0 0 0 0 0 Ω Γ_τ Γ_u Γ_grad D 1 u_init 0 u_bdry 0 uH BH CH ∧
    IsStationaryIbvpDualAction 0 0 0 0 0 ibvpQuadraticPotential ibvpQuadraticInverse
      Ω Γ_τ Γ_u Γ_grad univ D univ 1 u_init 0 u_bdry 0 lam 0 0 := by
  intro Ω D Γ_τ Γ_u Γ_grad u_init u_bdry lam uH BH CH
  have hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D :=
    MeasureTheory.isGaussGreenBoundaryDomain_ball3 0 zero_lt_one
  have hsupp : HasFullSupportBoundaryMeasure Ω D :=
    hasFullSupportBoundaryMeasure_ball3 0 zero_lt_one
  have hn_cont : ContinuousOn D.outwardNormal (frontier Ω) := by
    rw [MeasureTheory.ballGaussGreenBundle3_outwardNormal]
    have hsub0 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x - 0) :=
      continuous_id.sub continuous_const
    refine ((hsub0.norm.continuousOn.inv₀ fun x hx ↦ ?_).smul hsub0.continuousOn)
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero, mem_sphere_iff_norm] at hx
    rw [hx]; exact one_ne_zero
  have hdt_lam : ∀ (q : EuclideanSpace ℝ (Fin 3) × ℝ) (I : Fin 1),
      timePartial (fun w ↦ lam w I) q = 1 := fun q I ↦ by
    have hc : (fun s : ℝ ↦ lam (q.1, s) I) = fun s ↦ s - 1 := rfl
    rw [timePartial_apply, hc]
    exact ((hasDerivAt_id q.2).sub_const (1 : ℝ)).deriv
  have hds_lam : ∀ (k : Fin 3) (q : EuclideanSpace ℝ (Fin 3) × ℝ) (I : Fin 1),
      spacePartial k (fun w ↦ lam w I) q = 0 := fun k q I ↦ by
    have hc : (fun y : EuclideanSpace ℝ (Fin 3) ↦ lam (y, q.2) I) = fun _ ↦ q.2 - 1 := rfl
    rw [spacePartial_apply, hc]; simp
  have huH_eq : ∀ q : EuclideanSpace ℝ (Fin 3) × ℝ, uH q = fun _ ↦ 1 := fun q ↦ by
    ext I
    simp [uH, ibvpQuadraticInverse_apply, ibvpDualP_apply, hdt_lam]
  have hBH_eq : ∀ q : EuclideanSpace ℝ (Fin 3) × ℝ, BH q = 0 := fun q ↦ by
    ext I i
    simp [BH, ibvpQuadraticInverse_apply, ibvpDualP_apply]
  have hCH_eq : ∀ q : EuclideanSpace ℝ (Fin 3) × ℝ, CH q = 0 := fun q ↦ by
    ext I i j
    simp [CH, ibvpQuadraticInverse_apply, ibvpDualP_apply]
  have hsol : IsIbvpSolution 0 0 0 0 0 Ω Γ_τ Γ_u Γ_grad D 1 u_init 0 u_bdry 0 uH BH CH := by
    rw [isIbvpSolution_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [isIbvpInteriorSolution_iff]
      refine ⟨fun x _ t _ I ↦ ?_, fun x _ t _ I i ↦ ?_, fun x _ t _ I i j ↦ ?_⟩
      · have hu1 : (fun w : EuclideanSpace ℝ (Fin 3) × ℝ ↦ uH w I) = fun _ ↦ 1 := by
          ext w; simp [huH_eq]
        rw [ibvpEvolutionResidual_apply, hu1, timePartial_apply]; simp [huH_eq]
      · have hu1 : (fun w : EuclideanSpace ℝ (Fin 3) × ℝ ↦ uH w I) = fun _ ↦ 1 := by
          ext w; simp [huH_eq]
        have hsp0 : spacePartial i (fun w ↦ uH w I) (x, t) = 0 := by
          rw [hu1, spacePartial_apply]; simp
        simp [ibvpGradResidual_apply, hsp0, hBH_eq]
      · have hB0 : (fun w : EuclideanSpace ℝ (Fin 3) × ℝ ↦ BH w I i) = 0 := by
          ext w; simp [hBH_eq]
        simp [ibvpHessResidual_apply, hB0, spacePartial_zero, hCH_eq]
    · rw [isIbvpInitialCondition_iff]
      intro x _ I; simp [huH_eq, u_init]
    · rw [isIbvpTractionCondition_iff]
      intro y _ t _ I; simp [ibvpTractionFlux_apply]
    · rw [isIbvpDirichletCondition_iff]
      intro y _ t _ I; simp [huH_eq, u_bdry]
    · exact isIbvpGradCondition_empty Ω 1 0 BH
  have hstat : IsStationaryIbvpDualAction 0 0 0 0 0 ibvpQuadraticPotential ibvpQuadraticInverse
      Ω Γ_τ Γ_u Γ_grad univ D univ 1 u_init 0 u_bdry 0 lam 0 0 := by
    rw [isStationaryIbvpDualAction_iff]
    intro δlam δγ δρ hdl_s _ _ hdγ_s _ _ hdρ_s _ _ hadm
    have hle1inf : (1 : WithTop ℕ∞) ≤ ∞ := by simp
    have hlam1 : ContDiffOn ℝ 1 lam (univ ×ˢ univ) := by
      simp only [Set.univ_prod_univ, contDiffOn_univ]
      exact contDiff_pi.2 fun _ ↦ contDiff_snd.sub contDiff_const
    have hdl1 : ContDiffOn ℝ 1 δlam (univ ×ˢ univ) :=
      contDiffOn_pi.2 fun I ↦ ((hdl_s I).of_le hle1inf).contDiffOn
    have hdγ1 : ContDiffOn ℝ 1 δγ (univ ×ˢ univ) :=
      contDiffOn_pi.2 fun I ↦ contDiffOn_pi.2 fun i ↦ ((hdγ_s I i).of_le hle1inf).contDiffOn
    have hdρ1 : ContDiffOn ℝ 1 δρ (univ ×ˢ univ) :=
      contDiffOn_pi.2 fun I ↦ contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦
        ((hdρ_s I i j).of_le hle1inf).contDiffOn
    have huH1 : ContDiffOn ℝ 1 uH (univ ×ˢ univ) := by
      simp only [Set.univ_prod_univ, contDiffOn_univ]
      exact contDiff_pi.2 fun I ↦ by
        have : (fun q ↦ uH q I) = fun _ ↦ 1 := by ext q; simp [huH_eq]
        rw [this]; exact contDiff_const
    have hBH1 : ContDiffOn ℝ 1 BH (univ ×ˢ univ) := by
      simp only [Set.univ_prod_univ, contDiffOn_univ]
      exact contDiff_pi.2 fun I ↦ contDiff_pi.2 fun i ↦ by
        have : (fun q ↦ BH q I i) = fun _ ↦ 0 := by ext q; simp [hBH_eq]
        rw [this]; exact contDiff_const
    have hCH1 : ContDiffOn ℝ 1 CH (univ ×ˢ univ) := by
      simp only [Set.univ_prod_univ, contDiffOn_univ]
      exact contDiff_pi.2 fun I ↦ contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ by
        have : (fun q ↦ CH q I i j) = fun _ ↦ 0 := by ext q; simp [hCH_eq]
        rw [this]; exact contDiff_const
    have hF0 : ContDiff ℝ 1 (ibvpNonlinearFlux (d := 3) (n := 1) 0 0) := by
      have hF0_eq : ibvpNonlinearFlux (d := 3) (n := 1) 0 0 = fun _ ↦ (0, 0) := by
        ext q <;> simp [ibvpNonlinearFlux_apply]
      rw [hF0_eq]; exact contDiff_const
    have hΓτ_open : IsOpen Γ_τ :=
      isOpen_lt (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ))
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    have hΓu_open : IsOpen Γ_u :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
        (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ))
    have hc_uinit : ContinuousOn u_init (closure Ω) := continuousOn_const
    have hc_τbar : ContinuousOn (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 1 → ℝ)
        (frontier Ω ×ˢ Icc 0 1) := continuousOn_const
    have hc_ubdry : ContinuousOn u_bdry (frontier Ω ×ˢ Icc 0 1) := continuousOn_const
    have hc_Bbdry :
        ContinuousOn (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 1 → Fin 3 → ℝ)
          (frontier Ω ×ˢ Icc 0 1) :=
      continuousOn_const
    have hγ0_cd : ContDiffOn ℝ 1
        (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 1 → Fin 3 → ℝ) (univ ×ˢ univ) :=
      contDiffOn_const
    have hρ0_cd : ContDiffOn ℝ 1
        (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 1 → Fin 3 → Fin 3 → ℝ) (univ ×ˢ univ) :=
      contDiffOn_const
    have hd := (hasDerivAt_ibvpDualAction (A_const := 0) (B_const := 0) (C_const := 0)
      Metric.isOpen_ball Metric.isBounded_ball hD zero_lt_one
      hΓτ_open hΓu_open isOpen_empty isOpen_univ isOpen_univ (Set.univ_prod_univ ▸ subset_univ _)
      hc_uinit hc_τbar hc_ubdry hc_Bbdry
      hlam1 hdl1 hγ0_cd hdγ1 hρ0_cd hdρ1
      (contDiff_ibvpQuadraticInverse.of_le (by norm_num))
      (contDiff_ibvpQuadraticPotential.of_le (by norm_num))
      hF0
      (fun p _ ↦ isIbvpStationaryPrimal_ibvpQuadraticPotential _ _ _ _)).deriv
    rw [hd, ibvpFirstVariation_eq_collected_of_admissible Metric.isOpen_ball Metric.isBounded_ball
      hD zero_lt_one hΓτ_open hΓu_open isOpen_empty isOpen_univ isOpen_univ
      (Set.univ_prod_univ ▸ subset_univ _)
      hc_uinit hc_τbar hc_ubdry hc_Bbdry
      huH1 hBH1 hCH1 hdl1 hdγ1 hdρ1 hF0 hadm]
    obtain ⟨hsol_int, hinit_c, hτ_c, hu_c, hB_c⟩ :=
      (isIbvpSolution_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hsol
    obtain ⟨hev0, hgr0, hhs0⟩ := (isIbvpInteriorSolution_iff _ _ _ _ _ _ _ _ _ _).mp hsol_int
    have hi0 : (∫ x in Ω, ∑ I : Fin 1, δlam (x, 0) I * (uH (x, 0) I - u_init x I)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ Finset.sum_eq_zero fun I _ ↦ by
        simp [(isIbvpInitialCondition_iff _ _ _).mp hinit_c x hx I]
    have hev_i : (∫ p in Ω ×ˢ Ioo 0 1, ∑ I : Fin 1,
        δlam p I * ibvpEvolutionResidual 0 0 0 0 0 uH BH CH p I) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ Finset.sum_eq_zero fun I _ ↦ by
        have h0 := hev0 p.1 hp.1 p.2 hp.2 I
        rw [Prod.mk.eta, ibvpEvolutionResidual_apply] at h0
        simp at h0
        simp [h0]
    have hτ_i : (∫ t in Ioo 0 1, ∫ y in frontier Ω ∩ Γ_τ,
        ∑ I : Fin 1, δlam (y, t) I *
          ((∑ k : Fin 3, ibvpTractionFlux 0 0 0 (uH (y, t)) (BH (y, t)) (CH (y, t)) I k *
            D.outwardNormal y k) - (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 1 → ℝ) (y, t) I)
          ∂D.boundaryMeasure) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦
        setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ Finset.sum_eq_zero fun I _ ↦ by
          simp
    have hu_i : (∫ t in Ioo 0 1, ∫ y in frontier Ω ∩ Γ_u,
        ∑ I : Fin 1, ∑ i : Fin 3,
          δγ (y, t) I i * (uH (y, t) I - u_bdry (y, t) I) * D.outwardNormal y i
            ∂D.boundaryMeasure) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ Finset.sum_eq_zero fun I _ ↦
          Finset.sum_eq_zero fun i _ ↦ by
            have huc := (isIbvpDirichletCondition_iff _ _ _ _ _).mp hu_c y hy t ht I
            simp [huc]
    have hgr_i : (∫ p in Ω ×ˢ Ioo 0 1, ∑ I : Fin 1, ∑ i : Fin 3,
        δγ p I i * ibvpGradResidual uH BH p I i) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ Finset.sum_eq_zero fun I _ ↦
        Finset.sum_eq_zero fun i _ ↦ by
          have h0 := hgr0 p.1 hp.1 p.2 hp.2 I i
          rw [Prod.mk.eta, ibvpGradResidual_apply] at h0
          simp [h0]
    have hB_i : (∫ t in Ioo 0 1, ∫ y in frontier Ω ∩ Γ_grad,
        ∑ I : Fin 1, ∑ i : Fin 3, ∑ j : Fin 3,
          δρ (y, t) I i j * (BH (y, t) I i -
            (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 1 → Fin 3 → ℝ) (y, t) I i) *
            D.outwardNormal y j ∂D.boundaryMeasure) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦
        setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ False.elim hy.2
    have hhs_i : (∫ p in Ω ×ˢ Ioo 0 1, ∑ I : Fin 1, ∑ i : Fin 3, ∑ j : Fin 3,
        δρ p I i j * ibvpHessResidual BH CH p I i j) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ Finset.sum_eq_zero fun I _ ↦
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          have h0 := hhs0 p.1 hp.1 p.2 hp.2 I i j
          rw [Prod.mk.eta, ibvpHessResidual_apply] at h0
          simp [h0]
    rw [hi0, hev_i, hτ_i, hu_i, hgr_i, hB_i, hhs_i]; ring
  exact ⟨hD, hn_cont, hsupp,
    fun _ ↦ isIbvpStationaryPrimal_ibvpQuadraticPotential _ _ _ _, hsol, hstat⟩

/-! ### Section 5 Line 368 Printed Boundary Flux Counterexample -/

/-- Literal boundary flux formula printed in `Dislocations_dual.tex` (Section 5, line 368),
specialized to $d = n$ so the printed transposed tensor entry $B^H_{JI}$ is well-typed:
$(\mathbb{M}_{jk} \mathfrak{A}_{Ij}(U_H) + u^H_J \mathbb{B}_{IJk} +
\mathbb{C}_{IJik} B^H_{JI}) n_k$, featuring an undefined matrix $\mathbb{M}_{jk}$ and transposed
indices $B^H_{JI}$ (instead of $B^H_{Ji}$). -/
def ibvpPrintedBoundaryFlux {n : ℕ}
    (M_mat : Fin n → Fin n → ℝ)
    (B_const : Fin n → Fin n → Fin n → ℝ)
    (C_const : Fin n → Fin n → Fin n → Fin n → ℝ)
    (A_nl : (Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → ℝ) →
      Fin n → Fin n → ℝ)
    (u : Fin n → ℝ) (B : Fin n → Fin n → ℝ) (C : Fin n → Fin n → Fin n → ℝ)
    (normal : EuclideanSpace ℝ (Fin n)) (I : Fin n) : ℝ :=
  ∑ k : Fin n,
    ((∑ j : Fin n, M_mat j k * A_nl u B C I j) +
      (∑ J : Fin n, u J * B_const I J k) +
      (∑ J : Fin n, ∑ i : Fin n, C_const I J i k * B J I)) * normal k

/-- **Counterexample to the Section 5 line 368 printed boundary flux** (`Dislocations_dual.tex`,
line 368): for $d = 2, n = 2$, even with $\mathbb{M}_{jk} = \delta_{jk}$ (identity matrix),
$u = 0$, $C = 0$, $B_{0, 1} = 1$ (all other entries $0$), normal $n = e_0 = (1, 0)$, and
$\mathbb{C}_{0, 0, 1, 0} = 1$ (all other entries $0$), the true boundary traction flux
$\sum_k \tau^{\mathrm{flux}}_{0 k} n_k = \mathbb{C}_{0, 0, 1, 0} B_{0, 1} n_0 = 1$, whereas the
printed line 368 expression evaluates $\mathbb{C}_{0, 0, 1, 0} B_{0, 0} n_0 = 0 \neq 1$. -/
theorem counterexample_ibvp_printed_boundary_flux :
    let M_id : Fin 2 → Fin 2 → ℝ := fun j k ↦ if j = k then 1 else 0
    let C_test : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
      fun I J i k ↦ if I = 0 ∧ J = 0 ∧ i = 1 ∧ k = 0 then 1 else 0
    let B_test : Fin 2 → Fin 2 → ℝ := fun I i ↦ if I = 0 ∧ i = 1 then 1 else 0
    let n_vec : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (∑ k : Fin 2, ibvpTractionFlux (0 : Fin 2 → Fin 2 → Fin 2 → ℝ) C_test 0
      0 B_test 0 0 k * n_vec k) = 1 ∧
    ibvpPrintedBoundaryFlux M_id 0 C_test 0 0 B_test 0 n_vec 0 = 0 ∧
    (∑ k : Fin 2, ibvpTractionFlux (0 : Fin 2 → Fin 2 → Fin 2 → ℝ) C_test 0
      0 B_test 0 0 k * n_vec k) ≠
      ibvpPrintedBoundaryFlux M_id 0 C_test 0 0 B_test 0 n_vec 0 := by
  intro M_id C_test B_test n_vec
  have htrue : (∑ k : Fin 2, ibvpTractionFlux (0 : Fin 2 → Fin 2 → Fin 2 → ℝ) C_test 0
      0 B_test 0 0 k * n_vec k) = 1 := by
    simp [ibvpTractionFlux_apply, C_test, B_test, n_vec, Fin.sum_univ_two]
  have hprint : ibvpPrintedBoundaryFlux M_id 0 C_test 0 0 B_test 0 n_vec 0 = 0 := by
    simp [ibvpPrintedBoundaryFlux, C_test, B_test, n_vec]
  refine ⟨htrue, hprint, ?_⟩
  rw [htrue, hprint]
  exact one_ne_zero

end IbvpConcreteWitness

end Papers.arxiv_2211_00079

end
