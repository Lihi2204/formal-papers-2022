module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. E. Barnes, A. N. W. Hone, M.
   Senthilvelan, S. Stalin, "Similarity reductions of peakon equations: integrable cubic
   equations", arXiv:2205.14767 (v1), https://arxiv.org/abs/2205.14767v1, DOI:
   https://doi.org/10.1088/1751-8121/ac9653. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14767.NovikovTravellingWaves
public import Papers.arxiv_2205_14767.MCHTravellingSpacetime
public import Papers.arxiv_2205_14767.RealEllipticLattice
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real-Slice Travelling-Wave Solutions of Novikov's and Degasperis–Procesi Equations

This module formalizes the real spacetime travelling-wave PDE solutions of Novikov's equation
and the Degasperis–Procesi equation from Section 3.2 (Theorem 3.2, and Remark
3.4) of L. E. Barnes, A. N. W. Hone, M. Senthilvelan, and S. Stalin, *Similarity reductions of
peakon equations: integrable cubic equations* (`arXiv:2205.14767v1`), under standard Lean axioms:
1. Spacetime solution predicates `IsNovikovMomentumSolOn`, `IsNovikovExpandedSolOn`, and
   `IsDPMomentumSolOn`, together with ODE and first-integral reductions on open travelling-wave
   domains (`isNovikovMomentumSolOn_travellingWaveAnsatz_of_QRRel`,
   `isNovikovExpandedSolOn_travellingWaveAnsatz_of_QRRel`,
   `isDPMomentumSolOn_travellingWaveAnsatz_of_firstIntegral`).
2. Branch-cut-free real parametric coordinate `novikovTravRealCoordZ` (`1 / 2 * log ‖exp(2 z)‖`),
   its real derivative `(1 / Q).re` and $C^\infty$ smoothness away from lattice poles.
3. Real-slice local-inverse Theorem 3.2 (`novikovTrav_localInverse_solves_novikov`) and the global
   smooth bounded periodic Theorem 3.2 along `ℝ + L.halfPeriod₃` on any canonical rectangular
   lattice (`novikovTrav_global_periodic_solves_novikov`).

## Main declarations

* `Papers.arxiv_2205_14767.IsNovikovMomentumSolOn`,
  `Papers.arxiv_2205_14767.IsNovikovExpandedSolOn`,
  `Papers.arxiv_2205_14767.IsDPMomentumSolOn`,
  `Papers.arxiv_2205_14767.isNovikovMomentumSolOn_travellingWaveAnsatz_of_QRRel`,
  `Papers.arxiv_2205_14767.isNovikovExpandedSolOn_travellingWaveAnsatz_of_QRRel`,
  `Papers.arxiv_2205_14767.isDPMomentumSolOn_travellingWaveAnsatz_of_firstIntegral`.
* `Papers.arxiv_2205_14767.novikovTravRealCoordZ`,
  `Papers.arxiv_2205_14767.novikovTravRealCoordZ_eq_re_coordZ`,
  `Papers.arxiv_2205_14767.hasDerivAt_novikovTravRealCoordZ`,
  `Papers.arxiv_2205_14767.hasDerivAt_novikovTravRealCoordZ_eq_inv_Q`,
  `Papers.arxiv_2205_14767.contDiffAt_novikovTravRealCoordZ`,
  `Papers.arxiv_2205_14767.contDiffAt_novikovTravProfileR_re`,
  `Papers.arxiv_2205_14767.contDiffAt_novikovTravProfileQ_re`.
* `Papers.arxiv_2205_14767.novikovTrav_localInverse_solves_novikov`,
  `Papers.arxiv_2205_14767.novikovTrav_global_periodic_solves_novikov`.

## Source correspondence

* `cubicpeakonreduction.tex`: Section 3.2, Theorem 3.2
  (`\label{vntrav}`, eqs. (3.16)–(3.31), lines 1445–1569).

## Formalization Notes

None.
-/

public noncomputable section
open Complex Filter PeriodPair Set Topology
namespace Papers.arxiv_2205_14767
open scoped ContDiff

/-! ### Part 1: Real Spacetime PDE Travelling-Wave Bridges for Novikov & Degasperis–Procesi -/

/-- Spacetime solution predicate for Novikov's equation in momentum form (`novikovMomentumResidual`,
equation (1.12)) on $\Omega \subseteq \mathbb{R} \times \mathbb{R}$. -/
@[expose] def IsNovikovMomentumSolOn (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, novikovMomentumResidual u p.1 p.2 = 0
@[simp, grind =]
theorem isNovikovMomentumSolOn_iff (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsNovikovMomentumSolOn u Ω ↔ ∀ p ∈ Ω, novikovMomentumResidual u p.1 p.2 = 0 := Iff.rfl
/-- Spacetime solution predicate for Novikov's equation in expanded cubic form
(`novikovExpandedResidual`, equation (1.11)) on $\Omega \subseteq \mathbb{R} \times \mathbb{R}$. -/
@[expose] def IsNovikovExpandedSolOn (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, novikovExpandedResidual u p.1 p.2 = 0
@[simp, grind =]
theorem isNovikovExpandedSolOn_iff (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsNovikovExpandedSolOn u Ω ↔ ∀ p ∈ Ω, novikovExpandedResidual u p.1 p.2 = 0 := Iff.rfl
/-- Equivalence between `IsNovikovExpandedSolOn` and `IsNovikovMomentumSolOn` on any spacetime
region where the required partial derivatives exist. -/
theorem isNovikovExpandedSolOn_iff_isNovikovMomentumSolOn (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ))
    (ht0 : ∀ p ∈ Ω, DifferentiableAt ℝ (fun s ↦ u p.1 s) p.2)
    (ht2 : ∀ p ∈ Ω, DifferentiableAt ℝ (fun s ↦ deriv (deriv fun y ↦ u y s) p.1) p.2)
    (hx0 : ∀ p ∈ Ω, DifferentiableAt ℝ (fun y ↦ u y p.2) p.1)
    (hx2 : ∀ p ∈ Ω, DifferentiableAt ℝ (deriv (deriv fun y ↦ u y p.2)) p.1) :
    IsNovikovExpandedSolOn u Ω ↔ IsNovikovMomentumSolOn u Ω := by
  simp only [isNovikovExpandedSolOn_iff, isNovikovMomentumSolOn_iff]
  refine forall₂_congr fun p hp ↦ ?_
  rw [novikovExpandedResidual_eq_novikovMomentumResidual u p.1 p.2
    (ht0 p hp) (ht2 p hp) (hx0 p hp) (hx2 p hp)]
/-- Spacetime solution predicate for the Degasperis–Procesi equation in momentum form
(`dpMomentumResidual`, equation (1.13)) on $\Omega \subseteq \mathbb{R} \times \mathbb{R}$. -/
@[expose] def IsDPMomentumSolOn (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, dpMomentumResidual u p.1 p.2 = 0
@[simp, grind =]
theorem isDPMomentumSolOn_iff (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsDPMomentumSolOn u Ω ↔ ∀ p ∈ Ω, dpMomentumResidual u p.1 p.2 = 0 := Iff.rfl
/-- Exact reduction of `novikovMomentumResidual (travellingWaveAnsatz c U) x t` to the Novikov
travelling-wave ODE $-c M'(z) + 3 U(z) U'(z) M(z) + U(z)^2 M'(z)$ at $z = x - c t$, where
$M(z) = \mathrm{helmholtzMomentum}(U, z) = U(z) - U''(z)$. -/
theorem novikovMomentumResidual_travellingWaveAnsatz {S : Set ℝ} {c : ℝ} {U : ℝ → ℝ} {x t : ℝ}
    (hS : IsOpen S) (hU : ContDiffOn ℝ 3 U S) (hz : x - c * t ∈ S) :
    novikovMomentumResidual (travellingWaveAnsatz c U) x t =
      -c * deriv (helmholtzMomentum U) (x - c * t) +
        3 * U (x - c * t) * deriv U (x - c * t) * helmholtzMomentum U (x - c * t) +
        U (x - c * t) ^ 2 * deriv (helmholtzMomentum U) (x - c * t) := by
  rw [novikovMomentumResidual_def, deriv_spacetimeMomentum_travellingWaveAnsatz_t hS hU hz,
    travellingWaveAnsatz_def, deriv_travellingWaveAnsatz_x,
    deriv_spacetimeMomentum_travellingWaveAnsatz_x, spacetimeMomentum_travellingWaveAnsatz]
  ring
/-- Pointwise Novikov momentum-PDE solution from the Novikov travelling-wave ODE. -/
theorem novikovMomentumResidual_travellingWaveAnsatz_eq_zero_of_ode {S : Set ℝ} {c : ℝ}
    {U : ℝ → ℝ} {x t : ℝ} (hS : IsOpen S) (hU : ContDiffOn ℝ 3 U S) (hz : x - c * t ∈ S)
    (hode : -c * deriv (helmholtzMomentum U) (x - c * t) +
      3 * U (x - c * t) * deriv U (x - c * t) * helmholtzMomentum U (x - c * t) +
      U (x - c * t) ^ 2 * deriv (helmholtzMomentum U) (x - c * t) = 0) :
    novikovMomentumResidual (travellingWaveAnsatz c U) x t = 0 := by
  rw [novikovMomentumResidual_travellingWaveAnsatz hS hU hz, hode]
/-- Pointwise Novikov expanded-PDE solution from the Novikov travelling-wave ODE. -/
theorem novikovExpandedResidual_travellingWaveAnsatz_eq_zero_of_ode {S : Set ℝ} {c : ℝ}
    {U : ℝ → ℝ} {x t : ℝ} (hS : IsOpen S) (hU : ContDiffOn ℝ 3 U S) (hz : x - c * t ∈ S)
    (hode : -c * deriv (helmholtzMomentum U) (x - c * t) +
      3 * U (x - c * t) * deriv U (x - c * t) * helmholtzMomentum U (x - c * t) +
      U (x - c * t) ^ 2 * deriv (helmholtzMomentum U) (x - c * t) = 0) :
    novikovExpandedResidual (travellingWaveAnsatz c U) x t = 0 := by
  obtain ⟨ht0, ht2, hx0, _, hx2⟩ := differentiableAt_travellingWaveAnsatz_jet hS hU hz
  rw [novikovExpandedResidual_eq_novikovMomentumResidual _ x t ht0 ht2 hx0 hx2]
  exact novikovMomentumResidual_travellingWaveAnsatz_eq_zero_of_ode hS hU hz hode
/-- Derivative of the polynomial Novikov travelling-wave first integral $M(z)^2 (U(z)^2 - c)^3$:
$\frac{\mathrm{d}}{\mathrm{d}z}\big(M^2 (U^2 - c)^3\big) = 2 M (U^2 - c)^2 \big(-c M' + 3 U U' M +
U^2 M'\big)$. -/
theorem hasDerivAt_novikovFirstIntegral {S : Set ℝ} (c : ℝ) {U : ℝ → ℝ} {z : ℝ} (hS : IsOpen S)
    (hU : ContDiffOn ℝ 3 U S) (hz : z ∈ S) :
    HasDerivAt (fun y ↦ helmholtzMomentum U y ^ 2 * (U y ^ 2 - c) ^ 3)
      (2 * helmholtzMomentum U z * (U z ^ 2 - c) ^ 2 *
        (-c * deriv (helmholtzMomentum U) z + 3 * U z * deriv U z * helmholtzMomentum U z +
          U z ^ 2 * deriv (helmholtzMomentum U) z)) z := by
  obtain ⟨hd0, _, _, hdM⟩ := differentiableAt_iterated_of_contDiffOn_three hS hU hz
  refine ((hdM.hasDerivAt.pow 2).mul (((hd0.hasDerivAt.pow 2).sub_const c).pow 3)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]; ring
/-- Any $C^3$ solution $U$ of the nondegenerate polynomial first integral
$M(z)^2 (U(z)^2 - c)^3 = k$ ($k \neq 0$) on an open set $S \subseteq \mathbb{R}$ satisfies the
Novikov travelling-wave ODE on $S$. -/
theorem novikovTravRealODE_of_firstIntegral {S : Set ℝ} {c k : ℝ} {U : ℝ → ℝ} (hS : IsOpen S)
    (hU : ContDiffOn ℝ 3 U S) (hk : k ≠ 0)
    (hfirst : ∀ z ∈ S, helmholtzMomentum U z ^ 2 * (U z ^ 2 - c) ^ 3 = k) :
    ∀ z ∈ S, -c * deriv (helmholtzMomentum U) z +
      3 * U z * deriv U z * helmholtzMomentum U z +
      U z ^ 2 * deriv (helmholtzMomentum U) z = 0 := by
  intro z hz
  have hcongr : (fun y ↦ helmholtzMomentum U y ^ 2 * (U y ^ 2 - c) ^ 3) =ᶠ[𝓝 z] fun _ ↦ k := by
    filter_upwards [hS.mem_nhds hz] with y hy using hfirst y hy
  have hd0 := (hasDerivAt_novikovFirstIntegral c hS hU hz).unique
    ((hasDerivAt_const z k).congr_of_eventuallyEq hcongr)
  have hprod_ne : helmholtzMomentum U z ^ 2 * (U z ^ 2 - c) ^ 3 ≠ 0 := by
    rw [hfirst z hz]; exact hk
  have hM_ne : helmholtzMomentum U z ≠ 0 :=
    fun h0 ↦ hprod_ne (by rw [h0, zero_pow two_ne_zero, zero_mul])
  have hUc_ne : U z ^ 2 - c ≠ 0 :=
    fun h0 ↦ hprod_ne (by rw [h0, zero_pow (by decide), mul_zero])
  have hfac_ne : 2 * helmholtzMomentum U z * (U z ^ 2 - c) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hM_ne) (pow_ne_zero 2 hUc_ne)
  exact (mul_eq_zero.mp hd0).resolve_left hfac_ne
/-- Any $C^3$ profile $U$ coupled to $(Q, R)$ via $Q(z)^3 = M(z)^2$, $R(z)^2 = U(z)^2 Q(z)$, and
the Section 3.2 conservation relation $c Q(z) = R(z)^2 + \tilde{c}$ ($\tilde{c} \neq 0$) satisfies
$M(z)^2 (U(z)^2 - c)^3 = -\tilde{c}^3$ and the Novikov travelling-wave ODE on $S$. -/
theorem novikovTravRealODE_of_QRRel {S : Set ℝ} {c ctilde : ℝ} {U Q R : ℝ → ℝ} (hS : IsOpen S)
    (hU : ContDiffOn ℝ 3 U S) (hct : ctilde ≠ 0)
    (hQ : ∀ z ∈ S, Q z ^ 3 = helmholtzMomentum U z ^ 2)
    (hR : ∀ z ∈ S, R z ^ 2 = U z ^ 2 * Q z)
    (hQR : ∀ z ∈ S, c * Q z = R z ^ 2 + ctilde) :
    ∀ z ∈ S, -c * deriv (helmholtzMomentum U) z +
      3 * U z * deriv U z * helmholtzMomentum U z +
      U z ^ 2 * deriv (helmholtzMomentum U) z = 0 := by
  refine novikovTravRealODE_of_firstIntegral hS hU (neg_ne_zero.mpr (pow_ne_zero 3 hct)) ?_
  intro z hz
  have hlin : (U z ^ 2 - c) * Q z = -ctilde := by linear_combination -(hR z hz) - hQR z hz
  calc helmholtzMomentum U z ^ 2 * (U z ^ 2 - c) ^ 3
      = Q z ^ 3 * (U z ^ 2 - c) ^ 3 := by rw [← hQ z hz]
    _ = ((U z ^ 2 - c) * Q z) ^ 3 := by ring
    _ = (-ctilde) ^ 3 := by rw [hlin]
    _ = -ctilde ^ 3 := by ring
/-- Domain-level Novikov momentum-PDE solution theorem from the $(Q, R)$ conservation law
$c Q(z) = R(z)^2 + \tilde{c}$. -/
theorem isNovikovMomentumSolOn_travellingWaveAnsatz_of_QRRel {S : Set ℝ} {c ctilde : ℝ}
    {U Q R : ℝ → ℝ} (hS : IsOpen S) (hU : ContDiffOn ℝ 3 U S) (hct : ctilde ≠ 0)
    (hQ : ∀ z ∈ S, Q z ^ 3 = helmholtzMomentum U z ^ 2)
    (hR : ∀ z ∈ S, R z ^ 2 = U z ^ 2 * Q z)
    (hQR : ∀ z ∈ S, c * Q z = R z ^ 2 + ctilde) :
    IsNovikovMomentumSolOn (travellingWaveAnsatz c U) {p | p.1 - c * p.2 ∈ S} := by
  rw [isNovikovMomentumSolOn_iff]; intro p hp
  exact novikovMomentumResidual_travellingWaveAnsatz_eq_zero_of_ode hS hU hp
    (novikovTravRealODE_of_QRRel hS hU hct hQ hR hQR (p.1 - c * p.2) hp)
/-- Domain-level Novikov expanded-PDE solution theorem from the $(Q, R)$ conservation law
$c Q(z) = R(z)^2 + \tilde{c}$. -/
theorem isNovikovExpandedSolOn_travellingWaveAnsatz_of_QRRel {S : Set ℝ} {c ctilde : ℝ}
    {U Q R : ℝ → ℝ} (hS : IsOpen S) (hU : ContDiffOn ℝ 3 U S) (hct : ctilde ≠ 0)
    (hQ : ∀ z ∈ S, Q z ^ 3 = helmholtzMomentum U z ^ 2)
    (hR : ∀ z ∈ S, R z ^ 2 = U z ^ 2 * Q z)
    (hQR : ∀ z ∈ S, c * Q z = R z ^ 2 + ctilde) :
    IsNovikovExpandedSolOn (travellingWaveAnsatz c U) {p | p.1 - c * p.2 ∈ S} := by
  rw [isNovikovExpandedSolOn_iff_isNovikovMomentumSolOn _ _
    (fun p hp ↦ (differentiableAt_travellingWaveAnsatz_jet hS hU hp).1)
    (fun p hp ↦ (differentiableAt_travellingWaveAnsatz_jet hS hU hp).2.1)
    (fun p hp ↦ (differentiableAt_travellingWaveAnsatz_jet hS hU hp).2.2.1)
    (fun p hp ↦ (differentiableAt_travellingWaveAnsatz_jet hS hU hp).2.2.2.2)]
  exact isNovikovMomentumSolOn_travellingWaveAnsatz_of_QRRel hS hU hct hQ hR hQR
/-- Exact reduction of `bFamilyMomentumResidual b (travellingWaveAnsatz d U) x t` to the $b$-family
travelling-wave ODE $-d M'(z) + U(z) M'(z) + b U'(z) M(z)$ at $z = x - d t$. -/
theorem bFamilyMomentumResidual_travellingWaveAnsatz (b : ℝ) {S : Set ℝ} {d : ℝ} {U : ℝ → ℝ}
    {x t : ℝ} (hS : IsOpen S) (hU : ContDiffOn ℝ 3 U S) (hz : x - d * t ∈ S) :
    bFamilyMomentumResidual b (travellingWaveAnsatz d U) x t =
      -d * deriv (helmholtzMomentum U) (x - d * t) +
        U (x - d * t) * deriv (helmholtzMomentum U) (x - d * t) +
        b * deriv U (x - d * t) * helmholtzMomentum U (x - d * t) := by
  rw [bFamilyMomentumResidual_def, deriv_spacetimeMomentum_travellingWaveAnsatz_t hS hU hz,
    travellingWaveAnsatz_def, deriv_spacetimeMomentum_travellingWaveAnsatz_x,
    deriv_travellingWaveAnsatz_x, spacetimeMomentum_travellingWaveAnsatz]
/-- Exact reduction of `dpMomentumResidual (travellingWaveAnsatz d U) x t` ($b = 3$) via
`dpMomentumResidual_eq_bFamilyMomentumResidual`. -/
theorem dpMomentumResidual_travellingWaveAnsatz {S : Set ℝ} {d : ℝ} {U : ℝ → ℝ} {x t : ℝ}
    (hS : IsOpen S) (hU : ContDiffOn ℝ 3 U S) (hz : x - d * t ∈ S) :
    dpMomentumResidual (travellingWaveAnsatz d U) x t =
      -d * deriv (helmholtzMomentum U) (x - d * t) +
        U (x - d * t) * deriv (helmholtzMomentum U) (x - d * t) +
        3 * deriv U (x - d * t) * helmholtzMomentum U (x - d * t) := by
  rw [dpMomentumResidual_eq_bFamilyMomentumResidual,
    bFamilyMomentumResidual_travellingWaveAnsatz 3 hS hU hz]
/-- Pointwise Degasperis–Procesi PDE solution from the DP travelling-wave ODE. -/
theorem dpMomentumResidual_travellingWaveAnsatz_eq_zero_of_ode {S : Set ℝ} {d : ℝ} {U : ℝ → ℝ}
    {x t : ℝ} (hS : IsOpen S) (hU : ContDiffOn ℝ 3 U S) (hz : x - d * t ∈ S)
    (hode : -d * deriv (helmholtzMomentum U) (x - d * t) +
      U (x - d * t) * deriv (helmholtzMomentum U) (x - d * t) +
      3 * deriv U (x - d * t) * helmholtzMomentum U (x - d * t) = 0) :
    dpMomentumResidual (travellingWaveAnsatz d U) x t = 0 := by
  rw [dpMomentumResidual_travellingWaveAnsatz hS hU hz, hode]
/-- Any $C^3$ profile $U$ solving the Degasperis–Procesi cubic-density first integral
$(U(z) - d)^3 M(z) = k$ with $U(z) \neq d$ on an open set $S$ satisfies the DP travelling-wave ODE.
-/
theorem dpTravRealODE_of_firstIntegral {S : Set ℝ} {d k : ℝ} {U : ℝ → ℝ} (hS : IsOpen S)
    (hU : ContDiffOn ℝ 3 U S) (hUd : ∀ z ∈ S, U z ≠ d)
    (hfirst : ∀ z ∈ S, (U z - d) ^ 3 * helmholtzMomentum U z = k) :
    ∀ z ∈ S, -d * deriv (helmholtzMomentum U) z + U z * deriv (helmholtzMomentum U) z +
      3 * deriv U z * helmholtzMomentum U z = 0 := by
  intro z hz
  obtain ⟨hd0, _, _, hdM⟩ := differentiableAt_iterated_of_contDiffOn_three hS hU hz
  have hlhs : HasDerivAt (fun y ↦ (U y - d) ^ 3 * helmholtzMomentum U y) ((U z - d) ^ 2 * (-d *
      deriv (helmholtzMomentum U) z + U z * deriv (helmholtzMomentum U) z + 3 * deriv U z *
      helmholtzMomentum U z)) z := by
    refine (((hd0.hasDerivAt.sub_const d).pow 3).mul hdM.hasDerivAt).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, Pi.pow_apply]; ring
  have hcongr : (fun y ↦ (U y - d) ^ 3 * helmholtzMomentum U y) =ᶠ[𝓝 z] fun _ ↦ k := by
    filter_upwards [hS.mem_nhds hz] with y hy using hfirst y hy
  have hd_zero := hlhs.unique ((hasDerivAt_const z k).congr_of_eventuallyEq hcongr)
  exact (mul_eq_zero.mp hd_zero).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr (hUd z hz)))
/-- Domain-level Degasperis–Procesi travelling-wave solution theorem from the first integral
$(U(z) - d)^3 M(z) = k$. -/
theorem isDPMomentumSolOn_travellingWaveAnsatz_of_firstIntegral {S : Set ℝ} {d k : ℝ}
    {U : ℝ → ℝ} (hS : IsOpen S) (hU : ContDiffOn ℝ 3 U S) (hUd : ∀ z ∈ S, U z ≠ d)
    (hfirst : ∀ z ∈ S, (U z - d) ^ 3 * helmholtzMomentum U z = k) :
    IsDPMomentumSolOn (travellingWaveAnsatz d U) {p | p.1 - d * p.2 ∈ S} := by
  rw [isDPMomentumSolOn_iff]; intro p hp
  exact dpMomentumResidual_travellingWaveAnsatz_eq_zero_of_ode hS hU hp
    (dpTravRealODE_of_firstIntegral hS hU hUd hfirst (p.1 - d * p.2) hp)

/-! ### Part 2: Branch-Cut-Free Real Coordinate `novikovTravRealCoordZ` and Local Theorem 3.2 -/

private lemma complex_eq_ofReal_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext rfl hz

private lemma eventually_notMem_lattice_add_sub_two (L : PeriodPair) {Wplus Wminus Z : ℂ}
    (hZ : Z ∉ L.lattice) (hadd_p : Z + Wplus ∉ L.lattice) (hsub_p : Z - Wplus ∉ L.lattice)
    (hadd_m : Z + Wminus ∉ L.lattice) (hsub_m : Z - Wminus ∉ L.lattice) :
    ∀ᶠ u in 𝓝 Z, u ∉ L.lattice ∧ u + Wplus ∉ L.lattice ∧ u - Wplus ∉ L.lattice ∧
      u + Wminus ∉ L.lattice ∧ u - Wminus ∉ L.lattice := by
  have hopen := L.isClosed_lattice.isOpen_compl
  have h1 : ∀ᶠ u in 𝓝 Z, u ∉ L.lattice := hopen.mem_nhds hZ
  have h2 : ∀ᶠ u in 𝓝 Z, u + Wplus ∉ L.lattice :=
    (continuous_id.add continuous_const).continuousAt.eventually (hopen.mem_nhds hadd_p)
  have h3 : ∀ᶠ u in 𝓝 Z, u - Wplus ∉ L.lattice :=
    (continuous_id.sub continuous_const).continuousAt.eventually (hopen.mem_nhds hsub_p)
  have h4 : ∀ᶠ u in 𝓝 Z, u + Wminus ∉ L.lattice :=
    (continuous_id.add continuous_const).continuousAt.eventually (hopen.mem_nhds hadd_m)
  have h5 : ∀ᶠ u in 𝓝 Z, u - Wminus ∉ L.lattice :=
    (continuous_id.sub continuous_const).continuousAt.eventually (hopen.mem_nhds hsub_m)
  filter_upwards [h1, h2, h3, h4, h5] with u hu1 hu2 hu3 hu4 hu5 using ⟨hu1, hu2, hu3, hu4, hu5⟩

/-- Branch-cut-free real parametric spatial coordinate $z_{\mathbb{R}}(s) =
\tfrac{1}{2}\log|\exp(2 z(s + Z_0))|$ along $Z = s + Z_0$ ($s \in \mathbb{R}$), avoiding the
principal complex logarithm branch cut. -/
@[expose] def novikovTravRealCoordZ (L : PeriodPair) (Wplus Wminus c₀ Z₀ : ℂ)
    (s : ℝ) : ℝ :=
  1 / 2 * Real.log ‖novikovTravExpTwoZ L Wplus Wminus c₀ ((s : ℂ) + Z₀)‖

@[simp, grind =]
theorem novikovTravRealCoordZ_def (L : PeriodPair) (Wplus Wminus c₀ Z₀ : ℂ) (s : ℝ) :
    novikovTravRealCoordZ L Wplus Wminus c₀ Z₀ s =
      1 / 2 * Real.log ‖novikovTravExpTwoZ L Wplus Wminus c₀ ((s : ℂ) + Z₀)‖ := rfl

/-- Away from $\Lambda_L \pm W_\pm$, `novikovTravExpTwoZ L Wplus Wminus c₀ Z` equals
`Complex.exp (2 * novikovTravCoordZ L Wplus Wminus c₀ Z)`. -/
theorem novikovTravExpTwoZ_eq_exp_two_mul_coordZ (L : PeriodPair) (c₀ : ℂ) {Wplus Wminus Z : ℂ}
    (hsub_p : Z - Wplus ∉ L.lattice) (hsub_m : Z - Wminus ∉ L.lattice)
    (hadd_p : Z + Wplus ∉ L.lattice) (hadd_m : Z + Wminus ∉ L.lattice) :
    novikovTravExpTwoZ L Wplus Wminus c₀ Z =
      Complex.exp (2 * novikovTravCoordZ L Wplus Wminus c₀ Z) := by
  have hσsp := weierstrassSigma_ne_zero_of_notMem_lattice L hsub_p
  have hσsm := weierstrassSigma_ne_zero_of_notMem_lattice L hsub_m
  have hσap := weierstrassSigma_ne_zero_of_notMem_lattice L hadd_p
  have hσam := weierstrassSigma_ne_zero_of_notMem_lattice L hadd_m
  have harg : 2 * novikovTravCoordZ L Wplus Wminus c₀ Z =
      ((Complex.log (L.weierstrassSigma (Z - Wplus)) +
          Complex.log (L.weierstrassSigma (Z - Wminus))) -
        (Complex.log (L.weierstrassSigma (Z + Wplus)) +
          Complex.log (L.weierstrassSigma (Z + Wminus)))) +
        (2 * (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus) * Z + 2 * c₀) := by
    rw [novikovTravCoordZ_def]; ring
  rw [harg, Complex.exp_add, Complex.exp_sub, Complex.exp_add, Complex.exp_add,
    Complex.exp_log hσsp, Complex.exp_log hσsm, Complex.exp_log hσap, Complex.exp_log hσam,
    novikovTravExpTwoZ_def]

/-- Along $Z = s + Z_0$ away from $\Lambda_L \pm W_\pm$, `novikovTravRealCoordZ` agrees with
$\mathrm{Re}\,\mathrm{novikovTravCoordZ}(L, W_+, W_-, c_0, s + Z_0)$. -/
theorem novikovTravRealCoordZ_eq_re_coordZ (L : PeriodPair) (Wplus Wminus c₀ Z₀ : ℂ) {s : ℝ}
    (hsub_p : (s : ℂ) + Z₀ - Wplus ∉ L.lattice) (hsub_m : (s : ℂ) + Z₀ - Wminus ∉ L.lattice)
    (hadd_p : (s : ℂ) + Z₀ + Wplus ∉ L.lattice) (hadd_m : (s : ℂ) + Z₀ + Wminus ∉ L.lattice) :
    novikovTravRealCoordZ L Wplus Wminus c₀ Z₀ s =
      (novikovTravCoordZ L Wplus Wminus c₀ ((s : ℂ) + Z₀)).re := by
  rw [novikovTravRealCoordZ_def,
    novikovTravExpTwoZ_eq_exp_two_mul_coordZ L c₀ hsub_p hsub_m hadd_p hadd_m,
    Complex.norm_exp, Real.log_exp]
  simp

/-- Derivative of `novikovTravRealCoordZ` along $Z = s + Z_0$:
$\frac{\mathrm{d}}{\mathrm{d}s} z_{\mathbb{R}}(s) =
\mathrm{Re}\,\mathrm{novikovTravRecipQ}(L, W_+, W_-, s + Z_0)$. -/
theorem hasDerivAt_novikovTravRealCoordZ (L : PeriodPair) (Wplus Wminus c₀ Z₀ : ℂ) {s : ℝ}
    (hZ : (s : ℂ) + Z₀ ∉ L.lattice) (hWp : Wplus ∉ L.lattice) (hWm : Wminus ∉ L.lattice)
    (hsub_p : (s : ℂ) + Z₀ - Wplus ∉ L.lattice) (hsub_m : (s : ℂ) + Z₀ - Wminus ∉ L.lattice)
    (hadd_p : (s : ℂ) + Z₀ + Wplus ∉ L.lattice) (hadd_m : (s : ℂ) + Z₀ + Wminus ∉ L.lattice) :
    HasDerivAt (novikovTravRealCoordZ L Wplus Wminus c₀ Z₀)
      (novikovTravRecipQ L Wplus Wminus ((s : ℂ) + Z₀)).re s := by
  have h := (hasDerivAt_real_log_norm_comp_add (E := novikovTravExpTwoZ L Wplus Wminus c₀)
    (g := fun u ↦ 2 * novikovTravRecipQ L Wplus Wminus u)
    (novikovTravExpTwoZ_ne_zero L c₀ hsub_p hsub_m hadd_p hadd_m)
    (hasDerivAt_novikovTravExpTwoZ L c₀ hZ hWp hWm hsub_p hsub_m hadd_p hadd_m)).const_mul
    (1 / 2 : ℝ)
  refine h.congr_deriv ?_
  simp

/-- Hodograph derivative of `novikovTravRealCoordZ` along $Z = s + Z_0$:
$\frac{\mathrm{d}}{\mathrm{d}s} z_{\mathbb{R}}(s) = \mathrm{Re}\big(1 / Q(s + Z_0)\big)$. -/
theorem hasDerivAt_novikovTravRealCoordZ_eq_inv_Q (L : PeriodPair) (c W Wplus Wminus c₀ Z₀ : ℂ)
    {s : ℝ} (hZ : (s : ℂ) + Z₀ ∉ L.lattice) (hWp : Wplus ∉ L.lattice)
    (hWm : Wminus ∉ L.lattice) (hsub_p : (s : ℂ) + Z₀ - Wplus ∉ L.lattice)
    (hsub_m : (s : ℂ) + Z₀ - Wminus ∉ L.lattice) (hadd_p : (s : ℂ) + Z₀ + Wplus ∉ L.lattice)
    (hadd_m : (s : ℂ) + Z₀ + Wminus ∉ L.lattice) (hW'' : deriv ℘'[L] W ≠ 0)
    (hsum : ℘[L] Wplus + ℘[L] Wminus = 2 * ℘[L] W)
    (hprod : ℘[L] Wplus * ℘[L] Wminus = ℘[L] W ^ 2 + 1 / (4 * novikovTravCtilde L W))
    (hWp_ne_Wm : ℘[L] Wplus ≠ ℘[L] Wminus)
    (hWp' : ℘'[L] Wplus = c / (2 * novikovTravCtilde L W ^ 2 * (℘[L] Wplus - ℘[L] Wminus)))
    (hWm' : ℘'[L] Wminus = -℘'[L] Wplus) :
    HasDerivAt (novikovTravRealCoordZ L Wplus Wminus c₀ Z₀)
      (1 / novikovTravProfileQ L c W ((s : ℂ) + Z₀)).re s := by
  have hZp := weierstrassP_ne_of_add_sub_notMem_lattice L hZ hWp hadd_p hsub_p
  have hZm := weierstrassP_ne_of_add_sub_notMem_lattice L hZ hWm hadd_m hsub_m
  have hd := hasDerivAt_novikovTravRealCoordZ L Wplus Wminus c₀ Z₀ hZ hWp hWm
    hsub_p hsub_m hadd_p hadd_m
  rw [novikovTravRecipQ_eq L hW'' hsum hprod hWp_ne_Wm hWp' hWm' hZp hZm] at hd
  rw [novikovTravProfileQ_def, one_div_div]
  exact hd

/-- Smoothness (`ContDiffAt ℝ ∞`) of `novikovTravRealCoordZ` away from lattice poles. -/
theorem contDiffAt_novikovTravRealCoordZ (L : PeriodPair) (Wplus Wminus c₀ Z₀ : ℂ) {s : ℝ}
    (hZ : (s : ℂ) + Z₀ ∉ L.lattice) (hWp : Wplus ∉ L.lattice) (hWm : Wminus ∉ L.lattice)
    (hsub_p : (s : ℂ) + Z₀ - Wplus ∉ L.lattice) (hsub_m : (s : ℂ) + Z₀ - Wminus ∉ L.lattice)
    (hadd_p : (s : ℂ) + Z₀ + Wplus ∉ L.lattice) (hadd_m : (s : ℂ) + Z₀ + Wminus ∉ L.lattice) :
    ContDiffAt ℝ ∞ (novikovTravRealCoordZ L Wplus Wminus c₀ Z₀) s := by
  refine (contDiffAt_const (c := (1 / 2 : ℝ))).mul
    (contDiffAt_real_log_norm_comp_add
      (novikovTravExpTwoZ_ne_zero L c₀ hsub_p hsub_m hadd_p hadd_m) ?_)
  filter_upwards [eventually_notMem_lattice_add_sub_two L hZ hadd_p hsub_p hadd_m hsub_m] with
    u ⟨hu, huap, husp, huam, husm⟩
  exact (hasDerivAt_novikovTravExpTwoZ L c₀ hu hWp hWm husp husm huap huam).differentiableAt

/-- Smoothness (`ContDiffAt ℝ ∞`) of $t \mapsto \mathrm{Re}\,R(t + Z_0)$ away from $\Lambda_L$.
-/
theorem contDiffAt_novikovTravProfileR_re (L : PeriodPair) (W Z₀ : ℂ) {s : ℝ}
    (hZ : (s : ℂ) + Z₀ ∉ L.lattice) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ (novikovTravProfileR L W ((t : ℂ) + Z₀)).re) s := by
  have hdiff : ∀ᶠ u in 𝓝 ((s : ℂ) + Z₀), DifferentiableAt ℂ (novikovTravProfileR L W) u := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hZ] with u hu
    exact (hasDerivAt_novikovTravProfileR L W hu).differentiableAt
  obtain ⟨V, hV_sub, hV_open, hzV⟩ := _root_.eventually_nhds_iff.mp hdiff
  have hR_an : AnalyticAt ℂ (novikovTravProfileR L W) ((s : ℂ) + Z₀) :=
    (DifferentiableOn.analyticOnNhd (fun z hz ↦ (hV_sub z hz).differentiableWithinAt)
      hV_open) _ hzV
  have hR_cd : ContDiffAt ℝ ∞ (novikovTravProfileR L W) ((s : ℂ) + Z₀) :=
    (hR_an.contDiffAt :
      ContDiffAt ℂ ∞ (novikovTravProfileR L W) ((s : ℂ) + Z₀)).restrict_scalars ℝ
  have hg : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (t : ℂ) + Z₀) s :=
    (Complex.ofRealCLM.contDiff.add contDiff_const).contDiffAt
  have hRc : ContDiffAt ℝ ∞ (novikovTravProfileR L W ∘ fun t : ℝ ↦ (t : ℂ) + Z₀) s :=
    hR_cd.comp s hg
  exact Complex.reCLM.contDiff.contDiffAt.comp s hRc

/-- Smoothness (`ContDiffAt ℝ ∞`) of $t \mapsto \mathrm{Re}\,Q(t + Z_0)$ away from $\Lambda_L$.
-/
theorem contDiffAt_novikovTravProfileQ_re (L : PeriodPair) (c W Z₀ : ℂ) {s : ℝ}
    (hZ : (s : ℂ) + Z₀ ∉ L.lattice) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ (novikovTravProfileQ L c W ((t : ℂ) + Z₀)).re) s := by
  have hdiff : ∀ᶠ u in 𝓝 ((s : ℂ) + Z₀), DifferentiableAt ℂ (novikovTravProfileQ L c W) u := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hZ] with u hu
    have hRu := hasDerivAt_novikovTravProfileR L W hu
    exact (((hRu.pow 2).add_const (novikovTravCtilde L W)).div_const c).differentiableAt
  obtain ⟨V, hV_sub, hV_open, hzV⟩ := _root_.eventually_nhds_iff.mp hdiff
  have hQ_an : AnalyticAt ℂ (novikovTravProfileQ L c W) ((s : ℂ) + Z₀) :=
    (DifferentiableOn.analyticOnNhd (fun z hz ↦ (hV_sub z hz).differentiableWithinAt)
      hV_open) _ hzV
  have hQ_cd : ContDiffAt ℝ ∞ (novikovTravProfileQ L c W) ((s : ℂ) + Z₀) :=
    (hQ_an.contDiffAt :
      ContDiffAt ℂ ∞ (novikovTravProfileQ L c W) ((s : ℂ) + Z₀)).restrict_scalars ℝ
  have hg : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (t : ℂ) + Z₀) s :=
    (Complex.ofRealCLM.contDiff.add contDiff_const).contDiffAt
  have hQc : ContDiffAt ℝ ∞ (novikovTravProfileQ L c W ∘ fun t : ℝ ↦ (t : ℂ) + Z₀) s :=
    hQ_cd.comp s hg
  exact Complex.reCLM.contDiff.contDiffAt.comp s hQc

private lemma novikovTrav_secondDerivR_identity (L : PeriodPair) {W Z : ℂ}
    (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice) (hW'' : deriv ℘'[L] W ≠ 0) :
    novikovTravCtilde L W * deriv (deriv (novikovTravProfileR L W)) Z +
      (novikovTravProfileR L W Z ^ 2 + novikovTravCtilde L W) +
      2 * novikovTravProfileR L W Z * (novikovTravProfileR L W Z - novikovTravConstE L W) = 0 := by
  have hct_mul : 2 * novikovTravCtilde L W * deriv ℘'[L] W = 1 := by
    rw [novikovTravCtilde_def]; field_simp [hW'']
  have hR'' : deriv (deriv (novikovTravProfileR L W)) Z =
      -2 * novikovTravCtilde L W * deriv ℘'[L] Z := by
    have hev : deriv (novikovTravProfileR L W) =ᶠ[𝓝 Z]
        fun u ↦ -2 * novikovTravCtilde L W * ℘'[L] u := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hZ] with u hu
      exact (hasDerivAt_novikovTravProfileR L W hu).deriv
    exact (((L.hasDerivAt_derivWeierstrassP hZ).differentiableAt.hasDerivAt.const_mul
      (-2 * novikovTravCtilde L W)).congr_of_eventuallyEq hev).deriv
  have h2Z := L.deriv_derivWeierstrassP hZ
  have h2W := L.deriv_derivWeierstrassP hW
  rw [hR'', novikovTravProfileR_def, novikovTravConstE_def]
  linear_combination -2 * novikovTravCtilde L W ^ 2 * (h2Z - h2W) - novikovTravCtilde L W * hct_mul

private lemma novikovTrav_realSlice_QRRel (L : PeriodPair) {c W Z₀ : ℂ} {I S : Set ℝ}
    {ζ U ζ_inv : ℝ → ℝ} (sgn : ℝ) (hsgn : sgn ^ 2 = 1)
    (hI : IsOpen I) (hS : IsOpen S) (hU : ContDiffOn ℝ 3 U S)
    (hmap_mem : ∀ z ∈ S, ζ_inv z ∈ I) (hright : ∀ z ∈ S, ζ (ζ_inv z) = z)
    (hW : W ∉ L.lattice) (hW'' : deriv ℘'[L] W ≠ 0) (hc : c ≠ 0) (hc_im : c.im = 0)
    (hc2 : c ^ 2 = novikovTravVelocityCSq L W) (hct_im : (novikovTravCtilde L W).im = 0)
    (hlocus : ∀ s ∈ I, ((s : ℂ) + Z₀) ∉ L.lattice)
    (hR_im : ∀ s ∈ I, (novikovTravProfileR L W ((s : ℂ) + Z₀)).im = 0)
    (hQ_pos : ∀ s ∈ I, 0 < (novikovTravProfileQ L c W ((s : ℂ) + Z₀)).re)
    (hζ_deriv : ∀ s ∈ I,
      HasDerivAt ζ (1 / (novikovTravProfileQ L c W ((s : ℂ) + Z₀)).re) s)
    (hU_param : ∀ s ∈ I, U (ζ s) =
      sgn * (novikovTravProfileR L W ((s : ℂ) + Z₀)).re /
        Real.sqrt (novikovTravProfileQ L c W ((s : ℂ) + Z₀)).re) :
    let Q : ℝ → ℝ := fun z ↦ (novikovTravProfileQ L c W ((ζ_inv z : ℂ) + Z₀)).re
    let R : ℝ → ℝ := fun z ↦ (novikovTravProfileR L W ((ζ_inv z : ℂ) + Z₀)).re
    (∀ z ∈ S, Q z ^ 3 = helmholtzMomentum U z ^ 2) ∧
      (∀ z ∈ S, R z ^ 2 = U z ^ 2 * Q z) ∧
      (∀ z ∈ S, c.re * Q z = R z ^ 2 + (novikovTravCtilde L W).re) := by
  intro Q R
  let Rr : ℝ → ℝ := fun t ↦ (novikovTravProfileR L W ((t : ℂ) + Z₀)).re
  let R'r : ℝ → ℝ := fun t ↦ (-2 * novikovTravCtilde L W * ℘'[L] ((t : ℂ) + Z₀)).re
  let R''r : ℝ → ℝ := fun t ↦ (-2 * novikovTravCtilde L W * deriv ℘'[L] ((t : ℂ) + Z₀)).re
  let Qr : ℝ → ℝ := fun t ↦ (novikovTravProfileQ L c W ((t : ℂ) + Z₀)).re
  let Sr : ℝ → ℝ := fun t ↦ Real.sqrt (Qr t)
  have hc_ne_re : c.re ≠ 0 := fun h0 ↦ hc (Complex.ext h0 hc_im)
  have hct_ne_re : (novikovTravCtilde L W).re ≠ 0 := fun h0 ↦ by
    have hct0 : novikovTravCtilde L W = 0 := Complex.ext h0 hct_im
    rw [novikovTravCtilde_def] at hct0
    exact (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hW'')) hct0
  have hQ_eq_real : ∀ t ∈ I, c.re * Qr t = Rr t ^ 2 + (novikovTravCtilde L W).re := fun t ht ↦ by
    have hq : c * novikovTravProfileQ L c W ((t : ℂ) + Z₀) =
        novikovTravProfileR L W ((t : ℂ) + Z₀) ^ 2 + novikovTravCtilde L W := by
      rw [novikovTravProfileQ_def, mul_div_cancel₀ _ hc]
    have hRc := complex_eq_ofReal_of_im_eq_zero (hR_im t ht)
    have hcc := complex_eq_ofReal_of_im_eq_zero hc_im
    have hctc := complex_eq_ofReal_of_im_eq_zero hct_im
    have hQc_im : (novikovTravProfileQ L c W ((t : ℂ) + Z₀)).im = 0 := by
      rw [novikovTravProfileQ_def, hRc, hctc, hcc]
      norm_cast
    have hQc := complex_eq_ofReal_of_im_eq_zero hQc_im
    have hq' : (c.re : ℂ) * (Qr t : ℂ) = (Rr t : ℂ) ^ 2 + ((novikovTravCtilde L W).re : ℂ) := by
      dsimp only [Qr, Rr]
      rw [← hQc, ← hcc, ← hRc, ← hctc]
      exact hq
    exact_mod_cast hq'
  have hR_d : ∀ t ∈ I, HasDerivAt Rr (R'r t) t ∧
      (-2 * novikovTravCtilde L W * ℘'[L] ((t : ℂ) + Z₀)).im = 0 := fun t ht ↦ by
    have hcR := (hasDerivAt_novikovTravProfileR L W (hlocus t ht)).comp_add_const (t : ℂ) Z₀
    have h1 := hcR.comp_ofReal
    have hre : HasDerivAt Rr (R'r t) t := by simpa [Rr, R'r] using hcR.real_of_complex
    have him : HasDerivAt (fun s : ℝ ↦ (novikovTravProfileR L W ((s : ℂ) + Z₀)).im)
        (-2 * novikovTravCtilde L W * ℘'[L] ((t : ℂ) + Z₀)).im t := by
      simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h1
    have h0 : HasDerivAt (fun s : ℝ ↦ (novikovTravProfileR L W ((s : ℂ) + Z₀)).im) 0 t := by
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hI.mem_nhds ht] with s hs using hR_im s hs
    exact ⟨hre, him.unique h0⟩
  have hR'_d : ∀ t ∈ I, HasDerivAt R'r (R''r t) t ∧
      (-2 * novikovTravCtilde L W * deriv ℘'[L] ((t : ℂ) + Z₀)).im = 0 := fun t ht ↦ by
    have hd_c : HasDerivAt (fun z : ℂ ↦ -2 * novikovTravCtilde L W * ℘'[L] z)
        (-2 * novikovTravCtilde L W * deriv ℘'[L] ((t : ℂ) + Z₀)) ((t : ℂ) + Z₀) :=
      (L.hasDerivAt_derivWeierstrassP (hlocus t ht)).differentiableAt.hasDerivAt.const_mul _
    have hcR := hd_c.comp_add_const (t : ℂ) Z₀
    have h1 := hcR.comp_ofReal
    have hre : HasDerivAt R'r (R''r t) t := by simpa [R'r, R''r] using hcR.real_of_complex
    have him : HasDerivAt (fun s : ℝ ↦ (-2 * novikovTravCtilde L W * ℘'[L] ((s : ℂ) + Z₀)).im)
        (-2 * novikovTravCtilde L W * deriv ℘'[L] ((t : ℂ) + Z₀)).im t := by
      simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h1
    have h0 : HasDerivAt (fun s : ℝ ↦ (-2 * novikovTravCtilde L W * ℘'[L] ((s : ℂ) + Z₀)).im)
        0 t := by
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hI.mem_nhds ht] with s hs using (hR_d s hs).2
    exact ⟨hre, him.unique h0⟩
  have hQ_d : ∀ t ∈ I, HasDerivAt Qr (2 * Rr t * R'r t / c.re) t := fun t ht ↦ by
    have h_ev : Qr =ᶠ[𝓝 t] fun s : ℝ ↦ (Rr s ^ 2 + (novikovTravCtilde L W).re) / c.re := by
      filter_upwards [hI.mem_nhds ht] with s hs
      rw [← hQ_eq_real s hs, mul_div_cancel_left₀ _ hc_ne_re]
    refine ((((hR_d t ht).1.pow 2).add_const (novikovTravCtilde L W).re).div_const
      c.re).congr_of_eventuallyEq h_ev |>.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hS_d : ∀ t ∈ I, HasDerivAt Sr (Rr t * R'r t / (c.re * Sr t)) t := fun t ht ↦ by
    have hQpos := hQ_pos t ht
    refine ((hQ_d t ht).sqrt hQpos.ne').congr_deriv ?_
    dsimp only [Sr]; ring
  have hU'_eq : ∀ t ∈ I, ζ t ∈ S →
      deriv U (ζ t) = sgn * (novikovTravCtilde L W).re / c.re * (R'r t / Sr t) := by
    intro t ht hζt
    have hdU := (differentiableAt_iterated_of_contDiffOn_three hS hU hζt).1.hasDerivAt
    have hQr_pos := hQ_pos t ht
    have hSr_pos : 0 < Sr t := Real.sqrt_pos.mpr hQr_pos
    have hSr_sq : Sr t ^ 2 = Qr t := Real.sq_sqrt hQr_pos.le
    have hlhs : HasDerivAt (fun s ↦ U (ζ s)) (deriv U (ζ t) / Qr t) t := by
      refine (hdU.comp t (hζ_deriv t ht)).congr_deriv ?_; ring
    have hrhs : HasDerivAt (fun s ↦ sgn * Rr s / Sr s)
        (sgn * (R'r t * Sr t - Rr t * (Rr t * R'r t / (c.re * Sr t))) / Sr t ^ 2) t :=
      (((hR_d t ht).1.const_mul sgn).div (hS_d t ht) hSr_pos.ne').congr_deriv (by ring)
    have h_ev : (fun s ↦ sgn * Rr s / Sr s) =ᶠ[𝓝 t] fun s ↦ U (ζ s) := by
      filter_upwards [hI.mem_nhds ht] with s hs using (hU_param s hs).symm
    have hdeq := (hlhs.congr_of_eventuallyEq h_ev).unique hrhs
    apply mul_right_cancel₀ (inv_ne_zero hQr_pos.ne')
    calc deriv U (ζ t) * (Qr t)⁻¹ = deriv U (ζ t) / Qr t := by rw [div_eq_mul_inv]
      _ = sgn * (R'r t * Sr t - Rr t * (Rr t * R'r t / (c.re * Sr t))) / Sr t ^ 2 := hdeq
      _ = (sgn * (novikovTravCtilde L W).re / c.re * (R'r t / Sr t)) * (Qr t)⁻¹ := by
          have hQr_re : c.re * Sr t ^ 2 = Rr t ^ 2 + (novikovTravCtilde L W).re := by
            rw [hSr_sq]; exact hQ_eq_real t ht
          rw [← hSr_sq]; field_simp [hc_ne_re, hSr_pos.ne']
          linear_combination sgn * R'r t * hQr_re
  have hM_eq : ∀ z ∈ S, helmholtzMomentum U z = sgn * Sr (ζ_inv z) ^ 3 := by
    intro z hz
    set t := ζ_inv z
    have ht : t ∈ I := hmap_mem z hz
    have hζt : ζ t = z := hright z hz
    have hQr_pos := hQ_pos t ht
    have hSr_pos : 0 < Sr t := Real.sqrt_pos.mpr hQr_pos
    have hSr_sq : Sr t ^ 2 = Qr t := Real.sq_sqrt hQr_pos.le
    have hdU' := (differentiableAt_iterated_of_contDiffOn_three hS hU hz).2.1.hasDerivAt
    have hlhs : HasDerivAt (fun s ↦ deriv U (ζ s))
        (deriv (deriv U) z / Qr t) t := by
      have hdU'' := hdU'; rw [← hζt] at hdU''
      refine (hdU''.comp t (hζ_deriv t ht)).congr_deriv ?_; rw [hζt]; ring
    have hrhs : HasDerivAt (fun s ↦ sgn * (novikovTravCtilde L W).re / c.re * (R'r s / Sr s))
        (sgn * (novikovTravCtilde L W).re / c.re *
          ((R''r t * Sr t - R'r t * (Rr t * R'r t / (c.re * Sr t))) / Sr t ^ 2)) t :=
      ((hR'_d t ht).1.div (hS_d t ht) hSr_pos.ne').const_mul _
    have h_ev : (fun s ↦ sgn * (novikovTravCtilde L W).re / c.re * (R'r s / Sr s)) =ᶠ[𝓝 t]
        fun s ↦ deriv U (ζ s) := by
      filter_upwards [hI.mem_nhds ht,
        (hζ_deriv t ht).continuousAt.eventually (hS.mem_nhds (hζt ▸ hz))] with s hs hζs
      exact (hU'_eq s hs hζs).symm
    have hdeq := (hlhs.congr_of_eventuallyEq h_ev).unique hrhs
    have hode1 := novikovTravProfileR_solves_firstOrderRODE L (hlocus t ht) hW hW'' hc2
    have hode2 := novikovTrav_secondDerivR_identity L (hlocus t ht) hW hW''
    have hR''c : -2 * novikovTravCtilde L W * deriv ℘'[L] ((t : ℂ) + Z₀) =
        deriv (deriv (novikovTravProfileR L W)) ((t : ℂ) + Z₀) := by
      have hev : deriv (novikovTravProfileR L W) =ᶠ[𝓝 ((t : ℂ) + Z₀)]
          fun u ↦ -2 * novikovTravCtilde L W * ℘'[L] u := by
        filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds (hlocus t ht)] with u hu
        exact (hasDerivAt_novikovTravProfileR L W hu).deriv
      exact (((L.hasDerivAt_derivWeierstrassP (hlocus t ht)).differentiableAt.hasDerivAt.const_mul
        (-2 * novikovTravCtilde L W)).congr_of_eventuallyEq hev).deriv.symm
    have hRc := complex_eq_ofReal_of_im_eq_zero (hR_im t ht)
    have hR'c : deriv (novikovTravProfileR L W) ((t : ℂ) + Z₀) = (R'r t : ℂ) := by
      rw [(hasDerivAt_novikovTravProfileR L W (hlocus t ht)).deriv]
      exact complex_eq_ofReal_of_im_eq_zero (hR_d t ht).2
    have hR''cr : deriv (deriv (novikovTravProfileR L W)) ((t : ℂ) + Z₀) = (R''r t : ℂ) := by
      rw [← hR''c]; exact complex_eq_ofReal_of_im_eq_zero (hR'_d t ht).2
    have hcc := complex_eq_ofReal_of_im_eq_zero hc_im
    have hctc := complex_eq_ofReal_of_im_eq_zero hct_im
    rw [novikovTravFirstOrderRODE_def, hRc, hR'c, hcc, hctc] at hode1
    have he_im : (novikovTravConstE L W).im = 0 := by
      have him1 := congrArg Complex.im hode1
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add] at him1
      simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_im,
        Complex.ofReal_re, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_im,
        mul_zero, zero_mul, add_zero, zero_sub, zero_add] at him1
      have hden_ne : Rr t ^ 2 + (novikovTravCtilde L W).re ≠ 0 := by
        rw [← hQ_eq_real t ht]; exact mul_ne_zero hc_ne_re hQr_pos.ne'
      have him_eq : -2 * (novikovTravConstE L W).im * (Rr t ^ 2 + (novikovTravCtilde L W).re) =
          0 := by linear_combination him1
      exact (mul_eq_zero.mp (mul_eq_zero.mp him_eq |>.resolve_right hden_ne)).resolve_left
        (by norm_num)
    have hec := complex_eq_ofReal_of_im_eq_zero he_im
    rw [hec] at hode1
    rw [hRc, hR''cr, hctc, hec] at hode2
    have h1_re : (novikovTravCtilde L W).re * R'r t ^ 2 +
        2 * (Rr t - (novikovTravConstE L W).re) * (Rr t ^ 2 + (novikovTravCtilde L W).re) +
        c.re ^ 2 = 0 := by
      exact_mod_cast hode1
    have h2_re : (novikovTravCtilde L W).re * R''r t + (Rr t ^ 2 + (novikovTravCtilde L W).re) +
        2 * Rr t * (Rr t - (novikovTravConstE L W).re) = 0 := by
      exact_mod_cast hode2
    have hcomb : (novikovTravCtilde L W).re * (R''r t * (Rr t ^ 2 + (novikovTravCtilde L W).re) -
        Rr t * R'r t ^ 2) = c.re ^ 2 * (Rr t - Qr t ^ 2) := by
      have hQr_re : c.re * Qr t = Rr t ^ 2 + (novikovTravCtilde L W).re := hQ_eq_real t ht
      linear_combination (Rr t ^ 2 + (novikovTravCtilde L W).re) * h2_re - Rr t * h1_re +
        (Rr t ^ 2 + (novikovTravCtilde L W).re + c.re * Qr t) * hQr_re
    have hU'' : deriv (deriv U) z = sgn * (Rr t / Sr t - Sr t ^ 3) := by
      have hU''_mul : deriv (deriv U) z * (Qr t)⁻¹ = sgn * (novikovTravCtilde L W).re / c.re *
          ((R''r t * Sr t - R'r t * (Rr t * R'r t / (c.re * Sr t))) / Sr t ^ 2) := by
        simpa [div_eq_mul_inv] using hdeq
      have hQr_re : c.re * Qr t = Rr t ^ 2 + (novikovTravCtilde L W).re := hQ_eq_real t ht
      apply mul_right_cancel₀ (inv_ne_zero hQr_pos.ne')
      rw [hU''_mul]
      calc sgn * (novikovTravCtilde L W).re / c.re *
            ((R''r t * Sr t - R'r t * (Rr t * R'r t / (c.re * Sr t))) / Sr t ^ 2)
          = sgn * ((novikovTravCtilde L W).re * (R''r t * (c.re * Qr t) - Rr t * R'r t ^ 2)) /
              (c.re ^ 2 * Sr t ^ 3) := by
            rw [← hSr_sq]; field_simp [hc_ne_re, hSr_pos.ne']
        _ = sgn * ((novikovTravCtilde L W).re *
              (R''r t * (Rr t ^ 2 + (novikovTravCtilde L W).re) - Rr t * R'r t ^ 2)) /
              (c.re ^ 2 * Sr t ^ 3) := by rw [hQr_re]
        _ = sgn * (c.re ^ 2 * (Rr t - Qr t ^ 2)) / (c.re ^ 2 * Sr t ^ 3) := by rw [hcomb]
        _ = sgn * (Rr t / Sr t - Sr t ^ 3) * (Qr t)⁻¹ := by
            rw [← hSr_sq]; field_simp [hc_ne_re, hSr_pos.ne']
    rw [helmholtzMomentum_def, ← hζt, hU_param t ht, hζt, hU'']; ring
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ hQ_eq_real (ζ_inv z) (hmap_mem z hz)⟩
  · have hQr_pos := hQ_pos (ζ_inv z) (hmap_mem z hz)
    have hSr_sq : Real.sqrt (Q z) ^ 2 = Q z := Real.sq_sqrt hQr_pos.le
    rw [hM_eq z hz, mul_pow, hsgn, one_mul, ← hSr_sq]; ring
  · have hQr_pos := hQ_pos (ζ_inv z) (hmap_mem z hz)
    have hSr_sq : Real.sqrt (Q z) ^ 2 = Q z := Real.sq_sqrt hQr_pos.le
    rw [show U z = U (ζ (ζ_inv z)) by rw [hright z hz], hU_param (ζ_inv z) (hmap_mem z hz),
      div_pow, mul_pow, hsgn, one_mul]
    change R z ^ 2 = R z ^ 2 / Real.sqrt (Q z) ^ 2 * Q z
    rw [hSr_sq, div_mul_cancel₀ _ hQr_pos.ne']

/-- **Local-inverse real-slice Theorem 3.2**: near any regular real point $s_0$ along $Z = s + Z_0$
where $c$, $\tilde{c}$, and $R(s + Z_0)$ are real and $\mathrm{Re}\,Q(s_0 + Z_0) > 0$, inverting
the branch-cut-free coordinate $z_{\mathbb{R}}(s) = \mathrm{novikovTravRealCoordZ}(L, W_+, W_-,
c_0, Z_0, s)$ via `ContDiffAt.to_localInverse` produces a smooth ($C^\infty$) real profile $U$ on
an open neighborhood $V \ni z_{\mathbb{R}}(s_0)$ solving the first integral $M^2(U^2 - c)^3 =
-\tilde{c}^3$ and both `IsNovikovMomentumSolOn` and `IsNovikovExpandedSolOn` for either choice of
sign `sgn` (`sgn ^ 2 = 1`). -/
theorem novikovTrav_localInverse_solves_novikov
    (L : PeriodPair) (c W Wplus Wminus c₀ Z₀ : ℂ) (s₀ sgn : ℝ)
    (hsgn : sgn ^ 2 = 1) (hW : W ∉ L.lattice) (hWp : Wplus ∉ L.lattice)
    (hWm : Wminus ∉ L.lattice) (hW'' : deriv ℘'[L] W ≠ 0) (hc : c ≠ 0)
    (hc_im : c.im = 0) (hc2 : c ^ 2 = novikovTravVelocityCSq L W)
    (hct_im : (novikovTravCtilde L W).im = 0)
    (hsum : ℘[L] Wplus + ℘[L] Wminus = 2 * ℘[L] W)
    (hprod : ℘[L] Wplus * ℘[L] Wminus = ℘[L] W ^ 2 + 1 / (4 * novikovTravCtilde L W))
    (hWp_ne_Wm : ℘[L] Wplus ≠ ℘[L] Wminus)
    (hWp' : ℘'[L] Wplus = c / (2 * novikovTravCtilde L W ^ 2 * (℘[L] Wplus - ℘[L] Wminus)))
    (hWm' : ℘'[L] Wminus = -℘'[L] Wplus)
    (hlocus : ∀ᶠ s : ℝ in 𝓝 s₀, ((s : ℂ) + Z₀) ∉ L.lattice ∧
      ((s : ℂ) + Z₀) + Wplus ∉ L.lattice ∧ ((s : ℂ) + Z₀) - Wplus ∉ L.lattice ∧
      ((s : ℂ) + Z₀) + Wminus ∉ L.lattice ∧ ((s : ℂ) + Z₀) - Wminus ∉ L.lattice)
    (hR_im : ∀ᶠ s : ℝ in 𝓝 s₀, (novikovTravProfileR L W ((s : ℂ) + Z₀)).im = 0)
    (hQ_pos : 0 < (novikovTravProfileQ L c W ((s₀ : ℂ) + Z₀)).re) :
    ∃ (U : ℝ → ℝ) (V : Set ℝ),
      IsOpen V ∧ novikovTravRealCoordZ L Wplus Wminus c₀ Z₀ s₀ ∈ V ∧
      ContDiffOn ℝ ∞ U V ∧
      (∀ᶠ s : ℝ in 𝓝 s₀, U (novikovTravRealCoordZ L Wplus Wminus c₀ Z₀ s) =
        sgn * (novikovTravProfileR L W ((s : ℂ) + Z₀)).re /
          Real.sqrt (novikovTravProfileQ L c W ((s : ℂ) + Z₀)).re) ∧
      (∀ z ∈ V, helmholtzMomentum U z ^ 2 * (U z ^ 2 - c.re) ^ 3 =
        -(novikovTravCtilde L W).re ^ 3) ∧
      IsNovikovMomentumSolOn (travellingWaveAnsatz c.re U) {p | p.1 - c.re * p.2 ∈ V} ∧
      IsNovikovExpandedSolOn (travellingWaveAnsatz c.re U) {p | p.1 - c.re * p.2 ∈ V} := by
  let ζ : ℝ → ℝ := novikovTravRealCoordZ L Wplus Wminus c₀ Z₀
  have hs₀_loc := hlocus.self_of_nhds
  have hζ_sm : ContDiffAt ℝ ∞ ζ s₀ :=
    contDiffAt_novikovTravRealCoordZ L Wplus Wminus c₀ Z₀ hs₀_loc.1 hWp hWm
      hs₀_loc.2.2.1 hs₀_loc.2.2.2.2 hs₀_loc.2.1 hs₀_loc.2.2.2.1
  have hζ_d0 : HasDerivAt ζ (1 / novikovTravProfileQ L c W ((s₀ : ℂ) + Z₀)).re s₀ :=
    hasDerivAt_novikovTravRealCoordZ_eq_inv_Q L c W Wplus Wminus c₀ Z₀ hs₀_loc.1 hWp hWm
      hs₀_loc.2.2.1 hs₀_loc.2.2.2.2 hs₀_loc.2.1 hs₀_loc.2.2.2.1
      hW'' hsum hprod hWp_ne_Wm hWp' hWm'
  have hQ₀_im : (novikovTravProfileQ L c W ((s₀ : ℂ) + Z₀)).im = 0 := by
    rw [novikovTravProfileQ_def, complex_eq_ofReal_of_im_eq_zero hR_im.self_of_nhds,
      complex_eq_ofReal_of_im_eq_zero hct_im, complex_eq_ofReal_of_im_eq_zero hc_im]
    norm_cast
  have h1Q₀_eq : (1 / novikovTravProfileQ L c W ((s₀ : ℂ) + Z₀)).re =
      1 / (novikovTravProfileQ L c W ((s₀ : ℂ) + Z₀)).re := by
    rw [complex_eq_ofReal_of_im_eq_zero hQ₀_im]; norm_cast
  have hd0_ne : (1 / novikovTravProfileQ L c W ((s₀ : ℂ) + Z₀)).re ≠ 0 := by
    rw [h1Q₀_eq]; exact one_div_ne_zero hQ_pos.ne'
  have hf' := hζ_d0.hasFDerivAt_equiv hd0_ne
  have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hζ_sm.toOpenPartialHomeomorph ζ hf' hn0
  let ζ_inv : ℝ → ℝ := e.symm
  have hQ_cont : ContinuousAt
      (fun s : ℝ ↦ (novikovTravProfileQ L c W ((s : ℂ) + Z₀)).re) s₀ :=
    (contDiffAt_novikovTravProfileQ_re L c W Z₀ hs₀_loc.1).continuousAt
  have hall : ∀ᶠ s in 𝓝 s₀, s ∈ e.source ∧
      (((s : ℂ) + Z₀) ∉ L.lattice ∧
        ((s : ℂ) + Z₀) + Wplus ∉ L.lattice ∧ ((s : ℂ) + Z₀) - Wplus ∉ L.lattice ∧
        ((s : ℂ) + Z₀) + Wminus ∉ L.lattice ∧ ((s : ℂ) + Z₀) - Wminus ∉ L.lattice) ∧
      (novikovTravProfileR L W ((s : ℂ) + Z₀)).im = 0 ∧
      0 < (novikovTravProfileQ L c W ((s : ℂ) + Z₀)).re :=
    Filter.Eventually.and
      (e.open_source.mem_nhds (hζ_sm.mem_toOpenPartialHomeomorph_source hf' hn0))
      (hlocus.and (hR_im.and (hQ_cont.eventually (Ioi_mem_nhds hQ_pos))))
  obtain ⟨I, hI_sub, hI_open, hs₀_I⟩ := _root_.eventually_nhds_iff.mp hall
  let V : Set ℝ := e.target ∩ ζ_inv ⁻¹' I
  have hV_open : IsOpen V := e.isOpen_inter_preimage_symm hI_open
  have hs₀_V : ζ s₀ ∈ V := ⟨hζ_sm.image_mem_toOpenPartialHomeomorph_target hf' hn0, by
    change hζ_sm.localInverse hf' hn0 (ζ s₀) ∈ I
    rw [hζ_sm.localInverse_apply_image hf' hn0]
    exact hs₀_I⟩
  let U : ℝ → ℝ := fun z ↦
    sgn * (novikovTravProfileR L W ((ζ_inv z : ℂ) + Z₀)).re /
      Real.sqrt (novikovTravProfileQ L c W ((ζ_inv z : ℂ) + Z₀)).re
  have hζ_inv_cd : ∀ z ∈ V, ContDiffAt ℝ ∞ ζ_inv z := fun z hz ↦ by
    rcases eq_or_ne z (ζ s₀) with rfl | _
    · exact hζ_sm.to_localInverse hf' hn0
    · obtain ⟨-, hs_loc, hs_Rim, hs_Qpos⟩ := hI_sub (ζ_inv z) hz.2
      have hQs_im : (novikovTravProfileQ L c W ((ζ_inv z : ℂ) + Z₀)).im = 0 := by
        rw [novikovTravProfileQ_def, complex_eq_ofReal_of_im_eq_zero hs_Rim,
          complex_eq_ofReal_of_im_eq_zero hct_im, complex_eq_ofReal_of_im_eq_zero hc_im]
        norm_cast
      have hd_ne : (1 / novikovTravProfileQ L c W ((ζ_inv z : ℂ) + Z₀)).re ≠ 0 := by
        rw [complex_eq_ofReal_of_im_eq_zero hQs_im]; norm_cast; exact one_div_ne_zero hs_Qpos.ne'
      exact e.contDiffAt_symm_deriv hd_ne hz.1
        (hasDerivAt_novikovTravRealCoordZ_eq_inv_Q L c W Wplus Wminus c₀ Z₀ hs_loc.1 hWp hWm
          hs_loc.2.2.1 hs_loc.2.2.2.2 hs_loc.2.1 hs_loc.2.2.2.1
          hW'' hsum hprod hWp_ne_Wm hWp' hWm')
        (contDiffAt_novikovTravRealCoordZ L Wplus Wminus c₀ Z₀ hs_loc.1 hWp hWm
          hs_loc.2.2.1 hs_loc.2.2.2.2 hs_loc.2.1 hs_loc.2.2.2.1)
  have hU_cd : ContDiffOn ℝ ∞ U V := fun z hz ↦ by
    obtain ⟨-, hs_loc, -, hs_Qpos⟩ := hI_sub (ζ_inv z) hz.2
    have hR_cd := (contDiffAt_novikovTravProfileR_re L W Z₀ hs_loc.1).comp z (hζ_inv_cd z hz)
    have hQ_cd := (contDiffAt_novikovTravProfileQ_re L c W Z₀ hs_loc.1).comp z (hζ_inv_cd z hz)
    have hS_cd := hQ_cd.sqrt hs_Qpos.ne'
    exact ((contDiffAt_const.mul hR_cd).div hS_cd
      (Real.sqrt_pos.mpr hs_Qpos).ne').contDiffWithinAt
  have hU_ζ : ∀ s ∈ I, U (ζ s) =
      sgn * (novikovTravProfileR L W ((s : ℂ) + Z₀)).re /
        Real.sqrt (novikovTravProfileQ L c W ((s : ℂ) + Z₀)).re := fun s hs ↦ by
    have hleft : ζ_inv (ζ s) = s := e.left_inv (hI_sub s hs).1
    dsimp only [U]; rw [hleft]
  have hU_ev : ∀ᶠ s in 𝓝 s₀, U (ζ s) =
      sgn * (novikovTravProfileR L W ((s : ℂ) + Z₀)).re /
        Real.sqrt (novikovTravProfileQ L c W ((s : ℂ) + Z₀)).re :=
    Filter.eventually_of_mem (hI_open.mem_nhds hs₀_I) hU_ζ
  have hQ_real_im : ∀ s ∈ I, (novikovTravProfileQ L c W ((s : ℂ) + Z₀)).im = 0 := fun s hs ↦ by
    rw [novikovTravProfileQ_def, complex_eq_ofReal_of_im_eq_zero (hI_sub s hs).2.2.1,
      complex_eq_ofReal_of_im_eq_zero hct_im, complex_eq_ofReal_of_im_eq_zero hc_im]
    norm_cast
  obtain ⟨hQ, hR, hQR⟩ := novikovTrav_realSlice_QRRel L sgn hsgn hI_open hV_open
    (hU_cd.of_le (by simp)) (fun z hz ↦ hz.2) (fun z hz ↦ e.right_inv hz.1)
    hW hW'' hc hc_im hc2 hct_im (fun s hs ↦ (hI_sub s hs).2.1.1)
    (fun s hs ↦ (hI_sub s hs).2.2.1) (fun s hs ↦ (hI_sub s hs).2.2.2)
    (fun s hs ↦ by
      have hs_loc := (hI_sub s hs).2.1
      have hd := hasDerivAt_novikovTravRealCoordZ_eq_inv_Q L c W Wplus Wminus c₀ Z₀ hs_loc.1
        hWp hWm hs_loc.2.2.1 hs_loc.2.2.2.2 hs_loc.2.1 hs_loc.2.2.2.1
        hW'' hsum hprod hWp_ne_Wm hWp' hWm'
      rwa [complex_eq_ofReal_of_im_eq_zero (hQ_real_im s hs),
        show (1 / ((novikovTravProfileQ L c W ((s : ℂ) + Z₀)).re : ℂ)).re =
          1 / (novikovTravProfileQ L c W ((s : ℂ) + Z₀)).re by norm_cast] at hd)
    hU_ζ
  have hct_ne_re : (novikovTravCtilde L W).re ≠ 0 := fun h0 ↦ by
    have hct0 : novikovTravCtilde L W = 0 := Complex.ext h0 hct_im
    rw [novikovTravCtilde_def] at hct0
    exact (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hW'')) hct0
  have hfirst : ∀ z ∈ V, helmholtzMomentum U z ^ 2 * (U z ^ 2 - c.re) ^ 3 =
      -(novikovTravCtilde L W).re ^ 3 := fun z hz ↦ by
    have hQr := hQR z hz
    have hRr := hR z hz
    have hQpos := (hI_sub (ζ_inv z) hz.2).2.2.2
    have hlin : (U z ^ 2 - c.re) *
        (novikovTravProfileQ L c W ((ζ_inv z : ℂ) + Z₀)).re = -(novikovTravCtilde L W).re := by
      dsimp only at hQr hRr; linear_combination -hRr - hQr
    calc helmholtzMomentum U z ^ 2 * (U z ^ 2 - c.re) ^ 3
        = (novikovTravProfileQ L c W ((ζ_inv z : ℂ) + Z₀)).re ^ 3 * (U z ^ 2 - c.re) ^ 3 := by
          rw [← hQ z hz]
      _ = ((U z ^ 2 - c.re) * (novikovTravProfileQ L c W ((ζ_inv z : ℂ) + Z₀)).re) ^ 3 := by ring
      _ = (-(novikovTravCtilde L W).re) ^ 3 := by rw [hlin]
      _ = -(novikovTravCtilde L W).re ^ 3 := by ring
  exact ⟨U, V, hV_open, hs₀_V, hU_cd, hU_ev, hfirst,
    isNovikovMomentumSolOn_travellingWaveAnsatz_of_QRRel hV_open (hU_cd.of_le (by simp))
      hct_ne_re hQ hR hQR,
    isNovikovExpandedSolOn_travellingWaveAnsatz_of_QRRel hV_open (hU_cd.of_le (by simp))
      hct_ne_re hQ hR hQR⟩

/-! ### Part 3: Global Smooth Bounded Periodic Theorem 3.2 on Rectangular Lattices -/

private lemma novikovTrav_pole_im_ne_zero (L : PeriodPair) {W Wplus Wminus : ℂ}
    (hPW_im : (℘[L] W).im = 0) (hct_im : (novikovTravCtilde L W).im = 0)
    (hct_pos : 0 < (novikovTravCtilde L W).re)
    (hsum : ℘[L] Wplus + ℘[L] Wminus = 2 * ℘[L] W)
    (hprod : ℘[L] Wplus * ℘[L] Wminus = ℘[L] W ^ 2 + 1 / (4 * novikovTravCtilde L W)) :
    (℘[L] Wplus).im ≠ 0 ∧ (℘[L] Wminus).im ≠ 0 := by
  have hct_ne : novikovTravCtilde L W ≠ 0 := mt (congrArg Complex.re) hct_pos.ne'
  have hsq := novikovTrav_weierstrassP_sub_sq L hsum hprod hct_ne
  have hp_ne_im : (℘[L] Wplus).im ≠ 0 := fun h0 ↦ by
    have hm_im : (℘[L] Wminus).im = 0 := by
      have him := congrArg Complex.im hsum
      simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, mul_zero, add_zero, hPW_im, h0, zero_add] at him
      exact him
    have hre := congrArg Complex.re hsq
    rw [complex_eq_ofReal_of_im_eq_zero h0, complex_eq_ofReal_of_im_eq_zero hm_im,
      complex_eq_ofReal_of_im_eq_zero hct_im] at hre
    norm_cast at hre
    simp only [Int.cast_negSucc, zero_add] at hre
    have hneg : -1 / (novikovTravCtilde L W).re < 0 :=
      div_neg_of_neg_of_pos (by norm_num) hct_pos
    linarith [sq_nonneg ((℘[L] Wplus).re - (℘[L] Wminus).re)]
  have hm_ne_im : (℘[L] Wminus).im ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im hsum
    simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, mul_zero, add_zero, hPW_im, h0, add_zero] at him
    exact hp_ne_im him
  exact ⟨hp_ne_im, hm_ne_im⟩

/-- **Global smooth bounded periodic Theorem 3.2 on `ℝ + L.halfPeriod₃`**: for any canonical
rectangular lattice `L`, real parameter `W : ℝ` with `(W : ℂ) ∉ L.lattice`,
`deriv ℘'[L] (W : ℂ) ≠ 0`, `0 < (novikovTravCtilde L (W : ℂ)).re`, positive real wave speed `c > 0`
with `(c : ℂ) ^ 2 = novikovTravVelocityCSq L (W : ℂ)`, and pole parameters `Wplus, Wminus`
satisfying the Vieta and derivative relations (3.20)–(3.23), `novikovTravRealCoordZ` is a global
$C^\infty$ diffeomorphism $\mathbb{R} \xrightarrow{\sim} \mathbb{R}$, yielding a global $C^\infty$
bounded $T$-periodic Novikov travelling-wave solution on all of $\mathbb{R} \times \mathbb{R}$ with
exact period $T = \mathrm{Re}\big(2(\omega_1(\zeta_L(W_+) + \zeta_L(W_-)) - (W_+ + W_-)
\zeta_L(\omega_1))\big) > 0$. -/
theorem novikovTrav_global_periodic_solves_novikov
    (L : PeriodPair) (hL : IsRectangularBasis L) (W : ℝ) (Wplus Wminus c₀ : ℂ)
    (c sgn : ℝ) (hsgn : sgn ^ 2 = 1) (hc_pos : 0 < c)
    (hW : (W : ℂ) ∉ L.lattice) (hW'' : deriv ℘'[L] (W : ℂ) ≠ 0)
    (hct_pos : 0 < (novikovTravCtilde L (W : ℂ)).re)
    (hc2 : (c : ℂ) ^ 2 = novikovTravVelocityCSq L (W : ℂ))
    (hWp : Wplus ∉ L.lattice) (hWm : Wminus ∉ L.lattice)
    (hsum : ℘[L] Wplus + ℘[L] Wminus = 2 * ℘[L] (W : ℂ))
    (hprod : ℘[L] Wplus * ℘[L] Wminus = ℘[L] (W : ℂ) ^ 2 + 1 / (4 * novikovTravCtilde L (W : ℂ)))
    (hWp_ne_Wm : ℘[L] Wplus ≠ ℘[L] Wminus)
    (hWp' : ℘'[L] Wplus =
      (c : ℂ) / (2 * novikovTravCtilde L (W : ℂ) ^ 2 * (℘[L] Wplus - ℘[L] Wminus)))
    (hWm' : ℘'[L] Wminus = -℘'[L] Wplus) :
    ∃ (U : ℝ → ℝ) (T B : ℝ),
      0 < T ∧
      T = (2 * (L.halfPeriod₁ * (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus) -
        (Wplus + Wminus) * L.weierstrassZeta L.halfPeriod₁)).re ∧
      ContDiff ℝ ∞ U ∧ Function.Periodic U T ∧ (∀ z : ℝ, |U z| ≤ B) ∧
      (∀ s : ℝ, U (novikovTravRealCoordZ L Wplus Wminus c₀ L.halfPeriod₃ s) =
        sgn * (novikovTravProfileR L (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).re /
          Real.sqrt (novikovTravProfileQ L (c : ℂ) (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).re) ∧
      (∀ z : ℝ, helmholtzMomentum U z ^ 2 * (U z ^ 2 - c) ^ 3 =
        -(novikovTravCtilde L (W : ℂ)).re ^ 3) ∧
      IsNovikovMomentumSolOn (travellingWaveAnsatz c U) Set.univ ∧
      IsNovikovExpandedSolOn (travellingWaveAnsatz c U) Set.univ := by
  have hPW_im : (℘[L] (W : ℂ)).im = 0 := weierstrassP_real_im hL.g₂_im hL.g₃_im W
  have hg₂_im : L.g₂.im = 0 := hL.g₂_im
  have hDD_im : (deriv ℘'[L] (W : ℂ)).im = 0 := by
    rw [L.deriv_derivWeierstrassP hW, complex_eq_ofReal_of_im_eq_zero hPW_im,
      complex_eq_ofReal_of_im_eq_zero hg₂_im]
    norm_cast
  have hct_im : (novikovTravCtilde L (W : ℂ)).im = 0 := by
    rw [novikovTravCtilde_def, complex_eq_ofReal_of_im_eq_zero hDD_im]
    norm_cast
  obtain ⟨hWp_im, hWm_im⟩ :=
    novikovTrav_pole_im_ne_zero L hPW_im hct_im hct_pos hsum hprod
  have hnot_pm_lat : ∀ (V : ℂ), (℘[L] V).im ≠ 0 → ∀ s : ℝ,
      ((s : ℂ) + L.halfPeriod₃) + V ∉ L.lattice ∧
      ((s : ℂ) + L.halfPeriod₃) - V ∉ L.lattice := by
    intro V hVim s
    have hP_s : (℘[L] ((s : ℂ) + L.halfPeriod₃)).im = 0 :=
      hL.weierstrassP_add_halfPeriod₃_im s
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
    · have hV_eq : V = -((s : ℂ) + L.halfPeriod₃) +
          (⟨((s : ℂ) + L.halfPeriod₃) + V, hmem⟩ : L.lattice) := by ring
      have hPV : ℘[L] V = ℘[L] ((s : ℂ) + L.halfPeriod₃) := by
        rw [hV_eq, L.weierstrassP_add_coe, L.weierstrassP_neg]
      exact hVim (by rw [hPV, hP_s])
    · have hV_eq : V = ((s : ℂ) + L.halfPeriod₃) +
          (⟨-(((s : ℂ) + L.halfPeriod₃) - V), L.lattice.neg_mem hmem⟩ : L.lattice) := by ring
      have hPV : ℘[L] V = ℘[L] ((s : ℂ) + L.halfPeriod₃) := by
        rw [hV_eq, L.weierstrassP_add_coe]
      exact hVim (by rw [hPV, hP_s])
  have hloc : ∀ s : ℝ, ((s : ℂ) + L.halfPeriod₃) ∉ L.lattice ∧
      ((s : ℂ) + L.halfPeriod₃) + Wplus ∉ L.lattice ∧
      ((s : ℂ) + L.halfPeriod₃) - Wplus ∉ L.lattice ∧
      ((s : ℂ) + L.halfPeriod₃) + Wminus ∉ L.lattice ∧
      ((s : ℂ) + L.halfPeriod₃) - Wminus ∉ L.lattice := fun s ↦
    ⟨hL.add_halfPeriod₃_notMem_lattice s, (hnot_pm_lat Wplus hWp_im s).1,
      (hnot_pm_lat Wplus hWp_im s).2, (hnot_pm_lat Wminus hWm_im s).1,
      (hnot_pm_lat Wminus hWm_im s).2⟩
  have hR_im : ∀ s : ℝ, (novikovTravProfileR L (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).im = 0 := by
    intro s
    rw [novikovTravProfileR_def, complex_eq_ofReal_of_im_eq_zero hct_im,
      complex_eq_ofReal_of_im_eq_zero (hL.weierstrassP_add_halfPeriod₃_im s),
      complex_eq_ofReal_of_im_eq_zero hPW_im]
    norm_cast
  have hQ_pos : ∀ s : ℝ, 0 < (novikovTravProfileQ L (c : ℂ) (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).re :=
    fun s ↦ by
    rw [novikovTravProfileQ_def, complex_eq_ofReal_of_im_eq_zero (hR_im s),
      complex_eq_ofReal_of_im_eq_zero hct_im]
    norm_cast
    exact div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hct_pos) hc_pos
  have hQ_im : ∀ s : ℝ, (novikovTravProfileQ L (c : ℂ) (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).im = 0 :=
    fun s ↦ by
    rw [novikovTravProfileQ_def, complex_eq_ofReal_of_im_eq_zero (hR_im s),
      complex_eq_ofReal_of_im_eq_zero hct_im]
    norm_cast
  let ζ : ℝ → ℝ := novikovTravRealCoordZ L Wplus Wminus c₀ L.halfPeriod₃
  have hζ_deriv : ∀ s : ℝ,
      HasDerivAt ζ (1 / (novikovTravProfileQ L (c : ℂ) (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).re) s :=
    fun s ↦ by
    have hd := hasDerivAt_novikovTravRealCoordZ_eq_inv_Q L (c : ℂ) (W : ℂ) Wplus Wminus c₀
      L.halfPeriod₃ (hloc s).1 hWp hWm (hloc s).2.2.1 (hloc s).2.2.2.2 (hloc s).2.1
      (hloc s).2.2.2.1 hW'' hsum hprod hWp_ne_Wm hWp' hWm'
    rwa [complex_eq_ofReal_of_im_eq_zero (hQ_im s),
      show (1 / ((novikovTravProfileQ L (c : ℂ) (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).re : ℂ)).re =
        1 / (novikovTravProfileQ L (c : ℂ) (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).re by
        norm_cast] at hd
  have hζ_sm : ∀ s : ℝ, ContDiffAt ℝ ∞ ζ s := fun s ↦
    contDiffAt_novikovTravRealCoordZ L Wplus Wminus c₀ L.halfPeriod₃
      (hloc s).1 hWp hWm (hloc s).2.2.1 (hloc s).2.2.2.2 (hloc s).2.1 (hloc s).2.2.2.1
  have hζ_strict : StrictMono ζ := strictMono_of_deriv_pos fun s ↦ by
    rw [(hζ_deriv s).deriv]; exact one_div_pos.mpr (hQ_pos s)
  let w : ℂ := 2 * (L.halfPeriod₁ * (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus) -
    (Wplus + Wminus) * L.weierstrassZeta L.halfPeriod₁)
  let T : ℝ := w.re
  have hζ_shift : ∀ s : ℝ, ζ (s + L.ω₁.re) = ζ s + T := fun s ↦ by
    have harg : ((s + L.ω₁.re : ℝ) : ℂ) + L.halfPeriod₃ = ((s : ℂ) + L.halfPeriod₃) + L.ω₁ := by
      push_cast; rw [← hL.ω₁_eq_ofReal]; ring
    have hexp : novikovTravExpTwoZ L Wplus Wminus c₀ (((s + L.ω₁.re : ℝ) : ℂ) + L.halfPeriod₃) =
        Complex.exp (2 * w) * novikovTravExpTwoZ L Wplus Wminus c₀ ((s : ℂ) + L.halfPeriod₃) := by
      rw [harg, novikovTravExpTwoZ_add_period₁, novikovTravCoordZ_period_shift]
    have hE_ne : ‖novikovTravExpTwoZ L Wplus Wminus c₀ ((s : ℂ) + L.halfPeriod₃)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (novikovTravExpTwoZ_ne_zero L c₀
        (hloc s).2.2.1 (hloc s).2.2.2.2 (hloc s).2.1 (hloc s).2.2.2.1)
    have hnorm_exp : ‖Complex.exp (2 * w)‖ = Real.exp (2 * T) := by
      rw [Complex.norm_exp]; congr 1; simp [T]
    dsimp only [ζ, novikovTravRealCoordZ]
    rw [hexp, norm_mul, hnorm_exp, Real.log_mul (Real.exp_pos (2 * T)).ne' hE_ne, Real.log_exp]
    ring
  have hT_pos : 0 < T := by
    have hlt := hζ_strict (by linarith [hL.ω₁_re_pos] : (0 : ℝ) < 0 + L.ω₁.re)
    rw [hζ_shift 0] at hlt; linarith
  have hζ_nshift : ∀ s : ℝ, ∀ n : ℕ, ζ (s + (n : ℝ) * L.ω₁.re) = ζ s + (n : ℝ) * T := by
    intro s n; induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, hζ_shift, ih]; ring
  have hζ_zshift : ∀ s : ℝ, ∀ n : ℤ, ζ (s + (n : ℝ) * L.ω₁.re) = ζ s + (n : ℝ) * T := by
    intro s n; rcases n with n | n
    · simpa using hζ_nshift s n
    · have h := hζ_nshift (s - ((n + 1 : ℕ) : ℝ) * L.ω₁.re) (n + 1)
      have heq : s - ((n + 1 : ℕ) : ℝ) * L.ω₁.re + ((n + 1 : ℕ) : ℝ) * L.ω₁.re = s := by ring
      rw [heq] at h
      have hneg : s + ((Int.negSucc n : ℤ) : ℝ) * L.ω₁.re =
          s - ((n + 1 : ℕ) : ℝ) * L.ω₁.re := by
        rw [Int.cast_negSucc]; push_cast; ring
      rw [hneg, Int.cast_negSucc]; push_cast at h ⊢; linarith
  have hζ_surj : Function.Surjective ζ := fun y ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt ((|y - ζ 0| + 1) / T)
    have hnT : |y - ζ 0| < (n : ℝ) * T := by
      have h1 := (div_lt_iff₀ hT_pos).mp hn; linarith
    have hy_mem : y ∈ Set.Icc (ζ (-(n : ℤ) * L.ω₁.re)) (ζ ((n : ℤ) * L.ω₁.re)) := by
      have hl := hζ_zshift 0 (-n : ℤ)
      have hr := hζ_zshift 0 (n : ℤ)
      simp only [zero_add, Int.cast_neg, Int.cast_natCast] at hl hr
      simp only [Int.cast_natCast]
      rw [hl, hr]; constructor <;> linarith [(abs_lt.mp hnT).1, (abs_lt.mp hnT).2]
    have hle : (-(n : ℤ) : ℝ) * L.ω₁.re ≤ ((n : ℤ) : ℝ) * L.ω₁.re := by
      push_cast; nlinarith [hL.ω₁_re_pos.le, (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    have hcont : Continuous ζ :=
      continuous_iff_continuousAt.mpr fun s ↦ (hζ_deriv s).continuousAt
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc hle hcont.continuousOn hy_mem
    exact ⟨s, hs⟩
  let e : ℝ ≃ ℝ := Equiv.ofBijective ζ ⟨hζ_strict.injective, hζ_surj⟩
  let ζ_inv : ℝ → ℝ := e.symm
  have hζ_inv_cd : ContDiff ℝ ∞ ζ_inv := by
    rw [contDiff_iff_contDiffAt]; intro z₀
    let s₀ := ζ_inv z₀
    have hz₀ : ζ s₀ = z₀ := e.apply_symm_apply z₀
    have hd_ne : 1 / (novikovTravProfileQ L (c : ℂ) (W : ℂ) ((s₀ : ℂ) + L.halfPeriod₃)).re ≠ 0 :=
      (one_div_pos.mpr (hQ_pos s₀)).ne'
    have hf' := (hζ_deriv s₀).hasFDerivAt_equiv hd_ne
    have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    let g := (hζ_sm s₀).localInverse hf' hn0
    have hg_sm : ContDiffAt ℝ ∞ g (ζ s₀) := (hζ_sm s₀).to_localInverse hf' hn0
    have hstrict := (hζ_sm s₀).hasStrictFDerivAt hf' hn0
    have hev : g =ᶠ[𝓝 (ζ s₀)] ζ_inv := by
      filter_upwards [hstrict.eventually_right_inverse] with z hz
      calc g z = ζ_inv (ζ (g z)) := (e.symm_apply_apply (g z)).symm
        _ = ζ_inv z := congrArg ζ_inv hz
    rw [← hz₀]; exact hg_sm.congr_of_eventuallyEq hev.symm
  let U : ℝ → ℝ := fun z ↦
    sgn * (novikovTravProfileR L (W : ℂ) ((ζ_inv z : ℂ) + L.halfPeriod₃)).re /
      Real.sqrt (novikovTravProfileQ L (c : ℂ) (W : ℂ) ((ζ_inv z : ℂ) + L.halfPeriod₃)).re
  have hU_cd : ContDiff ℝ ∞ U := by
    rw [contDiff_iff_contDiffAt]; intro z
    have hR_cd := (contDiffAt_novikovTravProfileR_re L (W : ℂ) L.halfPeriod₃
      (hloc (ζ_inv z)).1).comp z hζ_inv_cd.contDiffAt
    have hQ_cd := (contDiffAt_novikovTravProfileQ_re L (c : ℂ) (W : ℂ) L.halfPeriod₃
      (hloc (ζ_inv z)).1).comp z hζ_inv_cd.contDiffAt
    have hS_cd := hQ_cd.sqrt (hQ_pos (ζ_inv z)).ne'
    exact (contDiffAt_const.mul hR_cd).div hS_cd (Real.sqrt_pos.mpr (hQ_pos (ζ_inv z))).ne'
  have hU_per : Function.Periodic U T := fun z ↦ by
    have hζ_per : ζ (ζ_inv z + L.ω₁.re) = z + T := by
      rw [hζ_shift (ζ_inv z)]; exact congrArg (· + T) (e.apply_symm_apply z)
    have hinv_per : ζ_inv (z + T) = ζ_inv z + L.ω₁.re := e.symm_apply_eq.mpr hζ_per.symm
    have harg : ((ζ_inv z + L.ω₁.re : ℝ) : ℂ) + L.halfPeriod₃ =
        ((ζ_inv z : ℂ) + L.halfPeriod₃) + (⟨L.ω₁, L.ω₁_mem_lattice⟩ : L.lattice) := by
      push_cast; rw [← hL.ω₁_eq_ofReal]; ring
    have hlat := novikovTravProfiles_add_coe L (c : ℂ) (W : ℂ)
      ((ζ_inv z : ℂ) + L.halfPeriod₃) ⟨L.ω₁, L.ω₁_mem_lattice⟩
    dsimp only [U]
    rw [hinv_per, harg, hlat.1, hlat.2.1]
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      hU_cd.continuous.continuousOn
  have hU_bdd : ∀ z : ℝ, |U z| ≤ B := fun z ↦ by
    let k : ℤ := ⌊z / T⌋
    let y : ℝ := z - (k : ℝ) * T
    have hy0 : 0 ≤ y := by
      have h1 := (mul_le_mul_of_nonneg_right (Int.floor_le (z / T)) hT_pos.le).trans_eq
        (div_mul_cancel₀ z hT_pos.ne')
      dsimp only [y, k]; linarith
    have hyT : y ≤ T := by
      have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (z / T)) hT_pos
      rw [div_mul_cancel₀ z hT_pos.ne', add_mul, one_mul] at h2
      dsimp only [y, k]; linarith
    have hUy : U z = U y := (hU_per.sub_int_mul_eq k).symm
    rw [hUy]; exact hB y ⟨hy0, hyT⟩
  have hU_param : ∀ s : ℝ, U (ζ s) =
      sgn * (novikovTravProfileR L (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).re /
        Real.sqrt (novikovTravProfileQ L (c : ℂ) (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).re :=
    fun s ↦ by
      change sgn * (novikovTravProfileR L (W : ℂ) ((e.symm (e s) : ℂ) + L.halfPeriod₃)).re /
          Real.sqrt (novikovTravProfileQ L (c : ℂ) (W : ℂ)
            ((e.symm (e s) : ℂ) + L.halfPeriod₃)).re =
        sgn * (novikovTravProfileR L (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).re /
          Real.sqrt (novikovTravProfileQ L (c : ℂ) (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).re
      rw [e.symm_apply_apply s]
  obtain ⟨hQ, hR, hQR⟩ := novikovTrav_realSlice_QRRel L sgn hsgn isOpen_univ isOpen_univ
    (hU_cd.contDiffOn.of_le (by simp)) (fun _ _ ↦ trivial) (fun z _ ↦ e.apply_symm_apply z)
    hW hW'' (Complex.ofReal_ne_zero.mpr hc_pos.ne') (Complex.ofReal_im c) hc2 hct_im
    (fun s _ ↦ (hloc s).1) (fun s _ ↦ hR_im s) (fun s _ ↦ hQ_pos s) (fun s _ ↦ hζ_deriv s)
    (fun s _ ↦ hU_param s)
  have hfirst : ∀ z : ℝ, helmholtzMomentum U z ^ 2 * (U z ^ 2 - c) ^ 3 =
      -(novikovTravCtilde L (W : ℂ)).re ^ 3 := fun z ↦ by
    have hQr := hQR z trivial
    have hRr := hR z trivial
    have hlin : (U z ^ 2 - c) *
        (novikovTravProfileQ L (c : ℂ) (W : ℂ) ((ζ_inv z : ℂ) + L.halfPeriod₃)).re =
        -(novikovTravCtilde L (W : ℂ)).re := by
      dsimp only at hQr hRr; simp only [Complex.ofReal_re] at hQr; linear_combination -hRr - hQr
    calc helmholtzMomentum U z ^ 2 * (U z ^ 2 - c) ^ 3
        = (novikovTravProfileQ L (c : ℂ) (W : ℂ) ((ζ_inv z : ℂ) + L.halfPeriod₃)).re ^ 3 *
            (U z ^ 2 - c) ^ 3 := by rw [← hQ z trivial]
      _ = ((U z ^ 2 - c) *
            (novikovTravProfileQ L (c : ℂ) (W : ℂ) ((ζ_inv z : ℂ) + L.halfPeriod₃)).re) ^ 3 := by
          ring
      _ = (-(novikovTravCtilde L (W : ℂ)).re) ^ 3 := by rw [hlin]
      _ = -(novikovTravCtilde L (W : ℂ)).re ^ 3 := by ring
  have hmom := isNovikovMomentumSolOn_travellingWaveAnsatz_of_QRRel isOpen_univ
    (hU_cd.contDiffOn.of_le (by simp)) hct_pos.ne' hQ hR (by simpa using hQR)
  have hexp := isNovikovExpandedSolOn_travellingWaveAnsatz_of_QRRel isOpen_univ
    (hU_cd.contDiffOn.of_le (by simp)) hct_pos.ne' hQ hR (by simpa using hQR)
  exact ⟨U, T, B, hT_pos, rfl, hU_cd, hU_per, hU_bdd, hU_param, hfirst,
    by simpa using hmom, by simpa using hexp⟩

end Papers.arxiv_2205_14767
end
