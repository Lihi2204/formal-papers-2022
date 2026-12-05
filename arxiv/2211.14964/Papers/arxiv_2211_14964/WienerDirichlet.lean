module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriaan de Clercq, "The Daniell Integral:
   Integration without measure", arXiv:2211.14964v1, https://arxiv.org/abs/2211.14964. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2211_14964.MonotoneExtension
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball

import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Papers.arxiv_2211_14964.Appendix
import Papers.arxiv_2211_14964.Extension
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.Harnack.Basic
import TauCeti.Analysis.PDE.Harnack.Convergence

/-!
# Section 6.1: Wiener's Extension of the Two-Dimensional Dirichlet Problem

This module formalizes Section 6.1 (`Extending Dirichlet problems`) of Adriaan de Clercq,
*The Daniell Integral: Integration without measure* (`arXiv:2211.14964v1`), under standard Lean
axioms:

* The planar Laplacian `Δ u = ∂₁² u + ∂₂² u`, linearity of `Δ`, equivalence between
  `InnerProductSpace.HarmonicOnNhd` and `C²` solutions of `Δ u = 0` on open subsets of `ℝ²`
  (`laplacian_plane_eq_add_second_partials`, `harmonicOnNhd_iff_contDiffOn_and_laplacian_eq_zero`),
  and classical Dirichlet solutions (`IsClassicalDirichletSolution`).
* Bounded connected Dirichlet domains (`IsDirichletDomain`), the Strong Maximum and Minimum
  Principles (`exists_mem_frontier_isMaxOn_closure`, `sSup_image_closure_eq_sSup_image_frontier`,
  `sInf_image_closure_eq_sInf_image_frontier`, `eqOn_const_closure_of_isMaxOn_mem`), uniqueness of
  classical Dirichlet solutions (`isClassicalDirichletSolution_unique`), canonical solution
  operator (`dirichletSolution`), and the pointwise Dirichlet `I`-integral
  (`boundaryContERealSet`, `dirichletEvalIntegral`, `isExtendedVectorLattice_boundaryContERealSet`,
  `isIIntegral_dirichletEvalIntegral`).
* Wiener's generalized harmonic extension `v_f(x) = ∫_x f` (`wienerHarmonicExt`), Harnack's
  inequality for bounded subsets compactly contained in `Ω` (`harnack_inequality_sSup_le_sInf`)
  together with an unbounded-`V` counterexample (`exists_counterexample_harnack_unbounded`),
  Harnack's monotone convergence theorem (`harnack_monotone_convergence_dichotomy`), and Wiener's
  theorem that `I_x`-integrability at one `x ∈ D` propagates to all `y ∈ D` and yields a harmonic
  extension `v_f` on `D` (`wiener_dirichlet_integrable_and_harmonic`).
* Concrete instantiation on the open unit disk `Metric.ball 0 1` (`isDirichletDomain_unitDisk`,
  `dirichletSolution_unitDisk_eq_ballPoissonIntegral`) and non-vacuity for the discontinuous
  right-semicircle indicator (`unitDisk_rightSemicircleIndicator_wienerHarmonicExt`).

## Main declarations

* `Papers.arxiv_2211_14964.IsClassicalDirichletSolution`,
  `Papers.arxiv_2211_14964.IsDirichletDomain`,
  `Papers.arxiv_2211_14964.dirichletSolution`
* `Papers.arxiv_2211_14964.sSup_image_closure_eq_sSup_image_frontier`,
  `Papers.arxiv_2211_14964.sInf_image_closure_eq_sInf_image_frontier`,
  `Papers.arxiv_2211_14964.isClassicalDirichletSolution_unique`
* `Papers.arxiv_2211_14964.boundaryContERealSet`,
  `Papers.arxiv_2211_14964.dirichletEvalIntegral`,
  `Papers.arxiv_2211_14964.isIIntegral_dirichletEvalIntegral`
* `Papers.arxiv_2211_14964.wienerHarmonicExt`,
  `Papers.arxiv_2211_14964.harnack_inequality_sSup_le_sInf`,
  `Papers.arxiv_2211_14964.exists_counterexample_harnack_unbounded`,
  `Papers.arxiv_2211_14964.harnack_monotone_convergence_dichotomy`,
  `Papers.arxiv_2211_14964.wiener_dirichlet_integrable_and_harmonic`
* `Papers.arxiv_2211_14964.isDirichletDomain_unitDisk`,
  `Papers.arxiv_2211_14964.unitDisk_rightSemicircleIndicator_wienerHarmonicExt`

## Source correspondence

* `Amalgamation.tex` (`arXiv:2211.14964v1`, lines 3182–3464):
  `\label{Section:Wiener}`, `\label{prob:dirichlet}`, `\label{def:dir_integral}`,
  `\label{eqn:descend}`, `\label{thm:harnack_ineq}`, `\label{thm:harnack}`,
  `\label{eqn:dirichlet1}`, `\label{eqn:dirichlet2}`, `\label{eqn:dirichlet3}`.

## Formalization notes

* In `\label{thm:harnack_ineq}` (citing Evans, *Partial Differential Equations*, Ch. 2,
  Theorem 11, where `V ⊂⊂ Ω` has compact closure), boundedness of `V` is omitted: in `ℝ²`, an
  unbounded open strip `V = (1, 2) × ℝ` has `closure V = [1, 2] × ℝ ⊆ (0, ∞) × ℝ = Ω`, yet the
  positive harmonic dipole `u(x₁, x₂) = x₁ / (x₁² + x₂²)` satisfies `sInf (u '' V) = 0` and
  `sSup (u '' V) > 0` (`exists_counterexample_harnack_unbounded`). Adding
  `Bornology.IsBounded V` restores `closure V` compactness and the inequality
  (`harnack_inequality_sSup_le_sInf`); see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_14964

open Filter Function InnerProductSpace Laplacian Metric Set
open scoped Topology RealInnerProductSpace

/-! ### Planar Laplacian, harmonicity, and classical Dirichlet solutions -/

/-- Equivalence on open sets in `ℝ²` between `InnerProductSpace.HarmonicOnNhd u D` and `u` being
`C²` on `D` with vanishing Laplacian `Δ u = 0` on `D`. -/
theorem harmonicOnNhd_iff_contDiffOn_and_laplacian_eq_zero
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsOpen D)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    HarmonicOnNhd u D ↔ ContDiffOn ℝ 2 u D ∧ ∀ x ∈ D, Δ u x = 0 := by
  refine ⟨fun hu ↦ ⟨hu.contDiffOn, fun x hx ↦ (hu x hx).2.self_of_nhds⟩, ?_⟩
  rintro ⟨hcd, hlap⟩ x hx
  exact ⟨hcd.contDiffAt (hD.mem_nhds hx), eventually_of_mem (hD.mem_nhds hx) hlap⟩

/-- Coordinate expression `Δ u x = ∂₁² u(x) + ∂₂² u(x)` for `C²` functions on `ℝ²` in terms of
second directional derivatives along the standard orthonormal basis vectors. -/
theorem laplacian_plane_eq_add_second_partials {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    Δ u x =
      deriv (deriv fun t : ℝ ↦ u (x + t • EuclideanSpace.single 0 1)) 0 +
        deriv (deriv fun t : ℝ ↦ u (x + t • EuclideanSpace.single 1 1)) 0 := by
  have hpart : ∀ v : EuclideanSpace ℝ (Fin 2),
      deriv (deriv fun t : ℝ ↦ u (x + t • v)) 0 =
        fderiv ℝ (fun y ↦ fderiv ℝ u y v) x v := by
    intro v
    have hud : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ u (x + s • v) := by
      have hcont : Continuous fun s : ℝ ↦ x + s • v :=
        continuous_const.add (continuous_id.smul continuous_const)
      have htend0 : Tendsto (fun s : ℝ ↦ x + s • v) (𝓝 0) (𝓝 x) := by
        simpa using hcont.tendsto 0
      have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y := hu.eventually (by simp)
      exact htend0.eventually (hev.mono fun _ hy ↦ hy.differentiableAt (by norm_num))
    have h1 : deriv (fun t : ℝ ↦ u (x + t • v)) =ᶠ[𝓝 0]
        fun t : ℝ ↦ fderiv ℝ u (x + t • v) v := by
      filter_upwards [hud] with s hs
      have hγ : HasDerivAt (fun t : ℝ ↦ x + t • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add x
      exact (hs.hasFDerivAt.comp_hasDerivAt s hγ).deriv
    rw [h1.deriv_eq]
    have hf' : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hfv : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y v) x :=
      hf'.clm_apply (differentiableAt_const v)
    have hγ0 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hfv0 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y v) (x + (0 : ℝ) • v) := by simpa using hfv
    simpa [Function.comp_def] using (hfv0.hasFDerivAt.comp_hasDerivAt 0 hγ0).deriv
  have hf' : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hf',
    Fin.sum_univ_two, hpart, hpart]
  simp [EuclideanSpace.basisFun_apply]

/-- Linearity of the Laplacian `Δ (α • u₁ + β • u₂) x = α * Δ u₁ x + β * Δ u₂ x` at `C²` points. -/
theorem laplacian_linComb (α β : ℝ) {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu₁ : ContDiffAt ℝ 2 u₁ x) (hu₂ : ContDiffAt ℝ 2 u₂ x) :
    Δ (α • u₁ + β • u₂) x = α * Δ u₁ x + β * Δ u₂ x := by
  have h1 : ContDiffAt ℝ 2 (α • u₁) x := hu₁.const_smul α
  have h2 : ContDiffAt ℝ 2 (β • u₂) x := hu₂.const_smul β
  rw [h1.laplacian_add h2, laplacian_smul α hu₁, laplacian_smul β hu₂, smul_eq_mul, smul_eq_mul]

/-- Classical solution predicate for the two-dimensional Dirichlet problem on `D ⊆ ℝ²` with
continuous boundary data `g ∈ C(frontier D, ℝ)`: `u ∈ C²(D) ∩ C(closure D)` with `Δ u = 0` on `D`
and `u = g` on `frontier D`. -/
def IsClassicalDirichletSolution (D : Set (EuclideanSpace ℝ (Fin 2)))
    (g : C(frontier D, ℝ)) (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u D ∧ ContinuousOn u (closure D) ∧
    (∀ x ∈ D, Δ u x = 0) ∧ ∀ z : frontier D, u z.1 = g z

theorem isClassicalDirichletSolution_def (D : Set (EuclideanSpace ℝ (Fin 2)))
    (g : C(frontier D, ℝ)) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsClassicalDirichletSolution D g u =
      (ContDiffOn ℝ 2 u D ∧ ContinuousOn u (closure D) ∧
        (∀ x ∈ D, Δ u x = 0) ∧ ∀ z : frontier D, u z.1 = g z) := by rfl

@[simp, grind =] theorem isClassicalDirichletSolution_iff
    {D : Set (EuclideanSpace ℝ (Fin 2))} {g : C(frontier D, ℝ)}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsClassicalDirichletSolution D g u ↔
      ContDiffOn ℝ 2 u D ∧ ContinuousOn u (closure D) ∧
        (∀ x ∈ D, Δ u x = 0) ∧ ∀ z : frontier D, u z.1 = g z := by rfl

theorem IsClassicalDirichletSolution.harmonicOnNhd
    {D : Set (EuclideanSpace ℝ (Fin 2))} {g : C(frontier D, ℝ)}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hD : IsOpen D)
    (hu : IsClassicalDirichletSolution D g u) :
    HarmonicOnNhd u D :=
  (harmonicOnNhd_iff_contDiffOn_and_laplacian_eq_zero hD u).mpr ⟨hu.1, hu.2.2.1⟩

theorem IsClassicalDirichletSolution.linComb
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsOpen D) (α β : ℝ)
    {g₁ g₂ : C(frontier D, ℝ)} {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu₁ : IsClassicalDirichletSolution D g₁ u₁)
    (hu₂ : IsClassicalDirichletSolution D g₂ u₂) :
    IsClassicalDirichletSolution D (α • g₁ + β • g₂) (α • u₁ + β • u₂) := by
  refine ⟨(hu₁.1.const_smul α).add (hu₂.1.const_smul β),
    (hu₁.2.1.const_smul α).add (hu₂.2.1.const_smul β), fun x hx ↦ ?_, fun z ↦ ?_⟩
  · rw [laplacian_linComb α β (hu₁.1.contDiffAt (hD.mem_nhds hx))
      (hu₂.1.contDiffAt (hD.mem_nhds hx)), hu₁.2.2.1 x hx, hu₂.2.2.1 x hx, mul_zero, mul_zero,
      add_zero]
  · simp [hu₁.2.2.2 z, hu₂.2.2.2 z]

theorem IsClassicalDirichletSolution.sub
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsOpen D)
    {g₁ g₂ : C(frontier D, ℝ)} {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu₁ : IsClassicalDirichletSolution D g₁ u₁)
    (hu₂ : IsClassicalDirichletSolution D g₂ u₂) :
    IsClassicalDirichletSolution D (g₁ - g₂) (u₁ - u₂) := by
  simpa [sub_eq_add_neg] using hu₁.linComb hD 1 (-1) hu₂

/-! ### Strong Maximum Principle, uniqueness, and Dirichlet `I`-integral -/

private theorem nonempty_frontier_of_isOpen_isConnected_isBounded
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hopen : IsOpen D) (hconn : IsConnected D)
    (hbdd : Bornology.IsBounded D) : (frontier D).Nonempty := by
  by_contra hfr
  rw [not_nonempty_iff_eq_empty] at hfr
  have hcl : IsClosed D := isClosed_of_closure_subset fun x hx ↦ by
    by_contra hxD
    have hxi : x ∉ interior D := fun hi ↦ hxD (interior_subset hi)
    have hxf : x ∈ frontier D := ⟨hx, hxi⟩
    rw [hfr] at hxf
    exact hxf
  rcases isClopen_iff.mp ⟨hcl, hopen⟩ with rfl | huniv
  · exact hconn.nonempty.ne_empty rfl
  · obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    let p : EuclideanSpace ℝ (Fin 2) := (max R 0 + 1) • EuclideanSpace.single 0 1
    have hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := hR (huniv ▸ mem_univ p)
    rw [mem_closedBall, dist_zero_right] at hp
    have hpnorm : ‖p‖ = max R 0 + 1 := by
      simp [p, norm_smul, abs_of_pos (by positivity : (0 : ℝ) < max R 0 + 1)]
    linarith [le_max_left R 0]

/-- Strong Maximum Principle (constancy form): if `D ⊆ ℝ²` is a connected open set, `u` is
continuous on `closure D` and `C²` with `Δ u = 0` on `D`, and `u` attains its maximum over `D` at
an interior point `a ∈ D`, then `u` is constant on `closure D`. -/
theorem eqOn_const_closure_of_isMaxOn_mem {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hopen : IsOpen D) (hconn : IsConnected D) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcd : ContDiffOn ℝ 2 u D) (hcont : ContinuousOn u (closure D))
    (hlap : ∀ x ∈ D, Δ u x = 0) {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ D)
    (hmax : IsMaxOn u D a) :
    EqOn u (const _ (u a)) (closure D) :=
  (TauCeti.eqOn_const_of_laplacian_nonneg_of_isMaxOn hopen ha hconn.isPreconnected
    (fun _ hx ↦ hcd.contDiffAt (hopen.mem_nhds hx))
    (fun x hx ↦ (hlap x hx).ge) hmax).of_subset_closure hcont continuousOn_const
    subset_closure Subset.rfl

/-- Strong Minimum Principle (constancy form): if `D ⊆ ℝ²` is a connected open set, `u` is
continuous on `closure D` and `C²` with `Δ u = 0` on `D`, and `u` attains its minimum over `D` at
an interior point `a ∈ D`, then `u` is constant on `closure D`. -/
theorem eqOn_const_closure_of_isMinOn_mem {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hopen : IsOpen D) (hconn : IsConnected D) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcd : ContDiffOn ℝ 2 u D) (hcont : ContinuousOn u (closure D))
    (hlap : ∀ x ∈ D, Δ u x = 0) {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ D)
    (hmin : IsMinOn u D a) :
    EqOn u (const _ (u a)) (closure D) :=
  (TauCeti.eqOn_const_of_laplacian_nonpos_of_isMinOn hopen ha hconn.isPreconnected
    (fun _ hx ↦ hcd.contDiffAt (hopen.mem_nhds hx))
    (fun x hx ↦ (hlap x hx).le) hmin).of_subset_closure hcont continuousOn_const
    subset_closure Subset.rfl

/-- Boundary attainment of the maximum on a bounded connected open planar domain `D`: any
`u ∈ C²(D) ∩ C(closure D)` with `Δ u = 0` on `D` attains its maximum over `closure D` at a
boundary point `z ∈ frontier D`. -/
theorem exists_mem_frontier_isMaxOn_closure {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hopen : IsOpen D) (hconn : IsConnected D) (hbdd : Bornology.IsBounded D)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hcd : ContDiffOn ℝ 2 u D)
    (hcont : ContinuousOn u (closure D)) (hlap : ∀ x ∈ D, Δ u x = 0) :
    ∃ z ∈ frontier D, IsMaxOn u (closure D) z := by
  obtain ⟨a, ha_cl, hamax⟩ :=
    hbdd.isCompact_closure.exists_isMaxOn hconn.nonempty.closure hcont
  by_cases haD : a ∈ D
  · obtain ⟨z, hz⟩ := nonempty_frontier_of_isOpen_isConnected_isBounded hopen hconn hbdd
    have hconst := eqOn_const_closure_of_isMaxOn_mem hopen hconn hcd hcont hlap haD
      (hamax.of_subset subset_closure)
    have hza : u z = u a := hconst (frontier_subset_closure hz)
    exact ⟨z, hz, fun x hx ↦ (hamax hx).trans_eq hza.symm⟩
  · exact ⟨a, ⟨ha_cl, by rwa [hopen.interior_eq]⟩, hamax⟩

/-- Boundary attainment of the minimum on a bounded connected open planar domain `D`: any
`u ∈ C²(D) ∩ C(closure D)` with `Δ u = 0` on `D` attains its minimum over `closure D` at a
boundary point `z ∈ frontier D`. -/
theorem exists_mem_frontier_isMinOn_closure {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hopen : IsOpen D) (hconn : IsConnected D) (hbdd : Bornology.IsBounded D)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hcd : ContDiffOn ℝ 2 u D)
    (hcont : ContinuousOn u (closure D)) (hlap : ∀ x ∈ D, Δ u x = 0) :
    ∃ z ∈ frontier D, IsMinOn u (closure D) z := by
  obtain ⟨z, hz, hzmax⟩ := exists_mem_frontier_isMaxOn_closure (u := -u) hopen hconn hbdd
    hcd.neg hcont.neg fun x hx ↦ by rw [laplacian_neg, Pi.neg_apply, hlap x hx, neg_zero]
  exact ⟨z, hz, fun x hx ↦ neg_le_neg_iff.mp (hzmax hx)⟩

/-- Strong Maximum Principle on `closure D`: for a bounded connected open domain `D ⊆ ℝ²` and
`u ∈ C²(D) ∩ C(closure D)` with `Δ u = 0` on `D`, `max_{closure D} u = max_{frontier D} u`. -/
theorem sSup_image_closure_eq_sSup_image_frontier {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hopen : IsOpen D) (hconn : IsConnected D) (hbdd : Bornology.IsBounded D)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hcd : ContDiffOn ℝ 2 u D)
    (hcont : ContinuousOn u (closure D)) (hlap : ∀ x ∈ D, Δ u x = 0) :
    sSup (u '' closure D) = sSup (u '' frontier D) := by
  obtain ⟨z, hz, hzmax⟩ := exists_mem_frontier_isMaxOn_closure hopen hconn hbdd hcd hcont hlap
  have hK_cl : IsCompact (u '' closure D) := hbdd.isCompact_closure.image_of_continuousOn hcont
  have hK_fr : IsCompact (u '' frontier D) :=
    (hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure).image_of_continuousOn (hcont.mono frontier_subset_closure)
  refine le_antisymm ?_ (csSup_le_csSup hK_cl.bddAbove ⟨u z, mem_image_of_mem u hz⟩
    (image_mono frontier_subset_closure))
  refine csSup_le (hconn.nonempty.closure.image u) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (hzmax hx).trans (le_csSup hK_fr.bddAbove (mem_image_of_mem u hz))

/-- Strong Minimum Principle on `closure D`: for a bounded connected open domain `D ⊆ ℝ²` and
`u ∈ C²(D) ∩ C(closure D)` with `Δ u = 0` on `D`, `min_{closure D} u = min_{frontier D} u`. -/
theorem sInf_image_closure_eq_sInf_image_frontier {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hopen : IsOpen D) (hconn : IsConnected D) (hbdd : Bornology.IsBounded D)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hcd : ContDiffOn ℝ 2 u D)
    (hcont : ContinuousOn u (closure D)) (hlap : ∀ x ∈ D, Δ u x = 0) :
    sInf (u '' closure D) = sInf (u '' frontier D) := by
  obtain ⟨z, hz, hzmin⟩ := exists_mem_frontier_isMinOn_closure hopen hconn hbdd hcd hcont hlap
  have hK_cl : IsCompact (u '' closure D) := hbdd.isCompact_closure.image_of_continuousOn hcont
  have hK_fr : IsCompact (u '' frontier D) :=
    (hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure).image_of_continuousOn (hcont.mono frontier_subset_closure)
  refine le_antisymm (csInf_le_csInf hK_cl.bddBelow ⟨u z, mem_image_of_mem u hz⟩
    (image_mono frontier_subset_closure)) ?_
  refine le_csInf (hconn.nonempty.closure.image u) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (csInf_le hK_fr.bddBelow (mem_image_of_mem u hz)).trans (hzmin hx)

/-- Uniqueness of solutions to the classical Dirichlet problem on any bounded connected open planar
domain `D`: any two solutions with the same boundary data `g` agree on `closure D`. -/
theorem isClassicalDirichletSolution_unique {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hopen : IsOpen D) (hconn : IsConnected D) (hbdd : Bornology.IsBounded D)
    {g : C(frontier D, ℝ)} {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu₁ : IsClassicalDirichletSolution D g u₁)
    (hu₂ : IsClassicalDirichletSolution D g u₂) :
    EqOn u₁ u₂ (closure D) := by
  have hv : IsClassicalDirichletSolution D 0 (u₁ - u₂) := by
    simpa using hu₁.sub hopen hu₂
  obtain ⟨zmax, hzmax, hmax⟩ := exists_mem_frontier_isMaxOn_closure hopen hconn hbdd
    hv.1 hv.2.1 hv.2.2.1
  obtain ⟨zmin, hzmin, hmin⟩ := exists_mem_frontier_isMinOn_closure hopen hconn hbdd
    hv.1 hv.2.1 hv.2.2.1
  intro x hx
  have hle : (u₁ - u₂) x ≤ 0 := (hmax hx).trans_eq (hv.2.2.2 ⟨zmax, hzmax⟩)
  have hge : 0 ≤ (u₁ - u₂) x := (hv.2.2.2 ⟨zmin, hzmin⟩).symm.trans_le (hmin hx)
  simp only [Pi.sub_apply] at hle hge
  linarith

/-- A bounded domain (connected, bounded, open set) `D ⊆ ℝ²` on which the classical Dirichlet
problem admits a solution `u_g ∈ C²(D) ∩ C(closure D)` for every continuous boundary function
`g ∈ C(frontier D, ℝ)`. -/
structure IsDirichletDomain (D : Set (EuclideanSpace ℝ (Fin 2))) : Prop where
  /-- Openness of the domain `D`. -/
  isOpen : IsOpen D
  /-- Connectedness (including nonemptiness) of the domain `D`. -/
  isConnected : IsConnected D
  /-- Boundedness of the domain `D`. -/
  isBounded : Bornology.IsBounded D
  /-- Solvability of the classical Dirichlet problem for every continuous boundary datum `g`. -/
  exists_solution : ∀ g : C(frontier D, ℝ), ∃ u, IsClassicalDirichletSolution D g u

theorem IsDirichletDomain.isCompact_closure {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsDirichletDomain D) : IsCompact (closure D) :=
  hD.isBounded.isCompact_closure

theorem IsDirichletDomain.isCompact_frontier {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsDirichletDomain D) : IsCompact (frontier D) :=
  hD.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

theorem IsDirichletDomain.nonempty_frontier {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsDirichletDomain D) : (frontier D).Nonempty :=
  nonempty_frontier_of_isOpen_isConnected_isBounded hD.isOpen hD.isConnected hD.isBounded

/-- The canonical classical solution `u_g : ℝ² → ℝ` for a Dirichlet domain `D` and continuous
boundary data `g ∈ C(frontier D, ℝ)`, normalized to `0` outside `closure D`. -/
def dirichletSolution {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsDirichletDomain D)
    (g : C(frontier D, ℝ)) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (closure D).indicator (hD.exists_solution g).choose x

theorem dirichletSolution_def {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsDirichletDomain D)
    (g : C(frontier D, ℝ)) :
    dirichletSolution hD g = (closure D).indicator (hD.exists_solution g).choose := by rfl

@[simp] theorem dirichletSolution_of_notMem_closure {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsDirichletDomain D) (g : C(frontier D, ℝ)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ closure D) : dirichletSolution hD g x = 0 := by
  rw [dirichletSolution, indicator_of_notMem hx]

/-- `dirichletSolution hD g` solves the classical Dirichlet problem for `g` on `D`. -/
theorem isClassicalDirichletSolution_dirichletSolution {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsDirichletDomain D) (g : C(frontier D, ℝ)) :
    IsClassicalDirichletSolution D g (dirichletSolution hD g) := by
  have hu := (hD.exists_solution g).choose_spec
  have heq_cl : EqOn (dirichletSolution hD g) (hD.exists_solution g).choose (closure D) :=
    fun x hx ↦ by rw [dirichletSolution, indicator_of_mem hx]
  have heq_D : EqOn (dirichletSolution hD g) (hD.exists_solution g).choose D :=
    heq_cl.mono subset_closure
  refine ⟨hu.1.congr heq_D, hu.2.1.congr heq_cl, fun x hx ↦ ?_, fun z ↦ ?_⟩
  · have hev : dirichletSolution hD g =ᶠ[𝓝 x] (hD.exists_solution g).choose :=
      eventually_of_mem (hD.isOpen.mem_nhds hx) heq_D
    exact ((laplacian_congr_nhds hev).self_of_nhds).trans (hu.2.2.1 x hx)
  · exact (heq_cl (frontier_subset_closure z.2)).trans (hu.2.2.2 z)

/-- Every classical Dirichlet solution `u` for `g` on `D` agrees with `dirichletSolution hD g` on
`closure D`. -/
theorem eqOn_dirichletSolution_of_isClassicalDirichletSolution
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsDirichletDomain D)
    {g : C(frontier D, ℝ)} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsClassicalDirichletSolution D g u) :
    EqOn u (dirichletSolution hD g) (closure D) :=
  isClassicalDirichletSolution_unique hD.isOpen hD.isConnected hD.isBounded hu
    (isClassicalDirichletSolution_dirichletSolution hD g)

@[simp] theorem dirichletSolution_apply_frontier {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsDirichletDomain D) (g : C(frontier D, ℝ)) (z : frontier D) :
    dirichletSolution hD g z.1 = g z :=
  (isClassicalDirichletSolution_dirichletSolution hD g).2.2.2 z

/-- Linearity of `dirichletSolution` in the boundary datum `g ∈ C(frontier D, ℝ)`. -/
theorem dirichletSolution_linComb {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsDirichletDomain D) (α β : ℝ) (g₁ g₂ : C(frontier D, ℝ)) :
    dirichletSolution hD (α • g₁ + β • g₂) =
      α • dirichletSolution hD g₁ + β • dirichletSolution hD g₂ := by
  ext x
  by_cases hx : x ∈ closure D
  · exact (eqOn_dirichletSolution_of_isClassicalDirichletSolution hD
      ((isClassicalDirichletSolution_dirichletSolution hD g₁).linComb hD.isOpen α β
        (isClassicalDirichletSolution_dirichletSolution hD g₂)) hx).symm
  · simp [dirichletSolution_of_notMem_closure hD _ hx]

/-- Maximum principle for `dirichletSolution`: `u_g(x) ≤ sSup (range g)` on `closure D`. -/
theorem dirichletSolution_le_sSup_range {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsDirichletDomain D) (g : C(frontier D, ℝ)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure D) :
    dirichletSolution hD g x ≤ sSup (range g) := by
  have hu := isClassicalDirichletSolution_dirichletSolution hD g
  obtain ⟨z, hz, hzmax⟩ := exists_mem_frontier_isMaxOn_closure hD.isOpen hD.isConnected
    hD.isBounded hu.1 hu.2.1 hu.2.2.1
  have hK : IsCompact (range g) := by
    have : CompactSpace (frontier D) := isCompact_iff_compactSpace.mp hD.isCompact_frontier
    exact isCompact_range g.continuous
  exact (hzmax hx).trans ((hu.2.2.2 ⟨z, hz⟩).trans_le (le_csSup hK.bddAbove ⟨⟨z, hz⟩, rfl⟩))

/-- Nonnegativity of `dirichletSolution` on `closure D` for nonnegative boundary data `0 ≤ g`. -/
theorem dirichletSolution_nonneg {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsDirichletDomain D) {g : C(frontier D, ℝ)} (hg : 0 ≤ (g : frontier D → ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure D) :
    0 ≤ dirichletSolution hD g x := by
  have hu := isClassicalDirichletSolution_dirichletSolution hD g
  obtain ⟨z, hz, hzmin⟩ := exists_mem_frontier_isMinOn_closure hD.isOpen hD.isConnected
    hD.isBounded hu.1 hu.2.1 hu.2.2.1
  exact (hg ⟨z, hz⟩).trans ((hu.2.2.2 ⟨z, hz⟩).symm.trans_le (hzmin hx))

/-- The extended vector lattice `T₀` of continuous real-valued functions on `frontier D`, embedded
into `frontier D → EReal` via `realToERealFn`. -/
def boundaryContERealSet (D : Set (EuclideanSpace ℝ (Fin 2))) : Set (frontier D → EReal) :=
  realToERealFn '' range (fun g : C(frontier D, ℝ) ↦ (g : frontier D → ℝ))

theorem boundaryContERealSet_def (D : Set (EuclideanSpace ℝ (Fin 2))) :
    boundaryContERealSet D =
      realToERealFn '' range (fun g : C(frontier D, ℝ) ↦ (g : frontier D → ℝ)) := by rfl

@[simp, grind =] theorem mem_boundaryContERealSet_iff
    {D : Set (EuclideanSpace ℝ (Fin 2))} {φ : frontier D → EReal} :
    φ ∈ boundaryContERealSet D ↔
      ∃ g : C(frontier D, ℝ), realToERealFn (g : frontier D → ℝ) = φ := by
  simp [boundaryContERealSet]

theorem mem_boundaryContERealSet_coe {D : Set (EuclideanSpace ℝ (Fin 2))}
    (g : C(frontier D, ℝ)) :
    realToERealFn (g : frontier D → ℝ) ∈ boundaryContERealSet D :=
  mem_boundaryContERealSet_iff.mpr ⟨g, rfl⟩

/-- `boundaryContERealSet D` is an extended vector lattice in `frontier D → EReal`. -/
theorem isExtendedVectorLattice_boundaryContERealSet
    (D : Set (EuclideanSpace ℝ (Fin 2))) :
    IsExtendedVectorLattice (boundaryContERealSet D) := by
  refine isExtendedVectorLattice_image_realToERealFn ⟨0, rfl⟩ ?_ ?_ ?_ ?_
  · rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩; exact ⟨g₁ + g₂, rfl⟩
  · rintro c _ ⟨g, rfl⟩; exact ⟨c • g, rfl⟩
  · rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩; exact ⟨g₁ ⊔ g₂, rfl⟩
  · rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩; exact ⟨g₁ ⊓ g₂, rfl⟩

/-- Continuous boundary map in `C(frontier D, ℝ)` underlying an element of
`boundaryContERealSet D`. -/
def boundaryContOfMem {D : Set (EuclideanSpace ℝ (Fin 2))}
    (φ : boundaryContERealSet D) : C(frontier D, ℝ) where
  toFun z := (φ.1 z).toReal
  continuous_toFun := by
    obtain ⟨g, hg⟩ := mem_boundaryContERealSet_iff.mp φ.2
    have hfun : (fun z : frontier D ↦ (φ.1 z).toReal) = g := by ext z; simp [← hg]
    exact hfun ▸ g.continuous

theorem boundaryContOfMem_def {D : Set (EuclideanSpace ℝ (Fin 2))}
    (φ : boundaryContERealSet D) :
    (boundaryContOfMem φ : frontier D → ℝ) = fun z ↦ (φ.1 z).toReal := by rfl

@[simp, grind =] theorem boundaryContOfMem_apply {D : Set (EuclideanSpace ℝ (Fin 2))}
    (φ : boundaryContERealSet D) (z : frontier D) :
    boundaryContOfMem φ z = (φ.1 z).toReal := by rfl

@[simp] theorem realToERealFn_boundaryContOfMem {D : Set (EuclideanSpace ℝ (Fin 2))}
    (φ : boundaryContERealSet D) :
    realToERealFn (boundaryContOfMem φ : frontier D → ℝ) = φ.1 := by
  obtain ⟨g, hg⟩ := mem_boundaryContERealSet_iff.mp φ.2
  ext z; simp [← hg]

@[simp] theorem boundaryContOfMem_coe {D : Set (EuclideanSpace ℝ (Fin 2))}
    (g : C(frontier D, ℝ)) (h : realToERealFn (g : frontier D → ℝ) ∈ boundaryContERealSet D) :
    boundaryContOfMem ⟨realToERealFn (g : frontier D → ℝ), h⟩ = g := by
  ext z; simp

/-- Pointwise Dirichlet evaluation functional `I_x : boundaryContERealSet D → ℝ` sending a
continuous boundary function `g` to `u_g(x)`. -/
def dirichletEvalIntegral {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsDirichletDomain D)
    (x : EuclideanSpace ℝ (Fin 2)) (φ : boundaryContERealSet D) : ℝ :=
  dirichletSolution hD (boundaryContOfMem φ) x

theorem dirichletEvalIntegral_def {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsDirichletDomain D) (x : EuclideanSpace ℝ (Fin 2)) :
    dirichletEvalIntegral hD x = fun φ ↦ dirichletSolution hD (boundaryContOfMem φ) x := by rfl

@[simp, grind =] theorem dirichletEvalIntegral_apply {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsDirichletDomain D) (x : EuclideanSpace ℝ (Fin 2)) (φ : boundaryContERealSet D) :
    dirichletEvalIntegral hD x φ = dirichletSolution hD (boundaryContOfMem φ) x := by rfl

theorem dirichletEvalIntegral_coe {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsDirichletDomain D) (x : EuclideanSpace ℝ (Fin 2)) (g : C(frontier D, ℝ))
    (h : realToERealFn (g : frontier D → ℝ) ∈ boundaryContERealSet D) :
    dirichletEvalIntegral hD x ⟨realToERealFn (g : frontier D → ℝ), h⟩ =
      dirichletSolution hD g x := by
  simp

/-- For every `x ∈ D`, the Dirichlet evaluation functional `I_x = dirichletEvalIntegral hD x` is an
`I`-integral on `boundaryContERealSet D`. -/
theorem isIIntegral_dirichletEvalIntegral {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsDirichletDomain D) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ D) :
    IsIIntegral (boundaryContERealSet D) (dirichletEvalIntegral hD x) where
  map_linComb α β φ₁ φ₂ h := by
    let g₁ := boundaryContOfMem φ₁
    let g₂ := boundaryContOfMem φ₂
    have hcomb : fnAdd (fnSMul α φ₁.1) (fnSMul β φ₂.1) =
        realToERealFn ((α • g₁ + β • g₂ : C(frontier D, ℝ)) : frontier D → ℝ) := by
      have h1 : φ₁.1 = realToERealFn (g₁ : frontier D → ℝ) :=
        (realToERealFn_boundaryContOfMem φ₁).symm
      have h2 : φ₂.1 = realToERealFn (g₂ : frontier D → ℝ) :=
        (realToERealFn_boundaryContOfMem φ₂).symm
      rw [h1, h2, realToERealFn_smul, realToERealFn_smul, realToERealFn_add]
      rfl
    have hsub : (⟨fnAdd (fnSMul α φ₁.1) (fnSMul β φ₂.1), h⟩ : boundaryContERealSet D) =
        ⟨realToERealFn ((α • g₁ + β • g₂ : C(frontier D, ℝ)) : frontier D → ℝ),
          mem_boundaryContERealSet_coe (α • g₁ + β • g₂)⟩ := Subtype.ext hcomb
    rw [hsub, dirichletEvalIntegral_coe, dirichletSolution_linComb]
    simp [g₁, g₂]
  tendsto_zero_of_dec u hu := by
    have : CompactSpace (frontier D) := isCompact_iff_compactSpace.mp hD.isCompact_frontier
    have : Nonempty (frontier D) := hD.nonempty_frontier.to_subtype
    let g : ℕ → C(frontier D, ℝ) := fun n ↦ boundaryContOfMem (u n)
    have hgu : ∀ n, realToERealFn (g n : frontier D → ℝ) = (u n).1 :=
      fun n ↦ realToERealFn_boundaryContOfMem (u n)
    have hg_anti : Antitone fun n z ↦ g n z := fun m n hmn z ↦
      EReal.coe_le_coe_iff.mp (by simpa [← hgu m, ← hgu n] using hu.1 hmn z)
    have hg_nonneg : ∀ n, 0 ≤ (g n : frontier D → ℝ) := fun n z ↦
      EReal.coe_le_coe_iff.mp (by simpa [← hgu n] using hu.limit_le n z)
    have hg_pt : ∀ z : frontier D, Tendsto (fun n ↦ g n z) atTop (𝓝 0) := fun z ↦
      EReal.tendsto_coe.mp (by simpa [← hgu _] using hu.2 z)
    have hunif : TendstoUniformly (fun n z ↦ g n z) 0 atTop :=
      dini_theorem (fun n ↦ (g n).continuous) (.inr hg_anti) continuous_const hg_pt
    have h0_le : ∀ n, 0 ≤ dirichletEvalIntegral hD x (u n) := fun n ↦
      dirichletSolution_nonneg hD (hg_nonneg n) (subset_closure hx)
    have hle_sup : ∀ n, dirichletEvalIntegral hD x (u n) ≤ sSup (range (g n)) := fun n ↦
      dirichletSolution_le_sSup_range hD (g n) (subset_closure hx)
    have hsup_tendsto : Tendsto (fun n ↦ sSup (range (g n))) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      filter_upwards [Metric.tendstoUniformly_iff.mp hunif (ε / 2) (half_pos hε)] with n hn
      have hsup_nonneg : 0 ≤ sSup (range (g n)) := by
        obtain ⟨z₀⟩ := ‹Nonempty (frontier D)›
        exact (hg_nonneg n z₀).trans
          (le_csSup (isCompact_range (g n).continuous).bddAbove ⟨z₀, rfl⟩)
      have hsup_le : sSup (range (g n)) ≤ ε / 2 := by
        refine csSup_le (range_nonempty (g n)) ?_
        rintro _ ⟨z, rfl⟩
        have hz := hn z
        rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hg_nonneg n z)] at hz
        exact hz.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsup_tendsto h0_le hle_sup
  nonneg φ hφ :=
    dirichletSolution_nonneg hD (fun z ↦ EReal.toReal_nonneg (hφ z)) (subset_closure hx)

/-- Wiener's generalized Dirichlet extension `v_f : ℝ² → ℝ`, assigning to `x ∈ D` the Daniell
integral `∫_x f` whenever `f ∈ integrableClass (dirichletEvalIntegral hD x)`, and `0` otherwise. -/
def wienerHarmonicExt {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsDirichletDomain D)
    (f : frontier D → EReal) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  {y ∈ D | f ∈ integrableClass (dirichletEvalIntegral hD y)}.indicator
    (fun y ↦ (upperIntegral (dirichletEvalIntegral hD y) f).toReal) x

theorem wienerHarmonicExt_def {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsDirichletDomain D)
    (f : frontier D → EReal) :
    wienerHarmonicExt hD f =
      {y ∈ D | f ∈ integrableClass (dirichletEvalIntegral hD y)}.indicator
        (fun y ↦ (upperIntegral (dirichletEvalIntegral hD y) f).toReal) := by rfl

@[simp, grind =] theorem wienerHarmonicExt_apply_of_mem {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsDirichletDomain D) {f : frontier D → EReal} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ D) (hf : f ∈ integrableClass (dirichletEvalIntegral hD x)) :
    wienerHarmonicExt hD f x = daniellIntegral (dirichletEvalIntegral hD x) ⟨f, hf⟩ := by
  have hmem : x ∈ {y ∈ D | f ∈ integrableClass (dirichletEvalIntegral hD y)} := ⟨hx, hf⟩
  rw [wienerHarmonicExt, indicator_of_mem hmem, daniellIntegral_def]

@[simp] theorem wienerHarmonicExt_apply_of_notMem {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsDirichletDomain D) (f : frontier D → EReal) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ D) : wienerHarmonicExt hD f x = 0 := by
  have hnot : x ∉ {y ∈ D | f ∈ integrableClass (dirichletEvalIntegral hD y)} := fun h ↦ hx h.1
  rw [wienerHarmonicExt, indicator_of_notMem hnot]

/-! ### Harnack's inequality, unbounded-`V` counterexample, and Harnack's convergence theorem -/

/-- Harnack's inequality on planar domains: if `Ω ⊆ ℝ²` is a connected open set and `V` is a
nonempty bounded subset with `closure V ⊆ Ω`, then there exists `C > 0` depending only on `Ω` and
`V` such that every nonnegative harmonic function `u` on `Ω` has bounded image on `V` and satisfies
`sSup (u '' V) ≤ C * sInf (u '' V)`. -/
theorem harnack_inequality_sSup_le_sInf {Ω V : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hV_ne : V.Nonempty) (hV_bdd : Bornology.IsBounded V) (hV_sub : closure V ⊆ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      HarmonicOnNhd u Ω → (∀ z ∈ Ω, 0 ≤ u z) →
        BddAbove (u '' V) ∧ BddBelow (u '' V) ∧ sSup (u '' V) ≤ C * sInf (u '' V) := by
  obtain ⟨C₀, _, hC₀⟩ :=
    hV_bdd.isCompact_closure.harnack_inequality hΩ_open hΩ_conn.isPreconnected hV_sub
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u hu hnonneg ↦ ?_⟩
  set C := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbdd_above : BddAbove (u '' V) :=
    (hV_bdd.isCompact_closure.image_of_continuousOn
      (hu.continuousOn.mono hV_sub)).bddAbove.mono (image_mono subset_closure)
  have hbdd_below : BddBelow (u '' V) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hnonneg x (hV_sub (subset_closure hx))
  refine ⟨hbdd_above, hbdd_below, csSup_le (hV_ne.image u) ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hdiv : u x / C ≤ sInf (u '' V) := by
    refine le_csInf (hV_ne.image u) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy0 : 0 ≤ u y := hnonneg y (hV_sub (subset_closure hy))
    have hxy : u x ≤ C * u y :=
      (hC₀ u hu hnonneg x (subset_closure hx) y (subset_closure hy)).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) hy0)
    exact (div_le_iff₀ hC_pos).mpr (by linarith)
  linarith [(div_le_iff₀ hC_pos).mp hdiv]

/-- Counterexample showing that Harnack's inequality fails when `V` is not assumed bounded, even
when `Ω` is open and connected, `V` is open and nonempty, `closure V ⊆ Ω`, and `u` is harmonic and
nonnegative on `Ω` with bounded range on `V`: on `Ω = {x | 0 < x₀}` and `V = {x | 1 < x₀ < 2}`,
the harmonic dipole `u(x) = x₀ / (x₀² + x₁²)` has `sInf (u '' V) = 0` and `0 < sSup (u '' V)`. -/
theorem exists_counterexample_harnack_unbounded :
    ∃ (Ω V : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsOpen Ω ∧ IsConnected Ω ∧ IsOpen V ∧ V.Nonempty ∧ V ⊆ Ω ∧ closure V ⊆ Ω ∧
        HarmonicOnNhd u Ω ∧ (∀ z ∈ Ω, 0 ≤ u z) ∧
          BddAbove (u '' V) ∧ BddBelow (u '' V) ∧
            sInf (u '' V) = 0 ∧ 0 < sSup (u '' V) ∧
              ¬∃ C : ℝ, 0 < C ∧ sSup (u '' V) ≤ C * sInf (u '' V) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0}
  let V : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 < x 0 ∧ x 0 < 2}
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 / ((x 0) ^ 2 + (x 1) ^ 2)
  have hproj0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const hproj0
  have hΩ_conn : IsConnected Ω := by
    refine ⟨⟨EuclideanSpace.single 0 1, by simp [Ω]⟩, Convex.isPreconnected ?_⟩
    intro x (hx : 0 < x 0) y (hy : 0 < y 0) a b ha hb hab
    change 0 < (a • x + b • y) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using hy
    · have hby : 0 ≤ b * y 0 := mul_nonneg hb hy.le
      linarith [mul_pos ha_pos hx]
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const hproj0).inter (isOpen_lt hproj0 continuous_const)
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 0]
  have hp₀ : p₀ ∈ V := by simp [V, p₀]; norm_num
  have hV_ne : V.Nonempty := ⟨p₀, hp₀⟩
  have hV_sub_Ω : V ⊆ Ω := fun _ hx ↦ lt_trans zero_lt_one hx.1
  have hclV_sub : closure V ⊆ Ω := by
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 ≤ x 0 ∧ x 0 ≤ 2}
    have hclosed : IsClosed S :=
      (isClosed_le continuous_const hproj0).inter (isClosed_le hproj0 continuous_const)
    have hVS : V ⊆ S := fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩
    exact (closure_minimal hVS hclosed).trans fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1
  have hu_eq : u = fun y : EuclideanSpace ℝ (Fin 2) ↦
      ⟪EuclideanSpace.single 0 (1 : ℝ), y⟫_ℝ *
        ‖y‖ ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) := by
    ext y
    have hinner : ⟪EuclideanSpace.single 0 (1 : ℝ), y⟫_ℝ = y 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp
    have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
    have hnsq : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hinner, hfin, Real.rpow_neg (norm_nonneg y), Real.rpow_two, hnsq]
    exact div_eq_mul_inv (y 0) ((y 0) ^ 2 + (y 1) ^ 2)
  have hu_harm : HarmonicOnNhd u Ω := by
    rw [hu_eq]
    intro x hx
    have hx_ne : x ≠ 0 := fun h ↦ by simp [Ω, h] at hx
    exact TauCeti.harmonicAt_inner_mul_norm_rpow_neg_finrank (EuclideanSpace.single 0 1) hx_ne
  have hu_nonneg : ∀ z ∈ Ω, 0 ≤ u z := fun z hz ↦
    div_nonneg (le_of_lt hz) (by positivity)
  have hbdd_above : BddAbove (u '' V) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hden : 1 ≤ (x 0) ^ 2 + (x 1) ^ 2 := by nlinarith [hx.1, sq_nonneg (x 1)]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [hx.2])
  have hbdd_below : BddBelow (u '' V) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hu_nonneg x (hV_sub_Ω hx)
  have hsup_pos : 0 < sSup (u '' V) := by
    have hp₀_val : u p₀ = 2 / 3 := by simp [u, p₀]; norm_num
    have hle : u p₀ ≤ sSup (u '' V) := le_csSup hbdd_above (mem_image_of_mem u hp₀)
    linarith
  have hinf_zero : sInf (u '' V) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
    · rw [zero_add]
      let t : ℝ := max 1 (2 / ε)
      let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, t]
      have hpV : p ∈ V := by simp [V, p]; norm_num
      have ht1 : 1 ≤ t := le_max_left _ _
      have htε : 2 / ε ≤ t := le_max_right _ _
      have h2le : 2 ≤ t * ε := (div_le_iff₀ hε).mp htε
      have ht_le_sq : t ≤ t ^ 2 := by nlinarith
      have hup : u p ≤ ε := by
        have hp0 : p 0 = 3 / 2 := by simp [p]
        have hp1 : p 1 = t := by simp [p]
        dsimp only [u]
        rw [hp0, hp1]
        refine (div_le_iff₀ (by positivity)).mpr ?_
        nlinarith [mul_le_mul_of_nonneg_right ht_le_sq hε.le]
      exact (csInf_le hbdd_below (mem_image_of_mem u hpV)).trans hup
    · refine le_csInf (hV_ne.image u) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hu_nonneg x (hV_sub_Ω hx)
  refine ⟨Ω, V, u, hΩ_open, hΩ_conn, hV_open, hV_ne, hV_sub_Ω, hclV_sub, hu_harm, hu_nonneg,
    hbdd_above, hbdd_below, hinf_zero, hsup_pos, ?_⟩
  rintro ⟨C, _, hC⟩
  rw [hinf_zero, mul_zero] at hC
  linarith

/-- Harnack's monotone convergence theorem on connected open planar domains `G`: for any pointwise
increasing sequence `(u_n)` of harmonic functions on `G`, either `(u_n(x))` converges to a finite
real limit `⨆ n, u_n(x)` at every `x ∈ G` (locally uniformly, with harmonic limit on `G`), or
`u_n(x) → +∞` at every `x ∈ G`, and the two alternatives are mutually exclusive. -/
theorem harnack_monotone_convergence_dichotomy {G : Set (EuclideanSpace ℝ (Fin 2))}
    (hG_open : IsOpen G) (hG_conn : IsConnected G)
    {u : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} (hu_harm : ∀ n, HarmonicOnNhd (u n) G)
    (hu_mono : ∀ x ∈ G, Monotone fun n ↦ u n x) :
    (((∀ x ∈ G, ∃ L : ℝ, Tendsto (fun n ↦ u n x) atTop (𝓝 L)) ∧
        (∀ x ∈ G, Tendsto (fun n ↦ u n x) atTop (𝓝 (⨆ n, u n x))) ∧
        TendstoLocallyUniformlyOn u (fun x ↦ ⨆ n, u n x) atTop G ∧
        HarmonicOnNhd (fun x ↦ ⨆ n, u n x) G) ∨
      ∀ x ∈ G, Tendsto (fun n ↦ u n x) atTop atTop) ∧
    ¬((∀ x ∈ G, ∃ L : ℝ, Tendsto (fun n ↦ u n x) atTop (𝓝 L)) ∧
      ∀ x ∈ G, Tendsto (fun n ↦ u n x) atTop atTop) := by
  refine ⟨?_, ?_⟩
  · rcases TauCeti.tendstoLocallyUniformlyOn_iSup_or_tendsto_atTop_of_monotone
        hG_open hG_conn.isPreconnected hu_harm hu_mono with ⟨hloc, hharm⟩ | hdiv
    · exact Or.inl ⟨fun x hx ↦ ⟨⨆ n, u n x, hloc.tendsto_at hx⟩,
        fun x hx ↦ hloc.tendsto_at hx, hloc, hharm⟩
    · refine Or.inr fun x hx ↦ ?_
      have hK := hdiv {x} isCompact_singleton (singleton_subset_iff.mpr hx)
      have hmap : Tendsto (fun n : ℕ ↦ (n, x)) atTop (atTop ×ˢ 𝓟 {x}) :=
        tendsto_id.prodMk (tendsto_principal.mpr (Eventually.of_forall fun _ ↦ mem_singleton x))
      exact hK.comp hmap
  · rintro ⟨hfin, hinf⟩
    obtain ⟨x₀, hx₀⟩ := hG_conn.nonempty
    obtain ⟨L, hL⟩ := hfin x₀ hx₀
    exact not_tendsto_nhds_of_tendsto_atTop (hinf x₀ hx₀) L hL

/-! ### Wiener's Generalized Dirichlet Theorem -/

/-- Monotone-closure (`T₁`) case of Wiener's theorem: if `φ ∈ seqIncClass (boundaryContERealSet D)`
has finite sequential integral `I_{1,x}(φ) ≠ ⊤` at one point `x ∈ D`, then `φ` is `I_y`-integrable
at every `y ∈ D` and `wienerHarmonicExt hD φ.1` is harmonic on `D`. -/
theorem wiener_seqIncClass_integrable_and_harmonic {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsDirichletDomain D) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ D)
    (φ : seqIncClass (boundaryContERealSet D))
    (hφx : seqIntegral (dirichletEvalIntegral hD x) φ ≠ ⊤) :
    (∀ y ∈ D, φ.1 ∈ integrableClass (dirichletEvalIntegral hD y)) ∧
      HarmonicOnNhd (wienerHarmonicExt hD φ.1) D := by
  have hT₀ := isExtendedVectorLattice_boundaryContERealSet D
  let u₀ := (mem_seqIncClass_iff.mp φ.2).choose
  have hu₀ : TendstoInc (fun n ↦ (u₀ n).1) φ.1 := (mem_seqIncClass_iff.mp φ.2).choose_spec
  let w : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun n ↦ dirichletSolution hD (boundaryContOfMem (u₀ n))
  have hw_harm : ∀ n, HarmonicOnNhd (w n) D := fun n ↦
    (isClassicalDirichletSolution_dirichletSolution hD _).harmonicOnNhd hD.isOpen
  have hw_mono : ∀ y ∈ D, Monotone fun n ↦ w n y := fun y hy m n hmn ↦
    (isIIntegral_dirichletEvalIntegral hD hy).mono hT₀ (hu₀.1 hmn)
  have hIx := isIIntegral_dirichletEvalIntegral hD hx
  set Lx := (seqIntegral (dirichletEvalIntegral hD x) φ).toReal
  have hLx_coe : (Lx : EReal) = seqIntegral (dirichletEvalIntegral hD x) φ :=
    EReal.coe_toReal hφx (seqIntegral_ne_bot _ φ)
  have hw_lim_x : Tendsto (fun n ↦ w n x) atTop (𝓝 Lx) := by
    refine EReal.tendsto_coe.mp ?_
    rw [hLx_coe]
    exact tendsto_seqIntegral hT₀ hIx φ u₀ hu₀
  obtain ⟨hdich, _⟩ := harnack_monotone_convergence_dichotomy hD.isOpen hD.isConnected
    hw_harm hw_mono
  rcases hdich with ⟨_, hw_pt, _, hsup_harm⟩ | hdiv
  · have hy_all : ∀ y ∈ D, ∃ hmy : φ.1 ∈ integrableClass (dirichletEvalIntegral hD y),
        wienerHarmonicExt hD φ.1 y = ⨆ n, w n y := by
      intro y hy
      have hIy := isIIntegral_dirichletEvalIntegral hD hy
      have hseq_eq : seqIntegral (dirichletEvalIntegral hD y) φ = ((⨆ n, w n y : ℝ) : EReal) :=
        tendsto_nhds_unique (tendsto_seqIntegral hT₀ hIy φ u₀ hu₀)
          (EReal.tendsto_coe.mpr (hw_pt y hy))
      obtain ⟨hmy, hImy⟩ := mem_integrableClass_of_mem_seqIncClass_of_ne_top hT₀ hIy φ
        (hseq_eq ▸ EReal.coe_ne_top _)
      refine ⟨hmy, ?_⟩
      rw [wienerHarmonicExt_apply_of_mem hD hy hmy]
      exact EReal.coe_injective (hImy.trans hseq_eq)
    refine ⟨fun y hy ↦ (hy_all y hy).1, fun y hy ↦ ?_⟩
    have hev : (fun z ↦ ⨆ n, w n z) =ᶠ[𝓝 y] wienerHarmonicExt hD φ.1 :=
      eventually_of_mem (hD.isOpen.mem_nhds hy) fun z hz ↦ ((hy_all z hz).2).symm
    exact (harmonicAt_congr_nhds hev).mp (hsup_harm y hy)
  · exact absurd hw_lim_x (not_tendsto_nhds_of_tendsto_atTop (hdiv x hx) Lx)

private theorem wiener_ball_integrable_and_harmonic {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsDirichletDomain D) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ D)
    {f : frontier D → EReal} (hfz : f ∈ integrableClass (dirichletEvalIntegral hD z))
    {a : ℝ} (ha : 0 < a) (hball : closedBall z a ⊆ D) :
    (∀ y ∈ ball z a, f ∈ integrableClass (dirichletEvalIntegral hD y)) ∧
      HarmonicOnNhd (wienerHarmonicExt hD f) (ball z a) := by
  have hT₀ := isExtendedVectorLattice_boundaryContERealSet D
  let Iz := dirichletEvalIntegral hD z
  have hIz := isIIntegral_dirichletEvalIntegral hD hz
  have hnfz : -f ∈ integrableClass Iz := integrableClass_neg_mem hfz
  have hex_φ : ∀ n : ℕ, ∃ φ : seqIncClass (boundaryContERealSet D), f ≤ φ.1 ∧
      seqIntegral Iz φ ≤ ((daniellIntegral Iz ⟨f, hfz⟩ + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
    intro n
    have hlt : upperIntegral Iz f <
        ((daniellIntegral Iz ⟨f, hfz⟩ + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      rw [(coe_daniellIntegral_eq_upperIntegral Iz ⟨f, hfz⟩).symm, EReal.coe_lt_coe_iff]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [upperIntegral_def, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨φ, hφ, rfl⟩, hIφ⟩ := hlt
    exact ⟨φ, hφ, hIφ.le⟩
  have hex_ψ : ∀ n : ℕ, ∃ ψ : seqIncClass (boundaryContERealSet D), -f ≤ ψ.1 ∧
      seqIntegral Iz ψ ≤ ((daniellIntegral Iz ⟨-f, hnfz⟩ + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
    intro n
    have hlt : upperIntegral Iz (-f) <
        ((daniellIntegral Iz ⟨-f, hnfz⟩ + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      rw [(coe_daniellIntegral_eq_upperIntegral Iz ⟨-f, hnfz⟩).symm, EReal.coe_lt_coe_iff]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [upperIntegral_def, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨ψ, hψ, rfl⟩, hIψ⟩ := hlt
    exact ⟨ψ, hψ, hIψ.le⟩
  choose φ hφ hIφ using hex_φ
  choose ψ hψ hIψ using hex_ψ
  let g : ℕ → seqIncClass (boundaryContERealSet D) := Nat.rec (φ 0) fun k prev ↦
    ⟨prev.1 ⊓ (φ (k + 1)).1, seqIncClass_inf_mem hT₀ prev.2 (φ (k + 1)).2⟩
  let nh : ℕ → seqIncClass (boundaryContERealSet D) := Nat.rec (ψ 0) fun k prev ↦
    ⟨prev.1 ⊓ (ψ (k + 1)).1, seqIncClass_inf_mem hT₀ prev.2 (ψ (k + 1)).2⟩
  let h : ℕ → frontier D → EReal := fun n ↦ -(nh n).1
  have hg_anti : Antitone fun n ↦ (g n).1 := antitone_nat_of_succ_le fun _ ↦ inf_le_left
  have hnh_anti : Antitone fun n ↦ (nh n).1 := antitone_nat_of_succ_le fun _ ↦ inf_le_left
  have hh_mono : Monotone h := fun m n hmn t ↦ EReal.neg_le_neg_iff.mpr (hnh_anti hmn t)
  have hf_le_g : ∀ n, f ≤ (g n).1 := fun n ↦ by
    induction n with
    | zero => exact hφ 0
    | succ n ih => exact le_inf ih (hφ (n + 1))
  have hnf_le_nh : ∀ n, -f ≤ (nh n).1 := fun n ↦ by
    induction n with
    | zero => exact hψ 0
    | succ n ih => exact le_inf ih (hψ (n + 1))
  have hh_le_f : ∀ n, h n ≤ f := fun n t ↦ EReal.neg_le.mp (hnf_le_nh n t)
  have hg_le_φ : ∀ n, (g n).1 ≤ (φ n).1 := fun n ↦ by cases n <;> [exact le_rfl; exact inf_le_right]
  have hnh_le_ψ : ∀ n, (nh n).1 ≤ (ψ n).1 := fun n ↦ by
    cases n <;> [exact le_rfl; exact inf_le_right]
  have hg_Iz : ∀ n, seqIntegral Iz (g n) ≤
      ((daniellIntegral Iz ⟨f, hfz⟩ + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := fun n ↦
    (seqIntegral_mono hT₀ hIz (hg_le_φ n)).trans (hIφ n)
  have hnh_Iz : ∀ n, seqIntegral Iz (nh n) ≤
      ((daniellIntegral Iz ⟨-f, hnfz⟩ + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := fun n ↦
    (seqIntegral_mono hT₀ hIz (hnh_le_ψ n)).trans (hIψ n)
  have hg_w : ∀ n, (∀ y ∈ D, (g n).1 ∈ integrableClass (dirichletEvalIntegral hD y)) ∧
      HarmonicOnNhd (wienerHarmonicExt hD (g n).1) D := fun n ↦
    wiener_seqIncClass_integrable_and_harmonic hD hz (g n)
      ((hg_Iz n).trans_lt (EReal.coe_lt_top _)).ne
  have hnh_w : ∀ n, (∀ y ∈ D, (nh n).1 ∈ integrableClass (dirichletEvalIntegral hD y)) ∧
      HarmonicOnNhd (wienerHarmonicExt hD (nh n).1) D := fun n ↦
    wiener_seqIncClass_integrable_and_harmonic hD hz (nh n)
      ((hnh_Iz n).trans_lt (EReal.coe_lt_top _)).ne
  have hh_int : ∀ n, ∀ y ∈ D, h n ∈ integrableClass (dirichletEvalIntegral hD y) :=
    fun n y hy ↦ integrableClass_neg_mem ((hnh_w n).1 y hy)
  let vg : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n ↦ wienerHarmonicExt hD (g n).1
  let vh : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n ↦ wienerHarmonicExt hD (h n)
  have hvh_eq_neg : ∀ n, ∀ y ∈ D, vh n y = -wienerHarmonicExt hD (nh n).1 y := by
    intro n y hy
    dsimp only [vh]
    rw [wienerHarmonicExt_apply_of_mem hD hy (hh_int n y hy),
      wienerHarmonicExt_apply_of_mem hD hy ((hnh_w n).1 y hy)]
    exact daniellIntegral_neg ⟨(nh n).1, (hnh_w n).1 y hy⟩
  have hvh_harm : ∀ n, HarmonicOnNhd (vh n) D := by
    intro n y hy
    have hev : (-wienerHarmonicExt hD (nh n).1) =ᶠ[𝓝 y] vh n :=
      eventually_of_mem (hD.isOpen.mem_nhds hy) fun w hw ↦ (hvh_eq_neg n w hw).symm
    exact (harmonicAt_congr_nhds hev).mp (((hnh_w n).2.neg) y hy)
  have hvg_harm : ∀ n, HarmonicOnNhd (vg n) D := fun n ↦ (hg_w n).2
  have hvh_le_vg : ∀ n, ∀ y ∈ D, vh n y ≤ vg n y := by
    intro n y hy
    dsimp only [vh, vg]
    rw [wienerHarmonicExt_apply_of_mem hD hy (hh_int n y hy),
      wienerHarmonicExt_apply_of_mem hD hy ((hg_w n).1 y hy)]
    exact daniellIntegral_mono ((hh_le_f n).trans (hf_le_g n))
  have hvg_anti : ∀ y ∈ D, Antitone fun n ↦ vg n y := by
    intro y hy m n hmn
    dsimp only [vg]
    rw [wienerHarmonicExt_apply_of_mem hD hy ((hg_w n).1 y hy),
      wienerHarmonicExt_apply_of_mem hD hy ((hg_w m).1 y hy)]
    exact daniellIntegral_mono (hg_anti hmn)
  have hvh_mono : ∀ y ∈ D, Monotone fun n ↦ vh n y := by
    intro y hy m n hmn
    dsimp only [vh]
    rw [wienerHarmonicExt_apply_of_mem hD hy (hh_int n y hy),
      wienerHarmonicExt_apply_of_mem hD hy (hh_int m y hy)]
    exact daniellIntegral_mono (hh_mono hmn)
  have hgap_z : ∀ n, vg n z - vh n z ≤ 2 / ((n : ℝ) + 1) := by
    intro n
    have h1 : vg n z ≤ daniellIntegral Iz ⟨f, hfz⟩ + 1 / ((n : ℝ) + 1) := by
      have hce : (vg n z : EReal) = seqIntegral Iz (g n) := by
        dsimp only [vg]
        rw [wienerHarmonicExt_apply_of_mem hD hz ((hg_w n).1 z hz),
          coe_daniellIntegral_eq_upperIntegral, upperIntegral_of_mem_seqIncClass hT₀ hIz]
      exact EReal.coe_le_coe_iff.mp (hce.trans_le (hg_Iz n))
    have h2 : -vh n z ≤ -daniellIntegral Iz ⟨f, hfz⟩ + 1 / ((n : ℝ) + 1) := by
      have hce : (wienerHarmonicExt hD (nh n).1 z : EReal) = seqIntegral Iz (nh n) := by
        rw [wienerHarmonicExt_apply_of_mem hD hz ((hnh_w n).1 z hz),
          coe_daniellIntegral_eq_upperIntegral, upperIntegral_of_mem_seqIncClass hT₀ hIz]
      have hnegf : daniellIntegral Iz ⟨-f, hnfz⟩ = -daniellIntegral Iz ⟨f, hfz⟩ :=
        daniellIntegral_neg ⟨f, hfz⟩
      rw [hvh_eq_neg n z hz, neg_neg]
      exact EReal.coe_le_coe_iff.mp (hce.trans_le (hnegf ▸ hnh_Iz n))
    linarith [show 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) = 2 / ((n : ℝ) + 1) by ring]
  obtain ⟨C, hC_pos, hHarnack⟩ := harnack_inequality_sSup_le_sInf hD.isOpen hD.isConnected
    ⟨z, mem_ball_self ha⟩ isBounded_ball (closure_ball_subset_closedBall.trans hball)
  have hgap_ball : ∀ n, ∀ y ∈ ball z a, vg n y - vh n y ≤ 2 * C / ((n : ℝ) + 1) := by
    intro n y hy
    obtain ⟨hbdd_ab, hbdd_bel, hsup_inf⟩ := hHarnack (vg n - vh n)
      ((hvg_harm n).sub (hvh_harm n)) (fun w hw ↦ sub_nonneg.mpr (hvh_le_vg n w hw))
    have hy_le : (vg n - vh n) y ≤ sSup ((vg n - vh n) '' ball z a) :=
      le_csSup hbdd_ab (mem_image_of_mem _ hy)
    have hinf_le : sInf ((vg n - vh n) '' ball z a) ≤ (vg n - vh n) z :=
      csInf_le hbdd_bel (mem_image_of_mem _ (mem_ball_self ha))
    have hmul : C * sInf ((vg n - vh n) '' ball z a) ≤ C * (2 / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (hinf_le.trans (hgap_z n)) hC_pos.le
    calc vg n y - vh n y
        ≤ sSup ((vg n - vh n) '' ball z a) := hy_le
      _ ≤ C * sInf ((vg n - vh n) '' ball z a) := hsup_inf
      _ ≤ C * (2 / ((n : ℝ) + 1)) := hmul
      _ = 2 * C / ((n : ℝ) + 1) := by ring
  let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⨆ n, vh n y
  have hvh_le_v_le_vg : ∀ n, ∀ y ∈ ball z a, vh n y ≤ v y ∧ v y ≤ vg n y := by
    intro n y hy
    have hyD : y ∈ D := hball (ball_subset_closedBall hy)
    have hbdd_vh : BddAbove (range fun m ↦ vh m y) := by
      refine ⟨vg 0 y, ?_⟩
      rintro _ ⟨m, rfl⟩
      exact (hvh_mono y hyD (le_max_left m 0)).trans
        ((hvh_le_vg (max m 0) y hyD).trans (hvg_anti y hyD (Nat.zero_le _)))
    refine ⟨le_ciSup hbdd_vh n, ciSup_le fun m ↦ ?_⟩
    exact (hvh_mono y hyD (le_max_left m n)).trans
      ((hvh_le_vg (max m n) y hyD).trans (hvg_anti y hyD (le_max_right m n)))
  have hlim_zero : Tendsto (fun n : ℕ ↦ 2 * C / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        |>.const_mul (2 * C))
  have hunif_vh : TendstoUniformlyOn vh v atTop (ball z a) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [(tendsto_order.mp hlim_zero).2 ε hε] with n hn y hy
    obtain ⟨h1, h2⟩ := hvh_le_v_le_vg n y hy
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
    exact (sub_le_sub_right h2 (vh n y)).trans_lt ((hgap_ball n y hy).trans_lt hn)
  have hunif_vg : TendstoUniformlyOn vg v atTop (ball z a) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [(tendsto_order.mp hlim_zero).2 ε hε] with n hn y hy
    obtain ⟨h1, h2⟩ := hvh_le_v_le_vg n y hy
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2)]
    exact (sub_le_sub_left h1 (vg n y)).trans_lt ((hgap_ball n y hy).trans_lt hn)
  have hy_int_eq : ∀ y ∈ ball z a,
      ∃ hfy : f ∈ integrableClass (dirichletEvalIntegral hD y),
        wienerHarmonicExt hD f y = v y := by
    intro y hy
    have hyD : y ∈ D := hball (ball_subset_closedBall hy)
    let Iy := dirichletEvalIntegral hD y
    have hIy := isIIntegral_dirichletEvalIntegral hD hyD
    have hl_le : ∀ n, (vh n y : EReal) ≤ lowerIntegral Iy f := fun n ↦ by
      dsimp only [vh]
      rw [wienerHarmonicExt_apply_of_mem hD hyD (hh_int n y hyD),
        coe_daniellIntegral_eq_lowerIntegral]
      exact lowerIntegral_mono Iy (hh_le_f n)
    have hu_le : ∀ n, upperIntegral Iy f ≤ (vg n y : EReal) := fun n ↦ by
      dsimp only [vg]
      rw [wienerHarmonicExt_apply_of_mem hD hyD ((hg_w n).1 y hyD),
        coe_daniellIntegral_eq_upperIntegral]
      exact upperIntegral_mono Iy (hf_le_g n)
    have hv_le_L : (v y : EReal) ≤ lowerIntegral Iy f :=
      le_of_tendsto (EReal.tendsto_coe.mpr (hunif_vh.tendsto_at hy)) (Eventually.of_forall hl_le)
    have hU_le_v : upperIntegral Iy f ≤ (v y : EReal) :=
      ge_of_tendsto (EReal.tendsto_coe.mpr (hunif_vg.tendsto_at hy)) (Eventually.of_forall hu_le)
    have hLU := lowerIntegral_le_upperIntegral hT₀ hIy f
    have hU_eq : upperIntegral Iy f = (v y : EReal) := le_antisymm hU_le_v (hv_le_L.trans hLU)
    have hL_eq : lowerIntegral Iy f = (v y : EReal) := le_antisymm (hLU.trans hU_le_v) hv_le_L
    have hfy : f ∈ integrableClass Iy := mem_integrableClass_iff.mpr
      ⟨hL_eq.trans hU_eq.symm, hU_eq ▸ EReal.coe_ne_bot _, hU_eq ▸ EReal.coe_ne_top _⟩
    refine ⟨hfy, ?_⟩
    rw [wienerHarmonicExt_apply_of_mem hD hyD hfy, daniellIntegral_def, hU_eq, EReal.toReal_coe]
  refine ⟨fun y hy ↦ (hy_int_eq y hy).1, ?_⟩
  have hloc : TendstoLocallyUniformlyOn vh (wienerHarmonicExt hD f) atTop (ball z a) :=
    hunif_vh.tendstoLocallyUniformlyOn.congr_right fun y hy ↦ ((hy_int_eq y hy).2).symm
  exact TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball
    (Eventually.of_forall fun n ↦ (hvh_harm n).mono (ball_subset_closedBall.trans hball)) hloc

/-- Wiener's Generalized Dirichlet Theorem: on a Dirichlet domain `D ⊆ ℝ²`, if a boundary function
`f : frontier D → EReal` is `I_x`-integrable at one point `x ∈ D`, then `f` is `I_y`-integrable at
every `y ∈ D`, and its generalized Dirichlet extension `wienerHarmonicExt hD f` is harmonic (`C²`
with vanishing Laplacian) on `D`. -/
theorem wiener_dirichlet_integrable_and_harmonic {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsDirichletDomain D) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ D)
    {f : frontier D → EReal} (hfx : f ∈ integrableClass (dirichletEvalIntegral hD x)) :
    (∀ y ∈ D, f ∈ integrableClass (dirichletEvalIntegral hD y)) ∧
      HarmonicOnNhd (wienerHarmonicExt hD f) D ∧
      ContDiffOn ℝ 2 (wienerHarmonicExt hD f) D ∧
      ∀ y ∈ D, Δ (wienerHarmonicExt hD f) y = 0 := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z ∈ D | f ∈ integrableClass (dirichletEvalIntegral hD z)}
  have hex_rad : ∀ w ∈ D, ∃ a > 0, closedBall w (3 * a) ⊆ D := by
    intro w hw
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hD.isOpen w hw
    refine ⟨r / 4, by positivity, ?_⟩
    exact (closedBall_subset_ball (by linarith)).trans hr_sub
  have hS_open : IsOpen S := by
    refine Metric.isOpen_iff.mpr fun z ⟨hzD, hfz⟩ ↦ ?_
    obtain ⟨a, ha, h3a⟩ := hex_rad z hzD
    have ha_sub : closedBall z a ⊆ D := (closedBall_subset_closedBall (by linarith)).trans h3a
    obtain ⟨hball_int, _⟩ := wiener_ball_integrable_and_harmonic hD hzD hfz ha ha_sub
    exact ⟨a, ha, fun y hy ↦ ⟨ha_sub (ball_subset_closedBall hy), hball_int y hy⟩⟩
  have hDS_open : IsOpen (D \ S) := by
    refine Metric.isOpen_iff.mpr fun w ⟨hwD, hwS⟩ ↦ ?_
    obtain ⟨a, ha, h3a⟩ := hex_rad w hwD
    refine ⟨a, ha, fun z hz ↦ ⟨h3a (closedBall_subset_closedBall (by linarith)
      (ball_subset_closedBall hz)), fun hzS ↦ hwS ?_⟩⟩
    have h2a_sub : closedBall z (2 * a) ⊆ D := fun p hp ↦ h3a <| by
      rw [mem_closedBall] at hp ⊢
      rw [mem_ball] at hz
      linarith [dist_triangle p z w]
    obtain ⟨hball_int, _⟩ :=
      wiener_ball_integrable_and_harmonic hD hzS.1 hzS.2 (by positivity) h2a_sub
    have hw_in : w ∈ ball z (2 * a) := by
      rw [mem_ball] at hz ⊢; rw [dist_comm]; linarith
    exact ⟨hwD, hball_int w hw_in⟩
  have hS_all : ∀ y ∈ D, y ∈ S := by
    intro y hy
    by_contra hyS
    obtain ⟨q, _, hqS, _, hqnotS⟩ := hD.isConnected.isPreconnected S (D \ S) hS_open hDS_open
      (fun w hw ↦ by by_cases h : w ∈ S; exacts [Or.inl h, Or.inr ⟨hw, h⟩])
      ⟨x, hx, hx, hfx⟩ ⟨y, hy, hy, hyS⟩
    exact hqnotS hqS
  have hharm : HarmonicOnNhd (wienerHarmonicExt hD f) D := by
    intro z hz
    obtain ⟨a, ha, h3a⟩ := hex_rad z hz
    have ha_sub : closedBall z a ⊆ D := (closedBall_subset_closedBall (by linarith)).trans h3a
    exact (wiener_ball_integrable_and_harmonic hD hz (hS_all z hz).2 ha ha_sub).2 z
      (mem_ball_self ha)
  obtain ⟨hcd, hlap⟩ := (harmonicOnNhd_iff_contDiffOn_and_laplacian_eq_zero hD.isOpen _).mp hharm
  exact ⟨fun y hy ↦ (hS_all y hy).2, hharm, hcd, hlap⟩

/-- On continuous boundary data `g ∈ C(frontier D, ℝ)`, Wiener's generalized Dirichlet extension
coincides on `D` with the classical Dirichlet solution `dirichletSolution hD g`. -/
theorem eqOn_wienerHarmonicExt_coe_dirichletSolution {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsDirichletDomain D) (g : C(frontier D, ℝ)) :
    EqOn (wienerHarmonicExt hD (realToERealFn (g : frontier D → ℝ)))
      (dirichletSolution hD g) D := by
  have hT₀ := isExtendedVectorLattice_boundaryContERealSet D
  intro x hx
  have hIx := isIIntegral_dirichletEvalIntegral hD hx
  have hmem := mem_boundaryContERealSet_coe g
  have hint := subset_integrableClass hT₀ hIx hmem
  rw [wienerHarmonicExt_apply_of_mem hD hx hint,
    daniellIntegral_of_mem hT₀ hIx ⟨realToERealFn (g : frontier D → ℝ), hmem⟩,
    dirichletEvalIntegral_coe]

/-! ### Instantiation and non-vacuity on the open unit disk -/

/-- The open unit disk `Metric.ball 0 1 ⊆ ℝ²` is a classical Dirichlet domain (`IsDirichletDomain`),
solved via the planar Poisson integral on the unit circle. -/
theorem isDirichletDomain_unitDisk :
    IsDirichletDomain (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) where
  isOpen := isOpen_ball
  isConnected := ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball 0 1).isPreconnected⟩
  isBounded := isBounded_ball
  exists_solution g := by
    have hfr : frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = sphere 0 1 :=
      frontier_ball 0 one_ne_zero
    have hcl : closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = closedBall 0 1 :=
      closure_ball 0 one_ne_zero
    let gSph : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ :=
      fun z ↦ g ⟨z.1, hfr.symm ▸ z.2⟩
    have hgSph : Continuous gSph :=
      g.continuous.comp (continuous_subtype_val.subtype_mk fun z ↦ hfr.symm ▸ z.2)
    obtain ⟨u, hu_harm, hu_cont, hu_bdry, _⟩ :=
      TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eq hgSph
    obtain ⟨hcd, hlap⟩ :=
      (harmonicOnNhd_iff_contDiffOn_and_laplacian_eq_zero isOpen_ball u).mp hu_harm
    refine ⟨u, hcd, hcl ▸ hu_cont, hlap, fun z ↦ ?_⟩
    exact hu_bdry ⟨z.1, hfr ▸ z.2⟩

/-- On the open unit disk, `dirichletSolution isDirichletDomain_unitDisk g` agrees with the Poisson
integral `TauCeti.ballPoissonIntegral` of `g`. -/
theorem dirichletSolution_unitDisk_eq_ballPoissonIntegral
    (g : C(frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1), ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    dirichletSolution isDirichletDomain_unitDisk g x =
      TauCeti.ballPoissonIntegral
        (fun z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          g ⟨z.1, (frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero).symm ▸ z.2⟩) x := by
  have hu := isClassicalDirichletSolution_dirichletSolution isDirichletDomain_unitDisk g
  have hcl : closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = closedBall 0 1 :=
    closure_ball 0 one_ne_zero
  have heq := TauCeti.eqOn_ballPoissonIntegral_of_harmonicOnNhd (by decide : (2 : ℕ) ≠ 0)
    (hcl ▸ hu.2.1) (hu.harmonicOnNhd isOpen_ball) hx
  refine heq.trans ?_
  congr 1; ext z
  exact dirichletSolution_apply_frontier isDirichletDomain_unitDisk g
    ⟨z.1, (frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero).symm ▸ z.2⟩

/-- Discontinuous boundary indicator `χ_{\{z ∈ ∂B(0,1) : z₀ > 0\}}` on the unit circle, together
with non-vacuity of Wiener's Dirichlet extension: `χ` is not continuous (`χ ∉ T₀`), yet belongs to
`T₁ ∩ ℒ_y` for every `y ∈ B(0, 1)`, and its Wiener extension `v_χ` is harmonic on `B(0, 1)` with
`0 < v_χ(0) < 1`. -/
theorem unitDisk_rightSemicircleIndicator_wienerHarmonicExt :
    let D := ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    let χ : frontier D → EReal :=
      realToERealFn ({z : frontier D | 0 < z.1 0}.indicator 1)
    χ ∉ boundaryContERealSet D ∧
      (∀ y ∈ D, χ ∈ integrableClass (dirichletEvalIntegral isDirichletDomain_unitDisk y)) ∧
      HarmonicOnNhd (wienerHarmonicExt isDirichletDomain_unitDisk χ) D ∧
      0 < wienerHarmonicExt isDirichletDomain_unitDisk χ 0 ∧
      wienerHarmonicExt isDirichletDomain_unitDisk χ 0 < 1 := by
  intro D χ
  let A : Set (frontier D) := {z : frontier D | 0 < z.1 0}
  have hχ_eq : χ = realToERealFn (A.indicator 1) := rfl
  have hfr : frontier D = sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := frontier_ball 0 one_ne_zero
  have hT₀ := isExtendedVectorLattice_boundaryContERealSet D
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hnot_T0 : χ ∉ boundaryContERealSet D := by
    intro hmem
    obtain ⟨g, hg⟩ := mem_boundaryContERealSet_iff.mp hmem
    have hfun : (g : frontier D → ℝ) = A.indicator 1 := realToERealFn_injective hg
    have hpTop_sph : e₁ ∈ frontier D := by rw [hfr, mem_sphere_zero_iff_norm]; simp [e₁]
    let zTop : frontier D := ⟨e₁, hpTop_sph⟩
    have hzTop_val : g zTop = 0 := by
      rw [congrFun hfun zTop, indicator_of_notMem]
      simp [A, zTop, e₁]
    let seqPt : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
      Real.sin (1 / ((n : ℝ) + 1)) • e₀ + Real.cos (1 / ((n : ℝ) + 1)) • e₁
    have hseq_sph : ∀ n, seqPt n ∈ frontier D := by
      intro n
      rw [hfr, mem_sphere_zero_iff_norm]
      have hnsq : ‖seqPt n‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [seqPt, e₀, e₁, Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]
      nlinarith [norm_nonneg (seqPt n)]
    let zSeq : ℕ → frontier D := fun n ↦ ⟨seqPt n, hseq_sph n⟩
    have hzSeq_val : ∀ n, g (zSeq n) = 1 := by
      intro n
      rw [congrFun hfun (zSeq n), indicator_of_mem]
      · rfl
      · change 0 < (seqPt n) 0
        have hpos : 0 < Real.sin (1 / ((n : ℝ) + 1)) := by
          refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
          have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith [Real.two_le_pi]
        simpa [seqPt, e₀, e₁] using hpos
    have hθ_zero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hseq_lim : Tendsto seqPt atTop (𝓝 e₁) := by
      have hsin : Tendsto (fun n : ℕ ↦ Real.sin (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sin.tendsto 0).comp hθ_zero
      have hcos : Tendsto (fun n : ℕ ↦ Real.cos (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp hθ_zero
      simpa [seqPt] using (hsin.smul_const e₀).add (hcos.smul_const e₁)
    have hzSeq_lim : Tendsto zSeq atTop (𝓝 zTop) := tendsto_subtype_rng.mpr hseq_lim
    have hg_lim : Tendsto (fun n ↦ g (zSeq n)) atTop (𝓝 (g zTop)) :=
      (g.continuous.tendsto zTop).comp hzSeq_lim
    simp only [hzSeq_val, hzTop_val] at hg_lim
    exact zero_ne_one (tendsto_nhds_unique hg_lim tendsto_const_nhds)
  let gn : ℕ → C(frontier D, ℝ) := fun n ↦
    ⟨fun z ↦ min 1 (max 0 (((n : ℝ) + 1) * z.1 0)),
      continuous_const.min (continuous_const.max
        (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)))⟩
  let u₀ : ℕ → boundaryContERealSet D :=
    fun n ↦ ⟨realToERealFn (gn n : frontier D → ℝ), mem_boundaryContERealSet_coe (gn n)⟩
  have hgn_mono : Monotone fun n z ↦ gn n z := by
    intro m n hmn z
    dsimp only [gn, ContinuousMap.coe_mk]
    rcases le_or_gt (z.1 0) 0 with hz0 | hz0
    · have hm0 : ((m : ℝ) + 1) * z.1 0 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hz0
      have hn0 : ((n : ℝ) + 1) * z.1 0 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hz0
      rw [max_eq_left hm0, max_eq_left hn0]
    · have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      exact min_le_min_left 1 (max_le_max_left 0 (mul_le_mul_of_nonneg_right hmn' hz0.le))
  have hu₀_inc : TendstoInc (fun n ↦ (u₀ n).1) χ := by
    refine ⟨fun m n hmn ↦ realToERealFn_le_iff.mpr (hgn_mono hmn), fun z ↦ ?_⟩
    rcases le_or_gt (z.1 0) 0 with hz0 | hz0
    · have hgn0 : ∀ n, gn n z = 0 := fun n ↦ by
        dsimp only [gn, ContinuousMap.coe_mk]
        have hn0 : ((n : ℝ) + 1) * z.1 0 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hz0
        rw [max_eq_left hn0, min_eq_right zero_le_one]
      have hχ0 : χ z = 0 := by
        rw [hχ_eq]; simp [indicator_of_notMem (show z ∉ A from not_lt.mpr hz0)]
      simp [u₀, hgn0, hχ0]
    · have hχ1 : χ z = 1 := by
        rw [hχ_eq]; simp [indicator_of_mem (show z ∈ A from hz0)]
      rw [hχ1]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / z.1 0)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have h1le : 1 ≤ ((n : ℝ) + 1) * z.1 0 := by
        have hNpos : 1 < (N : ℝ) * z.1 0 := (div_lt_iff₀ hz0).mp hN
        have hNn : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hn.trans (Nat.le_succ n)
        nlinarith [mul_le_mul_of_nonneg_right hNn hz0.le]
      have hgn1 : gn n z = 1 := by
        dsimp only [gn, ContinuousMap.coe_mk]
        rw [max_eq_right (zero_le_one.trans h1le), min_eq_left h1le]
      simp [u₀, hgn1]
  have h0D : (0 : EuclideanSpace ℝ (Fin 2)) ∈ D := mem_ball_self zero_lt_one
  have hI0 := isIIntegral_dirichletEvalIntegral isDirichletDomain_unitDisk h0D
  have hfr_ne : Nonempty (frontier D) := isDirichletDomain_unitDisk.nonempty_frontier.to_subtype
  let φχ : seqIncClass (boundaryContERealSet D) := ⟨χ, mem_seqIncClass_iff.mpr ⟨u₀, hu₀_inc⟩⟩
  have hseq_le1 : seqIntegral (dirichletEvalIntegral isDirichletDomain_unitDisk 0) φχ ≤ 1 := by
    rw [seqIntegral_eq_iSup hT₀ hI0 φχ u₀ hu₀_inc]
    refine iSup_le fun n ↦ ?_
    rw [← EReal.coe_one, EReal.coe_le_coe_iff, dirichletEvalIntegral_coe]
    refine (dirichletSolution_le_sSup_range isDirichletDomain_unitDisk (gn n)
      (subset_closure h0D)).trans (csSup_le (range_nonempty (gn n)) ?_)
    rintro _ ⟨z, rfl⟩
    exact min_le_left 1 _
  obtain ⟨hχ0, _⟩ := mem_integrableClass_of_mem_seqIncClass_of_ne_top hT₀ hI0 φχ
    (hseq_le1.trans_lt (EReal.coe_lt_top 1)).ne
  obtain ⟨hχ_all, hχ_harm, _, _⟩ :=
    wiener_dirichlet_integrable_and_harmonic isDirichletDomain_unitDisk h0D hχ0
  have hv0_pos : 0 < wienerHarmonicExt isDirichletDomain_unitDisk χ 0 := by
    have hle : dirichletSolution isDirichletDomain_unitDisk (gn 0) 0 ≤
        wienerHarmonicExt isDirichletDomain_unitDisk χ 0 := by
      rw [wienerHarmonicExt_apply_of_mem isDirichletDomain_unitDisk h0D hχ0,
        ← dirichletEvalIntegral_coe isDirichletDomain_unitDisk 0 (gn 0)
          (mem_boundaryContERealSet_coe (gn 0)),
        ← daniellIntegral_of_mem hT₀ hI0 (u₀ 0)]
      exact daniellIntegral_mono (hu₀_inc.le_limit 0)
    have hgn0_nonneg : 0 ≤ ((gn 0 : C(frontier D, ℝ)) : frontier D → ℝ) := fun z ↦
      le_min zero_le_one (le_max_left 0 _)
    have hu_nonneg : ∀ x ∈ closure D, 0 ≤ dirichletSolution isDirichletDomain_unitDisk (gn 0) x :=
      fun x hx ↦ dirichletSolution_nonneg isDirichletDomain_unitDisk hgn0_nonneg hx
    have hu0_pos : 0 < dirichletSolution isDirichletDomain_unitDisk (gn 0) 0 := by
      refine lt_of_le_of_ne (hu_nonneg 0 (subset_closure h0D)) fun h0eq ↦ ?_
      have hu_sol := isClassicalDirichletSolution_dirichletSolution
        isDirichletDomain_unitDisk (gn 0)
      have hmin0 : IsMinOn (dirichletSolution isDirichletDomain_unitDisk (gn 0)) D 0 :=
        fun x hx ↦ h0eq.symm.trans_le (hu_nonneg x (subset_closure hx))
      have hconst := eqOn_const_closure_of_isMinOn_mem isOpen_ball
        isDirichletDomain_unitDisk.isConnected hu_sol.1 hu_sol.2.1 hu_sol.2.2.1 h0D hmin0
      have he₀_fr : e₀ ∈ frontier D := by rw [hfr, mem_sphere_zero_iff_norm]; simp [e₀]
      have hval1 : dirichletSolution isDirichletDomain_unitDisk (gn 0) e₀ = 1 := by
        have := dirichletSolution_apply_frontier isDirichletDomain_unitDisk (gn 0) ⟨e₀, he₀_fr⟩
        simpa [gn, e₀] using this
      have hval0 : dirichletSolution isDirichletDomain_unitDisk (gn 0) e₀ = 0 :=
        (hconst (frontier_subset_closure he₀_fr)).trans h0eq.symm
      linarith
    exact hu0_pos.trans_le hle
  have hv0_lt1 : wienerHarmonicExt isDirichletDomain_unitDisk χ 0 < 1 := by
    let hUpper : C(frontier D, ℝ) :=
      ⟨fun z ↦ max 0 (1 + min 0 (z.1 0)),
        continuous_const.max (continuous_const.add
          (continuous_const.min ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)))⟩
    have hχ_le_up : χ ≤ realToERealFn (hUpper : frontier D → ℝ) := by
      rw [hχ_eq, realToERealFn_le_iff]
      intro z
      dsimp only [hUpper, ContinuousMap.coe_mk]
      by_cases hz0 : 0 < z.1 0
      · simp [indicator_of_mem (show z ∈ A from hz0), min_eq_left hz0.le]
      · simp [indicator_of_notMem (show z ∉ A from hz0)]
    have hv_le_up : wienerHarmonicExt isDirichletDomain_unitDisk χ 0 ≤
        dirichletSolution isDirichletDomain_unitDisk hUpper 0 := by
      have hm_up := mem_boundaryContERealSet_coe hUpper
      rw [wienerHarmonicExt_apply_of_mem isDirichletDomain_unitDisk h0D hχ0,
        ← dirichletEvalIntegral_coe isDirichletDomain_unitDisk 0 hUpper hm_up,
        ← daniellIntegral_of_mem hT₀ hI0 ⟨_, hm_up⟩]
      exact daniellIntegral_mono hχ_le_up
    have hup_le1 : ∀ x ∈ closure D,
        dirichletSolution isDirichletDomain_unitDisk hUpper x ≤ 1 := by
      intro x hx
      refine (dirichletSolution_le_sSup_range isDirichletDomain_unitDisk hUpper hx).trans
        (csSup_le (range_nonempty hUpper) ?_)
      rintro _ ⟨z, rfl⟩
      dsimp only [hUpper, ContinuousMap.coe_mk]
      exact max_le zero_le_one (by linarith [min_le_left 0 (z.1 0)])
    have hup_lt1 : dirichletSolution isDirichletDomain_unitDisk hUpper 0 < 1 := by
      refine lt_of_le_of_ne (hup_le1 0 (subset_closure h0D)) fun h1eq ↦ ?_
      have hu_sol := isClassicalDirichletSolution_dirichletSolution
        isDirichletDomain_unitDisk hUpper
      have hmax1 : IsMaxOn (dirichletSolution isDirichletDomain_unitDisk hUpper) D 0 :=
        fun x hx ↦ (hup_le1 x (subset_closure hx)).trans_eq h1eq.symm
      have hconst := eqOn_const_closure_of_isMaxOn_mem isOpen_ball
        isDirichletDomain_unitDisk.isConnected hu_sol.1 hu_sol.2.1 hu_sol.2.2.1 h0D hmax1
      let ne₀ : EuclideanSpace ℝ (Fin 2) := -e₀
      have hne₀_fr : ne₀ ∈ frontier D := by rw [hfr, mem_sphere_zero_iff_norm]; simp [ne₀, e₀]
      have hval0 : dirichletSolution isDirichletDomain_unitDisk hUpper ne₀ = 0 := by
        have := dirichletSolution_apply_frontier isDirichletDomain_unitDisk hUpper ⟨ne₀, hne₀_fr⟩
        simpa [hUpper, ne₀, e₀] using this
      have hval1 : dirichletSolution isDirichletDomain_unitDisk hUpper ne₀ = 1 :=
        (hconst (frontier_subset_closure hne₀_fr)).trans h1eq
      linarith
    exact hv_le_up.trans_lt hup_lt1
  exact ⟨hnot_T0, hχ_all, hχ_harm, hv0_pos, hv0_lt1⟩

end Papers.arxiv_2211_14964
