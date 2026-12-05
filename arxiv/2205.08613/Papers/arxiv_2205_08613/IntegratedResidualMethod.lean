module

/- Source paper attribution (adapted work):
   Adapted from: Lucian Nita, Eduardo M. G. Vila, Marta A. Zagorowska, Eric C. Kerrigan,
   Yuanbo Nie, Ian McInerney, and Paola Falugi, "Fast and accurate method for computing
   non-smooth solutions to constrained control problems", arXiv:2205.08613 (v1),
   https://arxiv.org/abs/2205.08613 (DOI: 10.23919/ECC55457.2022.9838569).
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source paper; no endorsement by the original authors is implied.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Papers.arxiv_2205_08613.LagrangeDiscretization
public import Papers.arxiv_2205_08613.MeshGeometry

import Mathlib.Topology.Algebra.Polynomial

/-!
# Integrated Residual Method, Gauss–Legendre Quadrature, and Flexible-Mesh NLP Comparison

This module formalizes the integrated residual minimization formulations, Gauss–Legendre
quadrature discretization, post-solve quadrature tolerance guarantees, and flexible-mesh vs.
fixed-mesh nonlinear programming comparison for Sections II-C, III-A, and III-B of Nita et al.,
`arXiv:2205.08613v1`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_08613.integratedResidual_piecewiseLagrange_eq_sum`: exact panelwise integral
  decomposition of `integratedResidual` on piecewise Lagrange trajectories.
* `Papers.arxiv_2205_08613.supportPointSet`,
  `Papers.arxiv_2205_08613.IsSemiInfiniteIRMFeasible`,
  `Papers.arxiv_2205_08613.isMinOn_integratedResidual_of_isFeasibleTrajectory`:
  the support-point set and semi-infinite integrated residual formulation with relaxation and
  global optimality.
* `Papers.arxiv_2205_08613.panelResidualSq`, `Papers.arxiv_2205_08613.discreteResidualObj`,
  `Papers.arxiv_2205_08613.quadratureError`, `Papers.arxiv_2205_08613.gaussPanelNodes`,
  `Papers.arxiv_2205_08613.gaussPanelWeights`,
  `Papers.arxiv_2205_08613.quadratureError_gaussLegendre_eq_zero`,
  `Papers.arxiv_2205_08613.integratedResidual_mem_Icc_of_quadratureError_le`: discrete quadrature
  objective, quadrature error, shifted Gauss–Legendre nodes/weights, polynomial exactness, and
  tolerance sandwich bounds.
* `Papers.arxiv_2205_08613.IsFixedMeshNLPFeasible`,
  `Papers.arxiv_2205_08613.IsFlexibleMeshNLPFeasible`,
  `Papers.arxiv_2205_08613.fixedMeshOptimalObj`,
  `Papers.arxiv_2205_08613.flexibleMeshOptimalObj`,
  `Papers.arxiv_2205_08613.isFlexibleMeshNLPFeasible_zero_iff`,
  `Papers.arxiv_2205_08613.flexibleMeshOptimalObj_le_fixedMeshOptimalObj`,
  `Papers.arxiv_2205_08613.flexible_integratedResidual_le_fixed_add_quadratureError`: fixed- vs.
  flexible-mesh NLP feasibility, uniform-mesh collapse at `φ = 0`, global-infimum monotonicity,
  and quadrature-perturbed integrated-residual comparison.

## Source correspondence

* `Problem/irm.tex`, Eqs. (8a)–(8d) (–), Eq. (9):
  `supportPointSet`, `IsSemiInfiniteIRMFeasible`,
  `IsFeasibleTrajectory.toSemiInfiniteIRMFeasible`,
  `isMinOn_integratedResidual_of_isFeasibleTrajectory`.
* `Problem/irm.tex`, Eq. (10), Eq. (11),
  line 38: `panelResidualSq`, `discreteResidualObj`, `quadratureError`, `gaussPanelNodes`,
  `gaussPanelWeights`, `gaussPanelWeights_pos`, `sum_gaussPanelWeights`,
  `quadratureError_gaussLegendre_eq_zero`, `integratedResidual_mem_Icc_of_quadratureError_le`,
  `abs_discreteResidualObj_sub_le_of_quadratureError`, `IsFixedMeshNLPFeasible`,
  `fixedMeshOptimalObj`.
* `QuasiFlexibleMesh/quasiFlexibleMesh.tex`, Eq. (13):
  `IsFlexibleMeshNLPFeasible`, `flexibleMeshOptimalObj`.
* `QuasiFlexibleMesh/errorAnalysis.tex` and `QuasiFlexibleMesh/perf.tex`, lines 2–5:
  `isFlexibleMeshNLPFeasible_zero_iff`, `isFlexibleMeshNLPFeasible_uniformMesh_of_fixed`,
  `bddBelow_fixedMeshObjSet`, `bddBelow_flexibleMeshObjSet`,
  `flexibleMeshOptimalObj_le_fixedMeshOptimalObj`,
  `flexible_integratedResidual_le_fixed_add_quadratureError`.

## Formalization Notes

None (index-range conventions for `IsFlexibleMesh` follow `MeshGeometry.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2205_08613

open scoped Polynomial

/-! ### Panel-Integral Decomposition of `integratedResidual` on Piecewise Lagrange Trajectories -/

section PanelIntegral

variable {Nx Nu NF a b N : ℕ} {t₀ tf : ℝ}

/-- Panelwise squared dynamic residual
`‖F(xtilde'_i(r), xtilde_i(r), utilde_i(r), r)‖ ^ 2` evaluated using the `i`-th local
Lagrange polynomials and derivative on panel `i`. -/
noncomputable def panelResidualSq
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (τ : Fin N → Fin (a + 1) → ℝ) (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (τu : Fin N → Fin (b + 1) → ℝ) (c : Fin N → Fin (b + 1) → Fin Nu → ℝ)
    (i : Fin N) (r : ℝ) : ℝ :=
  ‖F (localLagrangeDeriv τ s i r) (localLagrangePoly τ s i r)
    (localLagrangePoly τu c i r) r‖ ^ 2

theorem panelResidualSq_def
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (τ : Fin N → Fin (a + 1) → ℝ) (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (τu : Fin N → Fin (b + 1) → ℝ) (c : Fin N → Fin (b + 1) → Fin Nu → ℝ) (i : Fin N) :
    panelResidualSq F τ s τu c i = fun r ↦
      ‖F (localLagrangeDeriv τ s i r) (localLagrangePoly τ s i r)
        (localLagrangePoly τu c i r) r‖ ^ 2 := rfl

@[simp, grind =]
theorem panelResidualSq_apply
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (τ : Fin N → Fin (a + 1) → ℝ) (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (τu : Fin N → Fin (b + 1) → ℝ) (c : Fin N → Fin (b + 1) → Fin Nu → ℝ)
    (i : Fin N) (r : ℝ) :
    panelResidualSq F τ s τu c i r =
      ‖F (localLagrangeDeriv τ s i r) (localLagrangePoly τ s i r)
        (localLagrangePoly τu c i r) r‖ ^ 2 := rfl

/-- The panelwise squared dynamic residual `panelResidualSq F τ s τu c i r` is nonnegative. -/
theorem panelResidualSq_nonneg
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (τ : Fin N → Fin (a + 1) → ℝ) (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (τu : Fin N → Fin (b + 1) → ℝ) (c : Fin N → Fin (b + 1) → Fin Nu → ℝ)
    (i : Fin N) (r : ℝ) : 0 ≤ panelResidualSq F τ s τu c i r := by
  rw [panelResidualSq_apply]; exact sq_nonneg _

/-- Continuity of the `i`-th local Lagrange derivative polynomial. -/
theorem continuous_localLagrangeDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N d : ℕ} (τ : Fin N → Fin (d + 1) → ℝ) (coeff : Fin N → Fin (d + 1) → E) (i : Fin N) :
    Continuous (localLagrangeDeriv τ coeff i) := by
  rw [localLagrangeDeriv_def]
  exact continuous_finsetSum Finset.univ fun j _ ↦ (Polynomial.continuous _).smul continuous_const

/-- Continuity of `panelResidualSq F τ s τu c i` when `F` is jointly continuous. -/
theorem continuous_panelResidualSq
    {F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF)}
    (hF : Continuous fun p :
        EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Nx) × (Fin Nu → ℝ) × ℝ ↦
      F p.1 p.2.1 p.2.2.1 p.2.2.2)
    (τ : Fin N → Fin (a + 1) → ℝ) (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (τu : Fin N → Fin (b + 1) → ℝ) (c : Fin N → Fin (b + 1) → Fin Nu → ℝ) (i : Fin N) :
    Continuous (panelResidualSq F τ s τu c i) := by
  have hcomp : Continuous fun r ↦ F (localLagrangeDeriv τ s i r) (localLagrangePoly τ s i r)
      (localLagrangePoly τu c i r) r :=
    hF.comp ((continuous_localLagrangeDeriv τ s i).prodMk
      ((contDiff_localLagrangePoly τ s i 0).continuous.prodMk
        ((contDiff_localLagrangePoly τu c i 0).continuous.prodMk continuous_id)))
  change Continuous fun r ↦ ‖F (localLagrangeDeriv τ s i r) (localLagrangePoly τ s i r)
    (localLagrangePoly τu c i r) r‖ ^ 2
  exact (continuous_norm.comp hcomp).pow 2

/-- **Panel-integral decomposition of `integratedResidual`**: for `0 < N`, a strictly monotone
mesh `t` spanning `[t₀, tf]`, and jointly continuous `F`, the global `integratedResidual` of
piecewise Lagrange state and control trajectories decomposes as `((tf - t₀) * NF)⁻¹` times the
sum of panel integrals of `panelResidualSq` (without requiring inter-element continuity, since
panel integration restricts almost everywhere to open subintervals). -/
theorem integratedResidual_piecewiseLagrange_eq_sum
    {hN : 0 < N} {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (ht₀ : t 0 = t₀)
    (htf : t (Fin.last N) = tf)
    {F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF)}
    (hF : Continuous fun p :
        EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Nx) × (Fin Nu → ℝ) × ℝ ↦
      F p.1 p.2.1 p.2.2.1 p.2.2.2)
    (τ : Fin N → Fin (a + 1) → ℝ) (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (τu : Fin N → Fin (b + 1) → ℝ) (c : Fin N → Fin (b + 1) → Fin Nu → ℝ) :
    integratedResidual t₀ tf F (piecewiseLagrange hN t τ s) (piecewiseLagrange hN t τu c) =
      ((tf - t₀) * (NF : ℝ))⁻¹ * ∑ i : Fin N, ∫ r in t i.castSucc..t i.succ,
        panelResidualSq F τ s τu c i r := by
  let xtilde := piecewiseLagrange hN t τ s
  let utilde := piecewiseLagrange hN t τu c
  let g : ℝ → ℝ := fun r ↦ ‖F (derivWithin xtilde (Set.Icc t₀ tf) r) (xtilde r) (utilde r) r‖ ^ 2
  have hpanel_int : ∀ i : Fin N,
      IntervalIntegrable g MeasureTheory.volume (t i.castSucc) (t i.succ) ∧
        (∫ r in t i.castSucc..t i.succ, g r) =
          ∫ r in t i.castSucc..t i.succ, panelResidualSq F τ s τu c i r := by
    intro i
    have hle : t i.castSucc ≤ t i.succ := ht.monotone Fin.castSucc_lt_succ.le
    have hcont_sq : Continuous (panelResidualSq F τ s τu c i) :=
      continuous_panelResidualSq hF τ s τu c i
    have hae : g =ᵐ[MeasureTheory.volume.restrict (Set.uIoc (t i.castSucc) (t i.succ))]
        panelResidualSq F τ s τu c i := by
      rw [Set.uIoc_of_le hle, Filter.EventuallyEq,
        MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm]
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
      simp only [g, panelResidualSq_apply, xtilde, utilde]
      rw [derivWithin_piecewiseLagrange_eq_on_Ioo ht ht₀ htf τ s i hr,
        piecewiseLagrange_eq_local_on_Ioo ht τ s i hr,
        piecewiseLagrange_eq_local_on_Ioo ht τu c i hr]
    refine ⟨(hcont_sq.intervalIntegrable _ _).congr_ae hae.symm, ?_⟩
    exact intervalIntegral.integral_congr_ae (MeasureTheory.ae_imp_of_ae_restrict hae)
  have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k ↦ if hk : k < N + 1 then t ⟨k, hk⟩ else tf) (n := N) (f := g) fun k hk ↦ by
      have hk1 : k < N + 1 := by omega
      have hk2 : k + 1 < N + 1 := by omega
      have hsucc : (⟨k, hk⟩ : Fin N).succ = ⟨k + 1, hk2⟩ := rfl
      have hcs : (⟨k, hk⟩ : Fin N).castSucc = ⟨k, hk1⟩ := rfl
      simpa only [hk1, hk2, ↓reduceDIte, ← hcs, ← hsucc] using (hpanel_int ⟨k, hk⟩).1
  have h0_eq : (if hk : 0 < N + 1 then t ⟨0, hk⟩ else tf) = t₀ := by
    simp only [Nat.zero_lt_succ, ↓reduceDIte]; exact ht₀
  have hN_eq : (if hk : N < N + 1 then t ⟨N, hk⟩ else tf) = tf := by
    simp only [Nat.lt_succ_self, ↓reduceDIte]; exact htf
  rw [h0_eq, hN_eq] at hsum_adj
  have hsum_fin : ∑ i : Fin N, ∫ r in t i.castSucc..t i.succ, g r = ∫ r in t₀..tf, g r := by
    rw [← hsum_adj, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : i.val < N + 1 := Nat.lt_succ_of_lt i.isLt
    have hi2 : i.val + 1 < N + 1 := Nat.succ_lt_succ i.isLt
    simp only [hi1, hi2, ↓reduceDIte]; rfl
  rw [integratedResidual_apply]; congr 1
  rw [← hsum_fin]; exact Finset.sum_congr rfl fun i _ ↦ (hpanel_int i).2

end PanelIntegral

/-! ### Support Points and the Semi-Infinite Integrated Residual Problem -/

section SemiInfiniteIRM

variable {Nx Nu NF Ng NE NI N a : ℕ}

/-- The set of support time points `{r : ℝ | ∃ i j, r = τ i j}` indexed by panels `i : Fin N`
and local support indices `j : Fin (a + 1)`. -/
def supportPointSet (τ : Fin N → Fin (a + 1) → ℝ) : Set ℝ :=
  {r : ℝ | ∃ (i : Fin N) (j : Fin (a + 1)), r = τ i j}

theorem supportPointSet_def (τ : Fin N → Fin (a + 1) → ℝ) :
    supportPointSet τ = {r : ℝ | ∃ (i : Fin N) (j : Fin (a + 1)), r = τ i j} := rfl

@[simp, grind =]
theorem mem_supportPointSet_iff {τ : Fin N → Fin (a + 1) → ℝ} {r : ℝ} :
    r ∈ supportPointSet τ ↔ ∃ (i : Fin N) (j : Fin (a + 1)), r = τ i j := Iff.rfl

/-- Feasibility for the semi-infinite integrated residual minimization problem: path inequality
constraints `G ≤ 0` enforced at all support points `r ∈ supportPointSet τ`, together with
boundary equality `ΨE = 0` and inequality `ΨI ≤ 0` constraints at `t₀` and `tf`. -/
def IsSemiInfiniteIRMFeasible (t₀ tf : ℝ)
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (τ : Fin N → Fin (a + 1) → ℝ)
    (xtilde : ℝ → EuclideanSpace ℝ (Fin Nx)) (utilde : ℝ → Fin Nu → ℝ) : Prop :=
  (∀ r ∈ supportPointSet τ, G (derivWithin xtilde (Set.Icc t₀ tf) r) (xtilde r) (utilde r) r ≤ 0) ∧
    ΨE (xtilde t₀) (xtilde tf) t₀ tf = 0 ∧ ΨI (xtilde t₀) (xtilde tf) t₀ tf ≤ 0

theorem isSemiInfiniteIRMFeasible_def (t₀ tf : ℝ)
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (τ : Fin N → Fin (a + 1) → ℝ)
    (xtilde : ℝ → EuclideanSpace ℝ (Fin Nx)) (utilde : ℝ → Fin Nu → ℝ) :
    IsSemiInfiniteIRMFeasible t₀ tf G ΨE ΨI τ xtilde utilde =
      ((∀ r ∈ supportPointSet τ,
        G (derivWithin xtilde (Set.Icc t₀ tf) r) (xtilde r) (utilde r) r ≤ 0) ∧
        ΨE (xtilde t₀) (xtilde tf) t₀ tf = 0 ∧ ΨI (xtilde t₀) (xtilde tf) t₀ tf ≤ 0) := rfl

@[simp, grind =]
theorem isSemiInfiniteIRMFeasible_iff (t₀ tf : ℝ)
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (τ : Fin N → Fin (a + 1) → ℝ)
    (xtilde : ℝ → EuclideanSpace ℝ (Fin Nx)) (utilde : ℝ → Fin Nu → ℝ) :
    IsSemiInfiniteIRMFeasible t₀ tf G ΨE ΨI τ xtilde utilde ↔
      (∀ r ∈ supportPointSet τ,
        G (derivWithin xtilde (Set.Icc t₀ tf) r) (xtilde r) (utilde r) r ≤ 0) ∧
        ΨE (xtilde t₀) (xtilde tf) t₀ tf = 0 ∧ ΨI (xtilde t₀) (xtilde tf) t₀ tf ≤ 0 := Iff.rfl

/-- Every classical feasible trajectory `(x, u)` on `[t₀, tf]` satisfies
`IsSemiInfiniteIRMFeasible` whenever all support points `τ i j` lie in `[t₀, tf]`. -/
theorem IsFeasibleTrajectory.toSemiInfiniteIRMFeasible {t₀ tf : ℝ}
    {F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF)}
    {G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ)}
    {ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ)}
    {ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ)}
    {τ : Fin N → Fin (a + 1) → ℝ} (hτ : ∀ i j, τ i j ∈ Set.Icc t₀ tf)
    {x : ℝ → EuclideanSpace ℝ (Fin Nx)} {u : ℝ → Fin Nu → ℝ}
    (h : IsFeasibleTrajectory t₀ tf F G ΨE ΨI x u) :
    IsSemiInfiniteIRMFeasible t₀ tf G ΨE ΨI τ x u := by
  rw [isFeasibleTrajectory_iff] at h; rw [isSemiInfiniteIRMFeasible_iff]
  refine ⟨fun r hr ↦ ?_, h.2.2.2.1, h.2.2.2.2⟩
  obtain ⟨i, j, rfl⟩ := mem_supportPointSet_iff.mp hr
  exact h.2.2.1 (τ i j) (hτ i j)

/-- For `t₀ ≤ tf`, any classical feasible trajectory `(x, u)` globally minimizes
`integratedResidual t₀ tf F` over all trajectory pairs in `Set.univ` (achieving residual `0`). -/
theorem isMinOn_integratedResidual_of_isFeasibleTrajectory {t₀ tf : ℝ} (ht : t₀ ≤ tf)
    {F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF)}
    {G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ)}
    {ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ)}
    {ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ)}
    {x : ℝ → EuclideanSpace ℝ (Fin Nx)} {u : ℝ → Fin Nu → ℝ}
    (h : IsFeasibleTrajectory t₀ tf F G ΨE ΨI x u) :
    IsMinOn (fun p : (ℝ → EuclideanSpace ℝ (Fin Nx)) × (ℝ → Fin Nu → ℝ) ↦
        integratedResidual t₀ tf F p.1 p.2) Set.univ (x, u) := by
  intro p _
  change integratedResidual t₀ tf F x u ≤ integratedResidual t₀ tf F p.1 p.2
  rw [integratedResidual_eq_zero_of_isFeasibleTrajectory ht h]
  exact integratedResidual_nonneg ht F p.1 p.2

end SemiInfiniteIRM

/-! ### Discrete Quadrature Objective, Quadrature Error, and Gauss–Legendre Exactness -/

section QuadratureIRM

variable {Nx Nu NF a b N Q : ℕ}

/-- Discrete quadrature-evaluated integrated residual objective
`∑ i : Fin N, ∑ k : Fin Q, w i k * panelResidualSq F τ s τu c i (ρ i k)`. -/
noncomputable def discreteResidualObj
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (τ : Fin N → Fin (a + 1) → ℝ) (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (τu : Fin N → Fin (b + 1) → ℝ) (c : Fin N → Fin (b + 1) → Fin Nu → ℝ)
    (w : Fin N → Fin Q → ℝ) (ρ : Fin N → Fin Q → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ k : Fin Q, w i k * panelResidualSq F τ s τu c i (ρ i k)

theorem discreteResidualObj_def
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (τ : Fin N → Fin (a + 1) → ℝ) (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (τu : Fin N → Fin (b + 1) → ℝ) (c : Fin N → Fin (b + 1) → Fin Nu → ℝ)
    (w : Fin N → Fin Q → ℝ) (ρ : Fin N → Fin Q → ℝ) :
    discreteResidualObj F τ s τu c w ρ =
      ∑ i : Fin N, ∑ k : Fin Q, w i k * panelResidualSq F τ s τu c i (ρ i k) := rfl

@[simp, grind =]
theorem discreteResidualObj_apply
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (τ : Fin N → Fin (a + 1) → ℝ) (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (τu : Fin N → Fin (b + 1) → ℝ) (c : Fin N → Fin (b + 1) → Fin Nu → ℝ)
    (w : Fin N → Fin Q → ℝ) (ρ : Fin N → Fin Q → ℝ) :
    discreteResidualObj F τ s τu c w ρ =
      ∑ i : Fin N, ∑ k : Fin Q, w i k * panelResidualSq F τ s τu c i (ρ i k) := rfl

/-- When all quadrature weights are nonnegative, `discreteResidualObj` is nonnegative. -/
theorem discreteResidualObj_nonneg
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (τ : Fin N → Fin (a + 1) → ℝ) (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (τu : Fin N → Fin (b + 1) → ℝ) (c : Fin N → Fin (b + 1) → Fin Nu → ℝ)
    {w : Fin N → Fin Q → ℝ} (hw : ∀ i k, 0 ≤ w i k) (ρ : Fin N → Fin Q → ℝ) :
    0 ≤ discreteResidualObj F τ s τu c w ρ :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hw i k) (panelResidualSq_nonneg F τ s τu c i (ρ i k))

/-- Quadrature error between the continuous `integratedResidual` of piecewise Lagrange
trajectories (`0 < N`) and the discrete quadrature objective `discreteResidualObj`. -/
noncomputable def quadratureError (hN : 0 < N) (t₀ tf : ℝ) (t : Fin (N + 1) → ℝ)
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (τ : Fin N → Fin (a + 1) → ℝ) (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (τu : Fin N → Fin (b + 1) → ℝ) (c : Fin N → Fin (b + 1) → Fin Nu → ℝ)
    (w : Fin N → Fin Q → ℝ) (ρ : Fin N → Fin Q → ℝ) : ℝ :=
  |integratedResidual t₀ tf F (piecewiseLagrange hN t τ s) (piecewiseLagrange hN t τu c) -
    discreteResidualObj F τ s τu c w ρ|

theorem quadratureError_def (hN : 0 < N) (t₀ tf : ℝ) (t : Fin (N + 1) → ℝ)
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (τ : Fin N → Fin (a + 1) → ℝ) (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (τu : Fin N → Fin (b + 1) → ℝ) (c : Fin N → Fin (b + 1) → Fin Nu → ℝ)
    (w : Fin N → Fin Q → ℝ) (ρ : Fin N → Fin Q → ℝ) :
    quadratureError hN t₀ tf t F τ s τu c w ρ =
      |integratedResidual t₀ tf F (piecewiseLagrange hN t τ s) (piecewiseLagrange hN t τu c) -
        discreteResidualObj F τ s τu c w ρ| := rfl

@[simp, grind =]
theorem quadratureError_apply (hN : 0 < N) (t₀ tf : ℝ) (t : Fin (N + 1) → ℝ)
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (τ : Fin N → Fin (a + 1) → ℝ) (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (τu : Fin N → Fin (b + 1) → ℝ) (c : Fin N → Fin (b + 1) → Fin Nu → ℝ)
    (w : Fin N → Fin Q → ℝ) (ρ : Fin N → Fin Q → ℝ) :
    quadratureError hN t₀ tf t F τ s τu c w ρ =
      |integratedResidual t₀ tf F (piecewiseLagrange hN t τ s) (piecewiseLagrange hN t τu c) -
        discreteResidualObj F τ s τu c w ρ| := rfl

/-- The quadrature error `quadratureError hN t₀ tf t F τ s τu c w ρ` is nonnegative. -/
theorem quadratureError_nonneg (hN : 0 < N) (t₀ tf : ℝ) (t : Fin (N + 1) → ℝ)
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (τ : Fin N → Fin (a + 1) → ℝ) (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (τu : Fin N → Fin (b + 1) → ℝ) (c : Fin N → Fin (b + 1) → Fin Nu → ℝ)
    (w : Fin N → Fin Q → ℝ) (ρ : Fin N → Fin Q → ℝ) :
    0 ≤ quadratureError hN t₀ tf t F τ s τu c w ρ := abs_nonneg _

/-- Post-solve quadrature tolerance bound: for `0 < N`, when `quadratureError ≤ ε_tol`, the
continuous `integratedResidual` lies within `± ε_tol` of `discreteResidualObj`. -/
theorem integratedResidual_mem_Icc_of_quadratureError_le {hN : 0 < N} {t₀ tf ε_tol : ℝ}
    {t : Fin (N + 1) → ℝ}
    {F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF)}
    {τ : Fin N → Fin (a + 1) → ℝ} {s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx)}
    {τu : Fin N → Fin (b + 1) → ℝ} {c : Fin N → Fin (b + 1) → Fin Nu → ℝ}
    {w : Fin N → Fin Q → ℝ} {ρ : Fin N → Fin Q → ℝ}
    (hε : quadratureError hN t₀ tf t F τ s τu c w ρ ≤ ε_tol) :
    integratedResidual t₀ tf F (piecewiseLagrange hN t τ s) (piecewiseLagrange hN t τu c) ∈
      Set.Icc (discreteResidualObj F τ s τu c w ρ - ε_tol)
        (discreteResidualObj F τ s τu c w ρ + ε_tol) := by
  rw [quadratureError_apply] at hε
  obtain ⟨hlo, hhi⟩ := abs_sub_le_iff.mp hε; exact ⟨by linarith, by linarith⟩

/-- Two-rule quadrature consistency bound: for `0 < N`, if quadrature rules `(w₁, ρ₁)` and
`(w₂, ρ₂)` have `quadratureError` at most `ε₁` and `ε₂`, their `discreteResidualObj` values
differ by at most `ε₁ + ε₂`. -/
theorem abs_discreteResidualObj_sub_le_of_quadratureError {Q₁ Q₂ : ℕ} {hN : 0 < N}
    {t₀ tf ε₁ ε₂ : ℝ} {t : Fin (N + 1) → ℝ}
    {F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF)}
    {τ : Fin N → Fin (a + 1) → ℝ} {s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx)}
    {τu : Fin N → Fin (b + 1) → ℝ} {c : Fin N → Fin (b + 1) → Fin Nu → ℝ}
    {w₁ : Fin N → Fin Q₁ → ℝ} {ρ₁ : Fin N → Fin Q₁ → ℝ}
    {w₂ : Fin N → Fin Q₂ → ℝ} {ρ₂ : Fin N → Fin Q₂ → ℝ}
    (h₁ : quadratureError hN t₀ tf t F τ s τu c w₁ ρ₁ ≤ ε₁)
    (h₂ : quadratureError hN t₀ tf t F τ s τu c w₂ ρ₂ ≤ ε₂) :
    |discreteResidualObj F τ s τu c w₁ ρ₁ - discreteResidualObj F τ s τu c w₂ ρ₂| ≤ ε₁ + ε₂ := by
  let epsR := integratedResidual t₀ tf F (piecewiseLagrange hN t τ s) (piecewiseLagrange hN t τu c)
  let j₁ := discreteResidualObj F τ s τu c w₁ ρ₁
  let j₂ := discreteResidualObj F τ s τu c w₂ ρ₂
  rw [quadratureError_apply] at h₁ h₂
  calc |j₁ - j₂| = |(epsR - j₂) - (epsR - j₁)| := by ring_nf
    _ ≤ |epsR - j₂| + |epsR - j₁| := abs_sub _ _
    _ ≤ ε₂ + ε₁ := add_le_add h₂ h₁
    _ = ε₁ + ε₂ := add_comm ε₂ ε₁

/-! ### Shifted and Normalized `(M + 1)`-Point Gauss–Legendre Panel Rules -/

/-- Shifted `(M + 1)`-point Gauss–Legendre quadrature nodes on panel `i`, obtained by mapping
the nodes of `Quadrature.gaussLegendreUnitRule M` via `affinePanelMap t i`. -/
noncomputable def gaussPanelNodes (t : Fin (N + 1) → ℝ) (M : ℕ) (i : Fin N)
    (k : Fin (M + 1)) : ℝ :=
  affinePanelMap t i ((Quadrature.gaussLegendreUnitRule M).nodes k)

theorem gaussPanelNodes_def (t : Fin (N + 1) → ℝ) (M : ℕ) (i : Fin N) (k : Fin (M + 1)) :
    gaussPanelNodes t M i k = affinePanelMap t i ((Quadrature.gaussLegendreUnitRule M).nodes k) :=
  rfl

@[simp, grind =]
theorem gaussPanelNodes_apply (t : Fin (N + 1) → ℝ) (M : ℕ) (i : Fin N) (k : Fin (M + 1)) :
    gaussPanelNodes t M i k = affinePanelMap t i ((Quadrature.gaussLegendreUnitRule M).nodes k) :=
  rfl

/-- Normalized `(M + 1)`-point Gauss–Legendre panel weights
`w_i^k = ((t_{i+1} - t_i) / ((t_f - t_0) * N_F)) * w_GL^k`. -/
noncomputable def gaussPanelWeights (t₀ tf : ℝ) (NF : ℕ) (t : Fin (N + 1) → ℝ) (M : ℕ)
    (i : Fin N) (k : Fin (M + 1)) : ℝ :=
  ((t i.succ - t i.castSucc) / ((tf - t₀) * (NF : ℝ))) *
    (Quadrature.gaussLegendreUnitRule M).weights k

theorem gaussPanelWeights_def (t₀ tf : ℝ) (NF : ℕ) (t : Fin (N + 1) → ℝ) (M : ℕ)
    (i : Fin N) (k : Fin (M + 1)) :
    gaussPanelWeights t₀ tf NF t M i k =
      ((t i.succ - t i.castSucc) / ((tf - t₀) * (NF : ℝ))) *
        (Quadrature.gaussLegendreUnitRule M).weights k := rfl

@[simp, grind =]
theorem gaussPanelWeights_apply (t₀ tf : ℝ) (NF : ℕ) (t : Fin (N + 1) → ℝ) (M : ℕ)
    (i : Fin N) (k : Fin (M + 1)) :
    gaussPanelWeights t₀ tf NF t M i k =
      ((t i.succ - t i.castSucc) / ((tf - t₀) * (NF : ℝ))) *
        (Quadrature.gaussLegendreUnitRule M).weights k := rfl

/-- Strict positivity of shifted and normalized Gauss–Legendre panel weights whenever `t₀ < tf`,
`0 < NF`, and `t` is strictly monotone. -/
theorem gaussPanelWeights_pos {t₀ tf : ℝ} {NF M : ℕ} {t : Fin (N + 1) → ℝ}
    (htf : t₀ < tf) (hNF : 0 < NF) (ht : StrictMono t) (i : Fin N) (k : Fin (M + 1)) :
    0 < gaussPanelWeights t₀ tf NF t M i k := by
  rw [gaussPanelWeights_apply]
  exact mul_pos (div_pos (sub_pos.mpr (ht Fin.castSucc_lt_succ))
    (mul_pos (sub_pos.mpr htf) (Nat.cast_pos.mpr hNF)))
    (Quadrature.isPositive_gaussLegendreUnitRule M k)

/-- Nonnegativity of shifted and normalized Gauss–Legendre panel weights whenever `t₀ < tf`,
`0 < NF`, and `t` is monotone. -/
theorem gaussPanelWeights_nonneg {t₀ tf : ℝ} {NF M : ℕ} {t : Fin (N + 1) → ℝ}
    (htf : t₀ < tf) (hNF : 0 < NF) (ht : Monotone t) (i : Fin N) (k : Fin (M + 1)) :
    0 ≤ gaussPanelWeights t₀ tf NF t M i k := by
  rw [gaussPanelWeights_apply]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr (ht Fin.castSucc_lt_succ.le))
    (mul_pos (sub_pos.mpr htf) (Nat.cast_pos.mpr hNF)).le)
    (Quadrature.isPositive_gaussLegendreUnitRule M k).le

private lemma sum_panel_lengths :
    ∀ {n : ℕ} (u : Fin (n + 1) → ℝ),
      ∑ i : Fin n, (u i.succ - u i.castSucc) = u (Fin.last n) - u 0
  | 0, _ => by simp
  | n + 1, u => by
    have ih := sum_panel_lengths (u ∘ Fin.castSucc)
    simp only [Function.comp_apply, Fin.castSucc_zero] at ih
    rw [Fin.sum_univ_castSucc]; simp only [Fin.succ_castSucc, ih, Fin.succ_last]; ring

/-- When `t₀ < tf`, `t 0 = t₀`, and `t (Fin.last N) = tf`, the sum of all Gauss–Legendre panel
weights across panels `i : Fin N` and nodes `k : Fin (M + 1)` equals `(NF : ℝ)⁻¹`. -/
theorem sum_gaussPanelWeights {t₀ tf : ℝ} {NF M : ℕ} {t : Fin (N + 1) → ℝ}
    (htf : t₀ < tf) (ht₀ : t 0 = t₀) (htf' : t (Fin.last N) = tf) :
    ∑ i : Fin N, ∑ k : Fin (M + 1), gaussPanelWeights t₀ tf NF t M i k = (NF : ℝ)⁻¹ := by
  simp_rw [gaussPanelWeights_apply, ← Finset.mul_sum,
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule M).sum_weights, mul_one, ← Finset.sum_div,
    sum_panel_lengths, ht₀, htf']
  rw [div_mul_eq_div_div, div_self (sub_ne_zero.mpr htf.ne'), one_div]

/-- When `t₀ < tf`, `t 0 = t₀`, `t (Fin.last N) = tf`, and `NF = 1`, the normalized
Gauss–Legendre panel weights sum to `1`. -/
theorem sum_gaussPanelWeights_one {t₀ tf : ℝ} {M : ℕ} {t : Fin (N + 1) → ℝ}
    (htf : t₀ < tf) (ht₀ : t 0 = t₀) (htf' : t (Fin.last N) = tf) :
    ∑ i : Fin N, ∑ k : Fin (M + 1), gaussPanelWeights t₀ tf 1 t M i k = 1 := by
  simpa using sum_gaussPanelWeights (NF := 1) (M := M) htf ht₀ htf'

/-- **Exactness of `(M + 1)`-point Gauss–Legendre quadrature**: for `0 < N`, a strictly monotone
mesh `t` spanning `[t₀, tf]`, and jointly continuous `F`, if on every panel `i : Fin N` the
squared residual `panelResidualSq F τ s τu c i` agrees on `meshSubinterval t i` with a
polynomial of degree at most `2 * M + 1`, then `quadratureError` vanishes identically. -/
theorem quadratureError_gaussLegendre_eq_zero {hN : 0 < N} {M : ℕ} {t₀ tf : ℝ}
    {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (ht₀ : t 0 = t₀) (htf : t (Fin.last N) = tf)
    {F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF)}
    (hF : Continuous fun p :
        EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Nx) × (Fin Nu → ℝ) × ℝ ↦
      F p.1 p.2.1 p.2.2.1 p.2.2.2)
    (τ : Fin N → Fin (a + 1) → ℝ) (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (τu : Fin N → Fin (b + 1) → ℝ) (c : Fin N → Fin (b + 1) → Fin Nu → ℝ)
    (hpoly : ∀ i : Fin N, ∃ p : ℝ[X], p.natDegree ≤ 2 * M + 1 ∧
      ∀ r ∈ meshSubinterval t i, panelResidualSq F τ s τu c i r = p.eval r) :
    quadratureError hN t₀ tf t F τ s τu c
      (gaussPanelWeights t₀ tf NF t M) (gaussPanelNodes t M) = 0 := by
  rw [quadratureError_apply,
    integratedResidual_piecewiseLagrange_eq_sum ht ht₀ htf hF τ s τu c,
    discreteResidualObj_apply]
  have hpanel : ∀ i : Fin N,
      ((tf - t₀) * (NF : ℝ))⁻¹ * ∫ r in t i.castSucc..t i.succ, panelResidualSq F τ s τu c i r =
        ∑ k : Fin (M + 1), gaussPanelWeights t₀ tf NF t M i k *
          panelResidualSq F τ s τu c i (gaussPanelNodes t M i k) := by
    intro i; obtain ⟨p, hp_deg, hp_eq⟩ := hpoly i; let dt := t i.succ - t i.castSucc
    have hdt_le : t i.castSucc ≤ t i.succ := ht.monotone Fin.castSucc_lt_succ.le
    have hmem_nodes : ∀ k : Fin (M + 1),
        gaussPanelNodes t M i k ∈ meshSubinterval t i := fun k ↦
      affinePanelMap_mem_meshSubinterval hdt_le
        (Quadrature.isInUnitInterval_gaussLegendreUnitRule M k)
    have hcongr_nodes : ∀ k : Fin (M + 1),
        (fun r ↦ p.eval r) (t i.castSucc + dt * (Quadrature.gaussLegendreUnitRule M).nodes k) =
          panelResidualSq F τ s τu c i
            (t i.castSucc + dt * (Quadrature.gaussLegendreUnitRule M).nodes k) := fun k ↦ by
      have hk := hp_eq (gaussPanelNodes t M i k) (hmem_nodes k)
      change p.eval (affinePanelMap t i ((Quadrature.gaussLegendreUnitRule M).nodes k)) =
        panelResidualSq F τ s τu c i (gaussPanelNodes t M i k)
      exact hk.symm
    have hcongr_int : Set.EqOn (panelResidualSq F τ s τu c i) (fun r ↦ p.eval r)
        (Set.uIcc (t i.castSucc) (t i.succ)) := by
      rw [Set.uIcc_of_le hdt_le]; intro r hr; exact hp_eq r (mem_meshSubinterval_iff.mpr hr)
    have h_exact := (Quadrature.isExactOfDegree_gaussLegendreUnitRule M).evalInterval_poly
      (t i.castSucc) dt hp_deg
    have h_congr := Quadrature.UnitRule.evalInterval_congr (Quadrature.gaussLegendreUnitRule M)
      (t i.castSucc) dt (f := fun r ↦ p.eval r) (g := panelResidualSq F τ s τu c i) hcongr_nodes
    have h_end : t i.castSucc + dt = t i.succ := by simp [dt]
    rw [intervalIntegral.integral_congr hcongr_int, ← h_end, ← h_exact, h_congr,
      Quadrature.UnitRule.evalInterval_apply, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [gaussPanelWeights_apply, gaussPanelNodes_apply, affinePanelMap_apply,
      smul_eq_mul, dt]; ring
  rw [Finset.mul_sum]; simp_rw [hpanel, sub_self, abs_zero]

end QuadratureIRM

/-! ### Fixed-Mesh vs. Flexible-Mesh Nonlinear Programming and Optimality Comparison -/

section MeshComparison

variable {Nx Nu NF Ng NE NI N a b Q : ℕ}

/-- Fixed-mesh discrete nonlinear program feasibility on mesh `t` (`0 < N`) with reference
state supports `ξState` and control supports `ξCtrl` mapped onto each panel via
`affinePanelMap t i`: enforces state inter-element continuity (`IsContinuousAtNodes`),
support-point path inequalities `G ≤ 0`, and boundary constraints `ΨE = 0` and `ΨI ≤ 0`. -/
def IsFixedMeshNLPFeasible (hN : 0 < N) (t₀ tf : ℝ)
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ) (t : Fin (N + 1) → ℝ)
    (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (c : Fin N → Fin (b + 1) → Fin Nu → ℝ) : Prop :=
  let τ : Fin N → Fin (a + 1) → ℝ := fun i j ↦ affinePanelMap t i (ξState j)
  let τu : Fin N → Fin (b + 1) → ℝ := fun i j ↦ affinePanelMap t i (ξCtrl j)
  IsContinuousAtNodes t τ s ∧
    (∀ (i : Fin N) (j : Fin (a + 1)),
      G (localLagrangeDeriv τ s i (τ i j))
        (localLagrangePoly τ s i (τ i j)) (localLagrangePoly τu c i (τ i j)) (τ i j) ≤ 0) ∧
    ΨE (localLagrangePoly τ s ⟨0, hN⟩ t₀)
      (localLagrangePoly τ s ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ tf) t₀ tf = 0 ∧
    ΨI (localLagrangePoly τ s ⟨0, hN⟩ t₀)
      (localLagrangePoly τ s ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ tf) t₀ tf ≤ 0

theorem isFixedMeshNLPFeasible_def (hN : 0 < N) (t₀ tf : ℝ)
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ) (t : Fin (N + 1) → ℝ)
    (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (c : Fin N → Fin (b + 1) → Fin Nu → ℝ) :
    IsFixedMeshNLPFeasible hN t₀ tf G ΨE ΨI ξState ξCtrl t s c =
      (IsContinuousAtNodes t (fun i j ↦ affinePanelMap t i (ξState j)) s ∧
        (∀ (i : Fin N) (j : Fin (a + 1)),
          G (localLagrangeDeriv (fun i j ↦ affinePanelMap t i (ξState j)) s i
              (affinePanelMap t i (ξState j)))
            (localLagrangePoly (fun i j ↦ affinePanelMap t i (ξState j)) s i
              (affinePanelMap t i (ξState j)))
            (localLagrangePoly (fun i j ↦ affinePanelMap t i (ξCtrl j)) c i
              (affinePanelMap t i (ξState j)))
            (affinePanelMap t i (ξState j)) ≤ 0) ∧
        ΨE (localLagrangePoly (fun i j ↦ affinePanelMap t i (ξState j)) s ⟨0, hN⟩ t₀)
          (localLagrangePoly (fun i j ↦ affinePanelMap t i (ξState j)) s
            ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ tf) t₀ tf = 0 ∧
        ΨI (localLagrangePoly (fun i j ↦ affinePanelMap t i (ξState j)) s ⟨0, hN⟩ t₀)
          (localLagrangePoly (fun i j ↦ affinePanelMap t i (ξState j)) s
            ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ tf) t₀ tf ≤ 0) := rfl

@[simp, grind =]
theorem isFixedMeshNLPFeasible_iff (hN : 0 < N) (t₀ tf : ℝ)
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ) (t : Fin (N + 1) → ℝ)
    (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (c : Fin N → Fin (b + 1) → Fin Nu → ℝ) :
    IsFixedMeshNLPFeasible hN t₀ tf G ΨE ΨI ξState ξCtrl t s c ↔
      IsContinuousAtNodes t (fun i j ↦ affinePanelMap t i (ξState j)) s ∧
        (∀ (i : Fin N) (j : Fin (a + 1)),
          G (localLagrangeDeriv (fun i j ↦ affinePanelMap t i (ξState j)) s i
              (affinePanelMap t i (ξState j)))
            (localLagrangePoly (fun i j ↦ affinePanelMap t i (ξState j)) s i
              (affinePanelMap t i (ξState j)))
            (localLagrangePoly (fun i j ↦ affinePanelMap t i (ξCtrl j)) c i
              (affinePanelMap t i (ξState j)))
            (affinePanelMap t i (ξState j)) ≤ 0) ∧
        ΨE (localLagrangePoly (fun i j ↦ affinePanelMap t i (ξState j)) s ⟨0, hN⟩ t₀)
          (localLagrangePoly (fun i j ↦ affinePanelMap t i (ξState j)) s
            ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ tf) t₀ tf = 0 ∧
        ΨI (localLagrangePoly (fun i j ↦ affinePanelMap t i (ξState j)) s ⟨0, hN⟩ t₀)
          (localLagrangePoly (fun i j ↦ affinePanelMap t i (ξState j)) s
            ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ tf) t₀ tf ≤ 0 := Iff.rfl

/-- Flexible-mesh discrete nonlinear program feasibility (`0 < N`): augments the decision
variables `(s, c)` with mesh nodes `t` satisfying `IsFlexibleMesh t₀ tf φ N t` and
`IsFixedMeshNLPFeasible` on `t`. -/
def IsFlexibleMeshNLPFeasible (hN : 0 < N) (t₀ tf φ : ℝ)
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ)
    (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (c : Fin N → Fin (b + 1) → Fin Nu → ℝ) (t : Fin (N + 1) → ℝ) : Prop :=
  IsFlexibleMesh t₀ tf φ N t ∧ IsFixedMeshNLPFeasible hN t₀ tf G ΨE ΨI ξState ξCtrl t s c

theorem isFlexibleMeshNLPFeasible_def (hN : 0 < N) (t₀ tf φ : ℝ)
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ)
    (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (c : Fin N → Fin (b + 1) → Fin Nu → ℝ) (t : Fin (N + 1) → ℝ) :
    IsFlexibleMeshNLPFeasible hN t₀ tf φ G ΨE ΨI ξState ξCtrl s c t =
      (IsFlexibleMesh t₀ tf φ N t ∧
        IsFixedMeshNLPFeasible hN t₀ tf G ΨE ΨI ξState ξCtrl t s c) := rfl

@[simp, grind =]
theorem isFlexibleMeshNLPFeasible_iff (hN : 0 < N) (t₀ tf φ : ℝ)
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ)
    (s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx))
    (c : Fin N → Fin (b + 1) → Fin Nu → ℝ) (t : Fin (N + 1) → ℝ) :
    IsFlexibleMeshNLPFeasible hN t₀ tf φ G ΨE ΨI ξState ξCtrl s c t ↔
      IsFlexibleMesh t₀ tf φ N t ∧
        IsFixedMeshNLPFeasible hN t₀ tf G ΨE ΨI ξState ξCtrl t s c := Iff.rfl

/-- Bridge from fixed-mesh nonlinear program feasibility on `t` (`0 < N`, `StrictMono t`,
`t 0 = t₀`, `t (Fin.last N) = tf`, with interior reference state supports `ξState j ∈ (0, 1)`)
to `IsSemiInfiniteIRMFeasible` for the reconstructed `piecewiseLagrange` trajectories. -/
theorem IsFixedMeshNLPFeasible.toSemiInfiniteIRMFeasible {hN : 0 < N} {t₀ tf : ℝ}
    {G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ)}
    {ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ)}
    {ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ)}
    {ξState : Fin (a + 1) → ℝ} {ξCtrl : Fin (b + 1) → ℝ} {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) (ht₀ : t 0 = t₀) (htf : t (Fin.last N) = tf)
    (hξ_int : ∀ j : Fin (a + 1), ξState j ∈ Set.Ioo (0 : ℝ) 1)
    {s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx)}
    {c : Fin N → Fin (b + 1) → Fin Nu → ℝ}
    (hfeas : IsFixedMeshNLPFeasible hN t₀ tf G ΨE ΨI ξState ξCtrl t s c) :
    IsSemiInfiniteIRMFeasible t₀ tf G ΨE ΨI (fun i j ↦ affinePanelMap t i (ξState j))
      (piecewiseLagrange hN t (fun i j ↦ affinePanelMap t i (ξState j)) s)
      (piecewiseLagrange hN t (fun i j ↦ affinePanelMap t i (ξCtrl j)) c) := by
  let τ : Fin N → Fin (a + 1) → ℝ := fun i j ↦ affinePanelMap t i (ξState j)
  let τu : Fin N → Fin (b + 1) → ℝ := fun i j ↦ affinePanelMap t i (ξCtrl j)
  rw [isFixedMeshNLPFeasible_iff] at hfeas; rcases hfeas with ⟨hcont, hG, hE, hI⟩
  rw [isSemiInfiniteIRMFeasible_iff]
  have h0_le : t 0 ≤ t (⟨0, hN⟩ : Fin N).succ := ht.monotone (Fin.zero_le (⟨0, hN⟩ : Fin N).succ)
  have h0_mem : t₀ ∈ Set.Icc (t (⟨0, hN⟩ : Fin N).castSucc) (t (⟨0, hN⟩ : Fin N).succ) := by
    have h0' : (⟨0, hN⟩ : Fin N).castSucc = 0 := by ext; rfl
    rw [h0', ht₀]; exact Set.left_mem_Icc.mpr (ht₀ ▸ h0_le)
  have hlast_eq : (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).succ = Fin.last N := by
    ext; simp; omega
  have hlast_le : t (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).castSucc ≤ t (Fin.last N) :=
    ht.monotone (Fin.le_last _)
  have hf_mem : tf ∈ Set.Icc (t (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).castSucc)
      (t (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).succ) := by
    rw [hlast_eq, htf]; exact Set.right_mem_Icc.mpr (htf ▸ hlast_le)
  have hx0 : piecewiseLagrange hN t τ s t₀ = localLagrangePoly τ s ⟨0, hN⟩ t₀ :=
    piecewiseLagrange_eq_local_on_Icc (hN := hN) ht hcont ⟨0, hN⟩ h0_mem
  have hxf : piecewiseLagrange hN t τ s tf =
      localLagrangePoly τ s ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ tf :=
    piecewiseLagrange_eq_local_on_Icc (hN := hN) ht hcont
      ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ hf_mem
  refine ⟨fun r hr ↦ ?_, ?_, ?_⟩
  · obtain ⟨i, j, rfl⟩ := mem_supportPointSet_iff.mp hr
    have hdt : 0 < t i.succ - t i.castSucc := sub_pos.mpr (ht Fin.castSucc_lt_succ)
    have hmem_Ioo : τ i j ∈ Set.Ioo (t i.castSucc) (t i.succ) := by
      rw [Set.mem_Ioo]; dsimp only [τ]; rw [affinePanelMap_apply]
      exact ⟨by nlinarith [(hξ_int j).1], by nlinarith [(hξ_int j).2]⟩
    rw [derivWithin_piecewiseLagrange_eq_on_Ioo ht ht₀ htf τ s i hmem_Ioo,
      piecewiseLagrange_eq_local_on_Ioo ht τ s i hmem_Ioo,
      piecewiseLagrange_eq_local_on_Ioo ht τu c i hmem_Ioo]
    exact hG i j
  · rwa [hx0, hxf]
  · rwa [hx0, hxf]

/-- Set of discrete nonlinear program objective values achieved on a given fixed mesh `t`. -/
noncomputable def fixedMeshObjSet (hN : 0 < N) (t₀ tf : ℝ)
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ)
    (w : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ)
    (ρ : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ) (t : Fin (N + 1) → ℝ) : Set ℝ :=
  {y : ℝ | ∃ s c, IsFixedMeshNLPFeasible hN t₀ tf G ΨE ΨI ξState ξCtrl t s c ∧
    y = discreteResidualObj F (fun i j ↦ affinePanelMap t i (ξState j)) s
      (fun i j ↦ affinePanelMap t i (ξCtrl j)) c (w t) (ρ t)}

theorem fixedMeshObjSet_def (hN : 0 < N) (t₀ tf : ℝ)
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ)
    (w : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ)
    (ρ : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ) (t : Fin (N + 1) → ℝ) :
    fixedMeshObjSet hN t₀ tf F G ΨE ΨI ξState ξCtrl w ρ t =
      {y : ℝ | ∃ s c, IsFixedMeshNLPFeasible hN t₀ tf G ΨE ΨI ξState ξCtrl t s c ∧
        y = discreteResidualObj F (fun i j ↦ affinePanelMap t i (ξState j)) s
          (fun i j ↦ affinePanelMap t i (ξCtrl j)) c (w t) (ρ t)} := rfl

@[simp, grind =]
theorem mem_fixedMeshObjSet_iff (hN : 0 < N) (t₀ tf : ℝ)
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ)
    (w : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ)
    (ρ : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ) (t : Fin (N + 1) → ℝ) (y : ℝ) :
    y ∈ fixedMeshObjSet hN t₀ tf F G ΨE ΨI ξState ξCtrl w ρ t ↔
      ∃ s c, IsFixedMeshNLPFeasible hN t₀ tf G ΨE ΨI ξState ξCtrl t s c ∧
        y = discreteResidualObj F (fun i j ↦ affinePanelMap t i (ξState j)) s
          (fun i j ↦ affinePanelMap t i (ξCtrl j)) c (w t) (ρ t) := Iff.rfl

/-- Set of discrete nonlinear program objective values achieved across all flexible meshes
satisfying `IsFlexibleMesh t₀ tf φ N t`. -/
noncomputable def flexibleMeshObjSet (hN : 0 < N) (t₀ tf φ : ℝ)
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ)
    (w : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ)
    (ρ : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ) : Set ℝ :=
  {y : ℝ | ∃ s c t, IsFlexibleMeshNLPFeasible hN t₀ tf φ G ΨE ΨI ξState ξCtrl s c t ∧
    y = discreteResidualObj F (fun i j ↦ affinePanelMap t i (ξState j)) s
      (fun i j ↦ affinePanelMap t i (ξCtrl j)) c (w t) (ρ t)}

theorem flexibleMeshObjSet_def (hN : 0 < N) (t₀ tf φ : ℝ)
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ)
    (w : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ)
    (ρ : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ) :
    flexibleMeshObjSet hN t₀ tf φ F G ΨE ΨI ξState ξCtrl w ρ =
      {y : ℝ | ∃ s c t, IsFlexibleMeshNLPFeasible hN t₀ tf φ G ΨE ΨI ξState ξCtrl s c t ∧
        y = discreteResidualObj F (fun i j ↦ affinePanelMap t i (ξState j)) s
          (fun i j ↦ affinePanelMap t i (ξCtrl j)) c (w t) (ρ t)} := rfl

@[simp, grind =]
theorem mem_flexibleMeshObjSet_iff (hN : 0 < N) (t₀ tf φ : ℝ)
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ)
    (w : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ)
    (ρ : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ) (y : ℝ) :
    y ∈ flexibleMeshObjSet hN t₀ tf φ F G ΨE ΨI ξState ξCtrl w ρ ↔
      ∃ s c t, IsFlexibleMeshNLPFeasible hN t₀ tf φ G ΨE ΨI ξState ξCtrl s c t ∧
        y = discreteResidualObj F (fun i j ↦ affinePanelMap t i (ξState j)) s
          (fun i j ↦ affinePanelMap t i (ξCtrl j)) c (w t) (ρ t) := Iff.rfl

/-- Optimal discrete objective value (`sInf` over `fixedMeshObjSet`) of the fixed uniform-mesh
nonlinear program on `uniformMesh t₀ tf N`. -/
noncomputable def fixedMeshOptimalObj (hN : 0 < N) (t₀ tf : ℝ)
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ)
    (w : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ)
    (ρ : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ) : ℝ :=
  sInf (fixedMeshObjSet hN t₀ tf F G ΨE ΨI ξState ξCtrl w ρ (uniformMesh t₀ tf N))

theorem fixedMeshOptimalObj_def (hN : 0 < N) (t₀ tf : ℝ)
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ)
    (w : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ)
    (ρ : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ) :
    fixedMeshOptimalObj hN t₀ tf F G ΨE ΨI ξState ξCtrl w ρ =
      sInf (fixedMeshObjSet hN t₀ tf F G ΨE ΨI ξState ξCtrl w ρ (uniformMesh t₀ tf N)) := rfl

/-- Optimal discrete objective value (`sInf` over `flexibleMeshObjSet`) of the flexible-mesh
nonlinear program with flexibility parameter `φ`. -/
noncomputable def flexibleMeshOptimalObj (hN : 0 < N) (t₀ tf φ : ℝ)
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ)
    (w : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ)
    (ρ : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ) : ℝ :=
  sInf (flexibleMeshObjSet hN t₀ tf φ F G ΨE ΨI ξState ξCtrl w ρ)

theorem flexibleMeshOptimalObj_def (hN : 0 < N) (t₀ tf φ : ℝ)
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ)
    (w : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ)
    (ρ : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ) :
    flexibleMeshOptimalObj hN t₀ tf φ F G ΨE ΨI ξState ξCtrl w ρ =
      sInf (flexibleMeshObjSet hN t₀ tf φ F G ΨE ΨI ξState ξCtrl w ρ) := rfl

/-- For `0 < N` and `φ = 0`, flexible-mesh nonlinear program feasibility holds if and only if
`t = uniformMesh t₀ tf N` and `(s, c)` is fixed-mesh feasible on `uniformMesh t₀ tf N`. -/
theorem isFlexibleMeshNLPFeasible_zero_iff {hN : 0 < N} {t₀ tf : ℝ}
    {G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ)}
    {ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ)}
    {ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ)}
    {ξState : Fin (a + 1) → ℝ} {ξCtrl : Fin (b + 1) → ℝ}
    {s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx)}
    {c : Fin N → Fin (b + 1) → Fin Nu → ℝ} {t : Fin (N + 1) → ℝ} :
    IsFlexibleMeshNLPFeasible hN t₀ tf 0 G ΨE ΨI ξState ξCtrl s c t ↔
      t = uniformMesh t₀ tf N ∧
        IsFixedMeshNLPFeasible hN t₀ tf G ΨE ΨI ξState ξCtrl (uniformMesh t₀ tf N) s c := by
  rw [isFlexibleMeshNLPFeasible_iff, isFlexibleMesh_zero_iff_eq_uniformMesh hN]
  constructor
  · rintro ⟨rfl, hs⟩; exact ⟨rfl, hs⟩
  · rintro ⟨rfl, hs⟩; exact ⟨rfl, hs⟩

/-- For `0 < N`, `t₀ ≤ tf`, and `0 ≤ φ`, any pair `(s, c)` feasible for the fixed-mesh
nonlinear program on `uniformMesh t₀ tf N` is feasible for the flexible-mesh nonlinear program
at `t = uniformMesh t₀ tf N`. -/
theorem isFlexibleMeshNLPFeasible_uniformMesh_of_fixed {hN : 0 < N} {t₀ tf φ : ℝ}
    (ht : t₀ ≤ tf) (hφ : 0 ≤ φ)
    {G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ)}
    {ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ)}
    {ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ)}
    {ξState : Fin (a + 1) → ℝ} {ξCtrl : Fin (b + 1) → ℝ}
    {s : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx)}
    {c : Fin N → Fin (b + 1) → Fin Nu → ℝ}
    (hfixed : IsFixedMeshNLPFeasible hN t₀ tf G ΨE ΨI ξState ξCtrl (uniformMesh t₀ tf N) s c) :
    IsFlexibleMeshNLPFeasible hN t₀ tf φ G ΨE ΨI ξState ξCtrl s c (uniformMesh t₀ tf N) :=
  (isFlexibleMeshNLPFeasible_iff hN t₀ tf φ G ΨE ΨI ξState ξCtrl s c
    (uniformMesh t₀ tf N)).mpr ⟨isFlexibleMesh_uniformMesh hN ht hφ, hfixed⟩

/-- For `0 < N`, `t₀ ≤ tf`, and `0 ≤ φ`, the set of discrete objective values achieved on
`uniformMesh t₀ tf N` is contained in `flexibleMeshObjSet`. -/
theorem fixedMeshObjSet_subset_flexibleMeshObjSet {hN : 0 < N} {t₀ tf φ : ℝ}
    (ht : t₀ ≤ tf) (hφ : 0 ≤ φ)
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ)
    (w : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ)
    (ρ : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ) :
    fixedMeshObjSet hN t₀ tf F G ΨE ΨI ξState ξCtrl w ρ (uniformMesh t₀ tf N) ⊆
      flexibleMeshObjSet hN t₀ tf φ F G ΨE ΨI ξState ξCtrl w ρ := by
  intro y hy
  obtain ⟨s, c, hfixed, rfl⟩ := (mem_fixedMeshObjSet_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hy
  exact (mem_flexibleMeshObjSet_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨s, c, uniformMesh t₀ tf N,
      isFlexibleMeshNLPFeasible_uniformMesh_of_fixed ht hφ hfixed, rfl⟩

/-- Under nonnegative panel weights, `fixedMeshObjSet` is bounded below by `0`. -/
theorem bddBelow_fixedMeshObjSet {hN : 0 < N} {t₀ tf : ℝ}
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ)
    {w : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ}
    {t : Fin (N + 1) → ℝ} (hw : ∀ i k, 0 ≤ w t i k)
    (ρ : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ) :
    BddBelow (fixedMeshObjSet hN t₀ tf F G ΨE ΨI ξState ξCtrl w ρ t) :=
  ⟨0, fun _ hy ↦ by
    obtain ⟨s, c, _, rfl⟩ := (mem_fixedMeshObjSet_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hy
    exact discreteResidualObj_nonneg F _ s _ c hw (ρ t)⟩

/-- Under nonnegative panel weights across flexible meshes, `flexibleMeshObjSet` is bounded
below by `0`. -/
theorem bddBelow_flexibleMeshObjSet {hN : 0 < N} {t₀ tf φ : ℝ}
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ)
    {w : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ}
    (hw : ∀ t, IsFlexibleMesh t₀ tf φ N t → ∀ i k, 0 ≤ w t i k)
    (ρ : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ) :
    BddBelow (flexibleMeshObjSet hN t₀ tf φ F G ΨE ΨI ξState ξCtrl w ρ) :=
  ⟨0, fun _ hy ↦ by
    obtain ⟨s, c, t, hflex, rfl⟩ :=
      (mem_flexibleMeshObjSet_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hy
    rw [isFlexibleMeshNLPFeasible_iff] at hflex
    exact discreteResidualObj_nonneg F _ s _ c (hw t hflex.1) (ρ t)⟩

/-- **Global infimum monotonicity**: when `0 < N`, `t₀ ≤ tf`, `0 ≤ φ`, quadrature weights are
nonnegative on all flexible meshes, and the fixed uniform-mesh nonlinear program admits at
least one feasible solution `(s₀, c₀)`, `flexibleMeshOptimalObj` is at most
`fixedMeshOptimalObj`. -/
theorem flexibleMeshOptimalObj_le_fixedMeshOptimalObj {hN : 0 < N} {t₀ tf φ : ℝ}
    (ht : t₀ ≤ tf) (hφ : 0 ≤ φ)
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ)
    {w : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ}
    (hw : ∀ t, IsFlexibleMesh t₀ tf φ N t → ∀ i k, 0 ≤ w t i k)
    (ρ : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ)
    (hne : ∃ s₀ c₀, IsFixedMeshNLPFeasible hN t₀ tf G ΨE ΨI ξState ξCtrl
      (uniformMesh t₀ tf N) s₀ c₀) :
    flexibleMeshOptimalObj hN t₀ tf φ F G ΨE ΨI ξState ξCtrl w ρ ≤
      fixedMeshOptimalObj hN t₀ tf F G ΨE ΨI ξState ξCtrl w ρ := by
  obtain ⟨s₀, c₀, hfixed⟩ := hne
  have hne_set :
      (fixedMeshObjSet hN t₀ tf F G ΨE ΨI ξState ξCtrl w ρ (uniformMesh t₀ tf N)).Nonempty :=
    ⟨_, (mem_fixedMeshObjSet_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨s₀, c₀, hfixed, rfl⟩⟩
  rw [flexibleMeshOptimalObj_def, fixedMeshOptimalObj_def]
  exact csInf_le_csInf (bddBelow_flexibleMeshObjSet F G ΨE ΨI ξState ξCtrl hw ρ) hne_set
    (fixedMeshObjSet_subset_flexibleMeshObjSet ht hφ F G ΨE ΨI ξState ξCtrl w ρ)

/-- Specialization of `flexibleMeshOptimalObj_le_fixedMeshOptimalObj` to Gauss–Legendre panel
rules (`gaussPanelWeights` and `gaussPanelNodes`), where weight nonnegativity holds whenever
`0 < N`, `t₀ < tf`, `0 < NF`, and `φ ∈ [0, 1)`. -/
theorem flexibleMeshOptimalObj_le_fixedMeshOptimalObj_gaussLegendre {hN : 0 < N} {M : ℕ}
    {t₀ tf φ : ℝ} (htf : t₀ < tf) (hNF : 0 < NF) (hφ : φ ∈ Set.Ico (0 : ℝ) 1)
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
    (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
    (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))
    (ξState : Fin (a + 1) → ℝ) (ξCtrl : Fin (b + 1) → ℝ)
    (hne : ∃ s₀ c₀, IsFixedMeshNLPFeasible hN t₀ tf G ΨE ΨI ξState ξCtrl
      (uniformMesh t₀ tf N) s₀ c₀) :
    flexibleMeshOptimalObj hN t₀ tf φ F G ΨE ΨI ξState ξCtrl
        (fun t ↦ gaussPanelWeights t₀ tf NF t M) (fun t ↦ gaussPanelNodes t M) ≤
      fixedMeshOptimalObj hN t₀ tf F G ΨE ΨI ξState ξCtrl
        (fun t ↦ gaussPanelWeights t₀ tf NF t M) (fun t ↦ gaussPanelNodes t M) :=
  flexibleMeshOptimalObj_le_fixedMeshOptimalObj htf.le hφ.1 F G ΨE ΨI ξState ξCtrl
    (fun _ ht i k ↦ gaussPanelWeights_nonneg htf hNF
      (monotone_of_isFlexibleMesh htf.le hφ.2.le ht) i k)
    (fun t ↦ gaussPanelNodes t M) hne

/-- **Quadrature-perturbed integrated-residual comparison**: for `0 < N`, `t₀ ≤ tf`, and
`0 ≤ φ`, given any minimizer `(sStar, cStar, tStar)` of `discreteResidualObj` over the
flexible-mesh feasible set and any feasible solution `(s₀, c₀)` on `uniformMesh t₀ tf N`, the
continuous `integratedResidual` at `(sStar, cStar, tStar)` exceeds that at `(s₀, c₀)` on
`uniformMesh t₀ tf N` by at most the sum of their two quadrature errors. -/
theorem flexible_integratedResidual_le_fixed_add_quadratureError {hN : 0 < N} {t₀ tf φ : ℝ}
    (ht : t₀ ≤ tf) (hφ : 0 ≤ φ)
    {F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF)}
    {G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ)}
    {ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ)}
    {ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ)}
    {ξState : Fin (a + 1) → ℝ} {ξCtrl : Fin (b + 1) → ℝ}
    {w : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ}
    {ρ : (Fin (N + 1) → ℝ) → Fin N → Fin Q → ℝ}
    {sStar : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx)}
    {cStar : Fin N → Fin (b + 1) → Fin Nu → ℝ} {tStar : Fin (N + 1) → ℝ}
    (hmin : IsMinOn (fun p :
        (Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx)) ×
        (Fin N → Fin (b + 1) → Fin Nu → ℝ) × (Fin (N + 1) → ℝ) ↦
      discreteResidualObj F (fun i j ↦ affinePanelMap p.2.2 i (ξState j)) p.1
        (fun i j ↦ affinePanelMap p.2.2 i (ξCtrl j)) p.2.1 (w p.2.2) (ρ p.2.2))
      {p | IsFlexibleMeshNLPFeasible hN t₀ tf φ G ΨE ΨI ξState ξCtrl p.1 p.2.1 p.2.2}
      (sStar, cStar, tStar))
    {s₀ : Fin N → Fin (a + 1) → EuclideanSpace ℝ (Fin Nx)}
    {c₀ : Fin N → Fin (b + 1) → Fin Nu → ℝ}
    (hfixed : IsFixedMeshNLPFeasible hN t₀ tf G ΨE ΨI ξState ξCtrl (uniformMesh t₀ tf N) s₀ c₀) :
    integratedResidual t₀ tf F
        (piecewiseLagrange hN tStar (fun i j ↦ affinePanelMap tStar i (ξState j)) sStar)
        (piecewiseLagrange hN tStar (fun i j ↦ affinePanelMap tStar i (ξCtrl j)) cStar) ≤
      integratedResidual t₀ tf F
        (piecewiseLagrange hN (uniformMesh t₀ tf N)
          (fun i j ↦ affinePanelMap (uniformMesh t₀ tf N) i (ξState j)) s₀)
        (piecewiseLagrange hN (uniformMesh t₀ tf N)
          (fun i j ↦ affinePanelMap (uniformMesh t₀ tf N) i (ξCtrl j)) c₀) +
        quadratureError hN t₀ tf tStar F (fun i j ↦ affinePanelMap tStar i (ξState j)) sStar
          (fun i j ↦ affinePanelMap tStar i (ξCtrl j)) cStar (w tStar) (ρ tStar) +
        quadratureError hN t₀ tf (uniformMesh t₀ tf N) F
          (fun i j ↦ affinePanelMap (uniformMesh t₀ tf N) i (ξState j)) s₀
          (fun i j ↦ affinePanelMap (uniformMesh t₀ tf N) i (ξCtrl j)) c₀
          (w (uniformMesh t₀ tf N)) (ρ (uniformMesh t₀ tf N)) := by
  let τStar := fun i j ↦ affinePanelMap tStar i (ξState j)
  let τuStar := fun i j ↦ affinePanelMap tStar i (ξCtrl j)
  let tUnif := uniformMesh t₀ tf N
  let τUnif := fun i j ↦ affinePanelMap tUnif i (ξState j)
  let τuUnif := fun i j ↦ affinePanelMap tUnif i (ξCtrl j)
  have hmem_unif : (s₀, c₀, tUnif) ∈
      {p | IsFlexibleMeshNLPFeasible hN t₀ tf φ G ΨE ΨI ξState ξCtrl p.1 p.2.1 p.2.2} :=
    isFlexibleMeshNLPFeasible_uniformMesh_of_fixed ht hφ hfixed
  have hobj_le := hmin hmem_unif
  have hsand_star := (integratedResidual_mem_Icc_of_quadratureError_le
    (hN := hN) (t₀ := t₀) (tf := tf) (t := tStar) (F := F)
    (τ := τStar) (s := sStar) (τu := τuStar) (c := cStar) (w := w tStar) (ρ := ρ tStar)
    le_rfl).2
  have hsand_unif := (integratedResidual_mem_Icc_of_quadratureError_le
    (hN := hN) (t₀ := t₀) (tf := tf) (t := tUnif) (F := F)
    (τ := τUnif) (s := s₀) (τu := τuUnif) (c := c₀) (w := w tUnif) (ρ := ρ tUnif)
    le_rfl).1
  change discreteResidualObj F τStar sStar τuStar cStar (w tStar) (ρ tStar) ≤
    discreteResidualObj F τUnif s₀ τuUnif c₀ (w tUnif) (ρ tUnif) at hobj_le
  linarith

end MeshComparison

end Papers.arxiv_2205_08613
