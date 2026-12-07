module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarina M. Sutter, Klaas J. H. Giesbertz,
   "One-body reduced density-matrix functional theory for the canonical ensemble",
   arXiv:2209.11663 (v3), https://arxiv.org/abs/2209.11663, DOI:
   https://doi.org/10.1103/PhysRevA.107.022210. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11663.ColemanRepresentability
public import Papers.arxiv_2209_11663.ConvexSubdifferential
public import Papers.arxiv_2209_11663.HelmholtzAndMermin

import TauCeti.Analysis.Convex.Differentiability

/-!
# Differentiability of the Universal Functional and Ensemble `v`-Representability

This module completes the formalization of canonical-ensemble one-body reduced density-matrix
functional theory (1RDMFT) at finite basis size `Nb` and inverse temperature `β > 0` under
standard Lean axioms, following Sutter and Giesbertz (`arXiv:2209.11663v3`, Sections III–VI).

## Main declarations

- `gibbsOneRDM_mem_openNRepresentable1RDMs`, `gibbsOneRDM_mem_nRepresentable1RDMs`,
  `vRepresentable1RDMs_subset_openNRepresentable1RDMs`, `gibbsOneRDM_bijOn_vRepresentable1RDMs`:
  strictly fractional natural occupation numbers of Gibbs 1RDMs and bijectivity of the Mermin map
  `v ↦ γ_v` from `tracelessPotentials Nb` onto `vRepresentable1RDMs s Nb N H₀ β`.
- `universalFunctional_attains_min_of_mem`, `universalFunctional_le_helmholtzFunctional`,
  `equilibriumHelmholtz_eq_csInf_universalFunctional`,
  `equilibriumHelmholtz_isLeast_universalFunctional`,
  `universalFunctional_convexOn_nRepresentable1RDMs`,
  `extendedUniversalFunctional_convex_epigraph`: unconditional attainment of the constrained
  Levy–Lieb–Valone infimum on `𝒩̄_{N,±}`, partitioned minimization of the equilibrium Helmholtz
  free energy over `𝒩̄_{N,±}`, and convexity of the universal functional `F_{N,±}`.
- `potentialFDerivCLM`, `differentiableAt_shift_iff_existsUnique_affineSubdifferential`,
  `differentiableAt_shift_tracelessPotentials_iff_existsUnique_traceInner`,
  `hasFDerivAt_shift_tracelessPotentials_of_mem_affineSubdifferential`: direct shift `x + h`
  (`h ∈ L`) unique-subgradient characterization of Fréchet differentiability along `L`.
- `main_v_representability_and_differentiability_of_attains`,
  `openNRepresentable1RDMs_eq_vRepresentable1RDMs`,
  `gibbsOneRDM_bijOn_openNRepresentable1RDMs`,
  `universalFunctional_differentiable_and_fderiv_eq_neg_potential`,
  `universalFunctional_differentiableAt_tracelessPotentials`,
  `hasFDerivAt_universalFunctional_at_gibbsOneRDM`: equality `𝒩_{N,±} = 𝒱_{N,±}`, bijectivity
  `𝒱 ≃ 𝒩_{N,±}`, Fréchet differentiability of `F_{N,±}` on `𝒩_{N,±}`, and the exact derivative
  relation `∂F_{N,±}/∂γ = -v` (both conditionally on fiber attainment and unconditionally).
- `affineSubdifferential_boundary_empty_counterexample`,
  `openNRepresentable1RDMs_trace_constraint_counterexample`,
  `intended_domain_interacting_nonvacuity`: boundary counterexample for affine subdifferentials,
  trace-constraint counterexample for strictly fractional 1RDMs, and concrete interacting two-body
  witnesses for both bosonic and fermionic statistics at `Nb = 3, N = 2`.

## Source correspondence

- `CanonicalRDMFT.tex` (`arXiv:2209.11663v3`):
  - Section III, Eqs. (14)–(15) (,
    lines 324–338): `equilibriumHelmholtz_eq_csInf_universalFunctional`,
    `equilibriumHelmholtz_isLeast_universalFunctional`.
  - Section IV, Eqs. (16)–(20) & Theorem IV.3 (,
    lines 365–387, 406–423): `gibbsOneRDM_mem_openNRepresentable1RDMs`,
    `gibbsOneRDM_mem_nRepresentable1RDMs`, `vRepresentable1RDMs_subset_openNRepresentable1RDMs`,
    `gibbsOneRDM_bijOn_vRepresentable1RDMs`.
  - Section IV, Theorem IV.5 (, lines 448–466):
    `universalFunctional_convexOn_nRepresentable1RDMs`,
    `extendedUniversalFunctional_convex_epigraph`.
  - Section V, Theorem V.1(ii) (,
    lines 477–481): `potentialFDerivCLM`,
    `differentiableAt_shift_iff_existsUnique_affineSubdifferential`,
    `differentiableAt_shift_tracelessPotentials_iff_existsUnique_traceInner`,
    `hasFDerivAt_shift_tracelessPotentials_of_mem_affineSubdifferential`.
  - Section V, Theorem V.2 & Corollary 3
    (, lines 534–550, 575–577,
    Abstract, Eq. (1), & Section VI): `universalFunctional_attains_min_of_mem`,
    `main_v_representability_and_differentiability_of_attains`,
    `openNRepresentable1RDMs_eq_vRepresentable1RDMs`,
    `gibbsOneRDM_bijOn_openNRepresentable1RDMs`,
    `universalFunctional_differentiable_and_fderiv_eq_neg_potential`,
    `universalFunctional_differentiableAt_tracelessPotentials`,
    `hasFDerivAt_universalFunctional_at_gibbsOneRDM`.

## Formalization Notes

- In `arXiv:2209.11663v3`, Section IV, Eqs. (19)–(20) (lines 384–387) write the open 1RDM sets
  `𝒩_{N,+}` and `𝒩_{N,-}` without repeating the particle-number normalization `tr(γ) = N` from
  Eqs. (6a)–(6b) (whereas Section V, line 533 explicitly identifies `𝒩_{N,±}` as the relative
  interior of `𝒩̄_{N,±}` inside `(N / Nb) • 1 + 𝒱`). Without `tr(γ) = N`, `𝒩_{N,±} = 𝒱_{N,±}` in
  Theorem V.2(i) fails, as certified by `openNRepresentable1RDMs_trace_constraint_counterexample`.
- In `arXiv:2209.11663v3`, Section V, Theorem V.1 (lines 472–482) states nonemptiness of
  `∂_L f(x)` for any `x ∈ M` rather than `x ∈ intrinsicInterior ℝ M`; on boundary points of `M`,
  `∂_L f(x)` can be empty, as certified on `𝒩̄_{1,+}` (`Nb = 2`) by
  `affineSubdifferential_boundary_empty_counterexample`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2209_11663

/-! ### Section 1: Gibbs 1RDM Interior Membership and the Mermin Bijection -/

/-- In the non-degenerate canonical regime (`1 ≤ N` and `1 ≤ Nb` for bosons, or `1 ≤ N < Nb` for
fermions), the Gibbs 1RDM `γ_v` generated by any Hermitian one-body potential `v` lies in the
strictly fractional interior set `openNRepresentable1RDMs s Nb N`. -/
theorem gibbsOneRDM_mem_openNRepresentable1RDMs {s : ParticleStatistics} {Nb N : ℕ}
    (hs : (s = .bosonic ∧ 1 ≤ N ∧ 1 ≤ Nb) ∨ (s = .fermionic ∧ 1 ≤ N ∧ N < Nb))
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    (β : ℝ) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian) :
    gibbsOneRDM s Nb N H₀ β v ∈ openNRepresentable1RDMs s Nb N := by
  have : Nonempty (ConfigIndex s Nb N) := nonempty_configIndex_of_valid hs
  rw [gibbsOneRDM_def]
  exact oneRDM_mem_openNRepresentable1RDMs_of_posDef hs
    (gibbsDensityOp_mem_posDefDensityOperators hH₀ β hv)

/-- Whenever the `N`-particle configuration space is nonempty, the Gibbs 1RDM `γ_v` generated by
any Hermitian one-body potential `v` is `N`-representable. -/
theorem gibbsOneRDM_mem_nRepresentable1RDMs {s : ParticleStatistics} {Nb N : ℕ}
    [Nonempty (ConfigIndex s Nb N)]
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    (β : ℝ) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian) :
    gibbsOneRDM s Nb N H₀ β v ∈ nRepresentable1RDMs s Nb N := by
  rw [gibbsOneRDM_def]
  exact oneRDM_mem_nRepresentable1RDMs (gibbsDensityOp_mem_densityOperators hH₀ β hv)

/-- Every `v`-representable 1RDM in `vRepresentable1RDMs s Nb N H₀ β` belongs to the strictly
fractional open set `openNRepresentable1RDMs s Nb N` in the non-degenerate canonical regime. -/
theorem vRepresentable1RDMs_subset_openNRepresentable1RDMs {s : ParticleStatistics} {Nb N : ℕ}
    (hs : (s = .bosonic ∧ 1 ≤ N ∧ 1 ≤ Nb) ∨ (s = .fermionic ∧ 1 ≤ N ∧ N < Nb))
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    (β : ℝ) :
    vRepresentable1RDMs s Nb N H₀ β ⊆ openNRepresentable1RDMs s Nb N := by
  intro γ hγ
  rcases mem_vRepresentable1RDMs_iff.mp hγ with ⟨_, v, hv, rfl⟩
  exact gibbsOneRDM_mem_openNRepresentable1RDMs hs hH₀ β (mem_tracelessPotentials_iff.mp hv).1

/-- Mermin bijection onto `v`-representable 1RDMs: at positive inverse temperature `β > 0` in the
non-degenerate canonical regime, the potential-to-1RDM map `v ↦ γ_v` is a bijection from the
traceless Hermitian potential space `tracelessPotentials Nb` onto
`vRepresentable1RDMs s Nb N H₀ β`. -/
theorem gibbsOneRDM_bijOn_vRepresentable1RDMs {s : ParticleStatistics} {Nb N : ℕ}
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hs : (s = .bosonic ∧ 1 ≤ N ∧ 1 ≤ Nb) ∨ (s = .fermionic ∧ 1 ≤ N ∧ N < Nb)) :
    Set.BijOn (gibbsOneRDM s Nb N H₀ β) (tracelessPotentials Nb)
      (vRepresentable1RDMs s Nb N H₀ β) := by
  have : Nonempty (ConfigIndex s Nb N) := nonempty_configIndex_of_valid hs
  refine ⟨fun v hv ↦ ?_, gibbsOneRDM_injOn_tracelessPotentials hH₀ hβ hs, fun γ hγ ↦ ?_⟩
  · exact mem_vRepresentable1RDMs_iff.mpr
      ⟨gibbsOneRDM_mem_nRepresentable1RDMs hH₀ β (mem_tracelessPotentials_iff.mp hv).1,
        v, hv, rfl⟩
  · rcases mem_vRepresentable1RDMs_iff.mp hγ with ⟨_, v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩

/-! ### Section 2: Unconditional Attainment, Partitioned Minimization, and Convexity -/

/-- Unconditional attainment of the universal functional on `𝒩̄_{N,±}`: for every
`N`-representable 1RDM `γ ∈ nRepresentable1RDMs s Nb N`, there exists an `N`-particle density
operator `ρ₀ ∈ densityOperators s Nb N` contracting to `γ` that minimizes `Ω_0` over the fiber
`{ρ ∈ densityOperators s Nb N | oneRDM ρ = γ}` and achieves
`universalFunctional s Nb N H₀ β γ`. -/
theorem universalFunctional_attains_min_of_mem (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) (β : ℝ)
    {γ : Matrix (Fin Nb) (Fin Nb) ℂ} (hγ : γ ∈ nRepresentable1RDMs s Nb N) :
    ∃ ρ₀ ∈ densityOperators s Nb N, oneRDM ρ₀ = γ ∧
      IsMinOn (helmholtzFunctional s Nb N H₀ β 0)
        {ρ ∈ densityOperators s Nb N | oneRDM ρ = γ} ρ₀ ∧
      helmholtzFunctional s Nb N H₀ β 0 ρ₀ = universalFunctional s Nb N H₀ β γ := by
  obtain ⟨ρ, hρ, hγρ⟩ := coleman_n_representable hγ
  exact universalFunctional_attains_min s Nb N H₀ β ⟨ρ, hρ, hγρ⟩

/-- Lower-bound property of the universal functional: for every `N`-particle density operator
`ρ ∈ densityOperators s Nb N`, `F_{N,±}[γ[ρ]] ≤ Ω_0[ρ]`. -/
theorem universalFunctional_le_helmholtzFunctional (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) (β : ℝ)
    {ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ}
    (hρ : ρ ∈ densityOperators s Nb N) :
    universalFunctional s Nb N H₀ β (oneRDM ρ) ≤ helmholtzFunctional s Nb N H₀ β 0 ρ := by
  obtain ⟨ρ₀, _, _, hmin, heq⟩ := universalFunctional_attains_min s Nb N H₀ β ⟨ρ, hρ, rfl⟩
  rw [← heq]
  exact hmin ⟨hρ, rfl⟩

private lemma isLeast_universalFunctional_add_traceInner (s : ParticleStatistics) (Nb N : ℕ)
    [Nonempty (ConfigIndex s Nb N)]
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) (β : ℝ)
    (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    IsLeast ((fun γ ↦ universalFunctional s Nb N H₀ β γ + traceInner v γ) ''
        nRepresentable1RDMs s Nb N)
      (equilibriumHelmholtz s Nb N H₀ β v) := by
  obtain ⟨ρ₀, hρ₀, hmin, heq_sInf⟩ := helmholtzFunctional_attains_min s Nb N H₀ β v
  have hΩ₀ : helmholtzFunctional s Nb N H₀ β v ρ₀ = equilibriumHelmholtz s Nb N H₀ β v := by
    rw [equilibriumHelmholtz_def, heq_sInf]
  have hlb : ∀ γ ∈ nRepresentable1RDMs s Nb N,
      equilibriumHelmholtz s Nb N H₀ β v ≤
        universalFunctional s Nb N H₀ β γ + traceInner v γ := by
    intro γ hγ
    obtain ⟨ρ_γ, hρ_γ, hγ_eq, _, hval⟩ := universalFunctional_attains_min_of_mem s Nb N H₀ β hγ
    calc equilibriumHelmholtz s Nb N H₀ β v
        = helmholtzFunctional s Nb N H₀ β v ρ₀ := hΩ₀.symm
      _ ≤ helmholtzFunctional s Nb N H₀ β v ρ_γ := hmin hρ_γ
      _ = helmholtzFunctional s Nb N H₀ β 0 ρ_γ + traceInner (v - 0) (oneRDM ρ_γ) :=
          helmholtzFunctional_sub_potential s Nb N H₀ β v 0 ρ_γ
      _ = universalFunctional s Nb N H₀ β γ + traceInner v γ := by
          rw [hval, sub_zero, hγ_eq]
  have hγ₀_mem : oneRDM ρ₀ ∈ nRepresentable1RDMs s Nb N := oneRDM_mem_nRepresentable1RDMs hρ₀
  have hub : universalFunctional s Nb N H₀ β (oneRDM ρ₀) + traceInner v (oneRDM ρ₀) ≤
      equilibriumHelmholtz s Nb N H₀ β v := by
    calc universalFunctional s Nb N H₀ β (oneRDM ρ₀) + traceInner v (oneRDM ρ₀)
        ≤ helmholtzFunctional s Nb N H₀ β 0 ρ₀ + traceInner (v - 0) (oneRDM ρ₀) := by
          rw [sub_zero]
          exact add_le_add_left (universalFunctional_le_helmholtzFunctional s Nb N H₀ β hρ₀) _
      _ = helmholtzFunctional s Nb N H₀ β v ρ₀ :=
          (helmholtzFunctional_sub_potential s Nb N H₀ β v 0 ρ₀).symm
      _ = equilibriumHelmholtz s Nb N H₀ β v := hΩ₀
  refine ⟨⟨oneRDM ρ₀, hγ₀_mem, le_antisymm hub (hlb (oneRDM ρ₀) hγ₀_mem)⟩, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact hlb γ hγ

/-- Partitioned Levy–Lieb–Valone minimization of the canonical equilibrium Helmholtz free energy:
minimizing `Ω_v[ρ̂]` over `densityOperators s Nb N` equals minimizing
`F_{N,±}[γ] + Re tr(v γ)` over `nRepresentable1RDMs s Nb N`. -/
theorem equilibriumHelmholtz_eq_csInf_universalFunctional (s : ParticleStatistics) (Nb N : ℕ)
    [Nonempty (ConfigIndex s Nb N)]
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) (β : ℝ)
    (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    equilibriumHelmholtz s Nb N H₀ β v =
      sInf ((fun γ ↦ universalFunctional s Nb N H₀ β γ + traceInner v γ) ''
        nRepresentable1RDMs s Nb N) :=
  (isLeast_universalFunctional_add_traceInner s Nb N H₀ β v).csInf_eq.symm

/-- Attainment of the 1RDM variational principle at the Gibbs 1RDM: for Hermitian `H₀` and `v` at
`β > 0`, `equilibriumHelmholtz s Nb N H₀ β v` is the least element of
`{F_{N,±}[γ] + Re tr(v γ) | γ ∈ 𝒩̄_{N,±}}` and is attained at `γ = gibbsOneRDM s Nb N H₀ β v`. -/
theorem equilibriumHelmholtz_isLeast_universalFunctional
    {s : ParticleStatistics} {Nb N : ℕ} [Nonempty (ConfigIndex s Nb N)]
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian) :
    IsLeast ((fun γ ↦ universalFunctional s Nb N H₀ β γ + traceInner v γ) ''
        nRepresentable1RDMs s Nb N)
      (equilibriumHelmholtz s Nb N H₀ β v) ∧
    universalFunctional s Nb N H₀ β (gibbsOneRDM s Nb N H₀ β v) +
      traceInner v (gibbsOneRDM s Nb N H₀ β v) =
      equilibriumHelmholtz s Nb N H₀ β v := by
  have hleast := isLeast_universalFunctional_add_traceInner s Nb N H₀ β v
  refine ⟨hleast, ?_⟩
  let ρ_v := gibbsDensityOp s Nb N H₀ β v
  have hρ_v : ρ_v ∈ densityOperators s Nb N := gibbsDensityOp_mem_densityOperators hH₀ β hv
  have hγ_v : gibbsOneRDM s Nb N H₀ β v ∈ nRepresentable1RDMs s Nb N :=
    gibbsOneRDM_mem_nRepresentable1RDMs hH₀ β hv
  apply le_antisymm
  · rw [gibbsOneRDM_def]
    calc universalFunctional s Nb N H₀ β (oneRDM ρ_v) + traceInner v (oneRDM ρ_v)
        ≤ helmholtzFunctional s Nb N H₀ β 0 ρ_v + traceInner (v - 0) (oneRDM ρ_v) := by
          rw [sub_zero]
          exact add_le_add_left (universalFunctional_le_helmholtzFunctional s Nb N H₀ β hρ_v) _
      _ = helmholtzFunctional s Nb N H₀ β v ρ_v :=
          (helmholtzFunctional_sub_potential s Nb N H₀ β v 0 ρ_v).symm
      _ = equilibriumHelmholtz s Nb N H₀ β v :=
          (equilibriumHelmholtz_eq_helmholtzFunctional_gibbsDensityOp hH₀ hβ hv).symm
  · exact hleast.2 ⟨gibbsOneRDM s Nb N H₀ β v, hγ_v, rfl⟩

/-- Convexity of the universal functional `F_{N,±}` on the convex set `nRepresentable1RDMs s Nb N`
at positive inverse temperature `β > 0`. -/
theorem universalFunctional_convexOn_nRepresentable1RDMs (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) {β : ℝ} (hβ : 0 < β) :
    ConvexOn ℝ (nRepresentable1RDMs s Nb N) (universalFunctional s Nb N H₀ β) := by
  refine ⟨nRepresentable1RDMs_convex s Nb N, fun γ₀ hγ₀ γ₁ hγ₁ a b ha hb hab ↦ ?_⟩
  obtain ⟨ρ₀, hρ₀, hγ₀_eq, _, hval₀⟩ := universalFunctional_attains_min_of_mem s Nb N H₀ β hγ₀
  obtain ⟨ρ₁, hρ₁, hγ₁_eq, _, hval₁⟩ := universalFunctional_attains_min_of_mem s Nb N H₀ β hγ₁
  have hρ_comb : a • ρ₀ + b • ρ₁ ∈ densityOperators s Nb N :=
    convex_densityOperators s Nb N hρ₀ hρ₁ ha hb hab
  have hγ_comb : oneRDM (a • ρ₀ + b • ρ₁) = a • γ₀ + b • γ₁ := by
    rw [oneRDM_add, oneRDM_smul, oneRDM_smul, hγ₀_eq, hγ₁_eq]
  calc universalFunctional s Nb N H₀ β (a • γ₀ + b • γ₁)
      = universalFunctional s Nb N H₀ β (oneRDM (a • ρ₀ + b • ρ₁)) := by rw [hγ_comb]
    _ ≤ helmholtzFunctional s Nb N H₀ β 0 (a • ρ₀ + b • ρ₁) :=
        universalFunctional_le_helmholtzFunctional s Nb N H₀ β hρ_comb
    _ ≤ a • helmholtzFunctional s Nb N H₀ β 0 ρ₀ +
          b • helmholtzFunctional s Nb N H₀ β 0 ρ₁ :=
        (helmholtzFunctional_strictConvexOn_densityOperators H₀ hβ 0).convexOn.2
          hρ₀ hρ₁ ha hb hab
    _ = a • universalFunctional s Nb N H₀ β γ₀ +
          b • universalFunctional s Nb N H₀ β γ₁ := by rw [hval₀, hval₁]

private lemma extendedUniversalFunctional_ne_bot (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) (β : ℝ)
    (z : Matrix (Fin Nb) (Fin Nb) ℂ) :
    extendedUniversalFunctional s Nb N H₀ β z ≠ ⊥ := by
  by_cases hz : z ∈ nRepresentable1RDMs s Nb N
  · rw [extendedUniversalFunctional_of_mem hz]
    exact EReal.coe_ne_bot _
  · rw [extendedUniversalFunctional_of_notMem hz]
    exact top_ne_bot

private lemma setOf_extendedUniversalFunctional_ne_top (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) (β : ℝ) :
    {z | extendedUniversalFunctional s Nb N H₀ β z ≠ ⊤} = nRepresentable1RDMs s Nb N := by
  ext z
  rw [Set.mem_ofPred_eq]
  by_cases hz : z ∈ nRepresentable1RDMs s Nb N
  · rw [extendedUniversalFunctional_of_mem hz]
    exact iff_of_true (EReal.coe_ne_top _) hz
  · rw [extendedUniversalFunctional_of_notMem hz]
    exact iff_of_false (fun h ↦ h rfl) hz

/-- Epigraph convexity of the extended-real universal functional `extendedUniversalFunctional` at
positive inverse temperature `β > 0`. -/
theorem extendedUniversalFunctional_convex_epigraph (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) {β : ℝ} (hβ : 0 < β) :
    Convex ℝ {p : Matrix (Fin Nb) (Fin Nb) ℂ × ℝ |
      extendedUniversalFunctional s Nb N H₀ β p.1 ≤ p.2} := by
  have hconv := universalFunctional_convexOn_nRepresentable1RDMs s Nb N H₀ hβ
  rintro ⟨γ₀, r₀⟩ h₀ ⟨γ₁, r₁⟩ h₁ a b ha hb hab
  rw [Set.mem_ofPred_eq] at h₀ h₁ ⊢
  have hγ₀ : γ₀ ∈ nRepresentable1RDMs s Nb N := by
    by_contra hnot
    rw [extendedUniversalFunctional_of_notMem hnot] at h₀
    exact EReal.coe_ne_top r₀ (top_le_iff.mp h₀)
  have hγ₁ : γ₁ ∈ nRepresentable1RDMs s Nb N := by
    by_contra hnot
    rw [extendedUniversalFunctional_of_notMem hnot] at h₁
    exact EReal.coe_ne_top r₁ (top_le_iff.mp h₁)
  rw [extendedUniversalFunctional_of_mem hγ₀, EReal.coe_le_coe_iff] at h₀
  rw [extendedUniversalFunctional_of_mem hγ₁, EReal.coe_le_coe_iff] at h₁
  have hγ_comb : a • γ₀ + b • γ₁ ∈ nRepresentable1RDMs s Nb N :=
    hconv.1 hγ₀ hγ₁ ha hb hab
  change extendedUniversalFunctional s Nb N H₀ β (a • γ₀ + b • γ₁) ≤
    ((a * r₀ + b * r₁ : ℝ) : EReal)
  rw [extendedUniversalFunctional_of_mem hγ_comb, EReal.coe_le_coe_iff]
  have hF := hconv.2 hγ₀ hγ₁ ha hb hab
  simp only [smul_eq_mul] at hF
  nlinarith

/-! ### Section 3: Direct Shift `x + h` Differentiability and Unique Subgradients -/

/-- Continuous `ℝ`-linear functional `h ↦ Re tr(h * w)` on `tracelessPotentials Nb` representing
the Fréchet derivative of a functional along traceless Hermitian perturbations. -/
def potentialFDerivCLM (Nb : ℕ) (w : Matrix (Fin Nb) (Fin Nb) ℂ) :
    tracelessPotentials Nb →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((traceInner.flip w).comp (tracelessPotentials Nb).subtype)

/-- Unapplied definition of `potentialFDerivCLM`. -/
theorem potentialFDerivCLM_def (Nb : ℕ) (w : Matrix (Fin Nb) (Fin Nb) ℂ) :
    potentialFDerivCLM Nb w =
      LinearMap.toContinuousLinearMap
        ((traceInner.flip w).comp (tracelessPotentials Nb).subtype) := by
  rw [potentialFDerivCLM]

/-- Evaluation of `potentialFDerivCLM Nb w` on `h : tracelessPotentials Nb` via `traceInner`. -/
@[simp, grind =]
theorem potentialFDerivCLM_apply (Nb : ℕ) (w : Matrix (Fin Nb) (Fin Nb) ℂ)
    (h : tracelessPotentials Nb) :
    potentialFDerivCLM Nb w h = traceInner (h : Matrix (Fin Nb) (Fin Nb) ℂ) w := by
  rw [potentialFDerivCLM_def]
  rfl

section ShiftSubdifferential

open scoped Matrix.Norms.Elementwise

private lemma differentiableAt_shift_iff_affine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : Submodule ℝ E} {a x : E} (hxL : x - a ∈ L) (g : E → ℝ) :
    DifferentiableAt ℝ (fun h : L ↦ g (x + (h : E))) 0 ↔
      DifferentiableAt ℝ (fun u : L ↦ g (a + (u : E))) ⟨x - a, hxL⟩ := by
  let u₀ : L := ⟨x - a, hxL⟩
  constructor
  · intro hd
    have htr : DifferentiableAt ℝ (fun u : L ↦ u - u₀) u₀ :=
      differentiableAt_id.sub (differentiableAt_const u₀)
    have hcomp : DifferentiableAt ℝ ((fun h : L ↦ g (x + (h : E))) ∘ fun u : L ↦ u - u₀) u₀ :=
      DifferentiableAt.comp u₀ (by simpa only [sub_self] using hd) htr
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [Function.comp_apply]
    congr 1
    simp only [u₀, Submodule.coe_sub]
    abel
  · intro hd
    have htr : DifferentiableAt ℝ (fun h : L ↦ u₀ + h) 0 :=
      (differentiableAt_const u₀).add differentiableAt_id
    have hcomp : DifferentiableAt ℝ ((fun u : L ↦ g (a + (u : E))) ∘ fun h : L ↦ u₀ + h) 0 :=
      DifferentiableAt.comp 0 (by simpa only [add_zero] using hd) htr
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp only [Function.comp_apply]
    congr 1
    simp only [u₀, Submodule.coe_add]
    abel

/-- Direct `x + h` (`h ∈ L`) unique-subgradient differentiability criterion: on a
finite-dimensional real inner product space `E`, at any relative-interior point `x` of the
effective domain `{z | f z ≠ ⊤}` with affine span `a + L`, the shifted map
`h : L ↦ (f (x + h)).toReal` is Fréchet differentiable at `0` if and only if the subspace
subdifferential `∂_L f(x)` contains a unique element. -/
theorem differentiableAt_shift_iff_existsUnique_affineSubdifferential
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → EReal} {L : Submodule ℝ E} {a x : E}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ z, f z ≠ ⊥)
    (hspan : affineSpan ℝ {z : E | f z ≠ ⊤} = AffineSubspace.mk' a L)
    (hx : x ∈ intrinsicInterior ℝ {z : E | f z ≠ ⊤}) :
    DifferentiableAt ℝ (fun h : L ↦ (f (x + (h : E))).toReal) 0 ↔
      ∃! y, y ∈ affineSubdifferential L (innerₗ E) f x := by
  have hx_aff : x ∈ affineSpan ℝ {z : E | f z ≠ ⊤} :=
    subset_affineSpan ℝ _ (intrinsicInterior_subset hx)
  have hxL : x - a ∈ L := by
    rwa [hspan, AffineSubspace.mem_mk', vsub_eq_sub] at hx_aff
  rw [differentiableAt_shift_iff_affine hxL (fun z ↦ (f z).toReal),
    differentiableAt_affine_iff_subsingleton_affineSubdifferential hf hbot hspan hx hxL]
  have hne := affineSubdifferential_nonempty_of_mem_intrinsicInterior hf hbot hspan hx
  constructor
  · intro hsub
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, hy, fun y' hy' ↦ hsub hy' hy⟩
  · rintro ⟨y, _, huniq⟩ y₁ hy₁ y₂ hy₂
    exact (huniq y₁ hy₁).trans (huniq y₂ hy₂).symm

/-- Direct `x + h` (`h ∈ tracelessPotentials Nb`) unique-subgradient differentiability criterion
on `Matrix (Fin Nb) (Fin Nb) ℂ` paired via `traceInner`. -/
theorem differentiableAt_shift_tracelessPotentials_iff_existsUnique_traceInner {Nb : ℕ}
    {f : Matrix (Fin Nb) (Fin Nb) ℂ → EReal} {a x : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hf : Convex ℝ {p : Matrix (Fin Nb) (Fin Nb) ℂ × ℝ | f p.1 ≤ p.2})
    (hbot : ∀ z, f z ≠ ⊥)
    (hspan : affineSpan ℝ {z | f z ≠ ⊤} = AffineSubspace.mk' a (tracelessPotentials Nb))
    (hx : x ∈ intrinsicInterior ℝ {z | f z ≠ ⊤}) :
    DifferentiableAt ℝ
        (fun h : tracelessPotentials Nb ↦
          (f (x + (h : Matrix (Fin Nb) (Fin Nb) ℂ))).toReal) 0 ↔
      ∃! y, y ∈ affineSubdifferential (tracelessPotentials Nb) traceInner f x := by
  have hx_aff : x ∈ affineSpan ℝ {z | f z ≠ ⊤} :=
    subset_affineSpan ℝ _ (intrinsicInterior_subset hx)
  have hxL : x - a ∈ tracelessPotentials Nb := by
    rwa [hspan, AffineSubspace.mem_mk', vsub_eq_sub] at hx_aff
  have h1 : DifferentiableAt ℝ
      (fun h : tracelessPotentials Nb ↦
        (f (x + (h : Matrix (Fin Nb) (Fin Nb) ℂ))).toReal) 0 ↔
      DifferentiableAt ℝ
        (fun u : tracelessPotentials Nb ↦
          (f (a + (u : Matrix (Fin Nb) (Fin Nb) ℂ))).toReal) ⟨x - a, hxL⟩ :=
    differentiableAt_shift_iff_affine hxL (fun z ↦ (f z).toReal)
  have h2 := differentiableAt_tracelessPotentials_iff_subsingleton_traceInner hf hbot hspan hx hxL
  refine (h1.trans h2).trans ?_
  have hne := affineSubdifferential_traceInner_nonempty_of_mem_intrinsicInterior hf hbot hspan hx
  constructor
  · intro hsub
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, hy, fun y' hy' ↦ hsub hy' hy⟩
  · rintro ⟨y, _, huniq⟩ y₁ hy₁ y₂ hy₂
    exact (huniq y₁ hy₁).trans (huniq y₂ hy₂).symm

/-- At a relative-interior point `x` where `h : tracelessPotentials Nb ↦ (f (x + h)).toReal` is
differentiable at `0`, every `y ∈ affineSubdifferential (tracelessPotentials Nb) traceInner f x`
gives the Fréchet derivative `potentialFDerivCLM Nb y` at `0`. -/
theorem hasFDerivAt_shift_tracelessPotentials_of_mem_affineSubdifferential {Nb : ℕ}
    {f : Matrix (Fin Nb) (Fin Nb) ℂ → EReal} {a x y : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hspan : affineSpan ℝ {z | f z ≠ ⊤} = AffineSubspace.mk' a (tracelessPotentials Nb))
    (hx : x ∈ intrinsicInterior ℝ {z | f z ≠ ⊤})
    (hy : y ∈ affineSubdifferential (tracelessPotentials Nb) traceInner f x)
    (hd : DifferentiableAt ℝ
      (fun h : tracelessPotentials Nb ↦
        (f (x + (h : Matrix (Fin Nb) (Fin Nb) ℂ))).toReal) 0) :
    HasFDerivAt
      (fun h : tracelessPotentials Nb ↦
        (f (x + (h : Matrix (Fin Nb) (Fin Nb) ℂ))).toReal)
      (potentialFDerivCLM Nb y) 0 := by
  let B_sub : tracelessPotentials Nb →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ →ₗ[ℝ] ℝ :=
    traceInner.comp (tracelessPotentials Nb).subtype
  have hy_sub : y ∈ TauCeti.subdifferential B_sub
      (fun h : tracelessPotentials Nb ↦ f (x + (h : Matrix (Fin Nb) (Fin Nb) ℂ))) 0 := by
    have hy' := (mem_affineSubdifferential_iff.mp hy).2
    rw [TauCeti.mem_subdifferential_iff] at hy' ⊢
    simp only [Submodule.coe_zero, add_zero, sub_zero]
    refine ⟨hy'.1, hy'.2.1, fun h ↦ ?_⟩
    simpa only [B_sub, LinearMap.comp_apply, Submodule.coe_subtype, add_sub_cancel_left] using
      hy'.2.2 (x + (h : Matrix (Fin Nb) (Fin Nb) ℂ))
  have hx_aff : x ∈ affineSpan ℝ {z | f z ≠ ⊤} :=
    subset_affineSpan ℝ _ (intrinsicInterior_subset hx)
  have hxL : x - a ∈ tracelessPotentials Nb := by
    rwa [hspan, AffineSubspace.mem_mk', vsub_eq_sub] at hx_aff
  have hdom : ∀ᶠ h : tracelessPotentials Nb in 𝓝 0,
      f (x + (h : Matrix (Fin Nb) (Fin Nb) ℂ)) ≠ ⊤ := by
    have hev := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hx).2
    have hcont : Continuous
        (fun h : tracelessPotentials Nb ↦ x + (h : Matrix (Fin Nb) (Fin Nb) ℂ)) :=
      continuous_const.add continuous_subtype_val
    filter_upwards [(hcont.tendsto' 0 x (by simp)).eventually hev] with h hh
    apply hh
    rw [hspan, AffineSubspace.mem_mk', vsub_eq_sub]
    have hshift : x + (h : Matrix (Fin Nb) (Fin Nb) ℂ) - a =
        (x - a) + (h : Matrix (Fin Nb) (Fin Nb) ℂ) := by abel
    rw [hshift]
    exact (tracelessPotentials Nb).add_mem hxL h.2
  have hfderiv_eq :
      fderiv ℝ (fun h : tracelessPotentials Nb ↦
          (f (x + (h : Matrix (Fin Nb) (Fin Nb) ℂ))).toReal) 0 =
        potentialFDerivCLM Nb y := by
    ext h
    rw [potentialFDerivCLM_apply]
    exact TauCeti.fderiv_apply_eq_of_mem_subdifferential B_sub hy_sub hdom hd h
  exact hfderiv_eq ▸ hd.hasFDerivAt

end ShiftSubdifferential

/-! ### Section 4: Main Theorem on `v`-Representability and Differentiability -/

private lemma traceInner_comm {Nb : ℕ} (A B : Matrix (Fin Nb) (Fin Nb) ℂ) :
    traceInner A B = traceInner B A := by
  rw [traceInner_apply, traceInner_apply, Matrix.trace_mul_comm]

private lemma openNRepresentable1RDMs_subset_nRepresentable {s : ParticleStatistics} {Nb N : ℕ} :
    openNRepresentable1RDMs s Nb N ⊆ nRepresentable1RDMs s Nb N := by
  intro γ hγ
  cases s with
  | bosonic =>
    rw [mem_openNRepresentable1RDMs_bosonic_iff] at hγ
    exact mem_nRepresentable1RDMs_bosonic_iff.mpr ⟨hγ.1.posSemidef, hγ.2⟩
  | fermionic =>
    rw [mem_openNRepresentable1RDMs_fermionic_iff] at hγ
    exact mem_nRepresentable1RDMs_fermionic_iff.mpr
      ⟨hγ.1.posSemidef, hγ.2.1.posSemidef, hγ.2.2⟩

/-- Conditional main theorem on ensemble `v`-representability and differentiability of the
universal functional: assuming the constrained infimum defining `universalFunctional` is attained
for every `γ ∈ openNRepresentable1RDMs s Nb N`, the open strictly fractional 1RDM set equals
`vRepresentable1RDMs s Nb N H₀ β`, and every `γ ∈ openNRepresentable1RDMs s Nb N` is generated by
a unique traceless Hermitian potential `v`, has singleton affine subdifferential `{-v}`, and
admits Fréchet derivative `potentialFDerivCLM Nb (-v)` along `tracelessPotentials Nb`. -/
theorem main_v_representability_and_differentiability_of_attains
    {s : ParticleStatistics} {Nb N : ℕ}
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hs : (s = .bosonic ∧ 1 ≤ N ∧ 1 ≤ Nb) ∨ (s = .fermionic ∧ 1 ≤ N ∧ N < Nb))
    (hatt : ∀ γ ∈ openNRepresentable1RDMs s Nb N,
      ∃ ρ ∈ densityOperators s Nb N,
        oneRDM ρ = γ ∧ helmholtzFunctional s Nb N H₀ β 0 ρ = universalFunctional s Nb N H₀ β γ) :
    openNRepresentable1RDMs s Nb N = vRepresentable1RDMs s Nb N H₀ β ∧
      ∀ γ ∈ openNRepresentable1RDMs s Nb N,
        ∃! v, v ∈ tracelessPotentials Nb ∧
          gibbsOneRDM s Nb N H₀ β v = γ ∧
          affineSubdifferential (tracelessPotentials Nb) traceInner
            (extendedUniversalFunctional s Nb N H₀ β) γ = {-v} ∧
          HasFDerivAt
            (fun h : tracelessPotentials Nb ↦
              universalFunctional s Nb N H₀ β (γ + (h : Matrix (Fin Nb) (Fin Nb) ℂ)))
            (potentialFDerivCLM Nb (-v)) 0 := by
  have : Nonempty (ConfigIndex s Nb N) := nonempty_configIndex_of_valid hs
  let f := extendedUniversalFunctional s Nb N H₀ β
  let a₀ : Matrix (Fin Nb) (Fin Nb) ℂ := ((N : ℝ) / (Nb : ℝ)) • 1
  have hf : Convex ℝ {p : Matrix (Fin Nb) (Fin Nb) ℂ × ℝ | f p.1 ≤ p.2} :=
    extendedUniversalFunctional_convex_epigraph s Nb N H₀ hβ
  have hbot : ∀ z, f z ≠ ⊥ := extendedUniversalFunctional_ne_bot s Nb N H₀ β
  have hdom : {z | f z ≠ ⊤} = nRepresentable1RDMs s Nb N :=
    setOf_extendedUniversalFunctional_ne_top s Nb N H₀ β
  obtain ⟨hri_sub, hspan_N⟩ := openNRepresentable1RDMs_subset_intrinsicInterior hs
  have hspan : affineSpan ℝ {z | f z ≠ ⊤} = AffineSubspace.mk' a₀ (tracelessPotentials Nb) := by
    rw [hdom]
    exact hspan_N
  have hsubgrad_generates : ∀ γ ∈ openNRepresentable1RDMs s Nb N,
      ∀ y ∈ affineSubdifferential (tracelessPotentials Nb) traceInner f γ,
        -y ∈ tracelessPotentials Nb ∧ gibbsOneRDM s Nb N H₀ β (-y) = γ := by
    intro γ hγ y hy
    obtain ⟨hyL, hy_sub⟩ := mem_affineSubdifferential_iff.mp hy
    let v : Matrix (Fin Nb) (Fin Nb) ℂ := -y
    have hvL : v ∈ tracelessPotentials Nb := (tracelessPotentials Nb).neg_mem hyL
    have hvH : v.IsHermitian := (mem_tracelessPotentials_iff.mp hvL).1
    refine ⟨hvL, ?_⟩
    obtain ⟨ρ₀, hρ₀, hρ₀_γ, hρ₀_val⟩ := hatt γ hγ
    let ρ_v := gibbsDensityOp s Nb N H₀ β v
    have hρ_v : ρ_v ∈ densityOperators s Nb N := gibbsDensityOp_mem_densityOperators hH₀ β hvH
    let γ' := gibbsOneRDM s Nb N H₀ β v
    have hγ' : γ' ∈ nRepresentable1RDMs s Nb N := gibbsOneRDM_mem_nRepresentable1RDMs hH₀ β hvH
    have hγ_N : γ ∈ nRepresentable1RDMs s Nb N := openNRepresentable1RDMs_subset_nRepresentable hγ
    have hfγ : (f γ).toReal = universalFunctional s Nb N H₀ β γ := by
      dsimp only [f]
      rw [extendedUniversalFunctional_of_mem hγ_N, EReal.toReal_coe]
    have hfγ'_ne : f γ' ≠ ⊤ := by
      dsimp only [f]
      rw [extendedUniversalFunctional_of_mem hγ']
      exact EReal.coe_ne_top _
    have hfγ' : (f γ').toReal = universalFunctional s Nb N H₀ β γ' := by
      dsimp only [f]
      rw [extendedUniversalFunctional_of_mem hγ', EReal.toReal_coe]
    have hsub_ineq :=
      TauCeti.toReal_add_le_toReal_of_mem_subdifferential traceInner hy_sub hfγ'_ne
    rw [hfγ, hfγ'] at hsub_ineq
    have hpair : traceInner (γ' - γ) y = traceInner v γ - traceInner v γ' := by
      have hy_neg : y = -v := (neg_neg y).symm
      rw [hy_neg, LinearMap.map_neg, map_sub, LinearMap.sub_apply, traceInner_comm γ' v,
        traceInner_comm γ v]
      ring
    have hF_le : universalFunctional s Nb N H₀ β γ + traceInner v γ ≤
        universalFunctional s Nb N H₀ β γ' + traceInner v γ' := by
      linarith [hsub_ineq, hpair]
    have hΩ_le : helmholtzFunctional s Nb N H₀ β v ρ₀ ≤
        helmholtzFunctional s Nb N H₀ β v ρ_v := by
      calc helmholtzFunctional s Nb N H₀ β v ρ₀
          = helmholtzFunctional s Nb N H₀ β 0 ρ₀ + traceInner (v - 0) (oneRDM ρ₀) :=
            helmholtzFunctional_sub_potential s Nb N H₀ β v 0 ρ₀
        _ = universalFunctional s Nb N H₀ β γ + traceInner v γ := by
            rw [hρ₀_val, sub_zero, hρ₀_γ]
        _ ≤ universalFunctional s Nb N H₀ β γ' + traceInner v γ' := hF_le
        _ ≤ helmholtzFunctional s Nb N H₀ β 0 ρ_v + traceInner (v - 0) (oneRDM ρ_v) := by
            dsimp only [γ', ρ_v]
            rw [gibbsOneRDM_def, sub_zero]
            exact add_le_add_left (universalFunctional_le_helmholtzFunctional s Nb N H₀ β hρ_v) _
        _ = helmholtzFunctional s Nb N H₀ β v ρ_v :=
            (helmholtzFunctional_sub_potential s Nb N H₀ β v 0 ρ_v).symm
    have hΩ_ge : helmholtzFunctional s Nb N H₀ β v ρ_v ≤
        helmholtzFunctional s Nb N H₀ β v ρ₀ :=
      helmholtzFunctional_gibbsDensityOp_le hH₀ hβ hvH hρ₀
    have hρ_eq : ρ₀ = ρ_v :=
      (helmholtzFunctional_eq_iff_eq_gibbsDensityOp hH₀ hβ hvH hρ₀).mp (le_antisymm hΩ_le hΩ_ge)
    dsimp only [ρ_v, v] at hρ_eq
    rw [gibbsOneRDM_def, ← hρ_eq, hρ₀_γ]
  have hmain_pointwise : ∀ γ ∈ openNRepresentable1RDMs s Nb N,
      ∃! v, v ∈ tracelessPotentials Nb ∧
        gibbsOneRDM s Nb N H₀ β v = γ ∧
        affineSubdifferential (tracelessPotentials Nb) traceInner f γ = {-v} ∧
        HasFDerivAt
          (fun h : tracelessPotentials Nb ↦
            universalFunctional s Nb N H₀ β (γ + (h : Matrix (Fin Nb) (Fin Nb) ℂ)))
          (potentialFDerivCLM Nb (-v)) 0 := by
    intro γ hγ
    have hx : γ ∈ intrinsicInterior ℝ {z | f z ≠ ⊤} := by
      rw [hdom]
      exact hri_sub hγ
    obtain ⟨y₀, hy₀⟩ :=
      affineSubdifferential_traceInner_nonempty_of_mem_intrinsicInterior hf hbot hspan hx
    obtain ⟨hv₀L, hv₀_gen⟩ := hsubgrad_generates γ hγ y₀ hy₀
    let v₀ := -y₀
    have hsub_singleton :
        affineSubdifferential (tracelessPotentials Nb) traceInner f γ = {-v₀} := by
      ext y
      rw [Set.mem_singleton_iff]
      constructor
      · intro hy
        obtain ⟨hvL, hv_gen⟩ := hsubgrad_generates γ hγ y hy
        have hneg_eq : -y = v₀ :=
          gibbsOneRDM_injOn_tracelessPotentials hH₀ hβ hs hvL hv₀L (hv_gen.trans hv₀_gen.symm)
        calc y = -(-y) := (neg_neg y).symm
          _ = -v₀ := by rw [hneg_eq]
      · rintro rfl
        simpa only [v₀, neg_neg] using hy₀
    have hexU : ∃! y, y ∈ affineSubdifferential (tracelessPotentials Nb) traceInner f γ := by
      rw [hsub_singleton]
      exact ⟨-v₀, rfl, fun _ hy ↦ hy⟩
    have hd_toReal : DifferentiableAt ℝ
        (fun h : tracelessPotentials Nb ↦
          (f (γ + (h : Matrix (Fin Nb) (Fin Nb) ℂ))).toReal) 0 :=
      (differentiableAt_shift_tracelessPotentials_iff_existsUnique_traceInner
        hf hbot hspan hx).mpr hexU
    have hy₀' : -v₀ ∈ affineSubdifferential (tracelessPotentials Nb) traceInner f γ := by
      rw [hsub_singleton]
      rfl
    have hfderiv_toReal :=
      hasFDerivAt_shift_tracelessPotentials_of_mem_affineSubdifferential
        hspan hx hy₀' hd_toReal
    have hγ_aff : γ ∈ affineSpan ℝ {z | f z ≠ ⊤} :=
      subset_affineSpan ℝ _ (intrinsicInterior_subset hx)
    have hγL : γ - a₀ ∈ tracelessPotentials Nb := by
      rwa [hspan, AffineSubspace.mem_mk', vsub_eq_sub] at hγ_aff
    have hev_dom : ∀ᶠ h : tracelessPotentials Nb in 𝓝 0,
        γ + (h : Matrix (Fin Nb) (Fin Nb) ℂ) ∈ nRepresentable1RDMs s Nb N := by
      have hev_ri := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hx).2
      have hcont : Continuous
          (fun h : tracelessPotentials Nb ↦ γ + (h : Matrix (Fin Nb) (Fin Nb) ℂ)) :=
        continuous_const.add continuous_subtype_val
      have hpull := (hcont.tendsto' 0 γ (by simp)).eventually hev_ri
      filter_upwards [hpull] with h hh
      rw [← hdom]
      apply hh
      rw [hspan, AffineSubspace.mem_mk', vsub_eq_sub]
      have hshift : γ + (h : Matrix (Fin Nb) (Fin Nb) ℂ) - a₀ =
          (γ - a₀) + (h : Matrix (Fin Nb) (Fin Nb) ℂ) := by abel
      rw [hshift]
      exact (tracelessPotentials Nb).add_mem hγL h.2
    have hfderiv_F : HasFDerivAt
        (fun h : tracelessPotentials Nb ↦
          universalFunctional s Nb N H₀ β (γ + (h : Matrix (Fin Nb) (Fin Nb) ℂ)))
        (potentialFDerivCLM Nb (-v₀)) 0 := by
      refine hfderiv_toReal.congr_of_eventuallyEq ?_
      filter_upwards [hev_dom] with h hh
      dsimp only [f]
      rw [extendedUniversalFunctional_of_mem hh, EReal.toReal_coe]
    refine ⟨v₀, ⟨hv₀L, hv₀_gen, hsub_singleton, hfderiv_F⟩, ?_⟩
    rintro v ⟨hvL, hv_gen, _, _⟩
    exact gibbsOneRDM_injOn_tracelessPotentials hH₀ hβ hs hvL hv₀L (hv_gen.trans hv₀_gen.symm)
  refine ⟨Set.Subset.antisymm (fun γ hγ ↦ ?_)
    (vRepresentable1RDMs_subset_openNRepresentable1RDMs hs hH₀ β), hmain_pointwise⟩
  obtain ⟨v, ⟨hvL, hv_gen, _, _⟩, _⟩ := hmain_pointwise γ hγ
  exact mem_vRepresentable1RDMs_iff.mpr
    ⟨openNRepresentable1RDMs_subset_nRepresentable hγ, v, hvL, hv_gen⟩

/-- Unconditional characterization of ensemble `v`-representable 1RDMs: at positive inverse
temperature `β > 0` in the non-degenerate canonical regime, the set of `v`-representable 1RDMs
coincides with the strictly fractional open 1RDM set `openNRepresentable1RDMs s Nb N`. -/
theorem openNRepresentable1RDMs_eq_vRepresentable1RDMs
    {s : ParticleStatistics} {Nb N : ℕ}
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hs : (s = .bosonic ∧ 1 ≤ N ∧ 1 ≤ Nb) ∨ (s = .fermionic ∧ 1 ≤ N ∧ N < Nb)) :
    openNRepresentable1RDMs s Nb N = vRepresentable1RDMs s Nb N H₀ β := by
  refine (main_v_representability_and_differentiability_of_attains hH₀ hβ hs ?_).1
  intro γ hγ
  obtain ⟨ρ₀, hρ₀, hγ_eq, _, hval⟩ :=
    universalFunctional_attains_min_of_mem s Nb N H₀ β
      (openNRepresentable1RDMs_subset_nRepresentable hγ)
  exact ⟨ρ₀, hρ₀, hγ_eq, hval⟩

/-- Unconditional Mermin–Sutter–Giesbertz bijection: at positive inverse temperature `β > 0` in
the non-degenerate canonical regime, `gibbsOneRDM s Nb N H₀ β` is a bijection from
`tracelessPotentials Nb` onto `openNRepresentable1RDMs s Nb N`. -/
theorem gibbsOneRDM_bijOn_openNRepresentable1RDMs
    {s : ParticleStatistics} {Nb N : ℕ}
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hs : (s = .bosonic ∧ 1 ≤ N ∧ 1 ≤ Nb) ∨ (s = .fermionic ∧ 1 ≤ N ∧ N < Nb)) :
    Set.BijOn (gibbsOneRDM s Nb N H₀ β) (tracelessPotentials Nb)
      (openNRepresentable1RDMs s Nb N) := by
  rw [openNRepresentable1RDMs_eq_vRepresentable1RDMs hH₀ hβ hs]
  exact gibbsOneRDM_bijOn_vRepresentable1RDMs hH₀ hβ hs

/-- Unconditional differentiability and exact potential-derivative identity `∂F_{N,±}/∂γ = -v`:
for every strictly fractional 1RDM `γ ∈ openNRepresentable1RDMs s Nb N`, there exists a unique
traceless Hermitian potential `v ∈ tracelessPotentials Nb` generating `γ`, the affine
subdifferential of `extendedUniversalFunctional` at `γ` is `{-v}`, and `universalFunctional` has
Fréchet derivative `potentialFDerivCLM Nb (-v)` along `tracelessPotentials Nb`. -/
theorem universalFunctional_differentiable_and_fderiv_eq_neg_potential
    {s : ParticleStatistics} {Nb N : ℕ}
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hs : (s = .bosonic ∧ 1 ≤ N ∧ 1 ≤ Nb) ∨ (s = .fermionic ∧ 1 ≤ N ∧ N < Nb))
    {γ : Matrix (Fin Nb) (Fin Nb) ℂ} (hγ : γ ∈ openNRepresentable1RDMs s Nb N) :
    ∃! v, v ∈ tracelessPotentials Nb ∧
      gibbsOneRDM s Nb N H₀ β v = γ ∧
      affineSubdifferential (tracelessPotentials Nb) traceInner
        (extendedUniversalFunctional s Nb N H₀ β) γ = {-v} ∧
      HasFDerivAt
        (fun h : tracelessPotentials Nb ↦
          universalFunctional s Nb N H₀ β (γ + (h : Matrix (Fin Nb) (Fin Nb) ℂ)))
        (potentialFDerivCLM Nb (-v)) 0 := by
  refine (main_v_representability_and_differentiability_of_attains hH₀ hβ hs ?_).2 γ hγ
  intro γ' hγ'
  obtain ⟨ρ₀, hρ₀, hγ_eq, _, hval⟩ :=
    universalFunctional_attains_min_of_mem s Nb N H₀ β
      (openNRepresentable1RDMs_subset_nRepresentable hγ')
  exact ⟨ρ₀, hρ₀, hγ_eq, hval⟩

/-- Unconditional Fréchet differentiability of `universalFunctional` along
`tracelessPotentials Nb` at every strictly fractional 1RDM
`γ ∈ openNRepresentable1RDMs s Nb N`. -/
theorem universalFunctional_differentiableAt_tracelessPotentials
    {s : ParticleStatistics} {Nb N : ℕ}
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hs : (s = .bosonic ∧ 1 ≤ N ∧ 1 ≤ Nb) ∨ (s = .fermionic ∧ 1 ≤ N ∧ N < Nb))
    {γ : Matrix (Fin Nb) (Fin Nb) ℂ} (hγ : γ ∈ openNRepresentable1RDMs s Nb N) :
    DifferentiableAt ℝ
      (fun h : tracelessPotentials Nb ↦
        universalFunctional s Nb N H₀ β (γ + (h : Matrix (Fin Nb) (Fin Nb) ℂ))) 0 := by
  obtain ⟨v, ⟨_, _, _, hd⟩, _⟩ :=
    universalFunctional_differentiable_and_fderiv_eq_neg_potential hH₀ hβ hs hγ
  exact hd.differentiableAt

/-- Direct inverse-map derivative formula at `γ_v`: for any traceless Hermitian potential
`v ∈ tracelessPotentials Nb`, the universal functional at `gibbsOneRDM s Nb N H₀ β v` has Fréchet
derivative `potentialFDerivCLM Nb (-v)` along `tracelessPotentials Nb`. -/
theorem hasFDerivAt_universalFunctional_at_gibbsOneRDM
    {s : ParticleStatistics} {Nb N : ℕ}
    {H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hH₀ : H₀.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hs : (s = .bosonic ∧ 1 ≤ N ∧ 1 ≤ Nb) ∨ (s = .fermionic ∧ 1 ≤ N ∧ N < Nb))
    {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v ∈ tracelessPotentials Nb) :
    HasFDerivAt
      (fun h : tracelessPotentials Nb ↦
        universalFunctional s Nb N H₀ β
          (gibbsOneRDM s Nb N H₀ β v + (h : Matrix (Fin Nb) (Fin Nb) ℂ)))
      (potentialFDerivCLM Nb (-v)) 0 := by
  have hvH : v.IsHermitian := (mem_tracelessPotentials_iff.mp hv).1
  have hγ : gibbsOneRDM s Nb N H₀ β v ∈ openNRepresentable1RDMs s Nb N :=
    gibbsOneRDM_mem_openNRepresentable1RDMs hs hH₀ β hvH
  obtain ⟨w, ⟨hwL, hw_gen, _, hd⟩, _⟩ :=
    universalFunctional_differentiable_and_fderiv_eq_neg_potential hH₀ hβ hs hγ
  have hwv : w = v := gibbsOneRDM_injOn_tracelessPotentials hH₀ hβ hs hwL hv hw_gen
  rwa [hwv] at hd

/-! ### Section 5: Boundary/Trace Counterexamples and Concrete Interacting Witnesses -/

private lemma sqrt_concave_ineq {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  have hdiff : 0 ≤ a * b * (Real.sqrt x - Real.sqrt y) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  calc (a * Real.sqrt x + b * Real.sqrt y) ^ 2
      ≤ (a * Real.sqrt x + b * Real.sqrt y) ^ 2 +
          a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := le_add_of_nonneg_right hdiff
    _ = (a + b) * (a * Real.sqrt x ^ 2 + b * Real.sqrt y ^ 2) := by ring
    _ = a * x + b * y := by rw [hab, one_mul, hsx, hsy]

private lemma re_entry_zero_nonneg_of_posSemidef {γ : Matrix (Fin 2) (Fin 2) ℂ}
    (hγ : γ.PosSemidef) : 0 ≤ RCLike.re (γ 0 0) := by
  let e₀ : Fin 2 → ℂ := ![1, 0]
  have hdot := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hγ).2 e₀
  have hval : star e₀ ⬝ᵥ (γ *ᵥ e₀) = γ 0 0 := by
    simp [e₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  rw [hval, Complex.le_def] at hdot
  simpa only [RCLike.re_eq_complex_re, Complex.zero_re] using hdot.1

/-- Boundary counterexample for affine subdifferentials on `Matrix (Fin 2) (Fin 2) ℂ`: the proper
convex function `f(γ) = -√(Re γ₀₀)` on `M = nRepresentable1RDMs .bosonic 2 1` (`⊤` outside `M`)
satisfies epigraph convexity, `∀ z, f z ≠ ⊥`, `{z | f z ≠ ⊤} = M`, and
`affineSpan ℝ {z | f z ≠ ⊤} = (1 / 2) • 1 + tracelessPotentials 2`, yet at the boundary 1RDM
`γ₀ = diag(0, 1) ∈ M` its affine subdifferential along `tracelessPotentials 2` is empty. -/
theorem affineSubdifferential_boundary_empty_counterexample :
    let M : Set (Matrix (Fin 2) (Fin 2) ℂ) := nRepresentable1RDMs .bosonic 2 1
    let f : Matrix (Fin 2) (Fin 2) ℂ → EReal := fun γ ↦
      @ite _ (γ ∈ M) (Classical.propDecidable _)
        ((-Real.sqrt (RCLike.re (γ 0 0)) : ℝ) : EReal) ⊤
    let γ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(0 : ℂ), 1]
    Convex ℝ {p : Matrix (Fin 2) (Fin 2) ℂ × ℝ | f p.1 ≤ p.2} ∧
      (∀ z, f z ≠ ⊥) ∧
      {z | f z ≠ ⊤} = M ∧
      affineSpan ℝ {z | f z ≠ ⊤} =
        AffineSubspace.mk' (((1 : ℝ) / (2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (tracelessPotentials 2) ∧
      γ₀ ∈ {z | f z ≠ ⊤} ∧
      affineSubdifferential (tracelessPotentials 2) traceInner f γ₀ = ∅ := by
  classical
  dsimp only
  let M : Set (Matrix (Fin 2) (Fin 2) ℂ) := nRepresentable1RDMs .bosonic 2 1
  let f : Matrix (Fin 2) (Fin 2) ℂ → EReal := fun γ ↦
    if γ ∈ M then ((-Real.sqrt (RCLike.re (γ 0 0)) : ℝ) : EReal) else ⊤
  let γ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(0 : ℂ), 1]
  have hbot : ∀ z, f z ≠ ⊥ := by
    intro z
    dsimp only [f]
    split_ifs
    · exact EReal.coe_ne_bot _
    · exact top_ne_bot
  have hdom : {z | f z ≠ ⊤} = M := by
    ext z
    dsimp only [f]
    rw [Set.mem_ofPred_eq]
    by_cases hz : z ∈ M
    · simp [hz]
    · simp [hz]
  have hconv : Convex ℝ {p : Matrix (Fin 2) (Fin 2) ℂ × ℝ | f p.1 ≤ p.2} := by
    rintro ⟨γ₁, r₁⟩ h₁ ⟨γ₂, r₂⟩ h₂ a b ha hb hab
    rw [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    have hγ₁ : γ₁ ∈ M := by
      by_contra hnot
      dsimp only [f] at h₁
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim] at h₁
      exact EReal.coe_ne_top r₁ (top_le_iff.mp h₁)
    have hγ₂ : γ₂ ∈ M := by
      by_contra hnot
      dsimp only [f] at h₂
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim] at h₂
      exact EReal.coe_ne_top r₂ (top_le_iff.mp h₂)
    have hr₁ : -Real.sqrt (RCLike.re (γ₁ 0 0)) ≤ r₁ := by
      dsimp only [f] at h₁
      rw [ite_eq_left_iff.mpr fun h ↦ (h hγ₁).elim, EReal.coe_le_coe_iff] at h₁
      exact h₁
    have hr₂ : -Real.sqrt (RCLike.re (γ₂ 0 0)) ≤ r₂ := by
      dsimp only [f] at h₂
      rw [ite_eq_left_iff.mpr fun h ↦ (h hγ₂).elim, EReal.coe_le_coe_iff] at h₂
      exact h₂
    have hγ_comb : a • γ₁ + b • γ₂ ∈ M :=
      nRepresentable1RDMs_convex .bosonic 2 1 hγ₁ hγ₂ ha hb hab
    change f (a • γ₁ + b • γ₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
    dsimp only [f]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hγ_comb).elim, EReal.coe_le_coe_iff]
    have hx₁ : 0 ≤ RCLike.re (γ₁ 0 0) :=
      re_entry_zero_nonneg_of_posSemidef (mem_nRepresentable1RDMs_bosonic_iff.mp hγ₁).1
    have hx₂ : 0 ≤ RCLike.re (γ₂ 0 0) :=
      re_entry_zero_nonneg_of_posSemidef (mem_nRepresentable1RDMs_bosonic_iff.mp hγ₂).1
    have hre_comb : RCLike.re ((a • γ₁ + b • γ₂) 0 0) =
        a * RCLike.re (γ₁ 0 0) + b * RCLike.re (γ₂ 0 0) := by
      simp [Matrix.add_apply, Matrix.smul_apply]
    rw [hre_comb]
    have hsq := sqrt_concave_ineq hx₁ hx₂ ha hb hab
    nlinarith
  have hspan : affineSpan ℝ {z | f z ≠ ⊤} =
      AffineSubspace.mk' (((1 : ℝ) / (2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (tracelessPotentials 2) := by
    rw [hdom]
    have hs_valid : (.bosonic = ParticleStatistics.bosonic ∧ 1 ≤ 1 ∧ 1 ≤ 2) ∨
        (.bosonic = ParticleStatistics.fermionic ∧ 1 ≤ 1 ∧ 1 < 2) :=
      Or.inl ⟨rfl, le_rfl, by omega⟩
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      (openNRepresentable1RDMs_subset_intrinsicInterior hs_valid).2
  have hγ₀_mem : γ₀ ∈ M := by
    rw [mem_nRepresentable1RDMs_bosonic_iff]
    refine ⟨Matrix.PosSemidef.diagonal fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp
    · simp [γ₀, Matrix.trace, Fin.sum_univ_two]
  refine ⟨hconv, hbot, hdom, hspan, hdom ▸ hγ₀_mem, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨_, hy_sub⟩ := mem_affineSubdifferential_iff.mp hy
  let c : ℝ := RCLike.re (y 0 0) - RCLike.re (y 1 1)
  let K : ℝ := max 1 (-c)
  have hK_ge_one : 1 ≤ K := le_max_left 1 (-c)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge_one
  have hneg_c_le : -c ≤ K := le_max_right 1 (-c)
  let ε : ℝ := 1 / (4 * K ^ 2)
  have hε_pos : 0 < ε := by positivity
  have hε_le_one : ε ≤ 1 := by
    have h4 : (1 : ℝ) ≤ 4 * K ^ 2 := by nlinarith
    exact div_le_one_of_le₀ h4 (by positivity)
  let γ_ε : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(ε : ℂ), ((1 - ε : ℝ) : ℂ)]
  have hγ_ε_mem : γ_ε ∈ M := by
    rw [mem_nRepresentable1RDMs_bosonic_iff]
    refine ⟨Matrix.PosSemidef.diagonal fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simpa [Complex.le_def] using hε_pos.le
      · simpa [Complex.le_def] using sub_nonneg.mpr hε_le_one
    · simp [γ_ε, Matrix.trace, Fin.sum_univ_two]
  have hf_γ₀ : (f γ₀).toReal = 0 := by
    dsimp only [f]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hγ₀_mem).elim]
    simp [γ₀]
  have hf_γ_ε_ne : f γ_ε ≠ ⊤ := by
    dsimp only [f]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hγ_ε_mem).elim]
    exact EReal.coe_ne_top _
  have hf_γ_ε : (f γ_ε).toReal = -Real.sqrt ε := by
    dsimp only [f]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hγ_ε_mem).elim, EReal.toReal_coe]
    simp [γ_ε]
  have hsub_diag : γ_ε - γ₀ = Matrix.diagonal ![(ε : ℂ), -(ε : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [γ_ε, γ₀]
  have hpair : traceInner (γ_ε - γ₀) y = ε * c := by
    rw [traceInner_apply, hsub_diag]
    simp [c, Matrix.trace, Fin.sum_univ_two]
    ring
  have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential traceInner hy_sub hf_γ_ε_ne
  rw [hf_γ₀, hf_γ_ε, hpair, zero_add] at hineq
  have hsqrt_le : Real.sqrt ε ≤ ε * K := by
    calc Real.sqrt ε ≤ -(ε * c) := by linarith
      _ = ε * (-c) := by ring
      _ ≤ ε * K := mul_le_mul_of_nonneg_left hneg_c_le hε_pos.le
  have hsqrt_val : Real.sqrt ε = 1 / (2 * K) := by
    have hsq : (2 * K) ^ 2 = 4 * K ^ 2 := by ring
    rw [show ε = 1 / (2 * K) ^ 2 by rw [hsq], Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt_val] at hsqrt_le
  have h2K : (0 : ℝ) < 4 * K ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hsqrt_le h2K.le
  have hL : 1 / (2 * K) * (4 * K ^ 2) = 2 * K := by
    field_simp [hK_pos.ne']
    ring
  have hR : ε * K * (4 * K ^ 2) = K := by
    dsimp only [ε]
    field_simp [hK_pos.ne']
  linarith [hmul, hL, hR, hK_pos]

/-- Trace-constraint counterexample for strictly fractional 1RDMs at `Nb = 3, N = 2`: for both
bosonic and fermionic statistics, the positive-definite matrix `γ = (1 / 2) • 1` satisfies
`γ.IsHermitian`, `γ > 0`, and `γ - γ^2 > 0`, yet fails `tr(γ) = 2` and therefore lies in neither
`nRepresentable1RDMs s 3 2` nor `vRepresentable1RDMs s 3 2 H₀ β`. -/
theorem openNRepresentable1RDMs_trace_constraint_counterexample (s : ParticleStatistics)
    (H₀ : Matrix (ConfigIndex s 3 2) (ConfigIndex s 3 2) ℂ) (β : ℝ) :
    let γ : Matrix (Fin 3) (Fin 3) ℂ := (1 / 2 : ℝ) • 1
    γ.IsHermitian ∧ γ.PosDef ∧ (γ - γ ^ 2).PosDef ∧
      γ ∉ nRepresentable1RDMs s 3 2 ∧ γ ∉ vRepresentable1RDMs s 3 2 H₀ β := by
  dsimp only
  let γ : Matrix (Fin 3) (Fin 3) ℂ := (1 / 2 : ℝ) • 1
  have hH : γ.IsHermitian := Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)
  have hpd : γ.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hsub_eq : γ - γ ^ 2 = (1 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    dsimp only [γ]
    rw [sq, smul_mul_smul_comm, one_mul, ← sub_smul]
    norm_num
  have hsub_pd : (γ - γ ^ 2).PosDef := by
    rw [hsub_eq]
    exact Matrix.PosDef.one.smul (by norm_num)
  have htr_ne : γ.trace ≠ (2 : ℂ) := by
    intro htr
    have hre := congr_arg Complex.re htr
    simp [γ, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at hre
    norm_num at hre
  have hnotN : γ ∉ nRepresentable1RDMs s 3 2 := by
    intro hmem
    cases s with
    | bosonic => exact htr_ne (mem_nRepresentable1RDMs_bosonic_iff.mp hmem).2
    | fermionic => exact htr_ne (mem_nRepresentable1RDMs_fermionic_iff.mp hmem).2.2
  have hnotV : γ ∉ vRepresentable1RDMs s 3 2 H₀ β := fun hmem ↦
    hnotN (mem_vRepresentable1RDMs_iff.mp hmem).1
  exact ⟨hH, hpd, hsub_pd, hnotN, hnotV⟩

private def config01 (s : ParticleStatistics) : ConfigIndex s 3 2 :=
  have hstrict : StrictMono (![(0 : Fin 3), 1]) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  match s with
  | .bosonic => ⟨![0, 1], hstrict.monotone⟩
  | .fermionic => ⟨![0, 1], hstrict⟩

private def config12 (s : ParticleStatistics) : ConfigIndex s 3 2 :=
  have hstrict : StrictMono (![(1 : Fin 3), 2]) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  match s with
  | .bosonic => ⟨![1, 2], hstrict.monotone⟩
  | .fermionic => ⟨![1, 2], hstrict⟩

private lemma configTuple_config01 (s : ParticleStatistics) :
    configTuple (config01 s) = ![(0 : Fin 3), 1] := by
  cases s with
  | bosonic => exact configTuple_bosonic (config01 .bosonic)
  | fermionic => exact configTuple_fermionic (config01 .fermionic)

private lemma configTuple_config12 (s : ParticleStatistics) :
    configTuple (config12 s) = ![(1 : Fin 3), 2] := by
  cases s with
  | bosonic => exact configTuple_bosonic (config12 .bosonic)
  | fermionic => exact configTuple_fermionic (config12 .fermionic)

/-- Concrete interacting `Nb = 3, N = 2` witness at `β = 1` for both bosonic and fermionic
statistics: there exist a non-zero, non-scalar Hermitian two-body interaction operator `H₀` and a
non-zero traceless Hermitian potential `v = diag(1, -1, 0) ∈ tracelessPotentials 3` such that
`gibbsOneRDM s 3 2 H₀ 1 v` lies in `openNRepresentable1RDMs s 3 2`, differs from the unperturbed
equilibrium 1RDM `gibbsOneRDM s 3 2 H₀ 1 0`, and has exact Fréchet derivative
`potentialFDerivCLM 3 (-v)` along `tracelessPotentials 3`. -/
theorem intended_domain_interacting_nonvacuity (s : ParticleStatistics) :
    ∃ (H₀ : Matrix (ConfigIndex s 3 2) (ConfigIndex s 3 2) ℂ)
      (v : Matrix (Fin 3) (Fin 3) ℂ),
      H₀.IsHermitian ∧ H₀ ≠ 0 ∧ (¬ ∃ c : ℂ, H₀ = c • 1) ∧
      v ∈ tracelessPotentials 3 ∧ v ≠ 0 ∧
      gibbsOneRDM s 3 2 H₀ 1 v ∈ openNRepresentable1RDMs s 3 2 ∧
      gibbsOneRDM s 3 2 H₀ 1 v ≠ gibbsOneRDM s 3 2 H₀ 1 0 ∧
      HasFDerivAt
        (fun h : tracelessPotentials 3 ↦
          universalFunctional s 3 2 H₀ 1
            (gibbsOneRDM s 3 2 H₀ 1 v + (h : Matrix (Fin 3) (Fin 3) ℂ)))
        (potentialFDerivCLM 3 (-v)) 0 := by
  let H₀ : Matrix (ConfigIndex s 3 2) (ConfigIndex s 3 2) ℂ :=
    Matrix.diagonal fun I ↦
      if configTuple I 0 = 0 ∧ configTuple I 1 = 1 then (1 : ℂ) else 0
  let v : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(1 : ℂ), -1, 0]
  have hs : (s = .bosonic ∧ 1 ≤ 2 ∧ 1 ≤ 3) ∨ (s = .fermionic ∧ 1 ≤ 2 ∧ 2 < 3) := by
    cases s with
    | bosonic => exact Or.inl ⟨rfl, by omega, by omega⟩
    | fermionic => exact Or.inr ⟨rfl, by omega, by omega⟩
  have hH₀ : H₀.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro I
    split_ifs <;> simp [IsSelfAdjoint]
  have hH₀_01 : H₀ (config01 s) (config01 s) = 1 := by
    simp [H₀, configTuple_config01]
  have hH₀_12 : H₀ (config12 s) (config12 s) = 0 := by
    simp [H₀, configTuple_config12]
  have hH₀_ne : H₀ ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun M ↦ M (config01 s) (config01 s)) h0
    rw [hH₀_01, Matrix.zero_apply] at h1
    exact one_ne_zero h1
  have hH₀_nonscalar : ¬ ∃ c : ℂ, H₀ = c • 1 := by
    rintro ⟨c, hc⟩
    have hc1 := congr_arg (fun M ↦ M (config01 s) (config01 s)) hc
    have hc0 := congr_arg (fun M ↦ M (config12 s) (config12 s)) hc
    rw [hH₀_01, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hc1
    rw [hH₀_12, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hc0
    exact one_ne_zero (hc1.trans hc0.symm)
  have hv_mem : v ∈ tracelessPotentials 3 := by
    rw [mem_tracelessPotentials_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.isHermitian_diagonal_iff]
      intro i
      fin_cases i <;> simp [IsSelfAdjoint]
    · simp [v, Matrix.trace, Fin.sum_univ_three]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) hv0
    simp [v] at h1
  have hγ_open : gibbsOneRDM s 3 2 H₀ 1 v ∈ openNRepresentable1RDMs s 3 2 :=
    gibbsOneRDM_mem_openNRepresentable1RDMs hs hH₀ 1 (mem_tracelessPotentials_iff.mp hv_mem).1
  have hγ_ne : gibbsOneRDM s 3 2 H₀ 1 v ≠ gibbsOneRDM s 3 2 H₀ 1 0 := by
    intro heq
    exact hv_ne (gibbsOneRDM_injOn_tracelessPotentials hH₀ zero_lt_one hs
      hv_mem (tracelessPotentials 3).zero_mem heq)
  have hfderiv := hasFDerivAt_universalFunctional_at_gibbsOneRDM hH₀ zero_lt_one hs hv_mem
  exact ⟨H₀, v, hH₀, hH₀_ne, hH₀_nonscalar, hv_mem, hv_ne, hγ_open, hγ_ne, hfderiv⟩

end Papers.arxiv_2209_11663
