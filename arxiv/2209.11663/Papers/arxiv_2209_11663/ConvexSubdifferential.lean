module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarina M. Sutter, Klaas J. H. Giesbertz,
   "One-body reduced density-matrix functional theory for the canonical ensemble",
   arXiv:2209.11663 (v1), https://arxiv.org/abs/2209.11663, DOI:
   https://doi.org/10.1103/PhysRevA.107.022210. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2209_11663.Defs

import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Relative-Interior Subdifferentials, 1RDM Geometry, and Attainment of Infima

This module establishes the convex-analytic, geometric, topological, and compactness foundations
for canonical-ensemble one-body reduced density-matrix functional theory (1RDMFT) under standard
Lean axioms, following Sutter and Giesbertz (`arXiv:2209.11663v1`, Section V).

## Main declarations

- `affineSubdifferential`, `affineSubdifferential_nonempty_of_mem_intrinsicInterior`,
  `differentiableAt_affine_iff_subsingleton_affineSubdifferential`,
  `hasGradientAt_affine_of_mem_affineSubdifferential`,
  `affineSubdifferential_traceInner_nonempty_of_mem_intrinsicInterior`,
  `differentiableAt_tracelessPotentials_iff_subsingleton_traceInner`,
  `fderiv_tracelessPotentials_eq_traceInner_of_mem_affineSubdifferential`: the subspace-restricted
  subdifferential `∂_L f(x) = ∂f(x) ∩ L`, its nonemptiness at every relative-interior point of the
  effective domain, and the equivalence between Fréchet differentiability along `L` and uniqueness
  of the affine subgradient (both on general finite-dimensional Hilbert spaces and specialized to
  `tracelessPotentials Nb` under `traceInner`).
- `nRepresentable1RDMs_convex`, `nRepresentable1RDMs_subset_affine`,
  `openNRepresentable1RDMs_subset_intrinsicInterior`,
  `openNRepresentable1RDMs_eq_intrinsicInterior`,
  `figure1_bosonic_fermionic_simplex_witness`: convexity, affine-hull identification
  `a + 𝒱` with `a = (N / Nb) • 1`, exact relative-interior identity `𝒩_{N,±} = ri(𝒩̄_{N,±})`, and
  the concrete `Nb = 3, N = 2` bosonic/fermionic occupation simplex geometry.
- `energyFunctional_lipschitz`, `entropyFunctional_continuousOn_isHermitian`,
  `helmholtzFunctional_continuousOn_densityOperators`, `isCompact_densityOperators`,
  `isCompact_oneRDM_fiber`, `compact_metric_attains_min_max`, `helmholtzFunctional_attains_min`,
  `universalFunctional_attains_min`: Lipschitz continuity of the energy functional, continuity of
  the von Neumann entropy and Helmholtz functional, compactness of `𝒫̄_{N,±}` and its 1RDM fibers,
  and attainment of the infima in the Helmholtz and universal functionals.

## Source correspondence

- `CanonicalRDMFT.tex` (`arXiv:2209.11663v1`, Section V):
  - Theorem V.1 (, lines 472–482):
    `affineSubdifferential`, `affineSubdifferential_nonempty_of_mem_intrinsicInterior`,
    `differentiableAt_affine_iff_subsingleton_affineSubdifferential`,
    `hasGradientAt_affine_of_mem_affineSubdifferential`,
    `affineSubdifferential_traceInner_nonempty_of_mem_intrinsicInterior`,
    `differentiableAt_tracelessPotentials_iff_subsingleton_traceInner`,
    `fderiv_tracelessPotentials_eq_traceInner_of_mem_affineSubdifferential`.
  - Figure 1 & affine-hull / relative-interior geometry (,
    lines 484–533): `nRepresentable1RDMs_convex`, `nRepresentable1RDMs_subset_affine`,
    `openNRepresentable1RDMs_subset_intrinsicInterior`,
    `openNRepresentable1RDMs_eq_intrinsicInterior`,
    `figure1_bosonic_fermionic_simplex_witness`.
  - Propositions V.3–V.4, Theorem V.5 & Corollary 3 (lines 554–577):
    `energyFunctional_lipschitz`, `entropyFunctional_continuousOn_isHermitian`,
    `helmholtzFunctional_continuousOn_densityOperators`, `isCompact_densityOperators`,
    `isCompact_oneRDM_fiber`, `compact_metric_attains_min_max`,
    `helmholtzFunctional_attains_min`, `universalFunctional_attains_min`.

## Formalization Notes

- Theorem V.1 in `arXiv:2209.11663v1` (lines 472–482) states subdifferential nonemptiness and the
  differentiability characterization for an arbitrary point `x ∈ M` of the effective domain,
  omitting the standard relative-interior hypothesis `x ∈ intrinsicInterior ℝ M` (on boundary
  points of `M`, e.g. `f(x) = -√x` on `[0, 1]` at `x = 0`, `∂_L f(x)` can be empty). In the
  paper's application to `F_{N,±}`, Theorem V.1 is invoked exclusively at points of
  `openNRepresentable1RDMs s Nb N`, which equals `intrinsicInterior ℝ (nRepresentable1RDMs
  s Nb N)` by `openNRepresentable1RDMs_eq_intrinsicInterior`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexOrder ContDiff InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2209_11663

/-! ### Section 1: Affine-Subspace Subdifferentials and Differentiability -/

/-- The affine-subspace subdifferential `∂_L f(x) = ∂f(x) ∩ L` of an extended-real function
`f : E → EReal` at `x : E` with respect to a subspace `L : Submodule ℝ E` and bilinear pairing
`B`. -/
def affineSubdifferential {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Submodule ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (f : E → EReal) (x : E) : Set E :=
  {y ∈ L | y ∈ TauCeti.subdifferential B f x}

/-- Unfolded set-builder form of `affineSubdifferential`. -/
theorem affineSubdifferential_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Submodule ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (f : E → EReal) (x : E) :
    affineSubdifferential L B f x = {y ∈ L | y ∈ TauCeti.subdifferential B f x} := by
  rw [affineSubdifferential]

/-- Membership in `affineSubdifferential L B f x` holds iff `y ∈ L` and `y` is a `B`-subgradient
of `f` at `x`. -/
@[simp, grind =]
theorem mem_affineSubdifferential_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : Submodule ℝ E} {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {f : E → EReal} {x y : E} :
    y ∈ affineSubdifferential L B f x ↔ y ∈ L ∧ y ∈ TauCeti.subdifferential B f x := by
  rw [affineSubdifferential_def, mem_ofPred_eq]

section AffineSubdifferentialHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sub_mem_of_mem_intrinsicInterior {f : E → EReal} {L : Submodule ℝ E} {a x : E}
    (hspan : affineSpan ℝ {z : E | f z ≠ ⊤} = AffineSubspace.mk' a L)
    (hx : x ∈ intrinsicInterior ℝ {z : E | f z ≠ ⊤}) : x - a ∈ L := by
  have hx_aff : x ∈ AffineSubspace.mk' a L :=
    hspan ▸ subset_affineSpan ℝ {z : E | f z ≠ ⊤} (intrinsicInterior_subset hx)
  simpa only [AffineSubspace.mem_mk', vsub_eq_sub] using hx_aff

private lemma convex_epigraph_affine_restrict {f : E → EReal} {L : Submodule ℝ E} {a : E}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) :
    Convex ℝ {p : L × ℝ | f (a + (p.1 : E)) ≤ p.2} := by
  let φ : L × ℝ →ᵃ[ℝ] E × ℝ :=
    ((AffineMap.const ℝ L a + L.subtype.toAffineMap).comp
      (LinearMap.fst ℝ L ℝ).toAffineMap).prod (LinearMap.snd ℝ L ℝ).toAffineMap
  convert hf.affine_preimage φ using 1
  ext ⟨u, r⟩
  simp [φ]

private lemma mem_interior_affine_restrict_of_mem_intrinsicInterior {f : E → EReal}
    {L : Submodule ℝ E} {a x : E}
    (hspan : affineSpan ℝ {z : E | f z ≠ ⊤} = AffineSubspace.mk' a L)
    (hx : x ∈ intrinsicInterior ℝ {z : E | f z ≠ ⊤}) (hxL : x - a ∈ L) :
    (⟨x - a, hxL⟩ : L) ∈ interior {u : L | f (a + (u : E)) ≠ ⊤} := by
  rw [mem_interior_iff_mem_nhds]
  have hev := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hx).2
  have hcont : Continuous (fun u : L ↦ a + (u : E)) :=
    continuous_const.add continuous_subtype_val
  have hu₀ : a + ((⟨x - a, hxL⟩ : L) : E) = x := add_sub_cancel a x
  have hpre : ∀ᶠ u : L in 𝓝 ⟨x - a, hxL⟩,
      a + (u : E) ∈ affineSpan ℝ {z : E | f z ≠ ⊤} → f (a + (u : E)) ≠ ⊤ :=
    (hcont.tendsto' ⟨x - a, hxL⟩ x hu₀).eventually hev
  filter_upwards [hpre] with u hu
  apply hu
  rw [hspan, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
  exact u.2

private lemma mem_affineSubdifferential_iff_mem_subdifferential_restrict {f : E → EReal}
    {L : Submodule ℝ E} {a x : E}
    (hspan : affineSpan ℝ {z : E | f z ≠ ⊤} = AffineSubspace.mk' a L)
    (hxL : x - a ∈ L) (v : L) :
    (v : E) ∈ affineSubdifferential L (innerₗ E) f x ↔
      v ∈ TauCeti.subdifferential (innerₗ L) (fun u : L ↦ f (a + (u : E))) ⟨x - a, hxL⟩ := by
  have hu₀ : a + ((⟨x - a, hxL⟩ : L) : E) = x := add_sub_cancel a x
  rw [mem_affineSubdifferential_iff, and_iff_right v.2, TauCeti.mem_subdifferential_iff,
    TauCeti.mem_subdifferential_iff, hu₀]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h u ↦ ?_, fun h x' ↦ ?_⟩
  · have hsub : a + (u : E) - x = ((u - ⟨x - a, hxL⟩ : L) : E) := by
      simp only [Submodule.coe_sub]
      abel
    have hinn : innerₗ L (u - ⟨x - a, hxL⟩) v = innerₗ E (a + (u : E) - x) (v : E) := by
      rw [hsub, innerₗ_apply_apply, innerₗ_apply_apply, Submodule.coe_inner]
    rw [hinn]
    exact h (a + (u : E))
  · rcases eq_or_ne (f x') ⊤ with hx' | hx'
    · rw [hx']
      exact le_top
    · have hx'L : x' - a ∈ L := by
        have hx'_aff : x' ∈ AffineSubspace.mk' a L :=
          hspan ▸ subset_affineSpan ℝ {z : E | f z ≠ ⊤} hx'
        simpa only [AffineSubspace.mem_mk', vsub_eq_sub] using hx'_aff
      let u : L := ⟨x' - a, hx'L⟩
      have hu : a + (u : E) = x' := add_sub_cancel a x'
      have hsub : x' - x = ((u - ⟨x - a, hxL⟩ : L) : E) := by
        simp only [u, Submodule.coe_sub]
        abel
      have hinn : innerₗ E (x' - x) (v : E) = innerₗ L (u - ⟨x - a, hxL⟩) v := by
        rw [hsub, innerₗ_apply_apply, innerₗ_apply_apply, Submodule.coe_inner]
      rw [hinn, ← hu]
      exact h u

private lemma affineSubdifferential_eq_image_subdifferential_restrict {f : E → EReal}
    {L : Submodule ℝ E} {a x : E}
    (hspan : affineSpan ℝ {z : E | f z ≠ ⊤} = AffineSubspace.mk' a L) (hxL : x - a ∈ L) :
    affineSubdifferential L (innerₗ E) f x =
      Subtype.val ''
        TauCeti.subdifferential (innerₗ L) (fun u : L ↦ f (a + (u : E))) ⟨x - a, hxL⟩ := by
  ext y
  constructor
  · intro hy
    have hyL : y ∈ L := (mem_affineSubdifferential_iff.mp hy).1
    refine ⟨⟨y, hyL⟩, ?_, rfl⟩
    exact (mem_affineSubdifferential_iff_mem_subdifferential_restrict hspan hxL ⟨y, hyL⟩).mp hy
  · rintro ⟨v, hv, rfl⟩
    exact (mem_affineSubdifferential_iff_mem_subdifferential_restrict hspan hxL v).mpr hv

end AffineSubdifferentialHelpers

section AffineSubdifferentialTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real inner product space `E`, if a convex function `f : E → EReal`
never takes the value `⊥` and has effective domain `M = {z | f z ≠ ⊤}` with affine span
`a + L`, then at every relative-interior point `x ∈ intrinsicInterior ℝ M` the affine-subspace
subdifferential `∂_L f(x)` is nonempty. -/
theorem affineSubdifferential_nonempty_of_mem_intrinsicInterior {f : E → EReal}
    {L : Submodule ℝ E} {a x : E}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ z, f z ≠ ⊥)
    (hspan : affineSpan ℝ {z : E | f z ≠ ⊤} = AffineSubspace.mk' a L)
    (hx : x ∈ intrinsicInterior ℝ {z : E | f z ≠ ⊤}) :
    (affineSubdifferential L (innerₗ E) f x).Nonempty := by
  have hxL : x - a ∈ L := sub_mem_of_mem_intrinsicInterior hspan hx
  rw [affineSubdifferential_eq_image_subdifferential_restrict hspan hxL]
  refine Nonempty.image Subtype.val ?_
  exact TauCeti.nonempty_subdifferential_of_mem_interior
    (f := fun u : L ↦ f (a + (u : E)))
    (convex_epigraph_affine_restrict hf) (fun u ↦ hbot (a + (u : E)))
    (mem_interior_affine_restrict_of_mem_intrinsicInterior hspan hx hxL)

/-- At a relative-interior point `x` of the effective domain where the affine restriction
`u : L ↦ (f (a + u)).toReal` is differentiable, every `y ∈ ∂_L f(x)` is its gradient along `L`. -/
theorem hasGradientAt_affine_of_mem_affineSubdifferential {f : E → EReal}
    {L : Submodule ℝ E} {a x y : E}
    (hspan : affineSpan ℝ {z : E | f z ≠ ⊤} = AffineSubspace.mk' a L)
    (hx : x ∈ intrinsicInterior ℝ {z : E | f z ≠ ⊤}) (hxL : x - a ∈ L)
    (hy : y ∈ affineSubdifferential L (innerₗ E) f x)
    (hd : DifferentiableAt ℝ (fun u : L ↦ (f (a + (u : E))).toReal) ⟨x - a, hxL⟩) :
    HasGradientAt (fun u : L ↦ (f (a + (u : E))).toReal)
      ⟨y, (mem_affineSubdifferential_iff.mp hy).1⟩ ⟨x - a, hxL⟩ := by
  let yL : L := ⟨y, (mem_affineSubdifferential_iff.mp hy).1⟩
  have hv : yL ∈ TauCeti.subdifferential (innerₗ L) (fun u : L ↦ f (a + (u : E))) ⟨x - a, hxL⟩ :=
    (mem_affineSubdifferential_iff_mem_subdifferential_restrict hspan hxL yL).mp hy
  have hint := mem_interior_affine_restrict_of_mem_intrinsicInterior hspan hx hxL
  exact TauCeti.hasGradientAt_toReal_of_mem_subdifferential hv
    (mem_interior_iff_mem_nhds.mp hint) hd

/-- On a finite-dimensional real inner product space `E`, at a relative-interior point
`x ∈ intrinsicInterior ℝ {z | f z ≠ ⊤}` of a proper convex function `f : E → EReal` with affine
span `a + L`, the restricted function `u : L ↦ (f (a + u)).toReal` is differentiable at
`⟨x - a, hxL⟩` if and only if the affine-subspace subdifferential `∂_L f(x)` contains at most
one element (hence a unique element, equal to the gradient). -/
theorem differentiableAt_affine_iff_subsingleton_affineSubdifferential {f : E → EReal}
    {L : Submodule ℝ E} {a x : E}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ z, f z ≠ ⊥)
    (hspan : affineSpan ℝ {z : E | f z ≠ ⊤} = AffineSubspace.mk' a L)
    (hx : x ∈ intrinsicInterior ℝ {z : E | f z ≠ ⊤}) (hxL : x - a ∈ L) :
    DifferentiableAt ℝ (fun u : L ↦ (f (a + (u : E))).toReal) ⟨x - a, hxL⟩ ↔
      (affineSubdifferential L (innerₗ E) f x).Subsingleton := by
  classical
  let g : L → EReal := fun u ↦ f (a + (u : E))
  let u₀ : L := ⟨x - a, hxL⟩
  have hg : Convex ℝ {p : L × ℝ | g p.1 ≤ p.2} := convex_epigraph_affine_restrict hf
  have hg_bot : ∀ u : L, g u ≠ ⊥ := fun u ↦ hbot (a + (u : E))
  have hint : u₀ ∈ interior {u : L | g u ≠ ⊤} :=
    mem_interior_affine_restrict_of_mem_intrinsicInterior hspan hx hxL
  have himg : affineSubdifferential L (innerₗ E) f x =
      Subtype.val '' TauCeti.subdifferential (innerₗ L) g u₀ :=
    affineSubdifferential_eq_image_subdifferential_restrict hspan hxL
  constructor
  · intro hd
    rw [himg]
    rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩
    congr 1
    have hdom : ∀ᶠ u : L in 𝓝 u₀, g u ≠ ⊤ := mem_interior_iff_mem_nhds.mp hint
    have h₁ := TauCeti.gradient_toReal_eq_of_mem_subdifferential hv₁ hdom hd
    have h₂ := TauCeti.gradient_toReal_eq_of_mem_subdifferential hv₂ hdom hd
    exact h₁.symm.trans h₂
  · intro hsub
    have hsubL : (TauCeti.subdifferential (innerₗ L) g u₀).Subsingleton := by
      intro v₁ hv₁ v₂ hv₂
      apply Subtype.ext
      apply hsub
      · rw [himg]
        exact ⟨v₁, hv₁, rfl⟩
      · rw [himg]
        exact ⟨v₂, hv₂, rfl⟩
    obtain ⟨r, hr, hrD⟩ : ∃ r > 0, Metric.closedBall u₀ r ⊆ interior {u : L | g u ≠ ⊤} :=
      Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hint)
    let T : L → L := fun u ↦
      if h : (TauCeti.subdifferential (innerₗ L) g u).Nonempty then h.some else 0
    have hT_mem : ∀ u ∈ Metric.closedBall u₀ r, T u ∈ TauCeti.subdifferential (innerₗ L) g u := by
      intro u hu
      have hne := TauCeti.nonempty_subdifferential_of_mem_interior hg hg_bot (hrD hu)
      dsimp only [T]
      split_ifs with h
      · exact h.some_mem
      · exact (h hne).elim
    have hT_ev : ∀ᶠ u in 𝓝 u₀, T u ∈ TauCeti.subdifferential (innerₗ L) g u :=
      Filter.eventually_of_mem (Metric.closedBall_mem_nhds u₀ hr) hT_mem
    have hG_compact : IsCompact
        {z : L × L | z.1 ∈ Metric.closedBall u₀ r ∧
          z.2 ∈ TauCeti.subdifferential (innerₗ L) g z.1} :=
      TauCeti.isCompact_setOf_mem_subdifferential hg hg_bot (isCompact_closedBall u₀ r) hrD
    have hT_cont : ContinuousAt T u₀ := by
      by_contra hnc
      rw [Metric.continuousAt_iff] at hnc
      push Not at hnc
      obtain ⟨ε, hε, hbad⟩ := hnc
      have hex : ∀ n : ℕ, ∃ u : L,
          dist u u₀ < min r (1 / ((n : ℝ) + 1)) ∧ ε ≤ dist (T u) (T u₀) :=
        fun n ↦ hbad (min r (1 / ((n : ℝ) + 1))) (lt_min hr (by positivity))
      choose u hu_dist hu_far using hex
      have hu_tendsto : Tendsto u atTop (𝓝 u₀) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
        refine ⟨N, fun n hn ↦ (hu_dist n).trans_le ((min_le_right _ _).trans ?_)⟩
        have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        exact hle.trans hN.le
      have hu_in_G : ∀ n, (u n, T (u n)) ∈
          {z : L × L | z.1 ∈ Metric.closedBall u₀ r ∧
            z.2 ∈ TauCeti.subdifferential (innerₗ L) g z.1} := by
        intro n
        have huB : u n ∈ Metric.closedBall u₀ r :=
          Metric.mem_closedBall.mpr ((hu_dist n).le.trans (min_le_left _ _))
        exact ⟨huB, hT_mem (u n) huB⟩
      obtain ⟨z, hzG, φ, hφ_mono, hφ_lim⟩ := hG_compact.tendsto_subseq hu_in_G
      have hz1 : z.1 = u₀ :=
        tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hφ_lim)
          (hu_tendsto.comp hφ_mono.tendsto_atTop)
      have hz2 : z.2 = T u₀ :=
        hsubL (hz1 ▸ hzG.2) (hT_mem u₀ (Metric.mem_closedBall_self hr.le))
      have hTφ_lim : Tendsto (fun k ↦ T (u (φ k))) atTop (𝓝 (T u₀)) :=
        hz2 ▸ (continuous_snd.continuousAt.tendsto.comp hφ_lim)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hTφ_lim ε hε
      exact (hN N le_rfl).not_ge (hu_far (φ N))
    exact (TauCeti.hasGradientAt_toReal_of_continuousAt_subgradient hT_cont hT_ev).differentiableAt

end AffineSubdifferentialTheory

section MatrixTraceInnerSubdifferential

private def matrixToEuclidean (Nb : ℕ) :
    Matrix (Fin Nb) (Fin Nb) ℂ ≃L[ℝ] EuclideanSpace ℂ (Fin Nb × Fin Nb) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun A ↦ WithLp.toLp 2 (fun p : Fin Nb × Fin Nb ↦ A p.1 p.2)
      invFun := fun v ↦ Matrix.of fun i j ↦ (WithLp.ofLp v) (i, j)
      left_inv := fun A ↦ by ext i j; simp
      right_inv := fun v ↦ by ext ⟨i, j⟩; simp
      map_add' := fun A B ↦ by ext ⟨i, j⟩; simp
      map_smul' := fun c A ↦ by ext ⟨i, j⟩; simp }

@[simp]
private lemma ofLp_matrixToEuclidean {Nb : ℕ} (A : Matrix (Fin Nb) (Fin Nb) ℂ)
    (p : Fin Nb × Fin Nb) : (matrixToEuclidean Nb A).ofLp p = A p.1 p.2 :=
  rfl

private lemma inner_matrixToEuclidean_eq_traceInner_of_isHermitian {Nb : ℕ}
    (Z y : Matrix (Fin Nb) (Fin Nb) ℂ) (hy : y.IsHermitian) :
    innerₗ (EuclideanSpace ℂ (Fin Nb × Fin Nb)) (matrixToEuclidean Nb Z)
        (matrixToEuclidean Nb y) =
      traceInner Z y := by
  have htr : ((Z * y)ᴴ).trace = ((Zᴴ * y).trace : ℂ) := by
    rw [Matrix.conjTranspose_mul, hy.eq, Matrix.trace_mul_comm]
  have hconj : star ((Z * y).trace) = (Zᴴ * y).trace := by
    rw [← htr, Matrix.trace_conjTranspose]
  have hre : RCLike.re (Zᴴ * y).trace = RCLike.re (Z * y).trace := by
    rw [← hconj]
    exact Complex.conj_re _
  rw [innerₗ_apply_apply, traceInner_apply, ← hre]
  simp only [PiLp.inner_apply, ofLp_matrixToEuclidean, Complex.inner, Fintype.sum_prod_type,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.re_eq_complex_re, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, RCLike.star_def]
  ring

private lemma mem_affineSubdifferential_traceInner_iff_euclidean {Nb : ℕ}
    (f : Matrix (Fin Nb) (Fin Nb) ℂ → EReal) (x y : Matrix (Fin Nb) (Fin Nb) ℂ) :
    y ∈ affineSubdifferential (tracelessPotentials Nb) traceInner f x ↔
      matrixToEuclidean Nb y ∈
        affineSubdifferential ((tracelessPotentials Nb).map (matrixToEuclidean Nb).toLinearMap)
          (innerₗ (EuclideanSpace ℂ (Fin Nb × Fin Nb)))
          (fun w ↦ f ((matrixToEuclidean Nb).symm w)) (matrixToEuclidean Nb x) := by
  let e := matrixToEuclidean Nb
  have hmemL : e y ∈ (tracelessPotentials Nb).map e.toLinearMap ↔ y ∈ tracelessPotentials Nb := by
    simp only [Submodule.mem_map]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ e.injective hzy ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
  rw [mem_affineSubdifferential_iff, mem_affineSubdifferential_iff, hmemL]
  refine and_congr_right fun hy ↦ ?_
  have hyH : y.IsHermitian := (mem_tracelessPotentials_iff.mp hy).1
  rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h w ↦ ?_, fun h x' ↦ ?_⟩
  · let x' := (matrixToEuclidean Nb).symm w
    have hw : w = matrixToEuclidean Nb x' := ((matrixToEuclidean Nb).apply_symm_apply w).symm
    rw [hw, ← map_sub, inner_matrixToEuclidean_eq_traceInner_of_isHermitian (x' - x) y hyH,
      ContinuousLinearEquiv.symm_apply_apply]
    exact h x'
  · have hpair := inner_matrixToEuclidean_eq_traceInner_of_isHermitian (x' - x) y hyH
    rw [← hpair, map_sub]
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h (matrixToEuclidean Nb x')

private lemma euclidean_transfer_setup {Nb : ℕ}
    {f : Matrix (Fin Nb) (Fin Nb) ℂ → EReal} {a x : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hf : Convex ℝ {p : Matrix (Fin Nb) (Fin Nb) ℂ × ℝ | f p.1 ≤ p.2})
    (hspan : affineSpan ℝ {z | f z ≠ ⊤} = AffineSubspace.mk' a (tracelessPotentials Nb))
    (hx : x ∈ intrinsicInterior ℝ {z | f z ≠ ⊤}) :
    Convex ℝ {p : EuclideanSpace ℂ (Fin Nb × Fin Nb) × ℝ |
        f ((matrixToEuclidean Nb).symm p.1) ≤ p.2} ∧
      affineSpan ℝ {w | f ((matrixToEuclidean Nb).symm w) ≠ ⊤} =
        AffineSubspace.mk' (matrixToEuclidean Nb a)
          ((tracelessPotentials Nb).map (matrixToEuclidean Nb).toLinearMap) ∧
      matrixToEuclidean Nb x ∈
        intrinsicInterior ℝ {w | f ((matrixToEuclidean Nb).symm w) ≠ ⊤} := by
  let e := matrixToEuclidean Nb
  let f₂ : EuclideanSpace ℂ (Fin Nb × Fin Nb) → EReal := fun w ↦ f (e.symm w)
  let L₂ : Submodule ℝ (EuclideanSpace ℂ (Fin Nb × Fin Nb)) :=
    (tracelessPotentials Nb).map e.toLinearMap
  have hcoe_aff : (e.toLinearEquiv.toAffineEquiv :
      Matrix (Fin Nb) (Fin Nb) ℂ → EuclideanSpace ℂ (Fin Nb × Fin Nb)) = e := rfl
  have hf₂ : Convex ℝ {p : EuclideanSpace ℂ (Fin Nb × Fin Nb) × ℝ | f₂ p.1 ≤ p.2} := by
    let ψ : EuclideanSpace ℂ (Fin Nb × Fin Nb) × ℝ →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ × ℝ :=
      (e.symm.toLinearMap.comp (LinearMap.fst ℝ _ ℝ)).prod (LinearMap.snd ℝ _ ℝ)
    convert hf.linear_preimage ψ using 1
    ext ⟨w, r⟩
    rfl
  have hdom₂ : {w | f₂ w ≠ ⊤} = e '' {z | f z ≠ ⊤} := by
    ext w
    simp only [f₂, mem_ofPred_eq, mem_image]
    exact ⟨fun hw ↦ ⟨e.symm w, hw, e.apply_symm_apply w⟩, fun ⟨z, hz, hzw⟩ ↦ by
      rwa [← hzw, e.symm_apply_apply]⟩
  have hspan₂ : affineSpan ℝ {w | f₂ w ≠ ⊤} = AffineSubspace.mk' (e a) L₂ := by
    rw [hdom₂, ← hcoe_aff]
    have himg := AffineSubspace.map_span e.toLinearEquiv.toAffineEquiv.toAffineMap {z | f z ≠ ⊤}
    have hcoe_map : (e.toLinearEquiv.toAffineEquiv.toAffineMap :
        Matrix (Fin Nb) (Fin Nb) ℂ → EuclideanSpace ℂ (Fin Nb × Fin Nb)) =
        e.toLinearEquiv.toAffineEquiv := rfl
    rw [← hcoe_map, ← himg, hspan]
    ext w
    simp only [AffineSubspace.mem_map, AffineEquiv.coe_toAffineMap, hcoe_aff,
      AffineSubspace.mem_mk', vsub_eq_sub, L₂, Submodule.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z - a, hz, by simp⟩
    · rintro ⟨v, hv, hvw⟩
      change e v = w - e a at hvw
      refine ⟨v + a, ?_, ?_⟩
      · simpa only [add_sub_cancel_right] using hv
      · rw [map_add, hvw, sub_add_cancel]
  have hx₂ : e x ∈ intrinsicInterior ℝ {w | f₂ w ≠ ⊤} := by
    rw [TauCeti.mem_intrinsicInterior_iff_eventually, hspan₂]
    have hx_mem : e x ∈ {w | f₂ w ≠ ⊤} := by
      rw [hdom₂]
      exact ⟨x, intrinsicInterior_subset hx, rfl⟩
    refine ⟨hspan₂ ▸ subset_affineSpan ℝ _ hx_mem, ?_⟩
    have hev := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hx).2
    have hpre : ∀ᶠ w in 𝓝 (e x),
        e.symm w ∈ affineSpan ℝ {z | f z ≠ ⊤} → e.symm w ∈ {z | f z ≠ ⊤} :=
      (e.symm.continuous.tendsto' (e x) x (e.symm_apply_apply x)).eventually hev
    filter_upwards [hpre] with w hw hw_aff
    dsimp only [f₂]
    apply hw
    rw [hspan, AffineSubspace.mem_mk', vsub_eq_sub]
    dsimp only [L₂] at hw_aff
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_map] at hw_aff
    obtain ⟨v, hv, hvw⟩ := hw_aff
    change e v = w - e a at hvw
    have heq_v : e.symm w - a = v := by
      apply e.injective
      rw [map_sub, e.apply_symm_apply, hvw]
    rwa [heq_v]
  exact ⟨hf₂, hspan₂, hx₂⟩

/-- Specialization of relative-interior subdifferential nonemptiness to `Matrix (Fin Nb) (Fin Nb) ℂ`
paired via `traceInner` along `tracelessPotentials Nb`. -/
theorem affineSubdifferential_traceInner_nonempty_of_mem_intrinsicInterior {Nb : ℕ}
    {f : Matrix (Fin Nb) (Fin Nb) ℂ → EReal} {a x : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hf : Convex ℝ {p : Matrix (Fin Nb) (Fin Nb) ℂ × ℝ | f p.1 ≤ p.2})
    (hbot : ∀ z, f z ≠ ⊥)
    (hspan : affineSpan ℝ {z | f z ≠ ⊤} = AffineSubspace.mk' a (tracelessPotentials Nb))
    (hx : x ∈ intrinsicInterior ℝ {z | f z ≠ ⊤}) :
    (affineSubdifferential (tracelessPotentials Nb) traceInner f x).Nonempty := by
  let e := matrixToEuclidean Nb
  obtain ⟨hf₂, hspan₂, hx₂⟩ := euclidean_transfer_setup hf hspan hx
  obtain ⟨w, hw⟩ := affineSubdifferential_nonempty_of_mem_intrinsicInterior hf₂
    (fun z ↦ hbot (e.symm z)) hspan₂ hx₂
  refine ⟨e.symm w, ?_⟩
  rw [mem_affineSubdifferential_traceInner_iff_euclidean]
  simpa only [e, ContinuousLinearEquiv.apply_symm_apply] using hw

/-- Specialization of the singleton-subdifferential differentiability criterion to
`Matrix (Fin Nb) (Fin Nb) ℂ` paired via `traceInner` along `tracelessPotentials Nb`. -/
theorem differentiableAt_tracelessPotentials_iff_subsingleton_traceInner {Nb : ℕ}
    {f : Matrix (Fin Nb) (Fin Nb) ℂ → EReal} {a x : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hf : Convex ℝ {p : Matrix (Fin Nb) (Fin Nb) ℂ × ℝ | f p.1 ≤ p.2})
    (hbot : ∀ z, f z ≠ ⊥)
    (hspan : affineSpan ℝ {z | f z ≠ ⊤} = AffineSubspace.mk' a (tracelessPotentials Nb))
    (hx : x ∈ intrinsicInterior ℝ {z | f z ≠ ⊤}) (hxL : x - a ∈ tracelessPotentials Nb) :
    DifferentiableAt ℝ
        (fun u : tracelessPotentials Nb ↦
          (f (a + (u : Matrix (Fin Nb) (Fin Nb) ℂ))).toReal) ⟨x - a, hxL⟩ ↔
      (affineSubdifferential (tracelessPotentials Nb) traceInner f x).Subsingleton := by
  let e := matrixToEuclidean Nb
  let f₂ : EuclideanSpace ℂ (Fin Nb × Fin Nb) → EReal := fun w ↦ f (e.symm w)
  let L₂ : Submodule ℝ (EuclideanSpace ℂ (Fin Nb × Fin Nb)) :=
    (tracelessPotentials Nb).map e.toLinearMap
  obtain ⟨hf₂, hspan₂, hx₂⟩ := euclidean_transfer_setup hf hspan hx
  have hxL₂ : e x - e a ∈ L₂ := by
    rw [← map_sub]
    exact ⟨x - a, hxL, rfl⟩
  let eL : tracelessPotentials Nb ≃L[ℝ] L₂ :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun u ↦ ⟨e u.1, ⟨u.1, u.2, rfl⟩⟩
        invFun := fun v ↦ ⟨e.symm v.1, by
          obtain ⟨z, hz, hzv⟩ := v.2
          have hz' : e.symm (e.toLinearMap z) = z := e.symm_apply_apply z
          rwa [← hzv, hz']⟩
        left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
        right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.1)
        map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add e u₁.1 u₂.1)
        map_smul' := fun c u ↦ Subtype.ext (map_smul e c u.1) }
  have heL_pt : eL ⟨x - a, hxL⟩ = ⟨e x - e a, hxL₂⟩ :=
    Subtype.ext (map_sub e x a)
  have hcomp₁ : (fun u : tracelessPotentials Nb ↦
      (f (a + (u : Matrix (Fin Nb) (Fin Nb) ℂ))).toReal) =
      (fun v : L₂ ↦ (f₂ (e a + (v : EuclideanSpace ℂ (Fin Nb × Fin Nb)))).toReal) ∘ eL := by
    ext u
    have hcoe : ((eL u : L₂) : EuclideanSpace ℂ (Fin Nb × Fin Nb)) = e u.1 := rfl
    change (f (a + u.1)).toReal = (f (e.symm (e a + (eL u : L₂)))).toReal
    rw [hcoe, ← map_add, e.symm_apply_apply]
  have hcomp₂ : (fun v : L₂ ↦ (f₂ (e a + (v : EuclideanSpace ℂ (Fin Nb × Fin Nb)))).toReal) =
      (fun u : tracelessPotentials Nb ↦
        (f (a + (u : Matrix (Fin Nb) (Fin Nb) ℂ))).toReal) ∘ eL.symm := by
    ext v
    rw [hcomp₁, Function.comp_apply, Function.comp_apply, eL.apply_symm_apply]
  have hdiff_iff :
      DifferentiableAt ℝ
        (fun u : tracelessPotentials Nb ↦
          (f (a + (u : Matrix (Fin Nb) (Fin Nb) ℂ))).toReal) ⟨x - a, hxL⟩ ↔
      DifferentiableAt ℝ
        (fun v : L₂ ↦ (f₂ (e a + (v : EuclideanSpace ℂ (Fin Nb × Fin Nb)))).toReal)
        ⟨e x - e a, hxL₂⟩ := by
    constructor
    · intro hd
      rw [hcomp₂]
      have hpt : eL.symm ⟨e x - e a, hxL₂⟩ = ⟨x - a, hxL⟩ := by
        rw [← heL_pt, eL.symm_apply_apply]
      exact DifferentiableAt.comp ⟨e x - e a, hxL₂⟩ (hpt ▸ hd) eL.symm.differentiableAt
    · intro hd
      rw [hcomp₁]
      exact DifferentiableAt.comp ⟨x - a, hxL⟩ (heL_pt.symm ▸ hd) eL.differentiableAt
  have hsub_iff :
      (affineSubdifferential L₂ (innerₗ (EuclideanSpace ℂ (Fin Nb × Fin Nb))) f₂
        (e x)).Subsingleton ↔
      (affineSubdifferential (tracelessPotentials Nb) traceInner f x).Subsingleton := by
    constructor
    · intro hsub y₁ hy₁ y₂ hy₂
      apply e.injective
      exact hsub ((mem_affineSubdifferential_traceInner_iff_euclidean f x y₁).mp hy₁)
        ((mem_affineSubdifferential_traceInner_iff_euclidean f x y₂).mp hy₂)
    · intro hsub w₁ hw₁ w₂ hw₂
      have hy₁ : e.symm w₁ ∈ affineSubdifferential (tracelessPotentials Nb) traceInner f x := by
        rw [mem_affineSubdifferential_traceInner_iff_euclidean]
        simpa only [e, ContinuousLinearEquiv.apply_symm_apply] using hw₁
      have hy₂ : e.symm w₂ ∈ affineSubdifferential (tracelessPotentials Nb) traceInner f x := by
        rw [mem_affineSubdifferential_traceInner_iff_euclidean]
        simpa only [e, ContinuousLinearEquiv.apply_symm_apply] using hw₂
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using congr_arg e (hsub hy₁ hy₂)
  rw [hdiff_iff,
    differentiableAt_affine_iff_subsingleton_affineSubdifferential hf₂
      (fun z ↦ hbot (e.symm z)) hspan₂ hx₂ hxL₂,
    hsub_iff]

/-- At a relative-interior point where `f` restricted to `a + tracelessPotentials Nb` is
differentiable, every `y ∈ affineSubdifferential (tracelessPotentials Nb) traceInner f x`
represents its Fréchet derivative via `traceInner`. -/
theorem fderiv_tracelessPotentials_eq_traceInner_of_mem_affineSubdifferential {Nb : ℕ}
    {f : Matrix (Fin Nb) (Fin Nb) ℂ → EReal} {a x y : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hspan : affineSpan ℝ {z | f z ≠ ⊤} = AffineSubspace.mk' a (tracelessPotentials Nb))
    (hx : x ∈ intrinsicInterior ℝ {z | f z ≠ ⊤}) (hxL : x - a ∈ tracelessPotentials Nb)
    (hy : y ∈ affineSubdifferential (tracelessPotentials Nb) traceInner f x)
    (hd : DifferentiableAt ℝ
      (fun u : tracelessPotentials Nb ↦
        (f (a + (u : Matrix (Fin Nb) (Fin Nb) ℂ))).toReal) ⟨x - a, hxL⟩)
    (u : tracelessPotentials Nb) :
    fderiv ℝ (fun w : tracelessPotentials Nb ↦
        (f (a + (w : Matrix (Fin Nb) (Fin Nb) ℂ))).toReal) ⟨x - a, hxL⟩ u =
      traceInner (u : Matrix (Fin Nb) (Fin Nb) ℂ) y := by
  let B_sub : tracelessPotentials Nb →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ →ₗ[ℝ] ℝ :=
    traceInner.comp (tracelessPotentials Nb).subtype
  have hu₀ : a + ((⟨x - a, hxL⟩ : tracelessPotentials Nb) : Matrix (Fin Nb) (Fin Nb) ℂ) = x :=
    add_sub_cancel a x
  have hy_sub : y ∈ TauCeti.subdifferential B_sub
      (fun w : tracelessPotentials Nb ↦ f (a + (w : Matrix (Fin Nb) (Fin Nb) ℂ)))
      ⟨x - a, hxL⟩ := by
    have hy' := (mem_affineSubdifferential_iff.mp hy).2
    rw [TauCeti.mem_subdifferential_iff] at hy' ⊢
    rw [hu₀]
    refine ⟨hy'.1, hy'.2.1, fun w ↦ ?_⟩
    have hsub : a + (w : Matrix (Fin Nb) (Fin Nb) ℂ) - x =
        ((w - ⟨x - a, hxL⟩ : tracelessPotentials Nb) : Matrix (Fin Nb) (Fin Nb) ℂ) := by
      simp only [Submodule.coe_sub]
      abel
    simpa only [B_sub, LinearMap.comp_apply, Submodule.coe_subtype, hsub] using
      hy'.2.2 (a + (w : Matrix (Fin Nb) (Fin Nb) ℂ))
  have hdom : ∀ᶠ w : tracelessPotentials Nb in 𝓝 ⟨x - a, hxL⟩,
      f (a + (w : Matrix (Fin Nb) (Fin Nb) ℂ)) ≠ ⊤ := by
    have hev := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hx).2
    have hcont : Continuous (fun w : tracelessPotentials Nb ↦
        a + (w : Matrix (Fin Nb) (Fin Nb) ℂ)) :=
      continuous_const.add continuous_subtype_val
    filter_upwards [(hcont.tendsto' ⟨x - a, hxL⟩ x hu₀).eventually hev] with w hw
    apply hw
    rw [hspan, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
    exact w.2
  exact TauCeti.fderiv_apply_eq_of_mem_subdifferential B_sub hy_sub hdom hd u

end MatrixTraceInnerSubdifferential

/-! ### Section 2: Convexity, Affine Span, and Relative Interior of `N`-Representable 1RDMs -/

section OneRDMGeometry

private lemma fermionic_posSemidef_sub_sq_iff {Nb : ℕ} {γ : Matrix (Fin Nb) (Fin Nb) ℂ} :
    γ.PosSemidef ∧ (γ - γ ^ 2).PosSemidef ↔ γ.PosSemidef ∧ (1 - γ).PosSemidef := by
  constructor
  · rintro ⟨hγ, hγ2⟩
    refine ⟨hγ, ?_⟩
    have h1 : ((1 - γ)ᴴ * (1 - γ)).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self (1 - γ)
    have hid : (1 - γ)ᴴ * (1 - γ) + (γ - γ ^ 2) = 1 - γ := by
      have hH : (1 - γ)ᴴ = 1 - γ := (Matrix.isHermitian_one.sub hγ.isHermitian).eq
      rw [hH]
      noncomm_ring
    simpa only [hid] using h1.add hγ2
  · rintro ⟨hγ, h1γ⟩
    refine ⟨hγ, ?_⟩
    have hp1 : (γᴴ * (1 - γ) * γ).PosSemidef := h1γ.conjTranspose_mul_mul_same γ
    have hp2 : ((1 - γ)ᴴ * γ * (1 - γ)).PosSemidef := hγ.conjTranspose_mul_mul_same (1 - γ)
    have hid : γᴴ * (1 - γ) * γ + (1 - γ)ᴴ * γ * (1 - γ) = γ - γ ^ 2 := by
      have hH1 : γᴴ = γ := hγ.isHermitian.eq
      have hH2 : (1 - γ)ᴴ = 1 - γ := h1γ.isHermitian.eq
      rw [hH1, hH2]
      noncomm_ring
    simpa only [hid] using hp1.add hp2

private lemma fermionic_posDef_sub_sq_iff {Nb : ℕ} {γ : Matrix (Fin Nb) (Fin Nb) ℂ} :
    γ.PosDef ∧ (γ - γ ^ 2).PosDef ↔ γ.PosDef ∧ (1 - γ).PosDef := by
  constructor
  · rintro ⟨hγ, hγ2⟩
    refine ⟨hγ, ?_⟩
    have h1 : ((1 - γ)ᴴ * (1 - γ)).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self (1 - γ)
    have hid : (1 - γ)ᴴ * (1 - γ) + (γ - γ ^ 2) = 1 - γ := by
      have hH : (1 - γ)ᴴ = 1 - γ := (Matrix.isHermitian_one.sub hγ.isHermitian).eq
      rw [hH]
      noncomm_ring
    simpa only [hid] using hγ2.posSemidef_add h1
  · rintro ⟨hγ, h1γ⟩
    refine ⟨hγ, ?_⟩
    have hγH : γ.IsHermitian := hγ.isHermitian
    have hsubH : (γ - γ ^ 2).IsHermitian := by
      have hsq : (γ ^ 2).IsHermitian := by
        rw [sq]
        simpa only [hγH.eq] using (Matrix.posSemidef_conjTranspose_mul_self γ).isHermitian
      exact hγH.sub hsq
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsubH fun x hx ↦ ?_
    have hγx_ne : γ *ᵥ x ≠ 0 := by
      intro h0
      have hpos := hγ.dotProduct_mulVec_pos hx
      rw [h0, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    have ht1 : 0 < star (γ *ᵥ x) ⬝ᵥ ((1 - γ) *ᵥ (γ *ᵥ x)) :=
      h1γ.dotProduct_mulVec_pos hγx_ne
    have ht2 : 0 ≤ star ((1 - γ) *ᵥ x) ⬝ᵥ (γ *ᵥ ((1 - γ) *ᵥ x)) :=
      hγ.posSemidef.dotProduct_mulVec_nonneg ((1 - γ) *ᵥ x)
    have hid : γᴴ * (1 - γ) * γ + (1 - γ)ᴴ * γ * (1 - γ) = γ - γ ^ 2 := by
      have hH2 : (1 - γ)ᴴ = 1 - γ := h1γ.isHermitian.eq
      rw [hγH.eq, hH2]
      noncomm_ring
    have hdot : star x ⬝ᵥ ((γ - γ ^ 2) *ᵥ x) =
        star (γ *ᵥ x) ⬝ᵥ ((1 - γ) *ᵥ (γ *ᵥ x)) +
          star ((1 - γ) *ᵥ x) ⬝ᵥ (γ *ᵥ ((1 - γ) *ᵥ x)) := by
      rw [← hid, Matrix.add_mulVec, dotProduct_add]
      congr 1 <;>
        simp [Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.mul_assoc]
    rw [hdot]
    exact add_pos_of_pos_of_nonneg ht1 ht2

/-- The set `𝒩̄_{N,±}` of `N`-representable 1RDMs is convex for both bosonic and fermionic
statistics. -/
theorem nRepresentable1RDMs_convex (s : ParticleStatistics) (Nb N : ℕ) :
    Convex ℝ (nRepresentable1RDMs s Nb N) := by
  cases s with
  | bosonic =>
    intro γ₁ h₁ γ₂ h₂ a b ha hb hab
    rw [mem_nRepresentable1RDMs_bosonic_iff] at h₁ h₂ ⊢
    refine ⟨(h₁.1.smul ha).add (h₂.1.smul hb), ?_⟩
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h₁.2, h₂.2, ← add_smul, hab,
      one_smul]
  | fermionic =>
    intro γ₁ h₁ γ₂ h₂ a b ha hb hab
    rw [mem_nRepresentable1RDMs_fermionic_iff] at h₁ h₂ ⊢
    have h₁' := fermionic_posSemidef_sub_sq_iff.mp ⟨h₁.1, h₁.2.1⟩
    have h₂' := fermionic_posSemidef_sub_sq_iff.mp ⟨h₂.1, h₂.2.1⟩
    have hcomb1 : (a • γ₁ + b • γ₂).PosSemidef := (h₁'.1.smul ha).add (h₂'.1.smul hb)
    have hcomb2 : (1 - (a • γ₁ + b • γ₂)).PosSemidef := by
      have hid : 1 - (a • γ₁ + b • γ₂) = a • (1 - γ₁) + b • (1 - γ₂) := by
        calc 1 - (a • γ₁ + b • γ₂)
            = (a + b) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ) - (a • γ₁ + b • γ₂) := by
              rw [hab, one_smul]
          _ = a • (1 - γ₁) + b • (1 - γ₂) := by
              rw [add_smul, smul_sub, smul_sub]
              abel
      rw [hid]
      exact (h₁'.2.smul ha).add (h₂'.2.smul hb)
    have hferm := fermionic_posSemidef_sub_sq_iff.mpr ⟨hcomb1, hcomb2⟩
    refine ⟨hferm.1, hferm.2, ?_⟩
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h₁.2.2, h₂.2.2, ← add_smul, hab,
      one_smul]

/-- Every `N`-representable 1RDM `γ ∈ 𝒩̄_{N,±}` lies in the affine subspace
`(N / Nb) • 1 + 𝒱` over `tracelessPotentials Nb` whenever `0 < Nb`. -/
theorem nRepresentable1RDMs_subset_affine {s : ParticleStatistics} {Nb N : ℕ} (hNb : 0 < Nb)
    {γ : Matrix (Fin Nb) (Fin Nb) ℂ} (hγ : γ ∈ nRepresentable1RDMs s Nb N) :
    γ - ((N : ℝ) / (Nb : ℝ)) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ) ∈ tracelessPotentials Nb := by
  have hbase : γ.IsHermitian ∧ γ.trace = (N : ℂ) := by
    cases s with
    | bosonic =>
      obtain ⟨hp, htr⟩ := mem_nRepresentable1RDMs_bosonic_iff.mp hγ
      exact ⟨hp.isHermitian, htr⟩
    | fermionic =>
      obtain ⟨hp, _, htr⟩ := mem_nRepresentable1RDMs_fermionic_iff.mp hγ
      exact ⟨hp.isHermitian, htr⟩
  rw [mem_tracelessPotentials_iff]
  refine ⟨hbase.1.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)), ?_⟩
  rw [Matrix.trace_sub, hbase.2, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  rw [Complex.real_smul]
  push_cast
  have hNbC : (Nb : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNb.ne'
  rw [div_mul_cancel₀ _ hNbC, sub_self]

private lemma eventually_isHermitian_imp_posDef {Nb : ℕ} {A₀ : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hA₀ : A₀.PosDef) : ∀ᶠ A in 𝓝 A₀, A.IsHermitian → A.PosDef := by
  rcases Nat.eq_zero_or_pos Nb with rfl | hNb
  · refine Filter.Eventually.of_forall fun A hA ↦ ?_
    rw [hA.posDef_iff_eigenvalues_pos]
    exact fun i ↦ Fin.elim0 i
  · have : Nonempty (Fin (Fintype.card (Fin Nb))) :=
      Fin.pos_iff_nonempty.mp (by simpa only [Fintype.card_fin] using hNb)
    have hpos : ∀ k : Fin (Fintype.card (Fin Nb)), 0 < hA₀.isHermitian.eigenvalues₀ k := by
      intro k
      rw [← hA₀.isHermitian.eigenvalues_apply_equivOfCardEq]
      exact hA₀.eigenvalues_pos _
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ hA₀.isHermitian.eigenvalues₀ k)
    have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hpos k
    let ε : ℝ := m / (2 * (Nb : ℝ))
    have hε : 0 < ε := div_pos hm_pos (by positivity)
    have hnhds : ∀ᶠ A : Matrix (Fin Nb) (Fin Nb) ℂ in 𝓝 A₀, ∀ i j, ‖A i j - A₀ i j‖ ≤ ε := by
      refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
      have hcont : Continuous (fun A : Matrix (Fin Nb) (Fin Nb) ℂ ↦ A i j) :=
        continuous_apply_apply i j
      exact ((hcont.tendsto A₀).eventually (Metric.closedBall_mem_nhds (A₀ i j) hε)).mono
        fun A hA ↦ by simpa only [Metric.mem_closedBall, dist_eq_norm] using hA
    filter_upwards [hnhds] with A hA_close hA
    rw [hA.posDef_iff_eigenvalues_pos]
    intro i
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin Nb)))
    have hi_eq : hA.eigenvalues i = hA.eigenvalues₀ (e.symm i) := by
      have h := hA.eigenvalues_apply_equivOfCardEq (e.symm i)
      simpa only [e, Equiv.apply_symm_apply] using h
    rw [hi_eq]
    have hpert := hA.abs_eigenvalues₀_sub_le_of_entry_le hA₀.isHermitian hA_close (e.symm i)
    have hm_le : m ≤ hA₀.isHermitian.eigenvalues₀ (e.symm i) :=
      Finset.inf'_le _ (Finset.mem_univ _)
    have hcard : (Fintype.card (Fin Nb) : ℝ) * ε = m / 2 := by
      simp only [Fintype.card_fin, ε]
      have hNbR : (Nb : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNb.ne'
      field_simp
    rw [hcard] at hpert
    linarith [(abs_le.mp hpert).1]

private lemma openNRepresentable1RDMs_subset_nRepresentable1RDMs (s : ParticleStatistics)
    (Nb N : ℕ) : openNRepresentable1RDMs s Nb N ⊆ nRepresentable1RDMs s Nb N := by
  intro γ hγ
  cases s with
  | bosonic =>
    rw [mem_openNRepresentable1RDMs_bosonic_iff] at hγ
    exact mem_nRepresentable1RDMs_bosonic_iff.mpr ⟨hγ.1.posSemidef, hγ.2⟩
  | fermionic =>
    rw [mem_openNRepresentable1RDMs_fermionic_iff] at hγ
    exact mem_nRepresentable1RDMs_fermionic_iff.mpr
      ⟨hγ.1.posSemidef, hγ.2.1.posSemidef, hγ.2.2⟩

private lemma uniform1RDM_mem_openNRepresentable1RDMs {s : ParticleStatistics} {Nb N : ℕ}
    (hs : (s = .bosonic ∧ 1 ≤ N ∧ 1 ≤ Nb) ∨ (s = .fermionic ∧ 1 ≤ N ∧ N < Nb)) :
    ((N : ℝ) / (Nb : ℝ)) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ) ∈
      openNRepresentable1RDMs s Nb N := by
  rcases hs with ⟨rfl, hN, hNb⟩ | ⟨rfl, hN, hNNb⟩
  · rw [mem_openNRepresentable1RDMs_bosonic_iff]
    have hc : 0 < (N : ℝ) / (Nb : ℝ) := div_pos (by positivity) (by positivity)
    refine ⟨Matrix.PosDef.one.smul hc, ?_⟩
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.real_smul]
    push_cast
    have hNbC : (Nb : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
    exact div_mul_cancel₀ _ hNbC
  · rw [mem_openNRepresentable1RDMs_fermionic_iff]
    have hNb : 1 ≤ Nb := by omega
    have hc : 0 < (N : ℝ) / (Nb : ℝ) := div_pos (by positivity) (by positivity)
    have hc1 : (N : ℝ) / (Nb : ℝ) < 1 :=
      (div_lt_one (by positivity)).mpr (by exact_mod_cast hNNb)
    have h1c : 0 < 1 - (N : ℝ) / (Nb : ℝ) := sub_pos.mpr hc1
    have hp1 : (((N : ℝ) / (Nb : ℝ)) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ)).PosDef :=
      Matrix.PosDef.one.smul hc
    have hp2 : (1 - ((N : ℝ) / (Nb : ℝ)) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ)).PosDef := by
      have hid : (1 : Matrix (Fin Nb) (Fin Nb) ℂ) - ((N : ℝ) / (Nb : ℝ)) • 1 =
          (1 - (N : ℝ) / (Nb : ℝ)) • 1 := by
        rw [sub_smul, one_smul]
      rw [hid]
      exact Matrix.PosDef.one.smul h1c
    have hferm := fermionic_posDef_sub_sq_iff.mpr ⟨hp1, hp2⟩
    refine ⟨hferm.1, hferm.2, ?_⟩
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.real_smul]
    push_cast
    have hNbC : (Nb : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
    exact div_mul_cancel₀ _ hNbC

private lemma eventually_mem_openNRepresentable1RDMs_of_mem {s : ParticleStatistics} {Nb N : ℕ}
    (hNb : 0 < Nb) {γ : Matrix (Fin Nb) (Fin Nb) ℂ} (hγ : γ ∈ openNRepresentable1RDMs s Nb N) :
    ∀ᶠ γ' in 𝓝 γ,
      γ' ∈ AffineSubspace.mk' (((N : ℝ) / (Nb : ℝ)) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ))
        (tracelessPotentials Nb) → γ' ∈ openNRepresentable1RDMs s Nb N := by
  let a₀ : Matrix (Fin Nb) (Fin Nb) ℂ := ((N : ℝ) / (Nb : ℝ)) • 1
  have ha₀_tr : a₀.trace = (N : ℂ) := by
    simp only [a₀, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.real_smul]
    push_cast
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hNb.ne')
  have ha₀_H : a₀.IsHermitian := Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)
  have hmem_aff : ∀ γ' : Matrix (Fin Nb) (Fin Nb) ℂ,
      γ' ∈ AffineSubspace.mk' a₀ (tracelessPotentials Nb) →
        γ'.IsHermitian ∧ γ'.trace = (N : ℂ) := by
    intro γ' hγ'
    rw [AffineSubspace.mem_mk', vsub_eq_sub, mem_tracelessPotentials_iff] at hγ'
    have hsum : γ' = γ' - a₀ + a₀ := (sub_add_cancel γ' a₀).symm
    refine ⟨hsum ▸ hγ'.1.add ha₀_H, ?_⟩
    rw [hsum, Matrix.trace_add, hγ'.2, zero_add, ha₀_tr]
  cases s with
  | bosonic =>
    rw [mem_openNRepresentable1RDMs_bosonic_iff] at hγ
    filter_upwards [eventually_isHermitian_imp_posDef hγ.1] with γ' hγ' haff
    obtain ⟨hH, htr⟩ := hmem_aff γ' haff
    exact mem_openNRepresentable1RDMs_bosonic_iff.mpr ⟨hγ' hH, htr⟩
  | fermionic =>
    rw [mem_openNRepresentable1RDMs_fermionic_iff] at hγ
    have h1γ := (fermionic_posDef_sub_sq_iff.mp ⟨hγ.1, hγ.2.1⟩).2
    have hcont : Continuous (fun γ' : Matrix (Fin Nb) (Fin Nb) ℂ ↦ 1 - γ') :=
      continuous_const.sub continuous_id
    have hev2 : ∀ᶠ γ' in 𝓝 γ, (1 - γ').IsHermitian → (1 - γ').PosDef :=
      (hcont.tendsto γ).eventually (eventually_isHermitian_imp_posDef h1γ)
    filter_upwards [eventually_isHermitian_imp_posDef hγ.1, hev2] with γ' hγ'1 hγ'2 haff
    obtain ⟨hH, htr⟩ := hmem_aff γ' haff
    have hp1 : γ'.PosDef := hγ'1 hH
    have hp2 : (1 - γ').PosDef := hγ'2 (Matrix.isHermitian_one.sub hH)
    have hferm := fermionic_posDef_sub_sq_iff.mpr ⟨hp1, hp2⟩
    exact mem_openNRepresentable1RDMs_fermionic_iff.mpr ⟨hferm.1, hferm.2, htr⟩

/-- In the non-degenerate canonical regime (`1 ≤ N` and `1 ≤ Nb` for bosons, or `1 ≤ N < Nb` for
fermions), the open strictly fractional 1RDM set `𝒩_{N,±}` is contained in the relative interior
of `𝒩̄_{N,±}`, and the affine span of `𝒩̄_{N,±}` equals `(N / Nb) • 1 + 𝒱`. -/
theorem openNRepresentable1RDMs_subset_intrinsicInterior {s : ParticleStatistics} {Nb N : ℕ}
    (hs : (s = .bosonic ∧ 1 ≤ N ∧ 1 ≤ Nb) ∨ (s = .fermionic ∧ 1 ≤ N ∧ N < Nb)) :
    openNRepresentable1RDMs s Nb N ⊆ intrinsicInterior ℝ (nRepresentable1RDMs s Nb N) ∧
      affineSpan ℝ (nRepresentable1RDMs s Nb N) =
        AffineSubspace.mk' (((N : ℝ) / (Nb : ℝ)) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ))
          (tracelessPotentials Nb) := by
  have hNb : 0 < Nb := by rcases hs with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
  let a₀ : Matrix (Fin Nb) (Fin Nb) ℂ := ((N : ℝ) / (Nb : ℝ)) • 1
  have ha₀_open : a₀ ∈ openNRepresentable1RDMs s Nb N :=
    uniform1RDM_mem_openNRepresentable1RDMs hs
  have ha₀_mem : a₀ ∈ nRepresentable1RDMs s Nb N :=
    openNRepresentable1RDMs_subset_nRepresentable1RDMs s Nb N ha₀_open
  have hspan_le : affineSpan ℝ (nRepresentable1RDMs s Nb N) ≤
      AffineSubspace.mk' a₀ (tracelessPotentials Nb) := by
    rw [affineSpan_le]
    intro γ hγ
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    exact nRepresentable1RDMs_subset_affine hNb hγ
  have hspan_ge : AffineSubspace.mk' a₀ (tracelessPotentials Nb) ≤
      affineSpan ℝ (nRepresentable1RDMs s Nb N) := by
    intro γ hγ
    rw [AffineSubspace.mem_mk', vsub_eq_sub] at hγ
    let v := γ - a₀
    have hv : v ∈ tracelessPotentials Nb := hγ
    have hcont : Continuous (fun t : ℝ ↦ a₀ + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hev : ∀ᶠ t : ℝ in 𝓝 0,
        a₀ + t • v ∈ AffineSubspace.mk' a₀ (tracelessPotentials Nb) →
          a₀ + t • v ∈ openNRepresentable1RDMs s Nb N :=
      (hcont.tendsto' 0 a₀ (by simp)).eventually
        (eventually_mem_openNRepresentable1RDMs_of_mem hNb ha₀_open)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    let t : ℝ := δ / 2
    have ht_ne : t ≠ 0 := by positivity
    have ht_mem_aff : a₀ + t • v ∈ AffineSubspace.mk' a₀ (tracelessPotentials Nb) := by
      rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
      exact (tracelessPotentials Nb).smul_mem t hv
    have ht_mem : a₀ + t • v ∈ nRepresentable1RDMs s Nb N :=
      openNRepresentable1RDMs_subset_nRepresentable1RDMs s Nb N
        (hball (by simp [t, dist_zero_right, abs_of_pos hδ, half_lt_self hδ]) ht_mem_aff)
    have htv_dir : t • v ∈ (affineSpan ℝ (nRepresentable1RDMs s Nb N)).direction := by
      rw [direction_affineSpan]
      simpa only [vsub_eq_sub, add_sub_cancel_left] using
        vsub_mem_vectorSpan ℝ ht_mem ha₀_mem
    have hv_dir : v ∈ (affineSpan ℝ (nRepresentable1RDMs s Nb N)).direction := by
      simpa only [inv_smul_smul₀ ht_ne] using
        (affineSpan ℝ (nRepresentable1RDMs s Nb N)).direction.smul_mem t⁻¹ htv_dir
    have hγ_eq : γ = v +ᵥ a₀ := by simp [v, vadd_eq_add]
    rw [hγ_eq]
    exact AffineSubspace.vadd_mem_of_mem_direction hv_dir
      (subset_affineSpan ℝ (nRepresentable1RDMs s Nb N) ha₀_mem)
  have hspan : affineSpan ℝ (nRepresentable1RDMs s Nb N) =
      AffineSubspace.mk' a₀ (tracelessPotentials Nb) :=
    le_antisymm hspan_le hspan_ge
  refine ⟨fun γ hγ ↦ ?_, hspan⟩
  rw [TauCeti.mem_intrinsicInterior_iff_eventually, hspan]
  refine ⟨hspan ▸ subset_affineSpan ℝ _
    (openNRepresentable1RDMs_subset_nRepresentable1RDMs s Nb N hγ), ?_⟩
  filter_upwards [eventually_mem_openNRepresentable1RDMs_of_mem hNb hγ] with γ' hγ' haff
  exact openNRepresentable1RDMs_subset_nRepresentable1RDMs s Nb N (hγ' haff)

/-- In the non-degenerate canonical regime (`1 ≤ N` and `1 ≤ Nb` for bosons, or `1 ≤ N < Nb` for
fermions), the open strictly fractional 1RDM set `𝒩_{N,±}` coincides with the relative interior
`intrinsicInterior ℝ (nRepresentable1RDMs s Nb N)` of `𝒩̄_{N,±}`. -/
theorem openNRepresentable1RDMs_eq_intrinsicInterior {s : ParticleStatistics} {Nb N : ℕ}
    (hs : (s = .bosonic ∧ 1 ≤ N ∧ 1 ≤ Nb) ∨ (s = .fermionic ∧ 1 ≤ N ∧ N < Nb)) :
    openNRepresentable1RDMs s Nb N = intrinsicInterior ℝ (nRepresentable1RDMs s Nb N) := by
  obtain ⟨hsub, hspan⟩ := openNRepresentable1RDMs_subset_intrinsicInterior hs
  refine Subset.antisymm hsub fun γ hγ ↦ ?_
  have hNb : 0 < Nb := by rcases hs with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
  let a₀ : Matrix (Fin Nb) (Fin Nb) ℂ := ((N : ℝ) / (Nb : ℝ)) • 1
  have ha₀ : a₀ ∈ openNRepresentable1RDMs s Nb N := uniform1RDM_mem_openNRepresentable1RDMs hs
  have hγ_mem : γ ∈ nRepresentable1RDMs s Nb N := intrinsicInterior_subset hγ
  have hv : γ - a₀ ∈ tracelessPotentials Nb := nRepresentable1RDMs_subset_affine hNb hγ_mem
  have hev_aff := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hγ).2
  rw [hspan] at hev_aff
  have hcont : Continuous (fun t : ℝ ↦ γ + t • (γ - a₀)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev : ∀ᶠ t : ℝ in 𝓝 0,
      γ + t • (γ - a₀) ∈ AffineSubspace.mk' a₀ (tracelessPotentials Nb) →
        γ + t • (γ - a₀) ∈ nRepresentable1RDMs s Nb N :=
    (hcont.tendsto' 0 γ (by simp)).eventually hev_aff
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ
  have h1t_pos : 0 < 1 + t := by linarith
  let γ' : Matrix (Fin Nb) (Fin Nb) ℂ := γ + t • (γ - a₀)
  have hγ'_aff : γ' ∈ AffineSubspace.mk' a₀ (tracelessPotentials Nb) := by
    rw [AffineSubspace.mem_mk', vsub_eq_sub]
    have hdiff : γ' - a₀ = (1 + t) • (γ - a₀) := by
      dsimp only [γ']
      rw [add_smul, one_smul]
      abel
    rw [hdiff]
    exact (tracelessPotentials Nb).smul_mem (1 + t) hv
  have hγ' : γ' ∈ nRepresentable1RDMs s Nb N :=
    hball (by simp [t, dist_zero_right, abs_of_pos hδ, half_lt_self hδ]) hγ'_aff
  let α : ℝ := (1 + t)⁻¹
  let w : ℝ := t * (1 + t)⁻¹
  have hα_nonneg : 0 ≤ α := inv_nonneg.mpr h1t_pos.le
  have hw_pos : 0 < w := mul_pos ht_pos (inv_pos.mpr h1t_pos)
  have hαw : α + w = 1 := by
    dsimp only [α, w]
    rw [← one_add_mul, mul_inv_cancel₀ h1t_pos.ne']
  have hcomb : α • γ' + w • a₀ = γ := by
    dsimp only [γ']
    have hαt : α * t = w := mul_comm α t
    rw [smul_add, smul_smul, hαt, smul_sub]
    calc α • γ + (w • γ - w • a₀) + w • a₀
        = (α + w) • γ := by
          rw [add_smul]
          abel
      _ = γ := by rw [hαw, one_smul]
  cases s with
  | bosonic =>
    rw [mem_nRepresentable1RDMs_bosonic_iff] at hγ_mem hγ'
    rw [mem_openNRepresentable1RDMs_bosonic_iff] at ha₀ ⊢
    refine ⟨?_, hγ_mem.2⟩
    rw [← hcomb]
    exact (ha₀.1.smul hw_pos).posSemidef_add (hγ'.1.smul hα_nonneg)
  | fermionic =>
    rw [mem_nRepresentable1RDMs_fermionic_iff] at hγ_mem hγ'
    rw [mem_openNRepresentable1RDMs_fermionic_iff] at ha₀ ⊢
    have hγ'_f := fermionic_posSemidef_sub_sq_iff.mp ⟨hγ'.1, hγ'.2.1⟩
    have ha₀_f := fermionic_posDef_sub_sq_iff.mp ⟨ha₀.1, ha₀.2.1⟩
    have hp1 : γ.PosDef := by
      rw [← hcomb]
      exact (ha₀_f.1.smul hw_pos).posSemidef_add (hγ'_f.1.smul hα_nonneg)
    have hp2 : (1 - γ).PosDef := by
      have hid : 1 - γ = α • (1 - γ') + w • (1 - a₀) := by
        calc 1 - γ
            = (α + w) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ) - (α • γ' + w • a₀) := by
              rw [hαw, one_smul, hcomb]
          _ = α • (1 - γ') + w • (1 - a₀) := by
              rw [add_smul, smul_sub, smul_sub]
              abel
      rw [hid]
      exact (ha₀_f.2.smul hw_pos).posSemidef_add (hγ'_f.2.smul hα_nonneg)
    have hferm := fermionic_posDef_sub_sq_iff.mpr ⟨hp1, hp2⟩
    exact ⟨hferm.1, hferm.2, hγ_mem.2.2⟩

/-- Concrete `Nb = 3, N = 2` simplex witness: the fermionic 1RDM set is strictly contained in the
bosonic 1RDM simplex (witnessed by the doubly occupied orbital state `diag(2, 0, 0)`), and the
uniform shift `(2 / 3) • 1` lies in the strictly fractional interior `𝒩_{2,±}` for both
statistics. -/
theorem figure1_bosonic_fermionic_simplex_witness :
    nRepresentable1RDMs .fermionic 3 2 ⊆ nRepresentable1RDMs .bosonic 3 2 ∧
      (∀ s : ParticleStatistics,
        ((2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈ openNRepresentable1RDMs s 3 2) ∧
      Matrix.diagonal ![(2 : ℂ), 0, 0] ∈
        nRepresentable1RDMs .bosonic 3 2 \ nRepresentable1RDMs .fermionic 3 2 := by
  refine ⟨fun γ hγ ↦ ?_, fun s ↦ ?_, ?_⟩
  · rw [mem_nRepresentable1RDMs_fermionic_iff] at hγ
    exact mem_nRepresentable1RDMs_bosonic_iff.mpr ⟨hγ.1, hγ.2.2⟩
  · have heq : ((2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
        (((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by norm_num
    rw [heq]
    cases s with
    | bosonic => exact uniform1RDM_mem_openNRepresentable1RDMs (Or.inl ⟨rfl, by omega, by omega⟩)
    | fermionic => exact uniform1RDM_mem_openNRepresentable1RDMs (Or.inr ⟨rfl, by omega, by omega⟩)
  · constructor
    · rw [mem_nRepresentable1RDMs_bosonic_iff]
      refine ⟨Matrix.PosSemidef.diagonal ?_, ?_⟩
      · intro i
        fin_cases i <;> simp
      · simp [Matrix.trace, Fin.sum_univ_three]
    · rw [mem_nRepresentable1RDMs_fermionic_iff]
      rintro ⟨_, hsub, _⟩
      let e₀ : Fin 3 → ℂ := Pi.single 0 1
      have hnonneg := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hsub).2 e₀
      have hval : star e₀ ⬝ᵥ ((Matrix.diagonal ![(2 : ℂ), 0, 0] -
          Matrix.diagonal ![(2 : ℂ), 0, 0] ^ 2) *ᵥ e₀) = (-2 : ℂ) := by
        simp [e₀, sq, Matrix.diagonal_mul_diagonal, Fin.sum_univ_three, dotProduct,
          Matrix.mulVec]
        ring
      rw [hval, Complex.le_def] at hnonneg
      norm_num at hnonneg

end OneRDMGeometry

/-! ### Section 3: Continuity, Compactness, and Attainment of Infima -/

section ContinuityAndCompactness

/-- The energy expectation functional `E_v[ρ̂] = Re Tr(ρ̂ Ĥ_v)` is globally Lipschitz continuous. -/
theorem energyFunctional_lipschitz (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ∃ L : ℝ≥0, LipschitzWith L (energyFunctional s Nb N H₀ v) := by
  let H := canonicalHamiltonian s Nb N H₀ v
  let L : ℝ≥0 := (Fintype.card (ConfigIndex s Nb N) : ℝ≥0) * ‖H‖₊
  refine ⟨L, LipschitzWith.of_dist_le_mul fun ρ₀ ρ₁ ↦ ?_⟩
  rw [Real.dist_eq, energyFunctional_def, energyFunctional_def, ← map_sub, ← Matrix.trace_sub,
    ← Matrix.sub_mul, dist_eq_norm]
  calc |RCLike.re (((ρ₀ - ρ₁) * H).trace)|
      ≤ ‖((ρ₀ - ρ₁) * H).trace‖ := RCLike.abs_re_le_norm _
    _ ≤ (Fintype.card (ConfigIndex s Nb N) : ℝ) * ‖(ρ₀ - ρ₁) * H‖ :=
        Matrix.norm_trace_le_card_mul_l2_opNorm _
    _ ≤ (Fintype.card (ConfigIndex s Nb N) : ℝ) * (‖ρ₀ - ρ₁‖ * ‖H‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _)
    _ = (L : ℝ) * ‖ρ₀ - ρ₁‖ := by
        simp only [L, NNReal.coe_mul, NNReal.coe_natCast, coe_nnNorm]
        ring

/-- The von Neumann entropy functional `S[ρ̂] = -Tr(ρ̂ log ρ̂)` is continuous on the set of
Hermitian matrices (and in particular on `densityOperators s Nb N`). -/
theorem entropyFunctional_continuousOn_isHermitian {s : ParticleStatistics} {Nb N : ℕ} :
    ContinuousOn (entropyFunctional (s := s) (Nb := Nb) (N := N)) {ρ | ρ.IsHermitian} := by
  classical
  let m := Fintype.card (ConfigIndex s Nb N)
  let eigAt : Fin m → Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ → ℝ :=
    fun k ρ ↦ if h : ρ.IsHermitian then h.eigenvalues₀ k else 0
  have heq : EqOn (entropyFunctional (s := s) (Nb := Nb) (N := N))
      (fun ρ ↦ ∑ k : Fin m, Real.negMulLog (eigAt k ρ)) {ρ | ρ.IsHermitian} := by
    intro ρ hρ
    have hH : ρ.IsHermitian := hρ
    rw [entropyFunctional_def, hH.vonNeumannEntropy_eq_sum_negMulLog]
    let e := Fintype.equivOfCardEq (Fintype.card_fin m)
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [eigAt, e]
    split_ifs
    rw [hH.eigenvalues_apply_equivOfCardEq k]
  refine ContinuousOn.congr ?_ heq
  have hsum : ∀ s_fin : Finset (Fin m),
      (∀ k ∈ s_fin, ContinuousOn (fun ρ ↦ Real.negMulLog (eigAt k ρ)) {ρ | ρ.IsHermitian}) →
        ContinuousOn (fun ρ ↦ ∑ k ∈ s_fin, Real.negMulLog (eigAt k ρ)) {ρ | ρ.IsHermitian} := by
    intro s_fin
    induction s_fin using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact continuousOn_const
    | insert a s_rem ha ih =>
      intro hmem
      simp_rw [Finset.sum_insert ha]
      exact (hmem a (Finset.mem_insert_self a s_rem)).add
        (ih fun k hk ↦ hmem k (Finset.mem_insert_of_mem hk))
  refine hsum Finset.univ fun k _ ↦ ?_
  refine Real.continuous_negMulLog.comp_continuousOn ?_
  intro ρ₀ hρ₀
  have hH₀ : ρ₀.IsHermitian := hρ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let C : ℝ := (m : ℝ) + 1
  have hC : 0 < C := by positivity
  let δ : ℝ := ε / C
  have hδ : 0 < δ := div_pos hε hC
  have hnhds : ∀ᶠ ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ in 𝓝 ρ₀,
      ∀ i j, ‖ρ i j - ρ₀ i j‖ ≤ δ := by
    refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
    have hcont : Continuous (fun ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ ↦ ρ i j) :=
      continuous_apply_apply i j
    exact ((hcont.tendsto ρ₀).eventually (Metric.closedBall_mem_nhds (ρ₀ i j) hδ)).mono
      fun ρ hρ ↦ by simpa only [Metric.mem_closedBall, dist_eq_norm] using hρ
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  refine ⟨r, hr, fun ρ hρ hdist ↦ ?_⟩
  have hH : ρ.IsHermitian := hρ
  have heigρ : eigAt k ρ = hH.eigenvalues₀ k := by
    dsimp only [eigAt]
    split_ifs
    rfl
  have heigρ₀ : eigAt k ρ₀ = hH₀.eigenvalues₀ k := by
    dsimp only [eigAt]
    split_ifs
    rfl
  rw [heigρ, heigρ₀, Real.dist_eq]
  have hpert := hH.abs_eigenvalues₀_sub_le_of_entry_le hH₀ (hball hdist) k
  calc |hH.eigenvalues₀ k - hH₀.eigenvalues₀ k|
      ≤ (m : ℝ) * δ := hpert
    _ < C * δ := mul_lt_mul_of_pos_right (by simp [C]) hδ
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- The Helmholtz free-energy functional `Ω_v[ρ̂] = E_v[ρ̂] - β⁻¹ S[ρ̂]` is continuous on the set
`densityOperators s Nb N` of `N`-particle density matrices. -/
theorem helmholtzFunctional_continuousOn_densityOperators (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (β : ℝ) (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ContinuousOn (helmholtzFunctional s Nb N H₀ β v) (densityOperators s Nb N) := by
  obtain ⟨L, hLip⟩ := energyFunctional_lipschitz s Nb N H₀ v
  have hE : ContinuousOn (energyFunctional s Nb N H₀ v) (densityOperators s Nb N) :=
    hLip.continuous.continuousOn
  have hS : ContinuousOn (entropyFunctional (s := s) (Nb := Nb) (N := N))
      (densityOperators s Nb N) :=
    entropyFunctional_continuousOn_isHermitian.mono fun _ hρ ↦
      (mem_densityOperators_iff.mp hρ).isHermitian
  have hfun : helmholtzFunctional s Nb N H₀ β v =
      fun ρ ↦ energyFunctional s Nb N H₀ v ρ - β⁻¹ * entropyFunctional ρ := by
    ext ρ
    exact helmholtzFunctional_def s Nb N H₀ β v ρ
  rw [hfun]
  exact hE.sub (continuousOn_const.mul hS)

private lemma isClosed_densityOperators (s : ParticleStatistics) (Nb N : ℕ) :
    IsClosed (densityOperators s Nb N) := by
  have heq : densityOperators s Nb N =
      ({ρ | ρᴴ = ρ} ∩ ⋂ x : ConfigIndex s Nb N → ℂ,
        {ρ | 0 ≤ (star x ⬝ᵥ (ρ *ᵥ x)).re ∧ 0 = (star x ⬝ᵥ (ρ *ᵥ x)).im}) ∩
      {ρ | ρ.trace = 1} := by
    ext ρ
    simp only [mem_densityOperators_iff, Matrix.isDensityMatrix_iff,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, mem_inter_iff, mem_iInter,
      mem_ofPred_eq, Complex.le_def, Complex.zero_re, Complex.zero_im]
  rw [heq]
  have hH : IsClosed {ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ | ρᴴ = ρ} :=
    isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  have hquad : ∀ x : ConfigIndex s Nb N → ℂ,
      Continuous (fun ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ ↦
        star x ⬝ᵥ (ρ *ᵥ x)) := by
    intro x
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have hpsd : IsClosed (⋂ x : ConfigIndex s Nb N → ℂ,
      {ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ |
        0 ≤ (star x ⬝ᵥ (ρ *ᵥ x)).re ∧ 0 = (star x ⬝ᵥ (ρ *ᵥ x)).im}) :=
    isClosed_iInter fun x ↦
      (isClosed_le continuous_const (Complex.continuous_re.comp (hquad x))).inter
        (isClosed_eq continuous_const (Complex.continuous_im.comp (hquad x)))
  have htr : IsClosed {ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ | ρ.trace = 1} :=
    isClosed_eq continuous_id.matrix_trace continuous_const
  exact (hH.inter hpsd).inter htr

private lemma norm_entry_le_one_of_isDensityMatrix {m : Type*} [Fintype m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (i j : m) : ‖ρ i j‖ ≤ 1 := by
  classical
  let hH := hρ.isHermitian
  let U : Matrix m m ℂ := hH.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU_entry : ∀ a b : m, ‖U a b‖ ≤ 1 := by
    intro a b
    have hsum : ∑ k : m, ‖U a k‖ ^ 2 = 1 := by
      have hdiag := congr_arg (fun M : Matrix m m ℂ ↦ Complex.re (M a a)) hU_mul
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Complex.one_re, Complex.re_sum] at hdiag
      rw [← hdiag]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hle : ‖U a b‖ ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖U a k‖) (Finset.mem_univ b)
    nlinarith [norm_nonneg (U a b)]
  rw [hH.apply_eq_sum_eigenvalues i j]
  have hsum_eig : ∑ k : m, hH.eigenvalues k = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    have h1 : RCLike.re ρ.trace = 1 := hρ.re_trace
    rw [htr] at h1
    simpa [map_sum] using h1
  calc ‖∑ k : m, (hH.eigenvalues k : ℂ) * U i k * star (U j k)‖
      ≤ ∑ k : m, ‖(hH.eigenvalues k : ℂ) * U i k * star (U j k)‖ := norm_sum_le _ _
    _ ≤ ∑ k : m, hH.eigenvalues k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have heig_nn : 0 ≤ hH.eigenvalues k := hρ.posSemidef.eigenvalues_nonneg k
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg heig_nn]
        have h12 : ‖U i k‖ * ‖U j k‖ ≤ 1 := by
          calc ‖U i k‖ * ‖U j k‖ ≤ 1 * 1 :=
                mul_le_mul (hU_entry i k) (hU_entry j k) (norm_nonneg _) zero_le_one
            _ = 1 := mul_one 1
        nlinarith [h12]
    _ = 1 := hsum_eig

/-- The set `densityOperators s Nb N` of `N`-particle density matrices is compact. -/
theorem isCompact_densityOperators (s : ParticleStatistics) (Nb N : ℕ) :
    IsCompact (densityOperators s Nb N) := by
  let box : Set (Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1
  refine hbox.of_isClosed_subset (isClosed_densityOperators s Nb N) fun ρ hρ i _ j _ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_entry_le_one_of_isDensityMatrix (mem_densityOperators_iff.mp hρ) i j

private lemma continuous_finset_sum_complex {X ι : Type*} [TopologicalSpace X] (S : Finset ι)
    {g : ι → X → ℂ} (hg : ∀ a ∈ S, Continuous (g a)) :
    Continuous (fun x ↦ ∑ a ∈ S, g a x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | insert a s_rem ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s_rem)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma continuous_oneRDM (s : ParticleStatistics) (Nb N : ℕ) :
    Continuous (oneRDM (s := s) (Nb := Nb) (N := N)) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [oneRDM_apply, configKernel_def]
  refine continuous_finset_sum_complex Finset.univ fun k _ ↦
    continuous_finset_sum_complex Finset.univ fun x _ ↦
      continuous_finset_sum_complex Finset.univ fun y _ ↦ ?_
  split_ifs
  · refine continuous_finset_sum_complex Finset.univ fun I _ ↦
      continuous_finset_sum_complex Finset.univ fun J _ ↦ ?_
    exact (continuous_const.mul (continuous_apply_apply I J)).mul continuous_const
  · exact continuous_const

/-- For every target 1RDM `γ`, the constrained density-matrix fiber
`{ρ ∈ densityOperators s Nb N | oneRDM ρ = γ}` is compact. -/
theorem isCompact_oneRDM_fiber (s : ParticleStatistics) (Nb N : ℕ)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    IsCompact {ρ ∈ densityOperators s Nb N | oneRDM ρ = γ} :=
  (isCompact_densityOperators s Nb N).inter_right
    (isClosed_eq (continuous_oneRDM s Nb N) continuous_const)

/-- On a compact nonempty metric space, every continuous real-valued function is bounded below and
above and attains both its minimum and its maximum. -/
theorem compact_metric_attains_min_max {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {f : X → ℝ} (hf : Continuous f) :
    BddBelow (Set.range f) ∧ BddAbove (Set.range f) ∧
      (∃ x_min : X, IsMinOn f Set.univ x_min) ∧ (∃ x_max : X, IsMaxOn f Set.univ x_max) := by
  have hrange : IsCompact (Set.range f) := isCompact_range hf
  obtain ⟨x_min, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  obtain ⟨x_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  exact ⟨hrange.bddBelow, hrange.bddAbove, ⟨x_min, hmin⟩, ⟨x_max, hmax⟩⟩

/-- When the `N`-particle configuration basis is nonempty, the Helmholtz functional
`helmholtzFunctional s Nb N H₀ β v` attains its infimum over `densityOperators s Nb N`. -/
theorem helmholtzFunctional_attains_min (s : ParticleStatistics) (Nb N : ℕ)
    [Nonempty (ConfigIndex s Nb N)]
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (β : ℝ) (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ∃ ρ₀ ∈ densityOperators s Nb N,
      IsMinOn (helmholtzFunctional s Nb N H₀ β v) (densityOperators s Nb N) ρ₀ ∧
        helmholtzFunctional s Nb N H₀ β v ρ₀ =
          sInf (helmholtzFunctional s Nb N H₀ β v '' densityOperators s Nb N) := by
  let K := densityOperators s Nb N
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_densityOperators s Nb N)
  have hK_ne : K.Nonempty :=
    ⟨(Fintype.card (ConfigIndex s Nb N) : ℝ)⁻¹ • 1,
      mem_densityOperators_iff.mpr Matrix.isDensityMatrix_inv_card_smul_one⟩
  have : Nonempty K := hK_ne.to_subtype
  have hcont : Continuous (K.domRestrict (helmholtzFunctional s Nb N H₀ β v)) :=
    (helmholtzFunctional_continuousOn_densityOperators s Nb N H₀ β v).domRestrict
  obtain ⟨_, _, ⟨⟨ρ₀, hρ₀⟩, hmin_sub⟩, _⟩ := compact_metric_attains_min_max hcont
  have hmin : IsMinOn (helmholtzFunctional s Nb N H₀ β v) K ρ₀ :=
    fun ρ hρ ↦ @hmin_sub ⟨ρ, hρ⟩ (Set.mem_univ _)
  have hleast : IsLeast (helmholtzFunctional s Nb N H₀ β v '' K)
      (helmholtzFunctional s Nb N H₀ β v ρ₀) :=
    ⟨⟨ρ₀, hρ₀, rfl⟩, by rintro _ ⟨ρ, hρ, rfl⟩; exact hmin hρ⟩
  exact ⟨ρ₀, hρ₀, hmin, hleast.csInf_eq.symm⟩

/-- Whenever the constrained fiber `{ρ ∈ densityOperators s Nb N | oneRDM ρ = γ}` is nonempty, the
interaction-only Helmholtz functional `helmholtzFunctional s Nb N H₀ β 0` attains its infimum
`universalFunctional s Nb N H₀ β γ` on that fiber. -/
theorem universalFunctional_attains_min (s : ParticleStatistics) (Nb N : ℕ)
    (H₀ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) (β : ℝ)
    {γ : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hfiber : {ρ ∈ densityOperators s Nb N | oneRDM ρ = γ}.Nonempty) :
    ∃ ρ₀ ∈ densityOperators s Nb N, oneRDM ρ₀ = γ ∧
      IsMinOn (helmholtzFunctional s Nb N H₀ β 0)
        {ρ ∈ densityOperators s Nb N | oneRDM ρ = γ} ρ₀ ∧
      helmholtzFunctional s Nb N H₀ β 0 ρ₀ = universalFunctional s Nb N H₀ β γ := by
  let F := {ρ ∈ densityOperators s Nb N | oneRDM ρ = γ}
  have : CompactSpace F := isCompact_iff_compactSpace.mp (isCompact_oneRDM_fiber s Nb N γ)
  have : Nonempty F := hfiber.to_subtype
  have hcont : Continuous (F.domRestrict (helmholtzFunctional s Nb N H₀ β 0)) :=
    ((helmholtzFunctional_continuousOn_densityOperators s Nb N H₀ β 0).mono
      (Set.sep_subset _ _)).domRestrict
  obtain ⟨_, _, ⟨⟨ρ₀, hρ₀⟩, hmin_sub⟩, _⟩ := compact_metric_attains_min_max hcont
  have hmin : IsMinOn (helmholtzFunctional s Nb N H₀ β 0) F ρ₀ :=
    fun ρ hρ ↦ @hmin_sub ⟨ρ, hρ⟩ (Set.mem_univ _)
  have himg : helmholtzFunctional s Nb N H₀ β 0 '' F =
      {val : ℝ | ∃ ρ ∈ densityOperators s Nb N,
        oneRDM ρ = γ ∧ helmholtzFunctional s Nb N H₀ β 0 ρ = val} := by
    ext val
    simp only [F, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ρ, ⟨h1, h2⟩, h3⟩
      exact ⟨ρ, h1, h2, h3⟩
    · rintro ⟨ρ, h1, h2, h3⟩
      exact ⟨ρ, ⟨h1, h2⟩, h3⟩
  have hleast : IsLeast (helmholtzFunctional s Nb N H₀ β 0 '' F)
      (helmholtzFunctional s Nb N H₀ β 0 ρ₀) :=
    ⟨⟨ρ₀, hρ₀, rfl⟩, by rintro _ ⟨ρ, hρ, rfl⟩; exact hmin hρ⟩
  refine ⟨ρ₀, hρ₀.1, hρ₀.2, hmin, ?_⟩
  rw [universalFunctional_def, ← himg, hleast.csInf_eq]

end ContinuityAndCompactness

end Papers.arxiv_2209_11663
